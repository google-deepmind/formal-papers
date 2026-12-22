module

public import PaperLib.Order.FreeLattice.Basic
public import Mathlib.Data.ENat.Lattice

/-!
# Bounded Lattices, Covers, and the `D`-Hierarchy

This module develops join and meet covers, minimal join covers, the lower and upper `D`-hierarchies
`Lattice.lowerDSet` (`D_k(L)`) and `Lattice.upperDSet` (`D_k^d(L)`), `D`-rank (`Lattice.dRank`),
the join dependency relation `Lattice.JoinDep` (`u D v`), the minimal join cover refinement property
in finitely generated lattices, lower/upper bounded homomorphisms and lattices, and Kostinsky's
characterization of finitely generated lower and upper bounded lattices.

## Main declarations

- `Lattice.IsJoinCover`, `Lattice.IsNontrivialJoinCover`, `Lattice.JoinCoverRefines`,
  `Lattice.IsMinimalJoinCover` and dual `Lattice.IsMeetCover`, `Lattice.IsNontrivialMeetCover`,
  `Lattice.MeetCoverRefines`, `Lattice.IsMinimalMeetCover`.
- `Lattice.lowerDSet`, `Lattice.lowerD`, `Lattice.upperDSet`, `Lattice.upperD`,
  `Lattice.lowerDSet_subset_succ`, `Lattice.dRank`.
- `Lattice.JoinDep`, `Lattice.JoinDep.mem_lowerDSet_pred`, `Lattice.JoinDep.dRank_lt`,
  `Lattice.not_exists_infinite_joinDep_chain`.
- `Lattice.IsFinitelyGenerated`, `Lattice.IsLowerBoundedHom`, `Lattice.IsUpperBoundedHom`,
  `Lattice.IsBoundedHom`, `Lattice.IsLowerBoundedLattice`, `Lattice.IsUpperBoundedLattice`,
  `Lattice.IsBoundedLattice`.
- `Lattice.exists_minimalJoinCover_refines`, `Lattice.lowerD_freeLattice_eq_univ`,
  `Lattice.lowerBoundedLattice_tfae`, `Lattice.upperBoundedLattice_tfae`.

## References

* J. B. Nation, Gianluca Paolini, *Elementary properties of free lattices II: Decidability of
  the universal theory*, arXiv:2504.09128 (2025) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace Lattice

/-! ### Join Covers, Meet Covers, and Refinement -/

section Covers

variable {L : Type*} [Lattice L]

/-- A finite subset `A` of a lattice `L` is a **join cover** of `p` if every upper bound of `A`
lies above `p` (equivalently, `p ≤ A.sup' hA id` when `A` is nonempty, and `IsMin p` when
`A = ∅`). -/
def IsJoinCover (p : L) (A : Finset L) : Prop :=
  ∀ u : L, (∀ a ∈ A, a ≤ u) → p ≤ u

lemma isJoinCover_def (p : L) (A : Finset L) :
    IsJoinCover p A ↔ ∀ u : L, (∀ a ∈ A, a ≤ u) → p ≤ u := Iff.rfl

@[simp, grind =]
lemma isJoinCover_empty_iff (p : L) : IsJoinCover p ∅ ↔ IsMin p :=
  ⟨fun h _ _ ↦ h _ (by simp), fun h _ _ ↦ (h inf_le_left).trans inf_le_right⟩

lemma isJoinCover_iff_le_sup' {p : L} {A : Finset L} (hA : A.Nonempty) :
    IsJoinCover p A ↔ p ≤ A.sup' hA id :=
  ⟨fun h ↦ h _ fun _ ha ↦ Finset.le_sup' id ha, fun h _ hu ↦ h.trans (Finset.sup'_le hA id hu)⟩

@[simp, grind =]
lemma isJoinCover_singleton_iff (p a : L) : IsJoinCover p {a} ↔ p ≤ a := by
  simpa using isJoinCover_iff_le_sup' (p := p) (Finset.singleton_nonempty a)

@[simp, grind =]
lemma isJoinCover_pair_iff [DecidableEq L] (p a b : L) : IsJoinCover p {a, b} ↔ p ≤ a ⊔ b := by
  simpa using isJoinCover_iff_le_sup' (p := p) (Finset.insert_nonempty a {b})

lemma IsJoinCover.of_mem {p a : L} {A : Finset L} (ha : a ∈ A) (hpa : p ≤ a) :
    IsJoinCover p A := fun _ hu ↦ hpa.trans (hu a ha)

lemma IsJoinCover.mono_left {p q : L} {A : Finset L} (h : q ≤ p) (hA : IsJoinCover p A) :
    IsJoinCover q A := fun u hu ↦ h.trans (hA u hu)

lemma IsJoinCover.mono_right {p : L} {A B : Finset L} (hAB : A ⊆ B) (hA : IsJoinCover p A) :
    IsJoinCover p B := fun u hu ↦ hA u fun a ha ↦ hu a (hAB ha)

lemma IsJoinCover.sup {p q : L} {A B : Finset L} [DecidableEq L]
    (hA : IsJoinCover p A) (hB : IsJoinCover q B) : IsJoinCover (p ⊔ q) (A ∪ B) :=
  fun u hu ↦ sup_le (hA u fun a ha ↦ hu a (Finset.mem_union_left B ha))
    (hB u fun b hb ↦ hu b (Finset.mem_union_right A hb))

/-- A join cover `A` of `p` is **nontrivial** if `p ≰ a` for every `a ∈ A`. -/
def IsNontrivialJoinCover (p : L) (A : Finset L) : Prop :=
  IsJoinCover p A ∧ ∀ a ∈ A, ¬ p ≤ a

lemma isNontrivialJoinCover_def (p : L) (A : Finset L) :
    IsNontrivialJoinCover p A ↔ IsJoinCover p A ∧ ∀ a ∈ A, ¬ p ≤ a := Iff.rfl

@[simp, grind =]
lemma isNontrivialJoinCover_empty_iff (p : L) : IsNontrivialJoinCover p ∅ ↔ IsMin p := by
  simp [IsNontrivialJoinCover]

/-- `A` **refines** `B` (as join covers, written `A ≪ B`) if every `a ∈ A` lies below some
`b ∈ B`. -/
def JoinCoverRefines (A B : Finset L) : Prop :=
  ∀ a ∈ A, ∃ b ∈ B, a ≤ b

lemma joinCoverRefines_def (A B : Finset L) :
    JoinCoverRefines A B ↔ ∀ a ∈ A, ∃ b ∈ B, a ≤ b := Iff.rfl

lemma JoinCoverRefines.refl (A : Finset L) : JoinCoverRefines A A :=
  fun a ha ↦ ⟨a, ha, le_rfl⟩

lemma JoinCoverRefines.trans {A B C : Finset L}
    (hAB : JoinCoverRefines A B) (hBC : JoinCoverRefines B C) : JoinCoverRefines A C :=
  fun a ha ↦ let ⟨b, hb, hab⟩ := hAB a ha; let ⟨c, hc, hbc⟩ := hBC b hb; ⟨c, hc, hab.trans hbc⟩

lemma JoinCoverRefines.of_subset {A B : Finset L} (h : A ⊆ B) : JoinCoverRefines A B :=
  fun a ha ↦ ⟨a, h ha, le_rfl⟩

lemma IsJoinCover.of_refines {p : L} {A B : Finset L}
    (hA : IsJoinCover p A) (hAB : JoinCoverRefines A B) : IsJoinCover p B :=
  fun _ hu ↦ hA _ fun a ha ↦ let ⟨b, hb, hab⟩ := hAB a ha; hab.trans (hu b hb)

/-- A join cover `A` of `p` is **minimal** if every join cover `B` of `p` refining `A` satisfies
`A ⊆ B`. -/
def IsMinimalJoinCover (p : L) (A : Finset L) : Prop :=
  IsJoinCover p A ∧ ∀ B : Finset L, IsJoinCover p B → JoinCoverRefines B A → A ⊆ B

lemma isMinimalJoinCover_def (p : L) (A : Finset L) :
    IsMinimalJoinCover p A ↔
      IsJoinCover p A ∧ ∀ B : Finset L, IsJoinCover p B → JoinCoverRefines B A → A ⊆ B := Iff.rfl

/-- Every minimal join cover is an antichain. -/
theorem IsMinimalJoinCover.pairwise_not_lt {p : L} {A : Finset L} (hA : IsMinimalJoinCover p A)
    {a b : L} (ha : a ∈ A) (hb : b ∈ A) : ¬ a < b := by
  classical
  intro hlt
  have hcov : IsJoinCover p (A.erase a) := fun u hu ↦ hA.1 u fun x hx ↦
    if hxa : x = a then hxa ▸ hlt.le.trans (hu b (Finset.mem_erase.mpr ⟨hlt.ne', hb⟩))
    else hu x (Finset.mem_erase.mpr ⟨hxa, hx⟩)
  exact (Finset.notMem_erase a A)
    ((hA.2 (A.erase a) hcov (JoinCoverRefines.of_subset (Finset.erase_subset a A))) ha)

/-- In a minimal join cover `A`, any element `a ∈ A` satisfying `a ≤ b` for `b ∈ A` must equal
`b`. -/
theorem IsMinimalJoinCover.eq_of_le {p : L} {A : Finset L} (hA : IsMinimalJoinCover p A)
    {a b : L} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≤ b) : a = b :=
  hab.eq_or_lt.resolve_right (hA.pairwise_not_lt ha hb)

/-- A finite subset `A` of a lattice `L` is a **meet cover** of `p` if every lower bound of `A`
lies below `p` (equivalently, `A.inf' hA id ≤ p` when `A` is nonempty, and `IsMax p` when
`A = ∅`). -/
def IsMeetCover (p : L) (A : Finset L) : Prop :=
  ∀ l : L, (∀ a ∈ A, l ≤ a) → l ≤ p

lemma isMeetCover_def (p : L) (A : Finset L) :
    IsMeetCover p A ↔ ∀ l : L, (∀ a ∈ A, l ≤ a) → l ≤ p := Iff.rfl

private lemma map_ofDual_toDual {α : Type*} (B : Finset αᵒᵈ) :
    (B.map OrderDual.ofDual.toEmbedding).map OrderDual.toDual.toEmbedding = B := by ext; simp

lemma isMeetCover_iff_isJoinCover_dual (p : L) (A : Finset L) :
    IsMeetCover p A ↔ IsJoinCover (OrderDual.toDual p) (A.map OrderDual.toDual.toEmbedding) := by
  refine ⟨fun h u hu ↦ h (OrderDual.ofDual u) (fun a ha ↦ hu _ (Finset.mem_map_of_mem _ ha)),
    fun h l hl ↦ h (OrderDual.toDual l) fun b hb ↦ ?_⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb; exact hl a ha

lemma isMeetCover_iff_inf'_le {p : L} {A : Finset L} (hA : A.Nonempty) :
    IsMeetCover p A ↔ A.inf' hA id ≤ p :=
  ⟨fun h ↦ h _ fun _ ha ↦ Finset.inf'_le id ha, fun h _ hl ↦ (Finset.le_inf' hA id hl).trans h⟩

/-- A meet cover `A` of `p` is **nontrivial** if `a ≰ p` for every `a ∈ A`. -/
def IsNontrivialMeetCover (p : L) (A : Finset L) : Prop :=
  IsMeetCover p A ∧ ∀ a ∈ A, ¬ a ≤ p

lemma isNontrivialMeetCover_def (p : L) (A : Finset L) :
    IsNontrivialMeetCover p A ↔ IsMeetCover p A ∧ ∀ a ∈ A, ¬ a ≤ p := Iff.rfl

lemma isNontrivialMeetCover_iff_dual (p : L) (A : Finset L) :
    IsNontrivialMeetCover p A ↔
      IsNontrivialJoinCover (OrderDual.toDual p) (A.map OrderDual.toDual.toEmbedding) := by
  simp only [IsNontrivialMeetCover, IsNontrivialJoinCover, isMeetCover_iff_isJoinCover_dual,
    Finset.mem_map, Equiv.toEmbedding_apply, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]; rfl

/-- `A` **refines** `B` as meet covers if every `a ∈ A` lies above some `b ∈ B`. -/
def MeetCoverRefines (A B : Finset L) : Prop :=
  ∀ a ∈ A, ∃ b ∈ B, b ≤ a

lemma meetCoverRefines_def (A B : Finset L) :
    MeetCoverRefines A B ↔ ∀ a ∈ A, ∃ b ∈ B, b ≤ a := Iff.rfl

lemma meetCoverRefines_iff_dual (A B : Finset L) :
    MeetCoverRefines A B ↔
      JoinCoverRefines (A.map OrderDual.toDual.toEmbedding)
        (B.map OrderDual.toDual.toEmbedding) := by
  simp [MeetCoverRefines, JoinCoverRefines]

/-- A meet cover `A` of `p` is **minimal** if every meet cover `B` of `p` refining `A` satisfies
`A ⊆ B`. -/
def IsMinimalMeetCover (p : L) (A : Finset L) : Prop :=
  IsMeetCover p A ∧ ∀ B : Finset L, IsMeetCover p B → MeetCoverRefines B A → A ⊆ B

lemma isMinimalMeetCover_def (p : L) (A : Finset L) :
    IsMinimalMeetCover p A ↔
      IsMeetCover p A ∧ ∀ B : Finset L, IsMeetCover p B → MeetCoverRefines B A → A ⊆ B := Iff.rfl

lemma isMinimalMeetCover_iff_dual (p : L) (A : Finset L) :
    IsMinimalMeetCover p A ↔
      IsMinimalJoinCover (OrderDual.toDual p) (A.map OrderDual.toDual.toEmbedding) := by
  refine ⟨fun ⟨hc, hm⟩ ↦ ⟨(isMeetCover_iff_isJoinCover_dual p A).mp hc, fun B hB href ↦ ?_⟩,
    fun ⟨hc, hm⟩ ↦ ⟨(isMeetCover_iff_isJoinCover_dual p A).mpr hc, fun B hB href ↦ ?_⟩⟩
  · let B' : Finset L := B.map OrderDual.ofDual.toEmbedding
    have hsub := hm B' ((isMeetCover_iff_isJoinCover_dual p B').mpr (map_ofDual_toDual B ▸ hB))
      ((meetCoverRefines_iff_dual B' A).mpr (map_ofDual_toDual B ▸ href))
    intro x hx; obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    simpa [B'] using Finset.mem_map_of_mem OrderDual.toDual.toEmbedding (hsub ha)
  · have hsub := hm (B.map OrderDual.toDual.toEmbedding)
      ((isMeetCover_iff_isJoinCover_dual p B).mp hB) ((meetCoverRefines_iff_dual B A).mp href)
    intro a ha; simpa using hsub (Finset.mem_map_of_mem _ ha)

/-- An element `p` of a lattice `L` is sup-prime if and only if it has no nontrivial join cover. -/
theorem supPrime_iff_no_nontrivialJoinCover (p : L) :
    SupPrime p ↔ ∀ A : Finset L, ¬ IsNontrivialJoinCover p A := by
  classical
  refine ⟨fun hp A ⟨hcov, hnt⟩ ↦ ?_, fun h ↦
    ⟨fun hmin ↦ h ∅ ((isNontrivialJoinCover_empty_iff p).mpr hmin), fun b c hle ↦ by
      by_contra hnot; push Not at hnot
      exact h {b, c} ⟨(isJoinCover_pair_iff p b c).mpr hle, fun a ha ↦ by
        rcases Finset.mem_insert.mp ha with rfl | ha' <;>
          simp_all⟩⟩⟩
  by_cases hA : A.Nonempty
  · have hex : ∀ (B : Finset L) (hB : B.Nonempty), p ≤ B.sup' hB id → ∃ a ∈ B, p ≤ a := by
      intro B hB hle
      induction hB using Finset.Nonempty.cons_induction with
      | singleton a => exact ⟨a, Finset.mem_singleton_self a, by simpa using hle⟩
      | cons a s _ hs ih =>
        rw [Finset.sup'_cons hs] at hle
        rcases hp.2 hle with hpa | hps
        · exact ⟨a, Finset.mem_cons_self a s, hpa⟩
        · obtain ⟨b, hb, hpb⟩ := ih hps; exact ⟨b, Finset.mem_cons_of_mem hb, hpb⟩
    obtain ⟨a, ha, hpa⟩ := hex A hA ((isJoinCover_iff_le_sup' hA).mp hcov); exact hnt a ha hpa
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    exact hp.1 ((isJoinCover_empty_iff p).mp (hA ▸ hcov))

/-- An element `p` of a lattice `L` is inf-prime if and only if it has no nontrivial meet cover. -/
theorem infPrime_iff_no_nontrivialMeetCover (p : L) :
    InfPrime p ↔ ∀ A : Finset L, ¬ IsNontrivialMeetCover p A := by
  change SupPrime (OrderDual.toDual p) ↔ _
  rw [supPrime_iff_no_nontrivialJoinCover]
  refine ⟨fun h A hA ↦ h _ ((isNontrivialMeetCover_iff_dual p A).mp hA), fun h A hA ↦ ?_⟩
  let A' : Finset L := A.map OrderDual.ofDual.toEmbedding
  have hA' : A'.map OrderDual.toDual.toEmbedding = A := map_ofDual_toDual A
  exact h A' ((isNontrivialMeetCover_iff_dual p A').mpr (hA'.symm ▸ hA))

/-- If `a` is sup-irreducible and equals a finite nonempty join `s.sup' hs id`, then `a ∈ s`. -/
theorem supIrred_mem_of_sup'_eq {a : L} (ha : SupIrred a) {s : Finset L} (hs : s.Nonempty)
    (h : s.sup' hs id = a) : a ∈ s := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton b => exact (by simpa using h : b = a) ▸ Finset.mem_singleton_self b
  | cons b t _ ht ih =>
    rw [Finset.sup'_cons ht] at h
    rcases ha.2 h with rfl | hta
    · exact Finset.mem_cons_self b t
    · exact Finset.mem_cons_of_mem (ih hta)

/-- If `a` is inf-irreducible and equals a finite nonempty meet `s.inf' hs id`, then `a ∈ s`. -/
theorem infIrred_mem_of_inf'_eq {a : L} (ha : InfIrred a) {s : Finset L} (hs : s.Nonempty)
    (h : s.inf' hs id = a) : a ∈ s := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton b => exact (by simpa using h : b = a) ▸ Finset.mem_singleton_self b
  | cons b t _ ht ih =>
    rw [Finset.inf'_cons ht] at h
    rcases ha.2 h with rfl | hta
    · exact Finset.mem_cons_self b t
    · exact Finset.mem_cons_of_mem (ih hta)

/-- A non-minimal element `a` is sup-irreducible if and only if `{a}` is a minimal join cover
of `a`. -/
theorem supIrred_iff_isMinimalJoinCover_singleton {a : L} (hmin : ¬ IsMin a) :
    SupIrred a ↔ IsMinimalJoinCover a {a} := by
  classical
  refine ⟨fun ha ↦ ⟨(isJoinCover_singleton_iff a a).mpr le_rfl, fun B hB href ↦ ?_⟩,
    fun h ↦ ⟨hmin, fun b c hbc ↦ ?_⟩⟩
  · have hBne : B.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      exact hmin ((isJoinCover_empty_iff a).mp (hempty ▸ hB))
    have hsup_le : B.sup' hBne id ≤ a := Finset.sup'_le hBne id fun b hb ↦ by
      obtain ⟨x, hx, hbx⟩ := href b hb; exact (Finset.mem_singleton.mp hx) ▸ hbx
    exact Finset.singleton_subset_iff.mpr
      (supIrred_mem_of_sup'_eq ha hBne (le_antisymm hsup_le ((isJoinCover_iff_le_sup' hBne).mp hB)))
  · have hcov : IsJoinCover a {b, c} := (isJoinCover_pair_iff a b c).mpr hbc.ge
    have href : JoinCoverRefines {b, c} {a} := fun x hx ↦ ⟨a, Finset.mem_singleton_self a, by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact le_sup_left.trans hbc.le
      · rw [Finset.mem_singleton.mp hx']; exact le_sup_right.trans hbc.le⟩
    rcases Finset.mem_insert.mp (Finset.singleton_subset_iff.mp (h.2 {b, c} hcov href)) with
      hba | ha'
    · exact Or.inl hba.symm
    · exact Or.inr (Finset.mem_singleton.mp ha').symm

end Covers

/-! ### The `D`-Hierarchy and `D`-Rank -/

section DHierarchy

/-- The `k`-th level `D_k(L)` of the lower bounded hierarchy: `D_0(L)` consists of all sup-prime
elements (those with no nontrivial join cover), and `D_{k+1}(L)` consists of all elements every
nontrivial join cover of which refines to a join cover contained in `D_k(L)`. -/
def lowerDSet (L : Type*) [Lattice L] : ℕ → Set L
  | 0 => {a : L | ∀ A : Finset L, ¬ IsNontrivialJoinCover a A}
  | k + 1 => {a : L | ∀ V : Finset L, IsNontrivialJoinCover a V →
      ∃ U : Finset L, (↑U : Set L) ⊆ lowerDSet L k ∧ IsJoinCover a U ∧ JoinCoverRefines U V}

lemma lowerDSet_zero (L : Type*) [Lattice L] :
    lowerDSet L 0 = {a : L | ∀ A : Finset L, ¬ IsNontrivialJoinCover a A} := rfl

lemma lowerDSet_succ (L : Type*) [Lattice L] (k : ℕ) :
    lowerDSet L (k + 1) = {a : L | ∀ V : Finset L, IsNontrivialJoinCover a V →
      ∃ U : Finset L, (↑U : Set L) ⊆ lowerDSet L k ∧ IsJoinCover a U ∧ JoinCoverRefines U V} := rfl

@[simp, grind =]
lemma mem_lowerDSet_zero_iff {L : Type*} [Lattice L] {a : L} :
    a ∈ lowerDSet L 0 ↔ SupPrime a :=
  (supPrime_iff_no_nontrivialJoinCover a).symm

lemma mem_lowerDSet_succ_iff {L : Type*} [Lattice L] {k : ℕ} {a : L} :
    a ∈ lowerDSet L (k + 1) ↔
      ∀ V : Finset L, IsNontrivialJoinCover a V →
        ∃ U : Finset L, (↑U : Set L) ⊆ lowerDSet L k ∧ IsJoinCover a U ∧ JoinCoverRefines U V :=
  Iff.rfl

/-- Monotonicity of the lower `D`-hierarchy: `D_k(L) ⊆ D_{k+1}(L)`. -/
theorem lowerDSet_subset_succ (L : Type*) [Lattice L] (k : ℕ) :
    lowerDSet L k ⊆ lowerDSet L (k + 1) := by
  induction k with
  | zero => intro a ha V hV; exact (ha V hV).elim
  | succ k ih =>
    intro a ha V hV
    obtain ⟨U, hUsub, hUcov, hUref⟩ := ha V hV
    exact ⟨U, hUsub.trans ih, hUcov, hUref⟩

/-- Monotonicity of `D_k(L)` with respect to `k`. -/
theorem lowerDSet_mono (L : Type*) [Lattice L] {m n : ℕ} (h : m ≤ n) :
    lowerDSet L m ⊆ lowerDSet L n := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans (lowerDSet_subset_succ L _)

/-- Every minimal element of `L` belongs to `D_1(L)`. -/
theorem isMin_mem_lowerDSet_one {L : Type*} [Lattice L] {a : L} (hmin : IsMin a) :
    a ∈ lowerDSet L 1 := fun _ _ ↦
  ⟨∅, by simp, (isJoinCover_empty_iff a).mpr hmin, fun _ hx ↦ (Finset.notMem_empty _ hx).elim⟩

/-- The union `D(L) = ⋃ k, D_k(L)` of all levels of the lower `D`-hierarchy. -/
def lowerD (L : Type*) [Lattice L] : Set L := ⋃ k : ℕ, lowerDSet L k

lemma lowerD_def (L : Type*) [Lattice L] : lowerD L = ⋃ k : ℕ, lowerDSet L k := rfl

@[simp, grind =]
lemma mem_lowerD_iff {L : Type*} [Lattice L] {a : L} :
    a ∈ lowerD L ↔ ∃ k : ℕ, a ∈ lowerDSet L k := Set.mem_iUnion

/-- The `k`-th level `D_k^d(L)` of the upper bounded hierarchy, defined dually via meet covers. -/
def upperDSet (L : Type*) [Lattice L] : ℕ → Set L
  | 0 => {a : L | ∀ A : Finset L, ¬ IsNontrivialMeetCover a A}
  | k + 1 => {a : L | ∀ V : Finset L, IsNontrivialMeetCover a V →
      ∃ U : Finset L, (↑U : Set L) ⊆ upperDSet L k ∧ IsMeetCover a U ∧ MeetCoverRefines U V}

lemma upperDSet_zero (L : Type*) [Lattice L] :
    upperDSet L 0 = {a : L | ∀ A : Finset L, ¬ IsNontrivialMeetCover a A} := rfl

lemma upperDSet_succ (L : Type*) [Lattice L] (k : ℕ) :
    upperDSet L (k + 1) = {a : L | ∀ V : Finset L, IsNontrivialMeetCover a V →
      ∃ U : Finset L, (↑U : Set L) ⊆ upperDSet L k ∧ IsMeetCover a U ∧ MeetCoverRefines U V} := rfl

@[simp, grind =]
lemma mem_upperDSet_zero_iff {L : Type*} [Lattice L] {a : L} :
    a ∈ upperDSet L 0 ↔ InfPrime a :=
  (infPrime_iff_no_nontrivialMeetCover a).symm

/-- Order-dual correspondence between `upperDSet L k` and `lowerDSet Lᵒᵈ k`. -/
theorem mem_upperDSet_iff_dual {L : Type*} [Lattice L] :
    ∀ (k : ℕ) (a : L), a ∈ upperDSet L k ↔ OrderDual.toDual a ∈ lowerDSet Lᵒᵈ k
  | 0, a => by simp [mem_upperDSet_zero_iff, mem_lowerDSet_zero_iff]
  | k + 1, a => by
    refine ⟨fun ha V hV ↦ ?_, fun ha V hV ↦ ?_⟩
    · let V' : Finset L := V.map OrderDual.ofDual.toEmbedding
      obtain ⟨U, hUsub, hUcov, hUref⟩ :=
        ha V' ((isNontrivialMeetCover_iff_dual a V').mpr (map_ofDual_toDual V ▸ hV))
      refine ⟨U.map OrderDual.toDual.toEmbedding, fun x hx ↦ ?_,
        (isMeetCover_iff_isJoinCover_dual a U).mp hUcov,
        map_ofDual_toDual V ▸ (meetCoverRefines_iff_dual U V').mp hUref⟩
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
      exact (mem_upperDSet_iff_dual k u).mp (hUsub hu)
    · obtain ⟨U, hUsub, hUcov, hUref⟩ :=
        ha (V.map OrderDual.toDual.toEmbedding) ((isNontrivialMeetCover_iff_dual a V).mp hV)
      let U' : Finset L := U.map OrderDual.ofDual.toEmbedding
      refine ⟨U', fun u hu ↦ ?_,
        (isMeetCover_iff_isJoinCover_dual a U').mpr (map_ofDual_toDual U ▸ hUcov),
        (meetCoverRefines_iff_dual U' V).mpr (map_ofDual_toDual U ▸ hUref)⟩
      have hu' : OrderDual.toDual u ∈ U := by
        simpa [U'] using Finset.mem_map_of_mem OrderDual.toDual.toEmbedding (Finset.mem_coe.mp hu)
      exact (mem_upperDSet_iff_dual k u).mpr (hUsub hu')

/-- Monotonicity of the upper `D`-hierarchy: `D_k^d(L) ⊆ D_{k+1}^d(L)`. -/
theorem upperDSet_subset_succ (L : Type*) [Lattice L] (k : ℕ) :
    upperDSet L k ⊆ upperDSet L (k + 1) := fun _ ha ↦
  (mem_upperDSet_iff_dual (k + 1) _).mpr
    (lowerDSet_subset_succ Lᵒᵈ k ((mem_upperDSet_iff_dual k _).mp ha))

/-- The union `D^d(L) = ⋃ k, D_k^d(L)` of all levels of the upper `D`-hierarchy. -/
def upperD (L : Type*) [Lattice L] : Set L := ⋃ k : ℕ, upperDSet L k

lemma upperD_def (L : Type*) [Lattice L] : upperD L = ⋃ k : ℕ, upperDSet L k := rfl

@[simp, grind =]
lemma mem_upperD_iff {L : Type*} [Lattice L] {a : L} :
    a ∈ upperD L ↔ ∃ k : ℕ, a ∈ upperDSet L k := Set.mem_iUnion

theorem mem_upperD_iff_dual {L : Type*} [Lattice L] (a : L) :
    a ∈ upperD L ↔ OrderDual.toDual a ∈ lowerD Lᵒᵈ := by
  simp only [mem_upperD_iff, mem_lowerD_iff, mem_upperDSet_iff_dual]

theorem upperD_eq_univ_iff_lowerD_dual {L : Type*} [Lattice L] :
    upperD L = Set.univ ↔ lowerD Lᵒᵈ = Set.univ := by
  simp only [Set.eq_univ_iff_forall, mem_upperD_iff_dual]
  exact ⟨fun h a ↦ h (OrderDual.ofDual a), fun h a ↦ h (OrderDual.toDual a)⟩

/-- In any lattice, if `a, b ∈ D_k(L)` then `a ⊔ b ∈ D_{k+1}(L)`. -/
theorem sup_mem_lowerDSet_succ {L : Type*} [Lattice L] {k : ℕ} {a b : L}
    (ha : a ∈ lowerDSet L k) (hb : b ∈ lowerDSet L k) : a ⊔ b ∈ lowerDSet L (k + 1) := by
  classical
  intro V ⟨hVcov, _⟩
  have hpart : ∀ x : L, x ∈ lowerDSet L k → IsJoinCover x V →
      ∃ U : Finset L, (↑U : Set L) ⊆ lowerDSet L k ∧ IsJoinCover x U ∧ JoinCoverRefines U V := by
    intro x hx hxV
    by_cases htriv : ∃ v ∈ V, x ≤ v
    · obtain ⟨v, hv, hxv⟩ := htriv
      exact ⟨{x}, by simpa using hx, (isJoinCover_singleton_iff x x).mpr le_rfl,
        fun y hy ↦ ⟨v, hv, (Finset.mem_singleton.mp hy) ▸ hxv⟩⟩
    · push Not at htriv
      cases k with
      | zero => exact (hx V ⟨hxV, htriv⟩).elim
      | succ m =>
        obtain ⟨U, hUsub, hUcov, hUref⟩ := hx V ⟨hxV, htriv⟩
        exact ⟨U, hUsub.trans (lowerDSet_subset_succ L m), hUcov, hUref⟩
  obtain ⟨Ua, hUa_sub, hUa_cov, hUa_ref⟩ := hpart a ha (hVcov.mono_left le_sup_left)
  obtain ⟨Ub, hUb_sub, hUb_cov, hUb_ref⟩ := hpart b hb (hVcov.mono_left le_sup_right)
  refine ⟨Ua ∪ Ub, fun u hu ↦ ?_, hUa_cov.sup hUb_cov, fun u hu ↦ ?_⟩
  · rcases Finset.mem_union.mp (Finset.mem_coe.mp hu) with h | h
    · exact hUa_sub h
    · exact hUb_sub h
  · rcases Finset.mem_union.mp hu with h | h
    · exact hUa_ref u h
    · exact hUb_ref u h

/-- In a `(W)`-lattice, if `a, b ∈ D_k(L)` then `a ⊓ b ∈ D_{k+1}(L)`. -/
theorem SatisfiesWhitman.inf_mem_lowerDSet_succ {L : Type*} [Lattice L]
    (hW : SatisfiesWhitman L) {k : ℕ} {a b : L}
    (ha : a ∈ lowerDSet L k) (hb : b ∈ lowerDSet L k) : a ⊓ b ∈ lowerDSet L (k + 1) := by
  classical
  by_cases hmin : IsMin (a ⊓ b)
  · exact lowerDSet_mono L (Nat.succ_le_succ (Nat.zero_le k)) (isMin_mem_lowerDSet_one hmin)
  · intro V ⟨hVcov, hVnt⟩
    have hVne : V.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      exact hmin ((isJoinCover_empty_iff (a ⊓ b)).mp (hempty ▸ hVcov))
    have hle : ({a, b} : Finset L).inf' (Finset.insert_nonempty a {b}) id ≤ V.sup' hVne id := by
      simpa using (isJoinCover_iff_le_sup' hVne).mp hVcov
    rcases hW.inf'_le_sup' (Finset.insert_nonempty a {b}) hVne id id hle with
      ⟨x, hx, hxV⟩ | ⟨v, hv, hinfv⟩
    · have hxab : x = a ∨ x = b := by simpa using hx
      have hxD : x ∈ lowerDSet L k := hxab.elim (fun h ↦ h ▸ ha) (fun h ↦ h ▸ hb)
      have hxle : a ⊓ b ≤ x := hxab.elim (fun h ↦ h ▸ inf_le_left) (fun h ↦ h ▸ inf_le_right)
      have hxnt : IsNontrivialJoinCover x V :=
        ⟨(isJoinCover_iff_le_sup' hVne).mpr hxV, fun v hv hxv ↦ hVnt v hv (hxle.trans hxv)⟩
      cases k with
      | zero => exact (hxD V hxnt).elim
      | succ m =>
        obtain ⟨U, hUsub, hUcov, hUref⟩ := hxD V hxnt
        exact ⟨U, hUsub.trans (lowerDSet_subset_succ L m), hUcov.mono_left hxle, hUref⟩
    · exact (hVnt v hv (by simpa using hinfv)).elim

/-- The `D`-rank of an element `a ∈ L` in `ℕ∞`: the least `k : ℕ` with `a ∈ D_k(L)` if
`a ∈ D(L)`, and `⊤` otherwise. -/
noncomputable def dRank {L : Type*} [Lattice L] (a : L) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ n : ℕ, k = (n : ℕ∞) ∧ a ∈ lowerDSet L n}

lemma dRank_def {L : Type*} [Lattice L] (a : L) :
    dRank a = sInf {k : ℕ∞ | ∃ n : ℕ, k = (n : ℕ∞) ∧ a ∈ lowerDSet L n} := rfl

@[simp, grind =]
lemma dRank_ne_top_iff {L : Type*} [Lattice L] {a : L} : dRank a ≠ ⊤ ↔ a ∈ lowerD L := by
  rw [dRank_def, ne_eq, sInf_eq_top, mem_lowerD_iff]
  push Not
  exact ⟨fun ⟨_, ⟨k, rfl, hk⟩, _⟩ ↦ ⟨k, hk⟩,
    fun ⟨k, hk⟩ ↦ ⟨(k : ℕ∞), ⟨k, rfl, hk⟩, ENat.natCast_ne_top k⟩⟩

@[simp, grind =]
lemma dRank_le_coe_iff {L : Type*} [Lattice L] {a : L} {k : ℕ} :
    dRank a ≤ (k : ℕ∞) ↔ a ∈ lowerDSet L k := by
  refine ⟨fun h ↦ ?_, fun hk ↦ sInf_le ⟨k, rfl, hk⟩⟩
  by_contra hnot
  have hk_top : dRank a = ⊤ ∨ ∃ n : ℕ, (n : ℕ∞) = dRank a ∧ n ≤ k := by
    cases hd : dRank a with
    | top => exact Or.inl rfl
    | coe n => exact Or.inr ⟨n, rfl, ENat.natCast_le_natCast.mp (hd ▸ h)⟩
  rcases hk_top with htop | ⟨n, hn, hnk⟩
  · simp [htop] at h
  · have hmem : a ∈ lowerD L := dRank_ne_top_iff.mp (hn ▸ ENat.natCast_ne_top n)
    classical
    let m := Nat.find (mem_lowerD_iff.mp hmem)
    have hm_spec : a ∈ lowerDSet L m := Nat.find_spec (mem_lowerD_iff.mp hmem)
    have hle_m : (m : ℕ∞) ≤ dRank a := le_sInf fun x ⟨r, hr, hrx⟩ ↦ by
      rw [hr, ENat.natCast_le_natCast]
      exact Nat.find_min' (mem_lowerD_iff.mp hmem) hrx
    have hm_le_n : m ≤ n := ENat.natCast_le_natCast.mp (hle_m.trans hn.symm.le)
    exact hnot (lowerDSet_mono L (hm_le_n.trans hnk) hm_spec)

@[simp, grind =]
lemma dRank_eq_zero_iff {L : Type*} [Lattice L] {a : L} : dRank a = 0 ↔ SupPrime a := by
  have h0 : dRank a = 0 ↔ dRank a ≤ ((0 : ℕ) : ℕ∞) := by
    cases dRank a with
    | top => simp
    | coe n =>
      change (n : ℕ∞) = ((0 : ℕ) : ℕ∞) ↔ (n : ℕ∞) ≤ ((0 : ℕ) : ℕ∞)
      rw [ENat.natCast_le_natCast, ENat.natCast_inj]; omega
  rw [h0, dRank_le_coe_iff, mem_lowerDSet_zero_iff]

end DHierarchy

/-! ### Join Dependency Relation `u D v` -/

section JoinDependency

private lemma exists_lt_of_not_isMin {L : Type*} [Lattice L] {v : L} (h : ¬ IsMin v) :
    ∃ s : L, s < v := by
  by_contra hnone; push Not at hnone
  refine h fun x hxv ↦ ?_
  by_contra hnvx; exact hnone x (lt_of_le_of_ne hxv (fun heq ↦ hnvx heq.ge))

/-- The **join dependency relation** `u D v` on a lattice `L`: `u ≠ v`, `v` is sup-irreducible,
and there exists `q ∈ L` such that `u ≤ v ⊔ q` while `u ≰ s ⊔ q` for every `s < v`. -/
def JoinDep (L : Type*) [Lattice L] (u v : L) : Prop :=
  u ≠ v ∧ SupIrred v ∧ ∃ q : L, u ≤ v ⊔ q ∧ ∀ s : L, s < v → ¬ u ≤ s ⊔ q

lemma joinDep_def (L : Type*) [Lattice L] (u v : L) :
    JoinDep L u v ↔
      u ≠ v ∧ SupIrred v ∧ ∃ q : L, u ≤ v ⊔ q ∧ ∀ s : L, s < v → ¬ u ≤ s ⊔ q := Iff.rfl

@[simp, grind =]
lemma joinDep_iff {L : Type*} [Lattice L] {u v : L} :
    JoinDep L u v ↔
      u ≠ v ∧ SupIrred v ∧ ∃ q : L, u ≤ v ⊔ q ∧ ∀ s : L, s < v → ¬ u ≤ s ⊔ q := Iff.rfl

/-- If `u D v`, then `u ≰ v`. -/
theorem JoinDep.not_le {L : Type*} [Lattice L] {u v : L} (h : JoinDep L u v) : ¬ u ≤ v :=
  fun huv ↦ let ⟨hne, _, _, _, hstrict⟩ := h; hstrict u (lt_of_le_of_ne huv hne) le_sup_left

/-- If `u D v` with witness `q`, then `{v, q}` is a nontrivial join cover of `u`. -/
theorem JoinDep.nontrivialJoinCover {L : Type*} [Lattice L] {u v q : L} [DecidableEq L]
    (h : JoinDep L u v) (hle : u ≤ v ⊔ q) (hstrict : ∀ s : L, s < v → ¬ u ≤ s ⊔ q) :
    IsNontrivialJoinCover u {v, q} := by
  refine ⟨(isJoinCover_pair_iff u v q).mpr hle, fun a ha ↦ ?_⟩
  rcases Finset.mem_insert.mp ha with rfl | ha'
  · exact h.not_le
  · rw [Finset.mem_singleton.mp ha']
    intro huq; obtain ⟨s, hsv⟩ := exists_lt_of_not_isMin h.2.1.1
    exact hstrict s hsv (huq.trans le_sup_right)

/-- Every sup-irreducible member of a minimal nontrivial join cover of `a` is join-dependent on
`a`. -/
theorem IsMinimalJoinCover.joinDep_of_mem {L : Type*} [Lattice L] {a b : L} {U : Finset L}
    (hmin : IsMinimalJoinCover a U) (hnt : IsNontrivialJoinCover a U)
    (hb : b ∈ U) (hb_irred : SupIrred b) : JoinDep L a b := by
  classical
  have herase_ne : (U.erase b).Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hUeq : U = {b} := by rw [← Finset.insert_erase hb, hempty]; rfl
    exact hnt.2 b hb ((isJoinCover_singleton_iff a b).mp (hUeq ▸ hmin.1))
  let q : L := (U.erase b).sup' herase_ne id
  refine ⟨fun h ↦ hnt.2 b hb h.le, hb_irred, q, ?_, fun s hsv hle ↦ ?_⟩
  · have hUne : U.Nonempty := ⟨b, hb⟩
    have hsup : U.sup' hUne id = b ⊔ q := by
      change U.sup' hUne id = id b ⊔ (U.erase b).sup' herase_ne id
      rw [← Finset.sup'_insert herase_ne id (b := b)]
      exact Finset.sup'_congr hUne (Finset.insert_erase hb).symm fun _ _ ↦ rfl
    exact hsup ▸ (isJoinCover_iff_le_sup' hUne).mp hmin.1
  · let B : Finset L := insert s (U.erase b)
    have hBcov : IsJoinCover a B := by
      rw [isJoinCover_iff_le_sup' (Finset.insert_nonempty s (U.erase b)),
        Finset.sup'_insert herase_ne id]
      exact hle
    have hBref : JoinCoverRefines B U := fun x hx ↦
      (Finset.mem_insert.mp hx).elim (fun h ↦ ⟨b, hb, h ▸ hsv.le⟩)
        fun hx' ↦ ⟨x, Finset.mem_of_mem_erase hx', le_rfl⟩
    rcases Finset.mem_insert.mp (hmin.2 B hBcov hBref hb) with hbs | hb'
    · exact hsv.ne' hbs
    · exact (Finset.notMem_erase b U) hb'

/-- If `a D b` with witness `q`, then any join cover `U` of `a` refining `{b, q}` contains `b`. -/
theorem JoinDep.mem_of_refines {L : Type*} [Lattice L] {a b q : L} {U : Finset L} [DecidableEq L]
    (h : JoinDep L a b) (hstrict : ∀ s : L, s < b → ¬ a ≤ s ⊔ q)
    (hUcov : IsJoinCover a U) (hUref : JoinCoverRefines U {b, q}) : b ∈ U := by
  classical
  let Ub : Finset L := U.filter (· ≤ b)
  by_cases hUb : Ub.Nonempty
  · have hle_b : Ub.sup' hUb id ≤ b := Finset.sup'_le hUb id fun _ hx ↦ (Finset.mem_filter.mp hx).2
    have ha_le : a ≤ Ub.sup' hUb id ⊔ q := hUcov _ fun u hu ↦ by
      by_cases hub : u ≤ b
      · exact (Finset.le_sup' id (Finset.mem_filter.mpr ⟨hu, hub⟩)).trans le_sup_left
      · obtain ⟨y, hy, huy⟩ := hUref u hu
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact (hub huy).elim
        · exact ((Finset.mem_singleton.mp hy') ▸ huy).trans le_sup_right
    have heq_b : Ub.sup' hUb id = b :=
      hle_b.eq_or_lt.resolve_right fun hlt ↦ hstrict _ hlt ha_le
    exact (Finset.mem_filter.mp (supIrred_mem_of_sup'_eq h.2.1 hUb heq_b)).1
  · exfalso; rw [Finset.not_nonempty_iff_eq_empty] at hUb
    have haq : a ≤ q := hUcov q fun u hu ↦ by
      obtain ⟨y, hy, huy⟩ := hUref u hu
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact (Finset.notMem_empty u (hUb ▸ Finset.mem_filter.mpr ⟨hu, huy⟩)).elim
      · exact (Finset.mem_singleton.mp hy') ▸ huy
    obtain ⟨s, hsb⟩ := exists_lt_of_not_isMin h.2.1.1
    exact hstrict s hsb (haq.trans le_sup_right)

/-- No element of `D_0(L)` can stand on the left of `JoinDep`. -/
theorem JoinDep.not_mem_lowerDSet_zero {L : Type*} [Lattice L] {a b : L} (h : JoinDep L a b) :
    a ∉ lowerDSet L 0 := by
  classical
  intro ha0; have ⟨_, _, q, hle, hstrict⟩ := h
  exact ha0 {b, q} (JoinDep.nontrivialJoinCover h hle hstrict)

/-- If `a ∈ D_k(L)` and `a D b`, then `b ∈ D_{k-1}(L)`. -/
theorem JoinDep.mem_lowerDSet_pred {L : Type*} [Lattice L] {a b : L} {k : ℕ}
    (ha : a ∈ lowerDSet L k) (h : JoinDep L a b) : b ∈ lowerDSet L (k - 1) := by
  classical
  cases k with
  | zero => exact (h.not_mem_lowerDSet_zero ha).elim
  | succ m =>
    have ⟨_, _, q, hle, hstrict⟩ := h
    obtain ⟨U, hUsub, hUcov, hUref⟩ := ha {b, q} (JoinDep.nontrivialJoinCover h hle hstrict)
    exact hUsub (JoinDep.mem_of_refines h hstrict hUcov hUref)

/-- If `a ∈ D(L)` and `a D b`, then `b ∈ D(L)` and `dRank b < dRank a`. -/
theorem JoinDep.dRank_lt {L : Type*} [Lattice L] {a b : L} (ha : a ∈ lowerD L)
    (h : JoinDep L a b) : dRank b < dRank a := by
  classical
  have hspec := Nat.find_spec (mem_lowerD_iff.mp ha)
  set k := Nat.find (mem_lowerD_iff.mp ha) with hk_def
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ h.not_mem_lowerDSet_zero (hk0 ▸ hspec)
  have hrb : dRank b ≤ ((k - 1 : ℕ) : ℕ∞) := dRank_le_coe_iff.mpr (h.mem_lowerDSet_pred hspec)
  have hra : (k : ℕ∞) ≤ dRank a := le_sInf fun x ⟨r, hr, hrx⟩ ↦ by
    rw [hr, ENat.natCast_le_natCast]
    exact hk_def ▸ Nat.find_min' (mem_lowerD_iff.mp ha) hrx
  exact lt_of_le_of_lt hrb
    (lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (Nat.sub_lt hkpos Nat.one_pos)) hra)

/-- If `D(L) = Set.univ`, there is no infinite `D`-chain `f 0 D f 1 D f 2 D ⋯`. -/
theorem not_exists_infinite_joinDep_chain {L : Type*} [Lattice L] (hD : lowerD L = Set.univ) :
    ¬ ∃ f : ℕ → L, ∀ n : ℕ, JoinDep L (f n) (f (n + 1)) := by
  rintro ⟨f, hf⟩
  have hmem : ∀ n : ℕ, f n ∈ lowerD L := fun n ↦ hD.symm ▸ Set.mem_univ (f n)
  have hfin : ∀ n : ℕ, ((dRank (f n)).toNat : ℕ∞) = dRank (f n) :=
    fun n ↦ ENat.natCast_toNat (dRank_ne_top_iff.mpr (hmem n))
  have hnat : ∀ n : ℕ, (dRank (f (n + 1))).toNat < (dRank (f n)).toNat := fun n ↦ by
    have hlt := (hf n).dRank_lt (hmem n)
    rwa [← hfin (n + 1), ← hfin n, ENat.natCast_lt_natCast] at hlt
  have hdesc : ∀ k n : ℕ, (dRank (f n)).toNat = k → False := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih => exact fun n hn ↦ ih _ (hn ▸ hnat n) (n + 1) rfl
  exact hdesc _ 0 rfl

end JoinDependency

/-! ### Finite Generation and Minimal Join Cover Refinement -/

section MinimalRefinement

/-- A lattice `L` is **finitely generated** if there exists a finite subset `s : Finset L` such
that `FreeLattice.lift Subtype.val : FreeLattice s → L` is surjective. -/
def IsFinitelyGenerated (L : Type*) [Lattice L] : Prop :=
  ∃ s : Finset L, Function.Surjective (FreeLattice.lift (Subtype.val : s → L))

lemma isFinitelyGenerated_def (L : Type*) [Lattice L] :
    IsFinitelyGenerated L ↔
      ∃ s : Finset L, Function.Surjective (FreeLattice.lift (Subtype.val : s → L)) := Iff.rfl

/-- Every finite lattice is finitely generated. -/
theorem IsFinitelyGenerated.of_finite {L : Type*} [Lattice L] [Finite L] :
    IsFinitelyGenerated L := by
  classical
  let _ := Fintype.ofFinite L
  exact ⟨Finset.univ, fun x ↦ ⟨FreeLattice.of ⟨x, Finset.mem_univ x⟩, rfl⟩⟩

/-- Every free lattice on a finite type is finitely generated. -/
theorem IsFinitelyGenerated.freeLattice {α : Type*} [Finite α] :
    IsFinitelyGenerated (FreeLattice α) := by
  classical
  let _ := Fintype.ofFinite α
  refine ⟨Finset.univ.image FreeLattice.of, fun x ↦ ?_⟩
  let g : LatticeHom (FreeLattice α) (FreeLattice (Finset.univ.image FreeLattice.of)) :=
    FreeLattice.lift fun a ↦ FreeLattice.of ⟨FreeLattice.of a,
      Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
  have hcomp : (FreeLattice.lift (Subtype.val : (Finset.univ.image FreeLattice.of) →
      FreeLattice α)).comp g = LatticeHom.id (FreeLattice α) := by ext a; simp [g]
  exact ⟨g x, DFunLike.congr_fun hcomp x⟩

/-- Canonical order-reversing involution on `FreeLattice α` fixing every generator. -/
def freeLatticeDualHom (α : Type*) : LatticeHom (FreeLattice α) (FreeLattice α)ᵒᵈ :=
  FreeLattice.lift fun a ↦ OrderDual.toDual (FreeLattice.of a)

@[simp, grind =]
lemma freeLatticeDualHom_of {α : Type*} (a : α) :
    freeLatticeDualHom α (FreeLattice.of a) = OrderDual.toDual (FreeLattice.of a) := rfl

/-- The dual involution `freeLatticeDualHom α` is bijective. -/
theorem freeLatticeDualHom_bijective (α : Type*) : Function.Bijective (freeLatticeDualHom α) := by
  let inv : LatticeHom (FreeLattice α)ᵒᵈ (FreeLattice α) :=
    LatticeHom.dual.symm (freeLatticeDualHom α)
  have hleft : inv.comp (freeLatticeDualHom α) = LatticeHom.id (FreeLattice α) := by ext a; rfl
  have hright : (freeLatticeDualHom α).comp inv = LatticeHom.id (FreeLattice α)ᵒᵈ := by
    apply LatticeHom.dual.symm.injective; ext a; rfl
  exact Function.bijective_iff_has_inverse.mpr
    ⟨inv, fun x ↦ DFunLike.congr_fun hleft x, fun x ↦ DFunLike.congr_fun hright x⟩

/-- The order dual of a finitely generated lattice is finitely generated. -/
theorem IsFinitelyGenerated.dual {L : Type*} [Lattice L] (h : IsFinitelyGenerated L) :
    IsFinitelyGenerated Lᵒᵈ := by
  obtain ⟨s, hs⟩ := h
  refine ⟨s.map OrderDual.toDual.toEmbedding, fun y ↦ ?_⟩
  obtain ⟨w, hw⟩ := hs (OrderDual.ofDual y)
  let e : LatticeHom (FreeLattice s)ᵒᵈ (FreeLattice (s.map OrderDual.toDual.toEmbedding)) :=
    (FreeLattice.map (fun x : s ↦ (⟨OrderDual.toDual x.val, Finset.mem_map_of_mem _ x.property⟩ :
      s.map OrderDual.toDual.toEmbedding))).comp (LatticeHom.dual.symm (freeLatticeDualHom s))
  have hcomm :
      (FreeLattice.lift (Subtype.val : (s.map OrderDual.toDual.toEmbedding) → Lᵒᵈ)).comp e =
      LatticeHom.dual (FreeLattice.lift (Subtype.val : s → L)) := by
    apply LatticeHom.dual.symm.injective; ext a; rfl
  exact ⟨e (OrderDual.toDual w),
    (DFunLike.congr_fun hcomm (OrderDual.toDual w)).trans (congrArg OrderDual.toDual hw)⟩

private def finsetSupClosure {L : Type*} [Lattice L] [DecidableEq L] (S : Finset L) : Finset L :=
  S.powerset.attach.biUnion fun T ↦ if h : T.val.Nonempty then {T.val.sup' h id} else ∅

private lemma mem_finsetSupClosure {L : Type*} [Lattice L] [DecidableEq L] {S T : Finset L}
    (hTS : T ⊆ S) (hT : T.Nonempty) : T.sup' hT id ∈ finsetSupClosure S := by
  simp only [finsetSupClosure, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨T, Finset.mem_powerset.mpr hTS, by simp [hT]⟩

private def finsetInfClosure {L : Type*} [Lattice L] [DecidableEq L] (S : Finset L) : Finset L :=
  S.powerset.attach.biUnion fun T ↦ if h : T.val.Nonempty then {T.val.inf' h id} else ∅

private lemma mem_finsetInfClosure {L : Type*} [Lattice L] [DecidableEq L] {S T : Finset L}
    (hTS : T ⊆ S) (hT : T.Nonempty) : T.inf' hT id ∈ finsetInfClosure S := by
  simp only [finsetInfClosure, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨T, Finset.mem_powerset.mpr hTS, by simp [hT]⟩

private lemma finset_exists_min {α : Type*} (s : Finset α) (f : α → ℕ) (hs : s.Nonempty) :
    ∃ a ∈ s, ∀ b ∈ s, f a ≤ f b := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, Finset.mem_singleton_self a, fun b hb ↦ by simp_all⟩
  | cons a t _ _ ih =>
    obtain ⟨m, hm, hmin⟩ := ih
    rcases le_total (f a) (f m) with hle | hle
    · exact ⟨a, Finset.mem_cons_self a t, fun b hb ↦ (Finset.mem_cons.mp hb).elim
        (fun h ↦ h ▸ le_rfl) fun hb' ↦ hle.trans (hmin b hb')⟩
    · exact ⟨m, Finset.mem_cons_of_mem hm, fun b hb ↦ (Finset.mem_cons.mp hb).elim
        (fun h ↦ h ▸ hle) fun hb' ↦ hmin b hb'⟩

private lemma lowerDSet_finite_aux {L : Type*} [Lattice L]
    {s : Finset L} (hs : Function.Surjective (FreeLattice.lift (Subtype.val : s → L))) :
    ∀ k : ℕ, ∃ F : Finset L, ∀ a : L, a ∈ lowerDSet L k → a ∈ F := by
  classical
  intro k
  induction k with
  | zero =>
    refine ⟨finsetInfClosure s, fun a ha ↦ ?_⟩
    obtain ⟨w, hw⟩ := hs a
    refine FreeLattice.ind (fun t hw ↦ ?_) w hw
    let Sa : Finset L := s.filter (a ≤ ·)
    have hterm : ∀ r : LatticeTerm s, a ≤ r.eval Subtype.val →
        ∃ hSa : Sa.Nonempty, Sa.inf' hSa id ≤ r.eval Subtype.val := by
      intro r
      induction r with
      | var x =>
        intro hax
        have hx : x.val ∈ Sa := Finset.mem_filter.mpr ⟨x.property, hax⟩
        exact ⟨⟨x.val, hx⟩, Finset.inf'_le id hx⟩
      | sup r₁ r₂ ih₁ ih₂ =>
        intro hle
        rcases ((mem_lowerDSet_zero_iff).mp ha).2 hle with h₁ | h₂
        · obtain ⟨hSa, hle₁⟩ := ih₁ h₁; exact ⟨hSa, hle₁.trans le_sup_left⟩
        · obtain ⟨hSa, hle₂⟩ := ih₂ h₂; exact ⟨hSa, hle₂.trans le_sup_right⟩
      | inf r₁ r₂ ih₁ ih₂ =>
        intro hle
        obtain ⟨hSa, hle₁⟩ := ih₁ (hle.trans inf_le_left)
        obtain ⟨_, hle₂⟩ := ih₂ (hle.trans inf_le_right)
        exact ⟨hSa, le_inf hle₁ hle₂⟩
    obtain ⟨hSa, hle⟩ := hterm t hw.ge
    have hge : a ≤ Sa.inf' hSa id := Finset.le_inf' hSa id fun _ hx ↦ (Finset.mem_filter.mp hx).2
    rw [le_antisymm hge (hle.trans hw.le)]
    exact mem_finsetInfClosure (Finset.filter_subset _ s) hSa
  | succ k ih =>
    obtain ⟨Fk, hFk⟩ := ih
    let M : Finset L := s ∪ finsetSupClosure Fk
    refine ⟨finsetInfClosure M, fun a ha ↦ ?_⟩
    obtain ⟨w, hw⟩ := hs a
    refine FreeLattice.ind (fun t hw ↦ ?_) w hw
    by_cases hmin : IsMin a
    · obtain ⟨x, _⟩ := t.vars_nonempty
      have hsne : s.Nonempty := ⟨x.val, x.property⟩
      have heq : a = s.inf' hsne id := by
        refine le_antisymm (Finset.le_inf' hsne id fun x _ ↦
          (hmin (inf_le_left (b := x))).trans inf_le_right) ?_
        have h1 : s.inf' hsne id ≤ (t.vars.image Subtype.val).inf' (t.vars_nonempty.image _) id :=
          Finset.inf'_mono id (fun _ hx ↦ let ⟨y, _, h⟩ := Finset.mem_image.mp hx; h ▸ y.property) _
        rw [Finset.inf'_image] at h1
        exact h1.trans ((LatticeTerm.inf'_vars_le_eval (Subtype.val : s → L) t).trans hw.le)
      rw [heq]; exact mem_finsetInfClosure Finset.subset_union_left hsne
    · let Ma : Finset L := M.filter (a ≤ ·)
      have hterm : ∀ r : LatticeTerm s, a ≤ r.eval Subtype.val →
          ∃ hMa : Ma.Nonempty, Ma.inf' hMa id ≤ r.eval Subtype.val := by
        intro r
        induction r with
        | var x =>
          intro hax
          have hx : x.val ∈ Ma := Finset.mem_filter.mpr ⟨Finset.mem_union_left _ x.property, hax⟩
          exact ⟨⟨x.val, hx⟩, Finset.inf'_le id hx⟩
        | inf r₁ r₂ ih₁ ih₂ =>
          intro hle
          obtain ⟨hMa, hle₁⟩ := ih₁ (hle.trans inf_le_left)
          obtain ⟨_, hle₂⟩ := ih₂ (hle.trans inf_le_right)
          exact ⟨hMa, le_inf hle₁ hle₂⟩
        | sup r₁ r₂ ih₁ ih₂ =>
          intro hle
          by_cases h₁ : a ≤ r₁.eval Subtype.val
          · obtain ⟨hMa, hle₁⟩ := ih₁ h₁; exact ⟨hMa, hle₁.trans le_sup_left⟩
          · by_cases h₂ : a ≤ r₂.eval Subtype.val
            · obtain ⟨hMa, hle₂⟩ := ih₂ h₂; exact ⟨hMa, hle₂.trans le_sup_right⟩
            · have hnt : IsNontrivialJoinCover a {r₁.eval Subtype.val, r₂.eval Subtype.val} :=
                ⟨(isJoinCover_pair_iff _ _ _).mpr hle, fun y hy ↦ by
                  rcases Finset.mem_insert.mp hy with rfl | hy' <;> simp_all⟩
              obtain ⟨U, hUsub, hUcov, hUref⟩ := ha _ hnt
              have hUne : U.Nonempty := by
                by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
                exact hmin ((isJoinCover_empty_iff a).mp (hempty ▸ hUcov))
              let m : L := U.sup' hUne id
              have hmMa : m ∈ Ma := Finset.mem_filter.mpr ⟨Finset.mem_union_right _
                (mem_finsetSupClosure (fun u hu ↦ hFk u (hUsub hu)) hUne),
                (isJoinCover_iff_le_sup' hUne).mp hUcov⟩
              have hmle : m ≤ r₁.eval Subtype.val ⊔ r₂.eval Subtype.val :=
                Finset.sup'_le hUne id fun u hu ↦ by
                  obtain ⟨y, hy, huy⟩ := hUref u hu
                  rcases Finset.mem_insert.mp hy with rfl | hy'
                  · exact huy.trans le_sup_left
                  · exact ((Finset.mem_singleton.mp hy') ▸ huy).trans le_sup_right
              exact ⟨⟨m, hmMa⟩, (Finset.inf'_le id hmMa).trans hmle⟩
      obtain ⟨hMa, hle⟩ := hterm t hw.ge
      have hge : a ≤ Ma.inf' hMa id := Finset.le_inf' hMa id fun _ hx ↦ (Finset.mem_filter.mp hx).2
      rw [le_antisymm hge (hle.trans hw.le)]
      exact mem_finsetInfClosure (Finset.filter_subset _ M) hMa

/-- In any finitely generated lattice `L`, every level `D_k(L)` is finite. -/
theorem lowerDSet_finite {L : Type*} [Lattice L] (hfg : IsFinitelyGenerated L) (k : ℕ) :
    (lowerDSet L k).Finite := by
  classical
  obtain ⟨_, hs⟩ := hfg; obtain ⟨F, hF⟩ := lowerDSet_finite_aux hs k
  exact F.finite_toSet.subset hF

/-- Nontrivial minimal join cover refinement property in finitely generated lattices:
if `a ∈ D_{k+1}(L)` and `V` is a nontrivial join cover of `a`, then `V` refines to a minimal join
cover `U` of `a` contained in `D_k(L)`. -/
theorem exists_minimalJoinCover_refines_nontrivial {L : Type*} [Lattice L]
    (hfg : IsFinitelyGenerated L) {k : ℕ} {a : L} (ha : a ∈ lowerDSet L (k + 1))
    {V : Finset L} (hV : IsNontrivialJoinCover a V) :
    ∃ U : Finset L, (↑U : Set L) ⊆ lowerDSet L k ∧ IsMinimalJoinCover a U ∧
      JoinCoverRefines U V := by
  classical
  obtain ⟨_, hs⟩ := hfg; obtain ⟨Fk, hFk⟩ := lowerDSet_finite_aux hs k
  let fam : Finset (Finset L) :=
    Fk.powerset.filter fun U ↦ (↑U : Set L) ⊆ lowerDSet L k ∧ IsJoinCover a U ∧
      JoinCoverRefines U V
  have hfam_ne : fam.Nonempty :=
    let ⟨U₀, hU₀sub, hU₀cov, hU₀ref⟩ := ha V hV
    ⟨U₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun u hu ↦ hFk u (hU₀sub hu),
      hU₀sub, hU₀cov, hU₀ref⟩⟩
  obtain ⟨U₀, hU₀, hU₀_min⟩ := finset_exists_min fam
    (fun U ↦ (fam.filter fun W ↦ JoinCoverRefines W U).card) hfam_ne
  let subFam : Finset (Finset L) := fam.filter fun U ↦ JoinCoverRefines U U₀
  obtain ⟨U, hUsub, hUcard⟩ := finset_exists_min subFam Finset.card
    ⟨U₀, Finset.mem_filter.mpr ⟨hU₀, JoinCoverRefines.refl U₀⟩⟩
  have hUfam : U ∈ fam := (Finset.mem_filter.mp hUsub).1
  have hUref0 : JoinCoverRefines U U₀ := (Finset.mem_filter.mp hUsub).2
  obtain ⟨hU_D, hU_cov, hU_refV⟩ := (Finset.mem_filter.mp hUfam).2
  have hU_anti : ∀ x ∈ U, ∀ y ∈ U, x ≤ y → x = y := by
    intro x hx y hy hxy; by_contra hne
    have hcov' : IsJoinCover a (U.erase x) := fun u hu ↦ hU_cov u fun z hz ↦
      if hzx : z = x then hzx ▸ hxy.trans (hu y (Finset.mem_erase.mpr ⟨Ne.symm hne, hy⟩))
      else hu z (Finset.mem_erase.mpr ⟨hzx, hz⟩)
    have herase_sub : U.erase x ⊆ U := Finset.erase_subset x U
    have hle := hUcard (U.erase x) (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (herase_sub.trans (Finset.mem_powerset.mp (Finset.mem_filter.mp hUfam).1)),
        (Finset.coe_subset.mpr herase_sub).trans hU_D, hcov',
        (JoinCoverRefines.of_subset herase_sub).trans hU_refV⟩,
       (JoinCoverRefines.of_subset herase_sub).trans hUref0⟩)
    have hlt := Finset.card_erase_lt_of_mem hx
    omega
  refine ⟨U, hU_D, ⟨hU_cov, fun B hBcov hBref ↦ ?_⟩, hU_refV⟩
  have hBnt : IsNontrivialJoinCover a B := ⟨hBcov, fun b hb hab ↦
    let ⟨u, hu, hbu⟩ := hBref b hb; let ⟨v, hv, huv⟩ := hU_refV u hu
    hV.2 v hv (hab.trans (hbu.trans huv))⟩
  obtain ⟨W, hW_D, hW_cov, hW_refB⟩ := ha B hBnt
  have hW_ref0 : JoinCoverRefines W U₀ := (hW_refB.trans hBref).trans hUref0
  have hW_fam : W ∈ fam := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr fun w hw ↦ hFk w (hW_D hw),
      hW_D, hW_cov, hW_refB.trans (hBref.trans hU_refV)⟩
  have heq_filter : (fam.filter fun X ↦ JoinCoverRefines X W) =
      (fam.filter fun X ↦ JoinCoverRefines X U₀) :=
    Finset.eq_of_subset_of_card_le (fun _ hX ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hX).1, (Finset.mem_filter.mp hX).2.trans hW_ref0⟩) (hU₀_min W hW_fam)
  have hU0_refW : JoinCoverRefines U₀ W := by
    have hmem : U₀ ∈ fam.filter fun X ↦ JoinCoverRefines X U₀ :=
      Finset.mem_filter.mpr ⟨hU₀, JoinCoverRefines.refl U₀⟩
    rw [← heq_filter] at hmem; exact (Finset.mem_filter.mp hmem).2
  intro u hu
  obtain ⟨b, hb, hub⟩ := ((hUref0.trans hU0_refW).trans hW_refB) u hu
  obtain ⟨u', hu', hbu'⟩ := hBref b hb
  exact le_antisymm hub ((hU_anti u hu u' hu' (hub.trans hbu')) ▸ hbu') ▸ hb

/-- Minimal join cover refinement property in finitely generated lattices:
if `a ∈ D_k(L)`, then every join cover `V` of `a` refines to a minimal join cover `U` of `a`
contained in `D_k(L)`. -/
theorem exists_minimalJoinCover_refines {L : Type*} [Lattice L]
    (hfg : IsFinitelyGenerated L) {k : ℕ} {a : L} (ha : a ∈ lowerDSet L k)
    {V : Finset L} (hV : IsJoinCover a V) :
    ∃ U : Finset L, (↑U : Set L) ⊆ lowerDSet L k ∧ IsMinimalJoinCover a U ∧
      JoinCoverRefines U V := by
  classical
  by_cases hnt : IsNontrivialJoinCover a V
  · cases k with
    | zero => exact (ha V hnt).elim
    | succ m =>
      obtain ⟨U, hUsub, hUmin, hUref⟩ := exists_minimalJoinCover_refines_nontrivial hfg ha hnt
      exact ⟨U, hUsub.trans (lowerDSet_subset_succ L m), hUmin, hUref⟩
  · have htriv : ∃ v ∈ V, a ≤ v := by by_contra hnone; push Not at hnone; exact hnt ⟨hV, hnone⟩
    obtain ⟨v, hv, hav⟩ := htriv
    by_cases hmin_sing : IsMinimalJoinCover a {a}
    · exact ⟨{a}, by simpa using ha, hmin_sing,
        fun _ hx ↦ ⟨v, hv, (Finset.mem_singleton.mp hx) ▸ hav⟩⟩
    · have hnot : ¬ ∀ B : Finset L, IsJoinCover a B → JoinCoverRefines B {a} → {a} ⊆ B :=
        fun h ↦ hmin_sing ⟨(isJoinCover_singleton_iff a a).mpr le_rfl, h⟩
      push Not at hnot
      obtain ⟨B, hBcov, hBref, hBnot⟩ := hnot
      have hBnt : IsNontrivialJoinCover a B := ⟨hBcov, fun b hb hab ↦
        let ⟨_, hx, hbx⟩ := hBref b hb
        hBnot (Finset.singleton_subset_iff.mpr
          (le_antisymm hab ((Finset.mem_singleton.mp hx) ▸ hbx) ▸ hb))⟩
      cases k with
      | zero => exact (ha B hBnt).elim
      | succ m =>
        obtain ⟨U, hUsub, hUmin, hUref⟩ := exists_minimalJoinCover_refines_nontrivial hfg ha hBnt
        exact ⟨U, hUsub.trans (lowerDSet_subset_succ L m), hUmin, hUref.trans fun b hb ↦
          let ⟨_, hx, hbx⟩ := hBref b hb; ⟨v, hv, ((Finset.mem_singleton.mp hx) ▸ hbx).trans hav⟩⟩

/-- Every element of a free lattice lies in `D(FreeLattice α)`. -/
theorem lowerD_freeLattice_eq_univ (α : Type*) : lowerD (FreeLattice α) = Set.univ := by
  ext x; simp only [Set.mem_univ, iff_true, mem_lowerD_iff]
  refine FreeLattice.ind (fun t ↦ ?_) x
  induction t with
  | var a =>
    by_cases hnt : Nontrivial α
    · exact ⟨0, (mem_lowerDSet_zero_iff).mpr (FreeLattice.of_supPrime a)⟩
    · have hsub : Subsingleton α := not_nontrivial_iff_subsingleton.mp hnt
      have hmin : IsMin (FreeLattice.of a) := fun y _ ↦ FreeLattice.ind (fun r ↦ by
        induction r with
        | var b => exact (FreeLattice.of_le_of_iff).mpr (Subsingleton.elim a b)
        | sup r₁ _ ih₁ _ => rw [FreeLattice.mk_sup]; exact ih₁.trans le_sup_left
        | inf r₁ r₂ ih₁ ih₂ => rw [FreeLattice.mk_inf]; exact le_inf ih₁ ih₂) y
      exact ⟨1, isMin_mem_lowerDSet_one hmin⟩
  | sup t₁ t₂ ih₁ ih₂ =>
    obtain ⟨k₁, hk₁⟩ := ih₁; obtain ⟨k₂, hk₂⟩ := ih₂
    exact ⟨max k₁ k₂ + 1, sup_mem_lowerDSet_succ
      (lowerDSet_mono _ (le_max_left k₁ k₂) hk₁) (lowerDSet_mono _ (le_max_right k₁ k₂) hk₂)⟩
  | inf t₁ t₂ ih₁ ih₂ =>
    obtain ⟨k₁, hk₁⟩ := ih₁; obtain ⟨k₂, hk₂⟩ := ih₂
    exact ⟨max k₁ k₂ + 1, (freeLattice_satisfiesWhitman α).inf_mem_lowerDSet_succ
      (lowerDSet_mono _ (le_max_left k₁ k₂) hk₁) (lowerDSet_mono _ (le_max_right k₁ k₂) hk₂)⟩

end MinimalRefinement

/-! ### Bounded Homomorphisms and Bounded Lattices -/

section BoundedHomomorphisms

universe u

/-- A lattice homomorphism `f : K → L` is **lower bounded** if for every `a ∈ L`, the upper fiber
`{u ∈ K | a ≤ f u}` is either empty or has a least element. -/
def IsLowerBoundedHom {K L : Type*} [Lattice K] [Lattice L] (f : LatticeHom K L) : Prop :=
  ∀ a : L, Set.Nonempty {u : K | a ≤ f u} → ∃ u₀ : K, IsLeast {u : K | a ≤ f u} u₀

lemma isLowerBoundedHom_def {K L : Type*} [Lattice K] [Lattice L] (f : LatticeHom K L) :
    IsLowerBoundedHom f ↔
      ∀ a : L, Set.Nonempty {u : K | a ≤ f u} → ∃ u₀ : K, IsLeast {u : K | a ≤ f u} u₀ := Iff.rfl

/-- A lattice homomorphism `f : K → L` is **upper bounded** if for every `a ∈ L`, the lower fiber
`{u ∈ K | f u ≤ a}` is either empty or has a greatest element. -/
def IsUpperBoundedHom {K L : Type*} [Lattice K] [Lattice L] (f : LatticeHom K L) : Prop :=
  ∀ a : L, Set.Nonempty {u : K | f u ≤ a} → ∃ u₀ : K, IsGreatest {u : K | f u ≤ a} u₀

lemma isUpperBoundedHom_def {K L : Type*} [Lattice K] [Lattice L] (f : LatticeHom K L) :
    IsUpperBoundedHom f ↔
      ∀ a : L, Set.Nonempty {u : K | f u ≤ a} → ∃ u₀ : K, IsGreatest {u : K | f u ≤ a} u₀ :=
  Iff.rfl

/-- A lattice homomorphism is **bounded** if it is both lower bounded and upper bounded. -/
def IsBoundedHom {K L : Type*} [Lattice K] [Lattice L] (f : LatticeHom K L) : Prop :=
  IsLowerBoundedHom f ∧ IsUpperBoundedHom f

lemma isBoundedHom_def {K L : Type*} [Lattice K] [Lattice L] (f : LatticeHom K L) :
    IsBoundedHom f ↔ IsLowerBoundedHom f ∧ IsUpperBoundedHom f := Iff.rfl

theorem isUpperBoundedHom_iff_dual {K L : Type*} [Lattice K] [Lattice L] (f : LatticeHom K L) :
    IsUpperBoundedHom f ↔ IsLowerBoundedHom (LatticeHom.dual f) :=
  ⟨fun h a ⟨u, hu⟩ ↦ let ⟨u₀, hu₀⟩ := h (OrderDual.ofDual a) ⟨OrderDual.ofDual u, hu⟩
      ⟨OrderDual.toDual u₀, hu₀.1, fun _ hv ↦ hu₀.2 hv⟩,
   fun h a ⟨u, hu⟩ ↦ let ⟨u₀, hu₀⟩ := h (OrderDual.toDual a) ⟨OrderDual.toDual u, hu⟩
      ⟨OrderDual.ofDual u₀, hu₀.1, fun _ hv ↦ hu₀.2 hv⟩⟩

/-- A lattice `L` is **lower bounded** if every lattice homomorphism `K → L` from a finitely
generated lattice `K` is lower bounded. -/
def IsLowerBoundedLattice (L : Type u) [Lattice L] : Prop :=
  ∀ (K : Type u) [Lattice K], IsFinitelyGenerated K → ∀ f : LatticeHom K L, IsLowerBoundedHom f

lemma isLowerBoundedLattice_def (L : Type u) [Lattice L] :
    IsLowerBoundedLattice L ↔
      ∀ (K : Type u) [Lattice K], IsFinitelyGenerated K →
        ∀ f : LatticeHom K L, IsLowerBoundedHom f := Iff.rfl

/-- A lattice `L` is **upper bounded** if every lattice homomorphism `K → L` from a finitely
generated lattice `K` is upper bounded. -/
def IsUpperBoundedLattice (L : Type u) [Lattice L] : Prop :=
  ∀ (K : Type u) [Lattice K], IsFinitelyGenerated K → ∀ f : LatticeHom K L, IsUpperBoundedHom f

lemma isUpperBoundedLattice_def (L : Type u) [Lattice L] :
    IsUpperBoundedLattice L ↔
      ∀ (K : Type u) [Lattice K], IsFinitelyGenerated K →
        ∀ f : LatticeHom K L, IsUpperBoundedHom f := Iff.rfl

/-- A lattice `L` is **bounded** if it is both lower bounded and upper bounded. -/
def IsBoundedLattice (L : Type u) [Lattice L] : Prop :=
  IsLowerBoundedLattice L ∧ IsUpperBoundedLattice L

lemma isBoundedLattice_def (L : Type u) [Lattice L] :
    IsBoundedLattice L ↔ IsLowerBoundedLattice L ∧ IsUpperBoundedLattice L := Iff.rfl

theorem isUpperBoundedLattice_iff_dual {L : Type u} [Lattice L] :
    IsUpperBoundedLattice L ↔ IsLowerBoundedLattice Lᵒᵈ := by
  refine ⟨fun h K _ hfg f ↦ ?_, fun h K _ hfg f ↦ ?_⟩
  · let f' : LatticeHom Kᵒᵈ L :=
      { toFun := fun x ↦ OrderDual.ofDual (f (OrderDual.ofDual x))
        map_sup' := fun x y ↦ f.map_inf' x y
        map_inf' := fun x y ↦ f.map_sup' x y }
    intro a ⟨u, hu⟩
    obtain ⟨u₀, hu₀⟩ := h Kᵒᵈ hfg.dual f' (OrderDual.ofDual a) ⟨OrderDual.toDual u, hu⟩
    exact ⟨OrderDual.ofDual u₀, hu₀.1, fun _ hv ↦ hu₀.2 hv⟩
  · exact (isUpperBoundedHom_iff_dual f).mpr (h Kᵒᵈ hfg.dual (LatticeHom.dual f))

private lemma isLowerBoundedHom_comp_iso {K₁ K₂ L : Type*} [Lattice K₁] [Lattice K₂] [Lattice L]
    {f : LatticeHom K₂ L} (hf : IsLowerBoundedHom f)
    {φ : LatticeHom K₁ K₂} {ψ : LatticeHom K₂ K₁}
    (hφψ : φ.comp ψ = LatticeHom.id K₂) (hψφ : ψ.comp φ = LatticeHom.id K₁) :
    IsLowerBoundedHom (f.comp φ) := fun a ⟨u, hu⟩ ↦ by
  obtain ⟨w₀, hw₀⟩ := hf a ⟨φ u, hu⟩
  refine ⟨ψ w₀, ?_, fun v hv ↦ ?_⟩
  · change a ≤ f ((φ.comp ψ) w₀); rw [hφψ, LatticeHom.id_apply]; exact hw₀.1
  · rw [← LatticeHom.id_apply (α := K₁) v, ← hψφ]; exact OrderHomClass.mono ψ (hw₀.2 hv)

private lemma self_mem_finsetSupClosure {L : Type*} [Lattice L] [DecidableEq L]
    {S : Finset L} {x : L} (hx : x ∈ S) : x ∈ finsetSupClosure S := by
  simpa using mem_finsetSupClosure
    (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x)

private lemma self_mem_finsetInfClosure {L : Type*} [Lattice L] [DecidableEq L]
    {S : Finset L} {x : L} (hx : x ∈ S) : x ∈ finsetInfClosure S := by
  simpa using mem_finsetInfClosure
    (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x)

private def freeLayer (X : Type*) [Fintype X] [DecidableEq X] : ℕ → Finset (FreeLattice X)
  | 0 => finsetInfClosure (Finset.univ.image FreeLattice.of)
  | k + 1 => finsetInfClosure (finsetSupClosure (freeLayer X k))

private lemma mem_freeLayer_succ {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    {x : FreeLattice X} (hx : x ∈ freeLayer X k) : x ∈ freeLayer X (k + 1) :=
  self_mem_finsetInfClosure (self_mem_finsetSupClosure hx)

private lemma of_mem_freeLayer {X : Type*} [Fintype X] [DecidableEq X] (x : X) :
    ∀ k : ℕ, FreeLattice.of x ∈ freeLayer X k
  | 0 => self_mem_finsetInfClosure (Finset.mem_image_of_mem _ (Finset.mem_univ x))
  | k + 1 => mem_freeLayer_succ (of_mem_freeLayer x k)

private lemma inf_mem_freeLayer {X : Type*} [Fintype X] [DecidableEq X] :
    ∀ (k : ℕ) {u v : FreeLattice X}, u ∈ freeLayer X k → v ∈ freeLayer X k →
      u ⊓ v ∈ freeLayer X k := by
  have hcl : ∀ (S : Finset (FreeLattice X)) {u v : FreeLattice X},
      u ∈ finsetInfClosure S → v ∈ finsetInfClosure S → u ⊓ v ∈ finsetInfClosure S := by
    intro S u v hu hv
    simp only [finsetInfClosure, Finset.mem_biUnion, Finset.mem_attach, true_and,
      Subtype.exists] at hu hv
    obtain ⟨T₁, hT₁, h₁⟩ := hu; obtain ⟨T₂, hT₂, h₂⟩ := hv
    split_ifs at h₁ with hne₁
    · split_ifs at h₂ with hne₂
      · rw [Finset.mem_singleton] at h₁ h₂; subst h₁ h₂; rw [← Finset.inf'_union hne₁ hne₂ id]
        exact mem_finsetInfClosure
          (Finset.union_subset (Finset.mem_powerset.mp hT₁) (Finset.mem_powerset.mp hT₂)) _
      · exact (Finset.notMem_empty _ h₂).elim
    · exact (Finset.notMem_empty _ h₁).elim
  intro k; cases k <;> exact hcl _

private lemma exists_mem_freeLayer_le {X L : Type*} [Fintype X] [DecidableEq X] [Lattice L]
    (f : LatticeHom (FreeLattice X) L) :
    ∀ (k : ℕ) (a : L), a ∈ lowerDSet L k → ∀ w : FreeLattice X, a ≤ f w →
      ∃ u ∈ freeLayer X k, a ≤ f u ∧ u ≤ w := by
  intro k; induction k with
  | zero =>
    intro a ha w hw; refine FreeLattice.ind (fun t hw ↦ ?_) w hw
    induction t with
    | var x => exact ⟨FreeLattice.of x, of_mem_freeLayer x 0, hw, le_rfl⟩
    | sup t₁ t₂ ih₁ ih₂ =>
      rw [FreeLattice.mk_sup, map_sup] at hw
      rcases ((mem_lowerDSet_zero_iff).mp ha).2 hw with h₁ | h₂
      · obtain ⟨u, hu, haf, huw⟩ := ih₁ h₁
        exact ⟨u, hu, haf, by rw [FreeLattice.mk_sup]; exact huw.trans le_sup_left⟩
      · obtain ⟨u, hu, haf, huw⟩ := ih₂ h₂
        exact ⟨u, hu, haf, by rw [FreeLattice.mk_sup]; exact huw.trans le_sup_right⟩
    | inf t₁ t₂ ih₁ ih₂ =>
      rw [FreeLattice.mk_inf, map_inf] at hw
      obtain ⟨u₁, hu₁, haf₁, hle₁⟩ := ih₁ (hw.trans inf_le_left)
      obtain ⟨u₂, hu₂, haf₂, hle₂⟩ := ih₂ (hw.trans inf_le_right)
      exact ⟨u₁ ⊓ u₂, inf_mem_freeLayer 0 hu₁ hu₂, by rw [map_inf]; exact le_inf haf₁ haf₂,
        inf_le_inf hle₁ hle₂⟩
  | succ k ih =>
    intro a ha w hw; refine FreeLattice.ind (fun t hw ↦ ?_) w hw
    induction t with
    | var x => exact ⟨FreeLattice.of x, of_mem_freeLayer x (k + 1), hw, le_rfl⟩
    | inf t₁ t₂ ih₁ ih₂ =>
      rw [FreeLattice.mk_inf, map_inf] at hw
      obtain ⟨u₁, hu₁, haf₁, hle₁⟩ := ih₁ (hw.trans inf_le_left)
      obtain ⟨u₂, hu₂, haf₂, hle₂⟩ := ih₂ (hw.trans inf_le_right)
      exact ⟨u₁ ⊓ u₂, inf_mem_freeLayer (k + 1) hu₁ hu₂, by rw [map_inf]; exact le_inf haf₁ haf₂,
        inf_le_inf hle₁ hle₂⟩
    | sup t₁ t₂ ih₁ ih₂ =>
      classical
      rw [FreeLattice.mk_sup, map_sup] at hw
      by_cases h₁ : a ≤ f (FreeLattice.mk t₁)
      · obtain ⟨u, hu, haf, huw⟩ := ih₁ h₁
        exact ⟨u, hu, haf, by rw [FreeLattice.mk_sup]; exact huw.trans le_sup_left⟩
      · by_cases h₂ : a ≤ f (FreeLattice.mk t₂)
        · obtain ⟨u, hu, haf, huw⟩ := ih₂ h₂
          exact ⟨u, hu, haf, by rw [FreeLattice.mk_sup]; exact huw.trans le_sup_right⟩
        · have hnt : IsNontrivialJoinCover a {f (FreeLattice.mk t₁), f (FreeLattice.mk t₂)} :=
            ⟨(isJoinCover_pair_iff _ _ _).mpr hw, fun y hy ↦ by
              rcases Finset.mem_insert.mp hy with rfl | hy'
              · exact h₁
              · rw [Finset.mem_singleton.mp hy']; exact h₂⟩
          obtain ⟨U, hUsub, hUcov, hUref⟩ := ha _ hnt
          by_cases hUne : U.Nonempty
          · have hchoice : ∀ u ∈ U, ∃ s ∈ freeLayer X k, u ≤ f s ∧
                s ≤ FreeLattice.mk t₁ ⊔ FreeLattice.mk t₂ := fun u hu ↦ by
              obtain ⟨y, hy, huy⟩ := hUref u hu
              rcases Finset.mem_insert.mp hy with rfl | hy'
              · obtain ⟨s, hs, hus, hle⟩ := ih u (hUsub hu) (FreeLattice.mk t₁) huy
                exact ⟨s, hs, hus, hle.trans le_sup_left⟩
              · obtain ⟨s, hs, hus, hle⟩ := ih u (hUsub hu) (FreeLattice.mk t₂)
                  ((Finset.mem_singleton.mp hy') ▸ huy)
                exact ⟨s, hs, hus, hle.trans le_sup_right⟩
            choose s hs using hchoice
            let T : Finset (FreeLattice X) := U.attach.image fun u ↦ s u.val u.property
            have hTne : T.Nonempty := hUne.attach.image _
            refine ⟨T.sup' hTne id, self_mem_finsetInfClosure (mem_finsetSupClosure (fun x hx ↦
              let ⟨u, _, h⟩ := Finset.mem_image.mp hx; h ▸ (hs u.val u.property).1) hTne), ?_, ?_⟩
            · rw [map_finset_sup']
              refine ((isJoinCover_iff_le_sup' hUne).mp hUcov).trans
                (Finset.sup'_le hUne id fun u hu ↦ (hs u hu).2.1.trans ?_)
              have hmem : s u hu ∈ T :=
                Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_attach _ _, rfl⟩
              exact Finset.le_sup' (fun x ↦ f x) hmem
            · exact Finset.sup'_le hTne id fun x hx ↦
                let ⟨u, _, h⟩ := Finset.mem_image.mp hx; h ▸ (hs u.val u.property).2.2
          · rw [Finset.not_nonempty_iff_eq_empty] at hUne
            have hmin : IsMin a := (isJoinCover_empty_iff a).mp (hUne ▸ hUcov)
            have hXne : Nonempty X := let ⟨x, _⟩ := t₁.vars_nonempty; ⟨x⟩
            have hbot : ∀ m : ℕ, (⊥ : FreeLattice X) ∈ freeLayer X m := fun m ↦ by
              induction m with
              | zero =>
                have hbot_eq : (⊥ : FreeLattice X) =
                    (Finset.univ.image FreeLattice.of).inf' (Finset.univ_nonempty.image _) id := by
                  rw [Finset.inf'_image, FreeLattice.bot_eq_inf'_univ]; rfl
                rw [hbot_eq]; exact mem_finsetInfClosure Finset.Subset.rfl _
              | succ _ ihm => exact mem_freeLayer_succ ihm
            exact ⟨⊥, hbot (k + 1), (hmin (inf_le_left (b := f ⊥))).trans inf_le_right, bot_le⟩

/-- If `D(L) = Set.univ`, then every lattice homomorphism from a finitely generated lattice into
`L` is lower bounded. -/
theorem isLowerBoundedHom_of_lowerD_eq_univ {K L : Type*} [Lattice K] [Lattice L]
    (hD : lowerD L = Set.univ) (hfg : IsFinitelyGenerated K) (h : LatticeHom K L) :
    IsLowerBoundedHom h := by
  classical
  obtain ⟨s, hs⟩ := hfg
  let f : LatticeHom (FreeLattice s) L := h.comp (FreeLattice.lift (Subtype.val : s → K))
  intro a ⟨u, hu⟩
  obtain ⟨k, hk⟩ := mem_lowerD_iff.mp (hD.symm ▸ Set.mem_univ a)
  obtain ⟨w, hw⟩ := hs u
  obtain ⟨w₀, hw₀_mem, haf₀, _⟩ := exists_mem_freeLayer_le f k a hk w (by simpa [f, hw] using hu)
  let cand : Finset (FreeLattice s) := (freeLayer s k).filter (a ≤ f ·)
  have hcand_ne : cand.Nonempty := ⟨w₀, Finset.mem_filter.mpr ⟨hw₀_mem, haf₀⟩⟩
  let m : FreeLattice s := cand.inf' hcand_ne id
  refine ⟨FreeLattice.lift Subtype.val m, ?_, fun v hv ↦ ?_⟩
  · change a ≤ f m; rw [map_finset_inf']
    exact Finset.le_inf' hcand_ne (fun x ↦ f x) fun _ hx ↦ (Finset.mem_filter.mp hx).2
  · obtain ⟨w', hw'⟩ := hs v
    obtain ⟨w₁, hw₁_mem, haf₁, hw₁le⟩ :=
      exists_mem_freeLayer_le f k a hk w' (by simpa [f, hw'] using hv)
    rw [← hw']
    exact OrderHomClass.mono (FreeLattice.lift Subtype.val)
      ((Finset.inf'_le id (Finset.mem_filter.mpr ⟨hw₁_mem, haf₁⟩)).trans hw₁le)

/-- If `f : FreeLattice X → L` is a surjective lower bounded homomorphism from a finitely generated
free lattice, then `D(L) = Set.univ`. -/
theorem lowerD_eq_univ_of_surj_lowerBoundedHom {X L : Type*} [Finite X] [Lattice L]
    (f : LatticeHom (FreeLattice X) L) (hsurj : Function.Surjective f)
    (hlb : IsLowerBoundedHom f) : lowerD L = Set.univ := by
  classical
  choose β hβ using fun a : L ↦ let ⟨w, hw⟩ := hsurj a; hlb a ⟨w, hw.ge⟩
  have hfβ : ∀ a : L, f (β a) = a := fun a ↦
    let ⟨_, hw⟩ := hsurj a
    le_antisymm ((OrderHomClass.mono f ((hβ a).2 hw.ge)).trans hw.le) (hβ a).1
  have hgal : ∀ (a : L) (w : FreeLattice X), a ≤ f w ↔ β a ≤ w := fun a w ↦
    ⟨fun h ↦ (hβ a).2 h, fun h ↦ (hβ a).1.trans (OrderHomClass.mono f h)⟩
  have hlift : ∀ {a : L} {V : Finset L} (hVne : V.Nonempty),
      IsNontrivialJoinCover a V → IsNontrivialJoinCover (β a) (V.image β) :=
    fun {a V} hVne ⟨hVcov, hVnt⟩ ↦ by
      refine ⟨?_, fun w hw hle ↦ ?_⟩
      · rw [isJoinCover_iff_le_sup' (hVne.image β), Finset.sup'_image, ← hgal, map_finset_sup']
        exact ((isJoinCover_iff_le_sup' hVne).mp hVcov).trans
          (Finset.sup'_le hVne id fun v hv ↦
            (hfβ v).symm.le.trans (Finset.le_sup' (⇑f ∘ id ∘ β) hv))
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        exact hVnt v hv (by rw [← hfβ v]; exact (hgal a (β v)).mpr hle)
  have hstep : ∀ (k : ℕ) (a : L), β a ∈ lowerDSet (FreeLattice X) k → a ∈ lowerDSet L k := by
    intro k; induction k with
    | zero =>
      intro a ha; rw [mem_lowerDSet_zero_iff, supPrime_iff_no_nontrivialJoinCover]; intro V hV
      by_cases hVne : V.Nonempty
      · exact ha (V.image β) (hlift hVne hV)
      · rw [Finset.not_nonempty_iff_eq_empty] at hVne
        exact ha ∅ ((isNontrivialJoinCover_empty_iff _).mpr fun w _ ↦
          (hgal a w).mp ((((isJoinCover_empty_iff a).mp (hVne ▸ hV.1))
            (inf_le_left (b := f w))).trans inf_le_right))
    | succ k ih =>
      intro a ha V hV
      by_cases hVne : V.Nonempty
      · obtain ⟨U, hU_D, hU_min, hU_ref⟩ := exists_minimalJoinCover_refines_nontrivial
          IsFinitelyGenerated.freeLattice ha (hlift hVne hV)
        have hU_fix : ∀ u ∈ U, β (f u) = u := by
          let U' : Finset (FreeLattice X) := U.image (fun u ↦ β (f u))
          have hU'_cov : IsJoinCover (β a) U' := by
            by_cases hUne : U.Nonempty
            · rw [isJoinCover_iff_le_sup' (hUne.image _), Finset.sup'_image, ← hgal,
                map_finset_sup']
              have h1 := (hgal a (U.sup' hUne id)).mpr
                ((isJoinCover_iff_le_sup' hUne).mp hU_min.1)
              rw [map_finset_sup'] at h1
              exact h1.trans (Finset.sup'_le hUne _ fun u hu ↦
                (hfβ (f u)).symm.le.trans (Finset.le_sup' (fun x ↦ f (β (f x))) hu))
            · rw [Finset.not_nonempty_iff_eq_empty] at hUne
              have hminβ : IsMin (β a) := (isJoinCover_empty_iff _).mp (hUne ▸ hU_min.1)
              rw [show U' = ∅ by simp [U', hUne], isJoinCover_empty_iff]; exact hminβ
          have hsub := hU_min.2 U' hU'_cov fun x hx ↦
            let ⟨u, hu, h⟩ := Finset.mem_image.mp hx; ⟨u, hu, h ▸ (hgal (f u) u).mp le_rfl⟩
          intro u hu
          obtain ⟨u₁, hu₁, heq⟩ := Finset.mem_image.mp (hsub hu)
          exact (hU_min.eq_of_le hu hu₁ (heq ▸ (hgal (f u₁) u₁).mp le_rfl)) ▸ heq
        refine ⟨U.image f, fun y hy ↦ ?_, ?_, fun y hy ↦ ?_⟩
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
          exact ih (f u) (by rw [hU_fix u hu]; exact hU_D hu)
        · by_cases hUne : U.Nonempty
          · rw [isJoinCover_iff_le_sup' (hUne.image f), Finset.sup'_image]
            change a ≤ U.sup' hUne (⇑f ∘ id); rw [← map_finset_sup']
            exact (hgal a (U.sup' hUne id)).mpr ((isJoinCover_iff_le_sup' hUne).mp hU_min.1)
          · rw [Finset.not_nonempty_iff_eq_empty] at hUne
            have hminβ : IsMin (β a) := (isJoinCover_empty_iff _).mp (hUne ▸ hU_min.1)
            rw [hUne, Finset.image_empty, isJoinCover_empty_iff]
            exact fun y _ ↦ by
              rw [← hfβ a, ← hfβ y]
              exact OrderHomClass.mono f ((hminβ (inf_le_left (b := β y))).trans inf_le_right)
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
          obtain ⟨w, hw, huw⟩ := hU_ref u hu; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
          exact ⟨v, hv, (OrderHomClass.mono f huw).trans (hfβ v).le⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hVne
        exact ⟨∅, by simp, hVne ▸ hV.1, fun x hx ↦ (Finset.notMem_empty x hx).elim⟩
  ext a; simp only [Set.mem_univ, iff_true, mem_lowerD_iff]
  obtain ⟨k, hk⟩ := mem_lowerD_iff.mp (lowerD_freeLattice_eq_univ X ▸ Set.mem_univ (β a))
  exact ⟨k, hstep k a hk⟩

/-- **Kostinsky's characterization of finitely generated lower bounded lattices**: for a finitely
generated lattice `L`, the following are equivalent:
1. There exists a finite type `X` and a surjective lower bounded homomorphism `FreeLattice X → L`.
2. `L` is lower bounded (every homomorphism from a finitely generated lattice into `L` is lower
   bounded).
3. `D(L) = Set.univ`. -/
theorem lowerBoundedLattice_tfae {L : Type u} [Lattice L] (hfg : IsFinitelyGenerated L) :
    List.TFAE [
      ∃ (X : Type) (_ : Fintype X) (f : LatticeHom (FreeLattice X) L),
        Function.Surjective f ∧ IsLowerBoundedHom f,
      IsLowerBoundedLattice L,
      lowerD L = Set.univ] := by
  tfae_have 1 → 3 := fun ⟨_, _, f, hsurj, hlb⟩ ↦ lowerD_eq_univ_of_surj_lowerBoundedHom f hsurj hlb
  tfae_have 3 → 2 := fun hD _ _ hK f ↦ isLowerBoundedHom_of_lowerD_eq_univ hD hK f
  tfae_have 2 → 1 := fun hlb ↦ by
    obtain ⟨s, hs⟩ := hfg
    let f₀ : LatticeHom (FreeLattice s) L := FreeLattice.lift (Subtype.val : s → L)
    let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
    let φ := FreeLattice.map e; let ψ := FreeLattice.map e.symm
    have hφψ : φ.comp ψ = LatticeHom.id (FreeLattice s) := by ext a; simp [φ, ψ]
    have hψφ : ψ.comp φ = LatticeHom.id (FreeLattice (Fin s.card)) := by ext a; simp [φ, ψ]
    refine ⟨Fin s.card, inferInstance, f₀.comp φ, fun a ↦ ?_,
      isLowerBoundedHom_comp_iso (hlb (FreeLattice s) IsFinitelyGenerated.freeLattice f₀) hφψ hψφ⟩
    obtain ⟨w, hw⟩ := hs a
    exact ⟨ψ w, by change f₀ ((φ.comp ψ) w) = a; rw [hφψ, LatticeHom.id_apply]; exact hw⟩
  tfae_finish

/-- **Dual Kostinsky characterization of finitely generated upper bounded lattices**: for a finitely
generated lattice `L`, the following are equivalent:
1. There exists a finite type `X` and a surjective upper bounded homomorphism `FreeLattice X → L`.
2. `L` is upper bounded.
3. `D^d(L) = Set.univ`. -/
theorem upperBoundedLattice_tfae {L : Type u} [Lattice L] (hfg : IsFinitelyGenerated L) :
    List.TFAE [
      ∃ (X : Type) (_ : Fintype X) (f : LatticeHom (FreeLattice X) L),
        Function.Surjective f ∧ IsUpperBoundedHom f,
      IsUpperBoundedLattice L,
      upperD L = Set.univ] := by
  have hdual := lowerBoundedLattice_tfae hfg.dual
  tfae_have 2 ↔ 3 := by
    rw [isUpperBoundedLattice_iff_dual, upperD_eq_univ_iff_lowerD_dual]; exact hdual.out 2 3
  have hiso : ∀ (X : Type),
      ∃ inv : LatticeHom (FreeLattice X)ᵒᵈ (FreeLattice X),
        inv.comp (freeLatticeDualHom X) = LatticeHom.id (FreeLattice X) ∧
        (freeLatticeDualHom X).comp inv = LatticeHom.id (FreeLattice X)ᵒᵈ := fun X ↦ by
    let inv : LatticeHom (FreeLattice X)ᵒᵈ (FreeLattice X) :=
      { toFun := fun x ↦ OrderDual.ofDual (freeLatticeDualHom X (OrderDual.ofDual x))
        map_sup' := fun x y ↦ (freeLatticeDualHom X).map_inf' x y
        map_inf' := fun x y ↦ (freeLatticeDualHom X).map_sup' x y }
    have h1 : inv.comp (freeLatticeDualHom X) = LatticeHom.id (FreeLattice X) := by
      apply LatticeHom.ext; intro x; refine FreeLattice.ind (fun t ↦ ?_) x
      induction t with
      | var _ => rfl
      | sup t₁ t₂ ih₁ ih₂ =>
        change inv (freeLatticeDualHom X (FreeLattice.mk t₁ ⊔ FreeLattice.mk t₂)) = _
        rw [map_sup, map_sup]; exact congrArg₂ (· ⊔ ·) ih₁ ih₂
      | inf t₁ t₂ ih₁ ih₂ =>
        change inv (freeLatticeDualHom X (FreeLattice.mk t₁ ⊓ FreeLattice.mk t₂)) = _
        rw [map_inf, map_inf]; exact congrArg₂ (· ⊓ ·) ih₁ ih₂
    have h2 : (freeLatticeDualHom X).comp inv = LatticeHom.id (FreeLattice X)ᵒᵈ := by
      apply LatticeHom.dual.symm.injective; apply LatticeHom.ext; intro x
      exact congrArg OrderDual.toDual (DFunLike.congr_fun h1 (OrderDual.ofDual x))
    exact ⟨inv, h1, h2⟩
  tfae_have 1 ↔ 2 := by
    have hdual_12 : (∃ (X : Type) (_ : Fintype X) (f : LatticeHom (FreeLattice X) Lᵒᵈ),
        Function.Surjective f ∧ IsLowerBoundedHom f) ↔ IsLowerBoundedLattice Lᵒᵈ :=
      hdual.out 1 2
    rw [isUpperBoundedLattice_iff_dual, ← hdual_12]
    constructor
    · rintro ⟨X, hfin, f, hsurj, hub⟩; obtain ⟨inv, hleft, hright⟩ := hiso X
      refine ⟨X, hfin, (LatticeHom.dual f).comp (freeLatticeDualHom X), fun y ↦ ?_,
        isLowerBoundedHom_comp_iso ((isUpperBoundedHom_iff_dual f).mp hub) hright hleft⟩
      obtain ⟨w, hw⟩ := hsurj (OrderDual.ofDual y)
      obtain ⟨v, hv⟩ := (freeLatticeDualHom_bijective X).2 (OrderDual.toDual w)
      exact ⟨v, by change OrderDual.toDual (f (OrderDual.ofDual (freeLatticeDualHom X v))) = y
                   rw [hv]; exact congrArg OrderDual.toDual hw⟩
    · rintro ⟨X, hfin, g, hsurj, hlb⟩; obtain ⟨inv, hleft, hright⟩ := hiso X
      let g' : LatticeHom (FreeLattice X)ᵒᵈ L :=
        { toFun := fun x ↦ OrderDual.ofDual (g (OrderDual.ofDual x))
          map_sup' := fun x y ↦ g.map_inf' x y
          map_inf' := fun x y ↦ g.map_sup' x y }
      let f : LatticeHom (FreeLattice X) L := g'.comp (freeLatticeDualHom X)
      refine ⟨X, hfin, f, fun y ↦ ?_, fun a ⟨u, hu⟩ ↦ ?_⟩
      · obtain ⟨w, hw⟩ := hsurj (OrderDual.toDual y)
        refine ⟨inv (OrderDual.toDual w), ?_⟩
        have hr : freeLatticeDualHom X (inv (OrderDual.toDual w)) = OrderDual.toDual w :=
          DFunLike.congr_fun hright (OrderDual.toDual w)
        change OrderDual.ofDual
          (g (OrderDual.ofDual (freeLatticeDualHom X (inv (OrderDual.toDual w))))) = y
        rw [hr]
        exact congrArg OrderDual.ofDual hw
      · obtain ⟨w₀, hw₀⟩ := hlb (OrderDual.toDual a) ⟨freeLatticeDualHom X u, hu⟩
        refine ⟨inv (OrderDual.toDual w₀), ?_, fun v hv ↦ ?_⟩
        · have hr : freeLatticeDualHom X (inv (OrderDual.toDual w₀)) = OrderDual.toDual w₀ :=
            DFunLike.congr_fun hright (OrderDual.toDual w₀)
          have hle := hw₀.1
          change OrderDual.toDual a ≤ g (OrderDual.ofDual (OrderDual.toDual w₀)) at hle
          change OrderDual.toDual a ≤
            g (OrderDual.ofDual (freeLatticeDualHom X (inv (OrderDual.toDual w₀))))
          rwa [hr]
        · have h2 := OrderHomClass.mono inv (OrderDual.ofDual_le_ofDual.mpr (hw₀.2 hv))
          have hl : inv (freeLatticeDualHom X v) = v := DFunLike.congr_fun hleft v
          exact hl ▸ h2
  tfae_finish

end BoundedHomomorphisms

end Lattice
