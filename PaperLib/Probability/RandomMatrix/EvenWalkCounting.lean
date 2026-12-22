module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Sym.Sym2

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

/-!
# Combinatorial Even-Walk Counting Bound for Closed Graph Walks

Elementary combinatorial counting bound on closed even walks of length `2 * k` on `Fin n` with no
self-loops (used in the trace-method operator-norm estimates for random symmetric matrices):

1. `ProbabilityTheory.IsClosedEvenWalk` and `ProbabilityTheory.isClosedEvenWalk_def`:
   closed walks `u : Fin (2 * k + 1) → Fin n` (`u 0 = u ⟨2 * k, _⟩`, `u t.castSucc ≠ u t.succ`)
   traversing every undirected edge an even number of times.
2. `ProbabilityTheory.IsClosedEvenWalk.one_le_card_image`,
   `ProbabilityTheory.IsClosedEvenWalk.card_image_le`, and
   `ProbabilityTheory.card_image_s_edge_ge`: vertex-support bounds `1 ≤ |im u| ≤ k + 1` and
   edge-support lower bound `|im u| - 1 ≤ |im (s(u t.castSucc, u t.succ))|`.
3. `ProbabilityTheory.card_isClosedEvenWalk_le`: injection via the telescoping potential
   `|O_t| - |V_t| + 1` yielding
   `#{u | IsClosedEvenWalk u ∧ (univ.image u).card = v} ≤`
   `n ^ v * 4 ^ (2 * k) * v ^ (2 * (k + 1 - v))`.

## Main declarations

* `ProbabilityTheory.IsClosedEvenWalk`, `ProbabilityTheory.isClosedEvenWalk_def`: predicate for
  closed even walks without self-loops.
* `ProbabilityTheory.IsClosedEvenWalk.one_le_card_image`,
  `ProbabilityTheory.IsClosedEvenWalk.card_image_le`: bounds `1 ≤ |im u| ≤ k + 1`.
* `ProbabilityTheory.card_image_s_edge_ge`: distinct-edge lower bound via spanning-tree fresh steps.
* `ProbabilityTheory.card_isClosedEvenWalk_le`: combinatorial even-walk counting inequality.

## References

* Laurentiu Marchis, Olga Klopp, Po-Ling Loh, Ilias Zadik, *Near-optimal node-private community
  estimation in polynomial-time*, arXiv:2607.09441 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace ProbabilityTheory

/-! ### Closed even walks and support bounds -/

/-- A closed walk `u : Fin (2 * k + 1) → Fin n` of length `2 * k` with no self-loops in which
every undirected edge is traversed an even number of times. -/
def IsClosedEvenWalk {n k : ℕ} (u : Fin (2 * k + 1) → Fin n) : Prop :=
  u 0 = u ⟨2 * k, by omega⟩ ∧
    (∀ t : Fin (2 * k), u t.castSucc ≠ u t.succ) ∧
    (∀ e : Sym2 (Fin n),
      Even (Finset.univ.filter fun t : Fin (2 * k) ↦ s(u t.castSucc, u t.succ) = e).card)

/-- Definitional unfolding of `IsClosedEvenWalk`. -/
theorem isClosedEvenWalk_def {n k : ℕ} (u : Fin (2 * k + 1) → Fin n) :
    IsClosedEvenWalk u ↔
      u 0 = u ⟨2 * k, by omega⟩ ∧
        (∀ t : Fin (2 * k), u t.castSucc ≠ u t.succ) ∧
        (∀ e : Sym2 (Fin n),
          Even (Finset.univ.filter fun t : Fin (2 * k) ↦ s(u t.castSucc, u t.succ) = e).card) :=
  Iff.rfl

section EvenWalkCombinatorics

variable {n k : ℕ}

private def walkEdge (u : Fin (2 * k + 1) → Fin n) (t : Fin (2 * k)) : Sym2 (Fin n) :=
  s(u t.castSucc, u t.succ)

private def openEdges (u : Fin (2 * k + 1) → Fin n) (t : ℕ) : Finset (Sym2 (Fin n)) :=
  Finset.univ.filter fun e ↦
    Odd (Finset.univ.filter fun j : Fin (2 * k) ↦ j.val < t ∧ walkEdge u j = e).card

private def activeVerts (u : Fin (2 * k + 1) → Fin n) (t : ℕ) (ht : t ≤ 2 * k) : Finset (Fin n) :=
  insert (u ⟨t, by omega⟩) (Finset.univ.filter fun z ↦ ∃ e ∈ openEdges u t, z ∈ e)

private def visitedVerts (u : Fin (2 * k + 1) → Fin n) (t : ℕ) (ht : t ≤ 2 * k) : Finset (Fin n) :=
  Finset.univ.image fun j : Fin (t + 1) ↦ u ⟨j.val, by omega⟩

private def potential (u : Fin (2 * k + 1) → Fin n) (t : ℕ) (ht : t ≤ 2 * k) : ℤ :=
  ((openEdges u t).card : ℤ) - ((activeVerts u t ht).card : ℤ) + 1

private def stepType (u : Fin (2 * k + 1) → Fin n) (t : Fin (2 * k)) : Fin 4 :=
  let e := walkEdge u t
  let x := u t.castSucc
  let y := u t.succ
  if e ∉ openEdges u t.val then
    if y ∉ visitedVerts u t.val (by omega) then 0 else 1
  else
    if ((openEdges u t.val).filter fun f ↦ x ∈ f).card = 1 then 2 else 3

private lemma openEdges_zero (u : Fin (2 * k + 1) → Fin n) : openEdges u 0 = ∅ := by
  ext e
  simp [openEdges]

private lemma openEdges_end {u : Fin (2 * k + 1) → Fin n} (hu : IsClosedEvenWalk u) :
    openEdges u (2 * k) = ∅ := by
  ext e
  simp only [openEdges, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
  have hfilter : (Finset.univ.filter fun j : Fin (2 * k) ↦ j.val < 2 * k ∧ walkEdge u j = e) =
      Finset.univ.filter fun j : Fin (2 * k) ↦ walkEdge u j = e := by
    ext j
    simp
  rw [hfilter, ← Nat.not_even_iff_odd]
  exact not_not.mpr (hu.2.2 e)

private lemma activeVerts_zero (u : Fin (2 * k + 1) → Fin n) :
    activeVerts u 0 (Nat.zero_le _) = {u 0} := by
  ext z
  simp [activeVerts, openEdges_zero]

private lemma activeVerts_end {u : Fin (2 * k + 1) → Fin n} (hu : IsClosedEvenWalk u) :
    activeVerts u (2 * k) le_rfl = {u ⟨2 * k, by omega⟩} := by
  ext z
  simp [activeVerts, openEdges_end hu]

private lemma potential_zero (u : Fin (2 * k + 1) → Fin n) :
    potential u 0 (Nat.zero_le _) = 0 := by
  simp [potential, openEdges_zero, activeVerts_zero]

private lemma potential_end {u : Fin (2 * k + 1) → Fin n} (hu : IsClosedEvenWalk u) :
    potential u (2 * k) le_rfl = 0 := by
  simp [potential, openEdges_end hu, activeVerts_end hu]

private lemma openEdges_succ (u : Fin (2 * k + 1) → Fin n) (t : Fin (2 * k)) :
    openEdges u (t.val + 1) =
      if walkEdge u t ∈ openEdges u t.val then (openEdges u t.val).erase (walkEdge u t)
      else insert (walkEdge u t) (openEdges u t.val) := by
  have hmem_iff (e : Sym2 (Fin n)) : e ∈ openEdges u (t.val + 1) ↔
      if e = walkEdge u t then e ∉ openEdges u t.val else e ∈ openEdges u t.val := by
    simp only [openEdges, mem_filter, mem_univ, true_and]
    by_cases he : e = walkEdge u t
    · subst he
      have hset : (Finset.univ.filter fun j : Fin (2 * k) ↦
            j.val < t.val + 1 ∧ walkEdge u j = walkEdge u t) =
          insert t (Finset.univ.filter fun j : Fin (2 * k) ↦
            j.val < t.val ∧ walkEdge u j = walkEdge u t) := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_insert]
        constructor
        · rintro ⟨hlt, hj⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
          · exact Or.inr ⟨h, hj⟩
          · exact Or.inl (Fin.ext h)
        · rintro (rfl | ⟨h, hj⟩)
          · exact ⟨by omega, rfl⟩
          · exact ⟨by omega, hj⟩
      rw [hset, card_insert_of_notMem (by simp), Nat.odd_add_one]
      simp
    · have hset : (Finset.univ.filter fun j : Fin (2 * k) ↦ j.val < t.val + 1 ∧ walkEdge u j = e) =
          Finset.univ.filter fun j : Fin (2 * k) ↦ j.val < t.val ∧ walkEdge u j = e := by
        ext j; simp only [mem_filter, mem_univ, true_and]
        refine ⟨fun ⟨hlt, hj⟩ ↦ ⟨?_, hj⟩, fun ⟨hlt, hj⟩ ↦ ⟨by omega, hj⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
        · exact h
        · exact absurd (hj.symm.trans (congrArg (walkEdge u) (Fin.ext h))) he
      rw [hset]
      simp [he]
  ext e; rw [hmem_iff e]; split_ifs <;> simp_all [mem_erase, mem_insert]

private lemma mem_visitedVerts_of_mem_openEdges {u : Fin (2 * k + 1) → Fin n}
    {t : ℕ} (ht : t ≤ 2 * k) {e : Sym2 (Fin n)} (he : e ∈ openEdges u t) {z : Fin n} (hz : z ∈ e) :
    z ∈ visitedVerts u t ht := by
  simp only [openEdges, mem_filter, mem_univ, true_and] at he
  have hpos : 0 < (Finset.univ.filter fun j : Fin (2 * k) ↦ j.val < t ∧ walkEdge u j = e).card :=
    Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at he
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
  simp only [mem_filter, mem_univ, true_and] at hj
  rw [← hj.2] at hz
  simp only [walkEdge, Sym2.mem_iff] at hz
  simp only [visitedVerts, mem_image, mem_univ, true_and]
  rcases hz with rfl | rfl
  · exact ⟨⟨j.val, by omega⟩, rfl⟩
  · exact ⟨⟨j.val + 1, by omega⟩, rfl⟩

private lemma activeVerts_subset_visitedVerts (u : Fin (2 * k + 1) → Fin n)
    (t : ℕ) (ht : t ≤ 2 * k) : activeVerts u t ht ⊆ visitedVerts u t ht := by
  intro z hz
  simp only [activeVerts, mem_insert, mem_filter, mem_univ, true_and] at hz
  rcases hz with rfl | ⟨e, he, hze⟩
  · simp only [visitedVerts, mem_image, mem_univ, true_and]
    exact ⟨⟨t, by omega⟩, rfl⟩
  · exact mem_visitedVerts_of_mem_openEdges ht he hze

private lemma visitedVerts_succ (u : Fin (2 * k + 1) → Fin n) (t : Fin (2 * k)) :
    visitedVerts u (t.val + 1) (by omega) =
      insert (u t.succ) (visitedVerts u t.val (by omega)) := by
  ext z
  simp only [visitedVerts, mem_image, mem_univ, true_and, mem_insert]
  constructor
  · rintro ⟨j, rfl⟩
    by_cases hj : j.val < t.val + 1
    · exact Or.inr ⟨⟨j.val, hj⟩, rfl⟩
    · have hj_eq : j.val = t.val + 1 := by omega
      exact Or.inl (congrArg u (Fin.ext hj_eq))
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨⟨t.val + 1, by omega⟩, rfl⟩
    · exact ⟨⟨j.val, by omega⟩, rfl⟩

private lemma activeVerts_succ_of_open (u : Fin (2 * k + 1) → Fin n) (t : Fin (2 * k))
    (hopen : walkEdge u t ∉ openEdges u t.val) :
    activeVerts u (t.val + 1) (by omega) = insert (u t.succ) (activeVerts u t.val (by omega)) := by
  have hO := openEdges_succ u t
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hopen)] at hO
  ext z
  simp only [activeVerts, hO, mem_insert, mem_filter, mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨e, he, hze⟩)
    · exact Or.inl rfl
    · rcases he with rfl | he'
      · simp only [walkEdge, Sym2.mem_iff] at hze
        rcases hze with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨e, he', hze⟩)
  · rintro (rfl | rfl | ⟨e, he, hze⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨walkEdge u t, Or.inl rfl, Sym2.mem_mk_left _ _⟩
    · exact Or.inr ⟨e, Or.inr he, hze⟩

private lemma activeVerts_succ_of_close {u : Fin (2 * k + 1) → Fin n}
    (hloop : ∀ j : Fin (2 * k), u j.castSucc ≠ u j.succ) (t : Fin (2 * k))
    (hclose : walkEdge u t ∈ openEdges u t.val) :
    if ((openEdges u t.val).filter fun f ↦ u t.castSucc ∈ f).card = 1 then
      activeVerts u (t.val + 1) (by omega) = (activeVerts u t.val (by omega)).erase (u t.castSucc)
    else
      activeVerts u (t.val + 1) (by omega) = activeVerts u t.val (by omega) := by
  have hO := openEdges_succ u t
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hclose h)] at hO
  have hne : u t.castSucc ≠ u t.succ := hloop t
  have hinc_mem : walkEdge u t ∈ (openEdges u t.val).filter fun f ↦ u t.castSucc ∈ f :=
    mem_filter.mpr ⟨hclose, Sym2.mem_mk_left _ _⟩
  split_ifs with hdeg
  · have huniq : ∀ f ∈ openEdges u t.val, u t.castSucc ∈ f → f = walkEdge u t := by
      intro f hf hxf
      obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hdeg
      have h1 : walkEdge u t ∈ ({g} : Finset _) := hg ▸ hinc_mem
      have h2 : f ∈ ({g} : Finset _) := hg ▸ mem_filter.mpr ⟨hf, hxf⟩
      rw [mem_singleton.mp h2, mem_singleton.mp h1]
    ext z
    simp only [activeVerts, hO, mem_insert, mem_filter, mem_univ, true_and, mem_erase]
    constructor
    · rintro (rfl | ⟨e, he, hze⟩)
      · refine ⟨hne.symm, Or.inr ⟨walkEdge u t, hclose, Sym2.mem_mk_right _ _⟩⟩
      · obtain ⟨hne_e, heO⟩ := he
        have hzx : z ≠ u t.castSucc := by
          intro hzx; subst hzx; exact hne_e (huniq e heO hze)
        exact ⟨hzx, Or.inr ⟨e, heO, hze⟩⟩
    · rintro ⟨hzx, rfl | ⟨e, heO, hze⟩⟩
      · exact (hzx rfl).elim
      · by_cases he : e = walkEdge u t
        · subst he
          simp only [walkEdge, Sym2.mem_iff] at hze
          rcases hze with h | h
          · exact (hzx h).elim
          · exact Or.inl h
        · exact Or.inr ⟨e, ⟨he, heO⟩, hze⟩
  · have hcard_gt : 1 < ((openEdges u t.val).filter fun f ↦ u t.castSucc ∈ f).card := by
      have hpos : 0 < ((openEdges u t.val).filter fun f ↦ u t.castSucc ∈ f).card :=
        Finset.card_pos.mpr ⟨walkEdge u t, hinc_mem⟩
      omega
    obtain ⟨f₀, hf₀, hf₀_ne⟩ := Finset.exists_mem_ne hcard_gt (walkEdge u t)
    obtain ⟨hf₀O, hxf₀⟩ := mem_filter.mp hf₀
    ext z
    simp only [activeVerts, hO, mem_insert, mem_filter, mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨e, he, hze⟩)
      · exact Or.inr ⟨walkEdge u t, hclose, Sym2.mem_mk_right _ _⟩
      · exact Or.inr ⟨e, (mem_erase.mp he).2, hze⟩
    · rintro (rfl | ⟨e, heO, hze⟩)
      · exact Or.inr ⟨f₀, mem_erase.mpr ⟨hf₀_ne, hf₀O⟩, hxf₀⟩
      · by_cases he : e = walkEdge u t
        · subst he
          simp only [walkEdge, Sym2.mem_iff] at hze
          rcases hze with rfl | rfl
          · exact Or.inr ⟨f₀, mem_erase.mpr ⟨hf₀_ne, hf₀O⟩, hxf₀⟩
          · exact Or.inl rfl
        · exact Or.inr ⟨e, mem_erase.mpr ⟨he, heO⟩, hze⟩

private lemma potential_step {u : Fin (2 * k + 1) → Fin n}
    (hloop : ∀ j : Fin (2 * k), u j.castSucc ≠ u j.succ) (t : Fin (2 * k)) :
    potential u (t.val + 1) (by omega) - potential u t.val (by omega) ≤
      (if stepType u t = 1 then (1 : ℤ) else 0) -
        (if stepType u t = 3 then (1 : ℤ) else 0) := by
  have hO := openEdges_succ u t
  by_cases hopen : walkEdge u t ∉ openEdges u t.val
  · have hO' : openEdges u (t.val + 1) = insert (walkEdge u t) (openEdges u t.val) := by
      rw [hO, ite_eq_right_iff.mpr (fun h ↦ absurd h hopen)]
    have hV' := activeVerts_succ_of_open u t hopen
    have hcardO : (openEdges u (t.val + 1)).card = (openEdges u t.val).card + 1 := by
      rw [hO', card_insert_of_notMem hopen]
    by_cases hfresh : u t.succ ∉ visitedVerts u t.val (by omega)
    · have hst : stepType u t = 0 := by simp [stepType, hopen, hfresh]
      have hcardV : (activeVerts u (t.val + 1) (by omega)).card =
          (activeVerts u t.val (by omega)).card + 1 := by
        rw [hV', card_insert_of_notMem fun hm ↦
          hfresh (activeVerts_subset_visitedVerts u t.val (by omega) hm)]
      rw [hst]; simp only [potential, hcardO, hcardV, Nat.cast_add, Nat.cast_one]; omega
    · have hst : stepType u t = 1 := by simp [stepType, hopen, hfresh]
      have hcardV_ge : ((activeVerts u t.val (by omega)).card : ℤ) ≤
          ((activeVerts u (t.val + 1) (by omega)).card : ℤ) :=
        Int.ofNat_le.mpr (by rw [hV']; exact card_le_card (subset_insert _ _))
      have hrhs : (if (1 : Fin 4) = 1 then (1 : ℤ) else 0) -
          (if (1 : Fin 4) = 3 then (1 : ℤ) else 0) = 1 := by decide
      rw [hst, hrhs]; simp only [potential, hcardO, Nat.cast_add, Nat.cast_one]; omega
  · push Not at hopen
    have hO' : openEdges u (t.val + 1) = (openEdges u t.val).erase (walkEdge u t) := by
      rw [hO, ite_eq_left_iff.mpr (fun h ↦ absurd hopen h)]
    have hcardO : (openEdges u (t.val + 1)).card + 1 = (openEdges u t.val).card := by
      rw [hO']; exact card_erase_add_one hopen
    have hV' := activeVerts_succ_of_close hloop t hopen
    by_cases hdeg : ((openEdges u t.val).filter fun f ↦ u t.castSucc ∈ f).card = 1
    · have hst : stepType u t = 2 := by simp [stepType, hopen, hdeg]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdeg h)] at hV'
      have hcardV : (activeVerts u (t.val + 1) (by omega)).card + 1 =
          (activeVerts u t.val (by omega)).card := by
        rw [hV']; exact card_erase_add_one (mem_insert_self _ _)
      rw [hst]; simp only [potential]; omega
    · have hst : stepType u t = 3 := by simp [stepType, hopen, hdeg]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdeg)] at hV'
      rw [hst]; simp only [potential, hV']; omega

private lemma card_branching_le_cycleOpen {u : Fin (2 * k + 1) → Fin n} (hu : IsClosedEvenWalk u) :
    (Finset.univ.filter fun t : Fin (2 * k) ↦ stepType u t = 3).card ≤
      (Finset.univ.filter fun t : Fin (2 * k) ↦ stepType u t = 1).card := by
  have hsum_le :
      ∑ t : Fin (2 * k), (potential u (t.val + 1) (by omega) - potential u t.val (by omega)) ≤
        ∑ t : Fin (2 * k),
          ((if stepType u t = 1 then (1 : ℤ) else 0) -
            (if stepType u t = 3 then (1 : ℤ) else 0)) :=
    Finset.sum_le_sum fun t _ ↦ potential_step hu.2.1 t
  let f : ℕ → ℤ := fun m ↦ if hm : m ≤ 2 * k then potential u m hm else 0
  have htelesc :
      ∑ t : Fin (2 * k), (potential u (t.val + 1) (by omega) - potential u t.val (by omega)) =
        f (2 * k) - f 0 := by
    rw [← Finset.sum_range_sub f (2 * k), ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [f, show t.val + 1 ≤ 2 * k by omega, show t.val ≤ 2 * k by omega]
  rw [htelesc] at hsum_le
  simp only [f, Nat.zero_le, le_rfl, ↓reduceDIte, potential_end hu, potential_zero, sub_self,
    Finset.sum_sub_distrib, Finset.sum_boole] at hsum_le
  omega

private lemma card_open_steps {u : Fin (2 * k + 1) → Fin n} (hu : IsClosedEvenWalk u) :
    (Finset.univ.filter fun t : Fin (2 * k) ↦ stepType u t = 0).card +
      (Finset.univ.filter fun t : Fin (2 * k) ↦ stepType u t = 1).card = k := by
  have hstep : ∀ t : Fin (2 * k),
      ((openEdges u (t.val + 1)).card : ℤ) - ((openEdges u t.val).card : ℤ) =
        if walkEdge u t ∉ openEdges u t.val then 1 else -1 := by
    intro t; have hO := openEdges_succ u t
    by_cases hmem : walkEdge u t ∈ openEdges u t.val
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)] at hO
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd hmem h), hO]
      have := card_erase_add_one hmem; omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmem)] at hO
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h), hO, card_insert_of_notMem hmem]; omega
  have htelesc :
      ∑ t : Fin (2 * k), (if walkEdge u t ∉ openEdges u t.val then (1 : ℤ) else -1) = 0 := by
    simp_rw [← hstep]
    rw [Fin.sum_univ_eq_sum_range
        (fun m ↦ ((openEdges u (m + 1)).card : ℤ) - ((openEdges u m).card : ℤ)),
      Finset.sum_range_sub (fun m ↦ ((openEdges u m).card : ℤ)) (2 * k),
      openEdges_end hu, openEdges_zero]
    simp
  have hrew : ∑ t : Fin (2 * k), (if walkEdge u t ∉ openEdges u t.val then (1 : ℤ) else -1) =
      2 * ((Finset.univ.filter
        fun t : Fin (2 * k) ↦ walkEdge u t ∉ openEdges u t.val).card : ℤ) - (2 * k : ℤ) := by
    have hpt (t : Fin (2 * k)) : (if walkEdge u t ∉ openEdges u t.val then (1 : ℤ) else -1) =
        2 * (if walkEdge u t ∉ openEdges u t.val then (1 : ℤ) else 0) - 1 := by split_ifs <;> rfl
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul, Nat.cast_ofNat]
  have hopen_eq :
      (Finset.univ.filter fun t : Fin (2 * k) ↦ walkEdge u t ∉ openEdges u t.val).card = k := by
    omega
  have hdisj : (Finset.univ.filter fun t : Fin (2 * k) ↦ walkEdge u t ∉ openEdges u t.val) =
      (Finset.univ.filter fun t : Fin (2 * k) ↦ stepType u t = 0) ∪
        (Finset.univ.filter fun t : Fin (2 * k) ↦ stepType u t = 1) := by
    ext t; simp only [mem_union, mem_filter, mem_univ, true_and]
    dsimp only [stepType]; split_ifs <;> simp_all
  rw [hdisj, card_union_of_disjoint] at hopen_eq
  · exact hopen_eq
  · rw [Finset.disjoint_filter]; intro t _ h0 h1; rw [h0] at h1; exact absurd h1 (by decide)

private lemma visitedVerts_end_eq_image (u : Fin (2 * k + 1) → Fin n) :
    visitedVerts u (2 * k) le_rfl = Finset.univ.image u := by
  ext z; simp [visitedVerts]

private def freshSteps (u : Fin (2 * k + 1) → Fin n) : Finset (Fin (2 * k)) :=
  Finset.univ.filter fun t : Fin (2 * k) ↦ stepType u t = 0

private lemma card_freshSteps (u : Fin (2 * k + 1) → Fin n) :
    (freshSteps u).card + 1 = (Finset.univ.image u).card := by
  have hstep : ∀ t : Fin (2 * k),
      ((visitedVerts u (t.val + 1) (by omega)).card : ℤ) -
          ((visitedVerts u t.val (by omega)).card : ℤ) =
        if stepType u t = 0 then 1 else 0 := by
    intro t; rw [visitedVerts_succ]
    by_cases hy : u t.succ ∈ visitedVerts u t.val (by omega)
    · rw [insert_eq_of_mem hy, sub_self]
      have hne0 : stepType u t ≠ 0 := by simp only [stepType]; split_ifs <;> simp_all
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne0)]
    · rw [card_insert_of_notMem hy]
      have hopen : walkEdge u t ∉ openEdges u t.val := fun hm ↦
        hy (mem_visitedVerts_of_mem_openEdges (by omega) hm (Sym2.mem_mk_right _ _))
      have hst : stepType u t = 0 := by simp [stepType, hopen, hy]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hst h)]; omega
  let f : ℕ → ℤ := fun m ↦ if hm : m ≤ 2 * k then ((visitedVerts u m hm).card : ℤ) else 0
  have hsum : ∑ t : Fin (2 * k), (if stepType u t = 0 then (1 : ℤ) else 0) =
      ((Finset.univ.image u).card : ℤ) - 1 := by
    simp_rw [← hstep]
    have h0 : visitedVerts u 0 (Nat.zero_le _) = {u 0} := by
      ext z; simp [visitedVerts, Fin.eq_zero]
    have hcongr : ∑ t : Fin (2 * k), (((visitedVerts u (t.val + 1) (by omega)).card : ℤ) -
        ((visitedVerts u t.val (by omega)).card : ℤ)) =
        ∑ m ∈ Finset.range (2 * k), (f (m + 1) - f m) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp [f, show t.val + 1 ≤ 2 * k by omega, show t.val ≤ 2 * k by omega]
    rw [hcongr, Finset.sum_range_sub f (2 * k)]
    simp [f, h0, visitedVerts_end_eq_image]
  simp only [Finset.sum_boole] at hsum; simp only [freshSteps]; omega

/-- Any closed even walk visits at least `1` vertex. -/
theorem IsClosedEvenWalk.one_le_card_image {u : Fin (2 * k + 1) → Fin n}
    (_hu : IsClosedEvenWalk u) : 1 ≤ (Finset.univ.image u).card := by
  have := card_freshSteps u; omega

/-- Any closed even walk of length `2 * k` visits at most `k + 1` distinct vertices. -/
theorem IsClosedEvenWalk.card_image_le {u : Fin (2 * k + 1) → Fin n}
    (hu : IsClosedEvenWalk u) : (Finset.univ.image u).card ≤ k + 1 := by
  have hf := card_freshSteps u
  have ho := card_open_steps hu
  simp only [freshSteps] at hf
  omega

/-- The number of distinct undirected edges traversed by a walk `u` is at least `|im u| - 1`. -/
theorem card_image_s_edge_ge (u : Fin (2 * k + 1) → Fin n) :
    (Finset.univ.image u).card - 1 ≤
      (Finset.univ.image fun t : Fin (2 * k) ↦ s(u t.castSucc, u t.succ)).card := by
  change (Finset.univ.image u).card - 1 ≤ (Finset.univ.image (walkEdge u)).card
  have hf := card_freshSteps u
  have hsub : (freshSteps u).image (walkEdge u) ⊆ Finset.univ.image (walkEdge u) :=
    image_subset_image (subset_univ _)
  have hinj : Set.InjOn (walkEdge u) (freshSteps u : Set (Fin (2 * k))) := by
    intro t₁ ht₁ t₂ ht₂ heq
    simp only [Finset.mem_coe, freshSteps, mem_filter, mem_univ, true_and] at ht₁ ht₂
    have hnot : ∀ t : Fin (2 * k), stepType u t = 0 →
        u t.succ ∉ visitedVerts u t.val (by omega) := by
      intro t ht
      simp only [stepType] at ht
      by_cases h1 : walkEdge u t ∉ openEdges u t.val
      · by_cases h2 : u t.succ ∉ visitedVerts u t.val (by omega)
        · exact h2
        · simp [h1, h2] at ht
      · simp only [h1, ↓reduceIte] at ht
        split_ifs at ht <;> exact absurd ht (by decide)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : u t₂.succ ∈ walkEdge u t₁ := by rw [heq]; exact Sym2.mem_mk_right _ _
      simp only [walkEdge, Sym2.mem_iff] at hmem
      have hvis : u t₂.succ ∈ visitedVerts u t₂.val (by omega) := by
        simp only [visitedVerts, mem_image, mem_univ, true_and]
        rcases hmem with h | h
        · exact ⟨⟨t₁.val, by omega⟩, h.symm⟩
        · exact ⟨⟨t₁.val + 1, by omega⟩, h.symm⟩
      exact hnot t₂ ht₂ hvis
    · have hmem : u t₁.succ ∈ walkEdge u t₂ := by rw [← heq]; exact Sym2.mem_mk_right _ _
      simp only [walkEdge, Sym2.mem_iff] at hmem
      have hvis : u t₁.succ ∈ visitedVerts u t₁.val (by omega) := by
        simp only [visitedVerts, mem_image, mem_univ, true_and]
        rcases hmem with h | h
        · exact ⟨⟨t₂.val, by omega⟩, h.symm⟩
        · exact ⟨⟨t₂.val + 1, by omega⟩, h.symm⟩
      exact hnot t₁ ht₁ hvis
  have hcard := Finset.card_image_of_injOn hinj
  have hle := Finset.card_le_card hsub
  omega

private def freeSteps (u : Fin (2 * k + 1) → Fin n) : Finset (Fin (2 * k)) :=
  Finset.univ.filter fun t : Fin (2 * k) ↦ stepType u t = 1 ∨ stepType u t = 3

private lemma card_freeSteps_le {u : Fin (2 * k + 1) → Fin n} (hu : IsClosedEvenWalk u) :
    (freeSteps u).card ≤ 2 * (k + 1 - (Finset.univ.image u).card) := by
  have hdisj : freeSteps u =
      (Finset.univ.filter fun t : Fin (2 * k) ↦ stepType u t = 1) ∪
        (Finset.univ.filter fun t : Fin (2 * k) ↦ stepType u t = 3) := by
    ext t; simp [freeSteps]
  rw [hdisj, card_union_of_disjoint]
  · have hbr := card_branching_le_cycleOpen hu
    have ho := card_open_steps hu
    have hf := card_freshSteps u
    simp only [freshSteps] at hf
    omega
  · rw [Finset.disjoint_filter]
    intro t _ h1 h3; rw [h1] at h3; exact absurd h3 (by decide)

private def vertOrder (u : Fin (2 * k + 1) → Fin n) {v : ℕ}
    (hv : (Finset.univ.image u).card = v) : Fin v → Fin n :=
  fun i ↦
    if hi : i.val = 0 then u 0
    else
      u ((freshSteps u).orderEmbOfFin (k := v - 1) (by have := card_freshSteps u; omega)
        ⟨i.val - 1, by omega⟩).succ

private lemma vertOrder_surj (u : Fin (2 * k + 1) → Fin n) {v : ℕ}
    (hv : (Finset.univ.image u).card = v) (z : Fin n) (hz : z ∈ Finset.univ.image u) :
    ∃ i : Fin v, vertOrder u hv i = z := by
  have hv_pos : 0 < v := by
    rw [← hv]; exact Finset.card_pos.mpr ⟨u 0, mem_image_of_mem u (mem_univ 0)⟩
  by_cases hz0 : z = u 0
  · exact ⟨⟨0, hv_pos⟩, by simp [vertOrder, hz0]⟩
  · have hex : ∃ t : Fin (2 * k), stepType u t = 0 ∧ u t.succ = z := by
      have hz_vis : z ∈ visitedVerts u (2 * k) le_rfl := by
        rwa [visitedVerts_end_eq_image]
      have hprop : ∀ m : ℕ, (hm : m ≤ 2 * k) → z ∈ visitedVerts u m hm →
          ∃ t : Fin (2 * k), t.val < m ∧ stepType u t = 0 ∧ u t.succ = z := by
        intro m
        induction m with
        | zero =>
          intro hm hzm
          have h0 : visitedVerts u 0 hm = {u 0} := by
            ext w; simp [visitedVerts, Fin.eq_zero]
          rw [h0, mem_singleton] at hzm
          exact (hz0 hzm).elim
        | succ m ih =>
          intro hm hzm
          let t : Fin (2 * k) := ⟨m, by omega⟩
          rw [show visitedVerts u (m + 1) hm = insert (u t.succ) (visitedVerts u m (by omega))
            from visitedVerts_succ u t] at hzm
          by_cases hprev : z ∈ visitedVerts u m (by omega)
          · obtain ⟨t', ht'lt, ht'0, ht'eq⟩ := ih (by omega) hprev
            exact ⟨t', by omega, ht'0, ht'eq⟩
          · rcases mem_insert.mp hzm with rfl | hmem
            · have hopen : walkEdge u t ∉ openEdges u t.val := fun ho ↦
                hprev (mem_visitedVerts_of_mem_openEdges (by omega) ho (Sym2.mem_mk_right _ _))
              have hst : stepType u t = 0 := by
                simp only [stepType, hopen]
                exact ite_eq_left_iff.mpr fun h ↦ absurd (by simpa [t] using hprev) h
              exact ⟨t, by simp [t], hst, rfl⟩
            · exact (hprev hmem).elim
      obtain ⟨t, _, ht0, hteq⟩ := hprop (2 * k) le_rfl hz_vis
      exact ⟨t, ht0, hteq⟩
    obtain ⟨t, ht0, hteq⟩ := hex
    have hcard : (freshSteps u).card = v - 1 := by
      have := card_freshSteps u; omega
    have hmem : t ∈ freshSteps u := by simp [freshSteps, ht0]
    let emb := (freshSteps u).orderEmbOfFin hcard
    have hrng : t ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]
      exact hmem
    obtain ⟨j, hj⟩ := hrng
    refine ⟨⟨j.val + 1, by omega⟩, ?_⟩
    simp only [vertOrder, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
      Nat.add_sub_cancel]
    change u (emb j).succ = z
    rw [hj, hteq]

private noncomputable def vertIdx (u : Fin (2 * k + 1) → Fin n) {v : ℕ}
    (hv : (Finset.univ.image u).card = v) (z : Fin n) (hz : z ∈ Finset.univ.image u) : Fin v :=
  Classical.choose (vertOrder_surj u hv z hz)

private lemma vertOrder_vertIdx (u : Fin (2 * k + 1) → Fin n) {v : ℕ}
    (hv : (Finset.univ.image u).card = v) (z : Fin n) (hz : z ∈ Finset.univ.image u) :
    vertOrder u hv (vertIdx u hv z hz) = z :=
  Classical.choose_spec (vertOrder_surj u hv z hz)

private noncomputable def freeChoice {v : ℕ} (u : Fin (2 * k + 1) → Fin n)
    (hu : IsClosedEvenWalk u) (hv : (Finset.univ.image u).card = v) :
    Fin (2 * (k + 1 - v)) → Fin v :=
  fun i ↦
    if hi : i.val < (freeSteps u).card then
      let t := (freeSteps u).orderEmbOfFin rfl ⟨i.val, hi⟩
      vertIdx u hv (u t.succ) (mem_image_of_mem u (mem_univ _))
    else
      ⟨0, by have := hu.one_le_card_image; omega⟩

private lemma orderEmbOfFin_congr {α : Type*} [LinearOrder α] {s₁ s₂ : Finset α}
    (hs : s₁ = s₂) {m : ℕ} (h₁ : s₁.card = m) (h₂ : s₂.card = m) (j : Fin m) :
    s₁.orderEmbOfFin h₁ j = s₂.orderEmbOfFin h₂ j := by
  subst hs
  rfl

private lemma orderEmbOfFin_self_congr {α : Type*} [LinearOrder α] {s₁ s₂ : Finset α}
    (hs : s₁ = s₂) {i : ℕ} (hi₁ : i < s₁.card) (hi₂ : i < s₂.card) :
    s₁.orderEmbOfFin rfl ⟨i, hi₁⟩ = s₂.orderEmbOfFin rfl ⟨i, hi₂⟩ := by
  subst hs
  rfl

private lemma freeStep_eq_of_encode_eq {v : ℕ} {u₁ u₂ : Fin (2 * k + 1) → Fin n}
    (hu₁ : IsClosedEvenWalk u₁) (hv₁ : (Finset.univ.image u₁).card = v)
    (hu₂ : IsClosedEvenWalk u₂) (hv₂ : (Finset.univ.image u₂).card = v)
    (hvo : vertOrder u₁ hv₁ = vertOrder u₂ hv₂)
    (hfree_eq : freeSteps u₁ = freeSteps u₂)
    (hfc : freeChoice u₁ hu₁ hv₁ = freeChoice u₂ hu₂ hv₂)
    {t : Fin (2 * k)} (hmem : t ∈ freeSteps u₁) :
    u₁ t.succ = u₂ t.succ := by
  let emb1 := (freeSteps u₁).orderEmbOfFin rfl
  have hrng : t ∈ Set.range emb1 := by
    rw [Finset.range_orderEmbOfFin]; exact hmem
  obtain ⟨j, hj⟩ := hrng
  have hjlt : j.val < 2 * (k + 1 - v) := by
    have := card_freeSteps_le hu₁; omega
  have hfcj := congrFun hfc ⟨j.val, hjlt⟩
  have hjlt1 : j.val < (freeSteps u₁).card := j.isLt
  have hjlt2 : j.val < (freeSteps u₂).card := by rwa [← hfree_eq]
  simp only [freeChoice, hjlt1, hjlt2, ↓reduceDIte] at hfcj
  have ht1 : (freeSteps u₁).orderEmbOfFin rfl ⟨j.val, hjlt1⟩ = t := hj
  have ht2 : (freeSteps u₂).orderEmbOfFin rfl ⟨j.val, hjlt2⟩ = t :=
    (orderEmbOfFin_self_congr hfree_eq hjlt1 hjlt2).symm.trans ht1
  have hidx : vertIdx u₁ hv₁ (u₁ t.succ) (mem_image_of_mem u₁ (mem_univ _)) =
      vertIdx u₂ hv₂ (u₂ t.succ) (mem_image_of_mem u₂ (mem_univ _)) := by
    simpa only [ht1, ht2] using hfcj
  have hvo1 := vertOrder_vertIdx u₁ hv₁ (u₁ t.succ) (mem_image_of_mem u₁ (mem_univ _))
  have hvo2 := vertOrder_vertIdx u₂ hv₂ (u₂ t.succ) (mem_image_of_mem u₂ (mem_univ _))
  rw [← hvo1, ← hvo2, hvo, hidx]

/-- **Combinatorial even-walk counting bound**: the number of closed even walks of length `2 * k`
on `Fin n` visiting exactly `v` distinct vertices is at most
`n ^ v * 4 ^ (2 * k) * v ^ (2 * (k + 1 - v))`. -/
theorem card_isClosedEvenWalk_le (n k v : ℕ) :
    let _ := Classical.decPred fun u : Fin (2 * k + 1) → Fin n ↦
      IsClosedEvenWalk u ∧ (Finset.univ.image u).card = v
    (Finset.univ.filter fun u : Fin (2 * k + 1) → Fin n ↦
      IsClosedEvenWalk u ∧ (Finset.univ.image u).card = v).card ≤
      n ^ v * 4 ^ (2 * k) * v ^ (2 * (k + 1 - v)) := by
  classical
  let _ := Classical.decPred fun u : Fin (2 * k + 1) → Fin n ↦
    IsClosedEvenWalk u ∧ (Finset.univ.image u).card = v
  let S := Finset.univ.filter fun u : Fin (2 * k + 1) → Fin n ↦
    IsClosedEvenWalk u ∧ (Finset.univ.image u).card = v
  let Code := (Fin v → Fin n) × (Fin (2 * k) → Fin 4) × (Fin (2 * (k + 1 - v)) → Fin v)
  let enc : {u // u ∈ S} → Code := fun ⟨u, huS⟩ ↦
    let h := (mem_filter.mp huS).2
    (vertOrder u h.2, stepType u, freeChoice u h.1 h.2)
  have hinj : Function.Injective enc := by
    rintro ⟨u₁, hu₁S⟩ ⟨u₂, hu₂S⟩ heq
    obtain ⟨hu₁, hv₁⟩ := (mem_filter.mp hu₁S).2
    obtain ⟨hu₂, hv₂⟩ := (mem_filter.mp hu₂S).2
    have hvo : vertOrder u₁ hv₁ = vertOrder u₂ hv₂ := congrArg Prod.fst heq
    have hst : stepType u₁ = stepType u₂ := congrArg (fun p ↦ p.2.1) heq
    have hfc : freeChoice u₁ hu₁ hv₁ = freeChoice u₂ hu₂ hv₂ := congrArg (fun p ↦ p.2.2) heq
    have hfresh_eq : freshSteps u₁ = freshSteps u₂ := by
      ext t; simp [freshSteps, hst]
    have hfree_eq : freeSteps u₁ = freeSteps u₂ := by
      ext t; simp [freeSteps, hst]
    have hv_pos : 0 < v := by have := hu₁.one_le_card_image; omega
    have hu_eq : ∀ m : ℕ, (hm : m ≤ 2 * k) → u₁ ⟨m, by omega⟩ = u₂ ⟨m, by omega⟩ := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro hm
        cases m with
        | zero =>
          have h0 := congrFun hvo ⟨0, hv_pos⟩
          simpa [vertOrder] using h0
        | succ m =>
          let t : Fin (2 * k) := ⟨m, by omega⟩
          have hst_t : stepType u₁ t = stepType u₂ t := congrFun hst t
          have hO_eq : openEdges u₁ m = openEdges u₂ m := by
            ext e
            simp only [openEdges, mem_filter, mem_univ, true_and]
            have hf_eq :
                (Finset.univ.filter fun j : Fin (2 * k) ↦ j.val < m ∧ walkEdge u₁ j = e) =
                  (Finset.univ.filter fun j : Fin (2 * k) ↦ j.val < m ∧ walkEdge u₂ j = e) := by
              ext j
              simp only [mem_filter, mem_univ, true_and]
              refine and_congr_right fun hjm ↦ ?_
              have h1 : u₁ j.castSucc = u₂ j.castSucc := ih j.val (by omega) (by omega)
              have h2 : u₁ j.succ = u₂ j.succ := ih (j.val + 1) (by omega) (by omega)
              simp [walkEdge, h1, h2]
            rw [hf_eq]
          have hprev : u₁ t.castSucc = u₂ t.castSucc := ih m (by omega) (by omega)
          have hcases : stepType u₁ t = 0 ∨ stepType u₁ t = 1 ∨ stepType u₁ t = 2 ∨
              stepType u₁ t = 3 := by
            have hlt : (stepType u₁ t).val < 4 := (stepType u₁ t).isLt
            rcases (by omega : (stepType u₁ t).val = 0 ∨ (stepType u₁ t).val = 1 ∨
              (stepType u₁ t).val = 2 ∨ (stepType u₁ t).val = 3) with h | h | h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Or.inl (Fin.ext h))
            · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
            · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
          rcases hcases with h0 | h1 | h2 | h3
          · have hmem : t ∈ freshSteps u₁ := by simp [freshSteps, h0]
            have hcard1 : (freshSteps u₁).card = v - 1 := by
              have := card_freshSteps u₁; omega
            have hcard2 : (freshSteps u₂).card = v - 1 := by
              have := card_freshSteps u₂; omega
            let emb1 := (freshSteps u₁).orderEmbOfFin hcard1
            have hrng : t ∈ Set.range emb1 := by
              rw [Finset.range_orderEmbOfFin]; exact hmem
            obtain ⟨j, hj⟩ := hrng
            have hvj := congrFun hvo ⟨j.val + 1, by omega⟩
            simp only [vertOrder, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
              Nat.add_sub_cancel] at hvj
            have ht1 : (freshSteps u₁).orderEmbOfFin hcard1 j = t := hj
            have ht2 : (freshSteps u₂).orderEmbOfFin hcard2 j = t :=
              (orderEmbOfFin_congr hfresh_eq hcard1 hcard2 j).symm.trans ht1
            have hvj' : u₁ ((freshSteps u₁).orderEmbOfFin hcard1 j).succ =
                u₂ ((freshSteps u₂).orderEmbOfFin hcard2 j).succ := hvj
            rw [ht1, ht2] at hvj'
            exact hvj'
          · exact freeStep_eq_of_encode_eq hu₁ hv₁ hu₂ hv₂ hvo hfree_eq hfc (t := t)
              (by simp [freeSteps, h1])
          · have hstep2 {w : Fin (2 * k + 1) → Fin n} (hw : stepType w t = 2) :
                walkEdge w t ∈ openEdges w m ∧
                  ((openEdges w m).filter fun f ↦ w t.castSucc ∈ f).card = 1 := by
              dsimp only [stepType] at hw
              by_cases ha : walkEdge w t ∉ openEdges w t.val
              · rw [ite_eq_left_of_eq_true _ _ (eq_true ha)] at hw
                split_ifs at hw <;> exact absurd hw (by decide)
              · rw [ite_eq_right_of_eq_false _ _ (eq_false ha)] at hw
                by_cases hc : ((openEdges w t.val).filter fun f ↦ w t.castSucc ∈ f).card = 1
                · exact ⟨not_not.mp (by simpa [t] using ha), by simpa [t] using hc⟩
                · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hw
                  exact absurd hw (by decide)
            have hclose1 := hstep2 h2
            have hclose2 := hstep2 (hst_t.symm.trans h2)
            have hmem1 : walkEdge u₁ t ∈ (openEdges u₁ m).filter fun f ↦ u₁ t.castSucc ∈ f :=
              mem_filter.mpr ⟨hclose1.1, Sym2.mem_mk_left _ _⟩
            have hmem2 : walkEdge u₂ t ∈ (openEdges u₁ m).filter fun f ↦ u₁ t.castSucc ∈ f := by
              rw [hO_eq, hprev]
              exact mem_filter.mpr ⟨hclose2.1, Sym2.mem_mk_left _ _⟩
            obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hclose1.2
            have he1 : walkEdge u₁ t = g := mem_singleton.mp (hg ▸ hmem1)
            have he2 : walkEdge u₂ t = g := mem_singleton.mp (hg ▸ hmem2)
            have hedge_eq : s(u₁ t.castSucc, u₁ t.succ) = s(u₂ t.castSucc, u₂ t.succ) :=
              he1.trans he2.symm
            rw [← hprev] at hedge_eq
            have hpair := Sym2.eq_iff.mp hedge_eq
            rcases hpair with ⟨_, hEq⟩ | ⟨hself, _⟩
            · exact hEq
            · exact (hu₂.2.1 t (hprev.symm.trans hself)).elim
          · exact freeStep_eq_of_encode_eq hu₁ hv₁ hu₂ hv₂ hvo hfree_eq hfc (t := t)
              (by simp [freeSteps, h3])
    apply Subtype.ext
    funext ⟨m, hm⟩
    exact hu_eq m (by omega)
  change S.card ≤ _
  calc S.card = Fintype.card {u // u ∈ S} := (Fintype.card_coe S).symm
    _ ≤ Fintype.card Code := Fintype.card_le_of_injective enc hinj
    _ = n ^ v * 4 ^ (2 * k) * v ^ (2 * (k + 1 - v)) := by
      simp [Code, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, mul_assoc]

end EvenWalkCombinatorics

end ProbabilityTheory
