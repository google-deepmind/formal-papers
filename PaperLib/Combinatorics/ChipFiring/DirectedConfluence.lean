module

public import PaperLib.Combinatorics.Digraph.Basic

import Mathlib.Data.List.Count

/-!
# Global Confluence of Unlabeled Chip-Firing on Directed Graphs

This module proves the global confluence and vertex firing-count invariance theorem of Björner and
Lovász (1992) for unlabeled chip-firing on arbitrary locally out-finite directed graphs `Digraph V`:

1. **Unlabeled chip-firing dynamics**: `Digraph.CanUnlabeledFire`, `Digraph.unlabeledFire`,
   `Digraph.unlabeledFireSeq`, `Digraph.IsLegalUnlabeledFiringSeq`, and
   `Digraph.IsStableUnlabeledConfig` on any `D : Digraph V` satisfying
   `∀ v : V, (D.outNeighborSet v).Finite`, with a finite-graph bridge via `Digraph.outDegree`.
2. **Conservation and commutation**: the per-vertex chip balance identity
   (`Digraph.IsLegalUnlabeledFiringSeq.unlabeledFireSeq_add_count_mul`), permutation invariance
   (`Digraph.IsLegalUnlabeledFiringSeq.unlabeledFireSeq_eq_of_perm`), and prefix commutation when
   moving a ready vertex past a disjoint firing list
   (`Digraph.IsLegalUnlabeledFiringSeq.comm_head_of_notMem`).
3. **Global confluence (Björner–Lovász 1992, Theorem 1.1)**: any terminating legal sequence from an
   initial configuration `c : V → ℕ` bounds every vertex's firing multiplicity and total length in
   every other legal sequence from `c` (`count_le_of_isStable`, `length_le_of_isStable`), so all
   terminating legal sequences from `c` fire every vertex the exact same number of times, have the
   exact same length, and reach the exact same stable configuration (`count_eq_of_isStable`,
   `length_eq_of_isStable`, `unlabeledFireSeq_eq_of_isStable`).
4. **Non-vacuity and sharpness witnesses**: an explicit stabilizing 3-vertex out-tree on `Fin 3`
   attaining a unique stable configuration and length bound, together with a 2-vertex directed
   cycle on `Fin 2` witnessing unbounded legal firing sequences when no stable configuration exists.

## Main declarations

- `Digraph.CanUnlabeledFire`, `Digraph.unlabeledFire`, `Digraph.unlabeledFireSeq`,
  `Digraph.IsLegalUnlabeledFiringSeq`, `Digraph.IsStableUnlabeledConfig`
- `Digraph.canUnlabeledFire_iff_outDegree`
- `Digraph.IsLegalUnlabeledFiringSeq.unlabeledFireSeq_add_count_mul`
- `Digraph.IsLegalUnlabeledFiringSeq.unlabeledFireSeq_eq_of_perm`
- `Digraph.IsLegalUnlabeledFiringSeq.comm_head_of_notMem`
- `Digraph.IsLegalUnlabeledFiringSeq.count_le_of_isStable`
- `Digraph.IsLegalUnlabeledFiringSeq.length_le_of_isStable`
- `Digraph.IsLegalUnlabeledFiringSeq.count_eq_of_isStable`
- `Digraph.IsLegalUnlabeledFiringSeq.length_eq_of_isStable`
- `Digraph.IsLegalUnlabeledFiringSeq.unlabeledFireSeq_eq_of_isStable`
- `Digraph.exists_unique_stable_outTreeFinThree`, `Digraph.exists_unbounded_cycleFinTwo`

## References

* Ryota Inagaki, Tanya Khovanova, Austin Luo, *Permutation-based Strategies for Labeled
  Chip-Firing on $k$-ary Trees*, arXiv:2503.09577 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Digraph

section UnlabeledChipFiring

variable {V : Type*}

/-- A vertex `v` in a locally out-finite digraph `D` can fire in configuration `c : V → ℕ`
when `v` has positive finite outdegree and at least `(D.outNeighborSet v).ncard` chips. -/
def CanUnlabeledFire (D : Digraph V) (_ : ∀ v : V, (D.outNeighborSet v).Finite)
    (c : V → ℕ) (v : V) : Prop :=
  0 < (D.outNeighborSet v).ncard ∧ (D.outNeighborSet v).ncard ≤ c v

theorem canUnlabeledFire_def (D : Digraph V) (hfin : ∀ v : V, (D.outNeighborSet v).Finite)
    (c : V → ℕ) (v : V) :
    D.CanUnlabeledFire hfin c v =
      (0 < (D.outNeighborSet v).ncard ∧ (D.outNeighborSet v).ncard ≤ c v) := by
  rfl

@[simp, grind =]
theorem canUnlabeledFire_iff (D : Digraph V) (hfin : ∀ v : V, (D.outNeighborSet v).Finite)
    (c : V → ℕ) (v : V) :
    D.CanUnlabeledFire hfin c v ↔
      0 < (D.outNeighborSet v).ncard ∧ (D.outNeighborSet v).ncard ≤ c v := by
  rfl

/-- On a finite digraph, `CanUnlabeledFire` expresses `0 < D.outDegree v ≤ c v`. -/
theorem canUnlabeledFire_iff_outDegree [Fintype V] (D : Digraph V) (c : V → ℕ) (v : V) :
    D.CanUnlabeledFire (fun _ ↦ Set.toFinite _) c v ↔
      0 < D.outDegree v ∧ D.outDegree v ≤ c v := by
  simp [canUnlabeledFire_iff, D.outDegree_eq_ncard v]

/-- Firing vertex `v` on configuration `c` removes `(D.outNeighborSet v).ncard` chips from `v`
and adds one chip to each out-neighbor of `v`. -/
noncomputable def unlabeledFire (D : Digraph V) (_ : ∀ v : V, (D.outNeighborSet v).Finite)
    (c : V → ℕ) (v w : V) : ℕ := by
  classical
  exact (c w - if w = v then (D.outNeighborSet v).ncard else 0) +
    if D.Adj v w then 1 else 0

@[simp]
theorem unlabeledFire_apply_self (D : Digraph V) (hfin : ∀ v : V, (D.outNeighborSet v).Finite)
    (c : V → ℕ) (v : V) :
    D.unlabeledFire hfin c v v =
      (c v - (D.outNeighborSet v).ncard) +
        by classical exact if D.Adj v v then 1 else 0 := by
  classical simp [unlabeledFire]

@[simp]
theorem unlabeledFire_apply_ne (D : Digraph V) (hfin : ∀ v : V, (D.outNeighborSet v).Finite)
    (c : V → ℕ) {v w : V} (hvw : w ≠ v) :
    D.unlabeledFire hfin c v w =
      c w + by classical exact if D.Adj v w then 1 else 0 := by
  classical simp [unlabeledFire, hvw]

theorem le_unlabeledFire_of_ne (D : Digraph V) (hfin : ∀ v : V, (D.outNeighborSet v).Finite)
    (c : V → ℕ) {v w : V} (hvw : w ≠ v) :
    c w ≤ D.unlabeledFire hfin c v w := by
  rw [D.unlabeledFire_apply_ne hfin c hvw]
  exact Nat.le_add_right _ _

/-- Applying a finite list `L : List V` of firings sequentially to configuration `c`. -/
noncomputable def unlabeledFireSeq (D : Digraph V)
    (hfin : ∀ v : V, (D.outNeighborSet v).Finite) : (V → ℕ) → List V → (V → ℕ)
  | c, [] => c
  | c, v :: L => D.unlabeledFireSeq hfin (D.unlabeledFire hfin c v) L

@[simp]
theorem unlabeledFireSeq_nil (D : Digraph V) (hfin : ∀ v : V, (D.outNeighborSet v).Finite)
    (c : V → ℕ) :
    D.unlabeledFireSeq hfin c [] = c := by
  rfl

@[simp]
theorem unlabeledFireSeq_cons (D : Digraph V) (hfin : ∀ v : V, (D.outNeighborSet v).Finite)
    (c : V → ℕ) (v : V) (L : List V) :
    D.unlabeledFireSeq hfin c (v :: L) =
      D.unlabeledFireSeq hfin (D.unlabeledFire hfin c v) L := by
  rfl

@[simp]
theorem unlabeledFireSeq_append (D : Digraph V) (hfin : ∀ v : V, (D.outNeighborSet v).Finite)
    (c : V → ℕ) (A B : List V) :
    D.unlabeledFireSeq hfin c (A ++ B) =
      D.unlabeledFireSeq hfin (D.unlabeledFireSeq hfin c A) B := by
  induction A generalizing c with
  | nil => simp
  | cons v A ih => simp [ih]

/-- `L : List V` is a legal unlabeled firing sequence starting from `c` if every vertex in `L`
can fire at the time it is fired. -/
def IsLegalUnlabeledFiringSeq (D : Digraph V)
    (hfin : ∀ v : V, (D.outNeighborSet v).Finite) : (V → ℕ) → List V → Prop
  | _, [] => True
  | c, v :: L => D.CanUnlabeledFire hfin c v ∧
      D.IsLegalUnlabeledFiringSeq hfin (D.unlabeledFire hfin c v) L

@[simp]
theorem isLegalUnlabeledFiringSeq_nil (D : Digraph V)
    (hfin : ∀ v : V, (D.outNeighborSet v).Finite) (c : V → ℕ) :
    D.IsLegalUnlabeledFiringSeq hfin c [] ↔ True := by
  rfl

@[simp]
theorem isLegalUnlabeledFiringSeq_cons (D : Digraph V)
    (hfin : ∀ v : V, (D.outNeighborSet v).Finite) (c : V → ℕ) (v : V) (L : List V) :
    D.IsLegalUnlabeledFiringSeq hfin c (v :: L) ↔
      D.CanUnlabeledFire hfin c v ∧
        D.IsLegalUnlabeledFiringSeq hfin (D.unlabeledFire hfin c v) L := by
  rfl

theorem isLegalUnlabeledFiringSeq_append (D : Digraph V)
    (hfin : ∀ v : V, (D.outNeighborSet v).Finite) (c : V → ℕ) (A B : List V) :
    D.IsLegalUnlabeledFiringSeq hfin c (A ++ B) ↔
      D.IsLegalUnlabeledFiringSeq hfin c A ∧
        D.IsLegalUnlabeledFiringSeq hfin (D.unlabeledFireSeq hfin c A) B := by
  induction A generalizing c with
  | nil => simp
  | cons v A ih =>
    simp only [List.cons_append, isLegalUnlabeledFiringSeq_cons, unlabeledFireSeq_cons, ih,
      and_assoc]

/-- Configuration `c` is stable if no vertex can fire. -/
def IsStableUnlabeledConfig (D : Digraph V) (hfin : ∀ v : V, (D.outNeighborSet v).Finite)
    (c : V → ℕ) : Prop :=
  ∀ v : V, ¬ D.CanUnlabeledFire hfin c v

theorem isStableUnlabeledConfig_def (D : Digraph V)
    (hfin : ∀ v : V, (D.outNeighborSet v).Finite) (c : V → ℕ) :
    D.IsStableUnlabeledConfig hfin c = (∀ v : V, ¬ D.CanUnlabeledFire hfin c v) := by
  rfl

@[simp, grind =]
theorem isStableUnlabeledConfig_iff (D : Digraph V)
    (hfin : ∀ v : V, (D.outNeighborSet v).Finite) (c : V → ℕ) :
    D.IsStableUnlabeledConfig hfin c ↔ ∀ v : V, ¬ D.CanUnlabeledFire hfin c v := by
  rfl

section Confluence

private noncomputable def incomingChips (D : Digraph V) (L : List V) (w : V) : ℕ := by
  classical
  exact (L.map fun v ↦ if D.Adj v w then 1 else 0).sum

private lemma incomingChips_nil (D : Digraph V) (w : V) :
    incomingChips D [] w = 0 := by
  classical simp [incomingChips]

private lemma incomingChips_cons (D : Digraph V) (v : V) (L : List V) (w : V) :
    incomingChips D (v :: L) w =
      (by classical exact if D.Adj v w then 1 else 0) + incomingChips D L w := by
  classical simp [incomingChips]

private lemma incomingChips_perm (D : Digraph V) {L₁ L₂ : List V} (hp : L₁.Perm L₂) (w : V) :
    incomingChips D L₁ w = incomingChips D L₂ w := by
  classical
  exact (hp.map _).sum_eq

/-- Per-vertex conservation along any legal unlabeled firing sequence:
final chips plus out-fired chips equals initial chips plus received chips. -/
theorem IsLegalUnlabeledFiringSeq.unlabeledFireSeq_add_count_mul [BEq V] [LawfulBEq V]
    {D : Digraph V} {hfin : ∀ v : V, (D.outNeighborSet v).Finite}
    {c : V → ℕ} {L : List V} (hL : D.IsLegalUnlabeledFiringSeq hfin c L) (w : V) :
    D.unlabeledFireSeq hfin c L w + L.count w * (D.outNeighborSet w).ncard =
      c w + (L.map fun v ↦ by classical exact if D.Adj v w then 1 else 0).sum := by
  classical
  change D.unlabeledFireSeq hfin c L w + L.count w * (D.outNeighborSet w).ncard =
    c w + incomingChips D L w
  induction L generalizing c with
  | nil => simp [incomingChips_nil]
  | cons v L ih =>
    rcases (D.isLegalUnlabeledFiringSeq_cons hfin c v L).mp hL with ⟨hv, hL'⟩
    have hstep := ih hL'
    rw [unlabeledFireSeq_cons, incomingChips_cons]
    by_cases hw : w = v
    · subst hw
      have hcount : (w :: L).count w = L.count w + 1 := by simp
      rw [hcount, Nat.add_mul, Nat.one_mul]
      have hfire := D.unlabeledFire_apply_self hfin c w
      have hle : (D.outNeighborSet w).ncard ≤ c w :=
        ((D.canUnlabeledFire_iff hfin c w).mp hv).2
      rw [hfire] at hstep
      omega
    · have hcount : (v :: L).count w = L.count w := by
        simp [Ne.symm hw]
      rw [hcount]
      have hfire := D.unlabeledFire_apply_ne hfin c hw
      rw [hfire] at hstep
      omega

/-- Two legal unlabeled firing sequences from `c` that are permutations of each other
(i.e. fire every vertex the same number of times) reach the exact same configuration. -/
theorem IsLegalUnlabeledFiringSeq.unlabeledFireSeq_eq_of_perm
    {D : Digraph V} {hfin : ∀ v : V, (D.outNeighborSet v).Finite}
    {c : V → ℕ} {L₁ L₂ : List V}
    (hL₁ : D.IsLegalUnlabeledFiringSeq hfin c L₁)
    (hL₂ : D.IsLegalUnlabeledFiringSeq hfin c L₂)
    (hp : L₁.Perm L₂) :
    D.unlabeledFireSeq hfin c L₁ = D.unlabeledFireSeq hfin c L₂ := by
  classical
  funext w
  have h1 := hL₁.unlabeledFireSeq_add_count_mul w
  have h2 := hL₂.unlabeledFireSeq_add_count_mul w
  have hc : L₁.count w = L₂.count w := hp.count_eq w
  have hin : (L₁.map fun v ↦ if D.Adj v w then 1 else 0).sum =
      (L₂.map fun v ↦ if D.Adj v w then 1 else 0).sum := incomingChips_perm D hp w
  rw [hc, hin] at h1
  omega

private lemma le_of_notMem_legal {D : Digraph V} {hfin : ∀ v : V, (D.outNeighborSet v).Finite}
    {c : V → ℕ} {A : List V} {u : V}
    (hA : D.IsLegalUnlabeledFiringSeq hfin c A) (hu : u ∉ A) :
    c u ≤ D.unlabeledFireSeq hfin c A u := by
  classical
  have hbal := hA.unlabeledFireSeq_add_count_mul u
  have h0 : A.count u = 0 := List.count_eq_zero.mpr hu
  rw [h0, Nat.zero_mul, Nat.add_zero] at hbal
  omega

private lemma legal_of_unlabeledFire_of_notMem {D : Digraph V}
    {hfin : ∀ v : V, (D.outNeighborSet v).Finite}
    {c : V → ℕ} {A : List V} {u : V}
    (hA : D.IsLegalUnlabeledFiringSeq hfin c A) (hu : u ∉ A) :
    D.IsLegalUnlabeledFiringSeq hfin (D.unlabeledFire hfin c u) A ∧
      ∀ w : V, w ≠ u →
        D.unlabeledFireSeq hfin c A w ≤
          D.unlabeledFireSeq hfin (D.unlabeledFire hfin c u) A w := by
  have hmon : ∀ {c₁ c₂ : V → ℕ} {L : List V},
      (∀ w : V, w ≠ u → c₁ w ≤ c₂ w) → u ∉ L →
      D.IsLegalUnlabeledFiringSeq hfin c₁ L →
      D.IsLegalUnlabeledFiringSeq hfin c₂ L ∧
        ∀ w : V, w ≠ u →
          D.unlabeledFireSeq hfin c₁ L w ≤ D.unlabeledFireSeq hfin c₂ L w := by
    intro c₁ c₂ L
    induction L generalizing c₁ c₂ with
    | nil => exact fun hc _ _ ↦ ⟨by simp, hc⟩
    | cons b L' ihL =>
      intro hc hb hL'
      simp only [List.mem_cons, not_or] at hb
      rcases (D.isLegalUnlabeledFiringSeq_cons hfin c₁ b L').mp hL' with ⟨hb1, hL''⟩
      have hbu : b ≠ u := Ne.symm hb.1
      have hb1' := (D.canUnlabeledFire_iff hfin c₁ b).mp hb1
      have hb2 : D.CanUnlabeledFire hfin c₂ b :=
        (D.canUnlabeledFire_iff hfin c₂ b).mpr ⟨hb1'.1, hb1'.2.trans (hc b hbu)⟩
      have hstep12 : ∀ w : V, w ≠ u →
          D.unlabeledFire hfin c₁ b w ≤ D.unlabeledFire hfin c₂ b w := by
        classical
        intro w hwu
        by_cases hwb : w = b
        · subst hwb; simp only [D.unlabeledFire_apply_self]; have := hc w hbu; omega
        · simp only [D.unlabeledFire_apply_ne hfin _ hwb]; have := hc w hwu; omega
      have hrec := ihL hstep12 hb.2 hL''
      exact ⟨(D.isLegalUnlabeledFiringSeq_cons hfin c₂ b L').mpr ⟨hb2, hrec.1⟩, hrec.2⟩
  exact hmon (fun w hw ↦ D.le_unlabeledFire_of_ne hfin c hw) hu hA

/-- If `u` can fire in `c` and `A` is legal from `c` with `u ∉ A`, then `A` is legal from
`D.unlabeledFire hfin c u` and commutes with firing `u`. -/
theorem IsLegalUnlabeledFiringSeq.comm_head_of_notMem
    {D : Digraph V} {hfin : ∀ v : V, (D.outNeighborSet v).Finite}
    {c : V → ℕ} {A : List V} {u : V}
    (hA : D.IsLegalUnlabeledFiringSeq hfin c A)
    (hu_fire : D.CanUnlabeledFire hfin c u) (hu_mem : u ∉ A) :
    D.IsLegalUnlabeledFiringSeq hfin (D.unlabeledFire hfin c u) A ∧
      D.unlabeledFireSeq hfin (D.unlabeledFire hfin c u) A =
        D.unlabeledFire hfin (D.unlabeledFireSeq hfin c A) u := by
  have h1 := (legal_of_unlabeledFire_of_notMem hA hu_mem).1
  have hu_fire' := (D.canUnlabeledFire_iff hfin c u).mp hu_fire
  have huA : D.CanUnlabeledFire hfin (D.unlabeledFireSeq hfin c A) u :=
    (D.canUnlabeledFire_iff hfin _ u).mpr
      ⟨hu_fire'.1, hu_fire'.2.trans (le_of_notMem_legal hA hu_mem)⟩
  have hAu : D.IsLegalUnlabeledFiringSeq hfin c (A ++ [u]) :=
    (D.isLegalUnlabeledFiringSeq_append hfin c A [u]).mpr
      ⟨hA, (D.isLegalUnlabeledFiringSeq_cons hfin _ u []).mpr ⟨huA, by simp⟩⟩
  have huA_seq : D.IsLegalUnlabeledFiringSeq hfin c (u :: A) :=
    (D.isLegalUnlabeledFiringSeq_cons hfin c u A).mpr ⟨hu_fire, h1⟩
  have hperm : (u :: A).Perm (A ++ [u]) := (List.perm_append_singleton u A).symm
  have heq := huA_seq.unlabeledFireSeq_eq_of_perm hAu hperm
  simp only [unlabeledFireSeq_cons, unlabeledFireSeq_append, unlabeledFireSeq_nil] at heq
  exact ⟨h1, heq⟩

private lemma exists_split_first {u : V} {L : List V} (hu : u ∈ L) :
    ∃ A B : List V, L = A ++ u :: B ∧ u ∉ A := by
  classical
  induction L with
  | nil => simp at hu
  | cons a L ih =>
    by_cases ha : a = u
    · subst ha; exact ⟨[], L, rfl, List.not_mem_nil⟩
    · have huL : u ∈ L := (List.mem_cons.mp hu).resolve_left (Ne.symm ha)
      obtain ⟨A, B, hAB, huA⟩ := ih huL
      exact ⟨a :: A, B, by simp [hAB], by simp [Ne.symm ha, huA]⟩

/-- **Global confluence bound (Björner–Lovász 1992, Theorem 1.1)**: if `L₁` reaches a stable
configuration from `c`, then in every legal firing sequence `L₂` from `c`, each vertex fires at
most as many times as in `L₁`. -/
theorem IsLegalUnlabeledFiringSeq.count_le_of_isStable [BEq V] [LawfulBEq V]
    {D : Digraph V} {hfin : ∀ v : V, (D.outNeighborSet v).Finite}
    {c : V → ℕ} {L₁ L₂ : List V}
    (hL₁ : D.IsLegalUnlabeledFiringSeq hfin c L₁)
    (hstab : D.IsStableUnlabeledConfig hfin (D.unlabeledFireSeq hfin c L₁))
    (hL₂ : D.IsLegalUnlabeledFiringSeq hfin c L₂) (v : V) :
    L₂.count v ≤ L₁.count v := by
  classical
  induction L₂ generalizing c L₁ with
  | nil => simp
  | cons u L₂' ih =>
    rcases (D.isLegalUnlabeledFiringSeq_cons hfin c u L₂').mp hL₂ with ⟨hu_fire, hL₂'⟩
    have hu_mem : u ∈ L₁ := by
      by_contra hnot
      have hu_fire' := (D.canUnlabeledFire_iff hfin c u).mp hu_fire
      have hu_end : D.CanUnlabeledFire hfin (D.unlabeledFireSeq hfin c L₁) u :=
        (D.canUnlabeledFire_iff hfin _ u).mpr
          ⟨hu_fire'.1, hu_fire'.2.trans (le_of_notMem_legal hL₁ hnot)⟩
      exact (D.isStableUnlabeledConfig_iff hfin _).mp hstab u hu_end
    obtain ⟨A, B, rfl, huA⟩ := exists_split_first hu_mem
    have hsplit := (D.isLegalUnlabeledFiringSeq_append hfin c A (u :: B)).mp hL₁
    have hA : D.IsLegalUnlabeledFiringSeq hfin c A := hsplit.1
    have hB : D.IsLegalUnlabeledFiringSeq hfin
        (D.unlabeledFire hfin (D.unlabeledFireSeq hfin c A) u) B :=
      ((D.isLegalUnlabeledFiringSeq_cons hfin _ u B).mp hsplit.2).2
    obtain ⟨hA', hcomm⟩ := hA.comm_head_of_notMem hu_fire huA
    have hAB_legal : D.IsLegalUnlabeledFiringSeq hfin (D.unlabeledFire hfin c u) (A ++ B) := by
      rw [D.isLegalUnlabeledFiringSeq_append, hcomm]
      exact ⟨hA', hB⟩
    have hAB_stab : D.IsStableUnlabeledConfig hfin
        (D.unlabeledFireSeq hfin (D.unlabeledFire hfin c u) (A ++ B)) := by
      rw [D.unlabeledFireSeq_append, hcomm]
      simpa [D.unlabeledFireSeq_append] using hstab
    have ih_v := ih hAB_legal hAB_stab hL₂'
    by_cases hvu : v = u
    · subst hvu
      have hc1 : (A ++ v :: B).count v = (A ++ B).count v + 1 := by
        simp [List.count_append]; omega
      have hc2 : (v :: L₂').count v = L₂'.count v + 1 := by simp
      rw [hc1, hc2]; omega
    · have hc1 : (A ++ u :: B).count v = (A ++ B).count v := by
        simp [List.count_append, Ne.symm hvu]
      have hc2 : (u :: L₂').count v = L₂'.count v := by
        simp [Ne.symm hvu]
      rw [hc1, hc2]; exact ih_v

/-- **Termination bound (Björner–Lovász 1992, Theorem 1.1)**: if a legal firing sequence `L₁`
from `c` stabilizes, then every legal firing sequence `L₂` from `c` has length at most `L₁.length`,
so no infinite firing sequence can exist. -/
theorem IsLegalUnlabeledFiringSeq.length_le_of_isStable
    {D : Digraph V} {hfin : ∀ v : V, (D.outNeighborSet v).Finite}
    {c : V → ℕ} {L₁ L₂ : List V}
    (hL₁ : D.IsLegalUnlabeledFiringSeq hfin c L₁)
    (hstab : D.IsStableUnlabeledConfig hfin (D.unlabeledFireSeq hfin c L₁))
    (hL₂ : D.IsLegalUnlabeledFiringSeq hfin c L₂) :
    L₂.length ≤ L₁.length := by
  classical
  have h1 : L₂.length = ∑ v ∈ L₁.toFinset ∪ L₂.toFinset, L₂.count v := by
    have hsupp := List.sum_toFinset_count_eq_length L₂
    rw [← hsupp]
    refine Finset.sum_subset Finset.subset_union_right fun v _ hv ↦ ?_
    exact List.count_eq_zero.mpr (by simpa using hv)
  have h2 : L₁.length = ∑ v ∈ L₁.toFinset ∪ L₂.toFinset, L₁.count v := by
    have hsupp := List.sum_toFinset_count_eq_length L₁
    rw [← hsupp]
    refine Finset.sum_subset Finset.subset_union_left fun v _ hv ↦ ?_
    exact List.count_eq_zero.mpr (by simpa using hv)
  rw [h1, h2]
  exact Finset.sum_le_sum fun v _ ↦ hL₁.count_le_of_isStable hstab hL₂ v

/-- **Vertex firing-count invariance (Björner–Lovász 1992, Theorem 1.1)**: every terminating legal
firing sequence from `c` fires each vertex the exact same number of times. -/
theorem IsLegalUnlabeledFiringSeq.count_eq_of_isStable [BEq V] [LawfulBEq V]
    {D : Digraph V} {hfin : ∀ v : V, (D.outNeighborSet v).Finite}
    {c : V → ℕ} {L₁ L₂ : List V}
    (hL₁ : D.IsLegalUnlabeledFiringSeq hfin c L₁)
    (hstab₁ : D.IsStableUnlabeledConfig hfin (D.unlabeledFireSeq hfin c L₁))
    (hL₂ : D.IsLegalUnlabeledFiringSeq hfin c L₂)
    (hstab₂ : D.IsStableUnlabeledConfig hfin (D.unlabeledFireSeq hfin c L₂))
    (v : V) :
    L₁.count v = L₂.count v :=
  le_antisymm (hL₂.count_le_of_isStable hstab₂ hL₁ v)
    (hL₁.count_le_of_isStable hstab₁ hL₂ v)

/-- **Move-count invariance (Björner–Lovász 1992, Theorem 1.1)**: all terminating legal firing
sequences from `c` have the same total number of moves. -/
theorem IsLegalUnlabeledFiringSeq.length_eq_of_isStable
    {D : Digraph V} {hfin : ∀ v : V, (D.outNeighborSet v).Finite}
    {c : V → ℕ} {L₁ L₂ : List V}
    (hL₁ : D.IsLegalUnlabeledFiringSeq hfin c L₁)
    (hstab₁ : D.IsStableUnlabeledConfig hfin (D.unlabeledFireSeq hfin c L₁))
    (hL₂ : D.IsLegalUnlabeledFiringSeq hfin c L₂)
    (hstab₂ : D.IsStableUnlabeledConfig hfin (D.unlabeledFireSeq hfin c L₂)) :
    L₁.length = L₂.length :=
  le_antisymm (hL₂.length_le_of_isStable hstab₂ hL₁)
    (hL₁.length_le_of_isStable hstab₁ hL₂)

/-- **Global confluence of stable configurations (Björner–Lovász 1992, Theorem 1.1)**: all
terminating legal firing sequences from `c` reach the same stable configuration. -/
theorem IsLegalUnlabeledFiringSeq.unlabeledFireSeq_eq_of_isStable
    {D : Digraph V} {hfin : ∀ v : V, (D.outNeighborSet v).Finite}
    {c : V → ℕ} {L₁ L₂ : List V}
    (hL₁ : D.IsLegalUnlabeledFiringSeq hfin c L₁)
    (hstab₁ : D.IsStableUnlabeledConfig hfin (D.unlabeledFireSeq hfin c L₁))
    (hL₂ : D.IsLegalUnlabeledFiringSeq hfin c L₂)
    (hstab₂ : D.IsStableUnlabeledConfig hfin (D.unlabeledFireSeq hfin c L₂)) :
    D.unlabeledFireSeq hfin c L₁ = D.unlabeledFireSeq hfin c L₂ := by
  classical
  exact hL₁.unlabeledFireSeq_eq_of_perm hL₂
    (List.perm_iff_count.mpr (hL₁.count_eq_of_isStable hstab₁ hL₂ hstab₂))

end Confluence

section Witnesses

private def outTreeFinThree : Digraph (Fin 3) where
  Adj u v := u = 0 ∧ (v = 1 ∨ v = 2)

private lemma outTreeFinThree_finite (v : Fin 3) : (outTreeFinThree.outNeighborSet v).Finite :=
  Set.toFinite _

private lemma outTreeFinThree_ncard (v : Fin 3) :
    (outTreeFinThree.outNeighborSet v).ncard = if v = 0 then 2 else 0 := by
  fin_cases v
  · have h : outTreeFinThree.outNeighborSet 0 = ({1, 2} : Finset (Fin 3)) := by
      ext x; simp [outTreeFinThree]
    dsimp; rw [h, Set.ncard_coe_finset]; decide
  · have h : outTreeFinThree.outNeighborSet 1 = ∅ := by
      ext x; simp [outTreeFinThree]
    dsimp; simp [h]
  · have h : outTreeFinThree.outNeighborSet 2 = ∅ := by
      ext x; simp [outTreeFinThree]
    dsimp; simp [h]

/-- Non-vacuity witness: on a 3-vertex out-tree with `3` chips at the root `0`, firing `[0]`
reaches the unique stable configuration `(1, 1, 1)`, and every other legal firing sequence has
length at most `1`. -/
theorem exists_unique_stable_outTreeFinThree :
    ∃ (D : Digraph (Fin 3)) (hfin : ∀ v, (D.outNeighborSet v).Finite) (c : Fin 3 → ℕ),
      D.IsLegalUnlabeledFiringSeq hfin c [0] ∧
      D.IsStableUnlabeledConfig hfin (D.unlabeledFireSeq hfin c [0]) ∧
      D.unlabeledFireSeq hfin c [0] = (fun _ ↦ 1) ∧
      ∀ L, D.IsLegalUnlabeledFiringSeq hfin c L → L.length ≤ 1 := by
  let c : Fin 3 → ℕ := fun v ↦ if v = 0 then 3 else 0
  have hfire0 : outTreeFinThree.CanUnlabeledFire outTreeFinThree_finite c 0 := by
    simp [canUnlabeledFire_iff, outTreeFinThree_ncard, c]
  have hleg : outTreeFinThree.IsLegalUnlabeledFiringSeq outTreeFinThree_finite c [0] :=
    (outTreeFinThree.isLegalUnlabeledFiringSeq_cons outTreeFinThree_finite c 0 []).mpr
      ⟨hfire0, by simp⟩
  have hval : outTreeFinThree.unlabeledFireSeq outTreeFinThree_finite c [0] = fun _ ↦ 1 := by
    ext v
    fin_cases v
    · dsimp; simp only [unlabeledFireSeq_cons, unlabeledFireSeq_nil, unlabeledFire]
      rw [outTreeFinThree_ncard]; simp [outTreeFinThree, c]
    · dsimp; simp only [unlabeledFireSeq_cons, unlabeledFireSeq_nil, unlabeledFire]
      simp [outTreeFinThree, c]
    · dsimp; simp only [unlabeledFireSeq_cons, unlabeledFireSeq_nil, unlabeledFire]
      simp [outTreeFinThree, c]
  have hstab : outTreeFinThree.IsStableUnlabeledConfig outTreeFinThree_finite
      (outTreeFinThree.unlabeledFireSeq outTreeFinThree_finite c [0]) := by
    rw [isStableUnlabeledConfig_iff, hval]
    intro v hv
    rw [canUnlabeledFire_iff, outTreeFinThree_ncard] at hv
    fin_cases v <;> simp at hv
  exact ⟨outTreeFinThree, outTreeFinThree_finite, c, hleg, hstab, hval,
    fun L hL ↦ hleg.length_le_of_isStable hstab hL⟩

private def cycleFinTwo : Digraph (Fin 2) where
  Adj u v := u ≠ v

private lemma cycleFinTwo_finite (v : Fin 2) : (cycleFinTwo.outNeighborSet v).Finite :=
  Set.toFinite _

private lemma cycleFinTwo_ncard (v : Fin 2) : (cycleFinTwo.outNeighborSet v).ncard = 1 := by
  fin_cases v
  · have h : cycleFinTwo.outNeighborSet 0 = ({1} : Finset (Fin 2)) := by
      ext x; fin_cases x <;> simp [cycleFinTwo]
    dsimp; rw [h, Set.ncard_coe_finset]; simp
  · have h : cycleFinTwo.outNeighborSet 1 = ({0} : Finset (Fin 2)) := by
      ext x; fin_cases x <;> simp [cycleFinTwo]
    dsimp; rw [h, Set.ncard_coe_finset]; simp

/-- Sharpness witness: on the directed 2-cycle on `Fin 2` starting with `1` chip at `0`,
arbitrarily long alternating legal firing sequences exist and no legal firing sequence ever reaches
a stable configuration. -/
theorem exists_unbounded_cycleFinTwo :
    ∃ (D : Digraph (Fin 2)) (hfin : ∀ v, (D.outNeighborSet v).Finite) (c : Fin 2 → ℕ),
      (∀ n : ℕ, ∃ L : List (Fin 2), L.length = n ∧
        D.IsLegalUnlabeledFiringSeq hfin c L) ∧
      (∀ L : List (Fin 2), D.IsLegalUnlabeledFiringSeq hfin c L →
        ¬ D.IsStableUnlabeledConfig hfin (D.unlabeledFireSeq hfin c L)) := by
  let c : Fin 2 → ℕ := fun v ↦ if v = 0 then 1 else 0
  have hstep : ∀ (a : Fin 2) (n : ℕ), ∃ L : List (Fin 2), L.length = n ∧
      cycleFinTwo.IsLegalUnlabeledFiringSeq cycleFinTwo_finite
        (fun v ↦ if v = a then 1 else 0) L := by
    intro a n
    induction n generalizing a with
    | zero => exact ⟨[], rfl, by simp⟩
    | succ n ih =>
      have hfire : cycleFinTwo.CanUnlabeledFire cycleFinTwo_finite
          (fun v ↦ if v = a then 1 else 0) a := by
        simp [canUnlabeledFire_iff, cycleFinTwo_ncard]
      have ha_fire : cycleFinTwo.unlabeledFire cycleFinTwo_finite
          (fun v ↦ if v = a then 1 else 0) a = fun v ↦ if v = (1 - a) then 1 else 0 := by
        ext v
        fin_cases a <;> fin_cases v <;>
          · dsimp; simp only [unlabeledFire]; rw [cycleFinTwo_ncard]; simp [cycleFinTwo]
      obtain ⟨L', hlen', hleg'⟩ := ih (1 - a)
      refine ⟨a :: L', by simp [hlen'],
        (cycleFinTwo.isLegalUnlabeledFiringSeq_cons cycleFinTwo_finite _ a L').mpr
          ⟨hfire, by simpa [ha_fire] using hleg'⟩⟩
  refine ⟨cycleFinTwo, cycleFinTwo_finite, c, fun n ↦ hstep 0 n, fun L hL hstab ↦ ?_⟩
  obtain ⟨L', hlen', hleg'⟩ := hstep 0 (L.length + 1)
  have := hL.length_le_of_isStable hstab hleg'
  omega

end Witnesses

end UnlabeledChipFiring

end Digraph
