/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.TuttePathDef

import PaperLib.Combinatorics.SimpleGraph.CycleBlockSplit

/-!
# Outer-Arc Subchain Splitting and Maximal-Span Clusters

This module establishes the outer-cycle subchain splitting lemma and the structural API for
maximal-span outer clusters along the deleted outer arc `L₁` of a circuit graph:

* `IsSimpleCycle.subset_isBlock_of_mem_edge`: any simple cycle containing an edge of a block `B`
  lies entirely in `B`.
* `IsSimpleCycle.eq_next_or_prev_of_mem_cycleEdgeSet`: cycle-edge neighbors of `C[i]` are the
  cyclic successor and predecessor of `C[i]`.
* `IsCircuitGraph.split_along_subchain`: splits a circuit graph's outer cycle along a `Nodup`
  subchain `A` into `pTop` (`support = A`) and `pBot`, together with an oriented outer cycle
  `C_bot` whose prefix matches `pBot.support`.
* `intervalSet`, `intervalIntSet`, `InCluster`, and `IsMaxSpan`: vertex intervals along `L₁`,
  maximal-span outer clusters, and their characteristic membership lemmas.
* `exists_path_through_comp`, `attach_outerArc_subset_interval_of_inCluster`,
  `adj_compl_cluster_mem_path`, and `reach_compl_cluster`: structural separation and reachability
  properties of maximal-span clusters.

## References

* W. T. Tutte, *A theorem on planar graphs*, Trans. Amer. Math. Soc. 82 (1956), 99--116.
* C. Thomassen, *A theorem on paths in planar graphs*, J. Graph Theory 7 (1983), 169--176.
* R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics 173, Springer, 2017.
* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics 244, Springer,
  2007.
-/

public section

open ChenYuPlanar Complex Function Set _root_.SimpleGraph TauCeti

namespace PaperLib.PlanarHamiltonian

/-! ### 1. Simple Cycles in Blocks and Splitting Along a Subchain -/

section CycleBlockAndSplit

variable {V : Type*}

/-- Any simple cycle containing an edge of a block `B` lies entirely in `B`. -/
theorem IsSimpleCycle.subset_isBlock_of_mem_edge {H : SimpleGraph V} {B : Set V} (hB : H.IsBlock B)
    {C : List V} (hC : IsSimpleCycle H C) {a b : V} (haB : a ∈ B) (hbB : b ∈ B)
    (he : s(a, b) ∈ cycleEdgeSet C) : ∀ z ∈ C, z ∈ B := by
  classical
  have ⟨_, hlen3, _⟩ := hC
  obtain ⟨k, hk, hek⟩ := he
  let C0 : List V := C.rotate k
  have hC0 : IsSimpleCycle H C0 := hC.rotate k
  have ⟨hC0_nd, _, hC0_adj⟩ := hC0
  have hC0_len : C0.length = C.length := List.length_rotate C k
  have hC0_01 : s(C0[0]'(by omega), C0[1]'(by omega)) = s(a, b) := by
    simp only [C0, List.getElem_rotate, zero_add, Nat.mod_eq_of_lt hk]
    have h1 : (1 + k) % C.length = (k + 1) % C.length := by rw [add_comm]
    simp only [h1]; exact hek.symm
  have h0B : C0[0]'(by omega) ∈ B := by
    rcases Sym2.eq_iff.mp hC0_01 with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1 ▸ haB
    · exact h1 ▸ hbB
  have h1B : C0[1]'(by omega) ∈ B := by
    rcases Sym2.eq_iff.mp hC0_01 with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact h2 ▸ hbB
    · exact h2 ▸ haB
  have hall : ∀ (t : ℕ) (ht : t < C0.length), C0[t]'ht ∈ B := by
    intro t ht
    induction t with
    | zero => exact h0B
    | succ s ihs =>
      by_cases hs0 : s = 0
      · subst hs0; exact h1B
      · have hsB := ihs (by omega)
        have hstep : H.Adj (C0[s]'(by omega)) (C0[s + 1]'ht) := by
          simpa only [Nat.mod_eq_of_lt ht] using hC0_adj s (by omega)
        obtain ⟨B', ⟨hB', hstepB'⟩, -⟩ := hstep.existsUnique_isBlock_superset_pair
        by_cases hBB' : B = B'
        · exact hBB' ▸ hstepB' (Or.inr rfl)
        · exfalso
          obtain ⟨-, pR, -, -, -, hpR_supp, -, -, -, -⟩ :=
            hC0.split_at_zero_k (k := s + 1) (by omega) ht
          have hmem : C0[s]'(by omega) ∈ pR.support :=
            hB.mem_support_of_ne hB' hBB' hsB (hstepB' (Or.inl rfl))
              h0B (hstepB' (Or.inr rfl)) pR
          rw [hpR_supp, List.mem_cons, List.mem_reverse, List.mem_iff_getElem] at hmem
          rcases hmem with hEq | ⟨j, hj, hEq⟩
          · have hidx := (List.Nodup.getElem_inj_iff hC0_nd).mp hEq; omega
          · rw [List.length_drop] at hj; rw [List.getElem_drop] at hEq
            have hidx := (List.Nodup.getElem_inj_iff hC0_nd).mp hEq; omega
  intro z hz
  obtain ⟨t, ht, htz⟩ := List.mem_iff_getElem.mp (List.mem_rotate.mpr hz)
  exact htz ▸ hall t ht

/-- In a simple cycle `C`, any neighbor of `C[i]` along `cycleEdgeSet C` is either `C[(i+1)%n]`
or `C[(i+n-1)%n]`. -/
lemma IsSimpleCycle.eq_next_or_prev_of_mem_cycleEdgeSet {G : SimpleGraph V} {C : List V}
    (hC : IsSimpleCycle G C) {i : ℕ} (hi : i < C.length) {w : V}
    (he : s(C[i]'hi, w) ∈ cycleEdgeSet C) :
    w = C[(i + 1) % C.length]'(Nat.mod_lt _ (by obtain ⟨-, hlen3, -⟩ := hC; omega)) ∨
    w = C[(i + C.length - 1) % C.length]'(Nat.mod_lt _ (by obtain ⟨-, hlen3, -⟩ := hC; omega)) := by
  obtain ⟨hnd, hlen3, -⟩ := hC
  obtain ⟨r, hr, hr_eq⟩ := he
  rcases Sym2.eq_iff.mp hr_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hri : r = i := (List.Nodup.getElem_inj_iff hnd).mp h1.symm
    left; rw [h2]; congr 1; rw [hri]
  · have hri : (r + 1) % C.length = i := (List.Nodup.getElem_inj_iff hnd).mp h1.symm
    right; rw [h2]; congr 1
    by_cases hr1 : r + 1 < C.length
    · rw [Nat.mod_eq_of_lt hr1] at hri
      have hidx : i + C.length - 1 = C.length + r := by omega
      rw [hidx, Nat.add_mod_left, Nat.mod_eq_of_lt hr]
    · have hrl : r = C.length - 1 := by omega
      have hmod0 : (r + 1) % C.length = 0 := by
        rw [hrl, Nat.sub_add_cancel (by omega), Nat.mod_self]
      rw [hmod0] at hri; subst hri
      rw [zero_add, Nat.mod_eq_of_lt (by omega), hrl]

private lemma orient_cycle_for_subchain {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C A : List V}
    (hCG : IsCircuitGraph G ν γ C) (hA_len : 2 ≤ A.length) (hA_sub : ∀ x ∈ A, x ∈ C)
    (hA_edges : ∀ (i : ℕ) (hi : i + 1 < A.length),
      s(A[i]'(by omega), A[i + 1]'hi) ∈ cycleEdgeSet C) :
    ∃ (C1 : List V) (hC1_len : C1.length = C.length), IsCircuitGraph G ν γ C1 ∧
      (∀ x, x ∈ C1 ↔ x ∈ C) ∧ cycleEdgeSet C1 = cycleEdgeSet C ∧
      C1[0]'(by obtain ⟨-, h3, -⟩ := hCG.outer.cycle; omega) = A[0]'(by omega) ∧
      C1[1]'(by obtain ⟨-, h3, -⟩ := hCG.outer.cycle; omega) = A[1]'(by omega) := by
  have ⟨_, hlen3, _⟩ := hCG.outer.cycle
  obtain ⟨_, k0, hrot0, -⟩ :=
    exists_rotate_head hCG.outer.cycle (hA_sub (A[0]'(by omega)) (List.getElem_mem _))
  let C0 : List V := C.rotate k0
  have hCG0 : IsCircuitGraph G ν γ C0 := hCG.rotate k0
  have hC0_len : C0.length = C.length := List.length_rotate C k0
  have hC0_0 : C0[0]'(by omega) = A[0]'(by omega) := by
    simp only [C0, hrot0, List.getElem_cons_zero]
  have hC0_edges : cycleEdgeSet C0 = cycleEdgeSet C := cycleEdgeSet_rotate C k0
  have hC0_mem : ∀ x, x ∈ C0 ↔ x ∈ C := fun _ ↦ List.mem_rotate
  have he01 : s(C0[0]'(by omega), A[1]'(by omega)) ∈ cycleEdgeSet C0 := by
    rw [hC0_0, hC0_edges]; exact hA_edges 0 (by omega)
  rcases IsSimpleCycle.eq_next_or_prev_of_mem_cycleEdgeSet hCG0.outer.cycle (i := 0) (by omega)
      he01 with hnext | hprev
  · have hmod1 : (0 + 1) % C0.length = 1 := Nat.mod_eq_of_lt (by omega)
    simp only [hmod1] at hnext
    exact ⟨C0, hC0_len, hCG0, hC0_mem, hC0_edges, hC0_0, hnext.symm⟩
  · have hmodp : (0 + C0.length - 1) % C0.length = C0.length - 1 := by
      rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
    simp only [hmodp] at hprev
    let C1 : List V := C0.reverse.rotate (C0.length - 1)
    have hC1_len : C1.length = C.length := by
      simp only [C1, List.length_rotate, List.length_reverse, hC0_len]
    have hC1_0 : C1[0]'(by omega) = A[0]'(by omega) := by
      simp only [C1, List.getElem_rotate, List.length_reverse, List.getElem_reverse]
      have hm : (0 + (C0.length - 1)) % C0.length = C0.length - 1 := by
        rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
      simp only [hm]
      have hidx : C0.length - 1 - (C0.length - 1) = 0 := by omega
      simpa only [hidx] using hC0_0
    have hC1_1 : C1[1]'(by omega) = A[1]'(by omega) := by
      simp only [C1, List.getElem_rotate, List.length_reverse, List.getElem_reverse]
      have hm : (1 + (C0.length - 1)) % C0.length = 0 := by
        rw [add_comm, Nat.sub_add_cancel (by omega), Nat.mod_self]
      simp only [hm, Nat.sub_zero]; exact hprev.symm
    exact ⟨C1, hC1_len, hCG0.reverse.rotate (C0.length - 1),
      fun x ↦ by simp only [C1, List.mem_rotate, List.mem_reverse, hC0_mem],
      by simp only [C1, cycleEdgeSet_rotate, cycleEdgeSet_reverse, hC0_edges], hC1_0, hC1_1⟩

private lemma cycle_prefix_eq_subchain {G : SimpleGraph V} {C1 A : List V}
    (hC1 : IsSimpleCycle G C1) (hA_len : 2 ≤ A.length) (hA_nd : A.Nodup)
    (hA_le : A.length ≤ C1.length)
    (hA_edges : ∀ (i : ℕ) (hi : i + 1 < A.length),
      s(A[i]'(by omega), A[i + 1]'hi) ∈ cycleEdgeSet C1)
    (hC1_0 : C1[0]'(by omega) = A[0]'(by omega)) (hC1_1 : C1[1]'(by omega) = A[1]'(by omega))
    {j : ℕ} (hj : j < A.length) : C1[j]'(by omega) = A[j]'hj := by
  induction j using Nat.strongRecOn with
  | ind k ihk =>
    match k with
    | 0 => exact hC1_0
    | 1 => exact hC1_1
    | r + 2 =>
      have hr1 := ihk (r + 1) (by omega) (by omega)
      have hr0 := ihk r (by omega) (by omega)
      have he' : s(C1[r + 1]'(by omega), A[r + 2]'hj) ∈ cycleEdgeSet C1 := by
        rw [hr1]; exact hA_edges (r + 1) hj
      rcases IsSimpleCycle.eq_next_or_prev_of_mem_cycleEdgeSet hC1 (i := r + 1) (by omega) he' with
          hn | hp
      · have hm : (r + 1 + 1) % C1.length = r + 2 := Nat.mod_eq_of_lt (by omega)
        simp only [hm] at hn; exact hn.symm
      · exfalso
        have hm : (r + 1 + C1.length - 1) % C1.length = r := by
          have h1 : r + 1 + C1.length - 1 = C1.length + r := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        simp only [hm, hr0] at hp
        have hidx := (List.Nodup.getElem_inj_iff hA_nd).mp hp; omega

private lemma reverse_rotate_getElem_eq_pBot {C1 : List V} {k : ℕ} (hk0 : 0 < k)
    (hk : k < C1.length) {pBot_supp : List V}
    (hpBot_supp : pBot_supp = (C1[0]'(by omega)) :: (C1.drop k).reverse)
    (i : ℕ) (hi : i < pBot_supp.length) :
    have hle : pBot_supp.length ≤ (C1.reverse.rotate (C1.length - 1)).length := by
      simp only [hpBot_supp, List.length_cons, List.length_reverse, List.length_drop,
        List.length_rotate]; omega
    (C1.reverse.rotate (C1.length - 1))[i]'(lt_of_lt_of_le hi hle) = pBot_supp[i]'hi := by
  have hpBot_len : pBot_supp.length = C1.length - k + 1 := by
    rw [hpBot_supp, List.length_cons, List.length_reverse, List.length_drop]
  simp only [List.getElem_rotate, List.length_reverse, List.getElem_reverse]
  by_cases hi0 : i = 0
  · subst hi0
    have hm : (0 + (C1.length - 1)) % C1.length = C1.length - 1 := by
      rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
    simp only [hm, hpBot_supp, List.getElem_cons_zero]; congr 1; omega
  · obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    have hm : (i' + 1 + (C1.length - 1)) % C1.length = i' := by
      have h1 : i' + 1 + (C1.length - 1) = C1.length + i' := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    simp only [hm]
    have hidx : pBot_supp[i' + 1]'hi = ((C1.drop k).reverse)[i']'(by
        simp only [List.length_reverse, List.length_drop]; omega) := by
      have h1 : pBot_supp[i' + 1]'hi =
          ((C1[0]'(by omega)) :: (C1.drop k).reverse)[i' + 1]'(hpBot_supp ▸ hi) := by
        simp only [hpBot_supp]
      rw [h1, List.getElem_cons_succ]
    simp only [hidx, List.getElem_reverse, List.length_drop, List.getElem_drop]; congr 1; omega

/-- Split a circuit graph's outer cycle `C` along a `Nodup` subchain `A` (`2 ≤ A.length`) whose
edges belong to `cycleEdgeSet C`. Produces `pTop` (`support = A`), complementary arc `pBot`, and
an oriented circuit cycle `C_bot` whose prefix matches `pBot.support`. -/
theorem IsCircuitGraph.split_along_subchain {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C : List V}
    (hCG : IsCircuitGraph G ν γ C) {A : List V} (hA_ne : A ≠ []) (hA_len : 2 ≤ A.length)
    (hA_nd : A.Nodup) (hA_sub : ∀ x ∈ A, x ∈ C)
    (hA_edges : ∀ (i : ℕ) (hi : i + 1 < A.length),
      s(A[i]'(by omega), A[i + 1]'hi) ∈ cycleEdgeSet C) :
    ∃ (C_bot : List V) (pTop pBot : G.Walk (A.head hA_ne) (A.getLast hA_ne)),
      IsCircuitGraph G ν γ C_bot ∧
      (∀ x, x ∈ C_bot ↔ x ∈ C) ∧
      cycleEdgeSet C_bot = cycleEdgeSet C ∧
      pTop.IsPath ∧ pBot.IsPath ∧
      pTop.support = A ∧
      (∀ x, x ∈ pTop.support → x ∈ pBot.support → x = A.head hA_ne ∨ x = A.getLast hA_ne) ∧
      (∀ x, x ∈ C ↔ x ∈ pTop.support ∨ x ∈ pBot.support) ∧
      (∀ e, e ∈ cycleEdgeSet C ↔ e ∈ pTop.edges ∨ e ∈ pBot.edges) ∧
      (∀ e ∈ pTop.edges, e ∉ pBot.edges) ∧
      ∃ (hle : pBot.support.length ≤ C_bot.length),
        ∀ (i : ℕ) (hi : i < pBot.support.length),
          C_bot[i]'(lt_of_lt_of_le hi hle) = pBot.support[i]'hi := by
  classical
  obtain ⟨-, hlen3, -⟩ := hCG.outer.cycle
  obtain ⟨C1, hC1_len, hCG1, hC1_mem, hC1_edges, hC1_0, hC1_1⟩ :=
    orient_cycle_for_subchain hCG hA_len hA_sub hA_edges
  obtain ⟨hC1_nd, -, -⟩ := hCG1.outer.cycle
  have hA_le_C1 : A.length ≤ C1.length := by
    have hsub : A.toFinset ⊆ C1.toFinset := fun x hx ↦
      List.mem_toFinset.mpr ((hC1_mem x).mpr (hA_sub x (List.mem_toFinset.mp hx)))
    have hle := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hA_nd, List.toFinset_card_of_nodup hC1_nd] at hle
  have hprefix : ∀ (j : ℕ) (hj : j < A.length), C1[j]'(by omega) = A[j]'hj := fun j hj ↦
    cycle_prefix_eq_subchain hCG1.outer.cycle hA_len hA_nd hA_le_C1
      (fun i hi ↦ hC1_edges.symm ▸ hA_edges i hi) hC1_0 hC1_1 hj
  let k : ℕ := A.length - 1
  obtain ⟨pL0, pR0, hpL0, hpR0, hpL0_supp, hpR0_supp, hinter0, hcovV0, hcovE0, hdisjE0⟩ :=
    hCG1.outer.cycle.split_at_zero_k (k := k) (by omega) (by omega)
  have hhead_eq : C1[0]'(by omega) = A.head hA_ne := by rw [List.head_eq_getElem_zero, hC1_0]
  have hlast_eq : C1[k]'(by omega) = A.getLast hA_ne := by
    rw [List.getLast_eq_getElem, hprefix k (by omega)]
  let pTop : G.Walk (A.head hA_ne) (A.getLast hA_ne) := pL0.copy hhead_eq hlast_eq
  let pBot : G.Walk (A.head hA_ne) (A.getLast hA_ne) := pR0.copy hhead_eq hlast_eq
  have hpTop_supp : pTop.support = A := by
    rw [Walk.support_copy, hpL0_supp]
    refine List.ext_getElem (by simp only [List.length_take, k]; omega) fun i _ hi2 ↦ ?_
    simp only [List.getElem_take]; exact hprefix i hi2
  let C_bot : List V := C1.reverse.rotate (C1.length - 1)
  have hpBot_supp : pBot.support = (C1[0]'(by omega)) :: (C1.drop k).reverse := by
    rw [Walk.support_copy, hpR0_supp]
  have hpBot_le : pBot.support.length ≤ C_bot.length := by
    simp only [hpBot_supp, C_bot, List.length_cons, List.length_reverse, List.length_drop,
      List.length_rotate]; omega
  exact ⟨C_bot, pTop, pBot, hCG1.reverse.rotate (C1.length - 1),
    fun x ↦ by simp only [C_bot, List.mem_rotate, List.mem_reverse, hC1_mem],
    by simp only [C_bot, cycleEdgeSet_rotate, cycleEdgeSet_reverse, hC1_edges],
    by rw [Walk.isPath_def, Walk.support_copy]; exact hpL0.support_nodup,
    by rw [Walk.isPath_def, Walk.support_copy]; exact hpR0.support_nodup,
    hpTop_supp,
    fun x h1 h2 ↦ by
      rw [Walk.support_copy] at h1 h2; simpa only [hhead_eq, hlast_eq] using hinter0 x h1 h2,
    fun x ↦ by simp only [pTop, pBot, Walk.support_copy, ← hcovV0 x, hC1_mem],
    fun e ↦ by simp only [pTop, pBot, Walk.edges_copy, ← hcovE0 e, hC1_edges],
    fun e h1 h2 ↦ by rw [Walk.edges_copy] at h1 h2; exact hdisjE0 e h1 h2,
    hpBot_le, fun i hi ↦ reverse_rotate_getElem_eq_pBot (by omega) (by omega) hpBot_supp i hi⟩

end CycleBlockAndSplit

/-! ### 2. Maximal-Span Outer Clusters and Concrete Witnesses -/

section ClusterDefs

variable {V : Type*}

/-- Sublist `L₁[lo..hi]` viewed as a vertex set. -/
def intervalSet (L₁ : List V) (lo hi : ℕ) : Set V :=
  {t : V | ∃ j : ℕ, lo ≤ j ∧ j ≤ hi ∧ ∃ hj : j < L₁.length, L₁[j]'hj = t}

/-- Membership characterization for `intervalSet L₁ lo hi`. -/
@[simp, grind =]
lemma mem_intervalSet_iff {L₁ : List V} {lo hi : ℕ} {t : V} :
    t ∈ intervalSet L₁ lo hi ↔ ∃ j : ℕ, lo ≤ j ∧ j ≤ hi ∧ ∃ hj : j < L₁.length, L₁[j]'hj = t :=
  Iff.rfl

/-- Every indexed vertex `L₁[j]` with `lo ≤ j ≤ hi` belongs to `intervalSet L₁ lo hi`. -/
lemma getElem_mem_intervalSet {L₁ : List V} {lo hi j : ℕ} (hlo : lo ≤ j) (hhi : j ≤ hi)
    (hj : j < L₁.length) : L₁[j]'hj ∈ intervalSet L₁ lo hi :=
  ⟨j, hlo, hhi, hj, rfl⟩

/-- Open interior `L₁(lo..hi)` viewed as a vertex set. -/
def intervalIntSet (L₁ : List V) (lo hi : ℕ) : Set V :=
  {t : V | ∃ j : ℕ, lo < j ∧ j < hi ∧ ∃ hj : j < L₁.length, L₁[j]'hj = t}

/-- Membership characterization for `intervalIntSet L₁ lo hi`. -/
@[simp, grind =]
lemma mem_intervalIntSet_iff {L₁ : List V} {lo hi : ℕ} {t : V} :
    t ∈ intervalIntSet L₁ lo hi ↔
      ∃ j : ℕ, lo < j ∧ j < hi ∧ ∃ hj : j < L₁.length, L₁[j]'hj = t :=
  Iff.rfl

/-- The open interval `intervalIntSet L₁ lo hi` is contained in `intervalSet L₁ lo hi`. -/
lemma intervalIntSet_subset_intervalSet {L₁ : List V} {lo hi : ℕ} :
    intervalIntSet L₁ lo hi ⊆ intervalSet L₁ lo hi := fun _ ⟨j, h1, h2, hj, hEq⟩ ↦
  ⟨j, le_of_lt h1, le_of_lt h2, hj, hEq⟩

/-- The maximal-span outer cluster `K(lo, hi)`: `intervalSet L₁ lo hi` together with all
components of `G - S₀` that either attach to an interior vertex `intervalIntSet L₁ lo hi` or
attach to both endpoints `L₁[lo]` and `L₁[hi]`. -/
def InCluster (G : SimpleGraph V) (L₁ : List V) (S₀ : Set V) (lo hi : ℕ) (t : V) : Prop :=
  t ∈ intervalSet L₁ lo hi ∨
  (t ∉ S₀ ∧
    ((∃ a ∈ attachOf G S₀ t, a ∈ intervalIntSet L₁ lo hi) ∨
     (∃ (hlo : lo < L₁.length) (hhi : hi < L₁.length),
       L₁[lo]'hlo ∈ attachOf G S₀ t ∧ L₁[hi]'hhi ∈ attachOf G S₀ t)))

/-- Characteristic unfolding lemma for `InCluster`. -/
lemma inCluster_iff {G : SimpleGraph V} {L₁ : List V} {S₀ : Set V} {lo hi : ℕ} {t : V} :
    InCluster G L₁ S₀ lo hi t ↔
      t ∈ intervalSet L₁ lo hi ∨
      (t ∉ S₀ ∧
        ((∃ a ∈ attachOf G S₀ t, a ∈ intervalIntSet L₁ lo hi) ∨
         (∃ (hlo : lo < L₁.length) (hhi : hi < L₁.length),
           L₁[lo]'hlo ∈ attachOf G S₀ t ∧ L₁[hi]'hhi ∈ attachOf G S₀ t))) :=
  Iff.rfl

/-- Every vertex in `intervalSet L₁ lo hi` belongs to the cluster `InCluster G L₁ S₀ lo hi`. -/
lemma mem_inCluster_of_mem_intervalSet {G : SimpleGraph V} {L₁ : List V} {S₀ : Set V}
    {lo hi : ℕ} {t : V} (ht : t ∈ intervalSet L₁ lo hi) : InCluster G L₁ S₀ lo hi t :=
  Or.inl ht

/-- Cluster membership outside `S₀` is invariant within each connected component of `G - S₀`. -/
lemma inCluster_of_mem_compOf {G : SimpleGraph V} {L₁ : List V} {S₀ : Set V}
    (hL1_sub : ∀ z ∈ L₁, z ∈ S₀) {lo hi : ℕ} {w t : V} (htw : t ∈ compOf G S₀ w)
    (hwK : InCluster G L₁ S₀ lo hi w) : InCluster G L₁ S₀ lo hi t := by
  have ⟨hw_notS, ht_notS⟩ := notMem_of_mem_compOf htw
  have hw_notI : w ∉ intervalSet L₁ lo hi := fun ⟨r, _, _, hr, hEq⟩ ↦
    hw_notS (hL1_sub w (hEq ▸ List.getElem_mem hr))
  obtain ⟨-, hcond⟩ := hwK.resolve_left hw_notI
  have hatt := attachOf_eq_of_mem_compOf htw
  exact Or.inr ⟨ht_notS, by rwa [hatt]⟩

/-- Maximality predicate for an `L₁`-span `[lo, hi]` witnessed by a component of `G - S₀`. -/
structure IsMaxSpan (G : SimpleGraph V) (L₁ : List V) (S₀ : Set V) (lo hi : ℕ) : Prop where
  lt : lo < hi
  hi_lt : hi < L₁.length
  exists_comp : ∃ w : V, w ∉ S₀ ∧
    L₁[lo]'(lt.trans hi_lt) ∈ attachOf G S₀ w ∧ L₁[hi]'hi_lt ∈ attachOf G S₀ w
  maximal : ∀ w : V, w ∉ S₀ →
    ∀ (i j : ℕ) (hi' : i < L₁.length) (hj' : j < L₁.length),
      L₁[i]'hi' ∈ attachOf G S₀ w → L₁[j]'hj' ∈ attachOf G S₀ w →
      i ≤ lo → hi ≤ j → i = lo ∧ j = hi

/-- The lower endpoint index of a maximal span lies strictly below `L₁.length`. -/
lemma IsMaxSpan.lo_lt {G : SimpleGraph V} {L₁ : List V} {S₀ : Set V} {lo hi : ℕ}
    (hM : IsMaxSpan G L₁ S₀ lo hi) : lo < L₁.length :=
  hM.lt.trans hM.hi_lt

private def clusterWitnessAdj (a b : Fin 6) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
  (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 3 ∧ b = 0) ∨ (a = 0 ∧ b = 3) ∨
  (a = 0 ∧ b = 4) ∨ (a = 4 ∧ b = 0) ∨ (a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2) ∨
  (a = 1 ∧ b = 5) ∨ (a = 5 ∧ b = 1)

private instance : DecidableRel clusterWitnessAdj := fun a b ↦ by
  unfold clusterWitnessAdj; infer_instance

private def clusterWitnessGraph : SimpleGraph (Fin 6) where
  Adj := clusterWitnessAdj
  symm := ⟨by intro a b; revert a b; decide⟩
  loopless := ⟨by intro a; revert a; decide⟩

private instance : DecidableRel clusterWitnessGraph.Adj :=
  inferInstanceAs (DecidableRel clusterWitnessAdj)

/-- Concrete intended-domain witness for both `IsMaxSpan` and `InCluster` on an explicit 6-vertex
planar graph: `L₁ = [0, 1, 2]`, `S₀ = {0, 1, 2, 3}`, off-`S₀` vertex `4` attaches to both
endpoints `{0, 2}` witnessing `IsMaxSpan` and `InCluster`, off-`S₀` vertex `5` attaches to the
interior vertex `1` witnessing the interior-attachment branch of `InCluster`, and `3` lies outside
the cluster. -/
private theorem isMaxSpan_and_inCluster_witness :
    let L₁ : List (Fin 6) := [0, 1, 2]
    let S₀ : Set (Fin 6) := {0, 1, 2, 3}
    IsMaxSpan clusterWitnessGraph L₁ S₀ 0 2 ∧
    InCluster clusterWitnessGraph L₁ S₀ 0 2 4 ∧
    InCluster clusterWitnessGraph L₁ S₀ 0 2 5 ∧
    ¬ InCluster clusterWitnessGraph L₁ S₀ 0 2 3 := by
  let L₁ : List (Fin 6) := [0, 1, 2]
  let S₀ : Set (Fin 6) := {0, 1, 2, 3}
  have h4_notS : (4 : Fin 6) ∉ S₀ := by
    simp only [S₀, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨by decide, by decide, by decide, by decide⟩
  have h5_notS : (5 : Fin 6) ∉ S₀ := by
    simp only [S₀, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨by decide, by decide, by decide, by decide⟩
  have h0_att4 : (0 : Fin 6) ∈ attachOf clusterWitnessGraph S₀ 4 :=
    (mem_attachOf_iff).mpr ⟨Or.inl rfl, 4, self_mem_compOf h4_notS, by decide⟩
  have h2_att4 : (2 : Fin 6) ∈ attachOf clusterWitnessGraph S₀ 4 :=
    (mem_attachOf_iff).mpr ⟨Or.inr (Or.inr (Or.inl rfl)), 4, self_mem_compOf h4_notS, by decide⟩
  have h1_att5 : (1 : Fin 6) ∈ attachOf clusterWitnessGraph S₀ 5 :=
    (mem_attachOf_iff).mpr ⟨Or.inr (Or.inl rfl), 5, self_mem_compOf h5_notS, by decide⟩
  refine ⟨⟨by decide, by decide, ⟨4, h4_notS, h0_att4, h2_att4⟩,
      fun _ _ i j _ hj _ _ hile hge ↦ ?_⟩,
    Or.inr ⟨h4_notS, Or.inr ⟨by decide, by decide, h0_att4, h2_att4⟩⟩,
    Or.inr ⟨h5_notS, Or.inl ⟨1, h1_att5, ⟨1, by decide, by decide, by decide, rfl⟩⟩⟩, ?_⟩
  · simp only [List.length_cons, List.length_nil] at hj; exact ⟨by omega, by omega⟩
  · rintro (⟨j, _, _, hj, hEq⟩ | ⟨h3_notS, -⟩)
    · simp only [List.length_cons, List.length_nil] at hj
      interval_cases j <;> simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hEq <;>
        exact (by decide : _ ≠ (3 : Fin 6)) hEq
    · exact h3_notS (Or.inr (Or.inr (Or.inr rfl)))

end ClusterDefs

/-! ### 3. Structural Separation and Reachability of Maximal-Span Clusters -/

section ClusterStruct

variable {V : Type*}

private lemma path_through_comp_len_ge_two [DecidableEq V] {G : SimpleGraph V} {S₀ : Set V}
    {w a b y₁ y₂ : V} (haS : a ∈ S₀) (hbS : b ∈ S₀) (hab : a ≠ b)
    (hy₁ : y₁ ∈ compOf G S₀ w) (hy₂ : y₂ ∈ compOf G S₀ w)
    (hay₁ : G.Adj a y₁) (hby₂ : G.Adj b y₂) (q : G.Walk y₁ y₂) (hq : ∀ z ∈ q.support, z ∉ S₀) :
    2 ≤ (Walk.cons hay₁ (q.concat hby₂.symm)).bypass.length := by
  let full : G.Walk a b := Walk.cons hay₁ (q.concat hby₂.symm)
  cases hP0 : full.bypass with
  | nil => exact (hab rfl).elim
  | @cons _ c _ _ r =>
    cases r with
    | nil =>
      have hmem_p : s(a, b) ∈ full.bypass.edges := by
        rw [hP0, Walk.edges_cons, Walk.edges_nil]; exact List.mem_cons_self
      have he_mem : s(a, b) ∈ full.edges := full.edges_bypass_subset_edges hmem_p
      simp only [full, Walk.edges_cons, Walk.edges_concat, List.concat_eq_append, List.mem_cons,
        List.mem_append, List.not_mem_nil, or_false] at he_mem
      rcases he_mem with hEq | hmem_q | hEq
      · rcases Sym2.eq_iff.mp hEq with ⟨-, h2⟩ | ⟨h1, -⟩
        · exact ((notMem_of_mem_compOf hy₁).right (h2 ▸ hbS)).elim
        · exact ((notMem_of_mem_compOf hy₁).right (h1 ▸ haS)).elim
      · exact (hq a (q.fst_mem_support_of_mem_edges hmem_q) haS).elim
      · rcases Sym2.eq_iff.mp hEq with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact ((notMem_of_mem_compOf hy₂).right (h1 ▸ haS)).elim
        · exact ((notMem_of_mem_compOf hy₂).right (h2 ▸ hbS)).elim
    | cons _ _ => simp only [Walk.length_cons]; omega

/-- Given a component `compOf G S₀ w` attaching to `a, b ∈ S₀` (`a ≠ b`), produce a simple path
`P : G.Walk a b` whose internal vertices all lie in `compOf G S₀ w` (and `2 ≤ P.length`). -/
lemma exists_path_through_comp {G : SimpleGraph V} {S₀ : Set V} {w a b : V}
    (ha : a ∈ attachOf G S₀ w) (hb : b ∈ attachOf G S₀ w) (hab : a ≠ b) :
    ∃ P : G.Walk a b, P.IsPath ∧ 2 ≤ P.length ∧
      (∀ t ∈ P.support, t ≠ a → t ≠ b → t ∈ compOf G S₀ w) ∧
      ∃ m ∈ P.support, m ≠ a ∧ m ≠ b ∧ m ∈ compOf G S₀ w := by
  classical
  obtain ⟨haS, y₁, hy₁, hay₁⟩ := (mem_attachOf_iff).mp ha
  obtain ⟨hbS, y₂, hy₂, hby₂⟩ := (mem_attachOf_iff).mp hb
  obtain ⟨q, hq⟩ := (mem_compOf_iff).mp (mem_compOf_trans (mem_compOf_symm hy₁) hy₂)
  let full : G.Walk a b := Walk.cons hay₁ (q.concat hby₂.symm)
  let P : G.Walk a b := full.bypass
  have hP_path : P.IsPath := full.bypass_isPath
  have hP_int : ∀ t ∈ P.support, t ≠ a → t ≠ b → t ∈ compOf G S₀ w := fun t ht hta htb ↦ by
    have ht_full := full.support_bypass_subset_support ht
    simp only [full, Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at ht_full
    rcases ht_full with rfl | htq | rfl
    · exact (hta rfl).elim
    · exact mem_compOf_trans hy₁ ((mem_compOf_iff).mpr ⟨q.takeUntil t htq, fun s hs ↦
        hq s (q.support_takeUntil_subset_support htq hs)⟩)
    · exact (htb rfl).elim
  have hP_len2 : 2 ≤ P.length :=
    path_through_comp_len_ge_two haS hbS hab hy₁ hy₂ hay₁ hby₂ q hq
  have hex_m : ∃ m ∈ P.support, m ≠ a ∧ m ≠ b ∧ m ∈ compOf G S₀ w := by
    cases hP0 : P with
    | nil => simp only [hP0, Walk.length_nil] at hP_len2; omega
    | @cons _ m _ _ r =>
      cases r with
      | nil => simp only [hP0, Walk.length_cons, Walk.length_nil] at hP_len2; omega
      | @cons _ _ _ _ r' =>
        have hm_supp : m ∈ P.support := by
          rw [hP0, Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
        have hnd : P.support.Nodup := hP_path.support_nodup
        rw [hP0, Walk.support_cons, List.nodup_cons, Walk.support_cons, List.nodup_cons] at hnd
        obtain ⟨hna, hnm, -⟩ := hnd
        have hma : m ≠ a := fun hEq ↦ hna (hEq ▸ List.mem_cons_self)
        have hmb : m ≠ b := fun hEq ↦ hnm (hEq ▸ r'.end_mem_support)
        exact ⟨m, List.mem_cons_of_mem _ List.mem_cons_self, hma, hmb, hP_int m hm_supp hma hmb⟩
  exact ⟨P, hP_path, hP_len2, hP_int, hex_m⟩

private lemma comp_disjoint_alternating_contra {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hC_eq : C = L₁ ++ L₂) {S₀ : Set V}
    (hL1_sub : ∀ z ∈ L₁, z ∈ S₀) {wStar t : V} (hdisj : ∀ z ∈ compOf G S₀ t, z ∉ compOf G S₀ wStar)
    {a b c d : ℕ} (ha : a < L₁.length) (hb : b < L₁.length) (hc : c < L₁.length)
    (hd : d < L₁.length) (hord : (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b))
    {Rstar : G.Walk (L₁[c]'hc) (L₁[d]'hd)}
    (hRstar_int : ∀ z ∈ Rstar.support, z ≠ L₁[c]'hc → z ≠ L₁[d]'hd → z ∈ compOf G S₀ wStar)
    {Q : G.Walk (L₁[a]'ha) (L₁[b]'hb)}
    (hQ_int : ∀ z ∈ Q.support, z ≠ L₁[a]'ha → z ≠ L₁[b]'hb → z ∈ compOf G S₀ t) : False := by
  obtain ⟨hC_nd, -, -⟩ := hCG.outer.cycle
  obtain ⟨hL1_nd, -, -⟩ := List.nodup_append.mp (hC_eq ▸ hC_nd)
  have hClen : C.length = L₁.length + L₂.length := by rw [hC_eq, List.length_append]
  have hC_L1 : ∀ (r : ℕ) (hr : r < L₁.length), C[r]'(by omega) = L₁[r]'hr := fun r hr ↦ by
    simp only [hC_eq, List.getElem_append_left hr]
  have hex_z : ∃ z, z ∈ Q.support ∧ z ∈ Rstar.support := by
    rcases hord with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · obtain ⟨z, hz1, hz2⟩ := hCG.outer.exists_mem_support_of_alternating
        (i := a) (j := c) (k := b) (l := d) h1 h2 h3 (by omega)
        (Q.copy (hC_L1 a ha).symm (hC_L1 b hb).symm)
        (Rstar.copy (hC_L1 c hc).symm (hC_L1 d hd).symm)
      simp only [Walk.support_copy] at hz1 hz2; exact ⟨z, hz1, hz2⟩
    · obtain ⟨z, hz1, hz2⟩ := hCG.outer.exists_mem_support_of_alternating
        (i := c) (j := a) (k := d) (l := b) h1 h2 h3 (by omega)
        (Rstar.copy (hC_L1 c hc).symm (hC_L1 d hd).symm)
        (Q.copy (hC_L1 a ha).symm (hC_L1 b hb).symm)
      simp only [Walk.support_copy] at hz1 hz2; exact ⟨z, hz2, hz1⟩
  obtain ⟨z, hzQ, hzR⟩ := hex_z
  have hz_neQ : z ≠ L₁[a]'ha ∧ z ≠ L₁[b]'hb := by
    have hnot_eq : ∀ {p : ℕ} (hp : p < L₁.length), p ≠ c → p ≠ d → z ≠ L₁[p]'hp := by
      intro p hp hpc hpd hEq; subst hEq
      have hcd : L₁[p]'hp = L₁[c]'hc ∨ L₁[p]'hp = L₁[d]'hd := by
        by_contra hne; push Not at hne
        exact (notMem_of_mem_compOf (hRstar_int _ hzR hne.left hne.right)).right
          (hL1_sub _ (List.getElem_mem hp))
      rcases hcd with h1 | h1
      · exact hpc ((List.Nodup.getElem_inj_iff hL1_nd).mp h1)
      · exact hpd ((List.Nodup.getElem_inj_iff hL1_nd).mp h1)
    exact ⟨hnot_eq ha (by omega) (by omega), hnot_eq hb (by omega) (by omega)⟩
  have hz_comp_t := hQ_int z hzQ hz_neQ.left hz_neQ.right
  have hz_neR : z ≠ L₁[c]'hc ∧ z ≠ L₁[d]'hd :=
    ⟨fun h ↦ (notMem_of_mem_compOf hz_comp_t).right (h ▸ hL1_sub _ (List.getElem_mem hc)),
     fun h ↦ (notMem_of_mem_compOf hz_comp_t).right (h ▸ hL1_sub _ (List.getElem_mem hd))⟩
  exact hdisj z hz_comp_t (hRstar_int z hzR hz_neR.left hz_neR.right)

/-- Every component of `InCluster G L₁ S₀ lo hi` outside `intervalSet L₁ lo hi` attaches to `L₁`
only inside `intervalSet L₁ lo hi`. -/
lemma attach_outerArc_subset_interval_of_inCluster {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hC_eq : C = L₁ ++ L₂) {S₀ : Set V}
    (hL1_sub : ∀ z ∈ L₁, z ∈ S₀) {lo hi : ℕ} (hM : IsMaxSpan G L₁ S₀ lo hi)
    {t : V} (ht_notS : t ∉ S₀) (htK : InCluster G L₁ S₀ lo hi t)
    {j : ℕ} (hj : j < L₁.length) (hja : L₁[j]'hj ∈ attachOf G S₀ t) :
    lo ≤ j ∧ j ≤ hi := by
  obtain ⟨hC_nd, -, -⟩ := hCG.outer.cycle
  obtain ⟨hL1_nd, -, -⟩ := List.nodup_append.mp (hC_eq ▸ hC_nd)
  have ht_notI : t ∉ intervalSet L₁ lo hi := fun ⟨r, _, _, hr, hrt⟩ ↦
    ht_notS (hL1_sub t (hrt ▸ List.getElem_mem hr))
  obtain ⟨-, hcase⟩ := htK.resolve_left ht_notI
  rcases hcase with ⟨a, ha_att, ⟨r, hlr, hrh, hr, rfl⟩⟩ | ⟨_, _, hlo_att, hhi_att⟩
  · obtain ⟨wStar, hwStar_notS, hloStar, hhiStar⟩ := hM.exists_comp
    by_cases hsame : t ∈ compOf G S₀ wStar
    · have hj_star : L₁[j]'hj ∈ attachOf G S₀ wStar := by
        rwa [attachOf_eq_of_mem_compOf hsame] at hja
      constructor
      · by_contra h
        have hEq :=
          (hM.maximal wStar hwStar_notS j hi hj hM.hi_lt hj_star hhiStar (by omega) le_rfl).left
        omega
      · by_contra h
        have hEq :=
          (hM.maximal wStar hwStar_notS lo j hM.lo_lt hj hloStar hj_star le_rfl (by omega)).right
        omega
    · have hdisj : ∀ z ∈ compOf G S₀ t, z ∉ compOf G S₀ wStar := fun z hz1 hz2 ↦
        hsame (mem_compOf_trans hz2 (mem_compOf_symm hz1))
      have hxy : L₁[lo]'hM.lo_lt ≠ L₁[hi]'hM.hi_lt := fun hEq ↦ by
        have hidx := (List.Nodup.getElem_inj_iff hL1_nd).mp hEq; have := hM.lt; omega
      obtain ⟨Rstar, -, -, hRstar_int, -⟩ := exists_path_through_comp hloStar hhiStar hxy
      constructor
      · by_contra hlt
        have hjr : L₁[j]'hj ≠ L₁[r]'hr := fun hEq ↦ by
          have hidx := (List.Nodup.getElem_inj_iff hL1_nd).mp hEq; omega
        obtain ⟨Q, -, -, hQ_int, -⟩ := exists_path_through_comp hja ha_att hjr
        exact comp_disjoint_alternating_contra hCG hC_eq hL1_sub hdisj hj hr hM.lo_lt hM.hi_lt
          (Or.inl ⟨by omega, hlr, hrh⟩) hRstar_int hQ_int
      · by_contra hgt
        have hrj : L₁[r]'hr ≠ L₁[j]'hj := fun hEq ↦ by
          have hidx := (List.Nodup.getElem_inj_iff hL1_nd).mp hEq; omega
        obtain ⟨Q, -, -, hQ_int, -⟩ := exists_path_through_comp ha_att hja hrj
        exact comp_disjoint_alternating_contra hCG hC_eq hL1_sub hdisj hr hj hM.lo_lt hM.hi_lt
          (Or.inr ⟨hlr, hrh, by omega⟩) hRstar_int hQ_int
  · constructor
    · by_contra h
      have hEq := (hM.maximal t ht_notS j hi hj hM.hi_lt hja hhi_att (by omega) le_rfl).left
      omega
    · by_contra h
      have hEq := (hM.maximal t ht_notS lo j hM.lo_lt hj hlo_att hja le_rfl (by omega)).right
      omega

private lemma interior_adj_outerArc_contra {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hC_eq : C = L₁ ++ L₂) {S₀ : Set V}
    (hL1_sub : ∀ z ∈ L₁, z ∈ S₀) {lo hi j r : ℕ} (hlo_lt : lo < L₁.length)
    (hhi_lt : hi < L₁.length) (hj : j < L₁.length) (hr : r < L₁.length)
    (hlj : lo < j) (hjh : j < hi) (hr_out : r < lo ∨ hi < r) {wStar : V}
    {Rstar : G.Walk (L₁[lo]'hlo_lt) (L₁[hi]'hhi_lt)}
    (hRstar_int : ∀ z ∈ Rstar.support, z ≠ L₁[lo]'hlo_lt → z ≠ L₁[hi]'hhi_lt →
      z ∈ compOf G S₀ wStar)
    (hjr : G.Adj (L₁[j]'hj) (L₁[r]'hr)) : False := by
  obtain ⟨hC_nd, -, -⟩ := hCG.outer.cycle
  obtain ⟨hL1_nd, -, -⟩ := List.nodup_append.mp (hC_eq ▸ hC_nd)
  have hClen : C.length = L₁.length + L₂.length := by rw [hC_eq, List.length_append]
  have hC_L1 : ∀ (k : ℕ) (hk : k < L₁.length), C[k]'(by omega) = L₁[k]'hk := fun k hk ↦ by
    simp only [hC_eq, List.getElem_append_left hk]
  let eWalk : G.Walk (L₁[j]'hj) (L₁[r]'hr) := Walk.cons hjr Walk.nil
  have hex_z : ∃ z, (z = L₁[j]'hj ∨ z = L₁[r]'hr) ∧ z ∈ Rstar.support := by
    rcases hr_out with hrl | hrh
    · obtain ⟨z, hz1, hz2⟩ := hCG.outer.exists_mem_support_of_alternating
        (i := r) (j := lo) (k := j) (l := hi) hrl hlj hjh (by omega)
        (eWalk.reverse.copy (hC_L1 r hr).symm (hC_L1 j hj).symm)
        (Rstar.copy (hC_L1 lo hlo_lt).symm (hC_L1 hi hhi_lt).symm)
      simp only [Walk.support_copy, Walk.support_reverse, List.mem_reverse, eWalk,
        Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz1 hz2
      exact ⟨z, hz1, hz2⟩
    · obtain ⟨z, hz1, hz2⟩ := hCG.outer.exists_mem_support_of_alternating
        (i := lo) (j := j) (k := hi) (l := r) hlj hjh hrh (by omega)
        (Rstar.copy (hC_L1 lo hlo_lt).symm (hC_L1 hi hhi_lt).symm)
        (eWalk.copy (hC_L1 j hj).symm (hC_L1 r hr).symm)
      simp only [Walk.support_copy, eWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz1 hz2
      exact ⟨z, hz2, hz1⟩
  obtain ⟨z, hz1, hzR⟩ := hex_z
  have hz_eq : z = L₁[lo]'hlo_lt ∨ z = L₁[hi]'hhi_lt := by
    by_contra hne; push Not at hne
    have hzS : z ∈ S₀ := hz1.elim (fun h ↦ h ▸ hL1_sub _ (List.getElem_mem hj))
      (fun h ↦ h ▸ hL1_sub _ (List.getElem_mem hr))
    exact (notMem_of_mem_compOf (hRstar_int z hzR hne.left hne.right)).right hzS
  rcases hz1 with rfl | rfl <;> rcases hz_eq with h1 | h1 <;>
    (have hidx := (List.Nodup.getElem_inj_iff hL1_nd).mp h1; omega)

private lemma interior_adj_path_contra {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hL2 : L₂ ≠ []) (hC_eq : C = L₁ ++ L₂)
    {u : V} {p' : G.Walk (L₂.head hL2) u} (hp'_disj_L1 : ∀ z ∈ p'.support, z ∉ L₁)
    {lo hi j : ℕ} (hlo_lt : lo < L₁.length) (hhi_lt : hi < L₁.length) (hj : j < L₁.length)
    (hlj : lo < j) (hjh : j < hi) {wStar : V}
    {Rstar : G.Walk (L₁[lo]'hlo_lt) (L₁[hi]'hhi_lt)}
    (hRstar_int : ∀ z ∈ Rstar.support, z ≠ L₁[lo]'hlo_lt → z ≠ L₁[hi]'hhi_lt →
      z ∈ compOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) wStar)
    {b : V} (hbp' : b ∈ p'.support) (htb : G.Adj (L₁[j]'hj) b) : False := by
  classical
  obtain ⟨hC_nd, -, -⟩ := hCG.outer.cycle
  obtain ⟨hL1_nd, -, -⟩ := List.nodup_append.mp (hC_eq ▸ hC_nd)
  have hClen : C.length = L₁.length + L₂.length := by rw [hC_eq, List.length_append]
  have hL2_pos : 0 < L₂.length := List.length_pos_iff.mpr hL2
  have hC_L1 : ∀ (k : ℕ) (hk : k < L₁.length), C[k]'(by omega) = L₁[k]'hk := fun k hk ↦ by
    simp only [hC_eq, List.getElem_append_left hk]
  have hCv1 : C[L₁.length]'(by omega) = L₂.head hL2 := by
    simp only [hC_eq, List.getElem_append_right le_rfl, Nat.sub_self, List.head_eq_getElem_zero hL2]
  let W : G.Walk (L₁[j]'hj) (L₂.head hL2) := Walk.cons htb (p'.takeUntil b hbp').reverse
  obtain ⟨z, hz1, hz2⟩ := hCG.outer.exists_mem_support_of_alternating
    (i := lo) (j := j) (k := hi) (l := L₁.length) hlj hjh hhi_lt (by omega)
    (Rstar.copy (hC_L1 lo hlo_lt).symm (hC_L1 hi hhi_lt).symm)
    (W.copy (hC_L1 j hj).symm hCv1.symm)
  simp only [Walk.support_copy, W, Walk.support_cons, Walk.support_reverse, List.mem_cons,
    List.mem_reverse] at hz1 hz2
  have hzS : z ∈ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support} : Set V) :=
    hz2.elim (fun h ↦ h ▸ Or.inl (List.getElem_mem hj))
      (fun h ↦ Or.inr (p'.support_takeUntil_subset_support hbp' h))
  have hz_eq : z = L₁[lo]'hlo_lt ∨ z = L₁[hi]'hhi_lt := by
    by_contra hne; push Not at hne
    exact (notMem_of_mem_compOf (hRstar_int z hz1 hne.left hne.right)).right hzS
  rcases hz2 with rfl | hzp
  · rcases hz_eq with h1 | h1 <;>
      (have hidx := (List.Nodup.getElem_inj_iff hL1_nd).mp h1; omega)
  · have hzp' := p'.support_takeUntil_subset_support hbp' hzp
    rcases hz_eq with rfl | rfl
    · exact hp'_disj_L1 _ hzp' (List.getElem_mem hlo_lt)
    · exact hp'_disj_L1 _ hzp' (List.getElem_mem hhi_lt)

/-- Every edge from `K \ {L₁[lo], L₁[hi]}` to `V \ K` goes from `K \ intervalSet` to
`p'.support`. In particular, no interior vertex of `L₁[lo..hi]` has any neighbor outside `K`. -/
lemma adj_compl_cluster_mem_path {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hL2 : L₂ ≠ []) (hC_eq : C = L₁ ++ L₂)
    {u : V} {p' : G.Walk (L₂.head hL2) u}
    (hp'_disj_L1 : ∀ z ∈ p'.support, z ∉ L₁)
    {lo hi : ℕ} (hM : IsMaxSpan G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi)
    {t b : V}
    (htK : InCluster G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi t)
    (htx : t ≠ L₁[lo]'hM.lo_lt) (hty : t ≠ L₁[hi]'hM.hi_lt)
    (hb_notK : ¬ InCluster G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi b)
    (htb : G.Adj t b) :
    t ∉ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support} : Set V) ∧ b ∈ p'.support := by
  classical
  let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
  obtain ⟨hC_nd, -, -⟩ := hCG.outer.cycle
  obtain ⟨hL1_nd, -, -⟩ := List.nodup_append.mp (hC_eq ▸ hC_nd)
  have hxy : L₁[lo]'hM.lo_lt ≠ L₁[hi]'hM.hi_lt := fun hEq ↦ by
    have hidx := (List.Nodup.getElem_inj_iff hL1_nd).mp hEq; have := hM.lt; omega
  rcases htK with ⟨j, hlj, hjh, hj, rfl⟩ | ⟨ht_notS, ht_cond⟩
  · exfalso
    have hlj' : lo < j := by
      by_contra h
      have hEq : j = lo := by omega
      exact htx (by congr 1)
    have hjh' : j < hi := by
      by_contra h
      have hEq : j = hi := by omega
      exact hty (by congr 1)
    by_cases hbS : b ∈ S₀
    · obtain ⟨wStar, -, hloStar, hhiStar⟩ := hM.exists_comp
      obtain ⟨Rstar, -, -, hRstar_int, -⟩ := exists_path_through_comp hloStar hhiStar hxy
      rcases hbS with hbL1 | hbp'
      · obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hbL1
        have hr_out : r < lo ∨ hi < r := by
          by_contra h; push Not at h; exact hb_notK (Or.inl ⟨r, h.left, h.right, hr, rfl⟩)
        exact interior_adj_outerArc_contra hCG hC_eq (fun _ h ↦ Or.inl h) hM.lo_lt hM.hi_lt hj hr
          hlj' hjh' hr_out hRstar_int htb
      · exact interior_adj_path_contra hCG hL2 hC_eq hp'_disj_L1 hM.lo_lt hM.hi_lt hj hlj' hjh'
          hRstar_int hbp' htb
    · exact hb_notK (Or.inr ⟨hbS, Or.inl ⟨L₁[j]'hj, (mem_attachOf_iff).mpr
        ⟨Or.inl (List.getElem_mem hj), b, self_mem_compOf hbS, htb⟩, ⟨j, hlj', hjh', hj, rfl⟩⟩⟩)
  · refine ⟨ht_notS, ?_⟩
    by_cases hbS : b ∈ S₀
    · refine hbS.resolve_left fun hbL1 ↦ hb_notK (Or.inl ?_)
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hbL1
      have hja : L₁[j]'hj ∈ attachOf G S₀ t :=
        (mem_attachOf_iff).mpr ⟨Or.inl (List.getElem_mem hj), t, self_mem_compOf ht_notS, htb.symm⟩
      obtain ⟨h1, h2⟩ := attach_outerArc_subset_interval_of_inCluster hCG hC_eq (fun _ h ↦ Or.inl h)
        hM ht_notS (Or.inr ⟨ht_notS, ht_cond⟩) hj hja
      exact ⟨j, h1, h2, hj, rfl⟩
    · exfalso
      have hbt : b ∈ compOf G S₀ t := mem_compOf_of_adj (self_mem_compOf ht_notS) htb hbS
      exact hb_notK (inCluster_of_mem_compOf (fun _ h ↦ Or.inl h) hbt (Or.inr ⟨ht_notS, ht_cond⟩))

/-- Walk along `L₁[0..j]` staying outside `K` when `j < lo`. -/
private lemma exists_walk_outerArc_prefix_avoid {G : SimpleGraph V} {L₁ : List V} {K : Set V}
    (hL1_adj : ∀ (i : ℕ) (hi1 : i + 1 < L₁.length), G.Adj (L₁[i]'(by omega)) (L₁[i + 1]'hi1))
    {lo : ℕ} (hlo_lt : lo < L₁.length)
    (hout : ∀ (j : ℕ) (hj : j < L₁.length), j < lo → L₁[j]'hj ∉ K)
    (r : ℕ) (hr : r < lo) :
    ∃ g : G.Walk (L₁[0]'(by omega)) (L₁[r]'(lt_trans hr hlo_lt)), ∀ t ∈ g.support, t ∉ K := by
  induction r with
  | zero =>
    refine ⟨Walk.nil, fun t ht ↦ ?_⟩
    simp only [Walk.support_nil, List.mem_singleton] at ht
    exact ht ▸ hout 0 (by omega) (by omega)
  | succ s ihs =>
    obtain ⟨g', hg'⟩ := ihs (by omega)
    refine ⟨g'.concat (hL1_adj s (lt_trans hr hlo_lt)), fun t ht ↦ ?_⟩
    simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at ht
    rcases ht with h1 | rfl
    · exact hg' t h1
    · exact hout (s + 1) (lt_trans hr hlo_lt) hr

/-- Walk backwards along `L₁[j..j+d]` staying outside `K` when `hi < j`. -/
private lemma exists_walk_outerArc_suffix_avoid {G : SimpleGraph V} {L₁ : List V} {K : Set V}
    (hL1_adj : ∀ (i : ℕ) (hi1 : i + 1 < L₁.length), G.Adj (L₁[i]'(by omega)) (L₁[i + 1]'hi1))
    {hi j : ℕ} (hj : j < L₁.length) (hgt : hi < j)
    (hout : ∀ (r : ℕ) (hr : r < L₁.length), hi < r → L₁[r]'hr ∉ K)
    (d : ℕ) (hd : j + d < L₁.length) :
    ∃ g : G.Walk (L₁[j + d]'hd) (L₁[j]'hj), ∀ t ∈ g.support, t ∉ K := by
  induction d with
  | zero =>
    refine ⟨Walk.nil, fun t ht ↦ ?_⟩
    simp only [Walk.support_nil, List.mem_singleton] at ht
    exact ht ▸ hout j hj hgt
  | succ s ihs =>
    obtain ⟨g', hg'⟩ := ihs (by omega)
    refine ⟨Walk.cons (hL1_adj (j + s) hd).symm g', fun t ht ↦ ?_⟩
    rcases List.mem_cons.mp ht with rfl | h'
    · exact hout (j + s + 1) hd (by omega)
    · exact hg' t h'

private lemma reach_S0_compl_cluster {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hL1 : L₁ ≠ []) (hL2 : L₂ ≠ []) (hC_eq : C = L₁ ++ L₂)
    {u : V} {p' : G.Walk (L₂.head hL2) u}
    (hp'_disj_L1 : ∀ z ∈ p'.support, z ∉ L₁) (hv2_mem : L₂.getLast hL2 ∈ p'.support)
    {lo hi : ℕ} (hM : IsMaxSpan G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi)
    {a : V} (haS : a ∈ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support} : Set V))
    (haK : ¬ InCluster G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi a) :
    ∃ q : G.Walk (L₂.head hL2) a, ∀ t ∈ q.support,
      ¬ InCluster G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi t := by
  classical
  let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
  let K : Set V := {t | InCluster G L₁ S₀ lo hi t}
  obtain ⟨hC_nd, -, hadjC⟩ := hCG.outer.cycle
  obtain ⟨hL1_nd, -, -⟩ := List.nodup_append.mp (hC_eq ▸ hC_nd)
  have hClen : C.length = L₁.length + L₂.length := by rw [hC_eq, List.length_append]
  have hL1_pos : 0 < L₁.length := List.length_pos_iff.mpr hL1
  have hL2_pos : 0 < L₂.length := List.length_pos_iff.mpr hL2
  have hC_L1 : ∀ (r : ℕ) (hr : r < L₁.length), C[r]'(by omega) = L₁[r]'hr := fun r hr ↦ by
    simp only [hC_eq, List.getElem_append_left hr]
  have hC_L2 : ∀ (r : ℕ) (hr : r < L₂.length), C[L₁.length + r]'(by omega) = L₂[r]'hr :=
    fun r hr ↦ by
      simp only [hC_eq, List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have hL1_adj : ∀ (i : ℕ) (hi1 : i + 1 < L₁.length), G.Adj (L₁[i]'(by omega)) (L₁[i + 1]'hi1) :=
    fun i hi1 ↦ by
      have hm : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt (by omega)
      simpa only [hm, hC_L1 i (by omega), hC_L1 (i + 1) hi1] using hadjC i (by omega)
  have hp'_notK : ∀ t ∈ p'.support, t ∉ K := fun t htp' htK ↦ by
    rcases htK with ⟨j, _, _, hj, rfl⟩ | ⟨ht_notS, -⟩
    · exact hp'_disj_L1 _ htp' (List.getElem_mem hj)
    · exact ht_notS (Or.inr htp')
  have hL1_out_notK : ∀ (j : ℕ) (hj : j < L₁.length), (j < lo ∨ hi < j) → L₁[j]'hj ∉ K :=
    fun j hj hne htK ↦ by
      rcases htK with ⟨r, hlr, hrh, hr, hEq⟩ | ⟨hnotS, -⟩
      · have hidx := (List.Nodup.getElem_inj_iff hL1_nd).mp hEq; omega
      · exact hnotS (Or.inl (List.getElem_mem hj))
  rcases haS with haL1 | hap'
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp haL1
    have hne : j < lo ∨ hi < j := by
      by_contra h; push Not at h; exact haK (Or.inl ⟨j, h.left, h.right, hj, rfl⟩)
    rcases hne with hlt | hgt
    · have hv2_v : G.Adj (L₂.getLast hL2) (L₁[0]'hL1_pos) := by
        have hm : (C.length - 1 + 1) % C.length = 0 := by
          rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        have h1 : C[C.length - 1]'(by omega) = L₂.getLast hL2 := by
          rw [List.getLast_eq_getElem hL2]
          have hidx : C.length - 1 = L₁.length + (L₂.length - 1) := by omega
          simpa only [hidx] using hC_L2 (L₂.length - 1) (by omega)
        simpa only [hm, h1, hC_L1 0 hL1_pos] using hadjC (C.length - 1) (by omega)
      obtain ⟨g, hg⟩ := exists_walk_outerArc_prefix_avoid hL1_adj hM.lo_lt
        (fun r hr h ↦ hL1_out_notK r hr (Or.inl h)) j hlt
      refine ⟨(p'.takeUntil (L₂.getLast hL2) hv2_mem).append (Walk.cons hv2_v g), fun t ht ↦ ?_⟩
      rcases (Walk.mem_support_append_iff _ _).mp ht with h1 | h2
      · exact hp'_notK t (p'.support_takeUntil_subset_support hv2_mem h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact hp'_notK _ hv2_mem
        · exact hg t h3
    · have hv0_v1 : G.Adj (L₁[L₁.length - 1]'(by omega)) (L₂.head hL2) := by
        have hm : (L₁.length - 1 + 1) % C.length = L₁.length := by
          rw [Nat.sub_add_cancel hL1_pos, Nat.mod_eq_of_lt (by omega)]
        have h2 : C[L₁.length]'(by omega) = L₂.head hL2 := by
          rw [List.head_eq_getElem_zero hL2]; simpa only [add_zero] using hC_L2 0 hL2_pos
        simpa only [hm, hC_L1 (L₁.length - 1) (by omega), h2] using hadjC (L₁.length - 1) (by omega)
      obtain ⟨g, hg⟩ := exists_walk_outerArc_suffix_avoid hL1_adj hj hgt
        (fun r hr h ↦ hL1_out_notK r hr (Or.inr h)) (L₁.length - 1 - j) (by omega)
      have hidx : L₁[j + (L₁.length - 1 - j)]'(by omega) = L₁[L₁.length - 1]'(by omega) := by
        congr 1; omega
      refine ⟨Walk.cons hv0_v1.symm (g.copy hidx rfl), fun t ht ↦ ?_⟩
      rcases List.mem_cons.mp ht with rfl | h'
      · exact hp'_notK _ p'.start_mem_support
      · rw [Walk.support_copy] at h'; exact hg t h'
  · exact ⟨p'.takeUntil a hap', fun t ht ↦ hp'_notK t (p'.support_takeUntil_subset_support hap' ht)⟩

/-- Every vertex outside `InCluster G L₁ S₀ lo hi` reaches `L₂.head` in `G` avoiding the cluster. -/
lemma reach_compl_cluster {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hL1 : L₁ ≠ []) (hL2 : L₂ ≠ []) (hC_eq : C = L₁ ++ L₂)
    {u : V} {p' : G.Walk (L₂.head hL2) u}
    (hp'_disj_L1 : ∀ z ∈ p'.support, z ∉ L₁) (hv2_mem : L₂.getLast hL2 ∈ p'.support)
    {lo hi : ℕ} (hM : IsMaxSpan G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi) :
    ∀ z : V, ¬ InCluster G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi z →
      ∃ q : G.Walk (L₂.head hL2) z, ∀ t ∈ q.support,
        ¬ InCluster G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi t := by
  classical
  let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
  obtain ⟨hC_nd, -, -⟩ := hCG.outer.cycle
  obtain ⟨-, -, hdisj12⟩ := List.nodup_append.mp (hC_eq ▸ hC_nd)
  intro z hzK
  by_cases hzS : z ∈ S₀
  · exact reach_S0_compl_cluster hCG hL1 hL2 hC_eq hp'_disj_L1 hv2_mem hM hzS hzK
  · have hex_a : ∃ a ∈ attachOf G S₀ z, ¬ InCluster G L₁ S₀ lo hi a := by
      by_contra hno; push Not at hno
      have hall_xy : ∀ a ∈ attachOf G S₀ z, a = L₁[lo]'hM.lo_lt ∨ a = L₁[hi]'hM.hi_lt := by
        intro a ha
        rcases hno a ha with ⟨r, hlr, hrh, hr, rfl⟩ | ⟨hnotS, -⟩
        · by_cases hrlo : r = lo
          · left; subst hrlo; rfl
          · by_cases hrhi : r = hi
            · right; subst hrhi; rfl
            · exfalso; exact hzK (Or.inr ⟨hzS, Or.inl ⟨L₁[r]'hr, ha,
                ⟨r, by omega, by omega, hr, rfl⟩⟩⟩)
        · exact (hnotS ((mem_attachOf_iff).mp ha).left).elim
      have hsingle : ∃ c : V, c ≠ z ∧ c ≠ L₂.head hL2 ∧ ∀ a ∈ attachOf G S₀ z, a = c := by
        by_cases hlo_m : L₁[lo]'hM.lo_lt ∈ attachOf G S₀ z
        · have hhi_not : L₁[hi]'hM.hi_lt ∉ attachOf G S₀ z := fun hhi_m ↦
            hzK (Or.inr ⟨hzS, Or.inr ⟨hM.lo_lt, hM.hi_lt, hlo_m, hhi_m⟩⟩)
          exact ⟨L₁[lo]'hM.lo_lt, fun h ↦ hzS (h ▸ Or.inl (List.getElem_mem _)),
            fun h ↦ hdisj12 _ (List.getElem_mem _) _ (List.head_mem hL2) h,
            fun a ha ↦ (hall_xy a ha).resolve_right (fun hEq ↦ hhi_not (hEq ▸ ha))⟩
        · exact ⟨L₁[hi]'hM.hi_lt, fun h ↦ hzS (h ▸ Or.inl (List.getElem_mem _)),
            fun h ↦ hdisj12 _ (List.getElem_mem _) _ (List.head_mem hL2) h,
            fun a ha ↦ (hall_xy a ha).resolve_left (fun hEq ↦ hlo_m (hEq ▸ ha))⟩
      obtain ⟨c, hcz, hcv1, hall_c⟩ := hsingle
      obtain ⟨q, hqc⟩ := hCG.exists_walk_notMem hcz.symm hcv1.symm
      obtain ⟨a, haA, haq⟩ := exists_mem_attachOf_of_walk hzS (Or.inr p'.start_mem_support) q
      exact hqc (hall_c a haA ▸ haq)
    obtain ⟨a, ha_att, haK⟩ := hex_a
    obtain ⟨haS, y, hy_comp, hay⟩ := (mem_attachOf_iff).mp ha_att
    obtain ⟨q_zy, hq_zy⟩ := (mem_compOf_iff).mp hy_comp
    obtain ⟨q_v1a, hq_v1a⟩ :=
      reach_S0_compl_cluster hCG hL1 hL2 hC_eq hp'_disj_L1 hv2_mem hM haS haK
    refine ⟨q_v1a.append (Walk.cons hay q_zy.reverse), fun t ht ↦ ?_⟩
    rcases (Walk.mem_support_append_iff _ _).mp ht with h1 | h2
    · exact hq_v1a t h1
    · rcases List.mem_cons.mp h2 with rfl | h3
      · exact haK
      · rw [Walk.support_reverse, List.mem_reverse] at h3
        intro htK
        have ht_comp : t ∈ compOf G S₀ z := (mem_compOf_iff).mpr
          ⟨q_zy.takeUntil t h3, fun s hs ↦ hq_zy s (q_zy.support_takeUntil_subset_support h3 hs)⟩
        exact hzK (inCluster_of_mem_compOf (fun _ h ↦ Or.inl h) (mem_compOf_symm ht_comp) htK)

end ClusterStruct

end PaperLib.PlanarHamiltonian
