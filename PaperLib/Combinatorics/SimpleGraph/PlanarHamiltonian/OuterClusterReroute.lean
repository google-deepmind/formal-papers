module

public import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.OuterBlockDecomp

import PaperLib.Combinatorics.SimpleGraph.CycleBlockSplit
import PaperLib.Topology.JordanCurve.ThetaCurve.Planar

/-!
# Option-2 Cluster Construction and Rerouting for Part 2 of Thomassen's Proof

This module implements the single-interval cluster construction and rerouting theorem for Part 2
of Thomassen's Tutte-path proof:

* `IsSimpleCycle.subset_isBlock_of_mem_edge`: any simple cycle containing an edge of a block `B`
  lies entirely in `B`.
* `IsCircuitGraph.split_along_subchain`: splits a circuit graph's outer cycle containing a
  subchain `A` (`2 ≤ A.length`) into `pTop` (`support = A`) and `pBot`, together with an oriented
  outer cycle `C_bot` whose prefix matches `pBot.support`.
* `InCluster` and `IsMaxSpan`: the Option-2 cluster `K` attached to a maximal `L₁`-span
  `[lo, hi]` (`lo < hi < L₁.length`) of components of `G - (L₁ ∪ P')`.
* `exists_unique_attachP'_in_cluster`: via `IsPlanarDrawing.isThetaTriad_of_paths` and
  `IsThetaTriad.crosscut_trichotomy`, at most one component of `K \ I_set` attaches to `P'`, so
  the total attachment set `B_att` of `K \ {L₁[lo], L₁[hi]}` on `P'` has `ncard ≤ 2`.
* `effAtt_index_le_of_mem_p'`: via `IsOuterCycleDrawing.exists_mem_support_of_alternating`, when
  `w` precedes `z` along `P'`, effective `z`-attachments on `pBot` never exceed effective
  `w`-attachments.
-/

@[expose] public section

open ChenYuPlanar Complex Function Set _root_.SimpleGraph TauCeti
open scoped unitInterval

namespace PaperLib.PlanarHamiltonian

/-! ### 1. Simple Cycles in Blocks and Splitting Along a Subchain -/

section CycleBlockAndSplit

variable {V : Type*}

/-- Any simple cycle containing an edge of a block `B` lies entirely in `B`. -/
theorem IsSimpleCycle.subset_isBlock_of_mem_edge {H : SimpleGraph V} {B : Set V} (hB : H.IsBlock B)
    {C : List V} (hC : IsSimpleCycle H C) {a b : V} (haB : a ∈ B) (hbB : b ∈ B)
    (he : s(a, b) ∈ cycleEdgeSet C) : ∀ z ∈ C, z ∈ B := by
  classical
  have hlen3 : 3 ≤ C.length := hC.2.1
  obtain ⟨k, hk, hek⟩ := he
  let C0 : List V := C.rotate k
  have hC0 : IsSimpleCycle H C0 := hC.rotate k
  have hC0_len : C0.length = C.length := List.length_rotate C k
  have hC0_01 : s(C0[0]'(by omega), C0[1]'(by omega)) = s(a, b) := by
    simp only [C0, List.getElem_rotate, zero_add, Nat.mod_eq_of_lt hk]
    have h1 : (1 + k) % C.length = (k + 1) % C.length := by rw [add_comm]
    simp only [h1]
    exact hek.symm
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
      · have hsB : C0[s]'(by omega) ∈ B := ihs (by omega)
        have hstep : H.Adj (C0[s]'(by omega)) (C0[s + 1]'ht) := by
          have hadj := hC0.2.2 s (by omega)
          have hmod : (s + 1) % C0.length = s + 1 := Nat.mod_eq_of_lt ht
          simpa only [hmod] using hadj
        obtain ⟨B', ⟨hB', hstepB'⟩, -⟩ := hstep.existsUnique_isBlock_superset_pair
        by_cases hBB' : B = B'
        · exact hBB' ▸ hstepB' (Or.inr rfl)
        · exfalso
          -- The complementary arc of `C0` connects `C0[0]` to `C0[s+1]` avoiding `C0[s]`.
          obtain ⟨-, pR, -, -, -, hpR_supp, -, -, -, -⟩ :=
            hC0.split_at_zero_k (k := s + 1) (by omega) ht
          have hmem : C0[s]'(by omega) ∈ pR.support :=
            hB.mem_support_of_ne hB' hBB' hsB (hstepB' (Or.inl rfl))
              h0B (hstepB' (Or.inr rfl)) pR
          rw [hpR_supp, List.mem_cons, List.mem_reverse, List.mem_iff_getElem] at hmem
          have hinj := List.nodup_iff_injective_getElem.mp hC0.1
          rcases hmem with hEq | ⟨j, hj, hEq⟩
          · have h0 := congrArg Fin.val (hinj (a₁ := ⟨s, by omega⟩) (a₂ := ⟨0, by omega⟩) hEq)
            simp at h0; omega
          · rw [List.length_drop] at hj
            rw [List.getElem_drop] at hEq
            have h0 := congrArg Fin.val
              (hinj (a₁ := ⟨s + 1 + j, by omega⟩) (a₂ := ⟨s, by omega⟩) hEq)
            simp at h0; omega
  intro z hz
  have hz0 : z ∈ C0 := List.mem_rotate.mpr hz
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hz0
  exact hall t ht

/-- In a simple cycle `C`, any neighbor of `C[i]` along `cycleEdgeSet C` is either `C[(i+1)%n]`
or `C[(i+n-1)%n]`. -/
lemma IsSimpleCycle.eq_next_or_prev_of_mem_cycleEdgeSet {G : SimpleGraph V} {C : List V}
    (hC : IsSimpleCycle G C) {i : ℕ} (hi : i < C.length) {w : V}
    (he : s(C[i]'hi, w) ∈ cycleEdgeSet C) :
    w = C[(i + 1) % C.length]'(Nat.mod_lt _ (by have := hC.2.1; omega)) ∨
    w = C[(i + C.length - 1) % C.length]'(Nat.mod_lt _ (by have := hC.2.1; omega)) := by
  have hlen3 : 3 ≤ C.length := hC.2.1
  obtain ⟨r, hr, hr_eq⟩ := he
  have hinj := List.nodup_iff_injective_getElem.mp hC.1
  rcases Sym2.eq_iff.mp hr_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hri : r = i := by
      have := congrArg Fin.val (hinj (a₁ := ⟨r, hr⟩) (a₂ := ⟨i, hi⟩) h1.symm)
      simpa using this
    left
    rw [h2]; congr 1; rw [hri]
  · have hri : (r + 1) % C.length = i := by
      have := congrArg Fin.val (hinj (a₁ := ⟨(r + 1) % C.length, Nat.mod_lt _ (by omega)⟩)
        (a₂ := ⟨i, hi⟩) h1.symm)
      simpa using this
    right
    rw [h2]; congr 1
    by_cases hr1 : r + 1 < C.length
    · rw [Nat.mod_eq_of_lt hr1] at hri
      have hidx : i + C.length - 1 = C.length + r := by omega
      rw [hidx, Nat.add_mod_left, Nat.mod_eq_of_lt hr]
    · have hrl : r = C.length - 1 := by omega
      have hmod0 : (r + 1) % C.length = 0 := by
        rw [hrl, Nat.sub_add_cancel (by omega), Nat.mod_self]
      rw [hmod0] at hri
      subst hri
      rw [zero_add, Nat.mod_eq_of_lt (by omega), hrl]

/-- Split a circuit graph's outer cycle `C` along a Nodup subchain `A` (`2 ≤ A.length`) whose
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
  have hlen3 : 3 ≤ C.length := hCG.outer.cycle.2.1
  have hA0_mem : A[0]'(by omega) ∈ C := hA_sub _ (List.getElem_mem _)
  obtain ⟨P0, k0, hrot0, -⟩ := exists_rotate_head hCG.outer.cycle hA0_mem
  let C0 : List V := C.rotate k0
  have hCG0 : IsCircuitGraph G ν γ C0 := hCG.rotate k0
  have hC0_len : C0.length = C.length := List.length_rotate C k0
  have hC0_0 : C0[0]'(by omega) = A[0]'(by omega) := by simp [C0, hrot0]
  have hC0_edges : cycleEdgeSet C0 = cycleEdgeSet C := cycleEdgeSet_rotate C k0
  have hC0_mem : ∀ x, x ∈ C0 ↔ x ∈ C := fun _ ↦ List.mem_rotate
  have he01 : s(C0[0]'(by omega), A[1]'(by omega)) ∈ cycleEdgeSet C0 := by
    rw [hC0_0, hC0_edges]; exact hA_edges 0 (by omega)
  -- Orient `C0` into `C1` so `C1[0] = A[0]` and `C1[1] = A[1]`.
  have horient : ∃ (C1 : List V) (hC1_len : C1.length = C.length), IsCircuitGraph G ν γ C1 ∧
      (∀ x, x ∈ C1 ↔ x ∈ C) ∧ cycleEdgeSet C1 = cycleEdgeSet C ∧
      C1[0]'(by omega) = A[0]'(by omega) ∧ C1[1]'(by omega) = A[1]'(by omega) := by
    rcases IsSimpleCycle.eq_next_or_prev_of_mem_cycleEdgeSet hCG0.outer.cycle (i := 0) (by omega)
        he01 with hnext | hprev
    · have hmod1 : (0 + 1) % C0.length = 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod1] at hnext
      exact ⟨C0, hC0_len, hCG0, hC0_mem, hC0_edges, hC0_0, hnext.symm⟩
    · have hmodp : (0 + C0.length - 1) % C0.length = C0.length - 1 := by
        rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
      simp only [hmodp] at hprev
      let C1 : List V := C0.reverse.rotate (C0.length - 1)
      have hC1_len : C1.length = C.length := by simp [C1, hC0_len]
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
        simp only [hm, Nat.sub_zero]
        exact hprev.symm
      exact ⟨C1, hC1_len, hCG0.reverse.rotate (C0.length - 1),
        fun x ↦ by simp only [C1, List.mem_rotate, List.mem_reverse, hC0_mem],
        by simp only [C1, cycleEdgeSet_rotate, cycleEdgeSet_reverse, hC0_edges],
        hC1_0, hC1_1⟩
  obtain ⟨C1, hC1_len, hCG1, hC1_mem, hC1_edges, hC1_0, hC1_1⟩ := horient
  -- Since `A` is Nodup and `A ⊆ C1`, `A.length ≤ C1.length`.
  have hA_le_C1 : A.length ≤ C1.length := by
    have hsub : ∀ x ∈ A, x ∈ C1 := fun x hx ↦ (hC1_mem x).mpr (hA_sub x hx)
    classical
    have hle := Finset.card_le_card (show A.toFinset ⊆ C1.toFinset from
      fun x hx ↦ List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx)))
    rwa [List.toFinset_card_of_nodup hA_nd, List.toFinset_card_of_nodup hCG1.outer.cycle.1] at hle
  -- Inductively prove `C1[j] = A[j]` for every `j < A.length`.
  have hprefix : ∀ (j : ℕ) (hj : j < A.length), C1[j]'(by omega) = A[j]'hj := by
    intro j
    induction j using Nat.strongRecOn with
    | ind k ihk =>
      intro hk
      match k with
      | 0 => exact hC1_0
      | 1 => exact hC1_1
      | r + 2 =>
        have hr1 := ihk (r + 1) (by omega) (by omega)
        have hr0 := ihk r (by omega) (by omega)
        have he' : s(C1[r + 1]'(by omega), A[r + 2]'hk) ∈ cycleEdgeSet C1 := by
          rw [hr1, hC1_edges]; exact hA_edges (r + 1) hk
        rcases IsSimpleCycle.eq_next_or_prev_of_mem_cycleEdgeSet hCG1.outer.cycle
            (i := r + 1) (by omega) he' with hn | hp
        · have hm : (r + 1 + 1) % C1.length = r + 2 := Nat.mod_eq_of_lt (by omega)
          simp only [hm] at hn; exact hn.symm
        · exfalso
          have hm : (r + 1 + C1.length - 1) % C1.length = r := by
            have h1 : r + 1 + C1.length - 1 = C1.length + r := by omega
            rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          simp only [hm, hr0] at hp
          have hinjA := List.nodup_iff_injective_getElem.mp hA_nd
          have := congrArg Fin.val (hinjA (a₁ := ⟨r + 2, hk⟩) (a₂ := ⟨r, by omega⟩) hp)
          simp at this
  -- Split `C1` at `0` and `k = A.length - 1`.
  let k : ℕ := A.length - 1
  have hk0 : 0 < k := by omega
  have hk : k < C1.length := by omega
  obtain ⟨pL0, pR0, hpL0, hpR0, hpL0_supp, hpR0_supp, hinter0, hcovV0, hcovE0, hdisjE0⟩ :=
    hCG1.outer.cycle.split_at_zero_k hk0 hk
  have hhead_eq : C1[0]'(by omega) = A.head hA_ne := by
    rw [List.head_eq_getElem_zero, hC1_0]
  have hlast_eq : C1[k]'hk = A.getLast hA_ne := by
    rw [List.getLast_eq_getElem, hprefix k (by omega)]
  let pTop : G.Walk (A.head hA_ne) (A.getLast hA_ne) := pL0.copy hhead_eq hlast_eq
  let pBot : G.Walk (A.head hA_ne) (A.getLast hA_ne) := pR0.copy hhead_eq hlast_eq
  have hpTop_supp : pTop.support = A := by
    rw [Walk.support_copy, hpL0_supp]
    refine List.ext_getElem (by simp [k]; omega) fun i hi1 hi2 ↦ ?_
    simp only [List.getElem_take]
    exact hprefix i hi2
  -- Orient `C_bot := C1.reverse.rotate (C1.length - 1)` so `C_bot[i] = pBot.support[i]`!
  let C_bot : List V := C1.reverse.rotate (C1.length - 1)
  have hCG_bot : IsCircuitGraph G ν γ C_bot := hCG1.reverse.rotate (C1.length - 1)
  have hCbot_len : C_bot.length = C1.length := by simp [C_bot]
  have hpBot_supp : pBot.support = (C1[0]'(by omega)) :: (C1.drop k).reverse := by
    rw [Walk.support_copy, hpR0_supp]
  have hpBot_len : pBot.support.length = C1.length - k + 1 := by
    rw [hpBot_supp, List.length_cons, List.length_reverse, List.length_drop]
  have hpBot_le : pBot.support.length ≤ C_bot.length := by omega
  have hCbot_match : ∀ (i : ℕ) (hi : i < pBot.support.length),
      C_bot[i]'(by omega) = pBot.support[i]'hi := fun i hi ↦ by
    simp only [C_bot, List.getElem_rotate, List.length_reverse, List.getElem_reverse]
    by_cases hi0 : i = 0
    · subst hi0
      have hm : (0 + (C1.length - 1)) % C1.length = C1.length - 1 := by
        rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
      simp only [hm, hpBot_supp, List.getElem_cons_zero]
      congr 1; omega
    · obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      have hm : (i' + 1 + (C1.length - 1)) % C1.length = i' := by
        have h1 : i' + 1 + (C1.length - 1) = C1.length + i' := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      simp only [hm]
      have hidx : pBot.support[i' + 1]'hi = ((C1.drop k).reverse)[i']'(by
          simp only [List.length_reverse, List.length_drop]; omega) := by
        have h1 : pBot.support[i' + 1]'hi =
            ((C1[0]'(by omega)) :: (C1.drop k).reverse)[i' + 1]'(hpBot_supp ▸ hi) := by
          simp only [hpBot_supp]
        rw [h1, List.getElem_cons_succ]
      simp only [hidx, List.getElem_reverse, List.length_drop, List.getElem_drop]
      congr 1; omega
  exact ⟨C_bot, pTop, pBot, hCG_bot,
    fun x ↦ by simp only [C_bot, List.mem_rotate, List.mem_reverse, hC1_mem],
    by simp only [C_bot, cycleEdgeSet_rotate, cycleEdgeSet_reverse, hC1_edges],
    by rw [Walk.isPath_def, Walk.support_copy]; exact hpL0.support_nodup,
    by rw [Walk.isPath_def, Walk.support_copy]; exact hpR0.support_nodup,
    hpTop_supp,
    fun x h1 h2 ↦ by
      rw [Walk.support_copy] at h1 h2
      simpa only [hhead_eq, hlast_eq] using hinter0 x h1 h2,
    fun x ↦ by simp only [pTop, pBot, Walk.support_copy, ← hcovV0 x, hC1_mem],
    fun e ↦ by simp only [pTop, pBot, Walk.edges_copy, ← hcovE0 e, hC1_edges],
    fun e h1 h2 ↦ by rw [Walk.edges_copy] at h1 h2; exact hdisjE0 e h1 h2,
    hpBot_le, fun i hi ↦ hCbot_match i hi⟩

end CycleBlockAndSplit

/-! ### 2. Option-2 Cluster Definition and Structural Properties -/

section ClusterStruct

variable {V : Type*}

/-- Sublist `L₁[lo..hi]` viewed as a vertex set. -/
def intervalSet (L₁ : List V) (lo hi : ℕ) : Set V :=
  {t : V | ∃ j : ℕ, lo ≤ j ∧ j ≤ hi ∧ ∃ hj : j < L₁.length, L₁[j]'hj = t}

/-- Open interior `L₁(lo..hi)` viewed as a vertex set. -/
def intervalIntSet (L₁ : List V) (lo hi : ℕ) : Set V :=
  {t : V | ∃ j : ℕ, lo < j ∧ j < hi ∧ ∃ hj : j < L₁.length, L₁[j]'hj = t}

/-- The Option-2 cluster `K(lo, hi)`: `L₁[lo..hi]` together with all components of `G - S₀` that
either attach to an interior vertex `L₁(lo..hi)` or attach to BOTH `L₁[lo]` and `L₁[hi]`. -/
def InCluster (G : SimpleGraph V) (L₁ : List V) (S₀ : Set V)
    (lo hi : ℕ) (hlo : lo < hi) (hhi : hi < L₁.length) (t : V) : Prop :=
  t ∈ intervalSet L₁ lo hi ∨
  (t ∉ S₀ ∧
    ((∃ a ∈ attachOf G S₀ t, a ∈ intervalIntSet L₁ lo hi) ∨
     (L₁[lo]'(by omega) ∈ attachOf G S₀ t ∧ L₁[hi]'hhi ∈ attachOf G S₀ t)))

/-- Maximality predicate for an `L₁`-span `[lo, hi]` witnessed by a component of `G - S₀`. -/
structure IsMaxSpan (G : SimpleGraph V) (L₁ : List V) (S₀ : Set V) (lo hi : ℕ) : Prop where
  hlo : lo < hi
  hhi : hi < L₁.length
  hex : ∃ w : V, w ∉ S₀ ∧
    L₁[lo]'(by omega) ∈ attachOf G S₀ w ∧ L₁[hi]'hhi ∈ attachOf G S₀ w
  hmax : ∀ w : V, w ∉ S₀ →
    ∀ (i j : ℕ) (hi' : i < L₁.length) (hj' : j < L₁.length),
      L₁[i]'hi' ∈ attachOf G S₀ w → L₁[j]'hj' ∈ attachOf G S₀ w →
      i ≤ lo → hi ≤ j → i = lo ∧ j = hi

/-- Helper: given a component `compOf G S₀ w` attaching to `a, b ∈ S₀` (`a ≠ b`), produce a simple
path `P : G.Walk a b` whose internal vertices all lie in `compOf G S₀ w` (and `2 ≤ P.length`). -/
lemma exists_path_through_comp {G : SimpleGraph V} {S₀ : Set V} {w a b : V}
    (ha : a ∈ attachOf G S₀ w) (hb : b ∈ attachOf G S₀ w) (hab : a ≠ b) :
    ∃ P : G.Walk a b, P.IsPath ∧ 2 ≤ P.length ∧
      (∀ t ∈ P.support, t ≠ a → t ≠ b → t ∈ compOf G S₀ w) ∧
      ∃ m ∈ P.support, m ≠ a ∧ m ≠ b ∧ m ∈ compOf G S₀ w := by
  classical
  obtain ⟨haS, y₁, hy₁, hay₁⟩ := ha
  obtain ⟨hbS, y₂, hy₂, hby₂⟩ := hb
  obtain ⟨q, hq⟩ := mem_compOf_trans (mem_compOf_symm hy₁) hy₂
  let full : G.Walk a b := Walk.cons hay₁ (q.concat hby₂.symm)
  let P : G.Walk a b := full.bypass
  have hP_path : P.IsPath := full.bypass_isPath
  have hP_int : ∀ t ∈ P.support, t ≠ a → t ≠ b → t ∈ compOf G S₀ w := fun t ht hta htb ↦ by
    have ht_full := full.support_bypass_subset_support ht
    simp only [full, Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at ht_full
    rcases ht_full with rfl | htq | rfl
    · exact (hta rfl).elim
    · exact mem_compOf_trans hy₁ ⟨q.takeUntil t htq, fun s hs ↦
        hq s (q.support_takeUntil_subset_support htq hs)⟩
    · exact (htb rfl).elim
  have hP_len2 : 2 ≤ P.length := by
    cases hP0 : P with
    | nil => exact (hab rfl).elim
    | @cons _ c _ hac r =>
      cases r with
      | nil =>
        have he_mem : s(a, b) ∈ full.edges :=
          full.edges_bypass_subset_edges (by change s(a, b) ∈ P.edges; rw [hP0]; simp)
        simp only [full, Walk.edges_cons, Walk.edges_concat, List.concat_eq_append, List.mem_cons,
          List.mem_append, List.not_mem_nil, or_false] at he_mem
        rcases he_mem with hEq | hmem_q | hEq
        · rcases Sym2.eq_iff.mp hEq with ⟨-, h2⟩ | ⟨h1, -⟩
          · exact ((notMem_of_mem_compOf hy₁).2 (h2 ▸ hbS)).elim
          · exact ((notMem_of_mem_compOf hy₁).2 (h1 ▸ haS)).elim
        · exact (hq a (q.fst_mem_support_of_mem_edges hmem_q) haS).elim
        · rcases Sym2.eq_iff.mp hEq with ⟨h1, -⟩ | ⟨-, h2⟩
          · exact ((notMem_of_mem_compOf hy₂).2 (h1 ▸ haS)).elim
          · exact ((notMem_of_mem_compOf hy₂).2 (h2 ▸ hbS)).elim
      | cons _ _ => simp
  have hex_m : ∃ m ∈ P.support, m ≠ a ∧ m ≠ b ∧ m ∈ compOf G S₀ w := by
    cases hP0 : P with
    | nil => simp [hP0] at hP_len2
    | @cons _ m _ ham r =>
      cases r with
      | nil => simp [hP0] at hP_len2
      | @cons _ m2 _ hm2 r' =>
        have hm_supp : m ∈ P.support := by rw [hP0]; simp
        have hnd : P.support.Nodup := hP_path.support_nodup
        rw [hP0] at hnd
        have hma : m ≠ a := by
          rw [Walk.support_cons, List.nodup_cons] at hnd
          exact fun hEq ↦ hnd.1 (hEq ▸ Walk.start_mem_support _)
        have hmb : m ≠ b := by
          rw [Walk.support_cons, List.nodup_cons, Walk.support_cons, List.nodup_cons] at hnd
          exact fun hEq ↦ hnd.2.1 (hEq ▸ r'.end_mem_support)
        exact ⟨m, by simp, hma, hmb, hP_int m hm_supp hma hmb⟩
  exact ⟨P, hP_path, hP_len2, hP_int, hex_m⟩

/-- Every component of `K(lo, hi) \ intervalSet` attaches to `L₁` ONLY inside `intervalSet`. -/
lemma attach_L1_subset_interval_of_inCluster {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hC_eq : C = L₁ ++ L₂) {S₀ : Set V}
    (hL1_sub : ∀ z ∈ L₁, z ∈ S₀) {lo hi : ℕ} (hM : IsMaxSpan G L₁ S₀ lo hi)
    {t : V} (ht_notS : t ∉ S₀) (htK : InCluster G L₁ S₀ lo hi hM.hlo hM.hhi t)
    {j : ℕ} (hj : j < L₁.length) (hja : L₁[j]'hj ∈ attachOf G S₀ t) :
    lo ≤ j ∧ j ≤ hi := by
  have hC_nd : C.Nodup := hCG.outer.cycle.1
  have hL1_nd : L₁.Nodup := (List.nodup_append.mp (hC_eq ▸ hC_nd)).1
  have hClen : C.length = L₁.length + L₂.length := by rw [hC_eq, List.length_append]
  have hC_L1 : ∀ (r : ℕ) (hr : r < L₁.length), C[r]'(by omega) = L₁[r]'hr := fun r hr ↦ by
    simp [hC_eq, List.getElem_append_left hr]
  have ht_notI : t ∉ intervalSet L₁ lo hi := fun ⟨r, _, _, hr, hrt⟩ ↦
    ht_notS (hL1_sub t (hrt ▸ List.getElem_mem hr))
  obtain ⟨-, hcase⟩ := htK.resolve_left ht_notI
  rcases hcase with ⟨a, ha_att, ⟨r, hlr, hrh, hr, rfl⟩⟩ | ⟨hlo_att, hhi_att⟩
  · obtain ⟨wStar, hwStar_notS, hloStar, hhiStar⟩ := hM.hex
    by_cases hsame : t ∈ compOf G S₀ wStar
    · have hj_star : L₁[j]'hj ∈ attachOf G S₀ wStar := by
        rwa [attachOf_eq_of_mem_compOf hsame] at hja
      constructor
      · by_contra hlt
        have := (hM.hmax wStar hwStar_notS j hi hj hM.hhi hj_star hhiStar (by omega) le_rfl).1
        omega
      · by_contra hgt
        have := (hM.hmax wStar hwStar_notS lo j (by omega) hj hloStar hj_star le_rfl (by omega)).2
        omega
    · have hdisj_comp : ∀ z ∈ compOf G S₀ t, z ∉ compOf G S₀ wStar := fun z hz1 hz2 ↦
        hsame (mem_compOf_trans hz2 (mem_compOf_symm hz1))
      have hlo_lt : lo < L₁.length := by have := hM.hlo; have := hM.hhi; omega
      have hxy : L₁[lo]'hlo_lt ≠ L₁[hi]'hM.hhi := fun hEq ↦ by
        have hinj := List.nodup_iff_injective_getElem.mp hL1_nd
        have := congrArg Fin.val (hinj (a₁ := ⟨lo, hlo_lt⟩) (a₂ := ⟨hi, hM.hhi⟩) hEq)
        simp at this; have := hM.hlo; omega
      obtain ⟨Rstar, -, -, hRstar_int, -⟩ := exists_path_through_comp hloStar hhiStar hxy
      constructor
      · by_contra hlt
        have hjr : L₁[j]'hj ≠ L₁[r]'hr := fun hEq ↦ by
          have hinj := List.nodup_iff_injective_getElem.mp hL1_nd
          have := congrArg Fin.val (hinj (a₁ := ⟨j, hj⟩) (a₂ := ⟨r, hr⟩) hEq)
          simp at this; omega
        obtain ⟨Q, -, -, hQ_int, -⟩ := exists_path_through_comp hja ha_att hjr
        have hcross := hCG.outer.exists_mem_support_of_alternating
          (i := j) (j := lo) (k := r) (l := hi) (by omega) hlr hrh (by have := hM.hhi; omega)
          (Q.copy (hC_L1 j hj).symm (hC_L1 r hr).symm)
          (Rstar.copy (hC_L1 lo (by omega)).symm (hC_L1 hi hM.hhi).symm)
        obtain ⟨z, hz1, hz2⟩ := hcross
        simp only [Walk.support_copy] at hz1 hz2
        have hinj := List.nodup_iff_injective_getElem.mp hL1_nd
        have hz_ne1 : z ≠ L₁[j]'hj ∧ z ≠ L₁[r]'hr := by
          constructor <;> intro hEq
          · subst hEq
            have h1 : L₁[j]'hj = L₁[lo]'(by omega) ∨ L₁[j]'hj = L₁[hi]'hM.hhi := by
              by_contra hne; push Not at hne
              exact (notMem_of_mem_compOf (hRstar_int _ hz2 hne.1 hne.2)).2
                (hL1_sub _ (List.getElem_mem hj))
            rcases h1 with h1 | h1
            · have := congrArg Fin.val (hinj (a₁ := ⟨j, hj⟩) (a₂ := ⟨lo, by omega⟩) h1)
              simp at this; omega
            · have := congrArg Fin.val (hinj (a₁ := ⟨j, hj⟩) (a₂ := ⟨hi, hM.hhi⟩) h1)
              simp at this; omega
          · subst hEq
            have h1 : L₁[r]'hr = L₁[lo]'(by omega) ∨ L₁[r]'hr = L₁[hi]'hM.hhi := by
              by_contra hne; push Not at hne
              exact (notMem_of_mem_compOf (hRstar_int _ hz2 hne.1 hne.2)).2
                (hL1_sub _ (List.getElem_mem hr))
            rcases h1 with h1 | h1
            · have := congrArg Fin.val (hinj (a₁ := ⟨r, hr⟩) (a₂ := ⟨lo, by omega⟩) h1)
              simp at this; omega
            · have := congrArg Fin.val (hinj (a₁ := ⟨r, hr⟩) (a₂ := ⟨hi, hM.hhi⟩) h1)
              simp at this; omega
        have hz_comp_t : z ∈ compOf G S₀ t := hQ_int z hz1 hz_ne1.1 hz_ne1.2
        have hz_ne2 : z ≠ L₁[lo]'(by omega) ∧ z ≠ L₁[hi]'hM.hhi :=
          ⟨fun h ↦ (notMem_of_mem_compOf hz_comp_t).2 (h ▸ hL1_sub _ (List.getElem_mem _)),
           fun h ↦ (notMem_of_mem_compOf hz_comp_t).2 (h ▸ hL1_sub _ (List.getElem_mem _))⟩
        exact hdisj_comp z hz_comp_t (hRstar_int z hz2 hz_ne2.1 hz_ne2.2)
      · by_contra hgt
        have hrj : L₁[r]'hr ≠ L₁[j]'hj := fun hEq ↦ by
          have hinj := List.nodup_iff_injective_getElem.mp hL1_nd
          have := congrArg Fin.val (hinj (a₁ := ⟨r, hr⟩) (a₂ := ⟨j, hj⟩) hEq)
          simp at this; omega
        obtain ⟨Q, -, -, hQ_int, -⟩ := exists_path_through_comp ha_att hja hrj
        have hcross := hCG.outer.exists_mem_support_of_alternating
          (i := lo) (j := r) (k := hi) (l := j) hlr hrh (by omega) (by omega)
          (Rstar.copy (hC_L1 lo (by omega)).symm (hC_L1 hi hM.hhi).symm)
          (Q.copy (hC_L1 r hr).symm (hC_L1 j hj).symm)
        obtain ⟨z, hz1, hz2⟩ := hcross
        simp only [Walk.support_copy] at hz1 hz2
        have hinj := List.nodup_iff_injective_getElem.mp hL1_nd
        have hz_ne2 : z ≠ L₁[r]'hr ∧ z ≠ L₁[j]'hj := by
          constructor <;> intro hEq
          · subst hEq
            have h1 : L₁[r]'hr = L₁[lo]'(by omega) ∨ L₁[r]'hr = L₁[hi]'hM.hhi := by
              by_contra hne; push Not at hne
              exact (notMem_of_mem_compOf (hRstar_int _ hz1 hne.1 hne.2)).2
                (hL1_sub _ (List.getElem_mem hr))
            rcases h1 with h1 | h1
            · have := congrArg Fin.val (hinj (a₁ := ⟨r, hr⟩) (a₂ := ⟨lo, by omega⟩) h1)
              simp at this; omega
            · have := congrArg Fin.val (hinj (a₁ := ⟨r, hr⟩) (a₂ := ⟨hi, hM.hhi⟩) h1)
              simp at this; omega
          · subst hEq
            have h1 : L₁[j]'hj = L₁[lo]'(by omega) ∨ L₁[j]'hj = L₁[hi]'hM.hhi := by
              by_contra hne; push Not at hne
              exact (notMem_of_mem_compOf (hRstar_int _ hz1 hne.1 hne.2)).2
                (hL1_sub _ (List.getElem_mem hj))
            rcases h1 with h1 | h1
            · have := congrArg Fin.val (hinj (a₁ := ⟨j, hj⟩) (a₂ := ⟨lo, by omega⟩) h1)
              simp at this; omega
            · have := congrArg Fin.val (hinj (a₁ := ⟨j, hj⟩) (a₂ := ⟨hi, hM.hhi⟩) h1)
              simp at this; omega
        have hz_comp_t : z ∈ compOf G S₀ t := hQ_int z hz2 hz_ne2.1 hz_ne2.2
        have hz_ne1 : z ≠ L₁[lo]'(by omega) ∧ z ≠ L₁[hi]'hM.hhi :=
          ⟨fun h ↦ (notMem_of_mem_compOf hz_comp_t).2 (h ▸ hL1_sub _ (List.getElem_mem _)),
           fun h ↦ (notMem_of_mem_compOf hz_comp_t).2 (h ▸ hL1_sub _ (List.getElem_mem _))⟩
        exact hdisj_comp z hz_comp_t (hRstar_int z hz1 hz_ne1.1 hz_ne1.2)
  · constructor
    · by_contra hlt
      have := (hM.hmax t ht_notS j hi hj hM.hhi hja hhi_att (by omega) le_rfl).1
      omega
    · by_contra hgt
      have := hM.hlo; have := hM.hhi
      have := (hM.hmax t ht_notS lo j (by omega) hj hlo_att hja le_rfl (by omega)).2
      omega

/-- Every edge from `K \ {L₁[lo], L₁[hi]}` to `V \ K` goes from `K \ intervalSet` to
`p'.support`. In particular, no interior vertex of `L₁[lo..hi]` has any neighbor outside `K`. -/
lemma adj_compl_cluster_mem_p' {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hL2 : L₂ ≠ []) (hC_eq : C = L₁ ++ L₂)
    {u : V} {p' : G.Walk (L₂.head hL2) u}
    (hp'_disj_L1 : ∀ z ∈ p'.support, z ∉ L₁)
    {lo hi : ℕ} (hM : IsMaxSpan G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi)
    {t b : V}
    (htK : InCluster G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi hM.hlo hM.hhi t)
    (htx : t ≠ L₁[lo]'(by have := hM.hlo; have := hM.hhi; omega))
    (hty : t ≠ L₁[hi]'hM.hhi)
    (hb_notK : ¬ InCluster G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi hM.hlo hM.hhi b)
    (htb : G.Adj t b) :
    t ∉ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support} : Set V) ∧ b ∈ p'.support := by
  classical
  let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
  have hlo_lt : lo < L₁.length := by have := hM.hlo; have := hM.hhi; omega
  have hC_nd : C.Nodup := hCG.outer.cycle.1
  have hL12_nd := List.nodup_append.mp (hC_eq ▸ hC_nd)
  have hClen : C.length = L₁.length + L₂.length := by rw [hC_eq, List.length_append]
  have hC_L1 : ∀ (r : ℕ) (hr : r < L₁.length), C[r]'(by omega) = L₁[r]'hr := fun r hr ↦ by
    simp [hC_eq, List.getElem_append_left hr]
  have hL2_pos : 0 < L₂.length := List.length_pos_iff.mpr hL2
  have hCv1 : C[L₁.length]'(by omega) = L₂.head hL2 := by
    simp [hC_eq, List.getElem_append_right le_rfl, List.head_eq_getElem_zero hL2]
  have hxy : L₁[lo]'(by have := hM.hlo; have := hM.hhi; omega) ≠ L₁[hi]'hM.hhi := fun hEq ↦ by
    have hinj := List.nodup_iff_injective_getElem.mp hL12_nd.1
    have := congrArg Fin.val (hinj (a₁ := ⟨lo, by omega⟩) (a₂ := ⟨hi, hM.hhi⟩) hEq)
    simp at this; have := hM.hlo; omega
  rcases htK with ⟨j, hlj, hjh, hj, rfl⟩ | ⟨ht_notS, ht_cond⟩
  · exfalso
    have hlj' : lo < j := by
      by_contra h; have hEq : j = lo := by omega
      subst hEq; exact htx rfl
    have hjh' : j < hi := by
      by_contra h; have hEq : j = hi := by omega
      subst hEq; exact hty rfl
    by_cases hbS : b ∈ S₀
    · obtain ⟨wStar, -, hloStar, hhiStar⟩ := hM.hex
      obtain ⟨Rstar, -, -, hRstar_int, -⟩ := exists_path_through_comp hloStar hhiStar hxy
      rcases hbS with hbL1 | hbp'
      · obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hbL1
        have hr_out : r < lo ∨ hi < r := by
          by_contra h; push Not at h
          exact hb_notK (Or.inl ⟨r, h.1, h.2, hr, rfl⟩)
        let eWalk : G.Walk (L₁[j]'hj) (L₁[r]'hr) := Walk.cons htb Walk.nil
        rcases hr_out with hrl | hrh
        · have hcross := hCG.outer.exists_mem_support_of_alternating
            (i := r) (j := lo) (k := j) (l := hi) hrl hlj' hjh'
            (by have := hM.hhi; omega)
            (eWalk.reverse.copy (hC_L1 r hr).symm (hC_L1 j hj).symm)
            (Rstar.copy (hC_L1 lo (by omega)).symm (hC_L1 hi hM.hhi).symm)
          obtain ⟨z, hz1, hz2⟩ := hcross
          simp only [Walk.support_copy, Walk.support_reverse, List.mem_reverse, eWalk,
            Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hz1 hz2
          have hz_eq : z = L₁[lo]'(by omega) ∨ z = L₁[hi]'hM.hhi := by
            by_contra hne; push Not at hne
            have hzS : z ∈ S₀ := hz1.elim (fun h ↦ h ▸ Or.inl (List.getElem_mem hj))
              (fun h ↦ h ▸ Or.inl (List.getElem_mem hr))
            exact (notMem_of_mem_compOf (hRstar_int z hz2 hne.1 hne.2)).2 hzS
          have hinj := List.nodup_iff_injective_getElem.mp hL12_nd.1
          rcases hz1 with rfl | rfl <;> rcases hz_eq with h1 | h1
          · have := congrArg Fin.val (hinj (a₁ := ⟨j, hj⟩) (a₂ := ⟨lo, by omega⟩) h1)
            simp at this; omega
          · have := congrArg Fin.val (hinj (a₁ := ⟨j, hj⟩) (a₂ := ⟨hi, hM.hhi⟩) h1)
            simp at this; omega
          · have := congrArg Fin.val (hinj (a₁ := ⟨r, hr⟩) (a₂ := ⟨lo, by omega⟩) h1)
            simp at this; omega
          · have := congrArg Fin.val (hinj (a₁ := ⟨r, hr⟩) (a₂ := ⟨hi, hM.hhi⟩) h1)
            simp at this; omega
        · have hcross := hCG.outer.exists_mem_support_of_alternating
            (i := lo) (j := j) (k := hi) (l := r) hlj' hjh' hrh (by omega)
            (Rstar.copy (hC_L1 lo (by omega)).symm (hC_L1 hi hM.hhi).symm)
            (eWalk.copy (hC_L1 j hj).symm (hC_L1 r hr).symm)
          obtain ⟨z, hz1, hz2⟩ := hcross
          simp only [Walk.support_copy, eWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz1 hz2
          have hz_eq : z = L₁[lo]'(by omega) ∨ z = L₁[hi]'hM.hhi := by
            by_contra hne; push Not at hne
            have hzS : z ∈ S₀ := hz2.elim (fun h ↦ h ▸ Or.inl (List.getElem_mem hj))
              (fun h ↦ h ▸ Or.inl (List.getElem_mem hr))
            exact (notMem_of_mem_compOf (hRstar_int z hz1 hne.1 hne.2)).2 hzS
          have hinj := List.nodup_iff_injective_getElem.mp hL12_nd.1
          rcases hz2 with rfl | rfl <;> rcases hz_eq with h1 | h1
          · have := congrArg Fin.val (hinj (a₁ := ⟨j, hj⟩) (a₂ := ⟨lo, by omega⟩) h1)
            simp at this; omega
          · have := congrArg Fin.val (hinj (a₁ := ⟨j, hj⟩) (a₂ := ⟨hi, hM.hhi⟩) h1)
            simp at this; omega
          · have := congrArg Fin.val (hinj (a₁ := ⟨r, hr⟩) (a₂ := ⟨lo, by omega⟩) h1)
            simp at this; omega
          · have := congrArg Fin.val (hinj (a₁ := ⟨r, hr⟩) (a₂ := ⟨hi, hM.hhi⟩) h1)
            simp at this; omega
      · -- `b ∈ p'.support`: walk `L₁[j] - b` then along `p'` to `v₁`, crosses `Rstar`!
        let W : G.Walk (L₁[j]'hj) (L₂.head hL2) := Walk.cons htb (p'.takeUntil b hbp').reverse
        have hcross := hCG.outer.exists_mem_support_of_alternating
          (i := lo) (j := j) (k := hi) (l := L₁.length) hlj' hjh' hM.hhi (by omega)
          (Rstar.copy (hC_L1 lo (by omega)).symm (hC_L1 hi hM.hhi).symm)
          (W.copy (hC_L1 j hj).symm hCv1.symm)
        obtain ⟨z, hz1, hz2⟩ := hcross
        simp only [Walk.support_copy, W, Walk.support_cons, Walk.support_reverse, List.mem_cons,
          List.mem_reverse] at hz1 hz2
        have hzS : z ∈ S₀ := hz2.elim (fun h ↦ h ▸ Or.inl (List.getElem_mem hj))
          (fun h ↦ Or.inr (p'.support_takeUntil_subset_support hbp' h))
        have hz_eq : z = L₁[lo]'(by omega) ∨ z = L₁[hi]'hM.hhi := by
          by_contra hne; push Not at hne
          exact (notMem_of_mem_compOf (hRstar_int z hz1 hne.1 hne.2)).2 hzS
        rcases hz2 with rfl | hzp
        · have hinj := List.nodup_iff_injective_getElem.mp hL12_nd.1
          rcases hz_eq with h1 | h1
          · have := congrArg Fin.val (hinj (a₁ := ⟨j, hj⟩) (a₂ := ⟨lo, by omega⟩) h1)
            simp at this; omega
          · have := congrArg Fin.val (hinj (a₁ := ⟨j, hj⟩) (a₂ := ⟨hi, hM.hhi⟩) h1)
            simp at this; omega
        · have hzp' := p'.support_takeUntil_subset_support hbp' hzp
          rcases hz_eq with rfl | rfl
          · exact hp'_disj_L1 _ hzp' (List.getElem_mem _)
          · exact hp'_disj_L1 _ hzp' (List.getElem_mem _)
    · -- `b ∉ S₀`, adjacent to `L₁[j]` (`lo < j < hi`), so `b ∈ K`!
      exact hb_notK (Or.inr ⟨hbS, Or.inl ⟨L₁[j]'hj,
        ⟨Or.inl (List.getElem_mem hj), b, self_mem_compOf hbS, htb⟩,
        ⟨j, hlj', hjh', hj, rfl⟩⟩⟩)
  · refine ⟨ht_notS, ?_⟩
    by_cases hbS : b ∈ S₀
    · refine hbS.resolve_left fun hbL1 ↦ hb_notK (Or.inl ?_)
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hbL1
      have hja : L₁[j]'hj ∈ attachOf G S₀ t :=
        ⟨Or.inl (List.getElem_mem hj), t, self_mem_compOf ht_notS, htb.symm⟩
      have ⟨h1, h2⟩ := attach_L1_subset_interval_of_inCluster hCG hC_eq (fun _ h ↦ Or.inl h) hM
        ht_notS (Or.inr ⟨ht_notS, ht_cond⟩) hj hja
      exact ⟨j, h1, h2, hj, rfl⟩
    · exfalso
      have hbt : b ∈ compOf G S₀ t := mem_compOf_of_adj (self_mem_compOf ht_notS) htb hbS
      have hatt_eq : attachOf G S₀ b = attachOf G S₀ t := attachOf_eq_of_mem_compOf hbt
      exact hb_notK (Or.inr ⟨hbS, by rwa [hatt_eq]⟩)

/-- Every vertex outside `K(lo, hi)` reaches `v₁ = L₂.head` in `G` avoiding `K(lo, hi)`. -/
lemma reach_compl_cluster {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hL1 : L₁ ≠ []) (hL2 : L₂ ≠ []) (hC_eq : C = L₁ ++ L₂)
    {u : V} {p' : G.Walk (L₂.head hL2) u}
    (hp'_disj_L1 : ∀ z ∈ p'.support, z ∉ L₁) (hv2_mem : L₂.getLast hL2 ∈ p'.support)
    {lo hi : ℕ} (hM : IsMaxSpan G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi) :
    ∀ z : V, ¬ InCluster G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi hM.hlo hM.hhi z →
      ∃ q : G.Walk (L₂.head hL2) z, ∀ t ∈ q.support,
        ¬ InCluster G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi hM.hlo hM.hhi t := by
  classical
  let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
  let K : Set V := {t | InCluster G L₁ S₀ lo hi hM.hlo hM.hhi t}
  change ∀ z : V, z ∉ K → ∃ q : G.Walk (L₂.head hL2) z, ∀ t ∈ q.support, t ∉ K
  have hC_nd : C.Nodup := hCG.outer.cycle.1
  have hL12_nd := List.nodup_append.mp (hC_eq ▸ hC_nd)
  have hClen : C.length = L₁.length + L₂.length := by rw [hC_eq, List.length_append]
  have hL1_pos : 0 < L₁.length := List.length_pos_iff.mpr hL1
  have hL2_pos : 0 < L₂.length := List.length_pos_iff.mpr hL2
  have hC_L1 : ∀ (r : ℕ) (hr : r < L₁.length), C[r]'(by omega) = L₁[r]'hr := fun r hr ↦ by
    simp [hC_eq, List.getElem_append_left hr]
  have hC_L2 : ∀ (r : ℕ) (hr : r < L₂.length), C[L₁.length + r]'(by omega) = L₂[r]'hr :=
    fun r hr ↦ by simp [hC_eq, List.getElem_append_right (Nat.le_add_right _ _)]
  have hL1_adj : ∀ (i : ℕ) (hi1 : i + 1 < L₁.length), G.Adj (L₁[i]'(by omega)) (L₁[i + 1]'hi1) :=
    fun i hi1 ↦ by
      have h := hCG.outer.cycle.2.2 i (by omega)
      have hm : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt (by omega)
      simpa only [hm, hC_L1 i (by omega), hC_L1 (i + 1) hi1] using h
  have hv0_v1 : G.Adj (L₁[L₁.length - 1]'(by omega)) (L₂.head hL2) := by
    have h := hCG.outer.cycle.2.2 (L₁.length - 1) (by omega)
    have hm : (L₁.length - 1 + 1) % C.length = L₁.length := by
      rw [Nat.sub_add_cancel hL1_pos, Nat.mod_eq_of_lt (by omega)]
    have h2 : C[L₁.length]'(by omega) = L₂.head hL2 := by
      rw [List.head_eq_getElem_zero hL2]; simpa only [add_zero] using hC_L2 0 hL2_pos
    simpa only [hm, hC_L1 (L₁.length - 1) (by omega), h2] using h
  have hv2_v : G.Adj (L₂.getLast hL2) (L₁[0]'hL1_pos) := by
    have h := hCG.outer.cycle.2.2 (C.length - 1) (by omega)
    have hm : (C.length - 1 + 1) % C.length = 0 := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    have h1 : C[C.length - 1]'(by omega) = L₂.getLast hL2 := by
      rw [List.getLast_eq_getElem hL2]
      have hidx : C.length - 1 = L₁.length + (L₂.length - 1) := by omega
      simpa only [hidx] using hC_L2 (L₂.length - 1) (by omega)
    simpa only [hm, h1, hC_L1 0 hL1_pos] using h
  have hp'_notK : ∀ t ∈ p'.support, t ∉ K := fun t htp' htK ↦ by
    rcases htK with ⟨j, _, _, hj, rfl⟩ | ⟨ht_notS, -⟩
    · exact hp'_disj_L1 _ htp' (List.getElem_mem hj)
    · exact ht_notS (Or.inr htp')
  have hL1_out_notK : ∀ (j : ℕ) (hj : j < L₁.length), (j < lo ∨ hi < j) → L₁[j]'hj ∉ K :=
    fun j hj hne htK ↦ by
      rcases htK with ⟨r, hlr, hrh, hr, hEq⟩ | ⟨hnotS, -⟩
      · have hinj := List.nodup_iff_injective_getElem.mp hL12_nd.1
        have := congrArg Fin.val (hinj (a₁ := ⟨r, hr⟩) (a₂ := ⟨j, hj⟩) hEq)
        simp at this; omega
      · exact hnotS (Or.inl (List.getElem_mem hj))
  -- Reach any vertex in `S₀ \ K`.
  have hreach_S0 : ∀ a ∈ S₀, a ∉ K → ∃ q : G.Walk (L₂.head hL2) a, ∀ t ∈ q.support, t ∉ K := by
    intro a haS haK
    rcases haS with haL1 | hap'
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp haL1
      have hne : j < lo ∨ hi < j := by
        by_contra h; push Not at h; exact haK (Or.inl ⟨j, h.1, h.2, hj, rfl⟩)
      rcases hne with hlt | hgt
      · -- Walk `v₁ -> v₂` along `p'`, step `v₂ -> L₁[0]`, then `L₁[0..j]`.
        have hwalk0 : ∀ (r : ℕ) (hr : r < lo),
            ∃ g : G.Walk (L₁[0]'hL1_pos) (L₁[r]'(by have := hM.hlo; have := hM.hhi; omega)),
              ∀ t ∈ g.support, t ∉ K := by
          intro r hr
          induction r with
          | zero =>
            refine ⟨Walk.nil, fun t ht ↦ ?_⟩
            simp only [Walk.support_nil, List.mem_singleton] at ht
            exact ht ▸ hL1_out_notK 0 hL1_pos (Or.inl (by omega))
          | succ s ihs =>
            obtain ⟨g', hg'⟩ := ihs (by omega)
            refine ⟨g'.concat (hL1_adj s (by have := hM.hlo; have := hM.hhi; omega)), fun t ht ↦ ?_⟩
            simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at ht
            rcases ht with h1 | rfl
            · exact hg' t h1
            · exact hL1_out_notK (s + 1) (by have := hM.hlo; have := hM.hhi; omega) (Or.inl hr)
        obtain ⟨g, hg⟩ := hwalk0 j hlt
        refine ⟨(p'.takeUntil (L₂.getLast hL2) hv2_mem).append (Walk.cons hv2_v g), fun t ht ↦ ?_⟩
        rcases (Walk.mem_support_append_iff _ _).mp ht with h1 | h2
        · exact hp'_notK t (p'.support_takeUntil_subset_support hv2_mem h1)
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact hp'_notK _ hv2_mem
          · exact hg t h3
      · -- Walk `v₁ -> L₁[n-1] -> ... -> L₁[j]`.
        have hwalk1 : ∀ (d : ℕ) (hd : j + d < L₁.length),
            ∃ g : G.Walk (L₁[j + d]'hd) (L₁[j]'hj), ∀ t ∈ g.support, t ∉ K := by
          intro d
          induction d with
          | zero =>
            intro hd
            refine ⟨Walk.nil, fun t ht ↦ ?_⟩
            simp only [Walk.support_nil, List.mem_singleton] at ht
            exact ht ▸ hL1_out_notK j hj (Or.inr hgt)
          | succ s ihs =>
            intro hd
            obtain ⟨g', hg'⟩ := ihs (by omega)
            have hadj : G.Adj (L₁[j + s + 1]'hd) (L₁[j + s]'(by omega)) :=
              (hL1_adj (j + s) hd).symm
            refine ⟨Walk.cons hadj g', fun t ht ↦ ?_⟩
            rcases List.mem_cons.mp ht with rfl | h'
            · exact hL1_out_notK (j + s + 1) hd (Or.inr (by omega))
            · exact hg' t h'
        obtain ⟨g, hg⟩ := hwalk1 (L₁.length - 1 - j) (by omega)
        have hidx : L₁[j + (L₁.length - 1 - j)]'(by omega) = L₁[L₁.length - 1]'(by omega) := by
          congr 1; omega
        refine ⟨Walk.cons hv0_v1.symm (g.copy hidx rfl), fun t ht ↦ ?_⟩
        rcases List.mem_cons.mp ht with rfl | h'
        · exact hp'_notK _ p'.start_mem_support
        · rw [Walk.support_copy] at h'; exact hg t h'
    · exact ⟨p'.takeUntil a hap',
        fun t ht ↦ hp'_notK t (p'.support_takeUntil_subset_support hap' ht)⟩
  -- Now handle an arbitrary `z ∉ K`.
  intro z hzK
  by_cases hzS : z ∈ S₀
  · exact hreach_S0 z hzS hzK
  · -- `z ∉ S₀` and `z ∉ K`: `attachOf G S₀ z` must contain some `a ∈ S₀ \ K`!
    have hex_a : ∃ a ∈ attachOf G S₀ z, a ∉ K := by
      by_contra hno; push Not at hno
      -- Every `a ∈ attachOf G S₀ z` lies in `S₀ ∩ K = intervalSet L₁ lo hi`, and since `z ∉ K`,
      -- `a` cannot be in `intervalIntSet`, nor can BOTH `L₁[lo]` and `L₁[hi]` be in `attachOf`.
      have hall_xy : ∀ a ∈ attachOf G S₀ z,
          a = L₁[lo]'(by have := hM.hlo; have := hM.hhi; omega) ∨ a = L₁[hi]'hM.hhi := by
        intro a ha
        have haK := hno a ha
        rcases haK with ⟨r, hlr, hrh, hr, rfl⟩ | ⟨hnotS, -⟩
        · by_cases hrlo : r = lo
          · left; subst hrlo; rfl
          · by_cases hrhi : r = hi
            · right; subst hrhi; rfl
            · exfalso
              exact hzK (Or.inr ⟨hzS, Or.inl ⟨L₁[r]'hr, ha, ⟨r, by omega, by omega, hr, rfl⟩⟩⟩)
        · exact (hnotS ha.1).elim
      have hsingle : ∃ c : V, c ≠ z ∧ c ≠ L₂.head hL2 ∧ ∀ a ∈ attachOf G S₀ z, a = c := by
        by_cases hlo_m : L₁[lo]'(by have := hM.hlo; have := hM.hhi; omega) ∈ attachOf G S₀ z
        · have hhi_not : L₁[hi]'hM.hhi ∉ attachOf G S₀ z := fun hhi_m ↦
            hzK (Or.inr ⟨hzS, Or.inr ⟨hlo_m, hhi_m⟩⟩)
          refine ⟨L₁[lo]'(by have := hM.hlo; have := hM.hhi; omega),
            fun h ↦ hzS (h ▸ Or.inl (List.getElem_mem _)),
            fun h ↦ hL12_nd.2.2 _ (List.getElem_mem _) _ (List.head_mem hL2) h,
            fun a ha ↦ (hall_xy a ha).resolve_right (fun hEq ↦ hhi_not (hEq ▸ ha))⟩
        · refine ⟨L₁[hi]'hM.hhi,
            fun h ↦ hzS (h ▸ Or.inl (List.getElem_mem _)),
            fun h ↦ hL12_nd.2.2 _ (List.getElem_mem _) _ (List.head_mem hL2) h,
            fun a ha ↦ (hall_xy a ha).resolve_left (fun hEq ↦ hlo_m (hEq ▸ ha))⟩
      obtain ⟨c, hcz, hcv1, hall_c⟩ := hsingle
      obtain ⟨q, hqc⟩ := hCG.exists_walk_notMem hcz.symm hcv1.symm
      obtain ⟨a, haA, haq⟩ := exists_mem_attachOf_of_walk hzS (Or.inr p'.start_mem_support) q
      exact hqc (hall_c a haA ▸ haq)
    obtain ⟨a, ⟨haS, y, ⟨q_zy, hq_zy⟩, hay⟩, haK⟩ := hex_a
    obtain ⟨q_v1a, hq_v1a⟩ := hreach_S0 a haS haK
    refine ⟨q_v1a.append (Walk.cons hay q_zy.reverse), fun t ht ↦ ?_⟩
    rcases (Walk.mem_support_append_iff _ _).mp ht with h1 | h2
    · exact hq_v1a t h1
    · rcases List.mem_cons.mp h2 with rfl | h3
      · exact haK
      · rw [Walk.support_reverse, List.mem_reverse] at h3
        intro htK
        have ht_comp : t ∈ compOf G S₀ z :=
          ⟨q_zy.takeUntil t h3, fun s hs ↦ hq_zy s (q_zy.support_takeUntil_subset_support h3 hs)⟩
        have ht_notS : t ∉ S₀ := (notMem_of_mem_compOf ht_comp).2
        have ht_notI : t ∉ intervalSet L₁ lo hi := fun ⟨r, _, _, hr, hrt⟩ ↦
          ht_notS (Or.inl (hrt ▸ List.getElem_mem hr))
        obtain ⟨-, ht_cond⟩ := htK.resolve_left ht_notI
        have hatt_eq : attachOf G S₀ t = attachOf G S₀ z := attachOf_eq_of_mem_compOf ht_comp
        exact hzK (Or.inr ⟨hzS, by rwa [← hatt_eq]⟩)

/-- **Claim 1**: At most ONE component of `K(lo, hi) \ intervalSet` has an attachment on `p'`.
Proved via `IsPlanarDrawing.isThetaTriad_of_paths` and `IsThetaTriad.crosscut_trichotomy`. -/
theorem eq_compOf_of_attachP'_in_cluster {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hL2 : L₂ ≠ []) (hC_eq : C = L₁ ++ L₂)
    {u : V} {p' : G.Walk (L₂.head hL2) u}
    (hp'_disj_L1 : ∀ z ∈ p'.support, z ∉ L₁)
    {lo hi : ℕ} (hM : IsMaxSpan G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi)
    {t₁ t₂ : V}
    (ht₁_notS : t₁ ∉ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support} : Set V))
    (ht₂_notS : t₂ ∉ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support} : Set V))
    (ht₁K : InCluster G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi hM.hlo hM.hhi t₁)
    (ht₂K : InCluster G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi hM.hlo hM.hhi t₂)
    (hA2₁ : ∃ b₁ ∈ attachOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) t₁, b₁ ∈ p'.support)
    (hA2₂ : ∃ b₂ ∈ attachOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) t₂, b₂ ∈ p'.support) :
    t₂ ∈ compOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) t₁ := by
  classical
  let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
  have hC_nd : C.Nodup := hCG.outer.cycle.1
  have hL12_nd := List.nodup_append.mp (hC_eq ▸ hC_nd)
  have hClen : C.length = L₁.length + L₂.length := by rw [hC_eq, List.length_append]
  have hL2_pos : 0 < L₂.length := List.length_pos_iff.mpr hL2
  have hC_L1 : ∀ (r : ℕ) (hr : r < L₁.length), C[r]'(by omega) = L₁[r]'hr := fun r hr ↦ by
    simp [hC_eq, List.getElem_append_left hr]
  have hCv1 : C[L₁.length]'(by omega) = L₂.head hL2 := by
    simp [hC_eq, List.getElem_append_right le_rfl, List.head_eq_getElem_zero hL2]
  let x : V := L₁[lo]'(by have := hM.hlo; have := hM.hhi; omega)
  let y : V := L₁[hi]'hM.hhi
  have hxy : x ≠ y := fun hEq ↦ by
    have hinj := List.nodup_iff_injective_getElem.mp hL12_nd.1
    have := congrArg Fin.val (hinj (a₁ := ⟨lo, by have := hM.hlo; have := hM.hhi; omega⟩)
      (a₂ := ⟨hi, hM.hhi⟩) hEq)
    simp at this; have := hM.hlo; omega
  -- First, any component `t ∈ K \ S₀` with `A₂(t) ≠ ∅` that is distinct from `wStar` cannot hit
  -- `intervalIntSet`, so it must attach to BOTH `x` and `y`! And `wStar` itself attaches to `x, y`!
  have hboth_xy : ∀ t : V, t ∉ S₀ → InCluster G L₁ S₀ lo hi hM.hlo hM.hhi t →
      (∃ b ∈ attachOf G S₀ t, b ∈ p'.support) →
      x ∈ attachOf G S₀ t ∧ y ∈ attachOf G S₀ t := by
    intro t ht_notS htK ⟨b, ⟨_, y0, hy0, hby0⟩, hbp'⟩
    obtain ⟨wStar, -, hloStar, hhiStar⟩ := hM.hex
    by_cases hsame : t ∈ compOf G S₀ wStar
    · rw [attachOf_eq_of_mem_compOf hsame]; exact ⟨hloStar, hhiStar⟩
    · have ht_notI : t ∉ intervalSet L₁ lo hi := fun ⟨r, _, _, hr, hrt⟩ ↦
        ht_notS (Or.inl (hrt ▸ List.getElem_mem hr))
      obtain ⟨-, hcond⟩ := htK.resolve_left ht_notI
      refine hcond.resolve_left ?_
      rintro ⟨a, ⟨_, z0, hz0, haz0⟩, ⟨r, hlr, hrh, hr, rfl⟩⟩
      obtain ⟨Rstar, -, -, hRstar_int, -⟩ := exists_path_through_comp hloStar hhiStar hxy
      obtain ⟨q_zy, hq_zy⟩ := mem_compOf_trans (mem_compOf_symm hz0) hy0
      let W : G.Walk (L₁[r]'hr) (L₂.head hL2) :=
        Walk.cons haz0 ((q_zy.concat hby0.symm).append (p'.takeUntil b hbp').reverse)
      have hcross := hCG.outer.exists_mem_support_of_alternating
        (i := lo) (j := r) (k := hi) (l := L₁.length) hlr hrh hM.hhi (by omega)
        (Rstar.copy (hC_L1 lo (by omega)).symm (hC_L1 hi hM.hhi).symm)
        (W.copy (hC_L1 r hr).symm hCv1.symm)
      obtain ⟨z, hz1, hz2⟩ := hcross
      simp only [Walk.support_copy] at hz1 hz2
      have hzW : z = L₁[r]'hr ∨ z ∈ compOf G S₀ t ∨ z ∈ p'.support := by
        simp only [W, Walk.support_cons, List.mem_cons] at hz2
        rcases hz2 with rfl | h2
        · exact Or.inl rfl
        · rcases (Walk.mem_support_append_iff _ _).mp h2 with h3 | h4
          · simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at h3
            rcases h3 with hq | rfl
            · exact Or.inr (Or.inl (mem_compOf_trans hz0
                ⟨q_zy.takeUntil z hq, fun s hs ↦
                  hq_zy s (q_zy.support_takeUntil_subset_support hq hs)⟩))
            · exact Or.inr (Or.inr hbp')
          · rw [Walk.support_reverse, List.mem_reverse] at h4
            exact Or.inr (Or.inr (p'.support_takeUntil_subset_support hbp' h4))
      have hinj := List.nodup_iff_injective_getElem.mp hL12_nd.1
      rcases hzW with rfl | hzt | hzp'
      · have h1 : L₁[r]'hr = x ∨ L₁[r]'hr = y := by
          by_contra hne; push Not at hne
          exact (notMem_of_mem_compOf (hRstar_int _ hz1 hne.1 hne.2)).2
            (Or.inl (List.getElem_mem hr))
        rcases h1 with h1 | h1
        · have := congrArg Fin.val (hinj (a₁ := ⟨r, hr⟩) (a₂ := ⟨lo, by omega⟩) h1)
          simp at this; omega
        · have := congrArg Fin.val (hinj (a₁ := ⟨r, hr⟩) (a₂ := ⟨hi, hM.hhi⟩) h1)
          simp at this; omega
      · have hz_ne : z ≠ x ∧ z ≠ y :=
          ⟨fun h ↦ (notMem_of_mem_compOf hzt).2 (h ▸ Or.inl (List.getElem_mem _)),
           fun h ↦ (notMem_of_mem_compOf hzt).2 (h ▸ Or.inl (List.getElem_mem _))⟩
        exact hsame (mem_compOf_trans (hRstar_int z hz1 hz_ne.1 hz_ne.2) (mem_compOf_symm hzt))
      · have h1 : z = x ∨ z = y := by
          by_contra hne; push Not at hne
          exact (notMem_of_mem_compOf (hRstar_int z hz1 hne.1 hne.2)).2 (Or.inr hzp')
        rcases h1 with rfl | rfl
        · exact hp'_disj_L1 _ hzp' (List.getElem_mem _)
        · exact hp'_disj_L1 _ hzp' (List.getElem_mem _)
  -- Assume for contradiction `t₂ ∉ compOf G S₀ t₁` and apply `crosscut_trichotomy`.
  by_contra hne_comp
  have hdisj12 : ∀ z ∈ compOf G S₀ t₁, z ∉ compOf G S₀ t₂ := fun z hz1 hz2 ↦
    hne_comp (mem_compOf_trans hz1 (mem_compOf_symm hz2))
  obtain ⟨hx1, hy1⟩ := hboth_xy t₁ ht₁_notS ht₁K hA2₁
  obtain ⟨hx2, hy2⟩ := hboth_xy t₂ ht₂_notS ht₂K hA2₂
  obtain ⟨P₂, hP₂_path, hP₂_len, hP₂_int, ⟨m₁, hm₁_supp, hm₁x, hm₁y, hm₁_comp⟩⟩ :=
    exists_path_through_comp hx1 hy1 hxy
  obtain ⟨P₃, hP₃_path, hP₃_len, hP₃_int, ⟨m₂, hm₂_supp, hm₂x, hm₂y, hm₂_comp⟩⟩ :=
    exists_path_through_comp hx2 hy2 hxy
  -- Build `P₁ : G.Walk x y` along `L₁[lo..hi]`.
  let L_I : List V := (L₁.drop lo).take (hi - lo + 1)
  have hLI_len : L_I.length = hi - lo + 1 := by
    simp only [L_I, List.length_take, List.length_drop]; have := hM.hlo; have := hM.hhi; omega
  have hLI_ne : L_I ≠ [] := by intro h; rw [h] at hLI_len; simp at hLI_len
  have hLI_get : ∀ (k : ℕ) (hk : k < L_I.length),
      L_I[k]'hk = L₁[lo + k]'(by have := hM.hlo; have := hM.hhi; omega) := fun k hk ↦ by
    simp [L_I, List.getElem_take, List.getElem_drop]
  have hLI_nd : L_I.Nodup :=
    (hL12_nd.1.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)
  have hLI_chain : IsAdjChain G L_I := fun k hk ↦ by
    rw [hLI_get k (by omega), hLI_get (k + 1) hk]
    have hadj := hCG.outer.cycle.2.2 (lo + k) (by have := hM.hlo; have := hM.hhi; omega)
    have hm : (lo + k + 1) % C.length = lo + (k + 1) := by
      rw [Nat.mod_eq_of_lt (by have := hM.hlo; have := hM.hhi; omega)]; omega
    simpa only [hm, hC_L1 (lo + k) (by have := hM.hlo; have := hM.hhi; omega),
      hC_L1 (lo + (k + 1)) (by have := hM.hlo; have := hM.hhi; omega)] using hadj
  have hLI_head : L_I.head hLI_ne = x := by
    rw [List.head_eq_getElem_zero, hLI_get 0 (by omega)]; simp [x]
  have hLI_last : L_I.getLast hLI_ne = y := by
    rw [List.getLast_eq_getElem, hLI_get (L_I.length - 1) (by omega)]
    dsimp only [y]; congr 1; have := hM.hlo; omega
  let P₁ : G.Walk x y := (walkOfAdjChain L_I hLI_ne hLI_chain).copy hLI_head hLI_last
  have hP₁_path : P₁.IsPath := by
    rw [Walk.isPath_def, Walk.support_copy, walkOfAdjChain_support]; exact hLI_nd
  have hP₁_sub_L1 : ∀ z ∈ P₁.support, z ∈ L₁ := fun z hz ↦ by
    rw [Walk.support_copy, walkOfAdjChain_support] at hz
    exact List.mem_of_mem_drop (List.mem_of_mem_take hz)
  have hP₁_edges_C : ∀ e ∈ P₁.edges, e ∈ cycleEdgeSet C := fun e he ↦ by
    rw [Walk.edges_copy, mem_edges_walkOfAdjChain_iff] at he
    obtain ⟨k, hk, he_eq⟩ := he
    refine ⟨lo + k, by have := hM.hlo; have := hM.hhi; omega, ?_⟩
    have hm : (lo + k + 1) % C.length = lo + (k + 1) := by
      rw [Nat.mod_eq_of_lt (by have := hM.hlo; have := hM.hhi; omega)]; omega
    rw [he_eq, hLI_get k (by omega), hLI_get (k + 1) hk]
    simp only [hm, hC_L1 (lo + k) (by have := hM.hlo; have := hM.hhi; omega),
      hC_L1 (lo + (k + 1)) (by have := hM.hlo; have := hM.hhi; omega)]
  -- Pairwise internal vertex-disjointness & edge-disjointness of `(P₁, P₂, P₃)`.
  have hV12 : ∀ z ∈ P₁.support, z ∈ P₂.support → z = x ∨ z = y := fun z h1 h2 ↦ by
    by_contra hne; push Not at hne
    exact (notMem_of_mem_compOf (hP₂_int z h2 hne.1 hne.2)).2 (Or.inl (hP₁_sub_L1 z h1))
  have hV13 : ∀ z ∈ P₁.support, z ∈ P₃.support → z = x ∨ z = y := fun z h1 h3 ↦ by
    by_contra hne; push Not at hne
    exact (notMem_of_mem_compOf (hP₃_int z h3 hne.1 hne.2)).2 (Or.inl (hP₁_sub_L1 z h1))
  have hV23 : ∀ z ∈ P₂.support, z ∈ P₃.support → z = x ∨ z = y := fun z h2 h3 ↦ by
    by_contra hne; push Not at hne
    exact hdisj12 z (hP₂_int z h2 hne.1 hne.2) (hP₃_int z h3 hne.1 hne.2)
  have hnot_endpoints_of_len2 : ∀ {a b : V} {p : G.Walk a b}, a ≠ b → p.IsPath → 2 ≤ p.length →
      s(a, b) ∉ p.edges := by
    intro a b p hab hp h2 hmem
    cases p with
    | nil => simp at h2
    | @cons _ w0 _ haw0 q0 =>
      cases q0 with
      | nil => simp at h2
      | @cons _ w1 _ hw01 q1 =>
        have hnd := hp.support_nodup
        rw [Walk.edges_cons, List.mem_cons] at hmem
        rcases hmem with hEq | hmem'
        · rcases Sym2.eq_iff.mp hEq with ⟨_, hw0b⟩ | ⟨_, hba⟩
          · rw [Walk.support_cons, List.nodup_cons, Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.2.1 (hw0b ▸ q1.end_mem_support)
          · exact hab hba.symm
        · have ha_in := Walk.fst_mem_support_of_mem_edges _ hmem'
          rw [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 ha_in
  have hnot_xy_P2 : s(x, y) ∉ P₂.edges := hnot_endpoints_of_len2 hxy hP₂_path hP₂_len
  have hnot_xy_P3 : s(x, y) ∉ P₃.edges := hnot_endpoints_of_len2 hxy hP₃_path hP₃_len
  have hE12 : ∀ e ∈ P₁.edges, e ∉ P₂.edges := fun e h1 h2 ↦
    Sym2.ind (fun a b h1 h2 ↦ by
      have ha := hV12 a (P₁.fst_mem_support_of_mem_edges h1) (P₂.fst_mem_support_of_mem_edges h2)
      have hb := hV12 b (P₁.snd_mem_support_of_mem_edges h1) (P₂.snd_mem_support_of_mem_edges h2)
      have hab : a ≠ b := (P₁.adj_of_mem_edges h1).ne
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact hab rfl
      · exact hnot_xy_P2 h2
      · exact hnot_xy_P2 (by rwa [Sym2.eq_swap])
      · exact hab rfl) e h1 h2
  have hE13 : ∀ e ∈ P₁.edges, e ∉ P₃.edges := fun e h1 h3 ↦
    Sym2.ind (fun a b h1 h3 ↦ by
      have ha := hV13 a (P₁.fst_mem_support_of_mem_edges h1) (P₃.fst_mem_support_of_mem_edges h3)
      have hb := hV13 b (P₁.snd_mem_support_of_mem_edges h1) (P₃.snd_mem_support_of_mem_edges h3)
      have hab : a ≠ b := (P₁.adj_of_mem_edges h1).ne
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact hab rfl
      · exact hnot_xy_P3 h3
      · exact hnot_xy_P3 (by rwa [Sym2.eq_swap])
      · exact hab rfl) e h1 h3
  have hE23 : ∀ e ∈ P₂.edges, e ∉ P₃.edges := fun e h2 h3 ↦
    Sym2.ind (fun a b h2 h3 ↦ by
      have ha := hV23 a (P₂.fst_mem_support_of_mem_edges h2) (P₃.fst_mem_support_of_mem_edges h3)
      have hb := hV23 b (P₂.snd_mem_support_of_mem_edges h2) (P₃.snd_mem_support_of_mem_edges h3)
      have hab : a ≠ b := (P₂.adj_of_mem_edges h2).ne
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact hab rfl
      · exact hnot_xy_P2 h2
      · exact hnot_xy_P2 (by rwa [Sym2.eq_swap])
      · exact hab rfl) e h2 h3
  -- Build the planar theta triad `(walkPath P₁, walkPath P₂, walkPath P₃)` and apply trichotomy!
  have htriad := IsPlanarDrawing.isThetaTriad_of_paths hCG.outer.drawing hxy hP₁_path hP₂_path
    hP₃_path hV12 hV23 hV13 hE12 hE23 hE13
  -- Helper: any internal vertex `m` of a path `P : G.Walk x y` lies in `walkPath γ P '' Ioo 0 1`.
  have hmem_Ioo : ∀ {P : G.Walk x y} {m : V}, m ∈ P.support → m ≠ x → m ≠ y →
      ν m ∈ walkPath γ P '' Ioo (0 : I) 1 := by
    intro P m hm hmx hmy
    obtain ⟨s, hs⟩ := vertex_mem_range_walkPath hCG.outer.drawing P hm
    refine ⟨s, ?_, hs⟩
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) s.2 with rfl | rfl | hsIoo
    · rw [(walkPath γ P).source] at hs
      exact (hmx (hCG.outer.drawing.injective_vertex hs.symm)).elim
    · rw [(walkPath γ P).target] at hs
      exact (hmy (hCG.outer.drawing.injective_vertex hs.symm)).elim
    · exact hsIoo
  rcases htriad.crosscut_trichotomy with h2_in | h3_in | h1_in
  · -- `P₂ '' Ioo 0 1 ⊆ jordanInside (P₁ ∪ P₃)`: impossible since `m₁` reaches `v₁ ∈ C \ C₁₃`!
    obtain ⟨C₁₃, hC₁₃, hC₁₃_V, hC₁₃_E⟩ := IsSimpleCycle.of_two_paths hxy hP₁_path hP₃_path hV13 hE13
    have hcurve : cycleCurve ν γ C₁₃ = range (walkPath γ P₁) ∪ range (walkPath γ P₃) :=
      cycleCurve_eq_range_union hCG.outer.drawing hxy hC₁₃_E
    have hm₁_in : ν m₁ ∈ jordanInside (cycleCurve ν γ C₁₃) := by
      rw [hcurve]; exact mem_jordanInside_iff.mpr (h2_in (hmem_Ioo hm₁_supp hm₁x hm₁y))
    obtain ⟨b₁, ⟨-, y₁, hy₁, hb₁y₁⟩, hb₁p'⟩ := hA2₁
    obtain ⟨q, hq⟩ := mem_compOf_trans (mem_compOf_symm hy₁) hm₁_comp
    let W : G.Walk (L₂.head hL2) m₁ :=
      (p'.takeUntil b₁ hb₁p').append (Walk.cons hb₁y₁ q)
    have hv1_notC13 : L₂.head hL2 ∉ C₁₃ := fun hm ↦ by
      rcases (hC₁₃_V _).mp hm with h1 | h3
      · exact hL12_nd.2.2 _ (hP₁_sub_L1 _ h1) _ (List.head_mem hL2) rfl
      · have hv1_S0 : L₂.head hL2 ∈ S₀ := Or.inr p'.start_mem_support
        have hne : L₂.head hL2 ≠ x ∧ L₂.head hL2 ≠ y :=
          ⟨fun h ↦ hL12_nd.2.2 _ (List.getElem_mem _) _ (List.head_mem hL2) h.symm,
           fun h ↦ hL12_nd.2.2 _ (List.getElem_mem _) _ (List.head_mem hL2) h.symm⟩
        exact (notMem_of_mem_compOf (hP₃_int _ h3 hne.1 hne.2)).2 hv1_S0
    have hv1_out : ν (L₂.head hL2) ∈ jordanOutside (cycleCurve ν γ C₁₃) :=
      hCG.outer.mem_jordanOutside_of_mem_parentCycle_of_notMem hC₁₃
        (hC_eq ▸ List.mem_append_right L₁ (List.head_mem hL2)) hv1_notC13
    have hm₁_out : ν m₁ ∈ jordanOutside (cycleCurve ν γ C₁₃) := by
      refine IsPlanarDrawing.mem_jordanOutside_of_walk_avoiding hCG.outer.drawing hC₁₃ W hv1_out
        fun z hz hzC ↦ ?_
      have hz_or : z ∈ p'.support ∨ z ∈ compOf G S₀ t₁ := by
        rcases (Walk.mem_support_append_iff _ _).mp hz with h1 | h2
        · exact Or.inl (p'.support_takeUntil_subset_support hb₁p' h1)
        · rcases List.mem_cons.mp h2 with rfl | hq'
          · exact Or.inl hb₁p'
          · exact Or.inr (mem_compOf_trans hy₁ ⟨q.takeUntil z hq', fun s hs ↦
              hq s (q.support_takeUntil_subset_support hq' hs)⟩)
      rcases (hC₁₃_V z).mp hzC with hz1 | hz3
      · rcases hz_or with hzp' | hzc
        · exact hp'_disj_L1 z hzp' (hP₁_sub_L1 z hz1)
        · exact (notMem_of_mem_compOf hzc).2 (Or.inl (hP₁_sub_L1 z hz1))
      · rcases hz_or with hzp' | hzc
        · have hne : z ≠ x ∧ z ≠ y :=
            ⟨fun h ↦ hp'_disj_L1 z hzp' (h ▸ List.getElem_mem _),
             fun h ↦ hp'_disj_L1 z hzp' (h ▸ List.getElem_mem _)⟩
          exact (notMem_of_mem_compOf (hP₃_int z hz3 hne.1 hne.2)).2 (Or.inr hzp')
        · have hne : z ≠ x ∧ z ≠ y :=
            ⟨fun h ↦ (notMem_of_mem_compOf hzc).2 (h ▸ Or.inl (List.getElem_mem _)),
             fun h ↦ (notMem_of_mem_compOf hzc).2 (h ▸ Or.inl (List.getElem_mem _))⟩
          exact hdisj12 z hzc (hP₃_int z hz3 hne.1 hne.2)
    exact mem_jordanOutside_iff.mp hm₁_out (jordanInside_subset_filledHull _ hm₁_in)
  · -- `P₃ '' Ioo 0 1 ⊆ jordanInside (P₁ ∪ P₂)`: symmetric contradiction using `m₂` and `hA2₂`!
    obtain ⟨C₁₂, hC₁₂, hC₁₂_V, hC₁₂_E⟩ := IsSimpleCycle.of_two_paths hxy hP₁_path hP₂_path hV12 hE12
    have hcurve : cycleCurve ν γ C₁₂ = range (walkPath γ P₁) ∪ range (walkPath γ P₂) :=
      cycleCurve_eq_range_union hCG.outer.drawing hxy hC₁₂_E
    have hm₂_in : ν m₂ ∈ jordanInside (cycleCurve ν γ C₁₂) := by
      rw [hcurve]; exact mem_jordanInside_iff.mpr (h3_in (hmem_Ioo hm₂_supp hm₂x hm₂y))
    obtain ⟨b₂, ⟨-, y₂, hy₂, hb₂y₂⟩, hb₂p'⟩ := hA2₂
    obtain ⟨q, hq⟩ := mem_compOf_trans (mem_compOf_symm hy₂) hm₂_comp
    let W : G.Walk (L₂.head hL2) m₂ :=
      (p'.takeUntil b₂ hb₂p').append (Walk.cons hb₂y₂ q)
    have hv1_notC12 : L₂.head hL2 ∉ C₁₂ := fun hm ↦ by
      rcases (hC₁₂_V _).mp hm with h1 | h2
      · exact hL12_nd.2.2 _ (hP₁_sub_L1 _ h1) _ (List.head_mem hL2) rfl
      · have hne : L₂.head hL2 ≠ x ∧ L₂.head hL2 ≠ y :=
          ⟨fun h ↦ hL12_nd.2.2 _ (List.getElem_mem _) _ (List.head_mem hL2) h.symm,
           fun h ↦ hL12_nd.2.2 _ (List.getElem_mem _) _ (List.head_mem hL2) h.symm⟩
        exact (notMem_of_mem_compOf (hP₂_int _ h2 hne.1 hne.2)).2 (Or.inr p'.start_mem_support)
    have hv1_out : ν (L₂.head hL2) ∈ jordanOutside (cycleCurve ν γ C₁₂) :=
      hCG.outer.mem_jordanOutside_of_mem_parentCycle_of_notMem hC₁₂
        (hC_eq ▸ List.mem_append_right L₁ (List.head_mem hL2)) hv1_notC12
    have hm₂_out : ν m₂ ∈ jordanOutside (cycleCurve ν γ C₁₂) := by
      refine IsPlanarDrawing.mem_jordanOutside_of_walk_avoiding hCG.outer.drawing hC₁₂ W hv1_out
        fun z hz hzC ↦ ?_
      have hz_or : z ∈ p'.support ∨ z ∈ compOf G S₀ t₂ := by
        rcases (Walk.mem_support_append_iff _ _).mp hz with h1 | h2
        · exact Or.inl (p'.support_takeUntil_subset_support hb₂p' h1)
        · rcases List.mem_cons.mp h2 with rfl | hq'
          · exact Or.inl hb₂p'
          · exact Or.inr (mem_compOf_trans hy₂ ⟨q.takeUntil z hq', fun s hs ↦
              hq s (q.support_takeUntil_subset_support hq' hs)⟩)
      rcases (hC₁₂_V z).mp hzC with hz1 | hz2
      · rcases hz_or with hzp' | hzc
        · exact hp'_disj_L1 z hzp' (hP₁_sub_L1 z hz1)
        · exact (notMem_of_mem_compOf hzc).2 (Or.inl (hP₁_sub_L1 z hz1))
      · rcases hz_or with hzp' | hzc
        · have hne : z ≠ x ∧ z ≠ y :=
            ⟨fun h ↦ hp'_disj_L1 z hzp' (h ▸ List.getElem_mem _),
             fun h ↦ hp'_disj_L1 z hzp' (h ▸ List.getElem_mem _)⟩
          exact (notMem_of_mem_compOf (hP₂_int z hz2 hne.1 hne.2)).2 (Or.inr hzp')
        · have hne : z ≠ x ∧ z ≠ y :=
            ⟨fun h ↦ (notMem_of_mem_compOf hzc).2 (h ▸ Or.inl (List.getElem_mem _)),
             fun h ↦ (notMem_of_mem_compOf hzc).2 (h ▸ Or.inl (List.getElem_mem _))⟩
          exact hdisj12 z (hP₂_int z hz2 hne.1 hne.2) hzc
    exact mem_jordanOutside_iff.mp hm₂_out (jordanInside_subset_filledHull _ hm₂_in)
  · -- `P₁ '' Ioo 0 1 ⊆ jordanInside (P₂ ∪ P₃)`: impossible since `P₁ ⊆ cycleCurve C`!
    obtain ⟨C₂₃, hC₂₃, -, hC₂₃_E⟩ := IsSimpleCycle.of_two_paths hxy hP₂_path hP₃_path hV23 hE23
    have hcurve : cycleCurve ν γ C₂₃ = range (walkPath γ P₂) ∪ range (walkPath γ P₃) :=
      cycleCurve_eq_range_union hCG.outer.drawing hxy hC₂₃_E
    let mid : I := ⟨1 / 2, by norm_num⟩
    have hmid : mid ∈ Ioo (0 : I) 1 :=
      ⟨Subtype.mk_lt_mk.mpr (by norm_num), Subtype.mk_lt_mk.mpr (by norm_num)⟩
    have hmid_in : walkPath γ P₁ mid ∈ jordanInside (cycleCurve ν γ C₂₃) := by
      rw [hcurve]; exact mem_jordanInside_iff.mpr (h1_in ⟨mid, hmid, rfl⟩)
    have hmid_C : walkPath γ P₁ mid ∈ cycleCurve ν γ C := by
      have hm_rng : walkPath γ P₁ mid ∈ range (walkPath γ P₁) := mem_range_self mid
      rw [mem_range_walkPath_iff_edges hCG.outer.drawing] at hm_rng
      rcases hm_rng with hEq | ⟨a, b, hab, he, hz⟩
      · rw [hEq]
        exact hCG.outer.cycle.vertex_mem_cycleCurve
          (hC_eq ▸ List.mem_append_left L₂
            (List.getElem_mem (by have := hM.hlo; have := hM.hhi; omega)))
      · exact edge_range_subset_cycleCurve hab (hP₁_edges_C s(a, b) he) hz
    exact disjoint_left.mp (hCG.outer.disjoint_jordanInside_parentCycle hC₂₃) hmid_in hmid_C

end ClusterStruct

/-! ### 3. Induced-Block Connectivity, Effective Attachments, and Cluster Rerouting -/

section ClusterReroute

variable {V : Type*}

/-- Transfer `2`-vertex-connectivity from a block `B` of `G.induce U` to
`G.induce (Subtype.val '' B)`. -/
theorem isVertexConnected_two_induce_image_of_isBlock [Finite V] {G : SimpleGraph V} {U : Set V}
    {B : Set U} (hB : (G.induce U).IsBlock B) (h3 : 3 ≤ Nat.card (Subtype.val '' B : Set V)) :
    (G.induce (Subtype.val '' B : Set V)).IsVertexConnected 2 := by
  let D : Set V := Subtype.val '' B
  let f : B → D := fun x ↦ ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun a b h ↦ ?_, fun y ↦ ?_⟩
    · apply Subtype.ext; apply Subtype.ext
      exact congrArg (Subtype.val : D → V) h
    · obtain ⟨u, huB, huy⟩ := y.2
      exact ⟨⟨u, huB⟩, Subtype.ext huy⟩
  let e : B ≃ D := Equiv.ofBijective f hf_bij
  have he_adj : ∀ a b : B, ((G.induce U).induce B).Adj a b ↔ (G.induce D).Adj (e a) (e b) :=
    fun _ _ ↦ Iff.rfl
  have h3B : 3 ≤ Nat.card B := by rwa [Nat.card_congr e]
  have hB2 : ((G.induce U).induce B).IsVertexConnected 2 :=
    IsBlock.isVertexConnected_two_of_natCard hB h3B
  have hB_conn : ((G.induce U).induce B).Connected := (isVertexConnected_two_iff.mp hB2).2.1
  have hB_ncut : ∀ x : B, ¬ ((G.induce U).induce B).IsCutVertex x :=
    (isVertexConnected_two_iff.mp hB2).2.2
  -- Graph isomorphism `iso : ((G.induce U).induce B) ≃g (G.induce D)`.
  let iso : ((G.induce U).induce B) ≃g (G.induce D) := ⟨e, fun {a b} ↦ (he_adj a b).symm⟩
  have h3D : 3 ≤ Nat.card D := h3
  have : Nonempty D := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card D)).1
  refine isVertexConnected_two_of_natCard h3 ?_ ?_
  · refine SimpleGraph.Connected.mk (fun a b ↦ ?_)
    obtain ⟨q⟩ := hB_conn (iso.symm a) (iso.symm b)
    exact ⟨(q.map iso.toHom).copy (iso.apply_symm_apply a) (iso.apply_symm_apply b)⟩
  · intro d
    refine not_isCutVertex_of_forall_avoid fun a b had hbd ↦ ?_
    have hnot := hB_ncut (iso.symm d)
    rw [isCutVertex_iff_exists_forall_walk_mem_support] at hnot
    push Not at hnot
    have ha' : iso.symm a ≠ iso.symm d := fun h ↦ had (iso.symm.injective h)
    have hb' : iso.symm b ≠ iso.symm d := fun h ↦ hbd (iso.symm.injective h)
    obtain ⟨q, hqd⟩ := hnot (iso.symm a) (iso.symm b) ha' hb' (hB_conn _ _)
    refine ⟨(q.map iso.toHom).copy (iso.apply_symm_apply a) (iso.apply_symm_apply b), fun hd ↦ ?_⟩
    rw [Walk.support_copy, Walk.support_map, List.mem_map] at hd
    obtain ⟨t, ht, htd⟩ := hd
    exact hqd (by
      have : t = iso.symm d := iso.injective (htd.trans (iso.apply_symm_apply d).symm)
      exact this ▸ ht)

/-- **Claim 2**: Effective attachments on `pBot` are monotone with respect to order on `p'`:
if `w` precedes `z` on the simple path `p' : G.Walk v₁ u`, then any effective attachment `r_w` of
`w` (at index `i` on `pBot`) and any effective attachment `r_z` of `z` (at index `j` on `pBot`)
satisfy `j ≤ i`. -/
lemma effAtt_index_le_of_mem_p' [DecidableEq V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hL2 : L₂ ≠ []) (hC_eq : C = L₁ ++ L₂)
    {u : V} (huL2 : u ∈ L₂) (hu_ne_v1 : u ≠ L₂.head hL2)
    {p' : G.Walk (L₂.head hL2) u} (hp'_path : p'.IsPath)
    {lo hi : ℕ} (hlo : lo < hi) (hhi : hi < L₁.length)
    {K K' : Set V} {B_K : Set K} (hB_K : (G.induce K).IsBlock B_K)
    (hK'_eq : K' = Subtype.val '' B_K)
    (hK_disj_p' : ∀ t ∈ K, t ∉ p'.support)
    {pBot : G.Walk (L₁[lo]'(by omega)) (L₁[hi]'hhi)}
    (hpBot_path : pBot.IsPath) (hpBot_sub : ∀ t ∈ pBot.support, t ∈ K')
    {w z : V} (hw : w ∈ p'.support) (hz : z ∈ p'.support)
    (hwz_ord : p'.support.idxOf w < p'.support.idxOf z)
    {i j : ℕ} (hi_lt : i < pBot.support.length) (hj_lt : j < pBot.support.length)
    (hqw : ∃ q : G.Walk (pBot.support[i]'hi_lt) w,
      ∀ t ∈ q.support, t ≠ pBot.support[i]'hi_lt → t ≠ w → t ∈ K ∧ t ∉ K')
    (hqz : ∃ q : G.Walk (pBot.support[j]'hj_lt) z,
      ∀ t ∈ q.support, t ≠ pBot.support[j]'hj_lt → t ≠ z → t ∈ K ∧ t ∉ K') :
    j ≤ i := by
  classical
  by_contra hij
  have hlt : i < j := by omega
  obtain ⟨qw0, hqw0_int⟩ := hqw
  obtain ⟨qz0, hqz0_int⟩ := hqz
  let qw : G.Walk (pBot.support[i]'hi_lt) w := qw0.bypass
  let qz : G.Walk (pBot.support[j]'hj_lt) z := qz0.bypass
  have hqw_path : qw.IsPath := qw0.bypass_isPath
  have hqz_path : qz.IsPath := qz0.bypass_isPath
  have hqw_int : ∀ t ∈ qw.support, t ≠ pBot.support[i]'hi_lt → t ≠ w → t ∈ K ∧ t ∉ K' :=
    fun t ht h1 h2 ↦ hqw0_int t (qw0.support_bypass_subset_support ht) h1 h2
  have hqz_int : ∀ t ∈ qz.support, t ≠ pBot.support[j]'hj_lt → t ≠ z → t ∈ K ∧ t ∉ K' :=
    fun t ht h1 h2 ↦ hqz0_int t (qz0.support_bypass_subset_support ht) h1 h2
  have hClen : C.length = L₁.length + L₂.length := by rw [hC_eq, List.length_append]
  have hL2_pos : 0 < L₂.length := List.length_pos_iff.mpr hL2
  have hC_L1 : ∀ (r : ℕ) (hr : r < L₁.length), C[r]'(by omega) = L₁[r]'hr := fun r hr ↦ by
    simp [hC_eq, List.getElem_append_left hr]
  have hCv1 : C[L₁.length]'(by omega) = L₂.head hL2 := by
    simp [hC_eq, List.getElem_append_right le_rfl, List.head_eq_getElem_zero hL2]
  obtain ⟨idx_u, hidx_u_lt, hu_eq⟩ := List.mem_iff_getElem.mp huL2
  have hidx_u_pos : 0 < idx_u := by
    by_contra h0; have hz0 : idx_u = 0 := by omega
    subst hz0; exact hu_ne_v1 (hu_eq.symm.trans (List.head_eq_getElem_zero hL2).symm)
  have hCu : C[L₁.length + idx_u]'(by omega) = u := by
    simp [hC_eq, List.getElem_append_right (Nat.le_add_right _ _), hu_eq]
  let rw0 : V := pBot.support[i]'hi_lt
  let rz0 : V := pBot.support[j]'hj_lt
  have hrw_mem : rw0 ∈ pBot.support := List.getElem_mem hi_lt
  have hrz_mem : rz0 ∈ pBot.support := List.getElem_mem hj_lt
  have hrw_ne_rz : rw0 ≠ rz0 := fun hEq ↦ by
    have hinj := List.nodup_iff_injective_getElem.mp hpBot_path.support_nodup
    have := congrArg Fin.val (hinj (a₁ := ⟨i, hi_lt⟩) (a₂ := ⟨j, hj_lt⟩) hEq)
    simp at this; omega
  have hw_ne_z : w ≠ z := fun hEq ↦ by subst hEq; omega
  -- Construct `W₁ : G.Walk x v₁` and `W₂ : G.Walk y u`.
  let W₁ : G.Walk (L₁[lo]'(by omega)) (L₂.head hL2) :=
    ((pBot.takeUntil rw0 hrw_mem).append qw).append (p'.takeUntil w hw).reverse
  let W₂ : G.Walk (L₁[hi]'hhi) u :=
    (((pBot.dropUntil rz0 hrz_mem).reverse).append qz).append (p'.dropUntil z hz)
  have hcross := hCG.outer.exists_mem_support_of_alternating
    (i := lo) (j := hi) (k := L₁.length) (l := L₁.length + idx_u) hlo hhi (by omega)
    (by omega : L₁.length + idx_u < C.length)
    (W₁.copy (hC_L1 lo (by omega)).symm hCv1.symm)
    (W₂.copy (hC_L1 hi hhi).symm hCu.symm)
  obtain ⟨t, ht1, ht2⟩ := hcross
  simp only [Walk.support_copy] at ht1 ht2
  -- Helper: vertices of `pBot.takeUntil rw0` and `pBot.dropUntil rz0` are disjoint (since `i < j`).
  have hidx_take : ∀ {a b c d : V} {q : G.Walk a b} (hq : q.IsPath)
      (hc : c ∈ q.support) (hd : d ∈ (q.takeUntil c hc).support),
      q.support.idxOf d ≤ q.support.idxOf c := fun {a b c d} {q} hq hc hd ↦ by
    have hq_eq : q.support = (q.takeUntil c hc).support ++ (q.dropUntil c hc).support.tail := by
      rw [← Walk.support_append, q.take_spec hc]
    have hlast : (q.takeUntil c hc).support.getLast (Walk.support_ne_nil _) = c :=
      Walk.getLast_support _
    have hlen_pos : 0 < (q.takeUntil c hc).support.length :=
      List.length_pos_of_ne_nil (Walk.support_ne_nil _)
    have hget : (q.takeUntil c hc).support[(q.takeUntil c hc).support.length - 1]'(by omega) =
        c := by
      rw [← List.getLast_eq_getElem (Walk.support_ne_nil _), hlast]
    have hc_idx : q.support.idxOf c = (q.takeUntil c hc).support.length - 1 := by
      rw [hq_eq, List.idxOf_append_of_mem (Walk.end_mem_support _)]
      have h1 := List.Nodup.idxOf_getElem (hq.takeUntil hc).support_nodup
        ((q.takeUntil c hc).support.length - 1) (by omega)
      rwa [hget] at h1
    have hd_idx : q.support.idxOf d = (q.takeUntil c hc).support.idxOf d := by
      rw [hq_eq, List.idxOf_append_of_mem hd]
    rw [hd_idx, hc_idx]
    have := List.idxOf_lt_length_of_mem hd
    omega
  have hidx_drop : ∀ {a b c d : V} {q : G.Walk a b} (hq : q.IsPath)
      (hc : c ∈ q.support) (hd : d ∈ (q.dropUntil c hc).support),
      q.support.idxOf c ≤ q.support.idxOf d := fun {a b c d} {q} hq hc hd ↦ by
    by_contra hlt'
    have hd_all : d ∈ q.support := q.support_dropUntil_subset_support hc hd
    have hd_ne_c : d ≠ c := fun h ↦ by subst h; omega
    have hq_eq : q.support = (q.takeUntil c hc).support ++ (q.dropUntil c hc).support.tail := by
      rw [← Walk.support_append, q.take_spec hc]
    have hd_tail : d ∈ (q.dropUntil c hc).support.tail := by
      cases hs : (q.dropUntil c hc).support with
      | nil => exact (Walk.support_ne_nil _ hs).elim
      | cons h0 t0 =>
        have hh0 : h0 = c := by simpa [hs] using Walk.head_support (q.dropUntil c hc)
        rw [hs, List.mem_cons] at hd
        exact hd.resolve_left (hh0 ▸ hd_ne_c)
    have hd_not_take : d ∉ (q.takeUntil c hc).support := fun hd_t ↦
      notMem_dropUntil_of_mem_takeUntil hq hc hd_ne_c hd_t hd
    have hlen_pos : 0 < (q.takeUntil c hc).support.length :=
      List.length_pos_of_ne_nil (Walk.support_ne_nil _)
    have hlast : (q.takeUntil c hc).support.getLast (Walk.support_ne_nil _) = c :=
      Walk.getLast_support _
    have hget : (q.takeUntil c hc).support[(q.takeUntil c hc).support.length - 1]'(by omega) =
        c := by
      rw [← List.getLast_eq_getElem (Walk.support_ne_nil _), hlast]
    have hc_idx : q.support.idxOf c = (q.takeUntil c hc).support.length - 1 := by
      rw [hq_eq, List.idxOf_append_of_mem (Walk.end_mem_support _)]
      have h1 := List.Nodup.idxOf_getElem (hq.takeUntil hc).support_nodup
        ((q.takeUntil c hc).support.length - 1) (by omega)
      rwa [hget] at h1
    have hd_idx : q.support.idxOf d =
        (q.takeUntil c hc).support.length + (q.dropUntil c hc).support.tail.idxOf d := by
      rw [hq_eq, List.idxOf_append_of_notMem hd_not_take]
    omega
  -- Classify `t` in `W₁` and `W₂` into `{K', K \ K', p'}` (3 pairwise disjoint sets!).
  have hK'_sub_K : ∀ s ∈ K', s ∈ K := fun s hs ↦ by
    rw [hK'_eq] at hs; obtain ⟨u0, -, rfl⟩ := hs; exact u0.2
  have hsplit1 : t ∈ (pBot.takeUntil rw0 hrw_mem).support ∨
      (t ∈ qw.support ∧ t ∈ K ∧ t ∉ K') ∨ t ∈ (p'.takeUntil w hw).support := by
    rcases (Walk.mem_support_append_iff _ _).mp ht1 with h12 | h3
    · rcases (Walk.mem_support_append_iff _ _).mp h12 with h1 | h2
      · exact Or.inl h1
      · by_cases htrw : t = rw0
        · exact Or.inl (by rw [htrw]; exact (pBot.takeUntil rw0 hrw_mem).end_mem_support)
        · by_cases htw : t = w
          · exact Or.inr (Or.inr (by rw [htw]; exact (p'.takeUntil w hw).end_mem_support))
          · exact Or.inr (Or.inl ⟨h2, hqw_int t h2 htrw htw⟩)
    · rw [Walk.support_reverse, List.mem_reverse] at h3
      exact Or.inr (Or.inr h3)
  have hsplit2 : t ∈ (pBot.dropUntil rz0 hrz_mem).support ∨
      (t ∈ qz.support ∧ t ∈ K ∧ t ∉ K') ∨ t ∈ (p'.dropUntil z hz).support := by
    rcases (Walk.mem_support_append_iff _ _).mp ht2 with h12 | h3
    · rcases (Walk.mem_support_append_iff _ _).mp h12 with h1 | h2
      · rw [Walk.support_reverse, List.mem_reverse] at h1; exact Or.inl h1
      · by_cases htrz : t = rz0
        · exact Or.inl (by rw [htrz]; exact (pBot.dropUntil rz0 hrz_mem).start_mem_support)
        · by_cases htz : t = z
          · exact Or.inr (Or.inr (by rw [htz]; exact (p'.dropUntil z hz).start_mem_support))
          · exact Or.inr (Or.inl ⟨h2, hqz_int t h2 htrz htz⟩)
    · exact Or.inr (Or.inr h3)
  rcases hsplit1 with h1K' | ⟨h1q, h1K, h1notK'⟩ | h1p'
  · rcases hsplit2 with h2K' | ⟨-, -, h2notK'⟩ | h2p'
    · have hi1 := hidx_take hpBot_path hrw_mem h1K'
      have hj2 := hidx_drop hpBot_path hrz_mem h2K'
      have hirw : pBot.support.idxOf rw0 = i :=
        List.Nodup.idxOf_getElem hpBot_path.support_nodup i hi_lt
      have hjrz : pBot.support.idxOf rz0 = j :=
        List.Nodup.idxOf_getElem hpBot_path.support_nodup j hj_lt
      omega
    · exact h2notK' (hpBot_sub t (pBot.support_takeUntil_subset_support hrw_mem h1K'))
    · exact hK_disj_p' t
        (hK'_sub_K t (hpBot_sub t (pBot.support_takeUntil_subset_support hrw_mem h1K')))
        (p'.support_dropUntil_subset_support hz h2p')
  · rcases hsplit2 with h2K' | ⟨h2q, -, -⟩ | h2p'
    · exact h1notK' (hpBot_sub t (pBot.support_dropUntil_subset_support hrz_mem h2K'))
    · -- `t ∈ K \ K'` in both `qw` and `qz`: external path in `G.induce K` between `rw0, rz0`!
      have htw : t ≠ w := fun hEq ↦ hK_disj_p' t h1K (hEq ▸ hw)
      have htz : t ≠ z := fun hEq ↦ hK_disj_p' t h1K (hEq ▸ hz)
      have hw_not_take : w ∉ (qw.takeUntil t h1q).support := fun hmem ↦
        notMem_dropUntil_of_mem_takeUntil hqw_path h1q htw.symm hmem
          (qw.dropUntil t h1q).end_mem_support
      have hz_not_take : z ∉ (qz.takeUntil t h2q).support := fun hmem ↦
        notMem_dropUntil_of_mem_takeUntil hqz_path h2q htz.symm hmem
          (qz.dropUntil t h2q).end_mem_support
      let full : G.Walk rw0 rz0 := (qw.takeUntil t h1q).append (qz.takeUntil t h2q).reverse
      have hfull_int : ∀ s ∈ full.support, s ≠ rw0 → s ≠ rz0 → s ∈ K ∧ s ∉ K' :=
        fun s hs hsrw hsrz ↦ by
          rcases (Walk.mem_support_append_iff _ _).mp hs with h1 | h2
          · exact hqw_int s (qw.support_takeUntil_subset_support h1q h1) hsrw
              (fun hEq ↦ hw_not_take (hEq ▸ h1))
          · rw [Walk.support_reverse, List.mem_reverse] at h2
            exact hqz_int s (qz.support_takeUntil_subset_support h2q h2) hsrz
              (fun hEq ↦ hz_not_take (hEq ▸ h2))
      have hfull_K : ∀ s ∈ full.support, s ∈ K := fun s hs ↦ by
        by_cases h1 : s = rw0
        · exact h1 ▸ hK'_sub_K rw0 (hpBot_sub rw0 hrw_mem)
        · by_cases h2 : s = rz0
          · exact h2 ▸ hK'_sub_K rz0 (hpBot_sub rz0 hrz_mem)
          · exact (hfull_int s hs h1 h2).1
      let rwK : K := ⟨rw0, hK'_sub_K rw0 (hpBot_sub rw0 hrw_mem)⟩
      let rzK : K := ⟨rz0, hK'_sub_K rz0 (hpBot_sub rz0 hrz_mem)⟩
      have hrwB : rwK ∈ B_K := by
        have hmem := hpBot_sub rw0 hrw_mem
        rw [hK'_eq] at hmem
        obtain ⟨u0, hu0B, hu0eq⟩ := hmem
        exact (show rwK = u0 from Subtype.ext hu0eq.symm) ▸ hu0B
      have hrzB : rzK ∈ B_K := by
        have hmem := hpBot_sub rz0 hrz_mem
        rw [hK'_eq] at hmem
        obtain ⟨u0, hu0B, hu0eq⟩ := hmem
        exact (show rzK = u0 from Subtype.ext hu0eq.symm) ▸ hu0B
      let fullK : (G.induce K).Walk rwK rzK := full.induce K hfull_K
      let pK : (G.induce K).Walk rwK rzK := fullK.bypass
      have hpK_int : ∀ s ∈ pK.support, s ≠ rwK → s ≠ rzK → s ∉ B_K :=
        fun s hs h1 h2 hsB ↦ by
          have hs_full : s.1 ∈ full.support :=
            val_mem_support_of_induce (fullK.support_bypass_subset_support hs)
          have hne1 : s.1 ≠ rw0 := fun hEq ↦ h1 (Subtype.ext hEq)
          have hne2 : s.1 ≠ rz0 := fun hEq ↦ h2 (Subtype.ext hEq)
          exact (hfull_int s.1 hs_full hne1 hne2).2 (hK'_eq ▸ ⟨s, hsB, rfl⟩)
      have hpK_len2 : 2 ≤ pK.length := by
        have hlen_aux : ∀ {a b : K} (g : (G.induce K).Walk a b),
            a = rwK → b = rzK → (∀ e ∈ g.edges, e ∈ fullK.edges) → 2 ≤ g.length := by
          intro a b g ha hb hedges
          cases g with
          | nil => exact (hrw_ne_rz (congrArg Subtype.val (ha.symm.trans hb))).elim
          | @cons _ c _ hac r =>
            cases r with
            | nil =>
              have he_mem : s(rwK, rzK) ∈ fullK.edges := by
                subst ha; subst hb; exact hedges _ (by simp)
              have he_G : s(rw0, rz0) ∈ full.edges := by
                have hm : Sym2.map Subtype.val s(rwK, rzK) ∈
                    fullK.edges.map (Sym2.map Subtype.val) :=
                  List.mem_map.mpr ⟨s(rwK, rzK), he_mem, rfl⟩
                have hmap : ∀ {u0 v0 : V} (g0 : G.Walk u0 v0) (hg0 : ∀ s ∈ g0.support, s ∈ K),
                    (g0.induce K hg0).edges.map (Sym2.map Subtype.val) = g0.edges := by
                  intro u0 v0 g0
                  induction g0 with
                  | nil => intro _; rfl
                  | cons _ _ ih => intro hg0; simp [ih]
                rwa [hmap full hfull_K] at hm
              rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse] at he_G
              rcases he_G with h1 | h2
              · have hrz_in : rz0 ∈ (qw.takeUntil t h1q).support :=
                  Walk.snd_mem_support_of_mem_edges _ h1
                have hrz_not : rz0 ∉ K' :=
                  (hqw_int rz0 (qw.support_takeUntil_subset_support h1q hrz_in) hrw_ne_rz.symm
                    (fun hEq ↦ hw_not_take (hEq ▸ hrz_in))).2
                exact (hrz_not (hpBot_sub rz0 hrz_mem)).elim
              · have hrw_in : rw0 ∈ (qz.takeUntil t h2q).support :=
                  Walk.fst_mem_support_of_mem_edges _ h2
                have hrw_not : rw0 ∉ K' :=
                  (hqz_int rw0 (qz.support_takeUntil_subset_support h2q hrw_in) hrw_ne_rz
                    (fun hEq ↦ hz_not_take (hEq ▸ hrw_in))).2
                exact (hrw_not (hpBot_sub rw0 hrw_mem)).elim
            | cons _ _ => simp
        exact hlen_aux pK rfl rfl (fun _ he ↦ fullK.edges_bypass_subset_edges he)
      exact PaperLib.SimpleGraph.no_external_path_of_isBlock hB_K hrwB hrzB pK fullK.bypass_isPath
        hpK_len2 hpK_int
    · exact hK_disj_p' t h1K (p'.support_dropUntil_subset_support hz h2p')
  · rcases hsplit2 with h2K' | ⟨-, h2K, -⟩ | h2p'
    · exact hK_disj_p' t
        (hK'_sub_K t (hpBot_sub t (pBot.support_dropUntil_subset_support hrz_mem h2K')))
        (p'.support_takeUntil_subset_support hw h1p')
    · exact hK_disj_p' t h2K (p'.support_takeUntil_subset_support hw h1p')
    · have hi1 := hidx_take hp'_path hw h1p'
      have hj2 := hidx_drop hp'_path hz h2p'
      omega

end ClusterReroute

end PaperLib.PlanarHamiltonian
