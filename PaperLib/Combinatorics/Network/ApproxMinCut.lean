/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Network.GlobalMinCut
public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.Graph.Connectivity.Menger.CutValue

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Approximate Global Minimum Cuts, Karger's Cut-Counting Bound, and Multigraph Edge Connectivity

This module develops bounded and approximate global minimum cuts for symmetric set functions and
undirected pair-cut capacities, proves Karger's deterministic contraction double-counting bound on
the number of bounded global cuts, transfers the bound to weighted multigraphs, and bridges
multigraph global edge connectivity with unit-capacity global minimum cuts.

## Main declarations

* `TauCeti.boundedGlobalCuts`, `TauCeti.boundedGlobalCuts_def`,
  `TauCeti.mem_boundedGlobalCuts_iff`, `TauCeti.boundedGlobalCuts_mono`,
  `TauCeti.mem_boundedGlobalCuts_compl_iff`, `TauCeti.boundedGlobalCuts_compl`,
  `TauCeti.card_boundedGlobalCuts_le_two_pow_sub_two`:
  the finset of global cuts bounded by a threshold `B` and its basic API.
* `TauCeti.IsApproxGlobalMinCut`, `TauCeti.isApproxGlobalMinCut_def`,
  `TauCeti.isApproxGlobalMinCut_iff`, `TauCeti.approxGlobalMinCuts`,
  `TauCeti.approxGlobalMinCuts_def`, `TauCeti.mem_approxGlobalMinCuts_iff`,
  `TauCeti.mem_approxGlobalMinCuts_iff_isApproxGlobalMinCut`:
  `α`-approximate global minimum cuts and their finset.
* `TauCeti.totalNonDiagPairWeight`, `TauCeti.totalNonDiagPairWeight_def`,
  `TauCeti.sum_pairCutCapacity_singleton`,
  `TauCeti.card_nsmul_globalMinimumValue_pairCutCapacity_le`,
  `TauCeti.globalMinimumValue_pairCutCapacity_le_contractPairWeight`:
  handshaking identity, minimum-cut vs total-weight inequality, and contraction monotonicity.
* `TauCeti.card_boundedGlobalCuts_pairCutCapacity_le_choose`,
  `TauCeti.card_boundedGlobalCuts_pairCutCapacity_le_pow`,
  `TauCeti.card_boundedGlobalCuts_pairCutCapacity_real_le`,
  `TauCeti.card_approxGlobalMinCuts_le_pow`:
  Karger's deterministic cut-counting theorems for pair-cut capacities over ordered rings and `ℝ`.
* `Graph.card_boundedGlobalCuts_edgeCutCapacity_le_choose`,
  `Graph.card_boundedGlobalCuts_edgeCutCapacity_le_pow`,
  `Graph.card_boundedGlobalCuts_edgeCutCapacity_real_le`:
  weighted multigraph cut-counting bounds via parallel-edge aggregation.
* `Graph.isEdgeConnected_iff_le_globalMinimumValue`,
  `Graph.edgeConnectivity_eq_globalMinimumValue`,
  `Graph.isEdgeConnected_iff_forall_globalCut`,
  `Graph.isEdgeConnected_deleteEdges_iff_forall_globalCut`:
  global edge connectivity characterized via global minimum cuts and edge deletions.
* `TauCeti.exists_isApproxGlobalMinCut_and_not_fin_three`,
  `TauCeti.card_boundedGlobalCuts_zero_fin_five_gt`,
  `Graph.isEdgeConnected_two_complete_fin_three`,
  `Graph.not_isEdgeConnected_three_complete_fin_three`,
  `Graph.not_isEdgeConnected_two_deleteEdge_complete_fin_three`:
  nontrivial positive, negative, and hypothesis-sharpness witnesses.

## References

* Sharat Ibrahimpur, László A. Végh, *An O(log n)-Approximation Algorithm for (p,q)-Flexible
  Graph Connectivity via Independent Rounding*, arXiv:2501.12549 (2025) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Finset

namespace TauCeti

/-! ### 1. Bounded and Approximate Global Minimum Cuts -/

section BoundedCuts
variable {V K : Type*}

/-- The finset of global cuts of `V` whose `f`-value is at most `B`. -/
noncomputable def boundedGlobalCuts [Fintype V] [LE K] (f : Finset V → K) (B : K) :
    Finset (Finset V) :=
  let _ := Classical.decPred fun S : Finset V ↦ IsGlobalCut S ∧ f S ≤ B
  Finset.univ.filter fun S ↦ IsGlobalCut S ∧ f S ≤ B

/-- Defining filter formula for `TauCeti.boundedGlobalCuts`. -/
theorem boundedGlobalCuts_def [Fintype V] [LE K] (f : Finset V → K) (B : K)
    [DecidablePred fun S : Finset V ↦ IsGlobalCut S ∧ f S ≤ B] :
    boundedGlobalCuts f B = Finset.univ.filter fun S ↦ IsGlobalCut S ∧ f S ≤ B := by
  ext S; simp [boundedGlobalCuts]

/-- Membership characterization for `TauCeti.boundedGlobalCuts`. -/
@[simp, grind =]
theorem mem_boundedGlobalCuts_iff [Fintype V] [LE K] {f : Finset V → K} {B : K} {S : Finset V} :
    S ∈ boundedGlobalCuts f B ↔ IsGlobalCut S ∧ f S ≤ B := by
  classical simp [boundedGlobalCuts_def]

/-- `TauCeti.boundedGlobalCuts` is monotone in the upper bound `B`. -/
theorem boundedGlobalCuts_mono [Fintype V] [Preorder K] {f : Finset V → K} {B₁ B₂ : K}
    (hB : B₁ ≤ B₂) : boundedGlobalCuts f B₁ ⊆ boundedGlobalCuts f B₂ :=
  fun _ hS ↦ let ⟨hcut, hle⟩ := mem_boundedGlobalCuts_iff.mp hS
    mem_boundedGlobalCuts_iff.mpr ⟨hcut, hle.trans hB⟩

/-- For a symmetric set function, `Sᶜ` lies in `boundedGlobalCuts f B` iff `S` does. -/
theorem mem_boundedGlobalCuts_compl_iff [Fintype V] [DecidableEq V] [LE K] {f : Finset V → K}
    (hf : ∀ S : Finset V, f Sᶜ = f S) {B : K} {S : Finset V} :
    Sᶜ ∈ boundedGlobalCuts f B ↔ S ∈ boundedGlobalCuts f B := by
  simp only [mem_boundedGlobalCuts_iff, isGlobalCut_compl_iff, hf]

/-- For a symmetric set function, `boundedGlobalCuts f B` is invariant under complementation. -/
theorem boundedGlobalCuts_compl [Fintype V] [DecidableEq V] [LE K] {f : Finset V → K}
    (hf : ∀ S : Finset V, f Sᶜ = f S) (B : K) :
    (boundedGlobalCuts f B).image compl = boundedGlobalCuts f B := by
  ext S; simp only [mem_image]
  exact ⟨fun ⟨_, hT, hEq⟩ ↦ hEq ▸ (mem_boundedGlobalCuts_compl_iff hf).mpr hT,
    fun hS ↦ ⟨Sᶜ, (mem_boundedGlobalCuts_compl_iff hf).mpr hS, compl_compl S⟩⟩

/-- Every family of bounded global cuts on a finite type has cardinality at most `2 ^ |V| - 2`. -/
theorem card_boundedGlobalCuts_le_two_pow_sub_two [Fintype V] [LE K]
    (f : Finset V → K) (B : K) : (boundedGlobalCuts f B).card ≤ 2 ^ Fintype.card V - 2 := by
  classical
  by_cases hne : Nonempty V
  · have hsub :
        boundedGlobalCuts f B ⊆ (Finset.univ.erase (∅ : Finset V)).erase Finset.univ := by
      intro S hS
      obtain ⟨hSne, hSu⟩ := isGlobalCut_iff_nonempty_and_ne_univ.mp
        (mem_boundedGlobalCuts_iff.mp hS).1
      exact mem_erase.mpr ⟨hSu, mem_erase.mpr ⟨hSne.ne_empty, mem_univ S⟩⟩
    have huniv_ne : (Finset.univ : Finset V) ≠ ∅ := Finset.univ_nonempty.ne_empty
    refine (card_le_card hsub).trans_eq ?_
    rw [card_erase_of_mem (mem_erase.mpr ⟨huniv_ne, mem_univ _⟩),
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_finset, Nat.sub_sub]
  · have _ : IsEmpty V := not_nonempty_iff.mp hne
    have hempty : boundedGlobalCuts f B = ∅ := by
      ext S; simp only [mem_boundedGlobalCuts_iff, notMem_empty, iff_false, not_and]
      exact fun hcut _ ↦ IsEmpty.false hcut.1.choose
    simp [hempty]

/-- A global cut `S` is an `α`-approximate global minimum cut for `f` if
`f S ≤ α * globalMinimumValue f`. -/
def IsApproxGlobalMinCut [Finite V] [Nontrivial V] [LinearOrder K] [Mul K]
    (f : Finset V → K) (α : K) (S : Finset V) : Prop :=
  IsGlobalCut S ∧ f S ≤ α * globalMinimumValue f

/-- Definitional equality for `TauCeti.IsApproxGlobalMinCut`. -/
theorem isApproxGlobalMinCut_def [Finite V] [Nontrivial V] [LinearOrder K] [Mul K]
    (f : Finset V → K) (α : K) (S : Finset V) :
    IsApproxGlobalMinCut f α S = (IsGlobalCut S ∧ f S ≤ α * globalMinimumValue f) := rfl

/-- Characterization of `TauCeti.IsApproxGlobalMinCut`. -/
@[simp, grind =]
theorem isApproxGlobalMinCut_iff [Finite V] [Nontrivial V] [LinearOrder K] [Mul K]
    {f : Finset V → K} {α : K} {S : Finset V} :
    IsApproxGlobalMinCut f α S ↔ IsGlobalCut S ∧ f S ≤ α * globalMinimumValue f := Iff.rfl

/-- The finset of `α`-approximate global minimum cuts of `f`. -/
noncomputable def approxGlobalMinCuts [Fintype V] [Nontrivial V] [LinearOrder K] [Mul K]
    (f : Finset V → K) (α : K) : Finset (Finset V) :=
  boundedGlobalCuts f (α * globalMinimumValue f)

/-- Definitional equality relating `approxGlobalMinCuts` to `boundedGlobalCuts`. -/
theorem approxGlobalMinCuts_def [Fintype V] [Nontrivial V] [LinearOrder K] [Mul K]
    (f : Finset V → K) (α : K) :
    approxGlobalMinCuts f α = boundedGlobalCuts f (α * globalMinimumValue f) := rfl

/-- Membership characterization of `TauCeti.approxGlobalMinCuts`. -/
@[simp, grind =]
theorem mem_approxGlobalMinCuts_iff [Fintype V] [Nontrivial V] [LinearOrder K] [Mul K]
    {f : Finset V → K} {α : K} {S : Finset V} :
    S ∈ approxGlobalMinCuts f α ↔ IsGlobalCut S ∧ f S ≤ α * globalMinimumValue f := by
  simp [approxGlobalMinCuts_def]

/-- Equivalence between membership in `approxGlobalMinCuts` and `IsApproxGlobalMinCut`. -/
theorem mem_approxGlobalMinCuts_iff_isApproxGlobalMinCut [Fintype V] [Nontrivial V]
    [LinearOrder K] [Mul K] {f : Finset V → K} {α : K} {S : Finset V} :
    S ∈ approxGlobalMinCuts f α ↔ IsApproxGlobalMinCut f α S := by simp

end BoundedCuts

/-! ### 2. Handshaking Identity, Contraction Monotonicity, and Karger's Cut-Counting Theorem -/

section HandshakingAndContraction
variable {V K : Type*}

/-- Total weight of all non-diagonal unordered vertex pairs. -/
noncomputable def totalNonDiagPairWeight [Fintype V] [AddCommMonoid K] (c : Sym2 V → K) : K :=
  let _ := Classical.decPred fun p : Sym2 V ↦ ¬p.IsDiag
  ∑ p : Sym2 V, if ¬p.IsDiag then c p else 0

/-- Defining finite-sum formula for `TauCeti.totalNonDiagPairWeight`. -/
theorem totalNonDiagPairWeight_def [Fintype V] [AddCommMonoid K] (c : Sym2 V → K)
    [DecidablePred fun p : Sym2 V ↦ ¬p.IsDiag] :
    totalNonDiagPairWeight c = ∑ p : Sym2 V, if ¬p.IsDiag then c p else 0 := by
  classical
  refine sum_congr rfl fun p _ ↦ ?_
  by_cases hp : ¬p.IsDiag <;> simp [hp]

/-- Handshaking identity: summing singleton pair-cut capacities over all vertices equals twice the
total non-diagonal pair weight. -/
theorem sum_pairCutCapacity_singleton [Fintype V] [AddCommMonoid K] (c : Sym2 V → K) :
    ∑ v : V, pairCutCapacity c {v} = 2 • totalNonDiagPairWeight c := by
  classical
  simp_rw [pairCutCapacity_def, totalNonDiagPairWeight_def]
  rw [two_nsmul, ← Finset.sum_add_distrib, Finset.sum_comm]
  refine sum_congr rfl fun p _ ↦ ?_
  induction p using Sym2.inductionOn with | _ x y =>
    by_cases hxy : x = y
    · subst hxy; simp
    · have hcr : ∀ v : V, s(x, y).Crosses (({v} : Finset V) : Set V) ↔ v = x ∨ v = y :=
          fun v ↦ by
        simp only [Sym2.crosses_mk_iff, coe_singleton, Set.mem_singleton_iff]
        exact ⟨by rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp,
          by rintro (rfl | rfl); exacts [Or.inl ⟨rfl, Ne.symm hxy⟩, Or.inr ⟨rfl, hxy⟩]⟩
      simp only [hcr, show ¬s(x, y).IsDiag by simpa using hxy]
      calc (∑ v : V, if v = x ∨ v = y then c s(x, y) else 0)
          = ∑ v ∈ ({x, y} : Finset V), c s(x, y) := by
            rw [← Finset.sum_filter]; exact sum_congr (by ext v; simp) fun _ _ ↦ rfl
        _ = c s(x, y) + c s(x, y) := sum_pair hxy

/-- Global minimum pair-cut capacity times `|V|` is at most twice the total non-diagonal weight. -/
theorem card_nsmul_globalMinimumValue_pairCutCapacity_le [Fintype V] [Nontrivial V]
    [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K] (c : Sym2 V → K) :
    Fintype.card V • globalMinimumValue (pairCutCapacity c) ≤
      2 • totalNonDiagPairWeight c := by
  rw [← sum_pairCutCapacity_singleton c]
  calc Fintype.card V • globalMinimumValue (pairCutCapacity c)
      = ∑ _v : V, globalMinimumValue (pairCutCapacity c) := by
        rw [Finset.sum_const, Finset.card_univ]
    _ ≤ ∑ v : V, pairCutCapacity c {v} := Finset.sum_le_sum fun v _ ↦
        let ⟨w, hw⟩ := exists_ne v
        globalMinimumValue_le (pairCutCapacity c)
          ⟨⟨v, mem_singleton_self v⟩, w, by simpa using hw⟩

/-- Contracting a pair of distinct vertices cannot decrease the global minimum pair-cut value. -/
theorem globalMinimumValue_pairCutCapacity_le_contractPairWeight [Fintype V] [DecidableEq V]
    [Nontrivial V] [AddCommMonoid K] [LinearOrder K]
    {s t : V} (hst : s ≠ t) [Nontrivial {v : V // v ≠ t}] (c : Sym2 V → K) :
    globalMinimumValue (pairCutCapacity c) ≤
      globalMinimumValue (pairCutCapacity (contractPairWeight hst c)) := by
  obtain ⟨U, hU⟩ := exists_isGlobalMinimum (pairCutCapacity (contractPairWeight hst c))
  rw [← ((isGlobalMinimum_iff_value_eq _).mp hU).2, pairCutCapacity_contractPairWeight]
  exact globalMinimumValue_le (pairCutCapacity c) ((isGlobalCut_expandContracted_iff hst).mpr hU.1)

private theorem contractPairWeight_nonneg_of_not_isDiag [DecidableEq V] [AddCommMonoid K]
    [Preorder K] [IsOrderedAddMonoid K] {s t : V} (hst : s ≠ t) {c : Sym2 V → K}
    (hc : ∀ p : Sym2 V, ¬p.IsDiag → 0 ≤ c p) :
    ∀ q : Sym2 {v : V // v ≠ t}, ¬q.IsDiag → 0 ≤ contractPairWeight hst c q := by
  intro q hq
  induction q using Sym2.inductionOn with | _ x y =>
    have hxy : x ≠ y := by simpa using hq
    by_cases hx : x = ⟨s, hst⟩
    · subst hx
      rw [contractPairWeight_left_of_ne hst c hxy.symm]
      exact add_nonneg (hc s(s, y.val) (by simpa using fun h ↦ hxy (Subtype.ext h)))
        (hc s(t, y.val) (by simpa using y.property.symm))
    · by_cases hy : y = ⟨s, hst⟩
      · subst hy
        rw [contractPairWeight_right_of_ne hst c hx]
        exact add_nonneg (hc s(s, x.val) (by simpa using fun h ↦ hx (Subtype.ext h.symm)))
          (hc s(t, x.val) (by simpa using x.property.symm))
      · rw [contractPairWeight_of_ne hst c hxy hx hy]
        exact hc s(x.val, y.val) (by simpa using Subtype.coe_ne_coe.mpr hxy)

private theorem card_filter_not_crosses_eq_contracted [Fintype V] [DecidableEq V]
    [AddCommMonoid K] [LE K] {s t : V} (hst : s ≠ t) (c : Sym2 V → K) (B : K)
    [DecidablePred fun S : Finset V ↦ ¬s(s, t).Crosses (S : Set V)] :
    ((boundedGlobalCuts (pairCutCapacity c) B).filter
        fun S : Finset V ↦ ¬s(s, t).Crosses (S : Set V)).card =
      (boundedGlobalCuts (pairCutCapacity (contractPairWeight hst c)) B).card := by
  symm
  refine Finset.card_bij (fun U _ ↦ expandContracted hst U) ?_
    (fun _ _ _ _ hEq ↦ (expandContracted_inj hst).mp hEq) ?_
  · intro U hU
    obtain ⟨hUcut, hUle⟩ := mem_boundedGlobalCuts_iff.mp hU
    rw [mem_filter, mem_boundedGlobalCuts_iff]
    refine ⟨⟨(isGlobalCut_expandContracted_iff hst).mpr hUcut,
      by rwa [← pairCutCapacity_contractPairWeight hst c U]⟩, ?_⟩
    simp only [Sym2.crosses_mk_iff, mem_coe, not_or, not_and, not_not]
    have hiff := s_mem_expandContracted_iff_t_mem hst U
    exact ⟨hiff.mp, hiff.mpr⟩
  · intro S hS
    rw [mem_filter, mem_boundedGlobalCuts_iff] at hS
    obtain ⟨⟨hScut, hSle⟩, hnc⟩ := hS
    have hiff : s ∈ S ↔ t ∈ S := by
      simp only [Sym2.crosses_mk_iff, mem_coe, not_or, not_and, not_not] at hnc
      exact ⟨hnc.1, hnc.2⟩
    refine ⟨restrictContracted t S, mem_boundedGlobalCuts_iff.mpr ⟨?_, ?_⟩,
      expandContracted_restrictContracted hst hiff⟩
    · rwa [← isGlobalCut_expandContracted_iff hst, expandContracted_restrictContracted hst hiff]
    · rwa [pairCutCapacity_contractPairWeight, expandContracted_restrictContracted hst hiff]

private theorem sub_mul_choose_succ_eq {n k : ℕ} (hk : k ≤ n) :
    (n + 1 - k) * (n + 1).choose k = (n + 1) * n.choose k := by
  have h1 : n - k + 1 = n + 1 - k := by omega
  calc (n + 1 - k) * (n + 1).choose k
      = (n - k + 1) * (n + 1).choose (n - k + 1) := by
        rw [h1, Nat.choose_symm (by omega : k ≤ n + 1)]
    _ = (n + 1) * n.choose (n - k) := by rw [mul_comm, Nat.add_one_mul_choose_eq n (n - k)]
    _ = (n + 1) * n.choose k := by rw [Nat.choose_symm hk]

private theorem two_pow_sub_two_le_factorial : ∀ {k : ℕ}, 2 ≤ k → 2 ^ k - 2 ≤ k.factorial
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, _ => by norm_num
  | k + 3, _ => by
    have ih := two_pow_sub_two_le_factorial (k := k + 2) (by omega)
    have h4 : 4 ≤ 2 ^ (k + 2) := (by norm_num : 4 = 2 ^ 2).trans_le
      (Nat.pow_le_pow_right (by omega) (by omega))
    have hstep : 2 ^ (k + 3) - 2 ≤ (k + 3) * (2 ^ (k + 2) - 2) := by
      rw [pow_succ]
      have h3 : 3 * (2 ^ (k + 2) - 2) ≤ (k + 3) * (2 ^ (k + 2) - 2) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    exact hstep.trans ((Nat.mul_le_mul_left _ ih).trans (Nat.factorial_succ (k + 2)).symm.le)

private theorem card_boundedGlobalCuts_pairCutCapacity_le_choose_aux
    {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {k : ℕ} (hk : 2 ≤ k) :
    ∀ (n : ℕ), ∀ {V : Type*} [Fintype V] [Nontrivial V],
      Fintype.card V = n → k ≤ n →
      ∀ (c : Sym2 V → K) (B : K),
        (∀ p : Sym2 V, ¬p.IsDiag → 0 ≤ c p) →
        0 < globalMinimumValue (pairCutCapacity c) →
        2 • B ≤ k • globalMinimumValue (pairCutCapacity c) →
        (boundedGlobalCuts (pairCutCapacity c) B).card ≤ (2 ^ k - 2) * n.choose k := by
  intro n; induction n with
  | zero => intro _ _ _ _ hkn; omega
  | succ n ih =>
    intro V _ _ hcard hkn c B hc hpos hB
    by_cases heq : k = n + 1
    · subst heq; rw [Nat.choose_self, mul_one, ← hcard]
      exact card_boundedGlobalCuts_le_two_pow_sub_two (pairCutCapacity c) B
    · classical
      have hkn' : k ≤ n := by omega
      have h3 : 3 ≤ Fintype.card V := by omega
      let C : Finset (Finset V) := boundedGlobalCuts (pairCutCapacity c) B
      let W : K := totalNonDiagPairWeight c
      let lam : K := globalMinimumValue (pairCutCapacity c)
      let M : ℕ := (2 ^ k - 2) * n.choose k
      have hhand : ((n + 1 : ℕ) : K) * lam ≤ 2 * W := by
        have h := card_nsmul_globalMinimumValue_pairCutCapacity_le c
        rw [hcard, nsmul_eq_mul, nsmul_eq_mul] at h; simpa [lam, W] using h
      have h2B : 2 * B ≤ (k : K) * lam := by simpa [nsmul_eq_mul, lam] using hB
      have hWpos : 0 < 2 * W :=
        lt_of_lt_of_le (mul_pos (by exact_mod_cast Nat.succ_pos n) hpos) hhand
      let sigma : K := ∑ S ∈ C, ∑ p : Sym2 V,
        if ¬p.IsDiag ∧ ¬p.Crosses (S : Set V) then c p else 0
      have hlow : (C.card : K) * (W - B) ≤ sigma := by
        calc (C.card : K) * (W - B)
            = ∑ _S ∈ C, (W - B) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ sigma := Finset.sum_le_sum fun S hS ↦ by
            have hSle : pairCutCapacity c S ≤ B := (mem_boundedGlobalCuts_iff.mp hS).2
            have hsplit : (∑ p : Sym2 V,
                if ¬p.IsDiag ∧ ¬p.Crosses (S : Set V) then c p else 0) +
                pairCutCapacity c S = W := by
              dsimp only [W]
              rw [pairCutCapacity_def, totalNonDiagPairWeight_def, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              by_cases hcr : p.Crosses (S : Set V)
              · simp [hcr, hcr.not_isDiag]
              · by_cases hd : p.IsDiag <;> simp [hcr, hd]
            linarith
      have hhigh : sigma ≤ (M : K) * W := by
        have hswap : sigma = ∑ p : Sym2 V, if ¬p.IsDiag then
            ((C.filter fun S : Finset V ↦ ¬p.Crosses (S : Set V)).card : K) * c p else 0 := by
          dsimp only [sigma]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          by_cases hd : p.IsDiag
          · simp [hd]
          · simp only [hd, not_false_eq_true, true_and, ↓reduceIte]
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        dsimp only [W]; rw [hswap, totalNonDiagPairWeight_def, Finset.mul_sum]
        refine Finset.sum_le_sum fun p _ ↦ ?_
        by_cases hd : p.IsDiag
        · simp [hd]
        · simp only [hd, not_false_eq_true, ↓reduceIte]
          have hcard_p : (C.filter fun S : Finset V ↦ ¬p.Crosses (S : Set V)).card ≤ M := by
            induction p using Sym2.inductionOn with | _ s t =>
              have hst : s ≠ t := by simpa using hd
              rw [card_filter_not_crosses_eq_contracted hst c B]
              let _ : Nontrivial {v : V // v ≠ t} := nontrivial_subtype_ne_of_three_le_card h3 t
              have hcard' : Fintype.card {v : V // v ≠ t} = n := by
                have h1 : Fintype.card {x : V // x = t} = 1 :=
                  Fintype.card_ofSubsingleton ⟨t, rfl⟩
                rw [Fintype.card_subtype_compl, h1, hcard]; omega
              have hmono :
                  lam ≤ globalMinimumValue (pairCutCapacity (contractPairWeight hst c)) :=
                globalMinimumValue_pairCutCapacity_le_contractPairWeight hst c
              exact ih hcard' hkn' (contractPairWeight hst c) B
                (contractPairWeight_nonneg_of_not_isDiag hst hc) (lt_of_lt_of_le hpos hmono)
                (hB.trans (nsmul_le_nsmul_right hmono k))
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_p) (hc p hd)
      have hcomb : ((n + 1 - k : ℕ) : K) * (C.card : K) * (2 * W) ≤
          ((n + 1 : ℕ) : K) * (M : K) * (2 * W) := by
        have hsubK : ((n + 1 - k : ℕ) : K) = ((n + 1 : ℕ) : K) - (k : K) :=
          Nat.cast_sub (by omega)
        have h2nB : ((n + 1 : ℕ) : K) * (2 * B) ≤ (k : K) * (2 * W) :=
          (mul_le_mul_of_nonneg_left h2B (Nat.cast_nonneg _)).trans <|
            (by ring : ((n + 1 : ℕ) : K) * ((k : K) * lam) = (k : K) * (((n + 1 : ℕ) : K) * lam)
              ).trans_le (mul_le_mul_of_nonneg_left hhand (Nat.cast_nonneg _))
        have h1 : ((n + 1 - k : ℕ) : K) * (2 * W) ≤ ((n + 1 : ℕ) : K) * (2 * (W - B)) := by
          rw [hsubK]; linarith
        have h2n0 : (0 : K) ≤ 2 * ((n + 1 : ℕ) : K) := by positivity
        calc ((n + 1 - k : ℕ) : K) * (C.card : K) * (2 * W)
            = (C.card : K) * (((n + 1 - k : ℕ) : K) * (2 * W)) := by ring
          _ ≤ (C.card : K) * (((n + 1 : ℕ) : K) * (2 * (W - B))) :=
              mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
          _ = 2 * ((n + 1 : ℕ) : K) * ((C.card : K) * (W - B)) := by ring
          _ ≤ 2 * ((n + 1 : ℕ) : K) * sigma := mul_le_mul_of_nonneg_left hlow h2n0
          _ ≤ 2 * ((n + 1 : ℕ) : K) * ((M : K) * W) := mul_le_mul_of_nonneg_left hhigh h2n0
          _ = ((n + 1 : ℕ) : K) * (M : K) * (2 * W) := by ring
      have hcancel := le_of_mul_le_mul_right hcomb hWpos
      have hnat : (n + 1 - k) * C.card ≤ (n + 1) * M :=
        (Nat.cast_le (α := K)).mp (by rw [Nat.cast_mul, Nat.cast_mul]; exact hcancel)
      have hbinom : (n + 1) * M = (n + 1 - k) * ((2 ^ k - 2) * (n + 1).choose k) := by
        dsimp only [M]
        calc (n + 1) * ((2 ^ k - 2) * n.choose k) = (2 ^ k - 2) * ((n + 1) * n.choose k) := by ring
          _ = (2 ^ k - 2) * ((n + 1 - k) * (n + 1).choose k) := by rw [sub_mul_choose_succ_eq hkn']
          _ = (n + 1 - k) * ((2 ^ k - 2) * (n + 1).choose k) := by ring
      exact Nat.le_of_mul_le_mul_left (hbinom ▸ hnat) (by omega)

/-- **Karger's deterministic cut-counting theorem (binomial form).**
For any nonnegative pair-weight function with strictly positive global minimum cut `λ` and
threshold `B` satisfying `2 • B ≤ k • λ` (`2 ≤ k ≤ |V|`), at most
`(2 ^ k - 2) * |V|.choose k` global cuts have capacity at most `B`. -/
theorem card_boundedGlobalCuts_pairCutCapacity_le_choose
    {V K : Type*} [Fintype V] [Nontrivial V]
    [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {c : Sym2 V → K} {B : K} {k : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ Fintype.card V)
    (hc : ∀ p : Sym2 V, ¬p.IsDiag → 0 ≤ c p)
    (hpos : 0 < globalMinimumValue (pairCutCapacity c))
    (hB : 2 • B ≤ k • globalMinimumValue (pairCutCapacity c)) :
    (boundedGlobalCuts (pairCutCapacity c) B).card ≤ (2 ^ k - 2) * (Fintype.card V).choose k :=
  card_boundedGlobalCuts_pairCutCapacity_le_choose_aux hk (Fintype.card V) rfl hkn c B hc hpos hB

/-- **Karger's deterministic cut-counting theorem (polynomial form).**
Unconditionally on any finite nontrivial vertex type, for `2 ≤ k`, nonnegative pair weights with
strictly positive global minimum cut `λ`, and `2 • B ≤ k • λ`, at most `|V| ^ k` global cuts
have capacity at most `B`. -/
theorem card_boundedGlobalCuts_pairCutCapacity_le_pow
    {V K : Type*} [Fintype V] [Nontrivial V]
    [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {c : Sym2 V → K} {B : K} {k : ℕ}
    (hk : 2 ≤ k)
    (hc : ∀ p : Sym2 V, ¬p.IsDiag → 0 ≤ c p)
    (hpos : 0 < globalMinimumValue (pairCutCapacity c))
    (hB : 2 • B ≤ k • globalMinimumValue (pairCutCapacity c)) :
    (boundedGlobalCuts (pairCutCapacity c) B).card ≤ Fintype.card V ^ k := by
  by_cases hkn : k ≤ Fintype.card V
  · calc (boundedGlobalCuts (pairCutCapacity c) B).card
        ≤ (2 ^ k - 2) * (Fintype.card V).choose k :=
          card_boundedGlobalCuts_pairCutCapacity_le_choose hk hkn hc hpos hB
      _ ≤ k.factorial * (Fintype.card V).choose k :=
          Nat.mul_le_mul_right _ (two_pow_sub_two_le_factorial hk)
      _ = (Fintype.card V).descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
      _ ≤ Fintype.card V ^ k := Nat.descFactorial_le_pow (Fintype.card V) k
  · have h2n : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff_nontrivial.mpr ‹_›
    calc (boundedGlobalCuts (pairCutCapacity c) B).card
        ≤ 2 ^ Fintype.card V - 2 :=
          card_boundedGlobalCuts_le_two_pow_sub_two (pairCutCapacity c) B
      _ ≤ 2 ^ Fintype.card V := Nat.sub_le _ _
      _ ≤ Fintype.card V ^ Fintype.card V := Nat.pow_le_pow_left h2n _
      _ ≤ Fintype.card V ^ k := Nat.pow_le_pow_right (by omega) (by omega)

/-- **Karger's real-valued approximate-cut counting bound.**
For real nonnegative pair weights with strictly positive global minimum cut `λ` and
`2 ≤ k ≤ |V|` satisfying `2 * α ≤ k`, the number of `α`-approximate global minimum cuts is
at most `((2 ^ k - 2) / k!) * |V| ^ k`. -/
theorem card_boundedGlobalCuts_pairCutCapacity_real_le
    {V : Type*} [Fintype V] [Nontrivial V]
    {c : Sym2 V → ℝ} {α : ℝ} {k : ℕ}
    (hk : 2 ≤ k) (hα : 2 * α ≤ (k : ℝ)) (hkn : k ≤ Fintype.card V)
    (hc : ∀ p : Sym2 V, ¬p.IsDiag → 0 ≤ c p)
    (hpos : 0 < globalMinimumValue (pairCutCapacity c)) :
    ((boundedGlobalCuts (pairCutCapacity c)
        (α * globalMinimumValue (pairCutCapacity c))).card : ℝ) ≤
      ((2 ^ k - 2 : ℝ) / k.factorial) * (Fintype.card V : ℝ) ^ k := by
  have hB : 2 • (α * globalMinimumValue (pairCutCapacity c)) ≤
      k • globalMinimumValue (pairCutCapacity c) := by
    rw [nsmul_eq_mul, nsmul_eq_mul]
    exact (by push_cast; ring : ((2 : ℕ) : ℝ) * (α * _) = (2 * α) * _).trans_le
      (mul_le_mul_of_nonneg_right hα hpos.le)
  have hnat := card_boundedGlobalCuts_pairCutCapacity_le_choose hk hkn hc hpos hB
  have hdesc : k.factorial * (Fintype.card V).choose k ≤ Fintype.card V ^ k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow _ _
  have hdescR : (k.factorial : ℝ) * ((Fintype.card V).choose k : ℝ) ≤
      (Fintype.card V : ℝ) ^ k := by
    exact_mod_cast hdesc
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hchooseR : ((Fintype.card V).choose k : ℝ) ≤ (Fintype.card V : ℝ) ^ k / k.factorial :=
    (le_div_iff₀ hfac_pos).mpr (by linarith)
  have h2le : 2 ≤ 2 ^ k := (by norm_num : 2 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by omega) hk)
  have hcast : ((2 ^ k - 2 : ℕ) : ℝ) = (2 ^ k - 2 : ℝ) := by rw [Nat.cast_sub h2le]; norm_num
  have h0 : (0 : ℝ) ≤ (2 ^ k - 2 : ℝ) := hcast ▸ Nat.cast_nonneg _
  calc ((boundedGlobalCuts (pairCutCapacity c)
          (α * globalMinimumValue (pairCutCapacity c))).card : ℝ)
      ≤ (((2 ^ k - 2) * (Fintype.card V).choose k : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = (2 ^ k - 2 : ℝ) * ((Fintype.card V).choose k : ℝ) := by rw [Nat.cast_mul, hcast]
    _ ≤ (2 ^ k - 2 : ℝ) * ((Fintype.card V : ℝ) ^ k / k.factorial) :=
        mul_le_mul_of_nonneg_left hchooseR h0
    _ = ((2 ^ k - 2 : ℝ) / k.factorial) * (Fintype.card V : ℝ) ^ k := by ring

/-- Unconditional polynomial bound on the number of `α`-approximate global minimum cuts. -/
theorem card_approxGlobalMinCuts_le_pow
    {V K : Type*} [Fintype V] [Nontrivial V]
    [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {c : Sym2 V → K} {α : K} {k : ℕ}
    (hk : 2 ≤ k) (hα : 2 * α ≤ (k : K))
    (hc : ∀ p : Sym2 V, ¬p.IsDiag → 0 ≤ c p)
    (hpos : 0 < globalMinimumValue (pairCutCapacity c)) :
    (approxGlobalMinCuts (pairCutCapacity c) α).card ≤ Fintype.card V ^ k := by
  rw [approxGlobalMinCuts_def]
  refine card_boundedGlobalCuts_pairCutCapacity_le_pow hk hc hpos ?_
  rw [nsmul_eq_mul, nsmul_eq_mul]
  exact (by push_cast; ring : ((2 : ℕ) : K) * (α * _) = (2 * α) * _).trans_le
    (mul_le_mul_of_nonneg_right hα hpos.le)

end HandshakingAndContraction

end TauCeti

/-! ### 3. Weighted Multigraph Cut-Counting and Global Edge Connectivity -/

namespace Graph

section MultigraphCutCounting
variable {α β K : Type*} (G : Graph α β)

private theorem pairCapacity_nonneg_of_not_isDiag [Fintype E(G)] [AddCommMonoid K] [Preorder K]
    [IsOrderedAddMonoid K] {c : E(G) → K}
    (hc : ∀ e : E(G), ¬(G.edgeEnds e).IsDiag → 0 ≤ c e) :
    ∀ p : Sym2 V(G), ¬p.IsDiag → 0 ≤ G.pairCapacity c p := by
  classical
  intro p hp; rw [G.pairCapacity_def]
  refine Finset.sum_nonneg fun e _ ↦ ?_
  split_ifs with h
  · exact hc e (h.2.symm ▸ hp)
  · exact le_rfl

/-- **Karger's binomial cut-counting bound for weighted multigraphs.** -/
theorem card_boundedGlobalCuts_edgeCutCapacity_le_choose
    [Fintype V(G)] [Fintype E(G)] [Nontrivial V(G)]
    [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {c : E(G) → K} {B : K} {k : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ Fintype.card V(G))
    (hc : ∀ e : E(G), ¬(G.edgeEnds e).IsDiag → 0 ≤ c e)
    (hpos : 0 < TauCeti.globalMinimumValue (G.edgeCutCapacity c))
    (hB : 2 • B ≤ k • TauCeti.globalMinimumValue (G.edgeCutCapacity c)) :
    (TauCeti.boundedGlobalCuts (G.edgeCutCapacity c) B).card ≤
      (2 ^ k - 2) * (Fintype.card V(G)).choose k := by
  have hcut : TauCeti.pairCutCapacity (G.pairCapacity c) = G.edgeCutCapacity c :=
    G.pairCutCapacity_pairCapacity c
  rw [← hcut] at hpos hB ⊢
  exact TauCeti.card_boundedGlobalCuts_pairCutCapacity_le_choose hk hkn
    (G.pairCapacity_nonneg_of_not_isDiag hc) hpos hB

/-- **Karger's polynomial cut-counting bound for weighted multigraphs.** -/
theorem card_boundedGlobalCuts_edgeCutCapacity_le_pow
    [Fintype V(G)] [Fintype E(G)] [Nontrivial V(G)]
    [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {c : E(G) → K} {B : K} {k : ℕ}
    (hk : 2 ≤ k)
    (hc : ∀ e : E(G), ¬(G.edgeEnds e).IsDiag → 0 ≤ c e)
    (hpos : 0 < TauCeti.globalMinimumValue (G.edgeCutCapacity c))
    (hB : 2 • B ≤ k • TauCeti.globalMinimumValue (G.edgeCutCapacity c)) :
    (TauCeti.boundedGlobalCuts (G.edgeCutCapacity c) B).card ≤ Fintype.card V(G) ^ k := by
  have hcut : TauCeti.pairCutCapacity (G.pairCapacity c) = G.edgeCutCapacity c :=
    G.pairCutCapacity_pairCapacity c
  rw [← hcut] at hpos hB ⊢
  exact TauCeti.card_boundedGlobalCuts_pairCutCapacity_le_pow hk
    (G.pairCapacity_nonneg_of_not_isDiag hc) hpos hB

/-- **Karger's real-valued approximate-cut counting bound for weighted multigraphs.** -/
theorem card_boundedGlobalCuts_edgeCutCapacity_real_le
    [Fintype V(G)] [Fintype E(G)] [Nontrivial V(G)]
    {c : E(G) → ℝ} {αr : ℝ} {k : ℕ}
    (hk : 2 ≤ k) (hα : 2 * αr ≤ (k : ℝ)) (hkn : k ≤ Fintype.card V(G))
    (hc : ∀ e : E(G), ¬(G.edgeEnds e).IsDiag → 0 ≤ c e)
    (hpos : 0 < TauCeti.globalMinimumValue (G.edgeCutCapacity c)) :
    ((TauCeti.boundedGlobalCuts (G.edgeCutCapacity c)
        (αr * TauCeti.globalMinimumValue (G.edgeCutCapacity c))).card : ℝ) ≤
      ((2 ^ k - 2 : ℝ) / k.factorial) * (Fintype.card V(G) : ℝ) ^ k := by
  have hcut : TauCeti.pairCutCapacity (G.pairCapacity c) = G.edgeCutCapacity c :=
    G.pairCutCapacity_pairCapacity c
  rw [← hcut] at hpos ⊢
  exact TauCeti.card_boundedGlobalCuts_pairCutCapacity_real_le hk hα hkn
    (G.pairCapacity_nonneg_of_not_isDiag hc) hpos

end MultigraphCutCounting

section EdgeConnectivityBridge
variable {α β : Type*} (G : Graph α β)

/-- A finite multigraph with at least two actual vertices is `k`-edge-connected if and only if `k`
is at most its unit-capacity global minimum cut value. -/
theorem isEdgeConnected_iff_le_globalMinimumValue [Finite V(G)] [Fintype E(G)]
    [Nontrivial V(G)] (k : ℕ) :
    G.IsEdgeConnected k ↔
      k ≤ TauCeti.globalMinimumValue (G.edgeCutCapacity fun _ ↦ (1 : ℕ)) := by
  constructor
  · intro hk
    obtain ⟨s, t, hst, heq⟩ := TauCeti.exists_ne_pairMinimumValue_eq_globalMinimumValue
      (G.edgeCutCapacity fun _ ↦ (1 : ℕ))
    rw [← heq]
    exact (G.isEdgeReachable_iff_le_pairMinimumValue hst k).mp
        (hk.isEdgeReachable s.property t.property)
  · intro hk
    rw [isEdgeConnected_def]
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy; exact IsEdgeReachable.refl hx
    · let s : V(G) := ⟨x, hx⟩; let t : V(G) := ⟨y, hy⟩
      have hst : s ≠ t := fun h ↦ hxy (congrArg Subtype.val h)
      exact (G.isEdgeReachable_iff_le_pairMinimumValue hst k).mpr
        (hk.trans (TauCeti.globalMinimumValue_le_pairMinimumValue _ hst))

/-- The numerical edge connectivity of a finite multigraph with at least two actual vertices equals
its unit-capacity global minimum cut value cast into `ℕ∞`. -/
theorem edgeConnectivity_eq_globalMinimumValue [Finite V(G)] [Fintype E(G)] [Nontrivial V(G)] :
    G.edgeConnectivity =
      ((TauCeti.globalMinimumValue (G.edgeCutCapacity fun _ ↦ (1 : ℕ)) : ℕ) : ℕ∞) :=
  ENat.eq_of_forall_natCast_le_iff fun k ↦ by
    rw [← isEdgeConnected_iff_le_edgeConnectivity,
      G.isEdgeConnected_iff_le_globalMinimumValue k, Nat.cast_le]

/-- A finite multigraph is `k`-edge-connected if and only if every global cut of its actual vertex
set has unit-capacity cut value at least `k`. -/
theorem isEdgeConnected_iff_forall_globalCut [Finite V(G)] [Fintype E(G)] (k : ℕ) :
    G.IsEdgeConnected k ↔
      ∀ S : Finset V(G), TauCeti.IsGlobalCut S →
        k ≤ G.edgeCutCapacity (fun _ ↦ (1 : ℕ)) S := by
  rcases subsingleton_or_nontrivial V(G) with hsub | hnontriv
  · have hVsub : V(G).Subsingleton := fun x hx y hy ↦
      congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : V(G)) ⟨y, hy⟩)
    exact ⟨fun _ S hS ↦ absurd (TauCeti.exists_isGlobalCut_iff_nontrivial.mp ⟨S, hS⟩)
      (not_nontrivial V(G)), fun _ ↦ IsEdgeConnected.of_subsingleton hVsub⟩
  · rw [G.isEdgeConnected_iff_le_globalMinimumValue k]
    refine ⟨fun hk S hS ↦ hk.trans (TauCeti.globalMinimumValue_le _ hS), fun hall ↦ ?_⟩
    obtain ⟨S, hS⟩ := TauCeti.exists_isGlobalMinimum (G.edgeCutCapacity fun _ ↦ (1 : ℕ))
    rw [← ((TauCeti.isGlobalMinimum_iff_value_eq _).mp hS).2]
    exact hall S hS.1

/-- After deleting an edge set `D`, a finite multigraph is `k`-edge-connected if and only if every
global cut of `V(G)` retains at least `k` crossing edges outside `D`. -/
theorem isEdgeConnected_deleteEdges_iff_forall_globalCut [Finite V(G)] [Finite E(G)]
    (D : Set β) (k : ℕ) :
    (G.deleteEdges D).IsEdgeConnected k ↔
      ∀ S : Finset V(G), TauCeti.IsGlobalCut S →
        k ≤ (G.edgeCut (Subtype.val '' (S : Set V(G))) \ D).ncard := by
  classical
  let eV : V(G.deleteEdges D) ≃ V(G) :=
    Equiv.subtypeEquivRight fun _ ↦ by simp [vertexSet_deleteEdges]
  let _ : Finite V(G.deleteEdges D) := Finite.of_equiv V(G) eV.symm
  have hEfin : E(G.deleteEdges D).Finite :=
    (Set.toFinite E(G)).subset (by simp [edgeSet_deleteEdges])
  let _ : Fintype E(G.deleteEdges D) := hEfin.fintype
  rw [(G.deleteEdges D).isEdgeConnected_iff_forall_globalCut k]
  have himage : ∀ S' : Finset V(G.deleteEdges D),
      Subtype.val '' (S' : Set V(G.deleteEdges D)) =
        Subtype.val '' ((S'.map eV.toEmbedding : Finset V(G)) : Set V(G)) := fun S' ↦ by
    ext a; simp only [Set.mem_image, mem_coe, mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨eV v, ⟨v, hv, rfl⟩, h⟩,
      fun ⟨_, ⟨v, hv, rfl⟩, h⟩ ↦ ⟨v, hv, h⟩⟩
  have hcut_iff : ∀ S' : Finset V(G.deleteEdges D),
      TauCeti.IsGlobalCut (S'.map eV.toEmbedding) ↔ TauCeti.IsGlobalCut S' := fun S' ↦ by
    refine ⟨fun ⟨⟨u, hu⟩, w, hw⟩ ↦ ?_, fun ⟨⟨v, hv⟩, w, hw⟩ ↦ ?_⟩
    · obtain ⟨v, hv, rfl⟩ := mem_map.mp hu
      exact ⟨⟨v, hv⟩, eV.symm w,
        fun hm ↦ hw (mem_map.mpr ⟨eV.symm w, hm, eV.apply_symm_apply w⟩)⟩
    · refine ⟨⟨eV v, mem_map.mpr ⟨v, hv, rfl⟩⟩, eV w, fun hm ↦ ?_⟩
      obtain ⟨w', hw', hEq⟩ := mem_map.mp hm
      exact hw (eV.injective hEq ▸ hw')
  refine ⟨fun hall S hS ↦ ?_, fun hall S' hS' ↦ ?_⟩
  · let S' : Finset V(G.deleteEdges D) := S.map eV.symm.toEmbedding
    have hmap : S'.map eV.toEmbedding = S := by ext u; simp [S']
    have hle := hall S' ((hcut_iff S').mp (hmap.symm ▸ hS))
    rwa [edgeCutCapacity_one, edgeCut_deleteEdges, himage S', hmap] at hle
  · rw [edgeCutCapacity_one, edgeCut_deleteEdges, himage S']
    exact hall (S'.map eV.toEmbedding) ((hcut_iff S').mpr hS')

end EdgeConnectivityBridge

end Graph

/-! ### 4. Nontrivial Positive, Negative, and Sharpness Witnesses -/

namespace TauCeti

section Witnesses

private def k3UnitPairWeight : Sym2 (Fin 3) → ℤ := fun p ↦ if p.IsDiag then 0 else 1

private theorem pairCutCapacity_k3UnitPairWeight_singleton (u : Fin 3) :
    pairCutCapacity k3UnitPairWeight {u} = 2 := by
  rw [pairCutCapacity_singleton]
  fin_cases u <;> decide

private theorem pairCutCapacity_k3UnitPairWeight_eq_two {S : Finset (Fin 3)}
    (hS : IsGlobalCut S) : pairCutCapacity k3UnitPairWeight S = 2 := by
  have hnu : S ≠ Finset.univ := (isGlobalCut_iff_nonempty_and_ne_univ.mp hS).2
  have hcard : S.card = 1 ∨ S.card = 2 := by
    have h1 : 0 < S.card := card_pos.mpr hS.1
    have h2 : S.card < 3 := by simpa using card_lt_card (ssubset_univ_iff.mpr hnu)
    omega
  rcases hcard with h1 | h2
  · obtain ⟨u, rfl⟩ := card_eq_one.mp h1
    exact pairCutCapacity_k3UnitPairWeight_singleton u
  · obtain ⟨u, hu⟩ := card_eq_one.mp (by rw [card_compl, Fintype.card_fin, h2] : Sᶜ.card = 1)
    rw [← pairCutCapacity_compl, hu]
    exact pairCutCapacity_k3UnitPairWeight_singleton u

/-- On `Fin 3` with unit off-diagonal weights (`K_3`), the global minimum cut value is `2`, every
singleton is a `1`-approximate (and not `0`-approximate) global minimum cut, and Karger's binomial
bound `6 = (2 ^ 2 - 2) * Nat.choose 3 2` is attained with equality. -/
theorem exists_isApproxGlobalMinCut_and_not_fin_three :
    ∃ (c : Sym2 (Fin 3) → ℤ) (S : Finset (Fin 3)),
      globalMinimumValue (pairCutCapacity c) = 2 ∧
      IsApproxGlobalMinCut (pairCutCapacity c) 1 S ∧
      ¬IsApproxGlobalMinCut (pairCutCapacity c) 0 S ∧
      (boundedGlobalCuts (pairCutCapacity c) 2).card =
        (2 ^ 2 - 2) * (Fintype.card (Fin 3)).choose 2 := by
  have hcut0 : IsGlobalCut ({0} : Finset (Fin 3)) := ⟨⟨0, mem_singleton_self 0⟩, 1, by simp⟩
  have hmin : globalMinimumValue (pairCutCapacity k3UnitPairWeight) = 2 := by
    obtain ⟨S, hS⟩ := exists_isGlobalMinimum (pairCutCapacity k3UnitPairWeight)
    rw [← ((isGlobalMinimum_iff_value_eq _).mp hS).2]
    exact pairCutCapacity_k3UnitPairWeight_eq_two hS.1
  refine ⟨k3UnitPairWeight, {0}, hmin, ?_, ?_, ?_⟩
  · rw [isApproxGlobalMinCut_iff, hmin, pairCutCapacity_k3UnitPairWeight_eq_two hcut0]
    exact ⟨hcut0, by norm_num⟩
  · rw [isApproxGlobalMinCut_iff, hmin, pairCutCapacity_k3UnitPairWeight_eq_two hcut0]
    norm_num
  have hall : boundedGlobalCuts (pairCutCapacity k3UnitPairWeight) 2 =
      (Finset.univ.erase (∅ : Finset (Fin 3))).erase Finset.univ := by
    ext S; rw [mem_boundedGlobalCuts_iff, mem_erase, mem_erase]
    refine ⟨fun ⟨hS, _⟩ ↦ let ⟨hne, hnu⟩ := isGlobalCut_iff_nonempty_and_ne_univ.mp hS
        ⟨hnu, hne.ne_empty, mem_univ S⟩, fun ⟨hnu, hne, _⟩ ↦ ?_⟩
    have hS : IsGlobalCut S :=
      isGlobalCut_iff_nonempty_and_ne_univ.mpr ⟨ne_empty_iff_nonempty.mp hne, hnu⟩
    exact ⟨hS, (pairCutCapacity_k3UnitPairWeight_eq_two hS).le⟩
  rw [hall, card_erase_of_mem (mem_erase.mpr ⟨Finset.univ_nonempty.ne_empty, mem_univ _⟩),
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_finset, Fintype.card_fin]
  decide

/-- Sharpness of the strict positivity hypothesis `0 < globalMinimumValue (pairCutCapacity c)`:
on `Fin 5` with zero weights and `k = 2`, all remaining hypotheses of Karger's bounds hold with
`B = 0`, yet there are `30` bounded global cuts, strictly exceeding both
`(2 ^ 2 - 2) * Nat.choose 5 2 = 20` and `5 ^ 2 = 25`. -/
theorem card_boundedGlobalCuts_zero_fin_five_gt :
    let c : Sym2 (Fin 5) → ℤ := 0
    (∀ p : Sym2 (Fin 5), ¬p.IsDiag → 0 ≤ c p) ∧
    globalMinimumValue (pairCutCapacity c) = 0 ∧
    (2 ^ 2 - 2) * (Fintype.card (Fin 5)).choose 2 <
      (boundedGlobalCuts (pairCutCapacity c) 0).card ∧
    Fintype.card (Fin 5) ^ 2 < (boundedGlobalCuts (pairCutCapacity c) 0).card := by
  dsimp only
  have hzero : pairCutCapacity (0 : Sym2 (Fin 5) → ℤ) = 0 := pairCutCapacity_zero
  have hall : boundedGlobalCuts (pairCutCapacity (0 : Sym2 (Fin 5) → ℤ)) 0 =
      (Finset.univ.erase (∅ : Finset (Fin 5))).erase Finset.univ := by
    ext S; rw [mem_boundedGlobalCuts_iff, mem_erase, mem_erase, hzero]
    simp only [Pi.zero_apply, le_refl, and_true, isGlobalCut_iff_nonempty_and_ne_univ,
      ← ne_empty_iff_nonempty, mem_univ]
    tauto
  have hcard : (boundedGlobalCuts (pairCutCapacity (0 : Sym2 (Fin 5) → ℤ)) 0).card = 30 := by
    rw [hall, card_erase_of_mem (mem_erase.mpr ⟨Finset.univ_nonempty.ne_empty, mem_univ _⟩),
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_finset, Fintype.card_fin]
    decide
  refine ⟨fun _ _ ↦ le_rfl, ?_, by rw [hcard, Fintype.card_fin]; decide,
    by rw [hcard, Fintype.card_fin]; decide⟩
  obtain ⟨S, hS⟩ := exists_isGlobalMinimum (pairCutCapacity (0 : Sym2 (Fin 5) → ℤ))
  rw [← ((isGlobalMinimum_iff_value_eq _).mp hS).2, hzero]; rfl

end Witnesses

end TauCeti

namespace Graph

section Witnesses

private theorem edgeCut_complete_fin_three_singleton_eq (u : Fin 3) :
    (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).edgeCut ({u} : Set (Fin 3)) =
      {s(u, u + 1), s(u, u + 2)} := by
  ext e
  induction e using Sym2.inductionOn with | _ a b =>
    simp only [mem_edgeCut_iff, ofSimpleGraph_isLink, Set.mem_singleton_iff, Set.mem_insert_iff]
    fin_cases u <;> fin_cases a <;> fin_cases b <;> decide

private theorem edgeCut_complete_fin_three_singleton_ncard (u : Fin 3) :
    ((Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).edgeCut ({u} : Set (Fin 3))).ncard = 2 := by
  rw [edgeCut_complete_fin_three_singleton_eq u, Set.ncard_pair]
  fin_cases u <;> decide

/-- Positive witness: the complete graph on `Fin 3` is `2`-edge-connected. -/
theorem isEdgeConnected_two_complete_fin_three :
    (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).IsEdgeConnected 2 := by
  classical
  let G := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))
  rw [G.isEdgeConnected_iff_forall_globalCut 2]
  intro S hS
  have h3 : Fintype.card V(G) = 3 := by
    let e : V(G) ≃ Fin 3 :=
      (Equiv.subtypeEquivRight fun _ ↦ by simp [G]).trans (Equiv.Set.univ (Fin 3))
    rw [Fintype.card_congr e, Fintype.card_fin]
  have hcard : S.card = 1 ∨ S.card = 2 := by
    have h1 : 0 < S.card := card_pos.mpr hS.1
    have h2 : S.card < Fintype.card V(G) :=
      card_lt_card (ssubset_univ_iff.mpr (TauCeti.isGlobalCut_iff_nonempty_and_ne_univ.mp hS).2)
    omega
  have hsingle : ∀ v : V(G), G.edgeCutCapacity (fun _ ↦ (1 : ℕ)) {v} = 2 := fun v ↦ by
    rw [G.edgeCutCapacity_one]
    have himg : Subtype.val '' (({v} : Finset V(G)) : Set V(G)) =
        ({(v : Fin 3)} : Set (Fin 3)) := by ext a; simp
    rw [himg, edgeCut_complete_fin_three_singleton_ncard v.val]
  rcases hcard with h1 | h2
  · obtain ⟨v, rfl⟩ := card_eq_one.mp h1
    exact (hsingle v).ge
  · obtain ⟨v, hv⟩ := card_eq_one.mp (by rw [card_compl, h3, h2] : Sᶜ.card = 1)
    rw [← G.edgeCutCapacity_compl, hv, hsingle v]

/-- Negative witness: the complete graph on `Fin 3` is not `3`-edge-connected. -/
theorem not_isEdgeConnected_three_complete_fin_three :
    ¬(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).IsEdgeConnected 3 := by
  let G := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))
  rw [G.isEdgeConnected_iff_forall_globalCut 3]
  push Not
  let v0 : V(G) := ⟨0, by simp [G]⟩
  let v1 : V(G) := ⟨1, by simp [G]⟩
  refine ⟨{v0}, ⟨⟨v0, mem_singleton_self v0⟩, v1, by simp [v0, v1]⟩, ?_⟩
  rw [G.edgeCutCapacity_one]
  have himg : Subtype.val '' (({v0} : Finset V(G)) : Set V(G)) = ({(0 : Fin 3)} : Set (Fin 3)) := by
    ext a; simp [v0]
  rw [himg, edgeCut_complete_fin_three_singleton_ncard 0]; omega

/-- Negative edge-deletion witness: deleting one edge from `K_3` destroys `2`-edge-connectivity. -/
theorem not_isEdgeConnected_two_deleteEdge_complete_fin_three :
    ¬((Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).deleteEdges
        {s((0 : Fin 3), 1)}).IsEdgeConnected 2 := by
  let G := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))
  rw [G.isEdgeConnected_deleteEdges_iff_forall_globalCut {s((0 : Fin 3), 1)} 2]
  push Not
  let v0 : V(G) := ⟨0, by simp [G]⟩
  let v1 : V(G) := ⟨1, by simp [G]⟩
  refine ⟨{v0}, ⟨⟨v0, mem_singleton_self v0⟩, v1, by simp [v0, v1]⟩, ?_⟩
  have himg : Subtype.val '' (({v0} : Finset V(G)) : Set V(G)) = ({(0 : Fin 3)} : Set (Fin 3)) := by
    ext a; simp [v0]
  rw [himg, edgeCut_complete_fin_three_singleton_eq 0]
  have hdiff : ({s((0 : Fin 3), 0 + 1), s((0 : Fin 3), 0 + 2)} : Set (Sym2 (Fin 3))) \
      {s((0 : Fin 3), 1)} = {s((0 : Fin 3), 2)} := by
    ext e; induction e using Sym2.inductionOn with | _ a b =>
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      fin_cases a <;> fin_cases b <;> decide
  rw [hdiff, Set.ncard_singleton]; omega

end Witnesses

end Graph
