/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.QuantizedConsensus

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Time Termination of Directed-Network Quantized Average Consensus

This module proves universal finite-time termination of the deterministic mass-splitting quantized
average consensus (FTQAC) protocol over strongly connected directed graphs under standard Lean
axioms inside `namespace Optimization`:

- **Quadratic token-energy Lyapunov potential**: the nonnegative integer potential summing the
  squared balanced tokens across all nodes and coordinates is nonincreasing along every protocol
  step and decreases by at least `2` across every pair of non-stopping `D`-step rounds under
  directed-walk token routing.
- **Universal finite-time reachability**: `Optimization.exists_ftqacGraphRun_stopping` and
  `Optimization.exists_ftqacGraphConsensus_output` establish that for every nonempty finite vertex
  set `V`, finite coordinate set `ι`, strongly connected digraph `G` with diameter bound `D ≥ 1`,
  and inputs `ρ : V → ι → ℤ` (or real vectors `zVec : V → EuclideanSpace ℝ ι` with `0 < Δ`), there
  exist a finite round index `R` and graph-respecting out-neighbor routing maps reaching the
  stopping criterion `∀ i r, upper i r - lower i r ≤ 1` in finite time.

## Main declarations

- `Optimization.exists_ftqacGraphRun_stopping`
- `Optimization.exists_ftqacGraphConsensus_output`
- `Optimization.exists_ftqacGraphConsensus_directedThreeCycle_witness`

## References

* Ruochen Wu, Xu Du, Mohammadreza Doostmohammadian, Karl H. Johansson, Apostolos I. Rikos,
  *Distributed Optimization with Nesterov Momentum and Finite-Time Quantized Averaging over
  Directed Networks: Extended Version*, arXiv:2604.16906 (2026) (source licensed under CC BY
  4.0).
-/

public section

namespace Optimization

section FtqacTermination

private def ftqacCoordEnergy {V : Type*} [Fintype V] (y : V → ℤ) (z : V → ℕ) : ℕ :=
  ∑ i : V, (((balancedTokenLoop (y i) (z i)).map (fun u ↦ u ^ 2)).sum).toNat

private def ftqacTotalEnergy {V ι : Type*} [Fintype V] [Fintype ι]
    (s : FtqacGraphState V ι) : ℕ :=
  ∑ r : ι, ftqacCoordEnergy (fun i ↦ s.y i r) s.z

private theorem list_sum_flatMap {α M : Type*} [AddCommMonoid M] (l : List α) (f : α → List M) :
    (l.flatMap f).sum = (l.map (fun a ↦ (f a).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

private noncomputable def ftqacRecvList {V ι : Type*} [Fintype V] [DecidableEq V]
    (s : FtqacGraphState V ι) (dest : V → ℕ → V) (r : ι) (j : V) : List ℤ :=
  balancedToken (s.y j r) (s.z j) (s.z j - 1) ::
    (Finset.univ.toList).flatMap fun i ↦
      ((Finset.range (s.z i - 1)).toList).flatMap fun k ↦
        if dest i k = j then [balancedToken (s.y i r) (s.z i) k] else []

private theorem ftqacRecvList_spec {V ι : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (resetBounds : Bool)
    (s : FtqacGraphState V ι) (hz1 : ∀ i, 1 ≤ s.z i) (dest : V → ℕ → V) (r : ι) (j : V) :
    let s' := ftqacGraphStep G resetBounds s dest
    let L := ftqacRecvList s dest r j
    L.length = s'.z j ∧
    L.sum = s'.y j r ∧
    (balancedToken (s.y j r) (s.z j) (s.z j - 1)) ∈ L ∧
    (∀ i : V, ∀ k ∈ Finset.range (s.z i - 1),
      dest i k = j → balancedToken (s.y i r) (s.z i) k ∈ L) ∧
    (∀ x ∈ L,
      x = balancedToken (s.y j r) (s.z j) (s.z j - 1) ∨
        ∃ i₁ : V, ∃ k₁ < s.z i₁ - 1, dest i₁ k₁ = j ∧
          x = balancedToken (s.y i₁ r) (s.z i₁) k₁) := by
  intro s' L
  let sentList : List ℤ :=
    (Finset.univ.toList).flatMap fun i ↦
      ((Finset.range (s.z i - 1)).toList).flatMap fun k ↦
        if dest i k = j then [balancedToken (s.y i r) (s.z i) k] else []
  have hsent_len :
      sentList.length =
        ∑ i : V, ∑ k ∈ Finset.range (s.z i - 1), if dest i k = j then 1 else 0 := by
    simp only [sentList, List.length_flatMap, Finset.sum_map_toList]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp
  have hsent_sum :
      sentList.sum =
        ∑ i : V, ∑ k ∈ Finset.range (s.z i - 1),
          if dest i k = j then balancedToken (s.y i r) (s.z i) k else 0 := by
    simp only [sentList, list_sum_flatMap, Finset.sum_map_toList]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp
  refine ⟨?_, ?_, List.mem_cons_self, fun i k hk hdest ↦ ?_, fun x hx ↦ ?_⟩
  · dsimp only [L, ftqacRecvList, s']
    rw [ftqacGraphStep_def]
    dsimp only
    rw [List.length_cons]
    change sentList.length + 1 =
      (if 1 ≤ s.z j then 1 else 0) +
        ∑ i : V, ∑ k ∈ Finset.range (s.z i - 1), if dest i k = j then 1 else 0
    rw [hsent_len]
    simp [hz1 j, add_comm]
  · dsimp only [L, ftqacRecvList, s']
    rw [ftqacGraphStep_def]
    dsimp only
    rw [List.sum_cons]
    change balancedToken (s.y j r) (s.z j) (s.z j - 1) + sentList.sum =
      (if 1 ≤ s.z j then balancedToken (s.y j r) (s.z j) (s.z j - 1) else s.y j r) +
        ∑ i : V, ∑ k ∈ Finset.range (s.z i - 1),
          if dest i k = j then balancedToken (s.y i r) (s.z i) k else 0
    rw [hsent_sum]
    simp [hz1 j]
  · refine List.mem_cons_of_mem _ ?_
    simp only [List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and]
    refine ⟨i, k, hk, ?_⟩
    simp [hdest]
  · simp only [L, ftqacRecvList, List.mem_cons, List.mem_flatMap, Finset.mem_toList,
      Finset.mem_univ, true_and, Finset.mem_range] at hx
    rcases hx with rfl | ⟨i₁, k₁, hk₁, hx₁⟩
    · exact Or.inl rfl
    · split_ifs at hx₁ with hd
      · simp only [List.mem_singleton] at hx₁
        exact Or.inr ⟨i₁, k₁, hk₁, hd, hx₁⟩
      · simp at hx₁

private theorem ftqacGraphStep_split_sum_sq {V ι : Type*} [Fintype V] [DecidableEq V]
    (s : FtqacGraphState V ι) (hz1 : ∀ i, 1 ≤ s.z i) (dest : V → ℕ → V) (r : ι) :
    ∑ j : V, ((ftqacRecvList s dest r j).map (fun v ↦ v ^ 2)).sum =
      ∑ i : V, ((balancedTokenLoop (s.y i r) (s.z i)).map (fun u ↦ u ^ 2)).sum := by
  have hL_sum : ∀ j : V,
      ((ftqacRecvList s dest r j).map (fun v ↦ v ^ 2)).sum =
        balancedToken (s.y j r) (s.z j) (s.z j - 1) ^ 2 +
          ∑ i : V, ∑ k ∈ Finset.range (s.z i - 1),
            if dest i k = j then balancedToken (s.y i r) (s.z i) k ^ 2 else 0 := by
    intro j
    rw [ftqacRecvList, List.map_cons, List.sum_cons]
    congr 1
    simp only [List.map_flatMap, list_sum_flatMap, Finset.sum_map_toList]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hL_sum, Finset.sum_add_distrib]
  rw [sum_finset_range_ite_eq (fun i ↦ s.z i - 1) dest
      (fun i k ↦ balancedToken (s.y i r) (s.z i) k ^ 2), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrange :
      ∑ k ∈ Finset.range (s.z i), balancedToken (s.y i r) (s.z i) k ^ 2 =
        (∑ k ∈ Finset.range (s.z i - 1), balancedToken (s.y i r) (s.z i) k ^ 2) +
          balancedToken (s.y i r) (s.z i) (s.z i - 1) ^ 2 := by
    nth_rw 1 [← Nat.sub_add_cancel (hz1 i)]
    rw [Finset.sum_range_succ]
  rw [add_comm, ← hrange]
  exact sum_range_balancedToken_sq (s.y i r) (hz1 i)

private theorem ftqacCoordEnergy_step_le {V ι : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (resetBounds : Bool)
    (s : FtqacGraphState V ι) (hz1 : ∀ i, 1 ≤ s.z i) (dest : V → ℕ → V) (r : ι) :
    ftqacCoordEnergy (fun j ↦ (ftqacGraphStep G resetBounds s dest).y j r)
        (ftqacGraphStep G resetBounds s dest).z ≤
      ftqacCoordEnergy (fun i ↦ s.y i r) s.z := by
  set s' := ftqacGraphStep G resetBounds s dest
  have hz'1 : ∀ j, 1 ≤ s'.z j := fun j ↦ one_le_ftqacGraphStep_z G resetBounds s dest (hz1 j)
  have h1 :
      ∑ j : V, ((balancedTokenLoop (s'.y j r) (s'.z j)).map (fun u ↦ u ^ 2)).sum ≤
        ∑ j : V, ((ftqacRecvList s dest r j).map (fun v ↦ v ^ 2)).sum := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    obtain ⟨hlen, hsum, _, _, _⟩ := ftqacRecvList_spec G resetBounds s hz1 dest r j
    exact sum_sq_balancedTokenLoop_le (s'.y j r) (hz'1 j) (ftqacRecvList s dest r j) hlen hsum
  have h2 := ftqacGraphStep_split_sum_sq s hz1 dest r
  zify
  dsimp only [ftqacCoordEnergy]
  rw [Nat.cast_sum, Nat.cast_sum,
    Finset.sum_congr rfl fun j _ ↦ Int.toNat_of_nonneg (sum_sq_balancedTokenLoop_nonneg _ _),
    Finset.sum_congr rfl fun i _ ↦ Int.toNat_of_nonneg (sum_sq_balancedTokenLoop_nonneg _ _)]
  exact h1.trans_eq h2

private theorem ftqacCoordEnergy_step_add_two_le {V ι : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (resetBounds : Bool)
    (s : FtqacGraphState V ι) (hz1 : ∀ i, 1 ≤ s.z i) (dest : V → ℕ → V) (r₀ : ι)
    {j₀ i₁ : V} {k₁ : ℕ} (hk₁ : k₁ < s.z i₁ - 1) (hdest : dest i₁ k₁ = j₀)
    (hdiff :
      balancedToken (s.y i₁ r₀) (s.z i₁) k₁ + 2 ≤
        balancedToken (s.y j₀ r₀) (s.z j₀) (s.z j₀ - 1) ∨
      balancedToken (s.y j₀ r₀) (s.z j₀) (s.z j₀ - 1) + 2 ≤
        balancedToken (s.y i₁ r₀) (s.z i₁) k₁) :
    ftqacCoordEnergy (fun j ↦ (ftqacGraphStep G resetBounds s dest).y j r₀)
        (ftqacGraphStep G resetBounds s dest).z + 2 ≤
      ftqacCoordEnergy (fun i ↦ s.y i r₀) s.z := by
  set s' := ftqacGraphStep G resetBounds s dest
  have hz'1 : ∀ j, 1 ≤ s'.z j := fun j ↦ one_le_ftqacGraphStep_z G resetBounds s dest (hz1 j)
  have hj₀_drop :
      ((balancedTokenLoop (s'.y j₀ r₀) (s'.z j₀)).map (fun u ↦ u ^ 2)).sum + 2 ≤
        ((ftqacRecvList s dest r₀ j₀).map (fun v ↦ v ^ 2)).sum := by
    obtain ⟨hlen, hsum, ha, hsent, _⟩ := ftqacRecvList_spec G resetBounds s hz1 dest r₀ j₀
    have hb := hsent i₁ k₁ (Finset.mem_range.2 hk₁) hdest
    rcases hdiff with h1 | h2
    · exact sum_sq_balancedTokenLoop_add_two_le (s'.y j₀ r₀) (hz'1 j₀)
        (ftqacRecvList s dest r₀ j₀) hlen hsum hb ha h1
    · exact sum_sq_balancedTokenLoop_add_two_le (s'.y j₀ r₀) (hz'1 j₀)
        (ftqacRecvList s dest r₀ j₀) hlen hsum ha hb h2
  have h1 :
      ∑ j : V, ((balancedTokenLoop (s'.y j r₀) (s'.z j)).map (fun u ↦ u ^ 2)).sum + 2 ≤
        ∑ j : V, ((ftqacRecvList s dest r₀ j).map (fun v ↦ v ^ 2)).sum := by
    have hsum_split :
        ∀ f : V → ℤ, ∑ j : V, f j = f j₀ + ∑ j ∈ Finset.univ.erase j₀, f j := fun f ↦
      (Finset.add_sum_erase Finset.univ f (Finset.mem_univ j₀)).symm
    rw [hsum_split (fun j ↦ ((balancedTokenLoop (s'.y j r₀) (s'.z j)).map (fun u ↦ u ^ 2)).sum),
      hsum_split (fun j ↦ ((ftqacRecvList s dest r₀ j).map (fun v ↦ v ^ 2)).sum)]
    have hrest :
        ∑ j ∈ Finset.univ.erase j₀,
            ((balancedTokenLoop (s'.y j r₀) (s'.z j)).map (fun u ↦ u ^ 2)).sum ≤
          ∑ j ∈ Finset.univ.erase j₀,
            ((ftqacRecvList s dest r₀ j).map (fun v ↦ v ^ 2)).sum := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      obtain ⟨hlen, hsum, _, _, _⟩ := ftqacRecvList_spec G resetBounds s hz1 dest r₀ j
      exact sum_sq_balancedTokenLoop_le (s'.y j r₀) (hz'1 j)
        (ftqacRecvList s dest r₀ j) hlen hsum
    linarith
  have h2 := ftqacGraphStep_split_sum_sq s hz1 dest r₀
  zify
  dsimp only [ftqacCoordEnergy]
  rw [Nat.cast_sum, Nat.cast_sum,
    Finset.sum_congr rfl fun j _ ↦ Int.toNat_of_nonneg (sum_sq_balancedTokenLoop_nonneg _ _),
    Finset.sum_congr rfl fun i _ ↦ Int.toNat_of_nonneg (sum_sq_balancedTokenLoop_nonneg _ _)]
  linarith

private theorem ftqacTotalEnergy_step_le {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (resetBounds : Bool)
    (s : FtqacGraphState V ι) (hz1 : ∀ i, 1 ≤ s.z i) (dest : V → ℕ → V) :
    ftqacTotalEnergy (ftqacGraphStep G resetBounds s dest) ≤ ftqacTotalEnergy s :=
  Finset.sum_le_sum fun r _ ↦ ftqacCoordEnergy_step_le G resetBounds s hz1 dest r

private theorem ftqacTotalEnergy_step_add_two_le {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] (resetBounds : Bool)
    (s : FtqacGraphState V ι) (hz1 : ∀ i, 1 ≤ s.z i) (dest : V → ℕ → V) (r₀ : ι)
    {j₀ i₁ : V} {k₁ : ℕ} (hk₁ : k₁ < s.z i₁ - 1) (hdest : dest i₁ k₁ = j₀)
    (hdiff :
      balancedToken (s.y i₁ r₀) (s.z i₁) k₁ + 2 ≤
        balancedToken (s.y j₀ r₀) (s.z j₀) (s.z j₀ - 1) ∨
      balancedToken (s.y j₀ r₀) (s.z j₀) (s.z j₀ - 1) + 2 ≤
        balancedToken (s.y i₁ r₀) (s.z i₁) k₁) :
    ftqacTotalEnergy (ftqacGraphStep G resetBounds s dest) + 2 ≤ ftqacTotalEnergy s := by
  classical
  have hr₀ := ftqacCoordEnergy_step_add_two_le G resetBounds s hz1 dest r₀ hk₁ hdest hdiff
  have hrest :
      ∑ r ∈ Finset.univ.erase r₀,
          ftqacCoordEnergy (fun j ↦ (ftqacGraphStep G resetBounds s dest).y j r)
            (ftqacGraphStep G resetBounds s dest).z ≤
        ∑ r ∈ Finset.univ.erase r₀, ftqacCoordEnergy (fun i ↦ s.y i r) s.z :=
    Finset.sum_le_sum fun r _ ↦ ftqacCoordEnergy_step_le G resetBounds s hz1 dest r
  have hsplit : ∀ f : ι → ℕ, ∑ r : ι, f r = f r₀ + ∑ r ∈ Finset.univ.erase r₀, f r := fun f ↦
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ r₀)).symm
  dsimp only [ftqacTotalEnergy]
  rw [hsplit (fun r ↦ ftqacCoordEnergy (fun j ↦ (ftqacGraphStep G resetBounds s dest).y j r)
    (ftqacGraphStep G resetBounds s dest).z),
    hsplit (fun r ↦ ftqacCoordEnergy (fun i ↦ s.y i r) s.z)]
  omega

private theorem balancedToken_mem_interval (y : ℤ) {z k : ℕ} (hz : 1 ≤ z) (hk : k < z)
    {m M : ℤ} (hm : m ≤ Int.fdiv y (z : ℤ)) (hM : -Int.fdiv (-y) (z : ℤ) ≤ M) :
    m ≤ balancedToken y z k ∧ balancedToken y z k ≤ M :=
  ⟨hm.trans (fdiv_le_balancedToken y hz hk), (balancedToken_le_neg_fdiv_neg y hz hk).trans hM⟩

private theorem ftqacGraphStep_bounds {V ι : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (resetBounds : Bool)
    (s : FtqacGraphState V ι) (hz1 : ∀ i, 1 ≤ s.z i) (dest : V → ℕ → V) (r₀ : ι)
    {m M : ℤ} (hm : ∀ i, m ≤ Int.fdiv (s.y i r₀) (s.z i : ℤ))
    (hM : ∀ i, -Int.fdiv (-s.y i r₀) (s.z i : ℤ) ≤ M) :
    let s' := ftqacGraphStep G resetBounds s dest
    (∀ i, m ≤ Int.fdiv (s'.y i r₀) (s'.z i : ℤ)) ∧
      (∀ i, -Int.fdiv (-s'.y i r₀) (s'.z i : ℤ) ≤ M) := by
  intro s'
  have hz'1 : ∀ i, 1 ≤ s'.z i := fun i ↦ one_le_ftqacGraphStep_z G resetBounds s dest (hz1 i)
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨hlen, hsum, _, _, hmem⟩ := ftqacRecvList_spec G resetBounds s hz1 dest r₀ i
    have hL_ge : ∀ x ∈ ftqacRecvList s dest r₀ i, m ≤ x := by
      intro x hx
      rcases hmem x hx with rfl | ⟨i₁, k₁, hk₁, _, rfl⟩
      · exact (balancedToken_mem_interval (s.y i r₀) (hz1 i)
          (Nat.sub_lt (hz1 i) zero_lt_one) (hm i) (hM i)).1
      · exact (balancedToken_mem_interval (s.y i₁ r₀) (hz1 i₁)
          (by omega) (hm i₁) (hM i₁)).1
    have hsum_ge : (s'.z i : ℤ) * m ≤ s'.y i r₀ := by
      have hmul := list_sum_ge_mul (ftqacRecvList s dest r₀ i) m hL_ge
      rwa [hlen, hsum] at hmul
    have hzi : (0 : ℤ) < (s'.z i : ℤ) := by positivity [hz'1 i]
    rw [Int.fdiv_eq_ediv_of_nonneg _ hzi.le]
    exact Int.le_ediv_of_mul_le hzi (by linarith)
  · obtain ⟨hlen, hsum, _, _, hmem⟩ := ftqacRecvList_spec G resetBounds s hz1 dest r₀ i
    have hL_le : ∀ x ∈ ftqacRecvList s dest r₀ i, x ≤ M := by
      intro x hx
      rcases hmem x hx with rfl | ⟨i₁, k₁, hk₁, _, rfl⟩
      · exact (balancedToken_mem_interval (s.y i r₀) (hz1 i)
          (Nat.sub_lt (hz1 i) zero_lt_one) (hm i) (hM i)).2
      · exact (balancedToken_mem_interval (s.y i₁ r₀) (hz1 i₁)
          (by omega) (hm i₁) (hM i₁)).2
    have hsum_le : s'.y i r₀ ≤ (s'.z i : ℤ) * M := by
      have hmul := list_sum_le_mul (ftqacRecvList s dest r₀ i) M hL_le
      rwa [hlen, hsum] at hmul
    have hzi : (0 : ℤ) < (s'.z i : ℤ) := by positivity [hz'1 i]
    rw [Int.fdiv_eq_ediv_of_nonneg _ hzi.le]
    have hed := Int.le_ediv_of_mul_le hzi (by linarith : (-M) * (s'.z i : ℤ) ≤ -s'.y i r₀)
    linarith

private theorem ftqacGraphStep_preserve_nodeHigh {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] (resetBounds : Bool)
    (s : FtqacGraphState V ι) (hz1 : ∀ i, 1 ≤ s.z i) (dest : V → ℕ → V) (r₀ : ι)
    {M : ℤ} (hM : ∀ i, -Int.fdiv (-s.y i r₀) (s.z i : ℤ) ≤ M)
    (v : V) (hv_max : -Int.fdiv (-s.y v r₀) (s.z v : ℤ) = M) :
    let s' := ftqacGraphStep G resetBounds s dest
    ftqacTotalEnergy s' + 2 ≤ ftqacTotalEnergy s ∨
      -Int.fdiv (-s'.y v r₀) (s'.z v : ℤ) = M := by
  intro s'
  by_cases hdrop : ftqacTotalEnergy s' + 2 ≤ ftqacTotalEnergy s
  · exact Or.inl hdrop
  · right
    have hz'1 : ∀ i, 1 ≤ s'.z i := fun i ↦ one_le_ftqacGraphStep_z G resetBounds s dest (hz1 i)
    obtain ⟨hlen, hsum, hret, _, hmem⟩ := ftqacRecvList_spec G resetBounds s hz1 dest r₀ v
    have hv_ret : balancedToken (s.y v r₀) (s.z v) (s.z v - 1) = M := by
      rw [balancedToken_last_eq_neg_fdiv_neg (s.y v r₀) (hz1 v), hv_max]
    have hM_mem : M ∈ ftqacRecvList s dest r₀ v := hv_ret ▸ hret
    have hL_ge : ∀ x ∈ ftqacRecvList s dest r₀ v, M - 1 ≤ x := by
      intro x hx
      rcases hmem x hx with rfl | ⟨i₁, k₁, hk₁, hd, rfl⟩
      · omega
      · by_contra! hlt
        exact hdrop (ftqacTotalEnergy_step_add_two_le G resetBounds s hz1 dest r₀ hk₁ hd
          (Or.inl (by omega)))
    have hsum_ge : (s'.z v : ℤ) * (M - 1) + 1 ≤ s'.y v r₀ := by
      have hmul := list_sum_ge_mul_add_one_of_mem hM_mem hL_ge
      rwa [hlen, hsum] at hmul
    have hL_le : ∀ x ∈ ftqacRecvList s dest r₀ v, x ≤ M := by
      intro x hx
      rcases hmem x hx with rfl | ⟨i₁, k₁, hk₁, _, rfl⟩
      · omega
      · exact (balancedToken_mem_interval (s.y i₁ r₀) (hz1 i₁)
          (by omega) le_rfl (hM i₁)).2
    have hsum_le : s'.y v r₀ ≤ (s'.z v : ℤ) * M := by
      have hmul := list_sum_le_mul (ftqacRecvList s dest r₀ v) M hL_le
      rwa [hlen, hsum] at hmul
    have hzv : (0 : ℤ) < (s'.z v : ℤ) := by positivity [hz'1 v]
    have hlow_M : M ≤ -Int.fdiv (-s'.y v r₀) (s'.z v : ℤ) := by
      rw [Int.fdiv_eq_ediv_of_nonneg _ hzv.le]
      have hlt : -s'.y v r₀ < (-(M - 1)) * (s'.z v : ℤ) := by linarith
      have hed := Int.ediv_lt_of_lt_mul hzv hlt
      omega
    have hhigh_M : -Int.fdiv (-s'.y v r₀) (s'.z v : ℤ) ≤ M := by
      rw [Int.fdiv_eq_ediv_of_nonneg _ hzv.le]
      have hge : (-M) * (s'.z v : ℤ) ≤ -s'.y v r₀ := by linarith
      have hed := Int.le_ediv_of_mul_le hzv hge
      linarith
    omega

private theorem two_le_ftqacGraphStep_z_of_route {V ι : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (resetBounds : Bool)
    (s : FtqacGraphState V ι) (hz1 : ∀ i, 1 ≤ s.z i) (dest : V → ℕ → V)
    {a b : V} (ha : 2 ≤ s.z a) (hdest : dest a 0 = b) :
    2 ≤ (ftqacGraphStep G resetBounds s dest).z b := by
  rw [ftqacGraphStep_def]
  dsimp only
  have hret : (if 1 ≤ s.z b then 1 else 0) = 1 := by simp [hz1 b]
  have hmem_a : a ∈ (Finset.univ : Finset V) := Finset.mem_univ a
  have hmem_0 : 0 ∈ Finset.range (s.z a - 1) := Finset.mem_range.2 (by omega)
  have hsingle :
      1 ≤ ∑ k ∈ Finset.range (s.z a - 1), if dest a k = b then 1 else 0 := by
    refine (Finset.single_le_sum (f := fun k ↦ if dest a k = b then 1 else 0)
      (fun _ _ ↦ Nat.zero_le _) hmem_0).trans_eq' ?_
    simp [hdest]
  have hsum :
      1 ≤ ∑ i : V, ∑ k ∈ Finset.range (s.z i - 1), if dest i k = b then 1 else 0 :=
    hsingle.trans (Finset.single_le_sum
      (f := fun i ↦ ∑ k ∈ Finset.range (s.z i - 1), if dest i k = b then 1 else 0)
      (fun _ _ ↦ Nat.zero_le _) hmem_a)
  omega

private theorem ftqacGraphStep_propagate_nodeLow {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] (resetBounds : Bool)
    (s : FtqacGraphState V ι) (hz1 : ∀ i, 1 ≤ s.z i) (r₀ : ι)
    {m : ℤ} (hm : ∀ i, m ≤ Int.fdiv (s.y i r₀) (s.z i : ℤ))
    (a b : V) (ha_z : 2 ≤ s.z a) (ha_min : Int.fdiv (s.y a r₀) (s.z a : ℤ) = m) :
    let dest : V → ℕ → V := fun i k ↦ if i = a ∧ k = 0 then b else i
    let s' := ftqacGraphStep G resetBounds s dest
    ftqacTotalEnergy s' + 2 ≤ ftqacTotalEnergy s ∨
      (2 ≤ s'.z b ∧ Int.fdiv (s'.y b r₀) (s'.z b : ℤ) = m) := by
  intro dest s'
  by_cases hdrop : ftqacTotalEnergy s' + 2 ≤ ftqacTotalEnergy s
  · exact Or.inl hdrop
  · right
    have hz'b : 2 ≤ s'.z b :=
      two_le_ftqacGraphStep_z_of_route G resetBounds s hz1 dest ha_z (by simp [dest])
    refine ⟨hz'b, ?_⟩
    obtain ⟨hlen, hsum, _, hsent, hmem⟩ := ftqacRecvList_spec G resetBounds s hz1 dest r₀ b
    have ha_sent : balancedToken (s.y a r₀) (s.z a) 0 = m := by
      rw [balancedToken_zero_eq_fdiv (s.y a r₀) ha_z, ha_min]
    have hm_mem : m ∈ ftqacRecvList s dest r₀ b :=
      ha_sent ▸ hsent a 0 (Finset.mem_range.2 (by omega)) (by simp [dest])
    have hret_le : balancedToken (s.y b r₀) (s.z b) (s.z b - 1) ≤ m + 1 := by
      by_contra! hgt
      exact hdrop (ftqacTotalEnergy_step_add_two_le G resetBounds s hz1 dest r₀
        (j₀ := b) (i₁ := a) (k₁ := 0) (by omega) (by simp [dest]) (Or.inl (by omega)))
    have hb_high_le : -Int.fdiv (-s.y b r₀) (s.z b : ℤ) ≤ m + 1 := by
      rwa [← balancedToken_last_eq_neg_fdiv_neg (s.y b r₀) (hz1 b)]
    have hL_le : ∀ x ∈ ftqacRecvList s dest r₀ b, x ≤ m + 1 := by
      intro x hx
      rcases hmem x hx with rfl | ⟨i₁, k₁, hk₁, hd, rfl⟩
      · exact hret_le
      · by_cases hik : i₁ = a ∧ k₁ = 0
        · rw [hik.1, hik.2, ha_sent]
          omega
        · have hib : i₁ = b := by simpa [dest, hik] using hd
          subst hib
          exact (balancedToken_mem_interval (s.y i₁ r₀) (hz1 i₁)
            (by omega) le_rfl hb_high_le).2
    have hsum_le : s'.y b r₀ ≤ (s'.z b : ℤ) * (m + 1) - 1 := by
      have hmul := list_sum_le_mul_sub_one_of_mem hm_mem hL_le
      rwa [hlen, hsum] at hmul
    have hzb : (0 : ℤ) < (s'.z b : ℤ) := by positivity [hz'b]
    have hlow_le : Int.fdiv (s'.y b r₀) (s'.z b : ℤ) ≤ m := by
      rw [Int.fdiv_eq_ediv_of_nonneg _ hzb.le]
      have hlt : s'.y b r₀ < (m + 1) * (s'.z b : ℤ) := by linarith
      have hed := Int.ediv_lt_of_lt_mul hzb hlt
      omega
    have hm_le : m ≤ Int.fdiv (s'.y b r₀) (s'.z b : ℤ) := by
      have hL_ge : ∀ x ∈ ftqacRecvList s dest r₀ b, m ≤ x := by
        intro x hx
        rcases hmem x hx with rfl | ⟨i₁, k₁, hk₁, _, rfl⟩
        · exact (balancedToken_mem_interval (s.y b r₀) (hz1 b)
            (Nat.sub_lt (hz1 b) zero_lt_one) (hm b) le_rfl).1
        · exact (balancedToken_mem_interval (s.y i₁ r₀) (hz1 i₁)
            (by omega) (hm i₁) le_rfl).1
      have hsum_ge : (s'.z b : ℤ) * m ≤ s'.y b r₀ := by
        have hmul := list_sum_ge_mul (ftqacRecvList s dest r₀ b) m hL_ge
        rwa [hlen, hsum] at hmul
      rw [Int.fdiv_eq_ediv_of_nonneg _ hzb.le]
      exact Int.le_ediv_of_mul_le hzb (by linarith)
    omega

private theorem sum_range_ite_eq_singleton {V α : Type*} [Fintype V] [DecidableEq V]
    [AddCommMonoid α] (z : V → ℕ) (a u : V) (hau : a ≠ u)
    (ha_z : 2 ≤ z a) (hu_z : z u = 1) (f : V → ℕ → α) :
    (∑ i : V, ∑ k ∈ Finset.range (z i - 1),
      if (if i = a ∧ k = 0 then u else i) = u then f i k else 0) = f a 0 := by
  have hsingle : ∀ i : V,
      (∑ k ∈ Finset.range (z i - 1),
        if (if i = a ∧ k = 0 then u else i) = u then f i k else 0) =
        if i = a then f a 0 else 0 := by
    intro i
    split_ifs with hia
    · subst hia
      have h0 : 0 ∈ Finset.range (z i - 1) := Finset.mem_range.2 (by omega)
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk0
        simp [hk0, hau]
      · intro hmem
        exact False.elim (hmem h0)
    · refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hiu : i ≠ u := by
        intro rfl
        rw [hu_z] at hk
        simp at hk
      simp [hia, hiu]
  simp_rw [hsingle]
  simp

private theorem ftqacGraphStep_absorb_at_singleton {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] (resetBounds : Bool)
    (s : FtqacGraphState V ι) (hz1 : ∀ i, 1 ≤ s.z i) (r₀ : ι)
    {m : ℤ} (hm : ∀ i, m ≤ Int.fdiv (s.y i r₀) (s.z i : ℤ))
    (a u : V) (hau : a ≠ u) (ha_z : 2 ≤ s.z a) (hu_z : s.z u = 1) (hu_y : s.y u r₀ = m) :
    let dest : V → ℕ → V := fun i k ↦ if i = a ∧ k = 0 then u else i
    let s' := ftqacGraphStep G resetBounds s dest
    ftqacTotalEnergy s' + 2 ≤ ftqacTotalEnergy s ∨
      (2 ≤ s'.z u ∧ Int.fdiv (s'.y u r₀) (s'.z u : ℤ) = m) := by
  intro dest s'
  by_cases hdrop : ftqacTotalEnergy s' + 2 ≤ ftqacTotalEnergy s
  · exact Or.inl hdrop
  · right
    have hret1 : (if 1 ≤ s.z u then 1 else 0) = 1 := by simp [hu_z]
    have hret2 :
        (if 1 ≤ s.z u then balancedToken (s.y u r₀) (s.z u) (s.z u - 1) else s.y u r₀) =
          balancedToken (s.y u r₀) (s.z u) (s.z u - 1) := by
      simp [hu_z]
    have hzu2 : s'.z u = 2 := by
      dsimp only [s']
      rw [ftqacGraphStep_def]
      dsimp only
      rw [hret1, sum_range_ite_eq_singleton s.z a u hau ha_z hu_z (fun _ _ ↦ (1 : ℕ))]
    have hyu : s'.y u r₀ = m + balancedToken (s.y a r₀) (s.z a) 0 := by
      dsimp only [s']
      rw [ftqacGraphStep_def]
      dsimp only
      rw [hret2, sum_range_ite_eq_singleton s.z a u hau ha_z hu_z
        (fun i k ↦ balancedToken (s.y i r₀) (s.z i) k)]
      simp [hu_z, hu_y]
    set tok := balancedToken (s.y a r₀) (s.z a) 0
    have htok_ge : m ≤ tok := by
      dsimp only [tok]
      rw [balancedToken_zero_eq_fdiv (s.y a r₀) ha_z]
      exact hm a
    have htok_le : tok ≤ m + 1 := by
      by_contra! hgt
      have hret_u : balancedToken (s.y u r₀) (s.z u) (s.z u - 1) = m := by
        simp [hu_z, hu_y]
      exact hdrop (ftqacTotalEnergy_step_add_two_le G resetBounds s hz1 dest r₀
        (j₀ := u) (i₁ := a) (k₁ := 0) (by omega) (by simp [dest]) (Or.inr (by omega)))
    refine ⟨by omega, ?_⟩
    rw [hzu2, hyu, Int.fdiv_eq_ediv_of_nonneg _ (by norm_num)]
    have hed_ge : m ≤ (m + tok) / (2 : ℤ) := Int.le_ediv_of_mul_le (by norm_num) (by omega)
    have hed_lt : (m + tok) / (2 : ℤ) < m + 1 := Int.ediv_lt_of_lt_mul (by norm_num) (by omega)
    omega

private theorem ftqacGraphStep_idle_at_singleton {V ι : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (resetBounds : Bool)
    (s : FtqacGraphState V ι) (r₀ : ι) {m : ℤ}
    (a b u : V) (hau : a ≠ u) (hbu : b ≠ u) (hu_z : s.z u = 1) (hu_y : s.y u r₀ = m) :
    let dest : V → ℕ → V := fun i k ↦ if i = a ∧ k = 0 then b else i
    let s' := ftqacGraphStep G resetBounds s dest
    s'.z u = 1 ∧ s'.y u r₀ = m := by
  intro dest s'
  have hdest_ne : ∀ i : V, ∀ k ∈ Finset.range (s.z i - 1), dest i k ≠ u := by
    intro i k hk hd
    have hk_lt : k < s.z i - 1 := Finset.mem_range.1 hk
    dsimp only [dest] at hd
    split_ifs at hd with h
    · exact hbu hd
    · rw [hd, hu_z] at hk_lt
      omega
  have hz_sum :
      (∑ i : V, ∑ k ∈ Finset.range (s.z i - 1), if dest i k = u then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k hk ↦ by
      simp [hdest_ne i k hk]
  have hy_sum :
      (∑ i : V, ∑ k ∈ Finset.range (s.z i - 1),
        if dest i k = u then balancedToken (s.y i r₀) (s.z i) k else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k hk ↦ by
      simp [hdest_ne i k hk]
  have hret1 : (if 1 ≤ s.z u then 1 else 0) = 1 := by simp [hu_z]
  have hret2 :
      (if 1 ≤ s.z u then balancedToken (s.y u r₀) (s.z u) (s.z u - 1) else s.y u r₀) =
        balancedToken (s.y u r₀) (s.z u) (s.z u - 1) := by
    simp [hu_z]
  have _ := hau
  constructor
  · dsimp only [s']
    rw [ftqacGraphStep_def]
    dsimp only
    rw [hz_sum, hret1]
  · dsimp only [s']
    rw [ftqacGraphStep_def]
    dsimp only
    rw [hy_sum, hret2]
    simp [hu_z, hu_y]

private theorem exists_walk_seq_of_isWalkLen {V : Type*} {G : Digraph V}
    {k : ℕ} {start target : V} (hwalk : G.IsWalkLen (k + 1) start target) :
    ∃ p : ℕ → V, p 0 = start ∧ p (k + 1) = target ∧ ∀ t ≤ k, G.Adj (p t) (p (t + 1)) := by
  induction k generalizing start with
  | zero =>
    simp only [G.isWalkLen_succ, G.isWalkLen_zero] at hwalk
    rcases hwalk with ⟨w, hsw, rfl⟩
    refine ⟨fun t ↦ if t = 0 then start else w, rfl, rfl, fun t ht ↦ ?_⟩
    have ht0 : t = 0 := by omega
    subst ht0
    exact hsw
  | succ k ih =>
    rw [G.isWalkLen_succ] at hwalk
    rcases hwalk with ⟨w, hsw, hwt⟩
    obtain ⟨p, hp0, hpk, hpadj⟩ := ih hwt
    refine ⟨fun t ↦ if t = 0 then start else p (t - 1), rfl, by simpa using hpk, fun t ht ↦ ?_⟩
    rcases t with _ | t
    · simpa [hp0] using hsw
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      exact hpadj t (by omega)

private def ftqacRoundPrefix {V ι : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj]
    (s : FtqacGraphState V ι) (dest : ℕ → V → ℕ → V) : ℕ → FtqacGraphState V ι
  | 0 => s
  | t + 1 => ftqacGraphStep G (decide (t = 0)) (ftqacRoundPrefix G s dest t) (dest t)

private theorem ftqacRoundPrefix_eq_round {V ι : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj]
    (s : FtqacGraphState V ι) (dest : ℕ → V → ℕ → V) (D : ℕ) :
    ftqacRoundPrefix G s dest D = ftqacGraphRound G D s dest := by
  induction D with
  | zero => simp [ftqacRoundPrefix]
  | succ D ih =>
    dsimp only [ftqacRoundPrefix]
    rw [ih, ftqacGraphRound_succ]

private theorem ftqacRoundPrefix_one_le_z {V ι : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj]
    (s : FtqacGraphState V ι) (hz1 : ∀ i, 1 ≤ s.z i) (dest : ℕ → V → ℕ → V) (t : ℕ) :
    ∀ i, 1 ≤ (ftqacRoundPrefix G s dest t).z i := by
  induction t with
  | zero => exact hz1
  | succ t ih => exact fun i ↦ one_le_ftqacGraphStep_z G _ _ _ (ih i)

private theorem ftqacRoundPrefix_energy_le {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj]
    (s : FtqacGraphState V ι) (hz1 : ∀ i, 1 ≤ s.z i) (dest : ℕ → V → ℕ → V) (t : ℕ) :
    ftqacTotalEnergy (ftqacRoundPrefix G s dest t) ≤ ftqacTotalEnergy s := by
  induction t with
  | zero => rfl
  | succ t ih =>
    exact (ftqacTotalEnergy_step_le G _ _ (ftqacRoundPrefix_one_le_z G s hz1 dest t) _).trans ih

private theorem ftqacGraphRound_one_le_z {V ι : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj]
    (s : FtqacGraphState V ι) (hz1 : ∀ i, 1 ≤ s.z i) (dest : ℕ → V → ℕ → V) (D : ℕ) :
    ∀ i, 1 ≤ (ftqacGraphRound G D s dest).z i := by
  rw [← ftqacRoundPrefix_eq_round]
  exact ftqacRoundPrefix_one_le_z G s hz1 dest D

private theorem ftqacGraphRound_energy_le {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj]
    (s : FtqacGraphState V ι) (hz1 : ∀ i, 1 ≤ s.z i) (dest : ℕ → V → ℕ → V) (D : ℕ) :
    ftqacTotalEnergy (ftqacGraphRound G D s dest) ≤ ftqacTotalEnergy s := by
  rw [← ftqacRoundPrefix_eq_round]
  exact ftqacRoundPrefix_energy_le G s hz1 dest D

private def walkRoute {V : Type*} [DecidableEq V] (k : ℕ) (p : ℕ → V) : ℕ → V → ℕ → V :=
  fun t i m_idx ↦
    if t ≤ k then if i = p t then if m_idx = 0 then p (t + 1) else i else i else i

private theorem walkRoute_valid {V : Type*} [DecidableEq V] {G : Digraph V} {k : ℕ} {p : ℕ → V}
    (hpadj : ∀ t ≤ k, G.Adj (p t) (p (t + 1))) :
    ∀ t i m_idx, walkRoute k p t i m_idx = i ∨ G.Adj i (walkRoute k p t i m_idx) := by
  intro t i m_idx
  dsimp only [walkRoute]
  split_ifs with h1 h2 _
  · exact Or.inr (h2 ▸ hpadj t h1)
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl

private theorem ftqacGraphStep_walk_inv {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (resetBounds : Bool)
    (s₀ cur : FtqacGraphState V ι) (hcur1 : ∀ i, 1 ≤ cur.z i)
    (hcur_le : ftqacTotalEnergy cur ≤ ftqacTotalEnergy s₀)
    (r₀ : ι) (m M : ℤ) (v a b : V)
    (hm_t : ∀ i, m ≤ Int.fdiv (cur.y i r₀) (cur.z i : ℤ))
    (hM_t : ∀ i, -Int.fdiv (-cur.y i r₀) (cur.z i : ℤ) ≤ M)
    (hv_t : -Int.fdiv (-cur.y v r₀) (cur.z v : ℤ) = M)
    (haz_t : 2 ≤ cur.z a) (ham_t : Int.fdiv (cur.y a r₀) (cur.z a : ℤ) = m) :
    let dest_t : V → ℕ → V := fun i k ↦ if i = a ∧ k = 0 then b else i
    let next := ftqacGraphStep G resetBounds cur dest_t
    ftqacTotalEnergy next + 2 ≤ ftqacTotalEnergy s₀ ∨
      ((∀ i, m ≤ Int.fdiv (next.y i r₀) (next.z i : ℤ)) ∧
       (∀ i, -Int.fdiv (-next.y i r₀) (next.z i : ℤ) ≤ M) ∧
       -Int.fdiv (-next.y v r₀) (next.z v : ℤ) = M ∧
       2 ≤ next.z b ∧
       Int.fdiv (next.y b r₀) (next.z b : ℤ) = m) := by
  intro dest_t next
  have hb := ftqacGraphStep_bounds G resetBounds cur hcur1 dest_t r₀ hm_t hM_t
  have hv := ftqacGraphStep_preserve_nodeHigh G resetBounds cur hcur1 dest_t r₀ hM_t v hv_t
  have hp := ftqacGraphStep_propagate_nodeLow G resetBounds cur hcur1 r₀ hm_t a b haz_t ham_t
  rcases hv with hdrop_v | hv_next
  · exact Or.inl (Nat.le_trans hdrop_v hcur_le)
  · rcases hp with hdrop_p | ⟨hz_next, hm_next⟩
    · exact Or.inl (Nat.le_trans hdrop_p hcur_le)
    · exact Or.inr ⟨hb.1, hb.2, hv_next, hz_next, hm_next⟩

private theorem ftqacGraphRound_walk_drop_of_nodeLow {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    {D : ℕ} (hG : G.IsStronglyConnectedWithin D)
    (s : FtqacGraphState V ι) (hz1 : ∀ i, 1 ≤ s.z i) (r₀ : ι) {m M : ℤ}
    (hm : ∀ i, m ≤ Int.fdiv (s.y i r₀) (s.z i : ℤ))
    (hM : ∀ i, -Int.fdiv (-s.y i r₀) (s.z i : ℤ) ≤ M)
    (u v : V) (hu_z : 2 ≤ s.z u) (hu_min : Int.fdiv (s.y u r₀) (s.z u : ℤ) = m)
    (hv_max : -Int.fdiv (-s.y v r₀) (s.z v : ℤ) = M) (hmM : m + 2 ≤ M) :
    ∃ dest : ℕ → V → ℕ → V,
      (∀ t i k, dest t i k = i ∨ G.Adj i (dest t i k)) ∧
      ftqacTotalEnergy (ftqacGraphRound G D s dest) + 2 ≤ ftqacTotalEnergy s := by
  classical
  have hG' := hG
  rw [G.isStronglyConnectedWithin_def D] at hG'
  have hD1 : 1 ≤ D := hG'.2.1
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, D = k + 1 := ⟨D - 1, by omega⟩
  obtain ⟨p, hp0, hpk, hpadj⟩ := exists_walk_seq_of_isWalkLen (hG'.2.2 u v)
  refine ⟨walkRoute k p, walkRoute_valid hpadj, ?_⟩
  have hinv : ∀ t ≤ k + 1,
      let cur := ftqacRoundPrefix G s (walkRoute k p) t
      ftqacTotalEnergy cur + 2 ≤ ftqacTotalEnergy s ∨
        ((∀ i, m ≤ Int.fdiv (cur.y i r₀) (cur.z i : ℤ)) ∧
         (∀ i, -Int.fdiv (-cur.y i r₀) (cur.z i : ℤ) ≤ M) ∧
         -Int.fdiv (-cur.y v r₀) (cur.z v : ℤ) = M ∧
         2 ≤ cur.z (p t) ∧
         Int.fdiv (cur.y (p t) r₀) (cur.z (p t) : ℤ) = m) := by
    intro t
    induction t with
    | zero => exact fun _ ↦ Or.inr ⟨hm, hM, hv_max, hp0 ▸ hu_z, hp0 ▸ hu_min⟩
    | succ t ih =>
      intro ht
      have htk : t ≤ k := by omega
      rcases ih (by omega) with hdrop | ⟨hm_t, hM_t, hv_t, hpz_t, hpm_t⟩
      · exact Or.inl (by
          dsimp only [ftqacRoundPrefix]
          have hstep := ftqacTotalEnergy_step_le G (decide (t = 0))
            (ftqacRoundPrefix G s (walkRoute k p) t)
            (ftqacRoundPrefix_one_le_z G s hz1 (walkRoute k p) t) (walkRoute k p t)
          exact Nat.le_trans (Nat.add_le_add_right hstep 2) hdrop)
      · have hdest_t :
            walkRoute k p t = fun i m_idx ↦ if i = p t ∧ m_idx = 0 then p (t + 1) else i := by
          ext i m_idx
          dsimp only [walkRoute]
          split_ifs <;> simp_all
        have hstep := ftqacGraphStep_walk_inv G (decide (t = 0)) s
          (ftqacRoundPrefix G s (walkRoute k p) t)
          (ftqacRoundPrefix_one_le_z G s hz1 (walkRoute k p) t)
          (ftqacRoundPrefix_energy_le G s hz1 (walkRoute k p) t)
          r₀ m M v (p t) (p (t + 1)) hm_t hM_t hv_t hpz_t hpm_t
        rw [← hdest_t] at hstep
        exact hstep
  have hfinal := hinv (k + 1) le_rfl
  rw [ftqacRoundPrefix_eq_round] at hfinal
  rcases hfinal with hdrop | ⟨_, _, hv_end, hz_end, hm_end⟩
  · exact hdrop
  · rw [hpk] at hz_end hm_end
    set s₁ := ftqacGraphRound G (k + 1) s (walkRoute k p)
    have hle := neg_fdiv_neg_le_fdiv_add_one (s₁.y v r₀) (by omega : 1 ≤ s₁.z v)
    change -Int.fdiv (-s₁.y v r₀) (s₁.z v : ℤ) = M at hv_end
    change Int.fdiv (s₁.y v r₀) (s₁.z v : ℤ) = m at hm_end
    omega

private theorem ftqacGraphRound_two_round_progress {V ι : Type*} [Fintype V] [Nonempty V]
    [Fintype ι] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    {D : ℕ} (hG : G.IsStronglyConnectedWithin D)
    (s : FtqacGraphState V ι) (hz1 : ∀ i, 1 ≤ s.z i)
    (hzsum : ∑ i : V, s.z i = 2 * Fintype.card V) :
    ∃ dest₁ dest₂ : ℕ → V → ℕ → V,
      (∀ t i k, dest₁ t i k = i ∨ G.Adj i (dest₁ t i k)) ∧
      (∀ t i k, dest₂ t i k = i ∨ G.Adj i (dest₂ t i k)) ∧
      ((∀ i r, (ftqacGraphRound G D s dest₁).upper i r -
          (ftqacGraphRound G D s dest₁).lower i r ≤ 1) ∨
        ftqacTotalEnergy (ftqacGraphRound G D (ftqacGraphRound G D s dest₁) dest₂) + 2 ≤
          ftqacTotalEnergy s) := by
  classical
  let selfDest : ℕ → V → ℕ → V := fun _ i _ ↦ i
  have hself_valid : ∀ t i k, selfDest t i k = i ∨ G.Adj i (selfDest t i k) :=
    fun _ _ _ ↦ Or.inl rfl
  by_cases hstop :
      ∀ i r, (ftqacGraphRound G D s selfDest).upper i r -
        (ftqacGraphRound G D s selfDest).lower i r ≤ 1
  · exact ⟨selfDest, selfDest, hself_valid, hself_valid, Or.inl hstop⟩
  · push Not at hstop
    rcases hstop with ⟨i₀, r₀, hgap⟩
    have hbounds := ftqacGraphRound_bounds_consensus G hG s hz1 selfDest i₀ r₀
    set M : ℤ :=
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ -Int.fdiv (-s.y j r₀) (s.z j : ℤ))
    set m : ℤ :=
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ Int.fdiv (s.y j r₀) (s.z j : ℤ))
    have hmM : m + 2 ≤ M := by
      rw [hbounds.1, hbounds.2.1] at hgap
      omega
    obtain ⟨v, _, hv_max⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j ↦ -Int.fdiv (-s.y j r₀) (s.z j : ℤ))
    obtain ⟨u, _, hu_min⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun j ↦ Int.fdiv (s.y j r₀) (s.z j : ℤ))
    have hM_all : ∀ j, -Int.fdiv (-s.y j r₀) (s.z j : ℤ) ≤ M :=
      fun j ↦ Finset.le_sup' (fun u' ↦ -Int.fdiv (-s.y u' r₀) (s.z u' : ℤ)) (Finset.mem_univ j)
    have hm_all : ∀ j, m ≤ Int.fdiv (s.y j r₀) (s.z j : ℤ) :=
      fun j ↦ Finset.inf'_le (fun u' ↦ Int.fdiv (s.y u' r₀) (s.z u' : ℤ)) (Finset.mem_univ j)
    by_cases huz2 : 2 ≤ s.z u
    · obtain ⟨dest₁, hdest₁, hdrop₁⟩ :=
        ftqacGraphRound_walk_drop_of_nodeLow G hG s hz1 r₀ hm_all hM_all u v huz2 hu_min.symm
          hv_max.symm hmM
      have hs₁_z1 := ftqacGraphRound_one_le_z G s hz1 dest₁ D
      have hs₁_le := ftqacGraphRound_energy_le G (ftqacGraphRound G D s dest₁) hs₁_z1 selfDest D
      exact ⟨dest₁, selfDest, hdest₁, hself_valid,
        Or.inr (Nat.le_trans (Nat.add_le_add_right hs₁_le 2) hdrop₁)⟩
    · have huz1 : s.z u = 1 := by
        have h1 := hz1 u
        omega
      have huy : s.y u r₀ = m := by
        have hdiv1 : Int.fdiv (s.y u r₀) ((1 : ℕ) : ℤ) = s.y u r₀ := by simp
        have hu_min' := hu_min.symm
        rwa [huz1, hdiv1] at hu_min'
      have hex_w : ∃ w : V, 2 ≤ s.z w := by
        by_contra! hall1
        have hsum_le : ∑ i : V, s.z i ≤ Fintype.card V := by
          calc ∑ i : V, s.z i
              ≤ ∑ _i : V, 1 := Finset.sum_le_sum fun i _ ↦ Nat.lt_succ_iff.1 (hall1 i)
            _ = Fintype.card V := by simp
        have hcard : 0 < Fintype.card V := Fintype.card_pos
        omega
      rcases hex_w with ⟨w, hwz2⟩
      have hG' := hG
      rw [G.isStronglyConnectedWithin_def D] at hG'
      have hD1 : 1 ≤ D := hG'.2.1
      obtain ⟨k, hkD⟩ : ∃ k : ℕ, D = k + 1 := ⟨D - 1, by omega⟩
      obtain ⟨q, hq0, hqk, hqadj⟩ := exists_walk_seq_of_isWalkLen (hkD ▸ hG'.2.2 w u)
      let dest₁ := walkRoute k q
      have hdest₁ : ∀ t i m_idx, dest₁ t i m_idx = i ∨ G.Adj i (dest₁ t i m_idx) :=
        walkRoute_valid hqadj
      have hinv : ∀ t ≤ k + 1,
          let cur := ftqacRoundPrefix G s dest₁ t
          ftqacTotalEnergy cur + 2 ≤ ftqacTotalEnergy s ∨
            ((∀ i, m ≤ Int.fdiv (cur.y i r₀) (cur.z i : ℤ)) ∧
             (∀ i, -Int.fdiv (-cur.y i r₀) (cur.z i : ℤ) ≤ M) ∧
             -Int.fdiv (-cur.y v r₀) (cur.z v : ℤ) = M ∧
             2 ≤ cur.z (q t) ∧
             Int.fdiv (cur.y (q t) r₀) (cur.z (q t) : ℤ) = m) ∨
            ((∀ i, m ≤ Int.fdiv (cur.y i r₀) (cur.z i : ℤ)) ∧
             (∀ i, -Int.fdiv (-cur.y i r₀) (cur.z i : ℤ) ≤ M) ∧
             -Int.fdiv (-cur.y v r₀) (cur.z v : ℤ) = M ∧
             2 ≤ cur.z (q t) ∧ cur.z u = 1 ∧ cur.y u r₀ = m) := by
        intro t
        induction t with
        | zero =>
          exact fun _ ↦ Or.inr (Or.inr ⟨hm_all, hM_all, hv_max.symm, hq0 ▸ hwz2, huz1, huy⟩)
        | succ t ih =>
          intro ht
          have htk : t ≤ k := by omega
          set cur := ftqacRoundPrefix G s dest₁ t
          have hcur1 := ftqacRoundPrefix_one_le_z G s hz1 dest₁ t
          have hcur_le := ftqacRoundPrefix_energy_le G s hz1 dest₁ t
          have hdest_t :
              dest₁ t = fun i m_idx ↦ if i = q t ∧ m_idx = 0 then q (t + 1) else i := by
            ext i m_idx
            dsimp only [dest₁, walkRoute]
            split_ifs <;> simp_all
          rcases ih (by omega) with hdrop | ⟨hm_t, hM_t, hv_t, hqz_t, hqm_t⟩ |
              ⟨hm_t, hM_t, hv_t, hqz_t, huz_t, huy_t⟩
          · exact Or.inl (by
              dsimp only [ftqacRoundPrefix]
              have hstep := ftqacTotalEnergy_step_le G (decide (t = 0)) cur hcur1 (dest₁ t)
              exact Nat.le_trans (Nat.add_le_add_right hstep 2) hdrop)
          · have hstep := ftqacGraphStep_walk_inv G (decide (t = 0)) s cur hcur1 hcur_le
              r₀ m M v (q t) (q (t + 1)) hm_t hM_t hv_t hqz_t hqm_t
            rw [← hdest_t] at hstep
            rcases hstep with hdrop_s | hinv_s
            · exact Or.inl hdrop_s
            · exact Or.inr (Or.inl hinv_s)
          · have hb := ftqacGraphStep_bounds G (decide (t = 0)) cur hcur1 (dest₁ t) r₀ hm_t hM_t
            have hv := ftqacGraphStep_preserve_nodeHigh G (decide (t = 0)) cur hcur1 (dest₁ t) r₀
              hM_t v hv_t
            have hqtu : q t ≠ u := by
              intro heq
              rw [heq] at hqz_t
              omega
            rcases hv with hdrop_v | hv_next
            · exact Or.inl (by dsimp only [ftqacRoundPrefix]; exact Nat.le_trans hdrop_v hcur_le)
            · by_cases hqu_next : q (t + 1) = u
              · have habs := ftqacGraphStep_absorb_at_singleton G (decide (t = 0)) cur hcur1 r₀
                  hm_t (q t) u hqtu hqz_t huz_t huy_t
                have hdest_u : dest₁ t = fun i m_idx ↦ if i = q t ∧ m_idx = 0 then u else i := by
                  rw [hdest_t, hqu_next]
                rw [← hdest_u] at habs
                rcases habs with hdrop_a | ⟨hz_u', hm_u'⟩
                · exact Or.inl (by
                    dsimp only [ftqacRoundPrefix]
                    exact Nat.le_trans hdrop_a hcur_le)
                · refine Or.inr (Or.inl ⟨hb.1, hb.2, hv_next, ?_, ?_⟩)
                  · dsimp only [ftqacRoundPrefix]; rwa [hqu_next]
                  · dsimp only [ftqacRoundPrefix]; rwa [hqu_next]
              · have hidle := ftqacGraphStep_idle_at_singleton G (decide (t = 0)) cur r₀
                  (q t) (q (t + 1)) u hqtu hqu_next huz_t huy_t
                rw [← hdest_t] at hidle
                have hz_q' := two_le_ftqacGraphStep_z_of_route G (decide (t = 0)) cur hcur1
                  (dest₁ t) (b := q (t + 1)) hqz_t (by
                    dsimp only [dest₁, walkRoute]
                    split_ifs <;> simp_all)
                exact Or.inr (Or.inr ⟨hb.1, hb.2, hv_next, hz_q', hidle.1, hidle.2⟩)
      have hfinal := hinv (k + 1) le_rfl
      rw [← hkD, ftqacRoundPrefix_eq_round] at hfinal
      set s₁ := ftqacGraphRound G D s dest₁
      have hs₁_z1 := ftqacGraphRound_one_le_z G s hz1 dest₁ D
      have hs₁_le := ftqacGraphRound_energy_le G s hz1 dest₁ D
      rcases hfinal with hdrop₁ | ⟨hm₁, hM₁, hv₁, hqz₁, hqm₁⟩ | ⟨_, _, _, hqz₁, huz₁, _⟩
      · have hs₂_le := ftqacGraphRound_energy_le G s₁ hs₁_z1 selfDest D
        exact ⟨dest₁, selfDest, hdest₁, hself_valid,
          Or.inr (Nat.le_trans (Nat.add_le_add_right hs₂_le 2) hdrop₁)⟩
      · rw [hkD, hqk] at hqz₁ hqm₁
        obtain ⟨dest₂, hdest₂, hdrop₂⟩ :=
          ftqacGraphRound_walk_drop_of_nodeLow G hG s₁ hs₁_z1 r₀ hm₁ hM₁ u v hqz₁ hqm₁ hv₁ hmM
        exact ⟨dest₁, dest₂, hdest₁, hdest₂, Or.inr (Nat.le_trans hdrop₂ hs₁_le)⟩
      · rw [hkD, hqk] at hqz₁
        omega

/-- Universal finite-time reachability of FTQAC: for every nonempty finite vertex set `V`,
finite coordinate set `ι`, strongly connected digraph `G` with diameter bound `D ≥ 1`, and
integer inputs `ρ : V → ι → ℤ`, there exist a round index `R` and graph-respecting routing maps
achieving the stopping criterion `∀ i r, upper i r - lower i r ≤ 1`. -/
theorem exists_ftqacGraphRun_stopping {V ι : Type*} [Fintype V] [Nonempty V] [Finite ι]
    [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    {D : ℕ} (hG : G.IsStronglyConnectedWithin D) (ρ : V → ι → ℤ) :
    ∃ (R : ℕ) (dest : ℕ → ℕ → V → ℕ → V),
      (∀ m t i k, dest m t i k = i ∨ G.Adj i (dest m t i k)) ∧
      (∀ (i : V) (r : ι),
        (ftqacGraphRun G D ρ dest (R + 1)).upper i r -
          (ftqacGraphRun G D ρ dest (R + 1)).lower i r ≤ 1) := by
  classical
  cases nonempty_fintype ι
  let selfDest : ℕ → V → ℕ → V := fun _ i _ ↦ i
  have hself_valid : ∀ t i k, selfDest t i k = i ∨ G.Adj i (selfDest t i k) :=
    fun _ _ _ ↦ Or.inl rfl
  let GoodPair : FtqacGraphState V ι → (ℕ → V → ℕ → V) × (ℕ → V → ℕ → V) → Prop :=
    fun s p ↦
      (∀ t i k, p.1 t i k = i ∨ G.Adj i (p.1 t i k)) ∧
      (∀ t i k, p.2 t i k = i ∨ G.Adj i (p.2 t i k)) ∧
      ((∀ i, 1 ≤ s.z i) → (∑ i : V, s.z i = 2 * Fintype.card V) →
        (∀ i r, (ftqacGraphRound G D s p.1).upper i r -
          (ftqacGraphRound G D s p.1).lower i r ≤ 1) ∨
        ftqacTotalEnergy (ftqacGraphRound G D (ftqacGraphRound G D s p.1) p.2) + 2 ≤
          ftqacTotalEnergy s)
  have hgood : ∀ s, ∃ p, GoodPair s p := by
    intro s
    by_cases hs : (∀ i, 1 ≤ s.z i) ∧ ∑ i : V, s.z i = 2 * Fintype.card V
    · obtain ⟨d₁, d₂, hd₁, hd₂, hprog⟩ :=
        ftqacGraphRound_two_round_progress G hG s hs.1 hs.2
      exact ⟨(d₁, d₂), hd₁, hd₂, fun _ _ ↦ hprog⟩
    · refine ⟨(selfDest, selfDest), hself_valid, hself_valid, fun h1 h2 ↦ ?_⟩
      exact False.elim (hs ⟨h1, h2⟩)
  let stepPair : FtqacGraphState V ι → (ℕ → V → ℕ → V) × (ℕ → V → ℕ → V) :=
    fun s ↦ Classical.choose (hgood s)
  have hstepPair_spec : ∀ s, GoodPair s (stepPair s) :=
    fun s ↦ Classical.choose_spec (hgood s)
  let macroState : ℕ → FtqacGraphState V ι :=
    Nat.rec (ftqacGraphInit ρ) fun _ acc ↦
      ftqacGraphRound G D (ftqacGraphRound G D acc (stepPair acc).1) (stepPair acc).2
  let dest : ℕ → ℕ → V → ℕ → V := fun m ↦
    if m % 2 = 0 then (stepPair (macroState (m / 2))).1 else (stepPair (macroState (m / 2))).2
  have hdest_valid : ∀ m t i k, dest m t i k = i ∨ G.Adj i (dest m t i k) := by
    intro m t i k
    dsimp only [dest]
    split_ifs
    · exact (hstepPair_spec _).1 t i k
    · exact (hstepPair_spec _).2.1 t i k
  have hrun_even : ∀ q : ℕ, ftqacGraphRun G D ρ dest (2 * q) = macroState q := by
    intro q
    induction q with
    | zero => simp [macroState]
    | succ q ih =>
      have hev : (2 * q) % 2 = 0 := by omega
      have hdiv_ev : (2 * q) / 2 = q := by omega
      have hdiv_od : (2 * q + 1) / 2 = q := by omega
      have hd0 : dest (2 * q) = (stepPair (macroState q)).1 := by
        simp [dest, hev, hdiv_ev]
      have hd1 : dest (2 * q + 1) = (stepPair (macroState q)).2 := by
        simp [dest, hdiv_od]
      rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega,
        ftqacGraphRun_succ, ftqacGraphRun_succ, ih, hd0, hd1]
  have hrun_odd : ∀ q : ℕ,
      ftqacGraphRun G D ρ dest (2 * q + 1) =
        ftqacGraphRound G D (macroState q) (stepPair (macroState q)).1 := by
    intro q
    have hev : (2 * q) % 2 = 0 := by omega
    have hdiv_ev : (2 * q) / 2 = q := by omega
    have hd0 : dest (2 * q) = (stepPair (macroState q)).1 := by
      simp [dest, hev, hdiv_ev]
    rw [ftqacGraphRun_succ, hrun_even q, hd0]
  have hex_q : ∃ q : ℕ,
      ∀ i r, (ftqacGraphRun G D ρ dest (2 * q + 1)).upper i r -
        (ftqacGraphRun G D ρ dest (2 * q + 1)).lower i r ≤ 1 := by
    by_contra! hno_stop
    have henergy_dec : ∀ q : ℕ,
        ftqacTotalEnergy (macroState (q + 1)) + 2 ≤ ftqacTotalEnergy (macroState q) := by
      intro q
      have hcons := ftqacGraphRun_sum_conservation G D ρ dest (2 * q)
      rw [hrun_even q] at hcons
      rcases (hstepPair_spec (macroState q)).2.2 hcons.2.2 hcons.2.1 with hstop_q | hdrop_q
      · rw [← hrun_odd q] at hstop_q
        rcases hno_stop q with ⟨i, r, hlt⟩
        have hle := hstop_q i r
        omega
      · exact hdrop_q
    have henergy_bound : ∀ q : ℕ,
        ftqacTotalEnergy (macroState q) + 2 * q ≤ ftqacTotalEnergy (macroState 0) := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        have hstep := henergy_dec q
        omega
    have hcontr := henergy_bound (ftqacTotalEnergy (macroState 0) + 1)
    omega
  rcases hex_q with ⟨q, hq⟩
  exact ⟨2 * q, dest, hdest_valid, hq⟩

/-- Combined finite-time FTQAC consensus and Euclidean accuracy guarantee: for any strongly
connected digraph `G` with diameter bound `D ≥ 1`, positive quantization level `0 < Δ`, and
real node vectors `zVec : V → EuclideanSpace ℝ ι`, there exist a round index `R : ℕ` and
graph-respecting routing maps `dest` whose stopping state produces identical consensus vectors
`x i` across all nodes within `[0, Δ]` below the quantized empirical average and within
`2 * √|ι| * Δ` of the unquantized empirical average. -/
theorem exists_ftqacGraphConsensus_output
    {V ι : Type*} [Fintype V] [Nonempty V] [Fintype ι] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {D : ℕ} (hG : G.IsStronglyConnectedWithin D)
    {Δ : ℝ} (hΔ : 0 < Δ) (zVec : V → EuclideanSpace ℝ ι) :
    ∃ (R : ℕ) (dest : ℕ → ℕ → V → ℕ → V),
      (∀ m t i k, dest m t i k = i ∨ G.Adj i (dest m t i k)) ∧
      let ρ : V → ι → ℤ := fun j r ↦ Int.floor (zVec j r / Δ)
      let s := ftqacGraphRun G D ρ dest (R + 1)
      let x : V → EuclideanSpace ℝ ι := fun i ↦ WithLp.toLp 2 (fun r ↦ (s.lower i r : ℝ) * Δ)
      (∀ i j : V, x i = x j) ∧
        (∀ (i : V) (r : ι),
          0 ≤ ((1 : ℝ) / Fintype.card V) * ∑ j : V, midTreadQuant Δ (zVec j r) - x i r ∧
            ((1 : ℝ) / Fintype.card V) * ∑ j : V, midTreadQuant Δ (zVec j r) - x i r ≤ Δ) ∧
        (∀ i : V,
          ‖x i - ((1 : ℝ) / Fintype.card V) • ∑ j : V, zVec j‖ ≤
            2 * Real.sqrt (Fintype.card ι) * Δ) := by
  obtain ⟨R, dest, hdest, hstop⟩ :=
    exists_ftqacGraphRun_stopping G hG (fun j r ↦ Int.floor (zVec j r / Δ))
  refine ⟨R, dest, hdest, ?_⟩
  exact ftqacGraphRun_stopping_consensus_and_accuracy G hG hΔ zVec dest R
    ⟨Classical.arbitrary V, fun r ↦ hstop (Classical.arbitrary V) r⟩

/-- Concrete multi-round termination witness on the asymmetric directed $3$-cycle
`Digraph.directedThreeCycle` ($D = 2$) with heterogeneous vectors in `EuclideanSpace ℝ (Fin 2)`
whose initial integer spread exceeds $1$ ($M - m = 10 > 1$). -/
theorem exists_ftqacGraphConsensus_directedThreeCycle_witness :
    let zVec : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![0, 10], WithLp.toLp 2 ![5, 0], WithLp.toLp 2 ![10, 5]]
    ∃ (R : ℕ) (dest : ℕ → ℕ → Fin 3 → ℕ → Fin 3),
      (∀ m t i k, dest m t i k = i ∨ Digraph.directedThreeCycle.Adj i (dest m t i k)) ∧
      let ρ : Fin 3 → Fin 2 → ℤ := fun j r ↦ Int.floor (zVec j r / 1)
      let s := ftqacGraphRun Digraph.directedThreeCycle 2 ρ dest (R + 1)
      let x : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦ WithLp.toLp 2 (fun r ↦ (s.lower i r : ℝ))
      (∀ i j : Fin 3, x i = x j) ∧
        (∀ i : Fin 3,
          ‖x i - ((1 : ℝ) / 3) • ∑ j : Fin 3, zVec j‖ ≤ 2 * Real.sqrt 2) := by
  intro zVec
  obtain ⟨R, dest, hdest, hcons⟩ := exists_ftqacGraphConsensus_output Digraph.directedThreeCycle
    Digraph.isStronglyConnectedWithin_directedThreeCycle zero_lt_one zVec
  refine ⟨R, dest, hdest, ?_⟩
  rcases hcons with ⟨hsame, _, hnorm⟩
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · simpa using hsame i j
  · simpa using hnorm i

end FtqacTermination

end Optimization

end
