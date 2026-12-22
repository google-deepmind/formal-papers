module

public import PaperLib.Combinatorics.SimpleGraph.Pancake.Basic

import Mathlib.Tactic.FinCases

/-!
# Pancyclicity and Hamiltonian-Connectedness Base Case for `P_4`

This module defines prefix-reversal flip-list realizations (`Equiv.Perm.prefixRevProd`,
`SimpleGraph.pancakeWalkOfFlips`) and verifies the four inductive base properties of the
`4`-pancake graph `SimpleGraph.pancakeGraph 4` (`24` vertices) by fast tuple verification:

1. **Hamiltonian-connectedness near full length (`exists_isPath_pancakeGraph_four_of_ne`)**: for
   every `w ≠ 1` and `20 ≤ l ≤ 23`, there is a simple path `1 → w` of length `l`.
2. **Identity-preserving paths (`exists_isPath_pancakeGraph_four_apply_zero`)**: for every
   `3 ≤ l ≤ 23`, there is a simple path of length `l` from `1` to some `w ≠ 1` with `w 0 = 0`.
3. **First-entry steering paths (`exists_isPath_pancakeGraph_four_apply_ne_zero`)**: for every
   `j ≠ 0` and `1 ≤ l ≤ 23`, there is a simple path of length `l` from `1` to some `w` with
   `w 0 = j`.
4. **Pancyclicity (`exists_isCycle_pancakeGraph_four`)**: simple cycles of every length
   `6 ≤ L ≤ 24`.

## Main declarations

* `Equiv.Perm.prefixRevProd`, `Equiv.Perm.prefixRevProd_nil`, `Equiv.Perm.prefixRevProd_cons`,
  `SimpleGraph.pancakeWalkOfFlips`, `SimpleGraph.pancakeWalkOfFlips_nil`,
  `SimpleGraph.pancakeWalkOfFlips_cons`, `SimpleGraph.length_pancakeWalkOfFlips`: realization of
  prefix-reversal flip lists as walks in `SimpleGraph.pancakeGraph n`.
* `SimpleGraph.exists_isPath_pancakeGraph_four_of_ne`: simple paths `1 → w` in `pancakeGraph 4`
  for `w ≠ 1` and `20 ≤ l ≤ 23`.
* `SimpleGraph.exists_isPath_pancakeGraph_four_apply_zero`: simple paths `1 → w` (`w ≠ 1`,
  `w 0 = 0`) in `pancakeGraph 4` for `3 ≤ l ≤ 23`.
* `SimpleGraph.exists_isPath_pancakeGraph_four_apply_ne_zero`: simple paths `1 → w` (`w 0 = j`) in
  `pancakeGraph 4` for `j ≠ 0` and `1 ≤ l ≤ 23`.
* `SimpleGraph.exists_isCycle_pancakeGraph_four`: simple cycles of length `6 ≤ L ≤ 24` in
  `pancakeGraph 4`.

## References

* Harigovind V R, Pramod P Nair, *On The Diameter of Pancake Graphs*, arXiv:2204.08184 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Equiv.Perm

/-- Left-to-right product of prefix reversals `prefixRev n k` along a list `ks`. -/
def prefixRevProd (n : ℕ) : List ℕ → Equiv.Perm (Fin n)
  | [] => 1
  | k :: ks => prefixRev n k * prefixRevProd n ks

@[simp]
theorem prefixRevProd_nil (n : ℕ) : prefixRevProd n [] = 1 := rfl

@[simp]
theorem prefixRevProd_cons (n k : ℕ) (ks : List ℕ) :
    prefixRevProd n (k :: ks) = prefixRev n k * prefixRevProd n ks := rfl

end Equiv.Perm

namespace SimpleGraph

open Equiv.Perm

section FlipWalks

/-- Realize a list of prefix-reversal lengths `ks` (each `2 ≤ k ≤ n`) as a walk in
`pancakeGraph n` from `u` to `u * prefixRevProd n ks`. -/
def pancakeWalkOfFlips (n : ℕ) (u : Equiv.Perm (Fin n)) :
    (ks : List ℕ) → (∀ k ∈ ks, 2 ≤ k ∧ k ≤ n) →
      (pancakeGraph n).Walk u (u * prefixRevProd n ks)
  | [], _ => Walk.nil.copy rfl (by simp)
  | k :: ks, hks =>
    let hk := hks k List.mem_cons_self
    have hadj : (pancakeGraph n).Adj u (u * prefixRev n k) :=
      pancakeGraph_adj.mpr ⟨k, hk.1, hk.2, rfl⟩
    (Walk.cons hadj
      (pancakeWalkOfFlips n (u * prefixRev n k) ks fun m hm ↦
        hks m (List.mem_cons_of_mem k hm))).copy rfl (by simp [mul_assoc])

/-- Base-case expansion of `pancakeWalkOfFlips` on the empty flip word. -/
theorem pancakeWalkOfFlips_nil (n : ℕ) (u : Equiv.Perm (Fin n))
    (hks : ∀ k ∈ ([] : List ℕ), 2 ≤ k ∧ k ≤ n) :
    pancakeWalkOfFlips n u [] hks = Walk.nil.copy rfl (by simp) := rfl

/-- Cons-case expansion of `pancakeWalkOfFlips` on a nonempty flip word `k :: ks`. -/
theorem pancakeWalkOfFlips_cons (n : ℕ) (u : Equiv.Perm (Fin n)) (k : ℕ) (ks : List ℕ)
    (hks : ∀ m ∈ k :: ks, 2 ≤ m ∧ m ≤ n) :
    pancakeWalkOfFlips n u (k :: ks) hks =
      (Walk.cons
        (pancakeGraph_adj.mpr ⟨k, (hks k List.mem_cons_self).1,
          (hks k List.mem_cons_self).2, rfl⟩)
        (pancakeWalkOfFlips n (u * prefixRev n k) ks fun m hm ↦
          hks m (List.mem_cons_of_mem k hm))).copy rfl (by simp [mul_assoc]) := rfl

@[simp]
theorem length_pancakeWalkOfFlips (n : ℕ) (u : Equiv.Perm (Fin n)) (ks : List ℕ)
    (hks : ∀ k ∈ ks, 2 ≤ k ∧ k ≤ n) :
    (pancakeWalkOfFlips n u ks hks).length = ks.length := by
  induction ks generalizing u with
  | nil => rw [pancakeWalkOfFlips_nil, Walk.length_copy, Walk.length_nil, List.length_nil]
  | cons k ks ih =>
    rw [pancakeWalkOfFlips_cons, Walk.length_copy, Walk.length_cons, ih, List.length_cons]

end FlipWalks

section BaseFour

private structure Tup4 where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
deriving DecidableEq

private def flipTup4 (k : ℕ) (x : Tup4) : Tup4 :=
  match k with
  | 2 => ⟨x.b, x.a, x.c, x.d⟩
  | 3 => ⟨x.c, x.b, x.a, x.d⟩
  | 4 => ⟨x.d, x.c, x.b, x.a⟩
  | _ => x

private def tupNodup : List Tup4 → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && tupNodup xs

private def tup4Trace (x : Tup4) : List ℕ → List Tup4
  | [] => [x]
  | k :: ks => x :: tup4Trace (flipTup4 k x) ks

private def tup4Exec (x : Tup4) : List ℕ → Tup4
  | [] => x
  | k :: ks => tup4Exec (flipTup4 k x) ks

private def permToTup4 (σ : Equiv.Perm (Fin 4)) : Tup4 :=
  ⟨(σ 0).val, (σ 1).val, (σ 2).val, (σ 3).val⟩

private lemma permToTup4_injective : Function.Injective permToTup4 := by
  intro σ τ h
  have h0 : (σ 0).val = (τ 0).val := congrArg Tup4.a h
  have h1 : (σ 1).val = (τ 1).val := congrArg Tup4.b h
  have h2 : (σ 2).val = (τ 2).val := congrArg Tup4.c h
  have h3 : (σ 3).val = (τ 3).val := congrArg Tup4.d h
  apply Equiv.Perm.ext
  intro i
  ext
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma permToTup4_one : permToTup4 (1 : Equiv.Perm (Fin 4)) = ⟨0, 1, 2, 3⟩ := rfl

private lemma permToTup4_mul_prefixRev (σ : Equiv.Perm (Fin 4)) {k : ℕ} (hk : 2 ≤ k ∧ k ≤ 4) :
    permToTup4 (σ * prefixRev 4 k) = flipTup4 k (permToTup4 σ) := by
  rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl
  · simp [permToTup4, flipTup4, Equiv.Perm.mul_apply, prefixRev_apply_lt, prefixRev_apply_ge]
  · simp [permToTup4, flipTup4, Equiv.Perm.mul_apply, prefixRev_apply_lt, prefixRev_apply_ge]
  · simp [permToTup4, flipTup4, Equiv.Perm.mul_apply, prefixRev_apply_lt]

private lemma permToTup4_mul_prefixRevProd (u : Equiv.Perm (Fin 4)) :
    ∀ (ks : List ℕ), (∀ k ∈ ks, 2 ≤ k ∧ k ≤ 4) →
      permToTup4 (u * prefixRevProd 4 ks) = tup4Exec (permToTup4 u) ks
  | [], _ => by simp [tup4Exec]
  | k :: ks, hks => by
    have hk := hks k List.mem_cons_self
    have hrest := permToTup4_mul_prefixRevProd (u * prefixRev 4 k) ks fun m hm ↦
      hks m (List.mem_cons_of_mem k hm)
    simp only [prefixRevProd_cons, ← mul_assoc, tup4Exec]
    rw [hrest, permToTup4_mul_prefixRev u hk]

private lemma support_pancakeWalkOfFlips_map (u : Equiv.Perm (Fin 4)) :
    ∀ (ks : List ℕ) (hks : ∀ k ∈ ks, 2 ≤ k ∧ k ≤ 4),
      (pancakeWalkOfFlips 4 u ks hks).support.map permToTup4 =
        tup4Trace (permToTup4 u) ks
  | [], _ => by
    simp only [pancakeWalkOfFlips, Walk.support_copy, Walk.support_nil, List.map_cons,
      List.map_nil, tup4Trace]
  | k :: ks, hks => by
    have hk := hks k List.mem_cons_self
    have hrest := support_pancakeWalkOfFlips_map (u * prefixRev 4 k) ks fun m hm ↦
      hks m (List.mem_cons_of_mem k hm)
    simp only [pancakeWalkOfFlips, Walk.support_copy, Walk.support_cons, List.map_cons, tup4Trace,
      hrest, permToTup4_mul_prefixRev u hk]

private lemma tupNodup_imp_nodup : ∀ {xs : List Tup4}, tupNodup xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [tupNodup, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, tupNodup_imp_nodup h.2⟩

private lemma isPath_pancakeWalkOfFlips (u : Equiv.Perm (Fin 4)) (ks : List ℕ)
    (hks : ∀ k ∈ ks, 2 ≤ k ∧ k ≤ 4) (hnd : tupNodup (tup4Trace (permToTup4 u) ks) = true) :
    (pancakeWalkOfFlips 4 u ks hks).IsPath := by
  refine Walk.IsPath.mk' (List.Nodup.of_map permToTup4 ?_)
  rw [support_pancakeWalkOfFlips_map]
  exact tupNodup_imp_nodup hnd

private lemma isCycle_pancakeWalkOfFlips_one (k : ℕ) (ks : List ℕ)
    (hk : 2 ≤ k ∧ k ≤ 4) (hks : ∀ m ∈ ks, 2 ≤ m ∧ m ≤ 4)
    (hlen : 2 ≤ ks.length)
    (hnd : tupNodup (tup4Trace (flipTup4 k ⟨0, 1, 2, 3⟩) ks) = true)
    (hend : tup4Exec (flipTup4 k ⟨0, 1, 2, 3⟩) ks = ⟨0, 1, 2, 3⟩) :
    ∃ c : (pancakeGraph 4).Walk 1 1, c.IsCycle ∧ c.length = ks.length + 1 := by
  have h1mul : (1 : Equiv.Perm (Fin 4)) * prefixRev 4 k = prefixRev 4 k := one_mul _
  have hadj : (pancakeGraph 4).Adj 1 (prefixRev 4 k) :=
    pancakeGraph_adj.mpr ⟨k, hk.1, hk.2, h1mul.symm⟩
  have hprod : prefixRev 4 k * prefixRevProd 4 ks = 1 := by
    apply permToTup4_injective
    have hm := permToTup4_mul_prefixRevProd (prefixRev 4 k) ks hks
    have hk_eq : permToTup4 (prefixRev 4 k) = flipTup4 k ⟨0, 1, 2, 3⟩ := by
      simpa [permToTup4_one] using permToTup4_mul_prefixRev (1 : Equiv.Perm (Fin 4)) hk
    rw [hm, hk_eq, hend, permToTup4_one]
  let q : (pancakeGraph 4).Walk (prefixRev 4 k) 1 :=
    (pancakeWalkOfFlips 4 (prefixRev 4 k) ks hks).copy rfl hprod
  have hq_path : q.IsPath := by
    rw [Walk.isPath_copy]
    apply isPath_pancakeWalkOfFlips (prefixRev 4 k) ks hks
    have hk_eq : permToTup4 (prefixRev 4 k) = flipTup4 k ⟨0, 1, 2, 3⟩ := by
      simpa [permToTup4_one] using permToTup4_mul_prefixRev (1 : Equiv.Perm (Fin 4)) hk
    rwa [hk_eq]
  have hq_len : 2 ≤ q.length := by
    simpa [q] using hlen
  have hnot_edge : s(1, prefixRev 4 k) ∉ q.edges := by
    intro hmem
    rw [Sym2.eq_swap] at hmem
    have hsnd : (1 : Equiv.Perm (Fin 4)) = q.snd := hq_path.eq_snd_of_mem_edges hmem
    have hget : q.getVert 1 = q.getVert q.length := by
      rw [Walk.getVert_length]
      exact hsnd.symm
    have hinj := hq_path.getVert_injOn (by simp; omega) (by simp) hget
    omega
  refine ⟨Walk.cons hadj q, (Walk.cons_isCycle_iff q hadj).mpr ⟨hq_path, hnot_edge⟩, ?_⟩
  simp [q]

private def hc4BaseWitnesses : List (Tup4 × List (List ℕ)) := [
  (⟨0, 1, 3, 2⟩, [
    [2, 3, 2, 3, 2, 4, 2, 3, 4, 3, 2, 4, 2, 3, 2, 4, 3, 2, 4, 2],
    [2, 3, 2, 3, 2, 4, 2, 3, 4, 3, 2, 3, 2, 3, 4, 2, 3, 2, 3, 2, 4],
    [2, 3, 2, 3, 2, 4, 3, 4, 2, 3, 4, 2, 3, 4, 3, 4, 3, 2, 4, 3, 2, 4],
    [2, 3, 2, 3, 2, 4, 3, 4, 2, 3, 2, 3, 2, 4, 3, 2, 3, 2, 3, 4, 3, 2, 3],
  ]),
  (⟨0, 2, 1, 3⟩, [
    [2, 3, 4, 2, 3, 2, 4, 2, 4, 2, 3, 2, 3, 4, 3, 2, 3, 2, 3, 4],
    [2, 3, 4, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 3, 2, 3, 2, 4, 3],
    [2, 3, 4, 2, 3, 4, 2, 3, 2, 4, 2, 3, 4, 2, 4, 2, 3, 2, 3, 4, 2, 4],
    [2, 3, 4, 2, 4, 3, 2, 4, 3, 2, 4, 2, 4, 2, 3, 4, 2, 3, 4, 2, 4, 2, 3],
  ]),
  (⟨0, 2, 3, 1⟩, [
    [2, 3, 2, 3, 2, 4, 2, 4, 2, 3, 2, 4, 3, 2, 4, 3, 2, 3, 2, 3],
    [2, 3, 2, 3, 2, 4, 2, 3, 4, 3, 2, 3, 4, 2, 4, 2, 3, 2, 3, 2, 4],
    [2, 3, 2, 3, 4, 3, 4, 2, 3, 2, 3, 2, 4, 3, 2, 3, 2, 3, 4, 3, 2, 3],
    [2, 3, 2, 3, 2, 4, 2, 4, 3, 2, 3, 2, 3, 4, 2, 3, 4, 2, 3, 2, 4, 2, 3],
  ]),
  (⟨0, 3, 1, 2⟩, [
    [3, 4, 3, 4, 3, 2, 4, 3, 4, 2, 3, 4, 3, 4, 3, 4, 3, 2, 4, 3],
    [3, 4, 3, 4, 3, 2, 4, 3, 4, 2, 4, 3, 4, 3, 4, 3, 4, 2, 3, 2, 4],
    [3, 4, 3, 4, 3, 2, 4, 3, 4, 3, 2, 3, 2, 4, 3, 4, 3, 4, 3, 2, 4, 3],
    [3, 4, 3, 4, 3, 4, 3, 2, 4, 3, 2, 4, 3, 4, 3, 2, 3, 4, 3, 4, 2, 3, 4],
  ]),
  (⟨0, 3, 2, 1⟩, [
    [2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 4, 2, 3, 2, 3, 2, 4, 2, 3, 2],
    [2, 3, 2, 3, 2, 4, 3, 4, 2, 3, 4, 2, 3, 4, 3, 2, 3, 4, 2, 3, 4],
    [2, 3, 2, 3, 2, 4, 2, 4, 2, 3, 2, 3, 4, 3, 2, 4, 2, 3, 2, 4, 3, 2],
    [2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 3, 2, 3, 2, 3, 4, 2, 4, 3, 2, 3, 2, 3],
  ]),
  (⟨1, 0, 2, 3⟩, [
    [3, 2, 3, 2, 4, 2, 3, 4, 2, 3, 2, 4, 2, 4, 3, 2, 3, 2, 3, 4],
    [3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 3, 2, 3, 2, 4, 2, 3, 2, 3, 4],
    [3, 2, 3, 2, 4, 2, 3, 4, 3, 2, 4, 2, 3, 2, 4, 3, 2, 4, 2, 4, 2, 4],
    [3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4],
  ]),
  (⟨1, 0, 3, 2⟩, [
    [2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 4, 2, 3, 2, 3, 2, 4, 3, 2, 4],
    [2, 3, 2, 3, 2, 4, 2, 4, 2, 4, 2, 3, 4, 2, 3, 4, 3, 4, 3, 2, 4],
    [2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 4, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 4],
    [2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 2, 4, 2, 4, 2, 3, 2, 3, 2, 4, 2, 3, 2],
  ]),
  (⟨1, 2, 0, 3⟩, [
    [2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 3, 2, 3, 2, 4, 2, 3, 2, 3, 4],
    [2, 3, 2, 4, 2, 3, 4, 3, 2, 4, 2, 3, 2, 4, 3, 2, 4, 2, 4, 2, 4],
    [2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4],
    [2, 4, 2, 3, 2, 3, 2, 4, 2, 4, 2, 4, 2, 3, 4, 2, 3, 2, 4, 2, 3, 4, 2],
  ]),
  (⟨1, 2, 3, 0⟩, [
    [2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 3, 2, 3, 2, 4, 2, 3, 2],
    [2, 3, 2, 3, 2, 4, 2, 4, 3, 2, 4, 3, 2, 4, 2, 3, 2, 4, 3, 2, 4],
    [2, 3, 2, 3, 2, 4, 2, 4, 3, 2, 4, 3, 2, 3, 2, 3, 4, 2, 3, 4, 2, 3],
    [2, 3, 4, 3, 2, 3, 4, 2, 3, 4, 3, 4, 3, 4, 3, 2, 3, 2, 3, 4, 3, 2, 3],
  ]),
  (⟨1, 3, 0, 2⟩, [
    [2, 3, 2, 3, 2, 4, 2, 4, 3, 2, 4, 2, 3, 2, 4, 3, 2, 4, 3, 2],
    [2, 3, 2, 3, 2, 4, 2, 4, 2, 3, 2, 3, 4, 2, 3, 2, 3, 4, 2, 3, 2],
    [2, 3, 2, 3, 2, 4, 2, 4, 3, 2, 4, 3, 2, 4, 2, 4, 2, 3, 4, 2, 3, 4],
    [2, 3, 2, 3, 2, 4, 2, 4, 3, 2, 3, 2, 3, 4, 2, 3, 2, 3, 2, 4, 2, 3, 2],
  ]),
  (⟨1, 3, 2, 0⟩, [
    [2, 3, 2, 3, 2, 4, 2, 3, 4, 2, 3, 2, 4, 2, 4, 2, 3, 2, 3, 2],
    [2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 2, 3, 2],
    [2, 3, 2, 3, 4, 2, 4, 3, 2, 4, 3, 2, 4, 2, 3, 2, 4, 3, 2, 4, 3, 2],
    [2, 3, 2, 3, 2, 4, 3, 4, 2, 3, 2, 3, 2, 4, 3, 2, 4, 3, 2, 3, 4, 3, 2],
  ]),
  (⟨2, 0, 1, 3⟩, [
    [3, 4, 2, 4, 3, 4, 3, 4, 3, 4, 2, 3, 4, 2, 3, 4, 3, 2, 4, 3],
    [3, 4, 2, 4, 3, 4, 3, 4, 2, 4, 3, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4],
    [3, 4, 2, 4, 2, 3, 2, 4, 3, 2, 4, 2, 4, 2, 4, 3, 4, 2, 3, 2, 4, 3],
    [3, 4, 2, 4, 3, 4, 3, 4, 3, 4, 2, 3, 2, 4, 3, 4, 3, 2, 3, 4, 3, 4, 3],
  ]),
  (⟨2, 0, 3, 1⟩, [
    [3, 4, 2, 4, 3, 4, 3, 4, 2, 4, 3, 2, 3, 4, 3, 4, 3, 4, 2, 4],
    [3, 4, 2, 4, 3, 4, 3, 4, 2, 4, 3, 2, 3, 4, 3, 2, 4, 2, 3, 2, 4],
    [3, 4, 2, 4, 3, 2, 4, 3, 2, 4, 2, 4, 2, 3, 4, 2, 4, 3, 2, 4, 2, 4],
    [3, 4, 2, 4, 2, 3, 2, 4, 2, 4, 3, 2, 4, 3, 4, 2, 4, 3, 4, 3, 4, 2, 4],
  ]),
  (⟨2, 1, 0, 3⟩, [
    [2, 3, 2, 3, 4, 2, 3, 2, 3, 2, 4, 2, 3, 4, 2, 3, 2, 4, 2, 4],
    [2, 3, 2, 3, 4, 2, 3, 2, 3, 4, 2, 3, 2, 3, 2, 4, 3, 2, 3, 2, 4],
    [2, 3, 2, 3, 4, 2, 4, 3, 2, 4, 3, 2, 3, 4, 3, 2, 4, 3, 2, 4, 3, 4],
    [2, 3, 2, 3, 4, 3, 2, 3, 2, 3, 4, 3, 2, 3, 2, 3, 4, 3, 2, 3, 2, 3, 4],
  ]),
  (⟨2, 1, 3, 0⟩, [
    [2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 4, 2, 3, 4, 2, 3, 2, 4, 2, 3],
    [2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 3, 2, 3, 2, 4, 3, 2, 3, 2],
    [2, 3, 2, 3, 2, 4, 2, 3, 4, 3, 2, 4, 3, 2, 4, 2, 4, 2, 3, 4, 2, 3],
    [2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 3, 2, 3, 2, 3],
  ]),
  (⟨2, 3, 0, 1⟩, [
    [2, 3, 2, 3, 2, 4, 2, 4, 2, 4, 2, 3, 4, 2, 3, 4, 3, 4, 3, 2],
    [2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 4, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3],
    [2, 3, 2, 3, 2, 4, 3, 2, 4, 2, 3, 4, 2, 3, 4, 3, 4, 3, 2, 4, 3, 2],
    [2, 3, 2, 3, 2, 4, 3, 2, 3, 2, 3, 4, 3, 2, 3, 2, 3, 4, 2, 3, 2, 3, 2],
  ]),
  (⟨2, 3, 1, 0⟩, [
    [2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 3, 2],
    [2, 3, 2, 3, 2, 4, 2, 3, 4, 3, 2, 4, 2, 3, 2, 4, 3, 2, 4, 2, 4],
    [2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3],
    [2, 3, 2, 3, 2, 4, 2, 4, 3, 2, 4, 3, 2, 4, 2, 3, 2, 4, 3, 2, 4, 3, 2],
  ]),
  (⟨3, 0, 1, 2⟩, [
    [3, 2, 4, 3, 4, 2, 3, 4, 2, 3, 4, 3, 2, 4, 3, 2, 4, 3, 4, 2],
    [3, 2, 4, 3, 4, 2, 3, 2, 4, 2, 4, 3, 2, 4, 2, 3, 2, 3, 2, 4, 2],
    [3, 2, 4, 3, 4, 3, 4, 3, 2, 4, 3, 4, 3, 4, 3, 4, 2, 3, 4, 3, 4, 3],
    [3, 2, 4, 3, 4, 2, 3, 2, 4, 3, 4, 3, 2, 3, 4, 3, 4, 3, 2, 4, 3, 4, 2],
  ]),
  (⟨3, 0, 2, 1⟩, [
    [3, 4, 2, 4, 3, 4, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4, 2, 3, 4, 2],
    [3, 4, 2, 4, 3, 2, 4, 2, 4, 2, 4, 3, 4, 2, 4, 2, 4, 2, 3, 4, 2],
    [3, 4, 2, 4, 3, 4, 2, 3, 4, 2, 4, 2, 3, 2, 4, 2, 4, 3, 2, 3, 4, 2],
    [3, 4, 2, 4, 3, 2, 3, 2, 3, 4, 3, 4, 2, 3, 2, 4, 2, 3, 4, 3, 2, 3, 4],
  ]),
  (⟨3, 1, 0, 2⟩, [
    [3, 4, 2, 4, 3, 4, 3, 4, 3, 2, 4, 3, 2, 3, 4, 3, 2, 4, 3, 4],
    [3, 4, 2, 4, 3, 2, 4, 2, 3, 4, 3, 2, 3, 4, 2, 3, 4, 3, 2, 4, 3],
    [3, 4, 2, 3, 4, 3, 4, 3, 4, 3, 2, 4, 3, 4, 2, 4, 3, 4, 3, 4, 3, 4],
    [3, 4, 3, 2, 4, 2, 3, 2, 4, 3, 4, 2, 4, 2, 4, 3, 4, 2, 3, 2, 4, 3, 4],
  ]),
  (⟨3, 1, 2, 0⟩, [
    [2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 2, 3],
    [2, 3, 2, 3, 2, 4, 2, 3, 4, 3, 2, 4, 3, 2, 4, 2, 4, 2, 3, 4, 2],
    [2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 3, 2, 3, 2],
    [4, 2, 3, 4, 2, 3, 4, 2, 4, 3, 2, 3, 2, 3, 4, 2, 4, 3, 2, 4, 3, 2, 4],
  ]),
  (⟨3, 2, 0, 1⟩, [
    [3, 4, 2, 4, 3, 4, 3, 4, 2, 4, 3, 2, 3, 4, 2, 4, 2, 4, 3, 4],
    [3, 4, 2, 4, 3, 4, 3, 4, 3, 4, 2, 3, 2, 4, 3, 4, 3, 2, 3, 4, 3],
    [3, 4, 2, 4, 3, 4, 3, 4, 3, 2, 4, 3, 2, 3, 4, 3, 4, 2, 3, 4, 3, 4],
    [3, 4, 2, 4, 2, 3, 2, 4, 2, 4, 3, 2, 4, 3, 4, 2, 4, 2, 4, 2, 4, 3, 4],
  ]),
  (⟨3, 2, 1, 0⟩, [
    [2, 3, 2, 3, 2, 4, 2, 3, 4, 2, 3, 2, 4, 2, 4, 3, 2, 3, 2, 3],
    [2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 3, 2, 3, 2, 4, 2, 3, 2, 3],
    [2, 3, 2, 3, 2, 4, 2, 3, 4, 3, 2, 4, 2, 3, 2, 4, 3, 2, 4, 2, 4, 2],
    [2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2],
  ]),
]

private def s0BaseWitnesses : List (List ℕ) := [
  [4, 2, 4],
  [2, 3, 4, 3],
  [2, 4, 2, 4, 2],
  [2, 4, 3, 4, 3, 4],
  [2, 3, 2, 4, 2, 3, 4],
  [2, 3, 2, 3, 2, 4, 3, 2],
  [2, 3, 2, 3, 4, 2, 3, 4, 2],
  [2, 3, 2, 3, 2, 4, 2, 3, 2, 3],
  [2, 3, 2, 3, 4, 3, 2, 3, 2, 4, 2],
  [2, 3, 2, 3, 2, 4, 2, 4, 2, 3, 2, 4],
  [2, 3, 2, 3, 2, 4, 2, 3, 4, 2, 4, 3, 4],
  [2, 3, 2, 3, 2, 4, 2, 3, 4, 2, 3, 2, 4, 2],
  [2, 3, 2, 3, 2, 4, 2, 3, 4, 3, 2, 4, 3, 2, 4],
  [2, 3, 2, 3, 2, 4, 2, 4, 2, 4, 2, 3, 2, 4, 3, 4],
  [2, 3, 2, 3, 2, 4, 2, 3, 4, 2, 3, 2, 3, 4, 3, 2, 4],
  [2, 3, 2, 3, 2, 4, 2, 3, 4, 2, 4, 2, 3, 2, 4, 3, 4, 2],
  [2, 3, 2, 3, 2, 4, 2, 3, 4, 2, 3, 2, 3, 4, 2, 3, 2, 3, 4],
  [2, 3, 2, 3, 2, 4, 2, 3, 4, 3, 2, 4, 2, 3, 2, 4, 3, 2, 4, 2],
  [2, 3, 2, 3, 2, 4, 2, 3, 4, 3, 2, 3, 2, 3, 4, 2, 3, 2, 3, 2, 4],
  [2, 3, 2, 3, 2, 4, 3, 4, 2, 3, 4, 2, 3, 4, 3, 4, 3, 2, 4, 3, 2, 4],
  [2, 3, 2, 3, 2, 4, 3, 4, 2, 3, 2, 3, 2, 4, 3, 2, 3, 2, 3, 4, 3, 2, 3],
]

private def sAllBaseWitnesses : List (ℕ × List (List ℕ)) := [
  (1, [
    [2],
    [3, 2],
    [3, 4, 3],
    [2, 4, 2, 4],
    [3, 2, 3, 2, 3],
    [3, 4, 3, 4, 2, 4],
    [3, 2, 4, 2, 3, 2, 4],
    [3, 2, 3, 4, 2, 4, 3, 4],
    [3, 4, 2, 4, 2, 4, 3, 2, 4],
    [3, 2, 3, 2, 4, 2, 4, 2, 3, 4],
    [3, 2, 3, 2, 4, 3, 4, 3, 4, 3, 4],
    [3, 2, 3, 2, 4, 2, 3, 2, 3, 4, 2, 4],
    [3, 2, 3, 2, 4, 2, 3, 4, 2, 4, 3, 2, 4],
    [3, 2, 3, 2, 4, 3, 2, 3, 2, 3, 4, 2, 3, 4],
    [3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 3, 4, 3, 4],
    [3, 2, 3, 2, 4, 2, 3, 2, 3, 4, 3, 2, 3, 2, 3, 4],
    [3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 2, 3, 4, 3, 2, 4],
    [3, 2, 3, 2, 4, 2, 3, 2, 3, 4, 3, 4, 2, 3, 2, 4, 3, 4],
    [3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 3, 4],
    [3, 2, 3, 2, 4, 2, 3, 4, 2, 3, 2, 4, 2, 4, 3, 2, 3, 2, 3, 4],
    [3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 3, 2, 3, 2, 4, 2, 3, 2, 3, 4],
    [3, 2, 3, 2, 4, 2, 3, 4, 3, 2, 4, 2, 3, 2, 4, 3, 2, 4, 2, 4, 2, 4],
    [3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4],
  ]),
  (2, [
    [3],
    [2, 3],
    [2, 4, 2],
    [2, 4, 3, 2],
    [2, 3, 2, 3, 2],
    [2, 3, 2, 3, 4, 3],
    [2, 3, 2, 3, 4, 2, 3],
    [2, 3, 2, 3, 2, 4, 2, 4],
    [3, 4, 2, 4, 3, 4, 3, 4, 3],
    [3, 4, 2, 4, 3, 4, 3, 4, 2, 3],
    [3, 4, 2, 4, 3, 4, 2, 3, 4, 3, 2],
    [3, 4, 2, 4, 3, 4, 3, 4, 3, 4, 2, 4],
    [3, 4, 2, 4, 3, 4, 3, 4, 3, 4, 2, 3, 4],
    [3, 4, 2, 4, 3, 4, 3, 4, 3, 4, 2, 3, 2, 4],
    [3, 4, 2, 4, 3, 4, 3, 4, 3, 4, 2, 4, 3, 4, 2],
    [3, 4, 2, 4, 3, 4, 3, 4, 3, 2, 4, 3, 2, 3, 4, 3],
    [3, 4, 2, 4, 3, 4, 3, 4, 3, 4, 2, 4, 3, 4, 3, 4, 3],
    [3, 4, 2, 4, 3, 4, 3, 4, 3, 4, 2, 4, 3, 4, 2, 4, 2, 4],
    [3, 4, 2, 4, 3, 4, 3, 4, 3, 4, 2, 4, 3, 4, 2, 3, 4, 3, 2],
    [3, 4, 2, 4, 3, 4, 3, 4, 3, 4, 2, 4, 3, 4, 3, 4, 3, 4, 2, 4],
    [3, 4, 2, 4, 3, 4, 3, 4, 3, 4, 2, 4, 3, 4, 3, 4, 3, 2, 3, 4, 3],
    [3, 4, 2, 4, 3, 4, 2, 3, 4, 3, 4, 3, 2, 3, 4, 2, 3, 4, 2, 3, 2, 4],
    [3, 4, 2, 4, 3, 4, 3, 4, 3, 4, 2, 3, 2, 4, 3, 4, 3, 2, 3, 4, 3, 4, 3],
  ]),
  (3, [
    [4],
    [2, 4],
    [2, 3, 4],
    [2, 3, 2, 4],
    [2, 3, 2, 3, 4],
    [2, 3, 2, 3, 2, 4],
    [2, 3, 2, 4, 2, 3, 2],
    [2, 3, 2, 3, 4, 2, 3, 2],
    [3, 4, 2, 4, 3, 4, 2, 3, 4],
    [3, 4, 2, 4, 3, 2, 4, 2, 4, 2],
    [3, 4, 2, 4, 3, 4, 3, 4, 3, 4, 2],
    [3, 4, 2, 4, 3, 4, 2, 3, 4, 2, 3, 2],
    [3, 4, 2, 4, 3, 4, 3, 4, 3, 2, 4, 3, 2],
    [3, 4, 2, 4, 3, 4, 3, 4, 3, 4, 2, 4, 3, 4],
    [3, 4, 2, 4, 3, 4, 3, 4, 3, 4, 2, 3, 2, 4, 2],
    [3, 4, 2, 4, 3, 4, 3, 4, 3, 4, 2, 3, 4, 3, 4, 3],
    [3, 4, 2, 4, 3, 4, 3, 4, 3, 4, 2, 3, 2, 4, 3, 4, 3],
    [3, 4, 2, 4, 3, 4, 3, 4, 3, 4, 2, 4, 3, 4, 3, 4, 3, 2],
    [3, 4, 2, 4, 3, 4, 3, 4, 3, 4, 2, 4, 3, 4, 2, 4, 2, 4, 2],
    [3, 4, 2, 4, 3, 4, 3, 4, 3, 4, 2, 3, 4, 3, 4, 3, 2, 3, 4, 3],
    [3, 4, 2, 4, 3, 4, 3, 4, 3, 4, 2, 3, 2, 4, 3, 4, 3, 2, 3, 4, 3],
    [3, 4, 2, 4, 3, 4, 3, 4, 3, 2, 4, 3, 2, 3, 4, 3, 4, 2, 3, 4, 3, 4],
    [3, 4, 2, 4, 3, 4, 3, 4, 3, 4, 2, 4, 3, 4, 3, 4, 3, 4, 2, 4, 3, 4, 3],
  ]),
]

private def c4BaseWitnesses : List (List ℕ) := [
  [2, 3, 2, 3, 2, 3],
  [2, 3, 4, 3, 4, 2, 4],
  [2, 3, 2, 4, 2, 3, 2, 4],
  [2, 3, 2, 3, 4, 2, 4, 3, 4],
  [2, 3, 4, 2, 4, 2, 4, 3, 2, 4],
  [2, 3, 2, 3, 2, 4, 2, 4, 2, 3, 4],
  [2, 3, 2, 3, 2, 4, 3, 4, 3, 4, 3, 4],
  [2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 4, 2, 4],
  [2, 3, 2, 3, 2, 4, 2, 3, 4, 2, 4, 3, 2, 4],
  [2, 3, 2, 3, 2, 4, 3, 2, 3, 2, 3, 4, 2, 3, 4],
  [2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 3, 4, 3, 4],
  [2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 4, 3, 2, 3, 2, 3, 4],
  [2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 2, 3, 4, 3, 2, 4],
  [2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 4, 3, 4, 2, 3, 2, 4, 3, 4],
  [2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 3, 4],
  [2, 3, 2, 3, 2, 4, 2, 3, 4, 2, 3, 2, 4, 2, 4, 3, 2, 3, 2, 3, 4],
  [2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 3, 2, 3, 2, 4, 2, 3, 2, 3, 4],
  [2, 3, 2, 3, 2, 4, 2, 3, 4, 3, 2, 4, 2, 3, 2, 4, 3, 2, 4, 2, 4, 2, 4],
  [2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4],
]

private def validFlips4 (ks : List ℕ) : Bool :=
  ks.all fun k ↦ 2 ≤ k && k ≤ 4

private def checkPath4 (tgt : Tup4) (l : ℕ) (ks : List ℕ) : Bool :=
  validFlips4 ks &&
    ks.length == l &&
    tupNodup (tup4Trace ⟨0, 1, 2, 3⟩ ks) &&
    (tup4Exec ⟨0, 1, 2, 3⟩ ks == tgt)

private def checkHC4Entry (e : Tup4 × List (List ℕ)) : Bool :=
  e.2.length == 4 &&
    (e.2.zip [20, 21, 22, 23]).all fun p ↦ checkPath4 e.1 p.2 p.1

private def checkHC4All : Bool :=
  hc4BaseWitnesses.all checkHC4Entry

private lemma checkHC4All_true : checkHC4All = true := by decide

private def checkNonIdInHC4 (a : Fin 4) : Bool :=
  (List.finRange 4).all fun b ↦
    (List.finRange 4).all fun c ↦
      (List.finRange 4).all fun d ↦
        (a == b || a == c || a == d || b == c || b == d || c == d ||
          (⟨a.val, b.val, c.val, d.val⟩ == (⟨0, 1, 2, 3⟩ : Tup4)) ||
          (hc4BaseWitnesses.map Prod.fst).contains ⟨a.val, b.val, c.val, d.val⟩)

private lemma permToTup4_mem_hc4 {w : Equiv.Perm (Fin 4)} (hw : w ≠ 1) :
    permToTup4 w ∈ hc4BaseWitnesses.map Prod.fst := by
  have hall : ∀ a : Fin 4, checkNonIdInHC4 a = true := by
    intro a
    fin_cases a <;> decide
  have hcheck := hall (w 0)
  simp only [checkNonIdInHC4, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at hcheck
  have hspec := hcheck (w 1) (w 2) (w 3)
  have h01 : w 0 ≠ w 1 := w.injective.ne (by decide)
  have h02 : w 0 ≠ w 2 := w.injective.ne (by decide)
  have h03 : w 0 ≠ w 3 := w.injective.ne (by decide)
  have h12 : w 1 ≠ w 2 := w.injective.ne (by decide)
  have h13 : w 1 ≠ w 3 := w.injective.ne (by decide)
  have h23 : w 2 ≠ w 3 := w.injective.ne (by decide)
  have hne : permToTup4 w ≠ ⟨0, 1, 2, 3⟩ := fun h ↦
    hw (permToTup4_injective (h.trans permToTup4_one.symm))
  rcases hspec with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact absurd h h01
  · exact absurd h h02
  · exact absurd h h03
  · exact absurd h h12
  · exact absurd h h13
  · exact absurd h h23
  · exact absurd h hne
  · exact h

/-- For every non-identity `w : Equiv.Perm (Fin 4)` and `20 ≤ l ≤ 23`, there is a simple path
from `1` to `w` of length `l` in `pancakeGraph 4`. -/
theorem exists_isPath_pancakeGraph_four_of_ne (w : Equiv.Perm (Fin 4)) (hw : w ≠ 1) {l : ℕ}
    (hl1 : 20 ≤ l) (hl2 : l ≤ 23) :
    ∃ p : (pancakeGraph 4).Walk 1 w, p.IsPath ∧ p.length = l := by
  obtain ⟨e, he_mem, he_fst⟩ := List.mem_map.mp (permToTup4_mem_hc4 hw)
  have hE := (List.all_eq_true.mp checkHC4All_true) e he_mem
  simp only [checkHC4Entry, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hE
  have hlen4 : e.2.length = 4 := hE.1
  let idx : ℕ := l - 20
  have hidx : idx < 4 := by omega
  have hzip_mem : (e.2[idx]'(by omega), ([20, 21, 22, 23] : List ℕ)[idx]'(by simp; omega)) ∈
      e.2.zip [20, 21, 22, 23] := by
    rw [List.mem_iff_getElem]
    exact ⟨idx, by simp [hlen4, hidx], List.getElem_zip⟩
  have hP := hE.2 _ hzip_mem
  have hl_eq : ([20, 21, 22, 23] : List ℕ)[idx]'(by simp; omega) = l := by
    rcases (by omega : l = 20 ∨ l = 21 ∨ l = 22 ∨ l = 23) with rfl | rfl | rfl | rfl <;> rfl
  rw [hl_eq] at hP
  simp only [checkPath4, Bool.and_eq_true, validFlips4, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hP
  let ks := e.2[idx]'(by omega)
  have hks : ∀ k ∈ ks, 2 ≤ k ∧ k ≤ 4 := hP.1.1.1
  have hlen : ks.length = l := hP.1.1.2
  have hnd : tupNodup (tup4Trace ⟨0, 1, 2, 3⟩ ks) = true := hP.1.2
  have hend : tup4Exec ⟨0, 1, 2, 3⟩ ks = permToTup4 w := hP.2.trans he_fst
  have hprod : (1 : Equiv.Perm (Fin 4)) * prefixRevProd 4 ks = w := by
    apply permToTup4_injective
    rw [permToTup4_mul_prefixRevProd _ ks hks, permToTup4_one, hend]
  refine ⟨(pancakeWalkOfFlips 4 1 ks hks).copy rfl hprod, ?_, ?_⟩
  · rw [Walk.isPath_copy]
    exact isPath_pancakeWalkOfFlips 1 ks hks (by rwa [permToTup4_one])
  · simpa using hlen

private def checkS0Entry (p : List ℕ × ℕ) : Bool :=
  validFlips4 p.1 &&
    p.1.length == p.2 &&
    tupNodup (tup4Trace ⟨0, 1, 2, 3⟩ p.1) &&
    ((tup4Exec ⟨0, 1, 2, 3⟩ p.1).a == 0) &&
    (tup4Exec ⟨0, 1, 2, 3⟩ p.1 != ⟨0, 1, 2, 3⟩)

private def checkS0All : Bool :=
  s0BaseWitnesses.length == 21 &&
    (s0BaseWitnesses.zip (List.range' 3 21)).all checkS0Entry

private lemma checkS0All_true : checkS0All = true := by decide

/-- For every `3 ≤ l ≤ 23`, there is a simple path of length `l` in `pancakeGraph 4` from `1`
to some `w ≠ 1` with `w 0 = 0`. -/
theorem exists_isPath_pancakeGraph_four_apply_zero {l : ℕ} (hl1 : 3 ≤ l) (hl2 : l ≤ 23) :
    ∃ (w : Equiv.Perm (Fin 4)) (p : (pancakeGraph 4).Walk 1 w),
      w ≠ 1 ∧ w 0 = 0 ∧ p.IsPath ∧ p.length = l := by
  have hA := checkS0All_true
  simp only [checkS0All, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hA
  let idx : ℕ := l - 3
  have hidx : idx < 21 := by omega
  have hzip_mem :
      (s0BaseWitnesses[idx]'(by simp [hA.1, hidx]),
        (List.range' 3 21)[idx]'(by simp; omega)) ∈
      s0BaseWitnesses.zip (List.range' 3 21) := by
    rw [List.mem_iff_getElem]
    exact ⟨idx, by simp [hA.1, hidx], List.getElem_zip⟩
  have hE := hA.2 _ hzip_mem
  have hl_eq : (List.range' 3 21)[idx]'(by simp; omega) = l := by
    simp [idx]; omega
  rw [hl_eq] at hE
  simp only [checkS0Entry, Bool.and_eq_true, validFlips4, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq, bne_iff_ne, ne_eq] at hE
  let ks := s0BaseWitnesses[idx]'(by simp [hA.1, hidx])
  have hks : ∀ k ∈ ks, 2 ≤ k ∧ k ≤ 4 := hE.1.1.1.1
  have hlen : ks.length = l := hE.1.1.1.2
  have hnd : tupNodup (tup4Trace ⟨0, 1, 2, 3⟩ ks) = true := hE.1.1.2
  have ha0 : (tup4Exec ⟨0, 1, 2, 3⟩ ks).a = 0 := hE.1.2
  have hne : tup4Exec ⟨0, 1, 2, 3⟩ ks ≠ ⟨0, 1, 2, 3⟩ := hE.2
  let w : Equiv.Perm (Fin 4) := prefixRevProd 4 ks
  have hw_tup : permToTup4 w = tup4Exec ⟨0, 1, 2, 3⟩ ks := by
    simpa [w, permToTup4_one] using permToTup4_mul_prefixRevProd 1 ks hks
  refine ⟨w, (pancakeWalkOfFlips 4 1 ks hks).copy rfl (one_mul w), ?_, ?_, ?_, ?_⟩
  · intro hw1
    apply hne
    rw [← hw_tup, hw1, permToTup4_one]
  · ext
    have haval : (w 0).val = (permToTup4 w).a := rfl
    rw [haval, hw_tup, ha0]
    rfl
  · rw [Walk.isPath_copy]
    exact isPath_pancakeWalkOfFlips 1 ks hks (by rwa [permToTup4_one])
  · simpa using hlen

private def checkSAllRow (e : ℕ × List (List ℕ)) : Bool :=
  e.2.length == 23 &&
    (e.2.zip (List.range' 1 23)).all fun p ↦
      validFlips4 p.1 &&
        p.1.length == p.2 &&
        tupNodup (tup4Trace ⟨0, 1, 2, 3⟩ p.1) &&
        ((tup4Exec ⟨0, 1, 2, 3⟩ p.1).a == e.1)

private def checkSAllAll : Bool :=
  sAllBaseWitnesses.length == 3 &&
    (sAllBaseWitnesses.map Prod.fst == [1, 2, 3]) &&
    sAllBaseWitnesses.all checkSAllRow

private lemma checkSAllAll_true : checkSAllAll = true := by decide

/-- For every `j : Fin 4` with `j ≠ 0` and `1 ≤ l ≤ 23`, there is a simple path of length `l`
in `pancakeGraph 4` from `1` to some `w` with `w 0 = j`. -/
theorem exists_isPath_pancakeGraph_four_apply_ne_zero (j : Fin 4) (hj : j ≠ 0) {l : ℕ}
    (hl1 : 1 ≤ l) (hl2 : l ≤ 23) :
    ∃ (w : Equiv.Perm (Fin 4)) (p : (pancakeGraph 4).Walk 1 w),
      w 0 = j ∧ p.IsPath ∧ p.length = l := by
  have hA := checkSAllAll_true
  simp only [checkSAllAll, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hA
  let rowIdx : ℕ := j.val - 1
  have hrowIdx : rowIdx < 3 := by
    have := j.isLt
    have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
    omega
  have hj_eq : j.val = ([1, 2, 3] : List ℕ)[rowIdx]'(by simp; omega) := by
    fin_cases j
    · exact (hj rfl).elim
    · simp [rowIdx]
    · simp [rowIdx]
    · simp [rowIdx]
  let row := sAllBaseWitnesses[rowIdx]'(by rw [hA.1.1]; exact hrowIdx)
  have hrow_mem : row ∈ sAllBaseWitnesses := List.getElem_mem (by rw [hA.1.1]; exact hrowIdx)
  have hrow_fst : row.1 = j.val := by
    have hmap : (sAllBaseWitnesses.map Prod.fst)[rowIdx]? = ([1, 2, 3] : List ℕ)[rowIdx]? :=
      congrArg (fun xs : List ℕ ↦ xs[rowIdx]?) hA.1.2
    have hlhs : (sAllBaseWitnesses.map Prod.fst)[rowIdx]? = some row.1 := by
      simp [row, List.getElem?_eq_getElem (by rw [hA.1.1]; exact hrowIdx)]
    have hrhs : ([1, 2, 3] : List ℕ)[rowIdx]? = some j.val := by
      rw [List.getElem?_eq_getElem (by simp; omega), ← hj_eq]
    exact Option.some.inj (hlhs.symm.trans (hmap.trans hrhs))
  have hR := hA.2 row hrow_mem
  simp only [checkSAllRow, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hR
  let colIdx : ℕ := l - 1
  have hcolIdx : colIdx < 23 := by omega
  have hzip_mem :
      (row.2[colIdx]'(by simp [hR.1, hcolIdx]),
        (List.range' 1 23)[colIdx]'(by simp; omega)) ∈
      row.2.zip (List.range' 1 23) := by
    rw [List.mem_iff_getElem]
    exact ⟨colIdx, by simp [hR.1, hcolIdx], List.getElem_zip⟩
  have hE := hR.2 _ hzip_mem
  have hl_eq : (List.range' 1 23)[colIdx]'(by simp; omega) = l := by
    simp [colIdx]; omega
  rw [hl_eq] at hE
  simp only [Bool.and_eq_true, validFlips4, List.all_eq_true, decide_eq_true_eq] at hE
  let ks := row.2[colIdx]'(by simp [hR.1, hcolIdx])
  have hks : ∀ k ∈ ks, 2 ≤ k ∧ k ≤ 4 := hE.1.1.1
  have hlen : ks.length = l := hE.1.1.2
  have hnd : tupNodup (tup4Trace ⟨0, 1, 2, 3⟩ ks) = true := hE.1.2
  have ha : (tup4Exec ⟨0, 1, 2, 3⟩ ks).a = j.val := hE.2.trans hrow_fst
  let w : Equiv.Perm (Fin 4) := prefixRevProd 4 ks
  have hw_tup : permToTup4 w = tup4Exec ⟨0, 1, 2, 3⟩ ks := by
    simpa [w, permToTup4_one] using permToTup4_mul_prefixRevProd 1 ks hks
  refine ⟨w, (pancakeWalkOfFlips 4 1 ks hks).copy rfl (one_mul w), ?_, ?_, ?_⟩
  · ext
    have haval : (w 0).val = (permToTup4 w).a := rfl
    rw [haval, hw_tup, ha]
  · rw [Walk.isPath_copy]
    exact isPath_pancakeWalkOfFlips 1 ks hks (by rwa [permToTup4_one])
  · simpa using hlen

private def checkC4Entry (p : List ℕ × ℕ) : Bool :=
  match p.1 with
  | [] => false
  | k :: ks =>
    validFlips4 (k :: ks) &&
      (k :: ks).length == p.2 &&
      (2 ≤ ks.length) &&
      tupNodup (tup4Trace (flipTup4 k ⟨0, 1, 2, 3⟩) ks) &&
      (tup4Exec (flipTup4 k ⟨0, 1, 2, 3⟩) ks == ⟨0, 1, 2, 3⟩)

private def checkC4All : Bool :=
  c4BaseWitnesses.length == 19 &&
    (c4BaseWitnesses.zip (List.range' 6 19)).all checkC4Entry

private lemma checkC4All_true : checkC4All = true := by decide

/-- For every `6 ≤ L ≤ 24`, there is a simple cycle of length `L` in `pancakeGraph 4`. -/
theorem exists_isCycle_pancakeGraph_four {L : ℕ} (hL1 : 6 ≤ L) (hL2 : L ≤ 24) :
    ∃ (v : Equiv.Perm (Fin 4)) (c : (pancakeGraph 4).Walk v v), c.IsCycle ∧ c.length = L := by
  have hA := checkC4All_true
  simp only [checkC4All, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hA
  let idx : ℕ := L - 6
  have hidx : idx < 19 := by omega
  have hzip_mem :
      (c4BaseWitnesses[idx]'(by simp [hA.1, hidx]),
        (List.range' 6 19)[idx]'(by simp; omega)) ∈
      c4BaseWitnesses.zip (List.range' 6 19) := by
    rw [List.mem_iff_getElem]
    exact ⟨idx, by simp [hA.1, hidx], List.getElem_zip⟩
  have hE := hA.2 _ hzip_mem
  have hL_eq : (List.range' 6 19)[idx]'(by simp; omega) = L := by
    simp [idx]; omega
  rw [hL_eq] at hE
  cases hrow : c4BaseWitnesses[idx]'(by simp [hA.1, hidx]) with
  | nil => simp [checkC4Entry, hrow] at hE
  | cons k ks =>
    rw [hrow] at hE
    simp only [checkC4Entry, Bool.and_eq_true, validFlips4, List.all_eq_true,
      decide_eq_true_eq, beq_iff_eq] at hE
    have hk : 2 ≤ k ∧ k ≤ 4 := hE.1.1.1.1 k List.mem_cons_self
    have hks : ∀ m ∈ ks, 2 ≤ m ∧ m ≤ 4 := fun m hm ↦
      hE.1.1.1.1 m (List.mem_cons_of_mem k hm)
    have hlen_ks : 2 ≤ ks.length := hE.1.1.2
    have hnd : tupNodup (tup4Trace (flipTup4 k ⟨0, 1, 2, 3⟩) ks) = true := hE.1.2
    have hend : tup4Exec (flipTup4 k ⟨0, 1, 2, 3⟩) ks = ⟨0, 1, 2, 3⟩ := hE.2
    have hlen_eq : (k :: ks).length = L := hE.1.1.1.2
    obtain ⟨c, hc_cyc, hc_len⟩ :=
      isCycle_pancakeWalkOfFlips_one k ks hk hks hlen_ks hnd hend
    exact ⟨1, c, hc_cyc, by simpa [hc_len] using hlen_eq⟩

end BaseFour

end SimpleGraph
