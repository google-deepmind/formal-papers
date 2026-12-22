module

public import PaperLib.Combinatorics.SimpleGraph.Pancake.PancyclicFour

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases

/-!
# Pancyclicity, Hamiltonicity, and Hamiltonian-Connectedness of Pancake Graphs

This module proves that the pancake graph `SimpleGraph.pancakeGraph n` is pancyclic for all
`n ≥ 3` (admitting a simple cycle of every length `6 ≤ L ≤ n!`, and hence Hamiltonian), and
Hamiltonian-connected for all `n ≥ 4` via a four-part inductive lift `n → n + 1` along
`SimpleGraph.pancakeEmbed` from the `n = 4` base case in
`PaperLib.Combinatorics.SimpleGraph.Pancake.PancyclicFour`, together with sharpness witnesses
showing that `n = 2` is not Hamiltonian and `n = 3` is not Hamiltonian-connected.

## Main declarations

* `SimpleGraph.exists_isPath_pancakeGraph_of_ne`: for `n ≥ 4`, any `w ≠ 1`, and any
  `n! - 4 ≤ l ≤ n! - 1`, there is a simple path `1 → w` of length `l`.
* `SimpleGraph.exists_isPath_pancakeGraph_apply_zero`: for `n ≥ 4` and `3 ≤ l ≤ n! - 1`, there is
  a simple path `1 → w` of length `l` with `w ≠ 1` and `w 0 = 0`.
* `SimpleGraph.exists_isPath_pancakeGraph_apply_ne_zero`: for `n ≥ 4`, `j ≠ 0`, and
  `1 ≤ l ≤ n! - 1`, there is a simple path `1 → w` of length `l` with `w 0 = j`.
* `SimpleGraph.exists_isCycle_pancakeGraph_length`, `SimpleGraph.exists_isCycle_pancakeGraph_at`:
  pancyclicity of `pancakeGraph n` (`n ≥ 3`) for every cycle length `6 ≤ L ≤ n!`.
* `SimpleGraph.isHamiltonian_pancakeGraph`: Hamiltonicity of `pancakeGraph n` for `n ≥ 3`.
* `SimpleGraph.exists_isHamiltonian_walk_pancakeGraph`: Hamiltonian-connectedness of
  `pancakeGraph n` for `n ≥ 4`.
* `SimpleGraph.not_isHamiltonian_pancakeGraph_two`,
  `SimpleGraph.not_exists_isHamiltonian_walk_pancakeGraph_three`: sharpness witnesses at `n = 2`
  and `n = 3`.

## References

* Harigovind V R, Pramod P Nair, *On The Diameter of Pancake Graphs*, arXiv:2204.08184 (2022)
  (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open Equiv.Perm
open scoped Nat

section InductiveStep

private lemma fin_zero_ne_last {n : ℕ} (hn : 1 ≤ n) : (0 : Fin (n + 1)) ≠ Fin.last n :=
  Fin.ne_of_val_ne (by simp; omega)

private structure PancyclicIH (n : ℕ) (hn : 4 ≤ n) : Prop where
  hc4 : ∀ w : Equiv.Perm (Fin n), w ≠ 1 → ∀ l, (n)! - 4 ≤ l → l ≤ (n)! - 1 →
    ∃ p : (pancakeGraph n).Walk 1 w, p.IsPath ∧ p.length = l
  s0 : ∀ l, 3 ≤ l → l ≤ (n)! - 1 →
    ∃ (w : Equiv.Perm (Fin n)) (p : (pancakeGraph n).Walk 1 w),
      w ≠ 1 ∧ w ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ p.IsPath ∧ p.length = l
  sAll : ∀ j : Fin n, j ≠ ⟨0, by omega⟩ → ∀ l, 1 ≤ l → l ≤ (n)! - 1 →
    ∃ (w : Equiv.Perm (Fin n)) (p : (pancakeGraph n).Walk 1 w),
      w ⟨0, by omega⟩ = j ∧ p.IsPath ∧ p.length = l
  cyc : ∀ L, 6 ≤ L → L ≤ (n)! →
    ∃ (v : Equiv.Perm (Fin n)) (c : (pancakeGraph n).Walk v v),
      c.IsCycle ∧ c.length = L

private lemma pancyclicIH_four : PancyclicIH 4 (by omega) where
  hc4 := exists_isPath_pancakeGraph_four_of_ne
  s0 _ hl1 hl2 := exists_isPath_pancakeGraph_four_apply_zero hl1 hl2
  sAll j hj _ hl1 hl2 := exists_isPath_pancakeGraph_four_apply_ne_zero j hj hl1 hl2
  cyc _ hL1 hL2 := exists_isCycle_pancakeGraph_four hL1 hL2

private lemma four_le_fact {n : ℕ} (hn : 4 ≤ n) : 24 ≤ (n)! := by
  have h4 : (4 : ℕ)! = 24 := by decide
  rw [← h4]
  exact Nat.factorial_le hn

private lemma four_mul_add_three_le_fact {n : ℕ} (hn : 4 ≤ n) : 4 * n + 3 ≤ (n)! := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hkf : 24 ≤ (k)! := four_le_fact hk
    rw [Nat.factorial_succ]
    calc 4 * (k + 1) + 3 ≤ 4 * k + 3 + 24 := by omega
      _ ≤ (k)! + 24 := Nat.add_le_add_right ih 24
      _ ≤ (k)! + k * (k)! := Nat.add_le_add_left (by
          calc 24 ≤ (k)! := hkf
            _ ≤ k * (k)! := Nat.le_mul_of_pos_left _ (by omega)) _
      _ = (k + 1) * (k)! := by ring

private lemma pancakeEmbed_last_one {n : ℕ} :
    pancakeEmbed (Fin.last n) (1 : Equiv.Perm (Fin n)) = 1 := by
  ext i; induction i using Fin.lastCases <;> simp

private lemma pancakeEmbed_translate_walk {n : ℕ} (c : Fin (n + 1)) (α : Equiv.Perm (Fin n))
    {u v : Equiv.Perm (Fin n)} (p : (pancakeGraph n).Walk u v) :
    ∃ q : (pancakeGraph (n + 1)).Walk (pancakeEmbed c α) (pancakeEmbed c (α * u⁻¹ * v)),
      q.length = p.length ∧ (∀ z ∈ q.support, z (Fin.last n) = c) ∧ (q.IsPath ↔ p.IsPath) := by
  let φ : pancakeGraph n →g pancakeGraph (n + 1) :=
    (pancakeEmbed c).toHom.comp (pancakeGraphMulLeftIso n (α * u⁻¹)).toHom
  have hφ_inj : Function.Injective φ :=
    (pancakeEmbed c).injective.comp (pancakeGraphMulLeftIso n (α * u⁻¹)).injective
  let q0 : (pancakeGraph (n + 1)).Walk (φ u) (φ v) := p.map φ
  have hstart : φ u = pancakeEmbed c α := by simp [φ, pancakeGraphMulLeftIso_apply, mul_assoc]
  have hend : φ v = pancakeEmbed c (α * u⁻¹ * v) := by simp [φ, pancakeGraphMulLeftIso_apply]
  refine ⟨q0.copy hstart hend, by rw [Walk.length_copy, Walk.length_map], fun z hz ↦ ?_, ?_⟩
  · rw [Walk.support_copy] at hz
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp (by rwa [Walk.support_map] at hz)
    simp [φ]
  · rw [Walk.isPath_copy]
    exact ⟨fun hq ↦ Walk.IsPath.mk' ((List.nodup_map_iff hφ_inj).mp (by
        have hnd := hq.support_nodup; change q0.support.Nodup at hnd
        rwa [Walk.support_map] at hnd)),
      fun hp ↦ hp.map hφ_inj⟩

private lemma lift_walk_last {n : ℕ} {u : Equiv.Perm (Fin n)}
    (p : (pancakeGraph n).Walk 1 u) :
    ∃ q : (pancakeGraph (n + 1)).Walk 1 (embedLast u),
      q.length = p.length ∧
      (∀ z ∈ q.support, z (Fin.last n) = Fin.last n) ∧ (q.IsPath ↔ p.IsPath) := by
  let q0 : (pancakeGraph (n + 1)).Walk (pancakeEmbed (Fin.last n) 1)
      (pancakeEmbed (Fin.last n) u) := p.map (pancakeEmbed (Fin.last n)).toHom
  have h1 : pancakeEmbed (Fin.last n) u = embedLast u := by
    simp [pancakeEmbed_apply, Equiv.swap_self, Equiv.Perm.one_def]
  let q : (pancakeGraph (n + 1)).Walk 1 (embedLast u) := q0.copy pancakeEmbed_last_one h1
  refine ⟨q, by rw [Walk.length_copy, Walk.length_map], fun z hz ↦ ?_, ?_⟩
  · simp only [q, q0, Walk.support_copy, Walk.support_map, List.mem_map] at hz
    obtain ⟨a, _, rfl⟩ := hz; exact pancakeEmbed_apply_last (Fin.last n) a
  · rw [Walk.isPath_copy]
    exact ⟨fun hq ↦ Walk.IsPath.mk'
      ((List.nodup_map_iff (pancakeEmbed (Fin.last n)).injective).mp (by
        have hnd := hq.support_nodup; change q0.support.Nodup at hnd
        rwa [Walk.support_map] at hnd)),
      fun hp ↦ hp.map (pancakeEmbed (Fin.last n)).injective⟩

private lemma pancakeEmbed_mul_last_adj {n : ℕ} (hn : 1 ≤ n) (c : Fin (n + 1))
    (σ : Equiv.Perm (Fin n)) :
    (pancakeGraph (n + 1)).Adj (pancakeEmbed c σ)
      (pancakeEmbed c σ * prefixRev (n + 1) (n + 1)) :=
  pancakeGraph_adj.mpr ⟨n + 1, by omega, le_rfl, rfl⟩

private lemma pancakeEmbed_mul_last_apply_last {n : ℕ} (hn : 1 ≤ n) (c : Fin (n + 1))
    (σ : Equiv.Perm (Fin n)) :
    (pancakeEmbed c σ * prefixRev (n + 1) (n + 1)) (Fin.last n) =
      Equiv.swap c (Fin.last n) (σ ⟨0, by omega⟩).castSucc := by
  rw [Equiv.Perm.mul_apply]
  have hrev : prefixRev (n + 1) (n + 1) (Fin.last n) = (⟨0, by omega⟩ : Fin n).castSucc := by
    ext; rw [prefixRev_val_lt (by simp), min_self, Fin.val_last, Fin.val_castSucc, Fin.val_mk]
    omega
  rw [hrev, pancakeEmbed_apply, Equiv.Perm.mul_apply, embedLast_apply_castSucc]

private lemma cross_copy_exit_val_ne {n : ℕ} (c1 c2 : Fin (n + 1)) (h12 : c1 ≠ c2) :
    Equiv.swap c1 (Fin.last n) c2 ≠ Fin.last n := fun h ↦ h12
  ((Equiv.swap c1 (Fin.last n)).injective (h.trans (Equiv.swap_apply_left c1 _).symm)).symm

private lemma exists_cross_exit_target {n : ℕ} (hn : 4 ≤ n) (ih : PancyclicIH n hn)
    (c1 c2 : Fin (n + 1)) (h12 : c1 ≠ c2) (α : Equiv.Perm (Fin n))
    (l : ℕ) (hl1 : 3 ≤ l) (hl2 : l ≤ (n)! - 1) :
    ∃ (u : Equiv.Perm (Fin n)) (p : (pancakeGraph n).Walk 1 u),
      p.IsPath ∧ p.length = l ∧
      Equiv.swap c1 (Fin.last n) ((α * u) ⟨0, by omega⟩).castSucc = c2 := by
  let tgt : Fin (n + 1) := Equiv.swap c1 (Fin.last n) c2
  have hne : tgt ≠ Fin.last n := cross_copy_exit_val_ne c1 c2 h12
  let k : Fin n := ⟨tgt.val, Fin.val_lt_last fun hv ↦ hne (Fin.ext (by simp [hv]))⟩
  let z0 : Fin n := ⟨0, by omega⟩; let j : Fin n := α⁻¹ k
  have hres (u : Equiv.Perm (Fin n)) (hu : u z0 = j) :
      Equiv.swap c1 (Fin.last n) ((α * u) z0).castSucc = c2 := by
    rw [Equiv.Perm.mul_apply, hu]
    change Equiv.swap c1 (Fin.last n) (α (α.symm k)).castSucc = c2
    rw [Equiv.apply_symm_apply, show k.castSucc = tgt from Fin.ext rfl]
    exact Equiv.swap_apply_self c1 (Fin.last n) c2
  by_cases hj0 : j = z0
  · obtain ⟨u, p, _, hu0, hp, hlen⟩ := ih.s0 l hl1 hl2
    exact ⟨u, p, hp, hlen, hres u (hu0.trans hj0.symm)⟩
  · obtain ⟨u, p, hu0, hp, hlen⟩ := ih.sAll j hj0 l (by omega) hl2
    exact ⟨u, p, hp, hlen, hres u hu0⟩

private lemma exists_walk_concat_disjoint {V : Type*} {G : SimpleGraph V} {a b c : V}
    (p : G.Walk a b) (q : G.Walk b c) (hp : p.IsPath) (hq : q.IsPath)
    (hdisj : ∀ z ∈ p.support, z ∈ q.support → z = b) : (p.append q).IsPath := by
  refine Walk.IsPath.mk' ?_
  rw [Walk.support_append p q, List.nodup_append]
  refine ⟨hp.support_nodup, hq.support_nodup.sublist (List.tail_sublist q.support), ?_⟩
  intro z hz1 z' hz2 rfl
  have hzb := hdisj z hz1 (List.mem_of_mem_tail hz2); subst hzb
  have hqs : q.support = z :: q.support.tail := q.cons_tail_support.symm
  have hqnd := hq.support_nodup; rw [hqs, List.nodup_cons] at hqnd; exact hqnd.1 hz2

private lemma mem_support_dropLast_of_ne_end {V : Type*} {G : SimpleGraph V} {a b : V}
    {q : G.Walk a b} {z : V} (hz : z ∈ q.support) (hne : z ≠ b) : z ∈ q.support.dropLast := by
  have hfull : q.support = q.support.dropLast ++ [b] := by
    have h := (List.dropLast_append_getLast q.support_ne_nil).symm
    rwa [Walk.getLast_support] at h
  rw [hfull, List.mem_append, List.mem_singleton] at hz; exact hz.resolve_right hne

private lemma cross_copy_next_alpha {n : ℕ} (hn : 4 ≤ n) (c1 c2 : Fin (n + 1))
    (σ : Equiv.Perm (Fin n)) (hcross : Equiv.swap c1 (Fin.last n) (σ ⟨0, by omega⟩).castSucc = c2) :
    ∃ α : Equiv.Perm (Fin n),
      pancakeEmbed c2 α = pancakeEmbed c1 σ * prefixRev (n + 1) (n + 1) ∧
      (pancakeGraph (n + 1)).Adj (pancakeEmbed c1 σ) (pancakeEmbed c2 α) := by
  have hy : (pancakeEmbed c1 σ * prefixRev (n + 1) (n + 1)) (Fin.last n) = c2 := by
    rw [pancakeEmbed_mul_last_apply_last (by omega)]; exact hcross
  obtain ⟨α, hα⟩ := exists_pancakeEmbed_eq (pancakeEmbed c1 σ * prefixRev (n + 1) (n + 1))
  rw [hy] at hα
  exact ⟨α, hα, by rw [hα]; exact pancakeEmbed_mul_last_adj (by omega) c1 σ⟩

private lemma exists_copy_chain {n : ℕ} (hn : 4 ≤ n) (ih : PancyclicIH n hn) :
    ∀ (cs : List (Fin (n + 1))), cs.Nodup → ∀ (hne : cs ≠ [])
      (c_end : Fin (n + 1)), c_end ∉ cs →
      ∀ (α0 : Equiv.Perm (Fin n)) (L : ℕ),
      cs.length * 4 ≤ L → L ≤ cs.length * (n)! →
      ∃ (β : Equiv.Perm (Fin n))
        (q : (pancakeGraph (n + 1)).Walk (pancakeEmbed (cs.head hne) α0)
          (pancakeEmbed c_end β))
        (x_exit : Equiv.Perm (Fin (n + 1))),
        q.IsPath ∧ q.length = L ∧ (∀ z ∈ q.support.dropLast, z (Fin.last n) ∈ cs) ∧
        pancakeEmbed c_end β = x_exit * prefixRev (n + 1) (n + 1) ∧
        x_exit (Fin.last n) = cs.getLast hne := by
  intro cs
  induction cs with
  | nil => intro _ hne; exact (hne rfl).elim
  | cons c cs ih_cs =>
    intro hnd _ c_end hc_end α0 L hL1 hL2
    rw [List.nodup_cons] at hnd
    have hc_not_cs : c ∉ cs := hnd.1; have hcs_nd : cs.Nodup := hnd.2
    have hc_ne_end : c ≠ c_end := fun h ↦ hc_end (h ▸ List.mem_cons_self)
    have hc_end_cs : c_end ∉ cs := fun h ↦ hc_end (List.mem_cons_of_mem c h)
    have hn_fact := four_le_fact hn
    cases cs with
    | nil =>
      simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.one_mul] at hL1 hL2
      obtain ⟨u, pu, hpu_path, hpu_len, hcross⟩ :=
        exists_cross_exit_target hn ih c c_end hc_ne_end α0 (L - 1) (by omega) (by omega)
      obtain ⟨q1, hq1_len, hq1_supp, hq1_isPath⟩ := pancakeEmbed_translate_walk c α0 pu
      let x := pancakeEmbed c (α0 * 1⁻¹ * u)
      obtain ⟨β, hβ_eq, hadj⟩ := cross_copy_next_alpha hn c c_end (α0 * 1⁻¹ * u)
        (by simpa [Equiv.Perm.mul_apply] using hcross)
      let step : (pancakeGraph (n + 1)).Walk x (pancakeEmbed c_end β) := Walk.cons hadj Walk.nil
      have hstep_path : step.IsPath := Walk.IsPath.cons Walk.IsPath.nil fun hxy ↦ by
        simp only [Walk.support_nil, List.mem_singleton] at hxy
        have hlast := congrArg (fun f : Equiv.Perm (Fin (n + 1)) ↦ f (Fin.last n)) hxy
        simp only [x, pancakeEmbed_apply_last] at hlast; exact hc_ne_end hlast
      let q := q1.append step
      have hq_path : q.IsPath :=
        exists_walk_concat_disjoint q1 step (hq1_isPath.mpr hpu_path) hstep_path
          fun z hz1 hz2 ↦ by
            simp only [step, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hz2
            rcases hz2 with rfl | rfl
            · rfl
            · exact absurd ((hq1_supp _ hz1).symm.trans (pancakeEmbed_apply_last _ _)) hc_ne_end
      refine ⟨β, q, x, hq_path, ?_, ?_, hβ_eq, by simp [x]⟩
      · change (q1.append step).length = L
        rw [Walk.length_append, hq1_len, hpu_len]; simp only [step, Walk.length_cons,
          Walk.length_nil]; omega
      · intro z hz
        have hdl : (q1.append step).support.dropLast = q1.support := by
          rw [Walk.support_append, show step.support.tail = [pancakeEmbed c_end β] from rfl,
            List.dropLast_concat]
        change z ∈ (q1.append step).support.dropLast at hz; rw [hdl] at hz
        rw [hq1_supp z hz]; exact List.mem_cons_self
    | cons c2 cs2 =>
      let m := (c2 :: cs2).length
      let l1 := min (n)! (L - m * 4); let Lrest := L - l1
      have hL1' : (m + 1) * 4 ≤ L := by simpa [m] using hL1
      have hL2' : L ≤ (m + 1) * (n)! := by simpa [m] using hL2
      have h1_fact : (m + 1) * (n)! = (n)! + m * (n)! := by ring
      have hm_le : m * 4 ≤ m * (n)! := Nat.mul_le_mul_left m (by omega)
      have hl1_bounds : 4 ≤ l1 ∧ l1 ≤ (n)! := by dsimp [l1]; omega
      have hLrest_bounds : m * 4 ≤ Lrest ∧ Lrest ≤ m * (n)! := by dsimp [Lrest, l1]; omega
      have hc_ne_c2 : c ≠ c2 := fun h ↦ hc_not_cs (h ▸ List.mem_cons_self)
      obtain ⟨u, pu, hpu_path, hpu_len, hcross⟩ :=
        exists_cross_exit_target hn ih c c2 hc_ne_c2 α0 (l1 - 1) (by omega) (by omega)
      obtain ⟨q1, hq1_len, hq1_supp, hq1_isPath⟩ := pancakeEmbed_translate_walk c α0 pu
      let x := pancakeEmbed c (α0 * 1⁻¹ * u)
      obtain ⟨α1, _, hadj⟩ := cross_copy_next_alpha hn c c2 (α0 * 1⁻¹ * u)
        (by simpa [Equiv.Perm.mul_apply] using hcross)
      obtain ⟨β, q2', x_exit, hq2_path, hq2_len, hq2_supp, hβ_eq, h_xlast⟩ :=
        ih_cs hcs_nd (List.cons_ne_nil c2 cs2) c_end hc_end_cs α1 Lrest
          hLrest_bounds.1 hLrest_bounds.2
      let q2 : (pancakeGraph (n + 1)).Walk (pancakeEmbed c2 α1) (pancakeEmbed c_end β) :=
        q2'.copy (congrArg (fun d ↦ pancakeEmbed d α1) rfl) rfl
      have hq2_path' : q2.IsPath := (Walk.isPath_copy _ _ _).mpr hq2_path
      have hq2_len' : q2.length = Lrest := by simpa only [q2, Walk.length_copy] using hq2_len
      have hq2_supp' : ∀ z ∈ q2.support.dropLast, z (Fin.last n) ∈ c2 :: cs2 := fun z hz ↦ by
        simp only [q2, Walk.support_copy] at hz; exact hq2_supp z hz
      have hq2_supp_all : ∀ z ∈ q2.support, z (Fin.last n) ∈ c_end :: (c2 :: cs2) := fun z hz ↦ by
        rcases eq_or_ne z (pancakeEmbed c_end β) with rfl | hne_end
        · simp [List.mem_cons]
        · exact List.mem_cons_of_mem c_end (hq2_supp' z (mem_support_dropLast_of_ne_end hz hne_end))
      let q_tail : (pancakeGraph (n + 1)).Walk x (pancakeEmbed c_end β) := Walk.cons hadj q2
      have hx_notin_q2 : x ∉ q2.support := fun hxmem ↦ by
        have hxc := hq2_supp_all x hxmem
        simp only [x, pancakeEmbed_apply_last, List.mem_cons] at hxc
        rcases hxc with h1 | h2 | h3
        · exact hc_ne_end h1
        · exact hc_ne_c2 h2
        · exact hc_not_cs (List.mem_cons_of_mem c2 h3)
      let q := q1.append q_tail
      have hq_path : q.IsPath :=
        exists_walk_concat_disjoint q1 q_tail (hq1_isPath.mpr hpu_path)
          (Walk.IsPath.cons hq2_path' hx_notin_q2) fun z hz1 hz2 ↦ by
            rw [Walk.support_cons, List.mem_cons] at hz2
            rcases hz2 with rfl | hz2'
            · rfl
            · have hzc2 := hq2_supp_all z hz2'; rw [hq1_supp z hz1] at hzc2
              exact absurd hzc2 (by simp [hc_ne_end, hc_not_cs])
      refine ⟨β, q, x_exit, hq_path, ?_, ?_, hβ_eq, by simpa [List.getLast_cons] using h_xlast⟩
      · have hlenq : (q1.append q_tail).length = q1.length + q_tail.length :=
          Walk.length_append q1 q_tail
        have hqt : q_tail.length = q2.length + 1 := Walk.length_cons hadj q2
        change (q1.append q_tail).length = L
        rw [hlenq, hqt, hq1_len, hpu_len, hq2_len']; dsimp [Lrest]; omega
      · intro z hz
        have hdl : (q1.append q_tail).support.dropLast = q1.support ++ q2.support.dropLast := by
          rw [Walk.support_append,
            show q_tail.support.tail = q2.support from by rw [Walk.support_cons, List.tail_cons],
            List.dropLast_append_of_ne_nil q2.support_ne_nil]
        change z ∈ (q1.append q_tail).support.dropLast at hz; rw [hdl, List.mem_append] at hz
        rcases hz with hz1 | hz2
        · rw [hq1_supp z hz1]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem c (hq2_supp' z hz2)

private lemma exists_copy_chain_from_one {n : ℕ} (hn : 4 ≤ n) (ih : PancyclicIH n hn) :
    ∀ (cs : List (Fin (n + 1))), cs.Nodup → ∀ (hne : cs ≠ [])
      (c_end : Fin (n + 1)), Fin.last n ∉ cs → c_end ∉ cs →
      c_end ≠ Fin.last n → ∀ (l0 Lmid : ℕ),
      (3 ≤ l0 ∧ l0 ≤ (n)! - 1) → (cs.length * 4 ≤ Lmid ∧ Lmid ≤ cs.length * (n)!) →
      ∃ (β : Equiv.Perm (Fin n)) (q0 : (pancakeGraph (n + 1)).Walk 1 (pancakeEmbed c_end β))
        (x_exit : Equiv.Perm (Fin (n + 1))),
        q0.IsPath ∧ q0.length = l0 + 1 + Lmid ∧
        (∀ z ∈ q0.support.dropLast, z (Fin.last n) = Fin.last n ∨ z (Fin.last n) ∈ cs) ∧
        pancakeEmbed c_end β = x_exit * prefixRev (n + 1) (n + 1) ∧
        x_exit (Fin.last n) = cs.getLast hne := by
  intro cs hnd hne c_end hlast_notin hc_end_notin hc_end_ne_last l0 Lmid hl0 hLmid
  let c_start := cs.head hne
  have hlast_ne_s : Fin.last n ≠ c_start := fun h ↦ hlast_notin (h ▸ List.head_mem hne)
  obtain ⟨u, pu, hpu_path, hpu_len, hcross⟩ :=
    exists_cross_exit_target hn ih (Fin.last n) c_start hlast_ne_s 1 l0 hl0.1 hl0.2
  obtain ⟨q1, hq1_len, hq1_supp, hq1_path⟩ := lift_walk_last pu
  have hpe_last : pancakeEmbed (Fin.last n) u = embedLast u := by
    simp [pancakeEmbed_apply, Equiv.swap_self, Equiv.Perm.one_def]
  obtain ⟨α1, _, hadj0⟩ := cross_copy_next_alpha hn (Fin.last n) c_start u
    (by simpa [Equiv.Perm.mul_apply] using hcross)
  have hadj : (pancakeGraph (n + 1)).Adj (embedLast u) (pancakeEmbed c_start α1) := by
    rwa [← hpe_last]
  obtain ⟨β, q2, x_exit, hq2_path, hq2_len, hq2_supp, hβ_eq, hxlast⟩ :=
    exists_copy_chain hn ih cs hnd hne c_end hc_end_notin α1 Lmid hLmid.1 hLmid.2
  have hq2_all : ∀ z ∈ q2.support, z (Fin.last n) ∈ c_end :: cs := fun z hz ↦ by
    rcases eq_or_ne z (pancakeEmbed c_end β) with rfl | hne_z
    · simp [List.mem_cons]
    · exact List.mem_cons_of_mem c_end (hq2_supp z (mem_support_dropLast_of_ne_end hz hne_z))
  let q_tail : (pancakeGraph (n + 1)).Walk (embedLast u) (pancakeEmbed c_end β) :=
    Walk.cons hadj q2
  have hu_notin_q2 : embedLast u ∉ q2.support := fun hmem ↦ by
    have hzc := hq2_all _ hmem; rw [embedLast_apply_last, List.mem_cons] at hzc
    exact hzc.elim hc_end_ne_last.symm hlast_notin
  let q0 := q1.append q_tail
  have hq0_path : q0.IsPath :=
    exists_walk_concat_disjoint q1 q_tail (hq1_path.mpr hpu_path)
      (Walk.IsPath.cons hq2_path hu_notin_q2) fun z hz1 hz2 ↦ by
        rw [Walk.support_cons] at hz2
        rcases List.mem_cons.mp hz2 with rfl | hz2'
        · rfl
        · have hzc := hq2_all z hz2'; rw [hq1_supp z hz1, List.mem_cons] at hzc
          exact absurd hzc (by simp [hc_end_ne_last.symm, hlast_notin])
  refine ⟨β, q0, x_exit, hq0_path, ?_, ?_, hβ_eq, hxlast⟩
  · simp only [q0, q_tail, Walk.length_append, Walk.length_cons, hq1_len, hpu_len, hq2_len]; omega
  · intro z hz
    have hdl : q0.support.dropLast = q1.support ++ q2.support.dropLast := by
      change (q1.append q_tail).support.dropLast = q1.support ++ q2.support.dropLast
      rw [Walk.support_append,
        show q_tail.support.tail = q2.support from by rw [Walk.support_cons, List.tail_cons],
        List.dropLast_append_of_ne_nil q2.support_ne_nil]
    rw [hdl, List.mem_append] at hz
    exact hz.elim (fun h ↦ Or.inl (hq1_supp z h)) (fun h ↦ Or.inr (hq2_supp z h))

private lemma exists_fin_erase_nodup {n : ℕ} (hn : 2 ≤ n) (a b : Fin (n + 1)) (hab : a ≠ b) :
    ∃ cs : List (Fin (n + 1)),
      cs.Nodup ∧ cs ≠ [] ∧ a ∉ cs ∧ b ∉ cs ∧ cs.length = n - 1 ∧
      ∀ c : Fin (n + 1), c = a ∨ c = b ∨ c ∈ cs := by
  classical
  let s : Finset (Fin (n + 1)) := (Finset.univ.erase a).erase b
  have hcard : s.card = n - 1 := by
    have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    have hc1 : (Finset.univ.erase a).card = n := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]; omega
    rw [Finset.card_erase_of_mem hb, hc1]
  have hne : s.toList ≠ [] := fun hem ↦ by
    have hlen := congrArg List.length hem
    rw [Finset.length_toList, hcard] at hlen; simp only [List.length_nil] at hlen; omega
  refine ⟨s.toList, s.nodup_toList, hne, by simp [s], by simp [s],
    by rw [Finset.length_toList, hcard], fun c ↦ ?_⟩
  by_cases hca : c = a
  · exact Or.inl hca
  · by_cases hcb : c = b
    · exact Or.inr (Or.inl hcb)
    · right; right; rw [Finset.mem_toList]
      exact Finset.mem_erase.mpr ⟨hcb, Finset.mem_erase.mpr ⟨hca, Finset.mem_univ c⟩⟩

private lemma exists_fin_erase_two_choices {n : ℕ} (hn : 4 ≤ n) (a b : Fin (n + 1)) (hab : a ≠ b) :
    ∃ (c1 c2 : Fin (n + 1)) (cs csA csB : List (Fin (n + 1))),
      c1 ≠ c2 ∧ csA.Nodup ∧ csB.Nodup ∧ csA ≠ [] ∧ csB ≠ [] ∧
      a ∉ cs ∧ b ∉ cs ∧ (∀ z ∈ csA, z ∈ cs) ∧ (∀ z ∈ csB, z ∈ cs) ∧
      csA.length = n - 1 ∧ csB.length = n - 1 ∧
      ∀ (ha : csA ≠ []) (hb : csB ≠ []), csA.getLast ha = c1 ∧ csB.getLast hb = c2 := by
  obtain ⟨cs, hcs_nd, hcs_ne, ha, hb, hcs_len, _⟩ := exists_fin_erase_nodup (by omega) a b hab
  have hcs_ge2 : 2 ≤ cs.length := by omega
  cases hcs0 : cs with
  | nil => simp [hcs0] at hcs_ne
  | cons c1 rest1 =>
    cases hrest1 : rest1 with
    | nil => simp [hcs0, hrest1] at hcs_ge2
    | cons c2 rest2 =>
      have hcs_eq : cs = c1 :: c2 :: rest2 := by simp [hcs0, hrest1]
      have hc1_ne_c2 : c1 ≠ c2 := by
        rw [hcs_eq, List.nodup_cons] at hcs_nd; exact fun h ↦ hcs_nd.1 (h ▸ List.mem_cons_self)
      let csA := (c2 :: rest2) ++ [c1]; let csB := (c1 :: rest2) ++ [c2]
      have hA_nd : csA.Nodup := by
        rw [hcs_eq, List.nodup_cons] at hcs_nd
        exact List.nodup_append.mpr ⟨hcs_nd.2, List.nodup_singleton c1, fun x hx1 y hy1 ↦ by
          simp only [List.mem_singleton] at hy1; subst hy1; rintro rfl; exact hcs_nd.1 hx1⟩
      have hB_nd : csB.Nodup := by
        rw [hcs_eq, List.nodup_cons, List.nodup_cons] at hcs_nd
        have h1 : c1 ∉ rest2 := fun h ↦ hcs_nd.1 (List.mem_cons_of_mem c2 h)
        exact List.nodup_append.mpr ⟨List.nodup_cons.mpr ⟨h1, hcs_nd.2.2⟩,
          List.nodup_singleton c2, fun x hx1 y hy1 ↦ by
            simp only [List.mem_singleton] at hy1; subst hy1; rintro rfl
            exact (List.mem_cons.mp hx1).elim (fun h ↦ hc1_ne_c2 h.symm) hcs_nd.2.1⟩
      have hmemA : ∀ z ∈ csA, z ∈ cs := fun z hz ↦ by
        rw [hcs_eq]; simp only [csA, List.mem_append, List.mem_singleton] at hz
        exact hz.elim (List.mem_cons_of_mem c1) (fun h ↦ h ▸ List.mem_cons_self)
      have hmemB : ∀ z ∈ csB, z ∈ cs := fun z hz ↦ by
        rw [hcs_eq]; simp only [csB, List.mem_append, List.mem_singleton] at hz
        rcases hz with h1 | h2
        · rcases List.mem_cons.mp h1 with rfl | h1'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem c1 (List.mem_cons_of_mem c2 h1')
        · exact h2 ▸ List.mem_cons_of_mem c1 List.mem_cons_self
      exact ⟨c1, c2, cs, csA, csB, hc1_ne_c2, hA_nd, hB_nd, by simp [csA], by simp [csB],
        ha, hb, hmemA, hmemB,
        by simp [csA, ← hcs_len, hcs_eq], by simp [csB, ← hcs_len, hcs_eq],
        fun _ _ ↦ ⟨List.getLast_append_singleton _, List.getLast_append_singleton _⟩⟩

private lemma exists_other_fin_pair {n : ℕ} (hn : 2 ≤ n) (a : Fin (n + 1)) :
    ∃ b : Fin (n + 1), b ≠ a ∧ b ≠ Fin.last n := by
  by_cases ha0 : a = (0 : Fin (n + 1))
  · refine ⟨⟨1, by omega⟩, ?_, fun h ↦ by have := congrArg Fin.val h; simp at this; omega⟩
    subst ha0; intro h; have := congrArg Fin.val h; simp at this
  · exact ⟨0, Ne.symm ha0, fin_zero_ne_last (by omega)⟩

private lemma pancakeEmbed_hc4 {n : ℕ} {hn : 4 ≤ n} (ih : PancyclicIH n hn) (c : Fin (n + 1))
    {α β : Equiv.Perm (Fin n)} (hαβ : α ≠ β) {l : ℕ} (hl1 : (n)! - 4 ≤ l) (hl2 : l ≤ (n)! - 1) :
    ∃ q : (pancakeGraph (n + 1)).Walk (pancakeEmbed c α) (pancakeEmbed c β),
      q.IsPath ∧ q.length = l ∧ ∀ z ∈ q.support, z (Fin.last n) = c := by
  have hw : α⁻¹ * β ≠ 1 := fun h ↦ hαβ (by calc α = α * 1 := (mul_one α).symm
    _ = α * (α⁻¹ * β) := by rw [h]
    _ = β := mul_inv_cancel_left α β)
  obtain ⟨p, hp_path, hp_len⟩ := ih.hc4 (α⁻¹ * β) hw l hl1 hl2
  obtain ⟨q, hq_len, hq_supp, hq_path⟩ := pancakeEmbed_translate_walk c α p
  have hend : pancakeEmbed c (α * 1⁻¹ * (α⁻¹ * β)) = pancakeEmbed c β := by simp
  refine ⟨q.copy rfl hend, ?_, ?_, fun z hz ↦ ?_⟩
  · rw [Walk.isPath_copy]; exact hq_path.mpr hp_path
  · rw [Walk.length_copy, hq_len, hp_len]
  · rw [Walk.support_copy] at hz; exact hq_supp z hz

private lemma exists_cross_exit_target_ne {n : ℕ} (hn : 4 ≤ n) (c1 c2 : Fin (n + 1))
    (h12 : c1 ≠ c2) (bad1 bad2 : Equiv.Perm (Fin n)) :
    ∃ α : Equiv.Perm (Fin n), α ≠ bad1 ∧ α ≠ bad2 ∧
      (pancakeEmbed c1 α * prefixRev (n + 1) (n + 1)) (Fin.last n) = c2 := by
  let tgt := Equiv.swap c1 (Fin.last n) c2
  have hne : tgt ≠ Fin.last n := cross_copy_exit_val_ne c1 c2 h12
  let k : Fin n := ⟨tgt.val, Fin.val_lt_last fun hv ↦ hne (Fin.ext (by simp [hv]))⟩
  let p0 : Fin n := ⟨0, by omega⟩; let p1 : Fin n := ⟨1, by omega⟩
  let p2 : Fin n := ⟨2, by omega⟩; let p3 : Fin n := ⟨3, by omega⟩
  have hne_idx : p0 ≠ p1 ∧ p0 ≠ p2 ∧ p0 ≠ p3 ∧ p1 ≠ p2 ∧ p2 ≠ p3 ∧ p1 ≠ p3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact Fin.ne_of_val_ne (by simp [p0, p1, p2, p3])
  let α1 := Equiv.swap p0 k; let α2 := α1 * Equiv.swap p1 p2; let α3 := α1 * Equiv.swap p1 p3
  have h_cross (σ : Equiv.Perm (Fin n)) (hσ : σ p0 = k) :
      (pancakeEmbed c1 σ * prefixRev (n + 1) (n + 1)) (Fin.last n) = c2 := by
    rw [pancakeEmbed_mul_last_apply_last (by omega)]
    change Equiv.swap c1 (Fin.last n) (σ p0).castSucc = c2
    rw [hσ, show k.castSucc = tgt from Fin.ext rfl]; simp [tgt]
  have h10 : α1 p0 = k := Equiv.swap_apply_left p0 k
  have h20 : α2 p0 = k := by
    change (α1 * Equiv.swap p1 p2) p0 = k
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_idx.1 hne_idx.2.1, h10]
  have h30 : α3 p0 = k := by
    change (α1 * Equiv.swap p1 p3) p0 = k
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_idx.1 hne_idx.2.2.1, h10]
  have hne12 : α1 ≠ α2 := fun h ↦ hne_idx.2.2.2.1 (by
    have hmul : α1 * (1 : Equiv.Perm (Fin n)) = α1 * Equiv.swap p1 p2 := by simpa [α2] using h
    simpa using congrArg (fun f : Equiv.Perm (Fin n) ↦ f p1) (mul_left_cancel hmul))
  have hne13 : α1 ≠ α3 := fun h ↦ hne_idx.2.2.2.2.2 (by
    have hmul : α1 * (1 : Equiv.Perm (Fin n)) = α1 * Equiv.swap p1 p3 := by simpa [α3] using h
    simpa using congrArg (fun f : Equiv.Perm (Fin n) ↦ f p1) (mul_left_cancel hmul))
  have hne23 : α2 ≠ α3 := fun h ↦ hne_idx.2.2.2.1 (by
    have h1 := congrArg (fun f : Equiv.Perm (Fin n) ↦ f p2) (mul_left_cancel (h : α1 * _ = α1 * _))
    simpa [Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hne_idx.2.2.2.1.symm hne_idx.2.2.2.2.1] using h1)
  by_cases b11 : α1 = bad1
  · by_cases b22 : α2 = bad2
    · exact ⟨α3, fun h ↦ hne13 (b11.trans h.symm), fun h ↦ hne23 (b22.trans h.symm), h_cross α3 h30⟩
    · exact ⟨α2, fun h ↦ hne12 (b11.trans h.symm), b22, h_cross α2 h20⟩
  · by_cases b12 : α1 = bad2
    · by_cases b21 : α2 = bad1
      · exact ⟨α3, fun h ↦ hne23 (b21.trans h.symm), fun h ↦ hne13 (b12.trans h.symm),
          h_cross α3 h30⟩
      · exact ⟨α2, b21, fun h ↦ hne12 (b12.trans h.symm), h_cross α2 h20⟩
    · exact ⟨α1, b11, b12, h_cross α1 h10⟩

private lemma exists_cons_of_length_pos {V : Type*} {G : SimpleGraph V} {x v : V}
    (w : G.Walk x v) (hw : 0 < w.length) :
    ∃ (y : V) (_ : G.Adj x y) (r : G.Walk y v),
      w.length = r.length + 1 ∧ w.support = x :: r.support ∧
      (w.IsPath → r.IsPath ∧ x ∉ r.support) := by
  cases w with
  | nil => simp at hw
  | @cons _ y _ hxy r => exact ⟨y, hxy, r, rfl, rfl, fun hp ↦ (Walk.cons_isPath_iff hxy r).mp hp⟩

private lemma split_isPath_at_index {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) (i : ℕ) (hi : i < p.length) :
    let x := p.getVert i
    let y := p.getVert (i + 1)
    ∃ (p1 : G.Walk u x) (_ : G.Adj x y) (p2 : G.Walk y v),
      p1.IsPath ∧ p2.IsPath ∧ p1.length = i ∧ p2.length = p.length - i - 1 ∧
      (∀ z ∈ p1.support, z ∈ p.support) ∧ (∀ z ∈ p2.support, z ∈ p.support) ∧
      (∀ z ∈ p1.support, z ∉ p2.support) := by
  classical
  let x := p.getVert i; let y := p.getVert (i + 1)
  let p1 := p.takeUntil x (Walk.getVert_mem_support p i)
  let p_suf := p.dropUntil x (Walk.getVert_mem_support p i)
  have hp_eq : p1.append p_suf = p := Walk.take_spec p (Walk.getVert_mem_support p i)
  have hp1_path : p1.IsPath := hp.takeUntil _
  have hpsuf_path : p_suf.IsPath := hp.dropUntil _
  have hdisj1 : ∀ z ∈ p1.support, z ∈ p_suf.support → z = x := by
    intro z hz1 hz2
    have hnd := hp.support_nodup; rw [← hp_eq, Walk.support_append] at hnd
    by_contra hzx
    have h_suf_tail : z ∈ p_suf.support.tail := by
      rw [← p_suf.cons_tail_support, List.mem_cons] at hz2; exact hz2.resolve_left hzx
    exact (List.nodup_append.mp hnd).2.2 z hz1 z h_suf_tail rfl
  have hp1_len : p1.length = i := by
    have hl : p1.length ≤ p.length := by
      have := congrArg Walk.length hp_eq; rw [Walk.length_append] at this; omega
    have hget : p.getVert p1.length = p.getVert i := by
      have hga := Walk.getVert_append p1 p_suf p1.length
      rw [hp_eq] at hga
      simpa using hga
    exact hp.getVert_injOn (by simp [hl]) (by simp; omega) hget
  have hpsuf_len : p_suf.length = p.length - i := by
    have := congrArg Walk.length hp_eq; rw [Walk.length_append, hp1_len] at this; omega
  obtain ⟨w, hadj', p2, hsuf_len, hsuf_supp, hsuf_path⟩ :=
    exists_cons_of_length_pos p_suf (by omega)
  have hw_eq : w = y := by
    have hget : p.getVert (i + 1) = (p1.append p_suf).getVert (p1.length + 1) := by
      rw [hp_eq, hp1_len]
    rw [Walk.getVert_append] at hget
    have hlt_false : ¬ p1.length + 1 < p1.length := by omega
    simp only [hlt_false, ↓reduceIte, Nat.add_sub_cancel_left] at hget
    have h1 : p_suf.getVert 1 = w := by
      have hget_tail : ∀ {a b : V} (q : G.Walk a b),
          0 < q.length → q.support.tail.head? = some (q.getVert 1) := by
        intro a b q hq; cases q with
        | nil => simp at hq
        | @cons _ v' _ _ r =>
          rw [Walk.support_cons, List.tail_cons, Walk.getVert_cons _ _ (by omega)]
          simp [List.head?_eq_some_head r.support_ne_nil]
      exact Option.some.inj ((hget_tail p_suf (by omega)).symm.trans
        (by rw [hsuf_supp, List.tail_cons]; simp [List.head?_eq_some_head p2.support_ne_nil]))
    exact h1.symm.trans hget.symm
  subst hw_eq
  obtain ⟨hp2_path, hx_notin_p2⟩ := hsuf_path hpsuf_path
  refine ⟨p1, hadj', p2, hp1_path, hp2_path, hp1_len, by omega,
    fun z hz ↦ by rw [← hp_eq, Walk.support_append, List.mem_append]; exact Or.inl hz,
    fun z hz ↦ by
      rw [← hp_eq, Walk.support_append, hsuf_supp, List.tail_cons, List.mem_append]
      exact Or.inr hz,
    fun z hz1 hz2 ↦ by
      have hzx := hdisj1 z hz1 (by rw [hsuf_supp]; exact List.mem_cons_of_mem _ hz2)
      subst hzx; exact hx_notin_p2 hz2⟩

private lemma exists_repeated_edge_endpoints {n : ℕ} (hn : 4 ≤ n)
    {u v : Equiv.Perm (Fin n)} (p : (pancakeGraph n).Walk u v) (_hp : p.IsPath)
    (hlen : p.length = (n)! - 1) :
    ∃ i1 i2 : ℕ, i1 < i2 ∧ i2 < p.length ∧
      (p.getVert i1) ⟨0, by omega⟩ = (p.getVert i2) ⟨0, by omega⟩ ∧
      (p.getVert (i1 + 1)) ⟨0, by omega⟩ = (p.getVert (i2 + 1)) ⟨0, by omega⟩ ∧
      (p.getVert i1) ⟨0, by omega⟩ ≠ (p.getVert (i1 + 1)) ⟨0, by omega⟩ := by
  have hmul : n * n ≤ (n)! - 2 := by
    clear u v p _hp hlen
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have hkfact : 24 ≤ (k)! := four_le_fact hk
      rw [Nat.factorial_succ]
      have hkk : 4 * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
      have h5k : 2 * (k)! + 2 ≤ (k + 1) * (k)! := by
        calc 2 * (k)! + 2 ≤ 2 * (k)! + (k)! := by omega
          _ = 3 * (k)! := by ring
          _ ≤ (k + 1) * (k)! := Nat.mul_le_mul_right (k)! (by omega)
      have hsum : (k + 1) * (k + 1) = k * k + (2 * k + 1) := by ring
      omega
  have hcard_lt : Fintype.card (Fin n × Fin n) < Fintype.card (Fin p.length) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hlen]
    have h4 : 24 ≤ (n)! := four_le_fact hn
    have hnn : 1 ≤ n * n := Nat.mul_pos (by omega) (by omega)
    omega
  let z0 : Fin n := ⟨0, by omega⟩
  let φ : Fin p.length → Fin n × Fin n := fun i ↦
    ((p.getVert i.val) z0, (p.getVert (i.val + 1)) z0)
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard_lt
  have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
  have hdiff : ∀ k : ℕ, k < p.length → (p.getVert k) z0 ≠ (p.getVert (k + 1)) z0 := by
    intro k hk
    rcases pancakeGraph_adj.mp (p.adj_getVert_succ hk) with ⟨r, hr2, hrn, hmul_eq⟩
    intro h0
    have hrev : (p.getVert (k + 1)) z0 = (p.getVert k) ⟨r - 1, by omega⟩ := by
      rw [hmul_eq, Equiv.Perm.mul_apply]; congr 1
      rw [prefixRev_apply_lt (by simp [min_eq_left hrn, z0]; omega)]
      ext; simp [min_eq_left hrn, z0]
    rw [hrev] at h0
    have hv := congrArg Fin.val ((p.getVert k).injective h0.symm)
    simp [z0] at hv; omega
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨i.val, j.val, hlt, j.isLt, congrArg Prod.fst heq,
      congrArg Prod.snd heq, hdiff i.val i.isLt⟩
  · exact ⟨j.val, i.val, hgt, i.isLt, (congrArg Prod.fst heq).symm,
      (congrArg Prod.snd heq).symm, hdiff j.val j.isLt⟩

private lemma join_prefix_end_walk {n : ℕ} {hn : 4 ≤ n} (ih : PancyclicIH n hn)
    {cw : Fin (n + 1)} (hcw : cw ≠ Fin.last n) {cs Lcs : List (Fin (n + 1))}
    (hcw_notin : cw ∉ cs) (hLsub : ∀ z ∈ Lcs, z ∈ cs)
    {β w0 : Equiv.Perm (Fin n)} (hβ_ne : β ≠ w0)
    (q0 : (pancakeGraph (n + 1)).Walk 1 (pancakeEmbed cw β)) (hq0_path : q0.IsPath)
    (hq0_dl : ∀ z ∈ q0.support.dropLast, z (Fin.last n) = Fin.last n ∨ z (Fin.last n) ∈ Lcs)
    {lend : ℕ} (hl1 : (n)! - 4 ≤ lend) (hl2 : lend ≤ (n)! - 1) :
    ∃ p : (pancakeGraph (n + 1)).Walk 1 (pancakeEmbed cw w0),
      p.IsPath ∧ p.length = q0.length + lend := by
  obtain ⟨q_end, hqe_path, hqe_len, hqe_supp⟩ := pancakeEmbed_hc4 ih cw hβ_ne hl1 hl2
  let q_full := q0.append q_end
  have hfull_path : q_full.IsPath := by
    refine exists_walk_concat_disjoint q0 q_end hq0_path hqe_path fun z hz1 hz2 ↦ ?_
    rcases eq_or_ne z (pancakeEmbed cw β) with rfl | hnez
    · rfl
    · have hz_dl := mem_support_dropLast_of_ne_end hz1 hnez
      have hzcw := hqe_supp z hz2
      rcases hq0_dl z hz_dl with h1 | h2
      · exact absurd (hzcw.symm.trans h1) hcw
      · exact absurd (hzcw ▸ hLsub (z (Fin.last n)) h2) hcw_notin
  refine ⟨q_full, hfull_path, ?_⟩
  change (q0.append q_end).length = q0.length + lend
  rw [Walk.length_append, hqe_len]

private lemma stitch_hc4_same {n : ℕ} (hn : 4 ≤ n) (ih : PancyclicIH n hn)
    {w0 : Equiv.Perm (Fin n)} {p : (pancakeGraph n).Walk 1 w0} (hp_path : p.IsPath)
    (hp_len : p.length = (n)! - 1) (idx : ℕ) (hidx : idx < p.length)
    (cx cy : Fin (n + 1)) (hcx_ne_last : cx ≠ Fin.last n) (hcy_ne_last : cy ≠ Fin.last n)
    (hcx_ne_cy : cx ≠ cy) (cs_mid : List (Fin (n + 1)))
    (hcx_notin_mid : cx ∉ cs_mid) (hcy_notin_mid : cy ∉ cs_mid)
    (hlast_notin_mid : Fin.last n ∉ cs_mid)
    (ex α_in αx αy α2 : Equiv.Perm (Fin n)) (c2 : Fin (n + 1))
    (q_mid : (pancakeGraph (n + 1)).Walk (pancakeEmbed c2 α2) (pancakeEmbed cy α_in))
    (hq_mid_path : q_mid.IsPath) (hq_mid_len : q_mid.length = (n - 2) * (n)!)
    (hq_mid_supp : ∀ z ∈ q_mid.support.dropLast, z (Fin.last n) ∈ cs_mid)
    (hαx_eq : pancakeEmbed cx αx = embedLast (p.getVert idx) * prefixRev (n + 1) (n + 1))
    (hαy_eq : pancakeEmbed cy αy = embedLast (p.getVert (idx + 1)) * prefixRev (n + 1) (n + 1))
    (hα2 : pancakeEmbed c2 α2 = pancakeEmbed cx ex * prefixRev (n + 1) (n + 1))
    (hαx_ne : αx ≠ ex) (hαy_ne : αy ≠ α_in)
    {l : ℕ} (hl1 : (n + 1)! - 4 ≤ l) (hl2 : l ≤ (n + 1)! - 1) :
    ∃ W : (pancakeGraph (n + 1)).Walk 1 (embedLast w0), W.IsPath ∧ W.length = l := by
  have hn_fact := four_le_fact hn
  have hn1_fact : (n + 1)! = (n + 1) * (n)! := Nat.factorial_succ n
  have hmuln : (n + 1) * (n)! = n * (n)! + (n)! := by ring
  obtain ⟨p1, _, p2, hp1_path, hp2_path, hp1_len, hp2_len, _, _, hp12_disj⟩ :=
    split_isPath_at_index p hp_path idx hidx
  have hel {u : Equiv.Perm (Fin n)} : pancakeEmbed (Fin.last n) u = embedLast u := by
    simp [pancakeEmbed_apply, Equiv.swap_self, Equiv.Perm.one_def]
  let P1 : (pancakeGraph (n + 1)).Walk 1 (embedLast (p.getVert idx)) :=
    (p1.map (pancakeEmbed (Fin.last n)).toHom).copy pancakeEmbed_last_one hel
  have hP1_path : P1.IsPath :=
    (Walk.isPath_copy _ _ _).mpr (hp1_path.map (pancakeEmbed _).injective)
  have hP1_supp : ∀ z ∈ P1.support, z (Fin.last n) = Fin.last n := by
    intro z hz; simp only [P1, Walk.support_copy, Walk.support_map, List.mem_map] at hz
    obtain ⟨u, _, rfl⟩ := hz; exact pancakeEmbed_apply_last _ u
  let P2 : (pancakeGraph (n + 1)).Walk (embedLast (p.getVert (idx + 1))) (embedLast w0) :=
    (p2.map (pancakeEmbed (Fin.last n)).toHom).copy hel hel
  have hP2_path : P2.IsPath :=
    (Walk.isPath_copy _ _ _).mpr (hp2_path.map (pancakeEmbed _).injective)
  have hP2_supp : ∀ z ∈ P2.support, z (Fin.last n) = Fin.last n := by
    intro z hz; simp only [P2, Walk.support_copy, Walk.support_map, List.mem_map] at hz
    obtain ⟨u, _, rfl⟩ := hz; exact pancakeEmbed_apply_last _ u
  have hP12_disj : ∀ z ∈ P1.support, z ∉ P2.support := fun z hz1 hz2 ↦ by
    simp only [P1, P2, Walk.support_copy, Walk.support_map, List.mem_map] at hz1 hz2
    obtain ⟨u1, hu1, rfl⟩ := hz1; obtain ⟨u2, hu2, heq⟩ := hz2
    have h12 := (pancakeEmbed (Fin.last n)).injective heq.symm
    subst h12; exact hp12_disj u1 hu1 hu2
  have hadj_x : (pancakeGraph (n + 1)).Adj (embedLast (p.getVert idx)) (pancakeEmbed cx αx) := by
    rw [hαx_eq]; exact pancakeGraph_adj.mpr ⟨n + 1, by omega, le_rfl, rfl⟩
  obtain ⟨qx, hqx_path, hqx_len, hqx_supp⟩ :=
    pancakeEmbed_hc4 ih cx hαx_ne (l := (n)! - 1) (by omega) le_rfl
  have hadj_ex : (pancakeGraph (n + 1)).Adj (pancakeEmbed cx ex) (pancakeEmbed c2 α2) := by
    rw [hα2]; exact pancakeEmbed_mul_last_adj (by omega) cx ex
  let ly : ℕ := l - n * (n)!
  have hly_bounds : (n)! - 4 ≤ ly ∧ ly ≤ (n)! - 1 := by
    dsimp [ly]; rw [hn1_fact, hmuln] at hl1 hl2; omega
  obtain ⟨qy, hqy_path, hqy_len, hqy_supp⟩ :=
    pancakeEmbed_hc4 ih cy hαy_ne.symm hly_bounds.1 hly_bounds.2
  have hadj_y : (pancakeGraph (n + 1)).Adj (pancakeEmbed cy αy)
      (embedLast (p.getVert (idx + 1))) := by
    rw [hαy_eq]
    have he : (embedLast (p.getVert (idx + 1)) * prefixRev (n + 1) (n + 1)) *
        prefixRev (n + 1) (n + 1) = embedLast (p.getVert (idx + 1)) := by
      rw [mul_assoc, prefixRev_sq, mul_one]
    exact pancakeGraph_adj.mpr ⟨n + 1, by omega, le_rfl, he.symm⟩
  let W5 := Walk.cons hadj_y P2
  have hW5_path : W5.IsPath := Walk.IsPath.cons hP2_path fun hmem ↦
    hcy_ne_last (by simpa [pancakeEmbed_apply_last] using hP2_supp _ hmem)
  let W4 := qy.append W5
  have hW4_path : W4.IsPath := by
    refine exists_walk_concat_disjoint qy W5 hqy_path hW5_path fun z hz1 hz2 ↦ ?_
    change z ∈ (Walk.cons hadj_y P2).support at hz2; rw [Walk.support_cons] at hz2
    rcases List.mem_cons.mp hz2 with rfl | hz2'
    · rfl
    · exact absurd ((hqy_supp z hz1).symm.trans (hP2_supp z hz2')) hcy_ne_last
  have hW4_last : ∀ z ∈ W4.support, z (Fin.last n) = cy ∨ z (Fin.last n) = Fin.last n := by
    intro z hz; simp only [W4, Walk.support_append] at hz
    rcases List.mem_append.mp hz with hqy | hW5z
    · exact Or.inl (hqy_supp z hqy)
    · have hW5z' := List.mem_of_mem_tail hW5z
      change z ∈ (Walk.cons hadj_y P2).support at hW5z'; rw [Walk.support_cons] at hW5z'
      rcases List.mem_cons.mp hW5z' with rfl | hP2z
      · exact Or.inl (pancakeEmbed_apply_last _ _)
      · exact Or.inr (hP2_supp z hP2z)
  have hmid_ne_x_last : ∀ z ∈ q_mid.support, z ≠ pancakeEmbed cy α_in →
      z (Fin.last n) ≠ cx ∧ z (Fin.last n) ≠ Fin.last n := fun z hz hne ↦
    ⟨fun h ↦ hcx_notin_mid (h ▸ hq_mid_supp z (mem_support_dropLast_of_ne_end hz hne)),
      fun h ↦ hlast_notin_mid (h ▸ hq_mid_supp z (mem_support_dropLast_of_ne_end hz hne))⟩
  let W3 := q_mid.append W4
  have hW3_path : W3.IsPath := by
    refine exists_walk_concat_disjoint q_mid W4 hq_mid_path hW4_path fun z hz1 hz2 ↦ ?_
    rcases eq_or_ne z (pancakeEmbed cy α_in) with rfl | hne_in
    · rfl
    · have hz_dl := mem_support_dropLast_of_ne_end hz1 hne_in
      rcases hW4_last z hz2 with h | h
      · exact absurd (h ▸ hq_mid_supp z hz_dl) hcy_notin_mid
      · exact absurd (h ▸ hq_mid_supp z hz_dl) hlast_notin_mid
  let W2 := Walk.cons hadj_ex W3
  have hW2_path : W2.IsPath := Walk.IsPath.cons hW3_path fun hmem ↦ by
    simp only [W3, Walk.support_append] at hmem
    rcases List.mem_append.mp hmem with hmidz | hW4z
    · exact (hmid_ne_x_last _ hmidz fun heq ↦ hcx_ne_cy (by
        have := congrArg (fun f ↦ f (Fin.last n)) heq; simpa using this)).1
        (pancakeEmbed_apply_last cx ex)
    · rcases hW4_last _ (List.mem_of_mem_tail hW4z) with h | h
      · exact hcx_ne_cy (by simpa [pancakeEmbed_apply_last] using h)
      · exact hcx_ne_last (by simpa [pancakeEmbed_apply_last] using h)
  let W1 := qx.append W2
  have hW1_path : W1.IsPath := by
    refine exists_walk_concat_disjoint qx W2 hqx_path hW2_path fun z hz1 hz2 ↦ ?_
    change z ∈ (Walk.cons hadj_ex W3).support at hz2; rw [Walk.support_cons] at hz2
    rcases List.mem_cons.mp hz2 with rfl | hW3z
    · rfl
    · simp only [W3, Walk.support_append] at hW3z
      rcases List.mem_append.mp hW3z with hmidz | hW4z
      · exact absurd (hqx_supp z hz1) (hmid_ne_x_last z hmidz fun heq ↦ hcx_ne_cy (by
          have := congrArg (fun f ↦ f (Fin.last n)) heq
          rw [hqx_supp z hz1, pancakeEmbed_apply_last] at this; exact this)).1
      · rcases hW4_last z (List.mem_of_mem_tail hW4z) with h | h
        · exact absurd ((hqx_supp z hz1).symm.trans h) hcx_ne_cy
        · exact absurd ((hqx_supp z hz1).symm.trans h) hcx_ne_last
  have hW1_not_P1 : ∀ z ∈ P1.support, z ∉ W1.support := fun z hz1 hz2 ↦ by
    have hz_last := hP1_supp z hz1
    simp only [W1, W2, W3, Walk.support_append, Walk.support_cons] at hz2
    rcases List.mem_append.mp hz2 with hqx_z | hrest
    · exact hcx_ne_last ((hqx_supp z hqx_z).symm.trans hz_last)
    · rcases List.mem_cons.mp (List.mem_of_mem_tail hrest) with rfl | hrest2
      · rw [pancakeEmbed_apply_last] at hz_last; exact hcx_ne_last hz_last
      · rcases List.mem_append.mp hrest2 with hmid_z | hW4_z
        · exact (hmid_ne_x_last z hmid_z fun heq ↦ hcy_ne_last (by
            have := congrArg (fun f ↦ f (Fin.last n)) heq
            rw [hz_last, pancakeEmbed_apply_last] at this; exact this.symm)).2 hz_last
        · have hW4_mem := List.mem_of_mem_tail hW4_z; simp only [W4, Walk.support_append] at hW4_mem
          rcases List.mem_append.mp hW4_mem with hqy_z | hW5_z
          · exact hcy_ne_last ((hqy_supp z hqy_z).symm.trans hz_last)
          · have hW5_z' := List.mem_of_mem_tail hW5_z
            change z ∈ (Walk.cons hadj_y P2).support at hW5_z'; rw [Walk.support_cons] at hW5_z'
            rcases List.mem_cons.mp hW5_z' with rfl | hP2_z
            · rw [pancakeEmbed_apply_last] at hz_last; exact hcy_ne_last hz_last
            · exact hP12_disj z hz1 hP2_z
  let W0 := Walk.cons hadj_x W1
  have hW0_path : W0.IsPath := Walk.IsPath.cons hW1_path (hW1_not_P1 _ (Walk.end_mem_support _))
  have hW_path : (P1.append W0).IsPath :=
    exists_walk_concat_disjoint P1 W0 hP1_path hW0_path fun z hz1 hz2 ↦ by
      change z ∈ (Walk.cons hadj_x W1).support at hz2; rw [Walk.support_cons] at hz2
      rcases List.mem_cons.mp hz2 with rfl | h
      · rfl
      · exact (hW1_not_P1 z hz1 h).elim
  refine ⟨P1.append W0, hW_path, ?_⟩
  have hp1_le : P1.length = idx := by simp only [P1, Walk.length_copy, Walk.length_map, hp1_len]
  have hp2_le : P2.length = (n)! - 1 - idx - 1 := by
    simp only [P2, Walk.length_copy, Walk.length_map, hp2_len, hp_len]
  change (P1.append W0).length = l
  simp only [W0, W1, W2, W3, W4, W5, Walk.length_append, Walk.length_cons, hp1_le, hp2_le,
    hqx_len, hq_mid_len, hqy_len]
  have hmul_sub : (n - 2) * (n)! + (n)! + (n)! = n * (n)! := by
    have : n - 2 + 1 + 1 = n := by omega
    calc (n - 2) * (n)! + (n)! + (n)! = (n - 2 + 1 + 1) * (n)! := by ring
      _ = n * (n)! := by rw [this]
  have hid_lt : idx < (n)! - 1 := by omega
  have hly_eq : ly = l - n * (n)! := rfl
  rw [hn1_fact, hmuln] at hl1 hl2; omega

private lemma hc4_same_succ {n : ℕ} (hn : 4 ≤ n) (ih : PancyclicIH n hn)
    (w0 : Equiv.Perm (Fin n)) (hw0_ne : w0 ≠ 1)
    {l : ℕ} (hl1 : (n + 1)! - 4 ≤ l) (hl2 : l ≤ (n + 1)! - 1) :
    ∃ p : (pancakeGraph (n + 1)).Walk 1 (embedLast w0), p.IsPath ∧ p.length = l := by
  have hn_fact := four_le_fact hn
  obtain ⟨p, hp_path, hp_len⟩ := ih.hc4 w0 hw0_ne ((n)! - 1) (by omega) le_rfl
  obtain ⟨i1, i2, hi12, hi2_lt, hx_eq, hy_eq, hxy_ne⟩ :=
    exists_repeated_edge_endpoints hn p hp_path hp_len
  let x1 := p.getVert i1; let x2 := p.getVert i2
  let y1 := p.getVert (i1 + 1); let y2 := p.getVert (i2 + 1)
  have hy1_ne_y2 : y1 ≠ y2 := fun h ↦ by
    have hinj := hp_path.getVert_injOn (by simp; omega) (by simp; omega) h; omega
  let z0 : Fin n := ⟨0, by omega⟩
  let cx : Fin (n + 1) := (x1 z0).castSucc; let cy : Fin (n + 1) := (y1 z0).castSucc
  have hcx_ne_last : cx ≠ Fin.last n := Fin.castSucc_ne_last _
  have hcy_ne_last : cy ≠ Fin.last n := Fin.castSucc_ne_last _
  have hcx_ne_cy : cx ≠ cy := fun h ↦ hxy_ne (Fin.castSucc_injective _ h)
  have hlast_mul (z : Equiv.Perm (Fin n)) :
      (embedLast z * prefixRev (n + 1) (n + 1)) (Fin.last n) = (z z0).castSucc := by
    simpa [pancakeEmbed_apply, Equiv.swap_self, Equiv.Perm.one_def] using
      pancakeEmbed_mul_last_apply_last (by omega) (Fin.last n) z
  obtain ⟨αx1, hαx1⟩ := exists_pancakeEmbed_eq (embedLast x1 * prefixRev (n + 1) (n + 1))
  obtain ⟨αx2, hαx2⟩ := exists_pancakeEmbed_eq (embedLast x2 * prefixRev (n + 1) (n + 1))
  obtain ⟨αy1, hαy1⟩ := exists_pancakeEmbed_eq (embedLast y1 * prefixRev (n + 1) (n + 1))
  obtain ⟨αy2, hαy2⟩ := exists_pancakeEmbed_eq (embedLast y2 * prefixRev (n + 1) (n + 1))
  rw [hlast_mul x1] at hαx1; rw [(hlast_mul x2).trans (by rw [← hx_eq])] at hαx2
  rw [hlast_mul y1] at hαy1; rw [(hlast_mul y2).trans (by rw [← hy_eq])] at hαy2
  have hαy1_ne_y2 : αy1 ≠ αy2 := fun h ↦ hy1_ne_y2 (embedLast_injective
    (mul_right_cancel (hαy1.symm.trans ((congrArg (pancakeEmbed cy) h).trans hαy2))))
  obtain ⟨cs, hcs_nd, _, hcx_notin, hcy_notin, hcs_len, hcs_cov⟩ :=
    exists_fin_erase_nodup (by omega) cx cy hcx_ne_cy
  let cs_mid := cs.erase (Fin.last n)
  have hlast_in_cs : Fin.last n ∈ cs :=
    (hcs_cov (Fin.last n)).elim (fun h ↦ (hcx_ne_last h.symm).elim)
      (fun h ↦ h.elim (fun h2 ↦ (hcy_ne_last h2.symm).elim) id)
  have hmid_len : cs_mid.length = n - 2 := by
    rw [List.length_erase_of_mem hlast_in_cs, hcs_len]; omega
  have hmid_ne : cs_mid ≠ [] := fun hem ↦ by
    have := congrArg List.length hem; rw [hmid_len] at this
    simp only [List.length_nil] at this; omega
  let c2 := cs_mid.head hmid_ne
  have hcx_ne_c2 : cx ≠ c2 := fun h ↦ hcx_notin (h ▸ List.mem_of_mem_erase (List.head_mem hmid_ne))
  obtain ⟨ex, hex_ne1, hex_ne2, hex_cross⟩ :=
    exists_cross_exit_target_ne hn cx c2 hcx_ne_c2 αx1 αx2
  obtain ⟨α2, hα2⟩ := exists_pancakeEmbed_eq (pancakeEmbed cx ex * prefixRev (n + 1) (n + 1))
  rw [hex_cross] at hα2
  have hcy_notin_mid : cy ∉ cs_mid := fun h ↦ hcy_notin (List.mem_of_mem_erase h)
  obtain ⟨α_in, q_mid, _, hq_mid_path, hq_mid_len, hq_mid_supp, _, _⟩ :=
    exists_copy_chain hn ih cs_mid (hcs_nd.erase _) hmid_ne cy hcy_notin_mid α2 ((n - 2) * (n)!)
      (by rw [hmid_len]; exact Nat.mul_le_mul_left _ (by omega)) (by rw [hmid_len])
  have hlast_notin_mid : Fin.last n ∉ cs_mid := hcs_nd.not_mem_erase
  have hcx_notin_mid : cx ∉ cs_mid := fun h ↦ hcx_notin (List.mem_of_mem_erase h)
  by_cases hhit : α_in = αy1
  · exact stitch_hc4_same hn ih hp_path hp_len i2 hi2_lt cx cy hcx_ne_last hcy_ne_last
      hcx_ne_cy cs_mid hcx_notin_mid hcy_notin_mid hlast_notin_mid ex α_in αx2 αy2 α2 c2
      q_mid hq_mid_path hq_mid_len hq_mid_supp hαx2 hαy2 hα2 hex_ne2.symm
      (fun h ↦ hαy1_ne_y2 (hhit.symm.trans h.symm)) hl1 hl2
  · exact stitch_hc4_same hn ih hp_path hp_len i1 (by omega) cx cy hcx_ne_last hcy_ne_last
      hcx_ne_cy cs_mid hcx_notin_mid hcy_notin_mid hlast_notin_mid ex α_in αx1 αy1 α2 c2
      q_mid hq_mid_path hq_mid_len hq_mid_supp hαx1 hαy1 hα2 hex_ne1.symm
      (Ne.symm hhit) hl1 hl2

private lemma hc4_succ {n : ℕ} (hn : 4 ≤ n) (ih : PancyclicIH n hn)
    (w : Equiv.Perm (Fin (n + 1))) (hw : w ≠ 1) {l : ℕ}
    (hl1 : (n + 1)! - 4 ≤ l) (hl2 : l ≤ (n + 1)! - 1) :
    ∃ p : (pancakeGraph (n + 1)).Walk 1 w, p.IsPath ∧ p.length = l := by
  have hn_fact := four_le_fact hn
  have hn1_fact : (n + 1)! = (n + 1) * (n)! := Nat.factorial_succ n
  let cw := w (Fin.last n)
  obtain ⟨w0, hw0⟩ := exists_pancakeEmbed_eq w
  change pancakeEmbed cw w0 = w at hw0
  by_cases hcw : cw = Fin.last n
  · have hw0_ne : w0 ≠ 1 := fun h1 ↦ hw (by rw [← hw0, hcw, h1, pancakeEmbed_last_one])
    obtain ⟨p, hp_path, hp_len⟩ := hc4_same_succ hn ih w0 hw0_ne hl1 hl2
    have hweq : embedLast w0 = w := by
      rw [← hw0, hcw]; simp [pancakeEmbed_apply, Equiv.swap_self, Equiv.Perm.one_def]
    exact ⟨p.copy rfl hweq, by rw [Walk.isPath_copy]; exact hp_path,
      by rw [Walk.length_copy]; exact hp_len⟩
  · obtain ⟨c1, c2, cs, csA, csB, hc1_ne_c2, hA_nd, hB_nd, hAne, hBne,
        hlast_notin, hcw_notin, hmemA, hmemB, hlenA, hlenB, hlast_eq⟩ :=
      exists_fin_erase_two_choices hn (Fin.last n) cw (Ne.symm hcw)
    have hLmid : (n - 1) * 4 ≤ (n - 1) * (n)! := Nat.mul_le_mul_left _ (by omega)
    obtain ⟨βA, qA, xA, hqA_path, hqA_len, hqA_dl, hβA_eq, hxA_last⟩ :=
      exists_copy_chain_from_one hn ih csA hA_nd hAne cw
        (fun h ↦ hlast_notin (hmemA _ h)) (fun h ↦ hcw_notin (hmemA _ h)) hcw ((n)! - 1)
        ((n - 1) * (n)!) ⟨by omega, le_rfl⟩ ⟨by rw [hlenA]; exact hLmid, by rw [hlenA]⟩
    obtain ⟨βB, qB, xB, hqB_path, hqB_len, hqB_dl, hβB_eq, hxB_last⟩ :=
      exists_copy_chain_from_one hn ih csB hB_nd hBne cw
        (fun h ↦ hlast_notin (hmemB _ h)) (fun h ↦ hcw_notin (hmemB _ h)) hcw ((n)! - 1)
        ((n - 1) * (n)!) ⟨by omega, le_rfl⟩ ⟨by rw [hlenB]; exact hLmid, by rw [hlenB]⟩
    have hβ_ne : βA ≠ βB := fun heq ↦ by
      have hx_eq : xA = xB := mul_right_cancel
        (hβA_eq.symm.trans ((congrArg (pancakeEmbed cw) heq).trans hβB_eq))
      have ⟨hlA, hlB⟩ := hlast_eq hAne hBne
      exact hc1_ne_c2 (hlA.symm.trans (hxA_last.symm.trans
        ((congrArg (fun f ↦ f (Fin.last n)) hx_eq).trans (hxB_last.trans hlB))))
    have hmul_eq : (n)! - 1 + 1 + (n - 1) * (n)! = n * (n)! := by
      have h1 : 1 ≤ (n)! := by omega
      have h2 : n - 1 + 1 = n := by omega
      calc (n)! - 1 + 1 + (n - 1) * (n)! = (n)! + (n - 1) * (n)! := by omega
        _ = (n - 1 + 1) * (n)! := by ring
        _ = n * (n)! := by rw [h2]
    let lend := l - n * (n)!
    have h_end_bounds : (n)! - 4 ≤ lend ∧ lend ≤ (n)! - 1 := by
      dsimp [lend]; rw [hn1_fact] at hl1 hl2
      have h1 : (n + 1) * (n)! = n * (n)! + (n)! := by ring
      omega
    have hwrap : ∀ (p : (pancakeGraph (n + 1)).Walk 1 (pancakeEmbed cw w0)),
        p.IsPath → p.length = qA.length + lend →
        ∃ q : (pancakeGraph (n + 1)).Walk 1 w, q.IsPath ∧ q.length = l := fun p hp hplen ↦
      ⟨p.copy rfl hw0, by rw [Walk.isPath_copy]; exact hp, by
        rw [Walk.length_copy, hplen, hqA_len, hmul_eq]; dsimp [lend]; rw [hn1_fact] at hl1; omega⟩
    by_cases hhit : βA = w0
    · obtain ⟨p, hp, hplen⟩ := join_prefix_end_walk ih hcw hcw_notin hmemB
        (fun h ↦ hβ_ne (hhit.trans h.symm)) qB hqB_path hqB_dl h_end_bounds.1 h_end_bounds.2
      exact hwrap p hp (hplen.trans (by rw [hqB_len, hqA_len]))
    · obtain ⟨p, hp, hplen⟩ := join_prefix_end_walk ih hcw hcw_notin hmemA
        hhit qA hqA_path hqA_dl h_end_bounds.1 h_end_bounds.2
      exact hwrap p hp hplen

private lemma exists_walk_one_to_embed_apply_eq {n : ℕ} (hn : 4 ≤ n) (ih : PancyclicIH n hn)
    (c_last : Fin (n + 1)) (hcl_ne_last : c_last ≠ Fin.last n) (k0 : Fin n)
    {l : ℕ} (hl1 : (n)! ≤ l) (hl2 : l ≤ (n + 1)! - 1) :
    ∃ (w_end : Equiv.Perm (Fin n))
      (W : (pancakeGraph (n + 1)).Walk 1 (pancakeEmbed c_last w_end)),
      w_end ⟨0, by omega⟩ = k0 ∧ W.IsPath ∧ W.length = l := by
  have hn_fact := four_le_fact hn
  have h4n := four_mul_add_three_le_fact hn
  have hn1_fact : (n + 1)! = (n + 1) * (n)! := Nat.factorial_succ n
  obtain ⟨cs, hcs_nd, hcs_ne, hlast_notin, hcl_notin, hcs_len, _⟩ :=
    exists_fin_erase_nodup (by omega) (Fin.last n) c_last hcl_ne_last.symm
  let l0 := min ((n)! - 1) (l - 4 * n)
  let l_end := min ((n)! - 1) (l - l0 - 1 - (n - 1) * 4)
  let Lmid := l - l0 - 1 - l_end
  have hmn4 : (n - 1) * 4 = 4 * n - 4 := by omega
  have hmul : (n + 1) * (n)! = (n)! + (n)! + (n - 1) * (n)! := by
    have : n - 1 + 1 + 1 = n + 1 := by omega
    calc (n + 1) * (n)! = (n - 1 + 1 + 1) * (n)! := by rw [this]
      _ = (n)! + (n)! + (n - 1) * (n)! := by ring
  have hl0_bounds : 3 ≤ l0 ∧ l0 ≤ (n)! - 1 := by dsimp [l0]; omega
  have hle_bounds : 3 ≤ l_end ∧ l_end ≤ (n)! - 1 := by
    refine ⟨le_min (by omega) ?_, min_le_left _ _⟩
    by_cases h1 : (n)! - 1 ≤ l - 4 * n <;> simp only [l0] <;> omega
  have hLmid_bounds : (n - 1) * 4 ≤ Lmid ∧ Lmid ≤ (n - 1) * (n)! := by
    rw [hn1_fact, hmul] at hl2
    have hle_le : l_end ≤ l - l0 - 1 - (n - 1) * 4 := min_le_right _ _
    have hsum1 : l0 + 1 + l_end ≤ l := by
      have h1 : l0 ≤ l - 4 * n := min_le_right _ _
      have h3 : 3 ≤ l_end := hle_bounds.1
      omega
    have hub : l - l0 - 1 - l_end ≤ (n - 1) * (n)! := by
      by_cases h1 : (n)! - 1 ≤ l - 4 * n
      · have hl0eq : l0 = (n)! - 1 := min_eq_left h1
        have h_diff1 : l - l0 - 1 = l - (n)! := by omega
        by_cases h2 : (n)! - 1 ≤ l - l0 - 1 - (n - 1) * 4
        · have hleeq : l_end = (n)! - 1 := min_eq_left h2
          omega
        · have hleeq : l_end = l - l0 - 1 - (n - 1) * 4 := min_eq_right (by omega)
          have h4n_le : (n - 1) * 4 ≤ (n - 1) * (n)! := Nat.mul_le_mul_left _ (by omega)
          omega
      · have hl0eq : l0 = l - 4 * n := min_eq_right (by omega)
        have h4 : l - l0 = 4 * n := by omega
        have hle_le2 : 3 ≤ l_end := hle_bounds.1
        have h4n_le : 4 * n - 1 - l_end ≤ (n - 1) * (n)! := by
          have := four_mul_add_three_le_fact hn
          have hmul_le : (n)! ≤ (n - 1) * (n)! :=
            Nat.le_mul_of_pos_left _ (by omega)
          omega
        omega
    refine ⟨by dsimp [Lmid]; omega, by dsimp [Lmid]; exact hub⟩
  obtain ⟨β, q0, _, hq0_path, hq0_len, hq0_dl, _, _⟩ :=
    exists_copy_chain_from_one hn ih cs hcs_nd hcs_ne c_last hlast_notin hcl_notin hcl_ne_last
      l0 Lmid hl0_bounds (by rw [hcs_len]; exact hLmid_bounds)
  let z0 : Fin n := ⟨0, by omega⟩
  let j_target : Fin n := β⁻¹ k0
  obtain ⟨u_end, pu_end, hw_eq, hpu_end_path, hpu_end_len⟩ :
      ∃ (u_end : Equiv.Perm (Fin n)) (pu_end : (pancakeGraph n).Walk 1 u_end),
        (β * u_end) z0 = k0 ∧ pu_end.IsPath ∧ pu_end.length = l_end := by
    by_cases hj0 : j_target = z0
    · obtain ⟨u, pu, _, hu0, hpu, hlen⟩ := ih.s0 l_end hle_bounds.1 hle_bounds.2
      exact ⟨u, pu, by
        change β (u ⟨0, by omega⟩) = k0
        rw [hu0]; change β z0 = k0; rw [← hj0]; exact Equiv.apply_symm_apply β k0, hpu, hlen⟩
    · obtain ⟨u, pu, hu0, hpu, hlen⟩ := ih.sAll j_target hj0 l_end (by omega) hle_bounds.2
      exact ⟨u, pu, by
        rw [Equiv.Perm.mul_apply, hu0]; exact Equiv.apply_symm_apply β k0, hpu, hlen⟩
  obtain ⟨q_end, hqe_len, hqe_supp, hqe_path⟩ := pancakeEmbed_translate_walk c_last β pu_end
  have hgoal_eq : pancakeEmbed c_last (β * 1⁻¹ * u_end) = pancakeEmbed c_last (β * u_end) := by
    simp
  let q_end' := q_end.copy rfl hgoal_eq
  let W := q0.append q_end'
  have hW_path : W.IsPath := by
    refine exists_walk_concat_disjoint q0 q_end' hq0_path
      (by rw [Walk.isPath_copy]; exact hqe_path.mpr hpu_end_path) fun z hz1 hz2 ↦ ?_
    rcases eq_or_ne z (pancakeEmbed c_last β) with rfl | hnez
    · rfl
    · rw [Walk.support_copy] at hz2
      have hzc := hqe_supp z hz2
      rcases hq0_dl z (mem_support_dropLast_of_ne_end hz1 hnez) with h1 | h2
      · exact absurd (hzc.symm.trans h1) hcl_ne_last
      · exact absurd (hzc ▸ h2) hcl_notin
  refine ⟨β * u_end, W, hw_eq, hW_path, ?_⟩
  change (q0.append (q_end.copy rfl hgoal_eq)).length = l
  rw [Walk.length_append, Walk.length_copy, hq0_len, hqe_len, hpu_end_len]
  have hsum : l0 + 1 + l_end ≤ l := by
    have h1 : l0 ≤ l - 4 * n := min_le_right _ _
    have h2 : l_end ≤ l - l0 - 1 - (n - 1) * 4 := min_le_right _ _
    omega
  dsimp [Lmid]; omega

private lemma s0_succ {n : ℕ} (hn : 4 ≤ n) (ih : PancyclicIH n hn)
    {l : ℕ} (hl1 : 3 ≤ l) (hl2 : l ≤ (n + 1)! - 1) :
    ∃ (w : Equiv.Perm (Fin (n + 1))) (p : (pancakeGraph (n + 1)).Walk 1 w),
      w ≠ 1 ∧ w 0 = 0 ∧ p.IsPath ∧ p.length = l := by
  by_cases hsmall : l ≤ (n)! - 1
  · obtain ⟨u, pu, hu_ne, hu0, hpu_path, hpu_len⟩ := ih.s0 l hl1 hsmall
    obtain ⟨p, hp_len, _, hp_path⟩ := lift_walk_last pu
    refine ⟨embedLast u, p, fun hw1 ↦ hu_ne (embedLast_injective
      (hw1.trans (map_one (embedLastHom n)).symm)), ?_, hp_path.mpr hpu_path,
      by rw [hp_len, hpu_len]⟩
    have h0cast : (0 : Fin (n + 1)) = (⟨0, by omega⟩ : Fin n).castSucc := rfl
    rw [h0cast, embedLast_apply_castSucc, hu0]
  · let c_last : Fin (n + 1) := ⟨1, by omega⟩
    have hcl_ne_zero : c_last ≠ 0 := Fin.ne_of_val_ne (by simp [c_last])
    have hcl_ne_last : c_last ≠ Fin.last n := Fin.ne_of_val_ne (by simp [c_last]; omega)
    obtain ⟨w_end, W, hw_eq0, hW_path, hW_len⟩ :=
      exists_walk_one_to_embed_apply_eq hn ih c_last hcl_ne_last ⟨0, by omega⟩ (by omega) hl2
    refine ⟨pancakeEmbed c_last w_end, W, ?_, ?_, hW_path, hW_len⟩
    · intro hw1
      have hlast := congrArg (fun f : Equiv.Perm (Fin (n + 1)) ↦ f (Fin.last n)) hw1
      simp only [pancakeEmbed_apply_last, Equiv.Perm.one_apply] at hlast
      exact hcl_ne_last hlast
    · have h0_cast : (0 : Fin (n + 1)) = (⟨0, by omega⟩ : Fin n).castSucc := rfl
      simp only [pancakeEmbed_apply, Equiv.Perm.mul_apply, h0_cast, embedLast_apply_castSucc,
        hw_eq0]
      exact Equiv.swap_apply_of_ne_of_ne hcl_ne_zero.symm (fin_zero_ne_last (by omega))

private lemma sAll_small_last {n : ℕ} (hn : 4 ≤ n) (ih : PancyclicIH n hn)
    {l : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ (n)! - 1) :
    ∃ (w : Equiv.Perm (Fin (n + 1))) (p : (pancakeGraph (n + 1)).Walk 1 w),
      w 0 = Fin.last n ∧ p.IsPath ∧ p.length = l := by
  have hrevn0 : prefixRev (n + 1) (n + 1) 0 = Fin.last n := by
    ext; rw [prefixRev_val_lt (by simp)]; simp
  by_cases hl1' : l = 1
  · subst hl1'
    have hadj : (pancakeGraph (n + 1)).Adj 1 (prefixRev (n + 1) (n + 1)) :=
      pancakeGraph_adj.mpr ⟨n + 1, by omega, le_rfl, (one_mul _).symm⟩
    refine ⟨prefixRev (n + 1) (n + 1), Walk.cons hadj Walk.nil, hrevn0, ?_, by simp⟩
    exact Walk.IsPath.cons Walk.IsPath.nil (by
      simp [(prefixRev_ne_one (n := n + 1) (k := n + 1) (by omega) le_rfl).symm])
  · by_cases hl2' : l = 2
    · subst hl2'
      let v1 := prefixRev (n + 1) 2
      let v2 := v1 * prefixRev (n + 1) (n + 1)
      have hv1_0 : v1 0 = ⟨1, by omega⟩ := by
        have hlt0 : (0 : Fin (n + 1)).val < min 2 (n + 1) := by
          rw [min_eq_left (by omega : 2 ≤ n + 1)]; simp
        rw [show v1 0 = prefixRev (n + 1) 2 0 from rfl, prefixRev_apply_lt hlt0]
        ext; simp [min_eq_left (by omega : 2 ≤ n + 1)]
      have hv1_last : v1 (Fin.last n) = Fin.last n := prefixRev_apply_ge (by simp; omega)
      have hv2_0 : v2 0 = Fin.last n := by
        simp [v2, Equiv.Perm.mul_apply, hrevn0, hv1_last]
      have ha1 : (pancakeGraph (n + 1)).Adj 1 v1 :=
        pancakeGraph_adj.mpr ⟨2, le_rfl, by omega, (one_mul _).symm⟩
      have ha2 : (pancakeGraph (n + 1)).Adj v1 v2 :=
        pancakeGraph_adj.mpr ⟨n + 1, by omega, le_rfl, rfl⟩
      let w : (pancakeGraph (n + 1)).Walk 1 v2 := Walk.cons ha1 (Walk.cons ha2 Walk.nil)
      have hne {a b : Equiv.Perm (Fin (n + 1))} (h : (a 0).val ≠ (b 0).val) : a ≠ b :=
        fun hab ↦ h (congrArg (fun f ↦ (f 0).val) hab)
      refine ⟨v2, w, hv2_0, Walk.IsPath.mk' ?_, rfl⟩
      simp only [w, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hne (by simp [hv1_0]), hne (by simp [hv2_0]; omega)⟩,
        hne (by simp [hv1_0, hv2_0]; omega)⟩
    · by_cases hl3' : l = 3
      · subst hl3'
        let v1 := prefixRev (n + 1) 2; let v2 := v1 * prefixRev (n + 1) 3
        let v3 := v2 * prefixRev (n + 1) (n + 1)
        have ha1 : (pancakeGraph (n + 1)).Adj 1 v1 :=
          pancakeGraph_adj.mpr ⟨2, le_rfl, by omega, (one_mul _).symm⟩
        have ha2 : (pancakeGraph (n + 1)).Adj v1 v2 :=
          pancakeGraph_adj.mpr ⟨3, by omega, by omega, rfl⟩
        have ha3 : (pancakeGraph (n + 1)).Adj v2 v3 :=
          pancakeGraph_adj.mpr ⟨n + 1, by omega, le_rfl, rfl⟩
        let w : (pancakeGraph (n + 1)).Walk 1 v3 :=
          Walk.cons ha1 (Walk.cons ha2 (Walk.cons ha3 Walk.nil))
        have hv1_0 : v1 0 = ⟨1, by omega⟩ := by
          have hlt0 : (0 : Fin (n + 1)).val < min 2 (n + 1) := by
            rw [min_eq_left (by omega : 2 ≤ n + 1)]; simp
          rw [show v1 0 = prefixRev (n + 1) 2 0 from rfl, prefixRev_apply_lt hlt0]
          ext; simp [min_eq_left (by omega : 2 ≤ n + 1)]
        have hv2_0 : v2 0 = ⟨2, by omega⟩ := by
          have hlt0 : (0 : Fin (n + 1)).val < min 3 (n + 1) := by
            rw [min_eq_left (by omega : 3 ≤ n + 1)]; simp
          have h03 : prefixRev (n + 1) 3 0 = ⟨2, by omega⟩ := by
            rw [prefixRev_apply_lt hlt0]; ext; simp [min_eq_left (by omega : 3 ≤ n + 1)]
          simp only [v2, Equiv.Perm.mul_apply, h03]
          exact prefixRev_apply_ge (by simp [min_eq_left (by omega : 2 ≤ n + 1)])
        have hv3_0 : v3 0 = Fin.last n := by
          have h3l : prefixRev (n + 1) 3 (Fin.last n) = Fin.last n :=
            prefixRev_apply_ge (by simp; omega)
          have h1l : v1 (Fin.last n) = Fin.last n := prefixRev_apply_ge (by simp; omega)
          simp [v3, v2, Equiv.Perm.mul_apply, hrevn0, h3l, h1l]
        have hne {a b : Equiv.Perm (Fin (n + 1))} (h : (a 0).val ≠ (b 0).val) : a ≠ b :=
          fun hab ↦ h (congrArg (fun f ↦ (f 0).val) hab)
        refine ⟨v3, w, hv3_0, Walk.IsPath.mk' ?_, rfl⟩
        simp only [w, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨hne (by simp [hv1_0]), hne (by simp [hv2_0]), hne (by simp [hv3_0]; omega)⟩,
          ⟨hne (by simp [hv1_0, hv2_0]), hne (by simp [hv1_0, hv3_0]; omega)⟩,
          hne (by simp [hv2_0, hv3_0]; omega)⟩
      · let y0 : Equiv.Perm (Fin (n + 1)) := prefixRev (n + 1) (n + 1)
        have hy0_last : y0 (Fin.last n) = 0 := by ext; rw [prefixRev_val_lt (by simp)]; simp
        obtain ⟨α0, hα0⟩ := exists_pancakeEmbed_eq y0
        rw [hy0_last] at hα0
        let z0 : Fin n := ⟨0, by omega⟩
        have hα0_0 : α0 z0 = z0 := by
          have hy0_0 : y0 0 = Fin.last n := hrevn0
          rw [← hα0, pancakeEmbed_apply, Equiv.Perm.mul_apply,
            show (0 : Fin (n + 1)) = z0.castSucc from rfl, embedLast_apply_castSucc] at hy0_0
          have heq0 : (α0 z0).castSucc = (0 : Fin (n + 1)) :=
            (Equiv.swap (0 : Fin (n + 1)) (Fin.last n)).injective
              (hy0_0.trans (Equiv.swap_apply_left (0 : Fin (n + 1)) (Fin.last n)).symm)
          exact Fin.ext (by simpa [z0] using congrArg Fin.val heq0)
        obtain ⟨u, pu, _, hu0, hpu_path, hpu_len⟩ := ih.s0 (l - 1) (by omega) (by omega)
        obtain ⟨q_in, hqin_len, hqin_supp, hqin_path⟩ := pancakeEmbed_translate_walk 0 α0 pu
        have hadj : (pancakeGraph (n + 1)).Adj 1 (pancakeEmbed 0 α0) := by
          rw [hα0]; exact pancakeGraph_adj.mpr ⟨n + 1, by omega, le_rfl, (one_mul _).symm⟩
        let W := Walk.cons hadj q_in
        have hW_path : W.IsPath := Walk.IsPath.cons (hqin_path.mpr hpu_path) fun hmem ↦ by
          have hv := congrArg Fin.val (hqin_supp 1 hmem)
          simp only [Equiv.Perm.one_apply, Fin.val_last, Fin.val_zero] at hv; omega
        refine ⟨pancakeEmbed 0 (α0 * 1⁻¹ * u), W, ?_, hW_path, ?_⟩
        · have hmul0 : (α0 * (1 : Equiv.Perm (Fin n))⁻¹ * u) z0 = z0 := by
            simp only [inv_one, mul_one, Equiv.Perm.mul_apply]
            change α0 (u ⟨0, by omega⟩) = z0; rw [hu0]; exact hα0_0
          rw [pancakeEmbed_apply, Equiv.Perm.mul_apply,
            show (0 : Fin (n + 1)) = z0.castSucc from rfl, embedLast_apply_castSucc, hmul0]
          exact Equiv.swap_apply_left 0 (Fin.last n)
        · change (Walk.cons hadj q_in).length = l; rw [Walk.length_cons, hqin_len, hpu_len]; omega

private lemma sAll_succ {n : ℕ} (hn : 4 ≤ n) (ih : PancyclicIH n hn)
    (j : Fin (n + 1)) (hj : j ≠ 0) {l : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ (n + 1)! - 1) :
    ∃ (w : Equiv.Perm (Fin (n + 1))) (p : (pancakeGraph (n + 1)).Walk 1 w),
      w 0 = j ∧ p.IsPath ∧ p.length = l := by
  by_cases hsmall : l ≤ (n)! - 1
  · by_cases hjlast : j = Fin.last n
    · subst hjlast; exact sAll_small_last hn ih hl1 hsmall
    · let j0 : Fin n := ⟨j.val, Fin.val_lt_last fun hv ↦ hjlast (Fin.ext (by simp [hv]))⟩
      have hj0_ne : j0 ≠ ⟨0, by omega⟩ := fun h ↦ hj (Fin.ext (by
        have := congrArg Fin.val h; simpa [j0] using this))
      obtain ⟨u, pu, hu0, hpu_path, hpu_len⟩ := ih.sAll j0 hj0_ne l hl1 hsmall
      obtain ⟨p, hp_len, _, hp_path⟩ := lift_walk_last pu
      refine ⟨embedLast u, p, ?_, hp_path.mpr hpu_path, by rw [hp_len, hpu_len]⟩
      rw [show (0 : Fin (n + 1)) = (⟨0, by omega⟩ : Fin n).castSucc from rfl,
        embedLast_apply_castSucc, hu0]
      exact Fin.ext rfl
  · obtain ⟨c_last, hcl_ne_j, hcl_ne_last⟩ := exists_other_fin_pair (by omega) j
    let tgt_j := Equiv.swap c_last (Fin.last n) j
    have htgt_ne : tgt_j ≠ Fin.last n := cross_copy_exit_val_ne c_last j hcl_ne_j
    let k0 : Fin n := ⟨tgt_j.val, Fin.val_lt_last fun hv ↦ htgt_ne (Fin.ext (by simp [hv]))⟩
    obtain ⟨w_end, W, hw_eqj, hW_path, hW_len⟩ :=
      exists_walk_one_to_embed_apply_eq hn ih c_last hcl_ne_last k0 (by omega) hl2
    refine ⟨pancakeEmbed c_last w_end, W, ?_, hW_path, hW_len⟩
    have hk0 : k0.castSucc = tgt_j := Fin.ext rfl
    simp only [pancakeEmbed_apply, Equiv.Perm.mul_apply,
      show (0 : Fin (n + 1)) = (⟨0, by omega⟩ : Fin n).castSucc from rfl,
      embedLast_apply_castSucc, hw_eqj, hk0, tgt_j, Equiv.swap_apply_self]

private lemma cyc_from_path_to_entry {n : ℕ} {α_entry : Equiv.Perm (Fin n)}
    (hadj_entry : (pancakeGraph (n + 1)).Adj (pancakeEmbed 0 α_entry) 1)
    {p_path : (pancakeGraph (n + 1)).Walk 1 (pancakeEmbed 0 α_entry)}
    (hp_isPath : p_path.IsPath) (hp_len : 2 ≤ p_path.length) :
    ∃ c : (pancakeGraph (n + 1)).Walk 1 1, c.IsCycle ∧ c.length = p_path.length + 1 := by
  have h_not_edge : s(1, pancakeEmbed 0 α_entry) ∉ p_path.reverse.edges := by
    intro hmem
    rw [Walk.edges_reverse, List.mem_reverse] at hmem
    have hget : p_path.getVert 1 = p_path.getVert p_path.length := by
      rw [Walk.getVert_length]; exact (hp_isPath.eq_snd_of_mem_edges hmem).symm
    have hinj := hp_isPath.getVert_injOn (show (1 : ℕ) ≤ p_path.length by omega) (by simp) hget
    omega
  exact ⟨Walk.cons hadj_entry.symm p_path.reverse,
    (Walk.cons_isCycle_iff p_path.reverse hadj_entry.symm).mpr ⟨hp_isPath.reverse, h_not_edge⟩,
    by rw [Walk.length_cons, Walk.length_reverse]⟩

private lemma cyc_succ {n : ℕ} (hn : 4 ≤ n) (ih : PancyclicIH n hn)
    {L : ℕ} (hL1 : 6 ≤ L) (hL2 : L ≤ (n + 1)!) :
    ∃ (v : Equiv.Perm (Fin (n + 1))) (c : (pancakeGraph (n + 1)).Walk v v),
      c.IsCycle ∧ c.length = L := by
  have hn_fact := four_le_fact hn
  have hn1_fact : (n + 1)! = (n + 1) * (n)! := Nat.factorial_succ n
  by_cases hsmall : L ≤ (n)!
  · obtain ⟨v, c, hc_cyc, hc_len⟩ := ih.cyc L hL1 hsmall
    exact ⟨pancakeEmbed (Fin.last n) v, c.map (pancakeEmbed (Fin.last n)).toHom,
      hc_cyc.map (pancakeEmbed (Fin.last n)).injective, by rw [Walk.length_map, hc_len]⟩
  · let e_entry : Equiv.Perm (Fin (n + 1)) := prefixRev (n + 1) (n + 1)
    have he_last : e_entry (Fin.last n) = 0 := by ext; rw [prefixRev_val_lt (by simp)]; simp
    obtain ⟨α_entry, hα_entry⟩ := exists_pancakeEmbed_eq e_entry
    rw [he_last] at hα_entry
    have hadj_entry : (pancakeGraph (n + 1)).Adj (pancakeEmbed 0 α_entry) 1 := by
      rw [hα_entry]
      exact pancakeGraph_adj.mpr ⟨n + 1, by omega, le_rfl, (prefixRev_sq (n + 1) (n + 1)).symm⟩
    by_cases h2n : L ≤ 2 * (n)!
    · let l_end := min ((n)! - 1) (max ((n)! - 4) (L - 5)); let l0 := L - 2 - l_end
      have hle_bounds : (n)! - 4 ≤ l_end ∧ l_end ≤ (n)! - 1 := by dsimp [l_end]; omega
      have hl0_bounds : 3 ≤ l0 ∧ l0 ≤ (n)! - 1 := by dsimp [l0, l_end]; omega
      have hlast_ne_zero : Fin.last n ≠ (0 : Fin (n + 1)) := (fin_zero_ne_last (by omega)).symm
      obtain ⟨u0, pu0, hpu0_path, hpu0_len, hcross⟩ :=
        exists_cross_exit_target hn ih (Fin.last n) 0 hlast_ne_zero 1 l0 hl0_bounds.1 hl0_bounds.2
      have hu0_ne_one : u0 ≠ 1 := fun h1 ↦ by
        have hget : pu0.getVert 0 = pu0.getVert pu0.length := by simp [Walk.getVert_length, h1]
        have hinj := hpu0_path.getVert_injOn (by simp) (by simp) hget; omega
      obtain ⟨q0, hq0_len, hq0_supp, hq0_path⟩ := lift_walk_last pu0
      let y1 := embedLast u0 * prefixRev (n + 1) (n + 1)
      have hy1_last : y1 (Fin.last n) = 0 := by
        have hml := pancakeEmbed_mul_last_apply_last (by omega) (Fin.last n) u0
        simp only [pancakeEmbed_apply, Equiv.swap_self] at hml
        have hy_eq : y1 (Fin.last n) = Equiv.swap (Fin.last n) (Fin.last n)
            (u0 ⟨0, by omega⟩).castSucc := by simpa [y1] using hml
        rw [hy_eq]; simpa [Equiv.Perm.mul_apply] using hcross
      obtain ⟨α1, hα1⟩ := exists_pancakeEmbed_eq y1; rw [hy1_last] at hα1
      have hα1_ne_entry : α1 ≠ α_entry := fun heq ↦ hu0_ne_one (embedLast_injective
        (mul_right_cancel (by
          have h1 : embedLast (1 : Equiv.Perm (Fin n)) = 1 := map_one (embedLastHom n)
          calc embedLast u0 * prefixRev (n + 1) (n + 1) = pancakeEmbed 0 α1 := hα1.symm
            _ = pancakeEmbed 0 α_entry := congrArg (pancakeEmbed 0) heq
            _ = embedLast 1 * prefixRev (n + 1) (n + 1) := by rw [h1, one_mul]; exact hα_entry)))
      have hadj1 : (pancakeGraph (n + 1)).Adj (embedLast u0) (pancakeEmbed 0 α1) := by
        rw [hα1]; exact pancakeGraph_adj.mpr ⟨n + 1, by omega, le_rfl, rfl⟩
      obtain ⟨q1, hq1_path, hq1_len, hq1_supp⟩ :=
        pancakeEmbed_hc4 ih 0 hα1_ne_entry hle_bounds.1 hle_bounds.2
      let p_tail := Walk.cons hadj1 q1
      have hu0_notin_q1 : embedLast u0 ∉ q1.support := fun hmem ↦
        hlast_ne_zero ((embedLast_apply_last u0).symm.trans (hq1_supp _ hmem))
      let p_path := q0.append p_tail
      have hp_isPath : p_path.IsPath := by
        refine exists_walk_concat_disjoint q0 p_tail (hq0_path.mpr hpu0_path)
          (Walk.IsPath.cons hq1_path hu0_notin_q1) fun z hz1 hz2 ↦ ?_
        rw [Walk.support_cons] at hz2; rcases List.mem_cons.mp hz2 with rfl | hz2'
        · rfl
        · exact absurd ((hq0_supp z hz1).symm.trans (hq1_supp z hz2')) hlast_ne_zero
      have hplen : p_path.length = L - 1 := by
        simp only [p_path, p_tail, Walk.length_append, Walk.length_cons, hq0_len, hpu0_len,
          hq1_len, l0]; omega
      obtain ⟨c, hc_cyc, hc_len⟩ := cyc_from_path_to_entry hadj_entry hp_isPath (by omega)
      exact ⟨1, c, hc_cyc, by omega⟩
    · have h4n_le : 4 * n - 3 ≤ (n)! := by have := four_mul_add_three_le_fact hn; omega
      obtain ⟨c1, c2, cs, csA, csB, hc1_ne_c2, hA_nd, hB_nd, hAne, hBne,
          hlast_notin, h0_notin, hmemA, hmemB, hlenA, hlenB, hlast_eq⟩ :=
        exists_fin_erase_two_choices hn (Fin.last n) (0 : Fin (n + 1))
          (fin_zero_ne_last (by omega)).symm
      let l_end := min ((n)! - 1) (max ((n)! - 4) (L - n * (n)! - 1))
      let l0 := min ((n)! - 1) (L - (n - 1) * 4 - 2 - l_end)
      let Lmid := L - l0 - 2 - l_end
      have hmuln : (n + 1) * (n)! = n * (n)! + (n)! := by ring
      have hmul_sub : n * (n)! = (n)! + (n - 1) * (n)! := by
        have : 1 + (n - 1) = n := by omega
        calc n * (n)! = (1 + (n - 1)) * (n)! := by rw [this]
          _ = (n)! + (n - 1) * (n)! := by ring
      have hle_bounds : (n)! - 4 ≤ l_end ∧ l_end ≤ (n)! - 1 := by
        dsimp [l_end]; rw [hn1_fact, hmuln] at hL2; omega
      have hmn4 : (n - 1) * 4 = 4 * n - 4 := by omega
      have h_rem : (n - 1) * 4 ≤ (n - 1) * (n)! := Nat.mul_le_mul_left _ (by omega)
      have hl0_bounds : 3 ≤ l0 ∧ l0 ≤ (n)! - 1 := by
        refine ⟨le_min (by omega) ?_, min_le_left _ _⟩; rw [hn1_fact, hmuln] at hL2
        by_cases hbig : L - n * (n)! - 1 ≤ (n)! - 4
        · have := (min_le_right ((n)! - 1) (max ((n)! - 4) (L - n * (n)! - 1))).trans_eq
            (max_eq_left hbig); change l_end ≤ (n)! - 4 at this; omega
        · have := (min_le_right ((n)! - 1) (max ((n)! - 4) (L - n * (n)! - 1))).trans_eq
            (max_eq_right (by omega)); change l_end ≤ L - n * (n)! - 1 at this; omega
      have hLmid_bounds : (n - 1) * 4 ≤ Lmid ∧ Lmid ≤ (n - 1) * (n)! := by
        rw [hn1_fact, hmuln] at hL2
        have h1 : l_end ≤ (n)! - 1 := hle_bounds.2; have h2 : (n)! - 4 ≤ l_end := hle_bounds.1
        have h3 : l0 ≤ L - (n - 1) * 4 - 2 - l_end := min_le_right _ _
        have h4 : 3 ≤ l0 := hl0_bounds.1
        have h6 : L - l0 - 2 - l_end ≤ (n - 1) * (n)! := by
          by_cases hcase1 : (n)! - 1 ≤ L - (n - 1) * 4 - 2 - l_end
          · have hl0_eq : l0 = (n)! - 1 := min_eq_left hcase1
            by_cases hcase2 : L - n * (n)! - 1 ≤ (n)! - 4
            · have hle_eq : l_end = (n)! - 4 := by
                dsimp [l_end]; rw [max_eq_left hcase2, min_eq_right (by omega)]
              omega
            · by_cases hcm : (n)! - 1 ≤ L - n * (n)! - 1
              · have hle_eq : l_end = (n)! - 1 := by
                  dsimp [l_end]; rw [max_eq_right (by omega), min_eq_left hcm]
                omega
              · have hle_eq : l_end = L - n * (n)! - 1 := by
                  dsimp [l_end]; rw [max_eq_right (by omega), min_eq_right (by omega)]
                omega
          · have hl0_eq : l0 = L - (n - 1) * 4 - 2 - l_end := min_eq_right (by omega); omega
        exact ⟨by dsimp [Lmid]; omega, by dsimp [Lmid]; exact h6⟩
      obtain ⟨βA, qA, xA, hqA_path, hqA_len, hqA_dl, hβA_eq, hxA_last⟩ :=
        exists_copy_chain_from_one hn ih csA hA_nd hAne 0
          (fun h ↦ hlast_notin (hmemA _ h)) (fun h ↦ h0_notin (hmemA _ h))
          (fin_zero_ne_last (by omega)) l0 Lmid hl0_bounds
          ⟨by rw [hlenA]; exact hLmid_bounds.1, by rw [hlenA]; exact hLmid_bounds.2⟩
      obtain ⟨βB, qB, xB, hqB_path, hqB_len, hqB_dl, hβB_eq, hxB_last⟩ :=
        exists_copy_chain_from_one hn ih csB hB_nd hBne 0
          (fun h ↦ hlast_notin (hmemB _ h)) (fun h ↦ h0_notin (hmemB _ h))
          (fin_zero_ne_last (by omega)) l0 Lmid hl0_bounds
          ⟨by rw [hlenB]; exact hLmid_bounds.1, by rw [hlenB]; exact hLmid_bounds.2⟩
      have hβ_ne : βA ≠ βB := fun heq ↦ by
        have hx_eq : xA = xB := mul_right_cancel
          (hβA_eq.symm.trans ((congrArg (pancakeEmbed 0) heq).trans hβB_eq))
        have ⟨hlA, hlB⟩ := hlast_eq hAne hBne
        exact hc1_ne_c2 (hlA.symm.trans (hxA_last.symm.trans
          ((congrArg (fun f ↦ f (Fin.last n)) hx_eq).trans (hxB_last.trans hlB))))
      have hwrap : ∀ {Lcs : List (Fin (n + 1))} {β : Equiv.Perm (Fin n)}
          (q0 : (pancakeGraph (n + 1)).Walk 1 (pancakeEmbed 0 β)),
          q0.IsPath → q0.length = l0 + 1 + Lmid →
          (∀ z ∈ q0.support.dropLast, z (Fin.last n) = Fin.last n ∨ z (Fin.last n) ∈ Lcs) →
          (∀ z ∈ Lcs, z ∈ cs) → β ≠ α_entry →
          ∃ (v : Equiv.Perm (Fin (n + 1))) (c : (pancakeGraph (n + 1)).Walk v v),
            c.IsCycle ∧ c.length = L := by
        intro Lcs β q0 hq0_path hq0_len hq0_dl hLsub hβ_ne_entry
        obtain ⟨q_end, hqe_path, hqe_len, hqe_supp⟩ :=
          pancakeEmbed_hc4 ih 0 hβ_ne_entry hle_bounds.1 hle_bounds.2
        let p_path := q0.append q_end
        have hp_isPath : p_path.IsPath := by
          refine exists_walk_concat_disjoint q0 q_end hq0_path hqe_path fun z hz1 hz2 ↦ ?_
          rcases eq_or_ne z (pancakeEmbed 0 β) with rfl | hnez
          · rfl
          · have hzc := hqe_supp z hz2
            rcases hq0_dl z (mem_support_dropLast_of_ne_end hz1 hnez) with h1 | h2
            · exact absurd (hzc.symm.trans h1) (fin_zero_ne_last (by omega))
            · exact absurd (hzc ▸ hLsub (z (Fin.last n)) h2) h0_notin
        have hplen : p_path.length = L - 1 := by
          change (q0.append q_end).length = L - 1
          rw [Walk.length_append, hq0_len, hqe_len]
          dsimp [Lmid, l0, l_end]; rw [hn1_fact, hmuln] at hL2; omega
        obtain ⟨c, hc_cyc, hc_len⟩ := cyc_from_path_to_entry hadj_entry hp_isPath (by omega)
        exact ⟨1, c, hc_cyc, by omega⟩
      by_cases hhit : βA = α_entry
      · exact hwrap qB hqB_path hqB_len hqB_dl hmemB (fun h ↦ hβ_ne (hhit.trans h.symm))
      · exact hwrap qA hqA_path hqA_len hqA_dl hmemA hhit

private lemma pancyclicIH_succ {n : ℕ} (hn : 4 ≤ n) (ih : PancyclicIH n hn) :
    PancyclicIH (n + 1) (by omega) where
  hc4 w hw _ hl1 hl2 := hc4_succ hn ih w hw hl1 hl2
  s0 _ hl1 hl2 := s0_succ hn ih hl1 hl2
  sAll j hj _ hl1 hl2 := sAll_succ hn ih j hj hl1 hl2
  cyc _ hL1 hL2 := cyc_succ hn ih hL1 hL2

private lemma pancyclicIH_of_ge {n : ℕ} (hn : 4 ≤ n) : PancyclicIH n hn := by
  induction n, hn using Nat.le_induction with
  | base => exact pancyclicIH_four
  | succ k hk ih => exact pancyclicIH_succ hk ih

end InductiveStep

section PublicTheorems

/-- For `n ≥ 4`, every non-identity permutation `w ≠ 1` in `pancakeGraph n`, and every length `l`
with `n! - 4 ≤ l ≤ n! - 1`, there is a simple path in `pancakeGraph n` from `1` to `w` of length
`l`. -/
theorem exists_isPath_pancakeGraph_of_ne {n : ℕ} (hn : 4 ≤ n) {w : Equiv.Perm (Fin n)}
    (hw : w ≠ 1) {l : ℕ} (hl1 : (n)! - 4 ≤ l) (hl2 : l ≤ (n)! - 1) :
    ∃ p : (pancakeGraph n).Walk 1 w, p.IsPath ∧ p.length = l :=
  (pancyclicIH_of_ge hn).hc4 w hw l hl1 hl2

/-- For `n ≥ 4` and every `3 ≤ l ≤ n! - 1`, there is a simple path in `pancakeGraph n` of length
`l` from `1` to some permutation `w ≠ 1` fixing `0`. -/
theorem exists_isPath_pancakeGraph_apply_zero {n : ℕ} (hn : 4 ≤ n) {l : ℕ} (hl1 : 3 ≤ l)
    (hl2 : l ≤ (n)! - 1) :
    ∃ (w : Equiv.Perm (Fin n)) (p : (pancakeGraph n).Walk 1 w),
      w ≠ 1 ∧ w ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ p.IsPath ∧ p.length = l :=
  (pancyclicIH_of_ge hn).s0 l hl1 hl2

/-- For `n ≥ 4`, any nonzero `j : Fin n`, and every `1 ≤ l ≤ n! - 1`, there is a simple path in
`pancakeGraph n` of length `l` from `1` to some permutation `w` with `w 0 = j`. -/
theorem exists_isPath_pancakeGraph_apply_ne_zero {n : ℕ} (hn : 4 ≤ n) {j : Fin n}
    (hj : j ≠ ⟨0, by omega⟩) {l : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ (n)! - 1) :
    ∃ (w : Equiv.Perm (Fin n)) (p : (pancakeGraph n).Walk 1 w),
      w ⟨0, by omega⟩ = j ∧ p.IsPath ∧ p.length = l :=
  (pancyclicIH_of_ge hn).sAll j hj l hl1 hl2

/-- Pancyclicity of `pancakeGraph n`: for `n ≥ 3` and every cycle length `6 ≤ L ≤ n!`, there
exists a simple cycle of length `L` in `pancakeGraph n`. -/
theorem exists_isCycle_pancakeGraph_length {n : ℕ} (hn : 3 ≤ n) {L : ℕ} (hL1 : 6 ≤ L)
    (hL2 : L ≤ (n)!) :
    ∃ (v : Equiv.Perm (Fin n)) (c : (pancakeGraph n).Walk v v), c.IsCycle ∧ c.length = L := by
  by_cases hn3 : n = 3
  · subst hn3; have h6 : (3 : ℕ)! = 6 := by decide
    have hL6 : L = 6 := by omega
    subst hL6; obtain ⟨e⟩ := pancakeGraph_three_iso_cycleGraph_six
    exact ⟨e.symm 0, (cycleGraph.cycle 3).map e.symm.toHom,
      cycleGraph.isCycle_cycle.map e.symm.injective, by simp⟩
  · exact (pancyclicIH_of_ge (by omega)).cyc L hL1 hL2

/-- Vertex-based pancyclicity of `pancakeGraph n`: for `n ≥ 3`, every vertex `v`, and every
`6 ≤ L ≤ n!`, there exists a simple cycle based at `v` of length `L`. -/
theorem exists_isCycle_pancakeGraph_at {n : ℕ} (hn : 3 ≤ n) (v : Equiv.Perm (Fin n)) {L : ℕ}
    (hL1 : 6 ≤ L) (hL2 : L ≤ (n)!) :
    ∃ c : (pancakeGraph n).Walk v v, c.IsCycle ∧ c.length = L := by
  obtain ⟨u, c, hc_cyc, hc_len⟩ := exists_isCycle_pancakeGraph_length hn hL1 hL2
  obtain ⟨φ, hφ⟩ := pancakeGraph_vertexTransitive n u v
  refine ⟨(c.map φ.toHom).copy hφ hφ, ?_, by rw [Walk.length_copy, Walk.length_map]; exact hc_len⟩
  rw [Walk.isCycle_copy]; exact hc_cyc.map φ.injective

/-- For `n ≥ 3`, `pancakeGraph n` is Hamiltonian. -/
theorem isHamiltonian_pancakeGraph {n : ℕ} (hn : 3 ≤ n) :
    (pancakeGraph n).IsHamiltonian := by
  have hfact : 6 ≤ (n)! := by
    have h3 : (3 : ℕ)! = 6 := by decide
    rw [← h3]; exact Nat.factorial_le hn
  obtain ⟨v, c, hc_cyc, hc_len⟩ := exists_isCycle_pancakeGraph_length hn hfact le_rfl
  have hc_ham : c.IsHamiltonianCycle := by
    rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
    exact ⟨hc_cyc, by rw [hc_len, Fintype.card_perm, Fintype.card_fin]⟩
  exact hc_ham.isHamiltonian

/-- For `n ≥ 4`, `pancakeGraph n` is Hamiltonian-connected: every pair of distinct vertices `u ≠ v`
is joined by a Hamiltonian walk (simple path visiting every vertex). -/
theorem exists_isHamiltonian_walk_pancakeGraph {n : ℕ} (hn : 4 ≤ n) {u v : Equiv.Perm (Fin n)}
    (huv : u ≠ v) :
    ∃ p : (pancakeGraph n).Walk u v, p.IsHamiltonian := by
  have hw : u⁻¹ * v ≠ 1 := fun h ↦ huv (by calc u = u * 1 := (mul_one u).symm
    _ = u * (u⁻¹ * v) := by rw [h]
    _ = v := mul_inv_cancel_left u v)
  have hfact := four_le_fact hn
  obtain ⟨q, hq_path, hq_len⟩ :=
    exists_isPath_pancakeGraph_of_ne hn hw (l := (n)! - 1) (by omega) le_rfl
  let φ := pancakeGraphMulLeftIso n u
  let p : (pancakeGraph n).Walk u v := (q.map φ.toHom).copy (by simp [φ]) (by simp [φ])
  refine ⟨p, ?_⟩
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  exact ⟨by rw [Walk.isPath_copy]; exact hq_path.map φ.injective,
    by simp [p, hq_len, Fintype.card_perm, Fintype.card_fin]⟩

end PublicTheorems

section Sharpness

/-- `pancakeGraph 2` (which is isomorphic to `K_2`) is not Hamiltonian. -/
theorem not_isHamiltonian_pancakeGraph_two : ¬ (pancakeGraph 2).IsHamiltonian :=
  not_isHamiltonian_of_card_eq_two (by decide)

/-- `pancakeGraph 3` (which is isomorphic to `C_6`) is not Hamiltonian-connected: there exist
distinct vertices in `pancakeGraph 3` joined by no Hamiltonian walk. -/
theorem not_exists_isHamiltonian_walk_pancakeGraph_three :
    ∃ u v : Equiv.Perm (Fin 3), u ≠ v ∧
      ∀ p : (pancakeGraph 3).Walk u v, ¬ p.IsHamiltonian := by
  obtain ⟨e⟩ := pancakeGraph_three_iso_cycleGraph_six
  let u := e.symm (0 : Fin 6); let v := e.symm (2 : Fin 6)
  refine ⟨u, v, fun h ↦ absurd (e.symm.injective h) (by decide), fun p hp ↦ ?_⟩
  have hcard : p.length = 5 := by
    have := hp.length_eq; rw [Fintype.card_perm, Fintype.card_fin] at this; exact this
  let q : (cycleGraph 6).Walk (0 : Fin 6) 2 := (p.map e.toHom).copy (by simp [u]) (by simp [v])
  have hq_len : q.length = 5 := by simpa [q] using hcard
  have hpar : ∀ {a b : Fin 6} (w : (cycleGraph 6).Walk a b),
      (a.val + b.val + w.length) % 2 = 0 := by
    intro a b w; induction w with
    | nil => simp; omega
    | @cons a x b hadj w ih =>
      rw [cycleGraph_adj] at hadj
      have hstep : (a.val + x.val) % 2 = 1 := by
        rcases hadj with h | h <;> fin_cases a <;> fin_cases x <;> revert h <;> decide
      simp only [Walk.length_cons] at ih ⊢; omega
  have hp02 := hpar q; simp [hq_len] at hp02
end Sharpness

end SimpleGraph
