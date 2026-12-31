/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.IndexedSets
import Mathlib.Tactic.TypeStar

/-!
# Changing the terms of a wheel system

A wheel system `x₀, …, x_t` can be turned into another one by cutting the sequence, appending a
term, exchanging two terms, or leaving a term out. This file shows which conditions have to be
checked in each case. A wheel system can be cut anywhere, and it can be extended by any
neighbour of `z` that has a neighbour in the last `Aᵢ` and is not complete to the last `Xᵢ`. If a
term is left out, then only the terms after it have to be checked again. If two consecutive terms
are exchanged, then only the later of the two has to be checked.

## Main definitions

* `truncateWithLast`: the sequence `x₀, …, x_r, x_{t+1}`
* `skipTerm`: the sequence without one of its terms

## Main results

* `IsWheelSystem.truncate`: a wheel system can be cut
* `IsWheelSystem.extend`: a wheel system can be extended by one term
* `IsWheelSystem.comp`: a wheel system whose terms are moved
* `IsWheelSystem.truncateWithLast`: when `x₀, …, x_r, x_{t+1}` is a wheel system
* `IsYWheelSystem.skip`: leaving out one term
* `IsYWheelSystem.swap`: exchanging two consecutive terms

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {z : V} {A₀ : Set V} {x x' : ℕ → V}

/-! ## Cutting and extending -/

/-- If `x₀, …, x_t` is a wheel system and `1 ≤ s ≤ t`, then `x₀, …, x_s` is a wheel system. -/
theorem IsWheelSystem.truncate {s t : ℕ} (hws : IsWheelSystem G z A₀ x t) (hs : 1 ≤ s)
    (hst : s ≤ t) : IsWheelSystem G z A₀ x s where
  one_le := hs
  inj j hj k hk := hws.inj j (hj.trans hst) k (hk.trans hst)
  notMem_and_ne j hj := hws.notMem_and_ne j (hj.trans hst)
  start := hws.start
  exists_connectedSet i h2 hi := hws.exists_connectedSet i h2 (hi.trans hst)
  not_vertexComplete i h1 hi := hws.not_vertexComplete i h1 (hi.trans hst)
  adj j hj := hws.adj j (hj.trans hst)

/-- If `x₀, …, x_t` is a wheel system and `x'` agrees with `x` up to `t`, then `x'₀, …, x'_t` is a
wheel system. -/
theorem IsWheelSystem.congr {t : ℕ} (hws : IsWheelSystem G z A₀ x t)
    (h : ∀ i ≤ t, x' i = x i) : IsWheelSystem G z A₀ x' t where
  one_le := hws.one_le
  inj j hj k hk hjk := hws.inj j hj k hk (by rwa [h j hj, h k hk] at hjk)
  notMem_and_ne j hj := by rw [h j hj]; exact hws.notMem_and_ne j hj
  start := by rw [h 0 (Nat.zero_le t), h 1 hws.one_le]; exact hws.start
  exists_connectedSet i h2 hi := by
    rw [h i hi, wheelSystemX_congr h ((Nat.sub_le i 1).trans hi)]
    exact hws.exists_connectedSet i h2 hi
  not_vertexComplete i h1 hi := by
    rw [h i hi, wheelSystemX_congr h ((Nat.sub_le i 1).trans hi)]
    exact hws.not_vertexComplete i h1 hi
  adj j hj := by rw [h j hj]; exact hws.adj j hj

/-- Let `x₀, …, x_r` be a wheel system and let `s = r + 1`. If `x_s` is adjacent to `z`, is
different from `x₀, …, x_r`, has a neighbour in `A_r`, and is not `X_r`-complete, then `x₀, …, x_s`
is a wheel system. -/
theorem IsWheelSystem.extend {r s : ℕ} (hws : IsWheelSystem G z A₀ x r) (hs : s = r + 1)
    (hadj : G.Adj z (x s)) (hnot : x s ∉ wheelSystemX x r)
    (hnb : ∃ a ∈ wheelSystemA G z A₀ x r, G.Adj (x s) a)
    (hnc : ¬ VertexComplete G (x s) (wheelSystemX x r)) : IsWheelSystem G z A₀ x s := by
  subst hs
  obtain ⟨B, hB0, hB⟩ := exists_nbr_wheelSystemA_iff.mp hnb
  obtain ⟨-, -, hBz, -⟩ := id hB
  have hcases {i : ℕ} (hi : i ≤ r + 1) : i ≤ r ∨ i = r + 1 := by omega
  refine ⟨by omega, fun j hj k hk hjk => ?_, fun j hj => ?_, hws.start, fun i h2 hi => ?_,
    fun i h1 hi => ?_, fun j hj => ?_⟩
  · rcases hcases hj with hj | rfl <;> rcases hcases hk with hk | rfl
    · exact hws.inj j hj k hk hjk
    · exact (hnot ⟨j, hj, hjk.symm⟩).elim
    · exact (hnot ⟨k, hk, hjk⟩).elim
    · rfl
  · rcases hcases hj with hj | rfl
    · exact hws.notMem_and_ne j hj
    · exact ⟨fun h => hBz _ (hB0 h) hadj, hadj.ne'⟩
  · rcases hcases hi with hi | rfl
    · exact hws.exists_connectedSet i h2 hi
    · exact ⟨B, hB0, hB⟩
  · rcases hcases hi with hi | rfl
    · exact hws.not_vertexComplete i h1 hi
    · exact hnc
  · rcases hcases hj with hj | rfl
    · exact hws.adj j hj
    · exact hadj

/-! ## Moving terms -/

/-- Let `x₀, …, x_t` be a wheel system, and let `x'` be the sequence with `x'ᵢ = x_{f(i)}`, where
`f` is injective on the numbers up to `s`, maps them to numbers up to `t`, and keeps the numbers up
to `r ≥ 1`. If for `r ≤ i < s` the term `x'ᵢ₊₁` has a neighbour in `A'ᵢ` and is not `X'ᵢ`-complete,
then `x'₀, …, x'_s` is a wheel system. -/
theorem IsWheelSystem.comp {f : ℕ → ℕ} {r s t : ℕ} (hws : IsWheelSystem G z A₀ x t) (hr : 1 ≤ r)
    (hrs : r ≤ s) (hfr : ∀ i ≤ r, f i = i) (hinj : ∀ i ≤ s, ∀ j ≤ s, f i = f j → i = j)
    (hf : ∀ i ≤ s, f i ≤ t)
    (hnb : ∀ i, r ≤ i → i < s → ∃ a ∈ wheelSystemA G z A₀ (x ∘ f) i, G.Adj (x (f (i + 1))) a)
    (hnc : ∀ i, r ≤ i → i < s → ¬ VertexComplete G (x (f (i + 1))) (wheelSystemX (x ∘ f) i)) :
    IsWheelSystem G z A₀ (x ∘ f) s := by
  have hrt : r ≤ t := hfr r le_rfl ▸ hf r hrs
  have h : IsWheelSystem G z A₀ (x ∘ f) r :=
    (hws.truncate hr hrt).congr fun i hi => congrArg x (hfr i hi)
  refine ⟨hr.trans hrs, fun i hi j hj hij => hinj i hi j hj (hws.inj _ (hf i hi) _ (hf j hj) hij),
    fun i hi => hws.notMem_and_ne _ (hf i hi), h.start, fun i h2 hi => ?_, fun i h1 hi => ?_,
    fun i hi => hws.adj _ (hf i hi)⟩
  · obtain hir | hri := Nat.lt_or_ge r i
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (hr.trans hir.le)
      exact exists_nbr_wheelSystemA_iff.mp (hnb j (Nat.le_of_lt_succ hir) hi)
    · exact h.exists_connectedSet i h2 hri
  · obtain hir | hri := Nat.lt_or_ge r i
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
      exact hnc j (Nat.le_of_lt_succ hir) hi
    · exact h.not_vertexComplete i h1 hri

/-- Suppose `Y` satisfies the conditions of `IsPartialHub` for `x₀, …, x_t`, and `x'₀, …, x'_s` with
`x'ᵢ = x_{f(i)}` is a wheel system. If `f(s) = t` and `f(i) < t` for all `i < s`, then `Y` satisfies
the conditions for `x'₀, …, x'_s`. -/
theorem IsPartialHub.comp {Y : Set V} {f : ℕ → ℕ} {s t : ℕ} (h : IsPartialHub G z A₀ x t Y)
    (hs : f s = t) (hf : ∀ i < s, f i < t) (hws : IsWheelSystem G z A₀ (x ∘ f) s) :
    IsPartialHub G z A₀ (x ∘ f) s Y where
  isWheelSystem := hws
  nonempty := h.nonempty
  anticonnected := h.anticonnected
  vertexComplete_lt i hi := h.vertexComplete_lt _ (hf i hi)
  not_vertexComplete_last := by
    subst hs
    exact h.not_vertexComplete_last

/-! ## Cutting before the last term -/

/-- The sequence `x₀, …, x_r, x_{t+1}, x_{t+1}, …`. Its first `r + 2` terms arise from
`x₀, …, x_{t+1}` when `x_{r+1}, …, x_t` are left out. -/
@[expose] def truncateWithLast (x : ℕ → V) (r t i : ℕ) : V := x (if i ≤ r then i else t + 1)

/-- The terms up to `x_r` stay where they are. -/
theorem truncateWithLast_of_le (x : ℕ → V) {r i : ℕ} (t : ℕ) (h : i ≤ r) :
    truncateWithLast x r t i = x i := congrArg x (ite_eq_left h)

/-- The term after `x_r` is `x_{t+1}`. -/
theorem truncateWithLast_succ (x : ℕ → V) (r t : ℕ) :
    truncateWithLast x r t (r + 1) = x (t + 1) :=
  congrArg x (ite_eq_right (Nat.not_succ_le_self r))

/-- The set `Xᵢ` does not change for `i ≤ r`. -/
theorem wheelSystemX_truncateWithLast (x : ℕ → V) {r i : ℕ} (t : ℕ) (h : i ≤ r) :
    wheelSystemX (truncateWithLast x r t) i = wheelSystemX x i :=
  wheelSystemX_congr (fun _ hj => truncateWithLast_of_le x t hj) h

/-- The set `Aᵢ` does not change for `i ≤ r`. -/
theorem wheelSystemA_truncateWithLast (G : SimpleGraph V) (z : V) (A₀ : Set V) (x : ℕ → V)
    {r i : ℕ} (t : ℕ) (h : i ≤ r) :
    wheelSystemA G z A₀ (truncateWithLast x r t) i = wheelSystemA G z A₀ x i :=
  wheelSystemA_congr (fun _ hj => truncateWithLast_of_le x t hj) h

/-- Let `x₀, …, x_{t+1}` be a wheel system and `1 ≤ r ≤ t`. If `x_{t+1}` has a neighbour in `A_r`
and is not `X_r`-complete, then `x₀, …, x_r, x_{t+1}` is a wheel system. -/
theorem IsWheelSystem.truncateWithLast {r t : ℕ} (hws : IsWheelSystem G z A₀ x (t + 1))
    (hr : 1 ≤ r) (hrt : r ≤ t) (hnb : ∃ a ∈ wheelSystemA G z A₀ x r, G.Adj (x (t + 1)) a)
    (hnc : ¬ VertexComplete G (x (t + 1)) (wheelSystemX x r)) :
    IsWheelSystem G z A₀ (truncateWithLast x r t) (r + 1) := by
  refine hws.comp (f := fun i => if i ≤ r then i else t + 1) hr (Nat.le_succ r)
    (fun i hi => ite_eq_left hi) (fun i hi j hj h => ?_) (fun i hi => ?_) (fun i hri hi => ?_)
    fun i hri hi => ?_
  · split_ifs at h <;> omega
  · split_ifs <;> omega
  all_goals
    obtain rfl := le_antisymm (Nat.le_of_lt_succ hi) hri
    rw [ite_eq_right (Nat.not_succ_le_self i)]
  · exact (wheelSystemA_truncateWithLast G z A₀ x t le_rfl).symm ▸ hnb
  · exact (wheelSystemX_truncateWithLast x t le_rfl).symm ▸ hnc

/-- If `Y` is a hub for `x₀, …, x_{t+1}`, and `x₀, …, x_r, x_{t+1}` is a wheel system for some
`r ≤ t`, then `Y` is a hub for it. -/
theorem IsHubForWheelSystem.truncateWithLast {r t : ℕ} {Y : Set V}
    (hhub : IsHubForWheelSystem G z A₀ x (t + 1) Y) (hrt : r ≤ t)
    (hws : IsWheelSystem G z A₀ (truncateWithLast x r t) (r + 1)) :
    IsHubForWheelSystem G z A₀ (truncateWithLast x r t) (r + 1) Y where
  __ := hhub
  toIsPartialHub := hhub.toIsPartialHub.comp (ite_eq_right (Nat.not_succ_le_self r))
    (fun i hi => (ite_eq_left (Nat.le_of_lt_succ hi)).trans_lt (by omega)) hws

/-! ## Leaving out one term -/

/-- The sequence `x₀, …, x_{r-1}, x_{r+1}, …` that leaves out the term `x_r`. -/
def skipTerm (x : ℕ → V) (r i : ℕ) : V := x (if i < r then i else i + 1)

/-- The terms before the one left out stay where they are. -/
theorem skipTerm_of_lt (x : ℕ → V) {r i : ℕ} (h : i < r) : skipTerm x r i = x i :=
  congrArg x (ite_eq_left h)

/-- The terms after the one left out move down by one. -/
theorem skipTerm_of_le (x : ℕ → V) {r i : ℕ} (h : r ≤ i) : skipTerm x r i = x (i + 1) :=
  congrArg x (ite_eq_right (Nat.not_lt.mpr h))

/-- Leaving out `x_r` does not change `Xᵢ` for `i < r`. -/
theorem wheelSystemX_skipTerm (x : ℕ → V) {r i : ℕ} (h : i < r) :
    wheelSystemX (skipTerm x r) i = wheelSystemX x i :=
  wheelSystemX_congr (fun _ hj => skipTerm_of_lt x (hj.trans_lt h)) le_rfl

/-- Leaving out `x_r` does not change `Aᵢ` for `i < r`. -/
theorem wheelSystemA_skipTerm (G : SimpleGraph V) (z : V) (A₀ : Set V) (x : ℕ → V) {r i : ℕ}
    (h : i < r) : wheelSystemA G z A₀ (skipTerm x r) i = wheelSystemA G z A₀ x i :=
  wheelSystemA_congr (fun _ hj => skipTerm_of_lt x (hj.trans_lt h)) le_rfl

/-- Let `x'` be the sequence that leaves out `x_r`. For `j < r` and `j ≤ i`, a vertex with a
neighbour in `Aⱼ` has a neighbour in `A'ᵢ`. -/
theorem exists_adj_wheelSystemA_skipTerm {r i j : ℕ} (hjr : j < r) (hji : j ≤ i) {v : V}
    (hv : ∃ a ∈ wheelSystemA G z A₀ x j, G.Adj v a) :
    ∃ a ∈ wheelSystemA G z A₀ (skipTerm x r) i, G.Adj v a := by
  obtain ⟨a, ha, hva⟩ := hv
  exact ⟨a, wheelSystemA_mono hji ((wheelSystemA_skipTerm G z A₀ x hjr).symm.subset ha), hva⟩

/-- Let `x₀, …, x_{t+1}` and `Y` satisfy the conditions of `IsYWheelSystem` with `t ≥ 3`, let
`2 ≤ r ≤ t`, and let `x'` be the sequence that leaves out `x_r`. Suppose that for all `i` with
`r ≤ i + 1` and `i < t` the term `x_{i+2}` has a neighbour in `A'ᵢ` and is not `X'ᵢ`-complete. Then
`x'₀, …, x'_t` and `Y` satisfy the conditions of `IsYWheelSystem`. -/
theorem IsYWheelSystem.skip {Y : Set V} {r t : ℕ} (hY : IsYWheelSystem G z A₀ x (t + 1) Y)
    (hr : 2 ≤ r) (hrt : r ≤ t) (ht : 3 ≤ t)
    (hnb : ∀ i, r ≤ i + 1 → i < t →
      ∃ a ∈ wheelSystemA G z A₀ (skipTerm x r) i, G.Adj (x (i + 2)) a)
    (hnc : ∀ i, r ≤ i + 1 → i < t →
      ¬ VertexComplete G (x (i + 2)) (wheelSystemX (skipTerm x r) i)) :
    IsYWheelSystem G z A₀ (skipTerm x r) t Y := by
  refine (hY.toIsPartialHub.comp (f := fun i => if i < r then i else i + 1)
    (ite_eq_right (Nat.not_lt.mpr hrt)) (fun i hi => ?_) ?_).isYWheelSystem hY.notMem.1 ht
  · split_ifs <;> omega
  refine hY.isWheelSystem.comp (r := r - 1) (by omega) (by omega)
    (fun i hi => ite_eq_left (by omega)) (fun i hi j hj h => ?_) (fun i hi => ?_)
    (fun i hri hi => ?_) fun i hri hi => ?_
  · split_ifs at h <;> omega
  · split_ifs <;> omega
  · rw [ite_eq_right (by omega)]
    exact hnb i (by omega) hi
  · rw [ite_eq_right (by omega)]
    exact hnc i (by omega) hi

/-! ## Exchanging two consecutive terms -/

/-- For `i ≤ r`, exchanging `x_{r+1}` and `x_{r+2}` does not change `xᵢ`. -/
theorem comp_swap_of_le (x : ℕ → V) {r i : ℕ} (h : i ≤ r) :
    (x ∘ Equiv.swap (r + 1) (r + 2)) i = x i :=
  congrArg x (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))

/-- For `i > r + 2`, exchanging `x_{r+1}` and `x_{r+2}` does not change `xᵢ`. -/
theorem comp_swap_of_lt (x : ℕ → V) {r i : ℕ} (h : r + 2 < i) :
    (x ∘ Equiv.swap (r + 1) (r + 2)) i = x i :=
  congrArg x (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))

/-- For `i ≥ r + 2`, the exchange of `r + 1` and `r + 2` maps the numbers up to `i` to numbers up to
`i`. -/
private theorem swap_le {r i j : ℕ} (hi : r + 2 ≤ i) (hj : j ≤ i) :
    Equiv.swap (r + 1) (r + 2) j ≤ i := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> omega

/-- For `i ≥ r + 2`, exchanging `x_{r+1}` and `x_{r+2}` does not change `Xᵢ`. -/
private theorem wheelSystemX_comp_swap (x : ℕ → V) {r i : ℕ} (hi : r + 2 ≤ i) :
    wheelSystemX (x ∘ Equiv.swap (r + 1) (r + 2)) i = wheelSystemX x i := by
  ext v
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨_, swap_le hi hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨_, swap_le hi hj, congrArg x (Equiv.swap_apply_self _ _ j).symm⟩

/-- Let `x₀, …, x_t` and `Y` satisfy the conditions of `IsYWheelSystem`, and let `r ≥ 1` with
`r + 2 < t`. If `x_{r+2}` has a neighbour in `A_r` and is not `X_r`-complete, then the sequence that
exchanges `x_{r+1}` and `x_{r+2}` and the set `Y` satisfy the conditions of `IsYWheelSystem`. -/
theorem IsYWheelSystem.swap {Y : Set V} {r t : ℕ} (hY : IsYWheelSystem G z A₀ x t Y) (hr : 1 ≤ r)
    (hrt : r + 2 < t) (hnb : ∃ a ∈ wheelSystemA G z A₀ x r, G.Adj (x (r + 2)) a)
    (hnc : ¬ VertexComplete G (x (r + 2)) (wheelSystemX x r)) :
    IsYWheelSystem G z A₀ (x ∘ Equiv.swap (r + 1) (r + 2)) t Y := by
  have hws := hY.isWheelSystem
  have hX := wheelSystemX_congr (fun _ => comp_swap_of_le x) (le_refl r)
  have hA := wheelSystemA_congr (G := G) (z := z) (A₀ := A₀) (fun _ => comp_swap_of_le x)
    (le_refl r)
  have hXr := wheelSystemX_mono (x ∘ Equiv.swap (r + 1) (r + 2)) (Nat.le_succ r)
  have hAr := wheelSystemA_mono (G := G) (z := z) (A₀ := A₀)
    (x := x ∘ Equiv.swap (r + 1) (r + 2)) (Nat.le_succ r)
  -- The terms `x_{r+2}` and `x_{r+1}` satisfy the conditions at their new places. The later terms
  -- satisfy them because the sets `Xᵢ` with `i ≥ r + 2` do not change.
  have key (i : ℕ) (hri : r ≤ i) (hi : i < t) :
      (∃ a ∈ wheelSystemA G z A₀ (x ∘ Equiv.swap (r + 1) (r + 2)) i,
        G.Adj (x (Equiv.swap (r + 1) (r + 2) (i + 1))) a) ∧
      ¬ VertexComplete G (x (Equiv.swap (r + 1) (r + 2) (i + 1)))
        (wheelSystemX (x ∘ Equiv.swap (r + 1) (r + 2)) i) := by
    obtain rfl | rfl | h : i = r ∨ i = r + 1 ∨ r + 2 ≤ i := by omega
    · rw [Equiv.swap_apply_left, hA, hX]
      exact ⟨hnb, hnc⟩
    · rw [Equiv.swap_apply_right]
      obtain ⟨a, ha, h⟩ := hws.exists_nbr_succ hr (by omega)
      exact ⟨⟨a, hAr (hA.symm.subset ha), h⟩, fun h =>
        hws.not_vertexComplete (r + 1) (by omega) (by omega) (hX ▸ h.mono hXr)⟩
    · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), wheelSystemA,
        wheelSystemX_comp_swap x h]
      exact ⟨hws.exists_nbr_succ (by omega) hi, hws.not_vertexComplete (i + 1) (by omega) hi⟩
  exact (hY.toIsPartialHub.comp (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))
    (fun i hi => (swap_le (Nat.le_sub_one_of_lt hrt) (Nat.le_sub_one_of_lt hi)).trans_lt (by omega))
    (hws.comp hr (by omega) (fun i hi => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))
      (fun i _ j _ h => Equiv.injective _ h) (fun i hi => swap_le hrt.le hi) (fun i hri hi =>
        (key i hri hi).1) fun i hri hi => (key i hri hi).2)).isYWheelSystem hY.notMem.1 hY.three_le

end PaperLib.PerfectGraph
