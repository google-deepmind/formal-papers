/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedMatching.ReflectiveSymmetry
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.PlanarMatching.Glue

/-!
# Ciucu's Reflective Symmetry Factorization Lemma

This module proves Mihai Ciucu's Reflective Symmetry Factorization Lemma for weighted perfect
matchings on planar graphs symmetric across a line containing `2 * w` vertices:

1. **Alternating Blue-Red Walk & Non-Crossing Axis Matching**:
   * For any valid perfect matching `μ`, alternating blue/red steps starting from each symmetry-axis
     vertex `k : Fin (2 * w)` trace vertex-disjoint simple paths in `upperSupportGraph weight`
     whose axis endpoints form a non-crossing matching on `Fin (2 * w)` connecting even and odd
     axis positions.

2. **Path-Flipping Involution & Ciucu's Reduced Subgraph Theorems**:
   * Flipping the sign `ε k₀` at `k₀ : Fin w` reflects vertices along the alternating path starting
     at `a_{k₀}`, giving a weight-preserving involution on valid matchings:
     `WeightedGraph.EdgeWeight.matchingGenFun_reducedSubgraph_eq`.
   * Summing over all `2 ^ w` sign assignments yields
     `WeightedGraph.EdgeWeight.matchingGenFun_eq_two_pow_mul_reducedSubgraph`:
     `weight.matchingGenFun = 2 ^ w * (reducedEdgeWeight weight ε).matchingGenFun`.
   * Non-vacuity benchmark `WeightedGraph.reflectiveSymm_cycle4_witness` on `C₄`.

## References

* M. Ciucu, *Enumeration of perfect matchings in graphs with reflective symmetry*,
  J. Combin. Theory Ser. A 77 (1997), 67–97.
* Aidan Dunkelberg, *One and Seven-Eighths Divisibility Problems of Propp*, arXiv:2609.38493
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace WeightedGraph

section GeneralTheory

variable {V_pos : Type*} {w : ℕ} {R : Type*}

/-! ### 1. Alternating Blue-Red Walk and Non-Crossing Axis Matching -/

section AlternatingWalk

variable [CommRing R] {weight : EdgeWeight (V_pos ⊕ Fin (2 * w) ⊕ V_pos) R}

private def IsValidMatching (weight : EdgeWeight (V_pos ⊕ Fin (2 * w) ⊕ V_pos) R)
    (μ : TauCeti.PerfectMatching (V_pos ⊕ Fin (2 * w) ⊕ V_pos)) : Prop :=
  ∀ u, weight.weight u (μ.val u) ≠ 0

private def projUpper : (V_pos ⊕ Fin (2 * w) ⊕ V_pos) → (V_pos ⊕ Fin (2 * w))
  | .inl v => .inl v | .inr (.inl k) => .inr k | .inr (.inr v) => .inl v

@[simp] private lemma projUpper_inl (v : V_pos) :
    (projUpper (.inl v) : V_pos ⊕ Fin (2 * w)) = .inl v := rfl

@[simp] private lemma projUpper_axis (k : Fin (2 * w)) :
    (projUpper (.inr (.inl k)) : V_pos ⊕ Fin (2 * w)) = .inr k := rfl

@[simp] private lemma projUpper_inr (v : V_pos) :
    (projUpper (.inr (.inr v)) : V_pos ⊕ Fin (2 * w)) = .inl v := rfl

@[simp] private lemma projUpper_reflectSymm (x : V_pos ⊕ Fin (2 * w) ⊕ V_pos) :
    projUpper (reflectSymm x) = projUpper x := by rcases x with v | (k | v) <;> rfl

private lemma valid_inl_ne_inr (hsymm : IsReflectiveSymmetric weight)
    {μ} (hμ : IsValidMatching weight μ) {u v : V_pos} (h : μ.val (.inl u) = .inr (.inr v)) :
    u = v := by
  by_contra huv; exact hμ (.inl u) (by rw [h, hsymm.cross_zero u v huv])

private lemma valid_inr_ne_inl (hsymm : IsReflectiveSymmetric weight)
    {μ} (hμ : IsValidMatching weight μ) {u v : V_pos} (h : μ.val (.inr (.inr u)) = .inl v) :
    u = v := by
  by_contra huv; exact hμ (.inr (.inr u)) (by rw [h, hsymm.cross_zero' u v huv])

private lemma valid_axis_ne_axis (hsymm : IsReflectiveSymmetric weight)
    {μ} (hμ : IsValidMatching weight μ) (k₁ k₂ : Fin (2 * w)) :
    μ.val (.inr (.inl k₁)) ≠ .inr (.inl k₂) :=
  fun h ↦ hμ (.inr (.inl k₁)) (by rw [h, hsymm.axis_zero k₁ k₂])

private def blueFun (μ : TauCeti.PerfectMatching (V_pos ⊕ Fin (2 * w) ⊕ V_pos)) :
    (V_pos ⊕ Fin (2 * w)) → (V_pos ⊕ Fin (2 * w))
  | .inl v => projUpper (μ.val (.inl v))
  | .inr k => match μ.val (.inr (.inl k)) with | .inl v => .inl v | .inr _ => .inr k

private def redFun (μ : TauCeti.PerfectMatching (V_pos ⊕ Fin (2 * w) ⊕ V_pos)) :
    (V_pos ⊕ Fin (2 * w)) → (V_pos ⊕ Fin (2 * w))
  | .inl v => projUpper (μ.val (.inr (.inr v)))
  | .inr k => match μ.val (.inr (.inl k)) with | .inr (.inr v) => .inl v | _ => .inr k

private lemma blueFun_involutive (hsymm : IsReflectiveSymmetric weight)
    {μ} (hμ : IsValidMatching weight μ) : Function.Involutive (blueFun μ) := fun x ↦ by
  rcases x with v | k
  · rcases h : μ.val (.inl v) with v' | (k' | v')
    · simp [blueFun, h, μ.apply_eq_of_apply_eq h]
    · simp [blueFun, h, μ.apply_eq_of_apply_eq h]
    · obtain rfl := valid_inl_ne_inr hsymm hμ h; simp [blueFun, h]
  · rcases h : μ.val (.inr (.inl k)) with v | (k' | v) <;>
      [simp [blueFun, h, μ.apply_eq_of_apply_eq h];
       exact absurd h (valid_axis_ne_axis hsymm hμ k k'); simp [blueFun, h]]

private lemma redFun_involutive (hsymm : IsReflectiveSymmetric weight)
    {μ} (hμ : IsValidMatching weight μ) : Function.Involutive (redFun μ) := fun x ↦ by
  rcases x with v | k
  · rcases h : μ.val (.inr (.inr v)) with v' | (k' | v')
    · obtain rfl := valid_inr_ne_inl hsymm hμ h; simp [redFun, h]
    · simp [redFun, h, μ.apply_eq_of_apply_eq h]
    · simp [redFun, h, μ.apply_eq_of_apply_eq h]
  · rcases h : μ.val (.inr (.inl k)) with v | (k' | v) <;>
      [simp [redFun, h]; exact absurd h (valid_axis_ne_axis hsymm hμ k k');
       simp [redFun, h, μ.apply_eq_of_apply_eq h]]

private lemma blueFun_inl_eq_iff (hsymm : IsReflectiveSymmetric weight)
    {μ} (hμ : IsValidMatching weight μ) (v : V_pos) :
    blueFun μ (.inl v) = .inl v ↔ μ.val (.inl v) = .inr (.inr v) := by
  rcases h : μ.val (.inl v) with v' | (k' | v')
  · simp only [blueFun, h, projUpper_inl, Sum.inl.injEq, reduceCtorEq, iff_false]
    rintro rfl; exact μ.apply_ne _ h
  · simp [blueFun, h]
  · obtain rfl := valid_inl_ne_inr hsymm hμ h; simp [blueFun, h]

private lemma redFun_inl_eq_iff (hsymm : IsReflectiveSymmetric weight)
    {μ} (hμ : IsValidMatching weight μ) (v : V_pos) :
    redFun μ (.inl v) = .inl v ↔ μ.val (.inl v) = .inr (.inr v) := by
  rw [μ.apply_eq_comm]
  rcases h : μ.val (.inr (.inr v)) with v' | (k' | v')
  · obtain rfl := valid_inr_ne_inl hsymm hμ h; simp [redFun, h]
  · simp [redFun, h]
  · simp only [redFun, h, projUpper_inr, Sum.inl.injEq, reduceCtorEq, iff_false]
    rintro rfl; exact μ.apply_ne _ h

private lemma blueFun_inl_eq_iff_redFun_inl_eq (hsymm : IsReflectiveSymmetric weight)
    {μ} (hμ : IsValidMatching weight μ) (v : V_pos) :
    blueFun μ (.inl v) = .inl v ↔ redFun μ (.inl v) = .inl v :=
  (blueFun_inl_eq_iff hsymm hμ v).trans (redFun_inl_eq_iff hsymm hμ v).symm

private lemma axis_fixed_dichotomy (hsymm : IsReflectiveSymmetric weight)
    {μ} (hμ : IsValidMatching weight μ) (k : Fin (2 * w)) :
    (redFun μ (.inr k) = .inr k ∧ blueFun μ (.inr k) ≠ .inr k) ∨
      (blueFun μ (.inr k) = .inr k ∧ redFun μ (.inr k) ≠ .inr k) := by
  rcases h : μ.val (.inr (.inl k)) with v | (k' | v)
  · exact Or.inl ⟨by simp [redFun, h], by simp [blueFun, h]⟩
  · exact absurd h (valid_axis_ne_axis hsymm hμ k k')
  · exact Or.inr ⟨by simp [blueFun, h], by simp [redFun, h]⟩

private lemma adj_of_blueFun_ne (hsymm : IsReflectiveSymmetric weight)
    {μ} (hμ : IsValidMatching weight μ) {u : V_pos ⊕ Fin (2 * w)} (hne : blueFun μ u ≠ u) :
    (upperSupportGraph weight).Adj u (blueFun μ u) := by
  rw [upperSupportGraph_adj]; rcases u with v | k
  · rcases h : μ.val (.inl v) with v' | (k' | v')
    · simpa [blueFun, h] using hμ (.inl v)
    · simpa [blueFun, h] using hμ (.inl v)
    · obtain rfl := valid_inl_ne_inr hsymm hμ h
      exact False.elim (hne (by simp [blueFun, h]))
  · rcases h : μ.val (.inr (.inl k)) with v | (k' | v) <;>
      [simpa [blueFun, h] using hμ (.inr (.inl k));
       exact absurd h (valid_axis_ne_axis hsymm hμ k k'); simp [blueFun, h] at hne]

private lemma adj_of_redFun_ne (hsymm : IsReflectiveSymmetric weight)
    {μ} (hμ : IsValidMatching weight μ) {u : V_pos ⊕ Fin (2 * w)} (hne : redFun μ u ≠ u) :
    (upperSupportGraph weight).Adj u (redFun μ u) := by
  rw [upperSupportGraph_adj]; rcases u with v | k
  · rcases h : μ.val (.inr (.inr v)) with v' | (k' | v')
    · obtain rfl := valid_inr_ne_inl hsymm hμ h
      exact False.elim (hne (by simp [redFun, h]))
    · have hw := hμ (.inr (.inr v)); rw [h, hsymm.weight_inr_axis] at hw; simpa [redFun, h] using hw
    · have hw := hμ (.inr (.inr v)); rw [h, hsymm.weight_inr_inr] at hw; simpa [redFun, h] using hw
  · rcases h : μ.val (.inr (.inl k)) with v | (k' | v)
    · simp [redFun, h] at hne
    · exact absurd h (valid_axis_ne_axis hsymm hμ k k')
    · have hw := hμ (.inr (.inl k))
      rw [h, weight.weight_symm, hsymm.weight_inr_axis, weight.weight_symm] at hw
      simpa [redFun, h] using hw

section TwoInvolutions

private def altStep {α : Type*} (f₀ f₁ : α → α) (n : ℕ) : α → α :=
  if n % 2 = 0 then f₀ else f₁

private lemma altStep_involutive {α : Type*} {f₀ f₁ : α → α}
    (hf₀ : Function.Involutive f₀) (hf₁ : Function.Involutive f₁) (n : ℕ) :
    Function.Involutive (altStep f₀ f₁ n) := fun x ↦ by
  dsimp [altStep]; split_ifs <;> [exact hf₀ x; exact hf₁ x]

private lemma altStep_eq_or {α : Type*} (f₀ f₁ : α → α) (n : ℕ) :
    altStep f₀ f₁ n = f₀ ∨ altStep f₀ f₁ n = f₁ := by dsimp [altStep]; split_ifs <;> simp

private lemma altStep_succ_ne {α : Type*} {f₀ f₁ : α → α} (hdisj : f₀ ≠ f₁) (n : ℕ) :
    altStep f₀ f₁ (n + 1) ≠ altStep f₀ f₁ n := by
  dsimp [altStep]; split_ifs with h1 h2 <;> [omega; exact hdisj; exact hdisj.symm; omega]

private lemma other_of_two_eq {α : Type*} {b r x y z : α} (hbr : b ≠ r)
    (hx : x = b ∨ x = r) (hy : y = b ∨ y = r) (hz : z = b ∨ z = r)
    (hxy : x ≠ y) (hxz : x ≠ z) : y = z := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> simp_all

private def altSeq {α : Type*} (f₀ f₁ : α → α) (x : α) : ℕ → α
  | 0 => x | n + 1 => altStep f₀ f₁ n (altSeq f₀ f₁ x n)

private lemma altSeq_ne_of_common_fixed {α : Type*} {f₀ f₁ : α → α}
    (hf₀ : Function.Involutive f₀) (hf₁ : Function.Involutive f₁)
    {x u : α} (hxu : x ≠ u) (hu₀ : f₀ u = u) (hu₁ : f₁ u = u) (n : ℕ) :
    altSeq f₀ f₁ x n ≠ u := by
  induction n with
  | zero => exact hxu
  | succ n ih =>
    intro h; apply ih
    have hstep : altStep f₀ f₁ n u = u := by dsimp [altStep]; split_ifs <;> assumption
    rw [← hstep, altSeq] at h; exact (altStep_involutive hf₀ hf₁ n).injective h

private lemma altSeq_pred {α : Type*} {f₀ f₁ : α → α}
    (hf₀ : Function.Involutive f₀) (hf₁ : Function.Involutive f₁) (x : α) {n : ℕ} (hn : 0 < n) :
    altStep f₀ f₁ (n - 1) (altSeq f₀ f₁ x n) = altSeq f₀ f₁ x (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, altSeq, altStep_involutive hf₀ hf₁ m]

private lemma altSeq_inj_le_of_no_fixed {α : Type*} {f₀ f₁ : α → α}
    (hf₀ : Function.Involutive f₀) (hf₁ : Function.Involutive f₁)
    {x : α} (hx₁ : f₁ x = x) (hx₀ : f₀ x ≠ x) (T : ℕ)
    (hnofix : ∀ n, 0 < n → n < T → f₀ (altSeq f₀ f₁ x n) ≠ altSeq f₀ f₁ x n ∧
      f₁ (altSeq f₀ f₁ x n) ≠ altSeq f₀ f₁ x n) :
    ∀ a ≤ T, ∀ b ≤ T, altSeq f₀ f₁ x a = altSeq f₀ f₁ x b → a = b := by
  by_contra! hinj; obtain ⟨a, ha, b, hb, hab_eq, hab_ne⟩ := hinj
  have hex : ∃ j, j ≤ T ∧ ∃ i < j, altSeq f₀ f₁ x i = altSeq f₀ f₁ x j := by
    rcases lt_or_gt_of_ne hab_ne with h | h <;>
      [exact ⟨b, hb, a, h, hab_eq⟩; exact ⟨a, ha, b, h, hab_eq.symm⟩]
  classical
  let j := Nat.find hex; obtain ⟨hjT, i, hij, hij_eq⟩ := Nat.find_spec hex
  have hmin : ∀ j' < j, ∀ i' < j', altSeq f₀ f₁ x i' ≠ altSeq f₀ f₁ x j' :=
    fun j' hj' i' hi' heq ↦ Nat.find_min hex hj' ⟨hj'.le.trans hjT, i', hi', heq⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · rcases Nat.even_or_odd j with ⟨d, hd⟩ | ⟨d, hd⟩
    · have hstep : altStep f₀ f₁ (j - 1) = f₁ := by dsimp [altStep]; exact ite_eq_right (by omega)
      have heq : altSeq f₀ f₁ x 0 = altSeq f₀ f₁ x (j - 1) := by
        rw [← altSeq_pred hf₀ hf₁ x hij, hstep, ← hij_eq, altSeq, hx₁]
      exact hmin (j - 1) (by omega) 0 (by omega) heq
    · by_cases hj1 : j = 1
      · rw [show Nat.find hex = 1 from hj1] at hij_eq; exact hx₀ hij_eq.symm
      · have hstep : altStep f₀ f₁ (j - 1) = f₀ := by dsimp [altStep]; exact ite_eq_left (by omega)
        have heq : altSeq f₀ f₁ x 1 = altSeq f₀ f₁ x (j - 1) := by
          rw [← altSeq_pred hf₀ hf₁ x hij, hstep, ← hij_eq]; simp [altSeq, altStep]
        exact hmin (j - 1) (by omega) 1 (by omega) heq
  · by_cases hpar : i % 2 = j % 2
    · have hstep : altStep f₀ f₁ (i - 1) = altStep f₀ f₁ (j - 1) := by
        dsimp [altStep]; simp only [show (i - 1) % 2 = 0 ↔ (j - 1) % 2 = 0 by omega]
      exact hmin (j - 1) (by omega) (i - 1) (by omega) (by
        rw [← altSeq_pred hf₀ hf₁ x hi_pos, ← altSeq_pred hf₀ hf₁ x (hi_pos.trans hij),
          hstep, hij_eq])
    · obtain ⟨d, hj_eq⟩ : ∃ d : ℕ, j = i + 2 * d + 1 := ⟨(j - i - 1) / 2, by omega⟩
      have hmid : ∀ r ≤ d, altSeq f₀ f₁ x (i + r) = altSeq f₀ f₁ x (i + 2 * d + 1 - r) := by
        intro r; induction r with
        | zero => intro _; simpa [← hj_eq] using hij_eq
        | succ r ih =>
          intro hr; have hs : altStep f₀ f₁ (i + r) = altStep f₀ f₁ (i + 2 * d - r) := by
            dsimp [altStep]; simp only [show (i + r) % 2 = 0 ↔ (i + 2 * d - r) % 2 = 0 by omega]
          rw [show i + 2 * d + 1 - (r + 1) = i + 2 * d - r by omega,
            show i + (r + 1) = (i + r) + 1 by omega, altSeq, hs, ih (by omega)]
          have hp := altSeq_pred hf₀ hf₁ x (by omega : 0 < i + 2 * d + 1 - r)
          rwa [show i + 2 * d + 1 - r - 1 = i + 2 * d - r by omega] at hp
      have hfix : altStep f₀ f₁ (i + d) (altSeq f₀ f₁ x (i + d)) = altSeq f₀ f₁ x (i + d) := by
        have h1 := hmid d le_rfl
        rw [show i + 2 * d + 1 - d = (i + d) + 1 by omega, altSeq] at h1; exact h1.symm
      obtain ⟨hf0_ne, hf1_ne⟩ := hnofix (i + d) (by omega) (by omega)
      dsimp [altStep] at hfix; split_ifs at hfix <;> [exact hf0_ne hfix; exact hf1_ne hfix]

private lemma altSeq_bounce {α : Type*} {f₀ f₁ : α → α}
    (hf₀ : Function.Involutive f₀) (hf₁ : Function.Involutive f₁)
    (x : α) (T : ℕ) (hfixT : altStep f₀ f₁ T (altSeq f₀ f₁ x T) = altSeq f₀ f₁ x T) :
    ∀ r ≤ T, altSeq f₀ f₁ x (T + 1 + r) = altSeq f₀ f₁ x (T - r) := by
  intro r; induction r with
  | zero => intro _; simpa [altSeq] using hfixT
  | succ r ih =>
    intro hr; have hs : altStep f₀ f₁ (T + 1 + r) = altStep f₀ f₁ (T - 1 - r) := by
      dsimp [altStep]; simp only [show (T + 1 + r) % 2 = 0 ↔ (T - 1 - r) % 2 = 0 by omega]
    rw [show T - (r + 1) = T - 1 - r by omega,
      show T + 1 + (r + 1) = (T + 1 + r) + 1 by omega, altSeq, hs, ih (by omega)]
    have hp := altSeq_pred hf₀ hf₁ x (by omega : 0 < T - r)
    rwa [show T - r - 1 = T - 1 - r by omega] at hp

private lemma altSeq_periodic {α : Type*} {f₀ f₁ : α → α}
    (hf₀ : Function.Involutive f₀) (hf₁ : Function.Involutive f₁) {x : α} (hx₁ : f₁ x = x) (T : ℕ)
    (hfixT : altStep f₀ f₁ T (altSeq f₀ f₁ x T) = altSeq f₀ f₁ x T) :
    ∀ n : ℕ, altSeq f₀ f₁ x (n + (2 * T + 2)) = altSeq f₀ f₁ x n := by
  intro n; induction n with
  | zero =>
    rw [zero_add, show 2 * T + 2 = (2 * T + 1) + 1 by omega]
    have h1 : altSeq f₀ f₁ x (2 * T + 1) = x := by
      have hb := altSeq_bounce hf₀ hf₁ x T hfixT T le_rfl
      rwa [show T + 1 + T = 2 * T + 1 by omega, Nat.sub_self, altSeq] at hb
    have hstep : altStep f₀ f₁ (2 * T + 1) = f₁ := by dsimp [altStep]; rw [ite_eq_right (by omega)]
    change altStep f₀ f₁ (2 * T + 1) (altSeq f₀ f₁ x (2 * T + 1)) = x; rw [h1, hstep, hx₁]
  | succ n ih =>
    rw [show n + 1 + (2 * T + 2) = (n + (2 * T + 2)) + 1 by omega, altSeq, altSeq, ih]
    dsimp [altStep]; simp only [show (n + (2 * T + 2)) % 2 = 0 ↔ n % 2 = 0 by omega]

private lemma altSeq_mul_period {α : Type*} {f₀ f₁ : α → α}
    (hf₀ : Function.Involutive f₀) (hf₁ : Function.Involutive f₁) {x : α} (hx₁ : f₁ x = x) (T : ℕ)
    (hfixT : altStep f₀ f₁ T (altSeq f₀ f₁ x T) = altSeq f₀ f₁ x T) (q : ℕ) :
    altSeq f₀ f₁ x (q * (2 * T + 2)) = x := by
  induction q with
  | zero => simp [altSeq]
  | succ q ih =>
    rw [show (q + 1) * (2 * T + 2) = q * (2 * T + 2) + (2 * T + 2) by ring,
      altSeq_periodic hf₀ hf₁ hx₁ T hfixT, ih]

private lemma mem_range_altSeq_iff_le {α : Type*} {f₀ f₁ : α → α}
    (hf₀ : Function.Involutive f₀) (hf₁ : Function.Involutive f₁) {x : α} (hx₁ : f₁ x = x) (T : ℕ)
    (hfixT : altStep f₀ f₁ T (altSeq f₀ f₁ x T) = altSeq f₀ f₁ x T) (y : α) :
    y ∈ Set.range (altSeq f₀ f₁ x) ↔ ∃ r ≤ T, altSeq f₀ f₁ x r = y := by
  constructor
  · rintro ⟨n, rfl⟩
    have hper : ∀ q r, altSeq f₀ f₁ x ((2 * T + 2) * q + r) = altSeq f₀ f₁ x r := by
      intro q r; induction q with
      | zero => simp
      | succ q ih =>
        rw [show (2 * T + 2) * (q + 1) + r = ((2 * T + 2) * q + r) + (2 * T + 2) by ring,
          altSeq_periodic hf₀ hf₁ hx₁ T hfixT, ih]
    have hn_eq : altSeq f₀ f₁ x n = altSeq f₀ f₁ x (n % (2 * T + 2)) := by
      conv_lhs => rw [← Nat.div_add_mod n (2 * T + 2), hper]
    rw [hn_eq]; set m := n % (2 * T + 2)
    rcases le_or_gt m T with hmT | hmT
    · exact ⟨m, hmT, rfl⟩
    · have hm : m < 2 * T + 2 := Nat.mod_lt n (by omega)
      refine ⟨2 * T + 1 - m, by omega, ?_⟩
      have heq := altSeq_bounce hf₀ hf₁ x T hfixT (m - T - 1) (by omega)
      rw [show T + 1 + (m - T - 1) = m by omega,
        show T - (m - T - 1) = 2 * T + 1 - m by omega] at heq
      exact heq.symm
  · rintro ⟨r, _, rfl⟩; exact Set.mem_range_self r

end TwoInvolutions

private noncomputable def axisInvPair (μ : TauCeti.PerfectMatching (V_pos ⊕ Fin (2 * w) ⊕ V_pos))
    (k : Fin (2 * w)) : ((V_pos ⊕ Fin (2 * w)) → (V_pos ⊕ Fin (2 * w))) ×
      ((V_pos ⊕ Fin (2 * w)) → (V_pos ⊕ Fin (2 * w))) :=
  let _ := Classical.propDecidable (redFun μ (.inr k) = .inr k)
  if redFun μ (.inr k) = .inr k then (blueFun μ, redFun μ) else (redFun μ, blueFun μ)

private lemma axisInvPair_of_red_eq
    (μ : TauCeti.PerfectMatching (V_pos ⊕ Fin (2 * w) ⊕ V_pos)) (k : Fin (2 * w))
    (h : redFun μ (.inr k) = .inr k) : axisInvPair μ k = (blueFun μ, redFun μ) := ite_eq_left h

private lemma axisInvPair_of_red_ne
    (μ : TauCeti.PerfectMatching (V_pos ⊕ Fin (2 * w) ⊕ V_pos)) (k : Fin (2 * w))
    (h : redFun μ (.inr k) ≠ .inr k) : axisInvPair μ k = (redFun μ, blueFun μ) := ite_eq_right h

private lemma axisInvPair_spec (hsymm : IsReflectiveSymmetric weight)
    {μ} (hμ : IsValidMatching weight μ) (k : Fin (2 * w)) :
    let f₀ := (axisInvPair μ k).1; let f₁ := (axisInvPair μ k).2
    Function.Involutive f₀ ∧ Function.Involutive f₁ ∧ f₁ (.inr k) = .inr k ∧ f₀ (.inr k) ≠ .inr k ∧
      (∀ v : V_pos, f₀ (.inl v) = .inl v ↔ f₁ (.inl v) = .inl v) ∧
      (∀ u, f₀ u ≠ u → (upperSupportGraph weight).Adj u (f₀ u)) ∧
      (∀ u, f₁ u ≠ u → (upperSupportGraph weight).Adj u (f₁ u)) := by
  rcases axis_fixed_dichotomy hsymm hμ k with ⟨hr, hb⟩ | ⟨hb, hr⟩
  · rw [axisInvPair_of_red_eq μ k hr]
    exact ⟨blueFun_involutive hsymm hμ, redFun_involutive hsymm hμ, hr, hb,
      fun v ↦ blueFun_inl_eq_iff_redFun_inl_eq hsymm hμ v,
      fun _ h ↦ adj_of_blueFun_ne hsymm hμ h, fun _ h ↦ adj_of_redFun_ne hsymm hμ h⟩
  · rw [axisInvPair_of_red_ne μ k hr]
    exact ⟨redFun_involutive hsymm hμ, blueFun_involutive hsymm hμ, hb, hr,
      fun v ↦ (blueFun_inl_eq_iff_redFun_inl_eq hsymm hμ v).symm,
      fun _ h ↦ adj_of_redFun_ne hsymm hμ h, fun _ h ↦ adj_of_blueFun_ne hsymm hμ h⟩

private lemma axisInvPair_no_fixed_on_altSeq (hsymm : IsReflectiveSymmetric weight)
    {μ} (hμ : IsValidMatching weight μ) (k : Fin (2 * w)) (n : ℕ) {v : V_pos}
    (hv : altSeq (axisInvPair μ k).1 (axisInvPair μ k).2 (.inr k) n = .inl v) :
    (axisInvPair μ k).1 (.inl v) ≠ .inl v ∧ (axisInvPair μ k).2 (.inl v) ≠ .inl v := by
  obtain ⟨hf₀, hf₁, _, _, hiff, _, _⟩ := axisInvPair_spec hsymm hμ k
  by_cases h0 : (axisInvPair μ k).1 (.inl v) = .inl v
  · exact False.elim (altSeq_ne_of_common_fixed hf₀ hf₁ Sum.inr_ne_inl h0 ((hiff v).mp h0) n hv)
  · exact ⟨h0, fun h1 ↦ h0 ((hiff v).mpr h1)⟩

private lemma axisInvPair_mem_set
    (μ : TauCeti.PerfectMatching (V_pos ⊕ Fin (2 * w) ⊕ V_pos)) (k : Fin (2 * w)) (n : ℕ) :
    altStep (axisInvPair μ k).1 (axisInvPair μ k).2 n = blueFun μ ∨
      altStep (axisInvPair μ k).1 (axisInvPair μ k).2 n = redFun μ := by
  dsimp [altStep, axisInvPair]; split_ifs <;> simp

private lemma blueFun_ne_redFun_of_mem (hsymm : IsReflectiveSymmetric weight)
    {μ} (hμ : IsValidMatching weight μ) (k : Fin (2 * w)) : blueFun μ ≠ redFun μ := by
  rcases axis_fixed_dichotomy hsymm hμ k with ⟨hr, hb⟩ | ⟨hb, hr⟩ <;>
    intro h <;> rw [h] at hb <;> [exact hb hr; exact hr hb]

private lemma exists_axis_exit [Finite V_pos] (hsymm : IsReflectiveSymmetric weight)
    {μ} (hμ : IsValidMatching weight μ) (k : Fin (2 * w)) : ∃ T : ℕ, 0 < T ∧ ∃ k' : Fin (2 * w),
      altSeq (axisInvPair μ k).1 (axisInvPair μ k).2 (.inr k) T = .inr k' := by
  have _ := Fintype.ofFinite V_pos
  obtain ⟨hf₀, hf₁, hx₁, hx₀, _, _, _⟩ := axisInvPair_spec hsymm hμ k
  set f₀ := (axisInvPair μ k).1; set f₁ := (axisInvPair μ k).2
  by_contra! hno
  have hmem_inl : ∀ n : ℕ, 0 < n → ∃ v : V_pos, altSeq f₀ f₁ (.inr k) n = .inl v := fun n hn ↦ by
    rcases hval : altSeq f₀ f₁ (.inr k) n with v | k'
    · exact ⟨v, rfl⟩
    · exact False.elim (hno n hn k' hval)
  have hinj : Function.Injective (altSeq f₀ f₁ (.inr k)) := fun a b hab ↦
    altSeq_inj_le_of_no_fixed hf₀ hf₁ hx₁ hx₀ (max a b) (fun n hn _ ↦ by
      obtain ⟨v, hv⟩ := hmem_inl n hn
      have hne_v := axisInvPair_no_fixed_on_altSeq hsymm hμ k n hv
      rw [hv]; exact hne_v)
      a (le_max_left a b) b (le_max_right a b) hab
  exact not_injective_infinite_finite (altSeq f₀ f₁ (.inr k)) hinj

private noncomputable def axisExitTime [Finite V_pos] (hsymm : IsReflectiveSymmetric weight)
    {μ} (hμ : IsValidMatching weight μ) (k : Fin (2 * w)) : ℕ := by
  classical exact Nat.find (exists_axis_exit hsymm hμ k)

private lemma axisExitTime_pos [Finite V_pos] (hsymm : IsReflectiveSymmetric weight)
    {μ} (hμ : IsValidMatching weight μ) (k : Fin (2 * w)) : 0 < axisExitTime hsymm hμ k := by
  classical exact (Nat.find_spec (exists_axis_exit hsymm hμ k)).1

private lemma axisExitTime_lt_inl [Finite V_pos] (hsymm : IsReflectiveSymmetric weight)
    {μ} (hμ : IsValidMatching weight μ) (k : Fin (2 * w)) {n : ℕ}
    (hn0 : 0 < n) (hnT : n < axisExitTime hsymm hμ k) :
    ∃ v : V_pos, altSeq (axisInvPair μ k).1 (axisInvPair μ k).2 (.inr k) n = .inl v := by
  classical
  rcases hval : altSeq (axisInvPair μ k).1 (axisInvPair μ k).2 (.inr k) n with v | k'
  · exact ⟨v, rfl⟩
  · exact False.elim (Nat.find_min (exists_axis_exit hsymm hμ k) hnT ⟨hn0, k', hval⟩)

private noncomputable def axisPartnerVal [Finite V_pos] (hsymm : IsReflectiveSymmetric weight)
    {μ} (hμ : IsValidMatching weight μ) (k : Fin (2 * w)) : Fin (2 * w) := by
  classical exact (Nat.find_spec (exists_axis_exit hsymm hμ k)).2.choose

private lemma altSeq_axisExitTime [Finite V_pos] (hsymm : IsReflectiveSymmetric weight)
    {μ} (hμ : IsValidMatching weight μ) (k : Fin (2 * w)) :
    altSeq (axisInvPair μ k).1 (axisInvPair μ k).2 (.inr k) (axisExitTime hsymm hμ k) =
      .inr (axisPartnerVal hsymm hμ k) := by
  classical exact (Nat.find_spec (exists_axis_exit hsymm hμ k)).2.choose_spec

private lemma axisPartnerVal_ne [Finite V_pos] (hsymm : IsReflectiveSymmetric weight)
    {μ} (hμ : IsValidMatching weight μ) (k : Fin (2 * w)) : axisPartnerVal hsymm hμ k ≠ k := by
  intro heq; obtain ⟨hf₀, hf₁, hx₁, hx₀, _, _, _⟩ := axisInvPair_spec hsymm hμ k
  set T := axisExitTime hsymm hμ k
  have hinj := altSeq_inj_le_of_no_fixed hf₀ hf₁ hx₁ hx₀ T (fun n hn0 hnT ↦ by
    obtain ⟨v, hv⟩ := axisExitTime_lt_inl hsymm hμ k hn0 hnT
    have hne_v := axisInvPair_no_fixed_on_altSeq hsymm hμ k n hv
    rw [hv]; exact hne_v)
  have h0T : altSeq (axisInvPair μ k).1 (axisInvPair μ k).2 (.inr k) 0 =
      altSeq (axisInvPair μ k).1 (axisInvPair μ k).2 (.inr k) T := by
    rw [altSeq, altSeq_axisExitTime, heq]
  exact (axisExitTime_pos hsymm hμ k).ne (hinj 0 (Nat.zero_le T) T le_rfl h0T)

private lemma altSeq_axisExitTime_fixed [Finite V_pos] (hsymm : IsReflectiveSymmetric weight)
    {μ} (hμ : IsValidMatching weight μ) (k : Fin (2 * w)) : let T := axisExitTime hsymm hμ k
    altStep (axisInvPair μ k).1 (axisInvPair μ k).2 T
      (altSeq (axisInvPair μ k).1 (axisInvPair μ k).2 (.inr k) T) =
    altSeq (axisInvPair μ k).1 (axisInvPair μ k).2 (.inr k) T := by
  dsimp only; set T := axisExitTime hsymm hμ k; set f₀ := (axisInvPair μ k).1
  set f₁ := (axisInvPair μ k).2; have hT_pos : 0 < T := axisExitTime_pos hsymm hμ k
  obtain ⟨hf₀, hf₁, hx₁, hx₀, _, _, _⟩ := axisInvPair_spec hsymm hμ k
  have hprev_ne : altSeq f₀ f₁ (.inr k) (T - 1) ≠ .inr (axisPartnerVal hsymm hμ k) := by
    by_cases hT1 : T = 1
    · rw [hT1, Nat.sub_self, altSeq]
      exact fun h ↦ axisPartnerVal_ne hsymm hμ k (Sum.inr.inj h.symm)
    · obtain ⟨v, hv⟩ := axisExitTime_lt_inl hsymm hμ k (by omega : 0 < T - 1) (by omega : T - 1 < T)
      change altSeq f₀ f₁ (.inr k) (T - 1) = .inl v at hv; rw [hv]; exact Sum.inl_ne_inr
  have hstep_prev : altStep f₀ f₁ (T - 1) (.inr (axisPartnerVal hsymm hμ k)) ≠
      .inr (axisPartnerVal hsymm hμ k) := by
    intro hfix; apply hprev_ne
    have hp : altStep f₀ f₁ (T - 1) (altSeq f₀ f₁ (.inr k) T) = altSeq f₀ f₁ (.inr k) (T - 1) :=
      altSeq_pred hf₀ hf₁ (.inr k) hT_pos
    have hexit : altSeq f₀ f₁ (.inr k) T = .inr (axisPartnerVal hsymm hμ k) :=
      altSeq_axisExitTime hsymm hμ k
    rw [hexit, hfix] at hp; exact hp.symm
  rw [altSeq_axisExitTime]
  have hne_step : altStep f₀ f₁ (T - 1) ≠ altStep f₀ f₁ T := by
    have hdisj : f₀ ≠ f₁ := fun h ↦ by
      change f₀ (.inr k) ≠ .inr k at hx₀; rw [h] at hx₀; exact hx₀ hx₁
    simpa [show (T - 1) + 1 = T by omega] using (altStep_succ_ne hdisj (T - 1)).symm
  rcases axisInvPair_mem_set μ k (T - 1) with hp | hp <;>
    rcases axisInvPair_mem_set μ k T with ht | ht <;>
    rcases axis_fixed_dichotomy hsymm hμ (axisPartnerVal hsymm hμ k) with ⟨hr, hb⟩ | ⟨hb, hr⟩ <;>
    first
    | exact False.elim (hne_step (hp.trans ht.symm))
    | (rw [ht]; exact hr)
    | (rw [ht]; exact hb)
    | exact False.elim (hstep_prev (hp ▸ hb))
    | exact False.elim (hstep_prev (hp ▸ hr))

private lemma axisPartnerVal_involutive [Finite V_pos] (hsymm : IsReflectiveSymmetric weight)
    {μ} (hμ : IsValidMatching weight μ) : Function.Involutive (axisPartnerVal hsymm hμ) := by
  intro k; set T := axisExitTime hsymm hμ k; set k' := axisPartnerVal hsymm hμ k
  set f₀ := (axisInvPair μ k).1; set f₁ := (axisInvPair μ k).2
  set g₀ := (axisInvPair μ k').1; set g₁ := (axisInvPair μ k').2
  have hfixT := altSeq_axisExitTime_fixed hsymm hμ k; dsimp only at hfixT
  rw [altSeq_axisExitTime] at hfixT; have hT_pos : 0 < T := axisExitTime_pos hsymm hμ k
  obtain ⟨hf₀, hf₁, hx₁, hx₀, _, _, _⟩ := axisInvPair_spec hsymm hμ k
  obtain ⟨hg₀, hg₁, hy₁, hy₀, _, _, _⟩ := axisInvPair_spec hsymm hμ k'
  change g₁ (.inr k') = .inr k' at hy₁; change g₀ (.inr k') ≠ .inr k' at hy₀
  change f₁ (.inr k) = .inr k at hx₁; change f₀ (.inr k) ≠ .inr k at hx₀
  have hg_cases : (g₀ = blueFun μ ∧ g₁ = redFun μ) ∨ (g₀ = redFun μ ∧ g₁ = blueFun μ) := by
    dsimp [g₀, g₁, axisInvPair]; split_ifs <;> simp
  have hg1 : g₁ = altStep f₀ f₁ T := by
    rcases hg_cases with ⟨hg0_eq, hg1_eq⟩ | ⟨hg0_eq, hg1_eq⟩ <;>
      rcases axisInvPair_mem_set μ k T with h | h
    · rw [h] at hfixT; rw [hg0_eq] at hy₀; exact False.elim (hy₀ hfixT)
    · rw [hg1_eq, h]
    · rw [hg1_eq, h]
    · rw [h] at hfixT; rw [hg0_eq] at hy₀; exact False.elim (hy₀ hfixT)
  have hg0 : g₀ = altStep f₀ f₁ (T - 1) := by
    have hstep_ne : altStep f₀ f₁ (T - 1) ≠ altStep f₀ f₁ T := by
      simpa [show (T - 1) + 1 = T by omega] using
        (altStep_succ_ne (fun h ↦ by rw [h] at hx₀; exact hx₀ hx₁) (T - 1)).symm
    rcases hg_cases with ⟨hg0_eq, hg1_eq⟩ | ⟨hg0_eq, hg1_eq⟩ <;>
      rcases axisInvPair_mem_set μ k (T - 1) with h | h
    · rw [hg0_eq, h]
    · rw [hg1_eq] at hg1; exact False.elim (hstep_ne (h.trans hg1))
    · rw [hg1_eq] at hg1; exact False.elim (hstep_ne (h.trans hg1))
    · rw [hg0_eq, h]
  have hrev : ∀ r ≤ T, altSeq g₀ g₁ (.inr k') r = altSeq f₀ f₁ (.inr k) (T - r) := by
    intro r; induction r with
    | zero => intro _; rw [Nat.sub_zero, altSeq, altSeq_axisExitTime]
    | succ r ih =>
      intro hr; have hst : altStep g₀ g₁ r = altStep f₀ f₁ (T - 1 - r) := by
        dsimp [altStep]; rw [hg0, hg1]; dsimp [altStep]; split_ifs <;> first | rfl | omega
      rw [show T - (r + 1) = T - 1 - r by omega, altSeq, hst, ih (by omega)]
      have hp := altSeq_pred hf₀ hf₁ (.inr k) (by omega : 0 < T - r)
      rwa [show T - r - 1 = T - 1 - r by omega] at hp
  have hT_k' : axisExitTime hsymm hμ k' = T := by
    classical
    refine le_antisymm (Nat.find_le ⟨hT_pos, k, by simpa [altSeq] using hrev T le_rfl⟩) ?_
    by_contra! hlt; obtain ⟨m, hm⟩ := (Nat.find_spec (exists_axis_exit hsymm hμ k')).2
    set T' := axisExitTime hsymm hμ k'; have hrevT' := hrev T' hlt.le
    change altSeq g₀ g₁ (.inr k') T' = .inr m at hm; rw [hm] at hrevT'
    have hT'_pos : 0 < T' := axisExitTime_pos hsymm hμ k'
    obtain ⟨v, hv⟩ := axisExitTime_lt_inl hsymm hμ k (by omega : 0 < T - T') (by omega : T - T' < T)
    change altSeq f₀ f₁ (.inr k) (T - T') = .inl v at hv
    rw [hv] at hrevT'; exact Sum.inr_ne_inl hrevT'
  have hfin := altSeq_axisExitTime hsymm hμ k'
  change altSeq g₀ g₁ (.inr k') (axisExitTime hsymm hμ k') = .inr (axisPartnerVal hsymm hμ k')
    at hfin
  rw [hT_k', hrev T le_rfl, Nat.sub_self, altSeq] at hfin; exact Sum.inr.inj hfin.symm

private noncomputable def axisPartner [Finite V_pos] (hsymm : IsReflectiveSymmetric weight)
    {μ} (hμ : IsValidMatching weight μ) : TauCeti.PerfectMatching (Fin (2 * w)) :=
  TauCeti.PerfectMatching.ofInvolutive (axisPartnerVal_involutive hsymm hμ)
    (axisPartnerVal_ne hsymm hμ)

private lemma axisPartner_apply [Finite V_pos] (hsymm : IsReflectiveSymmetric weight)
    {μ} (hμ : IsValidMatching weight μ) (k : Fin (2 * w)) :
    (axisPartner hsymm hμ).val k = axisPartnerVal hsymm hμ k :=
  TauCeti.PerfectMatching.ofInvolutive_apply _ _ k

private def walkFromSeq {V : Type*} (G : SimpleGraph V) (seq : ℕ → V) (T : ℕ)
    (hadj : ∀ n < T, G.Adj (seq n) (seq (n + 1))) : ∀ k : ℕ, k ≤ T → G.Walk (seq k) (seq T)
  | k, hk => if h : k = T then h ▸ SimpleGraph.Walk.nil
      else SimpleGraph.Walk.cons (hadj k (by omega)) (walkFromSeq G seq T hadj (k + 1) (by omega))
termination_by k _ => T - k

private lemma mem_support_walkFromSeq {V : Type*} (G : SimpleGraph V) (seq : ℕ → V) (T : ℕ)
    (hadj : ∀ n < T, G.Adj (seq n) (seq (n + 1))) :
    ∀ (k : ℕ) (hk : k ≤ T) {v : V}, v ∈ (walkFromSeq G seq T hadj k hk).support →
      ∃ r, k ≤ r ∧ r ≤ T ∧ v = seq r
  | k, hk, v, hv => by
      unfold walkFromSeq at hv; split_ifs at hv with h
      · subst h; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
        exact ⟨k, le_rfl, hk, hv⟩
      · simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hv; rcases hv with rfl | hv'
        · exact ⟨k, le_rfl, hk, rfl⟩
        · obtain ⟨r, hr1, hr2, rfl⟩ :=
            mem_support_walkFromSeq G seq T hadj (k + 1) (by omega) hv'
          exact ⟨r, by omega, hr2, rfl⟩
termination_by k _ _ _ => T - k

private lemma axisWalk_hadj [Finite V_pos] (hsymm : IsReflectiveSymmetric weight)
    {μ} (hμ : IsValidMatching weight μ) (k : Fin (2 * w)) :
    ∀ n < axisExitTime hsymm hμ k, (upperSupportGraph weight).Adj
      (altSeq (axisInvPair μ k).1 (axisInvPair μ k).2 (.inr k) n)
      (altSeq (axisInvPair μ k).1 (axisInvPair μ k).2 (.inr k) (n + 1)) := fun n hnT ↦ by
  obtain ⟨_, _, _, hx₀, _, hadj₀, hadj₁⟩ := axisInvPair_spec hsymm hμ k
  set f₀ := (axisInvPair μ k).1; set f₁ := (axisInvPair μ k).2
  have hne : altStep f₀ f₁ n (altSeq f₀ f₁ (.inr k) n) ≠ altSeq f₀ f₁ (.inr k) n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · change f₀ (.inr k) ≠ .inr k; exact hx₀
    · obtain ⟨v, hv⟩ := axisExitTime_lt_inl hsymm hμ k hn0 hnT
      have hne_v := axisInvPair_no_fixed_on_altSeq hsymm hμ k n hv
      rw [hv]; dsimp [altStep]; split_ifs <;> [exact hne_v.1; exact hne_v.2]
  dsimp [altSeq, altStep] at hne ⊢; split_ifs at hne ⊢ <;> [exact hadj₀ _ hne; exact hadj₁ _ hne]

private noncomputable def axisWalk [Finite V_pos] (hsymm : IsReflectiveSymmetric weight)
    {μ} (hμ : IsValidMatching weight μ) (k : Fin (2 * w)) :
    (upperSupportGraph weight).Walk (.inr k) (.inr ((axisPartner hsymm hμ).val k)) :=
  (walkFromSeq (upperSupportGraph weight)
    (altSeq (axisInvPair μ k).1 (axisInvPair μ k).2 (.inr k))
    (axisExitTime hsymm hμ k) (axisWalk_hadj hsymm hμ k) 0 (Nat.zero_le _)).copy
    rfl (by rw [altSeq_axisExitTime, axisPartner_apply])

private lemma mem_support_axisWalk_subset [Finite V_pos] (hsymm : IsReflectiveSymmetric weight)
    {μ} (hμ : IsValidMatching weight μ) (k : Fin (2 * w)) {u : V_pos ⊕ Fin (2 * w)}
    (hu : u ∈ (axisWalk hsymm hμ k).support) :
    u ∈ Set.range (altSeq (axisInvPair μ k).1 (axisInvPair μ k).2 (.inr k)) := by
  have hsup : (axisWalk hsymm hμ k).support =
      (walkFromSeq (upperSupportGraph weight)
        (altSeq (axisInvPair μ k).1 (axisInvPair μ k).2 (.inr k))
        (axisExitTime hsymm hμ k) (axisWalk_hadj hsymm hμ k) 0 (Nat.zero_le _)).support :=
    SimpleGraph.Walk.support_copy _ _ _
  rw [hsup] at hu
  obtain ⟨r, _, _, rfl⟩ := mem_support_walkFromSeq _ _ _ _ 0 (Nat.zero_le _) hu
  exact Set.mem_range_self r

private lemma mem_range_altSeq_axis_iff [Finite V_pos] (hsymm : IsReflectiveSymmetric weight)
    {μ} (hμ : IsValidMatching weight μ) (k k' : Fin (2 * w)) : (.inr k' : V_pos ⊕ Fin (2 * w)) ∈
      Set.range (altSeq (axisInvPair μ k).1 (axisInvPair μ k).2 (.inr k)) ↔
      k' = k ∨ k' = (axisPartner hsymm hμ).val k := by
  obtain ⟨hf₀, hf₁, hx₁, _, _⟩ := axisInvPair_spec hsymm hμ k
  rw [mem_range_altSeq_iff_le hf₀ hf₁ hx₁ (axisExitTime hsymm hμ k)
    (altSeq_axisExitTime_fixed hsymm hμ k)]
  constructor
  · rintro ⟨r, hrT, hr_eq⟩; rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · rw [altSeq] at hr_eq; exact Or.inl (Sum.inr.inj hr_eq.symm)
    · rcases eq_or_lt_of_le hrT with rfl | hr_lt
      · rw [altSeq_axisExitTime, ← axisPartner_apply] at hr_eq
        exact Or.inr (Sum.inr.inj hr_eq.symm)
      · obtain ⟨v, hv⟩ := axisExitTime_lt_inl hsymm hμ k hr_pos hr_lt
        rw [hv] at hr_eq; exact False.elim (Sum.inl_ne_inr hr_eq)
  · rintro (rfl | rfl)
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · exact ⟨axisExitTime hsymm hμ k, le_rfl, by rw [altSeq_axisExitTime, axisPartner_apply]⟩

private lemma disjoint_range_altSeq [Finite V_pos] (hsymm : IsReflectiveSymmetric weight)
    {μ} (hμ : IsValidMatching weight μ)
    {k₁ k₂ : Fin (2 * w)} (hne1 : k₂ ≠ k₁) (hne2 : k₂ ≠ (axisPartner hsymm hμ).val k₁) : Disjoint
      (Set.range (altSeq (axisInvPair μ k₁).1 (axisInvPair μ k₁).2 (.inr k₁)))
      (Set.range (altSeq (axisInvPair μ k₂).1 (axisInvPair μ k₂).2 (.inr k₂))) := by
  rw [Set.disjoint_left]; intro u hu1 hu2
  obtain ⟨hf0_1, hf1_1, hx1_1, hx0_1, _⟩ := axisInvPair_spec hsymm hμ k₁
  obtain ⟨hf0_2, hf1_2, hx1_2, hx0_2, _⟩ := axisInvPair_spec hsymm hμ k₂
  have hbr := blueFun_ne_redFun_of_mem hsymm hμ k₁
  have hdisj1 : (axisInvPair μ k₁).1 ≠ (axisInvPair μ k₁).2 :=
    fun h ↦ by rw [h] at hx0_1; exact hx0_1 hx1_1
  have hdisj2 : (axisInvPair μ k₂).1 ≠ (axisInvPair μ k₂).2 :=
    fun h ↦ by rw [h] at hx0_2; exact hx0_2 hx1_2
  let s₁ := altSeq (axisInvPair μ k₁).1 (axisInvPair μ k₁).2 (.inr k₁)
  let s₂ := altSeq (axisInvPair μ k₂).1 (axisInvPair μ k₂).2 (.inr k₂)
  let t₁ := altStep (axisInvPair μ k₁).1 (axisInvPair μ k₁).2
  let t₂ := altStep (axisInvPair μ k₂).1 (axisInvPair μ k₂).2
  let T₁ := axisExitTime hsymm hμ k₁; let T₂ := axisExitTime hsymm hμ k₂
  obtain ⟨r, _, hr_eq⟩ :=
    (mem_range_altSeq_iff_le hf0_1 hf1_1 hx1_1 T₁ (altSeq_axisExitTime_fixed hsymm hμ k₁) u).mp hu1
  obtain ⟨s, hsT, hs_eq⟩ :=
    (mem_range_altSeq_iff_le hf0_2 hf1_2 hx1_2 T₂ (altSeq_axisExitTime_fixed hsymm hμ k₂) u).mp hu2
  have hrs_eq : s₂ s = s₁ r := hs_eq.trans hr_eq.symm
  obtain ⟨s₀, hs₀_eq, hs₀_step⟩ : ∃ s₀ : ℕ, s₂ s₀ = s₁ r ∧ t₂ s₀ = t₁ r := by
    rcases eq_or_ne (t₂ s) (t₁ r) with heq | hne
    · exact ⟨s, hrs_eq, heq⟩
    · refine ⟨2 * T₂ + 1 - s, ?_, ?_⟩
      · have hb : s₂ (T₂ + 1 + (T₂ - s)) = s₂ (T₂ - (T₂ - s)) :=
          altSeq_bounce hf0_2 hf1_2 (.inr k₂) T₂
            (altSeq_axisExitTime_fixed hsymm hμ k₂) (T₂ - s) (by omega)
        rwa [show T₂ + 1 + (T₂ - s) = 2 * T₂ + 1 - s by omega,
          show T₂ - (T₂ - s) = s by omega, hrs_eq] at hb
      · have hopp : t₂ (2 * T₂ + 1 - s) ≠ t₂ s := by
          dsimp [t₂, altStep]
          split_ifs with h1 h2 <;> [omega; exact hdisj2; exact hdisj2.symm; omega]
        exact (other_of_two_eq hbr (axisInvPair_mem_set μ k₂ s) (axisInvPair_mem_set μ k₁ r)
          (axisInvPair_mem_set μ k₂ (2 * T₂ + 1 - s)) hne hopp.symm).symm
  have hagree : ∀ m : ℕ, s₂ (s₀ + m) = s₁ (r + m) ∧ t₂ (s₀ + m) = t₁ (r + m) := by
    intro m; induction m with
    | zero => exact ⟨hs₀_eq, hs₀_step⟩
    | succ m ih =>
      refine ⟨by rw [show s₀ + (m + 1) = (s₀ + m) + 1 by omega,
        show r + (m + 1) = (r + m) + 1 by omega]; exact congrArg₂ (· ·) ih.2 ih.1, ?_⟩
      have hstep1 := altStep_succ_ne hdisj1 (r + m)
      have hstep2 := altStep_succ_ne hdisj2 (s₀ + m)
      change t₂ (s₀ + m + 1) ≠ t₂ (s₀ + m) at hstep2; rw [ih.2] at hstep2
      exact (other_of_two_eq hbr (axisInvPair_mem_set μ k₁ (r + m))
        (axisInvPair_mem_set μ k₁ (r + m + 1))
        (axisInvPair_mem_set μ k₂ (s₀ + m + 1)) hstep1.symm hstep2.symm).symm
  have hmem1 : (.inr k₂ : V_pos ⊕ Fin (2 * w)) ∈ Set.range s₁ := by
    have hM := (hagree (s₀ * (2 * T₂ + 2) - s₀)).1
    rw [show s₀ + (s₀ * (2 * T₂ + 2) - s₀) = s₀ * (2 * T₂ + 2) by
      have := Nat.le_mul_of_pos_right s₀ (by omega : 0 < 2 * T₂ + 2); omega] at hM
    exact ⟨r + (s₀ * (2 * T₂ + 2) - s₀), hM.symm.trans (by
      exact altSeq_mul_period hf0_2 hf1_2 hx1_2 T₂ (altSeq_axisExitTime_fixed hsymm hμ k₂) s₀)⟩
  rcases (mem_range_altSeq_axis_iff hsymm hμ k₁ k₂).mp hmem1 with rfl | rfl <;>
    [exact hne1 rfl; exact hne2 rfl]

private lemma axisPartner_isNoncrossing [Finite V_pos] (hsymm : IsReflectiveSymmetric weight)
    (hEmb : HasUpperHalfPlaneEmbedding weight) {μ} (hμ : IsValidMatching weight μ) :
    (axisPartner hsymm hμ).val.IsNoncrossingMatching := by
  rw [Equiv.Perm.isNoncrossingMatching_iff]; intro a b hab hba hlt
  refine noncrossing_axis_walks hEmb (axisWalk hsymm hμ a) (axisWalk hsymm hμ b)
    (fun x hx y hy heq ↦ ?_) ⟨hab, hba, hlt⟩
  subst heq; exact Set.disjoint_left.mp (disjoint_range_altSeq hsymm hμ hab.ne' hba.ne)
    (mem_support_axisWalk_subset hsymm hμ a hx) (mem_support_axisWalk_subset hsymm hμ b hy)

private lemma parity_ne_of_noncrossing_perfectMatching {n : ℕ}
    (σ : TauCeti.PerfectMatching (Fin n)) (hnc : σ.val.IsNoncrossingMatching) (m : Fin n) :
    m.val % 2 ≠ (σ.val m).val % 2 := by
  wlog hlt : m < σ.val m generalizing m
  · have hlt' : σ.val m < σ.val (σ.val m) := by
      rw [σ.apply_apply]; exact (not_lt.mp hlt).lt_of_ne (σ.apply_ne m)
    have h := this (σ.val m) hlt'; rw [σ.apply_apply] at h; exact h.symm
  let S : Finset (Fin n) := Finset.univ.filter (fun x ↦ m < x ∧ x < σ.val m)
  have hmaps : ∀ x ∈ S, σ.val x ∈ S := fun x hx ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hnc.apply_mem_Ioo σ.prop.involutive hx.1 hx.2
  have heven : Even S.card := σ.prop.even_card_of_mapsTo hmaps
  have himg : S.image Fin.val = Finset.Ioo m.val (σ.val m).val := by
    ext k; simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Ioo, Fin.lt_def]
    exact ⟨fun ⟨x, ⟨h1, h2⟩, hx⟩ ↦ ⟨hx ▸ h1, hx ▸ h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨k, h2.trans (σ.val m).isLt⟩, ⟨h1, h2⟩, rfl⟩⟩
  have hcard : S.card = (σ.val m).val - m.val - 1 := by
    rw [← Finset.card_image_of_injective S Fin.val_injective, himg, Nat.card_Ioo]
  obtain ⟨r, hr⟩ := heven; have hm_lt : m.val < (σ.val m).val := hlt; omega

private lemma axisPartner_parity_ne [Finite V_pos] (hsymm : IsReflectiveSymmetric weight)
    (hEmb : HasUpperHalfPlaneEmbedding weight) {μ} (hμ : IsValidMatching weight μ)
    (m : Fin (2 * w)) : m.val % 2 ≠ ((axisPartner hsymm hμ).val m).val % 2 :=
  parity_ne_of_noncrossing_perfectMatching (axisPartner hsymm hμ)
    (axisPartner_isNoncrossing hsymm hEmb hμ) m

end AlternatingWalk

/-! ### 2. Path-Flipping Involution and Ciucu's Reduced Subgraph Theorems -/

section ReducedSubgraphTheorems

variable [CommRing R] {weight : EdgeWeight (V_pos ⊕ Fin (2 * w) ⊕ V_pos) R}

@[reducible] private def axisEven {w : ℕ} (k : Fin w) : Fin (2 * w) := ⟨2 * k.val, by omega⟩

private lemma axisEven_injective {w : ℕ} : Function.Injective (axisEven (w := w)) := by
  intro k₁ k₂ h; ext; have hv := congrArg Fin.val h; dsimp [axisEven] at hv; omega

private noncomputable def flipEquiv
    (μ : TauCeti.PerfectMatching (V_pos ⊕ Fin (2 * w) ⊕ V_pos)) (k₀ : Fin w) :
    (V_pos ⊕ Fin (2 * w) ⊕ V_pos) ≃ (V_pos ⊕ Fin (2 * w) ⊕ V_pos) := by
  classical
  let P₀ : Set (V_pos ⊕ Fin (2 * w)) := Set.range
    (altSeq (axisInvPair μ (axisEven k₀)).1 (axisInvPair μ (axisEven k₀)).2 (.inr (axisEven k₀)))
  let f : (V_pos ⊕ Fin (2 * w) ⊕ V_pos) → (V_pos ⊕ Fin (2 * w) ⊕ V_pos) :=
    fun x ↦ if projUpper x ∈ P₀ then reflectSymm x else x
  have hf_inv : Function.Involutive f := fun x ↦ by
    dsimp [f]; by_cases hx : projUpper x ∈ P₀ <;> split_ifs <;> simp_all
  exact ⟨f, f, hf_inv, hf_inv⟩

private lemma flipEquiv_of_mem
    (μ : TauCeti.PerfectMatching (V_pos ⊕ Fin (2 * w) ⊕ V_pos)) (k₀ : Fin w)
    {x : V_pos ⊕ Fin (2 * w) ⊕ V_pos}
    (hx : projUpper x ∈ Set.range (altSeq (axisInvPair μ (axisEven k₀)).1
      (axisInvPair μ (axisEven k₀)).2 (.inr (axisEven k₀)))) :
    flipEquiv μ k₀ x = reflectSymm x := by dsimp [flipEquiv]; split_ifs; rfl

private lemma flipEquiv_of_not_mem
    (μ : TauCeti.PerfectMatching (V_pos ⊕ Fin (2 * w) ⊕ V_pos)) (k₀ : Fin w)
    {x : V_pos ⊕ Fin (2 * w) ⊕ V_pos}
    (hx : projUpper x ∉ Set.range (altSeq (axisInvPair μ (axisEven k₀)).1
      (axisInvPair μ (axisEven k₀)).2 (.inr (axisEven k₀)))) :
    flipEquiv μ k₀ x = x := by dsimp [flipEquiv]; split_ifs; rfl

private lemma flipEquiv_symm
    (μ : TauCeti.PerfectMatching (V_pos ⊕ Fin (2 * w) ⊕ V_pos)) (k₀ : Fin w) :
    (flipEquiv μ k₀).symm = flipEquiv μ k₀ := rfl

private lemma flipEquiv_apply_apply
    (μ : TauCeti.PerfectMatching (V_pos ⊕ Fin (2 * w) ⊕ V_pos)) (k₀ : Fin w)
    (x : V_pos ⊕ Fin (2 * w) ⊕ V_pos) :
    flipEquiv μ k₀ (flipEquiv μ k₀ x) = x := (flipEquiv μ k₀).left_inv x

private lemma mem_P₀_iff_partner_mem_P₀ (hsymm : IsReflectiveSymmetric weight)
    {μ} (hμ : IsValidMatching weight μ) (k₀ : Fin w) (y : V_pos ⊕ Fin (2 * w) ⊕ V_pos) :
    let P₀ := Set.range (altSeq (axisInvPair μ (axisEven k₀)).1
      (axisInvPair μ (axisEven k₀)).2 (.inr (axisEven k₀)))
    projUpper (μ.val y) ∈ P₀ ↔ projUpper y ∈ P₀ := by
  intro P₀; obtain ⟨hf₀, hf₁, hx₁, hx₀, _⟩ := axisInvPair_spec hsymm hμ (axisEven k₀)
  set f₀ := (axisInvPair μ (axisEven k₀)).1; set f₁ := (axisInvPair μ (axisEven k₀)).2
  have hdisj : f₀ ≠ f₁ := fun h ↦ by
    change f₀ (.inr (axisEven k₀)) ≠ .inr (axisEven k₀) at hx₀; rw [h] at hx₀; exact hx₀ hx₁
  have hinv_mem (g : (V_pos ⊕ Fin (2 * w)) → (V_pos ⊕ Fin (2 * w)))
      (hg : g = f₀ ∨ g = f₁) (u : V_pos ⊕ Fin (2 * w)) : g u ∈ P₀ ↔ u ∈ P₀ := by
    suffices hfwd : ∀ u ∈ P₀, g u ∈ P₀ from ⟨fun hgu ↦ by
      rcases hg with rfl | rfl <;> [simpa only [hf₀ u] using hfwd (f₀ u) hgu;
        simpa only [hf₁ u] using hfwd (f₁ u) hgu], hfwd u⟩
    rintro _ ⟨n, rfl⟩; rcases eq_or_ne (altStep f₀ f₁ n) g with rfl | hne
    · exact ⟨n + 1, rfl⟩
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · rcases hg with rfl | rfl
        · exact False.elim (hne rfl)
        · exact ⟨0, hx₁.symm⟩
      · have hprev : altStep f₀ f₁ (n - 1) = g := by
          have hstep_ne := altStep_succ_ne hdisj (n - 1)
          rw [show (n - 1) + 1 = n by omega] at hstep_ne; exact other_of_two_eq hdisj
            (altStep_eq_or f₀ f₁ n) (altStep_eq_or f₀ f₁ (n - 1)) hg hstep_ne hne
        rw [← hprev, altSeq_pred hf₀ hf₁ (.inr (axisEven k₀)) hn]; exact ⟨n - 1, rfl⟩
  have hpair : ∀ g, g = blueFun μ ∨ g = redFun μ → g = f₀ ∨ g = f₁ := fun g hg ↦ by
    rcases hg with rfl | rfl <;> (dsimp [f₀, f₁, axisInvPair]; split_ifs <;> simp)
  rcases y with v | (k | v)
  · exact hinv_mem _ (hpair _ (.inl rfl)) (.inl v)
  · rcases hval : μ.val (.inr (.inl k)) with v | (k' | v)
    · have hblue : blueFun μ (.inr k) = .inl v := by simp [blueFun, hval]
      simpa [projUpper_axis, ← hblue] using hinv_mem _ (hpair _ (.inl rfl)) (.inr k)
    · exact False.elim (valid_axis_ne_axis hsymm hμ k k' hval)
    · have hred : redFun μ (.inr k) = .inl v := by simp [redFun, hval]
      simpa [projUpper_axis, ← hred] using hinv_mem _ (hpair _ (.inr rfl)) (.inr k)
  · exact hinv_mem _ (hpair _ (.inr rfl)) (.inl v)

private lemma weight_flipEquiv (hsymm : IsReflectiveSymmetric weight)
    {μ} (hμ : IsValidMatching weight μ) (k₀ : Fin w) (y : V_pos ⊕ Fin (2 * w) ⊕ V_pos) :
    weight.weight (flipEquiv μ k₀ y) (flipEquiv μ k₀ (μ.val y)) = weight.weight y (μ.val y) := by
  have hiff := mem_P₀_iff_partner_mem_P₀ hsymm hμ k₀ y
  by_cases h1 : projUpper y ∈ Set.range (altSeq (axisInvPair μ (axisEven k₀)).1
      (axisInvPair μ (axisEven k₀)).2 (.inr (axisEven k₀)))
  · rw [flipEquiv_of_mem μ k₀ h1, flipEquiv_of_mem μ k₀ (hiff.mpr h1), hsymm.symm_weight]
  · rw [flipEquiv_of_not_mem μ k₀ h1, flipEquiv_of_not_mem μ k₀ (fun h ↦ h1 (hiff.mp h))]

private noncomputable def flipMatching
    (μ : TauCeti.PerfectMatching (V_pos ⊕ Fin (2 * w) ⊕ V_pos)) (k₀ : Fin w) :
    TauCeti.PerfectMatching (V_pos ⊕ Fin (2 * w) ⊕ V_pos) := μ.congr (flipEquiv μ k₀)

private lemma flipMatching_val
    (μ : TauCeti.PerfectMatching (V_pos ⊕ Fin (2 * w) ⊕ V_pos)) (k₀ : Fin w)
    (x : V_pos ⊕ Fin (2 * w) ⊕ V_pos) :
    (flipMatching μ k₀).val x = flipEquiv μ k₀ (μ.val (flipEquiv μ k₀ x)) := by
  dsimp [flipMatching]; rw [TauCeti.PerfectMatching.congr_val_apply, flipEquiv_symm]

private lemma isValidMatching_flipMatching (hsymm : IsReflectiveSymmetric weight)
    {μ} (hμ : IsValidMatching weight μ) (k₀ : Fin w) :
    IsValidMatching weight (flipMatching μ k₀) := fun x ↦ by
  have h1 := weight_flipEquiv hsymm hμ k₀ (flipEquiv μ k₀ x)
  rw [flipEquiv_apply_apply, ← flipMatching_val] at h1; rw [h1]; exact hμ (flipEquiv μ k₀ x)

private lemma flipEquiv_flipMatching (hsymm : IsReflectiveSymmetric weight)
    {μ} (hμ : IsValidMatching weight μ) (k₀ : Fin w) :
    flipEquiv (flipMatching μ k₀) k₀ = flipEquiv μ k₀ := by
  let μ' := flipMatching μ k₀
  let seq := fun ν : TauCeti.PerfectMatching (V_pos ⊕ Fin (2 * w) ⊕ V_pos) ↦
    altSeq (axisInvPair ν (axisEven k₀)).1 (axisInvPair ν (axisEven k₀)).2 (.inr (axisEven k₀))
  let P₀ := Set.range (seq μ)
  have hmem_P₀ : ∀ u ∈ P₀, blueFun μ' u = redFun μ u ∧ redFun μ' u = blueFun μ u := fun u hu ↦ by
    have hiff_y (y) (hy : projUpper y ∈ P₀) : μ'.val y = reflectSymm (μ.val (reflectSymm y)) := by
      dsimp [μ']; rw [flipMatching_val, flipEquiv_of_mem μ k₀ hy,
        flipEquiv_of_mem μ k₀ ((mem_P₀_iff_partner_mem_P₀ hsymm hμ k₀ (reflectSymm y)).mpr
          (by rw [projUpper_reflectSymm]; exact hy))]
    rcases u with v | k
    · exact ⟨by dsimp [blueFun, redFun]; rw [hiff_y (.inl v) hu, reflectSymm_inl,
          projUpper_reflectSymm],
        by dsimp [blueFun, redFun]; rw [hiff_y (.inr (.inr v)) hu, reflectSymm_inr,
          projUpper_reflectSymm]⟩
    · have hval := hiff_y (.inr (.inl k)) hu; rw [reflectSymm_axis] at hval
      rcases h : μ.val (.inr (.inl k)) with v | (k' | v)
      · rw [h, reflectSymm_inl] at hval; simp [blueFun, redFun, h, hval]
      · exact False.elim (valid_axis_ne_axis hsymm hμ k k' h)
      · rw [h, reflectSymm_inr] at hval; simp [blueFun, redFun, h, hval]
  have hseq_eq : ∀ n : ℕ, seq μ' n = seq μ n := by
    intro n; obtain ⟨_, hx_r⟩ := hmem_P₀ (.inr (axisEven k₀)) ⟨0, rfl⟩
    induction n with
    | zero => rfl
    | succ n ih =>
      dsimp [seq] at ih ⊢; rw [altSeq, altSeq, ih]
      obtain ⟨hu_b, hu_r⟩ := hmem_P₀ (seq μ n) ⟨n, rfl⟩
      dsimp [seq] at hu_b hu_r; dsimp [altStep]
      rcases axis_fixed_dichotomy hsymm hμ (axisEven k₀) with ⟨hr, hb⟩ | ⟨hb, hr⟩
      · simp only [axisInvPair_of_red_eq μ _ hr,
          axisInvPair_of_red_ne μ' _ (by rw [hx_r]; exact hb)] at hu_b hu_r ⊢
        split_ifs <;> [exact hu_r; exact hu_b]
      · simp only [axisInvPair_of_red_ne μ _ hr,
          axisInvPair_of_red_eq μ' _ (by rw [hx_r, hb])] at hu_b hu_r ⊢
        split_ifs <;> [exact hu_b; exact hu_r]
  have hP_eq : Set.range (seq μ') = P₀ :=
    Set.ext fun u ↦ exists_congr fun n ↦ by rw [hseq_eq n]
  ext x; by_cases hx : projUpper x ∈ P₀
  · rw [flipEquiv_of_mem μ' k₀ (hP_eq ▸ hx), flipEquiv_of_mem μ k₀ hx]
  · rw [flipEquiv_of_not_mem μ' k₀ (hP_eq ▸ hx), flipEquiv_of_not_mem μ k₀ hx]

private lemma flipMatching_involutive (hsymm : IsReflectiveSymmetric weight)
    {μ} (hμ : IsValidMatching weight μ) (k₀ : Fin w) :
    flipMatching (flipMatching μ k₀) k₀ = μ := by
  change (flipMatching μ k₀).congr (flipEquiv (flipMatching μ k₀) k₀) = μ
  rw [flipEquiv_flipMatching hsymm hμ k₀, flipMatching, TauCeti.PerfectMatching.congr_trans,
    (Equiv.ext fun x ↦ (flipEquiv μ k₀).left_inv x :
      (flipEquiv μ k₀).trans (flipEquiv μ k₀) = Equiv.refl _), TauCeti.PerfectMatching.congr_refl]

private lemma matchingWeight_flipMatching [Fintype V_pos] [DecidableEq V_pos]
    (hsymm : IsReflectiveSymmetric weight) {μ} (hμ : IsValidMatching weight μ) (k₀ : Fin w) :
    weight.matchingWeight (flipMatching μ k₀) = weight.matchingWeight μ := by
  rw [EdgeWeight.matchingWeight_def, EdgeWeight.matchingWeight_def]
  set e := flipEquiv μ k₀; have hinv : ∀ z, e (e z) = z := fun z ↦ e.left_inv z
  have hfinset : (flipMatching μ k₀).edgeFinset = μ.edgeFinset.map e.toEmbedding.sym2Map := by
    ext x; induction x using Sym2.ind with
    | _ u v =>
      simp only [TauCeti.PerfectMatching.mem_edgeFinset_iff, Finset.mem_map]; constructor
      · rintro ⟨y, hy⟩; refine ⟨s(e y, μ.val (e y)), ⟨e y, rfl⟩, ?_⟩
        rw [Function.Embedding.sym2Map_apply, Equiv.coe_toEmbedding, Sym2.map_mk, hinv]
        simpa [flipMatching, flipEquiv_symm] using hy
      · rintro ⟨z, ⟨x, rfl⟩, hz⟩; refine ⟨e x, ?_⟩
        rw [Function.Embedding.sym2Map_apply, Equiv.coe_toEmbedding, Sym2.map_mk] at hz
        rw [flipMatching_val, hinv]; exact hz
  change ∏ x ∈ (flipMatching μ k₀).edgeFinset, weight.evalSym2 x =
    ∏ x ∈ μ.edgeFinset, weight.evalSym2 x
  rw [hfinset, Finset.prod_map]; refine Finset.prod_congr rfl fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := (μ.mem_edgeFinset_iff x).mp hx
  simpa using weight_flipEquiv hsymm hμ k₀ y

private def signOfMatching
    (μ : TauCeti.PerfectMatching (V_pos ⊕ Fin (2 * w) ⊕ V_pos)) : Fin w → Bool :=
  fun k ↦ (μ.val (.inr (.inl (axisEven k)))).isLeft

private lemma signOfMatching_flipMatching [Finite V_pos]
    (hsymm : IsReflectiveSymmetric weight) (hEmb : HasUpperHalfPlaneEmbedding weight)
    {μ} (hμ : IsValidMatching weight μ) (k₀ : Fin w) : signOfMatching (flipMatching μ k₀) =
      Function.update (signOfMatching μ) k₀ (!(signOfMatching μ k₀)) := by
  ext k; dsimp [signOfMatching]; rw [flipMatching_val]
  set P₀ := Set.range (altSeq (axisInvPair μ (axisEven k₀)).1
    (axisInvPair μ (axisEven k₀)).2 (.inr (axisEven k₀)))
  by_cases hk : k = k₀
  · subst hk; rw [Function.update_self]
    have hmem₀ : projUpper (.inr (.inl (axisEven k))) ∈ P₀ := ⟨0, rfl⟩
    have hmem₁ := (mem_P₀_iff_partner_mem_P₀ hsymm hμ k (.inr (.inl (axisEven k)))).mpr hmem₀
    rw [flipEquiv_of_mem μ k hmem₀, reflectSymm_axis, flipEquiv_of_mem μ k hmem₁]
    rcases h : μ.val (.inr (.inl (axisEven k))) with v | (m' | v) <;>
      [simp; exact False.elim (valid_axis_ne_axis hsymm hμ (axisEven k) m' h); simp]
  · rw [Function.update_of_ne hk]
    have hnot₀ : projUpper (.inr (.inl (axisEven k))) ∉ P₀ := by
      intro hmem; rw [projUpper_axis] at hmem
      rcases (mem_range_altSeq_axis_iff hsymm hμ (axisEven k₀) (axisEven k)).mp hmem with h | h
      · exact hk (axisEven_injective h)
      · have hpar := axisPartner_parity_ne hsymm hEmb hμ (axisEven k₀)
        rw [← h] at hpar; simp at hpar
    have hnot₁ : projUpper (μ.val (.inr (.inl (axisEven k)))) ∉ P₀ := fun hmem ↦
      hnot₀ ((mem_P₀_iff_partner_mem_P₀ hsymm hμ k₀ (.inr (.inl (axisEven k)))).mp hmem)
    rw [flipEquiv_of_not_mem μ k₀ hnot₀, flipEquiv_of_not_mem μ k₀ hnot₁]; rfl

private lemma reducedEdgeWeight_matchingWeight_eq_zero_of_not_valid
    [Fintype V_pos] [DecidableEq V_pos]
    (weight : EdgeWeight (V_pos ⊕ Fin (2 * w) ⊕ V_pos) R) (ε : Fin w → Bool)
    (μ : TauCeti.PerfectMatching (V_pos ⊕ Fin (2 * w) ⊕ V_pos))
    (hnot : ¬ IsValidMatching weight μ) : (reducedEdgeWeight weight ε).matchingWeight μ = 0 := by
  dsimp [IsValidMatching] at hnot; push Not at hnot; obtain ⟨u, hu⟩ := hnot
  refine Finset.prod_eq_zero (μ.self_mem_edgeFinset u) ?_
  rw [EdgeWeight.evalSym2_mk, reducedEdgeWeight_weight]
  split_ifs <;> [exact hu; rfl]

private lemma keepReducedEdge_axis_of_sign
    (hsymm : IsReflectiveSymmetric weight) (ε : Fin w → Bool)
    {μ} (hμ : IsValidMatching weight μ) (hsign : signOfMatching μ = ε) (m : Fin (2 * w))
    (y : V_pos ⊕ Fin (2 * w) ⊕ V_pos) (hy : μ.val (.inr (.inl m)) = y) :
    keepReducedEdge ε (.inr (.inl m)) y = true := by
  rcases Nat.even_or_odd m.val with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hkw : k < w := by omega
    rw [(Fin.ext (by dsimp [axisEven]; omega) : m = axisEven ⟨k, hkw⟩)] at hy ⊢
    have hk_sign : (μ.val (.inr (.inl (axisEven ⟨k, hkw⟩)))).isLeft = ε ⟨k, hkw⟩ :=
      congrFun hsign ⟨k, hkw⟩
    rcases y with v | (m' | v)
    · rw [keepReducedEdge_even_inl, (by simpa [hy] using hk_sign.symm : ε ⟨k, hkw⟩ = true)]
    · exact False.elim (valid_axis_ne_axis hsymm hμ (axisEven ⟨k, hkw⟩) m' hy)
    · rw [keepReducedEdge_even_inr, (by simpa [hy] using hk_sign.symm : ε ⟨k, hkw⟩ = false)]; rfl
  · have hkw : k < w := by omega
    rw [(Fin.ext hk : m = ⟨2 * k + 1, by omega⟩)]; rcases y with v | (m' | v)
    · exact keepReducedEdge_odd_inl ε ⟨k, hkw⟩ v
    · rfl
    · exact keepReducedEdge_odd_inr ε ⟨k, hkw⟩ v

private lemma reducedEdgeWeight_matchingWeight_of_valid [Fintype V_pos] [DecidableEq V_pos]
    (hsymm : IsReflectiveSymmetric weight) (ε : Fin w → Bool) {μ} (hμ : IsValidMatching weight μ) :
    (reducedEdgeWeight weight ε).matchingWeight μ =
      if signOfMatching μ = ε then weight.matchingWeight μ else 0 := by
  classical
  split_ifs with hsign
  · have hkeep : ∀ u, keepReducedEdge ε u (μ.val u) = true := fun u ↦ by
      rcases u with v | (m | v)
      · rcases hval : μ.val (.inl v) with _ | m' | _ <;>
          [rfl; exact (keepReducedEdge_symm _ _ _).trans (keepReducedEdge_axis_of_sign hsymm ε
            hμ hsign m' (.inl v) (μ.apply_eq_of_apply_eq hval)); rfl]
      · exact keepReducedEdge_axis_of_sign hsymm ε hμ hsign m _ rfl
      · rcases hval : μ.val (.inr (.inr v)) with _ | m' | _ <;>
          [rfl; exact (keepReducedEdge_symm _ _ _).trans (keepReducedEdge_axis_of_sign hsymm ε
            hμ hsign m' (.inr (.inr v)) (μ.apply_eq_of_apply_eq hval)); rfl]
    rw [EdgeWeight.matchingWeight_def, EdgeWeight.matchingWeight_def]
    refine Finset.prod_congr rfl fun e he ↦ ?_; obtain ⟨u, rfl⟩ := (μ.mem_edgeFinset_iff e).mp he
    rw [EdgeWeight.evalSym2_mk, EdgeWeight.evalSym2_mk, reducedEdgeWeight_weight, hkeep u]; rfl
  · obtain ⟨k, hk⟩ : ∃ k : Fin w, signOfMatching μ k ≠ ε k := by
      by_contra! hall; exact hsign (funext hall)
    refine Finset.prod_eq_zero (μ.self_mem_edgeFinset (.inr (.inl (axisEven k)))) ?_
    rw [EdgeWeight.evalSym2_mk, reducedEdgeWeight_weight]
    dsimp [signOfMatching] at hk
    rcases hval : μ.val (.inr (.inl (axisEven k))) with v | (m' | v)
    · rw [keepReducedEdge_even_inl, (by
        rw [hval, Sum.isLeft_inl] at hk; cases h : ε k <;> simp_all : ε k = false)]; rfl
    · exact False.elim (valid_axis_ne_axis hsymm hμ (axisEven k) m' hval)
    · rw [keepReducedEdge_even_inr, (by
        rw [hval, Sum.isLeft_inr] at hk; cases h : ε k <;> simp_all : ε k = true)]; rfl

private lemma matchingGenFun_reducedSubgraph_eq_filtered [Fintype V_pos] [DecidableEq V_pos]
    (hsymm : IsReflectiveSymmetric weight) (ε : Fin w → Bool)
    [DecidablePred (fun μ : TauCeti.PerfectMatching (V_pos ⊕ Fin (2 * w) ⊕ V_pos) ↦
      IsValidMatching weight μ ∧ signOfMatching μ = ε)] :
    (reducedEdgeWeight weight ε).matchingGenFun = ∑ μ ∈ Finset.univ.filter
          (fun μ : TauCeti.PerfectMatching (V_pos ⊕ Fin (2 * w) ⊕ V_pos) ↦
            IsValidMatching weight μ ∧ signOfMatching μ = ε), weight.matchingWeight μ := by
  classical
  rw [EdgeWeight.matchingGenFun_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (IsValidMatching weight), Finset.sum_eq_zero (fun μ hμ ↦
      reducedEdgeWeight_matchingWeight_eq_zero_of_not_valid weight ε μ
        (Finset.mem_filter.mp hμ).2), add_zero, Finset.sum_congr rfl (fun μ hμ ↦
      reducedEdgeWeight_matchingWeight_of_valid hsymm ε (Finset.mem_filter.mp hμ).2)]
  symm; rw [Finset.sum_filter, Finset.sum_filter]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
  by_cases hv : IsValidMatching weight μ <;> by_cases hs : signOfMatching μ = ε <;> simp [hv, hs]

private lemma matchingGenFun_reducedSubgraph_flip [Fintype V_pos] [DecidableEq V_pos]
    (hsymm : IsReflectiveSymmetric weight)
    (hEmb : HasUpperHalfPlaneEmbedding weight) (ε : Fin w → Bool) (k₀ : Fin w) :
    (reducedEdgeWeight weight (Function.update ε k₀ (!(ε k₀)))).matchingGenFun =
      (reducedEdgeWeight weight ε).matchingGenFun := by
  classical
  rw [matchingGenFun_reducedSubgraph_eq_filtered hsymm,
    matchingGenFun_reducedSubgraph_eq_filtered hsymm]
  refine Finset.sum_bij' (fun μ _ ↦ flipMatching μ k₀) (fun μ _ ↦ flipMatching μ k₀)
    (fun μ hμ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      isValidMatching_flipMatching hsymm (Finset.mem_filter.mp hμ).2.1 k₀, by
        rw [signOfMatching_flipMatching hsymm hEmb (Finset.mem_filter.mp hμ).2.1 k₀,
          (Finset.mem_filter.mp hμ).2.2]
        funext k; by_cases hk : k = k₀ <;> simp [hk]⟩)
    (fun μ hμ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      isValidMatching_flipMatching hsymm (Finset.mem_filter.mp hμ).2.1 k₀, by
        rw [signOfMatching_flipMatching hsymm hEmb (Finset.mem_filter.mp hμ).2.1 k₀,
          (Finset.mem_filter.mp hμ).2.2]⟩)
    (fun μ hμ ↦ flipMatching_involutive hsymm (Finset.mem_filter.mp hμ).2.1 k₀)
    (fun μ hμ ↦ flipMatching_involutive hsymm (Finset.mem_filter.mp hμ).2.1 k₀)
    (fun μ hμ ↦ (matchingWeight_flipMatching hsymm (Finset.mem_filter.mp hμ).2.1 k₀).symm)

namespace EdgeWeight

/-- **Ciucu's Reflective Symmetry Factorization Lemma (Reduced-Subgraph Equinumerosity)**:
under reflective symmetry `IsReflectiveSymmetric weight` and an upper-half-plane planar embedding
`HasUpperHalfPlaneEmbedding weight`, all `2 ^ w` reduced subgraphs `reducedEdgeWeight weight ε`
have identical matching generating functions. -/
theorem matchingGenFun_reducedSubgraph_eq [Fintype V_pos] [DecidableEq V_pos]
    (weight : EdgeWeight (V_pos ⊕ Fin (2 * w) ⊕ V_pos) R) (hsymm : IsReflectiveSymmetric weight)
    (hEmb : HasUpperHalfPlaneEmbedding weight) (ε₁ ε₂ : Fin w → Bool) :
    (reducedEdgeWeight weight ε₁).matchingGenFun =
      (reducedEdgeWeight weight ε₂).matchingGenFun := by
  classical
  suffices h : ∀ d : ℕ, ∀ ε : Fin w → Bool,
      (Finset.univ.filter (fun k : Fin w ↦ ε k ≠ ε₂ k)).card = d →
      (reducedEdgeWeight weight ε).matchingGenFun =
        (reducedEdgeWeight weight ε₂).matchingGenFun from h _ ε₁ rfl
  intro d; induction d with
  | zero =>
    intro ε hd; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hd
    rw [(funext fun k ↦ by by_contra hne; exact hd (Finset.mem_univ k) hne : ε = ε₂)]
  | succ d ih =>
    intro ε hd
    obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp (by omega :
      0 < (Finset.univ.filter (fun k : Fin w ↦ ε k ≠ ε₂ k)).card)
    have hk₀_ne : ε k₀ ≠ ε₂ k₀ := (Finset.mem_filter.mp hk₀).2
    let ε' := Function.update ε k₀ (!(ε k₀))
    have hsub : Finset.univ.filter (fun k : Fin w ↦ ε' k ≠ ε₂ k) =
        (Finset.univ.filter (fun k : Fin w ↦ ε k ≠ ε₂ k)).erase k₀ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
      by_cases hk : k = k₀
      · subst hk; dsimp [ε']; rw [Function.update_self]
        cases h1 : ε k <;> cases h2 : ε₂ k <;> simp_all
      · dsimp [ε']; rw [Function.update_of_ne hk]; exact ⟨fun h ↦ ⟨hk, h⟩, fun h ↦ h.2⟩
    rw [← matchingGenFun_reducedSubgraph_flip hsymm hEmb ε k₀]
    exact ih ε' (by rw [hsub, Finset.card_erase_of_mem hk₀, hd]; omega)

/-- **Ciucu's Reflective Symmetry Factorization Lemma**:
under reflective symmetry `IsReflectiveSymmetric weight` and an upper-half-plane planar embedding
`HasUpperHalfPlaneEmbedding weight`, for any sign choice `ε : Fin w → Bool`,
`weight.matchingGenFun = 2 ^ w * (reducedEdgeWeight weight ε).matchingGenFun`. -/
theorem matchingGenFun_eq_two_pow_mul_reducedSubgraph [Fintype V_pos] [DecidableEq V_pos]
    (weight : EdgeWeight (V_pos ⊕ Fin (2 * w) ⊕ V_pos) R) (hsymm : IsReflectiveSymmetric weight)
    (hEmb : HasUpperHalfPlaneEmbedding weight) (ε : Fin w → Bool) :
    weight.matchingGenFun = 2 ^ w * (reducedEdgeWeight weight ε).matchingGenFun := by
  classical
  have hzero : ∑ μ ∈ Finset.univ.filter (fun μ ↦ ¬ IsValidMatching weight μ),
      weight.matchingWeight μ = 0 := by
    refine Finset.sum_eq_zero fun μ hμ ↦ ?_
    have hnot := (Finset.mem_filter.mp hμ).2
    dsimp [IsValidMatching] at hnot; push Not at hnot; obtain ⟨u, hu⟩ := hnot
    exact Finset.prod_eq_zero (μ.self_mem_edgeFinset u) (by simp [hu])
  have hpart : weight.matchingGenFun =
      ∑ ε' : Fin w → Bool, (reducedEdgeWeight weight ε').matchingGenFun := by
    rw [matchingGenFun_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (IsValidMatching weight), hzero, add_zero]
    have hrhs : (∑ ε' : Fin w → Bool, (reducedEdgeWeight weight ε').matchingGenFun) =
        ∑ ε' : Fin w → Bool, ∑ μ ∈ Finset.univ.filter (IsValidMatching weight),
          if signOfMatching μ = ε' then weight.matchingWeight μ else 0 := by
      refine Finset.sum_congr rfl fun ε' _ ↦ ?_
      rw [matchingGenFun_reducedSubgraph_eq_filtered hsymm ε', Finset.sum_filter,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      by_cases hv : IsValidMatching weight μ <;>
        by_cases hs : signOfMatching μ = ε' <;> simp [hv, hs]
    rw [hrhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp [Finset.sum_ite_eq]
  rw [hpart, Finset.sum_congr rfl (fun ε' _ ↦
    matchingGenFun_reducedSubgraph_eq weight hsymm hEmb ε' ε), Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]

end EdgeWeight

export EdgeWeight (matchingGenFun_reducedSubgraph_eq matchingGenFun_eq_two_pow_mul_reducedSubgraph)

end ReducedSubgraphTheorems

end GeneralTheory

section BenchmarkWitness

/-- Edge weight of the symmetric 4-cycle `C₄` on `Unit ⊕ Fin 2 ⊕ Unit` (`w = 1`, `R = ℤ`),
with unit-weight edges connecting `Sum.inl ()` and `Sum.inr (Sum.inr ())` to both axis
vertices `Sum.inr (Sum.inl 0)` and `Sum.inr (Sum.inl 1)`. -/
def cycle4Weight : EdgeWeight (Unit ⊕ Fin 2 ⊕ Unit) ℤ where
  weight
    | .inl _, .inr (.inl _) => 1 | .inr (.inl _), .inl _ => 1
    | .inr (.inr _), .inr (.inl _) => 1 | .inr (.inl _), .inr (.inr _) => 1 | _, _ => 0
  symm u v := by rcases u with ⟨⟩ | (k | ⟨⟩) <;> rcases v with ⟨⟩ | (k' | ⟨⟩) <;> rfl
  diag u := by rcases u with ⟨⟩ | (k | ⟨⟩) <;> rfl

private lemma cycle4Weight_symm : IsReflectiveSymmetric (V_pos := Unit) (w := 1) cycle4Weight where
  symm_weight u v := by rcases u with ⟨⟩ | (k | ⟨⟩) <;> rcases v with ⟨⟩ | (k' | ⟨⟩) <;> rfl
  axis_zero _ _ := rfl
  cross_zero _ _ _ := rfl

private noncomputable def cycle4Pos : (Unit ⊕ Fin 2) ↪ EuclideanSpace ℝ (Fin 2) where
  toFun | .inl _ => !₂[0, 1] | .inr 0 => !₂[0, 0] | .inr 1 => !₂[1, 0]
  inj' u v h := by
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p.ofLp 0) h
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p.ofLp 1) h
    rcases u with ⟨⟩ | k <;> rcases v with ⟨⟩ | k'
    · rfl
    · fin_cases k' <;> dsimp at h1 <;> norm_num at h1
    · fin_cases k <;> dsimp at h1 <;> norm_num at h1
    · fin_cases k <;> fin_cases k' <;> dsimp at h0 <;> first | rfl | norm_num at h0

private lemma cycle4Weight_upper_edge_mem {u v : Unit ⊕ Fin 2}
    (h : cycle4Weight.weight (upperEmbed (V_pos := Unit) (w := 1) u)
      (upperEmbed (V_pos := Unit) (w := 1) v) ≠ 0) : u = .inl () ∨ v = .inl () := by
  rcases u with ⟨⟩ | a <;> rcases v with ⟨⟩ | b <;>
    first | exact Or.inl rfl | exact Or.inr rfl | exact False.elim (h rfl)

private lemma cycle4Weight_upper_edge_cases {u v : Unit ⊕ Fin 2}
    (h : cycle4Weight.weight (upperEmbed (V_pos := Unit) (w := 1) u)
      (upperEmbed (V_pos := Unit) (w := 1) v) ≠ 0) :
    (u = .inl () ∧ (v = .inr 0 ∨ v = .inr 1)) ∨ ((u = .inr 0 ∨ u = .inr 1) ∧ v = .inl ()) := by
  rcases u with ⟨⟩ | a <;> rcases v with ⟨⟩ | b
  · exact False.elim (h rfl)
  · fin_cases b <;> exact Or.inl ⟨rfl, by simp⟩
  · fin_cases a <;> exact Or.inr ⟨by simp, rfl⟩
  · exact False.elim (h rfl)

private lemma cycle4Weight_upperEmb :
    HasUpperHalfPlaneEmbedding (V_pos := Unit) (w := 1) cycle4Weight := by
  refine hasUpperHalfPlaneEmbedding_of_segments (V_pos := Unit) (w := 1)
    cycle4Weight (fun _ _ ↦ rfl) cycle4Pos (fun k ↦ by fin_cases k <;> rfl)
    (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) |
      (change (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)).ofLp 0 <
        (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)).ofLp 0; norm_num))
    (fun ⟨⟩ ↦ by change (0 : ℝ) < (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)).ofLp 1; norm_num)
    (fun u v z huv hzu hzv ↦ ?_) (fun u₁ v₁ u₂ v₂ h1 h2 h11 h12 h21 h22 ↦ ?_)
  · have hpos0 : cycle4Pos (.inr 0) = !₂[0, 0] := rfl
    have hpos1 : cycle4Pos (.inr 1) = !₂[1, 0] := rfl
    have hposL : cycle4Pos (.inl ()) = !₂[0, 1] := rfl
    apply not_mem_segment_of_orient2d_ne_zero; rcases z with ⟨⟩ | kz
    · rcases cycle4Weight_upper_edge_cases huv with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩ <;>
        [exact absurd rfl hzu; exact absurd rfl hzu; exact absurd rfl hzv; exact absurd rfl hzv]
    · fin_cases kz <;> dsimp at * <;>
        rcases cycle4Weight_upper_edge_cases huv with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩ <;>
        (try exact absurd rfl hzu) <;> (try exact absurd rfl hzv) <;>
        (rw [PaperLib.SimpleGraph.orient2d_def, hpos0, hpos1, hposL]; norm_num)
  · rcases cycle4Weight_upper_edge_mem h1 with rfl | rfl <;>
      rcases cycle4Weight_upper_edge_mem h2 with rfl | rfl <;>
      [exact False.elim (h11 rfl); exact False.elim (h12 rfl);
       exact False.elim (h21 rfl); exact False.elim (h22 rfl)]

/-- Non-vacuity benchmark on the 4-cycle `C₄` (`V_pos = Unit`, `w = 1`, `R = ℤ`):
`IsReflectiveSymmetric` and `HasUpperHalfPlaneEmbedding` hold jointly and yield
`2 = 2 ^ 1 * 1` via `matchingGenFun_eq_two_pow_mul_reducedSubgraph`. -/
theorem reflectiveSymm_cycle4_witness : cycle4Weight.matchingGenFun =
      2 ^ 1 * (reducedEdgeWeight (V_pos := Unit) (w := 1)
        cycle4Weight (fun _ : Fin 1 ↦ true)).matchingGenFun :=
  matchingGenFun_eq_two_pow_mul_reducedSubgraph (V_pos := Unit) (w := 1)
    cycle4Weight cycle4Weight_symm cycle4Weight_upperEmb (fun _ ↦ true)

end BenchmarkWitness

end WeightedGraph

end
