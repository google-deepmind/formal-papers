/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.GlauberGridTowerChain

/-!
# Drift of the Coupled Chain with Tower Moves

[GMP2004, Section 6.A]: running two copies of the chain
`ProbabilityTheory.auxMatrix` with a common seed from two colorings that differ at a single cell
does not increase their expected distance in `ProbabilityTheory.glauberGraph`.

## Main definitions

- `ProbabilityTheory.coupledExcess`: excess over the distance $1$ of two coupled threshold moves.
- `ProbabilityTheory.auxExcess`: coupled excess of one proposal for two copies of the chain,
  measured in `ProbabilityTheory.glauberGraph`.

## Main results

- `ProbabilityTheory.sum_dist_threshold_le`: two coupled threshold moves change the distance by at
  most `ProbabilityTheory.coupledExcess`.
- `ProbabilityTheory.IsTower.color_succ_sub`: colors along a tower change by a constant step.
- `ProbabilityTheory.IsTowerAt.transfer`: a tower in one of two colorings that differ at one cell
  $v$, starting away from $v$ and its neighbors, is a tower of the other coloring, or one of the
  two towers ends at a neighbor of $v$ and the other one continues to $v$.

## References

- [GMP2004] L. A. Goldberg, R. Martin, M. Paterson, *Random sampling of 3-colourings in
  $\mathbb{Z}^2$*, Random Structures Algorithms **24** (2004), no. 3, 279–302,
  DOI `10.1002/rsa.20002`.
-/

public section

open scoped BigOperators
open Finset Combinatorics.Grid

namespace ProbabilityTheory

variable {m n : ℕ}

/-! ### 1. Coupled threshold moves -/

section Threshold

/-- Excess over the distance $1$ of two coupled threshold moves out of a common denominator: the
moves to $r_1$ and $r_2$ have acceptance thresholds $a_1$ and $a_2$; both are made below
$\min(a_1, a_2)$, only one of them between $\min(a_1, a_2)$ and $\max(a_1, a_2)$. Here $d_{12}$ is
the distance between the results and $d_i$ the length of move $i$. -/
@[expose] def coupledExcess (a₁ a₂ d₁₂ d₁ d₂ : ℕ) : ℤ :=
  (min a₁ a₂ : ℕ) * ((d₁₂ : ℤ) - 1) + ((a₁ : ℤ) - min a₁ a₂) * d₁ + ((a₂ : ℤ) - min a₁ a₂) * d₂

/-- Definitional unfolding of `ProbabilityTheory.coupledExcess`. -/
lemma coupledExcess_def (a₁ a₂ d₁₂ d₁ d₂ : ℕ) :
    coupledExcess a₁ a₂ d₁₂ d₁ d₂ =
      (min a₁ a₂ : ℕ) * ((d₁₂ : ℤ) - 1) + ((a₁ : ℤ) - min a₁ a₂) * d₁ +
        ((a₂ : ℤ) - min a₁ a₂) * d₂ := rfl

/-- `ProbabilityTheory.coupledExcess` is symmetric in the two moves. -/
lemma coupledExcess_comm (a₁ a₂ d₁₂ d₁ d₂ : ℕ) :
    coupledExcess a₁ a₂ d₁₂ d₁ d₂ = coupledExcess a₂ a₁ d₁₂ d₂ d₁ := by
  simp only [coupledExcess_def, min_comm a₁ a₂]
  ring

/-- Equal thresholds and results at distance at most $1$ give no excess. -/
lemma coupledExcess_self_nonpos {a d₁₂ d₁ d₂ : ℕ} (h : d₁₂ ≤ 1) :
    coupledExcess a a d₁₂ d₁ d₂ ≤ 0 := by
  simp only [coupledExcess_def, min_self, sub_self, zero_mul, add_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)

/-- The number of $u < N$ below a threshold $a \le N$ is $a$. -/
private lemma sum_fin_ite_lt {N a : ℕ} (ha : a ≤ N) :
    (∑ u : Fin N, (if (u : ℕ) < a then (1 : ℤ) else 0)) = a := by
  rw [sum_boole, Fin.card_filter_val_lt, min_eq_right ha]

/-- **Coupled threshold moves.** Two moves to $r_1$ and $r_2$, made when a common uniform
$u < N$ is below $a_1$ and $a_2$ respectively, from states $s_1$ and $s_2$ at distance $1$ in a
connected graph, end at total distance at most $N$ plus `ProbabilityTheory.coupledExcess`. -/
theorem sum_dist_threshold_le {S : Type*} {G : SimpleGraph S} (hG : G.Connected)
    {s₁ s₂ r₁ r₂ : S} (h₁₂ : G.dist s₁ s₂ = 1) {N a₁ a₂ : ℕ} (ha₁ : a₁ ≤ N) (ha₂ : a₂ ≤ N) :
    (∑ u : Fin N, (G.dist (if (u : ℕ) < a₁ then r₁ else s₁)
      (if (u : ℕ) < a₂ then r₂ else s₂) : ℤ)) ≤
      N + coupledExcess a₁ a₂ (G.dist r₁ r₂) (G.dist s₁ r₁) (G.dist s₂ r₂) := by
  have t₁ : G.dist r₁ s₂ ≤ G.dist s₁ r₁ + 1 := by
    have := hG.dist_triangle (u := r₁) (v := s₁) (w := s₂)
    have e := G.dist_comm (u := r₁) (v := s₁)
    omega
  have t₂ : G.dist s₁ r₂ ≤ 1 + G.dist s₂ r₂ := by
    have := hG.dist_triangle (u := s₁) (v := s₂) (w := r₂)
    omega
  set I : ℕ → Fin N → ℤ := fun a u ↦ if (u : ℕ) < a then 1 else 0 with hI
  have hpt : ∀ u : Fin N, (G.dist (if (u : ℕ) < a₁ then r₁ else s₁)
      (if (u : ℕ) < a₂ then r₂ else s₂) : ℤ) ≤
      1 + I (min a₁ a₂) u * ((G.dist r₁ r₂ : ℤ) - 1) + (I a₁ u - I (min a₁ a₂) u) * G.dist s₁ r₁ +
        (I a₂ u - I (min a₁ a₂) u) * G.dist s₂ r₂ := fun u ↦ by
    simp only [hI, lt_min_iff]
    split_ifs <;> omega
  calc (∑ u : Fin N, (G.dist (if (u : ℕ) < a₁ then r₁ else s₁)
        (if (u : ℕ) < a₂ then r₂ else s₂) : ℤ))
      ≤ ∑ u : Fin N, (1 + I (min a₁ a₂) u * ((G.dist r₁ r₂ : ℤ) - 1) +
          (I a₁ u - I (min a₁ a₂) u) * G.dist s₁ r₁ +
          (I a₂ u - I (min a₁ a₂) u) * G.dist s₂ r₂) := sum_le_sum fun u _ ↦ hpt u
    _ = N + coupledExcess a₁ a₂ (G.dist r₁ r₂) (G.dist s₁ r₁) (G.dist s₂ r₂) := by
      simp only [sum_add_distrib, ← sum_mul, sum_sub_distrib, hI,
        sum_fin_ite_lt ha₁, sum_fin_ite_lt ha₂, sum_fin_ite_lt (min_le_of_left_le ha₁),
        coupledExcess_def, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      ring

end Threshold

/-! ### 2. Colors along a tower -/

section TowerColors

variable {c : (rectGridGraph m n).Coloring (Fin 3)} {p : ℕ → Fin m × Fin n} {k : ℕ}

/-- Three pairwise distinct elements of `Fin 3` form an arithmetic progression. -/
private lemma fin_three_step : ∀ x y z : Fin 3, x ≠ y → y ≠ z → x ≠ z → z - y = y - x := by
  decide

/-- **Colors along a tower** change by the constant step $c(p_1) - c(p_0)$. -/
theorem IsTower.color_succ_sub (ht : IsTower c p k) :
    ∀ i < k, c (p (i + 1)) - c (p i) = c (p 1) - c (p 0) := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← ih (by omega)]
    exact fin_three_step _ _ _ (c.valid (ht.adj i (by omega))) (c.valid (ht.adj (i + 1) hi))
      (ht.color_ne_add_two (by omega))

/-- Being a boundary tower is decided by the first two cells, since a tower is straight. -/
theorem IsTower.isBoundaryTower_iff (ht : IsTower c p k) :
    IsBoundaryTower p k ↔ IsBoundaryTower p 1 := by
  have hcoord := ht.coord_eq
  constructor
  · intro h
    simp only [isBoundaryTower_def] at h ⊢
    have h1 := ht.one_le
    rcases h with h | h | h | h
    · exact .inl fun i hi ↦ h i (by omega)
    · exact .inr (.inl fun i hi ↦ h i (by omega))
    · exact .inr (.inr (.inl fun i hi ↦ h i (by omega)))
    · exact .inr (.inr (.inr fun i hi ↦ h i (by omega)))
  · intro h
    simp only [isBoundaryTower_def] at h ⊢
    rcases h with h | h | h | h
    · refine .inl fun i hi ↦ ?_
      have h0 := h 0 (by omega)
      have h1 := h 1 le_rfl
      have := (hcoord i hi).left
      rw [h0, h1] at this
      push_cast at this
      omega
    · refine .inr (.inl fun i hi ↦ ?_)
      have h0 := h 0 (by omega)
      have h1 := h 1 le_rfl
      have := (hcoord i hi).left
      have e : ((p 1).fst : ℤ) - (p 0).fst = 0 := by omega
      rw [e, mul_zero, add_zero] at this
      omega
    · refine .inr (.inr (.inl fun i hi ↦ ?_))
      have h0 := h 0 (by omega)
      have h1 := h 1 le_rfl
      have := (hcoord i hi).right
      rw [h0, h1] at this
      push_cast at this
      omega
    · refine .inr (.inr (.inr fun i hi ↦ ?_))
      have h0 := h 0 (by omega)
      have h1 := h 1 le_rfl
      have := (hcoord i hi).right
      have e : ((p 1).snd : ℤ) - (p 0).snd = 0 := by omega
      rw [e, mul_zero, add_zero] at this
      omega

end TowerColors

/-! ### 3. Towers in two colorings that differ at one cell -/

section Transfer

/-- Two elements of `Fin 3` that both avoid two distinct values are equal. -/
lemma fin_three_eq_of_ne : ∀ a b x y : Fin 3, a ≠ b → x ≠ a → x ≠ b → y ≠ a → y ≠ b → x = y := by
  decide

/-- If two proper colorings differ exactly at $v$, all neighbors of $v$ get one common color. -/
lemma color_eq_of_adj_of_adj {σ₁ σ₂ : (rectGridGraph m n).Coloring (Fin 3)} {v w w' : Fin m × Fin n}
    (hne : σ₁ v ≠ σ₂ v) (heq : ∀ u, u ≠ v → σ₁ u = σ₂ u) (hw : (rectGridGraph m n).Adj v w)
    (hw' : (rectGridGraph m n).Adj v w') : σ₁ w = σ₁ w' := by
  have e₁ := heq w ((rectGridGraph m n).ne_of_adj hw).symm
  have e₂ := heq w' ((rectGridGraph m n).ne_of_adj hw').symm
  refine fin_three_eq_of_ne (σ₁ v) (σ₂ v) _ _ hne (σ₁.valid hw).symm ?_ (σ₁.valid hw').symm ?_
  · rw [e₁]; exact (σ₂.valid hw).symm
  · rw [e₂]; exact (σ₂.valid hw').symm

/-- A tower stays a tower in a coloring that agrees on its cells and their neighbors. -/
private theorem isTower_of_agree {c c' : (rectGridGraph m n).Coloring (Fin 3)}
    {p : ℕ → Fin m × Fin n}
    {k : ℕ} (ht : IsTower c p k)
    (h : ∀ i ≤ k, ∀ u, (u = p i ∨ (rectGridGraph m n).Adj (p i) u) → c u = c' u) :
    IsTower c' p k where
  one_le := ht.one_le
  adj := ht.adj
  straight := ht.straight
  unique i hi w hw hc := by
    rw [← h i hi.le w (.inr hw), ← h (i + 1) hi (p (i + 1)) (.inl rfl)] at hc
    exact ht.unique i hi w hw hc
  last w w' hw hw' := by
    rw [← h k le_rfl w (.inr hw), ← h k le_rfl w' (.inr hw')]
    exact ht.last w w' hw hw'

/-- **Approach to a vertex.** If the only common neighbor of $y$ and $v$ adjacent to $w$ is
$w$ itself, where $y \sim w \sim v$ and $y \ne v$, then $y$, $w$ and $v$ lie on a line. -/
private theorem collinear_of_common_adj {y w v : Fin m × Fin n} (hyw : (rectGridGraph m n).Adj y w)
    (hwv : (rectGridGraph m n).Adj w v) (hyv : y ≠ v)
    (hcom : ∀ w', (rectGridGraph m n).Adj y w' → (rectGridGraph m n).Adj w' v → w' = w) :
    (y.fst : ℕ) + v.fst = 2 * w.fst ∧ (y.snd : ℕ) + v.snd = 2 * w.snd := by
  have hyv' : (y.fst : ℕ) ≠ v.fst ∨ (y.snd : ℕ) ≠ v.snd := by
    by_contra h
    push Not at h
    exact hyv (Prod.ext (Fin.ext h.left) (Fin.ext h.right))
  rcases rectGridGraph_adj_iff.mp hyw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases rectGridGraph_adj_iff.mp hwv with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · have e1 := congrArg Fin.val h1
    have e3 := congrArg Fin.val h3
    omega
  · -- the corner cell `(v.fst, y.snd)` is a second common neighbor
    have e1 := congrArg Fin.val h1
    have e3 := congrArg Fin.val h3
    have h := hcom (v.fst, y.snd) (rectGridGraph_adj_iff.mpr (.inr ⟨rfl, by dsimp only; omega⟩))
      (rectGridGraph_adj_iff.mpr (.inl ⟨rfl, by simp only; omega⟩))
    have := congrArg (fun u : Fin m × Fin n ↦ (u.fst : ℕ)) h
    simp only at this
    omega
  · -- the corner cell `(y.fst, v.snd)` is a second common neighbor
    have e1 := congrArg Fin.val h1
    have e3 := congrArg Fin.val h3
    have h := hcom (y.fst, v.snd) (rectGridGraph_adj_iff.mpr (.inl ⟨rfl, by dsimp only; omega⟩))
      (rectGridGraph_adj_iff.mpr (.inr ⟨rfl, by simp only; omega⟩))
    have := congrArg (fun u : Fin m × Fin n ↦ (u.snd : ℕ)) h
    simp only at this
    omega
  · have e1 := congrArg Fin.val h1
    have e3 := congrArg Fin.val h3
    omega

variable {σ₁ σ₂ : (rectGridGraph m n).Coloring (Fin 3)} {v x : Fin m × Fin n} {col : Fin 3}
  {p : ℕ → Fin m × Fin n} {k : ℕ}

/-- **Transfer of towers** ([GMP2004, Lemma 6.1]). Let $\sigma_1$ and $\sigma_2$
differ exactly at $v$, and let $p_0, \dots, p_k$ be a tower of $\sigma_1$ whose start cell is
neither $v$ nor a neighbor of $v$. Then either the tower avoids $v$ and its neighbors and is a
tower of $\sigma_2$; or it ends at a neighbor of $v$ and continues in $\sigma_2$ to $v$; or it
ends at $v$ and stops in $\sigma_2$ one cell earlier. -/
theorem IsTowerAt.transfer (hne : σ₁ v ≠ σ₂ v) (heq : ∀ u, u ≠ v → σ₁ u = σ₂ u) (hxv : x ≠ v)
    (hxW : ¬ (rectGridGraph m n).Adj x v) (hp : IsTowerAt σ₁ x col p k) :
    ((∀ i ≤ k, p i ≠ v ∧ ¬ (rectGridGraph m n).Adj (p i) v) ∧ IsTowerAt σ₂ x col p k) ∨
    ((∀ i ≤ k, p i ≠ v) ∧ (rectGridGraph m n).Adj (p k) v ∧
      ∃ q : ℕ → Fin m × Fin n, (∀ i ≤ k, q i = p i) ∧ q (k + 1) = v ∧
        IsTowerAt σ₂ x col q (k + 1)) ∨
    (2 ≤ k ∧ p k = v ∧ (∀ i < k, p i ≠ v) ∧ IsTowerAt σ₂ x col p (k - 1)) := by
  classical
  obtain ⟨ht, hp0, hp1⟩ := hp
  set P : ℕ → Prop := fun i ↦ p i = v ∨ (rectGridGraph m n).Adj (p i) v with hP
  by_cases hall : ∀ i ≤ k, ¬ P i
  · left
    have hav : ∀ i ≤ k, p i ≠ v ∧ ¬ (rectGridGraph m n).Adj (p i) v := fun i hi ↦ by
      have := hall i hi
      simp only [hP, not_or] at this
      exact this
    refine ⟨hav, isTower_of_agree ht fun i hi u hu ↦ heq u ?_, hp0, ?_⟩
    · rintro rfl
      rcases hu with h | h
      · exact (hav i hi).left h.symm
      · exact (hav i hi).right h
    · rw [← heq _ (hav 1 ht.one_le).left]
      exact hp1
  push Not at hall
  obtain ⟨j, ⟨hjk, hjP⟩, hmin⟩ : ∃ j, (j ≤ k ∧ P j) ∧ ∀ i < j, ¬ (i ≤ k ∧ P i) :=
    ⟨Nat.find hall, Nat.find_spec hall, fun i hi ↦ Nat.find_min hall hi⟩
  have hbefore : ∀ i < j, p i ≠ v ∧ ¬ (rectGridGraph m n).Adj (p i) v := fun i hi ↦ by
    have := hmin i hi
    simp only [hP, not_and, not_or] at this
    exact this (by omega)
  have hj0 : 1 ≤ j := by
    by_contra h
    have h0 : j = 0 := by omega
    rw [h0] at hjP
    rcases hjP with h | h
    · exact hxv (hp0 ▸ h)
    · exact hxW (hp0 ▸ h)
  have hjm : j - 1 + 1 = j := by omega
  have hjv : p j ≠ v := by
    intro h
    apply (hbefore (j - 1) (by omega)).right
    have := ht.adj (j - 1) (by omega)
    rw [hjm, h] at this
    exact this
  have hjW : (rectGridGraph m n).Adj (p j) v := hjP.resolve_left hjv
  -- all neighbors of `v` share the color of `p j`
  have hWcol : ∀ w, (rectGridGraph m n).Adj w v → σ₁ w = σ₁ (p j) := fun w hw ↦
    color_eq_of_adj_of_adj hne heq hw.symm hjW.symm
  have hcol := collinear_of_common_adj (by have := ht.adj (j - 1) (by omega); rwa [hjm] at this)
    hjW (hbefore (j - 1) (by omega)).left fun w' h1 h2 ↦ by
      have := ht.unique (j - 1) (by omega) w' h1 (by rw [hjm]; exact hWcol w' h2)
      rwa [hjm] at this
  -- if the tower goes on after `p j`, its next cell is `v`
  have hnext : j < k → p (j + 1) = v := fun hjk' ↦ by
    have hs := ht.straight (j - 1) (by omega)
    rw [hjm, show j - 1 + 2 = j + 1 by omega] at hs
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hk : k ≤ j + 1 := by
    by_contra hk
    push Not at hk
    have hv1 := hnext (by omega)
    have hu := ht.unique (j + 1) (by omega) (p j) (hv1 ▸ (ht.adj j (by omega)).symm)
      (by rw [hWcol (p (j + 1 + 1)) (hv1 ▸ (ht.adj (j + 1) (by omega)).symm)])
    exact ht.ne_add_two (i := j) (by omega) hu
  have hpv : ∀ i ≤ j, p i ≠ v := fun i hi ↦ by
    rcases hi.lt_or_eq with hi | hi
    · exact (hbefore i hi).left
    · exact hi ▸ hjv
  have hp1v : p 1 ≠ v := hpv 1 hj0
  have hcol1 : σ₂ (p 1) = col := by rw [← heq _ hp1v]; exact hp1
  -- the cells before `p j` see the same colors in both colorings
  have huniq : ∀ i < j, ∀ w, (rectGridGraph m n).Adj (p i) w → σ₂ w = σ₂ (p (i + 1)) →
      w = p (i + 1) := fun i hi w hw hc ↦ by
    have hwv : w ≠ v := fun h ↦ (hbefore i hi).right (h ▸ hw)
    rw [← heq w hwv, ← heq _ (hpv (i + 1) (by omega))] at hc
    exact ht.unique i (by omega) w hw hc
  rcases (show k = j ∨ k = j + 1 by omega) with hkj | hkj
  · -- the tower ends at the neighbor `p j` of `v` and continues in `σ₂` to `v`
    subst hkj
    right; left
    refine ⟨hpv, hjW, fun i ↦ if i = k + 1 then v else p i, fun i hi ↦ ?_, by simp, ?_⟩
    · simp only [show i ≠ k + 1 by omega, ite_false]
    have hq : ∀ i ≤ k, (if i = k + 1 then v else p i) = p i := fun i hi ↦ by
      simp only [show i ≠ k + 1 by omega, ite_false]
    refine ⟨⟨by omega, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi w hw hc ↦ ?_, ?_⟩, ?_, ?_⟩
    · rcases (show i < k ∨ i = k by omega) with h | h
      · rw [hq i h.le, hq (i + 1) h]
        exact ht.adj i h
      · subst h
        rw [hq i le_rfl]
        simpa using hjW
    · rcases (show i + 1 < k ∨ i + 1 = k by omega) with h | h
      · have h₂ : i + 2 ≠ k + 1 := by omega
        simp only [show i ≠ k + 1 by omega, show i + 1 ≠ k + 1 by omega, h₂, ite_false]
        exact ht.straight i h
      · have h₂ : i + 2 = k + 1 := by omega
        simp only [show i ≠ k + 1 by omega, show i + 1 ≠ k + 1 by omega, h₂, ite_true, ite_false]
        rw [show i = k - 1 by omega, hjm]
        exact hcol
    · rcases (show i < k ∨ i = k by omega) with h | h
      · simp only [show i ≠ k + 1 by omega, show i + 1 ≠ k + 1 by omega, ite_false] at hw hc ⊢
        exact huniq i h w hw hc
      · subst h
        simp only [show i ≠ i + 1 by omega, ite_false, ite_true] at hw hc ⊢
        by_contra hwv
        apply hne
        rw [← hc, ← heq w hwv]
        exact ht.last v w hjW hw
    · intro w w' hw hw'
      simp only [ite_true] at hw hw'
      rw [← heq w ((rectGridGraph m n).ne_of_adj hw).symm,
        ← heq w' ((rectGridGraph m n).ne_of_adj hw').symm]
      exact color_eq_of_adj_of_adj hne heq hw hw'
    · simp only [show (0 : ℕ) ≠ k + 1 by omega, ite_false]
      exact hp0
    · simp only [show (1 : ℕ) ≠ k + 1 by omega, ite_false]
      exact hcol1
  · -- the tower ends at `v` and stops in `σ₂` at the neighbor `p j`
    subst hkj
    right; right
    have hv1 := hnext (by omega)
    refine ⟨by omega, hv1, fun i hi ↦ hpv i (by omega), ?_⟩
    rw [show j + 1 - 1 = j by omega]
    refine ⟨⟨hj0, fun i hi ↦ ht.adj i (by omega), fun i hi ↦ ht.straight i (by omega),
      fun i hi w hw hc ↦ huniq i hi w hw hc, fun w w' hw hw' ↦ ?_⟩, hp0, hcol1⟩
    have hto : ∀ u, (rectGridGraph m n).Adj (p j) u → σ₂ u = σ₂ v := fun u hu ↦ by
      by_cases huv : u = v
      · rw [huv]
      rw [← heq u huv]
      have h1 : σ₁ u ≠ σ₁ v := fun h ↦ huv (by
        have := ht.unique j (by omega) u hu (by rw [hv1]; exact h)
        rw [this, hv1])
      have h2 : σ₁ u ≠ σ₁ (p j) := (σ₁.valid hu).symm
      have h3 : σ₂ v ≠ σ₁ (p j) := by
        rw [heq _ hjv]
        exact (σ₂.valid hjW).symm
      exact fin_three_eq_of_ne (σ₁ v) (σ₁ (p j)) _ _ (σ₁.valid hjW).symm h1 h2 (Ne.symm hne) h3
    rw [hto w hw, hto w' hw']

end Transfer

/-! ### 4. The excess of one proposal -/

section Excess

variable {c : (rectGridGraph m n).Coloring (Fin 3)} {x : Fin m × Fin n} {col : Fin 3}

/-- Coupled excess of the proposal $(x, c)$ for the copies started at $\sigma_1$ and $\sigma_2$,
measured in `ProbabilityTheory.glauberGraph`. -/
@[expose]
noncomputable def auxExcess (σ₁ σ₂ : (rectGridGraph m n).Coloring (Fin 3)) (x : Fin m × Fin n)
    (col : Fin 3) : ℤ :=
  coupledExcess (auxAccept σ₁ x col) (auxAccept σ₂ x col)
    ((glauberGraph m n).dist (auxResult σ₁ x col) (auxResult σ₂ x col))
    ((glauberGraph m n).dist σ₁ (auxResult σ₁ x col))
    ((glauberGraph m n).dist σ₂ (auxResult σ₂ x col))

/-- Definitional unfolding of `ProbabilityTheory.auxExcess`. -/
lemma auxExcess_def (σ₁ σ₂ : (rectGridGraph m n).Coloring (Fin 3)) (x : Fin m × Fin n)
    (col : Fin 3) :
    auxExcess σ₁ σ₂ x col =
      coupledExcess (auxAccept σ₁ x col) (auxAccept σ₂ x col)
        ((glauberGraph m n).dist (auxResult σ₁ x col) (auxResult σ₂ x col))
        ((glauberGraph m n).dist σ₁ (auxResult σ₁ x col))
        ((glauberGraph m n).dist σ₂ (auxResult σ₂ x col)) := rfl

/-- `ProbabilityTheory.auxExcess` is symmetric in the two copies. -/
lemma auxExcess_comm (σ₁ σ₂ : (rectGridGraph m n).Coloring (Fin 3)) (x : Fin m × Fin n)
    (col : Fin 3) : auxExcess σ₁ σ₂ x col = auxExcess σ₂ σ₁ x col := by
  rw [auxExcess_def, auxExcess_def, coupledExcess_comm, SimpleGraph.dist_comm]

/-- The acceptance threshold is at most the common denominator. -/
lemma auxAccept_le_auxDen (c : (rectGridGraph m n).Coloring (Fin 3)) (x : Fin m × Fin n)
    (col : Fin 3) : auxAccept c x col ≤ auxDen m n := by
  classical
  have hF := Nat.factorial_pos (m + n)
  rw [auxAccept, auxDen_def]
  split_ifs
  · nlinarith
  · nlinarith
  · exact (Nat.div_le_self _ _).trans (by nlinarith)
  · exact (Nat.div_le_self _ _).trans (by nlinarith)
  · exact Nat.zero_le _

/-- A proposal that is neither a free recoloring nor a tower is never accepted. -/
lemma auxAccept_of_not (hfree : ¬ IsFreeColor c x col) (h : ¬ HasTowerAt c x col) :
    auxAccept c x col = 0 := by
  classical
  rw [auxAccept, ite_eq_right hfree, dite_eq_right h]

open Classical in
/-- Acceptance threshold of a tower proposal, in terms of any tower with that start. -/
lemma auxAccept_of_isTowerAt {p : ℕ → Fin m × Fin n} {k : ℕ} (hfree : ¬ IsFreeColor c x col)
    (hp : IsTowerAt c x col p k) :
    auxAccept c x col = (if IsBoundaryTower p k then 1 else 2) * (m + n).factorial / (k + 1) := by
  classical
  have h : HasTowerAt c x col := ⟨p, k, hp⟩
  obtain ⟨hk, hi⟩ := h.unique hp
  have hb : IsBoundaryTower h.path h.len ↔ IsBoundaryTower p k := by
    rw [← hk]
    exact (isBoundaryTower_congr hi).symm
  rw [auxAccept_of_hasTowerAt hfree h, if_congr hb rfl rfl, ← hk]

/-- Result of a tower proposal, in terms of any tower with that start. -/
lemma auxResult_of_isTowerAt {p : ℕ → Fin m × Fin n} {k : ℕ} (hfree : ¬ IsFreeColor c x col)
    (hp : IsTowerAt c x col p k) : auxResult c x col = towerMove hp.left := by
  have h : HasTowerAt c x col := ⟨p, k, hp⟩
  obtain ⟨hk, hi⟩ := h.unique hp
  rw [auxResult_of_hasTowerAt hfree h]
  exact towerMove_congr _ _ rfl hk.symm fun i hi' ↦ (hi i (hk ▸ hi')).symm

/-- Colorings that agree away from one cell are at distance at most $1$. -/
lemma dist_le_one_of_eq_off {c c' : (rectGridGraph m n).Coloring (Fin 3)} {v : Fin m × Fin n}
    (h : ∀ u, u ≠ v → c u = c' u) : (glauberGraph m n).dist c c' ≤ 1 := by
  by_cases hcc : c = c'
  · rw [hcc, SimpleGraph.dist_self]
    exact Nat.zero_le 1
  have hv : c v ≠ c' v := fun hv ↦ hcc (by
    ext u
    by_cases huv : u = v
    · rw [huv, hv]
    · rw [h u huv])
  have hadj : (glauberGraph m n).Adj c c' := glauberGraph_adj.mpr ⟨v, hv, h⟩
  exact (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).le

/-- **One step of the coupled chain.** From colorings at distance $1$, the total distance after
one coupled step over all seeds is at most the number of seeds plus the sum of the excesses. -/
theorem sum_dist_auxStep_le {σ₁ σ₂ : (rectGridGraph m n).Coloring (Fin 3)}
    (h : (glauberGraph m n).dist σ₁ σ₂ = 1) :
    (∑ θ : AuxSeed m n, ((glauberGraph m n).dist (auxStep σ₁ θ) (auxStep σ₂ θ) : ℤ)) ≤
      Fintype.card (AuxSeed m n) + ∑ x, ∑ col, auxExcess σ₁ σ₂ x col := by
  have hstep : ∀ (c : (rectGridGraph m n).Coloring (Fin 3)) x col (u : Fin (auxDen m n)),
      auxStep c (x, col, u) = if (u : ℕ) < auxAccept c x col then auxResult c x col else c := by
    intro c x col u
    by_cases hu : (u : ℕ) < auxAccept c x col
    · rw [auxStep_of_lt hu, ite_eq_left hu]
    · rw [auxStep_of_not_lt hu, ite_eq_right hu]
  have key : ∀ x col, (∑ u : Fin (auxDen m n),
      ((glauberGraph m n).dist (auxStep σ₁ (x, col, u)) (auxStep σ₂ (x, col, u)) : ℤ)) ≤
      auxDen m n + auxExcess σ₁ σ₂ x col := by
    intro x col
    simp only [hstep]
    exact sum_dist_threshold_le glauberGraph_connected h (auxAccept_le_auxDen σ₁ x col)
      (auxAccept_le_auxDen σ₂ x col)
  rw [Fintype.sum_prod_type]
  calc _ ≤ ∑ x : Fin m × Fin n, ∑ col : Fin 3, ((auxDen m n : ℤ) + auxExcess σ₁ σ₂ x col) := by
        refine sum_le_sum fun x _ ↦ ?_
        rw [Fintype.sum_prod_type]
        exact sum_le_sum fun col _ ↦ key x col
    _ = Fintype.card (AuxSeed m n) + ∑ x, ∑ col, auxExcess σ₁ σ₂ x col := by
        simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring

end Excess

/-! ### 5. Proposals away from the disagreement ([GMP2004, Lemma 6.1]) -/

section Far

variable {σ₁ σ₂ : (rectGridGraph m n).Coloring (Fin 3)} {v x : Fin m × Fin n} {col : Fin 3}

/-- The third element of `Fin 3` after two distinct ones continues their progression. -/
lemma fin_three_next : ∀ e x y : Fin 3, x ≠ e → x ≠ y → y ≠ e → x = y + (y - e) := by
  decide

/-- **A tower continued to $v$.** If a tower of $A$ ends at a neighbor of $v$ and the same tower
continues to $v$ in $B$, where $A$ and $B$ differ exactly at $v$, the two tower moves give the
same coloring, and the coupled proposal has no excess: the two thresholds $K / t$ and
$K / (t + 1)$ make the expected change $-K/(t+1) + t \, (K/t - K/(t+1)) = 0$. -/
theorem auxExcess_nonpos_of_extend {A B : (rectGridGraph m n).Coloring (Fin 3)}
    {p q : ℕ → Fin m × Fin n} {k : ℕ} (hne : A v ≠ B v) (heq : ∀ u, u ≠ v → A u = B u)
    (hfA : ¬ IsFreeColor A x col) (hfB : ¬ IsFreeColor B x col) (hp : IsTowerAt A x col p k)
    (hpv : ∀ i ≤ k, p i ≠ v) (hq : IsTowerAt B x col q (k + 1)) (hqp : ∀ i ≤ k, q i = p i)
    (hqv : q (k + 1) = v) : auxExcess A B x col ≤ 0 := by
  classical
  have hk1 := hp.left.one_le
  have hq0 : q 0 = p 0 := hqp 0 (Nat.zero_le k)
  have hq1 : q 1 = p 1 := hqp 1 hk1
  -- the two moves agree
  have hδ : B (q 1) - B (q 0) = A (p 1) - A (p 0) := by
    rw [hq0, hq1, heq _ (hpv 0 (Nat.zero_le k)), heq _ (hpv 1 hk1)]
  have hmove : towerMove hp.left = towerMove hq.left := by
    ext u
    simp only [towerMove_def, towerShift_apply, towerShiftColor_def]
    by_cases huv : u = v
    · subst huv
      have hnot : u ∉ towerCells p 0 k := fun hu ↦ by
        obtain ⟨i, -, hi, hiu⟩ := mem_towerCells.mp hu
        exact hpv i hi hiu
      have hin : u ∈ towerCells q 0 (k + 1) := mem_towerCells.mpr ⟨k + 1, by omega, le_rfl, hqv⟩
      rw [ite_eq_right hnot, ite_eq_left hin]
      have hstep := hq.left.color_succ_sub k (by omega)
      rw [hqv, hqp k le_rfl] at hstep
      have hadj : (rectGridGraph m n).Adj (p k) u := by
        have := hq.left.adj k (by omega)
        rwa [hqv, hqp k le_rfl] at this
      have hAe : A (p k) = B (p k) := heq _ (hpv k le_rfl)
      have e := fin_three_next (B (p k)) (A u) (B u) (by rw [← hAe]; exact (A.valid hadj).symm)
        hne (B.valid hadj).symm
      rw [← hstep, e]
    · have hmem : u ∈ towerCells p 0 k ↔ u ∈ towerCells q 0 (k + 1) := by
        simp only [mem_towerCells]
        constructor
        · rintro ⟨i, h0, hi, hiu⟩
          exact ⟨i, h0, by omega, (hqp i hi).trans hiu⟩
        · rintro ⟨i, h0, hi, hiu⟩
          rcases (show i ≤ k ∨ i = k + 1 by omega) with h | h
          · exact ⟨i, h0, h, (hqp i h).symm.trans hiu⟩
          · subst h
            exact absurd (hiu.symm.trans hqv) huv
      rw [heq u huv, hδ, if_congr hmem rfl rfl]
  -- the thresholds
  set b : ℕ := if IsBoundaryTower p k then 1 else 2 with hb
  have hbq : (if IsBoundaryTower q (k + 1) then 1 else 2) = b := by
    refine if_congr (hq.left.isBoundaryTower_iff.trans ?_) rfl rfl
    rw [isBoundaryTower_congr (k := 1) fun i hi ↦ hqp i (by omega)]
    exact hp.left.isBoundaryTower_iff.symm
  have haA : auxAccept A x col = b * (m + n).factorial / (k + 1) :=
    auxAccept_of_isTowerAt hfA hp
  have haB : auxAccept B x col = b * (m + n).factorial / (k + 1 + 1) := by
    rw [auxAccept_of_isTowerAt hfB hq, hbq]
  have hdA : (k + 1) ∣ b * (m + n).factorial :=
    Dvd.dvd.mul_left hp.left.add_one_dvd_factorial b
  have hdB : (k + 1 + 1) ∣ b * (m + n).factorial :=
    Dvd.dvd.mul_left hq.left.add_one_dvd_factorial b
  have hle : auxAccept B x col ≤ auxAccept A x col := by
    rw [haA, haB]
    exact Nat.div_le_div_left (by omega) (by omega)
  have eA : (auxAccept A x col : ℤ) * (k + 1) = b * (m + n).factorial := by
    rw [haA]; exact_mod_cast Nat.div_mul_cancel hdA
  have eB : (auxAccept B x col : ℤ) * (k + 1 + 1) = b * (m + n).factorial := by
    rw [haB]; exact_mod_cast Nat.div_mul_cancel hdB
  have hd : (glauberGraph m n).dist A (auxResult A x col) ≤ k + 1 := by
    rw [auxResult_of_isTowerAt hfA hp]
    exact dist_towerMove_le hp.left
  have hres : auxResult A x col = auxResult B x col := by
    rw [auxResult_of_isTowerAt hfA hp, auxResult_of_isTowerAt hfB hq, hmove]
  rw [auxExcess_def, coupledExcess_def, hres, SimpleGraph.dist_self, min_eq_right hle]
  have hle' : (auxAccept B x col : ℤ) ≤ auxAccept A x col := by exact_mod_cast hle
  have hd' : ((glauberGraph m n).dist A (auxResult B x col) : ℤ) ≤ k + 1 := by
    rw [← hres]; exact_mod_cast hd
  simp only [sub_self, zero_mul, add_zero, Nat.cast_zero, zero_sub]
  nlinarith [mul_le_mul_of_nonneg_left hd' (sub_nonneg.mpr hle')]

/-- Free status at a cell that is neither $v$ nor a neighbor of $v$ is the same in two colorings
that differ only at $v$. -/
private lemma isFreeColor_iff_of_far (heq : ∀ u, u ≠ v → σ₁ u = σ₂ u)
    (hxW : ¬ (rectGridGraph m n).Adj x v) : IsFreeColor σ₁ x col ↔ IsFreeColor σ₂ x col := by
  have e : ∀ w, (rectGridGraph m n).Adj x w → σ₁ w = σ₂ w := fun w hw ↦
    heq w fun h ↦ hxW (h ▸ hw)
  simp only [isFreeColor_def]
  exact ⟨fun h w hw ↦ e w hw ▸ h w hw, fun h w hw ↦ (e w hw).symm ▸ h w hw⟩

/-- **[GMP2004, Lemma 6.1].** For colorings that differ exactly at $v$, a
proposal at a cell that is neither $v$ nor a neighbor of $v$ has no excess. -/
theorem auxExcess_nonpos_of_far (hne : σ₁ v ≠ σ₂ v) (heq : ∀ u, u ≠ v → σ₁ u = σ₂ u)
    (hxv : x ≠ v) (hxW : ¬ (rectGridGraph m n).Adj x v) : auxExcess σ₁ σ₂ x col ≤ 0 := by
  classical
  have heq' : ∀ u, u ≠ v → σ₂ u = σ₁ u := fun u hu ↦ (heq u hu).symm
  have h12 : (glauberGraph m n).dist σ₁ σ₂ ≤ 1 := dist_le_one_of_eq_off heq
  have hfree := isFreeColor_iff_of_far (col := col) heq hxW
  by_cases hf : IsFreeColor σ₁ x col
  · -- the same recoloring in both copies
    have hf₂ := hfree.mp hf
    rw [auxExcess_def, auxAccept_of_isFreeColor hf, auxAccept_of_isFreeColor hf₂,
      auxResult_of_isFreeColor hf, auxResult_of_isFreeColor hf₂]
    refine coupledExcess_self_nonpos (dist_le_one_of_eq_off (v := v) fun u hu ↦ ?_)
    simp only [glauberStep_apply]
    rw [heq u hu]
    split_ifs <;> first | rfl | (exfalso; tauto)
  have hf₂ : ¬ IsFreeColor σ₂ x col := fun h ↦ hf (hfree.mpr h)
  by_cases h₁ : HasTowerAt σ₁ x col
  · obtain ⟨p, k, hp⟩ := h₁
    rcases hp.transfer hne heq hxv hxW with ⟨hav, hp₂⟩ | ⟨hpv, -, q, hqp, hqv, hq⟩ |
      ⟨hk, hpk, hpv, hp₂⟩
    · -- the same tower in both copies
      rw [auxExcess_def, auxAccept_of_isTowerAt hf hp, auxAccept_of_isTowerAt hf₂ hp₂,
        auxResult_of_isTowerAt hf hp, auxResult_of_isTowerAt hf₂ hp₂]
      refine coupledExcess_self_nonpos (dist_le_one_of_eq_off (v := v) fun u hu ↦ ?_)
      have hk1 := hp.left.one_le
      simp only [towerMove_def, towerShift_apply, towerShiftColor_def,
        heq u hu, heq _ (hav 0 (Nat.zero_le k)).left, heq _ (hav 1 hk1).left]
    · exact auxExcess_nonpos_of_extend hne heq hf hf₂ hp (fun i hi ↦ hpv i hi) hq hqp hqv
    · -- the tower of `σ₂` stops one cell earlier: swap the copies
      rw [auxExcess_comm]
      have hk' : k - 1 + 1 = k := by omega
      refine auxExcess_nonpos_of_extend (Ne.symm hne) heq' hf₂ hf hp₂
        (fun i hi ↦ hpv i (by omega)) (by rw [hk']; exact hp) (fun i _ ↦ rfl) (by rw [hk', hpk])
  · -- no tower in `σ₁`, hence none in `σ₂`
    have h₂ : ¬ HasTowerAt σ₂ x col := by
      rintro ⟨p, k, hp⟩
      apply h₁
      rcases hp.transfer (Ne.symm hne) heq' hxv hxW with ⟨-, hp₁⟩ | ⟨-, -, q, -, -, hq⟩ |
        ⟨-, -, -, hp₁⟩
      · exact ⟨p, k, hp₁⟩
      · exact ⟨q, k + 1, hq⟩
      · exact ⟨p, k - 1, hp₁⟩
    rw [auxExcess_def, auxAccept_of_not hf h₁, auxAccept_of_not hf₂ h₂, auxResult_of_not hf h₁,
      auxResult_of_not hf₂ h₂]
    exact coupledExcess_self_nonpos h12

end Far

end ProbabilityTheory
