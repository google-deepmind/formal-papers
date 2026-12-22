module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.SetTheory.Cardinal.NatCard

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bipartite Closed-Walk Counting for Sample Covariance Trace Moments

This module provides the exact trace-walk expansion and potential-function canonical closed-walk
coding needed for high-moment operator-norm bounds on `p × n` random matrices:

1. `trace_mul_transpose_pow_eq_sum_walks`: expands `Matrix.trace ((W * Wᵀ) ^ m)` as a sum over
   closed bipartite walks of length `2 * m`.
2. `ClosedCanonWalk`, `ClosedCanonWalk.edge_card_ge`, `ClosedCanonWalk.two_mul_sub_one_le`, and
   `card_closedCanonWalk_le`: classifies steps of a general-length (`L`) canonical closed walk with
   every undirected edge traversed at least twice, using the single-edge degree potential
   `Φ(t) = ∑_{x ≠ w_t} (d_t(x) - 2) + (d_t(w_t) - 1)` to prove
   `Nat.card (ClosedCanonWalk L v) ≤ 4 ^ L * v ^ (2 * (L - 2 * (v - 1)))`.
3. `CanonWalk`, `CanonWalk.toClosedCanonWalk`, and `card_canonWalk_le`: specializes the general
   bound to even-length closed walks of length `2 * m`, yielding
   `Nat.card (CanonWalk m v) ≤ 16 ^ m * v ^ (4 * (m + 1 - v))`.
4. `canonicalizeWalk` and `card_walks_of_canonWalk_le`: maps every valid bipartite walk onto its
   canonical walk with fiber size at most `(K * n) ^ v` whenever `p ≤ K * n`.

## References

* Z. Füredi and J. Komlós, *The eigenvalues of random symmetric matrices*, Combinatorica **1**
  (1981), 233–241.
* Y. Q. Yin, Z. D. Bai, and P. R. Krishnaiah, *On the limit of the largest eigenvalue of the large
  dimensional sample covariance matrix*, Probab. Theory Related Fields **78** (1988), 509–521.
-/

public section

open scoped BigOperators Matrix

namespace ProbabilityTheory

section BipartiteWalkCounting

/-- The `s`-th vertex (`s ∈ Fin (2 * m + 1)`) of the closed bipartite walk defined by `(i, j)`. -/
def walkVertex {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n)) (s : Fin (2 * m + 1)) : Fin p ⊕ Fin n :=
  if h : s.val % 2 = 0 then
    Sum.inl (ij.1 ⟨(s.val / 2) % m, Nat.mod_lt _ hm⟩)
  else
    Sum.inr (ij.2 ⟨s.val / 2, by omega⟩)

/-- The `s`-th undirected bipartite edge (`s ∈ Fin (2 * m)`) traversed by the walk `(i, j)`. -/
def walkEdge {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n)) (s : Fin (2 * m)) : Fin p × Fin n :=
  if s.val % 2 = 0 then
    (ij.1 ⟨s.val / 2, by omega⟩, ij.2 ⟨s.val / 2, by omega⟩)
  else
    (ij.1 ⟨(s.val / 2 + 1) % m, Nat.mod_lt _ hm⟩, ij.2 ⟨s.val / 2, by omega⟩)

/-- A bipartite closed walk is valid if every traversed edge has multiplicity at least `2`. -/
@[expose] def isValidWalk {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n)) : Prop :=
  ∀ s : Fin (2 * m),
    2 ≤ (Finset.univ.filter (fun t : Fin (2 * m) ↦ walkEdge hm ij t = walkEdge hm ij s)).card

/-- Characterization of `isValidWalk`. -/
theorem isValidWalk_iff {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n)) :
    isValidWalk hm ij ↔ ∀ s : Fin (2 * m),
      2 ≤ (Finset.univ.filter (fun t : Fin (2 * m) ↦ walkEdge hm ij t = walkEdge hm ij s)).card :=
  Iff.rfl

/-- Starting vertex of a bipartite closed walk. -/
@[simp] theorem walkVertex_zero {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n)) :
    walkVertex hm ij 0 = Sum.inl (ij.1 ⟨0, hm⟩) := by
  simp [walkVertex]

instance instDecidableIsValidWalk {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n)) : Decidable (isValidWalk hm ij) :=
  Fintype.decidableForallFintype

private lemma walkVertex_ne_succ {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n)) (s : Fin (2 * m)) :
    walkVertex hm ij ⟨s.val, by omega⟩ ≠ walkVertex hm ij ⟨s.val + 1, by omega⟩ := by
  unfold walkVertex
  by_cases h : s.val % 2 = 0
  · have h1 : (s.val + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (s.val + 1) % 2 = 0 := by omega
    simp [h, h1]

private lemma walkEdge_eq_iff_pair {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n)) (s t : Fin (2 * m)) :
    walkEdge hm ij s = walkEdge hm ij t ↔
      ({walkVertex hm ij ⟨s.val, by omega⟩, walkVertex hm ij ⟨s.val + 1, by omega⟩} :
        Finset (Fin p ⊕ Fin n)) =
      {walkVertex hm ij ⟨t.val, by omega⟩, walkVertex hm ij ⟨t.val + 1, by omega⟩} := by
  have hpair : ∀ u : Fin (2 * m),
      ({walkVertex hm ij ⟨u.val, by omega⟩, walkVertex hm ij ⟨u.val + 1, by omega⟩} :
        Finset (Fin p ⊕ Fin n)) =
      {Sum.inl (walkEdge hm ij u).1, Sum.inr (walkEdge hm ij u).2} := fun u ↦ by
    unfold walkVertex walkEdge
    by_cases hu : u.val % 2 = 0
    · have hu1 : (u.val + 1) % 2 ≠ 0 := by omega
      have hdiv : (u.val + 1) / 2 = u.val / 2 := by omega
      have hmod : u.val / 2 % m = u.val / 2 := Nat.mod_eq_of_lt (by omega)
      simp only [hu, hu1, hdiv, hmod, ↓reduceIte, ↓reduceDIte]
    · have hu1 : (u.val + 1) % 2 = 0 := by omega
      have hdiv : (u.val + 1) / 2 = u.val / 2 + 1 := by omega
      simp only [hu, hu1, hdiv, ↓reduceIte, ↓reduceDIte]
      exact Finset.pair_comm _ _
  rw [hpair s, hpair t]
  constructor
  · intro h; rw [h]
  · intro h
    have hinl : Sum.inl (walkEdge hm ij s).1 ∈
        ({Sum.inl (walkEdge hm ij t).1, Sum.inr (walkEdge hm ij t).2} :
          Finset (Fin p ⊕ Fin n)) := h ▸ Finset.mem_insert_self _ _
    have hinr : Sum.inr (walkEdge hm ij s).2 ∈
        ({Sum.inl (walkEdge hm ij t).1, Sum.inr (walkEdge hm ij t).2} :
          Finset (Fin p ⊕ Fin n)) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, or_false, false_or] at hinl hinr
    exact Prod.ext hinl hinr

private lemma matrix_mul_transpose_pow_apply {p n : ℕ} (W : Matrix (Fin p) (Fin n) ℝ) :
    ∀ (m : ℕ) (a b : Fin p),
      ((W * Wᵀ) ^ m) a b =
        ∑ f : Fin m → Fin p, ∑ g : Fin m → Fin n,
          if hm : m = 0 then (if a = b then 1 else 0)
          else if f ⟨0, Nat.pos_of_ne_zero hm⟩ = a then
            ∏ t : Fin m, W (f t) (g t) *
              W (if h : t.val + 1 < m then f ⟨t.val + 1, h⟩ else b) (g t)
          else 0 := by
  intro m
  induction m with
  | zero =>
    intro a b
    simp [Matrix.one_apply]
  | succ m ih =>
    intro a b
    by_cases hm0 : m = 0
    · subst hm0
      rw [Nat.zero_add, pow_one, Matrix.mul_apply]
      simp only [Matrix.transpose_apply, Nat.one_ne_zero, ↓reduceDIte]
      have hprod : ∀ (f : Fin 1 → Fin p) (g : Fin 1 → Fin n),
          (∏ t : Fin 1, W (f t) (g t) *
            W (if h : t.val + 1 < 1 then f ⟨t.val + 1, h⟩ else b) (g t)) =
            W (f 0) (g 0) * W b (g 0) := fun f g ↦ by simp
      simp_rw [hprod]
      rw [Finset.sum_comm]
      have hsum_f : ∀ g : Fin 1 → Fin n,
          (∑ f : Fin 1 → Fin p, if f 0 = a then W (f 0) (g 0) * W b (g 0) else 0) =
            W a (g 0) * W b (g 0) := fun g ↦ by
        rw [Finset.sum_eq_single (fun _ ↦ a)]
        · simp
        · intro f _ hf
          have hne : f 0 ≠ a := fun h ↦ hf (funext fun x ↦ by rw [Fin.eq_zero x, h])
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hfin0 : (⟨0, Nat.pos_of_ne_zero Nat.one_ne_zero⟩ : Fin 1) = 0 := rfl
      simp_rw [hfin0, hsum_f]
      simpa using (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n))
        (fun g : Fin 1 → Fin n ↦ W a (g 0) * W b (g 0))
        (fun j : Fin n ↦ W a j * W b j) fun _ ↦ rfl).symm
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      rw [pow_succ, Matrix.mul_apply]
      simp only [ih, hm0, ↓reduceDIte, Matrix.mul_apply, Matrix.transpose_apply]
      have hlhs :
          (∑ x : Fin p,
            (∑ f : Fin m → Fin p, ∑ g : Fin m → Fin n,
              if f ⟨0, hm_pos⟩ = a then
                ∏ t : Fin m, W (f t) (g t) *
                  W (if h : t.val + 1 < m then f ⟨t.val + 1, h⟩ else x) (g t)
              else 0) *
            ∑ j : Fin n, W x j * W b j) =
          ∑ x : Fin p, ∑ f : Fin m → Fin p, ∑ g : Fin m → Fin n, ∑ j : Fin n,
            if f ⟨0, hm_pos⟩ = a then
              (∏ t : Fin m, W (f t) (g t) *
                W (if h : t.val + 1 < m then f ⟨t.val + 1, h⟩ else x) (g t)) *
              (W x j * W b j)
            else 0 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> ring
      rw [hlhs]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
      let eP : (Fin m → Fin p) × Fin p ≃ (Fin (m + 1) → Fin p) :=
        { toFun := fun fx ↦ Fin.snoc fx.1 fx.2
          invFun := fun f ↦ (Fin.init f, f (Fin.last m))
          left_inv := fun ⟨f, x⟩ ↦ Prod.ext (by simp) (by simp)
          right_inv := fun f ↦ Fin.snoc_init_self f }
      let eN : (Fin m → Fin n) × Fin n ≃ (Fin (m + 1) → Fin n) :=
        { toFun := fun gj ↦ Fin.snoc gj.1 gj.2
          invFun := fun g ↦ (Fin.init g, g (Fin.last m))
          left_inv := fun ⟨g, j⟩ ↦ Prod.ext (by simp) (by simp)
          right_inv := fun g ↦ Fin.snoc_init_self g }
      rw [Finset.sum_comm]
      have hcomm :
          (∑ f : Fin m → Fin p, ∑ x : Fin p, ∑ g : Fin m → Fin n, ∑ j : Fin n,
            if f ⟨0, hm_pos⟩ = a then
              (∏ t : Fin m, W (f t) (g t) *
                W (if h : t.val + 1 < m then f ⟨t.val + 1, h⟩ else x) (g t)) *
              (W x j * W b j)
            else 0) =
          ∑ fx : (Fin m → Fin p) × Fin p, ∑ gj : (Fin m → Fin n) × Fin n,
            if fx.1 ⟨0, hm_pos⟩ = a then
              (∏ t : Fin m, W (fx.1 t) (gj.1 t) *
                W (if h : t.val + 1 < m then fx.1 ⟨t.val + 1, h⟩ else fx.2) (gj.1 t)) *
              (W fx.2 gj.2 * W b gj.2)
            else 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Fintype.sum_prod_type]
      rw [hcomm]
      refine Fintype.sum_equiv eP _ _ fun ⟨f, x⟩ ↦ ?_
      refine Fintype.sum_equiv eN _ _ fun ⟨g, j⟩ ↦ ?_
      have h0 : eP (f, x) ⟨0, Nat.succ_pos m⟩ = f ⟨0, hm_pos⟩ := by
        have hcast : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = Fin.castSucc ⟨0, hm_pos⟩ := rfl
        rw [hcast]; simp only [eP, Equiv.coe_fn_mk, Fin.snoc_castSucc]
      rw [h0]
      split_ifs with hfa
      · rw [Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun t _ ↦ ?_
          have ht : t.val + 1 < m + 1 := by omega
          have h1 : eP (f, x) t.castSucc = f t := by
            simp only [eP, Equiv.coe_fn_mk, Fin.snoc_castSucc]
          have h2 : eN (g, j) t.castSucc = g t := by
            simp only [eN, Equiv.coe_fn_mk, Fin.snoc_castSucc]
          rw [h1, h2]
          congr 1
          simp only [Fin.val_castSucc, ht, ↓reduceDIte]
          by_cases hlt : t.val + 1 < m
          · have hcast : (⟨t.val + 1, ht⟩ : Fin (m + 1)) =
                Fin.castSucc ⟨t.val + 1, hlt⟩ := rfl
            rw [hcast]
            simp only [hlt, ↓reduceDIte, eP, Equiv.coe_fn_mk, Fin.snoc_castSucc]
          · have heq : (⟨t.val + 1, ht⟩ : Fin (m + 1)) = Fin.last m :=
              Fin.ext (by simp only [Fin.val_last]; omega)
            rw [heq]
            simp only [hlt, ↓reduceDIte, eP, Equiv.coe_fn_mk, Fin.snoc_last]
        · have hnot : ¬ (Fin.last m).val + 1 < m + 1 := by simp
          simp only [eP, eN, Equiv.coe_fn_mk, Fin.snoc_last, hnot, ↓reduceDIte]
      · rfl

/-- Exact walk expansion of `Matrix.trace ((W * Wᵀ) ^ m)` as a sum over bipartite closed walks of
length `2 * m`. -/
theorem trace_mul_transpose_pow_eq_sum_walks {p n m : ℕ} (hm : 0 < m)
    (W : Matrix (Fin p) (Fin n) ℝ) :
    Matrix.trace ((W * Wᵀ) ^ m) =
      ∑ ij : (Fin m → Fin p) × (Fin m → Fin n),
        ∏ s : Fin (2 * m), W (walkEdge hm ij s).1 (walkEdge hm ij s).2 := by
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, matrix_mul_transpose_pow_apply W m]
  simp only [hm.ne', ↓reduceDIte]
  rw [Finset.sum_comm]
  have hcollapse : ∀ f : Fin m → Fin p,
      (∑ a : Fin p, ∑ g : Fin m → Fin n,
        if f ⟨0, hm⟩ = a then
          ∏ t : Fin m, W (f t) (g t) *
            W (if h : t.val + 1 < m then f ⟨t.val + 1, h⟩ else a) (g t)
        else 0) =
      ∑ g : Fin m → Fin n,
        ∏ t : Fin m, W (f t) (g t) * W (f ⟨(t.val + 1) % m, Nat.mod_lt _ hm⟩) (g t) := by
    intro f
    rw [Finset.sum_eq_single (f ⟨0, hm⟩)]
    · simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun g _ ↦ Finset.prod_congr rfl fun t _ ↦ ?_
      by_cases hlt : t.val + 1 < m
      · simp [hlt, Nat.mod_eq_of_lt hlt]
      · have heq : (t.val + 1) % m = 0 := by
          have : t.val + 1 = m := by omega
          simp [this]
        simp [hlt, heq]
    · intro a _ ha
      simp [ha.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hcollapse]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
  let e : Fin (2 * m) ≃ Fin m × Fin 2 :=
    { toFun := fun s ↦ (⟨s.val / 2, by omega⟩, ⟨s.val % 2, Nat.mod_lt _ (by norm_num)⟩)
      invFun := fun tb ↦ ⟨2 * tb.1.val + tb.2.val, by omega⟩
      left_inv := fun s ↦ Fin.ext (by dsimp only; omega)
      right_inv := fun ⟨t, b⟩ ↦
        Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)) }
  symm
  rw [Fintype.prod_equiv e _ (fun tb ↦
    if tb.2.val = 0 then W (f tb.1) (g tb.1)
    else W (f ⟨(tb.1.val + 1) % m, Nat.mod_lt _ hm⟩) (g tb.1))]
  · rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    simp [Fin.prod_univ_two]
  · intro s
    simp only [e, Equiv.coe_fn_mk, walkEdge]
    split_ifs <;> rfl

/-- Canonical closed walk of arbitrary length `L` on `Fin v` with no consecutive repeats,
first-visit vertex ordering, and every undirected edge traversed at least twice. -/
structure ClosedCanonWalk (L v : ℕ) where
  /-- Sequence of `L + 1` vertices visited along the closed walk. -/
  w : Fin (L + 1) → Fin v
  w_zero : w ⟨0, by omega⟩ = ⟨0, by
    by_contra h
    have hv : v = 0 := by omega
    exact Fin.elim0 (hv ▸ w ⟨0, by omega⟩)⟩
  w_last : w ⟨L, by omega⟩ = w ⟨0, by omega⟩
  ne_succ : ∀ s : Fin L, w ⟨s.val, by omega⟩ ≠ w ⟨s.val + 1, by omega⟩
  surj : ∀ x : Fin v, ∃ s : Fin L, w ⟨s.val, by omega⟩ = x
  first_order : ∀ s : Fin L,
    (∀ t : Fin L, t.val ≤ s.val → w ⟨t.val, by omega⟩ ≠ w ⟨s.val + 1, by omega⟩) →
    (w ⟨s.val + 1, by omega⟩).val =
      (Finset.image (fun t : Fin (s.val + 1) ↦ w ⟨t.val, by omega⟩) Finset.univ).card
  edge_mult_ge_two : ∀ s : Fin L,
    2 ≤ (Finset.univ.filter (fun t : Fin L ↦
      (min (w ⟨t.val, by omega⟩) (w ⟨t.val + 1, by omega⟩),
       max (w ⟨t.val, by omega⟩) (w ⟨t.val + 1, by omega⟩)) =
      (min (w ⟨s.val, by omega⟩) (w ⟨s.val + 1, by omega⟩),
       max (w ⟨s.val, by omega⟩) (w ⟨s.val + 1, by omega⟩)))).card

/-- Undirected edge traversed at step `s` of `cw : ClosedCanonWalk L v`, represented as the
ordered pair `(min (w s) (w (s + 1)), max (w s) (w (s + 1)))`. -/
@[expose] def ClosedCanonWalk.stepEdge {L v : ℕ} (cw : ClosedCanonWalk L v)
    (s : Fin L) : Fin v × Fin v :=
  (min (cw.w ⟨s.val, by omega⟩) (cw.w ⟨s.val + 1, by omega⟩),
   max (cw.w ⟨s.val, by omega⟩) (cw.w ⟨s.val + 1, by omega⟩))

/-- Canonical closed walk of length `2 * m` on `Fin v` with no consecutive repeats, first-visit
vertex ordering, and every undirected edge traversed at least twice. -/
structure CanonWalk (m v : ℕ) where
  /-- Sequence of `2 * m + 1` vertices visited along the closed walk. -/
  w : Fin (2 * m + 1) → Fin v
  w_zero : w ⟨0, by omega⟩ = ⟨0, by
    by_contra h
    have hv : v = 0 := by omega
    exact Fin.elim0 (hv ▸ w ⟨0, by omega⟩)⟩
  w_last : w ⟨2 * m, by omega⟩ = w ⟨0, by omega⟩
  ne_succ : ∀ s : Fin (2 * m), w ⟨s.val, by omega⟩ ≠ w ⟨s.val + 1, by omega⟩
  surj : ∀ x : Fin v, ∃ s : Fin (2 * m), w ⟨s.val, by omega⟩ = x
  first_order : ∀ s : Fin (2 * m),
    (∀ t : Fin (2 * m), t.val ≤ s.val → w ⟨t.val, by omega⟩ ≠ w ⟨s.val + 1, by omega⟩) →
    (w ⟨s.val + 1, by omega⟩).val =
      (Finset.image (fun t : Fin (s.val + 1) ↦ w ⟨t.val, by omega⟩) Finset.univ).card
  edge_mult_ge_two : ∀ s : Fin (2 * m),
    2 ≤ (Finset.univ.filter (fun t : Fin (2 * m) ↦
      (min (w ⟨t.val, by omega⟩) (w ⟨t.val + 1, by omega⟩),
       max (w ⟨t.val, by omega⟩) (w ⟨t.val + 1, by omega⟩)) =
      (min (w ⟨s.val, by omega⟩) (w ⟨s.val + 1, by omega⟩),
       max (w ⟨s.val, by omega⟩) (w ⟨s.val + 1, by omega⟩)))).card

/-- View an even-length canonical closed walk `cw : CanonWalk m v` as a general-length
`ClosedCanonWalk (2 * m) v`. -/
@[expose] def CanonWalk.toClosedCanonWalk {m v : ℕ} (cw : CanonWalk m v) :
    ClosedCanonWalk (2 * m) v :=
  ⟨cw.w, cw.w_zero, cw.w_last, cw.ne_succ, cw.surj, cw.first_order, cw.edge_mult_ge_two⟩

/-- The embedding `CanonWalk.toClosedCanonWalk` is injective. -/
theorem CanonWalk.toClosedCanonWalk_injective {m v : ℕ} :
    Function.Injective (CanonWalk.toClosedCanonWalk (m := m) (v := v)) := by
  intro a b h
  cases a; cases b; cases h; rfl

private def prefixCount {L v : ℕ} (cw : ClosedCanonWalk L v) (t : ℕ) (e : Fin v × Fin v) : ℕ :=
  (Finset.univ.filter (fun s : Fin L ↦ s.val < t ∧ cw.stepEdge s = e)).card

private def singleDeg {L v : ℕ} (cw : ClosedCanonWalk L v) (t : ℕ) (x : Fin v) : ℕ :=
  (Finset.univ.filter (fun y : Fin v ↦
    y ≠ x ∧ prefixCount cw t (min x y, max x y) = 1)).card

private def walkPotential {L v : ℕ} (cw : ClosedCanonWalk L v) (t : Fin (L + 1)) : ℕ :=
  (∑ x ∈ Finset.univ.erase (cw.w t), (singleDeg cw t.val x - 2)) +
    (singleDeg cw t.val (cw.w t) - 1)

private def isTypeI {L v : ℕ} (cw : ClosedCanonWalk L v) (s : Fin L) : Prop :=
  ∀ r : Fin L, r.val ≤ s.val → cw.w ⟨r.val, by omega⟩ ≠ cw.w ⟨s.val + 1, by omega⟩

private instance {L v : ℕ} (cw : ClosedCanonWalk L v) (s : Fin L) : Decidable (isTypeI cw s) :=
  Fintype.decidableForallFintype

private def isTypeC {L v : ℕ} (cw : ClosedCanonWalk L v) (s : Fin L) : Prop :=
  ¬ isTypeI cw s ∧ prefixCount cw s.val (cw.stepEdge s) = 0

private instance {L v : ℕ} (cw : ClosedCanonWalk L v) (s : Fin L) : Decidable (isTypeC cw s) :=
  instDecidableAnd

private def isTypeS {L v : ℕ} (cw : ClosedCanonWalk L v) (s : Fin L) : Prop :=
  prefixCount cw s.val (cw.stepEdge s) = 1

private instance {L v : ℕ} (cw : ClosedCanonWalk L v) (s : Fin L) : Decidable (isTypeS cw s) :=
  Nat.decEq _ _

private def isTypeR {L v : ℕ} (cw : ClosedCanonWalk L v) (s : Fin L) : Prop :=
  2 ≤ prefixCount cw s.val (cw.stepEdge s)

private instance {L v : ℕ} (cw : ClosedCanonWalk L v) (s : Fin L) : Decidable (isTypeR cw s) :=
  Nat.decLe _ _

private def isTypeSGe2 {L v : ℕ} (cw : ClosedCanonWalk L v) (s : Fin L) : Prop :=
  isTypeS cw s ∧ 2 ≤ singleDeg cw s.val (cw.w ⟨s.val, by omega⟩)

private instance {L v : ℕ} (cw : ClosedCanonWalk L v) (s : Fin L) : Decidable (isTypeSGe2 cw s) :=
  instDecidableAnd

private def isFreeStep {L v : ℕ} (cw : ClosedCanonWalk L v) (s : Fin L) : Prop :=
  isTypeC cw s ∨ isTypeR cw s ∨ isTypeSGe2 cw s

private instance {L v : ℕ} (cw : ClosedCanonWalk L v) (s : Fin L) : Decidable (isFreeStep cw s) :=
  instDecidableOr

private lemma card_filter_lt_succ {L : ℕ} (s : Fin L) (P : Fin L → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun r : Fin L ↦ r.val < s.val + 1 ∧ P r)).card =
      (Finset.univ.filter (fun r : Fin L ↦ r.val < s.val ∧ P r)).card +
        if P s then 1 else 0 := by
  have hsp : Finset.univ.filter (fun r : Fin L ↦ r.val < s.val + 1 ∧ P r) =
      (Finset.univ.filter (fun r : Fin L ↦ r.val < s.val ∧ P r)) ∪
      (Finset.univ.filter (fun r : Fin L ↦ r.val = s.val ∧ P r)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases h : P r <;> simp [h]
    omega
  have hdj : Disjoint
      (Finset.univ.filter (fun r : Fin L ↦ r.val < s.val ∧ P r))
      (Finset.univ.filter (fun r : Fin L ↦ r.val = s.val ∧ P r)) := by
    rw [Finset.disjoint_filter]; intro r _ h1 h2; omega
  rw [hsp, Finset.card_union_of_disjoint hdj]
  congr 1
  by_cases hp : P s
  · simp only [hp, ↓reduceIte]
    have hsg : Finset.univ.filter (fun r : Fin L ↦ r.val = s.val ∧ P r) = {s} := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨h1, _⟩ ↦ Fin.ext h1, fun h ↦ by subst h; exact ⟨rfl, hp⟩⟩
    rw [hsg, Finset.card_singleton]
  · simp only [hp, ↓reduceIte]
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun r _ ⟨h1, h2⟩ ↦ ?_)
    exact hp (by rwa [Fin.ext h1] at h2)

private lemma prefixCount_succ_eq {L v : ℕ} (cw : ClosedCanonWalk L v)
    (s : Fin L) (e : Fin v × Fin v) :
    prefixCount cw (s.val + 1) e =
      prefixCount cw s.val e + if cw.stepEdge s = e then 1 else 0 :=
  card_filter_lt_succ s (fun r ↦ cw.stepEdge r = e)

private lemma pair_min_max_eq_iff {α : Type*} [LinearOrder α] {a b c d : α} :
    (min a b, max a b) = (min c d, max c d) ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have h1 : min a b = min c d := congrArg Prod.fst h
    have h2 : max a b = max c d := congrArg Prod.snd h
    rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
    · rw [min_eq_left hab, min_eq_left hcd] at h1
      rw [max_eq_right hab, max_eq_right hcd] at h2
      exact Or.inl ⟨h1, h2⟩
    · rw [min_eq_left hab, min_eq_right hdc] at h1
      rw [max_eq_right hab, max_eq_left hdc] at h2
      exact Or.inr ⟨h1, h2⟩
    · rw [min_eq_right hba, min_eq_left hcd] at h1
      rw [max_eq_left hba, max_eq_right hcd] at h2
      exact Or.inr ⟨h2, h1⟩
    · rw [min_eq_right hba, min_eq_right hdc] at h1
      rw [max_eq_left hba, max_eq_left hdc] at h2
      exact Or.inl ⟨h2, h1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · simp [min_comm, max_comm]

private lemma singleDeg_succ_other {L v : ℕ} (cw : ClosedCanonWalk L v) (s : Fin L)
    {x : Fin v} (hx1 : x ≠ cw.w ⟨s.val, by omega⟩) (hx2 : x ≠ cw.w ⟨s.val + 1, by omega⟩) :
    singleDeg cw (s.val + 1) x = singleDeg cw s.val x := by
  unfold singleDeg
  congr 1; ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [prefixCount_succ_eq]
  have hne : cw.stepEdge s ≠ (min x y, max x y) := by
    intro h
    rcases pair_min_max_eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hx1 h1.symm
    · exact hx2 h2.symm
  simp [hne]

private lemma singleDeg_succ_endpoint {L v : ℕ} (cw : ClosedCanonWalk L v) (s : Fin L)
    {x y₀ : Fin v} (hxy : (min x y₀, max x y₀) = cw.stepEdge s) (hne : y₀ ≠ x) :
    (prefixCount cw s.val (cw.stepEdge s) = 0 →
      singleDeg cw (s.val + 1) x = singleDeg cw s.val x + 1) ∧
    (prefixCount cw s.val (cw.stepEdge s) = 1 →
      1 ≤ singleDeg cw s.val x ∧
      singleDeg cw (s.val + 1) x = singleDeg cw s.val x - 1) ∧
    (2 ≤ prefixCount cw s.val (cw.stepEdge s) →
      singleDeg cw (s.val + 1) x = singleDeg cw s.val x) := by
  have hother : ∀ y : Fin v, y ≠ y₀ → cw.stepEdge s ≠ (min x y, max x y) := fun y hy heq ↦ by
    have h2 : (min x y₀, max x y₀) = (min x y, max x y) := hxy.trans heq
    rcases pair_min_max_eq_iff.mp h2 with ⟨_, h⟩ | ⟨_, h2'⟩
    · exact hy h.symm
    · exact hne h2'
  let A := Finset.univ.filter (fun y : Fin v ↦
    y ≠ x ∧ prefixCount cw s.val (min x y, max x y) = 1)
  let B := Finset.univ.filter (fun y : Fin v ↦
    y ≠ x ∧ prefixCount cw (s.val + 1) (min x y, max x y) = 1)
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have hBeq : B = insert y₀ A := by
      ext y; simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      rw [prefixCount_succ_eq]
      by_cases hy : y = y₀
      · subst hy; rw [hxy]; simp [h0, hne]
      · simp [hy, hother y hy]
    have hnot : y₀ ∉ A := by simp [A, hxy, h0]
    change B.card = A.card + 1
    rw [hBeq, Finset.card_insert_of_notMem hnot]
  · have hmem : y₀ ∈ A := by simp [A, hne, hxy, h1]
    have hBeq : B = A.erase y₀ := by
      ext y; simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      rw [prefixCount_succ_eq]
      by_cases hy : y = y₀
      · subst hy; rw [hxy]; simp [h1]
      · simp [hy, hother y hy]
    exact ⟨Finset.card_pos.mpr ⟨y₀, hmem⟩, by
      change B.card = A.card - 1
      rw [hBeq, Finset.card_erase_of_mem hmem]⟩
  · change B.card = A.card
    congr 1; ext y
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [prefixCount_succ_eq]
    by_cases hy : y = y₀
    · subst hy
      rw [hxy]
      have hne0 : prefixCount cw s.val (cw.stepEdge s) ≠ 0 := by omega
      have hne1 : prefixCount cw s.val (cw.stepEdge s) ≠ 1 := by omega
      simp [hne0, hne1]
    · simp [hother y hy]

private lemma singleDeg_zero_of_typeI {L v : ℕ} (cw : ClosedCanonWalk L v) {s : Fin L}
    (hI : isTypeI cw s) :
    prefixCount cw s.val (cw.stepEdge s) = 0 ∧
    singleDeg cw s.val (cw.w ⟨s.val + 1, by omega⟩) = 0 := by
  let w := cw.w ⟨s.val + 1, by omega⟩
  have hno_inc : ∀ (r : Fin L), r.val < s.val →
      ∀ y : Fin v, cw.stepEdge r ≠ (min w y, max w y) := by
    intro r hr y heq
    rcases pair_min_max_eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hI r (by omega) h1
    · exact hI ⟨r.val + 1, by omega⟩ (show r.val + 1 ≤ s.val by omega) h2
  refine ⟨?_, ?_⟩
  · unfold prefixCount
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun r _ ⟨hr, heq⟩ ↦ ?_)
    have hsym : cw.stepEdge s =
        (min w (cw.w ⟨s.val, by omega⟩), max w (cw.w ⟨s.val, by omega⟩)) := by
      simp [ClosedCanonWalk.stepEdge, w, min_comm, max_comm]
    exact hno_inc r hr (cw.w ⟨s.val, by omega⟩) (heq.trans hsym)
  · unfold singleDeg
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun y _ ⟨_, h1⟩ ↦ ?_)
    have h0 : prefixCount cw s.val (min w y, max w y) = 0 := by
      unfold prefixCount
      exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun r _ ⟨hr, heq⟩ ↦
        hno_inc r hr y heq)
    rw [h0] at h1
    exact Nat.zero_ne_one h1

private lemma closedCanonWalk_potential_bound {L v : ℕ} (cw : ClosedCanonWalk L v) :
    (Finset.univ.filter (fun s : Fin L ↦ isTypeSGe2 cw s)).card ≤
      2 * (Finset.univ.filter (fun s : Fin L ↦ isTypeC cw s)).card +
      (Finset.univ.filter (fun s : Fin L ↦ isTypeR cw s)).card := by
  have hmain : ∀ t : ℕ, (ht : t ≤ L) →
      walkPotential cw ⟨t, by omega⟩ +
        (Finset.univ.filter (fun s : Fin L ↦ s.val < t ∧ isTypeSGe2 cw s)).card ≤
      2 * (Finset.univ.filter (fun s : Fin L ↦ s.val < t ∧ isTypeC cw s)).card +
        (Finset.univ.filter (fun s : Fin L ↦ s.val < t ∧ isTypeR cw s)).card := by
    intro t
    induction t with
    | zero =>
      intro _
      have hsd0 : ∀ x : Fin v, singleDeg cw 0 x = 0 := fun x ↦ by
        simp [singleDeg, prefixCount]
      simp [walkPotential, hsd0]
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      let s : Fin L := ⟨t, by omega⟩
      let u : Fin v := cw.w ⟨t, by omega⟩
      let w : Fin v := cw.w ⟨t + 1, by omega⟩
      have huw : u ≠ w := cw.ne_succ s
      have hsval : s.val = t := rfl
      rw [card_filter_lt_succ s (isTypeSGe2 cw), card_filter_lt_succ s (isTypeC cw),
        card_filter_lt_succ s (isTypeR cw)]
      simp only [hsval]
      let R := (Finset.univ.erase u).erase w
      have hR_eq : (Finset.univ.erase w).erase u = R := by
        ext x; simp only [R, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
      have hphi_t : walkPotential cw ⟨t, by omega⟩ =
          (∑ x ∈ R, (singleDeg cw t x - 2)) + (singleDeg cw t w - 2) +
            (singleDeg cw t u - 1) := by
        unfold walkPotential
        have hwu : w ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hwu]
        change (singleDeg cw t w - 2) + (∑ x ∈ R, (singleDeg cw t x - 2)) +
          (singleDeg cw t u - 1) = _
        omega
      have hphi_t1 : walkPotential cw ⟨t + 1, by omega⟩ =
          (∑ x ∈ R, (singleDeg cw t x - 2)) + (singleDeg cw (t + 1) u - 2) +
            (singleDeg cw (t + 1) w - 1) := by
        unfold walkPotential
        have huw' : u ∈ Finset.univ.erase w := Finset.mem_erase.mpr ⟨huw, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ huw', hR_eq]
        have hsum_R : ∑ x ∈ R, (singleDeg cw (t + 1) x - 2) =
            ∑ x ∈ R, (singleDeg cw t x - 2) :=
          Finset.sum_congr rfl fun x hx ↦ by
            have hx' : x ≠ w ∧ x ≠ u := by simpa [R] using hx
            rw [singleDeg_succ_other cw s hx'.2 hx'.1]
        rw [hsum_R]
        change (singleDeg cw (t + 1) u - 2) + (∑ x ∈ R, (singleDeg cw t x - 2)) +
          (singleDeg cw (t + 1) w - 1) = _
        omega
      have hdu := singleDeg_succ_endpoint cw s (x := u) (y₀ := w) rfl huw.symm
      have hdw := singleDeg_succ_endpoint cw s (x := w) (y₀ := u)
        (by simp [ClosedCanonWalk.stepEdge, u, w, s, min_comm, max_comm]) huw
      rw [hsval] at hdu hdw
      rcases lt_trichotomy (prefixCount cw t (cw.stepEdge s)) 1 with h0 | h1 | h2
      · have h0' : prefixCount cw t (cw.stepEdge s) = 0 := by omega
        have hu1 : singleDeg cw (t + 1) u = singleDeg cw t u + 1 := hdu.1 h0'
        have hw1 : singleDeg cw (t + 1) w = singleDeg cw t w + 1 := hdw.1 h0'
        have hnotS : ¬ isTypeSGe2 cw s := fun h ↦ by
          have := h.1; unfold isTypeS at this; rw [hsval] at this; omega
        have hnotR : ¬ isTypeR cw s := fun h ↦ by
          unfold isTypeR at h; rw [hsval] at h; omega
        by_cases hI : isTypeI cw s
        · have hnotC : ¬ isTypeC cw s := fun h ↦ h.1 hI
          have hdw0 : singleDeg cw t w = 0 := (singleDeg_zero_of_typeI cw hI).2
          simp only [hnotS, hnotC, hnotR, ↓reduceIte]
          rw [hphi_t1]; rw [hphi_t] at hprev
          omega
        · have hC : isTypeC cw s := ⟨hI, h0'⟩
          simp only [hnotS, hC, hnotR, ↓reduceIte]
          rw [hphi_t1]; rw [hphi_t] at hprev
          omega
      · obtain ⟨hu_ge1, hu1⟩ := hdu.2.1 h1
        obtain ⟨hw_ge1, hw1⟩ := hdw.2.1 h1
        have hnotC : ¬ isTypeC cw s := fun h ↦ by
          have := h.2; rw [hsval] at this; omega
        have hnotR : ¬ isTypeR cw s := fun h ↦ by
          unfold isTypeR at h; rw [hsval] at h; omega
        simp only [hnotC, hnotR, ↓reduceIte]
        rw [hphi_t1]; rw [hphi_t] at hprev
        by_cases hS2 : isTypeSGe2 cw s
        · have hge2 : 2 ≤ singleDeg cw t u := hS2.2
          simp only [hS2, ↓reduceIte]
          omega
        · simp only [hS2, ↓reduceIte]
          omega
      · have h2' : 2 ≤ prefixCount cw t (cw.stepEdge s) := by omega
        have hu1 : singleDeg cw (t + 1) u = singleDeg cw t u := hdu.2.2 h2'
        have hw1 : singleDeg cw (t + 1) w = singleDeg cw t w := hdw.2.2 h2'
        have hR : isTypeR cw s := h2'
        have hnotC : ¬ isTypeC cw s := fun h ↦ by
          have := h.2; rw [hsval] at this; omega
        have hnotS : ¬ isTypeSGe2 cw s := fun h ↦ by
          have := h.1; unfold isTypeS at this; rw [hsval] at this; omega
        simp only [hnotS, hnotC, hR, ↓reduceIte]
        rw [hphi_t1]; rw [hphi_t] at hprev
        omega
  have hfin := hmain L le_rfl
  have hcongr : ∀ (P : Fin L → Prop) [DecidablePred P],
      (Finset.univ.filter (fun s : Fin L ↦ s.val < L ∧ P s)) =
        Finset.univ.filter P := fun P _ ↦ by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, s.isLt]
  rw [hcongr (fun s ↦ isTypeSGe2 cw s), hcongr (fun s ↦ isTypeC cw s),
    hcongr (fun s ↦ isTypeR cw s)] at hfin
  omega

private lemma closedCanonWalk_typeI_card {L v : ℕ} (cw : ClosedCanonWalk L v) :
    (Finset.univ.filter (fun s : Fin L ↦ isTypeI cw s)).card = v - 1 := by
  have hv_pos : 0 < v := by
    by_contra h
    have hv0 : v = 0 := by omega
    exact Fin.elim0 (hv0 ▸ cw.w ⟨0, by omega⟩)
  have hbij : (Finset.univ.filter (fun s : Fin L ↦ isTypeI cw s)).card =
      (Finset.univ.erase (⟨0, hv_pos⟩ : Fin v)).card := by
    refine Finset.card_bij (fun s _ ↦ cw.w ⟨s.val + 1, by omega⟩) ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_filter] at hs
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h0
      have hzero : cw.w ⟨0, by omega⟩ = ⟨0, hv_pos⟩ := cw.w_zero
      have hcontr := hs.2 ⟨0, by
        by_contra hL0
        have : L = 0 := by omega
        exact absurd s.isLt (by omega)⟩ (Nat.zero_le _)
      exact hcontr (hzero.trans h0.symm)
    · intro s₁ hs₁ s₂ hs₂ heq
      rw [Finset.mem_filter] at hs₁ hs₂
      have hs₁_lt := s₁.isLt
      have hs₂_lt := s₂.isLt
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hs₂.2 ⟨s₁.val + 1, by omega⟩ (show s₁.val + 1 ≤ s₂.val by omega) heq
      · exact hs₁.2 ⟨s₂.val + 1, by omega⟩ (show s₂.val + 1 ≤ s₁.val by omega) heq.symm
    · intro x hx
      rw [Finset.mem_erase] at hx
      obtain ⟨s₀, hs₀⟩ := cw.surj x
      let S := Finset.univ.filter (fun s : Fin L ↦ cw.w ⟨s.val, by omega⟩ = x)
      have hSne : S.Nonempty := ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₀⟩⟩
      let smin := S.min' hSne
      have hsmin_lt := smin.isLt
      have hsmin_mem : cw.w ⟨smin.val, by omega⟩ = x :=
        (Finset.mem_filter.mp (S.min'_mem hSne)).2
      have hsmin_pos : 0 < smin.val := by
        by_contra h0
        have hs0' : smin.val = 0 := by omega
        have hzero : cw.w ⟨0, by omega⟩ = ⟨0, hv_pos⟩ := cw.w_zero
        rw [show (⟨smin.val, by omega⟩ : Fin (L + 1)) = ⟨0, by omega⟩ from Fin.ext hs0',
          hzero] at hsmin_mem
        exact hx.1 hsmin_mem.symm
      refine ⟨⟨smin.val - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · intro r hr heq
        have hidx : (⟨smin.val - 1 + 1, by omega⟩ : Fin (L + 1)) =
            ⟨smin.val, by omega⟩ := Fin.ext (by dsimp only; omega)
        have heq' : cw.w ⟨r.val, by omega⟩ = x := by
          rw [heq, hidx, hsmin_mem]
        have hle : smin.val ≤ r.val :=
          S.min'_le r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq'⟩)
        have hr' : r.val ≤ smin.val - 1 := hr
        omega
      · have hidx : (⟨smin.val - 1 + 1, by omega⟩ : Fin (L + 1)) =
            ⟨smin.val, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx, hsmin_mem]
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- Every canonical closed walk on `v` vertices traverses at least `v - 1` distinct undirected
edges. -/
theorem ClosedCanonWalk.edge_card_ge {L v : ℕ} (cw : ClosedCanonWalk L v) :
    v - 1 ≤ (Finset.image cw.stepEdge Finset.univ).card := by
  have hI_inj : ∀ s₁ s₂ : Fin L, isTypeI cw s₁ → isTypeI cw s₂ →
      cw.stepEdge s₁ = cw.stepEdge s₂ → s₁ = s₂ := by
    intro s₁ s₂ hI₁ hI₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have h0 := (singleDeg_zero_of_typeI cw hI₂).1
      have hpos : 0 < prefixCount cw s₂.val (cw.stepEdge s₂) :=
        Finset.card_pos.mpr ⟨s₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, heq⟩⟩
      omega
    · have h0 := (singleDeg_zero_of_typeI cw hI₁).1
      have hpos : 0 < prefixCount cw s₁.val (cw.stepEdge s₁) :=
        Finset.card_pos.mpr ⟨s₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, heq.symm⟩⟩
      omega
  calc v - 1
      = (Finset.univ.filter (fun s : Fin L ↦ isTypeI cw s)).card :=
        (closedCanonWalk_typeI_card cw).symm
    _ = (Finset.image cw.stepEdge
          (Finset.univ.filter (fun s : Fin L ↦ isTypeI cw s))).card :=
        (Finset.card_image_of_injOn fun s₁ hs₁ s₂ hs₂ ↦
          hI_inj s₁ s₂ (Finset.mem_filter.mp hs₁).2 (Finset.mem_filter.mp hs₂).2).symm
    _ ≤ (Finset.image cw.stepEdge Finset.univ).card :=
        Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))

private lemma closedCanonWalk_free_card_le {L v : ℕ} (cw : ClosedCanonWalk L v) :
    2 * (v - 1) ≤ L ∧
    (Finset.univ.filter (fun s : Fin L ↦ isFreeStep cw s)).card ≤ 2 * (L - 2 * (v - 1)) := by
  let E : Finset (Fin v × Fin v) := Finset.image cw.stepEdge Finset.univ
  have hI_card := closedCanonWalk_typeI_card cw
  have h0_eq : Finset.univ.filter (fun s : Fin L ↦ prefixCount cw s.val (cw.stepEdge s) = 0) =
      Finset.univ.filter (fun s : Fin L ↦ isTypeI cw s) ∪
      Finset.univ.filter (fun s : Fin L ↦ isTypeC cw s) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, isTypeC]
    constructor
    · intro h; by_cases hI : isTypeI cw s
      · exact Or.inl hI
      · exact Or.inr ⟨hI, h⟩
    · rintro (hI | ⟨_, h⟩)
      · exact (singleDeg_zero_of_typeI cw hI).1
      · exact h
  have hIC_disj : Disjoint
      (Finset.univ.filter (fun s : Fin L ↦ isTypeI cw s))
      (Finset.univ.filter (fun s : Fin L ↦ isTypeC cw s)) := by
    rw [Finset.disjoint_filter]; intro s _ hI hC; exact hC.1 hI
  have h0_card :
      (Finset.univ.filter (fun s : Fin L ↦ prefixCount cw s.val (cw.stepEdge s) = 0)).card =
        E.card := by
    refine Finset.card_bij (fun s _ ↦ cw.stepEdge s)
      (fun s _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ s)) ?_ ?_
    · intro s₁ hs₁ s₂ hs₂ heq
      rw [Finset.mem_filter] at hs₁ hs₂
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hpos : 0 < prefixCount cw s₂.val (cw.stepEdge s₂) :=
          Finset.card_pos.mpr ⟨s₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, heq⟩⟩
        omega
      · have hpos : 0 < prefixCount cw s₁.val (cw.stepEdge s₁) :=
          Finset.card_pos.mpr ⟨s₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, heq.symm⟩⟩
        omega
    · intro e he
      obtain ⟨s₀, _, hs₀⟩ := Finset.mem_image.mp he
      let S := Finset.univ.filter (fun s : Fin L ↦ cw.stepEdge s = e)
      have hSne : S.Nonempty := ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₀⟩⟩
      let smin := S.min' hSne
      have hsmin_e : cw.stepEdge smin = e := (Finset.mem_filter.mp (S.min'_mem hSne)).2
      refine ⟨smin, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hsmin_e⟩
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun r _ ⟨hr, hre⟩ ↦ ?_)
      have hle : smin.val ≤ r.val :=
        S.min'_le r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hre.trans hsmin_e⟩)
      omega
  have hS_card : (Finset.univ.filter (fun s : Fin L ↦ isTypeS cw s)).card = E.card := by
    refine Finset.card_bij (fun s _ ↦ cw.stepEdge s)
      (fun s _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ s)) ?_ ?_
    · intro s₁ hs₁ s₂ hs₂ heq
      rw [Finset.mem_filter] at hs₁ hs₂
      have hmono : ∀ a b : Fin L, a.val < b.val → cw.stepEdge a = cw.stepEdge b →
          prefixCount cw a.val (cw.stepEdge a) < prefixCount cw b.val (cw.stepEdge b) := by
        intro a b hab he
        rw [← he]
        unfold prefixCount
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          exact ⟨lt_trans hr.1 hab, hr.2⟩
        · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, rfl⟩, by simp⟩
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have := hmono s₁ s₂ hlt heq; unfold isTypeS at hs₁ hs₂; omega
      · have := hmono s₂ s₁ hgt heq.symm; unfold isTypeS at hs₁ hs₂; omega
    · intro e he
      obtain ⟨s₀, _, hs₀⟩ := Finset.mem_image.mp he
      let S := Finset.univ.filter (fun s : Fin L ↦ cw.stepEdge s = e)
      have hS_ge2 : 2 ≤ S.card := by
        have h := cw.edge_mult_ge_two s₀
        change 2 ≤ (Finset.univ.filter (fun t : Fin L ↦ cw.stepEdge t = cw.stepEdge s₀)).card at h
        rwa [hs₀] at h
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      let s₁ := S.min' hSne
      have hs₁_mem : s₁ ∈ S := S.min'_mem hSne
      let S' := S.erase s₁
      have hS'ne : S'.Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hs₁_mem]; omega)
      let s₂ := S'.min' hS'ne
      have hs₂_mem' : s₂ ∈ S' := S'.min'_mem hS'ne
      have hs₂_mem : s₂ ∈ S := Finset.mem_of_mem_erase hs₂_mem'
      have hs₂_ne : s₂ ≠ s₁ := Finset.ne_of_mem_erase hs₂_mem'
      have hs₁_lt : s₁.val < s₂.val :=
        lt_of_le_of_ne (S.min'_le s₂ hs₂_mem) (Fin.val_ne_of_ne hs₂_ne.symm)
      have hs₂_e : cw.stepEdge s₂ = e := (Finset.mem_filter.mp hs₂_mem).2
      refine ⟨s₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hs₂_e⟩
      unfold isTypeS prefixCount
      have hsing : Finset.univ.filter (fun r : Fin L ↦ r.val < s₂.val ∧ cw.stepEdge r = e) =
          {s₁} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro ⟨hrlt, hre⟩
          by_contra hne
          have hrS' : r ∈ S' := Finset.mem_erase.mpr
            ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hre⟩⟩
          have hle : s₂.val ≤ r.val := S'.min'_le r hrS'
          omega
        · intro hr; subst hr; exact ⟨hs₁_lt, (Finset.mem_filter.mp hs₁_mem).2⟩
      rw [hs₂_e, hsing, Finset.card_singleton]
  have hpart :
      (Finset.univ.filter (fun s : Fin L ↦ prefixCount cw s.val (cw.stepEdge s) = 0)).card +
      (Finset.univ.filter (fun s : Fin L ↦ isTypeS cw s)).card +
      (Finset.univ.filter (fun s : Fin L ↦ isTypeR cw s)).card = L := by
    let A0 := Finset.univ.filter (fun s : Fin L ↦ prefixCount cw s.val (cw.stepEdge s) = 0)
    let A1 := Finset.univ.filter (fun s : Fin L ↦ isTypeS cw s)
    let A2 := Finset.univ.filter (fun s : Fin L ↦ isTypeR cw s)
    have hd01 : Disjoint A0 A1 := by
      rw [Finset.disjoint_filter]; intro s _ h0 h1; unfold isTypeS at h1; omega
    have hd012 : Disjoint (A0 ∪ A1) A2 := by
      rw [Finset.disjoint_left]; intro s hs h2
      simp only [A0, A1, A2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        isTypeS, isTypeR] at hs h2
      omega
    have hunion : (A0 ∪ A1) ∪ A2 = Finset.univ := by
      ext s
      simp only [A0, A1, A2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        isTypeS, isTypeR, iff_true]
      omega
    calc A0.card + A1.card + A2.card
        = (A0 ∪ A1).card + A2.card := by rw [Finset.card_union_of_disjoint hd01]
      _ = ((A0 ∪ A1) ∪ A2).card := (Finset.card_union_of_disjoint hd012).symm
      _ = L := by rw [hunion, Finset.card_univ, Fintype.card_fin]
  have hIC_eq : (Finset.univ.filter (fun s : Fin L ↦ isTypeI cw s)).card +
      (Finset.univ.filter (fun s : Fin L ↦ isTypeC cw s)).card = E.card := by
    rw [← Finset.card_union_of_disjoint hIC_disj, ← h0_eq, h0_card]
  have hpot := closedCanonWalk_potential_bound cw
  have hfree_le :
      (Finset.univ.filter (fun s : Fin L ↦ isFreeStep cw s)).card ≤
      (Finset.univ.filter (fun s : Fin L ↦ isTypeC cw s)).card +
      (Finset.univ.filter (fun s : Fin L ↦ isTypeR cw s)).card +
      (Finset.univ.filter (fun s : Fin L ↦ isTypeSGe2 cw s)).card := by
    have hsub : Finset.univ.filter (fun s : Fin L ↦ isFreeStep cw s) ⊆
        (Finset.univ.filter (fun s : Fin L ↦ isTypeC cw s) ∪
         Finset.univ.filter (fun s : Fin L ↦ isTypeR cw s)) ∪
        Finset.univ.filter (fun s : Fin L ↦ isTypeSGe2 cw s) := by
      intro s hs
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, isFreeStep]
        at hs ⊢
      tauto
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  exact ⟨by omega, by omega⟩

/-- Every canonical closed walk of length `L` on `v` vertices with every edge traversed at least
twice satisfies `2 * (v - 1) ≤ L`. -/
theorem ClosedCanonWalk.two_mul_sub_one_le {L v : ℕ} (cw : ClosedCanonWalk L v) :
    2 * (v - 1) ≤ L :=
  (closedCanonWalk_free_card_le cw).1

private def encodeClosedCanonWalk {L v : ℕ} (cw : ClosedCanonWalk L v) :
    Fin L → Fin 2 ⊕ Fin v := fun s ↦
  if isTypeI cw s then Sum.inl 0
  else if isFreeStep cw s then Sum.inr (cw.w ⟨s.val + 1, by omega⟩)
  else Sum.inl 1

private lemma encodeClosedCanonWalk_injective {L v : ℕ} :
    Function.Injective (encodeClosedCanonWalk (L := L) (v := v)) := by
  intro cw₁ cw₂ hcode
  have hw : ∀ k : ℕ, (hk : k ≤ L) →
      ∀ j : ℕ, (hj : j ≤ k) → cw₁.w ⟨j, by omega⟩ = cw₂.w ⟨j, by omega⟩ := by
    intro k
    induction k with
    | zero =>
      intro _ j hj
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0
      have hv_pos : 0 < v := by
        by_contra h
        have hv0 : v = 0 := by omega
        exact Fin.elim0 (hv0 ▸ cw₁.w ⟨0, by omega⟩)
      have h1 : cw₁.w ⟨0, by omega⟩ = ⟨0, hv_pos⟩ := cw₁.w_zero
      have h2 : cw₂.w ⟨0, by omega⟩ = ⟨0, hv_pos⟩ := cw₂.w_zero
      exact h1.trans h2.symm
    | succ k ih =>
      intro hk j hj
      by_cases hjk : j ≤ k
      · exact ih (by omega) j hjk
      · have hjeq : j = k + 1 := by omega
        subst hjeq
        let s : Fin L := ⟨k, by omega⟩
        have hcs := congrFun hcode s
        simp only [encodeClosedCanonWalk] at hcs
        have hpre_w : ∀ r : Fin (k + 1), cw₁.w ⟨r.val, by omega⟩ = cw₂.w ⟨r.val, by omega⟩ :=
          fun r ↦ ih (by omega) r.val (Nat.le_of_lt_succ r.isLt)
        have hpre_edge : ∀ r : Fin L, r.val < k → cw₁.stepEdge r = cw₂.stepEdge r :=
          fun r hr ↦ by
            simp only [ClosedCanonWalk.stepEdge, ih (by omega) r.val (by omega),
              ih (by omega) (r.val + 1) (by omega)]
        have hpre_cnt : ∀ e : Fin v × Fin v,
            prefixCount cw₁ k e = prefixCount cw₂ k e := fun e ↦ by
          unfold prefixCount; congr 1; ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨hr, he⟩ ↦ ⟨hr, (hpre_edge r hr).symm.trans he⟩,
                 fun ⟨hr, he⟩ ↦ ⟨hr, (hpre_edge r hr).trans he⟩⟩
        by_cases hI₁ : isTypeI cw₁ s
        · simp only [hI₁, ↓reduceIte] at hcs
          have hI₂ : isTypeI cw₂ s := by
            by_contra hno
            simp only [hno, ↓reduceIte] at hcs
            split_ifs at hcs; simp at hcs
          have hv1 := cw₁.first_order s hI₁
          have hv2 := cw₂.first_order s hI₂
          have himg :
              Finset.image (fun t : Fin (k + 1) ↦ cw₁.w ⟨t.val, by omega⟩) Finset.univ =
              Finset.image (fun t : Fin (k + 1) ↦ cw₂.w ⟨t.val, by omega⟩) Finset.univ := by
            congr 1; funext t; exact hpre_w t
          exact Fin.ext (by rw [hv1, hv2, himg])
        · simp only [hI₁, ↓reduceIte] at hcs
          have hI₂ : ¬ isTypeI cw₂ s := by
            intro h2; simp only [h2, ↓reduceIte] at hcs
            split_ifs at hcs; simp at hcs
          simp only [hI₂, ↓reduceIte] at hcs
          by_cases hF₁ : isFreeStep cw₁ s
          · simp only [hF₁, ↓reduceIte] at hcs
            have hF₂ : isFreeStep cw₂ s := by
              by_contra h2; simp only [h2, ↓reduceIte] at hcs; simp at hcs
            simp only [hF₂, ↓reduceIte] at hcs
            exact Sum.inr.inj hcs
          · simp only [hF₁, ↓reduceIte] at hcs
            have hF₂ : ¬ isFreeStep cw₂ s := by
              intro h2; simp only [h2, ↓reduceIte] at hcs; simp at hcs
            have hu_eq : cw₁.w ⟨k, by omega⟩ = cw₂.w ⟨k, by omega⟩ := ih (by omega) k le_rfl
            let u := cw₁.w ⟨k, by omega⟩
            have hsval : s.val = k := rfl
            have hS₁ : isTypeS cw₁ s ∧ singleDeg cw₁ k u ≤ 1 := by
              unfold isFreeStep isTypeC isTypeR isTypeSGe2 isTypeS at hF₁
              push Not at hF₁
              have h1 := hF₁.1 hI₁
              have h2 := hF₁.2.1
              rw [hsval] at h1 h2
              have hpc : prefixCount cw₁ k (cw₁.stepEdge s) = 1 := by omega
              have h3 : singleDeg cw₁ k u < 2 := hF₁.2.2 hpc
              exact ⟨hpc, by omega⟩
            have hS₂ : isTypeS cw₂ s := by
              unfold isFreeStep isTypeC isTypeR isTypeSGe2 isTypeS at hF₂
              push Not at hF₂
              have h1 := hF₂.1 hI₂
              have h2 := hF₂.2.1
              unfold isTypeS
              rw [hsval] at h1 h2 ⊢
              omega
            let S := Finset.univ.filter (fun y : Fin v ↦
              y ≠ u ∧ prefixCount cw₁ k (min u y, max u y) = 1)
            have hmem₁ : cw₁.w ⟨k + 1, by omega⟩ ∈ S := by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨(cw₁.ne_succ s).symm, hS₁.1⟩
            have hmem₂ : cw₂.w ⟨k + 1, by omega⟩ ∈ S := by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hpre_cnt]
              have hne₂ : cw₂.w ⟨k + 1, by omega⟩ ≠ u := by
                rw [show u = cw₂.w ⟨k, by omega⟩ from hu_eq]
                exact (cw₂.ne_succ s).symm
              refine ⟨hne₂, ?_⟩
              have hce : (min u (cw₂.w ⟨k + 1, by omega⟩), max u (cw₂.w ⟨k + 1, by omega⟩)) =
                  cw₂.stepEdge s := by
                dsimp only [ClosedCanonWalk.stepEdge, s, u]; rw [hu_eq]
              rw [hce]; exact hS₂
            have hcard : S.card ≤ 1 := hS₁.2
            exact Finset.card_le_one.mp hcard _ hmem₁ _ hmem₂
  cases cw₁; cases cw₂
  congr; funext t; exact hw L le_rfl t.val (Nat.le_of_lt_succ t.isLt)

/-- Every type `ClosedCanonWalk L v` is finite. -/
instance instFiniteClosedCanonWalk (L v : ℕ) : Finite (ClosedCanonWalk L v) :=
  Finite.of_injective (encodeClosedCanonWalk (L := L) (v := v)) encodeClosedCanonWalk_injective

/-- General-length Füredi–Komlós canonical closed-walk counting bound:
`Nat.card (ClosedCanonWalk L v) ≤ 4 ^ L * v ^ (2 * (L - 2 * (v - 1)))`. -/
theorem card_closedCanonWalk_le (L v : ℕ) :
    Nat.card (ClosedCanonWalk L v) ≤ 4 ^ L * v ^ (2 * (L - 2 * (v - 1))) := by
  by_cases hv0 : v = 0
  · subst hv0
    have hempty : IsEmpty (ClosedCanonWalk L 0) := ⟨fun cw ↦ Fin.elim0 (cw.w ⟨0, by omega⟩)⟩
    rw [Finite.card_eq_zero_iff.mpr hempty]
    exact Nat.zero_le _
  · have hv_pos : 1 ≤ v := Nat.pos_of_ne_zero hv0
    let R := 2 * (L - 2 * (v - 1))
    let Target : Finset (Fin L → Fin 2 ⊕ Fin v) :=
      Finset.univ.filter (fun f ↦ (Finset.univ.filter (fun s ↦ (f s).isRight)).card ≤ R)
    have hmem : ∀ cw : ClosedCanonWalk L v, encodeClosedCanonWalk cw ∈ Target := fun cw ↦ by
      simp only [Target, Finset.mem_filter, Finset.mem_univ, true_and]
      have hsub : Finset.univ.filter (fun s : Fin L ↦ (encodeClosedCanonWalk cw s).isRight) ⊆
          Finset.univ.filter (fun s : Fin L ↦ isFreeStep cw s) := by
        intro s hs
        rw [Finset.mem_filter] at hs ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hsr := hs.2
        simp only [encodeClosedCanonWalk] at hsr
        by_cases h1 : isTypeI cw s
        · simp [h1] at hsr
        · by_cases h2 : isFreeStep cw s
          · exact h2
          · simp [h1, h2] at hsr
      exact (Finset.card_le_card hsub).trans (closedCanonWalk_free_card_le cw).2
    have hcard_le : Nat.card (ClosedCanonWalk L v) ≤ Target.card := by
      simpa [Nat.card_coe_set_eq] using
        Nat.card_le_card_of_injective (fun cw ↦ (⟨encodeClosedCanonWalk cw, hmem cw⟩ : Target))
          (fun a b h ↦ encodeClosedCanonWalk_injective (congrArg Subtype.val h))
    refine hcard_le.trans ?_
    have hTarget_sub : Target ⊆
        (Finset.univ.powerset.filter (fun A : Finset (Fin L) ↦ A.card ≤ R)).biUnion
          (fun A ↦ Finset.univ.filter (fun f : Fin L → Fin 2 ⊕ Fin v ↦
            Finset.univ.filter (fun s ↦ (f s).isRight) = A)) := by
      intro f hf
      simp only [Target, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      exact Finset.mem_biUnion.mpr ⟨Finset.univ.filter (fun s ↦ (f s).isRight),
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hf⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hfiber : ∀ A : Finset (Fin L), A.card ≤ R →
        (Finset.univ.filter (fun f : Fin L → Fin 2 ⊕ Fin v ↦
          Finset.univ.filter (fun s ↦ (f s).isRight) = A)).card ≤ 2 ^ L * v ^ R := by
      intro A hA
      let Fiber := Finset.univ.filter (fun f : Fin L → Fin 2 ⊕ Fin v ↦
        Finset.univ.filter (fun s ↦ (f s).isRight) = A)
      let e : Fiber ↪
          (({s : Fin L // s ∉ A} → Fin 2) × ({s : Fin L // s ∈ A} → Fin v)) :=
        { toFun := fun f ↦
            (fun s ↦ match f.val s.val with | Sum.inl b => b | Sum.inr _ => ⟨0, by norm_num⟩,
             fun s ↦ match f.val s.val with | Sum.inr x => x | Sum.inl _ => ⟨0, hv_pos⟩)
          inj' := fun f₁ f₂ heq ↦ by
            apply Subtype.ext; funext s
            have hA₁ := (Finset.mem_filter.mp f₁.property).2
            have hA₂ := (Finset.mem_filter.mp f₂.property).2
            by_cases hs : s ∈ A
            · have h2 := congrFun (congrArg Prod.snd heq) ⟨s, hs⟩
              have hr₁ : (f₁.val s).isRight = true := by
                rw [← hA₁] at hs; exact (Finset.mem_filter.mp hs).2
              have hr₂ : (f₂.val s).isRight = true := by
                rw [← hA₂] at hs; exact (Finset.mem_filter.mp hs).2
              cases hf₁ : f₁.val s <;> cases hf₂ : f₂.val s <;> simp_all
            · have h1 := congrFun (congrArg Prod.fst heq) ⟨s, hs⟩
              have hr₁ : ¬ (f₁.val s).isRight = true := fun hr ↦ hs (hA₁ ▸ by simp [hr])
              have hr₂ : ¬ (f₂.val s).isRight = true := fun hr ↦ hs (hA₂ ▸ by simp [hr])
              cases hf₁ : f₁.val s <;> cases hf₂ : f₂.val s <;> simp_all }
      have hcard_f : Fiber.card ≤
          Fintype.card (({s : Fin L // s ∉ A} → Fin 2) × ({s : Fin L // s ∈ A} → Fin v)) := by
        simpa [Fintype.card_coe] using Fintype.card_le_of_injective e e.injective
      refine hcard_f.trans ?_
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_coe]
      have hnotA : Fintype.card {s : Fin L // s ∉ A} ≤ L :=
        (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hnotA)
        (Nat.pow_le_pow_right hv_pos hA)
    calc Target.card
        ≤ ∑ A ∈ Finset.univ.powerset.filter (fun A : Finset (Fin L) ↦ A.card ≤ R),
            (Finset.univ.filter (fun f : Fin L → Fin 2 ⊕ Fin v ↦
              Finset.univ.filter (fun s ↦ (f s).isRight) = A)).card :=
          (Finset.card_le_card hTarget_sub).trans Finset.card_biUnion_le
      _ ≤ ∑ _A ∈ Finset.univ.powerset.filter (fun A : Finset (Fin L) ↦ A.card ≤ R),
            (2 ^ L * v ^ R) :=
          Finset.sum_le_sum fun A hA ↦ hfiber A (Finset.mem_filter.mp hA).2
      _ = (Finset.univ.powerset.filter (fun A : Finset (Fin L) ↦ A.card ≤ R)).card *
            (2 ^ L * v ^ R) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 ^ L * (2 ^ L * v ^ R) :=
          Nat.mul_le_mul_right _
            ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp))
      _ = 4 ^ L * v ^ R := by
          rw [← mul_assoc, ← mul_pow]
          norm_num

/-- Every type `CanonWalk m v` is finite. -/
instance instFiniteCanonWalk (m v : ℕ) : Finite (CanonWalk m v) :=
  Finite.of_injective (CanonWalk.toClosedCanonWalk (m := m) (v := v))
    CanonWalk.toClosedCanonWalk_injective

/-- Canonical walk counting bound: `Nat.card (CanonWalk m v) ≤ 16 ^ m * v ^ (4 * (m + 1 - v))`. -/
theorem card_canonWalk_le (m v : ℕ) :
    Nat.card (CanonWalk m v) ≤ 16 ^ m * v ^ (4 * (m + 1 - v)) := by
  by_cases hv0 : v = 0
  · subst hv0
    have hempty : IsEmpty (CanonWalk m 0) := ⟨fun cw ↦ Fin.elim0 (cw.w ⟨0, by omega⟩)⟩
    rw [Finite.card_eq_zero_iff.mpr hempty]
    exact Nat.zero_le _
  · have hcard : Nat.card (CanonWalk m v) ≤ Nat.card (ClosedCanonWalk (2 * m) v) :=
      Nat.card_le_card_of_injective _ CanonWalk.toClosedCanonWalk_injective
    refine hcard.trans ((card_closedCanonWalk_le (2 * m) v).trans_eq ?_)
    rw [show 4 ^ (2 * m) = 16 ^ m by rw [pow_mul]; norm_num,
      show 2 * (2 * m - 2 * (v - 1)) = 4 * (m + 1 - v) by omega]

/-! ### Canonicalization of valid bipartite walks -/

private def walkVertSet {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n)) : Finset (Fin p ⊕ Fin n) :=
  Finset.image (fun s : Fin (2 * m) ↦ walkVertex hm ij ⟨s.val, by omega⟩) Finset.univ

private lemma walkVertex_mem_walkVertSet {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n)) (s : Fin (2 * m + 1)) :
    walkVertex hm ij s ∈ walkVertSet hm ij := by
  by_cases hs : s.val < 2 * m
  · exact Finset.mem_image.mpr ⟨⟨s.val, hs⟩, Finset.mem_univ _, rfl⟩
  · have hs_eq : s.val = 2 * m := by omega
    have h0 : walkVertex hm ij s = walkVertex hm ij ⟨0, by omega⟩ := by
      unfold walkVertex
      simp [hs_eq, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    rw [h0]
    exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩

private def walkFirstIdx {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n))
    (x : Fin p ⊕ Fin n) (hx : x ∈ walkVertSet hm ij) : ℕ :=
  ((Finset.univ.filter (fun s : Fin (2 * m) ↦ walkVertex hm ij ⟨s.val, by omega⟩ = x)).min'
    (by
      obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hx
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩)).val

private def walkRank {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n))
    (x : Fin p ⊕ Fin n) (hx : x ∈ walkVertSet hm ij) : Fin (walkVertSet hm ij).card :=
  ⟨((walkVertSet hm ij).attach.filter
      (fun y ↦ walkFirstIdx hm ij y.val y.property < walkFirstIdx hm ij x hx)).card, by
    have hss : (walkVertSet hm ij).attach.filter
        (fun y ↦ walkFirstIdx hm ij y.val y.property < walkFirstIdx hm ij x hx) ⊂
        (walkVertSet hm ij).attach := by
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      exact ⟨⟨x, hx⟩, Finset.mem_attach _ _, by simp⟩
    simpa using Finset.card_lt_card hss⟩

private lemma walkFirstIdx_inj {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n))
    {x y : Fin p ⊕ Fin n} (hx : x ∈ walkVertSet hm ij) (hy : y ∈ walkVertSet hm ij)
    (heq : walkFirstIdx hm ij x hx = walkFirstIdx hm ij y hy) : x = y := by
  let Sx := Finset.univ.filter (fun s : Fin (2 * m) ↦ walkVertex hm ij ⟨s.val, by omega⟩ = x)
  let Sy := Finset.univ.filter (fun s : Fin (2 * m) ↦ walkVertex hm ij ⟨s.val, by omega⟩ = y)
  have hSx : Sx.Nonempty := by
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hx
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
  have hSy : Sy.Nonempty := by
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hy
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
  have hx_eq := (Finset.mem_filter.mp (Sx.min'_mem hSx)).2
  have hy_eq := (Finset.mem_filter.mp (Sy.min'_mem hSy)).2
  rw [← hx_eq, show Sx.min' hSx = Sy.min' hSy from Fin.ext heq, hy_eq]

private lemma walkRank_inj {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n))
    {x y : Fin p ⊕ Fin n} (hx : x ∈ walkVertSet hm ij) (hy : y ∈ walkVertSet hm ij)
    (heq : walkRank hm ij x hx = walkRank hm ij y hy) : x = y := by
  have hlt_imp : ∀ {a b : Fin p ⊕ Fin n} (ha : a ∈ walkVertSet hm ij) (hb : b ∈ walkVertSet hm ij),
      walkFirstIdx hm ij a ha < walkFirstIdx hm ij b hb →
      (walkRank hm ij a ha).val < (walkRank hm ij b hb).val := fun ha hb hlt ↦ by
    dsimp only [walkRank]
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz ↦ ?_).mpr
      ⟨⟨_, ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hlt⟩, by simp⟩)
    simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hz ⊢; omega
  by_contra hne
  have hval := congrArg Fin.val heq
  rcases lt_or_gt_of_ne (fun h ↦ hne (walkFirstIdx_inj hm ij hx hy h)) with hlt | hgt
  · exact absurd hval (ne_of_lt (hlt_imp hx hy hlt))
  · exact absurd hval (ne_of_gt (hlt_imp hy hx hgt))

private lemma walkFirstIdx_le {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n)) (s : Fin (2 * m)) :
    walkFirstIdx hm ij (walkVertex hm ij ⟨s.val, by omega⟩)
      (walkVertex_mem_walkVertSet hm ij ⟨s.val, by omega⟩) ≤ s.val := by
  let Ss := Finset.univ.filter (fun r : Fin (2 * m) ↦
    walkVertex hm ij ⟨r.val, by omega⟩ = walkVertex hm ij ⟨s.val, by omega⟩)
  exact Ss.min'_le s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)

private lemma walkRank_congr {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n)) {x y : Fin p ⊕ Fin n}
    (hx : x ∈ walkVertSet hm ij) (hy : y ∈ walkVertSet hm ij) (h : x = y) :
    walkRank hm ij x hx = walkRank hm ij y hy := by
  subst h; rfl

private lemma walkEdge_eq_iff_rank_pair {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n)) (s t : Fin (2 * m)) :
    let rk (k : Fin (2 * m + 1)) :=
      walkRank hm ij (walkVertex hm ij k) (walkVertex_mem_walkVertSet hm ij k)
    walkEdge hm ij t = walkEdge hm ij s ↔
      (min (rk ⟨t.val, by omega⟩) (rk ⟨t.val + 1, by omega⟩),
       max (rk ⟨t.val, by omega⟩) (rk ⟨t.val + 1, by omega⟩)) =
      (min (rk ⟨s.val, by omega⟩) (rk ⟨s.val + 1, by omega⟩),
       max (rk ⟨s.val, by omega⟩) (rk ⟨s.val + 1, by omega⟩)) := by
  dsimp only
  rw [walkEdge_eq_iff_pair, pair_min_max_eq_iff]
  constructor
  · intro hp
    have h1 : walkVertex hm ij ⟨t.val, by omega⟩ ∈
        ({walkVertex hm ij ⟨s.val, by omega⟩,
          walkVertex hm ij ⟨s.val + 1, by omega⟩} : Finset (Fin p ⊕ Fin n)) :=
      hp ▸ Finset.mem_insert_self _ _
    have h2 : walkVertex hm ij ⟨t.val + 1, by omega⟩ ∈
        ({walkVertex hm ij ⟨s.val, by omega⟩,
          walkVertex hm ij ⟨s.val + 1, by omega⟩} : Finset (Fin p ⊕ Fin n)) :=
      hp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
    · exact absurd (h1a.trans h2a.symm) (walkVertex_ne_succ hm ij t)
    · exact Or.inl ⟨walkRank_congr hm ij _ _ h1a, walkRank_congr hm ij _ _ h2b⟩
    · exact Or.inr ⟨walkRank_congr hm ij _ _ h1b, walkRank_congr hm ij _ _ h2a⟩
    · exact absurd (h1b.trans h2b.symm) (walkVertex_ne_succ hm ij t)
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [walkRank_inj hm ij _ _ h1, walkRank_inj hm ij _ _ h2]
    · rw [walkRank_inj hm ij _ _ h1, walkRank_inj hm ij _ _ h2, Finset.pair_comm]

private def canonicalizeWalkObj {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n)) (hmult : isValidWalk hm ij) :
    CanonWalk m (walkVertSet hm ij).card :=
  { w := fun s ↦ walkRank hm ij (walkVertex hm ij s) (walkVertex_mem_walkVertSet hm ij s)
    w_zero := by
      apply Fin.ext
      have hf0 : walkFirstIdx hm ij (walkVertex hm ij ⟨0, by omega⟩)
          (walkVertex_mem_walkVertSet hm ij ⟨0, by omega⟩) = 0 :=
        Nat.eq_zero_of_le_zero (walkFirstIdx_le hm ij ⟨0, by omega⟩)
      simp only [walkRank, hf0, Nat.not_lt_zero, Finset.filter_false, Finset.card_empty]
    w_last := by
      have h0 : walkVertex hm ij ⟨2 * m, by omega⟩ = walkVertex hm ij ⟨0, by omega⟩ := by
        unfold walkVertex
        simp [Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
      exact walkRank_congr hm ij _ _ h0
    ne_succ := fun s heq ↦ walkVertex_ne_succ hm ij s (walkRank_inj hm ij _ _ heq)
    surj := fun x ↦ by
      have hbij := (Fintype.bijective_iff_injective_and_card
        (fun a : walkVertSet hm ij ↦ walkRank hm ij a.val a.property)).mpr
        ⟨fun a b hab ↦ Subtype.ext (walkRank_inj hm ij a.property b.property hab), by simp⟩
      obtain ⟨⟨y, hy⟩, hyx⟩ := hbij.2 x
      obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hy
      exact ⟨s, (walkRank_congr hm ij _ _ hs).trans hyx⟩
    first_order := fun s hnew ↦ by
      have hnot_last : s.val + 1 < 2 * m := by
        by_contra h
        have heq : s.val + 1 = 2 * m := by omega
        have hlast : walkVertex hm ij ⟨s.val + 1, by omega⟩ =
            walkVertex hm ij ⟨0, by omega⟩ := by
          unfold walkVertex
          simp [heq, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
        exact hnew ⟨0, by omega⟩ (Nat.zero_le _) (walkRank_congr hm ij _ _ hlast.symm)
      have hfirst_eq : walkFirstIdx hm ij (walkVertex hm ij ⟨s.val + 1, by omega⟩)
          (walkVertex_mem_walkVertSet hm ij ⟨s.val + 1, by omega⟩) = s.val + 1 := by
        apply le_antisymm (walkFirstIdx_le hm ij ⟨s.val + 1, hnot_last⟩)
        let Sx := Finset.univ.filter (fun r : Fin (2 * m) ↦
          walkVertex hm ij ⟨r.val, by omega⟩ = walkVertex hm ij ⟨s.val + 1, by omega⟩)
        have hSx : Sx.Nonempty :=
          ⟨⟨s.val + 1, hnot_last⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        let rmin := Sx.min' hSx
        have hrmin_eq : walkVertex hm ij ⟨rmin.val, by omega⟩ =
            walkVertex hm ij ⟨s.val + 1, by omega⟩ :=
          (Finset.mem_filter.mp (Sx.min'_mem hSx)).2
        by_contra hlt
        have hrlt : rmin.val < s.val + 1 := Nat.lt_of_not_ge hlt
        exact hnew rmin (by omega) (walkRank_congr hm ij _ _ hrmin_eq)
      simp only [walkRank, hfirst_eq]
      refine Finset.card_bij (fun y _ ↦ walkRank hm ij y.val y.property) ?_ ?_ ?_
      · intro y hy
        have hlt : walkFirstIdx hm ij y.val y.property < s.val + 1 := (Finset.mem_filter.mp hy).2
        let Sy := Finset.univ.filter (fun r : Fin (2 * m) ↦
          walkVertex hm ij ⟨r.val, by omega⟩ = y.val)
        have hSy : Sy.Nonempty := by
          obtain ⟨r, _, hr⟩ := Finset.mem_image.mp y.property
          exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
        let rmin := Sy.min' hSy
        have hrmin_eq : walkVertex hm ij ⟨rmin.val, by omega⟩ = y.val :=
          (Finset.mem_filter.mp (Sy.min'_mem hSy)).2
        exact Finset.mem_image.mpr
          ⟨⟨rmin.val, hlt⟩, Finset.mem_univ _, walkRank_congr hm ij _ _ hrmin_eq⟩
      · intro y₁ _ y₂ _ heq; exact Subtype.ext (walkRank_inj hm ij y₁.property y₂.property heq)
      · intro b hb
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hb
        exact ⟨⟨walkVertex hm ij ⟨t.val, by omega⟩,
            walkVertex_mem_walkVertSet hm ij ⟨t.val, by omega⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
            lt_of_le_of_lt (walkFirstIdx_le hm ij ⟨t.val, by omega⟩) t.isLt⟩, rfl⟩
    edge_mult_ge_two := fun s ↦ by
      refine (hmult s).trans_eq (congrArg Finset.card (by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact walkEdge_eq_iff_rank_pair hm ij s t)) }

/-- Canonicalize a valid closed bipartite walk `(i, j)` into a `CanonWalk m v` with `v ≤ m + 1`. -/
def canonicalizeWalk {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n)) (hmult : isValidWalk hm ij) :
    Σ v : ℕ, {_cw : CanonWalk m v // v ≤ m + 1} :=
  ⟨(walkVertSet hm ij).card,
    ⟨canonicalizeWalkObj hm ij hmult, by
      have := (canonicalizeWalkObj hm ij hmult).toClosedCanonWalk.two_mul_sub_one_le; omega⟩⟩

private lemma canonicalizeWalk_w_eq_iff {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n)) (hmult : isValidWalk hm ij)
    (a b : Fin (2 * m + 1)) :
    (canonicalizeWalk hm ij hmult).2.val.w a = (canonicalizeWalk hm ij hmult).2.val.w b ↔
      walkVertex hm ij a = walkVertex hm ij b := by
  constructor
  · intro h
    exact walkRank_inj hm ij (walkVertex_mem_walkVertSet hm ij a)
      (walkVertex_mem_walkVertSet hm ij b) h
  · intro h
    exact walkRank_congr hm ij _ _ h

/-- Number of distinct vertices in a canonicalized walk is always positive. -/
theorem canonicalizeWalk_v_pos {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n)) (hmult : isValidWalk hm ij) :
    1 ≤ (canonicalizeWalk hm ij hmult).1 :=
  Finset.card_pos.mpr ⟨walkVertex hm ij ⟨0, by omega⟩,
    walkVertex_mem_walkVertSet hm ij ⟨0, by omega⟩⟩

/-- Every valid closed bipartite walk with `v` distinct vertices traverses at least `v - 1`
distinct undirected edges. -/
theorem canonicalizeWalk_edge_card_ge {p n m : ℕ} (hm : 0 < m)
    (ij : (Fin m → Fin p) × (Fin m → Fin n)) (hmult : isValidWalk hm ij) :
    (canonicalizeWalk hm ij hmult).1 - 1 ≤
      (Finset.image (walkEdge hm ij) Finset.univ).card := by
  let cw := (canonicalizeWalk hm ij hmult).2.val.toClosedCanonWalk
  have heq_iff : ∀ s t : Fin (2 * m), walkEdge hm ij s = walkEdge hm ij t ↔
      cw.stepEdge s = cw.stepEdge t := fun s t ↦
    walkEdge_eq_iff_rank_pair hm ij t s
  have h1 : (Finset.image cw.stepEdge Finset.univ).card =
      (Finset.image (walkEdge hm ij) Finset.univ).card := by
    refine Finset.card_bij
      (fun e he ↦ walkEdge hm ij (Classical.choose (Finset.mem_image.mp he)))
      (fun _ _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _)) ?_ ?_
    · intro e₁ he₁ e₂ he₂ heq
      have hc1 := (Classical.choose_spec (Finset.mem_image.mp he₁)).2
      have hc2 := (Classical.choose_spec (Finset.mem_image.mp he₂)).2
      rw [← hc1, ← hc2, ← heq_iff]; exact heq
    · intro e he
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp he
      refine ⟨cw.stepEdge s, Finset.mem_image_of_mem _ (Finset.mem_univ s), ?_⟩
      rw [heq_iff]
      exact (Classical.choose_spec
        (Finset.mem_image.mp (Finset.mem_image_of_mem cw.stepEdge (Finset.mem_univ s)))).2
  rw [← h1]
  exact cw.edge_card_ge

/-- Decidable predicate stating that `ij` is valid and has canonical walk `cw`. -/
@[expose] def hasCanonWalk {p n m v : ℕ} (hm : 0 < m) (cw : CanonWalk m v)
    (ij : (Fin m → Fin p) × (Fin m → Fin n)) : Prop :=
  if h : isValidWalk hm ij then
    (canonicalizeWalk hm ij h).1 = v ∧
      ∀ t : Fin (2 * m + 1), ((canonicalizeWalk hm ij h).2.val.w t).val = (cw.w t).val
  else False

/-- Unfolding lemma for `hasCanonWalk`. -/
theorem hasCanonWalk_def {p n m v : ℕ} (hm : 0 < m) (cw : CanonWalk m v)
    (ij : (Fin m → Fin p) × (Fin m → Fin n)) :
    hasCanonWalk hm cw ij ↔
      if h : isValidWalk hm ij then
        (canonicalizeWalk hm ij h).1 = v ∧
          ∀ t : Fin (2 * m + 1), ((canonicalizeWalk hm ij h).2.val.w t).val = (cw.w t).val
      else False := Iff.rfl

instance instDecidableHasCanonWalk {p n m v : ℕ} (hm : 0 < m) (cw : CanonWalk m v)
    (ij : (Fin m → Fin p) × (Fin m → Fin n)) : Decidable (hasCanonWalk hm cw ij) := by
  unfold hasCanonWalk
  by_cases h : isValidWalk hm ij
  · simp only [h, ↓reduceDIte]
    exact instDecidableAnd
  · simp only [h, ↓reduceDIte]
    exact isFalse id

/-- Fiber size bound: at most `(K * n) ^ v` bipartite closed walks map to any fixed canonical walk
`cw : CanonWalk m v` whenever `p ≤ K * n` and `1 ≤ K`. -/
theorem card_walks_of_canonWalk_le {p n m v : ℕ} (hm : 0 < m)
    (cw : CanonWalk m v) {K : ℕ} (hK1 : 1 ≤ K) (hpK : p ≤ K * n) :
    (Finset.univ.filter (fun ij : (Fin m → Fin p) × (Fin m → Fin n) ↦
      hasCanonWalk hm cw ij)).card ≤ (K * n) ^ v := by
  let Fiber := Finset.univ.filter (fun ij : (Fin m → Fin p) × (Fin m → Fin n) ↦
    hasCanonWalk hm cw ij)
  let Sw (x : Fin v) : Finset (Fin (2 * m)) :=
    Finset.univ.filter (fun s : Fin (2 * m) ↦ cw.w ⟨s.val, by omega⟩ = x)
  have hSw : ∀ x : Fin v, (Sw x).Nonempty := fun x ↦ by
    obtain ⟨s, hs⟩ := cw.surj x
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
  let witness (x : Fin v) : Fin (2 * m) := (Sw x).min' (hSw x)
  have hwitness_eq : ∀ x : Fin v, cw.w ⟨(witness x).val, by omega⟩ = x := fun x ↦
    (Finset.mem_filter.mp ((Sw x).min'_mem (hSw x))).2
  let valMap : Fiber → (Fin v → Fin (K * n)) := fun f x ↦
    match walkVertex hm f.val ⟨(witness x).val, by omega⟩ with
    | Sum.inl a => ⟨a.val, lt_of_lt_of_le a.isLt hpK⟩
    | Sum.inr b => ⟨b.val, lt_of_lt_of_le b.isLt (Nat.le_mul_of_pos_left n hK1)⟩
  have hval_inj : Function.Injective valMap := by
    intro f₁ f₂ heq
    have hf₁ := (Finset.mem_filter.mp f₁.property).2
    have hf₂ := (Finset.mem_filter.mp f₂.property).2
    unfold hasCanonWalk at hf₁ hf₂
    by_cases hmult₁ : isValidWalk hm f₁.val
    · by_cases hmult₂ : isValidWalk hm f₂.val
      · simp only [hmult₁, ↓reduceDIte] at hf₁
        simp only [hmult₂, ↓reduceDIte] at hf₂
        have hvertex_eq : ∀ s : Fin (2 * m),
            walkVertex hm f₁.val ⟨s.val, by omega⟩ = walkVertex hm f₂.val ⟨s.val, by omega⟩ := by
          intro s
          let x := cw.w ⟨s.val, by omega⟩
          have hw_at_wit : walkVertex hm f₁.val ⟨(witness x).val, by omega⟩ =
              walkVertex hm f₂.val ⟨(witness x).val, by omega⟩ := by
            have h1 := congrArg Fin.val (congrFun heq x)
            simp only [valMap, walkVertex] at h1 ⊢
            by_cases hp : (witness x).val % 2 = 0
            · simp only [hp, ↓reduceDIte] at h1 ⊢
              exact congrArg Sum.inl (Fin.ext h1)
            · simp only [hp, ↓reduceDIte] at h1 ⊢
              exact congrArg Sum.inr (Fin.ext h1)
          have hsame_in : ∀ (ij : (Fin m → Fin p) × (Fin m → Fin n))
              (hmult : isValidWalk hm ij)
              (hcan : ∀ t : Fin (2 * m + 1),
                ((canonicalizeWalk hm ij hmult).2.val.w t).val = (cw.w t).val),
              walkVertex hm ij ⟨s.val, by omega⟩ =
                walkVertex hm ij ⟨(witness x).val, by omega⟩ := by
            intro ij hmult hcan
            rw [← canonicalizeWalk_w_eq_iff hm ij hmult]
            exact Fin.ext (by rw [hcan, hcan, hwitness_eq x])
          exact (hsame_in f₁.val hmult₁ hf₁.2).trans
            (hw_at_wit.trans (hsame_in f₂.val hmult₂ hf₂.2).symm)
        apply Subtype.ext
        apply Prod.ext <;> funext t
        · have h := hvertex_eq ⟨2 * t.val, by omega⟩
          have hev : (2 * t.val) % 2 = 0 := Nat.mul_mod_right 2 t.val
          have hdv : (2 * t.val) / 2 = t.val := Nat.mul_div_cancel_left t.val (by norm_num)
          unfold walkVertex at h
          simp only [hev, ↓reduceDIte, hdv, Nat.mod_eq_of_lt t.isLt, Sum.inl.injEq] at h
          exact h
        · have h := hvertex_eq ⟨2 * t.val + 1, by omega⟩
          have hodd : (2 * t.val + 1) % 2 ≠ 0 := by omega
          have hdv : (2 * t.val + 1) / 2 = t.val := by omega
          unfold walkVertex at h
          simp only [hodd, ↓reduceDIte, hdv, Sum.inr.injEq] at h
          exact h
      · simp only [hmult₂, ↓reduceDIte] at hf₂
    · simp only [hmult₁, ↓reduceDIte] at hf₁
  have hcard := Fintype.card_le_of_injective valMap hval_inj
  simpa [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using hcard

end BipartiteWalkCounting

end ProbabilityTheory
