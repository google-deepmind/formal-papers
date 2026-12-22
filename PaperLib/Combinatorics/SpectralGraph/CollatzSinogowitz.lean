/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum

/-!
# Collatz–Sinogowitz Spectral Radius Minimality of Paths

This module proves the Collatz–Sinogowitz theorem characterizing the path graph `pathGraph n` as the
unique minimizer of the adjacency spectral radius `SimpleGraph.adjSpectralRadius` among all
`n`-vertex trees and, more generally, among all connected `n`-vertex finite simple graphs.

The proof uses an alternating leaf-peeling ordering `SimpleGraph.IsAlternatingLeafPeelingOrder`
together with the Rayleigh quotient of the strictly positive trigonometric Perron eigenvector of
`pathGraph n`, yielding both the sharp lower bound `2 * Real.cos (Real.pi / (n + 1))` and the exact
equality characterization via `SimpleGraph.IsTree.nonempty_iso_pathGraph_of_degree_le_two`.

## Main declarations

- **Alternating leaf-peeling orderings (`SimpleGraph`)**:
  `SimpleGraph.IsAlternatingLeafPeelingOrder`, `SimpleGraph.isAlternatingLeafPeelingOrder_def`,
  `SimpleGraph.isAlternatingLeafPeelingOrder_iff`,
  `SimpleGraph.Iso.isAlternatingLeafPeelingOrder_iff`,
  `SimpleGraph.IsTree.exists_isAlternatingLeafPeelingOrder`,
  `SimpleGraph.IsTree.exists_isAlternatingLeafPeelingOrder_three_leaves`.
- **Collatz–Sinogowitz theorem for trees (`SimpleGraph`)**:
  `SimpleGraph.IsTree.adjSpectralRadius_pathGraph_le`,
  `SimpleGraph.IsTree.two_mul_cos_pi_div_le_adjSpectralRadius`,
  `SimpleGraph.IsTree.adjSpectralRadius_eq_pathGraph_iff_nonempty_iso`,
  `SimpleGraph.IsTree.adjSpectralRadius_eq_two_mul_cos_pi_div_iff_nonempty_iso`.
- **Collatz–Sinogowitz theorem for connected graphs (`SimpleGraph`)**:
  `SimpleGraph.Connected.adjSpectralRadius_pathGraph_le`,
  `SimpleGraph.Connected.two_mul_cos_pi_div_le_adjSpectralRadius`,
  `SimpleGraph.Connected.adjSpectralRadius_eq_pathGraph_iff_nonempty_iso`,
  `SimpleGraph.Connected.adjSpectralRadius_eq_two_mul_cos_pi_div_iff_nonempty_iso`.
- **Non-vacuity and separation witnesses (`SimpleGraph`)**:
  `SimpleGraph.exists_isAlternatingLeafPeelingOrder_pathGraph_three`,
  `SimpleGraph.not_isAlternatingLeafPeelingOrder_completeGraph_fin_three`,
  `SimpleGraph.exists_isTree_adjSpectralRadius_pathGraph_lt`,
  `SimpleGraph.adjSpectralRadius_bot_fin_three_lt_pathGraph_three`.
-/

@[expose] public section

open scoped Matrix

namespace SimpleGraph

/-! ### 1. Alternating Leaf-Peeling Orderings -/

section AlternatingLeafPeeling

/-- A bijection `e : Fin (Fintype.card V) ≃ V` is an *alternating leaf-peeling ordering* of a
finite simple graph `G` if every non-final vertex `e t` (`t.val + 1 < Fintype.card V`) has a unique
later neighbor `e q` (`t < q`), and that neighbor satisfies `min (t.val + 2) (Fintype.card V - 1) ≤
q.val`. -/
def IsAlternatingLeafPeelingOrder {V : Type*} [Fintype V] (G : SimpleGraph V)
    (e : Fin (Fintype.card V) ≃ V) : Prop :=
  ∀ t : Fin (Fintype.card V), t.val + 1 < Fintype.card V →
    (∃! q : Fin (Fintype.card V), t < q ∧ G.Adj (e t) (e q)) ∧
      ∀ q : Fin (Fintype.card V), t < q → G.Adj (e t) (e q) →
        min (t.val + 2) (Fintype.card V - 1) ≤ q.val

/-- Definitional unfolding of `SimpleGraph.IsAlternatingLeafPeelingOrder`. -/
theorem isAlternatingLeafPeelingOrder_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (e : Fin (Fintype.card V) ≃ V) :
    G.IsAlternatingLeafPeelingOrder e ↔
      ∀ t : Fin (Fintype.card V), t.val + 1 < Fintype.card V →
        (∃! q : Fin (Fintype.card V), t < q ∧ G.Adj (e t) (e q)) ∧
          ∀ q : Fin (Fintype.card V), t < q → G.Adj (e t) (e q) →
            min (t.val + 2) (Fintype.card V - 1) ≤ q.val :=
  Iff.rfl

/-- Characterization of `SimpleGraph.IsAlternatingLeafPeelingOrder`. -/
@[simp, grind =]
theorem isAlternatingLeafPeelingOrder_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    (e : Fin (Fintype.card V) ≃ V) :
    G.IsAlternatingLeafPeelingOrder e ↔
      ∀ t : Fin (Fintype.card V), t.val + 1 < Fintype.card V →
        (∃! q : Fin (Fintype.card V), t < q ∧ G.Adj (e t) (e q)) ∧
          ∀ q : Fin (Fintype.card V), t < q → G.Adj (e t) (e q) →
            min (t.val + 2) (Fintype.card V - 1) ≤ q.val :=
  Iff.rfl

/-- `IsAlternatingLeafPeelingOrder` transfers along graph isomorphisms. -/
theorem Iso.isAlternatingLeafPeelingOrder_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (e : Fin (Fintype.card V) ≃ V) :
    G.IsAlternatingLeafPeelingOrder e ↔
      H.IsAlternatingLeafPeelingOrder
        ((finCongr (Fintype.card_congr φ.toEquiv).symm).trans (e.trans φ.toEquiv)) := by
  have hc : Fintype.card V = Fintype.card W := Fintype.card_congr φ.toEquiv
  let f : Fin (Fintype.card W) ≃ Fin (Fintype.card V) := finCongr hc.symm
  have hval : ∀ i : Fin (Fintype.card W), (f i).val = i.val := fun _ ↦ rfl
  have hval_s : ∀ i : Fin (Fintype.card V), (f.symm i).val = i.val := fun _ ↦ rfl
  have hadj_eq : ∀ i j : Fin (Fintype.card W),
      H.Adj (φ (e (f i))) (φ (e (f j))) ↔ G.Adj (e (f i)) (e (f j)) :=
    fun _ _ ↦ φ.map_adj_iff
  constructor
  · intro hG t ht
    have ht' : (f t).val + 1 < Fintype.card V := by rw [hval, hc]; exact ht
    obtain ⟨⟨q, ⟨htq, hadj⟩, huniq⟩, hbound⟩ := hG (f t) ht'
    refine ⟨⟨f.symm q, ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · change t.val < (f.symm q).val
      rw [hval_s, ← hval t]
      exact htq
    · change H.Adj (φ (e (f t))) (φ (e (f (f.symm q))))
      rw [hadj_eq, Equiv.apply_symm_apply]
      exact hadj
    · rintro r ⟨htr, hr⟩
      have htr' : f t < f r := htr
      have hr' : G.Adj (e (f t)) (e (f r)) := (hadj_eq t r).mp hr
      have hrf : f r = q := huniq (f r) ⟨htr', hr'⟩
      exact f.injective (hrf.trans (f.apply_symm_apply q).symm)
    · intro q' htq' hq'
      have hle := hbound (f q') htq' ((hadj_eq t q').mp hq')
      rw [hval, hval, hc] at hle
      exact hle
  · intro hH t ht
    have ht' : (f.symm t).val + 1 < Fintype.card W := by rw [hval_s, ← hc]; exact ht
    obtain ⟨⟨q, ⟨htq, hadj⟩, huniq⟩, hbound⟩ := hH (f.symm t) ht'
    have hq_adj : G.Adj (e t) (e (f q)) := by
      have h' := (hadj_eq (f.symm t) q).mp hadj
      rwa [Equiv.apply_symm_apply] at h'
    refine ⟨⟨f q, ⟨?_, hq_adj⟩, ?_⟩, ?_⟩
    · change t.val < (f q).val
      rw [hval, ← hval_s t]
      exact htq
    · rintro r ⟨htr, hr⟩
      have htr' : f.symm t < f.symm r := htr
      have hr' : H.Adj (φ (e (f (f.symm t)))) (φ (e (f (f.symm r)))) := by
        rw [hadj_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hr
      have hrf : f.symm r = q := huniq (f.symm r) ⟨htr', hr'⟩
      exact (f.symm_apply_eq.mp hrf)
    · intro q' htq' hq'
      have hq'' : H.Adj (φ (e (f (f.symm t)))) (φ (e (f (f.symm q')))) := by
        rw [hadj_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hq'
      have hle := hbound (f.symm q') htq' hq''
      rw [hval_s, hval_s, ← hc] at hle
      exact hle

end AlternatingLeafPeeling

/-! ### 2. Path Graph Perron Eigenvector and Alternating Bijection -/

section PathPerron

private noncomputable def pathPerronVec (n : ℕ) (k : Fin n) : ℝ :=
  Real.sin (((k.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))

private lemma pathPerronVec_pos {n : ℕ} (k : Fin n) : 0 < pathPerronVec n k := by
  unfold pathPerronVec
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ hn]
  have hk : (k.val : ℝ) + 1 < (n : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ k.isLt
  nlinarith [Real.pi_pos]

private lemma pathPerronVec_rev {n : ℕ} (k : Fin n) :
    pathPerronVec n k.rev = pathPerronVec n k := by
  unfold pathPerronVec
  have hrev : ((k.rev.val : ℝ) + 1) = ((n : ℝ) + 1) - ((k.val : ℝ) + 1) := by
    rw [Fin.val_rev, Nat.cast_sub k.isLt]
    push_cast
    ring
  have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
  have harg :
      ((k.rev.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) =
        Real.pi - ((k.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) := by
    rw [hrev]
    field_simp [hne]
  rw [harg, Real.sin_pi_sub]

private lemma two_mul_cos_mul_sin (α β : ℝ) :
    2 * Real.cos β * Real.sin α = Real.sin (α - β) + Real.sin (α + β) := by
  rw [Real.sin_sub, Real.sin_add]
  ring

private lemma pathGraph_adjMatrix_mulVec_pathPerronVec (n : ℕ) :
    (pathGraph n).adjMatrix ℝ *ᵥ pathPerronVec n =
      (2 * Real.cos (Real.pi / ((n : ℝ) + 1))) • pathPerronVec n := by
  ext k
  simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, Pi.smul_apply, smul_eq_mul]
  let θ : ℝ := Real.pi / ((n : ℝ) + 1)
  have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hsplit :
      ∑ j : Fin n, (if (pathGraph n).Adj k j then (1 : ℝ) else 0) * pathPerronVec n j =
        (∑ j : Fin n, if j.val + 1 = k.val then pathPerronVec n j else 0) +
          ∑ j : Fin n, if k.val + 1 = j.val then pathPerronVec n j else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h1 : j.val + 1 = k.val
    · have h2 : ¬ k.val + 1 = j.val := by omega
      have hadj : (pathGraph n).Adj k j := pathGraph_adj.mpr (Or.inr h1)
      simp [hadj, h1, h2]
    · by_cases h2 : k.val + 1 = j.val
      · have hadj : (pathGraph n).Adj k j := pathGraph_adj.mpr (Or.inl h2)
        simp [hadj, h1, h2]
      · have hadj : ¬ (pathGraph n).Adj k j := fun h ↦ (pathGraph_adj.mp h).elim h2 h1
        simp [hadj, h1, h2]
  have hleft :
      (∑ j : Fin n, if j.val + 1 = k.val then pathPerronVec n j else 0) =
        Real.sin ((k.val : ℝ) * θ) := by
    by_cases hk0 : 0 < k.val
    · let j₀ : Fin n := ⟨k.val - 1, by omega⟩
      rw [Finset.sum_eq_single j₀]
      · have hj₀ : j₀.val + 1 = k.val := by simp [j₀]; omega
        rw [ite_eq_left hj₀]
        unfold pathPerronVec
        have hcast : (j₀.val : ℝ) + 1 = (k.val : ℝ) := by exact_mod_cast hj₀
        rw [hcast, mul_div_assoc]
      · intro j _ hj
        exact ite_eq_right fun h ↦ hj (Fin.ext (by simp [j₀]; omega))
      · intro h; exact absurd (Finset.mem_univ j₀) h
    · have hk0' : k.val = 0 := by omega
      rw [Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega), hk0']
      simp
  have hright :
      (∑ j : Fin n, if k.val + 1 = j.val then pathPerronVec n j else 0) =
        Real.sin (((k.val : ℝ) + 2) * θ) := by
    by_cases hkn : k.val + 1 < n
    · let j₁ : Fin n := ⟨k.val + 1, hkn⟩
      rw [Finset.sum_eq_single j₁]
      · rw [ite_eq_left rfl]
        unfold pathPerronVec
        have hcast : (j₁.val : ℝ) + 1 = (k.val : ℝ) + 2 := by
          simp only [j₁, Nat.cast_add, Nat.cast_one]; ring
        rw [hcast, mul_div_assoc]
      · intro j _ hj
        exact ite_eq_right fun h ↦ hj (Fin.ext (by simp [j₁]; omega))
      · intro h; exact absurd (Finset.mem_univ j₁) h
    · have hkn' : k.val + 1 = n := by omega
      rw [Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)]
      have hpi : ((k.val : ℝ) + 2) * θ = Real.pi := by
        have hcast : (k.val : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hkn'
        have hcast2 : (k.val : ℝ) + 2 = (n : ℝ) + 1 := by linarith
        simp only [θ, hcast2]
        field_simp [hne]
      rw [hpi, Real.sin_pi]
  rw [hsplit, hleft, hright]
  unfold pathPerronVec
  have htrig := two_mul_cos_mul_sin (((k.val : ℝ) + 1) * θ) θ
  have h1 : ((k.val : ℝ) + 1) * θ - θ = (k.val : ℝ) * θ := by ring
  have h2 : ((k.val : ℝ) + 1) * θ + θ = ((k.val : ℝ) + 2) * θ := by ring
  have h3 : ((k.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) = ((k.val : ℝ) + 1) * θ := by
    simp [θ, mul_div_assoc]
  rw [h1, h2] at htrig
  rw [h3, ← htrig]

private def altEquiv (n : ℕ) : Fin n ≃ Fin n where
  toFun t :=
    if t.val % 2 = 0 then ⟨t.val / 2, by have := t.isLt; omega⟩
    else ⟨n - 1 - t.val / 2, by have := t.isLt; omega⟩
  invFun k :=
    if h : 2 * k.val < n then ⟨2 * k.val, h⟩
    else ⟨2 * (n - 1 - k.val) + 1, by have := k.isLt; omega⟩
  left_inv t := by
    have ht := t.isLt
    dsimp only
    split_ifs with h1 h2 h2 <;> dsimp only at h2 ⊢
    · exact Fin.ext (by dsimp only; omega)
    · exfalso; omega
    · exfalso; omega
    · exact Fin.ext (by dsimp only; omega)
  right_inv k := by
    have hk := k.isLt
    dsimp only
    split_ifs with h1 h2 h2 <;> dsimp only at h2 ⊢
    · exact Fin.ext (by dsimp only; omega)
    · exfalso; omega
    · exfalso; omega
    · exact Fin.ext (by dsimp only; omega)

private lemma pathPerronVec_altEquiv (n : ℕ) (t : Fin n) :
    pathPerronVec n (altEquiv n t) =
      Real.sin (((t.val / 2 : ℕ) + 1 : ℝ) * Real.pi / ((n : ℝ) + 1)) := by
  have ht := t.isLt
  unfold altEquiv
  dsimp only [Equiv.coe_fn_mk]
  split_ifs with h
  · rfl
  · have hrev : (⟨n - 1 - t.val / 2, by omega⟩ : Fin n) = (⟨t.val / 2, by omega⟩ : Fin n).rev := by
      ext
      simp only [Fin.val_rev]
      omega
    rw [hrev, pathPerronVec_rev]
    rfl

private lemma monotone_pathPerronVec_altEquiv (n : ℕ) :
    Monotone fun t : Fin n ↦ pathPerronVec n (altEquiv n t) := by
  intro t₁ t₂ ht
  dsimp only
  rw [pathPerronVec_altEquiv, pathPerronVec_altEquiv]
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hmem : ∀ t : Fin n,
      ((t.val / 2 : ℕ) + 1 : ℝ) * Real.pi / ((n : ℝ) + 1) ∈
        Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := fun t ↦ by
    have hnonneg : 0 ≤ ((t.val / 2 : ℕ) + 1 : ℝ) * Real.pi / ((n : ℝ) + 1) := by positivity
    refine ⟨by linarith [Real.pi_pos], ?_⟩
    rw [div_le_div_iff₀ hn two_pos]
    have hnat : 2 * (t.val / 2 + 1) ≤ n + 1 := by have := t.isLt; omega
    have hreal : (2 : ℝ) * ((t.val / 2 : ℕ) + 1) ≤ (n : ℝ) + 1 := by exact_mod_cast hnat
    nlinarith [Real.pi_pos]
  have hdiv : ((t₁.val / 2 : ℕ) : ℝ) ≤ ((t₂.val / 2 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.div_le_div_right ht)
  refine Real.strictMonoOn_sin.monotoneOn (hmem t₁) (hmem t₂) ?_
  gcongr

private lemma pathGraph_altEquiv_adj_unique (n : ℕ) (t : Fin n) (ht : t.val + 1 < n) :
    ∀ q : Fin n,
      (t < q ∧ (pathGraph n).Adj (altEquiv n t) (altEquiv n q)) ↔
        q = ⟨min (t.val + 2) (n - 1), by omega⟩ := by
  intro q
  have hq := q.isLt
  constructor
  · rintro ⟨htq, hadj⟩
    rw [pathGraph_adj] at hadj
    unfold altEquiv at hadj
    dsimp only [Equiv.coe_fn_mk] at hadj
    rw [Fin.lt_def] at htq
    ext
    dsimp only
    split_ifs at hadj <;> dsimp only at hadj <;> omega
  · rintro rfl
    refine ⟨by rw [Fin.lt_def]; dsimp only; omega, ?_⟩
    rw [pathGraph_adj]
    unfold altEquiv
    dsimp only [Equiv.coe_fn_mk]
    split_ifs <;> dsimp only <;> omega

private lemma pathPerronVec_altEquiv_min_four {n : ℕ} (hn : 4 ≤ n) :
    pathPerronVec n (altEquiv n ⟨min 4 (n - 1), by omega⟩) =
      Real.sin (3 * Real.pi / ((n : ℝ) + 1)) := by
  rw [pathPerronVec_altEquiv]
  dsimp only
  by_cases hn4 : n = 4
  · subst hn4
    have harg : ((min 4 (4 - 1) / 2 : ℕ) + 1 : ℝ) * Real.pi / ((4 : ℕ) + 1 : ℝ) =
        Real.pi - 3 * Real.pi / ((4 : ℕ) + 1 : ℝ) := by norm_num; ring
    rw [harg, Real.sin_pi_sub]
  · have hm : min 4 (n - 1) = 4 := by omega
    rw [hm]
    norm_num

end PathPerron

/-! ### 3. Quadratic Form Comparison for Alternating Leaf-Peeling Orderings -/

section QuadraticComparison

private lemma dotProduct_adjMatrix_mulVec_eq_two_mul_sum_lt {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Fin (Fintype.card V) ≃ V) (w : V → ℝ) :
    w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) =
      2 * ∑ i : Fin (Fintype.card V), ∑ j : Fin (Fintype.card V),
        if i < j ∧ G.Adj (e i) (e j) then w (e i) * w (e j) else 0 := by
  have h1 : w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) =
      ∑ u : V, ∑ v : V, if G.Adj u v then w u * w v else 0 := by
    simp only [dotProduct, Matrix.mulVec, adjMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> ring
  rw [h1]
  have h2 :
      (∑ u : V, ∑ v : V, if G.Adj u v then w u * w v else 0) =
        ∑ i : Fin (Fintype.card V), ∑ j : Fin (Fintype.card V),
          if G.Adj (e i) (e j) then w (e i) * w (e j) else 0 :=
    (Fintype.sum_equiv e
      (fun i ↦ ∑ j : Fin (Fintype.card V), if G.Adj (e i) (e j) then w (e i) * w (e j) else 0)
      (fun u ↦ ∑ v : V, if G.Adj u v then w u * w v else 0)
      fun i ↦ Fintype.sum_equiv e
        (fun j ↦ if G.Adj (e i) (e j) then w (e i) * w (e j) else 0)
        (fun v ↦ if G.Adj (e i) v then w (e i) * w v else 0)
        fun _ ↦ rfl).symm
  rw [h2]
  have hsplit :
      (∑ i : Fin (Fintype.card V), ∑ j : Fin (Fintype.card V),
          if G.Adj (e i) (e j) then w (e i) * w (e j) else 0) =
        (∑ i : Fin (Fintype.card V), ∑ j : Fin (Fintype.card V),
            if i < j ∧ G.Adj (e i) (e j) then w (e i) * w (e j) else 0) +
          ∑ i : Fin (Fintype.card V), ∑ j : Fin (Fintype.card V),
            if j < i ∧ G.Adj (e i) (e j) then w (e i) * w (e j) else 0 := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [hij, hij.not_gt]
    · simp
    · simp [hij, hij.not_gt]
  rw [hsplit]
  have hswap :
      (∑ i : Fin (Fintype.card V), ∑ j : Fin (Fintype.card V),
          if j < i ∧ G.Adj (e i) (e j) then w (e i) * w (e j) else 0) =
        ∑ i : Fin (Fintype.card V), ∑ j : Fin (Fintype.card V),
          if i < j ∧ G.Adj (e i) (e j) then w (e i) * w (e j) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : i < j ∧ G.Adj (e i) (e j)
    · rw [ite_eq_left ⟨h.1, h.2.symm⟩, ite_eq_left h, mul_comm]
    · rw [ite_eq_right (fun ⟨h1, h2⟩ ↦ h ⟨h1, h2.symm⟩), ite_eq_right h]
  rw [hswap, two_mul]

private lemma dotProduct_adjMatrix_mulVec_of_peeling {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {e : Fin (Fintype.card V) ≃ V}
    (he : G.IsAlternatingLeafPeelingOrder e) (w : V → ℝ) :
    w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) =
      2 * ∑ t : Fin (Fintype.card V),
        if h : t.val + 1 < Fintype.card V then
          w (e t) * w (e (he t h).1.choose)
        else 0 := by
  rw [dotProduct_adjMatrix_mulVec_eq_two_mul_sum_lt G e w]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases h : t.val + 1 < Fintype.card V
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    have hspec := (he t h).1.choose_spec
    rw [Finset.sum_eq_single (he t h).1.choose]
    · exact ite_eq_left hspec.1
    · intro j _ hj
      exact ite_eq_right fun htj ↦ hj (hspec.2 j htj)
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun htj ↦ ?_
    have := htj.1
    rw [Fin.lt_def] at this
    omega

private lemma isAlternatingLeafPeelingOrder_pathGraph_altEquiv (n : ℕ) :
    (pathGraph n).IsAlternatingLeafPeelingOrder
      ((finCongr (Fintype.card_fin n)).trans (altEquiv n)) := by
  let f : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
  intro t ht
  have ht' : (f t).val + 1 < n := by
    have hc : Fintype.card (Fin n) = n := Fintype.card_fin n
    change t.val + 1 < n
    omega
  let q₀ : Fin (Fintype.card (Fin n)) := f.symm ⟨min ((f t).val + 2) (n - 1), by omega⟩
  have hiff : ∀ q : Fin (Fintype.card (Fin n)),
      (t < q ∧ (pathGraph n).Adj (altEquiv n (f t)) (altEquiv n (f q))) ↔ q = q₀ := fun q ↦ by
    have h := pathGraph_altEquiv_adj_unique n (f t) ht' (f q)
    constructor
    · intro hq
      have hfq : f q = ⟨min ((f t).val + 2) (n - 1), by omega⟩ := h.mp ⟨hq.1, hq.2⟩
      exact f.injective (hfq.trans (f.apply_symm_apply _).symm)
    · rintro rfl
      have h' := h.mpr (f.apply_symm_apply _)
      exact ⟨h'.1, h'.2⟩
  refine ⟨⟨q₀, (hiff q₀).mpr rfl, fun q hq ↦ (hiff q).mp hq⟩, fun q htq hq ↦ ?_⟩
  have heq : q = q₀ := (hiff q).mp ⟨htq, hq⟩
  subst heq
  have hc : Fintype.card (Fin n) = n := Fintype.card_fin n
  change min (t.val + 2) (Fintype.card (Fin n) - 1) ≤ min (t.val + 2) (n - 1)
  omega

private lemma pathGraph_quad_le_of_peeling {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {e : Fin (Fintype.card V) ≃ V}
    (he : G.IsAlternatingLeafPeelingOrder e) :
    let w : V → ℝ := fun v ↦ pathPerronVec (Fintype.card V) (altEquiv (Fintype.card V) (e.symm v))
    (pathGraph (Fintype.card V)).adjSpectralRadius * (w ⬝ᵥ w) ≤ w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) ∧
      ((pathGraph (Fintype.card V)).adjSpectralRadius * (w ⬝ᵥ w) = w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) →
        ∀ (t : Fin (Fintype.card V)) (h : t.val + 1 < Fintype.card V),
          pathPerronVec (Fintype.card V) (altEquiv (Fintype.card V) (he t h).1.choose) =
            pathPerronVec (Fintype.card V)
              (altEquiv (Fintype.card V) ⟨min (t.val + 2) (Fintype.card V - 1), by omega⟩)) := by
  intro w
  let n := Fintype.card V
  have hn : n ≠ 0 := Fintype.card_ne_zero
  let x : Fin n → ℝ := pathPerronVec n
  have hww : w ⬝ᵥ w = x ⬝ᵥ x := by
    let σ : V ≃ Fin n := e.symm.trans (altEquiv n)
    exact Fintype.sum_equiv σ (fun v ↦ w v * w v) (fun k ↦ x k * x k) fun _ ↦ rfl
  have hx_eig : (pathGraph n).adjMatrix ℝ *ᵥ x = (pathGraph n).adjSpectralRadius • x := by
    rw [adjSpectralRadius_pathGraph hn]
    exact pathGraph_adjMatrix_mulVec_pathPerronVec n
  have hpath_quad :
      (pathGraph n).adjSpectralRadius * (w ⬝ᵥ w) =
        2 * ∑ t : Fin n,
          if h : t.val + 1 < n then
            x (altEquiv n t) * x (altEquiv n ⟨min (t.val + 2) (n - 1), by omega⟩)
          else 0 := by
    rw [hww, ← smul_eq_mul, ← dotProduct_smul, ← hx_eig]
    let f : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
    have hpeel := isAlternatingLeafPeelingOrder_pathGraph_altEquiv n
    rw [dotProduct_adjMatrix_mulVec_of_peeling hpeel x]
    congr 1
    refine Fintype.sum_equiv f _ _ fun t ↦ ?_
    have hc : Fintype.card (Fin n) = n := Fintype.card_fin n
    by_cases h : t.val + 1 < Fintype.card (Fin n)
    · have h' : (f t).val + 1 < n := by change t.val + 1 < n; omega
      rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h')]
      have hspec := (hpeel t h).1.choose_spec.1
      have huniq := (pathGraph_altEquiv_adj_unique n (f t) h' (f (hpeel t h).1.choose)).mp
        ⟨hspec.1, hspec.2⟩
      change x (altEquiv n (f t)) * x (altEquiv n (f (hpeel t h).1.choose)) = _
      rw [huniq]
    · have h' : ¬ (f t).val + 1 < n := by change ¬ t.val + 1 < n; omega
      rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h')]
  have hG_quad :
      w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) =
        2 * ∑ t : Fin n,
          if h : t.val + 1 < n then
            x (altEquiv n t) * x (altEquiv n (he t h).1.choose)
          else 0 := by
    simpa [w, x] using dotProduct_adjMatrix_mulVec_of_peeling he w
  have hterm : ∀ t : Fin n,
      (if h : t.val + 1 < n then
          x (altEquiv n t) * x (altEquiv n ⟨min (t.val + 2) (n - 1), by omega⟩)
        else 0) ≤
      (if h : t.val + 1 < n then
          x (altEquiv n t) * x (altEquiv n (he t h).1.choose)
        else 0) := fun t ↦ by
    by_cases h : t.val + 1 < n
    · rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h)]
      have hspec := (he t h).1.choose_spec.1
      have hle : (⟨min (t.val + 2) (n - 1), by omega⟩ : Fin n) ≤ (he t h).1.choose :=
        (he t h).2 _ hspec.1 hspec.2
      exact mul_le_mul_of_nonneg_left (monotone_pathPerronVec_altEquiv n hle)
        (pathPerronVec_pos _).le
    · rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h)]
  refine ⟨?_, ?_⟩
  · rw [hpath_quad, hG_quad]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hterm t) (by norm_num)
  · intro heq t h
    rw [hpath_quad, hG_quad] at heq
    have hsum_eq :
        (∑ i : Fin n,
          if hi : i.val + 1 < n then
            x (altEquiv n i) * x (altEquiv n ⟨min (i.val + 2) (n - 1), by omega⟩)
          else 0) =
        ∑ i : Fin n,
          if hi : i.val + 1 < n then
            x (altEquiv n i) * x (altEquiv n (he i hi).1.choose)
          else 0 := by linarith
    have hall := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hterm i).mp hsum_eq t (Finset.mem_univ t)
    rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h)] at hall
    exact (mul_left_cancel₀ (pathPerronVec_pos (altEquiv n t)).ne' hall).symm

private lemma IsAlternatingLeafPeelingOrder.adjSpectralRadius_pathGraph_le {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {e : Fin (Fintype.card V) ≃ V}
    (he : G.IsAlternatingLeafPeelingOrder e) :
    (pathGraph (Fintype.card V)).adjSpectralRadius ≤ G.adjSpectralRadius := by
  let w : V → ℝ := fun v ↦ pathPerronVec (Fintype.card V) (altEquiv (Fintype.card V) (e.symm v))
  have hw_ne : w ≠ 0 := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact Function.ne_iff.mpr ⟨v₀, (pathPerronVec_pos _).ne'⟩
  exact G.le_adjSpectralRadius_of_dotProduct_mulVec hw_ne (pathGraph_quad_le_of_peeling he).1

end QuadraticComparison

/-! ### 4. Existence of Alternating Leaf-Peeling Orderings on Trees -/

section TreePeeling

private def optionComplEquiv {V : Type*} [DecidableEq V] (v : V) :
    Option ↑({v}ᶜ : Set V) ≃ V where
  toFun
    | none => v
    | some x => x.val
  invFun x := if h : x = v then none else some ⟨x, h⟩
  left_inv
    | none => by simp
    | some ⟨x, hx⟩ => by
      have hne : x ≠ v := Set.mem_compl_singleton_iff.mp hx
      simp [hne]
  right_inv x := by
    by_cases h : x = v <;> simp [h]

private lemma card_compl_singleton {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card ↑({v}ᶜ : Set V) + 1 = Fintype.card V := by
  rw [← Fintype.card_option]
  exact Fintype.card_congr (optionComplEquiv v)

private def prependEquiv {V : Type*} [Fintype V] [DecidableEq V] (v : V)
    (e' : Fin (Fintype.card ↑({v}ᶜ : Set V)) ≃ ↑({v}ᶜ : Set V)) :
    Fin (Fintype.card V) ≃ V :=
  (finCongr (card_compl_singleton v).symm).trans
    ((finSuccEquiv _).trans ((Equiv.optionCongr e').trans (optionComplEquiv v)))

private lemma prependEquiv_zero {V : Type*} [Fintype V] [DecidableEq V] (v : V)
    (e' : Fin (Fintype.card ↑({v}ᶜ : Set V)) ≃ ↑({v}ᶜ : Set V)) (h0 : 0 < Fintype.card V) :
    prependEquiv v e' ⟨0, h0⟩ = v := by
  simp [prependEquiv, optionComplEquiv]

private lemma prependEquiv_succ {V : Type*} [Fintype V] [DecidableEq V] (v : V)
    (e' : Fin (Fintype.card ↑({v}ᶜ : Set V)) ≃ ↑({v}ᶜ : Set V))
    (j : Fin (Fintype.card ↑({v}ᶜ : Set V))) (hj : j.val + 1 < Fintype.card V) :
    prependEquiv v e' ⟨j.val + 1, hj⟩ = (e' j).val := by
  have hcast : finCongr (card_compl_singleton v).symm ⟨j.val + 1, hj⟩ = j.succ := Fin.ext rfl
  simp [prependEquiv, hcast, optionComplEquiv]

private lemma isAlternatingLeafPeelingOrder_prependEquiv {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {v u : V} (hvu : T.Adj v u) (huniq_v : ∀ w, T.Adj v w → w = u)
    {e' : Fin (Fintype.card ↑({v}ᶜ : Set V)) ≃ ↑({v}ᶜ : Set V)}
    (he' : (T.induce ({v}ᶜ : Set V)).IsAlternatingLeafPeelingOrder e')
    (havoid : ∀ h : 3 ≤ Fintype.card V,
      (e' ⟨0, by have := card_compl_singleton v; omega⟩).val ≠ u) :
    T.IsAlternatingLeafPeelingOrder (prependEquiv v e') := by
  have hcard : Fintype.card ↑({v}ᶜ : Set V) + 1 = Fintype.card V := card_compl_singleton v
  intro t ht
  by_cases ht0 : t.val = 0
  · have ht_eq : t = ⟨0, by omega⟩ := Fin.ext ht0
    have huv : u ∈ ({v}ᶜ : Set V) := Set.mem_compl_singleton_iff.mpr hvu.ne.symm
    let j₀ : Fin (Fintype.card ↑({v}ᶜ : Set V)) := e'.symm ⟨u, huv⟩
    let q₀ : Fin (Fintype.card V) := ⟨j₀.val + 1, by omega⟩
    have hq₀_eq : prependEquiv v e' q₀ = u := by
      rw [prependEquiv_succ]; simp [j₀]
    have hiff : ∀ q : Fin (Fintype.card V),
        (t < q ∧ T.Adj (prependEquiv v e' t) (prependEquiv v e' q)) ↔ q = q₀ := fun q ↦ by
      constructor
      · rintro ⟨htq, hadj⟩
        rw [ht_eq, prependEquiv_zero] at hadj
        have hq_pos : 0 < q.val := by rw [Fin.lt_def] at htq; omega
        let j : Fin (Fintype.card ↑({v}ᶜ : Set V)) := ⟨q.val - 1, by omega⟩
        have hq_succ : q = ⟨j.val + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        rw [hq_succ, prependEquiv_succ] at hadj
        have hj : j = j₀ := e'.injective (Subtype.ext (by simpa [j₀] using huniq_v _ hadj))
        exact hq_succ.trans (Fin.ext (by simp [q₀, hj]))
      · rintro rfl
        refine ⟨by rw [Fin.lt_def]; dsimp [q₀]; omega, ?_⟩
        rw [ht_eq, prependEquiv_zero, hq₀_eq]
        exact hvu
    refine ⟨⟨q₀, (hiff q₀).mpr rfl, fun q hq ↦ (hiff q).mp hq⟩, fun q htq hq ↦ ?_⟩
    have hqq : q = q₀ := (hiff q).mp ⟨htq, hq⟩
    subst hqq
    by_cases h3 : 3 ≤ Fintype.card V
    · have hj₀_ne : j₀.val ≠ 0 := by
        intro h0
        have he0 : (e' ⟨0, by omega⟩).val = u := by
          have : j₀ = ⟨0, by omega⟩ := Fin.ext h0
          rw [← this]; simp [j₀]
        exact havoid h3 he0
      dsimp [q₀]; omega
    · dsimp [q₀]; omega
  · let i : Fin (Fintype.card ↑({v}ᶜ : Set V)) := ⟨t.val - 1, by omega⟩
    have ht_eq : t = ⟨i.val + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
    have hi : i.val + 1 < Fintype.card ↑({v}ᶜ : Set V) := by dsimp [i]; omega
    obtain ⟨⟨j₀, ⟨hij₀, hadj₀⟩, huniq₀⟩, hbound₀⟩ := he' i hi
    let q₀ : Fin (Fintype.card V) := ⟨j₀.val + 1, by omega⟩
    have hiff : ∀ q : Fin (Fintype.card V),
        (t < q ∧ T.Adj (prependEquiv v e' t) (prependEquiv v e' q)) ↔ q = q₀ := fun q ↦ by
      constructor
      · rintro ⟨htq, hadj⟩
        have hq_pos : 0 < q.val := by rw [Fin.lt_def] at htq; omega
        let j : Fin (Fintype.card ↑({v}ᶜ : Set V)) := ⟨q.val - 1, by omega⟩
        have hq_eq : q = ⟨j.val + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        rw [ht_eq, hq_eq, prependEquiv_succ, prependEquiv_succ] at hadj
        have hij : i < j := by rw [Fin.lt_def] at htq ⊢; dsimp [i, j]; omega
        have hj : j = j₀ := huniq₀ j ⟨hij, hadj⟩
        exact hq_eq.trans (Fin.ext (by simp [q₀, hj]))
      · rintro rfl
        refine ⟨by rw [Fin.lt_def] at hij₀ ⊢; dsimp [q₀, i] at hij₀ ⊢; omega, ?_⟩
        rw [ht_eq, prependEquiv_succ, prependEquiv_succ]
        exact hadj₀
    refine ⟨⟨q₀, (hiff q₀).mpr rfl, fun q hq ↦ (hiff q).mp hq⟩, fun q htq hq ↦ ?_⟩
    have hqq : q = q₀ := (hiff q).mp ⟨htq, hq⟩
    subst hqq
    have hle := hbound₀ j₀ hij₀ hadj₀
    dsimp [q₀, i] at hle ⊢
    omega

private lemma IsTree.exists_isAlternatingLeafPeelingOrder_avoid :
    ∀ (n : ℕ) {V : Type*} [Fintype V] {T : SimpleGraph V},
      T.IsTree → Fintype.card V = n → ∀ avoid : V,
        ∃ e : Fin (Fintype.card V) ≃ V,
          T.IsAlternatingLeafPeelingOrder e ∧
            (∀ h : 2 ≤ Fintype.card V, e ⟨0, by omega⟩ ≠ avoid)
  | 0, V, _, T, hT, hcard, _ => by
    have : Nonempty V := hT.connected.nonempty
    exact absurd hcard Fintype.card_ne_zero
  | 1, V, _, T, _, hcard, _ =>
    ⟨(Fintype.equivFin V).symm, fun t ht ↦ by omega, fun h ↦ by omega⟩
  | m + 2, V, _, T, hT, hcard, avoid => by
    classical
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨v₁, v₂, hv12, hd1, hd2⟩ := hT.exists_ne_and_degree_eq_one
    obtain ⟨v, hdeg_v, hv_ne⟩ : ∃ v : V, T.degree v = 1 ∧ v ≠ avoid :=
      if h1 : v₁ = avoid then ⟨v₂, hd2, h1 ▸ hv12.symm⟩ else ⟨v₁, hd1, h1⟩
    obtain ⟨u, hvu, huniq_v⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg_v
    have hT' : (T.induce ({v}ᶜ : Set V)).IsTree :=
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdeg_v, hT.isAcyclic.induce _⟩
    have hcard' : Fintype.card ↑({v}ᶜ : Set V) = m + 1 := by
      have := card_compl_singleton v; omega
    have huv : u ∈ ({v}ᶜ : Set V) := Set.mem_compl_singleton_iff.mpr hvu.ne.symm
    obtain ⟨e', he', havoid'⟩ :=
      IsTree.exists_isAlternatingLeafPeelingOrder_avoid (m + 1) hT' hcard' ⟨u, huv⟩
    refine ⟨prependEquiv v e', isAlternatingLeafPeelingOrder_prependEquiv hvu huniq_v he' ?_, ?_⟩
    · intro h3 heq
      exact havoid' (by omega) (Subtype.ext heq)
    · intro h2
      rw [prependEquiv_zero]
      exact hv_ne

/-- Every finite tree admits an alternating leaf-peeling ordering. -/
theorem IsTree.exists_isAlternatingLeafPeelingOrder {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    ∃ e : Fin (Fintype.card V) ≃ V, T.IsAlternatingLeafPeelingOrder e := by
  obtain ⟨v₀⟩ := hT.connected.nonempty
  obtain ⟨e, he, -⟩ :=
    IsTree.exists_isAlternatingLeafPeelingOrder_avoid (Fintype.card V) hT rfl v₀
  exact ⟨e, he⟩

private lemma IsTree.not_adj_of_degree_eq_one {V : Type*} [Fintype V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V) {a b : V}
    (ha : T.degree a = 1) (hb : T.degree b = 1) : ¬ T.Adj a b := by
  classical
  intro hab
  have hsub : ({a, b} : Finset V).card < (Finset.univ : Finset V).card := by
    have hle : ({a, b} : Finset V).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ]
    omega
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hsub
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath a c
  have huniq_a : ∀ {x y : V}, T.Adj a x → T.Adj a y → x = y := fun hx hy ↦
    (degree_eq_one_iff_existsUnique_adj.mp ha).unique hx hy
  have huniq_b : ∀ {x y : V}, T.Adj b x → T.Adj b y → x = y := fun hx hy ↦
    (degree_eq_one_iff_existsUnique_adj.mp hb).unique hx hy
  cases p with
  | nil => exact hc.1 rfl
  | @cons _ x _ hax q =>
    have hxb : x = b := huniq_a hax hab
    subst hxb
    cases q with
    | nil => exact hc.2 rfl
    | @cons _ y _ hby r =>
      have hya : y = a := huniq_b hby hab.symm
      subst hya
      have hnd := hp.support_nodup
      simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
      exact hnd.1 (Or.inr r.start_mem_support)

private lemma IsTree.four_le_card_of_three_leaves {V : Type*} [Fintype V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) {l₀ l₁ l₂ : V} (h01 : l₀ ≠ l₁) (h02 : l₀ ≠ l₂)
    (h12 : l₁ ≠ l₂) (hd0 : T.degree l₀ = 1) (hd1 : T.degree l₁ = 1) (hd2 : T.degree l₂ = 1) :
    4 ≤ Fintype.card V := by
  classical
  have h3 : 3 ≤ Fintype.card V := by
    have hcard3 : ({l₀, l₁, l₂} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h12]
      · simp [h01, h02]
    exact hcard3 ▸ Finset.card_le_univ _
  obtain ⟨u, hu, -⟩ := degree_eq_one_iff_existsUnique_adj.mp hd0
  have hu0 : u ≠ l₀ := hu.ne.symm
  have hu1 : u ≠ l₁ := fun h ↦ hT.not_adj_of_degree_eq_one h3 hd0 hd1 (h ▸ hu)
  have hu2 : u ≠ l₂ := fun h ↦ hT.not_adj_of_degree_eq_one h3 hd0 hd2 (h ▸ hu)
  have hcard4 : ({u, l₀, l₁, l₂} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simp [h12]
    · simp [h01, h02]
    · simp [hu0, hu1, hu2]
  exact hcard4 ▸ Finset.card_le_univ _

private lemma degree_induce_compl_eq_one {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] {v x : V} (hxv : x ≠ v) (hnadj : ¬ T.Adj x v) (hdx : T.degree x = 1)
    [(T.induce ({v}ᶜ : Set V)).LocallyFinite] :
    (T.induce ({v}ᶜ : Set V)).degree ⟨x, Set.mem_compl_singleton_iff.mpr hxv⟩ = 1 := by
  obtain ⟨u, hxu, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdx
  have huv : u ≠ v := fun h ↦ hnadj (h ▸ hxu)
  refine degree_eq_one_iff_existsUnique_adj.mpr ⟨⟨u, Set.mem_compl_singleton_iff.mpr huv⟩, hxu, ?_⟩
  intro w hw
  exact Subtype.ext (huniq w.val hw)

/-- If a finite tree `T` has three pairwise distinct leaves `l₀, l₁, l₂`, then `T` admits an
alternating leaf-peeling ordering placing `l₀`, `l₁`, and `l₂` at positions `0`, `1`, and `2`. -/
theorem IsTree.exists_isAlternatingLeafPeelingOrder_three_leaves {V : Type*} [Fintype V]
    {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) {l₀ l₁ l₂ : V}
    (h01 : l₀ ≠ l₁) (h02 : l₀ ≠ l₂) (h12 : l₁ ≠ l₂)
    (hd0 : T.degree l₀ = 1) (hd1 : T.degree l₁ = 1) (hd2 : T.degree l₂ = 1) :
    ∃ e : Fin (Fintype.card V) ≃ V,
      T.IsAlternatingLeafPeelingOrder e ∧
        (e.symm l₀).val = 0 ∧ (e.symm l₁).val = 1 ∧ (e.symm l₂).val = 2 := by
  classical
  have h4 : 4 ≤ Fintype.card V := hT.four_le_card_of_three_leaves h01 h02 h12 hd0 hd1 hd2
  have h3 : 3 ≤ Fintype.card V := by omega
  have hn01 : ¬ T.Adj l₀ l₁ := hT.not_adj_of_degree_eq_one h3 hd0 hd1
  have hn02 : ¬ T.Adj l₀ l₂ := hT.not_adj_of_degree_eq_one h3 hd0 hd2
  have hn12 : ¬ T.Adj l₁ l₂ := hT.not_adj_of_degree_eq_one h3 hd1 hd2
  obtain ⟨u₀, hu₀, huniq₀⟩ := degree_eq_one_iff_existsUnique_adj.mp hd0
  obtain ⟨u₁, hu₁, huniq₁⟩ := degree_eq_one_iff_existsUnique_adj.mp hd1
  obtain ⟨u₂, hu₂, huniq₂⟩ := degree_eq_one_iff_existsUnique_adj.mp hd2
  have hu₀_ne1 : u₀ ≠ l₁ := fun h ↦ hn01 (h ▸ hu₀)
  have hu₁_ne0 : u₁ ≠ l₀ := fun h ↦ hn01 (h ▸ hu₁).symm
  have hu₁_ne2 : u₁ ≠ l₂ := fun h ↦ hn12 (h ▸ hu₁)
  have hu₂_ne0 : u₂ ≠ l₀ := fun h ↦ hn02 (h ▸ hu₂).symm
  have hu₂_ne1 : u₂ ≠ l₁ := fun h ↦ hn12 (h ▸ hu₂).symm
  let V₁ := ↑({l₀}ᶜ : Set V)
  let T₁ : SimpleGraph V₁ := T.induce ({l₀}ᶜ : Set V)
  have hT₁ : T₁.IsTree :=
    ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hd0, hT.isAcyclic.induce _⟩
  have hc₁ : Fintype.card V₁ + 1 = Fintype.card V := card_compl_singleton l₀
  let l₁' : V₁ := ⟨l₁, Set.mem_compl_singleton_iff.mpr h01.symm⟩
  let l₂' : V₁ := ⟨l₂, Set.mem_compl_singleton_iff.mpr h02.symm⟩
  let u₁' : V₁ := ⟨u₁, Set.mem_compl_singleton_iff.mpr hu₁_ne0⟩
  have hd1' : T₁.degree l₁' = 1 :=
    degree_induce_compl_eq_one h01.symm (fun h ↦ hn01 h.symm) hd1
  have hd2' : T₁.degree l₂' = 1 :=
    degree_induce_compl_eq_one h02.symm (fun h ↦ hn02 h.symm) hd2
  let V₂ := ↑({l₁'}ᶜ : Set V₁)
  let T₂ : SimpleGraph V₂ := T₁.induce ({l₁'}ᶜ : Set V₁)
  have hT₂ : T₂.IsTree :=
    ⟨hT₁.connected.induce_compl_singleton_of_degree_eq_one hd1', hT₁.isAcyclic.induce _⟩
  have hc₂ : Fintype.card V₂ + 1 = Fintype.card V₁ := card_compl_singleton l₁'
  have hl2'_ne : l₂' ≠ l₁' := fun h ↦ h12 (congrArg Subtype.val h).symm
  let l₂'' : V₂ := ⟨l₂', Set.mem_compl_singleton_iff.mpr hl2'_ne⟩
  have hd2'' : T₂.degree l₂'' = 1 :=
    degree_induce_compl_eq_one hl2'_ne (fun h ↦ hn12 h.symm) hd2'
  let V₃ := ↑({l₂''}ᶜ : Set V₂)
  let T₃ : SimpleGraph V₃ := T₂.induce ({l₂''}ᶜ : Set V₂)
  have hT₃ : T₃.IsTree :=
    ⟨hT₂.connected.induce_compl_singleton_of_degree_eq_one hd2'', hT₂.isAcyclic.induce _⟩
  have hc₃ : Fintype.card V₃ + 1 = Fintype.card V₂ := card_compl_singleton l₂''
  let u₂' : V₁ := ⟨u₂, Set.mem_compl_singleton_iff.mpr hu₂_ne0⟩
  let u₂'' : V₂ := ⟨u₂', Set.mem_compl_singleton_iff.mpr fun h ↦ hu₂_ne1 (congrArg Subtype.val h)⟩
  let u₂''' : V₃ := ⟨u₂'', Set.mem_compl_singleton_iff.mpr fun h ↦
    hu₂.ne.symm (congrArg (fun x : V₂ ↦ x.val.val) h)⟩
  obtain ⟨e₃, he₃, havoid₃⟩ :=
    IsTree.exists_isAlternatingLeafPeelingOrder_avoid (Fintype.card V₃) hT₃ rfl u₂'''
  let e₂ : Fin (Fintype.card V₂) ≃ V₂ := prependEquiv l₂'' e₃
  have hu₂'' : T₂.Adj l₂'' u₂'' := hu₂
  have he₂ : T₂.IsAlternatingLeafPeelingOrder e₂ :=
    isAlternatingLeafPeelingOrder_prependEquiv hu₂''
      (fun w hw ↦ Subtype.ext (Subtype.ext (huniq₂ w.val.val hw))) he₃
      fun h3₂ heq ↦ havoid₃ (by omega) (Subtype.ext heq)
  let e₁ : Fin (Fintype.card V₁) ≃ V₁ := prependEquiv l₁' e₂
  have hu₁' : T₁.Adj l₁' u₁' := hu₁
  have he₁ : T₁.IsAlternatingLeafPeelingOrder e₁ :=
    isAlternatingLeafPeelingOrder_prependEquiv hu₁'
      (fun w hw ↦ Subtype.ext (huniq₁ w.val hw)) he₂ fun _ heq ↦ by
        rw [show e₂ ⟨0, by omega⟩ = l₂'' from prependEquiv_zero l₂'' e₃ (by omega)] at heq
        exact hu₁_ne2 (congrArg Subtype.val heq).symm
  let e : Fin (Fintype.card V) ≃ V := prependEquiv l₀ e₁
  have he : T.IsAlternatingLeafPeelingOrder e :=
    isAlternatingLeafPeelingOrder_prependEquiv hu₀ huniq₀ he₁ fun _ heq ↦ by
      rw [show e₁ ⟨0, by omega⟩ = l₁' from prependEquiv_zero l₁' e₂ (by omega)] at heq
      exact hu₀_ne1 heq.symm
  have he0 : e ⟨0, by omega⟩ = l₀ := prependEquiv_zero l₀ e₁ (by omega)
  have he1 : e ⟨1, by omega⟩ = l₁ := by
    rw [show (⟨1, by omega⟩ : Fin (Fintype.card V)) =
      ⟨(⟨0, by omega⟩ : Fin (Fintype.card V₁)).val + 1, by omega⟩ from rfl,
      prependEquiv_succ, prependEquiv_zero]
  have he2 : e ⟨2, by omega⟩ = l₂ := by
    rw [show (⟨2, by omega⟩ : Fin (Fintype.card V)) =
      ⟨(⟨1, by omega⟩ : Fin (Fintype.card V₁)).val + 1, by omega⟩ from rfl, prependEquiv_succ]
    rw [show (⟨1, by omega⟩ : Fin (Fintype.card V₁)) =
      ⟨(⟨0, by omega⟩ : Fin (Fintype.card V₂)).val + 1, by omega⟩ from rfl,
      prependEquiv_succ, prependEquiv_zero]
  refine ⟨e, he, ?_, ?_, ?_⟩
  · rw [e.symm_apply_eq.mpr he0.symm]
  · rw [e.symm_apply_eq.mpr he1.symm]
  · rw [e.symm_apply_eq.mpr he2.symm]

private lemma IsTree.exists_three_leaves_of_exists_three_le_degree {V : Type*} [Finite V]
    {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) {c : V} (hc : 3 ≤ T.degree c) :
    ∃ l₀ l₁ l₂ : V, l₀ ≠ l₁ ∧ l₀ ≠ l₂ ∧ l₁ ≠ l₂ ∧
      T.degree l₀ = 1 ∧ T.degree l₁ = 1 ∧ T.degree l₂ = 1 := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  have hnt : Nontrivial V := by
    have hpos : 0 < (T.neighborFinset c).card := by
      rw [card_neighborFinset_eq_degree]; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨⟨c, w, ((mem_neighborFinset T c w).mp hw).ne⟩⟩
  have hdeg_pos : ∀ v : V, 1 ≤ T.degree v := fun v ↦ by
    obtain ⟨w, hvw⟩ := exists_ne v
    obtain ⟨p⟩ := hT.connected v w
    cases p with
    | nil => exact absurd rfl hvw
    | @cons _ u _ hvu _ =>
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset T v u).mpr hvu⟩
  let L : Finset V := Finset.univ.filter fun v ↦ T.degree v = 1
  let B : Finset V := Finset.univ.filter fun v ↦ ¬ T.degree v = 1
  have hL_ge : 3 ≤ L.card := by
    by_contra hlt
    have hcB : c ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ c, by omega⟩
    have hsum_L : ∑ v ∈ L, T.degree v = L.card := by
      calc ∑ v ∈ L, T.degree v = ∑ _v ∈ L, 1 :=
            Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2
        _ = L.card := by simp
    have hsum_B : 2 * B.card + 1 ≤ ∑ v ∈ B, T.degree v := by
      rw [← Finset.add_sum_erase _ _ hcB]
      have herase : ∑ _v ∈ B.erase c, 2 ≤ ∑ v ∈ B.erase c, T.degree v := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        have hne1 : T.degree v ≠ 1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).2
        have h1 : 1 ≤ T.degree v := hdeg_pos v
        omega
      simp only [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hcB] at herase
      have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr ⟨c, hcB⟩
      omega
    have hsum_all : ∑ v : V, T.degree v = (∑ v ∈ L, T.degree v) + ∑ v ∈ B, T.degree v :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun v ↦ T.degree v = 1) (fun v ↦ T.degree v)).symm
    have hcard_all : L.card + B.card = Fintype.card V := by
      have h1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V)
        (fun v ↦ T.degree v = 1) (fun _ ↦ (1 : ℕ))
      simpa only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] using h1
    have hhand : ∑ v : V, T.degree v = 2 * T.edgeFinset.card := by
      convert T.sum_degrees_eq_twice_card_edges using 2
      exact congrArg (@Finset.card V) (by ext; simp)
    have hedge : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
    omega
  obtain ⟨l₀, hl₀⟩ := Finset.card_pos.mp (by omega : 0 < L.card)
  have hL1 : 2 ≤ (L.erase l₀).card := by rw [Finset.card_erase_of_mem hl₀]; omega
  obtain ⟨l₁, hl₁⟩ := Finset.card_pos.mp (by omega : 0 < (L.erase l₀).card)
  have hL2 : 1 ≤ ((L.erase l₀).erase l₁).card := by rw [Finset.card_erase_of_mem hl₁]; omega
  obtain ⟨l₂, hl₂⟩ := Finset.card_pos.mp (by omega : 0 < ((L.erase l₀).erase l₁).card)
  exact ⟨l₀, l₁, l₂, (Finset.mem_erase.mp hl₁).1.symm,
    (Finset.mem_erase.mp (Finset.mem_of_mem_erase hl₂)).1.symm, (Finset.mem_erase.mp hl₂).1.symm,
    (Finset.mem_filter.mp hl₀).2,
    (Finset.mem_filter.mp (Finset.mem_of_mem_erase hl₁)).2,
    (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl₂))).2⟩

end TreePeeling

/-! ### 5. Collatz–Sinogowitz Theorem for Trees and Connected Graphs -/

section CollatzSinogowitz

variable {V : Type*} [Fintype V]

/-- **Collatz–Sinogowitz theorem for trees (path lower bound)**: every finite tree `T` on `V` has
adjacency spectral radius at least that of the path graph `pathGraph (Fintype.card V)`. -/
theorem IsTree.adjSpectralRadius_pathGraph_le {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) :
    (pathGraph (Fintype.card V)).adjSpectralRadius ≤ T.adjSpectralRadius := by
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨e, he⟩ := hT.exists_isAlternatingLeafPeelingOrder
  exact he.adjSpectralRadius_pathGraph_le

/-- **Collatz–Sinogowitz theorem for trees (explicit cosine lower bound)**: every finite tree `T`
on `V` satisfies `2 * Real.cos (Real.pi / (Fintype.card V + 1)) ≤ T.adjSpectralRadius`. -/
theorem IsTree.two_mul_cos_pi_div_le_adjSpectralRadius {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) :
    2 * Real.cos (Real.pi / ((Fintype.card V : ℝ) + 1)) ≤ T.adjSpectralRadius := by
  have : Nonempty V := hT.connected.nonempty
  rw [← adjSpectralRadius_pathGraph Fintype.card_ne_zero]
  exact hT.adjSpectralRadius_pathGraph_le

/-- **Collatz–Sinogowitz equality characterization for trees**: a finite tree `T` on `V` attains
the minimum adjacency spectral radius `(pathGraph (Fintype.card V)).adjSpectralRadius` if and only
if `T` is isomorphic to `pathGraph (Fintype.card V)`. -/
theorem IsTree.adjSpectralRadius_eq_pathGraph_iff_nonempty_iso {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) :
    T.adjSpectralRadius = (pathGraph (Fintype.card V)).adjSpectralRadius ↔
      Nonempty (T ≃g pathGraph (Fintype.card V)) := by
  refine ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ φ.adjSpectralRadius_eq⟩
  classical
  have : Nonempty V := hT.connected.nonempty
  refine hT.nonempty_iso_pathGraph_of_degree_le_two fun c ↦ ?_
  by_contra hc_gt
  have hc : 3 ≤ T.degree c := by omega
  obtain ⟨l₀, l₁, l₂, h01, h02, h12, hd0, hd1, hd2⟩ :=
    hT.exists_three_leaves_of_exists_three_le_degree hc
  have h4 : 4 ≤ Fintype.card V := hT.four_le_card_of_three_leaves h01 h02 h12 hd0 hd1 hd2
  obtain ⟨e, he, -, -, hl₂_idx⟩ :=
    hT.exists_isAlternatingLeafPeelingOrder_three_leaves h01 h02 h12 hd0 hd1 hd2
  let n := Fintype.card V
  have hn : n ≠ 0 := by omega
  let w : V → ℝ := fun v ↦ pathPerronVec n (altEquiv n (e.symm v))
  have hcomp := pathGraph_quad_le_of_peeling he
  have hray_upper : w ⬝ᵥ (T.adjMatrix ℝ *ᵥ w) ≤ (pathGraph n).adjSpectralRadius * (w ⬝ᵥ w) := by
    rw [← heq]
    exact T.adjSpectralRadius_dotProduct_mulVec_le w
  have hquad_eq : (pathGraph n).adjSpectralRadius * (w ⬝ᵥ w) = w ⬝ᵥ (T.adjMatrix ℝ *ᵥ w) :=
    le_antisymm hcomp.1 hray_upper
  have heig : T.adjMatrix ℝ *ᵥ w = (pathGraph n).adjSpectralRadius • w := by
    rw [← heq, T.adjSpectralRadius_eq_maxEigenvalue]
    refine (T.isSymm_adjMatrix (α := ℝ)).mulVec_eq_maxEigenvalue_smul_of_dotProduct ?_
    rw [← T.adjSpectralRadius_eq_maxEigenvalue, heq, hquad_eq]
  let t₂ : Fin n := ⟨2, by omega⟩
  have ht₂ : t₂.val + 1 < n := by dsimp [t₂]; omega
  have het₂ : e t₂ = l₂ := by
    have : e.symm l₂ = t₂ := Fin.ext (by simpa [t₂] using hl₂_idx)
    rw [← this, e.apply_symm_apply]
  let q₂ : Fin n := (he t₂ ht₂).1.choose
  have hq₂_adj : T.Adj l₂ (e q₂) := by
    rw [← het₂]
    exact (he t₂ ht₂).1.choose_spec.1.2
  have hq₂_val : w (e q₂) = Real.sin (3 * Real.pi / ((n : ℝ) + 1)) := by
    have hpeq := hcomp.2 hquad_eq t₂ ht₂
    simpa [w, q₂, t₂] using hpeq.trans (pathPerronVec_altEquiv_min_four h4)
  have huniq_l₂ : ∀ {x y : V}, T.Adj l₂ x → T.Adj l₂ y → x = y := fun hx hy ↦
    (degree_eq_one_iff_existsUnique_adj.mp hd2).unique hx hy
  have hmul_lhs : (T.adjMatrix ℝ *ᵥ w) l₂ = w (e q₂) := by
    simp only [Matrix.mulVec, dotProduct, adjMatrix_apply]
    rw [Finset.sum_eq_single (e q₂)]
    · simp [hq₂_adj]
    · intro v _ hv
      have : ¬ T.Adj l₂ v := fun hadj ↦ hv (huniq_l₂ hadj hq₂_adj)
      simp [this]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hmul_rhs :
      (T.adjMatrix ℝ *ᵥ w) l₂ =
        Real.sin (Real.pi / ((n : ℝ) + 1)) + Real.sin (3 * Real.pi / ((n : ℝ) + 1)) := by
    have hlhs := congrFun heig l₂
    rw [Pi.smul_apply, smul_eq_mul, adjSpectralRadius_pathGraph hn] at hlhs
    have hwl₂ : w l₂ = Real.sin (2 * Real.pi / ((n : ℝ) + 1)) := by
      rw [← het₂]
      simp only [w, Equiv.symm_apply_apply]
      rw [pathPerronVec_altEquiv]
      simp [t₂]
      norm_num
    rw [hlhs, hwl₂]
    let θ : ℝ := Real.pi / ((n : ℝ) + 1)
    have htrig := two_mul_cos_mul_sin (2 * θ) θ
    have h1 : 2 * θ - θ = θ := by ring
    have h3 : 2 * θ + θ = 3 * θ := by ring
    rw [h1, h3] at htrig
    have h2' : 2 * Real.pi / ((n : ℝ) + 1) = 2 * θ := by simp [θ, mul_div_assoc]
    have h3' : 3 * Real.pi / ((n : ℝ) + 1) = 3 * θ := by simp [θ, mul_div_assoc]
    rw [h2', h3', htrig]
  have hsin0 : Real.sin (Real.pi / ((n : ℝ) + 1)) = 0 := by linarith
  have hsin_pos : 0 < Real.sin (Real.pi / ((n : ℝ) + 1)) := by
    have := pathPerronVec_pos (⟨0, by omega⟩ : Fin n)
    simpa [pathPerronVec] using this
  linarith

/-- **Collatz–Sinogowitz equality characterization for trees (explicit cosine form)**: a finite
tree `T` on `V` satisfies `T.adjSpectralRadius = 2 * Real.cos (Real.pi / (Fintype.card V + 1))`
if and only if `T` is isomorphic to `pathGraph (Fintype.card V)`. -/
theorem IsTree.adjSpectralRadius_eq_two_mul_cos_pi_div_iff_nonempty_iso {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) :
    T.adjSpectralRadius = 2 * Real.cos (Real.pi / ((Fintype.card V : ℝ) + 1)) ↔
      Nonempty (T ≃g pathGraph (Fintype.card V)) := by
  have : Nonempty V := hT.connected.nonempty
  rw [← adjSpectralRadius_pathGraph Fintype.card_ne_zero]
  exact hT.adjSpectralRadius_eq_pathGraph_iff_nonempty_iso

/-- **Collatz–Sinogowitz theorem for connected graphs (path lower bound)**: every connected finite
simple graph `G` on `V` has adjacency spectral radius at least that of
`pathGraph (Fintype.card V)`. -/
theorem Connected.adjSpectralRadius_pathGraph_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    (pathGraph (Fintype.card V)).adjSpectralRadius ≤ G.adjSpectralRadius := by
  classical
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  exact hT.adjSpectralRadius_pathGraph_le.trans (adjSpectralRadius_mono hTG)

/-- **Collatz–Sinogowitz theorem for connected graphs (explicit cosine lower bound)**: every
connected finite simple graph `G` on `V` satisfies
`2 * Real.cos (Real.pi / (Fintype.card V + 1)) ≤ G.adjSpectralRadius`. -/
theorem Connected.two_mul_cos_pi_div_le_adjSpectralRadius {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    2 * Real.cos (Real.pi / ((Fintype.card V : ℝ) + 1)) ≤ G.adjSpectralRadius := by
  have : Nonempty V := hG.nonempty
  rw [← adjSpectralRadius_pathGraph Fintype.card_ne_zero]
  exact hG.adjSpectralRadius_pathGraph_le

/-- **Collatz–Sinogowitz equality characterization for connected graphs**: a connected finite
simple graph `G` on `V` has adjacency spectral radius equal to
`(pathGraph (Fintype.card V)).adjSpectralRadius` if and only if `G` is isomorphic to
`pathGraph (Fintype.card V)`. -/
theorem Connected.adjSpectralRadius_eq_pathGraph_iff_nonempty_iso {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    G.adjSpectralRadius = (pathGraph (Fintype.card V)).adjSpectralRadius ↔
      Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  refine ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ φ.adjSpectralRadius_eq⟩
  classical
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  have h1 : (pathGraph (Fintype.card V)).adjSpectralRadius ≤ T.adjSpectralRadius :=
    hT.adjSpectralRadius_pathGraph_le
  have h2 : T.adjSpectralRadius ≤ G.adjSpectralRadius := adjSpectralRadius_mono hTG
  have hTG_rad : T.adjSpectralRadius = G.adjSpectralRadius := by linarith
  have hTP_rad : T.adjSpectralRadius = (pathGraph (Fintype.card V)).adjSpectralRadius := by
    linarith
  have hTG_eq : T = G := (hG.adjSpectralRadius_eq_iff_eq_of_le_right hTG).mp hTG_rad
  have hiso : Nonempty (T ≃g pathGraph (Fintype.card V)) :=
    hT.adjSpectralRadius_eq_pathGraph_iff_nonempty_iso.mp hTP_rad
  rwa [hTG_eq] at hiso

/-- **Collatz–Sinogowitz equality characterization for connected graphs (explicit cosine form)**: a
connected finite simple graph `G` on `V` satisfies
`G.adjSpectralRadius = 2 * Real.cos (Real.pi / (Fintype.card V + 1))` if and only if `G` is
isomorphic to `pathGraph (Fintype.card V)`. -/
theorem Connected.adjSpectralRadius_eq_two_mul_cos_pi_div_iff_nonempty_iso {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    G.adjSpectralRadius = 2 * Real.cos (Real.pi / ((Fintype.card V : ℝ) + 1)) ↔
      Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  have : Nonempty V := hG.nonempty
  rw [← adjSpectralRadius_pathGraph Fintype.card_ne_zero]
  exact hG.adjSpectralRadius_eq_pathGraph_iff_nonempty_iso

end CollatzSinogowitz

/-! ### 6. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness for `IsAlternatingLeafPeelingOrder`: `pathGraph 3` admits an
alternating leaf-peeling ordering. -/
theorem exists_isAlternatingLeafPeelingOrder_pathGraph_three :
    ∃ e : Fin (Fintype.card (Fin 3)) ≃ Fin 3,
      (pathGraph 3).IsAlternatingLeafPeelingOrder e :=
  ⟨(finCongr (Fintype.card_fin 3)).trans (altEquiv 3),
    isAlternatingLeafPeelingOrder_pathGraph_altEquiv 3⟩

/-- Negative `[Nontrivial]` witness for `IsAlternatingLeafPeelingOrder`: the complete graph
`completeGraph (Fin 3)` admits no alternating leaf-peeling ordering. -/
theorem not_isAlternatingLeafPeelingOrder_completeGraph_fin_three
    (e : Fin (Fintype.card (Fin 3)) ≃ Fin 3) :
    ¬ (completeGraph (Fin 3)).IsAlternatingLeafPeelingOrder e := by
  intro h
  have h0 : (0 : Fin (Fintype.card (Fin 3))).val + 1 < Fintype.card (Fin 3) := by
    simp [Fintype.card_fin]
  let i₀ : Fin (Fintype.card (Fin 3)) := ⟨0, by simp [Fintype.card_fin]⟩
  let i₁ : Fin (Fintype.card (Fin 3)) := ⟨1, by simp [Fintype.card_fin]⟩
  let i₂ : Fin (Fintype.card (Fin 3)) := ⟨2, by simp [Fintype.card_fin]⟩
  obtain ⟨⟨q, -, huniq⟩, -⟩ := h i₀ h0
  have h1 : i₁ = q :=
    huniq i₁ ⟨by decide, by simpa only [top_adj] using e.injective.ne (by decide : i₀ ≠ i₁)⟩
  have h2 : i₂ = q :=
    huniq i₂ ⟨by decide, by simpa only [top_adj] using e.injective.ne (by decide : i₀ ≠ i₂)⟩
  exact absurd (congrArg Fin.val (h1.trans h2.symm)) (by decide)

/-- Strict separation witness among finite trees on `Fin 4`: the star tree `K_{1,3}` has strictly
larger adjacency spectral radius than `pathGraph 4`. -/
theorem exists_isTree_adjSpectralRadius_pathGraph_lt :
    ∃ (T : SimpleGraph (Fin 4)) (dT : DecidableRel T.Adj),
      T.IsTree ∧ (pathGraph 4).adjSpectralRadius < @adjSpectralRadius _ _ T dT := by
  let S : SimpleGraph (Fin 4) :=
    { Adj := fun a b ↦ (a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun a h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact h rfl⟩ }
  let _ : DecidableRel S.Adj :=
    fun a b ↦ inferInstanceAs (Decidable ((a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0)))
  have hconn : S.Connected := by
    refine ⟨fun a b ↦ ?_⟩
    have h0 : ∀ x : Fin 4, S.Reachable x 0 := fun x ↦ by
      by_cases hx : x = 0
      · subst hx; exact Reachable.refl 0
      · exact (show S.Adj x 0 from Or.inr ⟨rfl, hx⟩).reachable
    exact (h0 a).trans (h0 b).symm
  have htree : S.IsTree := by
    rw [isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    have hedge : S.edgeFinset = {s(0, 1), s(0, 2), s(0, 3)} := by
      ext e
      induction e using Sym2.inductionOn with
      | _ a b =>
        fin_cases a <;> fin_cases b <;> simp [mem_edgeFinset, mem_edgeSet, S]
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, hedge]
    decide
  have hnot_iso : ¬ Nonempty (S ≃g pathGraph (Fintype.card (Fin 4))) := by
    rintro ⟨φ⟩
    have hdegS : S.degree 0 = 3 := by
      have hnb : S.neighborFinset 0 = {1, 2, 3} := by
        ext x; fin_cases x <;> simp [mem_neighborFinset, S]
      rw [← card_neighborFinset_eq_degree, hnb]
      decide
    have hdegP : (pathGraph (Fintype.card (Fin 4))).degree (φ 0) ≤ 2 := by
      have hcard : ∀ x : Fin 4, (pathGraph 4).degree x ≤ 2 := fun x ↦ by
        fin_cases x <;> decide
      exact hcard (φ 0)
    have hdeg_eq : S.degree 0 = (pathGraph (Fintype.card (Fin 4))).degree (φ 0) :=
      (φ.degree_eq 0).symm
    omega
  have hcos_eq : (pathGraph 4).adjSpectralRadius = 2 * Real.cos (Real.pi / ((4 : ℝ) + 1)) :=
    adjSpectralRadius_pathGraph (by decide)
  have hle : (pathGraph 4).adjSpectralRadius ≤ S.adjSpectralRadius := by
    rw [hcos_eq]
    simpa [Fintype.card_fin] using htree.two_mul_cos_pi_div_le_adjSpectralRadius
  have hne : S.adjSpectralRadius ≠ (pathGraph 4).adjSpectralRadius := by
    intro heq
    rw [hcos_eq] at heq
    exact hnot_iso (htree.adjSpectralRadius_eq_two_mul_cos_pi_div_iff_nonempty_iso.mp (by
      simpa [Fintype.card_fin] using heq))
  exact ⟨S, inferInstance, htree, hle.lt_of_ne hne.symm⟩

/-- Sharpness witness showing connectedness is essential for the Collatz–Sinogowitz lower bound:
on `Fin 3`, `(⊥ : SimpleGraph (Fin 3)).adjSpectralRadius < (pathGraph 3).adjSpectralRadius`. -/
theorem adjSpectralRadius_bot_fin_three_lt_pathGraph_three :
    (⊥ : SimpleGraph (Fin 3)).adjSpectralRadius < (pathGraph 3).adjSpectralRadius := by
  rw [adjSpectralRadius_bot, adjSpectralRadius_pathGraph_three]
  exact Real.sqrt_pos.mpr (by norm_num)

end Witnesses

end SimpleGraph
