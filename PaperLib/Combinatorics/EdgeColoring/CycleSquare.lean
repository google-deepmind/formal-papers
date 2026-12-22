/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.EdgeColoring.TotalColoring
public import PaperLib.Combinatorics.LasonNullstellensatz
public import PaperLib.Combinatorics.SimpleGraph.OddIndependence
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring

/-!
# Graph Polynomials, Cycle Squares, and Total List Coloring of Cycles

This module develops the multivariate graph polynomial over `ℤ`, the Combinatorial Nullstellensatz
list-coloring criterion on `Fin n`, the Fleischner–Stiebitz theorem that
`(cycleGraph (3 * k)).square` is `3`-choosable via cube roots of unity in `ZMod 7`, the canonical
isomorphism `(cycleGraph m).totalGraph ≃g (cycleGraph (2 * m)).square` (`3 ≤ m`), and the exact
`3`-total-choosability dichotomy and sharpness counterexamples for cycles.

## Main declarations

- `SimpleGraph.graphPolynomial`, `graphPolynomial_def`, `graphPolynomial_bot`,
  `eval_map_graphPolynomial`, `eval_graphPolynomial`, `ne_of_eval_map_graphPolynomial_ne_zero`,
  `eval_map_graphPolynomial_ne_zero_iff`, `eval_graphPolynomial_ne_zero_iff`,
  `totalDegree_graphPolynomial_le`, `isChoosable_of_graphPolynomial_isMaximalMonomial`,
  `isChoosable_of_graphPolynomial_coeff_ne_zero`.
- `SimpleGraph.coeff_two_graphPolynomial_square_cycleGraph_three_mul_ne_zero`,
  `isChoosable_three_square_cycleGraph_three_mul`, `isChoosable_three_square_cycleGraph_of_dvd`.
- `SimpleGraph.totalGraphCycleIsoSquare`, `totalGraphCycleIsoSquare_apply_def`,
  `totalGraphCycleIsoSquare_apply_inl`, `totalGraphCycleIsoSquare_symm_apply_of_mod_two_eq_zero`,
  `isChoosable_three_totalGraph_cycleGraph_three_mul`,
  `listChromaticNumber_totalGraph_cycleGraph_three_mul`.
- `SimpleGraph.dvd_three_of_colorable_three_square_cycleGraph`,
  `colorable_three_square_cycleGraph_iff`, `isChoosable_three_square_cycleGraph_iff`,
  `colorable_three_totalGraph_cycleGraph_iff`, `isChoosable_three_totalGraph_cycleGraph_iff`,
  `not_colorable_three_square_cycleGraph_eight`, `not_isChoosable_three_square_cycleGraph_eight`,
  `not_colorable_three_totalGraph_cycleGraph_four`,
  `not_isChoosable_three_totalGraph_cycleGraph_four`.

## References

* Jonathan A. Noel, *The List Total Colouring Conjecture is False*, arXiv:2609.38417 (2026)
  (source licensed under CC0 1.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Graph Polynomial and Combinatorial Nullstellensatz Choosability Criterion -/

section GraphPolynomial

/-- The canonical multivariate graph polynomial
$\prod_{i < j,\, \{i,j\} \in E(G)} (X_i - X_j) \in \mathbb{Z}[X_0, \dots, X_{n-1}]$ of a simple
graph `G` on `Fin n`. -/
noncomputable def graphPolynomial {n : ℕ} (G : SimpleGraph (Fin n)) : MvPolynomial (Fin n) ℤ := by
  classical
  exact ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2 ∧ G.Adj p.1 p.2),
    (MvPolynomial.X p.1 - MvPolynomial.X p.2)

/-- Definitional expansion of `SimpleGraph.graphPolynomial` for a decidable adjacency relation. -/
lemma graphPolynomial_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.graphPolynomial =
      ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2 ∧ G.Adj p.1 p.2),
        (MvPolynomial.X p.1 - MvPolynomial.X p.2) := by
  rw [graphPolynomial]; congr 1; ext p; simp

/-- The edgeless graph `⊥` on `Fin n` has graph polynomial `1`. -/
@[simp, grind =]
theorem graphPolynomial_bot {n : ℕ} : (⊥ : SimpleGraph (Fin n)).graphPolynomial = 1 := by
  rw [graphPolynomial_def]; simp

@[simp, grind =]
theorem eval₂_graphPolynomial {n : ℕ} {R : Type*} [CommRing R] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (x : Fin n → R) :
    MvPolynomial.eval₂ (Int.castRingHom R) x G.graphPolynomial =
      ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2 ∧ G.Adj p.1 p.2),
        (x p.1 - x p.2) := by
  rw [← MvPolynomial.eval_map, graphPolynomial_def, map_prod, map_prod]
  exact Finset.prod_congr rfl fun p _ ↦ by simp

/-- Evaluating the mapped graph polynomial of `G` at `x : Fin n → R` equals the product of
`x p.1 - x p.2` over all upper-triangular edges `p.1 < p.2` of `G`. -/
@[grind =]
theorem eval_map_graphPolynomial {n : ℕ} {R : Type*} [CommRing R] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (x : Fin n → R) :
    MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom R) G.graphPolynomial) =
      ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2 ∧ G.Adj p.1 p.2),
        (x p.1 - x p.2) := by
  rw [MvPolynomial.eval_map, eval₂_graphPolynomial]

@[simp, grind =]
theorem eval_graphPolynomial {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Fin n → ℤ) :
    MvPolynomial.eval x G.graphPolynomial =
      ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2 ∧ G.Adj p.1 p.2),
        (x p.1 - x p.2) := by
  rw [graphPolynomial_def, map_prod]; exact Finset.prod_congr rfl fun p _ ↦ by simp

/-- Over any commutative ring `R`, if evaluating the mapped graph polynomial of `G` at
`x : Fin n → R` gives a nonzero element, then `x` assigns distinct values to all adjacent pairs of
vertices of `G`. -/
theorem ne_of_eval_map_graphPolynomial_ne_zero {n : ℕ} {R : Type*} [CommRing R]
    {G : SimpleGraph (Fin n)} {x : Fin n → R}
    (h : MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom R) G.graphPolynomial) ≠ 0)
    {i j : Fin n} (hadj : G.Adj i j) : x i ≠ x j := by
  classical
  rw [eval_map_graphPolynomial] at h; intro heq; apply h
  rcases lt_or_gt_of_ne (G.ne_of_adj hadj) with hij | hji
  · exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij, hadj⟩)
      (sub_eq_zero.mpr heq)
  · exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ (j, i), hji, hadj.symm⟩)
      (sub_eq_zero.mpr heq.symm)

/-- Over a commutative integral domain `R`, evaluating the mapped graph polynomial of `G` at
`x : Fin n → R` is nonzero if and only if `x i ≠ x j` for every adjacent pair `G.Adj i j`. -/
theorem eval_map_graphPolynomial_ne_zero_iff {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    {G : SimpleGraph (Fin n)} {x : Fin n → R} :
    MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom R) G.graphPolynomial) ≠ 0 ↔
      ∀ ⦃i j : Fin n⦄, G.Adj i j → x i ≠ x j := by
  classical
  refine ⟨fun h i j hadj ↦ ne_of_eval_map_graphPolynomial_ne_zero h hadj, fun h ↦ ?_⟩
  rw [eval_map_graphPolynomial, Finset.prod_ne_zero_iff]
  exact fun p hp ↦ sub_ne_zero.mpr (h (Finset.mem_filter.mp hp).2.2)

/-- Integer specialization of `SimpleGraph.eval_map_graphPolynomial_ne_zero_iff`:
`MvPolynomial.eval x G.graphPolynomial ≠ 0` iff `x` is a proper `ℤ`-coloring of `G`. -/
theorem eval_graphPolynomial_ne_zero_iff {n : ℕ} {G : SimpleGraph (Fin n)} {x : Fin n → ℤ} :
    MvPolynomial.eval x G.graphPolynomial ≠ 0 ↔ ∀ ⦃i j : Fin n⦄, G.Adj i j → x i ≠ x j := by
  have hmap : MvPolynomial.map (Int.castRingHom ℤ) G.graphPolynomial = G.graphPolynomial := by
    rw [show Int.castRingHom ℤ = RingHom.id ℤ from RingHom.ext fun _ ↦ Int.cast_id,
      MvPolynomial.map_id]
  simpa only [hmap] using (eval_map_graphPolynomial_ne_zero_iff (R := ℤ) (G := G) (x := x))

/-- The total degree of `G.graphPolynomial` is at most the number of upper-triangular edges
`{(i, j) | i < j ∧ G.Adj i j}`. -/
theorem totalDegree_graphPolynomial_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.graphPolynomial.totalDegree ≤
      ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2 ∧ G.Adj p.1 p.2)).card := by
  rw [graphPolynomial_def]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_sum (g := fun _ ↦ 1) fun p _ ↦ ?_).trans (by simp))
  have hneg : (-MvPolynomial.X p.2 : MvPolynomial (Fin n) ℤ) = (-1 : ℤ) • MvPolynomial.X p.2 := by
    simp
  rw [sub_eq_add_neg, hneg]; refine (MvPolynomial.totalDegree_add _ _).trans ?_
  simp only [MvPolynomial.totalDegree_X, sup_le_iff, le_refl, true_and]
  exact (MvPolynomial.totalDegree_smul_le (-1 : ℤ) (MvPolynomial.X p.2)).trans (by simp)

/-- **Lasoń Nullstellensatz list-coloring criterion.** If `t : Fin n →₀ ℕ` is a maximal monomial of
`G.graphPolynomial` and `t i < k` for every vertex `i : Fin n`, then `G` is `k`-choosable. -/
theorem isChoosable_of_graphPolynomial_isMaximalMonomial {n k : ℕ} {G : SimpleGraph (Fin n)}
    {t : Fin n →₀ ℕ} (ht : G.graphPolynomial.IsMaximalMonomial t)
    (htk : ∀ i : Fin n, t i < k) : G.IsChoosable k := by
  rw [isChoosable_iff]; intro L hL
  let S : Fin n → Finset ℤ := fun i ↦ (L i).map ⟨Nat.cast, Nat.cast_injective⟩
  obtain ⟨x, hx, hne⟩ := MvPolynomial.exists_eval_ne_zero_of_isMaximalMonomial ht S
    fun i ↦ by rw [Finset.card_map]; exact (htk i).trans_le (hL i)
  have hx_nat : ∀ i : Fin n, (x i).toNat ∈ L i ∧ ((x i).toNat : ℤ) = x i := fun i ↦ by
    obtain ⟨m, hmL, hmx⟩ := Finset.mem_map.mp (hx i)
    change (m : ℤ) = x i at hmx; rw [← hmx]; exact ⟨hmL, rfl⟩
  refine isListColorable_iff.mpr ⟨fun i ↦ (x i).toNat,
    isListColoring_iff.mpr ⟨fun i ↦ (hx_nat i).1, fun i j hadj heq ↦ ?_⟩⟩
  exact eval_graphPolynomial_ne_zero_iff.mp hne hadj
    (by rw [← (hx_nat i).2, ← (hx_nat j).2, heq])

/-- **Alon Combinatorial Nullstellensatz list-coloring criterion.** If `G.graphPolynomial` has a
nonzero coefficient at `t : Fin n →₀ ℕ` with `G.graphPolynomial.totalDegree ≤ ∑ i, t i` and
`t i < k` for every `i : Fin n`, then `G` is `k`-choosable. -/
theorem isChoosable_of_graphPolynomial_coeff_ne_zero {n k : ℕ} {G : SimpleGraph (Fin n)}
    {t : Fin n →₀ ℕ} (ht : G.graphPolynomial.coeff t ≠ 0)
    (hdeg : G.graphPolynomial.totalDegree ≤ ∑ i : Fin n, t i)
    (htk : ∀ i : Fin n, t i < k) : G.IsChoosable k := by
  have htdeg : t.degree = ∑ i : Fin n, t i := by
    rw [Finsupp.degree_apply]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi
  have hle : t.degree ≤ G.graphPolynomial.totalDegree :=
    MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr ht)
  exact isChoosable_of_graphPolynomial_isMaximalMonomial
    (MvPolynomial.isMaximalMonomial_of_totalDegree_eq ht
      (le_antisymm (hdeg.trans_eq htdeg.symm) hle)) htk

end GraphPolynomial

/-! ### 2. Algebraic `3`-Choosability of `(cycleGraph (3 * k)).square` -/

section CycleSquareChoosable

private lemma fin_add_val {N c : ℕ} (hc : c < N) (u : Fin N) {d : Fin N}
    (hd : d.val = c) : (u + d).val = if u.val + c < N then u.val + c else u.val + c - N := by
  have hu := u.isLt; rw [Fin.val_add, hd]
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · conv_lhs => rw [show u.val + c = (u.val + c - N) + N by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma fin_add_one_val {N : ℕ} [NeZero N] (hN : 2 ≤ N) (u : Fin N) :
    (u + 1).val = if u.val + 1 < N then u.val + 1 else u.val + 1 - N :=
  fin_add_val (by omega) u (by change 1 % N = 1; exact Nat.mod_eq_of_lt (by omega))

private lemma fin_add_two_val {N : ℕ} [NeZero N] (hN : 3 ≤ N) (u : Fin N) :
    (u + 2).val = if u.val + 2 < N then u.val + 2 else u.val + 2 - N :=
  fin_add_val (by omega) u (by change 2 % N = 2; exact Nat.mod_eq_of_lt (by omega))

private lemma fin_add_three_val {N : ℕ} [NeZero N] (hN : 4 ≤ N) (u : Fin N) :
    (u + 3).val = if u.val + 3 < N then u.val + 3 else u.val + 3 - N :=
  fin_add_val (by omega) u (by change 3 % N = 3; exact Nat.mod_eq_of_lt (by omega))

private lemma fin_add_one_add_one {N : ℕ} [NeZero N] (hN : 3 ≤ N) (u : Fin N) :
    u + 1 + 1 = u + 2 := by
  apply Fin.ext; have := u.isLt
  rw [fin_add_one_val (by omega), fin_add_one_val (by omega), fin_add_two_val hN]
  split_ifs <;> omega

private lemma fin_add_two_add_one {N : ℕ} [NeZero N] (hN : 4 ≤ N) (u : Fin N) :
    u + 2 + 1 = u + 3 := by
  apply Fin.ext; have := u.isLt
  rw [fin_add_one_val (by omega), fin_add_two_val (by omega), fin_add_three_val hN]
  split_ifs <;> omega

private lemma fin_add_one_add_two {N : ℕ} [NeZero N] (hN : 4 ≤ N) (u : Fin N) :
    u + 1 + 2 = u + 3 := by
  rw [← fin_add_one_add_one (by omega) (u + 1), fin_add_one_add_one (by omega) u,
    fin_add_two_add_one hN u]

private lemma fin_step_ne {N : ℕ} [NeZero N] (hN : 5 ≤ N) (u : Fin N) :
    u ≠ u + 1 ∧ u ≠ u + 2 ∧ u + 1 ≠ u + 2 ∧ u + 1 + 1 ≠ u ∧
      u + 1 + 2 ≠ u ∧ u + 2 + 1 ≠ u ∧ u + 2 + 2 ≠ u := by
  have := u.isLt; rw [fin_add_one_add_one (by omega), fin_add_one_add_two (by omega),
    fin_add_two_add_one (by omega)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [ne_eq, Fin.ext_iff]
  · rw [fin_add_one_val (by omega)]; split_ifs <;> omega
  · rw [fin_add_two_val (by omega)]; split_ifs <;> omega
  · rw [fin_add_one_val (by omega), fin_add_two_val (by omega)]; split_ifs <;> omega
  · rw [fin_add_two_val (by omega)]; split_ifs <;> omega
  · rw [fin_add_three_val (by omega)]; split_ifs <;> omega
  · rw [fin_add_three_val (by omega)]; split_ifs <;> omega
  · rw [fin_add_two_val (by omega), fin_add_two_val (by omega)]; split_ifs <;> omega

private lemma cycleGraph_adj_iff_add_one {N : ℕ} [NeZero N] (hN : 3 ≤ N) (u v : Fin N) :
    (cycleGraph N).Adj u v ↔ v = u + 1 ∨ u = v + 1 :=
  ⟨TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj, fun h ↦
    h.elim (fun hv ↦ hv ▸ TauCeti.cycleGraph_adj_add_one hN u)
      (fun hu ↦ (hu ▸ TauCeti.cycleGraph_adj_add_one hN v).symm)⟩

private lemma square_cycleGraph_adj_add_one {N : ℕ} [NeZero N] (hN : 3 ≤ N) (u : Fin N) :
    ((cycleGraph N).square).Adj u (u + 1) :=
  (cycleGraph N).le_square (TauCeti.cycleGraph_adj_add_one hN u)

private lemma square_cycleGraph_adj_add_two {N : ℕ} [NeZero N] (hN : 3 ≤ N) (u : Fin N) :
    ((cycleGraph N).square).Adj u (u + 2) := by
  have hne : u ≠ u + 2 := fun h ↦ by
    have := u.isLt; have hv := congrArg Fin.val h
    rw [fin_add_two_val hN] at hv; split_ifs at hv <;> omega
  refine (square_adj_iff (cycleGraph N) u (u + 2)).mpr
    ⟨hne, Or.inr ⟨u + 1, TauCeti.cycleGraph_adj_add_one hN u, ?_⟩⟩
  rw [← fin_add_one_add_one hN u]; exact TauCeti.cycleGraph_adj_add_one hN (u + 1)

private lemma square_cycleGraph_adj_iff {N : ℕ} [NeZero N] (hN : 5 ≤ N) (u v : Fin N) :
    ((cycleGraph N).square).Adj u v ↔
      v = u + 1 ∨ u = v + 1 ∨ v = u + 2 ∨ u = v + 2 := by
  refine ⟨fun hadj ↦ ?_, ?_⟩
  · obtain ⟨hne, h1 | ⟨w, huw, hwv⟩⟩ := (square_adj_iff (cycleGraph N) u v).mp hadj
    · exact ((cycleGraph_adj_iff_add_one (by omega) u v).mp h1).imp id Or.inl
    · rcases (cycleGraph_adj_iff_add_one (by omega) u w).mp huw with hw | hu <;>
        rcases (cycleGraph_adj_iff_add_one (by omega) w v).mp hwv with hv | hw'
      · exact Or.inr (Or.inr (Or.inl (by rw [hv, hw, fin_add_one_add_one (by omega)])))
      · exact (hne (add_right_cancel (hw.symm.trans hw'))).elim
      · exact (hne (hu.trans hv.symm)).elim
      · exact Or.inr (Or.inr (Or.inr (by rw [hu, hw', fin_add_one_add_one (by omega)])))
  · rintro (rfl | rfl | rfl | rfl)
    · exact square_cycleGraph_adj_add_one (by omega) u
    · exact (square_cycleGraph_adj_add_one (by omega) v).symm
    · exact square_cycleGraph_adj_add_two (by omega) u
    · exact (square_cycleGraph_adj_add_two (by omega) v).symm

private def orderedPair {N : ℕ} (a b : Fin N) : Fin N × Fin N := if a < b then (a, b) else (b, a)

private lemma orderedPair_comm {N : ℕ} (a b : Fin N) : orderedPair a b = orderedPair b a := by
  dsimp only [orderedPair]; rcases lt_trichotomy a b with hab | rfl | hba
  · rw [ite_eq_left hab, ite_eq_right (asymm hab)]
  · simp
  · rw [ite_eq_right (asymm hba), ite_eq_left hba]

private lemma orderedPair_lt {N : ℕ} {a b : Fin N} (hne : a ≠ b) :
    (orderedPair a b).1 < (orderedPair a b).2 := by
  dsimp only [orderedPair]
  rcases lt_or_gt_of_ne hne with hab | hba <;> [rw [ite_eq_left hab]; rw [ite_eq_right (asymm hba)]]
  exacts [hab, hba]

private lemma orderedPair_eq_iff {N : ℕ} (a b c d : Fin N) :
    orderedPair a b = orderedPair c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ by rw [h1, h2])
    fun ⟨h1, h2⟩ ↦ by rw [h1, h2, orderedPair_comm]⟩
  dsimp only [orderedPair] at h
  split_ifs at h with h1 h2 h2 <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;> tauto

private def stepToEdge {N : ℕ} [NeZero N] : Fin N ⊕ Fin N → Fin N × Fin N
  | Sum.inl i => orderedPair i (i + 1)
  | Sum.inr i => orderedPair i (i + 2)

private noncomputable def stepUpperEdgeEquiv {N : ℕ} [NeZero N] (hN : 5 ≤ N)
    [DecidableRel ((cycleGraph N).square).Adj] :
    Fin N ⊕ Fin N ≃ {p : Fin N × Fin N //
      p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter
        (fun p ↦ p.1 < p.2 ∧ ((cycleGraph N).square).Adj p.1 p.2)} := by
  have hmem : ∀ s : Fin N ⊕ Fin N, stepToEdge s ∈ (Finset.univ : Finset (Fin N × Fin N)).filter
      (fun p ↦ p.1 < p.2 ∧ ((cycleGraph N).square).Adj p.1 p.2) := by
    rintro (i | i)
    · have hadj := square_cycleGraph_adj_add_one (by omega) i
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, orderedPair_lt (fin_step_ne hN i).1, ?_⟩
      dsimp only [stepToEdge, orderedPair]; split_ifs <;> [exact hadj; exact hadj.symm]
    · have hadj := square_cycleGraph_adj_add_two (by omega) i
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, orderedPair_lt (fin_step_ne hN i).2.1, ?_⟩
      dsimp only [stepToEdge, orderedPair]; split_ifs <;> [exact hadj; exact hadj.symm]
  refine Equiv.ofBijective (fun s ↦ ⟨stepToEdge s, hmem s⟩) ⟨?_, ?_⟩
  · rintro (i | i) (j | j) heq
    · rcases (orderedPair_eq_iff i (i + 1) j (j + 1)).mp (Subtype.mk.inj heq) with
        ⟨rfl, _⟩ | ⟨rfl, h2⟩
      exacts [rfl, ((fin_step_ne hN j).2.2.2.1 h2).elim]
    · rcases (orderedPair_eq_iff i (i + 1) j (j + 2)).mp (Subtype.mk.inj heq) with
        ⟨rfl, h2⟩ | ⟨rfl, h2⟩
      exacts [((fin_step_ne hN i).2.2.1 h2).elim, ((fin_step_ne hN j).2.2.2.2.2.1 h2).elim]
    · rcases (orderedPair_eq_iff i (i + 2) j (j + 1)).mp (Subtype.mk.inj heq) with
        ⟨rfl, h2⟩ | ⟨rfl, h2⟩
      exacts [((fin_step_ne hN i).2.2.1 h2.symm).elim, ((fin_step_ne hN j).2.2.2.2.1 h2).elim]
    · rcases (orderedPair_eq_iff i (i + 2) j (j + 2)).mp (Subtype.mk.inj heq) with
        ⟨rfl, _⟩ | ⟨rfl, h2⟩
      exacts [rfl, ((fin_step_ne hN j).2.2.2.2.2.2 h2).elim]
  · rintro ⟨⟨u, v⟩, hp⟩; obtain ⟨_, hlt, hadj⟩ := Finset.mem_filter.mp hp
    rcases (square_cycleGraph_adj_iff hN u v).mp hadj with rfl | rfl | rfl | rfl
    · exact ⟨Sum.inl u, Subtype.ext (by simp [stepToEdge, orderedPair, ite_eq_left hlt])⟩
    · refine ⟨Sum.inl v, Subtype.ext ?_⟩
      change orderedPair v (v + 1) = (v + 1, v); rw [orderedPair_comm, orderedPair, ite_eq_left hlt]
    · exact ⟨Sum.inr u, Subtype.ext (by simp [stepToEdge, orderedPair, ite_eq_left hlt])⟩
    · refine ⟨Sum.inr v, Subtype.ext ?_⟩
      change orderedPair v (v + 2) = (v + 2, v); rw [orderedPair_comm, orderedPair, ite_eq_left hlt]

private lemma prod_filter_upperEdges_eq {N : ℕ} [NeZero N] {M : Type*} [CommMonoid M]
    (hN : 5 ≤ N) [DecidableRel ((cycleGraph N).square).Adj] (f : Fin N × Fin N → M) :
    (∏ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter
        (fun p ↦ p.1 < p.2 ∧ ((cycleGraph N).square).Adj p.1 p.2), f p) =
      ∏ s : Fin N ⊕ Fin N, f (stepToEdge s) := by
  rw [← Finset.prod_coe_sort, ← Equiv.prod_comp (stepUpperEdgeEquiv hN)]; rfl

private lemma totalDegree_graphPolynomial_square_cycleGraph_le {N : ℕ} [NeZero N] (hN : 5 ≤ N) :
    ((cycleGraph N).square).graphPolynomial.totalDegree ≤ 2 * N := by
  classical
  refine (totalDegree_graphPolynomial_le ((cycleGraph N).square)).trans ?_
  rw [← Fintype.card_coe, ← Fintype.card_congr (stepUpperEdgeEquiv hN), Fintype.card_sum,
    Fintype.card_fin]; omega

private lemma degreeOf_X_sub_X_le {N : ℕ} (v a b : Fin N) :
    (MvPolynomial.X a - MvPolynomial.X b : MvPolynomial (Fin N) ℤ).degreeOf v ≤
      if v = a ∨ v = b then 1 else 0 := by
  have hneg : (-MvPolynomial.X b : MvPolynomial (Fin N) ℤ) =
      MvPolynomial.C (-1 : ℤ) * MvPolynomial.X b := by simp
  rw [sub_eq_add_neg, hneg]
  refine (MvPolynomial.degreeOf_add_le v _ _).trans
    ((max_le_max le_rfl (MvPolynomial.degreeOf_C_mul_le _ v _)).trans ?_)
  rw [MvPolynomial.degreeOf_X, MvPolynomial.degreeOf_X]
  by_cases hva : v = a <;> by_cases hvb : v = b <;> simp [hva, hvb] <;> split_ifs <;> omega

private lemma degreeOf_graphPolynomial_square_cycleGraph_le {N : ℕ} [NeZero N] (hN : 5 ≤ N)
    (v : Fin N) :
    ((cycleGraph N).square).graphPolynomial.degreeOf v ≤ 4 := by
  classical
  rw [graphPolynomial_def, prod_filter_upperEdges_eq hN]
  refine (MvPolynomial.degreeOf_prod_le v Finset.univ _).trans <|
    (Finset.sum_le_sum fun s _ ↦ degreeOf_X_sub_X_le v (stepToEdge s).1 (stepToEdge s).2).trans ?_
  let cand : Finset (Fin N ⊕ Fin N) := {Sum.inl v, Sum.inl (v - 1), Sum.inr v, Sum.inr (v - 2)}
  have hsub : (Finset.univ.filter fun s : Fin N ⊕ Fin N ↦
      v = (stepToEdge s).1 ∨ v = (stepToEdge s).2) ⊆ cand := fun s hs ↦ by
    have hop : ∀ a b : Fin N, (v = (orderedPair a b).1 ∨ v = (orderedPair a b).2) →
        v = a ∨ v = b := fun a b h ↦ by dsimp only [orderedPair] at h; split_ifs at h <;> tauto
    rcases s with i | i <;> rcases hop _ _ (Finset.mem_filter.mp hs).2 with rfl | rfl <;>
      simp [cand]
  rw [Finset.sum_boole, Nat.cast_id]
  exact (Finset.card_le_card hsub).trans <| (Finset.card_insert_le _ _).trans <|
    Nat.succ_le_succ <| (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
      (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ (by simp)

private lemma sub_orderedPair_eq {N : ℕ} {R : Type*} [CommRing R] (x : Fin N → R) (a b : Fin N) :
    x (orderedPair a b).1 - x (orderedPair a b).2 =
      (if a < b then (1 : R) else -1) * (x a - x b) := by
  dsimp only [orderedPair]; split_ifs <;> ring

private lemma prod_orderedPair_add_one {N : ℕ} [NeZero N] {R : Type*} [CommRing R]
    (hN : 3 ≤ N) (x : Fin N → R) :
    (∏ i : Fin N, (x (orderedPair i (i + 1)).1 - x (orderedPair i (i + 1)).2)) =
      -(∏ i : Fin N, (x i - x (i + 1))) := by
  let last : Fin N := ⟨N - 1, by omega⟩
  have hlt : ∀ i : Fin N, (if i < i + 1 then (1 : R) else -1) = if i = last then -1 else 1 :=
    fun i ↦ by
      have := i.isLt; have hiff : i < i + 1 ↔ i ≠ last := by
        rw [Fin.lt_def, fin_add_one_val (by omega), ne_eq, Fin.ext_iff]; dsimp [last]
        split_ifs <;> omega
      by_cases hi : i = last
      · rw [ite_eq_right (by simpa [hiff] using hi), ite_eq_left hi]
      · rw [ite_eq_left (hiff.mpr hi), ite_eq_right hi]
  simp_rw [sub_orderedPair_eq, hlt, Finset.prod_mul_distrib]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last), ite_eq_left rfl,
    Finset.prod_eq_one fun i hi ↦ ite_eq_right (Finset.ne_of_mem_erase hi), mul_one, neg_one_mul]

private lemma prod_orderedPair_add_two {N : ℕ} [NeZero N] {R : Type*} [CommRing R]
    (hN : 5 ≤ N) (x : Fin N → R) :
    (∏ i : Fin N, (x (orderedPair i (i + 2)).1 - x (orderedPair i (i + 2)).2)) =
      ∏ i : Fin N, (x i - x (i + 2)) := by
  let a : Fin N := ⟨N - 2, by omega⟩; let b : Fin N := ⟨N - 1, by omega⟩
  have hab : a ≠ b := fun h ↦ by have hv := congrArg Fin.val h; dsimp [a, b] at hv; omega
  have hlt : ∀ i : Fin N,
      (if i < i + 2 then (1 : R) else -1) = if i = a ∨ i = b then -1 else 1 := fun i ↦ by
    have := i.isLt; have hiff : i < i + 2 ↔ i ≠ a ∧ i ≠ b := by
      rw [Fin.lt_def, fin_add_two_val (by omega), ne_eq, ne_eq, Fin.ext_iff, Fin.ext_iff]
      dsimp [a, b]; split_ifs <;> omega
    by_cases hi : i = a ∨ i = b
    · rw [ite_eq_right (fun h ↦ hi.elim (hiff.mp h).1 (hiff.mp h).2), ite_eq_left hi]
    · push Not at hi; rw [ite_eq_left (hiff.mpr hi), ite_eq_right (by tauto)]
  simp_rw [sub_orderedPair_eq, hlt, Finset.prod_mul_distrib]
  have hsign : (∏ i : Fin N, if i = a ∨ i = b then (-1 : R) else 1) = 1 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a), ite_eq_left (Or.inl rfl),
      ← Finset.mul_prod_erase (Finset.univ.erase a) _
        (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      ite_eq_left (Or.inr rfl), Finset.prod_eq_one fun i hi ↦ ?_]
    · ring
    · obtain ⟨hib, hia⟩ := Finset.mem_erase.mp hi
      have hia' := Finset.ne_of_mem_erase hia; exact ite_eq_right (by tauto)
  rw [hsign, one_mul]

private lemma eval_map_graphPolynomial_square_cycleGraph {N : ℕ} [NeZero N] {R : Type*}
    [CommRing R] (hN : 5 ≤ N) (x : Fin N → R) :
    MvPolynomial.eval x
        (MvPolynomial.map (Int.castRingHom R) ((cycleGraph N).square).graphPolynomial) =
      -(∏ i : Fin N, ((x i - x (i + 1)) * (x i - x (i + 2)))) := by
  classical
  rw [eval_map_graphPolynomial, prod_filter_upperEdges_eq hN, Fintype.prod_sum_type]
  dsimp only [stepToEdge]
  rw [prod_orderedPair_add_one (by omega) x, prod_orderedPair_add_two hN x, neg_mul,
    Finset.prod_mul_distrib]

private lemma fin_three_fourth_eq (a b c d : Fin 3)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : d = a := by
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  simp only [ne_eq, Fin.ext_iff] at hab hbc hac hbd hcd ⊢; omega

private lemma square_cycleGraph_period_three {N : ℕ} [NeZero N] {α : Type*} (hN : 4 ≤ N)
    (e : α ≃ Fin 3) {f : Fin N → α}
    (hadj : ∀ u v : Fin N, ((cycleGraph N).square).Adj u v → f u ≠ f v) (u : Fin N) :
    f (u + 3) = f u := by
  have h12 := fin_add_one_add_one (by omega) u; have h23 := fin_add_two_add_one hN u
  have h13 := fin_add_one_add_two hN u
  exact e.injective (fin_three_fourth_eq (e (f u)) (e (f (u + 1))) (e (f (u + 2))) (e (f (u + 3)))
    (e.injective.ne (hadj u (u + 1) (square_cycleGraph_adj_add_one (by omega) u)))
    (e.injective.ne (hadj _ _ (h12 ▸ square_cycleGraph_adj_add_one (by omega) (u + 1))))
    (e.injective.ne (hadj u (u + 2) (square_cycleGraph_adj_add_two (by omega) u)))
    (e.injective.ne (hadj _ _ (h13 ▸ square_cycleGraph_adj_add_two (by omega) (u + 1))))
    (e.injective.ne (hadj _ _ (h23 ▸ square_cycleGraph_adj_add_one (by omega) (u + 2)))))

private lemma apply_eq_mod_three_of_period_three {N : ℕ} [NeZero N] {α : Type*} (hN : 4 ≤ N)
    {f : Fin N → α} (hper : ∀ u : Fin N, f (u + 3) = f u) (i : Fin N) :
    f i = f ⟨i.val % 3, by omega⟩ := by
  have hind : ∀ (q r : ℕ) (hqr : 3 * q + r < N) (hr : r < 3),
      f ⟨3 * q + r, hqr⟩ = f ⟨r, by omega⟩ := by
    intro q; induction q with
    | zero => intro r _ _; exact congrArg f (Fin.ext (by simp))
    | succ q ih =>
      intro r hqr hr
      have hstep : (⟨3 * (q + 1) + r, hqr⟩ : Fin N) = ⟨3 * q + r, by omega⟩ + 3 := by
        apply Fin.ext; rw [fin_add_three_val hN]; dsimp only; rw [ite_eq_left (by omega)]; omega
      rw [hstep, hper, ih r (by omega) hr]
  have := i.isLt; conv_lhs => rw [show i = ⟨3 * (i.val / 3) + i.val % 3, by omega⟩ from
    Fin.ext (Nat.div_add_mod i.val 3).symm]
  exact hind (i.val / 3) (i.val % 3) (by omega) (Nat.mod_lt _ (by omega))

private instance instNoZeroDivisorsZModSeven : NoZeroDivisors (ZMod 7) where
  eq_zero_or_eq_zero_of_mul_eq_zero := by decide

private def cubeRootsZModSeven : Finset (ZMod 7) := {1, 2, 4}

private lemma cubeRootsZModSeven_pow_sum (e : Fin 6) :
    (∑ a ∈ cubeRootsZModSeven, a ^ e.val) = if e.val = 0 ∨ e.val = 3 then 3 else 0 := by
  revert e; decide

private lemma cubeRootsZModSeven_triple_prod (g : Fin 3 → cubeRootsZModSeven)
    (h01 : g 0 ≠ g 1) (h02 : g 0 ≠ g 2) (h12 : g 1 ≠ g 2) :
    (∏ c : Fin 3, (g c : ZMod 7)) = 1 ∧
      (∏ c : Fin 3, (((g c : ZMod 7) - (g (c + 1) : ZMod 7)) *
        ((g c : ZMod 7) - (g (c + 2) : ZMod 7)))) = -1 := by
  revert g h01 h02 h12; decide

private lemma cubeRootsZModSeven_goodTriples_card :
    ((Finset.univ : Finset (Fin 3 → cubeRootsZModSeven)).filter
      (fun g ↦ g 0 ≠ g 1 ∧ g 0 ≠ g 2 ∧ g 1 ≠ g 2)).card = 6 := by decide

private lemma sum_piFinset_cubeRoots_eq_coeff_mul_pow {k : ℕ} (hk : 2 ≤ k) :
    let P₇ : MvPolynomial (Fin (3 * k)) (ZMod 7) :=
      MvPolynomial.map (Int.castRingHom (ZMod 7)) ((cycleGraph (3 * k)).square).graphPolynomial
    let t₂ : Fin (3 * k) →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ ↦ 2)
    (∑ x ∈ Fintype.piFinset (fun _ : Fin (3 * k) ↦ cubeRootsZModSeven),
        (∏ i : Fin (3 * k), x i) * MvPolynomial.eval x P₇) =
      P₇.coeff t₂ * (3 : ZMod 7) ^ (3 * k) := by
  classical
  intro P₇ t₂; let _ : NeZero (3 * k) := ⟨by omega⟩
  have hexp : ∀ x : Fin (3 * k) → ZMod 7,
      (∏ i : Fin (3 * k), x i) * MvPolynomial.eval x P₇ =
        ∑ m ∈ P₇.support, P₇.coeff m * ∏ i : Fin (3 * k), x i ^ (m i + 1) := fun x ↦ by
    rw [MvPolynomial.eval_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hsupp : (∏ i ∈ m.support, x i ^ m i) = ∏ i : Fin (3 * k), x i ^ m i :=
      Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
        rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
    rw [hsupp, ← mul_assoc, mul_comm (∏ i : Fin (3 * k), x i), mul_assoc, ← Finset.prod_mul_distrib]
    exact congrArg (P₇.coeff m * ·) (Finset.prod_congr rfl fun i _ ↦ (pow_succ' (x i) (m i)).symm)
  simp_rw [hexp]; rw [Finset.sum_comm]
  have hterm : ∀ m ∈ P₇.support,
      (∑ x ∈ Fintype.piFinset (fun _ : Fin (3 * k) ↦ cubeRootsZModSeven),
          P₇.coeff m * ∏ i : Fin (3 * k), x i ^ (m i + 1)) =
        if m = t₂ then P₇.coeff t₂ * (3 : ZMod 7) ^ (3 * k) else 0 := fun m hm ↦ by
    rw [← Finset.mul_sum, Finset.sum_prod_piFinset cubeRootsZModSeven
      (fun (i : Fin (3 * k)) (a : ZMod 7) ↦ a ^ (m i + 1))]
    have hmP : m ∈ ((cycleGraph (3 * k)).square).graphPolynomial.support := by
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      exact fun h0 ↦ hm (by rw [MvPolynomial.coeff_map, h0, map_zero])
    have hpow : ∀ i : Fin (3 * k),
        (∑ a ∈ cubeRootsZModSeven, a ^ (m i + 1)) = if m i = 2 then 3 else 0 := fun i ↦ by
      have hmi : m i ≤ 4 := (MvPolynomial.le_degreeOf_of_mem_support i hmP).trans
        (degreeOf_graphPolynomial_square_cycleGraph_le (by omega) i)
      have he := cubeRootsZModSeven_pow_sum ⟨m i + 1, by omega⟩; dsimp only at he; rw [he]
      by_cases h2 : m i = 2 <;> [rw [ite_eq_left (Or.inr (by omega)), ite_eq_left h2];
        rw [ite_eq_right (by omega), ite_eq_right h2]]
    simp_rw [hpow]
    by_cases hmt : m = t₂
    · subst hmt; have ht2 : ∀ i : Fin (3 * k), t₂ i = 2 := fun _ ↦ rfl; simp [ht2]
    · rw [ite_eq_right hmt]
      obtain ⟨i₀, hi₀⟩ : ∃ i : Fin (3 * k), m i ≠ 2 := by
        by_contra! hall; exact hmt (Finsupp.ext hall)
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀), mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' P₇.support t₂]
  by_cases ht₂ : t₂ ∈ P₇.support <;> [rw [ite_eq_left ht₂];
    rw [ite_eq_right ht₂, MvPolynomial.notMem_support_iff.mp ht₂, zero_mul]]

private def finMulThreeEquiv (k : ℕ) : Fin k × Fin 3 ≃ Fin (3 * k) where
  toFun p := ⟨3 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
  invFun i := (⟨i.val / 3, by have := i.isLt; omega⟩, ⟨i.val % 3, Nat.mod_lt _ (by omega)⟩)
  left_inv p := by
    rcases p with ⟨r, c⟩; have := r.isLt; have := c.isLt
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  right_inv i := Fin.ext (by dsimp; omega)

private lemma prod_fin_three_mul_of_periodic {k : ℕ} {M : Type*} [CommMonoid M]
    (F : Fin (3 * k) → M) (G : Fin 3 → M)
    (hFG : ∀ (r : Fin k) (c : Fin 3), F (finMulThreeEquiv k (r, c)) = G c) :
    (∏ i : Fin (3 * k), F i) = (∏ c : Fin 3, G c) ^ k := by
  rw [← Equiv.prod_comp (finMulThreeEquiv k), Fintype.prod_prod_type]; simp [hFG]

private lemma eval_periodic_triple {k : ℕ} (hk : 2 ≤ k) (g : Fin 3 → cubeRootsZModSeven)
    (h01 : g 0 ≠ g 1) (h02 : g 0 ≠ g 2) (h12 : g 1 ≠ g 2) :
    let x : Fin (3 * k) → ZMod 7 := fun i ↦ (g ⟨i.val % 3, Nat.mod_lt _ (by omega)⟩ : ZMod 7)
    (∏ i : Fin (3 * k), x i) *
        MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom (ZMod 7))
          ((cycleGraph (3 * k)).square).graphPolynomial) =
      -((-1 : ZMod 7) ^ k) := by
  intro x; let _ : NeZero (3 * k) := ⟨by omega⟩
  have hmod_succ : ∀ i : Fin (3 * k), (i + 1).val % 3 = (i.val + 1) % 3 := fun i ↦ by
    have := i.isLt; rw [fin_add_one_val (by omega)]; split_ifs with hlt
    · rfl
    · rw [show i.val + 1 = 3 * k by omega, Nat.sub_self, Nat.mul_mod_right]
  have hx_add1 : ∀ i : Fin (3 * k),
      x (i + 1) = (g (⟨i.val % 3, Nat.mod_lt _ (by omega)⟩ + 1) : ZMod 7) := fun i ↦ by
    have hmod2 : (⟨i.val % 3, Nat.mod_lt _ (by omega)⟩ + 1 : Fin 3) =
        ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; rw [Fin.val_add]; change (i.val % 3 + 1 % 3) % 3 = (i.val + 1) % 3; omega
    dsimp only [x]; rw [hmod2]
    exact congrArg (fun c : Fin 3 ↦ (g c : ZMod 7)) (Fin.ext (hmod_succ i))
  have hx_add2 : ∀ i : Fin (3 * k),
      x (i + 2) = (g (⟨i.val % 3, Nat.mod_lt _ (by omega)⟩ + 2) : ZMod 7) := fun i ↦ by
    rw [← fin_add_one_add_one (by omega) i, hx_add1 (i + 1)]
    apply congrArg (fun c : Fin 3 ↦ (g c : ZMod 7)); apply Fin.ext
    rw [fin_add_one_val (N := 3) (by decide), fin_add_two_val (N := 3) (by decide)]
    dsimp only; have := hmod_succ i; split_ifs <;> omega
  obtain ⟨hprod1, hprod2⟩ := cubeRootsZModSeven_triple_prod g h01 h02 h12
  have hstep : ∀ (r : Fin k) (c : Fin 3),
      ⟨(finMulThreeEquiv k (r, c)).val % 3, Nat.mod_lt _ (by omega)⟩ = c := fun r c ↦ by
    have := c.isLt; exact Fin.ext (by dsimp [finMulThreeEquiv]; omega)
  have hpx : (∏ i : Fin (3 * k), x i) = 1 := by
    rw [prod_fin_three_mul_of_periodic x (fun c ↦ (g c : ZMod 7))
      (fun r c ↦ by dsimp only [x]; rw [hstep r c]), hprod1, one_pow]
  rw [hpx, one_mul, eval_map_graphPolynomial_square_cycleGraph (by omega) x,
    prod_fin_three_mul_of_periodic _ (fun c ↦
      ((g c : ZMod 7) - (g (c + 1) : ZMod 7)) * ((g c : ZMod 7) - (g (c + 2) : ZMod 7)))
      (fun r c ↦ by rw [hx_add1, hx_add2, hstep r c]; dsimp only [x]; rw [hstep r c]), hprod2]

/-- For `2 ≤ k`, the coefficient of the all-`2` multi-index in the graph polynomial of
`(cycleGraph (3 * k)).square` is nonzero. -/
theorem coeff_two_graphPolynomial_square_cycleGraph_three_mul_ne_zero {k : ℕ} (hk : 2 ≤ k) :
    ((cycleGraph (3 * k)).square).graphPolynomial.coeff
      (Finsupp.equivFunOnFinite.symm fun _ ↦ 2) ≠ 0 := by
  classical
  let _ : NeZero (3 * k) := ⟨by omega⟩
  let P₇ := MvPolynomial.map (Int.castRingHom (ZMod 7)) (cycleGraph (3 * k)).square.graphPolynomial
  let t₂ : Fin (3 * k) →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ ↦ 2)
  suffices h7 : P₇.coeff t₂ ≠ 0 from fun h0 ↦ h7 (by rw [MvPolynomial.coeff_map, h0, map_zero])
  let S := ∑ x ∈ Fintype.piFinset (fun _ : Fin (3 * k) ↦ cubeRootsZModSeven),
    (∏ i : Fin (3 * k), x i) * MvPolynomial.eval x P₇
  have hS_lhs : S = P₇.coeff t₂ * (3 : ZMod 7) ^ (3 * k) :=
    sum_piFinset_cubeRoots_eq_coeff_mul_pow hk
  let goodTriples := (Finset.univ : Finset (Fin 3 → cubeRootsZModSeven)).filter
    (fun g ↦ g 0 ≠ g 1 ∧ g 0 ≠ g 2 ∧ g 1 ≠ g 2)
  let extTriple (g : Fin 3 → cubeRootsZModSeven) (i : Fin (3 * k)) : ZMod 7 :=
    g ⟨i.val % 3, Nat.mod_lt _ (by omega)⟩
  let active := (Fintype.piFinset (fun _ : Fin (3 * k) ↦ cubeRootsZModSeven)).filter
    (fun x ↦ MvPolynomial.eval x P₇ ≠ 0)
  have hS_rhs : S = (6 : ZMod 7) * (-((-1 : ZMod 7) ^ k)) := by
    have hS_f : S = ∑ x ∈ active, (∏ i : Fin (3 * k), x i) * MvPolynomial.eval x P₇ := by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun x _ ↦ by
        by_cases hx0 : MvPolynomial.eval x P₇ = 0 <;> simp [hx0]
    rw [hS_f]
    have hbij : (∑ x ∈ active, (∏ i : Fin (3 * k), x i) * MvPolynomial.eval x P₇) =
        ∑ _g ∈ goodTriples, (-((-1 : ZMod 7) ^ k)) := by
      symm; refine Finset.sum_bij (fun g _ ↦ extTriple g) ?_ ?_ ?_ ?_
      · intro g hg; obtain ⟨_, h01, h02, h12⟩ := Finset.mem_filter.mp hg
        refine Finset.mem_filter.mpr
          ⟨Fintype.mem_piFinset.mpr fun i ↦ (g ⟨i.val % 3, Nat.mod_lt _ (by omega)⟩).property,
            fun heval0 ↦ ?_⟩
        have hval := eval_periodic_triple hk g h01 h02 h12
        change (∏ i : Fin (3 * k), extTriple g i) * MvPolynomial.eval (extTriple g) P₇ =
          -((-1 : ZMod 7) ^ k) at hval
        rw [heval0, mul_zero] at hval; exact neg_ne_zero.mpr (pow_ne_zero k (by decide)) hval.symm
      · intro g₁ _ g₂ _ heq; funext c; have hc := c.isLt
        have hpt := congrFun heq ⟨c.val, by omega⟩; dsimp only [extTriple] at hpt
        rw [show (⟨c.val % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = c from
          Fin.ext (Nat.mod_eq_of_lt hc)] at hpt; exact Subtype.ext hpt
      · intro x hx; obtain ⟨hxU, hne⟩ := Finset.mem_filter.mp hx
        let xU : Fin (3 * k) → cubeRootsZModSeven := fun j ↦ ⟨x j, Fintype.mem_piFinset.mp hxU j⟩
        have hadj : ∀ u v : Fin (3 * k), ((cycleGraph (3 * k)).square).Adj u v → xU u ≠ xU v :=
          fun _ _ h heq ↦ ne_of_eval_map_graphPolynomial_ne_zero hne h (congrArg Subtype.val heq)
        have h01 : (⟨0, by omega⟩ : Fin (3 * k)) + 1 = ⟨1, by omega⟩ :=
          Fin.ext (by rw [fin_add_one_val (by omega)]; dsimp; rw [ite_eq_left (by omega)])
        have h02 : (⟨0, by omega⟩ : Fin (3 * k)) + 2 = ⟨2, by omega⟩ :=
          Fin.ext (by rw [fin_add_two_val (by omega)]; dsimp; rw [ite_eq_left (by omega)])
        have h12 : (⟨1, by omega⟩ : Fin (3 * k)) + 1 = ⟨2, by omega⟩ :=
          Fin.ext (by rw [fin_add_one_val (by omega)]; dsimp; rw [ite_eq_left (by omega)])
        have hper : ∀ u : Fin (3 * k), x (u + 3) = x u := fun u ↦ congrArg Subtype.val <|
          square_cycleGraph_period_three (N := 3 * k) (by omega)
            (Fintype.equivFinOfCardEq (by decide)) hadj u
        exact ⟨fun c ↦ xU ⟨c.val, by have := c.isLt; omega⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hadj _ _ (h01 ▸ square_cycleGraph_adj_add_one (by omega) _),
            hadj _ _ (h02 ▸ square_cycleGraph_adj_add_two (by omega) _),
            hadj _ _ (h12 ▸ square_cycleGraph_adj_add_one (by omega) _)⟩,
          funext fun i ↦ (apply_eq_mod_three_of_period_three (by omega) hper i).symm⟩
      · intro g hg; obtain ⟨_, h01, h02, h12⟩ := Finset.mem_filter.mp hg
        exact (eval_periodic_triple hk g h01 h02 h12).symm
    rw [hbij, Finset.sum_const, cubeRootsZModSeven_goodTriples_card, nsmul_eq_mul, Nat.cast_ofNat]
  have hS_ne : S ≠ 0 :=
    hS_rhs ▸ mul_ne_zero (by decide) (neg_ne_zero.mpr (pow_ne_zero k (by decide)))
  exact fun hc0 ↦ hS_ne (by rw [hS_lhs, hc0, zero_mul])

/-- **Fleischner–Stiebitz cycle-square choosability theorem.** For every `k ≥ 2`, the square of the
`(3 * k)`-cycle `(cycleGraph (3 * k)).square` is `3`-choosable. -/
theorem isChoosable_three_square_cycleGraph_three_mul {k : ℕ} (hk : 2 ≤ k) :
    ((cycleGraph (3 * k)).square).IsChoosable 3 := by
  let _ : NeZero (3 * k) := ⟨by omega⟩
  let t₂ : Fin (3 * k) →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ ↦ 2)
  refine isChoosable_of_graphPolynomial_coeff_ne_zero
    (coeff_two_graphPolynomial_square_cycleGraph_three_mul_ne_zero hk) ?_
    (fun _ ↦ by change 2 < 3; decide)
  have ht2 : ∀ i : Fin (3 * k), t₂ i = 2 := fun _ ↦ rfl
  rw [show (∑ i : Fin (3 * k), t₂ i) = 2 * (3 * k) by simp [ht2, mul_comm]]
  exact totalDegree_graphPolynomial_square_cycleGraph_le (by omega)

/-- Whenever `3 ∣ n`, the cycle square `(cycleGraph n).square` is `3`-choosable. -/
theorem isChoosable_three_square_cycleGraph_of_dvd {n : ℕ} (hn : 3 ∣ n) :
    ((cycleGraph n).square).IsChoosable 3 := by
  obtain ⟨k, rfl⟩ := hn; rcases lt_or_ge k 2 with hk | hk
  · exact (((cycleGraph (3 * k)).square).isChoosable_nat_card).mono (by rw [Nat.card_fin]; omega)
  · exact isChoosable_three_square_cycleGraph_three_mul hk

end CycleSquareChoosable

/-! ### 3. Total Graph Isomorphism `(cycleGraph m).totalGraph ≃g (cycleGraph (2 * m)).square` -/

section TotalGraphCycle

private def cycleEdgeIdxAux {m : ℕ} (u v : Fin m) : Fin m :=
  if (max u v).val - (min u v).val = 1 then min u v else max u v

private def cycleEdgeIndex {m : ℕ} (e : (cycleGraph m).edgeSet) : Fin m :=
  Sym2.lift ⟨cycleEdgeIdxAux, fun u v ↦ by dsimp only [cycleEdgeIdxAux]; rw [max_comm, min_comm]⟩
    e.val

private lemma cycleEdgeIdxAux_add_one {m : ℕ} [NeZero m] (hm : 3 ≤ m) (i : Fin m) :
    cycleEdgeIdxAux i (i + 1) = i := by
  have := i.isLt; dsimp only [cycleEdgeIdxAux]
  by_cases hlt : i.val + 1 < m
  · have hle : i ≤ i + 1 := by rw [Fin.le_def, fin_add_one_val (by omega), ite_eq_left hlt]; omega
    rw [min_eq_left hle, max_eq_right hle, fin_add_one_val (by omega), ite_eq_left hlt,
      ite_eq_left (by omega)]
  · have hle : i + 1 ≤ i := by rw [Fin.le_def, fin_add_one_val (by omega), ite_eq_right hlt]; omega
    rw [min_eq_right hle, max_eq_left hle, fin_add_one_val (by omega), ite_eq_right hlt,
      ite_eq_right (by omega)]

private lemma edgeSet_eq_mk_cycleEdgeIndex {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (e : (cycleGraph m).edgeSet) :
    e = ⟨s(cycleEdgeIndex e, cycleEdgeIndex e + 1),
      (cycleGraph m).mem_edgeSet.mpr (TauCeti.cycleGraph_adj_add_one hm _)⟩ := by
  rcases e with ⟨e, he⟩; apply Subtype.ext
  induction e using Sym2.ind with | _ u v =>
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj ((mem_edgeSet _).mp he) with rfl | rfl
  · change s(u, u + 1) = s(cycleEdgeIdxAux u (u + 1), cycleEdgeIdxAux u (u + 1) + 1)
    rw [cycleEdgeIdxAux_add_one hm u]
  · simp only [cycleEdgeIndex, (Sym2.eq_swap : s(v + 1, v) = s(v, v + 1))]
    change s(v, v + 1) = s(cycleEdgeIdxAux v (v + 1), cycleEdgeIdxAux v (v + 1) + 1)
    rw [cycleEdgeIdxAux_add_one hm v]

private lemma same_parity_square_adj {m : ℕ} [NeZero m] [NeZero (2 * m)] (hm : 3 ≤ m)
    (a b : Fin m) (r : ℕ) (hr : r ≤ 1) :
    ((cycleGraph (2 * m)).square).Adj ⟨2 * a.val + r, by have := a.isLt; omega⟩
      ⟨2 * b.val + r, by have := b.isLt; omega⟩ ↔ b = a + 1 ∨ a = b + 1 := by
  have := a.isLt; have := b.isLt; rw [square_cycleGraph_adj_iff (by omega)]
  have hn1 : (⟨2 * b.val + r, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * a.val + r, by omega⟩ + 1 := by
    rw [ne_eq, Fin.ext_iff, fin_add_one_val (by omega)]; dsimp only; split_ifs <;> omega
  have hn2 : (⟨2 * a.val + r, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * b.val + r, by omega⟩ + 1 := by
    rw [ne_eq, Fin.ext_iff, fin_add_one_val (by omega)]; dsimp only; split_ifs <;> omega
  have hd : ∀ x y : Fin m, (⟨2 * y.val + r, by have := y.isLt; omega⟩ : Fin (2 * m)) =
      ⟨2 * x.val + r, by have := x.isLt; omega⟩ + 2 ↔ y = x + 1 := fun x y ↦ by
    have := x.isLt; have := y.isLt
    rw [Fin.ext_iff, Fin.ext_iff, fin_add_two_val (by omega), fin_add_one_val (by omega)]
    dsimp only; split_ifs <;> omega
  simp only [hn1, hn2, false_or, hd a b, hd b a]

private lemma even_odd_square_adj {m : ℕ} [NeZero m] [NeZero (2 * m)] (hm : 3 ≤ m)
    (a b : Fin m) :
    ((cycleGraph (2 * m)).square).Adj ⟨2 * a.val, by have := a.isLt; omega⟩
      ⟨2 * b.val + 1, by have := b.isLt; omega⟩ ↔ a = b ∨ a = b + 1 := by
  have := a.isLt; have := b.isLt; rw [square_cycleGraph_adj_iff (by omega)]
  have hn3 : (⟨2 * b.val + 1, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * a.val, by omega⟩ + 2 := by
    rw [ne_eq, Fin.ext_iff, fin_add_two_val (by omega)]; dsimp only; split_ifs <;> omega
  have hn4 : (⟨2 * a.val, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * b.val + 1, by omega⟩ + 2 := by
    rw [ne_eq, Fin.ext_iff, fin_add_two_val (by omega)]; dsimp only; split_ifs <;> omega
  have h1 : (⟨2 * b.val + 1, by omega⟩ : Fin (2 * m)) = ⟨2 * a.val, by omega⟩ + 1 ↔ a = b := by
    rw [Fin.ext_iff, Fin.ext_iff, fin_add_one_val (by omega)]; dsimp only; split_ifs <;> omega
  have h2 : (⟨2 * a.val, by omega⟩ : Fin (2 * m)) = ⟨2 * b.val + 1, by omega⟩ + 1 ↔ a = b + 1 := by
    rw [Fin.ext_iff, Fin.ext_iff, fin_add_one_val (by omega), fin_add_one_val (by omega)]
    dsimp only; split_ifs <;> omega
  simp only [hn3, hn4, or_false, h1, h2]

private def totalGraphCycleToSquare {m : ℕ} : Fin m ⊕ (cycleGraph m).edgeSet → Fin (2 * m)
  | Sum.inl v => ⟨2 * v.val, by have := v.isLt; omega⟩
  | Sum.inr e => ⟨2 * (cycleEdgeIndex e).val + 1, by have := (cycleEdgeIndex e).isLt; omega⟩

private def totalGraphCycleFromSquare {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (j : Fin (2 * m)) : Fin m ⊕ (cycleGraph m).edgeSet :=
  if j.val % 2 = 0 then Sum.inl ⟨j.val / 2, by have := j.isLt; omega⟩
  else Sum.inr ⟨s(⟨j.val / 2, by have := j.isLt; omega⟩,
      ⟨j.val / 2, by have := j.isLt; omega⟩ + 1),
    (cycleGraph m).mem_edgeSet.mpr (TauCeti.cycleGraph_adj_add_one hm _)⟩

/-- Computable graph isomorphism `(cycleGraph m).totalGraph ≃g (cycleGraph (2 * m)).square` for
`3 ≤ m`, sending each vertex `v : Fin m` to `2 * v` and each cycle edge `s(i, i + 1)` to
`2 * i + 1`. -/
def totalGraphCycleIsoSquare {m : ℕ} (hm : 3 ≤ m) :
    (cycleGraph m).totalGraph ≃g (cycleGraph (2 * m)).square where
  toFun := totalGraphCycleToSquare
  invFun j := let _ : NeZero m := ⟨by omega⟩; totalGraphCycleFromSquare hm j
  left_inv := by
    let _ : NeZero m := ⟨by omega⟩; rintro (v | e)
    · dsimp only [totalGraphCycleToSquare, totalGraphCycleFromSquare]
      rw [ite_eq_left (by omega)]; exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · dsimp only [totalGraphCycleToSquare, totalGraphCycleFromSquare]; rw [ite_eq_right (by omega)]
      have hfin : (⟨(2 * (cycleEdgeIndex e).val + 1) / 2,
          by have := (cycleEdgeIndex e).isLt; omega⟩ : Fin m) = cycleEdgeIndex e :=
        Fin.ext (by dsimp; omega)
      simp only [hfin]; exact congrArg Sum.inr (edgeSet_eq_mk_cycleEdgeIndex hm e).symm
  right_inv j := by
    let _ : NeZero m := ⟨by omega⟩; have := j.isLt
    dsimp only [totalGraphCycleFromSquare]; split_ifs with hpar
    · exact Fin.ext (by dsimp [totalGraphCycleToSquare]; omega)
    · apply Fin.ext; dsimp only [totalGraphCycleToSquare]
      have hidx : (cycleEdgeIndex ⟨s(⟨j.val / 2, by omega⟩, ⟨j.val / 2, by omega⟩ + 1),
          (cycleGraph m).mem_edgeSet.mpr (TauCeti.cycleGraph_adj_add_one hm _)⟩).val =
          j.val / 2 := congrArg Fin.val (cycleEdgeIdxAux_add_one hm ⟨j.val / 2, by omega⟩)
      rw [hidx]; omega
  map_rel_iff' := by
    let _ : NeZero m := ⟨by omega⟩; let _ : NeZero (2 * m) := ⟨by omega⟩
    rintro (a | e₁) (b | e₂)
    · change ((cycleGraph (2 * m)).square).Adj ⟨2 * a.val, _⟩ ⟨2 * b.val, _⟩ ↔
        (cycleGraph m).Adj a b
      simpa using (same_parity_square_adj hm a b 0 (by omega)).trans
        (cycleGraph_adj_iff_add_one hm a b).symm
    · change ((cycleGraph (2 * m)).square).Adj ⟨2 * a.val, _⟩
          ⟨2 * (cycleEdgeIndex e₂).val + 1, _⟩ ↔ a ∈ (e₂ : Sym2 (Fin m))
      rw [even_odd_square_adj hm a (cycleEdgeIndex e₂)]
      conv_rhs => rw [edgeSet_eq_mk_cycleEdgeIndex hm e₂]
      exact Sym2.mem_iff.symm
    · change ((cycleGraph (2 * m)).square).Adj ⟨2 * (cycleEdgeIndex e₁).val + 1, _⟩
          ⟨2 * b.val, _⟩ ↔ b ∈ (e₁ : Sym2 (Fin m))
      rw [adj_comm, even_odd_square_adj hm b (cycleEdgeIndex e₁)]
      conv_rhs => rw [edgeSet_eq_mk_cycleEdgeIndex hm e₁]
      exact Sym2.mem_iff.symm
    · change ((cycleGraph (2 * m)).square).Adj ⟨2 * (cycleEdgeIndex e₁).val + 1, _⟩
          ⟨2 * (cycleEdgeIndex e₂).val + 1, _⟩ ↔
          e₁ ≠ e₂ ∧ ∃ v, v ∈ (e₁ : Sym2 (Fin m)) ∧ v ∈ (e₂ : Sym2 (Fin m))
      have he₁ := edgeSet_eq_mk_cycleEdgeIndex hm e₁; have he₂ := edgeSet_eq_mk_cycleEdgeIndex hm e₂
      set i₁ := cycleEdgeIndex e₁; set i₂ := cycleEdgeIndex e₂
      rw [same_parity_square_adj hm i₁ i₂ 1 (by omega)]
      refine ⟨fun h ↦ h.elim (fun h21 ↦ ?_) (fun h12 ↦ ?_), fun ⟨hne, v, hv₁, hv₂⟩ ↦ ?_⟩
      · exact ⟨fun he ↦ (square_cycleGraph_adj_add_one hm i₁).ne
            ((congrArg cycleEdgeIndex he).trans h21), i₁ + 1,
          by rw [he₁]; exact Sym2.mem_iff.mpr (Or.inr rfl),
          by rw [he₂, h21]; exact Sym2.mem_iff.mpr (Or.inl rfl)⟩
      · exact ⟨fun he ↦ (square_cycleGraph_adj_add_one hm i₂).ne
            ((congrArg cycleEdgeIndex he).symm.trans h12), i₂ + 1,
          by rw [he₁, h12]; exact Sym2.mem_iff.mpr (Or.inl rfl),
          by rw [he₂]; exact Sym2.mem_iff.mpr (Or.inr rfl)⟩
      · have hne_i : i₁ ≠ i₂ := fun he ↦ hne (by rw [he₁, he₂]; simp [he])
        rw [he₁] at hv₁; rw [he₂] at hv₂
        rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hv₂ with h | h
        exacts [(hne_i h).elim, Or.inr h, Or.inl h.symm, (hne_i (add_right_cancel h)).elim]

/-- Definitional action of `SimpleGraph.totalGraphCycleIsoSquare` on vertices `Sum.inl v`. -/
lemma totalGraphCycleIsoSquare_apply_def {m : ℕ} (hm : 3 ≤ m) (v : Fin m) :
    totalGraphCycleIsoSquare hm (Sum.inl v) = ⟨2 * v.val, by have := v.isLt; omega⟩ := by rfl

@[simp, grind =]
theorem totalGraphCycleIsoSquare_apply_inl {m : ℕ} (hm : 3 ≤ m) (v : Fin m) :
    totalGraphCycleIsoSquare hm (Sum.inl v) = ⟨2 * v.val, by have := v.isLt; omega⟩ := by rfl

/-- Definitional action of `(totalGraphCycleIsoSquare hm).symm` on even indices in `Fin (2 * m)`. -/
lemma totalGraphCycleIsoSquare_symm_apply_of_mod_two_eq_zero {m : ℕ} (hm : 3 ≤ m)
    {j : Fin (2 * m)} (hj : j.val % 2 = 0) :
    (totalGraphCycleIsoSquare hm).symm j = Sum.inl ⟨j.val / 2, by have := j.isLt; omega⟩ := by
  change @totalGraphCycleFromSquare m ⟨by omega⟩ hm j = _
  dsimp only [totalGraphCycleFromSquare]; rw [ite_eq_left hj]

/-- For every `k ≥ 1`, the total graph of `cycleGraph (3 * k)` is `3`-choosable. -/
theorem isChoosable_three_totalGraph_cycleGraph_three_mul {k : ℕ} (hk : 1 ≤ k) :
    ((cycleGraph (3 * k)).totalGraph).IsChoosable 3 := by
  rw [(totalGraphCycleIsoSquare (m := 3 * k) (by omega)).isChoosable_iff,
    show 2 * (3 * k) = 3 * (2 * k) by omega]
  exact isChoosable_three_square_cycleGraph_three_mul (by omega)

/-- For every `k ≥ 1`, the list chromatic number (total choice number) of
`(cycleGraph (3 * k)).totalGraph` equals `3`. -/
theorem listChromaticNumber_totalGraph_cycleGraph_three_mul {k : ℕ} (hk : 1 ≤ k) :
    ((cycleGraph (3 * k)).totalGraph).listChromaticNumber = 3 := by
  apply le_antisymm
  · exact (((cycleGraph (3 * k)).totalGraph).listChromaticNumber_le_iff 3).mpr
      (isChoosable_three_totalGraph_cycleGraph_three_mul hk)
  · obtain ⟨n, hn⟩ : ∃ n, 3 * k = n + 3 := ⟨3 * k - 3, by omega⟩
    rw [hn]
    have hdeg : (cycleGraph (n + 3)).degree (0 : Fin (n + 3)) = 2 := cycleGraph_degree_three_le
    have hle := (cycleGraph (n + 3)).degree_add_one_le_of_colorable_totalGraph 0
      (cycleGraph (n + 3)).totalGraph.isChoosable_listChromaticNumber.colorable
    omega

end TotalGraphCycle

/-! ### 4. Divisibility Dichotomy and Sharpness Witnesses (`3 ∤ m`) -/

section SharpnessWitnesses

/-- If `3 ≤ n` and `(cycleGraph n).square` is `3`-colorable, then `3 ∣ n` (every `3`-coloring of
`(cycleGraph n).square` has period `3`). -/
theorem dvd_three_of_colorable_three_square_cycleGraph {n : ℕ} (hn : 3 ≤ n)
    (hc : ((cycleGraph n).square).Colorable 3) : 3 ∣ n := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · exact dvd_refl 3
  · let _ : NeZero n := ⟨by omega⟩; obtain ⟨c⟩ := hc
    have hper : ∀ u : Fin n, c (u + 3) = c u :=
      square_cycleGraph_period_three (by omega) (Equiv.refl (Fin 3)) (fun _ _ hadj ↦ c.valid hadj)
    by_contra hndvd; let u₀ : Fin n := ⟨3 * (n / 3), by omega⟩
    have hu₀_eq : c u₀ = c ⟨0, by omega⟩ := by
      simpa [u₀] using apply_eq_mod_three_of_period_three (by omega) hper u₀
    rcases (by omega : n % 3 = 1 ∨ n % 3 = 2) with h1 | h2
    · have h0 : u₀ + 1 = ⟨0, by omega⟩ := Fin.ext (by
        rw [fin_add_one_val (by omega)]; dsimp only [u₀]; rw [ite_eq_right (by omega)]; omega)
      exact c.valid (h0 ▸ square_cycleGraph_adj_add_one (by omega) u₀) hu₀_eq
    · have h0 : u₀ + 2 = ⟨0, by omega⟩ := Fin.ext (by
        rw [fin_add_two_val (by omega)]; dsimp only [u₀]; rw [ite_eq_right (by omega)]; omega)
      exact c.valid (h0 ▸ square_cycleGraph_adj_add_two (by omega) u₀) hu₀_eq

/-- For `3 ≤ n`, `(cycleGraph n).square` is `3`-colorable if and only if `3 ∣ n`. -/
theorem colorable_three_square_cycleGraph_iff {n : ℕ} (hn : 3 ≤ n) :
    ((cycleGraph n).square).Colorable 3 ↔ 3 ∣ n :=
  ⟨dvd_three_of_colorable_three_square_cycleGraph hn,
    fun hdvd ↦ (isChoosable_three_square_cycleGraph_of_dvd hdvd).colorable⟩

/-- For `3 ≤ n`, `(cycleGraph n).square` is `3`-choosable if and only if `3 ∣ n`. -/
theorem isChoosable_three_square_cycleGraph_iff {n : ℕ} (hn : 3 ≤ n) :
    ((cycleGraph n).square).IsChoosable 3 ↔ 3 ∣ n :=
  ⟨fun h ↦ dvd_three_of_colorable_three_square_cycleGraph hn h.colorable,
    isChoosable_three_square_cycleGraph_of_dvd⟩

/-- For `3 ≤ m`, `(cycleGraph m).totalGraph` is `3`-colorable if and only if `3 ∣ m`. -/
theorem colorable_three_totalGraph_cycleGraph_iff {m : ℕ} (hm : 3 ≤ m) :
    ((cycleGraph m).totalGraph).Colorable 3 ↔ 3 ∣ m := by
  refine ⟨fun hc ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸
    (isChoosable_three_totalGraph_cycleGraph_three_mul (by omega)).colorable⟩
  have hdvd2 := dvd_three_of_colorable_three_square_cycleGraph (by omega)
    (hc.of_hom (totalGraphCycleIsoSquare hm).symm.toHom)
  omega

/-- For `3 ≤ m`, `(cycleGraph m).totalGraph` is `3`-choosable if and only if `3 ∣ m`. -/
theorem isChoosable_three_totalGraph_cycleGraph_iff {m : ℕ} (hm : 3 ≤ m) :
    ((cycleGraph m).totalGraph).IsChoosable 3 ↔ 3 ∣ m :=
  ⟨fun h ↦ (colorable_three_totalGraph_cycleGraph_iff hm).mp h.colorable,
    fun ⟨_, hk⟩ ↦ hk ▸ isChoosable_three_totalGraph_cycleGraph_three_mul (by omega)⟩

/-- Sharpness witness (`3 ∤ 8`): `(cycleGraph 8).square` is not `3`-colorable. -/
theorem not_colorable_three_square_cycleGraph_eight : ¬ ((cycleGraph 8).square).Colorable 3 := by
  rw [colorable_three_square_cycleGraph_iff (by decide)]; decide

/-- Sharpness witness (`3 ∤ 8`): `(cycleGraph 8).square` is not `3`-choosable. -/
theorem not_isChoosable_three_square_cycleGraph_eight : ¬ ((cycleGraph 8).square).IsChoosable 3 :=
  fun h ↦ not_colorable_three_square_cycleGraph_eight h.colorable

/-- Sharpness witness (`3 ∤ 4`): `(cycleGraph 4).totalGraph` is not `3`-colorable. -/
theorem not_colorable_three_totalGraph_cycleGraph_four :
    ¬ ((cycleGraph 4).totalGraph).Colorable 3 := by
  rw [colorable_three_totalGraph_cycleGraph_iff (by decide)]; decide

/-- Sharpness witness (`3 ∤ 4`): `(cycleGraph 4).totalGraph` is not `3`-choosable. -/
theorem not_isChoosable_three_totalGraph_cycleGraph_four :
    ¬ ((cycleGraph 4).totalGraph).IsChoosable 3 :=
  fun h ↦ not_colorable_three_totalGraph_cycleGraph_four h.colorable

end SharpnessWitnesses
end SimpleGraph
