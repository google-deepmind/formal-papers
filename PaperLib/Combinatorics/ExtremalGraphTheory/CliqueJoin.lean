module

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import TauCeti.Combinatorics.SimpleGraph.Sum

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Ring

/-!
# Clique Unions, Complete Joins, and Extremal Edge Bounds

This module develops disjoint unions of cliques $\bigsqcup_{i \in \iota} K_{n_i}$, their complete
joins $K_s \vee \bigsqcup_{i \in \iota} K_{n_i}$ with a complete graph $K_s$, and the canonical
extremal family $K_s \vee (K_a \sqcup b K_p)$ on `SimpleGraph`, building on `SimpleGraph.join` from
`PaperLib.Combinatorics.StructuralDecomposition.Modular` and `SimpleGraph.sum` (`⊕g`) from
`TauCeti.Combinatorics.SimpleGraph.Sum`.

We compute exact vertex counts, vertex degrees, edge counts via the handshaking identity,
connectedness, minimum degrees, and the canonical graph isomorphism identifying a clique-union join
with a single oversized component and all remaining components of uniform size $p$ with
`SimpleGraph.extremalJoinClique`. We then prove the Zheng–Li–Luo–Wang convexity inequality for
sums of binomial coefficients $\sum_{i=1}^t \binom{n_i}{2}$ subject to a fixed sum and uniform
lower bound $n_i \ge p$, together with its strict inequality and equality characterization under
monotone ordering, and deduce the corresponding extremal edge-count comparison between
`SimpleGraph.joinCliqueUnion` and `SimpleGraph.extremalJoinClique`.

## Main declarations

- `SimpleGraph.cliqueUnion`, `SimpleGraph.cliqueUnion_def`,
  `SimpleGraph.instDecidableRelCliqueUnionAdj`, `SimpleGraph.cliqueUnion_adj`,
  `SimpleGraph.cliqueUnion_adj_mk_self`, `SimpleGraph.not_cliqueUnion_adj_mk_of_ne`:
  disjoint union of cliques $\bigsqcup_{i \in \iota} K_{n_i}$ on `Σ i : ι, Fin (ns i)`.
- `SimpleGraph.joinCliqueUnion`, `SimpleGraph.joinCliqueUnion_def`,
  `SimpleGraph.instDecidableRelJoinCliqueUnionAdj`, `SimpleGraph.joinCliqueUnion_adj_inl`,
  `SimpleGraph.joinCliqueUnion_adj_inr`, `SimpleGraph.joinCliqueUnion_adj_inl_inr`,
  `SimpleGraph.joinCliqueUnion_adj_inr_inl`:
  complete join $K_s \vee \bigsqcup_{i \in \iota} K_{n_i}$.
- `SimpleGraph.extremalJoinClique`, `SimpleGraph.extremalJoinClique_def`,
  `SimpleGraph.instDecidableRelExtremalJoinCliqueAdj`,
  `SimpleGraph.extremalJoinClique_adj_inl`, `SimpleGraph.extremalJoinClique_adj_inl_inr`,
  `SimpleGraph.extremalJoinClique_adj_inr_inl`,
  `SimpleGraph.extremalJoinClique_adj_inr_inl_inr_inl`,
  `SimpleGraph.extremalJoinClique_adj_inr_inr_inr_inr`,
  `SimpleGraph.not_extremalJoinClique_adj_inr_inl_inr_inr`,
  `SimpleGraph.not_extremalJoinClique_adj_inr_inr_inr_inl`:
  the extremal clique-join family $K_s \vee (K_a \sqcup b K_p)$.
- `SimpleGraph.card_cliqueUnion_verts`, `SimpleGraph.card_joinCliqueUnion_verts`,
  `SimpleGraph.card_extremalJoinClique_verts`: exact vertex cardinalities.
- `SimpleGraph.degree_join_inl`, `SimpleGraph.degree_join_inr`,
  `SimpleGraph.degree_cliqueUnion`,
  `SimpleGraph.degree_joinCliqueUnion_inl`, `SimpleGraph.degree_joinCliqueUnion_inr`,
  `SimpleGraph.degree_extremalJoinClique_inl`, `SimpleGraph.degree_extremalJoinClique_inr_inl`,
  `SimpleGraph.degree_extremalJoinClique_inr_inr`: exact vertex degree formulas.
- `SimpleGraph.card_edgeFinset_join`, `SimpleGraph.card_edgeFinset_sum`,
  `SimpleGraph.card_edgeFinset_cliqueUnion`, `SimpleGraph.card_edgeFinset_joinCliqueUnion`,
  `SimpleGraph.card_edgeFinset_extremalJoinClique`,
  `SimpleGraph.card_edgeFinset_extremalJoinClique_eq_add_choose`,
  `SimpleGraph.card_edgeFinset_extremalJoinClique_one`: exact edge-count formulas.
- `SimpleGraph.connected_join_of_left`, `SimpleGraph.connected_joinCliqueUnion`,
  `SimpleGraph.connected_extremalJoinClique`,
  `SimpleGraph.sub_le_ns_of_le_degree_joinCliqueUnion`,
  `SimpleGraph.minDegree_extremalJoinClique`,
  `SimpleGraph.joinCliqueUnionIsoExtremalJoinClique`:
  connectedness, minimum-degree lower bounds and exact minimum degree, and canonical isomorphism.
- `SimpleGraph.sum_choose_two_le_choose_sub_add`,
  `SimpleGraph.sum_choose_two_lt_choose_sub_add_of_antitone`,
  `SimpleGraph.sum_choose_two_eq_choose_sub_add_iff_of_antitone`,
  `SimpleGraph.card_edgeFinset_joinCliqueUnion_le_extremalJoinClique`,
  `SimpleGraph.card_edgeFinset_joinCliqueUnion_lt_extremalJoinClique`,
  `SimpleGraph.card_edgeFinset_joinCliqueUnion_eq_extremalJoinClique_iff`:
  the Zheng–Li–Luo–Wang extremal edge inequality, strictness, and equality characterization.
- `SimpleGraph.extremalJoinClique_witness`, `SimpleGraph.joinCliqueUnion_strict_edge_witness`,
  `SimpleGraph.joinCliqueUnion_eq_extremalJoinClique_witness`:
  concrete nontriviality and sharpness witnesses.

## References

* Tingyan Ma, Ligong Wang, *Distance spectral conditions for $ID$-factor-critical and fractional
  $[a, b]$-factor of graphs*, arXiv:2310.19259 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### Clique unions and joins with complete graphs -/

section Definitions

/-- The disjoint union of cliques $\bigsqcup_{i \in \iota} K_{n_i}$ on `Σ i : ι, Fin (ns i)`.
Two vertices are adjacent if and only if they are distinct and lie in the same fiber. -/
def cliqueUnion {ι : Type*} (ns : ι → ℕ) : SimpleGraph (Σ i : ι, Fin (ns i)) where
  Adj u v := u ≠ v ∧ u.1 = v.1
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional unfolding of adjacency in `SimpleGraph.cliqueUnion`. -/
theorem cliqueUnion_def {ι : Type*} (ns : ι → ℕ) :
    (cliqueUnion ns).Adj = fun u v ↦ u ≠ v ∧ u.1 = v.1 := rfl

/-- Decidability of adjacency in `SimpleGraph.cliqueUnion` when the index type has decidable
equality. -/
instance instDecidableRelCliqueUnionAdj {ι : Type*} [DecidableEq ι] (ns : ι → ℕ) :
    DecidableRel (cliqueUnion ns).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ u.1 = v.1))

@[simp, grind =]
theorem cliqueUnion_adj {ι : Type*} {ns : ι → ℕ} {u v : Σ i : ι, Fin (ns i)} :
    (cliqueUnion ns).Adj u v ↔ u ≠ v ∧ u.1 = v.1 := Iff.rfl

/-- Two vertices in the same fiber of `SimpleGraph.cliqueUnion` are adjacent if and only if their
within-fiber indices differ. -/
theorem cliqueUnion_adj_mk_self {ι : Type*} {ns : ι → ℕ} {i : ι} {x y : Fin (ns i)} :
    (cliqueUnion ns).Adj ⟨i, x⟩ ⟨i, y⟩ ↔ x ≠ y := by
  simp [cliqueUnion_adj]

/-- Vertices in distinct fibers of `SimpleGraph.cliqueUnion` are never adjacent. -/
theorem not_cliqueUnion_adj_mk_of_ne {ι : Type*} {ns : ι → ℕ} {i j : ι}
    (hij : i ≠ j) (x : Fin (ns i)) (y : Fin (ns j)) :
    ¬ (cliqueUnion ns).Adj ⟨i, x⟩ ⟨j, y⟩ :=
  fun h ↦ hij h.2

/-- The complete join $K_s \vee \bigsqcup_{i \in \iota} K_{n_i}$ of the complete graph on `Fin s`
with the disjoint clique union `SimpleGraph.cliqueUnion ns`. -/
def joinCliqueUnion {ι : Type*} (s : ℕ) (ns : ι → ℕ) :
    SimpleGraph (Fin s ⊕ Σ i : ι, Fin (ns i)) :=
  (⊤ : SimpleGraph (Fin s)).join (cliqueUnion ns)

/-- Definitional unfolding of `SimpleGraph.joinCliqueUnion`. -/
theorem joinCliqueUnion_def {ι : Type*} (s : ℕ) (ns : ι → ℕ) :
    joinCliqueUnion s ns = (⊤ : SimpleGraph (Fin s)).join (cliqueUnion ns) := rfl

/-- Decidability of adjacency in `SimpleGraph.joinCliqueUnion`. -/
instance instDecidableRelJoinCliqueUnionAdj {ι : Type*} [DecidableEq ι] (s : ℕ) (ns : ι → ℕ) :
    DecidableRel (joinCliqueUnion s ns).Adj :=
  instDecidableRelJoinAdj (⊤ : SimpleGraph (Fin s)) (cliqueUnion ns)

@[simp, grind =]
theorem joinCliqueUnion_adj_inl {ι : Type*} {s : ℕ} {ns : ι → ℕ} {u v : Fin s} :
    (joinCliqueUnion s ns).Adj (.inl u) (.inl v) ↔ u ≠ v := Iff.rfl

@[simp, grind =]
theorem joinCliqueUnion_adj_inr {ι : Type*} {s : ℕ} {ns : ι → ℕ}
    {u v : Σ i : ι, Fin (ns i)} :
    (joinCliqueUnion s ns).Adj (.inr u) (.inr v) ↔ u ≠ v ∧ u.1 = v.1 := Iff.rfl

@[simp, grind .]
theorem joinCliqueUnion_adj_inl_inr {ι : Type*} {s : ℕ} {ns : ι → ℕ}
    (u : Fin s) (v : Σ i : ι, Fin (ns i)) :
    (joinCliqueUnion s ns).Adj (.inl u) (.inr v) := trivial

@[simp, grind .]
theorem joinCliqueUnion_adj_inr_inl {ι : Type*} {s : ℕ} {ns : ι → ℕ}
    (v : Σ i : ι, Fin (ns i)) (u : Fin s) :
    (joinCliqueUnion s ns).Adj (.inr v) (.inl u) := trivial

/-- The extremal clique-join graph $K_s \vee (K_a \sqcup b K_p)$ on
`Fin s ⊕ (Fin a ⊕ Σ _ : Fin b, Fin p)`, obtained by joining $K_s$ to the disjoint union of a
clique $K_a$ and $b$ pairwise disjoint copies of $K_p$. -/
def extremalJoinClique (s a b p : ℕ) :
    SimpleGraph (Fin s ⊕ (Fin a ⊕ Σ _ : Fin b, Fin p)) :=
  (⊤ : SimpleGraph (Fin s)).join
    ((⊤ : SimpleGraph (Fin a)) ⊕g cliqueUnion (fun _ : Fin b ↦ p))

/-- Definitional unfolding of `SimpleGraph.extremalJoinClique`. -/
theorem extremalJoinClique_def (s a b p : ℕ) :
    extremalJoinClique s a b p =
      (⊤ : SimpleGraph (Fin s)).join
        ((⊤ : SimpleGraph (Fin a)) ⊕g cliqueUnion (fun _ : Fin b ↦ p)) := rfl

/-- Decidability of adjacency in `SimpleGraph.extremalJoinClique`. -/
instance instDecidableRelExtremalJoinCliqueAdj (s a b p : ℕ) :
    DecidableRel (extremalJoinClique s a b p).Adj :=
  instDecidableRelJoinAdj (⊤ : SimpleGraph (Fin s))
    ((⊤ : SimpleGraph (Fin a)) ⊕g cliqueUnion (fun _ : Fin b ↦ p))

@[simp, grind =]
theorem extremalJoinClique_adj_inl {s a b p : ℕ} {u v : Fin s} :
    (extremalJoinClique s a b p).Adj (.inl u) (.inl v) ↔ u ≠ v := Iff.rfl

@[simp, grind .]
theorem extremalJoinClique_adj_inl_inr {s a b p : ℕ}
    (u : Fin s) (v : Fin a ⊕ Σ _ : Fin b, Fin p) :
    (extremalJoinClique s a b p).Adj (.inl u) (.inr v) := trivial

@[simp, grind .]
theorem extremalJoinClique_adj_inr_inl {s a b p : ℕ}
    (v : Fin a ⊕ Σ _ : Fin b, Fin p) (u : Fin s) :
    (extremalJoinClique s a b p).Adj (.inr v) (.inl u) := trivial

@[simp, grind =]
theorem extremalJoinClique_adj_inr_inl_inr_inl {s a b p : ℕ} {u v : Fin a} :
    (extremalJoinClique s a b p).Adj (.inr (.inl u)) (.inr (.inl v)) ↔ u ≠ v := by
  simp [extremalJoinClique_def]

@[simp, grind =]
theorem extremalJoinClique_adj_inr_inr_inr_inr {s a b p : ℕ}
    {u v : Σ _ : Fin b, Fin p} :
    (extremalJoinClique s a b p).Adj (.inr (.inr u)) (.inr (.inr v)) ↔
      u ≠ v ∧ u.1 = v.1 := by
  simp [extremalJoinClique_def]

@[simp]
theorem not_extremalJoinClique_adj_inr_inl_inr_inr {s a b p : ℕ}
    (u : Fin a) (v : Σ _ : Fin b, Fin p) :
    ¬ (extremalJoinClique s a b p).Adj (.inr (.inl u)) (.inr (.inr v)) := by
  simp [extremalJoinClique_def]

@[simp]
theorem not_extremalJoinClique_adj_inr_inr_inr_inl {s a b p : ℕ}
    (u : Σ _ : Fin b, Fin p) (v : Fin a) :
    ¬ (extremalJoinClique s a b p).Adj (.inr (.inr u)) (.inr (.inl v)) := by
  simp [extremalJoinClique_def]

end Definitions

/-! ### Vertex cardinalities and vertex degrees -/

section CardinalitiesAndDegrees

/-- The number of vertices in `SimpleGraph.cliqueUnion ns` is $\sum_{i \in \iota} n_i$. -/
theorem card_cliqueUnion_verts {ι : Type*} [Fintype ι] (ns : ι → ℕ) :
    Fintype.card (Σ i : ι, Fin (ns i)) = ∑ i : ι, ns i := by
  simp [Fintype.card_sigma]

/-- The number of vertices in `SimpleGraph.joinCliqueUnion s ns` is $s + \sum_{i \in \iota} n_i$. -/
theorem card_joinCliqueUnion_verts {ι : Type*} [Fintype ι] (s : ℕ) (ns : ι → ℕ) :
    Fintype.card (Fin s ⊕ Σ i : ι, Fin (ns i)) = s + ∑ i : ι, ns i := by
  simp [Fintype.card_sum, Fintype.card_sigma]

/-- The number of vertices in `SimpleGraph.extremalJoinClique s a b p` is $s + a + bp$. -/
theorem card_extremalJoinClique_verts (s a b p : ℕ) :
    Fintype.card (Fin s ⊕ (Fin a ⊕ Σ _ : Fin b, Fin p)) = s + a + b * p := by
  simp [Fintype.card_sum, Fintype.card_sigma, add_assoc]

/-- The degree of a left vertex `Sum.inl u` in a complete join `G.join H` is
`G.degree u + Fintype.card W`. -/
theorem degree_join_inl {V W : Type*} [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (u : V)
    [Fintype ((G.join H).neighborSet (.inl u))] [Fintype (G.neighborSet u)] :
    (G.join H).degree (.inl u) = G.degree u + Fintype.card W := by
  have hnb : (G.join H).neighborFinset (.inl u) = (G.neighborFinset u).disjSum Finset.univ := by
    ext (v | w) <;> simp
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_disjSum, card_neighborFinset_eq_degree,
    Finset.card_univ]

/-- The degree of a right vertex `Sum.inr w` in a complete join `G.join H` is
`H.degree w + Fintype.card V`. -/
theorem degree_join_inr {V W : Type*} [Fintype V]
    {G : SimpleGraph V} {H : SimpleGraph W} (w : W)
    [Fintype ((G.join H).neighborSet (.inr w))] [Fintype (H.neighborSet w)] :
    (G.join H).degree (.inr w) = H.degree w + Fintype.card V := by
  have hnb : (G.join H).neighborFinset (.inr w) = Finset.univ.disjSum (H.neighborFinset w) := by
    ext (v | w') <;> simp
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_disjSum, card_neighborFinset_eq_degree,
    Finset.card_univ, add_comm]

private lemma degree_top_fin {m : ℕ} (u : Fin m) : (⊤ : SimpleGraph (Fin m)).degree u = m - 1 := by
  simp [← card_neighborFinset_eq_degree, neighborFinset_top, Finset.card_compl]

/-- Every vertex `u` in `SimpleGraph.cliqueUnion ns` has degree `ns u.1 - 1`. -/
theorem degree_cliqueUnion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ns : ι → ℕ) (u : Σ i : ι, Fin (ns i)) :
    (cliqueUnion ns).degree u = ns u.1 - 1 := by
  rcases u with ⟨i, x⟩
  let emb : Fin (ns i) ↪ Σ j : ι, Fin (ns j) :=
    ⟨fun y ↦ ⟨i, y⟩, fun _ _ h ↦ by simpa using h⟩
  have hnb : (cliqueUnion ns).neighborFinset ⟨i, x⟩ = (Finset.univ.erase x).map emb := by
    ext ⟨j, y⟩
    simp only [mem_neighborFinset, cliqueUnion_adj, Finset.mem_map, Finset.mem_erase,
      Finset.mem_univ, and_true, emb]
    constructor
    · rintro ⟨hne, rfl⟩
      exact ⟨y, fun h ↦ hne (congrArg (Sigma.mk i) h.symm), rfl⟩
    · rintro ⟨z, hz, hEq⟩
      rcases Sigma.mk.inj_iff.mp hEq with ⟨rfl, hz'⟩
      have hzy : z = y := eq_of_heq hz'
      exact ⟨fun h ↦ hz (by simpa [hzy] using h.symm), rfl⟩
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_map,
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]

/-- Every vertex in the join clique `Fin s` of `SimpleGraph.joinCliqueUnion s ns` has degree
`s + (∑ i, ns i) - 1`. -/
theorem degree_joinCliqueUnion_inl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℕ) (ns : ι → ℕ) (u : Fin s) :
    (joinCliqueUnion s ns).degree (.inl u) = s + (∑ i : ι, ns i) - 1 := by
  have hs : 1 ≤ s := Fin.pos u
  have hdeg : (joinCliqueUnion s ns).degree (.inl u) =
      (⊤ : SimpleGraph (Fin s)).degree u + Fintype.card (Σ i : ι, Fin (ns i)) :=
    degree_join_inl (G := (⊤ : SimpleGraph (Fin s))) (H := cliqueUnion ns) u
  rw [hdeg, degree_top_fin, card_cliqueUnion_verts]
  omega

/-- Every vertex `u` in the clique-union side of `SimpleGraph.joinCliqueUnion s ns` has degree
`s + ns u.1 - 1`. -/
theorem degree_joinCliqueUnion_inr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℕ) (ns : ι → ℕ) (u : Σ i : ι, Fin (ns i)) :
    (joinCliqueUnion s ns).degree (.inr u) = s + ns u.1 - 1 := by
  have hpos : 1 ≤ ns u.1 := Fin.pos u.2
  have hdeg : (joinCliqueUnion s ns).degree (.inr u) =
      (cliqueUnion ns).degree u + Fintype.card (Fin s) :=
    degree_join_inr (G := (⊤ : SimpleGraph (Fin s))) (H := cliqueUnion ns) u
  rw [hdeg, degree_cliqueUnion, Fintype.card_fin]
  omega

/-- Every vertex in the join clique `Fin s` of `SimpleGraph.extremalJoinClique s a b p` has degree
`s + a + b * p - 1`. -/
theorem degree_extremalJoinClique_inl (s a b p : ℕ) (u : Fin s) :
    (extremalJoinClique s a b p).degree (.inl u) = s + a + b * p - 1 := by
  have hs : 1 ≤ s := Fin.pos u
  have hdeg : (extremalJoinClique s a b p).degree (.inl u) =
      (⊤ : SimpleGraph (Fin s)).degree u + Fintype.card (Fin a ⊕ Σ _ : Fin b, Fin p) :=
    degree_join_inl (G := (⊤ : SimpleGraph (Fin s)))
      (H := (⊤ : SimpleGraph (Fin a)) ⊕g cliqueUnion (fun _ : Fin b ↦ p)) u
  rw [hdeg, degree_top_fin]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]
  omega

/-- Every vertex in the $K_a$ component of `SimpleGraph.extremalJoinClique s a b p` has degree
`s + a - 1`. -/
theorem degree_extremalJoinClique_inr_inl (s a b p : ℕ) (u : Fin a) :
    (extremalJoinClique s a b p).degree (.inr (.inl u)) = s + a - 1 := by
  have ha : 1 ≤ a := Fin.pos u
  have hdeg : (extremalJoinClique s a b p).degree (.inr (.inl u)) =
      ((⊤ : SimpleGraph (Fin a)) ⊕g cliqueUnion (fun _ : Fin b ↦ p)).degree (.inl u) +
        Fintype.card (Fin s) :=
    degree_join_inr (G := (⊤ : SimpleGraph (Fin s)))
      (H := (⊤ : SimpleGraph (Fin a)) ⊕g cliqueUnion (fun _ : Fin b ↦ p)) (.inl u)
  rw [hdeg, degree_sum_inl, degree_top_fin, Fintype.card_fin]
  omega

/-- Every vertex in the $b K_p$ part of `SimpleGraph.extremalJoinClique s a b p` has degree
`s + p - 1`. -/
theorem degree_extremalJoinClique_inr_inr (s a b p : ℕ) (u : Σ _ : Fin b, Fin p) :
    (extremalJoinClique s a b p).degree (.inr (.inr u)) = s + p - 1 := by
  have hp : 1 ≤ p := Fin.pos u.2
  have hdeg : (extremalJoinClique s a b p).degree (.inr (.inr u)) =
      ((⊤ : SimpleGraph (Fin a)) ⊕g cliqueUnion (fun _ : Fin b ↦ p)).degree (.inr u) +
        Fintype.card (Fin s) :=
    degree_join_inr (G := (⊤ : SimpleGraph (Fin s)))
      (H := (⊤ : SimpleGraph (Fin a)) ⊕g cliqueUnion (fun _ : Fin b ↦ p)) (.inr u)
  rw [hdeg, degree_sum_inr, degree_cliqueUnion, Fintype.card_fin]
  omega

end CardinalitiesAndDegrees

/-! ### Edge counts -/

section EdgeCounts

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd

private lemma choose_two_add (x y : ℕ) :
    (x + y).choose 2 = x.choose 2 + x * y + y.choose 2 := by
  have h : 2 * (x + y).choose 2 = 2 * (x.choose 2 + x * y + y.choose 2) := by
    rw [two_mul_choose_two, mul_add, mul_add, two_mul_choose_two, two_mul_choose_two]
    cases x with
    | zero => simp
    | succ x =>
      cases y with
      | zero => simp
      | succ y =>
        simp only [Nat.add_succ_sub_one, Nat.succ_sub_one]
        ring
  omega

/-- The edge count of a complete join `G.join H` is the sum of the edge counts of `G` and `H`
plus the number of cross edges `Fintype.card V * Fintype.card W`. -/
theorem card_edgeFinset_join {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (G.join H).edgeFinset.card =
      G.edgeFinset.card + H.edgeFinset.card + Fintype.card V * Fintype.card W := by
  have h2 : 2 * (G.join H).edgeFinset.card =
      2 * (G.edgeFinset.card + H.edgeFinset.card + Fintype.card V * Fintype.card W) := by
    rw [← sum_degrees_eq_twice_card_edges, Fintype.sum_sum_type]
    simp_rw [degree_join_inl, degree_join_inr, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, sum_degrees_eq_twice_card_edges]
    ring
  omega

/-- The edge count of a disjoint sum `G ⊕g H` is the sum of the edge counts of `G` and `H`. -/
theorem card_edgeFinset_sum {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (G ⊕g H).edgeFinset.card = G.edgeFinset.card + H.edgeFinset.card := by
  have h2 : 2 * (G ⊕g H).edgeFinset.card = 2 * (G.edgeFinset.card + H.edgeFinset.card) := by
    rw [← sum_degrees_eq_twice_card_edges, Fintype.sum_sum_type]
    simp_rw [degree_sum_inl, degree_sum_inr, sum_degrees_eq_twice_card_edges]
    ring
  omega

/-- The edge count of `SimpleGraph.cliqueUnion ns` is $\sum_{i \in \iota} \binom{n_i}{2}$. -/
theorem card_edgeFinset_cliqueUnion {ι : Type*} [Fintype ι] [DecidableEq ι] (ns : ι → ℕ) :
    (cliqueUnion ns).edgeFinset.card = ∑ i : ι, (ns i).choose 2 := by
  have h2 : 2 * (cliqueUnion ns).edgeFinset.card = 2 * ∑ i : ι, (ns i).choose 2 := by
    rw [← sum_degrees_eq_twice_card_edges, Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [degree_cliqueUnion, two_mul_choose_two]
  omega

/-- The edge count of `SimpleGraph.joinCliqueUnion s ns` is
$\binom{s}{2} + s \sum_{i \in \iota} n_i + \sum_{i \in \iota} \binom{n_i}{2}$. -/
theorem card_edgeFinset_joinCliqueUnion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℕ) (ns : ι → ℕ) :
    (joinCliqueUnion s ns).edgeFinset.card =
      s.choose 2 + s * (∑ i : ι, ns i) + ∑ i : ι, (ns i).choose 2 := by
  have hcard : (joinCliqueUnion s ns).edgeFinset.card =
      (⊤ : SimpleGraph (Fin s)).edgeFinset.card + (cliqueUnion ns).edgeFinset.card +
        Fintype.card (Fin s) * Fintype.card (Σ i : ι, Fin (ns i)) :=
    card_edgeFinset_join (G := (⊤ : SimpleGraph (Fin s))) (H := cliqueUnion ns)
  rw [hcard, card_edgeFinset_top_eq_card_choose_two, card_edgeFinset_cliqueUnion,
    card_cliqueUnion_verts, Fintype.card_fin]
  ring

/-- The edge count of `SimpleGraph.extremalJoinClique s a b p` is
$\binom{s}{2} + s(a + bp) + \binom{a}{2} + b\binom{p}{2}$. -/
theorem card_edgeFinset_extremalJoinClique (s a b p : ℕ) :
    (extremalJoinClique s a b p).edgeFinset.card =
      s.choose 2 + s * (a + b * p) + a.choose 2 + b * p.choose 2 := by
  have hcard : (extremalJoinClique s a b p).edgeFinset.card =
      (⊤ : SimpleGraph (Fin s)).edgeFinset.card +
        ((⊤ : SimpleGraph (Fin a)) ⊕g cliqueUnion (fun _ : Fin b ↦ p)).edgeFinset.card +
        Fintype.card (Fin s) * Fintype.card (Fin a ⊕ Σ _ : Fin b, Fin p) :=
    card_edgeFinset_join (G := (⊤ : SimpleGraph (Fin s)))
      (H := (⊤ : SimpleGraph (Fin a)) ⊕g cliqueUnion (fun _ : Fin b ↦ p))
  rw [hcard, card_edgeFinset_sum, card_edgeFinset_top_eq_card_choose_two,
    card_edgeFinset_top_eq_card_choose_two, card_edgeFinset_cliqueUnion]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]
  ring

/-- Rewrites the edge count of `SimpleGraph.extremalJoinClique s a b p` by merging $K_s$ and $K_a$
into a single clique $K_{s+a}$:
$|E(K_s \vee (K_a \sqcup b K_p))| = \binom{s + a}{2} + s(bp) + b\binom{p}{2}$. -/
theorem card_edgeFinset_extremalJoinClique_eq_add_choose (s a b p : ℕ) :
    (extremalJoinClique s a b p).edgeFinset.card =
      (s + a).choose 2 + s * (b * p) + b * p.choose 2 := by
  rw [card_edgeFinset_extremalJoinClique, choose_two_add]
  ring

/-- Specialization of the edge count of `SimpleGraph.extremalJoinClique` to isolated vertices
($p = 1$): $|E(K_s \vee (K_a \sqcup \overline{K_b}))| = \binom{s + a}{2} + sb$. -/
theorem card_edgeFinset_extremalJoinClique_one (s a b : ℕ) :
    (extremalJoinClique s a b 1).edgeFinset.card = (s + a).choose 2 + s * b := by
  rw [card_edgeFinset_extremalJoinClique_eq_add_choose]
  simp

end EdgeCounts

/-! ### Connectedness, minimum degree, and canonical isomorphism -/

section ConnectivityAndIso

/-- The complete join `G.join H` is connected whenever the left summand `G` is connected. -/
theorem connected_join_of_left {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) : (G.join H).Connected := by
  have : Nonempty (V ⊕ W) := hG.nonempty.map Sum.inl
  refine ⟨fun x y ↦ ?_⟩
  rcases x with u | w <;> rcases y with v | w'
  · exact (hG.preconnected u v).map (Embedding.joinInl (G := G) (H := H)).toHom
  · exact Adj.reachable (join_adj_inl_inr u w')
  · exact Adj.reachable (join_adj_inr_inl w v)
  · obtain ⟨u⟩ := hG.nonempty
    exact (Adj.reachable (join_adj_inr_inl w u)).trans (Adj.reachable (join_adj_inl_inr u w'))

/-- `SimpleGraph.joinCliqueUnion s ns` is connected whenever $s \ge 1$. -/
theorem connected_joinCliqueUnion {ι : Type*} {s : ℕ} (hs : 1 ≤ s) (ns : ι → ℕ) :
    (joinCliqueUnion s ns).Connected := by
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  exact connected_join_of_left connected_top

/-- `SimpleGraph.extremalJoinClique s a b p` is connected whenever $s \ge 1$. -/
theorem connected_extremalJoinClique {s : ℕ} (hs : 1 ≤ s) (a b p : ℕ) :
    (extremalJoinClique s a b p).Connected := by
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  exact connected_join_of_left connected_top

/-- If a vertex `u` in the clique-union side of `SimpleGraph.joinCliqueUnion s ns` has degree at
least `d`, then its clique component has size at least `d + 1 - s`. -/
theorem sub_le_ns_of_le_degree_joinCliqueUnion {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s d : ℕ} {ns : ι → ℕ} {u : Σ i : ι, Fin (ns i)}
    (hd : d ≤ (joinCliqueUnion s ns).degree (.inr u)) :
    d + 1 - s ≤ ns u.1 := by
  rw [degree_joinCliqueUnion_inr] at hd
  have hpos : 1 ≤ ns u.1 := Fin.pos u.2
  omega

/-- For $s \ge 1$, $b \ge 1$, $1 \le p \le a$, the minimum degree of
`SimpleGraph.extremalJoinClique s a b p` is $s + p - 1$. -/
theorem minDegree_extremalJoinClique {s a b p : ℕ} (hs : 1 ≤ s) (hb : 1 ≤ b) (hp : 1 ≤ p)
    (hpa : p ≤ a) :
    (extremalJoinClique s a b p).minDegree = s + p - 1 := by
  have : Nonempty (Fin s ⊕ (Fin a ⊕ Σ _ : Fin b, Fin p)) := ⟨.inl ⟨0, hs⟩⟩
  refine le_antisymm ?_ ?_
  · calc (extremalJoinClique s a b p).minDegree
        ≤ (extremalJoinClique s a b p).degree (.inr (.inr ⟨⟨0, hb⟩, ⟨0, hp⟩⟩)) :=
          minDegree_le_degree _ _
      _ = s + p - 1 := degree_extremalJoinClique_inr_inr s a b p _
  · refine le_minDegree_of_forall_le_degree (extremalJoinClique s a b p) (s + p - 1) ?_
    rintro (u | u | u)
    · rw [degree_extremalJoinClique_inl]
      have : p ≤ b * p := Nat.le_mul_of_pos_left p hb
      omega
    · rw [degree_extremalJoinClique_inr_inl]
      omega
    · rw [degree_extremalJoinClique_inr_inr]

/-- Canonical graph isomorphism identifying `SimpleGraph.joinCliqueUnion s ns` (when `ns 0 = a`
and `ns i.succ = p` for every `i : Fin t`) with `SimpleGraph.extremalJoinClique s a t p`. -/
def joinCliqueUnionIsoExtremalJoinClique {t s a p : ℕ} {ns : Fin (t + 1) → ℕ}
    (h0 : ns 0 = a) (hrest : ∀ i : Fin t, ns i.succ = p) :
    joinCliqueUnion s ns ≃g extremalJoinClique s a t p :=
  Iso.joinCongr Iso.refl
    { toFun u :=
        Fin.cases (motive := fun i ↦ Fin (ns i) → Fin a ⊕ Σ _ : Fin t, Fin p)
          (fun x ↦ .inl (x.cast h0))
          (fun j x ↦ .inr ⟨j, x.cast (hrest j)⟩) u.1 u.2
      invFun
        | .inl x => ⟨0, x.cast h0.symm⟩
        | .inr ⟨j, x⟩ => ⟨j.succ, x.cast (hrest j).symm⟩
      left_inv u := by
        rcases u with ⟨i, x⟩
        induction i using Fin.cases with
        | zero => simp
        | succ j => simp
      right_inv y := by
        rcases y with x | ⟨j, x⟩ <;> simp
      map_rel_iff' {u v} := by
        rcases u with ⟨i₁, x₁⟩
        rcases v with ⟨i₂, x₂⟩
        induction i₁ using Fin.cases with
        | zero =>
          induction i₂ using Fin.cases with
          | zero => simp [Fin.cast_inj]
          | succ j₂ => simp [eq_comm, Fin.succ_ne_zero]
        | succ j₁ =>
          induction i₂ using Fin.cases with
          | zero => simp [Fin.succ_ne_zero]
          | succ j₂ =>
            by_cases hj : j₁ = j₂
            · subst hj
              simp [Fin.cast_inj]
            · have hj' : j₁.succ ≠ j₂.succ := fun h ↦ hj (Fin.succ_injective _ h)
              simp [hj, hj'] }

@[simp]
theorem joinCliqueUnionIsoExtremalJoinClique_apply_inl {t s a p : ℕ} {ns : Fin (t + 1) → ℕ}
    (h0 : ns 0 = a) (hrest : ∀ i : Fin t, ns i.succ = p) (u : Fin s) :
    joinCliqueUnionIsoExtremalJoinClique h0 hrest (.inl u) = .inl u := rfl

@[simp]
theorem joinCliqueUnionIsoExtremalJoinClique_apply_inr_zero {t s a p : ℕ} {ns : Fin (t + 1) → ℕ}
    (h0 : ns 0 = a) (hrest : ∀ i : Fin t, ns i.succ = p) (x : Fin (ns 0)) :
    joinCliqueUnionIsoExtremalJoinClique (s := s) h0 hrest (.inr ⟨0, x⟩) =
      .inr (.inl (x.cast h0)) := rfl

@[simp]
theorem joinCliqueUnionIsoExtremalJoinClique_apply_inr_succ {t s a p : ℕ} {ns : Fin (t + 1) → ℕ}
    (h0 : ns 0 = a) (hrest : ∀ i : Fin t, ns i.succ = p) (j : Fin t) (x : Fin (ns j.succ)) :
    joinCliqueUnionIsoExtremalJoinClique (s := s) h0 hrest (.inr ⟨j.succ, x⟩) =
      .inr (.inr ⟨j, x.cast (hrest j)⟩) := rfl

@[simp]
theorem joinCliqueUnionIsoExtremalJoinClique_symm_apply_inl {t s a p : ℕ} {ns : Fin (t + 1) → ℕ}
    (h0 : ns 0 = a) (hrest : ∀ i : Fin t, ns i.succ = p) (u : Fin s) :
    (joinCliqueUnionIsoExtremalJoinClique h0 hrest).symm (.inl u) = .inl u := rfl

@[simp]
theorem joinCliqueUnionIsoExtremalJoinClique_symm_apply_inr_inl {t s a p : ℕ}
    {ns : Fin (t + 1) → ℕ} (h0 : ns 0 = a) (hrest : ∀ i : Fin t, ns i.succ = p) (x : Fin a) :
    (joinCliqueUnionIsoExtremalJoinClique (s := s) h0 hrest).symm (.inr (.inl x)) =
      .inr ⟨0, x.cast h0.symm⟩ := rfl

@[simp]
theorem joinCliqueUnionIsoExtremalJoinClique_symm_apply_inr_inr {t s a p : ℕ}
    {ns : Fin (t + 1) → ℕ} (h0 : ns 0 = a) (hrest : ∀ i : Fin t, ns i.succ = p)
    (j : Fin t) (x : Fin p) :
    (joinCliqueUnionIsoExtremalJoinClique (s := s) h0 hrest).symm (.inr (.inr ⟨j, x⟩)) =
      .inr ⟨j.succ, x.cast (hrest j).symm⟩ := rfl

end ConnectivityAndIso

/-! ### Convexity of binomial edge sums and the Zheng–Li–Luo–Wang extremal edge bound -/

section ExtremalEdgeBound

private lemma sum_choose_two_le_choose_two_sum {α : Type*} (s : Finset α) (f : α → ℕ) :
    ∑ i ∈ s, (f i).choose 2 ≤ (∑ i ∈ s, f i).choose 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, choose_two_add]
    omega

private lemma mul_pred_le_sum_of_forall_le {t p m : ℕ} {ns : Fin t → ℕ}
    (hp : ∀ i : Fin t, p ≤ ns i) (hsum : ∑ i : Fin t, ns i = m) :
    p * (t - 1) ≤ m := by
  have htp : t * p ≤ m := by
    calc t * p = ∑ _ : Fin t, p := by simp
      _ ≤ ∑ i : Fin t, ns i := Finset.sum_le_sum fun i _ ↦ hp i
      _ = m := hsum
  have hle : p * (t - 1) ≤ t * p := by
    rw [Nat.mul_comm p (t - 1)]
    exact Nat.mul_le_mul_right p (Nat.sub_le t 1)
  exact hle.trans htp

private lemma sum_choose_two_decomp {t p m : ℕ} [NeZero t] {ns : Fin t → ℕ}
    (hp : ∀ i : Fin t, p ≤ ns i) (hsum : ∑ i : Fin t, ns i = m) :
    m - p * (t - 1) = p + ∑ i : Fin t, (ns i - p) ∧
    ∑ i : Fin t, (ns i).choose 2 =
      t * p.choose 2 + p * (∑ i : Fin t, (ns i - p)) + ∑ i : Fin t, (ns i - p).choose 2 ∧
    (m - p * (t - 1)).choose 2 + (t - 1) * p.choose 2 =
      t * p.choose 2 + p * (∑ i : Fin t, (ns i - p)) + (∑ i : Fin t, (ns i - p)).choose 2 := by
  have ht : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr (NeZero.ne t)
  have hns : ∀ i : Fin t, ns i = p + (ns i - p) := fun i ↦ (Nat.add_sub_of_le (hp i)).symm
  have hm : m = t * p + ∑ i : Fin t, (ns i - p) := by
    calc m = ∑ i : Fin t, ns i := hsum.symm
      _ = ∑ i : Fin t, (p + (ns i - p)) := Finset.sum_congr rfl fun i _ ↦ hns i
      _ = t * p + ∑ i : Fin t, (ns i - p) := by simp [Finset.sum_add_distrib]
  have hsub : m - p * (t - 1) = p + ∑ i : Fin t, (ns i - p) := by
    have htp : t * p = p + p * (t - 1) := by
      cases t with
      | zero => omega
      | succ k =>
        simp only [Nat.succ_sub_one]
        ring
    rw [hm, htp]
    omega
  have hlhs : ∑ i : Fin t, (ns i).choose 2 =
      t * p.choose 2 + p * (∑ i : Fin t, (ns i - p)) + ∑ i : Fin t, (ns i - p).choose 2 := by
    calc ∑ i : Fin t, (ns i).choose 2
        = ∑ i : Fin t, (p + (ns i - p)).choose 2 :=
          Finset.sum_congr rfl fun i _ ↦ congrArg (·.choose 2) (hns i)
      _ = ∑ i : Fin t, (p.choose 2 + p * (ns i - p) + (ns i - p).choose 2) :=
          Finset.sum_congr rfl fun i _ ↦ choose_two_add p (ns i - p)
      _ = t * p.choose 2 + p * (∑ i : Fin t, (ns i - p)) +
            ∑ i : Fin t, (ns i - p).choose 2 := by
          simp [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hrhs : (m - p * (t - 1)).choose 2 + (t - 1) * p.choose 2 =
      t * p.choose 2 + p * (∑ i : Fin t, (ns i - p)) + (∑ i : Fin t, (ns i - p)).choose 2 := by
    rw [hsub, choose_two_add]
    have ht1 : 1 + (t - 1) = t := by omega
    calc p.choose 2 + p * (∑ i : Fin t, (ns i - p)) + (∑ i : Fin t, (ns i - p)).choose 2 +
          (t - 1) * p.choose 2
        = (1 + (t - 1)) * p.choose 2 + p * (∑ i : Fin t, (ns i - p)) +
            (∑ i : Fin t, (ns i - p)).choose 2 := by ring
      _ = t * p.choose 2 + p * (∑ i : Fin t, (ns i - p)) +
            (∑ i : Fin t, (ns i - p)).choose 2 := by rw [ht1]
  exact ⟨hsub, hlhs, hrhs⟩

/-- Zheng–Li–Luo–Wang binomial convexity bound: for `t ≥ 1` nonnegative integers `ns : Fin t → ℕ`
with `p ≤ ns i` for all `i` and `∑ i, ns i = m`,
$$\sum_{i \in \mathrm{Fin}\,t} \binom{n_i}{2}
  \le \binom{m - p(t - 1)}{2} + (t - 1)\binom{p}{2}.$$ -/
theorem sum_choose_two_le_choose_sub_add {t p m : ℕ} [NeZero t] {ns : Fin t → ℕ}
    (hp : ∀ i : Fin t, p ≤ ns i) (hsum : ∑ i : Fin t, ns i = m) :
    ∑ i : Fin t, (ns i).choose 2 ≤ (m - p * (t - 1)).choose 2 + (t - 1) * p.choose 2 := by
  obtain ⟨_, hlhs, hrhs⟩ := sum_choose_two_decomp hp hsum
  rw [hlhs, hrhs]
  have hle := sum_choose_two_le_choose_two_sum Finset.univ (fun i : Fin t ↦ ns i - p)
  exact Nat.add_le_add_left hle _

/-- Strictness of the Zheng–Li–Luo–Wang binomial convexity bound: under `Antitone ns`,
`∀ i, p ≤ ns i`, and `∑ i, ns i = m`, if `ns 0 < m - p * (t - 1)`, then
$$\sum_{i \in \mathrm{Fin}\,t} \binom{n_i}{2}
  < \binom{m - p(t - 1)}{2} + (t - 1)\binom{p}{2}.$$ -/
theorem sum_choose_two_lt_choose_sub_add_of_antitone {t p m : ℕ} [NeZero t] {ns : Fin t → ℕ}
    (hanti : Antitone ns) (hp : ∀ i : Fin t, p ≤ ns i) (hsum : ∑ i : Fin t, ns i = m)
    (hlt : ns 0 < m - p * (t - 1)) :
    ∑ i : Fin t, (ns i).choose 2 < (m - p * (t - 1)).choose 2 + (t - 1) * p.choose 2 := by
  obtain ⟨hsub, hlhs, hrhs⟩ := sum_choose_two_decomp hp hsum
  rw [hlhs, hrhs]
  set R : ℕ := ∑ i ∈ Finset.univ.erase (0 : Fin t), (ns i - p)
  have hD : ∑ i : Fin t, (ns i - p) = (ns 0 - p) + R :=
    (Finset.add_sum_erase Finset.univ (fun i ↦ ns i - p) (Finset.mem_univ (0 : Fin t))).symm
  have hsplit : ∑ i : Fin t, (ns i - p).choose 2 =
      (ns 0 - p).choose 2 + ∑ i ∈ Finset.univ.erase (0 : Fin t), (ns i - p).choose 2 :=
    (Finset.add_sum_erase Finset.univ (fun i ↦ (ns i - p).choose 2)
      (Finset.mem_univ (0 : Fin t))).symm
  have hR_pos : 0 < R := by
    have h0 : ns 0 = p + (ns 0 - p) := (Nat.add_sub_of_le (hp 0)).symm
    omega
  obtain ⟨j, hj_mem, hj_pos⟩ : ∃ j ∈ Finset.univ.erase (0 : Fin t), 0 < ns j - p := by
    by_contra h
    push Not at h
    have hzero : R = 0 := Finset.sum_eq_zero fun i hi ↦ Nat.eq_zero_of_le_zero (h i hi)
    omega
  have hd0_pos : 0 < ns 0 - p := by
    have hle : ns j ≤ ns 0 := hanti (Fin.zero_le j)
    omega
  have hprod_pos : 0 < (ns 0 - p) * R := Nat.mul_pos hd0_pos hR_pos
  have hR_le : ∑ i ∈ Finset.univ.erase (0 : Fin t), (ns i - p).choose 2 ≤ R.choose 2 :=
    sum_choose_two_le_choose_two_sum (Finset.univ.erase 0) (fun i ↦ ns i - p)
  have hchoose : ((ns 0 - p) + R).choose 2 =
      (ns 0 - p).choose 2 + (ns 0 - p) * R + R.choose 2 :=
    choose_two_add (ns 0 - p) R
  refine Nat.add_lt_add_left ?_ _
  rw [hD, hsplit, hchoose]
  omega

/-- Equality characterization in the Zheng–Li–Luo–Wang binomial convexity bound: under
`Antitone ns`, `∀ i, p ≤ ns i`, and `∑ i, ns i = m`, equality holds if and only if
`ns 0 = m - p * (t - 1)` and `ns i = p` for every `i ≠ 0`. -/
theorem sum_choose_two_eq_choose_sub_add_iff_of_antitone {t p m : ℕ} [NeZero t] {ns : Fin t → ℕ}
    (hanti : Antitone ns) (hp : ∀ i : Fin t, p ≤ ns i) (hsum : ∑ i : Fin t, ns i = m) :
    ∑ i : Fin t, (ns i).choose 2 = (m - p * (t - 1)).choose 2 + (t - 1) * p.choose 2 ↔
      ns 0 = m - p * (t - 1) ∧ ∀ i : Fin t, i ≠ 0 → ns i = p := by
  constructor
  · intro heq
    obtain ⟨hsub, _, _⟩ := sum_choose_two_decomp hp hsum
    have hD : ∑ i : Fin t, (ns i - p) =
        (ns 0 - p) + ∑ i ∈ Finset.univ.erase (0 : Fin t), (ns i - p) :=
      (Finset.add_sum_erase Finset.univ (fun i ↦ ns i - p) (Finset.mem_univ (0 : Fin t))).symm
    have hle0 : ns 0 ≤ m - p * (t - 1) := by
      have h0 : ns 0 = p + (ns 0 - p) := (Nat.add_sub_of_le (hp 0)).symm
      omega
    have heq0 : ns 0 = m - p * (t - 1) := by
      by_contra hne
      have hlt : ns 0 < m - p * (t - 1) := lt_of_le_of_ne hle0 hne
      exact (ne_of_lt (sum_choose_two_lt_choose_sub_add_of_antitone hanti hp hsum hlt)) heq
    refine ⟨heq0, fun i hi ↦ ?_⟩
    have hR0 : ∑ j ∈ Finset.univ.erase (0 : Fin t), (ns j - p) = 0 := by
      have h0 : ns 0 = p + (ns 0 - p) := (Nat.add_sub_of_le (hp 0)).symm
      omega
    have hdi : ns i - p = 0 :=
      (Finset.sum_eq_zero_iff.mp hR0) i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    have hpi : p ≤ ns i := hp i
    omega
  · rintro ⟨h0, hrest⟩
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (ns i).choose 2) (Finset.mem_univ (0 : Fin t)),
      h0]
    have hsum_rest :
        ∑ i ∈ Finset.univ.erase (0 : Fin t), (ns i).choose 2 = (t - 1) * p.choose 2 := by
      calc ∑ i ∈ Finset.univ.erase (0 : Fin t), (ns i).choose 2
          = ∑ _ ∈ Finset.univ.erase (0 : Fin t), p.choose 2 :=
            Finset.sum_congr rfl fun i hi ↦
              congrArg (·.choose 2) (hrest i (Finset.mem_erase.mp hi).1)
        _ = (t - 1) * p.choose 2 := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin t))]
    rw [hsum_rest]

private lemma extremalJoinClique_edge_split {t s n p : ℕ} {ns : Fin t → ℕ}
    (hsum : ∑ i : Fin t, ns i = n - s) (hp : ∀ i : Fin t, p ≤ ns i) :
    (extremalJoinClique s (n - s - p * (t - 1)) (t - 1) p).edgeFinset.card =
      s.choose 2 + s * (n - s) +
        ((n - s - p * (t - 1)).choose 2 + (t - 1) * p.choose 2) := by
  have hle : p * (t - 1) ≤ n - s := mul_pred_le_sum_of_forall_le hp hsum
  have hadd : n - s - p * (t - 1) + (t - 1) * p = n - s := by
    rw [Nat.mul_comm (t - 1) p]
    exact Nat.sub_add_cancel hle
  rw [card_edgeFinset_extremalJoinClique, hadd]
  ring

/-- Non-strict extremal edge bound: among all clique-union joins `SimpleGraph.joinCliqueUnion s ns`
with `t ≥ 1` components of sizes `ns i ≥ p` summing to `n - s`, the edge count is maximized by
`SimpleGraph.extremalJoinClique s (n - s - p * (t - 1)) (t - 1) p`. -/
theorem card_edgeFinset_joinCliqueUnion_le_extremalJoinClique {t s n p : ℕ} [NeZero t]
    {ns : Fin t → ℕ} (hsum : ∑ i : Fin t, ns i = n - s) (hp : ∀ i : Fin t, p ≤ ns i) :
    (joinCliqueUnion s ns).edgeFinset.card ≤
      (extremalJoinClique s (n - s - p * (t - 1)) (t - 1) p).edgeFinset.card := by
  rw [card_edgeFinset_joinCliqueUnion, hsum, extremalJoinClique_edge_split hsum hp]
  exact Nat.add_le_add_left (sum_choose_two_le_choose_sub_add hp hsum) _

/-- Strict extremal edge bound: if `ns : Fin t → ℕ` (`t ≥ 1`) is antitone with `ns i ≥ p`,
`∑ i, ns i = n - s`, and `ns 0 < n - s - p * (t - 1)`, then `SimpleGraph.joinCliqueUnion s ns`
has strictly fewer edges than `SimpleGraph.extremalJoinClique s (n - s - p * (t - 1)) (t - 1) p`. -/
theorem card_edgeFinset_joinCliqueUnion_lt_extremalJoinClique {t s n p : ℕ} [NeZero t]
    {ns : Fin t → ℕ} (hsum : ∑ i : Fin t, ns i = n - s) (hanti : Antitone ns)
    (hp : ∀ i : Fin t, p ≤ ns i) (hlt : ns 0 < n - s - p * (t - 1)) :
    (joinCliqueUnion s ns).edgeFinset.card <
      (extremalJoinClique s (n - s - p * (t - 1)) (t - 1) p).edgeFinset.card := by
  rw [card_edgeFinset_joinCliqueUnion, hsum, extremalJoinClique_edge_split hsum hp]
  exact Nat.add_lt_add_left (sum_choose_two_lt_choose_sub_add_of_antitone hanti hp hsum hlt) _

/-- Extremal edge equality characterization: under `Antitone ns`, `ns i ≥ p`, and
`∑ i, ns i = n - s` (`t ≥ 1`), `SimpleGraph.joinCliqueUnion s ns` achieves the same edge count as
`SimpleGraph.extremalJoinClique s (n - s - p * (t - 1)) (t - 1) p` if and only if
`ns 0 = n - s - p * (t - 1)` and `ns i = p` for all `i ≠ 0`. -/
theorem card_edgeFinset_joinCliqueUnion_eq_extremalJoinClique_iff {t s n p : ℕ} [NeZero t]
    {ns : Fin t → ℕ} (hsum : ∑ i : Fin t, ns i = n - s) (hanti : Antitone ns)
    (hp : ∀ i : Fin t, p ≤ ns i) :
    (joinCliqueUnion s ns).edgeFinset.card =
        (extremalJoinClique s (n - s - p * (t - 1)) (t - 1) p).edgeFinset.card ↔
      ns 0 = n - s - p * (t - 1) ∧ ∀ i : Fin t, i ≠ 0 → ns i = p := by
  rw [card_edgeFinset_joinCliqueUnion, hsum, extremalJoinClique_edge_split hsum hp,
    Nat.add_left_cancel_iff]
  exact sum_choose_two_eq_choose_sub_add_iff_of_antitone hanti hp hsum

end ExtremalEdgeBound

/-! ### Nontriviality and sharpness witnesses -/

section Witnesses

/-- Concrete nontrivial witness on $9$ vertices ($K_2 \vee (K_3 \sqcup 2 K_2)$): the extremal
clique-join graph is connected, has minimum degree $3$, and has exactly $20$ edges. -/
theorem extremalJoinClique_witness :
    (extremalJoinClique 2 3 2 2).Connected ∧
    (extremalJoinClique 2 3 2 2).minDegree = 3 ∧
    (extremalJoinClique 2 3 2 2).edgeFinset.card = 20 := by
  refine ⟨connected_extremalJoinClique (by omega) 3 2 2, ?_, ?_⟩
  · simpa using minDegree_extremalJoinClique (s := 2) (a := 3) (b := 2) (p := 2)
      (by omega) (by omega) (by omega) (by omega)
  · rw [card_edgeFinset_extremalJoinClique]
    decide

/-- Concrete strictness witness on `Fin 2` ($s = 1$, $n = 7$, $p = 2$, $n_0 = n_1 = 3$):
$K_1 \vee (K_3 \sqcup K_3)$ has $12$ edges, strictly fewer than the $13$ edges of
$K_1 \vee (K_4 \sqcup K_2)$. -/
theorem joinCliqueUnion_strict_edge_witness :
    (joinCliqueUnion 1 (fun _ : Fin 2 ↦ 3)).edgeFinset.card = 12 ∧
    (extremalJoinClique 1 (7 - 1 - 2 * (2 - 1)) (2 - 1) 2).edgeFinset.card = 13 ∧
    (joinCliqueUnion 1 (fun _ : Fin 2 ↦ 3)).edgeFinset.card <
      (extremalJoinClique 1 (7 - 1 - 2 * (2 - 1)) (2 - 1) 2).edgeFinset.card := by
  have h1 : (joinCliqueUnion 1 (fun _ : Fin 2 ↦ 3)).edgeFinset.card = 12 := by
    rw [card_edgeFinset_joinCliqueUnion]
    decide
  have h2 : (extremalJoinClique 1 (7 - 1 - 2 * (2 - 1)) (2 - 1) 2).edgeFinset.card = 13 := by
    rw [card_edgeFinset_extremalJoinClique]
    decide
  refine ⟨h1, h2, ?_⟩
  exact card_edgeFinset_joinCliqueUnion_lt_extremalJoinClique
    (t := 2) (s := 1) (n := 7) (p := 2) (ns := fun _ : Fin 2 ↦ 3)
    (by decide) (fun _ _ _ ↦ le_rfl) (fun _ ↦ by omega) (by omega)

/-- Concrete equality and isomorphism witness on `Fin 2` ($s = 1$, $a = 4$, $p = 2$):
$K_1 \vee (K_4 \sqcup K_2)$ is canonically isomorphic to `SimpleGraph.extremalJoinClique 1 4 1 2`
and achieves the sharp edge count $13$. -/
theorem joinCliqueUnion_eq_extremalJoinClique_witness :
    let ns : Fin 2 → ℕ := Fin.cases 4 (fun _ ↦ 2)
    Nonempty (joinCliqueUnion 1 ns ≃g extremalJoinClique 1 4 1 2) ∧
    (joinCliqueUnion 1 ns).edgeFinset.card = (extremalJoinClique 1 4 1 2).edgeFinset.card := by
  intro ns
  have h0 : ns 0 = 4 := rfl
  have hrest : ∀ i : Fin 1, ns i.succ = 2 := fun _ ↦ rfl
  have iso := joinCliqueUnionIsoExtremalJoinClique (t := 1) (s := 1) h0 hrest
  exact ⟨⟨iso⟩, iso.card_edgeFinset_eq⟩

end Witnesses

end SimpleGraph
