/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.MatchingEnumeration.Basic
public import PaperLib.Combinatorics.MatchingEnumeration.Bregman
public import PaperLib.Combinatorics.MatchingEnumeration.PermanentCapacity

import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Perfect Matching Bounds for Regular Balanced Bipartite Graphs

This module develops extremal perfect matching enumeration for `r`-regular balanced bipartite
graphs on `2 * n` vertices (`SimpleGraph.minBipartitePerfectMatchings`,
`SimpleGraph.maxBipartitePerfectMatchings`), constructs the `r`-regular circulant bipartite
graphs (`SimpleGraph.circulantBipartiteGraph`), bridges perfect matching counts with bipartite
bijections and matrix permanents (`SimpleGraph.biadjacencyMatrix`), and derives both the
**Egorychev–Falikman / van der Waerden lower bound** `n! * (r / n)^n ≤ Φ(G)` and the
**Brégman–Minc upper bound** `Φ(G) ≤ (r!)^{n / r}` together with sharpness and strict-inequality
witnesses.

## Main declarations

* `SimpleGraph.circulantBipartiteGraph`, `SimpleGraph.isBipartiteWith_circulantBipartiteGraph`,
  `SimpleGraph.isRegularOfDegree_circulantBipartiteGraph`,
  `SimpleGraph.exists_isBipartiteWith_isRegularOfDegree`:
  explicit `r`-regular balanced bipartite graphs on `Fin n ⊕ Fin n` for `r ≤ n`.
* `SimpleGraph.perfectMatchingCount_eq_natCard_isPerfectMatching`,
  `SimpleGraph.perfectMatchingCount_eq_card_isPerfectMatching`,
  `SimpleGraph.IsBipartiteWith.perfectMatchingEquiv`,
  `SimpleGraph.IsBipartiteWith.card_isPerfectMatching_eq_card_bipartiteEquiv`,
  `SimpleGraph.IsBipartiteWith.perfectMatchingCount_eq_card_bipartiteEquiv`,
  `SimpleGraph.biadjacencyMatrix`, `SimpleGraph.permanent_biadjacencyMatrix`,
  `SimpleGraph.IsBipartiteWith.perfectMatchingCount_eq_permanent_biadjacencyMatrix`,
  `SimpleGraph.IsBipartiteWith.card_isPerfectMatching_eq_permanent_biadjacencyMatrix`,
  `SimpleGraph.IsBipartiteWith.inv_smul_biadjacencyMatrix_mem_doublyStochastic`:
  bridges between `perfectMatchingCount`, `Subgraph.IsPerfectMatching`, bipartite bijections,
  and permanents of `{0, 1}`-biadjacency matrices.
* `SimpleGraph.minBipartitePerfectMatchings`, `SimpleGraph.maxBipartitePerfectMatchings`,
  `SimpleGraph.IsBipartiteWith.minBipartitePerfectMatchings_le`,
  `SimpleGraph.IsBipartiteWith.le_maxBipartitePerfectMatchings`,
  `SimpleGraph.minBipartitePerfectMatchings_le_max`:
  extremal regular bipartite perfect-matching functions on `n + n` vertices.
* `SimpleGraph.IsBipartiteWith.factorial_mul_div_pow_le_perfectMatchingCount`,
  `SimpleGraph.factorial_mul_div_pow_le_minBipartitePerfectMatchings`:
  Egorychev–Falikman / van der Waerden lower bound for `r`-regular balanced bipartite graphs.
* `SimpleGraph.IsBipartiteWith.perfectMatchingCount_le_bregmanWeight_pow`,
  `SimpleGraph.IsBipartiteWith.perfectMatchingCount_le_factorial_rpow`,
  `SimpleGraph.maxBipartitePerfectMatchings_le_bregmanWeight_pow`,
  `SimpleGraph.maxBipartitePerfectMatchings_le_factorial_rpow`:
  Brégman–Minc upper bound for `r`-regular balanced bipartite graphs.
* Exact base cases and witnesses (`r = 0`, `r = 1`, `r = n`, `2 K_{1,1}` vs `C_4`, and `C_8` vs
  `2 K_{2,2}`).

## References

* Mohammad Mahdian, Ebadollah S. Mahmoodian, *Sudoku Rectangle Completion*, arXiv:1704.08136
  (2017) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Circulant Bipartite Graphs -/

section CirculantBipartite

/-- The `r`-regular circulant bipartite graph on `Fin n ⊕ Fin n`, where `Sum.inl i` and
`Sum.inr j` are adjacent if and only if `(j.val + n - i.val) % n < r`. -/
def circulantBipartiteGraph (n r : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj u v := match u, v with
    | .inl i, .inr j => (j.val + n - i.val) % n < r
    | .inr j, .inl i => (j.val + n - i.val) % n < r
    | _, _ => False
  symm.symm u v h := by cases u <;> cases v <;> exact h
  loopless.irrefl u h := by cases u <;> exact h

@[simp, grind =]
theorem circulantBipartiteGraph_adj_inl_inr (n r : ℕ) (i j : Fin n) :
    (circulantBipartiteGraph n r).Adj (.inl i) (.inr j) ↔ (j.val + n - i.val) % n < r := Iff.rfl

@[simp, grind =]
theorem circulantBipartiteGraph_adj_inr_inl (n r : ℕ) (j i : Fin n) :
    (circulantBipartiteGraph n r).Adj (.inr j) (.inl i) ↔ (j.val + n - i.val) % n < r := Iff.rfl

@[simp]
theorem circulantBipartiteGraph_adj_inl_inl (n r : ℕ) (i j : Fin n) :
    ¬ (circulantBipartiteGraph n r).Adj (.inl i) (.inl j) := id

@[simp]
theorem circulantBipartiteGraph_adj_inr_inr (n r : ℕ) (i j : Fin n) :
    ¬ (circulantBipartiteGraph n r).Adj (.inr i) (.inr j) := id

/-- Decidable adjacency instance for `circulantBipartiteGraph`. -/
instance instDecidableRelCirculantBipartiteGraphAdj (n r : ℕ) :
    DecidableRel (circulantBipartiteGraph n r).Adj := fun u v ↦ by
  cases u <;> cases v <;> dsimp [circulantBipartiteGraph] <;> infer_instance

/-- The `0`-regular circulant bipartite graph is the empty graph `⊥`. -/
@[simp]
theorem circulantBipartiteGraph_zero_right (n : ℕ) : circulantBipartiteGraph n 0 = ⊥ := by
  ext u v; cases u <;> cases v <;> simp

/-- The `n`-regular circulant bipartite graph on `Fin n ⊕ Fin n` is `completeBipartiteGraph`. -/
@[simp]
theorem circulantBipartiteGraph_self (n : ℕ) :
    circulantBipartiteGraph n n = completeBipartiteGraph (Fin n) (Fin n) := by
  ext u v; cases u with
  | inl i =>
    cases v with
    | inl j => simp
    | inr j => simp [Nat.mod_lt _ (Fin.pos i)]
  | inr j =>
    cases v with
    | inl i => simp [Nat.mod_lt _ (Fin.pos i)]
    | inr i => simp

/-- `circulantBipartiteGraph n r` is bipartite with parts `Set.range Sum.inl` and
`Set.range Sum.inr`. -/
theorem isBipartiteWith_circulantBipartiteGraph (n r : ℕ) :
    (circulantBipartiteGraph n r).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
  refine ⟨Set.disjoint_left.mpr ?_, fun u v hadj ↦ ?_⟩
  · rintro _ ⟨_, rfl⟩ ⟨_, h⟩; exact Sum.inl_ne_inr h.symm
  · cases u <;> cases v
    · exact False.elim hadj
    · exact Or.inl ⟨Set.mem_range_self _, Set.mem_range_self _⟩
    · exact Or.inr ⟨Set.mem_range_self _, Set.mem_range_self _⟩
    · exact False.elim hadj

private lemma mod_sub_add_mod_self {n i k : ℕ} (hi : i < n) (hk : k < n) :
    ((i + k) % n + n - i) % n = k := by
  by_cases hik : i + k < n
  · rw [Nat.mod_eq_of_lt hik, show i + k + n - i = k + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hk]
  · have hlt : i + k - n < n := by omega
    rw [Nat.mod_eq_sub_mod (show n ≤ i + k by omega), Nat.mod_eq_of_lt hlt,
      show i + k - n + n - i = k by omega, Nat.mod_eq_of_lt hk]

private lemma add_mod_sub_eq {n i j : ℕ} (hi : i < n) (hj : j < n) :
    (i + (j + n - i) % n) % n = j := by
  by_cases hij : i ≤ j
  · have hlt : j - i < n := by omega
    rw [show j + n - i = (j - i) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hlt,
      show i + (j - i) = j by omega, Nat.mod_eq_of_lt hj]
  · have hlt : j + n - i < n := by omega
    rw [Nat.mod_eq_of_lt hlt, show i + (j + n - i) = j + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hj]

private lemma mod_sub_sub_eq {n j k : ℕ} (hj : j < n) (hk : k < n) :
    (j + n - (j + n - k) % n) % n = k := by
  by_cases hkj : k ≤ j
  · have hlt : j - k < n := by omega
    rw [show j + n - k = (j - k) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hlt,
      show j + n - (j - k) = k + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  · have hlt : j + n - k < n := by omega
    rw [Nat.mod_eq_of_lt hlt, show j + n - (j + n - k) = k by omega, Nat.mod_eq_of_lt hk]

private lemma sub_mod_sub_eq {n i j : ℕ} (hi : i < n) (hj : j < n) :
    (j + n - (j + n - i) % n) % n = i := by
  by_cases hij : i ≤ j
  · have hlt : j - i < n := by omega
    rw [show j + n - i = (j - i) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hlt,
      show j + n - (j - i) = i + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have hlt : j + n - i < n := by omega
    rw [Nat.mod_eq_of_lt hlt, show j + n - (j + n - i) = i by omega, Nat.mod_eq_of_lt hi]

/-- When `r ≤ n`, `circulantBipartiteGraph n r` is `r`-regular. -/
theorem isRegularOfDegree_circulantBipartiteGraph {n r : ℕ} (hr : r ≤ n) :
    (circulantBipartiteGraph n r).IsRegularOfDegree r := by
  intro u
  rw [← card_neighborSet_eq_degree]
  cases u with
  | inl i =>
    let e : Fin r ≃ (circulantBipartiteGraph n r).neighborSet (.inl i) :=
      { toFun := fun k ↦ ⟨.inr ⟨(i.val + k.val) % n, Nat.mod_lt _ (Fin.pos i)⟩, by
          simp [mod_sub_add_mod_self i.isLt (lt_of_lt_of_le k.isLt hr), k.isLt]⟩
        invFun := fun ⟨v, hv⟩ ↦ match v, hv with
          | .inl _, h => False.elim h
          | .inr j, h => ⟨(j.val + n - i.val) % n, by simpa using h⟩
        left_inv := fun k ↦ Fin.ext <| by
          simpa using mod_sub_add_mod_self i.isLt (lt_of_lt_of_le k.isLt hr)
        right_inv := fun ⟨v, hv⟩ ↦ match v, hv with
          | .inl _, h => False.elim h
          | .inr j, _ =>
              Subtype.ext (congrArg Sum.inr (Fin.ext (add_mod_sub_eq i.isLt j.isLt))) }
    exact (Fintype.card_congr e).symm.trans (Fintype.card_fin r)
  | inr j =>
    let e : Fin r ≃ (circulantBipartiteGraph n r).neighborSet (.inr j) :=
      { toFun := fun k ↦ ⟨.inl ⟨(j.val + n - k.val) % n, Nat.mod_lt _ (Fin.pos j)⟩, by
          simp [mod_sub_sub_eq j.isLt (lt_of_lt_of_le k.isLt hr), k.isLt]⟩
        invFun := fun ⟨v, hv⟩ ↦ match v, hv with
          | .inr _, h => False.elim h
          | .inl i, h => ⟨(j.val + n - i.val) % n, by simpa using h⟩
        left_inv := fun k ↦ Fin.ext <| by
          simpa using mod_sub_sub_eq j.isLt (lt_of_lt_of_le k.isLt hr)
        right_inv := fun ⟨v, hv⟩ ↦ match v, hv with
          | .inr _, h => False.elim h
          | .inl i, _ =>
              Subtype.ext (congrArg Sum.inl (Fin.ext (sub_mod_sub_eq i.isLt j.isLt))) }
    exact (Fintype.card_congr e).symm.trans (Fintype.card_fin r)

/-- For every `r ≤ n`, there exists an `r`-regular balanced bipartite simple graph on
`Fin n ⊕ Fin n` with bipartition `(Set.range Sum.inl, Set.range Sum.inr)`. -/
theorem exists_isBipartiteWith_isRegularOfDegree {n r : ℕ} (hr : r ≤ n) :
    ∃ (G : SimpleGraph (Fin n ⊕ Fin n)) (_ : DecidableRel G.Adj),
      G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧ G.IsRegularOfDegree r :=
  ⟨circulantBipartiteGraph n r, inferInstance,
    isBipartiteWith_circulantBipartiteGraph n r, isRegularOfDegree_circulantBipartiteGraph hr⟩

end CirculantBipartite

/-! ### 2. Bridges Between Perfect Matchings, Bipartite Bijections, and Permanents -/

section Bridges

private noncomputable def isPerfectMatchingEquivEdgeMatchings {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (heven : Even (Fintype.card V)) :
    {M : Subgraph G // M.IsPerfectMatching} ≃ G.edgeMatchings (Fintype.card V / 2) := by
  classical
  let m : ℕ := Fintype.card V / 2
  have hm2 : 2 * m = Fintype.card V := Nat.two_mul_div_two_of_even heven
  let toFun : {M : Subgraph G // M.IsPerfectMatching} → G.edgeMatchings m := fun ⟨M, hM⟩ ↦ by
    let E : Finset (Sym2 V) := Finset.univ.filter fun e : Sym2 V ↦ e ∈ M.edgeSet
    have hM_uniq := Subgraph.isPerfectMatching_iff.mp hM
    have hE_adj : ∀ e ∈ E, e ∈ G.edgeSet := fun e he ↦
      M.edgeSet_subset (Finset.mem_filter.mp he).2
    have hE_disj : ∀ ⦃e₁⦄, e₁ ∈ E → ∀ ⦃e₂⦄, e₂ ∈ E → e₁ ≠ e₂ →
        Disjoint e₁.toFinset e₂.toFinset := fun e₁ h₁ e₂ h₂ hne ↦ by
      refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
      have hw₁_ex : ∃ w₁, e₁ = s(v, w₁) := by
        have h1 := Sym2.mem_toFinset.mp hv₁
        induction e₁ using Sym2.ind with | _ a b =>
          rcases Sym2.mem_iff.mp h1 with rfl | rfl
          · exact ⟨b, rfl⟩
          · exact ⟨a, Sym2.eq_swap⟩
      have hw₂_ex : ∃ w₂, e₂ = s(v, w₂) := by
        have h2 := Sym2.mem_toFinset.mp hv₂
        induction e₂ using Sym2.ind with | _ a b =>
          rcases Sym2.mem_iff.mp h2 with rfl | rfl
          · exact ⟨b, rfl⟩
          · exact ⟨a, Sym2.eq_swap⟩
      obtain ⟨w₁, hw₁⟩ := hw₁_ex
      obtain ⟨w₂, hw₂⟩ := hw₂_ex
      have hadj₁ : M.Adj v w₁ := by
        simpa [hw₁] using (Finset.mem_filter.mp h₁).2
      have hadj₂ : M.Adj v w₂ := by
        simpa [hw₂] using (Finset.mem_filter.mp h₂).2
      have hw_eq : w₁ = w₂ := (hM_uniq v).unique hadj₁ hadj₂
      exact hne (hw₁.trans (hw_eq ▸ hw₂.symm))
    have htwo : 2 * #E = Fintype.card V := by
      have hbi : E.biUnion Sym2.toFinset = Finset.univ := by
        refine Finset.eq_univ_iff_forall.mpr fun v ↦ ?_
        obtain ⟨w, hw, _⟩ := hM_uniq v
        exact Finset.mem_biUnion.mpr ⟨s(v, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩,
          by simp⟩
      have hsum : ∑ e ∈ E, #e.toFinset = ∑ _e ∈ E, 2 := Finset.sum_congr rfl fun e he ↦
        Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet (hE_adj e he))
      calc 2 * #E = ∑ _e ∈ E, 2 := by simp [mul_comm]
        _ = ∑ e ∈ E, #e.toFinset := hsum.symm
        _ = #(E.biUnion Sym2.toFinset) :=
            (Finset.card_biUnion (fun _ h₁ _ h₂ hne ↦ hE_disj h₁ h₂ hne)).symm
        _ = Fintype.card V := by rw [hbi, Finset.card_univ]
    exact ⟨E, mem_edgeMatchings_iff.mpr
      (isEdgeMatching_iff_card.mpr ⟨hE_adj, hE_disj, by omega⟩)⟩
  let invFun : G.edgeMatchings m → {M : Subgraph G // M.IsPerfectMatching} := fun ⟨E, hE⟩ ↦ by
    have hE' := isEdgeMatching_iff_card.mp (mem_edgeMatchings_iff.mp hE)
    let M : Subgraph G :=
      { verts := Set.univ
        Adj := fun u v ↦ s(u, v) ∈ E
        adj_sub := fun hadj ↦ hE'.1 _ hadj
        edge_vert := fun _ ↦ Set.mem_univ _
        symm.symm := fun _ _ h ↦ by rwa [Sym2.eq_swap] }
    have hbi_card : #(E.biUnion Sym2.toFinset) = Fintype.card V := by
      rw [Finset.card_biUnion (fun _ h₁ _ h₂ hne ↦ hE'.2.1 h₁ h₂ hne),
        Finset.sum_congr rfl fun e he ↦
          Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet (hE'.1 e he)),
        Finset.sum_const, smul_eq_mul, hE'.2.2, mul_comm, hm2]
    have hbi_univ : E.biUnion Sym2.toFinset = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_univ, hbi_card])
    refine ⟨M, Subgraph.isPerfectMatching_iff.mpr fun v ↦ ?_⟩
    obtain ⟨e, heE, hve⟩ := Finset.mem_biUnion.mp (hbi_univ ▸ Finset.mem_univ v)
    induction e using Sym2.ind with | _ a b =>
    rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hve) with hva | hvb
    · have heE' : s(v, b) ∈ E := hva ▸ heE
      refine ⟨b, heE', fun w hw ↦ by_contra fun hne ↦ ?_⟩
      have hene : s(v, w) ≠ s(v, b) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hne h2
        · exact G.ne_of_adj (hE'.1 _ heE') h1
      exact Finset.disjoint_left.mp (hE'.2.1 hw heE' hene)
        (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _))
        (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _))
    · have heE' : s(v, a) ∈ E := by rwa [Sym2.eq_swap, hvb]
      refine ⟨a, heE', fun w hw ↦ by_contra fun hne ↦ ?_⟩
      have hene : s(v, w) ≠ s(v, a) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hne h2
        · exact G.ne_of_adj (hE'.1 _ heE') h1
      exact Finset.disjoint_left.mp (hE'.2.1 hw heE' hene)
        (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _))
        (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _))
  refine ⟨toFun, invFun, fun ⟨M, hM⟩ ↦ Subtype.ext ?_, fun ⟨E, hE⟩ ↦ Subtype.ext ?_⟩
  · apply Subgraph.ext hM.2.verts_eq_univ.symm
    funext u v; apply propext; simp [toFun, invFun, Subgraph.mem_edgeSet]
  · ext e; induction e using Sym2.ind with | _ u v => simp [toFun, invFun, Subgraph.mem_edgeSet]

/-- For any finite simple graph `G`, `G.perfectMatchingCount` equals `Nat.card` of the subtype
of perfect matching subgraphs. -/
theorem perfectMatchingCount_eq_natCard_isPerfectMatching {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    G.perfectMatchingCount = Nat.card {M : Subgraph G // M.IsPerfectMatching} := by
  classical
  rcases Nat.even_or_odd (Fintype.card V) with heven | hodd
  · rw [G.perfectMatchingCount_of_even heven, edgeMatchingCount_eq_card_edgeMatchings,
      ← Fintype.card_coe, Nat.card_eq_fintype_card]
    exact (Fintype.card_congr (isPerfectMatchingEquivEdgeMatchings G heven)).symm
  · rw [G.perfectMatchingCount_of_odd hodd]
    have hempty : IsEmpty {M : Subgraph G // M.IsPerfectMatching} :=
      ⟨fun ⟨_, hM⟩ ↦ Nat.not_even_iff_odd.mpr hodd hM.even_card⟩
    rw [Nat.card_of_isEmpty]

/-- For any finite simple graph `G`, `G.perfectMatchingCount` equals `Fintype.card` of the
subtype of perfect matching subgraphs. -/
theorem perfectMatchingCount_eq_card_isPerfectMatching {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype {M : Subgraph G // M.IsPerfectMatching}] :
    G.perfectMatchingCount = Fintype.card {M : Subgraph G // M.IsPerfectMatching} := by
  rw [perfectMatchingCount_eq_natCard_isPerfectMatching, Nat.card_eq_fintype_card]

/-- Equivalence between perfect matchings of a bipartite graph `G` with covering bipartition
`X ∪ Y = Set.univ` and adjacency-preserving bijections `X ≃ Y`. -/
noncomputable def IsBipartiteWith.perfectMatchingEquiv {V : Type*} {G : SimpleGraph V}
    {X Y : Set V} (hbip : G.IsBipartiteWith X Y) (hcover : X ∪ Y = Set.univ) :
    {M : Subgraph G // M.IsPerfectMatching} ≃ {f : X ≃ Y // ∀ x : X, G.Adj x.val (f x).val} := by
  classical
  let toFun : {M : Subgraph G // M.IsPerfectMatching} →
      {f : X ≃ Y // ∀ x : X, G.Adj x.val (f x).val} := fun ⟨M, hM⟩ ↦ by
    have huniq := Subgraph.isPerfectMatching_iff.mp hM
    let fwd : X → Y := fun x ↦
      ⟨(huniq x.val).choose,
        hbip.mem_of_mem_adj x.property (M.adj_sub (huniq x.val).choose_spec.1)⟩
    let bwd : Y → X := fun y ↦
      ⟨(huniq y.val).choose,
        hbip.mem_of_mem_adj' y.property (M.adj_sub (huniq y.val).choose_spec.1).symm⟩
    refine ⟨⟨fwd, bwd, fun x ↦ Subtype.ext ?_, fun y ↦ Subtype.ext ?_⟩,
      fun x ↦ M.adj_sub (huniq x.val).choose_spec.1⟩
    · exact (huniq (fwd x).val).unique (huniq (fwd x).val).choose_spec.1
        (huniq x.val).choose_spec.1.symm
    · exact (huniq (bwd y).val).unique (huniq (bwd y).val).choose_spec.1
        (huniq y.val).choose_spec.1.symm
  let invFun : {f : X ≃ Y // ∀ x : X, G.Adj x.val (f x).val} →
      {M : Subgraph G // M.IsPerfectMatching} := fun ⟨f, hf⟩ ↦ by
    let M : Subgraph G :=
      { verts := Set.univ
        Adj := fun u v ↦
          (∃ hu : u ∈ X, (f ⟨u, hu⟩).val = v) ∨ (∃ hv : v ∈ X, (f ⟨v, hv⟩).val = u)
        adj_sub := fun {u v} h ↦ h.elim (fun ⟨hu, heq⟩ ↦ heq ▸ hf ⟨u, hu⟩)
          (fun ⟨hv, heq⟩ ↦ heq ▸ (hf ⟨v, hv⟩).symm)
        edge_vert := fun _ ↦ Set.mem_univ _
        symm.symm := fun _ _ h ↦ h.symm }
    refine ⟨M, Subgraph.isPerfectMatching_iff.mpr fun v ↦ ?_⟩
    rcases Set.mem_union _ _ _ |>.mp (hcover.symm ▸ Set.mem_univ v) with hvX | hvY
    · refine ⟨(f ⟨v, hvX⟩).val, Or.inl ⟨hvX, rfl⟩, fun w hw ↦ ?_⟩
      rcases hw with ⟨_, rfl⟩ | ⟨hwX, heq⟩
      · rfl
      · exact False.elim (Set.disjoint_left.mp hbip.disjoint hvX (heq ▸ (f ⟨w, hwX⟩).property))
    · refine ⟨(f.symm ⟨v, hvY⟩).val, Or.inr ⟨(f.symm ⟨v, hvY⟩).property, by simp⟩,
        fun w hw ↦ ?_⟩
      rcases hw with ⟨hvX, _⟩ | ⟨hwX, heq⟩
      · exact False.elim (Set.disjoint_left.mp hbip.disjoint hvX hvY)
      · have hsub : f ⟨w, hwX⟩ = ⟨v, hvY⟩ := Subtype.ext heq
        exact congrArg Subtype.val (f.eq_symm_apply.mpr hsub)
  refine ⟨toFun, invFun, fun ⟨M, hM⟩ ↦ Subtype.ext ?_, fun ⟨f, hf⟩ ↦ Subtype.ext ?_⟩
  · apply Subgraph.ext hM.2.verts_eq_univ.symm; funext u v; apply propext
    have huniq := Subgraph.isPerfectMatching_iff.mp hM
    refine ⟨?_, fun huv ↦ ?_⟩
    · rintro (⟨_, rfl⟩ | ⟨_, rfl⟩)
      · exact (huniq u).choose_spec.1
      · exact (huniq v).choose_spec.1.symm
    · rcases hbip.mem_of_adj (M.adj_sub huv) with ⟨huX, _⟩ | ⟨_, hvX⟩
      · exact Or.inl ⟨huX, (huniq u).unique (huniq u).choose_spec.1 huv⟩
      · exact Or.inr ⟨hvX, (huniq v).unique (huniq v).choose_spec.1 huv.symm⟩
  · ext x; have huniq := Subgraph.isPerfectMatching_iff.mp (invFun ⟨f, hf⟩).property
    exact (huniq x.val).unique (huniq x.val).choose_spec.1 (Or.inl ⟨x.property, rfl⟩)

@[simp]
theorem IsBipartiteWith.perfectMatchingEquiv_symm_adj {V : Type*} {G : SimpleGraph V}
    {X Y : Set V} (hbip : G.IsBipartiteWith X Y) (hcover : X ∪ Y = Set.univ)
    (f : {f : X ≃ Y // ∀ x : X, G.Adj x.val (f x).val}) (x : X) (y : Y) :
    ((hbip.perfectMatchingEquiv hcover).symm f).val.Adj x.val y.val ↔ f.val x = y := by
  constructor
  · intro hadj
    rcases hadj with ⟨hx, hxy⟩ | ⟨hy, _⟩
    · exact Subtype.ext hxy
    · exact False.elim (Set.disjoint_left.mp hbip.disjoint hy y.property)
  · intro hxy
    exact Or.inl ⟨x.property, congrArg Subtype.val hxy⟩

/-- For a finite bipartite graph `G` with covering parts `(X : Set V) ∪ (Y : Set V) = Set.univ`,
`G.perfectMatchingCount` equals `Nat.card {f : X ≃ Y // ∀ x : X, G.Adj x.val (f x).val}`. -/
theorem IsBipartiteWith.perfectMatchingCount_eq_natCard_bipartiteEquiv {V : Type*} [Fintype V]
    {G : SimpleGraph V} {X Y : Set V} (hbip : G.IsBipartiteWith X Y) (hcover : X ∪ Y = Set.univ) :
    G.perfectMatchingCount = Nat.card {f : X ≃ Y // ∀ x : X, G.Adj x.val (f x).val} := by
  rw [perfectMatchingCount_eq_natCard_isPerfectMatching]
  exact Nat.card_congr (hbip.perfectMatchingEquiv hcover)

/-- For a finite bipartite graph `G` with `X ∪ Y = Finset.univ`,
`Fintype.card {M : Subgraph G // M.IsPerfectMatching}` equals
`Fintype.card {f : X ≃ Y // ∀ x : X, G.Adj x.val (f x).val}`. -/
theorem IsBipartiteWith.card_isPerfectMatching_eq_card_bipartiteEquiv {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {X Y : Finset V}
    (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V)) (hcover : X ∪ Y = Finset.univ)
    [Fintype {M : Subgraph G // M.IsPerfectMatching}]
    [Fintype {f : X ≃ Y // ∀ x : X, G.Adj x.val (f x).val}] :
    Fintype.card {M : Subgraph G // M.IsPerfectMatching} =
      Fintype.card {f : X ≃ Y // ∀ x : X, G.Adj x.val (f x).val} := by
  have hcov : (X : Set V) ∪ (Y : Set V) = Set.univ := by
    rw [← Finset.coe_union, hcover, Finset.coe_univ]
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (hbip.perfectMatchingEquiv hcov)

/-- For a finite bipartite graph `G` with `X ∪ Y = Finset.univ`, `G.perfectMatchingCount` equals
`Fintype.card {f : X ≃ Y // ∀ x : X, G.Adj x.val (f x).val}`. -/
theorem IsBipartiteWith.perfectMatchingCount_eq_card_bipartiteEquiv {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {X Y : Finset V}
    (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V)) (hcover : X ∪ Y = Finset.univ)
    [Fintype {f : X ≃ Y // ∀ x : X, G.Adj x.val (f x).val}] :
    G.perfectMatchingCount = Fintype.card {f : X ≃ Y // ∀ x : X, G.Adj x.val (f x).val} := by
  have hcov : (X : Set V) ∪ (Y : Set V) = Set.univ := by
    rw [← Finset.coe_union, hcover, Finset.coe_univ]
  rw [hbip.perfectMatchingCount_eq_natCard_bipartiteEquiv hcov, Nat.card_eq_fintype_card]
  exact Fintype.card_congr (Equiv.refl _)

/-- The `n × n` `{0, 1}`-biadjacency matrix of `G` with respect to vertex indexings
`eX : Fin n ≃ X` and `eY : Fin n ≃ Y`. -/
noncomputable def biadjacencyMatrix (R : Type*) [Zero R] [One R] {V : Type*} {n : ℕ}
    (G : SimpleGraph V) {X Y : Set V} (eX : Fin n ≃ X) (eY : Fin n ≃ Y) :
    Matrix (Fin n) (Fin n) R := by
  classical exact Matrix.of fun i j ↦ if G.Adj (eX i).val (eY j).val then 1 else 0

theorem biadjacencyMatrix_def (R : Type*) [Zero R] [One R] {V : Type*} {n : ℕ}
    (G : SimpleGraph V) {X Y : Set V} (eX : Fin n ≃ X) (eY : Fin n ≃ Y) :
    G.biadjacencyMatrix R eX eY =
      @Matrix.of (Fin n) (Fin n) R fun i j ↦
        @ite R (G.Adj (eX i).val (eY j).val) (Classical.propDecidable _) 1 0 := rfl

@[simp]
theorem biadjacencyMatrix_apply_of_adj (R : Type*) [Zero R] [One R] {V : Type*} {n : ℕ}
    (G : SimpleGraph V) {X Y : Set V} (eX : Fin n ≃ X) (eY : Fin n ≃ Y) {i j : Fin n}
    (hadj : G.Adj (eX i).val (eY j).val) :
    G.biadjacencyMatrix R eX eY i j = 1 := by
  classical exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hadj)

@[simp]
theorem biadjacencyMatrix_apply_of_not_adj (R : Type*) [Zero R] [One R] {V : Type*} {n : ℕ}
    (G : SimpleGraph V) {X Y : Set V} (eX : Fin n ≃ X) (eY : Fin n ≃ Y) {i j : Fin n}
    (hadj : ¬ G.Adj (eX i).val (eY j).val) :
    G.biadjacencyMatrix R eX eY i j = 0 := by
  classical exact ite_eq_right_iff.mpr fun h ↦ False.elim (hadj h)

theorem biadjacencyMatrix_apply_eq_ite (R : Type*) [Zero R] [One R] {V : Type*} {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] {X Y : Set V} (eX : Fin n ≃ X) (eY : Fin n ≃ Y)
    (i j : Fin n) :
    G.biadjacencyMatrix R eX eY i j = if G.Adj (eX i).val (eY j).val then 1 else 0 := by
  by_cases h : G.Adj (eX i).val (eY j).val <;> simp [h]

theorem biadjacencyMatrix_nonneg {V : Type*} {n : ℕ} (G : SimpleGraph V) {X Y : Set V}
    (eX : Fin n ≃ X) (eY : Fin n ≃ Y) (i j : Fin n) :
    0 ≤ G.biadjacencyMatrix ℝ eX eY i j := by
  classical by_cases h : G.Adj (eX i).val (eY j).val <;> simp [h]

/-- The permanent of `G.biadjacencyMatrix R eX eY` equals the number of adjacency-preserving
bijections `X ≃ Y` (cast to `R`). -/
theorem permanent_biadjacencyMatrix (R : Type*) [CommSemiring R] {V : Type*} {n : ℕ}
    (G : SimpleGraph V) {X Y : Set V} (eX : Fin n ≃ X) (eY : Fin n ≃ Y)
    [Fintype {f : X ≃ Y // ∀ x : X, G.Adj x.val (f x).val}] :
    (G.biadjacencyMatrix R eX eY).permanent =
      (Fintype.card {f : X ≃ Y // ∀ x : X, G.Adj x.val (f x).val} : R) := by
  classical
  rw [← Matrix.permanent_transpose, Matrix.permanent]
  simp only [Matrix.transpose_apply]
  have heqv : {σ : Equiv.Perm (Fin n) // ∀ i : Fin n, G.Adj (eX i).val (eY (σ i)).val} ≃
      {f : X ≃ Y // ∀ x : X, G.Adj x.val (f x).val} :=
    { toFun := fun ⟨σ, hσ⟩ ↦ ⟨(eX.symm.trans σ).trans eY, fun x ↦ by
        simpa using hσ (eX.symm x)⟩
      invFun := fun ⟨f, hf⟩ ↦ ⟨(eX.trans f).trans eY.symm, fun i ↦ by
        simpa using hf (eX i)⟩
      left_inv := fun ⟨σ, _⟩ ↦ Subtype.ext (Equiv.ext fun i ↦ by simp)
      right_inv := fun ⟨f, _⟩ ↦ Subtype.ext (Equiv.ext fun x ↦ by simp) }
  have hsum : (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, G.biadjacencyMatrix R eX eY i (σ i)) =
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        ∀ i : Fin n, G.Adj (eX i).val (eY (σ i)).val).card : R) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases hσ : ∀ i : Fin n, G.Adj (eX i).val (eY (σ i)).val
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hσ), Nat.cast_one]
      exact Finset.prod_eq_one fun i _ ↦ biadjacencyMatrix_apply_of_adj R G eX eY (hσ i)
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hσ h), Nat.cast_zero]
      push Not at hσ
      obtain ⟨i, hi⟩ := hσ
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (biadjacencyMatrix_apply_of_not_adj R G eX eY hi)
  rw [hsum]
  congr 1
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr heqv

/-- For a balanced bipartite graph `G` with `X ∪ Y = Finset.univ` and indexings `eX : Fin n ≃ X`
and `eY : Fin n ≃ Y`, `(G.perfectMatchingCount : R) = (G.biadjacencyMatrix R eX eY).permanent`. -/
theorem IsBipartiteWith.perfectMatchingCount_eq_permanent_biadjacencyMatrix
    (R : Type*) [CommSemiring R] {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X Y : Finset V} {n : ℕ}
    (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V)) (hcover : X ∪ Y = Finset.univ)
    (eX : Fin n ≃ (X : Set V)) (eY : Fin n ≃ (Y : Set V)) :
    (G.perfectMatchingCount : R) = (G.biadjacencyMatrix R eX eY).permanent := by
  classical
  have hcov : (X : Set V) ∪ (Y : Set V) = Set.univ := by
    rw [← Finset.coe_union, hcover, Finset.coe_univ]
  rw [hbip.perfectMatchingCount_eq_natCard_bipartiteEquiv hcov, Nat.card_eq_fintype_card,
    permanent_biadjacencyMatrix]

/-- For a balanced bipartite graph `G` with `X ∪ Y = Finset.univ` and indexings `eX : Fin n ≃ X`
and `eY : Fin n ≃ Y`, `(Fintype.card {M : Subgraph G // M.IsPerfectMatching} : R)` equals
`(G.biadjacencyMatrix R eX eY).permanent`. -/
theorem IsBipartiteWith.card_isPerfectMatching_eq_permanent_biadjacencyMatrix
    (R : Type*) [CommSemiring R] {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X Y : Finset V} {n : ℕ}
    (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V)) (hcover : X ∪ Y = Finset.univ)
    (eX : Fin n ≃ (X : Set V)) (eY : Fin n ≃ (Y : Set V))
    [Fintype {M : Subgraph G // M.IsPerfectMatching}] :
    (Fintype.card {M : Subgraph G // M.IsPerfectMatching} : R) =
      (G.biadjacencyMatrix R eX eY).permanent := by
  rw [← perfectMatchingCount_eq_card_isPerfectMatching G,
    hbip.perfectMatchingCount_eq_permanent_biadjacencyMatrix R hcover eX eY]

/-- Row sum of `G.biadjacencyMatrix ℝ eX eY` equals the degree of `eX i`. -/
theorem IsBipartiteWith.sum_biadjacencyMatrix_row {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X Y : Finset V} {n : ℕ}
    (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V))
    (eX : Fin n ≃ (X : Set V)) (eY : Fin n ≃ (Y : Set V)) (i : Fin n) :
    ∑ j : Fin n, G.biadjacencyMatrix ℝ eX eY i j = (G.degree (eX i).val : ℝ) := by
  rw [← G.card_neighborFinset_eq_degree, isBipartiteWith_neighborFinset hbip (eX i).property]
  have hsum : ∑ j : Fin n, G.biadjacencyMatrix ℝ eX eY i j =
      ((Finset.univ.filter fun j : Fin n ↦ G.Adj (eX i).val (eY j).val).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [biadjacencyMatrix_apply_eq_ite]
    split_ifs <;> simp
  rw [hsum]
  congr 1
  exact Finset.card_bij (fun j _ ↦ (eY j).val)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨(eY j).property, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ _ _ h ↦ eY.injective (Subtype.ext h))
    (fun y hy ↦ by
      obtain ⟨hyY, hadj⟩ := Finset.mem_filter.mp hy
      exact ⟨eY.symm ⟨y, hyY⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hadj⟩,
        by simp⟩)

/-- Column sum of `G.biadjacencyMatrix ℝ eX eY` equals the degree of `eY j`. -/
theorem IsBipartiteWith.sum_biadjacencyMatrix_col {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X Y : Finset V} {n : ℕ}
    (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V))
    (eX : Fin n ≃ (X : Set V)) (eY : Fin n ≃ (Y : Set V)) (j : Fin n) :
    ∑ i : Fin n, G.biadjacencyMatrix ℝ eX eY i j = (G.degree (eY j).val : ℝ) := by
  rw [← G.card_neighborFinset_eq_degree, isBipartiteWith_neighborFinset' hbip (eY j).property]
  have hsum : ∑ i : Fin n, G.biadjacencyMatrix ℝ eX eY i j =
      ((Finset.univ.filter fun i : Fin n ↦ G.Adj (eX i).val (eY j).val).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [biadjacencyMatrix_apply_eq_ite]
    split_ifs <;> simp
  rw [hsum]
  congr 1
  exact Finset.card_bij (fun i _ ↦ (eX i).val)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨(eX i).property, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ eX.injective (Subtype.ext h))
    (fun x hx ↦ by
      obtain ⟨hxX, hadj⟩ := Finset.mem_filter.mp hx
      exact ⟨eX.symm ⟨x, hxX⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hadj⟩,
        by simp⟩)

/-- Scaling the biadjacency matrix of a positive `r`-regular bipartite graph by `(r : ℝ)⁻¹` yields
a doubly stochastic matrix. -/
theorem IsBipartiteWith.inv_smul_biadjacencyMatrix_mem_doublyStochastic {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {n r : ℕ}
    (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V))
    (eX : Fin n ≃ (X : Set V)) (eY : Fin n ≃ (Y : Set V))
    (hreg : G.IsRegularOfDegree r) (hr : 0 < r) :
    (r : ℝ)⁻¹ • G.biadjacencyMatrix ℝ eX eY ∈ doublyStochastic ℝ (Fin n) := by
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j ↦ mul_nonneg (inv_nonneg.mpr hrpos.le) (biadjacencyMatrix_nonneg G eX eY i j),
    fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      hbip.sum_biadjacencyMatrix_row eX eY i, hreg (eX i).val]
    exact inv_mul_cancel₀ hrpos.ne'
  · simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      hbip.sum_biadjacencyMatrix_col eX eY j, hreg (eY j).val]
    exact inv_mul_cancel₀ hrpos.ne'

end Bridges

/-! ### 3. Extremal Regular Bipartite Perfect-Matching Functions -/

section Extremal

/-- Minimum number of perfect matchings over all `r`-regular balanced bipartite graphs on
`Fin n ⊕ Fin n` with bipartition `(Set.range Sum.inl, Set.range Sum.inr)` (defaulting to `0` if
none exists, i.e., when `n > 0` and `r > n`). -/
noncomputable def minBipartitePerfectMatchings (n r : ℕ) : ℕ :=
  sInf { k : ℕ | ∃ (G : SimpleGraph (Fin n ⊕ Fin n)) (_ : DecidableRel G.Adj),
    G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
      G.IsRegularOfDegree r ∧ G.perfectMatchingCount = k }

theorem minBipartitePerfectMatchings_def (n r : ℕ) :
    minBipartitePerfectMatchings n r =
      sInf { k : ℕ | ∃ (G : SimpleGraph (Fin n ⊕ Fin n)) (_ : DecidableRel G.Adj),
        G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
          G.IsRegularOfDegree r ∧ G.perfectMatchingCount = k } := rfl

/-- Maximum number of perfect matchings over all `r`-regular balanced bipartite graphs on
`Fin n ⊕ Fin n` with bipartition `(Set.range Sum.inl, Set.range Sum.inr)` (defaulting to `0` if
none exists, i.e., when `n > 0` and `r > n`). -/
noncomputable def maxBipartitePerfectMatchings (n r : ℕ) : ℕ :=
  sSup { k : ℕ | ∃ (G : SimpleGraph (Fin n ⊕ Fin n)) (_ : DecidableRel G.Adj),
    G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
      G.IsRegularOfDegree r ∧ G.perfectMatchingCount = k }

theorem maxBipartitePerfectMatchings_def (n r : ℕ) :
    maxBipartitePerfectMatchings n r =
      sSup { k : ℕ | ∃ (G : SimpleGraph (Fin n ⊕ Fin n)) (_ : DecidableRel G.Adj),
        G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
          G.IsRegularOfDegree r ∧ G.perfectMatchingCount = k } := rfl

private lemma isBipartiteWith_le_completeBipartiteGraph {n : ℕ}
    {G : SimpleGraph (Fin n ⊕ Fin n)}
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    G ≤ completeBipartiteGraph (Fin n) (Fin n) := by
  intro u v huv
  rcases hbip.mem_of_adj huv with ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ | ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- Every bipartite graph on `Fin n ⊕ Fin n` with bipartition
`(Set.range Sum.inl, Set.range Sum.inr)` has at most `n!` perfect matchings. -/
theorem perfectMatchingCount_le_factorial_of_isBipartiteWith {n : ℕ}
    {G : SimpleGraph (Fin n ⊕ Fin n)}
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    G.perfectMatchingCount ≤ n.factorial := by
  have heven : Even (Fintype.card (Fin n ⊕ Fin n)) := ⟨n, by simp⟩
  rw [G.perfectMatchingCount_of_even heven, ← perfectMatchingCount_completeBipartiteGraph n,
    (completeBipartiteGraph (Fin n) (Fin n)).perfectMatchingCount_of_even heven]
  exact edgeMatchingCount_mono (isBipartiteWith_le_completeBipartiteGraph hbip) _

private lemma bddAbove_bipartiteRegularPerfectMatchings (n r : ℕ) :
    BddAbove { k : ℕ | ∃ (G : SimpleGraph (Fin n ⊕ Fin n)) (_ : DecidableRel G.Adj),
      G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
        G.IsRegularOfDegree r ∧ G.perfectMatchingCount = k } := by
  refine ⟨n.factorial, ?_⟩
  rintro k ⟨G, _, hbip, _, rfl⟩
  exact perfectMatchingCount_le_factorial_of_isBipartiteWith hbip

private lemma nonempty_bipartiteRegularPerfectMatchings {n r : ℕ} (hr : r ≤ n) :
    { k : ℕ | ∃ (G : SimpleGraph (Fin n ⊕ Fin n)) (_ : DecidableRel G.Adj),
      G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
        G.IsRegularOfDegree r ∧ G.perfectMatchingCount = k }.Nonempty := by
  obtain ⟨G, hdec, hbip, hreg⟩ := exists_isBipartiteWith_isRegularOfDegree hr
  exact ⟨G.perfectMatchingCount, G, hdec, hbip, hreg, rfl⟩

private lemma isBipartiteWith_sum_map {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    G.IsBipartiteWith
      ((Finset.univ.map Function.Embedding.inl : Finset (Fin n ⊕ Fin n)) :
        Set (Fin n ⊕ Fin n))
      ((Finset.univ.map Function.Embedding.inr : Finset (Fin n ⊕ Fin n)) :
        Set (Fin n ⊕ Fin n)) := by
  convert hbip using 1 <;> (ext u; cases u <;> simp)

private lemma sum_map_inl_union_inr (n : ℕ) :
    (Finset.univ.map Function.Embedding.inl : Finset (Fin n ⊕ Fin n)) ∪
      Finset.univ.map Function.Embedding.inr = Finset.univ := by
  ext u; cases u <;> simp

private lemma exists_iso_sum_of_isBipartiteWith {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {n r : ℕ}
    (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V)) (hcover : X ∪ Y = Finset.univ)
    (hX : X.card = n) (hY : Y.card = n) (hreg : G.IsRegularOfDegree r) :
    ∃ (H : SimpleGraph (Fin n ⊕ Fin n)) (_ : DecidableRel H.Adj),
      H.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
        H.IsRegularOfDegree r ∧ H.perfectMatchingCount = G.perfectMatchingCount := by
  classical
  have hdisj : Disjoint X Y := Finset.disjoint_coe.mp hbip.disjoint
  let eX : Fin n ≃ X := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hX])).symm
  let eY : Fin n ≃ Y := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hY])).symm
  let e : Fin n ⊕ Fin n ≃ V :=
    { toFun := Sum.elim (fun i ↦ (eX i).val) (fun j ↦ (eY j).val)
      invFun := fun v ↦
        if hv : v ∈ X then Sum.inl (eX.symm ⟨v, hv⟩)
        else Sum.inr (eY.symm
          ⟨v, (Finset.mem_union.mp (hcover.symm ▸ Finset.mem_univ v)).resolve_left hv⟩)
      left_inv := fun u ↦ by
        cases u with
        | inl i => simp [(eX i).property]
        | inr j =>
          have hnot : (eY j).val ∉ X := Finset.disjoint_right.mp hdisj (eY j).property
          simp [hnot]
      right_inv := fun v ↦ by
        by_cases hv : v ∈ X <;> simp [hv] }
  let H : SimpleGraph (Fin n ⊕ Fin n) := G.comap e
  let iso : H ≃g G := ⟨e, fun {_ _} ↦ Iff.rfl⟩
  have hbipH : H.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
    refine ⟨Set.disjoint_left.mpr ?_, fun u v hadj ↦ ?_⟩
    · rintro _ ⟨_, rfl⟩ ⟨_, h⟩; exact Sum.inl_ne_inr h.symm
    · cases u with
      | inl i =>
        cases v with
        | inl j =>
          exact False.elim (Finset.disjoint_left.mp hdisj (eX j).property
            (hbip.mem_of_mem_adj (eX i).property
              (show G.Adj (eX i).val (eX j).val from hadj)))
        | inr j => exact Or.inl ⟨Set.mem_range_self _, Set.mem_range_self _⟩
      | inr i =>
        cases v with
        | inl j => exact Or.inr ⟨Set.mem_range_self _, Set.mem_range_self _⟩
        | inr j =>
          exact False.elim (Finset.disjoint_right.mp hdisj (eY j).property
            (hbip.mem_of_mem_adj' (eY i).property
              (show G.Adj (eY j).val (eY i).val from hadj.symm)))
  have hregH : H.IsRegularOfDegree r := fun u ↦ by
    rw [← H.card_neighborSet_eq_degree, ← hreg (e u), ← G.card_neighborSet_eq_degree]
    let neqv : H.neighborSet u ≃ G.neighborSet (e u) :=
      { toFun := fun ⟨v, hv⟩ ↦ ⟨e v, hv⟩
        invFun := fun ⟨w, hw⟩ ↦ ⟨e.symm w, by simpa [H] using hw⟩
        left_inv := fun ⟨_, _⟩ ↦ by simp
        right_inv := fun ⟨_, _⟩ ↦ by simp }
    exact Fintype.card_congr neqv
  have hpmH : H.perfectMatchingCount = G.perfectMatchingCount := by
    have hcard : Fintype.card (Fin n ⊕ Fin n) = Fintype.card V := Fintype.card_congr e
    rcases Nat.even_or_odd (Fintype.card V) with heven | hodd
    · rw [H.perfectMatchingCount_of_even (hcard ▸ heven), G.perfectMatchingCount_of_even heven,
        hcard, iso.edgeMatchingCount_eq]
    · rw [H.perfectMatchingCount_of_odd (hcard ▸ hodd), G.perfectMatchingCount_of_odd hodd]
  exact ⟨H, inferInstance, hbipH, hregH, hpmH⟩

/-- Any `r`-regular balanced bipartite graph on `n + n` vertices has at least
`minBipartitePerfectMatchings n r` perfect matchings. -/
theorem IsBipartiteWith.minBipartitePerfectMatchings_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {n r : ℕ}
    (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V)) (hcover : X ∪ Y = Finset.univ)
    (hX : X.card = n) (hY : Y.card = n) (hreg : G.IsRegularOfDegree r) :
    minBipartitePerfectMatchings n r ≤ G.perfectMatchingCount := by
  obtain ⟨H, hdec, hbipH, hregH, hpmH⟩ :=
    exists_iso_sum_of_isBipartiteWith hbip hcover hX hY hreg
  rw [minBipartitePerfectMatchings_def, ← hpmH]
  exact Nat.sInf_le ⟨H, hdec, hbipH, hregH, rfl⟩

/-- Any `r`-regular balanced bipartite graph on `n + n` vertices has at most
`maxBipartitePerfectMatchings n r` perfect matchings. -/
theorem IsBipartiteWith.le_maxBipartitePerfectMatchings {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {n r : ℕ}
    (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V)) (hcover : X ∪ Y = Finset.univ)
    (hX : X.card = n) (hY : Y.card = n) (hreg : G.IsRegularOfDegree r) :
    G.perfectMatchingCount ≤ maxBipartitePerfectMatchings n r := by
  obtain ⟨H, hdec, hbipH, hregH, hpmH⟩ :=
    exists_iso_sum_of_isBipartiteWith hbip hcover hX hY hreg
  rw [maxBipartitePerfectMatchings_def, ← hpmH]
  exact le_csSup (bddAbove_bipartiteRegularPerfectMatchings n r) ⟨H, hdec, hbipH, hregH, rfl⟩

/-- When `r ≤ n`, `minBipartitePerfectMatchings n r` is attained by some `r`-regular balanced
bipartite graph on `Fin n ⊕ Fin n`. -/
theorem exists_eq_minBipartitePerfectMatchings {n r : ℕ} (hr : r ≤ n) :
    ∃ (G : SimpleGraph (Fin n ⊕ Fin n)) (_ : DecidableRel G.Adj),
      G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
        G.IsRegularOfDegree r ∧ G.perfectMatchingCount = minBipartitePerfectMatchings n r := by
  rw [minBipartitePerfectMatchings_def]
  exact Nat.sInf_mem (nonempty_bipartiteRegularPerfectMatchings hr)

/-- When `r ≤ n`, `maxBipartitePerfectMatchings n r` is attained by some `r`-regular balanced
bipartite graph on `Fin n ⊕ Fin n`. -/
theorem exists_eq_maxBipartitePerfectMatchings {n r : ℕ} (hr : r ≤ n) :
    ∃ (G : SimpleGraph (Fin n ⊕ Fin n)) (_ : DecidableRel G.Adj),
      G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
        G.IsRegularOfDegree r ∧ G.perfectMatchingCount = maxBipartitePerfectMatchings n r := by
  rw [maxBipartitePerfectMatchings_def]
  exact Nat.sSup_mem (nonempty_bipartiteRegularPerfectMatchings hr)
    (bddAbove_bipartiteRegularPerfectMatchings n r)

/-- When `r ≤ n`, `minBipartitePerfectMatchings n r ≤ maxBipartitePerfectMatchings n r`. -/
theorem minBipartitePerfectMatchings_le_max {n r : ℕ} (hr : r ≤ n) :
    minBipartitePerfectMatchings n r ≤ maxBipartitePerfectMatchings n r := by
  obtain ⟨G, hdec, hbip, hreg, hpm⟩ := exists_eq_minBipartitePerfectMatchings hr
  rw [← hpm, maxBipartitePerfectMatchings_def]
  exact le_csSup (bddAbove_bipartiteRegularPerfectMatchings n r) ⟨G, hdec, hbip, hreg, rfl⟩

end Extremal

/-! ### 4. Egorychev–Falikman Lower Bound and Brégman–Minc Upper Bound -/

section RegularBounds

/-- **Egorychev–Falikman / van der Waerden Regular Bipartite Lower Bound**: every `r`-regular
balanced bipartite graph on `n + n` vertices satisfies `n! * (r / n)^n ≤ Φ(G)`. -/
theorem IsBipartiteWith.factorial_mul_div_pow_le_perfectMatchingCount
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} {n r : ℕ} (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V))
    (hcover : X ∪ Y = Finset.univ) (hX : X.card = n) (hY : Y.card = n)
    (hreg : G.IsRegularOfDegree r) :
    (n.factorial : ℝ) * ((r : ℝ) / (n : ℝ)) ^ n ≤ (G.perfectMatchingCount : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hcard0 : Fintype.card V = 0 := by
      rw [← Finset.card_univ, ← hcover,
        Finset.card_union_of_disjoint (Finset.disjoint_coe.mp hbip.disjoint), hX, hY]
    rw [G.perfectMatchingCount_of_even (hcard0 ▸ Even.zero)]
    simp [hcard0]
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [Nat.cast_zero, zero_div, zero_pow hn.ne', mul_zero]
      exact Nat.cast_nonneg _
    · let eX : Fin n ≃ (X : Set V) :=
        (Fintype.equivFinOfCardEq (by simp [hX])).symm
      let eY : Fin n ≃ (Y : Set V) :=
        (Fintype.equivFinOfCardEq (by simp [hY])).symm
      let B : Matrix (Fin n) (Fin n) ℝ := G.biadjacencyMatrix ℝ eX eY
      let D : Matrix (Fin n) (Fin n) ℝ := (r : ℝ)⁻¹ • B
      have hD : D ∈ doublyStochastic ℝ (Fin n) :=
        hbip.inv_smul_biadjacencyMatrix_mem_doublyStochastic eX eY hreg hr
      have hvdw := Matrix.permanent_ge_factorial_div_pow_of_mem_doublyStochastic hD
      rw [Fintype.card_fin, Matrix.permanent_smul, Fintype.card_fin] at hvdw
      have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hmul := mul_le_mul_of_nonneg_left hvdw (pow_nonneg hrpos.le n)
      have hlhs : (r : ℝ) ^ n * ((n.factorial : ℝ) / (n : ℝ) ^ n) =
          (n.factorial : ℝ) * ((r : ℝ) / (n : ℝ)) ^ n := by
        rw [div_pow]; field_simp [hn0]
      have hrhs : (r : ℝ) ^ n * ((r : ℝ)⁻¹ ^ n * B.permanent) = B.permanent := by
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hrpos.ne', one_pow, one_mul]
      rw [hlhs, hrhs,
        ← hbip.perfectMatchingCount_eq_permanent_biadjacencyMatrix ℝ hcover eX eY] at hmul
      exact hmul

/-- Lower bound on `minBipartitePerfectMatchings n r` via the Egorychev–Falikman / van der
Waerden theorem. -/
theorem factorial_mul_div_pow_le_minBipartitePerfectMatchings {n r : ℕ} (hr : r ≤ n) :
    (n.factorial : ℝ) * ((r : ℝ) / (n : ℝ)) ^ n ≤ (minBipartitePerfectMatchings n r : ℝ) := by
  obtain ⟨G, _, hbip, hreg, hpm⟩ := exists_eq_minBipartitePerfectMatchings hr
  rw [← hpm]
  exact (isBipartiteWith_sum_map hbip).factorial_mul_div_pow_le_perfectMatchingCount
    (sum_map_inl_union_inr n) (by simp) (by simp) hreg

/-- **Brégman–Minc Regular Bipartite Upper Bound (guarded weight form)**: every `r`-regular
balanced bipartite graph with left part `X` of cardinality `n` and `X ∪ Y = Finset.univ` satisfies
`Φ(G) ≤ (Real.bregmanWeight r) ^ n`. -/
theorem IsBipartiteWith.perfectMatchingCount_le_bregmanWeight_pow
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} {n r : ℕ} (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V))
    (hcover : X ∪ Y = Finset.univ) (hX : X.card = n) (hreg : G.IsRegularOfDegree r) :
    (G.perfectMatchingCount : ℝ) ≤ Real.bregmanWeight r ^ n := by
  classical
  rw [perfectMatchingCount_eq_card_isPerfectMatching G]
  calc (Fintype.card {M : Subgraph G // M.IsPerfectMatching} : ℝ)
      ≤ ∏ x ∈ X, Real.bregmanWeight (G.degree x) :=
        card_perfectMatching_le_prod_bregmanWeight G hbip hcover
    _ = ∏ _x ∈ X, Real.bregmanWeight r :=
        Finset.prod_congr rfl fun x _ ↦ congrArg Real.bregmanWeight (hreg x)
    _ = Real.bregmanWeight r ^ n := by rw [Finset.prod_const, hX]

/-- **Brégman–Minc Regular Bipartite Upper Bound**: for `0 < r`, every `r`-regular balanced
bipartite graph with left part `X` of cardinality `n` and `X ∪ Y = Finset.univ` satisfies
`Φ(G) ≤ (r!)^{n / r}`. -/
theorem IsBipartiteWith.perfectMatchingCount_le_factorial_rpow
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} {n r : ℕ} (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V))
    (hcover : X ∪ Y = Finset.univ) (hX : X.card = n)
    (hreg : G.IsRegularOfDegree r) (hr : 0 < r) :
    (G.perfectMatchingCount : ℝ) ≤ (r.factorial : ℝ) ^ ((n : ℝ) / (r : ℝ)) := by
  refine (hbip.perfectMatchingCount_le_bregmanWeight_pow hcover hX hreg).trans_eq ?_
  rw [Real.bregmanWeight_of_pos hr, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
    one_div_mul_eq_div]

/-- Guarded upper bound on `maxBipartitePerfectMatchings n r` for all `n, r : ℕ`. -/
theorem maxBipartitePerfectMatchings_le_bregmanWeight_pow (n r : ℕ) :
    (maxBipartitePerfectMatchings n r : ℝ) ≤ Real.bregmanWeight r ^ n := by
  by_cases hne :
      { k : ℕ | ∃ (G : SimpleGraph (Fin n ⊕ Fin n)) (_ : DecidableRel G.Adj),
        G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
          G.IsRegularOfDegree r ∧ G.perfectMatchingCount = k }.Nonempty
  · obtain ⟨G, _, hbip, hreg, hpm⟩ :=
      Nat.sSup_mem hne (bddAbove_bipartiteRegularPerfectMatchings n r)
    rw [maxBipartitePerfectMatchings_def, ← hpm]
    exact (isBipartiteWith_sum_map hbip).perfectMatchingCount_le_bregmanWeight_pow
      (sum_map_inl_union_inr n) (by simp) hreg
  · rw [maxBipartitePerfectMatchings_def, Set.not_nonempty_iff_eq_empty.mp hne,
      sSup_empty, Nat.bot_eq_zero, Nat.cast_zero]
    exact pow_nonneg (Real.bregmanWeight_nonneg r) n

/-- Brégman–Minc upper bound on `maxBipartitePerfectMatchings n r` for `0 < r ≤ n`. -/
theorem maxBipartitePerfectMatchings_le_factorial_rpow {n r : ℕ} (hr0 : 0 < r) (hr : r ≤ n) :
    (maxBipartitePerfectMatchings n r : ℝ) ≤ (r.factorial : ℝ) ^ ((n : ℝ) / (r : ℝ)) := by
  obtain ⟨G, _, hbip, hreg, hpm⟩ := exists_eq_maxBipartitePerfectMatchings hr
  rw [← hpm]
  exact (isBipartiteWith_sum_map hbip).perfectMatchingCount_le_factorial_rpow
    (sum_map_inl_union_inr n) (by simp) hreg hr0

end RegularBounds

/-! ### 5. Base Cases, Sharpness, and Concrete Witnesses -/

section Witnesses

/-- Local decidable adjacency instance for `completeBipartiteGraph` in witness proofs. -/
local instance instDecidableRelCompleteBipartiteGraphRegularMatching (α β : Type*) :
    DecidableRel (completeBipartiteGraph α β).Adj := fun u v ↦ by
  cases u <;> cases v <;> simp only [completeBipartiteGraph_adj] <;> infer_instance

/-- Every `0`-regular balanced bipartite graph on `n + n` vertices with `0 < n` has `0` perfect
matchings. -/
theorem IsBipartiteWith.perfectMatchingCount_eq_zero_of_isRegularOfDegree_zero
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} {n : ℕ} (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V))
    (hcover : X ∪ Y = Finset.univ) (hX : X.card = n)
    (hreg : G.IsRegularOfDegree 0) (hn : 0 < n) :
    G.perfectMatchingCount = 0 := by
  have hle := hbip.perfectMatchingCount_le_bregmanWeight_pow hcover hX hreg
  rw [Real.bregmanWeight_zero, zero_pow hn.ne'] at hle
  exact Nat.eq_zero_of_le_zero (by exact_mod_cast hle)

/-- For `0 < n`, `minBipartitePerfectMatchings n 0 = 0`. -/
@[simp]
theorem minBipartitePerfectMatchings_zero_eq_zero {n : ℕ} (hn : 0 < n) :
    minBipartitePerfectMatchings n 0 = 0 := by
  have hle : minBipartitePerfectMatchings n 0 ≤ 0 := by
    have hbip := isBipartiteWith_sum_map (isBipartiteWith_circulantBipartiteGraph n 0)
    have hreg := isRegularOfDegree_circulantBipartiteGraph (Nat.zero_le n)
    have hpm : (circulantBipartiteGraph n 0).perfectMatchingCount = 0 :=
      hbip.perfectMatchingCount_eq_zero_of_isRegularOfDegree_zero (sum_map_inl_union_inr n)
        (by simp) hreg hn
    calc minBipartitePerfectMatchings n 0
        ≤ (circulantBipartiteGraph n 0).perfectMatchingCount :=
          hbip.minBipartitePerfectMatchings_le (sum_map_inl_union_inr n)
            (by simp) (by simp) hreg
      _ = 0 := hpm
  omega

/-- For `0 < n`, `maxBipartitePerfectMatchings n 0 = 0`. -/
@[simp]
theorem maxBipartitePerfectMatchings_zero_eq_zero {n : ℕ} (hn : 0 < n) :
    maxBipartitePerfectMatchings n 0 = 0 := by
  have hle := maxBipartitePerfectMatchings_le_bregmanWeight_pow n 0
  rw [Real.bregmanWeight_zero, zero_pow hn.ne'] at hle
  exact Nat.eq_zero_of_le_zero (by exact_mod_cast hle)

/-- When `n = r = 0`, `minBipartitePerfectMatchings 0 0 = 1`. -/
theorem minBipartitePerfectMatchings_zero_zero : minBipartitePerfectMatchings 0 0 = 1 := by
  obtain ⟨G, _, _, _, hpm⟩ := exists_eq_minBipartitePerfectMatchings (n := 0) (r := 0) le_rfl
  rw [← hpm, G.perfectMatchingCount_of_even (by simp),
    show Fintype.card (Fin 0 ⊕ Fin 0) / 2 = 0 by simp, edgeMatchingCount_zero]

/-- When `n = r = 0`, `maxBipartitePerfectMatchings 0 0 = 1`. -/
theorem maxBipartitePerfectMatchings_zero_zero : maxBipartitePerfectMatchings 0 0 = 1 := by
  obtain ⟨G, _, _, _, hpm⟩ := exists_eq_maxBipartitePerfectMatchings (n := 0) (r := 0) le_rfl
  rw [← hpm, G.perfectMatchingCount_of_even (by simp),
    show Fintype.card (Fin 0 ⊕ Fin 0) / 2 = 0 by simp, edgeMatchingCount_zero]

/-- Every `1`-regular balanced bipartite graph has a unique perfect matching (`Φ(G) = 1`). -/
theorem IsBipartiteWith.perfectMatchingCount_eq_one_of_isRegularOfDegree_one
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V))
    (hcover : X ∪ Y = Finset.univ) (hreg : G.IsRegularOfDegree 1) :
    G.perfectMatchingCount = 1 := by
  classical
  rw [hbip.perfectMatchingCount_eq_card_bipartiteEquiv hcover, Fintype.card_eq_one_iff]
  have hx_uniq : ∀ x : X, ∃! y : Y, G.Adj x.val y.val := fun x ↦ by
    have hcard : #(G.neighborFinset x.val) = 1 := by
      rw [G.card_neighborFinset_eq_degree, hreg x.val]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
    have hw_mem : w ∈ G.neighborFinset x.val := hw ▸ Finset.mem_singleton_self w
    have hadj : G.Adj x.val w := (G.mem_neighborFinset x.val w).mp hw_mem
    have hwY : w ∈ Y := hbip.mem_of_mem_adj x.property hadj
    refine ⟨⟨w, hwY⟩, hadj, fun y hy ↦ Subtype.ext ?_⟩
    exact Finset.mem_singleton.mp (hw ▸ (G.mem_neighborFinset x.val y.val).mpr hy)
  have hy_uniq : ∀ y : Y, ∃! x : X, G.Adj x.val y.val := fun y ↦ by
    have hcard : #(G.neighborFinset y.val) = 1 := by
      rw [G.card_neighborFinset_eq_degree, hreg y.val]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
    have hw_mem : w ∈ G.neighborFinset y.val := hw ▸ Finset.mem_singleton_self w
    have hadj : G.Adj w y.val := ((G.mem_neighborFinset y.val w).mp hw_mem).symm
    have hwX : w ∈ X := hbip.mem_of_mem_adj' y.property hadj
    refine ⟨⟨w, hwX⟩, hadj, fun x hx ↦ Subtype.ext ?_⟩
    exact Finset.mem_singleton.mp (hw ▸ (G.mem_neighborFinset y.val x.val).mpr hx.symm)
  let fwd : X → Y := fun x ↦ (hx_uniq x).choose
  let bwd : Y → X := fun y ↦ (hy_uniq y).choose
  let f₀ : X ≃ Y :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun x ↦ (hy_uniq (fwd x)).unique (hy_uniq (fwd x)).choose_spec.1
        (hx_uniq x).choose_spec.1
      right_inv := fun y ↦ (hx_uniq (bwd y)).unique (hx_uniq (bwd y)).choose_spec.1
        (hy_uniq y).choose_spec.1 }
  refine ⟨⟨f₀, fun x ↦ (hx_uniq x).choose_spec.1⟩, fun ⟨f, hf⟩ ↦ ?_⟩
  exact Subtype.ext <| Equiv.ext fun x ↦ (hx_uniq x).unique (hf x) (hx_uniq x).choose_spec.1

/-- For `0 < n`, `minBipartitePerfectMatchings n 1 = 1`. -/
@[simp]
theorem minBipartitePerfectMatchings_one_eq_one {n : ℕ} (hn : 0 < n) :
    minBipartitePerfectMatchings n 1 = 1 := by
  obtain ⟨G, _, hbip, hreg, hpm⟩ := exists_eq_minBipartitePerfectMatchings hn
  rw [← hpm, (isBipartiteWith_sum_map hbip).perfectMatchingCount_eq_one_of_isRegularOfDegree_one
    (sum_map_inl_union_inr n) hreg]

/-- For `0 < n`, `maxBipartitePerfectMatchings n 1 = 1`. -/
@[simp]
theorem maxBipartitePerfectMatchings_one_eq_one {n : ℕ} (hn : 0 < n) :
    maxBipartitePerfectMatchings n 1 = 1 := by
  obtain ⟨G, _, hbip, hreg, hpm⟩ := exists_eq_maxBipartitePerfectMatchings hn
  rw [← hpm, (isBipartiteWith_sum_map hbip).perfectMatchingCount_eq_one_of_isRegularOfDegree_one
    (sum_map_inl_union_inr n) hreg]

/-- `completeBipartiteGraph (Fin n) (Fin n)` is `n`-regular. -/
theorem isRegularOfDegree_completeBipartiteGraph_fin (n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin n) (Fin n)).Adj] :
    (completeBipartiteGraph (Fin n) (Fin n)).IsRegularOfDegree n := by
  classical
  convert isRegularOfDegree_circulantBipartiteGraph (n := n) (r := n) le_rfl using 1
  · exact (circulantBipartiteGraph_self n).symm

/-- Every `n`-regular balanced bipartite graph on `n + n` vertices has `n!` perfect matchings. -/
theorem IsBipartiteWith.perfectMatchingCount_eq_factorial_of_isRegularOfDegree_self
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} {n : ℕ} (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V))
    (hcover : X ∪ Y = Finset.univ) (hX : X.card = n) (hY : Y.card = n)
    (hreg : G.IsRegularOfDegree n) :
    G.perfectMatchingCount = n.factorial := by
  classical
  have hadj_all : ∀ (x : X) (y : Y), G.Adj x.val y.val := fun x y ↦ by
    have hsub : G.neighborFinset x.val ⊆ Y :=
      isBipartiteWith_neighborFinset_subset hbip x.property
    have hcard : #(G.neighborFinset x.val) = #Y := by
      rw [G.card_neighborFinset_eq_degree, hreg x.val, hY]
    have heq : G.neighborFinset x.val = Y := Finset.eq_of_subset_of_card_le hsub hcard.symm.le
    exact (G.mem_neighborFinset x.val y.val).mp (heq ▸ y.property)
  rw [hbip.perfectMatchingCount_eq_card_bipartiteEquiv hcover]
  have heqv : {f : X ≃ Y // ∀ x : X, G.Adj x.val (f x).val} ≃ (X ≃ Y) :=
    ⟨Subtype.val, fun f ↦ ⟨f, fun x ↦ hadj_all x (f x)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eX : X ≃ Fin n := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hX])
  let eY : Y ≃ Fin n := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hY])
  rw [Fintype.card_congr heqv, Fintype.card_congr (Equiv.equivCongr eX eY),
    Fintype.card_perm, Fintype.card_fin]

/-- For every `n`, `minBipartitePerfectMatchings n n = n!`. -/
@[simp]
theorem minBipartitePerfectMatchings_self_eq_factorial (n : ℕ) :
    minBipartitePerfectMatchings n n = n.factorial := by
  obtain ⟨G, _, hbip, hreg, hpm⟩ :=
    exists_eq_minBipartitePerfectMatchings (n := n) (r := n) le_rfl
  rw [← hpm]
  exact (isBipartiteWith_sum_map hbip).perfectMatchingCount_eq_factorial_of_isRegularOfDegree_self
    (sum_map_inl_union_inr n) (by simp) (by simp) hreg

/-- For every `n`, `maxBipartitePerfectMatchings n n = n!`. -/
@[simp]
theorem maxBipartitePerfectMatchings_self_eq_factorial (n : ℕ) :
    maxBipartitePerfectMatchings n n = n.factorial := by
  obtain ⟨G, _, hbip, hreg, hpm⟩ :=
    exists_eq_maxBipartitePerfectMatchings (n := n) (r := n) le_rfl
  rw [← hpm]
  exact (isBipartiteWith_sum_map hbip).perfectMatchingCount_eq_factorial_of_isRegularOfDegree_self
    (sum_map_inl_union_inr n) (by simp) (by simp) hreg

/-- Sharpness of Egorychev–Falikman on `K_{n, n}` (`0 < n`): both sides equal `n!`. -/
theorem factorial_mul_div_pow_eq_perfectMatchingCount_completeBipartiteGraph
    {n : ℕ} (hn : 0 < n) :
    (n.factorial : ℝ) * ((n : ℝ) / (n : ℝ)) ^ n =
      ((completeBipartiteGraph (Fin n) (Fin n)).perfectMatchingCount : ℝ) := by
  rw [perfectMatchingCount_completeBipartiteGraph, div_self (Nat.cast_ne_zero.mpr hn.ne'),
    one_pow, mul_one]

/-- Sharpness of Brégman–Minc on `K_{n, n}` (`0 < n`): both sides equal `n!`. -/
theorem perfectMatchingCount_completeBipartiteGraph_eq_factorial_rpow
    {n : ℕ} (hn : 0 < n) :
    ((completeBipartiteGraph (Fin n) (Fin n)).perfectMatchingCount : ℝ) =
      (n.factorial : ℝ) ^ ((n : ℝ) / (n : ℝ)) := by
  rw [perfectMatchingCount_completeBipartiteGraph, div_self (Nat.cast_ne_zero.mpr hn.ne'),
    Real.rpow_one]

private def finShiftEquiv {n : ℕ} (hn : 0 < n) : Fin n ≃ Fin n where
  toFun i := ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩
  invFun i := ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩
  left_inv i := Fin.ext <| by
    dsimp only
    have hi := i.isLt
    by_cases h : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt h, show i.val + 1 + n - 1 = i.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have hin : i.val = n - 1 := by omega
      rw [hin, show n - 1 + 1 = n by omega, Nat.mod_self,
        show 0 + n - 1 = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]
  right_inv i := Fin.ext <| by
    dsimp only
    have hi := i.isLt
    by_cases h : i.val = 0
    · rw [h, show 0 + n - 1 = n - 1 by omega, Nat.mod_eq_of_lt (show n - 1 < n by omega),
        show n - 1 + 1 = n by omega, Nat.mod_self]
    · rw [show i.val + n - 1 = (i.val - 1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show i.val - 1 < n by omega),
        show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]

private lemma circulantBipartiteGraph_two_perm_cases {n : ℕ} (hn : 2 ≤ n)
    (f : Fin n ≃ Fin n)
    (hf : ∀ i : Fin n, (circulantBipartiteGraph n 2).Adj (.inl i) (.inr (f i))) :
    f = Equiv.refl (Fin n) ∨ f = finShiftEquiv (by omega : 0 < n) := by
  let _ : NeZero n := ⟨by omega⟩
  have h1ne0 : (1 : Fin n) ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h
    simp only [Fin.val_one', Fin.val_zero] at hv
    rw [Nat.mod_eq_of_lt hn] at hv; omega
  have hstep : ∀ i : Fin n, f i = i ∨ f i = i + 1 := fun i ↦ by
    have hlt : ((f i).val + n - i.val) % n < 2 := hf i
    have h01 : ((f i).val + n - i.val) % n = 0 ∨ ((f i).val + n - i.val) % n = 1 := by omega
    rcases h01 with h0 | h1
    · left; ext
      by_cases hij : i.val ≤ (f i).val
      · rw [show (f i).val + n - i.val = ((f i).val - i.val) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at h0
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
    · right; ext
      by_cases hij : i.val ≤ (f i).val
      · rw [show (f i).val + n - i.val = ((f i).val - i.val) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at h1
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hn]
        have heq : (f i).val = i.val + 1 := by omega
        rw [heq, Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_of_lt (by omega)] at h1
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hn]
        have hi : i.val = n - 1 := by omega
        have hfi : (f i).val = 0 := by omega
        rw [hi, hfi, show n - 1 + 1 = n by omega, Nat.mod_self]
  have hnext0 : ∀ i : Fin n, f i = i → f (i + 1) = i + 1 := fun i hi ↦ by
    rcases hstep (i + 1) with h | h
    · exact h
    · obtain ⟨k, hk⟩ := f.surjective (i + 1)
      rcases hstep k with hk0 | hk1
      · have hki : k = i + 1 := hk0.symm.trans hk
        rw [hki, h] at hk
        exact False.elim (h1ne0 (by
          have h' : (i + 1) + 1 = (i + 1) + 0 := by simpa using hk
          exact add_left_cancel h'))
      · have hki : k = i := add_right_cancel (hk1.symm.trans hk)
        rw [hki, hi] at hk
        exact False.elim (h1ne0 (by
          have h' : i + 0 = i + 1 := by simpa using hk
          exact (add_left_cancel h').symm))
  have hnext1 : ∀ i : Fin n, f i = i + 1 → f (i + 1) = (i + 1) + 1 := fun i hi ↦ by
    rcases hstep (i + 1) with h | h
    · have hinj := f.injective (h.trans hi.symm)
      exact False.elim (h1ne0 (by
        have h' : i + 1 = i + 0 := by simpa using hinj
        exact add_left_cancel h'))
    · exact h
  rcases hstep 0 with h0 | h0
  · left; ext ⟨m, hm⟩
    induction m with
    | zero => exact congrArg Fin.val h0
    | succ m ih =>
      have hm0 : m < n := by omega
      have hsucc : (⟨m + 1, hm⟩ : Fin n) = ⟨m, hm0⟩ + 1 := Fin.ext <| by
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hm]
      exact congrArg Fin.val (hsucc ▸ hnext0 ⟨m, hm0⟩ (Fin.ext (ih hm0)))
  · right; ext ⟨m, hm⟩
    have hind : ∀ k (hk : k < n), f ⟨k, hk⟩ = ⟨k, hk⟩ + 1 := fun k ↦ by
      induction k with
      | zero => intro _; exact h0
      | succ k ih =>
        intro hk
        have hk0 : k < n := by omega
        have hsucc : (⟨k + 1, hk⟩ : Fin n) = ⟨k, hk0⟩ + 1 := Fin.ext <| by
          rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hk]
        rw [hsucc]
        exact hnext1 ⟨k, hk0⟩ (ih hk0)
    have hval := congrArg Fin.val (hind m hm)
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hn] at hval
    exact hval

/-- For every `n ≥ 2`, the `2n`-cycle `circulantBipartiteGraph n 2` has exactly `2` perfect
matchings. -/
theorem perfectMatchingCount_circulantBipartiteGraph_two {n : ℕ} (hn : 2 ≤ n) :
    (circulantBipartiteGraph n 2).perfectMatchingCount = 2 := by
  classical
  let _ : NeZero n := ⟨by omega⟩
  let X : Finset (Fin n ⊕ Fin n) := Finset.univ.map Function.Embedding.inl
  let Y : Finset (Fin n ⊕ Fin n) := Finset.univ.map Function.Embedding.inr
  have hbip := isBipartiteWith_sum_map (isBipartiteWith_circulantBipartiteGraph n 2)
  rw [hbip.perfectMatchingCount_eq_card_bipartiteEquiv (sum_map_inl_union_inr n)]
  let eX : Fin n ≃ X :=
    ⟨fun i ↦ ⟨.inl i, by simp [X]⟩,
     fun ⟨u, hu⟩ ↦ match u, hu with
       | .inl i, _ => i
       | .inr _, h => False.elim (by simp [X] at h),
     fun _ ↦ rfl,
     fun ⟨u, hu⟩ ↦ match u, hu with
       | .inl _, _ => rfl
       | .inr _, h => False.elim (by simp [X] at h)⟩
  let eY : Fin n ≃ Y :=
    ⟨fun j ↦ ⟨.inr j, by simp [Y]⟩,
     fun ⟨v, hv⟩ ↦ match v, hv with
       | .inr j, _ => j
       | .inl _, h => False.elim (by simp [Y] at h),
     fun _ ↦ rfl,
     fun ⟨v, hv⟩ ↦ match v, hv with
       | .inr _, _ => rfl
       | .inl _, h => False.elim (by simp [Y] at h)⟩
  let eqv : {f : X ≃ Y // ∀ x : X, (circulantBipartiteGraph n 2).Adj x.val (f x).val} ≃
      {g : Fin n ≃ Fin n //
        ∀ i : Fin n, (circulantBipartiteGraph n 2).Adj (.inl i) (.inr (g i))} :=
    { toFun := fun ⟨f, hf⟩ ↦ ⟨(eX.trans f).trans eY.symm, fun i ↦ by
        have hfi := hf (eX i)
        have heY : (f (eX i)).val = .inr (eY.symm (f (eX i))) :=
          (congrArg Subtype.val (eY.apply_symm_apply (f (eX i)))).symm
        change (circulantBipartiteGraph n 2).Adj (eX i).val (.inr (eY.symm (f (eX i))))
        rwa [← heY]⟩
      invFun := fun ⟨g, hg⟩ ↦ ⟨(eX.symm.trans g).trans eY, fun ⟨u, hu⟩ ↦ by
        rcases Finset.mem_map.mp hu with ⟨i, _, rfl⟩
        simpa [eX, eY] using hg i⟩
      left_inv := fun ⟨f, _⟩ ↦ Subtype.ext (Equiv.ext fun x ↦ by simp)
      right_inv := fun ⟨g, _⟩ ↦ Subtype.ext (Equiv.ext fun i ↦ by simp) }
  rw [Fintype.card_congr eqv]
  let g₀ : {g : Fin n ≃ Fin n //
      ∀ i : Fin n, (circulantBipartiteGraph n 2).Adj (.inl i) (.inr (g i))} :=
    ⟨Equiv.refl (Fin n), fun i ↦ by simp⟩
  let g₁ : {g : Fin n ≃ Fin n //
      ∀ i : Fin n, (circulantBipartiteGraph n 2).Adj (.inl i) (.inr (g i))} :=
    ⟨finShiftEquiv (by omega : 0 < n), fun i ↦ by
      simp only [circulantBipartiteGraph_adj_inl_inr, finShiftEquiv, Equiv.coe_fn_mk]
      have := i.isLt
      by_cases h : i.val + 1 < n
      · rw [Nat.mod_eq_of_lt h, show i.val + 1 + n - i.val = 1 + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hn]; omega
      · have hi : i.val = n - 1 := by omega
        rw [hi, show n - 1 + 1 = n by omega, Nat.mod_self,
          show 0 + n - (n - 1) = 1 by omega, Nat.mod_eq_of_lt hn]; omega⟩
  have hne : g₀ ≠ g₁ := fun h ↦ by
    have hv := congrArg (fun x ↦ (x.val 0).val) h
    simp only [g₀, g₁, Equiv.refl_apply, finShiftEquiv, Equiv.coe_fn_mk] at hv
    have h0 : (0 : Fin n).val = 0 := rfl
    rw [h0, zero_add, Nat.mod_eq_of_lt hn] at hv; omega
  have huniv : Finset.univ = ({g₀, g₁} : Finset _) :=
    (Finset.eq_univ_iff_forall.mpr fun ⟨g, hg⟩ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
      exact circulantBipartiteGraph_two_perm_cases hn g hg).symm
  rw [← Finset.card_univ, huniv, Finset.card_pair hne]

/-- Concrete witness for `2 K_{1, 1}`: `(circulantBipartiteGraph 2 1).perfectMatchingCount = 1`. -/
theorem perfectMatchingCount_circulantBipartiteGraph_two_one :
    (circulantBipartiteGraph 2 1).perfectMatchingCount = 1 :=
  (isBipartiteWith_sum_map (isBipartiteWith_circulantBipartiteGraph 2 1))
    |>.perfectMatchingCount_eq_one_of_isRegularOfDegree_one (sum_map_inl_union_inr 2)
      (isRegularOfDegree_circulantBipartiteGraph (by omega))

/-- Concrete witness for `C_4 ≃g K_{2, 2}`: `(cycleGraph 4).perfectMatchingCount = 2`. -/
theorem perfectMatchingCount_cycleGraph_four : (cycleGraph 4).perfectMatchingCount = 2 := by
  let e : Fin 4 ≃ Fin 2 ⊕ Fin 2 :=
    ⟨fun | 0 => .inl 0 | 1 => .inr 0 | 2 => .inl 1 | 3 => .inr 1,
     fun | .inl 0 => 0 | .inr 0 => 1 | .inl 1 => 2 | .inr 1 => 3,
     fun i ↦ by fin_cases i <;> rfl,
     fun u ↦ by rcases u with i | i <;> fin_cases i <;> rfl⟩
  let iso : cycleGraph 4 ≃g completeBipartiteGraph (Fin 2) (Fin 2) :=
    ⟨e, fun {u v} ↦ by fin_cases u <;> fin_cases v <;> decide⟩
  calc (cycleGraph 4).perfectMatchingCount
      = (cycleGraph 4).edgeMatchingCount 2 := by
        rw [(cycleGraph 4).perfectMatchingCount_of_even (by decide),
          show Fintype.card (Fin 4) / 2 = 2 by decide]
    _ = (completeBipartiteGraph (Fin 2) (Fin 2)).edgeMatchingCount 2 := iso.edgeMatchingCount_eq 2
    _ = 2 := edgeMatchingCount_two_completeBipartiteGraph_two

/-- Separation witness comparing `2 K_{1, 1}` and `C_4`: `Φ(2 K_{1, 1}) = 1 < 2 = Φ(C_4)`. -/
theorem perfectMatchingCount_circulantBipartiteGraph_two_one_lt_cycleGraph_four :
    (circulantBipartiteGraph 2 1).perfectMatchingCount < (cycleGraph 4).perfectMatchingCount := by
  rw [perfectMatchingCount_circulantBipartiteGraph_two_one, perfectMatchingCount_cycleGraph_four]
  omega

/-- Strict inequality in the Egorychev–Falikman bound on `2 K_{1, 1}` (`n = 2, r = 1`):
`2! * (1 / 2)^2 = 1 / 2 < 1 = Φ(2 K_{1, 1})`. -/
theorem factorial_mul_div_pow_lt_perfectMatchingCount_circulantBipartiteGraph_two_one :
    ((2 : ℕ).factorial : ℝ) * ((1 : ℝ) / (2 : ℝ)) ^ 2 <
      ((circulantBipartiteGraph 2 1).perfectMatchingCount : ℝ) := by
  rw [perfectMatchingCount_circulantBipartiteGraph_two_one]
  norm_num [Nat.factorial]

/-- Exact minimum at `(n, r) = (4, 2)`:
`minBipartitePerfectMatchings 4 2 = 2`, attained by `C_8`. -/
theorem minBipartitePerfectMatchings_four_two_eq : minBipartitePerfectMatchings 4 2 = 2 := by
  have hle : minBipartitePerfectMatchings 4 2 ≤ 2 := by
    have hbip := isBipartiteWith_sum_map (isBipartiteWith_circulantBipartiteGraph 4 2)
    have hreg := isRegularOfDegree_circulantBipartiteGraph (n := 4) (r := 2) (by decide)
    calc minBipartitePerfectMatchings 4 2
        ≤ (circulantBipartiteGraph 4 2).perfectMatchingCount :=
          hbip.minBipartitePerfectMatchings_le (sum_map_inl_union_inr 4) (by simp) (by simp) hreg
      _ = 2 := perfectMatchingCount_circulantBipartiteGraph_two (n := 4) (by omega)
  have hge : (3 / 2 : ℝ) ≤ (minBipartitePerfectMatchings 4 2 : ℝ) := by
    have h := factorial_mul_div_pow_le_minBipartitePerfectMatchings (n := 4) (r := 2) (by omega)
    norm_num [Nat.factorial] at h
    exact h
  have hge_nat : 2 ≤ minBipartitePerfectMatchings 4 2 := by
    by_contra hlt
    have hle1 : (minBipartitePerfectMatchings 4 2 : ℝ) ≤ 1 := by
      exact_mod_cast (by omega : minBipartitePerfectMatchings 4 2 ≤ 1)
    linarith
  omega

/-- Exact maximum at `(n, r) = (4, 2)`: `maxBipartitePerfectMatchings 4 2 = 4`, attained by
`2 K_{2, 2}`. -/
theorem maxBipartitePerfectMatchings_four_two_eq : maxBipartitePerfectMatchings 4 2 = 4 := by
  classical
  have hle : maxBipartitePerfectMatchings 4 2 ≤ 4 := by
    have h := maxBipartitePerfectMatchings_le_factorial_rpow (n := 4) (r := 2)
      (by omega) (by omega)
    norm_num [Nat.factorial] at h
    exact_mod_cast h
  have hge : 4 ≤ maxBipartitePerfectMatchings 4 2 := by
    let G := disjointCompleteBipartite 2 2
    let X : Finset (Σ _ : Fin 2, Fin 2 ⊕ Fin 2) :=
      Finset.univ.filter fun p ↦ p.2.isLeft
    let Y : Finset (Σ _ : Fin 2, Fin 2 ⊕ Fin 2) :=
      Finset.univ.filter fun p ↦ p.2.isRight
    have hbip : G.IsBipartiteWith (X : Set _) (Y : Set _) := by
      refine ⟨Set.disjoint_left.mpr fun ⟨_, u⟩ hu hv ↦ ?_, fun ⟨i, u⟩ ⟨j, v⟩ hadj ↦ ?_⟩
      · cases u <;> simp [X, Y] at hu hv
      · have h := (disjointCompleteBipartite_adj_iff 2 2 _ _).mp hadj
        rcases h.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
        · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    have hcov : X ∪ Y = Finset.univ := by
      ext ⟨i, u⟩; cases u <;> simp [X, Y]
    have hX : X.card = 4 := by
      rw [show X = Finset.univ.image
            (fun p : Fin 2 × Fin 2 ↦ (⟨p.1, .inl p.2⟩ : Σ _ : Fin 2, Fin 2 ⊕ Fin 2)) by
          ext ⟨i, u⟩; cases u <;> simp [X],
        Finset.card_image_of_injective _ (fun ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ h ↦ by
          have hs := Sigma.mk.inj h
          have hi : i₁ = i₂ := hs.1
          subst hi
          have ha : a₁ = a₂ := Sum.inl.inj (eq_of_heq hs.2)
          subst ha; rfl),
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    have hY : Y.card = 4 := by
      rw [show Y = Finset.univ.image
            (fun p : Fin 2 × Fin 2 ↦ (⟨p.1, .inr p.2⟩ : Σ _ : Fin 2, Fin 2 ⊕ Fin 2)) by
          ext ⟨i, u⟩; cases u <;> simp [Y],
        Finset.card_image_of_injective _ (fun ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ h ↦ by
          have hs := Sigma.mk.inj h
          have hi : i₁ = i₂ := hs.1
          subst hi
          have ha : a₁ = a₂ := Sum.inr.inj (eq_of_heq hs.2)
          subst ha; rfl),
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    have hpm : G.perfectMatchingCount = 4 := by
      rw [perfectMatchingCount_disjointCompleteBipartite]; decide
    calc 4 = G.perfectMatchingCount := hpm.symm
      _ ≤ maxBipartitePerfectMatchings 4 2 :=
        hbip.le_maxBipartitePerfectMatchings hcov hX hY
          (isRegularOfDegree_disjointCompleteBipartite 2 2)
  omega

/-- Strict separation of extremal counts at `(n, r) = (4, 2)`: `2 < 4`. -/
theorem minBipartitePerfectMatchings_four_two_lt_max :
    minBipartitePerfectMatchings 4 2 < maxBipartitePerfectMatchings 4 2 := by
  rw [minBipartitePerfectMatchings_four_two_eq, maxBipartitePerfectMatchings_four_two_eq]; omega

/-- Strictness of both the Egorychev–Falikman lower bound (`3 / 2 < 2`) and the Brégman–Minc
upper bound (`2 < 4`) on `C_8 = circulantBipartiteGraph 4 2`. -/
theorem strict_bounds_circulantBipartiteGraph_four_two :
    ((4 : ℕ).factorial : ℝ) * ((2 : ℝ) / (4 : ℝ)) ^ 4 <
      ((circulantBipartiteGraph 4 2).perfectMatchingCount : ℝ) ∧
    ((circulantBipartiteGraph 4 2).perfectMatchingCount : ℝ) <
      ((2 : ℕ).factorial : ℝ) ^ ((4 : ℝ) / (2 : ℝ)) := by
  rw [perfectMatchingCount_circulantBipartiteGraph_two (n := 4) (by omega)]
  constructor <;> norm_num [Nat.factorial]

end Witnesses

end SimpleGraph
