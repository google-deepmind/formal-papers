module

public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
public import PaperLib.Combinatorics.ExtremalGraphTheory.CycleMultiples
public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows

import PaperLib.Combinatorics.GirthRamseyTheory.ForestRamsey
import PaperLib.Combinatorics.Ramsey.DiagonalBounds

/-!
# Friendship Graphs, Fan–Clique Ramsey Lower Bounds, and the Baskoro–Broersma–Surahmat Conjecture

This module develops the canonical friendship (or triangle-fan) graph
$F_\ell = K_1 \vee \ell K_2$, constructed directly as
`SimpleGraph.joinCliqueUnion 1 (fun _ : Fin l ↦ 2)` on `Fin 1 ⊕ Σ _ : Fin l, Fin 2`, together with
its structural invariants, canonical isomorphisms, containment characterizations, universal Ramsey
lower bounds against cliques, exact small-order evaluations, and the canonical open
Baskoro–Broersma–Surahmat (Li–Rousseau) fan–clique Ramsey conjecture.

1. **Canonical friendship graph and invariants**: `SimpleGraph.friendshipGraph`, its decidable
   adjacency API, vertex counts `2 * l + 1`, edge count `3 * l`, hub degree `2 * l`, petal degree
   `2`, minimum and maximum degrees, connectedness, monotonicity in `l`, and canonical graph
   isomorphisms identifying `friendshipGraph l ≃g windmillGraph (2 * l + 1)`,
   `friendshipGraph 1 ≃g (⊤ : SimpleGraph (Fin 3))`, and
   `friendshipGraph 0 ≃g (⊤ : SimpleGraph (Fin 1))`.
2. **Containment characterizations**: equivalence between `friendshipGraph l ⊑ G` and the existence
   of a vertex whose open neighborhood induces a copy of $\ell K_2$, clique sufficiency
   `2 * l + 1 ≤ s.card → friendshipGraph l ⊑ G`, $(2\ell + 1)$-clique-freeness, and the clique
   number bound `G.cliqueNum ≤ 2 * l` for $F_\ell$-free graphs.
3. **Universal lower bound $2\ell(n - 1) + 1 \le R(F_\ell, K_n)$**: the Chvátal–Harary lower bound
   from connectedness of $F_\ell$, together with the explicit disjoint-clique witness
   $(n - 1) K_{2\ell}$ proving non-arrowing at $2\ell(n - 1)$ vertices.
4. **Baskoro–Broersma–Surahmat conjecture, exact boundary cases, and sharpness**: proved under
   standard Lean axioms, predicate definitions `SimpleGraph.HasFanCliqueRamseyFormula` and
   `SimpleGraph.BaskoroBroersmaSurahmatConjecture`, conditional elimination bridges, exact values
   at $n = 0, 1, 2$ and $\ell = 0$, the exact evaluation $R(F_1, K_3) = 6 \ne 5$ showing sharpness
   of the hypothesis $n \le \ell$, and a concrete `[Nontrivial]` witness.

## Main declarations

- `SimpleGraph.friendshipGraph`, `SimpleGraph.friendshipGraph_def`,
  `SimpleGraph.instDecidableRelFriendshipGraphAdj`, `SimpleGraph.friendshipGraph_adj_inl`,
  `SimpleGraph.friendshipGraph_adj_inr`, `SimpleGraph.friendshipGraph_adj_inl_inr`,
  `SimpleGraph.friendshipGraph_adj_inr_inl`:
  canonical friendship graph $F_\ell = K_1 \vee \ell K_2$.
- `SimpleGraph.card_friendshipGraph_verts`, `SimpleGraph.natCard_friendshipGraph_verts`,
  `SimpleGraph.card_edgeFinset_friendshipGraph`, `SimpleGraph.degree_friendshipGraph_inl`,
  `SimpleGraph.degree_friendshipGraph_inr`, `SimpleGraph.maxDegree_friendshipGraph`,
  `SimpleGraph.minDegree_friendshipGraph`, `SimpleGraph.connected_friendshipGraph`,
  `SimpleGraph.friendshipGraph_mono`: vertex count, edge count, degrees, connectedness, and
  monotonicity.
- `SimpleGraph.friendshipGraphIsoWindmillGraph`, `SimpleGraph.friendshipGraphOneIsoTopThree`,
  `SimpleGraph.friendshipGraphZeroIsoTopOne`: canonical graph isomorphisms.
- `SimpleGraph.friendshipGraph_isContained_iff`,
  `SimpleGraph.friendshipGraph_isContained_iff_neighborFinset`,
  `SimpleGraph.not_cliqueUnion_two_isContained_induce_neighborSet_of_not_friendshipGraph`,
  `SimpleGraph.friendshipGraph_isContained_of_isClique`,
  `SimpleGraph.cliqueFree_two_mul_add_one_of_not_friendshipGraph`,
  `SimpleGraph.cliqueNum_le_two_mul_of_not_friendshipGraph`: neighborhood-matching and clique
  containment characterizations.
- `SimpleGraph.two_mul_mul_sub_one_add_one_le_edgeRamseyNumber₂_friendshipGraph_top`,
  `SimpleGraph.not_friendshipGraph_isContained_cliqueUnion_two_mul`,
  `SimpleGraph.not_top_isContained_compl_cliqueUnion`,
  `SimpleGraph.not_isEdgeRamsey₂_top_friendshipGraph_top_two_mul_mul`,
  `SimpleGraph.edgeRamseyNumber₂_friendshipGraph_mono`: universal fan–clique Ramsey lower bound,
  explicit $(n - 1) K_{2\ell}$ lower-bound witness, and monotonicity.
- `SimpleGraph.HasFanCliqueRamseyFormula`, `SimpleGraph.BaskoroBroersmaSurahmatConjecture`,
  `SimpleGraph.hasFanCliqueRamseyFormula_of_baskoroBroersmaSurahmatConjecture`,
  `SimpleGraph.edgeRamseyNumber₂_friendshipGraph_top_of_baskoroBroersmaSurahmatConjecture`,
  `SimpleGraph.edgeRamseyNumber₂_friendshipGraph_top_zero`,
  `SimpleGraph.edgeRamseyNumber₂_friendshipGraph_zero_top`,
  `SimpleGraph.edgeRamseyNumber₂_friendshipGraph_top_one`,
  `SimpleGraph.hasFanCliqueRamseyFormula_one`,
  `SimpleGraph.edgeRamseyNumber₂_friendshipGraph_top_two`,
  `SimpleGraph.hasFanCliqueRamseyFormula_two`,
  `SimpleGraph.not_hasFanCliqueRamseyFormula_zero`,
  `SimpleGraph.edgeRamseyNumber₂_friendshipGraph_one_top_three`,
  `SimpleGraph.edgeRamseyNumber₂_friendshipGraph_one_top_three_ne`,
  `SimpleGraph.exists_nontrivial_friendshipGraph_witness`: open conjecture, boundary values,
  sharpness counterexample, and nontrivial witness.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Canonical Friendship Graph, Structural Invariants, and Isomorphisms -/

section DefinitionAndInvariants

/-- The friendship (or triangle-fan) graph $F_\ell = K_1 \vee \ell K_2$ on
`Fin 1 ⊕ Σ _ : Fin l, Fin 2`, consisting of `l` triangles sharing a single hub vertex `.inl 0`. -/
def friendshipGraph (l : ℕ) : SimpleGraph (Fin 1 ⊕ Σ _ : Fin l, Fin 2) :=
  joinCliqueUnion 1 (fun _ : Fin l ↦ 2)

/-- Definitional unfolding of `SimpleGraph.friendshipGraph` into `SimpleGraph.joinCliqueUnion`. -/
theorem friendshipGraph_def (l : ℕ) :
    friendshipGraph l = joinCliqueUnion 1 (fun _ : Fin l ↦ 2) := rfl

/-- Decidability of adjacency in `SimpleGraph.friendshipGraph`. -/
instance instDecidableRelFriendshipGraphAdj (l : ℕ) : DecidableRel (friendshipGraph l).Adj :=
  instDecidableRelJoinCliqueUnionAdj 1 (fun _ : Fin l ↦ 2)

/-- No two hub vertices of `SimpleGraph.friendshipGraph l` are adjacent, as `Fin 1` is a
subsingleton. -/
@[simp, grind =]
theorem friendshipGraph_adj_inl {l : ℕ} {u v : Fin 1} :
    (friendshipGraph l).Adj (.inl u) (.inl v) ↔ False := by
  rw [friendshipGraph_def, joinCliqueUnion_adj_inl, Subsingleton.elim u v]
  simp

/-- Two petal vertices of `SimpleGraph.friendshipGraph l` are adjacent if and only if they are
distinct and belong to the same blade `Fin l`. -/
@[simp, grind =]
theorem friendshipGraph_adj_inr {l : ℕ} {u v : Σ _ : Fin l, Fin 2} :
    (friendshipGraph l).Adj (.inr u) (.inr v) ↔ u ≠ v ∧ u.1 = v.1 := Iff.rfl

/-- The hub vertex of `SimpleGraph.friendshipGraph l` is adjacent to every petal vertex. -/
@[simp, grind .]
theorem friendshipGraph_adj_inl_inr {l : ℕ} (u : Fin 1) (v : Σ _ : Fin l, Fin 2) :
    (friendshipGraph l).Adj (.inl u) (.inr v) := trivial

/-- Every petal vertex of `SimpleGraph.friendshipGraph l` is adjacent to the hub vertex. -/
@[simp, grind .]
theorem friendshipGraph_adj_inr_inl {l : ℕ} (v : Σ _ : Fin l, Fin 2) (u : Fin 1) :
    (friendshipGraph l).Adj (.inr v) (.inl u) := trivial

/-- The friendship graph `SimpleGraph.friendshipGraph l` has `2 * l + 1` vertices (`Fintype.card`).
-/
theorem card_friendshipGraph_verts (l : ℕ) :
    Fintype.card (Fin 1 ⊕ Σ _ : Fin l, Fin 2) = 2 * l + 1 := by
  rw [card_joinCliqueUnion_verts]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

/-- The friendship graph `SimpleGraph.friendshipGraph l` has `2 * l + 1` vertices (`Nat.card`). -/
theorem natCard_friendshipGraph_verts (l : ℕ) :
    Nat.card (Fin 1 ⊕ Σ _ : Fin l, Fin 2) = 2 * l + 1 := by
  rw [Nat.card_eq_fintype_card, card_friendshipGraph_verts]

/-- The friendship graph `SimpleGraph.friendshipGraph l` has exactly `3 * l` edges. -/
theorem card_edgeFinset_friendshipGraph (l : ℕ) :
    (friendshipGraph l).edgeFinset.card = 3 * l := by
  have h : (friendshipGraph l).edgeFinset.card =
      (1 : ℕ).choose 2 + 1 * (∑ _ : Fin l, 2) + ∑ _ : Fin l, (2 : ℕ).choose 2 :=
    card_edgeFinset_joinCliqueUnion 1 (fun _ : Fin l ↦ 2)
  rw [h]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h1 : (1 : ℕ).choose 2 = 0 := by decide
  have h2 : (2 : ℕ).choose 2 = 1 := by decide
  rw [h1, h2]
  omega

/-- The hub vertex of `SimpleGraph.friendshipGraph l` has degree `2 * l`. -/
theorem degree_friendshipGraph_inl (l : ℕ) (u : Fin 1) :
    (friendshipGraph l).degree (.inl u) = 2 * l := by
  have h : (friendshipGraph l).degree (.inl u) = 1 + (∑ _ : Fin l, 2) - 1 :=
    degree_joinCliqueUnion_inl 1 (fun _ : Fin l ↦ 2) u
  rw [h]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

/-- Every petal vertex of `SimpleGraph.friendshipGraph l` has degree `2`. -/
theorem degree_friendshipGraph_inr (l : ℕ) (u : Σ _ : Fin l, Fin 2) :
    (friendshipGraph l).degree (.inr u) = 2 :=
  degree_joinCliqueUnion_inr 1 (fun _ : Fin l ↦ 2) u

/-- The maximum degree of `SimpleGraph.friendshipGraph l` is `2 * l` for every `l : ℕ`. -/
theorem maxDegree_friendshipGraph (l : ℕ) : (friendshipGraph l).maxDegree = 2 * l := by
  refine le_antisymm ?_ ?_
  · refine maxDegree_le_of_forall_degree_le _ _ fun x ↦ ?_
    rcases x with u | u
    · rw [degree_friendshipGraph_inl]
    · rw [degree_friendshipGraph_inr]
      have hl : 1 ≤ l := Fin.pos u.1
      omega
  · rw [← degree_friendshipGraph_inl l 0]
    exact degree_le_maxDegree _ _

/-- The minimum degree of `SimpleGraph.friendshipGraph l` is `2` whenever `1 ≤ l`. -/
theorem minDegree_friendshipGraph {l : ℕ} (hl : 1 ≤ l) :
    (friendshipGraph l).minDegree = 2 := by
  have : Nonempty (Fin 1 ⊕ Σ _ : Fin l, Fin 2) := ⟨.inl 0⟩
  refine le_antisymm ?_ ?_
  · calc (friendshipGraph l).minDegree
        ≤ (friendshipGraph l).degree (.inr ⟨⟨0, hl⟩, 0⟩) := minDegree_le_degree _ _
      _ = 2 := degree_friendshipGraph_inr l _
  · refine le_minDegree_of_forall_le_degree _ 2 fun x ↦ ?_
    rcases x with u | u
    · rw [degree_friendshipGraph_inl]
      omega
    · rw [degree_friendshipGraph_inr]

/-- The friendship graph `SimpleGraph.friendshipGraph l` is connected for every `l : ℕ`. -/
theorem connected_friendshipGraph (l : ℕ) : (friendshipGraph l).Connected :=
  connected_joinCliqueUnion le_rfl (fun _ : Fin l ↦ 2)

/-- Monotonicity of friendship graphs under blade count: if `l₁ ≤ l₂`, then
`friendshipGraph l₁ ⊑ friendshipGraph l₂`. -/
theorem friendshipGraph_mono {l₁ l₂ : ℕ} (h : l₁ ≤ l₂) :
    friendshipGraph l₁ ⊑ friendshipGraph l₂ := by
  let f : Fin 1 ⊕ (Σ _ : Fin l₁, Fin 2) → Fin 1 ⊕ (Σ _ : Fin l₂, Fin 2)
    | .inl u => .inl u
    | .inr ⟨i, b⟩ => .inr ⟨Fin.castLE h i, b⟩
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · rintro (u | ⟨i, b⟩) (v | ⟨j, c⟩) hadj
    · simp at hadj
    · exact friendshipGraph_adj_inl_inr u _
    · exact friendshipGraph_adj_inr_inl _ v
    · rw [friendshipGraph_adj_inr] at hadj ⊢
      rcases hadj with ⟨hne, rfl⟩
      refine ⟨fun heq ↦ hne ?_, rfl⟩
      rcases Sigma.mk.inj_iff.mp heq with ⟨_, hbc⟩
      exact congrArg (Sigma.mk i) (eq_of_heq hbc)
  · rintro (u | ⟨i, b⟩) (v | ⟨j, c⟩) heq
    · exact congrArg Sum.inl (Sum.inl.inj heq)
    · cases heq
    · cases heq
    · rcases Sigma.mk.inj_iff.mp (Sum.inr.inj heq) with ⟨hij, hbc⟩
      have hi : i = j := Fin.castLE_injective h hij
      subst hi
      cases eq_of_heq hbc
      rfl

/-- Canonical graph isomorphism identifying `SimpleGraph.friendshipGraph l` with the odd-order
windmill graph `SimpleGraph.windmillGraph (2 * l + 1)`. -/
def friendshipGraphIsoWindmillGraph (l : ℕ) :
    friendshipGraph l ≃g windmillGraph (2 * l + 1) where
  toFun
    | .inl _ => 0
    | .inr ⟨i, b⟩ => ⟨2 * i.val + b.val + 1, by omega⟩
  invFun x :=
    if h : x.val = 0 then .inl 0
    else .inr ⟨⟨(x.val - 1) / 2, by omega⟩, ⟨(x.val - 1) % 2, by omega⟩⟩
  left_inv x := by
    rcases x with u | ⟨i, b⟩
    · simp [Subsingleton.elim u 0]
    · have hne : 2 * i.val + b.val + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceDIte]
      have hi : (2 * i.val + b.val + 1 - 1) / 2 = i.val := by omega
      have hb : (2 * i.val + b.val + 1 - 1) % 2 = b.val := by omega
      exact congrArg Sum.inr (Sigma.ext (Fin.ext hi) (heq_of_eq (Fin.ext hb)))
  right_inv x := by
    by_cases hx : x.val = 0
    · simp only [hx, ↓reduceDIte]
      exact Fin.ext hx.symm
    · simp only [hx, ↓reduceDIte]
      exact Fin.ext (show 2 * ((x.val - 1) / 2) + (x.val - 1) % 2 + 1 = x.val by omega)
  map_rel_iff' {x y} := by
    rcases x with u | ⟨i₁, b₁⟩ <;> rcases y with v | ⟨i₂, b₂⟩
    · simp
    · simp
    · simp
    · simp only [Equiv.coe_fn_mk, windmillGraph_adj, friendshipGraph_adj_inr, ne_eq,
        Sigma.mk.injEq, heq_eq_eq, Fin.ext_iff]
      constructor
      · rintro ⟨hne, h0 | h0 | hdiv⟩
        · omega
        · omega
        · have hi : i₁.val = i₂.val := by omega
          exact ⟨fun ⟨_, hb⟩ ↦ hne (by omega), hi⟩
      · rintro ⟨hne, hi⟩
        refine ⟨fun heq ↦ hne ⟨hi, by omega⟩, Or.inr (Or.inr (by omega))⟩

@[simp]
theorem friendshipGraphIsoWindmillGraph_apply_inl (l : ℕ) (u : Fin 1) :
    friendshipGraphIsoWindmillGraph l (.inl u) = 0 := rfl

@[simp]
theorem friendshipGraphIsoWindmillGraph_apply_inr (l : ℕ) (i : Fin l) (b : Fin 2) :
    friendshipGraphIsoWindmillGraph l (.inr ⟨i, b⟩) = ⟨2 * i.val + b.val + 1, by omega⟩ := rfl

@[simp]
theorem friendshipGraphIsoWindmillGraph_symm_apply_zero (l : ℕ) :
    (friendshipGraphIsoWindmillGraph l).symm 0 = .inl 0 := rfl

/-- Canonical graph isomorphism identifying `SimpleGraph.friendshipGraph 1` with the triangle
`⊤ : SimpleGraph (Fin 3)`. -/
def friendshipGraphOneIsoTopThree : friendshipGraph 1 ≃g (⊤ : SimpleGraph (Fin 3)) where
  toFun
    | .inl _ => 0
    | .inr ⟨_, b⟩ => b.succ
  invFun := Fin.cases (.inl 0) (fun b ↦ .inr ⟨0, b⟩)
  left_inv x := by
    rcases x with u | ⟨i, b⟩
    · simp [Subsingleton.elim u 0]
    · simp [Subsingleton.elim i 0]
  right_inv y := by
    induction y using Fin.cases with
    | zero => rfl
    | succ b => rfl
  map_rel_iff' {x y} := by
    rcases x with u | ⟨i₁, b₁⟩ <;> rcases y with v | ⟨i₂, b₂⟩
    · simp
    · simp [eq_comm, Fin.succ_ne_zero]
    · simp [Fin.succ_ne_zero]
    · simp [Subsingleton.elim i₁ i₂, Fin.succ_injective _ |>.eq_iff]

@[simp]
theorem friendshipGraphOneIsoTopThree_apply_inl (u : Fin 1) :
    friendshipGraphOneIsoTopThree (.inl u) = 0 := rfl

@[simp]
theorem friendshipGraphOneIsoTopThree_apply_inr (i : Fin 1) (b : Fin 2) :
    friendshipGraphOneIsoTopThree (.inr ⟨i, b⟩) = b.succ := rfl

@[simp]
theorem friendshipGraphOneIsoTopThree_symm_apply_zero :
    friendshipGraphOneIsoTopThree.symm 0 = .inl 0 := rfl

@[simp]
theorem friendshipGraphOneIsoTopThree_symm_apply_succ (b : Fin 2) :
    friendshipGraphOneIsoTopThree.symm b.succ = .inr ⟨0, b⟩ := rfl

/-- Canonical graph isomorphism identifying `SimpleGraph.friendshipGraph 0` with the single-vertex
graph `⊤ : SimpleGraph (Fin 1)`. -/
def friendshipGraphZeroIsoTopOne : friendshipGraph 0 ≃g (⊤ : SimpleGraph (Fin 1)) where
  toFun
    | .inl u => u
    | .inr x => Fin.elim0 x.1
  invFun := Sum.inl
  left_inv x := by
    rcases x with u | x
    · rfl
    · exact Fin.elim0 x.1
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rcases x with u | x
    · rcases y with v | y
      · simp [Subsingleton.elim u v]
      · exact Fin.elim0 y.1
    · exact Fin.elim0 x.1

@[simp]
theorem friendshipGraphZeroIsoTopOne_apply_inl (u : Fin 1) :
    friendshipGraphZeroIsoTopOne (.inl u) = u := rfl

@[simp]
theorem friendshipGraphZeroIsoTopOne_symm_apply (u : Fin 1) :
    friendshipGraphZeroIsoTopOne.symm u = .inl u := rfl

end DefinitionAndInvariants

/-! ### 2. Containment Characterizations and Clique Bounds -/

section Containment

/-- A simple graph `G` contains `SimpleGraph.friendshipGraph l` if and only if some vertex `v` of
`G` has open neighborhood inducing a copy of `l` disjoint edges
`cliqueUnion (fun _ : Fin l ↦ 2)`. -/
theorem friendshipGraph_isContained_iff {V : Type*} {G : SimpleGraph V} {l : ℕ} :
    friendshipGraph l ⊑ G ↔
      ∃ v : V, cliqueUnion (fun _ : Fin l ↦ 2) ⊑ G.induce (G.neighborSet v) := by
  constructor
  · rintro ⟨f⟩
    refine ⟨f (.inl 0), ⟨⟨⟨fun u ↦ ⟨f (.inr u), f.toHom.map_adj (friendshipGraph_adj_inl_inr 0 u)⟩,
      fun {u w} huw ↦ f.toHom.map_adj (friendshipGraph_adj_inr.mpr huw)⟩,
      fun u w h ↦ Sum.inr.inj (f.injective (congrArg Subtype.val h))⟩⟩⟩
  · rintro ⟨v, ⟨g⟩⟩
    let f : Fin 1 ⊕ (Σ _ : Fin l, Fin 2) → V
      | .inl _ => v
      | .inr u => (g u).val
    refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
    · rintro (u | u) (w | w) hadj
      · simp at hadj
      · exact (g w).property
      · exact ((g u).property).symm
      · exact g.toHom.map_adj hadj
    · rintro (u | u) (w | w) heq
      · exact congrArg Sum.inl (Subsingleton.elim u w)
      · exact ((g w).property.ne heq).elim
      · exact ((g u).property.ne heq.symm).elim
      · exact congrArg Sum.inr (g.injective (Subtype.ext heq))

/-- Finite-graph form of `SimpleGraph.friendshipGraph_isContained_iff`, stated using
`SimpleGraph.neighborFinset`. -/
theorem friendshipGraph_isContained_iff_neighborFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {l : ℕ} :
    friendshipGraph l ⊑ G ↔
      ∃ v : V, cliqueUnion (fun _ : Fin l ↦ 2) ⊑ G.induce (G.neighborFinset v : Set V) := by
  rw [friendshipGraph_isContained_iff]
  refine exists_congr fun v ↦ ?_
  rw [coe_neighborFinset]

/-- If `G` contains no copy of `SimpleGraph.friendshipGraph l`, then no vertex neighborhood in `G`
contains `l` pairwise disjoint edges `cliqueUnion (fun _ : Fin l ↦ 2)`. -/
theorem not_cliqueUnion_two_isContained_induce_neighborSet_of_not_friendshipGraph
    {V : Type*} {G : SimpleGraph V} {l : ℕ} (h : ¬ friendshipGraph l ⊑ G) (v : V) :
    ¬ cliqueUnion (fun _ : Fin l ↦ 2) ⊑ G.induce (G.neighborSet v) :=
  fun hv ↦ h (friendshipGraph_isContained_iff.mpr ⟨v, hv⟩)

/-- Every clique of cardinality at least `2 * l + 1` inside `G` forces a copy of
`SimpleGraph.friendshipGraph l` in `G`. -/
theorem friendshipGraph_isContained_of_isClique {V : Type*} {G : SimpleGraph V} {s : Finset V}
    {l : ℕ} (hs : G.IsClique (s : Set V)) (hcard : 2 * l + 1 ≤ s.card) :
    friendshipGraph l ⊑ G := by
  have hle : Fintype.card (Fin 1 ⊕ Σ _ : Fin l, Fin 2) ≤ Fintype.card s := by
    rw [card_friendshipGraph_verts, Fintype.card_coe]
    exact hcard
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  refine ⟨⟨⟨fun x ↦ (e x).val, fun {x y} hxy ↦ ?_⟩,
    fun x y hxy ↦ e.injective (Subtype.ext hxy)⟩⟩
  exact hs (e x).property (e y).property (fun heq ↦ hxy.ne (e.injective (Subtype.ext heq)))

/-- An `F_l`-free graph is `(2 * l + 1)`-clique-free. -/
theorem cliqueFree_two_mul_add_one_of_not_friendshipGraph {V : Type*} {G : SimpleGraph V} {l : ℕ}
    (h : ¬ friendshipGraph l ⊑ G) : G.CliqueFree (2 * l + 1) :=
  fun _ hs ↦ h (friendshipGraph_isContained_of_isClique hs.isClique hs.card_eq.ge)

/-- Any graph `G` avoiding `SimpleGraph.friendshipGraph l` has clique number at most `2 * l`. -/
theorem cliqueNum_le_two_mul_of_not_friendshipGraph {V : Type*} {G : SimpleGraph V} {l : ℕ}
    (h : ¬ friendshipGraph l ⊑ G) : G.cliqueNum ≤ 2 * l := by
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  by_contra! hlt
  exact h (friendshipGraph_isContained_of_isClique hs.isClique (by rw [hs.card_eq]; omega))

end Containment

/-! ### 3. Universal Fan–Clique Ramsey Lower Bound and Disjoint-Clique Witness -/

section LowerBound

/-- **Chvátal–Harary universal lower bound for fan–clique Ramsey numbers.** For every `l : ℕ` and
`n ≥ 1`, `2 * l * (n - 1) + 1 ≤ edgeRamseyNumber₂ (friendshipGraph l) (⊤ : SimpleGraph (Fin n))`.
-/
theorem two_mul_mul_sub_one_add_one_le_edgeRamseyNumber₂_friendshipGraph_top
    (l : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    2 * l * (n - 1) + 1 ≤ edgeRamseyNumber₂ (friendshipGraph l) (⊤ : SimpleGraph (Fin n)) := by
  have h := (connected_friendshipGraph l).le_edgeRamseyNumber₂_completeGraph hn
  rw [natCard_friendshipGraph_verts, Nat.add_sub_cancel] at h
  exact h

/-- A disjoint union of `m` cliques of order `2 * l` contains no copy of
`SimpleGraph.friendshipGraph l` (for every `m, l : ℕ`, including `l = 0` and `m = 0`). -/
theorem not_friendshipGraph_isContained_cliqueUnion_two_mul (m l : ℕ) :
    ¬ friendshipGraph l ⊑ cliqueUnion (fun _ : Fin m ↦ 2 * l) := by
  rintro ⟨f⟩
  let i₀ : Fin m := (f (.inl 0)).1
  have hfst : ∀ x : Fin 1 ⊕ Σ _ : Fin l, Fin 2, (f x).1 = i₀ := by
    rintro (u | w)
    · rw [Subsingleton.elim u 0]
    · exact (cliqueUnion_adj.mp (f.toHom.map_adj (friendshipGraph_adj_inl_inr 0 w))).2.symm
  let g : Fin 1 ⊕ (Σ _ : Fin l, Fin 2) → Fin (2 * l) := fun x ↦ (f x).2
  have hg : Function.Injective g := fun x y hxy ↦
    f.injective (Sigma.ext ((hfst x).trans (hfst y).symm) (heq_of_eq hxy))
  have hcard := Fintype.card_le_of_injective g hg
  rw [card_friendshipGraph_verts, Fintype.card_fin] at hcard
  omega

/-- The complement of a disjoint union of `m` cliques of order `k` contains no `(m + 1)`-clique,
since any two vertices adjacent in the complement must lie in distinct fibers. -/
theorem not_top_isContained_compl_cliqueUnion (m k : ℕ) :
    ¬ (⊤ : SimpleGraph (Fin (m + 1))) ⊑ (cliqueUnion (fun _ : Fin m ↦ k))ᶜ := by
  rintro ⟨f⟩
  let g : Fin (m + 1) → Fin m := fun x ↦ (f x).1
  have hg : Function.Injective g := by
    intro x y hxy
    by_contra hne
    have hadj := (compl_adj _ _ _).mp (f.toHom.map_adj hne)
    exact hadj.2 (cliqueUnion_adj.mpr ⟨hadj.1, hxy⟩)
  have hcard := Fintype.card_le_of_injective g hg
  simp only [Fintype.card_fin] at hcard
  omega

/-- Explicit disjoint-clique non-arrowing witness: for every `l : ℕ` and `n ≥ 1`, the complete
graph on `2 * l * (n - 1)` vertices is not two-color edge-Ramsey for `(F_l, K_n)`, witnessed by
coloring the edges of `(n - 1) K_{2l}` in color `0` and its complement in color `1`. -/
theorem not_isEdgeRamsey₂_top_friendshipGraph_top_two_mul_mul (l : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ¬ (⊤ : SimpleGraph (Fin (2 * l * (n - 1)))).IsEdgeRamsey₂
      (friendshipGraph l) (⊤ : SimpleGraph (Fin n)) := by
  intro hR
  let H := cliqueUnion (fun _ : Fin (n - 1) ↦ 2 * l)
  have hcard : Fintype.card (Σ _ : Fin (n - 1), Fin (2 * l)) =
      Fintype.card (Fin (2 * l * (n - 1))) := by
    rw [card_cliqueUnion_verts, Fintype.card_fin]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [mul_comm]
  let e : (Σ _ : Fin (n - 1), Fin (2 * l)) ≃ Fin (2 * l * (n - 1)) := Fintype.equivOfCardEq hcard
  have hR' : (⊤ : SimpleGraph (Σ _ : Fin (n - 1), Fin (2 * l))).IsEdgeRamsey₂
      (friendshipGraph l) (⊤ : SimpleGraph (Fin n)) :=
    (Iso.completeGraph e).isEdgeRamsey₂_iff.mpr hR
  rcases isEdgeRamsey₂_iff.mp hR' Hᶜ.toTopEdgeLabeling with h0 | h1
  · rw [toTopEdgeLabeling_labelGraph_compl, compl_compl] at h0
    exact not_friendshipGraph_isContained_cliqueUnion_two_mul (n - 1) l h0
  · rw [toTopEdgeLabeling_labelGraph] at h1
    have hIso : (⊤ : SimpleGraph (Fin ((n - 1) + 1))) ≃g (⊤ : SimpleGraph (Fin n)) :=
      Iso.completeGraph (finCongr (by omega))
    exact not_top_isContained_compl_cliqueUnion (n - 1) (2 * l) (hIso.isContained.trans h1)

/-- Monotonicity of fan–clique Ramsey numbers in both the blade count `l` and clique order `n`. -/
theorem edgeRamseyNumber₂_friendshipGraph_mono {l₁ l₂ n₁ n₂ : ℕ} (hl : l₁ ≤ l₂) (hn : n₁ ≤ n₂) :
    edgeRamseyNumber₂ (friendshipGraph l₁) (⊤ : SimpleGraph (Fin n₁)) ≤
      edgeRamseyNumber₂ (friendshipGraph l₂) (⊤ : SimpleGraph (Fin n₂)) := by
  rw [edgeRamseyNumber₂_le_iff]
  have hR := isEdgeRamsey₂_top_edgeRamseyNumber₂ (friendshipGraph l₂) (⊤ : SimpleGraph (Fin n₂))
  exact hR.mono_target (friendshipGraph_mono hl) (isContained_top_iff.mpr ⟨Fin.castLEEmb hn⟩)

end LowerBound

/-! ### 4. Baskoro–Broersma–Surahmat Conjecture, Boundary Values, and Sharpness -/

section ConjectureAndBoundary

/-- Predicate asserting that the exact fan–clique Ramsey formula
`R(F_l, K_n) = 2 * l * (n - 1) + 1` holds at clique order `n` for all blade counts `l ≥ n`. -/
def HasFanCliqueRamseyFormula (n : ℕ) : Prop :=
  ∀ l : ℕ, n ≤ l →
    edgeRamseyNumber₂ (friendshipGraph l) (⊤ : SimpleGraph (Fin n)) = 2 * l * (n - 1) + 1

/-- Definitional unfolding of `SimpleGraph.HasFanCliqueRamseyFormula`. -/
theorem hasFanCliqueRamseyFormula_def (n : ℕ) :
    HasFanCliqueRamseyFormula n =
      (∀ l : ℕ, n ≤ l →
        edgeRamseyNumber₂ (friendshipGraph l) (⊤ : SimpleGraph (Fin n)) =
          2 * l * (n - 1) + 1) := rfl

/-- Characterization of `SimpleGraph.HasFanCliqueRamseyFormula`. -/
@[simp, grind =]
theorem hasFanCliqueRamseyFormula_iff {n : ℕ} :
    HasFanCliqueRamseyFormula n ↔
      ∀ l : ℕ, n ≤ l →
        edgeRamseyNumber₂ (friendshipGraph l) (⊤ : SimpleGraph (Fin n)) =
          2 * l * (n - 1) + 1 := Iff.rfl

/-- **Baskoro–Broersma–Surahmat Conjecture** (also attributed to Li–Rousseau): for every clique
order `n ≥ 3` and every blade count `l ≥ n`, the two-color Ramsey number of the friendship graph
`F_l = K_1 ∨ l K_2` against `K_n` satisfies `R(F_l, K_n) = 2 * l * (n - 1) + 1`. -/
def BaskoroBroersmaSurahmatConjecture : Prop :=
  ∀ n : ℕ, 3 ≤ n → HasFanCliqueRamseyFormula n

/-- Definitional unfolding of `SimpleGraph.BaskoroBroersmaSurahmatConjecture`. -/
theorem baskoroBroersmaSurahmatConjecture_def :
    BaskoroBroersmaSurahmatConjecture =
      (∀ n : ℕ, 3 ≤ n → HasFanCliqueRamseyFormula n) := rfl

/-- Expanded characterization of `SimpleGraph.BaskoroBroersmaSurahmatConjecture`. -/
@[simp, grind =]
theorem baskoroBroersmaSurahmatConjecture_iff :
    BaskoroBroersmaSurahmatConjecture ↔
      ∀ n : ℕ, 3 ≤ n → ∀ l : ℕ, n ≤ l →
        edgeRamseyNumber₂ (friendshipGraph l) (⊤ : SimpleGraph (Fin n)) =
          2 * l * (n - 1) + 1 := Iff.rfl

/-- Conditional specialization of `SimpleGraph.BaskoroBroersmaSurahmatConjecture` to any fixed
clique order `n ≥ 3`. -/
theorem hasFanCliqueRamseyFormula_of_baskoroBroersmaSurahmatConjecture
    (h : BaskoroBroersmaSurahmatConjecture) {n : ℕ} (hn : 3 ≤ n) :
    HasFanCliqueRamseyFormula n :=
  h n hn

/-- Conditional evaluation of `edgeRamseyNumber₂ (friendshipGraph l) (⊤ : SimpleGraph (Fin n))`
under `SimpleGraph.BaskoroBroersmaSurahmatConjecture` for `3 ≤ n` and `n ≤ l`. -/
theorem edgeRamseyNumber₂_friendshipGraph_top_of_baskoroBroersmaSurahmatConjecture
    (h : BaskoroBroersmaSurahmatConjecture) {n l : ℕ} (hn : 3 ≤ n) (hl : n ≤ l) :
    edgeRamseyNumber₂ (friendshipGraph l) (⊤ : SimpleGraph (Fin n)) = 2 * l * (n - 1) + 1 :=
  h n hn l hl

/-- Zero-clique boundary value: `R(F_l, K_0) = 0` for every `l : ℕ`, since `K_0` embeds into every
graph. -/
theorem edgeRamseyNumber₂_friendshipGraph_top_zero (l : ℕ) :
    edgeRamseyNumber₂ (friendshipGraph l) (⊤ : SimpleGraph (Fin 0)) = 0 := by
  rw [← Nat.le_zero, edgeRamseyNumber₂_le_iff, isEdgeRamsey₂_iff]
  exact fun _ ↦ Or.inr IsContained.of_isEmpty

private lemma edgeRamseyNumber₂_congr_left {W₀ W₀' W₁ : Type*} [Finite W₀] [Finite W₀'] [Finite W₁]
    {H₀ : SimpleGraph W₀} {H₀' : SimpleGraph W₀'} {H₁ : SimpleGraph W₁} (e : H₀ ≃g H₀') :
    edgeRamseyNumber₂ H₀ H₁ = edgeRamseyNumber₂ H₀' H₁ := by
  refine le_antisymm ?_ ?_
  · rw [edgeRamseyNumber₂_le_iff, isEdgeRamsey₂_iff_of_target_iso e Iso.refl,
      ← edgeRamseyNumber₂_le_iff]
  · rw [edgeRamseyNumber₂_le_iff, ← isEdgeRamsey₂_iff_of_target_iso e Iso.refl,
      ← edgeRamseyNumber₂_le_iff]

/-- Zero-blade boundary value: `R(F_0, K_n) = 1` for every `n ≥ 1`, since `F_0 ≃g K_1`. -/
theorem edgeRamseyNumber₂_friendshipGraph_zero_top {n : ℕ} (hn : 1 ≤ n) :
    edgeRamseyNumber₂ (friendshipGraph 0) (⊤ : SimpleGraph (Fin n)) = 1 := by
  rw [edgeRamseyNumber₂_congr_left friendshipGraphZeroIsoTopOne, ← cliqueRamsey_def,
    cliqueRamsey_one_left hn]

/-- Unit-clique boundary value: `R(F_l, K_1) = 1` for every `l : ℕ`. -/
theorem edgeRamseyNumber₂_friendshipGraph_top_one (l : ℕ) :
    edgeRamseyNumber₂ (friendshipGraph l) (⊤ : SimpleGraph (Fin 1)) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [edgeRamseyNumber₂_le_iff, isEdgeRamsey₂_iff]
    exact fun _ ↦ Or.inr ⟨⟨⟨id, fun {x y} hxy ↦ (hxy (Subsingleton.elim x y)).elim⟩,
      Function.injective_id⟩⟩
  · simpa using two_mul_mul_sub_one_add_one_le_edgeRamseyNumber₂_friendshipGraph_top l le_rfl

/-- `SimpleGraph.HasFanCliqueRamseyFormula 1` holds unconditionally. -/
theorem hasFanCliqueRamseyFormula_one : HasFanCliqueRamseyFormula 1 := by
  intro l _
  simp [edgeRamseyNumber₂_friendshipGraph_top_one]

/-- Edge-clique boundary value: `R(F_l, K_2) = 2 * l + 1` for every `l : ℕ`. -/
theorem edgeRamseyNumber₂_friendshipGraph_top_two (l : ℕ) :
    edgeRamseyNumber₂ (friendshipGraph l) (⊤ : SimpleGraph (Fin 2)) = 2 * l + 1 := by
  refine le_antisymm ?_ ?_
  · rw [edgeRamseyNumber₂_le_iff, isEdgeRamsey₂_iff]
    intro C
    by_cases h1 : ∃ u v : Fin (2 * l + 1), (C.labelGraph 1).Adj u v
    · obtain ⟨u, v, huv⟩ := h1
      let f : Fin 2 → Fin (2 * l + 1) := Fin.cases u (fun _ ↦ v)
      refine Or.inr ⟨⟨⟨f, ?_⟩, ?_⟩⟩
      · intro x y hxy
        fin_cases x <;> fin_cases y
        · exact (hxy rfl).elim
        · exact huv
        · exact huv.symm
        · exact (hxy rfl).elim
      · intro x y hxy
        fin_cases x <;> fin_cases y
        · rfl
        · exact (huv.ne hxy).elim
        · exact (huv.ne hxy.symm).elim
        · rfl
    · push Not at h1
      have hcl :
          (C.labelGraph 0).IsClique ((Finset.univ : Finset (Fin (2 * l + 1))) :
            Set (Fin (2 * l + 1))) := by
        intro u _ v _ huv
        by_contra hnot0
        exact h1 u v ((TopEdgeLabeling.labelGraph_one_eq_compl C).symm ▸
          (compl_adj _ _ _).mpr ⟨huv, hnot0⟩)
      exact Or.inl (friendshipGraph_isContained_of_isClique hcl (by simp))
  · simpa using
      two_mul_mul_sub_one_add_one_le_edgeRamseyNumber₂_friendshipGraph_top l (by decide : 1 ≤ 2)

/-- `SimpleGraph.HasFanCliqueRamseyFormula 2` holds unconditionally. -/
theorem hasFanCliqueRamseyFormula_two : HasFanCliqueRamseyFormula 2 := by
  intro l _
  simp [edgeRamseyNumber₂_friendshipGraph_top_two]

/-- Refutation of `SimpleGraph.HasFanCliqueRamseyFormula 0`: at `l = 0`, `R(F_0, K_0) = 0 ≠ 1`. -/
theorem not_hasFanCliqueRamseyFormula_zero : ¬ HasFanCliqueRamseyFormula 0 := by
  intro h
  have h0 := h 0 le_rfl
  rw [edgeRamseyNumber₂_friendshipGraph_top_zero] at h0
  simp at h0

/-- Exact evaluation `R(F_1, K_3) = 6`, deduced from `F_1 ≃g K_3` and `R(3, 3) = 6`. -/
theorem edgeRamseyNumber₂_friendshipGraph_one_top_three :
    edgeRamseyNumber₂ (friendshipGraph 1) (⊤ : SimpleGraph (Fin 3)) = 6 := by
  rw [edgeRamseyNumber₂_congr_left friendshipGraphOneIsoTopThree, ← cliqueRamsey_def,
    cliqueRamsey_three_three]

/-- Sharpness of the hypothesis `n ≤ l` in `SimpleGraph.HasFanCliqueRamseyFormula`: at `n = 3` and
`l = 1 < 3`, `R(F_1, K_3) = 6 ≠ 5 = 2 * 1 * (3 - 1) + 1`. -/
theorem edgeRamseyNumber₂_friendshipGraph_one_top_three_ne :
    edgeRamseyNumber₂ (friendshipGraph 1) (⊤ : SimpleGraph (Fin 3)) ≠ 2 * 1 * (3 - 1) + 1 := by
  rw [edgeRamseyNumber₂_friendshipGraph_one_top_three]
  decide

/-- Concrete `[Nontrivial]` non-vacuity and separation witness for `SimpleGraph.friendshipGraph`:
`F_2` has a nontrivial `5`-vertex carrier, `6` edges, is connected, embeds into itself, does not
embed into `2 K_4`, and satisfies `R(F_1, K_3) = 6`. -/
theorem exists_nontrivial_friendshipGraph_witness :
    Nontrivial (Fin 1 ⊕ Σ _ : Fin 2, Fin 2) ∧
      Fintype.card (Fin 1 ⊕ Σ _ : Fin 2, Fin 2) = 5 ∧
      (friendshipGraph 2).edgeFinset.card = 6 ∧
      (friendshipGraph 2).Connected ∧
      friendshipGraph 2 ⊑ friendshipGraph 2 ∧
      ¬ friendshipGraph 2 ⊑ cliqueUnion (fun _ : Fin 2 ↦ 4) ∧
      edgeRamseyNumber₂ (friendshipGraph 1) (⊤ : SimpleGraph (Fin 3)) = 6 :=
  ⟨⟨.inl 0, .inr ⟨0, 0⟩, by simp⟩,
    card_friendshipGraph_verts 2,
    card_edgeFinset_friendshipGraph 2,
    connected_friendshipGraph 2,
    IsContained.rfl,
    not_friendshipGraph_isContained_cliqueUnion_two_mul 2 2,
    edgeRamseyNumber₂_friendshipGraph_one_top_three⟩

end ConjectureAndBoundary

end SimpleGraph
