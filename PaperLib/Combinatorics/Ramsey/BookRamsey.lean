module

public import PaperLib.Combinatorics.ExtremalGraphTheory.BookGraph
public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Prod

import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleStability
import PaperLib.Combinatorics.Ramsey.StahlMatching
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp

/-!
# Classical Book Ramsey Numbers, Goodman Bounds, and Paley Critical Graphs

This module develops two-color book Ramsey theory for the $n$-page book $B_n = K_2 \vee I_n$
(`SimpleGraph.bookGraph n`):

1. **Structural bridges and common-neighbor copy builders**: explicit graph isomorphisms
   $B_1 \simeq_g K_3$ (`SimpleGraph.bookGraphOneIsoTopThree`) and $B_2 \simeq_g K_4 - e$
   (`SimpleGraph.bookGraphTwoIsoTopFourDeleteEdge`), containment $K_{2, n} \sqsubseteq B_n$
   (`SimpleGraph.completeBipartiteGraph_two_isContained_bookGraph`), explicit copy constructors
   `SimpleGraph.Copy.bookGraphOfCommonNeighbors` and
   `SimpleGraph.Copy.completeBipartiteGraphTwoOfCommonNeighbors`, and common-neighbor
   characterizations `SimpleGraph.isContained_bookGraph_iff_exists_adj_commonNeighbors` and
   `SimpleGraph.bookFree_iff_forall_commonNeighbors_lt` for all $n \in \mathbb{N}$.
2. **Goodman's identity and general Rousseau–Sheehan book Ramsey upper bounds**: monochromatic
   triangle identity via $2$-paths (`SimpleGraph.goodman_triangle_identity`), Cauchy–Schwarz bound
   (`SimpleGraph.goodman_triangle_bound`), general quadratic criterion for $r(B_A, B_B) \le N$
   (`SimpleGraph.edgeRamseyNumber₂_bookGraph_le_of_quad_pos`), and specializations
   $r(B_n, B_n) \le 4n + 2$, $r(B_{n-1}, B_n) \le 4n$, and
   $r(B_{n-a}, B_{n-b}) + a + b \le 4n + 1$ ($a, b < n$, $1 \le a + b$).
3. **Explicit critical graphs and exact small book Ramsey numbers**: $2$-regular `cycleGraph 5`,
   $4$-regular `(⊤ : SimpleGraph (Fin 3)) □ ⊤`, $6$-regular `paleyThirteen`, $8$-regular
   `paleySeventeen`, $9$-regular `bookFiveCritical`, exact evaluations $r(B_1, B_1) = 6$,
   $r(B_1, B_2) = 7$, $r(B_2, B_2) = 10$, $r(B_2, B_3) = 11$, and $4n + 1 \le r(B_n, B_n)$ for
   $2 \le n \le 5$.

## Main declarations

- `SimpleGraph.bookGraphOneIsoTopThree`, `SimpleGraph.bookGraphTwoIsoTopFourDeleteEdge`,
  `SimpleGraph.completeBipartiteGraph_two_isContained_bookGraph`: canonical structural bridges.
- `SimpleGraph.Copy.bookGraphOfCommonNeighbors`,
  `SimpleGraph.Copy.completeBipartiteGraphTwoOfCommonNeighbors`,
  `SimpleGraph.isContained_bookGraph_iff_exists_adj_commonNeighbors`,
  `SimpleGraph.bookFree_iff_forall_commonNeighbors_lt`: common-neighbor builders and equivalences.
- `SimpleGraph.goodman_triangle_identity`, `SimpleGraph.goodman_triangle_bound`,
  `SimpleGraph.edgeRamseyNumber₂_bookGraph_le_of_quad_pos`,
  `SimpleGraph.edgeRamseyNumber₂_bookGraph_le_four_mul_add_two`,
  `SimpleGraph.edgeRamseyNumber₂_bookGraph_pred_le_four_mul`,
  `SimpleGraph.edgeRamseyNumber₂_bookGraph_sub_add_le_four_mul_add_one`: Goodman and
  Rousseau–Sheehan book Ramsey upper bounds.
- `SimpleGraph.bookFree_cycleGraph_five`, `SimpleGraph.bookFree_top_boxProd_top_fin_three`,
  `SimpleGraph.paleyThirteen`, `SimpleGraph.paleySeventeen`, `SimpleGraph.bookFiveCritical`:
  regular critical graphs and book-freeness bounds.
- `SimpleGraph.edgeRamseyNumber₂_bookGraph_one_one`,
  `SimpleGraph.edgeRamseyNumber₂_bookGraph_one_two`,
  `SimpleGraph.edgeRamseyNumber₂_bookGraph_two_two`,
  `SimpleGraph.edgeRamseyNumber₂_bookGraph_two_three`,
  `SimpleGraph.four_mul_add_one_le_edgeRamseyNumber₂_bookGraph`,
  `SimpleGraph.edgeRamseyNumber₂_bookGraph_eq_four_mul_add_two`: exact small book Ramsey numbers.

## References

* Mark Budden, Adam Gregory, *Weakened Gallai-Ramsey Numbers for Books*, arXiv:2608.12673 (2026)
  (CC BY 4.0). -/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Book and $K_{2, n}$ Structural Bridges and Common-Neighbor Copy Builders -/

section StructuralBridges

/-- Explicit graph isomorphism $B_1 \simeq_g K_3$ identifying the spine vertices `.inl 0`, `.inl 1`
with `0, 1` and the unique page vertex `.inr 0` with `2`. -/
def bookGraphOneIsoTopThree : bookGraph 1 ≃g (⊤ : SimpleGraph (Fin 3)) where
  toEquiv :=
    { toFun := fun | .inl 0 => 0 | .inl 1 => 1 | .inr _ => 2
      invFun := fun | 0 => .inl 0 | 1 => .inl 1 | 2 => .inr 0
      left_inv := fun x ↦ by rcases x with x | x <;> fin_cases x <;> rfl
      right_inv := fun y ↦ by fin_cases y <;> rfl }
  map_rel_iff' {a b} := by
    rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;> decide

@[simp, grind =] theorem bookGraphOneIsoTopThree_apply_inl_zero :
    bookGraphOneIsoTopThree (.inl 0) = 0 := rfl

@[simp, grind =] theorem bookGraphOneIsoTopThree_apply_inl_one :
    bookGraphOneIsoTopThree (.inl 1) = 1 := rfl

@[simp, grind =] theorem bookGraphOneIsoTopThree_apply_inr (j : Fin 1) :
    bookGraphOneIsoTopThree (.inr j) = 2 := rfl

@[simp, grind =] theorem bookGraphOneIsoTopThree_symm_apply_zero :
    bookGraphOneIsoTopThree.symm 0 = .inl 0 := rfl

@[simp, grind =] theorem bookGraphOneIsoTopThree_symm_apply_one :
    bookGraphOneIsoTopThree.symm 1 = .inl 1 := rfl

@[simp, grind =] theorem bookGraphOneIsoTopThree_symm_apply_two :
    bookGraphOneIsoTopThree.symm 2 = .inr 0 := rfl

/-- Explicit graph isomorphism $B_2 \simeq_g K_4 - e$ sending the two non-adjacent page vertices
`.inr 0`, `.inr 1` to the deleted edge endpoints `0, 1` and the spine vertices `.inl 0`, `.inl 1`
to `2, 3`. -/
def bookGraphTwoIsoTopFourDeleteEdge :
    bookGraph 2 ≃g (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)} where
  toEquiv :=
    { toFun := fun | .inr 0 => 0 | .inr 1 => 1 | .inl 0 => 2 | .inl 1 => 3
      invFun := fun | 0 => .inr 0 | 1 => .inr 1 | 2 => .inl 0 | 3 => .inl 1
      left_inv := fun x ↦ by rcases x with x | x <;> fin_cases x <;> rfl
      right_inv := fun y ↦ by fin_cases y <;> rfl }
  map_rel_iff' {a b} := by
    rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;> decide

@[simp, grind =] theorem bookGraphTwoIsoTopFourDeleteEdge_apply_inr_zero :
    bookGraphTwoIsoTopFourDeleteEdge (.inr 0) = 0 := rfl

@[simp, grind =] theorem bookGraphTwoIsoTopFourDeleteEdge_apply_inr_one :
    bookGraphTwoIsoTopFourDeleteEdge (.inr 1) = 1 := rfl

@[simp, grind =] theorem bookGraphTwoIsoTopFourDeleteEdge_apply_inl_zero :
    bookGraphTwoIsoTopFourDeleteEdge (.inl 0) = 2 := rfl

@[simp, grind =] theorem bookGraphTwoIsoTopFourDeleteEdge_apply_inl_one :
    bookGraphTwoIsoTopFourDeleteEdge (.inl 1) = 3 := rfl

@[simp, grind =] theorem bookGraphTwoIsoTopFourDeleteEdge_symm_apply_zero :
    bookGraphTwoIsoTopFourDeleteEdge.symm 0 = .inr 0 := rfl

@[simp, grind =] theorem bookGraphTwoIsoTopFourDeleteEdge_symm_apply_one :
    bookGraphTwoIsoTopFourDeleteEdge.symm 1 = .inr 1 := rfl

@[simp, grind =] theorem bookGraphTwoIsoTopFourDeleteEdge_symm_apply_two :
    bookGraphTwoIsoTopFourDeleteEdge.symm 2 = .inl 0 := rfl

@[simp, grind =] theorem bookGraphTwoIsoTopFourDeleteEdge_symm_apply_three :
    bookGraphTwoIsoTopFourDeleteEdge.symm 3 = .inl 1 := rfl

/-- The complete bipartite graph $K_{2, n}$ is a spanning subgraph of the $n$-page book $B_n$
(obtained by dropping the spine edge). -/
theorem completeBipartiteGraph_two_isContained_bookGraph (n : ℕ) :
    completeBipartiteGraph (Fin 2) (Fin n) ⊑ bookGraph n := by
  refine IsContained.of_le fun a b hab ↦ ?_
  rcases a with a | a <;> rcases b with b | b <;> simp [completeBipartiteGraph_adj] at hab ⊢

/-- Construct a copy of `bookGraph n` in `G` from two adjacent spine vertices `u, v` and a finset
`S` of at least `n` common neighbors of `u` and `v`. -/
noncomputable def Copy.bookGraphOfCommonNeighbors {V : Type*} (G : SimpleGraph V) {u v : V}
    (huv : G.Adj u v) {S : Finset V} (hS : ∀ w ∈ S, G.Adj u w ∧ G.Adj v w) {n : ℕ}
    (hn : n ≤ S.card) : Copy (bookGraph n) G :=
  let e : Fin n ↪ S := Classical.choice
    (Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin, Fintype.card_coe]))
  ⟨⟨fun | .inl 0 => u | .inl 1 => v | .inr j => (e j).val, by
    rintro (i₁ | j₁) (i₂ | j₂) hadj
    · fin_cases i₁ <;> fin_cases i₂ <;> first | exact (hadj rfl).elim | exact huv | exact huv.symm
    · fin_cases i₁; exacts [(hS (e j₂).val (e j₂).property).1, (hS (e j₂).val (e j₂).property).2]
    · fin_cases i₂; exacts [(hS (e j₁).val (e j₁).property).1.symm, (hS (e j₁).val
        (e j₁).property).2.symm]
    · exact False.elim hadj⟩, by
    rintro (i₁ | j₁) (i₂ | j₂) hEq
    · fin_cases i₁ <;> fin_cases i₂; exacts [rfl, (huv.ne hEq).elim, (huv.ne hEq.symm).elim, rfl]
    · fin_cases i₁
      · change u = (e j₂).val at hEq
        exact (G.loopless.irrefl u (hEq ▸ (hS (e j₂).val (e j₂).property).1)).elim
      · change v = (e j₂).val at hEq
        exact (G.loopless.irrefl v (hEq ▸ (hS (e j₂).val (e j₂).property).2)).elim
    · fin_cases i₂
      · change (e j₁).val = u at hEq
        exact (G.loopless.irrefl u (hEq.symm ▸ (hS (e j₁).val (e j₁).property).1)).elim
      · change (e j₁).val = v at hEq
        exact (G.loopless.irrefl v (hEq.symm ▸ (hS (e j₁).val (e j₁).property).2)).elim
    · exact congrArg Sum.inr (e.injective (Subtype.ext hEq))⟩

@[simp, grind =] theorem Copy.bookGraphOfCommonNeighbors_apply_inl_zero {V : Type*}
    (G : SimpleGraph V) {u v : V} (huv : G.Adj u v) {S : Finset V}
    (hS : ∀ w ∈ S, G.Adj u w ∧ G.Adj v w) {n : ℕ} (hn : n ≤ S.card) :
    Copy.bookGraphOfCommonNeighbors G huv hS hn (.inl 0) = u := rfl

@[simp, grind =] theorem Copy.bookGraphOfCommonNeighbors_apply_inl_one {V : Type*}
    (G : SimpleGraph V) {u v : V} (huv : G.Adj u v) {S : Finset V}
    (hS : ∀ w ∈ S, G.Adj u w ∧ G.Adj v w) {n : ℕ} (hn : n ≤ S.card) :
    Copy.bookGraphOfCommonNeighbors G huv hS hn (.inl 1) = v := rfl

@[simp] theorem Copy.bookGraphOfCommonNeighbors_apply_inr_mem {V : Type*}
    (G : SimpleGraph V) {u v : V} (huv : G.Adj u v) {S : Finset V}
    (hS : ∀ w ∈ S, G.Adj u w ∧ G.Adj v w) {n : ℕ} (hn : n ≤ S.card) (j : Fin n) :
    Copy.bookGraphOfCommonNeighbors G huv hS hn (.inr j) ∈ S := Subtype.prop _

/-- Construct a copy of `completeBipartiteGraph (Fin 2) (Fin n)` in `G` from two distinct vertices
`u ≠ v` and a finset `S` of at least `n` common neighbors avoiding `u` and `v`. -/
noncomputable def Copy.completeBipartiteGraphTwoOfCommonNeighbors {V : Type*} (G : SimpleGraph V)
    {u v : V} (huv : u ≠ v) {S : Finset V} (huS : u ∉ S) (hvS : v ∉ S)
    (hS : ∀ w ∈ S, G.Adj u w ∧ G.Adj v w) {n : ℕ} (hn : n ≤ S.card) :
    Copy (_root_.completeBipartiteGraph (Fin 2) (Fin n)) G :=
  let e : Fin n ↪ S := Classical.choice
    (Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin, Fintype.card_coe]))
  ⟨⟨fun | .inl 0 => u | .inl 1 => v | .inr j => (e j).val, by
    rintro (i₁ | j₁) (i₂ | j₂) hadj
    · simp [completeBipartiteGraph_adj] at hadj
    · fin_cases i₁; exacts [(hS (e j₂).val (e j₂).property).1, (hS (e j₂).val (e j₂).property).2]
    · fin_cases i₂; exacts [(hS (e j₁).val (e j₁).property).1.symm, (hS (e j₁).val
        (e j₁).property).2.symm]
    · simp [completeBipartiteGraph_adj] at hadj⟩, by
    rintro (i₁ | j₁) (i₂ | j₂) hEq
    · fin_cases i₁ <;> fin_cases i₂; exacts [rfl, (huv hEq).elim, (huv hEq.symm).elim, rfl]
    · fin_cases i₁
      · change u = (e j₂).val at hEq; exact (huS (hEq ▸ (e j₂).property)).elim
      · change v = (e j₂).val at hEq; exact (hvS (hEq ▸ (e j₂).property)).elim
    · fin_cases i₂
      · change (e j₁).val = u at hEq; exact (huS (hEq.symm ▸ (e j₁).property)).elim
      · change (e j₁).val = v at hEq; exact (hvS (hEq.symm ▸ (e j₁).property)).elim
    · exact congrArg Sum.inr (e.injective (Subtype.ext hEq))⟩

@[simp, grind =] theorem Copy.completeBipartiteGraphTwoOfCommonNeighbors_apply_inl_zero
    {V : Type*} (G : SimpleGraph V) {u v : V} (huv : u ≠ v) {S : Finset V} (huS : u ∉ S)
    (hvS : v ∉ S) (hS : ∀ w ∈ S, G.Adj u w ∧ G.Adj v w) {n : ℕ} (hn : n ≤ S.card) :
    Copy.completeBipartiteGraphTwoOfCommonNeighbors G huv huS hvS hS hn (.inl 0) = u := rfl

@[simp, grind =] theorem Copy.completeBipartiteGraphTwoOfCommonNeighbors_apply_inl_one
    {V : Type*} (G : SimpleGraph V) {u v : V} (huv : u ≠ v) {S : Finset V} (huS : u ∉ S)
    (hvS : v ∉ S) (hS : ∀ w ∈ S, G.Adj u w ∧ G.Adj v w) {n : ℕ} (hn : n ≤ S.card) :
    Copy.completeBipartiteGraphTwoOfCommonNeighbors G huv huS hvS hS hn (.inl 1) = v := rfl

@[simp] theorem Copy.completeBipartiteGraphTwoOfCommonNeighbors_apply_inr_mem
    {V : Type*} (G : SimpleGraph V) {u v : V} (huv : u ≠ v) {S : Finset V} (huS : u ∉ S)
    (hvS : v ∉ S) (hS : ∀ w ∈ S, G.Adj u w ∧ G.Adj v w) {n : ℕ} (hn : n ≤ S.card) (j : Fin n) :
    Copy.completeBipartiteGraphTwoOfCommonNeighbors G huv huS hvS hS hn (.inr j) ∈ S :=
  Subtype.prop _

/-- Common-neighbor characterization of `bookGraph n ⊑ G`: a finite simple graph `G` contains a
copy of `B_n` if and only if there exist adjacent vertices `u, v` with at least `n` common
neighbors. -/
theorem isContained_bookGraph_iff_exists_adj_commonNeighbors {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} :
    bookGraph n ⊑ G ↔
      ∃ u v : V, G.Adj u v ∧ n ≤ (G.neighborFinset u ∩ G.neighborFinset v).card := by
  constructor
  · rintro ⟨f⟩
    refine ⟨f (.inl 0), f (.inl 1), f.toHom.map_adj (bookGraph_adj_inl.mpr (by decide)), ?_⟩
    have hinj : Function.Injective (fun j : Fin n ↦ f (.inr j)) :=
      fun _ _ h ↦ Sum.inr.inj (f.injective h)
    have hsub : (Finset.univ.image fun j : Fin n ↦ f (.inr j)) ⊆
        G.neighborFinset (f (.inl 0)) ∩ G.neighborFinset (f (.inl 1)) := fun w hw ↦ by
      obtain ⟨j, -, rfl⟩ := mem_image.mp hw
      exact mem_inter.mpr
        ⟨(G.mem_neighborFinset _ _).mpr (f.toHom.map_adj (bookGraph_adj_inl_inr 0 j)),
         (G.mem_neighborFinset _ _).mpr (f.toHom.map_adj (bookGraph_adj_inl_inr 1 j))⟩
    simpa [Finset.card_image_of_injective _ hinj] using card_le_card hsub
  · rintro ⟨u, v, huv, hn⟩
    refine ⟨Copy.bookGraphOfCommonNeighbors G huv (fun w hw ↦
      ⟨(G.mem_neighborFinset u w).mp (mem_inter.mp hw).1,
       (G.mem_neighborFinset v w).mp (mem_inter.mp hw).2⟩) hn⟩

/-- Common-neighbor characterization of `(bookGraph n).Free G`: a finite simple graph `G` is
$B_n$-free if and only if every pair of adjacent vertices has fewer than `n` common neighbors. -/
theorem bookFree_iff_forall_commonNeighbors_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} :
    (bookGraph n).Free G ↔
      ∀ ⦃u v : V⦄, G.Adj u v → (G.neighborFinset u ∩ G.neighborFinset v).card < n := by
  rw [Free, isContained_bookGraph_iff_exists_adj_commonNeighbors]; push Not; rfl

end StructuralBridges

/-! ### 2. Goodman's Identity and General Rousseau–Sheehan Book Bounds -/

section GoodmanAndRousseauSheehan

private lemma degree_le_card_sub_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : G.degree v ≤ Fintype.card V - 1 := by
  classical
  have hc := card_le_card (fun w hw ↦ mem_erase.mpr
    ⟨((G.mem_neighborFinset v w).mp hw).ne.symm, mem_univ w⟩ :
    G.neighborFinset v ⊆ Finset.univ.erase v)
  rw [card_neighborFinset_eq_degree] at hc
  have her := card_erase_add_one (mem_univ v); rw [card_univ] at her; omega

private lemma cast_degree_compl {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (v : V) :
    (Gᶜ.degree v : ℝ) = (Fintype.card V : ℝ) - 1 - (G.degree v : ℝ) := by
  rw [degree_compl, Nat.cast_sub (degree_le_card_sub_one G v),
    Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨v⟩), Nat.cast_one]

private lemma card_ordered_tri_eq_six_mul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ u : V, ∑ v : V, ∑ w : V,
        if G.Adj u v ∧ G.Adj v w ∧ G.Adj u w then (1 : ℝ) else 0) =
      6 * ((G.cliqueFinset 3).card : ℝ) := by
  norm_cast; rw [← sum_card_inter_neighborFinset_eq_six_mul_card_cliqueFinset_three G]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  trans ∑ v : V, if G.Adj u v then (G.neighborFinset u ∩ G.neighborFinset v).card else 0
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : G.Adj u v
    · simp only [huv, true_and, ↓reduceIte]
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter,
        show G.neighborFinset u ∩ G.neighborFinset v =
          Finset.univ.filter (fun w ↦ G.Adj v w ∧ G.Adj u w) from by
            ext w; simp [mem_neighborFinset, and_comm], Finset.sum_filter]
    · simp [huv]
  · rw [← Finset.sum_filter]; congr 1; ext v; simp [mem_neighborFinset]

private lemma sum_offDiag_indicator {V : Type*} [Fintype V] [DecidableEq V] (s : Finset V) :
    (∑ u : V, ∑ v : V, if u ≠ v ∧ u ∈ s ∧ v ∈ s then 1 else 0) = s.card * (s.card - 1) := by
  have hoff : s.offDiag.card = s.card * (s.card - 1) := by
    rw [Finset.offDiag_card]; cases s.card with
    | zero => rfl
    | succ k =>
      change (k + 1) * (k + 1) - (k + 1) = (k + 1) * k; rw [Nat.mul_succ, Nat.add_sub_cancel]
  rw [← hoff, show s.offDiag = Finset.univ.filter (fun p : V × V ↦ p.1 ≠ p.2 ∧ p.1 ∈ s ∧
    p.2 ∈ s) from by ext ⟨u, v⟩; simp [mem_offDiag, and_comm, and_left_comm],
    Finset.card_filter, Fintype.sum_prod_type]

private lemma sum_same_color_two_paths {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ v : V, ∑ u : V, ∑ w : V,
        if u ≠ w ∧ ((G.Adj v u ∧ G.Adj v w) ∨ (Gᶜ.Adj v u ∧ Gᶜ.Adj v w)) then (1 : ℝ) else 0) =
      ∑ v : V, ((G.degree v : ℝ) * ((G.degree v : ℝ) - 1) +
        ((Fintype.card V : ℝ) - 1 - (G.degree v : ℝ)) *
          ((Fintype.card V : ℝ) - 2 - (G.degree v : ℝ))) := by
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hpt : ∀ u w : V,
      (if u ≠ w ∧ ((G.Adj v u ∧ G.Adj v w) ∨ (Gᶜ.Adj v u ∧ Gᶜ.Adj v w)) then (1 : ℝ) else 0) =
        (if u ≠ w ∧ G.Adj v u ∧ G.Adj v w then 1 else 0) +
        (if u ≠ w ∧ Gᶜ.Adj v u ∧ Gᶜ.Adj v w then 1 else 0) := fun u w ↦ by
    by_cases huw : u ≠ w <;> by_cases h1 : G.Adj v u <;> by_cases h2 : G.Adj v w <;>
      simp [huw, h1, h2, compl_adj]
  simp_rw [hpt, Finset.sum_add_distrib]
  have hcount : ∀ H : SimpleGraph V, [DecidableRel H.Adj] →
      (∑ u : V, ∑ w : V, if u ≠ w ∧ H.Adj v u ∧ H.Adj v w then (1 : ℝ) else 0) =
        (H.degree v : ℝ) * ((H.degree v : ℝ) - 1) := fun H _ ↦ by
    have hnat : (∑ u : V, ∑ w : V, if u ≠ w ∧ H.Adj v u ∧ H.Adj v w then 1 else 0) =
        H.degree v * (H.degree v - 1) := by
      simpa [mem_neighborFinset, card_neighborFinset_eq_degree] using
        sum_offDiag_indicator (H.neighborFinset v)
    rw [show (∑ u : V, ∑ w : V, if u ≠ w ∧ H.Adj v u ∧ H.Adj v w then (1 : ℝ) else 0) =
      ((H.degree v * (H.degree v - 1) : ℕ) : ℝ) from by exact_mod_cast hnat]
    rcases Nat.eq_zero_or_pos (H.degree v) with h0 | hpos
    · simp [h0]
    · rw [Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one]
  rw [hcount G, hcount Gᶜ, cast_degree_compl]; ring_nf

/-- **Goodman's monochromatic triangle identity.** For every finite simple graph `G` on `V`,
`6` times the total number of monochromatic triangles in `G` and `Gᶜ` equals
`∑ v, (3 d(v)² - 3(|V| - 1) d(v) + (|V| - 1)(|V| - 2))`. -/
theorem goodman_triangle_identity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    6 * (((G.cliqueFinset 3).card : ℝ) + ((Gᶜ.cliqueFinset 3).card : ℝ)) =
      ∑ v : V, (3 * (G.degree v : ℝ) ^ 2 -
        3 * ((Fintype.card V : ℝ) - 1) * (G.degree v : ℝ) +
        ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2)) := by
  have h2path := sum_same_color_two_paths G
  have htriG := card_ordered_tri_eq_six_mul G; have htriGc := card_ordered_tri_eq_six_mul Gᶜ
  let s2p (x y z : V) : ℝ :=
    if y ≠ z ∧ ((G.Adj x y ∧ G.Adj x z) ∨ (Gᶜ.Adj x y ∧ Gᶜ.Adj x z)) then 1 else 0
  let triG (x y z : V) : ℝ := if G.Adj x y ∧ G.Adj y z ∧ G.Adj x z then 1 else 0
  let triGc (x y z : V) : ℝ := if Gᶜ.Adj x y ∧ Gᶜ.Adj y z ∧ Gᶜ.Adj x z then 1 else 0
  let dist (x y z : V) : ℝ := if x ≠ y ∧ y ≠ z ∧ x ≠ z then 1 else 0
  have hpt : ∀ u v w : V,
      s2p u v w + s2p v w u + s2p w u v = 2 * (triG u v w + triGc u v w) + dist u v w := by
    intro u v w; dsimp [s2p, triG, triGc, dist]
    by_cases huv : u = v <;> by_cases hvw : v = w <;> by_cases huw : u = w
    all_goals try subst_vars
    all_goals try (simp [compl_adj]; done)
    by_cases g1 : G.Adj u v <;> by_cases g2 : G.Adj v w <;> by_cases g3 : G.Adj u w <;>
      simp [compl_adj, huv, hvw, huw, Ne.symm huv, Ne.symm hvw, Ne.symm huw,
        G.adj_comm, g1, g2, g3] <;> norm_num
  have hsum_pt : ∑ u : V, ∑ v : V, ∑ w : V, (s2p u v w + s2p v w u + s2p w u v) =
      ∑ u : V, ∑ v : V, ∑ w : V, (2 * (triG u v w + triGc u v w) + dist u v w) :=
    Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
      Finset.sum_congr rfl fun w _ ↦ hpt u v w
  have hcyc1 : (∑ u : V, ∑ v : V, ∑ w : V, s2p v w u) = ∑ v : V, ∑ w : V, ∑ u : V, s2p v w u := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hcyc2 : (∑ u : V, ∑ v : V, ∑ w : V, s2p w u v) = ∑ w : V, ∑ u : V, ∑ v : V, s2p w u v := by
    rw [Finset.sum_comm, show (∑ v : V, ∑ u : V, ∑ w : V, s2p w u v) =
      ∑ v : V, ∑ w : V, ∑ u : V, s2p w u v from Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm,
      Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hdist : (∑ u : V, ∑ v : V, ∑ w : V, dist u v w) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) := by
    by_cases hV0 : Fintype.card V = 0
    · simp [dist, hV0, card_eq_zero.mp hV0]
    · by_cases hV1 : Fintype.card V = 1
      · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hV1.le
        have hzero : ∀ u v w : V, dist u v w = 0 := fun u v w ↦ by
          dsimp [dist]; simp [Subsingleton.elim u v]
        simp [hzero, hV1]
      · have hV2 : 2 ≤ Fintype.card V := by omega
        have hnat : (∑ u : V, ∑ v : V, ∑ w : V, if u ≠ v ∧ v ≠ w ∧ u ≠ w then 1 else 0) =
            ∑ _u : V, (Fintype.card V - 1) * (Fintype.card V - 2) :=
          Finset.sum_congr rfl fun u _ ↦ by
            have h1 := sum_offDiag_indicator (Finset.univ.erase u)
            rw [card_erase_of_mem (mem_univ u), card_univ,
              show Fintype.card V - 1 - 1 = Fintype.card V - 2 from by omega] at h1
            simp_rw [show ∀ a b : V, (a ≠ b ∧ a ∈ Finset.univ.erase u ∧
              b ∈ Finset.univ.erase u) ↔ (u ≠ a ∧ a ≠ b ∧ u ≠ b) from fun a b ↦ by
                simp only [mem_erase, mem_univ, and_true]; tauto] at h1
            exact h1
        have hcast : (∑ u : V, ∑ v : V, ∑ w : V, dist u v w) =
            ((∑ _u : V, (Fintype.card V - 1) * (Fintype.card V - 2) : ℕ) : ℝ) := by
          dsimp only [dist]; exact_mod_cast hnat
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_sub hV2] at hcast
        norm_num at hcast; linarith
  have hsum_add : (∑ u : V, ∑ v : V, ∑ w : V, (s2p u v w + s2p v w u + s2p w u v)) =
      3 * (∑ v : V, ∑ u : V, ∑ w : V, s2p v u w) := by
    simp_rw [Finset.sum_add_distrib]; rw [hcyc1, hcyc2]; ring
  have htri_sum : (∑ u : V, ∑ v : V, ∑ w : V, (triG u v w + triGc u v w)) =
      6 * ((G.cliqueFinset 3).card : ℝ) + 6 * ((Gᶜ.cliqueFinset 3).card : ℝ) := by
    simp_rw [Finset.sum_add_distrib]; dsimp only [triG, triGc]; rw [htriG, htriGc]
  have hsum_rhs : (∑ u : V, ∑ v : V, ∑ w : V, (2 * (triG u v w + triGc u v w) + dist u v w)) =
      2 * (6 * ((G.cliqueFinset 3).card : ℝ) + 6 * ((Gᶜ.cliqueFinset 3).card : ℝ)) +
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rw [htri_sum, hdist]
  have hsplit : ∑ v : V, (3 * (G.degree v : ℝ) ^ 2 - 3 * ((Fintype.card V : ℝ) - 1) *
        (G.degree v : ℝ) + ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2)) =
      (3 * ∑ v : V, ((G.degree v : ℝ) * ((G.degree v : ℝ) - 1) + ((Fintype.card V : ℝ) - 1 -
        (G.degree v : ℝ)) * ((Fintype.card V : ℝ) - 2 - (G.degree v : ℝ))) -
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2)) / 2 := by
    rw [← show ∑ _v : V, ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) =
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) from by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring,
      Finset.mul_sum, ← Finset.sum_sub_distrib, show ∀ a b : ℝ, a = b / 2 ↔ 2 * a = b from
        fun a b ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hsplit]; change (∑ u : V, ∑ v : V, ∑ w : V, s2p u v w) = _ at h2path; linarith

/-- **Goodman's monochromatic triangle lower bound** via Cauchy–Schwarz
(`∑ v, d(v)² ≥ (∑ v, d(v))² / |V|`): on any finite simple graph `G` with `N = |V|`,
`6 * (#T(G) + #T(Gᶜ)) ≥ 3 (∑ v, d(v))² / N - 3(N - 1)(∑ v, d(v)) + N(N - 1)(N - 2)`, and
`24 * (#T(G) + #T(Gᶜ)) ≥ N * (N - 1) * (N - 5)`. -/
theorem goodman_triangle_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (3 * (∑ v : V, (G.degree v : ℝ)) ^ 2 / (Fintype.card V : ℝ) -
        3 * ((Fintype.card V : ℝ) - 1) * (∑ v : V, (G.degree v : ℝ)) +
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2)) ≤
      6 * (((G.cliqueFinset 3).card : ℝ) + ((Gᶜ.cliqueFinset 3).card : ℝ)) ∧
    (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 5) ≤
      24 * (((G.cliqueFinset 3).card : ℝ) + ((Gᶜ.cliqueFinset 3).card : ℝ)) := by
  have hid := goodman_triangle_identity G
  have hexp : ∑ v : V, (3 * (G.degree v : ℝ) ^ 2 - 3 * ((Fintype.card V : ℝ) - 1) *
        (G.degree v : ℝ) + ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2)) =
      3 * (∑ v : V, (G.degree v : ℝ) ^ 2) - 3 * ((Fintype.card V : ℝ) - 1) *
        (∑ v : V, (G.degree v : ℝ)) + (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) *
        ((Fintype.card V : ℝ) - 2) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [hexp] at hid
  have hcs : (∑ v : V, (G.degree v : ℝ)) ^ 2 ≤
      (Fintype.card V : ℝ) * ∑ v : V, (G.degree v : ℝ) ^ 2 := by
    simpa [Finset.card_univ] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V)) (f := fun v ↦ (G.degree v : ℝ))
  constructor
  · by_cases hV : Fintype.card V = 0
    · simp only [hV, card_eq_zero.mp hV, Nat.cast_zero, div_zero, Finset.sum_empty, mul_zero,
        zero_mul, sub_zero, add_zero]; positivity
    · have hNpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV)
      have hmul := mul_le_mul_of_nonneg_left ((div_le_iff₀ hNpos).mpr (by linarith :
        (∑ v : V, (G.degree v : ℝ)) ^ 2 ≤ (∑ v : V, (G.degree v : ℝ) ^ 2) * Fintype.card V))
        (by norm_num : (0 : ℝ) ≤ 3)
      rw [← mul_div_assoc] at hmul; linarith
  · have hsq : 0 ≤ ∑ v : V, (2 * (G.degree v : ℝ) - ((Fintype.card V : ℝ) - 1)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsq_exp : ∑ v : V, (2 * (G.degree v : ℝ) - ((Fintype.card V : ℝ) - 1)) ^ 2 =
        4 * (∑ v : V, (G.degree v : ℝ) ^ 2) - 4 * ((Fintype.card V : ℝ) - 1) *
        (∑ v : V, (G.degree v : ℝ)) + (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ^ 2 := by
      simp_rw [show ∀ v : V, (2 * (G.degree v : ℝ) - ((Fintype.card V : ℝ) - 1)) ^ 2 =
        4 * (G.degree v : ℝ) ^ 2 - 4 * ((Fintype.card V : ℝ) - 1) * (G.degree v : ℝ) +
        ((Fintype.card V : ℝ) - 1) ^ 2 from fun _ ↦ by ring, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith

private lemma six_mul_cliqueFinset_three_le_of_bookFree {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {K : ℕ} (hK : 1 ≤ K) (hfree : (bookGraph K).Free H) :
    6 * ((H.cliqueFinset 3).card : ℝ) ≤ ((K : ℝ) - 1) * ∑ v : V, (H.degree v : ℝ) := by
  have hfreeK := bookFree_iff_forall_commonNeighbors_lt.mp hfree
  have h6 : 6 * (H.cliqueFinset 3).card ≤ (K - 1) * ∑ v : V, H.degree v := by
    rw [← sum_card_inter_neighborFinset_eq_six_mul_card_cliqueFinset_three H, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    calc ∑ v ∈ H.neighborFinset u, (H.neighborFinset u ∩ H.neighborFinset v).card
        ≤ ∑ _v ∈ H.neighborFinset u, (K - 1) := Finset.sum_le_sum fun v hv ↦ by
            have := hfreeK ((H.mem_neighborFinset u v).mp hv); omega
      _ = (K - 1) * H.degree u := by
          rw [Finset.sum_const, card_neighborFinset_eq_degree, smul_eq_mul, mul_comm]
  have hcast : (6 * ((H.cliqueFinset 3).card : ℝ)) ≤
      (((K - 1 : ℕ) : ℝ) * ∑ v : V, (H.degree v : ℝ)) := by exact_mod_cast h6
  rwa [Nat.cast_sub hK, Nat.cast_one] at hcast

/-- **General Rousseau–Sheehan quadratic criterion for book Ramsey numbers.** If `1 ≤ A`, `1 ≤ B`,
`1 ≤ N`, and the quadratic `3 d² - (3(N - 1) + A - B) d + (N - 1)(N - 1 - B)` is strictly positive
for every `d ∈ [0, N - 1]`, then `edgeRamseyNumber₂ (bookGraph A) (bookGraph B) ≤ N`. -/
theorem edgeRamseyNumber₂_bookGraph_le_of_quad_pos {A B N : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hN : 1 ≤ N)
    (hquad : ∀ d : ℝ, 0 ≤ d → d ≤ (N : ℝ) - 1 →
      0 < 3 * d ^ 2 - (3 * ((N : ℝ) - 1) + (A : ℝ) - (B : ℝ)) * d +
        ((N : ℝ) - 1) * ((N : ℝ) - 1 - (B : ℝ))) :
    edgeRamseyNumber₂ (bookGraph A) (bookGraph B) ≤ N := by
  rw [edgeRamseyNumber₂_le_iff_forall_isContained_or_compl]; intro G; classical
  by_contra hnot; rw [not_or] at hnot
  have hubG := six_mul_cliqueFinset_three_le_of_bookFree G hA hnot.1
  have hubGc := six_mul_cliqueFinset_three_le_of_bookFree Gᶜ hB hnot.2
  rw [show ∑ v : Fin N, (Gᶜ.degree v : ℝ) = ∑ v : Fin N, ((N : ℝ) - 1 - (G.degree v : ℝ)) from
    Finset.sum_congr rfl fun v _ ↦ by simpa [Fintype.card_fin] using cast_degree_compl G v] at hubGc
  have hgood := (goodman_triangle_bound G).1; rw [Fintype.card_fin] at hgood
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let d : ℝ := (∑ v : Fin N, (G.degree v : ℝ)) / (N : ℝ)
  have hsum_eq : ∑ v : Fin N, (G.degree v : ℝ) = (N : ℝ) * d := by dsimp [d]; field_simp [hNpos.ne']
  have hd_nonneg : 0 ≤ d := div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hNpos.le
  have hd_le : d ≤ (N : ℝ) - 1 := by
    rw [div_le_iff₀ hNpos]
    have hsum_le := (Finset.sum_le_sum fun v _ ↦ by
      have hc : (G.degree v : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by simpa [Fintype.card_fin] using degree_le_card_sub_one G v)
      rwa [Nat.cast_sub hN, Nat.cast_one] at hc :
      ∑ v : Fin N, (G.degree v : ℝ) ≤ ∑ _v : Fin N, ((N : ℝ) - 1))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le; linarith
  have hsum_compl : ∑ v : Fin N, ((N : ℝ) - 1 - (G.degree v : ℝ)) =
      (N : ℝ) * ((N : ℝ) - 1) - (N : ℝ) * d := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hsum_eq]
  rw [hsum_eq] at hgood hubG; rw [hsum_compl] at hubGc
  rw [show 3 * ((N : ℝ) * d) ^ 2 / (N : ℝ) = (N : ℝ) * (3 * d ^ 2) by
    field_simp [hNpos.ne']] at hgood
  have hpos_prod := mul_pos hNpos (hquad d hd_nonneg hd_le); linarith

/-- **Rousseau–Sheehan diagonal book Ramsey upper bound.** For every `n ≥ 1`,
`edgeRamseyNumber₂ (bookGraph n) (bookGraph n) ≤ 4 * n + 2`. -/
theorem edgeRamseyNumber₂_bookGraph_le_four_mul_add_two (n : ℕ) (hn : 1 ≤ n) :
    edgeRamseyNumber₂ (bookGraph n) (bookGraph n) ≤ 4 * n + 2 := by
  refine edgeRamseyNumber₂_bookGraph_le_of_quad_pos hn hn (by omega) fun d _ _ ↦ ?_; push_cast
  have hsq : 0 ≤ (2 * d - (4 * (n : ℝ) + 1)) ^ 2 := sq_nonneg _
  have hid : 4 * (3 * d ^ 2 - (3 * (4 * (n : ℝ) + 2 - 1) + (n : ℝ) - (n : ℝ)) * d +
      (4 * (n : ℝ) + 2 - 1) * (4 * (n : ℝ) + 2 - 1 - (n : ℝ))) =
      3 * (2 * d - (4 * (n : ℝ) + 1)) ^ 2 + (4 * (n : ℝ) + 1) := by ring
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn; linarith

/-- **Rousseau–Sheehan near-diagonal book Ramsey upper bound.** For every `n ≥ 1`,
`edgeRamseyNumber₂ (bookGraph (n - 1)) (bookGraph n) ≤ 4 * n`. -/
theorem edgeRamseyNumber₂_bookGraph_pred_le_four_mul (n : ℕ) (hn : 1 ≤ n) :
    edgeRamseyNumber₂ (bookGraph (n - 1)) (bookGraph n) ≤ 4 * n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [Nat.sub_self, Nat.mul_one, edgeRamseyNumber₂_le_iff_forall_isContained_or_compl]; intro G
    by_cases hempty : G = ⊥
    · subst hempty; right; rw [compl_bot]
      exact isContained_top_iff.mpr ⟨⟨fun | .inl 0 => 0 | .inl 1 => 1 | .inr 0 => 2,
        fun a b h ↦ by rcases a with a | a <;> rcases b with b | b <;>
          fin_cases a <;> fin_cases b <;> first | rfl | cases h⟩⟩
    · left; obtain ⟨e, he⟩ := edgeSet_nonempty.mpr hempty
      induction e using Sym2.inductionOn with | mk u v =>
      exact ⟨Copy.bookGraphOfCommonNeighbors G (S := ∅) he (by simp) (Nat.zero_le _)⟩
  · refine edgeRamseyNumber₂_bookGraph_le_of_quad_pos (by omega) hn (by omega) fun d _ _ ↦ ?_
    rw [Nat.cast_sub hn]; push_cast
    have hsq : 0 ≤ (6 * d - (12 * (n : ℝ) - 4)) ^ 2 := sq_nonneg _
    have hid : 12 * (3 * d ^ 2 - (3 * (4 * (n : ℝ) - 1) + ((n : ℝ) - 1) - (n : ℝ)) * d +
        (4 * (n : ℝ) - 1) * (4 * (n : ℝ) - 1 - (n : ℝ))) =
        (6 * d - (12 * (n : ℝ) - 4)) ^ 2 + (12 * (n : ℝ) - 4) := by ring
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith

/-- **Rousseau–Sheehan off-diagonal deficit upper bound.** For `2 ≤ n`, `a < n`, `b < n`, and
`1 ≤ a + b`, `edgeRamseyNumber₂ (bookGraph (n - a)) (bookGraph (n - b)) + a + b ≤ 4 * n + 1`. -/
theorem edgeRamseyNumber₂_bookGraph_sub_add_le_four_mul_add_one {n a b : ℕ} (hn2 : 2 ≤ n)
    (ha : a < n) (hb : b < n) (hab : 1 ≤ a + b) :
    edgeRamseyNumber₂ (bookGraph (n - a)) (bookGraph (n - b)) + a + b ≤ 4 * n + 1 := by
  suffices h : edgeRamseyNumber₂ (bookGraph (n - a)) (bookGraph (n - b)) ≤ 4 * n + 1 - a - b by
    omega
  refine edgeRamseyNumber₂_bookGraph_le_of_quad_pos (by omega) (by omega) (by omega) fun d _ _ ↦ ?_
  rw [show ((4 * n + 1 - a - b : ℕ) : ℝ) = 4 * (n : ℝ) + 1 - (a : ℝ) - (b : ℝ) from by
    rw [Nat.cast_sub (by omega : b ≤ 4 * n + 1 - a), Nat.cast_sub (by omega : a ≤ 4 * n + 1)]
    push_cast; ring, Nat.cast_sub ha.le, Nat.cast_sub hb.le]
  let L : ℝ := 12 * (n : ℝ) - 4 * (a : ℝ) - 2 * (b : ℝ)
  have hsq : 0 ≤ (6 * d - L) ^ 2 := sq_nonneg _
  have hid : 12 * (3 * d ^ 2 - (3 * (4 * (n : ℝ) + 1 - (a : ℝ) - (b : ℝ) - 1) +
        ((n : ℝ) - (a : ℝ)) - ((n : ℝ) - (b : ℝ))) * d +
      (4 * (n : ℝ) + 1 - (a : ℝ) - (b : ℝ) - 1) *
        (4 * (n : ℝ) + 1 - (a : ℝ) - (b : ℝ) - 1 - ((n : ℝ) - (b : ℝ)))) =
      (6 * d - L) ^ 2 + (12 * (n : ℝ) * ((a : ℝ) + (b : ℝ)) - 4 * (a : ℝ) ^ 2 -
        4 * (b : ℝ) ^ 2 - 4 * (a : ℝ) * (b : ℝ)) := by dsimp [L]; ring
  have haR : (a : ℝ) ≤ (n : ℝ) - 1 := by linarith [(by exact_mod_cast ha : (a : ℝ) + 1 ≤ n)]
  have hbR : (b : ℝ) ≤ (n : ℝ) - 1 := by linarith [(by exact_mod_cast hb : (b : ℝ) + 1 ≤ n)]
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a; have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hab1 : (1 : ℝ) ≤ (a : ℝ) + (b : ℝ) := by exact_mod_cast hab
  have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  nlinarith

end GoodmanAndRousseauSheehan

/-! ### 3. Explicit Critical Graphs and Exact Small Book Ramsey Numbers -/

section CriticalGraphs

private lemma card_commonNeighbors_translate {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (e : V ≃ V)
    (he : ∀ x y : V, H.Adj (e x) (e y) ↔ H.Adj x y) (u v : V) :
    (H.neighborFinset (e u) ∩ H.neighborFinset (e v)).card =
      (H.neighborFinset u ∩ H.neighborFinset v).card :=
  Finset.card_nbij e.symm (fun w hw ↦ by
    rw [mem_coe, mem_inter, mem_neighborFinset, mem_neighborFinset] at hw ⊢
    exact ⟨(he u (e.symm w)).mp (by simpa using hw.1), (he v (e.symm w)).mp (by simpa using hw.2)⟩)
    (fun _ _ _ _ h ↦ e.symm.injective h) (fun w hw ↦ ⟨e w, by
      rw [mem_coe, mem_inter, mem_neighborFinset, mem_neighborFinset] at hw ⊢
      exact ⟨(he u w).mpr hw.1, (he v w).mpr hw.2⟩, e.symm_apply_apply w⟩)

private lemma degree_translate {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (e : V ≃ V)
    (he : ∀ x y : V, H.Adj (e x) (e y) ↔ H.Adj x y) (u : V) :
    H.degree (e u) = H.degree u := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  exact Finset.card_nbij e.symm (fun w hw ↦ by
    rw [mem_coe, mem_neighborFinset] at hw ⊢; exact (he u (e.symm w)).mp (by simpa using hw))
    (fun _ _ _ _ h ↦ e.symm.injective h) (fun w hw ↦ ⟨e w, by
      rw [mem_coe, mem_neighborFinset] at hw ⊢; exact (he u w).mpr hw, e.symm_apply_apply w⟩)

/-- `cycleGraph 5` (`C₅`, the $5$-vertex Paley graph) is `bookGraph 1`-free. -/
theorem bookFree_cycleGraph_five : (bookGraph 1).Free (cycleGraph 5) :=
  bookFree_iff_forall_commonNeighbors_lt.mpr (by decide)

/-- The complement `(cycleGraph 5)ᶜ` is `bookGraph 1`-free. -/
theorem bookFree_compl_cycleGraph_five : (bookGraph 1).Free (cycleGraph 5)ᶜ :=
  bookFree_iff_forall_commonNeighbors_lt.mpr (by decide)

/-- The $3 \times 3$ rook's graph `(⊤ : SimpleGraph (Fin 3)) □ ⊤` is `4`-regular. -/
theorem isRegularOfDegree_top_boxProd_top_fin_three :
    ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))).IsRegularOfDegree 4 := fun v ↦ by
  rw [degree_boxProd]
  revert v; decide

/-- The $3 \times 3$ rook's graph `(⊤ : SimpleGraph (Fin 3)) □ ⊤` is `bookGraph 2`-free. -/
theorem bookFree_top_boxProd_top_fin_three :
    (bookGraph 2).Free ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))) := by
  let _ : DecidableRel ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))).Adj :=
    fun u v ↦ inferInstanceAs (Decidable (u.1 ≠ v.1 ∧ u.2 = v.2 ∨ u.2 ≠ v.2 ∧ u.1 = v.1))
  exact bookFree_iff_forall_commonNeighbors_lt.mpr (by decide)

/-- The complement `((⊤ : SimpleGraph (Fin 3)) □ ⊤)ᶜ` is `bookGraph 2`-free. -/
theorem bookFree_compl_top_boxProd_top_fin_three :
    (bookGraph 2).Free ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3)))ᶜ := by
  let _ : DecidableRel ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))).Adj :=
    fun u v ↦ inferInstanceAs (Decidable (u.1 ≠ v.1 ∧ u.2 = v.2 ∨ u.2 ≠ v.2 ∧ u.1 = v.1))
  exact bookFree_iff_forall_commonNeighbors_lt.mpr (by decide)

/-- The $13$-vertex Paley graph on `ZMod 13` with quadratic-residue jump set
`{1, 3, 4, 9, 10, 12}`. -/
def paleyThirteen : SimpleGraph (ZMod 13) where
  Adj u v := u ≠ v ∧ u - v ∈ ({1, 3, 4, 9, 10, 12} : Finset (ZMod 13))
  symm.symm u v := by revert u v; decide
  loopless.irrefl u h := h.1 rfl

/-- Definitional unfolding of adjacency in `SimpleGraph.paleyThirteen`. -/
theorem paleyThirteen_def (u v : ZMod 13) :
    paleyThirteen.Adj u v = (u ≠ v ∧ u - v ∈ ({1, 3, 4, 9, 10, 12} : Finset (ZMod 13))) := rfl

/-- Decidable adjacency for `SimpleGraph.paleyThirteen`. -/
instance instDecidableRelPaleyThirteenAdj : DecidableRel paleyThirteen.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ u - v ∈ ({1, 3, 4, 9, 10, 12} : Finset (ZMod 13))))

@[simp, grind =] theorem paleyThirteen_adj {u v : ZMod 13} :
    paleyThirteen.Adj u v ↔ u ≠ v ∧ u - v ∈ ({1, 3, 4, 9, 10, 12} : Finset (ZMod 13)) := Iff.rfl

/-- `paleyThirteen` is `6`-regular. -/
theorem isRegularOfDegree_paleyThirteen : paleyThirteen.IsRegularOfDegree 6 := by
  intro v; revert v; decide

/-- `paleyThirteen` is `bookGraph 3`-free. -/
theorem bookFree_paleyThirteen : (bookGraph 3).Free paleyThirteen :=
  bookFree_iff_forall_commonNeighbors_lt.mpr (by decide)

/-- The complement `paleyThirteenᶜ` is `bookGraph 3`-free. -/
theorem bookFree_compl_paleyThirteen : (bookGraph 3).Free paleyThirteenᶜ :=
  bookFree_iff_forall_commonNeighbors_lt.mpr (by decide)

/-- The $17$-vertex Paley graph on `ZMod 17`, where distinct vertices `u` and `v` are adjacent iff
`u - v` is a nonzero square in `ZMod 17`. -/
def paleySeventeen : SimpleGraph (ZMod 17) where
  Adj u v := u ≠ v ∧ ∃ x : ZMod 17, x ≠ 0 ∧ u - v = x * x
  symm.symm u v := by
    rintro ⟨hne, x, hx, hsub⟩; have h16 : (4 * 4 : ZMod 17) = -1 := by decide
    refine ⟨hne.symm, 4 * x, fun h4 ↦ hx ?_, ?_⟩
    · have : (4 * 4 : ZMod 17) * x = 0 := by rw [mul_assoc, h4, mul_zero]
      rwa [h16, neg_one_mul, neg_eq_zero] at this
    · calc v - u = -(u - v) := (neg_sub u v).symm
        _ = (-1) * (x * x) := by rw [hsub]; ring
        _ = (4 * x) * (4 * x) := by rw [← h16]; ring
  loopless.irrefl u h := h.1 rfl

/-- Definitional unfolding of adjacency in `SimpleGraph.paleySeventeen`. -/
theorem paleySeventeen_def (u v : ZMod 17) :
    paleySeventeen.Adj u v = (u ≠ v ∧ ∃ x : ZMod 17, x ≠ 0 ∧ u - v = x * x) := rfl

/-- Decidable adjacency for `SimpleGraph.paleySeventeen`. -/
instance instDecidableRelPaleySeventeenAdj : DecidableRel paleySeventeen.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ∃ x : ZMod 17, x ≠ 0 ∧ u - v = x * x))

@[simp, grind =] theorem paleySeventeen_adj {u v : ZMod 17} :
    paleySeventeen.Adj u v ↔ u ≠ v ∧ ∃ x : ZMod 17, x ≠ 0 ∧ u - v = x * x := Iff.rfl

private lemma paleySeventeen_adj_translate (u v d : ZMod 17) :
    paleySeventeen.Adj (u + d) (v + d) ↔ paleySeventeen.Adj u v := by
  simp only [paleySeventeen_adj, ne_eq, add_left_inj, add_sub_add_right_eq_sub]

private lemma paleySeventeen_compl_adj_translate (u v d : ZMod 17) :
    paleySeventeenᶜ.Adj (u + d) (v + d) ↔ paleySeventeenᶜ.Adj u v := by
  simp only [compl_adj, ne_eq, add_left_inj, paleySeventeen_adj_translate]

private lemma bookFree_zmod_of_zero {m n : ℕ} [NeZero m] (H : SimpleGraph (ZMod m))
    [DecidableRel H.Adj] (htr : ∀ x y d : ZMod m, H.Adj (x + d) (y + d) ↔ H.Adj x y)
    (h0 : ∀ d : ZMod m, H.Adj 0 d → (H.neighborFinset 0 ∩ H.neighborFinset d).card < n) :
    (bookGraph n).Free H := by
  rw [bookFree_iff_forall_commonNeighbors_lt]; intro u v huv
  let τ : ZMod m ≃ ZMod m := Equiv.addRight u
  have huv' : H.Adj (τ 0) (τ (v - u)) := by simpa [τ] using huv
  rw [show u = τ 0 from (zero_add u).symm, show v = τ (v - u) from (sub_add_cancel v u).symm,
    card_commonNeighbors_translate H τ (fun x y ↦ htr x y u)]
  exact h0 (v - u) ((htr 0 (v - u) u).mp huv')

/-- `paleySeventeen` is `8`-regular. -/
theorem isRegularOfDegree_paleySeventeen : paleySeventeen.IsRegularOfDegree 8 := fun v ↦ by
  rw [← zero_add v, ← show paleySeventeen.degree 0 = 8 from by decide]
  exact degree_translate paleySeventeen (Equiv.addRight v)
    (fun x y ↦ paleySeventeen_adj_translate x y v) 0

/-- `paleySeventeen` is `bookGraph 4`-free. -/
theorem bookFree_paleySeventeen : (bookGraph 4).Free paleySeventeen :=
  bookFree_zmod_of_zero paleySeventeen paleySeventeen_adj_translate (by decide)

/-- The complement `paleySeventeenᶜ` is `bookGraph 4`-free. -/
theorem bookFree_compl_paleySeventeen : (bookGraph 4).Free paleySeventeenᶜ :=
  bookFree_zmod_of_zero paleySeventeenᶜ paleySeventeen_compl_adj_translate (by decide)

/-- Rousseau–Sheehan's $9$-regular $20$-vertex critical graph on `Fin 2 × ZMod 10`, with circulant
blocks `A = {1, 2, 8, 9}` on `{0} × ZMod 10`, `B = {3, 4, 6, 7}` on `{1} × ZMod 10`, and cross
edges `(0, x) ~ (1, y) ↔ y - x ∈ {0, 2, 3, 4, 6}`. -/
def bookFiveCritical : SimpleGraph (Fin 2 × ZMod 10) where
  Adj u v := match u.1, v.1 with
    | 0, 0 => u.2 ≠ v.2 ∧ v.2 - u.2 ∈ ({1, 2, 8, 9} : Finset (ZMod 10))
    | 1, 1 => u.2 ≠ v.2 ∧ v.2 - u.2 ∈ ({3, 4, 6, 7} : Finset (ZMod 10))
    | 0, 1 => v.2 - u.2 ∈ ({0, 2, 3, 4, 6} : Finset (ZMod 10))
    | 1, 0 => u.2 - v.2 ∈ ({0, 2, 3, 4, 6} : Finset (ZMod 10))
  symm.symm u v := by
    rcases u with ⟨i, x⟩; rcases v with ⟨j, y⟩; fin_cases i <;> fin_cases j <;> dsimp only
    exacts [by revert x y; decide, id, id, by revert x y; decide]
  loopless.irrefl u := by rcases u with ⟨i, x⟩; fin_cases i <;> exact fun h ↦ h.1 rfl

/-- Decidable adjacency for `SimpleGraph.bookFiveCritical`. -/
instance instDecidableRelBookFiveCriticalAdj : DecidableRel bookFiveCritical.Adj :=
  fun u v ↦ match u, v with
  | (0, x), (0, y) => inferInstanceAs (Decidable (x ≠ y ∧ y - x ∈ ({1, 2, 8, 9} : Finset _)))
  | (1, x), (1, y) => inferInstanceAs (Decidable (x ≠ y ∧ y - x ∈ ({3, 4, 6, 7} : Finset _)))
  | (0, x), (1, y) => inferInstanceAs (Decidable (y - x ∈ ({0, 2, 3, 4, 6} : Finset _)))
  | (1, x), (0, y) => inferInstanceAs (Decidable (x - y ∈ ({0, 2, 3, 4, 6} : Finset _)))

@[simp, grind =] theorem bookFiveCritical_adj_zero_zero {x y : ZMod 10} :
    bookFiveCritical.Adj (0, x) (0, y) ↔ x ≠ y ∧ y - x ∈ ({1, 2, 8, 9} : Finset _) := Iff.rfl

@[simp, grind =] theorem bookFiveCritical_adj_one_one {x y : ZMod 10} :
    bookFiveCritical.Adj (1, x) (1, y) ↔ x ≠ y ∧ y - x ∈ ({3, 4, 6, 7} : Finset _) := Iff.rfl

@[simp, grind =] theorem bookFiveCritical_adj_zero_one {x y : ZMod 10} :
    bookFiveCritical.Adj (0, x) (1, y) ↔ y - x ∈ ({0, 2, 3, 4, 6} : Finset _) := Iff.rfl

@[simp, grind =] theorem bookFiveCritical_adj_one_zero {x y : ZMod 10} :
    bookFiveCritical.Adj (1, x) (0, y) ↔ x - y ∈ ({0, 2, 3, 4, 6} : Finset _) := Iff.rfl

/-- Definitional characterization of adjacency in `SimpleGraph.bookFiveCritical`. -/
theorem bookFiveCritical_def (u v : Fin 2 × ZMod 10) :
    bookFiveCritical.Adj u v ↔
      (u.1 = 0 ∧ v.1 = 0 ∧ u.2 ≠ v.2 ∧ v.2 - u.2 ∈ ({1, 2, 8, 9} : Finset (ZMod 10))) ∨
      (u.1 = 1 ∧ v.1 = 1 ∧ u.2 ≠ v.2 ∧ v.2 - u.2 ∈ ({3, 4, 6, 7} : Finset (ZMod 10))) ∨
      (u.1 = 0 ∧ v.1 = 1 ∧ v.2 - u.2 ∈ ({0, 2, 3, 4, 6} : Finset (ZMod 10))) ∨
      (u.1 = 1 ∧ v.1 = 0 ∧ u.2 - v.2 ∈ ({0, 2, 3, 4, 6} : Finset (ZMod 10))) := by
  rcases u with ⟨i, x⟩; rcases v with ⟨j, y⟩; fin_cases i <;> fin_cases j <;> simp

private def bookFiveShift (d : ZMod 10) : Fin 2 × ZMod 10 ≃ Fin 2 × ZMod 10 :=
  Equiv.prodCongr (Equiv.refl (Fin 2)) (Equiv.addRight d)

private lemma bookFiveCritical_adj_shift (u v : Fin 2 × ZMod 10) (d : ZMod 10) :
    bookFiveCritical.Adj (bookFiveShift d u) (bookFiveShift d v) ↔ bookFiveCritical.Adj u v := by
  rcases u with ⟨i, x⟩; rcases v with ⟨j, y⟩
  fin_cases i <;> fin_cases j <;> simp [bookFiveShift, add_left_inj, add_sub_add_right_eq_sub]

private lemma bookFiveCritical_compl_adj_shift (u v : Fin 2 × ZMod 10) (d : ZMod 10) :
    bookFiveCriticalᶜ.Adj (bookFiveShift d u) (bookFiveShift d v) ↔ bookFiveCriticalᶜ.Adj u v := by
  simp only [compl_adj, ne_eq, (bookFiveShift d).injective.eq_iff, bookFiveCritical_adj_shift]

private lemma bookFree_bookFive_of_zero (H : SimpleGraph (Fin 2 × ZMod 10)) [DecidableRel H.Adj]
    (htr : ∀ u v : Fin 2 × ZMod 10, ∀ d : ZMod 10,
      H.Adj (bookFiveShift d u) (bookFiveShift d v) ↔ H.Adj u v)
    (h0 : ∀ (b : Fin 2) (w : Fin 2 × ZMod 10), H.Adj (b, 0) w →
      (H.neighborFinset (b, 0) ∩ H.neighborFinset w).card < 5) :
    (bookGraph 5).Free H := by
  rw [bookFree_iff_forall_commonNeighbors_lt]; rintro ⟨i, x⟩ ⟨j, y⟩ huv
  have hu : bookFiveShift x (i, 0) = (i, x) := by ext <;> simp [bookFiveShift]
  have hv : bookFiveShift x (j, y - x) = (j, y) := by ext <;> simp [bookFiveShift]
  rw [← hu, ← hv, card_commonNeighbors_translate H (bookFiveShift x) (fun a b ↦ htr a b x)]
  exact h0 i (j, y - x) ((htr (i, 0) (j, y - x) x).mp (by rwa [hu, hv]))

/-- `bookFiveCritical` is `9`-regular. -/
theorem isRegularOfDegree_bookFiveCritical : bookFiveCritical.IsRegularOfDegree 9 := by
  rintro ⟨i, x⟩
  have hbase : ∀ b : Fin 2, bookFiveCritical.degree (b, 0) = 9 := by decide
  rw [← show bookFiveShift x (i, 0) = (i, x) from by ext <;> simp [bookFiveShift],
    degree_translate bookFiveCritical (bookFiveShift x)
      (fun a b ↦ bookFiveCritical_adj_shift a b x) (i, 0), hbase i]

/-- `bookFiveCritical` is `bookGraph 5`-free. -/
theorem bookFree_bookFiveCritical : (bookGraph 5).Free bookFiveCritical :=
  bookFree_bookFive_of_zero bookFiveCritical bookFiveCritical_adj_shift (by decide)

/-- The complement `bookFiveCriticalᶜ` is `bookGraph 5`-free. -/
theorem bookFree_compl_bookFiveCritical : (bookGraph 5).Free bookFiveCriticalᶜ :=
  bookFree_bookFive_of_zero bookFiveCriticalᶜ bookFiveCritical_compl_adj_shift (by decide)

end CriticalGraphs

/-! ### 4. Exact Small Book Ramsey Numbers -/

section ExactSmallBookRamsey

private lemma card_inter_add_card_inter_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {x : V} (hx : x ∉ S) :
    (G.neighborFinset x ∩ S).card + (Gᶜ.neighborFinset x ∩ S).card = S.card := by
  rw [← card_union_of_disjoint (Finset.disjoint_left.mpr fun z h1 h2 ↦
    ((compl_adj G x z).mp ((Gᶜ.mem_neighborFinset x z).mp (mem_inter.mp h2).1)).2
      ((G.mem_neighborFinset x z).mp (mem_inter.mp h1).1))]
  congr 1; ext z; simp only [mem_union, mem_inter, mem_neighborFinset, compl_adj]
  refine ⟨fun h ↦ h.elim And.right And.right, fun hz ↦ ?_⟩
  by_cases hxz : G.Adj x z
  · exact Or.inl ⟨hxz, hz⟩
  · exact Or.inr ⟨⟨fun hEq ↦ hx (hEq ▸ hz), hxz⟩, hz⟩

private lemma card_inter_add_card_inter_compl_mem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {x : V} (hx : x ∈ S) :
    (G.neighborFinset x ∩ S).card + (Gᶜ.neighborFinset x ∩ S).card + 1 = S.card := by
  have h := card_inter_add_card_inter_compl G (notMem_erase x S)
  have hfix : ∀ H : SimpleGraph V, [DecidableRel H.Adj] →
      H.neighborFinset x ∩ S.erase x = H.neighborFinset x ∩ S := fun H _ ↦ by
    ext z; simp only [mem_inter, mem_erase, mem_neighborFinset]
    exact ⟨fun ⟨a, _, b⟩ ↦ ⟨a, b⟩, fun ⟨a, b⟩ ↦ ⟨a, a.ne.symm, b⟩⟩
  rw [hfix G, hfix Gᶜ, card_erase_of_mem hx] at h; have := Finset.card_pos.mpr ⟨x, hx⟩; omega

private lemma mem_compl_neighbor_of_not_adj {V : Type*} {G : SimpleGraph V} {x y : V}
    (hne : x ≠ y) (hna : ¬ G.Adj x y) : Gᶜ.Adj x y := (compl_adj G x y).mpr ⟨hne, hna⟩

private lemma compl_induce_isContained_compl {V : Type*} (G : SimpleGraph V) (S : Set V) :
    (G.induce S)ᶜ ⊑ Gᶜ :=
  ⟨⟨⟨Subtype.val, fun {x y} hxy ↦ by
    obtain ⟨hne, hna⟩ := (compl_adj (G.induce S) x y).mp hxy
    exact mem_compl_neighbor_of_not_adj (Subtype.val_injective.ne hne) hna⟩, Subtype.val_injective⟩⟩

private lemma sum_card_inter_comm {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A B : Finset V) :
    ∑ a ∈ A, (H.neighborFinset a ∩ B).card = ∑ b ∈ B, (H.neighborFinset b ∩ A).card := by
  rw [show ∑ a ∈ A, (H.neighborFinset a ∩ B).card =
      ∑ a ∈ A, ∑ b ∈ B, if H.Adj a b then 1 else 0 from Finset.sum_congr rfl fun a _ ↦ by
        rw [← card_filter]; congr 1; ext b; simp [mem_neighborFinset, and_comm],
    Finset.sum_comm, show ∑ b ∈ B, ∑ a ∈ A, (if H.Adj a b then 1 else 0) =
      ∑ b ∈ B, ∑ a ∈ A, if H.Adj b a then 1 else 0 from Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun a _ ↦ by simp [H.adj_comm]]
  exact Finset.sum_congr rfl fun b _ ↦ by
    rw [← card_filter]; congr 1; ext a; simp [mem_neighborFinset, and_comm]

private lemma card_neighborFinset_induce_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {v : V} (hSN : S ⊆ G.neighborFinset v)
    (x : S) :
    ((G.induce (S : Set V)).neighborFinset x).card ≤
      (G.neighborFinset v ∩ G.neighborFinset x.val).card :=
  Finset.card_le_card_of_injOn Subtype.val (fun y hy ↦ mem_coe.mpr (mem_inter.mpr ⟨hSN y.property,
    (G.mem_neighborFinset x.val y.val).mpr (((G.induce
        (S : Set V)).mem_neighborFinset x y).mp hy)⟩))
    (fun _ _ _ _ hEq ↦ Subtype.ext hEq)

private lemma sum_neighborFinset_add_eq {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {d : ℕ} (hreg : H.IsRegularOfDegree d) (f : V → ℕ) :
    ∑ x : V, ∑ y ∈ H.neighborFinset x, (f x + f y) = 2 * d * ∑ x : V, f x := by
  classical
  have h1 : ∑ x : V, ∑ _y ∈ H.neighborFinset x, f x = d * ∑ x : V, f x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_const, card_neighborFinset_eq_degree, hreg x, smul_eq_mul]
  have h2 : ∑ x : V, ∑ y ∈ H.neighborFinset x, f y = d * ∑ y : V, f y := by
    rw [show ∑ x : V, ∑ y ∈ H.neighborFinset x, f y =
      ∑ x : V, ∑ y : V, if H.Adj x y then f y else 0 from Finset.sum_congr rfl fun x _ ↦ by
        rw [← Finset.sum_filter]; congr 1; ext y; simp [mem_neighborFinset],
      Finset.sum_comm, show ∑ y : V, ∑ x : V, (if H.Adj x y then f y else 0) =
        ∑ y : V, ∑ x : V, (if H.Adj y x then f y else 0) from Finset.sum_congr rfl fun y _ ↦
          Finset.sum_congr rfl fun x _ ↦ by simp [H.adj_comm], Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by
      rw [← Finset.sum_filter, show Finset.univ.filter (H.Adj y) = H.neighborFinset y from by
        ext x; simp [mem_neighborFinset], Finset.sum_const, card_neighborFinset_eq_degree,
        hreg y, smul_eq_mul]
  simp_rw [Finset.sum_add_distrib, h1, h2]; ring

private lemma bookGraph_two_isContained_top_four : bookGraph 2 ⊑ (⊤ : SimpleGraph (Fin 4)) :=
  bookGraphTwoIsoTopFourDeleteEdge.isContained.trans (IsContained.of_le (deleteEdges_le _))

/-- Exact book Ramsey number $r(B_1, B_1) = 6$, via $B_1 \simeq_g K_3$ and $R(3, 3) = 6$. -/
theorem edgeRamseyNumber₂_bookGraph_one_one :
    edgeRamseyNumber₂ (bookGraph 1) (bookGraph 1) = 6 := by
  rw [edgeRamseyNumber₂_eq_of_iso bookGraphOneIsoTopThree bookGraphOneIsoTopThree,
    ← cliqueRamsey_def]
  exact cliqueRamsey_three_three

/-- Exact off-diagonal book Ramsey number $r(B_1, B_2) = 7$. -/
theorem edgeRamseyNumber₂_bookGraph_one_two :
    edgeRamseyNumber₂ (bookGraph 1) (bookGraph 2) = 7 := by
  apply le_antisymm
  · rw [edgeRamseyNumber₂_le_iff_forall_isContained_or_compl]; intro G; classical
    by_contra hnot; rw [not_or] at hnot
    have htri : ∀ u v w : Fin 7, G.Adj u v → G.Adj u w → ¬ G.Adj v w := fun u v w huv huw hvw ↦
      hnot.1 ⟨Copy.bookGraphOfCommonNeighbors G huv
        (fun z hz ↦ by rw [mem_singleton.mp hz]; exact ⟨huw, hvw⟩) (by simp)⟩
    have hdeg_le3 : ∀ u : Fin 7, G.degree u ≤ 3 := fun u ↦ by
      by_contra! h4
      obtain ⟨S, hSN, hScard⟩ := Finset.exists_subset_card_eq
        (by rwa [card_neighborFinset_eq_degree] : 4 ≤ (G.neighborFinset u).card)
      exact hnot.2 (bookGraph_two_isContained_top_four.trans
        ((not_cliqueFree_iff_top_isContained 4).mp
          (⟨fun x hx y hy hxy ↦ mem_compl_neighbor_of_not_adj hxy (htri u x y
            ((G.mem_neighborFinset u x).mp (hSN hx)) ((G.mem_neighborFinset u y).mp (hSN hy))),
            hScard⟩ : Gᶜ.IsNClique 4 S).not_cliqueFree))
    have htri0 : (G.cliqueFinset 3).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro K hK
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ :=
        Finset.card_eq_three.mp (G.mem_cliqueFinset_iff.mp hK).card_eq
      have hcl := (G.mem_cliqueFinset_iff.mp hK).isClique
      exact htri a b c (hcl (by simp) (by simp) hab) (hcl (by simp) (by simp) hac)
        (hcl (by simp) (by simp) hbc)
    have hgood := goodman_triangle_identity G
    rw [htri0, Nat.cast_zero, zero_add, Fintype.card_fin] at hgood
    have hsq_sum : ∑ v : Fin 7, (5 * (G.degree v : ℝ) - 6) ≤
        ∑ v : Fin 7, (G.degree v : ℝ) ^ 2 := Finset.sum_le_sum fun v _ ↦ by
      rcases (by have := hdeg_le3 v; omega : G.degree v ≤ 2 ∨ G.degree v = 3) with h2 | h3
      · have h2R : (G.degree v : ℝ) ≤ 2 := by exact_mod_cast h2
        nlinarith
      · rw [h3]; norm_num
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hgood hsq_sum
    norm_num at hgood hsq_sum
    have hsub := six_mul_cliqueFinset_three_le_of_bookFree Gᶜ (by decide : 1 ≤ 2) hnot.2
    have hcompl : ∑ v : Fin 7, (Gᶜ.degree v : ℝ) = 42 - ∑ v : Fin 7, (G.degree v : ℝ) := by
      simp_rw [show ∀ v : Fin 7, (Gᶜ.degree v : ℝ) = 6 - (G.degree v : ℝ) from fun v ↦ by
        have := cast_degree_compl G v; rw [Fintype.card_fin] at this; norm_num at this; linarith,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; ring
    norm_num at hsub
    have hsum_ge21 : 21 ≤ ∑ v : Fin 7, G.degree v := by exact_mod_cast
      (by simpa only [Nat.cast_sum, Nat.cast_ofNat] using (by linarith :
        (21 : ℝ) ≤ ∑ v, (G.degree v : ℝ)) : ((21 : ℕ) : ℝ) ≤ ((∑ v : Fin 7, G.degree v : ℕ) : ℝ))
    have hsum_le21 : ∑ v : Fin 7, G.degree v ≤ 21 := (Finset.sum_le_sum fun v _ ↦
      hdeg_le3 v).trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; rfl)
    have hhand := G.sum_degrees_eq_twice_card_edges; omega
  · let K33 : SimpleGraph (Fin 3 ⊕ Fin 3) := _root_.completeBipartiteGraph (Fin 3) (Fin 3)
    have hfree1 : ¬ bookGraph 1 ⊑ K33 := by
      rintro ⟨f⟩
      have hopp : ∀ x y : Fin 3 ⊕ Fin 3, K33.Adj x y → x.isLeft ≠ y.isLeft := by
        rintro (x | x) (y | y) hxy <;> simp [K33, completeBipartiteGraph_adj] at hxy ⊢
      have a := hopp _ _ (f.toHom.map_adj (bookGraph_adj_inl.mpr (by decide : (0 : Fin 2) ≠ 1)))
      have b := hopp _ _ (f.toHom.map_adj (bookGraph_adj_inl_inr (k := 1) 0 0))
      have c := hopp _ _ (f.toHom.map_adj (bookGraph_adj_inl_inr (k := 1) 1 0))
      cases h0 : (f (.inl 0)).isLeft <;> cases h1 : (f (.inl 1)).isLeft <;>
        cases h2 : (f (.inr 0)).isLeft <;> simp_all
    have hfree2 : ¬ bookGraph 2 ⊑ K33ᶜ := by
      rintro ⟨f⟩
      have hsame : ∀ x y : Fin 3 ⊕ Fin 3, K33ᶜ.Adj x y → x.isLeft = y.isLeft := by
        rintro (x | x) (y | y) hxy <;> simp [K33, compl_adj, completeBipartiteGraph_adj] at hxy ⊢
      have h01 := hsame _ _ (f.toHom.map_adj (bookGraph_adj_inl.mpr (by decide : (0 : Fin 2) ≠ 1)))
      have h02 := hsame _ _ (f.toHom.map_adj (bookGraph_adj_inl_inr (k := 2) 0 0))
      have h03 := hsame _ _ (f.toHom.map_adj (bookGraph_adj_inl_inr (k := 2) 0 1))
      have hle := Fintype.card_le_of_injective (fun i : Fin 2 ⊕ Fin 2 ↦ Sum.elim id id (f i))
        fun i j hij ↦ by
          have : (f i).isLeft = (f j).isLeft := by
            rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> simp_all
          exact f.injective (by cases hi : f i <;> cases hj : f j <;> simp_all)
      simp at hle
    have hlt := lt_edgeRamseyNumber₂_of_avoid (G := K33) hfree1 hfree2
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin] at hlt; omega

/-- Exact diagonal book Ramsey number $r(B_2, B_2) = 10$. -/
theorem edgeRamseyNumber₂_bookGraph_two_two :
    edgeRamseyNumber₂ (bookGraph 2) (bookGraph 2) = 10 := by
  apply le_antisymm (edgeRamseyNumber₂_bookGraph_le_four_mul_add_two 2 (by decide))
  have hlt := lt_edgeRamseyNumber₂_of_avoid
    (G := (⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3)))
    bookFree_top_boxProd_top_fin_three bookFree_compl_top_boxProd_top_fin_three
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin] at hlt; omega

private lemma not_forall_degree_le_two_of_compl_bookTwo_free {V : Type*} [Fintype V]
    [DecidableEq V] {M : SimpleGraph V} [DecidableRel M.Adj]
    (hdeg : ∀ i : V, M.degree i ≤ 2) (hfree : (bookGraph 2).Free Mᶜ)
    {i : V} (hi : 4 ≤ Mᶜ.degree i) (hcard6 : 6 ≤ Fintype.card V) : False := by
  obtain ⟨X, hXN, hX4⟩ := Finset.exists_subset_card_eq
    (by rwa [card_neighborFinset_eq_degree] : 4 ≤ (Mᶜ.neighborFinset i).card)
  obtain ⟨u₀, -, hu0⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
    ⟨subset_univ (insert i X), fun hEq ↦ by
      have hc := congrArg Finset.card hEq
      rw [card_insert_of_notMem (fun h ↦ Mᶜ.loopless.irrefl i
        ((Mᶜ.mem_neighborFinset i i).mp (hXN h))), hX4, card_univ] at hc; omega⟩)
  have hu0_ne_i : u₀ ≠ i := fun h ↦ hu0 (h ▸ mem_insert_self i X)
  have hu0_not_X : u₀ ∉ X := fun h ↦ hu0 (mem_insert_of_mem h)
  have hallX : ∀ j ∈ X, M.neighborFinset j ⊆ X := fun j hj ↦ by
    have hMc : (Mᶜ.neighborFinset j ∩ X).card ≤ 1 := Nat.lt_succ_iff.mp ((card_le_card
      fun z hz ↦ mem_inter.mpr ⟨hXN (mem_inter.mp hz).2, (mem_inter.mp hz).1⟩).trans_lt
      (bookFree_iff_forall_commonNeighbors_lt.mp hfree ((Mᶜ.mem_neighborFinset i j).mp (hXN hj))))
    have := card_inter_add_card_inter_compl_mem M hj
    have := hdeg j; rw [← card_neighborFinset_eq_degree] at this
    exact (Finset.eq_of_subset_of_card_le inter_subset_left
      (by omega : (M.neighborFinset j).card ≤ (M.neighborFinset j ∩ X).card)) ▸ inter_subset_right
  have hu0_adj : ∀ j ∈ X, Mᶜ.Adj j u₀ := fun j hj ↦ mem_compl_neighbor_of_not_adj
    (fun h ↦ hu0_not_X (h ▸ hj))
    (fun h ↦ hu0_not_X (hallX j hj ((M.mem_neighborFinset j u₀).mpr h)))
  obtain ⟨j₁, hj₁⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
  have hj2_pos : 0 < ((X.erase j₁) \ M.neighborFinset j₁).card := by
    rw [show (X.erase j₁) \ M.neighborFinset j₁ = (X.erase j₁) \ (M.neighborFinset j₁ ∩ X) from by
      ext z; simp only [mem_sdiff, mem_erase, mem_inter]; tauto, card_sdiff_of_subset fun z hz ↦
        mem_erase.mpr ⟨((M.mem_neighborFinset j₁ z).mp (mem_inter.mp hz).1).ne.symm,
          (mem_inter.mp hz).2⟩]
    have hle : (M.neighborFinset j₁ ∩ X).card ≤ 2 :=
      (card_le_card inter_subset_left).trans (by rw [card_neighborFinset_eq_degree]; exact hdeg j₁)
    have her := card_erase_add_one hj₁; omega
  obtain ⟨j₂, hj₂⟩ := Finset.card_pos.mp hj2_pos
  have hj2_X : j₂ ∈ X := mem_of_mem_erase (mem_sdiff.mp hj₂).1
  have hcn2 : 2 ≤ (Mᶜ.neighborFinset j₁ ∩ Mᶜ.neighborFinset j₂).card :=
    (by rw [card_pair hu0_ne_i.symm] : 2 ≤ ({i, u₀} : Finset V).card).trans
      (card_le_card fun z hz ↦ by
        rcases mem_insert.mp hz with hzi | hzu
        · rw [hzi]; exact mem_inter.mpr ⟨(Mᶜ.mem_neighborFinset _ _).mpr
            ((Mᶜ.mem_neighborFinset i j₁).mp (hXN hj₁)).symm,
            (Mᶜ.mem_neighborFinset _ _).mpr ((Mᶜ.mem_neighborFinset i j₂).mp (hXN hj2_X)).symm⟩
        · rw [mem_singleton.mp hzu]; exact mem_inter.mpr ⟨(Mᶜ.mem_neighborFinset _ _).mpr
            (hu0_adj j₁ hj₁), (Mᶜ.mem_neighborFinset _ _).mpr (hu0_adj j₂ hj2_X)⟩)
  exact absurd hcn2 (bookFree_iff_forall_commonNeighbors_lt.mp hfree (mem_compl_neighbor_of_not_adj
    (mem_erase.mp (mem_sdiff.mp hj₂).1).1.symm
    (fun hadj ↦ (mem_sdiff.mp hj₂).2 ((M.mem_neighborFinset j₁ j₂).mpr hadj)))).not_ge

private lemma degree_le_five_of_bookTwo_bookThree_free {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcardV : Fintype.card V = 11)
    (hG : (bookGraph 2).Free G) (hGc : (bookGraph 3).Free Gᶜ) (v : V) :
    G.degree v ≤ 5 := by
  classical
  by_contra! h6
  obtain ⟨S, hSN, hScard⟩ := Finset.exists_subset_card_eq
    (by rwa [card_neighborFinset_eq_degree] : 6 ≤ (G.neighborFinset v).card)
  let H : SimpleGraph S := G.induce (S : Set V)
  have hH_deg : ∀ x : S, H.degree x ≤ 1 := fun x ↦ by
    rw [← card_neighborFinset_eq_degree]
    exact Nat.lt_succ_iff.mp ((card_neighborFinset_induce_le G hSN x).trans_lt
      (bookFree_iff_forall_commonNeighbors_lt.mp hG ((G.mem_neighborFinset v x.val).mp
          (hSN x.property))))
  have hHc_free : (bookGraph 3).Free Hᶜ :=
    fun ⟨f⟩ ↦ hGc (f.isContained.trans (compl_induce_isContained_compl G S))
  have hreg1 : H.IsRegularOfDegree 1 := fun x ↦ by
    have hx1 := hH_deg x; by_contra! hne1; have hx0 : H.degree x = 0 := by omega
    have hxc5 : Hᶜ.degree x = 5 := by rw [degree_compl, Fintype.card_coe, hScard, hx0]
    obtain ⟨y, hy⟩ := card_pos.mp (by rw [card_neighborFinset_eq_degree, hxc5]; decide :
      0 < (Hᶜ.neighborFinset x).card)
    have hxy : Hᶜ.Adj x y := (Hᶜ.mem_neighborFinset x y).mp hy
    have hsub : (Hᶜ.neighborFinset y).erase x ⊆ Hᶜ.neighborFinset x ∩ Hᶜ.neighborFinset y :=
      fun z hz ↦ mem_inter.mpr ⟨(Hᶜ.mem_neighborFinset x z).mpr
        (mem_compl_neighbor_of_not_adj (mem_erase.mp hz).1.symm fun hadj ↦ by
          have hz0 := (H.mem_neighborFinset x z).mpr hadj
          rw [card_eq_zero.mp (by rw [card_neighborFinset_eq_degree, hx0] :
            (H.neighborFinset x).card = 0)] at hz0
          exact notMem_empty z hz0), mem_of_mem_erase hz⟩
    have her := card_erase_add_one ((Hᶜ.mem_neighborFinset y x).mpr hxy.symm)
    rw [card_neighborFinset_eq_degree, degree_compl, Fintype.card_coe, hScard] at her
    have := hH_deg y
    exact absurd ((by omega : 3 ≤ ((Hᶜ.neighborFinset y).erase x).card).trans (card_le_card hsub))
      (bookFree_iff_forall_commonNeighbors_lt.mp hHc_free hxy).not_ge
  have hS_ne : ∀ w ∈ Finset.univ \ insert v S, 4 ≤ (G.neighborFinset w ∩ S).card := fun w hw ↦ by
    have hw_not_S : w ∉ S := fun h ↦ (mem_sdiff.mp hw).2 (mem_insert_of_mem h)
    let Bad : Finset S := Finset.univ.filter fun x ↦ ¬ G.Adj w x.val
    have hBad_clique : ∀ x ∈ Bad, ∀ y ∈ Bad, x ≠ y → H.Adj x y := fun x hx y hy hxy ↦ by
      by_contra hnotH
      have hcn_S : 2 ≤ (Hᶜ.neighborFinset x ∩ Hᶜ.neighborFinset y).card := by
        have hcu : (Hᶜ.neighborFinset x ∪ Hᶜ.neighborFinset y).card ≤ 6 := by
          simpa [Fintype.card_coe, hScard] using
            card_le_univ (Hᶜ.neighborFinset x ∪ Hᶜ.neighborFinset y)
        have hid := Finset.card_union_add_card_inter (Hᶜ.neighborFinset x) (Hᶜ.neighborFinset y)
        rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree,
          degree_compl, degree_compl, Fintype.card_coe, hScard, hreg1 x, hreg1 y] at hid; omega
      let T := insert w ((Hᶜ.neighborFinset x ∩ Hᶜ.neighborFinset y).map
        ⟨Subtype.val, Subtype.val_injective⟩)
      have hw_not : w ∉ (Hᶜ.neighborFinset x ∩ Hᶜ.neighborFinset y).map
          ⟨Subtype.val, Subtype.val_injective⟩ := fun hm ↦ by
        obtain ⟨k, -, hk⟩ := mem_map.mp hm; exact hw_not_S (hk ▸ k.property)
      have hT_sub : T ⊆ Gᶜ.neighborFinset x.val ∩ Gᶜ.neighborFinset y.val := fun z hz ↦ by
        rcases mem_insert.mp hz with rfl | hz'
        · exact mem_inter.mpr ⟨(Gᶜ.mem_neighborFinset _ _).mpr (mem_compl_neighbor_of_not_adj
              (fun h ↦ hw_not_S (h ▸ x.property)) fun h ↦ (mem_filter.mp hx).2 h.symm),
            (Gᶜ.mem_neighborFinset _ _).mpr (mem_compl_neighbor_of_not_adj
              (fun h ↦ hw_not_S (h ▸ y.property)) fun h ↦ (mem_filter.mp hy).2 h.symm)⟩
        · obtain ⟨k, hk, hkz⟩ := mem_map.mp hz'; rw [← hkz]
          obtain ⟨h1, n1⟩ := (compl_adj H x k).mp
            ((Hᶜ.mem_neighborFinset x k).mp (mem_inter.mp hk).1)
          obtain ⟨h2, n2⟩ := (compl_adj H y k).mp
            ((Hᶜ.mem_neighborFinset y k).mp (mem_inter.mp hk).2)
          exact mem_inter.mpr ⟨(Gᶜ.mem_neighborFinset _ _).mpr (mem_compl_neighbor_of_not_adj
            (Subtype.val_injective.ne h1) n1), (Gᶜ.mem_neighborFinset _ _).mpr
            (mem_compl_neighbor_of_not_adj (Subtype.val_injective.ne h2) n2)⟩
      exact absurd (by rw [card_insert_of_notMem hw_not, Finset.card_map]; omega : 3 ≤ T.card)
        ((card_le_card hT_sub).trans_lt (bookFree_iff_forall_commonNeighbors_lt.mp hGc
          (mem_compl_neighbor_of_not_adj (Subtype.val_injective.ne hxy) hnotH))).not_ge
    have hBad_le : Bad.card ≤ 2 := by
      by_contra! h3; obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < Bad.card)
      have hle := card_le_card (fun y hy ↦ (H.mem_neighborFinset x y).mpr (hBad_clique x hx y
        (mem_of_mem_erase hy) (mem_erase.mp hy).1.symm) : Bad.erase x ⊆ H.neighborFinset x)
      have her := card_erase_add_one hx; rw [card_neighborFinset_eq_degree, hreg1 x] at hle; omega
    have hGood : (Finset.univ.filter fun x : S ↦ G.Adj w x.val).card + Bad.card = 6 := by
      dsimp only [Bad]; simpa [Fintype.card_coe, hScard] using
        Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun x : S ↦ G.Adj w x.val)
    have hmap : (Finset.univ.filter fun x : S ↦ G.Adj w x.val).card ≤
        (G.neighborFinset w ∩ S).card := Finset.card_le_card_of_injOn Subtype.val
      (fun x hx ↦ mem_coe.mpr (mem_inter.mpr
        ⟨(G.mem_neighborFinset w x.val).mpr (mem_filter.mp hx).2, x.property⟩))
      (fun _ _ _ _ hEq ↦ Subtype.ext hEq)
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hcardV, card_insert_of_notMem
      (fun h ↦ G.loopless.irrefl v ((G.mem_neighborFinset v v).mp (hSN h))), hScard]; decide :
    0 < (Finset.univ \ insert v S).card)
  have hw4 := hS_ne w hw
  have hw_ne_v : w ≠ v := fun h ↦ (mem_sdiff.mp hw).2 (h ▸ mem_insert_self v S)
  let Gw : Finset S := Finset.univ.filter fun x ↦ G.Adj w x.val
  have hGw_card : 4 ≤ Gw.card := by
    have hle := Fintype.card_le_of_embedding (⟨fun z : ↥(G.neighborFinset w ∩ S) ↦
      ⟨⟨z.val, (mem_inter.mp z.property).2⟩, mem_filter.mpr ⟨mem_univ _,
          (G.mem_neighborFinset w z.val).mp
        (mem_inter.mp z.property).1⟩⟩, fun _ _ h ↦ Subtype.ext (congrArg
            (fun x : ↥Gw ↦ x.val.val) h)⟩ :
      ↥(G.neighborFinset w ∩ S) ↪ ↥Gw)
    rw [Fintype.card_coe, Fintype.card_coe] at hle; omega
  have hex_edge : ∃ x ∈ Gw, ∃ y ∈ Gw, H.Adj x y := by
    by_contra! hno
    have hdisj : (Gw : Set S).PairwiseDisjoint (fun x ↦ H.neighborFinset x) :=
      fun x₁ _ x₂ _ hne ↦ Finset.disjoint_left.mpr fun y hy1 hy2 ↦ by
        obtain ⟨z, hz⟩ := card_eq_one.mp (by rw [card_neighborFinset_eq_degree, hreg1 y] :
          (H.neighborFinset y).card = 1)
        have h1 := (H.mem_neighborFinset y x₁).mpr ((H.mem_neighborFinset x₁ y).mp hy1).symm
        have h2 := (H.mem_neighborFinset y x₂).mpr ((H.mem_neighborFinset x₂ y).mp hy2).symm
        rw [hz, mem_singleton] at h1 h2; exact hne (h1.trans h2.symm)
    have hcard_bi : (Gw.biUnion (fun x ↦ H.neighborFinset x)).card = Gw.card := by
      rw [Finset.card_biUnion hdisj]
      exact (Finset.sum_congr rfl fun x _ ↦ by
        rw [card_neighborFinset_eq_degree, hreg1 x]).trans (by simp)
    have hle := (card_le_card (Finset.biUnion_subset.mpr fun x hx z hz ↦
      mem_sdiff.mpr ⟨mem_univ z, fun hzG ↦ hno x hx z hzG ((H.mem_neighborFinset x z).mp hz)⟩ :
      Gw.biUnion (fun x ↦ H.neighborFinset x) ⊆ Finset.univ \ Gw)).trans_eq
      (card_sdiff_of_subset (subset_univ Gw))
    rw [hcard_bi, card_univ, Fintype.card_coe, hScard] at hle; omega
  obtain ⟨x, hx, y, hy, hxy⟩ := hex_edge
  exact absurd ((by rw [card_pair hw_ne_v.symm] : 2 ≤ ({v, w} : Finset V).card).trans
    (card_le_card fun z hz ↦ by
      rcases mem_insert.mp hz with hzv | hzw
      · rw [hzv]; exact mem_inter.mpr
          ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset v x.val).mp (hSN x.property)).symm,
           (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset v y.val).mp (hSN y.property)).symm⟩
      · rw [mem_singleton.mp hzw]; exact mem_inter.mpr
          ⟨(G.mem_neighborFinset _ _).mpr ((mem_filter.mp hx).2).symm,
           (G.mem_neighborFinset _ _).mpr ((mem_filter.mp hy).2).symm⟩))
    (bookFree_iff_forall_commonNeighbors_lt.mp hG hxy).not_ge

private lemma compl_degree_le_six_of_bookTwo_bookThree_free {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : (bookGraph 2).Free G) (hGc : (bookGraph 3).Free Gᶜ) (v : V) :
    Gᶜ.degree v ≤ 6 := by
  by_contra! h7
  obtain ⟨S, hSN, hScard⟩ := Finset.exists_subset_card_eq
    (by rwa [card_neighborFinset_eq_degree] : 7 ≤ (Gᶜ.neighborFinset v).card)
  let Hc : SimpleGraph S := Gᶜ.induce (S : Set V)
  have hHc_deg : ∀ x : S, Hc.degree x ≤ 2 := fun x ↦ by
    rw [← card_neighborFinset_eq_degree]
    exact Nat.lt_succ_iff.mp ((card_neighborFinset_induce_le Gᶜ hSN x).trans_lt
      (bookFree_iff_forall_commonNeighbors_lt.mp hGc ((Gᶜ.mem_neighborFinset v x.val).mp
          (hSN x.property))))
  have hH_free : (bookGraph 2).Free Hcᶜ := fun ⟨f⟩ ↦ hG <| by
    have hsub := compl_induce_isContained_compl Gᶜ S; rw [compl_compl] at hsub
    exact f.isContained.trans hsub
  obtain ⟨x₀⟩ : Nonempty S := Fintype.card_pos_iff.mp (by rw [Fintype.card_coe, hScard]; decide)
  exact not_forall_degree_le_two_of_compl_bookTwo_free hHc_deg hH_free
    (by rw [Hc.degree_compl (v := x₀), Fintype.card_coe, hScard]; have := hHc_deg x₀; omega)
    (by rw [Fintype.card_coe, hScard]; decide)

private lemma two_regular_six_tri_or_split {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hcard : Fintype.card V = 6)
    (hreg : H.IsRegularOfDegree 2) :
    (∃ a b c : V, H.Adj a b ∧ H.Adj b c ∧ H.Adj a c) ∨
      ∃ T : Finset V, T.card = 3 ∧ (Finset.univ \ T).card = 3 ∧
        (∀ x ∈ T, ∀ y ∈ T, x ≠ y → Hᶜ.Adj x y) ∧
        (∀ x ∈ Finset.univ \ T, ∀ y ∈ Finset.univ \ T, x ≠ y → Hᶜ.Adj x y) := by
  by_cases htri : ∃ a b c : V, H.Adj a b ∧ H.Adj b c ∧ H.Adj a c
  · exact Or.inl htri
  · right; push Not at htri
    obtain ⟨a₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (by rw [hcard]; decide)
    obtain ⟨a₁, a₅, ha15, hNa0⟩ := Finset.card_eq_two.mp
      (by rw [card_neighborFinset_eq_degree, hreg a₀] : (H.neighborFinset a₀).card = 2)
    have ha01 : H.Adj a₀ a₁ := (H.mem_neighborFinset a₀ a₁).mp (hNa0 ▸ mem_insert_self a₁ {a₅})
    have ha05 : H.Adj a₀ a₅ := (H.mem_neighborFinset a₀ a₅).mp
      (hNa0 ▸ mem_insert_of_mem (mem_singleton_self a₅))
    have hna15 : ¬ H.Adj a₁ a₅ := fun h15 ↦ htri a₀ a₁ a₅ ha01 h15 ha05
    let R : Finset V := (Finset.univ.erase a₀) \ H.neighborFinset a₀
    have hR_card : R.card = 3 := by
      rw [card_sdiff_of_subset fun w hw ↦ mem_erase.mpr
        ⟨((H.mem_neighborFinset a₀ w).mp hw).ne.symm, mem_univ w⟩,
        card_erase_of_mem (mem_univ a₀), card_univ, hcard, card_neighborFinset_eq_degree, hreg a₀]
    have hsum_A : ∑ r ∈ R, (H.neighborFinset r ∩ H.neighborFinset a₀).card ≤ 2 := by
      rw [sum_card_inter_comm]
      exact (Finset.sum_le_sum fun x hx ↦ by
        have her := card_erase_add_one ((H.mem_neighborFinset x a₀).mpr
          ((H.mem_neighborFinset a₀ x).mp hx).symm)
        rw [card_neighborFinset_eq_degree, hreg x] at her
        exact (card_le_card fun r hr ↦ mem_erase.mpr ⟨(mem_erase.mp
          (mem_sdiff.mp (mem_inter.mp hr).2).1).1, (mem_inter.mp hr).1⟩).trans (by omega) :
        ∑ x ∈ H.neighborFinset a₀, (H.neighborFinset x ∩ R).card ≤
          ∑ _x ∈ H.neighborFinset a₀, 1).trans_eq
        (by rw [Finset.sum_const, card_neighborFinset_eq_degree, hreg a₀]; rfl)
    obtain ⟨a₃, ha3R, ha3_zero⟩ :
        ∃ a₃ ∈ R, (H.neighborFinset a₃ ∩ H.neighborFinset a₀).card = 0 := by
      by_contra! hpos
      have := (by rw [Finset.sum_const, hR_card]; rfl : 3 = ∑ _r ∈ R, 1).trans_le
        (Finset.sum_le_sum fun r hr ↦ Nat.pos_of_ne_zero (hpos r hr))
      omega
    obtain ⟨a₂, a₄, ha24, hRa3⟩ := Finset.card_eq_two.mp
      (by rw [card_erase_of_mem ha3R, hR_card] : (R.erase a₃).card = 2)
    have hna03 : ¬ H.Adj a₀ a₃ := fun h ↦
      (mem_sdiff.mp ha3R).2 ((H.mem_neighborFinset a₀ a₃).mpr h)
    have ha3_ne0 : a₃ ≠ a₀ := (mem_erase.mp (mem_sdiff.mp ha3R).1).1
    have hsub_eq : H.neighborFinset a₃ = R.erase a₃ := Finset.eq_of_subset_of_card_le
      (fun w hw ↦ mem_erase.mpr ⟨((H.mem_neighborFinset a₃ w).mp hw).ne.symm, mem_sdiff.mpr
        ⟨mem_erase.mpr ⟨fun hEq ↦ hna03 (hEq ▸ ((H.mem_neighborFinset a₃ w).mp hw).symm),
          mem_univ w⟩, fun hwA ↦ notMem_empty w
          (card_eq_zero.mp ha3_zero ▸ mem_inter.mpr ⟨hw, hwA⟩)⟩⟩)
      (by rw [card_erase_of_mem ha3R, hR_card, card_neighborFinset_eq_degree, hreg a₃])
    have ha2R : a₂ ∈ R := mem_of_mem_erase (hRa3 ▸ mem_insert_self a₂ {a₄})
    have ha4R : a₄ ∈ R := mem_of_mem_erase (hRa3 ▸ mem_insert_of_mem (mem_singleton_self a₄))
    have hna24 : ¬ H.Adj a₂ a₄ := fun h24 ↦ htri a₃ a₂ a₄
      ((H.mem_neighborFinset a₃ a₂).mp (hsub_eq ▸ hRa3 ▸ mem_insert_self a₂ {a₄})) h24
      ((H.mem_neighborFinset a₃ a₄).mp (hsub_eq ▸ hRa3 ▸ mem_insert_of_mem (mem_singleton_self a₄)))
    have hna13 : ¬ H.Adj a₁ a₃ := fun h ↦ notMem_empty a₁ (card_eq_zero.mp ha3_zero ▸
      mem_inter.mpr ⟨(H.mem_neighborFinset a₃ a₁).mpr h.symm,
        (H.mem_neighborFinset a₀ a₁).mpr ha01⟩)
    have hna35 : ¬ H.Adj a₃ a₅ := fun h ↦ notMem_empty a₅ (card_eq_zero.mp ha3_zero ▸
      mem_inter.mpr ⟨(H.mem_neighborFinset a₃ a₅).mpr h, (H.mem_neighborFinset a₀ a₅).mpr ha05⟩)
    let T : Finset V := {a₀, a₂, a₄}
    have hT_card : T.card = 3 := by
      rw [card_insert_of_notMem (by simp [(mem_erase.mp (mem_sdiff.mp ha2R).1).1.symm,
        (mem_erase.mp (mem_sdiff.mp ha4R).1).1.symm]), card_pair ha24]
    have hUT_card : (Finset.univ \ T).card = 3 := by
      have := card_sdiff_add_card_eq_card (subset_univ T); rw [card_univ, hcard, hT_card] at this
      omega
    have hna02 : ¬ H.Adj a₀ a₂ := fun h ↦ (mem_sdiff.mp ha2R).2 ((H.mem_neighborFinset a₀ a₂).mpr h)
    have hna04 : ¬ H.Adj a₀ a₄ := fun h ↦ (mem_sdiff.mp ha4R).2 ((H.mem_neighborFinset a₀ a₄).mpr h)
    have hT_cl : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → Hᶜ.Adj x y := fun x hx y hy hxy ↦
      mem_compl_neighbor_of_not_adj hxy (by
        simp only [T, mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all [H.adj_comm])
    have hUT_eq : Finset.univ \ T = {a₁, a₃, a₅} := by
      have hdisjT : Disjoint {a₁, a₃, a₅} T := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
        simp only [T, mem_insert, mem_singleton] at hz1 hz2
        rcases hz1 with h1 | h1 | h1 <;> rcases hz2 with h2 | h2 | h2
        · exact ha01.ne (h1.symm.trans h2).symm
        · exact (mem_sdiff.mp ha2R).2 ((h1.symm.trans h2) ▸ (H.mem_neighborFinset a₀ a₁).mpr ha01)
        · exact (mem_sdiff.mp ha4R).2 ((h1.symm.trans h2) ▸ (H.mem_neighborFinset a₀ a₁).mpr ha01)
        · exact ha3_ne0 (h1.symm.trans h2)
        · exact (mem_erase.mp (hRa3 ▸ mem_insert_self a₂ {a₄})).1 (h2.symm.trans h1)
        · exact (mem_erase.mp (hRa3 ▸ mem_insert_of_mem (mem_singleton_self a₄))).1
            (h2.symm.trans h1)
        · exact ha05.ne (h1.symm.trans h2).symm
        · exact (mem_sdiff.mp ha2R).2 ((h1.symm.trans h2) ▸ (H.mem_neighborFinset a₀ a₅).mpr ha05)
        · exact (mem_sdiff.mp ha4R).2 ((h1.symm.trans h2) ▸ (H.mem_neighborFinset a₀ a₅).mpr ha05)
      exact (eq_of_subset_of_card_le (fun z hz ↦ mem_sdiff.mpr ⟨mem_univ z,
        Finset.disjoint_left.mp hdisjT hz⟩) (by
          rw [hUT_card, card_insert_of_notMem (by simp [show a₁ ≠ a₃ from fun h ↦
            (mem_sdiff.mp ha3R).2 (h ▸ (H.mem_neighborFinset a₀ a₁).mpr ha01), ha15]),
            card_pair (show a₃ ≠ a₅ from fun h ↦
              (mem_sdiff.mp ha3R).2 (h ▸ (H.mem_neighborFinset a₀ a₅).mpr ha05))])).symm
    have hUT_cl : ∀ x ∈ Finset.univ \ T, ∀ y ∈ Finset.univ \ T, x ≠ y → Hᶜ.Adj x y :=
      fun x hx y hy hxy ↦ mem_compl_neighbor_of_not_adj hxy (by
        rw [hUT_eq, mem_insert, mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all [H.adj_comm])
    exact ⟨T, hT_card, hUT_card, hT_cl, hUT_cl⟩

private def bookTwoThreeCriticalAdj (u v : Fin 2 × ZMod 5) : Bool :=
  match u.1, v.1 with
  | 0, 0 => decide (u.2 ≠ v.2 ∧ v.2 - u.2 ∈ ({1, 4} : Finset (ZMod 5)))
  | 1, 1 => decide (u.2 ≠ v.2 ∧ v.2 - u.2 ∈ ({2, 3} : Finset (ZMod 5)))
  | 0, 1 => decide (v.2 - u.2 ∈ ({0, 1} : Finset (ZMod 5)))
  | 1, 0 => decide (u.2 - v.2 ∈ ({0, 1} : Finset (ZMod 5)))

private def bookTwoThreeCritical : SimpleGraph (Fin 2 × ZMod 5) where
  Adj u v := bookTwoThreeCriticalAdj u v = true
  symm.symm u v := by revert u v; decide
  loopless.irrefl u := by revert u; decide

private instance : DecidableRel bookTwoThreeCritical.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (bookTwoThreeCriticalAdj u v = true))

/-- Exact off-diagonal book Ramsey number $r(B_2, B_3) = 11$. -/
theorem edgeRamseyNumber₂_bookGraph_two_three :
    edgeRamseyNumber₂ (bookGraph 2) (bookGraph 3) = 11 := by
  apply le_antisymm
  · rw [edgeRamseyNumber₂_le_iff_forall_isContained_or_compl]; intro G; classical
    by_contra hnot; rw [not_or] at hnot
    have hdeg_le : ∀ u : Fin 11, G.degree u ≤ 5 :=
      degree_le_five_of_bookTwo_bookThree_free (by simp) hnot.1 hnot.2
    have hdeg_ge : ∀ u : Fin 11, 4 ≤ G.degree u := fun u ↦ by
      have := compl_degree_le_six_of_bookTwo_bookThree_free hnot.1 hnot.2 u
      rw [degree_compl, Fintype.card_fin] at this; omega
    obtain ⟨v, hv4⟩ : ∃ v : Fin 11, G.degree v = 4 := by
      by_contra! hne4
      have hall5 : ∀ u : Fin 11, G.degree u = 5 := fun u ↦ by
        have := hdeg_ge u; have := hdeg_le u; have := hne4 u; omega
      have hhand := G.sum_degrees_eq_twice_card_edges
      simp_rw [hall5, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hhand
      omega
    let A := G.neighborFinset v; let B := Gᶜ.neighborFinset v
    have hA_card : A.card = 4 := by rw [card_neighborFinset_eq_degree, hv4]
    have hB_card : B.card = 6 := by
      rw [card_neighborFinset_eq_degree, degree_compl, Fintype.card_fin, hv4]
    let H : SimpleGraph B := Gᶜ.induce (B : Set (Fin 11))
    have hH_deg : ∀ x : B, H.degree x ≤ 2 := fun x ↦ by
      rw [← card_neighborFinset_eq_degree]
      exact Nat.lt_succ_iff.mp ((card_neighborFinset_induce_le Gᶜ (subset_refl _) x).trans_lt
        (bookFree_iff_forall_commonNeighbors_lt.mp hnot.2
            ((Gᶜ.mem_neighborFinset v x.val).mp x.property)))
    have hHc_free : (bookGraph 2).Free Hᶜ := fun ⟨f⟩ ↦ hnot.1 <| by
      have hsub := compl_induce_isContained_compl Gᶜ B; rw [compl_compl] at hsub
      exact f.isContained.trans hsub
    have hH_reg : H.IsRegularOfDegree 2 := fun x ↦ by
      have := hH_deg x; by_contra! hne2
      have hcardB : Fintype.card B = 6 := by rw [Fintype.card_coe, hB_card]
      exact not_forall_degree_le_two_of_compl_bookTwo_free hH_deg hHc_free
        (by rw [H.degree_compl (v := x), hcardB]; omega) (by rw [hcardB])
    have hx_notA : ∀ x : B, x.val ∉ A ∧ x.val ≠ v := fun x ↦ by
      obtain ⟨hne, hna⟩ := (compl_adj G v x.val).mp ((Gᶜ.mem_neighborFinset v x.val).mp x.property)
      exact ⟨fun hA ↦ hna ((G.mem_neighborFinset v _).mp hA), hne.symm⟩
    rcases two_regular_six_tri_or_split (by rw [Fintype.card_coe, hB_card]) hH_reg with
      ⟨i, j, k, hij, hjk, hik⟩ | ⟨T, hT3, hUT3, hT1, hT2⟩
    · have hGc_in_A : ∀ m : B, 2 ≤ (Gᶜ.neighborFinset m.val ∩ A).card := fun m ↦ by
        have := (card_le_card (fun w hw ↦ by
          by_cases hwv : w = v
          · exact mem_insert.mpr (Or.inl hwv)
          · by_cases hwA : w ∈ A
            · exact mem_insert_of_mem (mem_union_right _ (mem_inter.mpr ⟨hw, hwA⟩))
            · have hwB : w ∈ B := (Gᶜ.mem_neighborFinset v w).mpr (mem_compl_neighbor_of_not_adj
                (Ne.symm hwv) fun hvw ↦ hwA ((G.mem_neighborFinset v w).mpr hvw))
              exact mem_insert_of_mem (mem_union_left _ (mem_map.mpr ⟨⟨w, hwB⟩,
                (H.mem_neighborFinset m ⟨w, hwB⟩).mpr ((Gᶜ.mem_neighborFinset m.val w).mp hw),
                rfl⟩)) :
          Gᶜ.neighborFinset m.val ⊆ insert v ((H.neighborFinset m).map
            ⟨Subtype.val, Subtype.val_injective⟩ ∪ (Gᶜ.neighborFinset m.val ∩ A)))).trans
          (card_insert_le _ _)
        have hu := card_union_le ((H.neighborFinset m).map ⟨Subtype.val, Subtype.val_injective⟩)
          (Gᶜ.neighborFinset m.val ∩ A)
        rw [Finset.card_map, card_neighborFinset_eq_degree, hH_reg m] at hu
        have : 5 ≤ (Gᶜ.neighborFinset m.val).card := by
          rw [card_neighborFinset_eq_degree, degree_compl, Fintype.card_fin]
          have := hdeg_le m.val; omega
        omega
      have hdisj_tri : ∀ (m₁ m₂ m₃ : B), H.Adj m₁ m₂ → H.Adj m₁ m₃ → H.Adj m₂ m₃ →
          Disjoint (Gᶜ.neighborFinset m₁.val ∩ A) (Gᶜ.neighborFinset m₂.val ∩ A) :=
        fun m₁ m₂ m₃ h12 h13 h23 ↦ Finset.disjoint_left.mpr fun a ha1 ha2 ↦ by
          have haA := (mem_inter.mp ha1).2
          have ha_ne_v : a ≠ v := ((G.mem_neighborFinset v a).mp haA).ne.symm
          have ha_ne_m3 : a ≠ m₃.val := fun h ↦ (hx_notA m₃).1 (h ▸ haA)
          exact absurd ((by rw [card_insert_of_notMem (by simp [ha_ne_v, ha_ne_m3]),
            card_pair (hx_notA m₃).2.symm] : 3 ≤ ({a, v, m₃.val} : Finset (Fin 11)).card).trans
            (card_le_card fun z hz ↦ by
              rcases mem_insert.mp hz with hza | hz'
              · rw [hza]; exact mem_inter.mpr ⟨(mem_inter.mp ha1).1, (mem_inter.mp ha2).1⟩
              · rcases mem_insert.mp hz' with hzv | hz''
                · rw [hzv]; exact mem_inter.mpr
                    ⟨(Gᶜ.mem_neighborFinset _ _).mpr
                        ((Gᶜ.mem_neighborFinset v _).mp m₁.property).symm,
                     (Gᶜ.mem_neighborFinset _ _).mpr
                         ((Gᶜ.mem_neighborFinset v _).mp m₂.property).symm⟩
                · rw [mem_singleton.mp hz'']; exact mem_inter.mpr
                    ⟨(Gᶜ.mem_neighborFinset _ _).mpr h13, (Gᶜ.mem_neighborFinset _ _).mpr h23⟩))
            (bookFree_iff_forall_commonNeighbors_lt.mp hnot.2 h12).not_ge
      have hcu := card_le_card (union_subset (union_subset inter_subset_right inter_subset_right)
        inter_subset_right : (Gᶜ.neighborFinset i.val ∩ A) ∪ (Gᶜ.neighborFinset j.val ∩ A) ∪
          (Gᶜ.neighborFinset k.val ∩ A) ⊆ A)
      rw [card_union_of_disjoint (disjoint_union_left.mpr
        ⟨hdisj_tri i k j hik hij hjk.symm, hdisj_tri j k i hjk hij.symm hik.symm⟩),
        card_union_of_disjoint (hdisj_tri i j k hij hik hjk), hA_card] at hcu
      have := hGc_in_A i; have := hGc_in_A j; have := hGc_in_A k; omega
    · have hK_sum_le : ∀ K : Finset B, (∀ x ∈ K, ∀ y ∈ K, x ≠ y → Hᶜ.Adj x y) → K.card = 3 →
          ∑ m ∈ K, (G.neighborFinset m.val ∩ A).card ≤ 4 := fun K hK hKcard ↦ by
        have hdisjK : (K : Set B).PairwiseDisjoint (fun m ↦ G.neighborFinset m.val ∩ A) :=
          fun m₁ hm₁ m₂ hm₂ hne ↦ Finset.disjoint_left.mpr fun a ha1 ha2 ↦ by
            obtain ⟨m₃, hm₃⟩ := card_pos.mp (by
              rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, hm₂⟩), card_erase_of_mem hm₁,
                hKcard]; decide : 0 < ((K.erase m₁).erase m₂).card)
            have h32 := (mem_erase.mp hm₃).1; have h31 := (mem_erase.mp (mem_erase.mp hm₃).2).1
            have h3K := mem_of_mem_erase (mem_erase.mp hm₃).2
            have hG : ∀ x y : B, Hᶜ.Adj x y → G.Adj x.val y.val := fun x y hxy ↦ by
              obtain ⟨hx, hn⟩ := (compl_adj H x y).mp hxy
              by_contra hg
              exact hn (mem_compl_neighbor_of_not_adj (Subtype.val_injective.ne hx) hg)
            exact absurd ((by rw [card_pair (fun h ↦ (hx_notA m₃).1 (h ▸ (mem_inter.mp ha1).2) :
                a ≠ m₃.val)] : 2 ≤ ({a, m₃.val} : Finset (Fin 11)).card).trans (card_le_card
              fun z hz ↦ by
                rcases mem_insert.mp hz with rfl | hzm
                · exact mem_inter.mpr ⟨(mem_inter.mp ha1).1, (mem_inter.mp ha2).1⟩
                · rw [mem_singleton.mp hzm]; exact mem_inter.mpr
                    ⟨(G.mem_neighborFinset _ _).mpr (hG m₁ m₃ (hK m₁ hm₁ m₃ h3K h31.symm)),
                     (G.mem_neighborFinset _ _).mpr (hG m₂ m₃ (hK m₂ hm₂ m₃ h3K h32.symm))⟩))
              (bookFree_iff_forall_commonNeighbors_lt.mp hnot.1
                (hG m₁ m₂ (hK m₁ hm₁ m₂ hm₂ hne))).not_ge
        rw [← Finset.card_biUnion hdisjK, ← hA_card]
        exact card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ inter_subset_right)
      have hsum_all_le : ∑ m : B, (G.neighborFinset m.val ∩ A).card ≤ 8 := by
        rw [show (Finset.univ : Finset B) = T ∪ (Finset.univ \ T) from by ext x; simp,
          Finset.sum_union Finset.disjoint_sdiff]
        exact Nat.add_le_add (hK_sum_le T hT1 hT3) (hK_sum_le (Finset.univ \ T) hT2 hUT3)
      have hedge_ge3 : ∀ x y : B, H.Adj x y →
          3 ≤ (G.neighborFinset x.val ∩ A).card + (G.neighborFinset y.val ∩ A).card :=
              fun x y hxy ↦ by
        have hcn_A_le1 : ((Gᶜ.neighborFinset x.val ∩ A) ∩ (Gᶜ.neighborFinset y.val ∩ A)).card ≤
            1 := by
          by_contra! hge2; obtain ⟨P, hPsub, hPcard⟩ := Finset.exists_subset_card_eq hge2
          have hv_not_P : v ∉ P := fun hvP ↦ G.loopless.irrefl v
            ((G.mem_neighborFinset v v).mp (mem_inter.mp (mem_inter.mp (hPsub hvP)).1).2)
          exact absurd ((by rw [card_insert_of_notMem hv_not_P, hPcard] :
              3 ≤ (insert v P).card).trans (card_le_card fun z hz ↦ by
                rcases mem_insert.mp hz with hzv | hzP
                · rw [hzv]; exact mem_inter.mpr
                    ⟨(Gᶜ.mem_neighborFinset _ _).mpr
                        ((Gᶜ.mem_neighborFinset v _).mp x.property).symm,
                     (Gᶜ.mem_neighborFinset _ _).mpr
                         ((Gᶜ.mem_neighborFinset v _).mp y.property).symm⟩
                · have hm := mem_inter.mp (hPsub hzP)
                  exact mem_inter.mpr ⟨(mem_inter.mp hm.1).1, (mem_inter.mp hm.2).1⟩))
            (bookFree_iff_forall_commonNeighbors_lt.mp hnot.2 hxy).not_ge
        have := card_inter_add_card_inter_compl G (hx_notA x).1 (S := A)
        have := card_inter_add_card_inter_compl G (hx_notA y).1 (S := A)
        have := (card_le_card (union_subset inter_subset_right inter_subset_right :
          (Gᶜ.neighborFinset x.val ∩ A) ∪ (Gᶜ.neighborFinset y.val ∩ A) ⊆ A)).trans_eq hA_card
        have := Finset.card_union_add_card_inter
          (Gᶜ.neighborFinset x.val ∩ A) (Gᶜ.neighborFinset y.val ∩ A)
        omega
      let f : B → ℕ := fun m ↦ (G.neighborFinset m.val ∩ A).card
      have h36 : 36 ≤ ∑ x : B, ∑ y ∈ H.neighborFinset x, (f x + f y) :=
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hB_card]; rfl :
          36 ≤ ∑ _x : B, 6).trans (Finset.sum_le_sum fun x _ ↦
          (by rw [Finset.sum_const, card_neighborFinset_eq_degree, hH_reg x, smul_eq_mul] :
            6 ≤ ∑ _y ∈ H.neighborFinset x, 3).trans (Finset.sum_le_sum fun y hy ↦
              hedge_ge3 x y ((H.mem_neighborFinset x y).mp hy)))
      have h4sum := sum_neighborFinset_add_eq H hH_reg f
      change ∑ m : B, f m ≤ 8 at hsum_all_le; omega
  · have hlt := lt_edgeRamseyNumber₂_of_avoid (G := bookTwoThreeCritical)
      ((bookFree_iff_forall_commonNeighbors_lt (n := 2)).mpr (by decide))
      ((bookFree_iff_forall_commonNeighbors_lt (n := 3)).mpr (by decide))
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, ZMod.card 5] at hlt
    omega

/-- Exact diagonal book Ramsey evaluations $r(B_n, B_n) = 4n + 2$ for $1 \le n \le 4$, combining
the Rousseau–Sheehan upper bound with the Paley-$5$, rook-$9$, Paley-$13$, and Paley-$17$
$(4n + 1)$-vertex critical graphs. -/
theorem edgeRamseyNumber₂_bookGraph_eq_four_mul_add_two {n : ℕ} (hn1 : 1 ≤ n) (hn4 : n ≤ 4) :
    edgeRamseyNumber₂ (bookGraph n) (bookGraph n) = 4 * n + 2 := by
  apply le_antisymm (edgeRamseyNumber₂_bookGraph_le_four_mul_add_two n hn1)
  rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) with rfl | rfl | rfl | rfl
  · rw [edgeRamseyNumber₂_bookGraph_one_one]
  · rw [edgeRamseyNumber₂_bookGraph_two_two]
  · have hlt := lt_edgeRamseyNumber₂_of_avoid (G := paleyThirteen)
      bookFree_paleyThirteen bookFree_compl_paleyThirteen
    rw [Nat.card_eq_fintype_card, ZMod.card 13] at hlt; omega
  · have hlt := lt_edgeRamseyNumber₂_of_avoid (G := paleySeventeen)
      bookFree_paleySeventeen bookFree_compl_paleySeventeen
    rw [Nat.card_eq_fintype_card, ZMod.card 17] at hlt; omega

/-- **Diagonal book Ramsey lower bound for $2 \le n \le 5$.** Witnessed by
`(⊤ : SimpleGraph (Fin 3)) □ ⊤` ($n = 2$), `paleyThirteen` ($n = 3$), `paleySeventeen` ($n = 4$),
and `bookFiveCritical` ($n = 5$), one has $4n + 1 \le r(B_n, B_n)$. -/
theorem four_mul_add_one_le_edgeRamseyNumber₂_bookGraph {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5) :
    4 * n + 1 ≤ edgeRamseyNumber₂ (bookGraph n) (bookGraph n) := by
  by_cases hn5' : n = 5
  · subst hn5'
    have hlt := lt_edgeRamseyNumber₂_of_avoid (G := bookFiveCritical)
      bookFree_bookFiveCritical bookFree_compl_bookFiveCritical
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, ZMod.card 10] at hlt; omega
  · have := edgeRamseyNumber₂_bookGraph_eq_four_mul_add_two (by omega : 1 ≤ n) (by omega); omega

end ExactSmallBookRamsey
end SimpleGraph
