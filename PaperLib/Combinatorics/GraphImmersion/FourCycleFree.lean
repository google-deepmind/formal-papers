module

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.GraphImmersion.Clique
public import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle

import PaperLib.Combinatorics.SimpleGraph.OddGirth
import PaperLib.Combinatorics.StructuralDecomposition.Split
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Induced `4`-Cycle-Free Graphs and Quiroz's Clique Immersion Theorem

This module formalizes Wagon's structural classification of `{K₃, 2K₂}`-free complements and
Quiroz's theorem (2021) showing that every finite induced `4`-cycle-free simple graph `G` with
`α(G) ≤ 2` contains a strong totally odd `K_{⌈|V|/2⌉}`-immersion, all proved under standard
Lean axioms.

## Main declarations

* `SimpleGraph.IsC5BlowupJoinPartition`: universal-join `C₅`-blow-up supergraph partition `(Z, W)`
  of `G`, together with its projection, cyclic-shift, and lower-cardinality lemmas.
* `SimpleGraph.exists_disjoint_isClique_union_eq_univ_of_colorable_two_compl`,
  `SimpleGraph.half_card_add_one_le_cliqueNum_of_colorable_two_compl`: clique-cover and
  clique-number consequences of a `2`-colorable complement.
* `SimpleGraph.colorable_two_compl_or_exists_isC5BlowupJoinPartition`: Wagon's dichotomy showing
  every finite graph `G` with `G.indepNum ≤ 2` and `¬ G.HasInducedCycle 4` either has `2`-colorable
  complement or admits a universal-join `C₅`-blow-up partition.
* `SimpleGraph.cyclic_five_capacity_or_adjacent_clique`: cyclic `5`-tuple capacity routing lemma.
* `SimpleGraph.hasStrongTotallyOddCliqueImmersion_of_indepNum_le_two_of_not_hasInducedCycle_four`,
  `SimpleGraph.hasStrongCliqueImmersion_of_indepNum_le_two_of_not_hasInducedCycle_four`,
  `SimpleGraph.hasCliqueImmersion_of_indepNum_le_two_of_not_hasInducedCycle_four`, and their
  `Nat.card` variants over `[Finite V]`: Quiroz's theorem for strong totally odd, strong, and weak
  `K_{⌈|V|/2⌉}`-immersions.
* Concrete examples and sharpness of hypotheses on `cycleGraph 5`, `wheelGraph 5`, `⊥` on
  `Fin 5`, and `cycleGraph 4`.

## References

* Rong Chen, Zijian Deng, *A simple proof of the existence of complete bipartite graph immersion
  in graphs with independence number two*, arXiv:2412.04522 (2024) (source licensed under CC BY
  4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Universal-Join `C₅`-Blow-Up Partitions -/

section C5BlowupPartition

variable {V : Type*} {G : SimpleGraph V} {Z : Set V} {W : Fin 5 → Set V}

/-- A pair `(Z, W)` with `Z : Set V` and `W : Fin 5 → Set V` is a **universal-join `C₅`-blow-up
partition** of `G` if `Z` and the five nonempty parts `W 0, ..., W 4` partition `V`, `Z` and each
`W i` are cliques in `G`, `Z` is complete to `Zᶜ` in `G`, and each `W i` is complete to `W (i + 1)`
in `G` (indices modulo `5`). -/
@[expose]
def IsC5BlowupJoinPartition (G : SimpleGraph V) (Z : Set V) (W : Fin 5 → Set V) : Prop :=
  Disjoint Z (⋃ i, W i) ∧
    Pairwise (fun i j ↦ Disjoint (W i) (W j)) ∧
    Z ∪ (⋃ i, W i) = Set.univ ∧
    G.IsClique Z ∧
    (∀ i : Fin 5, G.IsClique (W i)) ∧
    (∀ z ∈ Z, ∀ v ∈ Zᶜ, G.Adj z v) ∧
    (∀ i : Fin 5, ∀ x ∈ W i, ∀ y ∈ W (i + 1), G.Adj x y) ∧
    (∀ i : Fin 5, (W i).Nonempty)

/-- Definitional expansion of `SimpleGraph.IsC5BlowupJoinPartition`. -/
lemma isC5BlowupJoinPartition_def (G : SimpleGraph V) (Z : Set V) (W : Fin 5 → Set V) :
    G.IsC5BlowupJoinPartition Z W =
      (Disjoint Z (⋃ i, W i) ∧
        Pairwise (fun i j ↦ Disjoint (W i) (W j)) ∧
        Z ∪ (⋃ i, W i) = Set.univ ∧
        G.IsClique Z ∧
        (∀ i : Fin 5, G.IsClique (W i)) ∧
        (∀ z ∈ Z, ∀ v ∈ Zᶜ, G.Adj z v) ∧
        (∀ i : Fin 5, ∀ x ∈ W i, ∀ y ∈ W (i + 1), G.Adj x y) ∧
        (∀ i : Fin 5, (W i).Nonempty)) := rfl

/-- Logical characterization of `SimpleGraph.IsC5BlowupJoinPartition`. -/
lemma isC5BlowupJoinPartition_iff (G : SimpleGraph V) (Z : Set V) (W : Fin 5 → Set V) :
    G.IsC5BlowupJoinPartition Z W ↔
      Disjoint Z (⋃ i, W i) ∧
        Pairwise (fun i j ↦ Disjoint (W i) (W j)) ∧
        Z ∪ (⋃ i, W i) = Set.univ ∧
        G.IsClique Z ∧
        (∀ i : Fin 5, G.IsClique (W i)) ∧
        (∀ z ∈ Z, ∀ v ∈ Zᶜ, G.Adj z v) ∧
        (∀ i : Fin 5, ∀ x ∈ W i, ∀ y ∈ W (i + 1), G.Adj x y) ∧
        (∀ i : Fin 5, (W i).Nonempty) := Iff.rfl

theorem IsC5BlowupJoinPartition.disjoint_universal (h : G.IsC5BlowupJoinPartition Z W) :
    Disjoint Z (⋃ i, W i) := h.1

theorem IsC5BlowupJoinPartition.pairwise_disjoint (h : G.IsC5BlowupJoinPartition Z W) :
    Pairwise (fun i j ↦ Disjoint (W i) (W j)) := h.2.1

theorem IsC5BlowupJoinPartition.union_eq_univ (h : G.IsC5BlowupJoinPartition Z W) :
    Z ∪ (⋃ i, W i) = Set.univ := h.2.2.1

theorem IsC5BlowupJoinPartition.isClique_universal (h : G.IsC5BlowupJoinPartition Z W) :
    G.IsClique Z := h.2.2.2.1

theorem IsC5BlowupJoinPartition.isClique_part (h : G.IsC5BlowupJoinPartition Z W) (i : Fin 5) :
    G.IsClique (W i) := h.2.2.2.2.1 i

theorem IsC5BlowupJoinPartition.adj_of_mem_universal (h : G.IsC5BlowupJoinPartition Z W)
    {z v : V} (hz : z ∈ Z) (hv : v ∈ Zᶜ) : G.Adj z v := h.2.2.2.2.2.1 z hz v hv

theorem IsC5BlowupJoinPartition.adj_add_one (h : G.IsC5BlowupJoinPartition Z W)
    {i : Fin 5} {x y : V} (hx : x ∈ W i) (hy : y ∈ W (i + 1)) : G.Adj x y :=
  h.2.2.2.2.2.2.1 i x hx y hy

theorem IsC5BlowupJoinPartition.nonempty_part (h : G.IsC5BlowupJoinPartition Z W) (i : Fin 5) :
    (W i).Nonempty := h.2.2.2.2.2.2.2 i

/-- In a universal-join `C₅`-blow-up partition `(Z, W)`, the union of the five parts `W i` equals
`Zᶜ`. -/
theorem IsC5BlowupJoinPartition.iUnion_eq_compl (h : G.IsC5BlowupJoinPartition Z W) :
    (⋃ i, W i) = Zᶜ :=
  Set.Subset.antisymm h.disjoint_universal.subset_compl_left fun x hxZ ↦
    (Set.eq_univ_iff_forall.mp h.union_eq_univ x).resolve_left hxZ

/-- Every part `W i` is disjoint from the universal clique `Z`. -/
theorem IsC5BlowupJoinPartition.disjoint_part_universal (h : G.IsC5BlowupJoinPartition Z W)
    (i : Fin 5) : Disjoint (W i) Z :=
  (h.disjoint_universal.mono_right (Set.subset_iUnion W i)).symm

/-- Adjacent parts `W i ∪ W (i + 1)` in a universal-join `C₅`-blow-up partition form a clique in
`G`. -/
theorem IsC5BlowupJoinPartition.isClique_union_add_one (h : G.IsC5BlowupJoinPartition Z W)
    (i : Fin 5) : G.IsClique (W i ∪ W (i + 1)) := by
  intro x hx y hy hxy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact h.isClique_part i hx hy hxy
  · exact h.adj_add_one hx hy
  · exact (h.adj_add_one hy hx).symm
  · exact h.isClique_part (i + 1) hx hy hxy

/-- Cyclic index shifting preserves `IsC5BlowupJoinPartition`. -/
theorem IsC5BlowupJoinPartition.shift (h : G.IsC5BlowupJoinPartition Z W) (i : Fin 5) :
    G.IsC5BlowupJoinPartition Z (fun j ↦ W (i + j)) := by
  have hunion : (⋃ j, W (i + j)) = ⋃ j, W j := by
    ext x
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨i + j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨j - i, by simpa using hj⟩⟩
  refine ⟨hunion ▸ h.disjoint_universal, ?_, hunion ▸ h.union_eq_univ, h.isClique_universal,
    fun j ↦ h.isClique_part (i + j), fun z hz v hv ↦ h.adj_of_mem_universal hz hv,
    fun j x hx y hy ↦ ?_, fun j ↦ h.nonempty_part (i + j)⟩
  · intro a b hab
    exact h.pairwise_disjoint (fun hEq ↦ hab (add_left_cancel hEq))
  · dsimp only at hx hy
    rw [← add_assoc] at hy
    exact h.adj_add_one hx hy

/-- Any finite graph admitting a universal-join `C₅`-blow-up partition has at least `5` vertices. -/
theorem IsC5BlowupJoinPartition.five_le_card [Fintype V] (h : G.IsC5BlowupJoinPartition Z W) :
    5 ≤ Fintype.card V := by
  classical
  choose f hf using h.nonempty_part
  have hinj : Function.Injective f := fun i j hij ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (h.pairwise_disjoint hne) (hf i) (hij ▸ hf j)
  simpa using Fintype.card_le_of_injective f hinj

end C5BlowupPartition

/-! ### 2. Wagon's `{K₃, 2K₂}`-Free Complement Dichotomy -/

section WagonDichotomy

private lemma cliqueFree_three_compl_of_indepNum_le_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (hα : G.indepNum ≤ 2) : Gᶜ.CliqueFree 3 := by
  intro t ht
  rw [isNClique_compl] at ht
  have hle : t.card ≤ G.indepNum := ht.isIndepSet.card_le_indepNum
  have hcard : t.card = 3 := ht.card_eq
  omega

private lemma isEmpty_twoK2Graph_compl_of_not_hasInducedCycle_four {V : Type*} {G : SimpleGraph V}
    (hC4 : ¬ G.HasInducedCycle 4) : IsEmpty (twoK2Graph ↪g Gᶜ) := by
  rw [isEmpty_twoK2Graph_embedding_iff_isEmpty_cycleGraph_four_compl, compl_compl]
  exact ⟨fun f ↦ hC4 ⟨f⟩⟩

/-- When `Gᶜ` is `2`-colorable, `V` partitions into two disjoint cliques of `G`. -/
theorem exists_disjoint_isClique_union_eq_univ_of_colorable_two_compl {V : Type*}
    {G : SimpleGraph V} (hcol : Gᶜ.Colorable 2) :
    ∃ A B : Set V, Disjoint A B ∧ A ∪ B = Set.univ ∧ G.IsClique A ∧ G.IsClique B := by
  obtain ⟨c⟩ := hcol
  refine ⟨{v | c v = 0}, {v | c v = 1}, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro v hv0 hv1
    simp only [Set.mem_ofPred_eq] at hv0 hv1
    exact absurd (hv0.symm.trans hv1) (by decide)
  · ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hlt := (c v).isLt
    by_cases h0 : (c v).val = 0
    · left; exact Fin.ext h0
    · right; exact Fin.ext (by omega)
  · intro x hx y hy hne
    change c x = 0 at hx
    change c y = 0 at hy
    by_contra hna
    exact absurd (hx.trans hy.symm) (c.valid ⟨hne, hna⟩)
  · intro x hx y hy hne
    change c x = 1 at hx
    change c y = 1 at hy
    by_contra hna
    exact absurd (hx.trans hy.symm) (c.valid ⟨hne, hna⟩)

/-- If `Gᶜ` is `2`-colorable on a finite vertex set, then `⌈|V| / 2⌉ ≤ ω(G)`. -/
theorem half_card_add_one_le_cliqueNum_of_colorable_two_compl {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hcol : Gᶜ.Colorable 2) :
    (Fintype.card V + 1) / 2 ≤ G.cliqueNum := by
  classical
  obtain ⟨A, B, hdisj, huniv, hA, hB⟩ :=
    exists_disjoint_isClique_union_eq_univ_of_colorable_two_compl hcol
  have hdisjF : Disjoint A.toFinset B.toFinset := Set.disjoint_toFinset.mpr hdisj
  have hunivF : A.toFinset ∪ B.toFinset = Finset.univ := by
    ext v
    have hv := Set.eq_univ_iff_forall.mp huniv v
    simpa using hv
  have hcard : A.toFinset.card + B.toFinset.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisjF, hunivF, Finset.card_univ]
  have hA_le : A.toFinset.card ≤ G.cliqueNum :=
    (show G.IsClique (A.toFinset : Set V) by simpa using hA).card_le_cliqueNum
  have hB_le : B.toFinset.card ≤ G.cliqueNum :=
    (show G.IsClique (B.toFinset : Set V) by simpa using hB).card_le_cliqueNum
  omega

private lemma two_le_length_of_adj_of_notMem_edges {V : Type*} {H : SimpleGraph V}
    {u v : V} (p : H.Walk u v) (hadj : H.Adj u v) (hmem : s(u, v) ∉ p.edges) :
    2 ≤ p.length := by
  cases p with
  | nil => exact (hadj.ne rfl).elim
  | cons h q =>
    cases q with
    | nil => exact (hmem (by simp)).elim
    | cons _ _ => simp

private lemma exists_chordless_odd_cycle_of_not_colorable_two {V : Type*} {H : SimpleGraph V}
    (hnb : ¬ H.Colorable 2) :
    ∃ (a : V) (c : H.Walk a a),
      c.IsCycle ∧ c.IsChordless ∧ Odd c.length ∧ H.oddGirth = c.length := by
  classical
  have hnb' : ¬ H.IsBipartite := hnb
  obtain ⟨a, c, hc, hodd, hlen⟩ := exists_oddGirth_eq_length hnb'
  refine ⟨a, c, hc, ?_, hodd, hlen⟩
  rw [Walk.isChordless_iff_forall_mem_edges]
  intro x y hx hy hadj
  by_contra hnedge
  let c' := c.rotate x hx
  have hy' : y ∈ c'.support := (c.mem_support_rotate_iff x hx).mpr hy
  have hnedge' : s(x, y) ∉ c'.edges := fun hmem ↦
    hnedge ((c.rotate_edges x hx).mem_iff.mp hmem)
  let p₁ := c'.takeUntil y hy'
  let p₂ := c'.dropUntil y hy'
  have hp₁_ge : 2 ≤ p₁.length :=
    two_le_length_of_adj_of_notMem_edges p₁ hadj
      (fun h ↦ hnedge' (c'.edges_takeUntil_subset_edges hy' h))
  have hp₂_ge : 2 ≤ p₂.length :=
    two_le_length_of_adj_of_notMem_edges p₂ hadj.symm
      (fun h ↦ hnedge' (Sym2.eq_swap ▸ c'.edges_dropUntil_subset_edges hy' h))
  have hsum : p₁.length + p₂.length = c.length := by
    rw [← Walk.length_append, c'.take_spec hy', c.length_rotate]
  let w₁ : H.Walk x x := p₁.append hadj.symm.toWalk
  let w₂ : H.Walk x x := Walk.cons hadj p₂
  have hw₁_len : w₁.length = p₁.length + 1 := by simp [w₁]
  have hw₂_len : w₂.length = p₂.length + 1 := by simp [w₂]
  have hodd_or : Odd w₁.length ∨ Odd w₂.length := by
    by_contra hne
    rw [not_or, Nat.not_odd_iff_even, Nat.not_odd_iff_even] at hne
    obtain ⟨k, hk⟩ := hodd
    obtain ⟨m, hm⟩ := hne.1
    obtain ⟨n, hn⟩ := hne.2
    omega
  rcases hodd_or with hodd₁ | hodd₂
  · have hge := w₁.oddGirth_le_length_of_odd hodd₁
    omega
  · have hge := w₂.oddGirth_le_length_of_odd hodd₂
    omega

private def embeddingCycleGraphOfIsChordless {V : Type*} {H : SimpleGraph V}
    {u : V} {c : H.Walk u u} (hc : c.IsCycle) (hcl : c.IsChordless) :
    cycleGraph c.length ↪g H where
  toFun i := c.getVert i.val
  inj' i j hij := Fin.ext <| hc.getVert_injOn' i.isLt j.isLt hij
  map_rel_iff' {i j} := by
    have h3 : 3 ≤ c.length := hc.three_le_length
    have key {a b : Fin c.length} (hab : (b - a).val = 1) :
        H.Adj (c.getVert a) (c.getVert b) := by
      rcases Nat.lt_or_ge b.val a.val with hlt | hge
      · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)] at hab
        rw [show a.val = c.length - 1 by omega, show b.val = 0 by omega, Walk.getVert_zero]
        exact c.adj_penultimate hc.not_nil
      · rw [Fin.sub_val_of_le (Fin.le_def.mpr hge)] at hab
        exact (show b.val = a.val + 1 by omega) ▸ c.adj_getVert_succ a.isLt
    refine ⟨fun hadj ↦ ?_, fun hcg ↦ (cycleGraph_adj'.mp hcg).elim (fun h ↦ (key h).symm) key⟩
    obtain ⟨k, hk, heq⟩ := c.mk_mem_edges_iff_exists.mp
      (hcl.mem_edges (c.getVert_mem_support i.val) (c.getVert_mem_support j.val) hadj)
    have step {a b : Fin c.length} (ha : c.getVert k = c.getVert a.val)
        (hb : c.getVert (k + 1) = c.getVert b.val) : (b - a).val = 1 := by
      have hka : k = a.val := hc.getVert_injOn' hk a.isLt ha
      rw [hka] at hb
      by_cases hlast : a.val + 1 = c.length
      · rw [hlast, c.getVert_length] at hb
        have hb0 : 0 = b.val := hc.getVert_injOn' (show 0 < c.length by omega) b.isLt
          (c.getVert_zero.trans hb)
        rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))]; omega
      · have hb1 : a.val + 1 = b.val := hc.getVert_injOn' (show a.val + 1 < c.length by omega)
          b.isLt hb
        rw [Fin.sub_val_of_le (Fin.le_def.mpr (by omega))]; omega
    exact cycleGraph_adj'.mpr ((Sym2.eq_iff.mp heq).elim
      (fun ⟨hi, hj⟩ ↦ .inr (step hi hj)) (fun ⟨hj, hi⟩ ↦ .inl (step hj hi)))

private def twoK2EmbeddingOfEdges {V : Type*} {H : SimpleGraph V} {a b c d : V}
    (hab : H.Adj a b) (hcd : H.Adj c d)
    (hac : ¬ H.Adj a c) (had : ¬ H.Adj a d) (hbc : ¬ H.Adj b c) (hbd : ¬ H.Adj b d) :
    twoK2Graph ↪g H :=
  let fn : Fin 2 ⊕ Fin 2 → V | .inl 0 => a | .inl 1 => b | .inr 0 => c | .inr 1 => d
  have hac_ne : a ≠ c := fun h ↦ had (h ▸ hcd)
  have had_ne : a ≠ d := fun h ↦ hac (h ▸ hcd.symm)
  have hbc_ne : b ≠ c := fun h ↦ hbd (h ▸ hcd)
  have hbd_ne : b ≠ d := fun h ↦ hbc (h ▸ hcd.symm)
  { toFun := fn
    inj' := by
      rintro (u | u) (v | v) heq <;> fin_cases u <;> fin_cases v <;> dsimp [fn] at heq <;>
        first | rfl | exact absurd heq (by first
          | exact hab.ne | exact hab.ne.symm | exact hcd.ne | exact hcd.ne.symm
          | exact hac_ne | exact hac_ne.symm | exact had_ne | exact had_ne.symm
          | exact hbc_ne | exact hbc_ne.symm | exact hbd_ne | exact hbd_ne.symm)
    map_rel_iff' {x y} := by
      have hba := hab.symm; have hdc := hcd.symm
      have hca : ¬ H.Adj c a := fun h ↦ hac h.symm; have hda : ¬ H.Adj d a := fun h ↦ had h.symm
      have hcb : ¬ H.Adj c b := fun h ↦ hbc h.symm; have hdb : ¬ H.Adj d b := fun h ↦ hbd h.symm
      have haa := H.loopless.irrefl a; have hbb := H.loopless.irrefl b
      have hcc := H.loopless.irrefl c; have hdd := H.loopless.irrefl d
      rcases x with u | u <;> rcases y with v | v <;> fin_cases u <;> fin_cases v <;> dsimp [fn] <;>
        first
        | exact ⟨fun h ↦ absurd h (by assumption), fun h ↦ absurd h (by decide)⟩
        | exact ⟨fun _ ↦ by decide, fun _ ↦ by assumption⟩ }

private lemma cycleGraph_adj_succ_of_seven_le {n i : ℕ} (hn : 7 ≤ n) (hi : i ≤ 4) :
    (cycleGraph n).Adj ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := by
  rw [cycleGraph_adj']; right
  rw [Fin.sub_val_of_le (Fin.le_def.mpr (Nat.le_succ i))]
  simp

private lemma not_cycleGraph_adj_of_seven_le {n i j : ℕ} (hn : 7 ≤ n)
    (hi : i ≤ 4) (hj : j ≤ 4) (hdiff : i + 2 ≤ j) :
    ¬ (cycleGraph n).Adj ⟨i, by omega⟩ ⟨j, by omega⟩ := by
  rw [cycleGraph_adj']
  rintro (h | h)
  · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by simp; omega))] at h
    simp only at h; omega
  · rw [Fin.sub_val_of_le (Fin.le_def.mpr (by simp; omega))] at h
    simp only at h; omega

private lemma exists_cycleGraph_five_embedding_of_not_colorable_two
    {V : Type*} {H : SimpleGraph V}
    (hnb : ¬ H.Colorable 2) (hcf : H.CliqueFree 3) (h2K2 : IsEmpty (twoK2Graph ↪g H)) :
    Nonempty (cycleGraph 5 ↪g H) := by
  obtain ⟨_, c, hc, hcl, hodd, hlen⟩ := exists_chordless_odd_cycle_of_not_colorable_two hnb
  have h5_e : (5 : ℕ∞) ≤ H.eoddGirth := cliqueFree_three_iff_five_le_eoddGirth.mp hcf
  have h5_len : 5 ≤ c.length := by
    rw [← natCast_oddGirth_eq_eoddGirth hnb, hlen] at h5_e
    exact ENat.natCast_le_natCast.mp h5_e
  let f : cycleGraph c.length ↪g H := embeddingCycleGraphOfIsChordless hc hcl
  have hlt7 : ¬ 7 ≤ c.length := fun h7 ↦ by
    refine h2K2.false (twoK2EmbeddingOfEdges
      (f.map_adj_iff.mpr (cycleGraph_adj_succ_of_seven_le h7 (i := 0) (by omega)))
      (f.map_adj_iff.mpr (cycleGraph_adj_succ_of_seven_le h7 (i := 3) (by omega)))
      (mt f.map_adj_iff.mp
        (not_cycleGraph_adj_of_seven_le h7 (i := 0) (j := 3) (by omega) (by omega) (by omega)))
      (mt f.map_adj_iff.mp
        (not_cycleGraph_adj_of_seven_le h7 (i := 0) (j := 4) (by omega) (by omega) (by omega)))
      (mt f.map_adj_iff.mp
        (not_cycleGraph_adj_of_seven_le h7 (i := 1) (j := 3) (by omega) (by omega) (by omega)))
      (mt f.map_adj_iff.mp
        (not_cycleGraph_adj_of_seven_le h7 (i := 1) (j := 4) (by omega) (by omega) (by omega))))
  have hc5 : c.length = 5 := by
    obtain ⟨k, hk⟩ := hodd
    omega
  exact ⟨hc5 ▸ f⟩

private lemma fin5_bool_classify (b₀ b₁ b₂ b₃ b₄ : Bool) :
    let f : Fin 5 → Bool := ![b₀, b₁, b₂, b₃, b₄]
    (∀ i : Fin 5, ¬ (f i = true ∧ f (i + 1) = true)) →
    (∀ j : Fin 5, ∃ i : Fin 5, f i ≠ decide (i = j)) →
    (∀ i : Fin 5, f i = false) ∨
      ∃ j : Fin 5, ∀ i : Fin 5, f i = true ↔ i = j - 1 ∨ i = j + 1 := by
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> decide

private lemma fin5_pair_eq_iff (j₁ j₂ : Fin 5) :
    (∀ i : Fin 5, (i = j₁ - 1 ∨ i = j₁ + 1) ↔ (i = j₂ - 1 ∨ i = j₂ + 1)) → j₁ = j₂ := by
  fin_cases j₁ <;> fin_cases j₂ <;> decide

private lemma cycleGraph_five_adj_iff (i j : Fin 5) :
    (cycleGraph 5).Adj i j ↔ j = i - 1 ∨ j = i + 1 := by
  fin_cases i <;> fin_cases j <;> decide

private lemma cycleGraph_five_not_adj_add_two (j : Fin 5) :
    j + 2 ≠ j - 1 ∧ j + 2 ≠ j + 1 := by
  fin_cases j <;> decide

private lemma cycleGraph_five_not_adj_add_three (j : Fin 5) :
    j + 3 ≠ j - 1 ∧ j + 3 ≠ j + 1 := by
  fin_cases j <;> decide

private lemma not_triangle_of_cliqueFree_three {V : Type*} {H : SimpleGraph V}
    (hcf : H.CliqueFree 3) {a b c : V}
    (hab : H.Adj a b) (hac : H.Adj a c) (hbc : H.Adj b c) : False := by
  classical
  exact hcf {a, b, c} (is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)

/-- **Wagon's `{K₃, 2K₂}`-Free Complement Dichotomy**: every finite simple graph `G` with
`G.indepNum ≤ 2` and no induced `4`-cycle either has a `2`-colorable complement (partitioning into
two cliques of `G`) or admits a universal-join `C₅`-blow-up partition `(Z, W)`. -/
theorem colorable_two_compl_or_exists_isC5BlowupJoinPartition {V : Type*} [Finite V]
    {G : SimpleGraph V} (hα : G.indepNum ≤ 2) (hC4 : ¬ G.HasInducedCycle 4) :
    Gᶜ.Colorable 2 ∨ ∃ (Z : Set V) (W : Fin 5 → Set V), G.IsC5BlowupJoinPartition Z W := by
  classical
  by_cases hcol : Gᶜ.Colorable 2
  · exact Or.inl hcol
  right
  have hcf : Gᶜ.CliqueFree 3 := cliqueFree_three_compl_of_indepNum_le_two hα
  have h2K2 : IsEmpty (twoK2Graph ↪g Gᶜ) :=
    isEmpty_twoK2Graph_compl_of_not_hasInducedCycle_four hC4
  obtain ⟨u⟩ := exists_cycleGraph_five_embedding_of_not_colorable_two hcol hcf h2K2
  let Z : Set V := {x : V | ∀ i : Fin 5, ¬ Gᶜ.Adj x (u i)}
  let Vpart : Fin 5 → Set V :=
    fun j ↦ {x : V | ∀ i : Fin 5, Gᶜ.Adj x (u i) ↔ i = j - 1 ∨ i = j + 1}
  have hmem_u : ∀ j : Fin 5, u j ∈ Vpart j := fun j i ↦ by
    rw [u.map_adj_iff, cycleGraph_five_adj_iff]
  have hclassify : ∀ x : V, x ∈ Z ∨ ∃ j : Fin 5, x ∈ Vpart j := by
    intro x
    let f : Fin 5 → Bool :=
      ![decide (Gᶜ.Adj x (u 0)), decide (Gᶜ.Adj x (u 1)), decide (Gᶜ.Adj x (u 2)),
        decide (Gᶜ.Adj x (u 3)), decide (Gᶜ.Adj x (u 4))]
    have hf : ∀ i : Fin 5, f i = decide (Gᶜ.Adj x (u i)) := fun i ↦ by fin_cases i <;> rfl
    have hno_adj : ∀ i : Fin 5, ¬ (f i = true ∧ f (i + 1) = true) := fun i ⟨h1, h2⟩ ↦ by
      rw [hf, decide_eq_true_eq] at h1 h2
      have hu : Gᶜ.Adj (u i) (u (i + 1)) :=
        u.map_adj_iff.mpr ((cycleGraph_five_adj_iff i (i + 1)).mpr (Or.inr rfl))
      exact not_triangle_of_cliqueFree_three hcf h1 h2 hu
    have hno_single : ∀ j : Fin 5, ∃ i : Fin 5, f i ≠ decide (i = j) := by
      intro j
      by_contra hnone
      push Not at hnone
      have hxj : Gᶜ.Adj x (u j) := by
        have := hnone j
        rw [hf] at this
        simpa using this
      have hxn2 : ¬ Gᶜ.Adj x (u (j + 2)) := by
        have := hnone (j + 2)
        rw [hf] at this
        have hne : j + 2 ≠ j := by fin_cases j <;> decide
        simpa [hne] using this
      have hxn3 : ¬ Gᶜ.Adj x (u (j + 3)) := by
        have := hnone (j + 3)
        rw [hf] at this
        have hne : j + 3 ≠ j := by fin_cases j <;> decide
        simpa [hne] using this
      have hu23 : Gᶜ.Adj (u (j + 2)) (u (j + 3)) :=
        u.map_adj_iff.mpr ((cycleGraph_five_adj_iff (j + 2) (j + 3)).mpr
          (Or.inr (by fin_cases j <;> decide)))
      have hun2 : ¬ Gᶜ.Adj (u j) (u (j + 2)) := by
        rw [u.map_adj_iff, cycleGraph_five_adj_iff]
        push Not
        exact cycleGraph_five_not_adj_add_two j
      have hun3 : ¬ Gᶜ.Adj (u j) (u (j + 3)) := by
        rw [u.map_adj_iff, cycleGraph_five_adj_iff]
        push Not
        exact cycleGraph_five_not_adj_add_three j
      exact h2K2.false (twoK2EmbeddingOfEdges hxj hu23 hxn2 hxn3 hun2 hun3)
    rcases fin5_bool_classify (decide (Gᶜ.Adj x (u 0))) (decide (Gᶜ.Adj x (u 1)))
        (decide (Gᶜ.Adj x (u 2))) (decide (Gᶜ.Adj x (u 3))) (decide (Gᶜ.Adj x (u 4)))
        hno_adj hno_single with hzero | ⟨j, hj⟩
    · left
      intro i
      have hi : f i = false := hzero i
      rw [hf, decide_eq_false_iff_not] at hi
      exact hi
    · right
      refine ⟨j, fun i ↦ ?_⟩
      have hi : f i = true ↔ i = j - 1 ∨ i = j + 1 := hj i
      rw [hf, decide_eq_true_eq] at hi
      exact hi
  have hZ_no_edge : ∀ z ∈ Z, ∀ v : V, ¬ Gᶜ.Adj z v := by
    intro z hz v hzv
    rcases hclassify v with hvZ | ⟨j, hvj⟩
    · have hu01 : Gᶜ.Adj (u 0) (u 1) :=
        u.map_adj_iff.mpr ((cycleGraph_five_adj_iff 0 1).mpr (Or.inr rfl))
      exact h2K2.false (twoK2EmbeddingOfEdges hzv hu01 (hz 0) (hz 1) (hvZ 0) (hvZ 1))
    · have hu23 : Gᶜ.Adj (u (j + 2)) (u (j + 3)) :=
        u.map_adj_iff.mpr ((cycleGraph_five_adj_iff (j + 2) (j + 3)).mpr
          (Or.inr (by fin_cases j <;> decide)))
      have hvn2 : ¬ Gᶜ.Adj v (u (j + 2)) := by
        rw [hvj]; push Not; exact cycleGraph_five_not_adj_add_two j
      have hvn3 : ¬ Gᶜ.Adj v (u (j + 3)) := by
        rw [hvj]; push Not; exact cycleGraph_five_not_adj_add_three j
      exact h2K2.false (twoK2EmbeddingOfEdges hzv hu23 (hz (j + 2)) (hz (j + 3)) hvn2 hvn3)
  let W : Fin 5 → Set V := fun i ↦ Vpart (2 * i)
  have h2_inj : Function.Injective (fun i : Fin 5 ↦ 2 * i) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)
  have hW_union : (⋃ i, W i) = ⋃ j, Vpart j := by
    ext x
    simp only [W, Set.mem_iUnion]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨2 * i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨3 * j, ?_⟩⟩
    have h32 : 2 * (3 * j) = j := by fin_cases j <;> decide
    rwa [h32]
  refine ⟨Z, W, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hW_union, Set.disjoint_left]
    rintro x hxZ ⟨_, ⟨j, rfl⟩, hxj⟩
    exact hxZ (j + 1) ((hxj (j + 1)).mpr (Or.inr rfl))
  · intro i₁ i₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact hne (h2_inj (fin5_pair_eq_iff (2 * i₁) (2 * i₂) fun k ↦ (hx₁ k).symm.trans (hx₂ k)))
  · rw [hW_union]
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_univ, iff_true]
    exact hclassify x
  · intro z₁ hz₁ z₂ hz₂ hne
    by_contra hna
    exact hZ_no_edge z₁ hz₁ z₂ ⟨hne, hna⟩
  · intro i x hx y hy hne
    have hx_adj : Gᶜ.Adj (u (2 * i + 1)) x := ((hx (2 * i + 1)).mpr (Or.inr rfl)).symm
    have hy_adj : Gᶜ.Adj (u (2 * i + 1)) y := ((hy (2 * i + 1)).mpr (Or.inr rfl)).symm
    by_contra hna
    exact not_triangle_of_cliqueFree_three hcf hx_adj hy_adj ⟨hne, hna⟩
  · intro z hz v hv
    have hne : z ≠ v := fun h ↦ hv (h ▸ hz)
    by_contra hna
    exact hZ_no_edge z hz v ⟨hne, hna⟩
  · intro i x hx y hy
    have hne : x ≠ y := by
      intro hEq
      have hij : (i : Fin 5) = i + 1 := by
        apply h2_inj
        apply fin5_pair_eq_iff (2 * i) (2 * (i + 1))
        intro k
        exact (hx k).symm.trans (hEq ▸ hy k)
      exact absurd hij (by fin_cases i <;> decide)
    have hx_adj : Gᶜ.Adj (u (2 * i + 1)) x := ((hx (2 * i + 1)).mpr (Or.inr rfl)).symm
    have hy_adj : Gᶜ.Adj (u (2 * i + 1)) y := by
      have hk : 2 * i + 1 = 2 * (i + 1) - 1 := by fin_cases i <;> decide
      exact ((hy (2 * i + 1)).mpr (Or.inl hk)).symm
    by_contra hna
    exact not_triangle_of_cliqueFree_three hcf hx_adj hy_adj ⟨hne, hna⟩
  · intro i
    exact ⟨u (2 * i), hmem_u (2 * i)⟩

end WagonDichotomy

/-! ### 3. Cyclic `5`-Tuple Capacity Routing Lemma -/

section DihedralFiveTuple

/-- **Cyclic `5`-tuple capacity routing lemma**: for any five weights `w : Fin 5 → ℕ` summing to
`N` with target `t = ⌈N / 2⌉ = (N + 1) / 2`, either two cyclically consecutive weights sum to at
least `t`, or some cyclic shift satisfies the capacity inequalities needed for length-`3`
edge-disjoint path routing across `W₄ ↔ W₃ ↔ W₂ ↔ B₁`. -/
theorem cyclic_five_capacity_or_adjacent_clique (w : Fin 5 → ℕ) :
    (∃ i : Fin 5, (∑ j : Fin 5, w j + 1) / 2 ≤ w i + w (i + 1)) ∨
    ∃ i : Fin 5,
      w (i + 4) + w i ≤ (∑ j : Fin 5, w j + 1) / 2 ∧
      (∑ j : Fin 5, w j + 1) / 2 ≤ w (i + 4) + w i + w (i + 1) ∧
      (∑ j : Fin 5, w j + 1) / 2 - (w (i + 4) + w i) ≤ w (i + 3) ∧
      w (i + 4) ≤ w (i + 2) := by
  by_cases h1 : ∃ i : Fin 5, (∑ j : Fin 5, w j + 1) / 2 ≤ w i + w (i + 1)
  · exact Or.inl h1
  right
  push Not at h1
  have h0 := h1 0; have h1' := h1 1; have h2 := h1 2; have h3 := h1 3; have h4 := h1 4
  rw [Fin.sum_univ_five] at h0 h1' h2 h3 h4
  change w 0 + w 1 < _ at h0
  change w 1 + w 2 < _ at h1'
  change w 2 + w 3 < _ at h2
  change w 3 + w 4 < _ at h3
  change w 4 + w 0 < _ at h4
  have hex : ∃ i : Fin 5, w (i + 4) ≤ w (i + 2) := by
    by_contra hno
    push Not at hno
    have k0 := hno 0; have k1 := hno 1; have k2 := hno 2; have k3 := hno 3; have k4 := hno 4
    change w 2 < w 4 at k0
    change w 3 < w 0 at k1
    change w 4 < w 1 at k2
    change w 0 < w 2 at k3
    change w 1 < w 3 at k4
    omega
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, ?_, ?_, ?_, hi⟩
  · rw [Fin.sum_univ_five]
    rcases (by fin_cases i <;> simp :
        i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
    · change w 4 + w 0 ≤ _; omega
    · change w 0 + w 1 ≤ _; omega
    · change w 1 + w 2 ≤ _; omega
    · change w 2 + w 3 ≤ _; omega
    · change w 3 + w 4 ≤ _; omega
  · rw [Fin.sum_univ_five]
    rcases (by fin_cases i <;> simp :
        i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
    · change _ ≤ w 4 + w 0 + w 1; omega
    · change _ ≤ w 0 + w 1 + w 2; omega
    · change _ ≤ w 1 + w 2 + w 3; omega
    · change _ ≤ w 2 + w 3 + w 4; omega
    · change _ ≤ w 3 + w 4 + w 0; omega
  · rw [Fin.sum_univ_five]
    rcases (by fin_cases i <;> simp :
        i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
    · change _ - (w 4 + w 0) ≤ w 3; omega
    · change _ - (w 0 + w 1) ≤ w 4; omega
    · change _ - (w 1 + w 2) ≤ w 0; omega
    · change _ - (w 2 + w 3) ≤ w 1; omega
    · change _ - (w 3 + w 4) ≤ w 2; omega

end DihedralFiveTuple

/-! ### 4. Quiroz's Theorem (2021) -/

section QuirozTheorem

private lemma isClique_union_of_pairwise {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hA : G.IsClique A) (hB : G.IsClique B) (hAB : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y) :
    G.IsClique (A ∪ B) := by
  intro x hx y hy hxy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hA hx hy hxy
  · exact hAB x hx y hy
  · exact (hAB y hy x hx).symm
  · exact hB hx hy hxy

private lemma hasStrongTotallyOddCliqueImmersion_of_c5Blowup
    {U : Type*} [Fintype U] {H : SimpleGraph U} {P : Fin 5 → Set U}
    (hdisj : Pairwise (fun i j ↦ Disjoint (P i) (P j)))
    (huniv : (⋃ i, P i) = Set.univ)
    (hclique : ∀ i : Fin 5, H.IsClique (P i))
    (hcomp : ∀ i : Fin 5, ∀ x ∈ P i, ∀ y ∈ P (i + 1), H.Adj x y) :
    H.HasStrongTotallyOddCliqueImmersion ((Fintype.card U + 1) / 2) := by
  classical
  let w : Fin 5 → ℕ := fun i ↦ (P i).toFinset.card
  have hsum_w : ∑ i : Fin 5, w i = Fintype.card U := by
    rw [← Finset.card_biUnion (fun i _ j _ hij ↦ Set.disjoint_toFinset.mpr (hdisj hij))]
    have hbi : (Finset.univ : Finset (Fin 5)).biUnion (fun i ↦ (P i).toFinset) = Finset.univ := by
      ext u
      have hu : u ∈ ⋃ i, P i := by rw [huniv]; trivial
      simpa using hu
    rw [hbi, Finset.card_univ]
  rcases cyclic_five_capacity_or_adjacent_clique w with ⟨i, hi⟩ | ⟨i, h40, h401, hsub3, h42⟩
  · have hne_i : i ≠ i + 1 := by fin_cases i <;> decide
    have hdisj_i : Disjoint (P i).toFinset (P (i + 1)).toFinset :=
      Set.disjoint_toFinset.mpr (hdisj hne_i)
    have hclq : H.IsClique (((P i).toFinset ∪ (P (i + 1)).toFinset : Finset U) : Set U) := by
      rw [Finset.coe_union, Set.coe_toFinset, Set.coe_toFinset]
      exact isClique_union_of_pairwise (hclique i) (hclique (i + 1)) (hcomp i)
    have hle : (Fintype.card U + 1) / 2 ≤ H.cliqueNum := by
      rw [← hsum_w]
      calc (∑ j : Fin 5, w j + 1) / 2 ≤ w i + w (i + 1) := hi
        _ = ((P i).toFinset ∪ (P (i + 1)).toFinset).card :=
          (Finset.card_union_of_disjoint hdisj_i).symm
        _ ≤ H.cliqueNum := hclq.card_le_cliqueNum
    exact HasStrongTotallyOddCliqueImmersion.of_le_cliqueNum hle
  · let Q : Fin 5 → Set U := fun j ↦ P (i + j)
    have hQ_disj : Pairwise (fun a b ↦ Disjoint (Q a) (Q b)) := fun a b hab ↦
      hdisj (fun hEq ↦ hab (add_left_cancel hEq))
    have hQ_clique : ∀ j : Fin 5, H.IsClique (Q j) := fun j ↦ hclique (i + j)
    have hQ_comp : ∀ j : Fin 5, ∀ x ∈ Q j, ∀ y ∈ Q (j + 1), H.Adj x y := fun j x hx y hy ↦ by
      dsimp only [Q] at hx hy
      rw [← add_assoc] at hy
      exact hcomp (i + j) x hx y hy
    let F0 := (Q 0).toFinset
    let F1 := (Q 1).toFinset
    let F2 := (Q 2).toFinset
    let F3 := (Q 3).toFinset
    let F4 := (Q 4).toFinset
    have hF_disj : ∀ a b : Fin 5, a ≠ b → Disjoint (Q a).toFinset (Q b).toFinset :=
      fun _ _ hab ↦ Set.disjoint_toFinset.mpr (hQ_disj hab)
    let t := (Fintype.card U + 1) / 2
    have ht_eq : t = (∑ j : Fin 5, w j + 1) / 2 := by rw [hsum_w]
    have hF40 : F4.card + F0.card ≤ t := by simpa [t, ht_eq, F4, F0, Q, w] using h40
    have hF401 : t ≤ F4.card + F0.card + F1.card := by
      simpa [t, ht_eq, F4, F0, F1, Q, w] using h401
    let k := t - (F4.card + F0.card)
    have hk_le1 : k ≤ F1.card := by omega
    have hk_le3 : k ≤ F3.card := by simpa [k, t, ht_eq, F4, F0, F3, Q, w] using hsub3
    have h4_le2 : F4.card ≤ F2.card := by simpa [F4, F2, Q, w] using h42
    obtain ⟨B1, hB1_sub, hB1_card⟩ := Finset.exists_subset_card_eq hk_le1
    let B : Finset U := F4 ∪ F0 ∪ B1
    have hdisj40 : Disjoint F4 F0 := hF_disj 4 0 (by decide)
    have hdisj4B1 : Disjoint F4 B1 := (hF_disj 4 1 (by decide)).mono_right hB1_sub
    have hdisj0B1 : Disjoint F0 B1 := (hF_disj 0 1 (by decide)).mono_right hB1_sub
    have hB_card : B.card = t := by
      have hdisj40_B1 : Disjoint (F4 ∪ F0) B1 := Finset.disjoint_union_left.mpr ⟨hdisj4B1, hdisj0B1⟩
      rw [Finset.card_union_of_disjoint hdisj40_B1, Finset.card_union_of_disjoint hdisj40,
        hB1_card]
      omega
    let e4 : F4 ≃ Fin F4.card := Fintype.equivFinOfCardEq (Fintype.card_coe F4)
    let e2 : Fin F2.card ≃ F2 := (Fintype.equivFinOfCardEq (Fintype.card_coe F2)).symm
    let ι₂ : U → U := fun x ↦ if hx : x ∈ F4 then (e2 (Fin.castLE h4_le2 (e4 ⟨x, hx⟩))).val else x
    have hι₂_mem : ∀ {x}, x ∈ F4 → ι₂ x ∈ F2 := fun {x} hx ↦ by
      simp only [ι₂, hx, ↓reduceDIte]
      exact (e2 _).property
    have hι₂_inj : ∀ {x y}, x ∈ F4 → y ∈ F4 → ι₂ x = ι₂ y → x = y := fun {x y} hx hy heq ↦ by
      simp only [ι₂, hx, hy, ↓reduceDIte] at heq
      have hsub := e2.injective (Subtype.ext heq)
      have hval : (e4 ⟨x, hx⟩).val = (e4 ⟨y, hy⟩).val := by simpa using congrArg Fin.val hsub
      exact congrArg Subtype.val (e4.injective (Fin.ext hval))
    let eB1 : B1 ≃ Fin B1.card := Fintype.equivFinOfCardEq (Fintype.card_coe B1)
    let e3 : Fin F3.card ≃ F3 := (Fintype.equivFinOfCardEq (Fintype.card_coe F3)).symm
    let hk_le3' : B1.card ≤ F3.card := hB1_card.symm ▸ hk_le3
    let ι₃ : U → U := fun x ↦ if hx : x ∈ B1 then (e3 (Fin.castLE hk_le3' (eB1 ⟨x, hx⟩))).val else x
    have hι₃_mem : ∀ {x}, x ∈ B1 → ι₃ x ∈ F3 := fun {x} hx ↦ by
      simp only [ι₃, hx, ↓reduceDIte]
      exact (e3 _).property
    have hι₃_inj : ∀ {x y}, x ∈ B1 → y ∈ B1 → ι₃ x = ι₃ y → x = y := fun {x y} hx hy heq ↦ by
      simp only [ι₃, hx, hy, ↓reduceDIte] at heq
      have hsub := e3.injective (Subtype.ext heq)
      have hval : (eB1 ⟨x, hx⟩).val = (eB1 ⟨y, hy⟩).val := by simpa using congrArg Fin.val hsub
      exact congrArg Subtype.val (eB1.injective (Fin.ext hval))
    have h40_clique : H.IsClique ((F4 ∪ F0 : Finset U) : Set U) := by
      rw [Finset.coe_union]
      exact isClique_union_of_pairwise (by simpa [F4] using hQ_clique 4)
        (by simpa [F0] using hQ_clique 0)
        (fun x hx y hy ↦ hQ_comp 4 x (by simpa [F4] using hx) y (by simpa [F0] using hy))
    have h01_clique : H.IsClique ((F0 ∪ B1 : Finset U) : Set U) := by
      rw [Finset.coe_union]
      have hF1_clq : H.IsClique (F1 : Set U) := by simpa [F1] using hQ_clique 1
      exact isClique_union_of_pairwise (by simpa [F0] using hQ_clique 0)
        (hF1_clq.subset (Finset.coe_subset.mpr hB1_sub))
        (fun x hx y hy ↦ hQ_comp 0 x (by simpa [F0] using hx) y
          (by simpa [F1] using hB1_sub hy))
    have hmiss : ∀ {u v : U}, u ∈ (B : Set U) → v ∈ (B : Set U) → u ≠ v → ¬ H.Adj u v →
        (u ∈ F4 ∧ v ∈ B1) ∨ (u ∈ B1 ∧ v ∈ F4) := by
      intro u v hu hv hne hna
      simp only [B, Finset.coe_union, Set.mem_union, Finset.mem_coe] at hu hv
      have hu40 : u ∈ F4 ∨ u ∈ F0 → u ∈ ((F4 ∪ F0 : Finset U) : Set U) := by
        intro h; simpa using h
      have hv40 : v ∈ F4 ∨ v ∈ F0 → v ∈ ((F4 ∪ F0 : Finset U) : Set U) := by
        intro h; simpa using h
      have hu01 : u ∈ F0 ∨ u ∈ B1 → u ∈ ((F0 ∪ B1 : Finset U) : Set U) := by
        intro h; simpa using h
      have hv01 : v ∈ F0 ∨ v ∈ B1 → v ∈ ((F0 ∪ B1 : Finset U) : Set U) := by
        intro h; simpa using h
      rcases hu with (hu4 | hu0) | hu1 <;> rcases hv with (hv4 | hv0) | hv1
      · exact (hna (h40_clique (hu40 (Or.inl hu4)) (hv40 (Or.inl hv4)) hne)).elim
      · exact (hna (h40_clique (hu40 (Or.inl hu4)) (hv40 (Or.inr hv0)) hne)).elim
      · exact Or.inl ⟨hu4, hv1⟩
      · exact (hna (h40_clique (hu40 (Or.inr hu0)) (hv40 (Or.inl hv4)) hne)).elim
      · exact (hna (h40_clique (hu40 (Or.inr hu0)) (hv40 (Or.inr hv0)) hne)).elim
      · exact (hna (h01_clique (hu01 (Or.inl hu0)) (hv01 (Or.inr hv1)) hne)).elim
      · exact Or.inr ⟨hu1, hv4⟩
      · exact (hna (h01_clique (hu01 (Or.inr hu1)) (hv01 (Or.inl hv0)) hne)).elim
      · exact (hna (h01_clique (hu01 (Or.inr hu1)) (hv01 (Or.inr hv1)) hne)).elim
    let walkAB : ∀ {a b : U}, a ∈ F4 → b ∈ B1 → H.Walk a b := fun {a b} ha hb ↦
      have ha4 : a ∈ Q 4 := by simpa [F4] using ha
      have h3_q : ι₃ b ∈ Q 3 := by simpa [F3] using hι₃_mem hb
      have h2_q : ι₂ a ∈ Q 2 := by simpa [F2] using hι₂_mem ha
      have hb1 : b ∈ Q 1 := by simpa [F1] using hB1_sub hb
      have e1 : H.Adj a (ι₃ b) := (hQ_comp 3 (ι₃ b) h3_q a ha4).symm
      have e2' : H.Adj (ι₃ b) (ι₂ a) := (hQ_comp 2 (ι₂ a) h2_q (ι₃ b) h3_q).symm
      have e3' : H.Adj (ι₂ a) b := (hQ_comp 1 b hb1 (ι₂ a) h2_q).symm
      Walk.cons e1 (Walk.cons e2' (Walk.cons e3' .nil))
    have hdisj2_B : Disjoint F2 B := by
      rw [Finset.disjoint_left]
      intro x hx2 hxB
      simp only [B, Finset.mem_union] at hxB
      rcases hxB with (hx4 | hx0) | hx1
      · exact Finset.disjoint_left.mp (hF_disj 2 4 (by decide)) hx2 hx4
      · exact Finset.disjoint_left.mp (hF_disj 2 0 (by decide)) hx2 hx0
      · exact Finset.disjoint_left.mp (hF_disj 2 1 (by decide)) hx2 (hB1_sub hx1)
    have hdisj3_B : Disjoint F3 B := by
      rw [Finset.disjoint_left]
      intro x hx3 hxB
      simp only [B, Finset.mem_union] at hxB
      rcases hxB with (hx4 | hx0) | hx1
      · exact Finset.disjoint_left.mp (hF_disj 3 4 (by decide)) hx3 hx4
      · exact Finset.disjoint_left.mp (hF_disj 3 0 (by decide)) hx3 hx0
      · exact Finset.disjoint_left.mp (hF_disj 3 1 (by decide)) hx3 (hB1_sub hx1)
    have hdisj32 : Disjoint F3 F2 := hF_disj 3 2 (by decide)
    have hwalkAB_path : ∀ {a b} (ha : a ∈ F4) (hb : b ∈ B1), (walkAB ha hb).IsPath := by
      intro a b ha hb
      apply Walk.IsPath.mk'
      simp only [walkAB, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true, not_or]
      have haB : a ∈ B := Finset.mem_union_left _ (Finset.mem_union_left _ ha)
      have hbB : b ∈ B := Finset.mem_union_right _ hb
      have h3 : ι₃ b ∈ F3 := hι₃_mem hb
      have h2 : ι₂ a ∈ F2 := hι₂_mem ha
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · intro h; exact Finset.disjoint_left.mp hdisj3_B h3 (h ▸ haB)
      · intro h; exact Finset.disjoint_left.mp hdisj2_B h2 (h ▸ haB)
      · intro h; exact Finset.disjoint_left.mp hdisj4B1 ha (h ▸ hb)
      · intro h; exact Finset.disjoint_left.mp hdisj32 h3 (h ▸ h2)
      · intro h; exact Finset.disjoint_left.mp hdisj3_B h3 (h.symm ▸ hbB)
      · intro h; exact Finset.disjoint_left.mp hdisj2_B h2 (h.symm ▸ hbB)
    let Qmiss : ∀ ⦃u v : U⦄, u ∈ (B : Set U) → v ∈ (B : Set U) → u ≠ v → ¬ H.Adj u v →
        H.Walk u v := fun u v hu hv hne hna ↦
      if h41 : u ∈ F4 ∧ v ∈ B1 then walkAB h41.1 h41.2
      else
        have h14 : u ∈ B1 ∧ v ∈ F4 := (hmiss hu hv hne hna).resolve_left h41
        (walkAB h14.2 h14.1).reverse
    suffices hOn : H.HasStrongTotallyOddCliqueImmersionOn (B : Set U) by
      rw [show (Fintype.card U + 1) / 2 = B.card from hB_card.symm]
      exact hOn.hasStrongTotallyOddCliqueImmersion_card
    refine hasStrongTotallyOddCliqueImmersionOn_of_missing_edges_unsymmetrized Qmiss ?_ ?_ ?_ ?_
    · intro u v hu hv hne hna
      dsimp only [Qmiss]
      split_ifs with h41
      · exact hwalkAB_path h41.1 h41.2
      · have h14 : u ∈ B1 ∧ v ∈ F4 := (hmiss hu hv hne hna).resolve_left h41
        exact (hwalkAB_path h14.2 h14.1).reverse
    · intro u v hu hv hne hna x hx hsupp
      dsimp only [Qmiss] at hsupp
      split_ifs at hsupp with h41
      · simp only [walkAB, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hsupp
        rcases hsupp with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact (Finset.disjoint_left.mp hdisj3_B (hι₃_mem h41.2) hx).elim
        · exact (Finset.disjoint_left.mp hdisj2_B (hι₂_mem h41.1) hx).elim
        · exact Or.inr rfl
      · have h14 : u ∈ B1 ∧ v ∈ F4 := (hmiss hu hv hne hna).resolve_left h41
        rw [Walk.support_reverse, List.mem_reverse] at hsupp
        simp only [walkAB, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hsupp
        rcases hsupp with rfl | rfl | rfl | rfl
        · exact Or.inr rfl
        · exact (Finset.disjoint_left.mp hdisj3_B (hι₃_mem h14.1) hx).elim
        · exact (Finset.disjoint_left.mp hdisj2_B (hι₂_mem h14.2) hx).elim
        · exact Or.inl rfl
    · intro u v hu hv hne hna
      dsimp only [Qmiss]
      split_ifs
      · exact ⟨1, rfl⟩
      · rw [Walk.length_reverse]; exact ⟨1, rfl⟩
    · intro u₁ v₁ u₂ v₂ hu₁ hv₁ hne₁ hna₁ hu₂ hv₂ hne₂ hna₂ hne e he₁ he₂
      have hedge : ∀ {u v : U} (hu : u ∈ (B : Set U)) (hv : v ∈ (B : Set U)) (hne : u ≠ v)
          (hna : ¬ H.Adj u v) {e : Sym2 U}, e ∈ (Qmiss hu hv hne hna).edges →
          ∃ (a b : U), a ∈ F4 ∧ b ∈ B1 ∧ s(u, v) = s(a, b) ∧
            (e = s(a, ι₃ b) ∨ e = s(ι₃ b, ι₂ a) ∨ e = s(ι₂ a, b)) := by
        intro u v hu hv hne' hna' e' he'
        dsimp only [Qmiss] at he'
        split_ifs at he' with h41
        · refine ⟨u, v, h41.1, h41.2, rfl, ?_⟩
          simpa [walkAB] using he'
        · rw [Walk.edges_reverse, List.mem_reverse] at he'
          refine ⟨v, u, (hmiss hu hv hne' hna').resolve_left h41 |>.2,
            (hmiss hu hv hne' hna').resolve_left h41 |>.1, Sym2.eq_swap, ?_⟩
          simpa [walkAB] using he'
      obtain ⟨a₁, b₁, ha₁, hb₁, hs₁, hcase₁⟩ := hedge hu₁ hv₁ hne₁ hna₁ he₁
      obtain ⟨a₂, b₂, ha₂, hb₂, hs₂, hcase₂⟩ := hedge hu₂ hv₂ hne₂ hna₂ he₂
      have hmem_F4 : ∀ {x}, x ∈ F4 → x ∉ F3 ∧ x ∉ F2 ∧ x ∉ B1 := fun {x} hx ↦
        ⟨Finset.disjoint_left.mp (hF_disj 4 3 (by decide)) hx,
          Finset.disjoint_left.mp (hF_disj 4 2 (by decide)) hx,
          Finset.disjoint_left.mp hdisj4B1 hx⟩
      have hmem_F3 : ∀ {x}, x ∈ F3 → x ∉ F4 ∧ x ∉ F2 ∧ x ∉ B1 := fun {x} hx ↦
        ⟨Finset.disjoint_left.mp (hF_disj 3 4 (by decide)) hx,
          Finset.disjoint_left.mp hdisj32 hx,
          Finset.disjoint_left.mp (hF_disj 3 1 (by decide)) hx ∘ (fun h ↦ hB1_sub h)⟩
      have hmem_F2 : ∀ {x}, x ∈ F2 → x ∉ F4 ∧ x ∉ F3 ∧ x ∉ B1 := fun {x} hx ↦
        ⟨Finset.disjoint_left.mp (hF_disj 2 4 (by decide)) hx,
          Finset.disjoint_left.mp (hF_disj 2 3 (by decide)) hx,
          Finset.disjoint_left.mp (hF_disj 2 1 (by decide)) hx ∘ (fun h ↦ hB1_sub h)⟩
      have hmem_B1 : ∀ {x}, x ∈ B1 → x ∉ F4 ∧ x ∉ F3 ∧ x ∉ F2 := fun {x} hx ↦
        ⟨Finset.disjoint_left.mp hdisj4B1.symm hx,
          Finset.disjoint_left.mp (hF_disj 1 3 (by decide)) (hB1_sub hx),
          Finset.disjoint_left.mp (hF_disj 1 2 (by decide)) (hB1_sub hx)⟩
      have hsame : a₁ = a₂ ∧ b₁ = b₂ := by
        rcases hcase₁ with rfl | rfl | rfl <;> rcases hcase₂ with hEq | hEq | hEq
        · rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨rfl, h3⟩ | ⟨h3, _⟩
          · exact ⟨rfl, hι₃_inj hb₁ hb₂ h3⟩
          · exact ((hmem_F4 ha₁).1 (h3 ▸ hι₃_mem hb₂)).elim
        · rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨h3, _⟩ | ⟨h2, _⟩
          · exact ((hmem_F4 ha₁).1 (h3 ▸ hι₃_mem hb₂)).elim
          · exact ((hmem_F4 ha₁).2.1 (h2 ▸ hι₂_mem ha₂)).elim
        · rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨h2, _⟩ | ⟨hb, _⟩
          · exact ((hmem_F4 ha₁).2.1 (h2 ▸ hι₂_mem ha₂)).elim
          · exact ((hmem_F4 ha₁).2.2 (hb ▸ hb₂)).elim
        · rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨h4, _⟩ | ⟨_, h4⟩
          · exact ((hmem_F3 (hι₃_mem hb₁)).1 (h4 ▸ ha₂)).elim
          · exact ((hmem_F2 (hι₂_mem ha₁)).1 (h4 ▸ ha₂)).elim
        · rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨h3, h2⟩ | ⟨h2, _⟩
          · exact ⟨hι₂_inj ha₁ ha₂ h2, hι₃_inj hb₁ hb₂ h3⟩
          · exact ((hmem_F3 (hι₃_mem hb₁)).2.1 (h2 ▸ hι₂_mem ha₂)).elim
        · rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨h3, _⟩ | ⟨h3, _⟩
          · exact ((hmem_F3 (hι₃_mem hb₁)).2.1 (h3 ▸ hι₂_mem ha₂)).elim
          · exact ((hmem_F3 (hι₃_mem hb₁)).2.2 (h3 ▸ hb₂)).elim
        · rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨h2, _⟩ | ⟨_, h4⟩
          · exact ((hmem_F2 (hι₂_mem ha₁)).1 (h2 ▸ ha₂)).elim
          · exact ((hmem_B1 hb₁).1 (h4 ▸ ha₂)).elim
        · rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨h2, _⟩ | ⟨_, h3⟩
          · exact ((hmem_F2 (hι₂_mem ha₁)).2.1 (h2 ▸ hι₃_mem hb₂)).elim
          · exact ((hmem_B1 hb₁).2.1 (h3 ▸ hι₃_mem hb₂)).elim
        · rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨h2, hb⟩ | ⟨hb, _⟩
          · exact ⟨hι₂_inj ha₁ ha₂ h2, hb⟩
          · exact ((hmem_F2 (hι₂_mem ha₁)).2.2 (hb ▸ hb₂)).elim
      exact hne (hs₁.trans (hs₂ ▸ congrArg₂ (fun x y ↦ s(x, y)) hsame.1 hsame.2))

/-- **Quiroz's Theorem (2021)**: every finite simple graph `G` with `G.indepNum ≤ 2` and no induced
`4`-cycle contains a strong totally odd `K_{⌈|V|/2⌉}`-immersion. -/
theorem hasStrongTotallyOddCliqueImmersion_of_indepNum_le_two_of_not_hasInducedCycle_four
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hα : G.indepNum ≤ 2) (hC4 : ¬ G.HasInducedCycle 4) :
    G.HasStrongTotallyOddCliqueImmersion ((Fintype.card V + 1) / 2) := by
  classical
  rcases colorable_two_compl_or_exists_isC5BlowupJoinPartition hα hC4 with
    hcol | ⟨Z, W, hZW⟩
  · exact HasStrongTotallyOddCliqueImmersion.of_le_cliqueNum
      (half_card_add_one_le_cliqueNum_of_colorable_two_compl hcol)
  · let ZF := Z.toFinset
    let UF := (Zᶜ : Set V).toFinset
    have hdisjF : Disjoint ZF UF := Set.disjoint_toFinset.mpr disjoint_compl_right
    have hunivF : ZF ∪ UF = Finset.univ := by
      ext v; simp [ZF, UF]
    have hcard_sum : ZF.card + UF.card = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hdisjF, hunivF, Finset.card_univ]
    have hZ_card : Nat.card Z = ZF.card := by
      rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset ZF]
      simp [ZF]
    have hU_card : Fintype.card (Zᶜ : Set V) = UF.card := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← Set.ncard_coe_finset UF]
      simp [UF]
    have hZ_imm : (G.induce Z).HasStrongTotallyOddCliqueImmersion ZF.card := by
      refine HasStrongTotallyOddCliqueImmersion.of_le_cliqueNum ?_
      rw [G.induce_eq_top.mpr hZW.isClique_universal, cliqueNum_top, hZ_card]
    let P : Fin 5 → Set (Zᶜ : Set V) := fun i ↦ {x : (Zᶜ : Set V) | x.val ∈ W i}
    have hP_disj : Pairwise (fun i j ↦ Disjoint (P i) (P j)) := fun i j hij ↦ by
      dsimp only
      rw [Set.disjoint_left]
      intro x hxi hxj
      exact Set.disjoint_left.mp (hZW.pairwise_disjoint hij) hxi hxj
    have hP_univ : (⋃ i, P i) = Set.univ := by
      ext ⟨x, hx⟩
      simp only [P, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [← hZW.iUnion_eq_compl] at hx
      simpa using hx
    have hP_clique : ∀ i : Fin 5, (G.induce Zᶜ).IsClique (P i) := fun i x hx y hy hne ↦
      hZW.isClique_part i hx hy (Subtype.coe_ne_coe.mpr hne)
    have hP_comp : ∀ i : Fin 5, ∀ x ∈ P i, ∀ y ∈ P (i + 1), (G.induce Zᶜ).Adj x y :=
      fun i x hx y hy ↦ hZW.adj_add_one hx hy
    have hU_imm : (G.induce Zᶜ).HasStrongTotallyOddCliqueImmersion ((UF.card + 1) / 2) := by
      simpa [hU_card] using
        hasStrongTotallyOddCliqueImmersion_of_c5Blowup hP_disj hP_univ hP_clique hP_comp
    have hjoin := hasStrongTotallyOddCliqueImmersion_add_of_isCompleteBetween
      disjoint_compl_right (fun _ hz _ hv ↦ hZW.adj_of_mem_universal hz hv) hZ_imm hU_imm
    exact hjoin.anti_le (by omega)

/-- Every finite simple graph `G` with `G.indepNum ≤ 2` and no induced `4`-cycle contains a
strong `K_{⌈|V|/2⌉}`-immersion. -/
theorem hasStrongCliqueImmersion_of_indepNum_le_two_of_not_hasInducedCycle_four
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hα : G.indepNum ≤ 2) (hC4 : ¬ G.HasInducedCycle 4) :
    G.HasStrongCliqueImmersion ((Fintype.card V + 1) / 2) :=
  (hasStrongTotallyOddCliqueImmersion_of_indepNum_le_two_of_not_hasInducedCycle_four
    hα hC4).hasStrongCliqueImmersion

/-- Every finite simple graph `G` with `G.indepNum ≤ 2` and no induced `4`-cycle contains a
weak `K_{⌈|V|/2⌉}`-immersion. -/
theorem hasCliqueImmersion_of_indepNum_le_two_of_not_hasInducedCycle_four
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hα : G.indepNum ≤ 2) (hC4 : ¬ G.HasInducedCycle 4) :
    G.HasCliqueImmersion ((Fintype.card V + 1) / 2) :=
  (hasStrongTotallyOddCliqueImmersion_of_indepNum_le_two_of_not_hasInducedCycle_four
    hα hC4).hasCliqueImmersion

/-- `Nat.card` form of Quiroz's theorem for strong totally odd clique immersions over `[Finite V]`.
-/
theorem hasStrongTotallyOddCliqueImmersion_natCard_of_indepNum_le_two_of_not_hasInducedCycle_four
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (hα : G.indepNum ≤ 2) (hC4 : ¬ G.HasInducedCycle 4) :
    G.HasStrongTotallyOddCliqueImmersion ((Nat.card V + 1) / 2) := by
  cases nonempty_fintype V
  rw [Nat.card_eq_fintype_card]
  exact hasStrongTotallyOddCliqueImmersion_of_indepNum_le_two_of_not_hasInducedCycle_four hα hC4

/-- `Nat.card` form of Quiroz's theorem for strong clique immersions over `[Finite V]`. -/
theorem hasStrongCliqueImmersion_natCard_of_indepNum_le_two_of_not_hasInducedCycle_four
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (hα : G.indepNum ≤ 2) (hC4 : ¬ G.HasInducedCycle 4) :
    G.HasStrongCliqueImmersion ((Nat.card V + 1) / 2) :=
  (hasStrongTotallyOddCliqueImmersion_natCard_of_indepNum_le_two_of_not_hasInducedCycle_four
    hα hC4).hasStrongCliqueImmersion

/-- `Nat.card` form of Quiroz's theorem for weak clique immersions over `[Finite V]`. -/
theorem hasCliqueImmersion_natCard_of_indepNum_le_two_of_not_hasInducedCycle_four
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (hα : G.indepNum ≤ 2) (hC4 : ¬ G.HasInducedCycle 4) :
    G.HasCliqueImmersion ((Nat.card V + 1) / 2) :=
  (hasStrongTotallyOddCliqueImmersion_natCard_of_indepNum_le_two_of_not_hasInducedCycle_four
    hα hC4).hasCliqueImmersion

end QuirozTheorem

/-! ### 5. Examples and Sharpness of Hypotheses -/

section Witnesses

/-- `cycleGraph 5` admits a universal-join `C₅`-blow-up partition with empty universal clique
`Z = ∅`. -/
theorem isC5BlowupJoinPartition_cycleGraph_five :
    (cycleGraph 5).IsC5BlowupJoinPartition ∅ (fun i : Fin 5 ↦ {i}) := by
  refine ⟨Set.empty_disjoint _, fun i j hij ↦ by simp [hij], ?_, isClique_empty,
    fun i ↦ isClique_singleton i, fun _ hz ↦ (Set.notMem_empty _ hz).elim, ?_,
    fun i ↦ Set.singleton_nonempty i⟩
  · ext x; simp
  · intro i x hx y hy
    rw [Set.mem_singleton_iff] at hx hy
    subst hx hy
    rw [cycleGraph_adj]
    right; simp

/-- `cycleGraph 5` has independence number at most `2`. -/
theorem indepNum_le_two_cycleGraph_five : (cycleGraph 5).indepNum ≤ 2 := by
  have hcf : (cycleGraph 5).CliqueFree 3 :=
    (cliqueFree_three_iff_not_hasInducedCycle_three (cycleGraph 5)).mpr
      (by rw [hasInducedCycle_three_cycleGraph_iff]; decide)
  have hcf_c : (cycleGraph 5)ᶜ.CliqueFree 3 :=
    hcf.comap cycleGraphFiveIsoCompl.symm.isContained
  rw [← cliqueNum_compl]
  by_contra hgt
  have h3 : 3 ≤ (cycleGraph 5)ᶜ.cliqueNum := by omega
  obtain ⟨s, hs⟩ := (cycleGraph 5)ᶜ.exists_isNClique_cliqueNum
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (h3.trans hs.card_eq.ge)
  exact hcf_c t ⟨hs.isClique.subset hts, ht⟩

/-- `cycleGraph 5` contains no induced `4`-cycle. -/
theorem not_hasInducedCycle_four_cycleGraph_five : ¬ (cycleGraph 5).HasInducedCycle 4 := by
  rintro ⟨f⟩
  exact isEmpty_cycleGraph_four_embedding_cycleGraph_five.false f

/-- `(cycleGraph 5)ᶜ` is not `2`-colorable, placing `C₅` strictly in the `C₅`-blow-up branch of
Wagon's dichotomy. -/
theorem not_colorable_two_compl_cycleGraph_five : ¬ (cycleGraph 5)ᶜ.Colorable 2 := by
  intro ⟨c⟩
  exact not_isBipartite_cycleGraph_odd 1 ⟨c.comp cycleGraphFiveIsoCompl.toHom⟩

/-- Applying Quiroz's theorem to `cycleGraph 5` yields a strong totally odd `K₃`-immersion. -/
theorem hasStrongTotallyOddCliqueImmersion_cycleGraph_five_three :
    (cycleGraph 5).HasStrongTotallyOddCliqueImmersion 3 := by
  simpa using hasStrongTotallyOddCliqueImmersion_of_indepNum_le_two_of_not_hasInducedCycle_four
    indepNum_le_two_cycleGraph_five not_hasInducedCycle_four_cycleGraph_five

/-- `wheelGraph 5` admits a universal-join `C₅`-blow-up partition with nonempty universal
clique `Z = {none}` and rim singletons `W i = {some i}`. -/
theorem isC5BlowupJoinPartition_wheelGraph_five :
    (wheelGraph 5).IsC5BlowupJoinPartition {none} (fun i ↦ {some i}) := by
  refine ⟨?_, fun i j hij ↦ by simp [hij], ?_, isClique_singleton _, fun i ↦ isClique_singleton _,
    ?_, ?_, fun i ↦ Set.singleton_nonempty _⟩
  · rw [Set.disjoint_left]
    rintro _ rfl ⟨_, ⟨i, rfl⟩, hx⟩
    simp at hx
  · ext (x | i) <;> simp
  · rintro _ rfl (v | j) hv
    · exact (hv rfl).elim
    · simp
  · intro i x hx y hy
    rw [Set.mem_singleton_iff] at hx hy
    subst hx hy
    simp [cycleGraph_adj]

/-- `wheelGraph 5` satisfies `indepNum ≤ 2` and `¬ HasInducedCycle 4`, and therefore admits
a strong totally odd `K₃`-immersion via Quiroz's theorem. -/
theorem wheelGraph_five_quiroz_witness :
    (wheelGraph 5).indepNum ≤ 2 ∧
      ¬ (wheelGraph 5).HasInducedCycle 4 ∧
      (wheelGraph 5).HasStrongTotallyOddCliqueImmersion 3 := by
  have hind : (wheelGraph 5).indepNum ≤ 2 := by
    by_contra hgt
    have h3 : 3 ≤ (wheelGraph 5).indepNum := by omega
    obtain ⟨s, hs⟩ := (wheelGraph 5).exists_isNIndepSet_indepNum
    obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (h3.trans hs.card_eq.ge)
    have ht_ind : (wheelGraph 5).IsIndepSet (t : Set (Option (Fin 5))) :=
      fun _ hx _ hy hne ↦ hs.isIndepSet (hts hx) (hts hy) hne
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp ht
    have hna_xy : ¬ (wheelGraph 5).Adj x y := ht_ind (by simp) (by simp) hxy
    have hna_xz : ¬ (wheelGraph 5).Adj x z := ht_ind (by simp) (by simp) hxz
    have hna_yz : ¬ (wheelGraph 5).Adj y z := ht_ind (by simp) (by simp) hyz
    rcases x with _ | a <;> rcases y with _ | b <;> rcases z with _ | c
    · exact hxy rfl
    · exact hxy rfl
    · exact hxz rfl
    · exact hna_xy (wheelGraph_adj_none_some 5 b)
    · exact hyz rfl
    · exact hna_xy (wheelGraph_adj_some_none 5 a)
    · exact hna_xz (wheelGraph_adj_some_none 5 a)
    · have h5 : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
          ¬ (cycleGraph 5).Adj a b → ¬ (cycleGraph 5).Adj a c →
          ¬ (cycleGraph 5).Adj b c → False := by
        intro a b c hab hac hbc h1 h2 h3
        rw [cycleGraph_adj] at h1 h2 h3
        revert a b c hab hac hbc h1 h2 h3
        decide
      exact h5 a b c (fun h ↦ hxy (congrArg some h)) (fun h ↦ hxz (congrArg some h))
        (fun h ↦ hyz (congrArg some h)) hna_xy hna_xz hna_yz
  have hC4 : ¬ (wheelGraph 5).HasInducedCycle 4 := by
    rintro ⟨f⟩
    have hsome : ∀ k : Fin 4, ∃ i : Fin 5, f k = some i := fun k ↦ by
      cases hk : f k with
      | some i => exact ⟨i, rfl⟩
      | none =>
        have hdiag : ¬ (cycleGraph 4).Adj k (k + 2) := by
          rw [cycleGraph_adj]
          fin_cases k <;> decide
        have hne : k ≠ k + 2 := by fin_cases k <;> decide
        cases hk2 : f (k + 2) with
        | none => exact absurd (f.injective (hk.trans hk2.symm)) hne
        | some j =>
          have hadj : (wheelGraph 5).Adj (f k) (f (k + 2)) := by
            rw [hk, hk2]; exact wheelGraph_adj_none_some 5 j
          exact False.elim (hdiag (f.map_adj_iff.mp hadj))
    let toFin5 : Fin 4 → Fin 5 := fun k ↦ (hsome k).choose
    have hspec : ∀ k : Fin 4, f k = some (toFin5 k) := fun k ↦ (hsome k).choose_spec
    have g : cycleGraph 4 ↪g cycleGraph 5 :=
      { toFun := toFin5
        inj' := fun a b hab ↦ f.injective (by rw [hspec a, hspec b, hab])
        map_rel_iff' := fun {a b} ↦ by
          calc (cycleGraph 5).Adj (toFin5 a) (toFin5 b)
              ↔ (wheelGraph 5).Adj (some (toFin5 a)) (some (toFin5 b)) := Iff.rfl
            _ ↔ (wheelGraph 5).Adj (f a) (f b) := by rw [← hspec a, ← hspec b]
            _ ↔ (cycleGraph 4).Adj a b := f.map_adj_iff }
    exact isEmpty_cycleGraph_four_embedding_cycleGraph_five.false g
  refine ⟨hind, hC4, ?_⟩
  simpa using hasStrongTotallyOddCliqueImmersion_of_indepNum_le_two_of_not_hasInducedCycle_four
    hind hC4

/-- Sharpness of `hα : G.indepNum ≤ 2`: the edgeless graph `⊥` on `Fin 5` has no induced
`4`-cycle yet fails `hα` and fails `HasCliqueImmersion 3`. -/
theorem bot_fin5_indepNum_sharpness :
    ¬ (⊥ : SimpleGraph (Fin 5)).HasInducedCycle 4 ∧
      ¬ (⊥ : SimpleGraph (Fin 5)).indepNum ≤ 2 ∧
      ¬ (⊥ : SimpleGraph (Fin 5)).HasCliqueImmersion 3 := by
  refine ⟨not_hasInducedCycle_bot_of_two_le (by omega), ?_, ?_⟩
  · have hind : (⊥ : SimpleGraph (Fin 5)).IsIndepSet (Finset.univ : Finset (Fin 5)) := by
      intro _ _ _ _ _; exact id
    have h5 : 5 ≤ (⊥ : SimpleGraph (Fin 5)).indepNum := by
      simpa using hind.card_le_indepNum
    omega
  · rintro ⟨f, hf⟩
    have hne : f 0 ≠ f 1 := hf.injective.ne (by decide)
    have h01 : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
    obtain ⟨_, P, _⟩ := hf
    have heq_of_bot : ∀ {u v : Fin 5}, (⊥ : SimpleGraph (Fin 5)).Walk u v → u = v :=
      fun {u v} w ↦ by
        cases w with
        | nil => rfl
        | cons h _ => exact False.elim h
    exact hne (heq_of_bot (P h01))

/-- Sharpness of `¬ G.HasInducedCycle 4`: `cycleGraph 4` satisfies `indepNum = 2` and
`HasInducedCycle 4`, admits no universal-join `C₅`-blow-up partition, and has no totally odd
`K₃`-immersion (despite admitting a strong `K₃`-immersion). -/
theorem cycleGraph_four_c4_sharpness :
    (cycleGraph 4).indepNum = 2 ∧
      (cycleGraph 4).HasInducedCycle 4 ∧
      (¬ ∃ (Z : Set (Fin 4)) (W : Fin 5 → Set (Fin 4)),
        (cycleGraph 4).IsC5BlowupJoinPartition Z W) ∧
      ¬ (cycleGraph 4).HasTotallyOddCliqueImmersion 3 ∧
      (cycleGraph 4).HasStrongCliqueImmersion 3 := by
  refine ⟨?_, HasInducedCycle.self 4, ?_, not_hasTotallyOddCliqueImmersion_cycleGraph4_three,
    hasStrongCliqueImmersion_cycleGraph4_three⟩
  · apply le_antisymm
    · rw [indepNum]
      refine csSup_le ⟨0, ∅, by simp [isNIndepSet_iff]⟩ ?_
      rintro n ⟨s, hs⟩
      by_contra hgt
      have h3 : 3 ≤ s.card := by have := hs.card_eq; omega
      have h01 : ¬ ((0 : Fin 4) ∈ s ∧ (1 : Fin 4) ∈ s) := fun ⟨h0, h1⟩ ↦
        hs.isIndepSet h0 h1 (by decide) (by rw [cycleGraph_adj]; decide)
      have h23 : ¬ ((2 : Fin 4) ∈ s ∧ (3 : Fin 4) ∈ s) := fun ⟨h2, h3'⟩ ↦
        hs.isIndepSet h2 h3' (by decide) (by rw [cycleGraph_adj]; decide)
      have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
      have hsum : s.card = ∑ x ∈ ({0, 1, 2, 3} : Finset (Fin 4)), if x ∈ s then 1 else 0 := by
        rw [← huniv]; simp
      simp only [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4))),
        Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
        Finset.sum_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
        Finset.sum_singleton] at hsum
      by_cases h0 : (0 : Fin 4) ∈ s <;> by_cases h1 : (1 : Fin 4) ∈ s <;>
        by_cases h2 : (2 : Fin 4) ∈ s <;> by_cases h3' : (3 : Fin 4) ∈ s <;> simp_all
    · have hind :
          (cycleGraph 4).IsIndepSet (({(0 : Fin 4), 2} : Finset (Fin 4)) : Set (Fin 4)) := by
        intro a ha b hb hab hadj
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact hab rfl
        · rw [cycleGraph_adj] at hadj; exact absurd hadj (by decide)
        · rw [cycleGraph_adj] at hadj; exact absurd hadj (by decide)
        · exact hab rfl
      simpa [Finset.card_pair (by decide : (0 : Fin 4) ≠ 2)] using hind.card_le_indepNum
  · rintro ⟨Z, W, hZW⟩
    have h5 := hZW.five_le_card
    simp at h5

end Witnesses

end SimpleGraph
