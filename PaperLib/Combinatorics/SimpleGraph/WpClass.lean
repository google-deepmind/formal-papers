module

public import PaperLib.Combinatorics.SimpleGraph.WellCoveredLocalization

/-!
# The $\mathbf{W}_p$ Graph Hierarchy and Deletion Characterizations

This module defines the $\mathbf{W}_p$ graph hierarchy introduced by Staples (1975, 1979) on
canonical Mathlib `SimpleGraph` carriers and establishes its deletion and order properties:

1. **The $\mathbf{W}_p$ predicate (`SimpleGraph.IsWpGraph`)**:
   - A finite simple graph `G` belongs to $\mathbf{W}_p$ ($p \ge 1$) if $|V(G)| \ge p$ and every
     tuple $(A_1, \ldots, A_p)$ of pairwise disjoint independent sets extends to pairwise disjoint
     maximum independent sets $(S_1, \ldots, S_p)$ with $A_i \subseteq S_i$.
   - Monotonicity (`SimpleGraph.IsWpGraph.anti`), isomorphism invariance
     (`SimpleGraph.Iso.isWpGraph_iff`), equivalence with `IsWellCovered` at $p = 1$
     (`SimpleGraph.isWpGraph_one_iff_isWellCovered`), and complete-graph / path witnesses.
2. **Vertex-deletion characterizations and order bounds**:
   - Single-vertex deletion (`SimpleGraph.IsWpGraph.deleteVertex`,
     `SimpleGraph.isWpGraph_iff_forall_deleteVertex`) and $(p-1)$-subset deletion
     (`SimpleGraph.IsWpGraph.deleteVertices_isWellCovered_of_card`,
     `SimpleGraph.isWpGraph_iff_forall_deleteVertices_card`).
   - Order bound $p\,\alpha(G) \le |V(G)|$ (`SimpleGraph.IsWpGraph.mul_indepNum_le_card`) and
     absence of isolated vertices for $p \ge 2$ (`SimpleGraph.IsWpGraph.not_isIsolated`).

## Main declarations

* `SimpleGraph.IsWpGraph`, `SimpleGraph.isWpGraph_def`, `SimpleGraph.isWpGraph_iff`,
  `SimpleGraph.IsWpGraph.anti`, `SimpleGraph.Iso.isWpGraph_iff`,
  `SimpleGraph.isWpGraph_one_iff_isWellCovered`, `SimpleGraph.isWpGraph_completeGraph`,
  `SimpleGraph.not_isWpGraph_pathGraph_three`.
* `SimpleGraph.IsWpGraph.deleteVertex`, `SimpleGraph.isWpGraph_iff_forall_deleteVertex`,
  `SimpleGraph.IsWpGraph.deleteVertices_isWellCovered_of_card`,
  `SimpleGraph.isWpGraph_iff_forall_deleteVertices_card`,
  `SimpleGraph.IsWpGraph.mul_indepNum_le_card`, `SimpleGraph.IsWpGraph.not_isIsolated`.

## References

* Do Trong Hoang, Vadim E. Levit, Eugen Mandrescu, *Structural properties and characterizations
  of $\mathbf{W}_{p}$ class*, arXiv:2509.03847 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function

namespace SimpleGraph

/-! ### 1. Definition and Elementary Properties of $\mathbf{W}_p$ -/

section WpDefinition

variable {V W : Type*}

/-- A finite simple graph `G` belongs to the class $\mathbf{W}_p$ ($p \ge 1$) if $|V(G)| \ge p$
and every `p`-tuple of pairwise disjoint independent sets extends to `p` pairwise disjoint maximum
independent sets. -/
def IsWpGraph (G : SimpleGraph V) (p : ℕ) : Prop :=
  1 ≤ p ∧ p ≤ Nat.card V ∧
    ∀ A : Fin p → Finset V,
      (∀ i, G.IsIndepSet (A i : Set V)) →
      Pairwise (Function.onFun Disjoint A) →
      ∃ S : Fin p → Finset V,
        (∀ i, G.IsNIndepSet G.indepNum (S i)) ∧
        Pairwise (Function.onFun Disjoint S) ∧
        ∀ i, A i ⊆ S i

theorem isWpGraph_def (G : SimpleGraph V) (p : ℕ) :
    G.IsWpGraph p ↔
      1 ≤ p ∧ p ≤ Nat.card V ∧
        ∀ A : Fin p → Finset V,
          (∀ i, G.IsIndepSet (A i : Set V)) →
          Pairwise (Function.onFun Disjoint A) →
          ∃ S : Fin p → Finset V,
            (∀ i, G.IsNIndepSet G.indepNum (S i)) ∧
            Pairwise (Function.onFun Disjoint S) ∧
            ∀ i, A i ⊆ S i :=
  Iff.rfl

@[simp, grind =]
theorem isWpGraph_iff (G : SimpleGraph V) (p : ℕ) :
    G.IsWpGraph p ↔
      1 ≤ p ∧ p ≤ Nat.card V ∧
        ∀ A : Fin p → Finset V,
          (∀ i, G.IsIndepSet (A i : Set V)) →
          Pairwise (Function.onFun Disjoint A) →
          ∃ S : Fin p → Finset V,
            (∀ i, G.IsNIndepSet G.indepNum (S i)) ∧
            Pairwise (Function.onFun Disjoint S) ∧
            ∀ i, A i ⊆ S i :=
  Iff.rfl

lemma IsWpGraph.one_le {G : SimpleGraph V} {p : ℕ} (h : G.IsWpGraph p) : 1 ≤ p := h.1

lemma IsWpGraph.le_natCard {G : SimpleGraph V} {p : ℕ} (h : G.IsWpGraph p) : p ≤ Nat.card V := h.2.1

lemma IsWpGraph.nonempty {G : SimpleGraph V} {p : ℕ} (h : G.IsWpGraph p) : Nonempty V :=
  (Nat.card_pos_iff.mp (by have := h.1; have := h.2.1; omega)).1

/-- The descending chain $\mathbf{W}_p \subseteq \mathbf{W}_q$ for $1 \le q \le p$. -/
theorem IsWpGraph.anti {G : SimpleGraph V} {p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p)
    (hp : G.IsWpGraph p) : G.IsWpGraph q := by
  refine ⟨hq, hqp.trans hp.le_natCard, fun A hAind hAdisj ↦ ?_⟩
  let A' : Fin p → Finset V := fun i ↦ if h : i.val < q then A ⟨i.val, h⟩ else ∅
  have hA'ind : ∀ i, G.IsIndepSet (A' i : Set V) := by
    intro i
    dsimp only [A']
    split_ifs with h
    · exact hAind ⟨i.val, h⟩
    · simp
  have hA'disj : Pairwise (Disjoint on A') := by
    intro i j hij
    dsimp only [Function.onFun, A']
    split_ifs with hi hj1 hj2
    · exact hAdisj (fun h ↦ hij (Fin.ext (congrArg (Fin.val : Fin q → ℕ) h)))
    · exact Finset.disjoint_empty_right _
    · exact Finset.disjoint_empty_left _
    · exact Finset.disjoint_empty_left _
  obtain ⟨S', hS'max, hS'disj, hS'sub⟩ := hp.2.2 A' hA'ind hA'disj
  refine ⟨fun i ↦ S' (Fin.castLE hqp i), fun i ↦ hS'max _, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · exact hS'disj (fun h ↦ hij (Fin.castLE_injective hqp h))
  · have hsub := hS'sub (Fin.castLE hqp i)
    dsimp only [A', Fin.val_castLE] at hsub
    rwa [dite_eq_left i.isLt] at hsub

private lemma Iso.isWpGraph_imp {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {p : ℕ} (hG : G.IsWpGraph p) : H.IsWpGraph p := by
  classical
  refine ⟨hG.one_le, by rw [← Nat.card_congr e.toEquiv]; exact hG.le_natCard,
    fun A hAind hAdisj ↦ ?_⟩
  let A' : Fin p → Finset V := fun i ↦ (A i).map e.symm.toEquiv.toEmbedding
  have hA'ind : ∀ i, G.IsIndepSet (A' i : Set V) := by
    intro i a ha b hb hab
    rcases Finset.mem_map.mp (Finset.mem_coe.mp ha) with ⟨u, hu, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hb) with ⟨v, hv, rfl⟩
    simp only [Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv] at hab ⊢
    rw [e.symm.map_rel_iff]
    exact hAind i hu hv (fun h ↦ hab (congrArg e.symm h))
  have hA'disj : Pairwise (Disjoint on A') := by
    intro i j hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_map.mp hx1 with ⟨u, hu, rfl⟩
    rcases Finset.mem_map.mp hx2 with ⟨v, hv, huv⟩
    simp only [Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv] at huv
    have huv' : u = v := e.symm.injective huv.symm
    subst huv'
    exact Finset.disjoint_left.mp (hAdisj hij) hu hv
  obtain ⟨S', hS'max, hS'disj, hS'sub⟩ := hG.2.2 A' hA'ind hA'disj
  refine ⟨fun i ↦ (S' i).map e.toEquiv.toEmbedding, fun i ↦ ?_, fun i j hij ↦ ?_, fun i x hx ↦ ?_⟩
  · refine ⟨fun a ha b hb hab ↦ ?_, ?_⟩
    · rcases Finset.mem_map.mp (Finset.mem_coe.mp ha) with ⟨u, hu, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hb) with ⟨v, hv, rfl⟩
      simp only [Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv] at hab ⊢
      rw [e.map_rel_iff]
      exact (hS'max i).isIndepSet hu hv (fun h ↦ hab (congrArg e h))
    · rw [Finset.card_map, (hS'max i).card_eq, G.indepNum_congr e]
  · rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_map.mp hx1 with ⟨u, hu, rfl⟩
    rcases Finset.mem_map.mp hx2 with ⟨v, hv, huv⟩
    simp only [Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv] at huv
    have huv' : u = v := e.injective huv.symm
    subst huv'
    exact Finset.disjoint_left.mp (hS'disj hij) hu hv
  · have hx' : e.symm x ∈ A' i := Finset.mem_map.mpr ⟨x, hx, rfl⟩
    have hxS := hS'sub i hx'
    exact Finset.mem_map.mpr ⟨e.symm x, hxS, e.apply_symm_apply x⟩

/-- Membership in $\mathbf{W}_p$ is invariant under graph isomorphism. -/
theorem Iso.isWpGraph_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (p : ℕ) :
    G.IsWpGraph p ↔ H.IsWpGraph p :=
  ⟨e.isWpGraph_imp, e.symm.isWpGraph_imp⟩

/-- A nonempty finite graph belongs to $\mathbf{W}_1$ if and only if it is well-covered. -/
theorem isWpGraph_one_iff_isWellCovered [Finite V] [Nonempty V] (G : SimpleGraph V) :
    G.IsWpGraph 1 ↔ G.IsWellCovered := by
  have : Fintype V := Fintype.ofFinite V
  rw [isWpGraph_iff, isWellCovered_iff_forall_exists_isMaximumIndepSet]
  constructor
  · rintro ⟨-, -, h⟩ A hA
    obtain ⟨S, hSmax, -, hAS⟩ :=
      h (fun _ ↦ A) (fun _ ↦ hA) (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)
    refine ⟨S 0, ⟨(hSmax 0).isIndepSet, fun T hT ↦ ?_⟩, hAS 0⟩
    rw [(hSmax 0).card_eq]
    exact hT.card_le_indepNum
  · intro hwc
    refine ⟨le_rfl, @Nat.card_pos V _ _, fun A hA _ ↦ ?_⟩
    obtain ⟨S, hSmax, hAS⟩ := hwc (A 0) (hA 0)
    refine ⟨fun _ ↦ S, fun i ↦ ?_, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, fun i ↦ ?_⟩
    · rw [Fin.eq_zero i]
      exact ⟨hSmax.isIndepSet, maximumIndepSet_card_eq_indepNum S hSmax⟩
    · rw [Fin.eq_zero i]
      exact hAS

/-- Every finite complete graph on at least `p` vertices ($p \ge 1$) belongs to $\mathbf{W}_p$. -/
theorem isWpGraph_completeGraph [Finite V] {p : ℕ} (hp1 : 1 ≤ p) (hpV : p ≤ Nat.card V) :
    (completeGraph V).IsWpGraph p := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hne : Nonempty V := (Nat.card_pos_iff.mp (by omega)).1
  have hα : (completeGraph V).indepNum = 1 := by
    rw [← cliqueNum_compl, compl_top]
    exact cliqueNum_bot V
  refine ⟨hp1, hpV, fun A hAind hAdisj ↦ ?_⟩
  have hcard_le1 : ∀ i, (A i).card ≤ 1 := by
    intro i
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hab
    exact hAind i ha hb hab hab
  let used : Finset V := Finset.univ.biUnion A
  have hused_card : used.card ≤ p := by
    calc
      used.card ≤ ∑ i : Fin p, (A i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin p, 1 := Finset.sum_le_sum fun i _ ↦ hcard_le1 i
      _ = p := by simp
  let emptyIdx : Finset (Fin p) := Finset.univ.filter fun i ↦ A i = ∅
  have hempty_card : emptyIdx.card ≤ (Finset.univ \ used).card := by
    have hsplit : emptyIdx.card + (Finset.univ \ emptyIdx).card = p := by
      rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)]
      simp
    have hused_eq : used.card = (Finset.univ \ emptyIdx).card := by
      rw [Finset.card_biUnion (fun i _ j _ hij ↦ hAdisj hij)]
      have hsum : ∑ i : Fin p, (A i).card = ∑ i ∈ Finset.univ \ emptyIdx, 1 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ A i = ∅)]
        have h1 : ∑ i ∈ Finset.univ.filter (fun i ↦ A i = ∅), (A i).card = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
        have h2 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ A i = ∅), (A i).card =
            ∑ i ∈ Finset.univ \ emptyIdx, 1 := by
          have heq_f : Finset.univ.filter (fun i ↦ ¬ A i = ∅) = Finset.univ \ emptyIdx := by
            ext i; simp [emptyIdx]
          rw [heq_f]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hne_i : (A i).Nonempty := Finset.ne_empty_iff_nonempty.mp (by
            simpa [emptyIdx] using hi)
          have := hcard_le1 i
          have := hne_i.card_pos
          omega
        rw [h1, zero_add, h2]
      rw [hsum, Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      ← Nat.card_eq_fintype_card]
    omega
  obtain ⟨W₀, hW₀_sub, hW₀_card⟩ := Finset.exists_subset_card_eq hempty_card
  let eIdx : emptyIdx ≃ W₀ :=
    Fintype.equivOfCardEq (by simp [hW₀_card])
  let S : Fin p → Finset V := fun i ↦
    if h : A i = ∅ then {(eIdx ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩).val} else A i
  refine ⟨S, fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · dsimp only [S]
    split_ifs with h
    · exact ⟨by simp, by simp [hα]⟩
    · have hne_i : (A i).Nonempty := Finset.ne_empty_iff_nonempty.mp h
      have := hcard_le1 i
      have := hne_i.card_pos
      exact ⟨hAind i, by omega⟩
  · dsimp only [S]
    rw [Function.onFun]
    split_ifs with hi hj1 hj2
    · rw [Finset.disjoint_singleton]
      intro hval
      have heq := eIdx.injective (Subtype.ext hval)
      exact hij (congrArg Subtype.val heq)
    · rw [Finset.disjoint_singleton_left]
      intro hmem
      have hw := (eIdx ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩).property
      have hnot := (Finset.mem_sdiff.mp (hW₀_sub hw)).2
      exact hnot (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hmem⟩)
    · rw [Finset.disjoint_singleton_right]
      intro hmem
      have hw := (eIdx ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj2⟩⟩).property
      have hnot := (Finset.mem_sdiff.mp (hW₀_sub hw)).2
      exact hnot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hmem⟩)
    · exact hAdisj hij
  · intro x hx
    dsimp only [S]
    split_ifs with h
    · rw [h] at hx
      exact (Finset.notMem_empty x hx).elim
    · exact hx

/-- Negative witness: `P₃` does not belong to $\mathbf{W}_p$ for any $p \ge 1$. -/
theorem not_isWpGraph_pathGraph_three {p : ℕ} (hp : 1 ≤ p) : ¬ (pathGraph 3).IsWpGraph p := by
  intro h
  have h1 := (isWpGraph_one_iff_isWellCovered (pathGraph 3)).mp (h.anti le_rfl hp)
  exact not_isWellCovered_pathGraph_three h1

end WpDefinition

/-! ### 2. Deletion Characterizations, Order Bound, and Minimum Degree -/

section DeletionAndBounds

variable {V : Type*}

private lemma embedding_indepNum_le {U W : Type*} [Finite W] {G₁ : SimpleGraph U}
    {G₂ : SimpleGraph W} (f : G₁ ↪g G₂) : G₁.indepNum ≤ G₂.indepNum := by
  classical
  have : Finite U := Finite.of_injective f f.injective
  obtain ⟨s, hs⟩ := G₁.exists_isNIndepSet_indepNum
  have hind : G₂.IsIndepSet (s.map f.toEmbedding : Set W) := by
    intro _ hx _ hy hne hadj
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    exact hs.isIndepSet ha hb (ne_of_apply_ne f hne) (f.map_rel_iff.mp hadj)
  simpa [hs.card_eq] using hind.card_le_indepNum

/-- If $G \in \mathbf{W}_p$ ($p \ge 2$), then for every $v : V$, $G - v \in \mathbf{W}_{p-1}$ and
$\alpha(G - v) = \alpha(G)$. -/
theorem IsWpGraph.deleteVertex [Finite V] {G : SimpleGraph V} {p : ℕ} (hp : 2 ≤ p)
    (hG : G.IsWpGraph p) (v : V) :
    (G.deleteVertex v).IsWpGraph (p - 1) ∧ (G.deleteVertex v).indepNum = G.indepNum := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let embV : {x : V // x ≠ v} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hcard_del : Nat.card {x : V // x ≠ v} = Nat.card V - 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hfilt : (Finset.univ.filter fun x : V ↦ x ≠ v) = Finset.univ.erase v := by
      ext x; simp
    rw [Fintype.card_subtype, hfilt, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ]
  have hp1 : 1 ≤ p - 1 := by omega
  have hp1_card : p - 1 ≤ Nat.card {x : V // x ≠ v} := by
    have := hG.le_natCard
    omega
  have hind_le : (G.deleteVertex v).indepNum ≤ G.indepNum :=
    embedding_indepNum_le (⟨embV, Iff.rfl⟩ : G.deleteVertex v ↪g G)
  have hlift : ∀ A : Fin (p - 1) → Finset {x : V // x ≠ v},
      (∀ i, (G.deleteVertex v).IsIndepSet (A i : Set {x : V // x ≠ v})) →
      Pairwise (Disjoint on A) →
      ∃ S : Fin (p - 1) → Finset {x : V // x ≠ v},
        (∀ i, (G.deleteVertex v).IsNIndepSet G.indepNum (S i)) ∧
        Pairwise (Disjoint on S) ∧
        ∀ i, A i ⊆ S i := by
    intro A hAind hAdisj
    let A' : Fin p → Finset V := fun i ↦
      if h : i.val < p - 1 then (A ⟨i.val, h⟩).map embV else {v}
    have hA'ind : ∀ i, G.IsIndepSet (A' i : Set V) := by
      intro i
      dsimp only [A']
      split_ifs with h
      · intro a ha b hb hab
        rcases Finset.mem_map.mp (Finset.mem_coe.mp ha) with ⟨u, hu, rfl⟩
        rcases Finset.mem_map.mp (Finset.mem_coe.mp hb) with ⟨w, hw, rfl⟩
        exact hAind ⟨i.val, h⟩ hu hw (fun h' ↦ hab (congrArg Subtype.val h'))
      · simp
    have hA'disj : Pairwise (Disjoint on A') := by
      intro i j hij
      dsimp only [Function.onFun, A']
      split_ifs with hi hj1 hj2
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_map.mp hx1 with ⟨u, hu, rfl⟩
        rcases Finset.mem_map.mp hx2 with ⟨w, hw, hw_eq⟩
        have huw : u = w := Subtype.ext (hw_eq.symm : u.val = w.val)
        subst huw
        exact Finset.disjoint_left.mp
          (hAdisj (fun h : (⟨i.val, hi⟩ : Fin (p - 1)) = ⟨j.val, hj1⟩ ↦
            hij (Fin.ext (congrArg (Fin.val : Fin (p - 1) → ℕ) h)))) hu hw
      · rw [Finset.disjoint_singleton_right]
        simp only [Finset.mem_map, not_exists, not_and]
        intro u _ huv
        exact u.property huv
      · rw [Finset.disjoint_singleton_left]
        simp only [Finset.mem_map, not_exists, not_and]
        intro u _ huv
        exact u.property huv
      · exfalso
        apply hij
        apply Fin.ext
        omega
    obtain ⟨S', hS'max, hS'disj, hS'sub⟩ := hG.2.2 A' hA'ind hA'disj
    let lastIdx : Fin p := ⟨p - 1, by omega⟩
    have hv_in_last : v ∈ S' lastIdx := by
      have hsub := hS'sub lastIdx
      dsimp only [A', lastIdx] at hsub
      rw [dite_eq_right (fun h ↦ (lt_irrefl _ h).elim)] at hsub
      exact Finset.singleton_subset_iff.mp hsub
    have hv_not : ∀ i : Fin (p - 1), v ∉ S' ⟨i.val, by omega⟩ := by
      intro i hv_mem
      have hne : (⟨i.val, by omega⟩ : Fin p) ≠ lastIdx := by
        intro h
        have := congrArg Fin.val h
        dsimp only [lastIdx] at this
        omega
      exact Finset.disjoint_left.mp (hS'disj hne) hv_mem hv_in_last
    let S : Fin (p - 1) → Finset {x : V // x ≠ v} := fun i ↦
      (S' ⟨i.val, by omega⟩).subtype (fun x ↦ x ≠ v)
    refine ⟨S, fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · refine ⟨fun a ha b hb hab ↦ ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_subtype] at ha hb
        exact (hS'max ⟨i.val, by omega⟩).isIndepSet ha hb (fun h ↦ hab (Subtype.ext h))
      · dsimp only [S]
        rw [Finset.card_subtype, Finset.filter_true_of_mem, (hS'max ⟨i.val, by omega⟩).card_eq]
        intro x hx hxv
        exact hv_not i (hxv ▸ hx)
    · rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_subtype] at hx1 hx2
      exact Finset.disjoint_left.mp
        (hS'disj (fun h : (⟨i.val, by omega⟩ : Fin p) = ⟨j.val, by omega⟩ ↦
          hij (Fin.ext (congrArg (Fin.val : Fin p → ℕ) h)))) hx1 hx2
    · intro x hx
      rw [Finset.mem_subtype]
      have hx' : x.val ∈ A' ⟨i.val, by omega⟩ := by
        dsimp only [A']
        rw [dite_eq_left i.isLt]
        exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
      exact hS'sub ⟨i.val, by omega⟩ hx'
  obtain ⟨S₀, hS₀max, -, -⟩ :=
    hlift (fun _ ↦ ∅) (fun _ ↦ by simp) (fun _ _ _ ↦ Finset.disjoint_empty_left _)
  have hα_eq : (G.deleteVertex v).indepNum = G.indepNum := by
    refine le_antisymm hind_le ?_
    rw [← (hS₀max ⟨0, by omega⟩).card_eq]
    exact (hS₀max ⟨0, by omega⟩).isIndepSet.card_le_indepNum
  refine ⟨⟨hp1, hp1_card, fun A hAind hAdisj ↦ ?_⟩, hα_eq⟩
  obtain ⟨S, hSmax, hSdisj, hSsub⟩ := hlift A hAind hAdisj
  refine ⟨S, fun i ↦ ?_, hSdisj, hSsub⟩
  rw [hα_eq]
  exact hSmax i

private lemma natCard_compl_singleton [Finite V] (v : V) :
    Nat.card {x : V // x ≠ v} = Nat.card V - 1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hfilt : (Finset.univ.filter fun x : V ↦ x ≠ v) =
      Finset.univ.erase v := by ext x; simp
  rw [Fintype.card_subtype, hfilt, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ]

private lemma deleteVertices_isWellCovered_of_card_aux :
    ∀ (p : ℕ) {V : Type*} [Finite V] (G : SimpleGraph V),
      2 ≤ p → G.IsWpGraph p → ∀ A : Finset V, A.card = p - 1 →
        (G.deleteVertices (A : Set V)).IsWellCovered ∧
          (G.deleteVertices (A : Set V)).indepNum = G.indepNum := by
  classical
  intro p
  induction p with
  | zero => intro _ _ _ hp; omega
  | succ m ih =>
    intro V _ G hp hG A hAcard
    by_cases hm : m = 1
    · subst hm
      obtain ⟨v, hvA⟩ := Finset.card_eq_one.mp (by simpa using hAcard)
      subst hvA
      obtain ⟨hGv, hαv⟩ := hG.deleteVertex hp v
      let eSingle : G.deleteVertices (({v} : Finset V) : Set V) ≃g G.deleteVertex v :=
        { toFun := fun x ↦ ⟨x.val, by simpa using x.property⟩
          invFun := fun x ↦ ⟨x.val, by simpa using x.property⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl
          map_rel_iff' := Iff.rfl }
      have hcard_del : Nat.card {x : V // x ≠ v} = Nat.card V - 1 :=
        natCard_compl_singleton v
      have hne_v : Nonempty {x : V // x ≠ v} := by
        have := hG.le_natCard
        exact (Nat.card_pos_iff.mp (by omega)).1
      refine ⟨eSingle.isWellCovered_iff.mpr
        ((isWpGraph_one_iff_isWellCovered (G.deleteVertex v)).mp hGv), ?_⟩
      rw [(G.deleteVertices (({v} : Finset V) : Set V)).indepNum_congr eSingle, hαv]
    · have hm2 : 2 ≤ m := by omega
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hvA⟩ := hAne
      obtain ⟨hGv, hαv⟩ := hG.deleteVertex hp v
      let A' : Finset {x : V // x ≠ v} :=
        (A.erase v).subtype (fun x ↦ x ≠ v)
      have hA'card : A'.card = m - 1 := by
        rw [Finset.card_subtype, Finset.filter_true_of_mem, Finset.card_erase_of_mem hvA]
        · omega
        · intro x hx
          exact (Finset.mem_erase.mp hx).1
      obtain ⟨hwc', hα'⟩ := ih (G.deleteVertex v) hm2 hGv A' hA'card
      let eDel : (G.deleteVertex v).deleteVertices (A' : Set {x : V // x ≠ v}) ≃g
          G.deleteVertices (A : Set V) :=
        { toFun := fun x ↦ ⟨x.val.val, by
            have hx1 := x.val.property
            have hx2 := x.property
            simp only [Set.mem_compl_iff, Finset.mem_coe,
              Finset.mem_subtype, Finset.mem_erase, A'] at hx1 hx2 ⊢
            intro hmem
            by_cases hxv : x.val.val = v
            · exact hx1 hxv
            · exact hx2 ⟨hxv, hmem⟩⟩
          invFun := fun x ↦ ⟨⟨x.val, fun h ↦ x.property (h ▸ hvA)⟩, by
            have hx := x.property
            simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_subtype,
              Finset.mem_erase, A'] at hx ⊢
            exact fun h ↦ hx h.2⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl
          map_rel_iff' := Iff.rfl }
      refine ⟨eDel.isWellCovered_iff.mp hwc', ?_⟩
      rw [← ((G.deleteVertex v).deleteVertices
        (A' : Set {x : V // x ≠ v})).indepNum_congr eDel, hα', hαv]

/-- Every $(p - 1)$-vertex deletion $G - A$ of a graph $G \in \mathbf{W}_p$ ($p \ge 2$) is
well-covered with $\alpha(G - A) = \alpha(G)$. -/
theorem IsWpGraph.deleteVertices_isWellCovered_of_card [Finite V] {G : SimpleGraph V} {p : ℕ}
    (hp : 2 ≤ p) (hG : G.IsWpGraph p) (A : Finset V) (hAcard : A.card = p - 1) :
    (G.deleteVertices (A : Set V)).IsWellCovered ∧
      (G.deleteVertices (A : Set V)).indepNum = G.indepNum :=
  deleteVertices_isWellCovered_of_card_aux p G hp hG A hAcard

private lemma not_isIsolated_of_indepNum_deleteVertex_eq [Finite V] {G : SimpleGraph V} {v : V}
    (hαv : (G.deleteVertex v).indepNum = G.indepNum) : ¬ G.IsIsolated v := by
  classical
  intro hiso
  obtain ⟨N, hN⟩ := (G.deleteVertex v).maximumIndepSet_exists
  let emb : {x : V // x ≠ v} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hv_not : v ∉ N.map emb := by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and, emb]
    intro u _ huv
    exact u.property huv
  have hins : G.IsIndepSet ((insert v (N.map emb) : Finset V) : Set V) := by
    intro a ha b hb hab
    rw [Finset.coe_insert] at ha hb
    simp only [Finset.coe_map, Function.Embedding.coeFn_mk, emb] at ha hb
    rcases ha with rfl | ⟨u, hu, rfl⟩ <;> rcases hb with rfl | ⟨w, hw, rfl⟩
    · exact (hab rfl).elim
    · exact fun h ↦ hiso w.val h
    · exact fun h ↦ hiso u.val h.symm
    · exact hN.isIndepSet hu hw (fun h ↦ hab (congrArg Subtype.val h))
  have hle := hins.card_le_indepNum
  rw [Finset.card_insert_of_notMem hv_not, Finset.card_map,
    maximumIndepSet_card_eq_indepNum N hN, hαv] at hle
  omega

private lemma exists_augment_of_forall_deleteVertex [Finite V] [Nonempty V] {G : SimpleGraph V} :
    ∀ {p : ℕ}, 2 ≤ p →
      (∀ v : V, (G.deleteVertex v).IsWpGraph (p - 1) ∧
        (G.deleteVertex v).indepNum = G.indepNum) →
      ∀ (B : Fin p → Finset V),
        (∀ i, G.IsIndepSet (B i : Set V)) →
        Pairwise (Disjoint on B) →
        ∀ i₀ : Fin p, (B i₀).card < G.indepNum →
          ∃ u : V, (∀ j, u ∉ B j) ∧ G.IsIndepSet (insert u (B i₀ : Set V)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  intro p
  induction p with
  | zero => intro hp; omega
  | succ m ih =>
    intro hp hdel B hBind hBdisj i₀ hi₀
    have hcardV : m + 1 ≤ Nat.card V := by
      obtain ⟨v₀⟩ := ‹Nonempty V›
      have hle := (hdel v₀).1.le_natCard
      have hdel_c : Nat.card {x : V // x ≠ v₀} = Nat.card V - 1 :=
        natCard_compl_singleton v₀
      omega
    by_cases hm : m = 1
    · subst hm
      have hnot_iso : ∀ v : V, ¬ G.IsIsolated v := fun v ↦
        not_isIsolated_of_indepNum_deleteVertex_eq (hdel v).2
      have hwc : G.IsWellCovered := by
        rw [isWellCovered_iff_forall_finset_card_eq_indepNum]
        intro S hS
        by_cases hSuniv : S = Finset.univ
        · subst hSuniv
          obtain ⟨v₀⟩ := ‹Nonempty V›
          have hex : ∃ w, G.Adj v₀ w := by
            by_contra hno
            push Not at hno
            exact hnot_iso v₀ hno
          obtain ⟨w, hvw⟩ := hex
          exact (hS.1 (Finset.mem_univ v₀) (Finset.mem_univ w) (G.ne_of_adj hvw) hvw).elim
        · have hexv : ∃ v, v ∉ S := by
            by_contra hall
            push Not at hall
            exact hSuniv (Finset.eq_univ_of_forall hall)
          obtain ⟨v, hvS⟩ := hexv
          have hcard_del : Nat.card {x : V // x ≠ v} = Nat.card V - 1 :=
            natCard_compl_singleton v
          have hne_v : Nonempty {x : V // x ≠ v} :=
            (Nat.card_pos_iff.mp (by omega)).1
          let S' : Finset {x : V // x ≠ v} := S.subtype (fun x ↦ x ≠ v)
          have hS'_max : Maximal (G.deleteVertex v).IsIndepSet
              (S' : Set {x : V // x ≠ v}) := by
            rw [maximal_isIndepSet_finset_iff] at hS ⊢
            refine ⟨fun a ha b hb hab ↦ ?_, fun x hx ↦ ?_⟩
            · rw [Finset.mem_coe, Finset.mem_subtype] at ha hb
              exact hS.1 ha hb (fun h ↦ hab (Subtype.ext h))
            · have hxS : x.val ∉ S := fun hmem ↦ hx (Finset.mem_subtype.mpr hmem)
              obtain ⟨y, hyS, hyx⟩ := hS.2 x.val hxS
              have hyv : y ≠ v := fun h ↦ hvS (h ▸ hyS)
              exact ⟨⟨y, hyv⟩, Finset.mem_subtype.mpr hyS, hyx⟩
          have hwc_v : (G.deleteVertex v).IsWellCovered :=
            (isWpGraph_one_iff_isWellCovered (G.deleteVertex v)).mp (hdel v).1
          have hc := (isWellCovered_iff_forall_finset_card_eq_indepNum _).mp hwc_v S' hS'_max
          have hfilt : S.filter (fun x ↦ x ≠ v) = S :=
            Finset.filter_true_of_mem fun x hx (h : x = v) ↦ hvS (h ▸ hx)
          rw [Finset.card_subtype, hfilt, (hdel v).2] at hc
          exact hc
      have hshed : ∀ v : V, G.IsShedding v := by
        intro v
        have hcard_del : Nat.card {x : V // x ≠ v} = Nat.card V - 1 := by
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          have hfilt : (Finset.univ.filter fun x : V ↦ x ≠ v) =
              Finset.univ.erase v := by ext x; simp
          rw [Fintype.card_subtype, hfilt, Finset.card_erase_of_mem (Finset.mem_univ v),
            Finset.card_univ]
        have hne_v : Nonempty {x : V // x ≠ v} :=
          (Nat.card_pos_iff.mp (by omega)).1
        exact (isWellCovered_deleteVertex_iff hwc (hnot_iso v)).mp
          ((isWpGraph_one_iff_isWellCovered (G.deleteVertex v)).mp (hdel v).1)
      let i₁ : Fin 2 := ⟨1 - i₀.val, by omega⟩
      have hi₁_ne : i₁ ≠ i₀ := by
        intro h
        have := congrArg Fin.val h
        dsimp only [i₁] at this
        omega
      have hall_j : ∀ j : Fin 2, j = i₀ ∨ j = i₁ := by
        intro j
        fin_cases j <;> fin_cases i₀ <;> simp [i₁]
      obtain ⟨M, hMmax, hBM⟩ :=
        (isWellCovered_iff_forall_exists_isMaximumIndepSet G).mp hwc (B i₀) (hBind i₀)
      have hMcard : M.card = G.indepNum := maximumIndepSet_card_eq_indepNum M hMmax
      by_cases hex : ((M \ B i₀) \ B i₁).Nonempty
      · obtain ⟨u, hu⟩ := hex
        rcases Finset.mem_sdiff.mp hu with ⟨hu1, hu2⟩
        rcases Finset.mem_sdiff.mp hu1 with ⟨huM, huB0⟩
        refine ⟨u, fun j ↦ ?_, ?_⟩
        · rcases hall_j j with rfl | rfl
          · exact huB0
          · exact hu2
        · exact hMmax.isIndepSet.mono (Set.insert_subset huM hBM)
      · rw [Finset.not_nonempty_iff_eq_empty] at hex
        have hsub_i1 : M \ B i₀ ⊆ B i₁ := Finset.sdiff_eq_empty_iff_subset.mp hex
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by
          rw [Finset.card_sdiff_of_subset hBM, hMcard]
          omega : 0 < (M \ B i₀).card)
        have hvB1 : v ∈ B i₁ := hsub_i1 hv
        rcases Finset.mem_sdiff.mp hv with ⟨hvM, hvB0⟩
        let I : Finset V := M.erase v
        have hI_sub : (I : Set V) ⊆ (G.closedNeighborSet v)ᶜ := by
          intro z hz
          rw [Finset.mem_coe, Finset.mem_erase] at hz
          simp only [Set.mem_compl_iff, mem_closedNeighborSet, not_or]
          exact ⟨hz.1, fun hadj ↦ hMmax.isIndepSet hvM hz.2 hz.1.symm hadj⟩
        have hI_ind : G.IsIndepSet (I : Set V) :=
          hMmax.isIndepSet.mono (Finset.coe_subset.mpr (Finset.erase_subset v M))
        obtain ⟨u, hvu, hu_ind⟩ := hshed v (I : Set V) hI_sub hI_ind
        have huB1 : u ∉ B i₁ := fun huB1 ↦
          hBind i₁ hvB1 huB1 (G.ne_of_adj hvu) hvu
        have huB0 : u ∉ B i₀ := fun huB0 ↦
          hMmax.isIndepSet hvM (hBM huB0) (G.ne_of_adj hvu) hvu
        have hB0_sub_I : B i₀ ⊆ I := fun x hx ↦
          Finset.mem_erase.mpr ⟨fun h ↦ hvB0 (h ▸ hx), hBM hx⟩
        refine ⟨u, fun j ↦ ?_, ?_⟩
        · rcases hall_j j with rfl | rfl
          · exact huB0
          · exact huB1
        · exact hu_ind.mono (Set.insert_subset_insert (Finset.coe_subset.mpr hB0_sub_I))
    · have hm2 : 2 ≤ m := by omega
      by_cases hall_empty : ∀ j : Fin (m + 1), j ≠ i₀ → B j = ∅
      · have hB0_lt_card : (B i₀).card < Nat.card V := by
          have := G.indepNum_le_homogNum.trans G.homogNum_le_natCard
          omega
        obtain ⟨v, hvB0⟩ : ∃ v : V, v ∉ B i₀ := by
          by_contra hall
          push Not at hall
          have huniv : B i₀ = Finset.univ := Finset.eq_univ_of_forall hall
          rw [huniv, Finset.card_univ, ← Nat.card_eq_fintype_card] at hB0_lt_card
          omega
        let Gv := G.deleteVertex v
        have hGv_wp : Gv.IsWpGraph m := (hdel v).1
        have hGv_α : Gv.indepNum = G.indepNum := (hdel v).2
        let B0_v : Finset {x : V // x ≠ v} :=
          (B i₀).subtype (fun x ↦ x ≠ v)
        have hB0_v_ind : Gv.IsIndepSet (B0_v : Set {x : V // x ≠ v}) := by
          intro a ha b hb hab
          rw [Finset.mem_coe, Finset.mem_subtype] at ha hb
          exact hBind i₀ ha hb (fun h ↦ hab (Subtype.ext h))
        let A_v : Fin m → Finset {x : V // x ≠ v} := fun k ↦
          if k.val = 0 then B0_v else ∅
        obtain ⟨S_v, hS_v_max, -, hS_v_sub⟩ := hGv_wp.2.2 A_v
          (fun k ↦ by
            dsimp only [A_v]
            split_ifs
            · exact hB0_v_ind
            · simp)
          (fun k l hkl ↦ by
            dsimp only [Function.onFun, A_v]
            split_ifs with hk hl
            · exact (hkl (Fin.ext (hk.trans hl.symm))).elim
            · exact Finset.disjoint_empty_right _
            · exact Finset.disjoint_empty_left _
            · exact Finset.disjoint_empty_left _)
        let k0 : Fin m := ⟨0, by omega⟩
        have hB0_sub_S0 : B0_v ⊆ S_v k0 := by
          have hsub := hS_v_sub k0
          dsimp only [A_v, k0] at hsub
          rwa [ite_eq_left rfl] at hsub
        have hS0_card : (S_v k0).card = G.indepNum := by
          rw [(hS_v_max k0).card_eq, hGv_α]
        have hB0_v_card : B0_v.card = (B i₀).card := by
          have hfilt : (B i₀).filter (fun x ↦ x ≠ v) = B i₀ :=
            Finset.filter_true_of_mem fun x hx (h : x = v) ↦ hvB0 (h ▸ hx)
          rw [Finset.card_subtype, hfilt]
        obtain ⟨u_sub, hu_sub⟩ := Finset.card_pos.mp (by
          rw [Finset.card_sdiff_of_subset hB0_sub_S0, hS0_card, hB0_v_card]
          omega : 0 < (S_v k0 \ B0_v).card)
        rcases Finset.mem_sdiff.mp hu_sub with ⟨huS0, huB0v⟩
        have hu_not_B0 : u_sub.val ∉ B i₀ := fun hmem ↦ huB0v (Finset.mem_subtype.mpr hmem)
        refine ⟨u_sub.val, fun j ↦ ?_, ?_⟩
        · by_cases hji : j = i₀
          · subst hji; exact hu_not_B0
          · rw [hall_empty j hji]
            exact Finset.notMem_empty _
        · intro a ha b hb hab
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact (hab rfl).elim
          · have hbS0 : ⟨b, fun h ↦ hvB0 (h ▸ hb)⟩ ∈ S_v k0 :=
              hB0_sub_S0 (Finset.mem_subtype.mpr hb)
            exact (hS_v_max k0).isIndepSet huS0 hbS0 (fun h ↦ hab (congrArg Subtype.val h))
          · have haS0 : ⟨a, fun h ↦ hvB0 (h ▸ ha)⟩ ∈ S_v k0 :=
              hB0_sub_S0 (Finset.mem_subtype.mpr ha)
            exact (hS_v_max k0).isIndepSet haS0 huS0 (fun h ↦ hab (congrArg Subtype.val h))
          · exact hBind i₀ ha hb hab
      · push Not at hall_empty
        obtain ⟨i₁, hi₁_ne, hi₁_ne_empty⟩ := hall_empty
        obtain ⟨v, hvB1⟩ := hi₁_ne_empty
        let Gv := G.deleteVertex v
        have hGv_wp : Gv.IsWpGraph m := (hdel v).1
        have hGv_α : Gv.indepNum = G.indepNum := (hdel v).2
        let emb_v : {x : V // x ≠ v} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
        let B_v : Fin m → Finset {x : V // x ≠ v} := fun k ↦
          (B (i₁.succAbove k)).subtype (fun x ↦ x ≠ v)
        have hB_v_ind : ∀ k, Gv.IsIndepSet (B_v k : Set {x : V // x ≠ v}) := by
          intro k a ha b hb hab
          rw [Finset.mem_coe, Finset.mem_subtype] at ha hb
          exact hBind (i₁.succAbove k) ha hb (fun h ↦ hab (Subtype.ext h))
        have hB_v_disj : Pairwise (Disjoint on B_v) := by
          intro k l hkl
          rw [Function.onFun, Finset.disjoint_left]
          intro x hx1 hx2
          rw [Finset.mem_subtype] at hx1 hx2
          exact Finset.disjoint_left.mp
            (hBdisj (fun h ↦ hkl (Fin.succAbove_right_injective h))) hx1 hx2
        obtain ⟨S_v, hS_v_max, hS_v_disj, hS_v_sub⟩ := hGv_wp.2.2 B_v hB_v_ind hB_v_disj
        let S_G : Fin m → Finset V := fun k ↦ (S_v k).map emb_v
        have hSG_max : ∀ k, G.IsNIndepSet G.indepNum (S_G k) := by
          intro k
          refine ⟨fun a ha b hb hab ↦ ?_, ?_⟩
          · simp only [S_G, Finset.coe_map, Set.mem_image, Finset.mem_coe] at ha hb
            rcases ha with ⟨u, hu, rfl⟩
            rcases hb with ⟨w, hw, rfl⟩
            exact (hS_v_max k).isIndepSet hu hw (fun h ↦ hab (congrArg Subtype.val h))
          · rw [Finset.card_map, (hS_v_max k).card_eq, hGv_α]
        have hSG_disj : Pairwise (Disjoint on S_G) := by
          intro k l hkl
          rw [Function.onFun, Finset.disjoint_left]
          intro x hx1 hx2
          simp only [S_G, Finset.mem_map] at hx1 hx2
          rcases hx1 with ⟨u, hu, rfl⟩
          rcases hx2 with ⟨w, hw, hw_eq⟩
          have huw : u = w := Subtype.ext (hw_eq.symm : u.val = w.val)
          subst huw
          exact Finset.disjoint_left.mp (hS_v_disj hkl) hu hw
        have hSG_sup : ∀ k, B (i₁.succAbove k) ⊆ S_G k := by
          intro k x hx
          have hxv : x ∈ ({v}ᶜ : Set V) := fun h ↦
            Finset.disjoint_left.mp (hBdisj (Fin.succAbove_ne i₁ k)) hx
              (by rwa [Set.mem_singleton_iff.mp h])
          have hx_sub : (⟨x, hxv⟩ : {z : V // z ∈ ({v}ᶜ : Set V)}) ∈ S_v k :=
            hS_v_sub k (Finset.mem_subtype.mpr hx)
          exact Finset.mem_map.mpr ⟨⟨x, hxv⟩, hx_sub, rfl⟩
        obtain ⟨k₀, hk₀⟩ := Fin.exists_succAbove_eq hi₁_ne.symm
        have hB0_sub_SG0 : B i₀ ⊆ S_G k₀ := by
          rw [← hk₀]
          exact hSG_sup k₀
        by_cases hex : ((S_G k₀ \ B i₀) \ B i₁).Nonempty
        · obtain ⟨u, hu⟩ := hex
          rcases Finset.mem_sdiff.mp hu with ⟨hu1, huB1⟩
          rcases Finset.mem_sdiff.mp hu1 with ⟨huSG0, huB0⟩
          refine ⟨u, fun j ↦ ?_, ?_⟩
          · by_cases hji1 : j = i₁
            · subst hji1; exact huB1
            · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji1
              by_cases hkk0 : k = k₀
              · subst hkk0
                rw [← hk₀] at huB0
                exact huB0
              · intro huBk
                exact Finset.disjoint_left.mp (hSG_disj hkk0) (hSG_sup k huBk) huSG0
          · exact (hSG_max k₀).isIndepSet.mono (Set.insert_subset huSG0 hB0_sub_SG0)
        · rw [Finset.not_nonempty_iff_eq_empty] at hex
          have hsub_B1 : S_G k₀ \ B i₀ ⊆ B i₁ := Finset.sdiff_eq_empty_iff_subset.mp hex
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (by
            rw [Finset.card_sdiff_of_subset hB0_sub_SG0, (hSG_max k₀).card_eq]
            omega : 0 < (S_G k₀ \ B i₀).card)
          have hwB1 : w ∈ B i₁ := hsub_B1 hw
          rcases Finset.mem_sdiff.mp hw with ⟨hwSG0, hwB0⟩
          let Gw := G.deleteVertex w
          have hGw_wp : Gw.IsWpGraph m := (hdel w).1
          have hGw_α : Gw.indepNum = G.indepNum := (hdel w).2
          let emb_w : {x : V // x ≠ w} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
          let T_G : Fin m → Finset V := fun k ↦
            if k = k₀ then (S_G k₀).erase w else S_G k
          have hw_not_TG : ∀ k, w ∉ T_G k := by
            intro k
            dsimp only [T_G]
            split_ifs with hk
            · exact Finset.notMem_erase w _
            · exact fun hwSGk ↦
                Finset.disjoint_left.mp (hSG_disj (Ne.symm hk)) hwSG0 hwSGk
          let T_w : Fin m → Finset {x : V // x ≠ w} := fun k ↦
            (T_G k).subtype (fun x ↦ x ≠ w)
          have hTw_ind : ∀ k, Gw.IsIndepSet (T_w k : Set {x : V // x ≠ w}) := by
            intro k a ha b hb hab
            rw [Finset.mem_coe, Finset.mem_subtype] at ha hb
            have hTG_ind : G.IsIndepSet (T_G k : Set V) := by
              dsimp only [T_G]
              split_ifs
              · exact (hSG_max k₀).isIndepSet.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _))
              · exact (hSG_max k).isIndepSet
            exact hTG_ind ha hb (fun h ↦ hab (Subtype.ext h))
          have hTw_disj : Pairwise (Disjoint on T_w) := by
            intro k l hkl
            rw [Function.onFun, Finset.disjoint_left]
            intro x hx1 hx2
            rw [Finset.mem_subtype] at hx1 hx2
            have hsub_TG : ∀ r, T_G r ⊆ S_G r := by
              intro r
              dsimp only [T_G]
              split_ifs with hr
              · subst hr; exact Finset.erase_subset _ _
              · exact Finset.Subset.rfl
            exact Finset.disjoint_left.mp (hSG_disj hkl) (hsub_TG k hx1) (hsub_TG l hx2)
          obtain ⟨R_w, hR_w_max, hR_w_disj, hR_w_sub⟩ := hGw_wp.2.2 T_w hTw_ind hTw_disj
          let R_G : Fin m → Finset V := fun k ↦ (R_w k).map emb_w
          have hRG_max : ∀ k, G.IsNIndepSet G.indepNum (R_G k) := by
            intro k
            refine ⟨fun a ha b hb hab ↦ ?_, ?_⟩
            · simp only [R_G, Finset.coe_map, Set.mem_image, Finset.mem_coe] at ha hb
              rcases ha with ⟨u, hu, rfl⟩
              rcases hb with ⟨z, hz, rfl⟩
              exact (hR_w_max k).isIndepSet hu hz (fun h ↦ hab (congrArg Subtype.val h))
            · rw [Finset.card_map, (hR_w_max k).card_eq, hGw_α]
          have hRG_disj : Pairwise (Disjoint on R_G) := by
            intro k l hkl
            rw [Function.onFun, Finset.disjoint_left]
            intro x hx1 hx2
            simp only [R_G, Finset.mem_map] at hx1 hx2
            rcases hx1 with ⟨u, hu, rfl⟩
            rcases hx2 with ⟨z, hz, hz_eq⟩
            have huz : u = z := Subtype.ext (hz_eq.symm : u.val = z.val)
            subst huz
            exact Finset.disjoint_left.mp (hR_w_disj hkl) hu hz
          have hTG_sub_RG : ∀ k, T_G k ⊆ R_G k := by
            intro k x hx
            have hxw : x ∈ ({w}ᶜ : Set V) := fun h ↦ hw_not_TG k (h ▸ hx)
            exact Finset.mem_map.mpr
              ⟨⟨x, hxw⟩, hR_w_sub k (Finset.mem_subtype.mpr hx), rfl⟩
          have hRG_eq_SG : ∀ k, k ≠ k₀ → R_G k = S_G k := by
            intro k hk
            have hsub : S_G k ⊆ R_G k := by
              have h1 := hTG_sub_RG k
              dsimp only [T_G] at h1
              rwa [ite_eq_right hk] at h1
            exact (Finset.eq_of_subset_of_card_le hsub (by rw [(hRG_max k).card_eq,
                (hSG_max k).card_eq])).symm
          have hTG0_sub_RG0 : (S_G k₀).erase w ⊆ R_G k₀ := by
            have h1 := hTG_sub_RG k₀
            dsimp only [T_G] at h1
            rwa [ite_eq_left rfl] at h1
          obtain ⟨u, hu⟩ := Finset.card_pos.mp (by
            rw [Finset.card_sdiff_of_subset hTG0_sub_RG0, (hRG_max k₀).card_eq,
              Finset.card_erase_of_mem hwSG0, (hSG_max k₀).card_eq]
            omega : 0 < (R_G k₀ \ (S_G k₀).erase w).card)
          rcases Finset.mem_sdiff.mp hu with ⟨huRG0, hu_not_erase⟩
          have hu_ne_w : u ≠ w := by
            simp only [R_G, Finset.mem_map] at huRG0
            rcases huRG0 with ⟨u_sub, _, rfl⟩
            exact u_sub.property
          have hu_not_SG0 : u ∉ S_G k₀ := fun huSG0 ↦
            hu_not_erase (Finset.mem_erase.mpr ⟨hu_ne_w, huSG0⟩)
          have hu_not_B0 : u ∉ B i₀ := fun huB0 ↦ hu_not_SG0 (hB0_sub_SG0 huB0)
          have hu_not_B1 : u ∉ B i₁ := by
            intro huB1
            have hins_SG0 : G.IsIndepSet ((insert u (S_G k₀) : Finset V) : Set V) := by
              intro a ha b hb hab
              rw [Finset.coe_insert] at ha hb
              rcases ha with rfl | ha <;> rcases hb with rfl | hb
              · exact (hab rfl).elim
              · by_cases hbw : b = w
                · subst hbw
                  exact hBind i₁ huB1 hwB1 hab
                · have hb_er : b ∈ (S_G k₀).erase w := Finset.mem_erase.mpr ⟨hbw, hb⟩
                  exact (hRG_max k₀).isIndepSet huRG0 (hTG0_sub_RG0 hb_er) hab
              · by_cases haw : a = w
                · subst haw
                  exact hBind i₁ hwB1 huB1 hab
                · have ha_er : a ∈ (S_G k₀).erase w := Finset.mem_erase.mpr ⟨haw, ha⟩
                  exact (hRG_max k₀).isIndepSet (hTG0_sub_RG0 ha_er) huRG0 hab
              · exact (hSG_max k₀).isIndepSet ha hb hab
            have hle := hins_SG0.card_le_indepNum
            rw [Finset.card_insert_of_notMem hu_not_SG0, (hSG_max k₀).card_eq] at hle
            omega
          have hB0_sub_RG0 : B i₀ ⊆ R_G k₀ := by
            intro x hx
            exact hTG0_sub_RG0 (Finset.mem_erase.mpr ⟨fun h ↦ hwB0 (h ▸ hx), hB0_sub_SG0 hx⟩)
          refine ⟨u, fun j ↦ ?_, ?_⟩
          · by_cases hji1 : j = i₁
            · subst hji1; exact hu_not_B1
            · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji1
              by_cases hkk0 : k = k₀
              · subst hkk0
                rw [← hk₀] at hu_not_B0
                exact hu_not_B0
              · intro huBk
                have huRGk : u ∈ R_G k := by
                  rw [hRG_eq_SG k hkk0]
                  exact hSG_sup k huBk
                exact Finset.disjoint_left.mp (hRG_disj hkk0) huRGk huRG0
          · exact (hRG_max k₀).isIndepSet.mono (Set.insert_subset huRG0 hB0_sub_RG0)

/-- **Single-vertex deletion characterization**: For a nonempty finite graph `G` and $p \ge 2$,
$G \in \mathbf{W}_p$ if and only if $G - v \in \mathbf{W}_{p-1}$ and $\alpha(G - v) = \alpha(G)$
for every $v \in V(G)$. -/
theorem isWpGraph_iff_forall_deleteVertex [Finite V] [Nonempty V] (G : SimpleGraph V) {p : ℕ}
    (hp : 2 ≤ p) :
    G.IsWpGraph p ↔
      ∀ v : V, (G.deleteVertex v).IsWpGraph (p - 1) ∧
        (G.deleteVertex v).indepNum = G.indepNum := by
  classical
  have : Fintype V := Fintype.ofFinite V
  refine ⟨fun hG v ↦ hG.deleteVertex hp v, fun hdel ↦ ?_⟩
  have hcardV : p ≤ Nat.card V := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hle := (hdel v₀).1.le_natCard
    have hdel_c : Nat.card {x : V // x ≠ v₀} = Nat.card V - 1 := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      have hfilt : (Finset.univ.filter fun x : V ↦ x ≠ v₀) =
          Finset.univ.erase v₀ := by ext x; simp
      rw [Fintype.card_subtype, hfilt, Finset.card_erase_of_mem (Finset.mem_univ v₀),
        Finset.card_univ]
    omega
  refine ⟨by omega, hcardV, fun A hAind hAdisj ↦ ?_⟩
  have hbound : ∀ B : Fin p → Finset V, (∀ i, G.IsIndepSet (B i : Set V)) →
      ∀ i, (B i).card ≤ G.indepNum := fun B hBind i ↦ (hBind i).card_le_indepNum
  let deficit : (Fin p → Finset V) → ℕ := fun B ↦ ∑ i : Fin p, (G.indepNum - (B i).card)
  have hrec : ∀ d : ℕ, ∀ B : Fin p → Finset V,
      deficit B = d →
      (∀ i, G.IsIndepSet (B i : Set V)) →
      Pairwise (Disjoint on B) →
      ∃ S : Fin p → Finset V,
        (∀ i, G.IsNIndepSet G.indepNum (S i)) ∧
        Pairwise (Disjoint on S) ∧
        ∀ i, B i ⊆ S i := by
    intro d
    induction d with
    | zero =>
      intro B hdef hBind hBdisj
      refine ⟨B, fun i ↦ ⟨hBind i, ?_⟩, hBdisj, fun _ ↦ Finset.Subset.rfl⟩
      have hzero : ∀ j ∈ (Finset.univ : Finset (Fin p)), G.indepNum - (B j).card = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp hdef
      have hi0 := hzero i (Finset.mem_univ i)
      have hle := hbound B hBind i
      omega
    | succ d' ih =>
      intro B hdef hBind hBdisj
      have hex_lt : ∃ i₀ : Fin p, (B i₀).card < G.indepNum := by
        by_contra hall
        push Not at hall
        have hzero : deficit B = 0 := Finset.sum_eq_zero fun i _ ↦ by
          have := hall i; omega
        omega
      obtain ⟨i₀, hi₀⟩ := hex_lt
      obtain ⟨u, hu_not, hu_ind⟩ :=
        exists_augment_of_forall_deleteVertex hp hdel B hBind hBdisj i₀ hi₀
      let B' : Fin p → Finset V := Function.update B i₀ (insert u (B i₀))
      have hB'ind : ∀ i, G.IsIndepSet (B' i : Set V) := by
        intro i
        dsimp only [B', Function.update]
        split_ifs with h
        · subst h
          rw [Finset.coe_insert]
          exact hu_ind
        · exact hBind i
      have hB'disj : Pairwise (Disjoint on B') := by
        intro i j hij
        dsimp only [Function.onFun, B', Function.update]
        split_ifs with hi hj1 hj2
        · exact (hij (hi.trans hj1.symm)).elim
        · subst hi
          exact Finset.disjoint_insert_left.mpr ⟨hu_not j, hBdisj hij⟩
        · subst hj2
          exact Finset.disjoint_insert_right.mpr ⟨hu_not i, hBdisj hij⟩
        · exact hBdisj hij
      have hdef' : deficit B' = d' := by
        have hsplit : deficit B =
            (G.indepNum - (B i₀).card) + ∑ i ∈ Finset.univ.erase i₀, (G.indepNum - (B i).card) :=
          (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)).symm
        have hsplit' : deficit B' =
            (G.indepNum - (B' i₀).card) + ∑ i ∈ Finset.univ.erase i₀, (G.indepNum - (B' i).card) :=
          (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)).symm
        have hsum_eq : ∑ i ∈ Finset.univ.erase i₀, (G.indepNum - (B' i).card) =
            ∑ i ∈ Finset.univ.erase i₀, (G.indepNum - (B i).card) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          simp [B', Function.update_of_ne hne]
        have hBi0' : (B' i₀).card = (B i₀).card + 1 := by
          simp [B', Finset.card_insert_of_notMem (hu_not i₀)]
        omega
      obtain ⟨S, hSmax, hSdisj, hSsub⟩ := ih B' hdef' hB'ind hB'disj
      refine ⟨S, hSmax, hSdisj, fun i ↦ ?_⟩
      have hsub := hSsub i
      dsimp only [B', Function.update] at hsub
      split_ifs at hsub with hi
      · subst hi
        exact (Finset.subset_insert u (B i)).trans hsub
      · exact hsub
  exact hrec (deficit A) A rfl hAind hAdisj

private lemma isWpGraph_iff_forall_deleteVertices_card_aux :
    ∀ (p : ℕ) {V : Type*} [Finite V] (G : SimpleGraph V),
      2 ≤ p → p - 1 ≤ Nat.card V →
      (G.IsWpGraph p ↔
        ∀ A : Finset V, A.card = p - 1 →
          (G.deleteVertices (A : Set V)).IsWellCovered ∧
            (G.deleteVertices (A : Set V)).indepNum = G.indepNum) := by
  classical
  intro p
  induction p with
  | zero => intro _ _ _ hp; omega
  | succ m ih =>
    intro V _ G hp hpV
    have : Fintype V := Fintype.ofFinite V
    have hneV : Nonempty V := (Nat.card_pos_iff.mp (by omega)).1
    refine ⟨fun hG A hA ↦ hG.deleteVertices_isWellCovered_of_card hp A hA, fun hdel ↦ ?_⟩
    by_cases hcard_eq : Nat.card V = m
    · exfalso
      have hcard_univ : (Finset.univ : Finset V).card = m := by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcard_eq]
      obtain ⟨_, hα_univ⟩ := hdel Finset.univ (by simpa using hcard_univ)
      have hemp : IsEmpty {x : V // x ∈ ((Finset.univ : Finset V) : Set V)ᶜ} :=
        ⟨fun ⟨x, hx⟩ ↦ hx (Finset.mem_univ x)⟩
      have hα_del0 : (G.deleteVertices ((Finset.univ : Finset V) : Set V)).indepNum = 0 := by
        have : IsEmpty {x : V // x ∈ ((Finset.univ : Finset V) : Set V)ᶜ} := hemp
        obtain ⟨N, hN⟩ :=
          (G.deleteVertices ((Finset.univ : Finset V) : Set V)).maximumIndepSet_exists
        rw [← maximumIndepSet_card_eq_indepNum N hN]
        exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty N)
      obtain ⟨v₀⟩ := hneV
      have hα_pos : 1 ≤ G.indepNum :=
        (by simp : G.IsIndepSet (({v₀} : Finset V) : Set V)).card_le_indepNum
      omega
    have hpV_strict : m + 1 ≤ Nat.card V := by simp only [Nat.add_sub_cancel] at hpV; omega
    rw [isWpGraph_iff_forall_deleteVertex G hp]
    intro v
    have hcard_del : Nat.card {x : V // x ≠ v} = Nat.card V - 1 :=
      natCard_compl_singleton v
    have hne_v : Nonempty {x : V // x ≠ v} :=
      (Nat.card_pos_iff.mp (by omega)).1
    by_cases hm : m = 1
    · subst hm
      obtain ⟨hwc, hα⟩ := hdel {v} (by simp)
      let eSingle : G.deleteVertex v ≃g G.deleteVertices (({v} : Finset V) : Set V) :=
        { toFun := fun x ↦ ⟨x.val, by simpa using x.property⟩
          invFun := fun x ↦ ⟨x.val, by simpa using x.property⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl
          map_rel_iff' := Iff.rfl }
      refine ⟨(isWpGraph_one_iff_isWellCovered (G.deleteVertex v)).mpr
        (eSingle.isWellCovered_iff.mpr hwc), ?_⟩
      rw [(G.deleteVertex v).indepNum_congr eSingle, hα]
    · have hm2 : 2 ≤ m := by omega
      have hαv : (G.deleteVertex v).indepNum = G.indepNum := by
        obtain ⟨B₀, -, hB₀⟩ := Finset.exists_subset_card_eq
          (s := (Finset.univ : Finset {x : V // x ≠ v}))
          (by rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; omega :
            m - 1 ≤ (Finset.univ : Finset {x : V // x ≠ v}).card)
        let B₀_full : Finset V := insert v (B₀.map ⟨Subtype.val, Subtype.val_injective⟩)
        have hv_not_map : v ∉ B₀.map ⟨Subtype.val, Subtype.val_injective⟩ := by
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
          intro u _ huv
          exact u.property huv
        have hB₀_card : B₀_full.card = m := by
          rw [Finset.card_insert_of_notMem hv_not_map, Finset.card_map, hB₀]
          omega
        obtain ⟨_, hαB₀⟩ := hdel B₀_full hB₀_card
        refine le_antisymm ?_ ?_
        · exact embedding_indepNum_le (⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩ :
            G.deleteVertex v ↪g G)
        · rw [← hαB₀]
          let emb2 : G.deleteVertices (B₀_full : Set V) ↪g G.deleteVertex v :=
            ⟨⟨fun x ↦ ⟨x.val, fun h ↦ x.property (Finset.mem_coe.mpr
                (Finset.mem_insert.mpr (Or.inl (Set.mem_singleton_iff.mp h))))⟩,
              fun x y h ↦ Subtype.ext (congrArg (fun z : {x : V // x ≠ v} ↦ z.val) h)⟩,
              Iff.rfl⟩
          exact embedding_indepNum_le emb2
      refine ⟨(ih (G.deleteVertex v) hm2 (by omega)).mpr fun B hBcard ↦ ?_, hαv⟩
      let B_full : Finset V := insert v (B.map ⟨Subtype.val, Subtype.val_injective⟩)
      have hv_not_map : v ∉ B.map ⟨Subtype.val, Subtype.val_injective⟩ := by
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
        intro u _ huv
        exact u.property huv
      have hB_full_card : B_full.card = m := by
        rw [Finset.card_insert_of_notMem hv_not_map, Finset.card_map, hBcard]
        omega
      obtain ⟨hwcB, hαB⟩ := hdel B_full hB_full_card
      let eB : (G.deleteVertex v).deleteVertices (B : Set {x : V // x ≠ v}) ≃g
          G.deleteVertices (B_full : Set V) :=
        { toFun := fun x ↦ ⟨x.val.val, by
            have hx1 := x.val.property
            have hx2 := x.property
            simp only [Set.mem_compl_iff, Finset.mem_coe,
              Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk, not_or,
              not_exists, not_and, B_full] at hx1 hx2 ⊢
            exact ⟨hx1, fun u huB huv ↦ hx2 (Subtype.ext huv ▸ huB)⟩⟩
          invFun := fun x ↦ ⟨⟨x.val, by
            have hx := x.property
            simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert, not_or,
              B_full] at hx ⊢
            exact hx.1⟩, by
            have hx := x.property
            simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert, Finset.mem_map,
              Function.Embedding.coeFn_mk, not_or, not_exists, not_and, B_full] at hx ⊢
            intro hB
            exact hx.2 ⟨x.val, _⟩ hB rfl⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl
          map_rel_iff' := Iff.rfl }
      refine ⟨eB.isWellCovered_iff.mpr hwcB, ?_⟩
      rw [((G.deleteVertex v).deleteVertices
        (B : Set {x : V // x ≠ v})).indepNum_congr eB, hαB, hαv]

/-- **Subset deletion characterization**: For a finite graph `G` with $p \ge 2$ and
$|V(G)| \ge p - 1$, $G \in \mathbf{W}_p$ if and only if for every subset $A \subseteq V(G)$ of
size $p - 1$, $G - A$ is well-covered with $\alpha(G - A) = \alpha(G)$. -/
theorem isWpGraph_iff_forall_deleteVertices_card [Finite V] (G : SimpleGraph V) {p : ℕ}
    (hp : 2 ≤ p) (hpV : p - 1 ≤ Nat.card V) :
    G.IsWpGraph p ↔
      ∀ A : Finset V, A.card = p - 1 →
        (G.deleteVertices (A : Set V)).IsWellCovered ∧
          (G.deleteVertices (A : Set V)).indepNum = G.indepNum :=
  isWpGraph_iff_forall_deleteVertices_card_aux p G hp hpV

/-- **Order bound for $\mathbf{W}_p$**: If $G \in \mathbf{W}_p$, then
$p \cdot \alpha(G) \le |V(G)|$. -/
theorem IsWpGraph.mul_indepNum_le_card [Finite V] {G : SimpleGraph V} {p : ℕ}
    (hG : G.IsWpGraph p) : p * G.indepNum ≤ Nat.card V := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨S, hSmax, hSdisj, -⟩ :=
    hG.2.2 (fun _ ↦ ∅) (fun _ ↦ by simp) (fun _ _ _ ↦ Finset.disjoint_empty_left _)
  have huniv_le := Finset.card_le_univ (Finset.univ.biUnion S)
  rw [Finset.card_biUnion (fun i _ j _ hij ↦ hSdisj hij)] at huniv_le
  have hsum : ∑ i : Fin p, (S i).card = p * G.indepNum := by
    simp [fun i ↦ (hSmax i).card_eq]
  rw [hsum, ← Nat.card_eq_fintype_card] at huniv_le
  exact huniv_le

/-- Every graph in $\mathbf{W}_p$ for $p \ge 2$ has no isolated vertices. -/
theorem IsWpGraph.not_isIsolated [Finite V] {G : SimpleGraph V} {p : ℕ} (hp : 2 ≤ p)
    (hG : G.IsWpGraph p) (v : V) : ¬ G.IsIsolated v :=
  not_isIsolated_of_indepNum_deleteVertex_eq (hG.deleteVertex hp v).2


end DeletionAndBounds

end SimpleGraph
