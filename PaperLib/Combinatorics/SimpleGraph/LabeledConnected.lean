module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Enumeration of Labeled Connected Simple Graphs

This module develops exact enumeration of labeled connected simple graphs on finite vertex sets,
following Wilf's rooted connected-component decomposition:

1. **Total count of labeled simple graphs (`SimpleGraph.simpleGraphEquivSetEdgeSet`,
   `SimpleGraph.natCard_simpleGraph`, `SimpleGraph.card_simpleGraph`,
   `SimpleGraph.card_simpleGraph_fin`)**: canonical bijection between `SimpleGraph V` and subsets
   of the edge set of `⊤ : SimpleGraph V`, giving `2 ^ (Fintype.card V).choose 2`.
2. **Labeled connected graph counts (`SimpleGraph.labeledConnectedCount`,
   `SimpleGraph.connectedSimpleGraphEquivOfEquiv`,
   `SimpleGraph.card_connected_simpleGraph_eq_labeledConnectedCount`)**: count of connected simple
   graphs on `Fin n`, relabeling invariance across arbitrary finite vertex sets, base values at
   `n = 0, 1`, positivity for `1 ≤ n`, and strict inequality `< 2 ^ n.choose 2` for `2 ≤ n`.
3. **Wilf's rooted component bijection (`SimpleGraph.rootedSimpleGraphEquiv`)**: explicit
   bijection decomposing each rooted simple graph `(v, G)` on a finite vertex set `V` into the
   component vertex set `S`, the root `v ∈ S`, the connected induced subgraph on `S`, and the
   arbitrary residual graph on `V \ S`.
4. **Wilf's recurrence and uniqueness
   (`SimpleGraph.sum_choose_mul_labeledConnectedCount_mul_two_pow`,
   `SimpleGraph.cast_labeledConnectedCount_recurrence`,
   `SimpleGraph.eq_labeledConnectedCount_of_wilf_recurrence`)**: natural-number and
   characteristic-zero field forms of Wilf's recurrence, together with uniqueness from `c 0 = 0`.
5. **Small-order evaluations (`SimpleGraph.labeledConnectedCount_two` through
   `SimpleGraph.labeledConnectedCount_six`)**: OEIS A001187 values `1, 4, 38, 728, 26704`.

## Main declarations

- `SimpleGraph.simpleGraphEquivSetEdgeSet`, `SimpleGraph.natCard_simpleGraph`,
  `SimpleGraph.card_simpleGraph`, `SimpleGraph.card_simpleGraph_fin`
- `SimpleGraph.labeledConnectedCount`, `SimpleGraph.labeledConnectedCount_def`,
  `SimpleGraph.connectedSimpleGraphEquivOfEquiv`,
  `SimpleGraph.natCard_connected_simpleGraph_eq_labeledConnectedCount`,
  `SimpleGraph.card_connected_simpleGraph_eq_labeledConnectedCount`,
  `SimpleGraph.labeledConnectedCount_zero`, `SimpleGraph.labeledConnectedCount_one`,
  `SimpleGraph.labeledConnectedCount_pos`,
  `SimpleGraph.labeledConnectedCount_le_two_pow_choose_two`,
  `SimpleGraph.labeledConnectedCount_lt_two_pow_choose_two`
- `SimpleGraph.rootedSimpleGraphEquiv`
- `SimpleGraph.sum_range_choose_mul_labeledConnectedCount_mul_two_pow`,
  `SimpleGraph.sum_choose_mul_labeledConnectedCount_mul_two_pow`,
  `SimpleGraph.mul_labeledConnectedCount_add_sum_eq`,
  `SimpleGraph.cast_labeledConnectedCount_recurrence`,
  `SimpleGraph.eq_labeledConnectedCount_of_wilf_recurrence`,
  `SimpleGraph.eq_cast_labeledConnectedCount_of_recurrence`
- `SimpleGraph.labeledConnectedCount_two`, `SimpleGraph.labeledConnectedCount_three`,
  `SimpleGraph.labeledConnectedCount_four`, `SimpleGraph.labeledConnectedCount_five`,
  `SimpleGraph.labeledConnectedCount_six`
-/

@[expose] public section

namespace SimpleGraph

/-! ### Total Enumeration of Labeled Simple Graphs -/

/-- Canonical bijection identifying each simple graph on `V` with the subset of edges of the
complete graph `⊤ : SimpleGraph V` that it contains. -/
def simpleGraphEquivSetEdgeSet (V : Type*) :
    SimpleGraph V ≃ Set (⊤ : SimpleGraph V).edgeSet where
  toFun G := {e : (⊤ : SimpleGraph V).edgeSet | e.val ∈ G.edgeSet}
  invFun s := SimpleGraph.fromEdgeSet (Subtype.val '' s)
  left_inv G := by
    ext u v
    simp only [fromEdgeSet_adj, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
    exact ⟨fun ⟨⟨_, _, heG, he_eq⟩, _⟩ ↦ by rwa [← mem_edgeSet, ← he_eq],
      fun huv ↦ ⟨⟨s(u, v), huv.ne, huv, rfl⟩, huv.ne⟩⟩
  right_inv s := by
    ext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Set.mem_ofPred_eq, mem_edgeSet, fromEdgeSet_adj, Set.mem_image, Subtype.exists]
      refine ⟨fun ⟨⟨_, _, hs, hEq⟩, _⟩ ↦ ?_,
        fun hs ↦ ⟨⟨s(u, v), he, hs, rfl⟩, by simpa [mem_edgeSet] using he⟩⟩
      convert hs using 1
      exact Subtype.ext hEq.symm

@[simp]
theorem simpleGraphEquivSetEdgeSet_apply {V : Type*} (G : SimpleGraph V)
    (e : (⊤ : SimpleGraph V).edgeSet) :
    e ∈ simpleGraphEquivSetEdgeSet V G ↔ e.val ∈ G.edgeSet :=
  Iff.rfl

@[simp]
theorem simpleGraphEquivSetEdgeSet_symm_apply_adj {V : Type*}
    (s : Set (⊤ : SimpleGraph V).edgeSet) (u v : V) :
    ((simpleGraphEquivSetEdgeSet V).symm s).Adj u v ↔
      ∃ h : u ≠ v, ⟨s(u, v), by simpa [mem_edgeSet] using h⟩ ∈ s := by
  simp only [simpleGraphEquivSetEdgeSet, Equiv.coe_fn_symm_mk, fromEdgeSet_adj, Set.mem_image,
    Subtype.exists]
  refine ⟨fun ⟨⟨_, _, hs, hEq⟩, hne⟩ ↦ ⟨hne, ?_⟩,
    fun ⟨hne, hs⟩ ↦ ⟨⟨s(u, v), by simpa [mem_edgeSet] using hne, hs, rfl⟩, hne⟩⟩
  convert hs using 1
  exact Subtype.ext hEq.symm

/-- The number of labeled simple graphs on a finite vertex type `V` is `2 ^ (card V).choose 2`. -/
theorem natCard_simpleGraph (V : Type*) [Fintype V] :
    Nat.card (SimpleGraph V) = 2 ^ (Fintype.card V).choose 2 := by
  classical
  rw [Nat.card_congr (simpleGraphEquivSetEdgeSet V), Nat.card_eq_fintype_card, Fintype.card_set,
    ← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two]

/-- The `Fintype.card` of `SimpleGraph V` on a finite vertex type `V` is
`2 ^ (Fintype.card V).choose 2`. -/
theorem card_simpleGraph (V : Type*) [Fintype V] [Fintype (SimpleGraph V)] :
    Fintype.card (SimpleGraph V) = 2 ^ (Fintype.card V).choose 2 := by
  rw [Fintype.card_eq_nat_card, natCard_simpleGraph]

/-- There are `2 ^ n.choose 2` labeled simple graphs on `Fin n`. -/
theorem card_simpleGraph_fin (n : ℕ) :
    Fintype.card (SimpleGraph (Fin n)) = 2 ^ n.choose 2 := by
  simpa using card_simpleGraph (Fin n)

/-! ### Labeled Connected Simple Graph Counts and Basic Properties -/

/-- The number of labeled connected simple graphs on `n` vertices (modeled canonically on
`Fin n`). -/
noncomputable def labeledConnectedCount (n : ℕ) : ℕ :=
  Nat.card {G : SimpleGraph (Fin n) // G.Connected}

/-- Definitional unfolding lemma for `SimpleGraph.labeledConnectedCount`. -/
theorem labeledConnectedCount_def (n : ℕ) :
    labeledConnectedCount n = Nat.card {G : SimpleGraph (Fin n) // G.Connected} :=
  rfl

/-- Transport of connected simple graphs along an equivalence of vertex types. -/
def connectedSimpleGraphEquivOfEquiv {V W : Type*} (e : V ≃ W) :
    {G : SimpleGraph V // G.Connected} ≃ {H : SimpleGraph W // H.Connected} where
  toFun G := ⟨G.val.map e.toEmbedding, (Iso.map e G.val).connected_iff.mp G.property⟩
  invFun H := ⟨H.val.map e.symm.toEmbedding, (Iso.map e.symm H.val).connected_iff.mp H.property⟩
  left_inv G := by apply Subtype.ext; ext u v; simp
  right_inv H := by apply Subtype.ext; ext u v; simp

@[simp]
theorem connectedSimpleGraphEquivOfEquiv_apply_val {V W : Type*} (e : V ≃ W)
    (G : {G : SimpleGraph V // G.Connected}) :
    (connectedSimpleGraphEquivOfEquiv e G).val = G.val.map e.toEmbedding :=
  rfl

@[simp]
theorem connectedSimpleGraphEquivOfEquiv_symm_apply_val {V W : Type*} (e : V ≃ W)
    (H : {H : SimpleGraph W // H.Connected}) :
    ((connectedSimpleGraphEquivOfEquiv e).symm H).val = H.val.map e.symm.toEmbedding :=
  rfl

/-- The number of connected simple graphs on any finite vertex type `V` equals
`SimpleGraph.labeledConnectedCount (Fintype.card V)`. -/
theorem natCard_connected_simpleGraph_eq_labeledConnectedCount (V : Type*) [Fintype V] :
    Nat.card {G : SimpleGraph V // G.Connected} = labeledConnectedCount (Fintype.card V) := by
  classical
  rw [labeledConnectedCount_def]
  exact Nat.card_congr (connectedSimpleGraphEquivOfEquiv (Fintype.equivFin V))

/-- For any finite vertex type `V` and any `Fintype` instance on connected simple graphs on `V`,
the number of connected simple graphs on `V` equals `labeledConnectedCount (Fintype.card V)`. -/
theorem card_connected_simpleGraph_eq_labeledConnectedCount (V : Type*) [Fintype V]
    [Fintype {G : SimpleGraph V // G.Connected}] :
    Fintype.card {G : SimpleGraph V // G.Connected} = labeledConnectedCount (Fintype.card V) := by
  rw [Fintype.card_eq_nat_card, natCard_connected_simpleGraph_eq_labeledConnectedCount]

/-- There are no connected simple graphs on `0` vertices because connectedness requires a nonempty
vertex set. -/
@[simp]
theorem labeledConnectedCount_zero : labeledConnectedCount 0 = 0 := by
  rw [labeledConnectedCount_def]
  have : IsEmpty {G : SimpleGraph (Fin 0) // G.Connected} :=
    ⟨fun G ↦ IsEmpty.false G.property.nonempty.some⟩
  exact Nat.card_eq_zero.mpr (Or.inl this)

/-- There is a unique connected simple graph on `1` vertex. -/
@[simp]
theorem labeledConnectedCount_one : labeledConnectedCount 1 = 1 := by
  rw [labeledConnectedCount_def]
  have : Unique {G : SimpleGraph (Fin 1) // G.Connected} :=
    { default := ⟨⊤, connected_top⟩
      uniq := fun G ↦ Subtype.ext (by ext u v; simp [Subsingleton.elim u v]) }
  exact Nat.card_unique

/-- For every `n ≥ 1`, there is at least one connected simple graph on `n` vertices (witnessed by
the complete graph `⊤`). -/
theorem labeledConnectedCount_pos {n : ℕ} (hn : 1 ≤ n) : 0 < labeledConnectedCount n := by
  rw [labeledConnectedCount_def]
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nonempty {G : SimpleGraph (Fin n) // G.Connected} := ⟨⟨⊤, connected_top⟩⟩
  exact Nat.card_pos

/-- The number of labeled connected simple graphs on `n` vertices is at most `2 ^ n.choose 2`. -/
theorem labeledConnectedCount_le_two_pow_choose_two (n : ℕ) :
    labeledConnectedCount n ≤ 2 ^ n.choose 2 := by
  classical
  rw [labeledConnectedCount_def, ← card_simpleGraph_fin, ← Fintype.card_eq_nat_card]
  exact Fintype.card_subtype_le _

/-- For every `n ≥ 2`, strictly fewer than all `2 ^ n.choose 2` simple graphs on `n` vertices are
connected (witnessed by the disconnected edgeless graph `⊥`). -/
theorem labeledConnectedCount_lt_two_pow_choose_two {n : ℕ} (hn : 2 ≤ n) :
    labeledConnectedCount n < 2 ^ n.choose 2 := by
  classical
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  rw [labeledConnectedCount_def, ← card_simpleGraph_fin, ← Fintype.card_eq_nat_card]
  exact Fintype.card_subtype_lt (x := (⊥ : SimpleGraph (Fin n))) not_connected_bot

/-! ### Wilf's Rooted Connected-Component Decomposition Bijection -/

/-- Wilf's rooted connected-component decomposition bijection: a rooted simple graph `(v, G)` on
a finite vertex type `V` is uniquely determined by the vertex set `S` of the connected component of
`v`, the root `v ∈ S`, the connected induced subgraph on `S`, and the arbitrary induced subgraph on
the complement `{w : V // w ∉ S}`. -/
noncomputable def rootedSimpleGraphEquiv (V : Type*) [Fintype V] :
    V × SimpleGraph V ≃
      Σ S : Finset V,
        {v : V // v ∈ S} × {H : SimpleGraph S // H.Connected} ×
          SimpleGraph {w : V // w ∉ S} := by
  classical
  refine
    { toFun := fun ⟨v, G⟩ ↦
        let S : Finset V := Finset.univ.filter (G.Reachable v)
        have hconn : (G.induce (S : Set V)).Connected := by
          have : Nonempty (S : Set V) := ⟨⟨v, by simp [S]⟩⟩
          refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
          have hrx : G.Reachable v x := (Finset.mem_filter.mp hx).2
          have hry : G.Reachable v y := (Finset.mem_filter.mp hy).2
          obtain ⟨p⟩ : G.Reachable x y := hrx.symm.trans hry
          have hmem : ∀ z ∈ p.support, z ∈ (S : Set V) := fun z hz ↦ by
            simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hrx.trans ⟨p.takeUntil z hz⟩
          exact ⟨p.induce (S : Set V) hmem⟩
        ⟨S, ⟨v, by simp [S]⟩, ⟨G.induce (S : Set V), hconn⟩, G.induce {w : V | w ∉ S}⟩
      invFun := fun ⟨S, v, G₁, G₂⟩ ↦
        (v.val,
          { Adj := fun x y ↦
              (∃ (hx : x ∈ S) (hy : y ∈ S), G₁.val.Adj ⟨x, hx⟩ ⟨y, hy⟩) ∨
              (∃ (hx : x ∉ S) (hy : y ∉ S), G₂.Adj ⟨x, hx⟩ ⟨y, hy⟩)
            symm := ⟨fun _ _ h ↦ h.elim
              (fun ⟨hx, hy, hadj⟩ ↦ Or.inl ⟨hy, hx, hadj.symm⟩)
              (fun ⟨hx, hy, hadj⟩ ↦ Or.inr ⟨hy, hx, hadj.symm⟩)⟩
            loopless := ⟨fun _ h ↦ h.elim
              (fun ⟨_, _, hadj⟩ ↦ hadj.ne rfl)
              (fun ⟨_, _, hadj⟩ ↦ hadj.ne rfl)⟩ })
      left_inv := fun ⟨v, G⟩ ↦ ?_
      right_inv := fun ⟨S, v, G₁, G₂⟩ ↦ ?_ }
  · refine Prod.ext rfl ?_
    ext x y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, induce_adj]
    by_cases hx : G.Reachable v x <;> by_cases hy : G.Reachable v y
    · exact ⟨by rintro (⟨_, _, h⟩ | ⟨h, _, _⟩); exacts [h, (h hx).elim],
        fun h ↦ Or.inl ⟨hx, hy, h⟩⟩
    · exact ⟨by rintro (⟨_, h, _⟩ | ⟨h, _, _⟩); exacts [(hy h).elim, (h hx).elim],
        fun hxy ↦ (hy (hx.trans hxy.reachable)).elim⟩
    · exact ⟨by rintro (⟨h, _, _⟩ | ⟨_, h, _⟩); exacts [(hx h).elim, (h hy).elim],
        fun hxy ↦ (hx (hy.trans hxy.symm.reachable)).elim⟩
    · exact ⟨by rintro (⟨h, _, _⟩ | ⟨_, _, h⟩); exacts [(hx h).elim, h],
        fun h ↦ Or.inr ⟨hx, hy, h⟩⟩
  · set G : SimpleGraph V :=
      { Adj := fun x y ↦
          (∃ (hx : x ∈ S) (hy : y ∈ S), G₁.val.Adj ⟨x, hx⟩ ⟨y, hy⟩) ∨
          (∃ (hx : x ∉ S) (hy : y ∉ S), G₂.Adj ⟨x, hx⟩ ⟨y, hy⟩)
        symm := ⟨fun _ _ h ↦ h.elim
          (fun ⟨hx, hy, hadj⟩ ↦ Or.inl ⟨hy, hx, hadj.symm⟩)
          (fun ⟨hx, hy, hadj⟩ ↦ Or.inr ⟨hy, hx, hadj.symm⟩)⟩
        loopless := ⟨fun _ h ↦ h.elim
          (fun ⟨_, _, hadj⟩ ↦ hadj.ne rfl)
          (fun ⟨_, _, hadj⟩ ↦ hadj.ne rfl)⟩ }
    have hS : Finset.univ.filter (G.Reachable v.val) = S := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨p⟩ ↦ ?_, fun hw ↦ ?_⟩
      · have hwalk : ∀ {a b : V} (q : G.Walk a b), a ∈ S → b ∈ S := by
          intro a b q
          induction q with
          | nil => exact id
          | cons hadj _ ih =>
            exact fun ha ↦ hadj.elim (fun ⟨_, hb, _⟩ ↦ ih hb) (fun ⟨hna, _, _⟩ ↦ (hna ha).elim)
        exact hwalk p v.property
      · let f : G₁.val →g G :=
          { toFun := Subtype.val
            map_rel' := fun {a b} h ↦ Or.inl ⟨a.property, b.property, h⟩ }
        obtain ⟨p⟩ : G₁.val.Reachable v ⟨w, hw⟩ := G₁.property v ⟨w, hw⟩
        exact ⟨p.map f⟩
    have hEq : ∀ (T : Finset V) (hT : T = S)
        (v' : {w : V // w ∈ T}) (H₁ : {H : SimpleGraph T // H.Connected})
        (H₂ : SimpleGraph {w : V // w ∉ T}),
        v'.val = v.val →
        (∀ (x y : V) (hx : x ∈ T) (hy : y ∈ T),
          H₁.val.Adj ⟨x, hx⟩ ⟨y, hy⟩ ↔ G₁.val.Adj ⟨x, hT ▸ hx⟩ ⟨y, hT ▸ hy⟩) →
        (∀ (x y : V) (hx : x ∉ T) (hy : y ∉ T),
          H₂.Adj ⟨x, hx⟩ ⟨y, hy⟩ ↔ G₂.Adj ⟨x, hT ▸ hx⟩ ⟨y, hT ▸ hy⟩) →
        (⟨T, v', H₁, H₂⟩ : Σ U : Finset V,
          {w : V // w ∈ U} × {H : SimpleGraph U // H.Connected} × SimpleGraph {w : V // w ∉ U}) =
          ⟨S, v, G₁, G₂⟩ := by
      rintro T rfl v' H₁ H₂ hv hH₁ hH₂
      refine congrArg (Sigma.mk T) (Prod.ext (Subtype.ext hv) (Prod.ext ?_ ?_))
      · exact Subtype.ext (by ext ⟨x, hx⟩ ⟨y, hy⟩; exact hH₁ x y hx hy)
      · ext ⟨x, hx⟩ ⟨y, hy⟩; exact hH₂ x y hx hy
    refine hEq _ hS _ _ _ rfl ?_ ?_
    · intro x y hx hy
      have hxS : x ∈ S := hS ▸ hx
      have hyS : y ∈ S := hS ▸ hy
      exact ⟨by rintro (⟨_, _, h⟩ | ⟨h, _, _⟩); exacts [h, (h hxS).elim],
        fun h ↦ Or.inl ⟨hxS, hyS, h⟩⟩
    · intro x y hx hy
      have hxS : x ∉ S := hS ▸ hx
      have hyS : y ∉ S := hS ▸ hy
      exact ⟨by rintro (⟨h, _, _⟩ | ⟨_, _, h⟩); exacts [(hxS h).elim, h],
        fun h ↦ Or.inr ⟨hxS, hyS, h⟩⟩

@[simp]
theorem mem_rootedSimpleGraphEquiv_fst_iff {V : Type*} [Fintype V]
    (v w : V) (G : SimpleGraph V) :
    w ∈ (rootedSimpleGraphEquiv V (v, G)).1 ↔ G.Reachable v w := by
  classical
  simp [rootedSimpleGraphEquiv]

@[simp]
theorem rootedSimpleGraphEquiv_apply_root {V : Type*} [Fintype V]
    (v : V) (G : SimpleGraph V) :
    ((rootedSimpleGraphEquiv V (v, G)).2.1 : V) = v :=
  rfl

@[simp]
theorem rootedSimpleGraphEquiv_symm_apply_fst {V : Type*} [Fintype V]
    (x : Σ S : Finset V,
      {v : V // v ∈ S} × {H : SimpleGraph S // H.Connected} × SimpleGraph {w : V // w ∉ S}) :
    ((rootedSimpleGraphEquiv V).symm x).1 = x.2.1.val :=
  rfl

@[simp]
theorem rootedSimpleGraphEquiv_symm_apply_snd_adj {V : Type*} [Fintype V]
    (x : Σ S : Finset V,
      {v : V // v ∈ S} × {H : SimpleGraph S // H.Connected} × SimpleGraph {w : V // w ∉ S})
    (u w : V) :
    ((rootedSimpleGraphEquiv V).symm x).2.Adj u w ↔
      (∃ (hu : u ∈ x.1) (hw : w ∈ x.1), x.2.2.1.val.Adj ⟨u, hu⟩ ⟨w, hw⟩) ∨
      (∃ (hu : u ∉ x.1) (hw : w ∉ x.1), x.2.2.2.Adj ⟨u, hu⟩ ⟨w, hw⟩) :=
  Iff.rfl

/-! ### Wilf's Recurrence and Uniqueness -/

/-- Wilf's rooted connected-component recurrence in `ℕ`, summed over `Finset.range (r + 1)`. -/
theorem sum_range_choose_mul_labeledConnectedCount_mul_two_pow (r : ℕ) :
    ∑ k ∈ Finset.range (r + 1),
        r.choose k * k * labeledConnectedCount k * 2 ^ (r - k).choose 2 =
      r * 2 ^ r.choose 2 := by
  classical
  have hcard : Nat.card (Fin r × SimpleGraph (Fin r)) =
      Nat.card (Σ S : Finset (Fin r),
        {v : Fin r // v ∈ S} × {H : SimpleGraph S // H.Connected} ×
          SimpleGraph {w : Fin r // w ∉ S}) :=
    Nat.card_congr (rootedSimpleGraphEquiv (Fin r))
  have hlhs : Nat.card (Fin r × SimpleGraph (Fin r)) = r * 2 ^ r.choose 2 := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin, natCard_simpleGraph,
      Fintype.card_fin]
  have hrhs : Nat.card (Σ S : Finset (Fin r),
        {v : Fin r // v ∈ S} × {H : SimpleGraph S // H.Connected} ×
          SimpleGraph {w : Fin r // w ∉ S}) =
      ∑ S : Finset (Fin r),
        S.card * labeledConnectedCount S.card * 2 ^ (r - S.card).choose 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe,
      card_connected_simpleGraph_eq_labeledConnectedCount, Fintype.card_coe, card_simpleGraph]
    have hcompl : Fintype.card {w : Fin r // w ∉ S} = r - S.card := by
      have hcard_c : Fintype.card {w : Fin r // w ∉ S} = Sᶜ.card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun ⟨w, hw⟩ ↦ ⟨w, Finset.mem_compl.mpr hw⟩
            invFun := fun ⟨w, hw⟩ ↦ ⟨w, Finset.mem_compl.mp hw⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [hcard_c, Finset.card_compl, Fintype.card_fin]
    rw [hcompl, mul_assoc]
  have hgroup :
      (∑ S : Finset (Fin r),
          S.card * labeledConnectedCount S.card * 2 ^ (r - S.card).choose 2) =
        ∑ k ∈ Finset.range (r + 1),
          r.choose k * k * labeledConnectedCount k * 2 ^ (r - k).choose 2 := by
    have hfib := (Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Finset (Fin r)))) (t := Finset.range (r + 1))
      (g := Finset.card)
      (f := fun S : Finset (Fin r) ↦
        S.card * labeledConnectedCount S.card * 2 ^ (r - S.card).choose 2)
      (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        simpa using Finset.card_le_univ S)))).symm
    rw [hfib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfilt : Finset.univ.filter (fun S : Finset (Fin r) ↦ S.card = k) =
        (Finset.univ : Finset (Fin r)).powersetCard k := by
      ext S; simp [Finset.mem_powersetCard]
    calc ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin r) ↦ S.card = k),
            S.card * labeledConnectedCount S.card * 2 ^ (r - S.card).choose 2
        = ∑ _S ∈ Finset.univ.filter (fun S : Finset (Fin r) ↦ S.card = k),
            k * labeledConnectedCount k * 2 ^ (r - k).choose 2 :=
          Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]
      _ = r.choose k * k * labeledConnectedCount k * 2 ^ (r - k).choose 2 := by
          rw [Finset.sum_const, smul_eq_mul, hfilt, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin]
          ring
  rw [← hgroup, ← hrhs, ← hcard, hlhs]

/-- Wilf's rooted connected-component recurrence in `ℕ`, summed over `Finset.Icc 1 r`. -/
theorem sum_choose_mul_labeledConnectedCount_mul_two_pow (r : ℕ) :
    ∑ k ∈ Finset.Icc 1 r,
        r.choose k * k * labeledConnectedCount k * 2 ^ (r - k).choose 2 =
      r * 2 ^ r.choose 2 := by
  rw [← sum_range_choose_mul_labeledConnectedCount_mul_two_pow r]
  have hsplit : Finset.range (r + 1) = insert 0 (Finset.Icc 1 r) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hnotmem : (0 : ℕ) ∉ Finset.Icc 1 r := by simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert hnotmem]
  simp

private lemma sum_Icc_one_split (f : ℕ → ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ∑ k ∈ Finset.Icc 1 r, f k = f r + ∑ k ∈ Finset.Icc 1 (r - 1), f k := by
  have hsplit : Finset.Icc 1 r = insert r (Finset.Icc 1 (r - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : r ∉ Finset.Icc 1 (r - 1) := by simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert hnotmem]

/-- Separated `ℕ`-form of Wilf's recurrence isolating the leading term `r * labeledConnectedCount r`
for `1 ≤ r`. -/
theorem mul_labeledConnectedCount_add_sum_eq {r : ℕ} (hr : 1 ≤ r) :
    r * labeledConnectedCount r +
        ∑ k ∈ Finset.Icc 1 (r - 1),
          r.choose k * k * labeledConnectedCount k * 2 ^ (r - k).choose 2 =
      r * 2 ^ r.choose 2 := by
  have h := sum_choose_mul_labeledConnectedCount_mul_two_pow r
  rw [sum_Icc_one_split _ hr, Nat.choose_self, one_mul, Nat.sub_self,
    Nat.choose_zero_succ, pow_zero, mul_one] at h
  exact h

/-- Wilf's explicit recurrence for `SimpleGraph.labeledConnectedCount r` over any field of
characteristic zero, for all `1 ≤ r`. -/
theorem cast_labeledConnectedCount_recurrence {K : Type*} [Field K] [CharZero K]
    {r : ℕ} (hr : 1 ≤ r) :
    (labeledConnectedCount r : K) =
      (2 : K) ^ r.choose 2 -
        (r : K)⁻¹ * ∑ k ∈ Finset.Icc 1 (r - 1),
          (k : K) * (r.choose k : K) * (2 : K) ^ (r - k).choose 2 *
            (labeledConnectedCount k : K) := by
  have hr_ne : (r : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set S : K := ∑ k ∈ Finset.Icc 1 (r - 1),
    (k : K) * (r.choose k : K) * (2 : K) ^ (r - k).choose 2 * (labeledConnectedCount k : K)
  have hnat : ((r * labeledConnectedCount r +
      ∑ k ∈ Finset.Icc 1 (r - 1),
        r.choose k * k * labeledConnectedCount k * 2 ^ (r - k).choose 2 : ℕ) : K) =
      ((r * 2 ^ r.choose 2 : ℕ) : K) := by
    exact_mod_cast mul_labeledConnectedCount_add_sum_eq hr
  push_cast at hnat
  have hsum : (∑ k ∈ Finset.Icc 1 (r - 1),
      (r.choose k : K) * (k : K) * (labeledConnectedCount k : K) * (2 : K) ^ (r - k).choose 2) =
      S := Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum] at hnat
  have hsub : (r : K) * (labeledConnectedCount r : K) = (r : K) * (2 : K) ^ r.choose 2 - S :=
    eq_sub_of_add_eq hnat
  calc (labeledConnectedCount r : K)
      = (r : K)⁻¹ * ((r : K) * (labeledConnectedCount r : K)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hr_ne, one_mul]
    _ = (r : K)⁻¹ * ((r : K) * (2 : K) ^ r.choose 2 - S) := by rw [hsub]
    _ = (2 : K) ^ r.choose 2 - (r : K)⁻¹ * S := by
        rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hr_ne, one_mul]

/-- Uniqueness of the natural-number sequence satisfying Wilf's recurrence with `c 0 = 0`. -/
theorem eq_labeledConnectedCount_of_wilf_recurrence {c : ℕ → ℕ}
    (h0 : c 0 = 0)
    (hrec : ∀ r ≥ 1,
      ∑ k ∈ Finset.Icc 1 r, r.choose k * k * c k * 2 ^ (r - k).choose 2 = r * 2 ^ r.choose 2)
    (n : ℕ) : c n = labeledConnectedCount n := by
  induction n using Nat.strong_induction_on with
  | ind r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · simp [h0]
    · have hc := hrec r hr_pos
      rw [sum_Icc_one_split _ hr_pos, Nat.choose_self, one_mul, Nat.sub_self,
        Nat.choose_zero_succ, pow_zero, mul_one] at hc
      have hsum_eq :
          ∑ k ∈ Finset.Icc 1 (r - 1), r.choose k * k * c k * 2 ^ (r - k).choose 2 =
            ∑ k ∈ Finset.Icc 1 (r - 1),
              r.choose k * k * labeledConnectedCount k * 2 ^ (r - k).choose 2 :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [ih k (by have := (Finset.mem_Icc.mp hk).2; omega)]
      rw [hsum_eq] at hc
      have hstd := mul_labeledConnectedCount_add_sum_eq hr_pos
      exact Nat.mul_left_cancel hr_pos (by omega)

/-- Uniqueness of a field-valued sequence satisfying Wilf's explicit recurrence over a field of
characteristic zero with `c 0 = 0`. -/
theorem eq_cast_labeledConnectedCount_of_recurrence {K : Type*} [Field K] [CharZero K]
    {c : ℕ → K} (h0 : c 0 = 0)
    (hrec : ∀ r ≥ 1,
      c r = (2 : K) ^ r.choose 2 -
        (r : K)⁻¹ * ∑ k ∈ Finset.Icc 1 (r - 1),
          (k : K) * (r.choose k : K) * (2 : K) ^ (r - k).choose 2 * c k)
    (n : ℕ) : c n = (labeledConnectedCount n : K) := by
  induction n using Nat.strong_induction_on with
  | ind r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · simp [h0]
    · rw [hrec r hr_pos, cast_labeledConnectedCount_recurrence hr_pos]
      congr 2
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ih k (by have := (Finset.mem_Icc.mp hk).2; omega)]

/-! ### Concrete Small-Order Evaluations (OEIS A001187) -/

private lemma mul_labeledConnectedCount_add_sum_eq_list {r : ℕ} (hr : 1 ≤ r) (l : List ℕ)
    (hl : Finset.Icc 1 (r - 1) = l.toFinset) (hnd : l.Nodup) :
    r * labeledConnectedCount r +
        (l.map fun k ↦ r.choose k * k * labeledConnectedCount k * 2 ^ (r - k).choose 2).sum =
      r * 2 ^ r.choose 2 := by
  have h := mul_labeledConnectedCount_add_sum_eq hr
  rwa [hl, List.sum_toFinset _ hnd] at h

/-- There is `1` labeled connected simple graph on `2` vertices (`K₂`). -/
theorem labeledConnectedCount_two : labeledConnectedCount 2 = 1 := by
  have h := mul_labeledConnectedCount_add_sum_eq_list (r := 2) (by decide) [1]
    (by decide) (by decide)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labeledConnectedCount_one,
    Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ] at h
  norm_num at h; omega

/-- There are `4` labeled connected simple graphs on `3` vertices. -/
theorem labeledConnectedCount_three : labeledConnectedCount 3 = 4 := by
  have h := mul_labeledConnectedCount_add_sum_eq_list (r := 3) (by decide) [1, 2]
    (by decide) (by decide)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labeledConnectedCount_one,
    labeledConnectedCount_two, Nat.choose_succ_succ, Nat.choose_zero_right,
    Nat.choose_zero_succ] at h
  norm_num at h; omega

/-- There are `38` labeled connected simple graphs on `4` vertices. -/
theorem labeledConnectedCount_four : labeledConnectedCount 4 = 38 := by
  have h := mul_labeledConnectedCount_add_sum_eq_list (r := 4) (by decide) [1, 2, 3]
    (by decide) (by decide)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labeledConnectedCount_one,
    labeledConnectedCount_two, labeledConnectedCount_three, Nat.choose_succ_succ,
    Nat.choose_zero_right, Nat.choose_zero_succ] at h
  norm_num at h; omega

/-- There are `728` labeled connected simple graphs on `5` vertices. -/
theorem labeledConnectedCount_five : labeledConnectedCount 5 = 728 := by
  have h := mul_labeledConnectedCount_add_sum_eq_list (r := 5) (by decide) [1, 2, 3, 4]
    (by decide) (by decide)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labeledConnectedCount_one,
    labeledConnectedCount_two, labeledConnectedCount_three, labeledConnectedCount_four,
    Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ] at h
  norm_num at h; omega

/-- There are `26704` labeled connected simple graphs on `6` vertices. -/
theorem labeledConnectedCount_six : labeledConnectedCount 6 = 26704 := by
  have h := mul_labeledConnectedCount_add_sum_eq_list (r := 6) (by decide) [1, 2, 3, 4, 5]
    (by decide) (by decide)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, labeledConnectedCount_one,
    labeledConnectedCount_two, labeledConnectedCount_three, labeledConnectedCount_four,
    labeledConnectedCount_five, Nat.choose_succ_succ, Nat.choose_zero_right,
    Nat.choose_zero_succ] at h
  norm_num at h; omega

end SimpleGraph
