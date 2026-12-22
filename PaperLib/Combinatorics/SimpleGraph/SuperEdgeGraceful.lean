module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Int.Interval

import Mathlib.Algebra.BigOperators.Fin
import PaperLib.Combinatorics.OrderedGraph.Basic

/-!
# Super Edge-Graceful Labelings of Simple Graphs

This module develops super edge-graceful labelings of finite simple graphs on canonical
`SimpleGraph` and `G.edgeSet → ℤ` carriers. Given a finite simple graph `G = (V, E)`, an integer
edge labeling `f : G.edgeSet → ℤ` induces a vertex labeling `f^* : V → ℤ` by summing incident
edge labels:
$$f^*(v) = \sum_{u \in N_G(v)} f(\{v, u\}).$$
The labeling `f` is *super edge-graceful* when `f` bijects `G.edgeSet` onto the symmetric integer
target set `T(|E(G)|)` and `f^*` bijects `V` onto `T(|V(G)|)`, where `T(m)` is
`{0, ±1, ..., ±(m - 1)/2}` for odd `m` and `{±1, ..., ±m/2}` for even `m`.

## Main declarations

* `SimpleGraph.superEdgeGracefulTargetFinset`, `SimpleGraph.superEdgeGracefulTargetSet`,
  `SimpleGraph.mem_superEdgeGracefulTargetFinset_iff`,
  `SimpleGraph.card_superEdgeGracefulTargetFinset`,
  `SimpleGraph.neg_mem_superEdgeGracefulTargetFinset_iff`,
  `SimpleGraph.zero_mem_superEdgeGracefulTargetFinset_iff`,
  `SimpleGraph.sum_superEdgeGracefulTargetFinset_eq_zero`,
  `SimpleGraph.superEdgeGracefulTargetFinset_eq_insert_zero_of_odd`: symmetric integer target sets
  `T(m)`, cardinality, symmetry, zero-sum, and odd-to-even insertion decomposition.
* `SimpleGraph.inducedVertexLabel`, `SimpleGraph.inducedVertexLabel_def`,
  `SimpleGraph.inducedVertexLabel_neg`, `SimpleGraph.inducedVertexLabel_pullback_iso`,
  `SimpleGraph.sum_inducedVertexLabel_eq_two_mul_sum_edgeFinset`: induced vertex labelings,
  linearity, isomorphism equivariance, and the handshaking sum identity.
* `SimpleGraph.IsSuperEdgeGracefulLabeling`, `SimpleGraph.isSuperEdgeGracefulLabeling_def`,
  `SimpleGraph.isSuperEdgeGracefulLabeling_iff`, `SimpleGraph.IsSuperEdgeGracefulLabeling.neg`,
  `SimpleGraph.IsSuperEdgeGracefulLabeling.of_bijOn_finset`,
  `SimpleGraph.IsSuperEdgeGracefulLabeling.pullback_iso`, `SimpleGraph.IsSuperEdgeGraceful`,
  `SimpleGraph.isSuperEdgeGraceful_def`, `SimpleGraph.isSuperEdgeGraceful_iff`,
  `SimpleGraph.Iso.isSuperEdgeGraceful_iff`, `SimpleGraph.isSuperEdgeGraceful_bot_iff`:
  super edge-graceful labelings and graphs, negation symmetry, isomorphism invariance, and the
  edgeless classification.
* `SimpleGraph.pathToCycleEdgeLabeling`,
  `SimpleGraph.isSuperEdgeGraceful_cycleGraph_of_isSuperEdgeGraceful_pathGraph`: closing an odd
  super edge-graceful path `P_n` (`n ≥ 3`) with a `0`-labeled edge into a super edge-graceful
  cycle `C_n`.
* Concrete witnesses: `SimpleGraph.isSuperEdgeGraceful_pathGraph_one`,
  `SimpleGraph.not_isSuperEdgeGraceful_pathGraph_two`,
  `SimpleGraph.isSuperEdgeGraceful_pathGraph_three`,
  `SimpleGraph.not_isSuperEdgeGraceful_pathGraph_four`,
  `SimpleGraph.isSuperEdgeGraceful_cycleGraph_one`,
  `SimpleGraph.not_isSuperEdgeGraceful_cycleGraph_two`,
  `SimpleGraph.isSuperEdgeGraceful_cycleGraph_three`.

## References

* Sylwia Cichacz, Dalibor Froncek, Wenjie Xu, *Super edge-graceful paths*, arXiv:0804.3640
  (2008) (source licensed under CC BY 3.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Symmetric Integer Target Sets -/

section TargetSet

/-- The symmetric integer target finset `T(m)` of cardinality `m`:
`{0, ±1, ..., ±(m - 1)/2}` when `m` is odd, and `{±1, ..., ±m/2}` when `m` is even. -/
def superEdgeGracefulTargetFinset (m : ℕ) : Finset ℤ :=
  if Odd m then Finset.Icc (-((m / 2 : ℕ) : ℤ)) ((m / 2 : ℕ) : ℤ)
  else (Finset.Icc (-((m / 2 : ℕ) : ℤ)) ((m / 2 : ℕ) : ℤ)).erase 0

lemma superEdgeGracefulTargetFinset_def (m : ℕ) :
    superEdgeGracefulTargetFinset m =
      if Odd m then Finset.Icc (-((m / 2 : ℕ) : ℤ)) ((m / 2 : ℕ) : ℤ)
      else (Finset.Icc (-((m / 2 : ℕ) : ℤ)) ((m / 2 : ℕ) : ℤ)).erase 0 := rfl

/-- The symmetric integer target set `T(m) : Set ℤ`. -/
def superEdgeGracefulTargetSet (m : ℕ) : Set ℤ :=
  (superEdgeGracefulTargetFinset m : Set ℤ)

lemma superEdgeGracefulTargetSet_def (m : ℕ) :
    superEdgeGracefulTargetSet m = (superEdgeGracefulTargetFinset m : Set ℤ) := rfl

@[simp, grind =]
lemma mem_superEdgeGracefulTargetFinset_iff {m : ℕ} {x : ℤ} :
    x ∈ superEdgeGracefulTargetFinset m ↔
      -((m / 2 : ℕ) : ℤ) ≤ x ∧ x ≤ ((m / 2 : ℕ) : ℤ) ∧ (Odd m ∨ x ≠ 0) := by
  rw [superEdgeGracefulTargetFinset_def]
  split_ifs with hm
  · simp [hm]
  · simp only [Finset.mem_erase, Finset.mem_Icc, hm, false_or]
    tauto

@[simp, grind =]
lemma mem_superEdgeGracefulTargetSet_iff {m : ℕ} {x : ℤ} :
    x ∈ superEdgeGracefulTargetSet m ↔ x ∈ superEdgeGracefulTargetFinset m := Iff.rfl

/-- The target finset `T(m)` has cardinality `m`. -/
@[simp]
theorem card_superEdgeGracefulTargetFinset (m : ℕ) :
    #(superEdgeGracefulTargetFinset m) = m := by
  rw [superEdgeGracefulTargetFinset_def]
  split_ifs with hm
  · rw [Int.card_Icc]
    obtain ⟨k, rfl⟩ := hm
    omega
  · have hmem : (0 : ℤ) ∈ Finset.Icc (-((m / 2 : ℕ) : ℤ)) ((m / 2 : ℕ) : ℤ) :=
      Finset.mem_Icc.mpr ⟨by have := Int.natCast_nonneg (m / 2); omega, Int.natCast_nonneg (m / 2)⟩
    rw [Finset.card_erase_of_mem hmem, Int.card_Icc]
    rw [Nat.not_odd_iff_even] at hm
    obtain ⟨k, rfl⟩ := hm
    omega

/-- The target set `T(m)` has `Set.ncard` equal to `m`. -/
@[simp]
theorem ncard_superEdgeGracefulTargetSet (m : ℕ) :
    (superEdgeGracefulTargetSet m).ncard = m := by
  rw [superEdgeGracefulTargetSet_def, Set.ncard_coe_finset, card_superEdgeGracefulTargetFinset]

/-- Membership in `T(m)` is invariant under integer negation. -/
theorem neg_mem_superEdgeGracefulTargetFinset_iff {m : ℕ} {x : ℤ} :
    -x ∈ superEdgeGracefulTargetFinset m ↔ x ∈ superEdgeGracefulTargetFinset m := by
  simp only [mem_superEdgeGracefulTargetFinset_iff, ne_eq, neg_eq_zero]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by omega, by omega, h3⟩

/-- Membership in `T(m) : Set ℤ` is invariant under integer negation. -/
theorem neg_mem_superEdgeGracefulTargetSet_iff {m : ℕ} {x : ℤ} :
    -x ∈ superEdgeGracefulTargetSet m ↔ x ∈ superEdgeGracefulTargetSet m :=
  neg_mem_superEdgeGracefulTargetFinset_iff

/-- Zero belongs to `T(m)` if and only if `m` is odd. -/
theorem zero_mem_superEdgeGracefulTargetFinset_iff {m : ℕ} :
    (0 : ℤ) ∈ superEdgeGracefulTargetFinset m ↔ Odd m := by
  rw [mem_superEdgeGracefulTargetFinset_iff]
  have h0 : (0 : ℤ) ≤ ((m / 2 : ℕ) : ℤ) := Int.natCast_nonneg (m / 2)
  exact ⟨fun ⟨_, _, h⟩ ↦ h.resolve_right (by omega), fun h ↦ ⟨by omega, h0, Or.inl h⟩⟩

/-- Zero belongs to `T(m) : Set ℤ` if and only if `m` is odd. -/
theorem zero_mem_superEdgeGracefulTargetSet_iff {m : ℕ} :
    (0 : ℤ) ∈ superEdgeGracefulTargetSet m ↔ Odd m :=
  zero_mem_superEdgeGracefulTargetFinset_iff

/-- Integer negation restricts to a bijection from `T(m)` onto itself. -/
theorem bijOn_neg_superEdgeGracefulTargetSet (m : ℕ) :
    Set.BijOn Neg.neg (superEdgeGracefulTargetSet m) (superEdgeGracefulTargetSet m) := by
  refine ⟨fun x hx ↦ neg_mem_superEdgeGracefulTargetSet_iff.mpr hx,
    fun x _ y _ hxy ↦ neg_injective hxy, fun x hx ↦ ?_⟩
  exact ⟨-x, neg_mem_superEdgeGracefulTargetSet_iff.mpr hx, neg_neg x⟩

/-- The elements of `T(m)` sum to `0` for every `m : ℕ`. -/
@[simp]
theorem sum_superEdgeGracefulTargetFinset_eq_zero (m : ℕ) :
    ∑ x ∈ superEdgeGracefulTargetFinset m, x = 0 := by
  have hsum : ∑ x ∈ superEdgeGracefulTargetFinset m, (-x) =
      ∑ x ∈ superEdgeGracefulTargetFinset m, x := by
    refine Finset.sum_bij (fun x _ ↦ -x) ?_ ?_ ?_ ?_
    · intro x hx
      exact neg_mem_superEdgeGracefulTargetFinset_iff.mpr hx
    · intro x _ y _ hxy
      exact neg_injective hxy
    · intro y hy
      exact ⟨-y, neg_mem_superEdgeGracefulTargetSet_iff.mpr hy, neg_neg y⟩
    · intro x _
      rfl
  rw [Finset.sum_neg_distrib] at hsum
  omega

/-- For odd `n`, `T(n)` is obtained from `T(n - 1)` by inserting `0`. -/
theorem superEdgeGracefulTargetFinset_eq_insert_zero_of_odd {n : ℕ} (hn : Odd n) :
    superEdgeGracefulTargetFinset n = insert 0 (superEdgeGracefulTargetFinset (n - 1)) := by
  ext x
  simp only [mem_superEdgeGracefulTargetFinset_iff, Finset.mem_insert]
  obtain ⟨k, rfl⟩ := hn
  have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
  have hnotodd : ¬Odd (2 * k + 1 - 1) := by
    rw [Nat.add_sub_cancel]
    exact Nat.not_odd_iff_even.mpr ⟨k, two_mul k⟩
  have hdiv : (2 * k + 1) / 2 = (2 * k + 1 - 1) / 2 := by omega
  simp only [hodd, true_or, and_true, hnotodd, false_or, hdiv]
  omega

@[simp]
lemma superEdgeGracefulTargetFinset_zero : superEdgeGracefulTargetFinset 0 = ∅ := by
  have h0 : ¬Odd 0 := by decide
  have hdiv : ((0 / 2 : ℕ) : ℤ) = 0 := rfl
  ext x
  simp only [mem_superEdgeGracefulTargetFinset_iff, h0, false_or, hdiv, Finset.notMem_empty,
    iff_false, not_and]
  omega

@[simp]
lemma superEdgeGracefulTargetFinset_one : superEdgeGracefulTargetFinset 1 = {0} := by
  have h1 : Odd 1 := ⟨0, rfl⟩
  have hdiv : ((1 / 2 : ℕ) : ℤ) = 0 := rfl
  ext x
  simp only [mem_superEdgeGracefulTargetFinset_iff, h1, true_or, and_true, hdiv,
    Finset.mem_singleton]
  omega

@[simp]
lemma superEdgeGracefulTargetFinset_two : superEdgeGracefulTargetFinset 2 = {-1, 1} := by
  have h2 : ¬Odd 2 := by decide
  have hdiv : ((2 / 2 : ℕ) : ℤ) = 1 := rfl
  ext x
  simp only [mem_superEdgeGracefulTargetFinset_iff, h2, false_or, hdiv, Finset.mem_insert,
    Finset.mem_singleton]
  omega

@[simp]
lemma superEdgeGracefulTargetFinset_three : superEdgeGracefulTargetFinset 3 = {-1, 0, 1} := by
  have h3 : Odd 3 := ⟨1, rfl⟩
  have hdiv : ((3 / 2 : ℕ) : ℤ) = 1 := rfl
  ext x
  simp only [mem_superEdgeGracefulTargetFinset_iff, h3, true_or, and_true, hdiv, Finset.mem_insert,
    Finset.mem_singleton]
  omega

@[simp]
lemma superEdgeGracefulTargetFinset_four :
    superEdgeGracefulTargetFinset 4 = {-2, -1, 1, 2} := by
  have h4 : ¬Odd 4 := by decide
  have hdiv : ((4 / 2 : ℕ) : ℤ) = 2 := rfl
  ext x
  simp only [mem_superEdgeGracefulTargetFinset_iff, h4, false_or, hdiv, Finset.mem_insert,
    Finset.mem_singleton]
  omega

end TargetSet

/-! ### 2. Induced Vertex Labelings -/

section InducedVertexLabel

variable {V W : Type*}

/-- The vertex labeling `f^* : V → ℤ` induced by an integer edge labeling `f : G.edgeSet → ℤ`,
defined at `v` as the sum of `f` over all edges incident to `v`. -/
def inducedVertexLabel (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (f : G.edgeSet → ℤ) (v : V) : ℤ :=
  ∑ u ∈ (G.neighborFinset v).attach,
    f ⟨s(v, u.val), G.mem_edgeSet.mpr ((G.mem_neighborFinset v u.val).mp u.property)⟩

lemma inducedVertexLabel_def (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (f : G.edgeSet → ℤ) (v : V) :
    G.inducedVertexLabel f v =
      ∑ u ∈ (G.neighborFinset v).attach,
        f ⟨s(v, u.val), G.mem_edgeSet.mpr ((G.mem_neighborFinset v u.val).mp u.property)⟩ := rfl

/-- Rewriting `inducedVertexLabel` as a sum indexed by the subtype `G.neighborSet v`. -/
lemma inducedVertexLabel_eq_sum_neighborSet (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (f : G.edgeSet → ℤ) (v : V) :
    G.inducedVertexLabel f v =
      ∑ u : G.neighborSet v, f ⟨s(v, u.val), G.mem_edgeSet.mpr u.property⟩ := by
  rw [inducedVertexLabel_def]
  refine Finset.sum_bij
    (fun u _ ↦ (⟨u.val, (G.mem_neighborFinset v u.val).mp u.property⟩ : G.neighborSet v))
    ?_ ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro u₁ _ u₂ _ h
    exact Subtype.ext (Subtype.mk.inj h)
  · intro u _
    exact ⟨⟨u.val, (G.mem_neighborFinset v u.val).mpr u.property⟩, Finset.mem_attach _ _, rfl⟩
  · intro _ _
    rfl

/-- Rewriting `inducedVertexLabel` as an indicator sum over `G.edgeFinset`. -/
lemma inducedVertexLabel_eq_sum_edgeFinset (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] (f : G.edgeSet → ℤ) (v : V) :
    G.inducedVertexLabel f v =
      ∑ e ∈ G.edgeFinset.attach,
        if v ∈ e.val then f ⟨e.val, mem_edgeFinset.mp e.property⟩ else 0 := by
  rw [inducedVertexLabel_def, ← Finset.sum_filter]
  refine Finset.sum_bij
    (fun u _ ↦ (⟨s(v, u.val), mem_edgeFinset.mpr (G.mem_edgeSet.mpr
      ((G.mem_neighborFinset v u.val).mp u.property))⟩ : {e // e ∈ G.edgeFinset}))
    ?_ ?_ ?_ ?_
  · intro u _
    exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, Sym2.mem_mk_left v u.val⟩
  · intro u₁ _ u₂ _ h
    exact Subtype.ext (Sym2.congr_right.mp (Subtype.mk.inj h))
  · intro e he
    obtain ⟨_, hv⟩ := Finset.mem_filter.mp he
    rcases e with ⟨e, he_mem⟩
    have hadj : e ∈ G.edgeSet := mem_edgeFinset.mp he_mem
    induction e using Sym2.ind with
    | _ a b =>
      rw [G.mem_edgeSet] at hadj
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · refine ⟨⟨b, (G.mem_neighborFinset v b).mpr hadj⟩, Finset.mem_attach _ _, ?_⟩
        exact Subtype.ext rfl
      · refine ⟨⟨a, (G.mem_neighborFinset v a).mpr hadj.symm⟩, Finset.mem_attach _ _, ?_⟩
        exact Subtype.ext Sym2.eq_swap
  · intro _ _
    rfl

/-- Handshaking sum identity: the sum of induced vertex labels equals twice the sum of all
edge labels. -/
theorem sum_inducedVertexLabel_eq_two_mul_sum_edgeFinset (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (f : G.edgeSet → ℤ) :
    ∑ v : V, G.inducedVertexLabel f v = 2 * ∑ e : G.edgeSet, f e := by
  classical
  simp_rw [inducedVertexLabel_eq_sum_edgeFinset]
  rw [Finset.sum_comm]
  have hterm : ∀ e ∈ G.edgeFinset.attach,
      (∑ v : V, if v ∈ e.val then f ⟨e.val, mem_edgeFinset.mp e.property⟩ else 0) =
        2 * f ⟨e.val, mem_edgeFinset.mp e.property⟩ := by
    intro e _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : #(Finset.univ.filter fun v : V ↦ v ∈ e.val) = 2 := by
      have hset : (Finset.univ.filter fun v : V ↦ v ∈ e.val) = e.val.toFinset := by
        ext v
        simp [Sym2.mem_toFinset]
      rw [hset]
      exact G.card_toFinset_mem_edgeFinset ⟨e.val, e.property⟩
    rw [hcard]
    norm_cast
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_bij (fun e _ ↦ (⟨e.val, mem_edgeFinset.mp e.property⟩ : G.edgeSet)) ?_ ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro e₁ _ e₂ _ h
    exact Subtype.ext (Subtype.mk.inj h)
  · intro e _
    exact ⟨⟨e.val, mem_edgeFinset.mpr e.property⟩, Finset.mem_attach _ _, rfl⟩
  · intro _ _
    rfl

@[simp]
lemma inducedVertexLabel_zero (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)] (v : V) :
    G.inducedVertexLabel 0 v = 0 := by
  simp [inducedVertexLabel_def]

@[simp]
lemma inducedVertexLabel_add (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (f g : G.edgeSet → ℤ) (v : V) :
    G.inducedVertexLabel (f + g) v = G.inducedVertexLabel f v + G.inducedVertexLabel g v := by
  simp [inducedVertexLabel_def, Finset.sum_add_distrib]

/-- Negating an edge labeling negates its induced vertex labeling. -/
@[simp]
theorem inducedVertexLabel_neg (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (f : G.edgeSet → ℤ) (v : V) :
    G.inducedVertexLabel (-f) v = -G.inducedVertexLabel f v := by
  simp [inducedVertexLabel_def, Finset.sum_neg_distrib]

@[simp]
lemma inducedVertexLabel_sub (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (f g : G.edgeSet → ℤ) (v : V) :
    G.inducedVertexLabel (f - g) v = G.inducedVertexLabel f v - G.inducedVertexLabel g v := by
  simp [inducedVertexLabel_def, Finset.sum_sub_distrib]

@[simp]
lemma inducedVertexLabel_smul (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (c : ℤ) (f : G.edgeSet → ℤ) (v : V) :
    G.inducedVertexLabel (c • f) v = c * G.inducedVertexLabel f v := by
  simp [inducedVertexLabel_def, Finset.mul_sum]

/-- Pulling back an edge labeling along a graph isomorphism `φ : G ≃g H` commutes with taking the
induced vertex labeling. -/
theorem inducedVertexLabel_pullback_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [∀ v, Fintype (G.neighborSet v)] [∀ w, Fintype (H.neighborSet w)]
    (φ : G ≃g H) (f : H.edgeSet → ℤ) (v : V) :
    G.inducedVertexLabel (f ∘ φ.mapEdgeSet) v = H.inducedVertexLabel f (φ v) := by
  rw [inducedVertexLabel_eq_sum_neighborSet, inducedVertexLabel_eq_sum_neighborSet]
  refine Equiv.sum_comp (φ.mapNeighborSet v)
    (fun w : H.neighborSet (φ v) ↦ f ⟨s(φ v, w.val), H.mem_edgeSet.mpr w.property⟩)

end InducedVertexLabel

/-! ### 3. Super Edge-Graceful Labelings and Graphs -/

section SuperEdgeGracefulDefs

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- An edge labeling `f : G.edgeSet → ℤ` is **super edge-graceful** if `f` bijects `G.edgeSet`
onto `T(#G.edgeFinset)` and `G.inducedVertexLabel f` bijects `V` onto `T(Fintype.card V)`. -/
def IsSuperEdgeGracefulLabeling (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (f : G.edgeSet → ℤ) : Prop :=
  Set.BijOn f Set.univ (superEdgeGracefulTargetSet #G.edgeFinset) ∧
    Set.BijOn (G.inducedVertexLabel f) Set.univ
      (superEdgeGracefulTargetSet (Fintype.card V))

lemma isSuperEdgeGracefulLabeling_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (f : G.edgeSet → ℤ) :
    G.IsSuperEdgeGracefulLabeling f =
      (Set.BijOn f Set.univ (superEdgeGracefulTargetSet #G.edgeFinset) ∧
        Set.BijOn (G.inducedVertexLabel f) Set.univ
          (superEdgeGracefulTargetSet (Fintype.card V))) := rfl

@[simp, grind =]
lemma isSuperEdgeGracefulLabeling_iff [Fintype V] [DecidableRel G.Adj] {f : G.edgeSet → ℤ} :
    G.IsSuperEdgeGracefulLabeling f ↔
      Set.BijOn f Set.univ (superEdgeGracefulTargetSet #G.edgeFinset) ∧
        Set.BijOn (G.inducedVertexLabel f) Set.univ
          (superEdgeGracefulTargetSet (Fintype.card V)) := Iff.rfl

lemma IsSuperEdgeGracefulLabeling.bijOn_edgeSet [Fintype V] [DecidableRel G.Adj]
    {f : G.edgeSet → ℤ} (hf : G.IsSuperEdgeGracefulLabeling f) :
    Set.BijOn f Set.univ (superEdgeGracefulTargetSet #G.edgeFinset) := hf.1

lemma IsSuperEdgeGracefulLabeling.bijOn_inducedVertexLabel [Fintype V] [DecidableRel G.Adj]
    {f : G.edgeSet → ℤ} (hf : G.IsSuperEdgeGracefulLabeling f) :
    Set.BijOn (G.inducedVertexLabel f) Set.univ
      (superEdgeGracefulTargetSet (Fintype.card V)) := hf.2

lemma IsSuperEdgeGracefulLabeling.edge_mem_target [Fintype V] [DecidableRel G.Adj]
    {f : G.edgeSet → ℤ} (hf : G.IsSuperEdgeGracefulLabeling f) (e : G.edgeSet) :
    f e ∈ superEdgeGracefulTargetFinset #G.edgeFinset :=
  hf.1.mapsTo (Set.mem_univ e)

lemma IsSuperEdgeGracefulLabeling.inducedVertexLabel_mem_target [Fintype V] [DecidableRel G.Adj]
    {f : G.edgeSet → ℤ} (hf : G.IsSuperEdgeGracefulLabeling f) (v : V) :
    G.inducedVertexLabel f v ∈ superEdgeGracefulTargetFinset (Fintype.card V) :=
  hf.2.mapsTo (Set.mem_univ v)

lemma IsSuperEdgeGracefulLabeling.injective_edge [Fintype V] [DecidableRel G.Adj]
    {f : G.edgeSet → ℤ} (hf : G.IsSuperEdgeGracefulLabeling f) :
    Function.Injective f :=
  Set.injOn_univ.mp hf.1.injOn

lemma IsSuperEdgeGracefulLabeling.injective_inducedVertexLabel [Fintype V] [DecidableRel G.Adj]
    {f : G.edgeSet → ℤ} (hf : G.IsSuperEdgeGracefulLabeling f) :
    Function.Injective (G.inducedVertexLabel f) :=
  Set.injOn_univ.mp hf.2.injOn

/-- The edge labels of any super edge-graceful labeling sum to `0`. -/
theorem IsSuperEdgeGracefulLabeling.sum_edge_eq_zero [Fintype V] [DecidableRel G.Adj]
    {f : G.edgeSet → ℤ} (hf : G.IsSuperEdgeGracefulLabeling f) :
    ∑ e : G.edgeSet, f e = 0 := by
  have hbij := hf.1
  have hsum : ∑ e : G.edgeSet, f e =
      ∑ x ∈ superEdgeGracefulTargetFinset #G.edgeFinset, x := by
    refine Finset.sum_bij (fun e _ ↦ f e) ?_ ?_ ?_ ?_
    · intro e _
      exact hf.edge_mem_target e
    · intro e₁ _ e₂ _ h
      exact hf.injective_edge h
    · intro x hx
      obtain ⟨e, _, he⟩ := hbij.surjOn hx
      exact ⟨e, Finset.mem_univ e, he⟩
    · intro _ _
      rfl
  rw [hsum, sum_superEdgeGracefulTargetFinset_eq_zero]

/-- The induced vertex labels of any super edge-graceful labeling sum to `0`. -/
theorem IsSuperEdgeGracefulLabeling.sum_inducedVertexLabel_eq_zero [Fintype V]
    [DecidableRel G.Adj] {f : G.edgeSet → ℤ} (hf : G.IsSuperEdgeGracefulLabeling f) :
    ∑ v : V, G.inducedVertexLabel f v = 0 := by
  rw [sum_inducedVertexLabel_eq_two_mul_sum_edgeFinset, hf.sum_edge_eq_zero, mul_zero]

/-- Construct a `IsSuperEdgeGracefulLabeling` from `MapsTo` and `InjOn` conditions onto the
target finsets, using finite cardinality equality. -/
theorem IsSuperEdgeGracefulLabeling.of_bijOn_finset [Fintype V] [DecidableRel G.Adj]
    {f : G.edgeSet → ℤ}
    (he_maps : ∀ e : G.edgeSet, f e ∈ superEdgeGracefulTargetFinset #G.edgeFinset)
    (he_inj : Function.Injective f)
    (hv_maps : ∀ v : V, G.inducedVertexLabel f v ∈
      superEdgeGracefulTargetFinset (Fintype.card V))
    (hv_inj : Function.Injective (G.inducedVertexLabel f)) :
    G.IsSuperEdgeGracefulLabeling f := by
  refine ⟨?_, ?_⟩
  · have hcard : Fintype.card G.edgeSet = #(superEdgeGracefulTargetFinset #G.edgeFinset) := by
      rw [card_edgeSet, card_superEdgeGracefulTargetFinset]
    have hbij : Function.Bijective (fun e : G.edgeSet ↦ (⟨f e, he_maps e⟩ :
        superEdgeGracefulTargetFinset #G.edgeFinset)) :=
      (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun _ _ h ↦ he_inj (Subtype.mk.inj h), by simpa using hcard⟩
    refine ⟨fun e _ ↦ he_maps e, he_inj.injOn, fun x hx ↦ ?_⟩
    obtain ⟨e, he⟩ := hbij.2 ⟨x, hx⟩
    exact ⟨e, Set.mem_univ e, Subtype.mk.inj he⟩
  · have hcard : Fintype.card V = #(superEdgeGracefulTargetFinset (Fintype.card V)) := by
      rw [card_superEdgeGracefulTargetFinset]
    have hbij : Function.Bijective (fun v : V ↦ (⟨G.inducedVertexLabel f v, hv_maps v⟩ :
        superEdgeGracefulTargetFinset (Fintype.card V))) :=
      (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun _ _ h ↦ hv_inj (Subtype.mk.inj h), by simp⟩
    refine ⟨fun v _ ↦ hv_maps v, hv_inj.injOn, fun x hx ↦ ?_⟩
    obtain ⟨v, hv⟩ := hbij.2 ⟨x, hx⟩
    exact ⟨v, Set.mem_univ v, Subtype.mk.inj hv⟩

/-- If `f` is a super edge-graceful labeling of `G`, then `-f` is also a super edge-graceful
labeling of `G`. -/
theorem IsSuperEdgeGracefulLabeling.neg [Fintype V] [DecidableRel G.Adj] {f : G.edgeSet → ℤ}
    (hf : G.IsSuperEdgeGracefulLabeling f) :
    G.IsSuperEdgeGracefulLabeling (-f) := by
  refine ⟨?_, ?_⟩
  · exact (bijOn_neg_superEdgeGracefulTargetSet #G.edgeFinset).comp hf.1
  · have hfn : G.inducedVertexLabel (-f) = Neg.neg ∘ G.inducedVertexLabel f := by
      ext v
      exact inducedVertexLabel_neg G f v
    rw [hfn]
    exact (bijOn_neg_superEdgeGracefulTargetSet (Fintype.card V)).comp hf.2

theorem isSuperEdgeGracefulLabeling_neg_iff [Fintype V] [DecidableRel G.Adj]
    {f : G.edgeSet → ℤ} :
    G.IsSuperEdgeGracefulLabeling (-f) ↔ G.IsSuperEdgeGracefulLabeling f :=
  ⟨fun h ↦ by simpa using h.neg, IsSuperEdgeGracefulLabeling.neg⟩

/-- Pulling back a super edge-graceful labeling along a graph isomorphism yields a super
edge-graceful labeling. -/
theorem IsSuperEdgeGracefulLabeling.pullback_iso [Fintype V] [DecidableRel G.Adj]
    [Fintype W] [DecidableRel H.Adj] (φ : G ≃g H) {f : H.edgeSet → ℤ}
    (hf : H.IsSuperEdgeGracefulLabeling f) :
    G.IsSuperEdgeGracefulLabeling (f ∘ φ.mapEdgeSet) := by
  have hecard : #G.edgeFinset = #H.edgeFinset := by
    rw [edgeFinset_card, edgeFinset_card]
    exact Fintype.card_congr φ.mapEdgeSet
  have hvcard : Fintype.card V = Fintype.card W := φ.card_eq
  refine ⟨?_, ?_⟩
  · rw [hecard]
    exact hf.1.comp φ.mapEdgeSet.bijective.bijOn_univ
  · have hfn : G.inducedVertexLabel (f ∘ φ.mapEdgeSet) = H.inducedVertexLabel f ∘ φ := by
      ext v
      exact inducedVertexLabel_pullback_iso φ f v
    rw [hvcard, hfn]
    exact hf.2.comp φ.toEquiv.bijective.bijOn_univ

theorem Iso.isSuperEdgeGracefulLabeling_pullback_iff [Fintype V] [DecidableRel G.Adj]
    [Fintype W] [DecidableRel H.Adj] (φ : G ≃g H) {f : H.edgeSet → ℤ} :
    G.IsSuperEdgeGracefulLabeling (f ∘ φ.mapEdgeSet) ↔ H.IsSuperEdgeGracefulLabeling f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.pullback_iso φ⟩
  have hsymm := h.pullback_iso φ.symm
  have hcomp : (f ∘ φ.mapEdgeSet) ∘ φ.symm.mapEdgeSet = f := by
    ext ⟨e, he⟩
    dsimp only [Function.comp_apply]
    congr 1
    apply Subtype.ext
    induction e using Sym2.ind with
    | _ a b => simp [Iso.mapEdgeSet]
  rwa [hcomp] at hsymm

/-- A finite simple graph `G` is **super edge-graceful** if it admits a super edge-graceful
labeling. -/
def IsSuperEdgeGraceful (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop :=
  ∃ f : G.edgeSet → ℤ, G.IsSuperEdgeGracefulLabeling f

lemma isSuperEdgeGraceful_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.IsSuperEdgeGraceful = ∃ f : G.edgeSet → ℤ, G.IsSuperEdgeGracefulLabeling f := rfl

@[simp, grind =]
lemma isSuperEdgeGraceful_iff [Fintype V] [DecidableRel G.Adj] :
    G.IsSuperEdgeGraceful ↔ ∃ f : G.edgeSet → ℤ, G.IsSuperEdgeGracefulLabeling f := Iff.rfl

/-- Being super edge-graceful is invariant under graph isomorphism. -/
theorem Iso.isSuperEdgeGraceful_iff [Fintype V] [DecidableRel G.Adj]
    [Fintype W] [DecidableRel H.Adj] (φ : G ≃g H) :
    G.IsSuperEdgeGraceful ↔ H.IsSuperEdgeGraceful := by
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨f, hf⟩ ↦ ⟨f ∘ φ.mapEdgeSet, hf.pullback_iso φ⟩⟩
  refine ⟨f ∘ φ.symm.mapEdgeSet, ?_⟩
  exact hf.pullback_iso φ.symm

/-- An edgeless finite simple graph is super edge-graceful if and only if it has at most one
vertex. -/
theorem isSuperEdgeGraceful_bot_iff (V : Type*) [Fintype V] :
    (⊥ : SimpleGraph V).IsSuperEdgeGraceful ↔ Fintype.card V ≤ 1 := by
  have h0 : ∀ (g : (⊥ : SimpleGraph V).edgeSet → ℤ) (w : V),
      (⊥ : SimpleGraph V).inducedVertexLabel g w = 0 := by
    intro g w
    rw [inducedVertexLabel_def]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    exact False.elim (by simpa using u.property)
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun hcard ↦ ?_⟩
  · by_contra! hgt
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hgt
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    exact huv (hf.injective_inducedVertexLabel ((h0 f u).trans (h0 f v).symm))
  · refine ⟨fun _ ↦ 0, ?_⟩
    have hedge : #(⊥ : SimpleGraph V).edgeFinset = 0 := by simp
    refine IsSuperEdgeGracefulLabeling.of_bijOn_finset
      (fun e ↦ False.elim (by simpa using e.property))
      (fun e ↦ False.elim (by simpa using e.property))
      (fun v ↦ ?_)
      (fun u v _ ↦ ?_)
    · rw [h0]
      have hcard1 : Fintype.card V = 1 :=
        Nat.le_antisymm hcard (Fintype.card_pos_iff.mpr ⟨v⟩)
      simp [hcard1]
    · exact (Fintype.card_le_one_iff.mp hcard) u v

end SuperEdgeGracefulDefs

/-! ### 4. Closing an Odd Super Edge-Graceful Path into a Cycle -/

section PathToCycle

/-- Helper expressing `G.inducedVertexLabel f v` as a `dite` sum over `G.neighborFinset v`. -/
private lemma inducedVertexLabel_eq_sum_neighborFinset {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] (f : G.edgeSet → ℤ) (v : V) :
    G.inducedVertexLabel f v =
      ∑ u ∈ G.neighborFinset v,
        if hu : G.Adj v u then f ⟨s(v, u), G.mem_edgeSet.mpr hu⟩ else 0 := by
  rw [inducedVertexLabel_def,
    ← Finset.sum_attach (G.neighborFinset v)
      (fun u ↦ if hu : G.Adj v u then f ⟨s(v, u), G.mem_edgeSet.mpr hu⟩ else 0)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hu : G.Adj v u.val := (G.mem_neighborFinset v u.val).mp u.property
  split_ifs
  rfl

/-- In `pathGraph n` with `3 ≤ n`, the endpoints `0` and `n - 1` are not adjacent. -/
private lemma not_pathGraph_adj_zero_last {n : ℕ} (h3 : 3 ≤ n) :
    ¬(pathGraph n).Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
  rw [pathGraph_adj]
  dsimp only
  omega

/-- In `cycleGraph n` with `3 ≤ n`, the endpoints `0` and `n - 1` are adjacent. -/
private lemma cycleGraph_adj_zero_last {n : ℕ} (h3 : 3 ≤ n) :
    (cycleGraph n).Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
  rw [cycleGraph_adj']
  left
  rw [Fin.coe_sub_iff_lt.mpr (by simp; omega)]
  dsimp only
  omega

/-- For `3 ≤ n`, adjacency in `cycleGraph n` holds if and only if adjacency holds in `pathGraph n`
or the unordered pair is `{0, n - 1}`. -/
private lemma cycleGraph_adj_iff_pathGraph_adj_or {n : ℕ} (h3 : 3 ≤ n) (u v : Fin n) :
    (cycleGraph n).Adj u v ↔
      (pathGraph n).Adj u v ∨ s(u, v) = s(⟨0, by omega⟩, ⟨n - 1, by omega⟩) := by
  refine ⟨fun hadj ↦ ?_, fun h ↦ ?_⟩
  · have key : ∀ a b : Fin n, (b - a).val = 1 →
        (pathGraph n).Adj a b ∨ s(a, b) = s(⟨0, by omega⟩, ⟨n - 1, by omega⟩) := by
      intro a b hba
      rcases le_or_gt a b with hab | hab
      · left
        rw [Fin.sub_val_of_le hab] at hba
        rw [pathGraph_adj]
        left
        omega
      · right
        rw [Fin.coe_sub_iff_lt.mpr hab] at hba
        have ha : a = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hb : b = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [ha, hb]
        exact Sym2.eq_swap
    rcases cycleGraph_adj'.mp hadj with huv | hvu
    · rcases key v u huv with hp | heq
      · exact Or.inl hp.symm
      · exact Or.inr (Sym2.eq_swap.trans heq)
    · exact key u v hvu
  · rcases h with hp | heq
    · exact pathGraph_le_cycleGraph hp
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact cycleGraph_adj_zero_last h3
      · exact (cycleGraph_adj_zero_last h3).symm

/-- For `3 ≤ n`, the edge set of `cycleGraph n` is obtained from that of `pathGraph n` by
inserting the closing edge `s(0, n - 1)`. -/
private lemma cycleGraph_edgeSet_eq_insert {n : ℕ} (h3 : 3 ≤ n) :
    (cycleGraph n).edgeSet =
      insert s(⟨0, by omega⟩, ⟨n - 1, by omega⟩) (pathGraph n).edgeSet := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [mem_edgeSet, Set.mem_insert_iff]
    rw [cycleGraph_adj_iff_pathGraph_adj_or h3 u v, or_comm]

/-- Extend an edge labeling `f` of `pathGraph n` to `cycleGraph n` by assigning `0` to any edge
outside `pathGraph n` (namely the closing edge `{0, n - 1}`). -/
def pathToCycleEdgeLabeling (n : ℕ) (f : (pathGraph n).edgeSet → ℤ)
    (e : (cycleGraph n).edgeSet) : ℤ :=
  if he : e.val ∈ (pathGraph n).edgeSet then f ⟨e.val, he⟩ else 0

/-- For `3 ≤ n`, extending an edge labeling of `pathGraph n` by `0` on the closing edge
preserves all induced vertex labels. -/
theorem inducedVertexLabel_pathToCycleEdgeLabeling {n : ℕ} (h3 : 3 ≤ n)
    (f : (pathGraph n).edgeSet → ℤ) (v : Fin n) :
    (cycleGraph n).inducedVertexLabel (pathToCycleEdgeLabeling n f) v =
      (pathGraph n).inducedVertexLabel f v := by
  let v₀ : Fin n := ⟨0, by omega⟩
  let vLast : Fin n := ⟨n - 1, by omega⟩
  have hne0Last : v₀ ≠ vLast := by
    intro h
    have := Fin.mk.inj h
    omega
  have hterm_path : ∀ (w u : Fin n) (hadj : (pathGraph n).Adj w u),
      (if hu : (cycleGraph n).Adj w u then
        pathToCycleEdgeLabeling n f ⟨s(w, u), (cycleGraph n).mem_edgeSet.mpr hu⟩
      else 0) =
      if hu : (pathGraph n).Adj w u then
        f ⟨s(w, u), (pathGraph n).mem_edgeSet.mpr hu⟩
      else 0 := by
    intro w u hadj
    have hadj_mem : s(w, u) ∈ (pathGraph n).edgeSet := (pathGraph n).mem_edgeSet.mpr hadj
    split_ifs with h1
    · unfold pathToCycleEdgeLabeling
      simp [hadj_mem]
    · exact False.elim (h1 (pathGraph_le_cycleGraph hadj))
  rw [inducedVertexLabel_eq_sum_neighborFinset, inducedVertexLabel_eq_sum_neighborFinset]
  by_cases hv0 : v = v₀
  · subst hv0
    have hnb : (cycleGraph n).neighborFinset v₀ =
        insert vLast ((pathGraph n).neighborFinset v₀) := by
      ext u
      simp only [mem_neighborFinset, Finset.mem_insert]
      rw [cycleGraph_adj_iff_pathGraph_adj_or h3 v₀ u, or_comm]
      refine or_congr_left ⟨fun heq ↦ ?_, fun hu ↦ by subst hu; rfl⟩
      rcases Sym2.eq_iff.mp heq with ⟨_, hu⟩ | ⟨h0, _⟩
      · exact hu
      · exact False.elim (hne0Last h0)
    have hnot : vLast ∉ (pathGraph n).neighborFinset v₀ := by
      rw [mem_neighborFinset]
      exact not_pathGraph_adj_zero_last h3
    rw [hnb, Finset.sum_insert hnot]
    have hclose :
        (if hu : (cycleGraph n).Adj v₀ vLast then
          pathToCycleEdgeLabeling n f ⟨s(v₀, vLast), (cycleGraph n).mem_edgeSet.mpr hu⟩
        else 0) = 0 := by
      unfold pathToCycleEdgeLabeling
      split_ifs with h1 h2
      · exact False.elim (not_pathGraph_adj_zero_last h3 ((pathGraph n).mem_edgeSet.mp h2))
      · rfl
      · rfl
    rw [hclose, zero_add]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    exact hterm_path v₀ u ((pathGraph n).mem_neighborFinset v₀ u |>.mp hu)
  · by_cases hvLast : v = vLast
    · subst hvLast
      have hnb : (cycleGraph n).neighborFinset vLast =
          insert v₀ ((pathGraph n).neighborFinset vLast) := by
        ext u
        simp only [mem_neighborFinset, Finset.mem_insert]
        rw [cycleGraph_adj_iff_pathGraph_adj_or h3 vLast u, or_comm]
        refine or_congr_left ⟨fun heq ↦ ?_, fun hu ↦ by subst hu; exact Sym2.eq_swap⟩
        rcases Sym2.eq_iff.mp heq with ⟨h0, _⟩ | ⟨_, hu⟩
        · exact False.elim (hne0Last h0.symm)
        · exact hu
      have hnot : v₀ ∉ (pathGraph n).neighborFinset vLast := by
        rw [mem_neighborFinset]
        exact fun h ↦ not_pathGraph_adj_zero_last h3 h.symm
      rw [hnb, Finset.sum_insert hnot]
      have hclose :
          (if hu : (cycleGraph n).Adj vLast v₀ then
            pathToCycleEdgeLabeling n f ⟨s(vLast, v₀), (cycleGraph n).mem_edgeSet.mpr hu⟩
          else 0) = 0 := by
        unfold pathToCycleEdgeLabeling
        split_ifs with h1 h2
        · exact False.elim (not_pathGraph_adj_zero_last h3 ((pathGraph n).mem_edgeSet.mp h2).symm)
        · rfl
        · rfl
      rw [hclose, zero_add]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      exact hterm_path vLast u ((pathGraph n).mem_neighborFinset vLast u |>.mp hu)
    · have hnb : (cycleGraph n).neighborFinset v = (pathGraph n).neighborFinset v := by
        ext u
        simp only [mem_neighborFinset]
        rw [cycleGraph_adj_iff_pathGraph_adj_or h3 v u]
        refine or_iff_left fun heq ↦ ?_
        rcases Sym2.eq_iff.mp heq with ⟨h0, _⟩ | ⟨hL, _⟩
        · exact hv0 h0
        · exact hvLast hL
      rw [hnb]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      exact hterm_path v u ((pathGraph n).mem_neighborFinset v u |>.mp hu)

/-- **Closing an Odd Super Edge-Graceful Path into a Cycle**: for odd `n ≥ 3`, if `pathGraph n`
admits a super edge-graceful labeling `f`, then assigning `0` to the closing edge `{0, n - 1}`
produces a super edge-graceful labeling of `cycleGraph n`. -/
theorem isSuperEdgeGraceful_cycleGraph_of_isSuperEdgeGraceful_pathGraph
    {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) (hp : (pathGraph n).IsSuperEdgeGraceful) :
    (cycleGraph n).IsSuperEdgeGraceful := by
  obtain ⟨f, hf⟩ := hp
  refine ⟨pathToCycleEdgeLabeling n f, ?_⟩
  have hecard_path : #(pathGraph n).edgeFinset = n - 1 := card_edgeFinset_pathGraph n
  have hecard_cycle : #(cycleGraph n).edgeFinset = n := by
    have hfin : (cycleGraph n).edgeFinset =
        insert s(⟨0, by omega⟩, ⟨n - 1, by omega⟩) (pathGraph n).edgeFinset := by
      ext e
      simp only [mem_edgeFinset, Finset.mem_insert]
      simpa [Set.mem_insert_iff] using congrArg (e ∈ ·) (cycleGraph_edgeSet_eq_insert h3)
    have hnot : s((⟨0, by omega⟩ : Fin n), ⟨n - 1, by omega⟩) ∉ (pathGraph n).edgeFinset := by
      rw [mem_edgeFinset, mem_edgeSet]
      exact not_pathGraph_adj_zero_last h3
    rw [hfin, Finset.card_insert_of_notMem hnot, hecard_path]
    omega
  have hv_eq : (cycleGraph n).inducedVertexLabel (pathToCycleEdgeLabeling n f) =
      (pathGraph n).inducedVertexLabel f := by
    ext v
    exact inducedVertexLabel_pathToCycleEdgeLabeling h3 f v
  have hnotodd : ¬Odd (n - 1) := by
    obtain ⟨k, rfl⟩ := hn
    rw [Nat.add_sub_cancel]
    exact Nat.not_odd_iff_even.mpr ⟨k, two_mul k⟩
  have hzero_not : (0 : ℤ) ∉ superEdgeGracefulTargetFinset (n - 1) := by
    rw [zero_mem_superEdgeGracefulTargetFinset_iff]
    exact hnotodd
  refine IsSuperEdgeGracefulLabeling.of_bijOn_finset ?_ ?_ ?_ ?_
  · intro e
    rw [hecard_cycle, superEdgeGracefulTargetFinset_eq_insert_zero_of_odd hn, Finset.mem_insert]
    unfold pathToCycleEdgeLabeling
    split_ifs with he
    · right
      rw [← hecard_path]
      exact hf.edge_mem_target ⟨e.val, he⟩
    · left
      rfl
  · intro e₁ e₂ heq
    unfold pathToCycleEdgeLabeling at heq
    split_ifs at heq with he₁ he₂ he₂
    · exact Subtype.ext (Subtype.mk.inj (hf.injective_edge heq))
    · have hmem := hf.edge_mem_target ⟨e₁.val, he₁⟩
      rw [hecard_path, heq] at hmem
      exact False.elim (hzero_not hmem)
    · have hmem := hf.edge_mem_target ⟨e₂.val, he₂⟩
      rw [hecard_path, ← heq] at hmem
      exact False.elim (hzero_not hmem)
    · have hset := cycleGraph_edgeSet_eq_insert h3
      have hm₁ : e₁.val ∈ insert s(⟨0, by omega⟩, ⟨n - 1, by omega⟩) (pathGraph n).edgeSet :=
        hset ▸ e₁.property
      have hm₂ : e₂.val ∈ insert s(⟨0, by omega⟩, ⟨n - 1, by omega⟩) (pathGraph n).edgeSet :=
        hset ▸ e₂.property
      rw [Set.mem_insert_iff] at hm₁ hm₂
      exact Subtype.ext ((hm₁.resolve_right he₁).trans (hm₂.resolve_right he₂).symm)
  · intro v
    rw [hv_eq]
    exact hf.inducedVertexLabel_mem_target v
  · rw [hv_eq]
    exact hf.injective_inducedVertexLabel

end PathToCycle

/-! ### 5. Small Path and Cycle Witnesses -/

section Witnesses

/-- The 1-vertex path graph `P_1` is super edge-graceful. -/
theorem isSuperEdgeGraceful_pathGraph_one : (pathGraph 1).IsSuperEdgeGraceful := by
  have hbot : pathGraph 1 = ⊥ := Subsingleton.elim _ _
  convert (isSuperEdgeGraceful_bot_iff (Fin 1)).mpr (by simp)

/-- The 2-vertex path graph `P_2` is not super edge-graceful. -/
theorem not_isSuperEdgeGraceful_pathGraph_two : ¬(pathGraph 2).IsSuperEdgeGraceful := by
  rintro ⟨f, hf⟩
  have hadj : (pathGraph 2).Adj 0 1 := by simp [pathGraph_adj]
  let e₀ : (pathGraph 2).edgeSet := ⟨s(0, 1), (pathGraph 2).mem_edgeSet.mpr hadj⟩
  have hemem := hf.edge_mem_target e₀
  rw [card_edgeFinset_pathGraph] at hemem
  simp only [Nat.reduceSubDiff, superEdgeGracefulTargetFinset_one, Finset.mem_singleton] at hemem
  have hv0 : (pathGraph 2).inducedVertexLabel f 0 = f e₀ := by
    have hnb : (pathGraph 2).neighborFinset 0 = {1} := by
      ext u
      fin_cases u <;> simp [pathGraph_adj]
    rw [inducedVertexLabel_eq_sum_neighborFinset, hnb, Finset.sum_singleton]
    simp [e₀, hadj]
  have hvmem := hf.inducedVertexLabel_mem_target 0
  rw [hv0, hemem] at hvmem
  simp at hvmem

/-- The 3-vertex path graph `P_3` is super edge-graceful. -/
theorem isSuperEdgeGraceful_pathGraph_three : (pathGraph 3).IsSuperEdgeGraceful := by
  let f : (pathGraph 3).edgeSet → ℤ := fun e ↦ if (0 : Fin 3) ∈ e.val then 1 else -1
  have hadj01 : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
  have hadj12 : (pathGraph 3).Adj 1 2 := by simp [pathGraph_adj]
  have hnb0 : (pathGraph 3).neighborFinset 0 = {1} := by
    ext u; fin_cases u <;> simp [pathGraph_adj]
  have hnb1 : (pathGraph 3).neighborFinset 1 = {0, 2} := by
    ext u; fin_cases u <;> simp [pathGraph_adj]
  have hnb2 : (pathGraph 3).neighborFinset 2 = {1} := by
    ext u; fin_cases u <;> simp [pathGraph_adj]
  have hv0 : (pathGraph 3).inducedVertexLabel f 0 = 1 := by
    rw [inducedVertexLabel_eq_sum_neighborFinset, hnb0, Finset.sum_singleton]
    simp [f, hadj01]
  have hv1 : (pathGraph 3).inducedVertexLabel f 1 = 0 := by
    rw [inducedVertexLabel_eq_sum_neighborFinset, hnb1, Finset.sum_pair (by decide)]
    simp [f, hadj01.symm, hadj12]
  have hv2 : (pathGraph 3).inducedVertexLabel f 2 = -1 := by
    rw [inducedVertexLabel_eq_sum_neighborFinset, hnb2, Finset.sum_singleton]
    simp [f, hadj12.symm]
  refine ⟨f, IsSuperEdgeGracefulLabeling.of_bijOn_finset ?_ ?_ ?_ ?_⟩
  · intro e
    rw [card_edgeFinset_pathGraph]
    dsimp only [f]
    split_ifs <;> simp
  · intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ heq
    induction e₁ using Sym2.ind with
    | _ a b =>
      induction e₂ using Sym2.ind with
      | _ c d =>
        rw [mem_edgeSet, pathGraph_adj] at he₁ he₂
        fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
          simp_all [f, Sym2.eq_swap]
  · intro v
    fin_cases v <;> simp [hv0, hv1, hv2]
  · intro u v huv
    fin_cases u <;> fin_cases v <;> simp [hv0, hv1, hv2] at huv ⊢

/-- The 4-vertex path graph `P_4` is not super edge-graceful. -/
theorem not_isSuperEdgeGraceful_pathGraph_four : ¬(pathGraph 4).IsSuperEdgeGraceful := by
  rintro ⟨f, hf⟩
  have hadj01 : (pathGraph 4).Adj 0 1 := by simp [pathGraph_adj]
  have hadj12 : (pathGraph 4).Adj 1 2 := by simp [pathGraph_adj]
  have hadj23 : (pathGraph 4).Adj 2 3 := by simp [pathGraph_adj]
  let e01 : (pathGraph 4).edgeSet := ⟨s(0, 1), (pathGraph 4).mem_edgeSet.mpr hadj01⟩
  let e12 : (pathGraph 4).edgeSet := ⟨s(1, 2), (pathGraph 4).mem_edgeSet.mpr hadj12⟩
  let e23 : (pathGraph 4).edgeSet := ⟨s(2, 3), (pathGraph 4).mem_edgeSet.mpr hadj23⟩
  have hnb0 : (pathGraph 4).neighborFinset 0 = {1} := by
    ext u; fin_cases u <;> simp [pathGraph_adj]
  have hnb1 : (pathGraph 4).neighborFinset 1 = {0, 2} := by
    ext u; fin_cases u <;> simp [pathGraph_adj]
  have hnb3 : (pathGraph 4).neighborFinset 3 = {2} := by
    ext u; fin_cases u <;> simp [pathGraph_adj]
  have hv0 : (pathGraph 4).inducedVertexLabel f 0 = f e01 := by
    rw [inducedVertexLabel_eq_sum_neighborFinset, hnb0, Finset.sum_singleton]
    simp [e01, hadj01]
  have hv1 : (pathGraph 4).inducedVertexLabel f 1 = f e01 + f e12 := by
    rw [inducedVertexLabel_eq_sum_neighborFinset, hnb1, Finset.sum_pair (by decide)]
    simp [e01, e12, hadj01.symm, hadj12, Sym2.eq_swap]
  have hv3 : (pathGraph 4).inducedVertexLabel f 3 = f e23 := by
    rw [inducedVertexLabel_eq_sum_neighborFinset, hnb3, Finset.sum_singleton]
    simp [e23, hadj23.symm, Sym2.eq_swap]
  have hm0 := hf.inducedVertexLabel_mem_target 0
  have hm3 := hf.inducedVertexLabel_mem_target 3
  rw [hv0] at hm0
  rw [hv3] at hm3
  simp only [Fintype.card_fin, superEdgeGracefulTargetFinset_four, Finset.mem_insert,
    Finset.mem_singleton] at hm0 hm3
  have ha0 : f e01 ≠ 0 := by rcases hm0 with h | h | h | h <;> omega
  have hc0 : f e23 ≠ 0 := by rcases hm3 with h | h | h | h <;> omega
  have hecard : #(pathGraph 4).edgeFinset = 3 := card_edgeFinset_pathGraph 4
  have hzero_mem : (0 : ℤ) ∈ superEdgeGracefulTargetSet #(pathGraph 4).edgeFinset := by
    rw [hecard]
    simp
  obtain ⟨e, _, he0⟩ := hf.1.surjOn hzero_mem
  have hb0 : f e12 = 0 := by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet, pathGraph_adj] at he
      fin_cases u <;> fin_cases v <;> simp at he
      · exact False.elim (ha0 he0)
      · exact False.elim (ha0 (by convert he0 using 2; exact Subtype.ext Sym2.eq_swap))
      · exact he0
      · convert he0 using 2; exact Subtype.ext Sym2.eq_swap
      · exact False.elim (hc0 he0)
      · exact False.elim (hc0 (by convert he0 using 2; exact Subtype.ext Sym2.eq_swap))
  have hv01 : (pathGraph 4).inducedVertexLabel f 0 = (pathGraph 4).inducedVertexLabel f 1 := by
    rw [hv0, hv1, hb0, add_zero]
  have h01 : (0 : Fin 4) = 1 := hf.injective_inducedVertexLabel hv01
  exact absurd h01 (by decide)

/-- The 1-vertex cycle graph `C_1` is super edge-graceful. -/
theorem isSuperEdgeGraceful_cycleGraph_one : (cycleGraph 1).IsSuperEdgeGraceful := by
  have hbot : cycleGraph 1 = ⊥ := Subsingleton.elim _ _
  convert (isSuperEdgeGraceful_bot_iff (Fin 1)).mpr (by simp)

/-- The 2-vertex cycle graph `C_2` is not super edge-graceful. -/
theorem not_isSuperEdgeGraceful_cycleGraph_two : ¬(cycleGraph 2).IsSuperEdgeGraceful := by
  have heq : cycleGraph 2 = pathGraph 2 :=
    cycleGraph_two_eq_top.trans pathGraph_two_eq_top.symm
  convert not_isSuperEdgeGraceful_pathGraph_two

/-- The 3-vertex cycle graph `C_3` is super edge-graceful. -/
theorem isSuperEdgeGraceful_cycleGraph_three : (cycleGraph 3).IsSuperEdgeGraceful :=
  isSuperEdgeGraceful_cycleGraph_of_isSuperEdgeGraceful_pathGraph
    (by decide) (by decide) isSuperEdgeGraceful_pathGraph_three

end Witnesses

end SimpleGraph
