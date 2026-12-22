module

public import PaperLib.Combinatorics.GraphFactor.PartialParityFactor
public import Mathlib.Combinatorics.SimpleGraph.Matching

import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Kano–Matsuda Blow-Up Graph for Partial Parity $(g, f)$-Factors

This module constructs the Kano–Matsuda blow-up graph $G^*$ associated to a locally finite simple
graph $G$ on a vertex type $V$, a parity-constrained subset $W \subseteq V$, and natural degree
bounds $g, f : V \to \mathbb{N}$. It proves that $|V(G^*)|$ is even when $g \le f \le d_G$ and the
parity-adjustment vertex is included iff $\sum_v g(v)$ is odd, and that every perfect matching of
$G^*$ projects to a partial parity $(g, f)$-factor of $G$ with respect to $W$.

## Main declarations

- `SimpleGraph.KMBlowupVert`, `SimpleGraph.kmBlowupVertEquiv`: vertex type of $G^*$ and its
  explicit sum decomposition.
- `SimpleGraph.kmBlowupGraph`, `SimpleGraph.kmBlowupGraph_def`, `SimpleGraph.kmBlowupGraph_adj_*`:
  adjacency relation and `@[simp]` API of $G^*$.
- `SimpleGraph.even_card_kmBlowupVert`: parity condition ensuring $|V(G^*)|$ is even.
- `SimpleGraph.factorOfKMBlowupSubgraph`, `SimpleGraph.factorOfKMBlowupSubgraph_def`,
  `SimpleGraph.factorOfKMBlowupSubgraph_adj`, `SimpleGraph.factorOfKMBlowupSubgraph_le`,
  `SimpleGraph.isPartialParityFactor_factorOfKMBlowupSubgraph`: extraction of a partial parity
  $(g, f)$-factor from a perfect matching of $G^*$.
- Concrete cardinality and perfect-matching examples on `Fin 2` and `Fin 3`.

## References

* Yuping Gao, Songling Shan, Gexin Yu, *A sufficient condition for a hypergraph to have a
  Berge-$k$-factor*, arXiv:2304.14172 (2023) (source licensed under CC0 1.0).
-/

public section

namespace SimpleGraph

section Helpers

private theorem even_ncard_of_involutive {α : Type*} {s : Set α} (hs : s.Finite)
    (f : α → α) (hf_mem : ∀ x ∈ s, f x ∈ s) (hf_inv : ∀ x ∈ s, f (f x) = x)
    (hf_ne : ∀ x ∈ s, f x ≠ x) : Even s.ncard := by
  suffices ∀ n : ℕ, ∀ t : Set α, t.Finite → t.ncard = n →
      (∀ x ∈ t, f x ∈ t) → (∀ x ∈ t, f (f x) = x) → (∀ x ∈ t, f x ≠ x) → Even n from
    this s.ncard s hs rfl hf_mem hf_inv hf_ne
  intro n
  refine Nat.strongRecOn n fun n ih t ht hcard hmem hinv hne ↦ ?_
  rcases t.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · rw [Set.ncard_empty] at hcard; subst hcard; exact ⟨0, rfl⟩
  · let p : Set α := {x, f x}
    have hp_sub : p ⊆ t := fun y hy ↦ by
      simp only [p, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl; exacts [hx, hmem x hx]
    have hsum : (t \ p).ncard + 2 = n := by
      rw [← Set.ncard_pair (hne x hx).symm,
        ← Set.ncard_union_eq Set.disjoint_sdiff_left ht.sdiff (Set.toFinite p),
        Set.sdiff_union_of_subset hp_sub, hcard]
    have ht'_mem : ∀ y ∈ t \ p, f y ∈ t \ p := fun y ⟨hyt, hyp⟩ ↦ ⟨hmem y hyt, fun hfy ↦ by
      simp only [p, Set.mem_insert_iff, Set.mem_singleton_iff] at hfy
      rcases hfy with hfx | hffx
      · exact hyp (Or.inr (by rw [← hinv y hyt, hfx]; rfl))
      · exact hyp (Or.inl (by rw [← hinv y hyt, hffx, hinv x hx]))⟩
    obtain ⟨r, _⟩ := ih (t \ p).ncard (by omega) (t \ p) ht.sdiff rfl ht'_mem
      (fun y hy ↦ hinv y hy.1) (fun y hy ↦ hne y hy.1)
    exact ⟨r + 1, by omega⟩

end Helpers

section BlowupGraph

variable {V : Type*}

/-- The vertex type of the Kano–Matsuda blow-up graph $G^*$: for each vertex `v : V`,
`G.degree v - f v` base vertices, `f v - g v` slack vertices, all darts `G.Dart`, and at most one
parity-adjustment vertex (`extra = true`). -/
inductive KMBlowupVert {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (g f : V → ℕ) (extra : Bool) : Type _
  | base (p : Σ v : V, Fin (G.degree v - f v))
  | slack (p : Σ v : V, Fin (f v - g v))
  | dart (d : G.Dart)
  | parity (i : Fin (if extra then 1 else 0))

instance instDecidableEqKMBlowupVert [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (g f : V → ℕ) (extra : Bool) : DecidableEq (KMBlowupVert G g f extra) := fun x y ↦
  match x, y with
  | .base p, .base q => decidable_of_iff (p = q) ⟨fun h ↦ h ▸ rfl, fun h ↦ by cases h; rfl⟩
  | .slack p, .slack q => decidable_of_iff (p = q) ⟨fun h ↦ h ▸ rfl, fun h ↦ by cases h; rfl⟩
  | .dart d₁, .dart d₂ => decidable_of_iff (d₁.toProd = d₂.toProd)
      ⟨fun h ↦ (Dart.ext _ _ h) ▸ rfl, fun h ↦ by cases h; rfl⟩
  | .parity i, .parity j => decidable_of_iff (i = j) ⟨fun h ↦ h ▸ rfl, fun h ↦ by cases h; rfl⟩
  | .base _, .slack _ | .base _, .dart _ | .base _, .parity _
  | .slack _, .base _ | .slack _, .dart _ | .slack _, .parity _
  | .dart _, .base _ | .dart _, .slack _ | .dart _, .parity _
  | .parity _, .base _ | .parity _, .slack _ | .parity _, .dart _ =>
    isFalse (by intro h; cases h)

/-- Canonical equivalence decomposing `SimpleGraph.KMBlowupVert` into the disjoint union of base
vertices, slack vertices, darts (as pairs `(v, w)` with `w ∈ G.neighborSet v`), and the optional
parity vertex. -/
def kmBlowupVertEquiv (G : SimpleGraph V) [G.LocallyFinite] (g f : V → ℕ) (extra : Bool) :
    KMBlowupVert G g f extra ≃
      (Σ v : V, Fin (G.degree v - f v)) ⊕ (Σ v : V, Fin (f v - g v)) ⊕
        (Σ v : V, G.neighborSet v) ⊕ Fin (if extra then 1 else 0) where
  toFun
    | .base p => .inl p
    | .slack p => .inr (.inl p)
    | .dart d => .inr (.inr (.inl ⟨d.fst, d.snd, d.adj⟩))
    | .parity i => .inr (.inr (.inr i))
  invFun
    | .inl p => .base p
    | .inr (.inl p) => .slack p
    | .inr (.inr (.inl ⟨v, w, h⟩)) => .dart ⟨(v, w), h⟩
    | .inr (.inr (.inr i)) => .parity i
  left_inv
    | .base _ | .slack _ | .dart _ | .parity _ => rfl
  right_inv
    | .inl _ | .inr (.inl _) | .inr (.inr (.inl _)) | .inr (.inr (.inr _)) => rfl

instance instFiniteKMBlowupVert [Finite V] (G : SimpleGraph V) [G.LocallyFinite]
    (g f : V → ℕ) (extra : Bool) : Finite (KMBlowupVert G g f extra) :=
  Finite.of_equiv _ (kmBlowupVertEquiv G g f extra).symm

instance instFintypeKMBlowupVert [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (g f : V → ℕ) (extra : Bool) : Fintype (KMBlowupVert G g f extra) :=
  Fintype.ofEquiv _ (kmBlowupVertEquiv G g f extra).symm

/-- The Kano–Matsuda blow-up graph $G^*$ associated to a locally finite simple graph `G`,
parity-constrained subset `W : Set V`, natural bounds `g f : V → ℕ`, and parity flag `extra`.
Base and slack vertices at `v` join to outgoing darts at `v`; slack vertices at `v ∈ W` form a
local clique; slack vertices outside `W` together with `.parity` form a global clique; and each
dart joins to its reversal. -/
def kmBlowupGraph (G : SimpleGraph V) [G.LocallyFinite] (W : Set V)
    (g f : V → ℕ) (extra : Bool) : SimpleGraph (KMBlowupVert G g f extra) where
  Adj
    | .base p, .dart d | .dart d, .base p => d.fst = p.1
    | .slack p, .dart d | .dart d, .slack p => d.fst = p.1
    | .slack p, .slack q => p ≠ q ∧ ((p.1 ∈ W ∧ p.1 = q.1) ∨ (p.1 ∉ W ∧ q.1 ∉ W))
    | .slack p, .parity _ | .parity _, .slack p => p.1 ∉ W
    | .dart d₁, .dart d₂ => d₂ = d₁.symm
    | _, _ => False
  symm.symm := by
    intro x y h
    cases x <;> cases y <;> simp only at h ⊢
    all_goals
      first
      | exact h
      | exact ⟨h.1.symm, h.2.imp (fun ⟨hw, heq⟩ ↦ ⟨heq ▸ hw, heq.symm⟩) fun ⟨a, b⟩ ↦ ⟨b, a⟩⟩
      | exact (Dart.symm_symm _ ▸ congrArg Dart.symm h).symm
  loopless.irrefl := by
    intro x h
    cases x <;> simp only at h
    exacts [h.1 rfl, (Dart.symm_ne _ h.symm).elim]

section AdjAPI
variable (G : SimpleGraph V) [G.LocallyFinite] (W : Set V) (g f : V → ℕ) (extra : Bool)

@[simp, grind =] theorem kmBlowupGraph_adj_base_base (p q : Σ v : V, Fin (G.degree v - f v)) :
    (G.kmBlowupGraph W g f extra).Adj (.base p) (.base q) ↔ False := Iff.rfl

@[simp, grind =] theorem kmBlowupGraph_adj_base_slack (p : Σ v : V, Fin (G.degree v - f v))
    (q : Σ v : V, Fin (f v - g v)) :
    (G.kmBlowupGraph W g f extra).Adj (.base p) (.slack q) ↔ False := Iff.rfl

@[simp, grind =] theorem kmBlowupGraph_adj_base_dart (p : Σ v : V, Fin (G.degree v - f v))
    (d : G.Dart) : (G.kmBlowupGraph W g f extra).Adj (.base p) (.dart d) ↔ d.fst = p.1 := Iff.rfl

@[simp, grind =] theorem kmBlowupGraph_adj_base_parity (p : Σ v : V, Fin (G.degree v - f v))
    (i : Fin (if extra then 1 else 0)) :
    (G.kmBlowupGraph W g f extra).Adj (.base p) (.parity i) ↔ False := Iff.rfl

@[simp, grind =] theorem kmBlowupGraph_adj_slack_base (p : Σ v : V, Fin (f v - g v))
    (q : Σ v : V, Fin (G.degree v - f v)) :
    (G.kmBlowupGraph W g f extra).Adj (.slack p) (.base q) ↔ False := Iff.rfl

@[simp, grind =] theorem kmBlowupGraph_adj_slack_slack (p q : Σ v : V, Fin (f v - g v)) :
    (G.kmBlowupGraph W g f extra).Adj (.slack p) (.slack q) ↔
      p ≠ q ∧ ((p.1 ∈ W ∧ p.1 = q.1) ∨ (p.1 ∉ W ∧ q.1 ∉ W)) := Iff.rfl

@[simp, grind =] theorem kmBlowupGraph_adj_slack_dart (p : Σ v : V, Fin (f v - g v))
    (d : G.Dart) : (G.kmBlowupGraph W g f extra).Adj (.slack p) (.dart d) ↔ d.fst = p.1 := Iff.rfl

@[simp, grind =] theorem kmBlowupGraph_adj_slack_parity (p : Σ v : V, Fin (f v - g v))
    (i : Fin (if extra then 1 else 0)) :
    (G.kmBlowupGraph W g f extra).Adj (.slack p) (.parity i) ↔ p.1 ∉ W := Iff.rfl

@[simp, grind =] theorem kmBlowupGraph_adj_dart_base (d : G.Dart)
    (p : Σ v : V, Fin (G.degree v - f v)) :
    (G.kmBlowupGraph W g f extra).Adj (.dart d) (.base p) ↔ d.fst = p.1 := Iff.rfl

@[simp, grind =] theorem kmBlowupGraph_adj_dart_slack (d : G.Dart)
    (p : Σ v : V, Fin (f v - g v)) :
    (G.kmBlowupGraph W g f extra).Adj (.dart d) (.slack p) ↔ d.fst = p.1 := Iff.rfl

@[simp, grind =] theorem kmBlowupGraph_adj_dart_dart (d₁ d₂ : G.Dart) :
    (G.kmBlowupGraph W g f extra).Adj (.dart d₁) (.dart d₂) ↔ d₂ = d₁.symm := Iff.rfl

@[simp, grind =] theorem kmBlowupGraph_adj_dart_parity (d : G.Dart)
    (i : Fin (if extra then 1 else 0)) :
    (G.kmBlowupGraph W g f extra).Adj (.dart d) (.parity i) ↔ False := Iff.rfl

@[simp, grind =] theorem kmBlowupGraph_adj_parity_base (i : Fin (if extra then 1 else 0))
    (p : Σ v : V, Fin (G.degree v - f v)) :
    (G.kmBlowupGraph W g f extra).Adj (.parity i) (.base p) ↔ False := Iff.rfl

@[simp, grind =] theorem kmBlowupGraph_adj_parity_slack (i : Fin (if extra then 1 else 0))
    (p : Σ v : V, Fin (f v - g v)) :
    (G.kmBlowupGraph W g f extra).Adj (.parity i) (.slack p) ↔ p.1 ∉ W := Iff.rfl

@[simp, grind =] theorem kmBlowupGraph_adj_parity_dart (i : Fin (if extra then 1 else 0))
    (d : G.Dart) : (G.kmBlowupGraph W g f extra).Adj (.parity i) (.dart d) ↔ False := Iff.rfl

@[simp, grind =] theorem kmBlowupGraph_adj_parity_parity (i j : Fin (if extra then 1 else 0)) :
    (G.kmBlowupGraph W g f extra).Adj (.parity i) (.parity j) ↔ False := Iff.rfl

theorem kmBlowupGraph_def :
    (G.kmBlowupGraph W g f extra).Adj = fun x y ↦ match x, y with
      | .base p, .dart d | .dart d, .base p => d.fst = p.1
      | .slack p, .dart d | .dart d, .slack p => d.fst = p.1
      | .slack p, .slack q => p ≠ q ∧ ((p.1 ∈ W ∧ p.1 = q.1) ∨ (p.1 ∉ W ∧ q.1 ∉ W))
      | .slack p, .parity _ | .parity _, .slack p => p.1 ∉ W
      | .dart d₁, .dart d₂ => d₂ = d₁.symm
      | _, _ => False := by funext x y; cases x <;> cases y <;> simp

end AdjAPI

/-- Under `g v ≤ f v ≤ G.degree v`, choosing `extra = decide (Odd (∑ v, g v))` ensures that the
Kano–Matsuda blow-up graph $G^*$ has an even number of vertices. -/
theorem even_card_kmBlowupVert [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (g f : V → ℕ) (hgf : ∀ v, g v ≤ f v) (hfdeg : ∀ v, f v ≤ G.degree v) :
    Even (Nat.card (KMBlowupVert G g f (decide (Odd (∑ v : V, g v))))) := by
  let extra := decide (Odd (∑ v : V, g v))
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (kmBlowupVertEquiv G g f extra)]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, G.card_neighborSet_eq_degree]
  have hsum : (∑ v : V, (G.degree v - f v)) + (∑ v : V, (f v - g v)) +
      (∑ v : V, G.degree v) + (∑ v : V, g v) = 2 * ∑ v : V, G.degree v := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by have := hgf v; have := hfdeg v; omega
  have hle : ∑ v : V, g v ≤ ∑ v : V, G.degree v :=
    Finset.sum_le_sum fun v _ ↦ (hgf v).trans (hfdeg v)
  by_cases hodd : Odd (∑ v : V, g v)
  · simp only [extra, hodd, decide_true, ↓reduceIte]
    obtain ⟨k, _⟩ := hodd; exact ⟨(∑ v : V, G.degree v) - k, by omega⟩
  · simp only [extra, hodd, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨k, _⟩ := Nat.not_odd_iff_even.mp hodd; exact ⟨(∑ v : V, G.degree v) - k, by omega⟩

end BlowupGraph

section PerfectMatchingToFactor

variable {V : Type*}

/-- The spanning subgraph of `G` extracted from a subgraph `M` of $G^*$: an edge `{u, v}` is
retained iff its opposite darts `.dart d` and `.dart d.symm` are joined in `M`. -/
def factorOfKMBlowupSubgraph (G : SimpleGraph V) [G.LocallyFinite] (W : Set V)
    (g f : V → ℕ) (extra : Bool) (M : (G.kmBlowupGraph W g f extra).Subgraph) :
    SimpleGraph V where
  Adj u v := ∃ d : G.Dart, d.fst = u ∧ d.snd = v ∧ M.Adj (.dart d) (.dart d.symm)
  symm.symm := by
    rintro u v ⟨d, rfl, rfl, hadj⟩
    exact ⟨d.symm, rfl, rfl, by rw [Dart.symm_symm]; exact hadj.symm⟩
  loopless.irrefl := by rintro u ⟨d, rfl, hsnd, -⟩; exact d.fst_ne_snd hsnd.symm

@[grind =] theorem factorOfKMBlowupSubgraph_adj (G : SimpleGraph V) [G.LocallyFinite]
    (W : Set V) (g f : V → ℕ) (extra : Bool) (M : (G.kmBlowupGraph W g f extra).Subgraph)
    (u v : V) :
    (G.factorOfKMBlowupSubgraph W g f extra M).Adj u v ↔
      ∃ d : G.Dart, d.fst = u ∧ d.snd = v ∧ M.Adj (.dart d) (.dart d.symm) := Iff.rfl

theorem factorOfKMBlowupSubgraph_def (G : SimpleGraph V) [G.LocallyFinite] (W : Set V)
    (g f : V → ℕ) (extra : Bool) (M : (G.kmBlowupGraph W g f extra).Subgraph) :
    (G.factorOfKMBlowupSubgraph W g f extra M).Adj = fun u v ↦
      ∃ d : G.Dart, d.fst = u ∧ d.snd = v ∧ M.Adj (.dart d) (.dart d.symm) := by
  funext u v; exact propext (factorOfKMBlowupSubgraph_adj G W g f extra M u v)

/-- Every subgraph extracted via `SimpleGraph.factorOfKMBlowupSubgraph` is a spanning subgraph of
`G`. -/
theorem factorOfKMBlowupSubgraph_le (G : SimpleGraph V) [G.LocallyFinite] (W : Set V)
    (g f : V → ℕ) (extra : Bool) (M : (G.kmBlowupGraph W g f extra).Subgraph) :
    G.factorOfKMBlowupSubgraph W g f extra M ≤ G := by rintro u v ⟨d, rfl, rfl, -⟩; exact d.adj

/-- Every perfect matching `M` of the Kano–Matsuda blow-up graph $G^*$ projects via
`SimpleGraph.factorOfKMBlowupSubgraph` to a partial parity `(g, f)`-factor of `G` with respect to
`W`, assuming `g v ≤ f v ≤ G.degree v` everywhere and `g v ≡ f v [ZMOD 2]` on `W`. -/
theorem isPartialParityFactor_factorOfKMBlowupSubgraph {G : SimpleGraph V} [G.LocallyFinite]
    {W : Set V} {g f : V → ℕ} {extra : Bool}
    (hgf : ∀ v, g v ≤ f v) (hfdeg : ∀ v, f v ≤ G.degree v)
    (hmod : ∀ v ∈ W, (g v : ℤ) ≡ (f v : ℤ) [ZMOD 2])
    {M : (G.kmBlowupGraph W g f extra).Subgraph} (hM : M.IsPerfectMatching) :
    (G.factorOfKMBlowupSubgraph W g f extra M).IsPartialParityFactor W
      (fun v ↦ (g v : ℤ)) (fun v ↦ (f v : ℤ)) G := by
  classical
  refine isPartialParityFactor_iff.mpr ⟨G.factorOfKMBlowupSubgraph_le W g f extra M, fun v ↦ ?_⟩
  let F := G.factorOfKMBlowupSubgraph W g f extra M
  let Dv : Type _ := {d : G.Dart // d.fst = v}
  let eDv : Dv ≃ G.neighborSet v :=
    { toFun := fun ⟨d, hd⟩ ↦ ⟨d.snd, hd ▸ d.adj⟩, invFun := fun ⟨w, hw⟩ ↦ ⟨⟨(v, w), hw⟩, rfl⟩
      left_inv := fun ⟨_, hd⟩ ↦ Subtype.ext (Dart.ext _ _ (Prod.ext hd.symm rfl))
      right_inv := fun _ ↦ rfl }
  have : Fintype Dv := Fintype.ofEquiv _ eDv.symm
  have hDv_card : Nat.card Dv = G.degree v := by
    rw [Nat.card_congr eDv, Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
  let A_d : Set Dv := {d | M.Adj (.dart d.val) (.dart d.val.symm)}
  let B_d : Set Dv := {d | ∃ i : Fin (G.degree v - f v), M.Adj (.base ⟨v, i⟩) (.dart d.val)}
  let R_d : Set Dv := {d | ∃ j : Fin (f v - g v), M.Adj (.slack ⟨v, j⟩) (.dart d.val)}
  have hF_eq : (F.neighborSet v).ncard = A_d.ncard := by
    let e : A_d ≃ F.neighborSet v :=
      { toFun := fun ⟨⟨d, hd⟩, hadj⟩ ↦ ⟨d.snd, d, hd, rfl, hadj⟩
        invFun := fun ⟨w, hw⟩ ↦ ⟨⟨⟨(v, w), G.factorOfKMBlowupSubgraph_le W g f extra M hw⟩,
          rfl⟩, by
            have hadjG := G.factorOfKMBlowupSubgraph_le W g f extra M hw
            obtain ⟨d', h1, h2, hadj⟩ := hw
            exact (Dart.ext d' ⟨(v, w), hadjG⟩ (Prod.ext h1 h2)) ▸ hadj⟩
        left_inv := fun ⟨⟨_, hd⟩, _⟩ ↦
          Subtype.ext (Subtype.ext (Dart.ext _ _ (Prod.ext hd.symm rfl)))
        right_inv := fun _ ↦ rfl }
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact Nat.card_congr e.symm
  have hB_card : B_d.ncard = G.degree v - f v := by
    have hbase : ∀ i : Fin (G.degree v - f v), ∃ d : Dv, M.Adj (.base ⟨v, i⟩) (.dart d.val) := by
      intro i; obtain ⟨w, hiw, -⟩ := hM.1 (hM.2 (.base ⟨v, i⟩)); have hadj := hiw.adj_sub
      cases w with
      | base _ | slack _ | parity _ => simp at hadj
      | dart d => simp only [kmBlowupGraph_adj_base_dart] at hadj; exact ⟨⟨d, hadj⟩, hiw⟩
    let e : Fin (G.degree v - f v) ≃ B_d :=
      { toFun := fun i ↦ ⟨(hbase i).choose, i, (hbase i).choose_spec⟩
        invFun := fun ⟨_, hd⟩ ↦ hd.choose
        left_inv := fun i ↦ eq_of_heq (Sigma.mk.inj (KMBlowupVert.base.inj (hM.1.eq_of_adj_right
          (⟨i, (hbase i).choose_spec⟩ : (hbase i).choose ∈ B_d).choose_spec
          (hbase i).choose_spec))).2
        right_inv := fun ⟨_, hd⟩ ↦ Subtype.ext (Subtype.ext (KMBlowupVert.dart.inj
          (hM.1.eq_of_adj_left (hbase hd.choose).choose_spec hd.choose_spec))) }
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hR_le : R_d.ncard ≤ f v - g v := by
    rw [← Nat.card_coe_set_eq, ← Fintype.card_fin (f v - g v), ← Nat.card_eq_fintype_card]
    refine Nat.card_le_card_of_injective (fun ⟨_, hd⟩ ↦ hd.choose) fun ⟨_, h₁⟩ ⟨_, h₂⟩ heq ↦ ?_
    have h1' := h₁.choose_spec; rw [show h₁.choose = h₂.choose from heq] at h1'
    exact Subtype.ext (Subtype.ext (KMBlowupVert.dart.inj (hM.1.eq_of_adj_left h1' h₂.choose_spec)))
  have hdisj_AB : Disjoint A_d B_d :=
    Set.disjoint_left.mpr fun _ hA ⟨_, hB⟩ ↦ by cases hM.1.eq_of_adj_left hA hB.symm
  have hdisj_AR : Disjoint A_d R_d :=
    Set.disjoint_left.mpr fun _ hA ⟨_, hR⟩ ↦ by cases hM.1.eq_of_adj_left hA hR.symm
  have hdisj_BR : Disjoint B_d R_d :=
    Set.disjoint_left.mpr fun _ ⟨_, hB⟩ ⟨_, hR⟩ ↦ by cases hM.1.eq_of_adj_left hB.symm hR.symm
  have hunion : A_d ∪ B_d ∪ R_d = Set.univ := by
    ext d; simp only [Set.mem_union, Set.mem_univ, iff_true]
    obtain ⟨w, hdw, -⟩ := hM.1 (hM.2 (.dart d.val)); have hadj := hdw.adj_sub
    cases w with
    | parity _ => simp at hadj
    | base p =>
      simp only [kmBlowupGraph_adj_dart_base] at hadj; rcases p with ⟨u, i⟩
      obtain rfl : u = v := hadj.symm.trans d.property; exact Or.inl (Or.inr ⟨i, hdw.symm⟩)
    | slack p =>
      simp only [kmBlowupGraph_adj_dart_slack] at hadj; rcases p with ⟨u, j⟩
      obtain rfl : u = v := hadj.symm.trans d.property; exact Or.inr ⟨j, hdw.symm⟩
    | dart _ =>
      simp only [kmBlowupGraph_adj_dart_dart] at hadj
      rw [hadj] at hdw; exact Or.inl (Or.inl hdw)
  have hsum_d : A_d.ncard + B_d.ncard + R_d.ncard = G.degree v := by
    rw [← Set.ncard_union_eq hdisj_AB (Set.toFinite _) (Set.toFinite _),
      ← Set.ncard_union_eq (Set.disjoint_union_left.mpr ⟨hdisj_AR, hdisj_BR⟩)
        (Set.toFinite _) (Set.toFinite _), hunion, Set.ncard_univ, hDv_card]
  have hgf_v := hgf v; have hfd_v := hfdeg v; rw [hF_eq]
  refine ⟨by omega, by omega, fun hvW ↦ ⟨?_, hmod v hvW⟩⟩
  let S_rem : Set (Fin (f v - g v)) := {j | ¬ ∃ d : Dv, M.Adj (.slack ⟨v, j⟩) (.dart d.val)}
  have hS_compl : S_remᶜ.ncard = R_d.ncard := by
    let e : R_d ≃ ↑(S_remᶜ) :=
      { toFun := fun ⟨d, hd⟩ ↦ ⟨hd.choose, fun hnot ↦ hnot ⟨d, hd.choose_spec⟩⟩
        invFun := fun ⟨j, hj⟩ ↦
          have hex : ∃ d : Dv, M.Adj (.slack ⟨v, j⟩) (.dart d.val) := by_contra fun hn ↦ hj hn
          ⟨hex.choose, j, hex.choose_spec⟩
        left_inv := fun ⟨d, hd⟩ ↦
          have hex : ∃ d' : Dv, M.Adj (.slack ⟨v, hd.choose⟩) (.dart d'.val) := ⟨d, hd.choose_spec⟩
          Subtype.ext (Subtype.ext (KMBlowupVert.dart.inj
            (hM.1.eq_of_adj_left hex.choose_spec hd.choose_spec)))
        right_inv := fun ⟨j, hj⟩ ↦ by
          have hex : ∃ d : Dv, M.Adj (.slack ⟨v, j⟩) (.dart d.val) := by_contra fun hn ↦ hj hn
          have hdR : hex.choose ∈ R_d := ⟨j, hex.choose_spec⟩
          exact Subtype.ext (eq_of_heq (Sigma.mk.inj (KMBlowupVert.slack.inj
            (hM.1.eq_of_adj_right hdR.choose_spec hex.choose_spec))).2) }
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact (Nat.card_congr e).symm
  have hS_partner : ∀ j ∈ S_rem, ∃ j' : Fin (f v - g v),
      M.Adj (.slack ⟨v, j⟩) (.slack ⟨v, j'⟩) ∧ j' ∈ S_rem ∧ j' ≠ j := by
    intro j hj; obtain ⟨w, hjw, -⟩ := hM.1 (hM.2 (.slack ⟨v, j⟩)); have hadj := hjw.adj_sub
    cases w with
    | base _ => simp at hadj
    | dart d => simp only [kmBlowupGraph_adj_slack_dart] at hadj; exact (hj ⟨⟨d, hadj⟩, hjw⟩).elim
    | parity _ => simp only [kmBlowupGraph_adj_slack_parity] at hadj; exact (hadj hvW).elim
    | slack p =>
      simp only [kmBlowupGraph_adj_slack_slack] at hadj; rcases p with ⟨u, j'⟩
      obtain rfl : u = v := by
        rcases hadj.2 with ⟨_, h⟩ | ⟨hnW, _⟩; exacts [h.symm, (hnW hvW).elim]
      refine ⟨j', hjw, fun ⟨_, hd⟩ ↦ ?_, fun heq ↦ hadj.1 (by rw [heq])⟩
      cases hM.1.eq_of_adj_left hjw.symm hd
  let τ : Fin (f v - g v) → Fin (f v - g v) :=
    fun j ↦ if hj : j ∈ S_rem then (hS_partner j hj).choose else j
  have hS_even : Even S_rem.ncard := by
    refine even_ncard_of_involutive (Set.toFinite S_rem) τ ?_ ?_ ?_
    · intro j hj; simp only [τ, hj, ↓reduceDIte]; exact (hS_partner j hj).choose_spec.2.1
    · intro j hj
      have hspec := (hS_partner j hj).choose_spec
      have hspec2 :=
        (hS_partner (τ j) (by simp only [τ, hj, ↓reduceDIte]; exact hspec.2.1)).choose_spec
      simp only [τ, hj, ↓reduceDIte, hspec.2.1] at hspec2 ⊢
      exact eq_of_heq (Sigma.mk.inj (KMBlowupVert.slack.inj
        (hM.1.eq_of_adj_left hspec2.1 hspec.1.symm))).2
    · intro j hj; simp only [τ, hj, ↓reduceDIte]; exact (hS_partner j hj).choose_spec.2.2
  have hS_add : S_rem.ncard + R_d.ncard = f v - g v := by
    rw [← hS_compl, Set.ncard_add_ncard_compl S_rem, Nat.card_eq_fintype_card, Fintype.card_fin]
  obtain ⟨r, _⟩ := hS_even; have hA_eq : A_d.ncard = g v + 2 * r := by omega
  rw [hA_eq, Int.ModEq]; omega

end PerfectMatchingToFactor

section Examples

/-- Concrete example: the Kano–Matsuda blow-up of `K₂` with bounds `g = f = 1` and `extra = false`
admits an explicit perfect matching (pairing opposite darts), whose projection via
`SimpleGraph.factorOfKMBlowupSubgraph` is a partial parity `(1, 1)`-factor of `K₂`. -/
theorem hasPartialParityFactor_top_fin_two_of_kmBlowup :
    (⊤ : SimpleGraph (Fin 2)).HasPartialParityFactor ({0} : Set (Fin 2))
      (fun _ ↦ (1 : ℤ)) (fun _ ↦ (1 : ℤ)) := by
  let G : SimpleGraph (Fin 2) := ⊤
  let G' := G.kmBlowupGraph ({0} : Set (Fin 2)) (fun _ ↦ 1) (fun _ ↦ 1) false
  have hdeg : ∀ v : Fin 2, G.degree v = 1 := fun v ↦ by fin_cases v <;> decide
  have hPM : (⊤ : G'.Subgraph).IsPerfectMatching := by
    refine ⟨fun x _ ↦ ?_, fun _ ↦ Set.mem_univ _⟩
    cases x with
    | base p => exfalso; have := p.2.isLt; have := hdeg p.1; omega
    | slack p => exfalso; exact Nat.not_lt_zero _ p.2.isLt
    | parity i => exfalso; exact Nat.not_lt_zero _ i.isLt
    | dart d =>
      refine ⟨.dart d.symm, by simp [G'], fun y hy ↦ ?_⟩
      cases y with
      | base p => exfalso; have := p.2.isLt; have := hdeg p.1; omega
      | slack p => exfalso; exact Nat.not_lt_zero _ p.2.isLt
      | parity i => exfalso; exact Nat.not_lt_zero _ i.isLt
      | dart d' =>
        simp only [Subgraph.top_adj, G', kmBlowupGraph_adj_dart_dart] at hy
        exact congrArg KMBlowupVert.dart hy
  exact ⟨_, isPartialParityFactor_factorOfKMBlowupSubgraph
    (fun _ ↦ le_rfl) (fun v ↦ by rw [hdeg v])
    (fun _ _ ↦ Int.ModEq.refl _) hPM⟩

/-- Concrete example: the blow-up vertex set of the edgeless graph on `Fin 3` with `g = f = 0`
and `extra = true` has cardinality `1` (odd), showing that the parity-adjustment flag
`extra = decide (Odd (∑ v, g v))` is sharp for `SimpleGraph.even_card_kmBlowupVert`. -/
theorem card_kmBlowupVert_bot_fin_three :
    Nat.card (KMBlowupVert (⊥ : SimpleGraph (Fin 3)) (fun _ ↦ 0) (fun _ ↦ 0) true) = 1 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (kmBlowupVertEquiv _ _ _ _)]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin,
    ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_bot,
    Finset.card_empty]
  decide

end Examples

end SimpleGraph
