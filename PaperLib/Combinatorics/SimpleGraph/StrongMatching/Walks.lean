module

public import PaperLib.Combinatorics.SimpleGraph.StrongMatching.Balls

import Mathlib.Analysis.MeanInequalities

/-!
# Walk Tuples, Bounded-Length Simple Paths, and Reversible Walk Bounds

This module develops bounded-length simple-path counts and reversible walk-weight degree-power
inequalities for finite simple graphs (`SimpleGraph V`), building on `SimpleGraph.closedBallFinset`
and `SimpleGraph.puncturedBallFinset`:

1. **Walk tuples and simple-path tuples (`SimpleGraph.IsWalkTuple`,
   `SimpleGraph.walkTupleFinset`, `SimpleGraph.IsSimplePathTuple`,
   `SimpleGraph.simplePathLayerFinset`, `SimpleGraph.simplePathTupleFinset`,
   `SimpleGraph.simplePathCount`)**:
   length-$s$ walk tuples $W_s(G) \subseteq V^{s+1}$, geodesic injectivity and exact prefix
   distances for shortest walks, $p_0(u) = 0$, $p_1(u) = d_G(u)$, $|B_r^\circ(u)| \le p_r(u)$,
   and `Set.ncard` bridges to Mathlib's `SimpleGraph.Walk`.
2. **Reversible walk weights and degree-power bounds (`SimpleGraph.reversibleWalkWeight`)**:
   the reversible weight $w(\mathbf{z}) = \prod_{0 < j < s} d_G(z_j)^{-1}$ on $W_s(G)$,
   vertex-pinned sum identities, the AM--GM degree-power inequality
   $|W_s(G)| \le \sum_{v \in V} d_G(v)^s$ for $s \ge 1$, and the simple-path degree-moment bound
   $\sum_{u \in V} d_G(u) p_r(u) \le \sum_{s=2}^{r+1} \sum_{v \in V} d_G(v)^s$.
3. **Concrete witness**: `SimpleGraph.pathGraph_three_walk_witness`.

## Main declarations

- **Walk tuples and simple paths**: `SimpleGraph.IsWalkTuple`, `SimpleGraph.isWalkTuple_def`,
  `SimpleGraph.isWalkTuple_iff`, `SimpleGraph.IsWalkTuple.edist_eq_of_edist_last_eq`,
  `SimpleGraph.IsWalkTuple.toWalk`, `SimpleGraph.walkTupleFinset`,
  `SimpleGraph.mem_walkTupleFinset`, `SimpleGraph.card_walkTupleFinset_zero`,
  `SimpleGraph.card_walkTupleFinset_one`, `SimpleGraph.card_walkTupleFinset_eq_ncard_setOf_walk`,
  `SimpleGraph.IsSimplePathTuple`, `SimpleGraph.isSimplePathTuple_def`,
  `SimpleGraph.isSimplePathTuple_iff`, `SimpleGraph.IsWalkTuple.isSimplePathTuple_of_edist_eq`,
  `SimpleGraph.exists_simplePathTuple_of_edist_eq`, `SimpleGraph.simplePathLayerFinset`,
  `SimpleGraph.simplePathTupleFinset`, `SimpleGraph.simplePathCount`,
  `SimpleGraph.simplePathCount_def`, `SimpleGraph.simplePathCount_eq_sum`,
  `SimpleGraph.simplePathCount_zero`, `SimpleGraph.simplePathCount_one`,
  `SimpleGraph.simplePathCount_mono`, `SimpleGraph.degree_le_simplePathCount`,
  `SimpleGraph.card_puncturedBallFinset_le_simplePathCount`,
  `SimpleGraph.simplePathCount_eq_ncard_setOf_isPath`.
- **Reversible walk bounds**: `SimpleGraph.reversibleWalkWeight`,
  `SimpleGraph.reversibleWalkWeight_def`, `SimpleGraph.IsWalkTuple.reversibleWalkWeight_pos`,
  `SimpleGraph.sum_reversibleWalkWeight_filter_zero_eq_degree`,
  `SimpleGraph.sum_reversibleWalkWeight_filter_eq_degree`,
  `SimpleGraph.card_walkTupleFinset_le`, `SimpleGraph.sum_degree_mul_simplePathCount_le`.
- **Concrete witness**: `SimpleGraph.pathGraph_three_walk_witness`.

## References

* Ghurumuruhan Ganesan, *Strong and Weighted Matchings in Inhomogenous Random Graphs*,
  arXiv:2108.07650 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Walk Tuples and Simple-Path Tuples -/

section WalkTuples

variable {V : Type*}

/-- A tuple `z : Fin (s + 1) → V` is an `s`-edge walk tuple in `G` if consecutive entries are
adjacent: `G.Adj (z i.castSucc) (z i.succ)` for all `i : Fin s`. -/
@[expose]
def IsWalkTuple (G : SimpleGraph V) {s : ℕ} (z : Fin (s + 1) → V) : Prop :=
  ∀ i : Fin s, G.Adj (z i.castSucc) (z i.succ)

/-- Definitional expansion of `SimpleGraph.IsWalkTuple`. -/
theorem isWalkTuple_def (G : SimpleGraph V) {s : ℕ} (z : Fin (s + 1) → V) :
    G.IsWalkTuple z = ∀ i : Fin s, G.Adj (z i.castSucc) (z i.succ) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsWalkTuple`. -/
@[grind =]
theorem isWalkTuple_iff {G : SimpleGraph V} {s : ℕ} {z : Fin (s + 1) → V} :
    G.IsWalkTuple z ↔ ∀ i : Fin s, G.Adj (z i.castSucc) (z i.succ) :=
  Iff.rfl

/-- Every `0`-edge tuple `z : Fin 1 → V` is a walk tuple. -/
@[simp]
theorem isWalkTuple_zero (G : SimpleGraph V) (z : Fin 1 → V) : G.IsWalkTuple z :=
  fun i ↦ i.elim0

/-- A `1`-edge tuple `z : Fin 2 → V` is a walk tuple iff `G.Adj (z 0) (z 1)`. -/
@[simp]
theorem isWalkTuple_one_iff {G : SimpleGraph V} {z : Fin 2 → V} :
    G.IsWalkTuple z ↔ G.Adj (z 0) (z 1) :=
  ⟨fun h ↦ h 0, fun h i ↦ (Fin.eq_zero i) ▸ h⟩

/-- Prepending a vertex `y` to a walk tuple `z` yields a walk tuple iff `G.Adj y (z 0)` and
`G.IsWalkTuple z`. -/
@[simp]
theorem isWalkTuple_cons_iff {G : SimpleGraph V} {s : ℕ} {y : V} {z : Fin (s + 1) → V} :
    G.IsWalkTuple (Fin.cons y z) ↔ G.Adj y (z 0) ∧ G.IsWalkTuple z := by
  refine ⟨fun h ↦ ⟨?_, fun i ↦ ?_⟩, fun ⟨hadj, hz⟩ i ↦ ?_⟩
  · simpa using h 0
  · simpa using h i.succ
  · cases i using Fin.cases with
    | zero => simpa using hadj
    | succ k => simpa using hz k

/-- Appending a vertex `w` to a walk tuple `z` yields a walk tuple iff `G.IsWalkTuple z` and
`G.Adj (z (Fin.last s)) w`. -/
@[simp]
theorem isWalkTuple_snoc_iff {G : SimpleGraph V} {s : ℕ} {z : Fin (s + 1) → V} {w : V} :
    G.IsWalkTuple (Fin.snoc z w) ↔ G.IsWalkTuple z ∧ G.Adj (z (Fin.last s)) w := by
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, ?_⟩, fun ⟨hz, hadj⟩ i ↦ ?_⟩
  · have hi := h i.castSucc
    rwa [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc] at hi
  · have hlast := h (Fin.last s)
    rwa [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last] at hlast
  · cases i using Fin.lastCases with
    | last => rwa [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
    | cast k => rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]; exact hz k

/-- Reversing a walk tuple preserves the walk-tuple property. -/
@[simp]
theorem isWalkTuple_reverse_iff {G : SimpleGraph V} {s : ℕ} {z : Fin (s + 1) → V} :
    G.IsWalkTuple (z ∘ Fin.rev) ↔ G.IsWalkTuple z := by
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have hi := h i.rev
    simp only [Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ, Fin.rev_rev] at hi
    exact hi.symm
  · simpa [Fin.rev_castSucc, Fin.rev_succ] using (h i.rev).symm

/-- Consecutive vertices of a walk tuple are adjacent. -/
theorem IsWalkTuple.adj {G : SimpleGraph V} {s : ℕ} {z : Fin (s + 1) → V} (hz : G.IsWalkTuple z)
    (i : Fin s) : G.Adj (z i.castSucc) (z i.succ) :=
  hz i

/-- Index-based adjacency along a walk tuple. -/
theorem IsWalkTuple.adj_of_lt {G : SimpleGraph V} {s : ℕ} {z : Fin (s + 1) → V}
    (hz : G.IsWalkTuple z) {i : ℕ} (hi : i < s) :
    G.Adj (z ⟨i, Nat.lt_succ_of_lt hi⟩) (z ⟨i + 1, Nat.succ_lt_succ hi⟩) :=
  hz ⟨i, hi⟩

/-- Taking `Fin.tail` of a walk tuple preserves `IsWalkTuple`. -/
theorem IsWalkTuple.tail {G : SimpleGraph V} {s : ℕ} {z : Fin (s + 2) → V}
    (hz : G.IsWalkTuple z) : G.IsWalkTuple (Fin.tail z) := by
  intro i
  have hi := hz i.succ
  dsimp only [Fin.tail]
  rw [Fin.succ_castSucc]
  exact hi

/-- The extended distance between two positions along a walk tuple is at most the index gap. -/
theorem IsWalkTuple.edist_le_sub {G : SimpleGraph V} {s : ℕ} {z : Fin (s + 1) → V}
    (hz : G.IsWalkTuple z) {a b : Fin (s + 1)} (hab : a ≤ b) :
    G.edist (z a) (z b) ≤ ((b.val - a.val : ℕ) : ℕ∞) := by
  suffices h : ∀ d : ℕ, ∀ (ha : a.val + d ≤ s),
      G.edist (z a) (z ⟨a.val + d, Nat.lt_succ_of_le ha⟩) ≤ d by
    have ha : a.val + (b.val - a.val) ≤ s := by
      have hb := Nat.le_of_lt_succ b.isLt
      have hle : a.val ≤ b.val := hab
      omega
    have heq : (⟨a.val + (b.val - a.val), Nat.lt_succ_of_le ha⟩ : Fin (s + 1)) = b := by
      ext; dsimp; have hle : a.val ≤ b.val := hab; omega
    simpa [heq] using h (b.val - a.val) ha
  intro d
  induction d with
  | zero => intro ha; simp
  | succ d ih =>
    intro ha
    have hadj : G.Adj (z ⟨a.val + d, by omega⟩) (z ⟨a.val + d + 1, Nat.lt_succ_of_le ha⟩) :=
      hz.adj_of_lt (by omega)
    have h1 : G.edist (z ⟨a.val + d, by omega⟩) (z ⟨a.val + d + 1, Nat.lt_succ_of_le ha⟩) ≤ 1 :=
      (edist_eq_one_iff_adj.mpr hadj).le
    calc G.edist (z a) (z ⟨a.val + (d + 1), Nat.lt_succ_of_le ha⟩)
        ≤ G.edist (z a) (z ⟨a.val + d, by omega⟩) +
            G.edist (z ⟨a.val + d, by omega⟩) (z ⟨a.val + d + 1, Nat.lt_succ_of_le ha⟩) :=
          G.edist_triangle
      _ ≤ (d : ℕ∞) + 1 := add_le_add (ih (by omega)) h1
      _ = ((d + 1 : ℕ) : ℕ∞) := by push_cast; rfl

/-- The extended distance between the endpoints of a walk tuple is at most its length `s`. -/
theorem IsWalkTuple.edist_le {G : SimpleGraph V} {s : ℕ} {z : Fin (s + 1) → V}
    (hz : G.IsWalkTuple z) : G.edist (z 0) (z (Fin.last s)) ≤ s := by
  simpa using hz.edist_le_sub (Fin.zero_le (Fin.last s))

/-- Every shortest walk tuple `z : Fin (j + 1) → V` satisfies `G.edist (z 0) (z i) = i.val` for
all `i : Fin (j + 1)`. -/
theorem IsWalkTuple.edist_eq_of_edist_last_eq {G : SimpleGraph V} {j : ℕ} {z : Fin (j + 1) → V}
    (hz : G.IsWalkTuple z) (hmin : G.edist (z 0) (z (Fin.last j)) = j) (i : Fin (j + 1)) :
    G.edist (z 0) (z i) = i.val := by
  have h1 : G.edist (z 0) (z i) ≤ (i.val : ℕ∞) := by
    simpa using hz.edist_le_sub (Fin.zero_le i)
  have h2 : G.edist (z i) (z (Fin.last j)) ≤ ((j - i.val : ℕ) : ℕ∞) := by
    simpa using hz.edist_le_sub (Fin.le_last i)
  have htri : (j : ℕ∞) ≤ G.edist (z 0) (z i) + G.edist (z i) (z (Fin.last j)) := by
    rw [← hmin]; exact G.edist_triangle
  have hne1 : G.edist (z 0) (z i) ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top i.val) h1
  have hne2 : G.edist (z i) (z (Fin.last j)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top (j - i.val)) h2
  have h1' : (G.edist (z 0) (z i)).toNat ≤ i.val := by
    rw [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat hne1]; exact h1
  have h2' : (G.edist (z i) (z (Fin.last j))).toNat ≤ j - i.val := by
    rw [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat hne2]; exact h2
  have htri' : j ≤ (G.edist (z 0) (z i)).toNat + (G.edist (z i) (z (Fin.last j))).toNat := by
    rw [← Nat.cast_le (α := ℕ∞), Nat.cast_add, ENat.natCast_toNat hne1, ENat.natCast_toNat hne2]
    exact htri
  have hi : i.val ≤ j := Nat.le_of_lt_succ i.isLt
  have hnat : (G.edist (z 0) (z i)).toNat = i.val := by omega
  rw [← ENat.natCast_toNat hne1, hnat]

/-- Shifting a walk tuple by `Fin.succ` preserves `IsWalkTuple`. -/
theorem IsWalkTuple.shift {G : SimpleGraph V} {s : ℕ} {z : Fin (s + 2) → V}
    (hz : G.IsWalkTuple z) : G.IsWalkTuple (fun i : Fin (s + 1) ↦ z i.succ) := by
  intro i
  have hi := hz i.succ
  dsimp only
  rw [Fin.succ_castSucc]
  exact hi

/-- Convert a walk tuple `z : Fin (s + 1) → V` into a `G.Walk (z 0) (z (Fin.last s))`. -/
def IsWalkTuple.toWalk {G : SimpleGraph V} :
    ∀ {s : ℕ} {z : Fin (s + 1) → V}, G.IsWalkTuple z → G.Walk (z 0) (z (Fin.last s))
  | 0, z, _ => (@Walk.nil V G (z 0)).copy rfl (congrArg z (Fin.last_zero.symm))
  | _ + 1, z, hz =>
    (Walk.cons (hz 0) (IsWalkTuple.toWalk hz.shift)).copy
      (congrArg z Fin.castSucc_zero) (congrArg z (Fin.succ_last _))

private lemma walk_getVert_copy {G : SimpleGraph V} {u v u' v' : V} (p : G.Walk u v)
    (hu : u = u') (hv : v = v') (i : ℕ) : (p.copy hu hv).getVert i = p.getVert i := by
  subst hu hv; rfl

/-- The walk produced by `IsWalkTuple.toWalk` has length `s`. -/
@[simp]
theorem IsWalkTuple.length_toWalk {G : SimpleGraph V} :
    ∀ {s : ℕ} {z : Fin (s + 1) → V} (hz : G.IsWalkTuple z), hz.toWalk.length = s
  | 0, _, _ => by simp [IsWalkTuple.toWalk]
  | _ + 1, _, hz => by
    rw [IsWalkTuple.toWalk, Walk.length_copy, Walk.length_cons, length_toWalk hz.shift]

/-- The `i`-th vertex of `hz.toWalk` agrees with `z i`. -/
@[simp]
theorem IsWalkTuple.getVert_toWalk {G : SimpleGraph V} :
    ∀ {s : ℕ} {z : Fin (s + 1) → V} (hz : G.IsWalkTuple z) (i : Fin (s + 1)),
      hz.toWalk.getVert i.val = z i
  | 0, z, _, i => by rw [Fin.eq_zero i]; simp [IsWalkTuple.toWalk]
  | _ + 1, z, hz, i => by
    rw [IsWalkTuple.toWalk, walk_getVert_copy]
    cases i using Fin.cases with
    | zero => simp [Fin.castSucc_zero]
    | succ k => rw [Fin.val_succ, Walk.getVert_cons_succ]; exact getVert_toWalk hz.shift k

private lemma walk_support_eq_ofFn {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.support = List.ofFn fun i : Fin (p.length + 1) ↦ p.getVert i.val := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  rw [List.getElem_ofFn, p.support_getElem_eq_getVert]

private lemma sigma_walk_getVert_eq {G : SimpleGraph V} {u₁ v₁ u₂ v₂ : V}
    {p₁ : G.Walk u₁ v₁} {p₂ : G.Walk u₂ v₂}
    (h : (⟨u₁, v₁, p₁⟩ : Σ u v : V, G.Walk u v) = ⟨u₂, v₂, p₂⟩) (i : ℕ) :
    p₁.getVert i = p₂.getVert i := by
  cases h; rfl

private lemma sigma_walk_eq_of_support {G : SimpleGraph V} {u₁ v₁ u₂ v₂ : V}
    {p₁ : G.Walk u₁ v₁} {p₂ : G.Walk u₂ v₂} (hu : u₁ = u₂) (hv : v₁ = v₂)
    (hs : p₁.support = p₂.support) :
    (⟨u₁, v₁, p₁⟩ : Σ u v : V, G.Walk u v) = ⟨u₂, v₂, p₂⟩ := by
  subst hu hv
  exact congrArg (fun p ↦ (⟨u₁, v₁, p⟩ : Σ u v : V, G.Walk u v)) (Walk.ext_support hs)

/-- The finite set $W_s(G)$ of all `s`-edge walk tuples in a finite simple graph `G`. -/
@[expose]
noncomputable def walkTupleFinset (G : SimpleGraph V) [Fintype V] (s : ℕ) :
    Finset (Fin (s + 1) → V) := by
  classical exact Finset.univ.filter (G.IsWalkTuple (s := s))

/-- Definitional expansion of `SimpleGraph.walkTupleFinset`. -/
theorem walkTupleFinset_def (G : SimpleGraph V) [Fintype V] (s : ℕ) :
    G.walkTupleFinset s = by classical exact Finset.univ.filter (G.IsWalkTuple (s := s)) :=
  rfl

/-- Membership in `G.walkTupleFinset s` is equivalent to `G.IsWalkTuple z`. -/
@[simp, grind =]
theorem mem_walkTupleFinset {G : SimpleGraph V} [Fintype V] {s : ℕ} {z : Fin (s + 1) → V} :
    z ∈ G.walkTupleFinset s ↔ G.IsWalkTuple z := by
  classical simp [walkTupleFinset]

/-- The `0`-edge walk tuples are all `1`-tuples in `V`, so `|W_0(G)| = |V|`. -/
theorem card_walkTupleFinset_zero (G : SimpleGraph V) [Fintype V] :
    (G.walkTupleFinset 0).card = Fintype.card V := by
  have huniv : G.walkTupleFinset 0 = Finset.univ := by ext z; simp
  rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_one]

/-- The `1`-edge walk tuples biject with pairs `(u, v)` of adjacent vertices, so
`|W_1(G)| = ∑ v : V, G.degree v`. -/
theorem card_walkTupleFinset_one (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    (G.walkTupleFinset 1).card = ∑ v : V, G.degree v := by
  have hbij : (G.walkTupleFinset 1).card =
      (Finset.univ.sigma fun u : V ↦ G.neighborFinset u).card := by
    refine Finset.card_bij (fun z _ ↦ ⟨z 0, z 1⟩)
      (fun z hz ↦ by rw [mem_walkTupleFinset, isWalkTuple_one_iff] at hz; simp [hz])
      (fun z₁ _ z₂ _ heq ↦ by
        ext i; fin_cases i
        · exact congrArg Sigma.fst heq
        · simpa using congrArg Sigma.snd heq)
      (fun ⟨u, v⟩ huv ↦ by
        simp only [Finset.mem_sigma, Finset.mem_univ, mem_neighborFinset, true_and] at huv
        exact ⟨![u, v], by simp [huv], rfl⟩)
  rw [hbij, Finset.card_sigma]
  simp [card_neighborFinset_eq_degree]

/-- Bridge between `G.walkTupleFinset s` and the `Set.ncard` of all length-`s` `SimpleGraph.Walk`
paths in `G`. -/
theorem card_walkTupleFinset_eq_ncard_setOf_walk (G : SimpleGraph V) [Fintype V] (s : ℕ) :
    (G.walkTupleFinset s).card =
      ({w : Σ u v : V, G.Walk u v | w.2.2.length = s} : Set _).ncard := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr
    (fun z hz ↦ ⟨z 0, z (Fin.last s), (mem_walkTupleFinset.mp hz).toWalk⟩) ?_ ?_ ?_
  · intro z hz
    exact (mem_walkTupleFinset.mp hz).length_toWalk
  · intro z₁ z₂ hz₁ hz₂ heq
    ext i
    rw [← (mem_walkTupleFinset.mp hz₁).getVert_toWalk i,
      ← (mem_walkTupleFinset.mp hz₂).getVert_toWalk i]
    exact sigma_walk_getVert_eq heq i.val
  · rintro ⟨u, v, p⟩ hp
    change p.length = s at hp
    let z : Fin (s + 1) → V := fun i ↦ p.getVert i.val
    have hz : G.IsWalkTuple z := fun i ↦ p.adj_getVert_succ (by rw [hp]; exact i.isLt)
    refine ⟨z, by simpa using hz, sigma_walk_eq_of_support ?_ ?_ ?_⟩
    · simp [z]
    · simp [z, ← hp]
    · rw [walk_support_eq_ofFn, walk_support_eq_ofFn]
      refine List.ext_getElem (by simp [hp]) fun i hi1 hi2 ↦ ?_
      rw [List.getElem_ofFn, List.getElem_ofFn]
      exact hz.getVert_toWalk ⟨i, by simpa using hi1⟩

/-- A tuple `z : Fin (j + 1) → V` is a *simple-path tuple* (injective walk) in `G` if `z` is
injective and `G.IsWalkTuple z`. -/
@[expose]
def IsSimplePathTuple (G : SimpleGraph V) {j : ℕ} (z : Fin (j + 1) → V) : Prop :=
  Function.Injective z ∧ G.IsWalkTuple z

/-- Definitional expansion of `SimpleGraph.IsSimplePathTuple`. -/
theorem isSimplePathTuple_def (G : SimpleGraph V) {j : ℕ} (z : Fin (j + 1) → V) :
    G.IsSimplePathTuple z = (Function.Injective z ∧ G.IsWalkTuple z) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsSimplePathTuple`. -/
@[grind =]
theorem isSimplePathTuple_iff {G : SimpleGraph V} {j : ℕ} {z : Fin (j + 1) → V} :
    G.IsSimplePathTuple z ↔ Function.Injective z ∧ G.IsWalkTuple z :=
  Iff.rfl

/-- Every `0`-edge tuple `z : Fin 1 → V` is a simple-path tuple. -/
@[simp]
theorem isSimplePathTuple_zero (G : SimpleGraph V) (z : Fin 1 → V) : G.IsSimplePathTuple z :=
  ⟨Function.injective_of_subsingleton z, G.isWalkTuple_zero z⟩

/-- A `1`-edge tuple `z : Fin 2 → V` is a simple-path tuple iff `G.Adj (z 0) (z 1)`. -/
@[simp]
theorem isSimplePathTuple_one_iff {G : SimpleGraph V} {z : Fin 2 → V} :
    G.IsSimplePathTuple z ↔ G.Adj (z 0) (z 1) := by
  rw [isSimplePathTuple_iff, isWalkTuple_one_iff]
  refine ⟨fun h ↦ h.2, fun hadj ↦ ⟨fun i k hik ↦ ?_, hadj⟩⟩
  fin_cases i <;> fin_cases k <;> simp_all [hadj.ne, hadj.ne.symm]

/-- Prepending a vertex `y ∉ Set.range z` to a simple-path tuple `z` with `G.Adj y (z 0)` yields a
simple-path tuple. -/
@[simp]
theorem isSimplePathTuple_cons_iff {G : SimpleGraph V} {j : ℕ} {y : V} {z : Fin (j + 1) → V} :
    G.IsSimplePathTuple (Fin.cons y z) ↔
      y ∉ Set.range z ∧ G.Adj y (z 0) ∧ G.IsSimplePathTuple z := by
  rw [isSimplePathTuple_iff, Fin.cons_injective_iff, isWalkTuple_cons_iff, isSimplePathTuple_iff]
  tauto

/-- Appending a vertex `w ∉ Set.range z` to a simple-path tuple `z` with `G.Adj (z (Fin.last j)) w`
yields a simple-path tuple. -/
@[simp]
theorem isSimplePathTuple_snoc_iff {G : SimpleGraph V} {j : ℕ} {z : Fin (j + 1) → V} {w : V} :
    G.IsSimplePathTuple (Fin.snoc z w) ↔
      w ∉ Set.range z ∧ G.Adj (z (Fin.last j)) w ∧ G.IsSimplePathTuple z := by
  rw [isSimplePathTuple_iff, isWalkTuple_snoc_iff, isSimplePathTuple_iff]
  have hinj : Function.Injective (Fin.snoc z w) ↔ w ∉ Set.range z ∧ Function.Injective z := by
    refine ⟨fun h ↦ ⟨?_, fun a b hab ↦ ?_⟩, fun ⟨hw, hz⟩ a b hab ↦ ?_⟩
    · rintro ⟨i, rfl⟩
      exact (Fin.castSucc_ne_last i) (h (by simp))
    · exact Fin.castSucc_inj.mp (h (by simpa using hab))
    · cases a using Fin.lastCases with
      | last =>
        cases b using Fin.lastCases with
        | last => rfl
        | cast k => exact absurd ⟨k, by simpa using hab.symm⟩ hw
      | cast a' =>
        cases b using Fin.lastCases with
        | last => exact absurd ⟨a', by simpa using hab⟩ hw
        | cast b' => simp only [Fin.snoc_castSucc] at hab; rw [hz hab]
  rw [hinj]
  tauto

/-- Reversing a simple-path tuple preserves the simple-path property. -/
@[simp]
theorem isSimplePathTuple_reverse_iff {G : SimpleGraph V} {j : ℕ} {z : Fin (j + 1) → V} :
    G.IsSimplePathTuple (z ∘ Fin.rev) ↔ G.IsSimplePathTuple z := by
  rw [isSimplePathTuple_iff, isSimplePathTuple_iff, isWalkTuple_reverse_iff]
  refine ⟨fun ⟨hinj, hw⟩ ↦ ⟨?_, hw⟩, fun ⟨hinj, hw⟩ ↦ ⟨hinj.comp Fin.rev_injective, hw⟩⟩
  have hcomp : z = (z ∘ Fin.rev) ∘ Fin.rev := by ext i; simp
  rw [hcomp]
  exact hinj.comp Fin.rev_injective

/-- Every simple-path tuple is injective. -/
theorem IsSimplePathTuple.injective {G : SimpleGraph V} {j : ℕ} {z : Fin (j + 1) → V}
    (hz : G.IsSimplePathTuple z) : Function.Injective z :=
  hz.1

/-- Every simple-path tuple is a walk tuple. -/
theorem IsSimplePathTuple.isWalkTuple {G : SimpleGraph V} {j : ℕ} {z : Fin (j + 1) → V}
    (hz : G.IsSimplePathTuple z) : G.IsWalkTuple z :=
  hz.2

/-- The walk associated to a simple-path tuple is a simple path `SimpleGraph.Walk.IsPath`. -/
theorem IsSimplePathTuple.isPath_toWalk {G : SimpleGraph V} {j : ℕ} {z : Fin (j + 1) → V}
    (hz : G.IsSimplePathTuple z) : hz.isWalkTuple.toWalk.IsPath := by
  rw [Walk.isPath_def, walk_support_eq_ofFn]
  have hfn : (fun i : Fin (hz.isWalkTuple.toWalk.length + 1) ↦
      hz.isWalkTuple.toWalk.getVert i.val) = fun i ↦ z (i.cast (by simp)) := by
    ext i; simpa using hz.isWalkTuple.getVert_toWalk (i.cast (by simp))
  rw [hfn, List.nodup_ofFn]
  exact hz.injective.comp (Fin.cast_injective _)

/-- Every walk tuple of minimum length connecting its endpoints is injective (a simple path). -/
theorem IsWalkTuple.isSimplePathTuple_of_edist_eq {G : SimpleGraph V} {j : ℕ}
    {z : Fin (j + 1) → V} (hz : G.IsWalkTuple z) (hmin : G.edist (z 0) (z (Fin.last j)) = j) :
    G.IsSimplePathTuple z := by
  refine ⟨fun a b hab ↦ ?_, hz⟩
  have ha := hz.edist_eq_of_edist_last_eq hmin a
  have hb := hz.edist_eq_of_edist_last_eq hmin b
  rw [hab, hb] at ha
  exact Fin.ext (Nat.cast_injective ha.symm)

/-- If `G.edist u w = j`, there exists a geodesic simple-path tuple `z : Fin (j + 1) → V` from
`z 0 = u` to `z (Fin.last j) = w` satisfying `G.edist u (z i) = i.val` for all `i`. -/
theorem exists_simplePathTuple_of_edist_eq {G : SimpleGraph V} {u w : V} {j : ℕ}
    (h : G.edist u w = j) :
    ∃ z : Fin (j + 1) → V, G.IsSimplePathTuple z ∧ z 0 = u ∧ z (Fin.last j) = w ∧
      ∀ i : Fin (j + 1), G.edist u (z i) = i.val := by
  obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe h
  let z : Fin (j + 1) → V := fun i ↦ p.getVert i.val
  have hz_walk : G.IsWalkTuple z := fun i ↦ p.adj_getVert_succ (by rw [hp]; exact i.isLt)
  have hz0 : z 0 = u := by simp [z]
  have hzlast : z (Fin.last j) = w := by simp [z, ← hp]
  have hmin : G.edist (z 0) (z (Fin.last j)) = j := by rw [hz0, hzlast, h]
  exact ⟨z, hz_walk.isSimplePathTuple_of_edist_eq hmin, hz0, hzlast, fun i ↦ by
    simpa [hz0] using hz_walk.edist_eq_of_edist_last_eq hmin i⟩

/-- The finite set $\mathcal{P}_{r, j}(u)$ of simple-path tuples of fixed length `j` starting at
`u` in a finite simple graph `G`. -/
@[expose]
noncomputable def simplePathLayerFinset (G : SimpleGraph V) [Fintype V] (u : V) (j : ℕ) :
    Finset (Fin (j + 1) → V) := by
  classical exact Finset.univ.filter fun z ↦ z 0 = u ∧ G.IsSimplePathTuple z

/-- Definitional expansion of `SimpleGraph.simplePathLayerFinset`. -/
theorem simplePathLayerFinset_def (G : SimpleGraph V) [Fintype V] (u : V) (j : ℕ) :
    G.simplePathLayerFinset u j =
      by classical exact Finset.univ.filter fun z ↦ z 0 = u ∧ G.IsSimplePathTuple z :=
  rfl

/-- Membership in `G.simplePathLayerFinset u j` is equivalent to
`z 0 = u ∧ G.IsSimplePathTuple z`. -/
@[simp, grind =]
theorem mem_simplePathLayerFinset {G : SimpleGraph V} [Fintype V] {u : V} {j : ℕ}
    {z : Fin (j + 1) → V} :
    z ∈ G.simplePathLayerFinset u j ↔ z 0 = u ∧ G.IsSimplePathTuple z := by
  classical simp [simplePathLayerFinset]

/-- The simple-path tuples of length `1` starting at `u` biject with `G.neighborFinset u`. -/
theorem card_simplePathLayerFinset_one (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (u : V) : (G.simplePathLayerFinset u 1).card = G.degree u := by
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun z _ ↦ z 1)
    (fun z hz ↦ by
      rw [mem_simplePathLayerFinset, isSimplePathTuple_one_iff] at hz
      simpa [mem_neighborFinset, hz.1] using hz.2)
    (fun z₁ hz₁ z₂ hz₂ heq ↦ by
      rw [mem_simplePathLayerFinset] at hz₁ hz₂
      ext i; fin_cases i
      · exact hz₁.1.trans hz₂.1.symm
      · exact heq)
    (fun v hv ↦ by
      rw [mem_neighborFinset] at hv
      exact ⟨![u, v], by simp [hv], rfl⟩)

/-- The finite set $\mathcal{P}_r(u)$ of simple-path tuples in `G` of length `1 ≤ j ≤ r` starting
at `u`. -/
@[expose]
noncomputable def simplePathTupleFinset (G : SimpleGraph V) [Fintype V] (u : V) (r : ℕ) :
    Finset (Σ j : ℕ, Fin (j + 1) → V) :=
  (Finset.Icc 1 r).sigma fun j ↦ G.simplePathLayerFinset u j

/-- Definitional expansion of `SimpleGraph.simplePathTupleFinset`. -/
theorem simplePathTupleFinset_def (G : SimpleGraph V) [Fintype V] (u : V) (r : ℕ) :
    G.simplePathTupleFinset u r = (Finset.Icc 1 r).sigma fun j ↦ G.simplePathLayerFinset u j :=
  rfl

/-- Membership characterization of `SimpleGraph.simplePathTupleFinset`. -/
@[simp, grind =]
theorem mem_simplePathTupleFinset {G : SimpleGraph V} [Fintype V] {u : V} {r : ℕ}
    {p : Σ j : ℕ, Fin (j + 1) → V} :
    p ∈ G.simplePathTupleFinset u r ↔
      1 ≤ p.1 ∧ p.1 ≤ r ∧ p.2 0 = u ∧ G.IsSimplePathTuple p.2 := by
  simp [simplePathTupleFinset, and_assoc]

/-- At `r = 0`, `G.simplePathTupleFinset u 0` is empty. -/
@[simp]
theorem simplePathTupleFinset_zero (G : SimpleGraph V) [Fintype V] (u : V) :
    G.simplePathTupleFinset u 0 = ∅ := by
  simp [simplePathTupleFinset]

/-- Monotonicity of `G.simplePathTupleFinset` in the length bound `r`. -/
@[gcongr]
theorem simplePathTupleFinset_mono {G : SimpleGraph V} [Fintype V] {u : V} {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) : G.simplePathTupleFinset u r₁ ⊆ G.simplePathTupleFinset u r₂ := by
  intro p hp
  rw [mem_simplePathTupleFinset] at hp ⊢
  exact ⟨hp.1, hp.2.1.trans hr, hp.2.2⟩

/-- The bounded-length simple-path count $p_r(u) = |\mathcal{P}_r(u)|$ of simple paths of length
`1 ≤ j ≤ r` starting at `u` in `G`. -/
@[expose]
noncomputable def simplePathCount (G : SimpleGraph V) [Fintype V] (u : V) (r : ℕ) : ℕ :=
  (G.simplePathTupleFinset u r).card

/-- Definitional expansion of `SimpleGraph.simplePathCount`. -/
theorem simplePathCount_def (G : SimpleGraph V) [Fintype V] (u : V) (r : ℕ) :
    G.simplePathCount u r = (G.simplePathTupleFinset u r).card :=
  rfl

/-- Layer decomposition $p_r(u) = \sum_{j=1}^r |\mathcal{P}_{r,j}(u)|$. -/
theorem simplePathCount_eq_sum (G : SimpleGraph V) [Fintype V] (u : V) (r : ℕ) :
    G.simplePathCount u r = ∑ j ∈ Finset.Icc 1 r, (G.simplePathLayerFinset u j).card := by
  rw [simplePathCount_def, simplePathTupleFinset_def, Finset.card_sigma]

/-- At `r = 0`, `G.simplePathCount u 0 = 0`. -/
@[simp]
theorem simplePathCount_zero (G : SimpleGraph V) [Fintype V] (u : V) :
    G.simplePathCount u 0 = 0 := by
  simp [simplePathCount]

/-- At `r = 1`, `G.simplePathCount u 1 = G.degree u`. -/
@[simp]
theorem simplePathCount_one (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (u : V) :
    G.simplePathCount u 1 = G.degree u := by
  simp [simplePathCount_eq_sum, card_simplePathLayerFinset_one]

/-- Monotonicity of `G.simplePathCount` in the length bound `r`. -/
theorem simplePathCount_mono {G : SimpleGraph V} [Fintype V] {u : V} {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) : G.simplePathCount u r₁ ≤ G.simplePathCount u r₂ :=
  Finset.card_le_card (simplePathTupleFinset_mono hr)

/-- For `r ≥ 1`, `G.degree u ≤ G.simplePathCount u r`. -/
theorem degree_le_simplePathCount (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (u : V) {r : ℕ} (hr : 1 ≤ r) : G.degree u ≤ G.simplePathCount u r := by
  rw [← G.simplePathCount_one u]
  exact simplePathCount_mono hr

/-- For every `r : ℕ` and `u : V`, `|B_r^\circ(u)| ≤ p_r(u)`. -/
theorem card_puncturedBallFinset_le_simplePathCount (G : SimpleGraph V) [Fintype V]
    (u : V) (r : ℕ) : (G.puncturedBallFinset u r).card ≤ G.simplePathCount u r := by
  rw [simplePathCount_def]
  refine Finset.card_le_card_of_surjOn (fun p ↦ p.2 (Fin.last p.1)) ?_
  intro w hw
  rw [Finset.mem_coe, mem_puncturedBallFinset_iff_one_le_edist] at hw
  obtain ⟨h1, hr⟩ := hw
  have hne_top : G.edist u w ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top r) hr
  let j : ℕ := (G.edist u w).toNat
  have hj_coe : (j : ℕ∞) = G.edist u w := ENat.natCast_toNat hne_top
  have hj1 : 1 ≤ j := by rw [← Nat.cast_le (α := ℕ∞), Nat.cast_one, hj_coe]; exact h1
  have hjr : j ≤ r := by rw [← Nat.cast_le (α := ℕ∞), hj_coe]; exact hr
  obtain ⟨z, hz_path, hz0, hzw, _⟩ := exists_simplePathTuple_of_edist_eq hj_coe.symm
  refine ⟨⟨j, z⟩, ?_, hzw⟩
  rw [Finset.mem_coe, mem_simplePathTupleFinset]
  exact ⟨hj1, hjr, hz0, hz_path⟩

/-- Bridge between `G.simplePathCount u r` and the `Set.ncard` of Mathlib's simple paths
starting at `u` with length in `1..r`. -/
theorem simplePathCount_eq_ncard_setOf_isPath (G : SimpleGraph V) [Fintype V] (u : V) (r : ℕ) :
    G.simplePathCount u r =
      ({p : Σ v : V, G.Walk u v | p.2.IsPath ∧ 1 ≤ p.2.length ∧ p.2.length ≤ r} : Set _).ncard := by
  rw [simplePathCount_def, ← Set.ncard_coe_finset]
  refine Set.ncard_congr
    (fun q hq ↦
      let hmem := mem_simplePathTupleFinset.mp hq
      ⟨q.2 (Fin.last q.1), hmem.2.2.2.isWalkTuple.toWalk.copy hmem.2.2.1 rfl⟩)
    (fun q hq ↦ by
      have hmem := mem_simplePathTupleFinset.mp hq
      exact ⟨by simpa using hmem.2.2.2.isPath_toWalk, by simpa using hmem.1,
        by simpa using hmem.2.1⟩)
    ?_ ?_
  · rintro ⟨j₁, z₁⟩ ⟨j₂, z₂⟩ h₁ h₂ heq
    have hm₁ := mem_simplePathTupleFinset.mp h₁
    have hm₂ := mem_simplePathTupleFinset.mp h₂
    have hlen : j₁ = j₂ := by
      have h' := congrArg (fun p : Σ v : V, G.Walk u v ↦ p.2.length) heq
      simpa using h'
    subst hlen
    refine Sigma.ext rfl (heq_of_eq ?_)
    ext i
    have hgv : ∀ {v₁ v₂ : V} {p₁ : G.Walk u v₁} {p₂ : G.Walk u v₂},
        (⟨v₁, p₁⟩ : Σ v : V, G.Walk u v) = ⟨v₂, p₂⟩ → ∀ k, p₁.getVert k = p₂.getVert k := by
      intro _ _ _ _ h _; cases h; rfl
    have h1 : (hm₁.2.2.2.isWalkTuple.toWalk.copy hm₁.2.2.1 rfl).getVert i.val = z₁ i := by
      rw [walk_getVert_copy, hm₁.2.2.2.isWalkTuple.getVert_toWalk]
    have h2 : (hm₂.2.2.2.isWalkTuple.toWalk.copy hm₂.2.2.1 rfl).getVert i.val = z₂ i := by
      rw [walk_getVert_copy, hm₂.2.2.2.isWalkTuple.getVert_toWalk]
    dsimp only
    rw [← h1, ← h2]
    exact hgv heq i.val
  · rintro ⟨v, p⟩ ⟨hp_path, hp1, hpr⟩
    let z : Fin (p.length + 1) → V := fun i ↦ p.getVert i.val
    have hz_walk : G.IsWalkTuple z := fun i ↦ p.adj_getVert_succ i.isLt
    have hz_inj : Function.Injective z := by
      have hnd := hp_path.support_nodup
      rwa [walk_support_eq_ofFn, List.nodup_ofFn] at hnd
    have hmem : (⟨p.length, z⟩ : Σ j : ℕ, Fin (j + 1) → V) ∈ G.simplePathTupleFinset u r := by
      rw [mem_simplePathTupleFinset]
      exact ⟨hp1, hpr, p.getVert_zero, hz_inj, hz_walk⟩
    refine ⟨⟨p.length, z⟩, hmem, ?_⟩
    have hv : z (Fin.last p.length) = v := p.getVert_length
    have hcopy : ∀ {u' v' : V} (q : G.Walk u' v') (hu : u' = u) (hv' : v' = z (Fin.last p.length)),
        (q.copy hu hv').support = q.support := by
      intro _ _ q hu hv'; subst hu hv'; rfl
    have hsupp : (hz_walk.toWalk.copy (show z 0 = u from p.getVert_zero) rfl).support =
        p.support := by
      rw [hcopy, walk_support_eq_ofFn, walk_support_eq_ofFn]
      refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
      rw [List.getElem_ofFn, List.getElem_ofFn]
      exact hz_walk.getVert_toWalk ⟨i, by simpa using hi1⟩
    have heq_sigma : ∀ {v₁ v₂ : V} {p₁ : G.Walk u v₁} {p₂ : G.Walk u v₂},
        v₁ = v₂ → p₁.support = p₂.support → (⟨v₁, p₁⟩ : Σ v : V, G.Walk u v) = ⟨v₂, p₂⟩ := by
      rintro _ _ p₁ p₂ rfl hs
      exact congrArg (Sigma.mk _) (Walk.ext_support hs)
    exact heq_sigma hv hsupp

end WalkTuples

/-! ### 2. Reversible Walk Weights and Degree-Power Bounds -/

section ReversibleWalk

variable {V : Type*}

/-- The reversible walk weight $w(\mathbf{z}) = \prod_{0 < j < s} d_G(z_j)^{-1}$ of an `s`-edge
tuple `z : Fin (s + 1) → V` in a finite simple graph `G`. -/
@[expose]
noncomputable def reversibleWalkWeight (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {s : ℕ} (z : Fin (s + 1) → V) : ℝ :=
  ∏ j : Fin (s + 1), if 0 < j.val ∧ j.val < s then (G.degree (z j) : ℝ)⁻¹ else 1

/-- Definitional expansion of `SimpleGraph.reversibleWalkWeight`. -/
theorem reversibleWalkWeight_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {s : ℕ} (z : Fin (s + 1) → V) :
    G.reversibleWalkWeight z =
      ∏ j : Fin (s + 1), if 0 < j.val ∧ j.val < s then (G.degree (z j) : ℝ)⁻¹ else 1 :=
  rfl

/-- Every `0`-edge walk tuple has reversible weight `1`. -/
@[simp]
theorem reversibleWalkWeight_zero (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (z : Fin 1 → V) : G.reversibleWalkWeight z = 1 := by
  simp [reversibleWalkWeight_def]

/-- Every `1`-edge walk tuple has reversible weight `1`. -/
@[simp]
theorem reversibleWalkWeight_one (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (z : Fin 2 → V) : G.reversibleWalkWeight z = 1 := by
  simp [reversibleWalkWeight_def, Fin.prod_univ_two]

/-- Prepending a vertex `v` to a walk tuple `w : Fin (m + 2) → V` (`m + 1 ≥ 1`) multiplies its
reversible weight by `(G.degree (w 0) : ℝ)⁻¹`. -/
theorem reversibleWalkWeight_cons (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {m : ℕ} (v : V) (w : Fin (m + 2) → V) :
    G.reversibleWalkWeight (Fin.cons v w) = (G.degree (w 0) : ℝ)⁻¹ * G.reversibleWalkWeight w := by
  rw [reversibleWalkWeight_def, Fin.prod_univ_succ, Fin.prod_univ_succ]
  have h0 : ¬ (0 < (0 : Fin (m + 3)).val ∧ (0 : Fin (m + 3)).val < m + 2) := by simp
  have h1 : 0 < (0 : Fin (m + 2)).succ.val ∧ (0 : Fin (m + 2)).succ.val < m + 2 := by simp
  simp only [h0, ↓reduceIte, h1, one_mul]
  rw [Fin.cons_succ]
  congr 1
  have hw : G.reversibleWalkWeight w =
      ∏ k : Fin (m + 1),
        if 0 < k.succ.val ∧ k.succ.val < m + 1 then (G.degree (w k.succ) : ℝ)⁻¹ else 1 := by
    rw [reversibleWalkWeight_def, Fin.prod_univ_succ]
    have h0' : ¬ (0 < (0 : Fin ((m + 1) + 1)).val ∧ (0 : Fin ((m + 1) + 1)).val < m + 1) := by
      simp
    simp only [h0', ↓reduceIte, one_mul]
  rw [hw]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp only [Fin.val_succ]
  have hiff : (0 < k.val + 1 + 1 ∧ k.val + 1 + 1 < m + 2) ↔
      (0 < k.val + 1 ∧ k.val + 1 < m + 1) := by omega
  simp only [hiff]
  rfl

/-- Reversing a walk tuple preserves its reversible weight. -/
@[simp]
theorem reversibleWalkWeight_reverse (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {s : ℕ} (z : Fin (s + 1) → V) :
    G.reversibleWalkWeight (z ∘ Fin.rev) = G.reversibleWalkWeight z := by
  simp only [reversibleWalkWeight_def, Function.comp_apply]
  refine Fintype.prod_equiv Fin.revPerm _ _ fun j ↦ ?_
  simp only [Fin.revPerm_apply, Fin.val_rev]
  have hlt : j.val + 1 ≤ s + 1 := j.isLt
  have hiff : 0 < s + 1 - (j.val + 1) ∧ s + 1 - (j.val + 1) < s ↔
      0 < j.val ∧ j.val < s := by omega
  simp only [hiff]
  rfl

/-- The reversible walk weight is always nonnegative. -/
theorem reversibleWalkWeight_nonneg (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {s : ℕ} (z : Fin (s + 1) → V) : 0 ≤ G.reversibleWalkWeight z := by
  rw [reversibleWalkWeight_def]
  refine Finset.prod_nonneg fun j _ ↦ ?_
  split_ifs <;> positivity

/-- Every interior vertex of a walk tuple has positive degree. -/
theorem IsWalkTuple.degree_pos_of_interior (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {s : ℕ} {z : Fin (s + 1) → V} (hz : G.IsWalkTuple z) {j : Fin (s + 1)}
    (hs : j.val < s) : 0 < G.degree (z j) :=
  (hz.adj_of_lt hs).degree_pos_left

/-- Every walk tuple has strictly positive reversible weight. -/
theorem IsWalkTuple.reversibleWalkWeight_pos (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {s : ℕ} {z : Fin (s + 1) → V} (hz : G.IsWalkTuple z) : 0 < G.reversibleWalkWeight z := by
  rw [reversibleWalkWeight_def]
  refine Finset.prod_pos fun j _ ↦ ?_
  split_ifs with hj
  · exact inv_pos.mpr (Nat.cast_pos.mpr (hz.degree_pos_of_interior G hj.2))
  · exact zero_lt_one

private lemma reversibleWalkWeight_eq_prod_fin (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {s : ℕ} (hs : 1 ≤ s) (z : Fin (s + 1) → V) :
    G.reversibleWalkWeight z =
      ∏ j : Fin (s - 1), (G.degree (z ⟨j.val + 1, by omega⟩) : ℝ)⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rw [reversibleWalkWeight_def, Fin.prod_univ_succ, Fin.prod_univ_castSucc]
  simp only [Fin.val_zero, lt_self_iff_false, false_and, ↓reduceIte, one_mul,
    Fin.val_castSucc, Fin.val_succ, Fin.val_last, and_false, mul_one]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hj : 0 < j.val + 1 ∧ j.val + 1 < m + 1 := ⟨Nat.succ_pos _, Nat.succ_lt_succ j.isLt⟩
  simp only [hj, and_self, ↓reduceIte]
  rfl

private def splitLeft {s : ℕ} (a : ℕ) (ha : a ≤ s) (z : Fin (s + 1) → V) : Fin (a + 1) → V :=
  fun i ↦ z ⟨a - i.val, by omega⟩

private def splitRight {s : ℕ} (a : ℕ) (ha : a ≤ s) (z : Fin (s + 1) → V) : Fin (s - a + 1) → V :=
  fun i ↦ z ⟨a + i.val, by have hi := Nat.le_of_lt_succ i.isLt; omega⟩

private def joinWalk {s : ℕ} (a : ℕ) (zL : Fin (a + 1) → V) (zR : Fin (s - a + 1) → V) :
    Fin (s + 1) → V :=
  fun k ↦ if hk : k.val ≤ a then zL ⟨a - k.val, by omega⟩ else zR ⟨k.val - a, by omega⟩

private lemma reversibleWalkWeight_split (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {s : ℕ} (z : Fin (s + 1) → V) {j : Fin (s + 1)} (h0 : 0 < j.val) (hs : j.val < s) :
    G.reversibleWalkWeight z =
      (G.degree (z j) : ℝ)⁻¹ *
        G.reversibleWalkWeight (splitLeft j.val hs.le z) *
        G.reversibleWalkWeight (splitRight j.val hs.le z) := by
  rw [reversibleWalkWeight_eq_prod_fin G (by omega : 1 ≤ s),
    reversibleWalkWeight_eq_prod_fin G h0,
    reversibleWalkWeight_eq_prod_fin G (Nat.sub_pos_of_lt hs)]
  let f : Fin (s - 1) → ℝ := fun k ↦ (G.degree (z ⟨k.val + 1, by omega⟩) : ℝ)⁻¹
  change ∏ k : Fin (s - 1), f k = _
  have h1 : s - 1 = (j.val - 1) + (1 + (s - j.val - 1)) := by omega
  let e : Fin (s - 1) ≃ Fin (j.val - 1) ⊕ Fin (1 + (s - j.val - 1)) :=
    (finCongr h1).trans finSumFinEquiv.symm
  rw [Fintype.prod_equiv e f (f ∘ e.symm) (fun k ↦ by simp), Fintype.prod_sum_type]
  let e2 : Fin (1 + (s - j.val - 1)) ≃ Fin 1 ⊕ Fin (s - j.val - 1) := finSumFinEquiv.symm
  rw [Fintype.prod_equiv e2 _ (fun x ↦ (f ∘ e.symm) (Sum.inr (e2.symm x))) (fun k ↦ by simp),
    Fintype.prod_sum_type, Fin.prod_univ_one]
  have hleft : ∏ x : Fin (j.val - 1), (f ∘ e.symm) (Sum.inl x) =
      ∏ i : Fin (j.val - 1),
        (G.degree (splitLeft j.val hs.le z ⟨i.val + 1, by omega⟩) : ℝ)⁻¹ := by
    refine Fintype.prod_equiv Fin.revPerm _ _ fun i ↦ ?_
    dsimp only [Function.comp_apply, f, splitLeft]
    refine congrArg (fun k : Fin (s + 1) ↦ (G.degree (z k) : ℝ)⁻¹) (Fin.ext ?_)
    simp [e, Fin.val_cast]
    omega
  have hmid : (f ∘ e.symm) (Sum.inr (e2.symm (Sum.inl 0))) = (G.degree (z j) : ℝ)⁻¹ := by
    dsimp only [Function.comp_apply, f]
    refine congrArg (fun k : Fin (s + 1) ↦ (G.degree (z k) : ℝ)⁻¹) (Fin.ext ?_)
    simp [e, e2, Fin.val_cast]
    omega
  have hright : ∏ x : Fin (s - j.val - 1), (f ∘ e.symm) (Sum.inr (e2.symm (Sum.inr x))) =
      ∏ i : Fin (s - j.val - 1),
        (G.degree (splitRight j.val hs.le z ⟨i.val + 1, by omega⟩) : ℝ)⁻¹ := by
    refine Fintype.prod_congr _ _ fun x ↦ ?_
    dsimp only [Function.comp_apply, f, splitRight]
    refine congrArg (fun k : Fin (s + 1) ↦ (G.degree (z k) : ℝ)⁻¹) (Fin.ext ?_)
    simp [e, e2, Fin.val_cast]
    omega
  rw [hleft, hmid, hright]
  ring

private lemma isWalkTuple_splitLeft {G : SimpleGraph V} {s a : ℕ} (ha : a ≤ s)
    {z : Fin (s + 1) → V} (hz : G.IsWalkTuple z) : G.IsWalkTuple (splitLeft a ha z) := by
  intro i
  have hadj := hz.adj_of_lt (i := a - i.val - 1) (by omega)
  have h1 : (⟨a - i.val - 1, by omega⟩ : Fin (s + 1)) = ⟨a - i.succ.val, by omega⟩ := by
    ext; simp; omega
  have h2 : (⟨a - i.val - 1 + 1, by omega⟩ : Fin (s + 1)) = ⟨a - i.castSucc.val, by omega⟩ := by
    ext; simp; omega
  rw [h1, h2] at hadj
  exact hadj.symm

private lemma isWalkTuple_splitRight {G : SimpleGraph V} {s a : ℕ} (ha : a ≤ s)
    {z : Fin (s + 1) → V} (hz : G.IsWalkTuple z) : G.IsWalkTuple (splitRight a ha z) := by
  intro i
  have hadj := hz.adj_of_lt (i := a + i.val) (by omega)
  have h1 : (⟨a + i.val, by omega⟩ : Fin (s + 1)) = ⟨a + i.castSucc.val, by omega⟩ := by
    ext; simp
  have h2 : (⟨a + i.val + 1, by omega⟩ : Fin (s + 1)) = ⟨a + i.succ.val, by omega⟩ := by
    ext; simp; omega
  rw [h1, h2] at hadj
  exact hadj

private lemma isWalkTuple_joinWalk {G : SimpleGraph V} {s a : ℕ} (ha : a < s)
    {zL : Fin (a + 1) → V} {zR : Fin (s - a + 1) → V} (hzL : G.IsWalkTuple zL)
    (hzR : G.IsWalkTuple zR) (h0 : zL 0 = zR 0) : G.IsWalkTuple (joinWalk a zL zR) := by
  intro i
  simp only [joinWalk, Fin.val_castSucc, Fin.val_succ]
  by_cases hi : i.val < a
  · have hi1 : i.val ≤ a := hi.le
    have hi2 : i.val + 1 ≤ a := hi
    simp only [hi1, ↓reduceDIte, hi2]
    have hadj := hzL.adj_of_lt (i := a - (i.val + 1)) (by omega)
    have hk2 : (⟨a - (i.val + 1) + 1, by omega⟩ : Fin (a + 1)) = ⟨a - i.val, by omega⟩ := by
      ext; simp; omega
    rw [hk2] at hadj
    exact hadj.symm
  · have hi1 : ¬ (i.val + 1 ≤ a) := by omega
    by_cases heq : i.val = a
    · have hi0 : i.val ≤ a := heq.le
      simp only [hi0, ↓reduceDIte, hi1]
      have hkL : (⟨a - i.val, by omega⟩ : Fin (a + 1)) = 0 := by ext; simp [heq]
      have hkR : (⟨i.val + 1 - a, by omega⟩ : Fin (s - a + 1)) =
          ⟨1, by omega⟩ := by ext; simp; omega
      rw [hkL, hkR, h0]
      exact hzR.adj ⟨0, Nat.sub_pos_of_lt ha⟩
    · have hi0 : ¬ (i.val ≤ a) := by omega
      simp only [hi0, ↓reduceDIte, hi1]
      have hadj := hzR.adj_of_lt (i := i.val - a) (by omega)
      have hk2 : (⟨i.val - a + 1, by omega⟩ : Fin (s - a + 1)) =
          ⟨i.val + 1 - a, by omega⟩ := by ext; simp; omega
      rw [hk2] at hadj
      exact hadj

/-- For every `m : ℕ` (`s = m + 1 ≥ 1`) and `v : V`, the sum of reversible walk weights over
`(m + 1)`-edge walk tuples starting at `v` equals `G.degree v`. -/
theorem sum_reversibleWalkWeight_filter_zero_eq_degree (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (m : ℕ) (v : V) :
    ∑ z ∈ (G.walkTupleFinset (m + 1)).filter (fun z ↦ z 0 = v), G.reversibleWalkWeight z =
      (G.degree v : ℝ) := by
  induction m generalizing v with
  | zero =>
    have hsum : ∑ z ∈ (G.walkTupleFinset 1).filter (fun z ↦ z 0 = v), G.reversibleWalkWeight z =
        ∑ _y ∈ G.neighborFinset v, (1 : ℝ) := by
      refine Finset.sum_bij (fun z _ ↦ z 1)
        (fun z hz ↦ by
          simp only [Finset.mem_filter, mem_walkTupleFinset, isWalkTuple_one_iff] at hz
          rw [mem_neighborFinset, ← hz.2]; exact hz.1)
        (fun z₁ hz₁ z₂ hz₂ heq ↦ by
          simp only [Finset.mem_filter] at hz₁ hz₂
          ext i; fin_cases i
          · exact hz₁.2.trans hz₂.2.symm
          · exact heq)
        (fun y hy ↦ by
          rw [mem_neighborFinset] at hy
          exact ⟨![v, y], by simp [hy], rfl⟩)
        (fun z _ ↦ by simp)
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, card_neighborFinset_eq_degree]
  | succ m ih =>
    let F : V → Finset (Fin (m + 2) → V) :=
      fun y ↦ (G.walkTupleFinset (m + 1)).filter (fun w ↦ w 0 = y)
    have hsum : ∑ z ∈ (G.walkTupleFinset (m + 2)).filter (fun z ↦ z 0 = v),
          G.reversibleWalkWeight z =
        ∑ p ∈ (G.neighborFinset v).sigma F,
          (G.degree p.1 : ℝ)⁻¹ * G.reversibleWalkWeight p.2 := by
      refine Finset.sum_bij (fun z _ ↦ ⟨z 1, Fin.tail z⟩)
        (fun z hz ↦ by
          simp only [Finset.mem_filter, mem_walkTupleFinset] at hz
          simp only [Finset.mem_sigma, mem_neighborFinset, F, Finset.mem_filter,
            mem_walkTupleFinset, Fin.tail]
          have hadj0 : G.Adj (z 0) (z 1) := by simpa using hz.1.adj 0
          refine ⟨hz.2 ▸ hadj0, hz.1.tail, by simp⟩)
        (fun z₁ hz₁ z₂ hz₂ heq ↦ by
          simp only [Finset.mem_filter] at hz₁ hz₂
          have htail : Fin.tail z₁ = Fin.tail z₂ := eq_of_heq (Sigma.ext_iff.mp heq).2
          rw [← Fin.cons_self_tail z₁, ← Fin.cons_self_tail z₂, hz₁.2, hz₂.2, htail])
        (fun ⟨y, w⟩ hyw ↦ by
          simp only [Finset.mem_sigma, mem_neighborFinset, F, Finset.mem_filter,
            mem_walkTupleFinset] at hyw
          refine ⟨Fin.cons v w, ?_, Sigma.ext (by simpa using hyw.2.2) (by simp [Fin.tail_cons])⟩
          simp only [Finset.mem_filter, mem_walkTupleFinset, isWalkTuple_cons_iff, Fin.cons_zero]
          exact ⟨⟨hyw.2.2.symm ▸ hyw.1, hyw.2.1⟩, trivial⟩)
        (fun z hz ↦ by
          simp only [Finset.mem_filter] at hz
          have hcons : z = Fin.cons v (Fin.tail z) := hz.2 ▸ (Fin.cons_self_tail z).symm
          conv_lhs => rw [hcons]
          rw [reversibleWalkWeight_cons]
          rfl)
    rw [hsum, Finset.sum_sigma]
    calc ∑ y ∈ G.neighborFinset v, ∑ w ∈ F y, (G.degree y : ℝ)⁻¹ * G.reversibleWalkWeight w
        = ∑ y ∈ G.neighborFinset v,
            (G.degree y : ℝ)⁻¹ * ∑ w ∈ F y, G.reversibleWalkWeight w := by
          refine Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ y ∈ G.neighborFinset v, (G.degree y : ℝ)⁻¹ * (G.degree y : ℝ) := by
          refine Finset.sum_congr rfl fun y _ ↦ by rw [ih y]
      _ = ∑ _y ∈ G.neighborFinset v, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          rw [mem_neighborFinset] at hy
          exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hy.degree_pos_right.ne')
      _ = (G.degree v : ℝ) := by simp [card_neighborFinset_eq_degree]

/-- For every `s ≥ 2`, interior index `j : Fin (s + 1)` (`0 < j.val < s`), and vertex `v : V`, the
sum of reversible walk weights over walk tuples with `z j = v` equals `G.degree v`. -/
theorem sum_reversibleWalkWeight_filter_eq_degree (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {s : ℕ} {j : Fin (s + 1)} (h0 : 0 < j.val)
    (hs : j.val < s) (v : V) :
    ∑ z ∈ (G.walkTupleFinset s).filter (fun z ↦ z j = v), G.reversibleWalkWeight z =
      (G.degree v : ℝ) := by
  by_cases hdv : G.degree v = 0
  · have hempty : (G.walkTupleFinset s).filter (fun z ↦ z j = v) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      rw [Finset.mem_filter, mem_walkTupleFinset] at hz
      have hpos := hz.1.degree_pos_of_interior G hs
      rw [hz.2] at hpos
      omega
    simp [hempty, hdv]
  · obtain ⟨a, ha⟩ := Nat.exists_eq_add_one_of_ne_zero h0.ne'
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.sub_pos_of_lt hs).ne'
    let SL := (G.walkTupleFinset j.val).filter (fun zL ↦ zL 0 = v)
    let SR := (G.walkTupleFinset (s - j.val)).filter (fun zR ↦ zR 0 = v)
    have hsum :
        ∑ z ∈ (G.walkTupleFinset s).filter (fun z ↦ z j = v), G.reversibleWalkWeight z =
          ∑ p ∈ SL ×ˢ SR,
            (G.degree v : ℝ)⁻¹ * G.reversibleWalkWeight p.1 * G.reversibleWalkWeight p.2 := by
      refine Finset.sum_bij (fun z _ ↦ (splitLeft j.val hs.le z, splitRight j.val hs.le z))
        (fun z hz ↦ by
          simp only [Finset.mem_filter, mem_walkTupleFinset] at hz
          simp only [SL, SR, Finset.mem_product, Finset.mem_filter, mem_walkTupleFinset]
          exact ⟨⟨isWalkTuple_splitLeft hs.le hz.1, by simpa [splitLeft, Fin.ext_iff] using hz.2⟩,
            ⟨isWalkTuple_splitRight hs.le hz.1, by simpa [splitRight, Fin.ext_iff] using hz.2⟩⟩)
        (fun z₁ _ z₂ _ heq ↦ by
          ext k
          by_cases hk : k.val ≤ j.val
          · have hL := congrFun (congrArg Prod.fst heq) ⟨j.val - k.val, by omega⟩
            have hidx : (⟨j.val - (j.val - k.val), by omega⟩ : Fin (s + 1)) = k := by
              ext; dsimp; omega
            simpa [splitLeft, hidx] using hL
          · have hR := congrFun (congrArg Prod.snd heq) ⟨k.val - j.val, by omega⟩
            have hidx : (⟨j.val + (k.val - j.val), by omega⟩ : Fin (s + 1)) = k := by
              ext; dsimp; omega
            simpa [splitRight, hidx] using hR)
        (fun ⟨zL, zR⟩ hp ↦ by
          simp only [SL, SR, Finset.mem_product, Finset.mem_filter, mem_walkTupleFinset] at hp
          refine ⟨joinWalk j.val zL zR, ?_, ?_⟩
          · rw [Finset.mem_filter, mem_walkTupleFinset]
            refine ⟨isWalkTuple_joinWalk hs hp.1.1 hp.2.1 (hp.1.2.trans hp.2.2.symm), ?_⟩
            simp only [joinWalk, le_rfl, ↓reduceDIte]
            have hidxL : (⟨j.val - j.val, by omega⟩ : Fin (j.val + 1)) = 0 := by ext; simp
            rw [hidxL, hp.1.2]
          · ext i
            · simp only [splitLeft, joinWalk, Nat.sub_le, ↓reduceDIte]
              congr 1; ext; exact Nat.sub_sub_self (Nat.le_of_lt_succ i.isLt)
            · simp only [splitRight, joinWalk]
              by_cases hi0 : i.val = 0
              · have hle : j.val + i.val ≤ j.val := by omega
                simp only [hle, ↓reduceDIte]
                have hidxL : (⟨j.val - (j.val + i.val), by omega⟩ : Fin (j.val + 1)) = 0 := by
                  ext; simp
                rw [hidxL, hp.1.2, (Fin.ext hi0 : i = 0), hp.2.2]
              · have hnle : ¬ (j.val + i.val ≤ j.val) := by omega
                simp only [hnle, ↓reduceDIte]
                congr 1; ext; exact Nat.add_sub_cancel_left _ _)
        (fun z hz ↦ by
          simp only [Finset.mem_filter] at hz
          rw [reversibleWalkWeight_split G z h0 hs, hz.2])
    rw [hsum]
    have hprod :
        ∑ p ∈ SL ×ˢ SR,
            (G.degree v : ℝ)⁻¹ * G.reversibleWalkWeight p.1 * G.reversibleWalkWeight p.2 =
          ∑ x ∈ SL, ∑ y ∈ SR,
            (G.degree v : ℝ)⁻¹ * G.reversibleWalkWeight x * G.reversibleWalkWeight y :=
      Finset.sum_product' SL SR
        (fun x y ↦ (G.degree v : ℝ)⁻¹ * G.reversibleWalkWeight x * G.reversibleWalkWeight y)
    rw [hprod]
    have hfact :
        (∑ x ∈ SL, ∑ y ∈ SR,
            (G.degree v : ℝ)⁻¹ * G.reversibleWalkWeight x * G.reversibleWalkWeight y) =
          (G.degree v : ℝ)⁻¹ * (∑ x ∈ SL, G.reversibleWalkWeight x) *
            (∑ y ∈ SR, G.reversibleWalkWeight y) := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hfact]
    have hLsum : ∑ x ∈ SL, G.reversibleWalkWeight x = (G.degree v : ℝ) := by
      simp only [SL]; rw [ha]
      exact sum_reversibleWalkWeight_filter_zero_eq_degree G a v
    have hRsum : ∑ y ∈ SR, G.reversibleWalkWeight y = (G.degree v : ℝ) := by
      simp only [SR]; rw [hb]
      exact sum_reversibleWalkWeight_filter_zero_eq_degree G b v
    rw [hLsum, hRsum]
    have hdv_ne : (G.degree v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdv
    field_simp

private lemma sum_reversibleWalkWeight_mul_degree_pow_eq (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {s : ℕ} (hs2 : 2 ≤ s) {j : Fin (s + 1)} (h0 : 0 < j.val)
    (hs : j.val < s) :
    ∑ z ∈ G.walkTupleFinset s, G.reversibleWalkWeight z * (G.degree (z j) : ℝ) ^ (s - 1) =
      ∑ v : V, (G.degree v : ℝ) ^ s := by
  classical
  have hfib :
      ∑ z ∈ G.walkTupleFinset s, G.reversibleWalkWeight z * (G.degree (z j) : ℝ) ^ (s - 1) =
        ∑ v : V, ∑ z ∈ (G.walkTupleFinset s).filter (fun z ↦ z j = v),
          G.reversibleWalkWeight z * (G.degree (z j) : ℝ) ^ (s - 1) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := fun z ↦ z j)
      (fun _ _ ↦ Finset.mem_univ _)]
  rw [hfib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hcongr :
      ∑ z ∈ (G.walkTupleFinset s).filter (fun z ↦ z j = v),
          G.reversibleWalkWeight z * (G.degree (z j) : ℝ) ^ (s - 1) =
        (∑ z ∈ (G.walkTupleFinset s).filter (fun z ↦ z j = v), G.reversibleWalkWeight z) *
          (G.degree v : ℝ) ^ (s - 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [(Finset.mem_filter.mp hz).2]
  rw [hcongr, G.sum_reversibleWalkWeight_filter_eq_degree h0 hs v]
  have hs1 : s - 1 + 1 = s := Nat.sub_add_cancel (by omega)
  calc (G.degree v : ℝ) * (G.degree v : ℝ) ^ (s - 1)
      = (G.degree v : ℝ) ^ (s - 1 + 1) := (pow_succ' _ _).symm
    _ = (G.degree v : ℝ) ^ s := by rw [hs1]

private lemma prod_fin_le_inv_mul_sum_pow {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    (ha : ∀ i : Fin n, 0 ≤ a i) :
    ∏ i : Fin n, a i ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, a i ^ n := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) ≤ (n : ℝ)⁻¹ := fun _ _ ↦ by positivity
  have hw_sum : ∑ _i ∈ (Finset.univ : Finset (Fin n)), (n : ℝ)⁻¹ = 1 := by simp [hn_ne]
  have hz : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ a i ^ n := fun i _ ↦ pow_nonneg (ha i) n
  have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ (n : ℝ)⁻¹)
    (fun i ↦ a i ^ n) hw hw_sum hz
  have hlhs : ∏ i : Fin n, (a i ^ n) ^ (n : ℝ)⁻¹ = ∏ i : Fin n, a i := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (ha i), mul_inv_cancel₀ hn_ne, Real.rpow_one]
  have hrhs : ∑ i : Fin n, (n : ℝ)⁻¹ * a i ^ n = (n : ℝ)⁻¹ * ∑ i : Fin n, a i ^ n :=
    (Finset.mul_sum _ _ _).symm
  rwa [hlhs, hrhs] at hgm

/-- Reversible-walk degree-power inequality: for every `s ≥ 1`,
`|W_s(G)| ≤ ∑ v : V, G.degree v ^ s`. -/
theorem card_walkTupleFinset_le (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {s : ℕ} (hs : 1 ≤ s) :
    (G.walkTupleFinset s).card ≤ ∑ v : V, G.degree v ^ s := by
  rcases eq_or_lt_of_le hs with rfl | hs2
  · rw [card_walkTupleFinset_one]; simp
  have hpt : ∀ z ∈ G.walkTupleFinset s,
      (1 : ℝ) ≤ ((s - 1 : ℕ) : ℝ)⁻¹ *
        ∑ j : Fin (s - 1), G.reversibleWalkWeight z *
          (G.degree (z ⟨j.val + 1, by omega⟩) : ℝ) ^ (s - 1) := by
    intro z hz
    rw [mem_walkTupleFinset] at hz
    have hw_pos : 0 < G.reversibleWalkWeight z := hz.reversibleWalkWeight_pos G
    have hw_inv :
        (G.reversibleWalkWeight z)⁻¹ =
          ∏ j : Fin (s - 1), (G.degree (z ⟨j.val + 1, by omega⟩) : ℝ) := by
      rw [reversibleWalkWeight_eq_prod_fin G hs, Finset.prod_inv_distrib]; simp
    have hgm := prod_fin_le_inv_mul_sum_pow (Nat.sub_pos_of_lt hs2)
      (fun j : Fin (s - 1) ↦ (G.degree (z ⟨j.val + 1, by omega⟩) : ℝ))
      (fun _ ↦ Nat.cast_nonneg _)
    rw [← hw_inv] at hgm
    have hmul := mul_le_mul_of_nonneg_left hgm hw_pos.le
    rw [mul_inv_cancel₀ hw_pos.ne'] at hmul
    calc (1 : ℝ)
        ≤ G.reversibleWalkWeight z *
            (((s - 1 : ℕ) : ℝ)⁻¹ *
              ∑ j : Fin (s - 1), (G.degree (z ⟨j.val + 1, by omega⟩) : ℝ) ^ (s - 1)) := hmul
      _ = ((s - 1 : ℕ) : ℝ)⁻¹ *
            ∑ j : Fin (s - 1), G.reversibleWalkWeight z *
              (G.degree (z ⟨j.val + 1, by omega⟩) : ℝ) ^ (s - 1) := by
          rw [mul_left_comm, Finset.mul_sum]
  have hsum : ((G.walkTupleFinset s).card : ℝ) ≤ ∑ v : V, (G.degree v : ℝ) ^ s := by
    calc ((G.walkTupleFinset s).card : ℝ)
        = ∑ _z ∈ G.walkTupleFinset s, (1 : ℝ) := by simp
      _ ≤ ∑ z ∈ G.walkTupleFinset s, ((s - 1 : ℕ) : ℝ)⁻¹ *
            ∑ j : Fin (s - 1), G.reversibleWalkWeight z *
              (G.degree (z ⟨j.val + 1, by omega⟩) : ℝ) ^ (s - 1) :=
          Finset.sum_le_sum hpt
      _ = ((s - 1 : ℕ) : ℝ)⁻¹ *
            ∑ j : Fin (s - 1), ∑ z ∈ G.walkTupleFinset s,
              G.reversibleWalkWeight z *
                (G.degree (z ⟨j.val + 1, by omega⟩) : ℝ) ^ (s - 1) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = ((s - 1 : ℕ) : ℝ)⁻¹ * ∑ _j : Fin (s - 1), ∑ v : V, (G.degree v : ℝ) ^ s := by
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          exact G.sum_reversibleWalkWeight_mul_degree_pow_eq hs2 (j := ⟨j.val + 1, by omega⟩)
            (Nat.succ_pos _) (by dsimp; omega)
      _ = ∑ v : V, (G.degree v : ℝ) ^ s := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hs2).ne'), one_mul]
  exact_mod_cast hsum

/-- Degree-weighted simple-path bound: for every `r : ℕ`,
`∑ u : V, G.degree u * G.simplePathCount u r ≤`
`∑ s ∈ Finset.Icc 2 (r + 1), ∑ v : V, G.degree v ^ s`. -/
theorem sum_degree_mul_simplePathCount_le (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (r : ℕ) :
    ∑ u : V, G.degree u * G.simplePathCount u r ≤
      ∑ s ∈ Finset.Icc 2 (r + 1), ∑ v : V, G.degree v ^ s := by
  simp_rw [simplePathCount_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hlayer : ∀ j ∈ Finset.Icc 1 r,
      ∑ u : V, G.degree u * (G.simplePathLayerFinset u j).card ≤
        (G.walkTupleFinset (j + 1)).card := by
    intro j hj
    have hcard : ∑ u : V, G.degree u * (G.simplePathLayerFinset u j).card =
        (Finset.univ.sigma fun u : V ↦
          G.neighborFinset u ×ˢ G.simplePathLayerFinset u j).card := by
      rw [Finset.card_sigma]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.card_product, card_neighborFinset_eq_degree]
    rw [hcard]
    refine Finset.card_le_card_of_injOn (fun p ↦ Fin.cons p.2.1 p.2.2) ?_ ?_
    · rintro ⟨u, ⟨y, z⟩⟩ hp
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_product,
        mem_neighborFinset, mem_simplePathLayerFinset, true_and] at hp
      rw [Finset.mem_coe, mem_walkTupleFinset, isWalkTuple_cons_iff]
      exact ⟨hp.2.1.symm ▸ hp.1.symm, hp.2.2.isWalkTuple⟩
    · rintro ⟨u₁, ⟨y₁, z₁⟩⟩ hp₁ ⟨u₂, ⟨y₂, z₂⟩⟩ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_product,
        mem_simplePathLayerFinset, true_and] at hp₁ hp₂
      obtain ⟨hy, hz⟩ := Fin.cons_inj.mp heq
      dsimp only at hy hz
      have hu : u₁ = u₂ := by rw [← hp₁.2.1, ← hp₂.2.1, hz]
      subst hu hy hz
      rfl
  calc ∑ j ∈ Finset.Icc 1 r, ∑ u : V, G.degree u * (G.simplePathLayerFinset u j).card
      ≤ ∑ j ∈ Finset.Icc 1 r, (G.walkTupleFinset (j + 1)).card := Finset.sum_le_sum hlayer
    _ ≤ ∑ j ∈ Finset.Icc 1 r, ∑ v : V, G.degree v ^ (j + 1) :=
        Finset.sum_le_sum fun j _ ↦ G.card_walkTupleFinset_le (by omega)
    _ = ∑ s ∈ Finset.Icc 2 (r + 1), ∑ v : V, G.degree v ^ s := by
        refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
        · intro j₁ _ j₂ _ h; omega
        · intro s hs; rw [Finset.mem_Icc] at hs
          refine ⟨s - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j _; rfl

end ReversibleWalk

/-! ### 3. Concrete Witness -/

section Witnesses

/-- Concrete walk-tuple and punctured-ball bounds on `SimpleGraph.pathGraph 3`:
`|(pathGraph 3).puncturedBallFinset 0 2| = 2 ≤ (pathGraph 3).simplePathCount 0 2` and
`|(pathGraph 3).walkTupleFinset 2| ≤ ∑ v : Fin 3, (pathGraph 3).degree v ^ 2`. -/
theorem pathGraph_three_walk_witness :
    ((pathGraph 3).puncturedBallFinset 0 2).card = 2 ∧
      ((pathGraph 3).puncturedBallFinset 0 2).card ≤ (pathGraph 3).simplePathCount 0 2 ∧
      ((pathGraph 3).walkTupleFinset 2).card ≤ ∑ v : Fin 3, (pathGraph 3).degree v ^ 2 := by
  have h1 : (pathGraph 3).edist 0 1 = 1 := edist_eq_one_iff_adj.mpr (by simp [pathGraph_adj])
  have h2 : (pathGraph 3).edist 0 2 = 2 := by rw [edist_pathGraph]; decide
  have hp : (pathGraph 3).puncturedBallFinset 0 2 = {1, 2} := by
    ext w
    rw [mem_puncturedBallFinset]
    fin_cases w <;> simp [h1, h2]
  have hcard : ((pathGraph 3).puncturedBallFinset 0 2).card = 2 := by
    rw [hp, Finset.card_pair (by decide)]
  exact ⟨hcard, (pathGraph 3).card_puncturedBallFinset_le_simplePathCount 0 2,
    (pathGraph 3).card_walkTupleFinset_le (by decide)⟩

end Witnesses

end SimpleGraph
