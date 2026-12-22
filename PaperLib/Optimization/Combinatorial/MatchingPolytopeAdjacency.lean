module

public import PaperLib.Analysis.PolyhedralBanach.PolytopeSkeleton
public import PaperLib.Optimization.Combinatorial.MatchingPolytope

/-!
# Adjacency on Edmonds' Matching Polytope

This module proves the Chvátal (1975) / Schrijver (2003, Theorem 25.3) characterization of vertex
adjacency in Edmonds' matching polytope $P(G)$ of a finite simple graph $G$:

- `SimpleGraph.IsSimpleEdgePath`: a simple edge path $(r_0, \dots, r_{k-1})$ of length $k \ge 1$.
- `SimpleGraph.IsSimpleEvenEdgeCycle`: a simple even edge cycle $(r_0, \dots, r_{k-1})$ of even
  length $k \ge 4$.
- `SimpleGraph.IsMatchingDiffComponent`: an edge set formed by a simple edge path or a simple
  even edge cycle of $G$.
- `SimpleGraph.isAdjacentVertex_matchingPolytope_iff`: for matchings $M_1, M_2$ of $G$, their
  indicator vectors $\mathbf{1}_{M_1}$ and $\mathbf{1}_{M_2}$ are adjacent vertices of
  `G.matchingPolytope` if and only if $M_1 \triangle M_2$ is the edge set of a simple path or a
  simple even cycle in $G$.

## Proof Overview

- $(\Rightarrow)$ If $M_1 \triangle M_2$ has more than one connected component in the subgraph
  spanned by $M_1 \triangle M_2$, swapping $M_1$ and $M_2$ on one component $C$ produces distinct
  matchings $M_3 = M_1 \triangle C$ and $M_4 = M_2 \triangle C$ satisfying
  $\frac{1}{2}(\mathbf{1}_{M_1} + \mathbf{1}_{M_2}) =
   \frac{1}{2}(\mathbf{1}_{M_3} + \mathbf{1}_{M_4})$, contradicting that the segment between
  $\mathbf{1}_{M_1}$ and $\mathbf{1}_{M_2}$ is an exposed face of $P(G)$. When
  $M_1 \triangle M_2$ is connected, a maximal injective path in the maximum-degree-$\le 2$
  subgraph classifies $M_1 \triangle M_2$ as a simple path or simple even cycle.
- $(\Leftarrow)$ Conversely, when $M_1 \triangle M_2$ is a single simple path or even cycle,
  an explicit linear functional constructed from a vertex potential ($1$ on interior vertices of
  the path or all vertices of the cycle, $0$ on path endpoints, weight $2$ on $M_1 \cap M_2$,
  and weight $-1$ outside $M_1 \cup M_2$) attains its strict maximum over $P(G)$ precisely on
  the segment between $\mathbf{1}_{M_1}$ and $\mathbf{1}_{M_2}$, proving it is a $1$-face.

## References

- V. Chvátal, *On certain polytopes associated with graphs*, J. Combin. Theory Ser. B **18**
  (1975), 138–154.
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. A, Section 25.3
  (Theorem 25.3), Springer, 2003.
* Aleksey Bolotnikov, *On a matching arrangement of a graph and LP-orientations of a matching
  polyhedron*, arXiv:2212.13749 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section Definitions

variable {V : Type*} (G : SimpleGraph V)

/-- A **simple edge path** of length $k \ge 1$ in `G`: a sequence of edges
$r_i = \{v_i, v_{i+1}\}$ determined by $k + 1$ pairwise distinct vertices $v_0, \dots, v_k$
with $G.\mathrm{Adj}\ v_i\ v_{i+1}$ for all $i < k$. -/
def IsSimpleEdgePath {k : ℕ} (r : Fin k → Sym2 V) : Prop :=
  0 < k ∧ ∃ v : Fin (k + 1) ↪ V,
    ∀ i : Fin k, G.Adj (v i.castSucc) (v i.succ) ∧ r i = s(v i.castSucc, v i.succ)

/-- Definitional unfolding of `SimpleGraph.IsSimpleEdgePath`. -/
theorem isSimpleEdgePath_def {k : ℕ} (r : Fin k → Sym2 V) :
    G.IsSimpleEdgePath r =
      (0 < k ∧ ∃ v : Fin (k + 1) ↪ V,
        ∀ i : Fin k, G.Adj (v i.castSucc) (v i.succ) ∧ r i = s(v i.castSucc, v i.succ)) := by rfl

/-- Characterization of `SimpleGraph.IsSimpleEdgePath`. -/
@[simp, grind =]
theorem isSimpleEdgePath_iff {G : SimpleGraph V} {k : ℕ} {r : Fin k → Sym2 V} :
    G.IsSimpleEdgePath r ↔
      0 < k ∧ ∃ v : Fin (k + 1) ↪ V,
        ∀ i : Fin k, G.Adj (v i.castSucc) (v i.succ) ∧ r i = s(v i.castSucc, v i.succ) := by rfl

/-- A **simple even edge cycle** of even length $k \ge 4$ in `G`: a sequence of edges
$r_i = \{v_i, v_{(i+1) \bmod k}\}$ determined by $k$ pairwise distinct vertices
$v_0, \dots, v_{k-1}$ with $G.\mathrm{Adj}\ v_i\ v_{(i+1) \bmod k}$ for all $i < k$. -/
def IsSimpleEvenEdgeCycle {k : ℕ} (r : Fin k → Sym2 V) : Prop :=
  4 ≤ k ∧ Even k ∧ ∃ v : Fin k ↪ V,
    ∀ i : Fin k,
      G.Adj (v i) (v ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) ∧
      r i = s(v i, v ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

/-- Definitional unfolding of `SimpleGraph.IsSimpleEvenEdgeCycle`. -/
theorem isSimpleEvenEdgeCycle_def {k : ℕ} (r : Fin k → Sym2 V) :
    G.IsSimpleEvenEdgeCycle r =
      (4 ≤ k ∧ Even k ∧ ∃ v : Fin k ↪ V,
        ∀ i : Fin k,
          G.Adj (v i) (v ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) ∧
          r i = s(v i, v ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) := by rfl

/-- Characterization of `SimpleGraph.IsSimpleEvenEdgeCycle`. -/
@[simp, grind =]
theorem isSimpleEvenEdgeCycle_iff {G : SimpleGraph V} {k : ℕ} {r : Fin k → Sym2 V} :
    G.IsSimpleEvenEdgeCycle r ↔
      4 ≤ k ∧ Even k ∧ ∃ v : Fin k ↪ V,
        ∀ i : Fin k,
          G.Adj (v i) (v ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) ∧
          r i = s(v i, v ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) := by rfl

/-- An edge finset `S` is a **matching-difference component** of `G` if it is the edge set of a
simple edge path or a simple even edge cycle in `G`. -/
def IsMatchingDiffComponent (S : Finset (Sym2 V)) : Prop :=
  ∃ (k : ℕ) (r : Fin k → Sym2 V),
    (G.IsSimpleEdgePath r ∨ G.IsSimpleEvenEdgeCycle r) ∧ Set.range r = (S : Set (Sym2 V))

/-- Definitional unfolding of `SimpleGraph.IsMatchingDiffComponent`. -/
theorem isMatchingDiffComponent_def (S : Finset (Sym2 V)) :
    G.IsMatchingDiffComponent S =
      (∃ (k : ℕ) (r : Fin k → Sym2 V),
        (G.IsSimpleEdgePath r ∨ G.IsSimpleEvenEdgeCycle r) ∧
        Set.range r = (S : Set (Sym2 V))) := by rfl

/-- Characterization of `SimpleGraph.IsMatchingDiffComponent`. -/
@[simp, grind =]
theorem isMatchingDiffComponent_iff {G : SimpleGraph V} {S : Finset (Sym2 V)} :
    G.IsMatchingDiffComponent S ↔
      ∃ (k : ℕ) (r : Fin k → Sym2 V),
        (G.IsSimpleEdgePath r ∨ G.IsSimpleEvenEdgeCycle r) ∧
        Set.range r = (S : Set (Sym2 V)) := by rfl

end Definitions

section PathCycleProperties

variable {V : Type*} {G : SimpleGraph V}

/-- Every edge of a simple edge path belongs to `G.edgeSet`. -/
theorem IsSimpleEdgePath.mem_edgeSet {k : ℕ} {r : Fin k → Sym2 V}
    (hr : G.IsSimpleEdgePath r) (i : Fin k) : r i ∈ G.edgeSet := by
  obtain ⟨_, v, hv⟩ := isSimpleEdgePath_iff.mp hr
  rw [(hv i).2]; exact (hv i).1

/-- Every edge of a simple even edge cycle belongs to `G.edgeSet`. -/
theorem IsSimpleEvenEdgeCycle.mem_edgeSet {k : ℕ} {r : Fin k → Sym2 V}
    (hr : G.IsSimpleEvenEdgeCycle r) (i : Fin k) : r i ∈ G.edgeSet := by
  obtain ⟨_, _, v, hv⟩ := isSimpleEvenEdgeCycle_iff.mp hr
  rw [(hv i).2]; exact (hv i).1

/-- A simple edge path has pairwise distinct edges. -/
theorem IsSimpleEdgePath.injective {k : ℕ} {r : Fin k → Sym2 V}
    (hr : G.IsSimpleEdgePath r) : Function.Injective r := by
  obtain ⟨_, v, hv⟩ := isSimpleEdgePath_iff.mp hr
  intro i j hij
  rw [(hv i).2, (hv j).2, Sym2.eq_iff] at hij
  rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
  · have h' := v.injective h1; exact Fin.ext (by simpa using congrArg Fin.val h')
  · have h1' := congrArg Fin.val (v.injective h1)
    have h2' := congrArg Fin.val (v.injective h2)
    simp only [Fin.val_castSucc, Fin.val_succ] at h1' h2'
    omega

private lemma succ_mod_cases {k a : ℕ} (ha : a < k) :
    (a + 1 < k ∧ (a + 1) % k = a + 1) ∨ (a + 1 = k ∧ (a + 1) % k = 0) := by
  by_cases h : a + 1 < k
  · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
  · have heq : a + 1 = k := by omega
    exact Or.inr ⟨heq, heq ▸ Nat.mod_self k⟩

/-- A simple even edge cycle has pairwise distinct edges. -/
theorem IsSimpleEvenEdgeCycle.injective {k : ℕ} {r : Fin k → Sym2 V}
    (hr : G.IsSimpleEvenEdgeCycle r) : Function.Injective r := by
  obtain ⟨hk4, _, v, hv⟩ := isSimpleEvenEdgeCycle_iff.mp hr
  intro i j hij
  rw [(hv i).2, (hv j).2, Sym2.eq_iff] at hij
  rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact v.injective h1
  · have h1' := congrArg Fin.val (v.injective h1)
    have h2' := congrArg Fin.val (v.injective h2)
    dsimp only at h1' h2'
    rcases succ_mod_cases i.isLt with ⟨_, hi⟩ | ⟨_, hi⟩ <;>
    rcases succ_mod_cases j.isLt with ⟨_, hj⟩ | ⟨_, hj⟩ <;> omega

/-- The even-indexed edges of a simple edge path or even cycle form a matching in `G`, as do the
odd-indexed edges; the two matchings are disjoint and their symmetric difference is the edge
image of `r`. -/
theorem even_odd_matchings_of_path_or_cycle [Fintype V] [DecidableEq V] {k : ℕ}
    {r : Fin k → Sym2 V} (hr : G.IsSimpleEdgePath r ∨ G.IsSimpleEvenEdgeCycle r) :
    let evenM : Finset (Sym2 V) := (Finset.univ.filter fun i : Fin k ↦ Even i.val).image r
    let oddM : Finset (Sym2 V) := (Finset.univ.filter fun i : Fin k ↦ Odd i.val).image r
    evenM ∈ G.matchingFinsets ∧ oddM ∈ G.matchingFinsets ∧
    Disjoint evenM oddM ∧ symmDiff evenM oddM = Finset.univ.image r := by
  classical
  intro evenM oddM
  have hinj : Function.Injective r := hr.elim (·.injective) (·.injective)
  have hmem : ∀ i : Fin k, r i ∈ G.edgeSet := hr.elim (·.mem_edgeSet) (·.mem_edgeSet)
  have hdisj_same_parity : ∀ (i j : Fin k), i ≠ j → (Even i.val ↔ Even j.val) →
      Disjoint (r i : Set V) (r j : Set V) := by
    intro i j hne hpar
    rw [Set.disjoint_left]
    intro w hwi hwj
    rcases hr with hp | hc
    · obtain ⟨_, v, hv⟩ := isSimpleEdgePath_iff.mp hp
      rw [SetLike.mem_coe, (hv i).2, Sym2.mem_iff] at hwi
      rw [SetLike.mem_coe, (hv j).2, Sym2.mem_iff] at hwj
      rcases hwi with rfl | rfl <;> rcases hwj with h | h <;>
        have h' := congrArg Fin.val (v.injective h) <;>
        simp only [Fin.val_castSucc, Fin.val_succ] at h'
      · exact hne (Fin.ext h')
      · simp only [Nat.even_iff] at hpar; omega
      · simp only [Nat.even_iff] at hpar; omega
      · exact hne (Fin.ext (by omega))
    · obtain ⟨hk4, hkeven, v, hv⟩ := isSimpleEvenEdgeCycle_iff.mp hc
      obtain ⟨m, hm⟩ := hkeven
      rw [SetLike.mem_coe, (hv i).2, Sym2.mem_iff] at hwi
      rw [SetLike.mem_coe, (hv j).2, Sym2.mem_iff] at hwj
      rcases succ_mod_cases i.isLt with ⟨_, him⟩ | ⟨_, him⟩ <;>
      rcases succ_mod_cases j.isLt with ⟨_, hjm⟩ | ⟨_, hjm⟩ <;>
      rcases hwi with rfl | rfl <;> rcases hwj with h | h <;>
      · have h' := congrArg Fin.val (v.injective h)
        simp only [Nat.even_iff] at hpar
        exact hne (Fin.ext (by (try dsimp only at h'); omega))
  have hevenM : evenM ∈ G.matchingFinsets := by
    rw [mem_matchingFinsets, isMatchingSet_iff]
    refine ⟨?_, ?_⟩
    · intro e he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
      exact hmem i
    · intro e₁ he₁ e₂ he₂ hne
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₁)
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₂)
      exact hdisj_same_parity i j (fun h ↦ hne (congrArg r h))
        (iff_of_true (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
  have hoddM : oddM ∈ G.matchingFinsets := by
    rw [mem_matchingFinsets, isMatchingSet_iff]
    refine ⟨?_, ?_⟩
    · intro e he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
      exact hmem i
    · intro e₁ he₁ e₂ he₂ hne
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₁)
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₂)
      have hi' : ¬Even i.val := Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hi).2
      have hj' : ¬Even j.val := Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hj).2
      exact hdisj_same_parity i j (fun h ↦ hne (congrArg r h)) (iff_of_false hi' hj')
  have hdisj : Disjoint evenM oddM := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨j, hj, hEq⟩ := Finset.mem_image.mp he₂
    have hij := hinj hEq; subst hij
    exact Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hi).2
  have hsymm : symmDiff evenM oddM = Finset.univ.image r := by
    ext e
    simp only [Finset.mem_symmDiff, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, evenM, oddM]
    constructor
    · rintro (⟨⟨i, _, rfl⟩, _⟩ | ⟨⟨i, _, rfl⟩, _⟩) <;> exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      rcases Nat.even_or_odd i.val with he | ho
      · left; refine ⟨⟨i, he, rfl⟩, ?_⟩
        rintro ⟨j, hj, hEq⟩
        have := hinj hEq; subst this
        exact Nat.not_even_iff_odd.mpr hj he
      · right; refine ⟨⟨i, ho, rfl⟩, ?_⟩
        rintro ⟨j, hj, hEq⟩
        have := hinj hEq; subst this
        exact Nat.not_even_iff_odd.mpr ho hj
  exact ⟨hevenM, hoddM, hdisj, hsymm⟩

/-- If two matchings `M₁, M₂` of `G` have symmetric difference equal to the edge set of a simple
path or simple even cycle `r`, then the edges of `r` strictly alternate between `M₁ \ M₂` and
`M₂ \ M₁`. -/
theorem alternating_sdiff_of_symmDiff_eq_image [Fintype V] [DecidableEq V] {k : ℕ}
    {r : Fin k → Sym2 V} (hr : G.IsSimpleEdgePath r ∨ G.IsSimpleEvenEdgeCycle r)
    {M₁ M₂ : Finset (Sym2 V)} (hM₁ : M₁ ∈ G.matchingFinsets) (hM₂ : M₂ ∈ G.matchingFinsets)
    (hsymm : symmDiff M₁ M₂ = Finset.univ.image r) :
    (∀ i : Fin k, (r i ∈ M₁ \ M₂ ↔ Even i.val) ∧ (r i ∈ M₂ \ M₁ ↔ Odd i.val)) ∨
    (∀ i : Fin k, (r i ∈ M₁ \ M₂ ↔ Odd i.val) ∧ (r i ∈ M₂ \ M₁ ↔ Even i.val)) := by
  classical
  have hk_pos : 0 < k := hr.elim (fun h ↦ (isSimpleEdgePath_iff.mp h).1)
    (fun h ↦ by have := (isSimpleEvenEdgeCycle_iff.mp h).1; omega)
  have hM₁_set := (G.mem_matchingFinsets M₁).mp hM₁
  have hM₂_set := (G.mem_matchingFinsets M₂).mp hM₂
  have hinj : Function.Injective r := hr.elim (·.injective) (·.injective)
  have hmem_xor : ∀ i : Fin k, (r i ∈ M₁ \ M₂ ∧ r i ∉ M₂ \ M₁) ∨
      (r i ∈ M₂ \ M₁ ∧ r i ∉ M₁ \ M₂) := fun i ↦ by
    have hri : r i ∈ symmDiff M₁ M₂ := hsymm ▸ Finset.mem_image_of_mem r (Finset.mem_univ i)
    rw [Finset.mem_symmDiff] at hri
    rcases hri with h | h
    · left; exact ⟨Finset.mem_sdiff.mpr h, fun h' ↦ h.2 (Finset.mem_sdiff.mp h').1⟩
    · right; exact ⟨Finset.mem_sdiff.mpr h, fun h' ↦ h.2 (Finset.mem_sdiff.mp h').1⟩
  have hconsec : ∀ (i : ℕ) (hi : i + 1 < k),
      r ⟨i, by omega⟩ ∈ M₁ \ M₂ ↔ r ⟨i + 1, hi⟩ ∉ M₁ \ M₂ := by
    intro i hi
    have hshare : ∃ w : V, w ∈ r ⟨i, by omega⟩ ∧ w ∈ r ⟨i + 1, hi⟩ := by
      rcases hr with hp | hc
      · obtain ⟨_, v, hv⟩ := isSimpleEdgePath_iff.mp hp
        refine ⟨v ⟨i + 1, by omega⟩, ?_, ?_⟩
        · rw [(hv ⟨i, by omega⟩).2]; exact Sym2.mem_mk_right _ _
        · rw [(hv ⟨i + 1, hi⟩).2]; exact Sym2.mem_mk_left _ _
      · obtain ⟨_, _, v, hv⟩ := isSimpleEvenEdgeCycle_iff.mp hc
        refine ⟨v ⟨i + 1, hi⟩, ?_, ?_⟩
        · rw [(hv ⟨i, by omega⟩).2]
          have hmod : (i + 1) % k = i + 1 := Nat.mod_eq_of_lt hi
          convert Sym2.mem_mk_right (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩) using 2
          exact congrArg v (Fin.ext hmod)
        · rw [(hv ⟨i + 1, hi⟩).2]; exact Sym2.mem_mk_left _ _
    obtain ⟨w, hw1, hw2⟩ := hshare
    have hne : r ⟨i, by omega⟩ ≠ r ⟨i + 1, hi⟩ := fun h ↦ by
      have := congrArg Fin.val (hinj h); dsimp only at this; omega
    constructor
    · intro h1 h2
      exact Set.disjoint_left.mp
        (hM₁_set.2 (Finset.mem_coe.mpr (Finset.mem_sdiff.mp h1).1)
          (Finset.mem_coe.mpr (Finset.mem_sdiff.mp h2).1) hne) hw1 hw2
    · intro h2
      by_contra h1
      have h1' := (hmem_xor ⟨i, by omega⟩).resolve_left (fun h ↦ h1 h.1)
      have h2' := (hmem_xor ⟨i + 1, hi⟩).resolve_left (fun h ↦ h2 h.1)
      exact Set.disjoint_left.mp
        (hM₂_set.2 (Finset.mem_coe.mpr (Finset.mem_sdiff.mp h1'.1).1)
          (Finset.mem_coe.mpr (Finset.mem_sdiff.mp h2'.1).1) hne) hw1 hw2
  have halt : ∀ (n : ℕ) (hn : n < k),
      (r ⟨n, hn⟩ ∈ M₁ \ M₂ ↔ (Even n ↔ r ⟨0, hk_pos⟩ ∈ M₁ \ M₂)) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hstep := hconsec m hm
      have ihm := ih (by omega)
      rw [Nat.even_add_one]
      tauto
  by_cases h0 : r ⟨0, hk_pos⟩ ∈ M₁ \ M₂
  · left
    intro i
    have h1 : r i ∈ M₁ \ M₂ ↔ Even i.val := by
      simpa [h0] using halt i.val i.isLt
    refine ⟨h1, ?_⟩
    rcases hmem_xor i with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact iff_of_false hb (Nat.not_odd_iff_even.mpr (h1.mp ha))
    · exact iff_of_true ha (Nat.not_even_iff_odd.mp (fun he ↦ hb (h1.mpr he)))
  · right
    intro i
    have h1 : r i ∈ M₁ \ M₂ ↔ Odd i.val := by
      have := halt i.val i.isLt
      rw [← Nat.not_even_iff_odd]; tauto
    refine ⟨h1, ?_⟩
    rcases hmem_xor i with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact iff_of_false hb (Nat.not_even_iff_odd.mpr (h1.mp ha))
    · exact iff_of_true ha (Nat.not_odd_iff_even.mp (fun ho ↦ hb (h1.mpr ho)))

/-- For any linear weight vector `α : G.edgeSet → ℝ` and matchings `M₁, M₂` whose symmetric
difference is the image of a simple path or simple even cycle `r`, the inner product
`∑ e, α e * (1_{M₁} e - 1_{M₂} e)` equals `± ∑ i, (-1)^i * α (r i)`. -/
theorem sum_mul_matchingIndicator_sub_of_symmDiff_eq_image [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {k : ℕ} {r : Fin k → Sym2 V}
    (hr : G.IsSimpleEdgePath r ∨ G.IsSimpleEvenEdgeCycle r)
    {M₁ M₂ : Finset (Sym2 V)} (hM₁ : M₁ ∈ G.matchingFinsets) (hM₂ : M₂ ∈ G.matchingFinsets)
    (hsymm : symmDiff M₁ M₂ = Finset.univ.image r) (α : G.edgeSet → ℝ) :
    (∑ e : G.edgeSet, α e * (G.matchingIndicator M₁ e - G.matchingIndicator M₂ e) =
      ∑ i : Fin k, (-1 : ℝ) ^ i.val *
        α ⟨r i, hr.elim (·.mem_edgeSet i) (·.mem_edgeSet i)⟩) ∨
    (∑ e : G.edgeSet, α e * (G.matchingIndicator M₁ e - G.matchingIndicator M₂ e) =
      -(∑ i : Fin k, (-1 : ℝ) ^ i.val *
        α ⟨r i, hr.elim (·.mem_edgeSet i) (·.mem_edgeSet i)⟩)) := by
  classical
  have hinj : Function.Injective r := hr.elim (·.injective) (·.injective)
  have hmem : ∀ i : Fin k, r i ∈ G.edgeSet := hr.elim (·.mem_edgeSet) (·.mem_edgeSet)
  let rE : Fin k → G.edgeSet := fun i ↦ ⟨r i, hmem i⟩
  have hrE_inj : Function.Injective rE := fun i j h ↦ hinj (congrArg Subtype.val h)
  have hsum_eq :
      ∑ e : G.edgeSet, α e * (G.matchingIndicator M₁ e - G.matchingIndicator M₂ e) =
        ∑ i : Fin k, α (rE i) *
          (G.matchingIndicator M₁ (rE i) - G.matchingIndicator M₂ (rE i)) := by
    rw [← Finset.sum_image (f := fun e : G.edgeSet ↦
        α e * (G.matchingIndicator M₁ e - G.matchingIndicator M₂ e))
      (fun a _ b _ h ↦ hrE_inj h)]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_
    have hnot : e.val ∉ symmDiff M₁ M₂ := by
      rw [hsymm, Finset.mem_image]
      rintro ⟨i, _, hi⟩
      exact he (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, Subtype.ext hi⟩)
    rw [Finset.mem_symmDiff] at hnot
    simp only [matchingIndicator_apply]
    by_cases h1 : e.val ∈ M₁ <;> by_cases h2 : e.val ∈ M₂ <;> simp_all
  rw [hsum_eq]
  rcases alternating_sdiff_of_symmDiff_eq_image hr hM₁ hM₂ hsymm with hpos | hneg
  · left
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨h1, h2⟩ := hpos i
    simp only [matchingIndicator_apply, rE]
    rcases Nat.even_or_odd i.val with he | ho
    · have ha := Finset.mem_sdiff.mp (h1.mpr he)
      rw [he.neg_one_pow]; simp [ha.1, ha.2]
    · have ha := Finset.mem_sdiff.mp (h2.mpr ho)
      rw [ho.neg_one_pow]; simp [ha.1, ha.2]
  · right
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨h1, h2⟩ := hneg i
    simp only [matchingIndicator_apply, rE]
    rcases Nat.even_or_odd i.val with he | ho
    · have ha := Finset.mem_sdiff.mp (h2.mpr he)
      rw [he.neg_one_pow]; simp [ha.1, ha.2]
    · have ha := Finset.mem_sdiff.mp (h1.mpr ho)
      rw [ho.neg_one_pow]; simp [ha.1, ha.2]

end PathCycleProperties

section AdjacencyProof

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-! ### Forward Direction: Symmetric Difference of Adjacent Matchings -/

/-- A matching-difference subgraph on `symmDiff M₁ M₂` has maximum degree at most `2`. -/
private lemma card_adj_symmDiff_le_two {M₁ M₂ : Finset (Sym2 V)}
    (hM₁ : M₁ ∈ G.matchingFinsets) (hM₂ : M₂ ∈ G.matchingFinsets) (v : V) :
    (Finset.univ.filter fun w : V ↦ s(v, w) ∈ symmDiff M₁ M₂).card ≤ 2 := by
  classical
  have hM₁_set := (G.mem_matchingFinsets M₁).mp hM₁
  have hM₂_set := (G.mem_matchingFinsets M₂).mp hM₂
  have hsub : (Finset.univ.filter fun w : V ↦ s(v, w) ∈ symmDiff M₁ M₂) ⊆
      (Finset.univ.filter fun w : V ↦ s(v, w) ∈ M₁) ∪
      (Finset.univ.filter fun w : V ↦ s(v, w) ∈ M₂) := by
    intro w hw
    have hmem := (Finset.mem_filter.mp hw).2
    rw [Finset.mem_symmDiff] at hmem
    rcases hmem with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩)
  have hc1 : (Finset.univ.filter fun w : V ↦ s(v, w) ∈ M₁).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ ?_
    have h1 := (Finset.mem_filter.mp hw₁).2
    have h2 := (Finset.mem_filter.mp hw₂).2
    by_contra hne
    have hene : s(v, w₁) ≠ s(v, w₂) := by
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne rfl
      · exact hne rfl
    exact Set.disjoint_left.mp
      (hM₁_set.2 (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h2) hene)
      (Sym2.mem_mk_left v w₁) (Sym2.mem_mk_left v w₂)
  have hc2 : (Finset.univ.filter fun w : V ↦ s(v, w) ∈ M₂).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ ?_
    have h1 := (Finset.mem_filter.mp hw₁).2
    have h2 := (Finset.mem_filter.mp hw₂).2
    by_contra hne
    have hene : s(v, w₁) ≠ s(v, w₂) := by
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne rfl
      · exact hne rfl
    exact Set.disjoint_left.mp
      (hM₂_set.2 (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h2) hene)
      (Sym2.mem_mk_left v w₁) (Sym2.mem_mk_left v w₂)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

/-- Helper: build the matching-difference simple graph on `symmDiff M₁ M₂`. -/
private def symmDiffGraph {M₁ M₂ : Finset (Sym2 V)}
    (hM₁ : M₁ ∈ G.matchingFinsets) (hM₂ : M₂ ∈ G.matchingFinsets) : SimpleGraph V where
  Adj a b := s(a, b) ∈ symmDiff M₁ M₂
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun a h ↦ by
    have heG : s(a, a) ∈ G.edgeSet := by
      rw [Finset.mem_symmDiff] at h
      rcases h with h1 | h2
      · exact ((G.mem_matchingFinsets M₁).mp hM₁).1 (Finset.mem_coe.mpr h1.1)
      · exact ((G.mem_matchingFinsets M₂).mp hM₂).1 (Finset.mem_coe.mpr h2.1)
    exact G.loopless.irrefl a heG⟩

private lemma symmDiffGraph_adj {M₁ M₂ : Finset (Sym2 V)}
    (hM₁ : M₁ ∈ G.matchingFinsets) (hM₂ : M₂ ∈ G.matchingFinsets) {a b : V} :
    (symmDiffGraph hM₁ hM₂).Adj a b ↔ s(a, b) ∈ symmDiff M₁ M₂ := Iff.rfl

/-- If `symmDiff M₁ M₂` is connected and nonempty, it is a simple path or a simple even cycle. -/
private lemma isMatchingDiffComponent_of_connected {M₁ M₂ : Finset (Sym2 V)}
    (hM₁ : M₁ ∈ G.matchingFinsets) (hM₂ : M₂ ∈ G.matchingFinsets)
    (hne : (symmDiff M₁ M₂).Nonempty)
    (hconn : ∀ (u w : V), (∃ e ∈ symmDiff M₁ M₂, u ∈ e) → (∃ e ∈ symmDiff M₁ M₂, w ∈ e) →
      (symmDiffGraph hM₁ hM₂).Reachable u w) :
    G.IsMatchingDiffComponent (symmDiff M₁ M₂) := by
  classical
  have hsubG : ∀ e ∈ symmDiff M₁ M₂, e ∈ G.edgeSet := fun e he ↦ by
    rw [Finset.mem_symmDiff] at he
    rcases he with h1 | h2
    · exact ((G.mem_matchingFinsets M₁).mp hM₁).1 (Finset.mem_coe.mpr h1.1)
    · exact ((G.mem_matchingFinsets M₂).mp hM₂).1 (Finset.mem_coe.mpr h2.1)
  let H := symmDiffGraph hM₁ hM₂
  have hH_le_G : ∀ a b, H.Adj a b → G.Adj a b := fun a b h ↦ hsubG s(a, b) h
  let U : Finset V := Finset.univ.filter fun v : V ↦ ∃ e ∈ symmDiff M₁ M₂, v ∈ e
  have hUne : U.Nonempty := by
    obtain ⟨e₀, he₀⟩ := hne
    cases h : e₀ with
    | mk a b =>
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e₀, he₀, h ▸ Sym2.mem_mk_left _ _⟩⟩
  have hdeg2 : ∀ v : V, (Finset.univ.filter fun w : V ↦ H.Adj v w).card ≤ 2 := fun v ↦ by
    simpa only [H, symmDiffGraph_adj] using card_adj_symmDiff_le_two hM₁ hM₂ v
  have hdeg2_mem : ∀ {v a b w : V}, H.Adj v a → H.Adj v b → a ≠ b → H.Adj v w →
      w = a ∨ w = b := by
    intro v a b w ha hb hab hw
    by_contra h; push Not at h
    have hsub : ({a, b, w} : Finset V) ⊆ Finset.univ.filter (fun x : V ↦ H.Adj v x) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;>
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
    have hcard3 : ({a, b, w} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h.2.symm]
      · simp [hab, h.1.symm]
    have := Finset.card_le_card hsub; have := hdeg2 v; omega
  let P : ℕ → Prop := fun k ↦ ∃ v : Fin (k + 1) ↪ V,
    (∀ i, v i ∈ U) ∧ ∀ i : Fin k, H.Adj (v i.castSucc) (v i.succ)
  have hP0 : P 0 := by
    obtain ⟨u₀, hu₀⟩ := hUne
    exact ⟨⟨fun _ ↦ u₀, fun a b _ ↦ Fin.ext (by omega)⟩, fun _ ↦ hu₀, fun i ↦ Fin.elim0 i⟩
  have hPlt : ∀ k, P k → k < Fintype.card V := by
    rintro k ⟨v, _, _⟩
    have := Fintype.card_le_of_injective v v.injective
    simp only [Fintype.card_fin] at this; omega
  let ks : Finset ℕ := (Finset.range (Fintype.card V)).filter P
  have hks_ne : ks.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hPlt 0 hP0), hP0⟩⟩
  let k := ks.max' hks_ne
  have hPk : P k := (Finset.mem_filter.mp (Finset.max'_mem ks hks_ne)).2
  have hnotPsucc : ¬P (k + 1) := fun hP' ↦ by
    have := Finset.le_max' ks (k + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hPlt (k + 1) hP'), hP'⟩)
    omega
  obtain ⟨v, hvU, hvAdj⟩ := hPk
  have hU_of_adj : ∀ {a b : V}, H.Adj a b → b ∈ U := fun {a b} hab ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, s(a, b), hab, Sym2.mem_mk_right _ _⟩
  have hlast_closed : ∀ w : V, H.Adj (v (Fin.last k)) w → w ∈ Set.range v := by
    intro w hw; by_contra hnot; apply hnotPsucc
    let v' : Fin (k + 2) → V := fun i ↦ if h : i.val < k + 1 then v ⟨i.val, h⟩ else w
    have hv'_inj : Function.Injective v' := by
      intro i j hij; dsimp only [v'] at hij
      split_ifs at hij with hi hj hj
      · have hEq := congrArg Fin.val (v.injective hij); exact Fin.ext hEq
      · exact False.elim (hnot ⟨⟨i.val, hi⟩, hij⟩)
      · exact False.elim (hnot ⟨⟨j.val, hj⟩, hij.symm⟩)
      · exact Fin.ext (by omega)
    refine ⟨⟨v', hv'_inj⟩, fun i ↦ ?_, fun i ↦ ?_⟩
    · simp only [Function.Embedding.coeFn_mk, v']; split_ifs with hi
      · exact hvU ⟨i.val, hi⟩
      · exact hU_of_adj hw
    · simp only [Function.Embedding.coeFn_mk, v', Fin.val_castSucc, Fin.val_succ]
      split_ifs with h1 h2 h2
      · exact hvAdj ⟨i.val, by omega⟩
      · have hik : i.val = k := by omega
        convert hw using 2; exact Fin.ext (by simp [hik])
      · omega
      · omega
  have hzero_closed : ∀ w : V, H.Adj (v 0) w → w ∈ Set.range v := by
    intro w hw; by_contra hnot; apply hnotPsucc
    let v' : Fin (k + 2) → V := fun i ↦ if h : i.val = 0 then w else v ⟨i.val - 1, by omega⟩
    have hv'_inj : Function.Injective v' := by
      intro i j hij; dsimp only [v'] at hij
      split_ifs at hij with hi hj hj
      · exact Fin.ext (by omega)
      · exact False.elim (hnot ⟨⟨j.val - 1, by omega⟩, hij.symm⟩)
      · exact False.elim (hnot ⟨⟨i.val - 1, by omega⟩, hij⟩)
      · have hEq := congrArg Fin.val (v.injective hij); dsimp only at hEq
        exact Fin.ext (by omega)
    refine ⟨⟨v', hv'_inj⟩, fun i ↦ ?_, fun i ↦ ?_⟩
    · simp only [Function.Embedding.coeFn_mk, v']; split_ifs with hi
      · exact hU_of_adj hw
      · exact hvU ⟨i.val - 1, by omega⟩
    · simp only [Function.Embedding.coeFn_mk, v', Fin.val_castSucc, Fin.val_succ,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
      split_ifs with h1
      · have h0 : (⟨i.val + 1 - 1, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext (by simp [h1])
        rw [h0]; exact H.symm.symm _ _ hw
      · have hi1 : i.val - 1 < k := by have := i.isLt; omega
        have hc : (⟨i.val - 1, by omega⟩ : Fin (k + 1)) = (⟨i.val - 1, hi1⟩ : Fin k).castSucc :=
          Fin.ext rfl
        have hs : (⟨i.val + 1 - 1, by omega⟩ : Fin (k + 1)) = (⟨i.val - 1, hi1⟩ : Fin k).succ :=
          Fin.ext (by simp; omega)
        rw [hc, hs]; exact hvAdj ⟨i.val - 1, hi1⟩
  have hint_adj : ∀ (j : Fin (k + 1)) (_ : 0 < j.val) (hjk : j.val < k) (w : V), H.Adj (v j) w →
      w = v ⟨j.val - 1, by omega⟩ ∨ w = v ⟨j.val + 1, by omega⟩ := by
    intro j hj0 hjk w hw
    have hadj1 : H.Adj (v j) (v ⟨j.val - 1, by omega⟩) := by
      have h' := H.symm.symm _ _ (hvAdj ⟨j.val - 1, by omega⟩)
      have h1 : (⟨j.val - 1, by omega⟩ : Fin k).succ = j := Fin.ext (by simp; omega)
      have h2 : (⟨j.val - 1, by omega⟩ : Fin k).castSucc = ⟨j.val - 1, by omega⟩ := Fin.ext rfl
      rwa [h1, h2] at h'
    have hadj2 : H.Adj (v j) (v ⟨j.val + 1, by omega⟩) := by
      have h' := hvAdj ⟨j.val, hjk⟩
      convert h' using 2
      · exact Fin.ext rfl
      · exact Fin.ext rfl
    have hne12 : v ⟨j.val - 1, by omega⟩ ≠ v ⟨j.val + 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val (v.injective h); dsimp only at this; omega
    exact hdeg2_mem hadj1 hadj2 hne12 hw
  have hrange_closed : ∀ u ∈ Set.range v, ∀ w : V, H.Adj u w → w ∈ Set.range v := by
    rintro _ ⟨j, rfl⟩ w hw
    by_cases hj0 : j.val = 0
    · have hj : j = 0 := Fin.ext hj0; subst hj; exact hzero_closed w hw
    · by_cases hjk : j.val = k
      · have hj : j = Fin.last k := Fin.ext hjk; subst hj; exact hlast_closed w hw
      · rcases hint_adj j (by omega) (by omega) w hw with rfl | rfl <;> exact ⟨_, rfl⟩
  have hU_sub : ∀ u ∈ U, u ∈ Set.range v := by
    intro u hu
    obtain ⟨walk⟩ := hconn (v 0) u (Finset.mem_filter.mp (hvU 0)).2 (Finset.mem_filter.mp hu).2
    have hwalk : ∀ {a b : V}, H.Walk a b → a ∈ Set.range v → b ∈ Set.range v := by
      intro a b p ha; induction p with
      | nil => exact ha
      | cons hab _ ih => exact ih (hrange_closed _ ha _ hab)
    exact hwalk walk ⟨0, rfl⟩
  have hk_pos : 0 < k := by
    by_contra hk0
    obtain ⟨e, he, hv0e⟩ := (Finset.mem_filter.mp (hvU 0)).2
    cases h : e with
    | mk a b =>
      rw [h, Sym2.mem_iff] at hv0e
      rcases hv0e with rfl | rfl
      · have hadj : H.Adj (v 0) b := (symmDiffGraph_adj hM₁ hM₂).mpr (h ▸ he)
        obtain ⟨j, hj⟩ := hzero_closed b hadj
        have hj0 : j = 0 := Fin.ext (by omega); subst hj0
        exact H.loopless.irrefl (v 0) (hj.symm ▸ hadj)
      · have hadj : H.Adj (v 0) a :=
          (symmDiffGraph_adj hM₁ hM₂).mpr (by rw [Sym2.eq_swap]; exact h ▸ he)
        obtain ⟨j, hj⟩ := hzero_closed a hadj
        have hj0 : j = 0 := Fin.ext (by omega); subst hj0
        exact H.loopless.irrefl (v 0) (hj.symm ▸ hadj)
  have hedge_indices : ∀ (i j : Fin (k + 1)), H.Adj (v i) (v j) →
      (∃ t : Fin k, s(v i, v j) = s(v t.castSucc, v t.succ)) ∨
      s(v i, v j) = s(v 0, v (Fin.last k)) := by
    intro i j hij
    by_cases hi : 0 < i.val ∧ i.val < k
    · rcases hint_adj i hi.1 hi.2 (v j) hij with h1 | h2
      · left; refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
        rw [h1, Sym2.eq_swap]; congr 2; exact Fin.ext (by simp; omega)
      · left; exact ⟨⟨i.val, hi.2⟩, by rw [h2]; rfl⟩
    · by_cases hj : 0 < j.val ∧ j.val < k
      · rcases hint_adj j hj.1 hj.2 (v i) (H.symm.symm _ _ hij) with h1 | h2
        · left; refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
          rw [h1]; congr 2; exact Fin.ext (by simp; omega)
        · left; exact ⟨⟨j.val, hj.2⟩, by rw [h2, Sym2.eq_swap]; rfl⟩
      · have hne : i ≠ j := fun h ↦ H.loopless.irrefl (v i) (h ▸ hij)
        have hi' : i = 0 ∨ i = Fin.last k :=
          (Nat.eq_zero_or_pos i.val).imp Fin.ext (fun _ ↦ Fin.ext (by simp [Fin.val_last]; omega))
        have hj' : j = 0 ∨ j = Fin.last k :=
          (Nat.eq_zero_or_pos j.val).imp Fin.ext (fun _ ↦ Fin.ext (by simp [Fin.val_last]; omega))
        right; rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
        · exact False.elim (hne rfl)
        · rfl
        · exact Sym2.eq_swap
        · exact False.elim (hne rfl)
  by_cases hcyc : 2 ≤ k ∧ H.Adj (v 0) (v (Fin.last k))
  · let r : Fin (k + 1) → Sym2 V :=
      fun i ↦ s(v i, v ⟨(i.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩)
    have hrange : Set.range r = ((symmDiff M₁ M₂ : Finset (Sym2 V)) : Set (Sym2 V)) := by
      ext e; simp only [Set.mem_range, Finset.mem_coe, r]
      constructor
      · rintro ⟨i, rfl⟩
        by_cases hi : i.val < k
        · have hmod : (i.val + 1) % (k + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          have h1 : (⟨(i.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) =
              (⟨i.val, hi⟩ : Fin k).succ := Fin.ext hmod
          rw [h1]; exact hvAdj ⟨i.val, hi⟩
        · have hik : i = Fin.last k := Fin.ext (by simp [Fin.val_last]; omega); subst hik
          have h1 : (⟨((Fin.last k).val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) =
              0 := Fin.ext (by simp [Fin.val_last, Nat.mod_self])
          rw [h1]; exact H.symm.symm _ _ hcyc.2
      · intro he; cases h : e with
        | mk a b =>
          have hab : H.Adj a b := (symmDiffGraph_adj hM₁ hM₂).mpr (h ▸ he)
          obtain ⟨i, rfl⟩ := hU_sub a (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, e, he, h ▸ Sym2.mem_mk_left _ _⟩)
          obtain ⟨j, rfl⟩ := hU_sub b (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, e, he, h ▸ Sym2.mem_mk_right _ _⟩)
          rcases hedge_indices i j hab with ⟨t, ht⟩ | ht
          · refine ⟨t.castSucc, ?_⟩; rw [ht]
            congr 2; exact Fin.ext (by simp [Nat.mod_eq_of_lt (show t.val + 1 < k + 1 by omega)])
          · refine ⟨Fin.last k, ?_⟩; rw [ht, Sym2.eq_swap]
            congr 2; exact Fin.ext (by simp [Fin.val_last, Nat.mod_self])
    have hr_inj : Function.Injective r := by
      intro i j hij; dsimp only [r] at hij; rw [Sym2.eq_iff] at hij
      rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact v.injective h1
      · have h1' := congrArg Fin.val (v.injective h1)
        have h2' := congrArg Fin.val (v.injective h2)
        dsimp only at h1' h2'
        rcases succ_mod_cases i.isLt with ⟨_, hi⟩ | ⟨_, hi⟩ <;>
        rcases succ_mod_cases j.isLt with ⟨_, hj⟩ | ⟨_, hj⟩ <;> omega
    have hM₁_set := (G.mem_matchingFinsets M₁).mp hM₁
    have hM₂_set := (G.mem_matchingFinsets M₂).mp hM₂
    have hconsec_cyc : ∀ i : Fin (k + 1),
        r i ∈ M₁ \ M₂ ↔ r ⟨(i.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ ∉ M₁ \ M₂ := by
      intro i
      let i' : Fin (k + 1) := ⟨(i.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩
      have hne : r i ≠ r i' := fun h ↦ by
        have hval := congrArg Fin.val (hr_inj h); dsimp only [i'] at hval
        rcases succ_mod_cases i.isLt with ⟨_, hi⟩ | ⟨_, hi⟩ <;> omega
      have hri : r i ∈ symmDiff M₁ M₂ := by
        rw [← Finset.mem_coe, ← hrange]; exact Set.mem_range_self i
      have hri' : r i' ∈ symmDiff M₁ M₂ := by
        rw [← Finset.mem_coe, ← hrange]; exact Set.mem_range_self i'
      constructor
      · intro h1 h2
        exact Set.disjoint_left.mp
          (hM₁_set.2 (Finset.mem_coe.mpr (Finset.mem_sdiff.mp h1).1)
            (Finset.mem_coe.mpr (Finset.mem_sdiff.mp h2).1) hne)
          (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
      · intro h2; by_contra h1
        have h1' : r i ∈ M₂ \ M₁ := Finset.mem_sdiff.mpr
          ((Finset.mem_symmDiff.mp hri).resolve_left fun h ↦ h1 (Finset.mem_sdiff.mpr h))
        have h2' : r i' ∈ M₂ \ M₁ := Finset.mem_sdiff.mpr
          ((Finset.mem_symmDiff.mp hri').resolve_left fun h ↦ h2 (Finset.mem_sdiff.mpr h))
        exact Set.disjoint_left.mp
          (hM₂_set.2 (Finset.mem_coe.mpr (Finset.mem_sdiff.mp h1').1)
            (Finset.mem_coe.mpr (Finset.mem_sdiff.mp h2').1) hne)
          (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
    have halt : ∀ (n : ℕ) (hn : n < k + 1),
        (r ⟨n, hn⟩ ∈ M₁ \ M₂ ↔ (Even n ↔ r 0 ∈ M₁ \ M₂)) := by
      intro n; induction n with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hstep := hconsec_cyc ⟨m, by omega⟩
        have hidx : (⟨(m + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) =
            ⟨m + 1, hm⟩ := Fin.ext (Nat.mod_eq_of_lt hm)
        rw [hidx] at hstep
        have ihm := ih (by omega); rw [Nat.even_add_one]; tauto
    have hwrap : r (Fin.last k) ∈ M₁ \ M₂ ↔ r 0 ∉ M₁ \ M₂ := by
      have hw := hconsec_cyc (Fin.last k)
      have hidx : (⟨((Fin.last k).val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) =
          0 := Fin.ext (by simp [Fin.val_last, Nat.mod_self])
      rwa [hidx] at hw
    have hnot_even_k : ¬Even k := by
      have : r (Fin.last k) ∈ M₁ \ M₂ ↔ (Even k ↔ r 0 ∈ M₁ \ M₂) := halt k (by omega)
      tauto
    have heven_succ : Even (k + 1) := by rw [Nat.even_add_one]; exact hnot_even_k
    have hge4 : 4 ≤ k + 1 := by obtain ⟨m, hm⟩ := heven_succ; omega
    refine ⟨k + 1, r, Or.inr ?_, hrange⟩
    rw [isSimpleEvenEdgeCycle_iff]
    refine ⟨hge4, heven_succ, v, fun i ↦ ⟨?_, rfl⟩⟩
    exact hH_le_G _ _ ((symmDiffGraph_adj hM₁ hM₂).mpr (by
      rw [← Finset.mem_coe, ← hrange]; exact Set.mem_range_self i))
  · let r : Fin k → Sym2 V := fun i ↦ s(v i.castSucc, v i.succ)
    have hrange : Set.range r = ((symmDiff M₁ M₂ : Finset (Sym2 V)) : Set (Sym2 V)) := by
      ext e; simp only [Set.mem_range, Finset.mem_coe, r]
      constructor
      · rintro ⟨i, rfl⟩; exact hvAdj i
      · intro he; cases h : e with
        | mk a b =>
          have hab : H.Adj a b := (symmDiffGraph_adj hM₁ hM₂).mpr (h ▸ he)
          obtain ⟨i, rfl⟩ := hU_sub a (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, e, he, h ▸ Sym2.mem_mk_left _ _⟩)
          obtain ⟨j, rfl⟩ := hU_sub b (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, e, he, h ▸ Sym2.mem_mk_right _ _⟩)
          rcases hedge_indices i j hab with ⟨t, ht⟩ | ht
          · exact ⟨t, ht.symm⟩
          · by_cases hk1 : k = 1
            · refine ⟨⟨0, hk_pos⟩, ?_⟩
              rw [ht]; congr 2; exact Fin.ext (by simp [Fin.val_last, hk1])
            · exfalso; exact hcyc ⟨by omega, (symmDiffGraph_adj hM₁ hM₂).mpr (ht ▸ hab)⟩
    exact ⟨k, r, Or.inl (isSimpleEdgePath_iff.mpr
      ⟨hk_pos, v, fun i ↦ ⟨hH_le_G _ _ (hvAdj i), rfl⟩⟩), hrange⟩

/-! ### Backward Direction: Vertex-Potential Supporting Functional -/

/-- Vertex-potential sum identity: for any vertex subset `W` and matching `M'`, summing the number
of endpoints of each edge in `W` counts the vertices of `W` covered by `M'`. -/
private lemma sum_card_filter_mem_eq_covered (W : Finset V) {M' : Finset (Sym2 V)}
    (hM' : M' ∈ G.matchingFinsets) :
    ∑ e ∈ M', ((W.filter fun u : V ↦ u ∈ e).card : ℝ) =
      ((W.filter fun u : V ↦ ∃ e ∈ M', u ∈ e).card : ℝ) := by
  classical
  have hM'_set := (G.mem_matchingFinsets M').mp hM'
  have hcard : ∑ e ∈ M', (W.filter fun u : V ↦ u ∈ e).card =
      (W.filter fun u : V ↦ ∃ e ∈ M', u ∈ e).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext u; simp only [Finset.mem_biUnion, Finset.mem_filter]; tauto
    · intro e₁ he₁ e₂ he₂ hne
      change Disjoint _ _; rw [Finset.disjoint_left]; intro u hu₁ hu₂
      exact Set.disjoint_left.mp
        (hM'_set.2 (Finset.mem_coe.mpr he₁) (Finset.mem_coe.mpr he₂) hne)
        (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hu₂).2
  rw [← Nat.cast_sum, hcard]

/-- Given a matching-difference component `S = symmDiff M₁ M₂`, there exists a linear functional
on `G.edgeSet → ℝ` attaining its strict maximum over `G.matchingFinsets` precisely at `M₁` and
`M₂`. -/
private lemma exists_strict_max_functional_of_component
    {M₁ M₂ : Finset (Sym2 V)} (hM₁ : M₁ ∈ G.matchingFinsets) (hM₂ : M₂ ∈ G.matchingFinsets)
    (hcomp : G.IsMatchingDiffComponent (symmDiff M₁ M₂)) :
    ∃ (l : StrongDual ℝ (G.edgeSet → ℝ)) (c : ℝ),
      l (G.matchingIndicator M₁) = c ∧ l (G.matchingIndicator M₂) = c ∧
      ∀ M ∈ G.matchingFinsets, M ≠ M₁ → M ≠ M₂ → l (G.matchingIndicator M) < c := by
  classical
  obtain ⟨k, r, hr, hrange⟩ := isMatchingDiffComponent_iff.mp hcomp
  have hsymm : Finset.univ.image r = symmDiff M₁ M₂ := by
    ext e; rw [Finset.mem_image, ← Finset.mem_coe, ← hrange, Set.mem_range]
    simp
  have hinj : Function.Injective r := hr.elim (·.injective) (·.injective)
  have hk_pos : 0 < k := hr.elim (fun h ↦ (isSimpleEdgePath_iff.mp h).1)
    (fun h ↦ by have := (isSimpleEvenEdgeCycle_iff.mp h).1; omega)
  have halt := alternating_sdiff_of_symmDiff_eq_image hr hM₁ hM₂ hsymm.symm
  let I : Finset (Sym2 V) := M₁ ∩ M₂
  let S : Finset (Sym2 V) := symmDiff M₁ M₂
  have hS_img : Finset.univ.image r = S := hsymm
  have hI_disj_S : Disjoint I S := by
    rw [Finset.disjoint_left]; intro e heI heS
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp heI
    rcases Finset.mem_symmDiff.mp heS with ⟨_, hn⟩ | ⟨_, hn⟩
    · exact hn h2
    · exact hn h1
  let evenM : Finset (Sym2 V) := (Finset.univ.filter fun i : Fin k ↦ Even i.val).image r
  let oddM : Finset (Sym2 V) := (Finset.univ.filter fun i : Fin k ↦ Odd i.val).image r
  have hM12_eq : (M₁ = I ∪ evenM ∧ M₂ = I ∪ oddM) ∨ (M₁ = I ∪ oddM ∧ M₂ = I ∪ evenM) := by
    have hsplit : ∀ (M' : Finset (Sym2 V)), M' = M₁ ∨ M' = M₂ → M' = I ∪ (M' ∩ S) :=
      fun M' hM' ↦ by
        ext e; rcases hM' with rfl | rfl <;>
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_symmDiff, I, S] <;> tauto
    have hs1 : M₁ ∩ S = M₁ \ M₂ := by
      ext e; simp only [Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_sdiff, S]; tauto
    have hs2 : M₂ ∩ S = M₂ \ M₁ := by
      ext e; simp only [Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_sdiff, S]; tauto
    have hfilt : ∀ (A : Finset (Sym2 V)) (P : ℕ → Prop) [DecidablePred P],
        A ⊆ S → (∀ i : Fin k, r i ∈ A ↔ P i.val) →
        A = (Finset.univ.filter fun i : Fin k ↦ P i.val).image r := fun A P _ hsub hiff ↦ by
      ext e; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro he; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hS_img ▸ hsub he)
        exact ⟨i, (hiff i).mp he, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact (hiff i).mpr hi
    have hsub1 : M₁ \ M₂ ⊆ S := fun e he ↦ Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp he))
    have hsub2 : M₂ \ M₁ ⊆ S := fun e he ↦ Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp he))
    rcases halt with hp | hn
    · left; refine ⟨?_, ?_⟩
      · rw [hsplit M₁ (Or.inl rfl), hs1, hfilt (M₁ \ M₂) Even hsub1 (fun i ↦ (hp i).1)]
      · rw [hsplit M₂ (Or.inr rfl), hs2, hfilt (M₂ \ M₁) Odd hsub2 (fun i ↦ (hp i).2)]
    · right; refine ⟨?_, ?_⟩
      · rw [hsplit M₁ (Or.inl rfl), hs1, hfilt (M₁ \ M₂) Odd hsub1 (fun i ↦ (hn i).1)]
      · rw [hsplit M₂ (Or.inr rfl), hs2, hfilt (M₂ \ M₁) Even hsub2 (fun i ↦ (hn i).2)]
  -- Unified vertex-potential lemma: find W : Finset V covered by both evenM and oddM such that
  -- every vertex in W forces consecutive edges of r to alternate in any W-covering matching M' ⊆ S
  have hpot : ∃ W : Finset V,
      (∀ u ∈ W, ∃ e ∈ evenM, u ∈ e) ∧ (∀ u ∈ W, ∃ e ∈ oddM, u ∈ e) ∧
      ∀ (M' : Finset (Sym2 V)), M' ∈ G.matchingFinsets → M' ⊆ S →
        (∀ u ∈ W, ∃ e ∈ M', u ∈ e) →
        ∀ (i : ℕ) (hi : i + 1 < k), r ⟨i, by omega⟩ ∈ M' ↔ r ⟨i + 1, hi⟩ ∉ M' := by
    rcases hr with hp | hc
    · obtain ⟨_, v, hv⟩ := isSimpleEdgePath_iff.mp hp
      let W : Finset V := (Finset.univ.filter fun j : Fin (k + 1) ↦ 0 < j.val ∧ j.val < k).image v
      refine ⟨W, ?_, ?_, ?_⟩
      · intro u hu; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨hj0, hjk⟩ := (Finset.mem_filter.mp hj).2
        rcases Nat.even_or_odd j.val with he | ho
        · exact ⟨r ⟨j.val, hjk⟩, Finset.mem_image.mpr
            ⟨⟨j.val, hjk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩,
            by rw [(hv ⟨j.val, hjk⟩).2]; exact Sym2.mem_mk_left _ _⟩
        · have he' : Even (j.val - 1) := by obtain ⟨m, hm⟩ := ho; exact ⟨m, by omega⟩
          refine ⟨r ⟨j.val - 1, by omega⟩, Finset.mem_image.mpr
            ⟨⟨j.val - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'⟩, rfl⟩, ?_⟩
          rw [(hv ⟨j.val - 1, by omega⟩).2]
          have hjeq : (⟨j.val - 1, by omega⟩ : Fin k).succ = j := Fin.ext (by simp; omega)
          rw [hjeq]; exact Sym2.mem_mk_right _ _
      · intro u hu; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨hj0, hjk⟩ := (Finset.mem_filter.mp hj).2
        rcases Nat.even_or_odd j.val with he | ho
        · have ho' : Odd (j.val - 1) := by obtain ⟨m, hm⟩ := he; exact ⟨m - 1, by omega⟩
          refine ⟨r ⟨j.val - 1, by omega⟩, Finset.mem_image.mpr
            ⟨⟨j.val - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho'⟩, rfl⟩, ?_⟩
          rw [(hv ⟨j.val - 1, by omega⟩).2]
          have hjeq : (⟨j.val - 1, by omega⟩ : Fin k).succ = j := Fin.ext (by simp; omega)
          rw [hjeq]; exact Sym2.mem_mk_right _ _
        · exact ⟨r ⟨j.val, hjk⟩, Finset.mem_image.mpr
            ⟨⟨j.val, hjk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩, rfl⟩,
            by rw [(hv ⟨j.val, hjk⟩).2]; exact Sym2.mem_mk_left _ _⟩
      · intro M' hM' hM'_sub hall i hi
        have hM'_set := (G.mem_matchingFinsets M').mp hM'
        have hne : r ⟨i, by omega⟩ ≠ r ⟨i + 1, hi⟩ := fun h ↦ by
          have := congrArg Fin.val (hinj h); dsimp only at this; omega
        have hw1 : v ⟨i + 1, by omega⟩ ∈ r ⟨i, by omega⟩ := by
          rw [(hv ⟨i, by omega⟩).2]; exact Sym2.mem_mk_right _ _
        have hw2 : v ⟨i + 1, by omega⟩ ∈ r ⟨i + 1, hi⟩ := by
          rw [(hv ⟨i + 1, hi⟩).2]; exact Sym2.mem_mk_left _ _
        constructor
        · intro h1 h2
          exact Set.disjoint_left.mp
            (hM'_set.2 (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h2) hne) hw1 hw2
        · intro h2
          have hvW : v ⟨i + 1, by omega⟩ ∈ W := Finset.mem_image.mpr
            ⟨⟨i + 1, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_lt_succ i, hi⟩, rfl⟩
          obtain ⟨e, heM', hve⟩ := hall _ hvW
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (hS_img ▸ hM'_sub heM')
          rw [(hv t).2, Sym2.mem_iff] at hve
          rcases hve with hEq | hEq
          · have ht := congrArg Fin.val (v.injective hEq); simp only [Fin.val_castSucc] at ht
            have hteq : t = ⟨i + 1, hi⟩ := Fin.ext ht.symm
            exact False.elim (h2 (hteq ▸ heM'))
          · have ht := congrArg Fin.val (v.injective hEq)
            simp only [Fin.val_succ] at ht
            have hteq : t = ⟨i, by omega⟩ := Fin.ext (by dsimp only; omega)
            exact hteq ▸ heM'
    · obtain ⟨hk4, hkeven, v, hv⟩ := isSimpleEvenEdgeCycle_iff.mp hc
      let W : Finset V := Finset.univ.image v
      refine ⟨W, ?_, ?_, ?_⟩
      · intro u hu; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
        rcases Nat.even_or_odd j.val with he | ho
        · exact ⟨r j, Finset.mem_image.mpr
            ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩,
            by rw [(hv j).2]; exact Sym2.mem_mk_left _ _⟩
        · have he' : Even (j.val - 1) := by obtain ⟨m, hm⟩ := ho; exact ⟨m, by omega⟩
          let jprev : Fin k := ⟨j.val - 1, by omega⟩
          refine ⟨r jprev, Finset.mem_image.mpr
            ⟨jprev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'⟩, rfl⟩, ?_⟩
          rw [(hv jprev).2]
          have hmod : (jprev.val + 1) % k = j.val := by
            have := j.isLt; obtain ⟨m, hm⟩ := ho; dsimp only [jprev]
            rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt this]
          convert Sym2.mem_mk_right (v jprev) (v j) using 2; exact congrArg v (Fin.ext hmod)
      · intro u hu; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
        rcases Nat.even_or_odd j.val with he | ho
        · by_cases hj0 : j.val = 0
          · have ho' : Odd (k - 1) := by obtain ⟨m, hm⟩ := hkeven; exact ⟨m - 1, by omega⟩
            let jlast : Fin k := ⟨k - 1, by omega⟩
            refine ⟨r jlast, Finset.mem_image.mpr
              ⟨jlast, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho'⟩, rfl⟩, ?_⟩
            rw [(hv jlast).2]
            have hmod : (jlast.val + 1) % k = j.val := by
              dsimp only [jlast]; rw [Nat.sub_add_cancel (by omega), Nat.mod_self, hj0]
            convert Sym2.mem_mk_right (v jlast) (v j) using 2; exact congrArg v (Fin.ext hmod)
          · have ho' : Odd (j.val - 1) := by obtain ⟨m, hm⟩ := he; exact ⟨m - 1, by omega⟩
            let jprev : Fin k := ⟨j.val - 1, by omega⟩
            refine ⟨r jprev, Finset.mem_image.mpr
              ⟨jprev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho'⟩, rfl⟩, ?_⟩
            rw [(hv jprev).2]
            have hmod : (jprev.val + 1) % k = j.val := by
              have := j.isLt; dsimp only [jprev]
              rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt this]
            convert Sym2.mem_mk_right (v jprev) (v j) using 2; exact congrArg v (Fin.ext hmod)
        · exact ⟨r j, Finset.mem_image.mpr
            ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩, rfl⟩,
            by rw [(hv j).2]; exact Sym2.mem_mk_left _ _⟩
      · intro M' hM' hM'_sub hall i hi
        have hM'_set := (G.mem_matchingFinsets M').mp hM'
        have hne : r ⟨i, by omega⟩ ≠ r ⟨i + 1, hi⟩ := fun h ↦ by
          have := congrArg Fin.val (hinj h); dsimp only at this; omega
        have hw1 : v ⟨i + 1, hi⟩ ∈ r ⟨i, by omega⟩ := by
          rw [(hv ⟨i, by omega⟩).2]
          convert Sym2.mem_mk_right (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩) using 2
          exact congrArg v (Fin.ext (Nat.mod_eq_of_lt hi))
        have hw2 : v ⟨i + 1, hi⟩ ∈ r ⟨i + 1, hi⟩ := by
          rw [(hv ⟨i + 1, hi⟩).2]; exact Sym2.mem_mk_left _ _
        constructor
        · intro h1 h2
          exact Set.disjoint_left.mp
            (hM'_set.2 (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h2) hne) hw1 hw2
        · intro h2
          obtain ⟨e, heM', hve⟩ := hall _ (Finset.mem_image_of_mem v (Finset.mem_univ _))
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (hS_img ▸ hM'_sub heM')
          rw [(hv t).2, Sym2.mem_iff] at hve
          rcases hve with hEq | hEq
          · have ht := congrArg Fin.val (v.injective hEq)
            have hteq : t = ⟨i + 1, hi⟩ := Fin.ext ht.symm
            exact False.elim (h2 (hteq ▸ heM'))
          · have ht := congrArg Fin.val (v.injective hEq); dsimp only at ht
            rcases succ_mod_cases t.isLt with ⟨_, htm⟩ | ⟨_, htm⟩
            · rw [htm] at ht
              have hteq : t = ⟨i, by omega⟩ := Fin.ext (by dsimp only; omega)
              exact hteq ▸ heM'
            · rw [htm] at ht; omega
  obtain ⟨W, hcover_even, hcover_odd, hconsec_of_cover⟩ := hpot
  let wS : Sym2 V → ℝ := fun e ↦ ((W.filter fun u : V ↦ u ∈ e).card : ℝ)
  let Y : ℝ := (W.card : ℝ)
  obtain ⟨hevenM, hoddM, _, _⟩ := even_odd_matchings_of_path_or_cycle hr
  have hY_even : ∑ e ∈ evenM, wS e = Y := by
    rw [sum_card_filter_mem_eq_covered W hevenM, Finset.filter_true_of_mem hcover_even]
  have hY_odd : ∑ e ∈ oddM, wS e = Y := by
    rw [sum_card_filter_mem_eq_covered W hoddM, Finset.filter_true_of_mem hcover_odd]
  have hY_max : ∀ (M' : Finset (Sym2 V)), M' ∈ G.matchingFinsets → M' ⊆ S →
      ∑ e ∈ M', wS e ≤ Y ∧ (∑ e ∈ M', wS e = Y → M' = evenM ∨ M' = oddM) := by
    intro M' hM' hM'_sub
    rw [sum_card_filter_mem_eq_covered W hM']
    refine ⟨Nat.cast_le.mpr (Finset.card_filter_le _ _), fun heq ↦ ?_⟩
    have hcard_eq : (W.filter fun u : V ↦ ∃ e ∈ M', u ∈ e).card = W.card :=
      Nat.cast_injective heq
    have hall : ∀ u ∈ W, ∃ e ∈ M', u ∈ e := fun u hu ↦ by
      have hfeq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard_eq.ge
      have hu' : u ∈ W.filter (fun u : V ↦ ∃ e ∈ M', u ∈ e) := hfeq.symm ▸ hu
      exact (Finset.mem_filter.mp hu').2
    have hconsec := hconsec_of_cover M' hM' hM'_sub hall
    have halt' : ∀ (n : ℕ) (hn : n < k),
        (r ⟨n, hn⟩ ∈ M' ↔ (Even n ↔ r ⟨0, hk_pos⟩ ∈ M')) := by
      intro n; induction n with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hstep := hconsec m hm
        have ihm := ih (by omega)
        rw [Nat.even_add_one]
        by_cases h1 : r ⟨m + 1, hm⟩ ∈ M' <;> by_cases h2 : Even m <;>
          by_cases h3 : r ⟨0, hk_pos⟩ ∈ M' <;> simp_all
    by_cases h0 : r ⟨0, hk_pos⟩ ∈ M'
    · left; ext e
      simp only [evenM, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro he; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hS_img ▸ hM'_sub he)
        exact ⟨i, ((halt' i.val i.isLt).mp he).mpr h0, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact (halt' i.val i.isLt).mpr (iff_of_true hi h0)
    · right; ext e
      simp only [oddM, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro he; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hS_img ▸ hM'_sub he)
        exact ⟨i, Nat.not_even_iff_odd.mp fun hEv ↦ h0 (((halt' i.val i.isLt).mp he).mp hEv), rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact (halt' i.val i.isLt).mpr (iff_of_false (Nat.not_even_iff_odd.mpr hi) h0)
  let w : Sym2 V → ℝ := fun e ↦ if e ∈ I then 2 else if e ∈ S then wS e else -1
  let lLin : (G.edgeSet → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ∑ e : G.edgeSet, w e.val * x e
      map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ ↦ by ring }
  let l : StrongDual ℝ (G.edgeSet → ℝ) := lLin.toContinuousLinearMap
  have hl_ind : ∀ M ∈ G.matchingFinsets, l (G.matchingIndicator M) = ∑ e ∈ M, w e := by
    intro M hM
    have hMsub : M ⊆ G.edgeFinset := fun e he ↦
      mem_edgeFinset.mpr (((G.mem_matchingFinsets M).mp hM).1 (Finset.mem_coe.mpr he))
    change ∑ e : G.edgeSet, w e.val * G.matchingIndicator M e = ∑ e ∈ M, w e
    simp only [matchingIndicator_apply, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    refine Finset.sum_bij (fun e _ ↦ e.val) (fun e he ↦ (Finset.mem_filter.mp he).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun e he ↦ ⟨⟨e, mem_edgeFinset.mp (hMsub he)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  let c : ℝ := 2 * (I.card : ℝ) + Y
  have hsum_union_w : ∀ {A : Finset (Sym2 V)}, A ⊆ S →
      ∑ e ∈ I ∪ A, w e = 2 * (I.card : ℝ) + ∑ e ∈ A, wS e := by
    intro A hA
    have hdisj : Disjoint I A := Disjoint.mono_right hA hI_disj_S
    rw [Finset.sum_union hdisj]
    have h1 : ∑ e ∈ I, w e = 2 * (I.card : ℝ) := by
      calc ∑ e ∈ I, w e = ∑ _e ∈ I, (2 : ℝ) :=
            Finset.sum_congr rfl fun e he ↦ by simp only [w, he, ↓reduceIte]
        _ = 2 * (I.card : ℝ) := by simp [mul_comm]
    have h2 : ∑ e ∈ A, w e = ∑ e ∈ A, wS e := Finset.sum_congr rfl fun e he ↦ by
      have hnotI : e ∉ I := fun hI ↦ Finset.disjoint_left.mp hdisj hI he
      simp only [w, hnotI, ↓reduceIte, hA he]
    rw [h1, h2]
  have heven_sub : evenM ⊆ S := fun e he ↦ by
    rw [← hS_img]; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_image_of_mem r (Finset.mem_univ i)
  have hodd_sub : oddM ⊆ S := fun e he ↦ by
    rw [← hS_img]; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_image_of_mem r (Finset.mem_univ i)
  have hlM1 : l (G.matchingIndicator M₁) = c := by
    rw [hl_ind M₁ hM₁]
    rcases hM12_eq with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1, hsum_union_w heven_sub, hY_even]
    · rw [h1, hsum_union_w hodd_sub, hY_odd]
  have hlM2 : l (G.matchingIndicator M₂) = c := by
    rw [hl_ind M₂ hM₂]
    rcases hM12_eq with ⟨_, h2⟩ | ⟨_, h2⟩
    · rw [h2, hsum_union_w hodd_sub, hY_odd]
    · rw [h2, hsum_union_w heven_sub, hY_even]
  refine ⟨l, c, hlM1, hlM2, fun M hM hne1 hne2 ↦ ?_⟩
  rw [hl_ind M hM]
  have hpart : M = (M ∩ I) ∪ (M ∩ S) ∪ (M \ (I ∪ S)) := by
    ext e; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hI : e ∈ I <;> by_cases hS : e ∈ S <;> simp [hI, hS]
  have hdisj1 : Disjoint (M ∩ I) (M ∩ S) :=
    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hI_disj_S
  have hdisj2 : Disjoint ((M ∩ I) ∪ (M ∩ S)) (M \ (I ∪ S)) := by
    rw [Finset.disjoint_left]; intro e he1 he2
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at he1 he2
    rcases he1 with (⟨_, h⟩ | ⟨_, h⟩) <;> exact he2.2 (by simp [h])
  have hsum_M : ∑ e ∈ M, w e =
      2 * ((M ∩ I).card : ℝ) + ∑ e ∈ M ∩ S, wS e - ((M \ (I ∪ S)).card : ℝ) := by
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    have h1 : ∑ e ∈ M ∩ I, w e = 2 * ((M ∩ I).card : ℝ) := by
      calc ∑ e ∈ M ∩ I, w e = ∑ _e ∈ M ∩ I, (2 : ℝ) :=
            Finset.sum_congr rfl fun e he ↦ by simp only [w, (Finset.mem_inter.mp he).2, ↓reduceIte]
        _ = 2 * ((M ∩ I).card : ℝ) := by simp [mul_comm]
    have h2 : ∑ e ∈ M ∩ S, w e = ∑ e ∈ M ∩ S, wS e := Finset.sum_congr rfl fun e he ↦ by
      have heS := (Finset.mem_inter.mp he).2
      have hnotI : e ∉ I := fun hI ↦ Finset.disjoint_left.mp hI_disj_S hI heS
      simp only [w, hnotI, ↓reduceIte, heS]
    have h3 : ∑ e ∈ M \ (I ∪ S), w e = -((M \ (I ∪ S)).card : ℝ) := by
      calc ∑ e ∈ M \ (I ∪ S), w e = ∑ _e ∈ M \ (I ∪ S), (-1 : ℝ) :=
            Finset.sum_congr rfl fun e he ↦ by
              have hnot := (Finset.mem_sdiff.mp he).2
              rw [Finset.mem_union, not_or] at hnot
              simp only [w, hnot.1, hnot.2, ↓reduceIte]
        _ = -((M \ (I ∪ S)).card : ℝ) := by simp
    rw [h1, h2, h3]; ring
  have hMI_le : ((M ∩ I).card : ℝ) ≤ (I.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
  have hMS_mem : M ∩ S ∈ G.matchingFinsets := by
    rw [mem_matchingFinsets, isMatchingSet_iff]
    have hM_set := (G.mem_matchingFinsets M).mp hM
    exact ⟨fun e he ↦ hM_set.1 (Finset.mem_coe.mpr (Finset.mem_inter.mp (Finset.mem_coe.mp he)).1),
      fun e₁ he₁ e₂ he₂ hne ↦ hM_set.2
        (Finset.mem_coe.mpr (Finset.mem_inter.mp (Finset.mem_coe.mp he₁)).1)
        (Finset.mem_coe.mpr (Finset.mem_inter.mp (Finset.mem_coe.mp he₂)).1) hne⟩
  obtain ⟨hMS_le, hMS_eq⟩ := hY_max (M ∩ S) hMS_mem Finset.inter_subset_right
  have hout_nn : (0 : ℝ) ≤ ((M \ (I ∪ S)).card : ℝ) := Nat.cast_nonneg _
  rw [hsum_M]
  refine lt_of_le_of_ne (by dsimp only [c]; linarith) fun heq ↦ ?_
  have h1_eq : ((M ∩ I).card : ℝ) = (I.card : ℝ) := by dsimp only [c] at heq; linarith
  have h2_eq : ∑ e ∈ M ∩ S, wS e = Y := by dsimp only [c] at heq; linarith
  have h3_eq : ((M \ (I ∪ S)).card : ℝ) = 0 := by dsimp only [c] at heq; linarith
  have hMI_eq : M ∩ I = I :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (Nat.cast_injective h1_eq).ge
  have hout_eq : M \ (I ∪ S) = ∅ :=
    Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp h3_eq)
  have hM_eq : M = I ∪ (M ∩ S) := by
    conv_lhs => rw [hpart, hMI_eq, hout_eq, Finset.union_empty]
  rcases hMS_eq h2_eq with hEv | hOd <;> rcases hM12_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hne1 (by rw [hM_eq, hEv, h1])
  · exact hne2 (by rw [hM_eq, hEv, h2])
  · exact hne2 (by rw [hM_eq, hOd, h2])
  · exact hne1 (by rw [hM_eq, hOd, h1])

/-- Helper: flipping a matching `M₁` along a vertex-isolated subset `C ⊆ symmDiff M₁ M₂` yields a
valid matching. -/
private lemma symmDiff_component_mem_matchingFinsets {M₁ M₂ C : Finset (Sym2 V)}
    (hM₁ : M₁ ∈ G.matchingFinsets) (hM₂ : M₂ ∈ G.matchingFinsets)
    (hC_sub : C ⊆ symmDiff M₁ M₂)
    (hC_vdisj : ∀ e₁ ∈ C, ∀ e₂ ∈ M₁, e₂ ∉ C → Disjoint (e₁ : Set V) (e₂ : Set V)) :
    symmDiff M₁ C ∈ G.matchingFinsets := by
  rw [mem_matchingFinsets, isMatchingSet_iff]
  have hM₁_set := (G.mem_matchingFinsets M₁).mp hM₁
  have hM₂_set := (G.mem_matchingFinsets M₂).mp hM₂
  have hC_in_M2 : ∀ e ∈ C, e ∉ M₁ → e ∈ M₂ := fun e heC hnot1 ↦ by
    have := Finset.mem_symmDiff.mp (hC_sub heC); tauto
  refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
  · rcases Finset.mem_symmDiff.mp (Finset.mem_coe.mp he) with ⟨h1, _⟩ | ⟨hC, hn1⟩
    · exact hM₁_set.1 (Finset.mem_coe.mpr h1)
    · exact hM₂_set.1 (Finset.mem_coe.mpr (hC_in_M2 e hC hn1))
  · rcases Finset.mem_symmDiff.mp (Finset.mem_coe.mp he₁) with ⟨h1, hn1⟩ | ⟨h1C, hn1⟩ <;>
    rcases Finset.mem_symmDiff.mp (Finset.mem_coe.mp he₂) with ⟨h2, hn2⟩ | ⟨h2C, hn2⟩
    · exact hM₁_set.2 (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h2) hne
    · exact (hC_vdisj e₂ h2C e₁ h1 hn1).symm
    · exact hC_vdisj e₁ h1C e₂ h2 hn2
    · exact hM₂_set.2 (Finset.mem_coe.mpr (hC_in_M2 e₁ h1C hn1))
        (Finset.mem_coe.mpr (hC_in_M2 e₂ h2C hn2)) hne

/-- **Chvátal (1975) / Schrijver (2003, Theorem 25.3)**: two matching indicator vertices
$\mathbf{1}_{M_1}$ and $\mathbf{1}_{M_2}$ of Edmonds' matching polytope `G.matchingPolytope` are
adjacent in the $1$-skeleton if and only if $M_1 \triangle M_2$ is the edge set of a simple path
or a simple even cycle in `G`. -/
theorem isAdjacentVertex_matchingPolytope_iff [DecidableRel G.Adj]
    {M₁ M₂ : Finset (Sym2 V)} (hM₁ : M₁ ∈ G.matchingFinsets) (hM₂ : M₂ ∈ G.matchingFinsets) :
    Convex.IsAdjacentVertex G.matchingPolytope (G.matchingIndicator M₁) (G.matchingIndicator M₂) ↔
      G.IsMatchingDiffComponent (symmDiff M₁ M₂) := by
  classical
  constructor
  · intro hadj
    obtain ⟨_, _, hne_ind, hedge⟩ := Convex.isAdjacentVertex_iff.mp hadj
    have hM_ne : M₁ ≠ M₂ := fun h ↦ hne_ind (by rw [h])
    have hsymm_ne : (symmDiff M₁ M₂).Nonempty :=
      Finset.ne_empty_iff_nonempty.mp fun h ↦ hM_ne (symmDiff_eq_bot.mp h)
    let H := symmDiffGraph hM₁ hM₂
    refine isMatchingDiffComponent_of_connected hM₁ hM₂ hsymm_ne fun u w hu hw ↦ ?_
    by_contra hnot_reach
    let C : Finset (Sym2 V) := (symmDiff M₁ M₂).filter fun e ↦ ∀ a ∈ e, H.Reachable u a
    have hC_sub : C ⊆ symmDiff M₁ M₂ := Finset.filter_subset _ _
    have hC_ne : C.Nonempty := by
      obtain ⟨e, he, hue⟩ := hu
      refine ⟨e, Finset.mem_filter.mpr ⟨he, fun a ha ↦ ?_⟩⟩
      cases h : e with
      | mk x y =>
        rw [h, Sym2.mem_iff] at hue ha
        have hxy : H.Adj x y := (symmDiffGraph_adj hM₁ hM₂).mpr (h ▸ he)
        rcases hue with rfl | rfl <;> rcases ha with rfl | rfl
        · exact SimpleGraph.Reachable.refl _
        · exact hxy.reachable
        · exact hxy.symm.reachable
        · exact SimpleGraph.Reachable.refl _
    have hC_strict : C ≠ symmDiff M₁ M₂ := fun hEq ↦ by
      obtain ⟨e, he, hwe⟩ := hw
      have heC : e ∈ C := hEq.symm ▸ he
      exact hnot_reach ((Finset.mem_filter.mp heC).2 w hwe)
    have hC_vdisj : ∀ e₁ ∈ C, ∀ e₂ ∈ M₁ ∪ M₂, e₂ ∉ C →
        Disjoint (e₁ : Set V) (e₂ : Set V) := by
      intro e₁ he₁ e₂ he₂ he₂_notC
      rw [Set.disjoint_left]; intro z hz1 hz2
      have he₁S := (Finset.mem_filter.mp he₁).1
      have hreach_z : H.Reachable u z := (Finset.mem_filter.mp he₁).2 z hz1
      by_cases he₂S : e₂ ∈ symmDiff M₁ M₂
      · apply he₂_notC
        refine Finset.mem_filter.mpr ⟨he₂S, fun a ha ↦ ?_⟩
        cases h : e₂ with
        | mk x y =>
          have hxy : H.Adj x y := (symmDiffGraph_adj hM₁ hM₂).mpr (h ▸ he₂S)
          rw [SetLike.mem_coe, h, Sym2.mem_iff] at hz2
          rw [h, Sym2.mem_iff] at ha
          rcases hz2 with rfl | rfl <;> rcases ha with rfl | rfl
          · exact hreach_z
          · exact hreach_z.trans hxy.reachable
          · exact hreach_z.trans hxy.symm.reachable
          · exact hreach_z
      · have he₂_inter : e₂ ∈ M₁ ∧ e₂ ∈ M₂ := by
          rw [Finset.mem_union] at he₂; rw [Finset.mem_symmDiff] at he₂S; tauto
        have hne12 : e₁ ≠ e₂ := fun h ↦ he₂S (h ▸ he₁S)
        rcases Finset.mem_symmDiff.mp he₁S with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact Set.disjoint_left.mp
            (((G.mem_matchingFinsets M₁).mp hM₁).2
              (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr he₂_inter.1) hne12) hz1 hz2
        · exact Set.disjoint_left.mp
            (((G.mem_matchingFinsets M₂).mp hM₂).2
              (Finset.mem_coe.mpr h2) (Finset.mem_coe.mpr he₂_inter.2) hne12) hz1 hz2
    let M₃ : Finset (Sym2 V) := symmDiff M₁ C
    let M₄ : Finset (Sym2 V) := symmDiff M₂ C
    have hM₃ : M₃ ∈ G.matchingFinsets := symmDiff_component_mem_matchingFinsets hM₁ hM₂ hC_sub
      (fun e₁ he₁ e₂ he₂ hn ↦ hC_vdisj e₁ he₁ e₂ (Finset.mem_union_left _ he₂) hn)
    have hM₄ : M₄ ∈ G.matchingFinsets := symmDiff_component_mem_matchingFinsets hM₂ hM₁
      (symmDiff_comm M₁ M₂ ▸ hC_sub)
      (fun e₁ he₁ e₂ he₂ hn ↦ hC_vdisj e₁ he₁ e₂ (Finset.mem_union_right _ he₂) hn)
    have hM₃_ne1 : M₃ ≠ M₁ := fun h ↦ by
      obtain ⟨e, heC⟩ := hC_ne
      have := Finset.ext_iff.mp h e; rw [Finset.mem_symmDiff] at this; tauto
    have hM₃_ne2 : M₃ ≠ M₂ := fun h ↦ by
      apply hC_strict; ext e
      have h' := Finset.ext_iff.mp h e
      simp only [M₃, Finset.mem_symmDiff] at h' ⊢
      exact ⟨fun heC ↦ Finset.mem_symmDiff.mp (hC_sub heC), fun heS ↦ by by_contra; tauto⟩
    have hmid : (1 - (1 / 2 : ℝ)) • G.matchingIndicator M₃ +
        (1 / 2 : ℝ) • G.matchingIndicator M₄ =
        (1 - (1 / 2 : ℝ)) • G.matchingIndicator M₁ +
        (1 / 2 : ℝ) • G.matchingIndicator M₂ := by
      ext e
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, matchingIndicator_apply, M₃, M₄]
      by_cases heC : e.val ∈ C
      · rcases Finset.mem_symmDiff.mp (hC_sub heC) with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;>
          · simp [Finset.mem_symmDiff, heC, h1, h2]; norm_num
      · simp [Finset.mem_symmDiff, heC]
    have hmid_mem : (1 - (1 / 2 : ℝ)) • G.matchingIndicator M₃ +
        (1 / 2 : ℝ) • G.matchingIndicator M₄ ∈
          segment ℝ (G.matchingIndicator M₁) (G.matchingIndicator M₂) :=
      hmid ▸ ⟨1 - 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hface : Convex.IsFace G.matchingPolytope
        (segment ℝ (G.matchingIndicator M₁) (G.matchingIndicator M₂)) :=
      (Convex.isKFace_iff.mp (Convex.isEdge_iff.mp hedge)).1
    have hM₃_in_seg := hface.mem_left_of_open_combo
      (G.matchingIndicator_mem_matchingPolytope hM₃)
      (G.matchingIndicator_mem_matchingPolytope hM₄) (by constructor <;> norm_num) hmid_mem
    have hM₃_ext : G.matchingIndicator M₃ ∈ G.matchingPolytope.extremePoints ℝ := by
      rw [G.extremePoints_matchingPolytope, G.mem_matchingIndicatorSet_iff]
      exact ⟨M₃, hM₃, rfl⟩
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hM₃_in_seg
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simp only [zero_smul, one_smul, zero_add] at hcomb
      exact hM₃_ne2 (G.matchingIndicator_injOn hM₃ hM₂ hcomb.symm)
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1; simp only [zero_smul, one_smul, add_zero] at hcomb
        exact hM₃_ne1 (G.matchingIndicator_injOn hM₃ hM₁ hcomb.symm)
      · have hEq := hM₃_ext.2 (G.matchingIndicator_mem_matchingPolytope hM₁)
          (G.matchingIndicator_mem_matchingPolytope hM₂) ⟨a, b, ha_pos, hb_pos, hab, hcomb⟩
        exact hM₃_ne1 (G.matchingIndicator_injOn hM₃ hM₁ hEq.symm)
  · intro hcomp
    obtain ⟨k, r, hr, hrange⟩ := isMatchingDiffComponent_iff.mp hcomp
    have hk_pos : 0 < k := hr.elim (fun h ↦ (isSimpleEdgePath_iff.mp h).1)
      (fun h ↦ by have := (isSimpleEvenEdgeCycle_iff.mp h).1; omega)
    have hM_ne : M₁ ≠ M₂ := fun h ↦ by
      have h0 : r ⟨0, hk_pos⟩ ∈ symmDiff M₁ M₂ := by
        rw [← Finset.mem_coe, ← hrange]; exact Set.mem_range_self (⟨0, hk_pos⟩ : Fin k)
      rw [h, symmDiff_self] at h0; exact Finset.notMem_empty _ h0
    have hne_ind : G.matchingIndicator M₁ ≠ G.matchingIndicator M₂ := fun h ↦
      hM_ne (G.matchingIndicator_injOn hM₁ hM₂ h)
    rw [Convex.isAdjacentVertex_iff]
    refine ⟨by rw [G.extremePoints_matchingPolytope, G.mem_matchingIndicatorSet_iff]
               exact ⟨M₁, hM₁, rfl⟩,
      by rw [G.extremePoints_matchingPolytope, G.mem_matchingIndicatorSet_iff]
         exact ⟨M₂, hM₂, rfl⟩, hne_ind, ?_⟩
    rw [Convex.isEdge_iff, Convex.isKFace_iff]
    refine ⟨?_, ⟨G.matchingIndicator M₁, left_mem_segment ℝ _ _⟩, ?_⟩
    · obtain ⟨l, c, hl1, hl2, hlt⟩ := exists_strict_max_functional_of_component hM₁ hM₂ hcomp
      rw [Convex.isFace_iff]; intro _; refine ⟨l, ?_⟩
      ext x; simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨a, b, ha, hb, hab, rfl⟩
        have hxP := G.convex_matchingPolytope (G.matchingIndicator_mem_matchingPolytope hM₁)
          (G.matchingIndicator_mem_matchingPolytope hM₂) ha hb hab
        have hlx : l (a • G.matchingIndicator M₁ + b • G.matchingIndicator M₂) = c := by
          rw [map_add, map_smul, map_smul, hl1, hl2, smul_eq_mul, smul_eq_mul]
          linear_combination c * hab
        refine ⟨hxP, fun y hy ↦ ?_⟩
        rw [hlx]
        rw [G.matchingPolytope_eq_convexHull, G.matchingIndicatorSet_def,
          ← Finset.coe_image, Finset.mem_convexHull'] at hy
        obtain ⟨w, hw_nn, hw_sum, rfl⟩ := hy
        rw [map_sum]
        calc ∑ z ∈ G.matchingFinsets.image G.matchingIndicator, l (w z • z)
            = ∑ z ∈ G.matchingFinsets.image G.matchingIndicator, w z * l z :=
              Finset.sum_congr rfl fun z _ ↦ by rw [map_smul, smul_eq_mul]
          _ ≤ ∑ z ∈ G.matchingFinsets.image G.matchingIndicator, w z * c := by
              refine Finset.sum_le_sum fun z hz ↦ ?_
              obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hz
              have hle : l (G.matchingIndicator M) ≤ c := by
                by_cases h1 : M = M₁
                · subst h1; exact hl1.le
                · by_cases h2 : M = M₂
                  · subst h2; exact hl2.le
                  · exact (hlt M hM h1 h2).le
              exact mul_le_mul_of_nonneg_left hle (hw_nn _ hz)
          _ = c := by rw [← Finset.sum_mul, hw_sum, one_mul]
      · rintro ⟨hxP, hmax⟩
        have hle1 := hmax _ (G.matchingIndicator_mem_matchingPolytope hM₁)
        rw [G.matchingPolytope_eq_convexHull, G.matchingIndicatorSet_def,
          ← Finset.coe_image, Finset.mem_convexHull'] at hxP
        obtain ⟨w, hw_nn, hw_sum, rfl⟩ := hxP
        have hsum_ge : c ≤ ∑ z ∈ G.matchingFinsets.image G.matchingIndicator, w z * l z := by
          rw [← hl1]; simpa [map_sum, map_smul, smul_eq_mul] using hle1
        have hterm_nn : ∀ z ∈ G.matchingFinsets.image G.matchingIndicator, 0 ≤ w z * (c - l z) := by
          intro z hz; obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hz
          have hle : l (G.matchingIndicator M) ≤ c := by
            by_cases h1 : M = M₁
            · subst h1; exact hl1.le
            · by_cases h2 : M = M₂
              · subst h2; exact hl2.le
              · exact (hlt M hM h1 h2).le
          exact mul_nonneg (hw_nn _ hz) (sub_nonneg.mpr hle)
        have hsum_zero :
            ∑ z ∈ G.matchingFinsets.image G.matchingIndicator, w z * (c - l z) = 0 := by
          have hge := Finset.sum_nonneg hterm_nn
          have heq' : ∑ z ∈ G.matchingFinsets.image G.matchingIndicator, w z * (c - l z) =
              (∑ z ∈ G.matchingFinsets.image G.matchingIndicator, w z) * c -
                ∑ z ∈ G.matchingFinsets.image G.matchingIndicator, w z * l z := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [heq', hw_sum, one_mul] at hge ⊢; linarith
        have hzero : ∀ z ∈ G.matchingFinsets.image G.matchingIndicator,
            z ≠ G.matchingIndicator M₁ → z ≠ G.matchingIndicator M₂ → w z = 0 := by
          intro z hz hz1 hz2
          have hprod := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_zero z hz
          obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hz
          have hpos := sub_pos.mpr (hlt M hM (fun h ↦ hz1 (by rw [h])) (fun h ↦ hz2 (by rw [h])))
          rcases mul_eq_zero.mp hprod with hw0 | h0
          · exact hw0
          · linarith
        have hpair_sub : ({G.matchingIndicator M₁, G.matchingIndicator M₂} :
            Finset (G.edgeSet → ℝ)) ⊆ G.matchingFinsets.image G.matchingIndicator := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact Finset.mem_image_of_mem _ (by assumption)
        have hsum_pair : ∑ z ∈ G.matchingFinsets.image G.matchingIndicator, w z • z =
            w (G.matchingIndicator M₁) • G.matchingIndicator M₁ +
            w (G.matchingIndicator M₂) • G.matchingIndicator M₂ := by
          rw [← Finset.sum_subset hpair_sub fun z hz hnot ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            rw [hzero z hz hnot.1 hnot.2, zero_smul], Finset.sum_pair hne_ind]
        have hw_pair : w (G.matchingIndicator M₁) + w (G.matchingIndicator M₂) = 1 := by
          rw [← Finset.sum_pair hne_ind,
            Finset.sum_subset hpair_sub fun z hz hnot ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
              exact hzero z hz hnot.1 hnot.2]
          exact hw_sum
        rw [hsum_pair]
        exact ⟨w (G.matchingIndicator M₁), w (G.matchingIndicator M₂),
          hw_nn _ (Finset.mem_image_of_mem _ hM₁),
          hw_nn _ (Finset.mem_image_of_mem _ hM₂), hw_pair, rfl⟩
    · rw [Convex.affineDim_def, vectorSpan_segment]
      exact finrank_span_singleton (sub_ne_zero.mpr hne_ind.symm)

/-- Vertex-level reformulation of `SimpleGraph.isAdjacentVertex_matchingPolytope_iff`:
two points $u, v \in \mathbb{R}^{E(G)}$ are adjacent vertices of `G.matchingPolytope` if and only
if they are indicator vectors of matchings $M_1, M_2$ whose symmetric difference is a simple path
or simple even cycle in `G`. -/
theorem isAdjacentVertex_matchingPolytope_iff_exists [DecidableRel G.Adj]
    {u v : G.edgeSet → ℝ} :
    Convex.IsAdjacentVertex G.matchingPolytope u v ↔
      ∃ M₁ ∈ G.matchingFinsets, ∃ M₂ ∈ G.matchingFinsets,
        G.matchingIndicator M₁ = u ∧ G.matchingIndicator M₂ = v ∧
        G.IsMatchingDiffComponent (symmDiff M₁ M₂) := by
  constructor
  · intro hadj
    have hu := hadj.left_mem; have hv := hadj.right_mem
    rw [G.extremePoints_matchingPolytope, G.mem_matchingIndicatorSet_iff] at hu hv
    obtain ⟨M₁, hM₁, rfl⟩ := hu; obtain ⟨M₂, hM₂, rfl⟩ := hv
    exact ⟨M₁, hM₁, M₂, hM₂, rfl, rfl, (isAdjacentVertex_matchingPolytope_iff hM₁ hM₂).mp hadj⟩
  · rintro ⟨M₁, hM₁, M₂, hM₂, rfl, rfl, hcomp⟩
    exact (isAdjacentVertex_matchingPolytope_iff hM₁ hM₂).mpr hcomp

end AdjacencyProof

/-! ### Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- On $K_3$, the empty matching and the single-edge matching $\{01\}$ are adjacent vertices of
Edmonds' matching polytope. -/
theorem completeGraph_fin_three_empty_adj_single :
    Convex.IsAdjacentVertex (⊤ : SimpleGraph (Fin 3)).matchingPolytope
      ((⊤ : SimpleGraph (Fin 3)).matchingIndicator ∅)
      ((⊤ : SimpleGraph (Fin 3)).matchingIndicator {s((0 : Fin 3), 1)}) := by
  have h0 : (∅ : Finset (Sym2 (Fin 3))) ∈ (⊤ : SimpleGraph (Fin 3)).matchingFinsets := by
    rw [mem_matchingFinsets, isMatchingSet_iff]; simp
  have h1 : ({s((0 : Fin 3), 1)} : Finset (Sym2 (Fin 3))) ∈
      (⊤ : SimpleGraph (Fin 3)).matchingFinsets := by
    rw [mem_matchingFinsets, isMatchingSet_iff]; exact ⟨by simp, by simp⟩
  rw [isAdjacentVertex_matchingPolytope_iff h0 h1, isMatchingDiffComponent_iff]
  refine ⟨1, fun _ ↦ s((0 : Fin 3), 1), Or.inl ?_, ?_⟩
  · rw [isSimpleEdgePath_iff]
    refine ⟨by decide, ⟨![0, 1], by decide⟩, fun i ↦ ?_⟩
    fin_cases i; exact ⟨by decide, rfl⟩
  · ext e; simp [Finset.coe_symmDiff, Set.mem_symmDiff]

/-- On $K_4$, the empty matching and the two-edge matching $\{01, 23\}$ are **not** adjacent
vertices of Edmonds' matching polytope (their symmetric difference has two disconnected edges). -/
theorem completeGraph_fin_four_not_adj_two_edges :
    ¬Convex.IsAdjacentVertex (⊤ : SimpleGraph (Fin 4)).matchingPolytope
      ((⊤ : SimpleGraph (Fin 4)).matchingIndicator ∅)
      ((⊤ : SimpleGraph (Fin 4)).matchingIndicator
        {s((0 : Fin 4), 1), s((2 : Fin 4), 3)}) := by
  have h0 : (∅ : Finset (Sym2 (Fin 4))) ∈ (⊤ : SimpleGraph (Fin 4)).matchingFinsets := by
    rw [mem_matchingFinsets, isMatchingSet_iff]; simp
  have h2 : ({s((0 : Fin 4), 1), s((2 : Fin 4), 3)} : Finset (Sym2 (Fin 4))) ∈
      (⊤ : SimpleGraph (Fin 4)).matchingFinsets := by
    rw [mem_matchingFinsets, isMatchingSet_iff]
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he
      rcases he with rfl | rfl <;> decide
    · intro e₁ he₁ e₂ he₂ hne
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he₁ he₂
      rw [Set.disjoint_left]; intro v hv₁ hv₂
      rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
      · exact hne rfl
      · rw [SetLike.mem_coe, Sym2.mem_iff] at hv₁ hv₂; omega
      · rw [SetLike.mem_coe, Sym2.mem_iff] at hv₁ hv₂; omega
      · exact hne rfl
  rw [isAdjacentVertex_matchingPolytope_iff h0 h2, isMatchingDiffComponent_iff]
  rintro ⟨k, r, hr, hrange⟩
  have hsymm : Finset.univ.image r = symmDiff ∅ {s((0 : Fin 4), 1), s(2, 3)} := by
    ext e; rw [Finset.mem_image, ← Finset.mem_coe, ← hrange, Set.mem_range]; simp
  have hcard : k = 2 := by
    have hinj := hr.elim (·.injective) (·.injective)
    have h1 := Finset.card_image_of_injective Finset.univ hinj
    rw [Finset.card_univ, Fintype.card_fin, hsymm] at h1
    have h2' : (symmDiff (∅ : Finset (Sym2 (Fin 4))) {s(0, 1), s(2, 3)}).card = 2 := by decide
    omega
  subst hcard
  rcases hr with hp | hc
  · obtain ⟨_, v, hv⟩ := isSimpleEdgePath_iff.mp hp
    have h0' : r 0 ∈ ({s((0 : Fin 4), 1), s((2 : Fin 4), 3)} : Finset (Sym2 (Fin 4))) := by
      have h' : r 0 ∈ symmDiff ∅ {s((0 : Fin 4), 1), s((2 : Fin 4), 3)} :=
        hsymm ▸ Finset.mem_image_of_mem r (Finset.mem_univ 0)
      simpa [Finset.mem_symmDiff] using h'
    have h1' : r 1 ∈ ({s((0 : Fin 4), 1), s((2 : Fin 4), 3)} : Finset (Sym2 (Fin 4))) := by
      have h' : r 1 ∈ symmDiff ∅ {s((0 : Fin 4), 1), s((2 : Fin 4), 3)} :=
        hsymm ▸ Finset.mem_image_of_mem r (Finset.mem_univ 1)
      simpa [Finset.mem_symmDiff] using h'
    have hne : r 0 ≠ r 1 := fun h ↦ absurd (hp.injective h) (by decide)
    have hv1_0 : v 1 ∈ r 0 := by rw [(hv 0).2]; exact Sym2.mem_mk_right _ _
    have hv1_1 : v 1 ∈ r 1 := by rw [(hv 1).2]; exact Sym2.mem_mk_left _ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0' h1'
    rcases h0' with h0'' | h0'' <;> rcases h1' with h1'' | h1''
    · exact hne (h0''.trans h1''.symm)
    · rw [h0'', Sym2.mem_iff] at hv1_0; rw [h1'', Sym2.mem_iff] at hv1_1; omega
    · rw [h0'', Sym2.mem_iff] at hv1_0; rw [h1'', Sym2.mem_iff] at hv1_1; omega
    · exact hne (h0''.trans h1''.symm)
  · have := (isSimpleEvenEdgeCycle_iff.mp hc).1; omega

end Witnesses

end SimpleGraph
