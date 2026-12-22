module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Complete Multipartite Graphs and Disjoint Unions of Cliques

This module provides the canonical `SimpleGraph` API for partition-induced complete multipartite
graphs and their complement disjoint-clique graphs, together with their canonical specializations
to uniform product partitions `Fin m × Fin k` ($m K_k$) and variable-size indexed sigma partitions
`Σ i : ι, Fin (sizes i)` ($\bigsqcup_{i \in \iota} K_{\mathrm{sizes}(i)}$):

1. **Partition-induced complete multipartite and disjoint-clique graphs
   (`SimpleGraph.completeMultipartite`, `SimpleGraph.disjointCliques`)**: for any partition map
   `g : X → ι`, `completeMultipartite g` joins vertices in distinct fibers (`g x ≠ g y`), while its
   complement `disjointCliques g` joins distinct vertices in the same fiber (`x ≠ y ∧ g x = g y`),
   with vertex-degree formulas, connectedness of `completeMultipartite g` for `|ι| ≥ 2` and
   surjective `g`, handshaking edge count `2 * |E(disjointCliques g)| = |ι| * n * (n - 1)` for
   uniform fiber size `n`, and fiber invariance along walks.
2. **Uniform disjoint clique unions (`SimpleGraph.uniformDisjointCliques`)**: `m` disjoint cliques
   of order `k` on `Fin m × Fin k` defined as `disjointCliques Prod.fst`, with exact adjacency
   `x.1 = y.1 ∧ x.2 ≠ y.2`, `(k - 1)`-regularity, and edge count
   `2 * |E(uniformDisjointCliques m k)| = m * k * (k - 1)`.
3. **Indexed variable-size disjoint clique unions (`SimpleGraph.sigmaDisjointCliques`)**: disjoint
   union of cliques of sizes `sizes : ι → ℕ` on `Σ i : ι, Fin (sizes i)` defined as
   `disjointCliques Sigma.fst`, with exact adjacency `a.1 = b.1 ∧ a.2.1 ≠ b.2.1` (equivalently
   `a.1 = b.1 ∧ a ≠ b`) and vertex degree `sizes a.1 - 1`.

## Main declarations

- `SimpleGraph.completeMultipartite`, `SimpleGraph.completeMultipartite_def`,
  `SimpleGraph.completeMultipartite_adj`, `SimpleGraph.instDecidableRelCompleteMultipartite`,
  `SimpleGraph.degree_completeMultipartite`, `SimpleGraph.connected_completeMultipartite`.
- `SimpleGraph.disjointCliques`, `SimpleGraph.disjointCliques_def`,
  `SimpleGraph.disjointCliques_adj`, `SimpleGraph.instDecidableRelDisjointCliques`,
  `SimpleGraph.compl_completeMultipartite`, `SimpleGraph.compl_disjointCliques`,
  `SimpleGraph.degree_disjointCliques`,
  `SimpleGraph.two_mul_card_edgeFinset_disjointCliques_of_card_fiber`,
  `SimpleGraph.map_eq_of_walk_disjointCliques`.
- `SimpleGraph.uniformDisjointCliques`, `SimpleGraph.uniformDisjointCliques_def`,
  `SimpleGraph.uniformDisjointCliques_adj`, `SimpleGraph.instDecidableRelUniformDisjointCliques`,
  `SimpleGraph.degree_uniformDisjointCliques`,
  `SimpleGraph.isRegularOfDegree_uniformDisjointCliques`,
  `SimpleGraph.two_mul_card_edgeFinset_uniformDisjointCliques`.
- `SimpleGraph.sigmaDisjointCliques`, `SimpleGraph.sigmaDisjointCliques_def`,
  `SimpleGraph.sigmaDisjointCliques_adj`, `SimpleGraph.sigmaDisjointCliques_adj_iff_fst_eq_and_ne`,
  `SimpleGraph.instDecidableRelSigmaDisjointCliques`, `SimpleGraph.degree_sigmaDisjointCliques`.

## References

* Saeed Shaebani, *Concerning FAT Colorings of Graphs*, arXiv:2512.11153 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Partition-induced complete multipartite and disjoint-clique graphs -/

section PartitionGraphs

/-- The complete multipartite graph on `X` induced by the part assignment `g : X → ι`, where two
vertices are adjacent if and only if they lie in distinct parts (`g x ≠ g y`). -/
def completeMultipartite {X ι : Type*} (g : X → ι) : SimpleGraph X where
  Adj x y := g x ≠ g y
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

/-- Definitional unfolding of `SimpleGraph.completeMultipartite`. -/
lemma completeMultipartite_def {X ι : Type*} (g : X → ι) :
    completeMultipartite g =
      { Adj := fun x y ↦ g x ≠ g y
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ h rfl⟩ } := rfl

/-- Adjacency in `SimpleGraph.completeMultipartite g` holds iff `g x ≠ g y`. -/
@[simp, grind =]
lemma completeMultipartite_adj {X ι : Type*} (g : X → ι) (x y : X) :
    (completeMultipartite g).Adj x y ↔ g x ≠ g y := Iff.rfl

/-- Canonical decidable adjacency for `SimpleGraph.completeMultipartite g`. -/
instance instDecidableRelCompleteMultipartite {X ι : Type*} (g : X → ι) [DecidableEq ι] :
    DecidableRel (completeMultipartite g).Adj := fun x y ↦ inferInstanceAs (Decidable (g x ≠ g y))

/-- The disjoint union of cliques on `X` induced by `g : X → ι`, where two vertices are adjacent
if and only if they are distinct and lie in the same part (`x ≠ y ∧ g x = g y`). -/
def disjointCliques {X ι : Type*} (g : X → ι) : SimpleGraph X where
  Adj x y := x ≠ y ∧ g x = g y
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `SimpleGraph.disjointCliques`. -/
lemma disjointCliques_def {X ι : Type*} (g : X → ι) :
    disjointCliques g =
      { Adj := fun x y ↦ x ≠ y ∧ g x = g y
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency in `SimpleGraph.disjointCliques g` holds iff `x ≠ y ∧ g x = g y`. -/
@[simp, grind =]
lemma disjointCliques_adj {X ι : Type*} (g : X → ι) (x y : X) :
    (disjointCliques g).Adj x y ↔ x ≠ y ∧ g x = g y := Iff.rfl

/-- Canonical decidable adjacency for `SimpleGraph.disjointCliques g`. -/
instance instDecidableRelDisjointCliques {X ι : Type*} (g : X → ι)
    [DecidableEq X] [DecidableEq ι] :
    DecidableRel (disjointCliques g).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y ∧ g x = g y))

/-- The complement of `SimpleGraph.completeMultipartite g` is `SimpleGraph.disjointCliques g`. -/
lemma compl_completeMultipartite {X ι : Type*} (g : X → ι) :
    (completeMultipartite g)ᶜ = disjointCliques g := by
  ext x y; simp [compl_adj]

/-- The complement of `SimpleGraph.disjointCliques g` is `SimpleGraph.completeMultipartite g`. -/
lemma compl_disjointCliques {X ι : Type*} (g : X → ι) :
    (disjointCliques g)ᶜ = completeMultipartite g := by
  rw [← compl_completeMultipartite, compl_compl]

/-- If the part of `x` has size `n`, then the degree of `x` in `completeMultipartite g` is
`|X| - n`. -/
lemma degree_completeMultipartite {X ι : Type*} [Fintype X] [DecidableEq ι]
    {g : X → ι} [DecidableRel (completeMultipartite g).Adj] {x : X} {n : ℕ}
    (hfib : (Finset.univ.filter fun y : X ↦ g y = g x).card = n) :
    (completeMultipartite g).degree x = Fintype.card X - n := by
  rw [← card_neighborFinset_eq_degree]
  have hnb : (completeMultipartite g).neighborFinset x =
      Finset.univ.filter (fun y : X ↦ ¬ g y = g x) := by
    ext y; simp [mem_neighborFinset, ne_comm]
  rw [hnb]
  have hcompl := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset X)) (p := fun y : X ↦ g y = g x)
  rw [hfib, Finset.card_univ] at hcompl; omega

/-- The complete multipartite graph `completeMultipartite g` is connected whenever there are at
least two parts and every part is nonempty. -/
theorem connected_completeMultipartite {X ι : Type*} [Fintype ι] {g : X → ι}
    (hm : 2 ≤ Fintype.card ι) (hsurj : Function.Surjective g) :
    (completeMultipartite g).Connected := by
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  obtain ⟨x₀, _⟩ := hsurj i₀
  have : Nonempty X := ⟨x₀⟩
  refine Connected.mk fun x y ↦ ?_
  by_cases hxy : g x = g y
  · have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨j, hj⟩ := exists_ne (g x)
    obtain ⟨z, hz⟩ := hsurj j
    have hxz : (completeMultipartite g).Adj x z := by
      rw [completeMultipartite_adj, hz]; exact hj.symm
    have hzy : (completeMultipartite g).Adj z y := by
      rw [completeMultipartite_adj, hz, ← hxy]; exact hj
    exact hxz.reachable.trans hzy.reachable
  · exact (show (completeMultipartite g).Adj x y from hxy).reachable

/-- If the part of `x` has size `n`, then the degree of `x` in `disjointCliques g` is `n - 1`. -/
lemma degree_disjointCliques {X ι : Type*} [Fintype X] [DecidableEq ι]
    {g : X → ι} [DecidableRel (disjointCliques g).Adj] {x : X} {n : ℕ}
    (hfib : (Finset.univ.filter fun y : X ↦ g y = g x).card = n) :
    (disjointCliques g).degree x = n - 1 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  have hnb : (disjointCliques g).neighborFinset x =
      (Finset.univ.filter fun y : X ↦ g y = g x).erase x := by
    ext y; simp [mem_neighborFinset, eq_comm]
  rw [hnb, Finset.card_erase_of_mem (by simp), hfib]

/-- Exact handshaking edge count `2 * |E(disjointCliques g)| = |ι| * n * (n - 1)` for any partition
`g : X → ι` with uniform fiber size `n`. -/
theorem two_mul_card_edgeFinset_disjointCliques_of_card_fiber {X ι : Type*} [Fintype X] [Fintype ι]
    [DecidableEq ι] {g : X → ι} [DecidableRel (disjointCliques g).Adj] {n : ℕ}
    (hfib : ∀ i : ι, (Finset.univ.filter fun y : X ↦ g y = i).card = n) :
    2 * (disjointCliques g).edgeFinset.card = Fintype.card ι * n * (n - 1) := by
  have hcard : Fintype.card X = Fintype.card ι * n := by
    calc
      Fintype.card X = ∑ i : ι, (Finset.univ.filter fun x : X ↦ g x = i).card := by
        simpa using (Finset.card_eq_sum_card_fiberwise (f := g) (s := Finset.univ)
          (t := Finset.univ) (fun x _ ↦ Finset.mem_univ (g x)))
      _ = Fintype.card ι * n := by simp [hfib]
  rw [← (disjointCliques g).sum_degrees_eq_twice_card_edges]
  have hdeg : ∀ x : X, (disjointCliques g).degree x = n - 1 := fun x ↦
    degree_disjointCliques (hfib (g x))
  simp_rw [hdeg]
  rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul]

/-- Every walk in `H` maps under a graph homomorphism `f : H →g disjointCliques g` into a single
fiber of `g`. -/
lemma map_eq_of_walk_disjointCliques {W X ι : Type*} {H : SimpleGraph W} {g : X → ι}
    (f : H →g disjointCliques g) {u v : W} (p : H.Walk u v) :
    g (f u) = g (f v) := by
  induction p with
  | nil => rfl
  | cons hxy _ ih => exact ((disjointCliques_adj g _ _).mp (f.map_adj hxy)).2.trans ih

end PartitionGraphs

/-! ### 2. Uniform disjoint clique unions `m K_k` on `Fin m × Fin k` -/

section UniformDisjointCliques

/-- The disjoint union $m K_k$ of `m` cliques of order `k` on `Fin m × Fin k`, defined as
`SimpleGraph.disjointCliques Prod.fst`. -/
def uniformDisjointCliques (m k : ℕ) : SimpleGraph (Fin m × Fin k) :=
  disjointCliques Prod.fst

/-- Definitional expansion of `SimpleGraph.uniformDisjointCliques`. -/
theorem uniformDisjointCliques_def (m k : ℕ) :
    uniformDisjointCliques m k = disjointCliques (Prod.fst : Fin m × Fin k → Fin m) := rfl

/-- Two vertices `(i, a)` and `(j, b)` of `uniformDisjointCliques m k` are adjacent if and only if
`i = j` and `a ≠ b`. -/
@[simp, grind =]
theorem uniformDisjointCliques_adj {m k : ℕ} (x y : Fin m × Fin k) :
    (uniformDisjointCliques m k).Adj x y ↔ x.1 = y.1 ∧ x.2 ≠ y.2 := by
  rw [uniformDisjointCliques_def, disjointCliques_adj]
  exact ⟨fun ⟨hne, h1⟩ ↦ ⟨h1, fun h2 ↦ hne (Prod.ext h1 h2)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h2 (congrArg Prod.snd h), h1⟩⟩

/-- Canonical decidable adjacency instance for `SimpleGraph.uniformDisjointCliques m k`. -/
instance instDecidableRelUniformDisjointCliques (m k : ℕ) :
    DecidableRel (uniformDisjointCliques m k).Adj :=
  inferInstanceAs (DecidableRel (disjointCliques (Prod.fst : Fin m × Fin k → Fin m)).Adj)

private lemma card_filter_fst_eq (m k : ℕ) (i : Fin m) :
    (Finset.univ.filter fun y : Fin m × Fin k ↦ y.1 = i).card = k := by
  let emb : Fin k ↪ Fin m × Fin k :=
    { toFun := fun b ↦ (i, b)
      inj' := fun _ _ h ↦ congrArg Prod.snd h }
  have heq : (Finset.univ.filter fun y : Fin m × Fin k ↦ y.1 = i) = Finset.univ.map emb := by
    ext ⟨j, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun h ↦ ⟨b, Prod.ext h.symm rfl⟩, fun ⟨_, h⟩ ↦ (congrArg Prod.fst h).symm⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Every vertex in `uniformDisjointCliques m k` has degree `k - 1`. -/
theorem degree_uniformDisjointCliques (m k : ℕ) (x : Fin m × Fin k) :
    (uniformDisjointCliques m k).degree x = k - 1 :=
  degree_disjointCliques (card_filter_fst_eq m k x.1)

/-- `uniformDisjointCliques m k` is `(k - 1)`-regular for all `m, k : ℕ`. -/
theorem isRegularOfDegree_uniformDisjointCliques (m k : ℕ) :
    (uniformDisjointCliques m k).IsRegularOfDegree (k - 1) :=
  degree_uniformDisjointCliques m k

/-- Exact handshaking edge count `2 * |E(uniformDisjointCliques m k)| = m * k * (k - 1)`. -/
theorem two_mul_card_edgeFinset_uniformDisjointCliques (m k : ℕ) :
    2 * (uniformDisjointCliques m k).edgeFinset.card = m * k * (k - 1) := by
  have h := two_mul_card_edgeFinset_disjointCliques_of_card_fiber (card_filter_fst_eq m k)
  rw [Fintype.card_fin] at h
  exact h

end UniformDisjointCliques

/-! ### 3. Indexed variable-size disjoint clique unions on `Σ i : ι, Fin (sizes i)` -/

section SigmaDisjointCliques

/-- The disjoint union of complete graphs of orders `sizes i` (`i : ι`) on `Σ i : ι, Fin (sizes i)`,
defined as `SimpleGraph.disjointCliques Sigma.fst`. -/
def sigmaDisjointCliques {ι : Type*} (sizes : ι → ℕ) :
    SimpleGraph (Σ i : ι, Fin (sizes i)) :=
  disjointCliques Sigma.fst

/-- Definitional unfolding of `SimpleGraph.sigmaDisjointCliques`. -/
theorem sigmaDisjointCliques_def {ι : Type*} (sizes : ι → ℕ) :
    sigmaDisjointCliques sizes =
      disjointCliques (Sigma.fst : (Σ i : ι, Fin (sizes i)) → ι) := rfl

/-- Adjacency in `sigmaDisjointCliques sizes` expressed via component equality and vertex
distinctness. -/
theorem sigmaDisjointCliques_adj_iff_fst_eq_and_ne {ι : Type*} (sizes : ι → ℕ)
    {a b : Σ i : ι, Fin (sizes i)} :
    (sigmaDisjointCliques sizes).Adj a b ↔ a.1 = b.1 ∧ a ≠ b := by
  rw [sigmaDisjointCliques_def, disjointCliques_adj, and_comm]

/-- Adjacency in `sigmaDisjointCliques sizes` holds iff `a.1 = b.1` and `a.2.1 ≠ b.2.1`. -/
@[simp, grind =]
theorem sigmaDisjointCliques_adj {ι : Type*} (sizes : ι → ℕ)
    {a b : Σ i : ι, Fin (sizes i)} :
    (sigmaDisjointCliques sizes).Adj a b ↔ a.1 = b.1 ∧ a.2.val ≠ b.2.val := by
  rw [sigmaDisjointCliques_adj_iff_fst_eq_and_ne]
  rcases a with ⟨i, u⟩
  rcases b with ⟨j, v⟩
  refine ⟨fun ⟨hij, hne⟩ ↦ ⟨hij, fun hval ↦ hne ?_⟩, fun ⟨hij, huv⟩ ↦ ⟨hij, fun heq ↦ huv ?_⟩⟩
  · cases hij; congr 1; exact Fin.ext hval
  · cases heq; rfl

/-- Canonical decidable adjacency instance for `SimpleGraph.sigmaDisjointCliques sizes`. -/
instance instDecidableRelSigmaDisjointCliques {ι : Type*} [DecidableEq ι] (sizes : ι → ℕ) :
    DecidableRel (sigmaDisjointCliques sizes).Adj :=
  fun _ _ ↦ decidable_of_iff' _ (sigmaDisjointCliques_adj sizes)

/-- Every vertex `a` in `sigmaDisjointCliques sizes` has degree `sizes a.1 - 1`. -/
theorem degree_sigmaDisjointCliques {ι : Type*} [Fintype ι] [DecidableEq ι] (sizes : ι → ℕ)
    (a : Σ i : ι, Fin (sizes i)) :
    (sigmaDisjointCliques sizes).degree a = sizes a.1 - 1 := by
  have hfib : (Finset.univ.filter fun b : Σ i : ι, Fin (sizes i) ↦ b.1 = a.1).card =
      sizes a.1 := by
    let emb : Fin (sizes a.1) ↪ Σ i : ι, Fin (sizes i) :=
      { toFun := fun u ↦ ⟨a.1, u⟩
        inj' := fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2 }
    have heq : (Finset.univ.filter fun b : Σ i : ι, Fin (sizes i) ↦ b.1 = a.1) =
        Finset.univ.map emb := by
      ext ⟨j, u⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      refine ⟨fun hj ↦ ?_, fun ⟨_, hv⟩ ↦ (congrArg Sigma.fst hv).symm⟩
      subst hj
      exact ⟨u, rfl⟩
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  convert degree_disjointCliques (g := (Sigma.fst : (Σ i : ι, Fin (sizes i)) → ι)) hfib
  rfl

end SigmaDisjointCliques

end SimpleGraph
