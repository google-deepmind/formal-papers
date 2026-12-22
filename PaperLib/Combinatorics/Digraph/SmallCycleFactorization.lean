module

public import PaperLib.Combinatorics.Digraph.CycleFactorization
import PaperLib.Combinatorics.Domination.EdgeDomination
import PaperLib.Combinatorics.EdgeColoring.Factorization

/-!
# Directed $4$-Cycle and $6$-Cycle Factorizations of Complete Digraphs

This module establishes the directed Oberwolfach uniform cycle-factorization theorems for the
small even cycle lengths $m = 4$ and $m = 6$ on bidirected complete digraphs
`((⊤ : SimpleGraph V).toDigraph)`:

1. **`Digraph.hasDirectedCycleFactorization_four_complete`**: for every `k ≥ 2` and every finite
   vertex type `V` of cardinality `4 * k`, the bidirected complete digraph `K_V^*` admits a
   uniform directed `4`-cycle factorization (Bennett–Zhang / Bermond–Faber–Sotteau).
   The proof proceeds by strong induction on `k ≥ 2`: explicit permutation decompositions handle
   the base cases `k = 2` (`K_8^*`) and `k = 3` (`K_{12}^*`), the even step `k = 2 * q` combines
   two disjoint copies of `K_{4q}^*` with the Burgess–Šajna `4`-cycle factorization of
   `K_{4q, 4q}^*`, and the odd step `k = 2 * q - 1` merges `K_{4(q-1)}^*` and `K_{4q}^*` using
   König's regular bipartite `1`-factorization to pair four reserved `4`-cycle factors of
   `K_{4q}^*` with all cross arcs.
2. **`Digraph.hasDirectedCycleFactorization_six_complete`**: for every `k ≥ 2` and every finite
   vertex type `V` of cardinality `6 * k`, the bidirected complete digraph `K_V^*` admits a
   uniform directed `6`-cycle factorization.
   The proof lifts Kotzig's round-robin `1`-factorization of `K_{2k}` to the blow-up
   `K_{2k} \circ \overline{K}_3`: each individual `1`-factor except two lifts via `K_{3,3}^*` to
   three `6`-cycle factors using the Burgess–Šajna decomposition, while the union of the first two
   round-robin `1`-factors forms a Hamiltonian `2k`-cycle whose `3`-vertex blow-up together with
   the fiberwise `K_3^*` triangles admits a universal period-`2` decomposition into eight directed
   `6`-cycle factors.

All results are proved purely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Digraph.hasDirectedCycleFactorization_four_complete`
- `Digraph.hasDirectedCycleFactorization_six_complete`

## References

* Fatih Yetgin, Uğur Odabaşı, Sibel Özkan, *On the Directed Hamilton-Waterloo Problem with Two
  Cycle Sizes*, arXiv:2209.14588 (2022) (source licensed under CC BY 4.0).
-/

namespace Digraph

public section

/-! ### Common private helpers -/

private theorem disjoint_digraph_iff {V : Type*} {D₁ D₂ : Digraph V} :
    Disjoint D₁ D₂ ↔ ∀ u v, D₁.Adj u v → ¬ D₂.Adj u v := by
  rw [disjoint_iff]
  constructor
  · intro h u v h1 h2
    have : (D₁ ⊓ D₂).Adj u v := ⟨h1, h2⟩
    rw [h] at this
    exact this
  · intro h
    ext u v
    exact ⟨fun ⟨h1, h2⟩ ↦ h u v h1 h2, False.elim⟩

private theorem pairwise_disjoint_sum_elim {ι₁ ι₂ V : Type*} {C : ι₁ → Digraph V}
    {D : ι₂ → Digraph V}
    (hC : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hD : Pairwise fun i j ↦ Disjoint (D i) (D j))
    (hCD : ∀ i j, Disjoint (C i) (D j)) :
    Pairwise fun a b : ι₁ ⊕ ι₂ ↦ Disjoint (Sum.elim C D a) (Sum.elim C D b) := by
  rintro (i | i) (j | j) hne
  · exact hC fun h ↦ hne (congrArg Sum.inl h)
  · exact hCD i j
  · exact (hCD j i).symm
  · exact hD fun h ↦ hne (congrArg Sum.inr h)

/-- König's `d`-regular bipartite `1`-factorization: every `d`-regular bipartite relation on
finite types decomposes into `d` pairwise disjoint bijections `U ≃ W`. -/
private theorem exists_equiv_family_of_regular_bipartite {U W : Type*} [Fintype U] [Fintype W]
    {adj : U → W → Prop} [DecidableRel adj] {d : ℕ}
    (hregU : ∀ u : U, (Finset.univ.filter (adj u)).card = d)
    (hregW : ∀ w : W, (Finset.univ.filter fun u ↦ adj u w).card = d) :
    ∃ M : Fin d → (U ≃ W),
      (∀ i u, adj u (M i u)) ∧ (∀ u, Function.Injective (fun i ↦ M i u)) := by
  classical
  induction d generalizing adj with
  | zero =>
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun _ i ↦ Fin.elim0 i⟩
  | succ d ih =>
    obtain ⟨e, he⟩ := SimpleGraph.exists_equiv_of_regular_bipartite (Nat.succ_pos d) hregU hregW
    let adj' : U → W → Prop := fun u w ↦ adj u w ∧ w ≠ e u
    have hregU' : ∀ u : U, (Finset.univ.filter (adj' u)).card = d := by
      intro u
      have hfilt : Finset.univ.filter (adj' u) = (Finset.univ.filter (adj u)).erase (e u) := by
        ext w
        simp [adj', and_comm]
      rw [hfilt, Finset.card_erase_of_mem (by simp [he u]), hregU u, Nat.add_sub_cancel]
    have hregW' : ∀ w : W, (Finset.univ.filter fun u ↦ adj' u w).card = d := by
      intro w
      have hfilt : (Finset.univ.filter fun u ↦ adj' u w) =
          (Finset.univ.filter fun u ↦ adj u w).erase (e.symm w) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, adj', ne_eq]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h1⟩
          intro hu
          exact h2 (by simp [hu])
        · rintro ⟨hu, h1⟩
          refine ⟨h1, ?_⟩
          intro hwe
          exact hu (e.symm_apply_eq.mpr hwe).symm
      have hmem : e.symm w ∈ Finset.univ.filter fun u ↦ adj u w := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simpa using he (e.symm w)
      rw [hfilt, Finset.card_erase_of_mem hmem, hregW w, Nat.add_sub_cancel]
    obtain ⟨M', hM'adj, hM'inj⟩ := ih (adj := adj') hregU' hregW'
    refine ⟨Fin.cons e M', ?_, ?_⟩
    · intro i u
      refine Fin.cases (he u) (fun j ↦ (hM'adj j u).1) i
    · intro u i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · intro _; rfl
      · intro hij
        exact absurd hij.symm (hM'adj j' u).2
      · intro hij
        exact absurd hij (hM'adj i' u).2
      · intro hij
        exact congrArg Fin.succ (hM'inj u hij)

private theorem minimalPeriod_eq_of_iter_eq {α : Type*} {f : α → α} {x : α} {m : ℕ}
    (hm : 0 < m) (hper : (f^[m]) x = x) (hmin : ∀ t, 0 < t → t < m → (f^[t]) x ≠ x) :
    Function.minimalPeriod f x = m := by
  have hp : Function.IsPeriodicPt f m x := hper
  have hle : Function.minimalPeriod f x ≤ m := hp.minimalPeriod_le hm
  have hpos : 0 < Function.minimalPeriod f x := Function.minimalPeriod_pos_of_mem_periodicPts
    (Function.mem_periodicPts.mpr ⟨m, hm, hp⟩)
  by_contra hne
  exact hmin _ hpos (lt_of_le_of_ne hle hne) (Function.isPeriodicPt_minimalPeriod f x)

private theorem minimalPeriod_perm_apply {α : Type*} (e : Equiv.Perm α) (x : α)
    {m : ℕ} (hm : 0 < m) (hper : Function.minimalPeriod e x = m) :
    Function.minimalPeriod e (e x) = m := by
  refine minimalPeriod_eq_of_iter_eq hm ?_ ?_
  · rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    have hp := Function.isPeriodicPt_minimalPeriod e x
    rw [hper] at hp
    exact congrArg e hp
  · intro t ht0 htm heq
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply'] at heq
    have hp : Function.IsPeriodicPt e t x := e.injective heq
    have hle := hp.minimalPeriod_le ht0
    omega

private def topDigraphIsoOfEquiv {V W : Type*} (e : V ≃ W) :
    ((⊤ : SimpleGraph V).toDigraph).Iso ((⊤ : SimpleGraph W).toDigraph) :=
  { toEquiv := e
    map_rel_iff' := by intro a b; simp [SimpleGraph.toDigraph_adj] }

private theorem isArcDecomposition_disjointCopies {ι V κ : Type*} {D : Digraph V}
    {H : κ → Digraph V} (h : D.IsArcDecomposition H) :
    (disjointCopies ι D).IsArcDecomposition (fun k ↦ disjointCopies ι (H k)) := by
  rw [isArcDecomposition_iff]
  refine ⟨?_, ?_⟩
  · intro i j hij
    rw [disjoint_digraph_iff]
    intro u v hu hv
    simp only [disjointCopies_adj] at hu hv
    exact disjoint_digraph_iff.mp (h.pairwise_disjoint hij) _ _ hu.2 hv.2
  · ext u v
    simp only [iSup_adj, disjointCopies_adj]
    exact ⟨fun ⟨k, h1, h2⟩ ↦ ⟨h1, h.adj_iff.mpr ⟨k, h2⟩⟩,
      fun ⟨h1, h2⟩ ↦ let ⟨k, hk⟩ := h.adj_iff.mp h2; ⟨k, h1, hk⟩⟩

private theorem outDegree_top_toDigraph {V : Type*} [Fintype V] (v : V) :
    ((⊤ : SimpleGraph V).toDigraph).outDegree v = Fintype.card V - 1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter]
  have hfilt : (Finset.univ.filter fun w : V ↦ ((⊤ : SimpleGraph V).toDigraph).Adj v w) =
      Finset.univ.erase v := by
    ext w
    simp [SimpleGraph.toDigraph_adj, ne_comm]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

/-! ### Part 1: Directed `4`-cycle factorizations of `K_{4k}^*` -/

private theorem hasDirectedCycleFactorization_four_of_table {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (f : Fin d → Fin n → Fin n)
    (hper : ∀ i v, f i v ≠ v ∧ f i (f i v) ≠ v ∧ f i (f i (f i v)) ≠ v ∧
      f i (f i (f i (f i v))) = v)
    (hcov : ∀ u v, u ≠ v → ∃ i, f i u = v)
    (hdisj : ∀ i j u, f i u = f j u → i = j) :
    ((⊤ : SimpleGraph (Fin n)).toDigraph).HasDirectedCycleFactorization 4 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let σ : Fin d → Equiv.Perm (Fin n) := fun i ↦
    { toFun := f i
      invFun := fun v ↦ f i (f i (f i v))
      left_inv := fun v ↦ (hper i v).2.2.2
      right_inv := fun v ↦ (hper i v).2.2.2 }
  let F : Fin d → Digraph (Fin n) := fun i ↦ ⟨fun u v ↦ v = σ i u⟩
  have hfac : ∀ i, ((⊤ : SimpleGraph (Fin n)).toDigraph).IsDirectedCycleFactor 4 (F i) := by
    intro i
    rw [isDirectedCycleFactor_iff_exists_perm (by omega)]
    refine ⟨σ i, ?_, ?_, rfl⟩
    · rw [isOneFactor_iff]
      intro v
      simp only [SimpleGraph.toDigraph_adj, SimpleGraph.top_adj]
      exact ((hper i v).1).symm
    · intro v
      refine minimalPeriod_eq_of_iter_eq (by omega) ?_ ?_
      · exact (hper i v).2.2.2
      · intro t ht0 ht4
        have ht : t = 1 ∨ t = 2 ∨ t = 3 := by omega
        rcases ht with rfl | rfl | rfl
        · exact (hper i v).1
        · exact (hper i v).2.1
        · exact (hper i v).2.2.1
  have hdecomp : ((⊤ : SimpleGraph (Fin n)).toDigraph).IsArcDecomposition F := by
    rw [isArcDecomposition_iff]
    refine ⟨?_, ?_⟩
    · intro i j hij
      rw [disjoint_digraph_iff]
      intro u v hi hj
      exact hij (hdisj i j u (hi.symm.trans hj))
    · ext u v
      simp only [iSup_adj, SimpleGraph.toDigraph_adj, SimpleGraph.top_adj]
      exact ⟨fun ⟨i, hi⟩ huv ↦ (hper i u).1 (hi.symm.trans huv.symm),
        fun huv ↦ let ⟨i, hi⟩ := hcov u v huv; ⟨i, hi.symm⟩⟩
  exact HasDirectedCycleFactorization.of_isArcDecomposition hdecomp hfac

private def fourTable8 : Fin 7 → Fin 8 → Fin 8
  | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => 4 | ⟨0, _⟩, ⟨2, _⟩ => 0 | ⟨0, _⟩, ⟨3, _⟩ => 5
  | ⟨0, _⟩, ⟨4, _⟩ => 2 | ⟨0, _⟩, ⟨5, _⟩ => 7 | ⟨0, _⟩, ⟨6, _⟩ => 3 | ⟨0, _⟩, ⟨7, _⟩ => 6
  | ⟨1, _⟩, ⟨0, _⟩ => 2 | ⟨1, _⟩, ⟨1, _⟩ => 0 | ⟨1, _⟩, ⟨2, _⟩ => 4 | ⟨1, _⟩, ⟨3, _⟩ => 6
  | ⟨1, _⟩, ⟨4, _⟩ => 1 | ⟨1, _⟩, ⟨5, _⟩ => 3 | ⟨1, _⟩, ⟨6, _⟩ => 7 | ⟨1, _⟩, ⟨7, _⟩ => 5
  | ⟨2, _⟩, ⟨0, _⟩ => 3 | ⟨2, _⟩, ⟨1, _⟩ => 5 | ⟨2, _⟩, ⟨2, _⟩ => 7 | ⟨2, _⟩, ⟨3, _⟩ => 1
  | ⟨2, _⟩, ⟨4, _⟩ => 6 | ⟨2, _⟩, ⟨5, _⟩ => 0 | ⟨2, _⟩, ⟨6, _⟩ => 2 | ⟨2, _⟩, ⟨7, _⟩ => 4
  | ⟨3, _⟩, ⟨0, _⟩ => 4 | ⟨3, _⟩, ⟨1, _⟩ => 2 | ⟨3, _⟩, ⟨2, _⟩ => 6 | ⟨3, _⟩, ⟨3, _⟩ => 0
  | ⟨3, _⟩, ⟨4, _⟩ => 7 | ⟨3, _⟩, ⟨5, _⟩ => 1 | ⟨3, _⟩, ⟨6, _⟩ => 5 | ⟨3, _⟩, ⟨7, _⟩ => 3
  | ⟨4, _⟩, ⟨0, _⟩ => 5 | ⟨4, _⟩, ⟨1, _⟩ => 3 | ⟨4, _⟩, ⟨2, _⟩ => 1 | ⟨4, _⟩, ⟨3, _⟩ => 7
  | ⟨4, _⟩, ⟨4, _⟩ => 0 | ⟨4, _⟩, ⟨5, _⟩ => 6 | ⟨4, _⟩, ⟨6, _⟩ => 4 | ⟨4, _⟩, ⟨7, _⟩ => 2
  | ⟨5, _⟩, ⟨0, _⟩ => 6 | ⟨5, _⟩, ⟨1, _⟩ => 7 | ⟨5, _⟩, ⟨2, _⟩ => 5 | ⟨5, _⟩, ⟨3, _⟩ => 2
  | ⟨5, _⟩, ⟨4, _⟩ => 3 | ⟨5, _⟩, ⟨5, _⟩ => 4 | ⟨5, _⟩, ⟨6, _⟩ => 1 | ⟨5, _⟩, ⟨7, _⟩ => 0
  | ⟨6, _⟩, ⟨0, _⟩ => 7 | ⟨6, _⟩, ⟨1, _⟩ => 6 | ⟨6, _⟩, ⟨2, _⟩ => 3 | ⟨6, _⟩, ⟨3, _⟩ => 4
  | ⟨6, _⟩, ⟨4, _⟩ => 5 | ⟨6, _⟩, ⟨5, _⟩ => 2 | ⟨6, _⟩, ⟨6, _⟩ => 0 | ⟨6, _⟩, ⟨7, _⟩ => 1

private theorem hasDirectedCycleFactorization_four_fin8 :
    ((⊤ : SimpleGraph (Fin 8)).toDigraph).HasDirectedCycleFactorization 4 :=
  hasDirectedCycleFactorization_four_of_table (by omega) (by omega) fourTable8
    (by decide) (by decide) (by decide)

private def fourTable12 : Fin 11 → Fin 12 → Fin 12
  | ⟨0, _⟩, ⟨0, _⟩ => 2 | ⟨0, _⟩, ⟨1, _⟩ => 11 | ⟨0, _⟩, ⟨2, _⟩ => 10 | ⟨0, _⟩, ⟨3, _⟩ => 6
  | ⟨0, _⟩, ⟨4, _⟩ => 1 | ⟨0, _⟩, ⟨5, _⟩ => 3 | ⟨0, _⟩, ⟨6, _⟩ => 8 | ⟨0, _⟩, ⟨7, _⟩ => 4
  | ⟨0, _⟩, ⟨8, _⟩ => 5 | ⟨0, _⟩, ⟨9, _⟩ => 0 | ⟨0, _⟩, ⟨10, _⟩ => 9 | ⟨0, _⟩, ⟨11, _⟩ => 7
  | ⟨1, _⟩, ⟨0, _⟩ => 5 | ⟨1, _⟩, ⟨1, _⟩ => 8 | ⟨1, _⟩, ⟨2, _⟩ => 1 | ⟨1, _⟩, ⟨3, _⟩ => 4
  | ⟨1, _⟩, ⟨4, _⟩ => 11 | ⟨1, _⟩, ⟨5, _⟩ => 9 | ⟨1, _⟩, ⟨6, _⟩ => 2 | ⟨1, _⟩, ⟨7, _⟩ => 0
  | ⟨1, _⟩, ⟨8, _⟩ => 6 | ⟨1, _⟩, ⟨9, _⟩ => 7 | ⟨1, _⟩, ⟨10, _⟩ => 3 | ⟨1, _⟩, ⟨11, _⟩ => 10
  | ⟨2, _⟩, ⟨0, _⟩ => 7 | ⟨2, _⟩, ⟨1, _⟩ => 6 | ⟨2, _⟩, ⟨2, _⟩ => 3 | ⟨2, _⟩, ⟨3, _⟩ => 8
  | ⟨2, _⟩, ⟨4, _⟩ => 9 | ⟨2, _⟩, ⟨5, _⟩ => 10 | ⟨2, _⟩, ⟨6, _⟩ => 0 | ⟨2, _⟩, ⟨7, _⟩ => 1
  | ⟨2, _⟩, ⟨8, _⟩ => 11 | ⟨2, _⟩, ⟨9, _⟩ => 5 | ⟨2, _⟩, ⟨10, _⟩ => 4 | ⟨2, _⟩, ⟨11, _⟩ => 2
  | ⟨3, _⟩, ⟨0, _⟩ => 9 | ⟨3, _⟩, ⟨1, _⟩ => 5 | ⟨3, _⟩, ⟨2, _⟩ => 0 | ⟨3, _⟩, ⟨3, _⟩ => 11
  | ⟨3, _⟩, ⟨4, _⟩ => 2 | ⟨3, _⟩, ⟨5, _⟩ => 8 | ⟨3, _⟩, ⟨6, _⟩ => 7 | ⟨3, _⟩, ⟨7, _⟩ => 3
  | ⟨3, _⟩, ⟨8, _⟩ => 10 | ⟨3, _⟩, ⟨9, _⟩ => 4 | ⟨3, _⟩, ⟨10, _⟩ => 1 | ⟨3, _⟩, ⟨11, _⟩ => 6
  | ⟨4, _⟩, ⟨0, _⟩ => 3 | ⟨4, _⟩, ⟨1, _⟩ => 0 | ⟨4, _⟩, ⟨2, _⟩ => 7 | ⟨4, _⟩, ⟨3, _⟩ => 9
  | ⟨4, _⟩, ⟨4, _⟩ => 6 | ⟨4, _⟩, ⟨5, _⟩ => 2 | ⟨4, _⟩, ⟨6, _⟩ => 10 | ⟨4, _⟩, ⟨7, _⟩ => 11
  | ⟨4, _⟩, ⟨8, _⟩ => 4 | ⟨4, _⟩, ⟨9, _⟩ => 1 | ⟨4, _⟩, ⟨10, _⟩ => 8 | ⟨4, _⟩, ⟨11, _⟩ => 5
  | ⟨5, _⟩, ⟨0, _⟩ => 1 | ⟨5, _⟩, ⟨1, _⟩ => 7 | ⟨5, _⟩, ⟨2, _⟩ => 11 | ⟨5, _⟩, ⟨3, _⟩ => 5
  | ⟨5, _⟩, ⟨4, _⟩ => 3 | ⟨5, _⟩, ⟨5, _⟩ => 6 | ⟨5, _⟩, ⟨6, _⟩ => 4 | ⟨5, _⟩, ⟨7, _⟩ => 8
  | ⟨5, _⟩, ⟨8, _⟩ => 0 | ⟨5, _⟩, ⟨9, _⟩ => 10 | ⟨5, _⟩, ⟨10, _⟩ => 2 | ⟨5, _⟩, ⟨11, _⟩ => 9
  | ⟨6, _⟩, ⟨0, _⟩ => 4 | ⟨6, _⟩, ⟨1, _⟩ => 9 | ⟨6, _⟩, ⟨2, _⟩ => 5 | ⟨6, _⟩, ⟨3, _⟩ => 1
  | ⟨6, _⟩, ⟨4, _⟩ => 7 | ⟨6, _⟩, ⟨5, _⟩ => 11 | ⟨6, _⟩, ⟨6, _⟩ => 3 | ⟨6, _⟩, ⟨7, _⟩ => 10
  | ⟨6, _⟩, ⟨8, _⟩ => 2 | ⟨6, _⟩, ⟨9, _⟩ => 6 | ⟨6, _⟩, ⟨10, _⟩ => 0 | ⟨6, _⟩, ⟨11, _⟩ => 8
  | ⟨7, _⟩, ⟨0, _⟩ => 6 | ⟨7, _⟩, ⟨1, _⟩ => 10 | ⟨7, _⟩, ⟨2, _⟩ => 4 | ⟨7, _⟩, ⟨3, _⟩ => 2
  | ⟨7, _⟩, ⟨4, _⟩ => 8 | ⟨7, _⟩, ⟨5, _⟩ => 1 | ⟨7, _⟩, ⟨6, _⟩ => 9 | ⟨7, _⟩, ⟨7, _⟩ => 5
  | ⟨7, _⟩, ⟨8, _⟩ => 3 | ⟨7, _⟩, ⟨9, _⟩ => 11 | ⟨7, _⟩, ⟨10, _⟩ => 7 | ⟨7, _⟩, ⟨11, _⟩ => 0
  | ⟨8, _⟩, ⟨0, _⟩ => 8 | ⟨8, _⟩, ⟨1, _⟩ => 4 | ⟨8, _⟩, ⟨2, _⟩ => 6 | ⟨8, _⟩, ⟨3, _⟩ => 0
  | ⟨8, _⟩, ⟨4, _⟩ => 10 | ⟨8, _⟩, ⟨5, _⟩ => 7 | ⟨8, _⟩, ⟨6, _⟩ => 5 | ⟨8, _⟩, ⟨7, _⟩ => 2
  | ⟨8, _⟩, ⟨8, _⟩ => 9 | ⟨8, _⟩, ⟨9, _⟩ => 3 | ⟨8, _⟩, ⟨10, _⟩ => 11 | ⟨8, _⟩, ⟨11, _⟩ => 1
  | ⟨9, _⟩, ⟨0, _⟩ => 10 | ⟨9, _⟩, ⟨1, _⟩ => 2 | ⟨9, _⟩, ⟨2, _⟩ => 9 | ⟨9, _⟩, ⟨3, _⟩ => 7
  | ⟨9, _⟩, ⟨4, _⟩ => 0 | ⟨9, _⟩, ⟨5, _⟩ => 4 | ⟨9, _⟩, ⟨6, _⟩ => 11 | ⟨9, _⟩, ⟨7, _⟩ => 6
  | ⟨9, _⟩, ⟨8, _⟩ => 1 | ⟨9, _⟩, ⟨9, _⟩ => 8 | ⟨9, _⟩, ⟨10, _⟩ => 5 | ⟨9, _⟩, ⟨11, _⟩ => 3
  | ⟨10, _⟩, ⟨0, _⟩ => 11 | ⟨10, _⟩, ⟨1, _⟩ => 3 | ⟨10, _⟩, ⟨2, _⟩ => 8 | ⟨10, _⟩, ⟨3, _⟩ => 10
  | ⟨10, _⟩, ⟨4, _⟩ => 5 | ⟨10, _⟩, ⟨5, _⟩ => 0 | ⟨10, _⟩, ⟨6, _⟩ => 1 | ⟨10, _⟩, ⟨7, _⟩ => 9
  | ⟨10, _⟩, ⟨8, _⟩ => 7 | ⟨10, _⟩, ⟨9, _⟩ => 2 | ⟨10, _⟩, ⟨10, _⟩ => 6 | ⟨10, _⟩, ⟨11, _⟩ => 4

private theorem hasDirectedCycleFactorization_four_fin12 :
    ((⊤ : SimpleGraph (Fin 12)).toDigraph).HasDirectedCycleFactorization 4 :=
  hasDirectedCycleFactorization_four_of_table (by omega) (by omega) fourTable12
    (by decide) (by decide) (by decide)

private theorem hasDirectedCycleFactorization_four_even_step {q : ℕ} (hq : 2 ≤ q)
    (ih : ((⊤ : SimpleGraph (Fin (4 * q))).toDigraph).HasDirectedCycleFactorization 4) :
    ((⊤ : SimpleGraph (Fin 2 × Fin (4 * q))).toDigraph).HasDirectedCycleFactorization 4 := by
  have : Nonempty (Fin (4 * q)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨r, F₁, hr, hF₁decomp, hF₁fac⟩ :=
    (hasDirectedCycleFactorization_iff.mp ih).2.exists_isArcDecomposition
  have hcopy_decomp :
      (disjointCopies (Fin 2) ((⊤ : SimpleGraph (Fin (4 * q))).toDigraph)).IsArcDecomposition
        (fun i ↦ disjointCopies (Fin 2) (F₁ i)) :=
    isArcDecomposition_disjointCopies hF₁decomp
  have hcopy_fac : ∀ i,
      (disjointCopies (Fin 2) ((⊤ : SimpleGraph (Fin (4 * q))).toDigraph)).IsDirectedCycleFactor
        4 (disjointCopies (Fin 2) (F₁ i)) := fun i ↦
    isDirectedCycleFactor_iff.mpr ⟨by omega, (hF₁fac i).disjointCopies (Fin 2)⟩
  have hmul : 4 * (2 * q) / 2 = 4 * q := by omega
  obtain ⟨F₂', hF₂'decomp, hF₂'fac⟩ :=
    burgess_sajna_completeEquipartite_two_decomposition (m := 4) (x := 2 * q)
      (by omega) ⟨2, rfl⟩ (by omega)
  have hF₂ : ∃ F₂ : Fin (4 * q) → Digraph (Fin 2 × Fin (4 * q)),
      (((⊤ : SimpleGraph (Fin 2)).toDigraph).lexProd (⊥ : Digraph (Fin (4 * q)))).IsArcDecomposition
        F₂ ∧
      ∀ i, (((⊤ : SimpleGraph (Fin 2)).toDigraph).lexProd
        (⊥ : Digraph (Fin (4 * q)))).IsDirectedCycleFactor 4 (F₂ i) := by
    rw [top_toDigraph_lexProd_bot_eq_completeEquipartite 2 (4 * q), ← hmul]
    exact ⟨F₂', hF₂'decomp, hF₂'fac⟩
  obtain ⟨F₂, hF₂decomp, hF₂fac⟩ := hF₂
  let Hbase : Bool → Digraph (Fin 2 × Fin (4 * q)) :=
    Bool.rec (disjointCopies (Fin 2) ((⊤ : SimpleGraph (Fin (4 * q))).toDigraph))
      (((⊤ : SimpleGraph (Fin 2)).toDigraph).lexProd (⊥ : Digraph (Fin (4 * q))))
  have hbase : ((⊤ : SimpleGraph (Fin 2 × Fin (4 * q))).toDigraph).IsArcDecomposition Hbase :=
    isArcDecomposition_complete_prod (Fin 2) (Fin (4 * q))
  let κ : Bool → Type := fun b ↦ match b with | false => Fin r | true => Fin (4 * q)
  let G : ∀ b : Bool, κ b → Digraph (Fin 2 × Fin (4 * q)) := fun b ↦
    match b with
    | false => fun i ↦ disjointCopies (Fin 2) (F₁ i)
    | true => F₂
  have hGdecomp : ∀ b : Bool, (Hbase b).IsArcDecomposition (G b) := by
    rintro (_ | _)
    · exact hcopy_decomp
    · exact hF₂decomp
  have hsigma := hbase.sigma hGdecomp
  have : Nonempty (Σ b : Bool, κ b) := ⟨⟨false, ⟨0, hr⟩⟩⟩
  refine HasDirectedCycleFactorization.of_isArcDecomposition hsigma ?_
  rintro ⟨_ | _, i⟩
  · exact (hcopy_fac i).mono (hbase.le false)
  · exact (hF₂fac i).mono (hbase.le true)

private theorem exists_four_cycle_partition {q : ℕ} (hq : 1 ≤ q)
    {G : Digraph (Fin (4 * q))}
    (hG : ((⊤ : SimpleGraph (Fin (4 * q))).toDigraph).IsDirectedCycleFactor 4 G) :
    ∃ (τ : Equiv.Perm (Fin (4 * q))) (U : Fin q → Finset (Fin (4 * q))),
      (∀ v, Function.minimalPeriod τ v = 4) ∧
      G = ⟨fun u v ↦ v = τ u⟩ ∧
      (∀ j, (U j).card = 4) ∧
      (∀ v, ∃! j, v ∈ U j) ∧
      (∀ j v, v ∈ U j → τ v ∈ U j) := by
  classical
  have : Nonempty (Fin (4 * q)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨τ, _, hper, hGeq⟩ := (isDirectedCycleFactor_iff_exists_perm (by omega)).mp hG
  obtain ⟨_, P, _, hPdisj, hPcov, hPadj, hPiso⟩ := isHFactor_iff.mp hG.isHFactor
  have hcardS : ∀ S : P, Fintype.card S.val = 4 := by
    intro S
    obtain ⟨e⟩ := hPiso S.val S.property
    simpa using Fintype.card_congr e.toEquiv
  have hsumEquiv : (Σ S : P, S.val) ≃ Fin (4 * q) := by
    refine Equiv.ofBijective (fun p ↦ p.2.val) ⟨?_, ?_⟩
    · rintro ⟨⟨S₁, hS₁⟩, ⟨x, hx₁⟩⟩ ⟨⟨S₂, hS₂⟩, ⟨y, hy₂⟩⟩ hxy
      dsimp only at hxy
      subst hxy
      have hSeq : S₁ = S₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (hPdisj hS₁ hS₂ hne) hx₁ hy₂
      subst hSeq
      rfl
    · intro v
      have hv : v ∈ ⋃₀ P := by rw [hPcov]; trivial
      obtain ⟨S, hSP, hvS⟩ := Set.mem_sUnion.mp hv
      exact ⟨⟨⟨S, hSP⟩, ⟨v, hvS⟩⟩, rfl⟩
  have hcardP : Fintype.card P = q := by
    have h1 := Fintype.card_congr hsumEquiv
    rw [Fintype.card_sigma, Fintype.card_fin] at h1
    have h2 : ∑ S : P, Fintype.card S.val = Fintype.card P * 4 := by simp [hcardS]
    omega
  let eP : Fin q ≃ P := (Fintype.equivFinOfCardEq hcardP).symm
  let U : Fin q → Finset (Fin (4 * q)) := fun j ↦ (eP j).val.toFinset
  refine ⟨τ, U, hper, hGeq, ?_, ?_, ?_⟩
  · intro j
    rw [Set.toFinset_card]
    exact hcardS (eP j)
  · intro v
    have hv : v ∈ ⋃₀ P := by rw [hPcov]; trivial
    obtain ⟨S, hSP, hvS⟩ := Set.mem_sUnion.mp hv
    refine ⟨eP.symm ⟨S, hSP⟩, ?_, ?_⟩
    · simp [U, hvS]
    · intro j hj
      rw [Set.mem_toFinset] at hj
      have hSeq : (eP j).val = S := by
        by_contra hne
        exact Set.disjoint_left.mp (hPdisj (eP j).property hSP hne) hj hvS
      exact eP.injective (by simpa using Subtype.ext hSeq)
  · intro j v hv
    rw [Set.mem_toFinset] at hv ⊢
    obtain ⟨S, hSP, hvS, hτS⟩ := hPadj (by rw [hGeq] : G.Adj v (τ v))
    have hSeq : S = (eP j).val := by
      by_contra hne
      exact Set.disjoint_left.mp (hPdisj hSP (eP j).property hne) hvS hv
    rwa [← hSeq]

private theorem isDirectedCycleFactor_sumCongr {H B : Type*} [Nonempty B]
    {α : Equiv.Perm H} {β : Equiv.Perm B}
    (hα : ∀ h, Function.minimalPeriod α h = 4) (hβ : ∀ b, Function.minimalPeriod β b = 4) :
    ((⊤ : SimpleGraph (H ⊕ B)).toDigraph).IsDirectedCycleFactor 4
      ⟨fun x y ↦ y = Equiv.sumCongr α β x⟩ := by
  let γ : Equiv.Perm (H ⊕ B) := Equiv.sumCongr α β
  have hγper : ∀ x, Function.minimalPeriod γ x = 4 := by
    rintro (h | b)
    · have hiter : ∀ k, (γ^[k]) (Sum.inl h) = Sum.inl ((α^[k]) h) := by
        intro k; induction k with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihk]; rfl
      refine minimalPeriod_eq_of_iter_eq (by omega) ?_ ?_
      · rw [hiter 4]
        have hp := Function.isPeriodicPt_minimalPeriod α h
        rw [hα h] at hp
        exact congrArg Sum.inl hp
      · intro k hk0 hk4 heq
        rw [hiter k, Sum.inl.injEq] at heq
        have hle := Function.IsPeriodicPt.minimalPeriod_le hk0 heq
        rw [hα h] at hle
        omega
    · have hiter : ∀ k, (γ^[k]) (Sum.inr b) = Sum.inr ((β^[k]) b) := by
        intro k; induction k with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihk]; rfl
      refine minimalPeriod_eq_of_iter_eq (by omega) ?_ ?_
      · rw [hiter 4]
        have hp := Function.isPeriodicPt_minimalPeriod β b
        rw [hβ b] at hp
        exact congrArg Sum.inr hp
      · intro k hk0 hk4 heq
        rw [hiter k, Sum.inr.injEq] at heq
        have hle := Function.IsPeriodicPt.minimalPeriod_le hk0 heq
        rw [hβ b] at hle
        omega
  rw [isDirectedCycleFactor_iff_exists_perm (by omega)]
  refine ⟨γ, ?_, hγper, rfl⟩
  rw [isOneFactor_iff]
  intro x
  simp only [SimpleGraph.toDigraph_adj, SimpleGraph.top_adj]
  intro hfix
  have h1 := Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix.symm
  rw [hγper x] at h1
  omega

private theorem hasDirectedCycleFactorization_four_odd_step {q : ℕ} (hq : 3 ≤ q)
    (ihH : ((⊤ : SimpleGraph (Fin (2 * (q - 1)) × Fin 2)).toDigraph).HasDirectedCycleFactorization
      4)
    (ihB : ((⊤ : SimpleGraph (Fin (4 * q))).toDigraph).HasDirectedCycleFactorization 4) :
    ((⊤ : SimpleGraph
      ((Fin (2 * (q - 1)) × Fin 2) ⊕ Fin (4 * q))).toDigraph).HasDirectedCycleFactorization 4 := by
  classical
  let H := Fin (2 * (q - 1)) × Fin 2
  let B := Fin (4 * q)
  have : Nonempty H := ⟨(⟨0, by omega⟩, 0)⟩
  have : Nonempty B := ⟨⟨0, by omega⟩⟩
  have hcardH : Fintype.card H = 4 * (q - 1) := by simp [H]; omega
  have hdegH : ∀ v : H, ((⊤ : SimpleGraph H).toDigraph).outDegree v = 4 * q - 5 := by
    intro v; rw [outDegree_top_toDigraph, hcardH]; omega
  have hdegB : ∀ v : B, ((⊤ : SimpleGraph B).toDigraph).outDegree v = 4 * q - 1 := by
    intro v; rw [outDegree_top_toDigraph, Fintype.card_fin]
  obtain ⟨_, A, hAdecomp, hAfac⟩ := ihH.exists_fin_of_outDegree hdegH
  obtain ⟨_, Bf, hBfdecomp, hBffac⟩ := ihB.exists_fin_of_outDegree hdegB
  let Bf₁ : Fin (4 * q - 5) → Digraph B := fun i ↦ Bf ⟨i.val, by omega⟩
  let G : Fin 4 → Digraph B := fun a ↦ Bf ⟨4 * q - 5 + a.val, by omega⟩
  have hpart : ∀ a : Fin 4, ∃ (τ : Equiv.Perm B) (U : Fin q → Finset B),
      (∀ v, Function.minimalPeriod τ v = 4) ∧
      G a = ⟨fun u v ↦ v = τ u⟩ ∧
      (∀ j, (U j).card = 4) ∧ (∀ v, ∃! j, v ∈ U j) ∧ (∀ j v, v ∈ U j → τ v ∈ U j) :=
    fun a ↦ exists_four_cycle_partition (by omega) (hBffac ⟨4 * q - 5 + a.val, by omega⟩)
  choose τ U hτper hGeq hUcard hUuniq hUinv using hpart
  have hτinv_mem : ∀ a j v, v ∈ U a j → (τ a).symm v ∈ U a j := by
    intro a j v hv
    have h4 := Function.isPeriodicPt_minimalPeriod (τ a) v
    rw [hτper a v] at h4
    have hsymm : (τ a).symm v = ((τ a)^[3]) v := by
      apply (τ a).injective
      rw [(τ a).apply_symm_apply]
      exact h4.symm
    rw [hsymm]
    exact hUinv a j _ (hUinv a j _ (hUinv a j _ hv))
  let T := Fin 4 × Fin q
  let adj : T → B → Prop := fun t v ↦ v ∉ U t.1 t.2
  have hregT : ∀ t : T, (Finset.univ.filter (adj t)).card = 4 * (q - 1) := by
    intro t
    have hfilt : Finset.univ.filter (adj t) = Finset.univ \ U t.1 t.2 := by
      ext v; simp [adj]
    rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hUcard t.1 t.2]
    omega
  have hregB : ∀ v : B, (Finset.univ.filter fun t : T ↦ adj t v).card = 4 * (q - 1) := by
    intro v
    have hsum : (Finset.univ.filter fun t : T ↦ adj t v).card =
        ∑ a : Fin 4, (Finset.univ.filter fun j : Fin q ↦ v ∉ U a j).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.card_filter]
    rw [hsum]
    have hterm : ∀ a : Fin 4, (Finset.univ.filter fun j : Fin q ↦ v ∉ U a j).card = q - 1 := by
      intro a
      obtain ⟨j₀, hj₀, hj₀u⟩ := hUuniq a v
      have hfilt : (Finset.univ.filter fun j : Fin q ↦ v ∉ U a j) = Finset.univ.erase j₀ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, ne_eq]
        exact ⟨fun hnot hEq ↦ hnot (hEq ▸ hj₀), fun hne hj ↦ hne (hj₀u j hj)⟩
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
    simp [hterm]
  obtain ⟨M₀, hM₀adj, hM₀inj⟩ := exists_equiv_family_of_regular_bipartite hregT hregB
  let eH : H ≃ Fin (4 * (q - 1)) := Fintype.equivFinOfCardEq hcardH
  let M : H → (T ≃ B) := fun h ↦ M₀ (eH h)
  have hMadj : ∀ h t, M h t ∉ U t.1 t.2 := fun h t ↦ hM₀adj (eH h) t
  have hMinj : ∀ t, Function.Injective (fun h : H ↦ M h t) :=
    fun t h₁ h₂ heq ↦ eH.injective (hM₀inj t heq)
  let eM : ∀ t : T, H ≃ {v : B // v ∉ U t.1 t.2} := fun t ↦
    Equiv.ofBijective (fun h ↦ ⟨M h t, hMadj h t⟩) (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun h₁ h₂ heq ↦ hMinj t (congrArg Subtype.val heq), ?_⟩
      rw [hcardH, Fintype.card_subtype]
      exact (hregT t).symm)
  let flipH : H → H := fun h ↦ (h.1, h.2 + 1)
  have hflipH_inv : ∀ h, flipH (flipH h) = h := by
    rintro ⟨r, b⟩; fin_cases b <;> rfl
  have hflipH_ne : ∀ h, flipH h ≠ h := by
    rintro ⟨r, b⟩ h
    have hb : b + 1 = b := congrArg Prod.snd h
    fin_cases b <;> cases hb
  let σ : T → Equiv.Perm (H ⊕ B) := fun t ↦
    { toFun := fun x ↦ match x with
        | Sum.inl h => Sum.inr (M h t)
        | Sum.inr v => if hv : v ∈ U t.1 t.2 then Sum.inr (τ t.1 v)
            else Sum.inl (flipH ((eM t).symm ⟨v, hv⟩))
      invFun := fun x ↦ match x with
        | Sum.inl h => Sum.inr (M (flipH h) t)
        | Sum.inr v => if hv : v ∈ U t.1 t.2 then Sum.inr ((τ t.1).symm v)
            else Sum.inl ((eM t).symm ⟨v, hv⟩)
      left_inv := by
        rintro (h | v)
        · simp only [hMadj h t, ↓reduceDIte]
          exact congrArg Sum.inl ((eM t).symm_apply_apply h)
        · by_cases hv : v ∈ U t.1 t.2
          · simp [hv, hUinv t.1 t.2 v hv]
          · simp only [hv, ↓reduceDIte, hflipH_inv]
            exact congrArg Sum.inr (congrArg Subtype.val ((eM t).apply_symm_apply ⟨v, hv⟩))
      right_inv := by
        rintro (h | v)
        · simp only [hMadj (flipH h) t, ↓reduceDIte]
          have hs : (eM t).symm ⟨M (flipH h) t, hMadj (flipH h) t⟩ = flipH h :=
            (eM t).symm_apply_apply (flipH h)
          rw [hs, hflipH_inv]
        · by_cases hv : v ∈ U t.1 t.2
          · simp [hv, hτinv_mem t.1 t.2 v hv]
          · simp only [hv, ↓reduceDIte]
            exact congrArg Sum.inr (congrArg Subtype.val ((eM t).apply_symm_apply ⟨v, hv⟩)) }
  have hσ_inl : ∀ t h, σ t (Sum.inl h) = Sum.inr (M h t) := fun _ _ ↦ rfl
  have hσ_inr_mem : ∀ t v, v ∈ U t.1 t.2 → σ t (Sum.inr v) = Sum.inr (τ t.1 v) := by
    intro t v hv
    change (if hv : v ∈ U t.1 t.2 then Sum.inr (τ t.1 v)
      else Sum.inl (flipH ((eM t).symm ⟨v, hv⟩))) = Sum.inr (τ t.1 v)
    simp [hv]
  have hσ_inr_notMem : ∀ t v (hv : v ∉ U t.1 t.2),
      σ t (Sum.inr v) = Sum.inl (flipH ((eM t).symm ⟨v, hv⟩)) := by
    intro t v hv
    change (if hv : v ∈ U t.1 t.2 then Sum.inr (τ t.1 v)
      else Sum.inl (flipH ((eM t).symm ⟨v, hv⟩))) = Sum.inl (flipH ((eM t).symm ⟨v, hv⟩))
    simp [hv]
  have hσ_per : ∀ t x, Function.minimalPeriod (σ t) x = 4 := by
    intro t x
    have hinl_per : ∀ h, Function.minimalPeriod (σ t) (Sum.inl h) = 4 := by
      intro h
      have h1 : σ t (Sum.inl h) = Sum.inr (M h t) := hσ_inl t h
      have h2 : σ t (Sum.inr (M h t)) = Sum.inl (flipH h) := by
        rw [hσ_inr_notMem t (M h t) (hMadj h t)]
        exact congrArg (fun z ↦ Sum.inl (flipH z)) ((eM t).symm_apply_apply h)
      have h3 : σ t (Sum.inl (flipH h)) = Sum.inr (M (flipH h) t) := hσ_inl t (flipH h)
      have h4 : σ t (Sum.inr (M (flipH h) t)) = Sum.inl h := by
        rw [hσ_inr_notMem t (M (flipH h) t) (hMadj (flipH h) t)]
        have hs : (eM t).symm ⟨M (flipH h) t, hMadj (flipH h) t⟩ = flipH h :=
          (eM t).symm_apply_apply (flipH h)
        rw [hs, hflipH_inv]
      refine minimalPeriod_eq_of_iter_eq (by omega) ?_ ?_
      · simp [Function.iterate_succ_apply', h1, h2, h3, h4]
      · intro k hk0 hk4
        have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hk with rfl | rfl | rfl
        · simp [h1]
        · simp [Function.iterate_succ_apply', h1, h2, hflipH_ne h]
        · simp [Function.iterate_succ_apply', h1, h2, h3]
    cases x with
    | inl h => exact hinl_per h
    | inr v =>
      by_cases hv : v ∈ U t.1 t.2
      · have hiter : ∀ k, ((σ t)^[k]) (Sum.inr v) = Sum.inr (((τ t.1)^[k]) v) ∧
            ((τ t.1)^[k]) v ∈ U t.1 t.2 := by
          intro k; induction k with
          | zero => exact ⟨rfl, hv⟩
          | succ k ihk =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihk.1,
              hσ_inr_mem t _ ihk.2]
            exact ⟨rfl, hUinv t.1 t.2 _ ihk.2⟩
        refine minimalPeriod_eq_of_iter_eq (by omega) ?_ ?_
        · rw [(hiter 4).1]
          have hp := Function.isPeriodicPt_minimalPeriod (τ t.1) v
          rw [hτper t.1 v] at hp
          exact congrArg Sum.inr hp
        · intro k hk0 hk4 heq
          rw [(hiter k).1, Sum.inr.injEq] at heq
          have hle := Function.IsPeriodicPt.minimalPeriod_le hk0 heq
          rw [hτper t.1 v] at hle
          omega
      · let h := (eM t).symm ⟨v, hv⟩
        have hv_eq : Sum.inr v = σ t (Sum.inl h) := by
          rw [hσ_inl]
          exact congrArg Sum.inr (congrArg Subtype.val ((eM t).apply_symm_apply ⟨v, hv⟩)).symm
        rw [hv_eq]
        exact minimalPeriod_perm_apply (σ t) (Sum.inl h) (by omega) (hinl_per h)
  let D : T → Digraph (H ⊕ B) := fun t ↦ ⟨fun x y ↦ y = σ t x⟩
  have hDfac : ∀ t : T, ((⊤ : SimpleGraph (H ⊕ B)).toDigraph).IsDirectedCycleFactor 4 (D t) := by
    intro t
    rw [isDirectedCycleFactor_iff_exists_perm (by omega)]
    refine ⟨σ t, ?_, hσ_per t, rfl⟩
    rw [isOneFactor_iff]
    intro x
    simp only [SimpleGraph.toDigraph_adj, SimpleGraph.top_adj]
    intro hfix
    have h1 := Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix.symm
    rw [hσ_per t x] at h1
    omega
  have hAperm : ∀ i : Fin (4 * q - 5), ∃ α : Equiv.Perm H,
      (∀ h, Function.minimalPeriod α h = 4) ∧ A i = ⟨fun u v ↦ v = α u⟩ := fun i ↦ by
    obtain ⟨α, _, hper, heq⟩ := (isDirectedCycleFactor_iff_exists_perm (by omega)).mp (hAfac i)
    exact ⟨α, hper, heq⟩
  have hBf₁perm : ∀ i : Fin (4 * q - 5), ∃ β : Equiv.Perm B,
      (∀ v, Function.minimalPeriod β v = 4) ∧ Bf₁ i = ⟨fun u v ↦ v = β u⟩ := fun i ↦ by
    obtain ⟨β, _, hper, heq⟩ :=
      (isDirectedCycleFactor_iff_exists_perm (by omega)).mp (hBffac ⟨i.val, by omega⟩)
    exact ⟨β, hper, heq⟩
  choose α hαper hAeq using hAperm
  choose β hβper hBf₁eq using hBf₁perm
  let C : Fin (4 * q - 5) → Digraph (H ⊕ B) := fun i ↦ ⟨fun x y ↦ y = Equiv.sumCongr (α i) (β i) x⟩
  have hCfac : ∀ i, ((⊤ : SimpleGraph (H ⊕ B)).toDigraph).IsDirectedCycleFactor 4 (C i) :=
    fun i ↦ isDirectedCycleFactor_sumCongr (hαper i) (hβper i)
  let F : Fin (4 * q - 5) ⊕ T → Digraph (H ⊕ B) := Sum.elim C D
  have hFfac : ∀ idx, ((⊤ : SimpleGraph (H ⊕ B)).toDigraph).IsDirectedCycleFactor 4 (F idx) :=
    Sum.rec hCfac hDfac
  have hFdecomp : ((⊤ : SimpleGraph (H ⊕ B)).toDigraph).IsArcDecomposition F := by
    rw [isArcDecomposition_iff]
    refine ⟨pairwise_disjoint_sum_elim ?_ ?_ ?_, ?_⟩
    · intro i j hij
      rw [disjoint_digraph_iff]
      rintro (h | v) (h' | v') h1 h2
      · have hi : (A i).Adj h h' := by rw [hAeq i]; exact Sum.inl.inj h1
        have hj : (A j).Adj h h' := by rw [hAeq j]; exact Sum.inl.inj h2
        exact hij (hAdecomp.adj_unique hi hj)
      · cases h1
      · cases h1
      · have hi : (Bf ⟨i.val, by omega⟩).Adj v v' := by
          change (Bf₁ i).Adj v v'; rw [hBf₁eq i]; exact Sum.inr.inj h1
        have hj : (Bf ⟨j.val, by omega⟩).Adj v v' := by
          change (Bf₁ j).Adj v v'; rw [hBf₁eq j]; exact Sum.inr.inj h2
        have hval := congrArg Fin.val (hBfdecomp.adj_unique hi hj)
        exact hij (Fin.ext hval)
    · intro t t' htt'
      rw [disjoint_digraph_iff]
      rintro (h | v) y h1 h2
      · change y = σ t (Sum.inl h) at h1; change y = σ t' (Sum.inl h) at h2
        rw [hσ_inl] at h1 h2
        exact htt' ((M h).injective (Sum.inr.inj (h1.symm.trans h2)))
      · cases y with
        | inl h =>
          change Sum.inl h = σ t (Sum.inr v) at h1; change Sum.inl h = σ t' (Sum.inr v) at h2
          have hv1 : v ∉ U t.1 t.2 := fun hm ↦ by rw [hσ_inr_mem t v hm] at h1; cases h1
          have hv2 : v ∉ U t'.1 t'.2 := fun hm ↦ by rw [hσ_inr_mem t' v hm] at h2; cases h2
          rw [hσ_inr_notMem t v hv1] at h1; rw [hσ_inr_notMem t' v hv2] at h2
          have heq1 : (eM t).symm ⟨v, hv1⟩ = flipH h := by
            simpa [hflipH_inv] using (congrArg flipH (Sum.inl.inj h1)).symm
          have heq2 : (eM t').symm ⟨v, hv2⟩ = flipH h := by
            simpa [hflipH_inv] using (congrArg flipH (Sum.inl.inj h2)).symm
          have hv1' : M (flipH h) t = v := by
            rw [← heq1]; exact congrArg Subtype.val ((eM t).apply_symm_apply ⟨v, hv1⟩)
          have hv2' : M (flipH h) t' = v := by
            rw [← heq2]; exact congrArg Subtype.val ((eM t').apply_symm_apply ⟨v, hv2⟩)
          exact htt' ((M (flipH h)).injective (hv1'.trans hv2'.symm))
        | inr v' =>
          change Sum.inr v' = σ t (Sum.inr v) at h1; change Sum.inr v' = σ t' (Sum.inr v) at h2
          have hv1 : v ∈ U t.1 t.2 := by
            by_contra hnot; rw [hσ_inr_notMem t v hnot] at h1; cases h1
          have hv2 : v ∈ U t'.1 t'.2 := by
            by_contra hnot; rw [hσ_inr_notMem t' v hnot] at h2; cases h2
          rw [hσ_inr_mem t v hv1] at h1; rw [hσ_inr_mem t' v hv2] at h2
          have hg1 : (Bf ⟨4 * q - 5 + t.1.val, by omega⟩).Adj v v' := by
            change (G t.1).Adj v v'; rw [hGeq t.1]; exact Sum.inr.inj h1
          have hg2 : (Bf ⟨4 * q - 5 + t'.1.val, by omega⟩).Adj v v' := by
            change (G t'.1).Adj v v'; rw [hGeq t'.1]; exact Sum.inr.inj h2
          have hval := congrArg Fin.val (hBfdecomp.adj_unique hg1 hg2)
          dsimp only at hval
          have ha : t.1 = t'.1 := Fin.ext (by omega)
          obtain ⟨j₀, _, hj₀u⟩ := hUuniq t.1 v
          exact htt' (Prod.ext ha ((hj₀u t.2 hv1).trans (hj₀u t'.2 (ha ▸ hv2)).symm))
    · intro i t
      rw [disjoint_digraph_iff]
      rintro (h | v) (h' | v') h1 h2
      · change Sum.inl h' = σ t (Sum.inl h) at h2; rw [hσ_inl] at h2; cases h2
      · cases h1
      · cases h1
      · have hi : (Bf ⟨i.val, by omega⟩).Adj v v' := by
          change (Bf₁ i).Adj v v'; rw [hBf₁eq i]; exact Sum.inr.inj h1
        change Sum.inr v' = σ t (Sum.inr v) at h2
        have hv : v ∈ U t.1 t.2 := by
          by_contra hnot; rw [hσ_inr_notMem t v hnot] at h2; cases h2
        rw [hσ_inr_mem t v hv] at h2
        have ht : (Bf ⟨4 * q - 5 + t.1.val, by omega⟩).Adj v v' := by
          change (G t.1).Adj v v'; rw [hGeq t.1]; exact Sum.inr.inj h2
        have hval := congrArg Fin.val (hBfdecomp.adj_unique hi ht)
        dsimp only at hval
        omega
    · refine le_antisymm (iSup_le fun idx ↦ (hFfac idx).isHFactor.le) ?_
      intro x y hxy
      rw [iSup_adj]
      simp only [SimpleGraph.toDigraph_adj, SimpleGraph.top_adj] at hxy
      rcases x with h | v <;> rcases y with h' | v'
      · have hne : h ≠ h' := fun heq ↦ hxy (congrArg Sum.inl heq)
        obtain ⟨i, hi⟩ := hAdecomp.adj_iff.mp (by simpa [SimpleGraph.toDigraph_adj] using hne)
        rw [hAeq i] at hi
        exact ⟨Sum.inl i, congrArg Sum.inl hi⟩
      · let t : T := (M h).symm v'
        refine ⟨Sum.inr t, ?_⟩
        change Sum.inr v' = σ t (Sum.inl h)
        rw [hσ_inl, Equiv.apply_symm_apply]
      · let t : T := (M (flipH h')).symm v
        have hMt : M (flipH h') t = v := (M (flipH h')).apply_symm_apply v
        have hv : v ∉ U t.1 t.2 := hMt ▸ hMadj (flipH h') t
        refine ⟨Sum.inr t, ?_⟩
        change Sum.inl h' = σ t (Sum.inr v)
        rw [hσ_inr_notMem t v hv]
        have hsymm : (eM t).symm ⟨v, hv⟩ = flipH h' :=
          (eM t).injective (by rw [(eM t).apply_symm_apply]; exact Subtype.ext hMt.symm)
        rw [hsymm, hflipH_inv]
      · have hne : v ≠ v' := fun heq ↦ hxy (congrArg Sum.inr heq)
        obtain ⟨idx, hidx⟩ := hBfdecomp.adj_iff.mp
          (by simpa [SimpleGraph.toDigraph_adj] using hne)
        by_cases hlt : idx.val < 4 * q - 5
        · let i : Fin (4 * q - 5) := ⟨idx.val, hlt⟩
          have hi : (Bf₁ i).Adj v v' := hidx
          rw [hBf₁eq i] at hi
          exact ⟨Sum.inl i, congrArg Sum.inr hi⟩
        · let a : Fin 4 := ⟨idx.val - (4 * q - 5), by omega⟩
          have ha_eq : (⟨4 * q - 5 + a.val, by omega⟩ : Fin (4 * q - 1)) = idx := by
            ext; dsimp [a]; omega
          have hGa : (G a).Adj v v' := by simpa [G, ha_eq] using hidx
          rw [hGeq a] at hGa
          obtain ⟨j, hvj, _⟩ := hUuniq a v
          refine ⟨Sum.inr (a, j), ?_⟩
          change Sum.inr v' = σ (a, j) (Sum.inr v)
          rw [hσ_inr_mem (a, j) v hvj, hGa]
  have : Nonempty (Fin (4 * q - 5) ⊕ T) := ⟨Sum.inr (0, ⟨0, by omega⟩)⟩
  exact HasDirectedCycleFactorization.of_isArcDecomposition hFdecomp hFfac

private theorem hasDirectedCycleFactorization_four_fin :
    ∀ k : ℕ, 2 ≤ k →
      ((⊤ : SimpleGraph (Fin (4 * k))).toDigraph).HasDirectedCycleFactorization 4 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases hk2 : k = 2
    · subst hk2; exact hasDirectedCycleFactorization_four_fin8
    · by_cases hk3 : k = 3
      · subst hk3; exact hasDirectedCycleFactorization_four_fin12
      · by_cases heven : k % 2 = 0
        · let q := k / 2
          have hq : 2 ≤ q := by omega
          have hcard : Fintype.card (Fin (4 * k)) = Fintype.card (Fin 2 × Fin (4 * q)) := by
            simp; omega
          exact (topDigraphIsoOfEquiv
            (Fintype.equivOfCardEq hcard)).hasDirectedCycleFactorization_iff.mpr
            (hasDirectedCycleFactorization_four_even_step hq (ih q (by omega) hq))
        · let q := (k + 1) / 2
          have hq : 3 ≤ q := by omega
          have hcardH : Fintype.card (Fin (2 * (q - 1)) × Fin 2) =
              Fintype.card (Fin (4 * (q - 1))) := by simp; omega
          have ihH := (topDigraphIsoOfEquiv
            (Fintype.equivOfCardEq hcardH)).hasDirectedCycleFactorization_iff.mpr
            (ih (q - 1) (by omega) (by omega))
          have ihB := ih q (by omega) (by omega)
          have hcardV : Fintype.card (Fin (4 * k)) =
              Fintype.card ((Fin (2 * (q - 1)) × Fin 2) ⊕ Fin (4 * q)) := by simp; omega
          exact (topDigraphIsoOfEquiv
            (Fintype.equivOfCardEq hcardV)).hasDirectedCycleFactorization_iff.mpr
            (hasDirectedCycleFactorization_four_odd_step hq ihH ihB)

/-- For every `k ≥ 2` and every finite vertex set `V` of cardinality `4 * k`, the bidirected
complete digraph `((⊤ : SimpleGraph V).toDigraph)` admits a uniform directed `4`-cycle
factorization. -/
theorem hasDirectedCycleFactorization_four_complete {V : Type*} [Fintype V] {k : ℕ}
    (hk : 2 ≤ k) (hcard : Fintype.card V = 4 * k) :
    ((⊤ : SimpleGraph V).toDigraph).HasDirectedCycleFactorization 4 :=
  (topDigraphIsoOfEquiv (Fintype.equivFinOfCardEq hcard)).hasDirectedCycleFactorization_iff.mpr
    (hasDirectedCycleFactorization_four_fin k hk)

/-! ### Part 2: Directed `6`-cycle factorizations of `K_{6k}^*` -/

private theorem isHFactor_top_fin2_of_isOneFactor {V : Type*} [Nonempty V]
    {G : SimpleGraph V} {μ : V → V} (hμ : G.IsOneFactor μ) :
    hμ.toSimpleGraph.toDigraph.IsHFactor ((⊤ : SimpleGraph (Fin 2)).toDigraph)
      hμ.toSimpleGraph.toDigraph := by
  classical
  rw [isHFactor_iff]
  refine ⟨le_rfl, {S : Set V | ∃ v : V, S = {v, μ v}}, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    exact ⟨{v₀, μ v₀}, v₀, rfl⟩
  · rintro S₁ ⟨v₁, rfl⟩ S₂ ⟨v₂, rfl⟩ hne
    change Disjoint ({v₁, μ v₁} : Set V) {v₂, μ v₂}
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
    · rw [h]
    · rw [h, hμ.apply_apply, Set.pair_comm]
    · rw [← h, hμ.apply_apply, Set.pair_comm]
    · have hv : v₁ = v₂ := by simpa [hμ.apply_apply] using congrArg μ h
      rw [hv]
  · ext v
    simp only [Set.mem_sUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨{v, μ v}, ⟨v, rfl⟩, Or.inl rfl⟩
  · intro u v huv
    rw [SimpleGraph.toDigraph_adj, hμ.toSimpleGraph_adj] at huv
    exact ⟨{u, μ u}, ⟨u, rfl⟩, Or.inl rfl, Or.inr huv.symm⟩
  · rintro S ⟨v, rfl⟩
    let φ : Fin 2 → ({v, μ v} : Set V) := fun i ↦
      if i = 0 then ⟨v, Or.inl rfl⟩ else ⟨μ v, Or.inr rfl⟩
    have hφ_bij : Function.Bijective φ := by
      refine ⟨?_, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j
        · rfl
        · exact absurd (congrArg Subtype.val hij) (hμ.ne v).symm
        · exact absurd (congrArg Subtype.val hij) (hμ.ne v)
        · rfl
      · rintro ⟨x, rfl | rfl⟩
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    let e : (({v, μ v} : Set V)) ≃ Fin 2 := (Equiv.ofBijective φ hφ_bij).symm
    refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
    intro a b
    obtain ⟨i, rfl⟩ := hφ_bij.2 a
    obtain ⟨j, rfl⟩ := hφ_bij.2 b
    have hi : e (φ i) = i := (Equiv.ofBijective φ hφ_bij).symm_apply_apply i
    have hj : e (φ j) = j := (Equiv.ofBijective φ hφ_bij).symm_apply_apply j
    rw [hi, hj]
    fin_cases i <;> fin_cases j <;>
      simp [φ, Digraph.induce_adj, SimpleGraph.toDigraph_adj, hμ.apply_apply]

private theorem exists_six_decomp_of_isOneFactor_lexProd {V : Type*} [Nonempty V]
    {G : SimpleGraph V} {μ : V → V} (hμ : G.IsOneFactor μ) :
    ∃ F : Fin 3 → Digraph (V × Fin 3),
      (hμ.toSimpleGraph.toDigraph.lexProd (⊥ : Digraph (Fin 3))).IsArcDecomposition F ∧
      ∀ i, (hμ.toSimpleGraph.toDigraph.lexProd (⊥ : Digraph (Fin 3))).IsDirectedCycleFactor 6
        (F i) := by
  have hfac : (hμ.toSimpleGraph.toDigraph.lexProd (⊥ : Digraph (Fin 3))).IsHFactor
      (((⊤ : SimpleGraph (Fin 2)).toDigraph).lexProd (⊥ : Digraph (Fin 3)))
      (hμ.toSimpleGraph.toDigraph.lexProd (⊥ : Digraph (Fin 3))) :=
    (isHFactor_top_fin2_of_isOneFactor hμ).lexProd_bot (Fin 3)
  rw [top_toDigraph_lexProd_bot_eq_completeEquipartite 2 3] at hfac
  obtain ⟨F₀, hF₀decomp, hF₀fac⟩ :=
    burgess_sajna_completeEquipartite_two_decomposition (m := 6) (x := 1)
      (by omega) ⟨3, rfl⟩ (by omega)
  obtain ⟨F, hFdecomp, hFfac⟩ :=
    hfac.lift_isArcDecomposition hF₀decomp (fun i ↦ (hF₀fac i).isHFactor)
  exact ⟨F, hFdecomp, fun i ↦ isDirectedCycleFactor_iff.mpr ⟨by omega, hFfac i⟩⟩

private def rrSeq (m : ℕ) (t : Fin (2 * m + 2)) : Option (ZMod (2 * m + 1)) :=
  if t.val = 0 then none
  else if t.val % 2 = 1 then some (-(((t.val - 1 : ℕ) : ZMod (2 * m + 1))))
  else some ((t.val : ℕ) : ZMod (2 * m + 1))

private theorem rrSeq_injective (m : ℕ) : Function.Injective (rrSeq m) := by
  have : NeZero (2 * m + 1) := ⟨Nat.succ_ne_zero _⟩
  intro t₁ t₂ h
  by_cases h1 : t₁.val = 0 <;> by_cases h2 : t₂.val = 0
  · exact Fin.ext (h1.trans h2.symm)
  · simp [rrSeq, h1, h2] at h; split_ifs at h
  · simp [rrSeq, h1, h2] at h; split_ifs at h
  · simp only [rrSeq, ite_eq_right_iff.mpr fun hc ↦ absurd hc h1,
      ite_eq_right_iff.mpr fun hc ↦ absurd hc h2] at h
    by_cases hp1 : t₁.val % 2 = 1 <;> by_cases hp2 : t₂.val % 2 = 1
    · simp only [ite_eq_left_iff.mpr fun hc ↦ absurd hp1 hc,
        ite_eq_left_iff.mpr fun hc ↦ absurd hp2 hc, Option.some.injEq, neg_inj] at h
      have hval := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
      exact Fin.ext (by omega)
    · simp only [ite_eq_left_iff.mpr fun hc ↦ absurd hp1 hc,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc hp2, Option.some.injEq] at h
      have hsum : (((t₁.val - 1 + t₂.val : ℕ) : ZMod (2 * m + 1))) = 0 := by
        rw [Nat.cast_add, ← neg_eq_iff_add_eq_zero]; exact h
      obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hsum
      rcases c with _ | _ | c
      · omega
      · omega
      · have hge : 2 * (2 * m + 1) ≤ t₁.val - 1 + t₂.val := by nlinarith
        omega
    · simp only [ite_eq_right_iff.mpr fun hc ↦ absurd hc hp1,
        ite_eq_left_iff.mpr fun hc ↦ absurd hp2 hc, Option.some.injEq] at h
      have hsum : (((t₂.val - 1 + t₁.val : ℕ) : ZMod (2 * m + 1))) = 0 := by
        rw [Nat.cast_add, ← neg_eq_iff_add_eq_zero]; exact h.symm
      obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hsum
      rcases c with _ | _ | c
      · omega
      · omega
      · have hge : 2 * (2 * m + 1) ≤ t₂.val - 1 + t₁.val := by nlinarith
        omega
    · simp only [ite_eq_right_iff.mpr fun hc ↦ absurd hc hp1,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc hp2, Option.some.injEq] at h
      have hval := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
      exact Fin.ext hval

private noncomputable def rrSeqEquiv (m : ℕ) :
    Fin (2 * m + 2) ≃ Option (ZMod (2 * m + 1)) :=
  Equiv.ofBijective (rrSeq m) (by
    have : NeZero (2 * m + 1) := ⟨Nat.succ_ne_zero _⟩
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨rrSeq_injective m, by simp [ZMod.card]⟩)

private theorem roundRobinPartner_zero_rrSeq_even (m : ℕ) (t : Fin (2 * m + 2))
    (heven : t.val % 2 = 0) :
    SimpleGraph.roundRobinPartner m 0 (rrSeq m t) =
      rrSeq m ⟨(t.val + 1) % (2 * m + 2), Nat.mod_lt _ (by omega)⟩ := by
  have : NeZero (2 * m + 1) := ⟨Nat.succ_ne_zero _⟩
  have hmod : (t.val + 1) % (2 * m + 2) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
  have hodd : (t.val + 1) % 2 = 1 := by omega
  by_cases h0 : t.val = 0
  · simp [rrSeq, h0]
  · have hne0 : ((t.val : ℕ) : ZMod (2 * m + 1)) ≠ 0 := by
      intro hz
      have := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp hz) (by omega)
      omega
    have hnot1 : t.val % 2 ≠ 1 := by omega
    have hlhs : rrSeq m t = some ((t.val : ℕ) : ZMod (2 * m + 1)) := by
      simp [rrSeq, h0, hnot1]
    have hrhs : rrSeq m ⟨(t.val + 1) % (2 * m + 2), Nat.mod_lt _ (by omega)⟩ =
        some (-((t.val : ℕ) : ZMod (2 * m + 1))) := by
      simp [rrSeq, hmod, hodd]
    rw [hlhs, hrhs, SimpleGraph.roundRobinPartner_some_of_ne m hne0]
    simp

private theorem roundRobinPartner_one_rrSeq_odd (m : ℕ) (hm : 1 ≤ m) (t : Fin (2 * m + 2))
    (hodd : t.val % 2 = 1) :
    SimpleGraph.roundRobinPartner m 1 (rrSeq m t) =
      rrSeq m ⟨(t.val + 1) % (2 * m + 2), Nat.mod_lt _ (by omega)⟩ := by
  have : NeZero (2 * m + 1) := ⟨Nat.succ_ne_zero _⟩
  have h0 : t.val ≠ 0 := by omega
  have hlhs : rrSeq m t = some (-(((t.val - 1 : ℕ) : ZMod (2 * m + 1)))) := by
    simp [rrSeq, h0, hodd]
  rw [hlhs]
  by_cases hlast : t.val = 2 * m + 1
  · have hmod : (t.val + 1) % (2 * m + 2) = 0 := by rw [hlast]; simp
    have hval : -(((t.val - 1 : ℕ) : ZMod (2 * m + 1))) = 1 := by
      have h1 : t.val - 1 = 2 * m := by omega
      rw [h1, neg_eq_iff_add_eq_zero]
      have hcast : ((2 * m : ℕ) : ZMod (2 * m + 1)) + 1 =
          ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) := by push_cast; rfl
      rw [hcast, ZMod.natCast_self]
    rw [hval, SimpleGraph.roundRobinPartner_some_self]
    simp [rrSeq, hmod]
  · have hmod : (t.val + 1) % (2 * m + 2) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hne1 : -(((t.val - 1 : ℕ) : ZMod (2 * m + 1))) ≠ 1 := by
      intro heq
      have hsum : (((t.val - 1 + 1 : ℕ) : ZMod (2 * m + 1))) = 0 := by
        rw [Nat.cast_add, Nat.cast_one, ← neg_eq_iff_add_eq_zero]; exact heq
      have := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp hsum) (by omega)
      omega
    have hnot1 : (t.val + 1) % 2 ≠ 1 := by omega
    have hrhs : rrSeq m ⟨(t.val + 1) % (2 * m + 2), Nat.mod_lt _ (by omega)⟩ =
        some (((t.val + 1 : ℕ) : ZMod (2 * m + 1))) := by
      simp [rrSeq, hmod, hnot1]
    rw [SimpleGraph.roundRobinPartner_some_of_ne m hne1, hrhs, Option.some.injEq]
    have ht : t.val - 1 + 2 = t.val + 1 := by omega
    calc
      2 * (1 : ZMod (2 * m + 1)) - -(((t.val - 1 : ℕ) : ZMod (2 * m + 1))) =
          (((t.val - 1 + 2 : ℕ) : ZMod (2 * m + 1))) := by push_cast; ring
      _ = (((t.val + 1 : ℕ) : ZMod (2 * m + 1))) := by rw [ht]

private theorem roundRobinUnion_adj_rrSeq (m : ℕ) (hm : 1 ≤ m) (x y : Fin (2 * m + 2)) :
    (SimpleGraph.roundRobinFactor m 0 ⊔ SimpleGraph.roundRobinFactor m 1).Adj
      (rrSeq m x) (rrSeq m y) ↔
      y.val = (x.val + 1) % (2 * m + 2) ∨ x.val = (y.val + 1) % (2 * m + 2) := by
  let next : Fin (2 * m + 2) → Fin (2 * m + 2) := fun t ↦
    ⟨(t.val + 1) % (2 * m + 2), Nat.mod_lt _ (by omega)⟩
  let prev : Fin (2 * m + 2) → Fin (2 * m + 2) := fun t ↦
    if t.val = 0 then ⟨2 * m + 1, by omega⟩ else ⟨t.val - 1, by omega⟩
  have hnext_prev : ∀ t, next (prev t) = t := by
    intro t
    by_cases ht : t.val = 0
    · ext; dsimp [next, prev]; simp [ht]
    · ext; dsimp [next, prev]; simp only [ite_eq_right_iff.mpr fun hc ↦ absurd hc ht]
      rw [show t.val - 1 + 1 = t.val by omega, Nat.mod_eq_of_lt t.isLt]
  have hprev_iff : ∀ a b : Fin (2 * m + 2), b = prev a ↔ a = next b := by
    intro a b
    refine ⟨fun h ↦ h ▸ (hnext_prev a).symm, fun h ↦ ?_⟩
    subst h
    ext
    dsimp only [next, prev]
    by_cases hb : b.val = 2 * m + 1
    · simp [hb]
    · have hmod : (b.val + 1) % (2 * m + 2) = b.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp [hmod]
  have hp0_inv := (SimpleGraph.isOneFactor_top_roundRobinPartner m 0).apply_apply
  have hp1_inv := (SimpleGraph.isOneFactor_top_roundRobinPartner m 1).apply_apply
  rw [SimpleGraph.sup_adj, SimpleGraph.roundRobinFactor_adj, SimpleGraph.roundRobinFactor_adj]
  by_cases hx : x.val % 2 = 0
  · have hprev_odd : (prev x).val % 2 = 1 := by
      dsimp only [prev]; split_ifs <;> dsimp <;> omega
    have h0 : SimpleGraph.roundRobinPartner m 0 (rrSeq m x) = rrSeq m (next x) :=
      roundRobinPartner_zero_rrSeq_even m x hx
    have h1 : SimpleGraph.roundRobinPartner m 1 (rrSeq m x) = rrSeq m (prev x) := by
      have hstep : SimpleGraph.roundRobinPartner m 1 (rrSeq m (prev x)) =
          rrSeq m (next (prev x)) := roundRobinPartner_one_rrSeq_odd m hm (prev x) hprev_odd
      rw [hnext_prev] at hstep
      rw [← hstep, hp1_inv]
    rw [h0, h1, (rrSeq_injective m).eq_iff, (rrSeq_injective m).eq_iff, eq_comm,
      eq_comm (a := prev x), hprev_iff]
    simp [Fin.ext_iff, next]
  · have hx_odd : x.val % 2 = 1 := by omega
    have hprev_even : (prev x).val % 2 = 0 := by
      dsimp only [prev]; split_ifs <;> dsimp <;> omega
    have h1 : SimpleGraph.roundRobinPartner m 1 (rrSeq m x) = rrSeq m (next x) :=
      roundRobinPartner_one_rrSeq_odd m hm x hx_odd
    have h0 : SimpleGraph.roundRobinPartner m 0 (rrSeq m x) = rrSeq m (prev x) := by
      have hstep : SimpleGraph.roundRobinPartner m 0 (rrSeq m (prev x)) =
          rrSeq m (next (prev x)) := roundRobinPartner_zero_rrSeq_even m (prev x) hprev_even
      rw [hnext_prev] at hstep
      rw [← hstep, hp0_inv]
    rw [h0, h1, (rrSeq_injective m).eq_iff, (rrSeq_injective m).eq_iff, eq_comm,
      eq_comm (a := next x), hprev_iff, or_comm]
    simp [Fin.ext_iff, next]

private def ringBlowup (k : ℕ) : Digraph (Fin (2 * k) × Fin 3) where
  Adj p q :=
    (p.1 = q.1 ∧ p.2 ≠ q.2) ∨
      q.1.val = (p.1.val + 1) % (2 * k) ∨
      p.1.val = (q.1.val + 1) % (2 * k)

private def shiftFin (n : ℕ) (hn : 0 < n) (x : Fin n) (d : ℤ) : Fin n :=
  ⟨(((x.val : ℤ) + d) % (n : ℤ)).toNat, by
    have hpos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
    have hlt := Int.emod_lt_of_pos ((x.val : ℤ) + d) hpos
    have hnn := Int.emod_nonneg ((x.val : ℤ) + d) (ne_of_gt hpos)
    omega⟩

private theorem shiftFin_zero (n : ℕ) (hn : 0 < n) (x : Fin n) :
    shiftFin n hn x 0 = x := by
  ext
  dsimp [shiftFin]
  rw [add_zero, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr x.isLt)]
  rfl

private theorem shiftFin_add (n : ℕ) (hn : 0 < n) (x : Fin n) (d₁ d₂ : ℤ) :
    shiftFin n hn (shiftFin n hn x d₁) d₂ = shiftFin n hn x (d₁ + d₂) := by
  ext
  dsimp [shiftFin]
  have hpos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
  have hcast : ((((x.val : ℤ) + d₁) % (n : ℤ)).toNat : ℤ) = ((x.val : ℤ) + d₁) % (n : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hpos))
  rw [hcast, Int.add_emod, Int.emod_emod, ← Int.add_emod, add_assoc]

private theorem shiftFin_mod_two (k : ℕ) (hk : 0 < 2 * k) (x : Fin (2 * k)) (d : ℤ) :
    (shiftFin (2 * k) hk x d).val % 2 = ((((x.val % 2 : ℕ) : ℤ) + d) % 2).toNat := by
  dsimp [shiftFin]
  have hpos : (0 : ℤ) < ((2 * k : ℕ) : ℤ) := Int.natCast_pos.mpr hk
  have hcast : ((((x.val : ℤ) + d) % ((2 * k : ℕ) : ℤ)).toNat : ℤ) =
      ((x.val : ℤ) + d) % ((2 * k : ℕ) : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hpos))
  have hdvd : (2 : ℤ) ∣ ((2 * k : ℕ) : ℤ) := ⟨k, by push_cast; ring⟩
  have h1 : (((((x.val : ℤ) + d) % ((2 * k : ℕ) : ℤ)).toNat % 2 : ℕ) : ℤ) =
      ((x.val : ℤ) + d) % 2 := by
    rw [Int.natCast_emod, Nat.cast_ofNat, hcast, Int.emod_emod_of_dvd _ hdvd]
  have h2 : ((x.val : ℤ) + d) % 2 = (((x.val % 2 : ℕ) : ℤ) + d) % 2 := by
    rw [Int.add_emod, Int.add_emod (((x.val % 2 : ℕ) : ℤ))]
    congr 2
    rw [Int.natCast_emod, Nat.cast_ofNat, Int.emod_emod]
  have hnn2 : 0 ≤ (((x.val % 2 : ℕ) : ℤ) + d) % 2 :=
    Int.emod_nonneg _ (by decide : (2 : ℤ) ≠ 0)
  have h3 : ((((((x.val % 2 : ℕ) : ℤ) + d) % 2).toNat : ℕ) : ℤ) =
      (((x.val % 2 : ℕ) : ℤ) + d) % 2 := Int.toNat_of_nonneg hnn2
  have hcast_eq : (((((x.val : ℤ) + d) % ((2 * k : ℕ) : ℤ)).toNat % 2 : ℕ) : ℤ) =
      ((((((x.val % 2 : ℕ) : ℤ) + d) % 2).toNat : ℕ) : ℤ) := by
    rw [h1, h2, h3]
  exact Int.ofNat.inj hcast_eq

private theorem shiftFin_one (n : ℕ) (hn : 0 < n) (x : Fin n) :
    (shiftFin n hn x 1).val = (x.val + 1) % n := by
  dsimp [shiftFin]
  have h1 : (x.val : ℤ) + 1 = ((x.val + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [h1, ← Int.natCast_emod, Int.toNat_natCast]

private theorem eq_shiftFin_neg_one_iff (n : ℕ) (hn : 0 < n) (x y : Fin n) :
    y = shiftFin n hn x (-1) ↔ x.val = (y.val + 1) % n := by
  constructor
  · rintro rfl
    have h := congrArg Fin.val (shiftFin_add n hn x (-1) 1)
    rw [show (-1 : ℤ) + 1 = 0 by rfl, shiftFin_zero, shiftFin_one] at h
    exact h.symm
  · intro h
    have hy : shiftFin n hn y 1 = x := by ext; rw [shiftFin_one, ← h]
    rw [← hy, shiftFin_add, show (1 : ℤ) + -1 = 0 by rfl, shiftFin_zero]

private theorem shiftFin_eq_iff_of_small {n : ℕ} (hn : 4 ≤ n) (x : Fin n) {d₁ d₂ : ℤ}
    (h1 : d₁ = -1 ∨ d₁ = 0 ∨ d₁ = 1) (h2 : d₂ = -1 ∨ d₂ = 0 ∨ d₂ = 1) :
    shiftFin n (by omega) x d₁ = shiftFin n (by omega) x d₂ → d₁ = d₂ := by
  intro heq
  have hval := congrArg Fin.val heq
  dsimp [shiftFin] at hval
  have hpos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr (by omega)
  have hnn1 := Int.emod_nonneg ((x.val : ℤ) + d₁) (ne_of_gt hpos)
  have hnn2 := Int.emod_nonneg ((x.val : ℤ) + d₂) (ne_of_gt hpos)
  have hmod : ((x.val : ℤ) + d₁) % (n : ℤ) = ((x.val : ℤ) + d₂) % (n : ℤ) := by omega
  have hdvd : (n : ℤ) ∣ d₁ - d₂ := by
    have := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod
    rw [show (x.val : ℤ) + d₁ - ((x.val : ℤ) + d₂) = d₁ - d₂ by ring] at this
    exact Int.dvd_of_emod_eq_zero this
  obtain ⟨c, hc⟩ := hdvd
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
  all_goals try rfl
  all_goals have hc0 : c = 0 := by nlinarith
  all_goals simp [hc0] at hc

private def sixTable : Fin 8 → Fin 6 → ℤ × Fin 6
  | ⟨0, _⟩, ⟨0, _⟩ => (-1, 5) | ⟨0, _⟩, ⟨1, _⟩ => ( 1, 4) | ⟨0, _⟩, ⟨2, _⟩ => ( 0, 1)
  | ⟨0, _⟩, ⟨3, _⟩ => (-1, 0) | ⟨0, _⟩, ⟨4, _⟩ => ( 0, 3) | ⟨0, _⟩, ⟨5, _⟩ => ( 1, 2)
  | ⟨1, _⟩, ⟨0, _⟩ => ( 0, 1) | ⟨1, _⟩, ⟨1, _⟩ => (-1, 5) | ⟨1, _⟩, ⟨2, _⟩ => ( 1, 3)
  | ⟨1, _⟩, ⟨3, _⟩ => ( 0, 4) | ⟨1, _⟩, ⟨4, _⟩ => ( 1, 0) | ⟨1, _⟩, ⟨5, _⟩ => (-1, 2)
  | ⟨2, _⟩, ⟨0, _⟩ => ( 1, 5) | ⟨2, _⟩, ⟨1, _⟩ => (-1, 4) | ⟨2, _⟩, ⟨2, _⟩ => ( 0, 0)
  | ⟨2, _⟩, ⟨3, _⟩ => ( 1, 1) | ⟨2, _⟩, ⟨4, _⟩ => (-1, 2) | ⟨2, _⟩, ⟨5, _⟩ => ( 0, 3)
  | ⟨3, _⟩, ⟨0, _⟩ => ( 0, 2) | ⟨3, _⟩, ⟨1, _⟩ => ( 1, 3) | ⟨3, _⟩, ⟨2, _⟩ => (-1, 5)
  | ⟨3, _⟩, ⟨3, _⟩ => ( 1, 0) | ⟨3, _⟩, ⟨4, _⟩ => (-1, 1) | ⟨3, _⟩, ⟨5, _⟩ => ( 0, 4)
  | ⟨4, _⟩, ⟨0, _⟩ => (-1, 4) | ⟨4, _⟩, ⟨1, _⟩ => ( 1, 5) | ⟨4, _⟩, ⟨2, _⟩ => (-1, 3)
  | ⟨4, _⟩, ⟨3, _⟩ => (-1, 1) | ⟨4, _⟩, ⟨4, _⟩ => ( 1, 2) | ⟨4, _⟩, ⟨5, _⟩ => ( 1, 0)
  | ⟨5, _⟩, ⟨0, _⟩ => (-1, 3) | ⟨5, _⟩, ⟨1, _⟩ => ( 0, 2) | ⟨5, _⟩, ⟨2, _⟩ => ( 1, 4)
  | ⟨5, _⟩, ⟨3, _⟩ => ( 0, 5) | ⟨5, _⟩, ⟨4, _⟩ => (-1, 0) | ⟨5, _⟩, ⟨5, _⟩ => ( 1, 1)
  | ⟨6, _⟩, ⟨0, _⟩ => ( 1, 3) | ⟨6, _⟩, ⟨1, _⟩ => ( 0, 0) | ⟨6, _⟩, ⟨2, _⟩ => (-1, 4)
  | ⟨6, _⟩, ⟨3, _⟩ => ( 1, 2) | ⟨6, _⟩, ⟨4, _⟩ => ( 0, 5) | ⟨6, _⟩, ⟨5, _⟩ => (-1, 1)
  | ⟨7, _⟩, ⟨0, _⟩ => ( 1, 4) | ⟨7, _⟩, ⟨1, _⟩ => (-1, 3) | ⟨7, _⟩, ⟨2, _⟩ => ( 1, 5)
  | ⟨7, _⟩, ⟨3, _⟩ => (-1, 2) | ⟨7, _⟩, ⟨4, _⟩ => ( 1, 1) | ⟨7, _⟩, ⟨5, _⟩ => (-1, 0)

private def sixDb (f : Fin 8) (s : Fin 6) : ℤ := (sixTable f s).1

private def sixNext (f : Fin 8) (s : Fin 6) : Fin 6 := (sixTable f s).2

private def sixCumDb (f : Fin 8) (s : Fin 6) : ℕ → ℤ
  | 0 => 0
  | t + 1 => sixCumDb f s t + sixDb f (((sixNext f)^[t]) s)

private theorem sixTable_parity :
    ∀ f : Fin 8, ∀ s : Fin 6,
      (sixNext f s).val / 3 = ((((s.val / 3 : ℕ) : ℤ) + sixDb f s) % 2).toNat := by decide

private theorem sixTable_cumDb_six : ∀ f : Fin 8, ∀ s : Fin 6, sixCumDb f s 6 = 0 := by decide

private theorem sixTable_next_six : ∀ f : Fin 8, ∀ s : Fin 6, ((sixNext f)^[6]) s = s := by decide

private theorem sixTable_next_ne :
    ∀ f : Fin 8, ∀ s : Fin 6, ∀ t : Fin 6, 0 < t.val → ((sixNext f)^[t.val]) s ≠ s := by decide

private theorem sixTable_db_small :
    ∀ f : Fin 8, ∀ s : Fin 6, sixDb f s = -1 ∨ sixDb f s = 0 ∨ sixDb f s = 1 := by decide

private theorem sixTable_zero_ne :
    ∀ f : Fin 8, ∀ s : Fin 6, sixDb f s = 0 → (sixNext f s).val % 3 ≠ s.val % 3 := by decide

private theorem sixTable_disjoint :
    ∀ f₁ f₂ : Fin 8, ∀ s : Fin 6,
      sixDb f₁ s = sixDb f₂ s → (sixNext f₁ s).val % 3 = (sixNext f₂ s).val % 3 → f₁ = f₂ := by
  decide

private theorem sixTable_cover :
    ∀ s : Fin 6, ∀ d : Fin 3, ∀ v : Fin 3,
      (d.val = 0 → v.val ≠ s.val % 3) →
      ∃ f : Fin 8,
        sixDb f s = (if d.val = 0 then 0 else if d.val = 1 then 1 else -1) ∧
        (sixNext f s).val % 3 = v.val := by decide

private def sixState {k : ℕ} (p : Fin (2 * k) × Fin 3) : Fin 6 :=
  ⟨3 * (p.1.val % 2) + p.2.val, by omega⟩

private def sixStep (k : ℕ) (hk : 2 ≤ k) (f : Fin 8) (p : Fin (2 * k) × Fin 3) :
    Fin (2 * k) × Fin 3 :=
  let s := sixState p
  (shiftFin (2 * k) (by omega) p.1 (sixDb f s),
    ⟨(sixNext f s).val % 3, Nat.mod_lt _ (by omega)⟩)

private theorem sixState_sixStep (k : ℕ) (hk : 2 ≤ k) (f : Fin 8) (p : Fin (2 * k) × Fin 3) :
    sixState (sixStep k hk f p) = sixNext f (sixState p) := by
  ext
  change 3 * ((shiftFin (2 * k) (by omega) p.1 (sixDb f (sixState p))).val % 2) +
      (sixNext f (sixState p)).val % 3 = (sixNext f (sixState p)).val
  rw [shiftFin_mod_two k (by omega) p.1 (sixDb f (sixState p))]
  have hdiv : (sixState p).val / 3 = p.1.val % 2 := by dsimp [sixState]; omega
  have hpar := sixTable_parity f (sixState p)
  rw [hdiv] at hpar
  rw [← hpar]
  omega

private theorem sixStep_iterate (k : ℕ) (hk : 2 ≤ k) (f : Fin 8) (p : Fin (2 * k) × Fin 3) :
    ∀ t : ℕ, ((sixStep k hk f)^[t]) p =
      (shiftFin (2 * k) (by omega) p.1 (sixCumDb f (sixState p) t),
        ⟨(((sixNext f)^[t]) (sixState p)).val % 3, Nat.mod_lt _ (by omega)⟩) ∧
      sixState (((sixStep k hk f)^[t]) p) = ((sixNext f)^[t]) (sixState p) := by
  intro t
  induction t with
  | zero =>
    refine ⟨Prod.ext (shiftFin_zero (2 * k) (by omega) p.1).symm (Fin.ext ?_), rfl⟩
    dsimp [sixState]; omega
  | succ t iht =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hst : sixState (sixStep k hk f (((sixStep k hk f)^[t]) p)) =
        sixNext f (((sixNext f)^[t]) (sixState p)) := by
      rw [sixState_sixStep, iht.2]
    refine ⟨Prod.ext ?_ (Fin.ext ?_), hst⟩
    · change shiftFin (2 * k) (by omega) (((sixStep k hk f)^[t]) p).1
          (sixDb f (sixState (((sixStep k hk f)^[t]) p))) =
        shiftFin (2 * k) (by omega) p.1 (sixCumDb f (sixState p) (t + 1))
      rw [iht.2, iht.1]
      exact shiftFin_add (2 * k) (by omega) p.1 _ _
    · change (sixNext f (sixState (((sixStep k hk f)^[t]) p))).val % 3 =
        (sixNext f (((sixNext f)^[t]) (sixState p))).val % 3
      rw [iht.2]

private theorem ringBlowup_decomposition (k : ℕ) (hk : 2 ≤ k) :
    ∃ F : Fin 8 → Digraph (Fin (2 * k) × Fin 3),
      (ringBlowup k).IsArcDecomposition F ∧
      ∀ f, (ringBlowup k).IsDirectedCycleFactor 6 (F f) := by
  have : Nonempty (Fin (2 * k) × Fin 3) := ⟨(⟨0, by omega⟩, 0)⟩
  have h6 : ∀ f p, ((sixStep k hk f)^[6]) p = p := by
    intro f p
    rw [(sixStep_iterate k hk f p 6).1, sixTable_cumDb_six, sixTable_next_six, shiftFin_zero]
    exact Prod.ext rfl (Fin.ext (by dsimp [sixState]; omega))
  let σ : Fin 8 → Equiv.Perm (Fin (2 * k) × Fin 3) := fun f ↦
    { toFun := sixStep k hk f
      invFun := (sixStep k hk f)^[5]
      left_inv := fun p ↦ by
        rw [← Function.iterate_succ_apply (sixStep k hk f) 5 p]; exact h6 f p
      right_inv := fun p ↦ by
        rw [← Function.iterate_succ_apply' (sixStep k hk f) 5 p]; exact h6 f p }
  have hσ_eq : ∀ f, (σ f : Fin (2 * k) × Fin 3 → Fin (2 * k) × Fin 3) = sixStep k hk f :=
    fun _ ↦ rfl
  let F : Fin 8 → Digraph (Fin (2 * k) × Fin 3) := fun f ↦ ⟨fun p q ↦ q = σ f p⟩
  have hfac : ∀ f, (ringBlowup k).IsDirectedCycleFactor 6 (F f) := by
    intro f
    rw [isDirectedCycleFactor_iff_exists_perm (by omega)]
    refine ⟨σ f, ?_, ?_, rfl⟩
    · rw [isOneFactor_iff]
      intro p
      change (p.1 = (sixStep k hk f p).1 ∧ p.2 ≠ (sixStep k hk f p).2) ∨
        (sixStep k hk f p).1.val = (p.1.val + 1) % (2 * k) ∨
        p.1.val = ((sixStep k hk f p).1.val + 1) % (2 * k)
      rcases sixTable_db_small f (sixState p) with hd | hd | hd
      · right; right
        exact (eq_shiftFin_neg_one_iff (2 * k) (by omega) p.1 _).mp
          (by dsimp [sixStep]; rw [hd])
      · left
        refine ⟨(by dsimp [sixStep]; rw [hd, shiftFin_zero]), ?_⟩
        intro heq
        have hne := sixTable_zero_ne f (sixState p) hd
        have hp2 : (sixState p).val % 3 = p.2.val := by dsimp [sixState]; omega
        rw [hp2] at hne
        exact hne (congrArg Fin.val heq).symm
      · right; left
        dsimp [sixStep]; rw [hd, shiftFin_one]
    · intro p
      rw [hσ_eq]
      refine minimalPeriod_eq_of_iter_eq (by omega) (h6 f p) ?_
      intro t ht0 ht6 heq
      have hst := congrArg sixState heq
      rw [(sixStep_iterate k hk f p t).2] at hst
      exact sixTable_next_ne f (sixState p) ⟨t, ht6⟩ ht0 hst
  have hdecomp : (ringBlowup k).IsArcDecomposition F := by
    rw [isArcDecomposition_iff]
    refine ⟨?_, ?_⟩
    · intro f₁ f₂ hne
      rw [disjoint_digraph_iff]
      intro p q h1 h2
      have hstep : sixStep k hk f₁ p = sixStep k hk f₂ p := h1.symm.trans h2
      have hx : shiftFin (2 * k) (by omega) p.1 (sixDb f₁ (sixState p)) =
          shiftFin (2 * k) (by omega) p.1 (sixDb f₂ (sixState p)) :=
        congrArg Prod.fst hstep
      have hdb := shiftFin_eq_iff_of_small (by omega) p.1 (sixTable_db_small f₁ _)
        (sixTable_db_small f₂ _) hx
      have hv : (sixNext f₁ (sixState p)).val % 3 = (sixNext f₂ (sixState p)).val % 3 :=
        congrArg (fun x : Fin (2 * k) × Fin 3 ↦ x.2.val) hstep
      exact hne (sixTable_disjoint f₁ f₂ (sixState p) hdb hv)
    · refine le_antisymm (iSup_le fun f ↦ (hfac f).isHFactor.le) ?_
      intro p q hpq
      rw [iSup_adj]
      rcases hpq with ⟨h1, h2⟩ | h1 | h1
      · obtain ⟨f, hdb, hnv⟩ := sixTable_cover (sixState p) 0 q.2 (by
          intro _
          have hp2 : (sixState p).val % 3 = p.2.val := by dsimp [sixState]; omega
          rw [hp2]; exact fun h ↦ h2 (Fin.ext h.symm))
        change sixDb f (sixState p) = 0 at hdb
        refine ⟨f, ?_⟩
        change q = σ f p
        rw [hσ_eq]
        refine Prod.ext ?_ (Fin.ext hnv.symm)
        dsimp [sixStep]; rw [hdb, shiftFin_zero, h1]
      · obtain ⟨f, hdb, hnv⟩ := sixTable_cover (sixState p) 1 q.2 (by intro h; cases h)
        change sixDb f (sixState p) = 1 at hdb
        refine ⟨f, ?_⟩
        change q = σ f p
        rw [hσ_eq]
        refine Prod.ext (Fin.ext ?_) (Fin.ext hnv.symm)
        dsimp [sixStep]; rw [hdb, shiftFin_one, h1]
      · obtain ⟨f, hdb, hnv⟩ := sixTable_cover (sixState p) 2 q.2 (by intro h; cases h)
        change sixDb f (sixState p) = -1 at hdb
        refine ⟨f, ?_⟩
        change q = σ f p
        rw [hσ_eq]
        refine Prod.ext ?_ (Fin.ext hnv.symm)
        dsimp [sixStep]; rw [hdb]
        exact (eq_shiftFin_neg_one_iff (2 * k) (by omega) p.1 q.1).mpr h1
  exact ⟨F, hdecomp, hfac⟩

private theorem hasDirectedCycleFactorization_six_option_zmod (m : ℕ) (hm : 1 ≤ m) :
    ((⊤ : SimpleGraph (Option (ZMod (2 * m + 1)) × Fin 3)).toDigraph).HasDirectedCycleFactorization
      6 := by
  have : NeZero (2 * m + 1) := ⟨Nat.succ_ne_zero _⟩
  let V := Option (ZMod (2 * m + 1))
  let D : Digraph (V × Fin 3) := (⊤ : SimpleGraph (V × Fin 3)).toDigraph
  let I := {i : ZMod (2 * m + 1) // i ≠ 0 ∧ i ≠ 1}
  let P₀ : Digraph (V × Fin 3) :=
    disjointCopies V ((⊤ : SimpleGraph (Fin 3)).toDigraph) ⊔
      ((SimpleGraph.roundRobinFactor m 0 ⊔ SimpleGraph.roundRobinFactor m 1).toDigraph.lexProd
        (⊥ : Digraph (Fin 3)))
  let P : Option I → Digraph (V × Fin 3)
    | none => P₀
    | some i => (SimpleGraph.roundRobinFactor m i.val).toDigraph.lexProd (⊥ : Digraph (Fin 3))
  have hrr := SimpleGraph.isKFactorization_top_option_zmod m
  have hP0_disj : ∀ j : I, Disjoint P₀ (P (some j)) := by
    intro j
    rw [disjoint_digraph_iff]
    intro p q ha hb
    simp only [P, P₀, sup_adj, disjointCopies_adj, lexProd_adj, bot_adj, and_false, or_false,
      SimpleGraph.toDigraph_adj, SimpleGraph.sup_adj] at ha hb
    rcases ha with ⟨hpq, _⟩ | (h0 | h1)
    · exact (SimpleGraph.roundRobinFactor m j.val).ne_of_adj hb hpq
    · exact (SimpleGraph.disjoint_left.mp (hrr.pairwise_disjoint j.property.1.symm)) p.1 q.1 h0 hb
    · exact (SimpleGraph.disjoint_left.mp (hrr.pairwise_disjoint j.property.2.symm)) p.1 q.1 h1 hb
  have hPdecomp : D.IsArcDecomposition P := by
    rw [isArcDecomposition_iff]
    refine ⟨?_, ?_⟩
    · rintro (_ | i) (_ | j) hab
      · exact absurd rfl hab
      · exact hP0_disj j
      · exact (hP0_disj i).symm
      · rw [disjoint_digraph_iff]
        intro p q ha hb
        have hij : i.val ≠ j.val := fun h ↦ hab (congrArg some (Subtype.ext h))
        simp only [P, lexProd_adj, bot_adj, and_false, or_false,
          SimpleGraph.toDigraph_adj] at ha hb
        exact (SimpleGraph.disjoint_left.mp (hrr.pairwise_disjoint hij)) p.1 q.1 ha hb
    · ext p q
      simp only [iSup_adj, D, SimpleGraph.toDigraph_adj, SimpleGraph.top_adj]
      constructor
      · rintro ⟨_ | i, ha⟩
        · simp only [P, P₀, sup_adj, disjointCopies_adj, lexProd_adj, bot_adj, and_false,
            or_false, SimpleGraph.toDigraph_adj, SimpleGraph.sup_adj, SimpleGraph.top_adj] at ha
          rcases ha with ⟨_, h2⟩ | (h0 | h1)
          · exact fun h ↦ h2 (congrArg Prod.snd h)
          · exact fun h ↦ (SimpleGraph.roundRobinFactor m 0).ne_of_adj h0 (congrArg Prod.fst h)
          · exact fun h ↦ (SimpleGraph.roundRobinFactor m 1).ne_of_adj h1 (congrArg Prod.fst h)
        · simp only [P, lexProd_adj, bot_adj, and_false, or_false,
            SimpleGraph.toDigraph_adj] at ha
          exact fun h ↦ (SimpleGraph.roundRobinFactor m i.val).ne_of_adj ha (congrArg Prod.fst h)
      · intro hpq
        by_cases h1 : p.1 = q.1
        · refine ⟨none, Or.inl ?_⟩
          simp only [disjointCopies_adj, SimpleGraph.toDigraph_adj, SimpleGraph.top_adj]
          exact ⟨h1, fun h2 ↦ hpq (Prod.ext h1 h2)⟩
        · have hadj : (⨆ i : ZMod (2 * m + 1), SimpleGraph.roundRobinFactor m i).Adj p.1 q.1 := by
            rw [hrr.iSup_eq]; exact h1
          rw [SimpleGraph.iSup_adj] at hadj
          obtain ⟨i, hi⟩ := hadj
          by_cases hi0 : i = 0
          · subst hi0; exact ⟨none, Or.inr (Or.inl (Or.inl hi))⟩
          · by_cases hi1 : i = 1
            · subst hi1; exact ⟨none, Or.inr (Or.inl (Or.inr hi))⟩
            · exact ⟨some ⟨i, hi0, hi1⟩, Or.inl hi⟩
  have hP0_iso : (ringBlowup (m + 1)).Iso P₀ :=
    { toEquiv := (rrSeqEquiv m).prodCongr (Equiv.refl (Fin 3))
      map_rel_iff' := by
        intro p q
        simp only [P₀, sup_adj, disjointCopies_adj, lexProd_adj, bot_adj, and_false, or_false,
          SimpleGraph.toDigraph_adj, SimpleGraph.top_adj, Equiv.prodCongr_apply]
        change (rrSeq m p.1 = rrSeq m q.1 ∧ p.2 ≠ q.2) ∨
            (SimpleGraph.roundRobinFactor m 0 ⊔ SimpleGraph.roundRobinFactor m 1).Adj
              (rrSeq m p.1) (rrSeq m q.1) ↔
            (p.1 = q.1 ∧ p.2 ≠ q.2) ∨
              q.1.val = (p.1.val + 1) % (2 * (m + 1)) ∨
              p.1.val = (q.1.val + 1) % (2 * (m + 1))
        rw [(rrSeq_injective m).eq_iff, roundRobinUnion_adj_rrSeq m hm]
        rfl }
  obtain ⟨F₀, hF₀decomp, hF₀fac⟩ := ringBlowup_decomposition (m + 1) (by omega)
  have hP0_decomp : P₀.IsArcDecomposition (fun f ↦ (F₀ f).mapEquiv hP0_iso.toEquiv) :=
    hF₀decomp.congr hP0_iso
  have hP0_fac : ∀ f, P₀.IsDirectedCycleFactor 6 ((F₀ f).mapEquiv hP0_iso.toEquiv) :=
    fun f ↦ (hF₀fac f).congr hP0_iso
  have hPi : ∀ i : I, ∃ F : Fin 3 → Digraph (V × Fin 3),
      (P (some i)).IsArcDecomposition F ∧ ∀ j, (P (some i)).IsDirectedCycleFactor 6 (F j) :=
    fun i ↦ exists_six_decomp_of_isOneFactor_lexProd
      (SimpleGraph.isOneFactor_top_roundRobinPartner m i.val)
  choose Fi hFidecomp hFifac using hPi
  let κ : Option I → Type := fun a ↦ match a with | none => Fin 8 | some _ => Fin 3
  let G : ∀ a : Option I, κ a → Digraph (V × Fin 3) := fun a ↦
    match a with
    | none => fun f ↦ (F₀ f).mapEquiv hP0_iso.toEquiv
    | some i => Fi i
  have hGdecomp : ∀ a : Option I, (P a).IsArcDecomposition (G a) := by
    rintro (_ | i)
    · exact hP0_decomp
    · exact hFidecomp i
  have hsigma := hPdecomp.sigma hGdecomp
  have : Nonempty (Σ a : Option I, κ a) := ⟨⟨none, 0⟩⟩
  refine HasDirectedCycleFactorization.of_isArcDecomposition hsigma ?_
  rintro ⟨_ | i, j⟩
  · exact (hP0_fac j).mono (hPdecomp.le none)
  · exact (hFifac i j).mono (hPdecomp.le (some i))

/-- For every `k ≥ 2` and every finite vertex set `V` of cardinality `6 * k`, the bidirected
complete digraph `((⊤ : SimpleGraph V).toDigraph)` admits a uniform directed `6`-cycle
factorization. -/
theorem hasDirectedCycleFactorization_six_complete {V : Type*} [Fintype V] {k : ℕ}
    (hk : 2 ≤ k) (hcard : Fintype.card V = 6 * k) :
    ((⊤ : SimpleGraph V).toDigraph).HasDirectedCycleFactorization 6 := by
  let m := k - 1
  have hm : 1 ≤ m := by omega
  have : NeZero (2 * m + 1) := ⟨Nat.succ_ne_zero _⟩
  have hcard' : Fintype.card V = Fintype.card (Option (ZMod (2 * m + 1)) × Fin 3) := by
    simp [ZMod.card, hcard, m]; omega
  exact (topDigraphIsoOfEquiv (Fintype.equivOfCardEq hcard')).hasDirectedCycleFactorization_iff.mpr
    (hasDirectedCycleFactorization_six_option_zmod m hm)

end

end Digraph
