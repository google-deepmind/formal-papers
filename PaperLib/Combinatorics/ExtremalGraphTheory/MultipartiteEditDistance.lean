module

public import PaperLib.Combinatorics.ExtremalGraphTheory.Andrasfai.Basic
public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEditDistance
public import PaperLib.Combinatorics.SimpleGraph.LocalFractionalMetric
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

import PaperLib.Combinatorics.ExtremalGraphTheory.TuranStability
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multipartite Edit Distance, Blow-Up Symmetrization, and Turán Number Recurrences

This module develops general `r`-partite edit distance, graph blow-up symmetrization, and
quantitative Turán number recurrences on canonical `Mathlib` and `PaperLib` carriers:

1. **`r`-partite edit distance (`SimpleGraph.monoEdges`, `SimpleGraph.partiteDist`)**:
   monochromatic edges under a vertex `r`-coloring, equality between the monochromatic edge count
   and the sum of induced edge counts across color classes, equivalence between
   `G.partiteDist r ≤ k` and deleting at most `k` edges to make `G` `r`-colorable,
   `G.partiteDist r = 0 ↔ G.Colorable r`, and agreement `G.partiteDist 2 = G.bipartiteDist`.
2. **Graph blow-ups and Erdős–Győri–Simonovits symmetrization (`SimpleGraph.blowup`)**:
   blow-up compatibility with `SimpleGraph.comap Sigma.fst`, edge-count and clique-freeness
   transfer, complete multipartite graphs `(⊤ : SimpleGraph (Fin r)).blowup sizes`, and the
   Erdős–Győri–Simonovits blow-up symmetrization theorem proving that `r`-partite edit distance on
   a blow-up is achieved by a fiber-constant coloring (equivalently by a blow-up of an
   `r`-colorable subgraph).
3. **Turán number recurrences and linear/quadratic estimates**:
   the exact one-vertex recurrence `turanNumber (n + 1) r = turanNumber n r + (n - n / r)`,
   one-step and multi-step real Turán inequalities, quadratic bounds, and two-part Turán bounds.
4. **Non-vacuity witnesses**: explicit evaluations on `cycleGraph 5` and `completeGraph (Fin 4)`.

## Main declarations

- `SimpleGraph.monoEdges`, `SimpleGraph.card_monoEdges_eq_sum_induce`, `SimpleGraph.partiteDist`,
  `SimpleGraph.partiteDist_le_iff_exists_deleteEdges`,
  `SimpleGraph.partiteDist_eq_zero_iff_colorable`, `SimpleGraph.partiteDist_two_eq_bipartiteDist`.
- `SimpleGraph.blowup_eq_comap`, `SimpleGraph.two_mul_card_edgeFinset_blowup`,
  `SimpleGraph.cliqueFree_blowup_of_cliqueFree`, `SimpleGraph.exists_color_comp_card_monoEdges_le`,
  `SimpleGraph.exists_color_comp_card_monoEdges_eq_partiteDist`,
  `SimpleGraph.exists_subgraph_colorable_card_edgeFinset_sub_eq_partiteDist`.
- `SimpleGraph.turanNumber_succ`, `SimpleGraph.turanNumber_add_one_ge_real`,
  `SimpleGraph.turanNumber_sub_one_ge_real`, `SimpleGraph.turanNumber_mono_add_real`,
  `SimpleGraph.turanNumber_le_mono_add_real`, `SimpleGraph.turanNumber_ge_choose_real`,
  `SimpleGraph.turanNumber_le_add_choose_real`, `SimpleGraph.turanNumber_le_add_self`,
  `SimpleGraph.turanNumber_ge_sub_self`, `SimpleGraph.turanNumber_pred_add_mul_le`.

## References

* Dániel Korándi, Alexander Roberts, Alex Scott, *Exact stability for Tur\'an's Theorem*,
  arXiv:2004.10685 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Monochromatic Edges and `r`-Partite Edit Distance -/

section PartiteDistance

variable {V : Type*}

/-- The finset of edges of `G` whose endpoints receive the same color under `c : V → Fin r`. -/
def monoEdges [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c : V → Fin r) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e ↦ Sym2.lift ⟨fun u v ↦ decide (c u = c v),
    fun _ _ ↦ by simp [eq_comm]⟩ e)

theorem monoEdges_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c : V → Fin r) :
    G.monoEdges c = G.edgeFinset.filter (fun e ↦ Sym2.lift ⟨fun u v ↦ decide (c u = c v),
      fun _ _ ↦ by simp [eq_comm]⟩ e) :=
  rfl

@[simp, grind =]
theorem mem_monoEdges [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c : V → Fin r} {u v : V} :
    s(u, v) ∈ G.monoEdges c ↔ G.Adj u v ∧ c u = c v := by
  simp [monoEdges_def, G.mem_edgeFinset]

/-- Monochromatic edges form a subset of `G.edgeFinset`. -/
theorem monoEdges_subset_edgeFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (c : V → Fin r) :
    G.monoEdges c ⊆ G.edgeFinset :=
  Finset.filter_subset _ _

/-- The number of monochromatic edges is at most `G.edgeFinset.card`. -/
theorem card_monoEdges_le_card_edgeFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (c : V → Fin r) :
    (G.monoEdges c).card ≤ G.edgeFinset.card :=
  Finset.card_le_card (G.monoEdges_subset_edgeFinset c)

/-- Deleting the monochromatic edges of `c : V → Fin r` leaves an `r`-colorable graph. -/
theorem colorable_deleteEdges_monoEdges [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (c : V → Fin r) :
    (G.deleteEdges (G.monoEdges c : Set (Sym2 V))).Colorable r := by
  refine ⟨Coloring.mk c fun {u v} huv ↦ ?_⟩
  rw [deleteEdges_adj] at huv
  intro hcol
  exact huv.2 (Finset.mem_coe.mpr (mem_monoEdges.mpr ⟨huv.1, hcol⟩))

/-- Any edge set whose deletion admits an `r`-coloring `C` contains `G.monoEdges C`. -/
theorem monoEdges_subset_of_colorable_deleteEdges [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} {s : Finset (Sym2 V)}
    (C : (G.deleteEdges (s : Set (Sym2 V))).Coloring (Fin r)) :
    G.monoEdges C ⊆ s := by
  intro e he
  induction e using Sym2.ind with | _ u v =>
  rw [mem_monoEdges] at he
  by_contra hns
  have hadj : (G.deleteEdges (s : Set (Sym2 V))).Adj u v :=
    deleteEdges_adj.mpr ⟨he.1, hns⟩
  exact C.valid hadj he.2

/-- Double-counting formula for monochromatic edges. -/
theorem two_mul_card_monoEdges [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (c : V → Fin r) :
    2 * (G.monoEdges c).card =
      ∑ u : V, ∑ v : V, if G.Adj u v ∧ c u = c v then 1 else 0 := by
  let H : SimpleGraph V :=
    { Adj := fun u v ↦ G.Adj u v ∧ c u = c v
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun u h ↦ G.loopless.irrefl u h.1⟩ }
  have hcard : (G.monoEdges c).card = H.edgeFinset.card := by
    refine Finset.card_bij (fun e _ ↦ e) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ h) (fun e he ↦ ?_)
    · induction e using Sym2.ind with | _ u v =>
      rw [mem_monoEdges] at he
      exact H.mem_edgeFinset.mpr he
    · induction e using Sym2.ind with | _ u v =>
      rw [H.mem_edgeFinset] at he
      exact ⟨s(u, v), mem_monoEdges.mpr he, rfl⟩
  rw [hcard, ← H.sum_degrees_eq_twice_card_edges]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← H.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
  congr 1; ext v; simp [H, SimpleGraph.mem_neighborFinset]

/-- The number of monochromatic edges of `c : V → Fin r` equals the sum of internal edge counts
across the `r` color classes. -/
theorem card_monoEdges_eq_sum_induce [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (c : V → Fin r) :
    (G.monoEdges c).card =
      ∑ i : Fin r, (G.induce ({v : V | c v = i} : Set V)).edgeFinset.card := by
  classical
  have h2 :
      2 * (G.monoEdges c).card =
        2 * ∑ i : Fin r, (G.induce ({v : V | c v = i} : Set V)).edgeFinset.card := by
    rw [two_mul_card_monoEdges, Finset.mul_sum]
    have hind : ∀ i : Fin r,
        2 * (G.induce ({v : V | c v = i} : Set V)).edgeFinset.card =
          ∑ u : V, ∑ v : V,
            if G.Adj u v ∧ c u = i ∧ c v = i then 1 else 0 := fun i ↦ by
      let S : Finset V := ({v : V | c v = i} : Set V).toFinset
      have hiso : G.induce ({v : V | c v = i} : Set V) ≃g G.induce (S : Set V) :=
        ⟨Equiv.subtypeEquivRight (by simp [S]), fun {_ _} ↦ Iff.rfl⟩
      rw [hiso.card_edgeFinset_eq, ← G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce S]
      simp_rw [degreeIn_def, neighborFinsetIn_def, Finset.card_filter, S, Set.toFinset_ofPred]
      rw [Finset.sum_filter]
      conv_lhs =>
        arg 2
        ext u
        rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hcu : c u = i
      · simp only [hcu, ↓reduceIte]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases huv : G.Adj u v <;> by_cases hcv : c v = i <;> simp [huv, hcv]
      · simp [hcu]
    simp_rw [hind]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : G.Adj u v
    · by_cases hcu : c u = c v
      · have heq : (∑ i : Fin r, if G.Adj u v ∧ c u = i ∧ c v = i then 1 else 0) =
            ∑ i : Fin r, if c u = i then 1 else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : c u = i
          · simp [huv, hi, hcu.symm.trans hi]
          · simp [hi]
        rw [heq, Finset.sum_ite_eq Finset.univ (c u) (fun _ ↦ (1 : ℕ))]
        simp [huv, hcu]
      · have hzero : (∑ i : Fin r, if G.Adj u v ∧ c u = i ∧ c v = i then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun i _ ↦
            ite_eq_right_iff.mpr fun h ↦ False.elim (hcu (h.2.1.trans h.2.2.symm))
        rw [hzero]
        simp [huv, hcu]
    · simp [huv]
  omega

/-- The `r`-partite edit distance `D_r(G)`: the minimum number of edges whose deletion from `G`
produces an `r`-colorable graph. -/
noncomputable def partiteDist (G : SimpleGraph V) (r : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ s : Finset (Sym2 V),
    s.card = k ∧ (G.deleteEdges (s : Set (Sym2 V))).Colorable r}

theorem partiteDist_def (G : SimpleGraph V) (r : ℕ) :
    G.partiteDist r =
      sInf {k : ℕ | ∃ s : Finset (Sym2 V),
        s.card = k ∧ (G.deleteEdges (s : Set (Sym2 V))).Colorable r} :=
  rfl

/-- Deleting `s` edges to produce an `r`-colorable graph bounds `G.partiteDist r` by `s.card`. -/
theorem partiteDist_le_card_of_deleteEdges {G : SimpleGraph V}
    {r : ℕ} {s : Finset (Sym2 V)}
    (hcol : (G.deleteEdges (s : Set (Sym2 V))).Colorable r) :
    G.partiteDist r ≤ s.card :=
  Nat.sInf_le ⟨s, rfl, hcol⟩

/-- The `r`-partite edit distance of `G` is at most `(G.monoEdges c).card` for any `r`-coloring
`c`. -/
theorem partiteDist_le_card_monoEdges [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (c : V → Fin r) :
    G.partiteDist r ≤ (G.monoEdges c).card :=
  partiteDist_le_card_of_deleteEdges (G.colorable_deleteEdges_monoEdges c)

private lemma deleteEdges_edgeFinset_eq_bot [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.deleteEdges (G.edgeFinset : Set (Sym2 V)) = ⊥ := by
  ext u v
  simp

/-- For `r > 0`, every finite graph admits a set of `G.partiteDist r` edges whose deletion is
`r`-colorable. -/
theorem exists_deleteEdges_colorable_of_partiteDist [Finite V]
    (G : SimpleGraph V) {r : ℕ} (hr : 0 < r) :
    ∃ s : Finset (Sym2 V),
      s.card = G.partiteDist r ∧ (G.deleteEdges (s : Set (Sym2 V))).Colorable r := by
  classical
  have := Fintype.ofFinite V
  have hbot : (G.deleteEdges (G.edgeFinset : Set (Sym2 V))).Colorable r := by
    rw [deleteEdges_edgeFinset_eq_bot]
    exact ⟨Coloring.mk (fun _ ↦ ⟨0, hr⟩) (by simp)⟩
  exact Nat.sInf_mem (s := {k : ℕ | ∃ s : Finset (Sym2 V),
    s.card = k ∧ (G.deleteEdges (s : Set (Sym2 V))).Colorable r})
    ⟨G.edgeFinset.card, ⟨G.edgeFinset, rfl, hbot⟩⟩

/-- Every finite graph attains its `r`-partite edit distance (`r > 0`) on some `r`-coloring `c`
via `G.monoEdges c`. -/
theorem exists_card_monoEdges_eq_partiteDist [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 0 < r) :
    ∃ c : V → Fin r, (G.monoEdges c).card = G.partiteDist r := by
  obtain ⟨s, hscard, ⟨C⟩⟩ := G.exists_deleteEdges_colorable_of_partiteDist hr
  refine ⟨C, le_antisymm ?_ (G.partiteDist_le_card_monoEdges C)⟩
  exact hscard ▸ Finset.card_le_card (G.monoEdges_subset_of_colorable_deleteEdges C)

/-- Equivalence between `G.partiteDist r ≤ k` and having an `r`-coloring with `≤ k` monochromatic
edges (`r > 0`). -/
theorem partiteDist_le_iff_exists_monoEdges [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r k : ℕ} (hr : 0 < r) :
    G.partiteDist r ≤ k ↔ ∃ c : V → Fin r, (G.monoEdges c).card ≤ k := by
  refine ⟨fun hle ↦ ?_, fun ⟨c, hc⟩ ↦ (G.partiteDist_le_card_monoEdges c).trans hc⟩
  obtain ⟨c, hc⟩ := G.exists_card_monoEdges_eq_partiteDist hr
  exact ⟨c, hc.symm ▸ hle⟩

/-- Equivalence between `G.partiteDist r ≤ k` and deleting at most `k` edges to become
`r`-colorable (`r > 0`). -/
theorem partiteDist_le_iff_exists_deleteEdges [Finite V]
    (G : SimpleGraph V) {r k : ℕ} (hr : 0 < r) :
    G.partiteDist r ≤ k ↔
      ∃ s : Finset (Sym2 V), s.card ≤ k ∧ (G.deleteEdges (s : Set (Sym2 V))).Colorable r := by
  refine ⟨fun hle ↦ ?_, fun ⟨s, hscard, hcol⟩ ↦
    (partiteDist_le_card_of_deleteEdges hcol).trans hscard⟩
  obtain ⟨s, hscard, hcol⟩ := G.exists_deleteEdges_colorable_of_partiteDist hr
  exact ⟨s, hscard ▸ hle, hcol⟩

/-- For `r > 0`, a finite graph has `r`-partite edit distance zero iff it is `r`-colorable. -/
theorem partiteDist_eq_zero_iff_colorable [Finite V]
    (G : SimpleGraph V) {r : ℕ} (hr : 0 < r) :
    G.partiteDist r = 0 ↔ G.Colorable r := by
  rw [← Nat.le_zero, G.partiteDist_le_iff_exists_deleteEdges hr]
  refine ⟨fun ⟨s, hs0, hcol⟩ ↦ ?_, fun hcol ↦ ⟨∅, by simp, by simpa using hcol⟩⟩
  have hs_empty : s = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hs0)
  subst hs_empty
  simpa using hcol

/-- Agreement between `G.partiteDist 2` and `G.bipartiteDist`. -/
theorem partiteDist_two_eq_bipartiteDist [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.partiteDist 2 = G.bipartiteDist := by
  apply le_antisymm
  · obtain ⟨s, hscard, hbip⟩ :=
      (G.isCloseToBipartite_iff_bipartiteDist_le G.bipartiteDist).mpr le_rfl
    exact (G.partiteDist_le_iff_exists_deleteEdges zero_lt_two).mpr ⟨s, hscard, hbip⟩
  · obtain ⟨s, hscard, hcol⟩ := G.exists_deleteEdges_colorable_of_partiteDist zero_lt_two
    exact (G.isCloseToBipartite_iff_bipartiteDist_le _).mp ⟨s, hscard.le, hcol⟩

/-- Monotonicity of `partiteDist` under subgraph inclusion (`r > 0`). -/
theorem partiteDist_mono [Finite V] {G H : SimpleGraph V}
    (hle : G ≤ H) {r : ℕ} (hr : 0 < r) :
    G.partiteDist r ≤ H.partiteDist r := by
  obtain ⟨s, hscard, ⟨C⟩⟩ := H.exists_deleteEdges_colorable_of_partiteDist hr
  refine (G.partiteDist_le_iff_exists_deleteEdges hr).mpr ⟨s, hscard.le, ?_⟩
  exact ⟨C.comp (Hom.ofLE (deleteEdges_mono hle))⟩

end PartiteDistance

/-! ### 2. Graph Blow-Ups and Erdős–Győri–Simonovits Symmetrization -/

section Blowup

variable {W : Type*}

/-- Compatibility of `SimpleGraph.blowup` with `SimpleGraph.comap Sigma.fst`. -/
theorem blowup_eq_comap (H : SimpleGraph W) (sizes : W → ℕ) :
    H.blowup sizes = H.comap Sigma.fst := by
  ext _ _
  rfl

/-- Decidability instance for adjacency in `H.blowup sizes`. -/
instance instDecidableRelBlowupAdj (H : SimpleGraph W) [DecidableRel H.Adj] (sizes : W → ℕ) :
    DecidableRel (H.blowup sizes).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (H.Adj u.1 v.1))

/-- `H.blowup sizes` is a blow-up of `H` along the fiber projection `Sigma.fst`. -/
theorem blowup_isBlowupOf (H : SimpleGraph W) (sizes : W → ℕ) :
    PaperLib.SimpleGraph.IsBlowupOf (H.blowup sizes) H Sigma.fst :=
  PaperLib.SimpleGraph.isBlowupOf_iff.mpr fun _ _ ↦ Iff.rfl

/-- `H.blowup sizes` is a blow-up of `H`. -/
theorem blowup_isBlowup (H : SimpleGraph W) (sizes : W → ℕ) :
    PaperLib.SimpleGraph.IsBlowup (H.blowup sizes) H :=
  PaperLib.SimpleGraph.isBlowup_iff.mpr ⟨Sigma.fst, H.blowup_isBlowupOf sizes⟩

private lemma card_blowup_vertex [Fintype W] (sizes : W → ℕ) :
    Fintype.card (Σ w : W, Fin (sizes w)) = ∑ w : W, sizes w := by
  simp

/-- Clique-freeness transfers from a base graph `H` to any blow-up `H.blowup sizes`. -/
theorem cliqueFree_blowup_of_cliqueFree {H : SimpleGraph W} {sizes : W → ℕ} {k : ℕ}
    (hH : H.CliqueFree k) :
    (H.blowup sizes).CliqueFree k := by
  classical
  intro C hC
  have hinj : Set.InjOn Sigma.fst (C : Set (Σ w : W, Fin (sizes w))) := fun x hx y hy hxy ↦ by
    by_contra hne
    have hadj : H.Adj x.1 y.1 := hC.isClique hx hy hne
    exact H.loopless.irrefl y.1 (hxy ▸ hadj)
  refine hH (C.image Sigma.fst) ⟨fun x hx y hy hne ↦ ?_, ?_⟩
  · rw [Finset.mem_coe, Finset.mem_image] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact hC.isClique ha hb (fun hab ↦ hne (congrArg Sigma.fst hab))
  · rw [Finset.card_image_of_injOn hinj, hC.card_eq]

/-- Double-counting formula for edges of a blow-up `H.blowup sizes`. -/
theorem two_mul_card_edgeFinset_blowup [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (sizes : W → ℕ) :
    2 * (H.blowup sizes).edgeFinset.card =
      ∑ u : W, ∑ v : W, if H.Adj u v then sizes u * sizes v else 0 := by
  classical
  rw [← (H.blowup sizes).sum_degrees_eq_twice_card_edges, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hdeg : ∀ i : Fin (sizes u),
      (H.blowup sizes).degree ⟨u, i⟩ = ∑ v : W, if H.Adj u v then sizes v else 0 := fun i ↦ by
    rw [← (H.blowup sizes).card_neighborFinset_eq_degree]
    have hsub : (H.blowup sizes).neighborFinset ⟨u, i⟩ =
        (Finset.univ.filter (H.Adj u)).sigma (fun _ ↦ Finset.univ) := by
      ext ⟨v, j⟩
      simp [SimpleGraph.mem_neighborFinset]
    rw [hsub, Finset.card_sigma, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : H.Adj u v <;> simp [huv]
  simp_rw [hdeg, Finset.sum_const, Finset.card_fin, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs <;> simp

/-- Complete `r`-partite graphs `(⊤ : SimpleGraph (Fin r)).blowup sizes` have at most
`turanNumber (∑ i, sizes i) r` edges. -/
theorem card_edgeFinset_blowup_top_le_turanNumber {r : ℕ} (sizes : Fin r → ℕ) :
    ((⊤ : SimpleGraph (Fin r)).blowup sizes).edgeFinset.card ≤
      turanNumber (∑ i : Fin r, sizes i) r := by
  have hcol : ((⊤ : SimpleGraph (Fin r)).blowup sizes).Colorable r :=
    ⟨Coloring.mk Sigma.fst fun {u v} huv ↦ huv⟩
  have hcf : ((⊤ : SimpleGraph (Fin r)).blowup sizes).CliqueFree (r + 1) :=
    hcol.cliqueFree (Nat.lt_succ_self r)
  simpa using hcf.card_edgeFinset_le

private noncomputable def symmetrizeStep [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (sizes : W → ℕ) {r : ℕ} (hr : 0 < r)
    (w₀ : W) (c : (Σ w : W, Fin (sizes w)) → Fin r) : Fin r :=
  if hpos : 0 < sizes w₀ then
    c ⟨w₀, Classical.choose (Finset.univ.exists_min_image
      (fun i : Fin (sizes w₀) ↦
        ∑ v : (Σ w : W, Fin (sizes w)),
          if v.1 ≠ w₀ ∧ H.Adj w₀ v.1 ∧ c ⟨w₀, i⟩ = c v then 1 else 0)
      ⟨⟨0, hpos⟩, Finset.mem_univ _⟩)⟩
  else
    ⟨0, hr⟩

private lemma card_monoEdges_replaceFiber_le [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (sizes : W → ℕ) {r : ℕ} (hr : 0 < r)
    (w₀ : W) (c : (Σ w : W, Fin (sizes w)) → Fin r) :
    let r₀ := symmetrizeStep H sizes hr w₀ c
    let c' : (Σ w : W, Fin (sizes w)) → Fin r :=
      fun u ↦ if u.1 = w₀ then r₀ else c u
    ((H.blowup sizes).monoEdges c').card ≤ ((H.blowup sizes).monoEdges c).card := by
  classical
  intro r₀ c'
  set G := H.blowup sizes
  have h2 : 2 * (G.monoEdges c').card ≤ 2 * (G.monoEdges c).card := by
    rw [G.two_mul_card_monoEdges, G.two_mul_card_monoEdges]
    let f : Fin r → ℕ := fun col ↦
      ∑ v : (Σ w : W, Fin (sizes w)),
        if v.1 ≠ w₀ ∧ H.Adj w₀ v.1 ∧ col = c v then 1 else 0
    have hpartU : ∀ g : (Σ w : W, Fin (sizes w)) → ℕ,
        (∑ u : (Σ w : W, Fin (sizes w)), g u) =
          (∑ u ∈ Finset.univ.filter (fun x : (Σ w : W, Fin (sizes w)) ↦ x.1 ≠ w₀), g u) +
          ∑ i : Fin (sizes w₀), g ⟨w₀, i⟩ := fun g ↦ by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun x : (Σ w : W, Fin (sizes w)) ↦ x.1 ≠ w₀)]
      congr 1
      have hfilt : (Finset.univ : Finset (Σ w : W, Fin (sizes w))).filter
          (fun x ↦ ¬ x.1 ≠ w₀) =
          (Finset.univ.filter (fun w : W ↦ w = w₀)).sigma (fun _ ↦ Finset.univ) := by
        ext ⟨w, i⟩
        simp
      rw [hfilt, Finset.sum_sigma, Finset.filter_eq' Finset.univ w₀,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Finset.mem_univ w₀))), Finset.sum_singleton]
    have hsplit : ∀ colFn : (Σ w : W, Fin (sizes w)) → Fin r,
        (∑ u : (Σ w : W, Fin (sizes w)), ∑ v : (Σ w : W, Fin (sizes w)),
          if G.Adj u v ∧ colFn u = colFn v then 1 else 0) =
        (∑ u ∈ Finset.univ.filter (fun x : (Σ w : W, Fin (sizes w)) ↦ x.1 ≠ w₀),
          ∑ v ∈ Finset.univ.filter (fun x : (Σ w : W, Fin (sizes w)) ↦ x.1 ≠ w₀),
            if G.Adj u v ∧ colFn u = colFn v then 1 else 0) +
        2 * ∑ i : Fin (sizes w₀),
          ∑ v ∈ Finset.univ.filter (fun x : (Σ w : W, Fin (sizes w)) ↦ x.1 ≠ w₀),
            if H.Adj w₀ v.1 ∧ colFn ⟨w₀, i⟩ = colFn v then 1 else 0 := fun colFn ↦ by
      rw [hpartU]
      have hrest :
          (∑ u ∈ Finset.univ.filter (fun x : (Σ w : W, Fin (sizes w)) ↦ x.1 ≠ w₀),
            ∑ v : (Σ w : W, Fin (sizes w)),
              if G.Adj u v ∧ colFn u = colFn v then 1 else 0) =
          (∑ u ∈ Finset.univ.filter (fun x : (Σ w : W, Fin (sizes w)) ↦ x.1 ≠ w₀),
            ∑ v ∈ Finset.univ.filter (fun x : (Σ w : W, Fin (sizes w)) ↦ x.1 ≠ w₀),
              if G.Adj u v ∧ colFn u = colFn v then 1 else 0) +
          ∑ i : Fin (sizes w₀),
            ∑ v ∈ Finset.univ.filter (fun x : (Σ w : W, Fin (sizes w)) ↦ x.1 ≠ w₀),
              if H.Adj w₀ v.1 ∧ colFn ⟨w₀, i⟩ = colFn v then 1 else 0 := by
        simp_rw [hpartU]
        rw [Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
        simp [G, H.adj_comm, eq_comm]
      have hfib :
          (∑ i : Fin (sizes w₀), ∑ v : (Σ w : W, Fin (sizes w)),
            if G.Adj ⟨w₀, i⟩ v ∧ colFn ⟨w₀, i⟩ = colFn v then 1 else 0) =
          ∑ i : Fin (sizes w₀),
            ∑ v ∈ Finset.univ.filter (fun x : (Σ w : W, Fin (sizes w)) ↦ x.1 ≠ w₀),
              if H.Adj w₀ v.1 ∧ colFn ⟨w₀, i⟩ = colFn v then 1 else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hpartU]
        have h0 : (∑ j : Fin (sizes w₀),
            if G.Adj ⟨w₀, i⟩ ⟨w₀, j⟩ ∧ colFn ⟨w₀, i⟩ = colFn ⟨w₀, j⟩ then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by simp [G]
        rw [h0, add_zero]
        refine Finset.sum_congr rfl fun v _ ↦ by simp [G]
      rw [hrest, hfib]
      omega
    rw [hsplit c', hsplit c]
    have hsame :
        (∑ u ∈ Finset.univ.filter (fun x : (Σ w : W, Fin (sizes w)) ↦ x.1 ≠ w₀),
          ∑ v ∈ Finset.univ.filter (fun x : (Σ w : W, Fin (sizes w)) ↦ x.1 ≠ w₀),
            if G.Adj u v ∧ c' u = c' v then 1 else 0) =
        (∑ u ∈ Finset.univ.filter (fun x : (Σ w : W, Fin (sizes w)) ↦ x.1 ≠ w₀),
          ∑ v ∈ Finset.univ.filter (fun x : (Σ w : W, Fin (sizes w)) ↦ x.1 ≠ w₀),
            if G.Adj u v ∧ c u = c v then 1 else 0) := by
      refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
      have hu' : u.1 ≠ w₀ := (Finset.mem_filter.mp hu).2
      have hv' : v.1 ≠ w₀ := (Finset.mem_filter.mp hv).2
      simp [c', hu', hv']
    rw [hsame]
    refine Nat.add_le_add_left (Nat.mul_le_mul_left 2 ?_) _
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi_pos : 0 < sizes w₀ := Fin.pos i
    have hc'i : c' ⟨w₀, i⟩ = r₀ := by simp [c']
    rw [hc'i]
    have h1 : (∑ v ∈ Finset.univ.filter (fun x : (Σ w : W, Fin (sizes w)) ↦ x.1 ≠ w₀),
        if H.Adj w₀ v.1 ∧ r₀ = c' v then 1 else 0) = f r₀ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : v.1 ≠ w₀ <;> simp [hv, c']
    have h2' : (∑ v ∈ Finset.univ.filter (fun x : (Σ w : W, Fin (sizes w)) ↦ x.1 ≠ w₀),
        if H.Adj w₀ v.1 ∧ c ⟨w₀, i⟩ = c v then 1 else 0) = f (c ⟨w₀, i⟩) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : v.1 ≠ w₀ <;> simp [hv]
    rw [h1, h2']
    simp only [r₀, symmetrizeStep, hi_pos, ↓reduceDIte]
    exact (Classical.choose_spec (Finset.univ.exists_min_image
      (fun j : Fin (sizes w₀) ↦ f (c ⟨w₀, j⟩))
      ⟨⟨0, hi_pos⟩, Finset.mem_univ _⟩)).2 i (Finset.mem_univ i)
  dsimp [G] at h2
  omega

/-- **Erdős–Győri–Simonovits blow-up symmetrization theorem (coloring form).** For any finite
graph `H` on `W`, fiber sizes `sizes : W → ℕ`, and `r > 0`, any `r`-coloring of `H.blowup sizes`
can be replaced by a fiber-constant coloring `c₀ ∘ Sigma.fst` without increasing the number of
monochromatic edges. -/
theorem exists_color_comp_card_monoEdges_le [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (sizes : W → ℕ) {r : ℕ} (hr : 0 < r)
    (c : (Σ w : W, Fin (sizes w)) → Fin r) :
    ∃ c₀ : W → Fin r,
      ((H.blowup sizes).monoEdges (c₀ ∘ Sigma.fst)).card ≤
        ((H.blowup sizes).monoEdges c).card := by
  classical
  have hinv : ∀ S : Finset W,
      ∃ c' : (Σ w : W, Fin (sizes w)) → Fin r,
        (∀ w ∈ S, ∃ col : Fin r, ∀ i : Fin (sizes w), c' ⟨w, i⟩ = col) ∧
        ((H.blowup sizes).monoEdges c').card ≤ ((H.blowup sizes).monoEdges c).card := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨c, fun _ hw ↦ (Finset.notMem_empty _ hw).elim, le_rfl⟩
    | insert w₀ S hw₀ ih =>
      obtain ⟨c₁, hconst, hle⟩ := ih
      let r₀ := symmetrizeStep H sizes hr w₀ c₁
      let c₂ : (Σ w : W, Fin (sizes w)) → Fin r :=
        fun u ↦ if u.1 = w₀ then r₀ else c₁ u
      refine ⟨c₂, fun w hw ↦ ?_, (card_monoEdges_replaceFiber_le H sizes hr w₀ c₁).trans hle⟩
      rcases Finset.mem_insert.mp hw with rfl | hwS
      · exact ⟨r₀, fun i ↦ by simp [c₂]⟩
      · obtain ⟨col, hcol⟩ := hconst w hwS
        have hne : w ≠ w₀ := fun h ↦ hw₀ (h ▸ hwS)
        exact ⟨col, fun i ↦ by simp [c₂, hne, hcol i]⟩
  obtain ⟨c', hconst, hle⟩ := hinv Finset.univ
  choose c₀ hc₀ using fun w ↦ hconst w (Finset.mem_univ w)
  have hfun : c' = c₀ ∘ Sigma.fst := by
    funext x
    rcases x with ⟨w, i⟩
    exact hc₀ w i
  exact ⟨c₀, hfun ▸ hle⟩

/-- On any blow-up `H.blowup sizes`, the `r`-partite edit distance (`r > 0`) is attained by a
fiber-constant coloring `c₀ ∘ Sigma.fst`. -/
theorem exists_color_comp_card_monoEdges_eq_partiteDist [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (sizes : W → ℕ) {r : ℕ} (hr : 0 < r) :
    ∃ c₀ : W → Fin r,
      ((H.blowup sizes).monoEdges (c₀ ∘ Sigma.fst)).card = (H.blowup sizes).partiteDist r := by
  classical
  obtain ⟨c, hc⟩ := (H.blowup sizes).exists_card_monoEdges_eq_partiteDist hr
  obtain ⟨c₀, hle⟩ := exists_color_comp_card_monoEdges_le H sizes hr c
  refine ⟨c₀, le_antisymm ?_ ((H.blowup sizes).partiteDist_le_card_monoEdges _)⟩
  rw [← hc]
  exact hle

/-- **Erdős–Győri–Simonovits blow-up symmetrization theorem (subgraph form).** For any finite
graph `H` on `W`, fiber sizes `sizes : W → ℕ`, and `r > 0`, there is an `r`-colorable subgraph
`H' ≤ H` whose blow-up realizes `(H.blowup sizes).partiteDist r` via edge deletion. -/
theorem exists_subgraph_colorable_card_edgeFinset_sub_eq_partiteDist [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (sizes : W → ℕ) {r : ℕ} (hr : 0 < r) :
    ∃ (H' : SimpleGraph W) (_ : DecidableRel H'.Adj),
      H' ≤ H ∧ H'.Colorable r ∧
      (H.blowup sizes).partiteDist r =
        (H.blowup sizes).edgeFinset.card - (H'.blowup sizes).edgeFinset.card := by
  classical
  obtain ⟨c₀, hc₀⟩ := exists_color_comp_card_monoEdges_eq_partiteDist H sizes hr
  let H' : SimpleGraph W :=
    { Adj := fun u v ↦ H.Adj u v ∧ c₀ u ≠ c₀ v
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun u h ↦ H.loopless.irrefl u h.1⟩ }
  have hle : H' ≤ H := fun _ _ h ↦ h.1
  have hcol : H'.Colorable r := ⟨Coloring.mk c₀ fun {_ _} h ↦ h.2⟩
  have hsub : (H'.blowup sizes).edgeFinset ⊆ (H.blowup sizes).edgeFinset :=
    edgeFinset_mono fun _ _ h ↦ hle h
  have hsdiff :
      (H.blowup sizes).edgeFinset \ (H'.blowup sizes).edgeFinset =
        (H.blowup sizes).monoEdges (c₀ ∘ Sigma.fst) := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeFinset, mem_edgeSet, mem_edgeSet,
      mem_monoEdges, blowup_adj, blowup_adj]
    simp only [H', Function.comp_apply]
    tauto
  refine ⟨H', inferInstance, hle, hcol, ?_⟩
  rw [← Finset.card_sdiff_of_subset hsub, hsdiff, hc₀]

end Blowup

/-! ### 3. Turán Number Recurrences and Linear/Quadratic Bounds -/

section TuranRecurrences

private lemma card_filter_lt_mod_eq (n r : ℕ) (hr : 0 < r) :
    ((Finset.range n).filter fun v ↦ v % r = n % r).card = n / r := by
  rw [← Finset.card_range (n / r)]
  refine Finset.card_bij' (fun v _ ↦ v / r) (fun k _ ↦ k * r + n % r)
    (fun v hv ↦ ?_) (fun k hk ↦ ?_) (fun v hv ↦ ?_) (fun k _ ↦ ?_)
  · rw [Finset.mem_filter, Finset.mem_range] at hv
    rw [Finset.mem_range]
    have h1 : v = (v / r) * r + v % r := (Nat.div_add_mod' v r).symm
    have h2 : n = (n / r) * r + n % r := (Nat.div_add_mod' n r).symm
    rw [hv.2] at h1
    nlinarith
  · rw [Finset.mem_range] at hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
    · have h2 : n = (n / r) * r + n % r := (Nat.div_add_mod' n r).symm
      nlinarith
    · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt n hr)]
  · rw [Finset.mem_filter] at hv
    have h1 : v = (v / r) * r + v % r := (Nat.div_add_mod' v r).symm
    rw [hv.2] at h1
    exact h1.symm
  · rw [mul_comm k r, Nat.mul_add_div hr, Nat.div_eq_of_lt (Nat.mod_lt n hr), add_zero]

/-- **Exact one-vertex Turán recurrence.** For every `n : ℕ` and `r > 0`,
`turanNumber (n + 1) r = turanNumber n r + (n - n / r)`. -/
theorem turanNumber_succ (n r : ℕ) (hr : 0 < r) :
    turanNumber (n + 1) r = turanNumber n r + (n - n / r) := by
  change (turanGraph (n + 1) r).edgeFinset.card = (turanGraph n r).edgeFinset.card + (n - n / r)
  have h2 :
      2 * (turanGraph (n + 1) r).edgeFinset.card =
        2 * (turanGraph n r).edgeFinset.card + 2 * (n - n / r) := by
    rw [← (turanGraph (n + 1) r).sum_degrees_eq_twice_card_edges,
      ← (turanGraph n r).sum_degrees_eq_twice_card_edges]
    simp_rw [degree, neighborFinset_eq_filter, card_filter, turanGraph_adj]
    have houter1 :
        (∑ v : Fin (n + 1), ∑ w : Fin (n + 1), if (v : ℕ) % r ≠ (w : ℕ) % r then 1 else 0) =
          ∑ v ∈ Finset.range (n + 1), ∑ w ∈ Finset.range (n + 1),
            if v % r ≠ w % r then 1 else 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun v ↦
        ∑ w : Fin (n + 1), if v % r ≠ (w : ℕ) % r then 1 else 0) (n + 1)]
      refine Finset.sum_congr rfl fun v _ ↦
        Fin.sum_univ_eq_sum_range (fun w ↦ if v % r ≠ w % r then 1 else 0) (n + 1)
    have houter2 :
        (∑ v : Fin n, ∑ w : Fin n, if (v : ℕ) % r ≠ (w : ℕ) % r then 1 else 0) =
          ∑ v ∈ Finset.range n, ∑ w ∈ Finset.range n, if v % r ≠ w % r then 1 else 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun v ↦
        ∑ w : Fin n, if v % r ≠ (w : ℕ) % r then 1 else 0) n]
      refine Finset.sum_congr rfl fun v _ ↦
        Fin.sum_univ_eq_sum_range (fun w ↦ if v % r ≠ w % r then 1 else 0) n
    rw [houter1, houter2]
    have hsplit : ∀ v ∈ Finset.range (n + 1),
        (∑ w ∈ Finset.range (n + 1), if v % r ≠ w % r then 1 else 0) =
        (∑ w ∈ Finset.range n, if v % r ≠ w % r then 1 else 0) +
          (if v % r ≠ n % r then 1 else 0) := fun v _ ↦ Finset.sum_range_succ _ n
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_range_succ,
      Finset.sum_range_succ]
    have hdiag : (if n % r ≠ n % r then (1 : ℕ) else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ False.elim (h rfl)
    rw [hdiag, add_zero]
    have hrow :
        (∑ v ∈ Finset.range n, if v % r ≠ n % r then 1 else 0) = n - n / r := by
      rw [← Finset.card_filter]
      have hpart :
          (Finset.range n).filter (fun v ↦ v % r ≠ n % r) =
            Finset.range n \ (Finset.range n).filter (fun v ↦ v % r = n % r) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range]; tauto
      rw [hpart, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_range,
        card_filter_lt_mod_eq n r hr]
    have hcol :
        (∑ w ∈ Finset.range n, if n % r ≠ w % r then 1 else 0) = n - n / r := by
      have hcomm : (∑ w ∈ Finset.range n, if n % r ≠ w % r then 1 else 0) =
          ∑ w ∈ Finset.range n, if w % r ≠ n % r then 1 else 0 :=
        Finset.sum_congr rfl fun w _ ↦ by simp [ne_comm]
      rw [hcomm, hrow]
    rw [hrow, hcol]
    omega
  omega

/-- One-step lower bound for `turanNumber (n + 1) r` over `ℝ` (`r > 0`). -/
theorem turanNumber_add_one_ge_real (n r : ℕ) (hr : 0 < r) :
    (turanNumber n r : ℝ) + ((r : ℝ) - 1) / (r : ℝ) * (n : ℝ) ≤ turanNumber (n + 1) r := by
  have hsucc := turanNumber_succ n r hr
  have hle : n / r ≤ n := Nat.div_le_self n r
  have h1 :
      (turanNumber (n + 1) r : ℝ) = (turanNumber n r : ℝ) + ((n : ℝ) - ((n / r : ℕ) : ℝ)) := by
    exact_mod_cast (by rw [hsucc, Nat.cast_add, Nat.cast_sub hle] :
      ((turanNumber (n + 1) r : ℕ) : ℝ) =
        (turanNumber n r : ℝ) + ((n : ℝ) - ((n / r : ℕ) : ℝ)))
  have hdiv : ((n / r : ℕ) : ℝ) ≤ (n : ℝ) / (r : ℝ) :=
    Nat.cast_div_le
  have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
  rw [h1]
  have hring : ((r : ℝ) - 1) / (r : ℝ) * (n : ℝ) = (n : ℝ) - (n : ℝ) / (r : ℝ) := by
    field_simp [hr_ne]
  linarith

/-- One-step upper bound for `turanNumber (n + 1) r` over `ℝ` (`r > 0`). -/
theorem turanNumber_add_one_le_real (n r : ℕ) (hr : 0 < r) :
    (turanNumber (n + 1) r : ℝ) ≤
      (turanNumber n r : ℝ) + ((r : ℝ) - 1) / (r : ℝ) * ((n : ℝ) + 1) := by
  have hsucc := turanNumber_succ n r hr
  have hle : n / r ≤ n := Nat.div_le_self n r
  have h1 :
      (turanNumber (n + 1) r : ℝ) = (turanNumber n r : ℝ) + ((n : ℝ) - ((n / r : ℕ) : ℝ)) := by
    exact_mod_cast (by rw [hsucc, Nat.cast_add, Nat.cast_sub hle] :
      ((turanNumber (n + 1) r : ℕ) : ℝ) =
        (turanNumber n r : ℝ) + ((n : ℝ) - ((n / r : ℕ) : ℝ)))
  have hmod : n = r * (n / r) + n % r := (Nat.div_add_mod n r).symm
  have hrem : n % r ≤ r - 1 := Nat.le_pred_of_lt (Nat.mod_lt n hr)
  have hmul : r * (n - n / r) ≤ (r - 1) * (n + 1) := by
    have hmul_eq : r * (n - n / r) = r * n - r * (n / r) := Nat.mul_sub r n (n / r)
    rw [hmul_eq]
    generalize n / r = q at hle hmod ⊢
    generalize n % r = s at hrem hmod ⊢
    have h1r : 1 ≤ r := hr
    have hsub1 : r * q ≤ r * n := Nat.mul_le_mul_left r hle
    have hmodZ : (n : ℤ) = (r : ℤ) * (q : ℤ) + (s : ℤ) := by exact_mod_cast hmod
    have hremZ : (s : ℤ) ≤ (r : ℤ) - 1 := by omega
    have hlhs : (r : ℤ) * (n : ℤ) - (r : ℤ) * (q : ℤ) =
        (r : ℤ) * ((r : ℤ) - 1) * (q : ℤ) + (r : ℤ) * (s : ℤ) := by
      rw [hmodZ]; ring
    have hrhs : ((r : ℤ) - 1) * ((n : ℤ) + 1) =
        (r : ℤ) * ((r : ℤ) - 1) * (q : ℤ) + ((r : ℤ) - 1) * (s : ℤ) + ((r : ℤ) - 1) := by
      rw [hmodZ]; ring
    zify [hsub1, h1r]
    linarith
  have hmul_real :
      (r : ℝ) * ((n : ℝ) - ((n / r : ℕ) : ℝ)) ≤ ((r : ℝ) - 1) * ((n : ℝ) + 1) := by
    have hleR : ((r * (n - n / r) : ℕ) : ℝ) ≤ (((r - 1) * (n + 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hmul
    push_cast [hle, hr] at hleR
    exact hleR
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hdiv : (n : ℝ) - ((n / r : ℕ) : ℝ) ≤ ((r : ℝ) - 1) / (r : ℝ) * ((n : ℝ) + 1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀' hr_pos]
    exact hmul_real
  linarith

/-- One-step lower bound for `turanNumber (n - 1) r` over `ℝ` (`r > 0`, `n ≥ 1`). -/
theorem turanNumber_sub_one_ge_real {n r : ℕ} (hr : 0 < r) (hn : 1 ≤ n) :
    (turanNumber n r : ℝ) - ((r : ℝ) - 1) / (r : ℝ) * (n : ℝ) ≤ turanNumber (n - 1) r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hle := turanNumber_add_one_le_real m r hr
  rw [Nat.add_sub_cancel m 1]
  push_cast at hle ⊢
  linarith

/-- Multi-step Turán lower bound: for `m ≤ n` and `r > 0`,
`t_r(m) + ((r - 1) / r) * m * (n - m) ≤ t_r(n)`. -/
theorem turanNumber_mono_add_real {m n r : ℕ} (hr : 0 < r) (hmn : m ≤ n) :
    (turanNumber m r : ℝ) + ((r : ℝ) - 1) / (r : ℝ) * (m : ℝ) * ((n : ℝ) - (m : ℝ)) ≤
      turanNumber n r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := turanNumber_add_one_ge_real (m + k) r hr
    have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have ih' := ih (by omega)
    push_cast at ih' hstep ⊢
    field_simp [hr_ne] at ih' hstep ⊢
    ring_nf at ih' hstep ⊢
    nlinarith

/-- Multi-step Turán upper bound: for `m ≤ n` and `r > 0`,
`t_r(n) ≤ t_r(m) + ((r - 1) / r) * n * (n - m)`. -/
theorem turanNumber_le_mono_add_real {m n r : ℕ} (hr : 0 < r) (hmn : m ≤ n) :
    (turanNumber n r : ℝ) ≤
      (turanNumber m r : ℝ) + ((r : ℝ) - 1) / (r : ℝ) * (n : ℝ) * ((n : ℝ) - (m : ℝ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := turanNumber_add_one_le_real (m + k) r hr
    have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have ih' := ih (by omega)
    push_cast at ih' hstep ⊢
    field_simp [hr_ne] at ih' hstep ⊢
    ring_nf at ih' hstep ⊢
    nlinarith

/-- Quadratic lower bound `((r - 1) / r) * (n * (n - 1) / 2) ≤ t_r(n)` for `r > 0`. -/
theorem turanNumber_ge_choose_real (n r : ℕ) (hr : 0 < r) :
    ((r : ℝ) - 1) / (r : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) / 2) ≤ turanNumber n r := by
  induction n with
  | zero =>
    have h0 : turanNumber 0 r = 0 := by
      change (turanGraph 0 r).edgeFinset.card = 0
      simp [Finset.eq_empty_of_isEmpty]
    simp [h0]
  | succ n ih =>
    have hstep := turanNumber_add_one_ge_real n r hr
    have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
    push_cast at ih hstep ⊢
    field_simp [hr_ne] at ih hstep ⊢
    ring_nf at ih hstep ⊢
    nlinarith

/-- Quadratic upper bound `t_r(n) ≤ ((r - 1) / r) * (n * (n + 1) / 2)` for `r > 0`. -/
theorem turanNumber_le_add_choose_real (n r : ℕ) (hr : 0 < r) :
    (turanNumber n r : ℝ) ≤ ((r : ℝ) - 1) / (r : ℝ) * ((n : ℝ) * ((n : ℝ) + 1) / 2) := by
  induction n with
  | zero =>
    have h0 : turanNumber 0 r = 0 := by
      change (turanGraph 0 r).edgeFinset.card = 0
      simp [Finset.eq_empty_of_isEmpty]
    simp [h0]
  | succ n ih =>
    have hstep := turanNumber_add_one_le_real n r hr
    have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
    push_cast at ih hstep ⊢
    field_simp [hr_ne] at ih hstep ⊢
    ring_nf at ih hstep ⊢
    nlinarith

/-- Linear-error upper bound `t_r(n) ≤ (1 - 1/r) * n² / 2 + n` for `r > 0`. -/
theorem turanNumber_le_add_self (n r : ℕ) (hr : 0 < r) :
    (turanNumber n r : ℝ) ≤ (1 - 1 / (r : ℝ)) * (n : ℝ) ^ 2 / 2 + (n : ℝ) := by
  have h := card_edgeFinset_turanGraph_le_real n r hr
  change (turanNumber n r : ℝ) ≤ (1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2) at h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- Linear-error lower bound `(1 - 1/r) * n² / 2 - n ≤ t_r(n)` for `r > 0`. -/
theorem turanNumber_ge_sub_self (n r : ℕ) (hr : 0 < r) :
    (1 - 1 / (r : ℝ)) * (n : ℝ) ^ 2 / 2 - (n : ℝ) ≤ turanNumber n r := by
  have h := turanNumber_ge_choose_real n r hr
  have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  field_simp [hr_ne] at h ⊢
  nlinarith

/-- Joining `turanGraph d r` with `n - d` isolated vertices gives
`t_r(d) + (n - d) * d ≤ t_{r+1}(n)` for all `d ≤ n` and `r > 0`. -/
theorem turanNumber_pred_add_mul_le {d n r : ℕ} (hr : 0 < r) (hd : d ≤ n) :
    turanNumber d r + (n - d) * d ≤ turanNumber n (r + 1) := by
  classical
  let G : SimpleGraph (Fin d ⊕ Fin (n - d)) :=
    { Adj := Sum.elim (fun u ↦ Sum.elim (fun v ↦ (turanGraph d r).Adj u v) (fun _ ↦ True))
        (fun _ ↦ Sum.elim (fun _ ↦ True) (fun _ ↦ False))
      symm := ⟨by
        rintro (u | u) (v | v) huv
        · exact huv.symm
        · trivial
        · trivial
        · exact huv⟩
      loopless := ⟨by
        rintro (u | u) huv
        · exact (turanGraph d r).loopless.irrefl u huv
        · exact huv⟩ }
  have hcol : G.Colorable (r + 1) := by
    refine ⟨Coloring.mk
      (Sum.elim (fun v ↦ ⟨v.val % r, (Nat.mod_lt _ hr).trans (Nat.lt_succ_self r)⟩)
        (fun _ ↦ Fin.last r)) ?_⟩
    rintro (u | u) (v | v) huv
    · simp only [G, Sum.elim_inl] at huv
      intro heq
      exact huv (Fin.ext_iff.mp heq)
    · exact Fin.castSucc_ne_last ⟨u.val % r, Nat.mod_lt _ hr⟩
    · exact (Fin.castSucc_ne_last ⟨v.val % r, Nat.mod_lt _ hr⟩).symm
    · exact False.elim huv
  have hcf : G.CliqueFree (r + 2) := hcol.cliqueFree (Nat.lt_succ_self (r + 1))
  have hle := hcf.card_edgeFinset_le
  have hcardV : Fintype.card (Fin d ⊕ Fin (n - d)) = n := by
    simp [Nat.add_sub_of_le hd]
  have hedge : 2 * G.edgeFinset.card = 2 * (turanNumber d r + (n - d) * d) := by
    rw [← G.sum_degrees_eq_twice_card_edges, Fintype.sum_sum_type]
    have hL : ∑ u : Fin d, G.degree (Sum.inl u) =
        (∑ u : Fin d, (turanGraph d r).degree u) + d * (n - d) := by
      have hdegL : ∀ u : Fin d, G.degree (Sum.inl u) = (turanGraph d r).degree u + (n - d) :=
        fun u ↦ by
          rw [← G.card_neighborFinset_eq_degree, ← (turanGraph d r).card_neighborFinset_eq_degree]
          have hmap : G.neighborFinset (Sum.inl u) =
              ((turanGraph d r).neighborFinset u).map Function.Embedding.inl ∪
                (Finset.univ : Finset (Fin (n - d))).map Function.Embedding.inr := by
            ext (v | v) <;> simp [G, SimpleGraph.mem_neighborFinset]
          rw [hmap, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map,
            Finset.card_univ, Fintype.card_fin]
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rw [Finset.mem_map] at hx1 hx2
          obtain ⟨_, _, rfl⟩ := hx1
          obtain ⟨_, _, h⟩ := hx2
          exact Sum.inr_ne_inl h
      simp_rw [hdegL, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    have hR : ∑ _u : Fin (n - d), G.degree (Sum.inr _u) = (n - d) * d := by
      have hdegR : ∀ u : Fin (n - d), G.degree (Sum.inr u) = d := fun u ↦ by
        rw [← G.card_neighborFinset_eq_degree]
        have hmap : G.neighborFinset (Sum.inr u) =
            (Finset.univ : Finset (Fin d)).map Function.Embedding.inl := by
          ext (v | v) <;> simp [G, SimpleGraph.mem_neighborFinset]
        rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      simp_rw [hdegR, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hT : ∑ u : Fin d, (turanGraph d r).degree u = 2 * turanNumber d r :=
      (turanGraph d r).sum_degrees_eq_twice_card_edges
    rw [hL, hR, hT]
    ring
  rw [hcardV] at hle
  omega

end TuranRecurrences

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- `cycleGraph 5` has `2`-partite edit distance `1` (matching `bipartiteDist`). -/
theorem partiteDist_cycleGraph_five : (cycleGraph 5).partiteDist 2 = 1 := by
  rw [partiteDist_two_eq_bipartiteDist]
  have h1 : (cycleGraph 5).bipartiteDist ≤ 1 :=
    ((cycleGraph 5).isCloseToBipartite_iff_bipartiteDist_le 1).mp isCloseToBipartite_witness_pos
  have h2 : ¬ (cycleGraph 5).bipartiteDist ≤ 0 := fun h ↦
    isCloseToBipartite_witness_neg
      (((cycleGraph 5).isCloseToBipartite_iff_bipartiteDist_le 0).mpr h)
  omega

/-- `completeGraph (Fin 4)` has `3`-partite edit distance `1`. -/
theorem partiteDist_top_fin_four : (⊤ : SimpleGraph (Fin 4)).partiteDist 3 = 1 := by
  apply le_antisymm
  · let c : Fin 4 → Fin 3 := ![0, 1, 2, 0]
    have hle := (⊤ : SimpleGraph (Fin 4)).partiteDist_le_card_monoEdges c
    have hcard : ((⊤ : SimpleGraph (Fin 4)).monoEdges c).card = 1 := by
      have heq : (⊤ : SimpleGraph (Fin 4)).monoEdges c = {s(0, 3)} := by
        ext e
        induction e using Sym2.ind with | _ u v =>
        fin_cases u <;> fin_cases v <;> simp [c, Sym2.eq_swap]
      rw [heq, Finset.card_singleton]
    exact hcard ▸ hle
  · obtain ⟨c, hc⟩ :=
      (⊤ : SimpleGraph (Fin 4)).exists_card_monoEdges_eq_partiteDist (r := 3) (by decide)
    rw [← hc]
    obtain ⟨u, v, huv, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simp)
    exact Finset.card_pos.mpr ⟨s(u, v), mem_monoEdges.mpr ⟨huv, heq⟩⟩

end Witnesses

end SimpleGraph
