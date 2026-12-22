module

public import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith

/-!
# Extremal Non-Hamiltonian Graphs with Given Minimum Degree

This module determines the exact maximum number of edges in a graph of order $n$ and prescribed
minimum degree $\delta$ that contains no Hamiltonian cycle or no Hamiltonian path (Erdős 1962,
Bollobás), derives the $2n$-vertex $\delta = n - 1$ extremal bound $\frac{3n(n-1)}{2} + 1$, and
establishes the sharpness of Chvátal's degree-sequence condition for Hamiltonian paths.

## Main declarations

* `SimpleGraph.maxEdgesNoHamiltonCycle`, `SimpleGraph.maxEdgesNoHamiltonCycle_def`:
  exact extremal edge function for non-Hamiltonian graphs of order $n$ and minimum degree $\delta$.
* `SimpleGraph.maxEdgesNoHamiltonPath`, `SimpleGraph.maxEdgesNoHamiltonPath_def`:
  exact extremal edge function for graphs of order $n$ and minimum degree $\delta$ without a
  Hamiltonian path.
* `SimpleGraph.card_edgeFinset_le_maxEdgesNoHamiltonCycle`,
  `SimpleGraph.isGreatest_card_edgeFinset_not_isHamiltonian_minDegree`:
  Erdős's 1962 theorem for non-Hamiltonian graphs with prescribed minimum degree $\delta$.
* `SimpleGraph.card_edgeFinset_le_maxEdgesNoHamiltonPath`,
  `SimpleGraph.isGreatest_card_edgeFinset_not_hasHamiltonianPath_minDegree`:
  corresponding exact extremal theorem for graphs without a Hamiltonian path.
* `SimpleGraph.isGreatest_card_edgeFinset_not_isHamiltonian_two_mul`:
  for $n \ge 2$, the maximum number of edges in a non-Hamiltonian graph on $2n$ vertices with
  minimum degree $n - 1$ is $\frac{3n(n - 1)}{2} + 1$.
* `SimpleGraph.exists_graph_not_hasHamiltonianPath_of_chvatal_failure`:
  sharpness of Chvátal's degree-sequence condition for Hamiltonian paths.

## Source correspondence

* `def:egt_max_edges_min_degree`: `SimpleGraph.maxEdgesNoHamiltonCycle`,
  `SimpleGraph.maxEdgesNoHamiltonCycle_def`, `SimpleGraph.maxEdgesNoHamiltonPath`,
  `SimpleGraph.maxEdgesNoHamiltonPath_def`
* `thm:egt_erdos_min_degree_non_hamiltonian`:
  `SimpleGraph.card_edgeFinset_le_maxEdgesNoHamiltonCycle`,
  `SimpleGraph.isGreatest_card_edgeFinset_not_isHamiltonian_minDegree`,
  `SimpleGraph.isGreatest_card_edgeFinset_not_isHamiltonian_two_mul`
* `thm:egt_min_degree_no_hamiltonian_path`:
  `SimpleGraph.card_edgeFinset_le_maxEdgesNoHamiltonPath`,
  `SimpleGraph.isGreatest_card_edgeFinset_not_hasHamiltonianPath_minDegree`
* `thm:egt_chvatal_path_sharpness`:
  `SimpleGraph.exists_graph_not_hasHamiltonianPath_of_chvatal_failure`

## References

* Yongtao Li, Yuejian Peng, *Sufficient spectral conditions for graphs being
  $k$-edge-Hamiltonian or $k$-Hamiltonian*, arXiv:2109.01973 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Finset Function

namespace SimpleGraph

/-- The maximum number of edges in a non-Hamiltonian simple graph of order `n` and minimum
degree `δ` (for `3 ≤ n` and `2 * δ < n`). -/
def maxEdgesNoHamiltonCycle (n δ : ℕ) : ℕ :=
  if δ = 0 then (n - 1).choose 2
  else
    let k := (n - 1) / 2
    max ((n - δ).choose 2 + δ ^ 2) ((n - k).choose 2 + k ^ 2 - k + δ)

/-- Definitional expansion of `SimpleGraph.maxEdgesNoHamiltonCycle`. -/
theorem maxEdgesNoHamiltonCycle_def (n δ : ℕ) :
    maxEdgesNoHamiltonCycle n δ =
      if δ = 0 then (n - 1).choose 2
      else
        let k := (n - 1) / 2
        max ((n - δ).choose 2 + δ ^ 2) ((n - k).choose 2 + k ^ 2 - k + δ) := rfl

/-- The maximum number of edges in a simple graph of order `n` and minimum degree `δ` without a
Hamiltonian path (for `2 ≤ n` and `2 * δ + 2 ≤ n`). -/
def maxEdgesNoHamiltonPath (n δ : ℕ) : ℕ :=
  let k := (n - 2) / 2
  max ((n - δ - 1).choose 2 + δ ^ 2 + δ) ((n - k - 1).choose 2 + k ^ 2 + δ)

/-- Definitional expansion of `SimpleGraph.maxEdgesNoHamiltonPath`. -/
theorem maxEdgesNoHamiltonPath_def (n δ : ℕ) :
    maxEdgesNoHamiltonPath n δ =
      let k := (n - 2) / 2
      max ((n - δ - 1).choose 2 + δ ^ 2 + δ) ((n - k - 1).choose 2 + k ^ 2 + δ) := rfl

private lemma two_mul_choose_two_minDeg (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  obtain ⟨c, hc⟩ := Nat.even_mul_pred_self m
  rw [Nat.choose_two_right, hc]; omega

private lemma card_filter_lt_fin {n a : ℕ} (ha : a ≤ n) :
    (univ.filter fun i : Fin n ↦ i.val < a).card = a := by
  have h : (univ.filter fun i : Fin n ↦ i.val < a) =
      (Finset.range a).attach.image fun x ↦ ⟨x.val, by have := mem_range.mp x.property; omega⟩ := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, true_and,
      Subtype.exists, mem_range]
    exact ⟨fun hi ↦ ⟨i.val, hi, Fin.ext rfl⟩, fun ⟨_, hb, heq⟩ ↦ by cases heq; exact hb⟩
  rw [h, card_image_of_injective _ (fun _ _ heq ↦ Subtype.ext (congrArg Fin.val heq)),
    card_attach, card_range]

private lemma card_filter_ge_fin {n a : ℕ} (ha : a ≤ n) :
    (univ.filter fun i : Fin n ↦ a ≤ i.val).card = n - a := by
  have h : (univ.filter fun i : Fin n ↦ a ≤ i.val) =
      (Finset.range (n - a)).attach.image
        fun x ↦ ⟨a + x.val, by have := mem_range.mp x.property; omega⟩ := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, true_and,
      Subtype.exists, mem_range]
    exact ⟨fun hi ↦ ⟨i.val - a, by omega, Fin.ext (by dsimp; omega)⟩,
      fun ⟨_, hb, heq⟩ ↦ by cases heq; dsimp; omega⟩
  rw [h, card_image_of_injective _ (fun _ _ heq ↦ Subtype.ext (by
    have := congrArg Fin.val heq; dsimp at this; omega)), card_attach, card_range]

section UpperBounds

private lemma two_mul_card_edgeFinset_le_of_chvatal_minDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n δ : ℕ} (v : Fin n ≃ V) (hn : 3 ≤ n)
    (hmono : Monotone fun i ↦ G.degree (v i))
    (hd0 : G.degree (v ⟨0, by omega⟩) = δ)
    {k : Fin n} (hk : 2 * (k.val + 1) < n)
    (hd1 : G.degree (v k) ≤ k.val + 1)
    (hd2 : G.degree (v ⟨n - 2 - k.val, sub_two_sub_val_lt hn k⟩) ≤ n - (k.val + 1) - 1) :
    2 * G.edgeFinset.card ≤
      2 * ((n - (k.val + 1)).choose 2 + (k.val + 1) ^ 2 - (k.val + 1) + δ) := by
  classical
  set t := k.val + 1
  have hcard : Fintype.card V = n := by rw [← Fintype.card_congr v, Fintype.card_fin]
  have hδt : δ ≤ t := by
    have h0k : (⟨0, by omega⟩ : Fin n) ≤ k := Fin.mk_le_mk.mpr (Nat.zero_le _)
    have hm := hmono h0k; dsimp only at hm; omega
  have hsum : ∑ i : Fin n, G.degree (v i) = 2 * G.edgeFinset.card := by
    rw [Equiv.sum_comp v (fun x ↦ G.degree x), sum_degrees_eq_twice_card_edges]
  let i0 : Fin n := ⟨0, by omega⟩
  let S0 : Finset (Fin n) := {i0}
  let S1 : Finset (Fin n) := univ.filter fun i ↦ 1 ≤ i.val ∧ i.val < t
  let S2 : Finset (Fin n) := univ.filter fun i ↦ t ≤ i.val ∧ i.val < n - t
  let S3 : Finset (Fin n) := univ.filter fun i ↦ n - t ≤ i.val
  have hS01 : Disjoint S0 S1 := Finset.disjoint_left.mpr fun i hi0 hi1 ↦ by
    rw [mem_singleton.mp hi0] at hi1; have := (mem_filter.mp hi1).2.1; dsimp [i0] at this; omega
  have hS01_2 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_left.mpr fun i hi hi2 ↦ by
    have h2 := (mem_filter.mp hi2).2.1
    rcases mem_union.mp hi with hi0 | hi1
    · rw [mem_singleton.mp hi0] at h2; dsimp [i0] at h2; omega
    · have := (mem_filter.mp hi1).2.2; omega
  have hS012_3 : Disjoint ((S0 ∪ S1) ∪ S2) S3 := Finset.disjoint_left.mpr fun i hi hi3 ↦ by
    have h3 := (mem_filter.mp hi3).2
    rcases mem_union.mp hi with hi01 | hi2
    · rcases mem_union.mp hi01 with hi0 | hi1
      · rw [mem_singleton.mp hi0] at h3; dsimp [i0] at h3; omega
      · have := (mem_filter.mp hi1).2.2; omega
    · have := (mem_filter.mp hi2).2.2; omega
  have hunion : ((S0 ∪ S1) ∪ S2) ∪ S3 = univ := by
    ext i
    simp only [S0, S1, S2, S3, mem_union, mem_singleton, mem_filter, mem_univ, true_and, iff_true]
    by_cases h0 : i.val = 0
    · left; left; left; exact Fin.ext h0
    · by_cases h1 : i.val < t
      · left; left; right; omega
      · by_cases h2 : i.val < n - t
        · left; right; omega
        · right; omega
  have hpart : ∑ i : Fin n, G.degree (v i) = G.degree (v i0) +
      (∑ i ∈ S1, G.degree (v i)) + (∑ i ∈ S2, G.degree (v i)) + (∑ i ∈ S3, G.degree (v i)) := by
    rw [← hunion, sum_union hS012_3, sum_union hS01_2, sum_union hS01, sum_singleton]
  have hS01_eq : S0 ∪ S1 = univ.filter fun i : Fin n ↦ i.val < t := by
    ext i; simp only [S0, S1, mem_union, mem_singleton, mem_filter, mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨_, h2⟩)
      · dsimp [i0]; omega
      · exact h2
    · intro hlt
      by_cases h0 : i.val = 0
      · exact .inl (Fin.ext h0)
      · exact .inr ⟨by omega, hlt⟩
  have hS1_card : S1.card = t - 1 := by
    have h := congrArg Finset.card hS01_eq
    rw [card_union_of_disjoint hS01, card_singleton, card_filter_lt_fin (by omega)] at h
    omega
  have hS3_card : S3.card = t := by
    have h := card_filter_ge_fin (n := n) (a := n - t) (by omega)
    simpa [S3, show n - (n - t) = t by omega] using h
  have hS2_card : S2.card = n - 2 * t := by
    have h := congrArg Finset.card hunion
    rw [card_union_of_disjoint hS012_3, card_union_of_disjoint hS01_2, card_union_of_disjoint hS01,
      card_singleton, hS1_card, hS3_card, card_univ, Fintype.card_fin] at h
    omega
  have hb1 : ∑ i ∈ S1, G.degree (v i) ≤ (t - 1) * t := by
    calc ∑ i ∈ S1, G.degree (v i) ≤ ∑ _i ∈ S1, t := sum_le_sum fun i hi ↦ by
          have hm := hmono (show i ≤ k from
            Fin.mk_le_mk.mpr (by have := (mem_filter.mp hi).2.2; omega))
          dsimp only at hm; omega
      _ = (t - 1) * t := by rw [sum_const, hS1_card, smul_eq_mul]
  have hb2 : ∑ i ∈ S2, G.degree (v i) ≤ (n - 2 * t) * (n - t - 1) := by
    calc ∑ i ∈ S2, G.degree (v i) ≤ ∑ _i ∈ S2, (n - t - 1) := sum_le_sum fun i hi ↦ by
          have hm := hmono (show i ≤ ⟨n - 2 - k.val, sub_two_sub_val_lt hn k⟩ from
            Fin.mk_le_mk.mpr (by have := (mem_filter.mp hi).2.2; omega))
          dsimp only at hm; omega
      _ = (n - 2 * t) * (n - t - 1) := by rw [sum_const, hS2_card, smul_eq_mul]
  let S3_adj : Finset (Fin n) := S3.filter fun i ↦ G.Adj (v i0) (v i)
  let S3_non : Finset (Fin n) := S3.filter fun i ↦ ¬ G.Adj (v i0) (v i)
  have hS3_adj_le : S3_adj.card ≤ δ := by
    have hsub : S3_adj.image v ⊆ G.neighborFinset (v i0) := fun x hx ↦ by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact (mem_neighborFinset G _ _).mpr (mem_filter.mp hi).2
    rw [← card_image_of_injective _ v.injective]
    exact (card_le_card hsub).trans (by rw [card_neighborFinset_eq_degree, hd0])
  have hS3_non_deg : ∀ i ∈ S3_non, G.degree (v i) ≤ n - 2 := by
    intro i hi
    have hi3 : i ∈ S3 := (mem_filter.mp hi).1
    have hna : ¬ G.Adj (v i0) (v i) := (mem_filter.mp hi).2
    have hne : v i0 ≠ v i := fun h ↦ by
      have h1 := congrArg Fin.val (v.injective h)
      have h2 := (mem_filter.mp hi3).2
      dsimp [i0] at h1
      omega
    have hsub : G.neighborFinset (v i) ⊆ (univ.erase (v i)).erase (v i0) := fun x hx ↦
      mem_erase.mpr ⟨fun h0 ↦ hna (h0 ▸ ((mem_neighborFinset G (v i) x).mp hx).symm),
        mem_erase.mpr ⟨((mem_neighborFinset G (v i) x).mp hx).ne', mem_univ x⟩⟩
    rw [← card_neighborFinset_eq_degree]
    exact (card_le_card hsub).trans (by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hne, mem_univ _⟩), card_erase_of_mem (mem_univ _),
        card_univ, hcard]; omega)
  have hb3 : ∑ i ∈ S3, G.degree (v i) ≤ t * (n - 2) + δ := by
    rw [← sum_filter_add_sum_filter_not S3 (fun i ↦ G.Adj (v i0) (v i))]
    have ha : ∑ i ∈ S3_adj, G.degree (v i) ≤ S3_adj.card * (n - 1) := by
      calc ∑ i ∈ S3_adj, G.degree (v i) ≤ ∑ _i ∈ S3_adj, (n - 1) :=
            sum_le_sum fun i _ ↦ by have := G.degree_lt_card_verts (v i); omega
        _ = S3_adj.card * (n - 1) := by rw [sum_const, smul_eq_mul]
    have hb : ∑ i ∈ S3_non, G.degree (v i) ≤ S3_non.card * (n - 2) := by
      calc ∑ i ∈ S3_non, G.degree (v i) ≤ ∑ _i ∈ S3_non, (n - 2) := sum_le_sum hS3_non_deg
        _ = S3_non.card * (n - 2) := by rw [sum_const, smul_eq_mul]
    have htot : S3_adj.card + S3_non.card = t := by
      have h1 := sum_filter_add_sum_filter_not S3 (fun i ↦ G.Adj (v i0) (v i)) (fun _ ↦ (1 : ℕ))
      simp only [sum_const, smul_eq_mul, mul_one, hS3_card] at h1
      exact h1
    change (∑ i ∈ S3_adj, G.degree (v i)) + (∑ i ∈ S3_non, G.degree (v i)) ≤ t * (n - 2) + δ
    have hmul : S3_adj.card * (n - 1) + S3_non.card * (n - 2) =
        (S3_adj.card + S3_non.card) * (n - 2) + S3_adj.card := by
      have hn2 : n - 1 = (n - 2) + 1 := by omega
      rw [hn2, mul_add, mul_one, add_mul]; omega
    rw [htot] at hmul
    omega
  have hch := two_mul_choose_two_minDeg (n - t)
  rw [← hsum, hpart, hd0]
  have ht_le_sq : t ≤ (n - t).choose 2 + t ^ 2 := by
    have : t ≤ t ^ 2 := Nat.le_self_pow (by decide) t
    omega
  zify [show 2 * t ≤ n by omega, show t ≤ n by omega, show 1 ≤ n - t by omega,
    show 1 ≤ t by omega, show 2 ≤ n by omega, ht_le_sq] at hb1 hb2 hb3 hch ⊢
  nlinarith

private lemma chvatal_minDegree_convexity {n δ t : ℕ} (hδ1 : 1 ≤ δ) (hδt : δ ≤ t)
    (ht2 : 2 * t < n) :
    (n - t).choose 2 + t ^ 2 - t + δ ≤
      max ((n - δ).choose 2 + δ ^ 2) ((n - (n - 1) / 2).choose 2 + ((n - 1) / 2) ^ 2 -
        (n - 1) / 2 + δ) := by
  set k := (n - 1) / 2
  have htk : t ≤ k := by omega
  have hcht := two_mul_choose_two_minDeg (n - t)
  have hchδ := two_mul_choose_two_minDeg (n - δ)
  have hchk := two_mul_choose_two_minDeg (n - k)
  have ht_sq : t ≤ (n - t).choose 2 + t ^ 2 := by
    have : t ≤ t ^ 2 := Nat.le_self_pow (by decide) t; omega
  have hk_sq : k ≤ (n - k).choose 2 + k ^ 2 := by
    have : k ≤ k ^ 2 := Nat.le_self_pow (by decide) k; omega
  by_cases hmid : 3 * (t + δ) ≤ 2 * n + 1
  · refine le_trans ?_ (le_max_left _ _)
    zify [show t ≤ n by omega, show 1 ≤ n - t by omega, show δ ≤ n by omega,
      show 1 ≤ n - δ by omega, ht_sq] at hcht hchδ ⊢
    nlinarith
  · refine le_trans ?_ (le_max_right _ _)
    zify [show t ≤ n by omega, show 1 ≤ n - t by omega, show k ≤ n by omega,
      show 1 ≤ n - k by omega, ht_sq, hk_sq] at hcht hchk ⊢
    nlinarith

/-- **Erdős's minimum-degree upper bound for non-Hamiltonian graphs**: if `G` is a non-Hamiltonian
graph on `n ≥ 3` vertices with `G.minDegree = δ` and `2 * δ < n`, then
`G.edgeFinset.card ≤ maxEdgesNoHamiltonCycle n δ`. -/
theorem card_edgeFinset_le_maxEdgesNoHamiltonCycle {n δ : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = n) (hδ : 2 * δ < n) (hn : 3 ≤ n)
    (hmin : G.minDegree = δ) (hnot : ¬ G.IsHamiltonian) :
    G.edgeFinset.card ≤ maxEdgesNoHamiltonCycle n δ := by
  by_cases hδ0 : δ = 0
  · subst hδ0
    simp only [maxEdgesNoHamiltonCycle_def, ↓reduceIte]
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v0, hv0⟩ := G.exists_minimal_degree_vertex
    rw [hmin] at hv0
    have hsum := sum_degrees_eq_twice_card_edges G
    rw [← add_sum_erase _ _ (mem_univ v0), ← hv0, zero_add] at hsum
    have hub : ∀ u ∈ univ.erase v0, G.degree u ≤ n - 2 := fun u hu ↦ by
      have hne : u ≠ v0 := (mem_erase.mp hu).1
      have hnot_adj : ¬ G.Adj u v0 := fun hadj ↦ by
        have hpos : 0 < G.degree v0 := by
          rw [← card_neighborFinset_eq_degree]
          exact card_pos.mpr ⟨u, (mem_neighborFinset G v0 u).mpr hadj.symm⟩
        omega
      have hsub : G.neighborFinset u ⊆ (univ.erase u).erase v0 := fun x hx ↦
        mem_erase.mpr ⟨fun h0 ↦ hnot_adj (h0 ▸ (mem_neighborFinset G u x).mp hx),
          mem_erase.mpr ⟨((mem_neighborFinset G u x).mp hx).ne', mem_univ x⟩⟩
      rw [← card_neighborFinset_eq_degree]
      exact (card_le_card hsub).trans (by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, mem_univ _⟩),
          card_erase_of_mem (mem_univ _), card_univ, hcard]; omega)
    have hle : 2 * G.edgeFinset.card ≤ (n - 1) * (n - 2) := by
      rw [← hsum]
      calc ∑ u ∈ univ.erase v0, G.degree u ≤ ∑ _u ∈ univ.erase v0, (n - 2) := sum_le_sum hub
        _ = (n - 1) * (n - 2) := by
          rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, hcard, smul_eq_mul]
    have hch := two_mul_choose_two_minDeg (n - 1)
    have hsub : n - 1 - 1 = n - 2 := by omega
    rw [hsub] at hch
    omega
  · simp only [maxEdgesNoHamiltonCycle_def, hδ0, ↓reduceIte]
    let e0 : Fin n ≃ V := (Fintype.equivFinOfCardEq hcard).symm
    let v : Fin n ≃ V := (Tuple.sort fun i ↦ G.degree (e0 i)).trans e0
    have hmono : Monotone fun i ↦ G.degree (v i) := Tuple.monotone_sort fun i ↦ G.degree (e0 i)
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hd0 : G.degree (v ⟨0, by omega⟩) = δ := by
      apply le_antisymm
      · obtain ⟨u, hu⟩ := G.exists_minimal_degree_vertex
        have hle := hmono (show (⟨0, by omega⟩ : Fin n) ≤ v.symm u from
          Fin.mk_le_mk.mpr (Nat.zero_le _))
        dsimp only at hle
        rw [Equiv.apply_symm_apply, ← hu, hmin] at hle
        exact hle
      · rw [← hmin]; exact G.minDegree_le_degree _
    have hfail : ¬ ∀ j : Fin n, 2 * (j.val + 1) < n → G.degree (v j) ≤ j.val + 1 →
        n - (j.val + 1) ≤ G.degree (v ⟨n - 2 - j.val, sub_two_sub_val_lt hn j⟩) :=
      fun hchv ↦ hnot (isHamiltonian_of_chvatal v hn hmono hchv)
    push Not at hfail
    obtain ⟨j, hj, hd1, hd2⟩ := hfail
    have hbound := two_mul_card_edgeFinset_le_of_chvatal_minDegree v hn hmono hd0 hj hd1 (by omega)
    have hδt : δ ≤ j.val + 1 := by
      have hm := hmono (show (⟨0, by omega⟩ : Fin n) ≤ j from Fin.mk_le_mk.mpr (Nat.zero_le _))
      dsimp only at hm; omega
    have hconv := chvatal_minDegree_convexity (by omega) hδt hj
    omega

end UpperBounds

section ExtremalConstructions

private def extremalCycleGraph (n δ t : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧
    ((t ≤ x.val ∧ t ≤ y.val) ∨
     (1 ≤ x.val ∧ n - t ≤ y.val) ∨
     (1 ≤ y.val ∧ n - t ≤ x.val) ∨
     n - δ ≤ x.val ∨
     n - δ ≤ y.val)
  symm.symm _ _ h := ⟨h.1.symm, by tauto⟩
  loopless.irrefl _ h := h.1 rfl

private instance instDecidableRelExtremalCycleGraph (n δ t : ℕ) :
    DecidableRel (extremalCycleGraph n δ t).Adj := fun x y ↦ by
  dsimp [extremalCycleGraph]; infer_instance

private lemma extremalCycleGraph_degree {n δ t : ℕ} (hδ1 : 1 ≤ δ) (hδt : δ ≤ t)
    (ht2 : 2 * t < n) (x : Fin n) :
    (extremalCycleGraph n δ t).degree x =
      if x.val = 0 then δ
      else if x.val < t then t
      else if x.val < n - t then n - t - 1
      else if x.val < n - δ then n - 2
      else n - 1 := by
  rw [← card_neighborFinset_eq_degree]
  split_ifs with h0 h1 h2 h3
  · have hnb : (extremalCycleGraph n δ t).neighborFinset x =
        univ.filter fun y : Fin n ↦ n - δ ≤ y.val := by
      ext y; rw [mem_neighborFinset, mem_filter]
      simp only [extremalCycleGraph, mem_univ, true_and]
      constructor
      · rintro ⟨_, h⟩; omega
      · intro hy; exact ⟨fun heq ↦ by subst heq; omega, .inr (.inr (.inr (.inr hy)))⟩
    rw [hnb, card_filter_ge_fin (by omega)]; omega
  · have hnb : (extremalCycleGraph n δ t).neighborFinset x =
        univ.filter fun y : Fin n ↦ n - t ≤ y.val := by
      ext y; rw [mem_neighborFinset, mem_filter]
      simp only [extremalCycleGraph, mem_univ, true_and]
      constructor
      · rintro ⟨_, h⟩; omega
      · intro hy; exact ⟨fun heq ↦ by subst heq; omega, .inr (.inl ⟨by omega, hy⟩)⟩
    rw [hnb, card_filter_ge_fin (by omega)]; omega
  · have hnb : (extremalCycleGraph n δ t).neighborFinset x =
        (univ.filter fun y : Fin n ↦ t ≤ y.val).erase x := by
      ext y; rw [mem_neighborFinset, mem_erase, mem_filter]
      simp only [extremalCycleGraph, mem_univ, true_and]
      constructor
      · rintro ⟨hne, h⟩; exact ⟨hne.symm, by omega⟩
      · rintro ⟨hne, hy⟩; exact ⟨hne.symm, .inl ⟨by omega, hy⟩⟩
    rw [hnb, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, by omega⟩),
      card_filter_ge_fin (by omega)]
  · have hnb : (extremalCycleGraph n δ t).neighborFinset x =
        (univ.filter fun y : Fin n ↦ 1 ≤ y.val).erase x := by
      ext y; rw [mem_neighborFinset, mem_erase, mem_filter]
      simp only [extremalCycleGraph, mem_univ, true_and]
      constructor
      · rintro ⟨hne, h⟩; exact ⟨hne.symm, by omega⟩
      · rintro ⟨hne, hy⟩; exact ⟨hne.symm, .inr (.inr (.inl ⟨hy, by omega⟩))⟩
    rw [hnb, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, by omega⟩),
      card_filter_ge_fin (by omega)]; omega
  · have hnb : (extremalCycleGraph n δ t).neighborFinset x = univ.erase x := by
      ext y; rw [mem_neighborFinset, mem_erase]
      simp only [extremalCycleGraph, mem_univ, and_true]
      exact ⟨fun h ↦ h.1.symm, fun hne ↦ ⟨hne.symm, .inr (.inr (.inr (.inl (by omega))))⟩⟩
    rw [hnb, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

private lemma extremalCycleGraph_minDegree {n δ t : ℕ} (hδ1 : 1 ≤ δ) (hδt : δ ≤ t)
    (ht2 : 2 * t < n) :
    (extremalCycleGraph n δ t).minDegree = δ := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  apply le_antisymm
  · calc (extremalCycleGraph n δ t).minDegree
        ≤ (extremalCycleGraph n δ t).degree ⟨0, by omega⟩ := minDegree_le_degree _ _
      _ = δ := by rw [extremalCycleGraph_degree hδ1 hδt ht2]; rfl
  · obtain ⟨u, hu⟩ := (extremalCycleGraph n δ t).exists_minimal_degree_vertex
    rw [hu, extremalCycleGraph_degree hδ1 hδt ht2]
    split_ifs <;> omega

private lemma extremalCycleGraph_not_isHamiltonian {n δ t : ℕ} (hδ1 : 1 ≤ δ) (hδt : δ ≤ t)
    (ht2 : 2 * t < n) :
    ¬ (extremalCycleGraph n δ t).IsHamiltonian := by
  let S : Finset (Fin n) := univ.filter fun i ↦ i.val < t
  let T : Finset (Fin n) := univ.filter fun i ↦ n - t ≤ i.val
  have hS_ne : S.Nonempty := ⟨⟨0, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩⟩
  have hN : ∀ u ∈ S, ∀ v : Fin n, (extremalCycleGraph n δ t).Adj u v → v ∈ T := by
    intro u hu v huv
    have hu_lt : u.val < t := (mem_filter.mp hu).2
    simp only [extremalCycleGraph] at huv
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  have hS_card : S.card = t := card_filter_lt_fin (by omega)
  have hT_card : T.card = t := by
    simpa [T, show n - (n - t) = t by omega] using
      card_filter_ge_fin (n := n) (a := n - t) (by omega)
  refine not_isHamiltonian_of_neighbor_subset (by rw [Fintype.card_fin]; omega) hS_ne hN
    (.inr ⟨by omega, ⟨t, by omega⟩, ?_, ?_⟩)
  · simp [S]
  · simp only [T, mem_filter, mem_univ, true_and]; omega

private lemma extremalCycleGraph_card_edgeFinset {n δ t : ℕ} (hδ1 : 1 ≤ δ) (hδt : δ ≤ t)
    (ht2 : 2 * t < n) :
    (extremalCycleGraph n δ t).edgeFinset.card = (n - t).choose 2 + t ^ 2 - t + δ := by
  have hsum := sum_degrees_eq_twice_card_edges (extremalCycleGraph n δ t)
  let S0 : Finset (Fin n) := {⟨0, by omega⟩}
  let S1 : Finset (Fin n) := univ.filter fun i ↦ 1 ≤ i.val ∧ i.val < t
  let S2 : Finset (Fin n) := univ.filter fun i ↦ t ≤ i.val ∧ i.val < n - t
  let S3 : Finset (Fin n) := univ.filter fun i ↦ n - t ≤ i.val ∧ i.val < n - δ
  let S4 : Finset (Fin n) := univ.filter fun i ↦ n - δ ≤ i.val
  have h01 : Disjoint S0 S1 := Finset.disjoint_left.mpr fun i h0 h1 ↦ by
    rw [mem_singleton.mp h0] at h1; have := (mem_filter.mp h1).2.1; dsimp at this; omega
  have h01_2 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_left.mpr fun i h h2 ↦ by
    have := (mem_filter.mp h2).2.1
    rcases mem_union.mp h with h0 | h1
    · rw [mem_singleton.mp h0] at this; dsimp at this; omega
    · have := (mem_filter.mp h1).2.2; omega
  have h012_3 : Disjoint ((S0 ∪ S1) ∪ S2) S3 := Finset.disjoint_left.mpr fun i h h3 ↦ by
    have := (mem_filter.mp h3).2.1
    rcases mem_union.mp h with h01' | h2
    · rcases mem_union.mp h01' with h0 | h1
      · rw [mem_singleton.mp h0] at this; dsimp at this; omega
      · have := (mem_filter.mp h1).2.2; omega
    · have := (mem_filter.mp h2).2.2; omega
  have h0123_4 : Disjoint (((S0 ∪ S1) ∪ S2) ∪ S3) S4 := Finset.disjoint_left.mpr fun i h h4 ↦ by
    have := (mem_filter.mp h4).2
    rcases mem_union.mp h with h012' | h3
    · rcases mem_union.mp h012' with h01' | h2
      · rcases mem_union.mp h01' with h0 | h1
        · rw [mem_singleton.mp h0] at this; dsimp at this; omega
        · have := (mem_filter.mp h1).2.2; omega
      · have := (mem_filter.mp h2).2.2; omega
    · have := (mem_filter.mp h3).2.2; omega
  have hunion : (((S0 ∪ S1) ∪ S2) ∪ S3) ∪ S4 = univ := by
    ext i
    simp only [S0, S1, S2, S3, S4, mem_union, mem_singleton, mem_filter, mem_univ, true_and,
      iff_true]
    by_cases h0 : i.val = 0
    · left; left; left; left; exact Fin.ext h0
    · by_cases h1 : i.val < t
      · left; left; left; right; omega
      · by_cases h2 : i.val < n - t
        · left; left; right; omega
        · by_cases h3 : i.val < n - δ
          · left; right; omega
          · right; omega
  have hS01 : (S0 ∪ S1).card = t := by
    have heq : S0 ∪ S1 = univ.filter fun i : Fin n ↦ i.val < t := by
      ext i; simp only [S0, S1, mem_union, mem_singleton, mem_filter, mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨_, h2⟩)
        · dsimp; omega
        · exact h2
      · intro h
        by_cases h0 : i.val = 0
        · exact .inl (Fin.ext h0)
        · exact .inr ⟨by omega, h⟩
    rw [heq, card_filter_lt_fin (by omega)]
  have hS1_c : S1.card = t - 1 := by
    rw [card_union_of_disjoint h01, card_singleton] at hS01; omega
  have hS4_c : S4.card = δ := by
    simpa [S4, show n - (n - δ) = δ by omega] using
      card_filter_ge_fin (n := n) (a := n - δ) (by omega)
  have hS34 : (S3 ∪ S4).card = t := by
    have heq : S3 ∪ S4 = univ.filter fun i : Fin n ↦ n - t ≤ i.val := by
      ext i; simp only [S3, S4, mem_union, mem_filter, mem_univ, true_and]; omega
    rw [heq]; simpa [show n - (n - t) = t by omega] using
      card_filter_ge_fin (n := n) (a := n - t) (by omega)
  have hS3_c : S3.card = t - δ := by
    have hdisj : Disjoint S3 S4 := disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    rw [card_union_of_disjoint hdisj, hS4_c] at hS34; omega
  have hS2_c : S2.card = n - 2 * t := by
    have h := congrArg Finset.card hunion
    rw [card_union_of_disjoint h0123_4, card_union_of_disjoint h012_3,
      card_union_of_disjoint h01_2, card_union_of_disjoint h01, card_singleton,
      hS1_c, hS3_c, hS4_c, card_univ, Fintype.card_fin] at h
    omega
  rw [← hunion, sum_union h0123_4, sum_union h012_3, sum_union h01_2, sum_union h01,
    sum_singleton] at hsum
  have hd0 : (extremalCycleGraph n δ t).degree ⟨0, by omega⟩ = δ := by
    rw [extremalCycleGraph_degree hδ1 hδt ht2]; rfl
  have hd1 : ∑ i ∈ S1, (extremalCycleGraph n δ t).degree i = (t - 1) * t := by
    have hc : ∀ i ∈ S1, (extremalCycleGraph n δ t).degree i = t := fun i hi ↦ by
      rw [extremalCycleGraph_degree hδ1 hδt ht2]
      have := (mem_filter.mp hi).2; simp [show i.val ≠ 0 by omega, this.2]
    rw [sum_congr rfl hc, sum_const, hS1_c, smul_eq_mul]
  have hd2 : ∑ i ∈ S2, (extremalCycleGraph n δ t).degree i = (n - 2 * t) * (n - t - 1) := by
    have hc : ∀ i ∈ S2, (extremalCycleGraph n δ t).degree i = n - t - 1 := fun i hi ↦ by
      rw [extremalCycleGraph_degree hδ1 hδt ht2]
      have := (mem_filter.mp hi).2
      simp [show i.val ≠ 0 by omega, show ¬ i.val < t by omega, this.2]
    rw [sum_congr rfl hc, sum_const, hS2_c, smul_eq_mul]
  have hd3 : ∑ i ∈ S3, (extremalCycleGraph n δ t).degree i = (t - δ) * (n - 2) := by
    have hc : ∀ i ∈ S3, (extremalCycleGraph n δ t).degree i = n - 2 := fun i hi ↦ by
      rw [extremalCycleGraph_degree hδ1 hδt ht2]
      have := (mem_filter.mp hi).2
      simp [show i.val ≠ 0 by omega, show ¬ i.val < t by omega,
        show ¬ i.val < n - t by omega, this.2]
    rw [sum_congr rfl hc, sum_const, hS3_c, smul_eq_mul]
  have hd4 : ∑ i ∈ S4, (extremalCycleGraph n δ t).degree i = δ * (n - 1) := by
    have hc : ∀ i ∈ S4, (extremalCycleGraph n δ t).degree i = n - 1 := fun i hi ↦ by
      rw [extremalCycleGraph_degree hδ1 hδt ht2]
      have := (mem_filter.mp hi).2
      simp [show i.val ≠ 0 by omega, show ¬ i.val < t by omega,
        show ¬ i.val < n - t by omega, show ¬ i.val < n - δ by omega]
    rw [sum_congr rfl hc, sum_const, hS4_c, smul_eq_mul]
  rw [hd0, hd1, hd2, hd3, hd4] at hsum
  have hch := two_mul_choose_two_minDeg (n - t)
  have ht_sq : t ≤ (n - t).choose 2 + t ^ 2 := by
    have : t ≤ t ^ 2 := Nat.le_self_pow (by decide) t; omega
  zify [show 2 * t ≤ n by omega, show t ≤ n by omega, show 1 ≤ n - t by omega,
    show 1 ≤ t by omega, show δ ≤ t by omega, show 1 ≤ n by omega, show 2 ≤ n by omega,
    ht_sq] at hsum hch ⊢
  nlinarith

/-- **Erdős's 1962 theorem**: for `3 ≤ n` and `2 * δ < n`, `maxEdgesNoHamiltonCycle n δ` is the
greatest number of edges in a non-Hamiltonian graph on `Fin n` with minimum degree `δ`. -/
theorem isGreatest_card_edgeFinset_not_isHamiltonian_minDegree {n δ : ℕ}
    (hn : 3 ≤ n) (hδ : 2 * δ < n) :
    IsGreatest
      {m : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.minDegree = δ ∧ ¬ G.IsHamiltonian ∧ G.edgeFinset.card = m}
      (maxEdgesNoHamiltonCycle n δ) := by
  refine ⟨?_, ?_⟩
  · by_cases hδ0 : δ = 0
    · subst hδ0
      let e : Fin (n - 1) ⊕ Fin 1 ≃ Fin n := Fintype.equivFinOfCardEq
        (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega)
      let G : SimpleGraph (Fin n) := (cliqueDisjointSingleton n).map e.toEmbedding
      have hiso : cliqueDisjointSingleton n ≃g G := Iso.map e (cliqueDisjointSingleton n)
      classical
      refine ⟨G, inferInstance, ?_, ?_, ?_⟩
      · have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
        have h0 : G.degree (hiso (Sum.inr 0)) = 0 := by
          rw [hiso.degree_eq, ← card_neighborFinset_eq_degree]
          have hset : (cliqueDisjointSingleton n).neighborFinset (Sum.inr 0) = ∅ := by
            ext x; cases x <;> simp
          rw [hset, card_empty]
        exact Nat.eq_zero_of_le_zero (h0 ▸ G.minDegree_le_degree _)
      · intro hH
        have hP : (cliqueDisjointSingleton n).HasHamiltonianPath :=
          hiso.hasHamiltonianPath_iff.mpr hH.hasHamiltonianPath
        have hnot := (not_hasHamiltonianPath_and_card_edgeFinset_eq_iff (n := n)
          (G := cliqueDisjointSingleton n)
          (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega)
          (by omega)).mpr (.inl ⟨(Iso.refl : cliqueDisjointSingleton n ≃g _)⟩)
        exact hnot.1 hP
      · simp only [maxEdgesNoHamiltonCycle_def, ↓reduceIte]
        rw [← hiso.card_edgeFinset_eq]
        exact ((not_hasHamiltonianPath_and_card_edgeFinset_eq_iff (n := n)
          (G := cliqueDisjointSingleton n)
          (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega)
          (by omega)).mpr (.inl ⟨(Iso.refl : cliqueDisjointSingleton n ≃g _)⟩)).2
    · set k := (n - 1) / 2
      simp only [maxEdgesNoHamiltonCycle_def, hδ0, ↓reduceIte]
      by_cases hle : (n - δ).choose 2 + δ ^ 2 ≤ (n - k).choose 2 + k ^ 2 - k + δ
      · refine ⟨extremalCycleGraph n δ k, inferInstance,
          extremalCycleGraph_minDegree (by omega) (by omega) (by omega),
          extremalCycleGraph_not_isHamiltonian (by omega) (by omega) (by omega), ?_⟩
        rw [extremalCycleGraph_card_edgeFinset (by omega) (by omega) (by omega), max_eq_right hle]
      · refine ⟨extremalCycleGraph n δ δ, inferInstance,
          extremalCycleGraph_minDegree (by omega) le_rfl (by omega),
          extremalCycleGraph_not_isHamiltonian (by omega) le_rfl (by omega), ?_⟩
        rw [extremalCycleGraph_card_edgeFinset (by omega) le_rfl (by omega),
          max_eq_left (le_of_not_ge hle)]
        have hδ_sq : δ ≤ (n - δ).choose 2 + δ ^ 2 := by
          have : δ ≤ δ ^ 2 := Nat.le_self_pow (by decide) δ; omega
        omega
  · rintro _ ⟨G, _, hmin, hnot, rfl⟩
    exact card_edgeFinset_le_maxEdgesNoHamiltonCycle (Fintype.card_fin n) hδ hn hmin hnot

/-- **Non-Hamiltonian graphs on `2n` vertices with minimum degree `n - 1`**: for every `n ≥ 2`,
the greatest number of edges is `3 * n * (n - 1) / 2 + 1`. -/
theorem isGreatest_card_edgeFinset_not_isHamiltonian_two_mul {n : ℕ} (hn : 2 ≤ n) :
    IsGreatest
      {m : ℕ | ∃ (G : SimpleGraph (Fin (2 * n))) (_ : DecidableRel G.Adj),
        G.minDegree = n - 1 ∧ ¬ G.IsHamiltonian ∧ G.edgeFinset.card = m}
      (3 * n * (n - 1) / 2 + 1) := by
  have heq : maxEdgesNoHamiltonCycle (2 * n) (n - 1) = 3 * n * (n - 1) / 2 + 1 := by
    simp only [maxEdgesNoHamiltonCycle_def, show n - 1 ≠ 0 by omega, ↓reduceIte]
    have hk : (2 * n - 1) / 2 = n - 1 := by omega
    simp only [hk]
    have hsub : 2 * n - (n - 1) = n + 1 := by omega
    rw [hsub]
    have hle : n - 1 ≤ (n + 1).choose 2 + (n - 1) ^ 2 := by
      have : n - 1 ≤ (n - 1) ^ 2 := Nat.le_self_pow (by decide) (n - 1); omega
    rw [Nat.sub_add_cancel hle, max_self]
    have hch := two_mul_choose_two_minDeg (n + 1)
    have hsub1 : n + 1 - 1 = n := by omega
    rw [hsub1] at hch
    have hdiv : 2 ∣ 3 * n * (n - 1) := by
      obtain ⟨c, hc⟩ := Nat.even_mul_pred_self n
      exact ⟨3 * c, by linarith⟩
    have hmul := Nat.mul_div_cancel' hdiv
    zify [show 1 ≤ n by omega] at hch hmul ⊢
    nlinarith
  rw [← heq]
  exact isGreatest_card_edgeFinset_not_isHamiltonian_minDegree (by omega) (by omega)

end ExtremalConstructions

section MinDegreeHamiltonianPath

private lemma maxEdgesNoHamiltonCycle_succ_term {n δ t : ℕ} (ht2 : 2 * t + 2 ≤ n) :
    (n + 1 - (t + 1)).choose 2 + (t + 1) ^ 2 - (t + 1) + (δ + 1) =
      (n - t - 1).choose 2 + t ^ 2 + δ + n := by
  have h1 := two_mul_choose_two_minDeg (n - t)
  have h2 := two_mul_choose_two_minDeg (n - t - 1)
  have hsub1 : n + 1 - (t + 1) = n - t := by omega
  have hsub2 : n - t - 1 - 1 = n - t - 2 := by omega
  rw [hsub1]
  rw [hsub2] at h2
  have hle : t + 1 ≤ (n - t).choose 2 + (t + 1) ^ 2 := by
    have : t + 1 ≤ (t + 1) ^ 2 := Nat.le_self_pow (by decide) (t + 1); omega
  zify [show t ≤ n by omega, show 1 ≤ n - t by omega, show 2 ≤ n - t by omega, hle] at h1 h2 ⊢
  nlinarith

private lemma maxEdgesNoHamiltonCycle_succ_eq (n δ : ℕ) (hδ : 2 * δ + 2 ≤ n) :
    maxEdgesNoHamiltonCycle (n + 1) (δ + 1) = maxEdgesNoHamiltonPath n δ + n := by
  simp only [maxEdgesNoHamiltonCycle_def, Nat.succ_ne_zero, ↓reduceIte, maxEdgesNoHamiltonPath_def]
  have hk : (n + 1 - 1) / 2 = (n - 2) / 2 + 1 := by omega
  set k := (n - 2) / 2
  rw [hk]
  have hleft : (n + 1 - (δ + 1)).choose 2 + (δ + 1) ^ 2 =
      (n - δ - 1).choose 2 + δ ^ 2 + δ + n := by
    have h := maxEdgesNoHamiltonCycle_succ_term (n := n) (δ := δ) hδ
    have hle : δ + 1 ≤ (n + 1 - (δ + 1)).choose 2 + (δ + 1) ^ 2 := by
      have : δ + 1 ≤ (δ + 1) ^ 2 := Nat.le_self_pow (by decide) (δ + 1); omega
    omega
  have hright : (n + 1 - (k + 1)).choose 2 + (k + 1) ^ 2 - (k + 1) + (δ + 1) =
      (n - k - 1).choose 2 + k ^ 2 + δ + n :=
    maxEdgesNoHamiltonCycle_succ_term (by omega)
  rw [hleft, hright, max_add_add_right]

private lemma minDegree_apexCone {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (apexCone G).minDegree = G.minDegree + 1 := by
  apply le_antisymm
  · obtain ⟨u, hu⟩ := G.exists_minimal_degree_vertex
    calc (apexCone G).minDegree ≤ (apexCone G).degree (some u) := minDegree_le_degree _ _
      _ = G.minDegree + 1 := by rw [degree_apexCone_some, hu]
  · obtain ⟨a, ha⟩ := (apexCone G).exists_minimal_degree_vertex
    rw [ha]
    cases a with
    | none =>
      rw [degree_apexCone_none]
      obtain ⟨u, hu⟩ := G.exists_minimal_degree_vertex
      have := G.degree_lt_card_verts u; omega
    | some x =>
      rw [degree_apexCone_some]
      exact Nat.add_le_add_right (G.minDegree_le_degree x) 1

/-- **Minimum-degree upper bound for graphs without a Hamiltonian path**: if `G` is a graph on
`n ≥ 2` vertices with `G.minDegree = δ` and `2 * δ + 2 ≤ n` that has no Hamiltonian path, then
`G.edgeFinset.card ≤ maxEdgesNoHamiltonPath n δ`. -/
theorem card_edgeFinset_le_maxEdgesNoHamiltonPath {n δ : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = n) (hδ : 2 * δ + 2 ≤ n)
    (hmin : G.minDegree = δ) (hnot : ¬ G.HasHamiltonianPath) :
    G.edgeFinset.card ≤ maxEdgesNoHamiltonPath n δ := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hnot' : ¬ (apexCone G).IsHamiltonian := by
    rwa [← hasHamiltonianPath_iff_apexCone_isHamiltonian (by omega)]
  have hub := card_edgeFinset_le_maxEdgesNoHamiltonCycle (n := n + 1) (δ := δ + 1) (G := apexCone G)
    (by rw [Fintype.card_option, hcard]) (by omega) (by omega)
    (by rw [minDegree_apexCone, hmin]) hnot'
  rw [card_edgeFinset_apexCone, hcard, maxEdgesNoHamiltonCycle_succ_eq n δ hδ] at hub
  omega

private def extremalPathGraph (n δ t : ℕ) : SimpleGraph (Fin n) :=
  (extremalCycleGraph (n + 1) (δ + 1) (t + 1)).comap Fin.castSucc

private instance instDecidableRelExtremalPathGraph (n δ t : ℕ) :
    DecidableRel (extremalPathGraph n δ t).Adj := fun i j ↦
  inferInstanceAs (Decidable ((extremalCycleGraph (n + 1) (δ + 1) (t + 1)).Adj
    i.castSucc j.castSucc))

/-- **Exact maximum number of edges without a Hamiltonian path for fixed minimum degree**:
for `2 * δ + 2 ≤ n`, `maxEdgesNoHamiltonPath n δ` is the greatest number of edges in a graph on
`Fin n` with minimum degree `δ` and no Hamiltonian path. -/
theorem isGreatest_card_edgeFinset_not_hasHamiltonianPath_minDegree {n δ : ℕ}
    (hδ : 2 * δ + 2 ≤ n) :
    IsGreatest
      {m : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.minDegree = δ ∧ ¬ G.HasHamiltonianPath ∧ G.edgeFinset.card = m}
      (maxEdgesNoHamiltonPath n δ) := by
  refine ⟨?_, ?_⟩
  · set k := (n - 2) / 2
    let t : ℕ :=
      if (n - δ - 1).choose 2 + δ ^ 2 + δ ≤ (n - k - 1).choose 2 + k ^ 2 + δ then k else δ
    have hδt : δ + 1 ≤ t + 1 := by dsimp [t]; split_ifs <;> omega
    have ht2 : 2 * (t + 1) < n + 1 := by dsimp [t]; split_ifs <;> omega
    let H : SimpleGraph (Fin (n + 1)) := extremalCycleGraph (n + 1) (δ + 1) (t + 1)
    let G : SimpleGraph (Fin n) := extremalPathGraph n δ t
    -- `apexCone G` is isomorphic to `H`, since vertex `Fin.last n` is universal in `H`.
    let e : Option (Fin n) ≃ Fin (n + 1) :=
      { toFun := fun o ↦ Option.casesOn o (Fin.last n) Fin.castSucc
        invFun := fun i ↦ if h : i.val < n then some ⟨i.val, h⟩ else none
        left_inv := fun o ↦ by cases o with | none => simp | some x => simp [x.isLt]
        right_inv := fun i ↦ by
          by_cases h : i.val < n
          · simp [h]
          · simp [h, Fin.ext_iff]; omega }
    have hiso : apexCone G ≃g H := ⟨e, fun {a b} ↦ by
      cases a with
      | none =>
        cases b with
        | none => simp [e]
        | some y =>
          simp only [e, Equiv.coe_fn_mk, apexCone_adj, H, extremalCycleGraph, iff_true]
          exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
            .inr (.inr (.inr (.inl (by dsimp; omega))))⟩
      | some x =>
        cases b with
        | none =>
          simp only [e, Equiv.coe_fn_mk, apexCone_adj, H, extremalCycleGraph, iff_true]
          exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
            .inr (.inr (.inr (.inr (by dsimp; omega))))⟩
        | some y => rfl⟩
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hminH : H.minDegree = δ + 1 := extremalCycleGraph_minDegree (by omega) hδt ht2
    have hminG : G.minDegree = δ := by
      have hm := minDegree_apexCone G
      have hdeg_eq : (apexCone G).minDegree = H.minDegree := by
        apply le_antisymm
        · obtain ⟨u, hu⟩ := H.exists_minimal_degree_vertex
          calc (apexCone G).minDegree ≤ (apexCone G).degree (hiso.symm u) := minDegree_le_degree _ _
            _ = H.minDegree := by rw [← hiso.degree_eq, hiso.apply_symm_apply, ← hu]
        · obtain ⟨u, hu⟩ := (apexCone G).exists_minimal_degree_vertex
          calc H.minDegree ≤ H.degree (hiso u) := minDegree_le_degree _ _
            _ = (apexCone G).minDegree := by rw [hiso.degree_eq, ← hu]
      omega
    have hnotG : ¬ G.HasHamiltonianPath := by
      rw [hasHamiltonianPath_iff_apexCone_isHamiltonian (by rw [Fintype.card_fin]; omega)]
      intro hH
      refine extremalCycleGraph_not_isHamiltonian (by omega) hδt ht2 fun _ ↦ ?_
      obtain ⟨a, c, hc⟩ := hH (by rw [Fintype.card_option, Fintype.card_fin]; omega)
      exact ⟨hiso a, c.map hiso.toHom, hc.map hiso.bijective⟩
    have hedgeG : G.edgeFinset.card = maxEdgesNoHamiltonPath n δ := by
      have h1 := card_edgeFinset_apexCone G
      rw [hiso.card_edgeFinset_eq, Fintype.card_fin] at h1
      have hH_e : H.edgeFinset.card =
          (n + 1 - (t + 1)).choose 2 + (t + 1) ^ 2 - (t + 1) + (δ + 1) :=
        extremalCycleGraph_card_edgeFinset (n := n + 1) (δ := δ + 1) (t := t + 1)
          (by omega) hδt ht2
      have hterm_t := maxEdgesNoHamiltonCycle_succ_term (n := n) (δ := δ) (t := t) (by omega)
      rw [hterm_t] at hH_e
      rw [maxEdgesNoHamiltonPath_def]
      dsimp only [t] at hH_e
      split_ifs at hH_e with hle
      · rw [max_eq_right hle]; omega
      · rw [max_eq_left (le_of_not_ge hle)]; omega
    exact ⟨G, inferInstance, hminG, hnotG, hedgeG⟩
  · rintro _ ⟨G, _, hmin, hnot, rfl⟩
    exact card_edgeFinset_le_maxEdgesNoHamiltonPath (Fintype.card_fin n) hδ hmin hnot

end MinDegreeHamiltonianPath

section ChvatalPathSharpness

private def chvatalPathGraph (n k : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ((k ≤ x.val ∧ k ≤ y.val) ∨ n - k < x.val ∨ n - k < y.val)
  symm.symm _ _ h := ⟨h.1.symm, by tauto⟩
  loopless.irrefl _ h := h.1 rfl

private instance instDecidableRelChvatalPathGraph (n k : ℕ) :
    DecidableRel (chvatalPathGraph n k).Adj := fun x y ↦ by
  dsimp [chvatalPathGraph]; infer_instance

private lemma chvatalPathGraph_not_hasHamiltonianPath {n k : ℕ} (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n) :
    ¬ (chvatalPathGraph n k).HasHamiltonianPath := by
  rw [hasHamiltonianPath_iff_apexCone_isHamiltonian (by rw [Fintype.card_fin]; omega)]
  let S : Finset (Option (Fin n)) :=
    (univ.filter fun i : Fin n ↦ i.val < k).image Option.some
  let T : Finset (Option (Fin n)) :=
    insert none ((univ.filter fun i : Fin n ↦ n - k < i.val).image Option.some)
  have hcard : 3 ≤ Fintype.card (Option (Fin n)) := by
    rw [Fintype.card_option, Fintype.card_fin]; omega
  have hS_ne : S.Nonempty := ⟨some ⟨0, by omega⟩,
    mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩)⟩
  have hN : ∀ u ∈ S, ∀ v : Option (Fin n),
      (apexCone (chvatalPathGraph n k)).Adj u v → v ∈ T := by
    intro u hu v huv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    have hi_lt : i.val < k := (mem_filter.mp hi).2
    cases v with
    | none => exact mem_insert_self none _
    | some j =>
      rw [apexCone_adj] at huv
      simp only [chvatalPathGraph] at huv
      exact mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, by omega⟩))
  have hS_card : S.card = k := by
    rw [card_image_of_injective _ (Option.some_injective _), card_filter_lt_fin (by omega)]
  have hT_card : T.card = k := by
    rw [card_insert_of_notMem (by simp), card_image_of_injective _ (Option.some_injective _)]
    have heq : (univ.filter fun i : Fin n ↦ n - k < i.val) =
        univ.filter fun i : Fin n ↦ n - k + 1 ≤ i.val := by
      ext i; simp only [mem_filter, mem_univ, true_and]; omega
    rw [heq, card_filter_ge_fin (by omega)]; omega
  refine not_isHamiltonian_of_neighbor_subset hcard hS_ne hN (.inr ⟨by omega,
    some ⟨k, by omega⟩, ?_, ?_⟩)
  · intro hmem
    obtain ⟨i, hi, heq⟩ := mem_image.mp hmem
    have hval := congrArg Fin.val (Option.some.inj heq)
    have := (mem_filter.mp hi).2; dsimp at hval; omega
  · intro hmem
    rcases mem_insert.mp hmem with h | hmem
    · cases h
    · obtain ⟨i, hi, heq⟩ := mem_image.mp hmem
      have hval := congrArg Fin.val (Option.some.inj heq)
      have := (mem_filter.mp hi).2; dsimp at hval; omega

/-- **Sharpness of Chvátal's Hamiltonian-path degree condition**: if `d : Fin n → ℕ` (`n ≥ 2`) is
a nondecreasing sequence bounded by `n - 1` such that for some `1 ≤ k` with `2 * k ≤ n` we have
`d ⟨k - 1, _⟩ ≤ k - 1` and `d ⟨n - k, _⟩ ≤ n - k - 1`, then there exists a simple graph `G` on
`Fin n` with `d i ≤ G.degree i` for every `i` and no Hamiltonian path. -/
theorem exists_graph_not_hasHamiltonianPath_of_chvatal_failure {n : ℕ} (hn : 2 ≤ n)
    (d : Fin n → ℕ) (hmono : Monotone d) (hle : ∀ i : Fin n, d i ≤ n - 1)
    {k : ℕ} (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n)
    (hdk : d ⟨k - 1, by omega⟩ ≤ k - 1) (hdnk : d ⟨n - k, by omega⟩ ≤ n - k - 1) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      (∀ i : Fin n, d i ≤ G.degree i) ∧ ¬ G.HasHamiltonianPath := by
  refine ⟨chvatalPathGraph n k, inferInstance, ?_,
    chvatalPathGraph_not_hasHamiltonianPath hk1 h2k⟩
  intro i
  rw [← card_neighborFinset_eq_degree]
  by_cases hi1 : i.val < k
  · have hdi : d i ≤ k - 1 :=
      (hmono (show i ≤ ⟨k - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))).trans hdk
    have hsub : (univ.filter fun j : Fin n ↦ n - k + 1 ≤ j.val) ⊆
        (chvatalPathGraph n k).neighborFinset i := fun j hj ↦ by
      rw [mem_neighborFinset]
      have hj_gt : n - k + 1 ≤ j.val := (mem_filter.mp hj).2
      exact ⟨fun h ↦ by subst h; omega, .inr (.inr (by omega))⟩
    have hcard_f : (univ.filter fun j : Fin n ↦ n - k + 1 ≤ j.val).card = k - 1 := by
      rw [card_filter_ge_fin (by omega)]; omega
    exact hdi.trans (hcard_f ▸ card_le_card hsub)
  · by_cases hi2 : i.val ≤ n - k
    · have hdi : d i ≤ n - k - 1 :=
        (hmono (show i ≤ ⟨n - k, by omega⟩ from Fin.mk_le_mk.mpr hi2)).trans hdnk
      have hsub : ((univ.filter fun j : Fin n ↦ k ≤ j.val).erase i) ⊆
          (chvatalPathGraph n k).neighborFinset i := fun j hj ↦ by
        rw [mem_neighborFinset]
        exact ⟨(mem_erase.mp hj).1.symm, .inl ⟨by omega, (mem_filter.mp (mem_erase.mp hj).2).2⟩⟩
      have himem : i ∈ univ.filter fun j : Fin n ↦ k ≤ j.val :=
        mem_filter.mpr ⟨mem_univ _, by omega⟩
      have hcard_e : ((univ.filter fun j : Fin n ↦ k ≤ j.val).erase i).card = n - k - 1 := by
        rw [card_erase_of_mem himem, card_filter_ge_fin (by omega)]
      exact hdi.trans (hcard_e ▸ card_le_card hsub)
    · have hnb : (chvatalPathGraph n k).neighborFinset i = univ.erase i := by
        ext j; rw [mem_neighborFinset, mem_erase]
        exact ⟨fun h ↦ ⟨h.1.symm, mem_univ _⟩, fun ⟨hne, _⟩ ↦ ⟨hne.symm, .inr (.inl (by omega))⟩⟩
      rw [hnb, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      exact hle i

end ChvatalPathSharpness

end SimpleGraph
