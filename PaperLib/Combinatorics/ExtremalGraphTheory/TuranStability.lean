module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Mathlib.NumberTheory.PrimeCounting

import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleStability
import Mathlib.Tactic.Positivity

/-!
# Turán Edge Bounds, Edge-Deletion Stability, and Erdős's 1938 Multiplicative Bound

This module establishes quantitative Turán edge inequalities, edge-deletion stability theorems for
`K_{r+1}`-free graphs and graphs with few triangles, and Erdős's 1938 theorem bounding sets of
integers without pairwise product divisibilities via an auxiliary bipartite/extremal encoding:

1. **Turán graph edge bound and divisibility equality**: for every `n` and `r > 0`,
   `e(T_{n, r}) ≤ (1 - 1/r) * n² / 2`, with equality if and only if `r ∣ n`.
2. **Turán `k`-edge-deletion stability**: every `n`-vertex `K_{r+1}`-free graph with at least
   `e(T_{n, r}) - k` edges can be made `r`-colorable by deleting at most `k` edges.
3. **Mantel `k`-edge-deletion stability**: specialization at `r = 2`, showing every `n`-vertex
   triangle-free graph with at least `⌊n² / 4⌋ - k` edges becomes bipartite after deleting at
   most `k` edges.
4. **General triangle-to-bipartite deletion bound and sharpness**: every nonempty `n`-vertex graph
   with `⌊n² / 4⌋ - k` edges (`k ∈ ℤ`) and `t` triangles becomes bipartite after deleting at most
   `k + 6t / n` edges, and `C = 6` is the exact least constant (`IsLeast`).
5. **Erdős's 1938 multiplicative-free bound**: any strictly increasing sequence
   `1 < a_1 < ⋯ < a_k ≤ x` in which no term divides the product of two other terms satisfies
   `k ≤ π(x) + x^(2/3)`.

## Main declarations

- `SimpleGraph.card_edgeFinset_turanGraph_le_real`,
  `SimpleGraph.card_edgeFinset_turanGraph_eq_iff_dvd`: exact upper bound and equality
  characterization for `e(T_{n, r})`.
- `SimpleGraph.exists_deleteEdges_colorable_of_cliqueFree`: Turán `k`-edge-deletion stability on
  arbitrary finite vertex types.
- `SimpleGraph.exists_deleteEdges_isBipartite_of_cliqueFree_three`: Mantel `k`-edge-deletion
  stability.
- `SimpleGraph.exists_deleteEdges_isBipartite_of_triangles`,
  `SimpleGraph.isLeast_bipartite_edge_removal_constant`: general `k + 6t/n` bipartite deletion
  bound and sharpness of constant `6`.
- `Nat.card_le_primeCounting_add_rpow_two_thirds`: Erdős's 1938 bound `k ≤ π(x) + x^(2/3)`.
-/

public section

namespace SimpleGraph

open Finset

/-! ### 1. Turán Graph Edge Bound and Divisibility Equality -/

private lemma two_mul_r_mul_turan_diff (n r : ℕ) (hr : 0 < r) :
    2 * (r : ℝ) *
        ((1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2) - ((turanGraph n r).edgeFinset.card : ℝ)) =
      ((n % r : ℕ) : ℝ) * ((r : ℝ) - ((n % r : ℕ) : ℝ)) := by
  set s := n % r
  set q := n / r
  have hs_le_n : s ≤ n := Nat.mod_le n r
  have hs2_le_n2 : s ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hs_le_n 2
  have hr1 : 1 ≤ r := hr
  obtain ⟨k, hk⟩ := Int.even_mul_pred_self (r : ℤ)
  have h_dvd_int : (2 * (r : ℤ)) ∣ ((n : ℤ) ^ 2 - (s : ℤ) ^ 2) * ((r : ℤ) - 1) := by
    refine ⟨q * s * ((r : ℤ) - 1) + q ^ 2 * k, ?_⟩
    have hnq : (n : ℤ) = (r : ℤ) * q + s := by exact_mod_cast (Nat.div_add_mod n r).symm
    rw [hnq]
    linear_combination (q : ℤ) ^ 2 * (r : ℤ) * hk
  have h_dvd : 2 * r ∣ (n ^ 2 - s ^ 2) * (r - 1) := by
    apply Int.ofNat_dvd.mp
    push_cast [hs2_le_n2, hr1]
    exact h_dvd_int
  have h_choose : 2 * s.choose 2 = s * (s - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self s).two_dvd
  have h_card_nat :
      2 * r * (turanGraph n r).edgeFinset.card =
        (n ^ 2 - s ^ 2) * (r - 1) + r * (s * (s - 1)) := by
    change 2 * r * turanNumber n r = _
    rw [turanNumber_eq, mul_add, Nat.mul_div_cancel' h_dvd,
      show 2 * r * s.choose 2 = r * (2 * s.choose 2) by ring, h_choose]
  have h_pred_cast : ((s * (s - 1) : ℕ) : ℝ) = (s : ℝ) * ((s : ℝ) - 1) := by
    cases s with
    | zero => simp
    | succ m => simp
  have h_card_real :
      2 * (r : ℝ) * ((turanGraph n r).edgeFinset.card : ℝ) =
        ((r : ℝ) - 1) * (n : ℝ) ^ 2 - (s : ℝ) * ((r : ℝ) - (s : ℝ)) := by
    have h1 : (((2 * r * (turanGraph n r).edgeFinset.card : ℕ)) : ℝ) =
        (((n ^ 2 - s ^ 2) * (r - 1) + r * (s * (s - 1)) : ℕ) : ℝ) :=
      congrArg Nat.cast h_card_nat
    push_cast [hs2_le_n2, hr1, h_pred_cast] at h1
    rw [h1]
    ring
  have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
  have h_rhs :
      2 * (r : ℝ) * ((1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2)) =
        ((r : ℝ) - 1) * (n : ℝ) ^ 2 := by
    field_simp [hr_ne]
  linear_combination h_rhs - h_card_real

/-- **Turán graph edge upper bound.** For every `n` and `r > 0`, the Turán graph `T_{n, r}` has at
most `(1 - 1/r) * n² / 2` edges. -/
theorem card_edgeFinset_turanGraph_le_real (n r : ℕ) (hr : 0 < r) :
    ((turanGraph n r).edgeFinset.card : ℝ) ≤ (1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2) := by
  have hdiff := two_mul_r_mul_turan_diff n r hr
  have hs_lt : (n % r : ℕ) < r := Nat.mod_lt n hr
  have hprod : (0 : ℝ) ≤ ((n % r : ℕ) : ℝ) * ((r : ℝ) - ((n % r : ℕ) : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr hs_lt.le))
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hsub : (0 : ℝ) ≤
      (1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2) - ((turanGraph n r).edgeFinset.card : ℝ) :=
    nonneg_of_mul_nonneg_right (hdiff ▸ hprod) (by positivity)
  linarith

/-- **Turán graph equality characterization.** For `r > 0`, the Turán graph `T_{n, r}` attains the
upper bound `(1 - 1/r) * n² / 2` if and only if `r ∣ n`. -/
theorem card_edgeFinset_turanGraph_eq_iff_dvd (n r : ℕ) (hr : 0 < r) :
    ((turanGraph n r).edgeFinset.card : ℝ) = (1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2) ↔ r ∣ n := by
  have hdiff := two_mul_r_mul_turan_diff n r hr
  have hs_lt : ((n % r : ℕ) : ℝ) < r := Nat.cast_lt.mpr (Nat.mod_lt n hr)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  constructor
  · intro heq
    have hzero : ((n % r : ℕ) : ℝ) * ((r : ℝ) - ((n % r : ℕ) : ℝ)) = 0 := by
      rw [← hdiff, heq, sub_self, mul_zero]
    rcases mul_eq_zero.mp hzero with hs0 | hsr0
    · exact Nat.dvd_of_mod_eq_zero (Nat.cast_eq_zero.mp hs0)
    · linarith
  · intro hdvd
    have hs0 : n % r = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hmul0 : 2 * (r : ℝ) *
        ((1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2) - ((turanGraph n r).edgeFinset.card : ℝ)) = 0 := by
      rw [hdiff, hs0]; simp
    have hsub0 := (mul_eq_zero.mp hmul0).resolve_left (by positivity)
    linarith

/-! ### 2. Turán and Mantel Edge-Deletion Stability -/

private lemma exists_partition_edge_defect_le {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (m : ℕ) (S : Finset V),
      (∀ t : Finset V, t ⊆ S → G.IsClique t → t.card ≤ m + 1) →
      ∃ c : V → Fin (m + 1),
        (∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then 1 else 0) +
        (∑ u ∈ S, ∑ v ∈ S, if G.Adj u v ∧ c u = c v then 1 else 0) ≤
        (∑ u ∈ S, ∑ v ∈ S, if c u ≠ c v then 1 else 0) := by
  classical
  intro m
  induction m with
  | zero =>
    intro S hS
    refine ⟨fun _ ↦ 0, ?_⟩
    have hno_adj : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v := by
      intro u hu v hv hadj
      have hcl : G.IsClique (({u, v} : Finset V) : Set V) := by
        rw [SimpleGraph.isClique_iff]
        intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact hadj
        · exact hadj.symm
        · exact (hab rfl).elim
      have hsub : ({u, v} : Finset V) ⊆ S := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hcard := hS {u, v} hsub hcl
      rw [Finset.card_pair hadj.ne] at hcard
      omega
    have h1 : (∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ by simp [hno_adj u hu v hv]
    have h2 : (∑ u ∈ S, ∑ v ∈ S, if G.Adj u v ∧ (0 : Fin 1) = 0 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ by simp [hno_adj u hu v hv]
    rw [h1, h2]
    omega
  | succ m ih =>
    intro S hS
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · exact ⟨fun _ ↦ 0, by simp⟩
    obtain ⟨x, hxS, hxmax⟩ := S.exists_max_image (fun v ↦ (S.filter (G.Adj v)).card) hSne
    let W := S.filter (G.Adj x)
    let R := S \ W
    have hW_sub : W ⊆ S := Finset.filter_subset _ _
    have hWR_disj : Disjoint W R := Finset.disjoint_sdiff
    have hWR_union : W ∪ R = S := Finset.union_sdiff_of_subset hW_sub
    have hW_clique : ∀ t : Finset V, t ⊆ W → G.IsClique t → t.card ≤ m + 1 := by
      intro t htW htcl
      have hx_not_mem : x ∉ t := fun hxt ↦ G.loopless.irrefl x (Finset.mem_filter.mp (htW hxt)).2
      have hinsert_sub : insert x t ⊆ S := fun z hz ↦
        (Finset.mem_insert.mp hz).elim (fun h ↦ h ▸ hxS) (fun h ↦ hW_sub (htW h))
      have hinsert_cl : G.IsClique (↑(insert x t) : Set V) := by
        rw [SimpleGraph.isClique_iff] at htcl ⊢
        intro u hu v hv huv
        rw [Finset.mem_coe, Finset.mem_insert] at hu hv
        rcases hu with rfl | hut <;> rcases hv with rfl | hvt
        · exact (huv rfl).elim
        · exact (Finset.mem_filter.mp (htW hvt)).2
        · exact (Finset.mem_filter.mp (htW hut)).2.symm
        · exact htcl hut hvt huv
      have hcard := hS (insert x t) hinsert_sub hinsert_cl
      rw [Finset.card_insert_of_notMem hx_not_mem] at hcard
      omega
    obtain ⟨cW, hcW⟩ := ih W hW_clique
    let c : V → Fin (m + 2) := fun v ↦ if v ∈ W then (cW v).castSucc else Fin.last (m + 1)
    refine ⟨c, ?_⟩
    have hc_W {u : V} (hu : u ∈ W) : c u = (cW u).castSucc := by dsimp [c]; simp [hu]
    have hc_R {u : V} (hu : u ∈ R) : c u = Fin.last (m + 1) := by
      dsimp [c]; simp [(Finset.mem_sdiff.mp hu).2]
    have split_sum (g : V → V → ℕ) :
        (∑ u ∈ S, ∑ v ∈ S, g u v) =
          (∑ u ∈ W, ∑ v ∈ W, g u v) + (∑ u ∈ W, ∑ v ∈ R, g u v) +
          (∑ u ∈ R, ∑ v ∈ W, g u v) + (∑ u ∈ R, ∑ v ∈ R, g u v) := by
      rw [← hWR_union]
      simp_rw [Finset.sum_union hWR_disj, Finset.sum_add_distrib]
      omega
    have hB_WW : (∑ u ∈ W, ∑ v ∈ W, if G.Adj u v ∧ c u = c v then 1 else 0) =
        ∑ u ∈ W, ∑ v ∈ W, if G.Adj u v ∧ cW u = cW v then 1 else 0 :=
      Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ by
        simp [hc_W hu, hc_W hv]
    have hB_WR : (∑ u ∈ W, ∑ v ∈ R, if G.Adj u v ∧ c u = c v then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ by
        simp [hc_W hu, hc_R hv, Fin.castSucc_ne_last]
    have hB_RW : (∑ u ∈ R, ∑ v ∈ W, if G.Adj u v ∧ c u = c v then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ by
        simp [hc_R hu, hc_W hv, (Fin.castSucc_ne_last _).symm]
    have hB_RR : (∑ u ∈ R, ∑ v ∈ R, if G.Adj u v ∧ c u = c v then 1 else 0) =
        ∑ u ∈ R, ∑ v ∈ R, if G.Adj u v then 1 else 0 :=
      Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ by
        simp [hc_R hu, hc_R hv]
    have hC_WW : (∑ u ∈ W, ∑ v ∈ W, if c u ≠ c v then 1 else 0) =
        ∑ u ∈ W, ∑ v ∈ W, if cW u ≠ cW v then 1 else 0 :=
      Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ by
        simp [hc_W hu, hc_W hv]
    have hC_WR : (∑ u ∈ W, ∑ v ∈ R, if c u ≠ c v then 1 else 0) = W.card * R.card := by
      have hinner : ∀ u ∈ W, (∑ v ∈ R, if c u ≠ c v then 1 else 0) = R.card := fun u hu ↦ by
        trans ∑ _v ∈ R, 1
        · exact Finset.sum_congr rfl fun v hv ↦ by simp [hc_W hu, hc_R hv, Fin.castSucc_ne_last]
        · simp
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
    have hC_RW : (∑ u ∈ R, ∑ v ∈ W, if c u ≠ c v then 1 else 0) = R.card * W.card := by
      have hinner : ∀ u ∈ R, (∑ v ∈ W, if c u ≠ c v then 1 else 0) = W.card := fun u hu ↦ by
        trans ∑ _v ∈ W, 1
        · exact Finset.sum_congr rfl fun v hv ↦ by
            simp [hc_R hu, hc_W hv, (Fin.castSucc_ne_last _).symm]
        · simp
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
    have hC_RR : (∑ u ∈ R, ∑ v ∈ R, if c u ≠ c v then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ by simp [hc_R hu, hc_R hv]
    have hAdj_WR_symm : (∑ u ∈ W, ∑ v ∈ R, if G.Adj u v then 1 else 0) =
        ∑ u ∈ R, ∑ v ∈ W, if G.Adj u v then 1 else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by simp [G.adj_comm]
    have hR_deg : (∑ u ∈ R, ∑ v ∈ W, if G.Adj u v then 1 else 0) +
        (∑ u ∈ R, ∑ v ∈ R, if G.Adj u v then 1 else 0) ≤ R.card * W.card := by
      rw [← Finset.sum_add_distrib]
      calc ∑ u ∈ R, ((∑ v ∈ W, if G.Adj u v then 1 else 0) +
              (∑ v ∈ R, if G.Adj u v then 1 else 0))
          ≤ ∑ _u ∈ R, W.card := Finset.sum_le_sum fun u hu ↦ by
            rw [← Finset.sum_union hWR_disj, hWR_union, ← Finset.card_filter]
            exact hxmax u (Finset.sdiff_subset hu)
        _ = R.card * W.card := by simp
    have hmul_comm : W.card * R.card = R.card * W.card := Nat.mul_comm _ _
    rw [split_sum (fun u v ↦ if G.Adj u v then 1 else 0),
        split_sum (fun u v ↦ if G.Adj u v ∧ c u = c v then 1 else 0),
        split_sum (fun u v ↦ if c u ≠ c v then 1 else 0),
        hB_WW, hB_WR, hB_RW, hB_RR, hC_WW, hC_WR, hC_RW, hC_RR]
    omega

/-- **Turán edge-deletion stability.** Every `n`-vertex `K_{r+1}`-free finite simple graph with at
least `e(T_{n, r}) - k` edges can be made `r`-colorable by deleting at most `k` edges. -/
theorem exists_deleteEdges_colorable_of_cliqueFree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r k : ℕ)
    (hcf : G.CliqueFree (r + 1))
    (hedges : (turanGraph (Fintype.card V) r).edgeFinset.card - k ≤ G.edgeFinset.card) :
    ∃ s ⊆ G.edgeFinset, s.card ≤ k ∧ (G.deleteEdges s).Colorable r := by
  classical
  rcases r with _ | r
  · have hempty : IsEmpty V := ⟨fun x ↦ hcf {x} (by simp)⟩
    refine ⟨∅, Finset.empty_subset _, Nat.zero_le k, ⟨⟨isEmptyElim, fun {u} ↦ isEmptyElim u⟩⟩⟩
  · have huniv_clique : ∀ t : Finset V, t ⊆ Finset.univ → G.IsClique t → t.card ≤ r + 1 := by
      intro t _ htcl
      by_contra hlt
      push Not at hlt
      obtain ⟨t', ht't, ht'card⟩ := Finset.exists_subset_card_eq hlt
      exact hcf t' ⟨htcl.subset ht't, ht'card⟩
    obtain ⟨c, hc⟩ := exists_partition_edge_defect_le G r Finset.univ huniv_clique
    let G_in : SimpleGraph V := {
      Adj := fun u v ↦ G.Adj u v ∧ c u = c v
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun u h ↦ G.loopless.irrefl u h.1⟩
    }
    let H_c : SimpleGraph V := {
      Adj := fun u v ↦ c u ≠ c v
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ h rfl⟩
    }
    have sum_adj_eq : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
        (∑ u : V, ∑ v : V, if H.Adj u v then 1 else 0) = 2 * H.edgeFinset.card := by
      intro H _
      have hdeg : ∀ u : V, (∑ v : V, if H.Adj u v then 1 else 0) = H.degree u := fun u ↦ by
        rw [← Finset.card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
        congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
      simp_rw [hdeg, SimpleGraph.sum_degrees_eq_twice_card_edges]
    rw [sum_adj_eq G, sum_adj_eq G_in, sum_adj_eq H_c] at hc
    have hHc_cf : H_c.CliqueFree (r + 2) := by
      intro t ht
      have hcard : (Finset.univ : Finset (Fin (r + 1))).card < t.card := by
        rw [Finset.card_univ, Fintype.card_fin, ht.card_eq]; omega
      obtain ⟨u, hut, v, hvt, huv, hceq⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (fun x _ ↦ Finset.mem_univ (c x))
      exact ht.isClique hut hvt huv hceq
    have hturan : H_c.edgeFinset.card ≤ (turanGraph (Fintype.card V) (r + 1)).edgeFinset.card :=
      hHc_cf.card_edgeFinset_le
    have hsub : G_in.edgeFinset ⊆ G.edgeFinset := by
      intro e he
      induction e using Sym2.ind with | _ u v =>
      exact G.mem_edgeFinset.mpr (G_in.mem_edgeFinset.mp he).1
    refine ⟨G_in.edgeFinset, hsub, by omega, ⟨SimpleGraph.Coloring.mk c ?_⟩⟩
    intro u v hadj hceq
    rw [SimpleGraph.deleteEdges_adj, Finset.mem_coe, SimpleGraph.mem_edgeFinset] at hadj
    exact hadj.2 ⟨hadj.1, hceq⟩

/-- **Mantel edge-deletion stability.** Every `n`-vertex triangle-free finite simple graph with at
least `⌊n² / 4⌋ - k` edges can be made bipartite by removing at most `k` edges. -/
theorem exists_deleteEdges_isBipartite_of_cliqueFree_three {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hG : G.CliqueFree 3) (he : Fintype.card V ^ 2 / 4 - k ≤ G.edgeFinset.card) :
    ∃ s ⊆ G.edgeFinset, s.card ≤ k ∧ (G.deleteEdges s).IsBipartite := by
  rw [← turanNumber_two] at he
  exact exists_deleteEdges_colorable_of_cliqueFree G 2 k hG he

/-! ### 3. Triangle-to-Bipartite Deletion Bound and Sharp Constant 6 -/

private def neighborhoodColor {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (v x : V) : Fin 2 :=
  if G.Adj v x then 1 else 0

private def neighborhoodMonoEdges {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun z ↦
    Sym2.lift ⟨fun x y ↦ decide (neighborhoodColor G v x = neighborhoodColor G v y),
      fun _ _ ↦ by simp [eq_comm]⟩ z = true

private lemma two_mul_card_neighborhoodMonoEdges {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    2 * ((neighborhoodMonoEdges G v).card : ℤ) =
      ∑ x : V, ∑ y : V,
        if G.Adj x y ∧ neighborhoodColor G v x = neighborhoodColor G v y then (1 : ℤ) else 0 := by
  classical
  let c := neighborhoodColor G v
  let S := neighborhoodMonoEdges G v
  have hcard : 2 * S.card =
      (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ c p.1 = c p.2).card := by
    let P := Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ c p.1 = c p.2
    have hmaps : ∀ p ∈ P, s(p.1, p.2) ∈ S := by
      intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [S, neighborhoodMonoEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
        Sym2.lift_mk, decide_eq_true_eq]
      exact hp
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ z ∈ S, (P.filter fun p ↦ s(p.1, p.2) = z).card = 2 := by
      intro z hz
      induction z using Sym2.ind with | _ a b =>
      simp only [S, neighborhoodMonoEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
        Sym2.lift_mk, decide_eq_true_eq] at hz
      have hset : P.filter (fun p ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        exact ⟨fun ⟨_, h⟩ ↦ h, by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hz, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨hz.1.symm, hz.2.symm⟩, Or.inr ⟨rfl, rfl⟩⟩⟩
      rw [hset, Finset.card_pair]
      intro heq
      exact hz.1.ne (Prod.ext_iff.mp heq).1
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum : ((Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ c p.1 = c p.2).card : ℤ) =
      ∑ x : V, ∑ y : V, if G.Adj x y ∧ c x = c y then (1 : ℤ) else 0 := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs <;> simp
  rw [← hsum]; exact_mod_cast hcard

private lemma sum_two_mul_card_neighborhoodMonoEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v : V, (2 * (neighborhoodMonoEdges G v).card : ℤ) =
      2 * (Fintype.card V : ℤ) * (G.edgeFinset.card : ℤ) -
        2 * (∑ x : V, (G.degree x : ℤ) ^ 2) + 12 * ((G.cliqueFinset 3).card : ℤ) := by
  set n := Fintype.card V
  set e := G.edgeFinset.card
  set t := (G.cliqueFinset 3).card
  let c := neighborhoodColor G
  have hswap : ∑ v : V, (2 * (neighborhoodMonoEdges G v).card : ℤ) =
      ∑ x : V, ∑ y : V, ∑ v : V,
        if G.Adj x y ∧ c v x = c v y then (1 : ℤ) else 0 := by
    simp_rw [two_mul_card_neighborhoodMonoEdges]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
  have hinner : ∀ x y : V, G.Adj x y →
      (∑ v : V, if G.Adj x y ∧ c v x = c v y then (1 : ℤ) else 0) =
        (n : ℤ) - (G.degree x : ℤ) - (G.degree y : ℤ) +
          2 * ((G.neighborFinset x ∩ G.neighborFinset y).card : ℤ) := by
    intro x y hxy
    have hpt : ∀ v : V, (if G.Adj x y ∧ c v x = c v y then (1 : ℤ) else 0) =
        1 - (if G.Adj v x then 1 else 0) - (if G.Adj v y then 1 else 0) +
          2 * (if G.Adj v x ∧ G.Adj v y then 1 else 0) := fun v ↦ by
      by_cases hvx : G.Adj v x <;> by_cases hvy : G.Adj v y <;>
        simp [hxy, c, neighborhoodColor, hvx, hvy]
    rw [Finset.sum_congr rfl fun v _ ↦ hpt v]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    have hdx : (∑ v : V, if G.Adj v x then (1 : ℤ) else 0) = (G.degree x : ℤ) := by
      rw [Finset.sum_boole]
      have : Finset.univ.filter (fun v ↦ G.Adj v x) = G.neighborFinset x := by
        ext v; simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
      rw [this, SimpleGraph.card_neighborFinset_eq_degree]
    have hdy : (∑ v : V, if G.Adj v y then (1 : ℤ) else 0) = (G.degree y : ℤ) := by
      rw [Finset.sum_boole]
      have : Finset.univ.filter (fun v ↦ G.Adj v y) = G.neighborFinset y := by
        ext v; simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
      rw [this, SimpleGraph.card_neighborFinset_eq_degree]
    have hcod : (∑ v : V, if G.Adj v x ∧ G.Adj v y then (1 : ℤ) else 0) =
        ((G.neighborFinset x ∩ G.neighborFinset y).card : ℤ) := by
      rw [Finset.sum_boole]
      have : Finset.univ.filter (fun v ↦ G.Adj v x ∧ G.Adj v y) =
          G.neighborFinset x ∩ G.neighborFinset y := by
        ext v; simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
      rw [this]
    rw [hdx, hdy, hcod]
  rw [hswap]
  have hfilt : ∀ x : V, (∑ y : V, ∑ v : V, if G.Adj x y ∧ c v x = c v y then (1 : ℤ) else 0) =
      ∑ y ∈ G.neighborFinset x, ((n : ℤ) - (G.degree x : ℤ) - (G.degree y : ℤ) +
        2 * ((G.neighborFinset x ∩ G.neighborFinset y).card : ℤ)) := by
    intro x
    trans ∑ y : V, if G.Adj x y then
        ((n : ℤ) - (G.degree x : ℤ) - (G.degree y : ℤ) +
          2 * ((G.neighborFinset x ∩ G.neighborFinset y).card : ℤ)) else 0
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hxy : G.Adj x y
      · rw [hinner x y hxy]; simp [hxy]
      · simp [hxy]
    · rw [← Finset.sum_filter]
      congr 1; ext y; simp [SimpleGraph.mem_neighborFinset]
  simp_rw [hfilt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hdeg_sum : (∑ x : V, (G.degree x : ℤ)) = 2 * (e : ℤ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have h1 : (∑ x : V, ∑ _y ∈ G.neighborFinset x, (n : ℤ)) = 2 * (n : ℤ) * (e : ℤ) := by
    simp_rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
    rw [← Finset.sum_mul, hdeg_sum]; ring
  have h2 : (∑ x : V, ∑ _y ∈ G.neighborFinset x, (G.degree x : ℤ)) =
      ∑ x : V, (G.degree x : ℤ) ^ 2 :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, sq]
  have h3 : (∑ x : V, ∑ y ∈ G.neighborFinset x, (G.degree y : ℤ)) =
      ∑ y : V, (G.degree y : ℤ) ^ 2 := by
    trans ∑ x : V, ∑ y : V, if G.Adj x y then (G.degree y : ℤ) else 0
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_filter]; congr 1; ext y; simp [SimpleGraph.mem_neighborFinset]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.sum_filter]
      have : Finset.univ.filter (fun x ↦ G.Adj x y) = G.neighborFinset y := by
        ext x; simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
      rw [this, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, sq]
  have h4 : (∑ x : V, ∑ y ∈ G.neighborFinset x,
      ((G.neighborFinset x ∩ G.neighborFinset y).card : ℤ)) = 6 * (t : ℤ) := by
    exact_mod_cast sum_card_inter_neighborFinset_eq_six_mul_card_cliqueFinset_three G
  rw [h1, h2, h3, h4]
  ring

/-- **Triangle-to-bipartite edge-deletion bound.** Every finite simple graph `G` on `n ≥ 1`
vertices with `⌊n² / 4⌋ - k` edges (`k : ℤ`) and `t` triangles can be made bipartite by removing
at most `k + 6 * t / n` edges. -/
theorem exists_deleteEdges_isBipartite_of_triangles
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℤ)
    (he : (G.edgeFinset.card : ℤ) = (Fintype.card V ^ 2 / 4 : ℕ) - k) :
    ∃ s ⊆ G.edgeFinset,
      (G.deleteEdges s).IsBipartite ∧
      (s.card : ℝ) ≤ (k : ℝ) + 6 * ((G.cliqueFinset 3).card : ℝ) / (Fintype.card V : ℝ) := by
  set n := Fintype.card V
  set e := G.edgeFinset.card
  set t := (G.cliqueFinset 3).card
  let S := neighborhoodMonoEdges G
  have hS_sub : ∀ v, S v ⊆ G.edgeFinset := fun v ↦ Finset.filter_subset _ _
  have hS_col : ∀ v, (G.deleteEdges (S v)).IsBipartite := fun v ↦ by
    refine ⟨⟨neighborhoodColor G v, ?_⟩⟩
    intro x y hxy hceq
    rw [SimpleGraph.deleteEdges_adj] at hxy
    apply hxy.2
    simp only [Finset.mem_coe, S, neighborhoodMonoEdges, Finset.mem_filter,
      SimpleGraph.mem_edgeFinset, Sym2.lift_mk, decide_eq_true_eq]
    exact ⟨hxy.1, hceq⟩
  have hsum_2S := sum_two_mul_card_neighborhoodMonoEdges G
  have hconv : (n : ℤ) * (2 * (e : ℤ)) - (n : ℤ) * ((n ^ 2 / 4 : ℕ) : ℤ) ≤
      ∑ x : V, (G.degree x : ℤ) ^ 2 := by
    let q : ℕ := n / 2
    let m : ℤ := q
    have hm : m * ((n : ℤ) - m) = ((n ^ 2 / 4 : ℕ) : ℤ) := by
      rcases (show n = 2 * q ∨ n = 2 * q + 1 by omega) with hpar | hpar
      · have hdiv : n ^ 2 / 4 = q ^ 2 := by
          rw [hpar, show (2 * q) ^ 2 = 4 * q ^ 2 by ring, Nat.mul_div_cancel_left _ (by norm_num)]
        rw [hdiv, hpar]; push_cast [m]; ring
      · have hdiv : n ^ 2 / 4 = q * (q + 1) := by
          rw [hpar, show (2 * q + 1) ^ 2 = 1 + 4 * (q * (q + 1)) by ring,
            Nat.add_mul_div_left _ _ (by norm_num)]
          simp
        rw [hdiv, hpar]; push_cast [m]; ring
    have hpt : ∀ x : V, (n : ℤ) * (G.degree x : ℤ) - ((n ^ 2 / 4 : ℕ) : ℤ) ≤
        (G.degree x : ℤ) ^ 2 := fun x ↦ by
      rw [← hm]
      have hsub : 0 ≤ ((G.degree x : ℤ) - m) * ((G.degree x : ℤ) - ((n : ℤ) - m)) := by
        rcases (show (n : ℤ) - m = m ∨ (n : ℤ) - m = m + 1 by dsimp [m, q]; omega) with h1 | h2
        · rw [h1]; exact mul_self_nonneg _
        · rw [h2]; by_cases hx : (G.degree x : ℤ) ≤ m <;> nlinarith
      nlinarith
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hpt x
    have hdeg_sum : (∑ x : V, (G.degree x : ℤ)) = 2 * (e : ℤ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hdeg_sum] at hsum
    exact hsum
  have hsum_bound : ∑ v : V, ((S v).card : ℤ) ≤ (n : ℤ) * k + 6 * (t : ℤ) := by
    have h2 : 2 * ∑ v : V, ((S v).card : ℤ) = ∑ v : V, (2 * (S v).card : ℤ) := Finset.mul_sum _ _ _
    nlinarith
  obtain ⟨u, -, hu⟩ := Finset.exists_min_image Finset.univ (fun v ↦ (S v).card) Finset.univ_nonempty
  have hnu : (n : ℤ) * ((S u).card : ℤ) ≤ ∑ v : V, ((S v).card : ℤ) := by
    calc (n : ℤ) * ((S u).card : ℤ) = ∑ _v : V, ((S u).card : ℤ) := by simp [n]
      _ ≤ ∑ v : V, ((S v).card : ℤ) := Finset.sum_le_sum fun v hv ↦ by exact_mod_cast hu v hv
  have hfinal_real : (n : ℝ) * ((S u).card : ℝ) ≤ (n : ℝ) * (k : ℝ) + 6 * (t : ℝ) := by
    exact_mod_cast hnu.trans hsum_bound
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨S u, hS_sub u, hS_col u, ?_⟩
  have hmul : (n : ℝ) * ((k : ℝ) + 6 * (t : ℝ) / (n : ℝ)) = (n : ℝ) * (k : ℝ) + 6 * (t : ℝ) := by
    field_simp
  nlinarith

/-- **Sharpness of the bipartite edge-deletion constant `6`.** The least real constant `C` such
that every nonempty `n`-vertex graph with `⌊n² / 4⌋ - k` edges (`k : ℤ`) and `t` triangles can be
made bipartite by removing at most `k + C * t / n` edges is `C = 6`. -/
theorem isLeast_bipartite_edge_removal_constant :
    IsLeast
      {C : ℝ | ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
        (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℤ),
        (G.edgeFinset.card : ℤ) = (Fintype.card V ^ 2 / 4 : ℕ) - k →
        ∃ s ⊆ G.edgeFinset,
          (G.deleteEdges s).IsBipartite ∧
          (s.card : ℝ) ≤ (k : ℝ) + C * ((G.cliqueFinset 3).card : ℝ) / (Fintype.card V : ℝ)}
      6 := by
  refine ⟨fun V _ _ _ G _ k he ↦ exists_deleteEdges_isBipartite_of_triangles G k he, ?_⟩
  intro C hC
  have hK3 := hC (Fin 3) (⊤ : SimpleGraph (Fin 3)) (-1) (by decide)
  obtain ⟨s, _, hcol, hcard⟩ := hK3
  have hs_pos : 1 ≤ s.card := by
    by_contra h0
    have hemp : s = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hemp
    obtain ⟨f⟩ := hcol
    have h01 : (f 0).val ≠ (f 1).val := fun h ↦ f.valid (by simp) (Fin.ext h)
    have h02 : (f 0).val ≠ (f 2).val := fun h ↦ f.valid (by simp) (Fin.ext h)
    have h12 : (f 1).val ≠ (f 2).val := fun h ↦ f.valid (by simp) (Fin.ext h)
    omega
  have hcard1 : (1 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast hs_pos
  have ht3 : (((⊤ : SimpleGraph (Fin 3)).cliqueFinset 3).card : ℝ) = 1 := by
    have : ((⊤ : SimpleGraph (Fin 3)).cliqueFinset 3).card = 1 := by decide
    exact_mod_cast this
  rw [ht3, Fintype.card_fin] at hcard
  norm_num at hcard
  linarith

end SimpleGraph

/-! ### 4. Erdős's 1938 Multiplicative-Free Bound -/

namespace Nat

private lemma exists_factorization_cube_or_prime (x a : ℕ) (ha1 : 1 < a) (hax : a ≤ x) :
    ∃ b c : ℕ, a = b * c ∧
      ((1 ≤ b ∧ b ^ 3 ≤ x ^ 2) ∨ (b.Prime ∧ b ≤ x)) ∧
      ((1 ≤ c ∧ c ^ 3 ≤ x ^ 2) ∨ (c.Prime ∧ c ≤ x)) := by
  by_cases h : ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ x ≤ p ^ 3
  · obtain ⟨p, hp, hpa, hpx⟩ := h
    have hpa_le : p ≤ a := Nat.le_of_dvd (by omega) hpa
    refine ⟨a / p, p, (Nat.div_mul_cancel hpa).symm, Or.inl ⟨Nat.div_pos hpa_le hp.pos, ?_⟩,
      Or.inr ⟨hp, le_trans hpa_le hax⟩⟩
    have hcube : (a / p) ^ 3 * p ^ 3 ≤ x ^ 2 * p ^ 3 := calc
      (a / p) ^ 3 * p ^ 3 = (a / p * p) ^ 3 := (mul_pow _ _ _).symm
      _ = a ^ 3 := by rw [Nat.div_mul_cancel hpa]
      _ ≤ x ^ 3 := Nat.pow_le_pow_left hax 3
      _ = x ^ 2 * x := pow_succ x 2
      _ ≤ x ^ 2 * p ^ 3 := Nat.mul_le_mul_left _ hpx
    exact Nat.le_of_mul_le_mul_right hcube (pow_pos hp.pos 3)
  · push Not at h
    let D := (Finset.Icc 1 a).filter fun d ↦ d ∣ a ∧ d ^ 3 ≤ x ^ 2
    have h1 : 1 ∈ D := by
      simp only [D, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨le_rfl, by omega⟩, one_dvd a, by nlinarith⟩
    let b := D.max' ⟨1, h1⟩
    have hbD : b ∈ D := Finset.max'_mem D ⟨1, h1⟩
    simp only [D, Finset.mem_filter, Finset.mem_Icc] at hbD
    obtain ⟨⟨hb1, hba_le⟩, hba, hb3⟩ := hbD
    let c := a / b
    have hbc : a = b * c := (Nat.mul_div_cancel' hba).symm
    have hc1 : 1 ≤ c := Nat.div_pos hba_le hb1
    refine ⟨b, c, hbc, Or.inl ⟨hb1, hb3⟩, Or.inl ⟨hc1, ?_⟩⟩
    by_cases hc_eq1 : c = 1
    · rw [hc_eq1]; nlinarith
    · let p := c.minFac
      have hp : p.Prime := Nat.minFac_prime hc_eq1
      have hpc : p ∣ c := Nat.minFac_dvd c
      have hbp_dvd : b * p ∣ a := by rw [hbc]; exact Nat.mul_dvd_mul_left b hpc
      have hpa : p ∣ a := dvd_trans hpc ⟨b, hbc.trans (mul_comm b c)⟩
      have hp3 : p ^ 3 ≤ x := le_of_lt (h p hp hpa)
      have hbp_gt : b < b * p := lt_mul_of_one_lt_right hb1 hp.one_lt
      have hbp3 : x ^ 2 ≤ (b * p) ^ 3 := by
        by_contra hlt
        push Not at hlt
        have hmem : b * p ∈ D := by
          simp only [D, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, Nat.le_of_dvd (by omega) hbp_dvd⟩, hbp_dvd, le_of_lt hlt⟩
        exact not_le_of_gt hbp_gt (Finset.le_max' D (b * p) hmem)
      have hcube : c ^ 3 * (b * p) ^ 3 ≤ x ^ 2 * (b * p) ^ 3 := calc
        c ^ 3 * (b * p) ^ 3 = (b * c) ^ 3 * p ^ 3 := by ring
        _ = a ^ 3 * p ^ 3 := by rw [← hbc]
        _ ≤ x ^ 3 * x := Nat.mul_le_mul (Nat.pow_le_pow_left hax 3) hp3
        _ = x ^ 2 * x ^ 2 := by ring
        _ ≤ x ^ 2 * (b * p) ^ 3 := Nat.mul_le_mul_left _ hbp3
      exact Nat.le_of_mul_le_mul_right hcube (pow_pos (mul_pos hb1 hp.pos) 3)

private lemma le_floor_rpow_two_thirds (x m : ℕ) (hm3 : m ^ 3 ≤ x ^ 2) :
    m ≤ Nat.floor ((x : ℝ) ^ ((2 : ℝ) / 3)) := by
  refine Nat.le_floor ?_
  refine le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) (by positivity) ?_
  calc (m : ℝ) ^ 3 = ((m ^ 3 : ℕ) : ℝ) := (Nat.cast_pow m 3).symm
    _ ≤ ((x ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hm3
    _ = (x : ℝ) ^ (2 : ℝ) := by norm_num
    _ = (x : ℝ) ^ ((2 : ℝ) / 3 * (3 : ℕ)) := by norm_num
    _ = ((x : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) := Real.rpow_mul_natCast (Nat.cast_nonneg x) _ 3

/-- **Erdős's 1938 multiplicative-free bound.** If `1 < a 0 < a 1 < ⋯ < a (k - 1) ≤ x` are natural
numbers such that no term divides the product of any two other terms, then
`k ≤ π(x) + x^(2/3)`. -/
theorem card_le_primeCounting_add_rpow_two_thirds (k x : ℕ) (a : Fin k → ℕ)
    (ha_mono : StrictMono a) (ha_gt : ∀ i, 1 < a i) (ha_le : ∀ i, a i ≤ x)
    (ha_dvd : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → ¬ (a i ∣ a j * a l)) :
    (k : ℝ) ≤ (Nat.primeCounting x : ℝ) + (x : ℝ) ^ ((2 : ℝ) / 3) := by
  classical
  choose b c hprod hb hc using
    fun i ↦ exists_factorization_cube_or_prime x (a i) (ha_gt i) (ha_le i)
  let t := Nat.floor ((x : ℝ) ^ ((2 : ℝ) / 3))
  let V : Finset ℕ := Finset.Icc 1 t ∪ (Finset.range (x + 1)).filter Nat.Prime
  have mem_V : ∀ m : ℕ, ((1 ≤ m ∧ m ^ 3 ≤ x ^ 2) ∨ (m.Prime ∧ m ≤ x)) → m ∈ V := by
    rintro m (⟨hm1, hm3⟩ | ⟨hmp, hmx⟩)
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hm1, le_floor_rpow_two_thirds x m hm3⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmp⟩)
  let v : Fin k → ℕ := fun i ↦ if ∃ j ≠ i, b i = b j ∨ b i = c j then c i else b i
  have hv_mem : ∀ i : Fin k, v i ∈ V := fun i ↦ by
    dsimp only [v]; split_ifs
    · exact mem_V (c i) (hc i)
    · exact mem_V (b i) (hb i)
  have hv_loop : ∀ (i j : Fin k), j ≠ i → (v i = b j ∨ v i = c j) → b i = v i ∧ c i = v i := by
    intro i j hji hvj
    dsimp only [v] at hvj ⊢
    split_ifs at hvj ⊢ with hex
    · obtain ⟨j', hj'i, hbj'⟩ := hex
      by_cases hEq : b i = c i
      · exact ⟨hEq, rfl⟩
      · exfalso
        have hjj' : j' ≠ j := by
          intro rfl
          have hprod_eq : b i * c i = b j' * c j' := by
            rcases hbj' with h1 | h1 <;> rcases hvj with h2 | h2
            · exact (hEq (h1.trans h2.symm)).elim
            · rw [h1, h2]
            · rw [h1, h2, mul_comm]
            · exact (hEq (h1.trans h2.symm)).elim
          exact hj'i (ha_mono.injective ((hprod j').trans (hprod_eq.symm.trans (hprod i).symm)))
        have hdvd1 : b i ∣ a j' := by
          rw [hprod j']
          rcases hbj' with h1 | h1
          · rw [h1]; exact dvd_mul_right _ _
          · rw [h1]; exact dvd_mul_left _ _
        have hdvd2 : c i ∣ a j := by
          rw [hprod j]
          rcases hvj with h2 | h2
          · rw [h2]; exact dvd_mul_right _ _
          · rw [h2]; exact dvd_mul_left _ _
        exact ha_dvd i j' j hj'i.symm hji.symm hjj'
          (by rw [hprod i]; exact mul_dvd_mul hdvd1 hdvd2)
    · exact (hex ⟨j, hji, hvj⟩).elim
  have hv_inj : Function.Injective v := by
    intro i₁ i₂ heq
    by_contra hne
    have hi₂_mem : v i₁ = b i₂ ∨ v i₁ = c i₂ := by
      rw [heq]; dsimp only [v]; split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    have hi₁_mem : v i₂ = b i₁ ∨ v i₂ = c i₁ := by
      rw [← heq]; dsimp only [v]; split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    obtain ⟨hb₁, hc₁⟩ := hv_loop i₁ i₂ (Ne.symm hne) hi₂_mem
    obtain ⟨hb₂, hc₂⟩ := hv_loop i₂ i₁ hne hi₁_mem
    have ha_eq : a i₁ = a i₂ := by rw [hprod i₁, hprod i₂, hb₁, hc₁, hb₂, hc₂, heq]
    exact hne (ha_mono.injective ha_eq)
  have hk_le_V : k ≤ V.card := by
    simpa using Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin k))) v
      (fun i _ ↦ Finset.mem_coe.mpr (hv_mem i)) (fun _ _ _ _ h ↦ hv_inj h)
  have hV_le : V.card ≤ t + Nat.primeCounting x := calc
    V.card ≤ (Finset.Icc 1 t).card + ((Finset.range (x + 1)).filter Nat.Prime).card :=
      Finset.card_union_le _ _
    _ = t + Nat.primeCounting x := by
      simp [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hk_real : (k : ℝ) ≤ (t : ℝ) + (Nat.primeCounting x : ℝ) := by
    exact_mod_cast le_trans hk_le_V hV_le
  have ht_le : (t : ℝ) ≤ (x : ℝ) ^ ((2 : ℝ) / 3) := Nat.floor_le (by positivity)
  linarith

end Nat
