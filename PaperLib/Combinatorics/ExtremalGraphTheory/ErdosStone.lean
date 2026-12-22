module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

import Mathlib.Combinatorics.SimpleGraph.Extremal.ErdosStoneSimonovits
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# The Edge-Count Erdős–Stone Theorem

This module proves the edge-count form of the **Erdős–Stone theorem** directly on top of
Mathlib's minimum-degree version
(`SimpleGraph.eventually_completeEquipartiteGraph_isContained_of_minDegree`), together with the
potential-maximizer peeling lemma, a quantitative lower bound on the Turán edge count, the
complete-bipartite specialization (`p = 2`), and the sharpness witness showing that the quadratic
surplus `η * n ^ 2` cannot be dropped.

1. **Potential-maximizer peeling**: if a finite graph `G` on `n` vertices satisfies
   `(γ + δ) * n ^ 2 ≤ 2 * e(G)` with `γ ≥ 0` and `δ > 0`, then `G` admits an induced subgraph on a
   vertex subset `S` with `δ * n ^ 2 ≤ |S| ^ 2` and minimum degree at least `γ * (|S| - 1)`.
2. **Turán edge-count lower bound**: for every `n` and `r > 0`,
   `(1 - 1 / r) * (n ^ 2 / 2) - r / 8 ≤ e(T(n, r))`.
3. **Edge-count Erdős–Stone theorem**: for every `p ≥ 2`, `N : ℕ`, and `η > 0`, every sufficiently
   large finite graph `G` with at least `e(T(|V|, p - 1)) + η * |V| ^ 2` edges contains both
   `completeEquipartiteGraph p N` and `turanGraph (p * N) p` as subgraphs; in particular (`p = 2`),
   every sufficiently large graph with at least `η * |V| ^ 2` edges contains `K_{N, N}`.
4. **Sharpness**: for every `p ≥ 2`, `N ≥ 1`, and `n : ℕ`, the Turán graph `turanGraph n (p - 1)`
   attains the threshold with `η = 0` yet contains neither `completeEquipartiteGraph p N` nor
   `turanGraph (p * N) p`.

## Main declarations

- `SimpleGraph.exists_induce_minDegree_ge_and_card_ge_of_card_edgeFinset_ge`: potential-maximizer
  peeling lemma extracting a dense induced subgraph of large minimum degree.
- `SimpleGraph.sub_le_card_edgeFinset_turanGraph_real`: quantitative lower bound
  `(1 - 1 / r) * (n ^ 2 / 2) - r / 8 ≤ e(T(n, r))`.
- `SimpleGraph.erdos_stone_of_density`: edge-density form of the Erdős–Stone theorem.
- `SimpleGraph.erdos_stone`: edge-count Erdős–Stone theorem yielding
  `completeEquipartiteGraph p N ⊑ G`.
- `SimpleGraph.erdos_stone_turanGraph`: edge-count Erdős–Stone theorem yielding
  `turanGraph (p * N) p ⊑ G`.
- `SimpleGraph.erdos_stone_completeBipartiteGraph`: bipartite specialization (`p = 2`) yielding
  `completeBipartiteGraph (Fin N) (Fin N) ⊑ G`.
- `SimpleGraph.not_completeEquipartiteGraph_isContained_turanGraph`,
  `SimpleGraph.not_turanGraph_isContained_turanGraph`: sharpness witnesses showing that the
  quadratic surplus `η * |V| ^ 2` cannot be omitted.

## References

- P. Erdős and A. H. Stone, *On the structure of linear graphs*, Bull. Amer. Math. Soc. **52**
  (1946), 1087–1091.
- B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics **184**, Springer (1998),
  Chapter IV.
-/

public section

namespace SimpleGraph

open Finset

/-! ### 1. Potential-Maximizer Peeling Lemma -/

private lemma card_edgeFinset_induce_erase {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : S) :
    (G.induce (S.erase x.val : Set V)).edgeFinset.card =
      (G.induce (S : Set V)).edgeFinset.card - (G.induce (S : Set V)).degree x := by
  let H : SimpleGraph S := G.induce (S : Set V)
  let e : G.induce (S.erase x.val : Set V) ≃g H.induce ({x}ᶜ : Set S) :=
    { toFun := fun v ↦
        ⟨⟨v.val, mem_of_mem_erase v.property⟩,
          fun h ↦ (mem_erase.mp v.property).1 (congrArg Subtype.val h)⟩
      invFun := fun v ↦
        ⟨v.val.val, mem_erase.mpr ⟨fun h ↦ v.property (Subtype.ext h), v.val.property⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  rw [e.card_edgeFinset_eq, H.card_edgeFinset_induce_compl_singleton x,
    H.card_edgeFinset_deleteIncidenceSet x]

private lemma twice_card_edgeFinset_le_mul_pred {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * G.edgeFinset.card ≤ Fintype.card V * (Fintype.card V - 1) := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  calc
    ∑ v : V, G.degree v ≤ ∑ _v : V, (Fintype.card V - 1) :=
      Finset.sum_le_sum fun v _ ↦ Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
    _ = Fintype.card V * (Fintype.card V - 1) := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- **Potential-maximizer peeling lemma.** If a finite graph `G` on `V` has at least
`((γ + δ) / 2) * |V| ^ 2` edges with `0 ≤ γ` and `0 < δ`, then `G` has an induced subgraph on a
subset `S ⊆ V` with `δ * |V| ^ 2 ≤ |S| ^ 2` and minimum degree at least `γ * (|S| - 1)`. -/
theorem exists_induce_minDegree_ge_and_card_ge_of_card_edgeFinset_ge
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hE : (γ + δ) * (Fintype.card V : ℝ) ^ 2 ≤ 2 * (G.edgeFinset.card : ℝ)) :
    ∃ S : Finset V,
      δ * (Fintype.card V : ℝ) ^ 2 ≤ (S.card : ℝ) ^ 2 ∧
      γ * ((S.card : ℝ) - 1) ≤ ((G.induce (S : Set V)).minDegree : ℝ) := by
  classical
  cases isEmpty_or_nonempty V with
  | inl hV =>
    refine ⟨∅, ?_, ?_⟩
    · simp [Fintype.card_eq_zero]
    · simp only [Finset.card_empty, Nat.cast_zero, zero_sub, mul_neg, mul_one]
      linarith [Nat.cast_nonneg (α := ℝ) (G.induce ((∅ : Finset V) : Set V)).minDegree]
  | inr hV =>
    let Φ : Finset V → ℝ := fun S ↦
      2 * ((G.induce (S : Set V)).edgeFinset.card : ℝ) -
        γ * (S.card : ℝ) * ((S.card : ℝ) - 1)
    obtain ⟨S, -, hSmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset V)) Φ
      Finset.univ_nonempty
    have huniv_iso : G.induce ((Finset.univ : Finset V) : Set V) ≃g G :=
      { toFun := Subtype.val
        invFun := fun v ↦ ⟨v, Finset.mem_univ v⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    have hΦ_univ : δ * (Fintype.card V : ℝ) ^ 2 ≤ Φ Finset.univ := by
      dsimp [Φ]
      rw [huniv_iso.card_edgeFinset_eq]
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
    have hΦ_S : δ * (Fintype.card V : ℝ) ^ 2 ≤ Φ S :=
      hΦ_univ.trans (hSmax Finset.univ (Finset.mem_univ _))
    have hcardV_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hΦ_S_pos : 0 < Φ S := lt_of_lt_of_le (by positivity) hΦ_S
    have hS_ne : S.Nonempty := by
      by_contra hS_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
      have hΦ_empty : Φ S = 0 := by
        subst hS_empty
        have hzero : (G.induce ((∅ : Finset V) : Set V)).edgeFinset.card = 0 := by
          have hle := twice_card_edgeFinset_le_mul_pred (G.induce ((∅ : Finset V) : Set V))
          have hcard_empty : Fintype.card ((∅ : Finset V) : Set V) = 0 := Fintype.card_coe _
          rw [hcard_empty] at hle
          omega
        simp [Φ, hzero]
      linarith
    have hS_pos : 1 ≤ S.card := hS_ne.card_pos
    have hS_card_ge : δ * (Fintype.card V : ℝ) ^ 2 ≤ (S.card : ℝ) ^ 2 := by
      have h2e : 2 * ((G.induce (S : Set V)).edgeFinset.card : ℝ) ≤
          (S.card : ℝ) * ((S.card : ℝ) - 1) := by
        have hnat := twice_card_edgeFinset_le_mul_pred (G.induce (S : Set V))
        have hcard_S : Fintype.card (S : Set V) = S.card := Fintype.card_coe S
        rw [hcard_S] at hnat
        have hcast : (2 * ((G.induce (S : Set V)).edgeFinset.card : ℝ)) ≤
            ((S.card * (S.card - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_mul, Nat.cast_sub hS_pos, Nat.cast_one] at hcast
        exact hcast
      have hsub_nonneg : (0 : ℝ) ≤ (S.card : ℝ) - 1 := by
        have : (1 : ℝ) ≤ S.card := by exact_mod_cast hS_pos
        linarith
      have hγ_term : 0 ≤ γ * (S.card : ℝ) * ((S.card : ℝ) - 1) := by positivity
      have hΦ_le : Φ S ≤ (S.card : ℝ) ^ 2 := by
        dsimp [Φ]
        nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
      exact hΦ_S.trans hΦ_le
    refine ⟨S, hS_card_ge, ?_⟩
    have : Nonempty (S : Set V) := hS_ne.to_subtype
    obtain ⟨x, hx⟩ := exists_minimal_degree_vertex (G.induce (S : Set V))
    rw [hx]
    let T := S.erase x.val
    have hT_le : Φ T ≤ Φ S := hSmax T (Finset.mem_univ T)
    have hT_card : (T.card : ℝ) = (S.card : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem x.property, Nat.cast_sub hS_pos, Nat.cast_one]
    have hdeg_le : (G.induce (S : Set V)).degree x ≤ (G.induce (S : Set V)).edgeFinset.card := by
      rw [← card_incidenceFinset_eq_degree]
      exact Finset.card_le_card ((G.induce (S : Set V)).incidenceFinset_subset x)
    have hT_edges : ((G.induce (T : Set V)).edgeFinset.card : ℝ) =
        ((G.induce (S : Set V)).edgeFinset.card : ℝ) - ((G.induce (S : Set V)).degree x : ℝ) := by
      rw [card_edgeFinset_induce_erase G S x, Nat.cast_sub hdeg_le]
    dsimp [Φ] at hT_le
    rw [hT_edges, hT_card] at hT_le
    linarith

/-! ### 2. Turán Edge-Count Lower Bound -/

/-- **Turán graph edge lower bound.** For every `n` and `r > 0`, the Turán graph `T(n, r)` has at
least `(1 - 1 / r) * (n ^ 2 / 2) - r / 8` edges. -/
theorem sub_le_card_edgeFinset_turanGraph_real (n r : ℕ) (hr : 0 < r) :
    (1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2) - (r : ℝ) / 8 ≤
      ((turanGraph n r).edgeFinset.card : ℝ) := by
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
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
  have h_diff :
      2 * (r : ℝ) *
          ((1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2) - ((turanGraph n r).edgeFinset.card : ℝ)) =
        (s : ℝ) * ((r : ℝ) - (s : ℝ)) := by
    have h_rhs :
        2 * (r : ℝ) * ((1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2)) =
          ((r : ℝ) - 1) * (n : ℝ) ^ 2 := by
      field_simp [hr_ne]
    linear_combination h_rhs - h_card_real
  have h_amgm : (s : ℝ) * ((r : ℝ) - (s : ℝ)) ≤ (r : ℝ) ^ 2 / 4 := by
    nlinarith [sq_nonneg ((s : ℝ) - (r : ℝ) / 2)]
  have h_mul :
      2 * (r : ℝ) *
          ((1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2) - ((turanGraph n r).edgeFinset.card : ℝ)) ≤
        2 * (r : ℝ) * ((r : ℝ) / 8) := by
    linarith
  have h_bound :
      (1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2) - ((turanGraph n r).edgeFinset.card : ℝ) ≤
        (r : ℝ) / 8 :=
    le_of_mul_le_mul_left h_mul (by positivity)
  linarith

/-! ### 3. Edge-Count Erdős–Stone Theorems -/

private lemma iso_minDegree_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : G.minDegree = H.minDegree :=
  le_antisymm (e.toCopy.minDegree_mono e.surjective)
    (e.symm.toCopy.minDegree_mono e.symm.surjective)

/-- **Edge-density Erdős–Stone theorem.** For every positive integer `r`, `N : ℕ`, and `η > 0`,
there exists `n₀ : ℕ` such that every finite graph `G` on at least `n₀` vertices with at least
`(1 - 1 / r + η) * (|V| ^ 2 / 2)` edges contains a copy of `completeEquipartiteGraph (r + 1) N`. -/
theorem erdos_stone_of_density {r : ℕ} (hr : 0 < r) (N : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      n₀ ≤ Fintype.card V →
      (1 - 1 / (r : ℝ) + η) * ((Fintype.card V : ℝ) ^ 2 / 2) ≤ (G.edgeFinset.card : ℝ) →
      completeEquipartiteGraph (r + 1) N ⊑ G := by
  have hη4 : 0 < η / 4 := by positivity
  obtain ⟨M_ES, hES⟩ :=
    Filter.eventually_atTop.mp
      (eventually_completeEquipartiteGraph_isContained_of_minDegree hη4 r N)
  let M : ℕ := max (max M_ES 2) ⌈4 / η⌉₊
  let K : ℕ := ⌈2 / η⌉₊ + 1
  refine ⟨M * K, fun {V} _ G _ hn hE ↦ ?_⟩
  let γ : ℝ := 1 - 1 / (r : ℝ) + η / 2
  have hγ_nonneg : 0 ≤ γ := by
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hdiv : 1 / (r : ℝ) ≤ 1 := div_le_one_of_le₀ hr1 (by positivity)
    dsimp [γ]
    linarith
  have hE_peel : (γ + η / 2) * (Fintype.card V : ℝ) ^ 2 ≤ 2 * (G.edgeFinset.card : ℝ) := by
    dsimp [γ]
    linarith
  obtain ⟨S, hS_card_sq, hS_minDeg⟩ :=
    exists_induce_minDegree_ge_and_card_ge_of_card_edgeFinset_ge G hγ_nonneg (by positivity) hE_peel
  have hK_ge_one : (1 : ℝ) ≤ K := by
    dsimp [K]
    exact_mod_cast Nat.succ_pos _
  have hK_ge_div : 2 / η ≤ (K : ℝ) := by
    calc
      2 / η ≤ (⌈2 / η⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (K : ℝ) := by
        dsimp [K]
        exact_mod_cast Nat.le_succ _
  have hK_sq : 1 ≤ (η / 2) * (K : ℝ) ^ 2 := by
    have hK_sq_ge : 2 / η ≤ (K : ℝ) ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hK_sq_ge (show (0 : ℝ) ≤ η / 2 by positivity)
    have hcancel : (η / 2) * (2 / η) = 1 := by field_simp
    linarith
  have hM_le_S : M ≤ S.card := by
    have hn_cast : (M : ℝ) * (K : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    have hM_sq : (M : ℝ) ^ 2 ≤ (S.card : ℝ) ^ 2 := by
      calc
        (M : ℝ) ^ 2 = (M : ℝ) ^ 2 * 1 := by ring
        _ ≤ (M : ℝ) ^ 2 * ((η / 2) * (K : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hK_sq (sq_nonneg _)
        _ = (η / 2) * ((M : ℝ) * (K : ℝ)) ^ 2 := by ring
        _ ≤ (η / 2) * (Fintype.card V : ℝ) ^ 2 := by
          gcongr
        _ ≤ (S.card : ℝ) ^ 2 := hS_card_sq
    have hM_real : (M : ℝ) ≤ (S.card : ℝ) := by nlinarith
    exact_mod_cast hM_real
  have hM_ES_le : M_ES ≤ S.card :=
    (le_trans (le_max_left M_ES 2) (le_max_left _ _)).trans hM_le_S
  have h2_le_S : 2 ≤ S.card :=
    (le_trans (le_max_right M_ES 2) (le_max_left _ _)).trans hM_le_S
  have h4_le_S : 4 / η ≤ (S.card : ℝ) := by
    calc
      4 / η ≤ (⌈4 / η⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (M : ℝ) := by exact_mod_cast le_max_right (max M_ES 2) ⌈4 / η⌉₊
      _ ≤ (S.card : ℝ) := by exact_mod_cast hM_le_S
  have hγ_le_one : γ ≤ 1 := by
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    have : Nonempty (S : Set V) := hS_ne.to_subtype
    have hcard_S : Fintype.card (S : Set V) = S.card := Fintype.card_coe S
    have hlt : (G.induce (S : Set V)).minDegree < S.card := by
      rw [← hcard_S]
      exact (G.induce (S : Set V)).minDegree_lt_card
    have hle_pred : ((G.induce (S : Set V)).minDegree : ℝ) ≤ (S.card : ℝ) - 1 := by
      have : (G.induce (S : Set V)).minDegree ≤ S.card - 1 := Nat.le_sub_one_of_lt hlt
      have hcast : ((G.induce (S : Set V)).minDegree : ℝ) ≤ ((S.card - 1 : ℕ) : ℝ) := by
        exact_mod_cast this
      rw [Nat.cast_sub (by omega), Nat.cast_one] at hcast
      exact hcast
    have hpos : (0 : ℝ) < (S.card : ℝ) - 1 := by
      have : (2 : ℝ) ≤ S.card := by exact_mod_cast h2_le_S
      linarith
    have hmul : γ * ((S.card : ℝ) - 1) ≤ 1 * ((S.card : ℝ) - 1) := by linarith
    exact le_of_mul_le_mul_right hmul hpos
  have hminDeg_S :
      (1 - 1 / (r : ℝ) + η / 4) * (S.card : ℝ) ≤ ((G.induce (S : Set V)).minDegree : ℝ) := by
    have hηS : 1 ≤ (η / 4) * (S.card : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left h4_le_S (show (0 : ℝ) ≤ η / 4 by positivity)
      have hcancel : (η / 4) * (4 / η) = 1 := by field_simp
      linarith
    dsimp [γ] at hS_minDeg hγ_le_one ⊢
    linarith
  let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let H : SimpleGraph (Fin S.card) := (G.induce (S : Set V)).comap e.symm
  let φ : H ≃g G.induce (S : Set V) := { e.symm with map_rel_iff' := Iff.rfl }
  have hminDeg_H : (H.minDegree : ℝ) ≥ (1 - 1 / (r : ℝ) + η / 4) * (S.card : ℝ) := by
    rw [iso_minDegree_eq φ]
    exact hminDeg_S
  have hsub_H : completeEquipartiteGraph (r + 1) N ⊑ H := hES S.card hM_ES_le hminDeg_H
  have hH_le_S : H ⊑ G.induce (S : Set V) := ⟨φ.toCopy⟩
  have hS_le_G : G.induce (S : Set V) ⊑ G := ⟨Copy.induce G (S : Set V)⟩
  exact hsub_H.trans (hH_le_S.trans hS_le_G)

/-- **Edge-count Erdős–Stone theorem (complete equipartite form).** For all `p ≥ 2`, `N : ℕ`, and
`η > 0`, there exists `n₀ : ℕ` such that every finite graph `G` on `n ≥ n₀` vertices with at least
`e(T(n, p - 1)) + η * n ^ 2` edges contains `completeEquipartiteGraph p N` as a subgraph. -/
theorem erdos_stone {p : ℕ} (hp : 2 ≤ p) (N : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      n₀ ≤ Fintype.card V →
      ((turanGraph (Fintype.card V) (p - 1)).edgeFinset.card : ℝ) +
          η * (Fintype.card V : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ) →
      completeEquipartiteGraph p N ⊑ G := by
  let r := p - 1
  have hr : 0 < r := by omega
  have hrp : r + 1 = p := by omega
  obtain ⟨n₁, hn₁⟩ := erdos_stone_of_density hr N hη
  refine ⟨max n₁ (max 1 ⌈(r : ℝ) / (4 * η)⌉₊), fun {V} _ G _ hn hE ↦ ?_⟩
  have hn1 : n₁ ≤ Fintype.card V := (le_max_left _ _).trans hn
  have h1_le : 1 ≤ Fintype.card V :=
    (le_trans (le_max_left 1 _) (le_max_right _ _)).trans hn
  have hdiv_le : (r : ℝ) / (4 * η) ≤ (Fintype.card V : ℝ) := by
    calc
      (r : ℝ) / (4 * η) ≤ (⌈(r : ℝ) / (4 * η)⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (max 1 ⌈(r : ℝ) / (4 * η)⌉₊ : ℝ) := by exact_mod_cast le_max_right 1 _
      _ ≤ (Fintype.card V : ℝ) := by
        exact_mod_cast (le_max_right n₁ (max 1 ⌈(r : ℝ) / (4 * η)⌉₊)).trans hn
  have hn_le_sq : (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast h1_le
    nlinarith
  have hr_surplus : (r : ℝ) / 8 ≤ (η / 2) * (Fintype.card V : ℝ) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (hdiv_le.trans hn_le_sq)
      (show (0 : ℝ) ≤ η / 2 by positivity)
    have hcancel : (η / 2) * ((r : ℝ) / (4 * η)) = (r : ℝ) / 8 := by
      field_simp [hη.ne']
      ring
    linarith
  have hturan := sub_le_card_edgeFinset_turanGraph_real (Fintype.card V) r hr
  have hdens :
      (1 - 1 / (r : ℝ) + η) * ((Fintype.card V : ℝ) ^ 2 / 2) ≤ (G.edgeFinset.card : ℝ) := by
    linarith
  rw [← hrp]
  exact hn₁ G hn1 hdens

/-- **Edge-count Erdős–Stone theorem (Turán-graph form).** For all `p ≥ 2`, `N : ℕ`, and `η > 0`,
there exists `n₀ : ℕ` such that every finite graph `G` on `n ≥ n₀` vertices with at least
`e(T(n, p - 1)) + η * n ^ 2` edges contains `turanGraph (p * N) p` as a subgraph. -/
theorem erdos_stone_turanGraph {p : ℕ} (hp : 2 ≤ p) (N : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      n₀ ≤ Fintype.card V →
      ((turanGraph (Fintype.card V) (p - 1)).edgeFinset.card : ℝ) +
          η * (Fintype.card V : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ) →
      turanGraph (p * N) p ⊑ G := by
  obtain ⟨n₀, hn₀⟩ := erdos_stone hp N hη
  refine ⟨n₀, fun {V} _ G _ hn hE ↦ ?_⟩
  exact (isContained_congr_left (completeEquipartiteGraph.turanGraph (r := p) (t := N))).mp
    (hn₀ G hn hE)

private def completeEquipartiteGraphTwoIso (N : ℕ) :
    completeEquipartiteGraph 2 N ≃g completeBipartiteGraph (Fin N) (Fin N) where
  toFun := fun p ↦ if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  invFun := Sum.elim (fun j ↦ (0, j)) (fun j ↦ (1, j))
  left_inv := fun ⟨i, j⟩ ↦ by fin_cases i <;> rfl
  right_inv := fun x ↦ by cases x <;> rfl
  map_rel_iff' := fun {u v} ↦ by
    rcases u with ⟨i₁, j₁⟩
    rcases v with ⟨i₂, j₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;> simp [completeBipartiteGraph_adj]

/-- **Bipartite Erdős–Stone theorem (`p = 2`).** For every `N : ℕ` and `η > 0`, there exists
`n₀ : ℕ` such that every finite graph `G` on `n ≥ n₀` vertices with at least `η * n ^ 2` edges
contains `completeBipartiteGraph (Fin N) (Fin N)` as a subgraph. -/
theorem erdos_stone_completeBipartiteGraph (N : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      n₀ ≤ Fintype.card V →
      η * (Fintype.card V : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ) →
      completeBipartiteGraph (Fin N) (Fin N) ⊑ G := by
  obtain ⟨n₀, hn₀⟩ := erdos_stone (p := 2) (by omega) N hη
  refine ⟨n₀, fun {V} _ G _ hn hE ↦ ?_⟩
  have ht1 : (turanGraph (Fintype.card V) (2 - 1)).edgeFinset.card = 0 := by
    change turanNumber (Fintype.card V) 1 = 0
    rw [turanNumber_eq, Nat.mod_one]
    simp
  have hE' :
      ((turanGraph (Fintype.card V) (2 - 1)).edgeFinset.card : ℝ) +
          η * (Fintype.card V : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ) := by
    rw [ht1, Nat.cast_zero, zero_add]
    exact hE
  exact (isContained_congr_left (completeEquipartiteGraphTwoIso N)).mp (hn₀ G hn hE')

/-! ### 4. Sharpness Witnesses -/

/-- **Sharpness witness for the Erdős–Stone theorem.** For every `p ≥ 2`, `N ≥ 1`, and `n : ℕ`,
the Turán graph `turanGraph n (p - 1)` contains no copy of `completeEquipartiteGraph p N`. In
particular, the positive quadratic surplus `η * |V| ^ 2` in `SimpleGraph.erdos_stone` is
essential even for arbitrarily large vertex sets `Fin n` (`n ≥ 2`). -/
theorem not_completeEquipartiteGraph_isContained_turanGraph
    {p N : ℕ} (hp : 2 ≤ p) (hN : 1 ≤ N) (n : ℕ) :
    ¬ completeEquipartiteGraph p N ⊑ turanGraph n (p - 1) := by
  intro hsub
  have hclique : (⊤ : SimpleGraph (Fin p)) ⊑ completeEquipartiteGraph p N :=
    ⟨⟨⟨fun i ↦ (i, ⟨0, by omega⟩), fun {i j} hij ↦ by
        simpa [completeEquipartiteGraph_adj] using hij⟩,
      fun i j h ↦ congrArg Prod.fst h⟩⟩
  have htop : (⊤ : SimpleGraph (Fin p)) ⊑ turanGraph n (p - 1) := hclique.trans hsub
  have hcf : (turanGraph n (p - 1)).CliqueFree p := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ p)] using
      turanGraph_cliqueFree (n := n) (r := p - 1) (by omega)
  rw [cliqueFree_iff_isEmpty_copy_top_fin] at hcf
  exact hcf.false htop.some

/-- **Sharpness witness for the Turán-graph Erdős–Stone theorem.** For every `p ≥ 2`, `N ≥ 1`, and
`n : ℕ`, the Turán graph `turanGraph n (p - 1)` contains no copy of `turanGraph (p * N) p`. -/
theorem not_turanGraph_isContained_turanGraph
    {p N : ℕ} (hp : 2 ≤ p) (hN : 1 ≤ N) (n : ℕ) :
    ¬ turanGraph (p * N) p ⊑ turanGraph n (p - 1) := by
  rw [← isContained_congr_left (completeEquipartiteGraph.turanGraph (r := p) (t := N))]
  exact not_completeEquipartiteGraph_isContained_turanGraph hp hN n

end SimpleGraph
