module

public import PaperLib.Combinatorics.ExtremalGraphTheory.LocallySparse.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Recursive Tree-Viability Thresholds, Stability, and Iterative Pruning

This module develops the threshold sequences, recursive `(d, F)`-viability predicate, single-vertex
stability lemma, and iterative edge/vertex pruning theorem underlying the Fox–Nenadov–Pham
host-induced tree embedding theorem:

1. **Threshold sequences (`SimpleGraph.treeB`, `SimpleGraph.treeM`, `SimpleGraph.treeD`)**:
   recursive obstruction-count multiplier `B_d`, degree-threshold multiplier `M_d`, and target
   degree lower bound `D(d, s) = (4 / c₀) ^ (k - s) * M_d * t'`.
2. **Recursive `(d, F)`-viability (`SimpleGraph.treeViable`, `SimpleGraph.treeCand`)**: a vertex
   `y` is `(0, F)`-viable unconditionally, and `(d + 1, F)`-viable when `#F ≤ k` and at least
   `D(d + 1, #F)` `H`-neighbors `z ∉ F` of `y` with no `Γ`-edges to `F` are
   `(d, insert y F)`-viable.
3. **Single-vertex stability (`SimpleGraph.ncard_not_treeViable_insert_le`)**: by neighborhood
   non-adjacency sieving in `(c₀, t')`-locally sparse graphs and double counting, inserting a single
   forbidden vertex `x` breaks `(d, F)`-viability for at most `B_d * t'` vertices `x`.
4. **Iterative pruning (`SimpleGraph.exists_viable_root_vertex`)**: running `k - 1` rounds of
   deleting bad edges and isolating vertices of low remaining degree extracts a `(k - 1, ∅)`-viable
   root vertex whenever `H` has at least `(2 + ∑ j < k - 1, (B_j + (4 / c₀) ^ k * M_{j + 1})) *
   t' * |V|` edges.

## Main declarations

* `SimpleGraph.treeB`, `SimpleGraph.treeM`, `SimpleGraph.treeD`, `SimpleGraph.treeB_nonneg`,
  `SimpleGraph.one_le_treeM`, `SimpleGraph.treeM_succ_gt`, `SimpleGraph.treeM_mul_le_treeD`.
* `SimpleGraph.treeViable`, `SimpleGraph.treeCand`, `SimpleGraph.mem_treeCand`,
  `SimpleGraph.treeViable_succ_iff`, `SimpleGraph.treeViable_of_succ`.
* `SimpleGraph.ncard_not_treeViable_insert_le`.
* `SimpleGraph.exists_viable_root_vertex`.

## References

* Laihao Ding, Jun Gao, Hong Liu, Bingyu Luan, Shumin Sun, *Induced even cycles in locally
  sparse graphs*, arXiv:2411.12659 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset

universe u

namespace SimpleGraph

/-! ### 1. Threshold Sequences `treeB`, `treeM`, and `treeD` -/

section ThresholdSequences

/-- Recursive obstruction-count multiplier `B_d` in `(d, F)`-viability stability, defined by
`B_0 = 0` and `B_{d + 1} = 1 + (4 / c₀) * B_d`. -/
noncomputable def treeB (c₀ : ℝ) : ℕ → ℝ
  | 0 => 0
  | d + 1 => 1 + (4 / c₀) * treeB c₀ d

/-- Recursive degree-threshold multiplier `M_d` in `(d, F)`-viability, defined by `M_0 = 1` and
`M_{d + 1} = max (M_d) ((k : ℝ) * B_d + 4 / c₀ + 1)`. -/
noncomputable def treeM (k : ℕ) (c₀ : ℝ) : ℕ → ℝ
  | 0 => 1
  | d + 1 => max (treeM k c₀ d) ((k : ℝ) * treeB c₀ d + 4 / c₀ + 1)

/-- Target degree lower bound `D(d, s) = (4 / c₀) ^ (k - s) * M_d * t'` at lookahead depth `d`
with `s` forbidden vertices. -/
noncomputable def treeD (k : ℕ) (c₀ t' : ℝ) (d s : ℕ) : ℝ :=
  (4 / c₀) ^ (k - s) * treeM k c₀ d * t'

/-- The obstruction-count multiplier `treeB c₀ d` is nonnegative whenever `0 < c₀`. -/
theorem treeB_nonneg {c₀ : ℝ} (hc₀ : 0 < c₀) : ∀ d : ℕ, 0 ≤ treeB c₀ d
  | 0 => by dsimp only [treeB]; exact le_rfl
  | d + 1 => by
      have ih := treeB_nonneg hc₀ d
      dsimp only [treeB]; positivity

/-- The degree-threshold multiplier `treeM k c₀ d` is always at least `1`. -/
theorem one_le_treeM (k : ℕ) (c₀ : ℝ) : ∀ d : ℕ, 1 ≤ treeM k c₀ d
  | 0 => by dsimp only [treeM]; exact le_rfl
  | d + 1 => by
      dsimp only [treeM]
      exact (one_le_treeM k c₀ d).trans (le_max_left _ _)

private lemma treeM_le_succ (k : ℕ) (c₀ : ℝ) (d : ℕ) :
    treeM k c₀ d ≤ treeM k c₀ (d + 1) := by
  dsimp only [treeM]
  exact le_max_left _ _

/-- At each successor depth `d + 1`, `treeM k c₀ (d + 1)` strictly exceeds
`(k : ℝ) * treeB c₀ d + 4 / c₀`. -/
theorem treeM_succ_gt (k : ℕ) (c₀ : ℝ) (d : ℕ) :
    (k : ℝ) * treeB c₀ d + 4 / c₀ < treeM k c₀ (d + 1) := by
  have h : (k : ℝ) * treeB c₀ d + 4 / c₀ + 1 ≤ treeM k c₀ (d + 1) := by
    dsimp only [treeM]
    exact le_max_right _ _
  linarith

private lemma one_le_four_div {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₀_half : c₀ ≤ 1 / 2) :
    1 ≤ 4 / c₀ := by
  rw [le_div_iff₀ hc₀]; linarith

/-- Whenever `0 < c₀ ≤ 1 / 2` and `0 ≤ t'`, `treeD k c₀ t' d s` is bounded below by
`treeM k c₀ d * t'`. -/
theorem treeM_mul_le_treeD {c₀ t' : ℝ} (hc₀ : 0 < c₀) (hc₀_half : c₀ ≤ 1 / 2)
    (ht' : 0 ≤ t') (k d s : ℕ) :
    treeM k c₀ d * t' ≤ treeD k c₀ t' d s := by
  dsimp only [treeD]
  have hpow : 1 ≤ (4 / c₀) ^ (k - s) := one_le_pow₀ (one_le_four_div hc₀ hc₀_half)
  have hM : 0 ≤ treeM k c₀ d * t' := mul_nonneg (zero_le_one.trans (one_le_treeM k c₀ d)) ht'
  calc treeM k c₀ d * t'
      = 1 * (treeM k c₀ d * t') := (one_mul _).symm
    _ ≤ (4 / c₀) ^ (k - s) * (treeM k c₀ d * t') := mul_le_mul_of_nonneg_right hpow hM
    _ = (4 / c₀) ^ (k - s) * treeM k c₀ d * t' := by ring

private lemma t_le_treeD {c₀ t' : ℝ} (hc₀ : 0 < c₀) (hc₀_half : c₀ ≤ 1 / 2)
    (ht' : 0 ≤ t') (k d s : ℕ) :
    t' ≤ treeD k c₀ t' d s := by
  calc t' = 1 * t' := (one_mul _).symm
    _ ≤ treeM k c₀ d * t' := mul_le_mul_of_nonneg_right (one_le_treeM k c₀ d) ht'
    _ ≤ treeD k c₀ t' d s := treeM_mul_le_treeD hc₀ hc₀_half ht' k d s

private lemma four_div_le_treeD_succ {c₀ t' : ℝ} (hc₀ : 0 < c₀) (hc₀_half : c₀ ≤ 1 / 2)
    (ht'1 : 1 ≤ t') (k d s : ℕ) :
    4 / c₀ ≤ treeD k c₀ t' (d + 1) s := by
  have hB : 0 ≤ (k : ℝ) * treeB c₀ d := mul_nonneg (Nat.cast_nonneg k) (treeB_nonneg hc₀ d)
  have hM : 4 / c₀ ≤ treeM k c₀ (d + 1) := by linarith [treeM_succ_gt k c₀ d]
  have hM_pos : 0 ≤ treeM k c₀ (d + 1) := zero_le_one.trans (one_le_treeM k c₀ (d + 1))
  calc 4 / c₀ ≤ treeM k c₀ (d + 1) := hM
    _ = treeM k c₀ (d + 1) * 1 := (mul_one _).symm
    _ ≤ treeM k c₀ (d + 1) * t' := mul_le_mul_of_nonneg_left ht'1 hM_pos
    _ ≤ treeD k c₀ t' (d + 1) s := treeM_mul_le_treeD hc₀ hc₀_half (by linarith) k (d + 1) s

private lemma treeD_nonneg {c₀ t' : ℝ} (hc₀ : 0 < c₀) (ht' : 0 ≤ t') (k d s : ℕ) :
    0 ≤ treeD k c₀ t' d s := by
  dsimp only [treeD]
  have hM : 0 ≤ treeM k c₀ d := zero_le_one.trans (one_le_treeM k c₀ d)
  positivity

private lemma c₀_div_four_mul_treeD {c₀ : ℝ} (hc₀ : 0 < c₀) (t' : ℝ) {k : ℕ} (d : ℕ)
    {s : ℕ} (hs : s < k) :
    (c₀ / 4) * treeD k c₀ t' d s = treeD k c₀ t' d (s + 1) := by
  dsimp only [treeD]
  have hsub : k - s = (k - (s + 1)) + 1 := by omega
  rw [hsub, pow_succ']
  field_simp [hc₀.ne']

end ThresholdSequences

/-! ### 2. `(d, F)`-Viability and Single-Vertex Stability -/

section Viability

variable {V : Type u}

/-- Recursive `(d, F)`-viability of `y : V` in `(H, Γ)`: every vertex is `(0, F)`-viable, and
`y` is `(d + 1, F)`-viable if `#F ≤ k` and at least `treeD k c₀ t' (d + 1) (#F)` `H`-neighbors `z`
of `y` outside `F` with no `Γ`-edges to `F` are `(d, insert y F)`-viable. -/
def treeViable [DecidableEq V] (Γ H : SimpleGraph V) (k : ℕ) (c₀ t' : ℝ) :
    ℕ → Finset V → V → Prop
  | 0, _, _ => True
  | d + 1, F, y =>
      #F ≤ k ∧
        treeD k c₀ t' (d + 1) (#F) ≤
          ({z : V | H.Adj y z ∧ z ∉ F ∧ (∀ w ∈ F, ¬ Γ.Adj w z) ∧
            treeViable Γ H k c₀ t' d (insert y F) z}.ncard : ℝ)

/-- Candidate finset of `H`-neighbors of `y` witnessing `(d + 1, F)`-viability on a finite
graph. -/
noncomputable def treeCand [Fintype V] [DecidableEq V]
    (Γ H : SimpleGraph V) (k : ℕ) (c₀ t' : ℝ) (d : ℕ) (F : Finset V) (y : V) : Finset V := by
  classical
  exact Finset.univ.filter fun z ↦
    H.Adj y z ∧ z ∉ F ∧ (∀ w ∈ F, ¬ Γ.Adj w z) ∧ treeViable Γ H k c₀ t' d (insert y F) z

/-- Membership characterization for `SimpleGraph.treeCand`: `z ∈ treeCand Γ H k c₀ t' d F y` iff
`z` is an `H`-neighbor of `y` outside `F` with no `Γ`-edges to `F` that is
`(d, insert y F)`-viable. -/
@[simp]
theorem mem_treeCand [Fintype V] [DecidableEq V]
    {Γ H : SimpleGraph V} {k : ℕ} {c₀ t' : ℝ} {d : ℕ} {F : Finset V} {y z : V} :
    z ∈ treeCand Γ H k c₀ t' d F y ↔
      H.Adj y z ∧ z ∉ F ∧ (∀ w ∈ F, ¬ Γ.Adj w z) ∧
        treeViable Γ H k c₀ t' d (insert y F) z := by
  rw [treeCand]
  simp

private lemma card_treeCand_eq_ncard [Fintype V] [DecidableEq V]
    (Γ H : SimpleGraph V) (k : ℕ) (c₀ t' : ℝ) (d : ℕ) (F : Finset V) (y : V) :
    #(treeCand Γ H k c₀ t' d F y) =
      {z : V | H.Adj y z ∧ z ∉ F ∧ (∀ w ∈ F, ¬ Γ.Adj w z) ∧
        treeViable Γ H k c₀ t' d (insert y F) z}.ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1; ext z; simp

/-- Equivalence characterizing `(d + 1, F)`-viability of `y` in terms of `#F ≤ k` and the
cardinality of `SimpleGraph.treeCand`. -/
theorem treeViable_succ_iff [Fintype V] [DecidableEq V]
    {Γ H : SimpleGraph V} {k : ℕ} {c₀ t' : ℝ} {d : ℕ} {F : Finset V} {y : V} :
    treeViable Γ H k c₀ t' (d + 1) F y ↔
      #F ≤ k ∧ treeD k c₀ t' (d + 1) (#F) ≤ (#(treeCand Γ H k c₀ t' d F y) : ℝ) := by
  dsimp only [treeViable]
  rw [card_treeCand_eq_ncard]

/-- Downward monotonicity of `(d, F)`-viability in the lookahead depth `d`. -/
theorem treeViable_of_succ [Finite V] [DecidableEq V]
    {Γ H : SimpleGraph V} {k : ℕ} {c₀ t' : ℝ} (hc₀ : 0 < c₀) (ht' : 0 ≤ t') :
    ∀ {d : ℕ} {F : Finset V} {y : V},
      treeViable Γ H k c₀ t' (d + 1) F y → treeViable Γ H k c₀ t' d F y
  | 0, _, _, _ => trivial
  | d + 1, F, y, h => by
      dsimp only [treeViable] at h ⊢
      refine ⟨h.1, ?_⟩
      have hD : treeD k c₀ t' (d + 1) (#F) ≤ treeD k c₀ t' (d + 2) (#F) := by
        dsimp only [treeD]
        have hM : treeM k c₀ (d + 1) ≤ treeM k c₀ (d + 2) := treeM_le_succ k c₀ (d + 1)
        have hpow : 0 ≤ (4 / c₀) ^ (k - #F) := by positivity
        calc (4 / c₀) ^ (k - #F) * treeM k c₀ (d + 1) * t'
            = ((4 / c₀) ^ (k - #F) * t') * treeM k c₀ (d + 1) := by ring
          _ ≤ ((4 / c₀) ^ (k - #F) * t') * treeM k c₀ (d + 2) :=
              mul_le_mul_of_nonneg_left hM (mul_nonneg hpow ht')
          _ = (4 / c₀) ^ (k - #F) * treeM k c₀ (d + 2) * t' := by ring
      refine (hD.trans h.2).trans (Nat.cast_le.mpr (Set.ncard_le_ncard (fun z hz ↦ ?_)
        (Set.toFinite _)))
      exact ⟨hz.1, hz.2.1, hz.2.2.1, treeViable_of_succ hc₀ ht' hz.2.2.2⟩

/-- **Single-vertex stability**: if `Γ` is `(c₀, t')`-locally sparse (`0 < c₀ ≤ 1 / 2`, `1 < t'`,
`3 ≤ k`) and `y` is `(d, F)`-viable with `#F + d ≤ k - 1`, then at most `treeB c₀ d * t'`
vertices `x : V` fail to leave `y` `(d, insert x F)`-viable. -/
theorem ncard_not_treeViable_insert_le [Finite V] [DecidableEq V]
    {Γ H : SimpleGraph V} {k : ℕ} {c₀ t' : ℝ}
    (hk : 3 ≤ k) (hc₀ : 0 < c₀) (hc₀_half : c₀ ≤ 1 / 2) (ht'1 : 1 < t')
    (hΓ : Γ.IsLocallySparse c₀ t') :
    ∀ (d : ℕ) (F : Finset V), #F + d ≤ k - 1 → ∀ y : V,
      treeViable Γ H k c₀ t' d F y →
      ({x : V | ¬ treeViable Γ H k c₀ t' d (insert x F) y}.ncard : ℝ) ≤ treeB c₀ d * t'
  | 0, _, _, _, _ => by simp [treeViable, treeB]
  | d + 1, F, hFd, y, hy => by
      let _ : Fintype V := Fintype.ofFinite V
      classical
      have ht'0 : 0 < t' := by linarith
      let S : Finset V := treeCand Γ H k c₀ t' d F y
      obtain ⟨_, hS_ge⟩ := treeViable_succ_iff.mp hy
      have ht_S : t' ≤ (#S : ℝ) := (t_le_treeD hc₀ hc₀_half ht'0.le k (d + 1) (#F)).trans hS_ge
      have h4_S : 4 / c₀ ≤ (#S : ℝ) :=
        (four_div_le_treeD_succ hc₀ hc₀_half ht'1.le k d (#F)).trans hS_ge
      have hc_S : 2 / c₀ ≤ (#S : ℝ) :=
        (div_le_div_of_nonneg_right (by norm_num) hc₀.le).trans h4_S
      have hS_pos : (0 : ℝ) < (#S : ℝ) := lt_of_lt_of_le ht'0 ht_S
      let Bad₁ : Finset V := Finset.univ.filter fun x ↦
        (#(S.filter fun z ↦ z ≠ x ∧ ¬ Γ.Adj x z) : ℝ) < (c₀ / 2) * (#S : ℝ)
      have hBad₁ : (#Bad₁ : ℝ) < t' :=
        hΓ.card_lt_of_forall_few_nonNeighbors hc₀ ht'0 ht_S hc_S
          fun x hx ↦ (mem_filter.mp hx).2
      let Pbad (x z : V) : Prop := ¬ treeViable Γ H k c₀ t' d (insert x (insert y F)) z
      let Bad₂ : Finset V := Finset.univ.filter fun x ↦
        (c₀ / 4) * (#S : ℝ) < (#(S.filter fun z ↦ Pbad x z) : ℝ)
      have hBad₂ : (#Bad₂ : ℝ) ≤ (4 / c₀) * treeB c₀ d * t' := by
        have hsum_lb : (#Bad₂ : ℝ) * ((c₀ / 4) * (#S : ℝ)) ≤
            ∑ x ∈ Bad₂, (#(S.filter fun z ↦ Pbad x z) : ℝ) := by
          calc (#Bad₂ : ℝ) * ((c₀ / 4) * (#S : ℝ))
              = ∑ _x ∈ Bad₂, ((c₀ / 4) * (#S : ℝ)) := by simp
            _ ≤ ∑ x ∈ Bad₂, (#(S.filter fun z ↦ Pbad x z) : ℝ) :=
                Finset.sum_le_sum fun x hx ↦ (mem_filter.mp hx).2.le
        have hswap : (∑ x ∈ Bad₂, (#(S.filter fun z ↦ Pbad x z) : ℝ)) =
            ∑ z ∈ S, (#(Bad₂.filter fun x ↦ Pbad x z) : ℝ) := by
          simp_rw [card_filter, Nat.cast_sum]
          rw [Finset.sum_comm]
        have hz_ub : ∀ z ∈ S, (#(Bad₂.filter fun x ↦ Pbad x z) : ℝ) ≤ treeB c₀ d * t' := by
          intro z hz
          have hz_v : treeViable Γ H k c₀ t' d (insert y F) z := (mem_treeCand.mp hz).2.2.2
          have hcard_ins : #(insert y F) + d ≤ k - 1 := by
            have := card_insert_le y F; omega
          have hih := ncard_not_treeViable_insert_le hk hc₀ hc₀_half ht'1 hΓ
            d (insert y F) hcard_ins z hz_v
          have hncard : #(Bad₂.filter fun x ↦ Pbad x z) ≤
              {x : V | ¬ treeViable Γ H k c₀ t' d (insert x (insert y F)) z}.ncard := by
            rw [← Set.ncard_coe_finset]
            exact Set.ncard_le_ncard (fun x hx ↦ (mem_filter.mp (mem_coe.mp hx)).2)
              (Set.toFinite _)
          exact (Nat.cast_le.mpr hncard).trans hih
        have hsum_ub : (∑ z ∈ S, (#(Bad₂.filter fun x ↦ Pbad x z) : ℝ)) ≤
            (#S : ℝ) * (treeB c₀ d * t') := by
          calc ∑ z ∈ S, (#(Bad₂.filter fun x ↦ Pbad x z) : ℝ)
              ≤ ∑ _z ∈ S, (treeB c₀ d * t') := Finset.sum_le_sum hz_ub
            _ = (#S : ℝ) * (treeB c₀ d * t') := by simp
        have hcomb : ((#Bad₂ : ℝ) * (c₀ / 4)) * (#S : ℝ) ≤
            (treeB c₀ d * t') * (#S : ℝ) := by linarith
        have hdiv : (#Bad₂ : ℝ) * (c₀ / 4) ≤ treeB c₀ d * t' :=
          le_of_mul_le_mul_right hcomb hS_pos
        have hmul4 : ((#Bad₂ : ℝ) * (c₀ / 4)) * (4 / c₀) ≤ (treeB c₀ d * t') * (4 / c₀) :=
          mul_le_mul_of_nonneg_right hdiv (by positivity)
        have hcancel : ((#Bad₂ : ℝ) * (c₀ / 4)) * (4 / c₀) = (#Bad₂ : ℝ) := by
          field_simp [hc₀.ne']
        linarith
      have hgood_sub : {x : V | ¬ treeViable Γ H k c₀ t' (d + 1) (insert x F) y} ⊆
          ((Bad₁ ∪ Bad₂ : Finset V) : Set V) := by
        intro x hx_not
        by_cases hxF : x ∈ F
        · exfalso; exact hx_not ((insert_eq_of_mem hxF).symm ▸ hy)
        rw [mem_coe, mem_union]
        by_contra hnot_bad
        push Not at hnot_bad
        obtain ⟨hx1, hx2⟩ := hnot_bad
        have hge1 : (c₀ / 2) * (#S : ℝ) ≤
            (#(S.filter fun z ↦ z ≠ x ∧ ¬ Γ.Adj x z) : ℝ) := by
          by_contra! hlt; exact hx1 (mem_filter.mpr ⟨mem_univ x, hlt⟩)
        have hle2 : (#(S.filter fun z ↦ Pbad x z) : ℝ) ≤ (c₀ / 4) * (#S : ℝ) := by
          by_contra! hgt; exact hx2 (mem_filter.mpr ⟨mem_univ x, hgt⟩)
        let A₁ := S.filter fun z ↦ z ≠ x ∧ ¬ Γ.Adj x z
        let A₂ := S.filter fun z ↦ Pbad x z
        let Good := A₁ \ A₂
        have hGood_card_nat : #A₁ ≤ #Good + #A₂ := by
          have hsub : A₁ ⊆ Good ∪ A₂ := by
            dsimp only [Good]; rw [sdiff_union_self_eq_union]; exact subset_union_left
          exact (card_le_card hsub).trans (card_union_le _ _)
        have hGood_cardR : (c₀ / 4) * (#S : ℝ) ≤ (#Good : ℝ) := by
          have hR : (#A₁ : ℝ) ≤ (#Good : ℝ) + (#A₂ : ℝ) := by exact_mod_cast hGood_card_nat
          linarith
        have hGood_sub_cand : Good ⊆ treeCand Γ H k c₀ t' d (insert x F) y := by
          intro z hz
          obtain ⟨hz1, hz2⟩ := mem_sdiff.mp hz
          obtain ⟨hzS, hzx, hnad_xz⟩ := mem_filter.mp hz1
          obtain ⟨hadj_yz, hzF, hnad_Fz, _⟩ := mem_treeCand.mp hzS
          have hviab_xz : treeViable Γ H k c₀ t' d (insert x (insert y F)) z := by
            by_contra hnv; exact hz2 (mem_filter.mpr ⟨hzS, hnv⟩)
          rw [Finset.insert_comm x y F] at hviab_xz
          rw [mem_treeCand]
          refine ⟨hadj_yz, by simp [hzx, hzF], fun w hw ↦ ?_, hviab_xz⟩
          rcases mem_insert.mp hw with rfl | hwF
          · exact hnad_xz
          · exact hnad_Fz w hwF
        have hFk_lt : #F < k := by omega
        have hins_card : #(insert x F) = #F + 1 := card_insert_of_notMem hxF
        have hins_le_k : #(insert x F) ≤ k := by omega
        have hcand_ge : treeD k c₀ t' (d + 1) (#(insert x F)) ≤
            (#(treeCand Γ H k c₀ t' d (insert x F) y) : ℝ) := by
          calc treeD k c₀ t' (d + 1) (#(insert x F))
              = treeD k c₀ t' (d + 1) (#F + 1) := by rw [hins_card]
            _ = (c₀ / 4) * treeD k c₀ t' (d + 1) (#F) :=
                (c₀_div_four_mul_treeD hc₀ t' (d + 1) hFk_lt).symm
            _ ≤ (c₀ / 4) * (#S : ℝ) := mul_le_mul_of_nonneg_left hS_ge (by positivity)
            _ ≤ (#Good : ℝ) := hGood_cardR
            _ ≤ (#(treeCand Γ H k c₀ t' d (insert x F) y) : ℝ) :=
                Nat.cast_le.mpr (card_le_card hGood_sub_cand)
        exact hx_not (treeViable_succ_iff.mpr ⟨hins_le_k, hcand_ge⟩)
      have hncard_le : {x : V | ¬ treeViable Γ H k c₀ t' (d + 1) (insert x F) y}.ncard ≤
          #Bad₁ + #Bad₂ := by
        calc {x : V | ¬ treeViable Γ H k c₀ t' (d + 1) (insert x F) y}.ncard
            ≤ ((Bad₁ ∪ Bad₂ : Finset V) : Set V).ncard :=
              Set.ncard_le_ncard hgood_sub (Set.toFinite _)
          _ = #(Bad₁ ∪ Bad₂) := Set.ncard_coe_finset _
          _ ≤ #Bad₁ + #Bad₂ := card_union_le _ _
      calc ({x : V | ¬ treeViable Γ H k c₀ t' (d + 1) (insert x F) y}.ncard : ℝ)
          ≤ (#Bad₁ : ℝ) + (#Bad₂ : ℝ) := by exact_mod_cast hncard_le
        _ ≤ t' + (4 / c₀) * treeB c₀ d * t' := add_le_add hBad₁.le hBad₂
        _ = treeB c₀ (d + 1) * t' := by dsimp only [treeB]; ring

end Viability

/-! ### 3. Iterative Edge and Vertex Pruning to Find a `(k - 1, ∅)`-Viable Root -/

section Pruning

variable {V : Type u}

/-- Peeling vertices of positive degree strictly below `D` by deleting their incident edges leaves
a spanning subgraph `G₁ ≤ G₀` losing at most `D * #(active vertices)` edges in which every
non-isolated vertex has degree at least `D`. -/
private lemma exists_le_forall_degree_ge_aux [Fintype V]
    (G₀ : SimpleGraph V) [DecidableRel G₀.Adj] {D : ℝ} (hD : 0 ≤ D) :
    ∃ G₁ ≤ G₀,
      (∀ y : V, (∃ z, G₁.Adj y z) → D ≤ ({z : V | G₁.Adj y z}.ncard : ℝ)) ∧
      (#G₀.edgeFinset : ℝ) -
          D * (#(Finset.univ.filter fun y ↦ 0 < G₀.degree y) : ℝ) ≤
        (G₁.edgeSet.ncard : ℝ) := by
  classical
  let actCount (F : SimpleGraph V) [DecidableRel F.Adj] : ℕ :=
    #(Finset.univ.filter fun y ↦ 0 < F.degree y)
  suffices ∀ (m : ℕ) (F : SimpleGraph V) [DecidableRel F.Adj],
      actCount F = m →
      ∃ G₁ ≤ F,
        (∀ y : V, (∃ z, G₁.Adj y z) → D ≤ ({z : V | G₁.Adj y z}.ncard : ℝ)) ∧
        (#F.edgeFinset : ℝ) - D * (m : ℝ) ≤ (G₁.edgeSet.ncard : ℝ) from
    this (actCount G₀) G₀ rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro F _ hm
    by_cases hall : ∀ y : V, 0 < F.degree y → D ≤ (F.degree y : ℝ)
    · refine ⟨F, le_rfl, fun y ⟨z, hadj⟩ ↦ ?_, ?_⟩
      · have hpos : 0 < F.degree y := (F.degree_pos_iff_exists_adj y).mpr ⟨z, hadj⟩
        have hnc : {z : V | F.Adj y z}.ncard = F.degree y := by
          rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset]
          congr 1; ext w; simp
        rw [hnc]; exact hall y hpos
      · have hnc : F.edgeSet.ncard = #F.edgeFinset := by
          rw [← F.coe_edgeFinset, Set.ncard_coe_finset]
        rw [hnc]
        have : 0 ≤ D * (m : ℝ) := mul_nonneg hD (Nat.cast_nonneg m)
        linarith
    · push Not at hall
      obtain ⟨y₀, hy₀_pos, hy₀_lt⟩ := hall
      let F' : SimpleGraph V := F.deleteIncidenceSet y₀
      have hF'_le : F' ≤ F := F.deleteIncidenceSet_le y₀
      have hsplit : #F'.edgeFinset + F.degree y₀ = #F.edgeFinset := by
        dsimp only [F']
        rw [card_edgeFinset_deleteIncidenceSet]
        refine Nat.sub_add_cancel ?_
        rw [← card_incidenceFinset_eq_degree]
        exact card_le_card (F.incidenceFinset_subset y₀)
      have hsplitR : (#F'.edgeFinset : ℝ) + (F.degree y₀ : ℝ) = (#F.edgeFinset : ℝ) := by
        exact_mod_cast hsplit
      have hy₀_mem : y₀ ∈ Finset.univ.filter (fun y ↦ 0 < F.degree y) :=
        mem_filter.mpr ⟨mem_univ y₀, hy₀_pos⟩
      have hy₀_deg0 : F'.degree y₀ = 0 := by
        refine Nat.eq_zero_of_not_pos fun hpos ↦ ?_
        obtain ⟨z, hadj⟩ := (F'.degree_pos_iff_exists_adj y₀).mp hpos
        simp [F', deleteIncidenceSet, deleteEdges_adj, F.mem_incidenceSet] at hadj
      have hact_sub : Finset.univ.filter (fun y ↦ 0 < F'.degree y) ⊆
          (Finset.univ.filter (fun y ↦ 0 < F.degree y)).erase y₀ := by
        intro y hy
        have hy_pos : 0 < F'.degree y := (mem_filter.mp hy).2
        have hy_ne : y ≠ y₀ := by rintro rfl; omega
        exact mem_erase.mpr ⟨hy_ne, mem_filter.mpr ⟨mem_univ y,
          hy_pos.trans_le (F'.degree_le_of_le hF'_le)⟩⟩
      let m' : ℕ := actCount F'
      have hm_pos : 1 ≤ m := hm ▸ card_pos.mpr ⟨y₀, hy₀_mem⟩
      have hm'_le : m' ≤ m - 1 := by
        refine (card_le_card hact_sub).trans_eq ?_
        rw [card_erase_of_mem hy₀_mem]
        exact congrArg (· - 1) hm
      obtain ⟨G₁, hG₁_le, hG₁_deg, hG₁_edges⟩ := ih m' (by omega) F' rfl
      refine ⟨G₁, hG₁_le.trans hF'_le, hG₁_deg, ?_⟩
      have hm'_R : (m' : ℝ) ≤ (m : ℝ) - 1 := by
        have h1 : (m' : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hm'_le
        rwa [Nat.cast_sub hm_pos, Nat.cast_one] at h1
      have hDm : D * (m' : ℝ) ≤ D * (m : ℝ) - D := by
        calc D * (m' : ℝ) ≤ D * ((m : ℝ) - 1) := mul_le_mul_of_nonneg_left hm'_R hD
          _ = D * (m : ℝ) - D := by ring
      linarith

/-- One round of viability boost from `d` to `d + 1` (`d + 1 ≤ k - 1`). -/
private lemma exists_viable_step [Fintype V] [DecidableEq V]
    {Γ H G_d : SimpleGraph V} {k d : ℕ} {c₀ t' : ℝ}
    (hk : 3 ≤ k) (hd : d + 1 ≤ k - 1)
    (hc₀ : 0 < c₀) (hc₀_half : c₀ ≤ 1 / 2) (ht'1 : 1 < t')
    (hΓ : Γ.IsLocallySparse c₀ t') (hGd_H : G_d ≤ H)
    (hGd_viab : ∀ y : V, (∃ z, G_d.Adj y z) → treeViable Γ H k c₀ t' d ∅ y) :
    ∃ G_next ≤ H,
      (∀ y : V, (∃ z, G_next.Adj y z) → treeViable Γ H k c₀ t' (d + 1) ∅ y) ∧
      (G_d.edgeSet.ncard : ℝ) -
          (treeB c₀ d + (4 / c₀) ^ k * treeM k c₀ (d + 1)) * t' *
            (Fintype.card V : ℝ) ≤
        (G_next.edgeSet.ncard : ℝ) := by
  classical
  have ht'0 : 0 < t' := by linarith
  let G' : SimpleGraph V :=
    { Adj := fun y z ↦
        G_d.Adj y z ∧ treeViable Γ H k c₀ t' d {y} z ∧ treeViable Γ H k c₀ t' d {z} y
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun y h ↦ G_d.loopless.irrefl y h.1⟩ }
  have hG'_le_Gd : G' ≤ G_d := fun _ _ h ↦ h.1
  have hG'_le_H : G' ≤ H := hG'_le_Gd.trans hGd_H
  let BadPairs : Finset (V × V) := (Finset.univ ×ˢ Finset.univ).filter fun p ↦
    G_d.Adj p.2 p.1 ∧ ¬ treeViable Γ H k c₀ t' d {p.2} p.1
  have hsdiff_sub : G_d.edgeFinset \ G'.edgeFinset ⊆
      BadPairs.image (fun p ↦ s(p.1, p.2)) := by
    intro e he
    rcases e with ⟨y, z⟩
    rw [mem_sdiff, mem_edgeFinset, mem_edgeFinset] at he
    have hadj_yz : G_d.Adj y z := he.1
    have hnot_G' : ¬ (treeViable Γ H k c₀ t' d {y} z ∧ treeViable Γ H k c₀ t' d {z} y) :=
      fun hb ↦ he.2 ⟨hadj_yz, hb.1, hb.2⟩
    rw [not_and_or] at hnot_G'
    rcases hnot_G' with hnyz | hnzy
    · exact mem_image.mpr ⟨(z, y),
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ z, mem_univ y⟩, hadj_yz, hnyz⟩, Sym2.eq_swap⟩
    · exact mem_image.mpr ⟨(y, z),
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ y, mem_univ z⟩, hadj_yz.symm, hnzy⟩, rfl⟩
  have hBadPairs_ub : (#BadPairs : ℝ) ≤ treeB c₀ d * t' * (Fintype.card V : ℝ) := by
    have hsum : #BadPairs =
        ∑ v : V, #(Finset.univ.filter fun x ↦
          G_d.Adj x v ∧ ¬ treeViable Γ H k c₀ t' d {x} v) := by
      simp_rw [BadPairs, card_filter, sum_product]
    have hv_ub : ∀ v : V,
        (#(Finset.univ.filter fun x ↦
          G_d.Adj x v ∧ ¬ treeViable Γ H k c₀ t' d {x} v) : ℝ) ≤ treeB c₀ d * t' := by
      intro v
      by_cases hex : ∃ z, G_d.Adj v z
      · have hstab := ncard_not_treeViable_insert_le hk hc₀ hc₀_half ht'1 hΓ d ∅
          (by simp; omega) v (hGd_viab v hex)
        have hnc : #(Finset.univ.filter fun x ↦
            G_d.Adj x v ∧ ¬ treeViable Γ H k c₀ t' d {x} v) ≤
            {x : V | ¬ treeViable Γ H k c₀ t' d (insert x ∅) v}.ncard := by
          rw [← Set.ncard_coe_finset]
          exact Set.ncard_le_ncard
            (fun x hx ↦ by simpa using (mem_filter.mp (mem_coe.mp hx)).2.2) (Set.toFinite _)
        exact (Nat.cast_le.mpr hnc).trans hstab
      · have hempty : (Finset.univ.filter fun x ↦
            G_d.Adj x v ∧ ¬ treeViable Γ H k c₀ t' d {x} v) = ∅ := by
          rw [filter_eq_empty_iff]
          exact fun x _ ⟨hadj, _⟩ ↦ hex ⟨x, hadj.symm⟩
        rw [hempty, card_empty, Nat.cast_zero]
        exact mul_nonneg (treeB_nonneg hc₀ d) ht'0.le
    calc (#BadPairs : ℝ)
        = ∑ v : V, (#(Finset.univ.filter fun x ↦
            G_d.Adj x v ∧ ¬ treeViable Γ H k c₀ t' d {x} v) : ℝ) := by
          rw [hsum, Nat.cast_sum]
      _ ≤ ∑ _v : V, (treeB c₀ d * t') := Finset.sum_le_sum fun v _ ↦ hv_ub v
      _ = treeB c₀ d * t' * (Fintype.card V : ℝ) := by simp [mul_comm]
  have hG'_edges : (G_d.edgeSet.ncard : ℝ) - treeB c₀ d * t' * (Fintype.card V : ℝ) ≤
      (#G'.edgeFinset : ℝ) := by
    have hnc : G_d.edgeSet.ncard = #G_d.edgeFinset := by
      rw [← G_d.coe_edgeFinset, Set.ncard_coe_finset]
    have hpart : #G_d.edgeFinset ≤ #(G_d.edgeFinset \ G'.edgeFinset) + #G'.edgeFinset := by
      have hsub : G_d.edgeFinset ⊆ (G_d.edgeFinset \ G'.edgeFinset) ∪ G'.edgeFinset := by
        rw [sdiff_union_self_eq_union]; exact subset_union_left
      exact (card_le_card hsub).trans (card_union_le _ _)
    have hsdiff_le : #(G_d.edgeFinset \ G'.edgeFinset) ≤ #BadPairs :=
      (card_le_card hsdiff_sub).trans card_image_le
    have hpartR : (#G_d.edgeFinset : ℝ) ≤ (#BadPairs : ℝ) + (#G'.edgeFinset : ℝ) := by
      exact_mod_cast hpart.trans (Nat.add_le_add_right hsdiff_le _)
    rw [hnc]; linarith
  let D : ℝ := treeD k c₀ t' (d + 1) 0
  have hD_nonneg : 0 ≤ D := treeD_nonneg hc₀ ht'0.le k (d + 1) 0
  obtain ⟨G_next, hGnext_le, hGnext_deg, hGnext_edges⟩ :=
    exists_le_forall_degree_ge_aux G' hD_nonneg
  refine ⟨G_next, hGnext_le.trans hG'_le_H, ?_, ?_⟩
  · intro y hy
    dsimp only [treeViable]
    refine ⟨Nat.zero_le k, ?_⟩
    rw [card_empty]
    have hsub : {z : V | G_next.Adj y z} ⊆
        {z : V | H.Adj y z ∧ z ∉ (∅ : Finset V) ∧
          (∀ w ∈ (∅ : Finset V), ¬ Γ.Adj w z) ∧ treeViable Γ H k c₀ t' d (insert y ∅) z} :=
      fun z hz ↦ by
        have hG'_yz : G'.Adj y z := hGnext_le hz
        exact ⟨hG'_le_H hG'_yz, notMem_empty z, fun _ hw ↦ False.elim (notMem_empty _ hw),
          by simpa using hG'_yz.2.1⟩
    exact (hGnext_deg y hy).trans (Nat.cast_le.mpr (Set.ncard_le_ncard hsub (Set.toFinite _)))
  · have hD_act : D * (#(Finset.univ.filter fun y ↦ 0 < G'.degree y) : ℝ) ≤
        D * (Fintype.card V : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_univ _)) hD_nonneg
    have hcost : (treeB c₀ d + (4 / c₀) ^ k * treeM k c₀ (d + 1)) * t' * (Fintype.card V : ℝ) =
        treeB c₀ d * t' * (Fintype.card V : ℝ) + D * (Fintype.card V : ℝ) := by
      dsimp only [D, treeD]; rw [Nat.sub_zero]; ring
    linarith

/-- Running `k - 1` rounds of edge and degree pruning on `H` yields a `(k - 1, ∅)`-viable root
vertex `v_star : V` whenever `#H.edgeFinset` exceeds the cumulative pruning loss. -/
theorem exists_viable_root_vertex [Fintype V] [Nonempty V] [DecidableEq V]
    {Γ H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} {c₀ t' : ℝ}
    (hk : 3 ≤ k) (hc₀ : 0 < c₀) (hc₀_half : c₀ ≤ 1 / 2) (ht'1 : 1 < t')
    (hΓ : Γ.IsLocallySparse c₀ t')
    (he : (2 + ∑ j ∈ Finset.range (k - 1),
        (treeB c₀ j + (4 / c₀) ^ k * treeM k c₀ (j + 1))) * t' * (Fintype.card V : ℝ) ≤
      (#H.edgeFinset : ℝ)) :
    ∃ v_star : V, treeViable Γ H k c₀ t' (k - 1) ∅ v_star := by
  let C' : ℝ := 2 + ∑ j ∈ Finset.range (k - 1),
    (treeB c₀ j + (4 / c₀) ^ k * treeM k c₀ (j + 1))
  have hloop : ∀ d : ℕ, d ≤ k - 1 →
      ∃ G_d ≤ H,
        (∀ y : V, (∃ z, G_d.Adj y z) → treeViable Γ H k c₀ t' d ∅ y) ∧
        (C' - ∑ j ∈ Finset.range d, (treeB c₀ j + (4 / c₀) ^ k * treeM k c₀ (j + 1))) *
          t' * (Fintype.card V : ℝ) ≤ (G_d.edgeSet.ncard : ℝ) := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨H, le_rfl, fun _ _ ↦ trivial, ?_⟩
      have hnc : H.edgeSet.ncard = #H.edgeFinset := by
        rw [← H.coe_edgeFinset, Set.ncard_coe_finset]
      rw [hnc]; simpa [C'] using he
    | succ d ih =>
      intro hd_succ
      obtain ⟨G_d, hGd_H, hGd_viab, hGd_edges⟩ := ih (by omega)
      obtain ⟨G_next, hGnext_H, hGnext_viab, hGnext_edges⟩ :=
        exists_viable_step hk hd_succ hc₀ hc₀_half ht'1 hΓ hGd_H hGd_viab
      refine ⟨G_next, hGnext_H, hGnext_viab, ?_⟩
      rw [Finset.sum_range_succ]
      linarith
  obtain ⟨G_end, _, hGend_viab, hGend_edges⟩ := hloop (k - 1) le_rfl
  have hpos_edges : (0 : ℝ) < (G_end.edgeSet.ncard : ℝ) := by
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have ht'0 : 0 < t' := by linarith
    have h2 : 2 * t' * (Fintype.card V : ℝ) ≤ (G_end.edgeSet.ncard : ℝ) := by
      simpa [C'] using hGend_edges
    exact lt_of_lt_of_le (by positivity) h2
  obtain ⟨e, he_mem⟩ := Set.nonempty_of_ncard_ne_zero (Nat.cast_pos.mp hpos_edges).ne'
  rcases e with ⟨y, z⟩
  exact ⟨y, hGend_viab y ⟨z, he_mem⟩⟩

end Pruning

end SimpleGraph
