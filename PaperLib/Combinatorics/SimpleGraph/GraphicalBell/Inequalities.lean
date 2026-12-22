module

public import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.TailTriangle
public import Mathlib.Combinatorics.Enumerative.Bell

import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Cycles
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.DisjointUnion
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Dobinski
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Families
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Operations
import Mathlib.Tactic.Positivity

/-!
# Path, Cycle, and Tail-Triangle Average Color Inequalities

This module proves the strict average-color inequalities separating path graphs $P_n$,
tail-triangle graphs $Q_n$, and cycle graphs $C_n$ via simplicial vertex deletion and the
antisymmetric cross-multiplied graphical Dobiński identity, together with the strict
log-convexity of the Bell numbers and the direct odd-cycle corollaries.

## Main declarations

* `SimpleGraph.avgColorCount_pathGraph_lt_succ`,
  `SimpleGraph.avgColorCount_pathGraph_strictMono`: strict monotonicity
  $\mathcal{A}(P_n) < \mathcal{A}(P_{n + 1})$ for all $n \in \mathbb{N}$.
* `SimpleGraph.bell_sq_lt_bell_mul_bell`: strict log-convexity of the Bell numbers,
  $B_n^2 < B_{n - 1} B_{n + 1}$ for $n \ge 1$.
* `SimpleGraph.card_coloring_tailTriangleGraph`: exact coloring polynomial
  $|\mathrm{Col}(Q_n, k)| = k (k - 1)^{n - 2} (k - 2)$ for $n \ge 3$.
* `SimpleGraph.avgColorCount_tailTriangleGraph_sum_bot_lt_pathGraph_sum_bot`: strict inequality
  $\mathcal{A}(Q_{n - 1} \oplus_g p K_1) < \mathcal{A}(P_n \oplus_g p K_1)$ for $n \ge 5$.
* `SimpleGraph.avgColorCount_sum_pathGraph_lt_sum_cycleGraph`,
  `SimpleGraph.avgColorCount_sum_pathGraph_le_sum_cycleGraph`: comparison
  $\mathcal{A}(G \oplus_g P_n) < \mathcal{A}(G \oplus_g C_n)$ for $n \ge 3$ when
  $V \neq \emptyset$ or $n \neq 4$ (and weak inequality unconditionally), with exact equality
  $\mathcal{A}(C_4) = \mathcal{A}(P_4) = 3$ in the sporadic empty case
  (`SimpleGraph.avgColorCount_cycleGraph_four`, `SimpleGraph.avgColorCount_pathGraph_four`,
  `SimpleGraph.avgColorCount_bot_sum_cycleGraph_four`,
  `SimpleGraph.avgColorCount_bot_sum_pathGraph_four`).
* `SimpleGraph.avgColorCount_tailTriangleGraph_sum_bot_lt_cycleGraph_sum_bot`,
  `SimpleGraph.avgColorCount_cycleGraph_three_sum_bot_lt_of_odd`: strict inequalities
  $\mathcal{A}(Q_i \oplus_g p K_1) < \mathcal{A}(C_n \oplus_g p K_1)$ ($3 \le i < n$, $n \ge 5$)
  and $\mathcal{A}(C_3 \oplus_g (n - 3) K_1) < \mathcal{A}(C_x \oplus_g (n - x) K_1)$ for odd
  $5 \le x \le n$.

## Source correspondence

* `thm:sg_gb_path_cycle_tail_inequalities`:
  `SimpleGraph.avgColorCount_pathGraph_lt_succ`,
  `SimpleGraph.avgColorCount_pathGraph_strictMono`,
  `SimpleGraph.bell_sq_lt_bell_mul_bell`,
  `SimpleGraph.card_coloring_tailTriangleGraph`,
  `SimpleGraph.avgColorCount_tailTriangleGraph_sum_bot_lt_pathGraph_sum_bot`,
  `SimpleGraph.avgColorCount_sum_pathGraph_lt_sum_cycleGraph`,
  `SimpleGraph.avgColorCount_sum_pathGraph_le_sum_cycleGraph`,
  `SimpleGraph.avgColorCount_cycleGraph_four`,
  `SimpleGraph.avgColorCount_pathGraph_four`,
  `SimpleGraph.avgColorCount_bot_sum_cycleGraph_four`,
  `SimpleGraph.avgColorCount_bot_sum_pathGraph_four`.
* `cor:avcolPi+Cn`: `SimpleGraph.avgColorCount_tailTriangleGraph_sum_bot_lt_cycleGraph_sum_bot`.
* `cor:avcolC3Cx`: `SimpleGraph.avgColorCount_cycleGraph_three_sum_bot_lt_of_odd`.

## References

* Alain Hertz, Hadrien Mélot, Sébastien Bonte, Gauvain Devillez, *Lower Bounds and properties
  for the average number of colors in the non-equivalent colorings of a graph*, arXiv:2104.14172
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Nat Finset

namespace SimpleGraph

section PathLogConvexity

private def isoPathGraphInduceComplLast (n : ℕ) :
    (pathGraph (n + 1)).induce ({Fin.last n}ᶜ : Set (Fin (n + 1))) ≃g pathGraph n where
  toFun x := ⟨x.val.val, by
    have hlt := x.val.isLt
    have hne : x.val.val ≠ n := fun h ↦ x.property (Fin.ext (h.trans (Fin.val_last n).symm))
    omega⟩
  invFun y := ⟨y.castSucc, (Fin.castSucc_lt_last y).ne⟩
  left_inv _ := Subtype.ext (Fin.ext rfl)
  right_inv _ := Fin.ext rfl
  map_rel_iff' := by intro a b; simp only [induce_adj, pathGraph_adj]; rfl

private lemma isSimplicial_pathGraph_last (n : ℕ) :
    (pathGraph (n + 1)).IsSimplicial (Fin.last n) := by
  rw [isSimplicial_iff, isClique_iff]
  intro x hx y hy hxy
  rw [mem_neighborSet, pathGraph_adj, Fin.val_last] at hx hy
  have := x.isLt; have := y.isLt
  exact False.elim (hxy (Fin.ext (by omega)))

/-- Strict monotonicity step for the average color count of path graphs:
$\mathcal{A}(P_n) < \mathcal{A}(P_{n + 1})$ for all $n \in \mathbb{N}$. -/
theorem avgColorCount_pathGraph_lt_succ (n : ℕ) :
    (pathGraph n).avgColorCount < (pathGraph (n + 1)).avgColorCount := by
  have hlt := avgColorCount_induce_compl_lt_of_isSimplicial
    (pathGraph (n + 1)) (Fin.last n) (isSimplicial_pathGraph_last n)
  rwa [(isoPathGraphInduceComplLast n).avgColorCount_eq] at hlt

/-- Strict monotonicity of $n \mapsto \mathcal{A}(P_n)$ on $\mathbb{N}$. -/
theorem avgColorCount_pathGraph_strictMono :
    StrictMono fun n : ℕ ↦ (pathGraph n).avgColorCount :=
  strictMono_nat_of_lt_succ avgColorCount_pathGraph_lt_succ

/-- Strict log-convexity of the Bell numbers:
$B_n^2 < B_{n - 1} B_{n + 1}$ for all $n \ge 1$. -/
theorem bell_sq_lt_bell_mul_bell {n : ℕ} (hn : 1 ≤ n) :
    n.bell ^ 2 < (n - 1).bell * (n + 1).bell := by
  have hlt := avgColorCount_pathGraph_lt_succ n
  rw [avgColorCount_pathGraph hn, avgColorCount_pathGraph (by omega : 1 ≤ n + 1),
    Nat.add_sub_cancel] at hlt
  have hbell_pos : ∀ m : ℕ, 0 < m.bell := fun m ↦ by
    simpa [graphicalBell_bot] using (⊥ : SimpleGraph (Fin m)).graphicalBell_pos
  rw [div_lt_div_iff₀ (Nat.cast_pos.2 (hbell_pos (n - 1))) (Nat.cast_pos.2 (hbell_pos n))] at hlt
  exact_mod_cast (by push_cast; nlinarith :
    ((n.bell ^ 2 : ℕ) : ℚ) < (((n - 1).bell * (n + 1).bell : ℕ) : ℚ))

end PathLogConvexity

section TailTriangleColoring

/-- Proper `k`-coloring count of the tail-triangle graph `tailTriangleGraph n` (`3 ≤ n`):
$|\mathrm{Col}(Q_n, k)| = k (k - 1)^{n - 2} (k - 2)$. -/
theorem card_coloring_tailTriangleGraph {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    Nat.card ((tailTriangleGraph n).Coloring (Fin k)) = k * (k - 1) ^ (n - 2) * (k - 2) := by
  have huv : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  have hnadj : ¬ (pathGraph n).Adj ⟨0, by omega⟩ ⟨2, by omega⟩ := by simp [pathGraph_adj]
  have hrec := card_coloring_eq_sup_edge_add_mergeVertices (pathGraph n) huv hnadj (α := Fin k)
  have hiso :
      Nat.card (((pathGraph n).mergeVertices ⟨0, by omega⟩ ⟨2, by omega⟩).Coloring (Fin k)) =
        Nat.card ((pathGraph (n - 1)).Coloring (Fin k)) :=
    Nat.card_congr (coloringCongr (Iso.mergeVerticesPathGraphZeroTwo hn) (Equiv.refl (Fin k)))
  rw [← tailTriangleGraph_eq_pathGraph_sup_edge hn, hiso,
    card_coloring_pathGraph (by omega : 1 ≤ n) k,
    card_coloring_pathGraph (by omega : 1 ≤ n - 1) k,
    show n - 1 - 1 = n - 2 by omega] at hrec
  rcases k with _ | _ | k
  · simp only [Nat.zero_mul] at hrec ⊢; omega
  · simp only [Nat.add_sub_cancel, zero_pow (by omega : n - 1 ≠ 0),
      zero_pow (by omega : n - 2 ≠ 0), mul_zero] at hrec ⊢; omega
  · have hk1 : k + 1 + 1 - 1 = k + 1 := by omega
    have hk2 : k + 1 + 1 - 2 = k := by omega
    have hpow : (k + 1) ^ (n - 1) = (k + 1) ^ (n - 2) * (k + 1) := by
      rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
    rw [hk1, hpow] at hrec; rw [hk1, hk2]
    have hmul : (k + 1 + 1) * ((k + 1) ^ (n - 2) * (k + 1)) =
        (k + 1 + 1) * (k + 1) ^ (n - 2) * k + (k + 1 + 1) * (k + 1) ^ (n - 2) := by ring
    omega

end TailTriangleColoring

section DobinskiSplitHelper

private lemma tsum_dobinski_split_add (f : ℕ → ℕ → ℝ)
    (hs_row : ∀ k : ℕ, Summable (f k))
    (hs_outer : Summable fun k : ℕ ↦ ∑' l : ℕ, f k l) (N : ℕ) :
    (∑' k : ℕ, ∑' l : ℕ, f k l) =
      (∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, f k l) +
        (∑' m : ℕ, ∑ k ∈ Finset.range N, f k (m + N)) +
        ∑' m : ℕ, ((∑ l ∈ Finset.range N, f (m + N) l) + ∑' r : ℕ, f (m + N) (r + N)) := by
  rw [← hs_outer.sum_add_tsum_nat_add N]
  have hhead : ∑ k ∈ Finset.range N, (∑' l : ℕ, f k l) =
      (∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, f k l) +
        ∑' m : ℕ, ∑ k ∈ Finset.range N, f k (m + N) := by
    rw [Finset.sum_congr rfl fun k _ ↦ ((hs_row k).sum_add_tsum_nat_add N).symm,
      Finset.sum_add_distrib]
    exact congrArg _ (Summable.tsum_finsetSum fun k _ ↦
      (hs_row k).comp_injective (add_left_injective N)).symm
  rw [hhead, tsum_congr fun m ↦ ((hs_row (m + N)).sum_add_tsum_nat_add N).symm, add_assoc]

private lemma tsum_dobinski_pos_of_box (f : ℕ → ℕ → ℝ)
    (hs_row : ∀ k : ℕ, Summable (f k)) (hs_outer : Summable fun k : ℕ ↦ ∑' l : ℕ, f k l)
    (hs_symm : ∀ k l : ℕ, f k l = f l k) (N : ℕ)
    (hbox : 0 < ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, f k l)
    (hstrip : ∀ m : ℕ, 0 ≤ ∑ k ∈ Finset.range N, f k (m + N))
    (hquad : ∀ m r : ℕ, 0 ≤ f (m + N) (r + N)) : 0 < ∑' k : ℕ, ∑' l : ℕ, f k l := by
  rw [tsum_dobinski_split_add f hs_row hs_outer N]
  have h1 : 0 ≤ ∑' m : ℕ, ∑ k ∈ Finset.range N, f k (m + N) := tsum_nonneg hstrip
  have h2 : 0 ≤ ∑' m : ℕ, ((∑ l ∈ Finset.range N, f (m + N) l) + ∑' r : ℕ, f (m + N) (r + N)) :=
    tsum_nonneg fun m ↦ add_nonneg (by simpa [hs_symm] using hstrip m) (tsum_nonneg (hquad m))
  linarith

private lemma tsum_dobinski_pos_of_quad (f : ℕ → ℕ → ℝ)
    (hs_row : ∀ k : ℕ, Summable (f k)) (hs_outer : Summable fun k : ℕ ↦ ∑' l : ℕ, f k l)
    (hs_symm : ∀ k l : ℕ, f k l = f l k) (N : ℕ)
    (hbox : 0 ≤ ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, f k l)
    (hstrip : ∀ m : ℕ, 0 ≤ ∑ k ∈ Finset.range N, f k (m + N))
    (hquad : ∀ m r : ℕ, 0 ≤ f (m + N) (r + N))
    {m₀ r₀ : ℕ} (hpos : 0 < f (m₀ + N) (r₀ + N)) : 0 < ∑' k : ℕ, ∑' l : ℕ, f k l := by
  rw [tsum_dobinski_split_add f hs_row hs_outer N]
  have h1 : 0 ≤ ∑' m : ℕ, ∑ k ∈ Finset.range N, f k (m + N) := tsum_nonneg hstrip
  let tailTerm : ℕ → ℝ := fun m ↦
    (∑ l ∈ Finset.range N, f (m + N) l) + ∑' r : ℕ, f (m + N) (r + N)
  have htail_sum : Summable tailTerm := (hs_outer.comp_injective (add_left_injective N)).congr
    fun m ↦ ((hs_row (m + N)).sum_add_tsum_nat_add N).symm
  have htail_pos := htail_sum.tsum_pos
    (fun m ↦ add_nonneg (by simpa [hs_symm] using hstrip m) (tsum_nonneg (hquad m))) m₀
    (add_pos_of_nonneg_of_pos (by simpa [hs_symm] using hstrip m₀)
      (((hs_row (m₀ + N)).comp_injective (add_left_injective N)).tsum_pos
        (fun r ↦ hquad m₀ r) r₀ hpos))
  linarith

end DobinskiSplitHelper

section TailTriangleVsPath

private lemma tailTriangle_vs_path_box_pos (n p : ℕ) (hn : 5 ≤ n) (c : ℕ → ℝ)
    (hc1 : c 1 = (2 : ℝ) ^ p) (hc2 : c 2 = (3 : ℝ) ^ p * (2 : ℝ) ^ (n - 4))
    (hc3 : c 3 = (4 : ℝ) ^ p * (3 : ℝ) ^ (n - 4) / 2)
    (hc4 : c 4 = (5 : ℝ) ^ p * (4 : ℝ) ^ (n - 4) / 6) :
    let term : ℕ → ℕ → ℝ := fun a b ↦
      c a * c b * ((a : ℝ) - b) ^ 2 * ((a : ℝ) * b - a - b)
    0 < 2 * (term 1 2 + term 1 3 + term 1 4 + term 2 3 + term 2 4 + term 3 4) := by
  intro term
  obtain ⟨m, hm⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  rw [show n - 4 = m + 1 by omega] at hc2 hc3 hc4
  have h12 : term 1 2 + term 2 3 =
      3 * (12 : ℝ) ^ p * (6 : ℝ) ^ m - 2 * (6 : ℝ) ^ p * (2 : ℝ) ^ m := by
    dsimp only [term]; rw [hc1, hc2, hc3]; push_cast
    rw [show (12 : ℝ) = 3 * 4 by norm_num, show (6 : ℝ) = 2 * 3 by norm_num,
      mul_pow, mul_pow, mul_pow, pow_succ (2 : ℝ), pow_succ (3 : ℝ)]
    ring
  have h13 : (3 / 4 : ℝ) * term 2 4 + term 1 3 =
      8 * (15 : ℝ) ^ p * (8 : ℝ) ^ m - 6 * (8 : ℝ) ^ p * (3 : ℝ) ^ m := by
    dsimp only [term]; rw [hc1, hc2, hc3, hc4]; push_cast
    rw [show (15 : ℝ) = 3 * 5 by norm_num, show (8 : ℝ) = 2 * 4 by norm_num,
      mul_pow, mul_pow, mul_pow, pow_succ (2 : ℝ), pow_succ (3 : ℝ), pow_succ (4 : ℝ)]
    ring
  have h14 : (1 / 4 : ℝ) * term 2 4 + term 3 4 + term 1 4 =
      (8 / 3 : ℝ) * (15 : ℝ) ^ p * (8 : ℝ) ^ m + 5 * (20 : ℝ) ^ p * (12 : ℝ) ^ m -
        6 * (10 : ℝ) ^ p * (4 : ℝ) ^ m := by
    dsimp only [term]; rw [hc1, hc2, hc3, hc4]; push_cast
    rw [show (15 : ℝ) = 3 * 5 by norm_num, show (20 : ℝ) = 4 * 5 by norm_num,
      show (10 : ℝ) = 2 * 5 by norm_num, show (8 : ℝ) = 2 * 4 by norm_num,
      show (12 : ℝ) = 3 * 4 by norm_num]
    simp only [mul_pow, pow_succ]; ring
  have hmono : ∀ {a b a' b' : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ a' → b ≤ b' →
      a ^ p * b ^ m ≤ a' ^ p * b' ^ m := fun ha hb haa hbb ↦
    mul_le_mul (pow_le_pow_left₀ ha haa p) (pow_le_pow_left₀ hb hbb m) (pow_nonneg hb m)
      (pow_nonneg (ha.trans haa) p)
  have hp1 : 0 < term 1 2 + term 2 3 := by
    have hle := hmono (by norm_num) (by norm_num)
      (by norm_num : (6 : ℝ) ≤ 12) (by norm_num : (2 : ℝ) ≤ 6)
    have hpos : (0 : ℝ) < (6 : ℝ) ^ p * (2 : ℝ) ^ m := by positivity
    linarith [h12]
  have hp2 : 0 < (3 / 4 : ℝ) * term 2 4 + term 1 3 := by
    have hle := hmono (by norm_num) (by norm_num)
      (by norm_num : (8 : ℝ) ≤ 15) (by norm_num : (3 : ℝ) ≤ 8)
    have hpos : (0 : ℝ) < (8 : ℝ) ^ p * (3 : ℝ) ^ m := by positivity
    linarith [h13]
  have hp3 : 0 < (1 / 4 : ℝ) * term 2 4 + term 3 4 + term 1 4 := by
    have hle1 := hmono (by norm_num) (by norm_num)
      (by norm_num : (10 : ℝ) ≤ 15) (by norm_num : (4 : ℝ) ≤ 8)
    have hle2 := hmono (by norm_num) (by norm_num)
      (by norm_num : (10 : ℝ) ≤ 20) (by norm_num : (4 : ℝ) ≤ 12)
    have hpos : (0 : ℝ) < (10 : ℝ) ^ p * (4 : ℝ) ^ m := by positivity
    linarith [h14]
  linarith

/-- For `5 ≤ n` and any finite `W`,
$\mathcal{A}(Q_{n - 1} \oplus_g p K_1) < \mathcal{A}(P_n \oplus_g p K_1)$. -/
theorem avgColorCount_tailTriangleGraph_sum_bot_lt_pathGraph_sum_bot {W : Type*} [Finite W]
    {n : ℕ} (hn : 5 ≤ n) :
    (tailTriangleGraph (n - 1) ⊕g (⊥ : SimpleGraph W)).avgColorCount <
      (pathGraph n ⊕g (⊥ : SimpleGraph W)).avgColorCount := by
  let G₁ := pathGraph n ⊕g (⊥ : SimpleGraph W)
  let G₂ := tailTriangleGraph (n - 1) ⊕g (⊥ : SimpleGraph W)
  let p := Nat.card W
  let c : ℕ → ℝ := fun a ↦ ((a + 1 : ℝ) ^ (p + 1) * (a : ℝ) ^ (n - 3)) / (((a + 1)! : ℕ) : ℝ)
  let term : ℕ → ℕ → ℝ := fun a b ↦
    c a * c b * ((a : ℝ) - b) ^ 2 * ((a : ℝ) * b - a - b)
  let f : ℕ → ℕ → ℝ := fun k l ↦
    ((k : ℝ) - l) *
      ((Nat.card (G₁.Coloring (Fin k)) : ℝ) * Nat.card (G₂.Coloring (Fin l)) -
        (Nat.card (G₂.Coloring (Fin k)) : ℝ) * Nat.card (G₁.Coloring (Fin l))) /
      ((k ! : ℝ) * (l ! : ℝ))
  have hc_pos : ∀ a : ℕ, 1 ≤ a → 0 < c a := fun a ha ↦ by
    dsimp only [c]; have : (0 : ℝ) < a := Nat.cast_pos.2 (by omega); positivity
  have hc_ratio : (3 / 2 : ℝ) * c 1 ≤ c 3 := by
    dsimp only [c]
    have h3 : (3 : ℝ) ^ 2 ≤ (3 : ℝ) ^ (n - 3) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
    have hfact1 : ((1 + 1)! : ℕ) = 2 := by decide
    have hfact3 : ((3 + 1)! : ℕ) = 24 := by decide
    rw [hfact1, hfact3]; push_cast
    rw [show (1 : ℝ) + 1 = 2 by norm_num, show (3 : ℝ) + 1 = 4 by norm_num,
      show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, pow_succ (2 : ℝ), one_pow]
    nlinarith
  have hcol1 : ∀ k : ℕ, Nat.card (G₁.Coloring (Fin k)) = k * (k - 1) ^ (n - 1) * k ^ p := fun k ↦ by
    dsimp only [G₁, p]
    rw [card_coloring_sum, card_coloring_pathGraph (by omega : 1 ≤ n) k, card_coloring_bot]
  have hcol2 : ∀ k : ℕ,
      Nat.card (G₂.Coloring (Fin k)) = k * (k - 1) ^ (n - 3) * (k - 2) * k ^ p := fun k ↦ by
    dsimp only [G₂, p]
    rw [card_coloring_sum, card_coloring_tailTriangleGraph (by omega : 3 ≤ n - 1) k,
      card_coloring_bot, show n - 1 - 2 = n - 3 by omega]
  have hf_zero_left : ∀ {k l : ℕ}, k ≤ 1 → f k l = 0 := fun {k l} hk ↦ by
    dsimp only [f]
    have hzero : Nat.card (G₁.Coloring (Fin k)) = 0 ∧ Nat.card (G₂.Coloring (Fin k)) = 0 := by
      rw [hcol1, hcol2]
      rcases k with _ | _ | k
      · simp
      · simp [zero_pow (by omega : n - 1 ≠ 0), zero_pow (by omega : n - 3 ≠ 0)]
      · omega
    simp [hzero.1, hzero.2]
  have hf_symm : ∀ k l : ℕ, f k l = f l k := fun k l ↦ by dsimp only [f]; ring
  have hf_zero_right : ∀ {k l : ℕ}, l ≤ 1 → f k l = 0 := fun {k l} hl ↦
    (hf_symm k l).trans (hf_zero_left hl)
  have hf_eq_term : ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → f (a + 1) (b + 1) = term a b := by
    intro a b ha hb
    dsimp only [f, term]
    rw [hcol1 (a + 1), hcol2 (b + 1), hcol2 (a + 1), hcol1 (b + 1)]
    simp only [Nat.add_sub_cancel, show a + 1 - 2 = a - 1 by omega, show b + 1 - 2 = b - 1 by omega]
    rw [show n - 1 = (n - 3) + 2 by omega]; push_cast
    rw [Nat.cast_sub ha, Nat.cast_sub hb, Nat.cast_one, pow_add, pow_add]
    dsimp only [c]
    field_simp [Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (a + 1)),
      Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (b + 1))]
    ring
  have hc1 : c 1 = (2 : ℝ) ^ p := by
    dsimp only [c]; rw [show ((1 + 1)! : ℕ) = 2 by decide]; push_cast; ring
  have hc2 : c 2 = (3 : ℝ) ^ p * (2 : ℝ) ^ (n - 4) := by
    dsimp only [c]; rw [show ((2 + 1)! : ℕ) = 6 by decide, show n - 3 = (n - 4) + 1 by omega]
    push_cast; rw [show (2 : ℝ) + 1 = 3 by norm_num, pow_succ (3 : ℝ) p, pow_succ (2 : ℝ)]; ring
  have hc3 : c 3 = (4 : ℝ) ^ p * (3 : ℝ) ^ (n - 4) / 2 := by
    dsimp only [c]; rw [show ((3 + 1)! : ℕ) = 24 by decide, show n - 3 = (n - 4) + 1 by omega]
    push_cast; rw [show (3 : ℝ) + 1 = 4 by norm_num, pow_succ (4 : ℝ) p, pow_succ (3 : ℝ)]; ring
  have hc4 : c 4 = (5 : ℝ) ^ p * (4 : ℝ) ^ (n - 4) / 6 := by
    dsimp only [c]; rw [show ((4 + 1)! : ℕ) = 120 by decide, show n - 3 = (n - 4) + 1 by omega]
    push_cast; rw [show (4 : ℝ) + 1 = 5 by norm_num, pow_succ (5 : ℝ) p, pow_succ (4 : ℝ)]; ring
  have hterm_symm : ∀ a b : ℕ, term a b = term b a := fun a b ↦ by dsimp only [term]; ring
  have hterm_nonneg : ∀ {a b : ℕ}, 2 ≤ a → 2 ≤ b → 0 ≤ term a b := fun {a b} ha hb ↦ by
    dsimp only [term]
    have haR : (2 : ℝ) ≤ a := Nat.cast_le.2 ha
    have hbR : (2 : ℝ) ≤ b := Nat.cast_le.2 hb
    exact mul_nonneg (mul_nonneg (mul_nonneg (hc_pos a (by omega)).le (hc_pos b (by omega)).le)
      (sq_nonneg _)) (by nlinarith)
  have hbox : 0 < ∑ k ∈ Finset.range 6, ∑ l ∈ Finset.range 6, f k l := by
    have hsum6 : ∀ g : ℕ → ℝ, g 0 = 0 → g 1 = 0 →
        ∑ i ∈ Finset.range 6, g i = g 2 + g 3 + g 4 + g 5 := fun g h0 h1 ↦ by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1]
    have hcol_row : ∀ {a : ℕ}, 1 ≤ a →
        ∑ l ∈ Finset.range 6, f (a + 1) l = term a 1 + term a 2 + term a 3 + term a 4 :=
      fun {a} ha ↦ by
        rw [hsum6 _ (hf_zero_right (by omega)) (hf_zero_right (by omega)),
          hf_eq_term ha (by omega), hf_eq_term ha (by omega),
          hf_eq_term ha (by omega), hf_eq_term ha (by omega)]
    rw [hsum6 _ (Finset.sum_eq_zero fun l _ ↦ hf_zero_left (by omega))
        (Finset.sum_eq_zero fun l _ ↦ hf_zero_left (by omega)),
      hcol_row (by omega), hcol_row (by omega), hcol_row (by omega), hcol_row (by omega),
      hterm_symm 2 1, hterm_symm 3 1, hterm_symm 4 1, hterm_symm 3 2, hterm_symm 4 2,
      hterm_symm 4 3]
    have hdiag : ∀ a, term a a = 0 := fun a ↦ by dsimp only [term]; simp
    rw [hdiag 1, hdiag 2, hdiag 3, hdiag 4,
      show 0 + term 1 2 + term 1 3 + term 1 4 + (term 1 2 + 0 + term 2 3 + term 2 4) +
          (term 1 3 + term 2 3 + 0 + term 3 4) + (term 1 4 + term 2 4 + term 3 4 + 0) =
        2 * (term 1 2 + term 1 3 + term 1 4 + term 2 3 + term 2 4 + term 3 4) by ring]
    exact tailTriangle_vs_path_box_pos n p hn c hc1 hc2 hc3 hc4
  have hstrip : ∀ m : ℕ, 0 ≤ ∑ k ∈ Finset.range 6, f k (m + 6) := fun m ↦ by
    have hsum : ∑ k ∈ Finset.range 6, f k (m + 6) =
        (term 1 (m + 5) + term 3 (m + 5)) + term 2 (m + 5) + term 4 (m + 5) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [hf_zero_left (by omega), hf_zero_left (by omega), show m + 6 = (m + 5) + 1 by omega,
        hf_eq_term (by omega) (by omega), hf_eq_term (by omega) (by omega),
        hf_eq_term (by omega) (by omega), hf_eq_term (by omega) (by omega)]; ring
    have h2 : 0 ≤ term 2 (m + 5) := hterm_nonneg (by omega) (by omega)
    have h4 : 0 ≤ term 4 (m + 5) := hterm_nonneg (by omega) (by omega)
    have h13 : 0 ≤ term 1 (m + 5) + term 3 (m + 5) := by
      set b : ℕ := m + 5
      have hpoly : 0 ≤ 3 * (((b : ℝ) - 3) ^ 2 * (2 * b - 3)) - 2 * ((b : ℝ) - 1) ^ 2 := by
        rw [show (b : ℝ) = (m : ℝ) + 5 by dsimp [b]; push_cast; ring]; ring_nf; positivity
      have hmul1 := mul_nonneg (div_nonneg (hc_pos 1 (by omega)).le (by norm_num : (0 : ℝ) ≤ 2))
        hpoly
      have hmul2 := mul_le_mul_of_nonneg_right hc_ratio (by
        have hbR : (5 : ℝ) ≤ b := by dsimp [b]; push_cast; linarith
        nlinarith : 0 ≤ ((b : ℝ) - 3) ^ 2 * (2 * b - 3))
      rw [show term 1 b + term 3 b = c b * (c 3 * (((b : ℝ) - 3) ^ 2 * (2 * b - 3)) -
          c 1 * ((b : ℝ) - 1) ^ 2) by dsimp only [term]; ring]
      exact mul_nonneg (hc_pos b (by omega)).le (by linarith)
    linarith [hsum]
  have hquad : ∀ m r : ℕ, 0 ≤ f (m + 6) (r + 6) := fun m r ↦ by
    rw [show m + 6 = (m + 5) + 1 by omega, show r + 6 = (r + 5) + 1 by omega,
      hf_eq_term (by omega) (by omega)]
    exact hterm_nonneg (by omega) (by omega)
  have htsum_pos := tsum_dobinski_pos_of_box f (summable_dobinski_cross_row G₁ G₂)
    (summable_dobinski_cross G₁ G₂) hf_symm 6 hbox hstrip hquad
  have hcross := tsum_dobinski_cross G₁ G₂
  change 2 * Real.exp 1 ^ 2 * ((G₁.graphicalTwoBell : ℝ) * G₂.graphicalBell -
      (G₂.graphicalTwoBell : ℝ) * G₁.graphicalBell) = ∑' k : ℕ, ∑' l : ℕ, f k l at hcross
  have hexp : 0 < 2 * Real.exp 1 ^ 2 := by positivity
  rw [avgColorCount_lt_avgColorCount_iff]
  exact_mod_cast (by nlinarith :
    (G₂.graphicalTwoBell : ℝ) * G₁.graphicalBell < (G₁.graphicalTwoBell : ℝ) * G₂.graphicalBell)

end TailTriangleVsPath

section PathVsCycle

private lemma bell_three : Nat.bell 3 = 5 := by
  rw [Nat.bell_succ, show Finset.Iic 2 = {0, 1, 2} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num

private lemma bell_four : Nat.bell 4 = 15 := by
  rw [Nat.bell_succ, show Finset.Iic 3 = {0, 1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, bell_three]
  norm_num

private def isoEmptyLeftSum {V W : Type*} [IsEmpty V] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H) ≃g H where
  toFun := Sum.elim isEmptyElim id
  invFun := Sum.inr
  left_inv := fun | .inl v => isEmptyElim v | .inr _ => rfl
  right_inv _ := rfl
  map_rel_iff' := by
    rintro (v₁ | w₁) (v₂ | w₂)
    · exact isEmptyElim v₁
    · exact isEmptyElim v₁
    · exact isEmptyElim v₂
    · rfl

/-- Exact average color count of `pathGraph 4`: $\mathcal{A}(P_4) = 3$. -/
theorem avgColorCount_pathGraph_four : (pathGraph 4).avgColorCount = 3 := by
  rw [avgColorCount_pathGraph (by omega : 1 ≤ 4), show 4 - 1 = 3 by omega, bell_three, bell_four]
  norm_num

/-- Exact average color count of `cycleGraph 4`: $\mathcal{A}(C_4) = 3$. -/
theorem avgColorCount_cycleGraph_four : (cycleGraph 4).avgColorCount = 3 := by
  have he4 : cycleGraph 4 ≃g (cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 0))) :=
    (isoEmptyLeftSum (⊥ : SimpleGraph (Fin 0)) (cycleGraph 4)).symm.trans Iso.sumComm
  rw [he4.avgColorCount_eq, avgColorCount_cycleGraph_sum_bot (W := Fin 0) (by omega : 3 ≤ 4),
    Nat.card_fin]
  have hsum3 : ∀ g : ℕ → ℤ, ∑ x ∈ Finset.Icc 1 3, g x = g 1 + g 2 + g 3 := fun g ↦ by
    rw [show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]; ring
  rw [hsum3, hsum3]
  norm_num [Nat.bell_one, Nat.bell_two, bell_three, bell_four]

/-- Exact average color count of $\overline{K_0} \oplus_g P_4$:
$\mathcal{A}(\overline{K_0} \oplus_g P_4) = 3$. -/
theorem avgColorCount_bot_sum_pathGraph_four {V : Type*} [Finite V] [IsEmpty V] :
    ((⊥ : SimpleGraph V) ⊕g pathGraph 4).avgColorCount = 3 := by
  rw [(isoEmptyLeftSum (⊥ : SimpleGraph V) (pathGraph 4)).avgColorCount_eq,
    avgColorCount_pathGraph_four]

/-- Exact average color count of $\overline{K_0} \oplus_g C_4$:
$\mathcal{A}(\overline{K_0} \oplus_g C_4) = 3$. -/
theorem avgColorCount_bot_sum_cycleGraph_four {V : Type*} [Finite V] [IsEmpty V] :
    ((⊥ : SimpleGraph V) ⊕g cycleGraph 4).avgColorCount = 3 := by
  rw [(isoEmptyLeftSum (⊥ : SimpleGraph V) (cycleGraph 4)).avgColorCount_eq,
    avgColorCount_cycleGraph_four]

private lemma card_coloring_fin_pos_of_le {V : Type*} [Finite V] (G : SimpleGraph V)
    {k : ℕ} (hk : Nat.card V ≤ k) : 0 < Nat.card (G.Coloring (Fin k)) := by
  rw [card_coloring_fin_eq_sum_colorPartitionCount_mul_descFactorial]
  refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
    ⟨Nat.card V, Finset.mem_range.2 (Nat.lt_succ_self (Nat.card V)), ?_⟩
  rw [colorPartitionCount_card_self, one_mul]
  exact Nat.descFactorial_pos.2 hk

private lemma coloring_div_fact_le {V : Type*} [Finite V] (G : SimpleGraph V) (a b d : ℕ)
    (h0 : G.colorPartitionCount 0 = 0 ∨
      (Nat.descFactorial a 0 : ℝ) / (a ! : ℝ) / d ≤ (Nat.descFactorial b 0 : ℝ) / (b ! : ℝ))
    (hj : ∀ j : ℕ, 1 ≤ j →
      (Nat.descFactorial a j : ℝ) / (a ! : ℝ) / d ≤ (Nat.descFactorial b j : ℝ) / (b ! : ℝ)) :
    ((Nat.card (G.Coloring (Fin a)) : ℝ) / (a ! : ℝ)) / d ≤
      (Nat.card (G.Coloring (Fin b)) : ℝ) / (b ! : ℝ) := by
  rw [card_coloring_fin_eq_sum_colorPartitionCount_mul_descFactorial,
    card_coloring_fin_eq_sum_colorPartitionCount_mul_descFactorial]
  push_cast; simp_rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rcases eq_or_ne j 0 with rfl | hj0
  · rcases h0 with hzero | hle
    · simp [hzero]
    · rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv] at hle
      linarith [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (G.colorPartitionCount 0))]
  · have hle := hj j (Nat.one_le_iff_ne_zero.2 hj0)
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv] at hle
    linarith [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (G.colorPartitionCount j))]

private lemma coloring_div_fact_two_le {V : Type*} [Finite V] (G : SimpleGraph V) (b d : ℕ)
    (h0 : G.colorPartitionCount 0 = 0 ∨ (1 : ℝ) / 2 / d ≤ 1 / (b ! : ℝ))
    (h1 : (1 : ℝ) / d ≤ (b : ℝ) / (b ! : ℝ))
    (h2 : (1 : ℝ) / d ≤ (Nat.descFactorial b 2 : ℝ) / (b ! : ℝ)) :
    ((Nat.card (G.Coloring (Fin 2)) : ℝ) / (2 ! : ℝ)) / d ≤
      (Nat.card (G.Coloring (Fin b)) : ℝ) / (b ! : ℝ) :=
  coloring_div_fact_le G 2 b d (by simpa using h0) fun
    | 0, h => absurd h (by omega)
    | 1, _ => by simpa [Nat.descFactorial_one] using h1
    | 2, _ => by simpa using h2
    | j + 3, _ => by
      rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega : 2 < j + 3)]
      norm_num; positivity

private lemma colC_zero_of_le_one {n k : ℕ} (hn : 3 ≤ n) (hk : k ≤ 1) :
    (Nat.card ((cycleGraph n).Coloring (Fin k)) : ℝ) = 0 := by
  have hR : (Nat.card ((cycleGraph n).Coloring (Fin k)) : ℝ) =
      ((k : ℝ) - 1) ^ n + (-1 : ℝ) ^ n * ((k : ℝ) - 1) := by
    exact_mod_cast card_coloring_cycleGraph hn k
  rw [hR]; rcases k with _ | k'
  · rw [Nat.cast_zero, zero_sub]; ring
  · have hk' : k' = 0 := by omega
    subst hk'; simp [zero_pow (by omega : n ≠ 0)]

private lemma colP_zero_of_le_one {n k : ℕ} (hn : 3 ≤ n) (hk : k ≤ 1) :
    (Nat.card ((pathGraph n).Coloring (Fin k)) : ℝ) = 0 := by
  rw [card_coloring_pathGraph (by omega : 1 ≤ n) k]; rcases k with _ | k'
  · simp
  · have hk' : k' = 0 := by omega
    subst hk'; simp [zero_pow (by omega : n - 1 ≠ 0)]

private lemma colC_real {n k : ℕ} (hn : 3 ≤ n) :
    (Nat.card ((cycleGraph n).Coloring (Fin k)) : ℝ) =
      ((k : ℝ) - 1) * (((k : ℝ) - 1) ^ (n - 1) + (-1 : ℝ) ^ n) := by
  have hR : (Nat.card ((cycleGraph n).Coloring (Fin k)) : ℝ) =
      ((k : ℝ) - 1) ^ n + (-1 : ℝ) ^ n * ((k : ℝ) - 1) := by
    exact_mod_cast card_coloring_cycleGraph hn k
  rw [hR]; conv_lhs => arg 1; rw [show n = (n - 1) + 1 by omega, pow_succ]
  ring

private lemma colP_real {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    (Nat.card ((pathGraph n).Coloring (Fin k)) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) ^ (n - 1) := by
  rw [card_coloring_pathGraph hn k]; push_cast; rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]

private lemma cycle_path_kernel_formula {n k l : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) (hl : 2 ≤ l) :
    let colC : ℕ → ℝ := fun r ↦ (Nat.card ((cycleGraph n).Coloring (Fin r)) : ℝ)
    let colP : ℕ → ℝ := fun r ↦ (Nat.card ((pathGraph n).Coloring (Fin r)) : ℝ)
    let x : ℝ := (k : ℝ) - 1
    let y : ℝ := (l : ℝ) - 1
    colC k * colP l - colP k * colC l = x * y * (x ^ (n - 2) * y ^ (n - 2) * (x - y) +
        (-1 : ℝ) ^ n * ((y + 1) * y ^ (n - 2) - (x + 1) * x ^ (n - 2))) := by
  intro colC colP x y; dsimp only [colC, colP]
  rw [colC_real hn, colP_real (by omega) hl, colP_real (by omega) hk, colC_real hn]
  rw [show (k : ℝ) = x + 1 by dsimp [x]; ring, show (l : ℝ) = y + 1 by dsimp [y]; ring,
    show n - 1 = (n - 2) + 1 by omega, pow_succ, pow_succ]
  ring

private lemma cycle_path_kernel_pos_of_odd {n k l : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (hl : 2 ≤ l) (hlk : l < k) :
    let colC : ℕ → ℝ := fun r ↦ (Nat.card ((cycleGraph n).Coloring (Fin r)) : ℝ)
    let colP : ℕ → ℝ := fun r ↦ (Nat.card ((pathGraph n).Coloring (Fin r)) : ℝ)
    0 < ((k : ℝ) - l) * (colC k * colP l - colP k * colC l) := by
  intro colC colP
  rw [cycle_path_kernel_formula hn (by omega) hl, hodd.neg_one_pow]
  have hy : (0 : ℝ) < (l : ℝ) - 1 := by have : (2 : ℝ) ≤ l := Nat.cast_le.2 hl; linarith
  have hxy : (l : ℝ) - 1 + 1 ≤ (k : ℝ) - 1 := by
    have : ((l + 1 : ℕ) : ℝ) ≤ k := Nat.cast_le.2 hlk; push_cast at this; linarith
  have hx : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hpow : ((l : ℝ) - 1) ^ (n - 2) ≤ ((k : ℝ) - 1) ^ (n - 2) :=
    pow_le_pow_left₀ hy.le (by linarith) (n - 2)
  have h1 := mul_pos (mul_pos (pow_pos hx (n - 2)) (pow_pos hy (n - 2)))
    (by linarith : 0 < ((k : ℝ) - 1) - ((l : ℝ) - 1))
  have h2 := lt_of_lt_of_le
    (mul_lt_mul_of_pos_right (by linarith : (l : ℝ) - 1 + 1 < (k : ℝ) - 1 + 1) (pow_pos hy (n - 2)))
    (mul_le_mul_of_nonneg_left hpow (by linarith : (0 : ℝ) ≤ (k : ℝ) - 1 + 1))
  exact mul_pos (by linarith) (mul_pos (mul_pos hx hy) (by linarith))

private lemma cycle_path_kernel_pos_of_three_le {n k l : ℕ} (hn : 4 ≤ n) (heven : Even n)
    (hl : 3 ≤ l) (hlk : l < k) :
    let colC : ℕ → ℝ := fun r ↦ (Nat.card ((cycleGraph n).Coloring (Fin r)) : ℝ)
    let colP : ℕ → ℝ := fun r ↦ (Nat.card ((pathGraph n).Coloring (Fin r)) : ℝ)
    0 < ((k : ℝ) - l) * (colC k * colP l - colP k * colC l) := by
  intro colC colP
  rw [cycle_path_kernel_formula (by omega) (by omega) (by omega : 2 ≤ l), heven.neg_one_pow]
  set x : ℝ := (k : ℝ) - 1
  set y : ℝ := (l : ℝ) - 1
  have hy2 : 2 ≤ y := by have : (3 : ℝ) ≤ l := Nat.cast_le.2 hl; dsimp only [y]; linarith
  have hxy : y + 1 ≤ x := by
    have : ((l + 1 : ℕ) : ℝ) ≤ k := Nat.cast_le.2 hlk
    push_cast at this; dsimp only [x, y]; linarith
  have hy_sq : y ^ 2 ≤ y ^ (n - 2) := pow_le_pow_right₀ (by linarith) (by omega)
  have hquad_nonneg : 0 ≤ y ^ 2 * (x - y) - (x + 1) := by
    have hfac : y ^ 2 * (x - y) - (x + 1) = (y ^ 2 - 1) * (x - y - 1) + (y - 2) * (y + 1) := by
      ring
    have hA : 0 ≤ (y ^ 2 - 1) * (x - y - 1) := mul_nonneg (by nlinarith) (by linarith)
    linarith [mul_nonneg (by linarith : 0 ≤ y - 2) (by linarith : 0 ≤ y + 1)]
  have hinner : 0 ≤ y ^ (n - 2) * (x - y) - (x + 1) := by
    linarith [mul_le_mul_of_nonneg_right hy_sq (by linarith : 0 ≤ x - y)]
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hmain := mul_pos (mul_pos hx0 hy0) (add_pos_of_nonneg_of_pos
    (mul_nonneg (pow_nonneg hx0.le (n - 2)) hinner)
    (mul_pos (by linarith : 0 < y + 1) (pow_pos hy0 (n - 2))))
  rw [show x * y * (x ^ (n - 2) * y ^ (n - 2) * (x - y) +
        1 * ((y + 1) * y ^ (n - 2) - (x + 1) * x ^ (n - 2))) =
      x * y * (x ^ (n - 2) * (y ^ (n - 2) * (x - y) - (x + 1)) + (y + 1) * y ^ (n - 2)) by ring]
  exact mul_pos (by dsimp only [x, y] at hxy; linarith) hmain

private lemma cycle_path_kernel_two_of_even {n k : ℕ} (hn : 4 ≤ n) (heven : Even n) (hk : 2 ≤ k) :
    let colC : ℕ → ℝ := fun r ↦ (Nat.card ((cycleGraph n).Coloring (Fin r)) : ℝ)
    let colP : ℕ → ℝ := fun r ↦ (Nat.card ((pathGraph n).Coloring (Fin r)) : ℝ)
    colC k * colP 2 - colP k * colC 2 = -2 * ((k : ℝ) - 1) * (((k : ℝ) - 1) ^ (n - 2) - 1) := by
  intro colC colP
  rw [cycle_path_kernel_formula (by omega) hk (by omega : 2 ≤ 2), heven.neg_one_pow]
  norm_num; ring

private lemma cycle_path_even_ge_six_box_nonneg {n : ℕ} (hn : 6 ≤ n) (heven : Even n)
    (c : ℕ → ℝ) (hc2_3 : c 2 ≤ 3 * c 3) (hc2_4 : c 2 ≤ 12 * c 4) (hc3 : 0 ≤ c 3) (hc4 : 0 ≤ c 4) :
    let colC : ℕ → ℝ := fun r ↦ (Nat.card ((cycleGraph n).Coloring (Fin r)) : ℝ)
    let colP : ℕ → ℝ := fun r ↦ (Nat.card ((pathGraph n).Coloring (Fin r)) : ℝ)
    let f : ℕ → ℕ → ℝ := fun k l ↦
      (c k * c l) * (((k : ℝ) - l) * (colC k * colP l - colP k * colC l))
    0 ≤ f 3 2 + f 4 2 + f 4 3 := by
  intro colC colP f
  have hf32 : f 3 2 = -4 * ((2 : ℝ) ^ (n - 2) - 1) * c 3 * c 2 := by
    dsimp only [f]; rw [cycle_path_kernel_two_of_even (by omega) heven (by omega : 2 ≤ 3)]
    norm_num; ring
  have hf42 : f 4 2 = -12 * ((3 : ℝ) ^ (n - 2) - 1) * c 4 * c 2 := by
    dsimp only [f]; rw [cycle_path_kernel_two_of_even (by omega) heven (by omega : 2 ≤ 4)]
    norm_num; ring
  have hf43 : f 4 3 =
      6 * ((6 : ℝ) ^ (n - 2) - 4 * (3 : ℝ) ^ (n - 2) + 3 * (2 : ℝ) ^ (n - 2)) * c 3 * c 4 := by
    dsimp only [f]; rw [cycle_path_kernel_formula (by omega) (by omega : 2 ≤ 4) (by omega : 2 ≤ 3),
      heven.neg_one_pow, show (6 : ℝ) = 3 * 2 by norm_num, mul_pow]; norm_num; ring
  have h2m : (16 : ℝ) ≤ (2 : ℝ) ^ (n - 2) :=
    (show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num) ▸ pow_le_pow_right₀ (by norm_num) (by omega)
  have h23 : (2 : ℝ) ^ (n - 2) ≤ (3 : ℝ) ^ (n - 2) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) (n - 2)
  have h6m : (16 : ℝ) * (3 : ℝ) ^ (n - 2) ≤ (6 : ℝ) ^ (n - 2) := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, mul_pow]
    exact mul_le_mul_of_nonneg_right h2m (by positivity)
  have hbound32 : -48 * ((2 : ℝ) ^ (n - 2) - 1) * (c 3 * c 4) ≤ f 3 2 := by
    have : 0 ≤ 4 * ((2 : ℝ) ^ (n - 2) - 1) * c 3 :=
      mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 (one_le_pow₀ (by norm_num)))) hc3
    rw [hf32]; nlinarith
  have hbound42 : -36 * ((3 : ℝ) ^ (n - 2) - 1) * (c 3 * c 4) ≤ f 4 2 := by
    have : 0 ≤ 12 * ((3 : ℝ) ^ (n - 2) - 1) * c 4 :=
      mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 (one_le_pow₀ (by norm_num)))) hc4
    rw [hf42]; nlinarith
  have hprod : 0 ≤ c 3 * c 4 := mul_nonneg hc3 hc4
  have hpoly : 0 ≤ 6 * ((6 : ℝ) ^ (n - 2) - 4 * (3 : ℝ) ^ (n - 2) + 3 * (2 : ℝ) ^ (n - 2)) -
      48 * ((2 : ℝ) ^ (n - 2) - 1) - 36 * ((3 : ℝ) ^ (n - 2) - 1) := by linarith
  rw [hf43] at *; nlinarith

private lemma cycle_path_even_ge_six_strip_nonneg {n k : ℕ} (hn : 6 ≤ n) (heven : Even n)
    (hk : 5 ≤ k) (c : ℕ → ℝ) (hc2_3 : c 2 ≤ 3 * c 3) (hck : 0 ≤ c k) (hc3 : 0 ≤ c 3) :
    let colC : ℕ → ℝ := fun r ↦ (Nat.card ((cycleGraph n).Coloring (Fin r)) : ℝ)
    let colP : ℕ → ℝ := fun r ↦ (Nat.card ((pathGraph n).Coloring (Fin r)) : ℝ)
    let f : ℕ → ℕ → ℝ := fun a b ↦
      (c a * c b) * (((a : ℝ) - b) * (colC a * colP b - colP a * colC b))
    0 ≤ f k 2 + f k 3 := by
  intro colC colP f
  set x : ℝ := (k : ℝ) - 1
  have hx4 : 4 ≤ x := by have : (5 : ℝ) ≤ k := Nat.cast_le.2 hk; dsimp only [x]; linarith
  have h2m : (16 : ℝ) ≤ (2 : ℝ) ^ (n - 2) :=
    (show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num) ▸ pow_le_pow_right₀ (by norm_num) (by omega)
  have hxm_nonneg : 0 ≤ x ^ (n - 2) := pow_nonneg (by linarith) _
  have hK2 : ((k : ℝ) - 2) * (colC k * colP 2 - colP k * colC 2) =
      -2 * x * (x - 1) * (x ^ (n - 2) - 1) := by
    dsimp only [colC, colP]; rw [cycle_path_kernel_two_of_even (by omega) heven (by omega),
      show (k : ℝ) - 2 = x - 1 by dsimp only [x]; ring]; ring
  have hK3 : ((k : ℝ) - 3) * (colC k * colP 3 - colP k * colC 3) = 2 * x * (x - 2) *
      (x ^ (n - 2) * ((2 : ℝ) ^ (n - 2) * (x - 2) - (x + 1)) + 3 * (2 : ℝ) ^ (n - 2)) := by
    dsimp only [colC, colP]; rw [cycle_path_kernel_formula (by omega) (by omega) (by omega : 2 ≤ 3),
      heven.neg_one_pow, show (k : ℝ) - 3 = x - 2 by dsimp only [x]; ring]; norm_num; ring
  have hK2_le : -2 * x * (x - 1) * x ^ (n - 2) ≤
      ((k : ℝ) - 2) * (colC k * colP 2 - colP k * colC 2) := by
    rw [hK2]; have : 0 ≤ x * (x - 1) := mul_nonneg (by linarith) (by linarith); nlinarith
  have hK2_nonpos : ((k : ℝ) - 2) * (colC k * colP 2 - colP k * colC 2) ≤ 0 := by
    rw [hK2]; have h1 : (1 : ℝ) ≤ x ^ (n - 2) := one_le_pow₀ (by linarith)
    have : 0 ≤ 2 * x * (x - 1) := mul_nonneg (by linarith) (by linarith); nlinarith
  have hK3_le : 12 * x ^ 2 * (x - 2) * x ^ (n - 2) ≤
      ((k : ℝ) - 3) * (colC k * colP 3 - colP k * colC 3) := by
    rw [hK3]; have hinner : 6 * x ≤ (2 : ℝ) ^ (n - 2) * (x - 2) - (x + 1) := by nlinarith
    have := mul_le_mul_of_nonneg_right hinner hxm_nonneg
    have : 0 ≤ 3 * (2 : ℝ) ^ (n - 2) := by positivity
    have : 0 ≤ 2 * x * (x - 2) := mul_nonneg (by linarith) (by linarith); nlinarith
  have h1 := mul_le_mul_of_nonpos_right hc2_3 hK2_nonpos
  have h1' := mul_le_mul_of_nonneg_left hK2_le (by linarith : 0 ≤ 3 * c 3)
  have h2 := mul_le_mul_of_nonneg_left hK3_le hc3
  have hpoly : 0 ≤ (12 * x ^ 2 * (x - 2) - 6 * x * (x - 1)) * x ^ (n - 2) * c 3 := by
    have hp : 0 ≤ 12 * x ^ 2 * (x - 2) - 6 * x * (x - 1) := by
      rw [show 12 * x ^ 2 * (x - 2) - 6 * x * (x - 1) = 6 * x * (2 * x * (x - 2) - (x - 1)) by
        ring]; nlinarith
    exact mul_nonneg (mul_nonneg hp hxm_nonneg) hc3
  rw [show f k 2 + f k 3 = c k * (c 2 * (((k : ℝ) - 2) * (colC k * colP 2 - colP k * colC 2)) +
      c 3 * (((k : ℝ) - 3) * (colC k * colP 3 - colP k * colC 3))) by
    dsimp only [f]; push_cast; ring]
  exact mul_nonneg hck (by linarith)

private lemma cycle_path_four_strip_nonneg {m : ℕ}
    (c : ℕ → ℝ) (hc2_3 : c 2 ≤ 2 * c 3) (hck : 0 ≤ c (m + 7)) (hc3 : 0 ≤ c 3) :
    let colC : ℕ → ℝ := fun r ↦ (Nat.card ((cycleGraph 4).Coloring (Fin r)) : ℝ)
    let colP : ℕ → ℝ := fun r ↦ (Nat.card ((pathGraph 4).Coloring (Fin r)) : ℝ)
    let f : ℕ → ℕ → ℝ := fun a b ↦
      (c a * c b) * (((a : ℝ) - b) * (colC a * colP b - colP a * colC b))
    0 ≤ f (m + 7) 2 + f (m + 7) 3 := by
  intro colC colP f
  have hK2 : (((m + 7 : ℕ) : ℝ) - 2) * (colC (m + 7) * colP 2 - colP (m + 7) * colC 2) =
      -2 * ((m : ℝ) + 6) * ((m : ℝ) + 5) * (((m : ℝ) + 6) ^ 2 - 1) := by
    dsimp only [colC, colP]
    rw [cycle_path_kernel_two_of_even (by omega) (by decide) (by omega)]; push_cast; ring
  have hK3 : (((m + 7 : ℕ) : ℝ) - 3) * (colC (m + 7) * colP 3 - colP (m + 7) * colC 3) =
      6 * ((m : ℝ) + 6) * ((m : ℝ) + 4) * (((m : ℝ) + 6) ^ 2 * ((m : ℝ) + 3) + 4) := by
    dsimp only [colC, colP]
    rw [cycle_path_kernel_formula (by omega) (by omega) (by omega : 2 ≤ 3),
      (by decide : Even 4).neg_one_pow]; push_cast; ring
  have hK2_nonpos :
      (((m + 7 : ℕ) : ℝ) - 2) * (colC (m + 7) * colP 2 - colP (m + 7) * colC 2) ≤ 0 := by
    rw [hK2]; have ha : (0 : ℝ) ≤ ((m : ℝ) + 6) ^ 2 - 1 := by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; nlinarith
    have hb : (0 : ℝ) ≤ 2 * ((m : ℝ) + 6) * ((m : ℝ) + 5) := by positivity
    nlinarith
  have h1 := mul_le_mul_of_nonpos_right hc2_3 hK2_nonpos
  have hpoly : 0 ≤ 3 * ((m : ℝ) + 4) * (((m : ℝ) + 6) ^ 2 * ((m : ℝ) + 3) + 4) -
      2 * ((m : ℝ) + 5) * (((m : ℝ) + 6) ^ 2 - 1) := by ring_nf; positivity
  have hdiff : (2 * c 3) * ((((m + 7 : ℕ) : ℝ) - 2) *
        (colC (m + 7) * colP 2 - colP (m + 7) * colC 2)) +
      c 3 * ((((m + 7 : ℕ) : ℝ) - 3) * (colC (m + 7) * colP 3 - colP (m + 7) * colC 3)) =
      2 * ((m : ℝ) + 6) * c 3 * (3 * ((m : ℝ) + 4) * (((m : ℝ) + 6) ^ 2 * ((m : ℝ) + 3) + 4) -
        2 * ((m : ℝ) + 5) * (((m : ℝ) + 6) ^ 2 - 1)) := by rw [hK2, hK3]; ring
  have hpos_prod := mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * ((m : ℝ) + 6)) hc3) hpoly
  rw [show f (m + 7) 2 + f (m + 7) 3 = c (m + 7) *
      (c 2 * ((((m + 7 : ℕ) : ℝ) - 2) * (colC (m + 7) * colP 2 - colP (m + 7) * colC 2)) +
        c 3 * ((((m + 7 : ℕ) : ℝ) - 3) * (colC (m + 7) * colP 3 - colP (m + 7) * colC 3))) by
    dsimp only [f]; push_cast; ring]
  exact mul_nonneg hck (by linarith)

private def colC4Int (k : ℕ) : ℤ := ((k : ℤ) - 1) ^ 4 + ((k : ℤ) - 1)

private def colP4Int (k : ℕ) : ℤ := (k : ℤ) * ((k : ℤ) - 1) ^ 3

private def wScaled (j k : ℕ) : ℤ := if j ≤ k then ((720 / (k - j)! : ℕ) : ℤ) else 0

private def kernel4Int (j₁ j₂ : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc (2 : ℕ) 6, ∑ l ∈ Finset.Icc (2 : ℕ) 6,
    ((k : ℤ) - l) * (colC4Int k * colP4Int l - colP4Int k * colC4Int l) *
      wScaled j₁ k * wScaled j₂ l

private lemma kernel4Int_nonneg :
    ∀ j₁ ∈ Finset.Icc (1 : ℕ) 6, ∀ j₂ ∈ Finset.Icc (1 : ℕ) 6, 0 ≤ kernel4Int j₁ j₂ := by
  decide

private lemma wScaled_cast {j k : ℕ} (hk : k ≤ 6) :
    (wScaled j k : ℝ) / 720 = (Nat.descFactorial k j : ℝ) / (k ! : ℝ) := by
  dsimp only [wScaled]; split_ifs with hjk
  · have hdvd : (k - j)! ∣ 720 := (show 6! = 720 by decide) ▸ Nat.factorial_dvd_factorial (by omega)
    have h720 : ((720 / (k - j)! : ℕ) : ℝ) * (((k - j)! : ℕ) : ℝ) = 720 := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hmul : (((k - j)! : ℕ) : ℝ) * (Nat.descFactorial k j : ℝ) = (k ! : ℝ) := by
      exact_mod_cast Nat.factorial_mul_descFactorial hjk
    rw [Int.cast_natCast, div_eq_div_iff (by norm_num)
      (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))]
    calc ((720 / (k - j)! : ℕ) : ℝ) * (k ! : ℝ)
        = ((720 / (k - j)! : ℕ) : ℝ) * (((k - j)! : ℕ) : ℝ) * (Nat.descFactorial k j : ℝ) := by
          rw [← hmul]; ring
      _ = (Nat.descFactorial k j : ℝ) * 720 := by rw [h720]; ring
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 (not_le.1 hjk)]; simp

private lemma cycle_path_four_box_nonneg {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    let colC : ℕ → ℝ := fun r ↦ (Nat.card ((cycleGraph 4).Coloring (Fin r)) : ℝ)
    let colP : ℕ → ℝ := fun r ↦ (Nat.card ((pathGraph 4).Coloring (Fin r)) : ℝ)
    let c : ℕ → ℝ := fun r ↦ (Nat.card (G.Coloring (Fin r)) : ℝ) / (r ! : ℝ)
    let f : ℕ → ℕ → ℝ := fun a b ↦
      (c a * c b) * (((a : ℝ) - b) * (colC a * colP b - colP a * colC b))
    0 ≤ ∑ k ∈ Finset.range 7, ∑ l ∈ Finset.range 7, f k l := by
  intro colC colP c f
  have hzero_l : ∀ {k l : ℕ}, k ≤ 1 → f k l = 0 := fun hk ↦ by
    dsimp only [f, colC, colP]
    rw [colC_zero_of_le_one (by omega) hk, colP_zero_of_le_one (by omega) hk]; simp
  have hzero_r : ∀ {k l : ℕ}, l ≤ 1 → f k l = 0 := fun hl ↦ by
    dsimp only [f, colC, colP]
    rw [colC_zero_of_le_one (by omega) hl, colP_zero_of_le_one (by omega) hl]; simp
  have hsplit : ∀ g : ℕ → ℝ, g 0 = 0 → g 1 = 0 →
      ∑ i ∈ Finset.range 7, g i = ∑ i ∈ Finset.Icc 2 6, g i := fun g h0 h1 ↦ by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < 7),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < 7), h0, h1, zero_add, zero_add]; rfl
  have hbox_eq : ∑ k ∈ Finset.range 7, ∑ l ∈ Finset.range 7, f k l =
      ∑ k ∈ Finset.Icc 2 6, ∑ l ∈ Finset.Icc 2 6, f k l := by
    rw [hsplit _ (Finset.sum_eq_zero fun l _ ↦ hzero_l (by omega))
      (Finset.sum_eq_zero fun l _ ↦ hzero_l (by omega))]
    exact Finset.sum_congr rfl fun k _ ↦ hsplit _ (hzero_r (by omega)) (hzero_r (by omega))
  have hc_expand : ∀ {k : ℕ}, k ≤ 6 →
      c k = ∑ j ∈ Finset.Icc 1 6, (G.colorPartitionCount j : ℝ) * ((wScaled j k : ℝ) / 720) :=
    fun {k} hk ↦ by
      dsimp only [c]; rw [card_coloring_fin_eq_sum_colorPartitionCount_mul_descFactorial]
      simp only [Nat.cast_sum, Nat.cast_mul, div_eq_mul_inv, Finset.sum_mul]
      let M := max 6 (Nat.card V)
      rw [Finset.sum_subset (Finset.range_mono (by omega : Nat.card V + 1 ≤ M + 1)) fun j _ hj ↦ by
          rw [Finset.mem_range, not_lt] at hj
          rw [colorPartitionCount_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_mul],
        ← Finset.sum_subset (show Finset.Icc (1 : ℕ) 6 ⊆ Finset.range (M + 1) from fun j hj ↦ by
          rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega) fun j _ hj ↦ by
          rw [Finset.mem_Icc, not_and_or] at hj; rcases hj with h0 | h6
          · rw [show j = 0 by omega, colorPartitionCount_zero_of_nonempty, Nat.cast_zero,
              zero_mul, zero_mul]
          · simp [Nat.descFactorial_eq_zero_iff_lt.2 (by omega : k < j)]]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [mul_assoc, ← div_eq_mul_inv, ← wScaled_cast hk]; ring
  have hcolC4 : ∀ {k : ℕ}, 2 ≤ k → colC k = (colC4Int k : ℝ) := fun {k} _ ↦ by
    dsimp only [colC, colC4Int]; rw [colC_real (by omega), (by decide : Even 4).neg_one_pow]
    push_cast; ring
  have hcolP4 : ∀ {k : ℕ}, 2 ≤ k → colP k = (colP4Int k : ℝ) := fun {k} hk ↦ by
    dsimp only [colP, colP4Int]; rw [colP_real (by omega) hk]; push_cast; ring
  let P := Finset.Icc (2 : ℕ) 6 ×ˢ Finset.Icc (2 : ℕ) 6
  let Q := Finset.Icc (1 : ℕ) 6 ×ˢ Finset.Icc (1 : ℕ) 6
  have hterm_eq : ∀ p ∈ P, f p.1 p.2 = ∑ q ∈ Q, (720 : ℝ)⁻¹ * (720 : ℝ)⁻¹ *
      ((G.colorPartitionCount q.1 : ℝ) * (G.colorPartitionCount q.2 : ℝ) *
        (((p.1 : ℝ) - p.2) * ((colC4Int p.1 : ℝ) * (colP4Int p.2 : ℝ) -
            (colP4Int p.1 : ℝ) * (colC4Int p.2 : ℝ)) *
          (wScaled q.1 p.1 : ℝ) * (wScaled q.2 p.2 : ℝ))) := fun p hp ↦ by
    have hp1 := Finset.mem_Icc.1 (Finset.mem_product.1 hp).1
    have hp2 := Finset.mem_Icc.1 (Finset.mem_product.1 hp).2
    dsimp only [f]; rw [hc_expand hp1.2, hc_expand hp2.2, hcolC4 hp1.1, hcolC4 hp2.1,
      hcolP4 hp1.1, hcolP4 hp2.1, Finset.sum_mul_sum]
    simp_rw [Finset.sum_mul]; dsimp only [Q]; rw [← Finset.sum_product']
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  have hsum_eq : ∑ k ∈ Finset.Icc (2 : ℕ) 6, ∑ l ∈ Finset.Icc (2 : ℕ) 6, f k l =
      (720 : ℝ)⁻¹ * (720 : ℝ)⁻¹ * ∑ q ∈ Q, (G.colorPartitionCount q.1 : ℝ) *
        (G.colorPartitionCount q.2 : ℝ) * (kernel4Int q.1 q.2 : ℝ) := by
    rw [← Finset.sum_product' (s := Finset.Icc (2 : ℕ) 6) (t := Finset.Icc (2 : ℕ) 6),
      Finset.sum_congr rfl hterm_eq, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp only [kernel4Int, P]; rw [Finset.sum_product]; simp_rw [← Finset.mul_sum]; push_cast; ring
  rw [hbox_eq, hsum_eq]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun q hq ↦ ?_)
  have hq' := Finset.mem_product.1 hq
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (by exact_mod_cast kernel4Int_nonneg q.1 hq'.1 q.2 hq'.2)

private lemma cycle_path_dobinski_pos {V : Type*} [Finite V] (G : SimpleGraph V)
    {n : ℕ} (hn : 3 ≤ n) (hVn : Nonempty V ∨ n ≠ 4) :
    let G₁ := G ⊕g cycleGraph n
    let G₂ := G ⊕g pathGraph n
    0 < ∑' k : ℕ, ∑' l : ℕ,
      ((k : ℝ) - l) *
        ((Nat.card (G₁.Coloring (Fin k)) : ℝ) * Nat.card (G₂.Coloring (Fin l)) -
          (Nat.card (G₂.Coloring (Fin k)) : ℝ) * Nat.card (G₁.Coloring (Fin l))) /
        ((k ! : ℝ) * (l ! : ℝ)) := by
  intro G₁ G₂
  let colC : ℕ → ℝ := fun k ↦ (Nat.card ((cycleGraph n).Coloring (Fin k)) : ℝ)
  let colP : ℕ → ℝ := fun k ↦ (Nat.card ((pathGraph n).Coloring (Fin k)) : ℝ)
  let c : ℕ → ℝ := fun k ↦ (Nat.card (G.Coloring (Fin k)) : ℝ) / (k ! : ℝ)
  let f : ℕ → ℕ → ℝ := fun k l ↦
    (c k * c l) * (((k : ℝ) - l) * (colC k * colP l - colP k * colC l))
  have hc_nonneg : ∀ k : ℕ, 0 ≤ c k := fun k ↦ by dsimp only [c]; positivity
  have hc_pos : ∀ {k : ℕ}, Nat.card V ≤ k → 0 < c k := fun {k} hk ↦ by
    dsimp only [c]; have := card_coloring_fin_pos_of_le G hk; positivity
  have hf_symm : ∀ k l : ℕ, f k l = f l k := fun k l ↦ by dsimp only [f]; ring
  have hf_zero_l : ∀ {k l : ℕ}, k ≤ 1 → f k l = 0 := fun {k l} hk ↦ by
    dsimp only [f, colC, colP]; rw [colC_zero_of_le_one hn hk, colP_zero_of_le_one hn hk]; simp
  have hf_zero_r : ∀ {k l : ℕ}, l ≤ 1 → f k l = 0 := fun {k l} hl ↦
    (hf_symm k l).trans (hf_zero_l hl)
  have hf_cross : ∀ k l : ℕ, ((k : ℝ) - l) *
        ((Nat.card (G₁.Coloring (Fin k)) : ℝ) * Nat.card (G₂.Coloring (Fin l)) -
          (Nat.card (G₂.Coloring (Fin k)) : ℝ) * Nat.card (G₁.Coloring (Fin l))) /
        ((k ! : ℝ) * (l ! : ℝ)) = f k l := fun k l ↦ by
    dsimp only [f, c, colC, colP, G₁, G₂]
    rw [card_coloring_sum, card_coloring_sum, card_coloring_sum, card_coloring_sum]; push_cast
    field_simp [Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k),
      Nat.cast_ne_zero.2 (Nat.factorial_ne_zero l)]
  have hs_row : ∀ k : ℕ, Summable (f k) := fun k ↦
    (summable_dobinski_cross_row G₁ G₂ k).congr fun l ↦ hf_cross k l
  have hs_outer : Summable fun k : ℕ ↦ ∑' l : ℕ, f k l :=
    (summable_dobinski_cross G₁ G₂).congr fun k ↦ tsum_congr fun l ↦ hf_cross k l
  have finish : ∀ N : ℕ, (0 ≤ ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, f k l) →
      (∀ m : ℕ, 0 ≤ ∑ k ∈ Finset.range N, f k (m + N)) →
      (∀ {k l : ℕ}, N ≤ l → l < k → 0 < ((k : ℝ) - l) * (colC k * colP l - colP k * colC l)) →
      0 < ∑' k : ℕ, ∑' l : ℕ, f k l := fun N hbox hstrip hker ↦ by
    have hquad : ∀ m r : ℕ, 0 ≤ f (m + N) (r + N) := fun m r ↦ by
      rcases lt_trichotomy r m with hlt | rfl | hgt
      · exact mul_nonneg (mul_nonneg (hc_nonneg _) (hc_nonneg _)) (hker (by omega) (by omega)).le
      · dsimp only [f]; simp
      · rw [hf_symm]
        exact mul_nonneg (mul_nonneg (hc_nonneg _) (hc_nonneg _)) (hker (by omega) (by omega)).le
    exact tsum_dobinski_pos_of_quad f hs_row hs_outer hf_symm N hbox hstrip hquad
      (m₀ := Nat.card V + 1) (r₀ := Nat.card V)
      (mul_pos (mul_pos (hc_pos (by omega)) (hc_pos (by omega))) (hker (by omega) (by omega)))
  have htsum_pos : 0 < ∑' k : ℕ, ∑' l : ℕ, f k l := by
    by_cases hodd : Odd n
    · refine finish 2 ?_ ?_ fun {k l} hl hlk ↦ cycle_path_kernel_pos_of_odd hn hodd hl hlk
      · rw [Finset.sum_range_succ, Finset.sum_range_one,
          Finset.sum_eq_zero fun l _ ↦ hf_zero_l (by omega),
          Finset.sum_eq_zero fun l _ ↦ hf_zero_l (by omega)]; simp
      · intro m; rw [Finset.sum_range_succ, Finset.sum_range_one, hf_zero_l (by omega),
          hf_zero_l (by omega)]; simp
    · rw [Nat.not_odd_iff_even] at hodd
      rcases le_or_gt 6 n with hn6 | hn4
      · refine finish 5 ?_ ?_ fun {k l} hl hlk ↦
          cycle_path_kernel_pos_of_three_le (by omega) hodd (by omega) hlk
        · have hsum5 : ∀ g : ℕ → ℝ, g 0 = 0 → g 1 = 0 →
              ∑ i ∈ Finset.range 5, g i = g 2 + g 3 + g 4 := fun g h0 h1 ↦ by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1]
          rw [hsum5 _ (Finset.sum_eq_zero fun l _ ↦ hf_zero_l (by omega))
            (Finset.sum_eq_zero fun l _ ↦ hf_zero_l (by omega))]
          simp_rw [hsum5 _ (hf_zero_r (by omega)) (hf_zero_r (by omega))]
          have hdiag : f 2 2 = 0 ∧ f 3 3 = 0 ∧ f 4 4 = 0 := by dsimp only [f]; simp
          rw [hdiag.1, hdiag.2.1, hdiag.2.2, hf_symm 2 3, hf_symm 2 4, hf_symm 3 4]
          have hbox0 := cycle_path_even_ge_six_box_nonneg hn6 hodd c
            (by have := coloring_div_fact_two_le G 3 3 (Or.inr (by norm_num)) (by norm_num)
                  (by norm_num); dsimp only [c]; linarith)
            (by have := coloring_div_fact_two_le G 4 12 (Or.inr (by norm_num)) (by norm_num)
                  (by norm_num); dsimp only [c]; linarith)
            (hc_nonneg 3) (hc_nonneg 4)
          linarith
        · intro m; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
          rw [hf_zero_l (by omega), hf_zero_l (by omega), hf_symm 2 (m + 5), hf_symm 3 (m + 5),
            hf_symm 4 (m + 5)]
          have h23 := cycle_path_even_ge_six_strip_nonneg hn6 hodd (by omega : 5 ≤ m + 5) c
            (by have := coloring_div_fact_two_le G 3 3 (Or.inr (by norm_num)) (by norm_num)
                  (by norm_num); dsimp only [c]; linarith)
            (hc_nonneg (m + 5)) (hc_nonneg 3)
          have h4 : 0 ≤ f (m + 5) 4 := mul_nonneg (mul_nonneg (hc_nonneg _) (hc_nonneg _))
            (cycle_path_kernel_pos_of_three_le (by omega) hodd (by omega : 3 ≤ 4) (by omega)).le
          linarith
      · have hn_eq : n = 4 := by rcases hodd with ⟨r, rfl⟩; omega
        subst hn_eq; have hne : Nonempty V := hVn.elim id fun h ↦ absurd rfl h
        refine finish 7 (cycle_path_four_box_nonneg G) ?_ fun {k l} hl hlk ↦
          cycle_path_kernel_pos_of_three_le (by omega) hodd (by omega) hlk
        intro m; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        rw [hf_zero_l (by omega), hf_zero_l (by omega), hf_symm 2 (m + 7), hf_symm 3 (m + 7),
          hf_symm 4 (m + 7), hf_symm 5 (m + 7), hf_symm 6 (m + 7)]
        have h23 := cycle_path_four_strip_nonneg (m := m) c
          (by have := coloring_div_fact_two_le G 3 2 (Or.inl colorPartitionCount_zero_of_nonempty)
                (by norm_num) (by norm_num); dsimp only [c]; linarith)
          (hc_nonneg (m + 7)) (hc_nonneg 3)
        have htail_l : ∀ {l : ℕ}, 3 ≤ l → l ≤ 6 → 0 ≤ f (m + 7) l := fun hl hl6 ↦
          mul_nonneg (mul_nonneg (hc_nonneg _) (hc_nonneg _))
            (cycle_path_kernel_pos_of_three_le (by omega) hodd hl (by omega)).le
        linarith [htail_l (by omega) (by omega : 4 ≤ 6), htail_l (by omega) (by omega : 5 ≤ 6),
          htail_l (by omega) (by omega : 6 ≤ 6)]
  exact htsum_pos.trans_eq (tsum_congr fun k ↦ tsum_congr fun l ↦ (hf_cross k l).symm)

/-- Strict comparison between `G ⊕g pathGraph n` and `G ⊕g cycleGraph n` for `3 ≤ n` whenever
either `V` is nonempty or `n ≠ 4`:
$\mathcal{A}(G \oplus_g P_n) < \mathcal{A}(G \oplus_g C_n)$. -/
theorem avgColorCount_sum_pathGraph_lt_sum_cycleGraph {V : Type*} [Finite V]
    (G : SimpleGraph V) {n : ℕ} (hn : 3 ≤ n) (hVn : Nonempty V ∨ n ≠ 4) :
    (G ⊕g pathGraph n).avgColorCount < (G ⊕g cycleGraph n).avgColorCount := by
  have htsum_pos := cycle_path_dobinski_pos G hn hVn
  have hcross := tsum_dobinski_cross (G ⊕g cycleGraph n) (G ⊕g pathGraph n)
  have hexp : 0 < 2 * Real.exp 1 ^ 2 := by positivity
  rw [avgColorCount_lt_avgColorCount_iff]
  exact_mod_cast (by nlinarith :
    ((G ⊕g pathGraph n).graphicalTwoBell : ℝ) * (G ⊕g cycleGraph n).graphicalBell <
      ((G ⊕g cycleGraph n).graphicalTwoBell : ℝ) * (G ⊕g pathGraph n).graphicalBell)

/-- Unconditional weak comparison between `G ⊕g pathGraph n` and `G ⊕g cycleGraph n` for `3 ≤ n`:
$\mathcal{A}(G \oplus_g P_n) \le \mathcal{A}(G \oplus_g C_n)$. -/
theorem avgColorCount_sum_pathGraph_le_sum_cycleGraph {V : Type*} [Finite V]
    (G : SimpleGraph V) {n : ℕ} (hn : 3 ≤ n) :
    (G ⊕g pathGraph n).avgColorCount ≤ (G ⊕g cycleGraph n).avgColorCount := by
  by_cases hVn : Nonempty V ∨ n ≠ 4
  · exact (avgColorCount_sum_pathGraph_lt_sum_cycleGraph G hn hVn).le
  · rw [not_or, not_nonempty_iff, not_ne_iff] at hVn; rcases hVn with ⟨_, rfl⟩
    rw [(isoEmptyLeftSum G (pathGraph 4)).avgColorCount_eq,
      (isoEmptyLeftSum G (cycleGraph 4)).avgColorCount_eq,
      avgColorCount_pathGraph_four, avgColorCount_cycleGraph_four]

end PathVsCycle

section Corollaries

/-- Strict comparison between tail-triangle graphs and longer cycle graphs with isolated vertices:
for `3 ≤ i < n` and `5 ≤ n`,
$\mathcal{A}(Q_i \oplus_g p K_1) < \mathcal{A}(C_n \oplus_g p K_1)$. -/
theorem avgColorCount_tailTriangleGraph_sum_bot_lt_cycleGraph_sum_bot {W : Type*} [Finite W]
    {i n : ℕ} (hi : 3 ≤ i) (hin : i < n) (hn : 5 ≤ n) :
    (tailTriangleGraph i ⊕g (⊥ : SimpleGraph W)).avgColorCount <
      (cycleGraph n ⊕g (⊥ : SimpleGraph W)).avgColorCount := by
  have h1 := avgColorCount_tailTriangleGraph_sum_bot_le (W := W) hi (by omega : i ≤ n - 1)
  have h2 := avgColorCount_tailTriangleGraph_sum_bot_lt_pathGraph_sum_bot (W := W) hn
  have h3 : (pathGraph n ⊕g (⊥ : SimpleGraph W)).avgColorCount <
      (cycleGraph n ⊕g (⊥ : SimpleGraph W)).avgColorCount := by
    rw [(Iso.sumComm : (pathGraph n ⊕g (⊥ : SimpleGraph W)) ≃g _).avgColorCount_eq,
      (Iso.sumComm : (cycleGraph n ⊕g (⊥ : SimpleGraph W)) ≃g _).avgColorCount_eq]
    exact avgColorCount_sum_pathGraph_lt_sum_cycleGraph (⊥ : SimpleGraph W)
      (by omega : 3 ≤ n) (Or.inr (by omega))
  exact lt_of_le_of_lt h1 (h2.trans h3)

/-- Odd-cycle minimum at $C_3 \oplus_g (n - 3) K_1$: for `5 ≤ x`, `Odd x`, and `x ≤ n`,
$\mathcal{A}(C_3 \oplus_g (n - 3) K_1) < \mathcal{A}(C_x \oplus_g (n - x) K_1)$. -/
theorem avgColorCount_cycleGraph_three_sum_bot_lt_of_odd {n x : ℕ}
    (hx5 : 5 ≤ x) (hxodd : Odd x) (hxn : x ≤ n) :
    (cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin (n - 3)))).avgColorCount <
      (cycleGraph x ⊕g (⊥ : SimpleGraph (Fin (n - x)))).avgColorCount :=
  avgColorCount_lt_of_eq_add_sum (𝕜 := ℚ)
    (F := fun i ↦ tailTriangleGraph (i + 4) ⊕g (⊥ : SimpleGraph (Fin (n - x))))
    (s := Finset.range (x - 4)) (α := fun i ↦ (tailTriangleDiffCoeff x i : ℚ))
    (fun i hi ↦ Nat.cast_pos.2 (by
      have := one_le_tailTriangleDiffCoeff hx5 hxodd (Finset.mem_range.1 hi); omega))
    ⟨0, Finset.mem_range.2 (by omega)⟩
    (by exact_mod_cast
      (graphicalBell_cycleGraph_three_sum_bot_eq_add_sum_tailTriangleGraph hx5 hxodd hxn))
    (by exact_mod_cast
      (graphicalTwoBell_cycleGraph_three_sum_bot_eq_add_sum_tailTriangleGraph hx5 hxodd hxn))
    fun i hi ↦ by
      have hi' : i < x - 4 := Finset.mem_range.1 hi
      exact avgColorCount_tailTriangleGraph_sum_bot_lt_cycleGraph_sum_bot
        (by omega : 3 ≤ i + 4) (by omega : i + 4 < x) hx5

end Corollaries

end SimpleGraph
