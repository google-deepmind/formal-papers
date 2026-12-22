/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.SubdividedBipartiteExt

import PaperLib.Combinatorics.SpectralGraph.Nosal
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.IntermediateValue

/-!
# Zhai–Shu and Lin–Ning–Wu Spectral Extremal Theorems for Triangle-Free Non-Bipartite Graphs

This module defines the Zhai–Shu cubic `Z_m(X) = X^3 - X^2 - (m - 2) X + (m - 3)`
(`SimpleGraph.zhaiShuPoly m`) and its largest real root `β(m)` (`SimpleGraph.zhaiShuBeta m`),
and proves under standard Lean axioms:
1. `(subdividedCompleteBipartite 2 b).adjSpectralRadius = zhaiShuBeta (2 * b + 1)` for `b ≥ 2`.
2. **Zhai–Shu theorem (2022)**: every finite triangle-free non-bipartite `G` has `5 ≤ |E(G)|` and
   `G.adjSpectralRadius ≤ zhaiShuBeta |E(G)|`, with equality (for positive degrees) iff `|E(G)|`
   is odd and `G ≃g subdividedCompleteBipartite 2 ((|E(G)| - 1) / 2)`.
3. **Lin–Ning–Wu theorem (2021)**: `G.adjSpectralRadius ≤ √(|E(G)| - 1)`, with equality (for
   positive degrees) iff `|E(G)| = 5` and `G ≃g cycleGraph 5`.
4. **Benchmarks and sharpness** on `cycleGraph 5`, `subdividedCompleteBipartite 2 3`, and $K_{2,3}$.

## Main declarations

- `SimpleGraph.zhaiShuPoly`, `SimpleGraph.zhaiShuBeta`,
  `SimpleGraph.adjSpectralRadius_subdividedCompleteBipartite_two_eq_zhaiShuBeta`.
- `SimpleGraph.CliqueFree.five_le_card_edgeFinset_of_not_isBipartite`,
  `SimpleGraph.CliqueFree.adjSpectralRadius_le_zhaiShuBeta`,
  `SimpleGraph.CliqueFree.adjSpectralRadius_eq_zhaiShuBeta_iff`,
  `SimpleGraph.CliqueFree.adjSpectralRadius_le_sqrt_card_edgeFinset_sub_one`,
  `SimpleGraph.CliqueFree.adjSpectralRadius_eq_sqrt_card_edgeFinset_sub_one_iff`.
- `SimpleGraph.adjSpectralRadius_cycleGraph_five`,
  `SimpleGraph.adjSpectralRadius_subdividedCompleteBipartite_two_three_lt_sqrt`,
  `SimpleGraph.zhaiShuBeta_lt_adjSpectralRadius_completeBipartiteGraph_two_three`.

## References

* Yongtao Li, Lihua Feng, Yuejian Peng, *A Spectral Extremal Problem on Non-Bipartite
  Triangle-Free Graphs*, arXiv:2304.00716 (2023) (source licensed under CC BY 4.0).
-/

public section
open scoped Matrix Polynomial

namespace SimpleGraph

/-! ### 1. Zhai–Shu Cubic Polynomial and Largest Real Root -/

/-- The Zhai–Shu monic cubic polynomial `Z_m(X) = X^3 - X^2 - (m - 2) X + (m - 3)` over `ℝ`. -/
noncomputable def zhaiShuPoly (m : ℕ) : ℝ[X] :=
  Polynomial.X ^ 3 - Polynomial.X ^ 2 -
    Polynomial.C ((m : ℝ) - 2) * Polynomial.X + Polynomial.C ((m : ℝ) - 3)

/-- Explicit polynomial expansion of `SimpleGraph.zhaiShuPoly`. -/
theorem zhaiShuPoly_def (m : ℕ) :
    zhaiShuPoly m = Polynomial.X ^ 3 - Polynomial.X ^ 2 -
      Polynomial.C ((m : ℝ) - 2) * Polynomial.X + Polynomial.C ((m : ℝ) - 3) := by rfl

/-- Evaluation formula for `SimpleGraph.zhaiShuPoly`. -/
@[simp, grind =]
theorem eval_zhaiShuPoly (m : ℕ) (x : ℝ) :
    (zhaiShuPoly m).eval x = x ^ 3 - x ^ 2 - ((m : ℝ) - 2) * x + ((m : ℝ) - 3) := by
  simp [zhaiShuPoly]

/-- The largest real root `β(m)` of `zhaiShuPoly m`, defined as the supremum of its real zeros. -/
noncomputable def zhaiShuBeta (m : ℕ) : ℝ := sSup {x : ℝ | (zhaiShuPoly m).eval x = 0}

/-- Definitional unfolding of `SimpleGraph.zhaiShuBeta` as a supremum of real roots. -/
theorem zhaiShuBeta_def (m : ℕ) : zhaiShuBeta m = sSup {x : ℝ | (zhaiShuPoly m).eval x = 0} := by
  rfl

/-- At `x = √(m - 2)` for `m ≥ 2`, the Zhai–Shu cubic evaluates identically to `-1`. -/
theorem eval_zhaiShuPoly_sqrt_sub_two {m : ℕ} (hm : 2 ≤ m) :
    (zhaiShuPoly m).eval (Real.sqrt ((m : ℝ) - 2)) = -1 := by
  have hm' : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  have hs : Real.sqrt ((m : ℝ) - 2) ^ 2 = (m : ℝ) - 2 := Real.sq_sqrt (by linarith)
  rw [eval_zhaiShuPoly]; linear_combination (Real.sqrt ((m : ℝ) - 2) - 1) * hs

/-- At `x = m` for `m ≥ 3`, the Zhai–Shu cubic is strictly positive. -/
theorem eval_zhaiShuPoly_natCast_pos {m : ℕ} (hm : 3 ≤ m) : 0 < (zhaiShuPoly m).eval (m : ℝ) := by
  have hm' : (3 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm; rw [eval_zhaiShuPoly]; nlinarith

/-- For `m ≥ 3`, `x ↦ (zhaiShuPoly m).eval x` is strictly increasing on `[√(m - 2), ∞)`. -/
theorem strictMonoOn_eval_zhaiShuPoly {m : ℕ} (hm : 3 ≤ m) :
    StrictMonoOn (fun x : ℝ ↦ (zhaiShuPoly m).eval x) (Set.Ici (Real.sqrt ((m : ℝ) - 2))) := by
  intro x hx y hy hxy
  change Real.sqrt ((m : ℝ) - 2) ≤ x at hx; change Real.sqrt ((m : ℝ) - 2) ≤ y at hy
  have hm' : (3 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  have hs1 : (1 : ℝ) ≤ Real.sqrt ((m : ℝ) - 2) := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by linarith)
  have hx2 : (m : ℝ) - 2 ≤ x ^ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ (m : ℝ) - 2 by linarith),
      Real.sqrt_nonneg ((m : ℝ) - 2)]
  have hdiff : (zhaiShuPoly m).eval y - (zhaiShuPoly m).eval x =
      (y - x) * ((x ^ 2 - ((m : ℝ) - 2)) + (y + x) * (y - 1)) := by
    simp only [eval_zhaiShuPoly]; ring
  linarith [mul_pos (show 0 < y - x by linarith)
    (show 0 < (x ^ 2 - ((m : ℝ) - 2)) + (y + x) * (y - 1) by nlinarith)]

private lemma isGreatest_zhaiShuBeta {m : ℕ} (hm : 3 ≤ m) :
    IsGreatest {x : ℝ | (zhaiShuPoly m).eval x = 0} (zhaiShuBeta m) ∧
      Real.sqrt ((m : ℝ) - 2) < zhaiShuBeta m := by
  set s : ℝ := Real.sqrt ((m : ℝ) - 2); have hm' : (3 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  have hsm : s ≤ (m : ℝ) := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hcont : ContinuousOn (fun x : ℝ ↦ (zhaiShuPoly m).eval x) (Set.Icc s (m : ℝ)) := by
    have hc : Continuous (fun x : ℝ ↦ x ^ 3 - x ^ 2 - ((m : ℝ) - 2) * x + ((m : ℝ) - 3)) := by
      fun_prop
    simpa [eval_zhaiShuPoly] using hc.continuousOn
  have h0 : (0 : ℝ) ∈ Set.Icc ((zhaiShuPoly m).eval s) ((zhaiShuPoly m).eval (m : ℝ)) :=
    ⟨by rw [eval_zhaiShuPoly_sqrt_sub_two (by omega)]; norm_num,
      (eval_zhaiShuPoly_natCast_pos hm).le⟩
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hsm hcont h0
  have hg : IsGreatest {x : ℝ | (zhaiShuPoly m).eval x = 0} r := ⟨hr_eq, fun x hx ↦ by
    by_contra! hlt
    have hstrict := strictMonoOn_eval_zhaiShuPoly hm hr_mem.1 (hr_mem.1.trans hlt.le) hlt
    dsimp at hr_eq hx; linarith⟩
  rw [zhaiShuBeta_def, hg.csSup_eq]; refine ⟨hg, hr_mem.1.lt_of_ne fun h_eq ↦ ?_⟩
  change Real.sqrt ((m : ℝ) - 2) = r at h_eq
  have h1 := eval_zhaiShuPoly_sqrt_sub_two (m := m) (by omega)
  have h2 : (zhaiShuPoly m).eval r = 0 := hg.1; rw [h_eq, h2] at h1; norm_num at h1

/-- For `m ≥ 3`, `zhaiShuBeta m` is a real root of `zhaiShuPoly m`. -/
theorem eval_zhaiShuPoly_zhaiShuBeta {m : ℕ} (hm : 3 ≤ m) :
    (zhaiShuPoly m).eval (zhaiShuBeta m) = 0 := (isGreatest_zhaiShuBeta hm).1.1

/-- For `m ≥ 3`, every real root of `zhaiShuPoly m` is at most `zhaiShuBeta m`. -/
theorem le_zhaiShuBeta_of_eval_zhaiShuPoly_eq_zero {m : ℕ} (hm : 3 ≤ m) {x : ℝ}
    (hx : (zhaiShuPoly m).eval x = 0) : x ≤ zhaiShuBeta m := (isGreatest_zhaiShuBeta hm).1.2 hx

/-- For `m ≥ 3`, `√(m - 2) < zhaiShuBeta m`. -/
theorem sqrt_sub_two_lt_zhaiShuBeta {m : ℕ} (hm : 3 ≤ m) :
    Real.sqrt ((m : ℝ) - 2) < zhaiShuBeta m := (isGreatest_zhaiShuBeta hm).2

/-- For `m ≥ 3` and `x ≥ √(m - 2)`, `zhaiShuBeta m < x` iff `0 < (zhaiShuPoly m).eval x`. -/
theorem zhaiShuBeta_lt_iff_eval_pos {m : ℕ} (hm : 3 ≤ m) {x : ℝ}
    (hx : Real.sqrt ((m : ℝ) - 2) ≤ x) : zhaiShuBeta m < x ↔ 0 < (zhaiShuPoly m).eval x := by
  rw [← eval_zhaiShuPoly_zhaiShuBeta hm]
  exact ((strictMonoOn_eval_zhaiShuPoly hm).lt_iff_lt (sqrt_sub_two_lt_zhaiShuBeta hm).le hx).symm

/-- For `m ≥ 3` and `x ≥ √(m - 2)`, `x < zhaiShuBeta m` iff `(zhaiShuPoly m).eval x < 0`. -/
theorem lt_zhaiShuBeta_iff_eval_neg {m : ℕ} (hm : 3 ≤ m) {x : ℝ}
    (hx : Real.sqrt ((m : ℝ) - 2) ≤ x) : x < zhaiShuBeta m ↔ (zhaiShuPoly m).eval x < 0 := by
  rw [← eval_zhaiShuPoly_zhaiShuBeta hm]
  exact ((strictMonoOn_eval_zhaiShuPoly hm).lt_iff_lt hx (sqrt_sub_two_lt_zhaiShuBeta hm).le).symm

/-- For `m ≥ 3`, any `x : ℝ` with `(zhaiShuPoly m).eval x ≤ 0` satisfies `x ≤ zhaiShuBeta m`. -/
theorem le_zhaiShuBeta_of_eval_zhaiShuPoly_nonpos {m : ℕ} (hm : 3 ≤ m) {x : ℝ}
    (hx : (zhaiShuPoly m).eval x ≤ 0) : x ≤ zhaiShuBeta m := by
  by_cases hxs : Real.sqrt ((m : ℝ) - 2) ≤ x
  · by_contra! hgt; exact hx.not_gt ((zhaiShuBeta_lt_iff_eval_pos hm hxs).mp hgt)
  · exact (lt_of_not_ge hxs).le.trans (sqrt_sub_two_lt_zhaiShuBeta hm).le

/-- At `m = 5`, `zhaiShuPoly 5 = (X - 2) (X^2 + X - 1)` has largest real root `2`. -/
theorem zhaiShuBeta_five : zhaiShuBeta 5 = 2 := by
  have hs : Real.sqrt (((5 : ℕ) : ℝ) - 2) ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  have heval : (zhaiShuPoly 5).eval 2 = 0 := by rw [eval_zhaiShuPoly]; norm_num
  refine le_antisymm ?_ (le_zhaiShuBeta_of_eval_zhaiShuPoly_eq_zero (by omega) heval)
  by_contra! hgt; linarith [(lt_zhaiShuBeta_iff_eval_neg (m := 5) (by omega) hs).mp hgt]

/-- `zhaiShuBeta` is strictly increasing on `{m : ℕ | 3 ≤ m}`. -/
theorem zhaiShuBeta_strictMonoOn : StrictMonoOn zhaiShuBeta (Set.Ici 3) := by
  intro m₁ hm₁ m₂ hm₂ hlt; change 3 ≤ m₁ at hm₁; change 3 ≤ m₂ at hm₂; set β₁ := zhaiShuBeta m₁
  by_cases hβs : Real.sqrt ((m₂ : ℝ) - 2) ≤ β₁
  · rw [lt_zhaiShuBeta_iff_eval_neg hm₂ hβs]
    have hm1' : (3 : ℝ) ≤ m₁ := Nat.ofNat_le_cast.mpr hm₁
    have hm12 : (m₁ : ℝ) < m₂ := Nat.cast_lt.mpr hlt
    have hβ₁_gt_one : 1 < β₁ := lt_of_le_of_lt
      (Real.sqrt_one ▸ Real.sqrt_le_sqrt (by linarith)) (sqrt_sub_two_lt_zhaiShuBeta hm₁)
    have hdiff : (zhaiShuPoly m₂).eval β₁ =
        (zhaiShuPoly m₁).eval β₁ - ((m₂ : ℝ) - (m₁ : ℝ)) * (β₁ - 1) := by
      simp only [eval_zhaiShuPoly]; ring
    nlinarith [eval_zhaiShuPoly_zhaiShuBeta hm₁]
  · exact (lt_of_not_ge hβs).trans (sqrt_sub_two_lt_zhaiShuBeta hm₂)

/-- Radical upper bound for `m ≥ 6`: `zhaiShuBeta m < √(m - 1)`. -/
theorem zhaiShuBeta_lt_sqrt_sub_one {m : ℕ} (hm : 6 ≤ m) :
    zhaiShuBeta m < Real.sqrt ((m : ℝ) - 1) := by
  have hm' : (6 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm; set s := Real.sqrt ((m : ℝ) - 1)
  rw [zhaiShuBeta_lt_iff_eval_pos (by omega) (Real.sqrt_le_sqrt (by linarith)), eval_zhaiShuPoly]
  have hs2 : s ^ 2 = (m : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hs_gt2 : 2 < s := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  have hid : s ^ 3 - s ^ 2 - ((m : ℝ) - 2) * s + ((m : ℝ) - 3) = s - 2 := by
    linear_combination (s - 1) * hs2
  linarith

/-- Strengthened radical upper bound for `m ≥ 62`: `zhaiShuBeta m < √(m - 37 / 20)`. -/
theorem zhaiShuBeta_lt_sqrt_sub_one_point_eight_five {m : ℕ} (hm : 62 ≤ m) :
    zhaiShuBeta m < Real.sqrt ((m : ℝ) - 37 / 20) := by
  have hm' : (62 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm; set s := Real.sqrt ((m : ℝ) - 37 / 20)
  rw [zhaiShuBeta_lt_iff_eval_pos (by omega) (Real.sqrt_le_sqrt (by linarith)), eval_zhaiShuPoly]
  have hs2 : s ^ 2 = (m : ℝ) - 37 / 20 := Real.sq_sqrt (by linarith)
  have hs_bound : 23 / 3 < s := (Real.lt_sqrt (by positivity)).mpr (by linarith)
  have hid : s ^ 3 - s ^ 2 - ((m : ℝ) - 2) * s + ((m : ℝ) - 3) = (3 / 20) * s - 23 / 20 := by
    linear_combination (s - 1) * hs2
  linarith

/-- For `b ≥ 2`, `(subdividedCompleteBipartite 2 b).adjSpectralRadius = zhaiShuBeta (2 * b + 1)`. -/
theorem adjSpectralRadius_subdividedCompleteBipartite_two_eq_zhaiShuBeta {b : ℕ} (hb : 2 ≤ b) :
    (subdividedCompleteBipartite 2 b).adjSpectralRadius = zhaiShuBeta (2 * b + 1) := by
  set ρ := (subdividedCompleteBipartite 2 b).adjSpectralRadius
  have h0 := eval_subdividedBipartitePoly_adjSpectralRadius (le_refl 2) hb
  have hfac : (subdividedBipartitePoly 2 b).eval ρ =
      (ρ ^ 2 + ρ - 1) * (zhaiShuPoly (2 * b + 1)).eval ρ := by
    rw [subdividedBipartitePoly_two_left, Polynomial.eval_mul, eval_zhaiShuPoly]; push_cast
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C]; ring
  have hρ2 : 2 ≤ ρ := two_le_adjSpectralRadius_subdividedCompleteBipartite (le_refl 2) hb
  have hz : (zhaiShuPoly (2 * b + 1)).eval ρ = 0 :=
    (mul_eq_zero.mp (hfac ▸ h0)).resolve_left (by nlinarith)
  have hm3 : 3 ≤ 2 * b + 1 := by omega
  have hρ_ge : Real.sqrt (((2 * b + 1 : ℕ) : ℝ) - 2) ≤ ρ := by
    have hlt : Real.sqrt (2 * (b : ℝ) - 1) < ρ :=
      sqrt_sub_one_lt_adjSpectralRadius_subdividedCompleteBipartite_two hb
    exact (by rwa [show ((2 * b + 1 : ℕ) : ℝ) - 2 = 2 * (b : ℝ) - 1 by push_cast; ring] :
      Real.sqrt (((2 * b + 1 : ℕ) : ℝ) - 2) < ρ).le
  refine le_antisymm (le_zhaiShuBeta_of_eval_zhaiShuPoly_eq_zero hm3 hz) ?_
  by_contra! hlt; linarith [(lt_zhaiShuBeta_iff_eval_neg hm3 hρ_ge).mp hlt]

/-! ### 2. Combinatorial Helpers and $SK_{2, b}$ Isomorphism Criterion -/

private lemma not_adj_of_cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (hcf : G.CliqueFree 3) {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) : ¬ G.Adj v w := by
  classical
  exact fun hvw ↦ hcf {u, v, w} ⟨by simp [huv, huw, hvw], by
    rw [Finset.card_insert_of_notMem (by simp [huv.ne, huw.ne]),
      Finset.card_insert_of_notMem (by simp [hvw.ne]), Finset.card_singleton]⟩

private lemma isBipartite_of_indep_compl {V : Type*} {G : SimpleGraph V} (S : Set V)
    (h1 : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) (h2 : ∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v) :
    G.IsBipartite := by
  classical
  refine ⟨Coloring.mk (fun z ↦ if z ∈ S then (1 : Fin 2) else 0) fun {y z} hadj h_eq ↦ ?_⟩
  by_cases hy : y ∈ S <;> by_cases hz : z ∈ S <;> simp only [hy, hz, ↓reduceIte] at h_eq
  exacts [h1 y hy z hz hadj, absurd h_eq (by decide), absurd h_eq (by decide), h2 y hy z hz hadj]

private lemma eq_singleton_of_card_eq_one {α : Type*} {s : Finset α} {a : α}
    (hc : s.card = 1) (ha : a ∈ s) : s = {a} := by
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hc; rw [hb] at ha ⊢; rw [Finset.mem_singleton.mp ha]

private lemma sum_inter_eq_sum_ite {α β : Type*} [AddCommMonoid β] [DecidableEq α]
    (s t : Finset α) (f : α → β) : ∑ x ∈ s ∩ t, f x = ∑ x ∈ t, if x ∈ s then f x else 0 := by
  rw [show s ∩ t = t.filter (· ∈ s) by ext; simp [and_comm], Finset.sum_filter]

private lemma eq_of_subset_of_sum_eq {α : Type*} {s t : Finset α} {f : α → ℝ}
    (hst : s ⊆ t) (hf : ∀ a ∈ t, 0 < f a) (hsum : ∑ a ∈ s, f a = ∑ a ∈ t, f a) : s = t := by
  classical
  apply Finset.eq_of_subset_of_card_le hst; by_contra! hlt
  obtain ⟨a, hat, has⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  linarith [Finset.sum_lt_sum_of_subset hst hat has (hf a hat) fun z hz _ ↦ (hf z hz).le]

private lemma iso_subdividedCompleteBipartite_two_of_le_edges {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u₀ u₁ s v₀ : V} {R : Finset V} (hv₀ : v₀ ∈ R)
    (hcard_V : Fintype.card V = R.card + 3) (hcard_E : G.edgeFinset.card ≤ 2 * R.card + 1)
    (hpart : ∀ x : V, x = u₀ ∨ x = u₁ ∨ x ∈ R ∨ x = s)
    (hadj_u₀R : ∀ r ∈ R, r ≠ v₀ → G.Adj u₀ r) (hadj_u₁R : ∀ r ∈ R, G.Adj u₁ r)
    (hadj_su₀ : G.Adj s u₀) (hadj_sv₀ : G.Adj s v₀) :
    Nonempty (G ≃g subdividedCompleteBipartite 2 R.card) := by
  classical
  have hb1 : 1 ≤ R.card := Finset.card_pos.mpr ⟨v₀, hv₀⟩; let z₀ : Fin R.card := ⟨0, hb1⟩
  let eR : Fin R.card ≃ R := (Equiv.swap z₀ (R.equivFin ⟨v₀, hv₀⟩)).trans R.equivFin.symm
  have heR_zero : (eR z₀ : V) = v₀ := by simp [eR, z₀]
  have heR_eq_v₀ : ∀ j : Fin R.card, (eR j : V) = v₀ ↔ j.val = 0 := fun j ↦
    ⟨fun hj ↦ congrArg Fin.val (eR.injective (Subtype.ext (hj.trans heR_zero.symm))),
      fun hj ↦ by have hj' : j = z₀ := Fin.ext hj; rw [hj', heR_zero]⟩
  let f : SubdividedBipartiteVert 2 R.card → V
    | .inl i => if i.val = 0 then u₀ else u₁
    | .inr (.inl j) => (eR j : V)
    | .inr (.inr _) => s
  have hf_surj : Function.Surjective f := fun x ↦ by
    rcases hpart x with rfl | rfl | hxR | rfl
    exacts [⟨.inl 0, rfl⟩, ⟨.inl 1, rfl⟩,
      ⟨.inr (.inl (eR.symm ⟨x, hxR⟩)), by simp [f]⟩, ⟨.inr (.inr ()), rfl⟩]
  let e : SubdividedBipartiteVert 2 R.card ≃ V := Equiv.ofBijective f
    ((Fintype.bijective_iff_surjective_and_card f).mpr
      ⟨hf_surj, by rw [card_subdividedBipartiteVert, hcard_V]; omega⟩)
  let H := subdividedCompleteBipartite 2 R.card
  have hf_hom : ∀ {x y}, H.Adj x y → G.Adj (e x) (e y) := fun {x y} hadj ↦ by
    change G.Adj (f x) (f y); rcases x with i | (j | u) <;> rcases y with i' | (j' | u')
    · simp only [H, subdividedCompleteBipartite_adj_inl_inl] at hadj
    · simp only [H, subdividedCompleteBipartite_adj_inl_inr_inl] at hadj
      by_cases hi : i.val = 0 <;> simp only [f, hi, ↓reduceIte]
      exacts [hadj_u₀R _ (eR j').property fun hv ↦ hadj ⟨hi, (heR_eq_v₀ j').mp hv⟩,
        hadj_u₁R _ (eR j').property]
    · simp only [H, subdividedCompleteBipartite_adj_inl_inr_inr] at hadj
      simp only [f, hadj, ↓reduceIte]; exact hadj_su₀.symm
    · simp only [H, subdividedCompleteBipartite_adj_inr_inl_inl] at hadj
      by_cases hi' : i'.val = 0 <;> simp only [f, hi', ↓reduceIte]
      exacts [(hadj_u₀R _ (eR j).property fun hv ↦ hadj ⟨hi', (heR_eq_v₀ j).mp hv⟩).symm,
        (hadj_u₁R _ (eR j).property).symm]
    · simp only [H, subdividedCompleteBipartite_adj_inr_inl_inr_inl] at hadj
    · simp only [H, subdividedCompleteBipartite_adj_inr_inl_inr_inr] at hadj
      simp only [f, (heR_eq_v₀ j).mpr hadj]; exact hadj_sv₀.symm
    · simp only [H, subdividedCompleteBipartite_adj_inr_inr_inl] at hadj
      simp only [f, hadj, ↓reduceIte]; exact hadj_su₀
    · simp only [H, subdividedCompleteBipartite_adj_inr_inr_inr_inl] at hadj
      simp only [f, (heR_eq_v₀ j').mpr hadj]; exact hadj_sv₀
    · exact (H.loopless.irrefl _ (Subsingleton.elim u u' ▸ hadj)).elim
  let φ : Sym2 (SubdividedBipartiteVert 2 R.card) ↪ Sym2 V :=
    ⟨Sym2.map e, Sym2.map.injective e.injective⟩
  have hsub : H.edgeFinset.map φ ⊆ G.edgeFinset := fun z hz ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hz
    induction p using Sym2.ind with | _ x y =>
      exact mem_edgeFinset.mpr (hf_hom (mem_edgeFinset.mp hp))
  have hH_edges : H.edgeFinset.card = 2 * R.card + 1 := by
    convert subdividedCompleteBipartite_card_edgeFinset (a := 2) (b := R.card) (by omega) hb1
  have heq_edges : H.edgeFinset.map φ = G.edgeFinset :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_map, hH_edges]; exact hcard_E)
  refine ⟨SimpleGraph.Iso.symm ⟨e, fun {x y} ↦ ?_⟩⟩
  rw [← G.mem_edgeSet, ← G.mem_edgeFinset, ← heq_edges, ← H.mem_edgeSet, ← H.mem_edgeFinset,
    show (s(e x, e y) : Sym2 V) = φ s(x, y) by simp [φ]]
  exact Finset.mem_map' φ

/-- Every finite triangle-free non-bipartite simple graph has at least `5` edges. -/
theorem CliqueFree.five_le_card_edgeFinset_of_not_isBipartite {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hnb : ¬ G.IsBipartite) :
    5 ≤ G.edgeFinset.card := by
  classical
  have h5e : (5 : ℕ∞) ≤ G.eoddGirth := cliqueFree_three_iff_five_le_eoddGirth.mp hcf
  rw [← natCast_oddGirth_eq_eoddGirth hnb] at h5e; have h5 : 5 ≤ G.oddGirth := Nat.cast_le.mp h5e
  obtain ⟨_, c, hc_cyc, _, hc_len⟩ := exists_oddGirth_eq_length hnb
  have hsub : c.edges.toFinset ⊆ G.edgeFinset := fun e he ↦
    mem_edgeFinset.mpr (c.edges_subset_edgeSet (List.mem_toFinset.mp he))
  have hcard : c.edges.toFinset.card = c.length := by
    rw [List.toFinset_card_of_nodup hc_cyc.edges_nodup, c.length_edges]
  exact h5.trans ((hc_len.trans hcard.symm).trans_le (Finset.card_le_card hsub))

/-! ### 3. Connected Perron-Vector Proof of the Zhai–Shu Theorem -/

private lemma eq_case_of_two_le_degA {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    {u₀ w₁ w₂ : V} {A B B' : Finset V} {x : V → ℝ}
    (hA : A = G.neighborFinset u₀) (hB : B = (Finset.univ.erase u₀) \ A)
    (hcard_V : Fintype.card V = A.card + B'.card + 3)
    (hB_decomp : B = insert w₂ (insert w₁ B')) (hw₂_not_B' : w₂ ∉ B')
    (hN_a_eq : ∀ a ∈ A, G.neighborFinset a = insert u₀ (G.neighborFinset a ∩ B))
    (hN_b_eq : ∀ b ∈ B, G.neighborFinset b = (G.neighborFinset b ∩ A) ∪ (G.neighborFinset b ∩ B))
    (hρ_eq : G.adjSpectralRadius = zhaiShuBeta G.edgeFinset.card) (hx_u₀ : x u₀ = 1)
    (heig : ∀ u, ∑ v ∈ G.neighborFinset u, x v = G.adjSpectralRadius * x u)
    (hw₁B : w₁ ∈ B) (hw₂B : w₂ ∈ B) (hw_adj : G.Adj w₁ w₂) (hNB_w₂ : G.neighborFinset w₂ ∩ B = {w₁})
    (hdA₁ : 2 ≤ (G.neighborFinset w₁ ∩ A).card) (hdA₂_pos : 1 ≤ (G.neighborFinset w₂ ∩ A).card)
    (hNA_union : (G.neighborFinset w₁ ∩ A) ∪ (G.neighborFinset w₂ ∩ A) = A)
    (hslack_w₁ : (((G.neighborFinset w₁ ∩ A).card : ℝ) - 1) * (1 - x w₁) = 0)
    (hslack_w₂ : (((G.neighborFinset w₂ ∩ A).card : ℝ) - 1) * (1 - x w₂) = 0)
    (hδ : (G.adjSpectralRadius - 1) * (x w₁ + x w₂) = G.adjSpectralRadius)
    (hB'_all : ∀ b ∈ B', x b = 1 ∧ G.neighborFinset b ∩ A = A)
    (hm_eq : G.edgeFinset.card = B'.card * A.card + 2 * A.card + 1) :
    Odd G.edgeFinset.card ∧
      Nonempty (G ≃g subdividedCompleteBipartite 2 ((G.edgeFinset.card - 1) / 2)) := by
  set NA₁ := G.neighborFinset w₁ ∩ A; set NA₂ := G.neighborFinset w₂ ∩ A
  let ρ := G.adjSpectralRadius
  have mem_B : ∀ {z}, z ≠ u₀ → z ∉ A → z ∈ B := fun h1 h2 ↦
    hB ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩, h2⟩
  have of_mem_B : ∀ {z}, z ∈ B → z ≠ u₀ ∧ z ∉ A := fun hz ↦
    ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp (hB ▸ hz)).1).1, (Finset.mem_sdiff.mp (hB ▸ hz)).2⟩
  have hdisj_NA : Disjoint NA₁ NA₂ := Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦
    not_adj_of_cliqueFree_three hcf ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp ha₁).1).symm
      ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp ha₂).1).symm hw_adj
  have hA_card : A.card = NA₁.card + NA₂.card := by
    rw [← hNA_union, Finset.card_union_of_disjoint hdisj_NA]
  have hρ_gt2 : 2 < ρ := by
    change 2 < G.adjSpectralRadius; rw [hρ_eq, ← zhaiShuBeta_five]
    exact zhaiShuBeta_strictMonoOn (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega))
      (by omega)
  have hxw₁ : x w₁ = 1 := by
    have := Nat.ofNat_le_cast (α := ℝ).mpr hdA₁
    rcases mul_eq_zero.mp hslack_w₁ with hc | hc <;> linarith
  have hxw₂_mul : (ρ - 1) * x w₂ = 1 := by rw [hxw₁] at hδ; linarith
  have hxw₂_lt1 : x w₂ < 1 := sub_pos.mp (pos_of_mul_pos_right
    (show 0 < (ρ - 1) * (1 - x w₂) by linarith) (by linarith : (0 : ℝ) ≤ ρ - 1))
  have hdA_w₂ : NA₂.card = 1 := by
    rcases mul_eq_zero.mp hslack_w₂ with hc | hc
    exacts [by exact_mod_cast (show (NA₂.card : ℝ) = 1 by linarith), by linarith]
  obtain ⟨a₀, ha₀_eq⟩ := Finset.card_eq_one.mp hdA_w₂
  have ha₀_mem : a₀ ∈ NA₂ := by rw [ha₀_eq]; simp
  have ha₀A : a₀ ∈ A := (Finset.mem_inter.mp ha₀_mem).2
  have ha₀_not_NA₁ : a₀ ∉ NA₁ := fun h ↦ Finset.disjoint_left.mp hdisj_NA h ha₀_mem
  have hN_a₀_B : G.neighborFinset a₀ ∩ B = insert w₂ B' := by
    ext z; simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_insert]
    refine ⟨fun ⟨hadj, hzB⟩ ↦ ?_, ?_⟩
    · rw [hB_decomp, Finset.mem_insert, Finset.mem_insert] at hzB
      rcases hzB with rfl | rfl | hzB'
      exacts [Or.inl rfl, (ha₀_not_NA₁ (Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset _ _).mpr hadj.symm, ha₀A⟩)).elim, Or.inr hzB']
    · rintro (rfl | hzB')
      · exact ⟨((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp ha₀_mem).1).symm, hw₂B⟩
      · have hm : a₀ ∈ G.neighborFinset z ∩ A := by rw [(hB'_all z hzB').2]; exact ha₀A
        exact ⟨((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hm).1).symm,
          hB_decomp ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzB')⟩
  have hu₀_not_w₂B' : u₀ ∉ insert w₂ B' := fun h ↦ by
    rw [← hN_a₀_B] at h; exact (of_mem_B (Finset.mem_inter.mp h).2).1 rfl
  have heig_a₀ : ρ * x a₀ = 1 + x w₂ + (B'.card : ℝ) := by
    have h := (heig a₀).symm
    rw [hN_a_eq a₀ ha₀A, hN_a₀_B, Finset.sum_insert hu₀_not_w₂B', Finset.sum_insert hw₂_not_B',
      hx_u₀, Finset.sum_congr rfl (fun b hb ↦ (hB'_all b hb).1), Finset.sum_const, nsmul_eq_mul,
      mul_one] at h; linarith
  have hN_w₂ : G.neighborFinset w₂ = {a₀, w₁} := by
    rw [hN_b_eq w₂ hw₂B]; change NA₂ ∪ G.neighborFinset w₂ ∩ B = {a₀, w₁}; rw [ha₀_eq, hNB_w₂]; rfl
  have ha₀_ne_w₁ : a₀ ≠ w₁ := fun h ↦ (of_mem_B hw₁B).2 (h ▸ ha₀A)
  have heig_w₂ : ρ * x w₂ = x a₀ + 1 := by
    have h := (heig w₂).symm; rwa [hN_w₂, Finset.sum_pair ha₀_ne_w₁, hxw₁] at h
  have hk_zero : B'.card = 0 := by
    have hrel : (B'.card : ℝ) * (ρ - 1) = 0 := by
      linear_combination -(ρ - 1) * heig_a₀ - ρ * (ρ - 1) * heig_w₂ + (ρ ^ 2 - 1) * hxw₂_mul
    exact_mod_cast (mul_eq_zero.mp hrel).resolve_right (by linarith)
  have hB_pair : B = {w₂, w₁} := by simp [hB_decomp, Finset.card_eq_zero.mp hk_zero]
  have hm_odd : G.edgeFinset.card = 2 * A.card + 1 := by rw [hm_eq, hk_zero, zero_mul, zero_add]
  refine ⟨⟨A.card, hm_odd⟩, ?_⟩; rw [show (G.edgeFinset.card - 1) / 2 = A.card by omega]
  refine iso_subdividedCompleteBipartite_two_of_le_edges (u₀ := w₁) (u₁ := u₀) (s := w₂)
    (v₀ := a₀) (R := A) ha₀A (by omega) hm_odd.le ?_ ?_
    (fun r hrA ↦ (G.mem_neighborFinset _ _).mp (hA ▸ hrA)) hw_adj.symm
    ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp ha₀_mem).1)
  · intro z; by_cases hzu₀ : z = u₀
    · exact Or.inr (Or.inl hzu₀)
    · by_cases hzA : z ∈ A
      · exact Or.inr (Or.inr (Or.inl hzA))
      · have hzB := mem_B hzu₀ hzA; rw [hB_pair, Finset.mem_insert, Finset.mem_singleton] at hzB
        exact hzB.elim (fun h ↦ Or.inr (Or.inr (Or.inr h))) Or.inl
  · intro r hrA hne; have hr_u : r ∈ NA₁ ∪ NA₂ := hNA_union ▸ hrA
    rw [ha₀_eq, Finset.mem_union, Finset.mem_singleton] at hr_u
    exact (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (hr_u.resolve_right hne)).1

private lemma eq_case_of_degA_one_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u₀ w₁ w₂ : V} {A B B' : Finset V}
    (hA : A = G.neighborFinset u₀) (hB : B = (Finset.univ.erase u₀) \ A)
    (hcard_V : Fintype.card V = A.card + B'.card + 3)
    (huniv_part : Finset.univ = insert u₀ (A ∪ B)) (hB_decomp : B = insert w₂ (insert w₁ B'))
    (hsubB : insert w₁ B' ⊆ B) (hw₁_not_B' : w₁ ∉ B') (hw_adj : G.Adj w₁ w₂)
    (hdA₁ : (G.neighborFinset w₁ ∩ A).card = 1) (hdA₂ : (G.neighborFinset w₂ ∩ A).card = 1)
    (hdisj_NA12 : Disjoint (G.neighborFinset w₁ ∩ A) (G.neighborFinset w₂ ∩ A))
    (hNA_union : (G.neighborFinset w₁ ∩ A) ∪ (G.neighborFinset w₂ ∩ A) = A)
    (hB'_all : ∀ b ∈ B', G.neighborFinset b ∩ A = A)
    (hm_eq : G.edgeFinset.card = B'.card * A.card + 2 * A.card + 1) :
    Odd G.edgeFinset.card ∧
      Nonempty (G ≃g subdividedCompleteBipartite 2 ((G.edgeFinset.card - 1) / 2)) := by
  have hu₀_not_B : u₀ ∉ B := fun h ↦ (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hB ▸ h)).1).1 rfl
  have hA2 : A.card = 2 := by
    rw [← hNA_union, Finset.card_union_of_disjoint hdisj_NA12, hdA₁, hdA₂]
  have hm_odd : G.edgeFinset.card = 2 * (B'.card + 2) + 1 := by rw [hA2] at hm_eq; omega
  refine ⟨⟨B'.card + 2, hm_odd⟩, ?_⟩
  obtain ⟨a₀, ha₀_eq⟩ := Finset.card_eq_one.mp hdA₂
  obtain ⟨a₁, ha₁_eq⟩ := Finset.card_eq_one.mp hdA₁
  have ha₀_mem : a₀ ∈ G.neighborFinset w₂ ∩ A := by rw [ha₀_eq]; simp
  have ha₁_mem : a₁ ∈ G.neighborFinset w₁ ∩ A := by rw [ha₁_eq]; simp
  have ha₀A : a₀ ∈ A := (Finset.mem_inter.mp ha₀_mem).2
  have ha₁A : a₁ ∈ A := (Finset.mem_inter.mp ha₁_mem).2
  have hA_pair : A = {a₀, a₁} := by rw [← hNA_union, ha₁_eq, ha₀_eq]; ext z; simp [or_comm]
  set R : Finset V := insert u₀ (insert w₁ B')
  have hR_card : R.card = B'.card + 2 := by
    rw [Finset.card_insert_of_notMem (fun h ↦ hu₀_not_B (hsubB h)),
      Finset.card_insert_of_notMem hw₁_not_B']
  rw [show (G.edgeFinset.card - 1) / 2 = R.card by omega]
  have hadj_B' : ∀ a ∈ A, ∀ b ∈ B', G.Adj a b := fun a ha b hb ↦
    ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp ((hB'_all b hb).symm ▸ ha)).1).symm
  refine iso_subdividedCompleteBipartite_two_of_le_edges (u₀ := a₀) (u₁ := a₁) (s := w₂)
    (v₀ := w₁) (R := R) (by simp [R]) (by omega) (by omega) ?_ ?_ ?_
    ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp ha₀_mem).1) hw_adj.symm
  · intro z; have hz : z ∈ (Finset.univ : Finset V) := Finset.mem_univ z
    rw [huniv_part, hA_pair, hB_decomp] at hz
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, R] at hz ⊢
    rcases hz with rfl | (rfl | rfl) | rfl | rfl | hzB'
    exacts [Or.inr (Or.inr (Or.inl (Or.inl rfl))), Or.inl rfl, Or.inr (Or.inl rfl),
      Or.inr (Or.inr (Or.inr rfl)), Or.inr (Or.inr (Or.inl (Or.inr (Or.inl rfl)))),
      Or.inr (Or.inr (Or.inl (Or.inr (Or.inr hzB'))))]
  · intro r hr hne; rcases Finset.mem_insert.mp hr with rfl | hrB
    exacts [((G.mem_neighborFinset _ _).mp (hA ▸ ha₀A)).symm,
      (Finset.mem_insert.mp hrB).elim (fun h ↦ (hne h).elim) (hadj_B' a₀ ha₀A r)]
  · intro r hr; rcases Finset.mem_insert.mp hr with rfl | hrB
    exacts [((G.mem_neighborFinset _ _).mp (hA ▸ ha₁A)).symm, (Finset.mem_insert.mp hrB).elim
      (fun h ↦ h ▸ ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp ha₁_mem).1).symm)
      (hadj_B' a₁ ha₁A r)]

private theorem connected_zhaiShu_aux {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcf : G.CliqueFree 3) (hnb : ¬ G.IsBipartite) :
    G.adjSpectralRadius ≤ zhaiShuBeta G.edgeFinset.card ∧
      (G.adjSpectralRadius = zhaiShuBeta G.edgeFinset.card →
        Odd G.edgeFinset.card ∧
          Nonempty (G ≃g subdividedCompleteBipartite 2 ((G.edgeFinset.card - 1) / 2))) := by
  classical
  set m := G.edgeFinset.card; set ρ := G.adjSpectralRadius
  have hm5 := hcf.five_le_card_edgeFinset_of_not_isBipartite hnb; have hm3 : 3 ≤ m := by omega
  have hβ_ge2 : 2 ≤ zhaiShuBeta m := by
    rw [← zhaiShuBeta_five]; rcases eq_or_lt_of_le hm5 with h5 | hgt5
    · rw [h5]
    · exact (zhaiShuBeta_strictMonoOn (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr hm3) hgt5).le
  by_cases hρ_small : ρ < 2 ∨ ρ ≤ Real.sqrt ((m : ℝ) - 2)
  · have hlt : ρ < zhaiShuBeta m := hρ_small.elim (fun h ↦ lt_of_lt_of_le h hβ_ge2)
      (fun h ↦ lt_of_le_of_lt h (sqrt_sub_two_lt_zhaiShuBeta hm3))
    exact ⟨hlt.le, fun heq ↦ (hlt.ne heq).elim⟩
  push Not at hρ_small; obtain ⟨hρ2, hρ_gt_sqrt⟩ := hρ_small
  have hρ_sq_gt : (m : ℝ) - 2 < ρ ^ 2 := by
    have hm' : (5 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm5
    rw [← Real.sq_sqrt (by linarith : (0 : ℝ) ≤ (m : ℝ) - 2)]
    nlinarith [Real.sqrt_nonneg ((m : ℝ) - 2)]
  obtain ⟨v, hv_pos, _, hv_eig⟩ := hconn.exists_pos_unit_eigenvector_adjSpectralRadius
  have _ : Nonempty V := hconn.nonempty
  obtain ⟨u₀, _, hu₀_max⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  let x : V → ℝ := fun w ↦ v w / v u₀; have hx_u₀ : x u₀ = 1 := div_self (hv_pos u₀).ne'
  have hx_pos : ∀ w, 0 < x w := fun w ↦ div_pos (hv_pos w) (hv_pos u₀)
  have hx_le1 : ∀ w, x w ≤ 1 := fun w ↦ (div_le_one (hv_pos u₀)).mpr (hu₀_max w (Finset.mem_univ w))
  have heig : ∀ u, ∑ w ∈ G.neighborFinset u, x w = ρ * x u := fun u ↦ by
    have hu : ∑ w ∈ G.neighborFinset u, v w = ρ * v u := by
      simpa [adjMatrix_mulVec_apply] using congrFun hv_eig u
    simp only [x, ← Finset.sum_div, hu, mul_div_assoc]
  set A : Finset V := G.neighborFinset u₀ with hA_def
  set B : Finset V := (Finset.univ.erase u₀) \ A with hB_def
  have mem_B : ∀ {z}, z ≠ u₀ → z ∉ A → z ∈ B :=
    fun h1 h2 ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩, h2⟩
  have hu₀_not_A : u₀ ∉ A := fun h ↦ G.loopless.irrefl u₀ ((G.mem_neighborFinset _ _).mp h)
  have hu₀_not_B : u₀ ∉ B := fun h ↦ (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
  have hdisj_AB : Disjoint A B := disjoint_sdiff_self_right
  have huniv_part : Finset.univ = insert u₀ (A ∪ B) := by
    ext z; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, B, Finset.mem_sdiff,
      Finset.mem_erase, true_iff]; by_cases h1 : z = u₀ <;> by_cases h2 : z ∈ A <;> simp [h1, h2]
  have hA_indep : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ¬ G.Adj a₁ a₂ := fun a₁ ha₁ a₂ ha₂ ↦
    not_adj_of_cliqueFree_three hcf ((G.mem_neighborFinset _ _).mp ha₁)
      ((G.mem_neighborFinset _ _).mp ha₂)
  have hN_a_eq : ∀ a ∈ A, G.neighborFinset a = insert u₀ (G.neighborFinset a ∩ B) := by
    intro a ha; ext z; simp only [Finset.mem_insert, Finset.mem_inter, mem_neighborFinset]
    exact ⟨fun hadj ↦ if hzu₀ : z = u₀ then Or.inl hzu₀
      else Or.inr ⟨hadj, mem_B hzu₀ fun hzA ↦ hA_indep a ha z hzA hadj⟩,
      by rintro (rfl | ⟨hadj, _⟩); exacts [((G.mem_neighborFinset _ _).mp ha).symm, hadj]⟩
  have hN_b_eq : ∀ b ∈ B,
      G.neighborFinset b = (G.neighborFinset b ∩ A) ∪ (G.neighborFinset b ∩ B) := by
    intro b hb; ext z; simp only [Finset.mem_union, Finset.mem_inter, mem_neighborFinset]
    refine ⟨fun hadj ↦ if hzA : z ∈ A then Or.inl ⟨hadj, hzA⟩ else Or.inr ⟨hadj, mem_B ?_ hzA⟩,
      fun h ↦ h.elim And.left And.left⟩
    rintro rfl; exact (Finset.mem_sdiff.mp hb).2 ((G.mem_neighborFinset _ _).mpr hadj.symm)
  let dA : V → ℕ := fun w ↦ (G.neighborFinset w ∩ A).card
  let dB : V → ℕ := fun w ↦ (G.neighborFinset w ∩ B).card
  have hsum_AB : ∑ a ∈ A, (G.neighborFinset a ∩ B).card = ∑ b ∈ B, dA b := by
    simp only [dA, Finset.card_eq_sum_ones, sum_inter_eq_sum_ite]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp [mem_neighborFinset, G.adj_comm]
  have hdeg_sum : 2 * m = 2 * A.card + 2 * (∑ b ∈ B, dA b) + ∑ b ∈ B, dB b := by
    have h2m := G.sum_degrees_eq_twice_card_edges.symm
    rw [huniv_part, Finset.sum_insert (Finset.notMem_union.mpr ⟨hu₀_not_A, hu₀_not_B⟩),
      Finset.sum_union hdisj_AB] at h2m
    have hdA_sum : ∑ a ∈ A, G.degree a = A.card + ∑ b ∈ B, dA b := by
      have h1 : ∀ a ∈ A, G.degree a = 1 + (G.neighborFinset a ∩ B).card := fun a ha ↦ by
        have hc := congrArg Finset.card (hN_a_eq a ha)
        rw [Finset.card_insert_of_notMem (fun h ↦ hu₀_not_B (Finset.mem_inter.mp h).2)] at hc
        change (G.neighborFinset a).card = _; omega
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        mul_one, hsum_AB]
    have hdB_sum : ∑ b ∈ B, G.degree b = (∑ b ∈ B, dA b) + ∑ b ∈ B, dB b := by
      have h1 : ∀ b ∈ B, G.degree b = dA b + dB b := fun b hb ↦ by
        change (G.neighborFinset b).card = _; rw [hN_b_eq b hb,
          Finset.card_union_of_disjoint (Disjoint.mono inf_le_right inf_le_right hdisj_AB)]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    have hdu₀ : G.degree u₀ = A.card := rfl; omega
  have hsum_A_x : ∑ a ∈ A, x a = ρ := by simpa [hx_u₀] using heig u₀
  have hρ_sq_eq : ρ ^ 2 = (A.card : ℝ) + ∑ b ∈ B, (dA b : ℝ) * x b := by
    have h1 : ρ ^ 2 = ∑ a ∈ A, ρ * x a := by rw [← Finset.mul_sum, hsum_A_x, sq]
    have h2 : ∀ a ∈ A, ρ * x a = 1 + ∑ b ∈ B, if G.Adj a b then x b else 0 := fun a ha ↦ by
      rw [← heig a, hN_a_eq a ha,
        Finset.sum_insert (fun h ↦ hu₀_not_B (Finset.mem_inter.mp h).2), hx_u₀,
        sum_inter_eq_sum_ite]; simp [mem_neighborFinset]
    rw [h1, Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, Finset.sum_comm]
    refine congrArg ((A.card : ℝ) + ·) (Finset.sum_congr rfl fun b _ ↦ ?_)
    have h3 : (∑ a ∈ A, if G.Adj a b then x b else 0) =
        (∑ a ∈ A, if a ∈ G.neighborFinset b then (1 : ℝ) else 0) * x b := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [mem_neighborFinset, G.adj_comm]
    rw [h3, ← sum_inter_eq_sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one]
  obtain ⟨w₁, hw₁B, w₂, hw₂B, hw_adj⟩ : ∃ w₁ ∈ B, ∃ w₂ ∈ B, G.Adj w₁ w₂ := by
    by_contra! hB_indep
    refine hnb (isBipartite_of_indep_compl (A : Set V) hA_indep fun y hyA z hzA hadj ↦ ?_)
    rcases eq_or_ne y u₀ with rfl | hyu₀
    · exact hzA ((G.mem_neighborFinset _ _).mpr hadj)
    · rcases eq_or_ne z u₀ with rfl | hzu₀
      exacts [hyA ((G.mem_neighborFinset _ _).mpr hadj.symm),
        hB_indep y (mem_B hyu₀ hyA) z (mem_B hzu₀ hzA) hadj]
  have hw_ne : w₁ ≠ w₂ := hw_adj.ne; set B' : Finset V := (B.erase w₂).erase w₁
  have hdB_w₁_pos : 1 ≤ dB w₁ :=
    Finset.card_pos.mpr ⟨w₂, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hw_adj, hw₂B⟩⟩
  have hdB_w₂_pos : 1 ≤ dB w₂ := Finset.card_pos.mpr
    ⟨w₁, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hw_adj.symm, hw₁B⟩⟩
  have hB_decomp : B = insert w₂ (insert w₁ B') := by
    ext z; simp only [B', Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun hz ↦ if h2 : z = w₂ then Or.inl h2 else Or.inr
      (if h1 : z = w₁ then Or.inl h1 else Or.inr ⟨h1, h2, hz⟩),
      by rintro (rfl | rfl | ⟨_, _, hz⟩) <;> assumption⟩
  have hw₂_not_ins : w₂ ∉ insert w₁ B' := by simp [hw_ne.symm, B']
  have hw₁_not_B' : w₁ ∉ B' := by simp [B']
  have hcard_V : Fintype.card V = A.card + B'.card + 3 := by
    have hc := congrArg Finset.card huniv_part
    rw [Finset.card_univ, Finset.card_insert_of_notMem (Finset.notMem_union.mpr
      ⟨hu₀_not_A, hu₀_not_B⟩), Finset.card_union_of_disjoint hdisj_AB, hB_decomp,
      Finset.card_insert_of_notMem hw₂_not_ins, Finset.card_insert_of_notMem hw₁_not_B'] at hc
    omega
  have hdB_sum_ge2 : 2 ≤ ∑ b ∈ B, dB b := by
    rw [hB_decomp, Finset.sum_insert hw₂_not_ins, Finset.sum_insert hw₁_not_B']; omega
  have hdB_sum_eq2 : ∑ b ∈ B, dB b = 2 := by
    by_contra hne2; have hcard_le : A.card + ∑ b ∈ B, dA b ≤ m - 2 := by omega
    have hxb_le : ∑ b ∈ B, (dA b : ℝ) * x b ≤ ∑ b ∈ B, (dA b : ℝ) :=
      Finset.sum_le_sum fun b _ ↦ mul_le_of_le_one_right (Nat.cast_nonneg _) (hx_le1 b)
    have h : ((A.card + ∑ b ∈ B, dA b : ℕ) : ℝ) ≤ ((m - 2 : ℕ) : ℝ) := Nat.cast_le.mpr hcard_le
    rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sub (by omega)] at h; push_cast at h; linarith
  have hm_sub1 : A.card + ∑ b ∈ B, dA b = m - 1 := by omega
  have hdB_split : dB w₂ = 1 ∧ dB w₁ = 1 ∧ ∀ b ∈ B', dB b = 0 := by
    have hs : dB w₂ + dB w₁ + ∑ b ∈ B', dB b = 2 := by
      rwa [hB_decomp, Finset.sum_insert hw₂_not_ins, Finset.sum_insert hw₁_not_B', ← add_assoc]
        at hdB_sum_eq2
    exact ⟨by omega, by omega,
      fun b hb ↦ Finset.sum_eq_zero_iff.mp (show ∑ z ∈ B', dB z = 0 by omega) b hb⟩
  have hNB_w₁ : G.neighborFinset w₁ ∩ B = {w₂} := eq_singleton_of_card_eq_one hdB_split.2.1
    (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hw_adj, hw₂B⟩)
  have hNB_w₂ : G.neighborFinset w₂ ∩ B = {w₁} := eq_singleton_of_card_eq_one hdB_split.1
    (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hw_adj.symm, hw₁B⟩)
  have hdA_pos_of_adj : ∀ p q : V, p ∈ B → q ∈ B →
      B = insert q (insert p B') → G.neighborFinset q ∩ B = {p} → 1 ≤ dA q := by
    intro p q hpB hqB hBp hNBq; by_contra! hdAq0
    have hNAq : G.neighborFinset q ∩ A = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hdAq0)
    have hq_only : ∀ z : V, G.Adj q z → z = p := fun z hadj ↦ by
      have hz := (G.mem_neighborFinset _ _).mpr hadj
      rwa [hN_b_eq q hqB, hNAq, hNBq, Finset.empty_union, Finset.mem_singleton] at hz
    refine hnb (isBipartite_of_indep_compl {z | z ∈ A ∨ z = q} (fun y hy z hz hadj ↦ ?_)
      fun y hy z hz hadj ↦ ?_)
    · rcases hy with hyA | rfl <;> rcases hz with hzA | rfl
      exacts [hA_indep y hyA z hzA hadj, (Finset.mem_sdiff.mp hpB).2 (hq_only y hadj.symm ▸ hyA),
        (Finset.mem_sdiff.mp hpB).2 (hq_only z hadj ▸ hzA), G.loopless.irrefl _ hadj]
    · simp only [Set.mem_ofPred_eq, not_or] at hy hz; rcases eq_or_ne y u₀ with rfl | hyu₀
      · exact hz.1 ((G.mem_neighborFinset _ _).mpr hadj)
      · rcases eq_or_ne z u₀ with rfl | hzu₀
        · exact hy.1 ((G.mem_neighborFinset _ _).mpr hadj.symm)
        · have hyB := mem_B hyu₀ hy.1; have hzB := mem_B hzu₀ hz.1
          have hy' := hyB; have hz' := hzB
          rw [hBp, Finset.mem_insert, Finset.mem_insert] at hy' hz'
          rcases hy' with rfl | rfl | hyB'
          · exact hy.2 rfl
          · rcases hz' with rfl | rfl | hzB'
            exacts [hz.2 rfl, G.loopless.irrefl _ hadj, Finset.notMem_empty y
              ((Finset.card_eq_zero.mp (hdB_split.2.2 z hzB')) ▸
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj.symm, hyB⟩)]
          · exact Finset.notMem_empty z ((Finset.card_eq_zero.mp (hdB_split.2.2 y hyB')) ▸
              Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj, hzB⟩)
  have hB_decomp' : B = insert w₁ (insert w₂ B') := by ext z; rw [hB_decomp]; simp [or_left_comm]
  have hdA_w₂_pos := hdA_pos_of_adj w₁ w₂ hw₁B hw₂B hB_decomp hNB_w₂
  have hdA_w₁_pos := hdA_pos_of_adj w₂ w₁ hw₂B hw₁B hB_decomp' hNB_w₁
  have heig_w : ∀ p q, p ∈ B → q ∈ B → G.neighborFinset p ∩ B = {q} →
      ρ * x p = x q + ∑ a ∈ G.neighborFinset p ∩ A, x a := fun p q hpB hqB hNBp ↦ by
    have h := (heig p).symm
    rw [hN_b_eq p hpB, hNBp, Finset.sum_union (Finset.disjoint_singleton_right.mpr
      fun hqA ↦ (Finset.mem_sdiff.mp hqB).2 (Finset.mem_inter.mp hqA).2),
      Finset.sum_singleton] at h; linarith
  have hdisj_NA12 : Disjoint (G.neighborFinset w₁ ∩ A) (G.neighborFinset w₂ ∩ A) :=
    Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦ not_adj_of_cliqueFree_three hcf
      ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp ha₁).1).symm
      ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp ha₂).1).symm hw_adj
  have hNA_sub : (G.neighborFinset w₁ ∩ A) ∪ (G.neighborFinset w₂ ∩ A) ⊆ A :=
    Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  set δ : ℝ := ρ - (ρ - 1) * (x w₁ + x w₂)
  have hδ_eq_sum : (ρ - 1) * (x w₁ + x w₂) =
      ∑ a ∈ (G.neighborFinset w₁ ∩ A) ∪ (G.neighborFinset w₂ ∩ A), x a := by
    rw [Finset.sum_union hdisj_NA12]
    linarith [heig_w w₁ w₂ hw₁B hw₂B hNB_w₁, heig_w w₂ w₁ hw₂B hw₁B hNB_w₂]
  have hδ_nonneg : 0 ≤ δ := by
    linarith [hδ_eq_sum, hsum_A_x,
      Finset.sum_le_sum_of_subset_of_nonneg hNA_sub fun a _ _ ↦ (hx_pos a).le]
  set Δ : ℝ := ((dA w₁ : ℝ) - 1) * (1 - x w₁) + ((dA w₂ : ℝ) - 1) * (1 - x w₂) +
    ∑ b ∈ B', (dA b : ℝ) * (1 - x b)
  have hΔ_w₁_nn := mul_nonneg (sub_nonneg.mpr (Nat.one_le_cast (α := ℝ).mpr hdA_w₁_pos))
    (sub_nonneg.mpr (hx_le1 w₁))
  have hΔ_w₂_nn := mul_nonneg (sub_nonneg.mpr (Nat.one_le_cast (α := ℝ).mpr hdA_w₂_pos))
    (sub_nonneg.mpr (hx_le1 w₂))
  have hΔ_B'_nn : 0 ≤ ∑ b ∈ B', (dA b : ℝ) * (1 - x b) :=
    Finset.sum_nonneg fun b _ ↦ mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hx_le1 b))
  have hΔ_nn : 0 ≤ Δ := by linarith
  have hρ1_Δ_nn : 0 ≤ (ρ - 1) * Δ := mul_nonneg (by linarith) hΔ_nn
  have hm_real : (m : ℝ) - 1 - ρ ^ 2 = 2 - (x w₁ + x w₂) + Δ := by
    have hm1_cast : (m : ℝ) - 1 = (A.card : ℝ) + ∑ b ∈ B, (dA b : ℝ) := by
      have h : ((A.card + ∑ b ∈ B, dA b : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) := congrArg Nat.cast hm_sub1
      rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sub (by omega), Nat.cast_one] at h; exact h.symm
    have hsub : ∑ b ∈ B, (dA b : ℝ) - ∑ b ∈ B, (dA b : ℝ) * x b =
        ∑ b ∈ B, (dA b : ℝ) * (1 - x b) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [show (m : ℝ) - 1 - ρ ^ 2 = ∑ b ∈ B, (dA b : ℝ) * (1 - x b) by linarith, hB_decomp,
      Finset.sum_insert hw₂_not_ins, Finset.sum_insert hw₁_not_B']; simp only [Δ]; ring
  have hpoly_id : (zhaiShuPoly m).eval ρ + δ + (ρ - 1) * Δ = 0 := by
    rw [eval_zhaiShuPoly]; simp only [δ]; linear_combination -(ρ - 1) * hm_real
  refine ⟨le_zhaiShuBeta_of_eval_zhaiShuPoly_nonpos hm3 (by linarith), fun hρ_eq ↦ ?_⟩
  have heval_zero : (zhaiShuPoly m).eval ρ = 0 := hρ_eq ▸ eval_zhaiShuPoly_zhaiShuBeta hm3
  have hδ_zero : δ = 0 := by linarith
  have hΔ_zero : Δ = 0 := (mul_eq_zero.mp (show (ρ - 1) * Δ = 0 by linarith)).resolve_left
    (by linarith)
  have hslack_w₁ : ((dA w₁ : ℝ) - 1) * (1 - x w₁) = 0 := by linarith
  have hslack_w₂ : ((dA w₂ : ℝ) - 1) * (1 - x w₂) = 0 := by linarith
  have hslack_B' : ∀ b ∈ B', (dA b : ℝ) * (1 - x b) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun b _ ↦ mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hx_le1 b)))).mp (by linarith)
  have hNA_union : (G.neighborFinset w₁ ∩ A) ∪ (G.neighborFinset w₂ ∩ A) = A :=
    eq_of_subset_of_sum_eq hNA_sub (fun a _ ↦ hx_pos a) (by linarith [hδ_zero, hδ_eq_sum, hsum_A_x])
  have hB'_all : ∀ b ∈ B', x b = 1 ∧ G.neighborFinset b ∩ A = A := by
    intro b hb; have hbB : b ∈ B := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb)
    have hNb : G.neighborFinset b = G.neighborFinset b ∩ A := by
      conv_lhs =>
        rw [hN_b_eq b hbB, Finset.card_eq_zero.mp (hdB_split.2.2 b hb), Finset.union_empty]
    have hdAb_pos : 1 ≤ dA b := by
      change 1 ≤ (G.neighborFinset b ∩ A).card; rw [← hNb]
      obtain ⟨p⟩ := hconn.preconnected b u₀; cases p with
      | nil => exact (hu₀_not_B hbB).elim
      | cons hadj _ => exact Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset _ _).mpr hadj⟩
    have hxb : x b = 1 := by
      have := Nat.cast_pos (α := ℝ).mpr hdAb_pos
      rcases mul_eq_zero.mp (hslack_B' b hb) with h1 | h2 <;> linarith
    refine ⟨hxb, eq_of_subset_of_sum_eq Finset.inter_subset_right (fun a _ ↦ hx_pos a) ?_⟩
    rw [← hNb, heig b, hxb, mul_one, hsum_A_x]
  have hm_eq : m = B'.card * A.card + 2 * A.card + 1 := by
    have hA_card : A.card = dA w₁ + dA w₂ := by
      rw [← hNA_union, Finset.card_union_of_disjoint hdisj_NA12]
    have hsum_B' : ∑ b ∈ B', dA b = B'.card * A.card := by
      rw [Finset.sum_congr rfl (fun b hb ↦ congrArg Finset.card (hB'_all b hb).2),
        Finset.sum_const, smul_eq_mul]
    have hsum_B : ∑ b ∈ B, dA b = dA w₂ + dA w₁ + B'.card * A.card := by
      rw [hB_decomp, Finset.sum_insert hw₂_not_ins, Finset.sum_insert hw₁_not_B', hsum_B',
        add_assoc]
    omega
  by_cases hdA_both1 : dA w₁ = 1 ∧ dA w₂ = 1
  · exact eq_case_of_degA_one_one hA_def hB_def hcard_V huniv_part hB_decomp
      (Finset.insert_subset hw₁B ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
      hw₁_not_B' hw_adj hdA_both1.1 hdA_both1.2 hdisj_NA12 hNA_union
      (fun b hb ↦ (hB'_all b hb).2) hm_eq
  · push Not at hdA_both1; by_cases hdA₁_ge2 : 2 ≤ dA w₁
    · exact eq_case_of_two_le_degA hcf hA_def hB_def hcard_V hB_decomp (by simp [B']) hN_a_eq
        hN_b_eq hρ_eq hx_u₀ heig hw₁B hw₂B hw_adj hNB_w₂ hdA₁_ge2 hdA_w₂_pos hNA_union hslack_w₁
        hslack_w₂ (by linarith [hδ_zero]) hB'_all hm_eq
    · have hdA₂_ge2 : 2 ≤ dA w₂ := by have := hdA_both1 (by omega); omega
      exact eq_case_of_two_le_degA hcf hA_def hB_def hcard_V hB_decomp' hw₁_not_B' hN_a_eq
        hN_b_eq hρ_eq hx_u₀ heig hw₂B hw₁B hw_adj.symm hNB_w₁ hdA₂_ge2 hdA_w₁_pos
        (Finset.union_comm (G.neighborFinset w₂ ∩ A) (G.neighborFinset w₁ ∩ A) ▸ hNA_union)
        hslack_w₂ hslack_w₁ (by rw [add_comm (x w₂)]; linarith [hδ_zero]) hB'_all hm_eq

/-! ### 4. Component Reduction, General Zhai–Shu, and Lin–Ning–Wu Theorems -/

private lemma connected_induce_supp {V : Type*} {G : SimpleGraph V} (C : G.ConnectedComponent) :
    (G.induce C.supp).Connected := by
  obtain ⟨v₀, hv₀⟩ := C.nonempty_supp; have _ : Nonempty C.supp := ⟨⟨v₀, hv₀⟩⟩
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩; obtain ⟨p⟩ := ConnectedComponent.exact (ha.trans hb.symm)
  exact ⟨p.induce C.supp fun z hz ↦ by
    rw [ConnectedComponent.mem_supp_iff, ← ha]
    exact (ConnectedComponent.sound (p.reachable_of_mem_support p.start_mem_support hz)).symm⟩

private lemma walk_induce_length {V : Type*} {G : SimpleGraph V} (s : Set V) {u v : V}
    (w : G.Walk u v) (hw : ∀ z ∈ w.support, z ∈ s) : (w.induce s hw).length = w.length := by
  induction w <;> simp_all [Walk.induce]

private lemma mem_supp_of_mem_image_edgeFinset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (K : G.ConnectedComponent) [Fintype K.supp] [DecidableRel (G.induce K.supp).Adj]
    {e : Sym2 V} {z : V} (he : e ∈ (G.induce K.supp).edgeFinset.image (Sym2.map Subtype.val))
    (hz : z ∈ e) : z ∈ K.supp := by
  obtain ⟨e₀, _, rfl⟩ := Finset.mem_image.mp he
  induction e₀ using Sym2.ind with | _ p q =>
    exact (Sym2.mem_iff.mp hz).elim (fun h ↦ h ▸ p.property) (fun h ↦ h ▸ q.property)

private lemma adjSpectralRadius_le_zhaiShuBeta_and_connected_of_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hnb : ¬ G.IsBipartite) :
    G.adjSpectralRadius ≤ zhaiShuBeta G.edgeFinset.card ∧
      (G.adjSpectralRadius = zhaiShuBeta G.edgeFinset.card →
        (∀ v, 0 < G.degree v) → G.Connected) := by
  classical
  have hm5 := hcf.five_le_card_edgeFinset_of_not_isBipartite hnb
  obtain ⟨u₁, w_odd, hw_odd⟩ : ∃ (u₁ : V) (w : G.Walk u₁ u₁), Odd w.length := by
    simpa [isBipartite_iff_forall_walk_even, Nat.not_even_iff_odd] using hnb
  have _ : Nonempty V := ⟨u₁⟩
  obtain ⟨x, hx_nn, hx1, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
  obtain ⟨v₀, hv₀_ne⟩ := Function.ne_iff.mp (show x ≠ 0 from fun h0 ↦ by simp [h0] at hx1)
  let C := G.connectedComponentMk v₀; let C₁ := G.connectedComponentMk u₁
  let H := G.induce C.supp; let H₁ := G.induce C₁.supp
  have hH_conn := connected_induce_supp C
  have hH_cf : H.CliqueFree 3 := hcf.comap ⟨⟨⟨Subtype.val, id⟩, Subtype.val_injective⟩⟩
  have hH₁_cf : H₁.CliqueFree 3 := hcf.comap ⟨⟨⟨Subtype.val, id⟩, Subtype.val_injective⟩⟩
  have hH₁_nb : ¬ H₁.IsBipartite := by
    rw [isBipartite_iff_forall_walk_even]; push Not
    have hw_supp : ∀ z ∈ w_odd.support, z ∈ C₁.supp := fun z hz ↦ by
      rw [ConnectedComponent.mem_supp_iff]
      exact (ConnectedComponent.sound
        (w_odd.reachable_of_mem_support w_odd.start_mem_support hz)).symm
    refine ⟨⟨u₁, rfl⟩, w_odd.induce C₁.supp hw_supp, ?_⟩
    rw [walk_induce_length]; exact hw_odd
  have hH₁_5 := hH₁_cf.five_le_card_edgeFinset_of_not_isBipartite hH₁_nb
  let xH : C.supp → ℝ := fun u ↦ x u.val
  have hxH_eig : H.adjMatrix ℝ *ᵥ xH = G.adjSpectralRadius • xH := by
    ext ⟨u, hu⟩
    have hgu : ∑ w ∈ G.neighborFinset u, x w = G.adjSpectralRadius * x u := by
      simpa [adjMatrix_mulVec_apply] using congrFun heig u
    simp only [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, xH, ← hgu]
    refine Finset.sum_bij (fun (w : C.supp) _ ↦ w.val)
      (fun w hw ↦ (G.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp hw))
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun w hw ↦ ?_) (fun _ _ ↦ rfl)
    have hadj := (G.mem_neighborFinset _ _).mp hw
    refine ⟨⟨w, ?_⟩, (H.mem_neighborFinset _ _).mpr hadj, rfl⟩
    rw [ConnectedComponent.mem_supp_iff, ← hu]; exact (ConnectedComponent.sound hadj.reachable).symm
  have hρ_eq := hH_conn.eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul (fun u ↦ hx_nn u.val)
    (fun h0 ↦ hv₀_ne (congrFun h0 ⟨v₀, rfl⟩)) hxH_eig
  have hf_sub : ∀ K : G.ConnectedComponent,
      (G.induce K.supp).edgeFinset.image (Sym2.map Subtype.val) ⊆ G.edgeFinset := by
    intro K e he; obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
    induction e₀ using Sym2.ind with | _ a b => rw [mem_edgeFinset] at he₀ ⊢; exact he₀
  by_cases hH_bip : H.IsBipartite
  · have hC_ne : C ≠ C₁ := fun hc ↦ by
      have hbip' : (G.induce C.supp).IsBipartite := hH_bip; rw [hc] at hbip'; exact hH₁_nb hbip'
    have hdisj : Disjoint (H.edgeFinset.image (Sym2.map Subtype.val))
        (H₁.edgeFinset.image (Sym2.map Subtype.val)) := by
      rw [Finset.disjoint_left]; intro e he he₁; induction e using Sym2.ind with | _ a b =>
        exact hC_ne ((mem_supp_of_mem_image_edgeFinset C he (Sym2.mem_mk_left a b)).symm.trans
          (mem_supp_of_mem_image_edgeFinset C₁ he₁ (Sym2.mem_mk_left a b)))
    have hcard_sum : H.edgeFinset.card + H₁.edgeFinset.card ≤ G.edgeFinset.card := by
      have hc := Finset.card_le_card (Finset.union_subset (hf_sub C) (hf_sub C₁))
      rwa [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
        Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)] at hc
    have hsqrt_le : Real.sqrt (H.edgeFinset.card : ℝ) ≤
        Real.sqrt ((G.edgeFinset.card : ℝ) - 2) := by
      apply Real.sqrt_le_sqrt
      have h : (H.edgeFinset.card : ℝ) ≤ ((G.edgeFinset.card - 5 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by omega)
      rw [Nat.cast_sub hm5] at h; push_cast at h; linarith
    have hlt := (hρ_eq.trans_le (hH_cf.adjSpectralRadius_le_sqrt_card_edgeFinset.trans
      hsqrt_le)).trans_lt (sqrt_sub_two_lt_zhaiShuBeta (by omega))
    exact ⟨hlt.le, fun h_eq _ ↦ (hlt.ne h_eq).elim⟩
  · have hH5 := hH_cf.five_le_card_edgeFinset_of_not_isBipartite hH_bip
    have hinj := Sym2.map.injective (Subtype.val_injective (p := (· ∈ C.supp)))
    have hcard_le : H.edgeFinset.card ≤ G.edgeFinset.card := by
      rw [← Finset.card_image_of_injective _ hinj]; exact Finset.card_le_card (hf_sub C)
    have hconn_bound := (connected_zhaiShu_aux hH_conn hH_cf hH_bip).1
    refine ⟨?_, fun h_eq hdeg ↦ ?_⟩
    · rcases eq_or_lt_of_le hcard_le with heq | hlt
      exacts [hρ_eq.trans_le (heq ▸ hconn_bound), (hρ_eq.trans_le hconn_bound).trans
        (zhaiShuBeta_strictMonoOn (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) hlt).le]
    · have hcard_eq : H.edgeFinset.card = G.edgeFinset.card := by
        by_contra hne
        linarith [h_eq, hρ_eq, hconn_bound, zhaiShuBeta_strictMonoOn (Set.mem_Ici.mpr (by omega))
          (Set.mem_Ici.mpr (by omega)) (lt_of_le_of_ne hcard_le hne)]
      have himg_eq : H.edgeFinset.image (Sym2.map Subtype.val) = G.edgeFinset :=
        Finset.eq_of_subset_of_card_le (hf_sub C)
          (by rw [Finset.card_image_of_injective _ hinj, hcard_eq])
      have hall_C : ∀ z : V, z ∈ C.supp := fun z ↦ by
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (hdeg z)
        exact mem_supp_of_mem_image_edgeFinset C
          (himg_eq ▸ mem_edgeFinset.mpr ((G.mem_neighborFinset _ _).mp hw)) (Sym2.mem_mk_left z w)
      exact ⟨fun a b ↦ ConnectedComponent.exact ((hall_C a).trans (hall_C b).symm)⟩

/-- **Zhai–Shu Theorem (2022)**: for every finite triangle-free non-bipartite simple graph `G`,
`G.adjSpectralRadius ≤ zhaiShuBeta G.edgeFinset.card`. -/
theorem CliqueFree.adjSpectralRadius_le_zhaiShuBeta {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hnb : ¬ G.IsBipartite) :
    G.adjSpectralRadius ≤ zhaiShuBeta G.edgeFinset.card :=
  (adjSpectralRadius_le_zhaiShuBeta_and_connected_of_eq hcf hnb).1

/-- **Zhai–Shu Extremal Characterization (2022)**: for a finite triangle-free non-bipartite simple
graph `G` with positive degrees, `G.adjSpectralRadius = zhaiShuBeta G.edgeFinset.card` iff
`Odd G.edgeFinset.card` and `G ≃g subdividedCompleteBipartite 2 ((G.edgeFinset.card - 1) / 2)`. -/
theorem CliqueFree.adjSpectralRadius_eq_zhaiShuBeta_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hnb : ¬ G.IsBipartite)
    (hdeg : ∀ v, 0 < G.degree v) :
    G.adjSpectralRadius = zhaiShuBeta G.edgeFinset.card ↔
      Odd G.edgeFinset.card ∧
        Nonempty (G ≃g subdividedCompleteBipartite 2 ((G.edgeFinset.card - 1) / 2)) := by
  have hm5 := hcf.five_le_card_edgeFinset_of_not_isBipartite hnb
  refine ⟨fun h_eq ↦ (connected_zhaiShu_aux
    ((adjSpectralRadius_le_zhaiShuBeta_and_connected_of_eq hcf hnb).2 h_eq hdeg) hcf hnb).2 h_eq,
    fun ⟨⟨b, hb_eq⟩, ⟨e⟩⟩ ↦ ?_⟩
  rw [show (G.edgeFinset.card - 1) / 2 = b by omega] at e
  rw [e.adjSpectralRadius_eq,
    adjSpectralRadius_subdividedCompleteBipartite_two_eq_zhaiShuBeta (by omega), ← hb_eq]

/-- **Lin–Ning–Wu Theorem (2021)**: every finite triangle-free non-bipartite simple graph `G`
satisfies `G.adjSpectralRadius ≤ √(|E(G)| - 1)`. -/
theorem CliqueFree.adjSpectralRadius_le_sqrt_card_edgeFinset_sub_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hnb : ¬ G.IsBipartite) :
    G.adjSpectralRadius ≤ Real.sqrt ((G.edgeFinset.card : ℝ) - 1) := by
  have hm5 := hcf.five_le_card_edgeFinset_of_not_isBipartite hnb
  have hzs := hcf.adjSpectralRadius_le_zhaiShuBeta hnb
  rcases eq_or_lt_of_le hm5 with hm_eq5 | hm_gt5
  · rw [← hm_eq5] at hzs ⊢; rw [zhaiShuBeta_five] at hzs
    rw [show ((5 : ℕ) - 1 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; exact hzs
  · exact hzs.trans (zhaiShuBeta_lt_sqrt_sub_one hm_gt5).le

/-- **Lin–Ning–Wu Extremal Characterization (2021)**: for a finite triangle-free non-bipartite
simple graph `G` with positive vertex degrees (`∀ v, 0 < G.degree v`),
`G.adjSpectralRadius = √(|E(G)| - 1)` iff `G.edgeFinset.card = 5` and `G ≃g cycleGraph 5`. -/
theorem CliqueFree.adjSpectralRadius_eq_sqrt_card_edgeFinset_sub_one_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hnb : ¬ G.IsBipartite)
    (hdeg : ∀ v, 0 < G.degree v) :
    G.adjSpectralRadius = Real.sqrt ((G.edgeFinset.card : ℝ) - 1) ↔
      G.edgeFinset.card = 5 ∧ Nonempty (G ≃g cycleGraph 5) := by
  have hm5 := hcf.five_le_card_edgeFinset_of_not_isBipartite hnb
  have h4 : Real.sqrt ((5 : ℕ) - 1 : ℝ) = 2 := by
    rw [show ((5 : ℕ) - 1 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨fun h_eq ↦ ?_, fun ⟨hm_eq5, ⟨e⟩⟩ ↦ ?_⟩
  · have hm_eq5 : G.edgeFinset.card = 5 := by
      by_contra hne5
      exact ((hcf.adjSpectralRadius_le_zhaiShuBeta hnb).trans_lt
        (zhaiShuBeta_lt_sqrt_sub_one (by omega))).ne h_eq
    obtain ⟨_, ⟨e⟩⟩ := (hcf.adjSpectralRadius_eq_zhaiShuBeta_iff hnb hdeg).mp
      (by rw [h_eq, hm_eq5, zhaiShuBeta_five, h4])
    rw [hm_eq5] at e; exact ⟨hm_eq5, ⟨e.trans subdividedCompleteBipartiteTwoTwoIsoCycleFive⟩⟩
  · rw [Iso.adjSpectralRadius_eq (e.trans subdividedCompleteBipartiteTwoTwoIsoCycleFive.symm),
      adjSpectralRadius_subdividedCompleteBipartite_two_two, hm_eq5, h4]

/-! ### 5. Concrete Benchmarks and Hypothesis Sharpness -/

/-- The `5`-cycle `cycleGraph 5` has adjacency spectral radius `2 = zhaiShuBeta 5 = √(5 - 1)`. -/
theorem adjSpectralRadius_cycleGraph_five : (cycleGraph 5).adjSpectralRadius = 2 := by
  rw [← subdividedCompleteBipartiteTwoTwoIsoCycleFive.adjSpectralRadius_eq,
    adjSpectralRadius_subdividedCompleteBipartite_two_two]

/-- On `subdividedCompleteBipartite 2 3` (size `7`), `ρ = zhaiShuBeta 7 < √(7 - 1)`. -/
theorem adjSpectralRadius_subdividedCompleteBipartite_two_three_lt_sqrt :
    (subdividedCompleteBipartite 2 3).adjSpectralRadius = zhaiShuBeta 7 ∧
      (subdividedCompleteBipartite 2 3).adjSpectralRadius < Real.sqrt ((7 : ℝ) - 1) := by
  have heq := adjSpectralRadius_subdividedCompleteBipartite_two_eq_zhaiShuBeta (b := 3) (by omega)
  exact ⟨heq, heq.trans_lt (zhaiShuBeta_lt_sqrt_sub_one (by omega))⟩

/-- Sharpness of `¬ G.IsBipartite` in the Zhai–Shu and Lin–Ning–Wu theorems: $K_{2, 3}$
(`completeBipartiteGraph (Fin 2) (Fin 3)`) is triangle-free with `6` edges and positive degrees,
yet `zhaiShuBeta 6 < √(6 - 1) < (completeBipartiteGraph (Fin 2) (Fin 3)).adjSpectralRadius`. -/
theorem zhaiShuBeta_lt_adjSpectralRadius_completeBipartiteGraph_two_three
    {G : SimpleGraph (Fin 2 ⊕ Fin 3)} [DecidableRel G.Adj]
    (hG : G = completeBipartiteGraph (Fin 2) (Fin 3)) :
    G.CliqueFree 3 ∧ G.edgeFinset.card = 6 ∧
      zhaiShuBeta 6 < Real.sqrt ((6 : ℝ) - 1) ∧
      Real.sqrt ((6 : ℝ) - 1) < G.adjSpectralRadius := by
  have hNl : ∀ i : Fin 2, G.neighborFinset (.inl i) =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := fun _ ↦ by ext (_ | _) <;> simp [hG]
  have hNr : ∀ j : Fin 3, G.neighborFinset (.inr j) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := fun _ ↦ by ext (_ | _) <;> simp [hG]
  have hcf : G.CliqueFree 3 := by
    have hb : G.IsBipartite := ⟨Coloring.mk (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) fun {u v} hadj ↦ by
      rcases u with i | j <;> rcases v with i' | j' <;> simp [hG] at hadj ⊢⟩
    rw [cliqueFree_three_iff_five_le_eoddGirth, eoddGirth_eq_top.mpr hb]; exact le_top
  have hm : G.edgeFinset.card = 6 := by
    have h2m := G.sum_degrees_eq_twice_card_edges; rw [Fintype.sum_sum_type] at h2m
    have hl : ∀ i : Fin 2, G.degree (.inl i) = 3 := fun i ↦ by simp [SimpleGraph.degree, hNl i]
    have hr : ∀ j : Fin 3, G.degree (.inr j) = 2 := fun j ↦ by simp [SimpleGraph.degree, hNr j]
    simp only [hl, hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2m
    omega
  have hρ : G.adjSpectralRadius = Real.sqrt 6 := by
    let w : Fin 2 ⊕ Fin 3 → ℝ := Sum.elim (fun _ ↦ Real.sqrt 3) (fun _ ↦ Real.sqrt 2)
    have hw_pos : ∀ i, 0 < w i := by rintro (_ | _) <;> simp [w, Real.sqrt_pos]
    have hA_nn : ∀ i j, 0 ≤ (G.adjMatrix ℝ) i j := fun _ _ ↦ by
      simp only [adjMatrix_apply]; split_ifs <;> norm_num
    have hmul : G.adjMatrix ℝ *ᵥ w = Real.sqrt 6 • w := by
      ext (i | j)
      · simp only [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, w, Sum.elim_inl, hNl i,
          Finset.sum_map, Function.Embedding.coeFn_mk, Sum.elim_inr, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
        rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
          mul_assoc, ← sq, Real.sq_sqrt (by norm_num)]; ring
      · simp only [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, w, Sum.elim_inr, hNr j,
          Finset.sum_map, Function.Embedding.coeFn_mk, Sum.elim_inl, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
        rw [show (6 : ℝ) = 3 * 2 by norm_num, Real.sqrt_mul (by norm_num),
          mul_assoc, ← sq, Real.sq_sqrt (by norm_num)]; ring
    rw [adjSpectralRadius_def]
    exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hA_nn hw_pos hmul
  refine ⟨hcf, hm, zhaiShuBeta_lt_sqrt_sub_one (by omega), ?_⟩
  rw [hρ]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end SimpleGraph
