/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.SpectralSpread
public import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Maximum Spectral Spread of Split Graphs, Looped Split Matrices, and `(0, 1)`-Rigidity

Standard Lean axioms spectral spread infrastructure surrounding Breen–Riasanovsky–Tait–Urschel
(2022):
graph spread `SimpleGraph.graphSpread`, canonical split graphs `SimpleGraph.splitCliqueIndepJoin`,
looped split matrices `Matrix.loopedSplitMatrix` and `Matrix.breenBlockThree` Kronecker blowups,
compactness and $(0, 1)$-rigidity in `Matrix.symmUnitNonnegSet` / `zeroDiagSymmUnitNonnegSet`, and
small-order ($n \le 3$) bounds, $3 \times 3$ equality rigidity, and sharpness witnesses.

## Main declarations

- **Graph spread & split graph**: `SimpleGraph.graphSpread`, `SimpleGraph.splitCliqueIndepJoin`,
  `SimpleGraph.splitCliqueIndepJoinIsoJoin`, `SimpleGraph.charpoly_adjMatrix_splitCliqueIndepJoin`,
  `SimpleGraph.norm_adjMatrix_splitCliqueIndepJoin`, `SimpleGraph.graphSpread_splitCliqueIndepJoin`,
  `SimpleGraph.div_sqrt_three_lt_graphSpread_splitCliqueIndepJoin`.
- **Looped split & Kronecker**: `Matrix.loopedSplitMatrix`,
  `Matrix.realSpectralSpread_loopedSplitMatrix`, `Matrix.breenBlockThree`,
  `Matrix.realSpectralSpread_breenBlockThree`,
  `Matrix.realSpectralSpread_loopedSplitMatrix_three_mul`, `Matrix.breenKroneckerEquiv`,
  `Matrix.reindex_breenKroneckerEquiv_breenBlockThree_kronecker`,
  `Matrix.realSpectralSpread_breenBlockThree_kronecker`.
- **Compactness & `(0, 1)`-rigidity**: `Matrix.symmUnitNonnegSet`,
  `Matrix.zeroDiagSymmUnitNonnegSet`, `Matrix.isCompact_symmUnitNonnegSet`,
  `Matrix.isCompact_zeroDiagSymmUnitNonnegSet`, `Matrix.exists_isMaxOn_symmUnitNonnegSet`,
  `Matrix.exists_isMaxOn_zeroDiagSymmUnitNonnegSet`,
  `Matrix.constructive_lower_bound_lt_of_isMaxOn_symmUnitNonnegSet`,
  `Matrix.eq_zero_or_eq_one_of_isMaxOn_symmUnitNonnegSet`,
  `Matrix.eq_zero_or_eq_one_of_isMaxOn_zeroDiagSymmUnitNonnegSet`,
  `Matrix.exists_simpleGraph_adjMatrix_eq_of_isMaxOn_zeroDiagSymmUnitNonnegSet`.
- **Small-order & sharpness**: `Matrix.realSpectralSpread_le_of_card_le_three`,
  `Matrix.realSpectralSpread_fin_three_eq_two_mul_sqrt_three_iff`,
  `Matrix.not_realSpectralSpread_bound_without_nonneg`, `Matrix.not_lower_bound_fin_one`,
  `Matrix.not_isSymm_and_spread_lt_permMatrix_mul_same`.

## References

* Susie Lu, John Urschel, *On the Maximum Spread of Non-Negative Matrices*, arXiv:2508.05760
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix Kronecker

section SplitBlockRayleighHelper

private lemma split_filter_sum_sq_le {n k : ℕ} (P : Fin n → Prop) [DecidablePred P]
    (hcard : (Finset.univ.filter P).card ≤ k) (x : Fin n → ℝ) :
    (∑ i : Fin n with P i, x i) ^ 2 ≤ (k : ℝ) * ∑ i : Fin n with P i, x i ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.filter P) (fun _ ↦ (1 : ℝ)) x
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private lemma split_card_filter_lt_eq {n a : ℕ} (ha : a ≤ n) :
    ((Finset.univ.filter fun i : Fin n ↦ i.val < a).card : ℝ) = a := by
  have hmap : (Finset.univ : Finset (Fin a)).image (fun k : Fin a ↦ (⟨k.val, by omega⟩ : Fin n)) =
      Finset.univ.filter fun i : Fin n ↦ i.val < a := by
    ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ k.isLt, fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩⟩
  exact_mod_cast (by rw [← hmap, Finset.card_image_of_injective _ (fun _ _ h ↦
    Fin.ext (by simpa using congrArg Fin.val h)), Finset.card_fin] :
    (Finset.univ.filter fun i : Fin n ↦ i.val < a).card = a)

private lemma split_card_filter_ge_eq {n a : ℕ} (ha : a ≤ n) :
    ((Finset.univ.filter fun i : Fin n ↦ a ≤ i.val).card : ℝ) = (n - a : ℕ) := by
  have hsum : (Finset.univ.filter fun i : Fin n ↦ i.val < a).card +
      (Finset.univ.filter fun i : Fin n ↦ a ≤ i.val).card = n := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
      Nat.not_le.mpr h1 h2), show (Finset.univ.filter fun i : Fin n ↦ i.val < a) ∪
        (Finset.univ.filter fun i : Fin n ↦ a ≤ i.val) = Finset.univ from by
      ext i; simp [Nat.lt_or_ge], Finset.card_fin]
  have hs : (Finset.univ.filter fun i : Fin n ↦ i.val < a).card = a := by
    exact_mod_cast split_card_filter_lt_eq ha
  exact_mod_cast (by omega : (Finset.univ.filter fun i : Fin n ↦ a ≤ i.val).card = n - a)

private lemma split_param_mulVec_apply {n a : ℕ} (c : ℝ) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM_eq : ∀ i j : Fin n,
      M i j = if i.val < a ∨ j.val < a then (if i = j then 1 - c else 1) else 0)
    (x : Fin n → ℝ) (i : Fin n) :
    (M *ᵥ x) i = if i.val < a then
        (∑ j : Fin n with j.val < a, x j) + (∑ j : Fin n with a ≤ j.val, x j) - c * x i
      else ∑ j : Fin n with j.val < a, x j := by
  have hpart : ∑ j : Fin n, x j =
      (∑ j : Fin n with j.val < a, x j) + ∑ j : Fin n with a ≤ j.val, x j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.val < a)]
    congr 2; ext j; simp [not_lt]
  simp only [Matrix.mulVec, dotProduct]
  by_cases hi : i.val < a
  · simp only [hi, ↓reduceIte]
    have hrow : ∀ j : Fin n, M i j * x j = x j - if j = i then c * x i else 0 := fun j ↦ by
      rw [hM_eq i j]; simp only [hi, true_or, ↓reduceIte]
      by_cases hji : j = i
      · subst hji; simp; ring
      · simp [hji, Ne.symm hji]
    simp_rw [hrow, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hpart]
  · simp only [hi, ↓reduceIte]
    have hrow : ∀ j : Fin n, M i j * x j = if j.val < a then x j else 0 := fun j ↦ by
      rw [hM_eq i j]; by_cases hj : j.val < a
      · have hne : i ≠ j := fun h ↦ hi (h ▸ hj); simp [hi, hj, hne]
      · simp [hi, hj]
    simp_rw [hrow, Finset.sum_filter]

private lemma split_param_realSpectralSpread {n a : ℕ} (ha : 1 ≤ a) (han : a < n) (c : ℝ)
    (_hc0 : 0 ≤ c) (hc1 : c ≤ 1) {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (hM_eq : ∀ i j : Fin n,
      M i j = if i.val < a ∨ j.val < a then (if i = j then 1 - c else 1) else 0) :
    M.realSpectralSpread = Real.sqrt (((a : ℝ) - c) ^ 2 + 4 * (a : ℝ) * (n - a : ℕ)) := by
  let b := n - a; have hb_pos : 1 ≤ b := by omega
  have haR_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hbR_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb_pos
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let disc : ℝ := ((a : ℝ) - c) ^ 2 + 4 * (a : ℝ) * (b : ℝ)
  have hdisc_pos : 0 < disc := by
    dsimp [disc]; linarith [sq_nonneg ((a : ℝ) - c), show (0 : ℝ) < 4 * a * b by positivity]
  let Δ := Real.sqrt disc; have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr hdisc_pos
  have hΔ_sq : Δ ^ 2 = disc := Real.sq_sqrt hdisc_pos.le
  let lPlus := (((a : ℝ) - c) + Δ) / 2; let lMinus := (((a : ℝ) - c) - Δ) / 2
  have hl_eq : ∀ lam ∈ ({lPlus, lMinus} : Set ℝ),
      lam * (lam + c) = (a : ℝ) * lam + (a : ℝ) * (b : ℝ) := by
    rintro lam (rfl | rfl) <;> [dsimp [lPlus]; dsimp [lMinus]] <;> linear_combination hΔ_sq / 4
  have habs_lt : |(a : ℝ) - c| < Δ := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hΔ_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by
      rw [hΔ_sq]; dsimp [disc]; linarith [show (0 : ℝ) < 4 * a * b by positivity])
  have hlPlus_pos : 0 < lPlus := by have := (abs_lt.mp habs_lt).1; dsimp [lPlus]; linarith
  have hlMinus_neg : lMinus < 0 := by have := (abs_lt.mp habs_lt).2; dsimp [lMinus]; linarith
  have hlMinus_add_b : 0 ≤ lMinus + (b : ℝ) := by
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb_pos
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hle : Δ ≤ (a : ℝ) - c + 2 * (b : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by dsimp [disc]; nlinarith⟩
    dsimp [lMinus]; linarith
  have hcard_lt : (Finset.univ.filter fun i : Fin n ↦ i.val < a).card ≤ a := by
    exact_mod_cast (split_card_filter_lt_eq han.le).le
  have hcard_ge : (Finset.univ.filter fun i : Fin n ↦ a ≤ i.val).card ≤ b := by
    exact_mod_cast (split_card_filter_ge_eq han.le).le
  have hray_id : ∀ (lam : ℝ) (x : Fin n → ℝ), lam * (lam + c) = (a : ℝ) * lam + (a : ℝ) * (b : ℝ) →
      (b : ℝ) * lam * (lam * (x ⬝ᵥ x) - x ⬝ᵥ (M *ᵥ x)) =
        (b : ℝ) * (lam + (b : ℝ)) * ((a : ℝ) * (∑ i : Fin n with i.val < a, x i ^ 2) -
          (∑ i : Fin n with i.val < a, x i) ^ 2) +
        lam ^ 2 * ((b : ℝ) * (∑ i : Fin n with a ≤ i.val, x i ^ 2) -
          (∑ i : Fin n with a ≤ i.val, x i) ^ 2) +
        ((b : ℝ) * (∑ i : Fin n with i.val < a, x i) -
          lam * (∑ i : Fin n with a ≤ i.val, x i)) ^ 2 := fun lam x hlam ↦ by
    have hpart (f : Fin n → ℝ) :
        ∑ i : Fin n, f i = (∑ i : Fin n with i.val < a, f i) + ∑ i : Fin n with a ≤ i.val, f i := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.val < a)]
      congr 2; ext i; simp [not_lt]
    set S := ∑ i : Fin n with i.val < a, x i; set T := ∑ i : Fin n with a ≤ i.val, x i
    set P := ∑ i : Fin n with i.val < a, x i ^ 2; set Q := ∑ i : Fin n with a ≤ i.val, x i ^ 2
    have hxx : x ⬝ᵥ x = P + Q := by
      simp only [dotProduct]; rw [hpart (fun i ↦ x i * x i)]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ (sq (x i)).symm
    have hq : x ⬝ᵥ (M *ᵥ x) = S ^ 2 + 2 * S * T - c * P := by
      simp only [dotProduct]; rw [hpart (fun i ↦ x i * (M *ᵥ x) i)]
      have h1 : (∑ i : Fin n with i.val < a, x i * (M *ᵥ x) i) = S * (S + T) - c * P := by
        rw [show (∑ i : Fin n with i.val < a, x i * (M *ᵥ x) i) =
            ∑ i : Fin n with i.val < a, (x i * (S + T) - c * x i ^ 2) from
          Finset.sum_congr rfl fun i hi ↦ by
            have hmv := split_param_mulVec_apply c hM_eq x i
            simp only [(Finset.mem_filter.mp hi).2, ↓reduceIte] at hmv; rw [hmv]; ring,
          Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      have h2 : (∑ i : Fin n with a ≤ i.val, x i * (M *ᵥ x) i) = T * S := by
        rw [show (∑ i : Fin n with a ≤ i.val, x i * (M *ᵥ x) i) =
            ∑ i : Fin n with a ≤ i.val, x i * S from
          Finset.sum_congr rfl fun i hi ↦ by
            have hmv := split_param_mulVec_apply c hM_eq x i
            simp only [not_lt.mpr (Finset.mem_filter.mp hi).2, ↓reduceIte] at hmv; rw [hmv],
          ← Finset.sum_mul]
      rw [h1, h2]; ring
    rw [hxx, hq]; linear_combination (b : ℝ) * P * hlam
  have hray_bd : ∀ lam : ℝ, lam * (lam + c) = (a : ℝ) * lam + (a : ℝ) * (b : ℝ) →
      0 ≤ lam + (b : ℝ) → ∀ x : Fin n → ℝ,
      0 ≤ (b : ℝ) * lam * (lam * (x ⬝ᵥ x) - x ⬝ᵥ (M *ᵥ x)) := fun lam hlam hlb x ↦ by
    rw [hray_id lam x hlam]
    have t1 := mul_nonneg (mul_nonneg hbR_pos.le hlb)
      (sub_nonneg.mpr (split_filter_sum_sq_le (fun i : Fin n ↦ i.val < a) hcard_lt x))
    have t2 := mul_nonneg (sq_nonneg lam)
      (sub_nonneg.mpr (split_filter_sum_sq_le (fun i : Fin n ↦ a ≤ i.val) hcard_ge x))
    linarith [sq_nonneg ((b : ℝ) * (∑ i : Fin n with i.val < a, x i) -
      lam * (∑ i : Fin n with a ≤ i.val, x i))]
  have hmax_le : hM.maxEigenvalue ≤ lPlus := hM.maxEigenvalue_le_of_forall_le_dotProduct fun x ↦ by
    nlinarith [mul_pos hbR_pos hlPlus_pos, hray_bd lPlus (hl_eq lPlus (Or.inl rfl)) (by linarith) x]
  have hmin_ge : lMinus ≤ hM.minEigenvalue := hM.le_minEigenvalue_of_forall_dotProduct_le fun x ↦ by
    nlinarith [mul_neg_of_pos_of_neg hbR_pos hlMinus_neg,
      hray_bd lMinus (hl_eq lMinus (Or.inr rfl)) hlMinus_add_b x]
  have heig : ∀ lam ∈ ({lPlus, lMinus} : Set ℝ),
      lam ∈ Set.Icc hM.minEigenvalue hM.maxEigenvalue := fun lam hmem ↦ by
    have hlam := hl_eq lam hmem; let v : Fin n → ℝ := fun i ↦ if i.val < a then lam else (a : ℝ)
    have hv_ne : v ≠ 0 := fun h0 ↦ haR_pos.ne' (by simpa [v] using congrFun h0 ⟨a, han⟩)
    have hMv : M *ᵥ v = lam • v := by
      ext i
      rw [split_param_mulVec_apply c hM_eq v i,
        show (∑ j : Fin n with j.val < a, v j) = (a : ℝ) * lam by
          rw [show (∑ j : Fin n with j.val < a, v j) = ∑ _j : Fin n with _j.val < a, lam from
            Finset.sum_congr rfl fun j hj ↦ by simp [v, (Finset.mem_filter.mp hj).2],
            Finset.sum_const, nsmul_eq_mul, split_card_filter_lt_eq han.le],
        show (∑ j : Fin n with a ≤ j.val, v j) = (b : ℝ) * (a : ℝ) by
          rw [show (∑ j : Fin n with a ≤ j.val, v j) = ∑ _j : Fin n with a ≤ _j.val, (a : ℝ) from
            Finset.sum_congr rfl fun j hj ↦ by simp [v, not_lt.mpr (Finset.mem_filter.mp hj).2],
            Finset.sum_const, nsmul_eq_mul, split_card_filter_ge_eq han.le],
        Pi.smul_apply, smul_eq_mul]
      by_cases hi : i.val < a <;> simp only [v, hi, ↓reduceIte] <;>
        [linear_combination hlam.symm; ring]
    exact hM.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne hMv
  rw [hM.realSpectralSpread_eq_maxEigenvalue_sub_minEigenvalue,
    le_antisymm hmax_le (heig lPlus (Or.inl rfl)).2,
    le_antisymm (heig lMinus (Or.inr rfl)).1 hmin_ge]
  change ((((a : ℝ) - c) + Δ) / 2) - (((a : ℝ) - c) - Δ) / 2 = Δ; ring

end SplitBlockRayleighHelper

/-! ### 1. Undirected Graph Spread and Canonical Split Graph `K_{⌊2n/3⌋} ∨ K̄_{⌈n/3⌉}` -/

namespace SimpleGraph

section GraphSpread

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The **adjacency spectral spread** `s(G)` of a finite simple graph `G`. -/
noncomputable def graphSpread (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (G.adjMatrix ℝ).realSpectralSpread

/-- Definitional unfolding of `SimpleGraph.graphSpread`. -/
theorem graphSpread_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.graphSpread = (G.adjMatrix ℝ).realSpectralSpread := rfl

/-- The spectral spread of any finite simple graph is nonnegative. -/
theorem graphSpread_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] : 0 ≤ G.graphSpread :=
  (G.adjMatrix ℝ).realSpectralSpread_nonneg

/-- The edgeless graph `⊥` on any finite vertex type has spectral spread `0`. -/
@[simp] theorem graphSpread_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).graphSpread = 0 := by
  rw [graphSpread_def, show (⊥ : SimpleGraph V).adjMatrix ℝ = 0 by ext i j; simp [adjMatrix_apply],
    Matrix.realSpectralSpread_zero]

/-- On an at-most-one-vertex type, every simple graph has spectral spread `0`. -/
@[simp] theorem graphSpread_of_subsingleton [Subsingleton V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.graphSpread = 0 := (G.adjMatrix ℝ).realSpectralSpread_of_subsingleton

/-- Isomorphic finite simple graphs have equal spectral spreads. -/
theorem Iso.graphSpread_eq {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.graphSpread = H.graphSpread := by
  rw [graphSpread_def, graphSpread_def, ← e.reindex_adjMatrix ℝ, Matrix.realSpectralSpread_reindex]

/-- Extremal-eigenvalue formula `G.graphSpread = λ_max(A(G)) - λ_min(A(G))`. -/
theorem graphSpread_eq_maxEigenvalue_sub_minEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.graphSpread = (G.isSymm_adjMatrix (α := ℝ)).maxEigenvalue -
      (G.isSymm_adjMatrix (α := ℝ)).minEigenvalue :=
  (G.isSymm_adjMatrix (α := ℝ)).realSpectralSpread_eq_maxEigenvalue_sub_minEigenvalue

end GraphSpread

section SplitGraph

/-- The canonical extremal **split graph** `K_{⌊2n/3⌋} ∨ K̄_{⌈n/3⌉}` on `Fin n`. -/
def splitCliqueIndepJoin (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ (u.val < 2 * n / 3 ∨ v.val < 2 * n / 3)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Computable decidability of adjacency in `SimpleGraph.splitCliqueIndepJoin n`. -/
instance instDecidableRelSplitCliqueIndepJoinAdj (n : ℕ) :
    DecidableRel (splitCliqueIndepJoin n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ (u.val < 2 * n / 3 ∨ v.val < 2 * n / 3)))

/-- Definitional unfolding of `SimpleGraph.splitCliqueIndepJoin`. -/
theorem splitCliqueIndepJoin_def (n : ℕ) : (splitCliqueIndepJoin n).Adj =
    fun u v ↦ u ≠ v ∧ (u.val < 2 * n / 3 ∨ v.val < 2 * n / 3) := rfl

/-- Adjacency characterization in `SimpleGraph.splitCliqueIndepJoin n`. -/
@[simp, grind =] theorem splitCliqueIndepJoin_adj (n : ℕ) (u v : Fin n) :
    (splitCliqueIndepJoin n).Adj u v ↔ u ≠ v ∧ (u.val < 2 * n / 3 ∨ v.val < 2 * n / 3) :=
  Iff.rfl

/-- Canonical graph isomorphism between `SimpleGraph.splitCliqueIndepJoin n` and
`(⊤ : SimpleGraph (Fin (2 * n / 3))).join (⊥ : SimpleGraph (Fin (n - 2 * n / 3)))`. -/
def splitCliqueIndepJoinIsoJoin (n : ℕ) :
    splitCliqueIndepJoin n ≃g
      (⊤ : SimpleGraph (Fin (2 * n / 3))).join (⊥ : SimpleGraph (Fin (n - 2 * n / 3))) where
  toFun u := if h : u.val < 2 * n / 3 then Sum.inl ⟨u.val, h⟩
    else Sum.inr ⟨u.val - 2 * n / 3, by omega⟩
  invFun | .inl i => ⟨i.val, by omega⟩ | .inr j => ⟨2 * n / 3 + j.val, by omega⟩
  left_inv u := by
    by_cases h : u.val < 2 * n / 3 <;> [simp [h]; (simp only [h, ↓reduceDIte]; ext; dsimp; omega)]
  right_inv x := by
    rcases x with i | j
    · simp [i.isLt]
    · simp [show ¬ 2 * n / 3 + j.val < 2 * n / 3 by omega]
  map_rel_iff' {u v} := by
    by_cases hu : u.val < 2 * n / 3 <;> by_cases hv : v.val < 2 * n / 3
    · simp [hu, hv, Fin.ext_iff]
    · simp only [Equiv.coe_fn_mk, hu, hv, ↓reduceDIte, join_adj_inl_inr,
        splitCliqueIndepJoin_adj, ne_eq, true_or, and_true, true_iff]
      exact fun h ↦ absurd (congrArg Fin.val h ▸ hu) hv
    · simp only [Equiv.coe_fn_mk, hu, hv, ↓reduceDIte, join_adj_inr_inl,
        splitCliqueIndepJoin_adj, ne_eq, or_true, and_true, true_iff]
      exact fun h ↦ absurd ((congrArg Fin.val h).symm ▸ hv) hu
    · simp [hu, hv]

open scoped Polynomial in
/-- Monic adjacency characteristic polynomial of `SimpleGraph.splitCliqueIndepJoin n`
for `2 ≤ n`. -/
theorem charpoly_adjMatrix_splitCliqueIndepJoin {n : ℕ} (hn : 2 ≤ n) (R : Type*) [CommRing R] :
    ((splitCliqueIndepJoin n).adjMatrix R).charpoly =
      (Polynomial.X + 1) ^ (2 * n / 3 - 1) * Polynomial.X ^ (n - 2 * n / 3 - 1) *
        (Polynomial.X ^ 2 - (((2 * n / 3 : ℕ) : R[X]) - 1) * Polynomial.X -
          ((2 * n / 3 : ℕ) : R[X]) * ((n - 2 * n / 3 : ℕ) : R[X])) := by
  let a := 2 * n / 3; let b := n - 2 * n / 3
  have h1 : 1 ≤ a := by simp only [a]; omega
  have h2 : 1 ≤ b := by simp only [b]; omega
  have : Nonempty (Fin a) := ⟨⟨0, h1⟩⟩; have : Nonempty (Fin b) := ⟨⟨0, h2⟩⟩
  rw [(splitCliqueIndepJoinIsoJoin n).charpoly_adjMatrix_eq R, charpoly_adjMatrix_join_top_left,
    charpoly_adjMatrix_bot]
  have hneg : (-1 : R[X]) ^ b * (-1 : R[X]) ^ b = 1 := by
    rw [← pow_add, show b + b = 2 * b by ring, pow_mul, neg_one_sq, one_pow]
  have hcompl : (((⊥ : SimpleGraph (Fin b))ᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1) =
      (-1 : R[X]) ^ b * ((Polynomial.X + (b : R[X])) * Polynomial.X ^ (b - 1)) := by
    rw [show ((⊥ : SimpleGraph (Fin b))ᶜ.adjMatrix R).charpoly =
        ((⊤ : SimpleGraph (Fin b)).adjMatrix R).charpoly by congr 2; ext i j; simp [compl_bot],
      charpoly_adjMatrix_top, Fintype.card_fin, Nat.cast_sub h2, Nat.cast_one]
    simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.add_comp,
      Polynomial.X_comp, Polynomial.natCast_comp, Polynomial.one_comp,
      show (-Polynomial.X - 1 + 1 : R[X]) = -Polynomial.X by ring,
      show (-Polynomial.X - 1 - ((b : R[X]) - 1)) = -(Polynomial.X + (b : R[X])) by ring,
      neg_pow (Polynomial.X : R[X])]
    have hsign : (-1 : R[X]) ^ b * (-1 : R[X]) ^ (b - 1) = -1 := by
      rw [← pow_add, show b + (b - 1) = 2 * (b - 1) + 1 by omega, pow_add, pow_mul, neg_one_sq,
        one_pow, one_mul, pow_one]
    calc -(Polynomial.X + (b : R[X])) * ((-1 : R[X]) ^ (b - 1) * Polynomial.X ^ (b - 1))
        = ((-1 : R[X]) ^ b * (-1 : R[X]) ^ b) * (-(Polynomial.X + (b : R[X])) *
            ((-1 : R[X]) ^ (b - 1) * Polynomial.X ^ (b - 1))) := by rw [hneg, one_mul]
      _ = (-1 : R[X]) ^ b * (-((-1 : R[X]) ^ b * (-1 : R[X]) ^ (b - 1)) *
            ((Polynomial.X + (b : R[X])) * Polynomial.X ^ (b - 1))) := by ring
      _ = _ := by rw [hsign]; ring
  rw [hcompl]; simp only [Fintype.card_fin]
  rw [show (Polynomial.X : R[X]) ^ b = Polynomial.X * Polynomial.X ^ (b - 1) by
    rw [← pow_succ', Nat.sub_add_cancel h2]]
  calc (Polynomial.X + 1) ^ (a - 1) * ((Polynomial.X + 1) * (Polynomial.X *
          Polynomial.X ^ (b - 1)) - (a : R[X]) * (-1 : R[X]) ^ b *
            ((-1 : R[X]) ^ b * ((Polynomial.X + (b : R[X])) * Polynomial.X ^ (b - 1))))
      = (Polynomial.X + 1) ^ (a - 1) * ((Polynomial.X + 1) * (Polynomial.X *
          Polynomial.X ^ (b - 1)) - (a : R[X]) * ((-1 : R[X]) ^ b * (-1 : R[X]) ^ b) *
            ((Polynomial.X + (b : R[X])) * Polynomial.X ^ (b - 1))) := by ring
    _ = _ := by rw [hneg]; ring

open scoped Matrix.Norms.Elementwise in
/-- For `2 ≤ n`, the entrywise supremum norm of `(splitCliqueIndepJoin n).adjMatrix ℝ` is `1`. -/
theorem norm_adjMatrix_splitCliqueIndepJoin {n : ℕ} (hn : 2 ≤ n) :
    ‖(splitCliqueIndepJoin n).adjMatrix ℝ‖ = 1 :=
  le_antisymm (Matrix.norm_le_iff zero_le_one |>.mpr fun i j ↦ by
    simp only [adjMatrix_apply]; split_ifs <;> norm_num) (by
    have hadj : (splitCliqueIndepJoin n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ :=
      ⟨by intro h; have := congrArg Fin.val h; norm_num at this,
       Or.inl (by change 0 < 2 * n / 3; omega)⟩
    have hval : (splitCliqueIndepJoin n).adjMatrix ℝ ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 := by
      rw [adjMatrix_apply, ite_eq_left_of_eq_true _ _ (eq_true hadj)]
    exact (by rw [hval]; norm_num : ‖(splitCliqueIndepJoin n).adjMatrix ℝ ⟨0, _⟩ ⟨1, _⟩‖ = 1) ▸
      Matrix.norm_apply_le_norm _)

/-- Exact spectral spread of `SimpleGraph.splitCliqueIndepJoin n` for `2 ≤ n`. -/
theorem graphSpread_splitCliqueIndepJoin {n : ℕ} (hn : 2 ≤ n) :
    (splitCliqueIndepJoin n).graphSpread =
      Real.sqrt ((((2 * n / 3 : ℕ) : ℝ) - 1) ^ 2 +
        4 * (2 * n / 3 : ℕ) * (n - 2 * n / 3 : ℕ)) := by
  rw [graphSpread_def]
  refine split_param_realSpectralSpread (a := 2 * n / 3) (by omega) (by omega) 1 zero_le_one le_rfl
    ((splitCliqueIndepJoin n).isSymm_adjMatrix (α := ℝ)) fun i j ↦ by
      simp only [adjMatrix_apply, splitCliqueIndepJoin_adj]
      by_cases h : i.val < 2 * n / 3 ∨ j.val < 2 * n / 3
      · by_cases hij : i = j <;> simp [h, hij]
      · simp [h]

/-- Strict lower bound `(2 * n - 1) / √3 < (splitCliqueIndepJoin n).graphSpread` for `1 < n`. -/
theorem div_sqrt_three_lt_graphSpread_splitCliqueIndepJoin {n : ℕ} (hn : 1 < n) :
    (2 * (n : ℝ) - 1) / Real.sqrt 3 < (splitCliqueIndepJoin n).graphSpread := by
  rw [graphSpread_splitCliqueIndepJoin hn]
  set a := 2 * n / 3; set b := n - a; have ha_le : a ≤ n := by simp only [a]; omega
  let r : ℤ := 3 * (a : ℤ) - 2 * (n : ℤ) + 1; have hr_bd : -1 ≤ r ∧ r ≤ 1 := by dsimp [r]; omega
  have hr_sq : (r : ℝ) ^ 2 ≤ 1 := by
    have : (-1 : ℝ) ≤ r ∧ (r : ℝ) ≤ 1 := ⟨by exact_mod_cast hr_bd.1, by exact_mod_cast hr_bd.2⟩
    nlinarith
  have hid : 3 * (((a : ℝ) - 1) ^ 2 + 4 * (a : ℝ) * (b : ℝ)) - (2 * (n : ℝ) - 1) ^ 2 =
      3 - (r : ℝ) ^ 2 := by
    rw [show (b : ℝ) = (n : ℝ) - (a : ℝ) from by rw [← Nat.cast_sub ha_le],
      show (r : ℝ) = 3 * (a : ℝ) - 2 * (n : ℝ) + 1 by push_cast [r]; ring]; ring
  rw [← Real.sqrt_sq (div_nonneg (by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn])
    (Real.sqrt_nonneg _))]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (by
    rw [div_pow, Real.sq_sqrt (by norm_num), div_lt_iff₀ (by norm_num)]; linarith)

/-- Weak lower bound `(2 * n - 1) / √3 ≤ (splitCliqueIndepJoin n).graphSpread` for `1 < n`. -/
theorem div_sqrt_three_le_graphSpread_splitCliqueIndepJoin {n : ℕ} (hn : 1 < n) :
    (2 * (n : ℝ) - 1) / Real.sqrt 3 ≤ (splitCliqueIndepJoin n).graphSpread :=
  (div_sqrt_three_lt_graphSpread_splitCliqueIndepJoin hn).le

end SplitGraph

end SimpleGraph

/-! ### 2. Looped Split Matrices `K_a^∘ ∨ K̄_{n-a}` and `breenBlockThree ⊗ₖ J_k` -/

namespace Matrix

section LoopedSplitMatrix

/-- The $n \times n$ **looped split matrix** $K_a^\circ \vee \overline{K}_{n-a}$. -/
noncomputable def loopedSplitMatrix (n a : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i.val < a ∨ j.val < a then 1 else 0

/-- Definitional unfolding of `Matrix.loopedSplitMatrix`. -/
theorem loopedSplitMatrix_def (n a : ℕ) :
    loopedSplitMatrix n a = Matrix.of fun i j ↦ if i.val < a ∨ j.val < a then 1 else 0 := rfl

/-- Entry formula for `Matrix.loopedSplitMatrix`. -/
@[simp, grind =] theorem loopedSplitMatrix_apply (n a : ℕ) (i j : Fin n) :
    loopedSplitMatrix n a i j = if i.val < a ∨ j.val < a then 1 else 0 := rfl

/-- Symmetry of `Matrix.loopedSplitMatrix n a`. -/
theorem isSymm_loopedSplitMatrix (n a : ℕ) : (loopedSplitMatrix n a).IsSymm := by
  ext i j; simp [loopedSplitMatrix_apply, or_comm]

/-- Entrywise nonnegativity of `Matrix.loopedSplitMatrix n a`. -/
theorem loopedSplitMatrix_nonneg (n a : ℕ) (i j : Fin n) : 0 ≤ loopedSplitMatrix n a i j := by
  simp only [loopedSplitMatrix_apply]; split_ifs <;> norm_num

/-- Every entry of `Matrix.loopedSplitMatrix n a` is `0` or `1`. -/
theorem loopedSplitMatrix_eq_zero_or_one (n a : ℕ) (i j : Fin n) :
    loopedSplitMatrix n a i j = 0 ∨ loopedSplitMatrix n a i j = 1 := by
  simp only [loopedSplitMatrix_apply]; split_ifs <;> simp

open scoped Matrix.Norms.Elementwise in
/-- When `1 ≤ n` and `1 ≤ a`, `‖loopedSplitMatrix n a‖ = 1`. -/
theorem norm_loopedSplitMatrix {n a : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) :
    ‖loopedSplitMatrix n a‖ = 1 := by
  refine le_antisymm (Matrix.norm_le_iff zero_le_one |>.mpr fun i j ↦ by
    simp only [loopedSplitMatrix_apply]; split_ifs <;> norm_num) ?_
  have ha0 : 0 < a := ha
  exact (by simp [loopedSplitMatrix_apply, ha0] : ‖loopedSplitMatrix n a ⟨0, hn⟩ ⟨0, hn⟩‖ = 1) ▸
    Matrix.norm_apply_le_norm (loopedSplitMatrix n a)

/-- Exact spectral spread of `Matrix.loopedSplitMatrix n a` for `1 ≤ a < n`. -/
theorem realSpectralSpread_loopedSplitMatrix {n a : ℕ} (ha : 1 ≤ a) (han : a < n) :
    (loopedSplitMatrix n a).realSpectralSpread =
      Real.sqrt ((a : ℝ) ^ 2 + 4 * (a : ℝ) * (n - a : ℕ)) := by
  simpa only [sub_zero] using split_param_realSpectralSpread ha han 0 le_rfl zero_le_one
    (isSymm_loopedSplitMatrix n a) fun i j ↦ by simp only [loopedSplitMatrix_apply, sub_zero,
      ite_self]

end LoopedSplitMatrix

section BreenBlockAndKronecker

/-- The canonical $3 \times 3$ extremal symmetric nonnegative matrix `loopedSplitMatrix 3 2`. -/
noncomputable def breenBlockThree : Matrix (Fin 3) (Fin 3) ℝ := loopedSplitMatrix 3 2

/-- Definitional unfolding of `Matrix.breenBlockThree`. -/
theorem breenBlockThree_def : breenBlockThree = loopedSplitMatrix 3 2 := rfl

/-- Explicit $3 \times 3$ matrix representation of `Matrix.breenBlockThree`. -/
theorem breenBlockThree_eq_of :
    breenBlockThree = Matrix.of ![![1, 1, 1], ![1, 1, 1], ![1, 1, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [breenBlockThree_def, loopedSplitMatrix_apply]

/-- Symmetry of `Matrix.breenBlockThree`. -/
theorem isSymm_breenBlockThree : breenBlockThree.IsSymm := isSymm_loopedSplitMatrix 3 2

/-- Entrywise nonnegativity of `Matrix.breenBlockThree`. -/
theorem breenBlockThree_nonneg (i j : Fin 3) : 0 ≤ breenBlockThree i j :=
  loopedSplitMatrix_nonneg 3 2 i j

open scoped Matrix.Norms.Elementwise in
/-- The entrywise supremum norm of `Matrix.breenBlockThree` is `1`. -/
theorem norm_breenBlockThree : ‖breenBlockThree‖ = 1 :=
  norm_loopedSplitMatrix (by norm_num) (by norm_num)

/-- Exact spectral spread of `Matrix.breenBlockThree`: `2 * Real.sqrt 3`. -/
theorem realSpectralSpread_breenBlockThree :
    breenBlockThree.realSpectralSpread = 2 * Real.sqrt 3 := by
  rw [breenBlockThree_def, realSpectralSpread_loopedSplitMatrix (by norm_num) (by norm_num)]
  norm_num; rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

/-- Exact spectral spread of `loopedSplitMatrix (3 * k) (2 * k)` for `1 ≤ k`. -/
theorem realSpectralSpread_loopedSplitMatrix_three_mul {k : ℕ} (hk : 1 ≤ k) :
    (loopedSplitMatrix (3 * k) (2 * k)).realSpectralSpread = 2 * (3 * k : ℝ) / Real.sqrt 3 := by
  have hsq : ((2 * k : ℕ) : ℝ) ^ 2 + 4 * ((2 * k : ℕ) : ℝ) * (k : ℝ) =
      (2 * (3 * k : ℝ) / Real.sqrt 3) ^ 2 := by
    push_cast; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  rw [realSpectralSpread_loopedSplitMatrix (by omega) (by omega), show 3 * k - 2 * k = k by omega,
    hsq, Real.sqrt_sq (by positivity)]

/-- Explicit row-block bijection `Fin 3 × Fin k ≃ Fin (3 * k)`. -/
def breenKroneckerEquiv (k : ℕ) : Fin 3 × Fin k ≃ Fin (3 * k) where
  toFun p := ⟨k * p.1.val + p.2.val, by nlinarith [p.1.isLt, p.2.isLt]⟩
  invFun x := (⟨x.val / k, Nat.div_lt_of_lt_mul (by have := x.isLt; omega)⟩,
    ⟨x.val % k, Nat.mod_lt x.val (by have := x.isLt; omega)⟩)
  left_inv p := by
    rcases p with ⟨i, j⟩; have hk : 0 < k := by have := j.isLt; omega
    ext <;> simp only <;> [rw [Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, add_zero];
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]]
  right_inv x := by ext; exact Nat.div_add_mod x.val k

/-- Evaluation formula for `Matrix.breenKroneckerEquiv`. -/
@[simp] theorem breenKroneckerEquiv_apply (k : ℕ) (i : Fin 3) (j : Fin k) :
    (breenKroneckerEquiv k (i, j)).val = k * i.val + j.val := rfl

/-- First coordinate of the inverse `(breenKroneckerEquiv k).symm`. -/
@[simp] theorem breenKroneckerEquiv_symm_fst (k : ℕ) (x : Fin (3 * k)) :
    ((breenKroneckerEquiv k).symm x).1.val = x.val / k := rfl

/-- Second coordinate of the inverse `(breenKroneckerEquiv k).symm`. -/
@[simp] theorem breenKroneckerEquiv_symm_snd (k : ℕ) (x : Fin (3 * k)) :
    ((breenKroneckerEquiv k).symm x).2.val = x.val % k := rfl

/-- Reindexing `breenBlockThree ⊗ₖ Matrix.of (fun _ _ : Fin k ↦ (1 : ℝ))` along
`breenKroneckerEquiv k` yields `loopedSplitMatrix (3 * k) (2 * k)`. -/
theorem reindex_breenKroneckerEquiv_breenBlockThree_kronecker (k : ℕ) :
    Matrix.reindex (breenKroneckerEquiv k) (breenKroneckerEquiv k)
        (breenBlockThree ⊗ₖ Matrix.of (fun _ _ : Fin k ↦ (1 : ℝ))) =
      loopedSplitMatrix (3 * k) (2 * k) := by
  ext x y; simp only [reindex_apply, submatrix_apply, kroneckerMap_apply, of_apply, mul_one,
    breenBlockThree_def, loopedSplitMatrix_apply, breenKroneckerEquiv_symm_fst,
    Nat.div_lt_iff_lt_mul (by have := x.isLt; omega : 0 < k)]

/-- Exact spectral spread of `breenBlockThree ⊗ₖ J_k` for `1 ≤ k`: `2 * (3 * k) / √3`. -/
theorem realSpectralSpread_breenBlockThree_kronecker {k : ℕ} (hk : 1 ≤ k) :
    (breenBlockThree ⊗ₖ Matrix.of (fun _ _ : Fin k ↦ (1 : ℝ))).realSpectralSpread =
      2 * (3 * k : ℝ) / Real.sqrt 3 := by
  rw [← realSpectralSpread_reindex (breenKroneckerEquiv k),
    reindex_breenKroneckerEquiv_breenBlockThree_kronecker,
    realSpectralSpread_loopedSplitMatrix_three_mul hk]

end BreenBlockAndKronecker

end Matrix

/-! ### 3. Compactness, Maximizer Existence, `(0, 1)`-Rigidity, and Constructive Lower Bound -/

namespace Matrix

section CompactnessAndRigidity

open scoped Matrix.Norms.Elementwise

/-- Real symmetric entrywise nonnegative matrices with entrywise supremum norm `1`. -/
def symmUnitNonnegSet (n : Type*) [Fintype n] : Set (Matrix n n ℝ) :=
  {A | A.IsSymm ∧ (∀ i j, 0 ≤ A i j) ∧ ‖A‖ = 1}

/-- Definitional unfolding of `Matrix.symmUnitNonnegSet`. -/
theorem symmUnitNonnegSet_def (n : Type*) [Fintype n] :
    symmUnitNonnegSet n = {A | A.IsSymm ∧ (∀ i j, 0 ≤ A i j) ∧ ‖A‖ = 1} := rfl

/-- Membership characterization for `Matrix.symmUnitNonnegSet`. -/
@[simp, grind =] theorem mem_symmUnitNonnegSet_iff {n : Type*} [Fintype n] {A : Matrix n n ℝ} :
    A ∈ symmUnitNonnegSet n ↔ A.IsSymm ∧ (∀ i j, 0 ≤ A i j) ∧ ‖A‖ = 1 := Iff.rfl

/-- Real symmetric zero-diagonal entrywise nonnegative matrices with entrywise supremum norm `1`. -/
def zeroDiagSymmUnitNonnegSet (n : Type*) [Fintype n] : Set (Matrix n n ℝ) :=
  {A | A.IsSymm ∧ (∀ i, A i i = 0) ∧ (∀ i j, 0 ≤ A i j) ∧ ‖A‖ = 1}

/-- Definitional unfolding of `Matrix.zeroDiagSymmUnitNonnegSet`. -/
theorem zeroDiagSymmUnitNonnegSet_def (n : Type*) [Fintype n] : zeroDiagSymmUnitNonnegSet n =
    {A | A.IsSymm ∧ (∀ i, A i i = 0) ∧ (∀ i j, 0 ≤ A i j) ∧ ‖A‖ = 1} := rfl

/-- Membership characterization for `Matrix.zeroDiagSymmUnitNonnegSet`. -/
@[simp, grind =] theorem mem_zeroDiagSymmUnitNonnegSet_iff {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} : A ∈ zeroDiagSymmUnitNonnegSet n ↔
      A.IsSymm ∧ (∀ i, A i i = 0) ∧ (∀ i j, 0 ≤ A i j) ∧ ‖A‖ = 1 := Iff.rfl

private lemma isClosed_entry_iInter {n : Type*} (f : n → n → Matrix n n ℝ → ℝ)
    (hf : ∀ i j, Continuous (f i j)) {S : Set ℝ} (hS : IsClosed S) :
    IsClosed {A : Matrix n n ℝ | ∀ i j, f i j A ∈ S} := by
  rw [show {A : Matrix n n ℝ | ∀ i j, f i j A ∈ S} = ⋂ i : n, ⋂ j : n, f i j ⁻¹' S by ext; simp]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ hS.preimage (hf i j)

/-- `Matrix.symmUnitNonnegSet n` is compact in `Matrix n n ℝ`. -/
theorem isCompact_symmUnitNonnegSet (n : Type*) [Fintype n] : IsCompact (symmUnitNonnegSet n) := by
  have hsub : symmUnitNonnegSet n ⊆ (Set.Icc (0 : ℝ) 1).matrix := fun A hA i j ↦
    ⟨hA.2.1 i j, (le_abs_self (A i j)).trans (by
      simpa only [Real.norm_eq_abs, hA.2.2] using Matrix.norm_apply_le_norm A (i := i) (j := j))⟩
  have hsym : IsClosed {A : Matrix n n ℝ | A.IsSymm} := by
    rw [show {A : Matrix n n ℝ | A.IsSymm} = {A | ∀ i j, A i j - A j i ∈ ({0} : Set ℝ)} by
      ext A; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, sub_eq_zero]
      exact ⟨fun h i j ↦ h.apply j i, fun h ↦ by ext i j; exact h j i⟩]
    exact isClosed_entry_iInter (fun i j A ↦ A i j - A j i)
      (fun i j ↦ (continuous_apply_apply i j).sub (continuous_apply_apply j i)) isClosed_singleton
  have hnn : IsClosed {A : Matrix n n ℝ | ∀ i j, 0 ≤ A i j} :=
    isClosed_entry_iInter (fun i j A ↦ A i j) continuous_apply_apply isClosed_Ici
  let _ : SeminormedAddCommGroup (Matrix n n ℝ) := Matrix.seminormedAddCommGroup
  exact isCompact_Icc.matrix.of_isClosed_subset (by
    rw [show symmUnitNonnegSet n = {A | A.IsSymm} ∩ {A | ∀ i j, 0 ≤ A i j} ∩ {A | ‖A‖ = 1} by
      ext A; simp only [Set.mem_inter_iff, mem_symmUnitNonnegSet_iff, Set.mem_ofPred_eq]; tauto]
    exact (hsym.inter hnn).inter (isClosed_singleton.preimage continuous_norm)) hsub

/-- `Matrix.zeroDiagSymmUnitNonnegSet n` is compact in `Matrix n n ℝ`. -/
theorem isCompact_zeroDiagSymmUnitNonnegSet (n : Type*) [Fintype n] :
    IsCompact (zeroDiagSymmUnitNonnegSet n) := by
  have hdiag : IsClosed {A : Matrix n n ℝ | ∀ i, A i i = 0} := by
    rw [show {A : Matrix n n ℝ | ∀ i, A i i = 0} = ⋂ i : n, (fun A : Matrix n n ℝ ↦ A i i) ⁻¹' {0}
      by ext; simp]
    exact isClosed_iInter fun i ↦ isClosed_singleton.preimage (continuous_apply_apply i i)
  exact (isCompact_symmUnitNonnegSet n).of_isClosed_subset (by
    rw [show zeroDiagSymmUnitNonnegSet n = symmUnitNonnegSet n ∩ {A | ∀ i, A i i = 0} by
      ext A; simp only [Set.mem_inter_iff, mem_zeroDiagSymmUnitNonnegSet_iff,
        mem_symmUnitNonnegSet_iff, Set.mem_ofPred_eq]; tauto]
    exact (isCompact_symmUnitNonnegSet n).isClosed.inter hdiag)
      (fun _ hA ↦ ⟨hA.1, hA.2.2.1, hA.2.2.2⟩)

/-- Existence of a maximizer of `Matrix.realSpectralSpread` on `Matrix.symmUnitNonnegSet n`. -/
theorem exists_isMaxOn_symmUnitNonnegSet (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n] :
    ∃ A ∈ symmUnitNonnegSet n, IsMaxOn realSpectralSpread (symmUnitNonnegSet n) A :=
  (isCompact_symmUnitNonnegSet n).exists_isMaxOn
    ⟨1, isSymm_one, fun i j ↦ by by_cases hij : i = j <;> simp [Matrix.one_apply, hij], by simp⟩
    (continuousOn_realSpectralSpread_isSymm.mono fun _ hA ↦ hA.1)

/-- Existence of a maximizer of `Matrix.realSpectralSpread` on
`Matrix.zeroDiagSymmUnitNonnegSet n`. -/
theorem exists_isMaxOn_zeroDiagSymmUnitNonnegSet (n : Type*) [Fintype n] [DecidableEq n]
    [Nontrivial n] :
    ∃ A ∈ zeroDiagSymmUnitNonnegSet n,
      IsMaxOn realSpectralSpread (zeroDiagSymmUnitNonnegSet n) A := by
  let G : SimpleGraph n := ⊤
  refine (isCompact_zeroDiagSymmUnitNonnegSet n).exists_isMaxOn
    ⟨G.adjMatrix ℝ, G.isSymm_adjMatrix (α := ℝ), fun i ↦ by simp [G], fun i j ↦ by
      simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num,
      le_antisymm (Matrix.norm_le_iff zero_le_one |>.mpr fun i j ↦ by
        simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num) ?_⟩
    (continuousOn_realSpectralSpread_isSymm.mono fun _ hA ↦ hA.1)
  obtain ⟨p, q, hpq⟩ := exists_pair_ne n
  exact (by simp [G, hpq] : ‖G.adjMatrix ℝ p q‖ = 1) ▸ Matrix.norm_apply_le_norm (G.adjMatrix ℝ)

/-- Constructive strict lower bound for any maximizer `A ∈ symmUnitNonnegSet n` when
`2 ≤ Fintype.card n`. -/
theorem constructive_lower_bound_lt_of_isMaxOn_symmUnitNonnegSet {n : Type*} [Fintype n]
    [DecidableEq n] (hn : 2 ≤ Fintype.card n) {A : Matrix n n ℝ}
    (hmax : IsMaxOn realSpectralSpread (symmUnitNonnegSet n) A) :
    2 * (Fintype.card n : ℝ) / Real.sqrt 3 -
        1 / (2 * Real.sqrt 3 * (Fintype.card n : ℝ)) < A.realSpectralSpread := by
  let m := Fintype.card n; let a := (2 * m + 1) / 3
  have ha_pos : 1 ≤ a := by simp only [a]; omega
  have ha_lt : a < m := by simp only [a]; omega
  let e : Fin m ≃ n := (Fintype.equivFin n).symm
  let B : Matrix n n ℝ := Matrix.reindex e e (loopedSplitMatrix m a)
  have hB_mem : B ∈ symmUnitNonnegSet n := by
    refine ⟨?_, fun i j ↦ loopedSplitMatrix_nonneg m a (e.symm i) (e.symm j), le_antisymm ?_ ?_⟩
    · ext i j; simp only [B, transpose_apply, reindex_apply, submatrix_apply,
        loopedSplitMatrix_apply, or_comm]
    · rw [Matrix.norm_le_iff zero_le_one]; intro i j
      simpa [B] using (Matrix.norm_apply_le_norm (loopedSplitMatrix m a)
        (i := e.symm i) (j := e.symm j)).trans_eq (norm_loopedSplitMatrix (by omega) ha_pos)
    · have ha0 : 0 < a := ha_pos
      exact (by simp [B, loopedSplitMatrix_apply, ha0] :
        ‖B (e ⟨0, by omega⟩) (e ⟨0, by omega⟩)‖ = 1) ▸ Matrix.norm_apply_le_norm B
  let r : ℤ := 3 * (a : ℤ) - 2 * (m : ℤ); have hr_bd : -1 ≤ r ∧ r ≤ 1 := by dsimp [r]; omega
  have hr_sq : (r : ℝ) ^ 2 ≤ 1 := by
    have : (-1 : ℝ) ≤ r ∧ (r : ℝ) ≤ 1 := ⟨by exact_mod_cast hr_bd.1, by exact_mod_cast hr_bd.2⟩
    nlinarith
  have hid : 3 * ((a : ℝ) ^ 2 + 4 * (a : ℝ) * (m - a : ℕ)) = 4 * (m : ℝ) ^ 2 - (r : ℝ) ^ 2 := by
    rw [Nat.cast_sub ha_lt.le, show (r : ℝ) = 3 * (a : ℝ) - 2 * (m : ℝ) by push_cast [r]; ring]
    ring
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hn
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq_lt : (2 * (m : ℝ) / Real.sqrt 3 - 1 / (2 * Real.sqrt 3 * (m : ℝ))) ^ 2 <
      (a : ℝ) ^ 2 + 4 * (a : ℝ) * (m - a : ℕ) := by
    have h1 : (2 * (m : ℝ) / Real.sqrt 3 - 1 / (2 * Real.sqrt 3 * (m : ℝ))) ^ 2 =
        (4 * (m : ℝ) ^ 2 - 2 + 1 / (4 * (m : ℝ) ^ 2)) / 3 := by
      field_simp; rw [Real.sq_sqrt (by norm_num)]; ring
    linarith [show (1 : ℝ) / (4 * (m : ℝ) ^ 2) < 1 by rw [div_lt_one (by positivity)]; nlinarith]
  have hlhs_pos : 0 ≤ 2 * (m : ℝ) / Real.sqrt 3 - 1 / (2 * Real.sqrt 3 * (m : ℝ)) := by
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) hs3_pos]
    calc 1 * Real.sqrt 3 ≤ (4 * (m : ℝ) ^ 2) * Real.sqrt 3 :=
          mul_le_mul_of_nonneg_right (by nlinarith) hs3_pos.le
      _ = 2 * (m : ℝ) * (2 * Real.sqrt 3 * (m : ℝ)) := by ring
  exact (by rw [realSpectralSpread_reindex e, realSpectralSpread_loopedSplitMatrix ha_pos ha_lt,
    ← Real.sqrt_sq hlhs_pos]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt :
    2 * (m : ℝ) / Real.sqrt 3 - 1 / (2 * Real.sqrt 3 * (m : ℝ)) < B.realSpectralSpread).trans_le
    (hmax hB_mem)

/-- Constructive weak lower bound for any maximizer `A ∈ symmUnitNonnegSet n` when
`2 ≤ Fintype.card n`. -/
theorem constructive_lower_bound_le_of_isMaxOn_symmUnitNonnegSet {n : Type*} [Fintype n]
    [DecidableEq n] (hn : 2 ≤ Fintype.card n) {A : Matrix n n ℝ}
    (hmax : IsMaxOn realSpectralSpread (symmUnitNonnegSet n) A) :
    2 * (Fintype.card n : ℝ) / Real.sqrt 3 -
        1 / (2 * Real.sqrt 3 * (Fintype.card n : ℝ)) ≤ A.realSpectralSpread :=
  (constructive_lower_bound_lt_of_isMaxOn_symmUnitNonnegSet hn hmax).le

private lemma maxEigenvalue_neg_eq_neg_minEigenvalue {n : Type*} [Fintype n] [Nonempty n]
    {B : Matrix n n ℝ} (hB : B.IsSymm) : hB.neg.maxEigenvalue = -hB.minEigenvalue := by
  refine le_antisymm (hB.neg.maxEigenvalue_le_of_forall_le_dotProduct fun x ↦ by
    have h := hB.minEigenvalue_mul_dotProduct_le x; rw [neg_mulVec, dotProduct_neg]; linarith) ?_
  obtain ⟨v, hv1, heig⟩ := hB.exists_unit_eigenvector_minEigenvalue
  exact (hB.neg.eigenvalue_mem_Icc_of_mulVec_eq_smul
    (fun (h0 : v = 0) ↦ by rw [h0, zero_dotProduct] at hv1; exact zero_ne_one hv1)
    (by rw [neg_mulVec, heig, neg_smul])).2

private lemma rigidity_eig_of_quad_eq {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    {u v : n → ℝ} (hu1 : u ⬝ᵥ u = 1) (hv1 : v ⬝ᵥ v = 1)
    (hAu : A *ᵥ u = hA.maxEigenvalue • u) (hAv : A *ᵥ v = hA.minEigenvalue • v)
    (hBA : B.realSpectralSpread ≤ A.realSpectralSpread)
    (heq : u ⬝ᵥ (B *ᵥ u) - v ⬝ᵥ (B *ᵥ v) = u ⬝ᵥ (A *ᵥ u) - v ⬝ᵥ (A *ᵥ v)) :
    B *ᵥ u = hB.maxEigenvalue • u ∧ B *ᵥ v = hB.minEigenvalue • v := by
  have huA : u ⬝ᵥ (A *ᵥ u) = hA.maxEigenvalue := by
    rw [hAu, dotProduct_smul, smul_eq_mul, hu1, mul_one]
  have hvA : v ⬝ᵥ (A *ᵥ v) = hA.minEigenvalue := by
    rw [hAv, dotProduct_smul, smul_eq_mul, hv1, mul_one]
  have huB_le := by simpa [hu1] using hB.dotProduct_mulVec_le_maxEigenvalue_mul u
  have hvB_ge := by simpa [hv1] using hB.minEigenvalue_mul_dotProduct_le v
  have hspA := hA.realSpectralSpread_eq_maxEigenvalue_sub_minEigenvalue
  have hspB := hB.realSpectralSpread_eq_maxEigenvalue_sub_minEigenvalue
  have huB_eq : u ⬝ᵥ (B *ᵥ u) = hB.maxEigenvalue * (u ⬝ᵥ u) := by rw [hu1, mul_one]; linarith
  have hvB_eq : v ⬝ᵥ ((-B) *ᵥ v) = hB.neg.maxEigenvalue * (v ⬝ᵥ v) := by
    rw [neg_mulVec, dotProduct_neg, hv1, mul_one, maxEigenvalue_neg_eq_neg_minEigenvalue hB]
    linarith
  refine ⟨hB.mulVec_eq_maxEigenvalue_smul_of_dotProduct huB_eq, ?_⟩
  have hneg := hB.neg.mulVec_eq_maxEigenvalue_smul_of_dotProduct hvB_eq
  rw [neg_mulVec, maxEigenvalue_neg_eq_neg_minEigenvalue hB, neg_smul] at hneg
  exact neg_inj.mp hneg

private lemma rigidity_no_zero_coord {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (diagZero : Bool) {A : Matrix n n ℝ} (hA : A.IsSymm)
    (hdiag : diagZero = true → ∀ i, A i i = 0) (hcubeA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1)
    {u v : n → ℝ} (hu1 : u ⬝ᵥ u = 1) (hv1 : v ⬝ᵥ v = 1)
    (hAu : A *ᵥ u = hA.maxEigenvalue • u) (hAv : A *ᵥ v = hA.minEigenvalue • v)
    (hmaxCube : ∀ B : Matrix n n ℝ, B.IsSymm → (diagZero = true → ∀ i, B i i = 0) →
      (∀ i j, 0 ≤ B i j ∧ B i j ≤ 1) → B.realSpectralSpread ≤ A.realSpectralSpread)
    (p : n) : u p ≠ 0 ∨ v p ≠ 0 := by
  by_contra hp; rw [not_or, not_ne_iff, not_ne_iff] at hp; rcases hp with ⟨hup, hvp⟩
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu1
  obtain ⟨q, hqu⟩ := Function.ne_iff.mp hu_ne
  have hqu' : u q ≠ 0 := hqu; have hqp : q ≠ p := fun h ↦ hqu' (h ▸ hup)
  let B : Matrix n n ℝ := Matrix.of fun i j ↦
    if (i = p ∧ j = q) ∨ (i = q ∧ j = p) then 1 else if i = p ∨ j = p then 0 else A i j
  have hB_symm : B.IsSymm := by
    ext i j; simp only [transpose_apply, B, of_apply]
    by_cases h1 : (i = p ∧ j = q) ∨ (i = q ∧ j = p)
    · have h2 : (j = p ∧ i = q) ∨ (j = q ∧ i = p) := by tauto
      simp [h1, h2]
    · have h2 : ¬ ((j = p ∧ i = q) ∨ (j = q ∧ i = p)) := by tauto
      simp only [h1, ↓reduceIte, h2]
      by_cases h3 : i = p ∨ j = p
      · have h4 : j = p ∨ i = p := by tauto
        simp [h3, h4]
      · have h4 : ¬ (j = p ∨ i = p) := by tauto
        simp [h3, h4, hA.apply j i]
  have hB_diag : diagZero = true → ∀ i, B i i = 0 := fun hd i ↦ by
    simp only [B, of_apply]; split_ifs with h1
    · rcases h1 with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> [exact absurd h.symm hqp; exact absurd h hqp]
    · rfl
    · exact hdiag hd i
  have hB_cube : ∀ i j, 0 ≤ B i j ∧ B i j ≤ 1 := fun i j ↦ by
    simp only [B, of_apply]; split_ifs <;>
      first | exact ⟨zero_le_one, le_rfl⟩ | exact ⟨le_rfl, zero_le_one⟩ | exact hcubeA i j
  have hB_quad : ∀ w : n → ℝ, w p = 0 → w ⬝ᵥ (B *ᵥ w) = w ⬝ᵥ (A *ᵥ w) := fun w hwp ↦ by
    simp only [dotProduct, mulVec]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hip : i = p
    · subst hip; simp [hwp]
    · congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjp : j = p
      · subst hjp; simp [hwp]
      · have hnot : ¬ ((i = p ∧ j = q) ∨ (i = q ∧ j = p)) := by tauto
        have hnot2 : ¬ (i = p ∨ j = p) := by tauto
        dsimp [B]; simp only [hnot, hnot2, ↓reduceIte]
  have heigB := (rigidity_eig_of_quad_eq hA hB_symm hu1 hv1 hAu hAv
    (hmaxCube B hB_symm hB_diag hB_cube) (by rw [hB_quad u hup, hB_quad v hvp])).1
  have hrow : (B *ᵥ u) p = u q := by
    simp only [mulVec, dotProduct]; rw [Finset.sum_eq_single q]
    · simp [B]
    · intro j _ hjq; rw [show B p j = 0 by simp [B, hjq, hqp.symm], zero_mul]
    · intro hm; exact absurd (Finset.mem_univ q) hm
  have heval := congrFun heigB p
  rw [hrow, Pi.smul_apply, smul_eq_mul, hup, mul_zero] at heval; exact hqu' heval

private lemma sum_univ_eq_add_two {n : Type*} [Fintype n]
    {p q : n} (hpq : p ≠ q) {f : n → ℝ} (hf : ∀ i, i ≠ p → i ≠ q → f i = 0) :
    ∑ i : n, f i = f p + f q := by
  classical
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ p),
    ← Finset.add_sum_erase (Finset.univ.erase p) f
      (Finset.mem_erase.mpr ⟨Ne.symm hpq, Finset.mem_univ q⟩),
    Finset.sum_eq_zero fun i hi ↦ by
      have h1 := Finset.mem_erase.mp hi; have h2 := Finset.mem_erase.mp h1.2
      exact hf i h2.1 h1.1, add_zero]

private lemma rigidity_offdiag_contradiction {n : Type*} [Fintype n] [DecidableEq n]
    {p q : n} (hpq : p ≠ q) {u v : n → ℝ} (hno_zero : ∀ i, u i ≠ 0 ∨ v i ≠ 0)
    (huv_orth : u ⬝ᵥ v = 0) {E : Matrix n n ℝ}
    (hE_eq : ∀ i j, E i j = if (i = p ∧ j = q) ∨ (i = q ∧ j = p) then 1 else 0)
    {c d : ℝ} (hEu : E *ᵥ u = c • u) (hEv : E *ᵥ v = d • v)
    (hδ : u ⬝ᵥ (E *ᵥ u) - v ⬝ᵥ (E *ᵥ v) = 0) : False := by
  have hrow_pq : ∀ (a b : n), (∀ j, E a j = if j = b then 1 else 0) →
      ∀ w : n → ℝ, (E *ᵥ w) a = w b := fun a b hj w ↦ by
    simp only [mulVec, dotProduct]; rw [Finset.sum_eq_single b]
    · simp [hj b]
    · intro j _ hjb; simp [hj j, hjb]
    · intro hm; exact absurd (Finset.mem_univ b) hm
  have hEw : ∀ w : n → ℝ, (E *ᵥ w) p = w q ∧ (E *ᵥ w) q = w p ∧
      ∀ i, i ≠ p → i ≠ q → (E *ᵥ w) i = 0 := fun w ↦ ⟨hrow_pq p q (fun j ↦ by
    rw [hE_eq]; by_cases hj : j = q <;> simp [hj, hpq]) w,
    hrow_pq q p (fun j ↦ by rw [hE_eq]; by_cases hj : j = p <;> simp [hj, hpq.symm]) w,
    fun i hip hiq ↦ Finset.sum_eq_zero fun j _ ↦ by
      have hnot : ¬ ((i = p ∧ j = q) ∨ (i = q ∧ j = p)) := by tauto
      simp [hE_eq i j, hnot]⟩
  have hdot_E : ∀ w : n → ℝ, w ⬝ᵥ (E *ᵥ w) = 2 * w p * w q := fun w ↦ by
    simp only [dotProduct]; rw [sum_univ_eq_add_two hpq (f := fun i ↦ w i * (E *ᵥ w) i)
      (fun i hip hiq ↦ by rw [(hEw w).2.2 i hip hiq, mul_zero]), (hEw w).1, (hEw w).2.1]; ring
  have huv_prod : u p * u q = v p * v q := by rw [hdot_E u, hdot_E v] at hδ; linarith
  have hu_p : u q = c * u p := by simpa [(hEw u).1] using congrFun hEu p
  have hu_q : u p = c * u q := by simpa [(hEw u).2.1] using congrFun hEu q
  have hu_rest : ∀ i, i ≠ p → i ≠ q → 0 = c * u i := fun i hip hiq ↦ by
    simpa [(hEw u).2.2 i hip hiq] using congrFun hEu i
  have hv_p : v q = d * v p := by simpa [(hEw v).1] using congrFun hEv p
  have hcontra : u p = 0 → u q = 0 → False := fun hup0 huq0 ↦ by
    rcases mul_eq_zero.mp (by rw [← huv_prod, hup0, zero_mul] : v p * v q = 0) with h | h <;>
      [(exact (hno_zero p).elim (· hup0) (· h)); (exact (hno_zero q).elim (· huq0) (· h))]
  have hc_ne : c ≠ 0 := fun hc0 ↦
    hcontra (by rw [hu_q, hc0, zero_mul]) (by rw [hu_p, hc0, zero_mul])
  have hup_ne : u p ≠ 0 := fun hup0 ↦ hcontra hup0 (by rw [hu_p, hup0, mul_zero])
  have hvp_ne : v p ≠ 0 := fun hvp0 ↦ by
    have hvq0 : v q = 0 := by rw [hv_p, hvp0, mul_zero]
    rcases mul_eq_zero.mp (by rw [huv_prod, hvp0, zero_mul] : u p * u q = 0) with h | h <;>
      [(exact (hno_zero p).elim (· h) (· hvp0)); (exact (hno_zero q).elim (· h) (· hvq0))]
  have hc_sq : c ^ 2 = 1 := mul_right_cancel₀ hup_ne (by
    have h : u p = c ^ 2 * u p := by
      calc u p = c * u q := hu_q
        _ = c * (c * u p) := by rw [hu_p]
        _ = c ^ 2 * u p := by ring
    linarith)
  have hu_zero_rest : ∀ i, i ≠ p → i ≠ q → u i = 0 := fun i hip hiq ↦
    (mul_eq_zero.mp (hu_rest i hip hiq).symm).resolve_left hc_ne
  have hdot_two : u ⬝ᵥ v = u p * v p + u q * v q := by
    simp only [dotProduct]
    exact sum_univ_eq_add_two hpq fun i hip hiq ↦ by rw [hu_zero_rest i hip hiq, zero_mul]
  have hcd : c * d = -1 := by
    have h0 : (1 + c * d) * (u p * v p) = 0 := by
      calc (1 + c * d) * (u p * v p) = u p * v p + (c * u p) * (d * v p) := by ring
        _ = u p * v p + u q * v q := by rw [← hu_p, ← hv_p]
        _ = u ⬝ᵥ v := hdot_two.symm
        _ = 0 := huv_orth
    linarith [(mul_eq_zero.mp h0).resolve_right (mul_ne_zero hup_ne hvp_ne)]
  have hrel : c * u p ^ 2 = d * v p ^ 2 := by
    calc c * u p ^ 2 = u p * (c * u p) := by ring
      _ = u p * u q := by rw [← hu_p]
      _ = v p * v q := huv_prod
      _ = v p * (d * v p) := by rw [hv_p]
      _ = d * v p ^ 2 := by ring
  have hsq_sum : u p ^ 2 + v p ^ 2 = 0 := by
    calc u p ^ 2 + v p ^ 2 = c ^ 2 * u p ^ 2 + v p ^ 2 := by rw [hc_sq, one_mul]
      _ = c * (c * u p ^ 2) + v p ^ 2 := by ring
      _ = (c * d + 1) * v p ^ 2 := by rw [hrel]; ring
      _ = 0 := by rw [hcd]; ring
  linarith [sq_nonneg (u p), sq_pos_of_ne_zero hvp_ne]

private lemma rigidity_cube_core {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (diagZero : Bool) {A : Matrix n n ℝ} (hA : A.IsSymm)
    (hdiag : diagZero = true → ∀ i, A i i = 0) (hcubeA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1)
    (hsp_pos : 0 < A.realSpectralSpread)
    (hmaxCube : ∀ B : Matrix n n ℝ, B.IsSymm → (diagZero = true → ∀ i, B i i = 0) →
      (∀ i j, 0 ≤ B i j ∧ B i j ≤ 1) → B.realSpectralSpread ≤ A.realSpectralSpread) :
    ∀ i j, A i j = 0 ∨ A i j = 1 := by
  obtain ⟨u, hu1, hAu⟩ := hA.exists_unit_eigenvector_maxEigenvalue
  obtain ⟨v, hv1, hAv⟩ := hA.exists_unit_eigenvector_minEigenvalue
  have huv_orth : u ⬝ᵥ v = 0 := by
    have hdiff_ne : hA.maxEigenvalue - hA.minEigenvalue ≠ 0 := by
      rw [← hA.realSpectralSpread_eq_maxEigenvalue_sub_minEigenvalue]; exact hsp_pos.ne'
    have hsym_dot : (A *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (A *ᵥ v) := by
      simp only [dotProduct, mulVec]; simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hA.apply i j]; ring
    have hcomm : hA.maxEigenvalue * (u ⬝ᵥ v) = hA.minEigenvalue * (u ⬝ᵥ v) := by
      calc hA.maxEigenvalue * (u ⬝ᵥ v) = (A *ᵥ u) ⬝ᵥ v := by rw [hAu, smul_dotProduct, smul_eq_mul]
        _ = hA.minEigenvalue * (u ⬝ᵥ v) := by rw [hsym_dot, hAv, dotProduct_smul, smul_eq_mul]
    exact (mul_eq_zero.mp (by linarith : (hA.maxEigenvalue - hA.minEigenvalue) * (u ⬝ᵥ v) = 0)
      ).resolve_left hdiff_ne
  have hno_zero := rigidity_no_zero_coord diagZero hA hdiag hcubeA hu1 hv1 hAu hAv hmaxCube
  intro p q; by_contra hpq_not
  have hpq_bounds : 0 < A p q ∧ A p q < 1 := ⟨lt_of_le_of_ne (hcubeA p q).1
    (fun h ↦ hpq_not (Or.inl h.symm)), lt_of_le_of_ne (hcubeA p q).2 (fun h ↦ hpq_not (Or.inr h))⟩
  have hpq_ne : diagZero = true → p ≠ q := fun hd h ↦ by
    subst h; linarith [hdiag hd p, hpq_bounds.1]
  let E : Matrix n n ℝ := Matrix.of fun i j ↦ if (i = p ∧ j = q) ∨ (i = q ∧ j = p) then 1 else 0
  have hE_symm : E.IsSymm := by
    ext i j; simp only [transpose_apply, E, of_apply]
    by_cases h : (j = p ∧ i = q) ∨ (j = q ∧ i = p)
    · have h' : (i = p ∧ j = q) ∨ (i = q ∧ j = p) := by tauto
      simp [h, h']
    · have h' : ¬ ((i = p ∧ j = q) ∨ (i = q ∧ j = p)) := by tauto
      simp [h, h']
  let eps := min (A p q) (1 - A p q)
  have heps_pos : 0 < eps := lt_min hpq_bounds.1 (sub_pos.mpr hpq_bounds.2)
  let Bplus := A + eps • E; let Bminus := A - eps • E
  have hBp_symm := hA.add (hE_symm.smul eps); have hBm_symm := hA.sub (hE_symm.smul eps)
  have hE_diag : diagZero = true → ∀ i, E i i = 0 := fun hd i ↦ by
    simp only [E, of_apply]; split_ifs with h
    · rcases h with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> [exact absurd h1 (hpq_ne hd);
        exact absurd h1.symm (hpq_ne hd)]
    · rfl
  have hB_cube : ∀ s : ℝ, |s| ≤ eps → ∀ i j, 0 ≤ A i j + s * E i j ∧ A i j + s * E i j ≤ 1 :=
    fun s hs i j ↦ by
      have hs_bd := abs_le.mp hs; have he1 : eps ≤ A p q := min_le_left _ _
      have he2 : eps ≤ 1 - A p q := min_le_right _ _; simp only [E, of_apply]; split_ifs with hij
      · have hAij : A i j = A p q := by
          rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [h1, h2]; rw [h1, h2, hA.apply q p]]
        rw [hAij, mul_one]; exact ⟨by linarith, by linarith⟩
      · rw [mul_zero, add_zero]; exact hcubeA i j
  let δ := u ⬝ᵥ (E *ᵥ u) - v ⬝ᵥ (E *ᵥ v)
  have hquad_lin : ∀ s : ℝ, u ⬝ᵥ ((A + s • E) *ᵥ u) - v ⬝ᵥ ((A + s • E) *ᵥ v) =
      (u ⬝ᵥ (A *ᵥ u) - v ⬝ᵥ (A *ᵥ v)) + s * δ := fun s ↦ by
    rw [add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; dsimp [δ]; ring
  have hquad_upper : ∀ B : Matrix n n ℝ, (hB : B.IsSymm) →
      B.realSpectralSpread ≤ A.realSpectralSpread →
      u ⬝ᵥ (B *ᵥ u) - v ⬝ᵥ (B *ᵥ v) ≤ u ⬝ᵥ (A *ᵥ u) - v ⬝ᵥ (A *ᵥ v) := fun B hB hBA ↦ by
    have huB := by simpa [hu1] using hB.dotProduct_mulVec_le_maxEigenvalue_mul u
    have hvB := by simpa [hv1] using hB.minEigenvalue_mul_dotProduct_le v
    have huA : u ⬝ᵥ (A *ᵥ u) = hA.maxEigenvalue := by
      rw [hAu, dotProduct_smul, smul_eq_mul, hu1, mul_one]
    have hvA : v ⬝ᵥ (A *ᵥ v) = hA.minEigenvalue := by
      rw [hAv, dotProduct_smul, smul_eq_mul, hv1, mul_one]
    rw [hA.realSpectralSpread_eq_maxEigenvalue_sub_minEigenvalue,
      hB.realSpectralSpread_eq_maxEigenvalue_sub_minEigenvalue] at hBA; linarith
  have hBp_max := hmaxCube Bplus hBp_symm (fun hd i ↦ by simp [Bplus, hdiag hd i, hE_diag hd i])
    (fun i j ↦ by have h := hB_cube eps (abs_of_pos heps_pos).le i j; simpa [Bplus] using h)
  have hBm_max := hmaxCube Bminus hBm_symm (fun hd i ↦ by simp [Bminus, hdiag hd i, hE_diag hd i])
    (fun i j ↦ by
      have h := hB_cube (-eps) (by rw [abs_neg, abs_of_pos heps_pos]) i j
      simpa [Bminus, sub_eq_add_neg, neg_mul] using h)
  have hBp_le := hquad_upper Bplus hBp_symm hBp_max
  have hBm_le := hquad_upper Bminus hBm_symm hBm_max
  rw [hquad_lin eps] at hBp_le; rw [show Bminus = A + (-eps) • E from by
    ext i j; simp [Bminus, sub_eq_add_neg], hquad_lin (-eps)] at hBm_le
  have hδ_zero : δ = 0 := by nlinarith
  obtain ⟨hBpu, hBpv⟩ := rigidity_eig_of_quad_eq hA hBp_symm hu1 hv1 hAu hAv hBp_max
    (by rw [hquad_lin eps, hδ_zero, mul_zero, add_zero])
  have hE_eig : ∀ (w : n → ℝ) (lam lam' : ℝ), Bplus *ᵥ w = lam' • w → A *ᵥ w = lam • w →
      E *ᵥ w = ((lam' - lam) / eps) • w := fun w lam lam' hBw hAw ↦ by
    ext i; have h1 := congrFun hBw i; have h2 := congrFun hAw i
    simp only [Bplus, add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
    field_simp [heps_pos.ne']; linarith
  have hEu := hE_eig u _ _ hBpu hAu; have hEv := hE_eig v _ _ hBpv hAv
  by_cases hpq : p = q
  · subst hpq
    have hEw : ∀ (w : n → ℝ) (i : n), (E *ᵥ w) i = if i = p then w p else 0 := fun w i ↦ by
      simp only [mulVec, dotProduct]
      simp_rw [show ∀ j : n, E i j * w j = if i = p ∧ j = p then w p else 0 from fun j ↦ by
        simp only [E, of_apply]; by_cases h1 : i = p <;> by_cases h2 : j = p <;> simp [h1, h2]]
      by_cases hip : i = p <;> simp [hip]
    have hdot_E : ∀ w : n → ℝ, w ⬝ᵥ (E *ᵥ w) = w p ^ 2 := fun w ↦ by
      simp only [dotProduct]
      rw [Finset.sum_eq_single p (fun j _ hjp ↦ by simp [hEw w j, hjp])
        (fun hm ↦ absurd (Finset.mem_univ p) hm), hEw w p]; simp [sq]
    have hu_sq_eq : u p ^ 2 = v p ^ 2 := by
      dsimp [δ] at hδ_zero; rw [hdot_E u, hdot_E v] at hδ_zero; linarith
    have hup_ne : u p ≠ 0 := fun h0 ↦
      (hno_zero p).elim (· h0) (· (sq_eq_zero_iff.mp (by rw [← hu_sq_eq, h0]; norm_num)))
    have hvp_ne : v p ≠ 0 := fun h0 ↦ hup_ne (sq_eq_zero_iff.mp (by rw [hu_sq_eq, h0]; norm_num))
    have hc1 : (hBp_symm.maxEigenvalue - hA.maxEigenvalue) / eps = 1 := mul_left_cancel₀ hup_ne (by
      have hi := congrFun hEu p; simp only [hEw u p, ↓reduceIte, Pi.smul_apply, smul_eq_mul] at hi
      linarith)
    have hdot_nz : u ⬝ᵥ v = u p * v p := by
      simp only [dotProduct]; refine Finset.sum_eq_single p (fun i _ hip ↦ ?_)
        (fun hm ↦ absurd (Finset.mem_univ p) hm)
      have hi := congrFun hEu i
      simp only [hEw u i, hip, ↓reduceIte, Pi.smul_apply, smul_eq_mul, hc1, one_mul] at hi
      rw [← hi, zero_mul]
    exact mul_ne_zero hup_ne hvp_ne (hdot_nz ▸ huv_orth)
  · exact rigidity_offdiag_contradiction hpq hno_zero huv_orth (fun _ _ ↦ rfl) hEu hEv hδ_zero

private lemma rigidity_cube_max_of_unit {n : Type*} [Fintype n] [DecidableEq n]
    {S : Set (Matrix n n ℝ)} {A B : Matrix n n ℝ} (hA : IsMaxOn realSpectralSpread S A)
    (hB_cube : ∀ i j, 0 ≤ B i j ∧ B i j ≤ 1) (hB_mem : B ≠ 0 → ‖B‖⁻¹ • B ∈ S) :
    B.realSpectralSpread ≤ A.realSpectralSpread := by
  have hB_norm : ‖B‖ ≤ 1 := Matrix.norm_le_iff zero_le_one |>.mpr fun i j ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hB_cube i j).1]; exact (hB_cube i j).2
  by_cases hB0 : B = 0
  · subst hB0; rw [realSpectralSpread_zero]; exact A.realSpectralSpread_nonneg
  · have hn_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB0
    conv_lhs => rw [show B = ‖B‖ • (‖B‖⁻¹ • B) by
      rw [smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]]
    rw [realSpectralSpread_smul, abs_of_pos hn_pos]
    exact (mul_le_mul hB_norm (hA (hB_mem hB0)) (realSpectralSpread_nonneg _) zero_le_one).trans_eq
      (one_mul _)

private lemma cube_of_unit_nonneg {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hnn : ∀ i j, 0 ≤ A i j) (hnorm : ‖A‖ = 1) : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1 := fun i j ↦
  ⟨hnn i j, by rw [← abs_of_nonneg (hnn i j), ← Real.norm_eq_abs, ← hnorm]
               exact Matrix.norm_apply_le_norm A⟩

private lemma norm_inv_norm_smul {n : Type*} [Fintype n] {B : Matrix n n ℝ} (hB0 : B ≠ 0) :
    ‖‖B‖⁻¹ • B‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg B),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hB0)]

/-- **`(0, 1)`-rigidity for unrestricted maximizers**: every matrix `A ∈ symmUnitNonnegSet n`
maximizing `Matrix.realSpectralSpread` over `symmUnitNonnegSet n` has every entry equal to `0` or
`1`. -/
theorem eq_zero_or_eq_one_of_isMaxOn_symmUnitNonnegSet {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA_mem : A ∈ symmUnitNonnegSet n)
    (hmax : IsMaxOn realSpectralSpread (symmUnitNonnegSet n) A) :
    ∀ i j, A i j = 0 ∨ A i j = 1 := by
  rw [mem_symmUnitNonnegSet_iff] at hA_mem
  rcases Nat.lt_or_ge (Fintype.card n) 2 with hlt | hge
  · rcases Nat.lt_trichotomy (Fintype.card n) 1 with h0 | h1 | hgt1
    · exact fun i ↦ IsEmpty.elim (Fintype.card_eq_zero_iff.mp (by omega)) i
    · have hsub : Subsingleton n := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      obtain ⟨i₀⟩ : Nonempty n := Fintype.card_pos_iff.mp (by omega)
      intro i j; rw [Subsingleton.elim i i₀, Subsingleton.elim j i₀]
      have hnorm : ‖A‖ = |A i₀ i₀| := le_antisymm (Matrix.norm_le_iff (abs_nonneg _) |>.mpr
        fun a b ↦ by rw [Subsingleton.elim a i₀, Subsingleton.elim b i₀, Real.norm_eq_abs])
        (by simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_norm A (i := i₀) (j := i₀))
      rw [hA_mem.2.2, abs_of_nonneg (hA_mem.2.1 i₀ i₀)] at hnorm; exact Or.inr hnorm.symm
    · omega
  · have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
    have hsp_pos : 0 < A.realSpectralSpread := by
      have hlb := constructive_lower_bound_lt_of_isMaxOn_symmUnitNonnegSet hge hmax
      have hm2 : (2 : ℝ) ≤ Fintype.card n := by exact_mod_cast hge
      have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      linarith [show 1 / (2 * Real.sqrt 3 * (Fintype.card n : ℝ)) <
          2 * (Fintype.card n : ℝ) / Real.sqrt 3 by
        rw [div_lt_div_iff₀ (by positivity) hs3_pos]
        calc 1 * Real.sqrt 3 < (4 * (Fintype.card n : ℝ) ^ 2) * Real.sqrt 3 :=
              mul_lt_mul_of_pos_right (by nlinarith) hs3_pos
          _ = 2 * (Fintype.card n : ℝ) * (2 * Real.sqrt 3 * (Fintype.card n : ℝ)) := by ring]
    refine rigidity_cube_core false hA_mem.1 (fun h ↦ by cases h)
      (cube_of_unit_nonneg hA_mem.2.1 hA_mem.2.2) hsp_pos fun B hB_symm _ hB_cube ↦
      rigidity_cube_max_of_unit hmax hB_cube fun hB0 ↦ ⟨hB_symm.smul ‖B‖⁻¹, fun i j ↦
        mul_nonneg (inv_nonneg.mpr (norm_nonneg B)) (hB_cube i j).1, norm_inv_norm_smul hB0⟩

/-- **`(0, 1)`-rigidity for zero-diagonal maximizers**: every matrix
`A ∈ zeroDiagSymmUnitNonnegSet n` maximizing `Matrix.realSpectralSpread` over
`zeroDiagSymmUnitNonnegSet n` has every entry equal to `0` or `1`. -/
theorem eq_zero_or_eq_one_of_isMaxOn_zeroDiagSymmUnitNonnegSet {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} (hA_mem : A ∈ zeroDiagSymmUnitNonnegSet n)
    (hmax : IsMaxOn realSpectralSpread (zeroDiagSymmUnitNonnegSet n) A) :
    ∀ i j, A i j = 0 ∨ A i j = 1 := by
  rw [mem_zeroDiagSymmUnitNonnegSet_iff] at hA_mem
  rcases Nat.lt_or_ge (Fintype.card n) 2 with hlt | hge
  · have hsub : Subsingleton n := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hzero : A = 0 := by ext i j; simp [Subsingleton.elim j i, hA_mem.2.1 i]
    exact absurd (hA_mem.2.2.2.symm.trans (by rw [hzero, norm_zero])) one_ne_zero
  · have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
    have hsp_pos : 0 < A.realSpectralSpread := by
      let e := (Fintype.equivFin n).symm
      let G0 := SimpleGraph.splitCliqueIndepJoin (Fintype.card n)
      have hB_mem : Matrix.reindex e e (G0.adjMatrix ℝ) ∈ zeroDiagSymmUnitNonnegSet n := by
        refine ⟨?_, fun i ↦ by simp [G0], fun i j ↦ ?_, le_antisymm ?_ ?_⟩
        · ext i j; simp only [transpose_apply, reindex_apply, submatrix_apply,
            SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm]
        · simp only [reindex_apply, submatrix_apply, SimpleGraph.adjMatrix_apply]
          split_ifs <;> norm_num
        · rw [Matrix.norm_le_iff zero_le_one]; intro i j
          simpa using (Matrix.norm_apply_le_norm (G0.adjMatrix ℝ) (i := e.symm i)
            (j := e.symm j)).trans_eq (SimpleGraph.norm_adjMatrix_splitCliqueIndepJoin hge)
        · have hadj : G0.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
            refine ⟨fun h ↦ ?_, Or.inl (by change 0 < 2 * Fintype.card n / 3; omega)⟩
            have := congrArg Fin.val h; norm_num at this
          have hval : (Matrix.reindex e e (G0.adjMatrix ℝ)) (e ⟨0, by omega⟩)
              (e ⟨1, by omega⟩) = 1 := by
            simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply,
              SimpleGraph.adjMatrix_apply]; rw [ite_eq_left_of_eq_true _ _ (eq_true hadj)]
          exact (by rw [hval]; norm_num : ‖Matrix.reindex e e (G0.adjMatrix ℝ) (e ⟨0, by omega⟩)
            (e ⟨1, by omega⟩)‖ = 1) ▸ Matrix.norm_apply_le_norm _
      have hm2 : (2 : ℝ) ≤ Fintype.card n := by exact_mod_cast hge
      have hpos_G0 : 0 < G0.graphSpread := (div_pos (by linarith)
        (Real.sqrt_pos.mpr (by norm_num))).trans
        (SimpleGraph.div_sqrt_three_lt_graphSpread_splitCliqueIndepJoin hge)
      calc (0 : ℝ) < G0.graphSpread := hpos_G0
        _ = (Matrix.reindex e e (G0.adjMatrix ℝ)).realSpectralSpread := by
              rw [SimpleGraph.graphSpread_def, realSpectralSpread_reindex]
        _ ≤ A.realSpectralSpread := hmax hB_mem
    refine rigidity_cube_core true hA_mem.1 (fun _ ↦ hA_mem.2.1)
      (cube_of_unit_nonneg hA_mem.2.2.1 hA_mem.2.2.2) hsp_pos
      fun B hB_symm hB_diag hB_cube ↦ rigidity_cube_max_of_unit hmax hB_cube fun hB0 ↦
        ⟨hB_symm.smul ‖B‖⁻¹, fun i ↦ by simp [hB_diag rfl i], fun i j ↦
          mul_nonneg (inv_nonneg.mpr (norm_nonneg B)) (hB_cube i j).1, norm_inv_norm_smul hB0⟩

/-- Graph realization of zero-diagonal spread maximizers: every maximizer
`A ∈ zeroDiagSymmUnitNonnegSet n` is `G.adjMatrix ℝ` for a finite simple graph `G`. -/
theorem exists_simpleGraph_adjMatrix_eq_of_isMaxOn_zeroDiagSymmUnitNonnegSet {n : Type*}
    [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA_mem : A ∈ zeroDiagSymmUnitNonnegSet n)
    (hmax : IsMaxOn realSpectralSpread (zeroDiagSymmUnitNonnegSet n) A) :
    ∃ G : SimpleGraph n, ∀ [DecidableRel G.Adj], A = G.adjMatrix ℝ := by
  have h01 := eq_zero_or_eq_one_of_isMaxOn_zeroDiagSymmUnitNonnegSet hA_mem hmax
  rw [mem_zeroDiagSymmUnitNonnegSet_iff] at hA_mem
  have hAdj : A.IsAdjMatrix := ⟨h01, hA_mem.1, hA_mem.2.1⟩
  refine ⟨hAdj.toGraph, fun [DecidableRel hAdj.toGraph.Adj] ↦ ?_⟩
  ext i j; simp only [SimpleGraph.adjMatrix_apply, IsAdjMatrix.toGraph_adj]
  rcases h01 i j with h | h <;> simp [h]

end CompactnessAndRigidity

/-! ### 4. Small-Order Bounds (`card n ≤ 3`), `Fin 3` Rigidity, and Sharpness Witnesses -/

section SmallOrderAndSharpness

open scoped Matrix.Norms.Elementwise

private lemma isSymm_trace_mul_self_eq_sum_sq {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) : (M * M).trace = ∑ i : ι, ∑ j : ι, (M i j) ^ 2 := by
  rw [Matrix.trace]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [diag_apply, Matrix.mul_apply]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hM.apply j i, sq]

private lemma isSymm_trace_mul_self_eq_sum_eigenvalues_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    (M * M).trace = ∑ i : ι, (isHermitian_iff_isSymm.mpr hM).eigenvalues i ^ 2 := by
  let hH := isHermitian_iff_isSymm.mpr hM; let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
  have hU : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hsq : M * M = U * diagonal (fun i ↦ hH.eigenvalues i ^ 2) * star U := by
    conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
    calc (U * diagonal hH.eigenvalues * star U) * (U * diagonal hH.eigenvalues * star U)
        = U * (diagonal hH.eigenvalues * (star U * U) * diagonal hH.eigenvalues) * star U := by
            simp only [Matrix.mul_assoc]
      _ = _ := by
            rw [hU, Matrix.mul_one, diagonal_mul_diagonal, show (fun i ↦ hH.eigenvalues i *
              hH.eigenvalues i) = fun i ↦ hH.eigenvalues i ^ 2 from funext fun _ ↦ (sq _).symm]
  rw [hsq, Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]

private lemma isSymm_fin_two_spread_sq {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm) :
    M.realSpectralSpread ^ 2 = (M 0 0 - M 1 1) ^ 2 + 4 * (M 0 1) ^ 2 := by
  let hH := isHermitian_iff_isSymm.mpr hM
  have hmax : hM.maxEigenvalue = max (hH.eigenvalues 0) (hH.eigenvalues 1) := by
    rw [IsSymm.maxEigenvalue_def]; exact le_antisymm (csSup_le (Set.range_nonempty _)
      (by rintro _ ⟨i, rfl⟩; fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]))
      (max_le_iff.mpr ⟨le_csSup (Set.finite_range _).bddAbove ⟨0, rfl⟩,
        le_csSup (Set.finite_range _).bddAbove ⟨1, rfl⟩⟩)
  have hmin : hM.minEigenvalue = min (hH.eigenvalues 0) (hH.eigenvalues 1) := by
    rw [IsSymm.minEigenvalue_def]; exact le_antisymm (le_min_iff.mpr
      ⟨csInf_le (Set.finite_range _).bddBelow ⟨0, rfl⟩,
        csInf_le (Set.finite_range _).bddBelow ⟨1, rfl⟩⟩) (le_csInf (Set.range_nonempty _)
      (by rintro _ ⟨i, rfl⟩; fin_cases i <;> [exact min_le_left _ _; exact min_le_right _ _]))
  rw [show M.realSpectralSpread ^ 2 = (hH.eigenvalues 0 - hH.eigenvalues 1) ^ 2 by
      rw [hM.realSpectralSpread_eq_maxEigenvalue_sub_minEigenvalue, hmax, hmin]
      rcases le_total (hH.eigenvalues 0) (hH.eigenvalues 1) with h | h
      · rw [max_eq_right h, min_eq_left h]; ring
      · rw [max_eq_left h, min_eq_right h],
    show (hH.eigenvalues 0 - hH.eigenvalues 1) ^ 2 = 2 * (M * M).trace - M.trace ^ 2 by
      rw [show M.trace = hH.eigenvalues 0 + hH.eigenvalues 1 by
          simpa [Fin.sum_univ_two] using hH.trace_eq_sum_eigenvalues,
        show (M * M).trace = hH.eigenvalues 0 ^ 2 + hH.eigenvalues 1 ^ 2 by
          rw [isSymm_trace_mul_self_eq_sum_eigenvalues_sq hM, Fin.sum_univ_two]]; ring,
    show M.trace = M 0 0 + M 1 1 by simp [Matrix.trace, Fin.sum_univ_two],
    show (M * M).trace = M 0 0 ^ 2 + 2 * M 0 1 ^ 2 + M 1 1 ^ 2 by
      rw [isSymm_trace_mul_self_eq_sum_sq hM, Fin.sum_univ_two, Fin.sum_univ_two,
        Fin.sum_univ_two, hM.apply 1 0]; ring]; ring

private lemma isSymm_fin_three_spread_sq_le {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm) :
    3 * M.realSpectralSpread ^ 2 ≤ 2 * (3 * (M * M).trace - M.trace ^ 2) := by
  let hH := isHermitian_iff_isSymm.mpr hM
  by_cases hzero : M.realSpectralSpread = 0
  · rw [hzero, sq, mul_zero, mul_zero]
    have htr_cs : M.trace ^ 2 ≤ 3 * (M * M).trace := by
      rw [Matrix.trace, isSymm_trace_mul_self_eq_sum_sq hM]
      simp only [Fin.sum_univ_three, diag_apply]
      nlinarith [sq_nonneg (M 0 0 - M 1 1), sq_nonneg (M 1 1 - M 2 2), sq_nonneg (M 0 0 - M 2 2),
        sq_nonneg (M 0 1), sq_nonneg (M 0 2), sq_nonneg (M 1 0), sq_nonneg (M 1 2),
        sq_nonneg (M 2 0), sq_nonneg (M 2 1)]
    linarith
  · obtain ⟨i0, hi0⟩ : hM.maxEigenvalue ∈ Set.range hH.eigenvalues := by
      rw [IsSymm.maxEigenvalue_def]; exact (Set.range_nonempty _).csSup_mem (Set.finite_range _)
    obtain ⟨i2, hi2⟩ : hM.minEigenvalue ∈ Set.range hH.eigenvalues := by
      rw [IsSymm.minEigenvalue_def]; exact (Set.range_nonempty _).csInf_mem (Set.finite_range _)
    have hne02 : i0 ≠ i2 := fun h ↦ hzero <| by
      rw [hM.realSpectralSpread_eq_maxEigenvalue_sub_minEigenvalue, ← hi0, ← hi2, h, sub_self]
    have hex_mid : ∃ i1 : Fin 3, i1 ≠ i0 ∧ i1 ≠ i2 := by
      fin_cases i0 <;> fin_cases i2 <;> dsimp only <;>
        first | exact absurd rfl hne02 | exact ⟨0, by decide, by decide⟩ |
          exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩
    obtain ⟨i1, h10, h12⟩ := hex_mid
    let l0 := hM.maxEigenvalue; let l1 := hH.eigenvalues i1; let l2 := hM.minEigenvalue
    have huniv : ∀ f : Fin 3 → ℝ, ∑ i : Fin 3, f i = f i0 + f i1 + f i2 := fun f ↦ by
      rw [show (Finset.univ : Finset (Fin 3)) = {i0, i1, i2} by
        ext k; fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;> fin_cases k <;> simp_all,
        Finset.sum_insert (by simp [h10.symm, hne02]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton]; ring
    rw [hM.realSpectralSpread_eq_maxEigenvalue_sub_minEigenvalue,
      show M.trace = l0 + l1 + l2 by
        rw [show M.trace = ∑ i : Fin 3, hH.eigenvalues i by simpa using hH.trace_eq_sum_eigenvalues,
          huniv, hi0, hi2],
      show (M * M).trace = l0 ^ 2 + l1 ^ 2 + l2 ^ 2 by
        rw [isSymm_trace_mul_self_eq_sum_eigenvalues_sq hM, huniv, hi0, hi2]]
    nlinarith [sq_nonneg (l0 + l2 - 2 * l1)]

private lemma fin_three_one_one_zero_diag_spread_lt :
    (Matrix.of ![![(1 : ℝ), 1, 1], ![1, 0, 1], ![1, 1, 0]]).realSpectralSpread <
      2 * Real.sqrt 3 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 1, 1], ![1, 0, 1], ![1, 1, 0]]
  have hM : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hMv : M 0 0 = 1 ∧ M 0 1 = 1 ∧ M 0 2 = 1 ∧ M 1 0 = 1 ∧ M 1 1 = 0 ∧ M 1 2 = 1 ∧
      M 2 0 = 1 ∧ M 2 1 = 1 ∧ M 2 2 = 0 := by simp [M]
  have hmin : -1 ≤ hM.minEigenvalue := hM.le_minEigenvalue_of_forall_dotProduct_le fun x ↦ by
    have hq : x ⬝ᵥ (M *ᵥ x) + x ⬝ᵥ x = (x 0 + x 1 + x 2) ^ 2 + x 0 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hMv]; ring
    linarith [sq_nonneg (x 0 + x 1 + x 2), sq_nonneg (x 0)]
  have hmax : hM.maxEigenvalue ≤ 1 + Real.sqrt 2 :=
    hM.maxEigenvalue_le_of_forall_le_dotProduct fun x ↦ by
      have hq : 2 * ((1 + Real.sqrt 2) * (x ⬝ᵥ x) - x ⬝ᵥ (M *ᵥ x)) =
          (2 + Real.sqrt 2) * (x 1 - x 2) ^ 2 +
            Real.sqrt 2 * (Real.sqrt 2 * x 0 - (x 1 + x 2)) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hMv]
        have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        linear_combination (2 * x 0 * (x 1 + x 2) - Real.sqrt 2 * x 0 ^ 2) * hs2
      linarith [show 0 ≤ (2 + Real.sqrt 2) * (x 1 - x 2) ^ 2 +
        Real.sqrt 2 * (Real.sqrt 2 * x 0 - (x 1 + x 2)) ^ 2 by positivity]
  have hlt : 2 + Real.sqrt 2 < 2 * Real.sqrt 3 := by
    have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have h4s2 : 4 * Real.sqrt 2 < 6 := by nlinarith [Real.sqrt_nonneg 2]
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 + Real.sqrt 2),
      ← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt 3)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by
      linear_combination hs2 - 4 * Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num) + h4s2)
  rw [hM.realSpectralSpread_eq_maxEigenvalue_sub_minEigenvalue]; linarith

private lemma fin_three_zero_one_spread_le_and_eq_iff {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : B.IsSymm) (h01 : ∀ i j, B i j = 0 ∨ B i j = 1) :
    B.realSpectralSpread ≤ 2 * Real.sqrt 3 ∧
      (B.realSpectralSpread = 2 * Real.sqrt 3 →
        ∃ σ : Equiv.Perm (Fin 3), B = σ.permMatrix ℝ * breenBlockThree * (σ.permMatrix ℝ)ᵀ) := by
  have htr_diff : 3 * (B * B).trace - B.trace ^ 2 =
      ((B 0 0 - B 1 1) ^ 2 + (B 1 1 - B 2 2) ^ 2 + (B 0 0 - B 2 2) ^ 2) +
        6 * (B 0 1 ^ 2 + B 0 2 ^ 2 + B 1 2 ^ 2) := by
    rw [isSymm_trace_mul_self_eq_sum_sq hB, Fin.sum_univ_three, Fin.sum_univ_three,
      Fin.sum_univ_three, Fin.sum_univ_three,
      show B.trace = B 0 0 + B 1 1 + B 2 2 by simp [Matrix.trace, Fin.sum_univ_three],
      hB.apply 1 0, hB.apply 2 0, hB.apply 2 1]; ring
  have hdiag_bd : (B 0 0 - B 1 1) ^ 2 + (B 1 1 - B 2 2) ^ 2 + (B 0 0 - B 2 2) ^ 2 ≤ 2 := by
    rcases h01 0 0 with h0 | h0 <;> rcases h01 1 1 with h1 | h1 <;> rcases h01 2 2 with h2 | h2 <;>
      simp [h0, h1, h2] <;> norm_num
  by_cases hoff : B 0 1 = 1 ∧ B 0 2 = 1 ∧ B 1 2 = 1
  · rcases hoff with ⟨h01_e, h02_e, h12_e⟩
    have hconj_eq : ∀ (σ : Equiv.Perm (Fin 3)) (M : Matrix (Fin 3) (Fin 3) ℝ),
        σ.permMatrix ℝ * M * (σ.permMatrix ℝ)ᵀ = M.submatrix σ σ := fun σ M ↦ by
      ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single (σ j)
        (fun k _ hk ↦ by simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Ne.symm hk])
        (fun hm ↦ absurd (Finset.mem_univ _) hm), Matrix.mul_apply, Finset.sum_eq_single (σ i)
        (fun k _ hk ↦ by simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Ne.symm hk])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    have mk_lt : B.realSpectralSpread < 2 * Real.sqrt 3 →
        B.realSpectralSpread ≤ 2 * Real.sqrt 3 ∧ (B.realSpectralSpread = 2 * Real.sqrt 3 →
          ∃ τ : Equiv.Perm (Fin 3), B = τ.permMatrix ℝ * breenBlockThree * (τ.permMatrix ℝ)ᵀ) :=
      fun hsp ↦ ⟨hsp.le, fun heq ↦ absurd heq hsp.ne⟩
    have hlt_m0 (σ : Equiv.Perm (Fin 3))
        (hsub : B = (Matrix.of ![![(1 : ℝ), 1, 1], ![1, 0, 1], ![1, 1, 0]]).submatrix σ σ) :=
      mk_lt (by rw [hsub, realSpectralSpread_submatrix_equiv]
                exact fin_three_one_one_zero_diag_spread_lt)
    have heq_b3 (σ : Equiv.Perm (Fin 3)) (hsub : B = breenBlockThree.submatrix σ σ) :
        B.realSpectralSpread ≤ 2 * Real.sqrt 3 ∧ (B.realSpectralSpread = 2 * Real.sqrt 3 →
        ∃ τ : Equiv.Perm (Fin 3), B = τ.permMatrix ℝ * breenBlockThree * (τ.permMatrix ℝ)ᵀ) := by
      have hsp : B.realSpectralSpread = 2 * Real.sqrt 3 := by
        rw [hsub, realSpectralSpread_submatrix_equiv, realSpectralSpread_breenBlockThree]
      exact ⟨hsp.le, fun _ ↦ ⟨σ, by rw [hconj_eq, hsub]⟩⟩
    have h3 : (3 : ℝ) < 2 * Real.sqrt 3 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
    have hB_off : B 1 0 = 1 ∧ B 2 0 = 1 ∧ B 2 1 = 1 :=
      ⟨hB.apply 1 0 ▸ h01_e, hB.apply 2 0 ▸ h02_e, hB.apply 2 1 ▸ h12_e⟩
    have hB_quad : ∀ a0 a1 a2 : ℝ, B 0 0 = a0 → B 1 1 = a1 → B 2 2 = a2 →
        ∀ x : Fin 3 → ℝ, x ⬝ᵥ (B *ᵥ x) = a0 * x 0 ^ 2 + a1 * x 1 ^ 2 + a2 * x 2 ^ 2 +
          2 * (x 0 * x 1 + x 0 * x 2 + x 1 * x 2) ∧ x ⬝ᵥ x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 :=
      fun a0 a1 a2 h0 h1 h2 x ↦ ⟨by simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three,
        h0, h1, h2, h01_e, h02_e, h12_e, hB_off.1, hB_off.2.1, hB_off.2.2]; ring,
        by simp only [dotProduct, Fin.sum_univ_three]; ring⟩
    have hsp_lt_of : ∀ a b : ℝ, b - a < 2 * Real.sqrt 3 → a ≤ hB.minEigenvalue →
        hB.maxEigenvalue ≤ b → B.realSpectralSpread ≤ 2 * Real.sqrt 3 ∧
          (B.realSpectralSpread = 2 * Real.sqrt 3 → ∃ τ : Equiv.Perm (Fin 3),
            B = τ.permMatrix ℝ * breenBlockThree * (τ.permMatrix ℝ)ᵀ) :=
      fun a b hlt ha hb ↦
        mk_lt (by rw [hB.realSpectralSpread_eq_maxEigenvalue_sub_minEigenvalue]; linarith)
    rcases h01 0 0 with d0 | d0 <;> rcases h01 1 1 with d1 | d1 <;> rcases h01 2 2 with d2 | d2
    · exact hsp_lt_of (-1) 2 (by linarith)
        (hB.le_minEigenvalue_of_forall_dotProduct_le fun x ↦ by
          linarith [(hB_quad 0 0 0 d0 d1 d2 x).1, (hB_quad 0 0 0 d0 d1 d2 x).2,
            sq_nonneg (x 0 + x 1 + x 2)])
        (hB.maxEigenvalue_le_of_forall_le_dotProduct fun x ↦ by
          linarith [(hB_quad 0 0 0 d0 d1 d2 x).1, (hB_quad 0 0 0 d0 d1 d2 x).2,
            sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2), sq_nonneg (x 0 - x 2)])
    · exact hlt_m0 (Equiv.swap 0 2) (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [d0, d1, d2, h01_e, h02_e, h12_e, hB_off, Equiv.swap_apply_def])
    · exact hlt_m0 (Equiv.swap 0 1) (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [d0, d1, d2, h01_e, h02_e, h12_e, hB_off, Equiv.swap_apply_def])
    · exact heq_b3 (Equiv.swap 0 2) (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [breenBlockThree_eq_of, d0, d1, d2, h01_e, h02_e, h12_e, hB_off, Equiv.swap_apply_def])
    · exact hlt_m0 1 (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [d0, d1, d2, h01_e, h02_e, h12_e, hB_off])
    · exact heq_b3 (Equiv.swap 1 2) (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [breenBlockThree_eq_of, d0, d1, d2, h01_e, h02_e, h12_e, hB_off, Equiv.swap_apply_def])
    · exact heq_b3 1 (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [breenBlockThree_eq_of, d0, d1, d2, h01_e, h02_e, h12_e, hB_off])
    · exact hsp_lt_of 0 3 (by linarith)
        (hB.le_minEigenvalue_of_forall_dotProduct_le fun x ↦ by
          linarith [(hB_quad 1 1 1 d0 d1 d2 x).1, (hB_quad 1 1 1 d0 d1 d2 x).2,
            sq_nonneg (x 0 + x 1 + x 2)])
        (hB.maxEigenvalue_le_of_forall_le_dotProduct fun x ↦ by
          linarith [(hB_quad 1 1 1 d0 d1 d2 x).1, (hB_quad 1 1 1 d0 d1 d2 x).2,
            sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2), sq_nonneg (x 0 - x 2)])
  · have hoff_le : B 0 1 ^ 2 + B 0 2 ^ 2 + B 1 2 ^ 2 ≤ 2 := by
      rcases h01 0 1 with h1 | h1 <;> rcases h01 0 2 with h2 | h2 <;> rcases h01 1 2 with h3 | h3
      all_goals try (exfalso; exact hoff ⟨h1, h2, h3⟩)
      all_goals first | (simp [h1, h2, h3]; done) | (simp [h1, h2, h3]; norm_num)
    have hsp : B.realSpectralSpread < 2 * Real.sqrt 3 := by
      have h1 := isSymm_fin_three_spread_sq_le hB; rw [htr_diff] at h1
      rw [← Real.sqrt_sq B.realSpectralSpread_nonneg, ← Real.sqrt_sq (by positivity :
        0 ≤ 2 * Real.sqrt 3)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by
        have : (2 * Real.sqrt 3) ^ 2 = 12 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        linarith)
    exact ⟨hsp.le, fun heq ↦ absurd heq hsp.ne⟩

/-- **Unconditional small-order upper bound ($n \le 3$)**: for any symmetric entrywise
nonnegative real matrix `A` on `n` with `Fintype.card n ≤ 3`,
`A.realSpectralSpread ≤ 2 * (Fintype.card n : ℝ) / Real.sqrt 3 * ‖A‖`. -/
theorem realSpectralSpread_le_of_card_le_three {n : Type*} [Fintype n] [DecidableEq n]
    (hn : Fintype.card n ≤ 3) {A : Matrix n n ℝ} (hA : A.IsSymm) (hnn : ∀ i j, 0 ≤ A i j) :
    A.realSpectralSpread ≤ 2 * (Fintype.card n : ℝ) / Real.sqrt 3 * ‖A‖ := by
  by_cases hA0 : A = 0
  · subst hA0; simp
  · have hnorm_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA0
    let B := ‖A‖⁻¹ • A
    have hB_mem : B ∈ symmUnitNonnegSet n :=
      ⟨hA.smul ‖A‖⁻¹, fun i j ↦ mul_nonneg (inv_nonneg.mpr hnorm_pos.le) (hnn i j),
       norm_inv_norm_smul hA0⟩
    have hscale : A.realSpectralSpread = ‖A‖ * B.realSpectralSpread := by
      conv_lhs => rw [show A = ‖A‖ • B by rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]]
      rw [realSpectralSpread_smul, abs_of_pos hnorm_pos]
    suffices hB_le : B.realSpectralSpread ≤ 2 * (Fintype.card n : ℝ) / Real.sqrt 3 by
      rw [hscale]; nlinarith
    rcases Nat.lt_trichotomy (Fintype.card n) 2 with hlt2 | h2 | hgt2
    · have : Subsingleton n := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      rw [realSpectralSpread_of_subsingleton]; positivity
    · let e := (Fintype.equivFin n).trans (finCongr h2); let M := B.reindex e e
      have hM_symm : M.IsSymm := by ext i j; simp [M, hB_mem.1.apply]
      have hM_cube : ∀ i j, 0 ≤ M i j ∧ M i j ≤ 1 := fun i j ↦
        cube_of_unit_nonneg hB_mem.2.1 hB_mem.2.2 (e.symm i) (e.symm j)
      have hM_sq : M.realSpectralSpread ^ 2 ≤ 5 := by
        rw [isSymm_fin_two_spread_sq hM_symm]
        nlinarith [hM_cube 0 0, hM_cube 1 1, hM_cube 0 1, sq_nonneg (M 0 0 - M 1 1)]
      rw [show (Fintype.card n : ℝ) = 2 by exact_mod_cast h2, ← realSpectralSpread_reindex e B,
        ← Real.sqrt_sq M.realSpectralSpread_nonneg,
        ← Real.sqrt_sq (by positivity : 0 ≤ 2 * 2 / Real.sqrt 3)]
      exact Real.sqrt_le_sqrt (by rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith)
    · have h3 : Fintype.card n = 3 := by omega
      have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨M, hM_mem, hM_max⟩ := exists_isMaxOn_symmUnitNonnegSet n
      have hM_01 := eq_zero_or_eq_one_of_isMaxOn_symmUnitNonnegSet hM_mem hM_max
      let e := (Fintype.equivFin n).trans (finCongr h3); let M' := M.reindex e e
      have hM'_symm : M'.IsSymm := by ext i j; simp [M', hM_mem.1.apply]
      have hM'_le := (fin_three_zero_one_spread_le_and_eq_iff hM'_symm
        (fun i j ↦ hM_01 (e.symm i) (e.symm j))).1
      rw [show 2 * (Fintype.card n : ℝ) / Real.sqrt 3 = 2 * Real.sqrt 3 by
        rw [show (Fintype.card n : ℝ) = 3 by exact_mod_cast h3]
        field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
        rw [Real.sq_sqrt (by norm_num)]]
      exact (hM_max hB_mem).trans ((realSpectralSpread_reindex e M).symm.le.trans hM'_le)

/-- **Exact $3 \times 3$ equality characterization**: for symmetric nonnegative `A` on `Fin 3` with
`‖A‖ = 1`, `A.realSpectralSpread = 2 * √3` iff `A = P_σ * breenBlockThree * P_σᵀ`. -/
theorem realSpectralSpread_fin_three_eq_two_mul_sqrt_three_iff
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) (hnn : ∀ i j, 0 ≤ A i j) (hnorm : ‖A‖ = 1) :
    A.realSpectralSpread = 2 * Real.sqrt 3 ↔
      ∃ σ : Equiv.Perm (Fin 3), A = σ.permMatrix ℝ * breenBlockThree * (σ.permMatrix ℝ)ᵀ := by
  constructor
  · intro heq
    have hmax : IsMaxOn realSpectralSpread (symmUnitNonnegSet (Fin 3)) A := fun B hB ↦ by
      dsimp; have hle := realSpectralSpread_le_of_card_le_three (by simp) hB.1 hB.2.1
      rw [hB.2.2, mul_one, Fintype.card_fin] at hle; norm_num at hle
      rw [show (6 : ℝ) / Real.sqrt 3 = 2 * Real.sqrt 3 by
        field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
        rw [Real.sq_sqrt (by norm_num)]; ring] at hle
      exact hle.trans_eq heq.symm
    exact (fin_three_zero_one_spread_le_and_eq_iff hA
      (eq_zero_or_eq_one_of_isMaxOn_symmUnitNonnegSet ⟨hA, hnn, hnorm⟩ hmax)).2 heq
  · rintro ⟨σ, rfl⟩; rw [realSpectralSpread_permMatrix_conj, realSpectralSpread_breenBlockThree]

/-- **Sharpness of nonnegativity**: `Matrix.of ![![1, 1], ![1, -1]]` is symmetric with `‖·‖ = 1`
and spectral spread `2 * √2 > 2 * 2 / √3`. -/
theorem not_realSpectralSpread_bound_without_nonneg :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, -1]]
    A.IsSymm ∧ ‖A‖ = 1 ∧ A.realSpectralSpread = 2 * Real.sqrt 2 ∧
      2 * (Fintype.card (Fin 2) : ℝ) / Real.sqrt 3 * ‖A‖ < A.realSpectralSpread := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, -1]]
  have hA : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hnorm : ‖A‖ = 1 := le_antisymm (Matrix.norm_le_iff zero_le_one |>.mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [A])
    ((by simp [A] : ‖A 0 0‖ = 1) ▸ Matrix.norm_apply_le_norm A)
  have hsp : A.realSpectralSpread = 2 * Real.sqrt 2 := by
    have hsq := isSymm_fin_two_spread_sq hA
    rw [show (A 0 0 - A 1 1) ^ 2 + 4 * A 0 1 ^ 2 = 8 by simp [A]; norm_num] at hsq
    rw [← Real.sqrt_sq A.realSpectralSpread_nonneg, hsq, show (8 : ℝ) = 2 ^ 2 * 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  refine ⟨hA, hnorm, hsp, ?_⟩
  rw [hnorm, hsp, mul_one, Fintype.card_fin]; norm_num
  rw [← Real.sqrt_sq (by positivity : 0 ≤ (4 : ℝ) / Real.sqrt 3),
    ← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt 2)]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num)

/-- **Sharpness of `2 ≤ Fintype.card n`**: `Matrix.of ![![1]]` maximizes spread on
`symmUnitNonnegSet (Fin 1)` with spread `0 < 2 * 1 / √3 - 1 / (2 * √3 * 1)`. -/
theorem not_lower_bound_fin_one :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    A ∈ symmUnitNonnegSet (Fin 1) ∧ IsMaxOn realSpectralSpread (symmUnitNonnegSet (Fin 1)) A ∧
      A.realSpectralSpread = 0 ∧
      A.realSpectralSpread <
        2 * (Fintype.card (Fin 1) : ℝ) / Real.sqrt 3 -
          1 / (2 * Real.sqrt 3 * (Fintype.card (Fin 1) : ℝ)) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
  have hmem : A ∈ symmUnitNonnegSet (Fin 1) := ⟨by ext i j; fin_cases i; fin_cases j; simp [A],
    fun i j ↦ by fin_cases i; fin_cases j; simp [A],
    le_antisymm (Matrix.norm_le_iff zero_le_one |>.mpr fun i j ↦ by
      fin_cases i; fin_cases j; simp [A])
      ((by simp [A] : ‖A 0 0‖ = 1) ▸ Matrix.norm_apply_le_norm A)⟩
  have hsp : A.realSpectralSpread = 0 := realSpectralSpread_of_subsingleton A
  refine ⟨hmem, fun B _ ↦ by dsimp; rw [realSpectralSpread_of_subsingleton B, hsp], hsp, ?_⟩
  rw [hsp, Fintype.card_fin, Nat.cast_one]
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith [show 1 / (2 * Real.sqrt 3 * 1) < 2 * 1 / Real.sqrt 3 by
    rw [div_lt_div_iff₀ (by positivity) hs3]; linarith]

/-- **Necessity of the transpose in permutation conjugation**: for `σ = finRotate 3`,
`B = σ.permMatrix ℝ * breenBlockThree * σ.permMatrix ℝ` is not symmetric and has spread `< 2√3`. -/
theorem not_isSymm_and_spread_lt_permMatrix_mul_same :
    let σ : Equiv.Perm (Fin 3) := finRotate 3
    let B : Matrix (Fin 3) (Fin 3) ℝ := σ.permMatrix ℝ * breenBlockThree * σ.permMatrix ℝ
    ¬ B.IsSymm ∧ B.realSpectralSpread < 2 * Real.sqrt 3 := by
  let σ := finRotate 3; let B := σ.permMatrix ℝ * breenBlockThree * σ.permMatrix ℝ
  have hσ : σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0 := by decide
  have hB_eq : B = Matrix.of ![![1, 1, 1], ![0, 1, 1], ![1, 1, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_three,
      breenBlockThree_eq_of, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hσ.1, hσ.2.1, hσ.2.2]
  have hnot_symm : ¬ B.IsSymm := fun hsym ↦ by
    have h01 := hsym.apply 0 1; rw [hB_eq] at h01; norm_num at h01
  have hcp : (B.map Complex.ofReal).charpoly =
      Polynomial.X * (Polynomial.X ^ 2 - 3 * Polynomial.X + 1) := by
    rw [hB_eq, Matrix.charpoly, Matrix.det_fin_three]; simp; ring
  have hs5 : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hbound : (3 + Real.sqrt 5) / 2 < 2 * Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hle_bd : B.realSpectralSpread ≤ (3 + Real.sqrt 5) / 2 := by
    rw [realSpectralSpread_le_iff (by positivity : 0 ≤ (3 + Real.sqrt 5) / 2)]
    let r1 := (3 + Real.sqrt 5) / 2; let r2 := (3 - Real.sqrt 5) / 2
    have hr12 : r1 + r2 = 3 ∧ r1 * r2 = 1 := ⟨by dsimp [r1, r2]; ring, by
      dsimp [r1, r2]; linear_combination -Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5) / 4⟩
    have hreal_mem : ∀ lam ∈ spectrum ℂ (B.map Complex.ofReal),
        ∃ t : ℝ, 0 ≤ t ∧ t ≤ r1 ∧ lam = (t : ℂ) := fun lam hlam ↦ by
      have his := mem_spectrum_iff_isRoot_charpoly.mp hlam
      simp only [Polynomial.IsRoot, hcp, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_ofNat,
        Polynomial.eval_one] at his
      have hfac : lam * ((lam - (r1 : ℂ)) * (lam - (r2 : ℂ))) = 0 := by
        have h1 : (r1 : ℂ) + (r2 : ℂ) = 3 := by exact_mod_cast hr12.1
        have h2 : (r1 : ℂ) * (r2 : ℂ) = 1 := by exact_mod_cast hr12.2
        calc lam * ((lam - (r1 : ℂ)) * (lam - (r2 : ℂ)))
            = lam * (lam ^ 2 - ((r1 : ℂ) + (r2 : ℂ)) * lam + (r1 : ℂ) * (r2 : ℂ)) := by ring
          _ = 0 := by rw [h1, h2]; exact his
      rcases mul_eq_zero.mp hfac with rfl | hq
      · exact ⟨0, le_rfl, by positivity, rfl⟩
      · rcases mul_eq_zero.mp hq with h1 | h2
        · exact ⟨r1, by positivity, le_rfl, sub_eq_zero.mp h1⟩
        · exact ⟨r2, by dsimp [r2]; linarith, by dsimp [r1, r2]; linarith [Real.sqrt_nonneg 5],
            sub_eq_zero.mp h2⟩
    intro lam hlam lam' hlam'
    obtain ⟨t, _, ht1, rfl⟩ := hreal_mem lam hlam
    obtain ⟨s, _, hs1, rfl⟩ := hreal_mem lam' hlam'
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    dsimp [r1] at ht1 hs1; exact ⟨by linarith, by linarith⟩
  exact ⟨hnot_symm, hle_bd.trans_lt hbound⟩

end SmallOrderAndSharpness

end Matrix
