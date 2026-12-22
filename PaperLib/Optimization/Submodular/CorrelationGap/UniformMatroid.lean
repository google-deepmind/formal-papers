/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Submodular.CorrelationGap.Basic
public import PaperLib.Optimization.Submodular.CorrelationGap.UniformMatroidAsymptotics
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Convex.Majorization

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Uniform-Matroid Correlation Gap and Bernoulli Level-Set Bounds

This module develops the correlation-gap theory for finite-subset rank functions of uniform
matroids (`Matroid.unifOn` and `Matroid.unif`) under product Bernoulli distributions
(`PaperLib.Optimization.multilinearExt`), establishing sharp finite-rank lower bounds in terms of
`PaperLib.Optimization.correlationGapConst`:

* **Uniform-matroid finite-subset rank**: `PaperLib.Matroid.finsetRk_unifOn`,
  `PaperLib.Matroid.finsetRk_unifOn_univ`, and `PaperLib.Matroid.finsetRk_unif` identify
  `Matroid.finsetRk` on uniform matroids with `min S.card k`.
* **Truncated binomial expectation and Robin Hood descent**:
  `PaperLib.Optimization.binomialTruncExpectation` computes the homogeneous multilinear extension
  of the rank-$d$ uniform matroid, and permutation invariance together with Robin Hood transfer
  descent (`TauCeti.robinHood`) reduces general product Bernoulli marginals $q \in [0, 1]^E$ to
  equal marginals.
* **Concavity and correlation-gap inequality**: concavity and monotonicity of
  `PaperLib.Optimization.binomialTruncExpectation` on $[0, 1]$ together with the exact evaluation
  at $p = d / r$ establish the uniform-matroid correlation-gap inequality
  `PaperLib.Optimization.uniformMatroidCorrelationGap` over arbitrary finite ground sets `E`.
* **Measure-theoretic Bernoulli bounds**: `PaperLib.Optimization.integral_min_sum_bernoulli_ge`
  and `PaperLib.Optimization.integral_min_card_gt_ge` lift the correlation-gap inequality to
  jointly independent Bernoulli indicators and level-set counts of independent real random
  variables on an arbitrary probability space.

## Main declarations

* `PaperLib.Matroid.finsetRk_unifOn`, `PaperLib.Matroid.finsetRk_unifOn_univ`,
  `PaperLib.Matroid.finsetRk_unif`
* `PaperLib.Optimization.binomialTruncExpectation`,
  `PaperLib.Optimization.binomialTruncExpectation_def`
* `PaperLib.Optimization.multilinearExt_finsetRk_unifOn_eq_binomialTruncExpectation`,
  `PaperLib.Optimization.multilinearExt_finsetRk_unif_comp_perm`
* `PaperLib.Optimization.uniformMatroidMultilinear_robinHood_le`,
  `PaperLib.Optimization.binomialTruncExpectation_mean_le_multilinearExt`
* `PaperLib.Optimization.binomialTruncExpectation_div_eq`,
  `PaperLib.Optimization.correlationGapConst_mul_min_le_binomialTruncExpectation`,
  `PaperLib.Optimization.uniformMatroidCorrelationGap`
* `PaperLib.Optimization.integral_min_sum_bernoulli_ge`,
  `PaperLib.Optimization.integral_min_card_gt_ge`

## References

* Minbo Gao, Zhengfeng Ji, Chenghua Liu, *A Correlation-Gap Bound for Nonlinear Gaussian PCA*,
  arXiv:2607.15035 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Matroid

open _root_.Matroid

/-- On any uniform matroid `unifOn E k`, the finite-subset rank of `S ⊆ E` equals `min S.card k`. -/
theorem finsetRk_unifOn {α : Type*} {E : Set α} (k : ℕ) {S : Finset α}
    (hSE : (S : Set α) ⊆ E) : (unifOn E k).finsetRk S = min S.card k := by
  rw [← Nat.cast_inj (R := ℕ∞), coe_finsetRk, unifOn_eRk_eq, Set.inter_eq_left.mpr hSE,
    Set.encard_coe_eq_coe_finsetCard]
  rcases le_total S.card k with hle | hle
  · rw [min_eq_left (Nat.cast_le.mpr hle), min_eq_left hle]
  · rw [min_eq_right (Nat.cast_le.mpr hle), min_eq_right hle]

/-- On `unifOn Set.univ k`, the finite-subset rank of any `S : Finset α` equals `min S.card k`. -/
@[simp] theorem finsetRk_unifOn_univ {α : Type*} (k : ℕ) (S : Finset α) :
    (unifOn Set.univ k).finsetRk S = min S.card k :=
  finsetRk_unifOn k (Set.subset_univ _)

/-- On `unif k n`, the finite-subset rank of any `S : Finset (Fin n)` equals `min S.card k`. -/
@[simp] theorem finsetRk_unif (k n : ℕ) (S : Finset (Fin n)) :
    (unif k n).finsetRk S = min S.card k := by
  rw [unif_def, finsetRk_unifOn_univ]

end PaperLib.Matroid

namespace PaperLib.Optimization

open Finset Filter MeasureTheory Real

/-! ### Truncated binomial expectation, symmetry, and Robin Hood descent -/

/-- The homogeneous truncated binomial expectation
$\sum_{k=0}^r \min(d, k) \binom{r}{k} p^k (1 - p)^{r - k}$. -/
def binomialTruncExpectation (d r : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (r + 1), (min d k : ℝ) * (r.choose k : ℝ) * p ^ k * (1 - p) ^ (r - k)

/-- Definitional formula for `PaperLib.Optimization.binomialTruncExpectation`. -/
theorem binomialTruncExpectation_def (d r : ℕ) (p : ℝ) :
    binomialTruncExpectation d r p =
      ∑ k ∈ Finset.range (r + 1),
        (min d k : ℝ) * (r.choose k : ℝ) * p ^ k * (1 - p) ^ (r - k) := by
  rw [binomialTruncExpectation]

private theorem multilinearExt_comp_equiv {E E' : Type*} [Fintype E] [Fintype E']
    (e : E ≃ E') (f : Finset E' → ℝ) (x : E' → ℝ) :
    multilinearExt (fun S ↦ f (S.map e.toEmbedding)) (x ∘ e) = multilinearExt f x := by
  classical
  simp only [multilinearExt_def, setExpectation_def, indepProdDist_eq_prod]
  rw [← Equiv.sum_comp (Equiv.finsetCongr e)
    (fun S' : Finset E' ↦ (∏ j : E', if j ∈ S' then x j else 1 - x j) * f S')]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Equiv.finsetCongr_apply]
  congr 1
  rw [← Equiv.prod_comp e
    (fun j : E' ↦ if j ∈ S.map e.toEmbedding then x j else 1 - x j)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

private theorem multilinearExt_finsetRk_unifOn_eq_fin {E : Type*} [Fintype E]
    (d : ℕ) (q : E → ℝ) (e : E ≃ Fin (Fintype.card E)) :
    multilinearExt (fun S : Finset E ↦ ((_root_.Matroid.unifOn Set.univ d).finsetRk S : ℝ)) q =
      multilinearExt
        (fun S : Finset (Fin (Fintype.card E)) ↦
          ((_root_.Matroid.unif d (Fintype.card E)).finsetRk S : ℝ))
        (q ∘ e.symm) := by
  have hfun : (fun S : Finset E ↦ ((_root_.Matroid.unifOn Set.univ d).finsetRk S : ℝ)) =
      fun S ↦ ((_root_.Matroid.unif d (Fintype.card E)).finsetRk (S.map e.toEmbedding) : ℝ) := by
    ext S; simp
  have hq : q = (q ∘ e.symm) ∘ e := by ext i; simp
  nth_rw 1 [hq, hfun]
  exact multilinearExt_comp_equiv e
    (fun S ↦ ((_root_.Matroid.unif d (Fintype.card E)).finsetRk S : ℝ)) (q ∘ e.symm)

/-- On constant marginals $q_i = p$, the multilinear extension of the rank-$d$ uniform matroid on
any finite ground set `E` reduces to `binomialTruncExpectation d (Fintype.card E) p`. -/
theorem multilinearExt_finsetRk_unifOn_eq_binomialTruncExpectation {E : Type*} [Fintype E]
    (d : ℕ) (p : ℝ) :
    multilinearExt (fun S : Finset E ↦ ((_root_.Matroid.unifOn Set.univ d).finsetRk S : ℝ))
        (fun _ ↦ p) =
      binomialTruncExpectation d (Fintype.card E) p := by
  classical
  rw [multilinearExt_def, setExpectation_def, binomialTruncExpectation_def]
  have hmaps : ∀ S ∈ (univ : Finset (Finset E)), S.card ∈ range (Fintype.card E + 1) :=
    fun S _ ↦ mem_range.mpr (Nat.lt_succ_of_le S.card_le_univ)
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun k _ ↦ ?_
  have hfilter : (univ : Finset (Finset E)).filter (fun S : Finset E ↦ S.card = k) =
      (univ : Finset E).powersetCard k := by
    ext S; simp [mem_powersetCard]
  have hcongr :
      ∑ S ∈ (univ : Finset (Finset E)) with S.card = k,
          indepProdDist (fun _ : E ↦ p) S *
            ((_root_.Matroid.unifOn Set.univ d).finsetRk S : ℝ) =
        ∑ _S ∈ (univ : Finset E).powersetCard k,
          (min d k : ℝ) * p ^ k * (1 - p) ^ (Fintype.card E - k) := by
    rw [← hfilter]
    refine sum_congr rfl fun S hS ↦ ?_
    have hScard : S.card = k := (mem_filter.mp hS).2
    have hScompl : Sᶜ.card = Fintype.card E - k := by rw [card_compl, hScard]
    rw [indepProdDist_eq_prod, prod_ite, filter_mem_eq_inter, univ_inter,
      filter_notMem_eq_sdiff, ← compl_eq_univ_sdiff, prod_const, prod_const, hScard, hScompl,
      PaperLib.Matroid.finsetRk_unifOn_univ, hScard, min_comm k d, Nat.cast_min]
    ring
  rw [hcongr, sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
  ring

private theorem multilinearExt_finsetRk_unif_const (d r : ℕ) (p : ℝ) :
    multilinearExt (fun S : Finset (Fin r) ↦ ((_root_.Matroid.unif d r).finsetRk S : ℝ))
        (fun _ ↦ p) =
      binomialTruncExpectation d r p := by
  simpa [_root_.Matroid.unif_def, Fintype.card_fin] using
    multilinearExt_finsetRk_unifOn_eq_binomialTruncExpectation (E := Fin r) d p

/-- The multilinear extension of `Matroid.unif d r` is invariant under coordinate permutations.
-/
theorem multilinearExt_finsetRk_unif_comp_perm {r : ℕ} (d : ℕ) (q : Fin r → ℝ)
    (σ : Equiv.Perm (Fin r)) :
    multilinearExt (fun S ↦ ((_root_.Matroid.unif d r).finsetRk S : ℝ)) (q ∘ σ) =
      multilinearExt (fun S ↦ ((_root_.Matroid.unif d r).finsetRk S : ℝ)) q := by
  have hfun : (fun S : Finset (Fin r) ↦ ((_root_.Matroid.unif d r).finsetRk S : ℝ)) =
      fun S ↦ ((_root_.Matroid.unif d r).finsetRk (S.map σ.toEmbedding) : ℝ) := by
    ext S; simp
  nth_rw 1 [hfun]
  exact multilinearExt_comp_equiv σ
    (fun S : Finset (Fin r) ↦ ((_root_.Matroid.unif d r).finsetRk S : ℝ)) q

private theorem sum_powerset_insert {α : Type*} [DecidableEq α] {U : Finset α} {a : α}
    (ha : a ∉ U) (F : Finset α → ℝ) :
    ∑ S ∈ (insert a U).powerset, F S = ∑ T ∈ U.powerset, (F T + F (insert a T)) := by
  rw [powerset_insert, sum_union, sum_image, ← sum_add_distrib]
  · intro T₁ hT₁ T₂ hT₂ h
    have h₁ : a ∉ T₁ := fun hmem ↦ ha (mem_powerset.mp hT₁ hmem)
    have h₂ : a ∉ T₂ := fun hmem ↦ ha (mem_powerset.mp hT₂ hmem)
    rw [← erase_insert h₁, h, erase_insert h₂]
  · rw [disjoint_left]
    intro S hS₁ hS₂
    rcases mem_image.mp hS₂ with ⟨T, _, rfl⟩
    exact ha (mem_powerset.mp hS₁ (mem_insert_self a T))

private theorem min_second_diff_nonpos (d m : ℕ) :
    ((min d (m + 2) : ℕ) : ℝ) - 2 * ((min d (m + 1) : ℕ) : ℝ) + ((min d m : ℕ) : ℝ) ≤ 0 := by
  have h : (min d (m + 2) : ℤ) - 2 * (min d (m + 1) : ℤ) + (min d m : ℤ) ≤ 0 := by omega
  exact_mod_cast h

/-- A Robin Hood transfer from a larger coordinate to a smaller coordinate decreases the
multilinear extension of the rank-$d$ uniform matroid. -/
theorem uniformMatroidMultilinear_robinHood_le {r : ℕ} (d : ℕ) {q : Fin r → ℝ}
    (hq : ∀ k, q k ∈ Set.Icc 0 1) (i j : Fin r) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ q i - q j) :
    multilinearExt (fun S ↦ ((_root_.Matroid.unif d r).finsetRk S : ℝ))
        (TauCeti.robinHood q i j δ) ≤
      multilinearExt (fun S ↦ ((_root_.Matroid.unif d r).finsetRk S : ℝ)) q := by
  rcases eq_or_ne i j with rfl | hij
  · simp
  simp only [multilinearExt_def, setExpectation_def, indepProdDist_eq_prod,
    PaperLib.Matroid.finsetRk_unif]
  set x := TauCeti.robinHood q i j δ
  set U : Finset (Fin r) := (univ.erase i).erase j
  have hjU : j ∉ U := notMem_erase j _
  have hiU : i ∉ U := fun h ↦ notMem_erase i univ (mem_of_mem_erase h)
  have hijU : i ∉ insert j U := by simp [hij, hiU]
  have huniv : insert i (insert j U) = univ := by
    ext k; simp only [U, mem_insert, mem_erase, mem_univ, and_true]; tauto
  have hpow : (univ : Finset (Finset (Fin r))) = (insert i (insert j U)).powerset := by
    rw [huniv]; ext S; simp
  let F (y : Fin r → ℝ) (S : Finset (Fin r)) : ℝ :=
    (∏ k : Fin r, if k ∈ S then y k else 1 - y k) * ((min S.card d : ℕ) : ℝ)
  change ∑ S : Finset (Fin r), F x S ≤ ∑ S : Finset (Fin r), F q S
  rw [hpow, sum_powerset_insert hijU (F x), sum_powerset_insert hijU (F q),
    sum_powerset_insert hjU, sum_powerset_insert hjU]
  refine sum_le_sum fun T hT ↦ ?_
  have hiT : i ∉ T := fun h ↦ hiU (mem_powerset.mp hT h)
  have hjT : j ∉ T := fun h ↦ hjU (mem_powerset.mp hT h)
  have hijT : i ∉ insert j T := by simp [hij, hiT]
  have hprod (y : Fin r → ℝ) (S : Finset (Fin r)) :
      (∏ k : Fin r, if k ∈ S then y k else 1 - y k) =
        (if i ∈ S then y i else 1 - y i) * (if j ∈ S then y j else 1 - y j) *
          ∏ k ∈ U, (if k ∈ S then y k else 1 - y k) := by
    rw [← huniv, prod_insert hijU, prod_insert hjU, mul_assoc]
  have hU_eq (y : Fin r → ℝ) (hy : ∀ k ∈ U, y k = q k) (S : Finset (Fin r))
      (hS : ∀ k ∈ U, (k ∈ S ↔ k ∈ T)) :
      ∏ k ∈ U, (if k ∈ S then y k else 1 - y k) =
        ∏ k ∈ U, (if k ∈ T then q k else 1 - q k) :=
    prod_congr rfl fun k hk ↦ by rw [hy k hk, if_congr (hS k hk) rfl rfl]
  have hxU : ∀ k ∈ U, x k = q k := fun k hk ↦
    TauCeti.robinHood_apply_of_ne q (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1 δ
  have hTi_U : ∀ k ∈ U, (k ∈ insert i T ↔ k ∈ T) := fun k hk ↦ by
    simp [(mem_erase.mp (mem_erase.mp hk).2).1]
  have hTj_U : ∀ k ∈ U, (k ∈ insert j T ↔ k ∈ T) := fun k hk ↦ by simp [(mem_erase.mp hk).1]
  have hTij_U : ∀ k ∈ U, (k ∈ insert i (insert j T) ↔ k ∈ T) := fun k hk ↦ by
    simp [(mem_erase.mp (mem_erase.mp hk).2).1, (mem_erase.mp hk).1]
  set W : ℝ := ∏ k ∈ U, (if k ∈ T then q k else 1 - q k)
  have hW : 0 ≤ W := prod_nonneg fun k _ ↦ by
    split_ifs
    · exact (hq k).1
    · linarith [(hq k).2]
  have hcard_i : (insert i T).card = T.card + 1 := card_insert_of_notMem hiT
  have hcard_j : (insert j T).card = T.card + 1 := card_insert_of_notMem hjT
  have hcard_ij : (insert i (insert j T)).card = T.card + 2 := by
    rw [card_insert_of_notMem hijT, hcard_j]
  have hval (y : Fin r → ℝ) (hy : ∀ k ∈ U, y k = q k) :
      (F y T + F y (insert i T)) + (F y (insert j T) + F y (insert i (insert j T))) =
        W * (((min d T.card : ℕ) : ℝ) * (1 - y i) * (1 - y j) +
          ((min d (T.card + 1) : ℕ) : ℝ) * ((1 - y i) * y j + y i * (1 - y j)) +
          ((min d (T.card + 2) : ℕ) : ℝ) * (y i * y j)) := by
    dsimp only [F]
    rw [hprod y T, hprod y (insert i T), hprod y (insert j T), hprod y (insert i (insert j T)),
      hU_eq y hy T (fun _ _ ↦ Iff.rfl), hU_eq y hy (insert i T) hTi_U,
      hU_eq y hy (insert j T) hTj_U, hU_eq y hy (insert i (insert j T)) hTij_U,
      hcard_i, hcard_j, hcard_ij, min_comm T.card d, min_comm (T.card + 1) d,
      min_comm (T.card + 2) d]
    simp only [mem_insert, hiT, hjT, hij, hij.symm, or_true, or_false, ite_true, ite_false,
      Nat.cast_min]
    ring
  rw [hval x hxU, hval q (fun _ _ ↦ rfl)]
  dsimp only [x]
  rw [TauCeti.robinHood_apply_left q hij δ, TauCeti.robinHood_apply_right q hij δ]
  have _hdiff :
      W * (((min d T.card : ℕ) : ℝ) * (1 - (q i - δ)) * (1 - (q j + δ)) +
        ((min d (T.card + 1) : ℕ) : ℝ) *
          ((1 - (q i - δ)) * (q j + δ) + (q i - δ) * (1 - (q j + δ))) +
        ((min d (T.card + 2) : ℕ) : ℝ) * ((q i - δ) * (q j + δ))) -
      W * (((min d T.card : ℕ) : ℝ) * (1 - q i) * (1 - q j) +
        ((min d (T.card + 1) : ℕ) : ℝ) * ((1 - q i) * q j + q i * (1 - q j)) +
        ((min d (T.card + 2) : ℕ) : ℝ) * (q i * q j)) =
      W * (((min d (T.card + 2) : ℕ) : ℝ) -
        2 * ((min d (T.card + 1) : ℕ) : ℝ) + ((min d T.card : ℕ) : ℝ)) *
        (δ * (q i - q j - δ)) := by ring
  have hle : W * (((min d (T.card + 2) : ℕ) : ℝ) -
      2 * ((min d (T.card + 1) : ℕ) : ℝ) + ((min d T.card : ℕ) : ℝ)) *
      (δ * (q i - q j - δ)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hW (min_second_diff_nonpos d T.card))
      (mul_nonneg hδ (sub_nonneg.mpr hδ'))
  linarith

private theorem prefixSum_const_mean_le_of_antitone {r : ℕ} {y : Fin r → ℝ} (hy : Antitone y)
    (k : ℕ) :
    TauCeti.prefixSum k (fun _ : Fin r ↦ (∑ i : Fin r, y i) / (r : ℝ)) ≤
      TauCeti.prefixSum k y := by
  rcases eq_zero_or_pos r with rfl | hr
  · simp [TauCeti.prefixSum_def]
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  simp only [TauCeti.prefixSum_def]
  set A : Finset (Fin r) := univ.filter (fun i : Fin r ↦ i.val < k)
  set B : Finset (Fin r) := univ.filter (fun i : Fin r ↦ ¬i.val < k)
  rw [sum_const, nsmul_eq_mul, mul_div_assoc', div_le_iff₀ hr0]
  have hcard : (A.card : ℝ) + (B.card : ℝ) = (r : ℝ) := by
    exact_mod_cast (card_filter_add_card_filter_not (fun i : Fin r ↦ i.val < k)).trans
      (by rw [card_univ, Fintype.card_fin])
  have hsum : ∑ i ∈ A, y i + ∑ j ∈ B, y j = ∑ i : Fin r, y i :=
    sum_filter_add_sum_filter_not univ (fun i : Fin r ↦ i.val < k) y
  have hcross : (A.card : ℝ) * ∑ j ∈ B, y j ≤ (B.card : ℝ) * ∑ i ∈ A, y i := by
    have h1 : (A.card : ℝ) * ∑ j ∈ B, y j = ∑ _i ∈ A, ∑ j ∈ B, y j := by
      rw [sum_const, nsmul_eq_mul]
    have h2 : (B.card : ℝ) * ∑ i ∈ A, y i = ∑ i ∈ A, ∑ _j ∈ B, y i := by
      rw [sum_comm, sum_const, nsmul_eq_mul]
    rw [h1, h2]
    refine sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦ hy ?_
    have hi' : i.val < k := (mem_filter.mp hi).2
    have hj' : ¬j.val < k := (mem_filter.mp hj).2
    exact Fin.le_def.mpr (by omega)
  calc
    (A.card : ℝ) * ∑ i : Fin r, y i =
        (A.card : ℝ) * (∑ i ∈ A, y i + ∑ j ∈ B, y j) := by rw [← hsum]
    _ = (A.card : ℝ) * ∑ i ∈ A, y i + (A.card : ℝ) * ∑ j ∈ B, y j := by ring
    _ ≤ (A.card : ℝ) * ∑ i ∈ A, y i + (B.card : ℝ) * ∑ i ∈ A, y i := by linarith
    _ = ((A.card : ℝ) + (B.card : ℝ)) * ∑ i ∈ A, y i := by ring
    _ = (∑ i ∈ A, y i) * (r : ℝ) := by rw [hcard, mul_comm]

/-- Replacing inhomogeneous Bernoulli marginals $q_1, \dots, q_r \in [0, 1]$ by their average
$(\sum_i q_i) / r$ does not increase the uniform-matroid multilinear extension. -/
theorem binomialTruncExpectation_mean_le_multilinearExt {r : ℕ} (d : ℕ) {q : Fin r → ℝ}
    (hq : ∀ i, q i ∈ Set.Icc 0 1) :
    binomialTruncExpectation d r ((∑ i : Fin r, q i) / (r : ℝ)) ≤
      multilinearExt (fun S ↦ ((_root_.Matroid.unif d r).finsetRk S : ℝ)) q := by
  rcases eq_zero_or_pos r with rfl | hr
  · rw [← multilinearExt_finsetRk_unif_const d 0, Subsingleton.elim (fun _ : Fin 0 ↦ _) q]
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  set σ : Equiv.Perm (Fin r) := Tuple.sort (OrderDual.toDual ∘ q)
  set y : Fin r → ℝ := q ∘ σ
  have hy_anti : Antitone y := fun a b hab ↦
    OrderDual.toDual_le_toDual.mp (Tuple.monotone_sort (OrderDual.toDual ∘ q) hab)
  have hy_sum : ∑ i : Fin r, y i = ∑ i : Fin r, q i := Equiv.sum_comp σ q
  have hy_mem : ∀ i, y i ∈ Set.Icc 0 1 := fun i ↦ hq (σ i)
  set p : ℝ := (∑ i : Fin r, q i) / (r : ℝ)
  set K : Set (Fin r → ℝ) :=
    {x | (∀ i, x i ∈ Set.Icc 0 1) ∧
      multilinearExt (fun S ↦ ((_root_.Matroid.unif d r).finsetRk S : ℝ)) x ≤
        multilinearExt (fun S ↦ ((_root_.Matroid.unif d r).finsetRk S : ℝ)) q}
  have hK : ∀ x ∈ K, ∀ (i j : Fin r) (δ : ℝ), 0 ≤ δ → δ ≤ x i - x j →
      TauCeti.robinHood x i j δ ∈ K := by
    rintro x ⟨hx01, hxq⟩ i j δ hδ hδ'
    refine ⟨fun k ↦ ?_,
      (uniformMatroidMultilinear_robinHood_le d hx01 i j hδ hδ').trans hxq⟩
    rcases eq_or_ne i j with rfl | hij
    · simpa using hx01 k
    by_cases hki : k = i
    · subst hki; rw [TauCeti.robinHood_apply_left x hij δ]
      exact ⟨by linarith [(hx01 j).1], by linarith [(hx01 k).2]⟩
    by_cases hkj : k = j
    · subst hkj; rw [TauCeti.robinHood_apply_right x hij δ]
      exact ⟨by linarith [(hx01 k).1], by linarith [(hx01 i).2]⟩
    · rw [TauCeti.robinHood_apply_of_ne x hki hkj δ]; exact hx01 k
  have hyK : y ∈ K := ⟨hy_mem, (multilinearExt_finsetRk_unif_comp_perm d q σ).le⟩
  have hcK : (fun _ : Fin r ↦ p) ∈ K := by
    refine TauCeti.mem_of_prefixSum_le_of_sum_eq hK hyK antitone_const (fun k ↦ ?_) ?_
    · simpa [p, hy_sum] using prefixSum_const_mean_le_of_antitone hy_anti k
    · simp [p, hy_sum, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hr0]
  rw [← multilinearExt_finsetRk_unif_const d r p]
  exact hcK.2

/-! ### Exact value at $p = d / r$, concavity, and uniform-matroid correlation gap -/

private def binomTerm (n k : ℕ) (p : ℝ) : ℝ :=
  (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

private def binomTelescope (n k : ℕ) (p : ℝ) : ℝ :=
  (n.choose k : ℝ) * (k : ℝ) * p ^ (k - 1) * (1 - p) ^ (n - k)

private theorem binomTelescope_zero (n : ℕ) (p : ℝ) : binomTelescope n 0 p = 0 := by
  simp [binomTelescope]

private theorem choose_mul_sub_cast (n k : ℕ) :
    (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) = (n.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
  exact_mod_cast (Nat.choose_succ_right_eq n k).symm

private theorem binomTelescope_succ {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (p : ℝ) :
    binomTelescope n (k + 1) p = (n : ℝ) * binomTerm (n - 1) k p := by
  dsimp only [binomTelescope, binomTerm]
  have hchoose : (n.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
      (n : ℝ) * ((n - 1).choose k : ℝ) := by
    have h := Nat.add_one_mul_choose_eq (n - 1) k
    rw [Nat.sub_add_cancel hn] at h
    exact_mod_cast h.symm
  rw [Nat.add_sub_cancel, show n - (k + 1) = n - 1 - k by omega]
  linear_combination (p ^ k * (1 - p) ^ (n - 1 - k)) * hchoose

private theorem sum_binomTerm (n : ℕ) (p : ℝ) :
    ∑ k ∈ range (n + 1), binomTerm n k p = 1 := by
  have h := (add_pow p (1 - p) n).symm
  rw [add_sub_cancel, one_pow] at h
  refine (sum_congr rfl fun k _ ↦ ?_).trans h
  dsimp only [binomTerm]; ring

private theorem sum_mul_sub_binomTerm {n m : ℕ} (hm : m ≤ n) (p : ℝ) :
    ∑ k ∈ range m, ((k : ℝ) - (n : ℝ) * p) * binomTerm n k p =
      -(m : ℝ) * (n.choose m : ℝ) * p ^ m * (1 - p) ^ (n + 1 - m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih (by omega)]
    dsimp only [binomTerm]
    have hchoose := choose_mul_sub_cast n m
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at hchoose
    rw [show n + 1 - m = (n - m) + 1 by omega, show n + 1 - (m + 1) = n - m by omega,
      pow_succ, pow_succ, Nat.cast_add, Nat.cast_one]
    linear_combination -(p ^ m * (1 - p) ^ (n - m) * p) * hchoose

private theorem binomialTruncExpectation_sub_eq {d r : ℕ} (hdr : d ≤ r) (p : ℝ) :
    binomialTruncExpectation d r p - (d : ℝ) =
      ∑ k ∈ range d, ((k : ℝ) - (d : ℝ)) * binomTerm r k p := by
  have hd1 : (d : ℝ) = ∑ k ∈ range (r + 1), (d : ℝ) * binomTerm r k p := by
    rw [← mul_sum, sum_binomTerm, mul_one]
  have hdiff : binomialTruncExpectation d r p - (d : ℝ) =
      ∑ k ∈ range (r + 1),
        (min (d : ℝ) (k : ℝ) * (r.choose k : ℝ) * p ^ k * (1 - p) ^ (r - k) -
          (d : ℝ) * binomTerm r k p) := by
    rw [sum_sub_distrib, ← binomialTruncExpectation_def, ← hd1]
  rw [hdiff, ← sum_subset (range_mono (Nat.le_succ_of_le hdr))]
  · refine sum_congr rfl fun k hk ↦ ?_
    rw [min_eq_right (Nat.cast_le.mpr (mem_range.mp hk).le)]
    dsimp only [binomTerm]; ring
  · intro k _ hkd
    rw [min_eq_left (Nat.cast_le.mpr (not_lt.mp (mt mem_range.mpr hkd)))]
    dsimp only [binomTerm]; ring

/-- At $p = d / r$ with $1 \le d \le r$, the truncated binomial expectation equals
$d\,c_{d, r}$. -/
theorem binomialTruncExpectation_div_eq {d r : ℕ} (hd : 1 ≤ d) (hdr : d ≤ r) :
    binomialTruncExpectation d r ((d : ℝ) / (r : ℝ)) = (d : ℝ) * correlationGapConst d r := by
  have hr : 0 < r := lt_of_lt_of_le Nat.zero_lt_one (hd.trans hdr)
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have h := binomialTruncExpectation_sub_eq hdr ((d : ℝ) / (r : ℝ))
  have hrp : (r : ℝ) * ((d : ℝ) / (r : ℝ)) = (d : ℝ) := mul_div_cancel₀ (d : ℝ) hr0
  have hsum : ∑ k ∈ range d, ((k : ℝ) - (d : ℝ)) * binomTerm r k ((d : ℝ) / (r : ℝ)) =
      -(d : ℝ) * (r.choose d : ℝ) * ((d : ℝ) / (r : ℝ)) ^ d *
        (1 - (d : ℝ) / (r : ℝ)) ^ (r + 1 - d) := by
    refine (sum_congr rfl fun k _ ↦ ?_).trans (sum_mul_sub_binomTerm hdr ((d : ℝ) / (r : ℝ)))
    rw [hrp]
  rw [correlationGapConst_def]
  linarith

private theorem hasDerivAt_binomTerm (n k : ℕ) (p : ℝ) :
    HasDerivAt (binomTerm n k) (binomTelescope n k p - binomTelescope n (k + 1) p) p := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (n.choose k : ℝ) * x ^ k)
      ((n.choose k : ℝ) * ((k : ℝ) * p ^ (k - 1))) p :=
    (hasDerivAt_pow k p).const_mul (n.choose k : ℝ)
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (n - k))
      (((n - k : ℕ) : ℝ) * (1 - p) ^ (n - k - 1) * (-1)) p :=
    (hasDerivAt_pow (n - k) (1 - p)).comp p (by simpa using (hasDerivAt_id p).const_sub (1 : ℝ))
  refine (h1.mul h2).congr_deriv ?_
  dsimp only [binomTelescope]
  have hchoose := choose_mul_sub_cast n k
  rw [Nat.add_sub_cancel, show n - (k + 1) = n - k - 1 by omega]
  linear_combination -(p ^ k * (1 - p) ^ (n - k - 1)) * hchoose

private theorem hasDerivAt_sum_binomTerm (n m : ℕ) (p : ℝ) :
    HasDerivAt (fun x ↦ ∑ k ∈ range m, binomTerm n k x) (-binomTelescope n m p) p := by
  have h := HasDerivAt.fun_sum (u := range m) (A := fun k x ↦ binomTerm n k x)
    (A' := fun k ↦ binomTelescope n k p - binomTelescope n (k + 1) p)
    (fun k _ ↦ hasDerivAt_binomTerm n k p)
  refine h.congr_deriv ?_
  rw [sum_range_sub' (fun k ↦ binomTelescope n k p) m, binomTelescope_zero, zero_sub]

private theorem binomialTruncExpectation_eq_sub_sum {d r : ℕ} (hdr : d ≤ r) (p : ℝ) :
    binomialTruncExpectation d r p =
      (d : ℝ) - ∑ j ∈ range d, ∑ k ∈ range (j + 1), binomTerm r k p := by
  induction d with
  | zero => simp [binomialTruncExpectation_def]
  | succ d ih =>
    rw [sum_range_succ, Nat.cast_add, Nat.cast_one]
    have hdiff : binomialTruncExpectation (d + 1) r p - binomialTruncExpectation d r p +
        ∑ k ∈ range (d + 1), binomTerm r k p = 1 := by
      rw [← sum_binomTerm r p, binomialTruncExpectation_def, binomialTruncExpectation_def,
        ← sum_sub_distrib]
      have hsub : range (d + 1) ⊆ range (r + 1) := range_mono (Nat.le_succ_of_le hdr)
      have hite : ∑ k ∈ range (d + 1), binomTerm r k p =
          ∑ k ∈ range (r + 1), if k < d + 1 then binomTerm r k p else 0 := by
        rw [← sum_subset hsub (fun k _ hk ↦ by simp [mt mem_range.mpr hk])]
        exact sum_congr rfl fun k hk ↦ by simp [mem_range.mp hk]
      rw [hite, ← sum_add_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      dsimp only [binomTerm]
      by_cases hk : k < d + 1
      · rw [min_eq_right (Nat.cast_le.mpr hk.le),
          min_eq_right (Nat.cast_le.mpr (Nat.le_of_lt_succ hk))]
        simp only [hk, ite_true]; ring
      · rw [min_eq_left (Nat.cast_le.mpr (not_lt.mp hk)),
          min_eq_left (Nat.cast_le.mpr (by omega))]
        simp only [hk, ite_false, Nat.cast_add, Nat.cast_one]; ring
    have ih' := ih (by omega)
    linarith

private theorem hasDerivAt_binomialTruncExpectation {d r : ℕ} (hd : 1 ≤ d) (hdr : d ≤ r)
    (p : ℝ) :
    HasDerivAt (binomialTruncExpectation d r)
      ((r : ℝ) * ∑ j ∈ range d, binomTerm (r - 1) j p) p := by
  have hr : 1 ≤ r := hd.trans hdr
  have hfun : binomialTruncExpectation d r =
      fun x ↦ (d : ℝ) - ∑ j ∈ range d, ∑ k ∈ range (j + 1), binomTerm r k x :=
    funext (binomialTruncExpectation_eq_sub_sum hdr)
  rw [hfun]
  have hsum := HasDerivAt.fun_sum (u := range d)
    (A := fun j x ↦ ∑ k ∈ range (j + 1), binomTerm r k x)
    (A' := fun j ↦ -binomTelescope r (j + 1) p)
    (fun j _ ↦ hasDerivAt_sum_binomTerm r (j + 1) p)
  refine ((hasDerivAt_const p (d : ℝ)).sub hsum).congr_deriv ?_
  rw [zero_sub, sum_neg_distrib, neg_neg, mul_sum]
  exact sum_congr rfl fun j _ ↦ binomTelescope_succ hr j p

private theorem binomTerm_nonneg (n k : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    0 ≤ binomTerm n k p :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1 _))
    (pow_nonneg (by linarith [hp.2]) _)

private theorem binomTelescope_nonneg (n k : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    0 ≤ binomTelescope n k p :=
  mul_nonneg
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg hp.1 _))
    (pow_nonneg (by linarith [hp.2]) _)

private theorem monotoneOn_binomialTruncExpectation {d r : ℕ} (hd : 1 ≤ d) (hdr : d ≤ r) :
    MonotoneOn (binomialTruncExpectation d r) (Set.Icc 0 1) := by
  have hderiv := hasDerivAt_binomialTruncExpectation hd hdr
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
    (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hderiv x).hasDerivWithinAt) fun x hx ↦
    mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun j _ ↦ binomTerm_nonneg _ _ (interior_subset hx))

private theorem concaveOn_binomialTruncExpectation {d r : ℕ} (hd : 1 ≤ d) (hdr : d ≤ r) :
    ConcaveOn ℝ (Set.Icc 0 1) (binomialTruncExpectation d r) := by
  have hderiv1 := hasDerivAt_binomialTruncExpectation hd hdr
  have hderiv2 (x : ℝ) := (hasDerivAt_sum_binomTerm (r - 1) d x).const_mul (r : ℝ)
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1)
    (fun x _ ↦ (hderiv1 x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hderiv1 x).hasDerivWithinAt)
    (fun x _ ↦ (hderiv2 x).hasDerivWithinAt) fun x hx ↦
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (neg_nonpos.mpr (binomTelescope_nonneg _ _ (interior_subset hx)))

private theorem binomialTruncExpectation_zero (d r : ℕ) :
    binomialTruncExpectation d r 0 = 0 := by
  rw [binomialTruncExpectation_def]
  refine sum_eq_zero fun k _ ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk <;> simp [zero_pow, *]

/-- For $1 \le d < r$ and $p \in [0, 1]$, the truncated binomial expectation is bounded below by
$c_{d, r} \min(d, r p)$. -/
theorem correlationGapConst_mul_min_le_binomialTruncExpectation {d r : ℕ} (hd : 1 ≤ d)
    (hdr : d < r) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    correlationGapConst d r * min (d : ℝ) ((r : ℝ) * p) ≤ binomialTruncExpectation d r p := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hdr)
  set p₀ : ℝ := (d : ℝ) / (r : ℝ)
  have hp₀_mem : p₀ ∈ Set.Icc 0 1 :=
    ⟨div_nonneg hd0.le hr0.le, div_le_one_of_le₀ (Nat.cast_le.mpr hdr.le) hr0.le⟩
  have hmono := monotoneOn_binomialTruncExpectation hd hdr.le
  have hconc := concaveOn_binomialTruncExpectation hd hdr.le
  rcases le_total ((r : ℝ) * p) (d : ℝ) with hrp | hrp
  · rw [min_eq_right hrp]
    set t : ℝ := (r : ℝ) * p / (d : ℝ)
    have ht0 : 0 ≤ t := div_nonneg (mul_nonneg hr0.le hp.1) hd0.le
    have ht1 : t ≤ 1 := div_le_one_of_le₀ hrp hd0.le
    have hpt : (1 - t) • (0 : ℝ) + t • p₀ = p := by
      simp only [p₀, t, smul_eq_mul, mul_zero, zero_add]; field_simp
    have hsec := hconc.2 (Set.left_mem_Icc.mpr zero_le_one) hp₀_mem (sub_nonneg.mpr ht1) ht0
      (sub_add_cancel 1 t)
    rw [hpt, binomialTruncExpectation_zero, smul_zero, zero_add, smul_eq_mul,
      binomialTruncExpectation_div_eq hd hdr.le] at hsec
    have hsec' : t * ((d : ℝ) * correlationGapConst d r) =
        correlationGapConst d r * ((r : ℝ) * p) := by simp only [t]; field_simp
    linarith
  · rw [min_eq_left hrp]
    have hle := hmono hp₀_mem hp ((div_le_iff₀' hr0).mpr hrp)
    rwa [binomialTruncExpectation_div_eq hd hdr.le, mul_comm] at hle

/-- **Uniform-matroid correlation gap (multilinear form)**: for any finite ground set `E`, rank
$1 \le d < |E|$, and marginal probabilities $q : E \to [0, 1]$, the multilinear extension of the
rank-$d$ uniform matroid satisfies $\mathrm{multilinearExt}\,(\mathrm{rk}_{U_{d, E}})\,q \ge$
$c_{d, |E|} \min(d, \sum_{i \in E} q_i)$. -/
theorem uniformMatroidCorrelationGap {E : Type*} [Fintype E] {d : ℕ} (hd : 1 ≤ d)
    (hdE : d < Fintype.card E) {q : E → ℝ} (hq : ∀ i, q i ∈ Set.Icc 0 1) :
    correlationGapConst d (Fintype.card E) * min (d : ℝ) (∑ i : E, q i) ≤
      multilinearExt
        (fun S : Finset E ↦ ((_root_.Matroid.unifOn Set.univ d).finsetRk S : ℝ)) q := by
  set r : ℕ := Fintype.card E
  let e : E ≃ Fin r := Fintype.equivFin E
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hdE)
  set p : ℝ := (∑ i : E, q i) / (r : ℝ)
  have hp : p ∈ Set.Icc 0 1 := by
    refine ⟨div_nonneg (sum_nonneg fun i _ ↦ (hq i).1) hr0.le, div_le_one_of_le₀ ?_ hr0.le⟩
    exact (sum_le_sum fun i _ ↦ (hq i).2).trans_eq (by simp [r])
  have hrp : (r : ℝ) * p = ∑ i : E, q i := mul_div_cancel₀ _ hr0.ne'
  have hsum_eq : ∑ j : Fin r, (q ∘ e.symm) j = ∑ i : E, q i := Equiv.sum_comp e.symm q
  have hp_eq : p = (∑ j : Fin r, (q ∘ e.symm) j) / (r : ℝ) := by rw [hsum_eq]
  have hmult := multilinearExt_finsetRk_unifOn_eq_fin d q e
  calc
    correlationGapConst d r * min (d : ℝ) (∑ i : E, q i) =
        correlationGapConst d r * min (d : ℝ) ((r : ℝ) * p) := by rw [hrp]
    _ ≤ binomialTruncExpectation d r p :=
        correlationGapConst_mul_min_le_binomialTruncExpectation hd hdE hp
    _ ≤ multilinearExt (fun S : Finset (Fin r) ↦ ((_root_.Matroid.unif d r).finsetRk S : ℝ))
          (q ∘ e.symm) := by
        rw [hp_eq]
        exact binomialTruncExpectation_mean_le_multilinearExt d (fun j ↦ hq (e.symm j))
    _ = multilinearExt
          (fun S : Finset E ↦ ((_root_.Matroid.unifOn Set.univ d).finsetRk S : ℝ)) q :=
        hmult.symm

/-! ### Measure-theoretic uniform-matroid Bernoulli bounds -/

/-- **Uniform-matroid Bernoulli bound**: for jointly independent $\{0, 1\}$-valued random
variables $I_1, \dots, I_r$ on a probability space $(\Omega, P)$ and $1 \le d < r$,
$\mathbb{E}[\min(d, \sum_{i=1}^r I_i)] \ge c_{d, r} \min(d, \sum_{i=1}^r \mathbb{E}[I_i])$. -/
theorem integral_min_sum_bernoulli_ge {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {r d : ℕ} (hd : 1 ≤ d) (hdr : d < r) {I : Fin r → Ω → ℝ}
    (hmeas : ∀ i, Measurable (I i)) (hindep : ProbabilityTheory.iIndepFun I P)
    (h01 : ∀ i ω, I i ω = 0 ∨ I i ω = 1) :
    correlationGapConst d r * min (d : ℝ) (∑ i : Fin r, ∫ ω, I i ω ∂P) ≤
      ∫ ω, min (d : ℝ) (∑ i : Fin r, I i ω) ∂P := by
  let A (i : Fin r) : Set Ω := (I i) ⁻¹' {(1 : ℝ)}
  have hA_meas (i : Fin r) : MeasurableSet (A i) := hmeas i (measurableSet_singleton 1)
  have hI_ind (i : Fin r) : I i = Set.indicator (A i) (fun _ ↦ (1 : ℝ)) := by
    ext ω; rcases h01 i ω with h | h <;> simp [A, h]
  let q (i : Fin r) : ℝ := P.real (A i)
  have hq_int (i : Fin r) : ∫ ω, I i ω ∂P = q i := by
    rw [hI_ind i, integral_indicator_const _ (hA_meas i), smul_eq_mul, mul_one]
  have hq01 (i : Fin r) : q i ∈ Set.Icc 0 1 :=
    ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
  let E (S : Finset (Fin r)) (i : Fin r) : Set Ω :=
    (I i) ⁻¹' (if i ∈ S then ({1} : Set ℝ) else {0})
  let C (S : Finset (Fin r)) : Set Ω := ⋂ i : Fin r, E S i
  have hE_meas (S : Finset (Fin r)) (i : Fin r) : MeasurableSet (E S i) :=
    hmeas i (by split_ifs <;> exact measurableSet_singleton _)
  have hC_meas (S : Finset (Fin r)) : MeasurableSet (C S) := MeasurableSet.iInter (hE_meas S)
  have hC_prob (S : Finset (Fin r)) : P.real (C S) = indepProdDist q S := by
    have hind : P (C S) = ∏ i : Fin r, P (E S i) :=
      hindep.meas_iInter fun i ↦ ⟨if i ∈ S then {1} else {0},
        by split_ifs <;> exact measurableSet_singleton _, rfl⟩
    rw [measureReal_def, hind, ENNReal.toReal_prod, indepProdDist_eq_prod]
    refine prod_congr rfl fun i _ ↦ ?_
    change P.real (E S i) = if i ∈ S then q i else 1 - q i
    by_cases hiS : i ∈ S
    · simp [E, A, q, hiS]
    · simp only [E, hiS, ite_false]
      have hcompl : (I i) ⁻¹' {(0 : ℝ)} = (A i)ᶜ := by
        ext ω; rcases h01 i ω with h | h <;> simp [A, h]
      rw [hcompl, probReal_compl_eq_one_sub (hA_meas i)]
  let S₀ (ω : Ω) : Finset (Fin r) := univ.filter (fun i : Fin r ↦ I i ω = 1)
  have hmemC (S : Finset (Fin r)) (ω : Ω) : ω ∈ C S ↔ S = S₀ ω := by
    simp only [C, E, Set.mem_iInter, Set.mem_preimage]
    constructor
    · intro h; ext i; have hi := h i
      by_cases hiS : i ∈ S
      · simp only [hiS, ite_true, Set.mem_singleton_iff] at hi; simp [S₀, hiS, hi]
      · simp only [hiS, ite_false, Set.mem_singleton_iff] at hi; simp [S₀, hiS, hi]
    · rintro rfl i
      by_cases hiS : i ∈ S₀ ω
      · simp [hiS, (mem_filter.mp hiS).2]
      · have hi0 : I i ω = 0 := (h01 i ω).resolve_right fun h1 ↦
          hiS (mem_filter.mpr ⟨mem_univ i, h1⟩)
        simp [hiS, hi0]
  have hsumI (ω : Ω) : ∑ i : Fin r, I i ω = ((S₀ ω).card : ℝ) := by
    have hcongr : ∑ i : Fin r, I i ω = ∑ i : Fin r, if I i ω = 1 then (1 : ℝ) else 0 :=
      sum_congr rfl fun i _ ↦ by rcases h01 i ω with h | h <;> simp [h]
    rw [hcongr, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hpt (ω : Ω) : min (d : ℝ) (∑ i : Fin r, I i ω) =
      ∑ S : Finset (Fin r), Set.indicator (C S) (fun _ ↦ (min d S.card : ℝ)) ω := by
    rw [hsumI ω]
    have hite : ∑ S : Finset (Fin r), Set.indicator (C S) (fun _ ↦ (min d S.card : ℝ)) ω =
        ∑ S : Finset (Fin r), if S = S₀ ω then (min d S.card : ℝ) else 0 := by
      refine sum_congr rfl fun S _ ↦ ?_
      by_cases hS : S = S₀ ω
      · rw [Set.indicator_of_mem ((hmemC S ω).mpr hS),
          if_congr (iff_of_true hS trivial) rfl rfl, ite_true]
      · rw [Set.indicator_of_notMem (mt (hmemC S ω).mp hS),
          if_congr (iff_of_false hS id) rfl rfl, ite_false]
    rw [hite, sum_ite_eq']
    simp
  have hint :
      ∫ ω, min (d : ℝ) (∑ i : Fin r, I i ω) ∂P =
        multilinearExt
          (fun S : Finset (Fin r) ↦ ((_root_.Matroid.unifOn Set.univ d).finsetRk S : ℝ)) q := by
    simp_rw [hpt]
    rw [integral_finsetSum _ (fun S _ ↦
        (integrableOn_const (hs := measure_ne_top P _)).integrable_indicator (hC_meas S)),
      multilinearExt_def, setExpectation_def]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [integral_indicator_const _ (hC_meas S), smul_eq_mul, hC_prob S,
      PaperLib.Matroid.finsetRk_unifOn_univ, min_comm S.card d, Nat.cast_min]
  simp_rw [hq_int]
  rw [hint]
  simpa [Fintype.card_fin] using
    uniformMatroidCorrelationGap (E := Fin r) hd (by simpa using hdr) hq01

/-- **Uniform-matroid Bernoulli level-set bound**: for jointly independent real random variables
$B_1, \dots, B_r$ on a probability space $(\Omega, P)$, threshold $t \in \mathbb{R}$, and
$1 \le d < r$,
$\mathbb{E}[\min(d, \#\{i : B_i > t\})] \ge c_{d, r} \min(d, \sum_{i=1}^r P(B_i > t))$. -/
theorem integral_min_card_gt_ge {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {r d : ℕ} (hd : 1 ≤ d) (hdr : d < r) {B : Fin r → Ω → ℝ}
    (hmeas : ∀ i, Measurable (B i)) (hindep : ProbabilityTheory.iIndepFun B P) (t : ℝ) :
    correlationGapConst d r * min (d : ℝ) (∑ i : Fin r, P.real {ω | t < B i ω}) ≤
      ∫ ω, (min d #{i : Fin r | t < B i ω} : ℝ) ∂P := by
  let g : ℝ → ℝ := Set.indicator (Set.Ioi t) (fun _ ↦ (1 : ℝ))
  have hg : Measurable g := measurable_const.indicator measurableSet_Ioi
  let I (i : Fin r) : Ω → ℝ := g ∘ B i
  have hI_meas (i : Fin r) : Measurable (I i) := hg.comp (hmeas i)
  have hI_indep : ProbabilityTheory.iIndepFun I P := hindep.comp (fun _ ↦ g) (fun _ ↦ hg)
  have hI_01 (i : Fin r) (ω : Ω) : I i ω = 0 ∨ I i ω = 1 := by
    by_cases h : t < B i ω <;> simp [I, g, h]
  have hI_ind (i : Fin r) : I i = Set.indicator {ω | t < B i ω} (fun _ ↦ (1 : ℝ)) := rfl
  have hI_int (i : Fin r) : ∫ ω, I i ω ∂P = P.real {ω | t < B i ω} := by
    have hmeas_gt : MeasurableSet {ω | t < B i ω} := hmeas i measurableSet_Ioi
    rw [hI_ind i, integral_indicator_const _ hmeas_gt, smul_eq_mul, mul_one]
  have hI_sum (ω : Ω) : min (d : ℝ) (∑ i : Fin r, I i ω) =
      (min d #{i : Fin r | t < B i ω} : ℝ) := by
    have hsum : ∑ i : Fin r, I i ω = (#{i : Fin r | t < B i ω} : ℝ) := by
      have hcongr : ∑ i : Fin r, I i ω = ∑ i : Fin r, if t < B i ω then (1 : ℝ) else 0 :=
        sum_congr rfl fun i _ ↦ by by_cases h : t < B i ω <;> simp [I, g, h]
      rw [hcongr, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rw [hsum]
  have hbound := integral_min_sum_bernoulli_ge P hd hdr hI_meas hI_indep hI_01
  simp_rw [hI_int, hI_sum] at hbound
  exact hbound

end PaperLib.Optimization

end
