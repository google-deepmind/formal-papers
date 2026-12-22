module

public import PaperLib.Combinatorics.Hypergraph.Pattern

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Pattern Lagrangian Polynomial, KKT Optimality, and Liu–Pikhurko Lemma 21

Continuous variational theory of Pikhurko's uniform hypergraph pattern Lagrangian
(`PaperLib.Combinatorics.Hypergraph.Pattern`), proving `λ(P) = sup_{x ∈ Δ_k} p_P(x)`,
first-order simplex KKT optimality, strict positivity on minimal patterns, Liu–Pikhurko's
minimum-to-maximum degree bound on pattern subconstructions (Lemma 21 of Liu–Pikhurko 2022),
and `IsVertexExtendable.isWeaklyVertexExtendable`.

## Main declarations

- `TauCeti.UniformPattern.stdSimplexSet`, `isCompact_stdSimplexSet`, `lagrangianPoly`,
  `partialDeriv`, `sum_mul_partialDeriv_eq_lagrangianPoly`,
  `factorial_mul_card_edges_blowup_le`, `factorial_mul_degree_blowup_le`
- `TauCeti.UniformPattern.exists_isMaxOn_lagrangianPoly`, `lagrangian_eq_sSup_lagrangianPoly`,
  `lagrangianPoly_le_lagrangian`, `exists_lagrangianPoly_eq_lagrangian`,
  `partialDeriv_le_lagrangian_of_lagrangianPoly_eq`, `pos_of_isMinimal_of_lagrangianPoly_eq`,
  `partialDeriv_eq_lagrangian_of_isMinimal`
- `TauCeti.UniformPattern.exists_maxDegree_le_of_isSubconstruction_minDegree_ge`,
  `TauCeti.UniformHypergraph.IsVertexExtendable.isWeaklyVertexExtendable`
- `TauCeti.UniformHypergraph.lagrangian_completePattern_two_two`,
  `isMinimal_completePattern_two_two`, `exists_nonempty_not_isMinimal_pattern`,
  `exists_nontrivial_turanPair_and_stability_witnesses`

## References

* Jianfeng Hou, Heng Li, Xizhi Liu, Long-Tu Yuan, Yixiao Zhang, *A step towards a general
  density Corr\'{a}di--Hajnal Theorem*, arXiv:2302.09849 (2023) (source licensed under CC BY
  4.0).
-/

public section

open Finset Filter

namespace TauCeti

namespace UniformPattern

/-! ### Standard simplex, Lagrangian polynomial, and partial derivatives -/

section LagrangianPolynomial

variable {r k : ℕ} {V : Type*}

/-- The standard probability simplex `{x : Fin k → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}`. -/
def stdSimplexSet (k : ℕ) : Set (Fin k → ℝ) :=
  {x : Fin k → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

lemma stdSimplexSet_def (k : ℕ) :
    stdSimplexSet k = {x : Fin k → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} := by rfl

@[simp, grind =] lemma mem_stdSimplexSet_iff {x : Fin k → ℝ} :
    x ∈ stdSimplexSet k ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 := Iff.rfl

/-- The standard simplex `stdSimplexSet k` is compact in `Fin k → ℝ`. -/
theorem isCompact_stdSimplexSet (k : ℕ) : IsCompact (stdSimplexSet k) := by
  have hclosed : IsClosed (stdSimplexSet k) := by
    have hEq : stdSimplexSet k =
        (⋂ i : Fin k, {x : Fin k → ℝ | 0 ≤ x i}) ∩ {x : Fin k → ℝ | ∑ i, x i = 1} := by
      ext x; simp [mem_stdSimplexSet_iff]
    rw [hEq]
    refine (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter ?_
    exact isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : Fin k → ℝ)) (b := fun _ ↦ 1))
    hclosed fun x hx ↦ ⟨hx.1, fun i ↦ hx.2 ▸ single_le_sum (fun j _ ↦ hx.1 j) (mem_univ i)⟩

/-- `stdSimplexSet k` is nonempty if and only if `0 < k`. -/
lemma nonempty_stdSimplexSet_iff : (stdSimplexSet k).Nonempty ↔ 0 < k := by
  refine ⟨fun ⟨x, _, hsum⟩ ↦ ?_, fun hk ↦ ⟨fun i ↦ if i = ⟨0, hk⟩ then 1 else 0,
    fun i ↦ by dsimp only; split_ifs <;> norm_num, by simp⟩⟩
  by_contra h0; obtain rfl : k = 0 := by omega
  simp at hsum

/-- The **Lagrangian polynomial** of an `r`-uniform pattern `P`:
`p_P(x) = r! * ∑ Y ∈ P.edges, ∏ i : Fin k, (x i) ^ (Y.count i) / (Y.count i)!`. -/
noncomputable def lagrangianPoly (P : UniformPattern r k) (x : Fin k → ℝ) : ℝ :=
  (r.factorial : ℝ) * ∑ Y ∈ P.edges,
    ∏ i : Fin k, (x i) ^ (Y.count i) / ((Y.count i).factorial : ℝ)

lemma lagrangianPoly_def (P : UniformPattern r k) (x : Fin k → ℝ) :
    P.lagrangianPoly x = (r.factorial : ℝ) * ∑ Y ∈ P.edges,
      ∏ i : Fin k, (x i) ^ (Y.count i) / ((Y.count i).factorial : ℝ) := by rfl

/-- The Lagrangian polynomial `P.lagrangianPoly` is continuous. -/
theorem continuous_lagrangianPoly (P : UniformPattern r k) : Continuous P.lagrangianPoly := by
  unfold lagrangianPoly
  exact continuous_const.mul <| continuous_finsetSum _ fun _ _ ↦
    continuous_finsetProd _ fun i _ ↦ ((continuous_apply i).pow _).div_const _

/-- On nonnegative weight vectors, `P.lagrangianPoly x` is nonnegative. -/
lemma lagrangianPoly_nonneg (P : UniformPattern r k) {x : Fin k → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ P.lagrangianPoly x := by
  rw [lagrangianPoly_def]
  exact mul_nonneg (by positivity) <| sum_nonneg fun _ _ ↦
    prod_nonneg fun i _ ↦ div_nonneg (pow_nonneg (hx i) _) (by positivity)

/-- Setting coordinate `x i = 0` evaluates `P.lagrangianPoly x` identically to
`(P.deletePart i).lagrangianPoly x`. -/
lemma lagrangianPoly_deletePart_of_eq_zero (P : UniformPattern r k) {i : Fin k} {x : Fin k → ℝ}
    (hxi : x i = 0) : (P.deletePart i).lagrangianPoly x = P.lagrangianPoly x := by
  rw [lagrangianPoly_def, lagrangianPoly_def, deletePart_def]
  congr 1; refine sum_subset (filter_subset _ _) fun Y hYP hnot ↦ ?_
  have hiY : i ∈ Y := by by_contra hni; exact hnot (mem_filter.mpr ⟨hYP, hni⟩)
  refine prod_eq_zero (mem_univ i) ?_
  rw [hxi, zero_pow (Multiset.count_pos.mpr hiY).ne', zero_div]

/-- The normalized **partial derivative** `(1 / r) * ∂p_P / ∂x_j` of the Lagrangian polynomial:
`(r - 1)! * ∑ Y ∈ P.edges with j ∈ Y, ∏ i, (x i) ^ ((Y.erase j).count i) / ((Y.erase j).count i)!`.
-/
noncomputable def partialDeriv (P : UniformPattern r k) (j : Fin k) (x : Fin k → ℝ) : ℝ :=
  ((r - 1).factorial : ℝ) * ∑ Y ∈ P.edges.filter (j ∈ ·),
    ∏ i : Fin k, (x i) ^ ((Y.erase j).count i) / (((Y.erase j).count i).factorial : ℝ)

lemma partialDeriv_def (P : UniformPattern r k) (j : Fin k) (x : Fin k → ℝ) :
    P.partialDeriv j x = ((r - 1).factorial : ℝ) * ∑ Y ∈ P.edges.filter (j ∈ ·),
      ∏ i : Fin k, (x i) ^ ((Y.erase j).count i) / (((Y.erase j).count i).factorial : ℝ) := by rfl

/-- Each normalized partial derivative `P.partialDeriv j` is continuous. -/
theorem continuous_partialDeriv (P : UniformPattern r k) (j : Fin k) :
    Continuous (P.partialDeriv j) := by
  unfold partialDeriv
  exact continuous_const.mul <| continuous_finsetSum _ fun _ _ ↦
    continuous_finsetProd _ fun i _ ↦ ((continuous_apply i).pow _).div_const _

lemma partialDeriv_nonneg (P : UniformPattern r k) (j : Fin k) {x : Fin k → ℝ}
    (hx : ∀ i, 0 ≤ x i) : 0 ≤ P.partialDeriv j x := by
  rw [partialDeriv_def]
  exact mul_nonneg (by positivity) <| sum_nonneg fun _ _ ↦
    prod_nonneg fun i _ ↦ div_nonneg (pow_nonneg (hx i) _) (by positivity)

private lemma factorial_eq_mul_pred {m : ℕ} (hm : 1 ≤ m) :
    m.factorial = m * (m - 1).factorial := by
  conv_lhs => rw [← Nat.sub_add_cancel hm, Nat.factorial_succ, Nat.sub_add_cancel hm]

private lemma sum_count_eq_card (Y : Multiset (Fin k)) :
    ∑ i : Fin k, Y.count i = Y.card := by
  induction Y using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      rw [Multiset.card_cons, ← ih]
      simp_rw [Multiset.count_cons]
      rw [sum_add_distrib, sum_ite_eq' univ a (fun _ ↦ 1),
        ite_eq_left (mem_univ a), add_comm]

private lemma mul_prod_erase_eq_count_mul_prod (Y : Multiset (Fin k)) {j : Fin k} (hj : j ∈ Y)
    (x : Fin k → ℝ) :
    x j * ∏ i : Fin k, (x i) ^ ((Y.erase j).count i) / (((Y.erase j).count i).factorial : ℝ) =
      (Y.count j : ℝ) * ∏ i : Fin k, (x i) ^ (Y.count i) / ((Y.count i).factorial : ℝ) := by
  have hm : 1 ≤ Y.count j := Multiset.count_pos.mpr hj
  rw [← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ _ (mem_univ j)]
  have hrest :
      ∏ i ∈ univ.erase j, (x i) ^ ((Y.erase j).count i) / (((Y.erase j).count i).factorial : ℝ) =
      ∏ i ∈ univ.erase j, (x i) ^ (Y.count i) / ((Y.count i).factorial : ℝ) :=
    prod_congr rfl fun i hi ↦ by rw [Multiset.count_erase_of_ne (mem_erase.mp hi).1]
  rw [hrest, ← mul_assoc, ← mul_assoc]; congr 1
  rw [Multiset.count_erase_self]
  have hpow : x j * (x j) ^ (Y.count j - 1) = (x j) ^ (Y.count j) := by
    conv_rhs => rw [← Nat.sub_add_cancel hm, pow_succ, mul_comm]
  have hfac_r : ((Y.count j).factorial : ℝ) =
      (Y.count j : ℝ) * ((Y.count j - 1).factorial : ℝ) := by
    exact_mod_cast factorial_eq_mul_pred hm
  have hm0 : (Y.count j : ℝ) ≠ 0 := by positivity
  have hf0 : ((Y.count j - 1).factorial : ℝ) ≠ 0 := by positivity
  rw [mul_div_assoc', hpow, mul_div_assoc', hfac_r]; field_simp [hm0, hf0]

/-- **Euler's homogeneous polynomial identity** for `P.lagrangianPoly`: when `1 ≤ r`,
`∑ j : Fin k, x j * P.partialDeriv j x = P.lagrangianPoly x`. -/
theorem sum_mul_partialDeriv_eq_lagrangianPoly (P : UniformPattern r k) (hr : 1 ≤ r)
    (x : Fin k → ℝ) :
    ∑ j : Fin k, x j * P.partialDeriv j x = P.lagrangianPoly x := by
  have hfac : (r.factorial : ℝ) = (r : ℝ) * ((r - 1).factorial : ℝ) := by
    exact_mod_cast factorial_eq_mul_pred hr
  calc ∑ j : Fin k, x j * P.partialDeriv j x
      = ((r - 1).factorial : ℝ) * ∑ j : Fin k, ∑ Y ∈ P.edges,
          if j ∈ Y then x j * ∏ i : Fin k,
            (x i) ^ ((Y.erase j).count i) / (((Y.erase j).count i).factorial : ℝ)
          else 0 := by
        rw [mul_sum]; refine sum_congr rfl fun j _ ↦ ?_
        rw [partialDeriv_def, mul_left_comm, sum_filter, mul_sum]
        congr 1; exact sum_congr rfl fun Y _ ↦ by split_ifs <;> ring
    _ = ((r - 1).factorial : ℝ) * ∑ Y ∈ P.edges, ∑ j : Fin k,
          (Y.count j : ℝ) * ∏ i : Fin k, (x i) ^ (Y.count i) / ((Y.count i).factorial : ℝ) := by
        rw [sum_comm]; congr 1
        refine sum_congr rfl fun Y _ ↦ sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j ∈ Y
        · simp only [hj, ↓reduceIte]; exact mul_prod_erase_eq_count_mul_prod Y hj x
        · simp only [hj, ↓reduceIte, Multiset.count_eq_zero_of_notMem hj, Nat.cast_zero, zero_mul]
    _ = ((r - 1).factorial : ℝ) * ∑ Y ∈ P.edges,
          (r : ℝ) * ∏ i : Fin k, (x i) ^ (Y.count i) / ((Y.count i).factorial : ℝ) := by
        congr 1; refine sum_congr rfl fun Y hY ↦ ?_
        rw [← sum_mul, show (∑ j : Fin k, (Y.count j : ℝ)) = (r : ℝ) by
          exact_mod_cast (sum_count_eq_card Y).trans (P.edge_card Y hY)]
    _ = P.lagrangianPoly x := by
        rw [lagrangianPoly_def, ← mul_sum, ← mul_assoc, mul_comm ((r - 1).factorial : ℝ), hfac]

private lemma cast_choose_le_pow_div_factorial (a m : ℕ) :
    (a.choose m : ℝ) ≤ (a : ℝ) ^ m / (m.factorial : ℝ) := by
  rw [le_div_iff₀ (by positivity)]
  have h1 : a.choose m * m.factorial = a.descFactorial m := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact_mod_cast h1.le.trans (Nat.descFactorial_le_pow a m)

private lemma prod_choose_le_pow_mul_prod (f : Fin k → ℕ) (Y : Multiset (Fin k)) {n : ℕ}
    (hn : 0 < n) :
    (∏ i : Fin k, ((f i).choose (Y.count i) : ℝ)) ≤
      (n : ℝ) ^ Y.card * ∏ i : Fin k, ((f i : ℝ) / (n : ℝ)) ^ (Y.count i) /
        ((Y.count i).factorial : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  calc ∏ i : Fin k, ((f i).choose (Y.count i) : ℝ)
      ≤ ∏ i : Fin k, ((n : ℝ) ^ (Y.count i) *
          (((f i : ℝ) / (n : ℝ)) ^ (Y.count i) / ((Y.count i).factorial : ℝ))) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ by
          refine (cast_choose_le_pow_div_factorial (f i) (Y.count i)).trans_eq ?_
          rw [div_pow, mul_div_assoc', mul_div_cancel₀ _ (pow_ne_zero _ hn0)]
    _ = (∏ i : Fin k, (n : ℝ) ^ (Y.count i)) *
          ∏ i : Fin k, ((f i : ℝ) / (n : ℝ)) ^ (Y.count i) / ((Y.count i).factorial : ℝ) :=
        prod_mul_distrib
    _ = (n : ℝ) ^ Y.card *
          ∏ i : Fin k, ((f i : ℝ) / (n : ℝ)) ^ (Y.count i) / ((Y.count i).factorial : ℝ) := by
        rw [prod_pow_eq_pow_sum, sum_count_eq_card]

/-- **Exact blowup edge-count polynomial upper bound**: for any nonempty finite vertex type `V` and
part assignment `c : V → Fin k`,
`r! * #(P.blowup c).edges ≤ |V| ^ r * P.lagrangianPoly (fun i ↦ |V_i| / |V|)`. -/
theorem factorial_mul_card_edges_blowup_le [Fintype V] (P : UniformPattern r k) (c : V → Fin k)
    (hn : 0 < Fintype.card V) :
    (r.factorial : ℝ) * (#(P.blowup c).edges : ℝ) ≤
      (Fintype.card V : ℝ) ^ r *
        P.lagrangianPoly (fun i ↦ (#(univ.filter (c · = i)) : ℝ) / (Fintype.card V : ℝ)) := by
  rw [card_edges_blowup, lagrangianPoly_def, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Nat.cast_sum, mul_sum]; refine sum_le_sum fun Y hY ↦ ?_
  rw [Nat.cast_prod, ← P.edge_card Y hY]
  exact prod_choose_le_pow_mul_prod (fun i ↦ #(univ.filter (c · = i))) Y hn

/-- **Exact blowup vertex-degree polynomial upper bound**: for any vertex `v : V`,
`(r - 1)! * (P.blowup c).degree v ≤ |V| ^ (r - 1) * P.partialDeriv (c v) (fun i ↦ |V_i| / |V|)`. -/
theorem factorial_mul_degree_blowup_le [Fintype V] [DecidableEq V] (P : UniformPattern r k)
    (c : V → Fin k) (v : V) :
    ((r - 1).factorial : ℝ) * ((P.blowup c).degree v : ℝ) ≤
      (Fintype.card V : ℝ) ^ (r - 1) *
        P.partialDeriv (c v) (fun i ↦ (#(univ.filter (c · = i)) : ℝ) / (Fintype.card V : ℝ)) := by
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  rw [degree_blowup, partialDeriv_def, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Nat.cast_sum, mul_sum]; refine sum_le_sum fun Y hY ↦ ?_
  rcases mem_filter.mp hY with ⟨hYP, hcvY⟩
  have hcard : (Y.erase (c v)).card = r - 1 := by
    rw [Multiset.card_erase_of_mem hcvY, P.edge_card Y hYP, Nat.pred_eq_sub_one]
  rw [Nat.cast_prod, ← hcard]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_).trans
    (prod_choose_le_pow_mul_prod (fun i ↦ #(univ.filter (c · = i))) (Y.erase (c v)) hn)
  exact_mod_cast Nat.choose_le_choose _
    (card_le_card (filter_subset_filter _ (erase_subset v univ)))

/-- When `0 < k`, `P.lagrangianPoly` attains its maximum on `stdSimplexSet k`. -/
theorem exists_isMaxOn_lagrangianPoly (P : UniformPattern r k) (hk : 0 < k) :
    ∃ x ∈ stdSimplexSet k, IsMaxOn P.lagrangianPoly (stdSimplexSet k) x :=
  (isCompact_stdSimplexSet k).exists_isMaxOn (nonempty_stdSimplexSet_iff.mpr hk)
    P.continuous_lagrangianPoly.continuousOn

private lemma cast_descFactorial_eq_prod_range (a m : ℕ) (h : m ≤ a) :
    (a.descFactorial m : ℝ) = ∏ t ∈ range m, ((a : ℝ) - (t : ℝ)) := by
  induction m with
  | zero => simp
  | succ d ih =>
      rw [Nat.descFactorial_succ, prod_range_succ, Nat.cast_mul, ih (by omega),
        Nat.cast_sub (by omega), mul_comm]

private lemma tendsto_choose_div_pow {b : ℕ → ℕ} {α : ℝ} (hα : 0 ≤ α)
    (hb : Tendsto (fun n : ℕ ↦ (b n : ℝ) / (n : ℝ)) atTop (nhds α)) (m : ℕ) :
    Tendsto (fun n : ℕ ↦ ((b n).choose m : ℝ) / (n : ℝ) ^ m) atTop
      (nhds (α ^ m / (m.factorial : ℝ))) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rcases hα.eq_or_lt with rfl | hpos
    · rw [zero_pow hm.ne', zero_div]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
        (by simpa [zero_pow hm.ne'] using (hb.pow m).div_const (m.factorial : ℝ))
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      calc ((b n).choose m : ℝ) / (n : ℝ) ^ m
          ≤ ((b n : ℝ) ^ m / (m.factorial : ℝ)) / (n : ℝ) ^ m :=
            div_le_div_of_nonneg_right (cast_choose_le_pow_div_factorial _ _) (by positivity)
        _ = ((b n : ℝ) / (n : ℝ)) ^ m / (m.factorial : ℝ) := by rw [div_pow]; field_simp [hn0]
    · have hb_top : Tendsto b atTop atTop := by
        rw [tendsto_atTop_atTop]; intro B
        rcases eventually_atTop.mp (hb.eventually (Ici_mem_nhds (by linarith : α / 2 < α)))
          with ⟨N₁, hN₁⟩
        refine ⟨max (max N₁ 1) (Nat.ceil ((2 * (B : ℝ)) / α)), fun n hn ↦ ?_⟩
        have h1 : α / 2 ≤ (b n : ℝ) / (n : ℝ) :=
          hN₁ n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
        have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
        have hBn : (2 * (B : ℝ)) / α ≤ (n : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
        have hle : (B : ℝ) ≤ (b n : ℝ) := by
          have hmul : (α / 2) * (n : ℝ) ≤ (b n : ℝ) := (le_div_iff₀ (by positivity)).mp h1
          have hmul2 : (B : ℝ) ≤ (α / 2) * (n : ℝ) := by
            have := (div_le_iff₀ hpos).mp hBn; linarith
          linarith
        exact_mod_cast hle
      have hprod : Tendsto (fun n : ℕ ↦
          (∏ t ∈ range m, ((b n : ℝ) / (n : ℝ) - (t : ℝ) / (n : ℝ))) / (m.factorial : ℝ))
          atTop (nhds (α ^ m / (m.factorial : ℝ))) := by
        have h1 : Tendsto (fun n : ℕ ↦ ∏ t ∈ range m, ((b n : ℝ) / (n : ℝ) - (t : ℝ) / (n : ℝ)))
            atTop (nhds (∏ _t ∈ range m, α)) :=
          tendsto_finsetProd _ fun t _ ↦ by
            simpa using hb.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        simpa [prod_const, card_range] using h1.div_const (m.factorial : ℝ)
      refine hprod.congr' ?_
      filter_upwards [hb_top.eventually (eventually_ge_atTop m), eventually_ge_atTop 1]
        with n hbm hn
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      calc (∏ t ∈ range m, ((b n : ℝ) / (n : ℝ) - (t : ℝ) / (n : ℝ))) / (m.factorial : ℝ)
          = (∏ t ∈ range m, (((b n : ℝ) - (t : ℝ)) / (n : ℝ))) / (m.factorial : ℝ) := by
              congr 1; exact prod_congr rfl fun t _ ↦ (sub_div _ _ _).symm
        _ = ((∏ t ∈ range m, ((b n : ℝ) - (t : ℝ))) / (n : ℝ) ^ m) / (m.factorial : ℝ) := by
              rw [prod_div_distrib, prod_const, card_range]
        _ = ((b n).descFactorial m : ℝ) / ((m.factorial : ℝ) * (n : ℝ) ^ m) := by
              rw [cast_descFactorial_eq_prod_range (b n) m hbm, div_div, mul_comm ((n : ℝ) ^ m)]
        _ = ((b n).choose m : ℝ) / (n : ℝ) ^ m := by
              rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
              have hf0 : (m.factorial : ℝ) ≠ 0 := by positivity
              field_simp [hf0]

private lemma tendsto_floor_mul_div {α : ℝ} (hα : 0 ≤ α) :
    Tendsto (fun n : ℕ ↦ (⌊(n : ℝ) * α⌋₊ : ℝ) / (n : ℝ)) atTop (nhds α) := by
  have hlo : Tendsto (fun n : ℕ ↦ α - (1 : ℝ) / (n : ℝ)) atTop (nhds α) := by
    simpa using (tendsto_const_nhds (x := α)).sub
      (tendsto_const_nhds (x := (1 : ℝ)).div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    rw [le_div_iff₀ hn0, sub_mul, div_mul_cancel₀ _ hn0.ne']
    linarith [Nat.lt_floor_add_one ((n : ℝ) * α)]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    rw [div_le_iff₀ hn0]; exact (Nat.floor_le (mul_nonneg hn0.le hα)).trans_eq (mul_comm _ _)

private lemma fiberRatio_mem_stdSimplexSet [Fintype V] (c : V → Fin k)
    (hn : 0 < Fintype.card V) :
    (fun i : Fin k ↦ (#(univ.filter (c · = i)) : ℝ) / (Fintype.card V : ℝ)) ∈
      stdSimplexSet k := by
  refine ⟨fun _ ↦ by positivity, ?_⟩
  rw [← Finset.sum_div]
  have hcard : ∑ i : Fin k, #(univ.filter (c · = i)) = Fintype.card V := by
    rw [← card_eq_sum_card_fiberwise (f := c) (t := univ) (fun _ _ ↦ mem_univ _), card_univ]
  rw [show (∑ i : Fin k, (#(univ.filter (c · = i)) : ℝ)) = (Fintype.card V : ℝ) by
    exact_mod_cast hcard, div_self (by positivity)]

/-- **Variational characterization of the pattern Lagrangian**: for `0 < k`,
`P.lagrangian = sSup (P.lagrangianPoly '' stdSimplexSet k)`. -/
theorem lagrangian_eq_sSup_lagrangianPoly (P : UniformPattern r k) (hk : 0 < k) :
    P.lagrangian = sSup (P.lagrangianPoly '' stdSimplexSet k) := by
  rcases P.exists_isMaxOn_lagrangianPoly hk with ⟨xMax, hxMax, hisMax⟩
  have hsSup : sSup (P.lagrangianPoly '' stdSimplexSet k) = P.lagrangianPoly xMax :=
    IsGreatest.csSup_eq ⟨Set.mem_image_of_mem _ hxMax, by rintro _ ⟨x, hx, rfl⟩; exact hisMax hx⟩
  rw [hsSup]; refine le_antisymm ?_ ?_
  · refine le_of_tendsto P.tendsto_factorial_mul_maxEdges_div_pow ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rcases P.exists_card_edges_blowup_eq_maxEdges hk n with ⟨c, hc⟩
    have hn_pos : 0 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
    have hx := fiberRatio_mem_stdSimplexSet c hn_pos
    have hle := P.factorial_mul_card_edges_blowup_le c hn_pos
    rw [Fintype.card_fin, hc] at hle
    exact ((div_le_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hle)).trans (hisMax hx)
  · let i0 : Fin k := ⟨0, hk⟩
    let a : ℕ → Fin k → ℕ := fun n i ↦
      if i = i0 then n - ∑ j ∈ univ.erase i0, ⌊(n : ℝ) * xMax j⌋₊ else ⌊(n : ℝ) * xMax i⌋₊
    have hsum_erase_le : ∀ n : ℕ, ∑ j ∈ univ.erase i0, ⌊(n : ℝ) * xMax j⌋₊ ≤ n := fun n ↦ by
      have h1 : (∑ j ∈ univ.erase i0, (⌊(n : ℝ) * xMax j⌋₊ : ℝ)) ≤ (n : ℝ) :=
        calc ∑ j ∈ univ.erase i0, (⌊(n : ℝ) * xMax j⌋₊ : ℝ)
            ≤ ∑ j ∈ univ.erase i0, (n : ℝ) * xMax j :=
              sum_le_sum fun j _ ↦ Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (hxMax.1 j))
          _ ≤ ∑ j : Fin k, (n : ℝ) * xMax j :=
              sum_le_univ_sum_of_nonneg fun j ↦ mul_nonneg (Nat.cast_nonneg n) (hxMax.1 j)
          _ = (n : ℝ) := by rw [← mul_sum, hxMax.2, mul_one]
      exact_mod_cast h1
    have hsum_a : ∀ n : ℕ, ∑ i : Fin k, a n i = n := fun n ↦ by
      rw [← add_sum_erase univ _ (mem_univ i0)]
      have hrest : ∑ j ∈ univ.erase i0, a n j = ∑ j ∈ univ.erase i0, ⌊(n : ℝ) * xMax j⌋₊ :=
        sum_congr rfl fun j hj ↦ by simp only [a, (mem_erase.mp hj).1, ↓reduceIte]
      rw [hrest]; simp only [a, ↓reduceIte]; exact Nat.sub_add_cancel (hsum_erase_le n)
    have ha_tendsto : ∀ i : Fin k,
        Tendsto (fun n : ℕ ↦ (a n i : ℝ) / (n : ℝ)) atTop (nhds (xMax i)) := fun i ↦ by
      by_cases hi : i = i0
      · subst hi
        have hrest : Tendsto (fun n : ℕ ↦ ∑ j ∈ univ.erase i0,
            (⌊(n : ℝ) * xMax j⌋₊ : ℝ) / (n : ℝ)) atTop (nhds (∑ j ∈ univ.erase i0, xMax j)) :=
          tendsto_finsetSum _ fun j _ ↦ tendsto_floor_mul_div (hxMax.1 j)
        have hsub : (1 : ℝ) - ∑ j ∈ univ.erase i0, xMax j = xMax i0 := by
          linarith [add_sum_erase univ xMax (mem_univ i0), hxMax.2]
        rw [← hsub]
        refine (tendsto_const_nhds.sub hrest).congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        simp only [a, ↓reduceIte, Nat.cast_sub (hsum_erase_le n), Nat.cast_sum, sub_div,
          div_self hn0, Finset.sum_div]
      · refine (tendsto_floor_mul_div (hxMax.1 i)).congr' ?_
        filter_upwards with n; simp only [a, hi, ↓reduceIte]
    let f : ℕ → ℝ := fun n ↦ (r.factorial : ℝ) *
      (∑ Y ∈ P.edges, ∏ i : Fin k, ((a n i).choose (Y.count i) : ℝ)) / (n : ℝ) ^ r
    have hf_lim : Tendsto f atTop (nhds (P.lagrangianPoly xMax)) := by
      have h1 : Tendsto (fun n : ℕ ↦ (r.factorial : ℝ) * ∑ Y ∈ P.edges,
          ∏ i : Fin k, ((a n i).choose (Y.count i) : ℝ) / (n : ℝ) ^ (Y.count i)) atTop
          (nhds (P.lagrangianPoly xMax)) := by
        rw [lagrangianPoly_def]
        exact tendsto_const_nhds.mul <| tendsto_finsetSum _ fun Y _ ↦
          tendsto_finsetProd _ fun i _ ↦ tendsto_choose_div_pow (hxMax.1 i) (ha_tendsto i) _
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n _
      simp only [f, mul_div_assoc, Finset.sum_div]
      congr 1; refine sum_congr rfl fun Y hY ↦ ?_
      rw [prod_div_distrib, prod_pow_eq_pow_sum, sum_count_eq_card, P.edge_card Y hY]
    refine le_of_tendsto_of_tendsto hf_lim P.tendsto_factorial_mul_maxEdges_div_pow ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    have hcard_sigma : Fintype.card (Σ i : Fin k, Fin (a n i)) = n := by
      simp [Fintype.card_sigma, hsum_a n]
    let e : Fin n ≃ Σ i : Fin k, Fin (a n i) := (Fintype.equivFinOfCardEq hcard_sigma).symm
    let c : Fin n → Fin k := fun v ↦ (e v).1
    have hfib : ∀ i : Fin k, #(univ.filter (c · = i)) = a n i := fun i ↦ by
      simpa using (card_bij (s := univ.filter (c · = i)) (t := (univ : Finset (Fin (a n i))))
        (fun v hv ↦ cast (congrArg (fun j ↦ Fin (a n j)) (mem_filter.mp hv).2) (e v).2)
        (fun _ _ ↦ mem_univ _)
        (fun v₁ hv₁ v₂ hv₂ hEq ↦ by
          apply e.injective
          refine Sigma.ext ((mem_filter.mp hv₁).2.trans (mem_filter.mp hv₂).2.symm) ?_
          exact (cast_heq _ _).symm.trans ((heq_of_eq hEq).trans (cast_heq _ _)))
        (fun u _ ↦ ⟨e.symm ⟨i, u⟩, mem_filter.mpr ⟨mem_univ _, by simp [c]⟩, by
          have h1 : e (e.symm ⟨i, u⟩) = ⟨i, u⟩ := e.apply_symm_apply _
          have h2 : (e (e.symm ⟨i, u⟩)).2 ≍ u := by
            generalize e (e.symm ⟨i, u⟩) = p at h1 ⊢; subst h1; rfl
          exact eq_of_heq ((cast_heq _ _).trans h2)⟩))
    have hle : (∑ Y ∈ P.edges, ∏ i : Fin k, ((a n i).choose (Y.count i) : ℝ)) ≤
        (P.maxEdges n : ℝ) := by
      have hNat : ∑ Y ∈ P.edges, ∏ i : Fin k, (a n i).choose (Y.count i) ≤ P.maxEdges n := by
        simpa [card_edges_blowup, hfib] using P.card_edges_blowup_le_maxEdges c
      exact_mod_cast hNat
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity)) (by positivity)

/-- For any `x ∈ stdSimplexSet k`, `P.lagrangianPoly x ≤ P.lagrangian`. -/
theorem lagrangianPoly_le_lagrangian (P : UniformPattern r k) {x : Fin k → ℝ}
    (hx : x ∈ stdSimplexSet k) : P.lagrangianPoly x ≤ P.lagrangian := by
  have hk : 0 < k := nonempty_stdSimplexSet_iff.mp ⟨x, hx⟩
  rw [P.lagrangian_eq_sSup_lagrangianPoly hk]
  rcases P.exists_isMaxOn_lagrangianPoly hk with ⟨xMax, hxMax, hisMax⟩
  exact (hisMax hx).trans (le_csSup ⟨P.lagrangianPoly xMax, by
    rintro _ ⟨y, hy, rfl⟩; exact hisMax hy⟩ (Set.mem_image_of_mem _ hxMax))

/-- When `0 < k`, some `x ∈ stdSimplexSet k` attains `P.lagrangianPoly x = P.lagrangian`. -/
theorem exists_lagrangianPoly_eq_lagrangian (P : UniformPattern r k) (hk : 0 < k) :
    ∃ x ∈ stdSimplexSet k, P.lagrangianPoly x = P.lagrangian := by
  rcases P.exists_isMaxOn_lagrangianPoly hk with ⟨x, hx, hisMax⟩
  refine ⟨x, hx, ?_⟩
  rw [P.lagrangian_eq_sSup_lagrangianPoly hk]
  exact (IsGreatest.csSup_eq ⟨Set.mem_image_of_mem _ hx, by
    rintro _ ⟨y, hy, rfl⟩; exact hisMax hy⟩).symm

/-! ### First-order simplex KKT optimality and Liu–Pikhurko Lemma 21 -/

private lemma hasDerivAt_pow_div_fact (x₀ s : ℝ) (m : ℕ) :
    HasDerivAt (fun t : ℝ ↦ (x₀ + s * t) ^ m / (m.factorial : ℝ))
      (if m = 0 then 0 else s * x₀ ^ (m - 1) / ((m - 1).factorial : ℝ)) 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ↓reduceIte]
    exact hasDerivAt_const 0 (1 : ℝ)
  · simp only [hm.ne', ↓reduceIte]
    have hlin : HasDerivAt (fun t : ℝ ↦ x₀ + s * t) s 0 := by
      simpa using HasDerivAt.const_add x₀ ((hasDerivAt_id (0 : ℝ)).const_mul s)
    have hpow : HasDerivAt (fun t : ℝ ↦ (x₀ + s * t) ^ m) ((m : ℝ) * x₀ ^ (m - 1) * s) 0 := by
      simpa using HasDerivAt.fun_pow hlin m
    have hdiv := HasDerivAt.div_const hpow (m.factorial : ℝ)
    convert hdiv using 1
    have hfac : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
      exact_mod_cast factorial_eq_mul_pred hm
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    have hf0 : ((m - 1).factorial : ℝ) ≠ 0 := by positivity
    rw [hfac]; field_simp [hm0, hf0]

private lemma hasDerivAt_shift_lagrangianPoly (P : UniformPattern r k) (hr : 1 ≤ r)
    (x : Fin k → ℝ) {a b : Fin k} (hab : a ≠ b) :
    HasDerivAt
      (fun t : ℝ ↦ P.lagrangianPoly fun i ↦
        if i = a then x a - t else if i = b then x b + t else x i)
      ((r : ℝ) * (P.partialDeriv b x - P.partialDeriv a x)) 0 := by
  let γ : ℝ → Fin k → ℝ := fun t i ↦ if i = a then x a - t else if i = b then x b + t else x i
  have hfac : (r.factorial : ℝ) = (r : ℝ) * ((r - 1).factorial : ℝ) := by
    exact_mod_cast factorial_eq_mul_pred hr
  have hterm : ∀ Y ∈ P.edges, HasDerivAt
      (fun t : ℝ ↦ ∏ i : Fin k, (γ t i) ^ (Y.count i) / ((Y.count i).factorial : ℝ))
      ((if b ∈ Y then ∏ i : Fin k,
          (x i) ^ ((Y.erase b).count i) / (((Y.erase b).count i).factorial : ℝ) else 0) -
       (if a ∈ Y then ∏ i : Fin k,
          (x i) ^ ((Y.erase a).count i) / (((Y.erase a).count i).factorial : ℝ) else 0)) 0 := by
    intro Y _
    let C : ℝ := ∏ i ∈ (univ.erase a).erase b, (x i) ^ (Y.count i) / ((Y.count i).factorial : ℝ)
    let da : ℝ := if Y.count a = 0 then 0 else
      (-1) * (x a) ^ (Y.count a - 1) / ((Y.count a - 1).factorial : ℝ)
    let db : ℝ := if Y.count b = 0 then 0 else
      (1) * (x b) ^ (Y.count b - 1) / ((Y.count b - 1).factorial : ℝ)
    have hda : HasDerivAt (fun t : ℝ ↦ (x a - t) ^ (Y.count a) / ((Y.count a).factorial : ℝ))
        da 0 :=
      (hasDerivAt_pow_div_fact (x a) (-1) (Y.count a)).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by ring_nf)
    have hdb : HasDerivAt (fun t : ℝ ↦ (x b + t) ^ (Y.count b) / ((Y.count b).factorial : ℝ))
        db 0 :=
      (hasDerivAt_pow_div_fact (x b) 1 (Y.count b)).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by ring_nf)
    have hmul := HasDerivAt.const_mul C (HasDerivAt.mul hda hdb)
    have hb_mem : b ∈ univ.erase a := mem_erase.mpr ⟨hab.symm, mem_univ b⟩
    have hfun : (fun t : ℝ ↦ ∏ i : Fin k, (γ t i) ^ (Y.count i) / ((Y.count i).factorial : ℝ)) =
        fun t : ℝ ↦ C * (((x a - t) ^ (Y.count a) / ((Y.count a).factorial : ℝ)) *
          ((x b + t) ^ (Y.count b) / ((Y.count b).factorial : ℝ))) := by
      funext t
      rw [← mul_prod_erase univ _ (mem_univ a), ← mul_prod_erase (univ.erase a) _ hb_mem]
      have hrest :
          ∏ i ∈ (univ.erase a).erase b, (γ t i) ^ (Y.count i) / ((Y.count i).factorial : ℝ) = C :=
        prod_congr rfl fun i hi ↦ by
          simp [γ, (mem_erase.mp hi).1, (mem_erase.mp (mem_erase.mp hi).2).1]
      rw [hrest]; simp only [γ, ↓reduceIte, hab.symm]; ring
    rw [hfun]; convert hmul using 1; simp only [sub_zero, add_zero]
    have hpa_pb : ∀ (u v : Fin k) (huv : u ≠ v),
        (∏ i ∈ (univ.erase u).erase v, (x i) ^ (Y.count i) / ((Y.count i).factorial : ℝ)) *
          ((if Y.count u = 0 then 0 else
              (x u) ^ (Y.count u - 1) / ((Y.count u - 1).factorial : ℝ)) *
            ((x v) ^ (Y.count v) / ((Y.count v).factorial : ℝ))) =
        if u ∈ Y then ∏ i : Fin k,
          (x i) ^ ((Y.erase u).count i) / (((Y.erase u).count i).factorial : ℝ) else 0 := by
      intro u v huv
      by_cases huY : u ∈ Y
      · have hne0 : Y.count u ≠ 0 := (Multiset.count_pos.mpr huY).ne'
        have hv_mem : v ∈ univ.erase u := mem_erase.mpr ⟨huv.symm, mem_univ v⟩
        simp only [huY, hne0, ↓reduceIte]
        rw [← mul_prod_erase univ _ (mem_univ u), ← mul_prod_erase (univ.erase u) _ hv_mem]
        have hrest : ∏ i ∈ (univ.erase u).erase v,
            (x i) ^ ((Y.erase u).count i) / (((Y.erase u).count i).factorial : ℝ) =
            ∏ i ∈ (univ.erase u).erase v, (x i) ^ (Y.count i) / ((Y.count i).factorial : ℝ) :=
          prod_congr rfl fun i hi ↦ by
            rw [Multiset.count_erase_of_ne (mem_erase.mp (mem_erase.mp hi).2).1]
        rw [hrest, Multiset.count_erase_self, Multiset.count_erase_of_ne huv.symm]; ring
      · simp only [huY, Multiset.count_eq_zero_of_notMem huY, ↓reduceIte]; ring
    have hpa : C * (da * ((x b) ^ (Y.count b) / ((Y.count b).factorial : ℝ))) =
        -(if a ∈ Y then ∏ i : Fin k,
          (x i) ^ ((Y.erase a).count i) / (((Y.erase a).count i).factorial : ℝ) else 0) := by
      rw [← hpa_pb a b hab]; simp only [da]; split_ifs <;> ring
    have hpb : C * (((x a) ^ (Y.count a) / ((Y.count a).factorial : ℝ)) * db) =
        (if b ∈ Y then ∏ i : Fin k,
          (x i) ^ ((Y.erase b).count i) / (((Y.erase b).count i).factorial : ℝ) else 0) := by
      have hC : C = ∏ i ∈ (univ.erase b).erase a,
          (x i) ^ (Y.count i) / ((Y.count i).factorial : ℝ) := by simp only [C, erase_right_comm]
      rw [← hpa_pb b a hab.symm, ← hC]; simp only [db]; split_ifs <;> ring
    rw [mul_add, hpa, hpb]; ring
  have hsum := HasDerivAt.const_mul (r.factorial : ℝ) (HasDerivAt.fun_sum hterm)
  have hfun_eq : (fun t : ℝ ↦ P.lagrangianPoly (γ t)) = fun t : ℝ ↦ (r.factorial : ℝ) *
      ∑ Y ∈ P.edges, ∏ i : Fin k, (γ t i) ^ (Y.count i) / ((Y.count i).factorial : ℝ) :=
    funext fun _ ↦ lagrangianPoly_def _ _
  have hderiv_eq : (r.factorial : ℝ) * ∑ Y ∈ P.edges,
      ((if b ∈ Y then ∏ i : Fin k,
          (x i) ^ ((Y.erase b).count i) / (((Y.erase b).count i).factorial : ℝ) else 0) -
       (if a ∈ Y then ∏ i : Fin k,
          (x i) ^ ((Y.erase a).count i) / (((Y.erase a).count i).factorial : ℝ) else 0)) =
      (r : ℝ) * (P.partialDeriv b x - P.partialDeriv a x) := by
    rw [partialDeriv_def, partialDeriv_def, sum_sub_distrib, ← sum_filter, ← sum_filter, hfac]; ring
  change HasDerivAt (fun t : ℝ ↦ P.lagrangianPoly (γ t)) _ 0
  rw [hfun_eq, ← hderiv_eq]; exact hsum

/-- **First-order simplex optimality**: at any maximizer `x ∈ stdSimplexSet k` of
`P.lagrangianPoly` (with `1 ≤ r`), every normalized partial derivative satisfies
`P.partialDeriv j x ≤ P.lagrangian`. -/
theorem partialDeriv_le_lagrangian_of_lagrangianPoly_eq (P : UniformPattern r k) (hr : 1 ≤ r)
    {x : Fin k → ℝ} (hx : x ∈ stdSimplexSet k) (hmax : P.lagrangianPoly x = P.lagrangian)
    (j : Fin k) : P.partialDeriv j x ≤ P.lagrangian := by
  have hstep : ∀ a b : Fin k, 0 < x a → P.partialDeriv b x ≤ P.partialDeriv a x := by
    intro a b hxa
    by_cases hab : a = b
    · subst hab; exact le_rfl
    · let γ : ℝ → Fin k → ℝ :=
        fun t i ↦ if i = a then x a - t else if i = b then x b + t else x i
      have hslope := (P.hasDerivAt_shift_lagrangianPoly hr x hab).tendsto_slope_zero_right
      have hle0 : (r : ℝ) * (P.partialDeriv b x - P.partialDeriv a x) ≤ 0 := by
        refine le_of_tendsto hslope ?_
        filter_upwards [Ioo_mem_nhdsGT hxa] with t ht
        have hγ : γ t ∈ stdSimplexSet k := by
          refine ⟨fun i ↦ ?_, ?_⟩
          · simp only [γ]; split_ifs
            · linarith [ht.2]
            · linarith [ht.1, hx.1 b]
            · exact hx.1 i
          · have hb_mem : b ∈ univ.erase a := mem_erase.mpr ⟨Ne.symm hab, mem_univ b⟩
            rw [← add_sum_erase univ _ (mem_univ a), ← add_sum_erase (univ.erase a) _ hb_mem]
            have hrest : ∑ i ∈ (univ.erase a).erase b, γ t i =
                ∑ i ∈ (univ.erase a).erase b, x i := sum_congr rfl fun i hi ↦ by
              simp [γ, (mem_erase.mp hi).1, (mem_erase.mp (mem_erase.mp hi).2).1]
            rw [hrest]; simp only [γ, ↓reduceIte, Ne.symm hab]
            have hxsum := hx.2
            rw [← add_sum_erase univ x (mem_univ a),
              ← add_sum_erase (univ.erase a) x hb_mem] at hxsum
            linarith
        have hγ0 : γ 0 = x := by
          funext i; simp only [γ, sub_zero, add_zero]; split_ifs with h1 h2
          · rw [h1]
          · rw [h2]
          · rfl
        have hle : P.lagrangianPoly (γ t) ≤ P.lagrangianPoly (γ 0) := by
          rw [hγ0, hmax]; exact P.lagrangianPoly_le_lagrangian hγ
        change t⁻¹ • (P.lagrangianPoly (γ (0 + t)) - P.lagrangianPoly (γ 0)) ≤ 0
        rw [zero_add, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le) (sub_nonpos.mpr hle)
      have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
      nlinarith
  have hex : ∃ a : Fin k, 0 < x a := by
    by_contra hall; push Not at hall
    have h0 : ∑ i : Fin k, x i = 0 := sum_eq_zero fun i _ ↦ le_antisymm (hall i) (hx.1 i)
    linarith [hx.2]
  rcases hex with ⟨a, hxa⟩
  have heq_a : P.partialDeriv a x = P.lagrangian := by
    calc P.partialDeriv a x
        = (∑ i : Fin k, x i) * P.partialDeriv a x := by rw [hx.2, one_mul]
      _ = ∑ i : Fin k, x i * P.partialDeriv a x := sum_mul _ _ _
      _ = ∑ i : Fin k, x i * P.partialDeriv i x := sum_congr rfl fun i _ ↦ by
            rcases (hx.1 i).eq_or_lt with h0 | hpos
            · rw [← h0, zero_mul, zero_mul]
            · rw [le_antisymm (hstep i a hpos) (hstep a i hxa)]
      _ = P.lagrangian := (P.sum_mul_partialDeriv_eq_lagrangianPoly hr x).trans hmax
  exact (hstep a j hxa).trans_eq heq_a

/-- For a minimal pattern `P`, every optimal simplex weighting `x` has strictly positive
coordinates `0 < x i` on every part `i : Fin k`. -/
theorem pos_of_isMinimal_of_lagrangianPoly_eq (P : UniformPattern r k)
    (hmin : P.IsMinimal) {x : Fin k → ℝ} (hx : x ∈ stdSimplexSet k)
    (hmax : P.lagrangianPoly x = P.lagrangian) (i : Fin k) : 0 < x i := by
  rcases (hx.1 i).eq_or_lt with h0 | hpos
  · exfalso
    have hlt := (isMinimal_iff.mp hmin).2 i
    have hle := (P.deletePart i).lagrangianPoly_le_lagrangian hx
    rw [P.lagrangianPoly_deletePart_of_eq_zero h0.symm, hmax] at hle
    linarith
  · exact hpos

/-- For a minimal pattern `P` (`1 ≤ r`), every optimal simplex weighting `x` satisfies
`P.partialDeriv j x = P.lagrangian` for every part `j : Fin k`. -/
theorem partialDeriv_eq_lagrangian_of_isMinimal (P : UniformPattern r k) (hr : 1 ≤ r)
    (hmin : P.IsMinimal) {x : Fin k → ℝ} (hx : x ∈ stdSimplexSet k)
    (hmax : P.lagrangianPoly x = P.lagrangian) (j : Fin k) :
    P.partialDeriv j x = P.lagrangian := by
  refine le_antisymm (P.partialDeriv_le_lagrangian_of_lagrangianPoly_eq hr hx hmax j) ?_
  by_contra hlt; push Not at hlt
  have hstrict : ∑ i : Fin k, x i * P.partialDeriv i x < ∑ i : Fin k, x i * P.lagrangian :=
    sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left
      (P.partialDeriv_le_lagrangian_of_lagrangianPoly_eq hr hx hmax i) (hx.1 i))
      ⟨j, mem_univ j, mul_lt_mul_of_pos_left hlt
        (P.pos_of_isMinimal_of_lagrangianPoly_eq hmin hx hmax j)⟩
  rw [P.sum_mul_partialDeriv_eq_lagrangianPoly hr x, hmax, ← sum_mul, hx.2, one_mul] at hstrict
  exact lt_irrefl _ hstrict

private lemma tendsto_factorial_mul_choose_pred_div_pow (m : ℕ) :
    Tendsto (fun n : ℕ ↦ (m.factorial : ℝ) * ((n - 1).choose m : ℝ) / (n : ℝ) ^ m)
      atTop (nhds 1) := by
  have h1 : Tendsto (fun n : ℕ ↦
      (m.factorial : ℝ) * ((n - 1).choose m : ℝ) / ((n - 1 : ℕ) : ℝ) ^ m) atTop (nhds 1) :=
    (UniformHypergraph.tendsto_factorial_mul_choose_div_pow m).comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ by omega⟩)
  have h2 : Tendsto (fun n : ℕ ↦ (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ m) atTop (nhds 1) := by
    have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (1 : ℝ) / (n : ℝ)) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds (x := (1 : ℝ)).div_atTop tendsto_natCast_atTop_atTop)
    have hbase : Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
      refine hsub.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [Nat.cast_sub hn, Nat.cast_one, sub_div, div_self (by positivity)]
    simpa using hbase.pow m
  have hmul := h1.mul h2; rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hnm0 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - 1 ≠ 0 by omega)
  rw [div_pow]; field_simp [pow_ne_zero m hnm0]

/-- **Liu–Pikhurko minimum-to-maximum degree bound on pattern subconstructions**: for any
`r`-uniform pattern `P` with `1 ≤ r` and every `δ > 0`, there exist `N₀ : ℕ` and `ε > 0` such that
every `P`-subconstruction `H` on a finite vertex type `V` with `N₀ ≤ Fintype.card V` and
`(P.lagrangian - ε) * ((Fintype.card V - 1).choose (r - 1) : ℝ) ≤ (H.minDegree : ℝ)` satisfies
`(H.maxDegree : ℝ) ≤ (P.lagrangian + δ) * ((Fintype.card V - 1).choose (r - 1) : ℝ)`. -/
theorem exists_maxDegree_le_of_isSubconstruction_minDegree_ge (P : UniformPattern r k)
    (hr : 1 ≤ r) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∃ ε > 0, ∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V],
      N₀ ≤ Fintype.card V → ∀ H : UniformHypergraph r V, P.IsSubconstruction H →
        (P.lagrangian - ε) * ((Fintype.card V - 1).choose (r - 1) : ℝ) ≤ (H.minDegree : ℝ) →
        (H.maxDegree : ℝ) ≤ (P.lagrangian + δ) * ((Fintype.card V - 1).choose (r - 1) : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, 1, one_pos, fun {V} _ _ _ _ _ hsub _ ↦ ?_⟩
    rcases isSubconstruction_iff.mp hsub with ⟨c, _⟩; exact Fin.elim0 (c (Classical.arbitrary V))
  · let K : Set (Fin k → ℝ) :=
      stdSimplexSet k ∩ ⋃ j : Fin k, {x : Fin k → ℝ | P.lagrangian + δ / 2 ≤ P.partialDeriv j x}
    have hK_compact : IsCompact K := (isCompact_stdSimplexSet k).inter_right <|
      isClosed_iUnion_of_finite fun j ↦ isClosed_le continuous_const (P.continuous_partialDeriv j)
    have hη_ex : ∃ η > 0, ∀ x ∈ stdSimplexSet k,
        P.lagrangian - η ≤ P.lagrangianPoly x →
        ∀ j : Fin k, P.partialDeriv j x ≤ P.lagrangian + δ / 2 := by
      by_cases hKne : K.Nonempty
      · rcases hK_compact.exists_isMaxOn hKne P.continuous_lagrangianPoly.continuousOn with
          ⟨x₀, hx₀K, hx₀Max⟩
        have hlt : P.lagrangianPoly x₀ < P.lagrangian := by
          refine lt_of_le_of_ne (P.lagrangianPoly_le_lagrangian hx₀K.1) fun hEq ↦ ?_
          rcases Set.mem_iUnion.mp hx₀K.2 with ⟨j, hj⟩
          have hj' : P.lagrangian + δ / 2 ≤ P.partialDeriv j x₀ := hj
          linarith [P.partialDeriv_le_lagrangian_of_lagrangianPoly_eq hr hx₀K.1 hEq j]
        refine ⟨(P.lagrangian - P.lagrangianPoly x₀) / 2, by linarith, fun x hx hge j ↦ ?_⟩
        by_contra hgt; push Not at hgt
        have hle : P.lagrangianPoly x ≤ P.lagrangianPoly x₀ :=
          hx₀Max ⟨hx, Set.mem_iUnion.mpr ⟨j, hgt.le⟩⟩
        linarith
      · refine ⟨1, one_pos, fun x hx _ j ↦ ?_⟩
        by_contra hgt; push Not at hgt; exact hKne ⟨x, hx, Set.mem_iUnion.mpr ⟨j, hgt.le⟩⟩
    rcases hη_ex with ⟨η, hη, hη_spec⟩
    let ε : ℝ := η / 2
    have hlim1 : Tendsto (fun n : ℕ ↦ ((r.factorial : ℝ) * (n.choose r : ℝ) / (n : ℝ) ^ r) *
        (P.lagrangian - ε)) atTop (nhds (P.lagrangian - ε)) := by
      simpa using (UniformHypergraph.tendsto_factorial_mul_choose_div_pow r).mul_const _
    have hlim2 : Tendsto (fun n : ℕ ↦ (((r - 1).factorial : ℝ) * ((n - 1).choose (r - 1) : ℝ) /
        (n : ℝ) ^ (r - 1)) * (P.lagrangian + δ)) atTop (nhds (P.lagrangian + δ)) := by
      simpa using (tendsto_factorial_mul_choose_pred_div_pow (r - 1)).mul_const _
    rcases eventually_atTop.mp (hlim1.eventually (Ici_mem_nhds
        (show P.lagrangian - η < P.lagrangian - ε by dsimp only [ε]; linarith))) with ⟨N₁, hN₁⟩
    rcases eventually_atTop.mp (hlim2.eventually (Ici_mem_nhds
        (show P.lagrangian + δ / 2 < P.lagrangian + δ by linarith))) with ⟨N₂, hN₂⟩
    refine ⟨max (max N₁ N₂) r, ε, by positivity, fun {V} _ _ _ hN H hsub hmin ↦ ?_⟩
    set n : ℕ := Fintype.card V
    have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
    have hnN₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
    have hn_pos : 0 < n := by have := le_trans (le_max_right _ _) hN; omega
    rcases isSubconstruction_iff.mp hsub with ⟨c, hc⟩
    let x : Fin k → ℝ := fun i ↦ (#(univ.filter (c · = i)) : ℝ) / (n : ℝ)
    have hx : x ∈ stdSimplexSet k := fiberRatio_mem_stdSimplexSet c hn_pos
    have hcr : (n : ℝ) * ((n - 1).choose (r - 1) : ℝ) = (r : ℝ) * (n.choose r : ℝ) := by
      have h := Nat.add_one_mul_choose_eq (n - 1) (r - 1)
      rw [Nat.sub_add_cancel hn_pos, Nat.sub_add_cancel hr, mul_comm (n.choose r)] at h
      exact_mod_cast h
    have hpoly_ge : P.lagrangian - η ≤ P.lagrangianPoly x := by
      have hhand : (n : ℝ) * (H.minDegree : ℝ) ≤ (r : ℝ) * (#(P.blowup c).edges : ℝ) := by
        exact_mod_cast H.card_mul_minDegree_le.trans (Nat.mul_le_mul_left r (card_le_card hc))
      have hedge_ge : (n.choose r : ℝ) * (P.lagrangian - ε) ≤ (#(P.blowup c).edges : ℝ) :=
        le_of_mul_le_mul_left (calc
          (r : ℝ) * ((n.choose r : ℝ) * (P.lagrangian - ε))
              = (n : ℝ) * ((P.lagrangian - ε) * ((n - 1).choose (r - 1) : ℝ)) := by
                rw [← mul_assoc, ← hcr]; ring
            _ ≤ (n : ℝ) * (H.minDegree : ℝ) := mul_le_mul_of_nonneg_left hmin (by positivity)
            _ ≤ (r : ℝ) * (#(P.blowup c).edges : ℝ) := hhand) (by positivity)
      calc P.lagrangian - η
          ≤ ((r.factorial : ℝ) * (n.choose r : ℝ) / (n : ℝ) ^ r) * (P.lagrangian - ε) := hN₁ n hnN₁
        _ = (r.factorial : ℝ) * ((n.choose r : ℝ) * (P.lagrangian - ε)) / (n : ℝ) ^ r := by ring
        _ ≤ (r.factorial : ℝ) * (#(P.blowup c).edges : ℝ) / (n : ℝ) ^ r :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hedge_ge (by positivity))
              (by positivity)
        _ ≤ P.lagrangianPoly x :=
            (div_le_iff₀ (by positivity)).mpr
              (by simpa [x, n, mul_comm] using P.factorial_mul_card_edges_blowup_le c hn_pos)
    have hdeg_all : ∀ v : V,
        (H.degree v : ℝ) ≤ (P.lagrangian + δ) * ((n - 1).choose (r - 1) : ℝ) := fun v ↦ by
      have hdeg_le : (H.degree v : ℝ) ≤ ((P.blowup c).degree v : ℝ) := by
        exact_mod_cast (by
          rw [UniformHypergraph.degree_def, UniformHypergraph.degree_def]
          exact card_le_card fun e he ↦ UniformHypergraph.mem_incEdges_iff.mpr
            ⟨hc (UniformHypergraph.mem_incEdges_iff.mp he).1,
              (UniformHypergraph.mem_incEdges_iff.mp he).2⟩ :
          H.degree v ≤ (P.blowup c).degree v)
      have hmul_le : ((r - 1).factorial : ℝ) * (H.degree v : ℝ) ≤
          ((r - 1).factorial : ℝ) * ((P.lagrangian + δ) * ((n - 1).choose (r - 1) : ℝ)) :=
        calc ((r - 1).factorial : ℝ) * (H.degree v : ℝ)
            ≤ ((r - 1).factorial : ℝ) * ((P.blowup c).degree v : ℝ) :=
              mul_le_mul_of_nonneg_left hdeg_le (by positivity)
          _ ≤ (n : ℝ) ^ (r - 1) * P.partialDeriv (c v) x := by
              simpa [x, n] using P.factorial_mul_degree_blowup_le c v
          _ ≤ (n : ℝ) ^ (r - 1) * (P.lagrangian + δ / 2) :=
              mul_le_mul_of_nonneg_left (hη_spec x hx hpoly_ge (c v)) (by positivity)
          _ ≤ (n : ℝ) ^ (r - 1) * ((((r - 1).factorial : ℝ) * ((n - 1).choose (r - 1) : ℝ) /
                (n : ℝ) ^ (r - 1)) * (P.lagrangian + δ)) :=
              mul_le_mul_of_nonneg_left (hN₂ n hnN₂) (by positivity)
          _ = ((r - 1).factorial : ℝ) * ((P.lagrangian + δ) * ((n - 1).choose (r - 1) : ℝ)) := by
              have hnp0 : (n : ℝ) ^ (r - 1) ≠ 0 := by positivity
              field_simp [hnp0]
      exact le_of_mul_le_mul_left hmul_le (by positivity)
    have hmem : H.maxDegree ∈ univ.image H.degree := by
      rw [UniformHypergraph.maxDegree_def]; exact max'_mem _ _
    rcases mem_image.mp hmem with ⟨v, _, hv⟩
    rw [← hv]; exact hdeg_all v

end LagrangianPolynomial

end UniformPattern

/-! ### Stability implication and non-vacuity witnesses -/

namespace UniformHypergraph

/-- When `1 ≤ r` and `singleTuranDensity F = P.lagrangian` (for instance whenever `(F, P)` is an
eventually Turán pair), vertex-extendability implies weak vertex-extendability via the
minimum-to-maximum degree bound on pattern subconstructions. -/
theorem IsVertexExtendable.isWeaklyVertexExtendable {r k : ℕ} {W : Type*} [Fintype W]
    {F : UniformHypergraph r W} {P : UniformPattern r k} (h : F.IsVertexExtendable P)
    (hr : 1 ≤ r) (hdens : singleTuranDensity F = P.lagrangian) :
    F.IsWeaklyVertexExtendable P := by
  rcases isVertexExtendable_iff.mp h with ⟨N₁, ζ₁, hζ₁, hve⟩
  refine isWeaklyVertexExtendable_iff.mpr fun δ hδ ↦ ?_
  rcases P.exists_maxDegree_le_of_isSubconstruction_minDegree_ge hr hδ with ⟨N₂, ε, hε, hLP⟩
  refine ⟨max N₁ N₂, min ζ₁ ε, lt_min hζ₁ hε, fun n _ hn H hfree hmin v hv ↦ ?_⟩
  have hmin₁ : (singleTuranDensity F - ζ₁) * ((n - 1).choose (r - 1) : ℝ) ≤ (H.minDegree : ℝ) :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left _ _) _) (by positivity)).trans hmin
  have hsub : P.IsSubconstruction H := hve n (le_trans (le_max_left _ _) hn) H hfree hmin₁ v hv
  have hmin₂ : (P.lagrangian - ε) * ((Fintype.card (Fin n) - 1).choose (r - 1) : ℝ) ≤
      (H.minDegree : ℝ) := by
    rw [Fintype.card_fin, ← hdens]
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_right _ _) _)
      (by positivity)).trans hmin
  have hmax := hLP (by simpa using le_trans (le_max_right _ _) hn) H hsub hmin₂
  rw [Fintype.card_fin, ← hdens] at hmax
  exact (by exact_mod_cast H.degree_le_maxDegree v : (H.degree v : ℝ) ≤ _).trans hmax

section Witnesses

private lemma lagrangian_empty_eq_zero (r k : ℕ) : (UniformPattern.empty r k).lagrangian = 0 := by
  have h0 : ∀ n : ℕ, (UniformPattern.empty r k).maxEdges n = 0 := fun n ↦ by
    rw [UniformPattern.maxEdges_def]
    refine Nat.eq_zero_of_le_zero (csSup_le' ?_)
    rintro _ ⟨c, rfl⟩
    suffices h : ((UniformPattern.empty r k).blowup c).edges = ∅ by simp [h]
    ext e; simp
  have hlim : Tendsto (fun n : ℕ ↦ ((UniformPattern.empty r k).maxEdges n : ℝ) / (n.choose r : ℝ))
      atTop (nhds 0) := by simp [h0]
  exact tendsto_nhds_unique (UniformPattern.empty r k).tendsto_maxEdges_div_choose hlim

/-- The complete `2`-uniform simple pattern on `2` parts has Lagrangian `1 / 2`. -/
theorem lagrangian_completePattern_two_two :
    (UniformPattern.completePattern 2 2).lagrangian = 1 / 2 := by
  have hedges : (UniformPattern.completePattern 2 2).edges = {({0, 1} : Finset (Fin 2)).val} := by
    ext Y; rw [UniformPattern.mem_edges_completePattern_iff, mem_singleton]
    refine ⟨fun ⟨hc, hnd⟩ ↦ ?_, fun h ↦ by subst h; decide⟩
    have hfin : (⟨Y, hnd⟩ : Finset (Fin 2)) = {0, 1} := eq_of_subset_of_card_le
      (fun x _ ↦ by fin_cases x <;> decide) (by simpa using hc.ge)
    exact congrArg Finset.val hfin
  have hpoly : ∀ x : Fin 2 → ℝ,
      (UniformPattern.completePattern 2 2).lagrangianPoly x = 2 * x 0 * x 1 := fun x ↦ by
    rw [UniformPattern.lagrangianPoly_def, hedges, sum_singleton, Fin.prod_univ_two]
    have c0 : (({0, 1} : Finset (Fin 2)).val).count 0 = 1 := by decide
    have c1 : (({0, 1} : Finset (Fin 2)).val).count 1 = 1 := by decide
    rw [c0, c1]; norm_num; ring
  rw [(UniformPattern.completePattern 2 2).lagrangian_eq_sSup_lagrangianPoly (by omega)]
  refine IsGreatest.csSup_eq ⟨⟨![1 / 2, 1 / 2], ⟨fun i ↦ by fin_cases i <;> norm_num,
    by simp [Fin.sum_univ_two]; norm_num⟩, by rw [hpoly]; norm_num⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [hpoly]
  have hsum : x 0 + x 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2
  nlinarith [sq_nonneg (x 0 - x 1)]

/-- `UniformPattern.completePattern 2 2` is minimal. -/
theorem isMinimal_completePattern_two_two :
    (UniformPattern.completePattern 2 2).IsMinimal := by
  refine UniformPattern.isMinimal_iff.mpr ⟨by omega, fun i ↦ ?_⟩
  have hdel : (UniformPattern.completePattern 2 2).deletePart i = UniformPattern.empty 2 2 := by
    ext Y; simp only [UniformPattern.mem_edges_deletePart_iff,
      UniformPattern.mem_edges_completePattern_iff, UniformPattern.edges_empty, notMem_empty,
      iff_false, not_and]
    intro ⟨hc, hnd⟩ hni
    have hle : #(⟨Y, hnd⟩ : Finset (Fin 2)) ≤ #(univ.erase i) := card_le_card fun x hx ↦
      mem_erase.mpr ⟨fun hEq ↦ hni (hEq ▸ hx), mem_univ x⟩
    have hcard : #(univ.erase i) = 1 := by rw [card_erase_of_mem (mem_univ i), card_univ]; simp
    have hY2 : #(⟨Y, hnd⟩ : Finset (Fin 2)) = 2 := hc
    omega
  rw [hdel, lagrangian_empty_eq_zero, lagrangian_completePattern_two_two]; norm_num

/-- Non-minimal pattern witness on `Fin 3` with an unused part and positive Lagrangian `1 / 2`. -/
theorem exists_nonempty_not_isMinimal_pattern :
    ∃ P : UniformPattern 2 3, 0 < P.lagrangian ∧ ¬ P.IsMinimal := by
  let Y₀ : Multiset (Fin 3) := ({0, 1} : Finset (Fin 3)).val
  let P : UniformPattern 2 3 := ⟨{Y₀}, fun Y hY ↦ by rw [mem_singleton.mp hY]; decide⟩
  have hdel2 : P.deletePart 2 = P := by
    ext Y; simp only [UniformPattern.mem_edges_deletePart_iff, and_iff_left_iff_imp]
    intro hY; have : Y = Y₀ := mem_singleton.mp hY; subst this; decide
  have hpos : 0 < P.lagrangian := by
    let x : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
    have hx : x ∈ UniformPattern.stdSimplexSet 3 :=
      ⟨fun i ↦ by fin_cases i <;> norm_num [x], by simp [Fin.sum_univ_three, x]; norm_num⟩
    have hpx : P.lagrangianPoly x = 1 / 2 := by
      rw [UniformPattern.lagrangianPoly_def]
      change (Nat.factorial 2 : ℝ) * ∑ Y ∈ ({Y₀} : Finset _), _ = 1 / 2
      rw [sum_singleton, Fin.prod_univ_three]
      have c0 : Y₀.count 0 = 1 := by decide
      have c1 : Y₀.count 1 = 1 := by decide
      have c2 : Y₀.count 2 = 0 := by decide
      rw [c0, c1, c2]; norm_num [x]
    linarith [P.lagrangianPoly_le_lagrangian hx]
  exact ⟨P, hpos, fun hmin ↦ by
    linarith [(UniformPattern.isMinimal_iff.mp hmin).2 2, congrArg UniformPattern.lagrangian hdel2]⟩

/-- Positive and negative witnesses on `[Nontrivial]` carriers (`complete 2 (Fin 2)` and
`complete 2 (Fin 3)`) for `IsTuranPair`, `IsEventuallyTuranPair`, `IsDegreeStable`,
`IsVertexExtendable`, `IsWeaklyVertexExtendable`, and `IsEdgeStable`. -/
theorem exists_nontrivial_turanPair_and_stability_witnesses :
    (complete 2 (Fin 2)).IsTuranPair (UniformPattern.empty 2 2) ∧
      (complete 2 (Fin 2)).IsDegreeStable (UniformPattern.empty 2 2) ∧
      (complete 2 (Fin 2)).IsVertexExtendable (UniformPattern.empty 2 2) ∧
      (complete 2 (Fin 2)).IsWeaklyVertexExtendable (UniformPattern.empty 2 2) ∧
      (complete 2 (Fin 2)).IsEdgeStable (UniformPattern.empty 2 2) ∧
      ¬ (complete 2 (Fin 2)).IsEventuallyTuranPair (UniformPattern.completePattern 2 2) ∧
      ¬ (complete 2 (Fin 3)).IsEdgeStable (UniformPattern.empty 2 2) := by
  have hK2_free_iff : ∀ {n : ℕ} (H : UniformHypergraph 2 (Fin n)),
      ¬ (complete 2 (Fin 2)).Embeds H → H.edges = ∅ := fun H hfree ↦ by
    by_contra hne
    rcases Finset.ne_empty_iff_nonempty.mp hne with ⟨e, he⟩
    rcases card_eq_two.mp (H.edge_card e he) with ⟨a, b, hab, rfl⟩
    refine hfree (embeds_iff.mpr ⟨![a, b], isEmbed_iff.mpr ⟨fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all, isHom_iff.mpr fun f hf ↦ ?_⟩⟩)
    have hf2 : f = {0, 1} := eq_of_subset_of_card_le
      (fun x _ ↦ by fin_cases x <;> decide) (by rw [mem_edges_complete.mp hf]; decide)
    subst hf2
    rwa [show ({0, 1} : Finset (Fin 2)).image ![a, b] = {a, b} by ext x; simp]
  have hpair : (complete 2 (Fin 2)).IsTuranPair (UniformPattern.empty 2 2) :=
    isTuranPair_iff.mpr ⟨fun n c hemb ↦ by
      rcases embeds_iff.mp hemb with ⟨f, hf⟩
      have hedge := (isEmbed_iff.mp hf).2.image_mem
        (mem_edges_complete.mpr (by decide : #({0, 1} : Finset (Fin 2)) = 2))
      rw [UniformPattern.mem_edges_blowup_iff, UniformPattern.edges_empty] at hedge
      exact notMem_empty _ hedge,
      fun n H hfree _ ↦ UniformPattern.isConstruction_iff.mpr
        ⟨fun _ ↦ 0, by ext e; simp [hK2_free_iff H hfree]⟩⟩
  have hdeg : (complete 2 (Fin 2)).IsDegreeStable (UniformPattern.empty 2 2) :=
    isDegreeStable_iff.mpr ⟨0, 1, one_pos, fun n _ _ H hfree _ ↦
      UniformPattern.isSubconstruction_iff.mpr ⟨fun _ ↦ 0, by simp [hK2_free_iff H hfree]⟩⟩
  have hve := hdeg.isVertexExtendable
  have hwve := hve.isWeaklyVertexExtendable (by omega)
    (singleTuranDensity_eq_lagrangian_of_isEventuallyTuranPair hpair.isEventuallyTuranPair)
  have hedge_st : (complete 2 (Fin 2)).IsEdgeStable (UniformPattern.empty 2 2) :=
    isEdgeStable_iff.mpr fun δ hδ ↦ ⟨0, δ, hδ, fun n _ H hfree hcard ↦
      ⟨H, Subset.rfl, hcard, UniformPattern.isSubconstruction_iff.mpr
        ⟨fun _ ↦ 0, by simp [hK2_free_iff H hfree]⟩⟩⟩
  refine ⟨hpair, hdeg, hve, hwve, hedge_st, ?_, ?_⟩
  · intro hbad
    refine (isEventuallyTuranPair_iff.mp hbad).1 2 ![0, 1]
      (embeds_iff.mpr ⟨id, isEmbed_iff.mpr ⟨Function.injective_id, isHom_iff.mpr fun e he ↦ ?_⟩⟩)
    rw [image_id, UniformPattern.mem_edges_blowup_iff, UniformPattern.mem_edges_completePattern_iff]
    have he2 : e = {0, 1} := eq_of_subset_of_card_le
      (fun x _ ↦ by fin_cases x <;> decide) (by rw [mem_edges_complete.mp he]; decide)
    subst he2
    have hprof : UniformPattern.profile (![0, 1] : Fin 2 → Fin 2) {0, 1} = 0 ::ₘ {1} := by
      rw [UniformPattern.profile_insert (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))),
        show ({1} : Finset (Fin 2)) = insert 1 ∅ from rfl,
        UniformPattern.profile_insert (notMem_empty (1 : Fin 2)),
        UniformPattern.profile_empty]; rfl
    rw [hprof]; decide
  · intro hst
    rcases isEdgeStable_iff.mp hst (1 / 4) (by norm_num) with ⟨N₀, ζ, hζ, hN₀⟩
    have hdens := one_half_le_singleTuranDensity_complete_two_three
    let n : ℕ := max N₀ 2
    have hpos : (0 : ℝ) < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (le_max_right N₀ 2)
    have hnot_empty : ¬ (complete 2 (Fin 3)).Embeds (empty 2 (Fin n)) := fun hemb ↦ by
      rcases embeds_iff.mp hemb with ⟨f, hf⟩
      have hmem := (isEmbed_iff.mp hf).2.image_mem
        (mem_edges_complete.mpr (by decide : #({0, 1} : Finset (Fin 3)) = 2))
      rw [edges_empty] at hmem; exact notMem_empty _ hmem
    rcases exists_not_embeds_card_edges_eq_singleTuranNumber hnot_empty with ⟨H, hHfree, hHcard⟩
    have hge :
        (singleTuranDensity (complete 2 (Fin 3)) - ζ) * (n.choose 2 : ℝ) ≤ (#H.edges : ℝ) := by
      have hlo := singleTuranDensity_le_singleTuranNumber_div_choose (complete 2 (Fin 3))
        (le_max_right N₀ 2)
      have hmul := (le_div_iff₀ hpos).mp hlo
      rw [hHcard]; nlinarith
    rcases hN₀ n (le_max_left N₀ 2) H hHfree hge with ⟨H', _, hH'card, hsub⟩
    rcases UniformPattern.isSubconstruction_iff.mp hsub with ⟨c, hc⟩
    have hH'0 : #H'.edges = 0 := by
      have hemp : ((UniformPattern.empty 2 2).blowup c).edges = ∅ := by ext e; simp
      rw [hemp] at hc; rw [subset_empty.mp hc, card_empty]
    rw [hH'0, Nat.cast_zero] at hH'card; nlinarith

end Witnesses

end UniformHypergraph

end TauCeti
