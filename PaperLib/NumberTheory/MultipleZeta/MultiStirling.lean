module

public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import PaperLib.NumberTheory.MultipleZeta.SeqHarmonicSum

/-!
# Integer-Weighted Multiple Logarithms, Multi-Stirling Numbers, and Formal Series

This module develops finite integer-weighted multiple harmonic sums, the coefficients and formal
power series of integer-weighted multiple logarithms over commutative $\mathbb{Q}$-algebras,
and multi-Stirling numbers of the first kind, establishing their combinatorial identities,
polynomial growth bounds, formal differential recurrences, and specialization to Stirling numbers of
the first kind and powers of $-\log(1 - X)$.

## Main declarations

- `PaperLib.MultiLogarithm.multiHarmonicSum`: finite integer-weighted multiple harmonic sum
  $\sum_{0 < n_1 < \cdots < n_r \le n} n_1^{-k_1} \cdots n_r^{-k_r}$.
- `PaperLib.MultiLogarithm.multiLogCoeff`, `PaperLib.MultiLogarithm.abs_multiLogCoeff_le`:
  coefficients of the integer-weighted multiple logarithm series and their polynomial growth bound.
- `PaperLib.MultiLogarithm.multiStirlingFirst`, `PaperLib.MultiLogarithm.multiStirlingFirst_length`,
  `PaperLib.MultiLogarithm.multiStirlingFirst_concat_succ`,
  `PaperLib.MultiLogarithm.multiStirlingFirst_replicate_one`: multi-Stirling numbers of the first
  kind, diagonal evaluation, triangular recurrence, and unit-weight Stirling specialization.
- `PaperLib.PowerSeries.multiLog`, `PaperLib.PowerSeries.X_mul_derivative_multiLog_concat`,
  `PaperLib.PowerSeries.one_sub_X_mul_derivative_multiLog_concat_one`,
  `PaperLib.PowerSeries.multiLog_replicate_one`: formal multiple logarithm generating series over
  any commutative $\mathbb{Q}$-algebra, its differential recurrences, and its logarithmic-power and
  Stirling specializations.
- `PaperLib.PowerSeries.multiLog_one_two_ne_one_one`: concrete weight-separation evaluation on `ℚ`.

## References

* Taekyun Kim, Dae San Kim, Jin-Woo park, Jongkyum Kwon, *A note on multi-Euler-Genocchi and
  degenerate multi-Euler-Genocchi polynomials*, arXiv:2301.05929 (2023) (source licensed under
  CC0 1.0).
-/

public section

open Finset

private lemma list_eq_nil_or_append_singleton (k : List ℤ) :
    k = [] ∨ ∃ k' : List ℤ, ∃ a : ℤ, k = k' ++ [a] := by
  cases h : k.reverse with
  | nil => exact Or.inl (List.reverse_eq_nil_iff.mp h)
  | cons a rev =>
    refine Or.inr ⟨rev.reverse, a, ?_⟩
    simpa using congrArg List.reverse h

namespace PaperLib.MultiLogarithm

/-! ### Finite integer-weighted multiple harmonic sums -/

section MultiHarmonicSum

/-- Finite integer-weighted multiple harmonic sum
$H_n(k_1, \dots, k_r) = \sum_{0 < n_1 < \cdots < n_r \le n} \frac{1}{n_1^{k_1} \cdots n_r^{k_r}}$
over $\mathbb{Q}$, with $H_n(\varnothing) = 1$. -/
@[expose] def multiHarmonicSum (n : ℕ) (k : List ℤ) : ℚ :=
  MultipleZeta.seqHarmonicSum n (k.reverse.map fun ki m ↦ ((m : ℚ) ^ ki)⁻¹)

/-- Definitional unfolding of `PaperLib.MultiLogarithm.multiHarmonicSum` via
`MultipleZeta.seqHarmonicSum`. -/
theorem multiHarmonicSum_def (n : ℕ) (k : List ℤ) :
    multiHarmonicSum n k =
      MultipleZeta.seqHarmonicSum n (k.reverse.map fun ki m ↦ ((m : ℚ) ^ ki)⁻¹) :=
  rfl

/-- Empty-weight evaluation $H_n(\varnothing) = 1$. -/
@[simp, grind =]
theorem multiHarmonicSum_nil (n : ℕ) : multiHarmonicSum n [] = 1 := by
  simp [multiHarmonicSum_def]

/-- At upper bound $n = 0$, `multiHarmonicSum 0 k = 0` for every nonempty weight list `k`. -/
@[simp, grind =]
theorem multiHarmonicSum_zero_of_ne_nil {k : List ℤ} (hk : k ≠ []) :
    multiHarmonicSum 0 k = 0 := by
  rw [multiHarmonicSum_def]
  exact MultipleZeta.seqHarmonicSum_zero_of_ne_nil (by simp [hk])

/-- When the upper bound $n$ is strictly less than the depth `k.length`,
`multiHarmonicSum n k = 0`. -/
@[grind =]
theorem multiHarmonicSum_of_lt_length {n : ℕ} {k : List ℤ} (h : n < k.length) :
    multiHarmonicSum n k = 0 := by
  rw [multiHarmonicSum_def]
  exact MultipleZeta.seqHarmonicSum_of_lt_length (by simpa using h)

/-- Recursive snoc-unfolding step for `PaperLib.MultiLogarithm.multiHarmonicSum`. -/
theorem multiHarmonicSum_concat (n : ℕ) (k : List ℤ) (a : ℤ) :
    multiHarmonicSum n (k ++ [a]) =
      ∑ m ∈ Finset.Icc 1 n, ((m : ℚ) ^ a)⁻¹ * multiHarmonicSum (m - 1) k := by
  simp [multiHarmonicSum_def]

/-- Upper-endpoint step recurrence for `PaperLib.MultiLogarithm.multiHarmonicSum`:
$H_{n+1}(k_1, \dots, k_r, a) = H_n(k_1, \dots, k_r, a) + (n + 1)^{-a} H_n(k_1, \dots, k_r)$. -/
@[grind =]
theorem multiHarmonicSum_concat_succ (n : ℕ) (k : List ℤ) (a : ℤ) :
    multiHarmonicSum (n + 1) (k ++ [a]) =
      multiHarmonicSum n (k ++ [a]) + ((n + 1 : ℚ) ^ a)⁻¹ * multiHarmonicSum n k := by
  rw [multiHarmonicSum_def, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.map_cons, MultipleZeta.seqHarmonicSum_succ]
  simp [multiHarmonicSum_def]

/-- Depth-$1$ evaluation $H_n([a]) = \sum_{m=1}^n m^{-a}$. -/
@[grind =]
theorem multiHarmonicSum_singleton (n : ℕ) (a : ℤ) :
    multiHarmonicSum n [a] = ∑ m ∈ Finset.Icc 1 n, ((m : ℚ) ^ a)⁻¹ := by
  simpa using multiHarmonicSum_concat n [] a

/-- Equivalence of `PaperLib.MultiLogarithm.multiHarmonicSum` with the sum over strictly monotone
tuples `u : Fin k.length → Fin n` via $n_i = u(i) + 1$. -/
theorem multiHarmonicSum_eq_sum_strictMono (n : ℕ) (k : List ℤ) :
    multiHarmonicSum n k =
      ∑ u : {u : Fin k.length → Fin n // StrictMono u},
        ∏ i : Fin k.length, (((u.val i : ℕ) + 1 : ℚ) ^ k[i])⁻¹ := by
  let fs : List (ℕ → ℚ) := k.reverse.map fun ki m ↦ ((m : ℚ) ^ ki)⁻¹
  have hlen : fs.length = k.length := by simp [fs]
  let heqv :
      {v : Fin fs.length → Fin n // StrictAnti v} ≃
        {u : Fin k.length → Fin n // StrictMono u} :=
    { toFun := fun v ↦
        ⟨fun i ↦ v.val (i.rev.cast hlen.symm), fun i j hij ↦
          v.property ((Fin.castOrderIso hlen.symm).strictMono (Fin.rev_lt_rev.mpr hij))⟩
      invFun := fun u ↦
        ⟨fun i ↦ u.val (i.cast hlen).rev, fun i j hij ↦
          u.property (Fin.rev_lt_rev.mpr ((Fin.castOrderIso hlen).strictMono hij))⟩
      left_inv := fun v ↦ by
        ext i
        simp [Fin.rev_rev]
      right_inv := fun u ↦ by
        ext i
        simp [Fin.rev_rev] }
  rw [multiHarmonicSum_def]
  change MultipleZeta.seqHarmonicSum n fs = _
  rw [MultipleZeta.seqHarmonicSum_eq_sum_strictAnti]
  refine Fintype.sum_equiv heqv _ _ fun v ↦ ?_
  let idxEqv : Fin fs.length ≃ Fin k.length :=
    (Fin.castOrderIso hlen).toEquiv.trans Fin.revPerm
  refine Fintype.prod_equiv idxEqv _ _ fun i ↦ ?_
  have hi : (i : ℕ) < k.length := i.isLt.trans_eq hlen
  have hidx : (idxEqv i : ℕ) = k.length - 1 - (i : ℕ) := by
    simp [idxEqv]
    omega
  have hrev_val : ((idxEqv i).rev.cast hlen.symm) = i := by
    ext
    simp [idxEqv]
  have hval : (heqv v).val (idxEqv i) = v.val i := by
    change v.val ((idxEqv i).rev.cast hlen.symm) = v.val i
    rw [hrev_val]
  have hk_get : k.reverse[i.val]'(by simpa [fs] using i.isLt) = k[idxEqv i] := by
    rw [List.getElem_reverse]
    simp [hidx]
  simp only [fs, Fin.getElem_fin, List.getElem_map, hval, hk_get, Nat.cast_add, Nat.cast_one]

/-- Diagonal evaluation $H_r(k_1, \dots, k_r) = \prod_{i=0}^{r-1} (i + 1)^{-k_i}$ at $n = r$. -/
theorem multiHarmonicSum_length (k : List ℤ) :
    multiHarmonicSum k.length k = ∏ i : Fin k.length, (((i : ℕ) + 1 : ℚ) ^ k[i])⁻¹ := by
  have hmain : ∀ L : ℕ, ∀ k : List ℤ, k.length = L →
      multiHarmonicSum k.length k = ∏ i : Fin k.length, (((i : ℕ) + 1 : ℚ) ^ k[i])⁻¹ := by
    intro L
    induction L with
    | zero =>
      intro k hk
      rw [List.eq_nil_of_length_eq_zero hk]
      simp
    | succ L ih =>
      intro k hk
      rcases list_eq_nil_or_append_singleton k with rfl | ⟨k', a, rfl⟩
      · simp at hk
      · have hk' : k'.length = L := by simpa using hk
        conv_lhs => rw [List.length_append, List.length_singleton, multiHarmonicSum_concat]
        have hsum :
            ∑ m ∈ Finset.Icc 1 (k'.length + 1), ((m : ℚ) ^ a)⁻¹ * multiHarmonicSum (m - 1) k' =
              ((k'.length + 1 : ℚ) ^ a)⁻¹ * multiHarmonicSum k'.length k' := by
          rw [Finset.sum_Icc_succ_top (Nat.succ_pos k'.length), Nat.add_sub_cancel,
            Nat.cast_add, Nat.cast_one]
          have hzero :
              ∑ m ∈ Finset.Icc 1 k'.length, ((m : ℚ) ^ a)⁻¹ * multiHarmonicSum (m - 1) k' =
                0 := by
            refine Finset.sum_eq_zero fun m hm ↦ ?_
            rcases Finset.mem_Icc.mp hm with ⟨hm1, hmk⟩
            rw [multiHarmonicSum_of_lt_length (by omega), mul_zero]
          rw [hzero, zero_add]
        rw [hsum, ih k' hk']
        let e : Fin (k'.length + 1) ≃ Fin (k' ++ [a]).length :=
          (Fin.castOrderIso (List.length_append.trans (by simp)).symm).toEquiv
        refine Eq.trans ?_ (Fintype.prod_equiv e
          (fun i ↦ (((e i : ℕ) + 1 : ℚ) ^ (k' ++ [a])[e i])⁻¹)
          (fun i ↦ (((i : ℕ) + 1 : ℚ) ^ (k' ++ [a])[i])⁻¹) fun _ ↦ rfl)
        rw [Fin.prod_univ_castSucc, mul_comm]
        congr 1
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hi : (i : ℕ) < k'.length := i.isLt
          simp [e, List.getElem_append_left hi]
        · simp [e]
  exact hmain k.length k rfl

private lemma abs_inv_natCast_zpow_le {j n : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n + 1) (a : ℤ) :
    |((j : ℚ) ^ a)⁻¹| ≤ (n + 1 : ℚ) ^ a.natAbs := by
  have hj_pos : (0 : ℚ) < j := by positivity
  have hj_le : (j : ℚ) ≤ (n + 1 : ℚ) := by exact_mod_cast hjn
  have hj_ge_one : (1 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj1
  rw [abs_of_pos (inv_pos.mpr (zpow_pos hj_pos a))]
  rcases le_or_gt 0 a with ha | ha
  · have hpow_ge : (1 : ℚ) ≤ (j : ℚ) ^ a := by
      lift a to ℕ using ha
      exact_mod_cast one_le_pow₀ hj_ge_one
    have hpow_rhs : (1 : ℚ) ≤ (n + 1 : ℚ) ^ a.natAbs :=
      one_le_pow₀ (by linarith : (1 : ℚ) ≤ (n + 1 : ℚ))
    exact (inv_le_one_of_one_le₀ hpow_ge).trans hpow_rhs
  · have hneg : -a = (a.natAbs : ℤ) := by omega
    rw [← zpow_neg, hneg, zpow_natCast]
    exact pow_le_pow_left₀ hj_pos.le hj_le _

/-- Polynomial growth bound $|H_n(k)| \le (n + 1)^{|k| + \sum_i |k_i|}$ for finite integer-weighted
multiple harmonic sums. -/
theorem abs_multiHarmonicSum_le (n : ℕ) (k : List ℤ) :
    |multiHarmonicSum n k| ≤ (n + 1 : ℚ) ^ (k.length + (k.map Int.natAbs).sum) := by
  induction k using List.reverseRecOn generalizing n with
  | nil => simp
  | append_singleton k a ih =>
    rw [multiHarmonicSum_concat]
    calc
      |∑ m ∈ Finset.Icc 1 n, ((m : ℚ) ^ a)⁻¹ * multiHarmonicSum (m - 1) k|
          ≤ ∑ m ∈ Finset.Icc 1 n, |((m : ℚ) ^ a)⁻¹ * multiHarmonicSum (m - 1) k| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ Finset.Icc 1 n,
            (n + 1 : ℚ) ^ (a.natAbs + (k.length + (k.map Int.natAbs).sum)) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rcases Finset.mem_Icc.mp hm with ⟨hm1, hmn⟩
        rw [abs_mul, pow_add]
        refine mul_le_mul (abs_inv_natCast_zpow_le hm1 (by omega) a) ?_ (abs_nonneg _)
          (by positivity)
        have ihm := ih (m - 1)
        have hbase : ((m - 1 : ℕ) + 1 : ℚ) ≤ (n + 1 : ℚ) := by
          norm_cast
          omega
        exact ihm.trans (pow_le_pow_left₀ (by positivity) hbase _)
      _ = (n : ℚ) * (n + 1 : ℚ) ^ (a.natAbs + (k.length + (k.map Int.natAbs).sum)) := by
        simp [Nat.card_Icc]
      _ ≤ (n + 1 : ℚ) * (n + 1 : ℚ) ^ (a.natAbs + (k.length + (k.map Int.natAbs).sum)) := by
        refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (n + 1 : ℚ) ^ ((k ++ [a]).length + ((k ++ [a]).map Int.natAbs).sum) := by
        rw [← pow_succ']
        congr 1
        simp only [List.length_append, List.length_singleton, List.map_append, List.map_singleton,
          List.sum_append, List.sum_singleton]
        omega

end MultiHarmonicSum

/-! ### Multiple logarithm coefficients and growth bound -/

section MultiLogCoeff

/-- The $n$-th Taylor coefficient of the integer-weighted multiple logarithm
$\mathrm{Li}_{k_1, \dots, k_r}(t) = \sum_{n=0}^{\infty} c_{\mathbf{k}}(n)\, t^n$:
$c_{\varnothing}(n) = \delta_{n, 0}$, $c_{(\mathbf{k}, a)}(0) = 0$, and
$c_{(\mathbf{k}, a)}(m + 1) = (m + 1)^{-a} H_m(\mathbf{k})$. -/
@[expose] def multiLogCoeff (k : List ℤ) (n : ℕ) : ℚ :=
  match k.reverse with
  | [] => if n = 0 then 1 else 0
  | a :: rev =>
    match n with
    | 0 => 0
    | m + 1 => ((m + 1 : ℚ) ^ a)⁻¹ * multiHarmonicSum m rev.reverse

/-- Definitional unfolding of `PaperLib.MultiLogarithm.multiLogCoeff`. -/
theorem multiLogCoeff_def (k : List ℤ) (n : ℕ) :
    multiLogCoeff k n =
      match k.reverse with
      | [] => if n = 0 then 1 else 0
      | a :: rev =>
        match n with
        | 0 => 0
        | m + 1 => ((m + 1 : ℚ) ^ a)⁻¹ * multiHarmonicSum m rev.reverse :=
  rfl

/-- Empty-weight evaluation $c_{\varnothing}(n) = \delta_{n, 0}$. -/
@[simp, grind =]
theorem multiLogCoeff_nil (n : ℕ) : multiLogCoeff [] n = if n = 0 then 1 else 0 :=
  rfl

/-- Constant-term vanishing $c_{(\mathbf{k}, a)}(0) = 0$ for every nonempty weight list. -/
@[simp, grind =]
theorem multiLogCoeff_concat_zero (k : List ℤ) (a : ℤ) :
    multiLogCoeff (k ++ [a]) 0 = 0 := by
  simp [multiLogCoeff_def]

/-- Successor evaluation $c_{(\mathbf{k}, a)}(m + 1) = (m + 1)^{-a} H_m(\mathbf{k})$. -/
@[simp, grind =]
theorem multiLogCoeff_concat_succ (k : List ℤ) (a : ℤ) (m : ℕ) :
    multiLogCoeff (k ++ [a]) (m + 1) = ((m + 1 : ℚ) ^ a)⁻¹ * multiHarmonicSum m k := by
  simp [multiLogCoeff_def]

/-- Vanishing $c_{\mathbf{k}}(n) = 0$ whenever $n < |\mathbf{k}|$. -/
@[grind =]
theorem multiLogCoeff_eq_zero_of_lt {k : List ℤ} {n : ℕ} (h : n < k.length) :
    multiLogCoeff k n = 0 := by
  rcases list_eq_nil_or_append_singleton k with rfl | ⟨k', a, rfl⟩
  · simp at h
  · cases n with
    | zero => simp
    | succ m =>
      rw [multiLogCoeff_concat_succ,
        multiHarmonicSum_of_lt_length (by simpa [List.length_append] using h), mul_zero]

/-- Partial-sum relation $\sum_{m=0}^n c_{\mathbf{k}}(m) = H_n(\mathbf{k})$. -/
theorem sum_range_succ_multiLogCoeff (n : ℕ) (k : List ℤ) :
    ∑ m ∈ Finset.range (n + 1), multiLogCoeff k m = multiHarmonicSum n k := by
  rcases list_eq_nil_or_append_singleton k with rfl | ⟨k', a, rfl⟩
  · rw [Finset.sum_range_succ']
    simp
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, multiLogCoeff_concat_succ, multiHarmonicSum_concat_succ]

/-- Depth-$1$ evaluation $c_{[a]}(n) = n^{-a}$ for $n \ge 1$, with $c_{[a]}(0) = 0$. -/
@[simp, grind =]
theorem multiLogCoeff_singleton (a : ℤ) (n : ℕ) :
    multiLogCoeff [a] n = if n = 0 then 0 else ((n : ℚ) ^ a)⁻¹ := by
  cases n with
  | zero => simp [multiLogCoeff_def]
  | succ m =>
    rw [← List.nil_append [a], multiLogCoeff_concat_succ, multiHarmonicSum_nil, mul_one]
    simp

/-- Representation of `PaperLib.MultiLogarithm.multiLogCoeff` for nonempty weight lists `k ≠ []`
as a sum over strictly monotone tuples `u : Fin k.length → Fin n` whose last entry satisfies
$u(r - 1) + 1 = n$. -/
theorem multiLogCoeff_eq_sum_strictMono {k : List ℤ} (hk : k ≠ []) (n : ℕ) :
    multiLogCoeff k n =
      ∑ u : {u : Fin k.length → Fin n //
          StrictMono u ∧ ∀ i : Fin k.length, (i : ℕ) + 1 = k.length → (u i : ℕ) + 1 = n},
        ∏ i : Fin k.length, (((u.val i : ℕ) + 1 : ℚ) ^ k[i])⁻¹ := by
  rcases list_eq_nil_or_append_singleton k with rfl | ⟨k', a, rfl⟩
  · exact absurd rfl hk
  cases n with
  | zero =>
    rw [multiLogCoeff_concat_zero]
    have hempty :
        IsEmpty {u : Fin (k' ++ [a]).length → Fin 0 //
          StrictMono u ∧
            ∀ i : Fin (k' ++ [a]).length,
              (i : ℕ) + 1 = (k' ++ [a]).length → (u i : ℕ) + 1 = 0} :=
      ⟨fun u ↦ Fin.elim0 (u.val ⟨0, by simp⟩)⟩
    simp
  | succ m =>
    rw [multiLogCoeff_concat_succ, multiHarmonicSum_eq_sum_strictMono, Finset.mul_sum]
    have hlen : (k' ++ [a]).length = k'.length + 1 := by simp
    let toFn (v : {v : Fin k'.length → Fin m // StrictMono v}) :
        Fin (k' ++ [a]).length → Fin (m + 1) :=
      fun i ↦ if h : (i : ℕ) < k'.length then
        ⟨(v.val ⟨i, h⟩ : ℕ), Nat.lt_succ_of_lt (v.val ⟨i, h⟩).isLt⟩
      else ⟨m, Nat.lt_succ_self m⟩
    have hto_strict : ∀ v : {v : Fin k'.length → Fin m // StrictMono v},
        StrictMono (toFn v) := by
      intro v i j hij
      have hi_le : (i : ℕ) < k'.length + 1 := i.isLt.trans_eq hlen
      have hj_le : (j : ℕ) < k'.length + 1 := j.isLt.trans_eq hlen
      dsimp only [toFn]
      split_ifs with hi hj hj
      · exact Fin.mk_lt_mk.mpr (v.property (Fin.mk_lt_mk.mpr hij))
      · exact Fin.mk_lt_mk.mpr (v.val ⟨i, hi⟩).isLt
      · omega
      · omega
    have hto_last : ∀ v : {v : Fin k'.length → Fin m // StrictMono v},
        ∀ i : Fin (k' ++ [a]).length,
          (i : ℕ) + 1 = (k' ++ [a]).length → (toFn v i : ℕ) + 1 = m + 1 := by
      intro v i hi
      have hnot : ¬ (i : ℕ) < k'.length := by omega
      simp [toFn, hnot]
    let invFn
        (u : {u : Fin (k' ++ [a]).length → Fin (m + 1) //
          StrictMono u ∧
            ∀ i : Fin (k' ++ [a]).length,
              (i : ℕ) + 1 = (k' ++ [a]).length → (u i : ℕ) + 1 = m + 1}) :
        Fin k'.length → Fin m :=
      fun i ↦ ⟨(u.val ⟨i, by omega⟩ : ℕ), by
        have hlt : u.val ⟨i, by omega⟩ < u.val ⟨k'.length, by omega⟩ :=
          u.property.1 (Fin.mk_lt_mk.mpr i.isLt)
        have hlast := u.property.2 ⟨k'.length, by omega⟩ (by simp [hlen])
        omega⟩
    let heqv :
        {v : Fin k'.length → Fin m // StrictMono v} ≃
          {u : Fin (k' ++ [a]).length → Fin (m + 1) //
            StrictMono u ∧
              ∀ i : Fin (k' ++ [a]).length,
                (i : ℕ) + 1 = (k' ++ [a]).length → (u i : ℕ) + 1 = m + 1} :=
      { toFun := fun v ↦ ⟨toFn v, hto_strict v, hto_last v⟩
        invFun := fun u ↦ ⟨invFn u, fun i j hij ↦
          Fin.mk_lt_mk.mpr (u.property.1 (Fin.mk_lt_mk.mpr hij))⟩
        left_inv := fun v ↦ by
          ext i
          simp [invFn, toFn, i.isLt]
        right_inv := fun u ↦ by
          ext i
          have hi : (i : ℕ) < k'.length + 1 := i.isLt.trans_eq hlen
          dsimp only [toFn, invFn]
          split_ifs with hlt
          · rfl
          · have hlast := u.property.2 i (by omega)
            have hval : (u.val i : ℕ) = m := by omega
            exact hval.symm }
    refine Fintype.sum_equiv heqv _ _ fun v ↦ ?_
    let idxEqv : Fin (k'.length + 1) ≃ Fin (k' ++ [a]).length :=
      (Fin.castOrderIso hlen.symm).toEquiv
    refine Eq.trans ?_ (Fintype.prod_equiv idxEqv
      (fun i ↦ (((toFn v (idxEqv i) : ℕ) + 1 : ℚ) ^ (k' ++ [a])[idxEqv i])⁻¹)
      (fun i ↦ ((((heqv v).val i : ℕ) + 1 : ℚ) ^ (k' ++ [a])[i])⁻¹)
      fun _ ↦ rfl)
    rw [Fin.prod_univ_castSucc, mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi : (i : ℕ) < k'.length := i.isLt
      simp [idxEqv, toFn, hi, List.getElem_append_left hi]
    · simp [idxEqv, toFn]

/-- Polynomial growth bound $|c_{\mathbf{k}}(n)| \le (n + 1)^{|\mathbf{k}| + \sum_i |k_i|}$ for
every integer weight list $\mathbf{k}$ and every $n \in \mathbb{N}$. -/
theorem abs_multiLogCoeff_le (k : List ℤ) (n : ℕ) :
    |multiLogCoeff k n| ≤ (n + 1 : ℚ) ^ (k.length + (k.map Int.natAbs).sum) := by
  rcases list_eq_nil_or_append_singleton k with rfl | ⟨k', a, rfl⟩
  · cases n with
    | zero => simp
    | succ m => simp
  · cases n with
    | zero => simp
    | succ m =>
      rw [multiLogCoeff_concat_succ, abs_mul]
      have h1 : |((m + 1 : ℚ) ^ a)⁻¹| ≤ (m + 1 : ℚ) ^ a.natAbs := by
        simpa [Nat.cast_add, Nat.cast_one] using
          abs_inv_natCast_zpow_le (Nat.succ_pos m) le_rfl a
      have h2 := abs_multiHarmonicSum_le m k'
      have hmul := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      rw [← pow_add] at hmul
      have hpow1 : (m + 1 : ℚ) ^ (a.natAbs + (k'.length + (k'.map Int.natAbs).sum)) ≤
          (m + 1 : ℚ) ^ ((k' ++ [a]).length + ((k' ++ [a]).map Int.natAbs).sum) := by
        refine pow_le_pow_right₀ (by linarith : (1 : ℚ) ≤ (m + 1 : ℚ)) ?_
        simp only [List.length_append, List.length_singleton, List.map_append, List.map_singleton,
          List.sum_append, List.sum_singleton]
        omega
      have hpow2 : (m + 1 : ℚ) ^ ((k' ++ [a]).length + ((k' ++ [a]).map Int.natAbs).sum) ≤
          ((m + 1 : ℕ) + 1 : ℚ) ^ ((k' ++ [a]).length + ((k' ++ [a]).map Int.natAbs).sum) := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        push_cast
        linarith
      exact hmul.trans (hpow1.trans hpow2)

end MultiLogCoeff

/-! ### Multi-Stirling numbers of the first kind -/

section MultiStirlingFirst

/-- The multi-Stirling number of the first kind $S_1^{(k_1, \dots, k_r)}(n, r)$ where
$r = |\mathbf{k}|$, defined as $n!\, c_{\mathbf{k}}(n)$. -/
@[expose] def multiStirlingFirst (k : List ℤ) (n : ℕ) : ℚ :=
  (n.factorial : ℚ) * multiLogCoeff k n

/-- Definitional unfolding of `PaperLib.MultiLogarithm.multiStirlingFirst`. -/
theorem multiStirlingFirst_def (k : List ℤ) (n : ℕ) :
    multiStirlingFirst k n = (n.factorial : ℚ) * multiLogCoeff k n :=
  rfl

/-- Empty-weight evaluation $S_1^{\varnothing}(n, 0) = \delta_{n, 0}$. -/
@[simp, grind =]
theorem multiStirlingFirst_nil (n : ℕ) : multiStirlingFirst [] n = if n = 0 then 1 else 0 := by
  cases n <;> simp [multiStirlingFirst_def]

/-- Constant-term vanishing $S_1^{(\mathbf{k}, a)}(0, r + 1) = 0$. -/
@[simp, grind =]
theorem multiStirlingFirst_concat_zero (k : List ℤ) (a : ℤ) :
    multiStirlingFirst (k ++ [a]) 0 = 0 := by
  simp [multiStirlingFirst_def]

/-- Vanishing $S_1^{(k_1, \dots, k_r)}(n, r) = 0$ whenever $n < r$. -/
@[grind =]
theorem multiStirlingFirst_eq_zero_of_lt {k : List ℤ} {n : ℕ} (h : n < k.length) :
    multiStirlingFirst k n = 0 := by
  rw [multiStirlingFirst_def, multiLogCoeff_eq_zero_of_lt h, mul_zero]

/-- Main-diagonal evaluation
$S_1^{(k_1, \dots, k_r)}(r, r) = \frac{r!}{1^{k_1} \cdots r^{k_r}}$. -/
theorem multiStirlingFirst_length (k : List ℤ) :
    multiStirlingFirst k k.length =
      (k.length.factorial : ℚ) / ∏ i : Fin k.length, ((i : ℕ) + 1 : ℚ) ^ k[i] := by
  rcases list_eq_nil_or_append_singleton k with rfl | ⟨k', a, rfl⟩
  · simp
  · rw [multiStirlingFirst_def, div_eq_mul_inv, ← Finset.prod_inv_distrib,
      ← multiHarmonicSum_length]
    congr 1
    conv_rhs => rw [List.length_append, List.length_singleton, multiHarmonicSum_concat]
    conv_lhs => rw [List.length_append, List.length_singleton, multiLogCoeff_concat_succ]
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k'.length), Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one]
    have hzero :
        ∑ m ∈ Finset.Icc 1 k'.length, ((m : ℚ) ^ a)⁻¹ * multiHarmonicSum (m - 1) k' = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmk⟩
      rw [multiHarmonicSum_of_lt_length (by omega), mul_zero]
    rw [hzero, zero_add]

/-- Depth-$1$ evaluation $S_1^{(a)}(n, 1) = n! / n^a$ for $n \ge 1$, with $S_1^{(a)}(0, 1) = 0$. -/
theorem multiStirlingFirst_singleton (a : ℤ) (n : ℕ) :
    multiStirlingFirst [a] n = if n = 0 then 0 else (n.factorial : ℚ) / (n : ℚ) ^ a := by
  cases n with
  | zero => simp [multiStirlingFirst_def]
  | succ m =>
    rw [multiStirlingFirst_def, multiLogCoeff_singleton]
    simp [div_eq_mul_inv]

/-- Successor depth-$1$ evaluation $S_1^{(a)}(m + 1, 1) = m!\, (m + 1)^{1 - a}$. -/
theorem multiStirlingFirst_singleton_succ (a : ℤ) (m : ℕ) :
    multiStirlingFirst [a] (m + 1) = (m.factorial : ℚ) * (m + 1 : ℚ) ^ (1 - a) := by
  rw [multiStirlingFirst_singleton]
  have hm : (m + 1 : ℚ) ≠ 0 := by positivity
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [div_eq_mul_inv, zpow_sub₀ hm, zpow_one, div_eq_mul_inv, mul_assoc]
  ring

/-- Successor formula
$S_1^{(\mathbf{k}, a)}(m + 1, r + 1) = \frac{(m + 1)!}{(m + 1)^a} H_m(\mathbf{k})$. -/
theorem multiStirlingFirst_concat_succ_eq_factorial_mul (k : List ℤ) (a : ℤ) (m : ℕ) :
    multiStirlingFirst (k ++ [a]) (m + 1) =
      ((m + 1).factorial : ℚ) / (m + 1 : ℚ) ^ a * multiHarmonicSum m k := by
  rw [multiStirlingFirst_def, multiLogCoeff_concat_succ, div_eq_mul_inv, mul_assoc]

/-- Triangular recurrence
$S_1^{(\mathbf{k}, a)}(m + 1, r + 1) =
  (m + 1)^{1 - a} \bigl(m^a S_1^{(\mathbf{k}, a)}(m, r + 1) + S_1^{\mathbf{k}}(m, r)\bigr)$
generalizing the recurrence of unsigned Stirling numbers of the first kind. -/
theorem multiStirlingFirst_concat_succ (k : List ℤ) (a : ℤ) (m : ℕ) :
    multiStirlingFirst (k ++ [a]) (m + 1) =
      (m + 1 : ℚ) ^ (1 - a) *
        ((m : ℚ) ^ a * multiStirlingFirst (k ++ [a]) m + multiStirlingFirst k m) := by
  cases m with
  | zero =>
    rw [multiStirlingFirst_concat_succ_eq_factorial_mul, multiStirlingFirst_concat_zero,
      multiStirlingFirst_def]
    have h0 := (sum_range_succ_multiLogCoeff 0 k).symm
    rw [Finset.sum_range_one] at h0
    simp [h0]
  | succ p =>
    rw [multiStirlingFirst_concat_succ_eq_factorial_mul,
      multiStirlingFirst_concat_succ_eq_factorial_mul, multiStirlingFirst_def]
    have hsum : multiHarmonicSum (p + 1) k = multiHarmonicSum p k + multiLogCoeff k (p + 1) := by
      rw [← sum_range_succ_multiLogCoeff (p + 1) k, Finset.sum_range_succ,
        sum_range_succ_multiLogCoeff]
    have hp1_pow : (p + 1 : ℚ) ^ a ≠ 0 := zpow_ne_zero a (by positivity)
    have hp2_pow : ((p : ℚ) + 1 + 1) ^ a ≠ 0 := zpow_ne_zero a (by positivity)
    rw [hsum, Nat.factorial_succ (p + 1)]
    push_cast
    rw [zpow_sub₀ (by positivity : ((p : ℚ) + 1 + 1) ≠ 0), zpow_one]
    field_simp [hp1_pow, hp2_pow]

end MultiStirlingFirst

end PaperLib.MultiLogarithm

/-! ### Formal multiple logarithm power series and Stirling specialization -/

namespace PaperLib.PowerSeries

open _root_.PowerSeries

section MultiLog

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Formal integer-weighted multiple logarithm generating series
$\mathrm{Li}_{k_1, \dots, k_r, R}(X) =
  \sum_{n=0}^{\infty} c_{\mathbf{k}}(n)\, X^n \in R\llbracket X \rrbracket$
over a commutative $\mathbb{Q}$-algebra $R$. -/
@[expose] def multiLog (k : List ℤ) : R⟦X⟧ :=
  mk fun n ↦ algebraMap ℚ R (MultiLogarithm.multiLogCoeff k n)

variable {R}

/-- Definitional unfolding of `PaperLib.PowerSeries.multiLog`. -/
theorem multiLog_def (k : List ℤ) :
    multiLog R k = mk fun n ↦ algebraMap ℚ R (MultiLogarithm.multiLogCoeff k n) :=
  rfl

/-- Coefficient of $X^n$ in `PaperLib.PowerSeries.multiLog R k`. -/
@[simp, grind =]
theorem coeff_multiLog (k : List ℤ) (n : ℕ) :
    coeff n (multiLog R k) = algebraMap ℚ R (MultiLogarithm.multiLogCoeff k n) :=
  coeff_mk _ _

/-- Factorial-normalized coefficient formula
$[X^n]\, \mathrm{Li}_{\mathbf{k}, R}(X) = \frac{S_1^{\mathbf{k}}(n, r)}{n!}$. -/
theorem coeff_multiLog_eq_multiStirlingFirst (k : List ℤ) (n : ℕ) :
    coeff n (multiLog R k) =
      algebraMap ℚ R (MultiLogarithm.multiStirlingFirst k n / (n.factorial : ℚ)) := by
  rw [coeff_multiLog, MultiLogarithm.multiStirlingFirst_def,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Constant term of `PaperLib.PowerSeries.multiLog R k`. -/
@[simp]
theorem constantCoeff_multiLog (k : List ℤ) :
    constantCoeff (multiLog R k) = if k = [] then 1 else 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_multiLog]
  rcases list_eq_nil_or_append_singleton k with rfl | ⟨k', a, rfl⟩
  · simp
  · simp

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`PaperLib.PowerSeries.multiLog`. -/
@[simp]
theorem map_multiLog {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (k : List ℤ) :
    map f (multiLog R k) = multiLog S k := by
  ext n
  simp [RingHom.map_rat_algebraMap]

/-- Base identity `PaperLib.PowerSeries.multiLog R [] = 1`. -/
@[simp]
theorem multiLog_nil : multiLog R [] = 1 := by
  ext n
  cases n <;> simp

/-- Differential recurrence
$X\, \frac{\mathrm{d}}{\mathrm{d}X} \mathrm{Li}_{(\mathbf{k}, a), R}(X) =
  \mathrm{Li}_{(\mathbf{k}, a - 1), R}(X)$
for formal integer-weighted multiple logarithms. -/
theorem X_mul_derivative_multiLog_concat (k : List ℤ) (a : ℤ) :
    X * d⁄dX (multiLog R (k ++ [a])) = multiLog R (k ++ [a - 1]) := by
  ext n
  cases n with
  | zero => simp
  | succ m =>
    rw [coeff_succ_X_mul, coeff_derivative, coeff_multiLog, coeff_multiLog,
      MultiLogarithm.multiLogCoeff_concat_succ, MultiLogarithm.multiLogCoeff_concat_succ]
    have hm_cast : ((m : R) + 1) = algebraMap ℚ R ((m : ℚ) + 1) := by simp
    rw [hm_cast, ← map_mul]
    congr 1
    have hm0 : (m + 1 : ℚ) ≠ 0 := by positivity
    rw [zpow_sub₀ hm0, zpow_one]
    field_simp [zpow_ne_zero a hm0]

/-- Unit-tail differential recurrence
$(1 - X)\, \frac{\mathrm{d}}{\mathrm{d}X} \mathrm{Li}_{(\mathbf{k}, 1), R}(X) =
  \mathrm{Li}_{\mathbf{k}, R}(X)$. -/
theorem one_sub_X_mul_derivative_multiLog_concat_one (k : List ℤ) :
    (1 - X) * d⁄dX (multiLog R (k ++ [1])) = multiLog R k := by
  ext n
  rw [sub_mul, one_mul, map_sub]
  cases n with
  | zero =>
    rw [coeff_zero_X_mul, sub_zero, coeff_derivative, coeff_multiLog, coeff_multiLog,
      MultiLogarithm.multiLogCoeff_concat_succ]
    have h1 : (((0 : ℕ) : R) + 1) = algebraMap ℚ R 1 := by simp
    rw [h1, ← map_mul]
    congr 1
    have hsum := (MultiLogarithm.sum_range_succ_multiLogCoeff 0 k).symm
    rw [Finset.sum_range_one] at hsum
    simpa using hsum
  | succ m =>
    rw [coeff_succ_X_mul, coeff_derivative, coeff_derivative, coeff_multiLog, coeff_multiLog,
      coeff_multiLog, MultiLogarithm.multiLogCoeff_concat_succ,
      MultiLogarithm.multiLogCoeff_concat_succ]
    have hm1 : ((m : R) + 1) = algebraMap ℚ R ((m : ℚ) + 1) := by simp
    have hm2 : (((m + 1 : ℕ) : R) + 1) = algebraMap ℚ R ((m + 1 : ℚ) + 1) := by simp
    rw [hm1, hm2, ← map_mul, ← map_mul, ← map_sub]
    congr 1
    have h1 : (m + 1 : ℚ) ≠ 0 := by positivity
    have h2 : (m + 1 + 1 : ℚ) ≠ 0 := by positivity
    rw [Nat.cast_add, Nat.cast_one, zpow_one, zpow_one, mul_assoc,
      mul_comm (MultiLogarithm.multiHarmonicSum (m + 1) k) _, ← mul_assoc,
      inv_mul_cancel₀ h2, one_mul, mul_assoc,
      mul_comm (MultiLogarithm.multiHarmonicSum m k) _, ← mul_assoc,
      inv_mul_cancel₀ h1, one_mul, ← MultiLogarithm.sum_range_succ_multiLogCoeff (m + 1) k,
      ← MultiLogarithm.sum_range_succ_multiLogCoeff m k, Finset.sum_range_succ, add_sub_cancel_left]

private lemma derivative_neg_rescale_log :
    d⁄dX (-rescale (-1 : R) (log R)) = (mk 1 : R⟦X⟧) := by
  ext n
  rw [coeff_derivative, map_neg, coeff_rescale, coeff_log, coeff_mk, Pi.one_apply]
  have hn_cast : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by simp
  have hm1_cast : (-1 : R) ^ (n + 1) = algebraMap ℚ R ((-1 : ℚ) ^ (n + 1)) := by simp
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  rw [hn_cast, hm1_cast, ← map_mul, ← map_neg, ← map_mul, ← map_one (algebraMap ℚ R)]
  congr 1
  have hn0 : (n + 1 : ℚ) ≠ 0 := by positivity
  have hpow : (-1 : ℚ) ^ (n + 1) * (-1 : ℚ) ^ (n + 1 + 1) = -1 := by
    rw [← pow_add]
    have hodd : (-1 : ℚ) ^ (2 * n + 3) = -1 := by
      rw [show 2 * n + 3 = 2 * (n + 1) + 1 by omega, pow_add, pow_mul]
      norm_num
    simpa [show n + 1 + (n + 1 + 1) = 2 * n + 3 by omega] using hodd
  field_simp [hn0]
  rw [hpow]
  push_cast
  ring

private lemma one_sub_X_mul_derivative_neg_rescale_log :
    (1 - X) * d⁄dX (-rescale (-1 : R) (log R)) = 1 := by
  rw [derivative_neg_rescale_log, mul_comm, mk_one_mul_one_sub_eq_one]

omit [Algebra ℚ R] in
private lemma rescale_smul (a : R) (c : R) (f : R⟦X⟧) :
    rescale a (c • f) = c • rescale a f := by
  ext n
  simp [coeff_rescale, mul_left_comm]

/-- Factorial-cleared logarithmic-power identity
$(-\log(1 - X))^r = r!\, \mathrm{Li}_{\{1\}^r, R}(X)$ over any commutative $\mathbb{Q}$-algebra
$R$. -/
theorem neg_rescale_log_pow_eq_factorial_smul_multiLog (r : ℕ) :
    (-rescale (-1 : R) (log R)) ^ r = (r.factorial : R) • multiLog R (List.replicate r 1) := by
  have : HasUniqueDiv R := .of_module_rat R
  let L : R⟦X⟧ := -rescale (-1 : R) (log R)
  induction r with
  | zero => simp
  | succ r ih =>
    have hmul : (1 - X) * d⁄dX (L ^ (r + 1)) =
        (1 - X) * d⁄dX (((r + 1).factorial : R) • multiLog R (List.replicate (r + 1) 1)) := by
      have hL1 : (1 - X) * d⁄dX L = 1 := one_sub_X_mul_derivative_neg_rescale_log
      rw [derivative_pow, Nat.add_sub_cancel, ih, Derivation.map_smul, smul_eq_C_mul,
        smul_eq_C_mul, ← map_natCast (C (R := R)), List.replicate_succ']
      calc
        (1 - X) * (C ((r + 1 : ℕ) : R) *
            (C (r.factorial : R) * multiLog R (List.replicate r 1)) * d⁄dX L)
            = C ((r + 1 : ℕ) : R) * C (r.factorial : R) * multiLog R (List.replicate r 1) *
                ((1 - X) * d⁄dX L) := by ring
        _ = C ((r + 1).factorial : R) * multiLog R (List.replicate r 1) := by
              rw [hL1, mul_one, Nat.factorial_succ, Nat.cast_mul, map_mul]
        _ = (1 - X) * (C ((r + 1).factorial : R) *
              d⁄dX (multiLog R (List.replicate r 1 ++ [1]))) := by
              rw [mul_left_comm, one_sub_X_mul_derivative_multiLog_concat_one]
    have hderiv : d⁄dX (L ^ (r + 1)) =
        d⁄dX (((r + 1).factorial : R) • multiLog R (List.replicate (r + 1) 1)) := by
      calc
        d⁄dX (L ^ (r + 1)) = d⁄dX L * ((1 - X) * d⁄dX (L ^ (r + 1))) := by
              rw [← mul_assoc, mul_comm (d⁄dX L), one_sub_X_mul_derivative_neg_rescale_log, one_mul]
        _ = d⁄dX L * ((1 - X) *
              d⁄dX (((r + 1).factorial : R) • multiLog R (List.replicate (r + 1) 1))) := by
              rw [hmul]
        _ = d⁄dX (((r + 1).factorial : R) • multiLog R (List.replicate (r + 1) 1)) := by
              rw [← mul_assoc, mul_comm (d⁄dX L), one_sub_X_mul_derivative_neg_rescale_log, one_mul]
    refine derivative.ext hderiv ?_
    have hL0 : constantCoeff (L ^ (r + 1)) = 0 := by
      have hL1 : constantCoeff L = 0 := by
        dsimp only [L]
        rw [map_neg, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
          coeff_zero_eq_constantCoeff_apply, constantCoeff_log, neg_zero]
      rw [map_pow, hL1, zero_pow (Nat.succ_ne_zero r)]
    rw [hL0]
    simp [List.replicate_succ']

/-- Divided logarithmic-power identity
$\mathrm{Li}_{\{1\}^r, R}(X) = \frac{1}{r!} (-\log(1 - X))^r$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem multiLog_replicate_one (r : ℕ) :
    multiLog R (List.replicate r 1) =
      algebraMap ℚ R (1 / (r.factorial : ℚ)) • (-rescale (-1 : R) (log R)) ^ r := by
  rw [neg_rescale_log_pow_eq_factorial_smul_multiLog, smul_smul,
    ← map_natCast (algebraMap ℚ R), ← map_mul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)), map_one, one_smul]

/-- Specialization relating `PaperLib.PowerSeries.multiLog` at $\{1\}^r$ to the rescaled Stirling
generating series `PowerSeries.stirlingFirstPow`:
$\mathrm{Li}_{\{1\}^r, R}(X) = (-1)^r S_{1, R}(r)|_{X \mapsto -X}$. -/
theorem multiLog_replicate_one_eq_stirlingFirstPow (r : ℕ) :
    multiLog R (List.replicate r 1) =
      (-1 : R) ^ r • rescale (-1 : R) (stirlingFirstPow R r) := by
  rw [stirlingFirstPow_eq_inv_factorial_smul_log_pow, rescale_smul, map_pow, smul_comm,
    ← smul_pow, neg_one_smul, ← multiLog_replicate_one]

end MultiLog

end PaperLib.PowerSeries

namespace PaperLib.MultiLogarithm

/-- Signed Stirling specialization $S_1^{(1, \dots, 1)}(n, r) = (-1)^{n - r} s(n, r)$ for all
$r, n \in \mathbb{N}$. -/
theorem multiStirlingFirst_replicate_one_eq_signed (r n : ℕ) :
    multiStirlingFirst (List.replicate r 1) n =
      (((-1 : ℤ) ^ (n - r) * Nat.signedStirlingFirst n r : ℤ) : ℚ) := by
  have hcoeff := congrArg (_root_.PowerSeries.coeff n)
    (PaperLib.PowerSeries.multiLog_replicate_one_eq_stirlingFirstPow (R := ℚ) r)
  simp only [PaperLib.PowerSeries.coeff_multiLog_eq_multiStirlingFirst, Algebra.algebraMap_self,
    RingHom.id_apply, _root_.PowerSeries.coeff_smul, _root_.PowerSeries.coeff_rescale,
    _root_.PowerSeries.coeff_stirlingFirstPow, smul_eq_mul] at hcoeff
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hmul : multiStirlingFirst (List.replicate r 1) n =
      (-1 : ℚ) ^ r * (-1 : ℚ) ^ n * (Nat.signedStirlingFirst n r : ℚ) := by
    have h := congrArg (· * (n.factorial : ℚ)) hcoeff
    field_simp [hn] at h ⊢
    linarith
  rw [hmul]
  rcases lt_or_ge n r with hnr | hrn
  · simp [Nat.signedStirlingFirst_eq_zero_of_lt hnr]
  · have hpow : (-1 : ℚ) ^ r * (-1 : ℚ) ^ n = (-1 : ℚ) ^ (n - r) := by
      have hsq : (-1 : ℚ) ^ (2 * r) = 1 := by
        rw [pow_mul]
        norm_num
      calc
        (-1 : ℚ) ^ r * (-1 : ℚ) ^ n = (-1 : ℚ) ^ (n + r) := by rw [← pow_add, add_comm]
        _ = (-1 : ℚ) ^ ((n - r) + 2 * r) := by congr 1; omega
        _ = (-1 : ℚ) ^ (n - r) * (-1 : ℚ) ^ (2 * r) := by rw [pow_add]
        _ = (-1 : ℚ) ^ (n - r) := by rw [hsq, mul_one]
    rw [hpow]
    push_cast
    rfl

/-- Unsigned Stirling specialization $S_1^{(1, \dots, 1)}(n, r) = \genfrac{[}{]}{0pt}{}{n}{r}$ for
all $r, n \in \mathbb{N}$. -/
theorem multiStirlingFirst_replicate_one (r n : ℕ) :
    multiStirlingFirst (List.replicate r 1) n = (Nat.stirlingFirst n r : ℚ) := by
  rw [multiStirlingFirst_replicate_one_eq_signed, Nat.signedStirlingFirst_def]
  push_cast
  have hsq : (-1 : ℚ) ^ (n - r) * (-1 : ℚ) ^ (n - r) = 1 := by
    rw [← mul_pow]
    norm_num
  rw [← mul_assoc, hsq, one_mul]

/-! ### Concrete non-vacuity and separation witnesses -/

section Witnesses

/-- Concrete evaluation $S_1^{(1, 2)}(3, 2) = 1$. -/
theorem multiStirlingFirst_one_two_three : multiStirlingFirst [1, 2] 3 = 1 := by
  rw [show ([1, 2] : List ℤ) = [1] ++ [2] from rfl,
    multiStirlingFirst_concat_succ_eq_factorial_mul, multiHarmonicSum_singleton]
  simp [Finset.sum_Icc_succ_top]
  norm_num

/-- Concrete negative-weight evaluation $S_1^{(-1, 2)}(2, 2) = 1 / 2$. -/
theorem multiStirlingFirst_neg_one_two_two : multiStirlingFirst [(-1 : ℤ), 2] 2 = 1 / 2 := by
  rw [show ([(-1 : ℤ), 2] : List ℤ) = [-1] ++ [2] from rfl,
    multiStirlingFirst_concat_succ_eq_factorial_mul, multiHarmonicSum_singleton]
  simp
  norm_num

end Witnesses

end PaperLib.MultiLogarithm

namespace PaperLib.PowerSeries

open _root_.PowerSeries

/-- Weight-separation witness:
$\mathrm{Li}_{(1, 2), \mathbb{Q}}(X) \ne \mathrm{Li}_{(1, 1), \mathbb{Q}}(X)$,
distinguished at degree $3$. -/
theorem multiLog_one_two_ne_one_one : multiLog ℚ [1, 2] ≠ multiLog ℚ [1, 1] := by
  intro h
  have hc := congrArg (coeff 3) h
  simp only [coeff_multiLog_eq_multiStirlingFirst, Algebra.algebraMap_self, RingHom.id_apply,
    MultiLogarithm.multiStirlingFirst_one_two_three] at hc
  have h11 : MultiLogarithm.multiStirlingFirst [1, 1] 3 = 3 := by
    rw [show ([1, 1] : List ℤ) = List.replicate 2 1 from rfl,
      MultiLogarithm.multiStirlingFirst_replicate_one]
    simp [Nat.stirlingFirst]
  rw [h11] at hc
  norm_num at hc

/- Combined non-vacuity check on `ℚ⟦X⟧`: exhibits nontriviality, distinct multiple-logarithm
generating series, and concrete multi-Stirling evaluations with positive and negative weights. -/
example :
    Nontrivial ℚ⟦X⟧ ∧
      multiLog ℚ [1, 2] ≠ multiLog ℚ [1, 1] ∧
      MultiLogarithm.multiStirlingFirst [1, 2] 3 = 1 ∧
      MultiLogarithm.multiStirlingFirst [(-1 : ℤ), 2] 2 = 1 / 2 :=
  ⟨inferInstance, multiLog_one_two_ne_one_one, MultiLogarithm.multiStirlingFirst_one_two_three,
    MultiLogarithm.multiStirlingFirst_neg_one_two_two⟩

end PaperLib.PowerSeries
