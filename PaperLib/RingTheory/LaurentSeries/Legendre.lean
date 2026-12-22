module

public import PaperLib.RingTheory.LaurentSeries.ContinuedFractionAlg
public import Mathlib.Data.ENat.Basic

import Mathlib.RingTheory.Coprime.Basic

/-!
# Finite Continued Fractions and Legendre's Theorem in $K((z^{-1}))$

This module extends `PaperLib.RingTheory.LaurentSeries.ContinuedFraction` and
`PaperLib.RingTheory.LaurentSeries.ContinuedFractionAlg` to general (possibly rational) formal
Laurent series $\alpha \in K((z^{-1}))$ over an arbitrary field $K$:

1. **Valid partial-quotient indices and continued-fraction length**: `IsCfIndex α n` and
   `cfLength α : ℕ∞`, characterizing when the $n$-th partial quotient $a_n(\alpha)$ is defined,
   downward closure, degree lower bound $\deg a_n(\alpha) \ge 1$ at valid positive indices,
   finitedimensional termination $\alpha = \mathrm{cfConv}\,(a(\alpha))\,L$ when
   `cfLength α = L`, and irrationality characterization
   `cfLength α = ⊤ ↔ α ∉ Set.range ratFuncAtInf`.
2. **Remainder decomposition and convergent error identity**: exact Möbius remainder formula
   linking $\alpha$ to `cfConv (cfPartialQuot α) n` and `cfRem α n`, yielding
   $|\alpha - p_n/q_n|_2 = (|q_n|_2 \, |q_{n+1}|_2)^{-1}$ whenever `IsCfIndex α (n + 1)`.
3. **Legendre's theorem and best rational approximations**: for any $p, q \in K[z]$ with $q \ne 0$,
   $|\alpha - p/q|_2 < |q|_2^{-2}$ implies $p/q = p_n(\alpha)/q_n(\alpha)$ for some valid index
   `IsCfIndex α n`; conversely, prefix agreement with a regular sequence `b` is characterized by
   $|\alpha - \mathrm{cfConv}\,b\,n|_2 < |q_n(b)|_2^{-2}$.

## Main declarations

- `LaurentSeries.IsCfIndex`, `LaurentSeries.isCfIndex_zero`, `LaurentSeries.isCfIndex_succ_iff`,
  `LaurentSeries.IsCfIndex.anti`, `LaurentSeries.one_le_natDegree_cfPartialQuot`,
  `LaurentSeries.natDegree_cfDen_succ_of_isCfIndex`, `LaurentSeries.cfDen_ne_zero_of_isCfIndex`
- `LaurentSeries.cfLength`, `LaurentSeries.isCfIndex_iff_coe_le_cfLength`,
  `LaurentSeries.cfConv_cfPartialQuot_of_cfRem_eq_zero`,
  `LaurentSeries.cfLength_eq_top_iff`, `LaurentSeries.cfLimit_cfPartialQuot_of_cfLength_eq_top`
- `LaurentSeries.infAbs_sub_cfConv_cfPartialQuot`,
  `LaurentSeries.infFracAbs_mul_ge_of_natDegree_lt`,
  `LaurentSeries.legendre_cfConv_of_infAbs_sub_lt`,
  `LaurentSeries.isCfIndex_and_cfPartialQuot_eq_iff`

## References

* Dmitry Gayfulin, Erez Nesharim, *Sums of Laurent series with bounded partial quotients*,
  arXiv:2511.11832 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open HahnSeries
open scoped LaurentSeries Polynomial

namespace LaurentSeries

section ValidIndices

variable {K : Type*} [Field K]

/-- Predicate asserting that `n : ℕ` is a valid partial-quotient index in the regular continued
fraction expansion of `α : LaurentSeries K`: `n = 0` is always valid, and `n + 1` is valid if and
only if the `n`-th remainder `cfRem α n` is nonzero. -/
def IsCfIndex (α : LaurentSeries K) : ℕ → Prop
  | 0 => True
  | n + 1 => cfRem α n ≠ 0

/-- Index `0` is always a valid partial-quotient index. -/
@[simp]
theorem isCfIndex_zero (α : LaurentSeries K) : IsCfIndex α 0 := trivial

/-- Index `n + 1` is valid if and only if the `n`-th remainder `cfRem α n` is nonzero. -/
@[simp, grind =]
theorem isCfIndex_succ_iff (α : LaurentSeries K) (n : ℕ) :
    IsCfIndex α (n + 1) ↔ cfRem α n ≠ 0 := Iff.rfl

/-- Valid partial-quotient indices are downward closed: if `n + 1` is valid, then `n` is valid. -/
theorem IsCfIndex.pred {α : LaurentSeries K} {n : ℕ} (h : IsCfIndex α (n + 1)) :
    IsCfIndex α n := by
  cases n with
  | zero => exact trivial
  | succ m =>
    rw [isCfIndex_succ_iff] at h ⊢
    intro h0
    apply h
    rw [cfRem_succ, h0, inv_zero, map_zero]

/-- Valid partial-quotient indices are antitone: if `m ≤ n` and `IsCfIndex α n`, then
`IsCfIndex α m`. -/
theorem IsCfIndex.anti {α : LaurentSeries K} {m n : ℕ} (hmn : m ≤ n) (hn : IsCfIndex α n) :
    IsCfIndex α m := by
  induction n, hmn using Nat.le_induction with
  | base => exact hn
  | succ k _ ih => exact ih hn.pred

/-- At every valid positive index `n ≥ 1`, the partial quotient `cfPartialQuot α n` has degree
at least `1`. -/
theorem one_le_natDegree_cfPartialQuot {α : LaurentSeries K} {n : ℕ} (hn1 : 1 ≤ n)
    (hn : IsCfIndex α n) : 1 ≤ (cfPartialQuot α n).natDegree := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  rw [isCfIndex_succ_iff] at hn
  rw [cfPartialQuot_succ]
  have hord : 0 < (cfRem α m).order := by
    cases m with
    | zero => rw [cfRem_zero] at hn ⊢; exact order_tailCutoffProj_pos hn
    | succ k => rw [cfRem_succ] at hn ⊢; exact order_tailCutoffProj_pos hn
  exact (order_polyPartAtInf_inv hn hord).2.1

private theorem cfDen_ne_zero_and_lt_succ_of_isCfIndex {α : LaurentSeries K} {n : ℕ}
    (hn : IsCfIndex α n) :
    cfDen (cfPartialQuot α) n ≠ 0 ∧
      (IsCfIndex α (n + 1) →
        (cfDen (cfPartialQuot α) n).natDegree < (cfDen (cfPartialQuot α) (n + 1)).natDegree ∧
          (cfDen (cfPartialQuot α) (n + 1)).natDegree =
            (cfDen (cfPartialQuot α) n).natDegree + (cfPartialQuot α (n + 1)).natDegree) := by
  induction n with
  | zero =>
    refine ⟨by simp, fun hn1 ↦ ?_⟩
    have ha1 := one_le_natDegree_cfPartialQuot (by omega : 1 ≤ 1) hn1
    simp only [cfDen_zero, cfDen_one, Polynomial.natDegree_one, zero_add]
    exact ⟨by omega, trivial⟩
  | succ m ih =>
    obtain ⟨hqm_ne, hprev⟩ := ih hn.pred
    obtain ⟨hlt_prev, _⟩ := hprev hn
    have hm1 : 1 ≤ (cfPartialQuot α (m + 1)).natDegree :=
      one_le_natDegree_cfPartialQuot (by omega) hn
    have ha1_ne : cfPartialQuot α (m + 1) ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.natDegree_zero] at hm1; omega
    have hqm1_ne : cfDen (cfPartialQuot α) (m + 1) ≠ 0 := by
      intro h0
      have hdeg0 := congrArg Polynomial.natDegree h0
      rw [Polynomial.natDegree_zero] at hdeg0
      omega
    refine ⟨hqm1_ne, fun hn2 ↦ ?_⟩
    have hm2 : 1 ≤ (cfPartialQuot α (m + 2)).natDegree :=
      one_le_natDegree_cfPartialQuot (by omega) hn2
    have ha2_ne : cfPartialQuot α (m + 2) ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.natDegree_zero] at hm2; omega
    have hmul_deg := Polynomial.natDegree_mul ha2_ne hqm1_ne
    have hlt : (cfDen (cfPartialQuot α) m).natDegree <
        (cfPartialQuot α (m + 2) * cfDen (cfPartialQuot α) (m + 1)).natDegree := by
      omega
    have heq : (cfDen (cfPartialQuot α) (m + 2)).natDegree =
        (cfDen (cfPartialQuot α) (m + 1)).natDegree + (cfPartialQuot α (m + 2)).natDegree := by
      rw [cfDen_add_two, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hmul_deg, add_comm]
    have hden2 : (cfDen (cfPartialQuot α) (m + 1 + 1)).natDegree =
        (cfDen (cfPartialQuot α) (m + 2)).natDegree := rfl
    exact ⟨by omega, heq⟩

/-- At every valid index `n`, the `n`-th convergent denominator `cfDen (cfPartialQuot α) n` is
nonzero. -/
theorem cfDen_ne_zero_of_isCfIndex {α : LaurentSeries K} {n : ℕ} (hn : IsCfIndex α n) :
    cfDen (cfPartialQuot α) n ≠ 0 :=
  (cfDen_ne_zero_and_lt_succ_of_isCfIndex hn).1

/-- At every valid index `n + 1`, the convergent denominator degree satisfies
`deg q_{n+1} = deg q_n + deg a_{n+1}(α)`. -/
theorem natDegree_cfDen_succ_of_isCfIndex {α : LaurentSeries K} {n : ℕ}
    (hn : IsCfIndex α (n + 1)) :
    (cfDen (cfPartialQuot α) (n + 1)).natDegree =
      (cfDen (cfPartialQuot α) n).natDegree + (cfPartialQuot α (n + 1)).natDegree :=
  ((cfDen_ne_zero_and_lt_succ_of_isCfIndex hn.pred).2 hn).2

/-- Linear lower bound `n ≤ deg q_n` at any valid index `IsCfIndex α n`. -/
theorem natDegree_cfDen_ge_of_isCfIndex {α : LaurentSeries K} {n : ℕ} (hn : IsCfIndex α n) :
    n ≤ (cfDen (cfPartialQuot α) n).natDegree := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [natDegree_cfDen_succ_of_isCfIndex hn]
    have := one_le_natDegree_cfPartialQuot (by omega : 1 ≤ m + 1) hn
    have := ih hn.pred
    omega

/-- The length `cfLength α : ℕ∞` of the continued fraction expansion of `α : LaurentSeries K`:
the least `n : ℕ` with `cfRem α n = 0` when one exists, and `⊤` otherwise. -/
noncomputable def cfLength (α : LaurentSeries K) : ℕ∞ := by
  classical exact if h : ∃ n : ℕ, cfRem α n = 0 then (Nat.find h : ℕ∞) else ⊤

/-- When some remainder `cfRem α n` vanishes, `cfLength α` equals the least such index. -/
theorem cfLength_eq_coe_find {α : LaurentSeries K} (h : ∃ n : ℕ, cfRem α n = 0) :
    cfLength α = (@Nat.find (fun n ↦ cfRem α n = 0) (Classical.decPred _) h : ℕ∞) := by
  classical
  change (if h' : ∃ n : ℕ, cfRem α n = 0 then (Nat.find h' : ℕ∞) else ⊤) = _
  exact dite_eq_left h

/-- When no remainder vanishes, `cfLength α = ⊤`. -/
theorem cfLength_eq_top_of_forall_ne_zero {α : LaurentSeries K}
    (h : ∀ n : ℕ, cfRem α n ≠ 0) : cfLength α = ⊤ := by
  classical
  change (if h' : ∃ n : ℕ, cfRem α n = 0 then (Nat.find h' : ℕ∞) else ⊤) = ⊤
  exact dite_eq_right (not_exists.mpr h)

/-- Index `n : ℕ` is a valid partial-quotient index if and only if `(n : ℕ∞) ≤ cfLength α`. -/
theorem isCfIndex_iff_coe_le_cfLength (α : LaurentSeries K) (n : ℕ) :
    IsCfIndex α n ↔ (n : ℕ∞) ≤ cfLength α := by
  by_cases hex : ∃ k : ℕ, cfRem α k = 0
  · rw [cfLength_eq_coe_find hex, Nat.cast_le]
    cases n with
    | zero => simp
    | succ m =>
      rw [isCfIndex_succ_iff]
      constructor
      · intro hm
        have hm_idx : IsCfIndex α (m + 1) := hm
        by_contra hlt
        push Not at hlt
        have hfind : cfRem α (@Nat.find (fun k ↦ cfRem α k = 0) (Classical.decPred _) hex) = 0 :=
          @Nat.find_spec (fun k ↦ cfRem α k = 0) (Classical.decPred _) hex
        set k0 := @Nat.find (fun k ↦ cfRem α k = 0) (Classical.decPred _) hex
        by_cases h0 : k0 = m
        · exact hm (h0 ▸ hfind)
        · have hm' : IsCfIndex α (k0 + 1) := hm_idx.anti (by omega)
          exact hm' hfind
      · intro hle h0
        have := @Nat.find_min' (fun k ↦ cfRem α k = 0) (Classical.decPred _) hex m h0
        omega
  · push Not at hex
    rw [cfLength_eq_top_of_forall_ne_zero hex]
    simp only [le_top, iff_true]
    cases n with
    | zero => trivial
    | succ m => exact hex m

/-- If `cfLength α = ⊤`, then `cfLimit (cfPartialQuot α) = α`. -/
theorem cfLimit_cfPartialQuot_of_cfLength_eq_top {α : LaurentSeries K}
    (h : cfLength α = ⊤) : cfLimit (cfPartialQuot α) = α := by
  have hirr : α ∉ Set.range (ratFuncAtInf (K := K)) := by
    rintro ⟨q, hq⟩
    have hex : ∀ n : ℕ, cfRem α n ≠ 0 := by
      intro n h0
      have hfin := cfLength_eq_coe_find ⟨n, h0⟩
      rw [h] at hfin
      exact WithTop.coe_ne_top hfin.symm
    have hden_ne : q.denom ≠ 0 := RatFunc.denom_ne_zero q
    have hex_frac : ∀ n : ℕ, ∃ p d : Polynomial K,
        d ≠ 0 ∧ cfRem α n = polyAtInf p / polyAtInf d ∧
          d.natDegree + n ≤ q.denom.natDegree := by
      intro n
      induction n with
      | zero =>
        refine ⟨q.num - polyPartAtInf α * q.denom, q.denom, hden_ne, ?_, by simp⟩
        have hq_div : ratFuncAtInf q = polyAtInf q.num / polyAtInf q.denom := by
          rw [← ratFuncAtInf_div, RatFunc.num_div_denom]
        rw [cfRem_eq_sub_polyAtInf, ← hq, hq_div, map_sub, map_mul, sub_div,
          mul_div_cancel_right₀ _ (mt polyAtInf_eq_zero_iff.mp hden_ne)]
      | succ m ih =>
        rcases ih with ⟨pm, dm, hdm, hrem_eq, hdeg_le⟩
        have hrem_ne : cfRem α m ≠ 0 := hex m
        have hpm_ne : pm ≠ 0 := by
          intro hp0
          apply hrem_ne
          rw [hrem_eq, hp0, map_zero, zero_div]
        have hord : 0 < (cfRem α m).order := by
          cases m with
          | zero => rw [cfRem_zero] at hrem_ne ⊢; exact order_tailCutoffProj_pos hrem_ne
          | succ k => rw [cfRem_succ] at hrem_ne ⊢; exact order_tailCutoffProj_pos hrem_ne
        have hsplit := (order_polyPartAtInf_inv hrem_ne hord).2.2.2
        have hdeg_pos : 1 ≤ (polyPartAtInf (cfRem α m)⁻¹).natDegree :=
          (order_polyPartAtInf_inv hrem_ne hord).2.1
        have hinv_eq : (cfRem α m)⁻¹ = polyAtInf dm / polyAtInf pm := by
          rw [hrem_eq, inv_div]
        have hnext : cfRem α (m + 1) =
            polyAtInf (dm - polyPartAtInf (cfRem α m)⁻¹ * pm) / polyAtInf pm := by
          have hsub : tailCutoffProj K 1 (cfRem α m)⁻¹ =
              (cfRem α m)⁻¹ - polyAtInf (polyPartAtInf (cfRem α m)⁻¹) :=
            (sub_eq_of_eq_add' hsplit).symm
          rw [cfRem_succ, hsub, hinv_eq, map_sub, map_mul, sub_div,
            mul_div_cancel_right₀ _ (mt polyAtInf_eq_zero_iff.mp hpm_ne)]
        have hlt_deg : pm.natDegree < dm.natDegree := by
          have hinv_ord : ((cfRem α m)⁻¹).order = -(cfRem α m).order := by
            have hm := HahnSeries.order_mul_of_ne_zero
              (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hrem_ne)
                (HahnSeries.leadingCoeff_ne_zero.mpr (inv_ne_zero hrem_ne)))
            rw [mul_inv_cancel₀ hrem_ne, HahnSeries.order_one] at hm
            omega
          have hinv_ord2 : ((cfRem α m)⁻¹).order =
              (pm.natDegree : ℤ) - (dm.natDegree : ℤ) := by
            have hmul : (cfRem α m)⁻¹ * polyAtInf pm = polyAtInf dm := by
              rw [hinv_eq, div_mul_cancel₀ _ (mt polyAtInf_eq_zero_iff.mp hpm_ne)]
            have hm := HahnSeries.order_mul_of_ne_zero
              (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr (inv_ne_zero hrem_ne))
                (HahnSeries.leadingCoeff_ne_zero.mpr (mt polyAtInf_eq_zero_iff.mp hpm_ne)))
            rw [hmul, order_polyAtInf hdm, order_polyAtInf hpm_ne] at hm
            omega
          omega
        exact ⟨dm - polyPartAtInf (cfRem α m)⁻¹ * pm, pm, hpm_ne, hnext, by omega⟩
    obtain ⟨_, d, _, _, hle⟩ := hex_frac (q.denom.natDegree + 1)
    omega
  exact cfLimit_cfPartialQuot_eq_of_irrational hirr

/-- Characterization of irrationality via continued-fraction length:
`cfLength α = ⊤ ↔ α ∉ Set.range (ratFuncAtInf (K := K))`. -/
theorem cfLength_eq_top_iff (α : LaurentSeries K) :
    cfLength α = ⊤ ↔ α ∉ Set.range (ratFuncAtInf (K := K)) := by
  constructor
  · intro h hmem
    have hlim := cfLimit_cfPartialQuot_of_cfLength_eq_top h
    have hall : ∀ n : ℕ, IsCfIndex α n := fun n ↦
      (isCfIndex_iff_coe_le_cfLength α n).mpr (h ▸ le_top)
    have hdeg : ∀ n ≥ 1, 1 ≤ (cfPartialQuot α n).natDegree :=
      fun n hn1 ↦ one_le_natDegree_cfPartialQuot hn1 (hall n)
    rw [← hlim] at hmem
    exact cfLimit_not_mem_range_ratFuncAtInf hdeg hmem
  · intro hirr
    exact cfLength_eq_top_of_forall_ne_zero fun n hn ↦ cfRem_ne_zero_of_irrational hirr n hn

end ValidIndices

section RemainderAndLegendre

variable {K : Type*} [Field K]

private lemma cfMat_congr {a₁ a₂ : ℕ → Polynomial K} {k : ℕ}
    (heq : ∀ i ≤ k, a₁ i = a₂ i) : cfMat a₁ k = cfMat a₂ k := by
  induction k with
  | zero => simp [heq 0 le_rfl]
  | succ r ihr =>
    rw [cfMat_succ, cfMat_succ, ihr (fun i hi ↦ heq i (by omega)), heq (r + 1) le_rfl]

private lemma cfConv_congr {a₁ a₂ : ℕ → Polynomial K} {k : ℕ}
    (heq : ∀ i ≤ k, a₁ i = a₂ i) : cfConv a₁ k = cfConv a₂ k := by
  simp only [cfConv_def, cfNum_def, cfDen_def, cfMat_congr heq]

private lemma cfConv_shift_eq {a : ℕ → Polynomial K}
    (ha : ∀ i ≥ 1, 1 ≤ (a i).natDegree) (n : ℕ) :
    cfConv a (n + 1) = polyAtInf (a 0) + (cfConv (fun k ↦ a (k + 1)) n)⁻¹ := by
  have hden_ne : polyAtInf (cfDen a (n + 1)) ≠ 0 :=
    mt polyAtInf_eq_zero_iff.mp (cfDen_ne_zero ha (n + 1))
  have hnum_ne : polyAtInf (cfNum (fun k ↦ a (k + 1)) n) ≠ 0 := by
    rw [← cfDen_shift]; exact hden_ne
  rw [cfConv_def, cfConv_def, cfNum_shift, cfDen_shift, map_add, map_mul, inv_div,
    add_comm (polyAtInf (a 0) * _), add_div, mul_div_cancel_right₀ _ hnum_ne, add_comm]

private lemma cfRem_inv_cfRem_zero_eq (α : LaurentSeries K) (k : ℕ) :
    cfRem (cfRem α 0)⁻¹ k = cfRem α (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [cfRem_succ, cfRem_succ, ih]

private lemma cfPartialQuot_inv_cfRem_zero_eq (α : LaurentSeries K) (k : ℕ) :
    cfPartialQuot (cfRem α 0)⁻¹ k = cfPartialQuot α (k + 1) := by
  cases k with
  | zero => rfl
  | succ k => rw [cfPartialQuot_succ, cfPartialQuot_succ, cfRem_inv_cfRem_zero_eq]

/-- When the `n`-th remainder `cfRem α n` vanishes at a valid index `IsCfIndex α n`, `α` equals
its `n`-th convergent `cfConv (cfPartialQuot α) n`. -/
theorem cfConv_cfPartialQuot_of_cfRem_eq_zero {α : LaurentSeries K} {n : ℕ}
    (hn : IsCfIndex α n) (hrem : cfRem α n = 0) :
    α = cfConv (cfPartialQuot α) n := by
  induction n generalizing α with
  | zero =>
    rw [cfConv_zero, cfPartialQuot_zero]
    have hsub := cfRem_eq_sub_polyAtInf α
    rw [hrem] at hsub
    exact sub_eq_zero.mp hsub.symm
  | succ m ih =>
    have hr0 : cfRem α 0 ≠ 0 := (isCfIndex_succ_iff α 0).mp (hn.anti (by omega : 1 ≤ m + 1))
    set α' := (cfRem α 0)⁻¹
    have hm' : IsCfIndex α' m := by
      cases m with
      | zero => trivial
      | succ k =>
        rw [isCfIndex_succ_iff, cfRem_inv_cfRem_zero_eq]
        exact hn
    have hrem' : cfRem α' m = 0 := by
      rw [cfRem_inv_cfRem_zero_eq]; exact hrem
    have hshift : (fun k ↦ cfPartialQuot α (k + 1)) = cfPartialQuot α' :=
      funext fun k ↦ (cfPartialQuot_inv_cfRem_zero_eq α k).symm
    have hα_eq : α = polyAtInf (cfPartialQuot α 0) + α'⁻¹ := by
      dsimp only [α']
      rw [cfPartialQuot_zero, cfRem_eq_sub_polyAtInf, inv_inv]
      ring
    let b' : ℕ → Polynomial K := fun i ↦ if i ≤ m + 1 then cfPartialQuot α i else Polynomial.X
    have hdeg_prefix : ∀ i ≥ 1, 1 ≤ (b' i).natDegree := by
      intro i hi
      dsimp only [b']
      split_ifs with hle
      · exact one_le_natDegree_cfPartialQuot hi (hn.anti hle)
      · simp
    calc
      α = polyAtInf (cfPartialQuot α 0) + α'⁻¹ := hα_eq
      _ = polyAtInf (cfPartialQuot α 0) + (cfConv (cfPartialQuot α') m)⁻¹ := by
          rw [← ih hm' hrem']
      _ = cfConv (cfPartialQuot α) (m + 1) := by
          have hcongr : cfConv (cfPartialQuot α) (m + 1) = cfConv b' (m + 1) :=
            cfConv_congr fun i hi ↦ (ite_eq_left hi).symm
          have hcongr_tail : cfConv (fun k ↦ cfPartialQuot α (k + 1)) m =
              cfConv (fun k ↦ b' (k + 1)) m :=
            cfConv_congr fun k hk ↦ (ite_eq_left (by omega)).symm
          rw [hcongr, cfConv_shift_eq hdeg_prefix m, ← hcongr_tail, hshift]
          simp [b']

/-- Exact error of the `n`-th convergent when `IsCfIndex α (n + 1)`:
`infAbs 2 (α - cfConv (cfPartialQuot α) n) = (infAbs 2 (polyAtInf q_n) *`
`infAbs 2 (polyAtInf q_{n+1}))⁻¹`. -/
theorem infAbs_sub_cfConv_cfPartialQuot {α : LaurentSeries K} {n : ℕ}
    (hn1 : IsCfIndex α (n + 1)) :
    infAbs (2 : ℝ) (α - cfConv (cfPartialQuot α) n) =
      (infAbs (2 : ℝ) (polyAtInf (cfDen (cfPartialQuot α) n)) *
        infAbs (2 : ℝ) (polyAtInf (cfDen (cfPartialQuot α) (n + 1))))⁻¹ := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  induction n generalizing α with
  | zero =>
    rw [cfConv_zero, cfPartialQuot_zero, ← cfRem_eq_sub_polyAtInf, cfDen_zero, cfDen_one,
      map_one, infAbs_one, one_mul, cfPartialQuot_succ]
    have hr0 : cfRem α 0 ≠ 0 := hn1
    have hord : 0 < (cfRem α 0).order := order_tailCutoffProj_pos hr0
    have hsplit := order_polyPartAtInf_inv hr0 hord
    have ha1_ne : polyPartAtInf (cfRem α 0)⁻¹ ≠ 0 := hsplit.1
    have ha1_deg : (polyPartAtInf (cfRem α 0)⁻¹).natDegree = (cfRem α 0).order.toNat := hsplit.2.2.1
    rw [cfRem_zero] at hord
    rw [infAbs_of_ne_zero hr0, infAbs_polyAtInf ha1_ne, ha1_deg, cfRem_zero, ← zpow_natCast,
      ← zpow_neg, show -(((tailCutoffProj K 1 α).order).toNat : ℤ) =
        -(tailCutoffProj K 1 α).order by omega]
  | succ m ih =>
    have hr0 : cfRem α 0 ≠ 0 := (isCfIndex_succ_iff α 0).mp (hn1.anti (by omega : 1 ≤ m + 2))
    set α' := (cfRem α 0)⁻¹
    have hm1' : IsCfIndex α' (m + 1) := by
      rw [isCfIndex_succ_iff, cfRem_inv_cfRem_zero_eq]; exact hn1
    have hshift : (fun k ↦ cfPartialQuot α (k + 1)) = cfPartialQuot α' :=
      funext fun k ↦ (cfPartialQuot_inv_cfRem_zero_eq α k).symm
    have hα_eq : α = polyAtInf (cfPartialQuot α 0) + α'⁻¹ := by
      dsimp only [α']
      rw [cfPartialQuot_zero, cfRem_eq_sub_polyAtInf, inv_inv]
      ring
    have ha1_pos : 1 ≤ (cfPartialQuot α 1).natDegree :=
      one_le_natDegree_cfPartialQuot (by omega) (hn1.anti (by omega : 1 ≤ m + 2))
    have ha1_ne : cfPartialQuot α 1 ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.natDegree_zero] at ha1_pos; omega
    have hα'_ord : α'.order = -(cfRem α 0).order := by
      have hm := HahnSeries.order_mul_of_ne_zero
        (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hr0)
          (HahnSeries.leadingCoeff_ne_zero.mpr (inv_ne_zero hr0)))
      rw [mul_inv_cancel₀ hr0, HahnSeries.order_one] at hm
      change 0 = (cfRem α 0).order + α'.order at hm
      omega
    have hr0_ord : 0 < (cfRem α 0).order := order_tailCutoffProj_pos hr0
    have hα'_ne : α' ≠ 0 := inv_ne_zero hr0
    have hα'_abs : infAbs (2 : ℝ) α' =
        infAbs (2 : ℝ) (polyAtInf (cfPartialQuot α 1)) := by
      have hdeg := (order_polyPartAtInf_inv hr0 hr0_ord).2.2.1
      rw [infAbs_of_ne_zero hα'_ne, infAbs_polyAtInf ha1_ne, cfPartialQuot_succ, hα'_ord,
        hdeg, ← zpow_natCast, show -(-(cfRem α 0).order) = ((cfRem α 0).order.toNat : ℤ) by omega]
    let b' : ℕ → Polynomial K := fun i ↦ if i ≤ m + 1 then cfPartialQuot α i else Polynomial.X
    have hdeg_prefix : ∀ i ≥ 1, 1 ≤ (b' i).natDegree := by
      intro i hi
      dsimp only [b']
      split_ifs with hle
      · exact one_le_natDegree_cfPartialQuot hi (hn1.anti (by omega))
      · simp
    have hconv_eq : cfConv (cfPartialQuot α) (m + 1) =
        polyAtInf (cfPartialQuot α 0) + (cfConv (cfPartialQuot α') m)⁻¹ := by
      have hcongr : cfConv (cfPartialQuot α) (m + 1) = cfConv b' (m + 1) :=
        cfConv_congr fun i hi ↦ (ite_eq_left hi).symm
      have hcongr_tail : cfConv (fun k ↦ cfPartialQuot α (k + 1)) m =
          cfConv (fun k ↦ b' (k + 1)) m :=
        cfConv_congr fun k hk ↦ (ite_eq_left (by omega)).symm
      rw [hcongr, cfConv_shift_eq hdeg_prefix m, ← hcongr_tail, hshift]
      simp [b']
    have hqm'_ne : polyAtInf (cfDen (cfPartialQuot α') m) ≠ 0 :=
      mt polyAtInf_eq_zero_iff.mp (cfDen_ne_zero_of_isCfIndex hm1'.pred)
    have hpm'_ne : polyAtInf (cfNum (cfPartialQuot α') m) ≠ 0 := by
      have h1 : cfNum (cfPartialQuot α') m = cfDen (cfPartialQuot α) (m + 1) := by
        rw [← hshift, cfDen_shift]
      rw [h1]
      exact mt polyAtInf_eq_zero_iff.mp
        (cfDen_ne_zero_of_isCfIndex (hn1.anti (by omega : m + 1 ≤ m + 2)))
    have hconv'_ne : cfConv (cfPartialQuot α') m ≠ 0 := div_ne_zero hpm'_ne hqm'_ne
    have hdiff : α - cfConv (cfPartialQuot α) (m + 1) =
        -(α' - cfConv (cfPartialQuot α') m) / (α' * cfConv (cfPartialQuot α') m) := by
      calc
        α - cfConv (cfPartialQuot α) (m + 1)
          = (polyAtInf (cfPartialQuot α 0) + α'⁻¹) -
              (polyAtInf (cfPartialQuot α 0) + (cfConv (cfPartialQuot α') m)⁻¹) := by
            rw [hconv_eq]; congr 1
        _ = -(α' - cfConv (cfPartialQuot α') m) / (α' * cfConv (cfPartialQuot α') m) := by
            field_simp [hα'_ne, hconv'_ne]
            ring
    have hdeg_rel : ∀ k ≤ m, IsCfIndex α' (k + 1) →
        (cfDen (cfPartialQuot α) (k + 1)).natDegree =
          (cfPartialQuot α 1).natDegree + (cfDen (cfPartialQuot α') k).natDegree := by
      intro k
      induction k with
      | zero =>
        intro _ _
        rw [cfDen_one, cfDen_zero, Polynomial.natDegree_one, add_zero]
      | succ j ihj =>
        intro hle hk1'
        have hj1' : IsCfIndex α' (j + 1) := hk1'.pred
        have hj2 : IsCfIndex α (j + 2) := by
          rw [show j + 2 = (j + 1) + 1 by omega, isCfIndex_succ_iff, ← cfRem_inv_cfRem_zero_eq]
          exact (isCfIndex_succ_iff α' j).mp hj1'
        have ha_eq : cfPartialQuot α' (j + 1) = cfPartialQuot α (j + 2) :=
          (congrFun hshift (j + 1)).symm
        have hnat_j : (cfPartialQuot α (j + 1 + 1)).natDegree =
            (cfPartialQuot α (j + 2)).natDegree := rfl
        rw [show j + 1 + 1 = j + 2 by omega, natDegree_cfDen_succ_of_isCfIndex hj2,
          natDegree_cfDen_succ_of_isCfIndex hj1', ihj (by omega) hj1', ha_eq, hnat_j]
        omega
    have hdeg_m1 : (cfDen (cfPartialQuot α) (m + 1)).natDegree =
        (cfPartialQuot α 1).natDegree + (cfDen (cfPartialQuot α') m).natDegree :=
      hdeg_rel m le_rfl hm1'
    have hdeg_m2 : (cfDen (cfPartialQuot α) (m + 2)).natDegree =
        (cfPartialQuot α 1).natDegree + (cfDen (cfPartialQuot α') (m + 1)).natDegree := by
      have ha_eq : cfPartialQuot α' (m + 1) = cfPartialQuot α (m + 2) :=
        (congrFun hshift (m + 1)).symm
      have hnat2 : (cfPartialQuot α (m + 1 + 1)).natDegree =
          (cfPartialQuot α (m + 2)).natDegree := rfl
      rw [natDegree_cfDen_succ_of_isCfIndex hn1,
        natDegree_cfDen_succ_of_isCfIndex hm1', hdeg_m1, ha_eq, hnat2]
      omega
    have hconv'_abs : infAbs (2 : ℝ) (cfConv (cfPartialQuot α') m) =
        infAbs (2 : ℝ) (polyAtInf (cfPartialQuot α 1)) := by
      have h1 : cfNum (cfPartialQuot α') m = cfDen (cfPartialQuot α) (m + 1) := by
        rw [← hshift, cfDen_shift]
      calc
        infAbs (2 : ℝ) (cfConv (cfPartialQuot α') m)
          = infAbs (2 : ℝ) (polyAtInf (cfDen (cfPartialQuot α) (m + 1))) /
              infAbs (2 : ℝ) (polyAtInf (cfDen (cfPartialQuot α') m)) := by
            rw [cfConv_def, infAbs_div h2, h1]
        _ = (2 : ℝ) ^ (cfDen (cfPartialQuot α) (m + 1)).natDegree /
              (2 : ℝ) ^ (cfDen (cfPartialQuot α') m).natDegree := by
            rw [infAbs_polyAtInf (cfDen_ne_zero_of_isCfIndex hn1.pred),
              infAbs_polyAtInf (cfDen_ne_zero_of_isCfIndex hm1'.pred)]
        _ = (2 : ℝ) ^ (cfPartialQuot α 1).natDegree := by
            rw [hdeg_m1, pow_add, mul_div_cancel_right₀ _ (pow_ne_zero _ (by norm_num))]
        _ = infAbs (2 : ℝ) (polyAtInf (cfPartialQuot α 1)) := by
            rw [infAbs_polyAtInf ha1_ne]
    calc
      infAbs (2 : ℝ) (α - cfConv (cfPartialQuot α) (m + 1))
        = infAbs (2 : ℝ) (-(α' - cfConv (cfPartialQuot α') m) /
            (α' * cfConv (cfPartialQuot α') m)) := by rw [hdiff]
      _ = infAbs (2 : ℝ) (α' - cfConv (cfPartialQuot α') m) /
            (infAbs (2 : ℝ) α' * infAbs (2 : ℝ) (cfConv (cfPartialQuot α') m)) := by
          rw [infAbs_div h2, infAbs_neg, infAbs_mul h2]
      _ = ((2 : ℝ) ^ (cfDen (cfPartialQuot α') m).natDegree *
            (2 : ℝ) ^ (cfDen (cfPartialQuot α') (m + 1)).natDegree)⁻¹ /
            ((2 : ℝ) ^ (cfPartialQuot α 1).natDegree *
              (2 : ℝ) ^ (cfPartialQuot α 1).natDegree) := by
          rw [@ih α' hm1', hα'_abs, hconv'_abs,
            infAbs_polyAtInf (cfDen_ne_zero_of_isCfIndex hm1'.pred),
            infAbs_polyAtInf (cfDen_ne_zero_of_isCfIndex hm1'),
            infAbs_polyAtInf ha1_ne]
      _ = ((2 : ℝ) ^ (cfDen (cfPartialQuot α) (m + 1)).natDegree *
            (2 : ℝ) ^ (cfDen (cfPartialQuot α) (m + 2)).natDegree)⁻¹ := by
          rw [hdeg_m1, hdeg_m2, pow_add, pow_add]
          have hp1 : (2 : ℝ) ^ (cfPartialQuot α 1).natDegree ≠ 0 := pow_ne_zero _ (by norm_num)
          have hq1 : (2 : ℝ) ^ (cfDen (cfPartialQuot α') m).natDegree ≠ 0 :=
            pow_ne_zero _ (by norm_num)
          have hq2 : (2 : ℝ) ^ (cfDen (cfPartialQuot α') (m + 1)).natDegree ≠ 0 :=
            pow_ne_zero _ (by norm_num)
          rw [mul_inv, mul_inv, mul_inv]
          field_simp [hp1, hq1, hq2]
      _ = (infAbs (2 : ℝ) (polyAtInf (cfDen (cfPartialQuot α) (m + 1))) *
            infAbs (2 : ℝ) (polyAtInf (cfDen (cfPartialQuot α) (m + 2))))⁻¹ := by
          rw [infAbs_polyAtInf (cfDen_ne_zero_of_isCfIndex hn1.pred),
            infAbs_polyAtInf (cfDen_ne_zero_of_isCfIndex hn1)]

/-- Best-approximation lower bound at any valid index `IsCfIndex α n`: for every nonzero
polynomial `Q : Polynomial K` with `Q.natDegree < (cfDen (cfPartialQuot α) n).natDegree`,
`(infAbs 2 (polyAtInf (cfDen (cfPartialQuot α) n)))⁻¹ ≤ infFracAbs 2 (polyAtInf Q * α)`. -/
theorem infFracAbs_mul_ge_of_natDegree_lt {α : LaurentSeries K} {n : ℕ}
    (hn : IsCfIndex α n) {Q : Polynomial K} (hQ : Q ≠ 0)
    (hdeg : Q.natDegree < (cfDen (cfPartialQuot α) n).natDegree) :
    (infAbs (2 : ℝ) (polyAtInf (cfDen (cfPartialQuot α) n)))⁻¹ ≤
      infFracAbs (2 : ℝ) (polyAtInf Q * α) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  cases n with
  | zero =>
    simp only [cfDen_zero, Polynomial.natDegree_one] at hdeg
    omega
  | succ m =>
    by_cases hrem : cfRem α (m + 1) = 0
    · have hα : α = cfConv (cfPartialQuot α) (m + 1) :=
        cfConv_cfPartialQuot_of_cfRem_eq_zero hn hrem
      set P := polyPartAtInf (polyAtInf Q * α)
      rw [infFracAbs_eq_infAbs_sub_polyPartAtInf]
      have hqm1_ne : polyAtInf (cfDen (cfPartialQuot α) (m + 1)) ≠ 0 :=
        mt polyAtInf_eq_zero_iff.mp (cfDen_ne_zero_of_isCfIndex hn)
      have hnum_ne : Q * cfNum (cfPartialQuot α) (m + 1) -
          P * cfDen (cfPartialQuot α) (m + 1) ≠ 0 := by
        intro h0
        have hdvd : cfDen (cfPartialQuot α) (m + 1) ∣
            Q * cfNum (cfPartialQuot α) (m + 1) :=
          ⟨P, by linear_combination h0⟩
        have hcop := (isCoprime_cfNum_cfDen (cfPartialQuot α) (m + 1)).symm
        obtain ⟨u, hu⟩ := hcop.dvd_of_dvd_mul_right hdvd
        have hu_ne : u ≠ 0 := fun hu0 ↦ by rw [hu0, mul_zero] at hu; exact hQ hu
        have hdeg_le : (cfDen (cfPartialQuot α) (m + 1)).natDegree ≤ Q.natDegree := by
          rw [hu, Polynomial.natDegree_mul (cfDen_ne_zero_of_isCfIndex hn) hu_ne]
          omega
        omega
      have hprod : (polyAtInf Q * α - polyAtInf P) *
          polyAtInf (cfDen (cfPartialQuot α) (m + 1)) =
          polyAtInf (Q * cfNum (cfPartialQuot α) (m + 1) -
            P * cfDen (cfPartialQuot α) (m + 1)) := by
        calc
          (polyAtInf Q * α - polyAtInf P) * polyAtInf (cfDen (cfPartialQuot α) (m + 1))
            = (polyAtInf Q * (polyAtInf (cfNum (cfPartialQuot α) (m + 1)) /
                polyAtInf (cfDen (cfPartialQuot α) (m + 1))) - polyAtInf P) *
                polyAtInf (cfDen (cfPartialQuot α) (m + 1)) := by
              refine congrArg (fun x ↦ (polyAtInf Q * x - polyAtInf P) *
                polyAtInf (cfDen (cfPartialQuot α) (m + 1))) hα
          _ = polyAtInf (Q * cfNum (cfPartialQuot α) (m + 1) -
                P * cfDen (cfPartialQuot α) (m + 1)) := by
              rw [map_sub, map_mul, map_mul]
              field_simp [hqm1_ne]
      have hge1 : (1 : ℝ) ≤ infAbs (2 : ℝ)
          (polyAtInf (Q * cfNum (cfPartialQuot α) (m + 1) -
            P * cfDen (cfPartialQuot α) (m + 1))) := by
        rw [infAbs_polyAtInf hnum_ne]; exact one_le_pow₀ (by norm_num)
      rw [← hprod, infAbs_mul h2] at hge1
      have hpos := infAbs_pos_of_ne_zero h2 hqm1_ne
      exact (inv_le_iff_one_le_mul₀ hpos).mpr hge1
    · have hn1 : IsCfIndex α (m + 2) := (isCfIndex_succ_iff α (m + 1)).mpr hrem
      set P := polyPartAtInf (polyAtInf Q * α)
      rw [infFracAbs_eq_infAbs_sub_polyPartAtInf]
      set s : Polynomial K := (-1 : Polynomial K) ^ m
      set u : Polynomial K :=
        s * (Q * cfNum (cfPartialQuot α) (m + 1) - P * cfDen (cfPartialQuot α) (m + 1))
      set v : Polynomial K :=
        s * (P * cfDen (cfPartialQuot α) m - Q * cfNum (cfPartialQuot α) m)
      have hs_sq : s * s = 1 := by dsimp only [s]; rw [← mul_pow]; norm_num
      have hdet := cfNum_succ_mul_cfDen_sub (cfPartialQuot α) m
      have hQ_eq : Q = u * cfDen (cfPartialQuot α) m + v * cfDen (cfPartialQuot α) (m + 1) := by
        dsimp only [u, v]
        rw [show s * (Q * cfNum (cfPartialQuot α) (m + 1) -
              P * cfDen (cfPartialQuot α) (m + 1)) * cfDen (cfPartialQuot α) m +
            s * (P * cfDen (cfPartialQuot α) m -
              Q * cfNum (cfPartialQuot α) m) * cfDen (cfPartialQuot α) (m + 1) =
            s * (cfNum (cfPartialQuot α) (m + 1) * cfDen (cfPartialQuot α) m -
              cfNum (cfPartialQuot α) m * cfDen (cfPartialQuot α) (m + 1)) * Q by ring,
          hdet, show s * (-1) ^ m * Q = (s * s) * Q by rfl, hs_sq, one_mul]
      have hP_eq : P = u * cfNum (cfPartialQuot α) m + v * cfNum (cfPartialQuot α) (m + 1) := by
        dsimp only [u, v]
        rw [show s * (Q * cfNum (cfPartialQuot α) (m + 1) -
              P * cfDen (cfPartialQuot α) (m + 1)) * cfNum (cfPartialQuot α) m +
            s * (P * cfDen (cfPartialQuot α) m -
              Q * cfNum (cfPartialQuot α) m) * cfNum (cfPartialQuot α) (m + 1) =
            s * (cfNum (cfPartialQuot α) (m + 1) * cfDen (cfPartialQuot α) m -
              cfNum (cfPartialQuot α) m * cfDen (cfPartialQuot α) (m + 1)) * P by ring,
          hdet, show s * (-1) ^ m * P = (s * s) * P by rfl, hs_sq, one_mul]
      have hqm_ne : cfDen (cfPartialQuot α) m ≠ 0 := cfDen_ne_zero_of_isCfIndex hn.pred
      have hqm1_ne : cfDen (cfPartialQuot α) (m + 1) ≠ 0 := cfDen_ne_zero_of_isCfIndex hn
      have hqm2_ne : cfDen (cfPartialQuot α) (m + 2) ≠ 0 := cfDen_ne_zero_of_isCfIndex hn1
      have hu_ne : u ≠ 0 := by
        intro hu0; rw [hu0, zero_mul, zero_add] at hQ_eq
        have hv_ne : v ≠ 0 := fun hv0 ↦ by rw [hv0, zero_mul] at hQ_eq; exact hQ hQ_eq
        have hdegQ : Q.natDegree = v.natDegree + (cfDen (cfPartialQuot α) (m + 1)).natDegree := by
          rw [hQ_eq, Polynomial.natDegree_mul hv_ne hqm1_ne]
        omega
      have hlin_err (k : ℕ) (hk1 : IsCfIndex α (k + 1)) :
          infAbs (2 : ℝ) (polyAtInf (cfDen (cfPartialQuot α) k) * α -
            polyAtInf (cfNum (cfPartialQuot α) k)) =
            (infAbs (2 : ℝ) (polyAtInf (cfDen (cfPartialQuot α) (k + 1))))⁻¹ := by
        have hqk : polyAtInf (cfDen (cfPartialQuot α) k) ≠ 0 :=
          mt polyAtInf_eq_zero_iff.mp (cfDen_ne_zero_of_isCfIndex hk1.pred)
        have hrew : polyAtInf (cfDen (cfPartialQuot α) k) * α -
            polyAtInf (cfNum (cfPartialQuot α) k) =
            polyAtInf (cfDen (cfPartialQuot α) k) * (α - cfConv (cfPartialQuot α) k) := by
          rw [mul_sub, cfConv_def, mul_div_cancel₀ _ hqk]
        rw [hrew, infAbs_mul h2, infAbs_sub_cfConv_cfPartialQuot hk1, mul_inv,
          mul_inv_cancel_left₀ (infAbs_pos_of_ne_zero h2 hqk).ne']
      have hlin : polyAtInf Q * α - polyAtInf P =
          polyAtInf u * (polyAtInf (cfDen (cfPartialQuot α) m) * α -
            polyAtInf (cfNum (cfPartialQuot α) m)) +
          polyAtInf v * (polyAtInf (cfDen (cfPartialQuot α) (m + 1)) * α -
            polyAtInf (cfNum (cfPartialQuot α) (m + 1))) := by
        conv_lhs => rw [hQ_eq, hP_eq]
        simp only [map_add, map_mul]; ring
      have h_u_abs : infAbs (2 : ℝ) (polyAtInf u *
          (polyAtInf (cfDen (cfPartialQuot α) m) * α -
            polyAtInf (cfNum (cfPartialQuot α) m))) =
          (2 : ℝ) ^ (u.natDegree : ℕ) *
            (infAbs (2 : ℝ) (polyAtInf (cfDen (cfPartialQuot α) (m + 1))))⁻¹ := by
        rw [infAbs_mul h2, infAbs_polyAtInf hu_ne, hlin_err m hn]
      have h_u_ge : (infAbs (2 : ℝ) (polyAtInf (cfDen (cfPartialQuot α) (m + 1))))⁻¹ ≤
          infAbs (2 : ℝ) (polyAtInf u * (polyAtInf (cfDen (cfPartialQuot α) m) * α -
            polyAtInf (cfNum (cfPartialQuot α) m))) := by
        rw [h_u_abs]
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (u.natDegree : ℕ) := one_le_pow₀ h2.le
        have hpos := inv_nonneg.mpr (infAbs_nonneg h2 (polyAtInf (cfDen (cfPartialQuot α) (m + 1))))
        nlinarith
      by_cases hv : v = 0
      · rw [hlin, hv, map_zero, zero_mul, add_zero]; exact h_u_ge
      · have hdeg_v_eq : v.natDegree + (cfDen (cfPartialQuot α) (m + 1)).natDegree =
            u.natDegree + (cfDen (cfPartialQuot α) m).natDegree := by
          have h1 := Polynomial.natDegree_mul hu_ne hqm_ne
          have h2' := Polynomial.natDegree_mul hv hqm1_ne
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hdegQ : Q.natDegree = (u * cfDen (cfPartialQuot α) m).natDegree := by
              rw [hQ_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)]
            omega
          · have hdegQ : Q.natDegree = (v * cfDen (cfPartialQuot α) (m + 1)).natDegree := by
              rw [hQ_eq, Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega)]
            omega
        have h_v_lt_u : infAbs (2 : ℝ) (polyAtInf v *
            (polyAtInf (cfDen (cfPartialQuot α) (m + 1)) * α -
              polyAtInf (cfNum (cfPartialQuot α) (m + 1)))) <
            infAbs (2 : ℝ) (polyAtInf u *
              (polyAtInf (cfDen (cfPartialQuot α) m) * α -
                polyAtInf (cfNum (cfPartialQuot α) m))) := by
          rw [infAbs_mul h2, infAbs_polyAtInf hv, hlin_err (m + 1) hn1,
            infAbs_polyAtInf hqm2_ne, h_u_abs,
            infAbs_polyAtInf hqm1_ne, ← zpow_natCast, ← zpow_natCast,
            ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_neg, ← zpow_add₀ (by linarith),
            ← zpow_add₀ (by linarith), zpow_lt_zpow_iff_right₀ h2]
          have hd1 := natDegree_cfDen_succ_of_isCfIndex hn
          have hd2 := natDegree_cfDen_succ_of_isCfIndex hn1
          have ha1 := one_le_natDegree_cfPartialQuot (by omega : 1 ≤ m + 1) hn
          have ha2 := one_le_natDegree_cfPartialQuot (by omega : 1 ≤ m + 2) hn1
          have hnat : (cfPartialQuot α (m + 1 + 1)).natDegree =
              (cfPartialQuot α (m + 2)).natDegree := rfl
          have hden2 : (cfDen (cfPartialQuot α) (m + 1 + 1)).natDegree =
              (cfDen (cfPartialQuot α) (m + 2)).natDegree := rfl
          omega
        rw [hlin, infAbs_add_eq_max_of_ne h2 h_v_lt_u.ne', max_eq_left h_v_lt_u.le]
        exact h_u_ge

/-- **Legendre's theorem for formal Laurent series**: if `p, q : Polynomial K` with `q ≠ 0` satisfy
`infAbs 2 (α - polyAtInf p / polyAtInf q) < (infAbs 2 (polyAtInf q))⁻¹ ^ 2`, then
`polyAtInf p / polyAtInf q = cfConv (cfPartialQuot α) n` for some valid index `IsCfIndex α n`. -/
theorem legendre_cfConv_of_infAbs_sub_lt (α : LaurentSeries K) {p q : Polynomial K}
    (hq : q ≠ 0)
    (hlt : infAbs (2 : ℝ) (α - polyAtInf p / polyAtInf q) <
      (infAbs (2 : ℝ) (polyAtInf q))⁻¹ ^ 2) :
    ∃ n : ℕ, IsCfIndex α n ∧ polyAtInf p / polyAtInf q = cfConv (cfPartialQuot α) n := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hq_ne : polyAtInf q ≠ 0 := mt polyAtInf_eq_zero_iff.mp hq
  have hex : ∃ n : ℕ, IsCfIndex α n ∧
      (cfRem α n = 0 ∨ q.natDegree < (cfDen (cfPartialQuot α) (n + 1)).natDegree) := by
    by_contra hnone
    push Not at hnone
    have hall : ∀ k : ℕ, IsCfIndex α k ∧ cfRem α k ≠ 0 ∧
        (cfDen (cfPartialQuot α) (k + 1)).natDegree ≤ q.natDegree := by
      intro k
      induction k with
      | zero =>
        have h0 := hnone 0 (isCfIndex_zero α)
        exact ⟨isCfIndex_zero α, h0.1, h0.2⟩
      | succ m ih =>
        have hm1 : IsCfIndex α (m + 1) := (isCfIndex_succ_iff α m).mpr ih.2.1
        have hm := hnone (m + 1) hm1
        exact ⟨hm1, hm.1, hm.2⟩
    have hge := natDegree_cfDen_ge_of_isCfIndex (hall (q.natDegree + 1)).1
    have hle := (hall q.natDegree).2.2
    omega
  classical
  have hmin : ∃ n : ℕ, (IsCfIndex α n ∧
      (cfRem α n = 0 ∨ q.natDegree < (cfDen (cfPartialQuot α) (n + 1)).natDegree)) ∧
      ∀ k : ℕ, (IsCfIndex α k ∧
        (cfRem α k = 0 ∨ q.natDegree < (cfDen (cfPartialQuot α) (k + 1)).natDegree)) → n ≤ k :=
    ⟨Nat.find hex, Nat.find_spec hex, fun _ hk ↦ Nat.find_min' hex hk⟩
  obtain ⟨n, hn_spec, hn_min⟩ := hmin
  have hn : IsCfIndex α n := hn_spec.1
  have hqn_le : (cfDen (cfPartialQuot α) n).natDegree ≤ q.natDegree := by
    cases hn_zero : n with
    | zero => simp
    | succ m =>
      by_contra hlt_deg
      push Not at hlt_deg
      have hm_idx : IsCfIndex α m := (hn_zero ▸ hn).pred
      have hm_ex : IsCfIndex α m ∧
          (cfRem α m = 0 ∨ q.natDegree < (cfDen (cfPartialQuot α) (m + 1)).natDegree) :=
        ⟨hm_idx, Or.inr (hn_zero ▸ hlt_deg)⟩
      have := hn_min m hm_ex
      omega
  refine ⟨n, hn, ?_⟩
  by_contra hne_conv
  have hqn_poly_ne : cfDen (cfPartialQuot α) n ≠ 0 := cfDen_ne_zero_of_isCfIndex hn
  have hqn_inf_ne : polyAtInf (cfDen (cfPartialQuot α) n) ≠ 0 :=
    mt polyAtInf_eq_zero_iff.mp hqn_poly_ne
  have hdiff_ne : p * cfDen (cfPartialQuot α) n - cfNum (cfPartialQuot α) n * q ≠ 0 := by
    intro h0
    apply hne_conv
    rw [cfConv_def, div_eq_div_iff hq_ne hqn_inf_ne, ← map_mul, ← map_mul,
      sub_eq_zero.mp h0]
  have hge1 : (1 : ℝ) ≤ infAbs (2 : ℝ)
      (polyAtInf (p * cfDen (cfPartialQuot α) n - cfNum (cfPartialQuot α) n * q)) := by
    rw [infAbs_polyAtInf hdiff_ne]; exact one_le_pow₀ (by norm_num)
  have hident : polyAtInf (p * cfDen (cfPartialQuot α) n - cfNum (cfPartialQuot α) n * q) =
      polyAtInf q * (polyAtInf (cfDen (cfPartialQuot α) n) * α -
        polyAtInf (cfNum (cfPartialQuot α) n)) -
      polyAtInf (cfDen (cfPartialQuot α) n) * (polyAtInf q * α - polyAtInf p) := by
    simp only [map_sub, map_mul]; ring
  have h_term2 : infAbs (2 : ℝ) (polyAtInf (cfDen (cfPartialQuot α) n) *
      (polyAtInf q * α - polyAtInf p)) < 1 := by
    have hrew : polyAtInf q * α - polyAtInf p = polyAtInf q * (α - polyAtInf p / polyAtInf q) := by
      rw [mul_sub, mul_div_cancel₀ _ hq_ne]
    rw [infAbs_mul h2, hrew, infAbs_mul h2, infAbs_polyAtInf hqn_poly_ne, infAbs_polyAtInf hq]
    have h1 : (2 : ℝ) ^ (cfDen (cfPartialQuot α) n).natDegree ≤ (2 : ℝ) ^ q.natDegree :=
      pow_le_pow_right₀ h2.le hqn_le
    have h2' : infAbs (2 : ℝ) (α - polyAtInf p / polyAtInf q) <
        ((2 : ℝ) ^ q.natDegree)⁻¹ ^ 2 := by
      rwa [infAbs_polyAtInf hq] at hlt
    have hpq : (0 : ℝ) < (2 : ℝ) ^ q.natDegree := pow_pos (by norm_num) _
    have hnonneg : 0 ≤ (2 : ℝ) ^ q.natDegree * infAbs (2 : ℝ) (α - polyAtInf p / polyAtInf q) :=
      mul_nonneg hpq.le (infAbs_nonneg h2 _)
    have hmul_le : (2 : ℝ) ^ (cfDen (cfPartialQuot α) n).natDegree *
        ((2 : ℝ) ^ q.natDegree * infAbs (2 : ℝ) (α - polyAtInf p / polyAtInf q)) ≤
        (2 : ℝ) ^ q.natDegree *
          ((2 : ℝ) ^ q.natDegree * infAbs (2 : ℝ) (α - polyAtInf p / polyAtInf q)) :=
      mul_le_mul_of_nonneg_right h1 hnonneg
    have hmul_lt : (2 : ℝ) ^ q.natDegree *
        ((2 : ℝ) ^ q.natDegree * infAbs (2 : ℝ) (α - polyAtInf p / polyAtInf q)) <
        (2 : ℝ) ^ q.natDegree * ((2 : ℝ) ^ q.natDegree * (((2 : ℝ) ^ q.natDegree)⁻¹ ^ 2)) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h2' hpq) hpq
    have hone : (2 : ℝ) ^ q.natDegree *
        ((2 : ℝ) ^ q.natDegree * (((2 : ℝ) ^ q.natDegree)⁻¹ ^ 2)) = 1 := by
      field_simp [hpq.ne']
    linarith
  have h_term1 : infAbs (2 : ℝ) (polyAtInf q *
      (polyAtInf (cfDen (cfPartialQuot α) n) * α - polyAtInf (cfNum (cfPartialQuot α) n))) < 1 := by
    by_cases hrem0 : cfRem α n = 0
    · have hα := cfConv_cfPartialQuot_of_cfRem_eq_zero hn hrem0
      have h0 : polyAtInf (cfDen (cfPartialQuot α) n) * α -
          polyAtInf (cfNum (cfPartialQuot α) n) = 0 := by
        calc
          polyAtInf (cfDen (cfPartialQuot α) n) * α - polyAtInf (cfNum (cfPartialQuot α) n)
            = polyAtInf (cfDen (cfPartialQuot α) n) *
                (polyAtInf (cfNum (cfPartialQuot α) n) /
                  polyAtInf (cfDen (cfPartialQuot α) n)) -
                polyAtInf (cfNum (cfPartialQuot α) n) := by
              refine congrArg (fun x ↦ polyAtInf (cfDen (cfPartialQuot α) n) * x -
                polyAtInf (cfNum (cfPartialQuot α) n)) hα
          _ = 0 := by rw [mul_div_cancel₀ _ hqn_inf_ne, sub_self]
      rw [h0, mul_zero, infAbs_zero]; norm_num
    · have hdeg_lt : q.natDegree < (cfDen (cfPartialQuot α) (n + 1)).natDegree :=
        hn_spec.2.resolve_left hrem0
      have hn1 : IsCfIndex α (n + 1) := (isCfIndex_succ_iff α n).mpr hrem0
      have hrew : polyAtInf (cfDen (cfPartialQuot α) n) * α -
          polyAtInf (cfNum (cfPartialQuot α) n) =
          polyAtInf (cfDen (cfPartialQuot α) n) * (α - cfConv (cfPartialQuot α) n) := by
        rw [mul_sub, cfConv_def, mul_div_cancel₀ _ hqn_inf_ne]
      have herr_abs : infAbs (2 : ℝ) (polyAtInf (cfDen (cfPartialQuot α) n) * α -
          polyAtInf (cfNum (cfPartialQuot α) n)) =
          (infAbs (2 : ℝ) (polyAtInf (cfDen (cfPartialQuot α) (n + 1))))⁻¹ := by
        have hsub_abs := infAbs_sub_cfConv_cfPartialQuot hn1
        rw [hrew, infAbs_mul h2, hsub_abs, mul_inv,
          mul_inv_cancel_left₀ (infAbs_pos_of_ne_zero h2 hqn_inf_ne).ne']
      rw [infAbs_mul h2, herr_abs, infAbs_polyAtInf hq,
        infAbs_polyAtInf (cfDen_ne_zero_of_isCfIndex hn1)]
      have hpq : (0 : ℝ) < (2 : ℝ) ^ (cfDen (cfPartialQuot α) (n + 1)).natDegree :=
        pow_pos (by norm_num) _
      rw [← div_eq_mul_inv, div_lt_one hpq]
      exact pow_lt_pow_right₀ h2 hdeg_lt
  rw [hident] at hge1
  have hmax := (infAbs_sub_le_max h2 _ _).trans_lt (max_lt h_term1 h_term2)
  linarith

private lemma infAbs_cfConv_succ_sub_polyAtInf_lt_one {c : ℕ → Polynomial K}
    (hc : ∀ i ≥ 1, 1 ≤ (c i).natDegree) (r : ℕ) :
    infAbs (2 : ℝ) (cfConv c (r + 1) - polyAtInf (c 0)) < 1 := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have h1 : infAbs (2 : ℝ) (cfLimit c - cfConv c (r + 1)) < 1 := by
    rw [infAbs_cfLimit_sub_cfConv h2 hc (r + 1),
      infAbs_polyAtInf (cfDen_ne_zero hc (r + 1)),
      infAbs_polyAtInf (cfDen_ne_zero hc (r + 2)), ← pow_add]
    have hd1 := natDegree_cfDen_ge hc (r + 1)
    have hd2 := natDegree_cfDen_ge hc (r + 2)
    have hpos : 0 < (cfDen c (r + 1)).natDegree + (cfDen c (r + 2)).natDegree := by omega
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ h2 hpos.ne')
  have h2'' : infAbs (2 : ℝ) (cfLimit c - polyAtInf (c 0)) < 1 := by
    rw [← cfConv_zero c, infAbs_cfLimit_sub_cfConv h2 hc 0, cfDen_zero, map_one,
      infAbs_one, one_mul, cfDen_one]
    have hc1 : c 1 ≠ 0 := fun h0' ↦ by
      have := hc 1 le_rfl; rw [h0', Polynomial.natDegree_zero] at this; omega
    rw [infAbs_polyAtInf hc1]
    have := hc 1 le_rfl
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ h2 (by omega))
  have hrew : cfConv c (r + 1) - polyAtInf (c 0) =
      (cfLimit c - polyAtInf (c 0)) - (cfLimit c - cfConv c (r + 1)) := by ring
  rw [hrew]
  exact (infAbs_sub_le_max h2 _ _).trans_lt (max_lt h2'' h1)

private lemma infFracAbs_cfConv_succ_pos {c : ℕ → Polynomial K}
    (hc : ∀ i ≥ 1, 1 ≤ (c i).natDegree) (r : ℕ) :
    0 < infFracAbs (2 : ℝ) (cfConv c (r + 1)) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hconv_ne : cfConv c (r + 1) ≠ polyAtInf (c 0) := by
    intro h0'
    have hq_inf : polyAtInf (cfDen c (r + 1)) ≠ 0 :=
      mt polyAtInf_eq_zero_iff.mp (cfDen_ne_zero hc (r + 1))
    have h0'' : polyAtInf (cfNum c (r + 1)) =
        polyAtInf (c 0 * cfDen c (r + 1)) := by
      rw [map_mul, ← div_eq_iff hq_inf, ← cfConv_def, h0']
    have hpoly0 := polyAtInf_injective h0''
    rw [cfNum_shift, cfDen_shift] at hpoly0
    have hden_s : cfDen (fun j ↦ c (j + 1)) r = 0 := by
      linear_combination hpoly0
    exact cfDen_ne_zero (fun j hj ↦ hc (j + 1) (by omega)) r hden_s
  rw [← infFracAbs_sub_polyAtInf (2 : ℝ) _ (c 0),
    infFracAbs_eq_infAbs_of_lt_one h2 (infAbs_cfConv_succ_sub_polyAtInf_lt_one hc r)]
  exact infAbs_pos_of_ne_zero h2 (sub_ne_zero.mpr hconv_ne)

private lemma polyPartAtInf_cfConv_succ {c : ℕ → Polynomial K}
    (hc : ∀ i ≥ 1, 1 ≤ (c i).natDegree) (r : ℕ) :
    polyPartAtInf (cfConv c (r + 1)) = c 0 := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hlt1 : infAbs (2 : ℝ) (cfConv c (r + 1) - polyAtInf (c 0)) < (2 : ℝ) ^ (0 : ℤ) := by
    rw [zpow_zero]; exact infAbs_cfConv_succ_sub_polyAtInf_lt_one hc r
  have hcoeff0 : ∀ j ≤ (0 : ℤ), (cfConv c (r + 1) - polyAtInf (c 0)).coeff j = 0 :=
    (infAbs_lt_zpow_iff h2).mp hlt1
  ext d
  rw [coeff_polyPartAtInf]
  have := hcoeff0 (-(d : ℤ)) (by omega)
  rw [coeff_sub, coeff_polyAtInf_neg, sub_eq_zero] at this
  exact this

/-- Prefix characterization of partial quotients: given `b : ℕ → Polynomial K` with
`1 ≤ (b i).natDegree` for `1 ≤ i ≤ n`, `α` has valid index `n` and `cfPartialQuot α i = b i` for
all `i ≤ n` iff `infAbs 2 (α - cfConv b n) < (infAbs 2 (polyAtInf (cfDen b n)))⁻¹ ^ 2`. -/
theorem isCfIndex_and_cfPartialQuot_eq_iff {α : LaurentSeries K} {b : ℕ → Polynomial K}
    {n : ℕ} (hb : ∀ i : ℕ, 1 ≤ i → i ≤ n → 1 ≤ (b i).natDegree) :
    (IsCfIndex α n ∧ ∀ i ≤ n, cfPartialQuot α i = b i) ↔
      infAbs (2 : ℝ) (α - cfConv b n) <
        (infAbs (2 : ℝ) (polyAtInf (cfDen b n)))⁻¹ ^ 2 := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have h_conv_congr : ∀ {a₁ a₂ : ℕ → Polynomial K} {k : ℕ},
      (∀ i ≤ k, a₁ i = a₂ i) → cfConv a₁ k = cfConv a₂ k := by
    intro a₁ a₂ k heq
    suffices hmat : cfMat a₁ k = cfMat a₂ k by
      simp only [cfConv_def, cfNum_def, cfDen_def, hmat]
    induction k with
    | zero => simp [heq 0 le_rfl]
    | succ m ih =>
      rw [cfMat_succ, cfMat_succ, ih (fun i hi ↦ heq i (by omega)), heq (m + 1) le_rfl]
  have h_den_congr : ∀ {a₁ a₂ : ℕ → Polynomial K} {k : ℕ},
      (∀ i ≤ k, a₁ i = a₂ i) → cfDen a₁ k = cfDen a₂ k := by
    intro a₁ a₂ k heq
    suffices hmat : cfMat a₁ k = cfMat a₂ k by simp only [cfDen_def, hmat]
    induction k with
    | zero => simp [heq 0 le_rfl]
    | succ m ih =>
      rw [cfMat_succ, cfMat_succ, ih (fun i hi ↦ heq i (by omega)), heq (m + 1) le_rfl]
  constructor
  · rintro ⟨hn, heq⟩
    rw [← h_conv_congr heq, ← h_den_congr heq]
    by_cases hrem : cfRem α n = 0
    · have hα := cfConv_cfPartialQuot_of_cfRem_eq_zero hn hrem
      rw [show α - cfConv (cfPartialQuot α) n = 0 from sub_eq_zero.mpr hα, infAbs_zero]
      exact sq_pos_of_pos (inv_pos.mpr
        (infAbs_pos_of_ne_zero h2 (mt polyAtInf_eq_zero_iff.mp (cfDen_ne_zero_of_isCfIndex hn))))
    · have hn1 : IsCfIndex α (n + 1) := (isCfIndex_succ_iff α n).mpr hrem
      rw [infAbs_sub_cfConv_cfPartialQuot hn1, sq, mul_inv]
      have hqn_pos : 0 < infAbs (2 : ℝ) (polyAtInf (cfDen (cfPartialQuot α) n)) :=
        infAbs_pos_of_ne_zero h2 (mt polyAtInf_eq_zero_iff.mp (cfDen_ne_zero_of_isCfIndex hn))
      refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr hqn_pos)
      refine inv_lt_inv₀
        (infAbs_pos_of_ne_zero h2 (mt polyAtInf_eq_zero_iff.mp (cfDen_ne_zero_of_isCfIndex hn1)))
        hqn_pos |>.mpr ?_
      rw [infAbs_polyAtInf (cfDen_ne_zero_of_isCfIndex hn),
        infAbs_polyAtInf (cfDen_ne_zero_of_isCfIndex hn1),
        natDegree_cfDen_succ_of_isCfIndex hn1]
      have ha_pos := one_le_natDegree_cfPartialQuot (by omega : 1 ≤ n + 1) hn1
      exact pow_lt_pow_right₀ h2 (by omega)
  · intro hlt
    let b' : ℕ → Polynomial K := fun i ↦ if i ≤ n then b i else Polynomial.X
    have hb' : ∀ i ≥ 1, 1 ≤ (b' i).natDegree := by
      intro i hi
      dsimp only [b']
      split_ifs with hle
      · exact hb i hi hle
      · simp
    have h_prefix : ∀ i ≤ n, b' i = b i := fun i hi ↦ ite_eq_left hi
    have hqn_ne : cfDen b n ≠ 0 := by
      rw [← h_den_congr h_prefix]
      exact cfDen_ne_zero hb' n
    rw [cfConv_def] at hlt
    obtain ⟨m, hm, hconv_eq⟩ := legendre_cfConv_of_infAbs_sub_lt α hqn_ne hlt
    let a' : ℕ → Polynomial K := fun i ↦ if i ≤ m then cfPartialQuot α i else Polynomial.X
    have ha' : ∀ i ≥ 1, 1 ≤ (a' i).natDegree := by
      intro i hi
      dsimp only [a']
      split_ifs with hle
      · exact one_le_natDegree_cfPartialQuot hi (hm.anti hle)
      · simp
    have h_aprefix : ∀ i ≤ m, a' i = cfPartialQuot α i := fun i hi ↦ ite_eq_left hi
    have h_unique : ∀ {a₁ a₂ : ℕ → Polynomial K} {m₁ m₂ : ℕ},
        (∀ i ≥ 1, 1 ≤ (a₁ i).natDegree) → (∀ i ≥ 1, 1 ≤ (a₂ i).natDegree) →
        cfConv a₁ m₁ = cfConv a₂ m₂ → m₁ = m₂ ∧ ∀ i ≤ m₁, a₁ i = a₂ i := by
      intro a₁ a₂ m₁
      induction m₁ generalizing a₁ a₂ with
      | zero =>
        intro m₂ ha₁ ha₂ heq
        cases m₂ with
        | zero =>
          rw [cfConv_zero, cfConv_zero] at heq
          exact ⟨rfl, fun i hi ↦ by
            have := Nat.eq_zero_of_le_zero hi; subst this; exact polyAtInf_injective heq⟩
        | succ k =>
          exfalso
          have h0 : infFracAbs (2 : ℝ) (cfConv a₁ 0) = 0 := by
            rw [cfConv_zero, infFracAbs_polyAtInf]
          have hpos := infFracAbs_cfConv_succ_pos ha₂ k
          rw [heq] at h0; linarith
      | succ k ih =>
        intro m₂ ha₁ ha₂ heq
        cases m₂ with
        | zero =>
          exfalso
          have h0 : infFracAbs (2 : ℝ) (cfConv a₂ 0) = 0 := by
            rw [cfConv_zero, infFracAbs_polyAtInf]
          have hpos := infFracAbs_cfConv_succ_pos ha₁ k
          rw [← heq] at h0; linarith
        | succ l =>
          have ha0 : a₁ 0 = a₂ 0 := by
            rw [← polyPartAtInf_cfConv_succ ha₁ k, ← polyPartAtInf_cfConv_succ ha₂ l, heq]
          rw [cfConv_shift_eq ha₁, cfConv_shift_eq ha₂, ha0] at heq
          have hinv_eq : (cfConv (fun j ↦ a₁ (j + 1)) k)⁻¹ =
              (cfConv (fun j ↦ a₂ (j + 1)) l)⁻¹ := add_left_cancel heq
          have hshift_eq : cfConv (fun j ↦ a₁ (j + 1)) k = cfConv (fun j ↦ a₂ (j + 1)) l :=
            inv_injective hinv_eq
          obtain ⟨hkl, htail⟩ := ih
            (fun j hj ↦ ha₁ (j + 1) (by omega)) (fun j hj ↦ ha₂ (j + 1) (by omega)) hshift_eq
          refine ⟨by omega, fun i hi ↦ ?_⟩
          cases i with
          | zero => exact ha0
          | succ j => exact htail j (by omega)
    have hconv_eq' : cfConv a' m = cfConv b' n := by
      rw [h_conv_congr h_aprefix, h_conv_congr h_prefix, cfConv_def b, hconv_eq]
    obtain ⟨hmn, heq_all⟩ := h_unique ha' hb' hconv_eq'
    subst hmn
    refine ⟨hm, fun i hi ↦ ?_⟩
    have := heq_all i hi
    rwa [h_aprefix i hi, h_prefix i hi] at this

end RemainderAndLegendre

end LaurentSeries
