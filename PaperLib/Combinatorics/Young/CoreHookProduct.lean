module

public import PaperLib.Combinatorics.Young.Abacus

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Zero-Sum Core Charges and Han's Hook–Vandermonde Identity

This module establishes the zero-sum runner charge parametrization of $t$-core Young diagrams and
Han's hook–Vandermonde evaluation of the shifted Nekrasov–Okounkov hook product at $z = t^2$:

1. **Zero-sum runner charges and $t$-core bijection**: `YoungDiagram.coreZeroSumCharge` normalizes
   `YoungDiagram.pAbacusCharge` by cyclically shifting runner indices so that $\bot$ carries the
   all-zero vector and every diagram satisfies $\sum_{s = 0}^{t - 1} d_s = 0$
   (`YoungDiagram.sum_coreZeroSumCharge`). For $t$-cores and $K \ge \mu'_0 + 1$, the $(K t)$-padded
   $\beta$-set decomposes into flushed residue progressions of lengths $n_s = K + d_s \ge 1$
   (`YoungDiagram.image_betaNumber_eq_biUnion_coreZeroSumCharge`), yielding the canonical
   equivalence `YoungDiagram.coreZeroSumEquiv` between $t$-core Young diagrams and zero-sum integer
   $t$-tuples together with the exact quadratic cell-weight formula
   `YoungDiagram.card_eq_sum_coreZeroSumCharge`.
2. **Hook–Vandermonde evaluation at $z = t^2$**: via the polynomial row-hook factorization in
   $\mathbb{Q}[X]$ and telescoping runner-step induction on flushed $\beta$-sets,
   `YoungDiagram.prod_one_sub_sq_div_hookLength_sq_of_not_isCore`,
   `YoungDiagram.prod_one_sub_sq_div_hookLength_sq_of_isCore`, and
   `YoungDiagram.prod_one_sub_sq_div_hookLength_sq` evaluate
   $\prod_{c \in \mu} (1 - t^2 / h_\mu(c)^2)$ over $\mathbb{Q}$ and any characteristic-zero field,
   vanishing outside $t$-cores and factoring into the shifted Vandermonde ratio on $t$-cores.

## Main declarations

- `YoungDiagram.coreZeroSumCharge`, `YoungDiagram.coreZeroSumCharge_bot`,
  `YoungDiagram.sum_coreZeroSumCharge`, `YoungDiagram.one_le_add_coreZeroSumCharge`,
  `YoungDiagram.image_betaNumber_eq_biUnion_coreZeroSumCharge`: zero-sum runner charge vector and
  flushed bounded $\beta$-set decomposition of $t$-cores.
- `YoungDiagram.coreZeroSumEquiv`, `YoungDiagram.card_eq_sum_coreZeroSumCharge`: canonical
  equivalence between $t$-core Young diagrams and zero-sum integer $t$-tuples, and exact quadratic
  weight identity $|\mu| = \sum_{s = 0}^{t - 1} \bigl(t \cdot d_s (d_s - 1) / 2 + s d_s\bigr)$.
- `YoungDiagram.prod_one_sub_sq_div_hookLength_sq_of_not_isCore`,
  `YoungDiagram.prod_one_sub_sq_div_hookLength_sq_of_isCore`,
  `YoungDiagram.prod_one_sub_sq_div_hookLength_sq`,
  `YoungDiagram.prod_one_sub_sq_div_hookLength_sq_rat`: Han's hook–Vandermonde evaluation of
  $\prod_{c \in \mu} (1 - t^2 / h_\mu(c)^2)$ over $\mathbb{Q}$ and arbitrary characteristic-zero
  fields, accompanied by concrete core and non-core witnesses.

## References

* Alexander Berkovich, Aritram Dhar, *Finite analogs of partition bias related to hook length
  two and a variant of Sylvester's map*, arXiv:2503.17571 (2025) (source licensed under CC BY
  4.0).
-/

public section

open scoped BigOperators

namespace YoungDiagram

/-! ### Zero-sum runner charges, flushed $\beta$-sets, and $t$-core bijection -/

/-- The **zero-sum $t$-runner charge vector** $d : \mathrm{Fin}\, t \to \mathbb{Z}$ of a Young
diagram `μ` (for $1 \le t$), obtained from `YoungDiagram.pAbacusCharge` by setting
$d_s = c_{s + 1} + 1$ for $s + 1 < t$ and $d_{t - 1} = c_0$ so that $\bot$ carries $0$ and
$\sum_{s = 0}^{t - 1} d_s = 0$. -/
noncomputable def coreZeroSumCharge (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram) : Fin t → ℤ :=
  fun s ↦ if h : s.val + 1 < t then μ.pAbacusCharge t ht ⟨s.val + 1, h⟩ + 1
    else μ.pAbacusCharge t ht ⟨0, ht⟩

/-- Definitional formula for `YoungDiagram.coreZeroSumCharge`. -/
theorem coreZeroSumCharge_def (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram) :
    μ.coreZeroSumCharge t ht = fun s ↦
      if h : s.val + 1 < t then μ.pAbacusCharge t ht ⟨s.val + 1, h⟩ + 1
      else μ.pAbacusCharge t ht ⟨0, ht⟩ := by rfl

/-- Coordinate evaluation of `YoungDiagram.coreZeroSumCharge`. -/
@[grind =]
theorem coreZeroSumCharge_apply (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram) (s : Fin t) :
    μ.coreZeroSumCharge t ht s =
      if h : s.val + 1 < t then μ.pAbacusCharge t ht ⟨s.val + 1, h⟩ + 1
      else μ.pAbacusCharge t ht ⟨0, ht⟩ := by rfl

/-- For $s + 1 < t$, entry $s$ of `YoungDiagram.coreZeroSumCharge` equals $c_{s + 1} + 1$. -/
theorem coreZeroSumCharge_of_add_one_lt {t : ℕ} (ht : 1 ≤ t) (μ : YoungDiagram) {s : Fin t}
    (hs : s.val + 1 < t) :
    μ.coreZeroSumCharge t ht s = μ.pAbacusCharge t ht ⟨s.val + 1, hs⟩ + 1 := by
  rw [coreZeroSumCharge_apply, dite_eq_left hs]

/-- At the last runner $s + 1 = t$, `YoungDiagram.coreZeroSumCharge` equals $c_0$. -/
theorem coreZeroSumCharge_of_add_one_eq {t : ℕ} (ht : 1 ≤ t) (μ : YoungDiagram) {s : Fin t}
    (hs : s.val + 1 = t) :
    μ.coreZeroSumCharge t ht s = μ.pAbacusCharge t ht ⟨0, ht⟩ := by
  rw [coreZeroSumCharge_apply, dite_eq_right (by omega)]

private def chargeOfZeroSum (t : ℕ) (ht : 1 ≤ t) (d : Fin t → ℤ) : Fin t → ℤ :=
  fun r ↦ if r.val = 0 then d ⟨t - 1, by omega⟩ else d ⟨r.val - 1, by omega⟩ - 1

private theorem chargeOfZeroSum_coreZeroSumCharge {t : ℕ} (ht : 1 ≤ t) (μ : YoungDiagram) :
    chargeOfZeroSum t ht (μ.coreZeroSumCharge t ht) = μ.pAbacusCharge t ht := by
  ext r
  by_cases hr : r.val = 0
  · simp only [chargeOfZeroSum, hr, ↓reduceIte]
    rw [coreZeroSumCharge_of_add_one_eq ht μ (by dsimp only; omega)]
    exact congrArg _ (Fin.ext hr.symm)
  · simp only [chargeOfZeroSum, hr, ↓reduceIte]
    have hlt : (⟨r.val - 1, by omega⟩ : Fin t).val + 1 < t := by dsimp only; have := r.isLt; omega
    rw [coreZeroSumCharge_of_add_one_lt ht μ hlt]
    have hr_eq : (⟨(⟨r.val - 1, by omega⟩ : Fin t).val + 1, hlt⟩ : Fin t) = r :=
      Fin.ext (by dsimp only; omega)
    rw [hr_eq]; ring

private theorem coreZeroSumCharge_eq_iff_pAbacusCharge {t : ℕ} (ht : 1 ≤ t) (μ : YoungDiagram)
    (d : Fin t → ℤ) :
    μ.coreZeroSumCharge t ht = d ↔ μ.pAbacusCharge t ht = chargeOfZeroSum t ht d := by
  refine ⟨fun h ↦ h ▸ (chargeOfZeroSum_coreZeroSumCharge ht μ).symm, fun h ↦ ?_⟩
  ext s
  by_cases hlt : s.val + 1 < t
  · rw [coreZeroSumCharge_of_add_one_lt ht μ hlt, h]
    have hne : (⟨s.val + 1, hlt⟩ : Fin t).val ≠ 0 := by dsimp only; omega
    simp only [chargeOfZeroSum, hne, ↓reduceIte]
    have hs : (⟨(⟨s.val + 1, hlt⟩ : Fin t).val - 1, by omega⟩ : Fin t) = s :=
      Fin.ext (by dsimp only; omega)
    rw [hs]; ring
  · rw [coreZeroSumCharge_of_add_one_eq ht μ (by have := s.isLt; omega), h]
    simp only [chargeOfZeroSum, ↓reduceIte]
    exact congrArg _ (Fin.ext (by dsimp only; have := s.isLt; omega))

private theorem pAbacusCharge_bot {t : ℕ} (ht : 1 ≤ t) (r : Fin t) :
    (⊥ : YoungDiagram).pAbacusCharge t ht r = if r.val = 0 then 0 else -1 := by
  have hrun : (⊥ : YoungDiagram).abacusRunner t r.val =
      (⊥ : YoungDiagram).shiftedBetaSet (if r.val = 0 then 0 else -1) := by
    ext q
    rw [mem_abacusRunner_iff, shiftedBetaSet_bot, Set.mem_ofPred_eq]
    simp only [intBetaNumber_apply, rowLen_bot, Nat.cast_zero, zero_sub]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hq ↦ ?_⟩
    · split_ifs with hr0
      · nlinarith
      · by_contra! hq
        have := mul_nonneg (by omega : (0 : ℤ) ≤ t) (by omega : 0 ≤ q); omega
    · have hneg : (t : ℤ) * q + (r.val : ℤ) ≤ 0 := by
        split_ifs at hq with hr0
        · have := mul_nonpos_of_nonneg_of_nonpos (by omega : (0 : ℤ) ≤ t) hq; omega
        · have := mul_le_mul_of_nonneg_left hq (by omega : (0 : ℤ) ≤ t)
          have : (r.val : ℤ) < (t : ℤ) := by exact_mod_cast r.isLt
          linarith
      refine ⟨(-((t : ℤ) * q + (r.val : ℤ))).toNat, ?_⟩
      rw [Int.toNat_of_nonneg (by omega)]; ring
  exact (shiftedBetaSet_inj.mp
    ((abacusRunner_eq_shiftedBetaSet_bot_of_isCore t ht (isCore_bot t) r).symm.trans hrun)).1

/-- On the empty Young diagram $\bot$, `YoungDiagram.coreZeroSumCharge` is identically $0$. -/
@[simp, grind =]
theorem coreZeroSumCharge_bot {t : ℕ} (ht : 1 ≤ t) :
    (⊥ : YoungDiagram).coreZeroSumCharge t ht = 0 := by
  ext s
  rw [coreZeroSumCharge_apply, Pi.zero_apply]
  split_ifs with hs <;> [rw [pAbacusCharge_bot ht ⟨s.val +
      1, hs⟩]; rw [pAbacusCharge_bot ht ⟨0, ht⟩]]
    <;> simp

/-- A Young diagram and its $t$-core under `YoungDiagram.pCoreQuotientEquiv` share the same
`YoungDiagram.coreZeroSumCharge`. -/
@[simp, grind =]
theorem coreZeroSumCharge_pCoreQuotientEquiv_fst {t : ℕ} (ht : 1 ≤ t) (μ : YoungDiagram) :
    ((pCoreQuotientEquiv t ht μ).1 : YoungDiagram).coreZeroSumCharge t ht =
      μ.coreZeroSumCharge t ht := by
  have hc : ((pCoreQuotientEquiv t ht μ).1 : YoungDiagram).pAbacusCharge t ht =
      μ.pAbacusCharge t ht := funext fun r ↦
    (shiftedBetaSet_inj.mp
      ((abacusRunner_eq_shiftedBetaSet_bot_of_isCore t ht
          (pCoreQuotientEquiv t ht μ).1.property r).symm
        |>.trans (abacusRunner_pCoreQuotientEquiv_fst_eq_shiftedBetaSet_bot t ht μ r))).1
  ext s; simp only [coreZeroSumCharge_apply, hc]

private def flushedSet (t : ℕ) (n : Fin t → ℕ) : Finset ℕ :=
  Finset.univ.biUnion fun s : Fin t ↦ (Finset.range (n s)).image fun a ↦ s.val + a * t

private theorem pairwiseDisjoint_flushedSet (t : ℕ) (n : Fin t → ℕ) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin t)) : Set (Fin t))
      (fun s ↦ (Finset.range (n s)).image fun a ↦ s.val + a * t) := by
  intro s₁ _ s₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro x hx₁ hx₂
  rcases Finset.mem_image.mp hx₁ with ⟨a₁, _, rfl⟩
  rcases Finset.mem_image.mp hx₂ with ⟨a₂, _, hEq⟩
  have hm₁ : (s₁.val + a₁ * t) % t = s₁.val := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s₁.isLt]
  have hm₂ : (s₂.val + a₂ * t) % t = s₂.val := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s₂.isLt]
  exact hne (Fin.ext (by rw [← hm₁, ← hEq, hm₂]))

private theorem add_mul_injective {t : ℕ} (ht : 1 ≤ t) (s : ℕ) :
    Function.Injective (fun a : ℕ ↦ s + a * t) :=
  fun _ _ h ↦ Nat.eq_of_mul_eq_mul_right ht (Nat.add_left_cancel h)

private theorem add_mul_mem_flushedSet_iff {t : ℕ} {n : Fin t → ℕ} (s : Fin t) (a : ℕ) :
    s.val + a * t ∈ flushedSet t n ↔ a < n s := by
  have ht : 1 ≤ t := Nat.one_le_of_lt s.isLt
  simp only [flushedSet, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_range]
  refine ⟨fun ⟨s', a', ha', hEq⟩ ↦ ?_, fun ha ↦ ⟨s, a, ha, rfl⟩⟩
  have hm₁ : (s'.val + a' * t) % t = s'.val := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s'.isLt]
  have hm₂ : (s.val + a * t) % t = s.val := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s.isLt]
  obtain rfl : s = s' := Fin.ext (by rw [← hm₂, ← hEq, hm₁])
  obtain rfl : a = a' := add_mul_injective ht s.val hEq.symm
  exact ha'

private theorem card_flushedSet {t : ℕ} (ht : 1 ≤ t) (n : Fin t → ℕ) :
    (flushedSet t n).card = ∑ s : Fin t, n s := by
  rw [flushedSet, Finset.card_biUnion (pairwiseDisjoint_flushedSet t n)]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [Finset.card_image_of_injective _ (add_mul_injective ht s.val), Finset.card_range]

private theorem sum_flushedSet {t : ℕ} (ht : 1 ≤ t) (n : Fin t → ℕ) :
    ∑ x ∈ flushedSet t n, x = ∑ s : Fin t, (s.val * n s + t * (n s).choose 2) := by
  rw [flushedSet, Finset.sum_biUnion (pairwiseDisjoint_flushedSet t n)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_image (fun _ _ _ _ h ↦ add_mul_injective ht s.val h),
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm (n s) s.val,
    ← Finset.sum_mul, Finset.sum_range_id, ← Nat.choose_two_right, mul_comm _ t]

private theorem mem_image_betaNumber_iff_intBetaNumber {μ : YoungDiagram} {r : ℕ}
    (hr : μ.colLen 0 ≤ r) (b : ℕ) :
    b ∈ (Finset.range r).image (μ.betaNumber r) ↔
      (b : ℤ) - (r : ℤ) + 1 ∈ Set.range μ.intBetaNumber := by
  simp only [Finset.mem_image, Finset.mem_range, Set.mem_range]
  refine ⟨fun ⟨i, hi, hEq⟩ ↦ ⟨i, by have := μ.betaNumber_eq_intBetaNumber_add hi; omega⟩,
    fun ⟨i, hi⟩ ↦ ?_⟩
  have hir : i < r := by
    by_contra! hge; rw [μ.intBetaNumber_eq_neg_of_colLen_le (hr.trans hge)] at hi; omega
  exact ⟨i, hir, by have := μ.betaNumber_eq_intBetaNumber_add hir; omega⟩

private theorem add_mul_mem_image_betaNumber_iff_coreZeroSumCharge {t K : ℕ} (ht : 1 ≤ t)
    {μ : YoungDiagram} (hμ : μ.IsCore t) (hK : μ.colLen 0 + 1 ≤ K) (s : Fin t) (a : ℕ) :
    s.val + a * t ∈ (Finset.range (K * t)).image (μ.betaNumber (K * t)) ↔
      (a : ℤ) < (K : ℤ) + μ.coreZeroSumCharge t ht s := by
  have hr : μ.colLen 0 ≤ K * t := by nlinarith
  rw [mem_image_betaNumber_iff_intBetaNumber hr, coreZeroSumCharge_apply]
  split_ifs with hs
  · have hrun := abacusRunner_eq_shiftedBetaSet_bot_of_isCore t ht hμ ⟨s.val + 1, hs⟩
    have hmem : (a : ℤ) - (K : ℤ) ∈ μ.abacusRunner t (s.val + 1) ↔
        (a : ℤ) - (K : ℤ) ≤ μ.pAbacusCharge t ht ⟨s.val + 1, hs⟩ := by
      rw [hrun, shiftedBetaSet_bot, Set.mem_ofPred_eq]
    rw [mem_abacusRunner_iff] at hmem
    have heq : ((s.val + a * t : ℕ) : ℤ) - ((K * t : ℕ) : ℤ) + 1 =
        (t : ℤ) * ((a : ℤ) - (K : ℤ)) + ((s.val + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [heq, Set.mem_range]
    exact ⟨fun h ↦ by have := hmem.mp h; omega, fun h ↦ hmem.mpr (by omega)⟩
  · have hst : (s.val : ℤ) + 1 = (t : ℤ) := by
      exact_mod_cast (show s.val + 1 = t by have := s.isLt; omega)
    have hrun := abacusRunner_eq_shiftedBetaSet_bot_of_isCore t ht hμ ⟨0, ht⟩
    have hmem : (a : ℤ) - (K : ℤ) + 1 ∈ μ.abacusRunner t 0 ↔
        (a : ℤ) - (K : ℤ) + 1 ≤ μ.pAbacusCharge t ht ⟨0, ht⟩ := by
      rw [hrun, shiftedBetaSet_bot, Set.mem_ofPred_eq]
    rw [mem_abacusRunner_iff] at hmem
    have heq : ((s.val + a * t : ℕ) : ℤ) - ((K * t : ℕ) : ℤ) + 1 =
        (t : ℤ) * ((a : ℤ) - (K : ℤ) + 1) + (0 : ℕ) := by push_cast; linarith
    rw [heq, Set.mem_range]
    exact ⟨fun h ↦ by have := hmem.mp h; omega, fun h ↦ hmem.mpr (by omega)⟩

/-- For every $1 \le t$, every $t$-core `μ`, and every $K \ge \mu'_0 + 1$, each runner length
$K + d_s$ is at least $1$. -/
theorem one_le_add_coreZeroSumCharge {t K : ℕ} (ht : 1 ≤ t) {μ : YoungDiagram} (hμ : μ.IsCore t)
    (hK : μ.colLen 0 + 1 ≤ K) (s : Fin t) :
    1 ≤ (K : ℤ) + μ.coreZeroSumCharge t ht s := by
  have hs_mem : s.val + 0 * t ∈ (Finset.range (K * t)).image (μ.betaNumber (K * t)) := by
    rw [Finset.mem_image]
    have hKt : s.val < K * t := lt_of_lt_of_le s.isLt (by nlinarith)
    refine ⟨K * t - 1 - s.val, Finset.mem_range.mpr (by omega), ?_⟩
    have hcol : μ.colLen 0 ≤ K * t - 1 - s.val := by
      have := Nat.le_mul_of_pos_right (K - 1) ht
      have : K * t - t = (K - 1) * t := by rw [Nat.sub_mul, one_mul]
      have := s.isLt; omega
    rw [betaNumber_def, rowLen_eq_zero_iff.mpr hcol]; omega
  have hlt := (add_mul_mem_image_betaNumber_iff_coreZeroSumCharge ht hμ hK s 0).mp hs_mem
  omega

/-- **Flushed bounded $\beta$-set decomposition of $t$-cores**: for $1 \le t$, a $t$-core `μ`, and
$K \ge \mu'_0 + 1$, the $(K t)$-bounded $\beta$-set decomposes as the union over
$s \in \mathrm{Fin}\, t$ of $\{s + a t \mid 0 \le a < K + d_s\}$. -/
theorem image_betaNumber_eq_biUnion_coreZeroSumCharge {t K : ℕ} (ht : 1 ≤ t) {μ : YoungDiagram}
    (hμ : μ.IsCore t) (hK : μ.colLen 0 + 1 ≤ K) :
    (Finset.range (K * t)).image (μ.betaNumber (K * t)) =
      Finset.univ.biUnion fun s : Fin t ↦
        (Finset.range ((K : ℤ) + μ.coreZeroSumCharge t ht s).toNat).image fun a ↦ s.val +
            a * t := by
  change _ = flushedSet t (fun s ↦ ((K : ℤ) + μ.coreZeroSumCharge t ht s).toNat)
  ext x
  let s : Fin t := ⟨x % t, Nat.mod_lt x ht⟩
  have hx : s.val + (x / t) * t = x := by
    dsimp only [s]; rw [mul_comm, add_comm]; exact Nat.div_add_mod x t
  rw [← hx, add_mul_mem_image_betaNumber_iff_coreZeroSumCharge ht hμ hK s (x / t),
    add_mul_mem_flushedSet_iff s (x / t)]
  have := one_le_add_coreZeroSumCharge ht hμ hK s; omega

/-- The residue-class progressions $\{s + a t \mid 0 \le a < K + d_s\}$ in
`YoungDiagram.image_betaNumber_eq_biUnion_coreZeroSumCharge` are pairwise disjoint across
$s \in \mathrm{Fin}\, t$. -/
theorem pairwiseDisjoint_image_coreZeroSumCharge {t : ℕ} (ht : 1 ≤ t) (K : ℕ) (μ : YoungDiagram) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin t)) : Set (Fin t))
      (fun s ↦
        (Finset.range ((K : ℤ) + μ.coreZeroSumCharge t ht s).toNat).image fun a ↦ s.val + a * t) :=
  pairwiseDisjoint_flushedSet t _

/-- **Zero-sum identity for `YoungDiagram.coreZeroSumCharge`**: for every $1 \le t$ and every Young
diagram `μ`, $\sum_{s = 0}^{t - 1} d_s(\mu) = 0$. -/
@[simp, grind =]
theorem sum_coreZeroSumCharge {t : ℕ} (ht : 1 ≤ t) (μ : YoungDiagram) :
    ∑ s : Fin t, μ.coreZeroSumCharge t ht s = 0 := by
  rw [← coreZeroSumCharge_pCoreQuotientEquiv_fst ht μ]
  generalize (pCoreQuotientEquiv t ht μ).1 = μ₀
  let K : ℕ := μ₀.val.colLen 0 + 1
  have hK : μ₀.val.colLen 0 + 1 ≤ K := le_rfl
  have himg := image_betaNumber_eq_biUnion_coreZeroSumCharge ht μ₀.property hK
  have heq_nat : K * t = ∑ s : Fin t, ((K : ℤ) + μ₀.val.coreZeroSumCharge t ht s).toNat := by
    calc K * t = ((Finset.range (K * t)).image (μ₀.val.betaNumber (K * t))).card := by
          rw [← paddedBetaSet_def, card_paddedBetaSet]
      _ = _ := by rw [himg]; exact card_flushedSet ht _
  have heq_int : ((K * t : ℕ) : ℤ) =
      ∑ s : Fin t, (((K : ℤ) + μ₀.val.coreZeroSumCharge t ht s).toNat : ℤ) := by
    exact_mod_cast heq_nat
  have htoNat : ∀ s : Fin t, (((K : ℤ) + μ₀.val.coreZeroSumCharge t ht s).toNat : ℤ) =
      (K : ℤ) + μ₀.val.coreZeroSumCharge t ht s := fun s ↦ by
    have := one_le_add_coreZeroSumCharge ht μ₀.property hK s; omega
  simp_rw [htoNat] at heq_int
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at heq_int
  push_cast at heq_int; linarith

private theorem colLen_zero_ofBetaSet_le (B : Finset ℕ) :
    (ofBetaSet B).colLen 0 ≤ B.card := by
  rw [ofBetaSet_def]; exact colLen_zero_ofRowLensFin_le _ _

private theorem paddedBetaSet_ofBetaSet (B : Finset ℕ) :
    (ofBetaSet B).paddedBetaSet B.card = B := by
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [card_paddedBetaSet])
  rcases mem_paddedBetaSet_iff.mp hx with ⟨r, hr, rfl⟩
  rw [betaNumber_def, rowLen_ofBetaSet_lt B hr]
  have hle : B.card - 1 - r ≤ betaDescElem B ⟨r, hr⟩ := le_betaDescElem B ⟨r, hr⟩
  rw [show betaDescElem B ⟨r, hr⟩ - (B.card - 1 - r) + (B.card - 1 - r) =
    betaDescElem B ⟨r, hr⟩ by omega]
  exact betaDescElem_mem B ⟨r, hr⟩

private theorem mem_abacusRunner_of_flushedSet {t K : ℕ} (ht : 1 ≤ t) {n : Fin t → ℕ}
    {μ₀ : YoungDiagram} (hcol : μ₀.colLen 0 ≤ K * t)
    (himg : (Finset.range (K * t)).image (μ₀.betaNumber (K * t)) = flushedSet t n)
    (hn_pos : ∀ s, 1 ≤ n s) (s : Fin t) (r_val : ℕ) (δ : ℤ)
    (hr_eq : ∀ q : ℤ, (t : ℤ) * q + (r_val : ℤ) + ((K * t : ℕ) : ℤ) - 1 =
      (s.val : ℤ) + (q + (K : ℤ) - δ) * (t : ℤ)) (q : ℤ) :
    q ∈ μ₀.abacusRunner t r_val ↔ q ≤ (n s : ℤ) - (K : ℤ) + δ - 1 := by
  rw [mem_abacusRunner_iff, ← Set.mem_range]
  by_cases hq : q + (K : ℤ) - δ < 0
  · refine ⟨fun _ ↦ by have := hn_pos s; omega, fun _ ↦ ?_⟩
    have hmul :=
      mul_le_mul_of_nonneg_right (by omega : q + (K : ℤ) - δ ≤ -1) (by omega : (0 : ℤ) ≤ t)
    have hlt : (s.val : ℤ) < (t : ℤ) := by exact_mod_cast s.isLt
    have hneg : (t : ℤ) * q + (r_val : ℤ) + ((K * t : ℕ) : ℤ) - 1 < 0 := by linarith [hr_eq q]
    refine ⟨(-((t : ℤ) * q + (r_val : ℤ))).toNat, ?_⟩
    rw [μ₀.intBetaNumber_eq_neg_of_colLen_le (by omega), Int.toNat_of_nonneg (by omega), neg_neg]
  · let a : ℕ := (q + (K : ℤ) - δ).toNat
    have ha : (a : ℤ) = q + (K : ℤ) - δ := by dsimp only [a]; omega
    have heq : (t : ℤ) * q + (r_val : ℤ) = ((s.val + a * t : ℕ) : ℤ) - ((K * t : ℕ) : ℤ) + 1 := by
      have hreq := hr_eq q; push_cast at hreq ⊢; rw [ha]; linarith
    rw [heq, ← mem_image_betaNumber_iff_intBetaNumber hcol, himg, add_mul_mem_flushedSet_iff s a]
    omega

private theorem exists_isCore_coreZeroSumCharge_eq {t : ℕ} (ht : 1 ≤ t) (d : Fin t → ℤ)
    (hd : ∑ s : Fin t, d s = 0) :
    ∃ μ₀ : {μ : YoungDiagram // μ.IsCore t}, μ₀.val.coreZeroSumCharge t ht = d := by
  let K : ℕ := 1 + ∑ s : Fin t, (-d s).toNat
  have hK_pos : ∀ s : Fin t, 1 ≤ (K : ℤ) + d s := fun s ↦ by
    have hle := Finset.single_le_sum (f := fun u : Fin t ↦ (-d u).toNat)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)
    dsimp only [K]; omega
  let n : Fin t → ℕ := fun s ↦ ((K : ℤ) + d s).toNat
  have hn_pos : ∀ s : Fin t, 1 ≤ n s := fun s ↦ by dsimp only [n]; have := hK_pos s; omega
  have hn_int : ∀ s : Fin t, (n s : ℤ) = (K : ℤ) + d s := fun s ↦ by
    dsimp only [n]; have := hK_pos s; omega
  let B := flushedSet t n
  have hB_card : B.card = K * t := by
    have hz : ((B.card : ℕ) : ℤ) = ((K * t : ℕ) : ℤ) := by
      rw [card_flushedSet ht n, Nat.cast_sum]; simp_rw [hn_int]
      rw [Finset.sum_add_distrib, hd, add_zero, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    exact_mod_cast hz
  let μ₀ := ofBetaSet B
  have hcol : μ₀.colLen 0 ≤ K * t := hB_card ▸ colLen_zero_ofBetaSet_le B
  have himg : (Finset.range (K * t)).image (μ₀.betaNumber (K * t)) = B := by
    rw [← paddedBetaSet_def, ← hB_card, paddedBetaSet_ofBetaSet]
  have hrun : ∀ r : Fin t, μ₀.abacusRunner t r.val =
      (⊥ : YoungDiagram).shiftedBetaSet (chargeOfZeroSum t ht d r) := fun r ↦ by
    ext q
    rw [shiftedBetaSet_bot]
    by_cases hr0 : r.val = 0
    · simp only [chargeOfZeroSum, hr0, ↓reduceIte, Set.mem_ofPred_eq]
      have hns := hn_int ⟨t - 1, by omega⟩
      exact (mem_abacusRunner_of_flushedSet ht hcol himg hn_pos ⟨t - 1, by omega⟩ 0 1 (fun q' ↦ by
        have : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
        dsimp only; push_cast; linarith) q).trans (by omega)
    · simp only [chargeOfZeroSum, hr0, ↓reduceIte, Set.mem_ofPred_eq]
      have hns := hn_int ⟨r.val - 1, by have := r.isLt; omega⟩
      exact (mem_abacusRunner_of_flushedSet ht hcol himg hn_pos
        ⟨r.val - 1, by have := r.isLt; omega⟩ r.val 0 (fun q' ↦ by
          have : ((r.val - 1 : ℕ) : ℤ) = (r.val : ℤ) - 1 := by omega
          dsimp only; push_cast; linarith) q).trans (by omega)
  have hcore : μ₀.IsCore t := (μ₀.isCore_iff_abacusRunner_pred_mem ht).mpr fun r hr q hq ↦ by
    rw [hrun ⟨r, hr⟩, shiftedBetaSet_bot, Set.mem_ofPred_eq] at hq ⊢; omega
  refine ⟨⟨μ₀, hcore⟩, (coreZeroSumCharge_eq_iff_pAbacusCharge ht μ₀ d).mpr (funext fun r ↦ ?_)⟩
  exact (shiftedBetaSet_inj.mp
    ((abacusRunner_eq_shiftedBetaSet_bot_of_isCore t ht hcore r).symm.trans (hrun r))).1

private theorem bijective_coreZeroSumCharge {t : ℕ} (ht : 1 ≤ t) :
    Function.Bijective
      (fun μ : {μ : YoungDiagram // μ.IsCore t} ↦
        (⟨μ.val.coreZeroSumCharge t ht, sum_coreZeroSumCharge ht μ.val⟩ :
          {d : Fin t → ℤ // ∑ s : Fin t, d s = 0})) := by
  refine ⟨fun μ₁ μ₂ h ↦ ?_, fun ⟨d, hd⟩ ↦ ?_⟩
  · have hd_eq : μ₁.val.coreZeroSumCharge t ht = μ₂.val.coreZeroSumCharge t ht :=
      Subtype.ext_iff.mp h
    have hc_eq : μ₁.val.pAbacusCharge t ht = μ₂.val.pAbacusCharge t ht := by
      rw [← chargeOfZeroSum_coreZeroSumCharge ht μ₁.val, ← chargeOfZeroSum_coreZeroSumCharge ht
          μ₂.val,
        hd_eq]
    have hβ_eq : μ₁.val.shiftedBetaSet 0 = μ₂.val.shiftedBetaSet 0 := by
      rw [← Abacus.interleaveRunners_abacusRunner ht μ₁.val,
        ← Abacus.interleaveRunners_abacusRunner ht μ₂.val]
      refine congrArg (Abacus.interleaveRunners t) (funext fun r ↦ ?_)
      rw [abacusRunner_eq_shiftedBetaSet_bot_of_isCore t ht μ₁.property r,
        abacusRunner_eq_shiftedBetaSet_bot_of_isCore t ht μ₂.property r, hc_eq]
    exact Subtype.ext (shiftedBetaSet_inj.mp hβ_eq).2
  · obtain ⟨μ₀, hμ₀⟩ := exists_isCore_coreZeroSumCharge_eq ht d hd
    exact ⟨μ₀, Subtype.ext hμ₀⟩

/-- **Canonical equivalence between $t$-core Young diagrams and zero-sum integer $t$-tuples**
(for $1 \le t$), sending $\mu \mapsto d(\mu)$ (`YoungDiagram.coreZeroSumCharge`). -/
noncomputable def coreZeroSumEquiv (t : ℕ) (ht : 1 ≤ t) :
    {μ : YoungDiagram // μ.IsCore t} ≃ {d : Fin t → ℤ // ∑ s : Fin t, d s = 0} :=
  Equiv.ofBijective
    (fun μ ↦ ⟨μ.val.coreZeroSumCharge t ht, sum_coreZeroSumCharge ht μ.val⟩)
    (bijective_coreZeroSumCharge ht)

/-- Forward evaluation of `YoungDiagram.coreZeroSumEquiv` recovers
`YoungDiagram.coreZeroSumCharge`. -/
@[simp, grind =]
theorem coe_coreZeroSumEquiv_apply (t : ℕ) (ht : 1 ≤ t)
    (μ : {μ : YoungDiagram // μ.IsCore t}) :
    (coreZeroSumEquiv t ht μ : Fin t → ℤ) = μ.val.coreZeroSumCharge t ht := by rfl

/-- Applying `YoungDiagram.coreZeroSumCharge` to the inverse of `YoungDiagram.coreZeroSumEquiv`
recovers the zero-sum tuple. -/
@[simp, grind =]
theorem coreZeroSumCharge_coreZeroSumEquiv_symm (t : ℕ) (ht : 1 ≤ t)
    (d : {d : Fin t → ℤ // ∑ s : Fin t, d s = 0}) :
    ((coreZeroSumEquiv t ht).symm d).val.coreZeroSumCharge t ht = d.val :=
  congrArg Subtype.val ((coreZeroSumEquiv t ht).apply_symm_apply d)

/-- `YoungDiagram.coreZeroSumEquiv` sends the empty $t$-core $\bot$ to the zero vector. -/
@[simp, grind =]
theorem coreZeroSumEquiv_bot (t : ℕ) (ht : 1 ≤ t) :
    coreZeroSumEquiv t ht ⟨⊥, isCore_bot t⟩ = ⟨0, Finset.sum_const_zero⟩ := by ext s; simp

/-- The inverse of `YoungDiagram.coreZeroSumEquiv` sends the zero vector to $\bot$. -/
@[simp, grind =]
theorem coreZeroSumEquiv_symm_zero (t : ℕ) (ht : 1 ≤ t) :
    (coreZeroSumEquiv t ht).symm ⟨0, Finset.sum_const_zero⟩ = ⟨⊥, isCore_bot t⟩ := by
  rw [Equiv.symm_apply_eq, coreZeroSumEquiv_bot]

private theorem two_mul_ediv_two_mul_sub_one (x : ℤ) :
    2 * (x * (x - 1) / 2) = x * (x - 1) := by
  rcases Int.emod_two_eq_zero_or_one x with h | h
  · obtain ⟨k, rfl⟩ : 2 ∣ x := Int.dvd_of_emod_eq_zero h
    rw [show 2 * k * (2 * k - 1) = 2 * (k * (2 * k - 1)) by ring,
      Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
  · obtain ⟨k, hk⟩ : 2 ∣ x - 1 := Int.dvd_of_emod_eq_zero (by omega)
    rw [show x = 2 * k + 1 by omega,
      show (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) by ring,
      Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]

private theorem two_mul_choose_two_int (m : ℕ) :
    2 * ((m.choose 2 : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
  have hdvd : 2 ∣ m * (m - 1) := by
    rcases m with _ | k
    · simp
    · rw [Nat.add_sub_cancel, mul_comm]; exact (Nat.even_mul_succ_self k).two_dvd
  have hint := congrArg (Nat.cast (R := ℤ))
    (Nat.choose_two_right m ▸ Nat.mul_div_cancel' hdvd : 2 * m.choose 2 = m * (m - 1))
  rcases m with _ | k <;> [simp; (push_cast at hint ⊢; linarith)]

/-- **Quadratic weight formula for $t$-core Young diagrams**: for $1 \le t$ and any $t$-core `μ`
with zero-sum charge vector $d = \mu.\mathrm{coreZeroSumCharge}\, t\, ht$,
$|\mu| = \sum_{s = 0}^{t - 1} \bigl(t \cdot d_s (d_s - 1) / 2 + s d_s\bigr)$. -/
theorem card_eq_sum_coreZeroSumCharge {t : ℕ} (ht : 1 ≤ t) {μ : YoungDiagram} (hμ : μ.IsCore t) :
    (μ.card : ℤ) =
      ∑ s : Fin t,
        ((t : ℤ) * (μ.coreZeroSumCharge t ht s * (μ.coreZeroSumCharge t ht s - 1) / 2) +
          (s.val : ℤ) * μ.coreZeroSumCharge t ht s) := by
  let d := μ.coreZeroSumCharge t ht
  let K : ℕ := μ.colLen 0 + 1
  let r : ℕ := K * t
  have hK : μ.colLen 0 + 1 ≤ K := le_rfl
  have hr : μ.colLen 0 ≤ r := by dsimp only [r]; nlinarith
  let n : Fin t → ℕ := fun s ↦ ((K : ℤ) + d s).toNat
  have hn_int : ∀ s : Fin t, (n s : ℤ) = (K : ℤ) + d s := fun s ↦ by
    dsimp only [n, d]; have := one_le_add_coreZeroSumCharge ht hμ hK s; omega
  have hB_eq : μ.paddedBetaSet r = flushedSet t n :=
    (paddedBetaSet_def μ r).trans (image_betaNumber_eq_biUnion_coreZeroSumCharge ht hμ hK)
  have hsum_eq : μ.card + r.choose 2 = ∑ s : Fin t, (s.val * n s + t * (n s).choose 2) := by
    have hinv := Finset.invCount_add_choose_two (μ.paddedBetaSet r)
    rw [invCount_paddedBetaSet hr, card_paddedBetaSet, hB_eq, sum_flushedSet ht n] at hinv
    exact hinv
  have h2 := congrArg ((2 : ℤ) * Nat.cast ·) hsum_eq
  push_cast at h2
  rw [mul_add, two_mul_choose_two_int r, Finset.mul_sum] at h2
  have hterm : ∀ s : Fin t,
      (2 : ℤ) * ((s.val : ℤ) * (n s : ℤ) + (t : ℤ) * ((n s).choose 2 : ℤ)) =
        ((t : ℤ) * (K : ℤ) * ((K : ℤ) - 1) + 2 * (K : ℤ) * (s.val : ℤ)) +
          2 * (t : ℤ) * (K : ℤ) * d s +
          2 * ((t : ℤ) * (d s * (d s - 1) / 2) + (s.val : ℤ) * d s) := fun s ↦ by
    have h2n : 2 * (((n s).choose 2 : ℕ) : ℤ) = ((K : ℤ) + d s) * ((K : ℤ) + d s - 1) := by
      rw [two_mul_choose_two_int (n s), hn_int s]
    have htd : (t : ℤ) * (d s * (d s - 1)) = 2 * ((t : ℤ) * (d s * (d s - 1) / 2)) := by
      calc (t : ℤ) * (d s * (d s - 1))
          = (t : ℤ) * (2 * (d s * (d s - 1) / 2)) := by rw [two_mul_ediv_two_mul_sub_one]
        _ = 2 * ((t : ℤ) * (d s * (d s - 1) / 2)) := by ring
    calc (2 : ℤ) * ((s.val : ℤ) * (n s : ℤ) + (t : ℤ) * ((n s).choose 2 : ℤ))
        = 2 * (s.val : ℤ) * ((K : ℤ) + d s) + (t : ℤ) * (2 * ((n s).choose 2 : ℤ)) := by
            rw [hn_int s]; ring
      _ = 2 * (s.val : ℤ) * ((K : ℤ) + d s) + (t : ℤ) * (((K : ℤ) + d s) * ((K : ℤ) +
          d s - 1)) := by
            rw [h2n]
      _ = ((t : ℤ) * (K : ℤ) * ((K : ℤ) - 1) + 2 * (K : ℤ) * (s.val : ℤ)) +
            2 * (t : ℤ) * (K : ℤ) * d s +
            ((t : ℤ) * (d s * (d s - 1)) + 2 * (s.val : ℤ) * d s) := by ring
      _ = ((t : ℤ) * (K : ℤ) * ((K : ℤ) - 1) + 2 * (K : ℤ) * (s.val : ℤ)) +
            2 * (t : ℤ) * (K : ℤ) * d s +
            2 * ((t : ℤ) * (d s * (d s - 1) / 2) + (s.val : ℤ) * d s) := by rw [htd]; ring
  simp_rw [hterm] at h2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    show ∑ s : Fin t, d s = 0 from sum_coreZeroSumCharge ht μ, mul_zero, add_zero] at h2
  have hfin_sum : ∑ s : Fin t, (2 * (K : ℤ) * (s.val : ℤ)) =
      (K : ℤ) * (t : ℤ) * ((t : ℤ) - 1) := by
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (i : ℤ)) t,
      ← Nat.cast_sum, Finset.sum_range_id, ← Nat.choose_two_right]
    calc 2 * (K : ℤ) * ((t.choose 2 : ℕ) : ℤ)
        = (K : ℤ) * (2 * ((t.choose 2 : ℕ) : ℤ)) := by ring
      _ = (K : ℤ) * ((t : ℤ) * ((t : ℤ) - 1)) := by rw [two_mul_choose_two_int t]
      _ = (K : ℤ) * (t : ℤ) * ((t : ℤ) - 1) := by ring
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hfin_sum, show (r : ℤ) = (K : ℤ) * (t : ℤ) by dsimp only [r]; push_cast; rfl]
    at h2
  dsimp only [d] at h2; linarith

/-! ### Hook–Vandermonde polynomial factorization and evaluation at $z = t^2$ -/

/-- If $1 \le t$ and `μ` is not a $t$-core, then `μ` contains a cell whose hook length is equal to
$t$. -/
theorem exists_mem_cells_hookLength_eq_of_not_isCore {t : ℕ} (ht : 1 ≤ t) {μ : YoungDiagram}
    (hμ : ¬ μ.IsCore t) :
    ∃ c ∈ μ.cells, μ.hookLength c = t := by
  rw [μ.isCore_iff_intBetaNumber_sub_mem ht] at hμ
  push Not at hμ
  obtain ⟨i, hi⟩ := hμ
  obtain ⟨j, hij, hlen⟩ := (μ.exists_mem_and_hookLength_eq_iff i ht).mpr hi
  exact ⟨(i, j), (μ.mem_cells (i, j)).mpr hij, hlen⟩

/-- **Vanishing of the shifted hook product outside $t$-cores**: for $1 \le t$, any
characteristic-zero field $K$, and any Young diagram `μ` that is not a $t$-core,
$\prod_{c \in \mu} (1 - t^2 / h_\mu(c)^2) = 0$. -/
theorem prod_one_sub_sq_div_hookLength_sq_of_not_isCore {K : Type*} [Field K] [CharZero K]
    {t : ℕ} (ht : 1 ≤ t) {μ : YoungDiagram} (hμ : ¬ μ.IsCore t) :
    ∏ c ∈ μ.cells, (1 - (t : K) ^ 2 / (μ.hookLength c : K) ^ 2) = 0 := by
  obtain ⟨c, hc, hlen⟩ := exists_mem_cells_hookLength_eq_of_not_isCore ht hμ
  refine Finset.prod_eq_zero hc ?_
  have ht0 : (t : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hlen, div_self (pow_ne_zero 2 ht0), sub_self]

private noncomputable def hookFactorPoly (m : ℕ) : Polynomial ℚ :=
  1 - Polynomial.X * Polynomial.C (((m : ℚ) ^ 2)⁻¹)

private theorem hookFactorPoly_ne_zero (m : ℕ) : hookFactorPoly m ≠ 0 := by
  intro h; have h0 := congrArg (Polynomial.eval 0) h; simp [hookFactorPoly] at h0

private theorem eval_sq_hookFactorPoly (t m : ℕ) :
    (hookFactorPoly m).eval ((t : ℚ) ^ 2) = 1 - (t : ℚ) ^ 2 / (m : ℚ) ^ 2 := by
  simp only [hookFactorPoly, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C, div_eq_mul_inv]

private theorem prod_range_hookFactorPoly_sub (L : ℕ) :
    ∏ m ∈ Finset.range L, hookFactorPoly (L - m) = ∏ m ∈ Finset.Icc 1 L, hookFactorPoly m := by
  refine Finset.prod_bij (fun m _ ↦ L - m)
    (fun m hm ↦ by have := Finset.mem_range.mp hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun m₁ hm₁ m₂ hm₂ h ↦ by
      have := Finset.mem_range.mp hm₁; have := Finset.mem_range.mp hm₂; omega)
    (fun k hk ↦ by
      obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
      exact ⟨L - k, Finset.mem_range.mpr (by omega), by omega⟩)
    (fun _ _ ↦ rfl)

private theorem prod_row_hookFactorPoly {μ : YoungDiagram} {r i : ℕ} (hr : μ.colLen 0 ≤ r) :
    (∏ c ∈ Finset.range (μ.rowLen i), hookFactorPoly (μ.hookLength (i, c))) *
      (∏ j ∈ Finset.Ico (i + 1) r, hookFactorPoly (μ.betaNumber r i - μ.betaNumber r j)) =
      ∏ m ∈ Finset.Icc 1 (μ.betaNumber r i), hookFactorPoly m := by
  have hdisj : Disjoint
      ((Finset.range (μ.rowLen i)).image fun c ↦ μ.betaNumber r i - μ.hookLength (i, c))
      ((Finset.Ico (i + 1) r).image (μ.betaNumber r)) := by
    simp only [Finset.disjoint_left, Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
    rintro m ⟨c, hc, rfl⟩ ⟨j, ⟨_, hj⟩, hmj⟩
    exact betaNumber_sub_hookLength_ne_betaNumber hc hj hmj.symm
  have hinj₁ : Set.InjOn (fun c ↦ μ.betaNumber r i - μ.hookLength (i, c))
      ↑(Finset.range (μ.rowLen i)) := by
    refine StrictMonoOn.injOn fun a ha b hb hab ↦ ?_
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have hla := hookLength_le_betaNumber ((μ.colLen_anti 0 a a.zero_le).trans hr) ha
    have hlb := hookLength_le_betaNumber ((μ.colLen_anti 0 b b.zero_le).trans hr) hb
    have := μ.hookLength_lt_hookLength_of_col_lt (mem_iff_lt_rowLen.mpr hb) hab
    omega
  have hinj₂ : Set.InjOn (μ.betaNumber r) ↑(Finset.Ico (i + 1) r) :=
    (μ.injOn_betaNumber r).mono fun j hj ↦ by
      rw [Finset.coe_Ico, Set.mem_Ico] at hj; exact Set.mem_Iio.mpr hj.2
  rw [← prod_range_hookFactorPoly_sub,
    ← image_betaNumber_sub_hookLength_union_image_betaNumber (μ := μ) (i := i) hr,
    Finset.prod_union hdisj, Finset.prod_image hinj₁, Finset.prod_image hinj₂]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun c hc ↦ ?_) rfl
  have hc' : c < μ.rowLen i := Finset.mem_range.mp hc
  have hle := hookLength_le_betaNumber ((μ.colLen_anti 0 c c.zero_le).trans hr) hc'
  rw [show μ.betaNumber r i - (μ.betaNumber r i - μ.hookLength (i, c)) =
    μ.hookLength (i, c) by omega]

private theorem prod_cells_hookFactorPoly_mul_offDiag {μ : YoungDiagram} {r : ℕ}
    (hr : μ.colLen 0 ≤ r) :
    (∏ c ∈ μ.cells, hookFactorPoly (μ.hookLength c)) *
      (∏ p ∈ (μ.paddedBetaSet r).offDiag.filter (fun p ↦ p.2 < p.1),
        hookFactorPoly (p.1 - p.2)) =
      ∏ b ∈ μ.paddedBetaSet r, ∏ m ∈ Finset.Icc 1 b, hookFactorPoly m := by
  have hinj_range : Set.InjOn (μ.betaNumber r) ↑(Finset.range r) :=
    (μ.injOn_betaNumber r).mono fun _ hi ↦ by simpa using hi
  have hoff : (∏ i ∈ Finset.range r, ∏ j ∈ Finset.Ico (i + 1) r,
      hookFactorPoly (μ.betaNumber r i - μ.betaNumber r j)) =
      ∏ p ∈ (μ.paddedBetaSet r).offDiag.filter (fun p ↦ p.2 < p.1),
        hookFactorPoly (p.1 - p.2) := by
    rw [Finset.prod_sigma']
    refine Finset.prod_bij (fun ij _ ↦ (μ.betaNumber r ij.1, μ.betaNumber r ij.2))
      (fun ij hij ↦ ?_) (fun ij₁ h₁ ij₂ h₂ hEq ↦ ?_)
      (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
    · rcases Finset.mem_sigma.mp hij with ⟨hi, hj⟩
      have hi' := Finset.mem_range.mp hi
      obtain ⟨hij', hj'⟩ := Finset.mem_Ico.mp hj
      have hlt := μ.betaNumber_lt_betaNumber (Nat.lt_of_succ_le hij') hj'
      exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr
        ⟨mem_paddedBetaSet_iff.mpr ⟨ij.1, hi', rfl⟩,
         mem_paddedBetaSet_iff.mpr ⟨ij.2, hj', rfl⟩, hlt.ne'⟩, hlt⟩
    · rcases Finset.mem_sigma.mp h₁ with ⟨hi₁, hj₁⟩
      rcases Finset.mem_sigma.mp h₂ with ⟨hi₂, hj₂⟩
      obtain ⟨hfst, hsnd⟩ := Prod.mk.inj hEq
      exact Sigma.ext
        (μ.injOn_betaNumber r (Finset.mem_range.mp hi₁) (Finset.mem_range.mp hi₂) hfst)
        (heq_of_eq (μ.injOn_betaNumber r (Finset.mem_Ico.mp hj₁).2 (Finset.mem_Ico.mp hj₂).2 hsnd))
    · rcases Finset.mem_filter.mp hp with ⟨hoff_mem, hlt⟩
      rcases Finset.mem_offDiag.mp hoff_mem with ⟨hb₁, hb₂, _⟩
      obtain ⟨i, hi, heq₁⟩ := mem_paddedBetaSet_iff.mp hb₁
      obtain ⟨j, hj, heq₂⟩ := mem_paddedBetaSet_iff.mp hb₂
      have hij : i < j := by
        by_contra! hji
        rcases eq_or_lt_of_le hji with rfl | hji'
        · exact (heq₁ ▸ heq₂ ▸ hlt).false
        · exact ((heq₂ ▸ heq₁ ▸ hlt).trans (μ.betaNumber_lt_betaNumber hji' hi)).false
      exact ⟨⟨i, j⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hi,
        Finset.mem_Ico.mpr ⟨hij, hj⟩⟩, Prod.ext heq₁ heq₂⟩
  rw [← hoff, μ.prod_cells_eq_prod_range hr, ← Finset.prod_mul_distrib,
    paddedBetaSet_def, Finset.prod_image hinj_range]
  exact Finset.prod_congr rfl fun i _ ↦ prod_row_hookFactorPoly hr

private noncomputable def quotPolyOfFinset (B : Finset ℕ) : Polynomial ℚ :=
  ∏ c ∈ (ofBetaSet B).cells, hookFactorPoly ((ofBetaSet B).hookLength c)

private theorem quotPolyOfFinset_mul_offDiag (B : Finset ℕ) :
    quotPolyOfFinset B *
      (∏ p ∈ B.offDiag.filter (fun p ↦ p.2 < p.1), hookFactorPoly (p.1 - p.2)) =
      ∏ b ∈ B, ∏ m ∈ Finset.Icc 1 b, hookFactorPoly m := by
  simpa only [quotPolyOfFinset, paddedBetaSet_ofBetaSet B] using
    prod_cells_hookFactorPoly_mul_offDiag (colLen_zero_ofBetaSet_le B)

private theorem prod_offDiag_hookFactorPoly_ne_zero (B : Finset ℕ) :
    (∏ p ∈ B.offDiag.filter (fun p ↦ p.2 < p.1), hookFactorPoly (p.1 - p.2)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p _ ↦ hookFactorPoly_ne_zero (p.1 - p.2)

private theorem prod_cells_hookFactorPoly_eq_quotPolyOfFinset {μ : YoungDiagram} {r : ℕ}
    (hr : μ.colLen 0 ≤ r) :
    ∏ c ∈ μ.cells, hookFactorPoly (μ.hookLength c) = quotPolyOfFinset (μ.paddedBetaSet r) :=
  mul_right_cancel₀ (prod_offDiag_hookFactorPoly_ne_zero (μ.paddedBetaSet r))
    ((prod_cells_hookFactorPoly_mul_offDiag hr).trans
      (quotPolyOfFinset_mul_offDiag (μ.paddedBetaSet r)).symm)

private theorem prod_offDiag_insert_of_forall_lt {B : Finset ℕ} {y : ℕ} (hy : ∀ b ∈ B, b < y) :
    ∏ p ∈ (insert y B).offDiag.filter (fun p ↦ p.2 < p.1), hookFactorPoly (p.1 - p.2) =
      (∏ p ∈ B.offDiag.filter (fun p ↦ p.2 < p.1), hookFactorPoly (p.1 - p.2)) *
        ∏ b ∈ B, hookFactorPoly (y - b) := by
  have hy_notMem : y ∉ B := fun h ↦ (hy y h).false
  have hdisj : Disjoint (B.offDiag.filter (fun p ↦ p.2 < p.1)) (B.image fun b ↦ (y, b)) := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_image.mp hp₂ with ⟨b, _, rfl⟩
    exact hy_notMem (Finset.mem_offDiag.mp (Finset.mem_filter.mp hp₁).1).1
  have hunion : (insert y B).offDiag.filter (fun p ↦ p.2 < p.1) =
      B.offDiag.filter (fun p ↦ p.2 < p.1) ∪ B.image (fun b ↦ (y, b)) := by
    ext ⟨p₁, p₂⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert, Finset.mem_union,
      Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨hp₁, hp₂, hne⟩, hlt⟩
      rcases hp₂ with rfl | hp₂B
      · rcases hp₁ with rfl | hp₁B
        · exact False.elim (hne rfl)
        · exact False.elim ((hlt.trans (hy p₁ hp₁B)).false)
      · rcases hp₁ with rfl | hp₁B
        · exact Or.inr ⟨p₂, hp₂B, rfl⟩
        · exact Or.inl ⟨⟨hp₁B, hp₂B, hne⟩, hlt⟩
    · rintro (⟨⟨hp₁B, hp₂B, hne⟩, hlt⟩ | ⟨b, hbB, hEq⟩)
      · exact ⟨⟨Or.inr hp₁B, Or.inr hp₂B, hne⟩, hlt⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        exact ⟨⟨Or.inl rfl, Or.inr hbB, (hy b hbB).ne'⟩, hy b hbB⟩
  rw [hunion, Finset.prod_union hdisj, Finset.prod_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]

private theorem eval_quotPolyOfFinset_insert_step {B : Finset ℕ} {t y : ℕ} (ht : 1 ≤ t)
    (hy : ∀ b ∈ B, b < y) (hx₀ : y - t ∈ B) (hty : t ≤ y) :
    (quotPolyOfFinset (insert y B)).eval ((t : ℚ) ^ 2) *
      (∏ b ∈ B.erase (y - t), (1 - (t : ℚ) ^ 2 / ((y - b : ℕ) : ℚ) ^ 2)) =
      (quotPolyOfFinset B).eval ((t : ℚ) ^ 2) *
        (∏ m ∈ (Finset.Icc 1 y).erase t, (1 - (t : ℚ) ^ 2 / (m : ℚ) ^ 2)) := by
  have hy_notMem : y ∉ B := fun h ↦ (hy y h).false
  have h₁ := quotPolyOfFinset_mul_offDiag (insert y B)
  rw [prod_offDiag_insert_of_forall_lt hy, Finset.prod_insert hy_notMem] at h₁
  have h₂ : quotPolyOfFinset (insert y B) * ∏ b ∈ B, hookFactorPoly (y - b) =
      quotPolyOfFinset B * ∏ m ∈ Finset.Icc 1 y, hookFactorPoly m := by
    apply mul_right_cancel₀ (prod_offDiag_hookFactorPoly_ne_zero B)
    calc (quotPolyOfFinset (insert y B) * ∏ b ∈ B, hookFactorPoly (y - b)) *
            ∏ p ∈ B.offDiag.filter (fun p ↦ p.2 < p.1), hookFactorPoly (p.1 - p.2)
        = quotPolyOfFinset (insert y B) *
            ((∏ p ∈ B.offDiag.filter (fun p ↦ p.2 < p.1), hookFactorPoly (p.1 - p.2)) *
              ∏ b ∈ B, hookFactorPoly (y - b)) := by ring
      _ = (∏ m ∈ Finset.Icc 1 y, hookFactorPoly m) *
            (∏ b ∈ B, ∏ m ∈ Finset.Icc 1 b, hookFactorPoly m) := h₁
      _ = (∏ m ∈ Finset.Icc 1 y, hookFactorPoly m) *
            (quotPolyOfFinset B *
              ∏ p ∈ B.offDiag.filter (fun p ↦ p.2 < p.1), hookFactorPoly (p.1 - p.2)) := by
            rw [quotPolyOfFinset_mul_offDiag B]
      _ = (quotPolyOfFinset B * ∏ m ∈ Finset.Icc 1 y, hookFactorPoly m) *
            ∏ p ∈ B.offDiag.filter (fun p ↦ p.2 < p.1), hookFactorPoly (p.1 - p.2) := by ring
  have ht_mem : t ∈ Finset.Icc 1 y := Finset.mem_Icc.mpr ⟨ht, hty⟩
  rw [← Finset.mul_prod_erase B _ hx₀, ← Finset.mul_prod_erase (Finset.Icc 1 y) _ ht_mem,
    show y - (y - t) = t by omega, ← mul_assoc, ← mul_assoc,
    mul_right_comm (quotPolyOfFinset (insert y B)), mul_right_comm (quotPolyOfFinset B)] at h₂
  have heval := congrArg (Polynomial.eval ((t : ℚ) ^ 2))
    (mul_right_cancel₀ (hookFactorPoly_ne_zero t) h₂)
  simpa only [Polynomial.eval_mul, Polynomial.eval_prod, eval_sq_hookFactorPoly] using heval

private theorem prod_Icc_cast_rat (n : ℕ) :
    ∏ m ∈ Finset.Icc 1 n, (m : ℚ) = (n.factorial : ℚ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1), ih, Nat.factorial_succ]; push_cast; ring

private theorem prod_Icc_add_cast_rat (c n : ℕ) :
    ∏ m ∈ Finset.Icc 1 n, ((c : ℚ) + (m : ℚ)) = ((c + n).factorial : ℚ) / (c.factorial : ℚ) := by
  induction n with
  | zero =>
    have hc : (c.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero c)
    simp [(div_self hc).symm]
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1), ih,
      show c + (k + 1) = (c + k) + 1 by omega, Nat.factorial_succ]
    have hc : (c.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero c)
    push_cast; field_simp; ring

private theorem prod_Icc_sub_self_rat (n : ℕ) :
    ∏ m ∈ Finset.Icc 1 n, ((m : ℚ) - ((n : ℚ) + 1)) = (-1 : ℚ) ^ n * (n.factorial : ℚ) := by
  have hsub : ∀ m ∈ Finset.Icc 1 n,
      (m : ℚ) - ((n : ℚ) + 1) = (-1 : ℚ) * (((n + 1 - m : ℕ) : ℚ)) := fun m hm ↦ by
    rw [Nat.cast_sub (by have := (Finset.mem_Icc.mp hm).2; omega)]; push_cast; ring
  rw [Finset.prod_congr rfl hsub, Finset.prod_mul_distrib, Finset.prod_const,
    Nat.card_Icc, show n + 1 - 1 = n by omega]
  congr 1
  rw [← prod_Icc_cast_rat n]
  refine Finset.prod_bij (fun m _ ↦ n + 1 - m)
    (fun m hm ↦ by
      obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun m₁ hm₁ m₂ hm₂ h ↦ by
      have := (Finset.mem_Icc.mp hm₁).2; have := (Finset.mem_Icc.mp hm₂).2; omega)
    (fun k hk ↦ by
      obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hk
      exact ⟨n + 1 - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun _ _ ↦ rfl)

private theorem prod_Icc_erase_one_sub_sq_div_sq {t y : ℕ} (ht : 1 ≤ t) (hty : t ≤ y) :
    ∏ m ∈ (Finset.Icc 1 y).erase t, (1 - (t : ℚ) ^ 2 / (m : ℚ) ^ 2) =
      (-1 : ℚ) ^ (t - 1) *
        (((y - t).factorial : ℚ) * ((y + t).factorial : ℚ) / (2 * (y.factorial : ℚ) ^ 2)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hty
  induction k with
  | zero =>
    rw [Nat.add_zero, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul]
    have herase : (Finset.Icc 1 t).erase t = Finset.Icc 1 (t - 1) := by
      ext m; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    have ht1 : ((t - 1 : ℕ) : ℚ) + 1 = (t : ℚ) := by exact_mod_cast Nat.sub_add_cancel ht
    have hfac : ∀ m ∈ Finset.Icc 1 (t - 1),
        (1 - (t : ℚ) ^ 2 / (m : ℚ) ^ 2) =
          (((m : ℚ) - (((t - 1 : ℕ) : ℚ) + 1)) * ((t : ℚ) + (m : ℚ))) / (m : ℚ) ^ 2 := by
      intro m hm
      have hm_pos : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
      rw [ht1]; field_simp; ring
    rw [herase, Finset.prod_congr rfl hfac, Finset.prod_div_distrib, Finset.prod_mul_distrib,
      Finset.prod_pow, prod_Icc_sub_self_rat (t - 1), prod_Icc_add_cast_rat t (t - 1),
      prod_Icc_cast_rat (t - 1)]
    have hfac_t : (t.factorial : ℚ) = (t : ℚ) * ((t - 1).factorial : ℚ) := by
      conv_lhs => rw [← Nat.sub_add_cancel ht, Nat.factorial_succ]
      push_cast; rw [ht1]
    have hfac_2t : ((t + t).factorial : ℚ) =
        (2 * (t : ℚ)) * ((t + (t - 1)).factorial : ℚ) := by
      rw [show t + t = (t + (t - 1)) + 1 by omega, Nat.factorial_succ]
      push_cast
      have h2t : (t : ℚ) + ((t - 1 : ℕ) : ℚ) + 1 = 2 * (t : ℚ) := by linarith [ht1]
      rw [h2t]
    have ht_ne : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have htm1_ne : ((t - 1).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfac_2t, hfac_t]; field_simp
  | succ k ih =>
    have hins : (Finset.Icc 1 (t + (k + 1))).erase t =
        insert (t + k + 1) ((Finset.Icc 1 (t + k)).erase t) := by
      ext m; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotMem : t + k + 1 ∉ (Finset.Icc 1 (t + k)).erase t := by
      simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    rw [hins, Finset.prod_insert hnotMem, mul_comm, ih (by omega),
      show t + k - t = k by omega, show t + (k + 1) - t = k + 1 by omega,
      show t + (k + 1) + t = (t + k + t) + 1 by omega,
      show t + (k + 1) = (t + k) + 1 by omega,
      Nat.factorial_succ k, Nat.factorial_succ (t + k + t), Nat.factorial_succ (t + k)]
    have hpos : (((t + k + 1 : ℕ) : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfy : ((t + k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast at hpos ⊢; field_simp; ring

private theorem prod_range_one_sub_inv_add_two_sq (m : ℕ) :
    ∏ j ∈ Finset.range m, (1 - 1 / ((j : ℚ) + 2) ^ 2) =
      ((m : ℚ) + 2) / (2 * ((m : ℚ) + 1)) := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℚ) + 2 ≠ 0 := by positivity
    have hk3 : (k : ℚ) + 1 + 1 ≠ 0 := by positivity
    push_cast; field_simp; ring

private theorem prod_same_runner_step {t s₀_val m : ℕ} (ht : 1 ≤ t) :
    ∏ a ∈ Finset.range m,
        (1 - (t : ℚ) ^ 2 / (((s₀_val + (m + 1) * t - (s₀_val + a * t) : ℕ) : ℚ)) ^ 2) =
      ((m : ℚ) + 2) / (2 * ((m : ℚ) + 1)) := by
  have hterm : ∀ a ∈ Finset.range m,
      (1 - (t : ℚ) ^ 2 / (((s₀_val + (m + 1) * t - (s₀_val + a * t) : ℕ) : ℚ)) ^ 2) =
        1 - 1 / (((m - 1 - a : ℕ) : ℚ) + 2) ^ 2 := fun a ha ↦ by
    have ham : a < m := Finset.mem_range.mp ha
    have hsub : s₀_val + (m + 1) * t - (s₀_val + a * t) = (m + 1 - a) * t := by
      have := Nat.sub_mul (m + 1) a t; have := Nat.mul_le_mul_right t (by omega : a ≤ m + 1); omega
    have hm1 : ((m + 1 - a : ℕ) : ℚ) = ((m - 1 - a : ℕ) : ℚ) + 2 := by
      exact_mod_cast (show m + 1 - a = (m - 1 - a) + 2 by omega)
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk0 : (((m - 1 - a : ℕ) : ℚ) + 2) ≠ 0 := by positivity
    rw [hsub, Nat.cast_mul, hm1]; field_simp
  rw [Finset.prod_congr rfl hterm,
    Finset.prod_range_reflect (fun j ↦ 1 - 1 / ((j : ℚ) + 2) ^ 2) m,
    prod_range_one_sub_inv_add_two_sq]

private theorem prod_arith_runner_step {m : ℕ} (hm : 1 ≤ m) {d₀ tq : ℚ}
    (hd : ∀ a < m, d₀ - (a : ℚ) * tq ≠ 0) :
    ∏ a ∈ Finset.range m, (1 - tq ^ 2 / (d₀ - (a : ℚ) * tq) ^ 2) =
      ((d₀ - (m : ℚ) * tq) * (d₀ + tq)) / (d₀ * (d₀ - ((m : ℚ) - 1) * tq)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [Finset.prod_range_one]
    have hd0 : d₀ ≠ 0 := by simpa using hd 0 Nat.one_pos
    norm_num; field_simp; ring
  | succ k hk ih =>
    rw [Finset.prod_range_succ, ih (fun a ha ↦ hd a (by omega))]
    have hd0 : d₀ ≠ 0 := by simpa using hd 0 (by omega)
    have hdk1 : d₀ - ((k : ℚ) - 1) * tq ≠ 0 := by
      have h := hd (k - 1) (by omega); rwa [Nat.cast_sub hk, Nat.cast_one] at h
    have hdk : d₀ - (k : ℚ) * tq ≠ 0 := hd k (by omega)
    push_cast
    rw [one_sub_div (pow_ne_zero 2 hdk), div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hd0 hdk1) (pow_ne_zero 2 hdk))
        (mul_ne_zero hd0 (by convert hdk using 1; ring))]
    ring

private theorem prod_fin_sub_cast_rat {t z : ℕ} (htz : t ≤ z) :
    ∏ u : Fin t, ((z : ℚ) - (u.val : ℚ)) = (z.factorial : ℚ) / ((z - t).factorial : ℚ) := by
  rw [Fin.prod_univ_eq_prod_range (fun k : ℕ ↦ (z : ℚ) - (k : ℚ)) t]
  induction t with
  | zero =>
    have hz : (z.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero z)
    simp [(div_self hz).symm]
  | succ k ih =>
    rw [Finset.prod_range_succ, ih (by omega)]
    have hfac : ((z - k).factorial : ℚ) =
        ((z : ℚ) - (k : ℚ)) * ((z - (k + 1)).factorial : ℚ) := by
      conv_lhs => rw [show z - k = (z - (k + 1)) + 1 by omega, Nat.factorial_succ]
      push_cast
      have : ((z - (k + 1) : ℕ) : ℚ) + 1 = (z : ℚ) - (k : ℚ) :=
        eq_sub_of_add_eq (by exact_mod_cast (show (z - (k + 1)) + 1 + k = z by omega))
      rw [this]
    have hne2 : ((z - (k + 1)).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne3 : (z : ℚ) - (k : ℚ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne (by omega))
    rw [hfac]; field_simp

private def topElem (t : ℕ) (n : Fin t → ℕ) (s : Fin t) : ℕ := s.val + (n s - 1) * t

private theorem topElem_ne_of_ne {t : ℕ} (n : Fin t → ℕ) {s u : Fin t} (h : s ≠ u) :
    topElem t n s ≠ topElem t n u := fun hEq ↦ h (Fin.ext (by
  have hm₁ : topElem t n s % t = s.val := by
    rw [topElem, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s.isLt]
  have hm₂ : topElem t n u % t = u.val := by
    rw [topElem, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.isLt]
  rw [← hm₁, hEq, hm₂]))

private theorem prod_flushedSet_erase_step {t : ℕ} (ht : 1 ≤ t) {n : Fin t → ℕ}
    (hn : ∀ s, 1 ≤ n s) (s₀ : Fin t)
    (hy : ∀ b ∈ flushedSet t n, b < s₀.val + n s₀ * t) :
    let y := s₀.val + n s₀ * t
    let x₀ := topElem t n s₀
    ∏ b ∈ (flushedSet t n).erase x₀, (1 - (t : ℚ) ^ 2 / ((y - b : ℕ) : ℚ) ^ 2) =
      (((y - t).factorial : ℚ) * ((y + t).factorial : ℚ) / (2 * (y.factorial : ℚ) ^ 2)) *
        ∏ u ∈ Finset.univ.erase s₀,
          (((topElem t n u : ℚ) - (x₀ : ℚ)) / ((topElem t n u : ℚ) - (y : ℚ))) := by
  intro y x₀
  have herase_union : (flushedSet t n).erase x₀ =
      ((Finset.range (n s₀ - 1)).image fun a ↦ s₀.val + a * t) ∪
        (Finset.univ.erase s₀).biUnion
          (fun u ↦ (Finset.range (n u)).image fun a ↦ u.val + a * t) := by
    ext b
    simp only [Finset.mem_erase, flushedSet, Finset.mem_biUnion, Finset.mem_univ, true_and,
      and_true, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨hne, u, a, ha, rfl⟩
      by_cases hu : u = s₀
      · subst hu
        refine Or.inl ⟨a, ?_, rfl⟩
        by_contra! hge
        exact hne (by rw [show a = n u - 1 by omega]; rfl)
      · exact Or.inr ⟨u, hu, a, ha, rfl⟩
    · rintro (⟨a, ha, rfl⟩ | ⟨u, hu, a, ha, rfl⟩)
      · exact ⟨fun hEq ↦ by have := add_mul_injective ht s₀.val hEq; omega, s₀, a, by omega, rfl⟩
      · refine ⟨fun hEq ↦ hu (Fin.ext ?_), u, a, ha, rfl⟩
        have hm₁ : (u.val + a * t) % t = u.val := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.isLt]
        have hm₂ : x₀ % t = s₀.val := by
          rw [show x₀ = s₀.val + (n s₀ - 1) * t from rfl,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s₀.isLt]
        rw [← hm₁, hEq, hm₂]
  have hdisj_outer : Disjoint ((Finset.range (n s₀ - 1)).image fun a ↦ s₀.val + a * t)
      ((Finset.univ.erase s₀).biUnion
        (fun u ↦ (Finset.range (n u)).image fun a ↦ u.val + a * t)) := by
    rw [Finset.disjoint_biUnion_right]
    intro u hu
    exact (pairwiseDisjoint_flushedSet t n (Finset.mem_univ s₀) (Finset.mem_univ u)
      (Finset.ne_of_mem_erase hu).symm).mono_left
      (Finset.image_subset_image (Finset.range_mono (Nat.sub_le _ _)))
  have hdisj_inner : Set.PairwiseDisjoint (↑(Finset.univ.erase s₀) : Set (Fin t))
      (fun u ↦ (Finset.range (n u)).image fun a ↦ u.val + a * t) :=
    (pairwiseDisjoint_flushedSet t n).subset (fun _ _ ↦ Finset.mem_univ _)
  rw [herase_union, Finset.prod_union hdisj_outer,
    Finset.prod_image (fun _ _ _ _ h ↦ add_mul_injective ht s₀.val h),
    Finset.prod_biUnion hdisj_inner]
  have hs₀_prod : ∏ a ∈ Finset.range (n s₀ - 1),
      (1 - (t : ℚ) ^ 2 / ((y - (s₀.val + a * t) : ℕ) : ℚ) ^ 2) =
      (((n s₀ : ℚ) + 1) / (2 * (n s₀ : ℚ))) := by
    have hy_eq : y = s₀.val + ((n s₀ - 1) + 1) * t := by
      dsimp only [y]; rw [Nat.sub_add_cancel (hn s₀)]
    have hn_cast : ((n s₀ - 1 : ℕ) : ℚ) + 1 = (n s₀ : ℚ) := by
      exact_mod_cast Nat.sub_add_cancel (hn s₀)
    have hn_cast2 : ((n s₀ - 1 : ℕ) : ℚ) + 2 = (n s₀ : ℚ) + 1 := by linarith
    simpa only [← hy_eq, hn_cast, hn_cast2] using
      prod_same_runner_step (t := t) (s₀_val := s₀.val) (m := n s₀ - 1) ht
  have hu_prod : ∀ u ∈ Finset.univ.erase s₀,
      (∏ b ∈ (Finset.range (n u)).image (fun a ↦ u.val + a * t),
        (1 - (t : ℚ) ^ 2 / ((y - b : ℕ) : ℚ) ^ 2)) =
        (((y : ℚ) + (t : ℚ) - (u.val : ℚ)) / ((y : ℚ) - (u.val : ℚ))) *
          (((topElem t n u : ℚ) - (x₀ : ℚ)) / ((topElem t n u : ℚ) - (y : ℚ))) := by
    intro u _
    rw [Finset.prod_image (fun _ _ _ _ h ↦ add_mul_injective ht u.val h)]
    have hcast : ∀ a ∈ Finset.range (n u),
        ((y - (u.val + a * t) : ℕ) : ℚ) = ((y : ℚ) - (u.val : ℚ)) - (a : ℚ) * (t : ℚ) :=
            fun a ha ↦ by
      have hlt := hy _ ((add_mul_mem_flushedSet_iff u a).mpr (Finset.mem_range.mp ha))
      dsimp only [y] at hlt ⊢; rw [Nat.cast_sub hlt.le]; push_cast; ring
    have hpos_diff : ∀ a < n u, ((y : ℚ) - (u.val : ℚ)) - (a : ℚ) * (t : ℚ) ≠ 0 := fun a ha ↦ by
      have hlt : ((u.val + a * t : ℕ) : ℚ) < (y : ℚ) := by
        exact_mod_cast hy _ ((add_mul_mem_flushedSet_iff u a).mpr ha)
      push_cast at hlt; linarith
    rw [Finset.prod_congr rfl fun a ha ↦ by rw [hcast a ha],
      prod_arith_runner_step (hn u) hpos_diff]
    have htop_u : (topElem t n u : ℚ) = (u.val : ℚ) + ((n u : ℚ) - 1) * (t : ℚ) := by
      rw [topElem, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (hn u), Nat.cast_one]
    have hx₀_eq : (x₀ : ℚ) = (y : ℚ) - (t : ℚ) := by
      have hyx : y = x₀ + t := by
        dsimp only [y, x₀, topElem]
        have := Nat.sub_add_cancel (hn s₀)
        nlinarith
      rw [hyx]; push_cast; ring
    have hd0 : (y : ℚ) - (u.val : ℚ) ≠ 0 := by simpa using hpos_diff 0 (hn u)
    have hdm : ((y : ℚ) - (u.val : ℚ)) - ((n u : ℚ) - 1) * (t : ℚ) ≠ 0 := by
      have h := hpos_diff (n u - 1) (by have := hn u; omega)
      rwa [Nat.cast_sub (hn u), Nat.cast_one] at h
    have hdy : (topElem t n u : ℚ) - (y : ℚ) ≠ 0 := by
      have hmem_top : topElem t n u ∈ flushedSet t n := by
        rw [topElem]
        exact (add_mul_mem_flushedSet_iff u (n u - 1)).mpr (by have := hn u; omega)
      exact sub_ne_zero.mpr (Nat.cast_injective.ne (hy _ hmem_top).ne)
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hd0 hdm) (mul_ne_zero hd0 hdy),
      htop_u, hx₀_eq]
    ring
  rw [hs₀_prod, Finset.prod_congr rfl hu_prod, Finset.prod_mul_distrib, ← mul_assoc]
  congr 1
  have hs₀_term : ((n s₀ : ℚ) + 1) / (2 * (n s₀ : ℚ)) =
      (1 / 2 : ℚ) * (((y : ℚ) + (t : ℚ) - (s₀.val : ℚ)) / ((y : ℚ) - (s₀.val : ℚ))) := by
    have hy_sub : (y : ℚ) - (s₀.val : ℚ) = (n s₀ : ℚ) * (t : ℚ) := by
      dsimp only [y]; push_cast; ring
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn0 : (n s₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hn s₀; omega)
    have hys0 : (y : ℚ) - (s₀.val : ℚ) ≠ 0 := by rw [hy_sub]; exact mul_ne_zero hn0 ht0
    field_simp; linarith [hy_sub]
  have hty : t ≤ y := le_trans (Nat.le_mul_of_pos_left t (hn s₀)) (Nat.le_add_left _ _)
  rw [hs₀_term, mul_assoc,
    Finset.mul_prod_erase Finset.univ (fun u : Fin t ↦
      ((y : ℚ) + (t : ℚ) - (u.val : ℚ)) / ((y : ℚ) - (u.val : ℚ))) (Finset.mem_univ s₀),
    Finset.prod_div_distrib]
  have hnum : ∏ u : Fin t, ((y : ℚ) + (t : ℚ) - (u.val : ℚ)) =
      (((y + t).factorial : ℚ) / (y.factorial : ℚ)) := by
    simpa only [Nat.cast_add, Nat.add_sub_cancel] using
      prod_fin_sub_cast_rat (t := t) (z := y + t) (by omega)
  rw [hnum, prod_fin_sub_cast_rat hty]
  have hfy : (y.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfyt : ((y - t).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

private def vandermondeVal (t : ℕ) (n : Fin t → ℕ) : ℚ :=
  ∏ s : Fin t, ∏ u ∈ Finset.univ.filter (s < ·),
    (((topElem t n u : ℚ) - (topElem t n s : ℚ)) / ((u.val : ℚ) - (s.val : ℚ)))

private theorem vandermondeVal_update_succ {t : ℕ} {n : Fin t → ℕ} (s₀ : Fin t) :
    let n' := Function.update n s₀ (n s₀ + 1)
    vandermondeVal t n' =
      vandermondeVal t n *
        ∏ u ∈ Finset.univ.erase s₀,
          (((topElem t n u : ℚ) - (s₀.val + n s₀ * t : ℕ)) /
            ((topElem t n u : ℚ) - (topElem t n s₀ : ℚ))) := by
  intro n'
  have htop_eq : ∀ u : Fin t, u ≠ s₀ → topElem t n' u = topElem t n u := fun u hu ↦ by
    simp [topElem, n', hu]
  have htop_s₀ : topElem t n' s₀ = s₀.val + n s₀ * t := by simp [topElem, n']
  have hrow : ∀ s : Fin t,
      (∏ u ∈ Finset.univ.filter (s < ·),
        (((topElem t n' u : ℚ) - (topElem t n' s : ℚ)) / ((u.val : ℚ) - (s.val : ℚ)))) =
      (∏ u ∈ Finset.univ.filter (s < ·),
        (((topElem t n u : ℚ) - (topElem t n s : ℚ)) / ((u.val : ℚ) - (s.val : ℚ)))) *
        if s = s₀ then
          ∏ u ∈ Finset.univ.filter (s₀ < ·),
            (((topElem t n u : ℚ) - (s₀.val + n s₀ * t : ℕ)) /
              ((topElem t n u : ℚ) - (topElem t n s₀ : ℚ)))
        else if s < s₀ then
          (((topElem t n s : ℚ) - (s₀.val + n s₀ * t : ℕ)) /
            ((topElem t n s : ℚ) - (topElem t n s₀ : ℚ)))
        else 1 := fun s ↦ by
    split_ifs with hs hlt
    · subst hs
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun u hu ↦ ?_
      have hus : u ≠ s := (Finset.mem_filter.mp hu).2.ne'
      have hne : (topElem t n u : ℚ) - (topElem t n s : ℚ) ≠ 0 :=
        sub_ne_zero.mpr (Nat.cast_injective.ne (topElem_ne_of_ne n hus))
      have hden : (u.val : ℚ) - (s.val : ℚ) ≠ 0 :=
        sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_strictMono (Finset.mem_filter.mp hu).2).ne')
      rw [htop_eq u hus, htop_s₀]; field_simp
    · have hs₀_mem : s₀ ∈ Finset.univ.filter (s < ·) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      rw [← Finset.mul_prod_erase (Finset.univ.filter (s < ·)) _ hs₀_mem,
        ← Finset.mul_prod_erase (Finset.univ.filter (s < ·)) _ hs₀_mem]
      have hrest := Finset.prod_congr (s₁ := (Finset.univ.filter (s < ·)).erase s₀) rfl
        (f := fun u ↦ (((topElem t n' u : ℚ) - (topElem t n' s : ℚ)) / ((u.val : ℚ) - (s.val : ℚ))))
        (g := fun u ↦ (((topElem t n u : ℚ) - (topElem t n s : ℚ)) / ((u.val : ℚ) - (s.val : ℚ))))
        fun u hu ↦ by rw [htop_eq u (Finset.ne_of_mem_erase hu), htop_eq s hs]
      rw [hrest, htop_s₀, htop_eq s hs, mul_right_comm]
      congr 1
      have hne : (topElem t n s : ℚ) - (topElem t n s₀ : ℚ) ≠ 0 :=
        sub_ne_zero.mpr (Nat.cast_injective.ne (topElem_ne_of_ne n hs))
      have hden : (s₀.val : ℚ) - (s.val : ℚ) ≠ 0 :=
        sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_strictMono hlt).ne')
      rw [div_mul_div_comm, div_eq_div_iff hden (mul_ne_zero hden hne)]; ring
    · rw [mul_one]
      exact Finset.prod_congr rfl fun u hu ↦ by
        rw [htop_eq u (fun hu_eq ↦ hlt (hu_eq ▸ (Finset.mem_filter.mp hu).2)), htop_eq s hs]
  simp only [vandermondeVal]
  rw [Finset.prod_congr rfl fun s _ ↦ hrow s, Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
  simp only [↓reduceIte]
  have hpart : Finset.univ.erase s₀ =
      Finset.univ.filter (s₀ < ·) ∪ Finset.univ.filter (· < s₀) := by
    ext u
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
      true_and]
    exact ne_iff_lt_or_gt.trans or_comm
  have hdisj : Disjoint (Finset.univ.filter (s₀ < ·)) (Finset.univ.filter (· < s₀)) := by
    rw [Finset.disjoint_left]
    exact fun u hu₁ hu₂ ↦ ((Finset.mem_filter.mp hu₁).2.trans (Finset.mem_filter.mp hu₂).2).false
  conv_rhs => rw [hpart, Finset.prod_union hdisj]
  congr 1
  rw [hpart, Finset.prod_union hdisj]
  have hgt_one : (∏ x ∈ Finset.univ.filter (s₀ < ·),
      if x = s₀ then
        ∏ u ∈ Finset.univ.filter (s₀ < ·),
          (((topElem t n u : ℚ) - (s₀.val + n s₀ * t : ℕ)) /
            ((topElem t n u : ℚ) - (topElem t n s₀ : ℚ)))
      else if x < s₀ then
        (((topElem t n x : ℚ) - (s₀.val + n s₀ * t : ℕ)) /
          ((topElem t n x : ℚ) - (topElem t n s₀ : ℚ)))
      else 1) = 1 := Finset.prod_eq_one fun x hx ↦ by
    have hgt := (Finset.mem_filter.mp hx).2
    rw [ite_eq_right hgt.ne', ite_eq_right hgt.not_gt]
  rw [hgt_one, one_mul]
  refine Finset.prod_congr rfl fun x hx ↦ ?_
  have hlt := (Finset.mem_filter.mp hx).2
  rw [ite_eq_right hlt.ne, ite_eq_left hlt]

private theorem quotPolyOfFinset_range (t : ℕ) : quotPolyOfFinset (Finset.range t) = 1 := by
  have hoff : (∏ p ∈ (Finset.range t).offDiag.filter (fun p ↦ p.2 < p.1),
      hookFactorPoly (p.1 - p.2)) =
      ∏ b ∈ Finset.range t, ∏ m ∈ Finset.Icc 1 b, hookFactorPoly m := by
    have hbij : (∏ p ∈ (Finset.range t).offDiag.filter (fun p ↦ p.2 < p.1),
        hookFactorPoly (p.1 - p.2)) =
        ∏ ba ∈ (Finset.range t).sigma (fun b ↦ Finset.range b),
          hookFactorPoly (ba.1 - ba.2) := by
      refine Finset.prod_bij (fun p _ ↦ ⟨p.1, p.2⟩)
        (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun ba hba ↦ ?_) (fun _ _ ↦ rfl)
      · rcases Finset.mem_filter.mp hp with ⟨hoff_mem, hlt⟩
        exact Finset.mem_sigma.mpr
          ⟨(Finset.mem_offDiag.mp hoff_mem).1, Finset.mem_range.mpr hlt⟩
      · exact Prod.ext (congrArg Sigma.fst h) (eq_of_heq (Sigma.ext_iff.mp h).2)
      · rcases Finset.mem_sigma.mp hba with ⟨hb, ha⟩
        have hlt := Finset.mem_range.mp ha
        exact ⟨(ba.1, ba.2), Finset.mem_filter.mpr
          ⟨Finset.mem_offDiag.mpr ⟨hb, Finset.mem_range.mpr (hlt.trans (Finset.mem_range.mp hb)),
            hlt.ne'⟩, hlt⟩, rfl⟩
    rw [hbij, Finset.prod_sigma]
    exact Finset.prod_congr rfl fun b _ ↦ prod_range_hookFactorPoly_sub b
  apply mul_right_cancel₀ (prod_offDiag_hookFactorPoly_ne_zero (Finset.range t))
  rw [one_mul, quotPolyOfFinset_mul_offDiag, hoff]

private theorem eval_quotPolyOfFinset_flushedSet :
    ∀ (M : ℕ) {t : ℕ}, 1 ≤ t → ∀ {n : Fin t → ℕ},
      (∀ s, 1 ≤ n s) → ∑ s : Fin t, (n s - 1) = M →
      (quotPolyOfFinset (flushedSet t n)).eval ((t : ℚ) ^ 2) =
        (-1 : ℚ) ^ ((t - 1) * M) * vandermondeVal t n
  | 0, t, _, n, hn, hsum => by
    have hn1 : ∀ s : Fin t, n s = 1 := fun s ↦ by
      have := (Finset.sum_eq_zero_iff.mp hsum) s (Finset.mem_univ s); have := hn s; omega
    have hfl : flushedSet t n = Finset.range t := by
      ext x
      simp only [flushedSet, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_range, hn1, Nat.lt_one_iff]
      exact ⟨fun ⟨s, a, ha, hx⟩ ↦ by subst ha; have := s.isLt; omega,
        fun hx ↦ ⟨⟨x, hx⟩, 0, rfl, by simp⟩⟩
    have hv : vandermondeVal t n = 1 :=
      Finset.prod_eq_one fun s _ ↦ Finset.prod_eq_one fun u hu ↦ by
        have hus : (s.val : ℚ) < (u.val : ℚ) := by exact_mod_cast (Finset.mem_filter.mp hu).2
        simp only [topElem, hn1, Nat.sub_self, zero_mul, add_zero]; exact div_self (by linarith)
    rw [hfl, quotPolyOfFinset_range, Polynomial.eval_one, hv, mul_zero, pow_zero, one_mul]
  | M + 1, t, ht, n', hn', hsum => by
    obtain ⟨s₀, -, hs₀_max⟩ :=
      Finset.exists_max_image Finset.univ (topElem t n') ⟨⟨0, ht⟩, Finset.mem_univ _⟩
    have hn's₀ : 2 ≤ n' s₀ := by
      by_contra! hlt
      have hs₀1 : n' s₀ = 1 := by have := hn' s₀; omega
      have hall1 : ∀ u : Fin t, n' u - 1 = 0 := fun u ↦ by
        have hle := hs₀_max u (Finset.mem_univ u)
        simp only [topElem, hs₀1, Nat.sub_self, zero_mul, add_zero] at hle
        by_contra! hne
        have := Nat.le_mul_of_pos_left t (Nat.pos_of_ne_zero hne); have := s₀.isLt; omega
      rw [Finset.sum_eq_zero fun u _ ↦ hall1 u] at hsum; omega
    let n : Fin t → ℕ := Function.update n' s₀ (n' s₀ - 1)
    have hn_pos : ∀ s : Fin t, 1 ≤ n s := fun s ↦ by
      by_cases hs : s = s₀
      · subst hs; simp only [n, Function.update_self]; omega
      · simp only [n, Function.update_of_ne hs]; exact hn' s
    have hn'_eq : n' = Function.update n s₀ (n s₀ + 1) := funext fun s ↦ by
      by_cases hs : s = s₀
      · subst hs; simp only [n, Function.update_self]; omega
      · simp only [n, Function.update_of_ne hs]
    have hsum_n : ∑ s : Fin t, (n s - 1) = M := by
      have h1 := Finset.add_sum_erase Finset.univ (fun s ↦ n s - 1) (Finset.mem_univ s₀)
      have h2 := Finset.add_sum_erase Finset.univ (fun s ↦ n' s - 1) (Finset.mem_univ s₀)
      have herase : ∑ s ∈ Finset.univ.erase s₀, (n s - 1) =
          ∑ s ∈ Finset.univ.erase s₀, (n' s - 1) :=
        Finset.sum_congr rfl fun s hs ↦ by
          simp only [n, Function.update_of_ne (Finset.ne_of_mem_erase hs)]
      have hs₀_sub : n s₀ - 1 + 1 = n' s₀ - 1 := by simp only [n, Function.update_self]; omega
      omega
    let y : ℕ := s₀.val + n s₀ * t
    have hy_eq : y = topElem t n' s₀ := by dsimp only [y, topElem, n]; rw [Function.update_self]
    have hy_gt : ∀ b ∈ flushedSet t n, b < y := by
      intro b hb
      simp only [flushedSet, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_range] at hb
      rcases hb with ⟨u, a, ha, rfl⟩
      by_cases hu : u = s₀
      · subst hu; have := Nat.mul_lt_mul_of_pos_right ha ht; dsimp only [y]; omega
      · have han' : a ≤ n' u - 1 := by simp only [n, Function.update_of_ne hu] at ha; omega
        have hle1 : u.val + a * t ≤ topElem t n' u :=
          Nat.add_le_add_left (Nat.mul_le_mul_right t han') u.val
        have hle2 := hs₀_max u (Finset.mem_univ u)
        have hne := topElem_ne_of_ne n' hu
        rw [hy_eq]; omega
    have hfl_eq : flushedSet t n' = insert y (flushedSet t n) := by
      ext b
      let u : Fin t := ⟨b % t, Nat.mod_lt b ht⟩
      have hb_eq : u.val + (b / t) * t = b := by
        dsimp only [u]; rw [mul_comm, add_comm]; exact Nat.div_add_mod b t
      rw [← hb_eq, Finset.mem_insert, add_mul_mem_flushedSet_iff u (b / t),
        add_mul_mem_flushedSet_iff u (b / t)]
      by_cases hu : u = s₀
      · subst hu; rw [hn'_eq, Function.update_self]; dsimp only [y]
        exact ⟨fun hlt ↦ (Nat.lt_succ_iff_lt_or_eq.mp hlt).symm.imp (fun hEq ↦ by rw [hEq]) id,
          fun h ↦ h.elim (fun hEq ↦ by rw [add_mul_injective ht u.val hEq]; omega) (by omega)⟩
      · rw [hn'_eq, Function.update_of_ne hu]
        refine ⟨Or.inr, fun h ↦ h.elim (fun hEq ↦ False.elim (hu (Fin.ext ?_))) id⟩
        have hm₁ : (u.val + b / t * t) % t = u.val := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.isLt]
        have hm₂ : y % t = s₀.val := by
          dsimp only [y]; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s₀.isLt]
        rw [← hm₁, hEq, hm₂]
    have hty : t ≤ y := le_trans (Nat.le_mul_of_pos_left t (hn_pos s₀)) (Nat.le_add_left _ _)
    have hyt_eq : y - t = topElem t n s₀ := by
      dsimp only [y, topElem]
      have := Nat.sub_mul (n s₀) 1 t; have := Nat.le_mul_of_pos_left t (hn_pos s₀); omega
    have hx₀_mem : y - t ∈ flushedSet t n := by
      rw [hyt_eq, topElem]
      exact (add_mul_mem_flushedSet_iff s₀ (n s₀ - 1)).mpr (by have := hn_pos s₀; omega)
    have hstep := eval_quotPolyOfFinset_insert_step ht hy_gt hx₀_mem hty
    rw [← hfl_eq, hyt_eq, prod_flushedSet_erase_step ht hn_pos s₀ hy_gt,
      prod_Icc_erase_one_sub_sq_div_sq ht hty, ← hyt_eq] at hstep
    set F : ℚ := ((y - t).factorial : ℚ) * ((y + t).factorial : ℚ) / (2 * (y.factorial : ℚ) ^ 2)
    have hF_ne : F ≠ 0 := by
      dsimp only [F]
      have : ((y - t).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have : ((y + t).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have : (y.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      positivity
    set P : ℚ := ∏ u ∈ Finset.univ.erase s₀,
      (((topElem t n u : ℚ) - (topElem t n s₀ : ℚ)) / ((topElem t n u : ℚ) - (y : ℚ)))
    have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u hu ↦ div_ne_zero
      (sub_ne_zero.mpr (Nat.cast_injective.ne (topElem_ne_of_ne n (Finset.ne_of_mem_erase hu))))
      (by
        have hlt : (topElem t n u : ℚ) < (y : ℚ) := Nat.cast_lt.mpr (hy_gt _ (by
          rw [topElem]; exact (add_mul_mem_flushedSet_iff u (n u - 1)).mpr
            (by have := hn_pos u; omega)))
        linarith)
    have hcancelF : (quotPolyOfFinset (flushedSet t n')).eval ((t : ℚ) ^ 2) * P =
        (-1 : ℚ) ^ (t - 1) * (quotPolyOfFinset (flushedSet t n)).eval ((t : ℚ) ^ 2) := by
      apply mul_right_cancel₀ hF_ne
      calc (quotPolyOfFinset (flushedSet t n')).eval ((t : ℚ) ^ 2) * P * F
          = (quotPolyOfFinset (flushedSet t n')).eval ((t : ℚ) ^ 2) * (F * P) := by ring
        _ = (quotPolyOfFinset (flushedSet t n)).eval ((t : ℚ) ^ 2) * ((-1 : ℚ) ^ (t - 1) * F) := by
            simpa only [hyt_eq] using hstep
        _ = (-1 : ℚ) ^ (t - 1) * (quotPolyOfFinset (flushedSet t n)).eval ((t : ℚ) ^ 2) * F := by
            ring
    have hP_inv : P⁻¹ = ∏ u ∈ Finset.univ.erase s₀,
        (((topElem t n u : ℚ) - (y : ℚ)) / ((topElem t n u : ℚ) - (topElem t n s₀ : ℚ))) := by
      dsimp only [P]; rw [← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun _ _ ↦ inv_div _ _
    have ih := eval_quotPolyOfFinset_flushedSet M ht hn_pos hsum_n
    calc (quotPolyOfFinset (flushedSet t n')).eval ((t : ℚ) ^ 2)
        = (quotPolyOfFinset (flushedSet t n')).eval ((t : ℚ) ^ 2) * P * P⁻¹ := by
            rw [mul_inv_cancel_right₀ hP_ne]
      _ = (-1 : ℚ) ^ (t - 1) * ((-1 : ℚ) ^ ((t - 1) * M) * vandermondeVal t n) * P⁻¹ := by
            rw [hcancelF, ih]
      _ = (-1 : ℚ) ^ ((t - 1) * (M + 1)) * (vandermondeVal t n * P⁻¹) := by
            rw [mul_add, mul_one, pow_add]; ring
      _ = (-1 : ℚ) ^ ((t - 1) * (M + 1)) * vandermondeVal t n' := by
            rw [hP_inv, hn'_eq, vandermondeVal_update_succ s₀]

private theorem prod_one_sub_sq_div_hookLength_sq_of_isCore_rat {t : ℕ} (ht : 1 ≤ t)
    {μ : YoungDiagram} (hμ : μ.IsCore t) :
    ∏ c ∈ μ.cells, (1 - (t : ℚ) ^ 2 / (μ.hookLength c : ℚ) ^ 2) =
      ∏ s : Fin t, ∏ u ∈ Finset.univ.filter (s < ·),
        ((((u.val : ℤ) + (t : ℤ) * μ.coreZeroSumCharge t ht u : ℤ) : ℚ) -
          (((s.val : ℤ) + (t : ℤ) * μ.coreZeroSumCharge t ht s : ℤ) : ℚ)) /
          ((u.val : ℚ) - (s.val : ℚ)) := by
  let d := μ.coreZeroSumCharge t ht
  let K : ℕ := μ.colLen 0 + 1
  let r : ℕ := K * t
  have hK : μ.colLen 0 + 1 ≤ K := le_rfl
  have hr : μ.colLen 0 ≤ r := by dsimp only [r]; nlinarith
  let n : Fin t → ℕ := fun s ↦ ((K : ℤ) + d s).toNat
  have hn_pos : ∀ s : Fin t, 1 ≤ n s := fun s ↦ by
    dsimp only [n, d]; have := one_le_add_coreZeroSumCharge ht hμ hK s; omega
  have hn_int : ∀ s : Fin t, (n s : ℤ) = (K : ℤ) + d s := fun s ↦ by
    dsimp only [n, d]; have := one_le_add_coreZeroSumCharge ht hμ hK s; omega
  have hB_eq : μ.paddedBetaSet r = flushedSet t n :=
    (paddedBetaSet_def μ r).trans (image_betaNumber_eq_biUnion_coreZeroSumCharge ht hμ hK)
  have hsum_n : ∑ s : Fin t, (n s - 1) = (K - 1) * t := by
    have hcard : ∑ s : Fin t, n s = K * t := by
      rw [← card_flushedSet ht n, ← hB_eq, card_paddedBetaSet]
    have hadd : ∑ s : Fin t, (n s - 1) + t = ∑ s : Fin t, n s := by
      calc ∑ s : Fin t, (n s - 1) + t
          = ∑ s : Fin t, (n s - 1) + ∑ _s : Fin t, 1 := by simp
        _ = ∑ s : Fin t, (n s - 1 + 1) := (Finset.sum_add_distrib).symm
        _ = ∑ s : Fin t, n s := Finset.sum_congr rfl fun s _ ↦ Nat.sub_add_cancel (hn_pos s)
    rw [Nat.sub_mul, one_mul]
    have : t ≤ K * t := Nat.le_mul_of_pos_left t (by dsimp only [K]; omega)
    omega
  have heval_cells : ∏ c ∈ μ.cells, (1 - (t : ℚ) ^ 2 / (μ.hookLength c : ℚ) ^ 2) =
      (quotPolyOfFinset (flushedSet t n)).eval ((t : ℚ) ^ 2) := by
    rw [← hB_eq, ← prod_cells_hookFactorPoly_eq_quotPolyOfFinset hr, Polynomial.eval_prod]
    exact Finset.prod_congr rfl fun c _ ↦ (eval_sq_hookFactorPoly t (μ.hookLength c)).symm
  have hsign : (-1 : ℚ) ^ ((t - 1) * ((K - 1) * t)) = 1 := by
    refine Even.neg_one_pow ?_
    have ht_even : Even (t * (t - 1)) := by
      rcases t with _ | k
      · omega
      · rw [Nat.add_sub_cancel, mul_comm]; exact Nat.even_mul_succ_self k
    rw [show (t - 1) * ((K - 1) * t) = t * (t - 1) * (K - 1) by ring]
    exact ht_even.mul_right (K - 1)
  rw [heval_cells, eval_quotPolyOfFinset_flushedSet ((K - 1) * t) ht hn_pos hsum_n,
    hsign, one_mul, vandermondeVal]
  refine Finset.prod_congr rfl fun s _ ↦ Finset.prod_congr rfl fun u _ ↦ ?_
  have htop_cast : ∀ w : Fin t,
      (topElem t n w : ℚ) =
        (((K : ℚ) - 1) * (t : ℚ)) + (((w.val : ℤ) + (t : ℤ) * d w : ℤ) : ℚ) := fun w ↦ by
    have hw : ((n w - 1 : ℕ) : ℤ) = (K : ℤ) - 1 + d w := by
      have := hn_pos w; have := hn_int w; omega
    have htop_z : ((topElem t n w : ℕ) : ℤ) =
        ((K : ℤ) - 1) * (t : ℤ) + ((w.val : ℤ) + (t : ℤ) * d w) := by
      dsimp only [topElem]; push_cast; rw [hw]; ring
    have hq := congrArg (Int.cast (R := ℚ)) htop_z
    push_cast at hq ⊢; linarith
  rw [htop_cast u, htop_cast s]; dsimp only [d]; ring

/-- **Han's hook–Vandermonde identity for $t$-core Young diagrams**: for $1 \le t$, any
characteristic-zero field $K$, and any $t$-core `μ` with zero-sum charge vector
$d = \mu.\mathrm{coreZeroSumCharge}\, t\, ht$,
$$\prod_{c \in \mu} \left(1 - \frac{t^2}{h_\mu(c)^2}\right) =
  \prod_{0 \le s < u < t} \frac{(u + t d_u) - (s + t d_s)}{u - s}.$$ -/
theorem prod_one_sub_sq_div_hookLength_sq_of_isCore {K : Type*} [Field K] [CharZero K]
    {t : ℕ} (ht : 1 ≤ t) {μ : YoungDiagram} (hμ : μ.IsCore t) :
    ∏ c ∈ μ.cells, (1 - (t : K) ^ 2 / (μ.hookLength c : K) ^ 2) =
      ∏ s : Fin t, ∏ u ∈ Finset.univ.filter (s < ·),
        ((((u.val : ℤ) + (t : ℤ) * μ.coreZeroSumCharge t ht u : ℤ) : K) -
          (((s.val : ℤ) + (t : ℤ) * μ.coreZeroSumCharge t ht s : ℤ) : K)) /
          ((u.val : K) - (s.val : K)) := by
  have hrat := congrArg (Rat.castHom K) (prod_one_sub_sq_div_hookLength_sq_of_isCore_rat ht hμ)
  simpa only [map_prod, map_sub, map_one, map_div₀, map_pow, map_natCast, map_intCast] using hrat

/-! ### Combined evaluation and concrete core / non-core witnesses -/

/-- **Combined Hook–Vandermonde evaluation at $z = t^2$**: over any characteristic-zero field $K$
and for every $1 \le t$ and Young diagram `μ`, $\prod_{c \in \mu} (1 - t^2 / h_\mu(c)^2)$ equals the
shifted Vandermonde ratio when `μ` is a $t$-core and $0$ otherwise. -/
theorem prod_one_sub_sq_div_hookLength_sq {K : Type*} [Field K] [CharZero K]
    {t : ℕ} (ht : 1 ≤ t) (μ : YoungDiagram) :
    ∏ c ∈ μ.cells, (1 - (t : K) ^ 2 / (μ.hookLength c : K) ^ 2) =
      if μ.IsCore t then
        ∏ s : Fin t, ∏ u ∈ Finset.univ.filter (s < ·),
          ((((u.val : ℤ) + (t : ℤ) * μ.coreZeroSumCharge t ht u : ℤ) : K) -
            (((s.val : ℤ) + (t : ℤ) * μ.coreZeroSumCharge t ht s : ℤ) : K)) /
            ((u.val : K) - (s.val : K))
      else 0 := by
  by_cases hμ : μ.IsCore t
  · rw [ite_eq_left hμ, prod_one_sub_sq_div_hookLength_sq_of_isCore ht hμ]
  · rw [ite_eq_right hμ, prod_one_sub_sq_div_hookLength_sq_of_not_isCore ht hμ]

/-- Rational specialization of `YoungDiagram.prod_one_sub_sq_div_hookLength_sq` over
$\mathbb{Q}$. -/
theorem prod_one_sub_sq_div_hookLength_sq_rat {t : ℕ} (ht : 1 ≤ t) (μ : YoungDiagram) :
    ∏ c ∈ μ.cells, (1 - (t : ℚ) ^ 2 / (μ.hookLength c : ℚ) ^ 2) =
      if μ.IsCore t then
        ∏ s : Fin t, ∏ u ∈ Finset.univ.filter (s < ·),
          ((((u.val : ℤ) + (t : ℤ) * μ.coreZeroSumCharge t ht u : ℤ) : ℚ) -
            (((s.val : ℤ) + (t : ℤ) * μ.coreZeroSumCharge t ht s : ℤ) : ℚ)) /
            ((u.val : ℚ) - (s.val : ℚ))
      else 0 :=
  prod_one_sub_sq_div_hookLength_sq ht μ

/-- Concrete $2$-core witness on $\mu = (2, 1)$ (`YoungDiagram.ofRowLens [2, 1]`) at $t = 2$:
$\prod_{c \in (2, 1)} (1 - 2^2 / h(c)^2) = 5$. -/
theorem prod_one_sub_sq_div_hookLength_sq_two_twoOne {K : Type*} [Field K] [CharZero K] :
    ∏ c ∈ (ofRowLens [2, 1] (by decide)).cells,
      (1 - (2 : K) ^ 2 / ((ofRowLens [2, 1] (by decide)).hookLength c : K) ^ 2) = 5 := by
  let μ := consRow 2 (horizontal 1) (by simp)
  have hrow0 : μ.rowLen 0 = 2 := rowLen_consRow_zero 2 (horizontal 1) _
  have hrow1 : μ.rowLen 1 = 1 :=
    (rowLen_consRow_succ 2 (horizontal 1) _ 0).trans (rowLen_horizontal_zero 1)
  have hrow_ge : ∀ k : ℕ, μ.rowLen (k + 2) = 0 := fun k ↦
    (rowLen_consRow_succ 2 (horizontal 1) _ (k + 1)).trans (rowLen_horizontal_succ 1 k)
  have hμ_eq : ofRowLens [2, 1] (by decide) = μ := by
    refine rowLen_injective (funext fun i ↦ ?_)
    rcases i with _ | _ | k
    · exact (rowLen_ofRowLens ⟨0, by decide⟩).trans hrow0.symm
    · exact (rowLen_ofRowLens ⟨1, by decide⟩).trans hrow1.symm
    · rw [hrow_ge k]
      by_contra hne
      have hmem := mem_ofRowLens.mp (mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne))
      simp at hmem
  rw [hμ_eq]
  have hcells : μ.cells = {(0, 0), (0, 1), (1, 0)} := by
    ext ⟨i, j⟩
    rw [μ.mem_cells, mem_iff_lt_rowLen]
    rcases i with _ | _ | k
    · simp only [hrow0, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_and,
        Nat.zero_ne_one, false_and, or_false]; omega
    · simp only [hrow1, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_and]; omega
    · simp [hrow_ge k]
  have hcol0 : μ.colLen 0 = 2 := by
    apply le_antisymm
    · by_contra! hgt
      have hmem : (2, 0) ∈ μ := mem_iff_lt_colLen.mpr hgt
      rw [mem_iff_lt_rowLen, hrow_ge 0] at hmem; omega
    · exact mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by rw [hrow1]; omega))
  have hcol1 : μ.colLen 1 = 1 := by
    apply le_antisymm
    · by_contra! hgt
      have hmem : (1, 1) ∈ μ := mem_iff_lt_colLen.mpr hgt
      rw [mem_iff_lt_rowLen, hrow1] at hmem; omega
    · exact mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by rw [hrow0]; omega))
  have hh00 : μ.hookLength (0, 0) = 3 := by
    simp only [hookLength_def, armLength_def, legLength_def, hrow0, hcol0]
  have hh01 : μ.hookLength (0, 1) = 1 := by
    simp only [hookLength_def, armLength_def, legLength_def, hrow0, hcol1]
  have hh10 : μ.hookLength (1, 0) = 1 := by
    simp only [hookLength_def, armLength_def, legLength_def, hrow1, hcol0]
  rw [hcells, Finset.prod_insert (by decide), Finset.prod_pair (by decide), hh00, hh01, hh10]
  norm_num

/-- Concrete $3$-core witness on $\mu = (2)$ (`YoungDiagram.horizontal 2`) at $t = 3$:
$\prod_{c \in (2)} (1 - 3^2 / h(c)^2) = 10$. -/
theorem prod_one_sub_sq_div_hookLength_sq_three_horizontal_two {K : Type*} [Field K] [CharZero K] :
    ∏ c ∈ (horizontal 2).cells, (1 - (3 : K) ^ 2 / ((horizontal 2).hookLength c : K) ^ 2) = 10 := by
  have hcells : (horizontal 2).cells = {(0, 0), (0, 1)} := by
    ext ⟨i, j⟩
    rw [mem_cells, mem_horizontal]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [hcells, Finset.prod_pair (by decide), hookLength_horizontal (by decide : 0 < 2),
    hookLength_horizontal (by decide : 1 < 2)]
  norm_num

/-- Concrete non-core witness on $\mu = (2)$ (`YoungDiagram.horizontal 2`) at $t = 2$:
$\prod_{c \in (2)} (1 - 2^2 / h(c)^2) = 0$. -/
theorem prod_one_sub_sq_div_hookLength_sq_two_horizontal_two {K : Type*} [Field K] [CharZero K] :
    ∏ c ∈ (horizontal 2).cells, (1 - (2 : K) ^ 2 / ((horizontal 2).hookLength c : K) ^ 2) = 0 := by
  rw [show (2 : K) = ((2 : ℕ) : K) by norm_num]
  exact prod_one_sub_sq_div_hookLength_sq_of_not_isCore (by decide : 1 ≤ 2)
    (not_isCore_horizontal (by decide) le_rfl)

end YoungDiagram

end
