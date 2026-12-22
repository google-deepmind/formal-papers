module

public import PaperLib.NumberTheory.MultipleZeta.HarmonicRegularization

import PaperLib.Analysis.SpecialFunctions.LogCosine
import PaperLib.NumberTheory.MultipleZeta.Duality
import PaperLib.NumberTheory.MultipleZeta.EvenTwoProduct
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Ascending Multiple Hurwitz Zeta Values and Hoffman's Multiple $t$-Values

This module develops ascending-index multiple Hurwitz zeta values
$\zeta(k_1, \dots, k_r; a_1, \dots, a_r)$ and Hoffman's odd-denominator variant of multiple zeta
values, the ascending multiple $t$-values $t(k_1, \dots, k_r)$, together with their summability
criteria, depth-$1$ evaluations, Hoffman's odd Euler identity in weight $3$, and the Weierstrass
cosine generating series and closed-form evaluations on repeated blocks of twos $\{2\}^n$:

1. **Ascending multiple Hurwitz zeta values**:
   - `MultipleZeta.mzv_eq_tsum` and `MultipleZeta.summable_mzv`: ascending-tuple series
     representation and unconditional summability of `MultipleZeta.mzv` via index reversal.
   - `MultipleZeta.multipleHurwitzZeta`: ascending series
     $\sum_{0 \le u_1 < \dots < u_r} \prod_{i=1}^r (u_i + 1 + a_i)^{-k_i}$, with depth-$0$ and
     depth-$1$ reductions, agreement with `MultipleZeta.mzv` at $a = []$, and summability,
     nonnegativity, and strict positivity for admissible $k$ when $a_i > -1$.
2. **Ascending multiple $t$-values**:
   - `MultipleZeta.multipleTValue`: Hoffman's odd multiple zeta value
     $t(k_1, \dots, k_r) = \sum_{0 \le u_1 < \dots < u_r} \prod_{i=1}^r (2 u_i + 1)^{-k_i}$,
     its bridge $t(k) = 2^{-|k|}\,\zeta(k; -1/2, \dots, -1/2)$ to
     `MultipleZeta.multipleHurwitzZeta`, its reindexing over strictly increasing tuples of odd
     natural numbers via `MultipleZeta.strictMonoOddEquiv`, summability, strict positivity, and the
     comparison inequality $t(k) \le \zeta(k)$.
3. **Depth-$1$ evaluations and Hoffman's odd Euler identity**:
   - `MultipleZeta.mzv_one_two`: Euler's ascending identity $\zeta(1, 2) = \zeta(3)$.
   - `MultipleZeta.multipleTValue_singleton_eq_mzv`,
     `MultipleZeta.multipleTValue_singleton_eq_riemannZeta`, and `MultipleZeta.multipleTValue_two`:
     $t(k) = (1 - 2^{-k})\,\zeta(k)$ for $k \ge 2$ and $t(2) = \pi^2 / 8$.
   - `MultipleZeta.multipleTValue_one_two`: Hoffman's odd Euler identity
     $t(1, 2) = -\frac{1}{2}\,t(3) + t(2)\,\log 2$, proved elementarily by parity-sector splitting
     and finite partial-fraction telescoping.
4. **Repeated blocks of twos**:
   - `MultipleZeta.mzv_replicate_two`,
     `MultipleZeta.hasSum_neg_one_pow_mul_multipleTValue_replicate_two_cos`, and
     `MultipleZeta.multipleTValue_replicate_two`: Weierstrass cosine product generating series
     $\sum_{n=0}^\infty (-1)^n t(\{2\}^n)\,x^{2n} = \cos(\pi x / 2)$ and closed evaluations
     $\zeta(\{2\}^n) = \frac{\pi^{2n}}{(2n + 1)!}$ and
     $t(\{2\}^n) = \frac{\pi^{2n}}{2^{2n}\,(2n)!}$.

## Main declarations

- `MultipleZeta.multipleHurwitzZeta`, `MultipleZeta.multipleHurwitzZeta_def`,
  `MultipleZeta.multipleHurwitzZeta_nil`, `MultipleZeta.multipleHurwitzZeta_singleton`,
  `MultipleZeta.summable_multipleHurwitzZeta`, `MultipleZeta.multipleHurwitzZeta_nonneg`,
  `MultipleZeta.multipleHurwitzZeta_pos`
- `MultipleZeta.multipleTValue`, `MultipleZeta.multipleTValue_def`,
  `MultipleZeta.multipleTValue_nil`, `MultipleZeta.multipleTValue_singleton`,
  `MultipleZeta.multipleTValue_eq_two_zpow_mul_multipleHurwitzZeta`,
  `MultipleZeta.strictMonoOddEquiv`, `MultipleZeta.multipleTValue_eq_tsum_odd`,
  `MultipleZeta.summable_multipleTValue`, `MultipleZeta.multipleTValue_nonneg`,
  `MultipleZeta.multipleTValue_pos`, `MultipleZeta.multipleTValue_le_mzv`
- `MultipleZeta.mzv_one_two`, `MultipleZeta.multipleTValue_singleton_eq_mzv`,
  `MultipleZeta.multipleTValue_singleton_eq_riemannZeta`, `MultipleZeta.multipleTValue_two`,
  `MultipleZeta.multipleTValue_one_two`
- `MultipleZeta.mzv_replicate_two`,
  `MultipleZeta.hasSum_neg_one_pow_mul_multipleTValue_replicate_two_cos`,
  `MultipleZeta.multipleTValue_replicate_two`
-/

public section

namespace MultipleZeta

open Filter Finset
open scoped Topology

/-! ### Ascending Multiple Hurwitz Zeta Values -/

section AscendingMZVAndHurwitz

private def strictMonoFinZeroEquiv : {u : Fin 0 → ℕ // StrictMono u} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨Fin.elim0, fun i ↦ i.elim0⟩
  left_inv _ := Subtype.ext (funext fun i ↦ i.elim0)
  right_inv _ := rfl

private def strictMonoFinOneEquiv : {u : Fin 1 → ℕ // StrictMono u} ≃ ℕ where
  toFun u := u.val 0
  invFun n := ⟨fun _ ↦ n, fun i j hij ↦ absurd (Subsingleton.elim i j) hij.ne⟩
  left_inv u := Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i])
  right_inv _ := rfl

private def strictMonoRevListEquiv (k : List ℕ) :
    {u : Fin k.length → ℕ // StrictMono u} ≃ {v : Fin k.reverse.length → ℕ // StrictAnti v} where
  toFun u :=
    ⟨fun i ↦ u.val (i.cast List.length_reverse).rev,
      fun _ _ hij ↦ u.property (by rw [Fin.rev_lt_rev]; exact hij)⟩
  invFun v :=
    ⟨fun j ↦ v.val (j.rev.cast List.length_reverse.symm),
      fun j₁ j₂ hj ↦ v.property (by
        change j₂.rev.val < j₁.rev.val
        rw [← Fin.lt_def, Fin.rev_lt_rev]
        exact hj)⟩
  left_inv u := Subtype.ext (funext fun j ↦ by
    dsimp only
    exact congrArg u.val (Fin.ext (by simp)))
  right_inv v := Subtype.ext (funext fun i ↦ by
    dsimp only
    exact congrArg v.val (Fin.ext (by simp)))

private lemma getElem_eq_of_eq {α : Type*} (l : List α) {a b : ℕ}
    {ha : a < l.length} {hb : b < l.length} (h : a = b) : l[a] = l[b] := by
  subst h
  rfl

private lemma prod_strictMonoRevListEquiv (k : List ℕ)
    (u : {u : Fin k.length → ℕ // StrictMono u}) :
    (∏ i : Fin k.reverse.length,
        1 / ((((strictMonoRevListEquiv k u).val i : ℝ) + 1) ^ k.reverse[i])) =
      ∏ j : Fin k.length, 1 / (((u.val j : ℝ) + 1) ^ k[j]) := by
  let e : Fin k.length ≃ Fin k.reverse.length :=
    Fin.revPerm.trans (finCongr List.length_reverse.symm)
  rw [← e.prod_comp (fun i : Fin k.reverse.length ↦
    1 / ((((strictMonoRevListEquiv k u).val i : ℝ) + 1) ^ k.reverse[i]))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  change 1 / ((((strictMonoRevListEquiv k u).val (e j) : ℝ) + 1) ^ k.reverse[e j]) =
    1 / (((u.val j : ℝ) + 1) ^ k[j])
  have h1 : (strictMonoRevListEquiv k u).val (e j) = u.val j := by
    dsimp only [e, Equiv.trans_apply, strictMonoRevListEquiv, Equiv.coe_fn_mk]
    exact congrArg u.val (Fin.ext (by simp))
  have h2 : k.reverse[e j] = k[j] := by
    rw [Fin.getElem_fin, Fin.getElem_fin, List.getElem_reverse]
    exact getElem_eq_of_eq k (by
      simp only [e, Equiv.trans_apply, Fin.revPerm_apply, finCongr_apply, Fin.val_cast, Fin.val_rev]
      omega)
  rw [h1, h2]

/-- Ascending-tuple series representation of `MultipleZeta.mzv`:
$\zeta(k_1, \dots, k_r) = \sum_{0 \le u_1 < \dots < u_r} \prod_{i=1}^r (u_i + 1)^{-k_i}$. -/
theorem mzv_eq_tsum (k : List ℕ) :
    mzv k =
      ∑' u : {u : Fin k.length → ℕ // StrictMono u},
        ∏ i : Fin k.length, 1 / (((u.val i : ℝ) + 1) ^ k[i]) := by
  rw [mzv_def, multipleZeta_def, ← (strictMonoRevListEquiv k).tsum_eq]
  exact tsum_congr (prod_strictMonoRevListEquiv k)

/-- Unconditional summability of the ascending-tuple series defining `MultipleZeta.mzv` for every
admissible index $k$ (all entries $\ge 1$, and $k_r \ge 2$ when $k \ne []$). -/
theorem summable_mzv {k : List ℕ} (hk : ∀ c ∈ k, 1 ≤ c)
    (hlast : ∀ h : k ≠ [], 2 ≤ k.getLast h) :
    Summable (fun u : {u : Fin k.length → ℕ // StrictMono u} ↦
      ∏ i : Fin k.length, 1 / (((u.val i : ℝ) + 1) ^ k[i])) := by
  have hkrev : ∀ c ∈ k.reverse, 1 ≤ c := fun c hc ↦ hk c (List.mem_reverse.mp hc)
  have hhead : ∀ hne : k.reverse ≠ [], 2 ≤ k.reverse.head hne := fun hne ↦ by
    have hne' : k ≠ [] := fun h0 ↦ hne (by simp [h0])
    rw [List.head_reverse]
    exact hlast hne'
  have hsum := (strictMonoRevListEquiv k).summable_iff.mpr (summable_multipleZeta hkrev hhead)
  exact hsum.congr (prod_strictMonoRevListEquiv k)

/-- Every ascending multiple zeta value `MultipleZeta.mzv` is nonnegative. -/
theorem mzv_nonneg (k : List ℕ) : 0 ≤ mzv k := by
  rw [mzv_eq_tsum]
  exact tsum_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity

/-- For every admissible index $k$, `MultipleZeta.mzv` is strictly positive. -/
theorem mzv_pos {k : List ℕ} (hk : ∀ c ∈ k, 1 ≤ c)
    (hlast : ∀ h : k ≠ [], 2 ≤ k.getLast h) : 0 < mzv k := by
  rw [mzv_eq_tsum]
  let u₀ : {u : Fin k.length → ℕ // StrictMono u} := ⟨fun i ↦ (i : ℕ), fun _ _ hij ↦ hij⟩
  have hu₀ : 0 < ∏ i : Fin k.length, 1 / (((u₀.val i : ℝ) + 1) ^ k[i]) :=
    Finset.prod_pos fun i _ ↦ by dsimp only [u₀]; positivity
  exact lt_of_lt_of_le hu₀ ((summable_mzv hk hlast).le_tsum u₀ fun _ _ ↦
    Finset.prod_nonneg fun _ _ ↦ by positivity)

/-- The ascending multiple Hurwitz zeta value
$\zeta(k_1, \dots, k_r; a_1, \dots, a_r) = \sum_{0 \le u_1 < \dots < u_r}
\prod_{i=1}^r \frac{1}{(u_i + 1 + a_i)^{k_i}},$
where shift entries default to $0$ beyond the length of $a$ via `List.getD`. -/
@[expose]
noncomputable def multipleHurwitzZeta (k : List ℕ) (a : List ℝ) : ℝ :=
  ∑' u : {u : Fin k.length → ℕ // StrictMono u},
    ∏ i : Fin k.length, 1 / (((u.val i : ℝ) + 1 + a.getD (i : ℕ) 0) ^ k[i])

/-- Explicit series definition of `MultipleZeta.multipleHurwitzZeta` over strictly monotone tuples
$u : \mathrm{Fin}\,k.\mathrm{length} \to \mathbb{N}$. -/
theorem multipleHurwitzZeta_def (k : List ℕ) (a : List ℝ) :
    multipleHurwitzZeta k a =
      ∑' u : {u : Fin k.length → ℕ // StrictMono u},
        ∏ i : Fin k.length, 1 / (((u.val i : ℝ) + 1 + a.getD (i : ℕ) 0) ^ k[i]) :=
  rfl

/-- At empty weight list `[]`, `MultipleZeta.multipleHurwitzZeta` evaluates to $1$ for any shift
list $a$. -/
@[simp, grind =]
theorem multipleHurwitzZeta_nil (a : List ℝ) : multipleHurwitzZeta [] a = 1 := by
  rw [multipleHurwitzZeta_def]
  dsimp only [List.length_nil]
  rw [← strictMonoFinZeroEquiv.symm.tsum_eq, tsum_fintype]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.univ_eq_empty, Finset.prod_empty,
    Finset.sum_const, Finset.card_singleton, one_smul]

/-- In depth $1$, `MultipleZeta.multipleHurwitzZeta` at `[k]` and `[a]` equals the classical
Hurwitz zeta series $\sum_{n=0}^\infty \frac{1}{(n + 1 + a)^k}$. -/
@[simp, grind =]
theorem multipleHurwitzZeta_singleton (k : ℕ) (a : ℝ) :
    multipleHurwitzZeta [k] [a] = ∑' n : ℕ, 1 / ((n + 1 + a : ℝ) ^ k) := by
  rw [multipleHurwitzZeta_def]
  dsimp only [List.length_cons, List.length_nil, Nat.zero_add]
  rw [← strictMonoFinOneEquiv.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [Fin.prod_univ_one]
  rfl

/-- With empty shift list `[]`, `MultipleZeta.multipleHurwitzZeta` reduces to
`MultipleZeta.mzv`. -/
@[simp, grind =]
theorem multipleHurwitzZeta_nil_right (k : List ℕ) : multipleHurwitzZeta k [] = mzv k := by
  rw [multipleHurwitzZeta_def, mzv_eq_tsum]
  exact tsum_congr fun _ ↦ Finset.prod_congr rfl fun _ _ ↦ by simp

/-- For any admissible weight list $k$ and shift list $a$ satisfying $a_i > -1$ for all
$i < k.\mathrm{length}$, the series defining `MultipleZeta.multipleHurwitzZeta` is summable. -/
theorem summable_multipleHurwitzZeta {k : List ℕ} {a : List ℝ}
    (hk : ∀ c ∈ k, 1 ≤ c) (hlast : ∀ h : k ≠ [], 2 ≤ k.getLast h)
    (ha : ∀ i : Fin k.length, -1 < a.getD (i : ℕ) 0) :
    Summable (fun u : {u : Fin k.length → ℕ // StrictMono u} ↦
      ∏ i : Fin k.length, 1 / (((u.val i : ℝ) + 1 + a.getD (i : ℕ) 0) ^ k[i])) := by
  let C : ℝ := ∏ i : Fin k.length, ((min (1 : ℝ) (1 + a.getD (i : ℕ) 0)) ^ k[i])⁻¹
  have hden_pos : ∀ (n : ℕ) (i : Fin k.length), 0 < (n : ℝ) + 1 + a.getD (i : ℕ) 0 := fun n i ↦ by
    linarith [ha i, Nat.cast_nonneg (α := ℝ) n]
  refine Summable.of_nonneg_of_le
    (fun u ↦ Finset.prod_nonneg fun i _ ↦ by have := hden_pos (u.val i) i; positivity)
    (fun u ↦ ?_) ((summable_mzv hk hlast).mul_left C)
  dsimp only [C]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀
    (fun i _ ↦ by have := hden_pos (u.val i) i; positivity) fun i _ ↦ ?_
  set c : ℝ := min 1 (1 + a.getD (i : ℕ) 0)
  have hc_pos : 0 < c := lt_min zero_lt_one (by linarith [ha i])
  have hlin : c * ((u.val i : ℝ) + 1) ≤ (u.val i : ℝ) + 1 + a.getD (i : ℕ) 0 := by
    have hmul : c * (u.val i : ℝ) ≤ 1 * (u.val i : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg (u.val i))
    linarith [min_le_right (1 : ℝ) (1 + a.getD (i : ℕ) 0)]
  have hpow : (c * ((u.val i : ℝ) + 1)) ^ k[i] ≤ ((u.val i : ℝ) + 1 + a.getD (i : ℕ) 0) ^ k[i] :=
    pow_le_pow_left₀ (by positivity) hlin k[i]
  simpa only [mul_pow, one_div, mul_inv] using
    one_div_le_one_div_of_le (by positivity : 0 < (c * ((u.val i : ℝ) + 1)) ^ k[i]) hpow

/-- Whenever every shift parameter satisfies $a_i > -1$ for $i < k.\mathrm{length}$,
`MultipleZeta.multipleHurwitzZeta` is nonnegative. -/
theorem multipleHurwitzZeta_nonneg {k : List ℕ} {a : List ℝ}
    (ha : ∀ i : Fin k.length, -1 < a.getD (i : ℕ) 0) :
    0 ≤ multipleHurwitzZeta k a := by
  rw [multipleHurwitzZeta_def]
  refine tsum_nonneg fun u ↦ Finset.prod_nonneg fun i _ ↦ ?_
  have hi : 0 < (u.val i : ℝ) + 1 + a.getD (i : ℕ) 0 := by
    linarith [ha i, Nat.cast_nonneg (α := ℝ) (u.val i)]
  positivity

/-- For any admissible weight list $k$ and shift list $a$ satisfying $a_i > -1$ for all
$i < k.\mathrm{length}$, `MultipleZeta.multipleHurwitzZeta` is strictly positive. -/
theorem multipleHurwitzZeta_pos {k : List ℕ} {a : List ℝ}
    (hk : ∀ c ∈ k, 1 ≤ c) (hlast : ∀ h : k ≠ [], 2 ≤ k.getLast h)
    (ha : ∀ i : Fin k.length, -1 < a.getD (i : ℕ) 0) :
    0 < multipleHurwitzZeta k a := by
  rw [multipleHurwitzZeta_def]
  let u₀ : {u : Fin k.length → ℕ // StrictMono u} := ⟨fun i ↦ (i : ℕ), fun _ _ hij ↦ hij⟩
  have hu₀_pos : 0 < ∏ i : Fin k.length, 1 / (((u₀.val i : ℝ) + 1 + a.getD (i : ℕ) 0) ^ k[i]) := by
    refine Finset.prod_pos fun i _ ↦ ?_
    dsimp only [u₀]
    have hi : 0 < ((i : ℕ) : ℝ) + 1 + a.getD (i : ℕ) 0 := by
      linarith [ha i, Nat.cast_nonneg (α := ℝ) (i : ℕ)]
    positivity
  refine lt_of_lt_of_le hu₀_pos
    ((summable_multipleHurwitzZeta hk hlast ha).le_tsum u₀ fun u _ ↦
      Finset.prod_nonneg fun i _ ↦ ?_)
  have hi : 0 < (u.val i : ℝ) + 1 + a.getD (i : ℕ) 0 := by
    linarith [ha i, Nat.cast_nonneg (α := ℝ) (u.val i)]
  positivity

end AscendingMZVAndHurwitz

/-! ### Ascending Multiple $t$-Values -/

section MultipleTValues

/-- Hoffman's ascending multiple $t$-value (the odd-denominator variant of `MultipleZeta.mzv`):
$t(k_1, \dots, k_r) = \sum_{0 \le u_1 < \dots < u_r} \prod_{i=1}^r \frac{1}{(2 u_i + 1)^{k_i}}$. -/
@[expose]
noncomputable def multipleTValue (k : List ℕ) : ℝ :=
  ∑' u : {u : Fin k.length → ℕ // StrictMono u},
    ∏ i : Fin k.length, 1 / ((2 * (u.val i : ℝ) + 1) ^ k[i])

/-- Explicit series definition of `MultipleZeta.multipleTValue` over strictly monotone tuples
$u : \mathrm{Fin}\,k.\mathrm{length} \to \mathbb{N}$. -/
theorem multipleTValue_def (k : List ℕ) :
    multipleTValue k =
      ∑' u : {u : Fin k.length → ℕ // StrictMono u},
        ∏ i : Fin k.length, 1 / ((2 * (u.val i : ℝ) + 1) ^ k[i]) :=
  rfl

/-- At empty weight list `[]`, `MultipleZeta.multipleTValue` evaluates to $1$. -/
@[simp, grind =]
theorem multipleTValue_nil : multipleTValue [] = 1 := by
  rw [multipleTValue_def]
  dsimp only [List.length_nil]
  rw [← strictMonoFinZeroEquiv.symm.tsum_eq, tsum_fintype]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.univ_eq_empty, Finset.prod_empty,
    Finset.sum_const, Finset.card_singleton, one_smul]

/-- In depth $1$, `MultipleZeta.multipleTValue` at `[k]` equals the odd Dirichlet series
$\sum_{n=0}^\infty \frac{1}{(2n + 1)^k}$. -/
@[simp, grind =]
theorem multipleTValue_singleton (k : ℕ) :
    multipleTValue [k] = ∑' n : ℕ, 1 / ((2 * (n : ℝ) + 1) ^ k) := by
  rw [multipleTValue_def]
  dsimp only [List.length_cons, List.length_nil, Nat.zero_add]
  rw [← strictMonoFinOneEquiv.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [Fin.prod_univ_one]
  rfl

private lemma fin_sum_getElem_eq_list_sum (k : List ℕ) :
    (∑ i : Fin k.length, k[i]) = k.sum := by
  induction k with
  | nil => simp
  | cons c t ih =>
    dsimp only [List.length_cons]
    rw [Fin.sum_univ_succ, List.sum_cons, ← ih]
    rfl

/-- Bridge expressing `MultipleZeta.multipleTValue` as a rescaled multiple Hurwitz zeta value at
shift $(-1/2, \dots, -1/2)$:
$t(k_1, \dots, k_r) = 2^{-(k_1 + \dots + k_r)}\,\zeta(k_1, \dots, k_r; -1/2, \dots, -1/2)$. -/
theorem multipleTValue_eq_two_zpow_mul_multipleHurwitzZeta (k : List ℕ) :
    multipleTValue k =
      (2 : ℝ) ^ (-(k.sum : ℤ)) * multipleHurwitzZeta k (List.replicate k.length (-1 / 2)) := by
  rw [multipleTValue_def, multipleHurwitzZeta_def, ← tsum_mul_left]
  refine tsum_congr fun u ↦ ?_
  have hterm : ∀ i : Fin k.length,
      1 / (((u.val i : ℝ) + 1 + (List.replicate k.length (-1 / 2 : ℝ)).getD (i : ℕ) 0) ^ k[i]) =
        (2 : ℝ) ^ k[i] * (1 / ((2 * (u.val i : ℝ) + 1) ^ k[i])) := fun i ↦ by
    have hlt : (i : ℕ) < (List.replicate k.length (-1 / 2 : ℝ)).length := by simp [i.isLt]
    have hget : (List.replicate k.length (-1 / 2 : ℝ)).getD (i : ℕ) 0 = -1 / 2 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
        List.getElem_replicate]
    rw [hget, show (u.val i : ℝ) + 1 + (-1 / 2 : ℝ) = (2 * (u.val i : ℝ) + 1) / 2 by ring, div_pow]
    have hden : (2 * (u.val i : ℝ) + 1) ^ k[i] ≠ 0 := by positivity
    field_simp [hden]
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, fin_sum_getElem_eq_list_sum, ← mul_assoc]
  have hcancel : (2 : ℝ) ^ (-(k.sum : ℤ)) * (2 : ℝ) ^ k.sum = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero]
  rw [hcancel, one_mul]

/-- Canonical bijection between strictly monotone tuples $u : \mathrm{Fin}\,r \to \mathbb{N}$ and
strictly monotone tuples of odd natural numbers $m_i = 2 u_i + 1$. -/
@[expose]
def strictMonoOddEquiv (r : ℕ) :
    {u : Fin r → ℕ // StrictMono u} ≃ {m : Fin r → ℕ // StrictMono m ∧ ∀ i, Odd (m i)} where
  toFun u :=
    ⟨fun i ↦ 2 * u.val i + 1,
      ⟨fun i j hij ↦ by dsimp only; have h := u.property hij; omega, fun i ↦ ⟨u.val i, rfl⟩⟩⟩
  invFun m :=
    ⟨fun i ↦ m.val i / 2, fun i j hij ↦ by
      dsimp only
      obtain ⟨a, ha⟩ := m.property.2 i
      obtain ⟨b, hb⟩ := m.property.2 j
      have hlt := m.property.1 hij
      omega⟩
  left_inv u := Subtype.ext (funext fun i ↦ by dsimp only; omega)
  right_inv m := Subtype.ext (funext fun i ↦ by
    dsimp only
    obtain ⟨a, ha⟩ := m.property.2 i
    omega)

/-- Evaluating `MultipleZeta.strictMonoOddEquiv` at index $i$ gives $2 u_i + 1$. -/
@[simp, grind =]
theorem strictMonoOddEquiv_apply (r : ℕ) (u : {u : Fin r → ℕ // StrictMono u}) (i : Fin r) :
    (strictMonoOddEquiv r u).val i = 2 * u.val i + 1 :=
  rfl

/-- Evaluating the inverse of `MultipleZeta.strictMonoOddEquiv` at index $i$ gives
$\lfloor m_i / 2 \rfloor$. -/
@[simp, grind =]
theorem strictMonoOddEquiv_symm_apply (r : ℕ)
    (m : {m : Fin r → ℕ // StrictMono m ∧ ∀ i, Odd (m i)}) (i : Fin r) :
    ((strictMonoOddEquiv r).symm m).val i = m.val i / 2 :=
  rfl

/-- Representation of `MultipleZeta.multipleTValue` as an ascending sum over strictly monotone
tuples of odd natural numbers $1 \le m_1 < \dots < m_r$:
$t(k_1, \dots, k_r) = \sum_{0 < m_1 < \dots < m_r,\, m_i\text{ odd}} \prod_{i=1}^r m_i^{-k_i}$. -/
theorem multipleTValue_eq_tsum_odd (k : List ℕ) :
    multipleTValue k =
      ∑' m : {m : Fin k.length → ℕ // StrictMono m ∧ ∀ i, Odd (m i)},
        ∏ i : Fin k.length, 1 / ((m.val i : ℝ) ^ k[i]) := by
  rw [multipleTValue_def, ← (strictMonoOddEquiv k.length).tsum_eq]
  refine tsum_congr fun u ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  rw [strictMonoOddEquiv_apply]
  push_cast
  rfl

/-- Unconditional summability of the series defining `MultipleZeta.multipleTValue` for every
admissible index $k$ (all entries $\ge 1$, and $k_r \ge 2$ when $k \ne []$). -/
theorem summable_multipleTValue {k : List ℕ} (hk : ∀ c ∈ k, 1 ≤ c)
    (hlast : ∀ h : k ≠ [], 2 ≤ k.getLast h) :
    Summable (fun u : {u : Fin k.length → ℕ // StrictMono u} ↦
      ∏ i : Fin k.length, 1 / ((2 * (u.val i : ℝ) + 1) ^ k[i])) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
    (fun u ↦ Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_)
    (summable_mzv hk hlast)
  have hle : (u.val i : ℝ) + 1 ≤ 2 * (u.val i : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) (u.val i)]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hle k[i])

/-- Every ascending multiple $t$-value `MultipleZeta.multipleTValue` is nonnegative. -/
theorem multipleTValue_nonneg (k : List ℕ) : 0 ≤ multipleTValue k := by
  rw [multipleTValue_def]
  exact tsum_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity

/-- For every admissible index $k$, `MultipleZeta.multipleTValue` is strictly positive. -/
theorem multipleTValue_pos {k : List ℕ} (hk : ∀ c ∈ k, 1 ≤ c)
    (hlast : ∀ h : k ≠ [], 2 ≤ k.getLast h) : 0 < multipleTValue k := by
  rw [multipleTValue_def]
  let u₀ : {u : Fin k.length → ℕ // StrictMono u} := ⟨fun i ↦ (i : ℕ), fun _ _ hij ↦ hij⟩
  have hu₀ : 0 < ∏ i : Fin k.length, 1 / ((2 * (u₀.val i : ℝ) + 1) ^ k[i]) :=
    Finset.prod_pos fun i _ ↦ by dsimp only [u₀]; positivity
  exact lt_of_lt_of_le hu₀ ((summable_multipleTValue hk hlast).le_tsum u₀ fun _ _ ↦
    Finset.prod_nonneg fun _ _ ↦ by positivity)

/-- For every admissible index $k$, `MultipleZeta.multipleTValue` is bounded above by
`MultipleZeta.mzv`: $t(k) \le \zeta(k)$. -/
theorem multipleTValue_le_mzv {k : List ℕ} (hk : ∀ c ∈ k, 1 ≤ c)
    (hlast : ∀ h : k ≠ [], 2 ≤ k.getLast h) :
    multipleTValue k ≤ mzv k := by
  rw [multipleTValue_def, mzv_eq_tsum]
  refine (summable_multipleTValue hk hlast).tsum_le_tsum (fun u ↦ ?_) (summable_mzv hk hlast)
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
  have hle : (u.val i : ℝ) + 1 ≤ 2 * (u.val i : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) (u.val i)]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hle k[i])

end MultipleTValues

/-! ### Depth-One Evaluations and Hoffman's Odd Euler Identity -/

section DepthOneAndEuler

/-- Euler's ascending multiple zeta identity: $\zeta(1, 2) = \zeta(3)$. -/
theorem mzv_one_two : mzv [1, 2] = mzv [3] := by
  rw [mzv_def, mzv_def]
  exact multipleZeta_two_one_eq_three

/-- In depth $1$, for every integer $k \ge 2$,
$t(k) = (1 - 2^{-k})\,\zeta(k)$. -/
theorem multipleTValue_singleton_eq_mzv {k : ℕ} (hk : 2 ≤ k) :
    multipleTValue [k] = (1 - 1 / (2 : ℝ) ^ k) * mzv [k] := by
  let f : ℕ → ℝ := fun n ↦ 1 / ((n + 1 : ℝ) ^ k)
  have hf : Summable f := by
    have hp : Summable (fun n : ℕ ↦ ((n : ℝ) ^ k)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by omega : 1 < k)
    exact ((summable_nat_add_iff 1).mpr hp).congr fun n ↦ by simp [f, one_div]
  have hev : Summable (fun m : ℕ ↦ f (2 * m)) := hf.comp_injective fun _ _ h ↦ by omega
  have hod : Summable (fun m : ℕ ↦ f (2 * m + 1)) := hf.comp_injective fun _ _ h ↦ by omega
  have hsplit : mzv [k] = multipleTValue [k] + (1 / (2 : ℝ) ^ k) * mzv [k] := by
    conv_lhs => rw [mzv_singleton, ← tsum_even_add_odd hev hod]
    congr 1
    · rw [multipleTValue_singleton]
      exact tsum_congr fun m ↦ by dsimp only [f]; push_cast; rfl
    · rw [mzv_singleton, ← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      dsimp only [f]
      have h2m : ((2 * m + 1 : ℕ) + 1 : ℝ) = 2 * ((m : ℝ) + 1) := by push_cast; ring
      rw [h2m, mul_pow, one_div_mul_one_div]
  linarith

/-- Complex `riemannZeta` form of the depth-$1$ multiple $t$-value evaluation for $k \ge 2$:
$(t(k) : \mathbb{C}) = (1 - 2^{-k})\,\zeta_{\mathrm{Riemann}}(k)$. -/
theorem multipleTValue_singleton_eq_riemannZeta {k : ℕ} (hk : 2 ≤ k) :
    (multipleTValue [k] : ℂ) = (1 - 1 / (2 : ℂ) ^ k) * riemannZeta k := by
  rw [multipleTValue_singleton_eq_mzv hk, Complex.ofReal_mul, mzv_singleton_eq_riemannZeta hk]
  congr 1
  push_cast
  rfl

/-- Evaluation of the weight-$2$ multiple $t$-value: $t(2) = \pi^2 / 8$. -/
theorem multipleTValue_two : multipleTValue [2] = Real.pi ^ 2 / 8 := by
  rw [multipleTValue_singleton_eq_mzv (by decide : 2 ≤ 2), mzv_two]
  ring

private def strictMonoFinTwoEquiv :
    {u : Fin 2 → ℕ // StrictMono u} ≃ Σ n : ℕ, Fin n where
  toFun u := ⟨u.val 1, ⟨u.val 0, u.property Fin.zero_lt_one⟩⟩
  invFun p :=
    ⟨![p.2.val, p.1], fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact (lt_irrefl _ hij).elim
      · exact p.2.isLt
      · exact (not_lt_of_ge (Fin.zero_le 1) hij).elim
      · exact (lt_irrefl _ hij).elim⟩
  left_inv u := Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl)
  right_inv p := by ext <;> rfl

private lemma tsum_sigma_nonneg {α : Type*} {β : α → Type*} {f : (Σ x, β x) → ℝ}
    (hf : ∀ z, 0 ≤ f z) (hβ : ∀ x, Summable (fun y ↦ f ⟨x, y⟩)) :
    (∑' z : Σ x, β x, f z) = ∑' x : α, ∑' y : β x, f ⟨x, y⟩ := by
  by_cases h : Summable f
  · exact h.tsum_sigma' hβ
  · have h' : ¬ Summable (fun x ↦ ∑' y, f ⟨x, y⟩) :=
      fun h₂ ↦ h ((summable_sigma_of_nonneg hf).mpr ⟨hβ, h₂⟩)
    rw [tsum_eq_zero_of_not_summable h, tsum_eq_zero_of_not_summable h']

private lemma tsum_strictMonoFinTwo_eq {a b : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) :
    (∑' u : {u : Fin 2 → ℕ // StrictMono u}, a (u.val 0) * b (u.val 1)) =
      ∑' n : ℕ, ∑ m ∈ Finset.range n, a m * b n := by
  rw [← strictMonoFinTwoEquiv.symm.tsum_eq,
    tsum_sigma_nonneg (fun p ↦ mul_nonneg (ha _) (hb _)) (fun _ ↦ (hasSum_fintype _).summable)]
  refine tsum_congr fun n ↦ ?_
  rw [tsum_fintype, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

private lemma mzv_one_two_eq_tsum_range :
    mzv [1, 2] =
      ∑' B : ℕ, ∑ A ∈ Finset.range B, 1 / (((A : ℝ) + 1) * ((B : ℝ) + 1) ^ 2) := by
  rw [mzv_eq_tsum]
  dsimp only [List.length_cons, List.length_nil, Nat.zero_add]
  have hstep := tsum_strictMonoFinTwo_eq (a := fun A ↦ 1 / ((A : ℝ) + 1))
    (b := fun B ↦ 1 / ((B : ℝ) + 1) ^ 2) (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  refine (tsum_congr fun u ↦ ?_).trans (hstep.trans ?_)
  · rw [Fin.prod_univ_two]
    simp only [Fin.isValue, Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, pow_one,
      Fin.val_one, List.getElem_cons_succ]
  · exact tsum_congr fun B ↦ Finset.sum_congr rfl fun A _ ↦ one_div_mul_one_div _ _

private lemma multipleTValue_one_two_eq_tsum_range :
    multipleTValue [1, 2] =
      ∑' n : ℕ, ∑ m ∈ Finset.range n, 1 / ((2 * (m : ℝ) + 1) * (2 * (n : ℝ) + 1) ^ 2) := by
  rw [multipleTValue_def]
  dsimp only [List.length_cons, List.length_nil, Nat.zero_add]
  have hstep := tsum_strictMonoFinTwo_eq (a := fun m ↦ 1 / (2 * (m : ℝ) + 1))
    (b := fun n ↦ 1 / (2 * (n : ℝ) + 1) ^ 2) (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  refine (tsum_congr fun u ↦ ?_).trans (hstep.trans ?_)
  · rw [Fin.prod_univ_two]
    simp only [Fin.isValue, Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, pow_one,
      Fin.val_one, List.getElem_cons_succ]
  · exact tsum_congr fun n ↦ Finset.sum_congr rfl fun m _ ↦ one_div_mul_one_div _ _

private lemma summable_mzv_one_two_row :
    Summable (fun B : ℕ ↦
      ∑ A ∈ Finset.range B, 1 / (((A : ℝ) + 1) * ((B : ℝ) + 1) ^ 2)) := by
  have h1 : ∀ c ∈ ([1, 2] : List ℕ), 1 ≤ c := by decide
  have h2 : ∀ h : ([1, 2] : List ℕ) ≠ [], 2 ≤ ([1, 2] : List ℕ).getLast h := fun _ ↦ by simp
  have hs : Summable (fun u : {u : Fin 2 → ℕ // StrictMono u} ↦
      1 / (((u.val 0 : ℝ) + 1) * ((u.val 1 : ℝ) + 1) ^ 2)) := by
    refine (summable_mzv h1 h2).congr fun u ↦ ?_
    dsimp only [List.length_cons, List.length_nil, Nat.zero_add]
    rw [Fin.prod_univ_two]
    simp only [Fin.isValue, Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, pow_one,
      Fin.val_one, List.getElem_cons_succ, one_div_mul_one_div]
  have hsum := strictMonoFinTwoEquiv.symm.summable_iff.mpr hs
  have hsig := ((summable_sigma_of_nonneg (fun p ↦ by
    dsimp only [Function.comp_apply]; positivity)).mp hsum).2
  refine hsig.congr fun B ↦ ?_
  rw [tsum_fintype, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

private lemma summable_multipleTValue_one_two_row :
    Summable (fun n : ℕ ↦
      ∑ m ∈ Finset.range n, 1 / ((2 * (m : ℝ) + 1) * (2 * (n : ℝ) + 1) ^ 2)) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
    (fun n ↦ Finset.sum_le_sum fun m _ ↦ ?_) summable_mzv_one_two_row
  have hm : (m : ℝ) + 1 ≤ 2 * (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hn : ((n : ℝ) + 1) ^ 2 ≤ (2 * (n : ℝ) + 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n]) 2
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul hm hn (by positivity) (by positivity))

private lemma sum_range_two_mul_add_one (g : ℕ → ℝ) (n : ℕ) :
    (∑ A ∈ Finset.range (2 * n + 1), g A) =
      (∑ j ∈ Finset.range (n + 1), g (2 * j)) + ∑ j ∈ Finset.range n, g (2 * j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ (fun j ↦ g (2 * j)) (n + 1),
      Finset.sum_range_succ (fun j ↦ g (2 * j + 1)) n,
      show 2 * n + 1 + 1 = 2 * (n + 1) by omega]
    ring

private lemma sum_range_two_mul (g : ℕ → ℝ) (n : ℕ) :
    (∑ A ∈ Finset.range (2 * n), g A) =
      (∑ j ∈ Finset.range n, g (2 * j)) + ∑ j ∈ Finset.range n, g (2 * j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ (fun j ↦ g (2 * j)) n,
      Finset.sum_range_succ (fun j ↦ g (2 * j + 1)) n]
    ring

private lemma euler_even_harmonic_row_eq (N : ℕ) :
    (∑ A ∈ Finset.range (2 * N), 1 / (((A : ℝ) + 1) * (2 * (N : ℝ) + 1) ^ 2)) =
      ∑ j ∈ Finset.range N,
        1 / ((2 * (j : ℝ) + 1) * (2 * ((N - j : ℕ) : ℝ)) * (2 * (N : ℝ) + 1)) := by
  let g : ℕ → ℝ := fun A ↦ 1 / (((A : ℝ) + 1) * (2 * (N : ℝ) - (A : ℝ)) * (2 * (N : ℝ) + 1))
  have h2lhs : 2 * (∑ A ∈ Finset.range (2 * N), 1 / (((A : ℝ) + 1) * (2 * (N : ℝ) + 1) ^ 2)) =
      ∑ A ∈ Finset.range (2 * N), g A := by
    have hrefl : (∑ A ∈ Finset.range (2 * N), 1 / (((A : ℝ) + 1) * (2 * (N : ℝ) + 1) ^ 2)) =
        ∑ A ∈ Finset.range (2 * N), 1 / ((2 * (N : ℝ) - (A : ℝ)) * (2 * (N : ℝ) + 1) ^ 2) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      have hlt : A < 2 * N := Finset.mem_range.mp hA
      have hc : ((2 * N - 1 - A : ℕ) : ℝ) + 1 = ((2 * N - A : ℕ) : ℝ) := by
        exact_mod_cast (by omega : (2 * N - 1 - A) + 1 = 2 * N - A)
      rw [hc, Nat.cast_sub hlt.le, Nat.cast_mul, Nat.cast_ofNat]
    rw [show 2 * (∑ A ∈ Finset.range (2 * N), 1 / (((A : ℝ) + 1) * (2 * (N : ℝ) + 1) ^ 2)) =
        (∑ A ∈ Finset.range (2 * N), 1 / (((A : ℝ) + 1) * (2 * (N : ℝ) + 1) ^ 2)) +
          ∑ A ∈ Finset.range (2 * N), 1 / ((2 * (N : ℝ) - (A : ℝ)) * (2 * (N : ℝ) + 1) ^ 2) by
      linarith, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hlt : (A : ℝ) < 2 * (N : ℝ) := by exact_mod_cast Finset.mem_range.mp hA
    have ha1 : (A : ℝ) + 1 ≠ 0 := by positivity
    have ha2 : 2 * (N : ℝ) - (A : ℝ) ≠ 0 := by linarith
    have ha3 : 2 * (N : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [g]; field_simp [ha1, ha2, ha3]; ring
  have h2rhs : (∑ A ∈ Finset.range (2 * N), g A) =
      2 * ∑ j ∈ Finset.range N,
        1 / ((2 * (j : ℝ) + 1) * (2 * ((N - j : ℕ) : ℝ)) * (2 * (N : ℝ) + 1)) := by
    rw [sum_range_two_mul]
    have hodd_eq_even : (∑ j ∈ Finset.range N, g (2 * j + 1)) =
        ∑ j ∈ Finset.range N, g (2 * j) := by
      rw [← Finset.sum_range_reflect (fun j ↦ g (2 * j + 1)) N]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hlt : j < N := Finset.mem_range.mp hj
      dsimp only [g]
      have h1 : ((2 * (N - 1 - j) + 1 : ℕ) : ℝ) + 1 = 2 * (N : ℝ) - 2 * (j : ℝ) := by
        have hc : ((2 * (N - 1 - j) + 1 : ℕ) : ℝ) + 1 = ((2 * (N - j) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 * (N - 1 - j) + 1 + 1 = 2 * (N - j))
        rw [hc, Nat.cast_mul, Nat.cast_sub hlt.le, Nat.cast_ofNat]; ring
      have h2 : 2 * (N : ℝ) - ((2 * (N - 1 - j) + 1 : ℕ) : ℝ) = 2 * (j : ℝ) + 1 := by
        have hle : 2 * (N - 1 - j) + 1 ≤ 2 * N := by omega
        rw [← Nat.cast_ofNat, ← Nat.cast_mul, ← Nat.cast_sub hle,
          show 2 * N - (2 * (N - 1 - j) + 1) = 2 * j + 1 by omega]
        push_cast; ring
      rw [h1, h2]; push_cast; congr 1; ring
    rw [hodd_eq_even, ← two_mul]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hlt : j < N := Finset.mem_range.mp hj
    dsimp only [g]; rw [Nat.cast_sub hlt.le]; push_cast; congr 1; ring
  linarith

private lemma hasSum_odd_shift_telescope (k : ℕ) :
    HasSum
      (fun j : ℕ ↦ 1 / ((2 * (j : ℝ) + 1) * (2 * ((j + k + 1 : ℕ) : ℝ) + 1)))
      ((1 / (2 * ((k : ℝ) + 1))) * ∑ j ∈ Finset.range (k + 1), 1 / (2 * (j : ℝ) + 1)) := by
  let u : ℕ → ℝ := fun j ↦ 1 / (2 * (j : ℝ) + 1)
  have hpf : ∀ j : ℕ, 1 / ((2 * (j : ℝ) + 1) * (2 * ((j + k + 1 : ℕ) : ℝ) + 1)) =
      (1 / (2 * ((k : ℝ) + 1))) * (u j - u (j + (k + 1))) := fun j ↦ by
    dsimp only [u]
    have hj1 : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
    have hj2 : 2 * ((j + k + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have hk1 : 2 * ((k : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hj1, hj2, hk1]
    ring
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity), ← tendsto_add_atTop_iff_nat (k + 1)]
  have htel : ∀ m : ℕ,
      (∑ j ∈ Finset.range (m + (k + 1)),
          1 / ((2 * (j : ℝ) + 1) * (2 * ((j + k + 1 : ℕ) : ℝ) + 1))) =
        (1 / (2 * ((k : ℝ) + 1))) *
          ((∑ j ∈ Finset.range (k + 1), u j) -
            ∑ j ∈ Finset.range (k + 1), u (m + (k + 1) + j)) := fun m ↦ by
    simp_rw [hpf, ← Finset.mul_sum, Finset.sum_sub_distrib]
    congr 1
    have h1 : (∑ j ∈ Finset.range (m + (k + 1)), u j) =
        (∑ j ∈ Finset.range (k + 1), u j) + ∑ j ∈ Finset.range m, u (k + 1 + j) := by
      rw [Nat.add_comm m (k + 1), Finset.sum_range_add]
    have h2 : (∑ j ∈ Finset.range (m + (k + 1)), u (j + (k + 1))) =
        (∑ j ∈ Finset.range m, u (k + 1 + j)) +
          ∑ j ∈ Finset.range (k + 1), u (m + (k + 1) + j) := by
      rw [Finset.sum_range_add]
      congr 1
      · exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.add_comm j (k + 1)]
      · exact Finset.sum_congr rfl fun j _ ↦ by
          rw [show m + j + (k + 1) = m + (k + 1) + j by omega]
    linarith
  simp_rw [htel]
  have htail_zero : Tendsto (fun m : ℕ ↦ ∑ j ∈ Finset.range (k + 1), u (m + (k + 1) + j))
      atTop (𝓝 0) := by
    have h : Tendsto (fun m : ℕ ↦ ∑ j ∈ Finset.range (k + 1), u (m + (k + 1) + j))
        atTop (𝓝 (∑ _j ∈ Finset.range (k + 1), (0 : ℝ))) :=
      tendsto_finsetSum (Finset.range (k + 1)) fun j _ ↦ by
        dsimp only [u]
        refine tendsto_const_nhds.div_atTop
          (Tendsto.atTop_add (Tendsto.const_mul_atTop two_pos ?_) tendsto_const_nhds)
        exact tendsto_natCast_atTop_atTop.comp
          (tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr ⟨B, fun m hm ↦ by omega⟩)
    simpa only [Finset.sum_const_zero] using h
  have hsub := (tendsto_const_nhds (x := ∑ j ∈ Finset.range (k + 1), u j)).sub htail_zero
  rw [sub_zero] at hsub
  exact hsub.const_mul (1 / (2 * ((k : ℝ) + 1)))

private lemma sigma_fin_ext {a b j : ℕ} {ha : j < a} {hb : j < b} (h : a = b) :
    (⟨a, ⟨j, ha⟩⟩ : Σ N : ℕ, Fin N) = ⟨b, ⟨j, hb⟩⟩ := by
  subst h
  rfl

private def strictLtPairEquiv : (Σ N : ℕ, Fin N) ≃ ℕ × ℕ where
  toFun p := (p.1 - 1 - p.2.val, p.2.val)
  invFun q := ⟨q.2 + q.1 + 1, ⟨q.2, by omega⟩⟩
  left_inv p := by
    rcases p with ⟨N, ⟨j, hj⟩⟩
    exact sigma_fin_ext (by dsimp only; omega)
  right_inv q := Prod.ext (by dsimp only; omega) rfl

private noncomputable def oeTerm (k : ℕ) : ℝ :=
  (1 / (2 * ((k : ℝ) + 1)) ^ 2) * ∑ j ∈ Finset.range (k + 1), 1 / (2 * (j : ℝ) + 1)

private lemma summable_oeTerm_and_eval :
    Summable oeTerm ∧ (∑' k : ℕ, oeTerm k) = (1 / 2) * multipleTValue [3] := by
  let F : ℕ → ℝ := fun B ↦ ∑ A ∈ Finset.range B, 1 / (((A : ℝ) + 1) * ((B : ℝ) + 1) ^ 2)
  have hF_sum : Summable F := summable_mzv_one_two_row
  have hF_ev : Summable (fun n : ℕ ↦ F (2 * n)) := hF_sum.comp_injective fun _ _ h ↦ by omega
  have hF_od : Summable (fun n : ℕ ↦ F (2 * n + 1)) := hF_sum.comp_injective fun _ _ h ↦ by omega
  have hF_od_split : ∀ n : ℕ, F (2 * n + 1) = oeTerm n + (1 / 8) * F n := fun n ↦ by
    dsimp only [F, oeTerm]
    rw [sum_range_two_mul_add_one]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcast : ((2 * n + 1 : ℕ) : ℝ) + 1 = 2 * ((n : ℝ) + 1) := by push_cast; ring
      rw [hcast, one_div_mul_one_div, mul_comm ((2 * ((n : ℝ) + 1)) ^ 2)]
      push_cast; rfl
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : ((2 * j + 1 : ℕ) : ℝ) + 1 = 2 * ((j : ℝ) + 1) := by push_cast; ring
      have h2 : ((2 * n + 1 : ℕ) : ℝ) + 1 = 2 * ((n : ℝ) + 1) := by push_cast; ring
      rw [h1, h2]
      have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hj1, hn1]; ring
  have hoe_sum : Summable oeTerm := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by dsimp only [oeTerm]; positivity)
      (fun n ↦ ?_) hF_od
    have hnn : 0 ≤ (1 / 8) * F n :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    linarith [hF_od_split n]
  have hsector_sum : (∑' n : ℕ, F (2 * n)) + ∑' k : ℕ, oeTerm k = multipleTValue [3] := by
    have hmzv_split : mzv [1, 2] =
        (∑' n : ℕ, F (2 * n)) + ((∑' k : ℕ, oeTerm k) + (1 / 8) * mzv [1, 2]) := by
      conv_lhs => rw [mzv_one_two_eq_tsum_range, ← tsum_even_add_odd hF_ev hF_od]
      congr 1
      simp_rw [hF_od_split]
      rw [hoe_sum.tsum_add (hF_sum.mul_left (1 / 8)), tsum_mul_left, mzv_one_two_eq_tsum_range]
    have ht3 : multipleTValue [3] = (7 / 8) * mzv [1, 2] := by
      rw [multipleTValue_singleton_eq_mzv (by decide : 2 ≤ 3), mzv_one_two]; ring
    linarith
  let G : ℕ × ℕ → ℝ := fun q ↦
    1 / ((2 * (q.2 : ℝ) + 1) * (2 * ((q.1 : ℝ) + 1)) * (2 * ((q.2 + q.1 + 1 : ℕ) : ℝ) + 1))
  have hrow_eq : ∀ N : ℕ, F (2 * N) = ∑' y : Fin N, G (strictLtPairEquiv ⟨N, y⟩) := fun N ↦ by
    dsimp only [F]
    have hcastN : (((2 * N : ℕ) : ℝ) + 1) = 2 * (N : ℝ) + 1 := by push_cast; ring
    simp_rw [hcastN]
    rw [euler_even_harmonic_row_eq N, tsum_fintype, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlt : j.val < N := j.isLt
    dsimp only [G, strictLtPairEquiv, Equiv.coe_fn_mk]
    have h1 : ((N - 1 - j.val : ℕ) : ℝ) + 1 = ((N - j.val : ℕ) : ℝ) := by
      exact_mod_cast (by omega : N - 1 - j.val + 1 = N - j.val)
    rw [h1, show j.val + (N - 1 - j.val) + 1 = N by omega]
  have hG_sum : Summable G := by
    refine strictLtPairEquiv.summable_iff.mp ?_
    refine (summable_sigma_of_nonneg (fun _ ↦ by
      dsimp only [Function.comp_apply, G]; positivity)).mpr
      ⟨fun _ ↦ (hasSum_fintype _).summable, hF_ev.congr hrow_eq⟩
  have hrow : ∀ k : ℕ, HasSum (fun j : ℕ ↦ G (k, j)) (oeTerm k) := fun k ↦ by
    have hval : (1 / (2 * ((k : ℝ) + 1))) *
        ((1 / (2 * ((k : ℝ) + 1))) * ∑ j ∈ Finset.range (k + 1), 1 / (2 * (j : ℝ) + 1)) =
        oeTerm k := by
      dsimp only [oeTerm]
      rw [← mul_assoc, one_div_mul_one_div, ← sq]
    rw [← hval]
    refine ((hasSum_odd_shift_telescope k).mul_left
      (1 / (2 * ((k : ℝ) + 1)))).congr_fun fun j ↦ ?_
    dsimp only [G]
    rw [one_div_mul_one_div]
    congr 1; ring
  have hoddOuter_eq_oe : (∑' N : ℕ, F (2 * N)) = ∑' k : ℕ, oeTerm k := by
    simp_rw [hrow_eq]
    rw [← tsum_sigma_nonneg (f := fun p : Σ N : ℕ, Fin N ↦ G (strictLtPairEquiv p))
      (fun _ ↦ by dsimp only [G]; positivity) (fun _ ↦ (hasSum_fintype _).summable),
      strictLtPairEquiv.tsum_eq, hG_sum.tsum_prod' fun k ↦ (hrow k).summable]
    exact tsum_congr fun k ↦ (hrow k).tsum_eq
  exact ⟨hoe_sum, by linarith [hsector_sum, hoddOuter_eq_oe]⟩

private lemma sum_harmonic_interval_le_sqrt (N n : ℕ) (hn : n < N) :
    (∑ j ∈ Finset.Ico (N - 1 - n) N, 1 / ((j : ℝ) + 1)) ≤ 2 * Real.sqrt (2 * ((n : ℝ) + 1)) := by
  by_cases hlarge : 2 * (n + 1) ≤ N
  · have h1 : (∑ j ∈ Finset.Ico (N - 1 - n) N, 1 / ((j : ℝ) + 1)) ≤ 1 := by
      calc
        (∑ j ∈ Finset.Ico (N - 1 - n) N, 1 / ((j : ℝ) + 1)) ≤
            ∑ _j ∈ Finset.Ico (N - 1 - n) N, 1 / ((n : ℝ) + 1) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_ge : N - 1 - n ≤ j := (Finset.mem_Ico.mp hj).1
          exact one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast (by omega : n + 1 ≤ j + 1))
        _ = ((N - (N - 1 - n) : ℕ) : ℝ) * (1 / ((n : ℝ) + 1)) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ = 1 := by
          rw [show N - (N - 1 - n) = n + 1 by omega]
          have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
          push_cast; field_simp [hn1]
    have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (2 * ((n : ℝ) + 1)) := by
      calc
        (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (2 * ((n : ℝ) + 1)) :=
          Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  · have hlt2 : N < 2 * (n + 1) := Nat.lt_of_not_ge hlarge
    have hsub_range : (∑ j ∈ Finset.Ico (N - 1 - n) N, 1 / ((j : ℝ) + 1)) ≤
        ∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) (fun _ _ _ ↦ by positivity)
    have hsqrt_tel : (∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1)) ≤ 2 * Real.sqrt (N : ℝ) := by
      calc
        (∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1)) ≤
            ∑ j ∈ Finset.range N, (2 * Real.sqrt ((j + 1 : ℕ) : ℝ) - 2 * Real.sqrt (j : ℝ)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
          have hsq_pos : 0 < Real.sqrt ((j : ℝ) + 1) := Real.sqrt_pos.mpr hj1
          have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt ((j : ℝ) + 1) := by
            calc
              (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
              _ ≤ Real.sqrt ((j : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
          have hmul : Real.sqrt ((j : ℝ) + 1) ≤ (j : ℝ) + 1 := by
            calc
              Real.sqrt ((j : ℝ) + 1) = 1 * Real.sqrt ((j : ℝ) + 1) := (one_mul _).symm
              _ ≤ Real.sqrt ((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1) := by gcongr
              _ = (j : ℝ) + 1 := Real.mul_self_sqrt hj1.le
          have hdiff : (Real.sqrt ((j : ℝ) + 1) + Real.sqrt (j : ℝ)) *
              (Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ)) = 1 := by
            rw [← sq_sub_sq, Real.sq_sqrt hj1.le, Real.sq_sqrt hj0, add_sub_cancel_left]
          have hle_sqrt : Real.sqrt (j : ℝ) ≤ Real.sqrt ((j : ℝ) + 1) :=
            Real.sqrt_le_sqrt (by linarith)
          have hle2 : 1 / Real.sqrt ((j : ℝ) + 1) ≤
              2 * Real.sqrt ((j : ℝ) + 1) - 2 * Real.sqrt (j : ℝ) := by
            rw [div_le_iff₀ hsq_pos]; nlinarith
          simpa only [Nat.cast_add, Nat.cast_one] using
            (one_div_le_one_div_of_le hsq_pos hmul).trans hle2
        _ = 2 * Real.sqrt (N : ℝ) - 2 * Real.sqrt ((0 : ℕ) : ℝ) :=
          Finset.sum_range_sub (fun j : ℕ ↦ 2 * Real.sqrt (j : ℝ)) N
        _ = 2 * Real.sqrt (N : ℝ) := by simp
    exact hsub_range.trans (hsqrt_tel.trans (by gcongr; exact_mod_cast hlt2.le))

private lemma tendsto_odd_euler_rem_zero :
    Tendsto
      (fun N : ℕ ↦ ∑' n : ℕ,
        if n < N then
          ((∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1)) -
            ∑ k ∈ Finset.range (N - 1 - n), 1 / ((k : ℝ) + 1)) / (2 * (2 * (n : ℝ) + 1) ^ 2)
        else 0)
      atTop (𝓝 0) := by
  have hmaj_sum : Summable (fun n : ℕ ↦ Real.sqrt 2 * (((n : ℝ) + 1) ^ (3 / 2 : ℝ))⁻¹) := by
    refine Summable.mul_left _ ?_
    have h := ((Real.summable_nat_rpow_inv (p := 3 / 2)).mpr (by norm_num)).comp_injective
      (add_left_injective 1)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using h
  have htannery : Tendsto
      (fun N : ℕ ↦ ∑' n : ℕ,
        if n < N then
          ((∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1)) -
            ∑ k ∈ Finset.range (N - 1 - n), 1 / ((k : ℝ) + 1)) / (2 * (2 * (n : ℝ) + 1) ^ 2)
        else 0)
      atTop (𝓝 (∑' _n : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hmaj_sum (fun n ↦ ?_) ?_
    · have hsub_atTop : Tendsto (fun N : ℕ ↦ N - n) atTop atTop :=
        tendsto_atTop.mpr fun M ↦ eventually_atTop.mpr ⟨M + n, fun N hN ↦ by omega⟩
      have hzero : Tendsto
          (fun N : ℕ ↦ (((n : ℝ) + 1) / ((N - n : ℕ) : ℝ)) / (2 * (2 * (n : ℝ) + 1) ^ 2))
          atTop (𝓝 0) := by
        have hz := ((tendsto_const_nhds (x := (n : ℝ) + 1)).div_atTop
          (tendsto_natCast_atTop_atTop.comp hsub_atTop)).div_const (2 * (2 * (n : ℝ) + 1) ^ 2)
        rw [zero_div] at hz
        exact hz
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ ?_
      · filter_upwards [eventually_gt_atTop n] with N hN
        simp only [hN, ↓reduceIte]
        exact div_nonneg (sub_nonneg.mpr (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega)) (fun _ _ _ ↦ by positivity))) (by positivity)
      · filter_upwards [eventually_gt_atTop n] with N hN
        simp only [hN, ↓reduceIte]
        rw [← Finset.sum_Ico_eq_sub _ (by omega)]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        calc
          (∑ k ∈ Finset.Ico (N - 1 - n) N, 1 / ((k : ℝ) + 1)) ≤
              ∑ _k ∈ Finset.Ico (N - 1 - n) N, 1 / ((N - n : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_ge : N - 1 - n ≤ k := (Finset.mem_Ico.mp hk).1
            exact one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < N - n))
              (by exact_mod_cast (by omega : N - n ≤ k + 1))
          _ = ((n : ℝ) + 1) / ((N - n : ℕ) : ℝ) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
              show N - (N - 1 - n) = n + 1 by omega]
            push_cast; ring
    · filter_upwards with N n
      by_cases hN : n < N
      · simp only [hN, ↓reduceIte]
        rw [← Finset.sum_Ico_eq_sub _ (by omega),
          Real.norm_of_nonneg
            (div_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity))]
        have hnum := sum_harmonic_interval_le_sqrt N n hN
        have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hden : 2 * ((n : ℝ) + 1) ^ 2 ≤ 2 * (2 * (n : ℝ) + 1) ^ 2 := by
          gcongr; linarith [Nat.cast_nonneg (α := ℝ) n]
        have hrpow : Real.sqrt ((n : ℝ) + 1) * ((n : ℝ) + 1) = ((n : ℝ) + 1) ^ (3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hn_pos.ne']; norm_num
        have hsq_ne : Real.sqrt ((n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        have hn_ne : (n : ℝ) + 1 ≠ 0 := hn_pos.ne'
        calc
          (∑ k ∈ Finset.Ico (N - 1 - n) N, 1 / ((k : ℝ) + 1)) / (2 * (2 * (n : ℝ) + 1) ^ 2) ≤
              (2 * Real.sqrt (2 * ((n : ℝ) + 1))) / (2 * ((n : ℝ) + 1) ^ 2) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
          _ = Real.sqrt 2 * ((Real.sqrt ((n : ℝ) + 1) * ((n : ℝ) + 1))⁻¹) := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
            field_simp [hsq_ne, hn_ne]
            exact Real.sq_sqrt hn_pos.le
          _ = Real.sqrt 2 * (((n : ℝ) + 1) ^ (3 / 2 : ℝ))⁻¹ := by rw [hrpow]
      · simp only [hN, ↓reduceIte, norm_zero]
        positivity
  simpa only [tsum_zero] using htannery

private lemma finite_cauchy_split_odd (N : ℕ) :
    (∑ m ∈ Finset.range N, 1 / (2 * (m : ℝ) + 1)) *
        (∑ n ∈ Finset.range N, 1 / (2 * (n : ℝ) + 1) ^ 2) =
      (∑ n ∈ Finset.range N, ∑ m ∈ Finset.range n,
          1 / ((2 * (m : ℝ) + 1) * (2 * (n : ℝ) + 1) ^ 2)) +
        (∑ n ∈ Finset.range N, 1 / (2 * (n : ℝ) + 1) ^ 3) +
        (∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (N - 1 - n),
          1 / ((2 * ((n + k + 1 : ℕ) : ℝ) + 1) * (2 * (n : ℝ) + 1) ^ 2)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hlast_step :
        (∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N - n),
          1 / ((2 * ((n + k + 1 : ℕ) : ℝ) + 1) * (2 * (n : ℝ) + 1) ^ 2)) =
        (∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (N - 1 - n),
          1 / ((2 * ((n + k + 1 : ℕ) : ℝ) + 1) * (2 * (n : ℝ) + 1) ^ 2)) +
        (1 / (2 * (N : ℝ) + 1)) * ∑ n ∈ Finset.range N, 1 / (2 * (n : ℝ) + 1) ^ 2 := by
      rw [Finset.sum_range_succ _ N, Nat.sub_self, Finset.sum_range_zero, add_zero,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hlt : n < N := Finset.mem_range.mp hn
      rw [show N - n = (N - 1 - n) + 1 by omega, Finset.sum_range_succ]
      congr 1
      rw [show n + (N - 1 - n) + 1 = N by omega, one_div_mul_one_div]
    simp only [Nat.add_sub_cancel]
    rw [hlast_step, Finset.sum_range_succ _ N, Finset.sum_range_succ _ N,
      Finset.sum_range_succ _ N, Finset.sum_range_succ _ N]
    have hprod_mid :
        (∑ m ∈ Finset.range N, 1 / (2 * (m : ℝ) + 1)) * (1 / (2 * (N : ℝ) + 1) ^ 2) =
          ∑ m ∈ Finset.range N, 1 / ((2 * (m : ℝ) + 1) * (2 * (N : ℝ) + 1) ^ 2) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ one_div_mul_one_div _ _
    have hdiag : (1 / (2 * (N : ℝ) + 1)) * (1 / (2 * (N : ℝ) + 1) ^ 2) =
        1 / (2 * (N : ℝ) + 1) ^ 3 := by rw [one_div_mul_one_div, ← pow_succ']
    linarith

private lemma sum_triangle_comm (g : ℕ → ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (N - 1 - n), g n k) =
      ∑ k ∈ Finset.range N, ∑ n ∈ Finset.range (N - 1 - k), g n k := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [Nat.add_sub_cancel]
    have hstep : ∀ h : ℕ → ℕ → ℝ,
        (∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N - a), h a b) =
          (∑ a ∈ Finset.range N, ∑ b ∈ Finset.range (N - 1 - a), h a b) +
            ∑ a ∈ Finset.range N, h a (N - 1 - a) := fun h ↦ by
      rw [Finset.sum_range_succ _ N, Nat.sub_self, Finset.sum_range_zero, add_zero,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hlt : a < N := Finset.mem_range.mp ha
      rw [show N - a = (N - 1 - a) + 1 by omega, Finset.sum_range_succ]
    rw [hstep g, hstep (fun k n ↦ g n k), ih]
    congr 1
    rw [← Finset.sum_range_reflect (fun n ↦ g n (N - 1 - n)) N]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hlt : k < N := Finset.mem_range.mp hk
    rw [show N - 1 - (N - 1 - k) = k by omega]

/-- Hoffman's odd Euler identity in weight $3$:
$t(1, 2) = -\frac{1}{2}\,t(3) + t(2)\,\log 2$. -/
theorem multipleTValue_one_two :
    multipleTValue [1, 2] = -(1 / 2) * multipleTValue [3] + multipleTValue [2] * Real.log 2 := by
  obtain ⟨hoe_sum, hoe_val⟩ := summable_oeTerm_and_eval
  let Hodd1 : ℕ → ℝ := fun N ↦ ∑ m ∈ Finset.range N, 1 / (2 * (m : ℝ) + 1)
  let Hodd2 : ℕ → ℝ := fun N ↦ ∑ n ∈ Finset.range N, 1 / (2 * (n : ℝ) + 1) ^ 2
  let Hodd3 : ℕ → ℝ := fun N ↦ ∑ n ∈ Finset.range N, 1 / (2 * (n : ℝ) + 1) ^ 3
  let Hnat : ℕ → ℝ := fun N ↦ ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1)
  let t12N : ℕ → ℝ := fun N ↦
    ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range n, 1 / ((2 * (m : ℝ) + 1) * (2 * (n : ℝ) + 1) ^ 2)
  let remTerm : ℕ → ℕ → ℝ := fun N n ↦
    if n < N then (Hnat N - Hnat (N - 1 - n)) / (2 * (2 * (n : ℝ) + 1) ^ 2) else 0
  let bTerm : ℕ → ℕ → ℝ := fun N k ↦
    if k < N then
      (1 / (2 * ((k : ℝ) + 1))) *
        ∑ n ∈ Finset.range (N - 1 - k),
          1 / ((2 * (n : ℝ) + 1) * (2 * ((n + k + 1 : ℕ) : ℝ) + 1))
    else 0
  have hfin_id : ∀ N : ℕ,
      (Hodd1 N - (1 / 2) * Hnat N) * Hodd2 N =
        t12N N + Hodd3 N - (∑' n : ℕ, remTerm N n) - (∑' k : ℕ, bTerm N k) := fun N ↦ by
    have hrem_tsum : (∑' n : ℕ, remTerm N n) =
        (1 / 2) * Hnat N * Hodd2 N -
          ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (N - 1 - n),
            1 / (2 * ((k : ℝ) + 1) * (2 * (n : ℝ) + 1) ^ 2) := by
      rw [tsum_eq_sum (s := Finset.range N) (fun n hn ↦ by
        have h : ¬ n < N := fun hlt ↦ hn (Finset.mem_range.mpr hlt)
        simp [remTerm, h])]
      dsimp only [Hodd2, Hnat]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hlt : n < N := Finset.mem_range.mp hn
      have hfactor :
          (∑ k ∈ Finset.range (N - 1 - n), 1 / (2 * ((k : ℝ) + 1) * (2 * (n : ℝ) + 1) ^ 2)) =
            (∑ k ∈ Finset.range (N - 1 - n), 1 / ((k : ℝ) + 1)) /
              (2 * (2 * (n : ℝ) + 1) ^ 2) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [div_div]
        congr 1; ring
      dsimp only [remTerm, Hnat]
      simp only [hlt, ↓reduceIte]
      rw [hfactor]
      have hden : (2 * (n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
      field_simp [hden]
    have hb_tsum : (∑' k : ℕ, bTerm N k) =
        ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (N - 1 - n),
          1 / (2 * ((k : ℝ) + 1) * (2 * (n : ℝ) + 1) * (2 * ((n + k + 1 : ℕ) : ℝ) + 1)) := by
      rw [tsum_eq_sum (s := Finset.range N) (fun k hk ↦ by
        have h : ¬ k < N := fun hlt ↦ hk (Finset.mem_range.mpr hlt)
        simp [bTerm, h])]
      rw [sum_triangle_comm
        (fun n k ↦ 1 / (2 * ((k : ℝ) + 1) * (2 * (n : ℝ) + 1) *
          (2 * ((n + k + 1 : ℕ) : ℝ) + 1))) N]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hlt : k < N := Finset.mem_range.mp hk
      dsimp only [bTerm]
      simp only [hlt, ↓reduceIte]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [one_div_mul_one_div]
      congr 1; ring
    have hpf_S :
        (∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (N - 1 - n),
            1 / ((2 * ((n + k + 1 : ℕ) : ℝ) + 1) * (2 * (n : ℝ) + 1) ^ 2)) =
          (∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (N - 1 - n),
            1 / (2 * ((k : ℝ) + 1) * (2 * (n : ℝ) + 1) ^ 2)) -
          (∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (N - 1 - n),
            1 / (2 * ((k : ℝ) + 1) * (2 * (n : ℝ) + 1) * (2 * ((n + k + 1 : ℕ) : ℝ) + 1))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hn1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
      have hnk1 : 2 * ((n + k + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      push_cast; field_simp [hk1, hn1, hnk1]; ring
    have hcauchy := finite_cauchy_split_odd N
    dsimp only [Hodd1, Hodd2, Hodd3, t12N] at hcauchy ⊢
    rw [hrem_tsum, hb_tsum]
    linarith
  have hlog_lim : Tendsto (fun N : ℕ ↦ Hodd1 N - (1 / 2) * Hnat N) atTop (𝓝 (Real.log 2)) := by
    have hmul2 : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
      tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun N hN ↦ by omega⟩
    have hneg := (tendsto_multipleHarmonic_neg_one.comp hmul2).neg
    rw [neg_neg] at hneg
    refine hneg.congr fun N ↦ ?_
    dsimp only [Function.comp_apply, Hodd1, Hnat]
    rw [multipleHarmonic_singleton, sum_range_two_mul]
    simp only [SignedIndex.neg_sgn, SignedIndex.neg_abs, PNat.val_ofNat, pow_one]
    have hev_term : ∀ j : ℕ,
        (-1 : ℝ) ^ (2 * j + 1) / (((2 * j : ℕ) : ℝ) + 1) = -(1 / (2 * (j : ℝ) + 1)) := fun j ↦ by
      rw [pow_succ, (even_two_mul j).neg_pow, one_pow, one_mul]; push_cast; ring
    have hod_term : ∀ j : ℕ,
        (-1 : ℝ) ^ (2 * j + 1 + 1) / (((2 * j + 1 : ℕ) : ℝ) + 1) =
          (1 / 2) * (1 / ((j : ℝ) + 1)) := fun j ↦ by
      rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, (even_two_mul (j + 1)).neg_pow, one_pow]
      push_cast
      have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hj1]; ring
    simp_rw [hev_term, hod_term, Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
  have hodd_pow_lim : ∀ s : ℕ, 2 ≤ s →
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, 1 / (2 * (n : ℝ) + 1) ^ s)
        atTop (𝓝 (multipleTValue [s])) := fun s hs ↦ by
    rw [multipleTValue_singleton]
    have h1 : ∀ c ∈ ([s] : List ℕ), 1 ≤ c := fun c hc ↦ by
      rw [List.mem_singleton.mp hc]; omega
    have h2 : ∀ h : ([s] : List ℕ) ≠ [], 2 ≤ ([s] : List ℕ).getLast h := fun _ ↦ by simp [hs]
    have hsum := strictMonoFinOneEquiv.symm.summable_iff.mpr (summable_multipleTValue h1 h2)
    refine (hsum.congr fun n ↦ ?_).hasSum.tendsto_sum_nat
    dsimp only [Function.comp_apply, List.length_cons, List.length_nil, Nat.zero_add]
    rw [Fin.prod_univ_one]; rfl
  have ht2_lim : Tendsto Hodd2 atTop (𝓝 (multipleTValue [2])) := hodd_pow_lim 2 le_rfl
  have ht3_lim : Tendsto Hodd3 atTop (𝓝 (multipleTValue [3])) := hodd_pow_lim 3 (by decide)
  have ht12_lim : Tendsto t12N atTop (𝓝 (multipleTValue [1, 2])) := by
    rw [multipleTValue_one_two_eq_tsum_range]
    exact summable_multipleTValue_one_two_row.hasSum.tendsto_sum_nat
  have hb_lim : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, bTerm N k) atTop (𝓝 (∑' k : ℕ, oeTerm k)) := by
    refine tendsto_tsum_of_dominated_convergence hoe_sum (fun k ↦ ?_) ?_
    · have hidx : Tendsto (fun N : ℕ ↦ N - 1 - k) atTop atTop :=
        tendsto_atTop.mpr fun M ↦ eventually_atTop.mpr ⟨M + k + 1, fun N hN ↦ by omega⟩
      have hpt := ((hasSum_odd_shift_telescope k).tendsto_sum_nat.comp hidx).const_mul
        (1 / (2 * ((k : ℝ) + 1)))
      have heq_oe : (1 / (2 * ((k : ℝ) + 1))) *
          ((1 / (2 * ((k : ℝ) + 1))) * ∑ j ∈ Finset.range (k + 1), 1 / (2 * (j : ℝ) + 1)) =
          oeTerm k := by
        dsimp only [oeTerm]
        rw [← mul_assoc, one_div_mul_one_div, ← sq]
      rw [heq_oe] at hpt
      refine hpt.congr' ?_
      filter_upwards [eventually_gt_atTop k] with N hN
      simp [bTerm, hN]
    · filter_upwards with N k
      by_cases hN : k < N
      · rw [show bTerm N k = (1 / (2 * ((k : ℝ) + 1))) *
            ∑ n ∈ Finset.range (N - 1 - k),
              1 / ((2 * (n : ℝ) + 1) * (2 * ((n + k + 1 : ℕ) : ℝ) + 1)) by simp [bTerm, hN],
          Real.norm_of_nonneg (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ ↦ by positivity))]
        have hle_tsum := (hasSum_odd_shift_telescope k).summable.sum_le_tsum
          (Finset.range (N - 1 - k)) fun _ _ ↦ by positivity
        rw [(hasSum_odd_shift_telescope k).tsum_eq] at hle_tsum
        calc
          (1 / (2 * ((k : ℝ) + 1))) *
              (∑ n ∈ Finset.range (N - 1 - k),
                1 / ((2 * (n : ℝ) + 1) * (2 * ((n + k + 1 : ℕ) : ℝ) + 1))) ≤
              (1 / (2 * ((k : ℝ) + 1))) *
                ((1 / (2 * ((k : ℝ) + 1))) *
                  ∑ j ∈ Finset.range (k + 1), 1 / (2 * (j : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hle_tsum (by positivity)
          _ = oeTerm k := by dsimp only [oeTerm]; rw [← mul_assoc, one_div_mul_one_div, ← sq]
      · simp only [bTerm, hN, ↓reduceIte, norm_zero]
        dsimp only [oeTerm]; positivity
  have hlhs_lim : Tendsto (fun N : ℕ ↦ (Hodd1 N - (1 / 2) * Hnat N) * Hodd2 N)
      atTop (𝓝 (Real.log 2 * multipleTValue [2])) := hlog_lim.mul ht2_lim
  have hrhs_lim : Tendsto
      (fun N : ℕ ↦ t12N N + Hodd3 N - (∑' n : ℕ, remTerm N n) - (∑' k : ℕ, bTerm N k))
      atTop (𝓝 (multipleTValue [1, 2] + multipleTValue [3] - 0 - ∑' k : ℕ, oeTerm k)) :=
    ((ht12_lim.add ht3_lim).sub tendsto_odd_euler_rem_zero).sub hb_lim
  simp_rw [hfin_id] at hlhs_lim
  have hrel := tendsto_nhds_unique hlhs_lim hrhs_lim
  linarith [hrel, hoe_val]

end DepthOneAndEuler

/-! ### Even-Two Block Evaluations -/

section ReplicateTwo

/-- Classical evaluation of `MultipleZeta.mzv` on a repeated block of twos $\{2\}^n$ for all
$n \in \mathbb{N}$: $\zeta(\{2\}^n) = \frac{\pi^{2n}}{(2n + 1)!}$. -/
theorem mzv_replicate_two (n : ℕ) :
    mzv (List.replicate n 2) = Real.pi ^ (2 * n) / (2 * n + 1).factorial := by
  rw [mzv_def, List.reverse_replicate, multipleZeta_replicate_two]

private lemma tendsto_sum_finStrictMono_tsum {r : ℕ}
    {f : {v : Fin r → ℕ // StrictMono v} → ℝ} (hf : Summable f) :
    Tendsto
      (fun N : ℕ ↦
        ∑ u : {u : Fin r → Fin N // StrictMono u},
          f ⟨fun i ↦ (u.val i : ℕ), fun _ _ hij ↦ u.property hij⟩)
      atTop (𝓝 (∑' v, f v)) := by
  let emb : ∀ N : ℕ, {u : Fin r → Fin N // StrictMono u} ↪ {v : Fin r → ℕ // StrictMono v} :=
    fun N ↦
      ⟨fun u ↦ ⟨fun i ↦ (u.val i : ℕ), fun _ _ hij ↦ u.property hij⟩,
        fun u₁ u₂ h ↦ Subtype.ext (funext fun i ↦ Fin.ext (congrFun (Subtype.mk.inj h) i))⟩
  have hS : Tendsto (fun N : ℕ ↦ Finset.univ.map (emb N)) atTop atTop := by
    rw [tendsto_atTop]
    intro F
    refine eventually_atTop.mpr
      ⟨F.sup (fun v ↦ Finset.univ.sup (fun i ↦ v.val i + 1)), fun N hN v hv ↦ ?_⟩
    have hlt : ∀ i : Fin r, v.val i < N := fun i ↦ by
      have h1 := Finset.le_sup (f := fun j ↦ v.val j + 1) (Finset.mem_univ i)
      have h2 := Finset.le_sup (f := fun w : {v : Fin r → ℕ // StrictMono v} ↦
        Finset.univ.sup (fun j ↦ w.val j + 1)) hv
      omega
    exact Finset.mem_map.mpr
      ⟨⟨fun i ↦ ⟨v.val i, hlt i⟩, fun _ _ hij ↦ v.property hij⟩, Finset.mem_univ _, rfl⟩
  exact (hf.hasSum.comp hS).congr fun N ↦ by
    dsimp only [Function.comp_def]; rw [Finset.sum_map]; rfl

private noncomputable def oddHarmonicReplicateTwo (N n : ℕ) : ℝ :=
  ∑ u : {u : Fin n → Fin N // StrictMono u},
    ∏ i : Fin n, 1 / ((2 * ((u.val i : ℕ) : ℝ) + 1) ^ 2)

private lemma oddHarmonicReplicateTwo_zero_right (N : ℕ) :
    oddHarmonicReplicateTwo N 0 = 1 := by
  dsimp only [oddHarmonicReplicateTwo]
  let e : {u : Fin 0 → Fin N // StrictMono u} ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨Fin.elim0, fun i ↦ i.elim0⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun i ↦ i.elim0)
      right_inv := fun _ ↦ rfl }
  rw [← e.symm.sum_comp]
  simp

private lemma oddHarmonicReplicateTwo_of_lt {N n : ℕ} (h : N < n) :
    oddHarmonicReplicateTwo N n = 0 := by
  dsimp only [oddHarmonicReplicateTwo]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  exfalso
  have hle := Fintype.card_le_of_injective u.val u.property.injective
  simp only [Fintype.card_fin] at hle
  omega

private lemma oddHarmonicReplicateTwo_succ_succ (N n : ℕ) :
    oddHarmonicReplicateTwo (N + 1) (n + 1) =
      oddHarmonicReplicateTwo N (n + 1) +
        (1 / ((2 * (N : ℝ) + 1) ^ 2)) * oddHarmonicReplicateTwo N n := by
  dsimp only [oddHarmonicReplicateTwo]
  let e : ({u : Fin (n + 1) → Fin N // StrictMono u} ⊕ {u : Fin n → Fin N // StrictMono u}) ≃
      {u : Fin (n + 1) → Fin (N + 1) // StrictMono u} :=
    { toFun := fun s ↦ match s with
        | Sum.inl u =>
          ⟨fun i ↦ Fin.castSucc (u.val i),
            fun _ _ hij ↦ Fin.castSucc_lt_castSucc_iff.mpr (u.property hij)⟩
        | Sum.inr u =>
          ⟨Fin.snoc (fun i ↦ Fin.castSucc (u.val i)) (Fin.last N), by
            intro i₁ i₂
            refine Fin.lastCases ?_ (fun i₁' ↦ ?_) i₁ <;>
              refine Fin.lastCases ?_ (fun i₂' ↦ ?_) i₂ <;> intro hij
            · exact (lt_irrefl _ hij).elim
            · exact (not_lt_of_ge (Fin.le_last _) hij).elim
            · rw [Fin.snoc_castSucc, Fin.snoc_last]
              exact Fin.castSucc_lt_last (u.val i₁')
            · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
              exact Fin.castSucc_lt_castSucc_iff.mpr (u.property
                  (Fin.castSucc_lt_castSucc_iff.mp hij))⟩
      invFun := fun u ↦
        if h : (u.val (Fin.last n) : ℕ) < N then
          Sum.inl ⟨fun i ↦ ⟨(u.val i : ℕ), lt_of_le_of_lt (u.property.monotone (Fin.le_last i)) h⟩,
            fun _ _ hij ↦ u.property hij⟩
        else
          Sum.inr ⟨fun i ↦ ⟨(u.val i.castSucc : ℕ),
              lt_of_lt_of_le (u.property (Fin.castSucc_lt_last i))
                (Nat.lt_succ_iff.mp (u.val (Fin.last n)).isLt)⟩,
            fun _ _ hij ↦ u.property (Fin.castSucc_lt_castSucc_iff.mpr hij)⟩
      left_inv := fun s ↦ by
        rcases s with u | u
        · have h : (u.val (Fin.last n) : ℕ) < N := (u.val (Fin.last n)).isLt
          simp [h]
        · simp
      right_inv := fun u ↦ by
        by_cases h : (u.val (Fin.last n) : ℕ) < N
        · simp [h]
        · simp only [h, ↓reduceDIte]
          have hlast : u.val (Fin.last n) = Fin.last N := by
            have hle : (u.val (Fin.last n) : ℕ) ≤ N := Nat.lt_succ_iff.mp (u.val (Fin.last n)).isLt
            exact Fin.ext (by rw [Fin.val_last]; omega)
          refine Subtype.ext (funext fun i ↦ ?_)
          dsimp only
          refine Fin.lastCases ?_ (fun i' ↦ ?_) i
          · rw [Fin.snoc_last, hlast]
          · rw [Fin.snoc_castSucc]; rfl }
  rw [← e.sum_comp, Fintype.sum_sum_type]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Fin.prod_univ_castSucc]
  simp [e, mul_comm]

private lemma sum_neg_one_pow_mul_oddHarmonicReplicateTwo (N : ℕ) (x : ℝ) :
    (∑ n ∈ Finset.range (N + 1),
      ((-1 : ℝ) ^ n * oddHarmonicReplicateTwo N n) * x ^ (2 * n)) =
    ∏ k ∈ Finset.range N, (1 - x ^ 2 / (2 * (k : ℝ) + 1) ^ 2) := by
  induction N with
  | zero => simp [oddHarmonicReplicateTwo_zero_right]
  | succ N ih =>
    rw [Finset.prod_range_succ, ← ih, Finset.sum_range_succ' _ (N + 1)]
    simp only [oddHarmonicReplicateTwo_zero_right, pow_zero, mul_one, one_mul]
    have hsum_step :
        (∑ n ∈ Finset.range (N + 1),
          ((-1 : ℝ) ^ (n + 1) * oddHarmonicReplicateTwo (N + 1) (n + 1)) * x ^ (2 * (n + 1))) =
        (∑ n ∈ Finset.range (N + 1),
          ((-1 : ℝ) ^ (n + 1) * oddHarmonicReplicateTwo N (n + 1)) * x ^ (2 * (n + 1))) -
        (x ^ 2 / (2 * (N : ℝ) + 1) ^ 2) *
          ∑ n ∈ Finset.range (N + 1),
            ((-1 : ℝ) ^ n * oddHarmonicReplicateTwo N n) * x ^ (2 * n) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [oddHarmonicReplicateTwo_succ_succ N n, show 2 * (n + 1) = 2 * n + 2 by omega,
        pow_add, pow_succ (-1 : ℝ)]
      ring
    rw [hsum_step]
    have htrim :
        (∑ n ∈ Finset.range (N + 1),
          ((-1 : ℝ) ^ (n + 1) * oddHarmonicReplicateTwo N (n + 1)) * x ^ (2 * (n + 1))) + 1 =
        ∑ n ∈ Finset.range (N + 1),
          ((-1 : ℝ) ^ n * oddHarmonicReplicateTwo N n) * x ^ (2 * n) := by
      rw [Finset.sum_range_succ, oddHarmonicReplicateTwo_of_lt (Nat.lt_succ_self N), mul_zero,
        zero_mul, add_zero]
      symm
      rw [Finset.sum_range_succ' _ N]
      simp [oddHarmonicReplicateTwo_zero_right, add_comm]
    linarith

private lemma tendsto_oddHarmonicReplicateTwo (n : ℕ) :
    Tendsto (fun N : ℕ ↦ oddHarmonicReplicateTwo N n)
      atTop (𝓝 (multipleTValue (List.replicate n 2))) := by
  have hadm1 : ∀ c ∈ List.replicate n 2, 1 ≤ c := fun c hc ↦ by
    rw [List.eq_of_mem_replicate hc]; omega
  have hadm2 : ∀ h : List.replicate n 2 ≠ [], 2 ≤ (List.replicate n 2).getLast h := by
    cases n with
    | zero => intro h; exact (h rfl).elim
    | succ _ => intro _; simp
  let e : {u : Fin (List.replicate n 2).length → ℕ // StrictMono u} ≃
      {u : Fin n → ℕ // StrictMono u} :=
    { toFun := fun u ↦ ⟨fun i ↦ u.val (i.cast List.length_replicate.symm),
      fun _ _ hij ↦ u.property hij⟩
      invFun := fun u ↦ ⟨fun i ↦ u.val (i.cast List.length_replicate), fun _ _ hij ↦ u.property hij⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hterm : ∀ u : {u : Fin n → ℕ // StrictMono u},
      (∏ j : Fin (List.replicate n 2).length,
          1 / ((2 * ((e.symm u).val j : ℝ) + 1) ^ (List.replicate n 2)[j])) =
        ∏ i : Fin n, 1 / ((2 * (u.val i : ℝ) + 1) ^ 2) := fun u ↦ by
    rw [← (finCongr List.length_replicate).prod_comp
      (fun i : Fin n ↦ 1 / ((2 * (u.val i : ℝ) + 1) ^ 2))]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    change 1 / ((2 * (u.val (j.cast List.length_replicate) : ℝ) + 1) ^ (List.replicate n 2)[j]) =
      1 / ((2 * (u.val ((finCongr List.length_replicate) j) : ℝ) + 1) ^ 2)
    simp
  have hsum : Summable (fun u : {u : Fin n → ℕ // StrictMono u} ↦
      ∏ i : Fin n, 1 / ((2 * (u.val i : ℝ) + 1) ^ 2)) :=
    (e.symm.summable_iff.mpr (summable_multipleTValue hadm1 hadm2)).congr hterm
  have htsum : multipleTValue (List.replicate n 2) =
      ∑' u : {u : Fin n → ℕ // StrictMono u}, ∏ i : Fin n, 1 / ((2 * (u.val i : ℝ) + 1) ^ 2) := by
    rw [multipleTValue_def, ← e.symm.tsum_eq]
    exact tsum_congr hterm
  rw [htsum]
  exact tendsto_sum_finStrictMono_tsum hsum

private lemma oddHarmonicReplicateTwo_le_multipleTValue (N n : ℕ) :
    0 ≤ oddHarmonicReplicateTwo N n ∧
      oddHarmonicReplicateTwo N n ≤ multipleTValue (List.replicate n 2) := by
  refine ⟨Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity, ?_⟩
  have hmono : Monotone (fun M : ℕ ↦ oddHarmonicReplicateTwo M n) := fun M₁ M₂ hM ↦ by
    dsimp only [oddHarmonicReplicateTwo]
    let emb : {u : Fin n → Fin M₁ // StrictMono u} ↪ {u : Fin n → Fin M₂ // StrictMono u} :=
      ⟨fun u ↦ ⟨fun i ↦ Fin.castLE hM (u.val i), fun _ _ hij ↦ u.property hij⟩,
        fun u₁ u₂ h ↦ Subtype.ext (funext fun i ↦
          Fin.castLE_injective hM (congrFun (Subtype.mk.inj h) i))⟩
    rw [show (∑ u : {u : Fin n → Fin M₁ // StrictMono u},
          ∏ i : Fin n, 1 / ((2 * ((u.val i : ℕ) : ℝ) + 1) ^ 2)) =
        ∑ u ∈ Finset.univ.map emb, ∏ i : Fin n, 1 / ((2 * ((u.val i : ℕ) : ℝ) + 1) ^ 2) by
      rw [Finset.sum_map]; rfl]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
  exact hmono.ge_of_tendsto (tendsto_oddHarmonicReplicateTwo n) N

/-- Weierstrass cosine generating series for `MultipleZeta.multipleTValue` on blocks of twos
$\{2\}^n$ for all $x \in \mathbb{R}$:
$\sum_{n=0}^\infty (-1)^n\,t(\{2\}^n)\,x^{2n} = \cos\left(\frac{\pi x}{2}\right)$. -/
theorem hasSum_neg_one_pow_mul_multipleTValue_replicate_two_cos (x : ℝ) :
    HasSum
      (fun n : ℕ ↦ ((-1 : ℝ) ^ n * multipleTValue (List.replicate n 2)) * x ^ (2 * n))
      (Real.cos (Real.pi * x / 2)) := by
  have hdom : Summable (fun n : ℕ ↦ multipleTValue (List.replicate n 2) * |x| ^ (2 * n)) := by
    refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (multipleTValue_nonneg _) (by positivity))
      (fun n ↦ ?_) (Real.hasSum_cosh (Real.pi * |x|)).summable
    have hadm1 : ∀ c ∈ List.replicate n 2, 1 ≤ c := fun c hc ↦ by
      rw [List.eq_of_mem_replicate hc]; omega
    have hadm2 : ∀ h : List.replicate n 2 ≠ [], 2 ≤ (List.replicate n 2).getLast h := by
      cases n with
      | zero => intro h; exact (h rfl).elim
      | succ _ => intro _; simp
    have hle : multipleTValue (List.replicate n 2) ≤ Real.pi ^ (2 * n) / (2 * n).factorial :=
      ((multipleTValue_le_mzv hadm1 hadm2).trans_eq (mzv_replicate_two n)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by exact_mod_cast Nat.factorial_le (Nat.le_succ (2 * n))))
    calc
      multipleTValue (List.replicate n 2) * |x| ^ (2 * n) ≤
          (Real.pi ^ (2 * n) / (2 * n).factorial) * |x| ^ (2 * n) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
      _ = (Real.pi * |x|) ^ (2 * n) / (2 * n).factorial := by rw [mul_pow, div_mul_eq_mul_div]
  have htannery : Tendsto
      (fun N : ℕ ↦ ∑' n : ℕ, ((-1 : ℝ) ^ n * oddHarmonicReplicateTwo N n) * x ^ (2 * n))
      atTop
      (𝓝 (∑' n : ℕ, ((-1 : ℝ) ^ n * multipleTValue (List.replicate n 2)) * x ^ (2 * n))) := by
    refine tendsto_tsum_of_dominated_convergence hdom
      (fun n ↦ ((tendsto_oddHarmonicReplicateTwo n).const_mul ((-1 : ℝ) ^ n)).mul_const
        (x ^ (2 * n))) ?_
    filter_upwards with N n
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (oddHarmonicReplicateTwo_le_multipleTValue N n).1, abs_pow]
    exact mul_le_mul_of_nonneg_right (oddHarmonicReplicateTwo_le_multipleTValue N n).2
      (by positivity)
  have htsum_fin : ∀ N : ℕ,
      (∑' n : ℕ, ((-1 : ℝ) ^ n * oddHarmonicReplicateTwo N n) * x ^ (2 * n)) =
        ∏ k ∈ Finset.range N, (1 - x ^ 2 / (2 * (k : ℝ) + 1) ^ 2) := fun N ↦ by
    rw [tsum_eq_sum (s := Finset.range (N + 1))]
    · exact sum_neg_one_pow_mul_oddHarmonicReplicateTwo N x
    · intro n hn
      have hgt : N < n := Nat.lt_of_not_ge fun hle ↦ hn (Finset.mem_range.mpr (by omega))
      simp [oddHarmonicReplicateTwo_of_lt hgt]
  have hprod_cos : Tendsto
      (fun N : ℕ ↦ ∏ k ∈ Finset.range N, (1 - x ^ 2 / (2 * (k : ℝ) + 1) ^ 2))
      atTop (𝓝 (Real.cos (Real.pi * x / 2))) := by
    refine (Real.tendsto_weierstrass_cos_prod (Real.pi * x / 2)).congr fun N ↦
      Finset.prod_congr rfl fun k _ ↦ ?_
    have hk : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    rw [show 2 * (Real.pi * x / 2) / ((2 * (k : ℝ) + 1) * Real.pi) = x / (2 * (k : ℝ) + 1) by
      field_simp [Real.pi_ne_zero, hk], div_pow]
  simp_rw [htsum_fin] at htannery
  have hval := tendsto_nhds_unique htannery hprod_cos
  have hsum_t : Summable
      (fun n : ℕ ↦ ((-1 : ℝ) ^ n * multipleTValue (List.replicate n 2)) * x ^ (2 * n)) := by
    refine hdom.of_norm_bounded fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (multipleTValue_nonneg _), abs_pow]
  exact hval ▸ hsum_t.hasSum

/-- Closed-form evaluation of `MultipleZeta.multipleTValue` on a repeated block of twos $\{2\}^n$
for all $n \in \mathbb{N}$:
$t(\{2\}^n) = \frac{\pi^{2n}}{2^{2n}\,(2n)!}$. -/
theorem multipleTValue_replicate_two (n : ℕ) :
    multipleTValue (List.replicate n 2) =
      Real.pi ^ (2 * n) / ((2 : ℝ) ^ (2 * n) * (2 * n).factorial) := by
  have hcos_series : ∀ {q : ℝ}, 0 < q → q < 1 →
      HasSum (fun k : ℕ ↦
        ((-1 : ℝ) ^ k * (Real.pi ^ (2 * k) / ((2 : ℝ) ^ (2 * k) * (2 * k).factorial))) *
          q ^ (2 * k)) (Real.cos (Real.pi * q / 2)) := fun _ _ ↦
    (Real.hasSum_cos _).congr_fun fun k ↦ by rw [div_pow, mul_pow]; ring
  have heq := eq_of_hasSum_mul_pow_two_mul
    (fun _ _ ↦ hasSum_neg_one_pow_mul_multipleTValue_replicate_two_cos _)
    (fun hq0 hq1 ↦ hcos_series hq0 hq1) n
  exact mul_left_cancel₀ (pow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0)) heq

end ReplicateTwo

end MultipleZeta
