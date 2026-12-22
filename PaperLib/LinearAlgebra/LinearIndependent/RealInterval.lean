/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Countable
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Countable
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Linearly Independent Real Families in Open Intervals

This module constructs `K`-linearly independent families in `ℝ` over any countable semiring or
division ring `K` acting on `ℝ` (in particular `K = ℚ`) with entries prescribed in arbitrary
nonempty open intervals `Set.Ioo (l i) (u i)`, via the continuum-cardinality gap between
`Set.Ioo a b` and countable `K`-spans. All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `Real.exists_mem_Ioo_not_mem_of_countable`: every nonempty open interval `Set.Ioo a b` contains
  a real number avoiding any countable set `s : Set ℝ`.
* `Real.exists_mem_Ioo_not_mem_span`, `Real.exists_mem_Ioo_not_mem_span_of_countable`: every
  nonempty open interval `Set.Ioo a b` contains a real number outside the `K`-span of any
  countably indexed family or countable subset, for any countable semiring `K` acting on `ℝ`.
* `Real.exists_linearIndependent_snoc_mem_Ioo`: one-step `Fin.snoc` extension of a `K`-linearly
  independent finite tuple inside `Set.Ioo a b` over a countable division ring `K`.
* `Real.exists_linearIndependent_mem_Ioo_fin`, `Real.exists_linearIndependent_mem_Ioo`:
  existence of `K`-linearly independent families on `Fin n` and on any countable index type `ι`
  with `v i ∈ Set.Ioo (l i) (u i)` whenever `l i < u i`.
* `Real.exists_strictMono_linearIndependent_mem_Ioo`,
  `Real.exists_strictMono_linearIndependent_nat_mem_Ioo`: existence of strictly increasing
  `K`-linearly independent `Fin n`-tuples and `ℕ`-sequences inside any nonempty open interval
  `Set.Ioo a b`.
* `Real.linearIndependent_rat_one_pair_of_notMem_range`,
  `Real.exists_mem_Ioo_linearIndependent_rat_one_pair`,
  `Real.exists_strictMono_linearIndependent_rat_mem_Ioo_three`,
  `Real.not_linearIndependent_rat_pair_mem_Ioo`, `Real.not_exists_mem_Ioo_not_mem_span_real`,
  `Real.not_exists_linearIndependent_real_pair_mem_Ioo`,
  `Real.not_linearIndependent_int_snoc_two_one`,
  `Real.not_exists_mem_Ioo_not_mem_span_id`: concrete positive and hypothesis-sharpness
  examples over `ℚ`, `ℝ`, and `ℤ`.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin,
  ISBN 3-540-64243-9.
* M. Kuczma, *An Introduction to the Theory of Functional Equations and Inequalities*, 2nd ed.,
  Birkhäuser Basel, 2009, doi:10.1007/978-3-7643-8749-5.
* [S. Axler, *Linear Algebra Done Right*][axler2024] (2024), 4th ed., Undergraduate Texts in
  Mathematics, Springer, doi:10.1007/978-3-031-41026-0.
* Teeradej Kittipassorn, Thanaporn Sumalroj, *Multithreshold multipartite graphs with small
  parts*, arXiv:2212.00745 (2022) (source licensed under CC BY 4.0).

## Tags

linear independence, open interval, countable span, continuum cardinality, Hamel basis
-/

public section

namespace Real

section Avoidance

/-- Any nonempty open real interval `Set.Ioo a b` contains an element outside any countable set
`s : Set ℝ`. -/
theorem exists_mem_Ioo_not_mem_of_countable {a b : ℝ} (hab : a < b) {s : Set ℝ}
    (hs : s.Countable) : ∃ x ∈ Set.Ioo a b, x ∉ s := by
  by_contra! h
  have hcount : (Set.Ioo a b).Countable := hs.mono h
  have hle : Cardinal.continuum ≤ Cardinal.aleph0 := by
    rw [← Cardinal.mk_Ioo_real hab]
    exact Cardinal.le_aleph0_iff_set_countable.mpr hcount
  exact hle.not_gt Cardinal.aleph0_lt_continuum

/-- For any countable semiring `K` acting on `ℝ` and any countable family `v : ι → ℝ`, every
nonempty open interval `Set.Ioo a b` contains a real number outside
`Submodule.span K (Set.range v)`. -/
theorem exists_mem_Ioo_not_mem_span (K : Type*) [Semiring K] [Countable K] [Module K ℝ]
    {ι : Type*} [Countable ι] {a b : ℝ} (hab : a < b) (v : ι → ℝ) :
    ∃ x ∈ Set.Ioo a b, x ∉ Submodule.span K (Set.range v) := by
  have hsub : Countable (Submodule.span K (Set.range v)) := inferInstance
  have hcount : (Submodule.span K (Set.range v) : Set ℝ).Countable := by
    rw [← Set.countable_coe_iff, SetLike.coe_sort_coe]
    exact hsub
  exact exists_mem_Ioo_not_mem_of_countable hab hcount

/-- For any countable semiring `K` acting on `ℝ` and any countable subset `s : Set ℝ`, every
nonempty open interval `Set.Ioo a b` contains a real number outside `Submodule.span K s`. -/
theorem exists_mem_Ioo_not_mem_span_of_countable (K : Type*) [Semiring K] [Countable K]
    [Module K ℝ] {a b : ℝ} (hab : a < b) {s : Set ℝ} (hs : s.Countable) :
    ∃ x ∈ Set.Ioo a b, x ∉ Submodule.span K s := by
  have : Countable s := hs.to_subtype
  simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using
    exists_mem_Ioo_not_mem_span K hab ((↑) : s → ℝ)

/-- Given a `K`-linearly independent `n`-tuple `v : Fin n → ℝ` over a countable division ring `K`,
every nonempty open interval `Set.Ioo a b` contains a real number `x` such that `Fin.snoc v x` is
`K`-linearly independent. -/
theorem exists_linearIndependent_snoc_mem_Ioo (K : Type*) [DivisionRing K] [Countable K]
    [Module K ℝ] {n : ℕ} {v : Fin n → ℝ} (hv : LinearIndependent K v) {a b : ℝ}
    (hab : a < b) : ∃ x ∈ Set.Ioo a b, LinearIndependent K (Fin.snoc v x) := by
  obtain ⟨x, hx_mem, hx_span⟩ := exists_mem_Ioo_not_mem_span K hab v
  exact ⟨x, hx_mem, hv.finSnoc hx_span⟩

end Avoidance

section Families

/-- For any countable division ring `K` acting on `ℝ` and any `n : ℕ`, given `l u : Fin n → ℝ`
with `l i < u i` for all `i`, there exists a `K`-linearly independent tuple `v : Fin n → ℝ` with
`v i ∈ Set.Ioo (l i) (u i)` for every `i`. -/
theorem exists_linearIndependent_mem_Ioo_fin (K : Type*) [DivisionRing K] [Countable K]
    [Module K ℝ] {n : ℕ} {l u : Fin n → ℝ} (hlu : ∀ i, l i < u i) :
    ∃ v : Fin n → ℝ, LinearIndependent K v ∧ ∀ i, v i ∈ Set.Ioo (l i) (u i) := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0, linearIndependent_empty_type, fun i ↦ i.elim0⟩
  | succ n ih =>
    obtain ⟨v, hv_li, hv_mem⟩ :=
      ih (l := fun i ↦ l i.castSucc) (u := fun i ↦ u i.castSucc) fun i ↦ hlu i.castSucc
    obtain ⟨x, hx_mem, hx_li⟩ :=
      exists_linearIndependent_snoc_mem_Ioo K hv_li (hlu (Fin.last n))
    refine ⟨Fin.snoc v x, hx_li, Fin.lastCases ?_ ?_⟩
    · simpa using hx_mem
    · intro i
      simpa using hv_mem i

private theorem exists_linearIndependent_mem_Ioo_nat (K : Type*) [DivisionRing K] [Countable K]
    [Module K ℝ] {l u : ℕ → ℝ} (hlu : ∀ n, l n < u n) :
    ∃ w : ℕ → ℝ, LinearIndependent K w ∧ ∀ n, w n ∈ Set.Ioo (l n) (u n) := by
  classical
  -- Step 1: Build a coherent sequence of finite independent tuples by `Nat.rec`.
  let seq : ∀ n : ℕ,
      { v : Fin n → ℝ //
        LinearIndependent K v ∧ ∀ i : Fin n, v i ∈ Set.Ioo (l i) (u i) } :=
    Nat.rec ⟨Fin.elim0, linearIndependent_empty_type, fun i ↦ i.elim0⟩ fun n cur ↦
      let h := exists_linearIndependent_snoc_mem_Ioo K cur.property.1 (hlu n)
      ⟨Fin.snoc cur.val h.choose, h.choose_spec.2,
        Fin.lastCases (by simpa using h.choose_spec.1) (fun i ↦ by simpa using cur.property.2 i)⟩
  -- Step 2: Extract the diagonal sequence `w` and verify prefix coherence.
  let w : ℕ → ℝ := fun n ↦ (seq (n + 1)).val (Fin.last n)
  have hseq_eq : ∀ (m : ℕ) (i : Fin m), (seq m).val i = w i := by
    intro m
    induction m with
    | zero => intro i; exact i.elim0
    | succ m ih =>
      refine Fin.lastCases rfl fun i ↦ ?_
      dsimp only [seq]
      rw [Fin.snoc_castSucc]
      exact ih i
  -- Step 3: Check linear independence of `w` on every finite subset via `seq (s.sup id + 1)`.
  have hw_li : LinearIndependent K w := by
    rw [linearIndependent_iff_linearIndepOn_finset]
    intro s
    let m : ℕ := s.sup id + 1
    let f : ↥(s : Set ℕ) → Fin m := fun k ↦
      ⟨k.val, Nat.lt_succ_of_le (Finset.le_sup (f := id) k.property)⟩
    have hf : Function.Injective f := fun a b hab ↦ Subtype.ext (congrArg Fin.val hab)
    have hcomp : ((s : Set ℕ).domRestrict w) = (seq m).val ∘ f := by
      ext k
      exact (hseq_eq m (f k)).symm
    change LinearIndependent K ((s : Set ℕ).domRestrict w)
    rw [hcomp]
    exact (seq m).property.1.comp f hf
  exact ⟨w, hw_li, fun n ↦ by simpa [w] using (seq (n + 1)).property.2 (Fin.last n)⟩

/-- For any countable division ring `K` acting on `ℝ` and any countable index type `ι`, given
`l u : ι → ℝ` with `l i < u i` for all `i`, there exists a `K`-linearly independent family
`v : ι → ℝ` with `v i ∈ Set.Ioo (l i) (u i)` for every `i`. -/
theorem exists_linearIndependent_mem_Ioo (K : Type*) [DivisionRing K] [Countable K]
    [Module K ℝ] {ι : Type*} [Countable ι] {l u : ι → ℝ} (hlu : ∀ i, l i < u i) :
    ∃ v : ι → ℝ, LinearIndependent K v ∧ ∀ i, v i ∈ Set.Ioo (l i) (u i) := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let l' : ℕ → ℝ := fun n ↦ if h : ∃ i, e i = n then l h.choose else 0
  let u' : ℕ → ℝ := fun n ↦ if h : ∃ i, e i = n then u h.choose else 1
  have hlu' : ∀ n, l' n < u' n := fun n ↦ by
    by_cases h : ∃ i, e i = n
    · simp only [l', u', h, ↓reduceDIte]
      exact hlu h.choose
    · simp only [l', u', h, ↓reduceDIte]
      exact zero_lt_one
  obtain ⟨w, hw_li, hw_mem⟩ := exists_linearIndependent_mem_Ioo_nat K hlu'
  refine ⟨w ∘ e, hw_li.comp e he, fun i ↦ ?_⟩
  have hex : ∃ j, e j = e i := ⟨i, rfl⟩
  have hch : hex.choose = i := he hex.choose_spec
  simpa only [Function.comp_apply, l', u', hex, ↓reduceDIte, hch] using hw_mem (e i)

/-- For any countable division ring `K` acting on `ℝ`, any `n : ℕ`, and any `a < b`, there exists
a strictly increasing `K`-linearly independent tuple `v : Fin n → ℝ` taking values in
`Set.Ioo a b`. -/
theorem exists_strictMono_linearIndependent_mem_Ioo (K : Type*) [DivisionRing K] [Countable K]
    [Module K ℝ] (n : ℕ) {a b : ℝ} (hab : a < b) :
    ∃ v : Fin n → ℝ, StrictMono v ∧ LinearIndependent K v ∧ ∀ i, v i ∈ Set.Ioo a b := by
  cases n with
  | zero =>
    exact ⟨Fin.elim0, fun i ↦ i.elim0, linearIndependent_empty_type, fun i ↦ i.elim0⟩
  | succ m =>
    let n' : ℕ := m + 1
    have hn' : (0 : ℝ) < n' := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hba : 0 < b - a := sub_pos.mpr hab
    let l : Fin n' → ℝ := fun i ↦ a + (i : ℝ) * (b - a) / n'
    let u : Fin n' → ℝ := fun i ↦ a + ((i : ℝ) + 1) * (b - a) / n'
    have hlu : ∀ i, l i < u i := fun i ↦ by
      dsimp only [l, u]
      gcongr
      exact lt_add_one _
    obtain ⟨v, hv_li, hv_mem⟩ := exists_linearIndependent_mem_Ioo_fin K hlu
    refine ⟨v, ?_, hv_li, fun i ↦ ?_⟩
    · intro i j hij
      have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.mp hij)
      have hul : u i ≤ l j := by
        dsimp only [u, l]
        gcongr
      exact (hv_mem i).2.trans_le (hul.trans (hv_mem j).1.le)
    · have ha_le : a ≤ l i :=
        le_add_of_nonneg_right (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hba.le) hn'.le)
      have hu_le : u i ≤ b := by
        have hi_le : (i : ℝ) + 1 ≤ n' := by exact_mod_cast Nat.succ_le_of_lt i.isLt
        have hdiv : ((i : ℝ) + 1) * (b - a) / n' ≤ b - a :=
          (div_le_iff₀ hn').mpr ((mul_le_mul_of_nonneg_right hi_le hba.le).trans_eq (mul_comm _ _))
        dsimp only [u]
        linarith
      exact ⟨ha_le.trans_lt (hv_mem i).1, (hv_mem i).2.trans_le hu_le⟩

/-- For any countable division ring `K` acting on `ℝ` and any `a < b`, there exists a strictly
increasing `K`-linearly independent sequence `v : ℕ → ℝ` taking values in `Set.Ioo a b`. -/
theorem exists_strictMono_linearIndependent_nat_mem_Ioo (K : Type*) [DivisionRing K] [Countable K]
    [Module K ℝ] {a b : ℝ} (hab : a < b) :
    ∃ v : ℕ → ℝ, StrictMono v ∧ LinearIndependent K v ∧ ∀ n, v n ∈ Set.Ioo a b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let l : ℕ → ℝ := fun n ↦ b - (b - a) / (2 : ℝ) ^ n
  let u : ℕ → ℝ := fun n ↦ b - (b - a) / (2 : ℝ) ^ (n + 1)
  have hlu : ∀ n, l n < u n := fun n ↦ by
    dsimp only [l, u]
    gcongr
    · norm_num
    · exact Nat.lt_succ_self n
  obtain ⟨v, hv_li, hv_mem⟩ := exists_linearIndependent_mem_Ioo_nat K hlu
  refine ⟨v, ?_, hv_li, fun n ↦ ?_⟩
  · refine strictMono_nat_of_lt_succ fun n ↦ ?_
    have hul : u n = l (n + 1) := rfl
    exact (hv_mem n).2.trans (hul ▸ (hv_mem (n + 1)).1)
  · have ha_le : a ≤ l n := by
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have hdiv : (b - a) / (2 : ℝ) ^ n ≤ b - a := div_le_self hba.le hpow
      dsimp only [l]
      linarith
    have hu_lt : u n < b := by
      dsimp only [u]
      exact sub_lt_self b (div_pos hba (pow_pos (by norm_num) _))
    exact ⟨ha_le.trans_lt (hv_mem n).1, (hv_mem n).2.trans hu_lt⟩

end Families

section Examples

/-- Any irrational real number `r ∉ Set.range ((↑) : ℚ → ℝ)` forms a `ℚ`-linearly independent
pair `![1, r]`. -/
theorem linearIndependent_rat_one_pair_of_notMem_range {r : ℝ}
    (hr : r ∉ Set.range ((↑) : ℚ → ℝ)) :
    LinearIndependent ℚ ![(1 : ℝ), r] := by
  rw [LinearIndependent.pair_iff' one_ne_zero]
  intro q hq
  apply hr
  refine ⟨q, ?_⟩
  simpa [Rat.smul_def] using hq

/-- Every nonempty open real interval `Set.Ioo a b` contains an irrational real number `r` forming
a `ℚ`-linearly independent pair `![1, r]`. -/
theorem exists_mem_Ioo_linearIndependent_rat_one_pair {a b : ℝ} (hab : a < b) :
    ∃ r ∈ Set.Ioo a b, r ∉ Set.range ((↑) : ℚ → ℝ) ∧ LinearIndependent ℚ ![(1 : ℝ), r] := by
  obtain ⟨r, hr_mem, hr_span⟩ :=
    exists_mem_Ioo_not_mem_span ℚ hab (fun _ : Fin 1 ↦ (1 : ℝ))
  have hr_not : r ∉ Set.range ((↑) : ℚ → ℝ) := by
    rintro ⟨q, rfl⟩
    apply hr_span
    have h1 : (1 : ℝ) ∈ Submodule.span ℚ (Set.range (fun _ : Fin 1 ↦ (1 : ℝ))) :=
      Submodule.subset_span ⟨0, rfl⟩
    simpa [Rat.smul_def] using Submodule.smul_mem _ q h1
  exact ⟨r, hr_mem, hr_not, linearIndependent_rat_one_pair_of_notMem_range hr_not⟩

/-- Non-vacuity example: there exists a strictly increasing `ℚ`-linearly independent triple in
`Set.Ioo (0 : ℝ) 1`. -/
theorem exists_strictMono_linearIndependent_rat_mem_Ioo_three :
    ∃ v : Fin 3 → ℝ, StrictMono v ∧ LinearIndependent ℚ v ∧ ∀ i, v i ∈ Set.Ioo (0 : ℝ) 1 :=
  exists_strictMono_linearIndependent_mem_Ioo ℚ 3 zero_lt_one

/-- Separation example: `![1 / 3, 2 / 3]` is strictly increasing and lies inside
`Set.Ioo (0 : ℝ) 1`, yet fails to be `ℚ`-linearly independent. -/
theorem not_linearIndependent_rat_pair_mem_Ioo :
    let v : Fin 2 → ℝ := ![(1 : ℝ) / 3, 2 / 3]
    StrictMono v ∧ (∀ i, v i ∈ Set.Ioo (0 : ℝ) 1) ∧ ¬ LinearIndependent ℚ v := by
  intro v
  refine ⟨?_, ?_, ?_⟩
  · refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
    fin_cases i
    norm_num [v]
  · intro i
    fin_cases i <;> norm_num [v]
  · rw [LinearIndependent.pair_iff]
    push Not
    refine ⟨2, -1, ?_, by decide⟩
    norm_num [Rat.smul_def]

/-- Sharpness of `[Countable K]` in `Real.exists_mem_Ioo_not_mem_span`: over the uncountable
field `K = ℝ`, `Submodule.span ℝ (Set.range (fun _ : Fin 1 ↦ (1 : ℝ)))` contains all of
`Set.Ioo (0 : ℝ) 1`. -/
theorem not_exists_mem_Ioo_not_mem_span_real :
    ¬ ∃ x ∈ Set.Ioo (0 : ℝ) 1,
      x ∉ Submodule.span ℝ (Set.range (fun _ : Fin 1 ↦ (1 : ℝ))) := by
  rintro ⟨x, -, hx⟩
  apply hx
  have h1 : (1 : ℝ) ∈ Submodule.span ℝ (Set.range (fun _ : Fin 1 ↦ (1 : ℝ))) :=
    Submodule.subset_span ⟨0, rfl⟩
  simpa only [smul_eq_mul, mul_one] using Submodule.smul_mem _ x h1

/-- Sharpness of `[Countable K]` in `Real.exists_linearIndependent_mem_Ioo_fin`: over the
uncountable field `K = ℝ`, no pair of real numbers in `Set.Ioo (0 : ℝ) 1` is `ℝ`-linearly
independent. -/
theorem not_exists_linearIndependent_real_pair_mem_Ioo :
    ¬ ∃ v : Fin 2 → ℝ, LinearIndependent ℝ v ∧ ∀ i, v i ∈ Set.Ioo (0 : ℝ) 1 := by
  rintro ⟨v, hv, hv_mem⟩
  have h0 : v 0 ≠ 0 := (hv_mem 0).1.ne'
  have h1 := (Fintype.linearIndependent_iff.mp hv) ![v 1, -v 0] (by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    ring) 1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, neg_eq_zero] at h1
  exact h0 h1

/-- Sharpness of `[DivisionRing K]` in `Real.exists_linearIndependent_snoc_mem_Ioo`: over `ℤ`,
`1 ∈ Set.Ioo (0 : ℝ) 2` avoids `Submodule.span ℤ (Set.range ![(2 : ℝ)])`, yet `Fin.snoc ![2] 1`
is `ℤ`-linearly dependent. -/
theorem not_linearIndependent_int_snoc_two_one :
    (1 : ℝ) ∈ Set.Ioo (0 : ℝ) 2 ∧
      (1 : ℝ) ∉ Submodule.span ℤ (Set.range ![(2 : ℝ)]) ∧
      ¬ LinearIndependent ℤ (Fin.snoc ![(2 : ℝ)] (1 : ℝ)) := by
  refine ⟨⟨zero_lt_one, one_lt_two⟩, ?_, ?_⟩
  · intro hmem
    have hrange : Set.range ![(2 : ℝ)] = {(2 : ℝ)} := Set.range_unique
    rw [hrange, Submodule.mem_span_singleton] at hmem
    obtain ⟨k, hk⟩ := hmem
    have hcast : ((2 * k : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
      simpa [zsmul_eq_mul, mul_comm] using hk
    have hint : 2 * k = 1 := Int.cast_inj.mp hcast
    omega
  · intro hli
    have h0 := (Fintype.linearIndependent_iff.mp hli) ![1, -2] (by
      rw [Fin.sum_univ_two]
      norm_num [Fin.snoc]) 0
    norm_num at h0

/-- Sharpness of `[Countable ι]` in `Real.exists_mem_Ioo_not_mem_span`: for the uncountable
family `id : ℝ → ℝ`, `Submodule.span ℚ (Set.range id)` equals `⊤`. -/
theorem not_exists_mem_Ioo_not_mem_span_id :
    ¬ ∃ x ∈ Set.Ioo (0 : ℝ) 1, x ∉ Submodule.span ℚ (Set.range (id : ℝ → ℝ)) := by
  rintro ⟨x, -, hx⟩
  exact hx (Submodule.subset_span ⟨x, rfl⟩)

end Examples

end Real
