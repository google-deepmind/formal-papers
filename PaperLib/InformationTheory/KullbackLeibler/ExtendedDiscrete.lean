/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.InformationTheory.Entropy.Shannon

import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Extended Discrete Kullback–Leibler Divergence on Finite Types

This module develops extended discrete Kullback–Leibler divergence in `WithTop ℝ` on finite types,
including Klein's inequality, Gibbs' inequality and zero characterization, finite fiber-sum /
log-sum contraction and its proportionality equality criterion, rescaled discrete Pinsker
inequalities for arbitrary nonnegative weight vectors of equal total mass, joint lower
semicontinuity on the nonnegative orthant, and strict convexity in the first argument on the
reference support cone.

## Main declarations

* `InformationTheory.klDivWithTop`, `InformationTheory.klDivWithTop_def`,
  `InformationTheory.klDivWithTop_eq_top_iff`, `InformationTheory.klDivWithTop_ne_top_iff`,
  `InformationTheory.klDivWithTop_eq_coe`, `InformationTheory.klDivWithTop_eq_coe_sum_sub`,
  `InformationTheory.klDivWithTop_self`, `InformationTheory.klDivWithTop_zero_left`,
  `InformationTheory.discreteKLDiv_eq_sum_sub`,
  `InformationTheory.exists_nontrivial_klDivWithTop_pos_and_eq_top`: extended discrete KL
  divergence in `WithTop ℝ`.
* `InformationTheory.sum_sub_le_klDivWithTop`, `InformationTheory.klDivWithTop_eq_sum_sub_iff`,
  `InformationTheory.klDivWithTop_nonneg_of_sum_le`,
  `InformationTheory.discreteKLDiv_eq_zero_iff_of_sum_eq`,
  `InformationTheory.klDivWithTop_eq_zero_iff`:
  Klein's inequality, its equality criterion, Gibbs' inequality, and zero characterizations.
* `InformationTheory.discreteKLDiv_fiberSum_le`, `InformationTheory.discreteKLDiv_fiberSum_eq_iff`,
  `InformationTheory.klDivWithTop_fiberSum_le`: finite log-sum / fiber-sum contraction and its
  proportionality equality criterion.
* `InformationTheory.sum_abs_sub_sq_le_two_mul_sum_mul_discreteKLDiv`,
  `InformationTheory.sum_abs_sub_sq_le_of_klDivWithTop_le`: rescaled discrete Pinsker inequalities.
* `InformationTheory.lowerSemicontinuousOn_klDivWithTop`,
  `InformationTheory.strictConvexOn_discreteKLDiv_left`: joint lower semicontinuity and strict
  convexity under standard Lean axioms.

## References

* Koyo Hayashi, Hiroshi Hirai, Keiya Sakabe, *Finding Hall Blockers by Matrix Scaling*,
  arXiv:2204.07425 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Topology

namespace InformationTheory

/-! ### Extended discrete Kullback–Leibler divergence -/

section Basic

variable {ι : Type*} [Fintype ι]

/-- Extended discrete Kullback–Leibler divergence in `WithTop ℝ`, taking the value `⊤` whenever
some coordinate satisfies `p i ≠ 0` and `q i = 0`, and coercing `discreteKLDiv p q` otherwise. -/
noncomputable def klDivWithTop (p q : ι → ℝ) : WithTop ℝ :=
  by classical exact if ∃ i, p i ≠ 0 ∧ q i = 0 then ⊤ else ↑(discreteKLDiv p q)

/-- Definitional unfolding of `InformationTheory.klDivWithTop`. -/
theorem klDivWithTop_def (p q : ι → ℝ) :
    klDivWithTop p q = if ∃ i, p i ≠ 0 ∧ q i = 0 then ⊤ else ↑(discreteKLDiv p q) := by
  classical simp only [klDivWithTop]

@[simp, grind =] theorem klDivWithTop_eq_top_iff (p q : ι → ℝ) :
    klDivWithTop p q = ⊤ ↔ ∃ i, p i ≠ 0 ∧ q i = 0 := by
  rw [klDivWithTop_def]; split_ifs with h <;> simp [h]

/-- `klDivWithTop p q` is finite (`≠ ⊤`) if and only if `p` vanishes wherever `q` vanishes. -/
theorem klDivWithTop_ne_top_iff (p q : ι → ℝ) :
    klDivWithTop p q ≠ ⊤ ↔ ∀ i, q i = 0 → p i = 0 := by
  rw [ne_eq, klDivWithTop_eq_top_iff]; push Not
  exact forall_congr' fun i ↦ ⟨fun h hq ↦ by_contra fun hp ↦ h hp hq, fun h hp hq ↦ hp (h hq)⟩

/-- When `p` vanishes wherever `q` vanishes, `klDivWithTop p q` coincides with
`↑(discreteKLDiv p q)`. -/
theorem klDivWithTop_eq_coe {p q : ι → ℝ} (h : ∀ i, q i = 0 → p i = 0) :
    klDivWithTop p q = ↑(discreteKLDiv p q) := by
  rw [klDivWithTop_def, ite_eq_right_iff]; rintro ⟨i, hp, hq⟩; exact absurd (h i hq) hp

/-- Log-difference sum representation of `discreteKLDiv` when `p` vanishes wherever `q` does. -/
theorem discreteKLDiv_eq_sum_sub {p q : ι → ℝ} (h : ∀ i, q i = 0 → p i = 0) :
    discreteKLDiv p q = ∑ i, (p i * Real.log (p i) - p i * Real.log (q i)) := by
  rw [discreteKLDiv_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hp : p i = 0
  · simp [hp]
  · rw [Real.log_div hp (fun hq ↦ hp (h i hq)), mul_sub]

/-- When `p` vanishes wherever `q` vanishes, `klDivWithTop p q` equals the coerced sum
`∑ i, (p i * log (p i) - p i * log (q i))`. -/
theorem klDivWithTop_eq_coe_sum_sub {p q : ι → ℝ} (h : ∀ i, q i = 0 → p i = 0) :
    klDivWithTop p q = ↑(∑ i, (p i * Real.log (p i) - p i * Real.log (q i))) := by
  rw [klDivWithTop_eq_coe h, discreteKLDiv_eq_sum_sub h]

@[simp] theorem klDivWithTop_self (p : ι → ℝ) : klDivWithTop p p = 0 := by
  rw [klDivWithTop_eq_coe (fun _ h ↦ h), discreteKLDiv_self, WithTop.coe_zero]

@[simp] theorem klDivWithTop_zero_left (q : ι → ℝ) : klDivWithTop 0 q = 0 := by
  rw [klDivWithTop_eq_coe (p := 0) (fun _ _ ↦ rfl), discreteKLDiv_eq_sum]; simp

private lemma sq_sqrt_sub_sqrt_le_kl_summand {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : v = 0 → u = 0) : (√u - √v) ^ 2 ≤ u * Real.log (u / v) - (u - v) := by
  rcases hv.eq_or_lt with rfl | hv_pos
  · simp [huv rfl]
  · by_cases hu0 : u = 0
    · simp [hu0, Real.sq_sqrt hv_pos.le]
    · have h := TauCeti.sq_sqrt_sub_sqrt_le_mul_log_sub_mul_log_sub hv_pos hu
      rw [Real.log_div hu0 hv_pos.ne']; linarith

/-- Klein's inequality in `WithTop ℝ`: for nonnegative vectors `p` and `q`,
`↑(∑ i, (p i - q i)) ≤ klDivWithTop p q`. -/
theorem sum_sub_le_klDivWithTop {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    (↑(∑ i, (p i - q i)) : WithTop ℝ) ≤ klDivWithTop p q := by
  by_cases htop : klDivWithTop p q = ⊤
  · rw [htop]; exact le_top
  · have hsupp := (klDivWithTop_ne_top_iff p q).1 htop
    rw [klDivWithTop_eq_coe_sum_sub hsupp, WithTop.coe_le_coe]
    exact Finset.sum_le_sum fun i _ ↦ Real.sub_le_mul_log_sub_mul_log (hp i) (hq i) (hsupp i)

/-- Equality characterization of Klein's inequality in `WithTop ℝ`: for nonnegative vectors
`p` and `q`, `klDivWithTop p q = ↑(∑ i, (p i - q i))` if and only if `p = q`. -/
theorem klDivWithTop_eq_sum_sub_iff {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    klDivWithTop p q = (↑(∑ i, (p i - q i)) : WithTop ℝ) ↔ p = q := by
  refine ⟨fun heq ↦ ?_, fun h ↦ ?_⟩
  · have hsupp := (klDivWithTop_ne_top_iff p q).1 (heq ▸ WithTop.coe_ne_top)
    rw [klDivWithTop_eq_coe_sum_sub hsupp, WithTop.coe_eq_coe] at heq
    have hle : ∑ i, (√(p i) - √(q i)) ^ 2 ≤ 0 := by
      calc ∑ i, (√(p i) - √(q i)) ^ 2
          ≤ ∑ i, (p i * Real.log (p i / q i) - (p i - q i)) :=
            Finset.sum_le_sum fun i _ ↦ sq_sqrt_sub_sqrt_le_kl_summand (hp i) (hq i) (hsupp i)
        _ = 0 := by
          rw [Finset.sum_sub_distrib, ← discreteKLDiv_eq_sum, discreteKLDiv_eq_sum_sub hsupp,
            heq, sub_self]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).1
      (le_antisymm hle (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))
    funext i
    rw [← Real.sq_sqrt (hp i), ← Real.sq_sqrt (hq i),
      sub_eq_zero.1 (sq_eq_zero_iff.1 (hzero i (Finset.mem_univ i)))]
  · subst h
    simp [klDivWithTop_self]

/-- Extended Gibbs' inequality: for nonnegative vectors `p` and `q` with `∑ i, q i ≤ ∑ i, p i`,
`0 ≤ klDivWithTop p q`. -/
theorem klDivWithTop_nonneg_of_sum_le {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hsum : ∑ i, q i ≤ ∑ i, p i) : 0 ≤ klDivWithTop p q :=
  le_trans (by rw [WithTop.coe_nonneg, Finset.sum_sub_distrib, sub_nonneg]; exact hsum)
    (sum_sub_le_klDivWithTop hp hq)

/-- Zero characterization of `discreteKLDiv` for nonnegative vectors of equal total mass when
`p` vanishes wherever `q` does. -/
theorem discreteKLDiv_eq_zero_iff_of_sum_eq {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hsum : ∑ i, p i = ∑ i, q i) (hsupp : ∀ i, q i = 0 → p i = 0) :
    discreteKLDiv p q = 0 ↔ p = q := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ discreteKLDiv_self p⟩
  have hle : ∑ i, (√(p i) - √(q i)) ^ 2 ≤ discreteKLDiv p q :=
    (Finset.sum_le_sum fun i _ ↦ sq_sqrt_sub_sqrt_le_kl_summand (hp i) (hq i) (hsupp i)).trans_eq
      (by rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← discreteKLDiv_eq_sum, hsum,
        sub_self, sub_zero])
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).1
    (le_antisymm (h0 ▸ hle) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))
  funext i
  rw [← Real.sq_sqrt (hp i), ← Real.sq_sqrt (hq i),
    sub_eq_zero.1 (sq_eq_zero_iff.1 (hzero i (Finset.mem_univ i)))]

/-- Zero characterization of `klDivWithTop`: for nonnegative vectors `p` and `q` of equal total
mass, `klDivWithTop p q = 0` if and only if `p = q`. -/
theorem klDivWithTop_eq_zero_iff {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hsum : ∑ i, p i = ∑ i, q i) : klDivWithTop p q = 0 ↔ p = q := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ klDivWithTop_self p⟩
  have hsupp := (klDivWithTop_ne_top_iff p q).1 (h0 ▸ WithTop.zero_ne_top)
  rw [klDivWithTop_eq_coe hsupp, WithTop.coe_eq_zero] at h0
  exact (discreteKLDiv_eq_zero_iff_of_sum_eq hp hq hsum hsupp).1 h0
end Basic

/-! ### Finite log-sum and fiber-sum contraction -/

section FiberSum

private lemma finset_kl_split_prop {ι : Type*} (s : Finset ι) {p q : ι → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i) (hsupp : ∀ i ∈ s, q i = 0 → p i = 0)
    (hP_pos : 0 < ∑ i ∈ s, p i) :
    0 < ∑ i ∈ s, q i ∧
      (∀ i ∈ s, 0 ≤ (∑ k ∈ s, p k) * q i / ∑ k ∈ s, q k) ∧
      (∀ i ∈ s, (∑ k ∈ s, p k) * q i / ∑ k ∈ s, q k = 0 → p i = 0) ∧
      ∑ i ∈ s, (p i * Real.log (p i / ((∑ k ∈ s, p k) * q i / ∑ k ∈ s, q k)) -
          (p i - (∑ k ∈ s, p k) * q i / ∑ k ∈ s, q k)) =
        (∑ i ∈ s, p i * Real.log (p i / q i)) -
          (∑ i ∈ s, p i) * Real.log ((∑ i ∈ s, p i) / ∑ i ∈ s, q i) := by
  have hQ0 : 0 ≤ ∑ i ∈ s, q i := Finset.sum_nonneg hq
  have hQ_pos : 0 < ∑ i ∈ s, q i := hQ0.lt_of_ne' fun hQ ↦
    hP_pos.ne' (Finset.sum_eq_zero fun i hi ↦
      hsupp i hi ((Finset.sum_eq_zero_iff_of_nonneg hq).1 hQ i hi))
  have hr0 : ∀ i ∈ s, 0 ≤ (∑ k ∈ s, p k) * q i / ∑ k ∈ s, q k := fun i hi ↦
    div_nonneg (mul_nonneg hP_pos.le (hq i hi)) hQ0
  have hrsupp : ∀ i ∈ s, (∑ k ∈ s, p k) * q i / ∑ k ∈ s, q k = 0 → p i = 0 := fun i hi hri ↦ by
    rw [div_eq_zero_iff] at hri
    exact hsupp i hi ((mul_eq_zero.1 (hri.resolve_right hQ_pos.ne')).resolve_left hP_pos.ne')
  have hrsum : ∑ i ∈ s, (∑ k ∈ s, p k) * q i / ∑ k ∈ s, q k = ∑ i ∈ s, p i := by
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc, mul_inv_cancel₀ hQ_pos.ne', mul_one]
  refine ⟨hQ_pos, hr0, hrsupp, ?_⟩
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hrsum, sub_self, sub_zero,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  by_cases hpi : p i = 0
  · simp [hpi]
  · have hqi : q i ≠ 0 := fun hq0 ↦ hpi (hsupp i hi hq0)
    have hdiv : p i / ((∑ k ∈ s, p k) * q i / ∑ k ∈ s, q k) =
        (p i / q i) / ((∑ k ∈ s, p k) / ∑ k ∈ s, q k) := by field_simp [hP_pos.ne', hQ_pos.ne', hqi]
    rw [hdiv, Real.log_div (div_pos ((hp i hi).lt_of_ne' hpi)
      ((hq i hi).lt_of_ne' hqi)).ne' (div_pos hP_pos hQ_pos).ne', mul_sub]

private lemma finset_mul_log_div_le_sum {ι : Type*} (s : Finset ι) {p q : ι → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i) (hsupp : ∀ i ∈ s, q i = 0 → p i = 0) :
    (∑ i ∈ s, p i) * Real.log ((∑ i ∈ s, p i) / ∑ i ∈ s, q i) ≤
      ∑ i ∈ s, p i * Real.log (p i / q i) := by
  rcases (Finset.sum_nonneg hp).eq_or_lt with hP | hP_pos
  · rw [← hP, zero_mul]
    exact le_of_eq (Finset.sum_eq_zero fun i hi ↦ by
      simp [(Finset.sum_eq_zero_iff_of_nonneg hp).1 hP.symm i hi]).symm
  · obtain ⟨_, hr0, hrsupp, hident⟩ := finset_kl_split_prop s hp hq hsupp hP_pos
    have hnn : 0 ≤ ∑ i ∈ s, (p i * Real.log (p i / ((∑ k ∈ s, p k) * q i / ∑ k ∈ s, q k)) -
        (p i - (∑ k ∈ s, p k) * q i / ∑ k ∈ s, q k)) :=
      Finset.sum_nonneg fun i hi ↦
        (sq_nonneg _).trans (sq_sqrt_sub_sqrt_le_kl_summand (hp i hi) (hr0 i hi) (hrsupp i hi))
    linarith

private lemma finset_mul_log_div_eq_sum_iff {ι : Type*} (s : Finset ι) {p q : ι → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i) (hsupp : ∀ i ∈ s, q i = 0 → p i = 0) :
    (∑ i ∈ s, p i) * Real.log ((∑ i ∈ s, p i) / ∑ i ∈ s, q i) =
      (∑ i ∈ s, p i * Real.log (p i / q i)) ↔
      ∀ i ∈ s, p i * (∑ j ∈ s, q j) = (∑ j ∈ s, p j) * q i := by
  refine ⟨fun heq i hi ↦ ?_, fun hprop ↦ ?_⟩
  · rcases (Finset.sum_nonneg hp).eq_or_lt with hP | hP_pos
    · have hpz : ∀ j ∈ s, p j = 0 := (Finset.sum_eq_zero_iff_of_nonneg hp).1 hP.symm
      rw [hpz i hi, ← hP, zero_mul, zero_mul]
    · obtain ⟨hQ_pos, hr0, hrsupp, hident⟩ := finset_kl_split_prop s hp hq hsupp hP_pos
      have hsq : ∑ j ∈ s, (√(p j) - √((∑ k ∈ s, p k) * q j / ∑ k ∈ s, q k)) ^ 2 ≤ 0 := by
        calc ∑ j ∈ s, (√(p j) - √((∑ k ∈ s, p k) * q j / ∑ k ∈ s, q k)) ^ 2
            ≤ ∑ j ∈ s, (p j * Real.log (p j / ((∑ k ∈ s, p k) * q j / ∑ k ∈ s, q k)) -
                (p j - (∑ k ∈ s, p k) * q j / ∑ k ∈ s, q k)) :=
              Finset.sum_le_sum fun j hj ↦
                sq_sqrt_sub_sqrt_le_kl_summand (hp j hj) (hr0 j hj) (hrsupp j hj)
          _ = 0 := by rw [hident, heq, sub_self]
      have hz := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).1
        (le_antisymm hsq (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)) i hi
      have hsqrt := sub_eq_zero.1 (sq_eq_zero_iff.1 hz)
      have hpr : p i = (∑ k ∈ s, p k) * q i / ∑ k ∈ s, q k := by
        rw [← Real.sq_sqrt (hp i hi), ← Real.sq_sqrt (hr0 i hi), hsqrt]
      rw [hpr]
      exact div_mul_cancel₀ _ hQ_pos.ne'
  · rcases (Finset.sum_nonneg hq).eq_or_lt with hQ | hQ_pos
    · have hpz : ∀ j ∈ s, p j = 0 := fun j hj ↦
        hsupp j hj ((Finset.sum_eq_zero_iff_of_nonneg hq).1 hQ.symm j hj)
      rw [Finset.sum_eq_zero hpz, zero_mul]
      exact (Finset.sum_eq_zero fun j hj ↦ by simp [hpz j hj]).symm
    · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      by_cases hpj : p j = 0
      · simp [hpj]
      · have hdiv : (∑ i ∈ s, p i) / ∑ i ∈ s, q i = p j / q j := by
          rw [div_eq_div_iff hQ_pos.ne' (fun hq0 ↦ hpj (hsupp j hj hq0))]
          simpa [mul_comm] using (hprop j hj).symm
        rw [hdiv]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Finite-real log-sum / fiber-sum contraction for `discreteKLDiv` along `f : ι → κ` when `p`
vanishes wherever `q` does. -/
theorem discreteKLDiv_fiberSum_le [DecidableEq κ] (f : ι → κ) {p q : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hsupp : ∀ i, q i = 0 → p i = 0) :
    discreteKLDiv (fun k ↦ ∑ i with f i = k, p i) (fun k ↦ ∑ i with f i = k, q i) ≤
      discreteKLDiv p q := by
  rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum,
    ← Finset.sum_fiberwise_of_maps_to (g := f) (fun i _ ↦ Finset.mem_univ (f i))]
  exact Finset.sum_le_sum fun k _ ↦
    finset_mul_log_div_le_sum _ (fun i _ ↦ hp i) (fun i _ ↦ hq i) (fun i _ ↦ hsupp i)

/-- Equality characterization in the fiber-sum contraction for `discreteKLDiv`: equality holds if
and only if `p` and `q` are proportional on every fiber `{i | f i = k}` of positive `q`-sum. -/
theorem discreteKLDiv_fiberSum_eq_iff [DecidableEq κ] (f : ι → κ) {p q : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hsupp : ∀ i, q i = 0 → p i = 0) :
    discreteKLDiv (fun k ↦ ∑ i with f i = k, p i) (fun k ↦ ∑ i with f i = k, q i) =
      discreteKLDiv p q ↔
      ∀ k, 0 < (∑ j with f j = k, q j) → ∀ i, f i = k →
        p i * (∑ j with f j = k, q j) = (∑ j with f j = k, p j) * q i := by
  rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum,
    ← Finset.sum_fiberwise_of_maps_to (g := f) (fun i _ ↦ Finset.mem_univ (f i))]
  have hle : ∀ k ∈ (Finset.univ : Finset κ),
      (∑ i with f i = k, p i) * Real.log ((∑ i with f i = k, p i) / ∑ i with f i = k, q i) ≤
        ∑ i with f i = k, p i * Real.log (p i / q i) :=
    fun k _ ↦ finset_mul_log_div_le_sum _ (fun i _ ↦ hp i) (fun i _ ↦ hq i) (fun i _ ↦ hsupp i)
  rw [Finset.sum_eq_sum_iff_of_le hle]
  refine ⟨fun h k _ i hik ↦ ?_, fun h k _ ↦ ?_⟩
  · exact (finset_mul_log_div_eq_sum_iff _ (fun j _ ↦ hp j) (fun j _ ↦ hq j)
      (fun j _ ↦ hsupp j)).1 (h k (Finset.mem_univ k)) i
      (Finset.mem_filter.2 ⟨Finset.mem_univ i, hik⟩)
  · refine (finset_mul_log_div_eq_sum_iff _ (fun j _ ↦ hp j) (fun j _ ↦ hq j)
      (fun j _ ↦ hsupp j)).2 fun i hi ↦ ?_
    have hik : f i = k := (Finset.mem_filter.1 hi).2
    rcases (Finset.sum_nonneg fun j _ ↦ hq j).eq_or_lt with hQ0 | hQpos
    · have hqz : ∀ j ∈ ({j | f j = k} : Finset ι), q j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hq j).1 hQ0.symm
      rw [← hQ0, hqz i hi, mul_zero, mul_zero]
    · exact h k hQpos i hik

/-- Extended log-sum / fiber-sum contraction in `WithTop ℝ` along `f : ι → κ` for nonnegative
weight vectors `p` and `q`. -/
theorem klDivWithTop_fiberSum_le [DecidableEq κ] (f : ι → κ) {p q : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    klDivWithTop (fun k ↦ ∑ i with f i = k, p i) (fun k ↦ ∑ i with f i = k, q i) ≤
      klDivWithTop p q := by
  by_cases htop : klDivWithTop p q = ⊤
  · rw [htop]; exact le_top
  · have hsupp := (klDivWithTop_ne_top_iff p q).1 htop
    have hfib : ∀ k, (∑ i with f i = k, q i) = 0 → (∑ i with f i = k, p i) = 0 := fun k hk ↦
      Finset.sum_eq_zero fun i hi ↦
        hsupp i ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hq j).1 hk i hi)
    rw [klDivWithTop_eq_coe hfib, klDivWithTop_eq_coe hsupp, WithTop.coe_le_coe]
    exact discreteKLDiv_fiberSum_le f hp hq hsupp
end FiberSum

/-! ### Rescaled discrete Pinsker inequality -/

section Pinsker

private lemma ckk_scalar_pos {t : ℝ} (ht : 0 < t) :
    3 * (t - 1) ^ 2 ≤ (2 * t + 4) * (t * Real.log t - t + 1) := by
  let g : ℝ → ℝ := fun x ↦ (2 * x + 4) * (x * Real.log x - x + 1) - 3 * (x - 1) ^ 2
  let g₁ : ℝ → ℝ := fun x ↦ 4 * (x + 1) * Real.log x - 8 * (x - 1)
  let g₂ : ℝ → ℝ := fun x ↦ 4 * (Real.log x + x⁻¹ - 1)
  have hg₁_deriv : ∀ x > 0, HasDerivAt g₁ (g₂ x) x := fun x hx ↦ by
    have h1 : HasDerivAt (fun y ↦ 4 * (y + 1)) 4 x := by
      simpa using ((hasDerivAt_id x).add_const 1).const_mul 4
    have h3 : HasDerivAt (fun y ↦ 8 * (y - 1)) 8 x := by
      simpa using ((hasDerivAt_id x).sub_const 1).const_mul 8
    refine ((h1.mul (Real.hasDerivAt_log hx.ne')).sub h3).congr_deriv (by
      dsimp [g₂]; field_simp [hx.ne']; ring)
  have hg₂_nonneg : ∀ x > 0, 0 ≤ g₂ x := fun x hx ↦ by
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.2 hx)
    rw [Real.log_inv] at hlog; dsimp [g₂]; linarith
  have hg₁_mono : MonotoneOn g₁ (Set.Ioi 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
      (fun x hx ↦ (hg₁_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hg₁_deriv x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx ↦ hg₂_nonneg x (interior_subset hx))
  have hg_deriv : ∀ x > 0, HasDerivAt g (g₁ x) x := fun x hx ↦ by
    have ha : HasDerivAt (fun y ↦ 2 * y + 4) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul 2).add_const 4
    have hb : HasDerivAt (fun y ↦ y * Real.log y - y + 1) (Real.log x) x :=
      (((Real.hasDerivAt_mul_log hx.ne').sub (hasDerivAt_id x)).add_const 1).congr_deriv (by ring)
    have hc : HasDerivAt (fun y ↦ 3 * (y - 1) ^ 2) (6 * (x - 1)) x :=
      ((((hasDerivAt_id x).sub_const 1).pow 2).const_mul 3).congr_deriv (by dsimp; ring)
    refine ((ha.mul hb).sub hc).congr_deriv ?_; dsimp [g₁]; ring
  have hg₁_one : g₁ 1 = 0 := by simp [g₁]
  have hg_one : g 1 = 0 := by simp [g]
  suffices 0 ≤ g t by dsimp [g] at this; linarith
  rcases le_total t 1 with ht1 | h1t
  · exact hg_one ▸ antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t 1)
      (fun x hx ↦ (hg_deriv x (ht.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hg_deriv x (ht.trans_le (interior_subset hx).1)).hasDerivWithinAt)
      (fun x hx ↦ hg₁_one ▸ hg₁_mono (ht.trans_le (interior_subset hx).1) zero_lt_one
        (interior_subset hx).2) ⟨le_rfl, ht1⟩ ⟨ht1, le_rfl⟩ ht1
  · exact hg_one ▸ monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 t)
      (fun x hx ↦ (hg_deriv x (zero_lt_one.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hg_deriv x (zero_lt_one.trans_le (interior_subset hx).1)).hasDerivWithinAt)
      (fun x hx ↦ hg₁_one ▸ hg₁_mono zero_lt_one (zero_lt_one.trans_le (interior_subset hx).1)
        (interior_subset hx).1) ⟨le_rfl, h1t⟩ ⟨h1t, le_rfl⟩ h1t

private lemma ckk_scalar {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : v = 0 → u = 0) :
    3 * (u - v) ^ 2 ≤ (2 * u + 4 * v) * (u * Real.log (u / v) - u + v) := by
  rcases hv.eq_or_lt with rfl | hv_pos
  · simp [huv rfl]
  · rcases hu.eq_or_lt with rfl | hu_pos
    · simp only [zero_sub, even_two, Even.neg_pow, zero_div, Real.log_zero, mul_zero, zero_add]
      nlinarith
    · have hmul := mul_le_mul_of_nonneg_right (ckk_scalar_pos (div_pos hu_pos hv_pos)) (sq_nonneg v)
      have hlhs : 3 * (u / v - 1) ^ 2 * v ^ 2 = 3 * (u - v) ^ 2 := by field_simp [hv_pos.ne']
      have hrhs : (2 * (u / v) + 4) * (u / v * Real.log (u / v) - u / v + 1) * v ^ 2 =
          (2 * u + 4 * v) * (u * Real.log (u / v) - u + v) := by field_simp [hv_pos.ne']
      linarith

variable {ι : Type*} [Fintype ι]

/-- **Rescaled discrete Pinsker inequality.** For nonnegative weight vectors `p` and `q` of equal
total mass such that `p` vanishes wherever `q` does,
`(∑ i, |p i - q i|) ^ 2 ≤ 2 * (∑ i, p i) * discreteKLDiv p q`. -/
theorem sum_abs_sub_sq_le_two_mul_sum_mul_discreteKLDiv {p q : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hsum : ∑ i, p i = ∑ i, q i)
    (hsupp : ∀ i, q i = 0 → p i = 0) :
    (∑ i, |p i - q i|) ^ 2 ≤ 2 * (∑ i, p i) * discreteKLDiv p q := by
  let w : ι → ℝ := fun i ↦ 2 * p i + 4 * q i
  let d : ι → ℝ := fun i ↦ p i * Real.log (p i / q i) - p i + q i
  have hw0 : ∀ i, 0 ≤ w i := fun i ↦ by dsimp [w]; linarith [hp i, hq i]
  have hd0 : ∀ i, 0 ≤ d i := fun i ↦ by
    have h := sq_sqrt_sub_sqrt_le_kl_summand (hp i) (hq i) (hsupp i)
    dsimp [d]; linarith [sq_nonneg (√(p i) - √(q i))]
  have hterm : ∀ i, √3 * |p i - q i| ≤ √(w i) * √(d i) := fun i ↦
    le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) <| by
      rw [mul_pow, Real.sq_sqrt (by norm_num), sq_abs, mul_pow, Real.sq_sqrt (hw0 i),
        Real.sq_sqrt (hd0 i)]
      exact ckk_scalar (hp i) (hq i) (hsupp i)
  have hsum_le : √3 * ∑ i, |p i - q i| ≤ ∑ i, √(w i) * √(d i) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hterm i
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ √(w i)) (fun i ↦ √(d i))
  have hsq_sum : 3 * (∑ i, |p i - q i|) ^ 2 ≤ (∑ i, w i) * (∑ i, d i) := by
    have h1 := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) hsum_le 2
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at h1
    refine h1.trans (hcs.trans_eq ?_)
    congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (by solve_by_elim)
  have hw_sum : ∑ i, w i = 6 * ∑ i, p i := by
    simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, ← hsum]; ring
  have hd_sum : ∑ i, d i = discreteKLDiv p q := by
    simp only [d, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← discreteKLDiv_eq_sum, hsum]; ring
  rw [hw_sum, hd_sum] at hsq_sum; linarith

/-- Extended Pinsker bound: if `klDivWithTop p q ≤ ↑B` for nonnegative weight vectors `p` and `q`
of equal total mass, then `(∑ i, |p i - q i|) ^ 2 ≤ 2 * (∑ i, p i) * B`. -/
theorem sum_abs_sub_sq_le_of_klDivWithTop_le {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i) (hsum : ∑ i, p i = ∑ i, q i) {B : ℝ} (hB : klDivWithTop p q ≤ ↑B) :
    (∑ i, |p i - q i|) ^ 2 ≤ 2 * (∑ i, p i) * B := by
  have hne : klDivWithTop p q ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hB
  have hsupp := (klDivWithTop_ne_top_iff p q).1 hne
  rw [klDivWithTop_eq_coe hsupp, WithTop.coe_le_coe] at hB
  exact (sum_abs_sub_sq_le_two_mul_sum_mul_discreteKLDiv hp hq hsum hsupp).trans
    (mul_le_mul_of_nonneg_left hB (mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ ↦ hp i)))
end Pinsker

/-! ### Lower semicontinuity, strict convexity, and witness -/

section SemicontinuityAndConvexity

private noncomputable def klTermWithTop (u v : ℝ) : WithTop ℝ :=
  by classical exact if u ≠ 0 ∧ v = 0 then ⊤ else ↑(u * Real.log (u / v))

private lemma klDivWithTop_eq_sum_klTermWithTop {ι : Type*} [Fintype ι] (p q : ι → ℝ) :
    klDivWithTop p q = ∑ i, klTermWithTop (p i) (q i) := by
  classical
  by_cases h : ∃ i, p i ≠ 0 ∧ q i = 0
  · rw [klDivWithTop_def, ite_eq_left_iff.2 fun h' ↦ absurd h h']
    obtain ⟨i, hi⟩ := h
    exact (WithTop.sum_eq_top.2 ⟨i, Finset.mem_univ i, by simp [klTermWithTop, hi]⟩).symm
  · rw [klDivWithTop_def, ite_eq_right_iff.2 fun h' ↦ absurd h' h, discreteKLDiv_eq_sum,
      WithTop.coe_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      have hi : ¬ (p i ≠ 0 ∧ q i = 0) := fun hi' ↦ h ⟨i, hi'⟩
      simp [klTermWithTop, hi]

private lemma exists_add_eq_of_coe_lt_add {w₁ w₂ : WithTop ℝ} {r : ℝ}
    (hr : (r : WithTop ℝ) < w₁ + w₂) :
    ∃ a b : ℝ, a + b = r ∧ (a : WithTop ℝ) < w₁ ∧ (b : WithTop ℝ) < w₂ := by
  cases w₁ with
  | top =>
    cases w₂ with
    | top => exact ⟨r, 0, add_zero r, WithTop.coe_lt_top r, WithTop.coe_lt_top 0⟩
    | coe y => exact ⟨r - (y - 1), y - 1, sub_add_cancel r _, WithTop.coe_lt_top _,
        WithTop.coe_lt_coe.2 (sub_one_lt y)⟩
  | coe x =>
    cases w₂ with
    | top => exact ⟨x - 1, r - (x - 1), add_sub_cancel _ r,
        WithTop.coe_lt_coe.2 (sub_one_lt x), WithTop.coe_lt_top _⟩
    | coe y =>
      rw [← WithTop.coe_add, WithTop.coe_lt_coe] at hr
      refine ⟨x - (x + y - r) / 2, y - (x + y - r) / 2, by ring,
        WithTop.coe_lt_coe.2 (by linarith), WithTop.coe_lt_coe.2 (by linarith)⟩

private lemma coe_add_lt_add {z₁ z₂ : WithTop ℝ} {a b : ℝ}
    (ha : (a : WithTop ℝ) < z₁) (hb : (b : WithTop ℝ) < z₂) :
    (↑(a + b) : WithTop ℝ) < z₁ + z₂ := by
  cases z₁ with
  | top => simp
  | coe x =>
    cases z₂ with
    | top => simp
    | coe y =>
      rw [← WithTop.coe_add, WithTop.coe_lt_coe]
      exact add_lt_add (WithTop.coe_lt_coe.1 ha) (WithTop.coe_lt_coe.1 hb)

private lemma lowerSemicontinuousOn_finset_sum_withTop {α ι : Type*} [TopologicalSpace α]
    {s : Set α} (t : Finset ι) {f : ι → α → WithTop ℝ}
    (hf : ∀ i ∈ t, LowerSemicontinuousOn (f i) s) :
    LowerSemicontinuousOn (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using lowerSemicontinuousOn_const (s := s)
  | insert i t hit ih =>
    intro x hx y hy
    simp only [Finset.sum_insert hit] at hy ⊢
    lift y to ℝ using hy.ne_top
    obtain ⟨a, b, rfl, ha, hb⟩ := exists_add_eq_of_coe_lt_add hy
    filter_upwards [hf i (Finset.mem_insert_self i t) x hx a ha,
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) x hx b hb] with
      z hz1 hz2 using coe_add_lt_add hz1 hz2

private lemma lowerSemicontinuousOn_klTermWithTop :
    LowerSemicontinuousOn (fun z : ℝ × ℝ ↦ klTermWithTop z.1 z.2)
      {z | 0 ≤ z.1 ∧ 0 ≤ z.2} := by
  classical
  rintro ⟨u₀, v₀⟩ ⟨hu₀, hv₀⟩ y hy
  lift y to ℝ using hy.ne_top
  by_cases htop : u₀ ≠ 0 ∧ v₀ = 0
  · obtain ⟨hu₀_ne, rfl⟩ := htop
    have hu₀_pos : 0 < u₀ := hu₀.lt_of_ne' hu₀_ne
    set c : ℝ := u₀ / 2
    have hc : 0 < c := half_pos hu₀_pos
    set δ : ℝ := min c (c * Real.exp (-(|y| + 1) / c))
    have hδ : 0 < δ := lt_min hc (mul_pos hc (Real.exp_pos _))
    have hopen : IsOpen {z : ℝ × ℝ | c < z.1 ∧ z.2 < δ} :=
      (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_snd continuous_const)
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ⟨half_lt_self hu₀_pos, hδ⟩),
      self_mem_nhdsWithin] with ⟨u, v⟩ ⟨hcu, hvδ⟩ ⟨hu, hv⟩
    have hu_pos : 0 < u := hc.trans hcu
    by_cases hv0 : v = 0
    · simp [klTermWithTop, hu_pos.ne', hv0]
    · have hv_pos : 0 < v := hv.lt_of_ne' hv0
      have hne : ¬ (u ≠ 0 ∧ v = 0) := fun h ↦ hv0 h.2
      simp only [klTermWithTop, hne, ↓reduceIte, WithTop.coe_lt_coe]
      have hdiv_ge : c / δ ≤ u / v := (div_le_div_of_nonneg_left hc.le hv_pos hvδ.le).trans
        (div_le_div_of_nonneg_right hcu.le hv_pos.le)
      have hlog_nonneg : 0 ≤ Real.log (u / v) :=
        Real.log_nonneg (((one_le_div hδ).2 (min_le_left _ _)).trans hdiv_ge)
      have hlog_ge : (|y| + 1) / c ≤ Real.log (u / v) := by
        have hexp : Real.exp ((|y| + 1) / c) ≤ c / δ := by
          rw [le_div_iff₀ hδ]
          calc Real.exp ((|y| + 1) / c) * δ
              ≤ Real.exp ((|y| + 1) / c) * (c * Real.exp (-(|y| + 1) / c)) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.exp_pos _).le
            _ = c := by
              rw [mul_left_comm, ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero, mul_one]
        exact (Real.log_exp _).symm.trans_le
          ((Real.log_le_log (Real.exp_pos _) hexp).trans (Real.log_le_log (div_pos hc hδ) hdiv_ge))
      calc y < |y| + 1 := by linarith [le_abs_self y]
        _ = c * ((|y| + 1) / c) := (mul_div_cancel₀ _ hc.ne').symm
        _ ≤ c * Real.log (u / v) := mul_le_mul_of_nonneg_left hlog_ge hc.le
        _ ≤ u * Real.log (u / v) := mul_le_mul_of_nonneg_right hcu.le hlog_nonneg
  · simp only [klTermWithTop, htop, ↓reduceIte, WithTop.coe_lt_coe] at hy
    rcases hv₀.eq_or_lt with rfl | hv₀_pos
    · have hu₀_eq : u₀ = 0 := by_contra fun h ↦ htop ⟨h, rfl⟩
      subst hu₀_eq; simp only [zero_mul] at hy
      have hopen : IsOpen {z : ℝ × ℝ | y < z.1 - z.2} :=
        isOpen_lt continuous_const (continuous_fst.sub continuous_snd)
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by simpa using hy)),
        self_mem_nhdsWithin] with ⟨u, v⟩ huv ⟨hu, hv⟩
      by_cases htop' : u ≠ 0 ∧ v = 0
      · simp [klTermWithTop, htop']
      · simp only [klTermWithTop, htop', ↓reduceIte, WithTop.coe_lt_coe]
        have hsupp : v = 0 → u = 0 := fun hv0 ↦ by_contra fun hu0 ↦ htop' ⟨hu0, hv0⟩
        linarith [sq_sqrt_sub_sqrt_le_kl_summand hu hv hsupp, sq_nonneg (√u - √v)]
    · have hcont : ContinuousAt (fun z : ℝ × ℝ ↦ z.1 * Real.log z.1 - z.1 * Real.log z.2)
          (u₀, v₀) :=
        (Real.continuous_mul_log.comp continuous_fst).continuousAt.sub
          (continuous_fst.continuousAt.mul
            ((Real.continuousAt_log hv₀_pos.ne').comp continuous_snd.continuousAt))
      have heq₀ : u₀ * Real.log u₀ - u₀ * Real.log v₀ = u₀ * Real.log (u₀ / v₀) := by
        by_cases hu0 : u₀ = 0 <;> simp [hu0, Real.log_div, hv₀_pos.ne', mul_sub]
      rw [← heq₀] at hy
      filter_upwards [nhdsWithin_le_nhds ((hcont.eventually (isOpen_Ioi.mem_nhds hy)).and
        ((isOpen_lt continuous_const continuous_snd).mem_nhds hv₀_pos))] with
        ⟨u, v⟩ ⟨hgt, hv_pos⟩
      simp only [klTermWithTop, show ¬ (u ≠ 0 ∧ v = 0) from fun h ↦ hv_pos.ne' h.2, ↓reduceIte,
        WithTop.coe_lt_coe]
      have heq : u * Real.log u - u * Real.log v = u * Real.log (u / v) := by
        by_cases hu0 : u = 0 <;> simp [hu0, Real.log_div, hv_pos.ne', mul_sub]
      exact heq ▸ hgt

variable {ι : Type*} [Fintype ι]

/-- Joint lower semicontinuity of `klDivWithTop` on the nonnegative orthant
`{(p, q) | (∀ i, 0 ≤ p i) ∧ ∀ i, 0 ≤ q i}`. -/
theorem lowerSemicontinuousOn_klDivWithTop :
    LowerSemicontinuousOn (fun x : (ι → ℝ) × (ι → ℝ) ↦ klDivWithTop x.1 x.2)
      {x | (∀ i, 0 ≤ x.1 i) ∧ ∀ i, 0 ≤ x.2 i} := by
  have hcongr : (fun x : (ι → ℝ) × (ι → ℝ) ↦ klDivWithTop x.1 x.2) =
      fun x ↦ ∑ i, klTermWithTop (x.1 i) (x.2 i) :=
    funext fun x ↦ klDivWithTop_eq_sum_klTermWithTop x.1 x.2
  rw [hcongr]
  exact lowerSemicontinuousOn_finset_sum_withTop Finset.univ fun i _ ↦
    lowerSemicontinuousOn_klTermWithTop.comp
      (by fun_prop : Continuous fun x : (ι → ℝ) × (ι → ℝ) ↦ (x.1 i, x.2 i)).continuousOn
      fun _ hx ↦ ⟨hx.1 i, hx.2 i⟩

/-- Strict convexity of `p ↦ discreteKLDiv p q` on the nonnegative support cone
`{p | (∀ i, 0 ≤ p i) ∧ ∀ i, q i = 0 → p i = 0}`. -/
theorem strictConvexOn_discreteKLDiv_left (q : ι → ℝ) :
    StrictConvexOn ℝ {p : ι → ℝ | (∀ i, 0 ≤ p i) ∧ ∀ i, q i = 0 → p i = 0}
      (fun p ↦ discreteKLDiv p q) := by
  refine ⟨fun p₁ ⟨hp₁0, hp₁q⟩ p₂ ⟨hp₂0, hp₂q⟩ a b ha hb _ ↦ ⟨fun i ↦ add_nonneg
    (mul_nonneg ha (hp₁0 i)) (mul_nonneg hb (hp₂0 i)),
    fun i hqi ↦ by simp [hp₁q i hqi, hp₂q i hqi]⟩,
    fun p₁ ⟨hp₁0, hp₁q⟩ p₂ ⟨hp₂0, hp₂q⟩ hp12 a b ha hb hab ↦ ?_⟩
  have hcomb_supp : ∀ i, q i = 0 → (a • p₁ + b • p₂) i = 0 := fun i hqi ↦ by
    simp [hp₁q i hqi, hp₂q i hqi]
  dsimp only
  rw [discreteKLDiv_eq_sum_sub hcomb_supp, discreteKLDiv_eq_sum_sub hp₁q,
    discreteKLDiv_eq_sum_sub hp₂q, smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hp12
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have hconv := Real.convexOn_mul_log.2 (Set.mem_Ici.2 (hp₁0 i))
      (Set.mem_Ici.2 (hp₂0 i)) ha.le hb.le hab
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hconv ⊢; linarith
  · have hsconv := Real.strictConvexOn_mul_log.2 (Set.mem_Ici.2 (hp₁0 i₀))
      (Set.mem_Ici.2 (hp₂0 i₀)) hi₀ ha hb hab
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsconv ⊢; linarith

/-- Nontrivial witness on `Fin 2` separating positive finite `klDivWithTop` from `⊤`. -/
theorem exists_nontrivial_klDivWithTop_pos_and_eq_top :
    ∃ (α : Type) (_ : Fintype α) (_ : Nontrivial α) (p q r : α → ℝ),
      (∀ i, 0 ≤ p i) ∧ (∀ i, 0 ≤ q i) ∧ (∀ i, 0 ≤ r i) ∧
        0 < klDivWithTop p q ∧ klDivWithTop p q ≠ ⊤ ∧ klDivWithTop p r = ⊤ := by
  refine ⟨Fin 2, inferInstance, inferInstance, fun i ↦ if i = 0 then 1 else 0,
    fun _ ↦ 1 / 2, fun i ↦ if i = 0 then 0 else 1, fun i ↦ by dsimp; split_ifs <;> norm_num,
    fun _ ↦ by norm_num, fun i ↦ by dsimp; split_ifs <;> norm_num, ?_, ?_, ?_⟩
  · rw [klDivWithTop_eq_coe (by intro _ h; norm_num at h), WithTop.coe_pos,
      discreteKLDiv_eq_sum, Fin.sum_univ_two]
    simp only [Fin.isValue, ↓reduceIte, one_div, div_inv_eq_mul, one_mul, Fin.one_eq_zero_iff]
    simpa using Real.log_pos (by norm_num : (1 : ℝ) < 2)
  · rw [klDivWithTop_ne_top_iff]; intro _ h; norm_num at h
  · rw [klDivWithTop_eq_top_iff]; exact ⟨0, by norm_num, by simp⟩
end SemicontinuityAndConvexity
end InformationTheory
