/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Discrepancy.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Bárány--Grinberg Vector Balancing and Fractional Hypercube Rounding

This module develops fractional hypercube rounding for linear combinations in finite-dimensional
real vector spaces and proves the Bárány--Grinberg Euclidean vector-balancing theorem in arbitrary
finite-dimensional real inner product spaces.

1. **Fractional hypercube rounding
   (`Discrepancy.exists_mem_Icc_sum_smul_eq_and_card_filter_lt_le_finrank`)**: given any finite
   family $v : s \to E$ in a finite-dimensional real vector space $E$ and initial weights
   $\alpha_0 : \iota \to \mathbb{R}$ with $\alpha_0(i) \in [-1, 1]$ on $s$, iterative linear
   dependency elimination on the floating coordinate set $\{i \in s \mid |\alpha(i)| < 1\}$
   produces weights $\alpha$ with $\alpha(i) \in [-1, 1]$ on $s$, matching linear combination
   $\sum_{i \in s} \alpha(i) \cdot v_i = \sum_{i \in s} \alpha_0(i) \cdot v_i$, and at most
   $\dim_{\mathbb{R}} E$ strictly fractional coordinates.
2. **Bárány--Grinberg Euclidean vector balancing
   (`Discrepancy.exists_sign_sum_norm_sq_le_card_mul`,
   `Discrepancy.exists_sign_sum_norm_le_sqrt_min`, `Discrepancy.exists_sign_sum_norm_le`,
   `Discrepancy.exists_sign_sum_norm_le_euclideanSpace`)**: starting from $\alpha_0 = 0$ and
   inductively rounding the at most $\min(|s|, \dim_{\mathbb{R}} E)$ floating coordinates via
   two-point convex averaging of squared Euclidean norms yields a sign vector
   $\varepsilon \in \{-1, 1\}^\iota$ satisfying
   $\lVert \sum_{i \in s} \varepsilon_i v_i \rVert^2 \le \min(|s|, \dim_{\mathbb{R}} E)\,R^2$
   and $\lVert \sum_{i \in s} \varepsilon_i v_i \rVert \le \sqrt{\dim_{\mathbb{R}} E}\,R$
   whenever $\lVert v_i \rVert \le R$ for all $i \in s$.
3. **Sharpness and non-vacuity witnesses
   (`Discrepancy.norm_sum_smul_euclideanSpace_single_eq`,
   `Discrepancy.exists_orthonormal_sharpness_witness`,
   `Discrepancy.exists_three_vector_balancing_witness`,
   `Discrepancy.exists_unbounded_norm_counterexample`)**: exact $\sqrt{d}$ equality on the
   standard orthonormal basis of $\mathbb{R}^{[d]}$, an explicit three-vector witness in
   $\mathbb{R}^{[2]}$ achieving norm $1 \le \sqrt{2} < 3$, and a counterexample showing the
   norm bound $\lVert v_i \rVert \le R$ cannot be dropped.

## Main declarations

- `Discrepancy.exists_mem_Icc_sum_smul_eq_and_card_filter_lt_le_finrank`: fractional rounding
  preserving $\sum_{i \in s} \alpha_i v_i$ down to at most $\dim_{\mathbb{R}} E$ floating weights.
- `Discrepancy.exists_sign_sum_norm_sq_le_card_mul`: Bárány--Grinberg squared-norm balancing
  bound $\min(|s|, \dim_{\mathbb{R}} E)\,R^2$.
- `Discrepancy.exists_sign_sum_norm_le_sqrt_min`, `Discrepancy.exists_sign_sum_norm_le`:
  norm-form Bárány--Grinberg bounds in finite-dimensional real inner product spaces.
- `Discrepancy.exists_sign_sum_norm_le_euclideanSpace`: specialization to
  `EuclideanSpace ℝ (Fin d)`.
- `Discrepancy.norm_sum_smul_euclideanSpace_single_eq`,
  `Discrepancy.exists_orthonormal_sharpness_witness`,
  `Discrepancy.exists_three_vector_balancing_witness`,
  `Discrepancy.exists_unbounded_norm_counterexample`: sharpness, non-vacuity, and hypothesis
  necessity witnesses.

## References

* Imre Bárány, Jeck Lim, *Balancing games on unbounded sets*, arXiv:2512.03273 (2025) (source
  licensed under CC BY 4.0).
-/

public section

namespace Discrepancy

/-! ### Section 1: Fractional Hypercube Rounding via Linear Dependence -/

section FractionalRounding

private lemma exists_mem_Icc_sum_smul_eq_card_filter_lt
    {ι E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (s : Finset ι) (v : ι → E) (α₀ : ι → ℝ) (hα₀ : ∀ i ∈ s, α₀ i ∈ Set.Icc (-1 : ℝ) 1)
    [DecidablePred fun i ↦ |α₀ i| < 1]
    (hcard : Module.finrank ℝ E < (s.filter fun i ↦ |α₀ i| < 1).card) :
    ∃ α₁ : ι → ℝ, (∀ i ∈ s, α₁ i ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∑ i ∈ s, α₁ i • v i = ∑ i ∈ s, α₀ i • v i ∧
      ∀ [DecidablePred fun i ↦ |α₁ i| < 1],
        (s.filter fun i ↦ |α₁ i| < 1).card < (s.filter fun i ↦ |α₀ i| < 1).card := by
  classical
  let F : Finset ι := s.filter fun i ↦ |α₀ i| < 1
  have hF_sub : F ⊆ s := Finset.filter_subset _ s
  have hcardF : Module.finrank ℝ E < F.card := by convert hcard
  have hnot_li : ¬ LinearIndependent ℝ (fun i : F ↦ v i.val) := by
    intro hli
    have hle : Fintype.card F ≤ Module.finrank ℝ E := hli.fintype_card_le_finrank
    rw [Fintype.card_coe] at hle
    exact (not_lt.mpr hle) hcardF
  obtain ⟨g, hg_sum, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hnot_li
  let c : ι → ℝ := fun i ↦ if hi : i ∈ F then g ⟨i, hi⟩ else 0
  have hc_sum_F : ∑ i ∈ F, c i • v i = 0 := by
    rw [← Finset.sum_coe_sort F]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hg_sum
    simp [c, i.property]
  have hc_sum_s : ∑ i ∈ s, c i • v i = 0 := by
    rw [← Finset.sum_subset hF_sub]
    · exact hc_sum_F
    · intro i _ hiF
      simp [c, hiF]
  let S : Finset ι := F.filter fun i ↦ c i ≠ 0
  have hS_ne : S.Nonempty :=
      ⟨i₀.val, Finset.mem_filter.mpr ⟨i₀.property, by simp [c, i₀.property, hi₀]⟩⟩
  let step : ι → ℝ := fun i ↦ if 0 < c i then (1 - α₀ i) / c i else (-1 - α₀ i) / c i
  have hstep_pos : ∀ i ∈ S, 0 < step i := by
    intro i hiS
    obtain ⟨hiF, hci⟩ := Finset.mem_filter.mp hiS
    have hi_abs : |α₀ i| < 1 := (Finset.mem_filter.mp hiF).2
    obtain ⟨hi_lo, hi_hi⟩ := abs_lt.mp hi_abs
    dsimp only [step]
    split_ifs with hcpos
    · exact div_pos (by linarith) hcpos
    · have hcneg : c i < 0 := lt_of_le_of_ne (not_lt.mp hcpos) hci
      exact div_pos_of_neg_of_neg (by linarith) hcneg
  let t : ℝ := S.inf' hS_ne step
  have ht_pos : 0 < t := (Finset.lt_inf'_iff hS_ne).mpr hstep_pos
  let α₁ : ι → ℝ := fun i ↦ α₀ i + t * c i
  have hα₁_mem : ∀ i ∈ s, α₁ i ∈ Set.Icc (-1 : ℝ) 1 := by
    intro i his
    by_cases hiS : i ∈ S
    · have hiF : i ∈ F := (Finset.mem_filter.mp hiS).1
      have hci : c i ≠ 0 := (Finset.mem_filter.mp hiS).2
      have hi_abs : |α₀ i| < 1 := (Finset.mem_filter.mp hiF).2
      obtain ⟨hi_lo, hi_hi⟩ := abs_lt.mp hi_abs
      have ht_le : t ≤ step i := Finset.inf'_le step hiS
      dsimp only [step] at ht_le
      dsimp only [α₁]
      split_ifs at ht_le with hcpos
      · have hmul_le : t * c i ≤ 1 - α₀ i := (le_div_iff₀ hcpos).mp ht_le
        have hmul_nonneg : 0 ≤ t * c i := mul_nonneg ht_pos.le hcpos.le
        exact ⟨by linarith, by linarith⟩
      · have hcneg : c i < 0 := lt_of_le_of_ne (not_lt.mp hcpos) hci
        have ht_le' : t ≤ (-1 - α₀ i) / c i := ht_le
        have hmul_ge : -1 - α₀ i ≤ t * c i := by
          have hmul := mul_le_mul_of_nonpos_right ht_le' hcneg.le
          rwa [div_mul_cancel₀ _ hci] at hmul
        have hmul_nonpos : t * c i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hcneg.le
        exact ⟨by linarith, by linarith⟩
    · have hci : c i = 0 := by
        by_cases hiF : i ∈ F
        · exact not_not.mp fun hne ↦ hiS (Finset.mem_filter.mpr ⟨hiF, hne⟩)
        · simp [c, hiF]
      simpa [α₁, hci] using hα₀ i his
  have hα₁_sum : ∑ i ∈ s, α₁ i • v i = ∑ i ∈ s, α₀ i • v i := by
    calc
      ∑ i ∈ s, α₁ i • v i = ∑ i ∈ s, (α₀ i • v i + t • (c i • v i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [α₁]
        rw [add_smul, mul_smul]
      _ = (∑ i ∈ s, α₀ i • v i) + t • ∑ i ∈ s, c i • v i := by
        rw [Finset.sum_add_distrib, Finset.smul_sum]
      _ = ∑ i ∈ s, α₀ i • v i := by rw [hc_sum_s, smul_zero, add_zero]
  obtain ⟨iStar, hiStarS, hiStar_eq⟩ := Finset.exists_mem_eq_inf' hS_ne step
  have hiStarF : iStar ∈ F := (Finset.mem_filter.mp hiStarS).1
  have hiStar_c : c iStar ≠ 0 := (Finset.mem_filter.mp hiStarS).2
  have hiStar_abs : |α₁ iStar| = 1 := by
    have ht_eq : t = step iStar := hiStar_eq
    dsimp only [α₁]
    rw [ht_eq]
    dsimp only [step]
    split_ifs <;> rw [div_mul_cancel₀ _ hiStar_c] <;> simp
  refine ⟨α₁, hα₁_mem, hα₁_sum, fun [DecidablePred fun i ↦ |α₁ i| < 1] ↦ ?_⟩
  have hsub : s.filter (fun i ↦ |α₁ i| < 1) ⊂ F := by
    refine Finset.ssubset_iff_of_subset (fun i hi ↦ ?_) |>.mpr ⟨iStar, hiStarF, ?_⟩
    · obtain ⟨his, hi1⟩ := Finset.mem_filter.mp hi
      by_contra hiF
      have hci : c i = 0 := by simp [c, hiF]
      have heq : α₁ i = α₀ i := by simp [α₁, hci]
      rw [heq] at hi1
      exact hiF (Finset.mem_filter.mpr ⟨his, hi1⟩)
    · rw [Finset.mem_filter, not_and]
      intro _
      rw [hiStar_abs]
      exact lt_irrefl 1
  have hcard_lt : (s.filter fun i ↦ |α₁ i| < 1).card < F.card := Finset.card_lt_card hsub
  convert hcard_lt

/-- **Fractional Hypercube Rounding**: given a finite family $v : s \to E$ in a finite-dimensional
real vector space $E$ and initial weights $\alpha_0 : \iota \to \mathbb{R}$ with
$\alpha_0(i) \in [-1, 1]$ on $s$, there exist weights $\alpha : \iota \to \mathbb{R}$ with
$\alpha(i) \in [-1, 1]$ on $s$ such that
$\sum_{i \in s} \alpha(i) \cdot v_i = \sum_{i \in s} \alpha_0(i) \cdot v_i$ and at most
$\dim_{\mathbb{R}} E$ indices $i \in s$ satisfy $|\alpha(i)| < 1$. -/
theorem exists_mem_Icc_sum_smul_eq_and_card_filter_lt_le_finrank
    {ι E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (s : Finset ι) (v : ι → E) (α₀ : ι → ℝ) (hα₀ : ∀ i ∈ s, α₀ i ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ α : ι → ℝ, (∀ i ∈ s, α i ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∑ i ∈ s, α i • v i = ∑ i ∈ s, α₀ i • v i ∧
      ∀ [DecidablePred fun i ↦ |α i| < 1],
        (s.filter fun i ↦ |α i| < 1).card ≤ Module.finrank ℝ E := by
  classical
  have hmain : ∀ k : ℕ, ∀ α : ι → ℝ,
      (∀ i ∈ s, α i ∈ Set.Icc (-1 : ℝ) 1) →
      (s.filter fun i ↦ |α i| < 1).card = k →
      ∃ α' : ι → ℝ, (∀ i ∈ s, α' i ∈ Set.Icc (-1 : ℝ) 1) ∧
        ∑ i ∈ s, α' i • v i = ∑ i ∈ s, α i • v i ∧
        ∀ [DecidablePred fun i ↦ |α' i| < 1],
          (s.filter fun i ↦ |α' i| < 1).card ≤ Module.finrank ℝ E := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro α hα hcard
      by_cases hle : (s.filter fun i ↦ |α i| < 1).card ≤ Module.finrank ℝ E
      · refine ⟨α, hα, rfl, fun [DecidablePred fun i ↦ |α i| < 1] ↦ ?_⟩
        convert hle
      · obtain ⟨α₁, hα₁_mem, hα₁_sum, hα₁_lt⟩ :=
          exists_mem_Icc_sum_smul_eq_card_filter_lt s v α hα (lt_of_not_ge hle)
        have hk₁ : (s.filter fun i ↦ |α₁ i| < 1).card < k := hcard ▸ hα₁_lt
        obtain ⟨α', hα'_mem, hα'_sum, hα'_le⟩ :=
          ih (s.filter fun i ↦ |α₁ i| < 1).card hk₁ α₁ hα₁_mem rfl
        exact ⟨α', hα'_mem, hα'_sum.trans hα₁_sum, hα'_le⟩
  exact hmain (s.filter fun i ↦ |α₀ i| < 1).card α₀ hα₀ rfl

end FractionalRounding

/-! ### Section 2: Bárány--Grinberg Euclidean Vector Balancing -/

section BaranyGrinberg

private lemma exists_sign_sum_sub_smul_norm_sq_le_card_mul
    {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : Finset ι) (v : ι → E) (α : ι → ℝ) {R : ℝ}
    (hα : ∀ i ∈ T, α i ∈ Set.Icc (-1 : ℝ) 1) (hv : ∀ i ∈ T, ‖v i‖ ≤ R) :
    ∃ ε : ι → ℝ, IsSignVector ε ∧
      ‖∑ i ∈ T, (ε i - α i) • v i‖ ^ 2 ≤ (T.card : ℝ) * R ^ 2 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun _ ↦ 1, isSignVector_const_one ι, ?_⟩
    simp
  | @insert a T' ha ih =>
    obtain ⟨ε', hε', hnorm'⟩ := ih
      (fun i hi ↦ hα i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hv i (Finset.mem_insert_of_mem hi))
    let S : E := ∑ i ∈ T', (ε' i - α i) • v i
    let x₁ : E := S + (1 - α a) • v a
    let x₂ : E := S + (-1 - α a) • v a
    let p₁ : ℝ := (1 + α a) / 2
    let p₂ : ℝ := (1 - α a) / 2
    have ha_mem := hα a (Finset.mem_insert_self a T')
    have hp₁_nonneg : 0 ≤ p₁ := by dsimp [p₁]; linarith [ha_mem.1]
    have hp₂_nonneg : 0 ≤ p₂ := by dsimp [p₂]; linarith [ha_mem.2]
    have hp_sum : p₁ + p₂ = 1 := by dsimp [p₁, p₂]; ring
    have hcomb : p₁ * ‖x₁‖ ^ 2 + p₂ * ‖x₂‖ ^ 2 =
        ‖S‖ ^ 2 + (1 - (α a) ^ 2) * ‖v a‖ ^ 2 := by
      have hx₁ : ‖x₁‖ ^ 2 =
          ‖S‖ ^ 2 + 2 * (1 - α a) * inner ℝ S (v a) + (1 - α a) ^ 2 * ‖v a‖ ^ 2 := by
        dsimp [x₁]
        rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      have hx₂ : ‖x₂‖ ^ 2 =
          ‖S‖ ^ 2 + 2 * (-1 - α a) * inner ℝ S (v a) + (-1 - α a) ^ 2 * ‖v a‖ ^ 2 := by
        dsimp [x₂]
        rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      rw [hx₁, hx₂]
      dsimp [p₁, p₂]
      ring
    have hva_sq : ‖v a‖ ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hv a (Finset.mem_insert_self a T')) 2
    have havg_le : p₁ * ‖x₁‖ ^ 2 + p₂ * ‖x₂‖ ^ 2 ≤ ((insert a T').card : ℝ) * R ^ 2 := by
      have hterm : (1 - (α a) ^ 2) * ‖v a‖ ^ 2 ≤ R ^ 2 := by
        calc
          (1 - (α a) ^ 2) * ‖v a‖ ^ 2 ≤ 1 * R ^ 2 :=
            mul_le_mul (sub_le_self 1 (sq_nonneg (α a))) hva_sq (sq_nonneg _) zero_le_one
          _ = R ^ 2 := one_mul _
      rw [hcomb, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact add_le_add hnorm' hterm
    by_cases hle : ‖x₁‖ ^ 2 ≤ ‖x₂‖ ^ 2
    · refine ⟨fun i ↦ if i = a then 1 else ε' i, fun i ↦ ?_, ?_⟩
      · dsimp only
        split_ifs
        · exact Or.inl rfl
        · exact hε' i
      · have hsum :
            (∑ i ∈ insert a T', ((if i = a then (1 : ℝ) else ε' i) - α i) • v i) = x₁ := by
          rw [Finset.sum_insert ha]
          simp only [↓reduceIte]
          have hT' : (∑ i ∈ T', ((if i = a then (1 : ℝ) else ε' i) - α i) • v i) = S :=
            Finset.sum_congr rfl fun i hi ↦ by
              have hne : i ≠ a := fun heq ↦ ha (heq ▸ hi)
              simp [hne]
          rw [hT', add_comm]
        rw [hsum]
        have hx₁_le : ‖x₁‖ ^ 2 ≤ p₁ * ‖x₁‖ ^ 2 + p₂ * ‖x₂‖ ^ 2 := by
          have h1 : ‖x₁‖ ^ 2 = p₁ * ‖x₁‖ ^ 2 + p₂ * ‖x₁‖ ^ 2 := by
            rw [← add_mul, hp_sum, one_mul]
          linarith [mul_le_mul_of_nonneg_left hle hp₂_nonneg]
        exact hx₁_le.trans havg_le
    · refine ⟨fun i ↦ if i = a then -1 else ε' i, fun i ↦ ?_, ?_⟩
      · dsimp only
        split_ifs
        · exact Or.inr rfl
        · exact hε' i
      · have hsum :
            (∑ i ∈ insert a T', ((if i = a then (-1 : ℝ) else ε' i) - α i) • v i) = x₂ := by
          rw [Finset.sum_insert ha]
          simp only [↓reduceIte]
          have hT' : (∑ i ∈ T', ((if i = a then (-1 : ℝ) else ε' i) - α i) • v i) = S :=
            Finset.sum_congr rfl fun i hi ↦ by
              have hne : i ≠ a := fun heq ↦ ha (heq ▸ hi)
              simp [hne]
          rw [hT', add_comm]
        rw [hsum]
        have hx₂_le : ‖x₂‖ ^ 2 ≤ p₁ * ‖x₁‖ ^ 2 + p₂ * ‖x₂‖ ^ 2 := by
          have h2 : ‖x₂‖ ^ 2 = p₁ * ‖x₂‖ ^ 2 + p₂ * ‖x₂‖ ^ 2 := by
            rw [← add_mul, hp_sum, one_mul]
          linarith [mul_le_mul_of_nonneg_left (not_le.mp hle).le hp₁_nonneg]
        exact hx₂_le.trans havg_le

/-- **Bárány--Grinberg Vector Balancing (Squared-Norm Form)**: for any finite family $v : s \to E$
in a finite-dimensional real inner product space $E$ with $\lVert v_i \rVert \le R$, there exists
a sign vector $\varepsilon : \iota \to \mathbb{R}$ (`Discrepancy.IsSignVector`) such that
$\bigl\lVert \sum_{i \in s} \varepsilon_i v_i \bigr\rVert^2 \le
\min(|s|, \dim_{\mathbb{R}} E)\,R^2$. -/
theorem exists_sign_sum_norm_sq_le_card_mul
    {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (s : Finset ι) (v : ι → E) {R : ℝ} (hv : ∀ i ∈ s, ‖v i‖ ≤ R) :
    ∃ ε : ι → ℝ, IsSignVector ε ∧
      ‖∑ i ∈ s, ε i • v i‖ ^ 2 ≤ ((min s.card (Module.finrank ℝ E) : ℕ) : ℝ) * R ^ 2 := by
  classical
  obtain ⟨α, hα_mem, hα_sum, hα_card⟩ :=
    exists_mem_Icc_sum_smul_eq_and_card_filter_lt_le_finrank s v 0 fun _ _ ↦ by norm_num
  have hα_zero : ∑ i ∈ s, α i • v i = 0 := by simpa using hα_sum
  let F : Finset ι := s.filter fun i ↦ |α i| < 1
  have hF_sub : F ⊆ s := Finset.filter_subset _ s
  have hF_le_dim : F.card ≤ Module.finrank ℝ E := hα_card
  have hF_le_s : F.card ≤ s.card := Finset.card_le_card hF_sub
  have hF_le_min : F.card ≤ min s.card (Module.finrank ℝ E) := le_min hF_le_s hF_le_dim
  obtain ⟨εF, hεF, hnormF⟩ := exists_sign_sum_sub_smul_norm_sq_le_card_mul F v α
    (fun i hi ↦ hα_mem i (Finset.mem_filter.mp hi).1)
    (fun i hi ↦ hv i (Finset.mem_filter.mp hi).1)
  let ε : ι → ℝ := fun i ↦ if i ∈ F then εF i else if i ∈ s then α i else 1
  have hε_sign : IsSignVector ε := by
    intro i
    dsimp only [ε]
    split_ifs with hiF his
    · exact hεF i
    · have hi_abs_ge : 1 ≤ |α i| := by
        by_contra hlt
        exact hiF (Finset.mem_filter.mpr ⟨his, not_le.mp hlt⟩)
      have hi_abs_le : |α i| ≤ 1 := abs_le.mpr (hα_mem i his)
      exact (abs_eq zero_le_one).mp (le_antisymm hi_abs_le hi_abs_ge)
    · exact Or.inl rfl
  have hsum_eq : (∑ i ∈ s, ε i • v i) = ∑ i ∈ F, (εF i - α i) • v i := by
    have hsplit : ∑ i ∈ s, ε i • v i = (∑ i ∈ s, (ε i - α i) • v i) + ∑ i ∈ s, α i • v i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← add_smul, sub_add_cancel]
    rw [hsplit, hα_zero, add_zero, ← Finset.sum_subset hF_sub]
    · refine Finset.sum_congr rfl fun i hiF ↦ ?_
      simp [ε, hiF]
    · intro i his hiF
      simp [ε, his, hiF]
  refine ⟨ε, hε_sign, ?_⟩
  rw [hsum_eq]
  have hmin_cast : (F.card : ℝ) ≤ ((min s.card (Module.finrank ℝ E) : ℕ) : ℝ) :=
    Nat.cast_le.mpr hF_le_min
  exact hnormF.trans (mul_le_mul_of_nonneg_right hmin_cast (sq_nonneg R))

/-- **Bárány--Grinberg Vector Balancing (Minimum-Dimension Norm Form)**: for any finite family
$v : s \to E$ in a finite-dimensional real inner product space $E$ with $\lVert v_i \rVert \le R$
($R \ge 0$), there exists a sign vector $\varepsilon : \iota \to \mathbb{R}$ such that
$\bigl\lVert \sum_{i \in s} \varepsilon_i v_i \bigr\rVert \le
\sqrt{\min(|s|, \dim_{\mathbb{R}} E)}\,R$. -/
theorem exists_sign_sum_norm_le_sqrt_min
    {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (s : Finset ι) (v : ι → E) {R : ℝ} (hR : 0 ≤ R) (hv : ∀ i ∈ s, ‖v i‖ ≤ R) :
    ∃ ε : ι → ℝ, IsSignVector ε ∧
      ‖∑ i ∈ s, ε i • v i‖ ≤ √((min s.card (Module.finrank ℝ E) : ℕ) : ℝ) * R := by
  obtain ⟨ε, hε, hsq⟩ := exists_sign_sum_norm_sq_le_card_mul s v hv
  refine ⟨ε, hε, ?_⟩
  have hsq' : ‖∑ i ∈ s, ε i • v i‖ ^ 2 ≤
      (√((min s.card (Module.finrank ℝ E) : ℕ) : ℝ) * R) ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact le_of_sq_le_sq hsq' (mul_nonneg (Real.sqrt_nonneg _) hR)

/-- **Bárány--Grinberg Vector Balancing Theorem**: for any finite family $v : s \to E$ in a
finite-dimensional real inner product space $E$ with $\lVert v_i \rVert \le R$ ($R \ge 0$), there
exists a sign vector $\varepsilon : \iota \to \mathbb{R}$ (`Discrepancy.IsSignVector`) such that
$\bigl\lVert \sum_{i \in s} \varepsilon_i v_i \bigr\rVert \le \sqrt{\dim_{\mathbb{R}} E}\,R$. -/
theorem exists_sign_sum_norm_le
    {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (s : Finset ι) (v : ι → E) {R : ℝ} (hR : 0 ≤ R) (hv : ∀ i ∈ s, ‖v i‖ ≤ R) :
    ∃ ε : ι → ℝ, IsSignVector ε ∧ ‖∑ i ∈ s, ε i • v i‖ ≤ √(Module.finrank ℝ E : ℝ) * R := by
  obtain ⟨ε, hε, hnorm⟩ := exists_sign_sum_norm_le_sqrt_min s v hR hv
  refine ⟨ε, hε, hnorm.trans ?_⟩
  have hmin : ((min s.card (Module.finrank ℝ E) : ℕ) : ℝ) ≤ (Module.finrank ℝ E : ℝ) :=
    Nat.cast_le.mpr (min_le_right _ _)
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hmin) hR

/-- **Bárány--Grinberg Vector Balancing on `EuclideanSpace ℝ (Fin d)`**: for any finite family
$v : s \to \mathbb{R}^{[d]}$ in `EuclideanSpace ℝ (Fin d)` with $\lVert v_i \rVert \le R$
($R \ge 0$), there exists a sign vector $\varepsilon : \iota \to \mathbb{R}$ satisfying both
$\bigl\lVert \sum_{i \in s} \varepsilon_i v_i \bigr\rVert \le \sqrt{d}\,R$ and
$\bigl\lVert \sum_{i \in s} \varepsilon_i v_i \bigr\rVert^2 \le d\,R^2$. -/
theorem exists_sign_sum_norm_le_euclideanSpace
    {ι : Type*} {d : ℕ} (s : Finset ι) (v : ι → EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : 0 ≤ R) (hv : ∀ i ∈ s, ‖v i‖ ≤ R) :
    ∃ ε : ι → ℝ, IsSignVector ε ∧
      ‖∑ i ∈ s, ε i • v i‖ ≤ √(d : ℝ) * R ∧
      ‖∑ i ∈ s, ε i • v i‖ ^ 2 ≤ (d : ℝ) * R ^ 2 := by
  obtain ⟨ε, hε, hsq⟩ := exists_sign_sum_norm_sq_le_card_mul s v hv
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hmin :
      ((min s.card (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) : ℕ) : ℝ) ≤ (d : ℝ) := by
    rw [hfin]
    exact Nat.cast_le.mpr (min_le_right _ _)
  have hsq_d : ‖∑ i ∈ s, ε i • v i‖ ^ 2 ≤ (d : ℝ) * R ^ 2 :=
    hsq.trans (mul_le_mul_of_nonneg_right hmin (sq_nonneg R))
  have hnorm_d : ‖∑ i ∈ s, ε i • v i‖ ≤ √(d : ℝ) * R := by
    have hsq' : ‖∑ i ∈ s, ε i • v i‖ ^ 2 ≤ (√(d : ℝ) * R) ^ 2 := by
      rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d)]
    exact le_of_sq_le_sq hsq' (mul_nonneg (Real.sqrt_nonneg _) hR)
  exact ⟨ε, hε, hnorm_d, hsq_d⟩

end BaranyGrinberg

/-! ### Section 3: Non-Vacuity, Sharpness, and Hypothesis Necessity Witnesses -/

section Witnesses

/-- Every sign vector $\varepsilon \in \{-1, 1\}^d$ applied to the standard orthonormal basis
$(e_i)_{i \in \mathrm{Fin}\,d}$ of `EuclideanSpace ℝ (Fin d)` has Euclidean norm exactly
$\sqrt{d}$. -/
theorem norm_sum_smul_euclideanSpace_single_eq (d : ℕ) {ε : Fin d → ℝ} (hε : IsSignVector ε) :
    ‖∑ i : Fin d, ε i • EuclideanSpace.single i (1 : ℝ)‖ = √(d : ℝ) := by
  have hsq : ‖∑ i : Fin d, ε i • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = (d : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hcoord : ∀ j : Fin d,
        (∑ i : Fin d, ε i • EuclideanSpace.single i (1 : ℝ)) j = ε j := fun j ↦ by
      rw [show (∑ i : Fin d, ε i • EuclideanSpace.single i (1 : ℝ)) j =
          ∑ i : Fin d, (ε i • EuclideanSpace.single i (1 : ℝ)) j from
        map_sum (EuclideanSpace.projₗ j : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) _ _]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        rw [PiLp.smul_apply, PiLp.single_eq_of_ne 2 (Ne.symm hij), smul_zero]
      · intro hj'
        exact False.elim (hj' (Finset.mem_univ j))
    calc
      ∑ j : Fin d, ((∑ i : Fin d, ε i • EuclideanSpace.single i (1 : ℝ)) j) ^ 2
        = ∑ j : Fin d, (ε j) ^ 2 := Finset.sum_congr rfl fun j _ ↦ by rw [hcoord j]
      _ = ∑ _j : Fin d, (1 : ℝ) := Finset.sum_congr rfl fun j _ ↦ hε.sq_eq_one j
      _ = (d : ℝ) := by simp
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- Sharpness witness for the Bárány--Grinberg bound: for every $d \ge 1$, the standard
orthonormal basis of `EuclideanSpace ℝ (Fin d)` is a nonzero family of unit vectors such that every
sign vector achieves equality $\bigl\lVert \sum_{i} \varepsilon_i v_i \bigr\rVert = \sqrt{d}$. -/
theorem exists_orthonormal_sharpness_witness {d : ℕ} (hd : 1 ≤ d) :
    ∃ v : Fin d → EuclideanSpace ℝ (Fin d), v ≠ 0 ∧ (∀ i, ‖v i‖ = 1) ∧
      ∀ ε : Fin d → ℝ, IsSignVector ε → ‖∑ i : Fin d, ε i • v i‖ = √(d : ℝ) := by
  let v : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  refine ⟨v, fun h ↦ ?_, fun i ↦ by simp [v], fun ε hε ↦
    norm_sum_smul_euclideanSpace_single_eq d hε⟩
  have h0 : v ⟨0, hd⟩ ⟨0, hd⟩ = 0 := by
    have hv0 := congr_fun h ⟨0, hd⟩
    exact congr_arg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hd⟩) hv0
  simp [v] at h0

/-- Explicit three-vector balancing witness in `EuclideanSpace ℝ (Fin 2)` with $R = 1$: taking
$v_0 = e_0$, $v_1 = e_1$, and $v_2 = e_0$ admits signs $\varepsilon = (1, 1, -1)$ giving
$\lVert \sum_{i < 3} \varepsilon_i v_i \rVert = 1 \le \sqrt{2} < 3$. -/
theorem exists_three_vector_balancing_witness :
    ∃ (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) (ε : Fin 3 → ℝ),
      v 0 = EuclideanSpace.single 0 1 ∧
      v 1 = EuclideanSpace.single 1 1 ∧
      v 2 = EuclideanSpace.single 0 1 ∧
      (∀ i, ‖v i‖ ≤ 1) ∧
      IsSignVector ε ∧
      ‖∑ i : Fin 3, ε i • v i‖ = 1 ∧
      (1 : ℝ) ≤ √2 ∧ √2 < 3 := by
  let v : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ if i = 1 then EuclideanSpace.single 1 1 else EuclideanSpace.single 0 1
  let ε : Fin 3 → ℝ := fun i ↦ if i = 2 then -1 else 1
  refine ⟨v, ε, rfl, rfl, rfl, fun i ↦ ?_, fun i ↦ ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> simp [v]
  · fin_cases i <;> simp [ε]
  · have hsum : (∑ i : Fin 3, ε i • v i) = EuclideanSpace.single 1 (1 : ℝ) := by
      rw [Fin.sum_univ_three]
      simp [v, ε]
    rw [hsum]
    simp
  · rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- Hypothesis-necessity counterexample: for any $d \ge 1$ and $R \ge 0$, dropping the norm bound
$\lVert v_i \rVert \le R$ invalidates the Bárány--Grinberg bound $\sqrt{d}\,R$, already for a
single vector in `EuclideanSpace ℝ (Fin d)`. -/
theorem exists_unbounded_norm_counterexample {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 ≤ R) :
    ∃ v : Fin 1 → EuclideanSpace ℝ (Fin d), (∃ i, R < ‖v i‖) ∧
      ∀ ε : Fin 1 → ℝ, IsSignVector ε → √(d : ℝ) * R < ‖∑ i : Fin 1, ε i • v i‖ := by
  let c : ℝ := √(d : ℝ) * R + 1
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  let v : Fin 1 → EuclideanSpace ℝ (Fin d) := fun _ ↦ c • e₀
  have hc_pos : 0 < c := by positivity
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hv_norm : ‖v 0‖ = c := by
    simp [v, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, he₀_norm]
  refine ⟨v, ⟨0, ?_⟩, fun ε hε ↦ ?_⟩
  · rw [hv_norm]
    have hd_ge : (1 : ℝ) ≤ √(d : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
    have hR_le : R ≤ √(d : ℝ) * R := le_mul_of_one_le_left hR hd_ge
    linarith
  · rw [Fin.sum_univ_one, norm_smul, Real.norm_eq_abs, hε.abs_eq_one 0, one_mul, hv_norm]
    linarith

end Witnesses

end Discrepancy
