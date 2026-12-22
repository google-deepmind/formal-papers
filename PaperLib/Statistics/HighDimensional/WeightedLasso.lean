/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Sparse.TikhonovLasso
public import PaperLib.Statistics.HighDimensional.RestrictedIsometry

/-!
# Additive Restricted Eigenvalue Conditions and Weighted Lasso Oracle Bounds

Deterministic oracle guarantees for unnormalized weighted and unweighted Lasso estimators under
an additive restricted eigenvalue condition (`Matrix.HasAdditiveRestrictedEigenvalue`), together
with a deterministic bridge from the Restricted Isometry Property (`Matrix.IsRestrictedIsometry`):

1. **Additive restricted eigenvalue condition and RIP bridge**:
   `Matrix.HasAdditiveRestrictedEigenvalue`, monotonicity in both parameters, orthonormal-column
   and zero-matrix witnesses, a bridge to `Matrix.HasRestrictedEigenvalue` on compatibility cones,
   and `Matrix.IsRestrictedIsometry.hasAdditiveRestrictedEigenvalue` (plus the $1/4$-curvature
   specialization at $\delta_s \le 3/4$) via decreasing block partitions.
2. **Weighted Lasso basic inequality and oracle error bounds**:
   `Optimization.IsDualGradientBound`, `Optimization.weightedRho`,
   `Optimization.unnormalizedWeightedLassoObj`, `Optimization.IsUnnormalizedWeightedLassoMin`,
   equivalence with `Optimization.IsWeightedLassoMin`, unconditional existence under positive
   weights, and deterministic $\ell_2$ estimation bounds for weighted and uniform Lasso minimizers
   with explicit constant `c = 1`.
3. **Non-vacuity and sharpness witnesses**: concrete `Fin 3` positive witness using an actual
   weighted Lasso minimizer and negative witness showing that the support condition on $x^*$
   cannot be omitted.

## Main declarations

* `Matrix.HasAdditiveRestrictedEigenvalue`,
  `Matrix.hasAdditiveRestrictedEigenvalue_iff`,
  `Matrix.HasAdditiveRestrictedEigenvalue.mono`,
  `Matrix.IsOrthonormalCols.hasAdditiveRestrictedEigenvalue`,
  `Matrix.HasAdditiveRestrictedEigenvalue.hasRestrictedEigenvalue`,
  `Matrix.IsRestrictedIsometry.hasAdditiveRestrictedEigenvalue`,
  `Matrix.IsRestrictedIsometry.hasAdditiveRestrictedEigenvalue_quarter`.
* `Optimization.IsDualGradientBound`, `Optimization.isDualGradientBound_iff`,
  `Optimization.weightedRho`, `Optimization.weightedRho_pos`,
  `Optimization.unnormalizedWeightedLassoObj`, `Optimization.IsUnnormalizedWeightedLassoMin`,
  `Optimization.isUnnormalizedWeightedLassoMin_iff_isWeightedLassoMin`,
  `Optimization.exists_isUnnormalizedWeightedLassoMin`.
* `Optimization.unnormalizedWeightedLasso_vecL2Norm_sub_le`,
  `Optimization.unnormalizedWeightedLasso_vecL2Norm_sub_le_min`,
  `Optimization.unnormalizedLasso_vecL2Norm_sub_le`,
  `Optimization.exists_unnormalizedWeightedLasso_oracle_witness_and_not`.

## References

* Richeek Das, Aaron Jerry Ninan, Adithya Bhaskar, Ajit Rajwade, *Performance Bounds for LASSO
  under Multiplicative Noise: Applications to Pooled RT-PCR Testing*, arXiv:2305.17429 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Matrix

open PaperLib.Matrix

/-! ### 1. Additive Restricted Eigenvalue Condition and Deterministic RIP Bridge -/

section AdditiveREC

variable {m J : Type*} [Fintype m] [Fintype J]

/-- Additive restricted eigenvalue condition for `A : Matrix m J ℝ`:
$\kappa_2 \|x\|_2 - \kappa_1 \|x\|_1 \le \|A x\|_2$ for every $x \in \mathbb{R}^J$. -/
def HasAdditiveRestrictedEigenvalue (A : Matrix m J ℝ) (κ₁ κ₂ : ℝ) : Prop :=
  ∀ x : J → ℝ, κ₂ * vecL2Norm x - κ₁ * vecL1Norm x ≤ vecL2Norm (A *ᵥ x)

/-- Definitional unfolding of `Matrix.HasAdditiveRestrictedEigenvalue`. -/
lemma hasAdditiveRestrictedEigenvalue_def (A : Matrix m J ℝ) (κ₁ κ₂ : ℝ) :
    A.HasAdditiveRestrictedEigenvalue κ₁ κ₂ =
      (∀ x : J → ℝ, κ₂ * vecL2Norm x - κ₁ * vecL1Norm x ≤ vecL2Norm (A *ᵥ x)) := rfl

/-- Characterization of `Matrix.HasAdditiveRestrictedEigenvalue`. -/
@[simp, grind =]
lemma hasAdditiveRestrictedEigenvalue_iff {A : Matrix m J ℝ} {κ₁ κ₂ : ℝ} :
    A.HasAdditiveRestrictedEigenvalue κ₁ κ₂ ↔
      ∀ x : J → ℝ, κ₂ * vecL2Norm x - κ₁ * vecL1Norm x ≤ vecL2Norm (A *ᵥ x) := Iff.rfl

/-- Monotonicity of `Matrix.HasAdditiveRestrictedEigenvalue`: increasing $\kappa_1$ or decreasing
$\kappa_2$ preserves the condition. -/
theorem HasAdditiveRestrictedEigenvalue.mono {A : Matrix m J ℝ} {κ₁ κ₁' κ₂ κ₂' : ℝ}
    (hκ₁ : κ₁ ≤ κ₁') (hκ₂ : κ₂' ≤ κ₂) (hA : A.HasAdditiveRestrictedEigenvalue κ₁ κ₂) :
    A.HasAdditiveRestrictedEigenvalue κ₁' κ₂' := fun x ↦ by
  have h1 : κ₂' * vecL2Norm x ≤ κ₂ * vecL2Norm x :=
    mul_le_mul_of_nonneg_right hκ₂ (vecL2Norm_nonneg x)
  have h2 : κ₁ * vecL1Norm x ≤ κ₁' * vecL1Norm x :=
    mul_le_mul_of_nonneg_right hκ₁ (vecL1Norm_nonneg x)
  linarith [hA x]

/-- Even the zero matrix satisfies `HasAdditiveRestrictedEigenvalue` trivially whenever
$0 \le \kappa_1$ and $\kappa_2 \le \kappa_1$. -/
theorem hasAdditiveRestrictedEigenvalue_zero_of_le {κ₁ κ₂ : ℝ} (hκ₁ : 0 ≤ κ₁)
    (hκ : κ₂ ≤ κ₁) : (0 : Matrix m J ℝ).HasAdditiveRestrictedEigenvalue κ₁ κ₂ := fun x ↦ by
  rw [zero_mulVec, vecL2Norm_zero]
  have h1 : κ₂ * vecL2Norm x ≤ κ₁ * vecL2Norm x :=
    mul_le_mul_of_nonneg_right hκ (vecL2Norm_nonneg x)
  have h2 : κ₁ * vecL2Norm x ≤ κ₁ * vecL1Norm x :=
    mul_le_mul_of_nonneg_left (vecL2Norm_le_vecL1Norm x) hκ₁
  linarith

/-- Every matrix with orthonormal columns satisfies `HasAdditiveRestrictedEigenvalue κ₁ κ₂` for
all $\kappa_1 \ge 0$ and $\kappa_2 \le 1$. -/
theorem IsOrthonormalCols.hasAdditiveRestrictedEigenvalue [DecidableEq J] {W : Matrix m J ℝ}
    (hW : W.IsOrthonormalCols) {κ₁ κ₂ : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ₂ : κ₂ ≤ 1) :
    W.HasAdditiveRestrictedEigenvalue κ₁ κ₂ := fun x ↦ by
  rw [hW.vecL2Norm_mulVec]
  have h1 : κ₂ * vecL2Norm x ≤ vecL2Norm x := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hκ₂ (vecL2Norm_nonneg x)
  have h2 : 0 ≤ κ₁ * vecL1Norm x := mul_nonneg hκ₁ (vecL1Norm_nonneg x)
  linarith

/-- Bridge to normalized multiplicative restricted eigenvalues: if `A` satisfies
`HasAdditiveRestrictedEigenvalue κ₁ κ₂` with $\kappa_1 \ge 0$, `S` is an active support, and
$0 \le \kappa_2 - \kappa_1 (1 + \alpha)\sqrt{|S|}$, then `A` satisfies
`Matrix.HasRestrictedEigenvalue` on `compatibilityCone S α` with constant
$\frac{(\kappa_2 - \kappa_1 (1 + \alpha)\sqrt{|S|})^2}{|m|}$. -/
theorem HasAdditiveRestrictedEigenvalue.hasRestrictedEigenvalue [Nonempty m]
    {A : Matrix m J ℝ} {κ₁ κ₂ α : ℝ} {S : Finset J} (hκ₁ : 0 ≤ κ₁)
    (hc : 0 ≤ κ₂ - κ₁ * (1 + α) * Real.sqrt S.card)
    (hA : A.HasAdditiveRestrictedEigenvalue κ₁ κ₂) :
    HasRestrictedEigenvalue A S α
      (((κ₂ - κ₁ * (1 + α) * Real.sqrt S.card) ^ 2) / (Fintype.card m : ℝ)) := by
  intro Δ hΔ
  have hL1 : vecL1Norm Δ ≤ (1 + α) * Real.sqrt S.card * vecL2Norm Δ := by
    calc vecL1Norm Δ
        ≤ (1 + α) * vecL1NormOn S Δ := vecL1Norm_le_of_mem_compatibilityCone hΔ
      _ ≤ (1 + α) * (Real.sqrt S.card * vecL2Norm Δ) := by
          by_cases h1α : 0 ≤ 1 + α
          · exact mul_le_mul_of_nonneg_left (vecL1NormOn_le_sqrt_card_mul_vecL2Norm S Δ) h1α
          · have hΔ1 : vecL1Norm Δ ≤ (1 + α) * vecL1NormOn S Δ :=
              vecL1Norm_le_of_mem_compatibilityCone hΔ
            have hnn1 : 0 ≤ vecL1Norm Δ := vecL1Norm_nonneg Δ
            have hnn2 : (1 + α) * vecL1NormOn S Δ ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h1α) (vecL1NormOn_nonneg S Δ)
            have hprod0 : (1 + α) * vecL1NormOn S Δ = 0 := le_antisymm hnn2 (hnn1.trans hΔ1)
            have hΔ0 : vecL1Norm Δ = 0 := le_antisymm (hΔ1.trans_eq hprod0) hnn1
            have hΔ_eq : Δ = 0 := vecL1Norm_eq_zero_iff.mp hΔ0
            simp [hΔ_eq]
      _ = (1 + α) * Real.sqrt S.card * vecL2Norm Δ := by ring
  have hlow : (κ₂ - κ₁ * (1 + α) * Real.sqrt S.card) * vecL2Norm Δ ≤ vecL2Norm (A *ᵥ Δ) := by
    have hmul : κ₁ * vecL1Norm Δ ≤ κ₁ * ((1 + α) * Real.sqrt S.card * vecL2Norm Δ) :=
      mul_le_mul_of_nonneg_left hL1 hκ₁
    linarith [hA Δ]
  have hsq : (κ₂ - κ₁ * (1 + α) * Real.sqrt S.card) ^ 2 * vecL2NormSq Δ ≤
      vecL2NormSq (A *ᵥ Δ) := by
    calc (κ₂ - κ₁ * (1 + α) * Real.sqrt S.card) ^ 2 * vecL2NormSq Δ
        = ((κ₂ - κ₁ * (1 + α) * Real.sqrt S.card) * vecL2Norm Δ) ^ 2 := by
          rw [mul_pow, sq_vecL2Norm]
      _ ≤ (vecL2Norm (A *ᵥ Δ)) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hc (vecL2Norm_nonneg Δ)) hlow 2
      _ = vecL2NormSq (A *ᵥ Δ) := sq_vecL2Norm _
  have hm : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_mul_eq_mul_div, div_le_iff₀ hm, mul_comm (designNormSq A Δ),
    card_mul_designNormSq, ← vecL2NormSq_def]
  exact hsq

end AdditiveREC

section RIPToAdditiveREC

private lemma vecRestrict_block_sum_eq {J : Type*} [DecidableEq J] (x : J → ℝ)
    (L : List (Finset J)) (hpair : L.Pairwise Disjoint)
    (hcov : ∀ j : J, ∃ B ∈ L, j ∈ B) :
    (L.map fun B ↦ vecRestrict B x).sum = x := by
  have helper : ∀ (M : List (Finset J)), M.Pairwise Disjoint → ∀ j : J,
      (M.map fun B ↦ vecRestrict B x).sum j = if ∃ B ∈ M, j ∈ B then x j else 0 := by
    intro M hM
    induction M with
    | nil => intro j; simp
    | cons B rest ih =>
        intro j
        rw [List.pairwise_cons] at hM
        rw [List.map_cons, List.sum_cons, Pi.add_apply, vecRestrict_apply, ih hM.2 j]
        by_cases hjB : j ∈ B
        · have hnot : ¬ ∃ B' ∈ rest, j ∈ B' := fun ⟨B', hB', hjB'⟩ ↦
            Finset.disjoint_left.mp (hM.1 B' hB') hjB hjB'
          simp [hjB, hnot]
        · simp [hjB]
  ext j
  simp [helper L hpair j, hcov j]

private lemma vecL2Norm_block_list_le {J : Type*} [Fintype J] (L : List (J → ℝ)) :
    vecL2Norm L.sum ≤ (L.map vecL2Norm).sum := by
  induction L with
  | nil => simp
  | cons u us ih =>
      rw [List.sum_cons, List.map_cons, List.sum_cons]
      exact (vecL2Norm_add_le u us.sum).trans (add_le_add le_rfl ih)

private lemma mulVec_block_list {m J : Type*} [Fintype J] (A : Matrix m J ℝ) (L : List (J → ℝ)) :
    A *ᵥ L.sum = (L.map (A *ᵥ ·)).sum := by
  induction L with
  | nil => simp
  | cons u us ih => rw [List.sum_cons, mulVec_add, ih, List.map_cons, List.sum_cons]

private lemma exists_top_finset_subset {J : Type*} [DecidableEq J] (s : ℕ) (x : J → ℝ)
    (R : Finset J) :
    ∃ B : Finset J, B ⊆ R ∧ B.card = min s R.card ∧
      ∀ i ∈ B, ∀ j ∈ R \ B, |x j| ≤ |x i| := by
  obtain ⟨S, hS⟩ := exists_isTopMagnitudeSupport s (fun i : R ↦ x i.val)
  obtain ⟨hScard, hSmax⟩ := isTopMagnitudeSupport_iff.mp hS
  refine ⟨S.map (Function.Embedding.subtype _), fun u hu ↦ ?_, ?_, fun i hi j hj ↦ ?_⟩
  · rcases Finset.mem_map.mp hu with ⟨a, _, rfl⟩
    exact a.property
  · rw [Finset.card_map, hScard, Fintype.card_coe]
  · rcases Finset.mem_map.mp hi with ⟨a, haS, rfl⟩
    rcases Finset.mem_sdiff.mp hj with ⟨hjR, hjB⟩
    exact hSmax a haS ⟨j, hjR⟩ fun hm ↦ hjB (Finset.mem_map.mpr ⟨⟨j, hjR⟩, hm, rfl⟩)

private lemma exists_decreasing_univ_partition {J : Type*} [Fintype J] [DecidableEq J]
    {s : ℕ} (hs : 0 < s) (x : J → ℝ) (R : Finset J) :
    ∃ L : List (Finset J),
      (∀ B ∈ L, B ⊆ R ∧ B.card ≤ s) ∧
      L.Pairwise Disjoint ∧
      (∀ j ∈ R, ∃ B ∈ L, j ∈ B) ∧
      (L.tail.map fun B ↦ vecL2Norm (vecRestrict B x)).sum ≤
        vecL1NormOn R x / Real.sqrt s := by
  induction hcard : R.card using Nat.strong_induction_on generalizing R with
  | ind k ih =>
      by_cases hR : R = ∅
      · exact ⟨[], by simp [hR], List.Pairwise.nil, by simp [hR], by simp [hR]⟩
      by_cases hle : R.card ≤ s
      · refine ⟨[R], fun B hB ↦ ?_, List.pairwise_singleton _ _,
          fun j hj ↦ ⟨R, by simp, hj⟩,
          div_nonneg (vecL1NormOn_nonneg R x) (Real.sqrt_nonneg _)⟩
        rw [List.mem_singleton.mp hB]; exact ⟨Finset.Subset.rfl, hle⟩
      have hlt : s < R.card := Nat.lt_of_not_ge hle
      obtain ⟨B₁, hB₁_sub, hB₁_card, hB₁_max⟩ := exists_top_finset_subset s x R
      have hB₁_eq : B₁.card = s := by rw [hB₁_card, min_eq_left hlt.le]
      set R' : Finset J := R \ B₁
      have hR'_card : R'.card < k := by
        rw [← hcard, Finset.card_sdiff, Finset.inter_eq_left.mpr hB₁_sub, hB₁_eq]; omega
      have hR'_ne : R'.Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB₁_sub, hB₁_eq]; omega)
      obtain ⟨L', hL'_sub, hL'_disj, hL'_cov, hL'_sum⟩ := ih R'.card hR'_card R' rfl
      cases L' with
      | nil =>
          obtain ⟨j₀, hj₀⟩ := hR'_ne
          rcases hL'_cov j₀ hj₀ with ⟨_, hmem, _⟩; exact (List.not_mem_nil hmem).elim
      | cons B₂ rest =>
          have hB₂_sub : B₂ ⊆ R' := (hL'_sub B₂ (List.mem_cons_self ..)).1
          have hB₂_card : B₂.card ≤ s := (hL'_sub B₂ (List.mem_cons_self ..)).2
          have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
          have hB₂_le : vecL2Norm (vecRestrict B₂ x) ≤ vecL1NormOn B₁ x / Real.sqrt s := by
            have hpt : ∀ j ∈ B₂, |x j| ≤ vecL1NormOn B₁ x / s := fun j hj ↦ by
              rw [le_div_iff₀ hs_pos]
              have hsum := Finset.card_nsmul_le_sum B₁ (fun i ↦ |x i|) |x j| fun i hi ↦
                hB₁_max i hi j (hB₂_sub hj)
              simp only [nsmul_eq_mul, hB₁_eq] at hsum; rw [vecL1NormOn_def]; linarith
            have hsq : vecL2NormSq (vecRestrict B₂ x) ≤
                (vecL1NormOn B₁ x / Real.sqrt s) ^ 2 := by
              rw [vecL2NormSq_vecRestrict, div_pow, Real.sq_sqrt hs_pos.le]
              calc ∑ j ∈ B₂, x j ^ 2
                _ ≤ ∑ _j ∈ B₂, (vecL1NormOn B₁ x / s) ^ 2 :=
                    Finset.sum_le_sum fun j hj ↦ by
                      rw [← sq_abs (x j)]
                      exact pow_le_pow_left₀ (abs_nonneg _) (hpt j hj) 2
                _ = B₂.card * (vecL1NormOn B₁ x / s) ^ 2 := by simp
                _ ≤ s * (vecL1NormOn B₁ x / s) ^ 2 :=
                    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB₂_card) (sq_nonneg _)
                _ = (vecL1NormOn B₁ x) ^ 2 / s := by field_simp [hs_pos.ne']
            rw [vecL2Norm_def]
            exact (Real.sqrt_le_sqrt hsq).trans_eq
              (Real.sqrt_sq (div_nonneg (vecL1NormOn_nonneg B₁ x) (Real.sqrt_nonneg _)))
          refine ⟨B₁ :: B₂ :: rest, ?_, ?_, ?_, ?_⟩
          · intro B hB; rcases List.mem_cons.mp hB with rfl | hB'
            · exact ⟨hB₁_sub, hB₁_eq.le⟩
            · exact ⟨(hL'_sub B hB').1.trans Finset.sdiff_subset, (hL'_sub B hB').2⟩
          · refine List.pairwise_cons.mpr ⟨fun B hB ↦ ?_, hL'_disj⟩
            exact Finset.disjoint_left.mpr fun j hjB₁ hjB ↦
              (Finset.mem_sdiff.mp ((hL'_sub B hB).1 hjB)).2 hjB₁
          · intro j hj; by_cases hjB₁ : j ∈ B₁
            · exact ⟨B₁, List.mem_cons_self .., hjB₁⟩
            · obtain ⟨B, hB, hjB⟩ := hL'_cov j (Finset.mem_sdiff.mpr ⟨hj, hjB₁⟩)
              exact ⟨B, List.mem_cons_of_mem _ hB, hjB⟩
          · have hsplit : vecL1NormOn B₁ x + vecL1NormOn R' x = vecL1NormOn R x := by
              rw [vecL1NormOn_def, vecL1NormOn_def, vecL1NormOn_def,
                ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hB₁_sub]
            rw [List.tail_cons, List.map_cons, List.sum_cons]
            rw [List.tail_cons] at hL'_sum
            exact (add_le_add hB₂_le hL'_sum).trans_eq (by rw [← add_div, hsplit])

/-- **Deterministic RIP-to-additive-REC bridge**: every matrix `A : Matrix m J ℝ` satisfying the
Restricted Isometry Property `A.IsRestrictedIsometry s δ` with $s > 0$ and $\delta \le 1$ obeys
`A.HasAdditiveRestrictedEigenvalue κ₁ κ₂` with $\kappa_1 = \frac{\sqrt{1-\delta} +
\sqrt{1+\delta}}{\sqrt{s}}$ and $\kappa_2 = \sqrt{1 - \delta}$. -/
theorem IsRestrictedIsometry.hasAdditiveRestrictedEigenvalue {m J : Type*} [Fintype m]
    [Fintype J] {A : Matrix m J ℝ} {s : ℕ} {δ : ℝ} (hA : A.IsRestrictedIsometry s δ)
    (hs : 0 < s) (hδ : δ ≤ 1) :
    A.HasAdditiveRestrictedEigenvalue
      ((Real.sqrt (1 - δ) + Real.sqrt (1 + δ)) / Real.sqrt s) (Real.sqrt (1 - δ)) := by
  classical
  intro x
  obtain ⟨L, hL_sub, hL_disj, hL_cov, hL_sum⟩ :=
    exists_decreasing_univ_partition hs x (Finset.univ : Finset J)
  cases L with
  | nil =>
      have hx : x = 0 := funext fun j ↦ by
        rcases hL_cov j (Finset.mem_univ j) with ⟨_, hmem, _⟩
        exact (List.not_mem_nil hmem).elim
      simp [hx]
  | cons B₀ rest =>
      have hB₀_card : B₀.card ≤ s := (hL_sub B₀ (List.mem_cons_self ..)).2
      have hrest_card : ∀ B ∈ rest, B.card ≤ s :=
        fun B hB ↦ (hL_sub B (List.mem_cons_of_mem _ hB)).2
      let u₀ : J → ℝ := vecRestrict B₀ x
      let tail : List (J → ℝ) := rest.map fun B ↦ vecRestrict B x
      have hx_eq : x = u₀ + tail.sum := by
        have hfull := vecRestrict_block_sum_eq x (B₀ :: rest) hL_disj
          (fun j ↦ hL_cov j (Finset.mem_univ j))
        simpa only [u₀, tail, List.map_cons, List.sum_cons] using hfull.symm
      have hAx_eq : A *ᵥ x = A *ᵥ u₀ + A *ᵥ tail.sum := by
        conv_lhs => rw [hx_eq, mulVec_add]
      have hx_norm : vecL2Norm x ≤ vecL2Norm u₀ + (tail.map vecL2Norm).sum := by
        calc vecL2Norm x = vecL2Norm (u₀ + tail.sum) := by rw [← hx_eq]
          _ ≤ vecL2Norm u₀ + vecL2Norm tail.sum := vecL2Norm_add_le _ _
          _ ≤ vecL2Norm u₀ + (tail.map vecL2Norm).sum :=
              add_le_add le_rfl (vecL2Norm_block_list_le tail)
      have hAu₀_low : Real.sqrt (1 - δ) * vecL2Norm u₀ ≤ vecL2Norm (A *ᵥ u₀) := by
        rw [vecL2Norm_def, vecL2Norm_def, ← Real.sqrt_mul (sub_nonneg.mpr hδ)]
        exact Real.sqrt_le_sqrt (hA.lower_bound ((isSparseVec_vecRestrict B₀ x).mono hB₀_card))
      have hAtail_upp : vecL2Norm (A *ᵥ tail.sum) ≤
          Real.sqrt (1 + δ) * (tail.map vecL2Norm).sum := by
        rw [mulVec_block_list]
        refine (vecL2Norm_block_list_le (tail.map (A *ᵥ ·))).trans ?_
        rw [List.map_map]
        have hlist : ∀ (rs : List (Finset J)),
            (∀ B ∈ rs, B.card ≤ s) →
            (rs.map (fun B ↦ vecL2Norm (A *ᵥ vecRestrict B x))).sum ≤
              Real.sqrt (1 + δ) * (rs.map (fun B ↦ vecL2Norm (vecRestrict B x))).sum := by
          intro rs hrs
          induction rs with
          | nil => simp
          | cons B bs ih =>
              simp only [List.map_cons, List.sum_cons, mul_add]
              exact add_le_add
                (hA.vecL2Norm_mulVec_le
                  ((isSparseVec_vecRestrict B x).mono (hrs B (List.mem_cons_self ..))))
                (ih fun B' hB' ↦ hrs B' (List.mem_cons_of_mem _ hB'))
        simpa only [tail, List.map_map, Function.comp_def] using hlist rest hrest_card
      have htri_Ax : vecL2Norm (A *ᵥ u₀) - vecL2Norm (A *ᵥ tail.sum) ≤ vecL2Norm (A *ᵥ x) := by
        have hsub := vecL2Norm_add_le (A *ᵥ x) (-(A *ᵥ tail.sum))
        have hsum_u₀ : A *ᵥ x + (-(A *ᵥ tail.sum)) = A *ᵥ u₀ := by rw [hAx_eq]; abel
        rw [hsum_u₀, vecL2Norm_neg] at hsub
        linarith
      have htail_sum : (tail.map vecL2Norm).sum ≤ vecL1Norm x / Real.sqrt s := by
        simpa only [tail, List.tail_cons, List.map_map, Function.comp_def, vecL1NormOn_univ] using
          hL_sum
      have hmul_tail : (Real.sqrt (1 - δ) + Real.sqrt (1 + δ)) * (tail.map vecL2Norm).sum ≤
          ((Real.sqrt (1 - δ) + Real.sqrt (1 + δ)) / Real.sqrt s) * vecL1Norm x := by
        calc (Real.sqrt (1 - δ) + Real.sqrt (1 + δ)) * (tail.map vecL2Norm).sum
            ≤ (Real.sqrt (1 - δ) + Real.sqrt (1 + δ)) * (vecL1Norm x / Real.sqrt s) :=
              mul_le_mul_of_nonneg_left htail_sum (by positivity)
          _ = ((Real.sqrt (1 - δ) + Real.sqrt (1 + δ)) / Real.sqrt s) * vecL1Norm x := by ring
      have h1 : Real.sqrt (1 - δ) * vecL2Norm x ≤
          Real.sqrt (1 - δ) * vecL2Norm u₀ + Real.sqrt (1 - δ) * (tail.map vecL2Norm).sum := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left hx_norm (Real.sqrt_nonneg _)
      linarith

/-- **$1/4$-curvature specialization**: under `A.IsRestrictedIsometry s δ` with $s > 0$ and
$\delta \le 3/4$, `A` satisfies `A.HasAdditiveRestrictedEigenvalue (2 / √s) (1 / 4)`. -/
theorem IsRestrictedIsometry.hasAdditiveRestrictedEigenvalue_quarter {m J : Type*} [Fintype m]
    [Fintype J] {A : Matrix m J ℝ} {s : ℕ} {δ : ℝ} (hA : A.IsRestrictedIsometry s δ)
    (hs : 0 < s) (hδ : δ ≤ 3 / 4) :
    A.HasAdditiveRestrictedEigenvalue (2 / Real.sqrt s) (1 / 4) := by
  have hbase := hA.hasAdditiveRestrictedEigenvalue hs (by linarith)
  have hκ₂ : (1 / 4 : ℝ) ≤ Real.sqrt (1 - δ) := by
    refine le_trans (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) ?_
    rw [Real.le_sqrt (by positivity) (by linarith)]
    linarith
  have hκ₁ : (Real.sqrt (1 - δ) + Real.sqrt (1 + δ)) / Real.sqrt s ≤ 2 / Real.sqrt s := by
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg s)
    refine (le_abs_self _).trans ?_
    rw [← Real.sqrt_sq_eq_abs, Real.sqrt_le_left (by norm_num)]
    have hsq : (Real.sqrt (1 - δ) + Real.sqrt (1 + δ)) ^ 2 =
        2 + 2 * Real.sqrt ((1 - δ) * (1 + δ)) := by
      rw [add_sq, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith [hA.delta_nonneg]),
        mul_assoc 2, ← Real.sqrt_mul (by linarith)]
      ring
    have hprod_le : Real.sqrt ((1 - δ) * (1 + δ)) ≤ 1 := by
      rw [Real.sqrt_le_left (by norm_num)]
      nlinarith [sq_nonneg δ]
    linarith
  exact hbase.mono hκ₁ hκ₂

end RIPToAdditiveREC

end Matrix

/-! ### 2. Unnormalized Weighted Lasso, Dual Gradient Condition, and Oracle Bounds -/

namespace Optimization

open PaperLib.Matrix

section WeightedLassoDefs

variable {m J : Type*} [Fintype m] [Fintype J]

/-- Dual subgradient feasibility condition:
$|(A^\top (y - A x^*))_k| \le \beta_k$ for all $k \in J$. -/
def IsDualGradientBound (A : Matrix m J ℝ) (y : m → ℝ) (xStar β : J → ℝ) : Prop :=
  ∀ k : J, |(Aᵀ *ᵥ (y - A *ᵥ xStar)) k| ≤ β k

/-- Definitional unfolding of `Optimization.IsDualGradientBound`. -/
lemma isDualGradientBound_def (A : Matrix m J ℝ) (y : m → ℝ) (xStar β : J → ℝ) :
    IsDualGradientBound A y xStar β =
      (∀ k : J, |(Aᵀ *ᵥ (y - A *ᵥ xStar)) k| ≤ β k) := rfl

/-- Characterization of `Optimization.IsDualGradientBound`. -/
@[simp, grind =]
lemma isDualGradientBound_iff {A : Matrix m J ℝ} {y : m → ℝ} {xStar β : J → ℝ} :
    IsDualGradientBound A y xStar β ↔ ∀ k : J, |(Aᵀ *ᵥ (y - A *ᵥ xStar)) k| ≤ β k := Iff.rfl

/-- Coordinatewise monotonicity of `Optimization.IsDualGradientBound` in $\beta$. -/
theorem IsDualGradientBound.mono {A : Matrix m J ℝ} {y : m → ℝ} {xStar β β' : J → ℝ}
    (hβ : ∀ k : J, β k ≤ β' k) (h : IsDualGradientBound A y xStar β) :
    IsDualGradientBound A y xStar β' := fun k ↦ (h k).trans (hβ k)

/-- Cone-inflation factor $\rho_\gamma = \gamma(\gamma + 2)/(\gamma - 2)$ appearing in
weighted Lasso oracle bounds for $\gamma > 2$. -/
def weightedRho (γ : ℝ) : ℝ := γ * (γ + 2) / (γ - 2)

/-- Definitional unfolding of `Optimization.weightedRho`. -/
lemma weightedRho_def (γ : ℝ) : weightedRho γ = γ * (γ + 2) / (γ - 2) := rfl

/-- Positivity of `weightedRho γ` for $\gamma > 2$. -/
lemma weightedRho_pos {γ : ℝ} (hγ : 2 < γ) : 0 < weightedRho γ := by
  rw [weightedRho_def]; positivity

/-- Comparison $2\gamma / (\gamma - 2) \le \rho_\gamma$ for $\gamma > 2$. -/
lemma two_mul_div_sub_two_le_weightedRho {γ : ℝ} (hγ : 2 < γ) :
    2 * γ / (γ - 2) ≤ weightedRho γ := by
  rw [weightedRho_def]
  exact div_le_div_of_nonneg_right (by nlinarith) (by linarith)

/-- Comparison $\gamma + 2 \le \rho_\gamma$ for $\gamma > 2$. -/
lemma add_two_le_weightedRho {γ : ℝ} (hγ : 2 < γ) : γ + 2 ≤ weightedRho γ := by
  rw [weightedRho_def, le_div_iff₀ (by linarith)]
  nlinarith

/-- Unnormalized weighted Lasso objective
$F_{\mathrm{WL}}(z) = \|y - A z\|_2^2 + \gamma \sum_{k \in J} \beta_k |z_k|$. -/
def unnormalizedWeightedLassoObj (A : Matrix m J ℝ) (y : m → ℝ) (γ : ℝ) (β z : J → ℝ) : ℝ :=
  vecL2NormSq (y - A *ᵥ z) + γ * ∑ k : J, β k * |z k|

/-- Definitional unfolding of `Optimization.unnormalizedWeightedLassoObj`. -/
lemma unnormalizedWeightedLassoObj_def (A : Matrix m J ℝ) (y : m → ℝ) (γ : ℝ) (β z : J → ℝ) :
    unnormalizedWeightedLassoObj A y γ β z =
      vecL2NormSq (y - A *ᵥ z) + γ * ∑ k : J, β k * |z k| := rfl

/-- Scaling equivalence relating `unnormalizedWeightedLassoObj` to `weightedLassoObj`. -/
@[simp, grind =]
lemma unnormalizedWeightedLassoObj_eq_two_mul_weightedLassoObj (A : Matrix m J ℝ) (y : m → ℝ)
    (γ : ℝ) (β z : J → ℝ) :
    unnormalizedWeightedLassoObj A y γ β z =
      2 * weightedLassoObj A y (fun k ↦ (γ / 2) * β k) z := by
  rw [unnormalizedWeightedLassoObj_def, weightedLassoObj_def, mul_add, ← mul_assoc,
    show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul, Finset.mul_sum, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Global optimality predicate characterizing minimizers of `unnormalizedWeightedLassoObj`. -/
def IsUnnormalizedWeightedLassoMin (A : Matrix m J ℝ) (y : m → ℝ) (γ : ℝ)
    (β zHat : J → ℝ) : Prop :=
  ∀ z : J → ℝ,
    unnormalizedWeightedLassoObj A y γ β zHat ≤ unnormalizedWeightedLassoObj A y γ β z

/-- Definitional unfolding of `Optimization.IsUnnormalizedWeightedLassoMin`. -/
lemma isUnnormalizedWeightedLassoMin_def (A : Matrix m J ℝ) (y : m → ℝ) (γ : ℝ)
    (β zHat : J → ℝ) :
    IsUnnormalizedWeightedLassoMin A y γ β zHat =
      (∀ z : J → ℝ,
        unnormalizedWeightedLassoObj A y γ β zHat ≤ unnormalizedWeightedLassoObj A y γ β z) :=
  rfl

/-- Characterization of `Optimization.IsUnnormalizedWeightedLassoMin`. -/
@[simp, grind =]
lemma isUnnormalizedWeightedLassoMin_iff {A : Matrix m J ℝ} {y : m → ℝ} {γ : ℝ}
    {β zHat : J → ℝ} :
    IsUnnormalizedWeightedLassoMin A y γ β zHat ↔
      ∀ z : J → ℝ,
        unnormalizedWeightedLassoObj A y γ β zHat ≤ unnormalizedWeightedLassoObj A y γ β z :=
  Iff.rfl

/-- Equivalence between `IsUnnormalizedWeightedLassoMin` and `IsWeightedLassoMin` with
rescaled coordinate weights $\frac{\gamma}{2}\beta_k$. -/
lemma isUnnormalizedWeightedLassoMin_iff_isWeightedLassoMin {A : Matrix m J ℝ} {y : m → ℝ}
    {γ : ℝ} {β zHat : J → ℝ} :
    IsUnnormalizedWeightedLassoMin A y γ β zHat ↔
      IsWeightedLassoMin A y (fun k ↦ (γ / 2) * β k) zHat := by
  simp only [isUnnormalizedWeightedLassoMin_iff, isWeightedLassoMin_iff,
    unnormalizedWeightedLassoObj_eq_two_mul_weightedLassoObj]
  exact forall_congr' fun z ↦ mul_le_mul_iff_right₀ zero_lt_two

/-- Unconditional existence of an unnormalized weighted Lasso minimizer whenever $\gamma > 0$
and $\beta_k > 0$ for all $k$. -/
theorem exists_isUnnormalizedWeightedLassoMin {A : Matrix m J ℝ} {y : m → ℝ} {γ : ℝ}
    {β : J → ℝ} (hγ : 0 < γ) (hβ : ∀ k : J, 0 < β k) :
    ∃ zHat : J → ℝ, IsUnnormalizedWeightedLassoMin A y γ β zHat := by
  obtain ⟨zHat, hzHat⟩ := exists_isWeightedLassoMin (A := A) (y := y)
    (w := fun k ↦ (γ / 2) * β k) fun k ↦ mul_pos (half_pos hγ) (hβ k)
  exact ⟨zHat, isUnnormalizedWeightedLassoMin_iff_isWeightedLassoMin.mpr hzHat⟩

end WeightedLassoDefs

section WeightedLassoOracle

variable {m J : Type*} [Fintype m] [Fintype J]

private lemma dotProduct_transpose_mulVec_real (A : Matrix m J ℝ) (u : m → ℝ) (v : J → ℝ) :
    dotProduct u (A *ᵥ v) = dotProduct (Aᵀ *ᵥ u) v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma basic_ineq_weighted [DecidableEq J] {A : Matrix m J ℝ} {y : m → ℝ}
    {γ : ℝ} {β xStar xHat : J → ℝ} (hmin : IsUnnormalizedWeightedLassoMin A y γ β xHat)
    (hγ : 0 ≤ γ) (hgrad : IsDualGradientBound A y xStar β) (S : Finset J)
    (hsupp : ∀ k ∉ S, xStar k = 0) :
    vecL2NormSq (A *ᵥ (xHat - xStar)) +
        (γ - 2) * ∑ k ∈ Sᶜ, β k * |(xHat - xStar) k| ≤
      (γ + 2) * ∑ k ∈ S, β k * |(xHat - xStar) k| := by
  let h : J → ℝ := xHat - xStar
  let r : m → ℝ := y - A *ᵥ xStar
  have hopt := hmin xStar
  rw [unnormalizedWeightedLassoObj_def, unnormalizedWeightedLassoObj_def] at hopt
  have hres : vecL2NormSq (y - A *ᵥ xHat) =
      vecL2NormSq r - 2 * dotProduct r (A *ᵥ h) + vecL2NormSq (A *ᵥ h) := by
    have hdiff : y - A *ᵥ xHat = r - A *ᵥ h := by
      ext i; simp only [r, h, Pi.sub_apply, Matrix.mulVec_sub]; ring
    rw [hdiff, Matrix.vecL2NormSq_sub]
  have hinner : dotProduct r (A *ᵥ h) ≤ ∑ k : J, β k * |h k| := by
    rw [dotProduct_transpose_mulVec_real, dotProduct]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    calc (Aᵀ *ᵥ r) k * h k
        ≤ |(Aᵀ *ᵥ r) k * h k| := le_abs_self _
      _ = |(Aᵀ *ᵥ r) k| * |h k| := abs_mul _ _
      _ ≤ β k * |h k| := mul_le_mul_of_nonneg_right (hgrad k) (abs_nonneg _)
  have hquad : vecL2NormSq (A *ᵥ h) + γ * ∑ k : J, β k * |xHat k| ≤
      2 * ∑ k : J, β k * |h k| + γ * ∑ k : J, β k * |xStar k| := by linarith
  have hsplit_h : ∑ k : J, β k * |h k| =
      (∑ k ∈ S, β k * |h k|) + ∑ k ∈ Sᶜ, β k * |h k| := (Finset.sum_add_sum_compl S _).symm
  have hsplit_hat : ∑ k : J, β k * |xHat k| =
      (∑ k ∈ S, β k * |xHat k|) + ∑ k ∈ Sᶜ, β k * |xHat k| := (Finset.sum_add_sum_compl S _).symm
  have hsplit_star : ∑ k : J, β k * |xStar k| =
      (∑ k ∈ S, β k * |xStar k|) + ∑ k ∈ Sᶜ, β k * |xStar k| := (Finset.sum_add_sum_compl S _).symm
  have hcompl_hat : ∑ k ∈ Sᶜ, β k * |xHat k| = ∑ k ∈ Sᶜ, β k * |h k| := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : xStar k = 0 := hsupp k (Finset.mem_compl.mp hk)
    simp [h, hk0]
  have hcompl_star : ∑ k ∈ Sᶜ, β k * |xStar k| = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp [hsupp k (Finset.mem_compl.mp hk)]
  have htri_S : ∑ k ∈ S, β k * |xStar k| - ∑ k ∈ S, β k * |xHat k| ≤
      ∑ k ∈ S, β k * |h k| := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hβ_nn : 0 ≤ β k := (abs_nonneg _).trans (hgrad k)
    have habs : |xStar k| - |xHat k| ≤ |h k| := by
      have hsub := abs_sub_abs_le_abs_sub (xStar k) (xHat k)
      rw [show xStar k - xHat k = -(h k) by dsimp [h]; ring, abs_neg] at hsub
      exact hsub
    have := mul_le_mul_of_nonneg_left habs hβ_nn
    linarith
  have hγtri : γ * ∑ k ∈ S, β k * |xStar k| - γ * ∑ k ∈ S, β k * |xHat k| ≤
      γ * ∑ k ∈ S, β k * |h k| := by
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left htri_S hγ
  rw [hsplit_h, hsplit_hat, hsplit_star, hcompl_hat, hcompl_star,
    mul_add 2, mul_add γ, mul_add γ, mul_zero, add_zero] at hquad
  change vecL2NormSq (A *ᵥ h) + (γ - 2) * ∑ k ∈ Sᶜ, β k * |h k| ≤
    (γ + 2) * ∑ k ∈ S, β k * |h k|
  rw [sub_mul, add_mul]
  linarith

/-- **Deterministic weighted Lasso oracle error bound**: under $\gamma > 2$, dual subgradient
feasibility `IsDualGradientBound A y xStar β`, additive REC `HasAdditiveRestrictedEigenvalue A
κ₁ κ₂` ($\kappa_1 \ge 0$), positive lower weight bound $\beta_{\min} \le \beta_k$, support
$\mathrm{supp}(x^*) \subseteq S$, and weight sparsity bound
$\kappa_1 \rho_\gamma \|\beta_S\|_2 \le \beta_{\min}(\kappa_2 - \varepsilon)$ with
$\varepsilon > 0$, every minimizer $\hat{x}$ of `unnormalizedWeightedLassoObj A y γ β` obeys
$$\|x^* - \hat{x}\|_2 \le \frac{\rho_\gamma}{\varepsilon^2} \|\beta_S\|_2.$$ -/
theorem unnormalizedWeightedLasso_vecL2Norm_sub_le [DecidableEq J] {A : Matrix m J ℝ}
    {y : m → ℝ} {γ ε κ₁ κ₂ βMin : ℝ} {β xStar xHat : J → ℝ} {S : Finset J}
    (hmin : IsUnnormalizedWeightedLassoMin A y γ β xHat)
    (hγ : 2 < γ) (hε : 0 < ε) (hβMin_pos : 0 < βMin) (hβMin : ∀ k : J, βMin ≤ β k)
    (hgrad : IsDualGradientBound A y xStar β)
    (hREC : A.HasAdditiveRestrictedEigenvalue κ₁ κ₂) (hκ₁ : 0 ≤ κ₁)
    (hsupp : ∀ k ∉ S, xStar k = 0)
    (hS : κ₁ * weightedRho γ * Matrix.vecL2Norm (Matrix.vecRestrict S β) ≤
      βMin * (κ₂ - ε)) :
    Matrix.vecL2Norm (xStar - xHat) ≤
      (weightedRho γ / ε ^ 2) * Matrix.vecL2Norm (Matrix.vecRestrict S β) := by
  let h : J → ℝ := xHat - xStar
  have hbasic : vecL2NormSq (A *ᵥ h) + (γ - 2) * ∑ k ∈ Sᶜ, β k * |h k| ≤
      (γ + 2) * ∑ k ∈ S, β k * |h k| := basic_ineq_weighted hmin (by linarith) hgrad S hsupp
  have hAh_nn : 0 ≤ vecL2NormSq (A *ᵥ h) := vecL2NormSq_nonneg _
  have hβ_pos : ∀ k : J, 0 < β k := fun k ↦ lt_of_lt_of_le hβMin_pos (hβMin k)
  by_cases hS_emp : S = ∅
  · subst hS_emp
    have hsum0 : ∑ k ∈ (∅ : Finset J), β k * |h k| = 0 := by simp
    rw [hsum0, mul_zero] at hbasic
    have hcompl0 : ∑ k ∈ (∅ : Finset J)ᶜ, β k * |h k| ≤ 0 := by
      nlinarith
    have hcompl_nn : 0 ≤ ∑ k ∈ (∅ : Finset J)ᶜ, β k * |h k| :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hβ_pos k).le (abs_nonneg _)
    have heq0 : ∀ k ∈ (∅ : Finset J)ᶜ, β k * |h k| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        mul_nonneg (hβ_pos k).le (abs_nonneg _)).mp (le_antisymm hcompl0 hcompl_nn)
    have hxeq : xStar = xHat := funext fun k ↦ by
      have hk := mul_eq_zero.mp (heq0 k (Finset.mem_compl.mpr (Finset.notMem_empty k)))
      have habs : |h k| = 0 := hk.resolve_left (hβ_pos k).ne'
      have hhk : h k = 0 := abs_eq_zero.mp habs
      dsimp [h] at hhk
      linarith
    simp [hxeq]
  · obtain ⟨k₀, hk₀⟩ := Finset.ne_empty_iff_nonempty.mp hS_emp
    have hβS_pos : 0 < Matrix.vecL2Norm (Matrix.vecRestrict S β) := by
      rw [Matrix.vecL2Norm_def, Real.sqrt_pos, Matrix.vecL2NormSq_vecRestrict]
      have hk₀_pos : 0 < β k₀ ^ 2 := sq_pos_of_pos (hβ_pos k₀)
      exact lt_of_lt_of_le hk₀_pos
        (Finset.single_le_sum (fun k _ ↦ sq_nonneg (β k)) hk₀)
    have hκ₂_ge : ε ≤ κ₂ := by
      have hlhs_nn : 0 ≤ κ₁ * weightedRho γ * Matrix.vecL2Norm (Matrix.vecRestrict S β) :=
        mul_nonneg (mul_nonneg hκ₁ (weightedRho_pos hγ).le) hβS_pos.le
      nlinarith
    have hcs_S : ∑ k ∈ S, β k * |h k| ≤
        Matrix.vecL2Norm (Matrix.vecRestrict S β) * Matrix.vecL2Norm h := by
      have hdot : ∑ k ∈ S, β k * |h k| = dotProduct (Matrix.vecRestrict S β) (fun k ↦ |h k|) := by
        rw [dotProduct, ← Finset.sum_add_sum_compl S]
        have hc0 : ∑ k ∈ Sᶜ, Matrix.vecRestrict S β k * |h k| = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by simp [Finset.mem_compl.mp hk]
        rw [hc0, add_zero]
        exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
      have hnorm_abs : Matrix.vecL2Norm (fun k ↦ |h k|) = Matrix.vecL2Norm h := by
        rw [Matrix.vecL2Norm_def, Matrix.vecL2Norm_def, vecL2NormSq_def,
          vecL2NormSq_def]
        congr 1
        exact Finset.sum_congr rfl fun k _ ↦ sq_abs (h k)
      calc ∑ k ∈ S, β k * |h k|
          = dotProduct (Matrix.vecRestrict S β) (fun k ↦ |h k|) := hdot
        _ ≤ |dotProduct (Matrix.vecRestrict S β) (fun k ↦ |h k|)| := le_abs_self _
        _ ≤ Matrix.vecL2Norm (Matrix.vecRestrict S β) *
            Matrix.vecL2Norm (fun k ↦ |h k|) := Matrix.abs_dotProduct_le_vecL2Norm_mul _ _
        _ = Matrix.vecL2Norm (Matrix.vecRestrict S β) * Matrix.vecL2Norm h := by rw [hnorm_abs]
    have hl1_compl : ∑ k ∈ Sᶜ, β k * |h k| ≤ ((γ + 2) / (γ - 2)) * ∑ k ∈ S, β k * |h k| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith), mul_comm]
      linarith
    have hl1_all : βMin * vecL1Norm h ≤
        weightedRho γ * Matrix.vecL2Norm (Matrix.vecRestrict S β) * Matrix.vecL2Norm h := by
      have hl1_sum : βMin * vecL1Norm h ≤ ∑ k : J, β k * |h k| := by
        rw [vecL1Norm_def, Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hβMin k) (abs_nonneg _)
      have htot : ∑ k : J, β k * |h k| ≤ (2 * γ / (γ - 2)) * ∑ k ∈ S, β k * |h k| := by
        rw [← Finset.sum_add_sum_compl S]
        have hfac : 1 + (γ + 2) / (γ - 2) = 2 * γ / (γ - 2) := by
          field_simp [show γ - 2 ≠ 0 by linarith]; ring
        linarith [show ∑ k ∈ S, β k * |h k| + ((γ + 2) / (γ - 2)) * ∑ k ∈ S, β k * |h k| =
          (2 * γ / (γ - 2)) * ∑ k ∈ S, β k * |h k| by rw [← hfac]; ring]
      have hS_nn : 0 ≤ ∑ k ∈ S, β k * |h k| :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (hβ_pos k).le (abs_nonneg _)
      have htot' : ∑ k : J, β k * |h k| ≤ weightedRho γ * ∑ k ∈ S, β k * |h k| :=
        htot.trans (mul_le_mul_of_nonneg_right (two_mul_div_sub_two_le_weightedRho hγ) hS_nn)
      exact hl1_sum.trans (htot'.trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hcs_S (weightedRho_pos hγ).le))
    have hκ₁_l1 : κ₁ * vecL1Norm h ≤ (κ₂ - ε) * Matrix.vecL2Norm h := by
      have h1 : βMin * (κ₁ * vecL1Norm h) ≤ βMin * ((κ₂ - ε) * Matrix.vecL2Norm h) := by
        calc βMin * (κ₁ * vecL1Norm h)
            = κ₁ * (βMin * vecL1Norm h) := by ring
          _ ≤ κ₁ * (weightedRho γ * Matrix.vecL2Norm (Matrix.vecRestrict S β) *
                Matrix.vecL2Norm h) := mul_le_mul_of_nonneg_left hl1_all hκ₁
          _ = (κ₁ * weightedRho γ * Matrix.vecL2Norm (Matrix.vecRestrict S β)) *
                Matrix.vecL2Norm h := by ring
          _ ≤ (βMin * (κ₂ - ε)) * Matrix.vecL2Norm h :=
              mul_le_mul_of_nonneg_right hS (Matrix.vecL2Norm_nonneg _)
          _ = βMin * ((κ₂ - ε) * Matrix.vecL2Norm h) := by ring
      exact le_of_mul_le_mul_left h1 hβMin_pos
    have hAh_low : ε * Matrix.vecL2Norm h ≤ Matrix.vecL2Norm (A *ᵥ h) := by
      linarith [hREC h]
    have hAh_sq_upp : vecL2NormSq (A *ᵥ h) ≤
        weightedRho γ * Matrix.vecL2Norm (Matrix.vecRestrict S β) * Matrix.vecL2Norm h := by
      have hcompl_nn : 0 ≤ (γ - 2) * ∑ k ∈ Sᶜ, β k * |h k| :=
        mul_nonneg (by linarith)
          (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hβ_pos k).le (abs_nonneg _))
      have hle1 : vecL2NormSq (A *ᵥ h) ≤ (γ + 2) * ∑ k ∈ S, β k * |h k| := by linarith
      have hle2 : (γ + 2) * ∑ k ∈ S, β k * |h k| ≤
          weightedRho γ * Matrix.vecL2Norm (Matrix.vecRestrict S β) * Matrix.vecL2Norm h := by
        calc (γ + 2) * ∑ k ∈ S, β k * |h k|
            ≤ weightedRho γ * ∑ k ∈ S, β k * |h k| :=
              mul_le_mul_of_nonneg_right (add_two_le_weightedRho hγ)
                (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hβ_pos k).le (abs_nonneg _))
          _ ≤ weightedRho γ * (Matrix.vecL2Norm (Matrix.vecRestrict S β) *
                Matrix.vecL2Norm h) :=
              mul_le_mul_of_nonneg_left hcs_S (weightedRho_pos hγ).le
          _ = weightedRho γ * Matrix.vecL2Norm (Matrix.vecRestrict S β) *
                Matrix.vecL2Norm h := by ring
      exact hle1.trans hle2
    have hsq : ε ^ 2 * (Matrix.vecL2Norm h) ^ 2 ≤
        weightedRho γ * Matrix.vecL2Norm (Matrix.vecRestrict S β) * Matrix.vecL2Norm h := by
      have hsq_low : (ε * Matrix.vecL2Norm h) ^ 2 ≤ vecL2NormSq (A *ᵥ h) := by
        rw [← Matrix.sq_vecL2Norm (A *ᵥ h)]
        exact pow_le_pow_left₀ (mul_nonneg hε.le (Matrix.vecL2Norm_nonneg _)) hAh_low 2
      nlinarith
    rw [Matrix.vecL2Norm_sub_comm xStar xHat]
    change Matrix.vecL2Norm h ≤ _
    rcases eq_or_lt_of_le (Matrix.vecL2Norm_nonneg h) with h0 | hpos
    · rw [← h0]
      exact mul_nonneg (div_nonneg (weightedRho_pos hγ).le (sq_nonneg _))
        (Matrix.vecL2Norm_nonneg _)
    · have hlin : ε ^ 2 * Matrix.vecL2Norm h ≤
          weightedRho γ * Matrix.vecL2Norm (Matrix.vecRestrict S β) := by nlinarith
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hε)]
      linarith

/-- Minimum-weight form of `unnormalizedWeightedLasso_vecL2Norm_sub_le` using
$\beta_{\min} = \min_{k \in J} \beta_k$ directly on nonempty index types `[Nonempty J]`. -/
theorem unnormalizedWeightedLasso_vecL2Norm_sub_le_min [Nonempty J] [DecidableEq J]
    {A : Matrix m J ℝ} {y : m → ℝ} {γ ε κ₁ κ₂ : ℝ} {β xStar xHat : J → ℝ} {S : Finset J}
    (hmin : IsUnnormalizedWeightedLassoMin A y γ β xHat)
    (hγ : 2 < γ) (hε : 0 < ε) (hβ : ∀ k : J, 0 < β k)
    (hgrad : IsDualGradientBound A y xStar β)
    (hREC : A.HasAdditiveRestrictedEigenvalue κ₁ κ₂) (hκ₁ : 0 ≤ κ₁)
    (hsupp : ∀ k ∉ S, xStar k = 0)
    (hS : κ₁ * weightedRho γ * Matrix.vecL2Norm (Matrix.vecRestrict S β) ≤
      Finset.univ.inf' Finset.univ_nonempty β * (κ₂ - ε)) :
    Matrix.vecL2Norm (xStar - xHat) ≤
      (weightedRho γ / ε ^ 2) * Matrix.vecL2Norm (Matrix.vecRestrict S β) :=
  unnormalizedWeightedLasso_vecL2Norm_sub_le hmin hγ hε
    ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hβ k)
    (fun k ↦ Finset.inf'_le β (Finset.mem_univ k))
    hgrad hREC hκ₁ hsupp hS

/-- **Deterministic unweighted Lasso oracle error bound**: specializing
`unnormalizedWeightedLasso_vecL2Norm_sub_le` to uniform weights `fun _ ↦ β` ($0 < \beta$) yields
$\|x^* - \hat{x}\|_2 \le \frac{\rho_\gamma}{\varepsilon^2}\beta\sqrt{|S|}$ whenever
$\kappa_1 \rho_\gamma \sqrt{|S|} \le \kappa_2 - \varepsilon$ and
$\mathrm{supp}(x^*) \subseteq S$. -/
theorem unnormalizedLasso_vecL2Norm_sub_le {A : Matrix m J ℝ} {y : m → ℝ}
    {γ ε κ₁ κ₂ β : ℝ} {xStar xHat : J → ℝ} {S : Finset J}
    (hmin : IsUnnormalizedWeightedLassoMin A y γ (fun _ ↦ β) xHat)
    (hγ : 2 < γ) (hε : 0 < ε) (hβ : 0 < β)
    (hgrad : IsDualGradientBound A y xStar (fun _ ↦ β))
    (hREC : A.HasAdditiveRestrictedEigenvalue κ₁ κ₂) (hκ₁ : 0 ≤ κ₁)
    (hsupp : ∀ k ∉ S, xStar k = 0)
    (hS : κ₁ * weightedRho γ * Real.sqrt S.card ≤ κ₂ - ε) :
    Matrix.vecL2Norm (xStar - xHat) ≤ (weightedRho γ / ε ^ 2) * (β * Real.sqrt S.card) := by
  classical
  have hnorm_S : Matrix.vecL2Norm (Matrix.vecRestrict S (fun _ ↦ β)) = β * Real.sqrt S.card := by
    rw [Matrix.vecL2Norm_def, Matrix.vecL2NormSq_vecRestrict, Finset.sum_const, nsmul_eq_mul,
      Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hβ.le, mul_comm]
  have hS' : κ₁ * weightedRho γ * Matrix.vecL2Norm (Matrix.vecRestrict S (fun _ ↦ β)) ≤
      β * (κ₂ - ε) := by
    rw [hnorm_S]
    calc κ₁ * weightedRho γ * (β * Real.sqrt S.card)
        = β * (κ₁ * weightedRho γ * Real.sqrt S.card) := by ring
      _ ≤ β * (κ₂ - ε) := mul_le_mul_of_nonneg_left hS hβ.le
  simpa only [hnorm_S] using
    unnormalizedWeightedLasso_vecL2Norm_sub_le hmin hγ hε hβ (fun _ ↦ le_rfl) hgrad hREC hκ₁
      hsupp hS'

end WeightedLassoOracle

section Witnesses

/-- **Non-vacuity and sharpness witnesses for the weighted Lasso oracle bound**:
1. On `(Fin 3, 1)` with `x* = ![2, 0, 0]`, `y = ![3, 0, 0]`, `β = ![2, 1, 1]`, `γ = 4`, and
   `S = {0}`, the actual weighted Lasso minimizer `xHat = ![0, 0, 0]` satisfies every hypothesis of
   `unnormalizedWeightedLasso_vecL2Norm_sub_le` and achieves the bound with strict slack
   (`2 < 96`).
2. Removing the support assumption `∀ k ∉ S, x* k = 0` falsifies the conclusion on a nonempty
   instance (`x* = ![10, 0]`, `S = ∅`, `A = 1`, `γ = 4`, `β = ![2, 2]`). -/
theorem exists_unnormalizedWeightedLasso_oracle_witness_and_not :
    (∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (y β xStar xHat : Fin 3 → ℝ) (S : Finset (Fin 3)),
        IsUnnormalizedWeightedLassoMin A y 4 β xHat ∧
        IsDualGradientBound A y xStar β ∧
        A.HasAdditiveRestrictedEigenvalue (1 / 64) 1 ∧
        (∀ k ∉ S, xStar k = 0) ∧
        (1 / 64 : ℝ) * weightedRho 4 * Matrix.vecL2Norm (Matrix.vecRestrict S β) ≤
          1 * (1 - 1 / 2) ∧
        Matrix.vecL2Norm (xStar - xHat) <
          (weightedRho 4 / (1 / 2 : ℝ) ^ 2) * Matrix.vecL2Norm (Matrix.vecRestrict S β)) ∧
    (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (y β xStar xHat : Fin 2 → ℝ) (S : Finset (Fin 2)),
        IsUnnormalizedWeightedLassoMin A y 4 β xHat ∧
        IsDualGradientBound A y xStar β ∧
        A.HasAdditiveRestrictedEigenvalue 1 1 ∧
        (1 : ℝ) * weightedRho 4 * Matrix.vecL2Norm (Matrix.vecRestrict S β) ≤
          2 * (1 - 1 / 2) ∧
        (weightedRho 4 / (1 / 2 : ℝ) ^ 2) * Matrix.vecL2Norm (Matrix.vecRestrict S β) <
          Matrix.vecL2Norm (xStar - xHat)) := by
  refine ⟨⟨1, ![3, 0, 0], ![2, 1, 1], ![2, 0, 0], 0, {0}, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨1, ![11, 0], ![2, 2], ![10, 0], ![7, 0], ∅, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro z
    simp only [unnormalizedWeightedLassoObj_def, Matrix.one_mulVec, vecL2NormSq_def,
      Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.zero_apply, abs_zero, mul_zero,
      add_zero, sub_zero, Pi.sub_apply]
    have hz0 : (3 - z 0) ^ 2 = z 0 ^ 2 - 6 * z 0 + 9 := by ring
    linarith [hz0, sq_nonneg (z 0), sq_nonneg (0 - z 1), sq_nonneg (0 - z 2),
      le_abs_self (z 0), abs_nonneg (z 0), abs_nonneg (z 1), abs_nonneg (z 2)]
  · intro k
    fin_cases k <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · exact Matrix.isOrthonormalCols_one.hasAdditiveRestrictedEigenvalue (by positivity) le_rfl
  · intro k hk
    fin_cases k <;> simp_all
  · have hrho : weightedRho 4 = 12 := by rw [weightedRho_def]; norm_num
    have hnorm : Matrix.vecL2Norm (Matrix.vecRestrict ({0} : Finset (Fin 3)) ![2, 1, 1]) = 2 := by
      rw [Matrix.vecL2Norm_def, Matrix.vecL2NormSq_vecRestrict, Finset.sum_singleton,
        Real.sqrt_eq_iff_eq_sq (by positivity) zero_le_two]
      norm_num [Matrix.cons_val_zero]
    rw [hrho, hnorm]; norm_num
  · have hrho : weightedRho 4 = 12 := by rw [weightedRho_def]; norm_num
    have hnormS : Matrix.vecL2Norm (Matrix.vecRestrict ({0} : Finset (Fin 3)) ![2, 1, 1]) = 2 := by
      rw [Matrix.vecL2Norm_def, Matrix.vecL2NormSq_vecRestrict, Finset.sum_singleton,
        Real.sqrt_eq_iff_eq_sq (by positivity) zero_le_two]
      norm_num [Matrix.cons_val_zero]
    have hnormErr : Matrix.vecL2Norm ((![2, 0, 0] : Fin 3 → ℝ) - 0) = 2 := by
      rw [Matrix.vecL2Norm_def, vecL2NormSq_def, Fin.sum_univ_three,
        Real.sqrt_eq_iff_eq_sq (by positivity) zero_le_two]
      norm_num
    rw [hrho, hnormS, hnormErr]; norm_num
  · intro z
    simp only [unnormalizedWeightedLassoObj_def, Matrix.one_mulVec, vecL2NormSq_def,
      Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply]
    norm_num
    nlinarith [abs_nonneg (z 0), le_abs_self (z 0), neg_le_abs (z 0), abs_nonneg (z 1),
      sq_nonneg (z 0 - 7), sq_nonneg (z 1)]
  · intro k
    fin_cases k <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · exact Matrix.isOrthonormalCols_one.hasAdditiveRestrictedEigenvalue zero_le_one le_rfl
  · norm_num [Matrix.vecRestrict_empty, Matrix.vecL2Norm_zero]
  · have hnorm : (0 : ℝ) < Matrix.vecL2Norm ((![10, 0] : Fin 2 → ℝ) - ![7, 0]) := by
      rw [Matrix.vecL2Norm_def, vecL2NormSq_def, Fin.sum_univ_two, Real.sqrt_pos]
      norm_num
    simpa [Matrix.vecRestrict_empty, Matrix.vecL2Norm_zero, mul_zero] using hnorm

end Witnesses

end Optimization
