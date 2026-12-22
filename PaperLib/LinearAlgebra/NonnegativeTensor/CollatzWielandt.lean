module

public import PaperLib.LinearAlgebra.NonnegativeTensor.WeakPerron

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Collatz–Wielandt Min-Max Characterization for Nonnegative Order-`r` Hypermatrices

General Collatz–Wielandt variational characterizations of the spectral radius `A.spectralRadius`
for arbitrary (possibly non-symmetric and reducible) entrywise nonnegative order-`r` hypermatrices
`Hypermatrix r V ℝ` (`2 ≤ r`) on finite index sets `V`, following Yang and Yang (2010, Theorem 5.3)
and building on `PaperLib.LinearAlgebra.NonnegativeTensor.WeakPerron` under standard Lean
axioms.

1. **Collatz–Wielandt ratios (`Hypermatrix.collatzMinRatio`, `Hypermatrix.collatzMaxRatio`)**:
   the support-restricted minimum contraction ratio
   `min_{x_i > 0} (contract A x i / x i ^ (r - 1))` on `ℝ^V` (totalized to `0` when no coordinate
   is strictly positive) and the strictly-positive-orthant maximum contraction ratio
   `max_{i ∈ V} (contract A x i / x i ^ (r - 1))`, with positivity, scaling, monotonicity, and
   eigenpair evaluation APIs.
2. **Cleared-denominator coordinate bounds and min-max theorems**:
   sequential positive perturbation (`perturbAllOnes`) and compactness yield both
   `exists_contract_le_spectralRadius_mul_pow` / `collatzMinRatio_le_spectralRadius` on
   `nonnegOrthant V \ {0}` and `exists_spectralRadius_mul_pow_le_contract` /
   `spectralRadius_le_collatzMaxRatio` on `posOrthant V`, together with attainment of
   `A.spectralRadius` as the maximum (`IsGreatest` / `sSup`) of `collatzMinRatio` on
   `nonnegOrthant V \ {0}`, its characterization as the greatest lower bound (`IsGLB` / `sInf`) of
   `collatzMaxRatio` on `posOrthant V`, and general entrywise monotonicity of `spectralRadius` for
   arbitrary nonnegative hypermatrices.
3. **Diagonal formula and concrete `Fin 2` witnesses**:
   exact spectral radius `Finset.univ.sup' _ d` for nonnegative diagonal hypermatrices (`2 ≤ r`),
   explicit strict-gap and boundary-attainment witness `diagonalTensor 3 ![2, 5]`, and
   non-attainment of the `posOrthant` infimum on `finTwoUpperWitness`.

## Main declarations

* `Hypermatrix.collatzMinRatio`, `Hypermatrix.collatzMinRatio_def`,
  `Hypermatrix.collatzMinRatio_le_div_of_pos`, `Hypermatrix.le_collatzMinRatio_iff_of_pos`,
  `Hypermatrix.exists_mem_eq_collatzMinRatio_of_pos`, `Hypermatrix.collatzMinRatio_smul`,
  `Hypermatrix.collatzMinRatio_mono`, `Hypermatrix.collatzMinRatio_eq_of_isEigenvector`.
* `Hypermatrix.collatzMaxRatio`, `Hypermatrix.collatzMaxRatio_def`,
  `Hypermatrix.div_le_collatzMaxRatio_of_mem_posOrthant`,
  `Hypermatrix.collatzMaxRatio_le_iff_of_mem_posOrthant`,
  `Hypermatrix.exists_mem_eq_collatzMaxRatio_of_mem_posOrthant`, `Hypermatrix.collatzMaxRatio_smul`,
  `Hypermatrix.collatzMaxRatio_mono`, `Hypermatrix.collatzMaxRatio_eq_of_isEigenvector`,
  `Hypermatrix.collatzMinRatio_le_collatzMaxRatio`.
* `Hypermatrix.collatzMinRatio_le_spectralRadius`,
  `Hypermatrix.exists_contract_le_spectralRadius_mul_pow`,
  `Hypermatrix.exists_collatzMinRatio_eq_spectralRadius`,
  `Hypermatrix.isGreatest_collatzMinRatio_nonnegOrthant`,
  `Hypermatrix.spectralRadius_eq_sSup_collatzMinRatio`.
* `Hypermatrix.spectralRadius_le_collatzMaxRatio`,
  `Hypermatrix.exists_spectralRadius_mul_pow_le_contract`,
  `Hypermatrix.isGLB_collatzMaxRatio_posOrthant`,
  `Hypermatrix.spectralRadius_eq_sInf_collatzMaxRatio`,
  `Hypermatrix.spectralRadius_mono_of_isNonneg`.
* `Hypermatrix.spectralRadius_diagonalTensor`, `Hypermatrix.spectralRadius_diagonalTensor_fin_two`,
  `Hypermatrix.collatzMinRatio_diagonalTensor_fin_two_gap`,
  `Hypermatrix.finTwoUpperWitness_collatzMaxRatio_pos`.

## References

* Jiang Zhou, Changjiang Bu, *Spectral characterizations of local structures of graphs and
  hypergraphs*, arXiv:2512.00896 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter
open scoped Topology

namespace Hypermatrix

private lemma exists_pos_of_mem_nonnegOrthant_ne_zero {V : Type*} {x : V → ℝ}
    (hx_nn : x ∈ nonnegOrthant V) (hx_ne : x ≠ 0) : ∃ i : V, 0 < x i := by
  by_contra hall
  push Not at hall
  exact hx_ne (funext fun i ↦ le_antisymm (hall i) (hx_nn i))

private lemma prod_le_prod_of_nonneg' {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma contract_mono_vec {r : ℕ} {V : Type*} [Fintype V] {A : Hypermatrix r V ℝ}
    (hNonneg : A.IsNonneg) {x y : V → ℝ} (hx : x ∈ nonnegOrthant V) (hxy : ∀ i, x i ≤ y i)
    (i : V) : contract A x i ≤ contract A y i := by
  cases r with
  | zero => simp
  | succ k =>
    refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_ (hNonneg _)
    exact prod_le_prod_of_nonneg' (fun j _ ↦ hx (m j)) (fun j _ ↦ hxy (m j))

private lemma spectralRadius_eq_zero_of_isEmpty {r : ℕ} {V : Type*} [Fintype V] [IsEmpty V]
    (A : Hypermatrix r V ℝ) : A.spectralRadius = 0 := by
  rw [spectralRadius_def]
  have hS : { t : ℝ | ∃ μ : ℂ, IsEigenvalue (R := ℂ) (toComplex A) μ ∧ t = ‖μ‖ } = ∅ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨μ, ⟨z, hz⟩, _⟩
    exact hz.1 (funext fun i ↦ isEmptyElim i)
  rw [hS, Real.sSup_empty]

/-! ### Section 1: Collatz–Wielandt minimum and maximum ratios -/

section CollatzRatios

/-- Minimum Collatz–Wielandt contraction ratio `min_{x_i > 0} (contract A x i / x i ^ (r - 1))`
for an order-`r` real hypermatrix `A` and vector `x : V → ℝ`, defaulting to `0` when no
coordinate of `x` is strictly positive. -/
noncomputable def collatzMinRatio (r : ℕ) {V : Type*} [Fintype V] (A : Hypermatrix r V ℝ)
    (x : V → ℝ) : ℝ := by
  classical
  exact if h : (Finset.univ.filter (0 < x ·)).Nonempty then
    (Finset.univ.filter (0 < x ·)).inf' h (fun i ↦ contract A x i / x i ^ (r - 1))
  else 0

theorem collatzMinRatio_def (r : ℕ) {V : Type*} [Fintype V] (A : Hypermatrix r V ℝ)
    (x : V → ℝ) :
    collatzMinRatio r A x = by
      classical
      exact if h : (Finset.univ.filter (0 < x ·)).Nonempty then
        (Finset.univ.filter (0 < x ·)).inf' h (fun i ↦ contract A x i / x i ^ (r - 1))
      else 0 := by rfl

/-- On any coordinate `i` with `0 < x i`, `collatzMinRatio r A x` is bounded above by
`contract A x i / x i ^ (r - 1)`. -/
theorem collatzMinRatio_le_div_of_pos {r : ℕ} {V : Type*} [Fintype V] (A : Hypermatrix r V ℝ)
    {x : V → ℝ} {i : V} (hi : 0 < x i) :
    collatzMinRatio r A x ≤ contract A x i / x i ^ (r - 1) := by
  classical
  rw [collatzMinRatio_def]
  have hi_mem : i ∈ Finset.univ.filter (0 < x ·) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  split_ifs with hne
  · exact Finset.inf'_le _ hi_mem
  · exact absurd ⟨i, hi_mem⟩ hne

/-- Characterization of lower bounds on `collatzMinRatio r A x` when `x` has at least one
strictly positive coordinate. -/
theorem le_collatzMinRatio_iff_of_pos {r : ℕ} {V : Type*} [Fintype V] {A : Hypermatrix r V ℝ}
    {x : V → ℝ} {c : ℝ} (hx : ∃ i : V, 0 < x i) :
    c ≤ collatzMinRatio r A x ↔ ∀ i : V, 0 < x i → c ≤ contract A x i / x i ^ (r - 1) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hx
  have hne : (Finset.univ.filter (0 < x ·)).Nonempty :=
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  rw [collatzMinRatio_def]
  split_ifs
  rw [Finset.le_inf'_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Characterization of lower bounds on `collatzMinRatio r A x` on the strictly positive
orthant. -/
theorem le_collatzMinRatio_iff_of_mem_posOrthant {r : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    {A : Hypermatrix r V ℝ} {x : V → ℝ} {c : ℝ} (hx : x ∈ posOrthant V) :
    c ≤ collatzMinRatio r A x ↔ ∀ i : V, c ≤ contract A x i / x i ^ (r - 1) := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty V)
  rw [le_collatzMinRatio_iff_of_pos ⟨i₀, hx i₀⟩]
  exact ⟨fun h i ↦ h i (hx i), fun h i _ ↦ h i⟩

/-- When `x` has at least one strictly positive coordinate, `collatzMinRatio r A x` is attained
at some coordinate `i` with `0 < x i`. -/
theorem exists_mem_eq_collatzMinRatio_of_pos {r : ℕ} {V : Type*} [Fintype V]
    (A : Hypermatrix r V ℝ) {x : V → ℝ} (hx : ∃ i : V, 0 < x i) :
    ∃ i : V, 0 < x i ∧ collatzMinRatio r A x = contract A x i / x i ^ (r - 1) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hx
  have hne : (Finset.univ.filter (0 < x ·)).Nonempty :=
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  rw [collatzMinRatio_def]
  split_ifs
  obtain ⟨i, hi_mem, hi_eq⟩ :=
    Finset.exists_mem_eq_inf' hne (fun i ↦ contract A x i / x i ^ (r - 1))
  exact ⟨i, (Finset.mem_filter.mp hi_mem).2, hi_eq⟩

/-- When every coordinate of `x` is nonpositive, `collatzMinRatio r A x = 0`. -/
theorem collatzMinRatio_eq_zero_of_forall_nonpos {r : ℕ} {V : Type*} [Fintype V]
    (A : Hypermatrix r V ℝ) {x : V → ℝ} (hx : ∀ i : V, x i ≤ 0) :
    collatzMinRatio r A x = 0 := by
  classical
  rw [collatzMinRatio_def]
  split_ifs with hne
  · obtain ⟨i, hi⟩ := hne
    linarith [(Finset.mem_filter.mp hi).2, hx i]
  · rfl

@[simp] theorem collatzMinRatio_zero_right (r : ℕ) {V : Type*} [Fintype V]
    (A : Hypermatrix r V ℝ) : collatzMinRatio r A 0 = 0 :=
  collatzMinRatio_eq_zero_of_forall_nonpos A fun _ ↦ le_rfl

@[simp] theorem collatzMinRatio_zero_left (r : ℕ) {V : Type*} [Fintype V] (x : V → ℝ) :
    collatzMinRatio r (0 : Hypermatrix r V ℝ) x = 0 := by
  by_cases hx : ∃ i : V, 0 < x i
  · obtain ⟨i, _, heq⟩ := exists_mem_eq_collatzMinRatio_of_pos (0 : Hypermatrix r V ℝ) hx
    simpa using heq
  · push Not at hx
    exact collatzMinRatio_eq_zero_of_forall_nonpos 0 hx

/-- For entrywise nonnegative `A` and `x ∈ nonnegOrthant V`, `0 ≤ collatzMinRatio r A x`. -/
theorem collatzMinRatio_nonneg {r : ℕ} {V : Type*} [Fintype V] {A : Hypermatrix r V ℝ}
    (hNonneg : A.IsNonneg) {x : V → ℝ} (hx : x ∈ nonnegOrthant V) :
    0 ≤ collatzMinRatio r A x := by
  by_cases hpos : ∃ i : V, 0 < x i
  · exact (le_collatzMinRatio_iff_of_pos hpos).mpr fun i hi ↦
      div_nonneg (contract_nonneg hNonneg hx i) (pow_nonneg hi.le _)
  · push Not at hpos
    rw [collatzMinRatio_eq_zero_of_forall_nonpos A hpos]

/-- Positive homogeneity (degree `0`) of `collatzMinRatio` under positive scalar multiplication. -/
theorem collatzMinRatio_smul {r : ℕ} {V : Type*} [Fintype V] (A : Hypermatrix r V ℝ)
    {c : ℝ} (hc : 0 < c) (x : V → ℝ) :
    collatzMinRatio r A (c • x) = collatzMinRatio r A x := by
  cases r with
  | zero =>
    by_cases hx : ∃ i : V, 0 < x i
    · obtain ⟨i, hi, heq⟩ := exists_mem_eq_collatzMinRatio_of_pos A hx
      have hcx : ∃ j : V, 0 < (c • x) j := ⟨i, mul_pos hc hi⟩
      obtain ⟨j, _, heq'⟩ := exists_mem_eq_collatzMinRatio_of_pos A hcx
      simp only [contract_zero_order, Pi.zero_apply, zero_div] at heq heq'
      rw [heq, heq']
    · push Not at hx
      rw [collatzMinRatio_eq_zero_of_forall_nonpos A hx,
        collatzMinRatio_eq_zero_of_forall_nonpos A (x := c • x) fun i ↦
          mul_nonpos_of_nonneg_of_nonpos hc.le (hx i)]
  | succ k =>
    by_cases hx : ∃ i : V, 0 < x i
    · have hcx : ∃ i : V, 0 < (c • x) i := by
        obtain ⟨i, hi⟩ := hx; exact ⟨i, mul_pos hc hi⟩
      apply le_antisymm
      · refine (le_collatzMinRatio_iff_of_pos hx).mpr fun i hi ↦ ?_
        have hci : 0 < (c • x) i := mul_pos hc hi
        have hdiv := collatzMinRatio_le_div_of_pos A hci
        have heq : contract A (c • x) i / (c • x) i ^ (k + 1 - 1) =
            contract A x i / x i ^ (k + 1 - 1) := by
          rw [contract_smul_right (Nat.succ_pos k)]
          simp only [Nat.add_sub_cancel, Pi.smul_apply, smul_eq_mul, mul_pow]
          exact mul_div_mul_left _ _ (pow_ne_zero k hc.ne')
        exact hdiv.trans_eq heq
      · refine (le_collatzMinRatio_iff_of_pos hcx).mpr fun i hci ↦ ?_
        have hi : 0 < x i := pos_of_mul_pos_right hci hc.le
        have hdiv := collatzMinRatio_le_div_of_pos A hi
        have heq : contract A (c • x) i / (c • x) i ^ (k + 1 - 1) =
            contract A x i / x i ^ (k + 1 - 1) := by
          rw [contract_smul_right (Nat.succ_pos k)]
          simp only [Nat.add_sub_cancel, Pi.smul_apply, smul_eq_mul, mul_pow]
          exact mul_div_mul_left _ _ (pow_ne_zero k hc.ne')
        exact hdiv.trans_eq heq.symm
    · push Not at hx
      rw [collatzMinRatio_eq_zero_of_forall_nonpos A hx,
        collatzMinRatio_eq_zero_of_forall_nonpos A (x := c • x) fun i ↦
          mul_nonpos_of_nonneg_of_nonpos hc.le (hx i)]

/-- Entrywise monotonicity of `collatzMinRatio` in `A` on `nonnegOrthant V`. -/
theorem collatzMinRatio_mono {r : ℕ} {V : Type*} [Fintype V] {A B : Hypermatrix r V ℝ}
    (hAB : ∀ m : Fin r → V, A m ≤ B m) {x : V → ℝ} (hx : x ∈ nonnegOrthant V) :
    collatzMinRatio r A x ≤ collatzMinRatio r B x := by
  by_cases hpos : ∃ i : V, 0 < x i
  · refine (le_collatzMinRatio_iff_of_pos hpos).mpr fun i hi ↦ ?_
    exact (collatzMinRatio_le_div_of_pos A hi).trans
      (div_le_div_of_nonneg_right (contract_mono hAB hx i) (pow_nonneg hi.le _))
  · push Not at hpos
    rw [collatzMinRatio_eq_zero_of_forall_nonpos A hpos,
      collatzMinRatio_eq_zero_of_forall_nonpos B hpos]

/-- On any eigenvector `x` having at least one strictly positive coordinate,
`collatzMinRatio r A x` equals the eigenvalue `μ`. -/
theorem collatzMinRatio_eq_of_isEigenvector {r : ℕ} {V : Type*} [Fintype V]
    {A : Hypermatrix r V ℝ} {μ : ℝ} {x : V → ℝ} (hx : A.IsEigenvector μ x)
    (hx_pos : ∃ i : V, 0 < x i) : collatzMinRatio r A x = μ := by
  obtain ⟨i, hi, heq⟩ := exists_mem_eq_collatzMinRatio_of_pos A hx_pos
  have hcon : contract A x i = μ * x i ^ (r - 1) := by
    simpa [Pi.smul_apply, smul_eq_mul, powVec_apply] using congrFun hx.2 i
  rw [heq, hcon, mul_div_cancel_right₀ _ (pow_ne_zero (r - 1) hi.ne')]

/-- Maximum Collatz–Wielandt contraction ratio `max_{i ∈ V} (contract A x i / x i ^ (r - 1))`
for `x ∈ posOrthant V` and nonempty `V`, defaulting to `0` otherwise. -/
noncomputable def collatzMaxRatio (r : ℕ) {V : Type*} [Fintype V] (A : Hypermatrix r V ℝ)
    (x : V → ℝ) : ℝ := by
  classical
  exact if h : (Finset.univ : Finset V).Nonempty ∧ ∀ i : V, 0 < x i then
    Finset.univ.sup' h.1 (fun i ↦ contract A x i / x i ^ (r - 1))
  else 0

theorem collatzMaxRatio_def (r : ℕ) {V : Type*} [Fintype V] (A : Hypermatrix r V ℝ)
    (x : V → ℝ) :
    collatzMaxRatio r A x = by
      classical
      exact if h : (Finset.univ : Finset V).Nonempty ∧ ∀ i : V, 0 < x i then
        Finset.univ.sup' h.1 (fun i ↦ contract A x i / x i ^ (r - 1))
      else 0 := by rfl

private lemma collatzMaxRatio_eq_zero_of_not_nonempty {r : ℕ} {V : Type*} [Fintype V]
    (hV : ¬ Nonempty V) (A : Hypermatrix r V ℝ) (x : V → ℝ) :
    collatzMaxRatio r A x = 0 := by
  classical
  rw [collatzMaxRatio_def]
  split_ifs with h
  · exact absurd ⟨h.1.choose⟩ hV
  · rfl

/-- For `x ∈ posOrthant V`, `contract A x i / x i ^ (r - 1) ≤ collatzMaxRatio r A x` for every
coordinate `i : V`. -/
theorem div_le_collatzMaxRatio_of_mem_posOrthant {r : ℕ} {V : Type*} [Fintype V]
    (A : Hypermatrix r V ℝ) {x : V → ℝ} (hx : x ∈ posOrthant V) (i : V) :
    contract A x i / x i ^ (r - 1) ≤ collatzMaxRatio r A x := by
  classical
  rw [collatzMaxRatio_def]
  split_ifs with h
  · exact Finset.le_sup' (fun j ↦ contract A x j / x j ^ (r - 1)) (Finset.mem_univ i)
  · exact absurd ⟨⟨i, Finset.mem_univ i⟩, hx⟩ h

/-- Characterization of upper bounds on `collatzMaxRatio r A x` on `posOrthant V`. -/
theorem collatzMaxRatio_le_iff_of_mem_posOrthant {r : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    {A : Hypermatrix r V ℝ} {x : V → ℝ} {c : ℝ} (hx : x ∈ posOrthant V) :
    collatzMaxRatio r A x ≤ c ↔ ∀ i : V, contract A x i / x i ^ (r - 1) ≤ c := by
  classical
  rw [collatzMaxRatio_def]
  split_ifs with h
  · rw [Finset.sup'_le_iff]; simp
  · exact absurd ⟨Finset.univ_nonempty, hx⟩ h

/-- For nonempty `V` and `x ∈ posOrthant V`, `collatzMaxRatio r A x` is attained at some
coordinate `i : V`. -/
theorem exists_mem_eq_collatzMaxRatio_of_mem_posOrthant {r : ℕ} {V : Type*} [Fintype V]
    [Nonempty V] (A : Hypermatrix r V ℝ) {x : V → ℝ} (hx : x ∈ posOrthant V) :
    ∃ i : V, collatzMaxRatio r A x = contract A x i / x i ^ (r - 1) := by
  classical
  rw [collatzMaxRatio_def]
  split_ifs with h
  · obtain ⟨i, _, hi_eq⟩ :=
      Finset.exists_mem_eq_sup' h.1 (fun i ↦ contract A x i / x i ^ (r - 1))
    exact ⟨i, hi_eq⟩
  · exact absurd ⟨Finset.univ_nonempty, hx⟩ h

@[simp] theorem collatzMaxRatio_zero_right (r : ℕ) {V : Type*} [Fintype V]
    (A : Hypermatrix r V ℝ) : collatzMaxRatio r A 0 = 0 := by
  classical
  rw [collatzMaxRatio_def]
  split_ifs with h
  · obtain ⟨i, _⟩ := h.1
    exact absurd (h.2 i) (lt_irrefl 0)
  · rfl

@[simp] theorem collatzMaxRatio_zero_left (r : ℕ) {V : Type*} [Fintype V] (x : V → ℝ) :
    collatzMaxRatio r (0 : Hypermatrix r V ℝ) x = 0 := by
  classical
  rw [collatzMaxRatio_def]
  split_ifs with h
  · obtain ⟨i, _, heq⟩ :=
      Finset.exists_mem_eq_sup' h.1 (fun j ↦ contract (0 : Hypermatrix r V ℝ) x j / x j ^ (r - 1))
    exact heq.trans (by simp)
  · rfl

/-- For entrywise nonnegative `A` and `x ∈ nonnegOrthant V`, `0 ≤ collatzMaxRatio r A x`. -/
theorem collatzMaxRatio_nonneg {r : ℕ} {V : Type*} [Fintype V] {A : Hypermatrix r V ℝ}
    (hNonneg : A.IsNonneg) {x : V → ℝ} (hx : x ∈ nonnegOrthant V) :
    0 ≤ collatzMaxRatio r A x := by
  classical
  rw [collatzMaxRatio_def]
  split_ifs with h
  · obtain ⟨i, hi⟩ := h.1
    exact le_trans (div_nonneg (contract_nonneg hNonneg hx i) (pow_nonneg (h.2 i).le _))
      (Finset.le_sup' (fun j ↦ contract A x j / x j ^ (r - 1)) hi)
  · exact le_rfl

/-- Positive homogeneity (degree `0`) of `collatzMaxRatio` under positive scalar multiplication. -/
theorem collatzMaxRatio_smul {r : ℕ} {V : Type*} [Fintype V] (A : Hypermatrix r V ℝ)
    {c : ℝ} (hc : 0 < c) (x : V → ℝ) :
    collatzMaxRatio r A (c • x) = collatzMaxRatio r A x := by
  classical
  by_cases hV : Nonempty V
  · by_cases hx : x ∈ posOrthant V
    · have hcx : c • x ∈ posOrthant V := fun i ↦ mul_pos hc (hx i)
      cases r with
      | zero =>
        obtain ⟨i, hi⟩ := exists_mem_eq_collatzMaxRatio_of_mem_posOrthant A hx
        obtain ⟨j, hj⟩ := exists_mem_eq_collatzMaxRatio_of_mem_posOrthant A hcx
        simp only [contract_zero_order, Pi.zero_apply, zero_div] at hi hj
        rw [hi, hj]
      | succ k =>
        apply le_antisymm
        · refine (collatzMaxRatio_le_iff_of_mem_posOrthant hcx).mpr fun i ↦ ?_
          have heq : contract A (c • x) i / (c • x) i ^ (k + 1 - 1) =
              contract A x i / x i ^ (k + 1 - 1) := by
            rw [contract_smul_right (Nat.succ_pos k)]
            simp only [Nat.add_sub_cancel, Pi.smul_apply, smul_eq_mul, mul_pow]
            exact mul_div_mul_left _ _ (pow_ne_zero k hc.ne')
          exact heq.symm ▸ div_le_collatzMaxRatio_of_mem_posOrthant A hx i
        · refine (collatzMaxRatio_le_iff_of_mem_posOrthant hx).mpr fun i ↦ ?_
          have heq : contract A (c • x) i / (c • x) i ^ (k + 1 - 1) =
              contract A x i / x i ^ (k + 1 - 1) := by
            rw [contract_smul_right (Nat.succ_pos k)]
            simp only [Nat.add_sub_cancel, Pi.smul_apply, smul_eq_mul, mul_pow]
            exact mul_div_mul_left _ _ (pow_ne_zero k hc.ne')
          exact heq ▸ div_le_collatzMaxRatio_of_mem_posOrthant A hcx i
    · have hncx : ¬ (c • x ∈ posOrthant V) := fun h ↦
        hx fun i ↦ pos_of_mul_pos_right (h i) hc.le
      have hL : collatzMaxRatio r A (c • x) = 0 := by
        rw [collatzMaxRatio_def]
        split_ifs with h
        · exact absurd h.2 hncx
        · rfl
      have hR : collatzMaxRatio r A x = 0 := by
        rw [collatzMaxRatio_def]
        split_ifs with h
        · exact absurd h.2 hx
        · rfl
      rw [hL, hR]
  · rw [collatzMaxRatio_eq_zero_of_not_nonempty hV, collatzMaxRatio_eq_zero_of_not_nonempty hV]

/-- Entrywise monotonicity of `collatzMaxRatio` in `A` on `posOrthant V`. -/
theorem collatzMaxRatio_mono {r : ℕ} {V : Type*} [Fintype V] {A B : Hypermatrix r V ℝ}
    (hAB : ∀ m : Fin r → V, A m ≤ B m) {x : V → ℝ} (hx : x ∈ posOrthant V) :
    collatzMaxRatio r A x ≤ collatzMaxRatio r B x := by
  by_cases hV : Nonempty V
  · refine (collatzMaxRatio_le_iff_of_mem_posOrthant hx).mpr fun i ↦ ?_
    exact (div_le_div_of_nonneg_right (contract_mono hAB (posOrthant_subset_nonnegOrthant V hx) i)
      (pow_nonneg (hx i).le _)).trans (div_le_collatzMaxRatio_of_mem_posOrthant B hx i)
  · rw [collatzMaxRatio_eq_zero_of_not_nonempty hV, collatzMaxRatio_eq_zero_of_not_nonempty hV]

/-- On any strictly positive eigenvector `x ∈ posOrthant V`, `collatzMaxRatio r A x` equals the
eigenvalue `μ`. -/
theorem collatzMaxRatio_eq_of_isEigenvector {r : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    {A : Hypermatrix r V ℝ} {μ : ℝ} {x : V → ℝ} (hx : A.IsEigenvector μ x)
    (hx_pos : x ∈ posOrthant V) : collatzMaxRatio r A x = μ := by
  obtain ⟨i, heq⟩ := exists_mem_eq_collatzMaxRatio_of_mem_posOrthant A hx_pos
  have hcon : contract A x i = μ * x i ^ (r - 1) := by
    simpa [Pi.smul_apply, smul_eq_mul, powVec_apply] using congrFun hx.2 i
  rw [heq, hcon, mul_div_cancel_right₀ _ (pow_ne_zero (r - 1) (hx_pos i).ne')]

/-- On `posOrthant V`, `collatzMinRatio r A x ≤ collatzMaxRatio r A x`. -/
theorem collatzMinRatio_le_collatzMaxRatio {r : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    (A : Hypermatrix r V ℝ) {x : V → ℝ} (hx : x ∈ posOrthant V) :
    collatzMinRatio r A x ≤ collatzMaxRatio r A x := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty V)
  exact (collatzMinRatio_le_div_of_pos A (hx i₀)).trans
    (div_le_collatzMaxRatio_of_mem_posOrthant A hx i₀)

end CollatzRatios

/-! ### Section 2: Perturbation compactness and Collatz–Wielandt min-max characterizations -/

section MinMaxCharacterization

private lemma spectralRadius_le_of_le_of_isEigenvector_of_mem_posOrthant {r : ℕ} {V : Type*}
    [Fintype V] (hr : 1 ≤ r) {A B : Hypermatrix r V ℝ} (hANonneg : A.IsNonneg)
    (hAB : ∀ m : Fin r → V, A m ≤ B m) {y : V → ℝ} (hy_pos : y ∈ posOrthant V) {μ : ℝ}
    (hy : B.IsEigenvector μ y) : A.spectralRadius ≤ μ := by
  have hBNonneg : B.IsNonneg := fun m ↦ (hANonneg m).trans (hAB m)
  have hμ_nonneg : 0 ≤ μ := by
    obtain ⟨i₀, _⟩ := exists_pos_of_mem_nonnegOrthant_ne_zero
      (posOrthant_subset_nonnegOrthant V hy_pos) hy.1
    have hcon : 0 ≤ contract B y i₀ := contract_nonneg hBNonneg (fun i ↦ (hy_pos i).le) i₀
    have heq : contract B y i₀ = μ * y i₀ ^ (r - 1) := by
      simpa [Pi.smul_apply, smul_eq_mul, powVec_apply] using congrFun hy.2 i₀
    exact nonneg_of_mul_nonneg_left (heq ▸ hcon) (pow_pos (hy_pos i₀) _)
  rw [spectralRadius_def]
  by_cases hS : ({ t : ℝ | ∃ ν : ℂ, IsEigenvalue (R := ℂ) (toComplex A) ν ∧ t = ‖ν‖ }).Nonempty
  · refine csSup_le hS ?_
    rintro _ ⟨ν, ⟨z, hz⟩, rfl⟩
    let a : V → ℝ := fun i ↦ ‖z i‖
    have ha_ne : a ≠ 0 := fun h0 ↦ hz.1 (funext fun i ↦ norm_eq_zero.mp (congrFun h0 i))
    have hsup : ∀ i : V, ‖ν‖ * a i ^ (r - 1) ≤ contract B a i := by
      intro i
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
      have heq := congrFun hz.2 i
      simp only [Nat.add_sub_cancel, contract_apply_succ, toComplex_apply, Pi.smul_apply,
        smul_eq_mul, powVec_apply] at heq ⊢
      calc ‖ν‖ * a i ^ k = ‖ν * z i ^ k‖ := by rw [norm_mul, norm_pow]
        _ = ‖∑ m : Fin k → V, (A (Fin.cons i m) : ℂ) * ∏ j : Fin k, z (m j)‖ := by rw [heq]
        _ ≤ ∑ m : Fin k → V, ‖(A (Fin.cons i m) : ℂ) * ∏ j : Fin k, z (m j)‖ := norm_sum_le _ _
        _ = ∑ m : Fin k → V, A (Fin.cons i m) * ∏ j : Fin k, a (m j) :=
            Finset.sum_congr rfl fun m _ ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hANonneg _),
                norm_prod]
        _ ≤ ∑ m : Fin k → V, B (Fin.cons i m) * ∏ j : Fin k, a (m j) :=
            Finset.sum_le_sum fun m _ ↦
              mul_le_mul_of_nonneg_right (hAB _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    exact ge_of_isEigenvector_of_le_contract_of_mem_posOrthant hr hBNonneg hy_pos hy
      (fun i ↦ norm_nonneg (z i)) ha_ne hsup
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Real.sSup_empty]
    exact hμ_nonneg

private lemma exists_seq_perturbAllOnes_tendsto_spectralRadius {r : ℕ} {V : Type*} [Fintype V]
    [Nonempty V] (hr : 2 ≤ r) {A : Hypermatrix r V ℝ} (hNonneg : A.IsNonneg) :
    ∃ (yseq : ℕ → V → ℝ) (μseq : ℕ → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (fun k ↦ μseq (φ k)) atTop (𝓝 A.spectralRadius) ∧
      ∀ n : ℕ, yseq n ∈ unitSphereNonneg r V ∧ yseq n ∈ posOrthant V ∧
        0 < μseq n ∧ (perturbAllOnes A (((n : ℝ) + 1)⁻¹)).IsEigenvector (μseq n) (yseq n) := by
  let eps : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have heps_pos : ∀ n : ℕ, 0 < eps n := fun n ↦ by positivity
  have heps_le : ∀ n : ℕ, eps n ≤ 1 := fun n ↦ inv_le_one_of_one_le₀ (by linarith)
  have hstep : ∀ n : ℕ, ∃ y ∈ unitSphereNonneg r V,
      y ∈ posOrthant V ∧ ∃ μ : ℝ, 0 < μ ∧ (perturbAllOnes A (eps n)).IsEigenvector μ y :=
    fun n ↦ exists_isEigenvector_unitSphereNonneg_posOrthant_of_pos hr
      (perturbAllOnes_pos hNonneg (heps_pos n))
  choose yseq hy_sph hy_pos μseq hμ_pos hy_eig using hstep
  let M : ℝ := ∑ m : Fin r → V, (A m + 1)
  have hμ_le : ∀ n : ℕ, μseq n ≤ M := fun n ↦ by
    have hnorm := norm_le_sum_abs_of_isEigenvector_toComplex (by omega : 1 ≤ r) (hy_eig n).toComplex
    have hle : |μseq n| ≤ ∑ m : Fin r → V, |perturbAllOnes A (eps n) m| := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hnorm
    refine (le_abs_self (μseq n)).trans (hle.trans (Finset.sum_le_sum fun m _ ↦ ?_))
    rw [perturbAllOnes_apply, abs_of_nonneg (add_nonneg (hNonneg m) (heps_pos n).le)]
    linarith [heps_le n]
  have hρ_le : ∀ n : ℕ, A.spectralRadius ≤ μseq n := fun n ↦
    spectralRadius_le_of_le_of_isEigenvector_of_mem_posOrthant (by omega) hNonneg
      (fun m ↦ by rw [perturbAllOnes_apply]; linarith [heps_pos n]) (hy_pos n) (hy_eig n)
  have hK : IsCompact ((Set.Icc 0 M) ×ˢ unitSphereNonneg r V) :=
    isCompact_Icc.prod (isCompact_unitSphereNonneg (by omega) V)
  obtain ⟨⟨μ, y⟩, ⟨_, hy_mem⟩, φ, hφ_mono, hlim⟩ := hK.tendsto_subseq
    (x := fun n ↦ (μseq n, yseq n)) fun n ↦ ⟨⟨(hμ_pos n).le, hμ_le n⟩, hy_sph n⟩
  have hlim_μ : Tendsto (fun k ↦ μseq (φ k)) atTop (𝓝 μ) :=
    continuous_fst.continuousAt.tendsto.comp hlim
  have hlim_y : Tendsto (fun k ↦ yseq (φ k)) atTop (𝓝 y) :=
    continuous_snd.continuousAt.tendsto.comp hlim
  have heps_lim : Tendsto (fun k ↦ eps (φ k)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1
      tendsto_natCast_atTop_atTop)).comp hφ_mono.tendsto_atTop
  have heig : A.IsEigenvector μ y := by
    refine ⟨ne_zero_of_mem_unitSphereNonneg (by omega) hy_mem, funext fun i ↦ ?_⟩
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ r)
    have hL : Tendsto (fun k ↦ contract (perturbAllOnes A (eps (φ k))) (yseq (φ k)) i)
        atTop (𝓝 (contract A y i)) := by
      simp only [contract_apply_succ, perturbAllOnes_apply]
      refine tendsto_finsetSum _ fun m _ ↦ ?_
      have hcoef : Tendsto (fun k ↦ A (Fin.cons i m) + eps (φ k))
          atTop (𝓝 (A (Fin.cons i m))) := by simpa using tendsto_const_nhds.add heps_lim
      exact hcoef.mul (tendsto_finsetProd _ fun j _ ↦
        (continuous_apply (m j)).continuousAt.tendsto.comp hlim_y)
    have hR : Tendsto (fun k ↦ μseq (φ k) * yseq (φ k) i ^ r') atTop (𝓝 (μ * y i ^ r')) :=
      hlim_μ.mul (((continuous_apply i).continuousAt.tendsto.comp hlim_y).pow r')
    have heq_seq : (fun k ↦ contract (perturbAllOnes A (eps (φ k))) (yseq (φ k)) i) =
        fun k ↦ μseq (φ k) * yseq (φ k) i ^ r' := funext fun k ↦ by
      simpa [contract_apply_succ, Pi.smul_apply, smul_eq_mul, powVec_apply] using
        congrFun (hy_eig (φ k)).2 i
    rw [heq_seq] at hL
    simpa [Pi.smul_apply, smul_eq_mul, powVec_apply] using tendsto_nhds_unique hL hR
  have hμ_eq : μ = A.spectralRadius := le_antisymm
    ((le_abs_self μ).trans (abs_le_spectralRadius (by omega) heig.isEigenvalue))
    (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim_μ fun k ↦ hρ_le (φ k))
  exact ⟨yseq, μseq, φ, hφ_mono, hμ_eq ▸ hlim_μ,
    fun n ↦ ⟨hy_sph n, hy_pos n, hμ_pos n, hy_eig n⟩⟩

/-- **Collatz–Wielandt lower spectral bound**: for every entrywise nonnegative order-`r`
hypermatrix (`2 ≤ r`) and nonzero `x ∈ nonnegOrthant V`, `collatzMinRatio r A x ≤ A.spectralRadius`.
-/
theorem collatzMinRatio_le_spectralRadius {r : ℕ} {V : Type*} [Fintype V] (hr : 2 ≤ r)
    {A : Hypermatrix r V ℝ} (hNonneg : A.IsNonneg) {x : V → ℝ}
    (hx_nn : x ∈ nonnegOrthant V) (hx_ne : x ≠ 0) :
    collatzMinRatio r A x ≤ A.spectralRadius := by
  obtain ⟨i₁, hi₁⟩ := exists_pos_of_mem_nonnegOrthant_ne_zero hx_nn hx_ne
  have hV : Nonempty V := ⟨i₁⟩
  obtain ⟨yseq, μseq, φ, _, hlim_μ, hprop⟩ :=
    exists_seq_perturbAllOnes_tendsto_spectralRadius hr hNonneg
  have hle_seq : ∀ n : ℕ, collatzMinRatio r A x ≤ μseq n := fun n ↦ by
    obtain ⟨_, hy_pos, hμ_pos, hy_eig⟩ := hprop n
    obtain ⟨i₀, -, hmax⟩ :=
      Finset.exists_max_image Finset.univ (fun i ↦ x i / yseq n i) ⟨i₁, Finset.mem_univ i₁⟩
    let c : ℝ := x i₀ / yseq n i₀
    have hc_pos : 0 < c :=
      lt_of_lt_of_le (div_pos hi₁ (hy_pos i₁)) (hmax i₁ (Finset.mem_univ i₁))
    have hxi₀_pos : 0 < x i₀ := by
      have heq : x i₀ = c * yseq n i₀ := (div_mul_cancel₀ (x i₀) (hy_pos i₀).ne').symm
      rw [heq]
      exact mul_pos hc_pos (hy_pos i₀)
    have hle : ∀ j : V, x j ≤ c * yseq n j := fun j ↦
      (div_le_iff₀ (hy_pos j)).mp (hmax j (Finset.mem_univ j))
    have hcon_le : contract A x i₀ ≤ μseq n * x i₀ ^ (r - 1) := by
      have heps_pos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      calc contract A x i₀
          ≤ contract A (c • yseq n) i₀ := contract_mono_vec hNonneg hx_nn hle i₀
        _ ≤ contract (perturbAllOnes A (((n : ℝ) + 1)⁻¹)) (c • yseq n) i₀ :=
            contract_mono (fun m ↦ by rw [perturbAllOnes_apply]; linarith [heps_pos])
              (fun j ↦ mul_nonneg hc_pos.le (hy_pos j).le) i₀
        _ = c ^ (r - 1) * contract (perturbAllOnes A (((n : ℝ) + 1)⁻¹)) (yseq n) i₀ := by
            rw [contract_smul_right (by omega)]; rfl
        _ = c ^ (r - 1) * (μseq n * yseq n i₀ ^ (r - 1)) := by rw [congrFun hy_eig.2 i₀]; rfl
        _ = μseq n * (c * yseq n i₀) ^ (r - 1) := by rw [mul_pow]; ring
        _ = μseq n * x i₀ ^ (r - 1) := by rw [div_mul_cancel₀ _ (hy_pos i₀).ne']
    exact (collatzMinRatio_le_div_of_pos A hxi₀_pos).trans
      ((div_le_iff₀ (pow_pos hxi₀_pos _)).mpr hcon_le)
  exact ge_of_tendsto hlim_μ (Eventually.of_forall fun k ↦ hle_seq (φ k))

/-- **Cleared-denominator Collatz–Wielandt coordinate witness**: for every entrywise nonnegative
order-`r` hypermatrix (`2 ≤ r`) and nonzero `x ∈ nonnegOrthant V`, there exists a coordinate `i`
with `0 < x i` and `contract A x i ≤ A.spectralRadius * x i ^ (r - 1)`. -/
theorem exists_contract_le_spectralRadius_mul_pow {r : ℕ} {V : Type*} [Fintype V] (hr : 2 ≤ r)
    {A : Hypermatrix r V ℝ} (hNonneg : A.IsNonneg) {x : V → ℝ}
    (hx_nn : x ∈ nonnegOrthant V) (hx_ne : x ≠ 0) :
    ∃ i : V, 0 < x i ∧ contract A x i ≤ A.spectralRadius * x i ^ (r - 1) := by
  obtain ⟨i₀, hi₀_pos, hi₀_eq⟩ :=
    exists_mem_eq_collatzMinRatio_of_pos A (exists_pos_of_mem_nonnegOrthant_ne_zero hx_nn hx_ne)
  have hle := (collatzMinRatio_le_spectralRadius hr hNonneg hx_nn hx_ne)
  rw [hi₀_eq] at hle
  exact ⟨i₀, hi₀_pos, (div_le_iff₀ (pow_pos hi₀_pos _)).mp hle⟩

/-- **Attainment of the Collatz–Wielandt maximum**: for every entrywise nonnegative order-`r`
hypermatrix (`2 ≤ r`) on nonempty finite `V`, there exists nonzero `x ∈ nonnegOrthant V` with
`collatzMinRatio r A x = A.spectralRadius`. -/
theorem exists_collatzMinRatio_eq_spectralRadius {r : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    (hr : 2 ≤ r) {A : Hypermatrix r V ℝ} (hNonneg : A.IsNonneg) :
    ∃ x ∈ nonnegOrthant V, x ≠ 0 ∧ collatzMinRatio r A x = A.spectralRadius := by
  obtain ⟨x, hx_sph, hx_eig⟩ :=
    exists_isEigenvector_spectralRadius_unitSphereNonneg_of_isNonneg hr hNonneg
  have hx_ne : x ≠ 0 := ne_zero_of_mem_unitSphereNonneg (by omega) hx_sph
  exact ⟨x, hx_sph.1, hx_ne, collatzMinRatio_eq_of_isEigenvector hx_eig
    (exists_pos_of_mem_nonnegOrthant_ne_zero hx_sph.1 hx_ne)⟩

/-- **Collatz–Wielandt max-min theorem (`IsGreatest`)**: for every entrywise nonnegative order-`r`
hypermatrix (`2 ≤ r`) on nonempty finite `V`, `A.spectralRadius` is the greatest value of
`collatzMinRatio r A x` as `x` ranges over `nonnegOrthant V \ {0}`. -/
theorem isGreatest_collatzMinRatio_nonnegOrthant {r : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    (hr : 2 ≤ r) {A : Hypermatrix r V ℝ} (hNonneg : A.IsNonneg) :
    IsGreatest { t : ℝ | ∃ x ∈ nonnegOrthant V, x ≠ 0 ∧ t = collatzMinRatio r A x }
      A.spectralRadius := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx_nn, hx_ne, hx_eq⟩ := exists_collatzMinRatio_eq_spectralRadius hr hNonneg
    exact ⟨x, hx_nn, hx_ne, hx_eq.symm⟩
  · rintro _ ⟨x, hx_nn, hx_ne, rfl⟩
    exact collatzMinRatio_le_spectralRadius hr hNonneg hx_nn hx_ne

/-- **Collatz–Wielandt supremum formula**: for every entrywise nonnegative order-`r` hypermatrix
(`2 ≤ r`) on nonempty finite `V`,
`A.spectralRadius = sSup { t : ℝ | ∃ x ∈ nonnegOrthant V, x ≠ 0 ∧ t = collatzMinRatio r A x }`. -/
theorem spectralRadius_eq_sSup_collatzMinRatio {r : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    (hr : 2 ≤ r) {A : Hypermatrix r V ℝ} (hNonneg : A.IsNonneg) :
    A.spectralRadius =
      sSup { t : ℝ | ∃ x ∈ nonnegOrthant V, x ≠ 0 ∧ t = collatzMinRatio r A x } :=
  (isGreatest_collatzMinRatio_nonnegOrthant hr hNonneg).csSup_eq.symm

/-- **Collatz–Wielandt upper spectral bound**: for every entrywise nonnegative order-`r`
hypermatrix (`2 ≤ r`) on nonempty finite `V` and `x ∈ posOrthant V`,
`A.spectralRadius ≤ collatzMaxRatio r A x`. -/
theorem spectralRadius_le_collatzMaxRatio {r : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    (hr : 2 ≤ r) {A : Hypermatrix r V ℝ} (hNonneg : A.IsNonneg) {x : V → ℝ}
    (hx_pos : x ∈ posOrthant V) :
    A.spectralRadius ≤ collatzMaxRatio r A x := by
  obtain ⟨yseq, μseq, φ, hφ_mono, hlim_μ, hprop⟩ :=
    exists_seq_perturbAllOnes_tendsto_spectralRadius hr hNonneg
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun i : V ↦ (∑ j : V, x j) ^ (r - 1) / x i ^ (r - 1))
  have hbound : ∀ n : ℕ, μseq n ≤ collatzMaxRatio r A x + ((n : ℝ) + 1)⁻¹ * C := fun n ↦ by
    obtain ⟨_, hy_pos, _, hy_eig⟩ := hprop n
    let eps : ℝ := ((n : ℝ) + 1)⁻¹
    have heps_pos : 0 < eps := by positivity
    have hB_nn : (perturbAllOnes A eps).IsNonneg := hNonneg.perturbAllOnes heps_pos.le
    refine le_of_isEigenvector_of_contract_le_of_mem_posOrthant (by omega) hB_nn
      (posOrthant_subset_nonnegOrthant V hy_pos) hy_eig hx_pos fun i ↦ ?_
    have hcon_eq : contract (perturbAllOnes A eps) x i =
        contract A x i + eps * (∑ j : V, x j) ^ (r - 1) := by
      rw [perturbAllOnes_def, contract_add, Pi.add_apply, contract_smul_left, Pi.smul_apply,
        smul_eq_mul, contract_allOnesTensor_apply (by omega)]
    have hC_ge : (∑ j : V, x j) ^ (r - 1) / x i ^ (r - 1) ≤ C :=
      Finset.le_sup' (fun j : V ↦ (∑ k : V, x k) ^ (r - 1) / x j ^ (r - 1)) (Finset.mem_univ i)
    have hdiv_le : contract (perturbAllOnes A eps) x i / x i ^ (r - 1) ≤
        collatzMaxRatio r A x + eps * C := by
      rw [hcon_eq, add_div, mul_div_assoc]
      exact add_le_add (div_le_collatzMaxRatio_of_mem_posOrthant A hx_pos i)
        (mul_le_mul_of_nonneg_left hC_ge heps_pos.le)
    exact (div_le_iff₀ (pow_pos (hx_pos i) _)).mp hdiv_le
  have heps_lim : Tendsto (fun k ↦ ((φ k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1
      tendsto_natCast_atTop_atTop)).comp hφ_mono.tendsto_atTop
  have hrhs : Tendsto (fun k ↦ collatzMaxRatio r A x + ((φ k : ℝ) + 1)⁻¹ * C)
      atTop (𝓝 (collatzMaxRatio r A x)) := by
    simpa using tendsto_const_nhds.add (heps_lim.mul_const C)
  exact le_of_tendsto_of_tendsto' hlim_μ hrhs fun k ↦ hbound (φ k)

/-- **Cleared-denominator upper Collatz–Wielandt coordinate witness**: for every entrywise
nonnegative order-`r` hypermatrix (`2 ≤ r`) on nonempty finite `V` and `x ∈ posOrthant V`, there
exists `i : V` with `A.spectralRadius * x i ^ (r - 1) ≤ contract A x i`. -/
theorem exists_spectralRadius_mul_pow_le_contract {r : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    (hr : 2 ≤ r) {A : Hypermatrix r V ℝ} (hNonneg : A.IsNonneg) {x : V → ℝ}
    (hx_pos : x ∈ posOrthant V) :
    ∃ i : V, A.spectralRadius * x i ^ (r - 1) ≤ contract A x i := by
  obtain ⟨i₀, hi₀_eq⟩ := exists_mem_eq_collatzMaxRatio_of_mem_posOrthant A hx_pos
  have hle := spectralRadius_le_collatzMaxRatio hr hNonneg hx_pos
  rw [hi₀_eq] at hle
  exact ⟨i₀, (le_div_iff₀ (pow_pos (hx_pos i₀) _)).mp hle⟩

/-- **Collatz–Wielandt min-max theorem (`IsGLB`)**: for every entrywise nonnegative order-`r`
hypermatrix (`2 ≤ r`) on nonempty finite `V`, `A.spectralRadius` is the greatest lower bound of
`collatzMaxRatio r A x` as `x` ranges over `posOrthant V`. -/
theorem isGLB_collatzMaxRatio_posOrthant {r : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    (hr : 2 ≤ r) {A : Hypermatrix r V ℝ} (hNonneg : A.IsNonneg) :
    IsGLB { t : ℝ | ∃ x ∈ posOrthant V, t = collatzMaxRatio r A x } A.spectralRadius := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx_pos, rfl⟩
    exact spectralRadius_le_collatzMaxRatio hr hNonneg hx_pos
  · intro b hb
    obtain ⟨yseq, μseq, φ, _, hlim_μ, hprop⟩ :=
      exists_seq_perturbAllOnes_tendsto_spectralRadius hr hNonneg
    have hle_seq : ∀ k : ℕ, b ≤ μseq (φ k) := fun k ↦ by
      obtain ⟨_, hy_pos, _, hy_eig⟩ := hprop (φ k)
      have hb_y : b ≤ collatzMaxRatio r A (yseq (φ k)) := hb ⟨yseq (φ k), hy_pos, rfl⟩
      have hmono : collatzMaxRatio r A (yseq (φ k)) ≤
          collatzMaxRatio r (perturbAllOnes A (((φ k : ℝ) + 1)⁻¹)) (yseq (φ k)) :=
        collatzMaxRatio_mono (fun m ↦ by
          rw [perturbAllOnes_apply]; linarith [show (0 : ℝ) < ((φ k : ℝ) + 1)⁻¹ by positivity])
          hy_pos
      have heq := collatzMaxRatio_eq_of_isEigenvector hy_eig hy_pos
      exact hb_y.trans (hmono.trans_eq heq)
    exact ge_of_tendsto hlim_μ (Eventually.of_forall hle_seq)

/-- **Collatz–Wielandt infimum formula**: for every entrywise nonnegative order-`r` hypermatrix
(`2 ≤ r`) on nonempty finite `V`,
`A.spectralRadius = sInf { t : ℝ | ∃ x ∈ posOrthant V, t = collatzMaxRatio r A x }`. -/
theorem spectralRadius_eq_sInf_collatzMaxRatio {r : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    (hr : 2 ≤ r) {A : Hypermatrix r V ℝ} (hNonneg : A.IsNonneg) :
    A.spectralRadius = sInf { t : ℝ | ∃ x ∈ posOrthant V, t = collatzMaxRatio r A x } :=
  (isGLB_collatzMaxRatio_posOrthant hr hNonneg).sInf_eq.symm

/-- **General spectral-radius monotonicity**: if `A` and `B` are entrywise nonnegative order-`r`
hypermatrices (`2 ≤ r`, without assuming symmetry) satisfying `A m ≤ B m` for all `m`, then
`A.spectralRadius ≤ B.spectralRadius`. -/
theorem spectralRadius_mono_of_isNonneg {r : ℕ} {V : Type*} [Fintype V] (hr : 2 ≤ r)
    {A B : Hypermatrix r V ℝ} (hANonneg : A.IsNonneg) (hAB : ∀ m : Fin r → V, A m ≤ B m) :
    A.spectralRadius ≤ B.spectralRadius := by
  by_cases hV : Nonempty V
  · have hBNonneg : B.IsNonneg := fun m ↦ (hANonneg m).trans (hAB m)
    obtain ⟨x, hx_nn, hx_ne, hx_eq⟩ := exists_collatzMinRatio_eq_spectralRadius hr hANonneg
    rw [← hx_eq]
    exact (collatzMinRatio_mono hAB hx_nn).trans
      (collatzMinRatio_le_spectralRadius hr hBNonneg hx_nn hx_ne)
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [spectralRadius_eq_zero_of_isEmpty A, spectralRadius_eq_zero_of_isEmpty B]

end MinMaxCharacterization

/-! ### Section 3: Diagonal spectral radius and concrete `Fin 2` witnesses -/

section DiagonalAndWitnesses

/-- Complexification of a real diagonal hypermatrix is the diagonal hypermatrix of coerced
diagonal entries. -/
theorem toComplex_diagonalTensor {r : ℕ} {V : Type*} [DecidableEq V] (d : V → ℝ) :
    toComplex (diagonalTensor r d) = diagonalTensor r (fun i ↦ (d i : ℂ)) := by
  ext m
  cases r with
  | zero => simp [diagonalTensor_def]
  | succ k =>
    simp only [toComplex_apply, diagonalTensor_apply_of_pos (Nat.succ_pos k)]
    split_ifs <;> simp

/-- **Exact spectral radius of a nonnegative diagonal hypermatrix (`2 ≤ r`)**: on a nonempty
finite index set `V`, `(diagonalTensor r d).spectralRadius = Finset.univ.sup' _ d`. -/
theorem spectralRadius_diagonalTensor {r : ℕ} {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (hr : 2 ≤ r) {d : V → ℝ} (hd : ∀ i : V, 0 ≤ d i) :
    (diagonalTensor r d).spectralRadius = Finset.univ.sup' Finset.univ_nonempty d := by
  apply le_antisymm
  · rw [spectralRadius_def]
    by_cases hS : ({ t : ℝ | ∃ μ : ℂ,
        IsEigenvalue (R := ℂ) (toComplex (diagonalTensor r d)) μ ∧ t = ‖μ‖ }).Nonempty
    · refine csSup_le hS ?_
      rintro _ ⟨μ, ⟨z, hz_ne, hz_eq⟩, rfl⟩
      have hex : ∃ i : V, z i ≠ 0 := by
        by_contra hall; push Not at hall; exact hz_ne (funext hall)
      obtain ⟨i, hi⟩ := hex
      have hci := congrFun hz_eq i
      rw [toComplex_diagonalTensor, contract_diagonalTensor_apply (by omega)] at hci
      simp only [Pi.smul_apply, smul_eq_mul, powVec_apply] at hci
      have hpow_ne : z i ^ (r - 1) ≠ 0 := pow_ne_zero (r - 1) hi
      have hμ : μ = (d i : ℂ) := (mul_right_cancel₀ hpow_ne hci).symm
      rw [hμ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hd i)]
      exact Finset.le_sup' d (Finset.mem_univ i)
    · rw [Set.not_nonempty_iff_eq_empty.mp hS, Real.sSup_empty]
      obtain ⟨i₀⟩ := (inferInstance : Nonempty V)
      exact (hd i₀).trans (Finset.le_sup' d (Finset.mem_univ i₀))
  · obtain ⟨i₀, _, hi₀_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
    rw [hi₀_eq]
    have heig : (diagonalTensor r d).IsEigenvector (d i₀) (Pi.single i₀ (1 : ℝ)) := by
      refine ⟨fun h0 ↦ by have h0i := congrFun h0 i₀; simp at h0i, funext fun j ↦ ?_⟩
      rw [contract_diagonalTensor_apply (by omega)]
      by_cases hji : j = i₀
      · subst hji; simp [Pi.smul_apply, smul_eq_mul, powVec_apply]
      · simp [Pi.single_eq_of_ne (M := fun _ ↦ ℝ) hji, zero_pow (show r - 1 ≠ 0 by omega)]
    have hle := abs_le_spectralRadius (by omega) heig.isEigenvalue
    rwa [abs_of_nonneg (hd i₀)] at hle

/-- Concrete order-3 diagonal hypermatrix `diagonalTensor 3 ![2, 5]` has spectral radius `5`. -/
theorem spectralRadius_diagonalTensor_fin_two :
    (diagonalTensor 3 ![(2 : ℝ), 5]).spectralRadius = 5 := by
  have hd : ∀ i : Fin 2, 0 ≤ (![(2 : ℝ), 5]) i := fun i ↦ by fin_cases i <;> norm_num
  rw [spectralRadius_diagonalTensor (by decide) hd]
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num
  · exact Finset.le_sup' (![(2 : ℝ), 5]) (Finset.mem_univ (1 : Fin 2))

/-- Explicit strict-gap and boundary-attainment witness for `diagonalTensor 3 ![2, 5]`:
`collatzMinRatio` evaluates to `2 < 5` on `![1, 1]`, attains `5 = spectralRadius` on `![0, 1]`,
and `collatzMaxRatio` evaluates to `5` on `![1, 1]`. -/
theorem collatzMinRatio_diagonalTensor_fin_two_gap :
    collatzMinRatio 3 (diagonalTensor 3 ![(2 : ℝ), 5]) ![1, 1] = 2 ∧
      collatzMinRatio 3 (diagonalTensor 3 ![(2 : ℝ), 5]) ![0, 1] = 5 ∧
      collatzMaxRatio 3 (diagonalTensor 3 ![(2 : ℝ), 5]) ![1, 1] = 5 ∧
      collatzMinRatio 3 (diagonalTensor 3 ![(2 : ℝ), 5]) ![1, 1] <
        (diagonalTensor 3 ![(2 : ℝ), 5]).spectralRadius := by
  let A := diagonalTensor 3 ![(2 : ℝ), 5]
  have h11 : (![(1 : ℝ), 1]) ∈ posOrthant (Fin 2) := fun i ↦ by fin_cases i <;> norm_num
  have hmin11 : collatzMinRatio 3 A ![1, 1] = 2 := by
    apply le_antisymm
    · refine (collatzMinRatio_le_div_of_pos A (by norm_num : 0 < (![(1 : ℝ), 1]) 0)).trans_eq ?_
      rw [contract_diagonalTensor_apply (by decide)]
      norm_num
    · refine (le_collatzMinRatio_iff_of_mem_posOrthant h11).mpr fun i ↦ ?_
      rw [contract_diagonalTensor_apply (by decide)]
      fin_cases i <;> norm_num
  have hmin01 : collatzMinRatio 3 A ![0, 1] = 5 := by
    obtain ⟨i, hi_pos, hi_eq⟩ :=
      exists_mem_eq_collatzMinRatio_of_pos A (x := ![0, 1]) ⟨(1 : Fin 2), by norm_num⟩
    have hi1 : i = 1 := by fin_cases i <;> [exact absurd hi_pos (by norm_num); rfl]
    subst hi1
    rw [hi_eq, contract_diagonalTensor_apply (by decide)]
    norm_num
  have hmax11 : collatzMaxRatio 3 A ![1, 1] = 5 := by
    apply le_antisymm
    · refine (collatzMaxRatio_le_iff_of_mem_posOrthant h11).mpr fun i ↦ ?_
      rw [contract_diagonalTensor_apply (by decide)]
      fin_cases i <;> norm_num
    · refine le_trans ?_ (div_le_collatzMaxRatio_of_mem_posOrthant A h11 (1 : Fin 2))
      rw [contract_diagonalTensor_apply (by decide)]
      norm_num
  have hgap : collatzMinRatio 3 A ![1, 1] < A.spectralRadius := by
    rw [hmin11, spectralRadius_diagonalTensor_fin_two]
    norm_num
  exact ⟨hmin11, hmin01, hmax11, hgap⟩

/-- Reducible witness `finTwoUpperWitness` shows why the `posOrthant` infimum need not be
attained in general: `finTwoUpperWitness.spectralRadius = 0` (attained by `collatzMinRatio` at
`![1, 0]`), whereas `0 < collatzMaxRatio 2 finTwoUpperWitness x` for every
`x ∈ posOrthant (Fin 2)`. -/
theorem finTwoUpperWitness_collatzMaxRatio_pos :
    finTwoUpperWitness.spectralRadius = 0 ∧
      collatzMinRatio 2 finTwoUpperWitness ![1, 0] = 0 ∧
      ∀ x ∈ posOrthant (Fin 2), 0 < collatzMaxRatio 2 finTwoUpperWitness x := by
  have hρ : finTwoUpperWitness.spectralRadius = 0 := by
    apply le_antisymm
    · rw [spectralRadius_def]
      by_cases hS : ({ t : ℝ | ∃ μ : ℂ,
          IsEigenvalue (R := ℂ) (toComplex finTwoUpperWitness) μ ∧ t = ‖μ‖ }).Nonempty
      · refine csSup_le hS ?_
        rintro _ ⟨μ, ⟨z, hz_ne, hz_eq⟩, rfl⟩
        have h0 := congrFun hz_eq 0
        have h1 := congrFun hz_eq 1
        simp only [contract_apply_succ, toComplex_apply, finTwoUpperWitness_apply,
          Pi.smul_apply, smul_eq_mul, powVec_apply] at h0 h1
        rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 2)).symm, Fin.sum_univ_two] at h0 h1
        have h0' : z 1 = μ * z 0 := by simpa using h0
        have h1' : (0 : ℂ) = μ * z 1 := by simpa using h1
        have hμ0 : μ = 0 := by
          by_cases hz1 : z 1 = 0
          · have hz0 : z 0 ≠ 0 := fun h ↦
              hz_ne (funext fun i ↦ by fin_cases i <;> assumption)
            rw [hz1] at h0'
            exact mul_eq_zero.mp h0'.symm |>.resolve_right hz0
          · exact mul_eq_zero.mp h1'.symm |>.resolve_right hz1
        simp [hμ0]
      · rw [Set.not_nonempty_iff_eq_empty.mp hS, Real.sSup_empty]
    · exact spectralRadius_nonneg _
  have hmin : collatzMinRatio 2 finTwoUpperWitness ![1, 0] = 0 := by
    obtain ⟨i, hi_pos, hi_eq⟩ := exists_mem_eq_collatzMinRatio_of_pos
      finTwoUpperWitness (x := ![1, 0]) ⟨(0 : Fin 2), by norm_num⟩
    have hi0 : i = 0 := by fin_cases i <;> [rfl; exact absurd hi_pos (by norm_num)]
    subst hi0
    rw [hi_eq, contract_apply_succ, ← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 2)).symm,
      Fin.sum_univ_two]
    simp [finTwoUpperWitness_apply]
  have hpos : ∀ x ∈ posOrthant (Fin 2), 0 < collatzMaxRatio 2 finTwoUpperWitness x := by
    intro x hx
    refine lt_of_lt_of_le ?_ (div_le_collatzMaxRatio_of_mem_posOrthant finTwoUpperWitness hx 0)
    have hnum : contract finTwoUpperWitness x 0 = x 1 := by
      rw [contract_apply_succ, ← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 2)).symm,
        Fin.sum_univ_two]
      simp [finTwoUpperWitness_apply]
    rw [hnum, show (2 - 1 : ℕ) = 1 from rfl, pow_one]
    exact div_pos (hx 1) (hx 0)
  exact ⟨hρ, hmin, hpos⟩

end DiagonalAndWitnesses

end Hypermatrix
