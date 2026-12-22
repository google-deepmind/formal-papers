module

public import PaperLib.NumberTheory.Discrepancy.PeriodicDiscrepancy

import PaperLib.NumberTheory.Analytic.ErdosTuran

/-!
# Multidimensional Erdős–Turán–Koksma–Szüsz Discrepancy Inequality

Compatibility interface factoring `prodWeight`, `freqBox`, and the Cochrane $(3/2)^d$
multidimensional Erdős–Turán–Koksma–Szüsz discrepancy bounds onto the canonical carriers and
Vaaler–Cochrane proof in `PaperLib.NumberTheory.Discrepancy.PeriodicDiscrepancy`, together with the
axis-aligned box-hitting criterion and planar grid / diagonal benchmark witnesses.

## Main declarations

* `NumberTheory.Discrepancy.prodWeight`: multiplicative frequency weight
  $r(\mathbf{k}) = \prod_{i=1}^d \max\{1, |k_i|\}$, factored onto `erdosTuranWeight`.
* `NumberTheory.Discrepancy.freqBox`: punctured cubic frequency box
  $\mathcal{B}_d(K) = \{\mathbf{k} \in \mathbb{Z}^d \setminus \{\mathbf{0}\} :
  \|\mathbf{k}\|_\infty \le K\}$, factored onto `erdosTuranFreqFinset`.
* `NumberTheory.Discrepancy.abs_localDiscrepancy_fract_axisBox_le_etks`,
  `NumberTheory.Discrepancy.linfExtremeDiscrepancy_fract_le_etks`,
  `NumberTheory.Discrepancy.linfStarDiscrepancy_fract_le_etks`,
  `NumberTheory.Discrepancy.linfExtremeDiscrepancy_fract_div_le_etks`,
  `NumberTheory.Discrepancy.linfStarDiscrepancy_fract_div_le_etks`: unnormalized and normalized
  multidimensional Erdős–Turán–Koksma–Szüsz discrepancy bounds.
* `NumberTheory.Discrepancy.exists_fract_mem_axisBox_of_linfExtremeDiscrepancy_div_lt`,
  `NumberTheory.Discrepancy.exists_fract_mem_axisBox_of_etks_lt`: axis-aligned box-hitting
  criteria when normalized extreme discrepancy (or the Erdős–Turán–Koksma–Szüsz bound) is strictly
  smaller than box volume.
* `NumberTheory.Discrepancy.linfExtremeDiscrepancy_planar_grid_div_le`,
  `NumberTheory.Discrepancy.exists_planar_grid_mem_axisBox`,
  `NumberTheory.Discrepancy.not_exists_planar_diag_fract_mem_offDiag_axisBox`,
  `NumberTheory.Discrepancy.quarter_le_linfExtremeDiscrepancy_planar_diag_div`,
  `NumberTheory.Discrepancy.norm_sum_stdExp_planar_diag_antiDiag`: positive and negative
  two-dimensional benchmark witnesses.

## References

* Jean-Marc Deshouillers, Mehdi Hassani, Mohammad Nasiri-Zare, *On a question of Luca and
  Schinzel over Segal-Piatetski-Shapiro sequences*, arXiv:2104.11701 (2021) (source licensed
  under CC BY 4.0).
-/

public section

open MeasureTheory Set
open scoped BigOperators

namespace NumberTheory.Discrepancy

/-! ### 1. Multiplicative Frequency Weight and Punctured Cubic Frequency Box -/

/-- Multiplicative Erdős–Turán–Koksma frequency weight
$r(\mathbf{k}) = \prod_{i=1}^d \max\{1, |k_i|\}$, defined via the canonical integer weight
`erdosTuranWeight`. -/
@[expose] noncomputable def prodWeight {d : ℕ} (k : Fin d → ℤ) : ℝ :=
  (erdosTuranWeight k : ℝ)

theorem prodWeight_def {d : ℕ} (k : Fin d → ℤ) :
    prodWeight k = ∏ i : Fin d, max 1 |(k i : ℝ)| :=
  cast_erdosTuranWeight_eq_prod_max k

@[simp, grind =] theorem prodWeight_zero (d : ℕ) : prodWeight (0 : Fin d → ℤ) = 1 := by
  simp [prodWeight]

/-- Every integer frequency vector satisfies $1 \le r(\mathbf{k})$. -/
theorem one_le_prodWeight {d : ℕ} (k : Fin d → ℤ) : 1 ≤ prodWeight k := by
  dsimp only [prodWeight]; exact_mod_cast one_le_erdosTuranWeight k

/-- Every integer frequency vector has strictly positive weight $0 < r(\mathbf{k})$. -/
theorem prodWeight_pos {d : ℕ} (k : Fin d → ℤ) : 0 < prodWeight k := by
  dsimp only [prodWeight]; exact_mod_cast erdosTuranWeight_pos k

@[simp, grind =] theorem prodWeight_neg {d : ℕ} (k : Fin d → ℤ) :
    prodWeight (-k) = prodWeight k := by
  simp [prodWeight]

/-- In dimension $d = 1$, $r(k) = \max\{1, |k_0|\}$. -/
theorem prodWeight_finOne (k : Fin 1 → ℤ) : prodWeight k = max 1 |(k 0 : ℝ)| := by
  rw [prodWeight_def]; simp

/-- On the support $\{i : k_i \neq 0\}$, $r(\mathbf{k}) = \prod_{k_i \neq 0} |k_i|$. -/
theorem prodWeight_eq_prod_filter_ne_zero {d : ℕ} (k : Fin d → ℤ) :
    prodWeight k = ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ k i ≠ 0), |(k i : ℝ)| :=
  cast_erdosTuranWeight_eq_prod_filter_ne_zero k

/-- The punctured cubic frequency box
$\mathcal{B}_d(K) = \{\mathbf{k} \in \mathbb{Z}^d \setminus \{\mathbf{0}\} :
\|\mathbf{k}\|_\infty \le K\}$, alias of `erdosTuranFreqFinset`. -/
@[expose] def freqBox (d K : ℕ) : Finset (Fin d → ℤ) :=
  erdosTuranFreqFinset d K

theorem freqBox_def (d K : ℕ) :
    freqBox d K = (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(K : ℤ)) K).erase 0 := rfl

@[simp, grind =] theorem mem_freqBox {d K : ℕ} {k : Fin d → ℤ} :
    k ∈ freqBox d K ↔ k ≠ 0 ∧ ∀ i : Fin d, |k i| ≤ (K : ℤ) :=
  mem_erdosTuranFreqFinset

/-- At cutoff $K = 0$, the punctured frequency box $\mathcal{B}_d(0)$ is empty. -/
theorem freqBox_zero_right (d : ℕ) : freqBox d 0 = ∅ :=
  erdosTuranFreqFinset_zero_right d

/-- In dimension $d = 0$, the punctured frequency box $\mathcal{B}_0(K)$ is empty. -/
theorem freqBox_zero_left (K : ℕ) : freqBox 0 K = ∅ :=
  erdosTuranFreqFinset_zero_left K

/-- Cardinality $|\mathcal{B}_d(K)| = (2K + 1)^d - 1$ for all $d, K \in \mathbb{N}$. -/
theorem card_freqBox (d K : ℕ) : (freqBox d K).card = (2 * K + 1) ^ d - 1 :=
  card_erdosTuranFreqFinset d K

/-! ### 2. Multidimensional Erdős–Turán–Koksma–Szüsz Inequality -/

/-- **Local Multidimensional Erdős–Turán–Koksma–Szüsz Inequality** (Cochrane; Drmota–Tichy): for
every $d, N, K \in \mathbb{N}$, every $N$-point configuration $X$ in $\mathbb{R}^d$, and every
axis-aligned box $[a, b) \subseteq [0, 1)^d$ ($a, b \in [0, 1]^d$, $a \le b$), the unnormalized
local discrepancy of the fractional-part configuration $\{X\}$ satisfies
$|\Delta(\{X\}, [a, b))| \le (3/2)^d \bigl(2 N / (K + 1) +
\sum_{k \in \mathcal{B}_d(K)} r(k)^{-1} |\sum_{n=0}^{N-1} \mathrm{e}(k \cdot X_n)|\bigr)$. -/
theorem abs_localDiscrepancy_fract_axisBox_le_etks {d N : ℕ} (X : Fin N → Fin d → ℝ)
    {a b : Fin d → ℝ} (ha : a ∈ Set.Icc (0 : Fin d → ℝ) 1) (hb : b ∈ Set.Icc (0 : Fin d → ℝ) 1)
    (hab : ∀ i, a i ≤ b i) (K : ℕ) :
    |localDiscrepancy (fun n i ↦ Int.fract (X n i)) (axisBox a b)| ≤
      (3 / 2 : ℝ) ^ d * (2 * (N : ℝ) / ((K : ℝ) + 1) +
        ∑ k ∈ freqBox d K, (1 / prodWeight k) *
          ‖∑ n : Fin N, CircleMethod.stdExp (∑ i : Fin d, (k i : ℝ) * X n i)‖) := by
  simpa only [freqBox, prodWeight] using
    abs_localDiscrepancy_fract_axisBox_le_cochrane X ha hb hab K

/-- **Multidimensional Erdős–Turán–Koksma–Szüsz Inequality** (unnormalized extreme $L_\infty$
discrepancy; Cochrane, Drmota–Tichy): for every $d, N, K \in \mathbb{N}$ and every $N$-point
configuration $X$ in $\mathbb{R}^d$,
$D_N(\{X\}) \le (3/2)^d \bigl(2 N / (K + 1) +
\sum_{k \in \mathcal{B}_d(K)} r(k)^{-1} |\sum_{n=0}^{N-1} \mathrm{e}(k \cdot X_n)|\bigr)$. -/
theorem linfExtremeDiscrepancy_fract_le_etks {d N : ℕ} (X : Fin N → Fin d → ℝ) (K : ℕ) :
    linfExtremeDiscrepancy (fun n i ↦ Int.fract (X n i)) ≤
      (3 / 2 : ℝ) ^ d * (2 * (N : ℝ) / ((K : ℝ) + 1) +
        ∑ k ∈ freqBox d K, (1 / prodWeight k) *
          ‖∑ n : Fin N, CircleMethod.stdExp (∑ i : Fin d, (k i : ℝ) * X n i)‖) := by
  simpa only [freqBox, prodWeight] using linfExtremeDiscrepancy_fract_le_cochrane X K

/-- Unnormalized $L_\infty$ star discrepancy specialization of the multidimensional
Erdős–Turán–Koksma–Szüsz inequality. -/
theorem linfStarDiscrepancy_fract_le_etks {d N : ℕ} (X : Fin N → Fin d → ℝ) (K : ℕ) :
    linfStarDiscrepancy (fun n i ↦ Int.fract (X n i)) ≤
      (3 / 2 : ℝ) ^ d * (2 * (N : ℝ) / ((K : ℝ) + 1) +
        ∑ k ∈ freqBox d K, (1 / prodWeight k) *
          ‖∑ n : Fin N, CircleMethod.stdExp (∑ i : Fin d, (k i : ℝ) * X n i)‖) := by
  simpa only [freqBox, prodWeight] using linfStarDiscrepancy_fract_le_cochrane X K

/-- **Normalized Multidimensional Erdős–Turán–Koksma–Szüsz Inequality** (Cochrane, Drmota–Tichy):
for $N \ge 1$, dividing by $N$ bounds $D_N(\{X\}) / N$ by
$(3/2)^d \bigl(2 / (K + 1) + \sum_{k \in \mathcal{B}_d(K)} r(k)^{-1}
|N^{-1} \sum_{n=0}^{N-1} \mathrm{e}(k \cdot X_n)|\bigr)$. -/
theorem linfExtremeDiscrepancy_fract_div_le_etks {d N : ℕ} (hN : 1 ≤ N)
    (X : Fin N → Fin d → ℝ) (K : ℕ) :
    linfExtremeDiscrepancy (fun n i ↦ Int.fract (X n i)) / (N : ℝ) ≤
      (3 / 2 : ℝ) ^ d * (2 / ((K : ℝ) + 1) +
        ∑ k ∈ freqBox d K, (1 / prodWeight k) *
          ‖(1 / (N : ℂ)) *
            ∑ n : Fin N, CircleMethod.stdExp (∑ i : Fin d, (k i : ℝ) * X n i)‖) := by
  simpa only [freqBox, prodWeight] using linfExtremeDiscrepancy_fract_div_le_cochrane hN X K

/-- Normalized $L_\infty$ star discrepancy specialization of the multidimensional
Erdős–Turán–Koksma–Szüsz inequality for $N \ge 1$. -/
theorem linfStarDiscrepancy_fract_div_le_etks {d N : ℕ} (hN : 1 ≤ N)
    (X : Fin N → Fin d → ℝ) (K : ℕ) :
    linfStarDiscrepancy (fun n i ↦ Int.fract (X n i)) / (N : ℝ) ≤
      (3 / 2 : ℝ) ^ d * (2 / ((K : ℝ) + 1) +
        ∑ k ∈ freqBox d K, (1 / prodWeight k) *
          ‖(1 / (N : ℂ)) *
            ∑ n : Fin N, CircleMethod.stdExp (∑ i : Fin d, (k i : ℝ) * X n i)‖) := by
  simpa only [freqBox, prodWeight] using linfStarDiscrepancy_fract_div_le_cochrane hN X K

/-! ### 3. Box-Hitting Criterion and Planar Benchmark Witnesses -/

/-- **Axis-Aligned Box-Hitting Criterion**: if $N \ge 1$, $a, b \in [0, 1]^d$ satisfy $a \le b$,
and $D_N(\{X\}) / N < \prod_{i=1}^d (b_i - a_i)$, then some point $\{X_n\}$ lies in $[a, b)$. -/
theorem exists_fract_mem_axisBox_of_linfExtremeDiscrepancy_div_lt {d N : ℕ} (hN : 1 ≤ N)
    {X : Fin N → Fin d → ℝ} {a b : Fin d → ℝ} (ha : a ∈ Set.Icc (0 : Fin d → ℝ) 1)
    (hb : b ∈ Set.Icc (0 : Fin d → ℝ) 1) (hab : ∀ i, a i ≤ b i)
    (hlt : linfExtremeDiscrepancy (fun n i ↦ Int.fract (X n i)) / (N : ℝ) <
      ∏ i : Fin d, (b i - a i)) :
    ∃ n : Fin N, (fun i ↦ Int.fract (X n i)) ∈ axisBox a b := by
  classical
  by_contra hmiss
  push Not at hmiss
  let P : Fin N → Fin d → ℝ := fun n i ↦ Int.fract (X n i)
  have hcnt : pointCount P (axisBox a b) = 0 := by
    rw [pointCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun n _ ↦ hmiss n
  have hloc : |localDiscrepancy P (axisBox a b)| = (N : ℝ) * ∏ i : Fin d, (b i - a i) := by
    rw [localDiscrepancy_def, hcnt, Nat.cast_zero, zero_sub, abs_neg, volume_real_axisBox hab,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N)
        (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hab i)))]
  have hle : (N : ℝ) * (∏ i : Fin d, (b i - a i)) ≤ linfExtremeDiscrepancy P := by
    rw [← hloc]
    exact abs_localDiscrepancy_le_linfExtremeDiscrepancy P ha hb hab
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlt' : linfExtremeDiscrepancy P < (∏ i : Fin d, (b i - a i)) * (N : ℝ) :=
    (div_lt_iff₀ hN_pos).mp hlt
  linarith

/-- **Exponential-Sum Box-Hitting Criterion**: if $N \ge 1$, $a, b \in [0, 1]^d$ satisfy $a \le b$,
and the normalized Erdős–Turán–Koksma–Szüsz bound at cutoff $K$ is strictly smaller than
$\prod_{i=1}^d (b_i - a_i)$, then $\{X_n\} \in [a, b)$ for some $n \in \mathrm{Fin}\,N$. -/
theorem exists_fract_mem_axisBox_of_etks_lt {d N : ℕ} (hN : 1 ≤ N)
    {X : Fin N → Fin d → ℝ} {a b : Fin d → ℝ} (ha : a ∈ Set.Icc (0 : Fin d → ℝ) 1)
    (hb : b ∈ Set.Icc (0 : Fin d → ℝ) 1) (hab : ∀ i, a i ≤ b i) (K : ℕ)
    (hlt : (3 / 2 : ℝ) ^ d * (2 / ((K : ℝ) + 1) +
        ∑ k ∈ freqBox d K, (1 / prodWeight k) *
          ‖(1 / (N : ℂ)) *
            ∑ n : Fin N, CircleMethod.stdExp (∑ i : Fin d, (k i : ℝ) * X n i)‖) <
      ∏ i : Fin d, (b i - a i)) :
    ∃ n : Fin N, (fun i ↦ Int.fract (X n i)) ∈ axisBox a b :=
  exists_fract_mem_axisBox_of_linfExtremeDiscrepancy_div_lt hN ha hb hab
    ((linfExtremeDiscrepancy_fract_div_le_etks hN X K).trans_lt hlt)

private lemma fract_planar_grid_eq {M : ℕ} (hM : 1 ≤ M) :
    (fun (n : Fin (M * M)) (i : Fin 2) ↦
        Int.fract
          ((![((finProdFinEquiv.symm n).1 : ℝ) / M,
              ((finProdFinEquiv.symm n).2 : ℝ) / M] : Fin 2 → ℝ) i)) =
      fun n ↦
        ![((finProdFinEquiv.symm n).1 : ℝ) / M, ((finProdFinEquiv.symm n).2 : ℝ) / M] := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  ext n i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    exact Int.fract_eq_self.mpr ⟨div_nonneg (Nat.cast_nonneg _) hM_pos.le,
      (div_lt_one hM_pos).mpr (Nat.cast_lt.mpr (Fin.is_lt _))⟩
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact Int.fract_eq_self.mpr ⟨div_nonneg (Nat.cast_nonneg _) hM_pos.le,
      (div_lt_one hM_pos).mpr (Nat.cast_lt.mpr (Fin.is_lt _))⟩

/-- Positive witness (planar regular grid): for every $M \ge 1$, the $M^2$-point regular grid in
$[0, 1)^2$ has vanishing exponential sums on $\mathcal{B}_2(M - 1)$ and satisfies
$D_{M^2}(\mathcal{G}_M) / M^2 \le 9 / (2 M)$ by the Erdős–Turán–Koksma–Szüsz inequality at
$K = M - 1$. -/
theorem linfExtremeDiscrepancy_planar_grid_div_le {M : ℕ} (hM : 1 ≤ M) :
    linfExtremeDiscrepancy
        (fun n : Fin (M * M) ↦
          ![((finProdFinEquiv.symm n).1 : ℝ) / M, ((finProdFinEquiv.symm n).2 : ℝ) / M]) /
      ((M * M : ℕ) : ℝ) ≤ 9 / (2 * (M : ℝ)) := by
  let G : Fin (M * M) → Fin 2 → ℝ := fun n ↦
    ![((finProdFinEquiv.symm n).1 : ℝ) / M, ((finProdFinEquiv.symm n).2 : ℝ) / M]
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hfract : (fun n i ↦ Int.fract (G n i)) = G := fract_planar_grid_eq hM
  have hN1 : 1 ≤ M * M := Nat.mul_pos hM hM
  have hetks := linfExtremeDiscrepancy_fract_div_le_etks hN1 G (M - 1)
  rw [hfract] at hetks
  have hsum_zero : ∀ k ∈ freqBox 2 (M - 1),
      ∑ n : Fin (M * M), CircleMethod.stdExp (∑ i : Fin 2, (k i : ℝ) * G n i) = 0 := by
    intro k hk
    obtain ⟨hne, hbdd⟩ := mem_freqBox.mp hk
    have hexp : ∑ n : Fin (M * M), CircleMethod.stdExp (∑ i : Fin 2, (k i : ℝ) * G n i) =
        (∑ u ∈ Finset.range M, CircleMethod.stdExp (((u : ℝ) * (k 0 : ℝ)) / M)) *
          (∑ v ∈ Finset.range M, CircleMethod.stdExp (((v : ℝ) * (k 1 : ℝ)) / M)) := by
      have h1d (m : ℤ) :
          ∑ u : Fin M, CircleMethod.stdExp ((m : ℝ) * ((u : ℝ) / M)) =
            ∑ u ∈ Finset.range M, CircleMethod.stdExp (((u : ℝ) * (m : ℝ)) / M) := by
        rw [← Fin.sum_univ_eq_sum_range
          (fun u : ℕ ↦ CircleMethod.stdExp (((u : ℝ) * (m : ℝ)) / M)) M]
        exact Finset.sum_congr rfl fun u _ ↦ by congr 1; ring
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp only [G, Equiv.symm_apply_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, CircleMethod.stdExp_add]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, h1d (k 0), h1d (k 1)]
    rw [hexp, CircleMethod.sum_range_stdExp_int_mul_div, CircleMethod.sum_range_stdExp_int_mul_div]
    have hndvd_of_ne (i : Fin 2) (hi : k i ≠ 0) : ¬ ((M : ℤ) ∣ k i) := fun hdvd ↦ by
      have h1 : (M : ℤ) ≤ |k i| := Int.le_of_dvd (abs_pos.mpr hi) ((dvd_abs (M : ℤ) (k i)).mpr hdvd)
      have h2 := hbdd i
      omega
    by_cases hk0 : k 0 = 0
    · have hk1 : k 1 ≠ 0 := fun hk1 ↦ hne (funext fun i ↦ by fin_cases i <;> assumption)
      simp [hndvd_of_ne 1 hk1]
    · simp [hndvd_of_ne 0 hk0]
  refine hetks.trans_eq ?_
  rw [Finset.sum_eq_zero (fun k hk ↦ by rw [hsum_zero k hk, mul_zero, norm_zero, mul_zero]),
    add_zero, Nat.cast_sub hM]
  field_simp [hM_pos.ne']
  ring

/-- Concrete positive box-hitting witness: via the Erdős–Turán–Koksma–Szüsz bound on the $10 \times
10$ planar grid ($9 / 20 < 16 / 25$), some grid point lies in $[1/10, 9/10)^2$. -/
theorem exists_planar_grid_mem_axisBox :
    ∃ n : Fin (10 * 10),
      (![((finProdFinEquiv.symm n).1 : ℝ) / 10, ((finProdFinEquiv.symm n).2 : ℝ) / 10] :
        Fin 2 → ℝ) ∈ axisBox ![1 / 10, 1 / 10] ![9 / 10, 9 / 10] := by
  let G : Fin (10 * 10) → Fin 2 → ℝ := fun n ↦
    ![((finProdFinEquiv.symm n).1 : ℝ) / 10, ((finProdFinEquiv.symm n).2 : ℝ) / 10]
  have hfract : (fun n i ↦ Int.fract (G n i)) = G := fract_planar_grid_eq (by norm_num)
  have ha : (![1 / 10, 1 / 10] : Fin 2 → ℝ) ∈ Set.Icc 0 1 :=
    ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩
  have hb : (![9 / 10, 9 / 10] : Fin 2 → ℝ) ∈ Set.Icc 0 1 :=
    ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩
  have hab : ∀ i : Fin 2, (![1 / 10, 1 / 10] : Fin 2 → ℝ) i ≤ (![9 / 10, 9 / 10] : Fin 2 → ℝ) i :=
    fun i ↦ by fin_cases i <;> norm_num
  have hlt : linfExtremeDiscrepancy (fun n i ↦ Int.fract (G n i)) / ((10 * 10 : ℕ) : ℝ) <
      ∏ i : Fin 2, ((![9 / 10, 9 / 10] : Fin 2 → ℝ) i - (![1 / 10, 1 / 10] : Fin 2 → ℝ) i) := by
    rw [hfract]
    refine (linfExtremeDiscrepancy_planar_grid_div_le (by norm_num : 1 ≤ 10)).trans_lt ?_
    rw [Fin.prod_univ_two]
    norm_num
  obtain ⟨n, hn⟩ := exists_fract_mem_axisBox_of_linfExtremeDiscrepancy_div_lt
    (by norm_num : 1 ≤ 10 * 10) ha hb hab hlt
  rw [congr_fun hfract n] at hn
  exact ⟨n, hn⟩

/-- Negative witness (planar diagonal obstruction): for every $N \in \mathbb{N}$, no fractional-part
point of the planar diagonal configuration $n \mapsto (n / 2, n / 2)$ belongs to the off-diagonal
quadrant $[0, 1/2) \times [1/2, 1)$. -/
theorem not_exists_planar_diag_fract_mem_offDiag_axisBox (N : ℕ) :
    ¬ ∃ n : Fin N,
      (fun _ : Fin 2 ↦ Int.fract ((n : ℝ) / 2)) ∈ axisBox ![0, 1 / 2] ![1 / 2, 1] := by
  rintro ⟨n, hmem⟩
  have h0 := mem_axisBox.mp hmem 0
  have h1 := mem_axisBox.mp hmem 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Set.mem_Ico] at h0 h1
  linarith

/-- Negative witness lower bound: for every $N \ge 1$, the planar diagonal configuration
$n \mapsto (n / 2, n / 2)$ has normalized extreme discrepancy at least $1 / 4$. -/
theorem quarter_le_linfExtremeDiscrepancy_planar_diag_div {N : ℕ} (hN : 1 ≤ N) :
    (1 / 4 : ℝ) ≤
      linfExtremeDiscrepancy (fun (n : Fin N) (_ : Fin 2) ↦ Int.fract ((n : ℝ) / 2)) / (N : ℝ) := by
  by_contra hlt
  push Not at hlt
  have ha : (![0, 1 / 2] : Fin 2 → ℝ) ∈ Set.Icc 0 1 :=
    ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩
  have hb : (![1 / 2, 1] : Fin 2 → ℝ) ∈ Set.Icc 0 1 :=
    ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩
  have hab : ∀ i : Fin 2, (![0, 1 / 2] : Fin 2 → ℝ) i ≤ (![1 / 2, 1] : Fin 2 → ℝ) i :=
    fun i ↦ by fin_cases i <;> norm_num
  have hprod :
      ∏ i : Fin 2, ((![1 / 2, 1] : Fin 2 → ℝ) i - (![0, 1 / 2] : Fin 2 → ℝ) i) = 1 / 4 := by
    rw [Fin.prod_univ_two]; norm_num
  exact not_exists_planar_diag_fract_mem_offDiag_axisBox N
    (exists_fract_mem_axisBox_of_linfExtremeDiscrepancy_div_lt hN ha hb hab (hprod ▸ hlt))

/-- Negative witness exponential-sum non-cancellation: at the anti-diagonal frequency
$\mathbf{k} = (1, -1) \in \mathcal{B}_2(1)$, the planar diagonal configuration $n \mapsto
(n / 2, n / 2)$ has full exponential-sum modulus $N$. -/
theorem norm_sum_stdExp_planar_diag_antiDiag (N : ℕ) :
    ![1, -1] ∈ freqBox 2 1 ∧
      ‖∑ n : Fin N, CircleMethod.stdExp
          (∑ i : Fin 2, ((![1, -1] : Fin 2 → ℤ) i : ℝ) * ((n : ℝ) / 2))‖ = N := by
  refine ⟨?_, ?_⟩
  · rw [mem_freqBox]
    refine ⟨fun h0 ↦ by simpa using congr_fun h0 0, fun i ↦ by fin_cases i <;> norm_num⟩
  · have hzero (n : Fin N) :
        ∑ i : Fin 2, ((![1, -1] : Fin 2 → ℤ) i : ℝ) * ((n : ℝ) / 2) = 0 := by
      rw [Fin.sum_univ_two]; norm_num
    simp [hzero]

end NumberTheory.Discrepancy
