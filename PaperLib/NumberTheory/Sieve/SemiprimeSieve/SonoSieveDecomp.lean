module

public import PaperLib.NumberTheory.Sieve.SemiprimeSieve.SieveLambdaShift

/-!
# Algebraic Decomposition of Sono's Sifted Sum

This module decomposes Sono's sifted sum `sonoSieveSum` into its $S_1$ and $S_2^{(m)}$ components
and splits each $S_2^{(m)}$ exactly into the three divisor-factorization regimes
$S_{2,A}^{(m)}$ ($d_m = e_m = 1$), $2 S_{2,AB}^{(m)}$ ($d_m = 1, e_m = p_1$ and symmetric), and
$S_{2,B}^{(m)}$ ($d_m = e_m = p_1$) whenever $R_{\mathrm{real}} \le N^{1/2}$.

## Main declarations

- `sonoS1Sum`, `sonoS2Sum`, `sonoSieveSum_eq_sum_s2_sub_s1`
- `maynardWeight_eq_sum_selbergSupport`, `sonoS1Sum_eq_double_sum`
- `sonoS2ASum`, `sonoS2ABSum`, `sonoS2BSum`, `sonoS2Sum_eq_A_add_two_AB_add_B`

## References

* Genheng Zhao, *A note on large clusters of $E_2$-numbers*, arXiv:2609.35548 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Finset SemiprimeSieve

namespace PaperLib.SemiprimeSieve

/-- The $S_1$ quadratic sum over $N \le n < 2N$, $n \equiv \nu_0 \pmod W$. -/
noncomputable def sonoS1Sum {k : ℕ} (h : Fin k → ℤ) (θ δ : ℝ) (ν₀ : ℤ) (N : ℕ)
    (F : (Fin k → ℝ) → ℝ) : ℝ :=
  ∑ n ∈ (Finset.Ico N (2 * N)).filter
      (fun n : ℕ ↦ (n : ℤ) ≡ ν₀ [ZMOD (wTrickModulus N : ℤ)]),
    maynardWeight h ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F n

/-- The $S_2^{(m)}$ sifted sum over $N \le n < 2N$, $n \equiv \nu_0 \pmod W$. -/
noncomputable def sonoS2Sum {k : ℕ} (h : Fin k → ℤ) (θ η δ : ℝ) (ν₀ : ℤ) (N : ℕ)
    (F : (Fin k → ℝ) → ℝ) (m : Fin k) : ℝ :=
  ∑ n ∈ (Finset.Ico N (2 * N)).filter
      (fun n : ℕ ↦ (n : ℤ) ≡ ν₀ [ZMOD (wTrickModulus N : ℤ)]),
    sonoMinorantInt N η ((n : ℤ) + h m) *
      maynardWeight h ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F n

/-- `sonoS1Sum` vanishes when the profile `F` is identically zero. -/
@[simp]
theorem sonoS1Sum_zero {k : ℕ} (h : Fin k → ℤ) (θ δ : ℝ) (ν₀ : ℤ) (N : ℕ) :
    sonoS1Sum h θ δ ν₀ N (0 : (Fin k → ℝ) → ℝ) = 0 := by
  simp [sonoS1Sum, maynardWeight_def, maynardLambda_def]

/-- `sonoS2Sum` vanishes when the profile `F` is identically zero. -/
@[simp]
theorem sonoS2Sum_zero {k : ℕ} (h : Fin k → ℤ) (θ η δ : ℝ) (ν₀ : ℤ) (N : ℕ) (m : Fin k) :
    sonoS2Sum h θ η δ ν₀ N (0 : (Fin k → ℝ) → ℝ) m = 0 := by
  simp [sonoS2Sum, maynardWeight_def, maynardLambda_def]

/-- Exact algebraic split `sonoSieveSum = (∑ m, sonoS2Sum ... m) - ρ * sonoS1Sum`. -/
theorem sonoSieveSum_eq_sum_s2_sub_s1 {k : ℕ} (h : Fin k → ℤ) (θ η δ : ℝ) (ν₀ : ℤ)
    (ρ N : ℕ) (F : (Fin k → ℝ) → ℝ) :
    sonoSieveSum h θ η δ ν₀ ρ N F =
      (∑ m : Fin k, sonoS2Sum h θ η δ ν₀ N F m) - (ρ : ℝ) * sonoS1Sum h θ δ ν₀ N F := by
  rw [sonoSieveSum_def, sonoS1Sum, Finset.mul_sum]
  simp_rw [sonoS2Sum, sub_mul, Finset.sum_mul, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

/-- Rewriting `maynardWeight` over `Nat.selbergSupportFinset k W ⌈R⌉₊`. -/
theorem maynardWeight_eq_sum_selbergSupport {k : ℕ} (h : Fin k → ℤ) (R : ℝ) (W : ℕ)
    (F : (Fin k → ℝ) → ℝ) (n : ℕ) :
    maynardWeight h R W F n =
      (∑ v ∈ (Nat.selbergSupportFinset k W ⌈R⌉₊).filter
          (fun v ↦ ∀ i, (v i : ℤ) ∣ (n : ℤ) + h i),
        maynardLambda R W F v) ^ 2 := by
  rw [maynardWeight_def]
  congr 1
  have hsub : (Nat.selbergSupportFinset k W ⌈R⌉₊).filter
      (fun v ↦ ∀ i, (v i : ℤ) ∣ (n : ℤ) + h i) ⊆
      (Fintype.piFinset fun _ : Fin k ↦ Finset.Ico 1 ⌈R⌉₊).filter
        (fun v ↦ ∀ i, (v i : ℤ) ∣ (n : ℤ) + h i) := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hv_s, hdvd⟩
    rcases Nat.mem_selbergSupportFinset_iff.mp hv_s with ⟨hlt, hsq, _⟩
    refine Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Ico.mpr ?_, hdvd⟩
    have hi_dvd : v i ∣ ∏ j, v j := Finset.dvd_prod_of_mem v (Finset.mem_univ i)
    exact ⟨Nat.pos_of_ne_zero (hsq.squarefree_of_dvd hi_dvd).ne_zero,
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) hi_dvd).trans_lt hlt⟩
  symm
  refine Finset.sum_subset hsub fun v hv hv_not ↦ ?_
  have hv_not_s : v ∉ Nat.selbergSupportFinset k W ⌈R⌉₊ := fun hmem ↦
    hv_not (Finset.mem_filter.mpr ⟨hmem, (Finset.mem_filter.mp hv).2⟩)
  rw [maynardLambda_eq_selbergTupleLambda, Nat.selbergTupleLambda_def]
  simp only [hv_not_s, ↓reduceIte]

/-- Swapped double-sum expansion of `sonoS1Sum`. -/
theorem sonoS1Sum_eq_double_sum {k : ℕ} (h : Fin k → ℤ) (θ δ : ℝ) (ν₀ : ℤ) (N : ℕ)
    (F : (Fin k → ℝ) → ℝ) :
    sonoS1Sum h θ δ ν₀ N F =
      ∑ v₁ ∈ Nat.selbergSupportFinset k (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊,
        ∑ v₂ ∈ Nat.selbergSupportFinset k (wTrickModulus N)
            ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊,
          maynardLambda ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F v₁ *
          maynardLambda ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F v₂ *
          (((Finset.Ico N (2 * N)).filter (fun n : ℕ ↦
            (n : ℤ) ≡ ν₀ [ZMOD (wTrickModulus N : ℤ)] ∧
            (∀ i : Fin k, (v₁ i : ℤ) ∣ (n : ℤ) + h i) ∧
            (∀ i : Fin k, (v₂ i : ℤ) ∣ (n : ℤ) + h i))).card : ℝ) := by
  set R_real := (N : ℝ) ^ (θ / 2 - δ)
  set R := ⌈R_real⌉₊
  set W := wTrickModulus N
  set D := Nat.selbergSupportFinset k W R
  set I_W := (Finset.Ico N (2 * N)).filter (fun n : ℕ ↦ (n : ℤ) ≡ ν₀ [ZMOD (W : ℤ)])
  rw [sonoS1Sum]
  have hterm : ∀ n ∈ I_W,
      maynardWeight h R_real W F n =
      ∑ v₁ ∈ D, ∑ v₂ ∈ D,
        if (∀ i : Fin k, (v₁ i : ℤ) ∣ (n : ℤ) + h i) ∧
            (∀ i : Fin k, (v₂ i : ℤ) ∣ (n : ℤ) + h i) then
          maynardLambda R_real W F v₁ * maynardLambda R_real W F v₂
        else 0 := fun n _ ↦ by
    rw [maynardWeight_eq_sum_selbergSupport, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
    by_cases h1 : ∀ i : Fin k, (v₁ i : ℤ) ∣ (n : ℤ) + h i
    · rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim]
      exact Finset.sum_congr rfl fun v₂ _ ↦ by simp [h1]
    · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]
      exact (Finset.sum_eq_zero fun v₂ _ ↦ by simp [h1]).symm
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v₂ _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, Finset.filter_filter]

/-- The $d_m = e_m = 1$ contribution $S_{2,A}^{(m)}$ to `sonoS2Sum`. -/
noncomputable def sonoS2ASum {d : ℕ} (h : Fin (d + 1) → ℤ) (θ η δ : ℝ) (ν₀ : ℤ)
    (N : ℕ) (F : (Fin (d + 1) → ℝ) → ℝ) (m : Fin (d + 1)) : ℝ :=
  ∑ v₁' ∈ Nat.selbergSupportFinset d (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊,
    ∑ v₂' ∈ Nat.selbergSupportFinset d (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊,
      maynardLambda ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F (m.insertNth 1 v₁') *
      maynardLambda ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F (m.insertNth 1 v₂') *
      ∑ n ∈ (Finset.Ico N (2 * N)).filter (fun n : ℕ ↦
          (n : ℤ) ≡ ν₀ [ZMOD (wTrickModulus N : ℤ)] ∧
          (∀ j : Fin d, (v₁' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)) ∧
          (∀ j : Fin d, (v₂' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j))),
        sonoMinorantInt N η ((n : ℤ) + h m)

/-- Definitional unfolding of `sonoS2ASum`. -/
theorem sonoS2ASum_def {d : ℕ} (h : Fin (d + 1) → ℤ) (θ η δ : ℝ) (ν₀ : ℤ)
    (N : ℕ) (F : (Fin (d + 1) → ℝ) → ℝ) (m : Fin (d + 1)) :
    sonoS2ASum h θ η δ ν₀ N F m =
      ∑ v₁' ∈ Nat.selbergSupportFinset d (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊,
        ∑ v₂' ∈ Nat.selbergSupportFinset d (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊,
          maynardLambda ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F (m.insertNth 1 v₁') *
          maynardLambda ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F (m.insertNth 1 v₂') *
          ∑ n ∈ (Finset.Ico N (2 * N)).filter (fun n : ℕ ↦
              (n : ℤ) ≡ ν₀ [ZMOD (wTrickModulus N : ℤ)] ∧
              (∀ j : Fin d, (v₁' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)) ∧
              (∀ j : Fin d, (v₂' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j))),
            sonoMinorantInt N η ((n : ℤ) + h m) := by rfl

/-- The cross $d_m = 1, e_m = p_1$ contribution $S_{2,AB}^{(m)}$ to `sonoS2Sum`. -/
noncomputable def sonoS2ABSum {d : ℕ} (h : Fin (d + 1) → ℤ) (θ η δ : ℝ) (ν₀ : ℤ)
    (N : ℕ) (F : (Fin (d + 1) → ℝ) → ℝ) (m : Fin (d + 1)) : ℝ :=
  ∑ p₁ ∈ (Finset.Ioo ⌊(N : ℝ) ^ η⌋₊ ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊).filter
      Nat.Prime,
    ∑ v₁' ∈ Nat.selbergSupportFinset d (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊,
      ∑ v₂' ∈ Nat.selbergSupportFinset d (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊,
        maynardLambda ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F (m.insertNth 1 v₁') *
        maynardLambda ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F (m.insertNth p₁ v₂') *
        (((Finset.Ico N (2 * N)).filter (fun n : ℕ ↦
          (n : ℤ) ≡ ν₀ [ZMOD (wTrickModulus N : ℤ)] ∧
          (∀ j : Fin d, (v₁' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)) ∧
          (∀ j : Fin d, (v₂' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)) ∧
          0 ≤ (n : ℤ) + h m ∧
          p₁ ∣ ((n : ℤ) + h m).toNat ∧
          (((n : ℤ) + h m).toNat / p₁).Prime ∧
          ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ < ((n : ℤ) + h m).toNat / p₁)).card : ℝ)

/-- Definitional unfolding of `sonoS2ABSum`. -/
theorem sonoS2ABSum_def {d : ℕ} (h : Fin (d + 1) → ℤ) (θ η δ : ℝ) (ν₀ : ℤ)
    (N : ℕ) (F : (Fin (d + 1) → ℝ) → ℝ) (m : Fin (d + 1)) :
    sonoS2ABSum h θ η δ ν₀ N F m =
      ∑ p₁ ∈ (Finset.Ioo ⌊(N : ℝ) ^ η⌋₊ ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊).filter
          Nat.Prime,
        ∑ v₁' ∈ Nat.selbergSupportFinset d (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊,
          ∑ v₂' ∈ Nat.selbergSupportFinset d (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊,
            maynardLambda ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F (m.insertNth 1 v₁') *
            maynardLambda ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F (m.insertNth p₁ v₂') *
            (((Finset.Ico N (2 * N)).filter (fun n : ℕ ↦
              (n : ℤ) ≡ ν₀ [ZMOD (wTrickModulus N : ℤ)] ∧
              (∀ j : Fin d, (v₁' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)) ∧
              (∀ j : Fin d, (v₂' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)) ∧
              0 ≤ (n : ℤ) + h m ∧
              p₁ ∣ ((n : ℤ) + h m).toNat ∧
              (((n : ℤ) + h m).toNat / p₁).Prime ∧
              ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ < ((n : ℤ) + h m).toNat / p₁)).card : ℝ) := by rfl

/-- The diagonal $d_m = e_m = p_1$ contribution $S_{2,B}^{(m)}$ to `sonoS2Sum`. -/
noncomputable def sonoS2BSum {d : ℕ} (h : Fin (d + 1) → ℤ) (θ η δ : ℝ) (ν₀ : ℤ)
    (N : ℕ) (F : (Fin (d + 1) → ℝ) → ℝ) (m : Fin (d + 1)) : ℝ :=
  ∑ p₁ ∈ (Finset.Ioo ⌊(N : ℝ) ^ η⌋₊ ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊).filter
      Nat.Prime,
    ∑ v₁' ∈ Nat.selbergSupportFinset d (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊,
      ∑ v₂' ∈ Nat.selbergSupportFinset d (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊,
        maynardLambda ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F (m.insertNth p₁ v₁') *
        maynardLambda ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F (m.insertNth p₁ v₂') *
        (((Finset.Ico N (2 * N)).filter (fun n : ℕ ↦
          (n : ℤ) ≡ ν₀ [ZMOD (wTrickModulus N : ℤ)] ∧
          (∀ j : Fin d, (v₁' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)) ∧
          (∀ j : Fin d, (v₂' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)) ∧
          0 ≤ (n : ℤ) + h m ∧
          p₁ ∣ ((n : ℤ) + h m).toNat ∧
          (((n : ℤ) + h m).toNat / p₁).Prime ∧
          ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ < ((n : ℤ) + h m).toNat / p₁)).card : ℝ)

/-- Definitional unfolding of `sonoS2BSum`. -/
theorem sonoS2BSum_def {d : ℕ} (h : Fin (d + 1) → ℤ) (θ η δ : ℝ) (ν₀ : ℤ)
    (N : ℕ) (F : (Fin (d + 1) → ℝ) → ℝ) (m : Fin (d + 1)) :
    sonoS2BSum h θ η δ ν₀ N F m =
      ∑ p₁ ∈ (Finset.Ioo ⌊(N : ℝ) ^ η⌋₊ ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊).filter
          Nat.Prime,
        ∑ v₁' ∈ Nat.selbergSupportFinset d (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊,
          ∑ v₂' ∈ Nat.selbergSupportFinset d (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊,
            maynardLambda ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F (m.insertNth p₁ v₁') *
            maynardLambda ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F (m.insertNth p₁ v₂') *
            (((Finset.Ico N (2 * N)).filter (fun n : ℕ ↦
              (n : ℤ) ≡ ν₀ [ZMOD (wTrickModulus N : ℤ)] ∧
              (∀ j : Fin d, (v₁' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)) ∧
              (∀ j : Fin d, (v₂' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)) ∧
              0 ≤ (n : ℤ) + h m ∧
              p₁ ∣ ((n : ℤ) + h m).toNat ∧
              (((n : ℤ) + h m).toNat / p₁).Prime ∧
              ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ < ((n : ℤ) + h m).toNat / p₁)).card : ℝ) := by rfl

/-- Swapping a double divisor sum weighted by a predicate `Q n` into a cardinality sum. -/
private lemma sum_swap_divisor_prod_card {d : ℕ} (I_W : Finset ℕ)
    (D_red : Finset (Fin d → ℕ)) (h' : Fin d → ℤ) (w₁ w₂ : (Fin d → ℕ) → ℝ)
    (Q : ℕ → Prop) [DecidablePred Q] :
    (∑ n ∈ I_W, if Q n then
        (∑ v₁' ∈ D_red,
            if ∀ j : Fin d, (v₁' j : ℤ) ∣ (n : ℤ) + h' j then w₁ v₁' else 0) *
        (∑ v₂' ∈ D_red,
            if ∀ j : Fin d, (v₂' j : ℤ) ∣ (n : ℤ) + h' j then w₂ v₂' else 0)
      else 0) =
    ∑ v₁' ∈ D_red, ∑ v₂' ∈ D_red,
      w₁ v₁' * w₂ v₂' *
        ((I_W.filter (fun n : ℕ ↦ (∀ j : Fin d, (v₁' j : ℤ) ∣ (n : ℤ) + h' j) ∧
          (∀ j : Fin d, (v₂' j : ℤ) ∣ (n : ℤ) + h' j) ∧ Q n)).card : ℝ) := by
  have hinner : ∀ n ∈ I_W,
      (if Q n then
        (∑ v₁' ∈ D_red,
            if ∀ j : Fin d, (v₁' j : ℤ) ∣ (n : ℤ) + h' j then w₁ v₁' else 0) *
        (∑ v₂' ∈ D_red,
            if ∀ j : Fin d, (v₂' j : ℤ) ∣ (n : ℤ) + h' j then w₂ v₂' else 0)
      else 0) =
      ∑ v₁' ∈ D_red, ∑ v₂' ∈ D_red,
        if (∀ j : Fin d, (v₁' j : ℤ) ∣ (n : ℤ) + h' j) ∧
            (∀ j : Fin d, (v₂' j : ℤ) ∣ (n : ℤ) + h' j) ∧ Q n then
          w₁ v₁' * w₂ v₂'
        else 0 := fun n _ ↦ by
    by_cases hQ : Q n
    · simp only [hQ, and_true, ↓reduceIte, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v₁' _ ↦ ?_
      rw [Finset.mul_sum]
      by_cases h1 : ∀ j : Fin d, (v₁' j : ℤ) ∣ (n : ℤ) + h' j
      · rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim]
        exact Finset.sum_congr rfl fun v₂' _ ↦ by
          by_cases h2 : ∀ j : Fin d, (v₂' j : ℤ) ∣ (n : ℤ) + h' j <;> simp [h1, h2]
      · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]
        exact Finset.sum_congr rfl fun v₂' _ ↦ by simp [h1]
    · simp only [hQ, and_false, ↓reduceIte]
      exact (Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ rfl).symm
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v₁' _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v₂' _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Exact decomposition $S_2^{(m)} = S_{2,A}^{(m)} + 2 S_{2,AB}^{(m)} + S_{2,B}^{(m)}$ whenever
$R_{\mathrm{real}} \le N^{1/2}$. -/
theorem sonoS2Sum_eq_A_add_two_AB_add_B {d : ℕ} (h : Fin (d + 1) → ℤ) {θ η δ : ℝ}
    (ν₀ : ℤ) {N : ℕ}
    (hR_le : (N : ℝ) ^ (θ / 2 - δ) ≤ (N : ℝ) ^ (1 / 2 : ℝ))
    (F : (Fin (d + 1) → ℝ) → ℝ) (m : Fin (d + 1)) :
    sonoS2Sum h θ η δ ν₀ N F m =
      sonoS2ASum h θ η δ ν₀ N F m + 2 * sonoS2ABSum h θ η δ ν₀ N F m +
        sonoS2BSum h θ η δ ν₀ N F m := by
  classical
  set R_real := (N : ℝ) ^ (θ / 2 - δ)
  set R := ⌈R_real⌉₊
  set W := wTrickModulus N
  set D_full := Nat.selbergSupportFinset (d + 1) W R
  set D_red := Nat.selbergSupportFinset d W R
  set I_W := (Finset.Ico N (2 * N)).filter (fun n : ℕ ↦ (n : ℤ) ≡ ν₀ [ZMOD (W : ℤ)])
  set P_R := (Finset.Ioo ⌊(N : ℝ) ^ η⌋₊ R).filter Nat.Prime
  let lam := maynardLambda R_real W F
  let A : ℕ → ℝ := fun n ↦
    ∑ v' ∈ D_red, if ∀ j : Fin d, (v' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j) then
      lam (m.insertNth 1 v') else 0
  let B : ℕ → ℕ → ℝ := fun p₁ n ↦
    ∑ v' ∈ D_red, if ∀ j : Fin d, (v' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j) then
      lam (m.insertNth p₁ v') else 0
  let isFact : ℕ → ℕ → Prop := fun p₁ n ↦
    0 ≤ (n : ℤ) + h m ∧ p₁ ∣ ((n : ℤ) + h m).toNat ∧
      (((n : ℤ) + h m).toNat / p₁).Prime ∧
      ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ < ((n : ℤ) + h m).toNat / p₁
  have hsum_fixed : ∀ (a : ℕ) (n : ℕ),
      (∑ v ∈ D_full.filter
          (fun v ↦ (∀ i, (v i : ℤ) ∣ (n : ℤ) + h i) ∧ v m = a), lam v) =
      if (a : ℤ) ∣ (n : ℤ) + h m then
        ∑ v' ∈ D_red, if ∀ j : Fin d, (v' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j) then
          lam (m.insertNth a v') else 0
      else 0 := by
    intro a n
    split_ifs with ha_dvd
    · rw [← Finset.sum_filter]
      set T_sub := (D_red.filter (fun v' ↦
          ∀ j : Fin d, (v' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j))).filter
        (fun v' ↦ m.insertNth (α := fun _ ↦ ℕ) a v' ∈ D_full)
      have hsub_eq :
          (∑ v' ∈ D_red.filter
              (fun v' ↦ ∀ j : Fin d, (v' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)),
            lam (m.insertNth a v')) =
          ∑ v' ∈ T_sub, lam (m.insertNth a v') := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun v' hv' hv'_not ↦ ?_
        have hnot : m.insertNth (α := fun _ ↦ ℕ) a v' ∉ D_full := fun hmem ↦
          hv'_not (Finset.mem_filter.mpr ⟨hv', hmem⟩)
        change maynardLambda R_real W F (m.insertNth a v') = 0
        rw [maynardLambda_eq_selbergTupleLambda, Nat.selbergTupleLambda_def]
        exact ite_eq_right_iff.mpr fun hmem ↦ (hnot hmem).elim
      rw [hsub_eq]
      refine Finset.sum_bij (fun v _ ↦ fun j ↦ v (m.succAbove j)) ?_ ?_ ?_ ?_
      · intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hv_s, hdvd, hvm⟩
        rcases Nat.mem_selbergSupportFinset_iff.mp hv_s with ⟨hlt, hsq, hcop⟩
        have hdvd_prod : (∏ j : Fin d, v (m.succAbove j)) ∣ (∏ i : Fin (d + 1), v i) := by
          rw [Fin.prod_univ_succAbove v m]; exact dvd_mul_left _ _
        have hmem_red : (fun j ↦ v (m.succAbove j)) ∈ D_red :=
          Nat.mem_selbergSupportFinset_iff.mpr
            ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) hdvd_prod).trans_lt hlt,
             hsq.squarefree_of_dvd hdvd_prod, hcop.coprime_dvd_left hdvd_prod⟩
        have hins : m.insertNth (α := fun _ ↦ ℕ) a (fun j ↦ v (m.succAbove j)) = v := by
          ext i
          by_cases hi : i = m
          · subst hi; simp [hvm]
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi; simp
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hmem_red, fun j ↦ hdvd (m.succAbove j)⟩,
           hins.symm ▸ hv_s⟩
      · intro v₁ hv₁ v₂ hv₂ heq
        have h1m := (Finset.mem_filter.mp hv₁).2.2
        have h2m := (Finset.mem_filter.mp hv₂).2.2
        ext i
        by_cases hi : i = m
        · subst hi; exact h1m.trans h2m.symm
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi; exact congrFun heq j
      · intro v' hv'
        rcases Finset.mem_filter.mp hv' with ⟨hv'1, hins_mem⟩
        rcases Finset.mem_filter.mp hv'1 with ⟨_, hdvd'⟩
        refine ⟨m.insertNth a v',
          Finset.mem_filter.mpr ⟨hins_mem, fun i ↦ ?_, by simp⟩, ?_⟩
        · by_cases hi : i = m
          · subst hi; simpa using ha_dvd
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi; simpa using hdvd' j
        · ext j; simp
      · intro v hv
        have hvm := (Finset.mem_filter.mp hv).2.2
        congr 1; ext i
        by_cases hi : i = m
        · subst hi; simp [hvm]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi; simp
    · apply Finset.sum_eq_zero
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨_, hdvd, hvm⟩
      exact absurd (hvm ▸ hdvd m) ha_dvd
  have hpointwise : ∀ n ∈ I_W,
      sonoMinorantInt N η ((n : ℤ) + h m) * maynardWeight h R_real W F n =
      sonoMinorantInt N η ((n : ℤ) + h m) * (A n) ^ 2 +
        2 * (∑ p₁ ∈ P_R, if isFact p₁ n then A n * B p₁ n else 0) +
        ∑ p₁ ∈ P_R, if isFact p₁ n then (B p₁ n) ^ 2 else 0 := by
    intro n _
    by_cases hpos : 0 ≤ (n : ℤ) + h m
    · rw [sonoMinorantInt_def]; simp only [hpos, ↓reduceIte, sonoMinorant_def]
      by_cases hmin : IsSonoMinorantNumber N η ((n : ℤ) + h m).toNat
      · simp only [hmin, ↓reduceIte, one_mul]
        rw [isSonoMinorantNumber_iff] at hmin
        rcases hmin with ⟨p₁, p₂, hp₁, hp₂, hp1_gt, hp1_le, hp2_gt, heq_z⟩
        have hsq_split : maynardWeight h R_real W F n =
            (A n + if p₁ ∈ P_R then B p₁ n else 0) ^ 2 := by
          rw [maynardWeight_eq_sum_selbergSupport]
          congr 1
          have hvm_cases :
              ∀ v ∈ D_full.filter (fun v ↦ ∀ i, (v i : ℤ) ∣ (n : ℤ) + h i),
              v m = 1 ∨ (p₁ ∈ P_R ∧ v m = p₁) := by
            intro v hv
            rcases Finset.mem_filter.mp hv with ⟨hv_s, hdvd⟩
            rcases Nat.mem_selbergSupportFinset_iff.mp hv_s with ⟨hlt, hsq, _⟩
            have hvm_lt_R : v m < R :=
              (Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero)
                (Finset.dvd_prod_of_mem v (Finset.mem_univ m))).trans_lt hlt
            have hvm_lt_real : (v m : ℝ) < R_real := Nat.lt_ceil.mp hvm_lt_R
            have hvm_dvd_nat : v m ∣ p₁ * p₂ := by
              have h1 := hdvd m
              have hz : (n : ℤ) + h m = (((n : ℤ) + h m).toNat : ℤ) :=
                (Int.toNat_of_nonneg hpos).symm
              rw [hz, heq_z] at h1
              exact Int.ofNat_dvd.mp h1
            have hvm_cop_p2 : (v m).Coprime p₂ :=
              (hp₂.coprime_iff_not_dvd.mpr fun h2 ↦ by
                have hle : p₂ ≤ v m :=
                  Nat.le_of_dvd (Nat.pos_of_ne_zero
                    (hsq.squarefree_of_dvd
                      (Finset.dvd_prod_of_mem v (Finset.mem_univ m))).ne_zero) h2
                have hle_r : (p₂ : ℝ) ≤ (v m : ℝ) := Nat.cast_le.mpr hle
                linarith).symm
            have hvm_dvd_p1 : v m ∣ p₁ := hvm_cop_p2.dvd_of_dvd_mul_right hvm_dvd_nat
            rcases (Nat.dvd_prime hp₁).mp hvm_dvd_p1 with h1 | h2
            · exact Or.inl h1
            · refine Or.inr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_Ioo.mpr ⟨?_, h2 ▸ hvm_lt_R⟩, hp₁⟩, h2⟩
              exact (Nat.floor_lt (by positivity)).mpr hp1_gt
          have hS1_eq :
              (∑ v ∈ D_full.filter
                (fun v ↦ (∀ i, (v i : ℤ) ∣ (n : ℤ) + h i) ∧ v m = 1), lam v) = A n := by
            rw [hsum_fixed 1 n]; simp; rfl
          by_cases hp1_mem : p₁ ∈ P_R
          · simp only [hp1_mem, ↓reduceIte]
            have hpart : D_full.filter (fun v ↦ ∀ i, (v i : ℤ) ∣ (n : ℤ) + h i) =
                D_full.filter (fun v ↦ (∀ i, (v i : ℤ) ∣ (n : ℤ) + h i) ∧ v m = 1) ∪
                D_full.filter
                  (fun v ↦ (∀ i, (v i : ℤ) ∣ (n : ℤ) + h i) ∧ v m = p₁) := by
              ext v
              simp only [Finset.mem_union, Finset.mem_filter]
              constructor
              · intro hv
                rcases hvm_cases v (Finset.mem_filter.mpr hv) with h1 | ⟨_, h2⟩
                · exact Or.inl ⟨hv.1, hv.2, h1⟩
                · exact Or.inr ⟨hv.1, hv.2, h2⟩
              · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
            have hdisj : Disjoint
                (D_full.filter (fun v ↦ (∀ i, (v i : ℤ) ∣ (n : ℤ) + h i) ∧ v m = 1))
                (D_full.filter
                  (fun v ↦ (∀ i, (v i : ℤ) ∣ (n : ℤ) + h i) ∧ v m = p₁)) :=
              Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
                have h1 := (Finset.mem_filter.mp hv1).2.2
                have h2 := (Finset.mem_filter.mp hv2).2.2
                have := hp₁.ne_one
                omega
            rw [hpart, Finset.sum_union hdisj, hS1_eq, hsum_fixed p₁ n]
            have hp1_dvd_z : (p₁ : ℤ) ∣ (n : ℤ) + h m := by
              rw [← Int.toNat_of_nonneg hpos, heq_z]
              exact Int.ofNat_dvd.mpr (dvd_mul_right p₁ p₂)
            simp only [hp1_dvd_z, ↓reduceIte]; rfl
          · simp only [hp1_mem, ↓reduceIte, add_zero]
            have hpart : D_full.filter (fun v ↦ ∀ i, (v i : ℤ) ∣ (n : ℤ) + h i) =
                D_full.filter (fun v ↦ (∀ i, (v i : ℤ) ∣ (n : ℤ) + h i) ∧ v m = 1) := by
              ext v
              simp only [Finset.mem_filter]
              constructor
              · intro hv
                rcases hvm_cases v (Finset.mem_filter.mpr hv) with h1 | ⟨hmem, _⟩
                · exact ⟨hv.1, hv.2, h1⟩
                · exact (hp1_mem hmem).elim
              · exact fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩
            rw [hpart, hS1_eq]
        have hisFact_iff : ∀ q ∈ P_R, isFact q n ↔ q = p₁ := by
          intro q hq
          have hq_pr : q.Prime := (Finset.mem_filter.mp hq).2
          have hq_lt : (q : ℝ) < R_real :=
            Nat.lt_ceil.mp (Finset.mem_Ioo.mp (Finset.mem_filter.mp hq).1).2
          constructor
          · rintro ⟨_, hqdvd, _, _⟩
            rw [heq_z] at hqdvd
            rcases hq_pr.dvd_mul.mp hqdvd with h1 | h2
            · exact (Nat.prime_dvd_prime_iff_eq hq_pr hp₁).mp h1
            · exfalso
              have hqe := (Nat.prime_dvd_prime_iff_eq hq_pr hp₂).mp h2
              subst hqe; linarith
          · intro hqe
            subst hqe
            refine ⟨hpos, heq_z ▸ dvd_mul_right q p₂, ?_, ?_⟩
            · rw [heq_z, Nat.mul_div_cancel_left p₂ hq_pr.pos]; exact hp₂
            · rw [heq_z, Nat.mul_div_cancel_left p₂ hq_pr.pos]
              exact (Nat.floor_lt (by positivity)).mpr hp2_gt
        have hsum_AB :
            (∑ q ∈ P_R, if isFact q n then A n * B q n else 0) =
            if p₁ ∈ P_R then A n * B p₁ n else 0 := by
          rw [Finset.sum_congr rfl fun q hq ↦ by rw [if_congr (hisFact_iff q hq) rfl rfl]]; simp
        have hsum_B :
            (∑ q ∈ P_R, if isFact q n then (B q n) ^ 2 else 0) =
            if p₁ ∈ P_R then (B p₁ n) ^ 2 else 0 := by
          rw [Finset.sum_congr rfl fun q hq ↦ by rw [if_congr (hisFact_iff q hq) rfl rfl]]; simp
        rw [hsq_split, hsum_AB, hsum_B]
        split_ifs <;> ring
      · simp only [hmin, ↓reduceIte, zero_mul, zero_add]
        have hno_fact : ∀ q ∈ P_R, ¬ isFact q n := by
          intro q hq ⟨_, hqdvd, hq2_pr, hq2_gt⟩
          rcases Finset.mem_filter.mp hq with ⟨hioo, hq_pr⟩
          rcases Finset.mem_Ioo.mp hioo with ⟨hq_gt, hq_lt⟩
          rw [isSonoMinorantNumber_iff] at hmin
          exact hmin ⟨q, ((n : ℤ) + h m).toNat / q, hq_pr, hq2_pr,
            (Nat.floor_lt (by positivity)).mp hq_gt,
            (Nat.lt_ceil.mp hq_lt).le.trans hR_le,
            (Nat.floor_lt (by positivity)).mp hq2_gt, (Nat.mul_div_cancel' hqdvd).symm⟩
        have h1 : (∑ q ∈ P_R, if isFact q n then A n * B q n else 0) = 0 :=
          Finset.sum_eq_zero fun q hq ↦ by simp only [hno_fact q hq, ↓reduceIte]
        have h2 : (∑ q ∈ P_R, if isFact q n then (B q n) ^ 2 else 0) = 0 :=
          Finset.sum_eq_zero fun q hq ↦ by simp only [hno_fact q hq, ↓reduceIte]
        rw [h1, h2]; ring
    · rw [sonoMinorantInt_def]; simp only [hpos, ↓reduceIte, zero_mul, zero_add]
      have hno_fact : ∀ q ∈ P_R, ¬ isFact q n := fun _ _ hf ↦ hpos hf.1
      have h1 : (∑ q ∈ P_R, if isFact q n then A n * B q n else 0) = 0 :=
        Finset.sum_eq_zero fun q hq ↦ by simp only [hno_fact q hq, ↓reduceIte]
      have h2 : (∑ q ∈ P_R, if isFact q n then (B q n) ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun q hq ↦ by simp only [hno_fact q hq, ↓reduceIte]
      rw [h1, h2]; ring
  rw [sonoS2Sum, Finset.sum_congr rfl hpointwise, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  have hA_eq :
      (∑ n ∈ I_W, sonoMinorantInt N η ((n : ℤ) + h m) * (A n) ^ 2) =
      sonoS2ASum h θ η δ ν₀ N F m := by
    rw [sonoS2ASum]
    have hinner : ∀ n ∈ I_W,
        sonoMinorantInt N η ((n : ℤ) + h m) * (A n) ^ 2 =
        ∑ v₁' ∈ D_red, ∑ v₂' ∈ D_red,
          if (∀ j : Fin d, (v₁' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)) ∧
              (∀ j : Fin d, (v₂' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)) then
            lam (m.insertNth 1 v₁') * lam (m.insertNth 1 v₂') *
              sonoMinorantInt N η ((n : ℤ) + h m)
          else 0 := fun n _ ↦ by
      dsimp only [A]
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v₁' _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v₂' _ ↦ ?_
      by_cases h1 : ∀ j : Fin d, (v₁' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)
      · by_cases h2 : ∀ j : Fin d, (v₂' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)
        · simp [h1, h2]; ring
        · simp [h1, h2]
      · simp [h1]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v₁' _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v₂' _ ↦ ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum, Finset.filter_filter]
  have hAB_eq :
      (∑ n ∈ I_W, ∑ p₁ ∈ P_R, if isFact p₁ n then A n * B p₁ n else 0) =
      sonoS2ABSum h θ η δ ν₀ N F m := by
    rw [sonoS2ABSum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [sum_swap_divisor_prod_card I_W D_red (fun j ↦ h (m.succAbove j))
      (fun v' ↦ lam (m.insertNth 1 v')) (fun v' ↦ lam (m.insertNth p₁ v')) (isFact p₁)]
    refine Finset.sum_congr rfl fun v₁' _ ↦ Finset.sum_congr rfl fun v₂' _ ↦ ?_
    rw [Finset.filter_filter]
  have hB_eq :
      (∑ n ∈ I_W, ∑ p₁ ∈ P_R, if isFact p₁ n then (B p₁ n) ^ 2 else 0) =
      sonoS2BSum h θ η δ ν₀ N F m := by
    rw [sonoS2BSum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    simp_rw [sq]
    rw [sum_swap_divisor_prod_card I_W D_red (fun j ↦ h (m.succAbove j))
      (fun v' ↦ lam (m.insertNth p₁ v')) (fun v' ↦ lam (m.insertNth p₁ v')) (isFact p₁)]
    refine Finset.sum_congr rfl fun v₁' _ ↦ Finset.sum_congr rfl fun v₂' _ ↦ ?_
    rw [Finset.filter_filter]
  rw [hA_eq, hAB_eq, hB_eq]

end PaperLib.SemiprimeSieve
