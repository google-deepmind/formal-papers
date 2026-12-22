module

public import PaperLib.NumberTheory.Sieve.SemiprimeSieve.SonoSieveCRT
public import PaperLib.NumberTheory.Sieve.SemiprimeSieve.SonoSieveDecomp

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import PaperLib.NumberTheory.Sieve.SemiprimeSieve.PrimeAsymptotics

/-!
# Error-Term Reductions for Sono's Multidimensional Sieve ($S_1$ and $S_{2,A}$)

This module defines the diagonalizable main-term sums `sonoS1Main`, `sonoS2AMain`,
`sonoS2ABMain`, and `sonoS2BMain`, proves reusable sieve-normalization and arithmetic helpers,
and proves that the error differences `(sonoS1Sum - sonoS1Main) / sonoNormFactor` and
`(sonoS2ASum - sonoS2AMain) / sonoNormFactor` converge to $0$ as $N \to \infty$ under
`BombieriVinogradovSemiprime θ`.

## Main declarations

- `sonoY`, `sonoS1Main`, `sonoS2AMain`, `sonoS2ABMain`, `sonoS2BMain`
- `eventually_sonoNormFactor_ge`, `tendsto_div_sonoNormFactor_zero_of_div_nat_zero`
- `tendsto_sonoS1_err_zero`, `tendsto_sonoS2A_err_zero`

## References

* Genheng Zhao, *A note on large clusters of $E_2$-numbers*, arXiv:2609.35548 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Finset SemiprimeSieve
open scoped Topology ArithmeticFunction.Moebius

namespace PaperLib.SemiprimeSieve

/-! ### 1. Main-term sieve forms and normalization helpers -/

/-- Supported Selberg profile $y(r) = \mathbf{1}_{r \in \mathcal{D}_k(W, \lceil R \rceil)}
F(\log r_1 / \log R, \dots, \log r_k / \log R)$. -/
noncomputable def sonoY {k : ℕ} (R_real : ℝ) (W : ℕ) (F : (Fin k → ℝ) → ℝ)
    (r : Fin k → ℕ) : ℝ :=
  if r ∈ Nat.selbergSupportFinset k W ⌈R_real⌉₊ then
    F (fun i ↦ Real.log (r i : ℝ) / Real.log R_real)
  else 0

/-- Definitional unfolding of `sonoY`. -/
theorem sonoY_def {k : ℕ} (R_real : ℝ) (W : ℕ) (F : (Fin k → ℝ) → ℝ) (r : Fin k → ℕ) :
    sonoY R_real W F r =
      if r ∈ Nat.selbergSupportFinset k W ⌈R_real⌉₊ then
        F (fun i ↦ Real.log (r i : ℝ) / Real.log R_real)
      else 0 := by rfl

/-- `sonoY` vanishes when the profile `F` is identically zero. -/
@[simp]
theorem sonoY_zero {k : ℕ} (R_real : ℝ) (W : ℕ) (r : Fin k → ℕ) :
    sonoY R_real W (0 : (Fin k → ℝ) → ℝ) r = 0 := by
  simp [sonoY]

/-- Support property of `sonoY`. -/
theorem sonoY_supp {k : ℕ} (R_real : ℝ) (W : ℕ) (F : (Fin k → ℝ) → ℝ) :
    ∀ r, sonoY R_real W F r ≠ 0 →
      (∏ i, r i) < ⌈R_real⌉₊ ∧ Squarefree (∏ i, r i) ∧ (∏ i, r i).Coprime W := by
  intro r hr
  have hmem : r ∈ Nat.selbergSupportFinset k W ⌈R_real⌉₊ := by
    by_contra hnot
    exact hr (by rw [sonoY]; simp only [hnot, ↓reduceIte])
  exact Nat.mem_selbergSupportFinset_iff.mp hmem

/-- Pointwise bound on `sonoY` from a global bound on `F`. -/
theorem abs_sonoY_le {k : ℕ} (R_real : ℝ) (W : ℕ)
    {F : (Fin k → ℝ) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hF_bd : ∀ u, |F u| ≤ M) (r : Fin k → ℕ) :
    |sonoY R_real W F r| ≤ M := by
  rw [sonoY]
  split_ifs
  · exact hF_bd _
  · rwa [abs_zero]

/-- The main-term cross-coprime quadratic form for $S_1$. -/
noncomputable def sonoS1Main {k : ℕ} (θ δ : ℝ) (N : ℕ) (F : (Fin k → ℝ) → ℝ) : ℝ :=
  ((N : ℝ) / (wTrickModulus N : ℝ)) *
    ∑ v₁ ∈ Nat.selbergSupportFinset k (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊,
      ∑ v₂ ∈ Nat.selbergSupportFinset k (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊,
        if ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂) then
          Nat.selbergTupleLambda (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊
            (sonoY ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F) v₁ *
          Nat.selbergTupleLambda (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊
            (sonoY ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F) v₂ /
          ∏ i : Fin k, (Nat.lcm (v₁ i) (v₂ i) : ℝ)
        else 0

/-- Definitional unfolding of `sonoS1Main`. -/
theorem sonoS1Main_def {k : ℕ} (θ δ : ℝ) (N : ℕ) (F : (Fin k → ℝ) → ℝ) :
    sonoS1Main θ δ N F =
      ((N : ℝ) / (wTrickModulus N : ℝ)) *
        ∑ v₁ ∈ Nat.selbergSupportFinset k (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊,
          ∑ v₂ ∈ Nat.selbergSupportFinset k (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊,
            if ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂) then
              Nat.selbergTupleLambda (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊
                (sonoY ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F) v₁ *
              Nat.selbergTupleLambda (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊
                (sonoY ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F) v₂ /
              ∏ i : Fin k, (Nat.lcm (v₁ i) (v₂ i) : ℝ)
            else 0 := by rfl

/-- The main-term cross-coprime bilinear form for $S_{2,A}^{(m)}$. -/
noncomputable def sonoS2AMain {d : ℕ} (θ η δ : ℝ) (N : ℕ)
    (F : (Fin (d + 1) → ℝ) → ℝ) (m : Fin (d + 1)) : ℝ :=
  (piBetaCoprime N η 1 / ((wTrickModulus N).totient : ℝ)) *
    ∑ v₁' ∈ Nat.selbergSupportFinset d (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊,
      ∑ v₂' ∈ Nat.selbergSupportFinset d (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊,
        if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
          Nat.selbergTupleLambda (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊
            (sonoY ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F) (m.insertNth 1 v₁') *
          Nat.selbergTupleLambda (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊
            (sonoY ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F) (m.insertNth 1 v₂') /
          ∏ j : Fin d, ((Nat.lcm (v₁' j) (v₂' j)).totient : ℝ)
        else 0

/-- Definitional unfolding of `sonoS2AMain`. -/
theorem sonoS2AMain_def {d : ℕ} (θ η δ : ℝ) (N : ℕ)
    (F : (Fin (d + 1) → ℝ) → ℝ) (m : Fin (d + 1)) :
    sonoS2AMain θ η δ N F m =
      (piBetaCoprime N η 1 / ((wTrickModulus N).totient : ℝ)) *
        ∑ v₁' ∈ Nat.selbergSupportFinset d (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊,
          ∑ v₂' ∈ Nat.selbergSupportFinset d (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊,
            if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
              Nat.selbergTupleLambda (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊
                (sonoY ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F) (m.insertNth 1 v₁') *
              Nat.selbergTupleLambda (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊
                (sonoY ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F) (m.insertNth 1 v₂') /
              ∏ j : Fin d, ((Nat.lcm (v₁' j) (v₂' j)).totient : ℝ)
            else 0 := by rfl

/-- The main-term cross-coprime bilinear form for $S_{2,AB}^{(m)}$. -/
noncomputable def sonoS2ABMain {d : ℕ} (θ η δ : ℝ) (N : ℕ)
    (F : (Fin (d + 1) → ℝ) → ℝ) (m : Fin (d + 1)) : ℝ :=
  ∑ p₁ ∈ (Finset.Ioo ⌊(N : ℝ) ^ η⌋₊ ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊).filter Nat.Prime,
    ((piFlat (N / p₁) : ℝ) / ((wTrickModulus N).totient : ℝ)) *
    (-((p₁ : ℝ) / ((p₁ - 1 : ℕ) : ℝ))) *
    ∑ v₁' ∈ Nat.selbergSupportFinset d (wTrickModulus N * p₁)
        ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊,
      ∑ v₂' ∈ Nat.selbergSupportFinset d (wTrickModulus N * p₁)
          ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊,
        if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
          Nat.selbergTupleLambda (wTrickModulus N * p₁) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊
            (coprimePerturbY (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ p₁
              (sonoY ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F)) (m.insertNth 1 v₁') *
          Nat.selbergTupleLambda (wTrickModulus N * p₁) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊
            (shiftPrimeY (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ p₁ m
              (sonoY ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F)) (m.insertNth 1 v₂') /
          ∏ j : Fin d, ((Nat.lcm (v₁' j) (v₂' j)).totient : ℝ)
        else 0

/-- Definitional unfolding of `sonoS2ABMain`. -/
theorem sonoS2ABMain_def {d : ℕ} (θ η δ : ℝ) (N : ℕ)
    (F : (Fin (d + 1) → ℝ) → ℝ) (m : Fin (d + 1)) :
    sonoS2ABMain θ η δ N F m =
      ∑ p₁ ∈ (Finset.Ioo ⌊(N : ℝ) ^ η⌋₊ ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊).filter Nat.Prime,
        ((piFlat (N / p₁) : ℝ) / ((wTrickModulus N).totient : ℝ)) *
        (-((p₁ : ℝ) / ((p₁ - 1 : ℕ) : ℝ))) *
        ∑ v₁' ∈ Nat.selbergSupportFinset d (wTrickModulus N * p₁)
            ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊,
          ∑ v₂' ∈ Nat.selbergSupportFinset d (wTrickModulus N * p₁)
              ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊,
            if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
              Nat.selbergTupleLambda (wTrickModulus N * p₁) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊
                (coprimePerturbY (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ p₁
                  (sonoY ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F)) (m.insertNth 1 v₁') *
              Nat.selbergTupleLambda (wTrickModulus N * p₁) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊
                (shiftPrimeY (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ p₁ m
                  (sonoY ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F)) (m.insertNth 1 v₂') /
              ∏ j : Fin d, ((Nat.lcm (v₁' j) (v₂' j)).totient : ℝ)
            else 0 := by rfl

/-- The main-term cross-coprime bilinear form for $S_{2,B}^{(m)}$. -/
noncomputable def sonoS2BMain {d : ℕ} (θ η δ : ℝ) (N : ℕ)
    (F : (Fin (d + 1) → ℝ) → ℝ) (m : Fin (d + 1)) : ℝ :=
  ∑ p₁ ∈ (Finset.Ioo ⌊(N : ℝ) ^ η⌋₊ ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊).filter Nat.Prime,
    ((piFlat (N / p₁) : ℝ) / ((wTrickModulus N).totient : ℝ)) *
    (-((p₁ : ℝ) / ((p₁ - 1 : ℕ) : ℝ))) ^ 2 *
    ∑ v₁' ∈ Nat.selbergSupportFinset d (wTrickModulus N * p₁)
        ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊,
      ∑ v₂' ∈ Nat.selbergSupportFinset d (wTrickModulus N * p₁)
          ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊,
        if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
          Nat.selbergTupleLambda (wTrickModulus N * p₁) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊
            (shiftPrimeY (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ p₁ m
              (sonoY ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F)) (m.insertNth 1 v₁') *
          Nat.selbergTupleLambda (wTrickModulus N * p₁) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊
            (shiftPrimeY (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ p₁ m
              (sonoY ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F)) (m.insertNth 1 v₂') /
          ∏ j : Fin d, ((Nat.lcm (v₁' j) (v₂' j)).totient : ℝ)
        else 0

/-- Definitional unfolding of `sonoS2BMain`. -/
theorem sonoS2BMain_def {d : ℕ} (θ η δ : ℝ) (N : ℕ)
    (F : (Fin (d + 1) → ℝ) → ℝ) (m : Fin (d + 1)) :
    sonoS2BMain θ η δ N F m =
      ∑ p₁ ∈ (Finset.Ioo ⌊(N : ℝ) ^ η⌋₊ ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊).filter Nat.Prime,
        ((piFlat (N / p₁) : ℝ) / ((wTrickModulus N).totient : ℝ)) *
        (-((p₁ : ℝ) / ((p₁ - 1 : ℕ) : ℝ))) ^ 2 *
        ∑ v₁' ∈ Nat.selbergSupportFinset d (wTrickModulus N * p₁)
            ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊,
          ∑ v₂' ∈ Nat.selbergSupportFinset d (wTrickModulus N * p₁)
              ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊,
            if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
              Nat.selbergTupleLambda (wTrickModulus N * p₁) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊
                (shiftPrimeY (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ p₁ m
                  (sonoY ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F)) (m.insertNth 1 v₁') *
              Nat.selbergTupleLambda (wTrickModulus N * p₁) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊
                (shiftPrimeY (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ p₁ m
                  (sonoY ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F)) (m.insertNth 1 v₂') /
              ∏ j : Fin d, ((Nat.lcm (v₁' j) (v₂' j)).totient : ℝ)
            else 0 := by rfl

/-- For $k \ge 1$ and $\delta < \theta/2$, `sonoNormFactor k θ δ N` grows at least linearly in
$N$: eventually $\mathrm{NF}(N) \ge c \cdot N$ with $c = \frac{2}{\theta - 2\delta}
(\theta/2 - \delta)^k > 0$. -/
theorem eventually_sonoNormFactor_ge {k : ℕ} (hk : 1 ≤ k) {θ δ : ℝ}
    (hδ₁ : δ < θ / 2) :
    ∀ᶠ N : ℕ in atTop,
      ((2 / (θ - 2 * δ)) * (θ / 2 - δ) ^ k) * (N : ℝ) ≤ sonoNormFactor k θ δ N := by
  have hexp : 0 < θ / 2 - δ := by linarith
  have hθδ : 0 < θ - 2 * δ := by linarith
  have hα : (0 : ℝ) < (k : ℝ) / ((k + 1 : ℕ) : ℝ) := by positivity
  have hW_o := (tendsto_wTrickModulus_div_log_rpow_zero hα).eventually
    (Iio_mem_nhds zero_lt_one)
  filter_upwards [hW_o, eventually_ge_atTop 3] with N hW_lt hN3
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hW_pos : (0 : ℝ) < wTrickModulus N := Nat.cast_pos.mpr (wTrickModulus_pos N)
  have hW_lt' : (wTrickModulus N : ℝ) < (Real.log (N : ℝ)) ^ ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) :=
    (div_lt_one (Real.rpow_pos_of_pos hlogN_pos _)).mp hW_lt
  have hW_pow : (wTrickModulus N : ℝ) ^ (k + 1) ≤ (Real.log (N : ℝ)) ^ k := by
    have h1 := pow_le_pow_left₀ hW_pos.le hW_lt'.le (k + 1)
    rw [← Real.rpow_natCast ((Real.log (N : ℝ)) ^ _), ← Real.rpow_mul hlogN_pos.le,
      div_mul_cancel₀ _ (by positivity), Real.rpow_natCast] at h1
    exact h1
  rw [sonoNormFactor_def, Real.log_rpow (by linarith), mul_pow]
  have htot1 : (1 : ℝ) ≤ ((wTrickModulus N).totient : ℝ) ^ k :=
    one_le_pow₀ (Nat.one_le_cast.mpr (totient_wTrickModulus_pos N))
  have hratio : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ k / (wTrickModulus N : ℝ) ^ (k + 1) :=
    (one_le_div (pow_pos hW_pos _)).mpr hW_pow
  calc ((2 / (θ - 2 * δ)) * (θ / 2 - δ) ^ k) * (N : ℝ)
      = ((2 / (θ - 2 * δ)) * (θ / 2 - δ) ^ k * (N : ℝ)) * 1 * 1 := by ring
    _ ≤ ((2 / (θ - 2 * δ)) * (θ / 2 - δ) ^ k * (N : ℝ)) *
          ((wTrickModulus N).totient : ℝ) ^ k *
          ((Real.log (N : ℝ)) ^ k / (wTrickModulus N : ℝ) ^ (k + 1)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left htot1 (by positivity)) hratio
          zero_le_one (by positivity)
    _ = (2 / (θ - 2 * δ)) *
          (((wTrickModulus N).totient : ℝ) ^ k * (N : ℝ) *
            ((θ / 2 - δ) ^ k * (Real.log (N : ℝ)) ^ k)) /
          (wTrickModulus N : ℝ) ^ (k + 1) := by ring

/-- Reduction helper: if $|f(N)| / N \to 0$, then
$f(N) / \mathrm{sonoNormFactor}\,k\,\theta\,\delta\,N \to 0$. -/
theorem tendsto_div_sonoNormFactor_zero_of_div_nat_zero {k : ℕ} (hk : 1 ≤ k)
    {θ δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < θ / 2) {f : ℕ → ℝ}
    (hf : Tendsto (fun N : ℕ ↦ |f N| / (N : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ f N / sonoNormFactor k θ δ N) atTop (𝓝 0) := by
  set c := (2 / (θ - 2 * δ)) * (θ / 2 - δ) ^ k
  have hc : 0 < c := by
    have : 0 < θ - 2 * δ := by linarith
    have : 0 < θ / 2 - δ := by linarith
    positivity
  have hzero : Tendsto (fun N : ℕ ↦ c⁻¹ * (|f N| / (N : ℝ))) atTop (𝓝 0) := by
    simpa using hf.const_mul c⁻¹
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [eventually_sonoNormFactor_ge hk hδ₁, eventually_ge_atTop 2] with N hNF hN2
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNF_pos : 0 < sonoNormFactor k θ δ N := sonoNormFactor_pos k hN2 hδ₀ (by linarith)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hNF_pos]
  calc |f N| / sonoNormFactor k θ δ N
      ≤ |f N| / (c * (N : ℝ)) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hc hN_pos) hNF
    _ = c⁻¹ * (|f N| / (N : ℝ)) := by field_simp

/-- Standard polylogarithmic decay: $(1 + \log N)^A / N^\alpha \to 0$ for every $\alpha > 0$,
$A \in \mathbb{N}$. -/
theorem tendsto_log_pow_div_rpow_zero {α : ℝ} (hα : 0 < α) (A : ℕ) :
    Tendsto (fun N : ℕ ↦ (1 + Real.log (N : ℝ)) ^ A / (N : ℝ) ^ α) atTop (𝓝 0) := by
  rcases eq_or_ne A 0 with rfl | hA
  · simp only [pow_zero]
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (-α)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hα
    have h2 : Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ α)⁻¹) atTop (𝓝 0) := by
      refine (h1.comp tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      simp [Real.rpow_neg (Nat.cast_nonneg N)]
    simpa [one_div] using h2
  · have hαA : 0 < α / (A : ℝ) := div_pos hα (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA))
    have hlog := (isLittleO_log_rpow_atTop hαA).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ) ^ (α / (A : ℝ))) atTop (𝓝 0) := by
      have h1 := (tendsto_rpow_neg_atTop hαA).comp tendsto_natCast_atTop_atTop
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      simp [Real.rpow_neg (Nat.cast_nonneg N), one_div]
    have hsum : Tendsto (fun N : ℕ ↦ (1 + Real.log (N : ℝ)) / (N : ℝ) ^ (α / (A : ℝ)))
        atTop (𝓝 0) := by
      have h := hinv.add hlog
      simp only [add_zero] at h
      exact h.congr fun N ↦ by simp only [Function.comp_apply]; ring
    have hpow : Tendsto (fun N : ℕ ↦ ((1 + Real.log (N : ℝ)) / (N : ℝ) ^ (α / (A : ℝ))) ^ A)
        atTop (𝓝 0) := by
      simpa [zero_pow hA] using hsum.pow A
    refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    rw [div_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hN_nn,
      div_mul_cancel₀ _ (by positivity)]

/-- Simultaneous divisibility by $a$ and $b$ in $\mathbb{Z}$ is equivalent to divisibility by
$\mathrm{lcm}(a, b)$. -/
theorem int_dvd_and_iff_lcm_dvd (a b : ℕ) (z : ℤ) :
    ((a : ℤ) ∣ z ∧ (b : ℤ) ∣ z) ↔ ((Nat.lcm a b : ℕ) : ℤ) ∣ z := by
  simp only [Int.ofNat_dvd_left]
  exact ⟨fun ⟨h1, h2⟩ ↦ Nat.lcm_dvd h1 h2,
    fun h ↦ ⟨(Nat.dvd_lcm_left a b).trans h, (Nat.dvd_lcm_right a b).trans h⟩⟩

/-- For squarefree pairwise-coprime tuples `v₁, v₂` in `Nat.selbergSupportFinset`, the
coordinatewise `lcm` tuple is positive, pairwise coprime, coprime to `W`, and has multiplicative
totient. -/
theorem cross_coprime_lcm_basic {d W R₁ R₂ : ℕ} {v₁ v₂ : Fin d → ℕ}
    (hv₁ : v₁ ∈ Nat.selbergSupportFinset d W R₁)
    (hv₂ : v₂ ∈ Nat.selbergSupportFinset d W R₂)
    (hcross : ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂)) :
    (∀ j, 0 < Nat.lcm (v₁ j) (v₂ j)) ∧
    (Pairwise fun i j ↦ (Nat.lcm (v₁ i) (v₂ i)).Coprime (Nat.lcm (v₁ j) (v₂ j))) ∧
    (∀ j, (Nat.lcm (v₁ j) (v₂ j)).Coprime W) ∧
    (∏ j : Fin d, Nat.lcm (v₁ j) (v₂ j)).totient =
      ∏ j : Fin d, (Nat.lcm (v₁ j) (v₂ j)).totient := by
  rcases Nat.mem_selbergSupportFinset_iff.mp hv₁ with ⟨_, h1_sq, h1_cop⟩
  rcases Nat.mem_selbergSupportFinset_iff.mp hv₂ with ⟨_, h2_sq, h2_cop⟩
  have h1_pos : ∀ j, 0 < v₁ j := fun j ↦ Nat.pos_of_ne_zero
    (h1_sq.squarefree_of_dvd (Finset.dvd_prod_of_mem v₁ (Finset.mem_univ j))).ne_zero
  have h2_pos : ∀ j, 0 < v₂ j := fun j ↦ Nat.pos_of_ne_zero
    (h2_sq.squarefree_of_dvd (Finset.dvd_prod_of_mem v₂ (Finset.mem_univ j))).ne_zero
  have hlcm_pos : ∀ j, 0 < Nat.lcm (v₁ j) (v₂ j) := fun j ↦
    Nat.pos_of_ne_zero (Nat.lcm_ne_zero (h1_pos j).ne' (h2_pos j).ne')
  have hpair1 : Pairwise fun i j ↦ (v₁ i).Coprime (v₁ j) := fun i j hij ↦ by
    have hdvd : v₁ i * v₁ j ∣ ∏ l, v₁ l := by
      have := Finset.prod_dvd_prod_of_subset {i, j} Finset.univ v₁ (Finset.subset_univ _)
      rwa [Finset.prod_pair hij] at this
    exact Nat.coprime_of_squarefree_mul (h1_sq.squarefree_of_dvd hdvd)
  have hpair2 : Pairwise fun i j ↦ (v₂ i).Coprime (v₂ j) := fun i j hij ↦ by
    have hdvd : v₂ i * v₂ j ∣ ∏ l, v₂ l := by
      have := Finset.prod_dvd_prod_of_subset {i, j} Finset.univ v₂ (Finset.subset_univ _)
      rwa [Finset.prod_pair hij] at this
    exact Nat.coprime_of_squarefree_mul (h2_sq.squarefree_of_dvd hdvd)
  have hlcm_pair : Pairwise fun i j ↦
      (Nat.lcm (v₁ i) (v₂ i)).Coprime (Nat.lcm (v₁ j) (v₂ j)) := fun i j hij ↦
    Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd_mul _ _)
      (Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul _ _)
        (((hpair1 hij).mul_right (hcross i j hij)).mul_left
          ((hcross j i hij.symm).symm.mul_right (hpair2 hij))))
  have hlcm_copW : ∀ j, (Nat.lcm (v₁ j) (v₂ j)).Coprime W := fun j ↦
    ((h1_cop.coprime_dvd_left (Finset.dvd_prod_of_mem v₁ (Finset.mem_univ j))).mul_left
      (h2_cop.coprime_dvd_left
        (Finset.dvd_prod_of_mem v₂ (Finset.mem_univ j)))).coprime_dvd_left (Nat.lcm_dvd_mul _ _)
  have htot : (∏ j : Fin d, Nat.lcm (v₁ j) (v₂ j)).totient =
      ∏ j : Fin d, (Nat.lcm (v₁ j) (v₂ j)).totient := by
    have haux : ∀ (T : Finset (Fin d)),
        (∏ j ∈ T, Nat.lcm (v₁ j) (v₂ j)).totient =
          ∏ j ∈ T, (Nat.lcm (v₁ j) (v₂ j)).totient := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a T ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Nat.totient_mul (Nat.Coprime.prod_right fun b hb ↦
            hlcm_pair (ne_of_mem_of_not_mem hb ha).symm), ih]
    exact haux Finset.univ
  exact ⟨hlcm_pos, hlcm_pair, hlcm_copW, htot⟩

/-- Number of distinct prime factors bound: $\omega(q) \le 2 \log q$ for $q \ge 1$. -/
theorem card_primeFactors_le_two_log {q : ℕ} (hq : 1 ≤ q) :
    (q.primeFactors.card : ℝ) ≤ 2 * Real.log (q : ℝ) := by
  have h2pow : 2 ^ q.primeFactors.card ≤ q := by
    calc 2 ^ q.primeFactors.card
        = ∏ _p ∈ q.primeFactors, (2 : ℕ) := by simp
      _ ≤ ∏ p ∈ q.primeFactors, p :=
          Finset.prod_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have hlog : (q.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log (q : ℝ) := by
    have h1 : ((2 ^ q.primeFactors.card : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast h2pow
    have h2 := Real.log_le_log (by positivity) h1
    simpa [Nat.cast_pow, Real.log_pow] using h2
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have he4 : Real.exp 1 ≤ (2 : ℝ) ^ 2 := by linarith [Real.exp_one_lt_d9]
    have hle := Real.log_le_log (Real.exp_pos 1) he4
    rw [Real.log_exp, Real.log_pow] at hle
    norm_num at hle
    linarith
  nlinarith [Nat.cast_nonneg (α := ℝ) q.primeFactors.card]

/-- Elementary harmonic bound: $\sum_{p \in (a, R)\text{ prime}} 1/p \le 1 + \log R$ for
$R \ge 1$. -/
theorem sum_prime_Ioo_inv_le_one_add_log {a R : ℕ} (hR : 1 ≤ R) :
    (∑ p ∈ (Finset.Ioo a R).filter Nat.Prime, (p : ℝ)⁻¹) ≤ 1 + Real.log (R : ℝ) := by
  have hsub : (Finset.Ioo a R).filter Nat.Prime ⊆ Finset.Icc 1 R := fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨hioo, hp_pr⟩
    exact Finset.mem_Icc.mpr ⟨hp_pr.one_le, (Finset.mem_Ioo.mp hioo).2.le⟩
  have hharm : (∑ k ∈ Finset.Icc 1 R, (k : ℝ)⁻¹) ≤ 1 + Real.log (R : ℝ) := by
    clear hsub a
    induction R with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
        have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have hstep : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
          have hsub_log :
              Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) =
                -Real.log ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
            rw [Real.log_div hm_pos.ne' (by positivity)]; ring
          rw [hsub_log]
          have hle := Real.log_le_sub_one_of_pos
            (div_pos hm_pos (by positivity : (0 : ℝ) < (m + 1 : ℕ)))
          have halg : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ)⁻¹ := by
            push_cast; field_simp; ring
          linarith
        linarith [ih hm1]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans hharm

/-! ### 2. Error-term limit for $S_1$ -/

/-- The error difference `(sonoS1Sum - sonoS1Main) / sonoNormFactor` tends to $0$. -/
theorem tendsto_sonoS1_err_zero
    {k : ℕ} (hk : 1 ≤ k) {h : Fin k → ℤ} (hh : Function.Injective h)
    {θ δ : ℝ} (hθ₁ : θ ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ < θ / 2)
    {F : (Fin k → ℝ) → ℝ} (hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F)
    (hF_supp : ∀ u, u ∉ simplexRk k → F u = 0)
    (ν₀ : ℕ → ℤ) :
    Tendsto
      (fun N : ℕ ↦
        (sonoS1Sum h θ δ (ν₀ N) N F - sonoS1Main θ δ N F) / sonoNormFactor k θ δ N)
      atTop (𝓝 0) := by
  obtain ⟨M_F, _, hM_F, _, hF_bd, _⟩ :=
    exists_bound_and_lipschitz_of_contDiff_simplexRk hF_smooth hF_supp
  refine tendsto_div_sonoNormFactor_zero_of_div_nat_zero hk hδ₀ hδ₁ ?_
  set A : ℕ := 2 * (k + 1) + 2 * 2 ^ k
  set C : ℝ := 4 * (M_F * 24 ^ (k + 1)) ^ 2 * 4 ^ (2 * 2 ^ k)
  have hdec : Tendsto (fun N : ℕ ↦ C * ((1 + Real.log (N : ℝ)) ^ A / (N : ℝ) ^ (2 * δ)))
      atTop (𝓝 0) := by
    simpa using (tendsto_log_pow_div_rpow_zero (by linarith : 0 < 2 * δ) A).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hdec
  have hcut := tendsto_wTrickCutoff_atTop.eventually (eventually_ge_atTop ((tupleDiam h : ℝ) + 1))
  have hR_large : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ (N : ℝ) ^ (θ / 2 - δ) :=
    ((tendsto_rpow_atTop (by linarith : 0 < θ / 2 - δ)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)
  filter_upwards [hcut, hR_large, eventually_ge_atTop 4] with N hcutN hR2 hN4
  set R_real := (N : ℝ) ^ (θ / 2 - δ)
  set R := ⌈R_real⌉₊
  set W := wTrickModulus N
  set D := Nat.selbergSupportFinset k W R
  set y := sonoY R_real W F
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hR_pos : 1 ≤ R := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    have hle : R_real ≤ (R : ℝ) := Nat.le_ceil R_real
    rw [h0] at hle; simp at hle; linarith
  have hR_le_2 : (R : ℝ) ≤ 2 * R_real := by
    have := (Nat.ceil_lt_add_one (by linarith : 0 ≤ R_real)).le; linarith
  have hR_le_N : (R : ℝ) ≤ (N : ℝ) := by
    have h1 : R_real ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith)
    have h2 : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) / 2 := by
      rw [← Real.sqrt_eq_rpow]
      have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
      nlinarith [Real.sq_sqrt hN_pos.le, Real.sqrt_nonneg (N : ℝ)]
    linarith
  have hW_diam : ∀ p : ℕ, p.Prime → p ≤ tupleDiam h → p ∣ W := fun p hp hle ↦
    prime_dvd_wTrickModulus_of_le hp (by
      have : (p : ℝ) ≤ tupleDiam h := by exact_mod_cast hle
      exact Nat.le_floor (by linarith))
  have hlam_eq : ∀ v, maynardLambda R_real W F v = Nat.selbergTupleLambda W R y v := fun v ↦
    maynardLambda_eq_selbergTupleLambda W F v
  have hlam_bd : ∀ v, |Nat.selbergTupleLambda W R y v| ≤
      M_F * (24 * (1 + Real.log (N : ℝ))) ^ (k + 1) := fun v ↦
    (abs_selbergTupleLambda_le hR_pos hM_F (abs_sonoY_le R_real W hM_F hF_bd) v).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by gcongr) (k + 1)) hM_F)
  rw [sonoS1Sum_eq_double_sum, sonoS1Main, Finset.mul_sum]
  simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ v₁ ∈ D, ∀ v₂ ∈ D,
      |maynardLambda R_real W F v₁ * maynardLambda R_real W F v₂ *
          (((Finset.Ico N (2 * N)).filter (fun n : ℕ ↦
            (n : ℤ) ≡ ν₀ N [ZMOD (W : ℤ)] ∧
            (∀ i : Fin k, (v₁ i : ℤ) ∣ (n : ℤ) + h i) ∧
            (∀ i : Fin k, (v₂ i : ℤ) ∣ (n : ℤ) + h i))).card : ℝ) -
        ((N : ℝ) / (W : ℝ)) *
          (if ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂) then
            Nat.selbergTupleLambda W R y v₁ * Nat.selbergTupleLambda W R y v₂ /
              ∏ i : Fin k, (Nat.lcm (v₁ i) (v₂ i) : ℝ)
          else 0)| ≤
      (M_F * (24 * (1 + Real.log (N : ℝ))) ^ (k + 1)) ^ 2 := by
    intro v₁ hv₁ v₂ hv₂
    rw [hlam_eq v₁, hlam_eq v₂]
    split_ifs with hcross
    · obtain ⟨hlcm_pos, hlcm_pair, hlcm_copW, _⟩ := cross_coprime_lcm_basic hv₁ hv₂ hcross
      obtain ⟨a₀, _, _, hiff⟩ :=
        exists_modEq_system_iff hlcm_pair hlcm_copW (ν₀ N) h
      set Q := W * ∏ i : Fin k, Nat.lcm (v₁ i) (v₂ i)
      have hQ1 : 1 ≤ Q := Nat.mul_pos (wTrickModulus_pos N)
        (Finset.prod_pos fun i _ ↦ hlcm_pos i)
      have hfilt_eq :
          (Finset.Ico N (2 * N)).filter (fun n : ℕ ↦
            (n : ℤ) ≡ ν₀ N [ZMOD (W : ℤ)] ∧
            (∀ i : Fin k, (v₁ i : ℤ) ∣ (n : ℤ) + h i) ∧
            (∀ i : Fin k, (v₂ i : ℤ) ∣ (n : ℤ) + h i)) =
          (Finset.Ico N (2 * N)).filter (fun n : ℕ ↦ (n : ℤ) ≡ a₀ [ZMOD (Q : ℤ)]) := by
        ext n
        simp only [Finset.mem_filter]
        refine and_congr_right fun _ ↦ ?_
        rw [← hiff (n : ℤ)]
        refine and_congr_right fun _ ↦ ?_
        simp_rw [← int_dvd_and_iff_lcm_dvd]
        exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩, fun hall ↦ ⟨fun i ↦ (hall i).1, fun i ↦ (hall i).2⟩⟩
      rw [hfilt_eq]
      have hrew :
          Nat.selbergTupleLambda W R y v₁ * Nat.selbergTupleLambda W R y v₂ *
            (((Finset.Ico N (2 * N)).filter
              (fun n : ℕ ↦ (n : ℤ) ≡ a₀ [ZMOD (Q : ℤ)])).card : ℝ) -
          (N : ℝ) / (W : ℝ) *
            (Nat.selbergTupleLambda W R y v₁ * Nat.selbergTupleLambda W R y v₂ /
              ∏ i : Fin k, (Nat.lcm (v₁ i) (v₂ i) : ℝ)) =
          (Nat.selbergTupleLambda W R y v₁ * Nat.selbergTupleLambda W R y v₂) *
            ((((Finset.Ico N (2 * N)).filter
              (fun n : ℕ ↦ (n : ℤ) ≡ a₀ [ZMOD (Q : ℤ)])).card : ℝ) -
              (N : ℝ) / (Q : ℝ)) := by
        have hQ_cast : (Q : ℝ) = (W : ℝ) * ∏ i : Fin k, (Nat.lcm (v₁ i) (v₂ i) : ℝ) := by
          simp [Q, Nat.cast_mul, Nat.cast_prod]
        rw [hQ_cast]; ring
      rw [hrew, abs_mul, abs_mul]
      calc |Nat.selbergTupleLambda W R y v₁| * |Nat.selbergTupleLambda W R y v₂| *
              |(((Finset.Ico N (2 * N)).filter
                (fun n : ℕ ↦ (n : ℤ) ≡ a₀ [ZMOD (Q : ℤ)])).card : ℝ) -
                (N : ℝ) / (Q : ℝ)|
          ≤ (M_F * (24 * (1 + Real.log (N : ℝ))) ^ (k + 1)) *
              (M_F * (24 * (1 + Real.log (N : ℝ))) ^ (k + 1)) * 1 :=
            mul_le_mul (mul_le_mul (hlam_bd v₁) (hlam_bd v₂) (abs_nonneg _) (by positivity))
              (abs_card_Ico_modEq_sub_div_le N hQ1 a₀) (abs_nonneg _) (by positivity)
        _ = (M_F * (24 * (1 + Real.log (N : ℝ))) ^ (k + 1)) ^ 2 := by ring
    · simp only [mul_zero, sub_zero]
      have hempty :
          (Finset.Ico N (2 * N)).filter (fun n : ℕ ↦
            (n : ℤ) ≡ ν₀ N [ZMOD (W : ℤ)] ∧
            (∀ i : Fin k, (v₁ i : ℤ) ∣ (n : ℤ) + h i) ∧
            (∀ i : Fin k, (v₂ i : ℤ) ∣ (n : ℤ) + h i)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro n _ ⟨_, h1, h2⟩
        exact hcross (cross_coprime_of_dvd_shifted hh hW_diam hv₁ hv₂ h1 h2)
      rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero, abs_zero]
      positivity
  have hsum_le :
      |∑ v₁ ∈ D, ∑ v₂ ∈ D,
        (maynardLambda R_real W F v₁ * maynardLambda R_real W F v₂ *
            (((Finset.Ico N (2 * N)).filter (fun n : ℕ ↦
              (n : ℤ) ≡ ν₀ N [ZMOD (W : ℤ)] ∧
              (∀ i : Fin k, (v₁ i : ℤ) ∣ (n : ℤ) + h i) ∧
              (∀ i : Fin k, (v₂ i : ℤ) ∣ (n : ℤ) + h i))).card : ℝ) -
          ((N : ℝ) / (W : ℝ)) *
            (if ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂) then
              Nat.selbergTupleLambda W R y v₁ * Nat.selbergTupleLambda W R y v₂ /
                ∏ i : Fin k, (Nat.lcm (v₁ i) (v₂ i) : ℝ)
            else 0))| ≤
      ((D.card : ℝ) ^ 2) * (M_F * (24 * (1 + Real.log (N : ℝ))) ^ (k + 1)) ^ 2 := by
    calc _ ≤ ∑ v₁ ∈ D, ∑ v₂ ∈ D, |_| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _v₁ ∈ D, ∑ _v₂ ∈ D, (M_F * (24 * (1 + Real.log (N : ℝ))) ^ (k + 1)) ^ 2 :=
          Finset.sum_le_sum fun v₁ hv₁ ↦ Finset.sum_le_sum fun v₂ hv₂ ↦ hterm v₁ hv₁ v₂ hv₂
      _ = ((D.card : ℝ) ^ 2) * (M_F * (24 * (1 + Real.log (N : ℝ))) ^ (k + 1)) ^ 2 := by
          simp [sq]; ring
  have hcard_le : (D.card : ℝ) ≤ (2 * R_real) * (4 * (1 + Real.log (N : ℝ))) ^ (2 ^ k) :=
    (card_selbergSupportFinset_le k W hR_pos).trans
      (mul_le_mul hR_le_2 (pow_le_pow_left₀ (by positivity) (by gcongr) _)
        (by positivity) (by positivity))
  have hR_sq_le : (2 * R_real) ^ 2 ≤ 4 * (N : ℝ) ^ (1 - 2 * δ) := by
    have hpow : R_real ^ 2 = (N : ℝ) ^ (θ - 2 * δ) := by
      dsimp [R_real]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
      congr 1; push_cast; ring
    have hle : (N : ℝ) ^ (θ - 2 * δ) ≤ (N : ℝ) ^ (1 - 2 * δ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith)
    nlinarith [hpow, hle]
  calc _ / (N : ℝ)
      ≤ ((D.card : ℝ) ^ 2) * (M_F * (24 * (1 + Real.log (N : ℝ))) ^ (k + 1)) ^ 2 / (N : ℝ) :=
        div_le_div_of_nonneg_right hsum_le hN_pos.le
    _ ≤ (((2 * R_real) * (4 * (1 + Real.log (N : ℝ))) ^ (2 ^ k)) ^ 2) *
          (M_F * (24 * (1 + Real.log (N : ℝ))) ^ (k + 1)) ^ 2 / (N : ℝ) := by
        gcongr
    _ ≤ (4 * (N : ℝ) ^ (1 - 2 * δ) * ((4 * (1 + Real.log (N : ℝ))) ^ (2 ^ k)) ^ 2) *
          (M_F * (24 * (1 + Real.log (N : ℝ))) ^ (k + 1)) ^ 2 / (N : ℝ) := by
        gcongr
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hR_sq_le (sq_nonneg _)
    _ = C * ((1 + Real.log (N : ℝ)) ^ A / (N : ℝ) ^ (2 * δ)) := by
        have hN_split : (N : ℝ) ^ (1 - 2 * δ) / (N : ℝ) = ((N : ℝ) ^ (2 * δ))⁻¹ := by
          rw [Real.rpow_sub hN_pos, Real.rpow_one, div_div, mul_comm, ← div_div,
            div_self hN_pos.ne', one_div]
        have hpow_alg :
            ((4 * (1 + Real.log (N : ℝ))) ^ (2 ^ k)) ^ 2 *
              (M_F * (24 * (1 + Real.log (N : ℝ))) ^ (k + 1)) ^ 2 =
            (M_F * 24 ^ (k + 1)) ^ 2 * 4 ^ (2 * 2 ^ k) * (1 + Real.log (N : ℝ)) ^ A := by
          simp only [mul_pow, ← pow_mul, A]
          rw [pow_add]
          ring
        calc _ = ((N : ℝ) ^ (1 - 2 * δ) / (N : ℝ)) * (4 *
                (((4 * (1 + Real.log (N : ℝ))) ^ (2 ^ k)) ^ 2 *
                  (M_F * (24 * (1 + Real.log (N : ℝ))) ^ (k + 1)) ^ 2)) := by ring
          _ = ((N : ℝ) ^ (2 * δ))⁻¹ * (4 *
                ((M_F * 24 ^ (k + 1)) ^ 2 * 4 ^ (2 * 2 ^ k) *
                  (1 + Real.log (N : ℝ)) ^ A)) := by rw [hN_split, hpow_alg]
          _ = C * ((1 + Real.log (N : ℝ)) ^ A / (N : ℝ) ^ (2 * δ)) := by dsimp [C]; ring

/-! ### 3. Error-term limit for $S_{2,A}^{(m)}$ -/

/-- Shifted minorant sum in a congruence class vs `piBetaMod`: boundary error at most
$2 |h_m| + 2$. -/
private lemma abs_sum_shifted_minorant_sub_piBetaMod_le {N Q : ℕ} {η : ℝ} (hm : ℤ) (a : ℤ)
    (hN_ge : hm.natAbs ≤ N) :
    |(∑ n ∈ (Finset.Ico N (2 * N)).filter (fun n : ℕ ↦ (n : ℤ) + hm ≡ a [ZMOD (Q : ℤ)]),
        sonoMinorantInt N η ((n : ℤ) + hm)) - piBetaMod N η Q a| ≤
      2 * (hm.natAbs : ℝ) + 2 := by
  let f : ℕ → ℕ := fun n ↦ ((n : ℤ) + hm).toNat
  let S₁ := (Finset.Ico N (2 * N)).filter (fun n : ℕ ↦ (n : ℤ) + hm ≡ a [ZMOD (Q : ℤ)])
  let S₂ := (Finset.Ioc N (2 * N)).filter (fun x : ℕ ↦ (x : ℤ) ≡ a [ZMOD (Q : ℤ)])
  have hf_nonneg : ∀ n ∈ S₁, 0 ≤ (n : ℤ) + hm := fun n hn ↦ by
    have hge := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1
    omega
  have hf_cast : ∀ n ∈ S₁, (f n : ℤ) = (n : ℤ) + hm := fun n hn ↦
    Int.toNat_of_nonneg (hf_nonneg n hn)
  have hf_inj : Set.InjOn f (S₁ : Set ℕ) := fun n₁ hn₁ n₂ hn₂ heq ↦ by
    have h1 := hf_cast n₁ hn₁
    have h2 := hf_cast n₂ hn₂
    omega
  have hsum1 :
      (∑ n ∈ S₁, sonoMinorantInt N η ((n : ℤ) + hm)) =
      ∑ x ∈ S₁.image f, sonoMinorant N η x := by
    rw [Finset.sum_image hf_inj]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [sonoMinorantInt_def]
    simp only [hf_nonneg n hn, ↓reduceIte]
    rfl
  rw [hsum1, piBetaMod_def]
  have hdiff_eq :
      (∑ x ∈ S₁.image f, sonoMinorant N η x) - (∑ x ∈ S₂, sonoMinorant N η x) =
      (∑ x ∈ S₁.image f \ S₂, sonoMinorant N η x) -
        (∑ x ∈ S₂ \ S₁.image f, sonoMinorant N η x) := by
    have h1 := Finset.sum_sdiff (s₁ := S₁.image f ∩ S₂) (s₂ := S₁.image f)
      Finset.inter_subset_left (f := sonoMinorant N η)
    have h2 := Finset.sum_sdiff (s₁ := S₂ ∩ S₁.image f) (s₂ := S₂)
      Finset.inter_subset_left (f := sonoMinorant N η)
    rw [Finset.sdiff_inter_self_left] at h1 h2
    rw [Finset.inter_comm] at h2
    linarith
  rw [hdiff_eq]
  have h1_sub : S₁.image f \ S₂ ⊆
      Finset.Icc (N - hm.natAbs) N ∪ Finset.Icc (2 * N + 1) (2 * N + hm.natAbs) := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hx1, hx2⟩
    rcases Finset.mem_image.mp hx1 with ⟨n, hn, rfl⟩
    have hn_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
    have hn_mod := (Finset.mem_filter.mp hn).2
    have hx_cast := hf_cast n hn
    have hnot_ioc : f n ∉ Finset.Ioc N (2 * N) := fun hioc ↦
      hx2 (Finset.mem_filter.mpr ⟨hioc, by rwa [hx_cast]⟩)
    simp only [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hnot_ioc
    simp only [Finset.mem_union, Finset.mem_Icc]
    rcases hnot_ioc with hle | hgt
    · exact Or.inl ⟨by omega, hle⟩
    · exact Or.inr ⟨by omega, by omega⟩
  have h2_sub : S₂ \ S₁.image f ⊆
      Finset.Icc (N + 1) (N + hm.natAbs) ∪ Finset.Icc (2 * N - hm.natAbs) (2 * N) := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hx2, hx1⟩
    have hx_ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hx2).1
    have hx_mod := (Finset.mem_filter.mp hx2).2
    simp only [Finset.mem_union, Finset.mem_Icc]
    by_contra hnot
    push Not at hnot
    have hx_low : N + hm.natAbs < x := hnot.1 (by omega)
    have hx_hi : x < 2 * N - hm.natAbs := by
      by_contra hge; exact (not_le.mpr (hnot.2 (by omega))) (by omega)
    let n := ((x : ℤ) - hm).toNat
    have hn_cast : (n : ℤ) = (x : ℤ) - hm := Int.toNat_of_nonneg (by omega)
    have hn_mem : n ∈ S₁ := Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by simpa [hn_cast] using hx_mod⟩
    have hfn : f n = x := by dsimp [f]; omega
    exact hx1 (Finset.mem_image.mpr ⟨n, hn_mem, hfn⟩)
  have hcard_le : ∀ (T : Finset ℕ),
      0 ≤ ∑ x ∈ T, sonoMinorant N η x ∧
      (∑ x ∈ T, sonoMinorant N η x) ≤ (T.card : ℝ) := fun T ↦
    ⟨Finset.sum_nonneg fun _ _ ↦ sonoMinorant_nonneg N η _,
     (Finset.sum_le_sum fun _ _ ↦ sonoMinorant_le_one N η _).trans_eq (by simp)⟩
  have hcard1 : ((S₁.image f \ S₂).card : ℝ) ≤ 2 * (hm.natAbs : ℝ) + 2 := by
    have h := (Finset.card_le_card h1_sub).trans (Finset.card_union_le _ _)
    simp only [Nat.card_Icc] at h
    have : (S₁.image f \ S₂).card ≤ 2 * hm.natAbs + 2 := by omega
    exact_mod_cast this
  have hcard2 : ((S₂ \ S₁.image f).card : ℝ) ≤ 2 * (hm.natAbs : ℝ) + 2 := by
    have h := (Finset.card_le_card h2_sub).trans (Finset.card_union_le _ _)
    simp only [Nat.card_Icc] at h
    have : (S₂ \ S₁.image f).card ≤ 2 * hm.natAbs + 2 := by omega
    exact_mod_cast this
  rcases hcard_le (S₁.image f \ S₂) with ⟨h1_nn, h1_ub⟩
  rcases hcard_le (S₂ \ S₁.image f) with ⟨h2_nn, h2_ub⟩
  rw [abs_le]; constructor <;> linarith

/-- Pointwise 3-piece error decomposition for a single `(v₁', v₂')` pair in `S_{2,A}^{(m)}`. -/
private lemma abs_sonoS2A_term_le {d N : ℕ} {h : Fin (d + 1) → ℤ} (hh : Function.Injective h)
    {R_real η M_lam : ℝ} {ν : ℤ} {F : (Fin (d + 1) → ℝ) → ℝ} (m : Fin (d + 1))
    (hN1 : 1 ≤ N) (hN_hm : (h m).natAbs ≤ N) (hM_lam : 0 ≤ M_lam)
    (hW_R2_le_N : wTrickModulus N * ⌈R_real⌉₊ ^ 2 ≤ N)
    (hW_diam : ∀ p : ℕ, p.Prime → p ≤ tupleDiam h → p ∣ wTrickModulus N)
    (hν_cop : IsCoprime (ν + h m) (wTrickModulus N : ℤ))
    (hlam_bd : ∀ v, |Nat.selbergTupleLambda (wTrickModulus N) ⌈R_real⌉₊
      (sonoY R_real (wTrickModulus N) F) v| ≤ M_lam)
    {v₁' v₂' : Fin d → ℕ}
    (hv₁' : v₁' ∈ Nat.selbergSupportFinset d (wTrickModulus N) ⌈R_real⌉₊)
    (hv₂' : v₂' ∈ Nat.selbergSupportFinset d (wTrickModulus N) ⌈R_real⌉₊) :
    |maynardLambda R_real (wTrickModulus N) F (m.insertNth 1 v₁') *
        maynardLambda R_real (wTrickModulus N) F (m.insertNth 1 v₂') *
        (∑ n ∈ (Finset.Ico N (2 * N)).filter (fun n : ℕ ↦
            (n : ℤ) ≡ ν [ZMOD (wTrickModulus N : ℤ)] ∧
            (∀ j : Fin d, (v₁' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)) ∧
            (∀ j : Fin d, (v₂' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j))),
          sonoMinorantInt N η ((n : ℤ) + h m)) -
      (piBetaCoprime N η 1 / ((wTrickModulus N).totient : ℝ)) *
        (if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
          Nat.selbergTupleLambda (wTrickModulus N) ⌈R_real⌉₊
            (sonoY R_real (wTrickModulus N) F) (m.insertNth 1 v₁') *
          Nat.selbergTupleLambda (wTrickModulus N) ⌈R_real⌉₊
            (sonoY R_real (wTrickModulus N) F) (m.insertNth 1 v₂') /
            ∏ j : Fin d, ((Nat.lcm (v₁' j) (v₂' j)).totient : ℝ)
        else 0)| ≤
    M_lam ^ 2 * (2 * ((h m).natAbs : ℝ) + 2) +
    M_lam ^ 2 * (if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
        maxPiBetaDiscrepancy N η (wTrickModulus N * ∏ j : Fin d, Nat.lcm (v₁' j) (v₂' j)) else 0) +
    M_lam ^ 2 * (4 * Real.log (N : ℝ) * (N : ℝ) ^ (1 - η)) *
      (if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
        (∏ j : Fin d, ((Nat.lcm (v₁' j) (v₂' j)).totient : ℝ))⁻¹ else 0) := by
  set R := ⌈R_real⌉₊
  set W := wTrickModulus N
  set y := sonoY R_real W F
  rw [maynardLambda_eq_selbergTupleLambda W F, maynardLambda_eq_selbergTupleLambda W F]
  split_ifs with hcross
  · obtain ⟨hlcm_pos, hlcm_pair, hlcm_copW, hlcm_tot⟩ :=
      cross_coprime_lcm_basic hv₁' hv₂' hcross
    have hprime_gt : ∀ j : Fin d, ∀ p : ℕ, p.Prime → p ∣ Nat.lcm (v₁' j) (v₂' j) →
        tupleDiam h < p := fun j p hp hdvd ↦ by
      by_contra hle; push Not at hle
      exact hp.not_dvd_one ((hlcm_copW j).gcd_eq_one ▸ Nat.dvd_gcd hdvd (hW_diam p hp hle))
    obtain ⟨a_m, ha_cop, hiff⟩ := exists_coprime_modEq_shifted_iff m hh hlcm_pos hlcm_pair
      hlcm_copW hprime_gt hν_cop
    set Q := W * ∏ j : Fin d, Nat.lcm (v₁' j) (v₂' j)
    have hQ1 : 1 ≤ Q := Nat.mul_pos (wTrickModulus_pos N)
      (Finset.prod_pos fun j _ ↦ hlcm_pos j)
    have hQ_tot : (Q.totient : ℝ) =
        (W.totient : ℝ) * ∏ j : Fin d, ((Nat.lcm (v₁' j) (v₂' j)).totient : ℝ) := by
      have hcop_prod : (∏ j : Fin d, Nat.lcm (v₁' j) (v₂' j)).Coprime W :=
        Nat.Coprime.prod_left fun j _ ↦ hlcm_copW j
      rw [Nat.totient_mul hcop_prod.symm, hlcm_tot, Nat.cast_mul, Nat.cast_prod]
    have hfilt_eq :
        (Finset.Ico N (2 * N)).filter (fun n : ℕ ↦
          (n : ℤ) ≡ ν [ZMOD (W : ℤ)] ∧
          (∀ j : Fin d, (v₁' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)) ∧
          (∀ j : Fin d, (v₂' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j))) =
        (Finset.Ico N (2 * N)).filter (fun n : ℕ ↦ (n : ℤ) + h m ≡ a_m [ZMOD (Q : ℤ)]) := by
      ext n
      simp only [Finset.mem_filter]
      refine and_congr_right fun _ ↦ ?_
      rw [← hiff (n : ℤ)]
      refine and_congr_right fun _ ↦ ?_
      simp_rw [← int_dvd_and_iff_lcm_dvd]
      exact ⟨fun ⟨h1, h2⟩ j ↦ ⟨h1 j, h2 j⟩, fun hall ↦ ⟨fun j ↦ (hall j).1, fun j ↦ (hall j).2⟩⟩
    rw [hfilt_eq]
    have hQ_le_N : Q ≤ N := by
      have hprod_le : (∏ j : Fin d, Nat.lcm (v₁' j) (v₂' j)) ≤ R ^ 2 := by
        rcases Nat.mem_selbergSupportFinset_iff.mp hv₁' with ⟨h1_lt, h1_sq, _⟩
        rcases Nat.mem_selbergSupportFinset_iff.mp hv₂' with ⟨h2_lt, h2_sq, _⟩
        calc (∏ j : Fin d, Nat.lcm (v₁' j) (v₂' j))
            ≤ ∏ j : Fin d, (v₁' j * v₂' j) :=
              Finset.prod_le_prod fun j _ ↦ Nat.le_of_dvd
                (Nat.mul_pos (Nat.pos_of_ne_zero (h1_sq.squarefree_of_dvd
                  (Finset.dvd_prod_of_mem v₁' (Finset.mem_univ j))).ne_zero)
                  (Nat.pos_of_ne_zero (h2_sq.squarefree_of_dvd
                  (Finset.dvd_prod_of_mem v₂' (Finset.mem_univ j))).ne_zero))
                (Nat.lcm_dvd_mul _ _)
          _ = (∏ j, v₁' j) * (∏ j, v₂' j) := Finset.prod_mul_distrib
          _ ≤ R * R := Nat.mul_le_mul h1_lt.le h2_lt.le
          _ = R ^ 2 := (sq R).symm
      exact (Nat.mul_le_mul_left W hprod_le).trans hW_R2_le_N
    have h1_err := abs_sum_shifted_minorant_sub_piBetaMod_le (Q := Q) (η := η) (h m) a_m hN_hm
    have h2_err := abs_piBetaMod_sub_le_maxPiBetaDiscrepancy N η hQ1 ha_cop
    have h3_err : |piBetaCoprime N η Q / (Q.totient : ℝ) -
          piBetaCoprime N η 1 / (Q.totient : ℝ)| ≤
        4 * Real.log (N : ℝ) * (N : ℝ) ^ (1 - η) *
          (∏ j : Fin d, ((Nat.lcm (v₁' j) (v₂' j)).totient : ℝ))⁻¹ := by
      rcases piBetaCoprime_one_sub_le hN1 hQ1 η with ⟨hnn, hub⟩
      have htot_pos : (0 : ℝ) < Q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hQ1)
      rw [← sub_div, abs_div, abs_of_pos htot_pos, abs_sub_comm, abs_of_nonneg hnn]
      have hpf : (Q.primeFactors.card : ℝ) ≤ 2 * Real.log (N : ℝ) :=
        (card_primeFactors_le_two_log hQ1).trans
          (mul_le_mul_of_nonneg_left
            (Real.log_le_log (Nat.cast_pos.mpr hQ1) (Nat.cast_le.mpr hQ_le_N)) zero_le_two)
      have hW1 : (1 : ℝ) ≤ (W.totient : ℝ) := Nat.one_le_cast.mpr (totient_wTrickModulus_pos N)
      have htot_ge :
          (∏ j : Fin d, ((Nat.lcm (v₁' j) (v₂' j)).totient : ℝ)) ≤ (Q.totient : ℝ) := by
        rw [hQ_tot]
        exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) hW1
      calc (piBetaCoprime N η 1 - piBetaCoprime N η Q) / (Q.totient : ℝ)
          ≤ (2 * (Q.primeFactors.card : ℝ) * (N : ℝ) ^ (1 - η)) / (Q.totient : ℝ) :=
            div_le_div_of_nonneg_right hub htot_pos.le
        _ ≤ (2 * (2 * Real.log (N : ℝ)) * (N : ℝ) ^ (1 - η)) /
              (∏ j : Fin d, ((Nat.lcm (v₁' j) (v₂' j)).totient : ℝ)) := by
            refine (div_le_div_of_nonneg_right ?_ htot_pos.le).trans
              (div_le_div_of_nonneg_left (by positivity)
                (Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (Nat.totient_pos.mpr (hlcm_pos j)))
                htot_ge)
            gcongr
        _ = 4 * Real.log (N : ℝ) * (N : ℝ) ^ (1 - η) *
              (∏ j : Fin d, ((Nat.lcm (v₁' j) (v₂' j)).totient : ℝ))⁻¹ := by
            rw [div_eq_mul_inv]; ring
    have htot_diff :
        |(∑ n ∈ (Finset.Ico N (2 * N)).filter (fun n : ℕ ↦ (n : ℤ) + h m ≡ a_m [ZMOD (Q : ℤ)]),
            sonoMinorantInt N η ((n : ℤ) + h m)) -
          piBetaCoprime N η 1 / (Q.totient : ℝ)| ≤
        (2 * ((h m).natAbs : ℝ) + 2) + maxPiBetaDiscrepancy N η Q +
          4 * Real.log (N : ℝ) * (N : ℝ) ^ (1 - η) *
            (∏ j : Fin d, ((Nat.lcm (v₁' j) (v₂' j)).totient : ℝ))⁻¹ := by
      have h12 := (abs_sub_le _ (piBetaMod N η Q a_m) _).trans (add_le_add h1_err h2_err)
      exact (abs_sub_le _ (piBetaCoprime N η Q / (Q.totient : ℝ)) _).trans
        (add_le_add h12 h3_err)
    have hfactor :
        Nat.selbergTupleLambda W R y (m.insertNth 1 v₁') *
          Nat.selbergTupleLambda W R y (m.insertNth 1 v₂') *
          (∑ n ∈ (Finset.Ico N (2 * N)).filter (fun n : ℕ ↦ (n : ℤ) + h m ≡ a_m [ZMOD (Q : ℤ)]),
            sonoMinorantInt N η ((n : ℤ) + h m)) -
        piBetaCoprime N η 1 / (W.totient : ℝ) *
          (Nat.selbergTupleLambda W R y (m.insertNth 1 v₁') *
            Nat.selbergTupleLambda W R y (m.insertNth 1 v₂') /
            ∏ j : Fin d, ((Nat.lcm (v₁' j) (v₂' j)).totient : ℝ)) =
        (Nat.selbergTupleLambda W R y (m.insertNth 1 v₁') *
          Nat.selbergTupleLambda W R y (m.insertNth 1 v₂')) *
        ((∑ n ∈ (Finset.Ico N (2 * N)).filter (fun n : ℕ ↦ (n : ℤ) + h m ≡ a_m [ZMOD (Q : ℤ)]),
            sonoMinorantInt N η ((n : ℤ) + h m)) -
          piBetaCoprime N η 1 / (Q.totient : ℝ)) := by
      rw [hQ_tot]; ring
    have hy_fold : (fun r : Fin (d + 1) → ℕ ↦
        if r ∈ Nat.selbergSupportFinset (d + 1) W R then
          F (fun i ↦ Real.log (r i : ℝ) / Real.log R_real)
        else 0) = y := by
      ext r; rfl
    rw [hy_fold, hfactor, abs_mul, abs_mul]
    have hprod_lam :
        |Nat.selbergTupleLambda W R y (m.insertNth 1 v₁')| *
          |Nat.selbergTupleLambda W R y (m.insertNth 1 v₂')| ≤ M_lam ^ 2 := by
      rw [sq]
      exact mul_le_mul (hlam_bd _) (hlam_bd _) (abs_nonneg _) hM_lam
    calc _ ≤ M_lam ^ 2 * ((2 * ((h m).natAbs : ℝ) + 2) + maxPiBetaDiscrepancy N η Q +
            4 * Real.log (N : ℝ) * (N : ℝ) ^ (1 - η) *
              (∏ j : Fin d, ((Nat.lcm (v₁' j) (v₂' j)).totient : ℝ))⁻¹) :=
          mul_le_mul hprod_lam htot_diff (abs_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  · simp only [mul_zero, sub_zero, add_zero]
    have hW_diam' : ∀ p : ℕ, p.Prime → p ≤ tupleDiam (fun j : Fin d ↦ h (m.succAbove j)) →
        p ∣ W := fun p hp hle ↦
      hW_diam p hp (hle.trans (by
        rw [tupleDiam_def]
        exact Finset.sup_le fun ij _ ↦ natAbs_sub_le_tupleDiam h _ _))
    have hempty :
        (Finset.Ico N (2 * N)).filter (fun n : ℕ ↦
          (n : ℤ) ≡ ν [ZMOD (W : ℤ)] ∧
          (∀ j : Fin d, (v₁' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)) ∧
          (∀ j : Fin d, (v₂' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j))) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n _ ⟨_, h1, h2⟩
      exact hcross (cross_coprime_of_dvd_shifted (hh.comp (Fin.succAbove_right_injective))
        hW_diam' hv₁' hv₂' h1 h2)
    rw [hempty, Finset.sum_empty, mul_zero, abs_zero]
    positivity

/-- The error difference `(sonoS2ASum - sonoS2AMain) / sonoNormFactor` tends to $0$. -/
theorem tendsto_sonoS2A_err_zero
    {d : ℕ} (hd : 1 ≤ d) {h : Fin (d + 1) → ℤ} (hh : Function.Injective h)
    {θ η δ : ℝ} (hθ₁ : θ ≤ 1) (hbvE : BombieriVinogradovSemiprime θ)
    (hδ₀ : 0 < δ) (hδ₁ : δ < θ / 2)
    (hη₀ : 0 < η) (hη₁ : η < 1 / 4)
    {F : (Fin (d + 1) → ℝ) → ℝ} (hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F)
    (hF_supp : ∀ u, u ∉ simplexRk (d + 1) → F u = 0)
    {ν₀ : ℕ → ℤ} (hν₀ : ∀ N m, IsCoprime (ν₀ N + h m) (wTrickModulus N : ℤ))
    (m : Fin (d + 1)) :
    Tendsto
      (fun N : ℕ ↦
        (sonoS2ASum h θ η δ (ν₀ N) N F m - sonoS2AMain θ η δ N F m) /
          sonoNormFactor (d + 1) θ δ N)
      atTop (𝓝 0) := by
  obtain ⟨M_F, _, hM_F, _, hF_bd, _⟩ :=
    exists_bound_and_lipschitz_of_contDiff_simplexRk hF_smooth hF_supp
  refine tendsto_div_sonoNormFactor_zero_of_div_nat_zero (by omega : 1 ≤ d + 1) hδ₀ hδ₁ ?_
  -- Choose BV exponent B large enough to beat all log factors
  set E_log : ℕ := 2 * (d + 2) + 2 ^ (4 * d)
  set B_bv : ℝ := ((2 * E_log + 2 : ℕ) : ℝ)
  have hB_pos : 0 < B_bv := by positivity
  rw [bombieriVinogradovSemiprime_def] at hbvE
  obtain ⟨C_bv, hC_bv, hbvE_bd⟩ := hbvE η hη₀ hη₁ δ hδ₀ B_bv hB_pos
  -- Three vanishing upper-bound pieces: boundary, BV, coprimality
  set A₁ : ℕ := 2 * (d + 2) + 2 * 2 ^ d
  set C₁ : ℝ := (2 * ((h m).natAbs : ℝ) + 2) * 4 * (M_F * 24 ^ (d + 2)) ^ 2 * 4 ^ (2 * 2 ^ d)
  set C₂ : ℝ := (M_F * 24 ^ (d + 2)) ^ 2 * Real.sqrt (2 * C_bv * (4 : ℝ) ^ (2 ^ (4 * d))) *
      (2 : ℝ) ^ (2 ^ (4 * d)) * (2 : ℝ) ^ E_log
  set A₃ : ℕ := 2 * (d + 2) + 1 + 2 ^ (2 * d)
  set C₃ : ℝ := 8 * (M_F * 24 ^ (d + 2)) ^ 2 * (8 : ℝ) ^ (2 ^ (2 * d))
  have hlim₁ : Tendsto (fun N : ℕ ↦ C₁ * ((1 + Real.log (N : ℝ)) ^ A₁ / (N : ℝ) ^ (2 * δ)))
      atTop (𝓝 0) := by
    simpa using (tendsto_log_pow_div_rpow_zero (by linarith : 0 < 2 * δ) A₁).const_mul C₁
  have hlim₂ : Tendsto (fun N : ℕ ↦ C₂ * (1 / Real.log (N : ℝ))) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ (1 : ℝ) / Real.log (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using hinv.const_mul C₂
  have hlim₃ : Tendsto (fun N : ℕ ↦ C₃ * ((1 + Real.log (N : ℝ)) ^ A₃ / (N : ℝ) ^ η))
      atTop (𝓝 0) := by
    simpa using (tendsto_log_pow_div_rpow_zero hη₀ A₃).const_mul C₃
  have hlim_sum :
      Tendsto (fun N : ℕ ↦
        C₁ * ((1 + Real.log (N : ℝ)) ^ A₁ / (N : ℝ) ^ (2 * δ)) +
        C₂ * (1 / Real.log (N : ℝ)) +
        C₃ * ((1 + Real.log (N : ℝ)) ^ A₃ / (N : ℝ) ^ η)) atTop (𝓝 0) := by
    simpa using (hlim₁.add hlim₂).add hlim₃
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hlim_sum
  have hcut := tendsto_wTrickCutoff_atTop.eventually (eventually_ge_atTop ((tupleDiam h : ℝ) + 1))
  have hR_large : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ (N : ℝ) ^ (θ / 2 - δ) :=
    ((tendsto_rpow_atTop (by linarith : 0 < θ / 2 - δ)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)
  have hW_small : ∀ᶠ N : ℕ in atTop, (wTrickModulus N : ℝ) / (N : ℝ) ^ δ < 1 / 4 :=
    (tendsto_wTrickModulus_div_rpow_zero hδ₀).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [hcut, hR_large, hW_small, eventually_ge_atTop (max 4 (h m).natAbs)]
    with N hcutN hR2 hW_lt hN_big
  have hN4 : 4 ≤ N := le_trans (le_max_left _ _) hN_big
  have hN_hm : (h m).natAbs ≤ N := le_trans (le_max_right _ _) hN_big
  set R_real := (N : ℝ) ^ (θ / 2 - δ)
  set R := ⌈R_real⌉₊
  set W := wTrickModulus N
  set D := Nat.selbergSupportFinset d W R
  set y := sonoY R_real W F
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlogN_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have h3 : Real.exp 1 ≤ (N : ℝ) := by
      have := Real.exp_one_lt_d9
      have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
      linarith
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h3
  have hR_pos : 1 ≤ R := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    have hle : R_real ≤ (R : ℝ) := Nat.le_ceil R_real
    rw [h0] at hle; simp at hle; linarith
  have hR_le_2 : (R : ℝ) ≤ 2 * R_real := by
    have := (Nat.ceil_lt_add_one (by linarith : 0 ≤ R_real)).le; linarith
  have hR_le_N : (R : ℝ) ≤ (N : ℝ) := by
    have h1 : R_real ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1_real (by linarith)
    have h2 : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) / 2 := by
      rw [← Real.sqrt_eq_rpow]
      have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
      nlinarith [Real.sq_sqrt hN_pos.le, Real.sqrt_nonneg (N : ℝ)]
    linarith
  have hW_R2_le : (W * R ^ 2 : ℝ) ≤ (N : ℝ) ^ (θ - δ) := by
    have hW_le : (W : ℝ) ≤ (1 / 4) * (N : ℝ) ^ δ := by
      have h := (div_lt_iff₀ (Real.rpow_pos_of_pos hN_pos δ)).mp hW_lt
      linarith
    have hR2_le : ((R ^ 2 : ℕ) : ℝ) ≤ 4 * (N : ℝ) ^ (θ - 2 * δ) := by
      push_cast
      have hsq : R_real ^ 2 = (N : ℝ) ^ (θ - 2 * δ) := by
        dsimp [R_real]; rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
        congr 1; push_cast; ring
      nlinarith [hR_le_2, hsq]
    calc (W * R ^ 2 : ℝ) = (W : ℝ) * ((R ^ 2 : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ((1 / 4) * (N : ℝ) ^ δ) * (4 * (N : ℝ) ^ (θ - 2 * δ)) :=
          mul_le_mul hW_le hR2_le (by positivity) (by positivity)
      _ = (N : ℝ) ^ δ * (N : ℝ) ^ (θ - 2 * δ) := by ring
      _ = (N : ℝ) ^ (θ - δ) := by rw [← Real.rpow_add hN_pos]; congr 1; ring
  have hW_R2_floor : W * R ^ 2 ≤ ⌊(N : ℝ) ^ (θ - δ)⌋₊ :=
    Nat.le_floor (by exact_mod_cast hW_R2_le)
  have hW_R2_le_N : W * R ^ 2 ≤ N := by
    have h1 : (N : ℝ) ^ (θ - δ) ≤ (N : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hN1_real (show θ - δ ≤ 1 by linarith)
    exact_mod_cast hW_R2_le.trans h1
  have hW_diam : ∀ p : ℕ, p.Prime → p ≤ tupleDiam h → p ∣ W := fun p hp hle ↦
    prime_dvd_wTrickModulus_of_le hp (Nat.le_floor
      ((Nat.cast_le (α := ℝ)).mpr hle |>.trans (by linarith)))
  set M_lam := M_F * (24 * (1 + Real.log (N : ℝ))) ^ (d + 2)
  have hlam_bd : ∀ v, |Nat.selbergTupleLambda W R y v| ≤ M_lam := fun v ↦
    (abs_selbergTupleLambda_le hR_pos hM_F (abs_sonoY_le R_real W hM_F hF_bd) v).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by gcongr) (d + 2)) hM_F)
  -- Pointwise decomposition of each (v₁', v₂') term into 3 pieces
  rw [sonoS2ASum_def, sonoS2AMain]
  have hsub_eq :
      (∑ v₁' ∈ D, ∑ v₂' ∈ D,
        maynardLambda R_real W F (m.insertNth 1 v₁') *
        maynardLambda R_real W F (m.insertNth 1 v₂') *
        (∑ n ∈ (Finset.Ico N (2 * N)).filter (fun n : ℕ ↦
            (n : ℤ) ≡ ν₀ N [ZMOD (W : ℤ)] ∧
            (∀ j : Fin d, (v₁' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)) ∧
            (∀ j : Fin d, (v₂' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j))),
          sonoMinorantInt N η ((n : ℤ) + h m))) -
      (piBetaCoprime N η 1 / (W.totient : ℝ)) *
        ∑ v₁' ∈ D, ∑ v₂' ∈ D,
          (if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            Nat.selbergTupleLambda W R y (m.insertNth 1 v₁') *
            Nat.selbergTupleLambda W R y (m.insertNth 1 v₂') /
              ∏ j : Fin d, ((Nat.lcm (v₁' j) (v₂' j)).totient : ℝ)
          else 0) =
      ∑ v₁' ∈ D, ∑ v₂' ∈ D,
        (maynardLambda R_real W F (m.insertNth 1 v₁') *
          maynardLambda R_real W F (m.insertNth 1 v₂') *
          (∑ n ∈ (Finset.Ico N (2 * N)).filter (fun n : ℕ ↦
              (n : ℤ) ≡ ν₀ N [ZMOD (W : ℤ)] ∧
              (∀ j : Fin d, (v₁' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)) ∧
              (∀ j : Fin d, (v₂' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j))),
            sonoMinorantInt N η ((n : ℤ) + h m)) -
        (piBetaCoprime N η 1 / (W.totient : ℝ)) *
          (if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            Nat.selbergTupleLambda W R y (m.insertNth 1 v₁') *
            Nat.selbergTupleLambda W R y (m.insertNth 1 v₂') /
              ∏ j : Fin d, ((Nat.lcm (v₁' j) (v₂' j)).totient : ℝ)
          else 0)) := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsub_eq]
  have hterm := fun (v₁' : Fin d → ℕ) (hv₁' : v₁' ∈ D) (v₂' : Fin d → ℕ) (hv₂' : v₂' ∈ D) ↦
    abs_sonoS2A_term_le hh (η := η) (F := F) m (by omega : 1 ≤ N) hN_hm (by positivity)
      hW_R2_le_N hW_diam (hν₀ N m) hlam_bd hv₁' hv₂'
  -- Sum the 3 pieces over D × D
  have hsum_3 :
      |∑ v₁' ∈ D, ∑ v₂' ∈ D,
        (maynardLambda R_real W F (m.insertNth 1 v₁') *
            maynardLambda R_real W F (m.insertNth 1 v₂') *
            (∑ n ∈ (Finset.Ico N (2 * N)).filter (fun n : ℕ ↦
                (n : ℤ) ≡ ν₀ N [ZMOD (W : ℤ)] ∧
                (∀ j : Fin d, (v₁' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)) ∧
                (∀ j : Fin d, (v₂' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j))),
              sonoMinorantInt N η ((n : ℤ) + h m)) -
          (piBetaCoprime N η 1 / (W.totient : ℝ)) *
            (if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
              Nat.selbergTupleLambda W R y (m.insertNth 1 v₁') *
              Nat.selbergTupleLambda W R y (m.insertNth 1 v₂') /
                ∏ j : Fin d, ((Nat.lcm (v₁' j) (v₂' j)).totient : ℝ)
            else 0))| ≤
      ((D.card : ℝ) ^ 2) * (M_lam ^ 2 * (2 * ((h m).natAbs : ℝ) + 2)) +
      M_lam ^ 2 * (∑ v₁' ∈ D, ∑ v₂' ∈ D,
        if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
          maxPiBetaDiscrepancy N η (W * ∏ j : Fin d, Nat.lcm (v₁' j) (v₂' j)) else 0) +
      M_lam ^ 2 * (4 * Real.log (N : ℝ) * (N : ℝ) ^ (1 - η)) * (∑ v₁' ∈ D, ∑ v₂' ∈ D,
        if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
          (∏ j : Fin d, ((Nat.lcm (v₁' j) (v₂' j)).totient : ℝ))⁻¹ else 0) := by
    calc _ ≤ ∑ v₁' ∈ D, ∑ v₂' ∈ D, |_| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ v₁' ∈ D, ∑ v₂' ∈ D,
            (M_lam ^ 2 * (2 * ((h m).natAbs : ℝ) + 2) +
              M_lam ^ 2 * (if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
                maxPiBetaDiscrepancy N η (W * ∏ j : Fin d, Nat.lcm (v₁' j) (v₂' j)) else 0) +
              M_lam ^ 2 * (4 * Real.log (N : ℝ) * (N : ℝ) ^ (1 - η)) *
                (if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
                  (∏ j : Fin d, ((Nat.lcm (v₁' j) (v₂' j)).totient : ℝ))⁻¹ else 0)) :=
          Finset.sum_le_sum fun v₁' hv₁' ↦ Finset.sum_le_sum fun v₂' hv₂' ↦ hterm v₁' hv₁' v₂' hv₂'
      _ = _ := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          ring
  -- Bound each of the 3 pieces divided by N
  have hp1 : ((D.card : ℝ) ^ 2) * (M_lam ^ 2 * (2 * ((h m).natAbs : ℝ) + 2)) / (N : ℝ) ≤
      C₁ * ((1 + Real.log (N : ℝ)) ^ A₁ / (N : ℝ) ^ (2 * δ)) := by
    have hcard_le : (D.card : ℝ) ≤ (2 * R_real) * (4 * (1 + Real.log (N : ℝ))) ^ (2 ^ d) :=
      (card_selbergSupportFinset_le d W hR_pos).trans
        (mul_le_mul hR_le_2 (pow_le_pow_left₀ (by positivity) (by gcongr) _)
          (by positivity) (by positivity))
    have hR_sq_le : (2 * R_real) ^ 2 ≤ 4 * (N : ℝ) ^ (1 - 2 * δ) := by
      have hpow : R_real ^ 2 = (N : ℝ) ^ (θ - 2 * δ) := by
        dsimp [R_real]; rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
        congr 1; push_cast; ring
      have hle : (N : ℝ) ^ (θ - 2 * δ) ≤ (N : ℝ) ^ (1 - 2 * δ) :=
        Real.rpow_le_rpow_of_exponent_le hN1_real (by linarith)
      nlinarith [hpow, hle]
    calc _ ≤ (((2 * R_real) * (4 * (1 + Real.log (N : ℝ))) ^ (2 ^ d)) ^ 2) *
              (M_lam ^ 2 * (2 * ((h m).natAbs : ℝ) + 2)) / (N : ℝ) := by gcongr
      _ ≤ (4 * (N : ℝ) ^ (1 - 2 * δ) * ((4 * (1 + Real.log (N : ℝ))) ^ (2 ^ d)) ^ 2) *
              (M_lam ^ 2 * (2 * ((h m).natAbs : ℝ) + 2)) / (N : ℝ) := by
            gcongr; rw [mul_pow]; exact mul_le_mul_of_nonneg_right hR_sq_le (sq_nonneg _)
      _ = C₁ * ((1 + Real.log (N : ℝ)) ^ A₁ / (N : ℝ) ^ (2 * δ)) := by
            have hN_split : (N : ℝ) ^ (1 - 2 * δ) / (N : ℝ) = ((N : ℝ) ^ (2 * δ))⁻¹ := by
              rw [Real.rpow_sub hN_pos, Real.rpow_one, div_div, mul_comm, ← div_div,
                div_self hN_pos.ne', one_div]
            have hpow_alg :
                ((4 * (1 + Real.log (N : ℝ))) ^ (2 ^ d)) ^ 2 * M_lam ^ 2 =
                (M_F * 24 ^ (d + 2)) ^ 2 * 4 ^ (2 * 2 ^ d) * (1 + Real.log (N : ℝ)) ^ A₁ := by
              dsimp [M_lam, A₁]; simp only [mul_pow, ← pow_mul, pow_add]; ring
            calc _ = ((N : ℝ) ^ (1 - 2 * δ) / (N : ℝ)) * (4 * (2 * ((h m).natAbs : ℝ) + 2) *
                    (((4 * (1 + Real.log (N : ℝ))) ^ (2 ^ d)) ^ 2 * M_lam ^ 2)) := by ring
              _ = ((N : ℝ) ^ (2 * δ))⁻¹ * (4 * (2 * ((h m).natAbs : ℝ) + 2) *
                    ((M_F * 24 ^ (d + 2)) ^ 2 * 4 ^ (2 * 2 ^ d) *
                      (1 + Real.log (N : ℝ)) ^ A₁)) := by rw [hN_split, hpow_alg]
              _ = C₁ * ((1 + Real.log (N : ℝ)) ^ A₁ / (N : ℝ) ^ (2 * δ)) := by dsimp [C₁]; ring
  have hp2 :
      M_lam ^ 2 * (∑ v₁' ∈ D, ∑ v₂' ∈ D,
        if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
          maxPiBetaDiscrepancy N η (W * ∏ j : Fin d, Nat.lcm (v₁' j) (v₂' j)) else 0) / (N : ℝ) ≤
      C₂ * (1 / Real.log (N : ℝ)) := by
    have hcs := sum_selbergSupport_discrepancy_le (d := d) (W := W) (R₁ := R) (R₂ := R)
      (Q_sq := R ^ 2) (squarefree_wTrickModulus N) hR_pos hR_pos (by rw [sq])
      hN_pos.le (maxPiBetaDiscrepancy_nonneg N η)
      (fun q hq1 hqle ↦ totient_mul_maxPiBetaDiscrepancy_le hq1 (hqle.trans hW_R2_le_N) η)
    have hbv_sub :
        (∑ q ∈ Finset.Icc 1 (W * R ^ 2),
          ((μ q : ℝ) ^ 2) * maxPiBetaDiscrepancy N η q) ≤
        C_bv * (N : ℝ) / (Real.log (N : ℝ)) ^ B_bv :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hW_R2_floor)
        fun q _ _ ↦ mul_nonneg (sq_nonneg _) (maxPiBetaDiscrepancy_nonneg N η q)).trans
        (hbvE_bd N (by omega))
    have hlog_R2 : 1 + Real.log ((R ^ 2 : ℕ) : ℝ) ≤ 2 * (1 + Real.log (N : ℝ)) := by
      have : Real.log ((R ^ 2 : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
        rw [Nat.cast_pow, Real.log_pow]; push_cast; gcongr
      linarith
    have hsqrt_le :
        Real.sqrt (2 * (N : ℝ) * (4 * (1 + Real.log ((R ^ 2 : ℕ) : ℝ))) ^ (2 ^ (4 * d))) *
          Real.sqrt (∑ q ∈ Finset.Icc 1 (W * R ^ 2),
            ((μ q : ℝ) ^ 2) * maxPiBetaDiscrepancy N η q) ≤
        Real.sqrt (2 * C_bv * (4 : ℝ) ^ (2 ^ (4 * d))) * (2 : ℝ) ^ (2 ^ (4 * d)) *
          (1 + Real.log (N : ℝ)) ^ (2 ^ (4 * d)) * (N : ℝ) /
          (Real.log (N : ℝ)) ^ (E_log + 1) := by
      have h1 :
          2 * (N : ℝ) * (4 * (1 + Real.log ((R ^ 2 : ℕ) : ℝ))) ^ (2 ^ (4 * d)) ≤
          2 * (4 : ℝ) ^ (2 ^ (4 * d)) * (2 : ℝ) ^ (2 ^ (4 * d)) *
            (1 + Real.log (N : ℝ)) ^ (2 ^ (4 * d)) * (N : ℝ) := by
        have hpow : (4 * (1 + Real.log ((R ^ 2 : ℕ) : ℝ))) ^ (2 ^ (4 * d)) ≤
            (4 * (2 * (1 + Real.log (N : ℝ)))) ^ (2 ^ (4 * d)) :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
        calc _ ≤ 2 * (N : ℝ) * (4 * (2 * (1 + Real.log (N : ℝ)))) ^ (2 ^ (4 * d)) := by gcongr
          _ = _ := by simp only [mul_pow]; ring
      have h2 :
          (2 * (4 : ℝ) ^ (2 ^ (4 * d)) * (2 : ℝ) ^ (2 ^ (4 * d)) *
            (1 + Real.log (N : ℝ)) ^ (2 ^ (4 * d)) * (N : ℝ)) *
          (C_bv * (N : ℝ) / (Real.log (N : ℝ)) ^ B_bv) =
          (2 * C_bv * (4 : ℝ) ^ (2 ^ (4 * d))) *
            ((2 : ℝ) ^ (2 ^ (4 * d)) * (1 + Real.log (N : ℝ)) ^ (2 ^ (4 * d))) *
            ((N : ℝ) / (Real.log (N : ℝ)) ^ (E_log + 1)) ^ 2 := by
        have hB_eq : (Real.log (N : ℝ)) ^ B_bv = ((Real.log (N : ℝ)) ^ (E_log + 1)) ^ 2 := by
          dsimp [B_bv]
          rw [Real.rpow_natCast, ← pow_mul]
          congr 1; ring
        rw [hB_eq, div_pow]; ring
      have h3 : (2 : ℝ) ^ (2 ^ (4 * d)) * (1 + Real.log (N : ℝ)) ^ (2 ^ (4 * d)) ≤
          ((2 : ℝ) ^ (2 ^ (4 * d)) * (1 + Real.log (N : ℝ)) ^ (2 ^ (4 * d))) ^ 2 :=
        le_self_pow₀ (one_le_mul_of_one_le_of_one_le
          (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith))) (by omega)
      calc _ ≤ Real.sqrt (2 * (4 : ℝ) ^ (2 ^ (4 * d)) * (2 : ℝ) ^ (2 ^ (4 * d)) *
                (1 + Real.log (N : ℝ)) ^ (2 ^ (4 * d)) * (N : ℝ)) *
              Real.sqrt (C_bv * (N : ℝ) / (Real.log (N : ℝ)) ^ B_bv) :=
            mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt hbv_sub)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.sqrt ((2 * (4 : ℝ) ^ (2 ^ (4 * d)) * (2 : ℝ) ^ (2 ^ (4 * d)) *
                (1 + Real.log (N : ℝ)) ^ (2 ^ (4 * d)) * (N : ℝ)) *
              (C_bv * (N : ℝ) / (Real.log (N : ℝ)) ^ B_bv)) :=
            (Real.sqrt_mul (by positivity) _).symm
        _ = Real.sqrt ((2 * C_bv * (4 : ℝ) ^ (2 ^ (4 * d))) *
              ((2 : ℝ) ^ (2 ^ (4 * d)) * (1 + Real.log (N : ℝ)) ^ (2 ^ (4 * d))) *
              ((N : ℝ) / (Real.log (N : ℝ)) ^ (E_log + 1)) ^ 2) := by rw [h2]
        _ ≤ Real.sqrt ((2 * C_bv * (4 : ℝ) ^ (2 ^ (4 * d))) *
              ((2 : ℝ) ^ (2 ^ (4 * d)) * (1 + Real.log (N : ℝ)) ^ (2 ^ (4 * d))) ^ 2 *
              ((N : ℝ) / (Real.log (N : ℝ)) ^ (E_log + 1)) ^ 2) := by gcongr
        _ = Real.sqrt (2 * C_bv * (4 : ℝ) ^ (2 ^ (4 * d))) *
              ((2 : ℝ) ^ (2 ^ (4 * d)) * (1 + Real.log (N : ℝ)) ^ (2 ^ (4 * d))) *
              ((N : ℝ) / (Real.log (N : ℝ)) ^ (E_log + 1)) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
              Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
        _ = _ := by ring
    have hlog_ratio :
        (1 + Real.log (N : ℝ)) ^ E_log / (Real.log (N : ℝ)) ^ (E_log + 1) ≤
        (2 : ℝ) ^ E_log / Real.log (N : ℝ) := by
      have h1 : 1 + Real.log (N : ℝ) ≤ 2 * Real.log (N : ℝ) := by linarith
      calc (1 + Real.log (N : ℝ)) ^ E_log / (Real.log (N : ℝ)) ^ (E_log + 1)
          ≤ (2 * Real.log (N : ℝ)) ^ E_log / ((Real.log (N : ℝ)) ^ E_log * Real.log (N : ℝ)) := by
            rw [pow_succ]; gcongr
        _ = (2 : ℝ) ^ E_log / Real.log (N : ℝ) := by
            rw [mul_pow]; field_simp
    have hM2_eq : M_lam ^ 2 * (1 + Real.log (N : ℝ)) ^ (2 ^ (4 * d)) =
        (M_F * 24 ^ (d + 2)) ^ 2 * (1 + Real.log (N : ℝ)) ^ E_log := by
      dsimp [M_lam, E_log]; simp only [mul_pow, ← pow_mul, pow_add]; ring
    calc _ ≤ M_lam ^ 2 * (Real.sqrt (2 * C_bv * (4 : ℝ) ^ (2 ^ (4 * d))) *
              (2 : ℝ) ^ (2 ^ (4 * d)) * (1 + Real.log (N : ℝ)) ^ (2 ^ (4 * d)) * (N : ℝ) /
              (Real.log (N : ℝ)) ^ (E_log + 1)) / (N : ℝ) := by
            gcongr; exact hcs.trans hsqrt_le
      _ = (M_F * 24 ^ (d + 2)) ^ 2 * Real.sqrt (2 * C_bv * (4 : ℝ) ^ (2 ^ (4 * d))) *
            (2 : ℝ) ^ (2 ^ (4 * d)) *
            ((1 + Real.log (N : ℝ)) ^ E_log / (Real.log (N : ℝ)) ^ (E_log + 1)) := by
            have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
            calc _ = Real.sqrt (2 * C_bv * (4 : ℝ) ^ (2 ^ (4 * d))) * (2 : ℝ) ^ (2 ^ (4 * d)) *
                    (M_lam ^ 2 * (1 + Real.log (N : ℝ)) ^ (2 ^ (4 * d))) /
                    (Real.log (N : ℝ)) ^ (E_log + 1) * ((N : ℝ) / (N : ℝ)) := by ring
              _ = _ := by rw [div_self hN_ne, mul_one, hM2_eq]; ring
      _ ≤ (M_F * 24 ^ (d + 2)) ^ 2 * Real.sqrt (2 * C_bv * (4 : ℝ) ^ (2 ^ (4 * d))) *
            (2 : ℝ) ^ (2 ^ (4 * d)) * ((2 : ℝ) ^ E_log / Real.log (N : ℝ)) := by gcongr
      _ = C₂ * (1 / Real.log (N : ℝ)) := by dsimp [C₂]; ring
  have hp3 :
      M_lam ^ 2 * (4 * Real.log (N : ℝ) * (N : ℝ) ^ (1 - η)) * (∑ v₁' ∈ D, ∑ v₂' ∈ D,
        if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
          (∏ j : Fin d, ((Nat.lcm (v₁' j) (v₂' j)).totient : ℝ))⁻¹ else 0) / (N : ℝ) ≤
      C₃ * ((1 + Real.log (N : ℝ)) ^ A₃ / (N : ℝ) ^ η) := by
    have hinv := sum_selbergSupport_inv_totient_lcm_le (d := d) (W := W) hR_pos
    have hlog_R2 : 1 + Real.log ((R ^ 2 : ℕ) : ℝ) ≤ 2 * (1 + Real.log (N : ℝ)) := by
      have : Real.log ((R ^ 2 : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
        rw [Nat.cast_pow, Real.log_pow]; push_cast; gcongr
      linarith
    have hN_split : (N : ℝ) ^ (1 - η) / (N : ℝ) = ((N : ℝ) ^ η)⁻¹ := by
      rw [Real.rpow_sub hN_pos, Real.rpow_one, div_div, mul_comm, ← div_div,
        div_self hN_pos.ne', one_div]
    calc _ ≤ M_lam ^ 2 * (4 * (1 + Real.log (N : ℝ)) * (N : ℝ) ^ (1 - η)) *
              (4 * (2 * (1 + Real.log (N : ℝ)))) ^ (2 ^ (2 * d)) / (N : ℝ) := by
            have h1 : 4 * (1 + Real.log ((R ^ 2 : ℕ) : ℝ)) ≤ 4 * (2 * (1 + Real.log (N : ℝ))) := by
              linarith
            have h2 : Real.log (N : ℝ) ≤ 1 + Real.log (N : ℝ) := by linarith
            gcongr
            exact hinv.trans (pow_le_pow_left₀ (by positivity) h1 _)
      _ = ((N : ℝ) ^ (1 - η) / (N : ℝ)) *
            (4 * (M_F * 24 ^ (d + 2)) ^ 2 * (8 : ℝ) ^ (2 ^ (2 * d)) *
              (1 + Real.log (N : ℝ)) ^ A₃) := by
            dsimp [M_lam, A₃]
            have h8 : (4 * (2 * (1 + Real.log (N : ℝ)))) ^ (2 ^ (2 * d)) =
                (8 : ℝ) ^ (2 ^ (2 * d)) * (1 + Real.log (N : ℝ)) ^ (2 ^ (2 * d)) := by
              rw [← mul_assoc, mul_pow]; norm_num
            rw [h8]; simp only [mul_pow, ← pow_mul, pow_add, pow_one]; ring
      _ ≤ C₃ * ((1 + Real.log (N : ℝ)) ^ A₃ / (N : ℝ) ^ η) := by
            rw [hN_split]; dsimp [C₃]
            have hnn : 0 ≤ (M_F * 24 ^ (d + 2)) ^ 2 * (8 : ℝ) ^ (2 ^ (2 * d)) *
                (1 + Real.log (N : ℝ)) ^ A₃ / (N : ℝ) ^ η := by positivity
            have : ((N : ℝ) ^ η)⁻¹ * (4 * (M_F * 24 ^ (d + 2)) ^ 2 * (8 : ℝ) ^ (2 ^ (2 * d)) *
                (1 + Real.log (N : ℝ)) ^ A₃) =
                4 * ((M_F * 24 ^ (d + 2)) ^ 2 * (8 : ℝ) ^ (2 ^ (2 * d)) *
                  (1 + Real.log (N : ℝ)) ^ A₃ / (N : ℝ) ^ η) := by ring
            have : 8 * (M_F * 24 ^ (d + 2)) ^ 2 * (8 : ℝ) ^ (2 ^ (2 * d)) *
                ((1 + Real.log (N : ℝ)) ^ A₃ / (N : ℝ) ^ η) =
                8 * ((M_F * 24 ^ (d + 2)) ^ 2 * (8 : ℝ) ^ (2 ^ (2 * d)) *
                  (1 + Real.log (N : ℝ)) ^ A₃ / (N : ℝ) ^ η) := by ring
            linarith
  calc _ / (N : ℝ)
      ≤ (((D.card : ℝ) ^ 2) * (M_lam ^ 2 * (2 * ((h m).natAbs : ℝ) + 2)) +
          M_lam ^ 2 * (∑ v₁' ∈ D, ∑ v₂' ∈ D,
            if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
              maxPiBetaDiscrepancy N η (W * ∏ j : Fin d, Nat.lcm (v₁' j) (v₂' j)) else 0) +
          M_lam ^ 2 * (4 * Real.log (N : ℝ) * (N : ℝ) ^ (1 - η)) * (∑ v₁' ∈ D, ∑ v₂' ∈ D,
            if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
              (∏ j : Fin d, ((Nat.lcm (v₁' j) (v₂' j)).totient : ℝ))⁻¹ else 0)) / (N : ℝ) :=
        div_le_div_of_nonneg_right hsum_3 hN_pos.le
    _ = ((D.card : ℝ) ^ 2) * (M_lam ^ 2 * (2 * ((h m).natAbs : ℝ) + 2)) / (N : ℝ) +
        M_lam ^ 2 * (∑ v₁' ∈ D, ∑ v₂' ∈ D,
          if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            maxPiBetaDiscrepancy N η (W * ∏ j : Fin d, Nat.lcm (v₁' j) (v₂' j)) else 0) / (N : ℝ) +
        M_lam ^ 2 * (4 * Real.log (N : ℝ) * (N : ℝ) ^ (1 - η)) * (∑ v₁' ∈ D, ∑ v₂' ∈ D,
          if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            (∏ j : Fin d, ((Nat.lcm (v₁' j) (v₂' j)).totient : ℝ))⁻¹ else 0) / (N : ℝ) := by
        ring
    _ ≤ _ := add_le_add (add_le_add hp1 hp2) hp3

end PaperLib.SemiprimeSieve
