module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Discrete Haar Wavelets and Multiresolution Analysis

Foundational theory of the discrete Haar wavelet filter bank, Euclidean filter embeddings, the
recursive $J$-level dyadic discrete Haar wavelet transform (DWT) pyramid, discrete Parseval's
energy conservation across resolution scales, and exact multiresolution analysis (MRA)
reconstruction on `ℕ → ℝ`.

## Main declarations

* `Analysis.haarMotherVec`, `Analysis.haarScalingVec`: the normalized 2-tap Haar mother wavelet
  `(1 / √2, -1 / √2)` and scaling filter `(1 / √2, 1 / √2)` on `Fin 2 → ℝ`.
* `Analysis.haarMotherEuclidean`, `Analysis.haarScalingEuclidean`: embeddings of the Haar mother
  and scaling filters into `EuclideanSpace ℝ (Fin 2)` forming an orthonormal pair
  (`Analysis.orthonormal_haarEuclidean`).
* `Analysis.sum_haarMotherVec_eq_zero`, `Analysis.sum_haarScalingVec_eq_sqrt_two`,
  `Analysis.sum_sq_haarMotherVec_eq_one`, `Analysis.norm_sq_haarMotherEuclidean_eq_one`,
  `Analysis.sum_sq_haarScalingVec_eq_one`, `Analysis.norm_sq_haarScalingEuclidean_eq_one`,
  `Analysis.dot_haarScalingVec_haarMotherVec_eq_zero`,
  `Analysis.inner_haarScalingEuclidean_haarMotherEuclidean_eq_zero`,
  `Analysis.two_point_haar_energy_conservation`: algebraic and Euclidean filter identities.
* `Analysis.haarDwtApprox`, `Analysis.haarDwtDetail`: recursive $J$-level dyadic Haar DWT
  approximation and detail pyramids on `f : ℕ → ℝ`.
* `Analysis.sum_sq_haarDwtApprox_succ_add_detail`, `Analysis.haarMra_parseval_energy`: one-step
  dyadic energy conservation and Discrete Parseval's Theorem across $J$ resolution levels.
* `Analysis.haarMraApprox`, `Analysis.haarMraDetail`, `Analysis.haarMra_decomposition`,
  `Analysis.haarMra_signal_parseval_energy`: piecewise-constant dyadic MRA approximation and
  detail signals with exact pointwise MRA reconstruction and signal-domain Parseval identity.

## References

* Dennis N. Páez-Chala, Alfred Peris, *Frequency Structure of AMM Liquidity Pools: A
  Multiresolution Analysis of Regime Transitions*, arXiv:2610.29485 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace

namespace Analysis

/-! ### 1. Haar Filter Bank and Euclidean Embeddings -/

/-- The normalized discrete Haar mother wavelet filter `(1 / √2, -1 / √2)` on `Fin 2`. -/
noncomputable def haarMotherVec : Fin 2 → ℝ := ![1 / √2, -1 / √2]

/-- Definitional equation for `Analysis.haarMotherVec`. -/
theorem haarMotherVec_def : haarMotherVec = ![1 / √2, -1 / √2] := rfl

/-- Evaluation of `Analysis.haarMotherVec` at index `0`. -/
@[simp] theorem haarMotherVec_zero : haarMotherVec 0 = 1 / √2 := rfl

/-- Evaluation of `Analysis.haarMotherVec` at index `1`. -/
@[simp] theorem haarMotherVec_one : haarMotherVec 1 = -1 / √2 := rfl

/-- The normalized discrete Haar scaling filter `(1 / √2, 1 / √2)` on `Fin 2`. -/
noncomputable def haarScalingVec : Fin 2 → ℝ := ![1 / √2, 1 / √2]

/-- Definitional equation for `Analysis.haarScalingVec`. -/
theorem haarScalingVec_def : haarScalingVec = ![1 / √2, 1 / √2] := rfl

/-- Evaluation of `Analysis.haarScalingVec` at index `0`. -/
@[simp] theorem haarScalingVec_zero : haarScalingVec 0 = 1 / √2 := rfl

/-- Evaluation of `Analysis.haarScalingVec` at index `1`. -/
@[simp] theorem haarScalingVec_one : haarScalingVec 1 = 1 / √2 := rfl

/-- The discrete Haar mother wavelet embedded in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def haarMotherEuclidean : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 haarMotherVec

/-- Definitional equation for `Analysis.haarMotherEuclidean`. -/
theorem haarMotherEuclidean_def : haarMotherEuclidean = WithLp.toLp 2 haarMotherVec := rfl

/-- Coordinate evaluation of `Analysis.haarMotherEuclidean`. -/
@[simp] theorem haarMotherEuclidean_apply (i : Fin 2) :
    haarMotherEuclidean i = haarMotherVec i := rfl

/-- The discrete Haar scaling vector embedded in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def haarScalingEuclidean : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 haarScalingVec

/-- Definitional equation for `Analysis.haarScalingEuclidean`. -/
theorem haarScalingEuclidean_def : haarScalingEuclidean = WithLp.toLp 2 haarScalingVec := rfl

/-- Coordinate evaluation of `Analysis.haarScalingEuclidean`. -/
@[simp] theorem haarScalingEuclidean_apply (i : Fin 2) :
    haarScalingEuclidean i = haarScalingVec i := rfl

/-- The entries of the discrete Haar mother wavelet sum to `0`. -/
theorem sum_haarMotherVec_eq_zero : ∑ i : Fin 2, haarMotherVec i = 0 := by
  rw [Fin.sum_univ_two, haarMotherVec_zero, haarMotherVec_one]
  ring

/-- The entries of the discrete Haar scaling vector sum to `√2`. -/
theorem sum_haarScalingVec_eq_sqrt_two : ∑ i : Fin 2, haarScalingVec i = √2 := by
  rw [Fin.sum_univ_two, haarScalingVec_zero, haarScalingVec_one]
  have hsqrt : √(2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  field_simp
  rw [Real.sq_sqrt zero_le_two]
  norm_num

/-- The discrete Haar mother wavelet has unit `ℓ²` energy `∑ i, haarMotherVec i ^ 2 = 1`. -/
theorem sum_sq_haarMotherVec_eq_one : ∑ i : Fin 2, haarMotherVec i ^ 2 = 1 := by
  rw [Fin.sum_univ_two, haarMotherVec_zero, haarMotherVec_one]
  have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  calc (1 / √(2 : ℝ)) ^ 2 + (-1 / √(2 : ℝ)) ^ 2
      = 2 / √(2 : ℝ) ^ 2 := by ring
    _ = 1 := by rw [h2]; norm_num

/-- The squared Euclidean norm of `Analysis.haarMotherEuclidean` equals `1`. -/
theorem norm_sq_haarMotherEuclidean_eq_one : ‖haarMotherEuclidean‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [Real.norm_eq_abs, sq_abs, haarMotherEuclidean_apply]
  exact sum_sq_haarMotherVec_eq_one

/-- The Euclidean norm of `Analysis.haarMotherEuclidean` equals `1`. -/
@[simp] theorem norm_haarMotherEuclidean_eq_one : ‖haarMotherEuclidean‖ = 1 := by
  nlinarith [norm_nonneg haarMotherEuclidean, norm_sq_haarMotherEuclidean_eq_one]

/-- The discrete Haar scaling filter has unit `ℓ²` energy `∑ i, haarScalingVec i ^ 2 = 1`. -/
theorem sum_sq_haarScalingVec_eq_one : ∑ i : Fin 2, haarScalingVec i ^ 2 = 1 := by
  rw [Fin.sum_univ_two, haarScalingVec_zero, haarScalingVec_one]
  have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  calc (1 / √(2 : ℝ)) ^ 2 + (1 / √(2 : ℝ)) ^ 2
      = 2 / √(2 : ℝ) ^ 2 := by ring
    _ = 1 := by rw [h2]; norm_num

/-- The squared Euclidean norm of `Analysis.haarScalingEuclidean` equals `1`. -/
theorem norm_sq_haarScalingEuclidean_eq_one : ‖haarScalingEuclidean‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [Real.norm_eq_abs, sq_abs, haarScalingEuclidean_apply]
  exact sum_sq_haarScalingVec_eq_one

/-- The Euclidean norm of `Analysis.haarScalingEuclidean` equals `1`. -/
@[simp] theorem norm_haarScalingEuclidean_eq_one : ‖haarScalingEuclidean‖ = 1 := by
  nlinarith [norm_nonneg haarScalingEuclidean, norm_sq_haarScalingEuclidean_eq_one]

/-- The discrete Haar scaling and mother vectors have Euclidean dot product `0`. -/
theorem dot_haarScalingVec_haarMotherVec_eq_zero :
    ∑ i : Fin 2, haarScalingVec i * haarMotherVec i = 0 := by
  rw [Fin.sum_univ_two, haarScalingVec_zero, haarScalingVec_one,
    haarMotherVec_zero, haarMotherVec_one]
  ring

/-- `Analysis.haarScalingEuclidean` and `Analysis.haarMotherEuclidean` are orthogonal in
`EuclideanSpace ℝ (Fin 2)`. -/
@[simp] theorem inner_haarScalingEuclidean_haarMotherEuclidean_eq_zero :
    ⟪haarScalingEuclidean, haarMotherEuclidean⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [haarScalingEuclidean_apply, haarMotherEuclidean_apply, haarScalingVec_zero,
    haarScalingVec_one, haarMotherVec_zero, haarMotherVec_one, RCLike.inner_apply]
  ring

/-- `Analysis.haarMotherEuclidean` and `Analysis.haarScalingEuclidean` are orthogonal in
`EuclideanSpace ℝ (Fin 2)`. -/
@[simp] theorem inner_haarMotherEuclidean_haarScalingEuclidean_eq_zero :
    ⟪haarMotherEuclidean, haarScalingEuclidean⟫_ℝ = 0 := by
  rw [real_inner_comm]
  exact inner_haarScalingEuclidean_haarMotherEuclidean_eq_zero

/-- The pair `(haarScalingEuclidean, haarMotherEuclidean)` forms an orthonormal family in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem orthonormal_haarEuclidean :
    Orthonormal ℝ ![haarScalingEuclidean, haarMotherEuclidean] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> simp

/-- Two-point orthogonal Haar filter bank energy conservation:
`((u + v) / √2) ^ 2 + ((u - v) / √2) ^ 2 = u ^ 2 + v ^ 2`. -/
theorem two_point_haar_energy_conservation (u v : ℝ) :
    ((u + v) / √2) ^ 2 + ((u - v) / √2) ^ 2 = u ^ 2 + v ^ 2 := by
  have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  calc ((u + v) / √(2 : ℝ)) ^ 2 + ((u - v) / √(2 : ℝ)) ^ 2
      = ((u + v) ^ 2 + (u - v) ^ 2) / √(2 : ℝ) ^ 2 := by ring
    _ = (2 * (u ^ 2 + v ^ 2)) / 2 := by rw [h2]; ring
    _ = u ^ 2 + v ^ 2 := by ring

/-- Left synthesis recovery for the two-point orthogonal Haar transform. -/
theorem two_point_haar_inversion_left (u v : ℝ) :
    ((u + v) / √2 + (u - v) / √2) / √2 = u := by
  have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  calc ((u + v) / √(2 : ℝ) + (u - v) / √(2 : ℝ)) / √(2 : ℝ)
      = (2 * u) / √(2 : ℝ) ^ 2 := by ring
    _ = u := by rw [h2]; ring

/-- Right synthesis recovery for the two-point orthogonal Haar transform. -/
theorem two_point_haar_inversion_right (u v : ℝ) :
    ((u + v) / √2 - (u - v) / √2) / √2 = v := by
  have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  calc ((u + v) / √(2 : ℝ) - (u - v) / √(2 : ℝ)) / √(2 : ℝ)
      = (2 * v) / √(2 : ℝ) ^ 2 := by ring
    _ = v := by rw [h2]; ring

/-! ### 2. Recursive J-Level Dyadic Haar DWT Pyramid and Parseval's Theorem -/

/-- Recursive $j$-level dyadic Haar DWT approximation coefficients of `f : ℕ → ℝ`.
At level `0`, this returns `f`; at level `j + 1`, coefficient `k` is the normalized sum
`(haarDwtApprox f j (2 * k) + haarDwtApprox f j (2 * k + 1)) / √2`. -/
noncomputable def haarDwtApprox (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => f
  | j + 1 => fun k ↦ (haarDwtApprox f j (2 * k) + haarDwtApprox f j (2 * k + 1)) / √2

/-- Definitional recursion formula for `Analysis.haarDwtApprox`. -/
theorem haarDwtApprox_def (f : ℕ → ℝ) :
    haarDwtApprox f =
      Nat.rec f (fun _ prev k ↦ (prev (2 * k) + prev (2 * k + 1)) / √2) := by
  ext j k
  induction j generalizing k with
  | zero => rfl
  | succ j ih => simp [haarDwtApprox, ih]

/-- At level `0`, `Analysis.haarDwtApprox f 0` equals `f`. -/
@[simp] theorem haarDwtApprox_zero (f : ℕ → ℝ) : haarDwtApprox f 0 = f := rfl

/-- Step recurrence for `Analysis.haarDwtApprox` at level `j + 1`. -/
@[simp] theorem haarDwtApprox_succ (f : ℕ → ℝ) (j k : ℕ) :
    haarDwtApprox f (j + 1) k =
      (haarDwtApprox f j (2 * k) + haarDwtApprox f j (2 * k + 1)) / √2 := rfl

/-- Recursive $j$-level dyadic Haar DWT detail coefficients of `f : ℕ → ℝ`.
At level `0`, this vanishes identically; at level `j + 1`, coefficient `k` is the normalized
difference `(haarDwtApprox f j (2 * k) - haarDwtApprox f j (2 * k + 1)) / √2`. -/
noncomputable def haarDwtDetail (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => 0
  | j + 1 => fun k ↦ (haarDwtApprox f j (2 * k) - haarDwtApprox f j (2 * k + 1)) / √2

/-- Definitional formula for `Analysis.haarDwtDetail`. -/
theorem haarDwtDetail_def (f : ℕ → ℝ) :
    haarDwtDetail f =
      Nat.rec 0 (fun j _ k ↦ (haarDwtApprox f j (2 * k) - haarDwtApprox f j (2 * k + 1)) / √2) := by
  ext j k
  cases j <;> rfl

/-- At level `0`, `Analysis.haarDwtDetail f 0` vanishes identically. -/
@[simp] theorem haarDwtDetail_zero (f : ℕ → ℝ) : haarDwtDetail f 0 = 0 := rfl

/-- Step recurrence for `Analysis.haarDwtDetail` at level `j + 1`. -/
@[simp] theorem haarDwtDetail_succ (f : ℕ → ℝ) (j k : ℕ) :
    haarDwtDetail f (j + 1) k =
      (haarDwtApprox f j (2 * k) - haarDwtApprox f j (2 * k + 1)) / √2 := rfl

/-- Expresses `Analysis.haarDwtApprox f (j + 1) k` as the inner product of the 2-tap block
`(haarDwtApprox f j (2 * k), haarDwtApprox f j (2 * k + 1))` with `Analysis.haarScalingVec`. -/
theorem haarDwtApprox_succ_eq_dot (f : ℕ → ℝ) (j k : ℕ) :
    haarDwtApprox f (j + 1) k =
      ∑ i : Fin 2, haarScalingVec i * haarDwtApprox f j (2 * k + i) := by
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, add_zero, Fin.val_one, haarScalingVec_zero, haarScalingVec_one,
    haarDwtApprox_succ]
  ring

/-- Expresses `Analysis.haarDwtDetail f (j + 1) k` as the inner product of the 2-tap block
`(haarDwtApprox f j (2 * k), haarDwtApprox f j (2 * k + 1))` with `Analysis.haarMotherVec`. -/
theorem haarDwtDetail_succ_eq_dot (f : ℕ → ℝ) (j k : ℕ) :
    haarDwtDetail f (j + 1) k =
      ∑ i : Fin 2, haarMotherVec i * haarDwtApprox f j (2 * k + i) := by
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, add_zero, Fin.val_one, haarMotherVec_zero, haarMotherVec_one,
    haarDwtDetail_succ]
  ring

private lemma sum_range_two_mul (g : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m), g k = ∑ k ∈ Finset.range m, (g (2 * k) + g (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

private lemma sum_range_two_pow_succ (g : ℕ → ℝ) (j : ℕ) :
    ∑ r ∈ Finset.range (2 ^ (j + 1)), g r =
      ∑ r ∈ Finset.range (2 ^ j), g r + ∑ r ∈ Finset.range (2 ^ j), g (2 ^ j + r) := by
  have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
  rw [hpow, Finset.sum_range_add]

/-- Closed-form dyadic block-sum representation of `Analysis.haarDwtApprox`:
`haarDwtApprox f j k = (∑ r ∈ Finset.range (2 ^ j), f (2 ^ j * k + r)) / √(2 ^ j)`. -/
theorem haarDwtApprox_eq_block_sum (f : ℕ → ℝ) (j k : ℕ) :
    haarDwtApprox f j k = (∑ r ∈ Finset.range (2 ^ j), f (2 ^ j * k + r)) / √(2 ^ j) := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    rw [haarDwtApprox_succ, ih (2 * k), ih (2 * k + 1)]
    have hsqrt : √((2 : ℝ) ^ (j + 1)) = √((2 : ℝ) ^ j) * √(2 : ℝ) := by
      rw [pow_succ, Real.sqrt_mul (by positivity)]
    have hsum1 : ∑ r ∈ Finset.range (2 ^ j), f (2 ^ j * (2 * k) + r) =
        ∑ r ∈ Finset.range (2 ^ j), f (2 ^ (j + 1) * k + r) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring_nf
    have hsum2 : ∑ r ∈ Finset.range (2 ^ j), f (2 ^ j * (2 * k + 1) + r) =
        ∑ r ∈ Finset.range (2 ^ j), f (2 ^ (j + 1) * k + (2 ^ j + r)) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring_nf
    rw [hsqrt, hsum1, hsum2, sum_range_two_pow_succ (fun r ↦ f (2 ^ (j + 1) * k + r)) j]
    ring

/-- One-step dyadic Haar energy conservation: the sum of squared level-`(j + 1)` approximation
and detail energies over `Finset.range m` equals the level-`j` approximation energy over
`Finset.range (2 * m)`. -/
theorem sum_sq_haarDwtApprox_succ_add_detail (f : ℕ → ℝ) (j m : ℕ) :
    ∑ k ∈ Finset.range m, haarDwtApprox f (j + 1) k ^ 2 +
        ∑ k ∈ Finset.range m, haarDwtDetail f (j + 1) k ^ 2 =
      ∑ k ∈ Finset.range (2 * m), haarDwtApprox f j k ^ 2 := by
  rw [← Finset.sum_add_distrib, sum_range_two_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [haarDwtApprox_succ, haarDwtDetail_succ]
  exact two_point_haar_energy_conservation _ _

/-- Discrete Parseval's Theorem for the $J$-level dyadic Haar multiresolution pyramid:
for all `f : ℕ → ℝ` and `J M : ℕ`, the signal energy over `Finset.range (2 ^ J * M)` decomposes
orthogonally into the level-`J` coarse approximation energy over `Finset.range M` plus the sum of
level-`j` detail energies over `Finset.range (2 ^ (J - j) * M)` for `1 ≤ j ≤ J`. -/
theorem haarMra_parseval_energy (f : ℕ → ℝ) (J M : ℕ) :
    ∑ n ∈ Finset.range (2 ^ J * M), f n ^ 2 =
      ∑ k ∈ Finset.range M, haarDwtApprox f J k ^ 2 +
        ∑ j ∈ Finset.Icc 1 J,
          ∑ k ∈ Finset.range (2 ^ (J - j) * M), haarDwtDetail f j k ^ 2 := by
  induction J generalizing M with
  | zero => simp
  | succ J ih =>
    have hpow : 2 ^ (J + 1) * M = 2 ^ J * (2 * M) := by ring
    rw [hpow, ih (2 * M), ← sum_sq_haarDwtApprox_succ_add_detail f J M]
    have hcong : ∑ j ∈ Finset.Icc 1 J,
        ∑ k ∈ Finset.range (2 ^ (J - j) * (2 * M)), haarDwtDetail f j k ^ 2 =
        ∑ j ∈ Finset.Icc 1 J,
        ∑ k ∈ Finset.range (2 ^ (J + 1 - j) * M), haarDwtDetail f j k ^ 2 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ J := (Finset.mem_Icc.mp hj).2
      have hexp : J + 1 - j = (J - j) + 1 := by omega
      have hmul : 2 ^ (J - j) * (2 * M) = 2 ^ (J + 1 - j) * M := by
        rw [hexp, pow_succ]
        ring
      rw [hmul]
    rw [hcong, Finset.sum_Icc_succ_top (by omega : 1 ≤ J + 1)]
    simp only [Nat.sub_self, pow_zero, one_mul]
    ring

/-- Unit-block corollary of `Analysis.haarMra_parseval_energy` (`M = 1`): the signal energy on
`Finset.range (2 ^ J)` equals `haarDwtApprox f J 0 ^ 2` plus all detail energies across scales
`1 ≤ j ≤ J`. -/
theorem haarMra_parseval_energy_unit (f : ℕ → ℝ) (J : ℕ) :
    ∑ n ∈ Finset.range (2 ^ J), f n ^ 2 =
      haarDwtApprox f J 0 ^ 2 +
        ∑ j ∈ Finset.Icc 1 J, ∑ k ∈ Finset.range (2 ^ (J - j)), haarDwtDetail f j k ^ 2 := by
  simpa using haarMra_parseval_energy f J 1

/-! ### 3. Reconstructed MRA Signals and Exact Decomposition -/

/-- The scale-`j` reconstructed MRA approximation signal of `f : ℕ → ℝ`, given by the
piecewise-constant dyadic block average `haarDwtApprox f j (n / 2 ^ j) / √(2 ^ j)`. -/
noncomputable def haarMraApprox (f : ℕ → ℝ) (j n : ℕ) : ℝ :=
  haarDwtApprox f j (n / 2 ^ j) / √(2 ^ j)

/-- Definitional equation for `Analysis.haarMraApprox`. -/
theorem haarMraApprox_def (f : ℕ → ℝ) (j n : ℕ) :
    haarMraApprox f j n = haarDwtApprox f j (n / 2 ^ j) / √(2 ^ j) := rfl

/-- At scale `0`, `Analysis.haarMraApprox f 0 n` recovers `f n` identically. -/
@[simp] theorem haarMraApprox_zero (f : ℕ → ℝ) (n : ℕ) : haarMraApprox f 0 n = f n := by
  simp [haarMraApprox]

/-- The scale-`j` reconstructed MRA detail signal of `f : ℕ → ℝ`, defined as the inter-scale
projection difference `haarMraApprox f (j - 1) n - haarMraApprox f j n`. -/
noncomputable def haarMraDetail (f : ℕ → ℝ) (j n : ℕ) : ℝ :=
  haarMraApprox f (j - 1) n - haarMraApprox f j n

/-- Definitional equation for `Analysis.haarMraDetail`. -/
theorem haarMraDetail_def (f : ℕ → ℝ) (j n : ℕ) :
    haarMraDetail f j n = haarMraApprox f (j - 1) n - haarMraApprox f j n := rfl

/-- At scale `0`, `Analysis.haarMraDetail f 0 n` vanishes identically. -/
@[simp] theorem haarMraDetail_zero (f : ℕ → ℝ) (n : ℕ) : haarMraDetail f 0 n = 0 := by
  simp [haarMraDetail]

/-- Expresses `Analysis.haarMraApprox f j n` directly as the arithmetic average of `f` over the
dyadic block of length `2 ^ j` containing `n`. -/
theorem haarMraApprox_eq_block_avg (f : ℕ → ℝ) (j n : ℕ) :
    haarMraApprox f j n =
      (∑ r ∈ Finset.range (2 ^ j), f (2 ^ j * (n / 2 ^ j) + r)) / (2 ^ j : ℝ) := by
  rw [haarMraApprox_def, haarDwtApprox_eq_block_sum, div_div, ← Real.sqrt_mul (by positivity),
    Real.sqrt_mul_self (by positivity)]

/-- Wavelet synthesis formula for `Analysis.haarMraDetail`: at level `j + 1`, `haarMraDetail`
equals `± haarDwtDetail f (j + 1) (n / 2 ^ (j + 1)) / √(2 ^ (j + 1))`, with sign `+1` on the
left half-block (`(n / 2 ^ j) % 2 = 0`) and `-1` on the right half-block. -/
theorem haarMraDetail_succ_eq_signed_detail (f : ℕ → ℝ) (j n : ℕ) :
    haarMraDetail f (j + 1) n =
      (if (n / 2 ^ j) % 2 = 0 then 1 else -1) *
        haarDwtDetail f (j + 1) (n / 2 ^ (j + 1)) / √(2 ^ (j + 1)) := by
  rw [haarMraDetail_def, Nat.add_sub_cancel, haarMraApprox_def, haarMraApprox_def]
  set q := n / 2 ^ j
  set k := n / 2 ^ (j + 1)
  have hk : k = q / 2 := by
    dsimp [k, q]
    rw [pow_succ, Nat.div_div_eq_div_mul]
  have hsqrt : √((2 : ℝ) ^ (j + 1)) = √((2 : ℝ) ^ j) * √(2 : ℝ) := by
    rw [pow_succ, Real.sqrt_mul (by positivity)]
  have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hne : √((2 : ℝ) ^ j) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  rw [haarDwtApprox_succ, haarDwtDetail_succ, hsqrt]
  split_ifs with hmod
  · have hq : q = 2 * k := by omega
    rw [hq]
    field_simp
    rw [h2]
    ring
  · have hq : q = 2 * k + 1 := by omega
    rw [hq]
    field_simp
    rw [h2]
    ring

/-- Exact pointwise MRA reconstruction: for all `f : ℕ → ℝ` and all `J n : ℕ`,
`f n = haarMraApprox f J n + ∑ j ∈ Finset.Icc 1 J, haarMraDetail f j n`. -/
theorem haarMra_decomposition (f : ℕ → ℝ) (J n : ℕ) :
    f n = haarMraApprox f J n + ∑ j ∈ Finset.Icc 1 J, haarMraDetail f j n := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ J + 1), haarMraDetail_def, Nat.add_sub_cancel]
    linarith

private lemma sum_range_mul_dyadic (g : ℕ → ℝ) (j M : ℕ) :
    ∑ n ∈ Finset.range (2 ^ j * M), g (n / 2 ^ j) = 2 ^ j * ∑ k ∈ Finset.range M, g k := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hsplit : 2 ^ j * (M + 1) = 2 ^ j * M + 2 ^ j := by ring
    rw [hsplit, Finset.sum_range_add, ih, Finset.sum_range_succ]
    have hconst : ∑ x ∈ Finset.range (2 ^ j), g ((2 ^ j * M + x) / 2 ^ j) =
        2 ^ j * g M := by
      have hcongr : ∑ x ∈ Finset.range (2 ^ j), g ((2 ^ j * M + x) / 2 ^ j) =
          ∑ _x ∈ Finset.range (2 ^ j), g M := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxlt : x < 2 ^ j := Finset.mem_range.mp hx
        have hdiv : (2 ^ j * M + x) / 2 ^ j = M := by
          rw [Nat.mul_add_div (by positivity : 0 < 2 ^ j), Nat.div_eq_of_lt hxlt, add_zero]
        rw [hdiv]
      rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      rfl
    rw [hconst]
    ring

/-- Signal-domain energy of `Analysis.haarMraApprox f j`: on `Finset.range (2 ^ j * M)`, the sum of
squares of the piecewise-constant approximation signal equals the sum of squares of the level-`j`
DWT approximation coefficients over `Finset.range M`. -/
theorem sum_sq_haarMraApprox (f : ℕ → ℝ) (j M : ℕ) :
    ∑ n ∈ Finset.range (2 ^ j * M), haarMraApprox f j n ^ 2 =
      ∑ k ∈ Finset.range M, haarDwtApprox f j k ^ 2 := by
  have hterm : ∀ n : ℕ, haarMraApprox f j n ^ 2 =
      haarDwtApprox f j (n / 2 ^ j) ^ 2 / (2 ^ j : ℝ) := by
    intro n
    rw [haarMraApprox_def, div_pow, Real.sq_sqrt (by positivity)]
  simp_rw [hterm, ← Finset.sum_div]
  rw [sum_range_mul_dyadic (fun k ↦ haarDwtApprox f j k ^ 2) j M]
  have hne : (2 : ℝ) ^ j ≠ 0 := by positivity
  field_simp

/-- Signal-domain energy of `Analysis.haarMraDetail f j` for `1 ≤ j ≤ J`: on
`Finset.range (2 ^ J * M)`, the sum of squares of the reconstructed scale-`j` detail signal equals
the sum of squares of the level-`j` DWT detail coefficients over
`Finset.range (2 ^ (J - j) * M)`. -/
theorem sum_sq_haarMraDetail (f : ℕ → ℝ) {j J : ℕ} (hj1 : 1 ≤ j) (hjJ : j ≤ J) (M : ℕ) :
    ∑ n ∈ Finset.range (2 ^ J * M), haarMraDetail f j n ^ 2 =
      ∑ k ∈ Finset.range (2 ^ (J - j) * M), haarDwtDetail f j k ^ 2 := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hterm : ∀ n : ℕ, haarMraDetail f (j' + 1) n ^ 2 =
      haarDwtDetail f (j' + 1) (n / 2 ^ (j' + 1)) ^ 2 / (2 ^ (j' + 1) : ℝ) := by
    intro n
    rw [haarMraDetail_succ_eq_signed_detail, div_pow, mul_pow]
    have hsign : (if (n / 2 ^ j') % 2 = 0 then (1 : ℝ) else -1) ^ 2 = 1 := by
      split_ifs <;> norm_num
    rw [hsign, one_mul, Real.sq_sqrt (by positivity)]
  have hpow : 2 ^ J * M = 2 ^ (j' + 1) * (2 ^ (J - (j' + 1)) * M) := by
    have hexp : J = (j' + 1) + (J - (j' + 1)) := by omega
    conv_lhs => rw [hexp, pow_add]
    ring
  simp_rw [hterm]
  rw [hpow, ← Finset.sum_div,
    sum_range_mul_dyadic (fun k ↦ haarDwtDetail f (j' + 1) k ^ 2) (j' + 1)
      (2 ^ (J - (j' + 1)) * M)]
  have hne : (2 : ℝ) ^ (j' + 1) ≠ 0 := by positivity
  field_simp

/-- Signal-domain Parseval identity for the $J$-level Haar MRA: on `Finset.range (2 ^ J * M)`,
the signal energy equals the coarse MRA approximation energy plus the sum of reconstructed MRA
detail energies across levels `1 ≤ j ≤ J`. -/
theorem haarMra_signal_parseval_energy (f : ℕ → ℝ) (J M : ℕ) :
    ∑ n ∈ Finset.range (2 ^ J * M), f n ^ 2 =
      ∑ n ∈ Finset.range (2 ^ J * M), haarMraApprox f J n ^ 2 +
        ∑ j ∈ Finset.Icc 1 J,
          ∑ n ∈ Finset.range (2 ^ J * M), haarMraDetail f j n ^ 2 := by
  rw [haarMra_parseval_energy f J M, sum_sq_haarMraApprox f J M]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjJ⟩
  exact (sum_sq_haarMraDetail f hj1 hjJ M).symm

/-- Non-degenerate 4-point dyadic Haar DWT witness verifying exact coarse and detail coefficients
and Parseval energy conservation across `J = 2` levels. -/
theorem haarDwt_four_point_witness :
    let f : ℕ → ℝ := fun n ↦ match n with
      | 0 => 3
      | 1 => 1
      | 2 => 5
      | 3 => -1
      | _ => 0
    haarDwtApprox f 2 0 = 4 ∧
      haarDwtDetail f 2 0 = 0 ∧
      haarDwtDetail f 1 0 = √2 ∧
      haarDwtDetail f 1 1 = 3 * √2 ∧
      ∑ n ∈ Finset.range 4, f n ^ 2 = 36 := by
  intro f
  have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hne : √(2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  have ha10 : haarDwtApprox f 1 0 = 2 * √2 := by
    simp only [haarDwtApprox_succ, haarDwtApprox_zero, f]
    field_simp
    rw [h2]
    norm_num
  have ha11 : haarDwtApprox f 1 1 = 2 * √2 := by
    simp only [haarDwtApprox_succ, haarDwtApprox_zero, f]
    field_simp
    rw [h2]
    norm_num
  have ha20 : haarDwtApprox f 2 0 = 4 := by
    rw [haarDwtApprox_succ, ha10, ha11]
    field_simp
    norm_num
  have hd20 : haarDwtDetail f 2 0 = 0 := by
    rw [haarDwtDetail_succ, ha10, ha11]
    ring
  have hd10 : haarDwtDetail f 1 0 = √2 := by
    simp only [haarDwtDetail_succ, haarDwtApprox_zero, f]
    field_simp
    rw [h2]
    norm_num
  have hd11 : haarDwtDetail f 1 1 = 3 * √2 := by
    simp only [haarDwtDetail_succ, haarDwtApprox_zero, f]
    field_simp
    rw [h2]
    norm_num
  have henergy : ∑ n ∈ Finset.range 4, f n ^ 2 = 36 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, f]
    norm_num
  exact ⟨ha20, hd20, hd10, hd11, henergy⟩

/-- Piecewise constancy of `Analysis.haarMraApprox`: `haarMraApprox f j` takes the same value at any
two indices `m n : ℕ` lying in the same dyadic block (`m / 2 ^ j = n / 2 ^ j`). -/
theorem haarMraApprox_eq_of_div_eq (f : ℕ → ℝ) (j : ℕ) {m n : ℕ} (h : m / 2 ^ j = n / 2 ^ j) :
    haarMraApprox f j m = haarMraApprox f j n := by
  rw [haarMraApprox_def, haarMraApprox_def, h]

/-- On every dyadic block `[2 ^ (j + 1) * k, 2 ^ (j + 1) * (k + 1))`, the reconstructed MRA
detail signal `Analysis.haarMraDetail f (j + 1)` sums to `0`. -/
theorem sum_haarMraDetail_dyadic_block_eq_zero (f : ℕ → ℝ) (j k : ℕ) :
    ∑ r ∈ Finset.range (2 ^ (j + 1)), haarMraDetail f (j + 1) (2 ^ (j + 1) * k + r) = 0 := by
  have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
  rw [hpow, Finset.sum_range_add]
  have hleft : ∀ r ∈ Finset.range (2 ^ j),
      haarMraDetail f (j + 1) ((2 ^ j + 2 ^ j) * k + r) =
        haarDwtDetail f (j + 1) k / √(2 ^ (j + 1)) := by
    intro r hr
    have hrlt : r < 2 ^ j := Finset.mem_range.mp hr
    have hidx1 : ((2 ^ j + 2 ^ j) * k + r) / 2 ^ j = 2 * k := by
      have hrew : (2 ^ j + 2 ^ j) * k + r = 2 ^ j * (2 * k) + r := by ring
      rw [hrew, Nat.mul_add_div (by positivity : 0 < 2 ^ j), Nat.div_eq_of_lt hrlt, add_zero]
    have hidx2 : ((2 ^ j + 2 ^ j) * k + r) / 2 ^ (j + 1) = k := by
      have hrlt2 : r < 2 ^ (j + 1) := by omega
      have hrew : (2 ^ j + 2 ^ j) * k + r = 2 ^ (j + 1) * k + r := by ring
      rw [hrew, Nat.mul_add_div (by positivity : 0 < 2 ^ (j + 1)), Nat.div_eq_of_lt hrlt2,
        add_zero]
    rw [haarMraDetail_succ_eq_signed_detail, hidx1, hidx2]
    simp
  have hright : ∀ r ∈ Finset.range (2 ^ j),
      haarMraDetail f (j + 1) ((2 ^ j + 2 ^ j) * k + (2 ^ j + r)) =
        -(haarDwtDetail f (j + 1) k / √(2 ^ (j + 1))) := by
    intro r hr
    have hrlt : r < 2 ^ j := Finset.mem_range.mp hr
    have hidx1 : ((2 ^ j + 2 ^ j) * k + (2 ^ j + r)) / 2 ^ j = 2 * k + 1 := by
      have hrew : (2 ^ j + 2 ^ j) * k + (2 ^ j + r) = 2 ^ j * (2 * k + 1) + r := by ring
      rw [hrew, Nat.mul_add_div (by positivity : 0 < 2 ^ j), Nat.div_eq_of_lt hrlt, add_zero]
    have hidx2 : ((2 ^ j + 2 ^ j) * k + (2 ^ j + r)) / 2 ^ (j + 1) = k := by
      have hrlt2 : 2 ^ j + r < 2 ^ (j + 1) := by omega
      have hrew : (2 ^ j + 2 ^ j) * k + (2 ^ j + r) = 2 ^ (j + 1) * k + (2 ^ j + r) := by ring
      rw [hrew, Nat.mul_add_div (by positivity : 0 < 2 ^ (j + 1)), Nat.div_eq_of_lt hrlt2,
        add_zero]
    rw [haarMraDetail_succ_eq_signed_detail, hidx1, hidx2]
    have hodd : (2 * k + 1) % 2 ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hodd)]
    ring
  have hs1 : ∑ r ∈ Finset.range (2 ^ j),
      haarMraDetail f (j + 1) ((2 ^ j + 2 ^ j) * k + r) =
      ∑ _r ∈ Finset.range (2 ^ j), haarDwtDetail f (j + 1) k / √(2 ^ (j + 1)) :=
    Finset.sum_congr rfl hleft
  have hs2 : ∑ r ∈ Finset.range (2 ^ j),
      haarMraDetail f (j + 1) ((2 ^ j + 2 ^ j) * k + (2 ^ j + r)) =
      ∑ _r ∈ Finset.range (2 ^ j), -(haarDwtDetail f (j + 1) k / √(2 ^ (j + 1))) :=
    Finset.sum_congr rfl hright
  rw [hs1, hs2, Finset.sum_neg_distrib, add_neg_cancel]

end Analysis
