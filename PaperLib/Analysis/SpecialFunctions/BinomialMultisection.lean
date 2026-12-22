module

public import PaperLib.Analysis.SpecialFunctions.LogSineBinomial
public import Mathlib.RingTheory.Binomial

import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Binomial Series Multisection on the Unit Circle

This module establishes root-of-unity multisection identities for norm-summable series in
complex Banach spaces and applies them to the boundary binomial series from
`PaperLib.Analysis.SpecialFunctions.LogSineBinomial` to evaluate evenly spaced sums of
generalized binomial coefficients $\sum_{k=0}^\infty \binom{\gamma}{t + ks}$ for arbitrary real
exponents $\gamma > 0$ and residue classes $0 \le t < s$.

## Main declarations

* `Complex.sum_exp_two_pi_I_div_mul_int`: root-of-unity orthogonality filter
  $\sum_{j=0}^{s-1} \omega^{j m} = s \cdot \mathbf{1}_{s \mid m}$ for $\omega = e^{2\pi i / s}$.
* `Complex.hasSum_multisection_of_summable_norm`: root-of-unity multisection of an arbitrary
  norm-summable series in a complex Banach space along arithmetic progressions $t + k s$.
* `Complex.summable_ringChoose_add_mul_of_pos`: absolute convergence of
  $k \mapsto \binom{\gamma}{t + k s}$ for $\gamma > 0$ and $s \ge 1$.
* `Complex.hasSum_ringChoose_mul_pow_add_mul_of_pos`,
  `Complex.hasSum_ringChoose_add_mul_of_pos`,
  `Complex.hasSum_neg_one_pow_mul_ringChoose_add_mul_of_pos`,
  `Real.hasSum_ringChoose_add_mul_of_pos`: exact evaluation
  $\sum_{k=0}^\infty \binom{\gamma}{t + k s} z^{t + ks}
  = \frac{1}{s}\sum_{j=0}^{s-1} \omega^{-jt} (1 + z\omega^j)^\gamma$ for $\gamma > 0$,
  $0 \le t < s$, and $\|z\| \le 1$, together with its $z = \pm 1$ and real-part specializations.
* `Complex.sum_natChoose_add_mul_eq`: classical finite-sum multisection for integer exponents
  $\gamma = m \in \mathbb{N}$.
* `Real.not_summable_ringChoose_neg_one_add_mul`,
  `Real.tsum_ringChoose_half_two_add_two_ne`: sharpness counterexamples showing divergence at
  $\gamma = -1$ and failure of the closed form when $t \ge s$.

## References

* Mark Edelman, Avigayil Helman, *Asymptotically periodic points, bifurcations, and transition
  to chaos in fractional difference maps*, arXiv:2209.15462 (2022) (source licensed under CC BY
  4.0).
-/

public section

open Filter Finset
open scoped Topology

namespace Complex

/-! ### Root-of-unity orthogonality and general series multisection -/

/-- Root-of-unity orthogonality filter: for an integer `s ≥ 1` and `m : ℤ`, with
`ω = exp (2 * π * I / s)`, the sum `∑ j ∈ Finset.range s, ω ^ (j * m : ℤ)` equals `s` if
`(s : ℤ) ∣ m` and `0` otherwise. -/
theorem sum_exp_two_pi_I_div_mul_int {s : ℕ} (hs : 1 ≤ s) (m : ℤ) :
    ∑ j ∈ Finset.range s,
        (Complex.exp (2 * Real.pi * Complex.I / (s : ℂ))) ^ ((j : ℤ) * m) =
      if (s : ℤ) ∣ m then (s : ℂ) else 0 := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (s : ℂ))
  have hω : IsPrimitiveRoot ω s := Complex.isPrimitiveRoot_exp s (by omega)
  have hterm : ∀ j : ℕ,
      (Complex.exp (2 * Real.pi * Complex.I / (s : ℂ))) ^ ((j : ℤ) * m) = (ω ^ m) ^ j :=
    fun j ↦ by
      dsimp only [ω]
      rw [mul_comm (j : ℤ) m, zpow_mul, zpow_natCast]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
  split_ifs with hdvd
  · have h1 : ω ^ m = 1 := (hω.zpow_eq_one_iff_dvd m).mpr hdvd
    have hpow : ∀ j : ℕ, (ω ^ m) ^ j = 1 := fun j ↦ by rw [h1, one_pow]
    simp_rw [hpow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · have hne : ω ^ m ≠ 1 := fun h ↦ hdvd ((hω.zpow_eq_one_iff_dvd m).mp h)
    rw [geom_sum_eq hne s]
    have hs1 : (ω ^ m) ^ s = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm m (s : ℤ), zpow_mul, zpow_natCast,
        hω.pow_eq_one, one_zpow]
    rw [hs1, sub_self, zero_div]

private lemma norm_exp_two_pi_I_div_zpow (s : ℕ) (k : ℤ) :
    ‖(Complex.exp (2 * Real.pi * Complex.I / (s : ℂ))) ^ k‖ = 1 := by
  have h1 : ‖Complex.exp (2 * Real.pi * Complex.I / (s : ℂ))‖ = 1 := by
    have hre : (2 * Real.pi * Complex.I / (s : ℂ)).re = 0 := by
      have : 2 * Real.pi * Complex.I / (s : ℂ) =
          (((2 * Real.pi / (s : ℝ) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [this]
      simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  rw [norm_zpow, h1, one_zpow]

private lemma arithmetic_progression_mem_iff {s t n : ℕ} (ht : t < s) :
    (s : ℤ) ∣ ((n : ℤ) - (t : ℤ)) ↔ ∃ k : ℕ, n = t + k * s := by
  constructor
  · rintro ⟨q, hq⟩
    have hq_gt : -1 < q := by
      have h1 : -((s : ℤ)) < (s : ℤ) * q := by
        rw [← hq]
        have ht' : (t : ℤ) < (s : ℤ) := Int.ofNat_lt.mpr ht
        linarith [Int.natCast_nonneg n]
      nlinarith
    have hq_nn : 0 ≤ q := by omega
    lift q to ℕ using hq_nn
    refine ⟨q, ?_⟩
    zify
    linarith
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    ring

/-- **Banach-space series multisection**: for any norm-summable sequence `f : ℕ → E` in a complex
Banach space `E`, modulus `s ≥ 1`, and residue `t < s`, with `ω = exp (2 * π * I / s)`,
the subsequence `k ↦ f (t + k * s)` is summable with sum
`(s : ℂ)⁻¹ • ∑ j ∈ Finset.range s, ω ^ (-(j * t : ℤ)) • ∑' n : ℕ, ω ^ (j * n : ℤ) • f n`. -/
theorem hasSum_multisection_of_summable_norm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f : ℕ → E} (hf : Summable fun n : ℕ ↦ ‖f n‖)
    {s t : ℕ} (hs : 1 ≤ s) (ht : t < s) :
    HasSum (fun k : ℕ ↦ f (t + k * s))
      ((s : ℂ)⁻¹ • ∑ j ∈ Finset.range s,
        ((Complex.exp (2 * Real.pi * Complex.I / (s : ℂ))) ^ (-((j : ℤ) * (t : ℤ)))) •
          ∑' n : ℕ, ((Complex.exp (2 * Real.pi * Complex.I / (s : ℂ))) ^ ((j : ℤ) * (n : ℤ))) •
            f n) := by
  classical
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (s : ℂ))
  have hsum_j : ∀ j : ℕ, Summable fun n : ℕ ↦ ω ^ ((j : ℤ) * (n : ℤ)) • f n := by
    intro j
    refine Summable.of_norm_bounded hf fun n ↦ ?_
    rw [norm_smul, norm_exp_two_pi_I_div_zpow, one_mul]
  have hhas_j : ∀ j ∈ Finset.range s,
      HasSum (fun n : ℕ ↦ ω ^ (-((j : ℤ) * (t : ℤ))) • (ω ^ ((j : ℤ) * (n : ℤ)) • f n))
        (ω ^ (-((j : ℤ) * (t : ℤ))) • ∑' n : ℕ, ω ^ ((j : ℤ) * (n : ℤ)) • f n) := by
    intro j _
    exact (hsum_j j).hasSum.const_smul (ω ^ (-((j : ℤ) * (t : ℤ))))
  have htot := (hasSum_sum hhas_j).const_smul (s : ℂ)⁻¹
  have hsimp_n : ∀ n : ℕ,
      (s : ℂ)⁻¹ • ∑ j ∈ Finset.range s,
        ω ^ (-((j : ℤ) * (t : ℤ))) • (ω ^ ((j : ℤ) * (n : ℤ)) • f n) =
      if n ∈ Set.range (fun k : ℕ ↦ t + k * s) then f n else 0 := by
    intro n
    have hpull : ∑ j ∈ Finset.range s,
        ω ^ (-((j : ℤ) * (t : ℤ))) • (ω ^ ((j : ℤ) * (n : ℤ)) • f n) =
        (∑ j ∈ Finset.range s, ω ^ ((j : ℤ) * ((n : ℤ) - (t : ℤ)))) • f n := by
      rw [sum_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, ← zpow_add₀ (Complex.exp_ne_zero _)]
      congr 2
      ring
    rw [hpull, smul_smul, sum_exp_two_pi_I_div_mul_int hs ((n : ℤ) - (t : ℤ))]
    have hs_ne : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    by_cases hmem : n ∈ Set.range (fun k : ℕ ↦ t + k * s)
    · have hdvd : (s : ℤ) ∣ ((n : ℤ) - (t : ℤ)) := by
        obtain ⟨k, hk⟩ := Set.mem_range.mp hmem
        exact (arithmetic_progression_mem_iff ht).mpr ⟨k, hk.symm⟩
      simp only [hdvd, hmem, ite_true, inv_mul_cancel₀ hs_ne, one_smul]
    · have hndvd : ¬ (s : ℤ) ∣ ((n : ℤ) - (t : ℤ)) := fun h ↦ by
        obtain ⟨k, hk⟩ := (arithmetic_progression_mem_iff ht).mp h
        exact hmem (Set.mem_range.mpr ⟨k, hk.symm⟩)
      simp only [hndvd, hmem, ite_false, mul_zero, zero_smul]
  let L := (s : ℂ)⁻¹ • ∑ j ∈ Finset.range s,
    ω ^ (-((j : ℤ) * (t : ℤ))) • ∑' n : ℕ, ω ^ ((j : ℤ) * (n : ℤ)) • f n
  have htot' : HasSum (Set.indicator (Set.range (fun k : ℕ ↦ t + k * s)) f) L := by
    refine htot.congr_fun fun n ↦ ?_
    rw [hsimp_n n, Set.indicator]
  have hsub := (hasSum_subtype_iff_indicator (s := Set.range (fun k : ℕ ↦ t + k * s))).mpr htot'
  have hinj : Function.Injective (fun k : ℕ ↦ t + k * s) := fun a b hab ↦
    Nat.eq_of_mul_eq_mul_right hs (Nat.add_left_cancel hab)
  let e : ℕ ≃ Set.range (fun k : ℕ ↦ t + k * s) := Equiv.ofInjective _ hinj
  exact (e.hasSum_iff (f := fun x : Set.range (fun k : ℕ ↦ t + k * s) ↦ f x.val)).mpr hsub

/-! ### Binomial series multisection for positive real and natural exponents -/

/-- Absolute summability along an arithmetic progression: for `γ > 0` and `s ≥ 1`,
`k ↦ ((Ring.choose γ (t + k * s) : ℝ) : ℂ)` is summable. -/
theorem summable_ringChoose_add_mul_of_pos {γ : ℝ} (hγ : 0 < γ) {s : ℕ} (hs : 1 ≤ s)
    (t : ℕ) :
    Summable fun k : ℕ ↦ ((Ring.choose γ (t + k * s) : ℝ) : ℂ) := by
  have hinj : Function.Injective (fun k : ℕ ↦ t + k * s) := fun a b hab ↦
    Nat.eq_of_mul_eq_mul_right hs (Nat.add_left_cancel hab)
  have hnorm : Summable fun k : ℕ ↦ |Ring.choose γ (t + k * s)| :=
    (Real.summable_abs_ringChoose_of_pos hγ).comp_injective hinj
  refine Summable.of_norm_bounded hnorm fun k ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs]

/-- **Binomial series multisection on the closed unit disk**: for any real `γ > 0`, `z : ℂ` with
`‖z‖ ≤ 1`, modulus `s ≥ 1`, and residue `t < s`, with `ω = exp (2 * π * I / s)`,
$$\sum_{k=0}^\infty \binom{\gamma}{t + k s} z^{t + k s}
  = \frac{1}{s} \sum_{j=0}^{s-1} \omega^{-j t} (1 + z \omega^j)^\gamma.$$ -/
theorem hasSum_ringChoose_mul_pow_add_mul_of_pos {γ : ℝ} (hγ : 0 < γ) {z : ℂ} (hz : ‖z‖ ≤ 1)
    {s t : ℕ} (hs : 1 ≤ s) (ht : t < s) :
    HasSum (fun k : ℕ ↦ ((Ring.choose γ (t + k * s) : ℝ) : ℂ) * z ^ (t + k * s))
      ((s : ℂ)⁻¹ * ∑ j ∈ Finset.range s,
        (Complex.exp (2 * Real.pi * Complex.I / (s : ℂ))) ^ (-((j : ℤ) * (t : ℤ))) *
          (1 + z * (Complex.exp (2 * Real.pi * Complex.I / (s : ℂ))) ^ j) ^ (γ : ℂ)) := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (s : ℂ))
  let f : ℕ → ℂ := fun n ↦ ((Ring.choose γ n : ℝ) : ℂ) * z ^ n
  have hf_norm : Summable fun n : ℕ ↦ ‖f n‖ := by
    refine (Real.summable_abs_ringChoose_of_pos hγ).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun n ↦ ?_
    dsimp only [f]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)
  have hmul := hasSum_multisection_of_summable_norm hf_norm hs ht
  have htsum_j : ∀ j : ℕ,
      ∑' n : ℕ, ω ^ ((j : ℤ) * (n : ℤ)) • f n = (1 + z * ω ^ j) ^ (γ : ℂ) := by
    intro j
    let w : ℂ := -(z * ω ^ j)
    have hw : ‖w‖ ≤ 1 := by
      dsimp only [w]
      rw [norm_neg, norm_mul]
      have hω1 : ‖ω ^ j‖ = 1 := by
        simpa [zpow_natCast] using norm_exp_two_pi_I_div_zpow s j
      rw [hω1, mul_one]
      exact hz
    have hhs := Real.hasSum_ringChoose_mul_pow_of_pos hγ hw
    have hterm : ∀ n : ℕ,
        ω ^ ((j : ℤ) * (n : ℤ)) • f n =
          (-1 : ℂ) ^ n * ((Ring.choose γ n : ℝ) : ℂ) * w ^ n := by
      intro n
      dsimp only [f, w]
      rw [smul_eq_mul, zpow_mul, zpow_natCast, zpow_natCast]
      have hpow : (-1 : ℂ) ^ n * (-(z * ω ^ j)) ^ n = (z * ω ^ j) ^ n := by
        rw [← mul_pow, show (-1 : ℂ) * -(z * ω ^ j) = z * ω ^ j by ring]
      calc
        (ω ^ j) ^ n * (((Ring.choose γ n : ℝ) : ℂ) * z ^ n)
            = ((Ring.choose γ n : ℝ) : ℂ) * (z * ω ^ j) ^ n := by rw [mul_pow]; ring
        _ = ((Ring.choose γ n : ℝ) : ℂ) * ((-1 : ℂ) ^ n * (-(z * ω ^ j)) ^ n) := by
              rw [hpow]
        _ = (-1 : ℂ) ^ n * ((Ring.choose γ n : ℝ) : ℂ) * (-(z * ω ^ j)) ^ n := by ring
    simp_rw [hterm]
    rw [hhs.tsum_eq]
    congr 1
    dsimp only [w]
    ring
  have hsum_eq :
      (s : ℂ)⁻¹ * ∑ j ∈ Finset.range s, ω ^ (-((j : ℤ) * (t : ℤ))) * (1 + z * ω ^ j) ^ (γ : ℂ) =
        (s : ℂ)⁻¹ • ∑ j ∈ Finset.range s,
          ω ^ (-((j : ℤ) * (t : ℤ))) • ∑' n : ℕ, ω ^ ((j : ℤ) * (n : ℤ)) • f n := by
    rw [smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_eq_mul, htsum_j j]
  rw [hsum_eq]
  exact hmul

/-- **Binomial series multisection at `z = 1`**: for any real `γ > 0`, `s ≥ 1`, and `t < s`,
with `ω = exp (2 * π * I / s)`,
$$\sum_{k=0}^\infty \binom{\gamma}{t + k s}
  = \frac{1}{s} \sum_{j=0}^{s-1} \omega^{-j t} (1 + \omega^j)^\gamma.$$ -/
theorem hasSum_ringChoose_add_mul_of_pos {γ : ℝ} (hγ : 0 < γ) {s t : ℕ} (hs : 1 ≤ s)
    (ht : t < s) :
    HasSum (fun k : ℕ ↦ ((Ring.choose γ (t + k * s) : ℝ) : ℂ))
      ((s : ℂ)⁻¹ * ∑ j ∈ Finset.range s,
        (Complex.exp (2 * Real.pi * Complex.I / (s : ℂ))) ^ (-((j : ℤ) * (t : ℤ))) *
          (1 + (Complex.exp (2 * Real.pi * Complex.I / (s : ℂ))) ^ j) ^ (γ : ℂ)) := by
  simpa using hasSum_ringChoose_mul_pow_add_mul_of_pos hγ (z := (1 : ℂ)) (by simp) hs ht

/-- **Alternating binomial series multisection at `z = -1`**: for `γ > 0`, `s ≥ 1`, and `t < s`,
$$\sum_{k=0}^\infty (-1)^{t + k s} \binom{\gamma}{t + k s}
  = \frac{1}{s} \sum_{j=0}^{s-1} \omega^{-j t} (1 - \omega^j)^\gamma.$$ -/
theorem hasSum_neg_one_pow_mul_ringChoose_add_mul_of_pos {γ : ℝ} (hγ : 0 < γ) {s t : ℕ}
    (hs : 1 ≤ s) (ht : t < s) :
    HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ (t + k * s) * ((Ring.choose γ (t + k * s) : ℝ) : ℂ))
      ((s : ℂ)⁻¹ * ∑ j ∈ Finset.range s,
        (Complex.exp (2 * Real.pi * Complex.I / (s : ℂ))) ^ (-((j : ℤ) * (t : ℤ))) *
          (1 - (Complex.exp (2 * Real.pi * Complex.I / (s : ℂ))) ^ j) ^ (γ : ℂ)) := by
  have h := hasSum_ringChoose_mul_pow_add_mul_of_pos hγ (z := (-1 : ℂ)) (by simp) hs ht
  simpa [mul_comm, sub_eq_add_neg, neg_one_mul] using h

end Complex

namespace Real

/-- **Real-valued binomial series multisection**: for `γ > 0`, `s ≥ 1`, and `t < s`, with
`ω = exp (2 * π * I / s)`,
$$\sum_{k=0}^\infty \binom{\gamma}{t + k s}
  = \mathrm{Re}\!\left(\frac{1}{s} \sum_{j=0}^{s-1} \omega^{-j t} (1 + \omega^j)^\gamma\right).$$ -/
theorem hasSum_ringChoose_add_mul_of_pos {γ : ℝ} (hγ : 0 < γ) {s t : ℕ} (hs : 1 ≤ s)
    (ht : t < s) :
    HasSum (fun k : ℕ ↦ Ring.choose γ (t + k * s))
      ((s : ℂ)⁻¹ * ∑ j ∈ Finset.range s,
        (Complex.exp (2 * Real.pi * Complex.I / (s : ℂ))) ^ (-((j : ℤ) * (t : ℤ))) *
          (1 + (Complex.exp (2 * Real.pi * Complex.I / (s : ℂ))) ^ j) ^ (γ : ℂ)).re := by
  simpa using Complex.reCLM.hasSum (Complex.hasSum_ringChoose_add_mul_of_pos hγ hs ht)

end Real

namespace Complex

/-- **Classical integer-exponent binomial multisection** (Benjamin–Chen–Kindred): for any
`m s t : ℕ` with `1 ≤ s` and `t < s`,
$$\sum_{k=0}^m \binom{m}{t + k s}
  = \frac{1}{s} \sum_{j=0}^{s-1} \omega^{-j t} (1 + \omega^j)^m.$$ -/
theorem sum_natChoose_add_mul_eq (m : ℕ) {s t : ℕ} (hs : 1 ≤ s) (ht : t < s) :
    ∑ k ∈ Finset.range (m + 1), (Nat.choose m (t + k * s) : ℂ) =
      (s : ℂ)⁻¹ * ∑ j ∈ Finset.range s,
        (Complex.exp (2 * Real.pi * Complex.I / (s : ℂ))) ^ (-((j : ℤ) * (t : ℤ))) *
          (1 + (Complex.exp (2 * Real.pi * Complex.I / (s : ℂ))) ^ j) ^ m := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (s : ℂ))
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [pow_zero, mul_one]
    have hsum : ∑ j ∈ Finset.range s, ω ^ (-((j : ℤ) * (t : ℤ))) =
        if (s : ℤ) ∣ (-(t : ℤ)) then (s : ℂ) else 0 := by
      convert sum_exp_two_pi_I_div_mul_int hs (-(t : ℤ)) using 2 with j
      rw [mul_neg]
    rw [hsum]
    have hs_ne : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · simp [hs_ne]
    · have hndvd : ¬ (s : ℤ) ∣ (-(t : ℤ)) := by
        intro ⟨q, hq⟩
        have h1 : (t : ℤ) = (s : ℤ) * (-q) := by linarith
        have hpos1 : (0 : ℤ) < (t : ℤ) := Int.natCast_pos.mpr ht_pos
        have hspos : (0 : ℤ) < (s : ℤ) := Int.natCast_pos.mpr hs
        have hqpos : 0 < -q := by
          rw [h1] at hpos1
          exact pos_of_mul_pos_right hpos1 hspos.le
        have hge : (s : ℤ) ≤ (t : ℤ) := by
          rw [h1]
          exact le_mul_of_one_le_right hspos.le (by omega)
        have hlt1 : (t : ℤ) < (s : ℤ) := Int.ofNat_lt.mpr ht
        linarith
      simp [hndvd, Nat.choose_eq_zero_of_lt ht_pos]
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hhs := hasSum_ringChoose_add_mul_of_pos hm_pos hs ht
    have hfin : (∑ k ∈ Finset.range (m + 1), (Nat.choose m (t + k * s) : ℂ)) =
        ∑' k : ℕ, ((Ring.choose (m : ℝ) (t + k * s) : ℝ) : ℂ) := by
      have hterm : ∀ k : ℕ,
          ((Ring.choose (m : ℝ) (t + k * s) : ℝ) : ℂ) = (Nat.choose m (t + k * s) : ℂ) := by
        intro k
        rw [Ring.choose_natCast]
        norm_cast
      simp_rw [hterm]
      rw [tsum_eq_sum]
      intro k hk
      rw [Finset.mem_range, not_lt] at hk
      have hgt : m < t + k * s := by
        have hk1 : m + 1 ≤ k * s := le_trans hk (Nat.le_mul_of_pos_right k hs)
        omega
      simp [Nat.choose_eq_zero_of_lt hgt]
    have hpow : ∀ j ∈ Finset.range s, (1 + ω ^ j) ^ ((m : ℝ) : ℂ) = (1 + ω ^ j) ^ m := by
      intro j _
      rw [show ((m : ℝ) : ℂ) = (m : ℂ) by norm_cast, Complex.cpow_natCast]
    rw [hfin, hhs.tsum_eq]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hpow j hj]

end Complex

namespace Real

/-! ### Sharpness counterexamples -/

/-- **Sharpness counterexample (`γ = -1`)**: the subseries `k ↦ Ring.choose (-1 : ℝ) (t + k * s)`
is not summable for any `s ≥ 1` and `t : ℕ`, since `Ring.choose (-1) n = (-1)^n`. -/
theorem not_summable_ringChoose_neg_one_add_mul (s t : ℕ) :
    ¬ Summable fun k : ℕ ↦ Ring.choose (-1 : ℝ) (t + k * s) := by
  have hchoose : ∀ n : ℕ, Ring.choose (-1 : ℝ) n = (-1 : ℝ) ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep := Ring.choose_succ_succ (-1 : ℝ) n
      have h0 : Ring.choose (0 : ℝ) (n + 1) = 0 := Ring.choose_zero_succ ℝ n
      rw [neg_add_cancel] at hstep
      rw [h0] at hstep
      have heq : Ring.choose (-1 : ℝ) (n + 1) = -Ring.choose (-1 : ℝ) n := by linarith
      rw [heq, ih, pow_succ]
      ring
  intro hsum
  have htend := hsum.tendsto_atTop_zero
  have habs : Tendsto (fun k : ℕ ↦ |Ring.choose (-1 : ℝ) (t + k * s)|) atTop (𝓝 0) := by
    simpa using htend.abs
  have hconst : (fun k : ℕ ↦ |Ring.choose (-1 : ℝ) (t + k * s)|) = fun _ ↦ (1 : ℝ) := by
    funext k
    rw [hchoose, abs_pow, abs_neg, abs_one, one_pow]
  rw [hconst] at habs
  exact one_ne_zero (tendsto_const_nhds_iff.mp habs)

/-- **Sharpness counterexample (`t ≥ s`)**: at `γ = 1 / 2`, `s = 2`, and `t = 2`, the series
`∑' k, Ring.choose (1 / 2) (2 + 2 * k)` omits the `k = 0` term `1` and therefore does not equal
the multisection right-hand side `Re ((1 / 2) ∑_{j=0}^1 ω^{-2j} (1 + ω^j)^{1/2})`. -/
theorem tsum_ringChoose_half_two_add_two_ne :
    (∑' k : ℕ, Ring.choose (1 / 2 : ℝ) (2 + k * 2)) ≠
      ((2 : ℂ)⁻¹ * ∑ j ∈ Finset.range 2,
        (Complex.exp (2 * Real.pi * Complex.I / (2 : ℂ))) ^ (-((j : ℤ) * (2 : ℤ))) *
          (1 + (Complex.exp (2 * Real.pi * Complex.I / (2 : ℂ))) ^ j) ^
            ((1 / 2 : ℝ) : ℂ)).re := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 : ℂ))
  have hω : IsPrimitiveRoot ω 2 := Complex.isPrimitiveRoot_exp 2 (by norm_num)
  have hω_sq : ω ^ (2 : ℤ) = 1 := by simpa using hω.pow_eq_one
  have hrhs_eq :
      ((2 : ℂ)⁻¹ * ∑ j ∈ Finset.range 2,
        ω ^ (-((j : ℤ) * (2 : ℤ))) * (1 + ω ^ j) ^ ((1 / 2 : ℝ) : ℂ)).re =
      ((2 : ℂ)⁻¹ * ∑ j ∈ Finset.range 2,
        ω ^ (-((j : ℤ) * (0 : ℤ))) * (1 + ω ^ j) ^ ((1 / 2 : ℝ) : ℂ)).re := by
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpow2 : ω ^ (-((j : ℤ) * (2 : ℤ))) = 1 := by
      rw [show -((j : ℤ) * (2 : ℤ)) = (2 : ℤ) * (-j : ℤ) by ring, zpow_mul, hω_sq, one_zpow]
    have hpow0 : ω ^ (-((j : ℤ) * (0 : ℤ))) = 1 := by simp
    rw [hpow2, hpow0]
  have h0 := (hasSum_ringChoose_add_mul_of_pos (γ := (1 / 2 : ℝ)) (by norm_num)
    (s := 2) (t := 0) (by norm_num) (by norm_num)).tsum_eq
  have hsum0 : Summable fun k : ℕ ↦ Ring.choose (1 / 2 : ℝ) (0 + k * 2) :=
    (hasSum_ringChoose_add_mul_of_pos (γ := (1 / 2 : ℝ)) (by norm_num)
      (s := 2) (t := 0) (by norm_num) (by norm_num)).summable
  have hsplit := hsum0.tsum_eq_zero_add
  have hzero : Ring.choose (1 / 2 : ℝ) (0 + 0 * 2) = 1 := by simp
  have hshift : (fun k : ℕ ↦ Ring.choose (1 / 2 : ℝ) (0 + (k + 1) * 2)) =
      fun k : ℕ ↦ Ring.choose (1 / 2 : ℝ) (2 + k * 2) := by
    funext k; congr 1; ring
  rw [hzero, hshift] at hsplit
  have h0' :
      ∑' k : ℕ, Ring.choose (1 / 2 : ℝ) (0 + k * 2) =
        ((2 : ℂ)⁻¹ * ∑ j ∈ Finset.range 2,
          ω ^ (-((j : ℤ) * (0 : ℤ))) * (1 + ω ^ j) ^ ((1 / 2 : ℝ) : ℂ)).re := by
    simpa [ω] using h0
  change (∑' k : ℕ, Ring.choose (1 / 2 : ℝ) (2 + k * 2)) ≠
    ((2 : ℂ)⁻¹ * ∑ j ∈ Finset.range 2,
      ω ^ (-((j : ℤ) * (2 : ℤ))) * (1 + ω ^ j) ^ ((1 / 2 : ℝ) : ℂ)).re
  rw [hrhs_eq, ← h0', hsplit]
  linarith

end Real
