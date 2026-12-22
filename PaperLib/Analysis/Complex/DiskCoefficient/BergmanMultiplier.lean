/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskCoefficient.BergmanEmbedding
public import PaperLib.Analysis.Complex.DiskCoefficient.HardyMultiplier

import Mathlib.Analysis.Complex.Hadamard

/-!
# Bergman Space Coefficient Multiplier Inequality

This module establishes the $\ell^2 \to A^p(\mathbb{D})$ coefficient multiplier inequality for
$2 \le p < \infty$: the diagonal multiplier $k^{2/p - 1/2}$ maps $\ell^2$ boundedly into
`Complex.DiskBergmanSpace p`.
- At $p = 2$, this follows directly from monomial orthogonality in $A^2(\mathbb{D})$
  (`Complex.DiskBergmanSpace.norm_ofPoly_two_sq`).
- For $p \ge 4$, this follows by combining the contractive Hardy-to-Bergman polynomial embedding
  $H^{p/2}(\mathbb{D}) \hookrightarrow A^p(\mathbb{D})$
  (`Complex.DiskBergmanSpace.norm_sum_monomial_two_mul_le_hardy`) with the Hardy coefficient
  multiplier inequality (`Complex.DiskHardySpace.norm_sum_rpow_mul_monomial_le`); at $p = 4$
  this yields the sharp constant-$1$ endpoint estimate
  `Complex.DiskBergmanSpace.norm_sum_monomial_four_le`.
- For $2 < p < 4$, this follows with constant $1$ by Stein's complex interpolation between the
  $p = 2$ and $p = 4$ endpoint estimates via Hadamard's three-lines theorem
  (`Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁'`).

## Main declarations

* `Complex.DiskBergmanSpace.norm_sum_monomial_four_le`: sharp $A^4$ endpoint bound
  `‖∑ k ∈ Finset.Icc 1 n, c k • monomial 4 k‖ ≤ √(∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2)`.
* `Complex.DiskBergmanSpace.exists_pos_norm_sum_rpow_mul_monomial_le`: existence of a positive
  constant $C_p > 0$ depending only on $p \ge 2$ such that
  `‖∑ k ∈ Finset.Icc 1 n, (c k * (((k : ℝ) ^ (2 / p - 1 / 2) : ℝ) : ℂ)) • monomial p k‖ ≤
    C_p * √(∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2)`.
* `Complex.DiskBergmanSpace.bergmanCoeffMultiplierConst`: canonical choice of the multiplier
  constant $C_p > 0$ (`Complex.DiskBergmanSpace.bergmanCoeffMultiplierConst_pos`).
* `Complex.DiskBergmanSpace.norm_sum_rpow_mul_monomial_le`: explicit bound using
  `Complex.DiskBergmanSpace.bergmanCoeffMultiplierConst`.
* `Complex.DiskBergmanSpace.norm_mkOfDifferentiableOn_sum_rpow_mul_pow_le`: pointwise polynomial
  `mkOfDifferentiableOn` variant.
* `Complex.DiskBergmanSpace.norm_sum_rpow_mul_monomial_fin_le`: `Fin n → ℂ` indexed variant.

## References

* Mostafa Hassanlou, Hamid Vaezi, *Weighted composition operators on weak vector-valued weighted
  Bergman spaces and Hardy spaces*, arXiv:1211.6399 (2012) (source licensed under CC BY 3.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

namespace Complex.DiskBergmanSpace

private lemma sum_smul_monomial_apply_of_mem (p : ℝ) (s : Finset ℕ) (a : ℕ → ℂ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (∑ k ∈ s, a k • monomial p k) z = ∑ k ∈ s, a k * z ^ k := by
  rw [sum_monomial_eq_ofPoly, ofPoly_apply_of_mem p _ hz, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

/-- **Sharp $A^4$ coefficient multiplier bound**: for every `n : ℕ` and `c : ℕ → ℂ`,
`‖∑ k ∈ Finset.Icc 1 n, c k • monomial 4 k‖ ≤ √(∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2)`. -/
theorem norm_sum_monomial_four_le (n : ℕ) (c : ℕ → ℂ) :
    let _ : Fact (1 ≤ (4 : ℝ)) := ⟨by norm_num⟩
    ‖∑ k ∈ Finset.Icc 1 n, c k • monomial 4 k‖ ≤ √(∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2) := by
  intro _
  let Q : DiskHardySpace 2 := ∑ k ∈ Finset.Icc 1 n, c k • DiskHardySpace.monomial 2 k
  have hcoeff : ∀ m : ℕ,
      ‖DiskHardySpace.taylorCoeffCLM 2 m Q‖ ^ 2 =
        if m ∈ Finset.Icc 1 n then ‖c m‖ ^ 2 else 0 := fun m ↦ by
    dsimp only [Q]
    rw [map_sum]
    have hterm : ∀ k ∈ Finset.Icc 1 n,
        DiskHardySpace.taylorCoeffCLM 2 m (c k • DiskHardySpace.monomial 2 k) =
          if m = k then c k else 0 := fun k _ ↦ by
      rw [map_smul, DiskHardySpace.taylorCoeffCLM_monomial, smul_eq_mul]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm]
    by_cases hm : m ∈ Finset.Icc 1 n
    · simp [Finset.sum_ite_eq, hm]
    · have hzero : ∑ k ∈ Finset.Icc 1 n, (if m = k then c k else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hmk : m ≠ k := fun h ↦ hm (h ▸ hk)
        simp [hmk]
      simp [hm, hzero]
  have hhasSum := DiskHardySpace.parseval_diskHardySpace_two Q
  simp_rw [hcoeff] at hhasSum
  have hfin : HasSum (fun m : ℕ ↦ if m ∈ Finset.Icc 1 n then ‖c m‖ ^ 2 else 0)
      (∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2) := by
    rw [← Finset.sum_congr rfl fun k hk ↦ ite_eq_left hk]
    exact hasSum_sum_of_ne_finset_zero fun _ hm ↦ ite_eq_right hm
  have hsq : ‖Q‖ ^ 2 = ∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2 := hhasSum.unique hfin
  have hnorm_Q : ‖Q‖ = √(∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg Q), hsq]
  exact (norm_sum_monomial_four_le_hardy_two (Finset.Icc 1 n) c).trans_eq hnorm_Q

private lemma norm_sum_rpow_mul_monomial_two_le (n : ℕ) (c : ℕ → ℂ) :
    let _ : Fact (1 ≤ (2 : ℝ)) := DiskHardySpace.instFactOneLeTwoReal
    ‖∑ k ∈ Finset.Icc 1 n,
        (c k * (((k : ℝ) ^ (2 / (2 : ℝ) - 1 / 2) : ℝ) : ℂ)) • monomial 2 k‖ ≤
      √(∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2) := by
  let _ : Fact (1 ≤ (2 : ℝ)) := DiskHardySpace.instFactOneLeTwoReal
  classical
  let Q : Polynomial ℂ := ∑ k ∈ Finset.Icc 1 n,
    Polynomial.C (c k * (((k : ℝ) ^ (2 / (2 : ℝ) - 1 / 2) : ℝ) : ℂ)) * Polynomial.X ^ k
  have hQ_coeff : ∀ m : ℕ, Q.coeff m =
      if m ∈ Finset.Icc 1 n then c m * (((m : ℝ) ^ (2 / (2 : ℝ) - 1 / 2) : ℝ) : ℂ) else 0 := by
    intro m
    dsimp only [Q]
    rw [Polynomial.finsetSum_coeff]
    have hterm : ∀ k ∈ Finset.Icc 1 n,
        (Polynomial.C (c k * (((k : ℝ) ^ (2 / (2 : ℝ) - 1 / 2) : ℝ) : ℂ)) *
          Polynomial.X ^ k).coeff m =
          if m = k then c k * (((k : ℝ) ^ (2 / (2 : ℝ) - 1 / 2) : ℝ) : ℂ) else 0 := by
      intro k _
      rw [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  have hQ_supp : Q.support ⊆ Finset.Icc 1 n := fun m hm ↦ by
    by_contra hm_not
    exact Polynomial.mem_support_iff.mp hm (by simp [hQ_coeff m, hm_not])
  have hterm_le : ∀ m ∈ Q.support, ‖Q.coeff m‖ ^ 2 / (m + 1 : ℝ) ≤ ‖c m‖ ^ 2 := by
    intro m hm
    have hm_icc : m ∈ Finset.Icc 1 n := hQ_supp hm
    rw [hQ_coeff m, ite_eq_left hm_icc, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _), mul_pow,
      show (2 / (2 : ℝ) - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.rpow_natCast (_ ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_mul (Nat.cast_nonneg m), Nat.cast_ofNat, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
      Real.rpow_one]
    have hm1 : (m : ℝ) / (m + 1 : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by linarith) (by positivity)
    calc ‖c m‖ ^ 2 * (m : ℝ) / (m + 1 : ℝ)
        = ‖c m‖ ^ 2 * ((m : ℝ) / (m + 1 : ℝ)) := by ring
      _ ≤ ‖c m‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hm1 (sq_nonneg _)
      _ = ‖c m‖ ^ 2 := mul_one _
  have hsq : ‖ofPoly 2 Q‖ ^ 2 ≤ ∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2 := by
    rw [← Real.rpow_two (‖ofPoly 2 Q‖), norm_ofPoly_two_sq Q]
    calc ∑ m ∈ Q.support, ‖Q.coeff m‖ ^ 2 / (m + 1 : ℝ)
        ≤ ∑ m ∈ Q.support, ‖c m‖ ^ 2 := Finset.sum_le_sum hterm_le
      _ ≤ ∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hQ_supp fun _ _ _ ↦ sq_nonneg _
  rw [sum_monomial_eq_ofPoly]
  change ‖ofPoly 2 Q‖ ≤ √(∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2)
  rw [← Real.sqrt_sq (norm_nonneg (ofPoly 2 Q))]
  exact Real.sqrt_le_sqrt hsq

private lemma exists_pos_norm_sum_rpow_mul_monomial_le_of_four_le {p : ℝ} (hp : 4 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (c : ℕ → ℂ),
      let _ : Fact (1 ≤ p) := ⟨by linarith⟩
      ‖∑ k ∈ Finset.Icc 1 n,
          (c k * (((k : ℝ) ^ (2 / p - 1 / 2) : ℝ) : ℂ)) • monomial p k‖ ≤
        C * √(∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2) := by
  set r : ℝ := p / 2
  have hr2 : 2 ≤ r := by dsimp only [r]; linarith
  have hr1 : 1 ≤ r := by linarith
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  refine ⟨DiskHardySpace.hardyCoeffMultiplierConst r,
    DiskHardySpace.hardyCoeffMultiplierConst_pos hr2, fun n c ↦ ?_⟩
  let _ : Fact (1 ≤ p) := ⟨hp1⟩
  let _ : Fact (1 ≤ r) := ⟨hr1⟩
  let _ : Fact (1 ≤ 2 * r) := ⟨by linarith⟩
  have hexp : 2 / p - 1 / 2 = 1 / r - 1 / 2 := by dsimp only [r]; ring
  have hp_eq : p = 2 * r := by dsimp only [r]; ring
  let a : ℕ → ℂ := fun k ↦ c k * (((k : ℝ) ^ (1 / r - 1 / 2) : ℝ) : ℂ)
  let f : DiskBergmanSpace p := ∑ k ∈ Finset.Icc 1 n,
    (c k * (((k : ℝ) ^ (2 / p - 1 / 2) : ℝ) : ℂ)) • monomial p k
  let g : DiskBergmanSpace (2 * r) := ∑ k ∈ Finset.Icc 1 n, a k • monomial (2 * r) k
  have hnorm_eq : ‖f‖ = ‖g‖ := by
    have hpow : ‖f‖ ^ p = ‖g‖ ^ p := by
      rw [norm_rpow_eq_integral f]
      conv_rhs => rw [hp_eq, norm_rpow_eq_integral g]
      refine integral_congr_ae ?_
      filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
      dsimp only [f, g, a]
      rw [sum_smul_monomial_apply_of_mem _ _ _ hz, sum_smul_monomial_apply_of_mem _ _ _ hz,
        hexp, hp_eq]
    exact Real.rpow_left_injOn hp0.ne' (norm_nonneg f) (norm_nonneg g) hpow
  have h1 : ‖g‖ ≤ ‖∑ k ∈ Finset.Icc 1 n, a k • DiskHardySpace.monomial r k‖ :=
    norm_sum_monomial_two_mul_le_hardy hr1 (Finset.Icc 1 n) a
  have h2 : ‖∑ k ∈ Finset.Icc 1 n, a k • DiskHardySpace.monomial r k‖ ≤
      DiskHardySpace.hardyCoeffMultiplierConst r * √(∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2) :=
    DiskHardySpace.norm_sum_rpow_mul_monomial_le hr2 n c
  exact hnorm_eq.trans_le (h1.trans h2)

private lemma rpow_mul_abs_log_le {t M₁ ε β q : ℝ} (ht : 0 < t) (hM₁ : 1 ≤ M₁)
    (htM : t ≤ M₁) (hε : 0 < ε) (hβ_lo : 0 ≤ β - ε) (hβ_hi : β + ε ≤ q) :
    t ^ β * |Real.log t| ≤ ε⁻¹ * M₁ ^ q := by
  have hpos_log : t ^ β * Real.log t ≤ ε⁻¹ * M₁ ^ q := by
    have h1 : ε * (t ^ β * Real.log t) ≤ M₁ ^ q := by
      calc ε * (t ^ β * Real.log t)
          = t ^ β * (ε * Real.log t) := by ring
        _ = t ^ β * Real.log (t ^ ε) := by rw [Real.log_rpow ht ε]
        _ ≤ t ^ β * (t ^ ε - 1) :=
            mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht ε))
              (Real.rpow_nonneg ht.le β)
        _ ≤ t ^ β * t ^ ε :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg ht.le β)
        _ = t ^ (β + ε) := (Real.rpow_add ht β ε).symm
        _ ≤ M₁ ^ (β + ε) :=
            Real.rpow_le_rpow ht.le htM (by linarith [hβ_lo, hε])
        _ ≤ M₁ ^ q := Real.rpow_le_rpow_of_exponent_le hM₁ hβ_hi
    calc t ^ β * Real.log t
        = ε⁻¹ * (ε * (t ^ β * Real.log t)) := by rw [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
      _ ≤ ε⁻¹ * M₁ ^ q := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hε.le)
  have hneg_log : -(t ^ β * Real.log t) ≤ ε⁻¹ * M₁ ^ q := by
    have h1 : ε * (-(t ^ β * Real.log t)) ≤ M₁ ^ q := by
      calc ε * (-(t ^ β * Real.log t))
          = t ^ β * ((-ε) * Real.log t) := by ring
        _ = t ^ β * Real.log (t ^ (-ε)) := by rw [Real.log_rpow ht (-ε)]
        _ ≤ t ^ β * (t ^ (-ε) - 1) :=
            mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht (-ε)))
              (Real.rpow_nonneg ht.le β)
        _ ≤ t ^ β * t ^ (-ε) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg ht.le β)
        _ = t ^ (β - ε) := by rw [← Real.rpow_add ht, sub_eq_add_neg]
        _ ≤ M₁ ^ (β - ε) := Real.rpow_le_rpow ht.le htM hβ_lo
        _ ≤ M₁ ^ q := Real.rpow_le_rpow_of_exponent_le hM₁ (by linarith [hβ_hi, hε])
    calc -(t ^ β * Real.log t)
        = ε⁻¹ * (ε * (-(t ^ β * Real.log t))) := by
          rw [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
      _ ≤ ε⁻¹ * M₁ ^ q := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hε.le)
  rw [← abs_of_nonneg (Real.rpow_nonneg ht.le β), ← abs_mul]
  exact abs_le.mpr ⟨by linarith, hpos_log⟩

private def steinDual (p : ℝ) [Fact (1 ≤ p)] (P : DiskBergmanSpace p) (z : ℂ) : ℂ :=
  if P z = 0 then 0 else star (P z) * (((‖P z‖ ^ (p - 2) * ‖P‖ ^ (-(p - 1)) : ℝ) : ℂ))

private lemma steinDual_apply_of_notMem {p : ℝ} [Fact (1 ≤ p)] {P : DiskBergmanSpace p}
    {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) : steinDual p P z = 0 := by
  simp [steinDual, P.apply_of_notMem hz]

private lemma measurable_steinDual {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ p)]
    {P : DiskBergmanSpace p} (hP_meas : Measurable (P : ℂ → ℂ)) :
    Measurable (steinDual p P) := by
  refine Measurable.ite (hP_meas (measurableSet_singleton 0)) measurable_const ?_
  refine (continuous_star.measurable.comp hP_meas).mul ?_
  exact Complex.measurable_ofReal.comp
    (((continuous_norm.rpow_const (fun _ ↦ Or.inr (by linarith))).measurable.comp hP_meas).mul
      measurable_const)

private lemma norm_steinDual {p : ℝ} (hp : 1 < p) [Fact (1 ≤ p)] (P : DiskBergmanSpace p)
    (z : ℂ) : ‖steinDual p P z‖ = ‖P z‖ ^ (p - 1) * ‖P‖ ^ (-(p - 1)) := by
  dsimp only [steinDual]
  split_ifs with hPz
  · rw [norm_zero, hPz, norm_zero, Real.zero_rpow (by linarith), zero_mul]
  · have hPz_pos : 0 < ‖P z‖ := norm_pos_iff.mpr hPz
    rw [norm_mul, norm_star, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hPz_pos.le _)
        (Real.rpow_nonneg (norm_nonneg P) _)),
      ← mul_assoc]
    congr 1
    calc ‖P z‖ * ‖P z‖ ^ (p - 2)
        = ‖P z‖ ^ (1 : ℝ) * ‖P z‖ ^ (p - 2) := by rw [Real.rpow_one]
      _ = ‖P z‖ ^ (1 + (p - 2)) := (Real.rpow_add hPz_pos 1 (p - 2)).symm
      _ = ‖P z‖ ^ (p - 1) := by ring_nf

private lemma integral_norm_steinDual_rpow {p p' : ℝ} (hp : 1 < p) [Fact (1 ≤ p)]
    (hp_sub_conj : (p - 1) * p' = p) {P : DiskBergmanSpace p} (hP : P ≠ 0) :
    ∫ z, ‖steinDual p P z‖ ^ p' ∂diskAreaMeasure = 1 := by
  have hP_pos : 0 < ‖P‖ := norm_pos_iff.mpr hP
  have hrpow : ∀ z : ℂ, ‖steinDual p P z‖ ^ p' = ‖P z‖ ^ p * ‖P‖ ^ (-p) := fun z ↦ by
    rw [norm_steinDual hp P z,
      Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hP_pos.le _),
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hP_pos.le, hp_sub_conj, neg_mul,
      hp_sub_conj]
  simp_rw [hrpow]
  rw [integral_mul_const, ← norm_rpow_eq_integral P, ← Real.rpow_add hP_pos, add_neg_cancel,
    Real.rpow_zero]

private lemma integral_mul_steinDual {p : ℝ} (hp : 0 < p) [Fact (1 ≤ p)]
    {P : DiskBergmanSpace p} (hP : P ≠ 0) :
    ∫ z, P z * steinDual p P z ∂diskAreaMeasure = (‖P‖ : ℂ) := by
  have hP_pos : 0 < ‖P‖ := norm_pos_iff.mpr hP
  have hmul : ∀ z : ℂ,
      P z * steinDual p P z = ((‖P z‖ ^ p * ‖P‖ ^ (-(p - 1)) : ℝ) : ℂ) := fun z ↦ by
    dsimp only [steinDual]
    split_ifs with hPz
    · simp [hPz, Real.zero_rpow hp.ne']
    · have hPz_pos : 0 < ‖P z‖ := norm_pos_iff.mpr hPz
      rw [← mul_assoc, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
        ← Complex.ofReal_mul]
      congr 1
      calc ‖P z‖ ^ 2 * (‖P z‖ ^ (p - 2) * ‖P‖ ^ (-(p - 1)))
          = (‖P z‖ ^ (2 : ℝ) * ‖P z‖ ^ (p - 2)) * ‖P‖ ^ (-(p - 1)) := by
            rw [Real.rpow_two]; ring
        _ = ‖P z‖ ^ (2 + (p - 2)) * ‖P‖ ^ (-(p - 1)) := by
            rw [← Real.rpow_add hPz_pos]
        _ = ‖P z‖ ^ p * ‖P‖ ^ (-(p - 1)) := by ring_nf
  simp_rw [hmul]
  change ∫ z, Complex.ofRealCLM (‖P z‖ ^ p * ‖P‖ ^ (-(p - 1))) ∂diskAreaMeasure = (‖P‖ : ℂ)
  rw [Complex.ofRealCLM.integral_comp_comm
    (P.integrable_norm_rpow.mul_const (‖P‖ ^ (-(p - 1))))]
  change (((∫ z, ‖P z‖ ^ p * ‖P‖ ^ (-(p - 1)) ∂diskAreaMeasure : ℝ) : ℂ)) = (‖P‖ : ℂ)
  rw [integral_mul_const, ← norm_rpow_eq_integral P, ← Real.rpow_add hP_pos,
    show p + -(p - 1) = 1 by ring, Real.rpow_one]

private def steinT (n : ℕ) (c : ℕ → ℂ) (s z : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 n, c k * ((k : ℂ) ^ ((1 - s) / 2)) * z ^ k

private def steinTDeriv (n : ℕ) (c : ℕ → ℂ) (s z : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 n,
    c k * ((k : ℂ) ^ ((1 - s) / 2) * Complex.log (k : ℂ) * (-1 / 2)) * z ^ k

private def steinAlpha (s : ℂ) : ℂ := (2 + s) / 4

private def steinPsi (p' : ℝ) (ψ : ℂ → ℂ) (s z : ℂ) : ℂ :=
  if ψ z = 0 then 0 else ((‖ψ z‖ : ℂ) ^ ((p' : ℂ) * steinAlpha s - 1)) * ψ z

private def steinPsiDeriv (p' : ℝ) (ψ : ℂ → ℂ) (s z : ℂ) : ℂ :=
  if ψ z = 0 then 0 else
    ((‖ψ z‖ : ℂ) ^ ((p' : ℂ) * steinAlpha s - 1)) * Complex.log (‖ψ z‖ : ℂ) *
      ((p' : ℂ) / 4) * ψ z

private lemma norm_natCast_cpow_one_sub_div_two {k : ℕ} (hk : 1 ≤ k) (s : ℂ) :
    ‖(k : ℂ) ^ ((1 - s) / 2)‖ = (k : ℝ) ^ ((1 - s.re) / 2) := by
  change ‖((k : ℝ) : ℂ) ^ ((1 - s) / 2)‖ = _
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hk)]
  congr 1; simp

private lemma norm_steinT_le {n : ℕ} {c : ℕ → ℂ} {s : ℂ}
    (hs : 0 ≤ s.re) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖steinT n c s z‖ ≤ ∑ k ∈ Finset.Icc 1 n, ‖c k‖ * (k : ℝ) ^ (1 / 2 : ℝ) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  have hk_le : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_le
  have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
  rw [norm_mul, norm_mul, norm_natCast_cpow_one_sub_div_two hk_le s, norm_pow]
  calc ‖c k‖ * (k : ℝ) ^ ((1 - s.re) / 2) * ‖z‖ ^ k
      ≤ ‖c k‖ * (k : ℝ) ^ (1 / 2 : ℝ) * 1 := by
        refine mul_le_mul
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)) (norm_nonneg _))
          (pow_le_one₀ (norm_nonneg z) hz1) (pow_nonneg (norm_nonneg z) k)
          (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg k) _))
    _ = ‖c k‖ * (k : ℝ) ^ (1 / 2 : ℝ) := mul_one _

private lemma norm_steinTDeriv_le {n : ℕ} {c : ℕ → ℂ} {s : ℂ}
    (hs : 0 ≤ s.re) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖steinTDeriv n c s z‖ ≤
      ∑ k ∈ Finset.Icc 1 n, ‖c k‖ * (k : ℝ) ^ (1 / 2 : ℝ) * |Real.log k| * (1 / 2) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  have hk_le : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_le
  have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
  have hcpow := norm_natCast_cpow_one_sub_div_two hk_le s
  have hlog : ‖Complex.log (k : ℂ)‖ = |Real.log k| := by
    rw [← Complex.natCast_log, Complex.norm_real, Real.norm_eq_abs]
  have hhalf : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [show (-1 / 2 : ℂ) = (((-1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonpos (by norm_num)]
    norm_num
  rw [norm_mul, norm_mul, norm_mul, norm_mul, hcpow, hlog, hhalf, norm_pow]
  calc ‖c k‖ * ((k : ℝ) ^ ((1 - s.re) / 2) * |Real.log k| * (1 / 2)) * ‖z‖ ^ k
      ≤ ‖c k‖ * ((k : ℝ) ^ (1 / 2 : ℝ) * |Real.log k| * (1 / 2)) * 1 := by
        refine mul_le_mul
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)) (abs_nonneg _))
              (by norm_num))
            (norm_nonneg _))
          (pow_le_one₀ (norm_nonneg z) hz1) (pow_nonneg (norm_nonneg z) k)
          (by positivity)
    _ = ‖c k‖ * (k : ℝ) ^ (1 / 2 : ℝ) * |Real.log k| * (1 / 2) := by ring

private lemma hasDerivAt_steinT (n : ℕ) (c : ℕ → ℂ) (z s : ℂ) :
    HasDerivAt (fun w ↦ steinT n c w z) (steinTDeriv n c s z) s := by
  refine HasDerivAt.fun_sum fun k hk ↦ ?_
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
  have hexp : HasDerivAt (fun w : ℂ ↦ (1 - w) / 2) (-1 / 2) s := by
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) s := (hasDerivAt_id s).const_sub 1
    simpa [neg_div] using h1.div_const 2
  have hcpow : HasDerivAt (fun w : ℂ ↦ (k : ℂ) ^ ((1 - w) / 2))
      ((k : ℂ) ^ ((1 - s) / 2) * Complex.log (k : ℂ) * (-1 / 2)) s :=
    hexp.const_cpow (Or.inl hk_ne)
  simpa [mul_assoc] using (hcpow.const_mul (c k)).mul_const (z ^ k)

private lemma steinPsi_eq_exp_mul {p' : ℝ} {ψ : ℂ → ℂ} {s z : ℂ} (hψz : ψ z ≠ 0) :
    ((‖ψ z‖ : ℂ) ^ ((p' : ℂ) * steinAlpha s - 1)) =
      Complex.exp (((Real.log ‖ψ z‖ : ℝ) : ℂ) * ((p' : ℂ) * steinAlpha s - 1)) := by
  have ht_pos : 0 < ‖ψ z‖ := norm_pos_iff.mpr hψz
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht_pos.ne'),
    ← Complex.ofReal_log ht_pos.le]

private lemma measurable_steinPsi (p' : ℝ) {ψ : ℂ → ℂ} (hψ_meas : Measurable ψ) (s : ℂ) :
    Measurable (steinPsi p' ψ s) := by
  have heq : steinPsi p' ψ s = fun z ↦
      if ψ z = 0 then 0
      else Complex.exp (((Real.log ‖ψ z‖ : ℝ) : ℂ) * ((p' : ℂ) * steinAlpha s - 1)) * ψ z := by
    funext z
    dsimp only [steinPsi]
    split_ifs with hψz
    · rfl
    · rw [steinPsi_eq_exp_mul hψz]
  rw [heq]
  refine Measurable.ite (hψ_meas (measurableSet_singleton 0)) measurable_const ?_
  exact ((Complex.measurable_ofReal.comp
    (Real.measurable_log.comp hψ_meas.norm)).mul_const _).cexp.mul hψ_meas

private lemma measurable_steinPsiDeriv (p' : ℝ) {ψ : ℂ → ℂ} (hψ_meas : Measurable ψ) (s : ℂ) :
    Measurable (steinPsiDeriv p' ψ s) := by
  have heq : steinPsiDeriv p' ψ s = fun z ↦
      if ψ z = 0 then 0
      else Complex.exp (((Real.log ‖ψ z‖ : ℝ) : ℂ) * ((p' : ℂ) * steinAlpha s - 1)) *
        ((Real.log ‖ψ z‖ : ℝ) : ℂ) * ((p' : ℂ) / 4) * ψ z := by
    funext z
    dsimp only [steinPsiDeriv]
    split_ifs with hψz
    · rfl
    · have ht_pos : 0 < ‖ψ z‖ := norm_pos_iff.mpr hψz
      rw [steinPsi_eq_exp_mul hψz, ← Complex.ofReal_log ht_pos.le]
  rw [heq]
  refine Measurable.ite (hψ_meas (measurableSet_singleton 0)) measurable_const ?_
  have hlog_meas : Measurable (fun z ↦ ((Real.log ‖ψ z‖ : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp (Real.measurable_log.comp hψ_meas.norm)
  exact ((((hlog_meas.mul_const _).cexp.mul hlog_meas).mul_const _).mul hψ_meas)

private lemma norm_steinPsi {p' : ℝ} (hp' : 0 < p') (ψ : ℂ → ℂ) {s : ℂ} (hs : 0 ≤ s.re)
    (z : ℂ) : ‖steinPsi p' ψ s z‖ = ‖ψ z‖ ^ (p' * (2 + s.re) / 4) := by
  have hexp_pos : 0 < p' * (2 + s.re) / 4 := by positivity
  dsimp only [steinPsi]
  split_ifs with hψz
  · rw [norm_zero, hψz, norm_zero, Real.zero_rpow hexp_pos.ne']
  · have ht_pos : 0 < ‖ψ z‖ := norm_pos_iff.mpr hψz
    have hre : ((p' : ℂ) * steinAlpha s - 1).re = p' * (2 + s.re) / 4 - 1 := by
      dsimp only [steinAlpha]
      simp
      ring
    calc ‖((‖ψ z‖ : ℂ) ^ ((p' : ℂ) * steinAlpha s - 1)) * ψ z‖
        = ‖ψ z‖ ^ (p' * (2 + s.re) / 4 - 1) * ‖ψ z‖ ^ (1 : ℝ) := by
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, hre, Real.rpow_one]
      _ = ‖ψ z‖ ^ (p' * (2 + s.re) / 4 - 1 + 1) := (Real.rpow_add ht_pos _ _).symm
      _ = ‖ψ z‖ ^ (p' * (2 + s.re) / 4) := by ring_nf

private lemma norm_steinPsi_le {p' M₁ : ℝ} (hp' : 0 < p') (hM₁ : 1 ≤ M₁) {ψ : ℂ → ℂ}
    (hψ_bd : ∀ z : ℂ, ‖ψ z‖ ≤ M₁) {s : ℂ}
    (hs : s ∈ HadamardThreeLines.verticalClosedStrip 0 1) (z : ℂ) :
    ‖steinPsi p' ψ s z‖ ≤ M₁ ^ (3 * p' / 4) := by
  rw [norm_steinPsi hp' ψ hs.1 z]
  have hre1 : s.re ≤ 1 := hs.2
  have hexp_nn : 0 ≤ p' * (2 + s.re) / 4 := by have := hs.1; positivity
  have hexp_le : p' * (2 + s.re) / 4 ≤ 3 * p' / 4 := by
    have : p' * (2 + s.re) ≤ p' * 3 := mul_le_mul_of_nonneg_left (by linarith) hp'.le
    linarith
  calc ‖ψ z‖ ^ (p' * (2 + s.re) / 4)
      ≤ M₁ ^ (p' * (2 + s.re) / 4) :=
        Real.rpow_le_rpow (norm_nonneg _) (hψ_bd z) hexp_nn
    _ ≤ M₁ ^ (3 * p' / 4) := Real.rpow_le_rpow_of_exponent_le hM₁ hexp_le

private lemma norm_steinPsiDeriv_le {p' M₁ : ℝ} (hp' : 0 < p') (hM₁ : 1 ≤ M₁) {ψ : ℂ → ℂ}
    (hψ_bd : ∀ z : ℂ, ‖ψ z‖ ≤ M₁) {s : ℂ}
    (hs : s ∈ HadamardThreeLines.verticalClosedStrip 0 1) (z : ℂ) :
    ‖steinPsiDeriv p' ψ s z‖ ≤ M₁ ^ p' := by
  dsimp only [steinPsiDeriv]
  split_ifs with hψz
  · rw [norm_zero]
    exact Real.rpow_nonneg (by linarith) _
  · have ht_pos : 0 < ‖ψ z‖ := norm_pos_iff.mpr hψz
    have hre : ((p' : ℂ) * steinAlpha s - 1).re = p' * (2 + s.re) / 4 - 1 := by
      dsimp only [steinAlpha]
      simp
      ring
    have hlog : ‖Complex.log (‖ψ z‖ : ℂ)‖ = |Real.log ‖ψ z‖| := by
      rw [← Complex.ofReal_log ht_pos.le, Complex.norm_real, Real.norm_eq_abs]
    have hconst : ‖(p' : ℂ) / 4‖ = p' / 4 := by
      rw [← Complex.ofReal_ofNat 4, ← Complex.ofReal_div, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have hlog_le := rpow_mul_abs_log_le ht_pos hM₁ (hψ_bd z)
      (ε := p' / 4) (β := p' * (2 + s.re) / 4) (q := p') (by positivity)
      (by
        have : 0 ≤ p' * (1 + s.re) := mul_nonneg hp'.le (by linarith [hs.1])
        linarith)
      (by
        have : p' * (3 + s.re) ≤ p' * 4 :=
          mul_le_mul_of_nonneg_left (by linarith [hs.2]) hp'.le
        linarith)
    calc ‖((‖ψ z‖ : ℂ) ^ ((p' : ℂ) * steinAlpha s - 1)) * Complex.log (‖ψ z‖ : ℂ) *
            ((p' : ℂ) / 4) * ψ z‖
        = ‖ψ z‖ ^ (p' * (2 + s.re) / 4 - 1) * ‖ψ z‖ ^ (1 : ℝ) *
            |Real.log ‖ψ z‖| * (p' / 4) := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, hre,
            hlog, hconst, Real.rpow_one]
          ring
      _ = ‖ψ z‖ ^ (p' * (2 + s.re) / 4) * |Real.log ‖ψ z‖| * (p' / 4) := by
          rw [← Real.rpow_add ht_pos, sub_add_cancel]
      _ ≤ ((p' / 4)⁻¹ * M₁ ^ p') * (p' / 4) :=
          mul_le_mul_of_nonneg_right hlog_le (by positivity)
      _ = M₁ ^ p' := by
          rw [mul_assoc, mul_comm (M₁ ^ p'), ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

private lemma stein_diffContOnCl_and_bddAbove (n : ℕ) (c : ℕ → ℂ) {p' M₁ : ℝ}
    (hp' : 0 < p') (hM₁ : 1 ≤ M₁) {ψ : ℂ → ℂ} (hψ_meas : Measurable ψ)
    (hψ_notMem : ∀ {z : ℂ}, z ∉ Metric.ball (0 : ℂ) 1 → ψ z = 0)
    (hψ_bd : ∀ z : ℂ, ‖ψ z‖ ≤ M₁) :
    let Φ : ℂ → ℂ := fun s ↦ ∫ z, steinT n c s z * steinPsi p' ψ s z ∂diskAreaMeasure
    DiffContOnCl ℂ Φ (HadamardThreeLines.verticalStrip 0 1) ∧
      BddAbove ((norm ∘ Φ) '' HadamardThreeLines.verticalClosedStrip 0 1) := by
  intro Φ
  let F : ℂ → ℂ → ℂ := fun s z ↦ steinT n c s z * steinPsi p' ψ s z
  let F' : ℂ → ℂ → ℂ := fun s z ↦
    steinTDeriv n c s z * steinPsi p' ψ s z + steinT n c s z * steinPsiDeriv p' ψ s z
  have hT_meas : ∀ s : ℂ, Measurable (steinT n c s) := fun s ↦ by
    refine Continuous.measurable ?_; unfold steinT; fun_prop
  have hT'_meas : ∀ s : ℂ, Measurable (steinTDeriv n c s) := fun s ↦ by
    refine Continuous.measurable ?_; unfold steinTDeriv; fun_prop
  have hF_meas : ∀ s : ℂ, AEStronglyMeasurable (F s) diskAreaMeasure := fun s ↦
    ((hT_meas s).mul (measurable_steinPsi p' hψ_meas s)).aestronglyMeasurable
  have hF'_meas : ∀ s : ℂ, AEStronglyMeasurable (F' s) diskAreaMeasure := fun s ↦
    (((hT'_meas s).mul (measurable_steinPsi p' hψ_meas s)).add
      ((hT_meas s).mul (measurable_steinPsiDeriv p' hψ_meas s))).aestronglyMeasurable
  let Cψ : ℝ := M₁ ^ (3 * p' / 4)
  let CT : ℝ := ∑ k ∈ Finset.Icc 1 n, ‖c k‖ * (k : ℝ) ^ (1 / 2 : ℝ)
  let CT' : ℝ := ∑ k ∈ Finset.Icc 1 n, ‖c k‖ * (k : ℝ) ^ (1 / 2 : ℝ) * |Real.log k| * (1 / 2)
  have hCψ_nn : 0 ≤ Cψ := Real.rpow_nonneg (by linarith) _
  have hCT_nn : 0 ≤ CT := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hCT'_nn : 0 ≤ CT' := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hF_bd : ∀ {s : ℂ}, s ∈ HadamardThreeLines.verticalClosedStrip 0 1 → ∀ z : ℂ,
      ‖F s z‖ ≤ CT * Cψ := fun {s} hs z ↦ by
    dsimp only [F]
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · rw [norm_mul]
      exact mul_le_mul (norm_steinT_le hs.1 hz) (norm_steinPsi_le hp' hM₁ hψ_bd hs z)
        (norm_nonneg _) hCT_nn
    · have h0 : steinPsi p' ψ s z = 0 := by simp [steinPsi, hψ_notMem hz]
      rw [h0, mul_zero, norm_zero]
      exact mul_nonneg hCT_nn hCψ_nn
  have hF'_bd : ∀ {s : ℂ}, s ∈ HadamardThreeLines.verticalClosedStrip 0 1 → ∀ z : ℂ,
      ‖F' s z‖ ≤ CT' * Cψ + CT * M₁ ^ p' := fun {s} hs z ↦ by
    dsimp only [F']
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact mul_le_mul (norm_steinTDeriv_le hs.1 hz) (norm_steinPsi_le hp' hM₁ hψ_bd hs z)
          (norm_nonneg _) hCT'_nn
      · rw [norm_mul]
        exact mul_le_mul (norm_steinT_le hs.1 hz) (norm_steinPsiDeriv_le hp' hM₁ hψ_bd hs z)
          (norm_nonneg _) hCT_nn
    · have h0a : steinPsi p' ψ s z = 0 := by simp [steinPsi, hψ_notMem hz]
      have h0b : steinPsiDeriv p' ψ s z = 0 := by simp [steinPsiDeriv, hψ_notMem hz]
      rw [h0a, h0b, mul_zero, mul_zero, add_zero, norm_zero]
      exact add_nonneg (mul_nonneg hCT'_nn hCψ_nn)
        (mul_nonneg hCT_nn (Real.rpow_nonneg (by linarith) _))
  have hF_diff : ∀ s z : ℂ, HasDerivAt (fun w ↦ F w z) (F' s z) s := fun s z ↦ by
    have hT_d : HasDerivAt (fun w ↦ steinT n c w z) (steinTDeriv n c s z) s :=
      hasDerivAt_steinT n c z s
    have hψ_d : HasDerivAt (fun w ↦ steinPsi p' ψ w z) (steinPsiDeriv p' ψ s z) s := by
      dsimp only [steinPsi, steinPsiDeriv]
      split_ifs with hψz
      · simpa using hasDerivAt_const s (0 : ℂ)
      · have hne : (‖ψ z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hψz)
        have hlin : HasDerivAt (fun w : ℂ ↦ (p' : ℂ) * steinAlpha w - 1) ((p' : ℂ) / 4) s := by
          have h1 : HasDerivAt (fun w : ℂ ↦ (2 + w) / 4) (1 / 4 : ℂ) s :=
            ((hasDerivAt_id s).const_add 2).div_const 4
          unfold steinAlpha
          convert (h1.const_mul (p' : ℂ)).sub_const 1 using 1
          ring
        simpa [mul_assoc] using (hlin.const_cpow (Or.inl hne)).mul_const (ψ z)
    exact hT_d.mul hψ_d
  have hΦ_cont : ContinuousOn Φ (HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine continuousOn_of_dominated (bound := fun _ ↦ CT * Cψ)
      (fun s _ ↦ hF_meas s) (fun s hs ↦ Eventually.of_forall fun z ↦ hF_bd hs z)
      (integrable_const _) (Eventually.of_forall fun z ↦ ?_)
    refine Continuous.continuousOn ?_
    have hT_cont : Continuous (fun s ↦ steinT n c s z) :=
      continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_steinT n c z s).continuousAt
    exact hT_cont.mul (by
      dsimp only [steinPsi, steinAlpha]
      split_ifs with hψz
      · exact continuous_const
      · have hne : (‖ψ z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hψz)
        exact (Continuous.const_cpow
          ((continuous_const.mul ((continuous_const.add continuous_id).div_const 4)).sub
            continuous_const) (Or.inl hne)).mul continuous_const)
  have hΦ_diff : DifferentiableOn ℂ Φ (HadamardThreeLines.verticalStrip 0 1) := by
    intro s₀ hs₀
    have hopen : IsOpen (HadamardThreeLines.verticalStrip 0 1) :=
      isOpen_Ioo.preimage Complex.continuous_re
    have hnhds : HadamardThreeLines.verticalStrip 0 1 ∈ 𝓝 s₀ := hopen.mem_nhds hs₀
    have hF_int : Integrable (F s₀) diskAreaMeasure :=
      (integrable_const (CT * Cψ)).mono' (hF_meas s₀)
        (Eventually.of_forall fun z ↦ hF_bd ⟨hs₀.1.le, hs₀.2.le⟩ z)
    have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le hnhds
      (Eventually.of_forall fun s ↦ hF_meas s) hF_int (hF'_meas s₀)
      (Eventually.of_forall fun z s hs ↦ hF'_bd ⟨hs.1.le, hs.2.le⟩ z)
      (integrable_const _)
      (Eventually.of_forall fun z s _ ↦ hF_diff s z)
    exact hderiv.2.differentiableAt.differentiableWithinAt
  refine ⟨⟨hΦ_diff, hΦ_cont.mono ?_⟩, ⟨CT * Cψ, ?_⟩⟩
  · rw [HadamardThreeLines.verticalStrip, closure_preimage_re, closure_Ioo zero_ne_one]
    exact le_rfl
  · rintro y ⟨s, hs, rfl⟩
    calc ‖Φ s‖ ≤ ∫ z, ‖F s z‖ ∂diskAreaMeasure := norm_integral_le_integral_norm _
      _ ≤ ∫ _z, CT * Cψ ∂diskAreaMeasure :=
          integral_mono (Integrable.mono' (integrable_const (CT * Cψ)) (hF_meas s).norm
            (Eventually.of_forall fun z ↦ by simpa using hF_bd hs z))
            (integrable_const _) (fun z ↦ hF_bd hs z)
      _ = CT * Cψ := by simp

private lemma stein_edge_holder_le {q r p' M₁ : ℝ} (hq : q.HolderConjugate r)
    (hp' : 0 < p') (hM₁ : 1 ≤ M₁) {n : ℕ} {c : ℕ → ℂ} {ψ : ℂ → ℂ}
    (hψ_meas : Measurable ψ) (hψ_bd : ∀ z : ℂ, ‖ψ z‖ ≤ M₁)
    (hψ_int_p' : ∫ z, ‖ψ z‖ ^ p' ∂diskAreaMeasure = 1)
    {s : ℂ} (hs : s ∈ HadamardThreeLines.verticalClosedStrip 0 1)
    (hs_exp : p' * (2 + s.re) / 4 * r = p')
    (hT_int : ∫ z, ‖steinT n c s z‖ ^ q ∂diskAreaMeasure ≤ 1) :
    ‖∫ z, steinT n c s z * steinPsi p' ψ s z ∂diskAreaMeasure‖ ≤ 1 := by
  have hT_meas : Measurable (steinT n c s) := by
    refine Continuous.measurable ?_; unfold steinT; fun_prop
  have hT_memLp : MemLp (steinT n c s) (ENNReal.ofReal q) diskAreaMeasure :=
    MemLp.of_bound hT_meas.aestronglyMeasurable
      (∑ k ∈ Finset.Icc 1 n, ‖c k‖ * (k : ℝ) ^ (1 / 2 : ℝ))
      (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ norm_steinT_le hs.1 hz)
  have hψs_memLp : MemLp (steinPsi p' ψ s) (ENNReal.ofReal r) diskAreaMeasure :=
    MemLp.of_bound (measurable_steinPsi p' hψ_meas s).aestronglyMeasurable (M₁ ^ (3 * p' / 4))
      (Eventually.of_forall fun z ↦ norm_steinPsi_le hp' hM₁ hψ_bd hs z)
  have hψs_int : ∫ z, ‖steinPsi p' ψ s z‖ ^ r ∂diskAreaMeasure = 1 := by
    have heq : ∀ z : ℂ, ‖steinPsi p' ψ s z‖ ^ r = ‖ψ z‖ ^ p' := fun z ↦ by
      rw [norm_steinPsi hp' ψ hs.1 z, ← Real.rpow_mul (norm_nonneg _), hs_exp]
    simp_rw [heq]
    exact hψ_int_p'
  calc ‖∫ z, steinT n c s z * steinPsi p' ψ s z ∂diskAreaMeasure‖
      ≤ ∫ z, ‖steinT n c s z * steinPsi p' ψ s z‖ ∂diskAreaMeasure :=
        norm_integral_le_integral_norm _
    _ = ∫ z, ‖steinT n c s z‖ * ‖steinPsi p' ψ s z‖ ∂diskAreaMeasure := by
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        dsimp only
        rw [norm_mul]
    _ ≤ (∫ z, ‖steinT n c s z‖ ^ q ∂diskAreaMeasure) ^ (1 / q) *
          (∫ z, ‖steinPsi p' ψ s z‖ ^ r ∂diskAreaMeasure) ^ (1 / r) :=
        integral_mul_norm_le_Lp_mul_Lq hq hT_memLp hψs_memLp
    _ ≤ 1 ^ (1 / q) * 1 ^ (1 / r) := by
        rw [hψs_int]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            hT_int (by have := hq.pos; positivity))
          (Real.rpow_nonneg zero_le_one _)
    _ = 1 := by simp

private lemma norm_mul_natCast_cpow_of_re_zero {k : ℕ} (hk : 1 ≤ k) {w : ℂ} (hw : w.re = 0)
    (z : ℂ) : ‖z * (k : ℂ) ^ w‖ = ‖z‖ := by
  rw [norm_mul, ← Complex.ofReal_natCast k,
    Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hk), hw, Real.rpow_zero, mul_one]

private lemma stein_left_edge_bound (n : ℕ) (c : ℕ → ℂ)
    (hc : ∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2 = 1) {p' M₁ : ℝ} (hp' : 0 < p') (hM₁ : 1 ≤ M₁)
    {ψ : ℂ → ℂ} (hψ_meas : Measurable ψ) (hψ_bd : ∀ z : ℂ, ‖ψ z‖ ≤ M₁)
    (hψ_int_p' : ∫ z, ‖ψ z‖ ^ p' ∂diskAreaMeasure = 1) :
    ∀ s ∈ Complex.re ⁻¹' {0},
      ‖∫ z, steinT n c s z * steinPsi p' ψ s z ∂diskAreaMeasure‖ ≤ 1 := by
  intro s hs
  have hs_re : s.re = 0 := hs
  have hs_strip : s ∈ HadamardThreeLines.verticalClosedStrip 0 1 := ⟨by linarith, by linarith⟩
  let c_rot : ℕ → ℂ := fun k ↦ c k * ((k : ℂ) ^ (-(s.im : ℂ) * Complex.I / 2))
  have hc_rot_norm : ∀ k ∈ Finset.Icc 1 n, ‖c_rot k‖ = ‖c k‖ := fun k hk ↦
    norm_mul_natCast_cpow_of_re_zero (Finset.mem_Icc.mp hk).1 (by simp) _
  let _ : Fact (1 ≤ (2 : ℝ)) := DiskHardySpace.instFactOneLeTwoReal
  let Ts : DiskBergmanSpace 2 := ∑ k ∈ Finset.Icc 1 n,
    (c_rot k * (((k : ℝ) ^ (2 / (2 : ℝ) - 1 / 2) : ℝ) : ℂ)) • monomial 2 k
  have hTs_norm : ‖Ts‖ ≤ 1 := by
    have h1 := norm_sum_rpow_mul_monomial_two_le n c_rot
    have hsum_eq : ∑ k ∈ Finset.Icc 1 n, ‖c_rot k‖ ^ 2 = 1 := by
      rw [Finset.sum_congr rfl fun k hk ↦ by rw [hc_rot_norm k hk], hc]
    simpa [Ts, hsum_eq] using h1
  have hTs_eq : ∀ z ∈ ball (0 : ℂ) 1, steinT n c s z = Ts z := fun z hz ↦ by
    dsimp only [steinT, Ts]
    rw [sum_smul_monomial_apply_of_mem 2 (Finset.Icc 1 n) _ hz]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
    have hexp_s : (1 - s) / 2 = (1 / 2 : ℂ) + (-(s.im : ℂ) * Complex.I / 2) := by
      apply Complex.ext <;> simp [hs_re]
    have hhalf : (k : ℂ) ^ (1 / 2 : ℂ) = (((k : ℝ) ^ (2 / (2 : ℝ) - 1 / 2) : ℝ) : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_natCast k, ← Complex.ofReal_cpow (Nat.cast_nonneg k)]
      norm_num
    rw [hexp_s, Complex.cpow_add _ _ hk_ne, hhalf]
    dsimp only [c_rot]
    ring
  have hT_int2 : ∫ z, ‖steinT n c s z‖ ^ (2 : ℝ) ∂diskAreaMeasure ≤ 1 := by
    have heq : ∫ z, ‖steinT n c s z‖ ^ (2 : ℝ) ∂diskAreaMeasure =
        ∫ z, ‖Ts z‖ ^ (2 : ℝ) ∂diskAreaMeasure :=
      integral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ by
        dsimp only; rw [hTs_eq z hz])
    rw [heq, ← norm_rpow_eq_integral Ts, Real.rpow_two]
    exact pow_le_one₀ (norm_nonneg Ts) hTs_norm
  exact stein_edge_holder_le Real.HolderConjugate.two_two hp' hM₁ hψ_meas hψ_bd hψ_int_p'
    hs_strip (by rw [hs_re]; ring) hT_int2

private lemma stein_right_edge_bound (n : ℕ) (c : ℕ → ℂ)
    (hc : ∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2 = 1) {p' M₁ : ℝ} (hp' : 0 < p') (hM₁ : 1 ≤ M₁)
    {ψ : ℂ → ℂ} (hψ_meas : Measurable ψ) (hψ_bd : ∀ z : ℂ, ‖ψ z‖ ≤ M₁)
    (hψ_int_p' : ∫ z, ‖ψ z‖ ^ p' ∂diskAreaMeasure = 1) :
    ∀ s ∈ Complex.re ⁻¹' {1},
      ‖∫ z, steinT n c s z * steinPsi p' ψ s z ∂diskAreaMeasure‖ ≤ 1 := by
  intro s hs
  have hs_re : s.re = 1 := hs
  have hs_strip : s ∈ HadamardThreeLines.verticalClosedStrip 0 1 := ⟨by linarith, by linarith⟩
  let c_rot : ℕ → ℂ := fun k ↦ c k * ((k : ℂ) ^ ((1 - s) / 2))
  have hc_rot_norm : ∀ k ∈ Finset.Icc 1 n, ‖c_rot k‖ = ‖c k‖ := fun k hk ↦
    norm_mul_natCast_cpow_of_re_zero (Finset.mem_Icc.mp hk).1 (by simp [hs_re]) _
  let _ : Fact (1 ≤ (4 : ℝ)) := ⟨by norm_num⟩
  let Ts : DiskBergmanSpace 4 := ∑ k ∈ Finset.Icc 1 n, c_rot k • monomial 4 k
  have hTs_norm : ‖Ts‖ ≤ 1 := by
    have h1 := norm_sum_monomial_four_le n c_rot
    have hsum_eq : ∑ k ∈ Finset.Icc 1 n, ‖c_rot k‖ ^ 2 = 1 := by
      rw [Finset.sum_congr rfl fun k hk ↦ by rw [hc_rot_norm k hk], hc]
    simpa [Ts, hsum_eq] using h1
  have hTs_eq : ∀ z ∈ ball (0 : ℂ) 1, steinT n c s z = Ts z := fun z hz ↦ by
    dsimp only [steinT, Ts]
    rw [sum_smul_monomial_apply_of_mem 4 (Finset.Icc 1 n) _ hz]
  have hT_int4 : ∫ z, ‖steinT n c s z‖ ^ (4 : ℝ) ∂diskAreaMeasure ≤ 1 := by
    have heq : ∫ z, ‖steinT n c s z‖ ^ (4 : ℝ) ∂diskAreaMeasure =
        ∫ z, ‖Ts z‖ ^ (4 : ℝ) ∂diskAreaMeasure :=
      integral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ by
        dsimp only
        rw [hTs_eq z hz])
    rw [heq, ← norm_rpow_eq_integral Ts]
    exact Real.rpow_le_one (norm_nonneg Ts) hTs_norm (by norm_num)
  have hhc4 : Real.HolderConjugate (4 : ℝ) (4 / 3 : ℝ) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  exact stein_edge_holder_le hhc4 hp' hM₁ hψ_meas hψ_bd hψ_int_p'
    hs_strip (by rw [hs_re]; ring) hT_int4

private lemma norm_sum_rpow_mul_monomial_le_of_two_lt_lt_four_unit {p : ℝ}
    (hp2 : 2 < p) (hp4 : p < 4) (n : ℕ) (c : ℕ → ℂ)
    (hc : ∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2 = 1) :
    let _ : Fact (1 ≤ p) := ⟨by linarith⟩
    let P : DiskBergmanSpace p := ∑ k ∈ Finset.Icc 1 n,
      (c k * (((k : ℝ) ^ (2 / p - 1 / 2) : ℝ) : ℂ)) • monomial p k
    P ≠ 0 → ‖P‖ ≤ 1 := by
  intro _ P hP
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hP_pos : 0 < ‖P‖ := norm_pos_iff.mpr hP
  set p' : ℝ := p / (p - 1)
  have hp'_pos : 0 < p' := div_pos hp0 (by linarith)
  have hconj : p.HolderConjugate p' :=
    Real.holderConjugate_iff.mpr ⟨hp1, by dsimp only [p']; field_simp; ring⟩
  set θ : ℝ := 2 - 4 / p
  have hθ_pos : 0 < θ := by
    dsimp only [θ]; have : 4 / p < 2 := (div_lt_iff₀ hp0).mpr (by linarith); linarith
  have hθ_lt : θ < 1 := by
    dsimp only [θ]; have : 1 < 4 / p := (lt_div_iff₀ hp0).mpr (by linarith); linarith
  have hθ_exp : (1 - θ) / 2 = 2 / p - 1 / 2 := by dsimp only [θ]; ring
  have hθ_dual : p' * ((2 + θ) / 4) = 1 := by dsimp only [p', θ]; field_simp; ring
  let Pfun : ℂ → ℂ := fun z ↦ ∑ k ∈ Finset.Icc 1 n,
    c k * (((k : ℝ) ^ (2 / p - 1 / 2) : ℝ) : ℂ) * z ^ k
  have hP_ind : (P : ℂ → ℂ) = (ball (0 : ℂ) 1).indicator Pfun := by
    funext z
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · rw [indicator_of_mem hz]; exact sum_smul_monomial_apply_of_mem p (Finset.Icc 1 n) _ hz
    · rw [indicator_of_notMem hz]; exact P.apply_of_notMem hz
  have hP_meas : Measurable (P : ℂ → ℂ) := by
    rw [hP_ind]
    exact (by fun_prop : Continuous Pfun).measurable.indicator isOpen_ball.measurableSet
  let MP : ℝ := ∑ k ∈ Finset.Icc 1 n, ‖c k * (((k : ℝ) ^ (2 / p - 1 / 2) : ℝ) : ℂ)‖
  have hMP_nn : 0 ≤ MP := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hP_bd : ∀ z : ℂ, ‖P z‖ ≤ MP := fun z ↦ by
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · rw [sum_smul_monomial_apply_of_mem p (Finset.Icc 1 n) _ hz]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz).le)
    · rw [P.apply_of_notMem hz, norm_zero]; exact hMP_nn
  let ψ : ℂ → ℂ := steinDual p P
  have hψ_meas : Measurable ψ := measurable_steinDual (by linarith) hP_meas
  let M₁ : ℝ := max 1 (MP ^ (p - 1) * ‖P‖ ^ (-(p - 1)))
  have hM₁_ge : 1 ≤ M₁ := le_max_left 1 _
  have hψ_bd : ∀ z : ℂ, ‖ψ z‖ ≤ M₁ := fun z ↦ by
    rw [norm_steinDual hp1 P z]
    exact (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (norm_nonneg _) (hP_bd z) (by linarith))
      (Real.rpow_nonneg hP_pos.le _)).trans (le_max_right 1 _)
  have hψ_int_p' : ∫ z, ‖ψ z‖ ^ p' ∂diskAreaMeasure = 1 :=
    integral_norm_steinDual_rpow hp1 hconj.sub_one_mul_conj hP
  let Φ : ℂ → ℂ := fun s ↦ ∫ z, steinT n c s z * steinPsi p' ψ s z ∂diskAreaMeasure
  obtain ⟨hΦ_dc, hΦ_bdd⟩ := stein_diffContOnCl_and_bddAbove n c hp'_pos hM₁_ge hψ_meas
    (fun {z} hz ↦ steinDual_apply_of_notMem hz) hψ_bd
  have hΦ_left := stein_left_edge_bound n c hc hp'_pos hM₁_ge hψ_meas hψ_bd hψ_int_p'
  have hΦ_right := stein_right_edge_bound n c hc hp'_pos hM₁_ge hψ_meas hψ_bd hψ_int_p'
  have hθ_strip : (θ : ℂ) ∈ HadamardThreeLines.verticalClosedStrip 0 1 :=
    ⟨by simp [hθ_pos.le], by simp [hθ_lt.le]⟩
  have hinterp := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁'
    Φ hθ_strip hΦ_dc hΦ_bdd hΦ_left hΦ_right
  have hΦ_theta : Φ (θ : ℂ) = (‖P‖ : ℂ) := by
    have hF_theta : (fun z ↦ steinT n c (θ : ℂ) z * steinPsi p' ψ (θ : ℂ) z) =ᵐ[diskAreaMeasure]
        fun z ↦ P z * ψ z := by
      filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
      have hT_th : steinT n c (θ : ℂ) z = P z := by
        dsimp only [steinT]
        rw [sum_smul_monomial_apply_of_mem p (Finset.Icc 1 n) _ hz]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have h1 : (1 - (θ : ℂ)) / 2 = ((2 / p - 1 / 2 : ℝ) : ℂ) := by
          rw [← hθ_exp]; push_cast; ring
        change c k * (((k : ℝ) : ℂ) ^ ((1 - (θ : ℂ)) / 2)) * z ^ k = _
        rw [h1, ← Complex.ofReal_cpow (Nat.cast_nonneg k)]
      have hψ_th : steinPsi p' ψ (θ : ℂ) z = ψ z := by
        dsimp only [steinPsi]
        split_ifs with hψz
        · exact hψz.symm
        · have h1 : (p' : ℂ) * steinAlpha (θ : ℂ) - 1 = 0 := by
            dsimp only [steinAlpha]
            rw [show (2 + (θ : ℂ)) / 4 = (((2 + θ) / 4 : ℝ) : ℂ) by push_cast; ring,
              ← Complex.ofReal_mul, hθ_dual, Complex.ofReal_one, sub_self]
          rw [h1, Complex.cpow_zero, one_mul]
      rw [hT_th, hψ_th]
    rw [show Φ (θ : ℂ) = ∫ z, steinT n c (θ : ℂ) z * steinPsi p' ψ (θ : ℂ) z ∂diskAreaMeasure
        from rfl, integral_congr_ae hF_theta, integral_mul_steinDual hp0 hP]
  rw [hΦ_theta, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg P), Real.one_rpow,
    Real.one_rpow, mul_one] at hinterp
  exact hinterp

private lemma exists_pos_norm_sum_rpow_mul_monomial_le_of_two_lt_lt_four {p : ℝ}
    (hp2 : 2 < p) (hp4 : p < 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (c : ℕ → ℂ),
      let _ : Fact (1 ≤ p) := ⟨by linarith⟩
      ‖∑ k ∈ Finset.Icc 1 n,
          (c k * (((k : ℝ) ^ (2 / p - 1 / 2) : ℝ) : ℂ)) • monomial p k‖ ≤
        C * √(∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2) := by
  refine ⟨1, one_pos, fun n c ↦ ?_⟩
  let _ : Fact (1 ≤ p) := ⟨by linarith⟩
  let P : DiskBergmanSpace p := ∑ k ∈ Finset.Icc 1 n,
    (c k * (((k : ℝ) ^ (2 / p - 1 / 2) : ℝ) : ℂ)) • monomial p k
  set S₂ : ℝ := ∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2
  have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [one_mul]
  by_cases hS₂_zero : S₂ = 0
  · have hc_zero : ∀ k ∈ Finset.Icc 1 n, c k = 0 := fun k hk ↦ by
      have h0 : ‖c k‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hS₂_zero k hk
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    have hP_zero : P = 0 := Finset.sum_eq_zero fun k hk ↦ by
      rw [hc_zero k hk, zero_mul, zero_smul]
    change ‖P‖ ≤ √S₂
    rw [hP_zero, norm_zero, hS₂_zero, Real.sqrt_zero]
  · have hS₂_pos : 0 < S₂ := lt_of_le_of_ne hS₂_nn (Ne.symm hS₂_zero)
    set r₀ : ℝ := √S₂
    have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr hS₂_pos
    by_cases hP_zero : P = 0
    · change ‖P‖ ≤ √S₂
      rw [hP_zero, norm_zero]
      exact Real.sqrt_nonneg S₂
    · let c' : ℕ → ℂ := fun k ↦ ((r₀⁻¹ : ℝ) : ℂ) * c k
      have hc'_sum : ∑ k ∈ Finset.Icc 1 n, ‖c' k‖ ^ 2 = 1 := by
        dsimp only [c']
        simp_rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr₀_pos.le),
          mul_pow, ← Finset.mul_sum]
        rw [inv_pow, Real.sq_sqrt hS₂_nn]
        exact inv_mul_cancel₀ hS₂_pos.ne'
      let P' : DiskBergmanSpace p := ∑ k ∈ Finset.Icc 1 n,
        (c' k * (((k : ℝ) ^ (2 / p - 1 / 2) : ℝ) : ℂ)) • monomial p k
      have hP'_eq : P' = ((r₀⁻¹ : ℝ) : ℂ) • P := by
        dsimp only [P', P, c']
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_smul, mul_assoc]
      have hP'_ne : P' ≠ 0 := by
        rw [hP'_eq]
        exact smul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_pos.mpr hr₀_pos).ne') hP_zero
      have hunit := norm_sum_rpow_mul_monomial_le_of_two_lt_lt_four_unit hp2 hp4 n c' hc'_sum hP'_ne
      change ‖P'‖ ≤ 1 at hunit
      rw [hP'_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr₀_pos.le),
        inv_mul_le_iff₀ hr₀_pos, mul_one] at hunit
      exact hunit

/-- **Bergman coefficient multiplier inequality** (existential form): for every real `p ≥ 2`, there
exists a constant `C > 0` depending only on `p` such that for every `n : ℕ` and every sequence
`c : ℕ → ℂ`,
`‖∑ k ∈ Finset.Icc 1 n, (c k * (((k : ℝ) ^ (2 / p - 1 / 2) : ℝ) : ℂ)) • monomial p k‖ ≤
  C * √(∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2)`. -/
theorem exists_pos_norm_sum_rpow_mul_monomial_le {p : ℝ} (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (c : ℕ → ℂ),
      let _ : Fact (1 ≤ p) := ⟨by linarith⟩
      ‖∑ k ∈ Finset.Icc 1 n,
          (c k * (((k : ℝ) ^ (2 / p - 1 / 2) : ℝ) : ℂ)) • monomial p k‖ ≤
        C * √(∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2) := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · refine ⟨1, one_pos, fun n c ↦ ?_⟩
    simpa using norm_sum_rpow_mul_monomial_two_le n c
  · rcases lt_or_ge p 4 with hp4 | hp4
    · exact exists_pos_norm_sum_rpow_mul_monomial_le_of_two_lt_lt_four hp2 hp4
    · exact exists_pos_norm_sum_rpow_mul_monomial_le_of_four_le hp4

/-- Canonical positive constant `C_p` in the $\ell^2 \to A^p(\mathbb{D})$ coefficient multiplier
inequality for `2 ≤ p` (defaulting to `1` for `p < 2`). -/
noncomputable def bergmanCoeffMultiplierConst (p : ℝ) : ℝ :=
  @dite ℝ (2 ≤ p) (Classical.propDecidable _)
    (fun hp ↦ (exists_pos_norm_sum_rpow_mul_monomial_le hp).choose) (fun _ ↦ 1)

/-- Positivity of `bergmanCoeffMultiplierConst p` for `2 ≤ p`. -/
theorem bergmanCoeffMultiplierConst_pos {p : ℝ} (hp : 2 ≤ p) :
    0 < bergmanCoeffMultiplierConst p := by
  unfold bergmanCoeffMultiplierConst
  rw [dite_eq_left hp]
  exact (exists_pos_norm_sum_rpow_mul_monomial_le hp).choose_spec.1

/-- **Bergman coefficient multiplier inequality**: for every `2 ≤ p`, `n : ℕ`, and `c : ℕ → ℂ`,
`‖∑ k ∈ Finset.Icc 1 n, (c k * (((k : ℝ) ^ (2 / p - 1 / 2) : ℝ) : ℂ)) • monomial p k‖ ≤
  bergmanCoeffMultiplierConst p * √(∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2)`. -/
theorem norm_sum_rpow_mul_monomial_le {p : ℝ} (hp : 2 ≤ p) (n : ℕ) (c : ℕ → ℂ) :
    let _ : Fact (1 ≤ p) := ⟨by linarith⟩
    ‖∑ k ∈ Finset.Icc 1 n,
        (c k * (((k : ℝ) ^ (2 / p - 1 / 2) : ℝ) : ℂ)) • monomial p k‖ ≤
      bergmanCoeffMultiplierConst p * √(∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2) := by
  unfold bergmanCoeffMultiplierConst
  rw [dite_eq_left hp]
  exact (exists_pos_norm_sum_rpow_mul_monomial_le hp).choose_spec.2 n c

/-- Pointwise polynomial `mkOfDifferentiableOn` variant of `norm_sum_rpow_mul_monomial_le`:
for `2 ≤ p`, `n : ℕ`, and `c : ℕ → ℂ`, the `DiskBergmanSpace p` norm of the polynomial
`z ↦ ∑ k ∈ Finset.Icc 1 n, c k * (((k : ℝ) ^ (2 / p - 1 / 2) : ℝ) : ℂ) * z ^ k` is at most
`bergmanCoeffMultiplierConst p * √(∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2)`. -/
theorem norm_mkOfDifferentiableOn_sum_rpow_mul_pow_le {p : ℝ} (hp : 2 ≤ p) (n : ℕ)
    (c : ℕ → ℂ)
    (hf : DifferentiableOn ℂ
      (fun z : ℂ ↦ ∑ k ∈ Finset.Icc 1 n,
        c k * (((k : ℝ) ^ (2 / p - 1 / 2) : ℝ) : ℂ) * z ^ k)
      (Metric.ball (0 : ℂ) 1))
    (hm : MemLp
      (fun z : ℂ ↦ ∑ k ∈ Finset.Icc 1 n,
        c k * (((k : ℝ) ^ (2 / p - 1 / 2) : ℝ) : ℂ) * z ^ k)
      (ENNReal.ofReal p) diskAreaMeasure) :
    let _ : Fact (1 ≤ p) := ⟨by linarith⟩
    ‖mkOfDifferentiableOn p
        (fun z : ℂ ↦ ∑ k ∈ Finset.Icc 1 n,
          c k * (((k : ℝ) ^ (2 / p - 1 / 2) : ℝ) : ℂ) * z ^ k)
        hf hm‖ ≤
      bergmanCoeffMultiplierConst p * √(∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2) := by
  let _ : Fact (1 ≤ p) := ⟨by linarith⟩
  have h_eq :
      mkOfDifferentiableOn p
        (fun z : ℂ ↦ ∑ k ∈ Finset.Icc 1 n,
          c k * (((k : ℝ) ^ (2 / p - 1 / 2) : ℝ) : ℂ) * z ^ k)
        hf hm =
      ∑ k ∈ Finset.Icc 1 n,
        (c k * (((k : ℝ) ^ (2 / p - 1 / 2) : ℝ) : ℂ)) • monomial p k := by
    ext z hz
    rw [mkOfDifferentiableOn_apply_of_mem p _ hf hm hz,
      sum_smul_monomial_apply_of_mem p (Finset.Icc 1 n) _ hz]
  rw [h_eq]
  exact norm_sum_rpow_mul_monomial_le hp n c

/-- Finite-tuple (`Fin n → ℂ`) variant of `norm_sum_rpow_mul_monomial_le`: for `2 ≤ p`,
`n : ℕ`, and `c : Fin n → ℂ`,
`‖∑ j : Fin n, (c j * ((((j.1 + 1 : ℕ) : ℝ) ^ (2 / p - 1 / 2) : ℝ) : ℂ)) •
  monomial p (j.1 + 1)‖ ≤ bergmanCoeffMultiplierConst p * √(∑ j : Fin n, ‖c j‖ ^ 2)`. -/
theorem norm_sum_rpow_mul_monomial_fin_le {p : ℝ} (hp : 2 ≤ p) (n : ℕ) (c : Fin n → ℂ) :
    let _ : Fact (1 ≤ p) := ⟨by linarith⟩
    ‖∑ j : Fin n,
        (c j * ((((j.val + 1 : ℕ) : ℝ) ^ (2 / p - 1 / 2) : ℝ) : ℂ)) •
          monomial p (j.val + 1)‖ ≤
      bergmanCoeffMultiplierConst p * √(∑ j : Fin n, ‖c j‖ ^ 2) := by
  let _ : Fact (1 ≤ p) := ⟨by linarith⟩
  let c' : ℕ → ℂ := fun k ↦ if h : 1 ≤ k ∧ k ≤ n then c ⟨k - 1, by omega⟩ else 0
  have hc'_apply : ∀ j : Fin n, c' (j.val + 1) = c j := fun j ↦ by
    have hj : 1 ≤ j.val + 1 ∧ j.val + 1 ≤ n := ⟨by omega, j.isLt⟩
    change (if h : 1 ≤ j.val + 1 ∧ j.val + 1 ≤ n then c ⟨j.val + 1 - 1, _⟩ else 0) = c j
    rw [dite_eq_left hj]
    congr 1
  have hsum_eq :
      (∑ j : Fin n,
          (c j * ((((j.val + 1 : ℕ) : ℝ) ^ (2 / p - 1 / 2) : ℝ) : ℂ)) •
            monomial p (j.val + 1)) =
        ∑ k ∈ Finset.Icc 1 n,
          (c' k * (((k : ℝ) ^ (2 / p - 1 / 2) : ℝ) : ℂ)) • monomial p k := by
    refine Finset.sum_bij (fun j _ ↦ j.val + 1) (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by omega))
      (fun k hk ↦ ⟨⟨k - 1, by have h := Finset.mem_Icc.mp hk; omega⟩, Finset.mem_univ _,
        by have h := Finset.mem_Icc.mp hk; dsimp; omega⟩)
      fun j _ ↦ by rw [hc'_apply j]
  have hnorm_eq : ∑ j : Fin n, ‖c j‖ ^ 2 = ∑ k ∈ Finset.Icc 1 n, ‖c' k‖ ^ 2 := by
    refine Finset.sum_bij (fun j _ ↦ j.val + 1) (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by omega))
      (fun k hk ↦ ⟨⟨k - 1, by have h := Finset.mem_Icc.mp hk; omega⟩, Finset.mem_univ _,
        by have h := Finset.mem_Icc.mp hk; dsimp; omega⟩)
      fun j _ ↦ by rw [hc'_apply j]
  change ‖∑ j : Fin n,
      (c j * ((((j.val + 1 : ℕ) : ℝ) ^ (2 / p - 1 / 2) : ℝ) : ℂ)) •
        monomial p (j.val + 1)‖ ≤
    bergmanCoeffMultiplierConst p * √(∑ j : Fin n, ‖c j‖ ^ 2)
  rw [hsum_eq, hnorm_eq]
  exact norm_sum_rpow_mul_monomial_le hp n c'

end Complex.DiskBergmanSpace
