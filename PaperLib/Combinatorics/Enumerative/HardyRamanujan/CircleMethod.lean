/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.Combinatorics.Partition.SaddlePoint

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Circle-Method Integral Representation and Minor-Arc Decay for Partitions

This module lifts Fristedt's Boltzmann Fourier inversion (`Nat.Partition.Boltzmann`) and
uniform cosine-sum lower bound (`Nat.Partition.SaddlePoint`) to the analytic circle-method
representation of the unrestricted partition function `Fintype.card (Nat.Partition n)` in terms of
`TauCeti.qPochhammerInf`, together with continuity on `ℝ`, reciprocal $q$-Pochhammer error
bounds near $q = 0$, and uniform exponential minor-arc decay off $\theta = 0$.

## Main declarations

* `PaperLib.Nat.Partition.boltzmannZ_eq_inv_qPochhammerInf`: identification of `boltzmannZ t` with
  `(TauCeti.qPochhammerInf (Real.exp (-t)) (Real.exp (-t)))⁻¹` for `t > 0`.
* `PaperLib.Nat.Partition.integral_exp_I_mul_size_boltzmannMeasure`: characteristic identity
  `E_t[exp(i θ |λ|)] = Z(t)⁻¹ · (e^{-(t - i θ)}; e^{-(t - i θ)})_∞⁻¹`.
* `PaperLib.Nat.Partition.continuous_inv_qPochhammerInf_cexp_neg_sub_I_mul`: continuity of
  `θ ↦ (e^{-(t - i θ)}; e^{-(t - i θ)})_∞⁻¹` on `ℝ` for `t > 0`.
* `PaperLib.Nat.Partition.card_partition_eq_circle_integral`,
  `PaperLib.Nat.Partition.card_partition_eq_circle_integral_re`: Cauchy circle-method integral
  representations of `Fintype.card (Nat.Partition n)`.
* `PaperLib.Nat.Partition.norm_inv_qPochhammerInf_sub_one_le`: bound `‖(q; q)_∞⁻¹ - 1‖ ≤ 8 ‖q‖`
  for `‖q‖ ≤ 1 / 4`.
* `PaperLib.Nat.Partition.norm_boltzmannZ_inv_mul_inv_qPochhammerInf_le`: uniform minor-arc decay
  `‖Z(t)⁻¹ · (e^{-(t - i θ)}; e^{-(t - i θ)})_∞⁻¹‖ ≤ exp(-c · min(⌊1/t⌋³ θ², ⌊1/t⌋))` for
  `0 < t ≤ 1` and `|θ| ≤ π`.
* `PaperLib.Nat.Partition.circleIntegral_partition_one_eq_two_pi`: concrete `n = 1, t = 1`
  circle-method witness.

## References

* G. H. Hardy and S. Ramanujan, *Asymptotic Formulaae in Combinatory Analysis*, Proc. London Math.
  Soc. (2) **17** (1918), 75–115, `doi:10.1112/plms/s2-17.1.75`.
* H. Rademacher, *A Convergent Series for the Partition Function p(n)*, Proc. Natl. Acad. Sci. USA
  **23** (1937), 78–84, `doi:10.1073/pnas.23.2.78`.
* G. E. Andrews, *The Theory of Partitions*, Cambridge University Press, 1984,
  `doi:10.1017/cbo9780511608650`.
* B. Fristedt, *The Structure of Random Partitions of Large Integers*, Trans. Amer. Math. Soc.
  **337** (1993), 703–735, `doi:10.1090/s0002-9947-1993-1094553-1`.
-/

public section

open MeasureTheory Filter Topology Complex
open scoped BigOperators Real

namespace PaperLib.Nat.Partition

open _root_.Nat.Partition

private lemma norm_exp_neg_sub_I_mul {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    ‖Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ)))‖ < 1 := by
  rw [Complex.norm_exp, neg_re, sub_re, Complex.ofReal_re, mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, sub_zero,
    Real.exp_lt_one_iff]
  linarith

private lemma qPochhammerInf_self_eq_tprod_succ {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q q = ∏' n : ℕ, (1 - q ^ (n + 1)) := by
  rw [TauCeti.qPochhammerInf_def, tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 - q ^ (n + 1))
    (by simpa [pow_succ] using TauCeti.multipliable_one_sub_pow_mul hq q)]
  simp only [zero_add, pow_one]
  exact congrArg ((1 - q) * ·) (tprod_congr fun _ ↦ by ring)

private lemma tprod_one_sub_exp_neg_eq_inv_boltzmannZ {t : ℝ} (ht : 0 < t) :
    ∏' k : ℕ, (1 - Real.exp (-t * (k + 1))) = (boltzmannZ t)⁻¹ := by
  have hm : Multipliable (fun k : ℕ ↦ 1 - Real.exp (-t * (k + 1))) :=
    multipliable_one_sub_of_summable <|
      (summable_exp_neg_mul_succ ht).congr fun _ ↦
        (Real.norm_of_nonneg (Real.exp_nonneg _)).symm
  have hne_q : ∏' k : ℕ, (1 - Real.exp (-t) ^ (k + 1)) ≠ 0 :=
    TauCeti.tprod_one_sub_pow_ne_zero (q := Real.exp (-t)) (by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_lt_one_iff]; linarith)
  have heq : (fun k : ℕ ↦ 1 - Real.exp (-t * (k + 1))) =
      fun k : ℕ ↦ 1 - Real.exp (-t) ^ (k + 1) :=
    funext fun k ↦ by rw [← Real.exp_natCast_mul]; congr 2; push_cast; ring
  have hne : ∏' k : ℕ, (1 - Real.exp (-t * (k + 1))) ≠ 0 := heq ▸ hne_q
  have hinv := (hm.hasProd.inv₀ hne).tprod_eq
  rw [← boltzmannZ_def] at hinv
  rw [hinv, inv_inv]

/-- Identification of `boltzmannZ t` with
`(TauCeti.qPochhammerInf (Real.exp (-t)) (Real.exp (-t)))⁻¹` for `t > 0`. -/
theorem boltzmannZ_eq_inv_qPochhammerInf {t : ℝ} (ht : 0 < t) :
    boltzmannZ t = (TauCeti.qPochhammerInf (Real.exp (-t)) (Real.exp (-t)))⁻¹ := by
  have hq : ‖Real.exp (-t)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_lt_one_iff]; linarith
  have h1 : TauCeti.qPochhammerInf (Real.exp (-t)) (Real.exp (-t)) =
      ∏' k : ℕ, (1 - Real.exp (-t * (k + 1))) := by
    rw [qPochhammerInf_self_eq_tprod_succ hq]
    refine tprod_congr fun k ↦ ?_
    rw [← Real.exp_natCast_mul]; congr 2; push_cast; ring
  rw [h1, tprod_one_sub_exp_neg_eq_inv_boltzmannZ ht, inv_inv]

private lemma inv_qPochhammerInf_cexp_neg_eq_tprod {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    (TauCeti.qPochhammerInf (Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ))))
      (Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ)))))⁻¹ =
      ∏' k : ℕ, (1 - (Real.exp (-t * (k + 1)) : ℂ) *
        Complex.exp (Complex.I * (((k + 1 : ℕ) : ℝ) * θ : ℝ)))⁻¹ := by
  let q : ℂ := Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ)))
  have hq : ‖q‖ < 1 := norm_exp_neg_sub_I_mul ht θ
  have hm : Multipliable (fun k : ℕ ↦ 1 - q ^ (k + 1)) := by
    simpa only [mul_one] using TauCeti.multipliable_one_sub_pow_mul hq (1 : ℂ)
  have hne : ∏' k : ℕ, (1 - q ^ (k + 1)) ≠ 0 := by
    rw [← qPochhammerInf_self_eq_tprod_succ hq]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  rw [qPochhammerInf_self_eq_tprod_succ hq, ← (hm.hasProd.inv₀ hne).tprod_eq]
  refine tprod_congr fun k ↦ ?_
  dsimp only [q]
  rw [← exp_natCast_mul]
  congr 2
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma boltzmannCharFun_eq_boltzmannZ_inv_mul {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    (∏' k : ℕ, (1 - (Real.exp (-t * (k + 1)) : ℂ)) /
      (1 - (Real.exp (-t * (k + 1)) : ℂ) *
        Complex.exp (Complex.I * (((θ * (k + 1 : ℕ) : ℝ) : ℂ))))) =
      (boltzmannZ t : ℂ)⁻¹ *
        (TauCeti.qPochhammerInf (Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ))))
          (Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ)))))⁻¹ := by
  have hmR : Multipliable (fun k : ℕ ↦ 1 - Real.exp (-t * (k + 1))) :=
    multipliable_one_sub_of_summable <|
      (summable_exp_neg_mul_succ ht).congr fun _ ↦
        (Real.norm_of_nonneg (Real.exp_nonneg _)).symm
  have hpR : HasProd (fun k : ℕ ↦ (1 - (Real.exp (-t * (k + 1)) : ℂ)))
      ((∏' k : ℕ, (1 - Real.exp (-t * (k + 1))) : ℝ) : ℂ) := by
    simpa only [HasProd, Function.comp_def, Complex.ofReal_prod, Complex.ofReal_sub,
      Complex.ofReal_one] using
      (Complex.continuous_ofReal.continuousAt.tendsto).comp hmR.hasProd
  have hZ : (boltzmannZ t : ℂ)⁻¹ = ∏' k : ℕ, (1 - (Real.exp (-t * (k + 1)) : ℂ)) := by
    rw [← Complex.ofReal_inv, ← tprod_one_sub_exp_neg_eq_inv_boltzmannZ ht]
    exact hpR.tprod_eq.symm
  have hq : ‖Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ)))‖ < 1 := norm_exp_neg_sub_I_mul ht θ
  have hne : ∏' k : ℕ, (1 - Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ))) ^ (k + 1)) ≠ 0 := by
    rw [← qPochhammerInf_self_eq_tprod_succ hq]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hm1 : Multipliable (fun k : ℕ ↦ 1 - (Real.exp (-t * (k + 1)) : ℂ)) := hpR.multipliable
  have hm_q : Multipliable fun k : ℕ ↦
      1 - Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ))) ^ (k + 1) := by
    simpa only [mul_one] using TauCeti.multipliable_one_sub_pow_mul hq (1 : ℂ)
  have hm2 : Multipliable (fun k : ℕ ↦ (1 - (Real.exp (-t * (k + 1)) : ℂ) *
      Complex.exp (Complex.I * (((k + 1 : ℕ) : ℝ) * θ : ℝ)))⁻¹) := by
    refine (hm_q.hasProd.inv₀ hne).multipliable.congr fun k ↦ ?_
    rw [← exp_natCast_mul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 3; push_cast; ring
  rw [hZ, inv_qPochhammerInf_cexp_neg_eq_tprod ht θ, ← hm1.tprod_mul hm2]
  refine tprod_congr fun k ↦ ?_
  rw [div_eq_mul_inv]
  congr 5; push_cast; ring

/-- Characteristic function of partition size under `boltzmannMeasure t`:
`E_t[exp(i θ |λ|)] = Z(t)⁻¹ · (e^{-(t - i θ)}; e^{-(t - i θ)})_∞⁻¹` for `t > 0`. -/
theorem integral_exp_I_mul_size_boltzmannMeasure {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    ∫ p : Σ m : ℕ, _root_.Nat.Partition m,
        Complex.exp (Complex.I * (θ : ℂ) * (p.1 : ℂ)) ∂boltzmannMeasure t =
      (boltzmannZ t : ℂ)⁻¹ *
        (TauCeti.qPochhammerInf (Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ))))
          (Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ)))))⁻¹ := by
  have h := integral_exp_weighted_boltzmannMeasure ht (fun k : ℕ ↦ θ * k)
  have hlhs : ∫ p : Σ m : ℕ, _root_.Nat.Partition m,
      Complex.exp (Complex.I * ∑ k ∈ p.2.parts.toFinset,
        ((θ * k : ℝ) : ℂ) * (p.2.parts.count k : ℂ)) ∂boltzmannMeasure t =
      ∫ p : Σ m : ℕ, _root_.Nat.Partition m,
        Complex.exp (Complex.I * (θ : ℂ) * (p.1 : ℂ)) ∂boltzmannMeasure t := by
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only
    congr 1
    have hsum := congrArg (Complex.ofReal : ℝ → ℂ) (sum_toFinset_mul_multiplicity p)
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
      multiplicity_def] at hsum
    rw [← hsum, mul_assoc]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast; ring
  rw [hlhs] at h
  refine h.trans ((tprod_congr fun k ↦ ?_).trans (boltzmannCharFun_eq_boltzmannZ_inv_mul ht θ))
  simp only [Nat.cast_add, Nat.cast_one]

/-- For `t > 0`, `θ ↦ (e^{-(t - i θ)}; e^{-(t - i θ)})_∞⁻¹` is continuous on `ℝ`. -/
theorem continuous_inv_qPochhammerInf_cexp_neg_sub_I_mul {t : ℝ} (ht : 0 < t) :
    Continuous fun θ : ℝ ↦
      (TauCeti.qPochhammerInf (Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ))))
        (Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ)))))⁻¹ := by
  let _ := isProbabilityMeasure_boltzmannMeasure ht
  let Φ : ℝ → (Σ m : ℕ, _root_.Nat.Partition m) → ℂ := fun θ p ↦
    Complex.exp (Complex.I * (θ : ℂ) * (p.1 : ℂ))
  have hcont_int : Continuous fun θ : ℝ ↦ ∫ p, Φ θ p ∂boltzmannMeasure t := by
    refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
      (fun θ ↦ Measurable.of_discrete.aestronglyMeasurable)
      (fun θ ↦ Eventually.of_forall fun p ↦ ?_)
      (integrable_const (1 : ℝ))
      (Eventually.of_forall fun p ↦ by dsimp only [Φ]; fun_prop)
    dsimp only [Φ]
    rw [show Complex.I * (θ : ℂ) * (p.1 : ℂ) = ((θ * (p.1 : ℝ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hZ : (boltzmannZ t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (boltzmannZ_pos ht).ne'
  refine (hcont_int.const_mul (boltzmannZ t : ℂ)).congr fun θ ↦ ?_
  dsimp only [Φ]
  rw [integral_exp_I_mul_size_boltzmannMeasure ht θ, ← mul_assoc, mul_inv_cancel₀ hZ, one_mul]

/-- Circle-method integral formula for `Fintype.card (Nat.Partition n)` over `ℂ` (`t > 0`). -/
theorem card_partition_eq_circle_integral {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (Fintype.card (_root_.Nat.Partition n) : ℂ) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (((t : ℂ) - Complex.I * (θ : ℂ)) * (n : ℂ)) *
          (TauCeti.qPochhammerInf (Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ))))
            (Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ)))))⁻¹ := by
  let _ := isProbabilityMeasure_boltzmannMeasure ht
  have hfour := integral_size_eq_fourier_inversion ht n
    (g := fun _ ↦ (1 : ℂ)) (integrable_const (1 : ℂ))
  have hlhs : ∫ _ in {p : Σ m : ℕ, _root_.Nat.Partition m | p.1 = n}, (1 : ℂ) ∂boltzmannMeasure t =
      (((Fintype.card (_root_.Nat.Partition n) : ℝ) * Real.exp (-t * n) / boltzmannZ t : ℝ) : ℂ)
        := by
    rw [setIntegral_const, Complex.real_smul, mul_one, measureReal_def,
      boltzmannMeasure_size_eq ht n,
      ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _))
        (boltzmannZ_pos ht).le)]
  have hZ : (boltzmannZ t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (boltzmannZ_pos ht).ne'
  have hexp : (Real.exp (-t * n) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hint_eq : ∫ θ in (-Real.pi)..Real.pi,
      Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
        (∫ p : Σ m : ℕ, _root_.Nat.Partition m, (1 : ℂ) *
          Complex.exp (Complex.I * (θ : ℂ) * (p.1 : ℂ)) ∂boltzmannMeasure t) =
      (boltzmannZ t : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (-Complex.I * (θ : ℂ) * (n : ℂ)) *
          (TauCeti.qPochhammerInf (Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ))))
            (Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ)))))⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [one_mul, integral_exp_I_mul_size_boltzmannMeasure ht θ]
    rw [show -Complex.I * (n : ℂ) * (θ : ℂ) = -Complex.I * (θ : ℂ) * (n : ℂ) by ring]
    ring
  rw [hlhs, hint_eq] at hfour
  have hcard : (Fintype.card (_root_.Nat.Partition n) : ℂ) =
      (Real.exp (-t * n) : ℂ)⁻¹ * (boltzmannZ t : ℂ) *
        (((2 * Real.pi : ℝ)⁻¹ : ℂ) * ((boltzmannZ t : ℂ)⁻¹ *
          ∫ θ in (-Real.pi)..Real.pi,
            Complex.exp (-Complex.I * (θ : ℂ) * (n : ℂ)) *
              (TauCeti.qPochhammerInf (Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ))))
                (Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ)))))⁻¹)) := by
    rw [← hfour]
    push_cast
    field_simp [hexp, hZ]
  rw [hcard]
  have hsplit : ((Real.exp (-t * n) : ℂ)⁻¹) = Complex.exp ((t : ℂ) * (n : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_neg]; congr 1; push_cast; ring
  rw [show (Real.exp (-t * n) : ℂ)⁻¹ * (boltzmannZ t : ℂ) *
      (((2 * Real.pi : ℝ)⁻¹ : ℂ) * ((boltzmannZ t : ℂ)⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (-Complex.I * (θ : ℂ) * (n : ℂ)) *
            (TauCeti.qPochhammerInf (Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ))))
              (Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ)))))⁻¹)) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * (((boltzmannZ t : ℂ) * (boltzmannZ t : ℂ)⁻¹) *
        (Complex.exp ((t : ℂ) * (n : ℂ)) * ∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (-Complex.I * (θ : ℂ) * (n : ℂ)) *
            (TauCeti.qPochhammerInf (Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ))))
              (Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ)))))⁻¹)) by
      rw [hsplit]; ring,
    mul_inv_cancel₀ hZ, one_mul, ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- Real circle-method integral formula for `Fintype.card (Nat.Partition n)` (`t > 0`). -/
theorem card_partition_eq_circle_integral_re {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (Fintype.card (_root_.Nat.Partition n) : ℝ) =
      (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
        (Complex.exp (((t : ℂ) - Complex.I * (θ : ℂ)) * (n : ℂ)) *
          (TauCeti.qPochhammerInf (Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ))))
            (Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ)))))⁻¹).re := by
  let f : ℝ → ℂ := fun θ ↦
    Complex.exp (((t : ℂ) - Complex.I * (θ : ℂ)) * (n : ℂ)) *
      (TauCeti.qPochhammerInf (Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ))))
        (Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ)))))⁻¹
  have hf_cont : Continuous f :=
    (by fun_prop : Continuous fun θ : ℝ ↦
      Complex.exp (((t : ℂ) - Complex.I * (θ : ℂ)) * (n : ℂ))).mul
      (continuous_inv_qPochhammerInf_cexp_neg_sub_I_mul ht)
  have hf_int : IntervalIntegrable f volume (-Real.pi) Real.pi :=
    hf_cont.intervalIntegrable _ _
  have hre := congrArg Complex.re (card_partition_eq_circle_integral ht n)
  rw [← Complex.ofReal_natCast, Complex.ofReal_re, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
    ← RCLike.re_eq_complex_re, ← intervalIntegral.intervalIntegral_re hf_int] at hre
  exact hre

/-- Quantitative reciprocal $q$-Pochhammer error bound near `q = 0`:
for `‖q‖ ≤ 1 / 4`, `‖(q; q)_∞⁻¹ - 1‖ ≤ 8 ‖q‖`. -/
theorem norm_inv_qPochhammerInf_sub_one_le {q : ℂ} (hq : ‖q‖ ≤ 1 / 4) :
    ‖(TauCeti.qPochhammerInf q q)⁻¹ - 1‖ ≤ 8 * ‖q‖ := by
  have hq1 : ‖q‖ < 1 := lt_of_le_of_lt hq (by norm_num)
  have h0 : 0 ≤ ‖q‖ := norm_nonneg q
  let p : ℂ := TauCeti.qPochhammerInf q q
  have hp_eq : p = ∏' n : ℕ, (1 - q ^ (n + 1)) := qPochhammerInf_self_eq_tprod_succ hq1
  have hp_diff : ‖p - 1‖ ≤ Real.exp (‖q‖ / (1 - ‖q‖)) - 1 := by
    rw [hp_eq]
    have h := TauCeti.norm_tprod_one_sub_pow_mul_sub_one_le hq1 (1 : ℂ)
    simpa only [mul_one, norm_one] using h
  let y : ℝ := ‖q‖ / (1 - ‖q‖)
  have hy_nonneg : 0 ≤ y := div_nonneg h0 (by linarith)
  have hy_le : y ≤ 1 / 3 := by
    dsimp only [y]
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hy_abs : |y| ≤ 1 := by rw [abs_of_nonneg hy_nonneg]; linarith
  have hexp : Real.exp y - 1 ≤ 2 * y := by
    have h := Real.abs_exp_sub_one_le hy_abs
    rw [abs_of_nonneg hy_nonneg] at h
    exact (le_abs_self _).trans h
  have hy_mul : y ≤ (4 / 3 : ℝ) * ‖q‖ := by
    dsimp only [y]
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hp_bound : ‖p - 1‖ ≤ (8 / 3 : ℝ) * ‖q‖ := hp_diff.trans (hexp.trans (by linarith))
  have hp_small : ‖p - 1‖ ≤ 2 / 3 := hp_bound.trans (by linarith)
  have hp_low : (1 / 3 : ℝ) ≤ ‖p‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) p
    rw [norm_one, norm_sub_rev] at htri
    linarith [hp_small]
  have hp_ne : p ≠ 0 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 hq1
  rw [show p⁻¹ - 1 = (1 - p) / p by field_simp [hp_ne], norm_div, norm_sub_rev]
  calc ‖p - 1‖ / ‖p‖ ≤ ((8 / 3 : ℝ) * ‖q‖) / (1 / 3) :=
        div_le_div₀ (by positivity) hp_bound (by norm_num) hp_low
    _ = 8 * ‖q‖ := by ring

private lemma norm_boltzmannFactor_le_one (t : ℝ) (ht : 0 < t) (θ : ℝ) (k : ℕ) :
    ‖(1 - (Real.exp (-t * (k + 1)) : ℂ)) /
      (1 - (Real.exp (-t * (k + 1)) : ℂ) *
        Complex.exp (Complex.I * (((k + 1 : ℕ) : ℝ) * θ : ℝ)))‖ ≤ 1 := by
  let r : ℝ := Real.exp (-t * (k + 1))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith : -t * (k + 1) < 0)
  let w : ℂ := (r : ℂ) * Complex.exp (Complex.I * (((k + 1 : ℕ) : ℝ) * θ : ℝ))
  have hw_norm : ‖w‖ = r := by
    dsimp only [w]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hden : 1 - r ≤ ‖(1 : ℂ) - w‖ := by
    have h := norm_sub_norm_le (1 : ℂ) w
    rwa [norm_one, hw_norm] at h
  have hnum : ‖(1 - (r : ℂ))‖ = 1 - r := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hr_lt.le)]
  rw [norm_div, hnum]
  exact div_le_one_of_le₀ hden (norm_nonneg _)

private lemma norm_boltzmannFactor_le_exp {t : ℝ} (ht : 0 < t) {k : ℕ}
    (hk : (t * ((k + 1 : ℕ) : ℝ)) ≤ 1) (θ : ℝ) :
    ‖(1 - (Real.exp (-t * (k + 1)) : ℂ)) /
      (1 - (Real.exp (-t * (k + 1)) : ℂ) *
        Complex.exp (Complex.I * (((k + 1 : ℕ) : ℝ) * θ : ℝ)))‖ ≤
      Real.exp (-(1 / 6 : ℝ) * (1 - Real.cos (((k + 1 : ℕ) : ℝ) * θ))) := by
  let r : ℝ := Real.exp (-t * (k + 1))
  let ang : ℝ := ((k + 1 : ℕ) : ℝ) * θ
  let w : ℂ := (r : ℂ) * Complex.exp (Complex.I * (ang : ℂ))
  let f : ℂ := (1 - (r : ℂ)) / ((1 : ℂ) - w)
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith : -t * (k + 1) < 0)
  have hr_ge : (1 / 3 : ℝ) ≤ r := by
    have he : Real.exp (-1) ≤ r := by
      dsimp only [r]
      rw [Real.exp_le_exp]
      push_cast at hk ⊢; linarith
    have h3 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos 1)]
      linarith [Real.exp_one_lt_d9]
    linarith
  have hden_sq : ‖(1 : ℂ) - w‖ ^ 2 = (1 - r) ^ 2 + 2 * r * (1 - Real.cos ang) := by
    have hre : ((1 : ℂ) - w).re = 1 - r * Real.cos ang := by
      simp only [w, sub_re, one_re, mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
    have him : ((1 : ℂ) - w).im = -(r * Real.sin ang) := by
      simp only [w, sub_im, one_im, zero_sub, mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have hcs := Real.cos_sq_add_sin_sq ang
    nlinarith
  have hnum_sq : ‖(1 : ℂ) - (r : ℂ)‖ ^ 2 = (1 - r) ^ 2 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hr_lt.le)]
  have hv_nn : 0 ≤ 1 - Real.cos ang := sub_nonneg.mpr (Real.cos_le_one ang)
  have hv_le : 1 - Real.cos ang ≤ 2 := by linarith [Real.neg_one_le_cos ang]
  have hr1_sq : (1 - r) ^ 2 ≤ 1 := by nlinarith
  have hcos_coef : (2 / 3 : ℝ) * (1 - r) ^ 2 ≤ 2 * r := by
    nlinarith
  have hexp_bound : Real.exp ((1 / 3 : ℝ) * (1 - Real.cos ang)) ≤
      1 + (2 / 3 : ℝ) * (1 - Real.cos ang) := by
    let y : ℝ := (1 / 3 : ℝ) * (1 - Real.cos ang)
    have hy0 : 0 ≤ y := by dsimp only [y]; positivity
    have hy1 : |y| ≤ 1 := by rw [abs_of_nonneg hy0]; dsimp only [y]; linarith
    have h := Real.abs_exp_sub_one_le hy1
    rw [abs_of_nonneg hy0] at h
    have h2 := (le_abs_self _).trans h
    dsimp only [y] at h2; linarith
  have hsq_pos : 0 < (1 - r) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr_lt)
  have hf_sq : ‖f‖ ^ 2 ≤ Real.exp (-(1 / 3 : ℝ) * (1 - Real.cos ang)) := by
    dsimp only [f]
    rw [norm_div, div_pow, hnum_sq, hden_sq,
      show Real.exp (-(1 / 3 : ℝ) * (1 - Real.cos ang)) =
        (Real.exp ((1 / 3 : ℝ) * (1 - Real.cos ang)))⁻¹ by rw [← Real.exp_neg]; congr 1; ring,
      div_le_iff₀ (by positivity)]
    have h1 : (1 - r) ^ 2 * Real.exp ((1 / 3 : ℝ) * (1 - Real.cos ang)) ≤
        (1 - r) ^ 2 * (1 + (2 / 3 : ℝ) * (1 - Real.cos ang)) :=
      mul_le_mul_of_nonneg_left hexp_bound hsq_pos.le
    have h2 : (1 - r) ^ 2 * (1 + (2 / 3 : ℝ) * (1 - Real.cos ang)) ≤
        (1 - r) ^ 2 + 2 * r * (1 - Real.cos ang) := by
      nlinarith [hcos_coef]
    rw [le_inv_mul_iff₀ (Real.exp_pos _)]
    exact (mul_comm _ _).trans_le (h1.trans h2)
  have hsq_eq : (Real.exp (-(1 / 6 : ℝ) * (1 - Real.cos ang))) ^ 2 =
      Real.exp (-(1 / 3 : ℝ) * (1 - Real.cos ang)) := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [← hsq_eq] at hf_sq
  have hsub := le_of_sq_le_sq hf_sq (Real.exp_pos _).le
  simpa only [f, w, r, ang, Nat.cast_add, Nat.cast_one] using hsub

/-- Uniform minor-arc exponential decay for the normalized Boltzmann generating integrand:
there exists an absolute constant `c > 0` such that for all `0 < t ≤ 1` and `|θ| ≤ π`,
`‖Z(t)⁻¹ · (e^{-(t - i θ)}; e^{-(t - i θ)})_∞⁻¹‖ ≤ exp(-c · min(⌊1/t⌋³ θ², ⌊1/t⌋))`. -/
theorem norm_boltzmannZ_inv_mul_inv_qPochhammerInf_le :
    ∃ c : ℝ, 0 < c ∧ ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ θ : ℝ, |θ| ≤ Real.pi →
      ‖(boltzmannZ t : ℂ)⁻¹ *
        (TauCeti.qPochhammerInf (Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ))))
          (Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ)))))⁻¹‖ ≤
        Real.exp (-c * min ((Nat.floor (1 / t) : ℝ) ^ 3 * θ ^ 2) (Nat.floor (1 / t) : ℝ)) := by
  rcases exists_pos_le_sum_one_sub_cos with ⟨c₀, hc₀, hcos⟩
  refine ⟨c₀ / 6, by positivity, fun {t} ht0 ht1 θ hθpi ↦ ?_⟩
  rw [← boltzmannCharFun_eq_boltzmannZ_inv_mul ht0 θ]
  let fac : ℕ → ℂ := fun k ↦
    (1 - (Real.exp (-t * (k + 1)) : ℂ)) /
      (1 - (Real.exp (-t * (k + 1)) : ℂ) *
        Complex.exp (Complex.I * (((θ * (k + 1 : ℕ) : ℝ) : ℂ))))
  have hm : Multipliable fac := by
    simpa [fac, mul_assoc] using multipliable_boltzmannCharFunFactor ht0 (fun k : ℕ ↦ θ * k)
  let K : ℕ := Nat.floor (1 / t)
  have hK1 : 1 ≤ K := (Nat.le_floor_iff (div_nonneg zero_le_one ht0.le)).mpr
    (by simpa using (one_le_div ht0).mpr ht1)
  have hlim : Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range N, ‖fac k‖) atTop (𝓝 ‖∏' k : ℕ, fac k‖) := by
    have h := (hm.hasProd.tendsto_prod_nat).norm
    exact h.congr fun N ↦ norm_prod (Finset.range N) fac
  have hpart : ∀ N : ℕ, K ≤ N →
      ∏ k ∈ Finset.range N, ‖fac k‖ ≤
        Real.exp (-(1 / 6 : ℝ) * ∑ k ∈ Finset.Icc 1 K, (1 - Real.cos ((k : ℝ) * θ))) := by
    intro N hKN
    have hsub : ∏ k ∈ Finset.range N, ‖fac k‖ ≤ ∏ k ∈ Finset.range K, ‖fac k‖ := by
      have hm_le : ∀ k : ℕ, ‖fac k‖ ≤ 1 := fun k ↦ by
        simpa only [fac, Nat.cast_add, Nat.cast_one, mul_comm θ] using
          norm_boltzmannFactor_le_one t ht0 θ k
      have hsplit := Finset.prod_range_mul_prod_Ico (fun k : ℕ ↦ ‖fac k‖) hKN
      have htail : ∏ k ∈ Finset.Ico K N, ‖fac k‖ ≤ 1 :=
        calc ∏ k ∈ Finset.Ico K N, ‖fac k‖ ≤ ∏ _ ∈ Finset.Ico K N, (1 : ℝ) := by
              gcongr; exact hm_le _
          _ = 1 := Finset.prod_const_one
      have hhead_nn : 0 ≤ ∏ k ∈ Finset.range K, ‖fac k‖ :=
        Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
      rw [← hsplit]
      exact mul_le_of_le_one_right hhead_nn htail
    have hKprod : ∏ k ∈ Finset.range K, ‖fac k‖ ≤
        ∏ k ∈ Finset.range K,
          Real.exp (-(1 / 6 : ℝ) * (1 - Real.cos (((k + 1 : ℕ) : ℝ) * θ))) := by
      gcongr with k hk
      have hk_lt : k + 1 ≤ K := Finset.mem_range.mp hk
      have hk_le : t * ((k + 1 : ℕ) : ℝ) ≤ 1 := by
        have hK_le : (K : ℝ) ≤ 1 / t := Nat.floor_le (div_nonneg zero_le_one ht0.le)
        have hkK : ((k + 1 : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hk_lt
        calc t * ((k + 1 : ℕ) : ℝ) ≤ t * (K : ℝ) := mul_le_mul_of_nonneg_left hkK ht0.le
          _ ≤ t * (1 / t) := mul_le_mul_of_nonneg_left hK_le ht0.le
          _ = 1 := mul_one_div_cancel ht0.ne'
      simpa only [fac, Nat.cast_add, Nat.cast_one, mul_comm θ] using
        norm_boltzmannFactor_le_exp ht0 hk_le θ
    have hsum_eq : ∏ k ∈ Finset.range K,
        Real.exp (-(1 / 6 : ℝ) * (1 - Real.cos (((k + 1 : ℕ) : ℝ) * θ))) =
        Real.exp (-(1 / 6 : ℝ) * ∑ k ∈ Finset.Icc 1 K, (1 - Real.cos ((k : ℝ) * θ))) := by
      rw [← Real.exp_sum, ← Finset.mul_sum]
      congr 2
      refine Finset.sum_bij (fun k _ ↦ k + 1)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Finset.mem_range.mp hk⟩)
        (fun _ _ _ _ h ↦ Nat.succ.inj h)
        (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega),
          by rw [Finset.mem_Icc] at hj; omega⟩)
        fun _ _ ↦ rfl
    exact hsub.trans (hKprod.trans_eq hsum_eq)
  have hcos_K := hcos K hK1 θ hθpi
  have hexp_K : Real.exp (-(1 / 6 : ℝ) * ∑ k ∈ Finset.Icc 1 K, (1 - Real.cos ((k : ℝ) * θ))) ≤
      Real.exp (-(c₀ / 6) * min ((K : ℝ) ^ 3 * θ ^ 2) (K : ℝ)) := by
    rw [Real.exp_le_exp]; linarith
  exact (le_of_tendsto hlim (eventually_atTop.mpr ⟨K, hpart⟩)).trans hexp_K

/-! ### Non-Vacuity Witness -/

/-- Non-vacuity witness: evaluating the real circle-method integral formula at `t = 1, n = 1`
recovers `2 * π` (matching `Fintype.card (Nat.Partition 1) = 1`). -/
theorem circleIntegral_partition_one_eq_two_pi :
    ∫ θ in (-Real.pi)..Real.pi,
        (Complex.exp (((1 : ℂ) - Complex.I * (θ : ℂ)) * (1 : ℂ)) *
          (TauCeti.qPochhammerInf (Complex.exp (-((1 : ℂ) - Complex.I * (θ : ℂ))))
            (Complex.exp (-((1 : ℂ) - Complex.I * (θ : ℂ)))))⁻¹).re =
      2 * Real.pi := by
  have h := card_partition_eq_circle_integral_re zero_lt_one 1
  have hcard : Fintype.card (_root_.Nat.Partition 1) = 1 := by simp
  rw [hcard, Nat.cast_one, Nat.cast_one] at h
  have hpi2 : (2 * Real.pi) ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
  have h' := congrArg ((2 * Real.pi) * ·) h.symm
  simpa [← mul_assoc, mul_inv_cancel₀ hpi2] using h'

end PaperLib.Nat.Partition
