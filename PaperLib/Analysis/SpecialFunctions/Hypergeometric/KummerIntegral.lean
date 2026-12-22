module

public import PaperLib.Analysis.SpecialFunctions.ConfluentHypergeometric
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Kummer's Integral Representation for Confluent Hypergeometric Functions

This module establishes Kummer's Euler-type integral representation on $[0, 1]$ for the confluent
hypergeometric function ${}_1\mathrm{F}_1(a + 1; a + b + 2; x)$ with integer parameters
$a, b \in \mathbb{N}$ and real argument $x \in \mathbb{R}$, together with positivity and
moment-ratio monotonicity properties.

## Main declarations

* `SpecialFunctions.integral_Icc_pow_mul_one_sub_pow`: Beta integral evaluation
  $\int_0^1 t^a (1 - t)^b \, dt = \frac{a!\,b!}{(a + b + 1)!}$ for $a, b \in \mathbb{N}$.
* `SpecialFunctions.integral_Icc_pow_mul_one_sub_pow_mul_exp`: Kummer integral formula
  $\int_0^1 t^a (1 - t)^b e^{xt} \, dt = \frac{a!\,b!}{(a + b + 1)!}
  {}_1\mathrm{F}_1(a + 1; a + b + 2; x)$.
* `SpecialFunctions.confluentHypergeometric_nat_succ_eq_integral`: inverted Kummer integral
  representation for ${}_1\mathrm{F}_1(a + 1; a + b + 2; x)$.
* `SpecialFunctions.confluentHypergeometric_nat_succ_pos`: strict positivity
  $0 < {}_1\mathrm{F}_1(a + 1; a + b + 2; x)$ for all $a, b \in \mathbb{N}$ and $x \in \mathbb{R}$.
* `SpecialFunctions.confluentHypergeometric_moment_ratio_iff`,
  `SpecialFunctions.confluentHypergeometric_moment_ratio_lt_iff`,
  `SpecialFunctions.confluentHypergeometric_moment_ratio_gt_iff`: fixed-point and strict
  sign characterizations of the moment ratio
  $\frac{{}_1\mathrm{F}_1(2; 3; x)}{2\,{}_1\mathrm{F}_1(1; 2; x)}$.
* `SpecialFunctions.strictMono_confluentHypergeometric_one_two_ratio` and
  `SpecialFunctions.existsUnique_confluentHypergeometric_one_two_ratio`: strict monotonicity and
  unique solvability of
  $\frac{{}_1\mathrm{F}_1(2; 3; x)}{2\,{}_1\mathrm{F}_1(1; 2; x)} = f$ for $f \in (0, 1)$.

## References

* Damián G. Hernández, Inés Samengo, *Inferring a property of a large system from a small number
  of samples*, arXiv:2112.00671 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology SpecialFunctions

namespace SpecialFunctions

/-! ### Beta integral on $[0, 1]$ -/

/-- Beta integral evaluation for non-negative integer exponents:
$$\int_0^1 t^a (1 - t)^b \, dt = \frac{a!\,b!}{(a + b + 1)!}.$$ -/
theorem integral_Icc_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ t in Set.Icc (0 : ℝ) 1, t ^ a * (1 - t) ^ b =
      ((a.factorial * b.factorial : ℕ) : ℝ) / (((a + b + 1).factorial : ℕ) : ℝ) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, add_zero]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (zero_le_one' ℝ), integral_pow]
    have ha : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have ha1 : ((a : ℝ) + 1) ≠ 0 := by positivity
    have hfac : (((a + 1).factorial : ℕ) : ℝ) = ((a : ℝ) + 1) * (a.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hfac]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero a), sub_zero]
    field_simp [ha, ha1]
  | succ b ih =>
    have hsplit : (fun t : ℝ ↦ t ^ a * (1 - t) ^ (b + 1)) =
        fun t : ℝ ↦ t ^ a * (1 - t) ^ b - t ^ (a + 1) * (1 - t) ^ b := by
      ext t
      ring
    have hint1 : IntegrableOn (fun t : ℝ ↦ t ^ a * (1 - t) ^ b) (Set.Icc (0 : ℝ) 1) :=
      (by fun_prop : Continuous fun t : ℝ ↦ t ^ a * (1 - t) ^ b).integrableOn_Icc
    have hint2 : IntegrableOn (fun t : ℝ ↦ t ^ (a + 1) * (1 - t) ^ b) (Set.Icc (0 : ℝ) 1) :=
      (by fun_prop : Continuous fun t : ℝ ↦ t ^ (a + 1) * (1 - t) ^ b).integrableOn_Icc
    rw [hsplit, MeasureTheory.integral_sub hint1 hint2, ih a, ih (a + 1)]
    have ha : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have hb : (b.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
    have hab : (((a + b + 1).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (a + b + 1))
    have hadd : (a : ℝ) + (b : ℝ) + 2 ≠ 0 := by positivity
    have hfa1 : (((a + 1).factorial : ℕ) : ℝ) = ((a : ℝ) + 1) * (a.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hfb1 : (((b + 1).factorial : ℕ) : ℝ) = ((b : ℝ) + 1) * (b.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hfab1 : (((a + 1 + b + 1).factorial : ℕ) : ℝ) =
        ((a : ℝ) + (b : ℝ) + 2) * (((a + b + 1).factorial : ℕ) : ℝ) := by
      rw [show a + 1 + b + 1 = (a + b + 1) + 1 by omega, Nat.factorial_succ]
      push_cast
      ring
    have hfab2 : (((a + (b + 1) + 1).factorial : ℕ) : ℝ) =
        ((a : ℝ) + (b : ℝ) + 2) * (((a + b + 1).factorial : ℕ) : ℝ) := by
      rw [show a + (b + 1) + 1 = (a + b + 1) + 1 by omega, Nat.factorial_succ]
      push_cast
      ring
    push_cast
    rw [hfa1, hfb1, hfab1, hfab2]
    field_simp [ha, hb, hab, hadd]
    ring

/-! ### Kummer's integral representation and positivity -/

private lemma ascPochhammer_eval_nat_succ_mul_factorial (k n : ℕ) :
    (ascPochhammer ℝ n).eval ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) = ((k + n).factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval]
    have hstep : ((k + (m + 1)).factorial : ℝ) =
        ((k + m).factorial : ℝ) * (((k + 1 : ℕ) : ℝ) + (m : ℝ)) := by
      have hnat : (k + (m + 1)).factorial = (k + m).factorial * (k + 1 + m) := by
        rw [show k + (m + 1) = (k + m) + 1 by omega, Nat.factorial_succ]
        ring
      have hcast : ((k + (m + 1)).factorial : ℝ) = (((k + m).factorial * (k + 1 + m) : ℕ) : ℝ) :=
        congrArg Nat.cast hnat
      rw [hcast]
      push_cast
      ring
    calc
      ((ascPochhammer ℝ m).eval ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + (m : ℝ))) *
          (k.factorial : ℝ)
        = ((ascPochhammer ℝ m).eval ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)) *
            (((k + 1 : ℕ) : ℝ) + (m : ℝ)) := by ring
      _ = ((k + m).factorial : ℝ) * (((k + 1 : ℕ) : ℝ) + (m : ℝ)) := by rw [ih]
      _ = ((k + (m + 1)).factorial : ℝ) := hstep.symm

/-- Kummer's integral identity for ${}_1\mathrm{F}_1(a + 1; a + b + 2; x)$:
$$\int_0^1 t^a (1 - t)^b e^{xt} \, dt
  = \frac{a!\,b!}{(a + b + 1)!}\,{}_1\mathrm{F}_1(a + 1; a + b + 2; x).$$ -/
theorem integral_Icc_pow_mul_one_sub_pow_mul_exp (a b : ℕ) (x : ℝ) :
    ∫ t in Set.Icc (0 : ℝ) 1, t ^ a * (1 - t) ^ b * Real.exp (x * t) =
      (((a.factorial * b.factorial : ℕ) : ℝ) / (((a + b + 1).factorial : ℕ) : ℝ)) *
        ₁F₁ ((a + 1 : ℕ) : ℝ) ((a + b + 2 : ℕ) : ℝ) x := by
  let F : ℕ → ℝ → ℝ := fun m t ↦ t ^ a * (1 - t) ^ b * ((x * t) ^ m / (m.factorial : ℝ))
  have hpoint : (fun t : ℝ ↦ t ^ a * (1 - t) ^ b * Real.exp (x * t)) =
      fun t : ℝ ↦ ∑' m : ℕ, F m t := by
    ext t
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    dsimp only [F]
    rw [← (Real.summable_pow_div_factorial (x * t)).tsum_mul_left]
  have hF_int : ∀ m : ℕ, Integrable (F m) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    intro m
    exact (by fun_prop : Continuous (F m)).integrableOn_Icc
  have hF_sum : Summable fun m : ℕ ↦
      ∫ t, ‖F m t‖ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    refine Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun m ↦ ?_) (Real.summable_pow_div_factorial |x|)
    have hbound : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        ‖F m t‖ ≤ |x| ^ m / (m.factorial : ℝ) := by
      refine ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ ?_
      have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      have h1t_abs : |1 - t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [Real.norm_eq_abs]
      simp only [F, abs_mul, abs_div, abs_pow, Nat.abs_cast]
      calc
        |t| ^ a * |1 - t| ^ b * ((|x| * |t|) ^ m / (m.factorial : ℝ))
          ≤ 1 ^ a * 1 ^ b * ((|x| * 1) ^ m / (m.factorial : ℝ)) := by gcongr
        _ = |x| ^ m / (m.factorial : ℝ) := by ring
    have hconst : Integrable (fun _ : ℝ ↦ |x| ^ m / (m.factorial : ℝ))
        (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    calc
      ∫ t, ‖F m t‖ ∂(volume.restrict (Set.Icc (0 : ℝ) 1))
        ≤ ∫ _, |x| ^ m / (m.factorial : ℝ) ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) :=
          integral_mono_ae (hF_int m).norm hconst hbound
      _ = (|x| ^ m / (m.factorial : ℝ)) * volume.real (Set.Icc (0 : ℝ) 1) := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
      _ = |x| ^ m / (m.factorial : ℝ) := by
          rw [Real.volume_real_Icc_of_le (zero_le_one' ℝ), sub_zero, mul_one]
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  rw [hpoint, ← htsum]
  have hb_ne : ∀ kn : ℕ, (kn : ℝ) ≠ -((a + b + 2 : ℕ) : ℝ) := by
    intro kn h
    have hpos : (0 : ℝ) < (kn : ℝ) + ((a + b + 2 : ℕ) : ℝ) := by positivity
    linarith
  have hsum_hyp := summable_confluentHypergeometric (𝔸 := ℝ)
    ((a + 1 : ℕ) : ℝ) ((a + b + 2 : ℕ) : ℝ) hb_ne x
  simp_rw [smul_eq_mul] at hsum_hyp
  rw [confluentHypergeometric_eq_tsum]
  dsimp only
  simp_rw [smul_eq_mul]
  rw [← hsum_hyp.tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hF_eq : F m = fun t : ℝ ↦ (x ^ m / (m.factorial : ℝ)) * (t ^ (a + m) * (1 - t) ^ b) := by
    ext t
    dsimp only [F]
    rw [mul_pow, pow_add]
    ring
  rw [hF_eq, MeasureTheory.integral_const_mul, integral_Icc_pow_mul_one_sub_pow (a + m) b]
  have hp1 := ascPochhammer_eval_nat_succ_mul_factorial a m
  have hp2 := ascPochhammer_eval_nat_succ_mul_factorial (a + b + 1) m
  have hcast_ab2 : (((a + b + 1 + 1 : ℕ) : ℝ)) = ((a + b + 2 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hcast_ab2] at hp2
  have ha_ne : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  have hab1_ne : (((a + b + 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (a + b + 1))
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hidx : a + m + b + 1 = a + b + 1 + m := by omega
  have hcoeff :
      confluentHypergeometricCoefficient ((a + 1 : ℕ) : ℝ) ((a + b + 2 : ℕ) : ℝ) m =
        ((m.factorial : ℝ)⁻¹) * (ascPochhammer ℝ m).eval ((a + 1 : ℕ) : ℝ) *
          ((ascPochhammer ℝ m).eval ((a + b + 2 : ℕ) : ℝ))⁻¹ := rfl
  rw [hidx, hcoeff]
  push_cast
  have hp1_eq : (ascPochhammer ℝ m).eval ((a + 1 : ℕ) : ℝ) =
      ((a + m).factorial : ℝ) / (a.factorial : ℝ) := by
    rw [eq_div_iff ha_ne]
    exact_mod_cast hp1
  have hp2_eq : (ascPochhammer ℝ m).eval ((a + b + 2 : ℕ) : ℝ) =
      (((a + b + 1 + m).factorial : ℕ) : ℝ) / (((a + b + 1).factorial : ℕ) : ℝ) := by
    rw [eq_div_iff hab1_ne]
    exact_mod_cast hp2
  push_cast at hp1_eq hp2_eq
  rw [hp1_eq, hp2_eq]
  have hab1m_ne : (((a + b + 1 + m).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (a + b + 1 + m))
  field_simp [ha_ne, hab1_ne, hm_ne, hab1m_ne]

/-- Kummer's integral representation for ${}_1\mathrm{F}_1(a + 1; a + b + 2; x)$ on $[0, 1]$:
$${}_1\mathrm{F}_1(a + 1; a + b + 2; x)
  = \frac{(a + b + 1)!}{a!\,b!} \int_0^1 t^a (1 - t)^b e^{xt} \, dt.$$ -/
theorem confluentHypergeometric_nat_succ_eq_integral (a b : ℕ) (x : ℝ) :
    ₁F₁ ((a + 1 : ℕ) : ℝ) ((a + b + 2 : ℕ) : ℝ) x =
      ((((a + b + 1).factorial : ℕ) : ℝ) / ((a.factorial * b.factorial : ℕ) : ℝ)) *
        ∫ t in Set.Icc (0 : ℝ) 1, t ^ a * (1 - t) ^ b * Real.exp (x * t) := by
  have hint := integral_Icc_pow_mul_one_sub_pow_mul_exp a b x
  have hab : ((a.factorial * b.factorial : ℕ) : ℝ) ≠ 0 := by
    push_cast
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b))
  have hab1 : (((a + b + 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (a + b + 1))
  rw [hint]
  field_simp [hab, hab1]

private lemma integral_Icc_pos_of_continuous {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g t)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1) (hg_pos : 0 < g t₀) :
    0 < ∫ t in Set.Icc (0 : ℝ) 1, g t := by
  have hae : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] g :=
    ae_restrict_of_forall_mem measurableSet_Icc hg_nonneg
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hae hg_cont.integrableOn_Icc]
  have hopen : IsOpen ({t : ℝ | 0 < g t} ∩ Set.Ioo (0 : ℝ) 1) :=
    (isOpen_lt continuous_const hg_cont).inter isOpen_Ioo
  have hpos_meas : 0 < volume ({t : ℝ | 0 < g t} ∩ Set.Ioo (0 : ℝ) 1) :=
    hopen.measure_pos volume ⟨t₀, hg_pos, ht₀⟩
  have hsub : {t : ℝ | 0 < g t} ∩ Set.Ioo (0 : ℝ) 1 ⊆
      Function.support g ∩ Set.Icc (0 : ℝ) 1 := by
    intro t ht
    exact ⟨ne_of_gt ht.1, Ioo_subset_Icc_self ht.2⟩
  exact hpos_meas.trans_le (measure_mono hsub)

/-- For all $a, b \in \mathbb{N}$ and $x \in \mathbb{R}$,
$0 < {}_1\mathrm{F}_1(a + 1; a + b + 2; x)$. -/
theorem confluentHypergeometric_nat_succ_pos (a b : ℕ) (x : ℝ) :
    0 < ₁F₁ ((a + 1 : ℕ) : ℝ) ((a + b + 2 : ℕ) : ℝ) x := by
  rw [confluentHypergeometric_nat_succ_eq_integral a b x]
  have hpref : (0 : ℝ) < (((a + b + 1).factorial : ℕ) : ℝ) /
      ((a.factorial * b.factorial : ℕ) : ℝ) := by positivity
  refine mul_pos hpref ?_
  refine integral_Icc_pos_of_continuous (by fun_prop) (fun t ht ↦ ?_)
    ((1 : ℝ) / 2) ⟨by norm_num, by norm_num⟩ (by positivity)
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  exact mul_nonneg (mul_nonneg (pow_nonneg ht.1 a) (pow_nonneg h1t b)) (Real.exp_pos _).le

/-! ### Moment ratio characterization and unique solvability -/

private noncomputable def expMoment (m : ℕ) (x : ℝ) : ℝ :=
  ∫ t in Set.Icc (0 : ℝ) 1, t ^ m * Real.exp (x * t)

private lemma confluentHypergeometric_one_two_eq (x : ℝ) :
    ₁F₁ (1 : ℝ) (2 : ℝ) x = expMoment 0 x := by
  have h := confluentHypergeometric_nat_succ_eq_integral 0 0 x
  norm_num at h
  simpa [expMoment] using h

private lemma confluentHypergeometric_two_three_eq (x : ℝ) :
    ₁F₁ (2 : ℝ) (3 : ℝ) x = 2 * expMoment 1 x := by
  have h := confluentHypergeometric_nat_succ_eq_integral 1 0 x
  norm_num at h
  simpa [expMoment] using h

private lemma confluentHypergeometric_one_three_eq (x : ℝ) :
    ₁F₁ (1 : ℝ) (3 : ℝ) x = 2 * (expMoment 0 x - expMoment 1 x) := by
  have h := confluentHypergeometric_nat_succ_eq_integral 0 1 x
  norm_num at h
  have hsplit : (fun t : ℝ ↦ (1 - t) * Real.exp (x * t)) =
      fun t : ℝ ↦ t ^ 0 * Real.exp (x * t) - t ^ 1 * Real.exp (x * t) := by
    ext t
    ring
  have hint0 : IntegrableOn (fun t : ℝ ↦ t ^ 0 * Real.exp (x * t)) (Set.Icc (0 : ℝ) 1) :=
    (by fun_prop : Continuous fun t : ℝ ↦ t ^ 0 * Real.exp (x * t)).integrableOn_Icc
  have hint1 : IntegrableOn (fun t : ℝ ↦ t ^ 1 * Real.exp (x * t)) (Set.Icc (0 : ℝ) 1) :=
    (by fun_prop : Continuous fun t : ℝ ↦ t ^ 1 * Real.exp (x * t)).integrableOn_Icc
  rw [h, hsplit, MeasureTheory.integral_sub hint0 hint1]
  rfl

private lemma confluentHypergeometric_two_four_eq (x : ℝ) :
    ₁F₁ (2 : ℝ) (4 : ℝ) x = 6 * (expMoment 1 x - expMoment 2 x) := by
  have h := confluentHypergeometric_nat_succ_eq_integral 1 1 x
  norm_num at h
  have hsplit : (fun t : ℝ ↦ t * (1 - t) * Real.exp (x * t)) =
      fun t : ℝ ↦ t ^ 1 * Real.exp (x * t) - t ^ 2 * Real.exp (x * t) := by
    ext t
    ring
  have hint1 : IntegrableOn (fun t : ℝ ↦ t ^ 1 * Real.exp (x * t)) (Set.Icc (0 : ℝ) 1) :=
    (by fun_prop : Continuous fun t : ℝ ↦ t ^ 1 * Real.exp (x * t)).integrableOn_Icc
  have hint2 : IntegrableOn (fun t : ℝ ↦ t ^ 2 * Real.exp (x * t)) (Set.Icc (0 : ℝ) 1) :=
    (by fun_prop : Continuous fun t : ℝ ↦ t ^ 2 * Real.exp (x * t)).integrableOn_Icc
  rw [h, hsplit, MeasureTheory.integral_sub hint1 hint2]
  rfl

private lemma confluentHypergeometric_three_four_eq (x : ℝ) :
    ₁F₁ (3 : ℝ) (4 : ℝ) x = 3 * expMoment 2 x := by
  have h := confluentHypergeometric_nat_succ_eq_integral 2 0 x
  norm_num at h
  simpa [expMoment] using h

private lemma expMoment_zero_pos (x : ℝ) : 0 < expMoment 0 x := by
  rw [← confluentHypergeometric_one_two_eq]
  have h := confluentHypergeometric_nat_succ_pos 0 0 x
  norm_num at h
  exact h

private lemma expMoment_one_pos (x : ℝ) : 0 < expMoment 1 x := by
  have h := confluentHypergeometric_nat_succ_pos 1 0 x
  norm_num [confluentHypergeometric_two_three_eq] at h
  linarith

private lemma expMoment_zero_sub_one_pos (x : ℝ) : 0 < expMoment 0 x - expMoment 1 x := by
  have h := confluentHypergeometric_nat_succ_pos 0 1 x
  norm_num [confluentHypergeometric_one_three_eq] at h
  linarith

private lemma expMoment_det_pos (x : ℝ) :
    0 < expMoment 0 x * expMoment 2 x - expMoment 1 x ^ 2 := by
  have hI0 : 0 < expMoment 0 x := expMoment_zero_pos x
  let c : ℝ := expMoment 1 x / expMoment 0 x
  have ht0 : ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1, t₀ ≠ c := by
    by_cases h : c = 1 / 3
    · exact ⟨2 / 3, ⟨by norm_num, by norm_num⟩, by rw [h]; norm_num⟩
    · exact ⟨1 / 3, ⟨by norm_num, by norm_num⟩, Ne.symm h⟩
  obtain ⟨t₀, ht₀, hne⟩ := ht0
  have hpos_int : 0 < ∫ t in Set.Icc (0 : ℝ) 1, (t - c) ^ 2 * Real.exp (x * t) := by
    refine integral_Icc_pos_of_continuous (by fun_prop)
      (fun t _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) t₀ ht₀ ?_
    exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (Real.exp_pos _)
  have hsplit : (fun t : ℝ ↦ (t - c) ^ 2 * Real.exp (x * t)) =
      fun t : ℝ ↦ (t ^ 2 * Real.exp (x * t) - (2 * c) * (t ^ 1 * Real.exp (x * t))) +
        c ^ 2 * (t ^ 0 * Real.exp (x * t)) := by
    ext t
    ring
  have hint0 : IntegrableOn (fun t : ℝ ↦ t ^ 0 * Real.exp (x * t)) (Set.Icc (0 : ℝ) 1) :=
    (by fun_prop : Continuous fun t : ℝ ↦ t ^ 0 * Real.exp (x * t)).integrableOn_Icc
  have hint1 : IntegrableOn (fun t : ℝ ↦ t ^ 1 * Real.exp (x * t)) (Set.Icc (0 : ℝ) 1) :=
    (by fun_prop : Continuous fun t : ℝ ↦ t ^ 1 * Real.exp (x * t)).integrableOn_Icc
  have hint2 : IntegrableOn (fun t : ℝ ↦ t ^ 2 * Real.exp (x * t)) (Set.Icc (0 : ℝ) 1) :=
    (by fun_prop : Continuous fun t : ℝ ↦ t ^ 2 * Real.exp (x * t)).integrableOn_Icc
  have hadd := MeasureTheory.integral_add (hint2.sub (hint1.const_mul (2 * c)))
    (hint0.const_mul (c ^ 2))
  have hsub := MeasureTheory.integral_sub hint2 (hint1.const_mul (2 * c))
  dsimp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
  rw [hsplit, hadd, hsub, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul] at hpos_int
  change 0 < (expMoment 2 x - 2 * c * expMoment 1 x) + c ^ 2 * expMoment 0 x at hpos_int
  have hid : (expMoment 2 x - 2 * c * expMoment 1 x) + c ^ 2 * expMoment 0 x =
      (expMoment 0 x * expMoment 2 x - expMoment 1 x ^ 2) / expMoment 0 x := by
    dsimp only [c]
    field_simp [hI0.ne']
    ring
  rw [hid, div_pos_iff_of_pos_right hI0] at hpos_int
  exact hpos_int

/-- Fixed-point characterization of the confluent hypergeometric moment ratio:
$$(1 - f)\frac{{}_1\mathrm{F}_1(2; 4; x)}{3\,{}_1\mathrm{F}_1(1; 3; x)}
  + f\,\frac{2\,{}_1\mathrm{F}_1(3; 4; x)}{3\,{}_1\mathrm{F}_1(2; 3; x)}
  = \frac{{}_1\mathrm{F}_1(2; 3; x)}{2\,{}_1\mathrm{F}_1(1; 2; x)}
  \iff \frac{{}_1\mathrm{F}_1(2; 3; x)}{2\,{}_1\mathrm{F}_1(1; 2; x)} = f.$$ -/
theorem confluentHypergeometric_moment_ratio_iff (f x : ℝ) :
    (1 - f) * (₁F₁ (2 : ℝ) (4 : ℝ) x / (3 * ₁F₁ (1 : ℝ) (3 : ℝ) x)) +
      f * (2 * ₁F₁ (3 : ℝ) (4 : ℝ) x / (3 * ₁F₁ (2 : ℝ) (3 : ℝ) x)) =
      ₁F₁ (2 : ℝ) (3 : ℝ) x / (2 * ₁F₁ (1 : ℝ) (2 : ℝ) x) ↔
      ₁F₁ (2 : ℝ) (3 : ℝ) x / (2 * ₁F₁ (1 : ℝ) (2 : ℝ) x) = f := by
  rw [confluentHypergeometric_one_two_eq, confluentHypergeometric_two_three_eq,
    confluentHypergeometric_one_three_eq, confluentHypergeometric_two_four_eq,
    confluentHypergeometric_three_four_eq]
  have hI0 : expMoment 0 x ≠ 0 := (expMoment_zero_pos x).ne'
  have hI1 : expMoment 1 x ≠ 0 := (expMoment_one_pos x).ne'
  have hI01 : expMoment 0 x - expMoment 1 x ≠ 0 := (expMoment_zero_sub_one_pos x).ne'
  have hdet : expMoment 0 x * expMoment 2 x - expMoment 1 x ^ 2 ≠ 0 := (expMoment_det_pos x).ne'
  have hdiff : (1 - f) * (6 * (expMoment 1 x - expMoment 2 x) /
      (3 * (2 * (expMoment 0 x - expMoment 1 x)))) +
      f * (2 * (3 * expMoment 2 x) / (3 * (2 * expMoment 1 x))) -
      2 * expMoment 1 x / (2 * expMoment 0 x) =
      ((f * expMoment 0 x - expMoment 1 x) *
        (expMoment 0 x * expMoment 2 x - expMoment 1 x ^ 2)) /
      (expMoment 0 x * expMoment 1 x * (expMoment 0 x - expMoment 1 x)) := by
    field_simp [hI0, hI1, hI01]
    ring
  rw [← sub_eq_zero, hdiff, div_eq_zero_iff]
  have hden : expMoment 0 x * expMoment 1 x * (expMoment 0 x - expMoment 1 x) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hI0 hI1) hI01
  simp only [hden, or_false, mul_eq_zero, hdet]
  constructor
  · intro h
    have hlin : f * expMoment 0 x - expMoment 1 x = 0 := h
    field_simp [hI0]
    linarith
  · intro h
    have h1 : expMoment 1 x = f * expMoment 0 x := by
      field_simp [hI0] at h
      linarith
    linarith

private lemma confluentHypergeometric_moment_ratio_sub_eq (f x : ℝ) :
    (1 - f) * (₁F₁ (2 : ℝ) (4 : ℝ) x / (3 * ₁F₁ (1 : ℝ) (3 : ℝ) x)) +
      f * (2 * ₁F₁ (3 : ℝ) (4 : ℝ) x / (3 * ₁F₁ (2 : ℝ) (3 : ℝ) x)) -
      ₁F₁ (2 : ℝ) (3 : ℝ) x / (2 * ₁F₁ (1 : ℝ) (2 : ℝ) x) =
      ((f - ₁F₁ (2 : ℝ) (3 : ℝ) x / (2 * ₁F₁ (1 : ℝ) (2 : ℝ) x)) *
        (expMoment 0 x * expMoment 2 x - expMoment 1 x ^ 2)) /
      (expMoment 1 x * (expMoment 0 x - expMoment 1 x)) := by
  rw [confluentHypergeometric_one_two_eq, confluentHypergeometric_two_three_eq,
    confluentHypergeometric_one_three_eq, confluentHypergeometric_two_four_eq,
    confluentHypergeometric_three_four_eq]
  have hI0 : expMoment 0 x ≠ 0 := (expMoment_zero_pos x).ne'
  have hI1 : expMoment 1 x ≠ 0 := (expMoment_one_pos x).ne'
  have hI01 : expMoment 0 x - expMoment 1 x ≠ 0 := (expMoment_zero_sub_one_pos x).ne'
  field_simp [hI0, hI1, hI01]
  ring

/-- Strict lower-comparison characterization of the confluent hypergeometric moment ratio:
$$\frac{{}_1\mathrm{F}_1(2; 3; x)}{2\,{}_1\mathrm{F}_1(1; 2; x)}
  < (1 - f)\frac{{}_1\mathrm{F}_1(2; 4; x)}{3\,{}_1\mathrm{F}_1(1; 3; x)}
    + f\,\frac{2\,{}_1\mathrm{F}_1(3; 4; x)}{3\,{}_1\mathrm{F}_1(2; 3; x)}
  \iff \frac{{}_1\mathrm{F}_1(2; 3; x)}{2\,{}_1\mathrm{F}_1(1; 2; x)} < f.$$ -/
theorem confluentHypergeometric_moment_ratio_lt_iff (f x : ℝ) :
    ₁F₁ (2 : ℝ) (3 : ℝ) x / (2 * ₁F₁ (1 : ℝ) (2 : ℝ) x) <
      (1 - f) * (₁F₁ (2 : ℝ) (4 : ℝ) x / (3 * ₁F₁ (1 : ℝ) (3 : ℝ) x)) +
        f * (2 * ₁F₁ (3 : ℝ) (4 : ℝ) x / (3 * ₁F₁ (2 : ℝ) (3 : ℝ) x)) ↔
      ₁F₁ (2 : ℝ) (3 : ℝ) x / (2 * ₁F₁ (1 : ℝ) (2 : ℝ) x) < f := by
  rw [← sub_pos, confluentHypergeometric_moment_ratio_sub_eq]
  have hden : 0 < expMoment 1 x * (expMoment 0 x - expMoment 1 x) :=
    mul_pos (expMoment_one_pos x) (expMoment_zero_sub_one_pos x)
  have hdet : 0 < expMoment 0 x * expMoment 2 x - expMoment 1 x ^ 2 := expMoment_det_pos x
  rw [div_pos_iff_of_pos_right hden, mul_pos_iff_of_pos_right hdet, sub_pos]

/-- Strict upper-comparison characterization of the confluent hypergeometric moment ratio:
$$(1 - f)\frac{{}_1\mathrm{F}_1(2; 4; x)}{3\,{}_1\mathrm{F}_1(1; 3; x)}
  + f\,\frac{2\,{}_1\mathrm{F}_1(3; 4; x)}{3\,{}_1\mathrm{F}_1(2; 3; x)}
  < \frac{{}_1\mathrm{F}_1(2; 3; x)}{2\,{}_1\mathrm{F}_1(1; 2; x)}
  \iff f < \frac{{}_1\mathrm{F}_1(2; 3; x)}{2\,{}_1\mathrm{F}_1(1; 2; x)}.$$ -/
theorem confluentHypergeometric_moment_ratio_gt_iff (f x : ℝ) :
    (1 - f) * (₁F₁ (2 : ℝ) (4 : ℝ) x / (3 * ₁F₁ (1 : ℝ) (3 : ℝ) x)) +
      f * (2 * ₁F₁ (3 : ℝ) (4 : ℝ) x / (3 * ₁F₁ (2 : ℝ) (3 : ℝ) x)) <
      ₁F₁ (2 : ℝ) (3 : ℝ) x / (2 * ₁F₁ (1 : ℝ) (2 : ℝ) x) ↔
      f < ₁F₁ (2 : ℝ) (3 : ℝ) x / (2 * ₁F₁ (1 : ℝ) (2 : ℝ) x) := by
  rw [← sub_neg, confluentHypergeometric_moment_ratio_sub_eq]
  have hden : 0 < expMoment 1 x * (expMoment 0 x - expMoment 1 x) :=
    mul_pos (expMoment_one_pos x) (expMoment_zero_sub_one_pos x)
  have hdet : 0 < expMoment 0 x * expMoment 2 x - expMoment 1 x ^ 2 := expMoment_det_pos x
  rw [← neg_pos, ← neg_div, div_pos_iff_of_pos_right hden, neg_mul_eq_neg_mul,
    mul_pos_iff_of_pos_right hdet, neg_pos, sub_neg]

private lemma hasDerivAt_expMoment (m : ℕ) (x₀ : ℝ) :
    HasDerivAt (expMoment m) (expMoment (m + 1) x₀) x₀ := by
  let F : ℝ → ℝ → ℝ := fun x t ↦ t ^ m * Real.exp (x * t)
  let F' : ℝ → ℝ → ℝ := fun x t ↦ t ^ (m + 1) * Real.exp (x * t)
  have hF_meas : ∀ᶠ x in 𝓝 x₀,
      AEStronglyMeasurable (F x) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    Eventually.of_forall fun x ↦ (by fun_prop : Continuous (F x)).aestronglyMeasurable
  have hF_int : Integrable (F x₀) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (by fun_prop : Continuous (F x₀)).integrableOn_Icc
  have hF'_meas : AEStronglyMeasurable (F' x₀) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (by fun_prop : Continuous (F' x₀)).aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      ∀ x ∈ Metric.ball x₀ 1, ‖F' x t‖ ≤ Real.exp (|x₀| + 1) := by
    refine ae_restrict_of_forall_mem measurableSet_Icc fun t ht x hx ↦ ?_
    have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    have hx_abs : |x| ≤ |x₀| + 1 := by
      have hdist : |x - x₀| < 1 := Metric.mem_ball.mp hx
      linarith [abs_sub_abs_le_abs_sub x x₀]
    have hxt : x * t ≤ |x₀| + 1 := by
      calc
        x * t ≤ |x * t| := le_abs_self _
        _ = |x| * |t| := abs_mul x t
        _ ≤ (|x₀| + 1) * 1 := by gcongr
        _ = |x₀| + 1 := mul_one _
    rw [Real.norm_eq_abs]
    simp only [F', abs_mul, abs_pow, Real.abs_exp]
    calc
      |t| ^ (m + 1) * Real.exp (x * t)
        ≤ 1 ^ (m + 1) * Real.exp (|x₀| + 1) := by gcongr
      _ = Real.exp (|x₀| + 1) := by ring
  have hbound_int : Integrable (fun _ : ℝ ↦ Real.exp (|x₀| + 1))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have h_diff : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      ∀ x ∈ Metric.ball x₀ 1, HasDerivAt (fun x ↦ F x t) (F' x t) x := by
    refine ae_restrict_of_forall_mem measurableSet_Icc fun t _ x _ ↦ ?_
    have h1 : HasDerivAt (fun x ↦ x * t) t x := by
      simpa using (hasDerivAt_id x).mul_const t
    have h2 : HasDerivAt (fun x ↦ t ^ m * Real.exp (x * t))
        (t ^ m * (Real.exp (x * t) * t)) x :=
      h1.exp.const_mul (t ^ m)
    convert h2 using 1
    dsimp only [F']
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x₀ zero_lt_one)
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2

private lemma expMoment_ratio_neg (x : ℝ) :
    expMoment 1 (-x) / expMoment 0 (-x) = 1 - expMoment 1 x / expMoment 0 x := by
  have h0 : expMoment 0 (-x) = Real.exp (-x) * expMoment 0 x := by
    simp only [expMoment, pow_zero, one_mul]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ Real.exp ((-x) * t)) (a := (0 : ℝ)) (b := 1) 1
    rw [sub_self, sub_zero] at hcomp
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (zero_le_one' ℝ), ← hcomp]
    have hfun : (fun t : ℝ ↦ Real.exp ((-x) * (1 - t))) =
        fun t : ℝ ↦ Real.exp (-x) * Real.exp (x * t) := by
      ext t
      rw [← Real.exp_add]
      ring_nf
    rw [hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (zero_le_one' ℝ),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  have h1 : expMoment 1 (-x) = Real.exp (-x) * (expMoment 0 x - expMoment 1 x) := by
    simp only [expMoment, pow_one, pow_zero, one_mul]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ t * Real.exp ((-x) * t)) (a := (0 : ℝ)) (b := 1) 1
    rw [sub_self, sub_zero] at hcomp
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (zero_le_one' ℝ), ← hcomp]
    have hfun : (fun t : ℝ ↦ (1 - t) * Real.exp ((-x) * (1 - t))) =
        fun t : ℝ ↦ Real.exp (-x) * (Real.exp (x * t) - t * Real.exp (x * t)) := by
      ext t
      have hexp : Real.exp ((-x) * (1 - t)) = Real.exp (-x) * Real.exp (x * t) := by
        rw [← Real.exp_add]
        ring_nf
      rw [hexp]
      ring
    rw [hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (zero_le_one' ℝ),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hint0 : IntegrableOn (fun t : ℝ ↦ Real.exp (x * t)) (Set.Icc (0 : ℝ) 1) :=
      (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (x * t)).integrableOn_Icc
    have hint1 : IntegrableOn (fun t : ℝ ↦ t * Real.exp (x * t)) (Set.Icc (0 : ℝ) 1) :=
      (by fun_prop : Continuous fun t : ℝ ↦ t * Real.exp (x * t)).integrableOn_Icc
    rw [MeasureTheory.integral_sub hint0 hint1]
  have hexp_ne : Real.exp (-x) ≠ 0 := (Real.exp_pos (-x)).ne'
  have hI0_ne : expMoment 0 x ≠ 0 := (expMoment_zero_pos x).ne'
  rw [h1, h0]
  field_simp [hexp_ne, hI0_ne]

private lemma exists_lt_expMoment_ratio {c : ℝ} (hc : c < 1) :
    ∃ x : ℝ, c < expMoment 1 x / expMoment 0 x := by
  let a : ℝ := (max c 0 + 1) / 2
  let b : ℝ := (a + 1) / 2
  have ha_def : a = (max c 0 + 1) / 2 := rfl
  have hb_def : b = (a + 1) / 2 := rfl
  have hmax : max c 0 < 1 := max_lt hc zero_lt_one
  have h0m : 0 ≤ max c 0 := le_max_right c 0
  have hcm : c ≤ max c 0 := le_max_left c 0
  have ha0 : 0 < a := by linarith
  have hca : c < a := by linarith
  have hab : a < b := by linarith
  have hb1 : b < 1 := by linarith
  have hcoeff : 0 < (1 - b) * (b - c) := mul_pos (sub_pos.mpr hb1) (sub_pos.mpr (hca.trans hab))
  have htend : Tendsto (fun x : ℝ ↦ (1 - b) * (b - c) * Real.exp (x * (b - a)))
      atTop atTop :=
    Tendsto.const_mul_atTop hcoeff
      (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const (sub_pos.mpr hab)))
  obtain ⟨x, hx⟩ := eventually_atTop.mp (htend.eventually_gt_atTop (|c| + 1))
  have hx_self : |c| + 1 < (1 - b) * (b - c) * Real.exp (x * (b - a)) := hx x le_rfl
  refine ⟨x, ?_⟩
  have hI0 : 0 < expMoment 0 x := expMoment_zero_pos x
  rw [lt_div_iff₀ hI0, ← sub_pos]
  have hsub_eq : expMoment 1 x - c * expMoment 0 x =
      ∫ t in (0 : ℝ)..1, (t - c) * Real.exp (x * t) := by
    simp only [expMoment, pow_one, pow_zero, one_mul]
    have hint1 : IntegrableOn (fun t : ℝ ↦ t * Real.exp (x * t)) (Set.Icc (0 : ℝ) 1) :=
      (by fun_prop : Continuous fun t : ℝ ↦ t * Real.exp (x * t)).integrableOn_Icc
    have hint0 : IntegrableOn (fun t : ℝ ↦ Real.exp (x * t)) (Set.Icc (0 : ℝ) 1) :=
      (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (x * t)).integrableOn_Icc
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_sub hint1 (hint0.const_mul c),
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  rw [hsub_eq]
  have hint : ∀ u v : ℝ,
      IntervalIntegrable (fun t : ℝ ↦ (t - c) * Real.exp (x * t)) volume u v :=
    fun u v ↦ (by fun_prop : Continuous fun t : ℝ ↦ (t - c) * Real.exp (x * t)).intervalIntegrable
      u v
  have hadj1 : ∫ t in (0 : ℝ)..1, (t - c) * Real.exp (x * t) =
      (∫ t in (0 : ℝ)..a, (t - c) * Real.exp (x * t)) +
        ∫ t in a..1, (t - c) * Real.exp (x * t) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint 0 a) (hint a 1)).symm
  have hadj2 : ∫ t in a..1, (t - c) * Real.exp (x * t) =
      (∫ t in a..b, (t - c) * Real.exp (x * t)) +
        ∫ t in b..1, (t - c) * Real.exp (x * t) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint a b) (hint b 1)).symm
  have hx_pos : 0 < x := by
    by_contra hxle
    push Not at hxle
    have h1 : Real.exp (x * (b - a)) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg hxle (sub_pos.mpr hab).le)
    have h2 : (1 - b) * (b - c) < |c| + 1 := by
      have h1b : 1 - b < 1 := by linarith
      have hbc : b - c < |c| + 1 := by linarith [neg_le_abs c]
      calc
        (1 - b) * (b - c) < 1 * (b - c) :=
          mul_lt_mul_of_pos_right h1b (sub_pos.mpr (hca.trans hab))
        _ = b - c := one_mul _
        _ < |c| + 1 := hbc
    have h3 : (1 - b) * (b - c) * Real.exp (x * (b - a)) ≤ (1 - b) * (b - c) :=
      mul_le_of_le_one_right hcoeff.le h1
    linarith
  have hp1 : -(|c| + 1) * Real.exp (x * a) ≤
      ∫ t in (0 : ℝ)..a, (t - c) * Real.exp (x * t) := by
    have hmono : ∫ _ in (0 : ℝ)..a, -(|c| + 1) * Real.exp (x * a) ≤
        ∫ t in (0 : ℝ)..a, (t - c) * Real.exp (x * t) := by
      refine intervalIntegral.integral_mono_on ha0.le
        intervalIntegrable_const (hint 0 a) fun t ht ↦ ?_
      have htc : -(|c| + 1) ≤ t - c := by
        have ht0 : 0 ≤ t := ht.1
        linarith [le_abs_self c]
      have hexp : Real.exp (x * t) ≤ Real.exp (x * a) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hx_pos.le)
      calc
        -(|c| + 1) * Real.exp (x * a)
          ≤ -(|c| + 1) * Real.exp (x * t) :=
            mul_le_mul_of_nonpos_left hexp (by linarith [abs_nonneg c])
        _ ≤ (t - c) * Real.exp (x * t) :=
            mul_le_mul_of_nonneg_right htc (Real.exp_pos _).le
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    have ha1 : a ≤ 1 := hab.le.trans hb1.le
    have hneg : -(|c| + 1) * Real.exp (x * a) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [abs_nonneg c]) (Real.exp_pos _).le
    calc
      -(|c| + 1) * Real.exp (x * a)
        = 1 * (-(|c| + 1) * Real.exp (x * a)) := (one_mul _).symm
      _ ≤ a * (-(|c| + 1) * Real.exp (x * a)) :=
          mul_le_mul_of_nonpos_right ha1 hneg
      _ ≤ ∫ t in (0 : ℝ)..a, (t - c) * Real.exp (x * t) := hmono
  have hp2 : 0 ≤ ∫ t in a..b, (t - c) * Real.exp (x * t) := by
    refine intervalIntegral.integral_nonneg hab.le fun t ht ↦ ?_
    exact mul_nonneg (by linarith [ht.1, hca]) (Real.exp_pos _).le
  have hp3 : (1 - b) * (b - c) * Real.exp (x * b) ≤
      ∫ t in b..1, (t - c) * Real.exp (x * t) := by
    have hmono : ∫ _ in b..1, (b - c) * Real.exp (x * b) ≤
        ∫ t in b..1, (t - c) * Real.exp (x * t) := by
      refine intervalIntegral.integral_mono_on hb1.le
        intervalIntegrable_const (hint b 1) fun t ht ↦ ?_
      have htc : b - c ≤ t - c := sub_le_sub_right ht.1 c
      have hexp : Real.exp (x * b) ≤ Real.exp (x * t) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.1 hx_pos.le)
      calc
        (b - c) * Real.exp (x * b)
          ≤ (t - c) * Real.exp (x * b) :=
            mul_le_mul_of_nonneg_right htc (Real.exp_pos _).le
        _ ≤ (t - c) * Real.exp (x * t) :=
            mul_le_mul_of_nonneg_left hexp (by linarith [ht.1, hca, hab])
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    simpa [mul_assoc] using hmono
  have hexp_split : Real.exp (x * b) = Real.exp (x * a) * Real.exp (x * (b - a)) := by
    rw [← Real.exp_add]
    ring_nf
  have hcomb : 0 < (1 - b) * (b - c) * Real.exp (x * b) - (|c| + 1) * Real.exp (x * a) := by
    rw [hexp_split]
    have hfac : (1 - b) * (b - c) * (Real.exp (x * a) * Real.exp (x * (b - a))) -
        (|c| + 1) * Real.exp (x * a) =
        Real.exp (x * a) * ((1 - b) * (b - c) * Real.exp (x * (b - a)) - (|c| + 1)) := by
      ring
    rw [hfac]
    exact mul_pos (Real.exp_pos _) (sub_pos.mpr hx_self)
  linarith

/-- Strict monotonicity of the confluent hypergeometric moment ratio
$$x \mapsto \frac{{}_1\mathrm{F}_1(2; 3; x)}{2\,{}_1\mathrm{F}_1(1; 2; x)}$$
on $\mathbb{R}$. -/
theorem strictMono_confluentHypergeometric_one_two_ratio :
    StrictMono fun x : ℝ ↦ ₁F₁ (2 : ℝ) (3 : ℝ) x / (2 * ₁F₁ (1 : ℝ) (2 : ℝ) x) := by
  let R : ℝ → ℝ := fun x ↦ expMoment 1 x / expMoment 0 x
  have hR_eq : (fun x : ℝ ↦ ₁F₁ (2 : ℝ) (3 : ℝ) x / (2 * ₁F₁ (1 : ℝ) (2 : ℝ) x)) = R := by
    ext x
    rw [confluentHypergeometric_two_three_eq, confluentHypergeometric_one_two_eq]
    have hI0 : expMoment 0 x ≠ 0 := (expMoment_zero_pos x).ne'
    dsimp only [R]
    field_simp [hI0]
  rw [hR_eq]
  refine strictMono_of_deriv_pos fun x ↦ ?_
  have hd : HasDerivAt R
      ((expMoment 2 x * expMoment 0 x - expMoment 1 x * expMoment 1 x) /
        expMoment 0 x ^ 2) x :=
    (hasDerivAt_expMoment 1 x).div (hasDerivAt_expMoment 0 x) (expMoment_zero_pos x).ne'
  rw [hd.deriv]
  have hnum : 0 < expMoment 2 x * expMoment 0 x - expMoment 1 x * expMoment 1 x := by
    linarith [expMoment_det_pos x]
  exact div_pos hnum (sq_pos_of_pos (expMoment_zero_pos x))

/-- For every $f \in (0, 1)$, there exists a unique $x \in \mathbb{R}$ such that
$$\frac{{}_1\mathrm{F}_1(2; 3; x)}{2\,{}_1\mathrm{F}_1(1; 2; x)} = f.$$ -/
theorem existsUnique_confluentHypergeometric_one_two_ratio
    {f : ℝ} (hf0 : 0 < f) (hf1 : f < 1) :
    ∃! x : ℝ, ₁F₁ (2 : ℝ) (3 : ℝ) x / (2 * ₁F₁ (1 : ℝ) (2 : ℝ) x) = f := by
  let R : ℝ → ℝ := fun x ↦ expMoment 1 x / expMoment 0 x
  have hR_eq : ∀ x : ℝ, ₁F₁ (2 : ℝ) (3 : ℝ) x / (2 * ₁F₁ (1 : ℝ) (2 : ℝ) x) = R x := by
    intro x
    rw [confluentHypergeometric_two_three_eq, confluentHypergeometric_one_two_eq]
    have hI0 : expMoment 0 x ≠ 0 := (expMoment_zero_pos x).ne'
    dsimp only [R]
    field_simp [hI0]
  simp_rw [hR_eq]
  have hR_deriv : ∀ x : ℝ, HasDerivAt R
      ((expMoment 2 x * expMoment 0 x - expMoment 1 x * expMoment 1 x) /
        expMoment 0 x ^ 2) x := by
    intro x
    exact (hasDerivAt_expMoment 1 x).div (hasDerivAt_expMoment 0 x) (expMoment_zero_pos x).ne'
  have hR_cont : Continuous R :=
    continuous_iff_continuousAt.mpr fun x ↦ (hR_deriv x).continuousAt
  have hR_mono : StrictMono R := by
    refine strictMono_of_deriv_pos fun x ↦ ?_
    rw [(hR_deriv x).deriv]
    have hnum : 0 < expMoment 2 x * expMoment 0 x - expMoment 1 x * expMoment 1 x := by
      linarith [expMoment_det_pos x]
    exact div_pos hnum (sq_pos_of_pos (expMoment_zero_pos x))
  obtain ⟨x₂, hx₂⟩ := exists_lt_expMoment_ratio hf1
  obtain ⟨y₁, hy₁⟩ := exists_lt_expMoment_ratio (show 1 - f < 1 by linarith)
  have hx₁ : R (-y₁) < f := by
    change expMoment 1 (-y₁) / expMoment 0 (-y₁) < f
    rw [expMoment_ratio_neg]
    change 1 - R y₁ < f
    linarith
  have hle : -y₁ ≤ x₂ := (hR_mono.lt_iff_lt.mp (hx₁.trans hx₂)).le
  have hmem : f ∈ Set.Icc (R (-y₁)) (R x₂) := ⟨hx₁.le, hx₂.le⟩
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hle hR_cont.continuousOn hmem
  exact ⟨x, hx, fun y hy ↦ hR_mono.injective (hy.trans hx.symm)⟩

end SpecialFunctions
