/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Exponential Dichotomy Integral Inequalities and Convolution Bounds

Whole-line exponential convolution kernel estimates, Coppel's local-integrability bound, forward
and backward exponential dichotomy integral inequalities on half-lines and compact intervals,
convolution-operator specializations for hyperbolic invariant-manifold bounds, and concrete
positive and negative witnesses on $\mathbb{R}$.

## Main declarations

* `ODE.expKernelOp`: whole-line exponential kernel convolution operator
  `∫ s : ℝ, Real.exp (-α * |t - s|) * b s`.
* `ODE.expKernelOp_def`, `ODE.expKernelOp_zero`, `ODE.expKernelOp_const_mul`,
  `ODE.expKernelOp_add`, `ODE.expKernelOp_nonneg`, `ODE.expKernelOp_mono`,
  `ODE.expKernelOp_le_of_le_exponent`, `ODE.expKernelOp_const`: algebraic, monotonicity, and
  constant-evaluation API for `ODE.expKernelOp`.
* `ODE.integrable_exp_neg_mul_abs_mul_of_bdd_unit_integral`,
  `ODE.expKernelOp_le_of_bdd_unit_integral`: Coppel's local-integrability criterion and uniform
  exponential convolution bound from bounded unit-length integrals `∫ s..(s + 1), b ≤ C`.
* `ODE.firstDichotomyInequality_Ici`, `ODE.firstDichotomyInequality_Icc`: first exponential
  dichotomy integral inequalities on `[t₀, ∞)` and `[t₀, s]`.
* `ODE.secondDichotomyInequality_Iic`, `ODE.secondDichotomyInequality_Icc`: second exponential
  dichotomy integral inequalities on `(-∞, s]` and `[t₀, s]` by time reversal.
* `ODE.firstDichotomyInequality_Ici_of_expKernelOp`,
  `ODE.secondDichotomyInequality_Iic_of_expKernelOp`,
  `ODE.firstDichotomyInequality_Ici_of_bdd_unit_integral`,
  `ODE.secondDichotomyInequality_Iic_of_bdd_unit_integral`: whole-line convolution and Coppel
  unit-integral specializations.
* `ODE.firstDichotomyInequality_exp_witness`, `ODE.not_firstDichotomyInequality_of_neg_alpha₂`:
  exact exponentially decaying witness and sharpness counterexample for `0 ≤ α₂`.

## References

* Weijie Lu, Manuel Pinto, Y-H Xia, *Higher regularity of homeomorphisms in the Hartman-Grobman
  theorem and a conjecture on its sharpness*, arXiv:2201.12945 (2022) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace ODE

/-! ### 1. Exponential Kernel Convolution Operator and Coppel's Bound -/

section ExpKernelOp

/-- Whole-line exponential kernel convolution operator
`expKernelOp α b t = ∫ s : ℝ, Real.exp (-α * |t - s|) * b s`. -/
def expKernelOp (α : ℝ) (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s : ℝ, Real.exp (-α * |t - s|) * b s

/-- Definitional unfolding of `ODE.expKernelOp`. -/
theorem expKernelOp_def (α : ℝ) (b : ℝ → ℝ) (t : ℝ) :
    expKernelOp α b t = ∫ s : ℝ, Real.exp (-α * |t - s|) * b s := rfl

/-- The exponential kernel convolution operator annihilates the zero function. -/
@[simp, grind =]
theorem expKernelOp_zero (α t : ℝ) : expKernelOp α 0 t = 0 := by
  simp [expKernelOp_def]

/-- Homogeneity of `ODE.expKernelOp` under scalar multiplication of the weight function. -/
theorem expKernelOp_const_mul (α c : ℝ) (b : ℝ → ℝ) (t : ℝ) :
    expKernelOp α (fun s ↦ c * b s) t = c * expKernelOp α b t := by
  simp_rw [expKernelOp_def, ← mul_assoc, mul_comm _ c, mul_assoc, integral_const_mul]

/-- Additivity of `ODE.expKernelOp` when both weighted integrands are integrable on `ℝ`. -/
theorem expKernelOp_add {α : ℝ} {b₁ b₂ : ℝ → ℝ} {t : ℝ}
    (h₁ : Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * b₁ s))
    (h₂ : Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * b₂ s)) :
    expKernelOp α (b₁ + b₂) t = expKernelOp α b₁ t + expKernelOp α b₂ t := by
  simp only [expKernelOp_def, Pi.add_apply, mul_add]
  exact integral_add h₁ h₂

/-- Nonnegativity of `ODE.expKernelOp` for almost everywhere nonnegative weight functions. -/
theorem expKernelOp_nonneg {α : ℝ} {b : ℝ → ℝ} (hb : ∀ᵐ s : ℝ, 0 ≤ b s) (t : ℝ) :
    0 ≤ expKernelOp α b t := by
  rw [expKernelOp_def]
  exact integral_nonneg_of_ae (hb.mono fun _ hs ↦ mul_nonneg (Real.exp_nonneg _) hs)

/-- Monotonicity of `ODE.expKernelOp` with respect to the weight function. -/
theorem expKernelOp_mono {α : ℝ} {b₁ b₂ : ℝ → ℝ} {t : ℝ}
    (h₁ : Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * b₁ s))
    (h₂ : Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * b₂ s))
    (hle : ∀ᵐ s : ℝ, b₁ s ≤ b₂ s) :
    expKernelOp α b₁ t ≤ expKernelOp α b₂ t := by
  simp only [expKernelOp_def]
  exact integral_mono_ae h₁ h₂
    (hle.mono fun _ hs ↦ mul_le_mul_of_nonneg_left hs (Real.exp_nonneg _))

/-- Antitonicity of `ODE.expKernelOp` in the exponential rate `α` for nonnegative weights. -/
theorem expKernelOp_le_of_le_exponent {α₁ α₂ : ℝ} {b : ℝ → ℝ} {t : ℝ}
    (hα : α₁ ≤ α₂) (hb : ∀ᵐ s : ℝ, 0 ≤ b s)
    (h₁ : Integrable (fun s : ℝ ↦ Real.exp (-α₁ * |t - s|) * b s)) :
    expKernelOp α₂ b t ≤ expKernelOp α₁ b t := by
  have hfact : (fun s : ℝ ↦ Real.exp (-α₂ * |t - s|) * b s) =
      fun s : ℝ ↦ Real.exp (-(α₂ - α₁) * |t - s|) * (Real.exp (-α₁ * |t - s|) * b s) := by
    ext s; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have h₂ : Integrable (fun s : ℝ ↦ Real.exp (-α₂ * |t - s|) * b s) := by
    rw [hfact]
    refine h₁.bdd_mul (c := 1) (by fun_prop) (.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hα)) (abs_nonneg _)
  simp only [expKernelOp_def]
  exact integral_mono_ae h₂ h₁ (hb.mono fun _ hs ↦ mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hα) (abs_nonneg _))) hs)

/-- Exact evaluation of `ODE.expKernelOp` on a constant function when `0 < α`. -/
theorem expKernelOp_const {α : ℝ} (hα : 0 < α) (c t : ℝ) :
    expKernelOp α (fun _ ↦ c) t = 2 * c / α := by
  rw [expKernelOp_def, integral_mul_const,
    integral_sub_left_eq_self (fun u : ℝ ↦ Real.exp (-α * |u|)) volume t]
  have hker : (∫ u : ℝ, Real.exp (-α * |u|)) = 2 / α := by
    simpa only [neg_mul] using TauCeti.integral_exp_neg_mul_abs hα
  rw [hker]; ring

private lemma nonneg_bound_of_bdd_unit_integral {b : ℝ → ℝ} {C : ℝ}
    (hb₀ : ∀ᵐ s : ℝ, 0 ≤ b s) (hb_int : ∀ r : ℝ, (∫ τ in r..(r + 1), b τ) ≤ C) : 0 ≤ C := by
  have h01 : 0 ≤ ∫ τ in (0 : ℝ)..1, b τ := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_nonneg_ae measurableSet_Ioc (hb₀.mono fun _ hs _ ↦ hs)
  exact h01.trans (by simpa only [zero_add] using hb_int 0)

private lemma lintegral_ofReal_Ico_le {b : ℝ → ℝ} {C : ℝ}
    (hb_loc : LocallyIntegrable b volume) (hb₀ : ∀ᵐ s : ℝ, 0 ≤ b s)
    (hb_int : ∀ r : ℝ, (∫ τ in r..(r + 1), b τ) ≤ C) (a : ℝ) :
    (∫⁻ s in Ico a (a + 1), ENNReal.ofReal (b s)) ≤ ENNReal.ofReal C := by
  have hbi : IntegrableOn b (Ioc a (a + 1)) :=
    (hb_loc.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hbi (hb₀.filter_mono ae_restrict_le),
    ← intervalIntegral.integral_of_le (by linarith)]
  exact ENNReal.ofReal_le_ofReal (hb_int a)

private lemma Ici_eq_iUnion_Ico_nat (t : ℝ) :
    Ici t = ⋃ n : ℕ, Ico (t + n) (t + (n + 1 : ℕ)) := by
  ext s; simp only [mem_Ici, mem_iUnion, mem_Ico]
  exact ⟨fun hts ↦ ⟨⌊s - t⌋₊, by linarith [Nat.floor_le (sub_nonneg.mpr hts)],
      by push_cast; linarith [Nat.lt_floor_add_one (s - t)]⟩,
    fun ⟨n, hn, _⟩ ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]⟩

private lemma pairwise_disjoint_Ico_add_nat (t : ℝ) :
    Pairwise fun m n : ℕ ↦
      Disjoint (Ico (t + m) (t + (m + 1 : ℕ))) (Ico (t + n) (t + (n + 1 : ℕ))) := by
  intro m n hmn; wlog hlt : m < n generalizing m n
  · exact (this hmn.symm (hmn.lt_or_gt.resolve_left hlt)).symm
  rw [disjoint_left]; intro s hm hn
  have hmn' : ((m + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hlt
  linarith [hm.2, hn.1]

private lemma Iio_eq_iUnion_Ico_nat (t : ℝ) :
    Iio t = ⋃ n : ℕ, Ico (t - (n + 1 : ℕ)) (t - n) := by
  ext s; simp only [mem_Iio, mem_iUnion, mem_Ico]
  refine ⟨fun hst ↦ ?_, fun ⟨n, _, hn⟩ ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  have hceil : 1 ≤ ⌈t - s⌉₊ := Nat.ceil_pos.mpr (sub_pos.mpr hst)
  refine ⟨⌈t - s⌉₊ - 1, ?_, ?_⟩
  · have hcast : ((⌈t - s⌉₊ - 1 + 1 : ℕ) : ℝ) = (⌈t - s⌉₊ : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hceil
    linarith [Nat.le_ceil (t - s)]
  · have hlt : ((⌈t - s⌉₊ - 1 : ℕ) : ℝ) < t - s := by
      by_contra hnot; push Not at hnot; have := Nat.ceil_le.mpr hnot; omega
    linarith

private lemma pairwise_disjoint_Ico_sub_nat (t : ℝ) :
    Pairwise fun m n : ℕ ↦
      Disjoint (Ico (t - (m + 1 : ℕ)) (t - m)) (Ico (t - (n + 1 : ℕ)) (t - n)) := by
  intro m n hmn; wlog hlt : m < n generalizing m n
  · exact (this hmn.symm (hmn.lt_or_gt.resolve_left hlt)).symm
  rw [disjoint_left]; intro s hm hn
  have hmn' : ((m + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hlt
  rw [mem_Ico] at hm hn; push_cast at hm hn hmn'; linarith [hm.1, hn.2]

private lemma lintegral_ofReal_exp_neg_mul_abs_mul_le {α C : ℝ} (hα : 0 < α)
    {b : ℝ → ℝ} (hb_loc : LocallyIntegrable b volume) (hb₀ : ∀ᵐ s : ℝ, 0 ≤ b s)
    (hb_int : ∀ r : ℝ, (∫ τ in r..(r + 1), b τ) ≤ C) (t : ℝ) :
    (∫⁻ s : ℝ, ENNReal.ofReal (Real.exp (-α * |t - s|) * b s)) ≤
      ENNReal.ofReal (2 / (1 - Real.exp (-α)) * C) := by
  have hC : 0 ≤ C := nonneg_bound_of_bdd_unit_integral hb₀ hb_int
  have h1m : 0 < 1 - Real.exp (-α) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα))
  have hgeom : (∑' n : ℕ, ENNReal.ofReal (Real.exp (-α)) ^ n) =
      ENNReal.ofReal (1 - Real.exp (-α))⁻¹ := by
    rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (Real.exp_nonneg _), ENNReal.ofReal_inv_of_pos h1m]
  have hunit : ∀ (n : ℕ) (a : ℝ) (S : Set ℝ), MeasurableSet S → S ⊆ Ico a (a + 1) →
      (∀ s ∈ S, (n : ℝ) ≤ |t - s|) →
      (∫⁻ s in S, ENNReal.ofReal (Real.exp (-α * |t - s|) * b s)) ≤
        ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-α)) ^ n := fun n a S hSm hS hnS ↦ by
    have hmono : (∫⁻ s in S, ENNReal.ofReal (Real.exp (-α * |t - s|) * b s)) ≤
        ENNReal.ofReal (Real.exp (-α * (n : ℝ))) * ∫⁻ s in S, ENNReal.ofReal (b s) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae (ae_restrict_mem hSm |>.mono fun s hs ↦ ?_)
      rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hnS s hs) (neg_nonpos.mpr hα.le))))
        bot_le
    refine hmono.trans ((mul_le_mul_of_nonneg_left
      ((lintegral_mono_set hS).trans (lintegral_ofReal_Ico_le hb_loc hb₀ hb_int a))
      bot_le).trans_eq ?_)
    rw [mul_comm, mul_comm (-α) (n : ℝ), Real.exp_natCast_mul,
      ENNReal.ofReal_pow (Real.exp_nonneg _)]
  have hright : (∫⁻ s in Ici t, ENNReal.ofReal (Real.exp (-α * |t - s|) * b s)) ≤
      ENNReal.ofReal C * ENNReal.ofReal (1 - Real.exp (-α))⁻¹ := by
    rw [Ici_eq_iUnion_Ico_nat t,
      lintegral_iUnion (fun _ ↦ measurableSet_Ico) (pairwise_disjoint_Ico_add_nat t)]
    refine (tsum_le_tsum fun n ↦ hunit n (t + n) (Ico (t + n) (t + (n + 1 : ℕ)))
      measurableSet_Ico (fun s hs ↦ ⟨hs.1, by push_cast at hs ⊢; linarith [hs.2]⟩)
      fun s hs ↦ ?_).trans_eq (by rw [ENNReal.tsum_mul_left, hgeom])
    have hts : 0 ≤ s - t := by linarith [hs.1, Nat.cast_nonneg (α := ℝ) n]
    rw [abs_sub_comm, abs_of_nonneg hts]; linarith [hs.1]
  have hleft : (∫⁻ s in Iio t, ENNReal.ofReal (Real.exp (-α * |t - s|) * b s)) ≤
      ENNReal.ofReal C * ENNReal.ofReal (1 - Real.exp (-α))⁻¹ := by
    rw [Iio_eq_iUnion_Ico_nat t,
      lintegral_iUnion (fun _ ↦ measurableSet_Ico) (pairwise_disjoint_Ico_sub_nat t)]
    refine (tsum_le_tsum fun n ↦ hunit n (t - (n + 1 : ℕ)) (Ico (t - (n + 1 : ℕ)) (t - n))
      measurableSet_Ico (fun s hs ↦ ⟨by push_cast at hs ⊢; exact hs.1,
        by push_cast at hs ⊢; linarith [hs.2]⟩) fun s hs ↦ ?_).trans_eq
      (by rw [ENNReal.tsum_mul_left, hgeom])
    have hst : 0 ≤ t - s := by linarith [hs.2, Nat.cast_nonneg (α := ℝ) n]
    rw [abs_of_nonneg hst]; linarith [hs.2]
  have huniv : Ici t ∪ Iio t = (univ : Set ℝ) := by
    ext s; simp only [mem_union, mem_Ici, mem_Iio, mem_univ, iff_true]; exact le_or_gt t s
  have hdisj : Disjoint (Ici t) (Iio t) := disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1 h2
  calc (∫⁻ s : ℝ, ENNReal.ofReal (Real.exp (-α * |t - s|) * b s))
      = (∫⁻ s in Ici t, ENNReal.ofReal (Real.exp (-α * |t - s|) * b s)) +
          (∫⁻ s in Iio t, ENNReal.ofReal (Real.exp (-α * |t - s|) * b s)) := by
        rw [← setLIntegral_univ, ← huniv, lintegral_union measurableSet_Iio hdisj]
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (1 - Real.exp (-α))⁻¹ +
        ENNReal.ofReal C * ENNReal.ofReal (1 - Real.exp (-α))⁻¹ := add_le_add hright hleft
    _ = ENNReal.ofReal (2 / (1 - Real.exp (-α)) * C) := by
        rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- **Coppel's local-integrability criterion**: if `0 < α`, `b ≥ 0` a.e. is locally integrable on
`ℝ`, and every unit-interval integral `∫ τ in r..(r + 1), b τ` is bounded above by `C`, then
`s ↦ Real.exp (-α * |t - s|) * b s` is integrable on `ℝ` for every `t ∈ ℝ`. -/
theorem integrable_exp_neg_mul_abs_mul_of_bdd_unit_integral {α C : ℝ} (hα : 0 < α)
    {b : ℝ → ℝ} (hb_loc : LocallyIntegrable b volume) (hb₀ : ∀ᵐ s : ℝ, 0 ≤ b s)
    (hb_int : ∀ r : ℝ, (∫ τ in r..(r + 1), b τ) ≤ C) (t : ℝ) :
    Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * b s) := by
  refine ⟨((by fun_prop : Continuous fun s : ℝ ↦
      Real.exp (-α * |t - s|)).aestronglyMeasurable).mul hb_loc.aestronglyMeasurable, ?_⟩
  have hof : (∫⁻ s : ℝ, ‖Real.exp (-α * |t - s|) * b s‖ₑ) =
      ∫⁻ s : ℝ, ENNReal.ofReal (Real.exp (-α * |t - s|) * b s) :=
    lintegral_congr_ae (hb₀.mono fun _ hs ↦ by
      dsimp only; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) hs)])
  dsimp only [HasFiniteIntegral]; rw [hof]
  exact (lintegral_ofReal_exp_neg_mul_abs_mul_le hα hb_loc hb₀ hb_int t).trans_lt
    ENNReal.ofReal_lt_top

/-- **Coppel's convolution bound**: if `0 < α`, `b ≥ 0` a.e. is locally integrable on `ℝ`, and
`∫ τ in r..(r + 1), b τ ≤ C` for all `r ∈ ℝ`, then `expKernelOp α b t ≤ 2 / (1 - exp (-α)) * C`
for every `t ∈ ℝ`. -/
theorem expKernelOp_le_of_bdd_unit_integral {α C : ℝ} (hα : 0 < α)
    {b : ℝ → ℝ} (hb_loc : LocallyIntegrable b volume) (hb₀ : ∀ᵐ s : ℝ, 0 ≤ b s)
    (hb_int : ∀ r : ℝ, (∫ τ in r..(r + 1), b τ) ≤ C) (t : ℝ) :
    expKernelOp α b t ≤ 2 / (1 - Real.exp (-α)) * C := by
  have hC : 0 ≤ C := nonneg_bound_of_bdd_unit_integral hb₀ hb_int
  have hint := integrable_exp_neg_mul_abs_mul_of_bdd_unit_integral hα hb_loc hb₀ hb_int t
  have hnonneg : 0 ≤ᵐ[volume] fun s : ℝ ↦ Real.exp (-α * |t - s|) * b s :=
    hb₀.mono fun _ hs ↦ mul_nonneg (Real.exp_nonneg _) hs
  have h1m : 0 < 1 - Real.exp (-α) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα))
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
  rw [expKernelOp_def, ofReal_integral_eq_lintegral_ofReal hint hnonneg]
  exact lintegral_ofReal_exp_neg_mul_abs_mul_le hα hb_loc hb₀ hb_int t

end ExpKernelOp

/-! ### 2. First and Second Exponential Dichotomy Integral Inequalities -/

section DichotomyInequalities

private lemma integral_Ioc_bound_step {t₀ α α₁ α₂ c c₁ θ₁ M : ℝ}
    (hα₂ : 0 ≤ α₂) (hα : α = α₁ + α₂) (hc : 0 ≤ c) (hθ₁ : θ₁ < 1)
    {b u : ℝ → ℝ} (hb₀ : ∀ τ ∈ Ici t₀, 0 ≤ b τ)
    (hb_int : c₁ ≠ 0 → ∀ t ∈ Ici t₀,
      IntervalIntegrable (fun τ ↦ Real.exp (-α₁ * (t - τ)) * b τ) volume t₀ t)
    (hc₁ : 0 ≤ c₁) (hM : 0 ≤ M) (hθ₀ : 0 ≤ θ₁) (N : ℕ)
    (hN : ∀ τ ∈ Ici t₀, u τ ≤ c / (1 - θ₁) * Real.exp (-α₂ * (τ - t₀)) + θ₁ ^ N * M)
    {t : ℝ} (ht : t ∈ Ici t₀) :
    c₁ * (∫ τ in t₀..t, Real.exp (-α * (t - τ)) * (b τ * u τ)) ≤
      (c / (1 - θ₁) * Real.exp (-α₂ * (t - t₀)) + θ₁ ^ N * M) *
        (c₁ * ∫ τ in t₀..t, Real.exp (-α₁ * (t - τ)) * b τ) := by
  by_cases hc₁0 : c₁ = 0; · simp [hc₁0]
  set B : ℝ := c / (1 - θ₁) * Real.exp (-α₂ * (t - t₀)) + θ₁ ^ N * M
  have h1m : 0 < 1 - θ₁ := sub_pos.mpr hθ₁
  have hB : 0 ≤ B := by positivity
  have hker_nonneg : 0 ≤ ∫ τ in t₀..t, Real.exp (-α₁ * (t - τ)) * b τ :=
    intervalIntegral.integral_nonneg ht fun τ hτ ↦ mul_nonneg (Real.exp_nonneg _) (hb₀ τ hτ.1)
  by_cases hbu : IntervalIntegrable (fun τ ↦ Real.exp (-α * (t - τ)) * (b τ * u τ)) volume t₀ t
  · have hmono : (∫ τ in t₀..t, Real.exp (-α * (t - τ)) * (b τ * u τ)) ≤
        B * ∫ τ in t₀..t, Real.exp (-α₁ * (t - τ)) * b τ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on ht hbu ((hb_int hc₁0 t ht).const_mul B) fun τ hτ ↦ ?_
      have hexp_le : Real.exp (-α * (t - τ)) ≤ Real.exp (-α₁ * (t - τ)) :=
        Real.exp_le_exp.mpr (by rw [hα]; nlinarith [hα₂, hτ.2])
      have hsplit : Real.exp (-α * (t - τ)) * Real.exp (-α₂ * (τ - t₀)) =
          Real.exp (-α₂ * (t - t₀)) * Real.exp (-α₁ * (t - τ)) := by
        rw [← Real.exp_add, ← Real.exp_add, hα]; congr 1; ring
      have hbτ : 0 ≤ b τ := hb₀ τ hτ.1
      have hNM : 0 ≤ θ₁ ^ N * M := mul_nonneg (pow_nonneg hθ₀ N) hM
      calc Real.exp (-α * (t - τ)) * (b τ * u τ)
          ≤ Real.exp (-α * (t - τ)) * (b τ * (c / (1 - θ₁) * Real.exp (-α₂ * (τ - t₀)) +
              θ₁ ^ N * M)) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hN τ hτ.1) hbτ) (Real.exp_nonneg _)
        _ = (c / (1 - θ₁) * (Real.exp (-α * (t - τ)) * Real.exp (-α₂ * (τ - t₀))) +
              θ₁ ^ N * M * Real.exp (-α * (t - τ))) * b τ := by ring
        _ ≤ B * (Real.exp (-α₁ * (t - τ)) * b τ) := by
            rw [hsplit]; dsimp [B]; nlinarith [mul_le_mul_of_nonneg_right hexp_le hbτ]
    nlinarith
  · rw [intervalIntegral.integral_undef hbu, mul_zero]; positivity

private lemma integral_Ioi_bound_step {t₀ α α₁ α₂ c c₂ θ₁ M : ℝ}
    (hα₂ : 0 ≤ α₂) (hα : α = α₁ + α₂) (hc : 0 ≤ c) (hθ₁ : θ₁ < 1)
    {b u : ℝ → ℝ} (hb₀ : ∀ τ ∈ Ici t₀, 0 ≤ b τ)
    (hb_int : c₂ ≠ 0 → ∀ t ∈ Ici t₀,
      IntegrableOn (fun τ ↦ Real.exp (-α₁ * (τ - t)) * b τ) (Ioi t))
    (hc₂ : 0 ≤ c₂) (hM : 0 ≤ M) (hθ₀ : 0 ≤ θ₁) (N : ℕ)
    (hN : ∀ τ ∈ Ici t₀, u τ ≤ c / (1 - θ₁) * Real.exp (-α₂ * (τ - t₀)) + θ₁ ^ N * M)
    {t : ℝ} (ht : t ∈ Ici t₀) :
    c₂ * (∫ τ in Ioi t, Real.exp (-α * (τ - t)) * (b τ * u τ)) ≤
      (c / (1 - θ₁) * Real.exp (-α₂ * (t - t₀)) + θ₁ ^ N * M) *
        (c₂ * ∫ τ in Ioi t, Real.exp (-α₁ * (τ - t)) * b τ) := by
  by_cases hc₂0 : c₂ = 0; · simp [hc₂0]
  set B : ℝ := c / (1 - θ₁) * Real.exp (-α₂ * (t - t₀)) + θ₁ ^ N * M
  have h1m : 0 < 1 - θ₁ := sub_pos.mpr hθ₁
  have hB : 0 ≤ B := by positivity
  have hker_nonneg : 0 ≤ ∫ τ in Ioi t, Real.exp (-α₁ * (τ - t)) * b τ :=
    setIntegral_nonneg measurableSet_Ioi fun τ hτ ↦
      mul_nonneg (Real.exp_nonneg _) (hb₀ τ (le_trans ht hτ.le))
  by_cases hbu : IntegrableOn (fun τ ↦ Real.exp (-α * (τ - t)) * (b τ * u τ)) (Ioi t)
  · have hmono : (∫ τ in Ioi t, Real.exp (-α * (τ - t)) * (b τ * u τ)) ≤
        B * ∫ τ in Ioi t, Real.exp (-α₁ * (τ - t)) * b τ := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hbu ((hb_int hc₂0 t ht).const_mul B)
        measurableSet_Ioi fun τ hτ ↦ ?_
      have hB_le : c / (1 - θ₁) * Real.exp (-α₂ * (τ - t₀)) + θ₁ ^ N * M ≤ B := by
        have h2 : 0 ≤ c / (1 - θ₁) := div_nonneg hc h1m.le
        have hexp : Real.exp (-α₂ * (τ - t₀)) ≤ Real.exp (-α₂ * (t - t₀)) :=
          Real.exp_le_exp.mpr (by nlinarith [hα₂, hτ.out])
        dsimp [B]; gcongr
      have hexp_le : Real.exp (-α * (τ - t)) ≤ Real.exp (-α₁ * (τ - t)) :=
        Real.exp_le_exp.mpr (by rw [hα]; nlinarith [hα₂, hτ.out])
      have hbτ : 0 ≤ b τ := hb₀ τ (le_trans ht hτ.le)
      calc Real.exp (-α * (τ - t)) * (b τ * u τ)
          ≤ Real.exp (-α * (τ - t)) * (b τ * B) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ((hN τ (le_trans ht hτ.le)).trans hB_le) hbτ)
            (Real.exp_nonneg _)
        _ ≤ B * (Real.exp (-α₁ * (τ - t)) * b τ) := by
            rw [show Real.exp (-α * (τ - t)) * (b τ * B) =
              B * (Real.exp (-α * (τ - t)) * b τ) by ring]; gcongr
    nlinarith
  · rw [integral_undef hbu, mul_zero]; positivity

/-- **First exponential dichotomy integral inequality on `[t₀, ∞)`**: if `0 < α₁`, `0 ≤ α₂`,
`α = α₁ + α₂`, `c, c₁, c₂ ≥ 0`, `θ₁ < 1`, `b ≥ 0` on `[t₀, ∞)` satisfies the kernel integrability
conditions on `[t₀, t]` (when `c₁ ≠ 0`) and `(t, ∞)` (when `c₂ ≠ 0`), and `0 ≤ u ≤ M` on
`[t₀, ∞)` satisfies the forward-backward integral inequality with kernel mass bounded by `θ₁`,
then `u t ≤ (c / (1 - θ₁)) * Real.exp (-α₂ * (t - t₀))` for all `t ∈ [t₀, ∞)`. -/
theorem firstDichotomyInequality_Ici {t₀ α α₁ α₂ c c₁ c₂ θ₁ M : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 ≤ α₂) (hα : α = α₁ + α₂)
    (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hθ₁ : θ₁ < 1)
    {b u : ℝ → ℝ}
    (hb₀ : ∀ t ∈ Ici t₀, 0 ≤ b t)
    (hb_int_left : c₁ ≠ 0 → ∀ t ∈ Ici t₀,
      IntervalIntegrable (fun τ ↦ Real.exp (-α₁ * (t - τ)) * b τ) volume t₀ t)
    (hb_int_right : c₂ ≠ 0 → ∀ t ∈ Ici t₀,
      IntegrableOn (fun τ ↦ Real.exp (-α₁ * (τ - t)) * b τ) (Ioi t))
    (hu₀ : ∀ t ∈ Ici t₀, 0 ≤ u t) (huM : ∀ t ∈ Ici t₀, u t ≤ M)
    (hle : ∀ t ∈ Ici t₀, u t ≤ c * Real.exp (-α * (t - t₀)) +
      c₁ * (∫ τ in t₀..t, Real.exp (-α * (t - τ)) * (b τ * u τ)) +
      c₂ * (∫ τ in Ioi t, Real.exp (-α * (τ - t)) * (b τ * u τ)))
    (hθ : ∀ t ∈ Ici t₀,
      c₁ * (∫ τ in t₀..t, Real.exp (-α₁ * (t - τ)) * b τ) +
      c₂ * (∫ τ in Ioi t, Real.exp (-α₁ * (τ - t)) * b τ) ≤ θ₁) :
    ∀ t ∈ Ici t₀, u t ≤ (c / (1 - θ₁)) * Real.exp (-α₂ * (t - t₀)) := by
  have hM : 0 ≤ M := (hu₀ t₀ self_mem_Ici).trans (huM t₀ self_mem_Ici)
  have hθ₀ : 0 ≤ θ₁ := by
    have h0 := hθ t₀ self_mem_Ici
    have hker0 : 0 ≤ ∫ τ in Ioi t₀, Real.exp (-α₁ * (τ - t₀)) * b τ :=
      setIntegral_nonneg measurableSet_Ioi fun τ hτ ↦
        mul_nonneg (Real.exp_nonneg _) (hb₀ τ (le_of_lt hτ))
    rw [intervalIntegral.integral_same, mul_zero, zero_add] at h0
    exact (mul_nonneg hc₂ hker0).trans h0
  have h1m : 0 < 1 - θ₁ := sub_pos.mpr hθ₁
  have hind : ∀ N : ℕ, ∀ t ∈ Ici t₀,
      u t ≤ (c / (1 - θ₁)) * Real.exp (-α₂ * (t - t₀)) + θ₁ ^ N * M := by
    intro N; induction N with
    | zero =>
      intro t ht
      simpa only [pow_zero, one_mul] using le_add_of_nonneg_of_le (by positivity) (huM t ht)
    | succ N ih =>
      intro t ht
      set B : ℝ := (c / (1 - θ₁)) * Real.exp (-α₂ * (t - t₀)) + θ₁ ^ N * M
      have hB : 0 ≤ B := by positivity
      have hleft := integral_Ioc_bound_step hα₂ hα hc hθ₁ hb₀ hb_int_left hc₁ hM hθ₀ N ih ht
      have hright := integral_Ioi_bound_step hα₂ hα hc hθ₁ hb₀ hb_int_right hc₂ hM hθ₀ N ih ht
      have hexp : Real.exp (-α * (t - t₀)) ≤ Real.exp (-α₂ * (t - t₀)) :=
        Real.exp_le_exp.mpr (by rw [hα]; nlinarith [hα₁, ht.out])
      calc u t ≤ c * Real.exp (-α * (t - t₀)) +
            c₁ * (∫ τ in t₀..t, Real.exp (-α * (t - τ)) * (b τ * u τ)) +
            c₂ * (∫ τ in Ioi t, Real.exp (-α * (τ - t)) * (b τ * u τ)) := hle t ht
        _ ≤ c * Real.exp (-α₂ * (t - t₀)) +
            B * (c₁ * (∫ τ in t₀..t, Real.exp (-α₁ * (t - τ)) * b τ) +
              c₂ * (∫ τ in Ioi t, Real.exp (-α₁ * (τ - t)) * b τ)) := by
            linarith [mul_le_mul_of_nonneg_left hexp hc]
        _ ≤ c * Real.exp (-α₂ * (t - t₀)) + B * θ₁ := by gcongr; exact hθ t ht
        _ = (c / (1 - θ₁)) * Real.exp (-α₂ * (t - t₀)) + θ₁ ^ (N + 1) * M := by
            dsimp [B]; field_simp [h1m.ne']; ring
  intro t ht
  have htend : Tendsto (fun N : ℕ ↦ (c / (1 - θ₁)) * Real.exp (-α₂ * (t - t₀)) + θ₁ ^ N * M)
      atTop (𝓝 ((c / (1 - θ₁)) * Real.exp (-α₂ * (t - t₀)))) := by
    simpa only [zero_mul, add_zero] using tendsto_const_nhds.add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ₀ hθ₁).mul_const M)
  exact ge_of_tendsto htend (Eventually.of_forall fun N ↦ hind N t ht)

private lemma setIntegral_Ioi_eq_intervalIntegral_of_zero_off_Icc {t₀ s : ℝ} {f f' : ℝ → ℝ}
    (hf0 : ∀ τ, τ ∉ Icc t₀ s → f' τ = 0) (hfeq : EqOn f' f (Icc t₀ s))
    {r : ℝ} (hr : r ∈ Icc t₀ s) :
    (∫ τ in Ioi r, f' τ) = ∫ τ in r..s, f τ := by
  have hsub : Ioi r = Ioc r s ∪ Ioi s := by
    ext τ; simp only [mem_Ioi, mem_union, mem_Ioc]
    exact ⟨fun hτ ↦ (le_or_gt τ s).imp (fun h1 ↦ ⟨hτ, h1⟩) id,
      Or.rec And.left (hr.2.trans_lt ·)⟩
  have hdisj : Disjoint (Ioc r s) (Ioi s) :=
    disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
  have h0_s : EqOn f' 0 (Ioi s) := fun τ hτ ↦ hf0 τ fun h ↦ not_lt_of_ge h.2 hτ
  by_cases hint_rs : IntegrableOn f' (Ioc r s)
  · rw [hsub, setIntegral_union hdisj measurableSet_Ioi hint_rs
        (integrableOn_zero.congr_fun h0_s.symm measurableSet_Ioi),
      setIntegral_eq_zero_of_forall_eq_zero h0_s, add_zero, ← intervalIntegral.integral_of_le hr.2]
    exact intervalIntegral.integral_congr fun τ hτ ↦
      hfeq ⟨hr.1.trans (uIcc_of_le hr.2 ▸ hτ).1, (uIcc_of_le hr.2 ▸ hτ).2⟩
  · have hnot : ¬ IntegrableOn f' (Ioi r) := fun hint_r ↦
      hint_rs (hint_r.mono_set (hsub ▸ subset_union_left))
    have hnot_f : ¬ IntervalIntegrable f volume r s := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.2]
      exact fun hint_f ↦ hint_rs (hint_f.congr_fun
        (fun τ hτ ↦ (hfeq ⟨hr.1.trans hτ.1.le, hτ.2⟩).symm) measurableSet_Ioc)
    rw [integral_undef hnot, intervalIntegral.integral_undef hnot_f]

private lemma intervalIntegral_mul_indicator_Icc {t₀ s r : ℝ} (hr : t₀ ≤ r) (hrs : r ≤ s)
    (g f : ℝ → ℝ) :
    (∫ τ in t₀..r, g τ * (Icc t₀ s).indicator f τ) = ∫ τ in t₀..r, g τ * f τ :=
  intervalIntegral.integral_congr fun τ hτ ↦ by
    rw [uIcc_of_le hr] at hτ; rw [indicator_of_mem (⟨hτ.1, hτ.2.trans hrs⟩ : τ ∈ Icc t₀ s) f]

private lemma setIntegral_Ioi_mul_indicator_Icc {t₀ s r : ℝ} (hr : r ∈ Icc t₀ s) (g f : ℝ → ℝ) :
    (∫ τ in Ioi r, g τ * (Icc t₀ s).indicator f τ) = ∫ τ in r..s, g τ * f τ :=
  setIntegral_Ioi_eq_intervalIntegral_of_zero_off_Icc
    (fun τ hτ ↦ by rw [indicator_of_notMem hτ f, mul_zero])
    (fun τ hτ ↦ by rw [indicator_of_mem hτ f]) hr

private lemma setIntegral_Ioi_mul_indicator_Icc_eq_zero {t₀ s r : ℝ} (hrs : s < r)
    (g f : ℝ → ℝ) :
    (∫ τ in Ioi r, g τ * (Icc t₀ s).indicator f τ) = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun _ hτ ↦ by
    rw [indicator_of_notMem (fun (h : _ ∈ Icc t₀ s) ↦ not_lt_of_ge h.2 (hrs.trans hτ)) f, mul_zero]

private lemma intervalIntegral_indicator_Icc_Ioc {t₀ s : ℝ} {b : ℝ → ℝ}
    (hb_int : IntegrableOn b (Icc t₀ s)) (r : ℝ) :
    IntervalIntegrable ((Icc t₀ s).indicator b) volume t₀ r := by
  let b' := (Icc t₀ s).indicator b
  have hb'_Icc : IntegrableOn b' (Icc t₀ s) :=
    hb_int.congr_fun (fun τ hτ ↦ (indicator_of_mem hτ b).symm) measurableSet_Icc
  rcases le_or_gt r t₀ with hr | hr
  · refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mpr ?_).symm
    have h0 : EqOn b' 0 (Ioo r t₀) := fun τ hτ ↦
      indicator_of_notMem (fun (h : τ ∈ Icc t₀ s) ↦ not_lt_of_ge h.1 hτ.2) b
    exact (integrableOn_zero.congr_fun h0.symm measurableSet_Ioo).congr_set_ae Ioo_ae_eq_Ioc.symm
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le]
    have hsub : Ioc t₀ r ⊆ Icc t₀ s ∪ Ioc s r := fun τ hτ ↦
      (le_or_gt τ s).imp (fun h1 ↦ ⟨hτ.1.le, h1⟩) (fun h1 ↦ ⟨h1, hτ.2⟩)
    have h0 : EqOn b' 0 (Ioc s r) := fun τ hτ ↦
      indicator_of_notMem (fun (h : τ ∈ Icc t₀ s) ↦ not_lt_of_ge h.2 hτ.1) b
    exact (hb'_Icc.union (integrableOn_zero.congr_fun h0.symm measurableSet_Ioc)).mono_set hsub

private lemma intervalIntegral_exp_indicator_Icc_le_of_gt {t₀ s r α₁ : ℝ} (hα₁ : 0 < α₁)
    (hts : t₀ ≤ s) (hrs : s < r) {b : ℝ → ℝ} (hb_int : IntegrableOn b (Icc t₀ s))
    (hb₀ : ∀ t ∈ Icc t₀ s, 0 ≤ b t) :
    (∫ τ in t₀..r, Real.exp (-α₁ * (r - τ)) * (Icc t₀ s).indicator b τ) ≤
      ∫ τ in t₀..s, Real.exp (-α₁ * (s - τ)) * b τ := by
  let b' := (Icc t₀ s).indicator b
  have hcont : Continuous fun τ : ℝ ↦ Real.exp (-α₁ * (r - τ)) := by fun_prop
  have hb'_sr : IntervalIntegrable b' volume s r :=
    (intervalIntegral_indicator_Icc_Ioc hb_int s).symm.trans
      (intervalIntegral_indicator_Icc_Ioc hb_int r)
  have hsplit : (∫ τ in t₀..r, Real.exp (-α₁ * (r - τ)) * b' τ) =
      (∫ τ in t₀..s, Real.exp (-α₁ * (r - τ)) * b' τ) +
      ∫ τ in s..r, Real.exp (-α₁ * (r - τ)) * b' τ :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegral_indicator_Icc_Ioc hb_int s).continuousOn_mul hcont.continuousOn)
      (hb'_sr.continuousOn_mul hcont.continuousOn)).symm
  have hsr0 : (∫ τ in s..r, Real.exp (-α₁ * (r - τ)) * b' τ) = 0 := by
    rw [intervalIntegral.integral_of_le hrs.le]
    exact setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ by
      dsimp only [b']
      rw [indicator_of_notMem (fun (h : τ ∈ Icc t₀ s) ↦ not_lt_of_ge h.2 hτ.1) b, mul_zero]
  have hfactor : (∫ τ in t₀..s, Real.exp (-α₁ * (r - τ)) * b' τ) =
      Real.exp (-α₁ * (r - s)) * ∫ τ in t₀..s, Real.exp (-α₁ * (s - τ)) * b τ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hts] at hτ
    dsimp only [b']; rw [indicator_of_mem hτ b, ← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hexp_le : Real.exp (-α₁ * (r - s)) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
  have hnonneg_s : 0 ≤ ∫ τ in t₀..s, Real.exp (-α₁ * (s - τ)) * b τ :=
    intervalIntegral.integral_nonneg hts fun τ hτ ↦ mul_nonneg (Real.exp_nonneg _) (hb₀ τ hτ)
  rw [hsplit, hsr0, add_zero, hfactor]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp_le hnonneg_s

/-- **First exponential dichotomy integral inequality on compact intervals `[t₀, s]`**. -/
theorem firstDichotomyInequality_Icc {t₀ s α α₁ α₂ c c₁ c₂ θ₁ M : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 ≤ α₂) (hα : α = α₁ + α₂)
    (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hθ₁ : θ₁ < 1)
    {b u : ℝ → ℝ}
    (hb_int : IntegrableOn b (Icc t₀ s))
    (hb₀ : ∀ t ∈ Icc t₀ s, 0 ≤ b t)
    (hu₀ : ∀ t ∈ Icc t₀ s, 0 ≤ u t) (huM : ∀ t ∈ Icc t₀ s, u t ≤ M)
    (hle : ∀ t ∈ Icc t₀ s, u t ≤ c * Real.exp (-α * (t - t₀)) +
      c₁ * (∫ τ in t₀..t, Real.exp (-α * (t - τ)) * (b τ * u τ)) +
      c₂ * (∫ τ in t..s, Real.exp (-α * (τ - t)) * (b τ * u τ)))
    (hθ : ∀ t ∈ Icc t₀ s,
      c₁ * (∫ τ in t₀..t, Real.exp (-α₁ * (t - τ)) * b τ) +
      c₂ * (∫ τ in t..s, Real.exp (-α₁ * (τ - t)) * b τ) ≤ θ₁) :
    ∀ t ∈ Icc t₀ s, u t ≤ (c / (1 - θ₁)) * Real.exp (-α₂ * (t - t₀)) := by
  intro t ht
  have hts : t₀ ≤ s := ht.1.trans ht.2
  let b' : ℝ → ℝ := (Icc t₀ s).indicator b
  let u' : ℝ → ℝ := (Icc t₀ s).indicator u
  have hb'_right : ∀ r : ℝ,
      IntegrableOn (fun τ ↦ Real.exp (-α₁ * (τ - r)) * b' τ) (Ioi r) := fun r ↦ by
    have h1 : IntegrableOn (fun τ ↦ Real.exp (-α₁ * (τ - r)) * b' τ) (Icc t₀ s) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hts).mp
        ((intervalIntegral_indicator_Icc_Ioc hb_int s).continuousOn_mul
          (by fun_prop))).congr_set_ae Ioc_ae_eq_Icc.symm
    have h0 : IntegrableOn (fun τ ↦ Real.exp (-α₁ * (τ - r)) * b' τ) (Icc t₀ s)ᶜ :=
      integrableOn_zero.congr_fun (fun τ hτ ↦ by
        dsimp only [b', Pi.zero_apply]; rw [indicator_of_notMem hτ b, mul_zero])
        measurableSet_Icc.compl
    exact (h1.union h0).mono_set fun τ _ ↦ em _
  have hmain := firstDichotomyInequality_Ici (t₀ := t₀) (α := α) (α₁ := α₁) (α₂ := α₂)
    (c := c) (c₁ := c₁) (c₂ := c₂) (θ₁ := θ₁) (M := max M 0)
    hα₁ hα₂ hα hc hc₁ hc₂ hθ₁ (b := b') (u := u')
    (fun r _ ↦ indicator_nonneg (fun τ hτ ↦ hb₀ τ hτ) r)
    (fun _ r _ ↦ (intervalIntegral_indicator_Icc_Ioc hb_int r).continuousOn_mul (by fun_prop))
    (fun _ r _ ↦ hb'_right r)
    (fun r _ ↦ indicator_nonneg (fun τ hτ ↦ hu₀ τ hτ) r)
    (fun r _ ↦ by
      dsimp only [u']; by_cases hr : r ∈ Icc t₀ s
      · rw [indicator_of_mem hr u]; exact (huM r hr).trans (le_max_left M 0)
      · rw [indicator_of_notMem hr u]; exact le_max_right M 0)
    (fun r hr ↦ by
      rcases le_or_gt r s with hrs | hrs
      · have hrIcc : r ∈ Icc t₀ s := ⟨hr, hrs⟩
        have hbu : ∀ τ, b' τ * u' τ = (Icc t₀ s).indicator (fun σ ↦ b σ * u σ) τ := fun τ ↦ by
          dsimp only [b', u']; by_cases hτ : τ ∈ Icc t₀ s
          · rw [indicator_of_mem hτ b, indicator_of_mem hτ u, indicator_of_mem hτ]
          · rw [indicator_of_notMem hτ b, indicator_of_notMem hτ (fun σ ↦ b σ * u σ), zero_mul]
        simp_rw [hbu]
        rw [intervalIntegral_mul_indicator_Icc hr hrs (fun τ ↦ Real.exp (-α * (r - τ))) _,
          setIntegral_Ioi_mul_indicator_Icc hrIcc (fun τ ↦ Real.exp (-α * (τ - r))) _]
        dsimp only [u']; rw [indicator_of_mem hrIcc u]; exact hle r hrIcc
      · have hbu0 : ∀ τ, 0 ≤ b' τ * u' τ := fun τ ↦ mul_nonneg
          (indicator_nonneg (fun σ hσ ↦ hb₀ σ hσ) τ) (indicator_nonneg (fun σ hσ ↦ hu₀ σ hσ) τ)
        have h1 : 0 ≤ ∫ τ in t₀..r, Real.exp (-α * (r - τ)) * (b' τ * u' τ) :=
          intervalIntegral.integral_nonneg hr fun τ _ ↦ mul_nonneg (Real.exp_nonneg _) (hbu0 τ)
        have h2 : 0 ≤ ∫ τ in Ioi r, Real.exp (-α * (τ - r)) * (b' τ * u' τ) :=
          setIntegral_nonneg measurableSet_Ioi fun τ _ ↦ mul_nonneg (Real.exp_nonneg _) (hbu0 τ)
        dsimp only [u']
        rw [indicator_of_notMem (fun (h : r ∈ Icc t₀ s) ↦ not_lt_of_ge h.2 hrs) u]; positivity)
    (fun r hr ↦ by
      rcases le_or_gt r s with hrs | hrs
      · have hrIcc : r ∈ Icc t₀ s := ⟨hr, hrs⟩
        dsimp only [b']
        rw [intervalIntegral_mul_indicator_Icc hr hrs (fun τ ↦ Real.exp (-α₁ * (r - τ))) b,
          setIntegral_Ioi_mul_indicator_Icc hrIcc (fun τ ↦ Real.exp (-α₁ * (τ - r))) b]
        exact hθ r hrIcc
      · dsimp only [b']
        rw [setIntegral_Ioi_mul_indicator_Icc_eq_zero hrs (fun τ ↦ Real.exp (-α₁ * (τ - r))) b,
          mul_zero, add_zero]
        have hle_s := intervalIntegral_exp_indicator_Icc_le_of_gt hα₁ hts hrs hb_int hb₀
        have hθs := hθ s ⟨hts, le_rfl⟩
        calc c₁ * ∫ τ in t₀..r, Real.exp (-α₁ * (r - τ)) * (Icc t₀ s).indicator b τ
            ≤ c₁ * ∫ τ in t₀..s, Real.exp (-α₁ * (s - τ)) * b τ := by gcongr
          _ ≤ c₁ * (∫ τ in t₀..s, Real.exp (-α₁ * (s - τ)) * b τ) +
              c₂ * (∫ τ in s..s, Real.exp (-α₁ * (τ - s)) * b τ) := by simp
          _ ≤ θ₁ := hθs)
  have ht' := hmain t ht.1; dsimp only [u'] at ht'; rwa [indicator_of_mem ht u] at ht'

private lemma integrableOn_comp_neg_iff (f : ℝ → ℝ) (S : Set ℝ) :
    IntegrableOn (fun x ↦ f (-x)) S ↔ IntegrableOn f (Neg.neg ⁻¹' S) := by
  have h := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding (f := f) (s := Neg.neg ⁻¹' S)
  simpa only [Function.comp_def, preimage_preimage, neg_neg, preimage_id'] using h

private lemma intervalIntegral_exp_sub_neg_comp_neg (s r α : ℝ) (g : ℝ → ℝ) :
    (∫ σ in (-s)..r, Real.exp (-α * (r - σ)) * g (-σ)) =
      ∫ τ in (-r)..s, Real.exp (-α * (τ - (-r))) * g τ := by
  have hc := intervalIntegral.integral_comp_neg (a := -s) (b := r)
    (fun τ ↦ Real.exp (-α * (τ - (-r))) * g τ)
  rw [neg_neg] at hc; rw [← hc]
  exact intervalIntegral.integral_congr fun σ _ ↦ by congr 2; ring

private lemma intervalIntegral_exp_rev_neg_comp_neg (r t₀ α : ℝ) (g : ℝ → ℝ) :
    (∫ σ in r..(-t₀), Real.exp (-α * (σ - r)) * g (-σ)) =
      ∫ τ in t₀..(-r), Real.exp (-α * ((-r) - τ)) * g τ := by
  have hc := intervalIntegral.integral_comp_neg (a := r) (b := -t₀)
    (fun τ ↦ Real.exp (-α * ((-r) - τ)) * g τ)
  rw [neg_neg] at hc; rw [← hc]
  exact intervalIntegral.integral_congr fun σ _ ↦ by congr 2; ring

private lemma setIntegral_Ioi_exp_rev_comp_neg (r α : ℝ) (g : ℝ → ℝ) :
    (∫ σ in Ioi r, Real.exp (-α * (σ - r)) * g (-σ)) =
      ∫ τ in Iic (-r), Real.exp (-α * ((-r) - τ)) * g τ := by
  have hc := integral_comp_neg_Ioi r (fun τ ↦ Real.exp (-α * ((-r) - τ)) * g τ)
  rw [← hc]
  exact setIntegral_congr_fun measurableSet_Ioi fun σ _ ↦ by congr 2; ring

/-- **Second exponential dichotomy integral inequality on `(-∞, s]`**: proved by time reversal
`τ ↦ -τ` from `ODE.firstDichotomyInequality_Ici`. -/
theorem secondDichotomyInequality_Iic {s α α₁ α₂ c c₁ c₂ θ₁ M : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 ≤ α₂) (hα : α = α₁ + α₂)
    (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hθ₁ : θ₁ < 1)
    {b u : ℝ → ℝ}
    (hb₀ : ∀ t ∈ Iic s, 0 ≤ b t)
    (hb_int_left : c₁ ≠ 0 → ∀ t ∈ Iic s,
      IntegrableOn (fun τ ↦ Real.exp (-α₁ * (t - τ)) * b τ) (Iic t))
    (hb_int_right : c₂ ≠ 0 → ∀ t ∈ Iic s,
      IntervalIntegrable (fun τ ↦ Real.exp (-α₁ * (τ - t)) * b τ) volume t s)
    (hu₀ : ∀ t ∈ Iic s, 0 ≤ u t) (huM : ∀ t ∈ Iic s, u t ≤ M)
    (hle : ∀ t ∈ Iic s, u t ≤ c * Real.exp (-α * (s - t)) +
      c₁ * (∫ τ in Iic t, Real.exp (-α * (t - τ)) * (b τ * u τ)) +
      c₂ * (∫ τ in t..s, Real.exp (-α * (τ - t)) * (b τ * u τ)))
    (hθ : ∀ t ∈ Iic s,
      c₁ * (∫ τ in Iic t, Real.exp (-α₁ * (t - τ)) * b τ) +
      c₂ * (∫ τ in t..s, Real.exp (-α₁ * (τ - t)) * b τ) ≤ θ₁) :
    ∀ t ∈ Iic s, u t ≤ (c / (1 - θ₁)) * Real.exp (-α₂ * (s - t)) := by
  let b' : ℝ → ℝ := fun r ↦ b (-r)
  let u' : ℝ → ℝ := fun r ↦ u (-r)
  have hmem : ∀ {r : ℝ}, r ∈ Ici (-s) → -r ∈ Iic s := fun {_} hr ↦ neg_le.mp hr
  have hmain := firstDichotomyInequality_Ici (t₀ := -s) (α := α) (α₁ := α₁) (α₂ := α₂)
    (c := c) (c₁ := c₂) (c₂ := c₁) (θ₁ := θ₁) (M := M)
    hα₁ hα₂ hα hc hc₂ hc₁ hθ₁ (b := b') (u := u') (fun _ hr ↦ hb₀ _ (hmem hr))
    (fun hc₂0 r hr ↦ by
      have hcomp : IntervalIntegrable
          (fun σ ↦ Real.exp (-α₁ * (-σ - -r)) * b (-σ)) volume (-s) r := by
        simpa only [neg_neg] using (IntervalIntegrable.iff_comp_neg (a := s) (b := -r)
          (f := fun τ ↦ Real.exp (-α₁ * (τ - -r)) * b τ)).mp
          (hb_int_right hc₂0 (-r) (hmem hr)).symm
      rwa [show (fun σ ↦ Real.exp (-α₁ * (r - σ)) * b' σ) =
        fun σ ↦ Real.exp (-α₁ * (-σ - -r)) * b (-σ) from funext fun σ ↦ by dsimp [b']; ring_nf])
    (fun hc₁0 r hr ↦ by
      have hcomp : IntegrableOn (fun σ ↦ Real.exp (-α₁ * (-r - -σ)) * b (-σ)) (Ioi r) := by
        rw [integrableOn_comp_neg_iff (f := fun τ ↦ Real.exp (-α₁ * (-r - τ)) * b τ)]
        simpa only [neg_preimage, neg_Ioi] using
          (hb_int_left hc₁0 (-r) (hmem hr)).mono_set Iio_subset_Iic_self
      rwa [show (fun σ ↦ Real.exp (-α₁ * (σ - r)) * b' σ) =
        fun σ ↦ Real.exp (-α₁ * (-r - -σ)) * b (-σ) from funext fun σ ↦ by dsimp [b']; ring_nf])
    (fun _ hr ↦ hu₀ _ (hmem hr)) (fun _ hr ↦ huM _ (hmem hr))
    (fun r hr ↦ by
      have hexp : Real.exp (-α * (r - -s)) = Real.exp (-α * (s - -r)) := by congr 1; ring
      dsimp only [b', u']
      rw [intervalIntegral_exp_sub_neg_comp_neg s r α (fun τ ↦ b τ * u τ),
        setIntegral_Ioi_exp_rev_comp_neg r α (fun τ ↦ b τ * u τ), hexp]
      linarith [hle (-r) (hmem hr)])
    (fun r hr ↦ by
      dsimp only [b']
      rw [intervalIntegral_exp_sub_neg_comp_neg s r α₁ b,
        setIntegral_Ioi_exp_rev_comp_neg r α₁ b, add_comm]
      exact hθ (-r) (hmem hr))
  intro t ht; have hres := hmain (-t) (neg_le_neg ht); dsimp only [u'] at hres
  rwa [neg_neg, show -t - -s = s - t by ring] at hres

/-- **Second exponential dichotomy integral inequality on compact intervals `[t₀, s]`**: proved by
time reversal `τ ↦ -τ` from `ODE.firstDichotomyInequality_Icc`. -/
theorem secondDichotomyInequality_Icc {t₀ s α α₁ α₂ c c₁ c₂ θ₁ M : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 ≤ α₂) (hα : α = α₁ + α₂)
    (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hθ₁ : θ₁ < 1)
    {b u : ℝ → ℝ}
    (hb_int : IntegrableOn b (Icc t₀ s))
    (hb₀ : ∀ t ∈ Icc t₀ s, 0 ≤ b t)
    (hu₀ : ∀ t ∈ Icc t₀ s, 0 ≤ u t) (huM : ∀ t ∈ Icc t₀ s, u t ≤ M)
    (hle : ∀ t ∈ Icc t₀ s, u t ≤ c * Real.exp (-α * (s - t)) +
      c₁ * (∫ τ in t₀..t, Real.exp (-α * (t - τ)) * (b τ * u τ)) +
      c₂ * (∫ τ in t..s, Real.exp (-α * (τ - t)) * (b τ * u τ)))
    (hθ : ∀ t ∈ Icc t₀ s,
      c₁ * (∫ τ in t₀..t, Real.exp (-α₁ * (t - τ)) * b τ) +
      c₂ * (∫ τ in t..s, Real.exp (-α₁ * (τ - t)) * b τ) ≤ θ₁) :
    ∀ t ∈ Icc t₀ s, u t ≤ (c / (1 - θ₁)) * Real.exp (-α₂ * (s - t)) := by
  let b' : ℝ → ℝ := fun r ↦ b (-r)
  let u' : ℝ → ℝ := fun r ↦ u (-r)
  have hmem : ∀ {r : ℝ}, r ∈ Icc (-s) (-t₀) → -r ∈ Icc t₀ s := fun {_} hr ↦
    ⟨le_neg.mp hr.2, neg_le.mp hr.1⟩
  have hb'_int : IntegrableOn b' (Icc (-s) (-t₀)) := by
    rw [integrableOn_comp_neg_iff]; simpa only [neg_preimage, neg_Icc, neg_neg] using hb_int
  have hmain := firstDichotomyInequality_Icc (t₀ := -s) (s := -t₀) (α := α) (α₁ := α₁) (α₂ := α₂)
    (c := c) (c₁ := c₂) (c₂ := c₁) (θ₁ := θ₁) (M := M)
    hα₁ hα₂ hα hc hc₂ hc₁ hθ₁ (b := b') (u := u') hb'_int
    (fun _ hr ↦ hb₀ _ (hmem hr)) (fun _ hr ↦ hu₀ _ (hmem hr)) (fun _ hr ↦ huM _ (hmem hr))
    (fun r hr ↦ by
      have hexp : Real.exp (-α * (r - -s)) = Real.exp (-α * (s - -r)) := by congr 1; ring
      dsimp only [b', u']
      rw [intervalIntegral_exp_sub_neg_comp_neg s r α (fun τ ↦ b τ * u τ),
        intervalIntegral_exp_rev_neg_comp_neg r t₀ α (fun τ ↦ b τ * u τ), hexp]
      linarith [hle (-r) (hmem hr)])
    (fun r hr ↦ by
      dsimp only [b']
      rw [intervalIntegral_exp_sub_neg_comp_neg s r α₁ b,
        intervalIntegral_exp_rev_neg_comp_neg r t₀ α₁ b, add_comm]
      exact hθ (-r) (hmem hr))
  intro t ht; have hres := hmain (-t) ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩; dsimp only [u'] at hres
  rwa [neg_neg, show -t - -s = s - t by ring] at hres

private lemma integrable_Iic_Ioi_of_expKernel {α₁ : ℝ} {b : ℝ → ℝ} {t : ℝ}
    (hb_int : Integrable (fun τ : ℝ ↦ Real.exp (-α₁ * |t - τ|) * b τ)) :
    IntegrableOn (fun τ ↦ Real.exp (-α₁ * (t - τ)) * b τ) (Iic t) ∧
    IntegrableOn (fun τ ↦ Real.exp (-α₁ * (τ - t)) * b τ) (Ioi t) :=
  ⟨hb_int.integrableOn.congr_fun (fun _ hτ ↦ by dsimp only; rw [abs_of_nonneg (sub_nonneg.mpr hτ)])
      measurableSet_Iic,
   hb_int.integrableOn.congr_fun
      (fun _ hτ ↦ by dsimp only; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hτ.le)])
      measurableSet_Ioi⟩

private lemma split_expKernelOp_eq {α₁ : ℝ} {b : ℝ → ℝ} {t : ℝ}
    (hb_int : Integrable (fun τ : ℝ ↦ Real.exp (-α₁ * |t - τ|) * b τ)) :
    (∫ τ in Iic t, Real.exp (-α₁ * (t - τ)) * b τ) +
      (∫ τ in Ioi t, Real.exp (-α₁ * (τ - t)) * b τ) = expKernelOp α₁ b t := by
  have h1' : (∫ τ in Iic t, Real.exp (-α₁ * (t - τ)) * b τ) =
      ∫ τ in Iic t, Real.exp (-α₁ * |t - τ|) * b τ :=
    setIntegral_congr_fun measurableSet_Iic fun _ hτ ↦ by rw [abs_of_nonneg (sub_nonneg.mpr hτ)]
  have h2' : (∫ τ in Ioi t, Real.exp (-α₁ * (τ - t)) * b τ) =
      ∫ τ in Ioi t, Real.exp (-α₁ * |t - τ|) * b τ :=
    setIntegral_congr_fun measurableSet_Ioi fun _ hτ ↦ by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hτ.le)]
  rw [h1', h2', ← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
    hb_int.integrableOn hb_int.integrableOn, Iic_union_Ioi, setIntegral_univ, expKernelOp_def]

/-- **First exponential dichotomy integral inequality via `ODE.expKernelOp`**: symmetric form
`c₁ = c₂ = K` under the whole-line convolution condition `K * expKernelOp α₁ b t ≤ θ₁ < 1`
together with integrability of the `α₁`-damped kernel on `ℝ`. -/
theorem firstDichotomyInequality_Ici_of_expKernelOp {t₀ α α₁ α₂ c K θ₁ M : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 ≤ α₂) (hα : α = α₁ + α₂)
    (hc : 0 ≤ c) (hK : 0 ≤ K) (hθ₁ : θ₁ < 1)
    {b u : ℝ → ℝ}
    (hb₀ : ∀ t : ℝ, 0 ≤ b t)
    (hb_int : ∀ t ∈ Ici t₀, Integrable (fun s : ℝ ↦ Real.exp (-α₁ * |t - s|) * b s))
    (hu₀ : ∀ t ∈ Ici t₀, 0 ≤ u t) (huM : ∀ t ∈ Ici t₀, u t ≤ M)
    (hle : ∀ t ∈ Ici t₀, u t ≤ c * Real.exp (-α * (t - t₀)) +
      K * (∫ τ in t₀..t, Real.exp (-α * (t - τ)) * (b τ * u τ)) +
      K * (∫ τ in Ioi t, Real.exp (-α * (τ - t)) * (b τ * u τ)))
    (hkernel : ∀ t ∈ Ici t₀, K * expKernelOp α₁ b t ≤ θ₁) :
    ∀ t ∈ Ici t₀, u t ≤ (c / (1 - θ₁)) * Real.exp (-α₂ * (t - t₀)) := by
  refine firstDichotomyInequality_Ici hα₁ hα₂ hα hc hK hK hθ₁ (fun t _ ↦ hb₀ t)
    (fun _ t ht ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
      ((integrable_Iic_Ioi_of_expKernel (hb_int t ht)).1.mono_set Ioc_subset_Iic_self))
    (fun _ t ht ↦ (integrable_Iic_Ioi_of_expKernel (hb_int t ht)).2) hu₀ huM hle fun t ht ↦ ?_
  have hsub : (∫ τ in t₀..t, Real.exp (-α₁ * (t - τ)) * b τ) ≤
      ∫ τ in Iic t, Real.exp (-α₁ * (t - τ)) * b τ := by
    rw [intervalIntegral.integral_of_le ht]
    exact setIntegral_mono_set (integrable_Iic_Ioi_of_expKernel (hb_int t ht)).1
      (Eventually.of_forall fun τ ↦ mul_nonneg (Real.exp_nonneg _) (hb₀ τ))
      Ioc_subset_Iic_self.eventuallySubset
  calc K * (∫ τ in t₀..t, Real.exp (-α₁ * (t - τ)) * b τ) +
        K * (∫ τ in Ioi t, Real.exp (-α₁ * (τ - t)) * b τ)
      ≤ K * (∫ τ in Iic t, Real.exp (-α₁ * (t - τ)) * b τ) +
        K * (∫ τ in Ioi t, Real.exp (-α₁ * (τ - t)) * b τ) := by gcongr
    _ = K * expKernelOp α₁ b t := by rw [← mul_add, split_expKernelOp_eq (hb_int t ht)]
    _ ≤ θ₁ := hkernel t ht

/-- **Second exponential dichotomy integral inequality via `ODE.expKernelOp`**: symmetric form
`c₁ = c₂ = K` on `(-∞, s]` under `K * expKernelOp α₁ b t ≤ θ₁ < 1` together with integrability
of the `α₁`-damped kernel on `ℝ`. -/
theorem secondDichotomyInequality_Iic_of_expKernelOp {s α α₁ α₂ c K θ₁ M : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 ≤ α₂) (hα : α = α₁ + α₂)
    (hc : 0 ≤ c) (hK : 0 ≤ K) (hθ₁ : θ₁ < 1)
    {b u : ℝ → ℝ}
    (hb₀ : ∀ t : ℝ, 0 ≤ b t)
    (hb_int : ∀ t ∈ Iic s, Integrable (fun τ : ℝ ↦ Real.exp (-α₁ * |t - τ|) * b τ))
    (hu₀ : ∀ t ∈ Iic s, 0 ≤ u t) (huM : ∀ t ∈ Iic s, u t ≤ M)
    (hle : ∀ t ∈ Iic s, u t ≤ c * Real.exp (-α * (s - t)) +
      K * (∫ τ in Iic t, Real.exp (-α * (t - τ)) * (b τ * u τ)) +
      K * (∫ τ in t..s, Real.exp (-α * (τ - t)) * (b τ * u τ)))
    (hkernel : ∀ t ∈ Iic s, K * expKernelOp α₁ b t ≤ θ₁) :
    ∀ t ∈ Iic s, u t ≤ (c / (1 - θ₁)) * Real.exp (-α₂ * (s - t)) := by
  refine secondDichotomyInequality_Iic hα₁ hα₂ hα hc hK hK hθ₁ (fun t _ ↦ hb₀ t)
    (fun _ t ht ↦ (integrable_Iic_Ioi_of_expKernel (hb_int t ht)).1)
    (fun _ t ht ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
      ((integrable_Iic_Ioi_of_expKernel (hb_int t ht)).2.mono_set Ioc_subset_Ioi_self))
    hu₀ huM hle fun t ht ↦ ?_
  have hsub : (∫ τ in t..s, Real.exp (-α₁ * (τ - t)) * b τ) ≤
      ∫ τ in Ioi t, Real.exp (-α₁ * (τ - t)) * b τ := by
    rw [intervalIntegral.integral_of_le ht]
    exact setIntegral_mono_set (integrable_Iic_Ioi_of_expKernel (hb_int t ht)).2
      (Eventually.of_forall fun τ ↦ mul_nonneg (Real.exp_nonneg _) (hb₀ τ))
      Ioc_subset_Ioi_self.eventuallySubset
  calc K * (∫ τ in Iic t, Real.exp (-α₁ * (t - τ)) * b τ) +
        K * (∫ τ in t..s, Real.exp (-α₁ * (τ - t)) * b τ)
      ≤ K * (∫ τ in Iic t, Real.exp (-α₁ * (t - τ)) * b τ) +
        K * (∫ τ in Ioi t, Real.exp (-α₁ * (τ - t)) * b τ) := by gcongr
    _ = K * expKernelOp α₁ b t := by rw [← mul_add, split_expKernelOp_eq (hb_int t ht)]
    _ ≤ θ₁ := hkernel t ht

/-- **First exponential dichotomy inequality under Coppel's unit-integral bound**. -/
theorem firstDichotomyInequality_Ici_of_bdd_unit_integral {t₀ α α₁ α₂ c K C θ₁ M : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 ≤ α₂) (hα : α = α₁ + α₂)
    (hc : 0 ≤ c) (hK : 0 ≤ K) (hθ₁ : θ₁ < 1)
    {b u : ℝ → ℝ}
    (hb_loc : LocallyIntegrable b volume) (hb₀ : ∀ t : ℝ, 0 ≤ b t)
    (hb_unit : ∀ r : ℝ, (∫ τ in r..(r + 1), b τ) ≤ C)
    (hKC : K * (2 / (1 - Real.exp (-α₁)) * C) ≤ θ₁)
    (hu₀ : ∀ t ∈ Ici t₀, 0 ≤ u t) (huM : ∀ t ∈ Ici t₀, u t ≤ M)
    (hle : ∀ t ∈ Ici t₀, u t ≤ c * Real.exp (-α * (t - t₀)) +
      K * (∫ τ in t₀..t, Real.exp (-α * (t - τ)) * (b τ * u τ)) +
      K * (∫ τ in Ioi t, Real.exp (-α * (τ - t)) * (b τ * u τ))) :
    ∀ t ∈ Ici t₀, u t ≤ (c / (1 - θ₁)) * Real.exp (-α₂ * (t - t₀)) :=
  firstDichotomyInequality_Ici_of_expKernelOp hα₁ hα₂ hα hc hK hθ₁ hb₀
    (fun t _ ↦ integrable_exp_neg_mul_abs_mul_of_bdd_unit_integral hα₁ hb_loc
      (ae_of_all _ hb₀) hb_unit t)
    hu₀ huM hle fun t _ ↦
      (mul_le_mul_of_nonneg_left
        (expKernelOp_le_of_bdd_unit_integral hα₁ hb_loc (ae_of_all _ hb₀) hb_unit t) hK).trans
        hKC

/-- **Second exponential dichotomy inequality under Coppel's unit-integral bound**. -/
theorem secondDichotomyInequality_Iic_of_bdd_unit_integral {s α α₁ α₂ c K C θ₁ M : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 ≤ α₂) (hα : α = α₁ + α₂)
    (hc : 0 ≤ c) (hK : 0 ≤ K) (hθ₁ : θ₁ < 1)
    {b u : ℝ → ℝ}
    (hb_loc : LocallyIntegrable b volume) (hb₀ : ∀ t : ℝ, 0 ≤ b t)
    (hb_unit : ∀ r : ℝ, (∫ τ in r..(r + 1), b τ) ≤ C)
    (hKC : K * (2 / (1 - Real.exp (-α₁)) * C) ≤ θ₁)
    (hu₀ : ∀ t ∈ Iic s, 0 ≤ u t) (huM : ∀ t ∈ Iic s, u t ≤ M)
    (hle : ∀ t ∈ Iic s, u t ≤ c * Real.exp (-α * (s - t)) +
      K * (∫ τ in Iic t, Real.exp (-α * (t - τ)) * (b τ * u τ)) +
      K * (∫ τ in t..s, Real.exp (-α * (τ - t)) * (b τ * u τ))) :
    ∀ t ∈ Iic s, u t ≤ (c / (1 - θ₁)) * Real.exp (-α₂ * (s - t)) :=
  secondDichotomyInequality_Iic_of_expKernelOp hα₁ hα₂ hα hc hK hθ₁ hb₀
    (fun t _ ↦ integrable_exp_neg_mul_abs_mul_of_bdd_unit_integral hα₁ hb_loc
      (ae_of_all _ hb₀) hb_unit t)
    hu₀ huM hle fun t _ ↦
      (mul_le_mul_of_nonneg_left
        (expKernelOp_le_of_bdd_unit_integral hα₁ hb_loc (ae_of_all _ hb₀) hb_unit t) hK).trans
        hKC

end DichotomyInequalities

/-! ### 3. Positive Attainment Witness and Negative Sharpness Counterexample -/

section Witnesses

private lemma intervalIntegral_exp_dichotomy_eval (α γ t₀ t : ℝ) (hαγ : α - γ ≠ 0) :
    (∫ τ in t₀..t, Real.exp (-α * (t - τ)) * (1 * Real.exp (-γ * τ))) =
      Real.exp (-α * t) * ((Real.exp ((α - γ) * t) - Real.exp ((α - γ) * t₀)) / (α - γ)) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ Real.exp ((α - γ) * y) / (α - γ))
      (Real.exp ((α - γ) * x)) x := fun x ↦ by
    simpa [mul_comm (α - γ) x, mul_div_cancel_right₀ _ hαγ] using
      (((hasDerivAt_id x).const_mul (α - γ)).exp).div_const (α - γ)
  have hrew : (fun τ : ℝ ↦ Real.exp (-α * (t - τ)) * (1 * Real.exp (-γ * τ))) =
      fun τ : ℝ ↦ Real.exp (-α * t) * Real.exp ((α - γ) * τ) := by
    ext τ; rw [one_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hderiv x)
    ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp ((α - γ) * x)).intervalIntegrable t₀ t)]
  ring_nf

private lemma setIntegral_Ioi_exp_dichotomy_eval (α γ t : ℝ) (hαγ : 0 < α + γ) :
    (∫ τ in Ioi t, Real.exp (-α * (τ - t)) * (1 * Real.exp (-γ * τ))) =
      Real.exp (-γ * t) / (α + γ) := by
  have hrew : (fun τ : ℝ ↦ Real.exp (-α * (τ - t)) * (1 * Real.exp (-γ * τ))) =
      fun τ : ℝ ↦ Real.exp (α * t) * Real.exp (-(α + γ) * τ) := by
    ext τ; rw [one_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [hrew, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hαγ) t, neg_div_neg_eq,
    ← mul_div_assoc, ← Real.exp_add, show α * t + -(α + γ) * t = -γ * t by ring]

/-- **Positive exact-solution and exponential-decay witness**: on `[0, ∞)` with `α = 5`, `α₁ = 4`,
`α₂ = 1`, `c = 4 / 5`, `K = 8 / 5`, `θ₁ = 4 / 5`, and `b ≡ 1`, `u t = exp (-3 * t)` attains exact
equality in the dichotomy integral equation, satisfies `K * expKernelOp 4 b t = 4 / 5`, and obeys
the conclusion `u t ≤ 4 * Real.exp (-t)` of `ODE.firstDichotomyInequality_Ici_of_expKernelOp`. -/
theorem firstDichotomyInequality_exp_witness :
    let b : ℝ → ℝ := fun _ ↦ 1
    let u : ℝ → ℝ := fun t ↦ Real.exp (-3 * t)
    (∀ t ∈ Ici (0 : ℝ),
      u t = (4 / 5 : ℝ) * Real.exp (-5 * t) +
        (8 / 5 : ℝ) * (∫ τ in (0 : ℝ)..t, Real.exp (-5 * (t - τ)) * (b τ * u τ)) +
        (8 / 5 : ℝ) * (∫ τ in Ioi t, Real.exp (-5 * (τ - t)) * (b τ * u τ))) ∧
    (∀ t : ℝ, (8 / 5 : ℝ) * expKernelOp 4 b t = 4 / 5) ∧
    (∀ t ∈ Ici (0 : ℝ), u t ≤ 4 * Real.exp (-t)) := by
  dsimp only
  have heq : ∀ t ∈ Ici (0 : ℝ), Real.exp (-3 * t) =
      (4 / 5 : ℝ) * Real.exp (-5 * t) +
        (8 / 5 : ℝ) * (∫ τ in (0 : ℝ)..t, Real.exp (-5 * (t - τ)) * (1 * Real.exp (-3 * τ))) +
        (8 / 5 : ℝ) * (∫ τ in Ioi t, Real.exp (-5 * (τ - t)) * (1 * Real.exp (-3 * τ))) := by
    intro t _
    rw [intervalIntegral_exp_dichotomy_eval 5 3 0 t (by norm_num),
      setIntegral_Ioi_exp_dichotomy_eval 5 3 t (by norm_num)]
    norm_num [Real.exp_zero]
    have hmul : Real.exp (-(5 * t)) * Real.exp (2 * t) = Real.exp (-(3 * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hterm : (8 / 5 : ℝ) * (Real.exp (-(5 * t)) * ((Real.exp (2 * t) - 1) / 2)) =
        4 / 5 * Real.exp (-(3 * t)) - 4 / 5 * Real.exp (-(5 * t)) := by
      calc (8 / 5 : ℝ) * (Real.exp (-(5 * t)) * ((Real.exp (2 * t) - 1) / 2))
          = 4 / 5 * (Real.exp (-(5 * t)) * Real.exp (2 * t)) - 4 / 5 * Real.exp (-(5 * t)) := by
            ring
        _ = 4 / 5 * Real.exp (-(3 * t)) - 4 / 5 * Real.exp (-(5 * t)) := by rw [hmul]
    linarith
  have hker : ∀ t : ℝ, (8 / 5 : ℝ) * expKernelOp 4 (fun _ ↦ 1) t = 4 / 5 := fun t ↦ by
    rw [expKernelOp_const (by norm_num) 1 t]; norm_num
  have hbound : ∀ t ∈ Ici (0 : ℝ), Real.exp (-3 * t) ≤ 4 * Real.exp (-t) := by
    have h := firstDichotomyInequality_Ici_of_expKernelOp (t₀ := 0) (α := 5) (α₁ := 4) (α₂ := 1)
      (c := 4 / 5) (K := 8 / 5) (θ₁ := 4 / 5) (M := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (b := fun _ ↦ 1) (u := fun t ↦ Real.exp (-3 * t)) (fun _ ↦ zero_le_one)
      (fun t _ ↦ integrable_exp_neg_mul_abs_mul_of_bdd_unit_integral (C := 1) (by norm_num)
        continuous_const.locallyIntegrable (ae_of_all _ fun _ ↦ zero_le_one) (fun r ↦ by simp) t)
      (fun _ _ ↦ Real.exp_nonneg _) (fun t ht ↦ Real.exp_le_one_iff.mpr (by nlinarith [ht.out]))
      (fun t ht ↦ by rw [sub_zero]; exact (heq t ht).le) (fun t _ ↦ (hker t).le)
    intro t ht; have ht' := h t ht; norm_num at ht'
    simpa only [sub_zero, neg_mul, one_mul] using ht'
  exact ⟨heq, hker, hbound⟩

/-- **Negative hypothesis-sharpness witness**: the hypothesis `0 ≤ α₂` cannot be omitted from
`ODE.firstDichotomyInequality_Ici` or `ODE.firstDichotomyInequality_Ici_of_expKernelOp`. With
`α = 1`, `α₁ = 3`, `α₂ = -2`, `c = 1`, `K = 1`, `θ₁ = 2 / 3`, `b ≡ 1`, and `u ≡ 100` on `[0, ∞)`,
every hypothesis holds except `0 ≤ α₂`, yet
`u 0 = 100 > 3 = (c / (1 - θ₁)) * Real.exp (-α₂ * 0)`. -/
theorem not_firstDichotomyInequality_of_neg_alpha₂ :
    ∃ (t₀ α α₁ α₂ c K θ₁ M : ℝ) (b u : ℝ → ℝ),
      0 < α₁ ∧ α₂ < 0 ∧ α = α₁ + α₂ ∧ 0 ≤ c ∧ 0 ≤ K ∧ θ₁ < 1 ∧
      (∀ t : ℝ, 0 ≤ b t) ∧
      (∀ t ∈ Ici t₀, Integrable (fun s : ℝ ↦ Real.exp (-α₁ * |t - s|) * b s)) ∧
      (∀ t ∈ Ici t₀, 0 ≤ u t ∧ u t ≤ M) ∧
      (∀ t ∈ Ici t₀, u t ≤ c * Real.exp (-α * (t - t₀)) +
        K * (∫ τ in t₀..t, Real.exp (-α * (t - τ)) * (b τ * u τ)) +
        K * (∫ τ in Ioi t, Real.exp (-α * (τ - t)) * (b τ * u τ))) ∧
      (∀ t ∈ Ici t₀, K * expKernelOp α₁ b t ≤ θ₁) ∧
      ∃ t ∈ Ici t₀, (c / (1 - θ₁)) * Real.exp (-α₂ * (t - t₀)) < u t := by
  refine ⟨0, 1, 3, -2, 1, 1, 2 / 3, 100, (fun _ ↦ 1), (fun _ ↦ 100),
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ ↦ zero_le_one, ?_, fun _ _ ↦ ⟨by norm_num, le_rfl⟩, ?_, ?_, ⟨0, self_mem_Ici, ?_⟩⟩
  · exact fun t _ ↦ integrable_exp_neg_mul_abs_mul_of_bdd_unit_integral (C := 1) (by norm_num)
      continuous_const.locallyIntegrable (ae_of_all _ fun _ ↦ zero_le_one) (fun r ↦ by simp) t
  · intro t ht
    have h1 : (∫ τ in (0 : ℝ)..t, Real.exp (-1 * (t - τ)) * (1 * 100)) =
        100 * (1 - Real.exp (-t)) := by
      have hrw : (fun τ : ℝ ↦ Real.exp (-1 * (t - τ)) * (1 * (100 : ℝ))) =
          fun τ ↦ 100 * (Real.exp (-1 * (t - τ)) * (1 * Real.exp (-0 * τ))) := by ext τ; simp; ring
      rw [hrw, intervalIntegral.integral_const_mul, intervalIntegral_exp_dichotomy_eval 1 0 0 t
        (by norm_num)]
      simp only [sub_zero, one_mul, neg_mul, mul_zero, Real.exp_zero, div_one, mul_sub, mul_one]
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]; ring
    have h2 : (∫ τ in Ioi t, Real.exp (-1 * (τ - t)) * (1 * 100)) = 100 := by
      have hrw : (fun τ : ℝ ↦ Real.exp (-1 * (τ - t)) * (1 * (100 : ℝ))) =
          fun τ ↦ 100 * (Real.exp (-1 * (τ - t)) * (1 * Real.exp (-0 * τ))) := by ext τ; simp; ring
      rw [hrw, integral_const_mul, setIntegral_Ioi_exp_dichotomy_eval 1 0 t (by norm_num)]; norm_num
    have hexp1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
    dsimp only; rw [sub_zero, h1, h2, show (-1 : ℝ) * t = -t by ring]; linarith
  · intro t _; rw [expKernelOp_const (by norm_num) 1 t]; norm_num
  · norm_num

end Witnesses

end ODE
