/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.Function.Lp.Linfty.Algebra

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Indicator
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Multiplication Operators on `Lᵖ(μ)` Spaces and Two-Set Integral Equality

An essentially bounded symbol `a : Lp 𝕜 ∞ μ` over a nontrivially normed field `𝕜` acts on
`Lp E p μ` (`1 ≤ p ≤ ∞`) by pointwise scalar multiplication via Mathlib's Hölder bilinear map
`ContinuousLinearMap.holderL`. This file develops the general `Lᵖ` multiplication operator API,
its exact operator norm and automatic `L∞` boundedness converse on sigma-finite measure spaces
with nontrivial target, and a general two-set `Lᵖ` integral equality characterization valid for
all exponents `0 ≤ p ≤ ∞`.

## Main declarations

* `MeasureTheory.Lp.coeFn_aeval_lpInfty`: polynomial functional calculus `Polynomial.aeval a F`
  in `Lp 𝕜 ∞ μ` acts pointwise almost everywhere as `t ↦ Polynomial.eval (a t) F`.
* `MeasureTheory.Lp.mulOp`: the bounded `𝕜`-linear multiplication operator on `Lp E p μ`
  (`1 ≤ p ≤ ∞`) induced by a symbol `a : Lp 𝕜 ∞ μ`.
* `MeasureTheory.Lp.mulOp_def`, `MeasureTheory.Lp.coeFn_mulOp`,
  `MeasureTheory.Lp.mulOp_apply_eq_smul`, `MeasureTheory.Lp.mulOp_eq_iff`: definitional and
  evaluation API for `Lp.mulOp`.
* `MeasureTheory.Lp.norm_mulOp_apply_le`, `MeasureTheory.Lp.norm_mulOp_le`,
  `MeasureTheory.Lp.mulOp_zero`, `MeasureTheory.Lp.mulOp_add`, `MeasureTheory.Lp.mulOp_sub`,
  `MeasureTheory.Lp.mulOp_neg`, `MeasureTheory.Lp.mulOp_smul`, `MeasureTheory.Lp.mulOp_one`,
  `MeasureTheory.Lp.mulOp_mul`, `MeasureTheory.Lp.mulOp_comp_mulOp`, `MeasureTheory.Lp.mulOp_pow`,
  `MeasureTheory.Lp.mulOp_algebraMap`, `MeasureTheory.Lp.commute_mulOp`: norm bounds and algebraic
  properties of `Lp.mulOp`.
* `MeasureTheory.Lp.mulOpAlgHom`, `MeasureTheory.Lp.mulOpAlgHom_apply`,
  `MeasureTheory.Lp.aeval_mulOp`, `MeasureTheory.Lp.coeFn_aeval_mulOp`,
  `MeasureTheory.Lp.coeFn_aeval_mulOp_self`: the unital `𝕜`-algebra homomorphism from `Lp 𝕜 ∞ μ`
  into `Lp E p μ →L[𝕜] Lp E p μ` and polynomial functional calculus.
* `MeasureTheory.eLpNorm_le_ofReal_opNorm_of_ae_eq_smul`,
  `MeasureTheory.memLp_top_of_ae_eq_smul`, `MeasureTheory.eq_mulOp_of_ae_eq_smul`,
  `MeasureTheory.norm_eq_eLpNorm_top_of_ae_eq_smul`,
  `MeasureTheory.eq_zero_iff_ae_eq_zero_of_ae_eq_smul`,
  `MeasureTheory.memLp_top_of_ae_eq_mul`, `MeasureTheory.eq_mulOp_of_ae_eq_mul`: automatic `L∞`
  boundedness converse for bounded operators acting as pointwise scalar multiplication on `Lp E p μ`
  for all `1 ≤ p ≤ ∞` on a sigma-finite measure space with nontrivial `E`.
* `MeasureTheory.Lp.norm_mulOp`, `MeasureTheory.Lp.mulOp_eq_zero_iff`,
  `MeasureTheory.Lp.mulOp_injective`, `MeasureTheory.Lp.mulOp_eq_mulOp_iff`: exact operator norm
  `‖mulOp a‖ = ‖a‖` and injectivity for all `1 ≤ p ≤ ∞` on `[SigmaFinite μ] [Nontrivial E]`.
* `MeasureTheory.integrableOn_of_forall_lp_mul`, `MeasureTheory.forall_lp_setIntegral_eq_iff`:
  integrability extraction and two-set `Lᵖ(μ)` integral equality characterization for all
  `0 ≤ p ≤ ∞`.
* `MeasureTheory.Lp.unitIccIndicatorLinfty`,
  `MeasureTheory.Lp.norm_mulOp_unitIccIndicatorLinfty`,
  `MeasureTheory.Lp.mulOp_unitIccIndicatorLinfty_ne_zero`,
  `MeasureTheory.not_memLp_top_id_volume`,
  `MeasureTheory.not_exists_clm_ae_eq_id_mul_volume`: concrete positive and negative witnesses on
  `(ℝ, volume)`.
-/

public section

noncomputable section

open scoped ENNReal Polynomial

namespace MeasureTheory

section LinftyAeval

variable {α 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α} [NormedField 𝕜]

/-- Polynomial evaluation `Polynomial.aeval a F` in `Lp 𝕜 ∞ μ` agrees almost everywhere with
pointwise evaluation `t ↦ Polynomial.eval (a t) F`. -/
theorem Lp.coeFn_aeval_lpInfty (a : Lp 𝕜 ∞ μ) (F : 𝕜[X]) :
    (Polynomial.aeval a F : α → 𝕜) =ᵐ[μ] fun t ↦ Polynomial.eval (a t) F := by
  induction F using Polynomial.induction_on with
  | C c =>
    simpa [Polynomial.aeval_C, Polynomial.eval_C] using
      Lp.coeFn_algebraMap (R := 𝕜) (μ := μ) c
  | add p q hp hq =>
    filter_upwards [map_add (Polynomial.aeval a) p q ▸ Lp.coeFn_add _ _, hp, hq] with t ht hp' hq'
    simpa [Polynomial.eval_add, Pi.add_apply] using ht.trans (congrArg₂ (· + ·) hp' hq')
  | monomial n c ih =>
    have hmul : ⇑(Polynomial.aeval a (Polynomial.C c * Polynomial.X ^ n) * a) =ᵐ[μ]
        fun t ↦ Polynomial.eval (a t) (Polynomial.C c * Polynomial.X ^ n) * a t := by
      filter_upwards [Lp.coeFn_mul (Polynomial.aeval a (Polynomial.C c * Polynomial.X ^ n)) a, ih]
        with t h1 h2
      rw [h1, Pi.mul_apply, h2]
    filter_upwards [hmul] with t ht
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_X]
    exact ht

end LinftyAeval

namespace Lp

open ContinuousLinearMap

section MulOp

variable {α 𝕜 E : Type*} [MeasurableSpace α] {μ : Measure α}
variable [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Pointwise scalar multiplication by an essentially bounded symbol `a : Lp 𝕜 ∞ μ`, realized as a
bounded `𝕜`-linear operator on `Lp E p μ` for any `1 ≤ p ≤ ∞`. -/
def mulOp (a : Lp 𝕜 ∞ μ) : Lp E p μ →L[𝕜] Lp E p μ :=
  (ContinuousLinearMap.lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] E →L[𝕜] E).holderL μ ∞ p p a

/-- Definitional unfolding lemma for `MeasureTheory.Lp.mulOp`. -/
theorem mulOp_def (a : Lp 𝕜 ∞ μ) :
    mulOp (E := E) (p := p) a =
      (ContinuousLinearMap.lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] E →L[𝕜] E).holderL μ ∞ p p a := by
  rfl

/-- Applying `mulOp a` to `f : Lp E p μ` multiplies pointwise by `a` almost everywhere. -/
theorem coeFn_mulOp (a : Lp 𝕜 ∞ μ) (f : Lp E p μ) :
    (mulOp a f : α → E) =ᵐ[μ] fun x ↦ a x • f x := by
  simpa only [mulOp, ContinuousLinearMap.holderL_apply_apply,
    ContinuousLinearMap.lsmul_apply] using
    (ContinuousLinearMap.lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] E →L[𝕜] E).coeFn_holder (r := p) a f

/-- Applying `mulOp a` agrees with heterogeneous `Lp` scalar multiplication `a • f`. -/
theorem mulOp_apply_eq_smul (a : Lp 𝕜 ∞ μ) (f : Lp E p μ) :
    mulOp a f = a • f := by
  apply Lp.ext
  exact (coeFn_mulOp a f).trans (coeFn_lpSMul (r := p) a f).symm

/-- `mulOp a f = g` if and only if `fun x ↦ a x • f x` agrees with `g` almost everywhere. -/
theorem mulOp_eq_iff (a : Lp 𝕜 ∞ μ) (f g : Lp E p μ) :
    mulOp a f = g ↔ (fun x ↦ a x • f x) =ᵐ[μ] g := by
  rw [Lp.ext_iff]
  exact ⟨fun h ↦ (coeFn_mulOp a f).symm.trans h, fun h ↦ (coeFn_mulOp a f).trans h⟩

/-- Applying `mulOp a` scales the `Lᵖ` norm by at most `‖a‖`. -/
theorem norm_mulOp_apply_le (a : Lp 𝕜 ∞ μ) (f : Lp E p μ) :
    ‖mulOp a f‖ ≤ ‖a‖ * ‖f‖ := by
  rw [mulOp_apply_eq_smul]
  exact Lp.norm_smul_le a f

/-- The operator norm of `mulOp a` is bounded above by the `L∞` norm of `a`. -/
theorem norm_mulOp_le (a : Lp 𝕜 ∞ μ) :
    ‖mulOp (E := E) (p := p) a‖ ≤ ‖a‖ :=
  opNorm_le_bound _ (norm_nonneg a) (norm_mulOp_apply_le a)

@[simp]
theorem mulOp_zero : mulOp (E := E) (p := p) (0 : Lp 𝕜 ∞ μ) = 0 := by
  simp [mulOp]

@[simp]
theorem mulOp_add (a b : Lp 𝕜 ∞ μ) :
    mulOp (E := E) (p := p) (a + b) = mulOp a + mulOp b := by
  simp [mulOp]

@[simp]
theorem mulOp_sub (a b : Lp 𝕜 ∞ μ) :
    mulOp (E := E) (p := p) (a - b) = mulOp a - mulOp b := by
  simp [mulOp]

@[simp]
theorem mulOp_neg (a : Lp 𝕜 ∞ μ) :
    mulOp (E := E) (p := p) (-a) = -mulOp a := by
  simp [mulOp]

@[simp]
theorem mulOp_smul (c : 𝕜) (a : Lp 𝕜 ∞ μ) :
    mulOp (E := E) (p := p) (c • a) = c • mulOp a := by
  simp [mulOp]

/-- A symbol equal almost everywhere to a constant `c` acts as scalar multiplication by `c`. -/
theorem mulOp_of_ae_eq_const {a : Lp 𝕜 ∞ μ} {c : 𝕜} (ha : a =ᵐ[μ] fun _ ↦ c) :
    mulOp (E := E) (p := p) a = c • (1 : Lp E p μ →L[𝕜] Lp E p μ) := by
  ext f
  filter_upwards [coeFn_mulOp a f, Lp.coeFn_smul c f, ha] with x h hf ha'
  simp [h, hf, ha']

@[simp]
theorem mulOp_one : mulOp (E := E) (p := p) (1 : Lp 𝕜 ∞ μ) = 1 :=
  (mulOp_of_ae_eq_const (E := E) (p := p) (coeFn_one (E := 𝕜) (μ := μ))).trans (one_smul 𝕜 _)

/-- Composing multiplication operators multiplies their symbols. -/
theorem mulOp_comp_mulOp (a b : Lp 𝕜 ∞ μ) :
    mulOp (E := E) (p := p) a ∘L mulOp b = mulOp (a * b) := by
  ext f
  filter_upwards [coeFn_mulOp a (mulOp b f), coeFn_mulOp b f,
    coeFn_mulOp (a * b) f, coeFn_mul a b] with x ha hb hab hmul
  simp only [comp_apply, ha, hb, hab, hmul, Pi.mul_apply]
  rw [smul_smul]

@[simp]
theorem mulOp_mul (a b : Lp 𝕜 ∞ μ) :
    mulOp (E := E) (p := p) (a * b) = mulOp a * mulOp b :=
  (mulOp_comp_mulOp (E := E) (p := p) a b).symm

@[simp]
theorem mulOp_pow (a : Lp 𝕜 ∞ μ) (n : ℕ) :
    mulOp (E := E) (p := p) (a ^ n) = mulOp a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]

@[simp]
theorem mulOp_algebraMap (c : 𝕜) :
    mulOp (E := E) (p := p) (algebraMap 𝕜 (Lp 𝕜 ∞ μ) c) =
      algebraMap 𝕜 (Lp E p μ →L[𝕜] Lp E p μ) c := by
  conv_rhs => rw [Algebra.algebraMap_eq_smul_one]
  exact mulOp_of_ae_eq_const (by simpa using coeFn_algebraMap (R := 𝕜) (μ := μ) c)

/-- Multiplication operators commute with one another. -/
theorem commute_mulOp (a b : Lp 𝕜 ∞ μ) :
    Commute (mulOp (E := E) (p := p) a) (mulOp b) := by
  rw [commute_iff_eq, ← mulOp_mul, ← mulOp_mul, mul_comm]

/-- Multiplication by a symbol of norm `1` almost everywhere preserves the `Lᵖ` norm. -/
theorem norm_mulOp_apply_of_ae_norm_eq_one {u : Lp 𝕜 ∞ μ}
    (hu : ∀ᵐ x ∂μ, ‖u x‖ = 1) (f : Lp E p μ) :
    ‖mulOp u f‖ = ‖f‖ := by
  have h : ∀ᵐ x ∂μ, ‖mulOp u f x‖ = ‖f x‖ := by
    filter_upwards [coeFn_mulOp u f, hu] with x hx hux
    rw [hx, norm_smul, hux, one_mul]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ hx ↦ hx.le))
    (Lp.norm_le_norm_of_ae_le (h.mono fun _ hx ↦ hx.ge))

/-- The unital `𝕜`-algebra homomorphism sending a symbol `a : Lp 𝕜 ∞ μ` to the multiplication
operator `mulOp a` on `Lp E p μ`. -/
def mulOpAlgHom : Lp 𝕜 ∞ μ →ₐ[𝕜] (Lp E p μ →L[𝕜] Lp E p μ) where
  toFun := mulOp (E := E) (p := p)
  map_one' := mulOp_one
  map_mul' := mulOp_mul
  map_zero' := mulOp_zero
  map_add' := mulOp_add
  commutes' := mulOp_algebraMap

@[simp]
theorem mulOpAlgHom_apply (a : Lp 𝕜 ∞ μ) :
    mulOpAlgHom (E := E) (p := p) a = mulOp a := by
  rfl

/-- Polynomial functional calculus intertwines with `mulOp`. -/
theorem aeval_mulOp (a : Lp 𝕜 ∞ μ) (F : 𝕜[X]) :
    Polynomial.aeval (mulOp (E := E) (p := p) a) F =
      mulOp (E := E) (p := p) (Polynomial.aeval a F) := by
  simpa only [mulOpAlgHom_apply] using
    Polynomial.aeval_algHom_apply (mulOpAlgHom (E := E) (p := p)) a F

/-- Applying a polynomial of `mulOp a` to `f : Lp E p μ` acts pointwise almost everywhere as
`t ↦ Polynomial.eval (a t) F • f t`. -/
theorem coeFn_aeval_mulOp (a : Lp 𝕜 ∞ μ) (F : 𝕜[X]) (f : Lp E p μ) :
    ((Polynomial.aeval (mulOp (E := E) (p := p) a) F) f : α → E) =ᵐ[μ]
      fun t ↦ Polynomial.eval (a t) F • f t := by
  rw [aeval_mulOp]
  filter_upwards [coeFn_mulOp (Polynomial.aeval a F) f, coeFn_aeval_lpInfty a F] with t h1 h2
  rw [h1, h2]

/-- Scalar specialization (`E = 𝕜`) of `coeFn_aeval_mulOp`, written with pointwise product `*`. -/
theorem coeFn_aeval_mulOp_self (a : Lp 𝕜 ∞ μ) (F : 𝕜[X]) (f : Lp 𝕜 p μ) :
    ((Polynomial.aeval (mulOp (E := 𝕜) (p := p) a) F) f : α → 𝕜) =ᵐ[μ]
      fun t ↦ Polynomial.eval (a t) F * f t :=
  coeFn_aeval_mulOp (E := 𝕜) a F f

end MulOp

end Lp

section BoundednessConverse

variable {α 𝕜 E : Type*} [MeasurableSpace α] {μ : Measure α}
variable [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- On a sigma-finite measure space with nontrivial target `E`, if a bounded operator `B` on
`Lp E p μ` (`1 ≤ p ≤ ∞`) acts as pointwise scalar multiplication by a strongly measurable `b`,
then the set `{x | c < ‖b x‖}` has measure zero whenever `‖B‖ < c`. -/
private theorem measure_lt_eq_zero_of_ae_eq_smul [SigmaFinite μ] [Nontrivial E]
    {B : Lp E p μ →L[𝕜] Lp E p μ} {b : α → 𝕜} (hb : StronglyMeasurable b)
    (hB : ∀ f : Lp E p μ, (B f : α → E) =ᵐ[μ] fun x ↦ b x • f x) {c : ℝ} (hc : ‖B‖ < c) :
    μ {x | c < ‖b x‖} = 0 := by
  by_contra hμs
  have hc_nonneg : 0 ≤ c := (norm_nonneg B).trans hc.le
  have hs : MeasurableSet {x | c < ‖b x‖} := measurableSet_lt measurable_const hb.norm.measurable
  obtain ⟨t, ht, hts, hμt_pos, hμt_top⟩ :=
    Measure.exists_subset_measure_lt_top hs (pos_iff_ne_zero.mpr hμs)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  set f : Lp E p μ := indicatorConstLp p ht hμt_top.ne v
  set g : Lp ℝ p μ := indicatorConstLp p ht hμt_top.ne (c * ‖v‖)
  have hpoint : ∀ᵐ x ∂μ, ‖g x‖ ≤ ‖B f x‖ := by
    filter_upwards [hB f, indicatorConstLp_coeFn (p := p) (hs := ht) (hμs := hμt_top.ne) (c := v),
      indicatorConstLp_coeFn (p := p) (hs := ht) (hμs := hμt_top.ne) (c := c * ‖v‖)]
      with x hBx hf hg
    rw [hBx, hf, hg]
    by_cases hx : x ∈ t
    · have hcx : c ≤ ‖b x‖ := le_of_lt (hts hx)
      simp only [Set.indicator_of_mem hx, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hc_nonneg (norm_nonneg v))]
      gcongr
    · simp [Set.indicator_of_notMem hx]
  have hfg : c * ‖f‖ = ‖g‖ := by
    rw [norm_indicatorConstLp' hp0 hμt_pos.ne', norm_indicatorConstLp' hp0 hμt_pos.ne',
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc_nonneg (norm_nonneg v)), mul_assoc]
  have hμt_real_pos : 0 < μ.real t := ENNReal.toReal_pos hμt_pos.ne' hμt_top.ne
  have hf_pos : 0 < ‖f‖ := by
    rw [norm_indicatorConstLp' hp0 hμt_pos.ne']
    exact mul_pos (norm_pos_iff.mpr hv) (Real.rpow_pos_of_pos hμt_real_pos _)
  have hle : c * ‖f‖ ≤ ‖B‖ * ‖f‖ := by
    calc c * ‖f‖ = ‖g‖ := hfg
      _ ≤ ‖B f‖ := Lp.norm_le_norm_of_ae_le hpoint
      _ ≤ ‖B‖ * ‖f‖ := B.le_opNorm f
  exact not_le_of_gt hc (le_of_mul_le_mul_right hle hf_pos)

/-- If a bounded operator `B` on `Lp E p μ` (`1 ≤ p ≤ ∞`, `μ` sigma-finite, `E` nontrivial) acts
almost everywhere as pointwise scalar multiplication by an a.e. strongly measurable function
`b : α → 𝕜`, then `eLpNorm b ∞ μ ≤ ENNReal.ofReal ‖B‖`. -/
theorem eLpNorm_le_ofReal_opNorm_of_ae_eq_smul [SigmaFinite μ] [Nontrivial E]
    {B : Lp E p μ →L[𝕜] Lp E p μ} {b : α → 𝕜} (hb : AEStronglyMeasurable b μ)
    (hB : ∀ f : Lp E p μ, (B f : α → E) =ᵐ[μ] fun x ↦ b x • f x) :
    eLpNorm b ∞ μ ≤ ENNReal.ofReal ‖B‖ := by
  set b' := hb.mk b
  have hb'_sm : StronglyMeasurable b' := hb.stronglyMeasurable_mk
  have hb_eq : b =ᵐ[μ] b' := hb.ae_eq_mk
  have hB' : ∀ f : Lp E p μ, (B f : α → E) =ᵐ[μ] fun x ↦ b' x • f x := fun f ↦ by
    filter_upwards [hB f, hb_eq] with x hx hbe
    rw [hx, hbe]
  have hsub : {x | ‖B‖ < ‖b' x‖} ⊆ ⋃ n : ℕ, {x | ‖B‖ + ((n : ℝ) + 1)⁻¹ < ‖b' x‖} := by
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    simp only [Set.mem_ofPred_eq]
    rw [one_div] at hn
    linarith
  have hnull : μ {x | ‖B‖ < ‖b' x‖} = 0 := by
    refine measure_mono_null hsub (measure_iUnion_null fun n ↦ ?_)
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    exact measure_lt_eq_zero_of_ae_eq_smul hb'_sm hB' (lt_add_of_pos_right ‖B‖ hpos)
  have hae : ∀ᵐ x ∂μ, ‖b' x‖ ≤ ‖B‖ :=
    (measure_eq_zero_iff_ae_notMem.mp hnull).mono fun _ hx ↦ le_of_not_gt hx
  rw [eLpNorm_congr_ae hb_eq, eLpNorm_exponent_top hb'_sm.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound hae

/-- Automatic `L∞` boundedness converse: if a bounded operator `B` on `Lp E p μ` (`1 ≤ p ≤ ∞`,
`μ` sigma-finite, `E` nontrivial) acts almost everywhere as scalar multiplication by an a.e.
strongly measurable function `b : α → 𝕜`, then `b ∈ L∞(μ)`. -/
theorem memLp_top_of_ae_eq_smul [SigmaFinite μ] [Nontrivial E]
    {B : Lp E p μ →L[𝕜] Lp E p μ} {b : α → 𝕜} (hb : AEStronglyMeasurable b μ)
    (hB : ∀ f : Lp E p μ, (B f : α → E) =ᵐ[μ] fun x ↦ b x • f x) :
    MemLp b ∞ μ :=
  (memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).mpr <|
    (eLpNorm_le_ofReal_opNorm_of_ae_eq_smul hb hB).trans_lt ENNReal.ofReal_lt_top

/-- On a sigma-finite measure space with nontrivial `E`, the operator norm of `Lp.mulOp a` on
`Lp E p μ` equals the `L∞` norm `‖a‖` for every `1 ≤ p ≤ ∞`. -/
@[simp]
theorem Lp.norm_mulOp [SigmaFinite μ] [Nontrivial E] (a : Lp 𝕜 ∞ μ) :
    ‖Lp.mulOp (E := E) (p := p) a‖ = ‖a‖ := by
  refine le_antisymm (Lp.norm_mulOp_le a) ?_
  have hle := eLpNorm_le_ofReal_opNorm_of_ae_eq_smul (Lp.aestronglyMeasurable a)
    (Lp.coeFn_mulOp (E := E) (p := p) a)
  rw [Lp.norm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (norm_nonneg _))

@[simp]
theorem Lp.mulOp_eq_zero_iff [SigmaFinite μ] [Nontrivial E] (a : Lp 𝕜 ∞ μ) :
    Lp.mulOp (E := E) (p := p) a = 0 ↔ a = 0 := by
  rw [← norm_eq_zero, Lp.norm_mulOp, norm_eq_zero]

/-- On a sigma-finite measure space with nontrivial `E`, the map `a ↦ Lp.mulOp a` is injective
for every `1 ≤ p ≤ ∞`. -/
theorem Lp.mulOp_injective [SigmaFinite μ] [Nontrivial E] :
    Function.Injective (Lp.mulOp (𝕜 := 𝕜) (E := E) (p := p) (μ := μ)) := by
  intro a b hab
  rw [← sub_eq_zero, ← Lp.mulOp_eq_zero_iff (E := E) (p := p), Lp.mulOp_sub, hab, sub_self]

@[simp]
theorem Lp.mulOp_eq_mulOp_iff [SigmaFinite μ] [Nontrivial E] {a b : Lp 𝕜 ∞ μ} :
    Lp.mulOp (E := E) (p := p) a = Lp.mulOp b ↔ a = b :=
  (Lp.mulOp_injective (E := E) (p := p)).eq_iff

/-- A bounded operator `B` on `Lp E p μ` (`1 ≤ p ≤ ∞`, `μ` sigma-finite, `E` nontrivial) acting as
pointwise scalar multiplication by an a.e. strongly measurable `b` equals `Lp.mulOp` of `b`. -/
theorem eq_mulOp_of_ae_eq_smul [SigmaFinite μ] [Nontrivial E]
    {B : Lp E p μ →L[𝕜] Lp E p μ} {b : α → 𝕜} (hb : AEStronglyMeasurable b μ)
    (hB : ∀ f : Lp E p μ, (B f : α → E) =ᵐ[μ] fun x ↦ b x • f x) :
    B = Lp.mulOp ((memLp_top_of_ae_eq_smul hb hB).toLp b) := by
  ext f
  filter_upwards [hB f, Lp.coeFn_mulOp ((memLp_top_of_ae_eq_smul hb hB).toLp b) f,
    (memLp_top_of_ae_eq_smul hb hB).coeFn_toLp] with x hBx hmx hbx
  rw [hBx, hmx, hbx]

/-- The operator norm of a bounded multiplication operator `B` on `Lp E p μ` equals the essential
supremum `(eLpNorm b ∞ μ).toReal`. -/
theorem norm_eq_eLpNorm_top_of_ae_eq_smul [SigmaFinite μ] [Nontrivial E]
    {B : Lp E p μ →L[𝕜] Lp E p μ} {b : α → 𝕜} (hb : AEStronglyMeasurable b μ)
    (hB : ∀ f : Lp E p μ, (B f : α → E) =ᵐ[μ] fun x ↦ b x • f x) :
    ‖B‖ = (eLpNorm b ∞ μ).toReal := by
  conv_lhs => rw [eq_mulOp_of_ae_eq_smul hb hB]
  rw [Lp.norm_mulOp, Lp.norm_toLp]

/-- A bounded multiplication operator `B` on `Lp E p μ` vanishes if and only if its symbol `b`
vanishes almost everywhere. -/
theorem eq_zero_iff_ae_eq_zero_of_ae_eq_smul [SigmaFinite μ] [Nontrivial E]
    {B : Lp E p μ →L[𝕜] Lp E p μ} {b : α → 𝕜} (hb : AEStronglyMeasurable b μ)
    (hB : ∀ f : Lp E p μ, (B f : α → E) =ᵐ[μ] fun x ↦ b x • f x) :
    B = 0 ↔ b =ᵐ[μ] 0 := by
  have htop := memLp_top_of_ae_eq_smul hb hB
  conv_lhs => rw [eq_mulOp_of_ae_eq_smul hb hB]
  rw [Lp.mulOp_eq_zero_iff, Lp.ext_iff]
  constructor
  · intro h
    exact htop.coeFn_toLp.symm.trans (h.trans (Lp.coeFn_zero 𝕜 ∞ μ))
  · intro h
    exact htop.coeFn_toLp.trans (h.trans (Lp.coeFn_zero 𝕜 ∞ μ).symm)

/-- Scalar specialization (`E = 𝕜`) of `memLp_top_of_ae_eq_smul` for pointwise multiplication. -/
theorem memLp_top_of_ae_eq_mul [SigmaFinite μ]
    {B : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p μ} {b : α → 𝕜} (hb : AEStronglyMeasurable b μ)
    (hB : ∀ f : Lp 𝕜 p μ, (B f : α → 𝕜) =ᵐ[μ] fun x ↦ b x * f x) :
    MemLp b ∞ μ :=
  memLp_top_of_ae_eq_smul (E := 𝕜) hb hB

/-- Scalar specialization (`E = 𝕜`) of `eq_mulOp_of_ae_eq_smul` for pointwise multiplication. -/
theorem eq_mulOp_of_ae_eq_mul [SigmaFinite μ]
    {B : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p μ} {b : α → 𝕜} (hb : AEStronglyMeasurable b μ)
    (hB : ∀ f : Lp 𝕜 p μ, (B f : α → 𝕜) =ᵐ[μ] fun x ↦ b x * f x) :
    B = Lp.mulOp ((memLp_top_of_ae_eq_mul hb hB).toLp b) :=
  eq_mulOp_of_ae_eq_smul (E := 𝕜) hb hB

end BoundednessConverse

section TwoSetIntegral

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}

/-- Testing against `indicatorConstLp p hS hμS 1` extracts `IntegrableOn f S μ` from integrability
of `t ↦ f t * x t` on `S` for all `x : Lp ℝ p μ` (valid for ALL `0 ≤ p ≤ ∞`). -/
theorem integrableOn_of_forall_lp_mul {S : Set α} (hS : MeasurableSet S) (hμS : μ S ≠ ∞)
    {f : α → ℝ} (hf : ∀ x : Lp ℝ p μ, IntegrableOn (fun t ↦ f t * x t) S μ) :
    IntegrableOn f S μ := by
  set x : Lp ℝ p μ := indicatorConstLp p hS hμS (1 : ℝ)
  refine (hf x).congr_fun_ae ?_
  have hx : ∀ᵐ t ∂μ.restrict S, x t = 1 :=
    (ae_restrict_iff' hS).mpr (indicatorConstLp_coeFn_mem (p := p) (hs := hS) (hμs := hμS))
  filter_upwards [hx] with t ht
  simp [ht]

/-- Helper expressing the set integral against `indicatorConstLp p hT hμT 1` as a set integral
over `S ∩ T`. -/
private theorem setIntegral_mul_indicatorConstLp_one {S T : Set α} (hT : MeasurableSet T)
    (hμT : μ T ≠ ∞) (f : α → ℝ) :
    ∫ t in S, f t * (indicatorConstLp p hT hμT (1 : ℝ)) t ∂μ = ∫ t in S ∩ T, f t ∂μ := by
  have h_ae : (fun t ↦ f t * (indicatorConstLp p hT hμT (1 : ℝ)) t) =ᵐ[μ.restrict S]
      T.indicator f := by
    filter_upwards [ae_restrict_of_ae
      (indicatorConstLp_coeFn (p := p) (hs := hT) (hμs := hμT) (c := (1 : ℝ)))] with t ht
    rw [ht]
    by_cases h : t ∈ T
    · simp [h]
    · simp [h]
  rw [integral_congr_ae h_ae, setIntegral_indicator hT]

/-- Two-set `Lᵖ(μ)` integral equality characterization, valid for all exponents `0 ≤ p ≤ ∞` and
arbitrary measures `μ`: for measurable sets `S₁, S₂` of finite measure and functions `f, g : α → ℝ`
whose products with every `x : Lp ℝ p μ` are integrable on `S₁` and `S₂` respectively,
`∫ t in S₁, f t * x t ∂μ = ∫ t in S₂, g t * x t ∂μ` holds for all `x : Lp ℝ p μ` if and only if
`f =ᵐ g` on `S₁ ∩ S₂`, `f =ᵐ 0` on `S₁ \ (S₁ ∩ S₂)`, and `g =ᵐ 0` on `S₂ \ (S₁ ∩ S₂)`. -/
theorem forall_lp_setIntegral_eq_iff {S₁ S₂ : Set α} (hS₁ : MeasurableSet S₁)
    (hS₂ : MeasurableSet S₂) (hμS₁ : μ S₁ ≠ ∞) (hμS₂ : μ S₂ ≠ ∞) {f g : α → ℝ}
    (hf : ∀ x : Lp ℝ p μ, IntegrableOn (fun t ↦ f t * x t) S₁ μ)
    (hg : ∀ x : Lp ℝ p μ, IntegrableOn (fun t ↦ g t * x t) S₂ μ) :
    (∀ x : Lp ℝ p μ, ∫ t in S₁, f t * x t ∂μ = ∫ t in S₂, g t * x t ∂μ) ↔
      (f =ᵐ[μ.restrict (S₁ ∩ S₂)] g) ∧
      (f =ᵐ[μ.restrict (S₁ \ (S₁ ∩ S₂))] 0) ∧
      (g =ᵐ[μ.restrict (S₂ \ (S₁ ∩ S₂))] 0) := by
  constructor
  · intro h_eq
    have hf_int : IntegrableOn f S₁ μ := integrableOn_of_forall_lp_mul hS₁ hμS₁ hf
    have hg_int : IntegrableOn g S₂ μ := integrableOn_of_forall_lp_mul hS₂ hμS₂ hg
    have h_inter : ∀ {T : Set α}, MeasurableSet T → μ T ≠ ∞ →
        ∫ t in S₁ ∩ T, f t ∂μ = ∫ t in S₂ ∩ T, g t ∂μ := by
      intro T hT hμT
      have hT_eq := h_eq (indicatorConstLp p hT hμT (1 : ℝ))
      rwa [setIntegral_mul_indicatorConstLp_one hT hμT f,
        setIntegral_mul_indicatorConstLp_one hT hμT g] at hT_eq
    refine ⟨?_, ?_, ?_⟩
    · -- `f =ᵐ g` on `S₁ ∩ S₂`
      have hfg_int : Integrable (f - g) (μ.restrict (S₁ ∩ S₂)) :=
        (hf_int.mono_set Set.inter_subset_left).sub (hg_int.mono_set Set.inter_subset_right)
      rw [← sub_ae_eq_zero]
      refine hfg_int.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ ↦ ?_
      have hT : MeasurableSet (s ∩ (S₁ ∩ S₂)) := hs.inter (hS₁.inter hS₂)
      have hμT : μ (s ∩ (S₁ ∩ S₂)) ≠ ∞ :=
        ((measure_mono (Set.inter_subset_right.trans Set.inter_subset_left)).trans_lt
          hμS₁.lt_top).ne
      have h1 : S₁ ∩ (s ∩ (S₁ ∩ S₂)) = s ∩ (S₁ ∩ S₂) :=
        Set.inter_eq_right.mpr (Set.inter_subset_right.trans Set.inter_subset_left)
      have h2 : S₂ ∩ (s ∩ (S₁ ∩ S₂)) = s ∩ (S₁ ∩ S₂) :=
        Set.inter_eq_right.mpr (Set.inter_subset_right.trans Set.inter_subset_right)
      rw [Measure.restrict_restrict hs, integral_sub'
        (hf_int.mono_set (Set.inter_subset_right.trans Set.inter_subset_left))
        (hg_int.mono_set (Set.inter_subset_right.trans Set.inter_subset_right)), sub_eq_zero]
      simpa only [h1, h2] using h_inter hT hμT
    · -- `f =ᵐ 0` on `S₁ \ (S₁ ∩ S₂)`
      have hf₁ : Integrable f (μ.restrict (S₁ \ (S₁ ∩ S₂))) := hf_int.mono_set Set.sdiff_subset
      refine hf₁.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ ↦ ?_
      have hT : MeasurableSet (s ∩ (S₁ \ (S₁ ∩ S₂))) := hs.inter (hS₁.diff (hS₁.inter hS₂))
      have hμT : μ (s ∩ (S₁ \ (S₁ ∩ S₂))) ≠ ∞ :=
        ((measure_mono (Set.inter_subset_right.trans Set.sdiff_subset)).trans_lt hμS₁.lt_top).ne
      have h1 : S₁ ∩ (s ∩ (S₁ \ (S₁ ∩ S₂))) = s ∩ (S₁ \ (S₁ ∩ S₂)) :=
        Set.inter_eq_right.mpr (Set.inter_subset_right.trans Set.sdiff_subset)
      have h2 : S₂ ∩ (s ∩ (S₁ \ (S₁ ∩ S₂))) = ∅ := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false]
        tauto
      rw [Measure.restrict_restrict hs]
      simpa only [h1, h2, Measure.restrict_empty, integral_zero_measure] using h_inter hT hμT
    · -- `g =ᵐ 0` on `S₂ \ (S₁ ∩ S₂)`
      have hg₂ : Integrable g (μ.restrict (S₂ \ (S₁ ∩ S₂))) := hg_int.mono_set Set.sdiff_subset
      refine hg₂.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ ↦ ?_
      have hT : MeasurableSet (s ∩ (S₂ \ (S₁ ∩ S₂))) := hs.inter (hS₂.diff (hS₁.inter hS₂))
      have hμT : μ (s ∩ (S₂ \ (S₁ ∩ S₂))) ≠ ∞ :=
        ((measure_mono (Set.inter_subset_right.trans Set.sdiff_subset)).trans_lt hμS₂.lt_top).ne
      have h1 : S₁ ∩ (s ∩ (S₂ \ (S₁ ∩ S₂))) = ∅ := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false]
        tauto
      have h2 : S₂ ∩ (s ∩ (S₂ \ (S₁ ∩ S₂))) = s ∩ (S₂ \ (S₁ ∩ S₂)) :=
        Set.inter_eq_right.mpr (Set.inter_subset_right.trans Set.sdiff_subset)
      rw [Measure.restrict_restrict hs]
      simpa only [h1, h2, Measure.restrict_empty, integral_zero_measure] using (h_inter hT hμT).symm
  · rintro ⟨h_inter, hf0, hg0⟩ x
    have hS₁_eq : S₁ = (S₁ ∩ S₂) ∪ (S₁ \ (S₁ ∩ S₂)) :=
      (Set.union_sdiff_cancel Set.inter_subset_left).symm
    have hS₂_eq : S₂ = (S₁ ∩ S₂) ∪ (S₂ \ (S₁ ∩ S₂)) :=
      (Set.union_sdiff_cancel Set.inter_subset_right).symm
    have h1 : ∫ t in S₁, f t * x t ∂μ = ∫ t in S₁ ∩ S₂, f t * x t ∂μ := by
      conv_lhs => rw [hS₁_eq]
      rw [setIntegral_union disjoint_sdiff_self_right (hS₁.diff (hS₁.inter hS₂))
        ((hf x).mono_set Set.inter_subset_left) ((hf x).mono_set Set.sdiff_subset)]
      have hzero : (fun t ↦ f t * x t) =ᵐ[μ.restrict (S₁ \ (S₁ ∩ S₂))] 0 := by
        filter_upwards [hf0] with t ht
        simp [ht]
      rw [integral_eq_zero_of_ae hzero, add_zero]
    have h2 : ∫ t in S₂, g t * x t ∂μ = ∫ t in S₁ ∩ S₂, g t * x t ∂μ := by
      conv_lhs => rw [hS₂_eq]
      rw [setIntegral_union disjoint_sdiff_self_right (hS₂.diff (hS₁.inter hS₂))
        ((hg x).mono_set Set.inter_subset_right) ((hg x).mono_set Set.sdiff_subset)]
      have hzero : (fun t ↦ g t * x t) =ᵐ[μ.restrict (S₂ \ (S₁ ∩ S₂))] 0 := by
        filter_upwards [hg0] with t ht
        simp [ht]
      rw [integral_eq_zero_of_ae hzero, add_zero]
    rw [h1, h2]
    refine integral_congr_ae ?_
    filter_upwards [h_inter] with t ht
    rw [ht]

end TwoSetIntegral

section Witnesses

/-- Concrete nonzero symbol in `L∞(ℝ, volume)`: the indicator function of `[0, 1]`. -/
def Lp.unitIccIndicatorLinfty : Lp ℝ ∞ (volume : Measure ℝ) :=
  indicatorConstLp (s := Set.Icc (0 : ℝ) 1) ∞ measurableSet_Icc (by simp) (1 : ℝ)

/-- Definitional unfolding lemma for `MeasureTheory.Lp.unitIccIndicatorLinfty`. -/
theorem Lp.unitIccIndicatorLinfty_def :
    Lp.unitIccIndicatorLinfty =
      indicatorConstLp (s := Set.Icc (0 : ℝ) 1) ∞ measurableSet_Icc
        (by simp : (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) ≠ ∞) (1 : ℝ) := by
  rfl

@[simp]
theorem Lp.norm_unitIccIndicatorLinfty : ‖Lp.unitIccIndicatorLinfty‖ = 1 := by
  rw [Lp.unitIccIndicatorLinfty_def, norm_indicatorConstLp_top (by simp)]
  simp

/-- Positive witness: on `Lp ℝ p volume` (`1 ≤ p ≤ ∞`), multiplication by the indicator of `[0, 1]`
has exact operator norm `1`. -/
theorem Lp.norm_mulOp_unitIccIndicatorLinfty {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ‖Lp.mulOp (E := ℝ) (p := p) Lp.unitIccIndicatorLinfty‖ = 1 := by
  rw [Lp.norm_mulOp, Lp.norm_unitIccIndicatorLinfty]

/-- Positive witness: multiplication by the indicator of `[0, 1]` is a nonzero operator on
`Lp ℝ p volume` for every `1 ≤ p ≤ ∞`. -/
theorem Lp.mulOp_unitIccIndicatorLinfty_ne_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Lp.mulOp (E := ℝ) (p := p) Lp.unitIccIndicatorLinfty ≠ 0 := by
  intro h
  have h1 : (0 : ℝ) = 1 := by
    simpa [h] using Lp.norm_mulOp_unitIccIndicatorLinfty (p := p)
  exact zero_ne_one h1

/-- Negative witness: the identity function `t ↦ t` is not in `L∞(ℝ, volume)`. -/
theorem not_memLp_top_id_volume : ¬ MemLp (fun t : ℝ ↦ t) ∞ (volume : Measure ℝ) := by
  intro h
  set a : Lp ℝ ∞ (volume : Measure ℝ) := h.toLp (fun t : ℝ ↦ t)
  set C : ℝ := ‖a‖
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), |t| ≤ C := by
    filter_upwards [Lp.ae_norm_le_norm_top a, h.coeFn_toLp] with t ht hta
    rw [hta, Real.norm_eq_abs] at ht
    exact ht
  have hsub : Set.Ioo (max C 0 + 1) (max C 0 + 2) ⊆ {t : ℝ | ¬ |t| ≤ C} := by
    intro t ht
    simp only [Set.mem_ofPred_eq, not_le]
    have ht_pos : 0 < t := lt_of_le_of_lt (by positivity) ht.1
    rw [abs_of_pos ht_pos]
    exact lt_of_le_of_lt (le_max_left C 0) (by linarith [ht.1])
  have hzero : volume (Set.Ioo (max C 0 + 1) (max C 0 + 2)) = 0 :=
    measure_mono_null hsub (ae_iff.mp hae)
  rw [Real.volume_Ioo] at hzero
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((max C 0 + 2) - (max C 0 + 1)) := by
    rw [ENNReal.ofReal_pos]
    linarith
  exact hpos.ne' hzero

/-- Negative witness: no bounded linear operator on `Lp ℝ p volume` (`1 ≤ p ≤ ∞`) acts almost
everywhere as multiplication by `t ↦ t`. -/
theorem not_exists_clm_ae_eq_id_mul_volume {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ¬ ∃ B : Lp ℝ p (volume : Measure ℝ) →L[ℝ] Lp ℝ p (volume : Measure ℝ),
        ∀ f : Lp ℝ p (volume : Measure ℝ),
          (B f : ℝ → ℝ) =ᵐ[volume] fun t ↦ t * f t := by
  rintro ⟨B, hB⟩
  exact not_memLp_top_id_volume (memLp_top_of_ae_eq_mul measurable_id.aestronglyMeasurable hB)

end Witnesses

end MeasureTheory
