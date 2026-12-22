module

public import PaperLib.Analysis.Gabor.Basic

import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Fourier.ExpNegAbs
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Commutant
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Eigenspace

/-!
# Gabor Analysis: The Zak Transform

Pointwise and unitary $L^2$ Zak transform on $\mathbb{R}$, quasi-periodicity, parity,
time-frequency intertwining, and closed-form evaluations for Laplace ($e^{-c|s|}$) and
Cauchy–Lorentz ($1 / (s^2 + c^2)$) kernels.

## Main declarations

- Pointwise (`Gabor`): `zakTransform`, `zakTransform_def`, `zakTransform_apply`,
  `MemWienerShiftSpace.summable_zakTerm`, `zakTransform_zero`, `zakTransform_const_mul`,
  `zakTransform_add`, `zakTransform_add_int_right`, `zakTransform_add_int_left`,
  `zakTransform_comp_neg`, `zakTransform_neg_left_of_even`, `zakTransform_neg_left_half_of_even`,
  `zakTransform_translateFun`, `zakTransform_modulateFun_int`, `zakTransform_timeFreqShiftFun_int`,
  `MemWienerShiftSpace.continuous_zakTransform`.
- Unitary $L^2$ (`Gabor`): `unitSquareMeasure`, `unitSquareMeasure_def`, `zakTransformLp`,
  `coeFn_zakTransformLp_toLp`, `coeFn_zakTransformLp_timeFreqShiftLp_int`.
- Closed forms & witnesses (`Gabor`): `zakTransform_exp_neg_mul_abs_of_mem_Icc`,
  `alternating_tsum_exp_neg_mul_abs`, `zakTransform_inv_sq_add_sq`,
  `alternating_tsum_inv_sq_add_sq`, `zakTransform_indicator_Ico`,
  `zakTransform_exp_neg_mul_abs_zero_zero`.

## References

* Shuangyang Li, Weijie Yuan, Zhiqiang Wei, Jinhong Yuan, Baoming Bai, et al., *On the Pulse
  Shaping for Delay-Doppler Communications*, arXiv:2306.08704 (2023) (source licensed under CC
  BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate

namespace Gabor

/-! ### Helper lemmas for unimodular exponentials and integer sums -/

private lemma norm_exp_two_pi_I_mul (a b : ℝ) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (b : ℂ) =
    ((2 * Real.pi * a * b : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_neg_two_pi_I_mul (a b : ℝ) :
    ‖Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (b : ℂ)))‖ = 1 := by
  rw [show -(2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (b : ℂ)) =
    2 * (Real.pi : ℂ) * Complex.I * ((-a : ℝ) : ℂ) * (b : ℂ) by push_cast; ring]
  exact norm_exp_two_pi_I_mul (-a) b

private lemma exp_two_pi_I_int_mul (n : ℤ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

private lemma exp_two_pi_I_int_shift (m k : ℤ) (t : ℝ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((t + (k : ℝ) : ℝ) : ℂ)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (t : ℂ)) := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((t + (k : ℝ) : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (t : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * ((m * k : ℤ) : ℂ) by push_cast; ring,
    Complex.exp_add, exp_two_pi_I_int_mul (m * k), mul_one]

private lemma preimage_Ico_add_int (k : ℤ) :
    (fun x : ℝ ↦ x + (k : ℝ)) ⁻¹' Set.Ico (k : ℝ) ((k : ℝ) + 1) = Set.Ico (0 : ℝ) 1 := by
  ext x; simp only [mem_preimage, mem_Ico]
  exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma integral_Ico_exp_two_pi_I_int (k : ℤ) :
    ∫ x in Set.Ico (0 : ℝ) 1, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ))
      ∂volume = if k = 0 then 1 else 0 := by
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    have hc : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (Int.cast_ne_zero.mpr hk)
    rw [integral_exp_mul_complex hc, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero,
      exp_two_pi_I_int_mul k, Complex.exp_zero, sub_self, zero_div]

private lemma tendsto_sum_Icc_of_hasSum {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : ℤ → E} {a : E} (h : HasSum f a) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, f k) atTop (nhds a) :=
  h.comp (Filter.tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup Int.natAbs, fun N hN k hk ↦ by
    have hle : k.natAbs ≤ N := (Finset.le_sup (f := Int.natAbs) hk).trans hN
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)

private lemma tsum_int_split {E : Type*} [NormedAddCommGroup E] {f : ℤ → E}
    (h1 : Summable (fun n : ℕ ↦ f (-(n : ℤ)))) (h2 : Summable (fun n : ℕ ↦ f ((n : ℤ) + 1))) :
    ∑' m : ℤ, f m = (∑' n : ℕ, f (-(n : ℤ))) + ∑' n : ℕ, f ((n : ℤ) + 1) := by
  let e1 : ℕ ≃ {m : ℤ | m ≤ 0} :=
    ⟨fun n ↦ ⟨-(n : ℤ), by simp⟩, fun m ↦ (-m.val).toNat, fun n ↦ by simp,
      fun ⟨m, hm⟩ ↦ Subtype.ext (by simp at hm ⊢; omega)⟩
  let e2 : ℕ ≃ {m : ℤ | 0 < m} :=
    ⟨fun n ↦ ⟨(n : ℤ) + 1, by simp⟩, fun m ↦ (m.val - 1).toNat, fun n ↦ by simp,
      fun ⟨m, hm⟩ ↦ Subtype.ext (by simp at hm ⊢; omega)⟩
  have hle := (hasSum_subtype_iff_indicator (s := {m : ℤ | m ≤ 0})).mp (e1.hasSum_iff.mp h1.hasSum)
  have hgt := (hasSum_subtype_iff_indicator (s := {m : ℤ | 0 < m})).mp (e2.hasSum_iff.mp h2.hasSum)
  refine ((hle.add hgt).congr_fun fun m ↦ ?_).tsum_eq
  by_cases hm : m ≤ 0 <;> simp [hm, not_lt.mpr, lt_of_not_ge]

/-! ### Pointwise Zak transform and algebraic laws -/

/-- The pointwise Zak transform of `g : ℝ → ℂ` at `(t, x) ∈ ℝ × ℝ`:
`(Z g)(t, x) = ∑' m : ℤ, g (t - m) * exp (2π i m x)`. -/
def zakTransform (g : ℝ → ℂ) (t x : ℝ) : ℂ :=
  ∑' m : ℤ, g (t - m) * Complex.exp (2 * Real.pi * Complex.I * m * x)

/-- Definitional equation for `Gabor.zakTransform`. -/
theorem zakTransform_def (g : ℝ → ℂ) (t x : ℝ) :
    zakTransform g t x = ∑' m : ℤ, g (t - m) * Complex.exp (2 * Real.pi * Complex.I * m * x) := by
  rfl

/-- Evaluation formula for `Gabor.zakTransform`. -/
@[simp, grind =] theorem zakTransform_apply (g : ℝ → ℂ) (t x : ℝ) :
    zakTransform g t x = ∑' m : ℤ, g (t - m) * Complex.exp (2 * Real.pi * Complex.I * m * x) := by
  rfl

/-- For `g ∈ W(L∞, ℓ¹)`, the defining series of `zakTransform g t x` is summable everywhere. -/
theorem MemWienerShiftSpace.summable_zakTerm {g : ℝ → ℂ} (hg : MemWienerShiftSpace g) (t x : ℝ) :
    Summable (fun m : ℤ ↦ g (t - m) * Complex.exp (2 * Real.pi * Complex.I * m * x)) :=
  Summable.of_norm (by simpa only [norm_mul, ← Complex.ofReal_intCast, norm_exp_two_pi_I_mul,
    mul_one] using hg.summable_norm_shift t)

/-- The Zak transform of the zero function vanishes identically. -/
theorem zakTransform_zero (t x : ℝ) : zakTransform (0 : ℝ → ℂ) t x = 0 := by simp

/-- Scalar homogeneity of the pointwise Zak transform. -/
theorem zakTransform_const_mul (c : ℂ) (g : ℝ → ℂ) (t x : ℝ) :
    zakTransform (fun s ↦ c * g s) t x = c * zakTransform g t x := by
  simp only [zakTransform_def, mul_assoc, tsum_mul_left]

/-- Additivity of the pointwise Zak transform under summability of the two Zak series. -/
theorem zakTransform_add {g₁ g₂ : ℝ → ℂ} {t x : ℝ}
    (h₁ : Summable (fun m : ℤ ↦ g₁ (t - m) * Complex.exp (2 * Real.pi * Complex.I * m * x)))
    (h₂ : Summable (fun m : ℤ ↦ g₂ (t - m) * Complex.exp (2 * Real.pi * Complex.I * m * x))) :
    zakTransform (fun s ↦ g₁ s + g₂ s) t x = zakTransform g₁ t x + zakTransform g₂ t x := by
  simp only [zakTransform_def, add_mul]; exact h₁.tsum_add h₂

/-- Periodicity of the Zak transform in the frequency variable: `(Z g)(t, x + n) = (Z g)(t, x)`. -/
theorem zakTransform_add_int_right (g : ℝ → ℂ) (t x : ℝ) (n : ℤ) :
    zakTransform g t (x + n) = zakTransform g t x :=
  tsum_congr fun _ ↦ by rw [exp_two_pi_I_int_shift]

/-- Quasi-periodicity of the Zak transform in the time variable:
`(Z g)(t + n, x) = exp (2π i n x) * (Z g)(t, x)`. -/
theorem zakTransform_add_int_left (g : ℝ → ℂ) (t x : ℝ) (n : ℤ) :
    zakTransform g (t + n) x =
      Complex.exp (2 * Real.pi * Complex.I * n * x) * zakTransform g t x := by
  simp only [zakTransform_def, ← tsum_mul_left]; rw [← (Equiv.addLeft n).tsum_eq]
  refine tsum_congr fun m ↦ ?_; simp only [Equiv.coe_addLeft, Int.cast_add]
  rw [show t + (n : ℝ) - ((n : ℝ) + (m : ℝ)) = t - (m : ℝ) by ring,
    show 2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) + (m : ℂ)) * (x : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (x : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ) by ring, Complex.exp_add]; ring

/-- Reflection law for the Zak transform: `(Z (g ∘ (-·)))(t, x) = (Z g)(-t, -x)`. -/
theorem zakTransform_comp_neg (g : ℝ → ℂ) (t x : ℝ) :
    zakTransform (fun s ↦ g (-s)) t x = zakTransform g (-t) (-x) := by
  simp only [zakTransform_def]; rw [← (Equiv.neg ℤ).tsum_eq]; refine tsum_congr fun m ↦ ?_
  simp only [Equiv.neg_apply, Int.cast_neg, sub_neg_eq_add, Complex.ofReal_neg]
  congr 1 <;> (congr 1; ring)

/-- Time-frequency parity for even windows `g (-s) = g s`: `(Z g)(-t, x) = (Z g)(t, -x)`. -/
theorem zakTransform_neg_left_of_even {g : ℝ → ℂ} (heven : ∀ s : ℝ, g (-s) = g s) (t x : ℝ) :
    zakTransform g (-t) x = zakTransform g t (-x) := by
  simpa only [heven, neg_neg] using (zakTransform_comp_neg g t (-x)).symm

/-- For even windows `g (-s) = g s`, the Zak transform slice at `x = 1/2` is even in `t`. -/
theorem zakTransform_neg_left_half_of_even {g : ℝ → ℂ} (heven : ∀ s : ℝ, g (-s) = g s) (t : ℝ) :
    zakTransform g (-t) (1 / 2) = zakTransform g t (1 / 2) := by
  rw [zakTransform_neg_left_of_even heven]
  simpa only [Int.cast_one, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using
    (zakTransform_add_int_right g t (-(1 / 2)) 1).symm

/-- Translation intertwining: `(Z (T_a g))(t, x) = (Z g)(t - a, x)`. -/
theorem zakTransform_translateFun (a : ℝ) (g : ℝ → ℂ) (t x : ℝ) :
    zakTransform (translateFun a g) t x = zakTransform g (t - a) x :=
  tsum_congr fun _ ↦ by simp only [translateFun_apply]; congr 2; ring

/-- Integer modulation intertwining: `(Z (M_m g))(t, x) = exp (2π i m t) * (Z g)(t, x)`. -/
theorem zakTransform_modulateFun_int (m : ℤ) (g : ℝ → ℂ) (t x : ℝ) :
    zakTransform (modulateFun (m : ℝ) g) t x =
      Complex.exp (2 * Real.pi * Complex.I * m * t) * zakTransform g t x := by
  simp only [zakTransform_def, modulateFun_apply, Complex.ofReal_intCast, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [show t - (k : ℝ) = t + ((-k : ℤ) : ℝ) by push_cast; ring, exp_two_pi_I_int_shift]; ring

/-- Integer time-frequency shift intertwining:
`(Z (M_m T_k g))(t, x) = exp (2π i (m t - k x)) * (Z g)(t, x)`. -/
theorem zakTransform_timeFreqShiftFun_int (k m : ℤ) (g : ℝ → ℂ) (t x : ℝ) :
    zakTransform (timeFreqShiftFun (k : ℝ) (m : ℝ) g) t x =
      Complex.exp (2 * Real.pi * Complex.I * (m * t - k * x)) * zakTransform g t x := by
  rw [timeFreqShiftFun_def, zakTransform_modulateFun_int, zakTransform_translateFun,
    show t - (k : ℝ) = t + ((-k : ℤ) : ℝ) by push_cast; ring, zakTransform_add_int_left,
    ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

/-- Joint continuity of the Zak transform for continuous windows in `W(L∞, ℓ¹)`. -/
theorem MemWienerShiftSpace.continuous_zakTransform {g : ℝ → ℂ} (hcont : Continuous g)
    (hg : MemWienerShiftSpace g) : Continuous (fun p : ℝ × ℝ ↦ zakTransform g p.1 p.2) :=
  hg.continuous_tsum_shift_mul_exp hcont

/-! ### Unitary `L²` Zak transform -/

/-- The canonical Lebesgue measure on the unit square `[0, 1) × [0, 1) ⊆ ℝ × ℝ`. -/
def unitSquareMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Ico (0 : ℝ) 1)).prod (volume.restrict (Set.Ico (0 : ℝ) 1))

/-- Definitional equation for `Gabor.unitSquareMeasure`. -/
theorem unitSquareMeasure_def :
    unitSquareMeasure =
      (volume.restrict (Set.Ico (0 : ℝ) 1)).prod (volume.restrict (Set.Ico (0 : ℝ) 1)) := by rfl

private lemma isFiniteMeasure_Ico : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩

private lemma isFiniteMeasure_unitSquareMeasure : IsFiniteMeasure unitSquareMeasure := by
  have := isFiniteMeasure_Ico; rw [unitSquareMeasure_def]; infer_instance

private def unitSquareBasisFun (km : ℤ × ℤ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (km.2 : ℂ) * (p.1 : ℂ)) *
    Complex.exp (-(2 * Real.pi * Complex.I * (km.1 : ℂ) * (p.2 : ℂ)))

private lemma memLp_unitSquareBasisFun (km : ℤ × ℤ) :
    MemLp (unitSquareBasisFun km) 2 unitSquareMeasure := by
  have := isFiniteMeasure_unitSquareMeasure
  refine MemLp.of_bound (by unfold unitSquareBasisFun; fun_prop :
      Continuous (unitSquareBasisFun km)).aestronglyMeasurable 1 (.of_forall fun p ↦ ?_)
  rw [unitSquareBasisFun, norm_mul, ← Complex.ofReal_intCast, norm_exp_two_pi_I_mul, one_mul,
    ← Complex.ofReal_intCast, norm_exp_neg_two_pi_I_mul]

private def unitSquareBasisLp (km : ℤ × ℤ) : Lp ℂ 2 unitSquareMeasure :=
  (memLp_unitSquareBasisFun km).toLp (unitSquareBasisFun km)

private lemma coeFn_unitSquareBasisLp (km : ℤ × ℤ) :
    (⇑(unitSquareBasisLp km) : ℝ × ℝ → ℂ) =ᵐ[unitSquareMeasure] unitSquareBasisFun km :=
  (memLp_unitSquareBasisFun km).coeFn_toLp

private lemma orthonormal_unitSquareBasisLp : Orthonormal ℂ unitSquareBasisLp := by
  rw [orthonormal_iff_ite]; intro ⟨k₁, m₁⟩ ⟨k₂, m₂⟩; rw [L2.inner_def]
  have hcongr : ∫ p : ℝ × ℝ, ⟪unitSquareBasisLp (k₁, m₁) p, unitSquareBasisLp (k₂, m₂) p⟫_ℂ
      ∂unitSquareMeasure = ∫ p : ℝ × ℝ,
      Complex.exp (2 * Real.pi * Complex.I * ((m₂ - m₁ : ℤ) : ℂ) * (p.1 : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((k₁ - k₂ : ℤ) : ℂ) * (p.2 : ℂ))
      ∂unitSquareMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_unitSquareBasisLp (k₁, m₁), coeFn_unitSquareBasisLp (k₂, m₂)]
      with p h1 h2
    rw [h1, h2, RCLike.inner_apply, unitSquareBasisFun, unitSquareBasisFun, map_mul,
      ← Complex.exp_conj, ← Complex.exp_conj]
    simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast]
    calc _ = (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m₂ : ℂ) * (p.1 : ℂ)) *
            Complex.exp (2 * (Real.pi : ℂ) * -Complex.I * (m₁ : ℂ) * (p.1 : ℂ))) *
          (Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k₂ : ℂ) * (p.2 : ℂ))) *
            Complex.exp (-(2 * (Real.pi : ℂ) * -Complex.I * (k₁ : ℂ) * (p.2 : ℂ)))) := by ring
      _ = _ := by rw [← Complex.exp_add, ← Complex.exp_add]; congr 2 <;> (push_cast; ring)
  rw [hcongr, unitSquareMeasure_def, integral_prod_mul (μ := volume.restrict (Set.Ico (0 : ℝ) 1))
    (ν := volume.restrict (Set.Ico (0 : ℝ) 1))
    (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ((m₂ - m₁ : ℤ) : ℂ) * (t : ℂ)))
    (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ((k₁ - k₂ : ℤ) : ℂ) * (x : ℂ))),
    integral_Ico_exp_two_pi_I_int, integral_Ico_exp_two_pi_I_int]
  by_cases h : (k₁, m₁) = (k₂, m₂)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
  · simp only [h, ↓reduceIte]
    by_cases hk : k₁ = k₂
    · subst hk; simp [sub_ne_zero.mpr (fun hm : m₂ = m₁ ↦ h (Prod.ext rfl hm.symm))]
    · simp [sub_ne_zero.mpr hk]

private lemma fourierCoeffOn_unit_eq_integral (u : ℝ → ℂ) (k : ℤ) :
    AddCircle.fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) u k = ∫ x in Set.Ico (0 : ℝ) 1,
      Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * u x ∂volume := by
  rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero, one_div_one, one_smul,
    intervalIntegral.integral_of_le zero_le_one, ← Measure.restrict_congr_set Ico_ae_eq_Ioc]
  exact integral_congr_ae (.of_forall fun x ↦ by
    simp only [AddCircle.fourier_coe_apply, smul_eq_mul]; congr 2; push_cast; ring)

private lemma ae_zero_of_forall_fourierCoeffOn_zero {u : ℝ → ℂ}
    (hu : MemLp u 2 (volume.restrict (Set.Ico (0 : ℝ) 1)))
    (hc : ∀ m : ℤ, AddCircle.fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) u m = 0) :
    u =ᵐ[volume.restrict (Set.Ico (0 : ℝ) 1)] 0 := by
  have hP := AddCircle.hasSum_sq_fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1)
    (by rwa [← Measure.restrict_congr_set Ico_ae_eq_Ioc])
  simp only [hc, sub_zero, inv_one, one_smul, norm_zero, zero_pow two_ne_zero] at hP
  rw [intervalIntegral.integral_of_le zero_le_one, ← Measure.restrict_congr_set Ico_ae_eq_Ioc] at hP
  exact ((integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
    hu.norm.integrable_sq).mp (hasSum_zero.unique hP).symm).mono fun x hx ↦
    norm_eq_zero.mp (sq_eq_zero_iff.mp hx)

private lemma orthogonal_unitSquareBasisLp_eq_bot :
    (Submodule.span ℂ (Set.range unitSquareBasisLp))ᗮ = ⊥ := by
  have := isFiniteMeasure_Ico; have := isFiniteMeasure_unitSquareMeasure
  rw [Submodule.eq_bot_iff]; intro F hF
  let μ : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
  have hF_int : Integrable (F : ℝ × ℝ → ℂ) (μ.prod μ) := (Lp.memLp F).integrable one_le_two
  have hsq : Integrable (fun p : ℝ × ℝ ↦ ‖(F : ℝ × ℝ → ℂ) p‖ ^ 2) (μ.prod μ) :=
    (Lp.memLp F).norm.integrable_sq
  have hslice_memLp : ∀ᵐ t ∂μ, MemLp (fun x : ℝ ↦ (F : ℝ × ℝ → ℂ) (t, x)) 2 μ := by
    obtain ⟨G, hG_meas, hFG⟩ := Lp.aestronglyMeasurable F
    filter_upwards [hsq.prod_right_ae, Measure.ae_ae_of_ae_prod hFG] with t ht_int ht_eq
    exact (memLp_two_iff_integrable_sq_norm ((hG_meas.comp_measurable
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr
      (ht_eq.mono fun _ hx ↦ hx.symm))).mpr ht_int
  have hcoeff_zero : ∀ k : ℤ, ∀ᵐ t ∂μ,
      AddCircle.fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) (fun x ↦ (F : ℝ × ℝ →
          ℂ) (t, x)) k = 0 := by
    intro k
    let g : ℝ → ℂ := fun t ↦ ∫ x in Set.Ico (0 : ℝ) 1,
      Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (F : ℝ × ℝ → ℂ) (t, x) ∂volume
    have hg_memLp : MemLp g 2 μ := by
      have hprod_int : Integrable (fun p : ℝ × ℝ ↦
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (p.2 : ℂ))) *
            (F : ℝ × ℝ → ℂ) p) (μ.prod μ) :=
        hF_int.norm.mono' ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (p.2 : ℂ)))).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable F)) (.of_forall fun p ↦ by
            rw [norm_mul, ← Complex.ofReal_intCast, norm_exp_neg_two_pi_I_mul, one_mul])
      have hg_meas : AEStronglyMeasurable g μ := hprod_int.integral_prod_left.aestronglyMeasurable
      refine (memLp_two_iff_integrable_sq_norm hg_meas).mpr
        (hsq.integral_prod_left.mono' (hg_meas.norm.pow 2) ?_)
      filter_upwards [hslice_memLp] with t ht
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hle1 : ‖g t‖ ≤ ∫ x in Set.Ico (0 : ℝ) 1, ‖(F : ℝ × ℝ → ℂ) (t, x)‖ ∂volume :=
        (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun x ↦ by
          dsimp only; rw [norm_mul, ← Complex.ofReal_intCast, norm_exp_neg_two_pi_I_mul, one_mul]))
      have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
        (.of_forall fun _ ↦ zero_le_one) (.of_forall fun _ ↦ norm_nonneg _) (memLp_const (1 : ℝ))
        (by simpa only [ENNReal.ofReal_ofNat] using ht.norm)
      simp only [one_mul, integral_const, MeasurableSet.univ, μ, measureReal_restrict_apply,
        univ_inter, Real.volume_real_Ico, sub_zero, smul_eq_mul, Real.rpow_two,
        max_eq_left zero_le_one, one_pow, mul_one, Real.one_rpow] at hcs
      have hsq' := pow_le_pow_left₀ (integral_nonneg fun _ ↦ norm_nonneg _) hcs 2
      rw [← Real.rpow_two ((∫ _ in _, _ ∂_) ^ _),
        ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _),
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one] at hsq'
      exact (pow_le_pow_left₀ (norm_nonneg _) hle1 2).trans hsq'
    have hg_fourier0 : ∀ m : ℤ, AddCircle.fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) g m = 0 :=
        fun m ↦ by
      have hm : ⟪unitSquareBasisLp (-k, m), F⟫_ℂ = 0 :=
        hF (unitSquareBasisLp (-k, m)) (Submodule.subset_span ⟨(-k, m), rfl⟩)
      rw [L2.inner_def] at hm
      have hint_prod : Integrable (fun p : ℝ × ℝ ↦
          Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (p.1 : ℂ))) *
            (Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (p.2 : ℂ))) *
              (F : ℝ × ℝ → ℂ) p)) (μ.prod μ) :=
        hF_int.norm.mono' ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
          Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (p.1 : ℂ))) *
            Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (p.2 : ℂ)))).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable F) |>.congr (.of_forall fun p ↦ by simp [mul_assoc]))
          (.of_forall fun p ↦ by
            rw [norm_mul, norm_mul, ← Complex.ofReal_intCast, norm_exp_neg_two_pi_I_mul, one_mul,
              ← Complex.ofReal_intCast, norm_exp_neg_two_pi_I_mul, one_mul])
      have hm' : ∫ p : ℝ × ℝ,
          Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (p.1 : ℂ))) *
            (Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (p.2 : ℂ))) *
              (F : ℝ × ℝ → ℂ) p) ∂(μ.prod μ) = 0 := by
        rw [← hm]; refine integral_congr_ae ?_
        filter_upwards [coeFn_unitSquareBasisLp (-k, m)] with p hp
        rw [hp, RCLike.inner_apply, unitSquareBasisFun, map_mul, ← Complex.exp_conj,
          ← Complex.exp_conj]
        simp only [Int.cast_neg, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_ofNat,
          map_intCast]
        rw [show 2 * (Real.pi : ℂ) * -Complex.I * (m : ℂ) * (p.1 : ℂ) =
            -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (p.1 : ℂ)) by ring,
          show -(2 * (Real.pi : ℂ) * -Complex.I * -(k : ℂ) * (p.2 : ℂ)) =
            -(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (p.2 : ℂ)) by ring]; ring
      rw [integral_prod _ hint_prod] at hm'; simp_rw [integral_const_mul] at hm'
      rw [fourierCoeffOn_unit_eq_integral]; exact hm'
    filter_upwards [ae_zero_of_forall_fourierCoeffOn_zero hg_memLp hg_fourier0] with t ht
    rw [fourierCoeffOn_unit_eq_integral]; exact ht
  have hlint0 : ∫⁻ p : ℝ × ℝ, ‖(F : ℝ × ℝ → ℂ) p‖ₑ ∂(μ.prod μ) = 0 := by
    rw [lintegral_prod _ (Lp.aestronglyMeasurable F).eNorm]
    refine (lintegral_eq_zero_iff' ((Lp.aestronglyMeasurable F).eNorm.lintegral_prod_right')).mpr ?_
    filter_upwards [hslice_memLp, ae_all_iff.mpr hcoeff_zero] with t ht_mem ht_coeff
    exact (lintegral_congr_ae (g := fun _ ↦ (0 : ℝ≥0∞))
      ((ae_zero_of_forall_fourierCoeffOn_zero ht_mem ht_coeff).mono fun x hx ↦ by
        simp [hx])).trans lintegral_zero
  exact Lp.ext (Filter.EventuallyEq.trans
    (((lintegral_eq_zero_iff' (Lp.aestronglyMeasurable F).eNorm).mp hlint0).mono
      fun p hp ↦ eNorm_eq_zero.mp hp) (Lp.coeFn_zero ℂ 2 unitSquareMeasure).symm)

private def zakCodBasis : HilbertBasis (ℤ × ℤ) ℂ (Lp ℂ 2 unitSquareMeasure) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_unitSquareBasisLp orthogonal_unitSquareBasisLp_eq_bot

private def zakDomAtom (km : ℤ × ℤ) : Lp ℂ 2 (volume : Measure ℝ) :=
  gaborSystemLp (memWienerShiftSpace_indicator_Ico.memLp_two.toLp
    (Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)))) 1 1 km

private lemma orthonormal_zakDomAtom : Orthonormal ℂ zakDomAtom := by
  have hg := memWienerShiftSpace_indicator_Ico.memLp_two
  rw [orthonormal_iff_ite]; intro ⟨k₁, m₁⟩ ⟨k₂, m₂⟩; rw [L2.inner_def]
  have hmem : ∀ (k : ℤ) (x : ℝ), (0 ≤ x - (k : ℝ) ∧ x - (k : ℝ) < 1) ↔
      ((k : ℝ) ≤ x ∧ x < (k : ℝ) + 1) := fun _ _ ↦ by
    constructor <;> intro ⟨_, _⟩ <;> constructor <;> linarith
  have hcongr : ∫ x : ℝ, ⟪zakDomAtom (k₁, m₁) x, zakDomAtom (k₂, m₂) x⟫_ℂ ∂volume =
      ∫ x : ℝ, (if ((k₁ : ℝ) ≤ x ∧ x < (k₁ : ℝ) + 1) ∧ ((k₂ : ℝ) ≤ x ∧ x < (k₂ : ℝ) + 1) then
        Complex.exp (2 * Real.pi * Complex.I * ((m₂ - m₁ : ℤ) : ℂ) * (x : ℂ)) else 0) ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_timeFreqShiftLp_toLp (1 * (k₁ : ℝ)) (1 * (m₁ : ℝ)) hg,
      coeFn_timeFreqShiftLp_toLp (1 * (k₂ : ℝ)) (1 * (m₂ : ℝ)) hg] with x h1 h2
    rw [RCLike.inner_apply, zakDomAtom, zakDomAtom, gaborSystemLp_apply, gaborSystemLp_apply,
      h1, h2, timeFreqShiftFun_apply, timeFreqShiftFun_apply]
    simp only [one_mul, Set.indicator_apply, Set.mem_Ico, hmem]
    by_cases hx1 : (k₁ : ℝ) ≤ x ∧ x < (k₁ : ℝ) + 1
    · by_cases hx2 : (k₂ : ℝ) ≤ x ∧ x < (k₂ : ℝ) + 1
      · simp only [hx1, hx2, and_self, ↓reduceIte, mul_one]
        rw [← Complex.exp_conj, ← Complex.exp_add]
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
        congr 1; push_cast; ring
      · simp [hx1, hx2]
    · simp [hx1]
  rw [hcongr]
  by_cases hk : k₁ = k₂
  · subst hk
    rw [show (∫ x : ℝ, (if ((k₁ : ℝ) ≤ x ∧ x < (k₁ : ℝ) + 1) ∧
            ((k₁ : ℝ) ≤ x ∧ x < (k₁ : ℝ) + 1)
          then Complex.exp (2 * Real.pi * Complex.I * ((m₂ - m₁ : ℤ) : ℂ) * (x : ℂ)) else 0)
          ∂volume) = ∫ x in Set.Ico (k₁ : ℝ) ((k₁ : ℝ) + 1),
          Complex.exp (2 * Real.pi * Complex.I * ((m₂ - m₁ : ℤ) : ℂ) * (x : ℂ)) ∂volume by
        rw [← integral_indicator measurableSet_Ico]
        exact integral_congr_ae (.of_forall fun x ↦ by
          simp only [Set.indicator_apply, Set.mem_Ico, and_self]),
      ← (measurePreserving_add_right volume (k₁ : ℝ)).setIntegral_preimage_emb
        (measurableEmbedding_addRight (k₁ : ℝ)), preimage_Ico_add_int,
      setIntegral_congr_fun measurableSet_Ico fun x _ ↦ exp_two_pi_I_int_shift (m₂ - m₁) k₁ x,
      integral_Ico_exp_two_pi_I_int]
    by_cases hm : m₁ = m₂
    · subst hm; simp
    · simp [hm, sub_ne_zero.mpr (Ne.symm hm)]
  · have hzero : ∀ x : ℝ, ¬ (((k₁ : ℝ) ≤ x ∧ x < (k₁ : ℝ) + 1) ∧
        ((k₂ : ℝ) ≤ x ∧ x < (k₂ : ℝ) + 1)) := fun x ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ by
      have ha : k₁ < k₂ + 1 := by exact_mod_cast h1.trans_lt h4
      have hb : k₂ < k₁ + 1 := by exact_mod_cast h3.trans_lt h2
      omega
    simp [hk, hzero]

private lemma orthogonal_zakDomAtom_eq_bot :
    (Submodule.span ℂ (Set.range zakDomAtom))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro f hf
  obtain ⟨hg, hframeLp⟩ := isGaborFrame_iff.mp isGaborFrame_indicator_Ico_one_one
  obtain ⟨_, _, hframe⟩ := isGaborFrameLp_iff.mp hframeLp
  exact hframe.eq_zero_of_forall_inner_eq_zero fun km ↦ by
    rw [MemLp.toLp_congr hg memWienerShiftSpace_indicator_Ico.memLp_two .rfl]
    exact hf (zakDomAtom km) (Submodule.subset_span ⟨km, rfl⟩)

private def zakDomBasis : HilbertBasis (ℤ × ℤ) ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_zakDomAtom orthogonal_zakDomAtom_eq_bot

/-- The unitary `L²` Zak transform `Z : L²(ℝ, ℂ) ≃ₗᵢ[ℂ] L²([0, 1) × [0, 1), ℂ)`, sending the
time-frequency orthonormal basis `M_m T_k 1_{[0, 1)}` to `(t, x) ↦ exp (2π i (m t - k x))`. -/
def zakTransformLp : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 unitSquareMeasure :=
  zakDomBasis.repr.trans zakCodBasis.repr.symm

private lemma zakTransformLp_zakDomAtom (km : ℤ × ℤ) :
    zakTransformLp (zakDomAtom km) = unitSquareBasisLp km := by
  rw [zakTransformLp, LinearIsometryEquiv.trans_apply,
    show zakDomAtom km = zakDomBasis km from (congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot
      orthonormal_zakDomAtom orthogonal_zakDomAtom_eq_bot) km).symm,
    HilbertBasis.repr_self, show unitSquareBasisLp km = zakCodBasis km from
      (congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot orthonormal_unitSquareBasisLp
        orthogonal_unitSquareBasisLp_eq_bot) km).symm, HilbertBasis.repr_symm_single]

private lemma inner_zakDomAtom_toLp {g : ℝ → ℂ} (hg : MemWienerShiftSpace g) (k m : ℤ) :
    ⟪zakDomAtom (k, m), hg.memLp_two.toLp g⟫_ℂ =
      ∫ t in Set.Ico (0 : ℝ) 1,
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))) * g (t + k) ∂volume := by
  rw [L2.inner_def, show ∫ x : ℝ, ⟪zakDomAtom (k, m) x, (hg.memLp_two.toLp g) x⟫_ℂ ∂volume =
      ∫ x in Set.Ico (k : ℝ) ((k : ℝ) + 1),
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))) * g x ∂volume by
    rw [← integral_indicator measurableSet_Ico]; refine integral_congr_ae ?_
    filter_upwards [coeFn_timeFreqShiftLp_toLp (1 * (k : ℝ)) (1 * (m : ℝ))
      memWienerShiftSpace_indicator_Ico.memLp_two, hg.memLp_two.coeFn_toLp] with x h1 h2
    rw [RCLike.inner_apply, zakDomAtom, gaborSystemLp_apply, h1, h2, timeFreqShiftFun_apply]
    simp only [one_mul, Set.indicator_apply, Set.mem_Ico,
      show (0 ≤ x - (k : ℝ) ∧ x - (k : ℝ) < 1) ↔ ((k : ℝ) ≤ x ∧ x < (k : ℝ) + 1) from
        ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩]
    by_cases hxk : (k : ℝ) ≤ x ∧ x < (k : ℝ) + 1
    · simp only [hxk, and_self, ↓reduceIte, mul_one]; rw [← Complex.exp_conj, mul_comm]; congr 2
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.ofReal_intCast,
        map_intCast]; ring
    · simp [hxk],
    ← (measurePreserving_add_right volume (k : ℝ)).setIntegral_preimage_emb
      (measurableEmbedding_addRight (k : ℝ)), preimage_Ico_add_int]
  refine setIntegral_congr_fun measurableSet_Ico fun t _ ↦ ?_; congr 1
  rw [show -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((t + (k : ℝ) : ℝ) : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * ((t + (k : ℝ) : ℝ) : ℂ) by push_cast; ring,
    exp_two_pi_I_int_shift]; congr 1; push_cast; ring

/-- Almost-everywhere agreement of the unitary `L²` Zak transform `zakTransformLp` with the
pointwise Zak transform `zakTransform` on every window in `W(L∞, ℓ¹)`. -/
theorem coeFn_zakTransformLp_toLp {g : ℝ → ℂ} (hg : MemWienerShiftSpace g) :
    (⇑(zakTransformLp (hg.memLp_two.toLp g)) : ℝ × ℝ → ℂ) =ᵐ[unitSquareMeasure]
      fun p ↦ zakTransform g p.1 p.2 := by
  have := isFiniteMeasure_Ico; have := isFiniteMeasure_unitSquareMeasure
  obtain ⟨_, w, hw0, hwsum, hbound⟩ := memWienerShiftSpace_iff.mp hg
  have hqmp_id : QuasiMeasurePreserving (id : ℝ → ℝ) (volume.restrict (Set.Ico (0 : ℝ) 1)) volume :=
    ⟨aemeasurable_id, by rw [Measure.map_id]; exact Measure.restrict_le_self.absolutelyContinuous⟩
  have hmeas_term : ∀ m : ℤ, AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ g (p.1 - m) * Complex.exp (2 * Real.pi * Complex.I * m * p.2))
      unitSquareMeasure := fun m ↦
    (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
      ((measurePreserving_sub_right volume (m : ℝ)).quasiMeasurePreserving.comp
        (hqmp_id.comp Measure.quasiMeasurePreserving_fst))).mul
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * m * p.2)).aestronglyMeasurable
  have hmeas_zak : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ zakTransform g p.1 p.2)
      unitSquareMeasure :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun N : ℕ ↦ Finset.aestronglyMeasurable_fun_sum _ fun m _ ↦ hmeas_term m)
      (.of_forall fun p ↦ tendsto_sum_Icc_of_hasSum (hg.summable_zakTerm p.1 p.2).hasSum)
  have hIco : ∀ᵐ p ∂unitSquareMeasure, p.1 ∈ Set.Ico (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ico)
  have hzak_memLp : MemLp (fun p : ℝ × ℝ ↦ zakTransform g p.1 p.2) 2 unitSquareMeasure := by
    refine MemLp.of_bound hmeas_zak (∑' m : ℤ, w m) (hIco.mono fun p hp ↦ ?_)
    have hnorm_sum : Summable (fun m : ℤ ↦
        ‖g (p.1 - m) * Complex.exp (2 * Real.pi * Complex.I * m * p.2)‖) :=
      (hg.summable_norm_shift p.1).congr fun m ↦ by
        rw [norm_mul, ← Complex.ofReal_intCast, norm_exp_two_pi_I_mul, mul_one]
    refine (norm_tsum_le_tsum_norm hnorm_sum).trans ((hnorm_sum.tsum_le_tsum (fun m ↦ ?_)
      ((Equiv.neg ℤ).summable_iff.mpr hwsum)).trans_eq ((Equiv.neg ℤ).tsum_eq w))
    rw [norm_mul, ← Complex.ofReal_intCast, norm_exp_two_pi_I_mul, mul_one, Function.comp_apply,
      Equiv.neg_apply]
    simpa only [show p.1 + ((-m : ℤ) : ℝ) = p.1 - (m : ℝ) by push_cast; ring] using
      hbound (-m) p.1 hp
  let Zg : Lp ℂ 2 unitSquareMeasure := hzak_memLp.toLp (fun p : ℝ × ℝ ↦ zakTransform g p.1 p.2)
  have heq : zakTransformLp (hg.memLp_two.toLp g) = Zg := by
    suffices hmem : zakTransformLp (hg.memLp_two.toLp g) - Zg ∈
        (Submodule.span ℂ (Set.range unitSquareBasisLp))ᗮ by
      rw [orthogonal_unitSquareBasisLp_eq_bot, Submodule.mem_bot] at hmem; exact sub_eq_zero.mp hmem
    rw [Submodule.mem_orthogonal]; intro u hu
    refine Submodule.span_induction (p := fun u _ ↦
      ⟪u, zakTransformLp (hg.memLp_two.toLp g) - Zg⟫_ℂ = 0) ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun a x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu
    rintro _ ⟨⟨k, m⟩, rfl⟩
    rw [inner_sub_right, sub_eq_zero, ← zakTransformLp_zakDomAtom (k, m),
      LinearIsometryEquiv.inner_map_map, zakTransformLp_zakDomAtom, inner_zakDomAtom_toLp hg k m]
    symm; rw [L2.inner_def]
    let F : ℤ → ℝ × ℝ → ℂ := fun n p ↦
      (Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (p.1 : ℂ))) * g (p.1 - n)) *
        Complex.exp (2 * Real.pi * Complex.I * ((k + n : ℤ) : ℂ) * (p.2 : ℂ))
    have hcongr : ∫ p : ℝ × ℝ, ⟪unitSquareBasisLp (k, m) p, Zg p⟫_ℂ ∂unitSquareMeasure =
        ∫ p : ℝ × ℝ, ∑' n : ℤ, F n p ∂unitSquareMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_unitSquareBasisLp (k, m), hzak_memLp.coeFn_toLp] with p h1 h2
      rw [h1, h2, RCLike.inner_apply, zakTransform_def, ← tsum_mul_right]
      refine tsum_congr fun n ↦ ?_
      rw [unitSquareBasisFun, map_mul, ← Complex.exp_conj, ← Complex.exp_conj]
      simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast, F]
      rw [show 2 * (Real.pi : ℂ) * -Complex.I * (m : ℂ) * (p.1 : ℂ) =
          -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (p.1 : ℂ)) by ring]
      calc _ = Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (p.1 : ℂ))) * g (p.1 - n) *
            (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (p.2 : ℂ)) *
              Complex.exp (-(2 * (Real.pi : ℂ) * -Complex.I * (k : ℂ) * (p.2 : ℂ)))) := by ring
        _ = _ := by rw [← Complex.exp_add]; congr 2; push_cast; ring
    have hmeas_n : ∀ n : ℤ, AEStronglyMeasurable (F n) unitSquareMeasure := fun n ↦
      ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
          Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (p.1 : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (p.2 : ℂ))).aestronglyMeasurable.mul
        (hmeas_term n)).congr (.of_forall fun p ↦ by
          simp only [Pi.mul_apply, F]
          rw [show 2 * (Real.pi : ℂ) * Complex.I * ((k + n : ℤ) : ℂ) * (p.2 : ℂ) =
              2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (p.2 : ℂ) +
                2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (p.2 : ℂ) by push_cast; ring,
            Complex.exp_add]; ring)
    have hlint_n : ∑' n : ℤ, ∫⁻ p : ℝ × ℝ, ‖F n p‖ₑ ∂unitSquareMeasure ≠ ⊤ := by
      have hbl : ∀ n : ℤ, ∫⁻ p : ℝ × ℝ, ‖F n p‖ₑ ∂unitSquareMeasure ≤ ENNReal.ofReal (w (-n)) :=
        fun n ↦ (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal (w (-n))) (hIco.mono fun p hp ↦ by
          dsimp only [F]
          rw [← ofReal_norm, norm_mul, norm_mul, ← Complex.ofReal_intCast,
            norm_exp_neg_two_pi_I_mul, one_mul, ← Complex.ofReal_intCast,
            norm_exp_two_pi_I_mul, mul_one]
          exact ENNReal.ofReal_le_ofReal (by
            simpa only [show p.1 + ((-n : ℤ) : ℝ) = p.1 - (n : ℝ) by push_cast; ring] using
              hbound (-n) p.1 hp))).trans_eq (by
          rw [lintegral_const, unitSquareMeasure_def, ← Set.univ_prod_univ, Measure.prod_prod,
            Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one,
            mul_one, mul_one])
      refine ((tsum_le_tsum hbl).trans_lt ?_).ne
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hw0 (-n))
        ((Equiv.neg ℤ).summable_iff.mpr hwsum)]
      exact ENNReal.ofReal_lt_top
    rw [hcongr, integral_tsum hmeas_n hlint_n]
    have hterm : ∀ n : ℤ, ∫ p : ℝ × ℝ, F n p ∂unitSquareMeasure =
        if n = -k then ∫ t in Set.Ico (0 : ℝ) 1,
          Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))) * g (t + k) ∂volume
        else 0 := fun n ↦ by
      rw [unitSquareMeasure_def, show (fun p : ℝ × ℝ ↦ F n p) = _ from rfl,
        integral_prod_mul (μ := volume.restrict (Set.Ico (0 : ℝ) 1))
          (ν := volume.restrict (Set.Ico (0 : ℝ) 1))
          (fun t : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))) * g (t - n))
          (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ((k + n : ℤ) : ℂ) * (x : ℂ))),
        integral_Ico_exp_two_pi_I_int]
      by_cases hnk : n = -k
      · subst hnk; simp [sub_neg_eq_add]
      · simp [hnk, show k + n ≠ 0 from fun h0 ↦ hnk (eq_neg_of_add_eq_zero_right h0)]
    simp_rw [hterm, tsum_ite_eq]
  rw [heq]; exact hzak_memLp.coeFn_toLp

/-- Almost-everywhere intertwining of integer time-frequency shifts under `zakTransformLp`:
`Z (M_m T_k f) (t, x) = exp (2π i (m t - k x)) * (Z f) (t, x)`. -/
theorem coeFn_zakTransformLp_timeFreqShiftLp_int (k m : ℤ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(zakTransformLp (timeFreqShiftLp (k : ℝ) (m : ℝ) f)) : ℝ × ℝ → ℂ) =ᵐ[unitSquareMeasure]
      fun p ↦ Complex.exp (2 * Real.pi * Complex.I * (m * p.1 - k * p.2)) *
        zakTransformLp f p := by
  have := isFiniteMeasure_unitSquareMeasure
  let φ : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (2 * Real.pi * Complex.I * (m * p.1 - k * p.2))
  have hφ_top : MemLp φ ⊤ unitSquareMeasure :=
    memLp_top_of_bound (by fun_prop : Continuous φ).aestronglyMeasurable 1 (.of_forall fun p ↦ by
      dsimp only [φ]
      rw [show 2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) * (p.1 : ℂ) - (k : ℂ) * (p.2 : ℂ)) =
        ((2 * Real.pi * (m * p.1 - k * p.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I])
  let M : Lp ℂ 2 unitSquareMeasure →L[ℂ] Lp ℂ 2 unitSquareMeasure :=
    Lp.multiplicationOperator (E := ℂ) (hφ_top.toLp φ)
  have hEq : zakTransformLp (timeFreqShiftLp (k : ℝ) (m : ℝ) f) = M (zakTransformLp f) := by
    let T₁ := zakTransformLp.toLinearIsometry.toContinuousLinearMap.comp
      (timeFreqShiftLp (k : ℝ) (m : ℝ)).toLinearIsometry.toContinuousLinearMap
    let T₂ := M.comp zakTransformLp.toLinearIsometry.toContinuousLinearMap
    suffices hT : T₁ = T₂ from congrArg (fun L ↦ L f) hT
    have hdense : (Submodule.span ℂ (Set.range zakDomAtom)).topologicalClosure = ⊤ :=
      Submodule.orthogonal_eq_bot_iff.mp ((Submodule.eq_bot_iff _).mpr fun x hx ↦ by
        have hx' := Submodule.orthogonal_le (Submodule.le_topologicalClosure _) hx
        rwa [orthogonal_zakDomAtom_eq_bot, Submodule.mem_bot] at hx')
    have hker := Submodule.topologicalClosure_minimal (s := Submodule.span ℂ (Set.range zakDomAtom))
      (t := LinearMap.eqLocus T₁.toLinearMap T₂.toLinearMap) (Submodule.span_le.mpr (by
        rintro _ ⟨⟨k', m'⟩, rfl⟩
        have hshift : timeFreqShiftLp (k : ℝ) (m : ℝ) (zakDomAtom (k', m')) =
            zakDomAtom (k + k', m + m') := by
          simp only [zakDomAtom, gaborSystemLp_apply, one_mul, timeFreqShiftLp_apply]
          rw [translateLp_modulateLp_comm, timeFreqShiftLp_apply,
            show Complex.exp (-2 * Real.pi * Complex.I * ((k : ℝ) : ℂ) * ((m' : ℝ) : ℂ)) = 1 by
              simpa only [Complex.ofReal_intCast,
                show -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (m' : ℂ) =
                  2 * (Real.pi : ℂ) * Complex.I * ((-(k * m') : ℤ) : ℂ) by push_cast; ring] using
                exp_two_pi_I_int_mul (-(k * m')),
            one_smul, ← modulateLp_add, ← translateLp_add]; push_cast; rfl
        change zakTransformLp (timeFreqShiftLp (k : ℝ) (m : ℝ) (zakDomAtom (k', m'))) =
          M (zakTransformLp (zakDomAtom (k', m')))
        rw [hshift, zakTransformLp_zakDomAtom, zakTransformLp_zakDomAtom]
        refine (Lp.ext ?_).symm
        filter_upwards [Lp.multiplicationOperator_ae (hφ_top.toLp φ) (unitSquareBasisLp (k', m')),
          hφ_top.coeFn_toLp, coeFn_unitSquareBasisLp (k', m'),
          coeFn_unitSquareBasisLp (k + k', m + m')] with p hm hφp hb1 hb2
        simp only [M, smul_eq_mul, hφp, hb1, hb2] at hm ⊢; dsimp only [φ] at hm ⊢
        rw [hm, unitSquareBasisFun, unitSquareBasisFun, ← Complex.exp_add, ← Complex.exp_add,
          ← Complex.exp_add]; congr 1; push_cast; ring))
      (isClosed_eq T₁.continuous T₂.continuous)
    exact ContinuousLinearMap.ext fun u ↦ hker (by rw [hdense]; trivial)
  rw [hEq]
  filter_upwards [Lp.multiplicationOperator_ae (hφ_top.toLp φ) (zakTransformLp f),
    hφ_top.coeFn_toLp] with p hm hφp
  simpa only [M, smul_eq_mul, hφp, φ] using hm

/-! ### Closed-form Zak transforms of Laplace and Cauchy–Lorentz kernels -/

/-- Closed-form Zak transform of the Laplace kernel `s ↦ exp (-c * |s|)` (`0 < c`) for
`t ∈ [0, 1]` and `x : ℝ`. -/
theorem zakTransform_exp_neg_mul_abs_of_mem_Icc {c t : ℝ} (hc : 0 < c)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    zakTransform (fun s : ℝ ↦ (Real.exp (-c * |s|) : ℂ)) t x =
      Complex.exp (-c * t) / (1 - Complex.exp (-c - 2 * Real.pi * Complex.I * x)) +
        Complex.exp (-c * (1 - t) + 2 * Real.pi * Complex.I * x) /
          (1 - Complex.exp (-c + 2 * Real.pi * Complex.I * x)) := by
  have hr : ∀ s : ℝ, ‖Complex.exp (-(c : ℂ) + s * (2 * Real.pi * Complex.I * (x : ℂ)))‖ < 1 :=
    fun s ↦ by
      rw [Complex.norm_exp, show (-(c : ℂ) + s * (2 * Real.pi * Complex.I * (x : ℂ))).re = -c by
        simp]
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  have h1 : HasSum (fun n : ℕ ↦ (Real.exp (-c * |t - ((-(n : ℤ) : ℤ) : ℝ)|) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((-(n : ℤ) : ℤ) : ℂ) * (x : ℂ)))
      (Complex.exp (-c * t) / (1 - Complex.exp (-c - 2 * Real.pi * Complex.I * x))) := by
    have hg := (hasSum_geometric_of_norm_lt_one (by simpa [sub_eq_add_neg] using hr (-1))).mul_left
      (Complex.exp (-(c : ℂ) * (t : ℂ)))
    rw [← div_eq_mul_inv] at hg; refine hg.congr_fun fun n ↦ ?_
    rw [show |t - ((-(n : ℤ) : ℤ) : ℝ)| = t + (n : ℝ) by
        rw [Int.cast_neg, Int.cast_natCast, sub_neg_eq_add,
          abs_of_nonneg (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) n])],
      ← Complex.exp_natCast_mul, ← Complex.exp_add, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have h2 : HasSum (fun n : ℕ ↦ (Real.exp (-c * |t - (((n : ℤ) + 1 : ℤ) : ℝ)|) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) + 1 : ℤ) : ℂ) * (x : ℂ)))
      (Complex.exp (-c * (1 - t) + 2 * Real.pi * Complex.I * x) /
        (1 - Complex.exp (-c + 2 * Real.pi * Complex.I * x))) := by
    have hg := (hasSum_geometric_of_norm_lt_one (by simpa using hr 1)).mul_left
      (Complex.exp (-(c : ℂ) * (1 - (t : ℂ)) + 2 * Real.pi * Complex.I * (x : ℂ)))
    rw [← div_eq_mul_inv] at hg; refine hg.congr_fun fun n ↦ ?_
    rw [show |t - (((n : ℤ) + 1 : ℤ) : ℝ)| = (1 - t) + (n : ℝ) by
        rw [abs_of_nonpos (by push_cast; linarith [ht.2, Nat.cast_nonneg (α := ℝ) n])]; push_cast
        ring,
      ← Complex.exp_natCast_mul, ← Complex.exp_add, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [zakTransform_def, tsum_int_split h1.summable h2.summable, h1.tsum_eq, h2.tsum_eq]

/-- Alternating lattice sum of the Laplace kernel `exp (-c * |y + n * p|)` for `0 < c`, `0 < p`,
and `y ∈ [0, p]`. -/
theorem alternating_tsum_exp_neg_mul_abs {c p y : ℝ} (hc : 0 < c) (hp : 0 < p)
    (hy : y ∈ Set.Icc (0 : ℝ) p) :
    ∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-c * |y + n * p|) =
      (Real.exp (-c * y) - Real.exp (-c * (p - y))) / (1 + Real.exp (-c * p)) := by
  let r : ℝ := -Real.exp (-c * p)
  have hr : |r| < 1 := by
    rw [abs_neg, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; nlinarith
  have hrpow : ∀ n : ℕ, r ^ n = (-1 : ℝ) ^ n * Real.exp (-c * ((n : ℝ) * p)) := fun n ↦ by
    dsimp only [r]; rw [neg_eq_neg_one_mul, mul_pow, ← Real.exp_natCast_mul]; congr 2; ring
  have h1 : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (n : ℤ) * Real.exp (-c * |y + ((n : ℤ) : ℝ) * p|))
      (Real.exp (-c * y) / (1 - r)) := by
    have hg := (hasSum_geometric_of_abs_lt_one hr).mul_left (Real.exp (-c * y))
    rw [← div_eq_mul_inv] at hg; refine hg.congr_fun fun n ↦ ?_
    rw [abs_of_nonneg (by push_cast; nlinarith [hy.1, Nat.cast_nonneg (α := ℝ) n]), zpow_natCast,
      hrpow, show -c * (y + ((n : ℤ) : ℝ) * p) = -c * y + -c * ((n : ℝ) * p) by push_cast; ring,
      Real.exp_add]; ring
  have h2 : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (-((n : ℤ) + 1)) *
        Real.exp (-c * |y + ((-((n : ℤ) + 1) : ℤ) : ℝ) * p|))
      (-Real.exp (-c * (p - y)) / (1 - r)) := by
    have hg := (hasSum_geometric_of_abs_lt_one hr).mul_left (-Real.exp (-c * (p - y)))
    rw [← div_eq_mul_inv] at hg; refine hg.congr_fun fun n ↦ ?_
    have hsign : (-1 : ℝ) ^ (-((n : ℤ) + 1)) = -((-1 : ℝ) ^ n) := by
      rw [zpow_neg, zpow_add_one₀ (by norm_num), zpow_natCast]
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> simp [← two_mul, pow_add, pow_mul]
    rw [show |y + ((-((n : ℤ) + 1) : ℤ) : ℝ) * p| = (p - y) + (n : ℝ) * p by
        rw [abs_of_nonpos (by push_cast; nlinarith [hy.2, Nat.cast_nonneg (α := ℝ) n])]; push_cast
        ring,
      hsign, hrpow, show -c * ((p - y) + (n : ℝ) * p) = -c * (p - y) + -c * ((n : ℝ) * p) by ring,
      Real.exp_add]; ring
  rw [← (Equiv.neg ℤ).tsum_eq]; simp only [Equiv.neg_apply]
  rw [show (∑' m : ℤ, (-1 : ℝ) ^ (-m) * Real.exp (-c * |y + ((-m : ℤ) : ℝ) * p|)) =
      (∑' n : ℕ, (-1 : ℝ) ^ (n : ℤ) * Real.exp (-c * |y + ((n : ℤ) : ℝ) * p|)) +
        ∑' n : ℕ, (-1 : ℝ) ^ (-((n : ℤ) + 1)) *
          Real.exp (-c * |y + ((-((n : ℤ) + 1) : ℤ) : ℝ) * p|) from by
    simpa only [neg_neg] using
      tsum_int_split (f := fun m : ℤ ↦ (-1 : ℝ) ^ (-m) * Real.exp (-c * |y + ((-m : ℤ) : ℝ) * p|))
        (by simpa only [neg_neg] using h1.summable) h2.summable,
    h1.tsum_eq, h2.tsum_eq]; simp only [r, sub_neg_eq_add]; ring

private lemma norm_one_sub_exp_mul_exp_ne_zero {a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    1 - Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) * Complex.exp (a : ℂ) ≠ 0 := by
  intro h0
  have hnorm := congrArg norm (sub_eq_zero.mp h0)
  rw [norm_one, norm_mul, show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * ((1 : ℝ) : ℂ) * (t : ℂ) by simp,
    norm_exp_two_pi_I_mul, one_mul, Complex.norm_exp, Complex.ofReal_re] at hnorm
  exact ha (Real.exp_injective (by simpa [Real.exp_zero] using hnorm.symm))

/-- Closed-form Zak transform of the Cauchy–Lorentz kernel `s ↦ 1 / (s ^ 2 + c ^ 2)` (`0 < c`)
for `t : ℝ` and `x ∈ [0, 1]`. -/
theorem zakTransform_inv_sq_add_sq {c : ℝ} (hc : 0 < c) (t : ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    zakTransform (fun s : ℝ ↦ ((1 / (s ^ 2 + c ^ 2) : ℝ) : ℂ)) t x =
      -(Real.pi / c) * Complex.exp (2 * Real.pi * Complex.I * x * t) *
        (Complex.exp (2 * Real.pi * c * x) /
            (1 - Complex.exp (2 * Real.pi * Complex.I * t) * Complex.exp (2 * Real.pi * c)) -
          Complex.exp (-2 * Real.pi * c * x) /
            (1 - Complex.exp (2 * Real.pi * Complex.I * t) * Complex.exp (-2 * Real.pi * c))) := by
  let a : ℝ := 2 * Real.pi * c; have ha : 0 < a := by positivity
  let f : ℝ → ℂ := fun ξ ↦
    Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ)) * (Real.exp (-(a * |ξ|)) : ℂ)
  have hf_fourier : ∀ m : ℝ, 𝓕 f m =
      ((c / Real.pi : ℝ) : ℂ) * ((1 / ((t - m) ^ 2 + c ^ 2) : ℝ) : ℂ) := fun m ↦ by
    have hF : 𝓕 f m = 𝓕 (fun ξ : ℝ ↦ (Real.exp (-(a * |ξ|)) : ℂ)) (m - t) := by
      simp only [Real.fourier_eq', f, smul_eq_mul, RCLike.inner_apply, conj_trivial]
      exact integral_congr_ae (.of_forall fun ξ ↦ by
        dsimp only; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring)
    rw [hF, TauCeti.fourier_exp_neg_mul_abs ha (m - t), ← Complex.ofReal_mul]; congr 1
    have hden : (t - m) ^ 2 + c ^ 2 ≠ 0 := by positivity
    rw [show a ^ 2 + (2 * Real.pi * (m - t)) ^ 2 = (2 * Real.pi) ^ 2 * ((t - m) ^ 2 + c ^ 2) by
      dsimp only [a]; ring]
    dsimp only [a]; field_simp [Real.pi_ne_zero, hden]
  have hf_decay : f =O[cocompact ℝ] (|·| ^ (-(2 : ℝ))) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨(2 / a) ^ 2, Filter.eventually_of_mem
      (isCompact_closedBall (0 : ℝ) 1).compl_mem_cocompact fun ξ hξ ↦ ?_⟩
    simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le,
      Real.norm_eq_abs] at hξ
    rw [show ‖f ξ‖ = Real.exp (-(a * |ξ|)) by
        rw [norm_mul, norm_exp_two_pi_I_mul, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_nonneg _)],
      Real.norm_of_nonneg (by positivity), Real.exp_neg, Real.rpow_neg (abs_nonneg _),
      Real.rpow_two, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have h3 := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ a * |ξ|) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h3
    have hsq : (a * |ξ|) ^ 2 / 4 ≤ Real.exp (a * |ξ|) := by
      have : 0 ≤ a * |ξ| := by positivity
      norm_num at h3; nlinarith [sq_nonneg (a * |ξ|)]
    exact (show 1 ≤ ((2 / a) ^ 2 * (|ξ| ^ 2)⁻¹) * ((a * |ξ|) ^ 2 / 4) by
      field_simp [ha.ne', (by linarith : |ξ| ≠ 0)]; norm_num).trans
      (mul_le_mul_of_nonneg_left hsq (by positivity))
  have hFf_sum : Summable (fun m : ℤ ↦ 𝓕 f m) := by
    simp_rw [hf_fourier]; refine Summable.mul_left _ (Summable.of_norm ?_)
    have hcont : Continuous (fun s : ℝ ↦ ((1 / (s ^ 2 + c ^ 2) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.div (by fun_prop) fun s ↦ by positivity)
    exact (memWienerShiftSpace_of_inv_one_add_sq hcont.aestronglyMeasurable (C := max 1 (c ^ 2)⁻¹)
      (by positivity) fun s ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have h2 := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (c ^ 2)⁻¹) (sq_nonneg c)
        rw [inv_mul_cancel₀ (sq_pos_of_pos hc).ne'] at h2
        nlinarith [le_max_left (1 : ℝ) (c ^ 2)⁻¹, sq_nonneg s]).summable_norm_shift t
  have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable (by fun_prop : Continuous f)
    one_lt_two hf_decay hFf_sum x
  rw [show ∑' n : ℤ, f (x + n) = Complex.exp (2 * Real.pi * Complex.I * x * t) *
        zakTransform (fun s : ℝ ↦ (Real.exp (-a * |s|) : ℂ)) x (-t) by
      rw [zakTransform_def, ← tsum_mul_left, ← (Equiv.neg ℤ).tsum_eq]; refine tsum_congr fun m ↦ ?_
      simp only [Equiv.neg_apply, Int.cast_neg, f, neg_mul, sub_eq_add_neg, Complex.ofReal_neg]
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * ((x + -(m : ℝ) : ℝ) : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (t : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * -(t : ℂ) by push_cast; ring,
        Complex.exp_add]; ring,
    show ∑' m : ℤ, 𝓕 f m * AddCircle.fourier m (x : UnitAddCircle) =
        ((c / Real.pi : ℝ) : ℂ) * zakTransform (fun s : ℝ ↦ ((1 / (s ^ 2 + c ^ 2) : ℝ) : ℂ)) t x by
      rw [zakTransform_def, ← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
      rw [hf_fourier m, AddCircle.fourier_coe_apply, mul_assoc]
      congr 2; push_cast; rw [div_one]] at hpois
  have hzak : zakTransform (fun s : ℝ ↦ ((1 / (s ^ 2 + c ^ 2) : ℝ) : ℂ)) t x =
      ((Real.pi / c : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * x * t) *
        zakTransform (fun s : ℝ ↦ (Real.exp (-a * |s|) : ℂ)) x (-t) := by
    have hmul := congrArg (((Real.pi / c : ℝ) : ℂ) * ·) hpois.symm
    rwa [← mul_assoc, ← Complex.ofReal_mul, show (Real.pi / c) * (c / Real.pi) = 1 by
      field_simp [hc.ne', Real.pi_ne_zero], Complex.ofReal_one, one_mul, ← mul_assoc] at hmul
  rw [hzak, zakTransform_exp_neg_mul_abs_of_mem_Icc ha hx (-t)]
  have hterm1 : Complex.exp (-(a : ℂ) * (x : ℂ)) /
        (1 - Complex.exp (-(a : ℂ) - 2 * Real.pi * Complex.I * ((-t : ℝ) : ℂ))) =
      Complex.exp (-2 * Real.pi * c * x) /
        (1 - Complex.exp (2 * Real.pi * Complex.I * t) * Complex.exp (-2 * Real.pi * c)) := by
    rw [← Complex.exp_add]; congr 1
    · congr 1; dsimp only [a]; push_cast; ring
    · congr 2; dsimp only [a]; push_cast; ring
  have hden1 : 1 - Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) *
      Complex.exp (2 * Real.pi * (c : ℂ)) ≠ 0 := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using
      norm_one_sub_exp_mul_exp_ne_zero (a := 2 * Real.pi * c) (by positivity) t
  have hden2 : 1 - Complex.exp (-(a : ℂ) + 2 * Real.pi * Complex.I * ((-t : ℝ) : ℂ)) ≠ 0 := by
    have h := norm_one_sub_exp_mul_exp_ne_zero (a := -a) (neg_ne_zero.mpr ha.ne') (-t)
    rw [← Complex.exp_add] at h; convert h using 3; push_cast; ring
  have hterm2 : Complex.exp (-(a : ℂ) * (1 - (x : ℂ)) + 2 * Real.pi * Complex.I * ((-t : ℝ) : ℂ)) /
        (1 - Complex.exp (-(a : ℂ) + 2 * Real.pi * Complex.I * ((-t : ℝ) : ℂ))) =
      -(Complex.exp (2 * Real.pi * c * x) /
        (1 - Complex.exp (2 * Real.pi * Complex.I * t) * Complex.exp (2 * Real.pi * c))) := by
    rw [← neg_div, div_eq_div_iff hden2 hden1]
    have h1 : Complex.exp (-(a : ℂ) * (1 - (x : ℂ)) + 2 * Real.pi * Complex.I * ((-t : ℝ) : ℂ)) *
        (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) * Complex.exp (2 * Real.pi * (c : ℂ))) =
        Complex.exp (2 * Real.pi * (c : ℂ) * (x : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; dsimp only [a]; push_cast; ring
    have h2 : Complex.exp (2 * Real.pi * (c : ℂ) * (x : ℂ)) *
        Complex.exp (-(a : ℂ) + 2 * Real.pi * Complex.I * ((-t : ℝ) : ℂ)) =
        Complex.exp (-(a : ℂ) * (1 - (x : ℂ)) + 2 * Real.pi * Complex.I * ((-t : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; dsimp only [a]; push_cast; ring
    linear_combination -h1 - h2
  rw [hterm1, hterm2]; push_cast; ring

/-- Alternating Cauchy–Lorentz lattice sum (Zak transform slice at `x = 1/2`):
`∑' k : ℤ, (-1) ^ k / ((t - k) ^ 2 + c ^ 2)` in closed hyperbolic-trigonometric form. -/
theorem alternating_tsum_inv_sq_add_sq {c : ℝ} (hc : 0 < c) (t : ℝ) :
    ∑' k : ℤ, (-1 : ℝ) ^ k / ((t - k) ^ 2 + c ^ 2) =
      Real.pi * Real.cos (Real.pi * t) * Real.sinh (Real.pi * c) /
        (c * (Real.sinh (Real.pi * c) ^ 2 + Real.sin (Real.pi * t) ^ 2)) := by
  have hzak := zakTransform_inv_sq_add_sq hc t (x := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hlhs : zakTransform (fun s : ℝ ↦ ((1 / (s ^ 2 + c ^ 2) : ℝ) : ℂ)) t (1 / 2) =
      ((∑' k : ℤ, (-1 : ℝ) ^ k / ((t - k) ^ 2 + c ^ 2) : ℝ) : ℂ) := by
    rw [zakTransform_def, Complex.ofReal_tsum]; refine tsum_congr fun k ↦ ?_
    rw [show Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((1 / 2 : ℝ) : ℂ)) =
        (((-1 : ℝ) ^ k : ℝ) : ℂ) by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((1 / 2 : ℝ) : ℂ) =
          (k : ℂ) * (Real.pi * Complex.I) by push_cast; ring, Complex.exp_intCast_mul,
        Complex.exp_pi_mul_I, Complex.ofReal_zpow, Complex.ofReal_neg, Complex.ofReal_one]]
    push_cast; ring
  apply Complex.ofReal_injective; rw [← hlhs, hzak]
  let X : ℂ := Complex.exp ((Real.pi * c : ℝ) : ℂ)
  let Y : ℂ := Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I)
  have hX0 : X ≠ 0 := Complex.exp_ne_zero _
  have hY0 : Y ≠ 0 := Complex.exp_ne_zero _
  have h1 : Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) * (t : ℂ)) *
      Complex.exp (2 * Real.pi * (c : ℂ) * ((1 / 2 : ℝ) : ℂ)) = X * Y := by
    dsimp only [X, Y]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) * (t : ℂ)) *
      Complex.exp (-2 * Real.pi * (c : ℂ) * ((1 / 2 : ℝ) : ℂ)) = Y / X := by
    dsimp only [X, Y]; rw [← Complex.exp_add, ← Complex.exp_sub]; congr 1; push_cast; ring
  have h3 : Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) *
      Complex.exp (2 * Real.pi * (c : ℂ)) = (X * Y) ^ 2 := by
    dsimp only [X, Y]; rw [← Complex.exp_add, ← Complex.exp_add, sq, ← Complex.exp_add]
    congr 1; push_cast; ring
  have h4 : Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) *
      Complex.exp (-2 * Real.pi * (c : ℂ)) = (Y / X) ^ 2 := by
    dsimp only [X, Y]; rw [← Complex.exp_add, ← Complex.exp_sub, sq, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hden1 : 1 - (X * Y) ^ 2 ≠ 0 := by
    rw [← h3]; simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using
      norm_one_sub_exp_mul_exp_ne_zero (a := 2 * Real.pi * c) (by positivity) t
  have hden2 : 1 - (Y / X) ^ 2 ≠ 0 := by
    rw [← h4]; simpa only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat, neg_mul]
      using norm_one_sub_exp_mul_exp_ne_zero (a := -(2 * Real.pi * c))
        (by linarith [mul_pos Real.pi_pos hc]) t
  have hX2Y2 : X ^ 2 - Y ^ 2 ≠ 0 := fun h0 ↦ hden2 (by
    rw [div_pow, sub_eq_zero, eq_div_iff (pow_ne_zero 2 hX0), one_mul]; exact sub_eq_zero.mp h0)
  rw [h3, h4, mul_assoc (-(Real.pi / (c : ℂ))), mul_sub, ← mul_div_assoc, ← mul_div_assoc, h1, h2,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow,
    show ((Real.cos (Real.pi * t) : ℝ) : ℂ) = (Y + Y⁻¹) / 2 by
      rw [Complex.ofReal_cos, Complex.cos, ← Complex.exp_neg]; dsimp only [Y]; congr 3; ring,
    show ((Real.sin (Real.pi * t) : ℝ) : ℂ) = (Y - Y⁻¹) / (2 * Complex.I) by
      rw [Complex.ofReal_sin, Complex.sin, ← Complex.exp_neg]; dsimp only [Y]
      rw [show -((Real.pi * t : ℝ) : ℂ) * Complex.I =
        -(((Real.pi * t : ℝ) : ℂ) * Complex.I) by ring]
      field_simp [Complex.I_ne_zero]; ring_nf; simp only [Complex.I_sq]; ring,
    show ((Real.sinh (Real.pi * c) : ℝ) : ℂ) = (X - X⁻¹) / 2 by
      rw [Real.sinh_eq]; dsimp only [X]; rw [← Complex.exp_neg]; push_cast; rfl,
    show ((X - X⁻¹) / 2) ^ 2 + ((Y - Y⁻¹) / (2 * Complex.I)) ^ 2 =
      -((X ^ 2 - Y ^ 2) * (1 - (X * Y) ^ 2)) / (4 * X ^ 2 * Y ^ 2) by
      field_simp [hX0, hY0, Complex.I_ne_zero]; ring_nf; simp only [Complex.I_sq]; ring,
    show X * Y / (1 - (X * Y) ^ 2) - (Y / X) / (1 - (Y / X) ^ 2) =
      X * Y * (X ^ 2 - Y ^ 2 - (1 - (X * Y) ^ 2)) / ((1 - (X * Y) ^ 2) * (X ^ 2 - Y ^ 2)) by
      have h1' : 1 - X ^ 2 * Y ^ 2 ≠ 0 := by rwa [← mul_pow]
      field_simp [hX0, hden1, hden2, hX2Y2, h1']]
  field_simp [Complex.ofReal_ne_zero.mpr hc.ne', hX0, hY0, hden1, hX2Y2]; ring

/-! ### Non-vacuity witnesses -/

/-- Non-vacuity witness: the Zak transform of `1_{[0, 1)}` equals `1` on `[0, 1) × ℝ`. -/
theorem zakTransform_indicator_Ico {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) (x : ℝ) :
    zakTransform (Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) t x = 1 := by
  rw [zakTransform_def]
  simp_rw [show ∀ m : ℤ, Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)) (t - m) *
      Complex.exp (2 * Real.pi * Complex.I * m * x) = if m = 0 then 1 else 0 from fun m ↦ by
    by_cases hm : m = 0
    · subst hm; simp [Set.indicator_of_mem ht]
    · refine by simp [hm, Set.indicator_of_notMem (fun ⟨h1, h2⟩ ↦ by
        have : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < (m : ℝ) by linarith [ht.1])
        have : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by linarith [ht.2])
        omega : t - (m : ℝ) ∉ Set.Ico (0 : ℝ) 1)], tsum_ite_eq]

/-- Non-vacuity witness: at `(0, 0)`, the Zak transform of the Laplace kernel `exp (-c * |s|)`
evaluates to `(1 + exp (-c)) / (1 - exp (-c))`. -/
theorem zakTransform_exp_neg_mul_abs_zero_zero {c : ℝ} (hc : 0 < c) :
    zakTransform (fun s : ℝ ↦ (Real.exp (-c * |s|) : ℂ)) 0 0 =
      (1 + Complex.exp (-c)) / (1 - Complex.exp (-c)) := by
  rw [zakTransform_exp_neg_mul_abs_of_mem_Icc hc ⟨le_rfl, zero_le_one⟩ 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_zero, add_zero, mul_one]; ring

end Gabor
