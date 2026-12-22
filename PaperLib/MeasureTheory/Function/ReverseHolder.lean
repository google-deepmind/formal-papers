module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Instances

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Signed-Exponent $L^r$ Functionals, Reverse Hölder Inequality, and Variational Duality

This module develops the extended-nonnegative and real-valued signed-exponent $L^r(\mu)$
functionals ($r \neq 0$), the Reverse Hölder inequality in the conjugate regime $0 < p < 1$,
$q < 0$, $1 / p + 1 / q = 1$ (in both extended-nonnegative `lintegral` and real Bochner `integral`
forms, including automatic $L^p$ integrability), the exact variational duality and comparison
principle for negative-exponent functionals on $\sigma$-finite measure spaces, and concrete
equality, strictness, and exponent-sharpness witnesses on `Fin 2`. All results are proved
unconditionally under standard Lean axioms.

## Main declarations

- `MeasureTheory.signedLpNorm`, `MeasureTheory.realSignedLpNorm`: signed-exponent $L^r(\mu)$
  functionals on `α → ℝ≥0∞` and `α → ℝ`, together with boundary, scaling, a.e. congruence,
  monotonicity, `eLpNorm` / `eLpNorm'`, and `.toReal` / Bochner evaluation lemmas.
- `MeasureTheory.signedLpNorm_mul_le_lintegral`, `MeasureTheory.realSignedLpNorm_mul_le_lintegral`,
  `MeasureTheory.realSignedLpNorm_mul_le_integral_abs`,
  `MeasureTheory.integrable_rpow_of_integrable_mul_of_rpow_neg`,
  `MeasureTheory.integral_rpow_mul_integral_rpow_le_integral_abs_mul`,
  `MeasureTheory.integral_rpow_mul_integral_rpow_le_integral_mul`: Reverse Hölder inequalities in
  `ℝ≥0∞` and Bochner `ℝ`.
- `MeasureTheory.exists_signedLpNorm_eq_lintegral_mul`,
  `MeasureTheory.signedLpNorm_eq_iInf_lintegral_mul`,
  `MeasureTheory.signedLpNorm_le_of_lintegral_mul_le`: variational attainment, duality on
  $\sigma$-finite spaces, and dual comparison principle.
- `MeasureTheory.reverseHolder_eq_witness_fin2`, `MeasureTheory.reverseHolder_lt_witness_fin2`,
  `MeasureTheory.reverseHolder_exponent_sharpness_fin2`: equality, strictness, and $p > 1$
  exponent-sharpness witnesses on `(Fin 2, Measure.count)`.

## References

* Tiantian Zhou, Yutian Lei, *Reversed inequality of the Herbst-type and the related
  Euler-Lagrange system*, arXiv:2607.05928 (2026) (source licensed under CC0 1.0).
-/

public section

open Set Function
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Part 1: Signed-exponent $L^r(\mu)$ functionals -/

section SignedLpNorm

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The **signed-exponent $L^r(\mu)$ functional** `(∫⁻ x, f x ^ r ∂μ) ^ (1 / r)`. -/
noncomputable def signedLpNorm (f : α → ℝ≥0∞) (r : ℝ) (μ : Measure α := by volume_tac) :
    ℝ≥0∞ := (∫⁻ x, f x ^ r ∂μ) ^ (1 / r)

/-- The **real-valued signed-exponent $L^r(\mu)$ functional**. -/
noncomputable def realSignedLpNorm (f : α → ℝ) (r : ℝ) (μ : Measure α := by volume_tac) :
    ℝ≥0∞ := signedLpNorm (fun x ↦ ENNReal.ofReal |f x|) r μ

/-- Definitional unfolding of `MeasureTheory.signedLpNorm`. -/
theorem signedLpNorm_def (f : α → ℝ≥0∞) (r : ℝ) (μ : Measure α) :
    signedLpNorm f r μ = (∫⁻ x, f x ^ r ∂μ) ^ (1 / r) := by rfl

/-- Definitional unfolding of `MeasureTheory.realSignedLpNorm`. -/
theorem realSignedLpNorm_def (f : α → ℝ) (r : ℝ) (μ : Measure α) :
    realSignedLpNorm f r μ = signedLpNorm (fun x ↦ ENNReal.ofReal |f x|) r μ := by rfl

@[simp, grind =] theorem signedLpNorm_zero_measure (f : α → ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    signedLpNorm f r (0 : Measure α) = 0 := by simp [signedLpNorm_def, hr]

@[simp, grind =] theorem signedLpNorm_zero_measure_of_neg (f : α → ℝ≥0∞) {r : ℝ} (hr : r < 0) :
    signedLpNorm f r (0 : Measure α) = ⊤ := by simp [signedLpNorm_def, hr]

@[simp, grind =] theorem signedLpNorm_zero_of_pos {r : ℝ} (hr : 0 < r) (μ : Measure α) :
    signedLpNorm (0 : α → ℝ≥0∞) r μ = 0 := by simp [signedLpNorm_def, hr]

@[simp] theorem signedLpNorm_zero_of_neg {r : ℝ} (hr : r < 0) {μ : Measure α} (hμ : μ ≠ 0) :
    signedLpNorm (0 : α → ℝ≥0∞) r μ = 0 := by simp [signedLpNorm_def, hr, hμ]

@[simp, grind =] theorem realSignedLpNorm_zero_measure (f : α → ℝ) {r : ℝ} (hr : 0 < r) :
    realSignedLpNorm f r (0 : Measure α) = 0 := signedLpNorm_zero_measure _ hr

@[simp, grind =] theorem realSignedLpNorm_zero_measure_of_neg (f : α → ℝ) {r : ℝ} (hr : r < 0) :
    realSignedLpNorm f r (0 : Measure α) = ⊤ := signedLpNorm_zero_measure_of_neg _ hr

@[simp, grind =] theorem realSignedLpNorm_neg (f : α → ℝ) (r : ℝ) (μ : Measure α) :
    realSignedLpNorm (-f) r μ = realSignedLpNorm f r μ := by simp [realSignedLpNorm_def]

@[simp] theorem realSignedLpNorm_abs (f : α → ℝ) (r : ℝ) (μ : Measure α) :
    realSignedLpNorm (fun x ↦ |f x|) r μ = realSignedLpNorm f r μ := by simp [realSignedLpNorm_def]

private lemma rpow_le_rpow_of_neg {a b : ℝ≥0∞} {z : ℝ} (hz : z < 0) (hab : a ≤ b) :
    b ^ z ≤ a ^ z := by
  have hneg : ∀ x : ℝ≥0∞, x ^ z = (x ^ (-z))⁻¹ := fun x ↦ by rw [← ENNReal.rpow_neg, neg_neg]
  rw [hneg b, hneg a]; exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow hab (neg_nonneg.2 hz.le))

private lemma rpow_const_mul_eq {c a : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (r : ℝ) :
    (c * a) ^ r = c ^ r * a ^ r := by rw [ENNReal.mul_rpow_eq_ite]; simp [hc0, hctop]

private lemma rpow_ne_zero_ne_top {a : ℝ≥0∞} (ha0 : a ≠ 0) (hatop : a ≠ ⊤) (z : ℝ) :
    a ^ z ≠ 0 ∧ a ^ z ≠ ⊤ :=
  ⟨(ENNReal.rpow_pos (pos_iff_ne_zero.2 ha0) hatop).ne', ENNReal.rpow_ne_top_of_ne_zero ha0 hatop⟩

@[simp] theorem signedLpNorm_const_mul {f : α → ℝ≥0∞} {r : ℝ} (hr : r ≠ 0) {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (μ : Measure α) :
    signedLpNorm (fun x ↦ c * f x) r μ = c * signedLpNorm f r μ := by
  simp only [signedLpNorm_def]; have hcr := rpow_ne_zero_ne_top hc0 hctop r
  rw [show (fun x ↦ (c * f x) ^ r) = fun x ↦ c ^ r * f x ^ r from
      funext fun x ↦ rpow_const_mul_eq hc0 hctop r,
    lintegral_const_mul' _ _ hcr.2, rpow_const_mul_eq hcr.1 hcr.2 (1 / r),
    ← ENNReal.rpow_mul, mul_one_div_cancel hr, ENNReal.rpow_one]

@[simp] theorem realSignedLpNorm_const_mul {f : α → ℝ} {r : ℝ} (hr : r ≠ 0) {c : ℝ}
    (hc : c ≠ 0) (μ : Measure α) :
    realSignedLpNorm (fun x ↦ c * f x) r μ = ENNReal.ofReal |c| * realSignedLpNorm f r μ := by
  simp only [realSignedLpNorm_def, abs_mul]
  rw [show (fun x ↦ ENNReal.ofReal (|c| * |f x|)) = fun x ↦
      ENNReal.ofReal |c| * ENNReal.ofReal |f x| from
      funext fun x ↦ ENNReal.ofReal_mul (abs_nonneg c)]
  exact signedLpNorm_const_mul hr (ENNReal.ofReal_pos.2 (abs_pos.2 hc)).ne'
    ENNReal.ofReal_ne_top μ

/-- Congruence of `signedLpNorm` under `μ`-a.e. equality. -/
theorem signedLpNorm_congr_ae {f g : α → ℝ≥0∞} {r : ℝ} (h : f =ᵐ[μ] g) :
    signedLpNorm f r μ = signedLpNorm g r μ := by
  simp only [signedLpNorm_def]; congr 1; exact lintegral_congr_ae (h.mono fun _ hx ↦ by
    dsimp only; rw [hx])

/-- Congruence of `realSignedLpNorm` under `μ`-a.e. equality. -/
theorem realSignedLpNorm_congr_ae {f g : α → ℝ} {r : ℝ} (h : f =ᵐ[μ] g) :
    realSignedLpNorm f r μ = realSignedLpNorm g r μ :=
  signedLpNorm_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

/-- **Monotonicity of `signedLpNorm` for every nonzero exponent `r ≠ 0`**. -/
theorem signedLpNorm_mono_ae {f g : α → ℝ≥0∞} {r : ℝ} (hr : r ≠ 0) (h : f ≤ᵐ[μ] g) :
    signedLpNorm f r μ ≤ signedLpNorm g r μ := by
  simp only [signedLpNorm_def]
  rcases hr.lt_or_gt with hrneg | hrpos
  · exact rpow_le_rpow_of_neg (one_div_neg.2 hrneg)
      (lintegral_mono_ae (h.mono fun _ hx ↦ rpow_le_rpow_of_neg hrneg hx))
  · exact ENNReal.rpow_le_rpow (lintegral_mono_ae (h.mono fun _ hx ↦
      ENNReal.rpow_le_rpow hx hrpos.le)) (one_div_pos.2 hrpos).le

/-- Pointwise monotonicity of `signedLpNorm` for `r ≠ 0`. -/
theorem signedLpNorm_mono {f g : α → ℝ≥0∞} {r : ℝ} (hr : r ≠ 0) (h : ∀ x, f x ≤ g x) :
    signedLpNorm f r μ ≤ signedLpNorm g r μ :=
  signedLpNorm_mono_ae hr (Filter.Eventually.of_forall h)

/-- Monotonicity of `realSignedLpNorm` for `r ≠ 0` under a.e. domination `|f| ≤ |g|`. -/
theorem realSignedLpNorm_mono_ae {f g : α → ℝ} {r : ℝ} (hr : r ≠ 0)
    (h : ∀ᵐ x ∂μ, |f x| ≤ |g x|) : realSignedLpNorm f r μ ≤ realSignedLpNorm g r μ :=
  signedLpNorm_mono_ae hr (h.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx)

/-- Unconditional identification of `realSignedLpNorm` with Mathlib's `eLpNorm'`. -/
theorem realSignedLpNorm_eq_eLpNorm' (f : α → ℝ) (r : ℝ) (μ : Measure α) :
    realSignedLpNorm f r μ = eLpNorm' f r μ := by
  simp only [realSignedLpNorm_def, signedLpNorm_def, eLpNorm'_eq_lintegral_eNorm,
    Real.eNorm_eq_ofReal_abs]

/-- Compatibility of `realSignedLpNorm` with `eLpNorm` for `0 < r` and `AEStronglyMeasurable`. -/
theorem realSignedLpNorm_eq_eLpNorm {f : α → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : AEStronglyMeasurable f μ) : realSignedLpNorm f r μ = eLpNorm f (ENNReal.ofReal r) μ := by
  rw [realSignedLpNorm_eq_eLpNorm',
    eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hr.le]

private lemma ae_ofReal_rpow_eq {f : α → ℝ} {r : ℝ} (hr : r ≠ 0) (hf : AEMeasurable f μ)
    (hf0 : 0 ≤ᵐ[μ] f) (htop : ∫⁻ x, ENNReal.ofReal (f x) ^ r ∂μ < ⊤) :
    (fun x ↦ ENNReal.ofReal (f x ^ r)) =ᵐ[μ] fun x ↦ ENNReal.ofReal (f x) ^ r := by
  rcases hr.lt_or_gt with hrneg | hrpos
  · have hf_ne : ∀ᵐ x ∂μ, f x ≠ 0 := by
      filter_upwards [ae_lt_top' (hf.ennreal_ofReal.pow_const r) htop.ne, hf0] with x hx _ hxeq
      rw [hxeq, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg hrneg] at hx; exact (lt_irrefl ⊤) hx
    exact (hf0.and hf_ne).mono fun _ ⟨h0, hne⟩ ↦
      (ENNReal.ofReal_rpow_of_pos (lt_of_le_of_ne h0 hne.symm)).symm
  · exact hf0.mono fun x h0 ↦ (ENNReal.ofReal_rpow_of_nonneg h0 hrpos.le).symm

/-- Finiteness of `∫⁻ x, ENNReal.ofReal (f x) ^ r ∂μ` implies Bochner integrability of `f ^ r`. -/
theorem integrable_rpow_of_realSignedLpNorm_lt_top {f : α → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hf : AEMeasurable f μ) (hf0 : 0 ≤ᵐ[μ] f) (htop : ∫⁻ x, ENNReal.ofReal (f x) ^ r ∂μ < ⊤) :
    Integrable (fun x ↦ f x ^ r) μ := by
  have hcongr : (fun x ↦ ‖f x ^ r‖ₑ) =ᵐ[μ] fun x ↦ ENNReal.ofReal (f x) ^ r := by
    filter_upwards [hf0, ae_ofReal_rpow_eq hr hf hf0 htop] with x hx hrew
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hx _), hrew]
  exact ⟨(hf.pow_const r).aestronglyMeasurable, (lintegral_congr_ae hcongr).trans_lt htop⟩

/-- Evaluation of `(realSignedLpNorm f r μ).toReal` as `(∫ x, f x ^ r ∂μ) ^ (1 / r)`. -/
theorem realSignedLpNorm_toReal_eq {f : α → ℝ} {r : ℝ} (hr : r ≠ 0) (hf : AEMeasurable f μ)
    (hf0 : 0 ≤ᵐ[μ] f) (htop : ∫⁻ x, ENNReal.ofReal (f x) ^ r ∂μ < ⊤) :
    (realSignedLpNorm f r μ).toReal = (∫ x, f x ^ r ∂μ) ^ (1 / r) := by
  have hint := integrable_rpow_of_realSignedLpNorm_lt_top hr hf hf0 htop
  have hcongr_abs : (fun x ↦ ENNReal.ofReal |f x| ^ r) =ᵐ[μ] fun x ↦ ENNReal.ofReal (f x) ^ r :=
    hf0.mono fun x hx ↦ by dsimp only; rw [abs_of_nonneg hx]
  have hnn : 0 ≤ᵐ[μ] fun x ↦ f x ^ r := hf0.mono fun _ hx ↦ Real.rpow_nonneg hx _
  have hof : ENNReal.ofReal (∫ x, f x ^ r ∂μ) = ∫⁻ x, ENNReal.ofReal (f x) ^ r ∂μ :=
    (ofReal_integral_eq_lintegral_ofReal hint hnn).trans
      (lintegral_congr_ae (ae_ofReal_rpow_eq hr hf hf0 htop))
  rw [realSignedLpNorm_def, signedLpNorm_def, lintegral_congr_ae hcongr_abs, ← hof,
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]

/-- Exact `ℝ≥0∞` identification when `0 < ∫⁻ x, ENNReal.ofReal (f x) ^ r ∂μ < ⊤`. -/
theorem realSignedLpNorm_eq_ofReal_integral_rpow {f : α → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hf : AEMeasurable f μ) (hf0 : 0 ≤ᵐ[μ] f) (hpos : 0 < ∫⁻ x, ENNReal.ofReal (f x) ^ r ∂μ)
    (htop : ∫⁻ x, ENNReal.ofReal (f x) ^ r ∂μ < ⊤) :
    realSignedLpNorm f r μ = ENNReal.ofReal ((∫ x, f x ^ r ∂μ) ^ (1 / r)) := by
  have hcongr_abs : (fun x ↦ ENNReal.ofReal |f x| ^ r) =ᵐ[μ] fun x ↦ ENNReal.ofReal (f x) ^ r :=
    hf0.mono fun x hx ↦ by dsimp only; rw [abs_of_nonneg hx]
  have hne_top : realSignedLpNorm f r μ ≠ ⊤ := by
    rw [realSignedLpNorm_def, signedLpNorm_def, lintegral_congr_ae hcongr_abs]
    exact ENNReal.rpow_ne_top_of_ne_zero hpos.ne' htop.ne
  rw [← ENNReal.ofReal_toReal hne_top, realSignedLpNorm_toReal_eq hr hf hf0 htop]

end SignedLpNorm

/-! ### Part 2: Reverse Hölder inequality and variational duality -/

section ReverseHolder

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private lemma neg_of_reverseHolder {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hpq : 1 / p + 1 / q = 1) : q < 0 := one_div_neg.1 (by linarith [(one_lt_div hp0).2 hp1])

/-- **Reverse Hölder inequality in `ℝ≥0∞`**: for `0 < p < 1` and `1 / p + 1 / q = 1` (so `q < 0`),
`signedLpNorm f p μ * signedLpNorm g q μ ≤ ∫⁻ x, f x * g x ∂μ`. -/
theorem signedLpNorm_mul_le_lintegral {f g : α → ℝ≥0∞} {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hpq : 1 / p + 1 / q = 1) (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    signedLpNorm f p μ * signedLpNorm g q μ ≤ ∫⁻ x, f x * g x ∂μ := by
  have hq : q < 0 := neg_of_reverseHolder hp0 hp1 hpq; have h1p : 0 < 1 - p := sub_pos.2 hp1
  let If := ∫⁻ x, f x ^ p ∂μ; let Ig := ∫⁻ x, g x ^ q ∂μ; let J := ∫⁻ x, f x * g x ∂μ
  rw [signedLpNorm_def, signedLpNorm_def]
  change If ^ (1 / p) * Ig ^ (1 / q) ≤ J
  rcases eq_or_ne Ig ⊤ with hIgtop | hIgtop
  · rw [hIgtop, ENNReal.top_rpow_of_neg (one_div_neg.2 hq), mul_zero]; exact zero_le
  rcases eq_or_ne J ⊤ with hJtop | hJtop; · rw [hJtop]; exact le_top
  rcases eq_or_ne If 0 with hIf0 | hIf0
  · rw [hIf0, ENNReal.zero_rpow_of_pos (one_div_pos.2 hp0), zero_mul]; exact zero_le
  have hg_ne0 : ∀ᵐ x ∂μ, g x ≠ 0 := by
    filter_upwards [ae_lt_top' (hg.pow_const q) hIgtop] with x hx hxg0
    rw [hxg0, ENNReal.zero_rpow_of_neg hq] at hx; exact (lt_irrefl ⊤) hx
  have hfg_top : ∀ᵐ x ∂μ, f x * g x ≠ ⊤ := (ae_lt_top' (hf.mul hg) hJtop).mono fun _ hx ↦ hx.ne
  have hpt : ∀ᵐ x ∂μ, f x ^ p ≤ (f x * g x) ^ p * g x ^ (-p) := by
    filter_upwards [hg_ne0, hfg_top] with x hxg0 hfgtop
    rcases eq_or_ne (f x) 0 with hfx0 | hfx0
    · simp [hfx0, ENNReal.zero_rpow_of_pos hp0]
    · have hxgtop : g x ≠ ⊤ := fun htop ↦ hfgtop (by rw [htop, ENNReal.mul_top hfx0])
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, mul_assoc,
        ← ENNReal.rpow_add _ _ hxg0 hxgtop, add_neg_cancel, ENNReal.rpow_zero, mul_one]
  have hqexp : (-p) * (1 / (1 - p)) = q := by
    have hq_inv : 1 / q = (p - 1) / p := by
      rw [show 1 / q = 1 - 1 / p by linarith]; field_simp [hp0.ne']
    rw [show q = p / (p - 1) by rw [← one_div_one_div q, hq_inv, one_div_div]]
    have hsub : 1 - p ≠ 0 := h1p.ne'; have hsub' : p - 1 ≠ 0 := by linarith
    field_simp [hsub, hsub']; ring
  have hholder : If ≤ J ^ p * Ig ^ (1 - p) := by
    have hrs : (1 / p).HolderConjugate (1 / (1 - p)) :=
      Real.holderConjugate_iff.2 ⟨(one_lt_div hp0).2 hp1, by simp only [one_div, inv_inv]; ring⟩
    have hmain := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hrs ((hf.mul hg).pow_const p)
      (hg.pow_const (-p))
    simp only [Pi.mul_apply, one_div_one_div, show ∀ x, ((f x * g x) ^ p) ^ (1 / p) = f x * g x
      from fun x ↦ by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one],
      show ∀ x, (g x ^ (-p)) ^ (1 / (1 - p)) = g x ^ q from fun x ↦ by
        rw [← ENNReal.rpow_mul, hqexp]] at hmain
    exact (lintegral_mono_ae hpt).trans hmain
  have hIg0 : Ig ≠ 0 := fun h0 ↦
    hIf0 (le_antisymm (by simpa [h0, ENNReal.zero_rpow_of_pos h1p] using hholder) zero_le)
  have hpow : If ^ (1 / p) ≤ J * Ig ^ (-1 / q) := by
    have h1 := ENNReal.rpow_le_rpow hholder (one_div_pos.2 hp0).le
    rwa [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hp0).le, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one, show (1 - p) * (1 / p) =
      -1 / q by rw [neg_div, show 1 / q = 1 - 1 / p by linarith]; field_simp [hp0.ne']; ring] at h1
  calc If ^ (1 / p) * Ig ^ (1 / q) ≤ (J * Ig ^ (-1 / q)) * Ig ^ (1 / q) := by gcongr
    _ = J := by rw [mul_assoc, ← ENNReal.rpow_add _ _ hIg0 hIgtop, neg_div, neg_add_cancel,
        ENNReal.rpow_zero, mul_one]

/-- **Reverse Hölder inequality for `realSignedLpNorm` against `∫⁻`**. -/
theorem realSignedLpNorm_mul_le_lintegral {f g : α → ℝ} {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hpq : 1 / p + 1 / q = 1) (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    realSignedLpNorm f p μ * realSignedLpNorm g q μ ≤ ∫⁻ x, ENNReal.ofReal |f x * g x| ∂μ := by
  rw [realSignedLpNorm_def, realSignedLpNorm_def, show (fun x ↦ ENNReal.ofReal |f x * g x|) =
    fun x ↦ ENNReal.ofReal |f x| * ENNReal.ofReal |g x| from
      funext fun x ↦ by rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]]
  exact signedLpNorm_mul_le_lintegral hp0 hp1 hpq
    (ENNReal.measurable_ofReal.comp_aemeasurable (continuous_abs.measurable.comp_aemeasurable hf))
    (ENNReal.measurable_ofReal.comp_aemeasurable (continuous_abs.measurable.comp_aemeasurable hg))

/-- **Reverse Hölder inequality for `realSignedLpNorm` against a Bochner integral**. -/
theorem realSignedLpNorm_mul_le_integral_abs {f g : α → ℝ} {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hpq : 1 / p + 1 / q = 1) (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hfg : Integrable (fun x ↦ f x * g x) μ) :
    realSignedLpNorm f p μ * realSignedLpNorm g q μ ≤ ENNReal.ofReal (∫ x, |f x * g x| ∂μ) ∧
      (realSignedLpNorm f p μ).toReal * (realSignedLpNorm g q μ).toReal ≤
        ∫ x, |f x * g x| ∂μ := by
  have h1 : realSignedLpNorm f p μ * realSignedLpNorm g q μ ≤
      ENNReal.ofReal (∫ x, |f x * g x| ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hfg.abs
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)]
    exact realSignedLpNorm_mul_le_lintegral hp0 hp1 hpq hf hg
  refine ⟨h1, ?_⟩; rw [← ENNReal.toReal_mul]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
    (ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _))

/-- Automatic $L^p$ integrability of `|f| ^ p` in the Reverse Hölder regime. -/
theorem integrable_rpow_of_integrable_mul_of_rpow_neg {f g : α → ℝ} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hpq : 1 / p + 1 / q = 1) (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) (hg_ne : ∀ᵐ x ∂μ, g x ≠ 0) (hgq : Integrable (fun x ↦ |g x| ^ q) μ)
    (hfg : Integrable (fun x ↦ f x * g x) μ) : Integrable (fun x ↦ |f x| ^ p) μ := by
  rcases eq_or_ne μ 0 with rfl | hμ; · exact integrable_zero_measure
  have hg_abs : AEMeasurable (fun x ↦ |g x|) μ := continuous_abs.measurable.comp_aemeasurable hg
  have hf_abs : AEMeasurable (fun x ↦ |f x|) μ := continuous_abs.measurable.comp_aemeasurable hf
  have hIg_lt : ∫⁻ x, ENNReal.ofReal |g x| ^ q ∂μ < ⊤ := by
    rw [lintegral_congr_ae (hg_ne.mono fun x hx ↦ ENNReal.ofReal_rpow_of_pos (abs_pos.2 hx)),
      ← ofReal_integral_eq_lintegral_ofReal hgq
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    exact ENNReal.ofReal_lt_top
  have hIg_pos : 0 < ∫⁻ x, ENNReal.ofReal |g x| ^ q ∂μ := by
    by_contra hle
    have h0 := (lintegral_eq_zero_iff' (hg_abs.ennreal_ofReal.pow_const q)).1
      (nonpos_iff_eq_zero.1 (not_lt.1 hle))
    exact hμ (Measure.measure_univ_eq_zero.1 (by
      simpa [ae_iff] using show ∀ᵐ x ∂μ, False by
        filter_upwards [h0, hg_ne] with x hx0 hxne
        exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (abs_pos.2 hxne))
          ENNReal.ofReal_ne_top).ne' hx0))
  have hgn_pos : 0 < realSignedLpNorm g q μ := ENNReal.rpow_pos hIg_pos hIg_lt.ne
  have hmul_lt := (realSignedLpNorm_mul_le_integral_abs hp0 hp1 hpq hf hg hfg).1.trans_lt
    ENNReal.ofReal_lt_top
  have hfn_lt : realSignedLpNorm f p μ < ⊤ := by
    by_contra htop
    rw [top_le_iff.1 (not_lt.1 htop), ENNReal.top_mul hgn_pos.ne'] at hmul_lt
    exact (lt_irrefl ⊤) hmul_lt
  have hIf_lt : ∫⁻ x, ENNReal.ofReal |f x| ^ p ∂μ < ⊤ := by
    rw [realSignedLpNorm_def, signedLpNorm_def] at hfn_lt
    have hlt := ENNReal.rpow_lt_top_of_nonneg hp0.le hfn_lt.ne
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hlt
  exact integrable_rpow_of_realSignedLpNorm_lt_top hp0.ne' hf_abs
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hIf_lt

/-- **Reverse Hölder inequality (real Bochner integral form)**. -/
theorem integral_rpow_mul_integral_rpow_le_integral_abs_mul {f g : α → ℝ} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hpq : 1 / p + 1 / q = 1) (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) (hg_ne : ∀ᵐ x ∂μ, g x ≠ 0) (hgq : Integrable (fun x ↦ |g x| ^ q) μ)
    (hfg : Integrable (fun x ↦ f x * g x) μ) :
    (∫ x, |f x| ^ p ∂μ) ^ (1 / p) * (∫ x, |g x| ^ q ∂μ) ^ (1 / q) ≤ ∫ x, |f x * g x| ∂μ := by
  have hq : q < 0 := neg_of_reverseHolder hp0 hp1 hpq
  have hfp := integrable_rpow_of_integrable_mul_of_rpow_neg hp0 hp1 hpq hf hg hg_ne hgq hfg
  have hIf_lt : ∫⁻ x, ENNReal.ofReal |f x| ^ p ∂μ < ⊤ := by
    rw [show (fun x ↦ ENNReal.ofReal |f x| ^ p) = fun x ↦ ‖|f x| ^ p‖ₑ from funext fun x ↦ by
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _),
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]]
    exact hfp.hasFiniteIntegral
  have hIg_lt : ∫⁻ x, ENNReal.ofReal |g x| ^ q ∂μ < ⊤ :=
    (lintegral_congr_ae (hg_ne.mono fun x hx ↦ by
      dsimp only; rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _),
        ENNReal.ofReal_rpow_of_pos (abs_pos.2 hx)])).trans_lt hgq.hasFiniteIntegral
  have hf_abs : AEMeasurable (fun x ↦ |f x|) μ := continuous_abs.measurable.comp_aemeasurable hf
  have hg_abs : AEMeasurable (fun x ↦ |g x|) μ := continuous_abs.measurable.comp_aemeasurable hg
  have hf_tr := realSignedLpNorm_toReal_eq hp0.ne' hf_abs
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hIf_lt
  have hg_tr := realSignedLpNorm_toReal_eq hq.ne hg_abs
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hIg_lt
  rw [realSignedLpNorm_abs] at hf_tr hg_tr; rw [← hf_tr, ← hg_tr]
  exact (realSignedLpNorm_mul_le_integral_abs hp0 hp1 hpq hf hg hfg).2

/-- **Nonnegative Reverse Hölder inequality (real Bochner form)**. -/
theorem integral_rpow_mul_integral_rpow_le_integral_mul {f g : α → ℝ} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hpq : 1 / p + 1 / q = 1) (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) (hf0 : 0 ≤ᵐ[μ] f) (hg0 : ∀ᵐ x ∂μ, 0 < g x)
    (hgq : Integrable (fun x ↦ g x ^ q) μ) (hfg : Integrable (fun x ↦ f x * g x) μ) :
    (∫ x, f x ^ p ∂μ) ^ (1 / p) * (∫ x, g x ^ q ∂μ) ^ (1 / q) ≤ ∫ x, f x * g x ∂μ := by
  have h := integral_rpow_mul_integral_rpow_le_integral_abs_mul hp0 hp1 hpq hf hg
    (hg0.mono fun _ hx ↦ hx.ne')
    (hgq.congr (hg0.mono fun x hx ↦ by dsimp only; rw [abs_of_pos hx])) hfg
  have h1 : ∫ x, |f x| ^ p ∂μ = ∫ x, f x ^ p ∂μ :=
    integral_congr_ae (hf0.mono fun x hx ↦ by dsimp only; rw [abs_of_nonneg hx])
  have h2 : ∫ x, |g x| ^ q ∂μ = ∫ x, g x ^ q ∂μ :=
    integral_congr_ae (hg0.mono fun x hx ↦ by dsimp only; rw [abs_of_pos hx])
  have h3 : ∫ x, |f x * g x| ∂μ = ∫ x, f x * g x ∂μ := integral_congr_ae
    ((hf0.and hg0).mono fun _ ⟨h1, h2⟩ ↦ abs_of_nonneg (mul_nonneg h1 h2.le))
  rwa [h1, h2, h3] at h

/-- **Exact variational attainment for Reverse Hölder** when `0 < ∫⁻ x, F x ^ q ∂μ < ⊤`. -/
theorem exists_signedLpNorm_eq_lintegral_mul {F : α → ℝ≥0∞} (hF : AEMeasurable F μ)
    {q q' : ℝ} (hq'0 : 0 < q') (hq'1 : q' < 1) (hqq' : 1 / q + 1 / q' = 1)
    (hpos : 0 < ∫⁻ x, F x ^ q ∂μ) (htop : ∫⁻ x, F x ^ q ∂μ ≠ ⊤) :
    ∃ g : α → ℝ≥0∞, Measurable g ∧ signedLpNorm g q' μ = 1 ∧
      signedLpNorm F q μ = ∫⁻ x, F x * g x ∂μ := by
  have hq : q < 0 := neg_of_reverseHolder hq'0 hq'1 (by linarith)
  let Ftilde := hF.mk F; have hFt_meas := hF.measurable_mk
  have hFt_ae : F =ᵐ[μ] Ftilde := hF.ae_eq_mk
  let I : ℝ≥0∞ := ∫⁻ x, Ftilde x ^ q ∂μ
  have hI_eq : I = ∫⁻ x, F x ^ q ∂μ :=
    lintegral_congr_ae (hFt_ae.symm.mono fun _ hx ↦ by dsimp only; rw [hx])
  have hI0 : I ≠ 0 := hI_eq ▸ hpos.ne'; have hItop : I ≠ ⊤ := hI_eq ▸ htop
  let c : ℝ≥0∞ := I ^ (-1 / q'); have hcr := rpow_ne_zero_ne_top hI0 hItop (-1 / q')
  let g : α → ℝ≥0∞ := fun x ↦ c * Ftilde x ^ (q - 1)
  have hpow_exp : (q - 1) * q' = q := by
    have hq'_inv : 1 / q' = (q - 1) / q := by
      rw [show 1 / q' = 1 - 1 / q by linarith]; field_simp [hq.ne]
    rw [show q' = q / (q - 1) by rw [← one_div_one_div q', hq'_inv, one_div_div]]
    have hq1 : q - 1 ≠ 0 := by linarith
    field_simp [hq1]
  have hg_norm : signedLpNorm g q' μ = 1 := by
    rw [signedLpNorm_const_mul hq'0.ne' hcr.1 hcr.2, signedLpNorm_def,
      show (fun x ↦ (Ftilde x ^ (q - 1)) ^ q') = fun x ↦ Ftilde x ^ q from
        funext fun x ↦ by rw [← ENNReal.rpow_mul, hpow_exp]]
    change c * I ^ (1 / q') = 1
    rw [← ENNReal.rpow_add _ _ hI0 hItop, neg_div, neg_add_cancel, ENNReal.rpow_zero]
  have hFt_ne0 : ∀ᵐ x ∂μ, Ftilde x ≠ 0 := by
    filter_upwards [ae_lt_top' (hFt_meas.pow_const q).aemeasurable hItop] with x hx hx0
    have hx' : Ftilde x ^ q < ⊤ := hx; rw [hx0, ENNReal.zero_rpow_of_neg hq] at hx'
    exact (lt_irrefl ⊤) hx'
  have hmul_ae : (fun x ↦ F x * g x) =ᵐ[μ] fun x ↦ c * Ftilde x ^ q := by
    filter_upwards [hFt_ae, hFt_ne0] with x hxF hx0
    rw [hxF]; dsimp only [g]
    rcases eq_or_ne (Ftilde x) ⊤ with htopx | htopx
    · rw [htopx, ENNReal.top_rpow_of_neg (by linarith : q - 1 < 0), ENNReal.top_rpow_of_neg hq,
        mul_zero, mul_zero]
    · rw [mul_left_comm]; congr 1
      calc Ftilde x * Ftilde x ^ (q - 1) = Ftilde x ^ (1 : ℝ) * Ftilde x ^ (q - 1) := by
            rw [ENNReal.rpow_one]
        _ = Ftilde x ^ q := by rw [← ENNReal.rpow_add _ _ hx0 htopx, add_sub_cancel]
  have hint_eq : ∫⁻ x, F x * g x ∂μ = signedLpNorm F q μ := by
    rw [lintegral_congr_ae hmul_ae, lintegral_const_mul _ (hFt_meas.pow_const q)]
    change c * I = signedLpNorm F q μ; conv_lhs => rhs; rw [← ENNReal.rpow_one I]
    rw [← ENNReal.rpow_add _ _ hI0 hItop, show (-1 : ℝ) / q' + 1 = 1 / q by
      rw [neg_div]; linarith, signedLpNorm_def, hI_eq]
  exact ⟨g, (hFt_meas.pow_const (q - 1)).const_mul c, hg_norm, hint_eq.symm⟩

private lemma iInf_lintegral_mul_eq_zero_of_top [SigmaFinite μ] {F : α → ℝ≥0∞}
    (hF : AEMeasurable F μ) {q q' : ℝ} (hq'0 : 0 < q') (hq'1 : q' < 1) (hqq' : 1 / q + 1 / q' = 1)
    (hItop : ∫⁻ x, F x ^ q ∂μ = ⊤) :
    ⨅ (g : α → ℝ≥0∞) (_ : Measurable g) (_ : signedLpNorm g q' μ = 1), ∫⁻ x, F x * g x ∂μ =
      0 := by
  have hq : q < 0 := neg_of_reverseHolder hq'0 hq'1 (by linarith)
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε0 _ ↦ ?_) zero_le; rw [zero_add]
  let Ftilde := hF.mk F; have hFt_meas := hF.measurable_mk
  have hFt_ae : F =ᵐ[μ] Ftilde := hF.ae_eq_mk
  by_cases hzero_set : μ {x | Ftilde x = 0} ≠ 0
  · obtain ⟨n, hn⟩ : ∃ n, μ ({x | Ftilde x = 0} ∩ spanningSets μ n) ≠ 0 := by
      by_contra! hall
      exact hzero_set ((by rw [← Set.inter_iUnion, iUnion_spanningSets μ, Set.inter_univ] :
        {x | Ftilde x = 0} = ⋃ n, {x | Ftilde x = 0} ∩ spanningSets μ n) ▸ measure_iUnion_null hall)
    let E := {x | Ftilde x = 0} ∩ spanningSets μ n
    have hE_meas : MeasurableSet E :=
      (measurableSet_eq_fun hFt_meas measurable_const).inter (measurableSet_spanningSets μ n)
    have hE_top : μ E ≠ ⊤ :=
      ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top μ n)).ne
    have hcr := rpow_ne_zero_ne_top hn hE_top (-1 / q')
    let g : α → ℝ≥0∞ := fun x ↦ μ E ^ (-1 / q') * E.indicator 1 x
    have hg_norm : signedLpNorm g q' μ = 1 := by
      rw [signedLpNorm_const_mul hq'0.ne' hcr.1 hcr.2, signedLpNorm_def,
        show (fun x ↦ (E.indicator (1 : α → ℝ≥0∞) x) ^ q') = E.indicator 1 from
          funext fun x ↦ by by_cases hx : x ∈ E <;> simp [hx, ENNReal.zero_rpow_of_pos hq'0],
        lintegral_indicator_one hE_meas, ← ENNReal.rpow_add _ _ hn hE_top, neg_div,
        neg_add_cancel, ENNReal.rpow_zero]
    have hFg : ∫⁻ x, F x * g x ∂μ = 0 := by
      refine (lintegral_congr_ae (hFt_ae.mono fun x hx ↦ ?_)).trans lintegral_zero
      by_cases hxE : x ∈ E
      · have hx0 : Ftilde x = 0 := hxE.1; change F x * g x = 0; rw [hx, hx0, zero_mul]
      · simp [g, hxE]
    exact (iInf₂_le_of_le g ((measurable_const.indicator hE_meas).const_mul _)
      (iInf_le _ hg_norm)).trans (by simp [hFg])
  · push Not at hzero_set
    let S : ℕ → Set α := fun n ↦ spanningSets μ n ∩ {x | ENNReal.ofReal ((n + 1 : ℝ)⁻¹) ≤ Ftilde x}
    have hS_meas : ∀ n, MeasurableSet (S n) := fun n ↦
      (measurableSet_spanningSets μ n).inter (measurableSet_le measurable_const hFt_meas)
    have hS_mono : Monotone S := fun m n hmn x hx ↦
      ⟨monotone_spanningSets μ hmn hx.1, le_trans (ENNReal.ofReal_le_ofReal
        (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1))) hx.2⟩
    have hS_union : ⋃ n : ℕ, S n = {x | 0 < Ftilde x} := by
      ext x; refine ⟨fun hx ↦ lt_of_lt_of_le (ENNReal.ofReal_pos.2 (by positivity))
        (mem_iUnion.1 hx).choose_spec.2, fun hx ↦ ?_⟩
      obtain ⟨n₀, hn₀⟩ := mem_iUnion.1 ((iUnion_spanningSets μ).symm ▸ mem_univ x)
      obtain ⟨k, hk⟩ : ∃ k : ℕ, ENNReal.ofReal ((k + 1 : ℝ)⁻¹) ≤ Ftilde x := by
        rcases eq_or_ne (Ftilde x) ⊤ with htx | htx
        · exact ⟨0, htx ▸ le_top⟩
        · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos
            (show 0 < Ftilde x from hx).ne' htx)
          refine ⟨k, ?_⟩; rw [← ENNReal.ofReal_toReal htx]
          exact ENNReal.ofReal_le_ofReal (by simpa [one_div] using hk.le)
      exact mem_iUnion.2 ⟨max n₀ k, monotone_spanningSets μ (le_max_left _ _) hn₀,
        le_trans (ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity)
          (add_le_add ((Nat.cast_le (α := ℝ)).2 (le_max_right n₀ k)) le_rfl))) hk⟩
    have hsup_eq : ⨆ n : ℕ, ∫⁻ x, (S n).indicator (fun y ↦ Ftilde y ^ q) x ∂μ = ⊤ := by
      rw [← lintegral_iSup (fun n ↦ (hFt_meas.pow_const q).indicator (hS_meas n))
        (fun m n hmn x ↦ Set.indicator_le_indicator_of_subset (hS_mono hmn) (fun _ ↦ zero_le) x)]
      have hae_sup : (fun x ↦ ⨆ n : ℕ, (S n).indicator (fun y ↦ Ftilde y ^ q) x) =ᵐ[μ]
          fun x ↦ Ftilde x ^ q := by
        filter_upwards [show ∀ᵐ x ∂μ, 0 < Ftilde x from by
          rw [ae_iff]; simpa [pos_iff_ne_zero] using hzero_set] with x hx
        obtain ⟨n₀, hn₀⟩ := mem_iUnion.1 ((Set.ext_iff.1 hS_union x).2 hx)
        exact le_antisymm (iSup_le fun n ↦ Set.indicator_le_self _ _ _)
          (le_iSup_of_le n₀ (by simp [hn₀]))
      rw [lintegral_congr_ae hae_sup,
        (lintegral_congr_ae (hFt_ae.symm.mono fun x hx ↦ by rw [hx])).trans hItop]
    obtain ⟨n, hn⟩ : ∃ n, (ε : ℝ≥0∞) ^ q < ∫⁻ x, (S n).indicator (fun y ↦ Ftilde y ^ q) x ∂μ := by
      by_contra! hall
      exact (ENNReal.rpow_ne_top_of_ne_zero (by exact_mod_cast hε0.ne') ENNReal.coe_ne_top)
        (top_le_iff.1 (hsup_eq ▸ iSup_le hall))
    let In := ∫⁻ x, (S n).indicator (fun y ↦ Ftilde y ^ q) x ∂μ
    have hIn_top : In ≠ ⊤ := by
      have hfin : In ≤ ENNReal.ofReal ((n + 1 : ℝ)⁻¹) ^ q * μ (S n) := by
        refine (lintegral_mono fun x ↦ ?_).trans_eq
          (by rw [lintegral_indicator (hS_meas n), setLIntegral_const])
        by_cases hx : x ∈ S n
        · simp only [hx, indicator_of_mem]; exact rpow_le_rpow_of_neg hq hx.2
        · simp [hx]
      exact (hfin.trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_ne_top_of_ne_zero
        (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).lt_top
        ((measure_mono inter_subset_left).trans_lt (measure_spanningSets_lt_top μ n)))).ne
    have hIn_n : ∫⁻ x, Ftilde x ^ q ∂(μ.restrict (S n)) = In := by
      rw [← lintegral_indicator (hS_meas n)]
    obtain ⟨gn, hgn_meas, hgn1, hgn_eq⟩ := exists_signedLpNorm_eq_lintegral_mul
      (μ := μ.restrict (S n)) hFt_meas.aemeasurable hq'0 hq'1 hqq'
      (hIn_n.symm ▸ lt_of_le_of_lt zero_le hn) (hIn_n.symm ▸ hIn_top)
    let g : α → ℝ≥0∞ := (S n).indicator gn
    have hg_norm : signedLpNorm g q' μ = 1 := by
      rw [signedLpNorm_def, show (fun x ↦ g x ^ q') = (S n).indicator (fun x ↦ gn x ^ q') from
          funext fun x ↦ by by_cases hx : x ∈ S n <;> simp [g, hx, ENNReal.zero_rpow_of_pos hq'0],
        lintegral_indicator (hS_meas n)]; simpa [signedLpNorm_def] using hgn1
    have h1 : ∫⁻ x, F x * g x ∂μ = ∫⁻ x, Ftilde x * g x ∂μ :=
      lintegral_congr_ae (hFt_ae.mono fun x hx ↦ by change F x * g x = Ftilde x * g x; rw [hx])
    have h2 : ∫⁻ x, Ftilde x * g x ∂μ = ∫⁻ x in S n, Ftilde x * gn x ∂μ := by
      rw [← lintegral_indicator (hS_meas n)]
      exact lintegral_congr fun x ↦ by by_cases hx : x ∈ S n <;> simp [g, hx]
    have hFg : ∫⁻ x, F x * g x ∂μ = In ^ (1 / q) := by
      rw [h1, h2, ← hgn_eq, signedLpNorm_def, hIn_n]
    have hle_eps : In ^ (1 / q) ≤ (ε : ℝ≥0∞) :=
      (rpow_le_rpow_of_neg (one_div_neg.2 hq) hn.le).trans_eq
        (by rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne, ENNReal.rpow_one])
    exact (iInf₂_le_of_le g (hgn_meas.indicator (hS_meas n)) (iInf_le _ hg_norm)).trans
      (by rw [hFg]; exact hle_eps)

/-- **Reverse Hölder variational duality on $\sigma$-finite spaces**. -/
theorem signedLpNorm_eq_iInf_lintegral_mul [SigmaFinite μ] {F : α → ℝ≥0∞}
    (hF : AEMeasurable F μ) {q q' : ℝ} (hq'0 : 0 < q') (hq'1 : q' < 1)
    (hqq' : 1 / q + 1 / q' = 1) :
    signedLpNorm F q μ =
      ⨅ (g : α → ℝ≥0∞) (_ : Measurable g) (_ : signedLpNorm g q' μ = 1),
        ∫⁻ x, F x * g x ∂μ := by
  have hq : q < 0 := neg_of_reverseHolder hq'0 hq'1 (by linarith)
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun g hg ↦ le_iInf fun hg1 ↦ ?_
    have hrev := signedLpNorm_mul_le_lintegral (q := q) hq'0 hq'1 (by linarith) hg.aemeasurable hF
    rw [hg1, one_mul] at hrev; exact hrev.trans_eq (lintegral_congr fun x ↦ mul_comm _ _)
  · rcases eq_or_ne μ 0 with rfl | _
    · rw [signedLpNorm_zero_measure_of_neg _ hq]; exact le_top
    let I : ℝ≥0∞ := ∫⁻ x, F x ^ q ∂μ
    rcases eq_or_ne I 0 with hI0 | hI0
    · rw [signedLpNorm_def, show (∫⁻ x, F x ^ q ∂μ) = 0 from hI0,
        ENNReal.zero_rpow_of_neg (one_div_neg.2 hq)]; exact le_top
    rcases ne_or_eq I ⊤ with hItop | hItop
    · obtain ⟨g, hg_meas, hg1, hEq⟩ :=
        exists_signedLpNorm_eq_lintegral_mul hF hq'0 hq'1 hqq' (pos_iff_ne_zero.2 hI0) hItop
      rw [hEq]; exact iInf₂_le_of_le g hg_meas (iInf_le _ hg1)
    · rw [signedLpNorm_def, show (∫⁻ x, F x ^ q ∂μ) = ⊤ from hItop,
        ENNReal.top_rpow_of_neg (one_div_neg.2 hq),
        iInf_lintegral_mul_eq_zero_of_top hF hq'0 hq'1 hqq' hItop]

/-- **Reverse Hölder comparison principle on $\sigma$-finite spaces**. -/
theorem signedLpNorm_le_of_lintegral_mul_le [SigmaFinite μ] {F₁ F₂ : α → ℝ≥0∞}
    (hF₁ : AEMeasurable F₁ μ) (hF₂ : AEMeasurable F₂ μ) {q q' : ℝ}
    (hq'0 : 0 < q') (hq'1 : q' < 1) (hqq' : 1 / q + 1 / q' = 1)
    (hle : ∀ g : α → ℝ≥0∞, Measurable g → signedLpNorm g q' μ = 1 →
      ∫⁻ x, F₂ x * g x ∂μ ≤ ∫⁻ x, F₁ x * g x ∂μ) :
    signedLpNorm F₂ q μ ≤ signedLpNorm F₁ q μ := by
  rw [signedLpNorm_eq_iInf_lintegral_mul hF₂ hq'0 hq'1 hqq',
    signedLpNorm_eq_iInf_lintegral_mul hF₁ hq'0 hq'1 hqq']
  exact iInf₂_mono fun g hg ↦ iInf_mono fun hg1 ↦ hle g hg hg1

end ReverseHolder

/-! ### Part 3: Equality, strictness, and exponent-sharpness witnesses on `Fin 2` -/

section Witnesses

private lemma lintegral_count_fin2 (F : Fin 2 → ℝ≥0∞) : ∫⁻ i, F i ∂Measure.count = F 0 + F 1 := by
  rw [lintegral_count, tsum_fintype, Fin.sum_univ_two]

private lemma lintegral_one_four_half :
    ∫⁻ i : Fin 2, (if i = 0 then (1 : ℝ≥0∞) else 4) ^ (1 / 2 : ℝ) ∂Measure.count = 3 := by
  have h4 : (4 : ℝ≥0∞) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (4 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (2 : ℝ) by norm_num, ← ENNReal.rpow_mul]; norm_num
  rw [lintegral_count_fin2]; simp only [↓reduceIte, one_ne_zero, ENNReal.one_rpow, h4]; norm_num

/-- **Reverse Hölder equality witness** on `(Fin 2, count)` with `p = 1 / 2`, `q = -1`. -/
private theorem reverseHolder_eq_witness_fin2 :
    let f : Fin 2 → ℝ≥0∞ := fun i ↦ if i = 0 then 1 else 4
    let g : Fin 2 → ℝ≥0∞ := fun i ↦ if i = 0 then 1 else 2⁻¹
    signedLpNorm f (1 / 2) Measure.count * signedLpNorm g (-1) Measure.count =
      ∫⁻ i, f i * g i ∂Measure.count := by
  intro f g
  have hg_int : ∫⁻ i, g i ^ (-1 : ℝ) ∂Measure.count = 3 := by
    rw [lintegral_count_fin2]; simp [g, ENNReal.rpow_neg_one]; norm_num
  have hfg : ∫⁻ i, f i * g i ∂Measure.count = 3 := by
    rw [lintegral_count_fin2]; simp only [f, g, ↓reduceIte, one_ne_zero, mul_one]
    rw [show (4 : ℝ≥0∞) * 2⁻¹ = 2 by
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]]; norm_num
  rw [signedLpNorm_def, signedLpNorm_def, lintegral_one_four_half, hg_int, hfg, one_div_one_div,
    one_div_neg_one_eq_neg_one, ENNReal.rpow_neg_one, ENNReal.rpow_two,
    show (3 : ℝ≥0∞) ^ 2 = 3 * 3 by ring, mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]

/-- **Reverse Hölder strict-inequality witness** on `(Fin 2, count)` giving `9 / 2 < 5`. -/
private theorem reverseHolder_lt_witness_fin2 :
    let f : Fin 2 → ℝ≥0∞ := fun i ↦ if i = 0 then 1 else 4
    let g : Fin 2 → ℝ≥0∞ := fun _ ↦ 1
    signedLpNorm f (1 / 2) Measure.count * signedLpNorm g (-1) Measure.count <
      ∫⁻ i, f i * g i ∂Measure.count := by
  intro f g
  have hg_int : ∫⁻ i, g i ^ (-1 : ℝ) ∂Measure.count = 2 := by
    rw [lintegral_count_fin2]; simp [g]; norm_num
  have hfg : ∫⁻ i, f i * g i ∂Measure.count = 5 := by
    rw [lintegral_count_fin2]; simp [f, g]; norm_num
  rw [signedLpNorm_def, signedLpNorm_def, lintegral_one_four_half, hg_int, hfg, one_div_one_div,
    one_div_neg_one_eq_neg_one, ENNReal.rpow_neg_one, ENNReal.rpow_two]
  have hlt : (3 : ℝ≥0∞) ^ 2 * 2⁻¹ * 2 < 5 * 2 := by
    rw [mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]; norm_num
  exact (ENNReal.mul_lt_mul_iff_left (by norm_num) (by norm_num)).1 hlt

/-- **Reverse Hölder exponent-sharpness counterexample** for `p = 2 > 1`. -/
theorem reverseHolder_exponent_sharpness_fin2 :
    let f : Fin 2 → ℝ≥0∞ := fun i ↦ if i = 0 then 1 else 0
    let g : Fin 2 → ℝ≥0∞ := fun i ↦ if i = 0 then 0 else 1
    ¬ (signedLpNorm f 2 Measure.count * signedLpNorm g 2 Measure.count ≤
      ∫⁻ i, f i * g i ∂Measure.count) := by
  intro f g hle
  have hf_int : ∫⁻ i, f i ^ (2 : ℝ) ∂Measure.count = 1 := by rw [lintegral_count_fin2]; simp [f]
  have hg_int : ∫⁻ i, g i ^ (2 : ℝ) ∂Measure.count = 1 := by rw [lintegral_count_fin2]; simp [g]
  have hfg : ∫⁻ i, f i * g i ∂Measure.count = 0 := by rw [lintegral_count_fin2]; simp [f, g]
  rw [signedLpNorm_def, signedLpNorm_def, hf_int, hg_int, hfg, ENNReal.one_rpow, one_mul] at hle
  exact one_ne_zero (le_antisymm hle zero_le)

end Witnesses

end MeasureTheory
