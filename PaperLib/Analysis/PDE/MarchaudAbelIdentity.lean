module

public import PaperLib.Analysis.PDE.FractionalHeatOperator

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# One-Dimensional Marchaud--Abel Representation Identity

For fractional order `s ∈ (0, 1)`, this module defines the one-dimensional Marchaud tail operator
`FractionalHeat.marchaudTail` and the Beta-normalized Abel tail weight `FractionalHeat.abelWeight`
and proves the exact one-dimensional Marchaud--Abel representation identity
`FractionalHeat.marchaud_abel_representation`: for every bounded globally Lipschitz function
`g: ℝ → ℝ` on `[0, ∞)` and any truncation horizon `R > 0`,
\[
  g(0)
  = \int_R^\infty w_{s, R}(\tau) g(\tau)\,d\tau
  + \frac{1}{\Gamma(s)} \int_0^R \delta^{s - 1} (\mathcal{M}_s g)(\delta)\,d\delta.
\]
It also records positivity, monotonicity, unit total mass, quantitative boundary-layer integral
bounds for `abelWeight`, linearity/difference preservation, and global uniform bounds for
`marchaudTail`, all proved under standard Lean axioms.

## Main declarations

* `FractionalHeat.marchaudTail`, `FractionalHeat.marchaudTail_def`,
  `FractionalHeat.marchaudTail_apply`:
  one-dimensional Marchaud tail operator `|Γ(-s)|⁻¹ * ∫₀^∞ (g δ - g (δ + η)) / η^{1 + s} dη`.
* `FractionalHeat.abelWeight`, `FractionalHeat.abelWeight_def`, `FractionalHeat.abelWeight_apply`,
  `FractionalHeat.abelWeight_pos`, `FractionalHeat.abelWeight_nonneg`,
  `FractionalHeat.abelWeight_antitone`:
  Beta-normalized Abel tail weight `(Γ s * Γ (1 - s))⁻¹ * (R / (τ - R)) ^ s / τ`, positivity,
  nonnegativity, and antitonicity on `(R, ∞)`.
* `FractionalHeat.integrableOn_abelWeight`, `FractionalHeat.integral_abelWeight_eq_one`,
  `FractionalHeat.integral_abelWeight_Ioo_le`:
  integrability on `(R, ∞)`, unit mass `∫_R^∞ abelWeight s R τ dτ = 1`, and near-singularity
  boundary bound on `(R, R + h)`.
* `FractionalHeat.marchaudTail_sub`, `FractionalHeat.abs_marchaudTail_le`,
  `FractionalHeat.marchaud_abel_representation`:
  difference linearity, uniform bound, and exact Marchaud--Abel representation identity.

## Source correspondence

* Literature references: M. Riesz, *Acta Math.* 81 (1949), 1--223 (announcing 1938);
  P. R. Stinga & J. L. Torrea, *SIAM J. Math. Anal.* 49 (2017), 3893--3924;
  L. Caffarelli & L. Silvestre, in *Advances in Analysis: The Legacy of Elias M. Stein*,
  Princeton Mathematical Series, vol. 50, Princeton University Press, Princeton, NJ, 2014,
  63--83.
* `FractionalHeat.marchaudTail`,
  `FractionalHeat.abelWeight`.
* `FractionalHeat.abelWeight_pos`,
  `FractionalHeat.abelWeight_nonneg`, `FractionalHeat.abelWeight_antitone`,
  `FractionalHeat.integrableOn_abelWeight`, `FractionalHeat.integral_abelWeight_eq_one`,
  `FractionalHeat.integral_abelWeight_Ioo_le`.
* `FractionalHeat.marchaudTail_sub`,
  `FractionalHeat.abs_marchaudTail_le`.
* `FractionalHeat.marchaud_abel_representation`.

## References

* Wenxiong Chen, Lingwei Ma, *Gibbons' conjecture for entire solutions of master equations*,
  arXiv:2304.07888 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace FractionalHeat

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Real Topology

/-! ### Definitions and Basic Properties of the Marchaud Tail and Abel Weight -/

section Definitions

/-- One-dimensional Marchaud tail operator
`|Γ(-s)|⁻¹ * ∫ η in Ioi 0, (g δ - g (δ + η)) / η ^ (1 + s)`. -/
def marchaudTail (s : ℝ) (g : ℝ → ℝ) (δ : ℝ) : ℝ :=
  |Real.Gamma (-s)|⁻¹ * ∫ η in Set.Ioi (0 : ℝ), (g δ - g (δ + η)) / η ^ (1 + s)

theorem marchaudTail_def :
    marchaudTail = fun (s : ℝ) (g : ℝ → ℝ) (δ : ℝ) ↦
      |Real.Gamma (-s)|⁻¹ * ∫ η in Set.Ioi (0 : ℝ), (g δ - g (δ + η)) / η ^ (1 + s) := by
  rfl

@[simp]
theorem marchaudTail_apply (s : ℝ) (g : ℝ → ℝ) (δ : ℝ) :
    marchaudTail s g δ =
      |Real.Gamma (-s)|⁻¹ * ∫ η in Set.Ioi (0 : ℝ), (g δ - g (δ + η)) / η ^ (1 + s) := by
  rfl

/-- Beta-normalized Abel tail weight `(Γ s * Γ (1 - s))⁻¹ * (R / (τ - R)) ^ s / τ` on `(R, ∞)`. -/
def abelWeight (s R τ : ℝ) : ℝ :=
  (Real.Gamma s * Real.Gamma (1 - s))⁻¹ * (R / (τ - R)) ^ s / τ

theorem abelWeight_def :
    abelWeight = fun s R τ ↦ (Real.Gamma s * Real.Gamma (1 - s))⁻¹ * (R / (τ - R)) ^ s / τ := by
  rfl

@[simp]
theorem abelWeight_apply (s R τ : ℝ) :
    abelWeight s R τ = (Real.Gamma s * Real.Gamma (1 - s))⁻¹ * (R / (τ - R)) ^ s / τ := by
  rfl

/-- Strict positivity of `abelWeight s R τ` for `0 < s < 1`, `0 < R`, and `R < τ`. -/
theorem abelWeight_pos {s R τ : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hR : 0 < R) (hτ : R < τ) :
    0 < abelWeight s R τ := by
  have hgam : 0 < Real.Gamma s * Real.Gamma (1 - s) :=
    mul_pos (Real.Gamma_pos_of_pos hs₀) (Real.Gamma_pos_of_pos (sub_pos.mpr hs₁))
  have hτ₀ : 0 < τ := hR.trans hτ
  have hτR : 0 < τ - R := sub_pos.mpr hτ
  rw [abelWeight_apply]
  positivity

/-- Nonnegativity of `abelWeight s R τ` for `0 < s < 1`, `0 ≤ R`, and `R < τ`. -/
theorem abelWeight_nonneg {s R τ : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hR : 0 ≤ R) (hτ : R < τ) :
    0 ≤ abelWeight s R τ := by
  have hgam : 0 < Real.Gamma s * Real.Gamma (1 - s) :=
    mul_pos (Real.Gamma_pos_of_pos hs₀) (Real.Gamma_pos_of_pos (sub_pos.mpr hs₁))
  have hτ₀ : 0 < τ := hR.trans_lt hτ
  have hτR : 0 < τ - R := sub_pos.mpr hτ
  rw [abelWeight_apply]
  positivity

/-- Antitonicity of `abelWeight s R` on `Set.Ioi R` for `0 < s < 1` and `0 < R`. -/
theorem abelWeight_antitone {s R : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hR : 0 < R) :
    AntitoneOn (abelWeight s R) (Set.Ioi R) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hle
  have hτ₁_pos : 0 < τ₁ := hR.trans hτ₁
  have hτ₁R : 0 < τ₁ - R := sub_pos.mpr hτ₁
  have hτ₂R : 0 < τ₂ - R := sub_pos.mpr hτ₂
  have hgam_pos : 0 < Real.Gamma s * Real.Gamma (1 - s) :=
    mul_pos (Real.Gamma_pos_of_pos hs₀) (Real.Gamma_pos_of_pos (sub_pos.mpr hs₁))
  have hratio : R / (τ₂ - R) ≤ R / (τ₁ - R) :=
    div_le_div_of_nonneg_left hR.le hτ₁R (sub_le_sub_right hle R)
  have hrpow : (R / (τ₂ - R)) ^ s ≤ (R / (τ₁ - R)) ^ s :=
    Real.rpow_le_rpow (div_nonneg hR.le hτ₂R.le) hratio hs₀.le
  have hmul :
      (Real.Gamma s * Real.Gamma (1 - s))⁻¹ * (R / (τ₂ - R)) ^ s ≤
        (Real.Gamma s * Real.Gamma (1 - s))⁻¹ * (R / (τ₁ - R)) ^ s :=
    mul_le_mul_of_nonneg_left hrpow (inv_nonneg.mpr hgam_pos.le)
  rw [abelWeight_apply, abelWeight_apply]
  exact div_le_div₀ (by positivity) hmul hτ₁_pos hle

end Definitions

/-! ### Internal Beta, Power-Law, and Truncated-Kernel Lemmas -/

section Helpers

private def marchaudTailReg (s : ℝ) (g : ℝ → ℝ) (ε δ : ℝ) : ℝ :=
  |Real.Gamma (-s)|⁻¹ * ∫ η in Set.Ioi ε, (g δ - g (δ + η)) / η ^ (1 + s)

private theorem gamma_one_sub_eq_mul_abs_gamma_neg {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    Real.Gamma (1 - s) = s * |Real.Gamma (-s)| := by
  have hrec : Real.Gamma (1 - s) = -s * Real.Gamma (-s) := by
    simpa [sub_eq_add_neg, add_comm] using Real.Gamma_add_one (neg_ne_zero.mpr hs₀.ne')
  have hg_pos : 0 < Real.Gamma (1 - s) := Real.Gamma_pos_of_pos (sub_pos.mpr hs₁)
  have hg_neg : Real.Gamma (-s) < 0 := by nlinarith
  rw [abs_of_neg hg_neg, hrec]
  ring

private theorem abs_gamma_neg_ne_zero {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    |Real.Gamma (-s)| ≠ 0 := by
  have h := gamma_one_sub_eq_mul_abs_gamma_neg hs₀ hs₁
  have hg : 0 < Real.Gamma (1 - s) := Real.Gamma_pos_of_pos (sub_pos.mpr hs₁)
  intro h0
  rw [h0, mul_zero] at h
  linarith

private theorem integral_beta_sub {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    (∫ y in Set.Ioo (0 : ℝ) 1, y ^ (s - 1) * (1 - y) ^ (-s)) =
      Real.Gamma s * Real.Gamma (1 - s) := by
  have hu : 0 < (s : ℂ).re := by simpa using hs₀
  have hv : 0 < (1 - (s : ℂ)).re := by simpa using sub_pos.mpr hs₁
  have hbeta := Complex.betaIntegral_eq_Gamma_mul_div (s : ℂ) (1 - (s : ℂ)) hu hv
  have hsum : (s : ℂ) + (1 - (s : ℂ)) = 1 := by ring
  rw [hsum, Complex.Gamma_one, div_one, Complex.Gamma_ofReal,
    show (1 - (s : ℂ)) = ((1 - s : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
    ← Complex.ofReal_mul] at hbeta
  have hcongr :
      (∫ y in Set.Ioo (0 : ℝ) 1,
        (y : ℂ) ^ ((s : ℂ) - 1) * (1 - (y : ℂ)) ^ (1 - (s : ℂ) - 1)) =
      ∫ y in Set.Ioo (0 : ℝ) 1, ((y ^ (s - 1) * (1 - y) ^ (-s) : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    have hy0 : 0 < y := hy.1
    have hy1 : 0 < 1 - y := sub_pos.mpr hy.2
    rw [show ((s : ℂ) - 1) = ((s - 1 : ℝ) : ℂ) by push_cast; ring,
      show (1 - (y : ℂ)) = ((1 - y : ℝ) : ℂ) by push_cast; ring,
      show (1 - (s : ℂ) - 1) = ((-s : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_mul, ← Complex.ofReal_cpow hy0.le, ← Complex.ofReal_cpow hy1.le]
  have hcomplex :
      Complex.betaIntegral (s : ℂ) (1 - (s : ℂ)) =
        ((∫ y in Set.Ioo (0 : ℝ) 1, y ^ (s - 1) * (1 - y) ^ (-s) : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, hcongr, integral_complex_ofReal]
  rw [show (1 - (s : ℂ)) = ((1 - s : ℝ) : ℂ) by push_cast; ring] at hcomplex
  rw [hcomplex, Complex.ofReal_inj] at hbeta
  exact hbeta

private theorem integrableOn_rpow_Ioo {p a b : ℝ} (hp : -1 < p) (hab : a ≤ b) :
    IntegrableOn (fun x : ℝ ↦ x ^ p) (Set.Ioo a b) volume :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
    (intervalIntegral.intervalIntegrable_rpow' hp)).mono_set Ioo_subset_Ioc_self

private theorem integral_Ioo_rpow_eq {p a b : ℝ} (hp : -1 < p) (hab : a ≤ b) :
    ∫ x in Set.Ioo a b, x ^ p = (b ^ (p + 1) - a ^ (p + 1)) / (p + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    integral_rpow (Or.inl hp)]

private theorem integral_Ioo_sub_rpow_eq {p c a b : ℝ} (hp : -1 < p) (hab : a ≤ b) :
    ∫ x in Set.Ioo a b, (x - c) ^ p =
      ((b - c) ^ (p + 1) - (a - c) ^ (p + 1)) / (p + 1) := by
  have hpre : (fun x : ℝ ↦ x - c) ⁻¹' Set.Ioo (a - c) (b - c) = Set.Ioo a b := by
    ext x
    simp only [mem_preimage, mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith
  have hmp : MeasurePreserving (Homeomorph.subRight c) (volume.restrict (Set.Ioo a b))
      (volume.restrict (Set.Ioo (a - c) (b - c))) :=
    hpre ▸ (measurePreserving_sub_right volume c).restrict_preimage measurableSet_Ioo
  change ∫ x in Set.Ioo a b, ((Homeomorph.subRight c) x) ^ p = _
  rw [hmp.integral_comp (Homeomorph.subRight c).measurableEmbedding (fun u : ℝ ↦ u ^ p)]
  exact integral_Ioo_rpow_eq hp (by linarith)

private theorem integralOn_Ioi_sub_rpow {p δ ε : ℝ} (hp : p < -1) (hε : 0 < ε) :
    IntegrableOn (fun τ : ℝ ↦ (τ - δ) ^ p) (Set.Ioi (δ + ε)) volume ∧
      ∫ τ in Set.Ioi (δ + ε), (τ - δ) ^ p = ε ^ (p + 1) / (-(p + 1)) := by
  have hpre : (Homeomorph.addLeft δ) ⁻¹' Set.Ioi (δ + ε) = Set.Ioi ε := by
    ext x
    simp
  have hmp : MeasurePreserving (Homeomorph.addLeft δ) (volume.restrict (Set.Ioi ε))
      (volume.restrict (Set.Ioi (δ + ε))) :=
    hpre ▸ (measurePreserving_add_left volume δ).restrict_preimage measurableSet_Ioi
  refine ⟨?_, ?_⟩
  · have hpre_fn : (fun x : ℝ ↦ δ + x) ⁻¹' Set.Ioi (δ + ε) = Set.Ioi ε := by ext x; simp
    rw [← (measurePreserving_add_left volume δ).integrableOn_comp_preimage
      (Homeomorph.addLeft δ).measurableEmbedding, hpre_fn]
    refine (integrableOn_Ioi_rpow_of_lt hp hε).congr_fun (fun η _ ↦ ?_) measurableSet_Ioi
    dsimp only [Function.comp_def]
    rw [add_sub_cancel_left]
  · rw [← hmp.integral_comp (Homeomorph.addLeft δ).measurableEmbedding
      (fun τ : ℝ ↦ (τ - δ) ^ p)]
    have heq : (fun η : ℝ ↦ ((Homeomorph.addLeft δ) η - δ) ^ p) = fun η : ℝ ↦ η ^ p := by
      ext η
      change (δ + η - δ) ^ p = _
      rw [add_sub_cancel_left]
    rw [heq, integral_Ioi_rpow_of_lt hp hε]
    field_simp [(by linarith : p + 1 ≠ 0)]

private theorem continuousOn_nonneg_of_lip {L : ℝ} {g : ℝ → ℝ}
    (hg_lip : ∀ δ₁ ≥ 0, ∀ δ₂ ≥ 0, |g δ₁ - g δ₂| ≤ L * |δ₁ - δ₂|) :
    ContinuousOn g (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  have hL : 0 ≤ L := by
    have h01 := hg_lip 0 le_rfl 1 zero_le_one
    rw [show |(0 : ℝ) - 1| = 1 by norm_num, mul_one] at h01
    exact (abs_nonneg _).trans h01
  refine ⟨ε / (L + 1), div_pos hε (by linarith), fun y hy hxy ↦ ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  exact (hg_lip y hy x hx).trans_lt (by
    calc L * |y - x| ≤ (L + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hxy (by linarith)
      _ = ε := mul_div_cancel₀ _ (by linarith))

end Helpers

/-! ### Abel Weight Integrability, Unit Mass, and Near-Singularity Estimate -/

section AbelWeight

/-- Unit total mass of the Beta-normalized Abel tail weight:
`∫ τ in Set.Ioi R, abelWeight s R τ = 1` for `0 < s < 1` and `0 < R`. -/
theorem integral_abelWeight_eq_one {s R : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hR : 0 < R) :
    ∫ τ in Set.Ioi R, abelWeight s R τ = 1 := by
  let φ : ℝ → ℝ := fun y ↦ R / y
  have himg : φ '' Set.Ioo 0 1 = Set.Ioi R := by
    ext τ
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, rfl⟩
      exact (lt_div_iff₀ hy.1).mpr (by nlinarith [hy.2])
    · intro hτ
      have hτ_pos : 0 < τ := hR.trans hτ
      refine ⟨R / τ, ⟨div_pos hR hτ_pos, (div_lt_one hτ_pos).mpr hτ⟩, ?_⟩
      simp [φ, div_div_cancel₀ hR.ne']
  have hderiv : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt φ (-R / y ^ 2) (Set.Ioo 0 1) y := fun y hy ↦ by
    have hinv : HasDerivAt (fun x : ℝ ↦ R * x⁻¹) (R * (-(y ^ 2)⁻¹)) y :=
      (hasDerivAt_inv hy.1.ne').const_mul R
    refine (hinv.congr_deriv (by ring)).hasDerivWithinAt
  have hinj : Set.InjOn φ (Set.Ioo 0 1) := fun y₁ hy₁ y₂ hy₂ heq ↦ by
    dsimp only [φ] at heq
    field_simp [hy₁.1.ne', hy₂.1.ne', hR.ne'] at heq
    exact heq.symm
  have hjac := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
    (abelWeight s R)
  rw [himg] at hjac
  rw [hjac]
  have hcongr : Set.EqOn (fun y : ℝ ↦ |-R / y ^ 2| • abelWeight s R (φ y))
      (fun y : ℝ ↦ (Real.Gamma s * Real.Gamma (1 - s))⁻¹ * (y ^ (s - 1) * (1 - y) ^ (-s)))
      (Set.Ioo 0 1) := by
    intro y hy
    have hy₀ : 0 < y := hy.1
    have hy₁ : 0 < 1 - y := sub_pos.mpr hy.2
    have hφ_sub : φ y - R = R * (1 - y) / y := by
      dsimp only [φ]
      field_simp [hy₀.ne']
    have hratio : R / (φ y - R) = y / (1 - y) := by
      rw [hφ_sub]
      field_simp [hy₀.ne', hy₁.ne', hR.ne']
    have habs : |-R / y ^ 2| = R / y ^ 2 := by
      rw [abs_div, abs_neg, abs_of_pos hR, abs_of_pos (sq_pos_of_pos hy₀)]
    dsimp only
    rw [smul_eq_mul, habs, abelWeight_apply, hratio, Real.div_rpow hy₀.le hy₁.le,
      div_eq_mul_inv (y ^ s) ((1 - y) ^ s), ← Real.rpow_neg hy₁.le]
    have hy_inv : (R / y ^ 2) / φ y = y ^ (-1 : ℝ) := by
      dsimp only [φ]
      rw [Real.rpow_neg_one]
      field_simp [hy₀.ne', hR.ne']
    have hy_pow : y ^ s * y ^ (-1 : ℝ) = y ^ (s - 1) := by
      rw [← Real.rpow_add hy₀, sub_eq_add_neg]
    calc
      (R / y ^ 2) * ((Real.Gamma s * Real.Gamma (1 - s))⁻¹ * (y ^ s * (1 - y) ^ (-s)) / φ y)
          = (Real.Gamma s * Real.Gamma (1 - s))⁻¹ * ((y ^ s * ((R / y ^ 2) / φ y)) *
              (1 - y) ^ (-s)) := by ring
      _ = (Real.Gamma s * Real.Gamma (1 - s))⁻¹ * (y ^ (s - 1) * (1 - y) ^ (-s)) := by
            rw [hy_inv, hy_pow]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
    integral_beta_sub hs₀ hs₁]
  have hgam : Real.Gamma s * Real.Gamma (1 - s) ≠ 0 :=
    (mul_pos (Real.Gamma_pos_of_pos hs₀) (Real.Gamma_pos_of_pos (sub_pos.mpr hs₁))).ne'
  exact inv_mul_cancel₀ hgam

/-- Lebesgue integrability of `abelWeight s R` on `Set.Ioi R` for `0 < s < 1` and `0 < R`. -/
theorem integrableOn_abelWeight {s R : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hR : 0 < R) :
    IntegrableOn (abelWeight s R) (Set.Ioi R) volume :=
  Integrable.of_integral_ne_zero (by rw [integral_abelWeight_eq_one hs₀ hs₁ hR]; exact one_ne_zero)

private theorem integrableOn_rpow_ratio_Ioi {s R : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hR : 0 < R) :
    IntegrableOn (fun τ : ℝ ↦ (R / (τ - R)) ^ s / (s * τ)) (Set.Ioi R) volume := by
  have hint :
      IntegrableOn (fun τ : ℝ ↦ (Real.Gamma s * Real.Gamma (1 - s) / s) * abelWeight s R τ)
        (Set.Ioi R) volume :=
    (integrableOn_abelWeight hs₀ hs₁ hR).const_mul (Real.Gamma s * Real.Gamma (1 - s) / s)
  refine IntegrableOn.congr_fun hint (fun τ _ ↦ ?_) measurableSet_Ioi
  have hgam : Real.Gamma s * Real.Gamma (1 - s) ≠ 0 :=
    (mul_pos (Real.Gamma_pos_of_pos hs₀) (Real.Gamma_pos_of_pos (sub_pos.mpr hs₁))).ne'
  simp only [abelWeight_apply]
  field_simp [hgam, hs₀.ne']

/-- Boundary-layer integral bound for `abelWeight s R` on `(R, R + h)` for `0 < s < 1`,
`0 < R`, and `0 < h`:
`∫_{Ioo R (R + h)} abelWeight s R ≤ ((Γ s * Γ (1 - s)) * (1 - s))⁻¹ * (h / R) ^ (1 - s)`. -/
theorem integral_abelWeight_Ioo_le {s R h : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hR : 0 < R)
    (hh : 0 < h) :
    ∫ τ in Set.Ioo R (R + h), abelWeight s R τ ≤
      ((Real.Gamma s * Real.Gamma (1 - s)) * (1 - s))⁻¹ * (h / R) ^ (1 - s) := by
  have hgam : 0 < Real.Gamma s * Real.Gamma (1 - s) :=
    mul_pos (Real.Gamma_pos_of_pos hs₀) (Real.Gamma_pos_of_pos (sub_pos.mpr hs₁))
  have h1ms : 0 < 1 - s := sub_pos.mpr hs₁
  let C : ℝ := (Real.Gamma s * Real.Gamma (1 - s))⁻¹ * R ^ (s - 1)
  have hint_w : IntegrableOn (abelWeight s R) (Set.Ioo R (R + h)) volume :=
    (integrableOn_abelWeight hs₀ hs₁ hR).mono_set (fun _ hτ ↦ hτ.1)
  have hint_dom : IntegrableOn (fun τ : ℝ ↦ C * (τ - R) ^ (-s)) (Set.Ioo R (R + h)) volume := by
    have hpre : (fun τ : ℝ ↦ τ - R) ⁻¹' Set.Ioo 0 h = Set.Ioo R (R + h) := by
      ext τ
      simp only [mem_preimage, mem_Ioo]
      constructor <;> intro hτ <;> constructor <;> linarith
    have hpow := hpre ▸ ((measurePreserving_sub_right volume R).integrableOn_comp_preimage
      (Homeomorph.subRight R).measurableEmbedding).mpr
      (integrableOn_rpow_Ioo (by linarith : -1 < -s) hh.le)
    exact hpow.const_mul C
  have hpt : ∀ τ ∈ Set.Ioo R (R + h), abelWeight s R τ ≤ C * (τ - R) ^ (-s) := by
    intro τ hτ
    have hτR : 0 < τ - R := sub_pos.mpr hτ.1
    have hτR_pos : 0 < τ := hR.trans hτ.1
    have hrpow : (R / (τ - R)) ^ s = R ^ s * (τ - R) ^ (-s) := by
      rw [Real.div_rpow hR.le hτR.le, div_eq_mul_inv, ← Real.rpow_neg hτR.le]
    have hRpow : R ^ s / R = R ^ (s - 1) := by
      rw [sub_eq_add_neg, Real.rpow_add hR, Real.rpow_neg_one, div_eq_mul_inv]
    rw [abelWeight_apply, hrpow]
    calc
      (Real.Gamma s * Real.Gamma (1 - s))⁻¹ * (R ^ s * (τ - R) ^ (-s)) / τ
          ≤ (Real.Gamma s * Real.Gamma (1 - s))⁻¹ * (R ^ s * (τ - R) ^ (-s)) / R :=
            div_le_div_of_nonneg_left (by positivity) hR hτ.1.le
      _ = C * (τ - R) ^ (-s) := by
            dsimp only [C]
            rw [← hRpow]
            ring
  calc
    ∫ τ in Set.Ioo R (R + h), abelWeight s R τ
        ≤ ∫ τ in Set.Ioo R (R + h), C * (τ - R) ^ (-s) :=
          setIntegral_mono_on hint_w hint_dom measurableSet_Ioo hpt
    _ = C * (((R + h - R) ^ (-s + 1) - (R - R) ^ (-s + 1)) / (-s + 1)) := by
          rw [integral_const_mul,
            integral_Ioo_sub_rpow_eq (p := -s) (c := R) (a := R) (b := R + h)
              (by linarith) (by linarith)]
    _ = ((Real.Gamma s * Real.Gamma (1 - s)) * (1 - s))⁻¹ * (h / R) ^ (1 - s) := by
          rw [add_sub_cancel_left, sub_self, show (-s + 1 : ℝ) = 1 - s by ring,
            Real.zero_rpow h1ms.ne', sub_zero]
          have hR_pow : R ^ (s - 1) = (R ^ (1 - s))⁻¹ := by
            rw [← Real.rpow_neg hR.le]
            congr 1
            ring
          dsimp only [C]
          rw [hR_pow, Real.div_rpow hh.le hR.le]
          field_simp [hgam.ne', h1ms.ne', (Real.rpow_pos_of_pos hR (1 - s)).ne']

end AbelWeight

/-! ### Integrability, Linearity, and Global Bound for `marchaudTail` -/

section MarchaudTailBounds

private theorem integrableOn_marchaud_integrand {s Mu L : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {g : ℝ → ℝ} (hg_bdd : ∀ δ ≥ 0, |g δ| ≤ Mu)
    (hg_lip : ∀ δ₁ ≥ 0, ∀ δ₂ ≥ 0, |g δ₁ - g δ₂| ≤ L * |δ₁ - δ₂|)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    IntegrableOn (fun η : ℝ ↦ (g δ - g (δ + η)) / η ^ (1 + s)) (Set.Ioi 0) volume ∧
      ∫ η in Set.Ioi (0 : ℝ), |(g δ - g (δ + η)) / η ^ (1 + s)| ≤
        L / (1 - s) + 2 * Mu / s := by
  have hg_cont : ContinuousOn g (Set.Ici 0) := continuousOn_nonneg_of_lip hg_lip
  have hcont : ContinuousOn (fun η : ℝ ↦ (g δ - g (δ + η)) / η ^ (1 + s)) (Set.Ioi 0) :=
    (continuousOn_const.sub (hg_cont.comp (continuousOn_const.add continuousOn_id)
      fun _ (hη : _ ∈ Set.Ioi 0) ↦ add_nonneg hδ hη.le)).div
      (continuousOn_id.rpow_const fun _ (hη : _ ∈ Set.Ioi 0) ↦ Or.inl hη.ne')
      fun _ hη ↦ (Real.rpow_pos_of_pos hη (1 + s)).ne'
  have hmeas : AEStronglyMeasurable (fun η : ℝ ↦ (g δ - g (δ + η)) / η ^ (1 + s))
      (volume.restrict (Set.Ioi 0)) := hcont.aestronglyMeasurable measurableSet_Ioi
  have hbd_oc : ∀ η ∈ Set.Ioc (0 : ℝ) 1, |(g δ - g (δ + η)) / η ^ (1 + s)| ≤ L * η ^ (-s) := by
    intro η hη
    have hlip := hg_lip δ hδ (δ + η) (add_nonneg hδ hη.1.le)
    rw [show δ - (δ + η) = -η by ring, abs_neg, abs_of_pos hη.1] at hlip
    rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hη.1 (1 + s))]
    calc |g δ - g (δ + η)| / η ^ (1 + s) ≤ (L * η) / η ^ (1 + s) :=
          div_le_div_of_nonneg_right hlip (Real.rpow_nonneg hη.1.le _)
      _ = L * η ^ (-s) := by
          rw [Real.rpow_add hη.1, Real.rpow_one, Real.rpow_neg hη.1.le]
          field_simp [hη.1.ne']
  have hbd_oi : ∀ η ∈ Set.Ioi (1 : ℝ),
      |(g δ - g (δ + η)) / η ^ (1 + s)| ≤ 2 * Mu * η ^ (-(1 + s)) := by
    intro η hη
    have hη_pos : 0 < η := zero_lt_one.trans hη
    obtain ⟨h1l, h1u⟩ := abs_le.mp (hg_bdd δ hδ)
    obtain ⟨h2l, h2u⟩ := abs_le.mp (hg_bdd (δ + η) (add_nonneg hδ hη_pos.le))
    rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hη_pos (1 + s))]
    calc |g δ - g (δ + η)| / η ^ (1 + s) ≤ (2 * Mu) / η ^ (1 + s) :=
          div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩)
            (Real.rpow_nonneg hη_pos.le _)
      _ = 2 * Mu * η ^ (-(1 + s)) := by rw [div_eq_mul_inv, ← Real.rpow_neg hη_pos.le]
  have hdom_oc : IntegrableOn (fun η : ℝ ↦ L * η ^ (-s)) (Set.Ioc 0 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -s))).const_mul L
  have hdom_oi : IntegrableOn (fun η : ℝ ↦ 2 * Mu * η ^ (-(1 + s))) (Set.Ioi 1) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + s) < -1) zero_lt_one).const_mul (2 * Mu)
  have hIoc := hdom_oc.mono' (hmeas.mono_set Ioc_subset_Ioi_self)
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun η hη ↦ by
      rw [Real.norm_eq_abs]; exact hbd_oc η hη))
  have hIoi := hdom_oi.mono' (hmeas.mono_set (Ioi_subset_Ioi zero_le_one))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun η hη ↦ by
      rw [Real.norm_eq_abs]; exact hbd_oi η hη))
  have hint : IntegrableOn (fun η : ℝ ↦ (g δ - g (δ + η)) / η ^ (1 + s)) (Set.Ioi 0) volume :=
    (Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)) ▸ IntegrableOn.union hIoc hIoi
  refine ⟨hint, ?_⟩
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hIoc.abs hIoi.abs]
  have h1 : ∫ η in Set.Ioc (0 : ℝ) 1, |(g δ - g (δ + η)) / η ^ (1 + s)| ≤ L / (1 - s) := by
    calc ∫ η in Set.Ioc (0 : ℝ) 1, |(g δ - g (δ + η)) / η ^ (1 + s)|
        ≤ ∫ η in Set.Ioc (0 : ℝ) 1, L * η ^ (-s) :=
          setIntegral_mono_on hIoc.abs hdom_oc measurableSet_Ioc hbd_oc
      _ = L / (1 - s) := by
          rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
            integral_rpow (Or.inl (by linarith : -1 < -s)), Real.one_rpow,
            Real.zero_rpow (by linarith : -s + 1 ≠ 0), sub_zero]; ring
  have h2 : ∫ η in Set.Ioi (1 : ℝ), |(g δ - g (δ + η)) / η ^ (1 + s)| ≤ 2 * Mu / s := by
    calc ∫ η in Set.Ioi (1 : ℝ), |(g δ - g (δ + η)) / η ^ (1 + s)|
        ≤ ∫ η in Set.Ioi (1 : ℝ), 2 * Mu * η ^ (-(1 + s)) :=
          setIntegral_mono_on hIoi.abs hdom_oi measurableSet_Ioi hbd_oi
      _ = 2 * Mu / s := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -(1 + s) < -1)
            zero_lt_one, Real.one_rpow]
          field_simp [hs₀.ne']; ring
  exact add_le_add h1 h2

private theorem abs_marchaudTailReg_le {s Mu L ε δ : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) {g : ℝ → ℝ}
    (hg_bdd : ∀ τ ≥ 0, |g τ| ≤ Mu)
    (hg_lip : ∀ τ₁ ≥ 0, ∀ τ₂ ≥ 0, |g τ₁ - g τ₂| ≤ L * |τ₁ - τ₂|) :
    |marchaudTailReg s g ε δ| ≤ |Real.Gamma (-s)|⁻¹ * (L / (1 - s) + 2 * Mu / s) := by
  obtain ⟨hint, hbd⟩ := integrableOn_marchaud_integrand hs₀ hs₁ hg_bdd hg_lip hδ
  rw [marchaudTailReg, abs_mul, abs_of_nonneg (inv_nonneg.mpr (abs_nonneg _))]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (abs_nonneg _))
  calc |∫ η in Set.Ioi ε, (g δ - g (δ + η)) / η ^ (1 + s)|
      ≤ ∫ η in Set.Ioi ε, |(g δ - g (δ + η)) / η ^ (1 + s)| := abs_integral_le_integral_abs
    _ ≤ ∫ η in Set.Ioi (0 : ℝ), |(g δ - g (δ + η)) / η ^ (1 + s)| :=
        setIntegral_mono_set hint.abs ((ae_restrict_iff' measurableSet_Ioi).mpr
          (Filter.Eventually.of_forall fun _ _ ↦ abs_nonneg _))
          (EventuallySubset.of_subset (Ioi_subset_Ioi hε))
    _ ≤ L / (1 - s) + 2 * Mu / s := hbd

/-- Difference linearity of `marchaudTail` for bounded globally Lipschitz functions on `[0, ∞)`. -/
theorem marchaudTail_sub {s Mu₁ L₁ Mu₂ L₂ δ : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hδ : 0 ≤ δ)
    {g₁ g₂ : ℝ → ℝ}
    (hg₁_bdd : ∀ τ ≥ 0, |g₁ τ| ≤ Mu₁)
    (hg₁_lip : ∀ τ₁ ≥ 0, ∀ τ₂ ≥ 0, |g₁ τ₁ - g₁ τ₂| ≤ L₁ * |τ₁ - τ₂|)
    (hg₂_bdd : ∀ τ ≥ 0, |g₂ τ| ≤ Mu₂)
    (hg₂_lip : ∀ τ₁ ≥ 0, ∀ τ₂ ≥ 0, |g₂ τ₁ - g₂ τ₂| ≤ L₂ * |τ₁ - τ₂|) :
    marchaudTail s (fun τ ↦ g₁ τ - g₂ τ) δ = marchaudTail s g₁ δ - marchaudTail s g₂ δ := by
  obtain ⟨hint₁, _⟩ := integrableOn_marchaud_integrand hs₀ hs₁ hg₁_bdd hg₁_lip hδ
  obtain ⟨hint₂, _⟩ := integrableOn_marchaud_integrand hs₀ hs₁ hg₂_bdd hg₂_lip hδ
  have hcongr : Set.EqOn
      (fun η : ℝ ↦ ((g₁ δ - g₂ δ) - (g₁ (δ + η) - g₂ (δ + η))) / η ^ (1 + s))
      (fun η : ℝ ↦ (g₁ δ - g₁ (δ + η)) / η ^ (1 + s) - (g₂ δ - g₂ (δ + η)) / η ^ (1 + s))
      (Set.Ioi 0) := by
    intro η _
    ring
  rw [marchaudTail_apply, marchaudTail_apply, marchaudTail_apply,
    setIntegral_congr_fun measurableSet_Ioi hcongr, integral_sub hint₁ hint₂]
  ring

/-- Global uniform bound on `marchaudTail s g δ` (`δ ≥ 0`) for bounded Lipschitz functions on
`[0, ∞)`. -/
theorem abs_marchaudTail_le {s Mu L δ : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hδ : 0 ≤ δ)
    {g : ℝ → ℝ}
    (hg_bdd : ∀ τ ≥ 0, |g τ| ≤ Mu)
    (hg_lip : ∀ τ₁ ≥ 0, ∀ τ₂ ≥ 0, |g τ₁ - g τ₂| ≤ L * |τ₁ - τ₂|) :
    |marchaudTail s g δ| ≤ |Real.Gamma (-s)|⁻¹ * (L / (1 - s) + 2 * Mu / s) :=
  abs_marchaudTailReg_le hs₀ hs₁ le_rfl hδ hg_bdd hg_lip

end MarchaudTailBounds

/-! ### Main Theorem: Exact One-Dimensional Marchaud--Abel Representation Identity -/

section Representation

private theorem tendsto_integral_marchaudTailReg {s R Mu L : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hR : 0 < R) {g : ℝ → ℝ}
    (hg_bdd : ∀ δ ≥ 0, |g δ| ≤ Mu)
    (hg_lip : ∀ δ₁ ≥ 0, ∀ δ₂ ≥ 0, |g δ₁ - g δ₂| ≤ L * |δ₁ - δ₂|) :
    Filter.Tendsto
      (fun ε : ℝ ↦ ∫ δ in Set.Ioo 0 R, δ ^ (s - 1) * marchaudTailReg s g ε δ)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ δ in Set.Ioo 0 R, δ ^ (s - 1) * marchaudTail s g δ)) := by
  set M_G : ℝ := |Real.Gamma (-s)|⁻¹ * (L / (1 - s) + 2 * Mu / s)
  have hdom : IntegrableOn (fun δ : ℝ ↦ M_G * δ ^ (s - 1)) (Set.Ioo 0 R) volume :=
    (integrableOn_rpow_Ioo (by linarith : -1 < s - 1) hR.le).const_mul M_G
  have hg_cont : ContinuousOn g (Set.Ici 0) := continuousOn_nonneg_of_lip hg_lip
  have hmeas_ε : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      AEStronglyMeasurable (fun δ : ℝ ↦ δ ^ (s - 1) * marchaudTailReg s g ε δ)
        (volume.restrict (Set.Ioo 0 R)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_pos : 0 < ε := mem_Ioi.mp hε
    have hcont_joint : ContinuousOn
        (fun p : ℝ × ℝ ↦ (g p.1 - g (p.1 + p.2)) / p.2 ^ (1 + s))
        (Set.Ioo 0 R ×ˢ Set.Ioi ε) :=
      ((hg_cont.comp continuousOn_fst fun _ (hp : _ ∈ Set.Ioo 0 R ×ˢ Set.Ioi ε) ↦
          hp.1.1.le).sub
        (hg_cont.comp (continuousOn_fst.add continuousOn_snd)
          fun _ (hp : _ ∈ Set.Ioo 0 R ×ˢ Set.Ioi ε) ↦
            add_nonneg hp.1.1.le (hε_pos.trans hp.2).le)).div
        ((continuous_snd.continuousOn).rpow_const
          fun _ (hp : _ ∈ Set.Ioo 0 R ×ˢ Set.Ioi ε) ↦ Or.inl (hε_pos.trans hp.2).ne')
        fun _ hp ↦ (Real.rpow_pos_of_pos (hε_pos.trans hp.2) (1 + s)).ne'
    have hmeas_joint : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ (g p.1 - g (p.1 + p.2)) / p.2 ^ (1 + s))
        ((volume.restrict (Set.Ioo 0 R)).prod (volume.restrict (Set.Ioi ε))) := by
      rw [Measure.prod_restrict]
      exact hcont_joint.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioi)
    exact ((continuousOn_id.rpow_const fun _ (hδ : _ ∈ Set.Ioo 0 R) ↦
        Or.inl hδ.1.ne').aestronglyMeasurable
      measurableSet_Ioo).mul (hmeas_joint.integral_prod_right'.const_mul _)
  refine tendsto_integral_filter_of_dominated_convergence (fun δ ↦ M_G * δ ^ (s - 1))
    hmeas_ε ?_ hdom ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with δ hδ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hδ.1 (s - 1)), mul_comm M_G]
    exact mul_le_mul_of_nonneg_left
      (abs_marchaudTailReg_le hs₀ hs₁ (mem_Ioi.mp hε).le hδ.1.le hg_bdd hg_lip)
      (Real.rpow_nonneg hδ.1.le _)
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with δ hδ
    refine Filter.Tendsto.const_mul _ ?_
    obtain ⟨hint_δ, _⟩ := integrableOn_marchaud_integrand hs₀ hs₁ hg_bdd hg_lip hδ.1.le
    have hpt_lim : Filter.Tendsto
        (fun ε : ℝ ↦ ∫ η in Set.Ioi (0 : ℝ),
          (Set.Ioi ε).indicator (fun η ↦ (g δ - g (δ + η)) / η ^ (1 + s)) η)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∫ η in Set.Ioi (0 : ℝ), (g δ - g (δ + η)) / η ^ (1 + s))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun η ↦ |(g δ - g (δ + η)) / η ^ (1 + s)|)
        (Filter.Eventually.of_forall fun _ ↦
          hint_δ.aestronglyMeasurable.indicator measurableSet_Ioi)
        (Filter.Eventually.of_forall fun _ ↦
          Filter.Eventually.of_forall fun η ↦ norm_indicator_le_norm_self _ η)
        hint_δ.norm ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with η hη
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hη] with ε hε
      exact (Set.indicator_of_mem (show η ∈ Set.Ioi ε from hε.2)
        (fun η ↦ (g δ - g (δ + η)) / η ^ (1 + s))).symm
    refine (hpt_lim.const_mul |Real.Gamma (-s)|⁻¹).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi (mem_Ioi.mp hε).le)]
    rfl

private theorem integral_Ioo_rpow_sub_rpow {s τ b : ℝ} (hs₀ : 0 < s) (hb₀ : 0 < b) (hbτ : b < τ) :
    ∫ δ in Set.Ioo 0 b, δ ^ (s - 1) * (τ - δ) ^ (-(1 + s)) =
      (b / (τ - b)) ^ s / (s * τ) := by
  have hτ : 0 < τ := hb₀.trans hbτ
  let F : ℝ → ℝ := fun δ ↦ (δ / (τ - δ)) ^ s / (s * τ)
  have hcont : ContinuousOn F (Set.Icc 0 b) :=
    ((continuousOn_id.div (continuousOn_const.sub continuousOn_id)
      fun (δ : ℝ) (hδ : δ ∈ Set.Icc 0 b) ↦
        show τ - δ ≠ 0 from sub_ne_zero.mpr (by linarith [hδ.2, hbτ])).rpow_const
        fun _ _ ↦ Or.inr hs₀.le).div_const (s * τ)
  have hderiv : ∀ δ ∈ Set.Ioo 0 b,
      HasDerivAt F (δ ^ (s - 1) * (τ - δ) ^ (-(1 + s))) δ := fun δ hδ ↦ by
    have hτδ : 0 < τ - δ := by linarith [hδ.2]
    have hq : HasDerivAt (fun x : ℝ ↦ x / (τ - x)) (τ / (τ - δ) ^ 2) δ :=
      ((hasDerivAt_id δ).div ((hasDerivAt_const δ τ).sub (hasDerivAt_id δ))
        hτδ.ne').congr_deriv (by simp only [Pi.sub_apply, id_eq]; field_simp [hτδ.ne']; ring)
    refine ((hq.rpow_const (Or.inl (div_pos hδ.1 hτδ).ne')).div_const (s * τ)).congr_deriv ?_
    rw [Real.div_rpow hδ.1.le hτδ.le]
    have h1 : (τ - δ) ^ (-(1 + s)) = ((τ - δ) ^ (s - 1) * (τ - δ) ^ 2)⁻¹ := by
      rw [Real.rpow_neg hτδ.le]
      congr 1
      calc (τ - δ) ^ (1 + s) = (τ - δ) ^ ((s - 1) + (2 : ℝ)) := by congr 1; ring
        _ = (τ - δ) ^ (s - 1) * (τ - δ) ^ 2 := by rw [Real.rpow_add hτδ, Real.rpow_two]
    rw [h1]
    field_simp [hs₀.ne', hτ.ne', (Real.rpow_pos_of_pos hτδ (s - 1)).ne',
      (sq_pos_of_pos hτδ).ne']
  have hint :
      IntervalIntegrable (fun δ : ℝ ↦ δ ^ (s - 1) * (τ - δ) ^ (-(1 + s))) volume 0 b := by
    have hbase := (integrableOn_rpow_Ioo (by linarith : -1 < s - 1) hb₀.le).const_mul
      ((τ - b) ^ (-(1 + s)))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb₀.le, IntegrableOn,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    have hmeas : AEStronglyMeasurable (fun δ : ℝ ↦ δ ^ (s - 1) * (τ - δ) ^ (-(1 + s)))
        (volume.restrict (Set.Ioo 0 b)) :=
      ((continuousOn_id.rpow_const fun (δ : ℝ) (hδ : δ ∈ Set.Ioo 0 b) ↦ Or.inl hδ.1.ne').mul
        ((continuousOn_const.sub continuousOn_id).rpow_const
          fun (δ : ℝ) (hδ : δ ∈ Set.Ioo 0 b) ↦
            Or.inl (show τ - δ ≠ 0 from sub_ne_zero.mpr (by linarith [hδ.2, hbτ]))
        )).aestronglyMeasurable measurableSet_Ioo
    refine hbase.mono' hmeas ((ae_restrict_iff' measurableSet_Ioo).mpr
      (Filter.Eventually.of_forall fun δ hδ ↦ ?_))
    have hτδ : 0 < τ - δ := by linarith [hδ.2]
    have hτb : 0 < τ - b := sub_pos.mpr hbτ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hδ.1 _),
      abs_of_pos (Real.rpow_pos_of_pos hτδ _), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hδ.1.le _)
    rw [Real.rpow_neg hτδ.le, Real.rpow_neg hτb.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hτb _)
      (Real.rpow_le_rpow hτb.le (by linarith [hδ.2]) (by linarith))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb₀.le hcont hderiv hint
  rw [intervalIntegral.integral_of_le hb₀.le, integral_Ioc_eq_integral_Ioo] at hftc
  have hF0 : F 0 = 0 := by simp [F, Real.zero_rpow hs₀.ne']
  rw [hftc, hF0, sub_zero]

private theorem integral_Ioo_delta_marchaud_eq {s R Mu L ε : ℝ} (hs₀ : 0 < s) (_hs₁ : s < 1)
    (hR : 0 < R) (hε₀ : 0 < ε) (_hεR : ε < R) {g : ℝ → ℝ}
    (hg_bdd : ∀ δ ≥ 0, |g δ| ≤ Mu)
    (hg_lip : ∀ δ₁ ≥ 0, ∀ δ₂ ≥ 0, |g δ₁ - g δ₂| ≤ L * |δ₁ - δ₂|) :
    (∫ δ in Set.Ioo 0 R, δ ^ (s - 1) * ∫ η in Set.Ioi ε, (g δ - g (δ + η)) / η ^ (1 + s)) =
      (ε ^ (-s) / s) * (∫ τ in Set.Ioo 0 R, τ ^ (s - 1) * (g τ - g 0)) -
        ∫ τ in Set.Ioi ε,
          (g τ - g 0) * ((min R (τ - ε) / (τ - min R (τ - ε))) ^ s / (s * τ)) := by
  let h : ℝ → ℝ := fun τ ↦ g τ - g 0
  have hh_bdd : ∀ τ ≥ 0, |h τ| ≤ 2 * Mu := fun τ hτ ↦ by
    obtain ⟨h1l, h1u⟩ := abs_le.mp (hg_bdd τ hτ)
    obtain ⟨h2l, h2u⟩ := abs_le.mp (hg_bdd 0 le_rfl)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hh_cont : ContinuousOn h (Set.Ici 0) :=
    (continuousOn_nonneg_of_lip hg_lip).sub continuousOn_const
  have hint_rpow_Ioi : ∫ η in Set.Ioi ε, η ^ (-(1 + s)) = ε ^ (-s) / s := by
    rw [integral_Ioi_rpow_of_lt (by linarith : -(1 + s) < -1) hε₀,
      show -(1 + s) + 1 = -s by ring]
    field_simp [hs₀.ne']
  have hinner : ∀ δ ∈ Set.Ioo 0 R,
      (∫ η in Set.Ioi ε, (g δ - g (δ + η)) / η ^ (1 + s)) =
        h δ * (ε ^ (-s) / s) - ∫ τ in Set.Ioi (δ + ε), h τ * (τ - δ) ^ (-(1 + s)) := by
    intro δ hδ
    have hi1 : IntegrableOn (fun η : ℝ ↦ h δ * η ^ (-(1 + s))) (Set.Ioi ε) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + s) < -1) hε₀).const_mul (h δ)
    have hi2 : IntegrableOn (fun η : ℝ ↦ h (δ + η) * η ^ (-(1 + s))) (Set.Ioi ε) volume := by
      have hmeas : AEStronglyMeasurable (fun η : ℝ ↦ h (δ + η) * η ^ (-(1 + s)))
          (volume.restrict (Set.Ioi ε)) :=
        ((hh_cont.comp (continuousOn_const.add continuousOn_id) fun _ hη ↦
          add_nonneg hδ.1.le (hε₀.trans hη).le).mul
          (continuousOn_id.rpow_const fun _ hη ↦ Or.inl (hε₀.trans hη).ne')).aestronglyMeasurable
          measurableSet_Ioi
      refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + s) < -1) hε₀).const_mul
        (2 * Mu)).mono' hmeas ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Filter.Eventually.of_forall fun η hη ↦ ?_))
      have hη_pos : 0 < η := hε₀.trans hη
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hη_pos _)]
      exact mul_le_mul_of_nonneg_right (hh_bdd (δ + η) (add_nonneg hδ.1.le hη_pos.le))
        (Real.rpow_nonneg hη_pos.le _)
    have hcongr_ε : Set.EqOn (fun η : ℝ ↦ (g δ - g (δ + η)) / η ^ (1 + s))
        (fun η : ℝ ↦ h δ * η ^ (-(1 + s)) - h (δ + η) * η ^ (-(1 + s))) (Set.Ioi ε) := by
      intro η hη
      dsimp only
      rw [div_eq_mul_inv (g δ - g (δ + η)) _, ← Real.rpow_neg (hε₀.trans hη).le]
      dsimp only [h]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr_ε, integral_sub hi1 hi2,
      integral_const_mul, hint_rpow_Ioi]
    congr 1
    have hpre : (Homeomorph.addLeft δ) ⁻¹' Set.Ioi (δ + ε) = Set.Ioi ε := by ext η; simp
    have hmp : MeasurePreserving (Homeomorph.addLeft δ) (volume.restrict (Set.Ioi ε))
        (volume.restrict (Set.Ioi (δ + ε))) :=
      hpre ▸ (measurePreserving_add_left volume δ).restrict_preimage measurableSet_Ioi
    rw [← hmp.integral_comp (Homeomorph.addLeft δ).measurableEmbedding
      (fun τ : ℝ ↦ h τ * (τ - δ) ^ (-(1 + s)))]
    exact setIntegral_congr_fun measurableSet_Ioi fun η _ ↦ by
      rw [Homeomorph.coe_addLeft, add_sub_cancel_left]
  have hint_δ := integrableOn_rpow_Ioo (by linarith : -1 < s - 1) hR.le
  have hterm1_int : IntegrableOn (fun δ : ℝ ↦ δ ^ (s - 1) * (h δ * (ε ^ (-s) / s)))
      (Set.Ioo 0 R) volume := by
    have hmeas : AEStronglyMeasurable (fun δ : ℝ ↦ δ ^ (s - 1) * (h δ * (ε ^ (-s) / s)))
        (volume.restrict (Set.Ioo 0 R)) :=
      ((continuousOn_id.rpow_const fun (δ : ℝ) (hδ : δ ∈ Set.Ioo 0 R) ↦
          Or.inl hδ.1.ne').mul
        ((hh_cont.mono fun (δ : ℝ) (hδ : δ ∈ Set.Ioo 0 R) ↦ hδ.1.le).mul
          continuousOn_const)).aestronglyMeasurable measurableSet_Ioo
    refine (hint_δ.const_mul (2 * Mu * (ε ^ (-s) / s))).mono' hmeas
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun δ hδ ↦ ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hδ.1 _), abs_mul,
      abs_of_pos (div_pos (Real.rpow_pos_of_pos hε₀ _) hs₀)]
    calc δ ^ (s - 1) * (|h δ| * (ε ^ (-s) / s))
        ≤ δ ^ (s - 1) * (2 * Mu * (ε ^ (-s) / s)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hh_bdd δ hδ.1.le) (by positivity))
          (Real.rpow_nonneg hδ.1.le _)
      _ = 2 * Mu * (ε ^ (-s) / s) * δ ^ (s - 1) := by ring
  let S_ε : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 + ε < p.2}
  have hmS : MeasurableSet S_ε := (isOpen_lt (continuous_fst.add continuous_const)
    continuous_snd).measurableSet
  let K : ℝ × ℝ → ℝ := S_ε.indicator fun p ↦ p.1 ^ (s - 1) * (p.2 - p.1) ^ (-(1 + s)) * h p.2
  have hK_int : Integrable K ((volume.restrict (Set.Ioo 0 R)).prod volume) := by
    have hmeas_K : AEStronglyMeasurable K ((volume.restrict (Set.Ioo 0 R)).prod volume) := by
      have hcont_on : ContinuousOn (fun p : ℝ × ℝ ↦
          p.1 ^ (s - 1) * (p.2 - p.1) ^ (-(1 + s)) * h p.2)
          ((Set.Ioo 0 R ×ˢ Set.univ) ∩ S_ε) :=
        ((continuousOn_fst.rpow_const fun (p : ℝ × ℝ)
            (hp : p ∈ (Set.Ioo 0 R ×ˢ Set.univ) ∩ S_ε) ↦ Or.inl hp.1.1.1.ne').mul
          ((continuousOn_snd.sub continuousOn_fst).rpow_const fun (p : ℝ × ℝ)
            (hp : p ∈ (Set.Ioo 0 R ×ˢ Set.univ) ∩ S_ε) ↦
            Or.inl (sub_ne_zero.mpr (by have hlt : p.1 + ε < p.2 := hp.2; linarith)))).mul
          (hh_cont.comp continuousOn_snd fun (p : ℝ × ℝ)
            (hp : p ∈ (Set.Ioo 0 R ×ˢ Set.univ) ∩ S_ε) ↦ by
            have hlt : p.1 + ε < p.2 := hp.2
            exact mem_Ici.mpr (by linarith [hp.1.1.1, hε₀, hlt]))
      have hmeas_rest : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ p.1 ^ (s - 1) * (p.2 - p.1) ^ (-(1 + s)) * h p.2)
          (((volume.restrict (Set.Ioo 0 R)).prod volume).restrict S_ε) := by
        rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict,
          Measure.restrict_restrict hmS, inter_comm]
        exact hcont_on.aestronglyMeasurable
          ((measurableSet_Ioo.prod MeasurableSet.univ).inter hmS)
      exact (aestronglyMeasurable_indicator_iff hmS).mpr hmeas_rest
    have hK_slice_eq : ∀ δ : ℝ, (fun τ : ℝ ↦ K (δ, τ)) = (Set.Ioi (δ + ε)).indicator
        (fun τ : ℝ ↦ δ ^ (s - 1) * (τ - δ) ^ (-(1 + s)) * h τ) := fun δ ↦ by
      ext τ; by_cases hτ : δ + ε < τ <;> simp [K, S_ε, hτ]
    have hint_sl : ∀ δ ∈ Set.Ioo 0 R, IntegrableOn
        (fun τ : ℝ ↦ δ ^ (s - 1) * (τ - δ) ^ (-(1 + s)) * h τ)
        (Set.Ioi (δ + ε)) volume := fun δ hδ ↦ by
      have hsub := (integralOn_Ioi_sub_rpow (p := -(1 + s)) (δ := δ)
        (by linarith : -(1 + s) < -1) hε₀).1.const_mul (δ ^ (s - 1) * (2 * Mu))
      have hmeas_sl : AEStronglyMeasurable
          (fun τ : ℝ ↦ δ ^ (s - 1) * (τ - δ) ^ (-(1 + s)) * h τ)
          (volume.restrict (Set.Ioi (δ + ε))) :=
        ((continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).rpow_const
          fun (τ : ℝ) (hτ : τ ∈ Set.Ioi (δ + ε)) ↦
            Or.inl (sub_ne_zero.mpr (by
              have hlt : δ + ε < τ := mem_Ioi.mp hτ
              change τ ≠ δ; linarith [hε₀])))).mul
          (hh_cont.comp continuousOn_id fun (τ : ℝ) (hτ : τ ∈ Set.Ioi (δ + ε)) ↦
            mem_Ici.mpr (by
              have hlt : δ + ε < τ := mem_Ioi.mp hτ
              change 0 ≤ τ; linarith [hδ.1, hε₀]))).aestronglyMeasurable
          measurableSet_Ioi
      refine hsub.mono' hmeas_sl ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Filter.Eventually.of_forall fun τ hτ ↦ ?_))
      have hτδ : 0 < τ - δ := by linarith [mem_Ioi.mp hτ]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hδ.1 _),
        abs_of_pos (Real.rpow_pos_of_pos hτδ _)]
      have hbd : |h τ| ≤ 2 * Mu := hh_bdd τ (by linarith [hδ.1, hε₀, mem_Ioi.mp hτ])
      exact (mul_le_mul_of_nonneg_left hbd
        (mul_nonneg (Real.rpow_nonneg hδ.1.le _) (Real.rpow_nonneg hτδ.le _))).trans_eq
        (by ring)
    rw [integrable_prod_iff hmeas_K]
    refine ⟨(ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun δ hδ ↦
        (hK_slice_eq δ).symm ▸ (integrable_indicator_iff measurableSet_Ioi).mpr (hint_sl δ hδ)),
      (hint_δ.const_mul (2 * Mu * (ε ^ (-s) / s))).mono' hmeas_K.norm.integral_prod_right'
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun δ hδ ↦ ?_))⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hnorm_eq : (fun τ : ℝ ↦ ‖K (δ, τ)‖) = (Set.Ioi (δ + ε)).indicator
        (fun τ : ℝ ↦ |δ ^ (s - 1) * (τ - δ) ^ (-(1 + s)) * h τ|) := by
      ext τ; by_cases hτ : δ + ε < τ <;> simp [K, S_ε, hτ, Real.norm_eq_abs]
    have hsub := integralOn_Ioi_sub_rpow (p := -(1 + s)) (δ := δ)
      (by linarith : -(1 + s) < -1) hε₀
    rw [hnorm_eq, integral_indicator measurableSet_Ioi]
    calc ∫ τ in Set.Ioi (δ + ε), |δ ^ (s - 1) * (τ - δ) ^ (-(1 + s)) * h τ|
        ≤ ∫ τ in Set.Ioi (δ + ε), (δ ^ (s - 1) * (2 * Mu)) * (τ - δ) ^ (-(1 + s)) := by
          refine setIntegral_mono_on (hint_sl δ hδ).abs (hsub.1.const_mul _)
            measurableSet_Ioi fun τ hτ ↦ ?_
          have hτδ : 0 < τ - δ := by linarith [mem_Ioi.mp hτ]
          rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hδ.1 _),
            abs_of_pos (Real.rpow_pos_of_pos hτδ _)]
          have hbd : |h τ| ≤ 2 * Mu := hh_bdd τ (by linarith [hδ.1, hε₀, mem_Ioi.mp hτ])
          exact (mul_le_mul_of_nonneg_left hbd
            (mul_nonneg (Real.rpow_nonneg hδ.1.le _) (Real.rpow_nonneg hτδ.le _))).trans_eq
            (by ring)
      _ = 2 * Mu * (ε ^ (-s) / s) * δ ^ (s - 1) := by
          rw [integral_const_mul, hsub.2, show -(1 + s) + 1 = -s by ring,
            show -(-s) = s by ring]
          ring
  have hK_left : ∀ δ : ℝ, (∫ τ : ℝ, K (δ, τ)) =
      δ ^ (s - 1) * ∫ τ in Set.Ioi (δ + ε), h τ * (τ - δ) ^ (-(1 + s)) := fun δ ↦ by
    have hslice : (fun τ : ℝ ↦ K (δ, τ)) = (Set.Ioi (δ + ε)).indicator
        (fun τ : ℝ ↦ δ ^ (s - 1) * (τ - δ) ^ (-(1 + s)) * h τ) := by
      ext τ; by_cases hτ : δ + ε < τ <;> simp [K, S_ε, hτ]
    rw [hslice, integral_indicator measurableSet_Ioi]
    simp_rw [mul_assoc, integral_const_mul]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ mul_comm _ _
  have hterm2_int : IntegrableOn
      (fun δ : ℝ ↦ δ ^ (s - 1) * ∫ τ in Set.Ioi (δ + ε), h τ * (τ - δ) ^ (-(1 + s)))
      (Set.Ioo 0 R) volume :=
    IntegrableOn.congr_fun hK_int.integral_prod_left (fun δ _ ↦ hK_left δ) measurableSet_Ioo
  rw [setIntegral_congr_fun measurableSet_Ioo (fun δ hδ ↦ by rw [hinner δ hδ, mul_sub]),
    integral_sub hterm1_int hterm2_int]
  congr 1
  · rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun δ _ ↦ by dsimp only [h]; ring
  · have hlhs : (∫ δ in Set.Ioo 0 R, δ ^ (s - 1) *
        ∫ τ in Set.Ioi (δ + ε), h τ * (τ - δ) ^ (-(1 + s))) =
        ∫ δ in Set.Ioo 0 R, ∫ τ : ℝ, K (δ, τ) :=
      setIntegral_congr_fun measurableSet_Ioo fun δ _ ↦ (hK_left δ).symm
    rw [hlhs, ← integral_prod _ hK_int, integral_prod_symm _ hK_int,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero]
    · refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
      set b : ℝ := min R (τ - ε)
      have hb₀ : 0 < b := lt_min hR (sub_pos.mpr (mem_Ioi.mp hτ))
      have hbR : b ≤ R := min_le_left _ _
      have hbτ : b < τ := (min_le_right R (τ - ε)).trans_lt (by linarith)
      have hrew : (Set.Ioo 0 R).indicator (fun δ : ℝ ↦ K (δ, τ)) =
          (Set.Ioo 0 b).indicator
            (fun δ : ℝ ↦ h τ * (δ ^ (s - 1) * (τ - δ) ^ (-(1 + s)))) := by
        ext δ
        by_cases hδ : δ ∈ Set.Ioo 0 b
        · have hδR : δ ∈ Set.Ioo 0 R := ⟨hδ.1, hδ.2.trans_le hbR⟩
          have h2 : δ + ε < τ := by linarith [hδ.2.trans_le (min_le_right R (τ - ε))]
          rw [Set.indicator_of_mem hδ, Set.indicator_of_mem hδR]
          dsimp only [K, S_ε]
          rw [Set.indicator_of_mem (show δ + ε < τ from h2)]
          ring
        · rw [Set.indicator_of_notMem hδ]
          by_cases hδR : δ ∈ Set.Ioo 0 R
          · have hnot : ¬ δ + ε < τ := fun hlt ↦ hδ ⟨hδR.1, lt_min hδR.2 (by linarith)⟩
            simp [K, S_ε, hδR, hnot]
          · simp [hδR]
      rw [← integral_indicator measurableSet_Ioo, hrew, integral_indicator measurableSet_Ioo,
        integral_const_mul, integral_Ioo_rpow_sub_rpow hs₀ hb₀ hbτ]
    · intro τ hτ
      have hτ_le : τ ≤ ε := by simpa [Set.mem_Ioi] using hτ
      exact setIntegral_eq_zero_of_forall_eq_zero fun δ hδ ↦ by
        simp [K, S_ε, show ¬ δ + ε < τ by linarith [hδ.1]]

private theorem tendsto_marchaud_reg_rhs {s R Mu L : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hR : 0 < R) {g : ℝ → ℝ}
    (hg_bdd : ∀ δ ≥ 0, |g δ| ≤ Mu)
    (hg_lip : ∀ δ₁ ≥ 0, ∀ δ₂ ≥ 0, |g δ₁ - g δ₂| ≤ L * |δ₁ - δ₂|) :
    Filter.Tendsto
      (fun ε : ℝ ↦
        (ε ^ (-s) / s) * (∫ τ in Set.Ioo 0 R, τ ^ (s - 1) * (g τ - g 0)) -
          ∫ τ in Set.Ioi ε,
            (g τ - g 0) * ((min R (τ - ε) / (τ - min R (τ - ε))) ^ s / (s * τ)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (- ∫ τ in Set.Ioi R, (g τ - g 0) * ((R / (τ - R)) ^ s / (s * τ)))) := by
  let h : ℝ → ℝ := fun τ ↦ g τ - g 0
  have hh_bdd : ∀ τ ≥ 0, |h τ| ≤ 2 * Mu := fun τ hτ ↦ by
    obtain ⟨h1l, h1u⟩ := abs_le.mp (hg_bdd τ hτ)
    obtain ⟨h2l, h2u⟩ := abs_le.mp (hg_bdd 0 le_rfl)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hh_lip : ∀ τ ≥ 0, |h τ| ≤ L * τ := fun τ hτ ↦ by
    simpa [h, abs_of_nonneg hτ] using hg_lip τ hτ 0 le_rfl
  have hL : 0 ≤ L := by linarith [abs_nonneg (h 1), hh_lip 1 zero_le_one]
  have hMu : 0 ≤ Mu := (abs_nonneg (g 0)).trans (hg_bdd 0 le_rfl)
  have hh_cont : ContinuousOn h (Set.Ici 0) :=
    (continuousOn_nonneg_of_lip hg_lip).sub continuousOn_const
  let F : ℝ → ℝ := fun τ ↦ h τ * ((R / (τ - R)) ^ s / (s * τ))
  have hint_F : IntegrableOn F (Set.Ioi R) volume := by
    have hmeas : AEStronglyMeasurable F (volume.restrict (Set.Ioi R)) :=
      ((hh_cont.mono fun _ hτ ↦ (hR.trans hτ).le).mul
        (((continuousOn_const.div (continuousOn_id.sub continuousOn_const)
          fun _ hτ ↦ (sub_pos.mpr hτ).ne').rpow_const fun _ hτ ↦
            Or.inl (div_pos hR (sub_pos.mpr hτ)).ne').div
          (continuousOn_const.mul continuousOn_id)
          fun _ hτ ↦ (mul_pos hs₀ (hR.trans hτ)).ne')).aestronglyMeasurable measurableSet_Ioi
    refine ((integrableOn_rpow_ratio_Ioi hs₀ hs₁ hR).const_mul (2 * Mu)).mono' hmeas
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun τ hτ ↦ ?_))
    have hdiv_pos : 0 < (R / (τ - R)) ^ s / (s * τ) :=
      div_pos (Real.rpow_pos_of_pos (div_pos hR (sub_pos.mpr hτ)) s)
        (mul_pos hs₀ (hR.trans hτ))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hdiv_pos]
    exact mul_le_mul_of_nonneg_right (hh_bdd τ (hR.trans hτ).le) hdiv_pos.le
  have hlim_far : Filter.Tendsto
      (fun ε : ℝ ↦ ∫ τ in Set.Ioi R, (Set.Ioi (R + ε)).indicator F τ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ τ in Set.Ioi R, F τ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun τ ↦ |F τ|)
      (Filter.Eventually.of_forall fun _ ↦ hint_F.aestronglyMeasurable.indicator measurableSet_Ioi)
      (Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun τ ↦
        norm_indicator_le_norm_self _ τ) hint_F.norm ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with τ hτ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hτ)] with ε hε
    exact (Set.indicator_of_mem (show R + ε < τ by linarith [hε.2]) _).symm
  have hsplit_eq : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      |((ε ^ (-s) / s) * (∫ τ in Set.Ioo 0 R, τ ^ (s - 1) * h τ) -
          ∫ τ in Set.Ioi ε, h τ * ((min R (τ - ε) / (τ - min R (τ - ε))) ^ s / (s * τ))) +
        ∫ τ in Set.Ioi R, (Set.Ioi (R + ε)).indicator F τ| ≤
      (L / (s * (s + 1))) * ε + (L * R ^ s / s) * ε ^ (1 - s) +
        (2 * Mu * R ^ (s - 1) / s) * ε ^ (1 - s) := by
    filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
    have hε₀ : 0 < ε := hε.1
    have hεR : ε < R := hε.2
    let f₁ : ℝ → ℝ := fun τ ↦ (ε ^ (-s) / s) * (τ ^ (s - 1) * h τ)
    let f₂ : ℝ → ℝ := fun τ ↦
      h τ * ((min R (τ - ε) / (τ - min R (τ - ε))) ^ s / (s * τ))
    have hf₁_Ioo : IntegrableOn f₁ (Set.Ioo 0 R) volume := by
      have hmeas : AEStronglyMeasurable f₁ (volume.restrict (Set.Ioo 0 R)) :=
        (continuousOn_const.mul ((continuousOn_id.rpow_const
          fun _ (hτ : _ ∈ Set.Ioo 0 R) ↦ Or.inl hτ.1.ne').mul
            (hh_cont.mono fun _ (hτ : _ ∈ Set.Ioo 0 R) ↦ hτ.1.le))).aestronglyMeasurable
          measurableSet_Ioo
      refine ((integrableOn_rpow_Ioo (by linarith : -1 < s - 1) hR.le).const_mul
        ((ε ^ (-s) / s) * (2 * Mu))).mono' hmeas
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun τ hτ ↦ ?_))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos (Real.rpow_pos_of_pos hε₀ _) hs₀),
        abs_mul, abs_of_pos (Real.rpow_pos_of_pos hτ.1 _)]
      calc (ε ^ (-s) / s) * (τ ^ (s - 1) * |h τ|)
          ≤ (ε ^ (-s) / s) * (τ ^ (s - 1) * (2 * Mu)) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hh_bdd τ hτ.1.le) (Real.rpow_nonneg hτ.1.le _))
            (by positivity)
        _ = (ε ^ (-s) / s) * (2 * Mu) * τ ^ (s - 1) := by ring
    have hf₂_a : IntegrableOn f₂ (Set.Ioo ε (R + ε)) volume := by
      have hmeas : AEStronglyMeasurable f₂ (volume.restrict (Set.Ioo ε (R + ε))) := by
        have hmin : ContinuousOn (fun τ : ℝ ↦ min R (τ - ε)) (Set.Ioo ε (R + ε)) :=
          (continuous_const.min (continuous_id.sub continuous_const)).continuousOn
        refine ((hh_cont.mono fun (τ : ℝ) (hτ : τ ∈ Set.Ioo ε (R + ε)) ↦
          (hε₀.trans hτ.1).le).mul
          (((hmin.div (continuousOn_id.sub hmin) fun (τ : ℝ) (hτ : τ ∈ Set.Ioo ε (R + ε)) ↦
            show τ - min R (τ - ε) ≠ 0 from
              (sub_pos.mpr ((min_le_right R _).trans_lt (by linarith [hε₀]))).ne'
          ).rpow_const fun _ _ ↦ Or.inr hs₀.le).div
            (continuousOn_const.mul continuousOn_id)
            fun (τ : ℝ) (hτ : τ ∈ Set.Ioo ε (R + ε)) ↦
              (mul_pos hs₀ (hε₀.trans hτ.1)).ne')).aestronglyMeasurable measurableSet_Ioo
      refine (integrableOn_const (C := 2 * Mu * ((R / ε) ^ s / (s * ε))) (by simp)).mono' hmeas
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun τ hτ ↦ ?_))
      have hτ₀ : 0 < τ := hε₀.trans hτ.1
      have hfrac_nn : 0 ≤ ((τ - ε) / ε) ^ s / (s * τ) :=
        div_nonneg (Real.rpow_nonneg (div_nonneg (sub_pos.mpr hτ.1).le hε₀.le) _)
          (mul_pos hs₀ hτ₀).le
      dsimp only [f₂]
      rw [Real.norm_eq_abs, min_eq_right (by linarith [hτ.2]), sub_sub_cancel, abs_mul,
        abs_of_nonneg hfrac_nn]
      have hratio_le : ((τ - ε) / ε) ^ s / (s * τ) ≤ (R / ε) ^ s / (s * ε) :=
        div_le_div₀ (Real.rpow_nonneg (div_nonneg hR.le hε₀.le) _)
          (Real.rpow_le_rpow (div_nonneg (sub_pos.mpr hτ.1).le hε₀.le)
            (div_le_div_of_nonneg_right (by linarith [hτ.2]) hε₀.le) hs₀.le)
          (mul_pos hs₀ hε₀) (mul_le_mul_of_nonneg_left hτ.1.le hs₀.le)
      exact mul_le_mul (hh_bdd τ hτ₀.le) hratio_le hfrac_nn (by positivity)
    have hf₂_b : IntegrableOn f₂ (Set.Ici (R + ε)) volume :=
      (hint_F.mono_set (Ici_subset_Ioi.mpr (by linarith))).congr_fun
        (fun τ hτ ↦ by
          have hτ' : R + ε ≤ τ := hτ
          simp [F, f₂, min_eq_left (by linarith : R ≤ τ - ε)]) measurableSet_Ici
    have hsplit1 : (∫ τ in Set.Ioo 0 R, f₁ τ) =
        (∫ τ in Set.Ioo 0 ε, f₁ τ) + ∫ τ in Set.Ioo ε R, f₁ τ := by
      have hu : Set.Ioo (0 : ℝ) ε ∪ Set.Ico ε R = Set.Ioo 0 R := by
        ext τ; simp only [mem_union, mem_Ioo, mem_Ico]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, h1.2.trans hεR⟩) fun h2 ↦ ⟨hε₀.trans_le h2.1, h2.2⟩,
          fun h ↦ (lt_or_ge τ ε).imp (fun hlt ↦ ⟨h.1, hlt⟩) fun hge ↦ ⟨hge, h.2⟩⟩
      rw [← hu, setIntegral_union
        (Set.disjoint_left.mpr fun (τ : ℝ) (h1 : τ ∈ Set.Ioo 0 ε) (h2 : τ ∈ Set.Ico ε R) ↦
          not_lt_of_ge h2.1 h1.2)
        measurableSet_Ico (hf₁_Ioo.mono_set (hu ▸ subset_union_left))
        (hf₁_Ioo.mono_set (hu ▸ subset_union_right)), integral_Ico_eq_integral_Ioo]
    have hsplit2 : (∫ τ in Set.Ioi ε, f₂ τ) =
        (∫ τ in Set.Ioo ε R, f₂ τ) + (∫ τ in Set.Ico R (R + ε), f₂ τ) +
          ∫ τ in Set.Ioi (R + ε), F τ := by
      have hu1 : Set.Ioo ε (R + ε) ∪ Set.Ici (R + ε) = Set.Ioi ε :=
        Ioo_union_Ici_eq_Ioi (by linarith)
      have hu2 : Set.Ioo ε R ∪ Set.Ico R (R + ε) = Set.Ioo ε (R + ε) := by
        ext τ; simp only [mem_union, mem_Ioo, mem_Ico]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, by linarith [h1.2]⟩)
            fun h2 ↦ ⟨hεR.trans_le h2.1, h2.2⟩,
          fun h ↦ (lt_or_ge τ R).imp (fun hlt ↦ ⟨h.1, hlt⟩) fun hge ↦ ⟨hge, h.2⟩⟩
      rw [← hu1, setIntegral_union
        (Set.disjoint_left.mpr fun (τ : ℝ) (h1 : τ ∈ Set.Ioo ε (R + ε))
          (h2 : τ ∈ Set.Ici (R + ε)) ↦ not_lt_of_ge h2 h1.2)
        measurableSet_Ici hf₂_a hf₂_b,
        ← hu2, setIntegral_union
        (Set.disjoint_left.mpr fun (τ : ℝ) (h1 : τ ∈ Set.Ioo ε R)
          (h2 : τ ∈ Set.Ico R (R + ε)) ↦ not_lt_of_ge h2.1 h1.2)
        measurableSet_Ico (hf₂_a.mono_set (hu2 ▸ subset_union_left))
        (hf₂_a.mono_set (hu2 ▸ subset_union_right)), integral_Ici_eq_integral_Ioi]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ by
        have hmin : min R (τ - ε) = R := min_eq_left (by linarith [mem_Ioi.mp hτ])
        dsimp only [F, f₂]
        rw [hmin]
    have hfar_ind : ∫ τ in Set.Ioi R, (Set.Ioi (R + ε)).indicator F τ =
        ∫ τ in Set.Ioi (R + ε), F τ := by
      rw [setIntegral_indicator measurableSet_Ioi,
        inter_eq_right.mpr (Ioi_subset_Ioi (by linarith))]
    have hcomb : ((ε ^ (-s) / s) * (∫ τ in Set.Ioo 0 R, τ ^ (s - 1) * h τ) -
          ∫ τ in Set.Ioi ε, f₂ τ) +
        ∫ τ in Set.Ioi R, (Set.Ioi (R + ε)).indicator F τ =
        (∫ τ in Set.Ioo 0 ε, f₁ τ) + (∫ τ in Set.Ioo ε R, (f₁ τ - f₂ τ)) -
          ∫ τ in Set.Ico R (R + ε), f₂ τ := by
      rw [show (ε ^ (-s) / s) * (∫ τ in Set.Ioo 0 R, τ ^ (s - 1) * h τ) =
          ∫ τ in Set.Ioo 0 R, f₁ τ from (integral_const_mul _ _).symm,
        hsplit1, hsplit2, hfar_ind,
        integral_sub (hf₁_Ioo.mono_set (Ioo_subset_Ioo hε₀.le le_rfl))
          (hf₂_a.mono_set (Ioo_subset_Ioo le_rfl (by linarith)))]
      ring
    rw [hcomb]
    have hpow_ε : ε ^ (-s) * ε = ε ^ (1 - s) := by
      calc ε ^ (-s) * ε = ε ^ (-s) * ε ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = ε ^ (1 - s) := by rw [← Real.rpow_add hε₀]; congr 1; ring
    have hb1 : |∫ τ in Set.Ioo 0 ε, f₁ τ| ≤ (L / (s * (s + 1))) * ε := by
      have hint_s := (integrableOn_rpow_Ioo (by linarith : -1 < s) hε₀.le).const_mul
        ((L / s) * ε ^ (-s))
      calc |∫ τ in Set.Ioo 0 ε, f₁ τ|
          ≤ ∫ τ in Set.Ioo 0 ε, |f₁ τ| := abs_integral_le_integral_abs
        _ ≤ ∫ τ in Set.Ioo 0 ε, (L / s) * ε ^ (-s) * τ ^ s := by
            refine setIntegral_mono_on (hf₁_Ioo.mono_set (Ioo_subset_Ioo le_rfl hεR.le)).abs
              hint_s measurableSet_Ioo fun τ hτ ↦ ?_
            dsimp only [f₁]
            rw [abs_mul, abs_of_pos (div_pos (Real.rpow_pos_of_pos hε₀ _) hs₀),
              abs_mul, abs_of_pos (Real.rpow_pos_of_pos hτ.1 _)]
            have hpow : τ ^ (s - 1) * τ = τ ^ s := by
              calc τ ^ (s - 1) * τ = τ ^ (s - 1) * τ ^ (1 : ℝ) := by rw [Real.rpow_one]
                _ = τ ^ s := by rw [← Real.rpow_add hτ.1]; congr 1; ring
            calc (ε ^ (-s) / s) * (τ ^ (s - 1) * |h τ|)
                ≤ (ε ^ (-s) / s) * (τ ^ (s - 1) * (L * τ)) := mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (hh_lip τ hτ.1.le) (Real.rpow_nonneg hτ.1.le _))
                  (by positivity)
              _ = (L / s) * ε ^ (-s) * τ ^ s := by rw [← hpow]; ring
        _ = (L / (s * (s + 1))) * ε := by
            rw [integral_const_mul, integral_Ioo_rpow_eq (by linarith : -1 < s) hε₀.le,
              Real.zero_rpow (by linarith : s + 1 ≠ 0), sub_zero]
            have hpow1 : ε ^ (-s) * ε ^ (s + 1) = ε := by
              calc ε ^ (-s) * ε ^ (s + 1) = ε ^ (-s + (s + 1)) := (Real.rpow_add hε₀ _ _).symm
                _ = ε ^ (1 : ℝ) := by congr 1; ring
                _ = ε := Real.rpow_one ε
            calc (L / s) * ε ^ (-s) * (ε ^ (s + 1) / (s + 1))
                = (L / (s * (s + 1))) * (ε ^ (-s) * ε ^ (s + 1)) := by
                  field_simp [hs₀.ne', (by linarith : s + 1 ≠ 0)]
              _ = (L / (s * (s + 1))) * ε := by rw [hpow1]
    have hb2 : |∫ τ in Set.Ioo ε R, (f₁ τ - f₂ τ)| ≤ (L * R ^ s / s) * ε ^ (1 - s) := by
      have hi_a := integrableOn_rpow_Ioo (by linarith : -1 < s) hεR.le
      have hi_b : IntegrableOn (fun τ : ℝ ↦ (τ - ε) ^ s) (Set.Ioo ε R) volume := by
        have hpre : (fun τ : ℝ ↦ τ - ε) ⁻¹' Set.Ioo 0 (R - ε) = Set.Ioo ε R := by
          ext τ
          simp only [mem_preimage, mem_Ioo]
          constructor <;> intro h <;> constructor <;> linarith
        exact hpre ▸ ((measurePreserving_sub_right volume ε).integrableOn_comp_preimage
          (Homeomorph.subRight ε).measurableEmbedding).mpr
          (integrableOn_rpow_Ioo (by linarith : -1 < s) (sub_pos.mpr hεR).le)
      have hmvt : R ^ (s + 1) - (R - ε) ^ (s + 1) ≤ (s + 1) * R ^ s * ε := by
        have hdiff : ∀ x ∈ Set.Icc (R - ε) R,
            HasDerivAt (fun t : ℝ ↦ t ^ (s + 1)) ((s + 1) * x ^ s) x := fun x hx ↦
          ((hasDerivAt_id x).rpow_const (p := s + 1)
            (Or.inl (by dsimp only [id]; linarith [hx.1, sub_pos.mpr hεR]))).congr_deriv (by simp)
        have hm := (convex_Icc (R - ε) R).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun x hx ↦ (hdiff x hx).hasDerivWithinAt)
          (fun x hx ↦ by
            have hx₀ : 0 ≤ x := by linarith [hx.1, sub_pos.mpr hεR]
            rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hx₀ s))]
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx₀ hx.2 hs₀.le) (by positivity))
          (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
        rw [sub_sub_cancel, Real.norm_eq_abs, Real.norm_of_nonneg hε₀.le] at hm
        exact (le_abs_self _).trans hm
      calc |∫ τ in Set.Ioo ε R, (f₁ τ - f₂ τ)|
          ≤ ∫ τ in Set.Ioo ε R, |f₁ τ - f₂ τ| := abs_integral_le_integral_abs
        _ ≤ ∫ τ in Set.Ioo ε R, (L / s) * ε ^ (-s) * (τ ^ s - (τ - ε) ^ s) := by
            refine setIntegral_mono_on
              ((hf₁_Ioo.mono_set (Ioo_subset_Ioo hε₀.le le_rfl)).sub
                (hf₂_a.mono_set (Ioo_subset_Ioo le_rfl (by linarith)))).abs
              ((hi_a.sub hi_b).const_mul _) measurableSet_Ioo fun τ hτ ↦ ?_
            have hτ₀ : 0 < τ := hε₀.trans hτ.1
            have hmin_eq : min R (τ - ε) = τ - ε := min_eq_right (by linarith [hτ.2])
            have hτ_pow : τ ^ (s - 1) = τ ^ s / τ := by
              rw [sub_eq_add_neg, Real.rpow_add hτ₀, Real.rpow_neg_one, div_eq_mul_inv]
            have hdiff_eq : f₁ τ - f₂ τ = h τ * (ε ^ (-s) * (τ ^ s - (τ - ε) ^ s) / (s * τ)) := by
              dsimp only [f₁, f₂]
              rw [hmin_eq, sub_sub_cancel, Real.div_rpow (sub_pos.mpr hτ.1).le hε₀.le,
                div_eq_mul_inv ((τ - ε) ^ s) (ε ^ s), ← Real.rpow_neg hε₀.le, hτ_pow]
              field_simp [hs₀.ne', hτ₀.ne']
            have hpow_diff_nn : 0 ≤ τ ^ s - (τ - ε) ^ s :=
              sub_nonneg.mpr (Real.rpow_le_rpow (sub_pos.mpr hτ.1).le (by linarith) hs₀.le)
            rw [hdiff_eq, abs_mul,
              abs_of_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg hε₀.le _) hpow_diff_nn)
                (mul_pos hs₀ hτ₀).le)]
            calc |h τ| * (ε ^ (-s) * (τ ^ s - (τ - ε) ^ s) / (s * τ))
                ≤ (L * τ) * (ε ^ (-s) * (τ ^ s - (τ - ε) ^ s) / (s * τ)) :=
                  mul_le_mul_of_nonneg_right (hh_lip τ hτ₀.le) (by positivity)
              _ = (L / s) * ε ^ (-s) * (τ ^ s - (τ - ε) ^ s) := by
                  field_simp [hs₀.ne', hτ₀.ne']
        _ = (L / s) * ε ^ (-s) *
              (((R ^ (s + 1) - (R - ε) ^ (s + 1)) - ε ^ (s + 1)) / (s + 1)) := by
            rw [integral_const_mul, integral_sub hi_a hi_b,
              integral_Ioo_rpow_eq (by linarith : -1 < s) hεR.le,
              integral_Ioo_sub_rpow_eq (by linarith : -1 < s) hεR.le, sub_self,
              Real.zero_rpow (by linarith : s + 1 ≠ 0), sub_zero]
            ring
        _ ≤ (L / s) * ε ^ (-s) * (R ^ s * ε) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_iff₀ (by linarith : 0 < s + 1)]
            linarith [Real.rpow_nonneg hε₀.le (s + 1)]
        _ = (L * R ^ s / s) * ε ^ (1 - s) := by rw [← hpow_ε]; ring
    have hb3 : |∫ τ in Set.Ico R (R + ε), f₂ τ| ≤ (2 * Mu * R ^ (s - 1) / s) * ε ^ (1 - s) := by
      have hdom : IntegrableOn (fun _ : ℝ ↦ (2 * Mu * R ^ (s - 1) / s) * ε ^ (-s))
          (Set.Ico R (R + ε)) volume := integrableOn_const (by simp)
      calc |∫ τ in Set.Ico R (R + ε), f₂ τ|
          ≤ ∫ τ in Set.Ico R (R + ε), |f₂ τ| := abs_integral_le_integral_abs
        _ ≤ ∫ _ in Set.Ico R (R + ε), (2 * Mu * R ^ (s - 1) / s) * ε ^ (-s) := by
            refine setIntegral_mono_on
              (hf₂_a.mono_set fun (τ : ℝ) (hτ : τ ∈ Set.Ico R (R + ε)) ↦
                ⟨hεR.trans_le hτ.1, hτ.2⟩).abs hdom measurableSet_Ico fun τ hτ ↦ ?_
            have hτ₀ : 0 < τ := hR.trans_le hτ.1
            have hτε : 0 < τ - ε := by linarith [hτ.1, hεR]
            dsimp only [f₂]
            rw [min_eq_right (by linarith [hτ.2]), sub_sub_cancel, abs_mul,
              abs_of_nonneg (div_nonneg (Real.rpow_nonneg (div_nonneg hτε.le hε₀.le) s)
                (mul_pos hs₀ hτ₀).le)]
            have hfrac : ((τ - ε) / ε) ^ s / (s * τ) ≤ (R ^ (s - 1) / s) * ε ^ (-s) := by
              rw [Real.div_rpow hτε.le hε₀.le, Real.rpow_neg hε₀.le]
              have hr_pow : R ^ s / R = R ^ (s - 1) := by
                rw [sub_eq_add_neg, Real.rpow_add hR, Real.rpow_neg_one, div_eq_mul_inv]
              calc (τ - ε) ^ s / ε ^ s / (s * τ)
                  ≤ R ^ s / ε ^ s / (s * R) := div_le_div₀ (by positivity)
                    (div_le_div_of_nonneg_right
                      (Real.rpow_le_rpow hτε.le (by linarith [hτ.2]) hs₀.le) (by positivity))
                    (mul_pos hs₀ hR) (mul_le_mul_of_nonneg_left hτ.1 hs₀.le)
                _ = (R ^ (s - 1) / s) * (ε ^ s)⁻¹ := by rw [← hr_pow]; ring
            calc |h τ| * (((τ - ε) / ε) ^ s / (s * τ))
                ≤ (2 * Mu) * ((R ^ (s - 1) / s) * ε ^ (-s)) :=
                  mul_le_mul (hh_bdd τ hτ₀.le) hfrac (by positivity) (by positivity)
              _ = (2 * Mu * R ^ (s - 1) / s) * ε ^ (-s) := by ring
        _ = (2 * Mu * R ^ (s - 1) / s) * ε ^ (1 - s) := by
            rw [setIntegral_const, Real.volume_real_Ico, add_sub_cancel_left,
              max_eq_left hε₀.le, smul_eq_mul, ← hpow_ε]; ring
    calc |(∫ τ in Set.Ioo 0 ε, f₁ τ) + (∫ τ in Set.Ioo ε R, (f₁ τ - f₂ τ)) -
          ∫ τ in Set.Ico R (R + ε), f₂ τ|
        ≤ |(∫ τ in Set.Ioo 0 ε, f₁ τ) + (∫ τ in Set.Ioo ε R, (f₁ τ - f₂ τ))| +
            |∫ τ in Set.Ico R (R + ε), f₂ τ| := abs_sub _ _
      _ ≤ |∫ τ in Set.Ioo 0 ε, f₁ τ| + |∫ τ in Set.Ioo ε R, (f₁ τ - f₂ τ)| +
            |∫ τ in Set.Ico R (R + ε), f₂ τ| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (L / (s * (s + 1))) * ε + (L * R ^ s / s) * ε ^ (1 - s) +
            (2 * Mu * R ^ (s - 1) / s) * ε ^ (1 - s) := add_le_add (add_le_add hb1 hb2) hb3
  have hzero : Filter.Tendsto
      (fun ε : ℝ ↦ ((ε ^ (-s) / s) * (∫ τ in Set.Ioo 0 R, τ ^ (s - 1) * h τ) -
          ∫ τ in Set.Ioi ε, h τ * ((min R (τ - ε) / (τ - min R (τ - ε))) ^ s / (s * τ))) +
        ∫ τ in Set.Ioi R, (Set.Ioi (R + ε)).indicator F τ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hrpow_lim : Filter.Tendsto (fun ε : ℝ ↦ ε ^ (1 - s))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      ((Real.continuous_rpow_const (sub_pos.mpr hs₁).le).tendsto 0).mono_left
        nhdsWithin_le_nhds |>.trans_eq (congrArg nhds (Real.zero_rpow (sub_pos.mpr hs₁).ne'))
    have hbd_lim : Filter.Tendsto (fun ε : ℝ ↦
        (L / (s * (s + 1))) * ε + (L * R ^ s / s) * ε ^ (1 - s) +
          (2 * Mu * R ^ (s - 1) / s) * ε ^ (1 - s))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using (((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul _).add
        (hrpow_lim.const_mul _)).add (hrpow_lim.const_mul _)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hsplit_eq hbd_lim
  simpa using hzero.sub hlim_far

/-- **One-dimensional Marchaud--Abel representation identity**: for `0 < s < 1`, `R > 0`, and
every function `g : ℝ → ℝ` bounded (`|g δ| ≤ Mu`) and globally Lipschitz
(`|g δ₁ - g δ₂| ≤ L * |δ₁ - δ₂|`) on `[0, ∞)`,
`g 0 = ∫_{Ioi R} abelWeight s R * g + (Γ s)⁻¹ * ∫_{Ioo 0 R} δ^(s-1) * marchaudTail s g δ`. -/
theorem marchaud_abel_representation {s R Mu L : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hR : 0 < R) {g : ℝ → ℝ}
    (hg_bdd : ∀ δ ≥ 0, |g δ| ≤ Mu)
    (hg_lip : ∀ δ₁ ≥ 0, ∀ δ₂ ≥ 0, |g δ₁ - g δ₂| ≤ L * |δ₁ - δ₂|) :
    g 0 = (∫ τ in Set.Ioi R, abelWeight s R τ * g τ) +
      (Real.Gamma s)⁻¹ * ∫ δ in Set.Ioo 0 R, δ ^ (s - 1) * marchaudTail s g δ := by
  have hlim_lhs := tendsto_integral_marchaudTailReg hs₀ hs₁ hR hg_bdd hg_lip
  have hlim_rhs := (tendsto_marchaud_reg_rhs hs₀ hs₁ hR hg_bdd hg_lip).const_mul
    |Real.Gamma (-s)|⁻¹
  have heq : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (∫ δ in Set.Ioo 0 R, δ ^ (s - 1) * marchaudTailReg s g ε δ) =
      |Real.Gamma (-s)|⁻¹ *
        ((ε ^ (-s) / s) * (∫ τ in Set.Ioo 0 R, τ ^ (s - 1) * (g τ - g 0)) -
          ∫ τ in Set.Ioi ε,
            (g τ - g 0) * ((min R (τ - ε) / (τ - min R (τ - ε))) ^ s / (s * τ))) := by
    filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
    rw [← integral_Ioo_delta_marchaud_eq hs₀ hs₁ hR hε.1 hε.2 hg_bdd hg_lip, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun δ _ ↦ by simp only [marchaudTailReg]; ring
  have htail_eq :
      (∫ δ in Set.Ioo 0 R, δ ^ (s - 1) * marchaudTail s g δ) =
      |Real.Gamma (-s)|⁻¹ *
        (- ∫ τ in Set.Ioi R, (g τ - g 0) * ((R / (τ - R)) ^ s / (s * τ))) :=
    tendsto_nhds_unique (hlim_lhs.congr' heq) hlim_rhs
  have hgam_mul : Real.Gamma s * (s * |Real.Gamma (-s)|) = Real.Gamma s * Real.Gamma (1 - s) := by
    rw [gamma_one_sub_eq_mul_abs_gamma_neg hs₀ hs₁]
  have habs_ne := abs_gamma_neg_ne_zero hs₀ hs₁
  have hw_eq : (fun τ : ℝ ↦ (Real.Gamma s)⁻¹ * (|Real.Gamma (-s)|⁻¹ *
      ((g τ - g 0) * ((R / (τ - R)) ^ s / (s * τ))))) =
      fun τ : ℝ ↦ abelWeight s R τ * g τ - g 0 * abelWeight s R τ := by
    ext τ
    simp only [abelWeight_apply]
    rw [← hgam_mul]
    field_simp [(Real.Gamma_pos_of_pos hs₀).ne', habs_ne, hs₀.ne']
  have habel_one := integral_abelWeight_eq_one hs₀ hs₁ hR
  have habel_int := integrableOn_abelWeight hs₀ hs₁ hR
  have habel_g_int : IntegrableOn (fun τ : ℝ ↦ abelWeight s R τ * g τ) (Set.Ioi R) volume := by
    have hMu : 0 ≤ Mu := (abs_nonneg (g 0)).trans (hg_bdd 0 le_rfl)
    have hmeas : AEStronglyMeasurable (fun τ : ℝ ↦ abelWeight s R τ * g τ)
        (volume.restrict (Set.Ioi R)) :=
      habel_int.aestronglyMeasurable.mul
        (((continuousOn_nonneg_of_lip hg_lip).mono fun _ hτ ↦
          (hR.trans hτ).le).aestronglyMeasurable measurableSet_Ioi)
    refine (habel_int.const_mul Mu).mono' hmeas ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall fun τ hτ ↦ ?_))
    have hw_nn : 0 ≤ abelWeight s R τ := abelWeight_nonneg hs₀ hs₁ hR.le hτ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn]
    exact (mul_le_mul_of_nonneg_left (hg_bdd τ (hR.trans hτ).le) hw_nn).trans_eq (mul_comm _ _)
  have htail_val : (Real.Gamma s)⁻¹ * ∫ δ in Set.Ioo 0 R, δ ^ (s - 1) * marchaudTail s g δ =
      g 0 - ∫ τ in Set.Ioi R, abelWeight s R τ * g τ := by
    rw [htail_eq, mul_neg, mul_neg, ← integral_const_mul, ← integral_const_mul,
      setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by
        change (Real.Gamma s)⁻¹ * (|Real.Gamma (-s)|⁻¹ *
          ((g τ - g 0) * ((R / (τ - R)) ^ s / (s * τ)))) = _
        exact congrFun hw_eq τ,
      integral_sub habel_g_int (habel_int.const_mul (g 0)), integral_const_mul, habel_one, mul_one]
    ring
  linarith [htail_val]

end Representation

end FractionalHeat
