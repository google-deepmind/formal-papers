module

public import PaperLib.Topology.SurfaceMappingClass.HyperbolicPolygon
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicSurface
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo
import Mathlib.Topology.Algebra.Group.DiscontinuousSubgroup
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint
import TauCeti.Analysis.Complex.UpperHalfPlane.Rotation

/-!
# Hyperbolic Axes, Cyclic Stabilizers, and Cayley Disk Action

Establishes the foundational Cayley-disc boundary action and hyperbolic axis structure for
`HyperbolicSurface g hg` (`g ≥ 2`):
1. Explicit Cayley action of `PSL(2, ℝ)` by homeomorphisms on `closedBall (0 : ℂ) 1` and
   `sphere (0 : ℂ) 1`, agreeing with `cayleyBallHomeomorph` on `ℍ` and with the boundary
   homeomorphism `onePointCayleyEquiv : OnePoint ℝ ≃ₜ sphere (0 : ℂ) 1`.
2. Hyperbolic axes `hyperbolicAxis`, discrete infinite cyclic axis stabilizers `axisStabilizer`,
   primitive hyperbolic elements `IsPrimitiveHyp`, and unique primitive power factorization.
-/

@[expose] public section

noncomputable section

open Complex Filter Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup Metric MulAction
  Real Set TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real unitInterval

namespace TopologicalSpace

/-! ### Section 1: Cayley Disk Action of `PSL(2, ℝ)` and Boundary Homeomorphism -/

section CayleyDiskAction

theorem tendsto_ofReal_cobounded :
    Tendsto (fun x : ℝ ↦ (x : ℂ)) (cocompact ℝ) (Bornology.cobounded ℂ) := by
  rw [← Metric.cobounded_eq_cocompact,
    (Metric.hasBasis_cobounded_compl_closedBall (0 : ℝ)).tendsto_iff
      (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ))]
  intro r _
  refine ⟨r, trivial, fun x hx ↦ ?_⟩
  simpa [Metric.mem_closedBall, Complex.dist_eq] using hx

/-- Homeomorphism between the ideal boundary `OnePoint ℝ` and the unit circle
`Metric.sphere (0 : ℂ) 1` given by the Cayley transform `x ↦ (x - i)/(x + i)` and `∞ ↦ 1`. -/
def onePointCayleyEquiv : OnePoint ℝ ≃ₜ Metric.sphere (0 : ℂ) 1 := by
  let e : OnePoint ℝ ≃ Metric.sphere (0 : ℂ) 1 :=
    { toFun := fun p ↦ match p with
        | (x : ℝ) => ⟨((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I), by
            rw [mem_sphere_zero_iff_norm, norm_div]
            exact TauCeti.norm_sub_I_div_norm_add_I_ofReal x⟩
        | ∞ => ⟨1, by simp⟩
      invFun := fun u ↦
        if (u : ℂ) = 1 then ∞
        else (((Complex.I * (1 + (u : ℂ)) / (1 - (u : ℂ))).re : ℝ) : OnePoint ℝ)
      left_inv := fun p ↦ by
        cases p with
        | infty => simp
        | coe x =>
          have hden : (x : ℂ) + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg (by simp)
          have hne : ((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I) ≠ 1 := by
            rw [← TauCeti.coe_boundaryCayley]
            simpa [Circle.coe_one] using Circle.coe_injective.ne (TauCeti.boundaryCayley_ne_one x)
          simp only [hne, ↓reduceIte]; congr 1
          rw [TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub hden]; simp
      right_inv := fun u ↦ by
        by_cases h : (u : ℂ) = 1
        · simp only [h, ↓reduceIte]; exact Subtype.ext h.symm
        · simp only [h, ↓reduceIte]; apply Subtype.ext
          have hu1 : 1 - (u : ℂ) ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
          have hns : (u : ℂ).re * (u : ℂ).re + (u : ℂ).im * (u : ℂ).im = 1 := by
            have := congrArg (· ^ 2) (mem_sphere_zero_iff_norm.mp u.property)
            rw [Complex.sq_norm, Complex.normSq_apply, one_pow] at this; exact this
          have hreal : Complex.I * (1 + (u : ℂ)) / (1 - (u : ℂ)) =
              ((Complex.I * (1 + (u : ℂ)) / (1 - (u : ℂ))).re : ℂ) := by
            apply Complex.ext
            · rfl
            · simp only [Complex.ofReal_im, Complex.div_im, Complex.mul_re, Complex.mul_im,
                Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im, Complex.sub_re,
                Complex.sub_im, Complex.one_re, Complex.one_im]
              rw [← sub_div]; convert zero_div (Complex.normSq (1 - (u : ℂ))); nlinarith
          dsimp only
          rw [← hreal]
          have hden : Complex.I * (1 + (u : ℂ)) / (1 - (u : ℂ)) + Complex.I ≠ 0 := by
            rw [show Complex.I * (1 + (u : ℂ)) / (1 - (u : ℂ)) + Complex.I =
              2 * Complex.I / (1 - (u : ℂ)) by field_simp [hu1]; ring]
            exact div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hu1
          field_simp [hu1, hden]; ring }
  refine Continuous.homeoOfEquivCompactToT2 (f := e) (Continuous.subtype_mk ?_ _)
  rw [OnePoint.continuous_iff]
  refine ⟨?_, ?_⟩
  · rw [coclosedCompact_eq_cocompact]
    exact TauCeti.tendsto_sub_I_div_add_I_cobounded.comp tendsto_ofReal_cobounded
  · exact continuous_iff_continuousAt.mpr fun x ↦
      (TauCeti.continuousAt_sub_I_div_add_I x).comp Complex.continuous_ofReal.continuousAt

@[simp] theorem coe_onePointCayleyEquiv_coe (x : ℝ) :
    (onePointCayleyEquiv (x : OnePoint ℝ) : ℂ) = ((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I) :=
  rfl

@[simp] theorem coe_onePointCayleyEquiv_infty :
    (onePointCayleyEquiv (∞ : OnePoint ℝ) : ℂ) = 1 := rfl

theorem coe_onePointCayleyEquiv_zero :
    (onePointCayleyEquiv ((0 : ℝ) : OnePoint ℝ) : ℂ) = -1 := by simp

/-- Cayley-conjugated `SU(1, 1)` coefficients `(α, β)` for `A ∈ SL(2, ℝ)` acting on the unit
disc by `w ↦ (α w + β) / (conj β w + conj α)`. -/
def cayleyDiskMapSL (A : SL(2, ℝ)) (w : ℂ) : ℂ :=
  ((((A 0 0 + A 1 1 : ℝ) : ℂ) + ((A 0 1 - A 1 0 : ℝ) : ℂ) * Complex.I) * w +
      (((A 0 0 - A 1 1 : ℝ) : ℂ) - ((A 0 1 + A 1 0 : ℝ) : ℂ) * Complex.I)) /
    ((((A 0 0 - A 1 1 : ℝ) : ℂ) + ((A 0 1 + A 1 0 : ℝ) : ℂ) * Complex.I) * w +
      (((A 0 0 + A 1 1 : ℝ) : ℂ) - ((A 0 1 - A 1 0 : ℝ) : ℂ) * Complex.I))

private theorem det_sl2 (A : SL(2, ℝ)) : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
  rw [← Matrix.det_fin_two]; exact A.det_coe

theorem cayleyDenomSL_ne_zero (A : SL(2, ℝ)) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (((A 0 0 - A 1 1 : ℝ) : ℂ) + ((A 0 1 + A 1 0 : ℝ) : ℂ) * Complex.I) * w +
      (((A 0 0 + A 1 1 : ℝ) : ℂ) - ((A 0 1 - A 1 0 : ℝ) : ℂ) * Complex.I) ≠ 0 := by
  set α : ℂ := ((A 0 0 + A 1 1 : ℝ) : ℂ) - ((A 0 1 - A 1 0 : ℝ) : ℂ) * Complex.I
  set β : ℂ := ((A 0 0 - A 1 1 : ℝ) : ℂ) + ((A 0 1 + A 1 0 : ℝ) : ℂ) * Complex.I
  have hdiff : Complex.normSq α - Complex.normSq β = 4 := by
    have hd := det_sl2 A
    simp only [α, β, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    linear_combination 4 * hd
  have hlt : ‖β‖ < ‖α‖ := by
    have hsq : ‖β‖ ^ 2 < ‖α‖ ^ 2 := by rw [Complex.sq_norm, Complex.sq_norm]; linarith
    nlinarith [norm_nonneg α, norm_nonneg β]
  intro h0
  have heq : α = -(β * w) := eq_neg_of_add_eq_zero_right h0
  have hn : ‖α‖ = ‖β‖ * ‖w‖ := by simpa [norm_neg, norm_mul] using congrArg norm heq
  nlinarith [norm_nonneg β]

private theorem normSq_cayleyDiskMapSL_diff (A : SL(2, ℝ)) (w : ℂ) :
    Complex.normSq ((((A 0 0 - A 1 1 : ℝ) : ℂ) + ((A 0 1 + A 1 0 : ℝ) : ℂ) * Complex.I) * w +
        (((A 0 0 + A 1 1 : ℝ) : ℂ) - ((A 0 1 - A 1 0 : ℝ) : ℂ) * Complex.I)) -
      Complex.normSq ((((A 0 0 + A 1 1 : ℝ) : ℂ) + ((A 0 1 - A 1 0 : ℝ) : ℂ) * Complex.I) * w +
        (((A 0 0 - A 1 1 : ℝ) : ℂ) - ((A 0 1 + A 1 0 : ℝ) : ℂ) * Complex.I)) =
      4 * (1 - Complex.normSq w) := by
  have hd := det_sl2 A
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  linear_combination 4 * (1 - (w.re * w.re + w.im * w.im)) * hd

theorem cayleyDiskMapSL_norm_le_one (A : SL(2, ℝ)) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖cayleyDiskMapSL A w‖ ≤ 1 := by
  have hden := cayleyDenomSL_ne_zero A hw
  set num : ℂ := (((A 0 0 + A 1 1 : ℝ) : ℂ) + ((A 0 1 - A 1 0 : ℝ) : ℂ) * Complex.I) * w +
    (((A 0 0 - A 1 1 : ℝ) : ℂ) - ((A 0 1 + A 1 0 : ℝ) : ℂ) * Complex.I)
  set den : ℂ := (((A 0 0 - A 1 1 : ℝ) : ℂ) + ((A 0 1 + A 1 0 : ℝ) : ℂ) * Complex.I) * w +
    (((A 0 0 + A 1 1 : ℝ) : ℂ) - ((A 0 1 - A 1 0 : ℝ) : ℂ) * Complex.I)
  rw [cayleyDiskMapSL, norm_div, div_le_one (norm_pos_iff.mpr hden)]
  have hid : Complex.normSq den - Complex.normSq num = 4 * (1 - Complex.normSq w) :=
    normSq_cayleyDiskMapSL_diff A w
  have hw2 : Complex.normSq w ≤ 1 := by rw [← Complex.sq_norm]; nlinarith [norm_nonneg w]
  have hle : Complex.normSq num ≤ Complex.normSq den := by linarith
  rw [← Complex.sq_norm, ← Complex.sq_norm] at hle
  nlinarith [norm_nonneg num, norm_nonneg den]

theorem cayleyDiskMapSL_norm_eq_one (A : SL(2, ℝ)) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖cayleyDiskMapSL A w‖ = 1 := by
  have hden := cayleyDenomSL_ne_zero A hw.le
  set num : ℂ := (((A 0 0 + A 1 1 : ℝ) : ℂ) + ((A 0 1 - A 1 0 : ℝ) : ℂ) * Complex.I) * w +
    (((A 0 0 - A 1 1 : ℝ) : ℂ) - ((A 0 1 + A 1 0 : ℝ) : ℂ) * Complex.I)
  set den : ℂ := (((A 0 0 - A 1 1 : ℝ) : ℂ) + ((A 0 1 + A 1 0 : ℝ) : ℂ) * Complex.I) * w +
    (((A 0 0 + A 1 1 : ℝ) : ℂ) - ((A 0 1 - A 1 0 : ℝ) : ℂ) * Complex.I)
  rw [cayleyDiskMapSL, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden)]
  have hid : Complex.normSq den - Complex.normSq num = 4 * (1 - Complex.normSq w) :=
    normSq_cayleyDiskMapSL_diff A w
  have hw2 : Complex.normSq w = 1 := by rw [← Complex.sq_norm, hw, one_pow]
  have heq : Complex.normSq num = Complex.normSq den := by linarith
  rw [← Complex.sq_norm, ← Complex.sq_norm] at heq
  nlinarith [norm_nonneg num, norm_nonneg den]

theorem cayleyDiskMapSL_neg (A : SL(2, ℝ)) (w : ℂ) :
    cayleyDiskMapSL (-A) w = cayleyDiskMapSL A w := by
  simp only [cayleyDiskMapSL, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
  push_cast
  have h1 : (-(A 0 0 : ℂ) + -(A 1 1 : ℂ) + (-(A 0 1 : ℂ) - -(A 1 0 : ℂ)) * Complex.I) * w +
      (-(A 0 0 : ℂ) - -(A 1 1 : ℂ) - (-(A 0 1 : ℂ) + -(A 1 0 : ℂ)) * Complex.I) =
      -(((A 0 0 : ℂ) + (A 1 1 : ℂ) + ((A 0 1 : ℂ) - (A 1 0 : ℂ)) * Complex.I) * w +
        ((A 0 0 : ℂ) - (A 1 1 : ℂ) - ((A 0 1 : ℂ) + (A 1 0 : ℂ)) * Complex.I)) := by ring
  have h2 : (-(A 0 0 : ℂ) - -(A 1 1 : ℂ) + (-(A 0 1 : ℂ) + -(A 1 0 : ℂ)) * Complex.I) * w +
      (-(A 0 0 : ℂ) + -(A 1 1 : ℂ) - (-(A 0 1 : ℂ) - -(A 1 0 : ℂ)) * Complex.I) =
      -(((A 0 0 : ℂ) - (A 1 1 : ℂ) + ((A 0 1 : ℂ) + (A 1 0 : ℂ)) * Complex.I) * w +
        ((A 0 0 : ℂ) + (A 1 1 : ℂ) - ((A 0 1 : ℂ) - (A 1 0 : ℂ)) * Complex.I)) := by ring
  rw [h1, h2, neg_div_neg_eq]

theorem cayleyDiskMapSL_one (w : ℂ) : cayleyDiskMapSL 1 w = w := by
  simp [cayleyDiskMapSL]

theorem cayleyDiskMapSL_mul (A B : SL(2, ℝ)) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    cayleyDiskMapSL (A * B) w = cayleyDiskMapSL A (cayleyDiskMapSL B w) := by
  have hBden := cayleyDenomSL_ne_zero B hw
  have hABden := cayleyDenomSL_ne_zero (A * B) hw
  have hAden := cayleyDenomSL_ne_zero A (cayleyDiskMapSL_norm_le_one B hw)
  set aA : ℂ := ((A 0 0 + A 1 1 : ℝ) : ℂ) + ((A 0 1 - A 1 0 : ℝ) : ℂ) * Complex.I
  set bA : ℂ := ((A 0 0 - A 1 1 : ℝ) : ℂ) - ((A 0 1 + A 1 0 : ℝ) : ℂ) * Complex.I
  set cA : ℂ := ((A 0 0 - A 1 1 : ℝ) : ℂ) + ((A 0 1 + A 1 0 : ℝ) : ℂ) * Complex.I
  set dA : ℂ := ((A 0 0 + A 1 1 : ℝ) : ℂ) - ((A 0 1 - A 1 0 : ℝ) : ℂ) * Complex.I
  set aB : ℂ := ((B 0 0 + B 1 1 : ℝ) : ℂ) + ((B 0 1 - B 1 0 : ℝ) : ℂ) * Complex.I
  set bB : ℂ := ((B 0 0 - B 1 1 : ℝ) : ℂ) - ((B 0 1 + B 1 0 : ℝ) : ℂ) * Complex.I
  set cB : ℂ := ((B 0 0 - B 1 1 : ℝ) : ℂ) + ((B 0 1 + B 1 0 : ℝ) : ℂ) * Complex.I
  set dB : ℂ := ((B 0 0 + B 1 1 : ℝ) : ℂ) - ((B 0 1 - B 1 0 : ℝ) : ℂ) * Complex.I
  have h1 : 2 * (((((A * B) 0 0 + (A * B) 1 1 : ℝ) : ℂ) +
      (((A * B) 0 1 - (A * B) 1 0 : ℝ) : ℂ) * Complex.I)) = aA * aB + bA * cB := by
    apply Complex.ext <;>
    · simp only [aA, bA, aB, cB, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
  have h2 : 2 * (((((A * B) 0 0 - (A * B) 1 1 : ℝ) : ℂ) -
      (((A * B) 0 1 + (A * B) 1 0 : ℝ) : ℂ) * Complex.I)) = aA * bB + bA * dB := by
    apply Complex.ext <;>
    · simp only [aA, bA, bB, dB, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
  have h3 : 2 * (((((A * B) 0 0 - (A * B) 1 1 : ℝ) : ℂ) +
      (((A * B) 0 1 + (A * B) 1 0 : ℝ) : ℂ) * Complex.I)) = cA * aB + dA * cB := by
    apply Complex.ext <;>
    · simp only [cA, dA, aB, cB, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
  have h4 : 2 * (((((A * B) 0 0 + (A * B) 1 1 : ℝ) : ℂ) -
      (((A * B) 0 1 - (A * B) 1 0 : ℝ) : ℂ) * Complex.I)) = cA * bB + dA * dB := by
    apply Complex.ext <;>
    · simp only [cA, dA, bB, dB, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
  set aAB : ℂ := (((A * B) 0 0 + (A * B) 1 1 : ℝ) : ℂ) +
    (((A * B) 0 1 - (A * B) 1 0 : ℝ) : ℂ) * Complex.I
  set bAB : ℂ := (((A * B) 0 0 - (A * B) 1 1 : ℝ) : ℂ) -
    (((A * B) 0 1 + (A * B) 1 0 : ℝ) : ℂ) * Complex.I
  set cAB : ℂ := (((A * B) 0 0 - (A * B) 1 1 : ℝ) : ℂ) +
    (((A * B) 0 1 + (A * B) 1 0 : ℝ) : ℂ) * Complex.I
  set dAB : ℂ := (((A * B) 0 0 + (A * B) 1 1 : ℝ) : ℂ) -
    (((A * B) 0 1 - (A * B) 1 0 : ℝ) : ℂ) * Complex.I
  change (aAB * w + bAB) / (cAB * w + dAB) =
    (aA * ((aB * w + bB) / (cB * w + dB)) + bA) / (cA * ((aB * w + bB) / (cB * w + dB)) + dA)
  have hBden' : cB * w + dB ≠ 0 := hBden
  have hABden' : cAB * w + dAB ≠ 0 := hABden
  have hAden' : cA * ((aB * w + bB) / (cB * w + dB)) + dA ≠ 0 := hAden
  rw [div_eq_div_iff hABden' hAden']
  have hL : 2 * (aAB * w + bAB) = (aA * aB + bA * cB) * w + (aA * bB + bA * dB) := by
    rw [mul_add, ← mul_assoc, h1, h2]
  have hR : 2 * (cAB * w + dAB) = (cA * aB + dA * cB) * w + (cA * bB + dA * dB) := by
    rw [mul_add, ← mul_assoc, h3, h4]
  apply mul_right_cancel₀ hBden'
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  have hD1 : (cA * ((aB * w + bB) / (cB * w + dB)) + dA) * (cB * w + dB) =
      cA * (aB * w + bB) + dA * (cB * w + dB) := by
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hBden']
  have hD2 : (aA * ((aB * w + bB) / (cB * w + dB)) + bA) * (cB * w + dB) =
      aA * (aB * w + bB) + bA * (cB * w + dB) := by
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hBden']
  calc (2 : ℂ) * ((aAB * w + bAB) * (cA * ((aB * w + bB) / (cB * w + dB)) + dA) * (cB * w + dB))
      = (2 * (aAB * w + bAB)) *
          ((cA * ((aB * w + bB) / (cB * w + dB)) + dA) * (cB * w + dB)) := by ring
    _ = ((aA * aB + bA * cB) * w + (aA * bB + bA * dB)) *
          (cA * (aB * w + bB) + dA * (cB * w + dB)) := by rw [hL, hD1]
    _ = (aA * (aB * w + bB) + bA * (cB * w + dB)) *
          ((cA * aB + dA * cB) * w + (cA * bB + dA * dB)) := by ring
    _ = ((aA * ((aB * w + bB) / (cB * w + dB)) + bA) * (cB * w + dB)) *
          (2 * (cAB * w + dAB)) := by rw [← hD2, ← hR]
    _ = (2 : ℂ) * ((aA * ((aB * w + bB) / (cB * w + dB)) + bA) * (cAB * w + dAB) *
          (cB * w + dB)) := by ring

private theorem cayleyDiskMapSL_apply_frac (A : SL(2, ℝ)) {z : ℂ} (hzI : z + Complex.I ≠ 0)
    (hczd : ((A 1 0 : ℝ) : ℂ) * z + ((A 1 1 : ℝ) : ℂ) ≠ 0)
    (hw : ‖(z - Complex.I) / (z + Complex.I)‖ ≤ 1)
    (hAzI : (((A 0 0 : ℝ) : ℂ) * z + ((A 0 1 : ℝ) : ℂ)) /
      (((A 1 0 : ℝ) : ℂ) * z + ((A 1 1 : ℝ) : ℂ)) + Complex.I ≠ 0) :
    cayleyDiskMapSL A ((z - Complex.I) / (z + Complex.I)) =
      ((((A 0 0 : ℝ) : ℂ) * z + ((A 0 1 : ℝ) : ℂ)) /
        (((A 1 0 : ℝ) : ℂ) * z + ((A 1 1 : ℝ) : ℂ)) - Complex.I) /
      ((((A 0 0 : ℝ) : ℂ) * z + ((A 0 1 : ℝ) : ℂ)) /
        (((A 1 0 : ℝ) : ℂ) * z + ((A 1 1 : ℝ) : ℂ)) + Complex.I) := by
  have hden := cayleyDenomSL_ne_zero A hw
  dsimp only [cayleyDiskMapSL]
  rw [div_eq_div_iff hden hAzI]
  push_cast
  field_simp [hzI, hczd]
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  ring_nf
  simp only [Complex.I_sq, hI3]
  ring

private theorem cayleyDiskMapSL_apply_cayley (A : SL(2, ℝ)) (z : ℍ) :
    cayleyDiskMapSL A (cayleyBallHomeomorph z : ℂ) = (cayleyBallHomeomorph (A • z) : ℂ) := by
  have hzI : (z : ℂ) + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg z.im_pos.le
  have hczd : ((A 1 0 : ℝ) : ℂ) * (z : ℂ) + ((A 1 1 : ℝ) : ℂ) ≠ 0 := by
    simpa [UpperHalfPlane.denom] using
      UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ A) z
  have hAz : ((A • z : ℍ) : ℂ) = (((A 0 0 : ℝ) : ℂ) * (z : ℂ) + ((A 0 1 : ℝ) : ℂ)) /
      (((A 1 0 : ℝ) : ℂ) * (z : ℂ) + ((A 1 1 : ℝ) : ℂ)) := by
    simpa [Algebra.algebraMap_self] using UpperHalfPlane.coe_specialLinearGroup_apply A z
  have hAzI : (((A 0 0 : ℝ) : ℂ) * (z : ℂ) + ((A 0 1 : ℝ) : ℂ)) /
      (((A 1 0 : ℝ) : ℂ) * (z : ℂ) + ((A 1 1 : ℝ) : ℂ)) + Complex.I ≠ 0 := by
    rw [← hAz]; exact TauCeti.add_I_ne_zero_of_im_nonneg (A • z).im_pos.le
  have hw : ‖((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I)‖ ≤ 1 := by
    rw [← coe_cayleyBallHomeomorph]
    exact (mem_ball_zero_iff.mp (cayleyBallHomeomorph z).property).le
  rw [coe_cayleyBallHomeomorph, coe_cayleyBallHomeomorph, hAz]
  exact cayleyDiskMapSL_apply_frac A hzI hczd hw hAzI

private theorem cayleyDiskMapSL_apply_onePoint (A : SL(2, ℝ)) (p : OnePoint ℝ) :
    cayleyDiskMapSL A (onePointCayleyEquiv p : ℂ) =
      (onePointCayleyEquiv ((A : PSL(2, ℝ)) • p) : ℂ) := by
  have hden := cayleyDenomSL_ne_zero A (mem_sphere_zero_iff_norm.mp
      (onePointCayleyEquiv p).property).le
  cases p with
  | infty =>
    rw [coe_onePointCayleyEquiv_infty, OnePoint.pslMk_smul, OnePoint.smul_infty_eq_ite]
    simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
    by_cases hc : A 1 0 = 0
    · simp only [hc, ↓reduceIte, coe_onePointCayleyEquiv_infty, cayleyDiskMapSL]
      rw [div_eq_one_iff_eq (by simpa [hc] using hden)]
      push_cast; ring
    · simp only [hc, ↓reduceIte, coe_onePointCayleyEquiv_coe, cayleyDiskMapSL]
      have hcC : ((A 1 0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
      have hd2 : ((A 0 0 / A 1 0 : ℝ) : ℂ) + Complex.I ≠ 0 :=
        TauCeti.add_I_ne_zero_of_im_nonneg (by rw [Complex.ofReal_im])
      rw [div_eq_div_iff (by simpa using hden) hd2]
      push_cast; field_simp [hcC]; ring
  | coe x =>
    rw [coe_onePointCayleyEquiv_coe, OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
    simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
    have hxI : (x : ℂ) + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg (by simp)
    by_cases hcx : A 1 0 * x + A 1 1 = 0
    · simp only [hcx, ↓reduceIte, coe_onePointCayleyEquiv_infty, cayleyDiskMapSL]
      rw [div_eq_one_iff_eq (by simpa [coe_onePointCayleyEquiv_coe] using hden)]
      have hcxC : ((A 1 0 : ℝ) : ℂ) * (x : ℂ) + ((A 1 1 : ℝ) : ℂ) = 0 := by exact_mod_cast hcx
      push_cast; field_simp [hxI]; linear_combination -4 * Complex.I * hcxC
    · simp only [hcx, ↓reduceIte, coe_onePointCayleyEquiv_coe]
      have hcxC : ((A 1 0 : ℝ) : ℂ) * (x : ℂ) + ((A 1 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hcx
      have hd2 : (((A 0 0 * x + A 0 1) / (A 1 0 * x + A 1 1) : ℝ) : ℂ) + Complex.I ≠ 0 :=
        TauCeti.add_I_ne_zero_of_im_nonneg (by rw [Complex.ofReal_im])
      have hw : ‖((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I)‖ ≤ 1 := by
        rw [norm_div, TauCeti.norm_sub_I_div_norm_add_I_ofReal]
      have hres := cayleyDiskMapSL_apply_frac A hxI hcxC hw (by push_cast at hd2; exact hd2)
      push_cast; exact hres

/-- Cayley-conjugated Möbius action of `PSL(2, ℝ)` on `ℂ`, well-defined on `closedBall 0 1`. -/
def cayleyDiskMap (g : PSL(2, ℝ)) (w : ℂ) : ℂ :=
  Quotient.liftOn' g (fun A ↦ cayleyDiskMapSL A w) fun A B h ↦ by
    rw [QuotientGroup.leftRel_apply,
      Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at h
    rcases h with h1 | h1
    · rw [show B = A by calc B = A * (A⁻¹ * B) := by group
        _ = A * 1 := by rw [h1]
        _ = A := mul_one A]
    · rw [show B = -A by calc B = A * (A⁻¹ * B) := by group
        _ = A * (-1) := by rw [h1]
        _ = -A := by simp, cayleyDiskMapSL_neg]

@[simp] theorem cayleyDiskMap_mk (A : SL(2, ℝ)) (w : ℂ) :
    cayleyDiskMap (A : PSL(2, ℝ)) w = cayleyDiskMapSL A w := rfl

/-- Action of `PSL(2, ℝ)` by homeomorphisms on `Metric.closedBall (0 : ℂ) 1`, extending
`cayleyBallHomeomorph` on `ℍ` and `onePointCayleyEquiv` on `OnePoint ℝ`. -/
def cayleyClosedBallHomeo (g : PSL(2, ℝ)) :
    Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1 where
  toFun w := ⟨cayleyDiskMap g (w : ℂ), by
    induction g using QuotientGroup.induction_on with | H A =>
      exact mem_closedBall_zero_iff.mpr
        (cayleyDiskMapSL_norm_le_one A (mem_closedBall_zero_iff.mp w.property))⟩
  invFun w := ⟨cayleyDiskMap g⁻¹ (w : ℂ), by
    induction g using QuotientGroup.induction_on with | H A =>
      rw [← QuotientGroup.mk_inv]
      exact mem_closedBall_zero_iff.mpr
        (cayleyDiskMapSL_norm_le_one A⁻¹ (mem_closedBall_zero_iff.mp w.property))⟩
  left_inv w := Subtype.ext <| by
    dsimp only
    induction g using QuotientGroup.induction_on with | H A =>
      rw [← QuotientGroup.mk_inv, cayleyDiskMap_mk, cayleyDiskMap_mk,
        ← cayleyDiskMapSL_mul A⁻¹ A (mem_closedBall_zero_iff.mp w.property), inv_mul_cancel,
        cayleyDiskMapSL_one]
  right_inv w := Subtype.ext <| by
    dsimp only
    induction g using QuotientGroup.induction_on with | H A =>
      rw [← QuotientGroup.mk_inv, cayleyDiskMap_mk, cayleyDiskMap_mk,
        ← cayleyDiskMapSL_mul A A⁻¹ (mem_closedBall_zero_iff.mp w.property), mul_inv_cancel,
        cayleyDiskMapSL_one]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    induction g using QuotientGroup.induction_on with | H A =>
      exact ((continuous_const.mul continuous_subtypeVal).add continuous_const).div
        ((continuous_const.mul continuous_subtypeVal).add continuous_const)
        fun w ↦ cayleyDenomSL_ne_zero A (mem_closedBall_zero_iff.mp w.property)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    induction g using QuotientGroup.induction_on with | H A =>
      rw [← QuotientGroup.mk_inv]
      exact ((continuous_const.mul continuous_subtypeVal).add continuous_const).div
        ((continuous_const.mul continuous_subtypeVal).add continuous_const)
        fun w ↦ cayleyDenomSL_ne_zero A⁻¹ (mem_closedBall_zero_iff.mp w.property)

@[simp] theorem coe_cayleyClosedBallHomeo (g : PSL(2, ℝ)) (w : Metric.closedBall (0 : ℂ) 1) :
    (cayleyClosedBallHomeo g w : ℂ) = cayleyDiskMap g (w : ℂ) := rfl

@[simp] theorem cayleyClosedBallHomeo_one :
    cayleyClosedBallHomeo (1 : PSL(2, ℝ)) = Homeomorph.refl _ := by
  ext w; exact cayleyDiskMapSL_one (w : ℂ)

@[simp] theorem cayleyClosedBallHomeo_mul (g h : PSL(2, ℝ)) (w : Metric.closedBall (0 : ℂ) 1) :
    cayleyClosedBallHomeo (g * h) w = cayleyClosedBallHomeo g (cayleyClosedBallHomeo h w) := by
  induction g using QuotientGroup.induction_on with | H A =>
  induction h using QuotientGroup.induction_on with | H B =>
    apply Subtype.ext
    rw [← QuotientGroup.mk_mul]
    exact cayleyDiskMapSL_mul A B (mem_closedBall_zero_iff.mp w.property)

@[simp] theorem cayleyClosedBallHomeo_symm (g : PSL(2, ℝ)) :
    (cayleyClosedBallHomeo g).symm = cayleyClosedBallHomeo g⁻¹ := by
  apply Homeomorph.ext; intro w; apply Subtype.ext; rfl

theorem coe_cayleyClosedBallHomeo_ball (g : PSL(2, ℝ)) (z : ℍ) :
    (cayleyClosedBallHomeo g ⟨(cayleyBallHomeomorph z : ℂ),
      ball_subset_closedBall (cayleyBallHomeomorph z).property⟩ : ℂ) =
      (cayleyBallHomeomorph (g • z) : ℂ) := by
  induction g using QuotientGroup.induction_on with | H A =>
    rw [UpperHalfPlane.pslMk_smul]; exact cayleyDiskMapSL_apply_cayley A z

theorem coe_cayleyClosedBallHomeo_sphere (g : PSL(2, ℝ)) (p : OnePoint ℝ) :
    (cayleyClosedBallHomeo g ⟨(onePointCayleyEquiv p : ℂ),
      sphere_subset_closedBall (onePointCayleyEquiv p).property⟩ : ℂ) =
      (onePointCayleyEquiv (g • p) : ℂ) := by
  induction g using QuotientGroup.induction_on with | H A =>
    exact cayleyDiskMapSL_apply_onePoint A p

/-- Action of `PSL(2, ℝ)` by homeomorphisms on `Metric.sphere (0 : ℂ) 1`. -/
def cayleySphereHomeo (g : PSL(2, ℝ)) :
    Metric.sphere (0 : ℂ) 1 ≃ₜ Metric.sphere (0 : ℂ) 1 where
  toFun u := ⟨cayleyDiskMap g (u : ℂ), by
    induction g using QuotientGroup.induction_on with | H A =>
      exact mem_sphere_zero_iff_norm.mpr
        (cayleyDiskMapSL_norm_eq_one A (mem_sphere_zero_iff_norm.mp u.property))⟩
  invFun u := ⟨cayleyDiskMap g⁻¹ (u : ℂ), by
    induction g using QuotientGroup.induction_on with | H A =>
      rw [← QuotientGroup.mk_inv]
      exact mem_sphere_zero_iff_norm.mpr
        (cayleyDiskMapSL_norm_eq_one A⁻¹ (mem_sphere_zero_iff_norm.mp u.property))⟩
  left_inv u := Subtype.ext <| by
    dsimp only
    induction g using QuotientGroup.induction_on with | H A =>
      rw [← QuotientGroup.mk_inv, cayleyDiskMap_mk, cayleyDiskMap_mk,
        ← cayleyDiskMapSL_mul A⁻¹ A (mem_sphere_zero_iff_norm.mp u.property).le, inv_mul_cancel,
        cayleyDiskMapSL_one]
  right_inv u := Subtype.ext <| by
    dsimp only
    induction g using QuotientGroup.induction_on with | H A =>
      rw [← QuotientGroup.mk_inv, cayleyDiskMap_mk, cayleyDiskMap_mk,
        ← cayleyDiskMapSL_mul A A⁻¹ (mem_sphere_zero_iff_norm.mp u.property).le, mul_inv_cancel,
        cayleyDiskMapSL_one]
  continuous_toFun := Continuous.subtype_mk
    (continuous_subtypeVal.comp ((cayleyClosedBallHomeo g).continuous.comp
      (Continuous.subtype_mk continuous_subtypeVal fun u ↦ sphere_subset_closedBall u.property))) _
  continuous_invFun := Continuous.subtype_mk
    (continuous_subtypeVal.comp ((cayleyClosedBallHomeo g⁻¹).continuous.comp
      (Continuous.subtype_mk continuous_subtypeVal fun u ↦ sphere_subset_closedBall u.property))) _

@[simp] theorem coe_cayleySphereHomeo (g : PSL(2, ℝ)) (u : Metric.sphere (0 : ℂ) 1) :
    (cayleySphereHomeo g u : ℂ) = cayleyDiskMap g (u : ℂ) := rfl

@[simp] theorem cayleySphereHomeo_onePointCayleyEquiv (g : PSL(2, ℝ)) (p : OnePoint ℝ) :
    cayleySphereHomeo g (onePointCayleyEquiv p) = onePointCayleyEquiv (g • p) :=
  Subtype.ext (coe_cayleyClosedBallHomeo_sphere g p)

@[simp] theorem cayleySphereHomeo_one :
    cayleySphereHomeo (1 : PSL(2, ℝ)) = Homeomorph.refl _ := by
  apply Homeomorph.ext; intro u; apply Subtype.ext; exact cayleyDiskMapSL_one (u : ℂ)

@[simp] theorem cayleySphereHomeo_mul (g h : PSL(2, ℝ)) (u : Metric.sphere (0 : ℂ) 1) :
    cayleySphereHomeo (g * h) u = cayleySphereHomeo g (cayleySphereHomeo h u) := by
  induction g using QuotientGroup.induction_on with | H A =>
  induction h using QuotientGroup.induction_on with | H B =>
    apply Subtype.ext
    rw [coe_cayleySphereHomeo, coe_cayleySphereHomeo, coe_cayleySphereHomeo, ← QuotientGroup.mk_mul,
      cayleyDiskMap_mk, cayleyDiskMap_mk, cayleyDiskMap_mk]
    exact cayleyDiskMapSL_mul A B (mem_sphere_zero_iff_norm.mp u.property).le

@[simp] theorem cayleySphereHomeo_symm (g : PSL(2, ℝ)) :
    (cayleySphereHomeo g).symm = cayleySphereHomeo g⁻¹ := by
  apply Homeomorph.ext; intro u; apply Subtype.ext; rfl

end CayleyDiskAction

/-! ### Section 2: Hyperbolic Axes, Discrete Cyclic Axis Stabilizers, and Primitive Elements -/

section HyperbolicAxisStabilizer

private theorem pslS_mul_self : TauCeti.pslS * TauCeti.pslS = 1 := by
  have h1 := pslS_mul_dilation_mul_pslS 0
  rw [neg_zero, Matrix.SpecialLinearGroup.dilation_zero, QuotientGroup.mk_one, mul_one] at h1
  exact h1

private theorem pslS_inv_eq : TauCeti.pslS⁻¹ = TauCeti.pslS :=
  inv_eq_of_mul_eq_one_right pslS_mul_self

private theorem psl_zpow_dilation (s : ℝ) (n : ℤ) :
    (((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) ^ n) =
      ((dilation (n * s) : SL(2, ℝ)) : PSL(2, ℝ)) := by
  rw [← QuotientGroup.mk_zpow]; congr 1
  induction n using Int.induction_on with
  | zero => simp [Matrix.SpecialLinearGroup.dilation_zero]
  | succ k ih =>
    rw [zpow_add_one, ih, ← Matrix.SpecialLinearGroup.dilation_add]; congr 1; push_cast; ring
  | pred k ih =>
    rw [zpow_sub_one, ih, Matrix.SpecialLinearGroup.dilation_inv,
      ← Matrix.SpecialLinearGroup.dilation_add]; congr 1; push_cast; ring

private theorem psl_dilation_injective :
    Function.Injective fun s : ℝ ↦ ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) := by
  intro s₁ s₂ h
  have h1 : ((dilation s₁ : SL(2, ℝ)) : PSL(2, ℝ)) • geodesicLine 1 0 =
      ((dilation s₂ : SL(2, ℝ)) : PSL(2, ℝ)) • geodesicLine 1 0 := congrArg (· • _) h
  rw [smul_geodesicLine, smul_geodesicLine, mul_one, mul_one,
    ← one_mul ((dilation s₁ : SL(2, ℝ)) : PSL(2, ℝ)),
    ← one_mul ((dilation s₂ : SL(2, ℝ)) : PSL(2, ℝ)),
    geodesicLine_mul_dilation, geodesicLine_mul_dilation, add_zero, add_zero] at h1
  exact geodesicLine_injective 1 h1

private theorem conj_dilation_eq_iff (h : PSL(2, ℝ)) (s₁ s₂ : ℝ) :
    h * ((dilation s₁ : SL(2, ℝ)) : PSL(2, ℝ)) * h⁻¹ =
      h * ((dilation s₂ : SL(2, ℝ)) : PSL(2, ℝ)) * h⁻¹ ↔ s₁ = s₂ := by
  refine ⟨fun heq ↦ psl_dilation_injective ?_, fun heq ↦ by rw [heq]⟩
  have := congrArg (fun x ↦ h⁻¹ * x * h) heq
  simpa [mul_assoc] using this

/-- Two `PSL(2, ℝ)` elements define the same geodesic line iff they differ on the right by a
dilation or by `pslS` followed by a dilation. -/
theorem eq_mul_dilation_or_pslS_of_range_geodesicLine_eq {h₁ h₂ : PSL(2, ℝ)}
    (heq : Set.range (geodesicLine h₁) = Set.range (geodesicLine h₂)) :
    (∃ r : ℝ, h₂ = h₁ * ((dilation r : SL(2, ℝ)) : PSL(2, ℝ))) ∨
      (∃ r : ℝ, h₂ = h₁ * TauCeti.pslS * ((dilation r : SL(2, ℝ)) : PSL(2, ℝ))) := by
  set u : PSL(2, ℝ) := h₁⁻¹ * h₂
  have hu_range : u • Set.range (geodesicLine 1) = Set.range (geodesicLine 1) := by
    have h1 := congrArg (h₁⁻¹ • ·) heq.symm
    rw [smul_range_geodesicLine, smul_range_geodesicLine, inv_mul_cancel] at h1
    rw [smul_range_geodesicLine, mul_one]; exact h1
  obtain ⟨t₀, ht₀⟩ : u • UpperHalfPlane.I ∈ Set.range (geodesicLine 1) := by
    rw [← hu_range]; exact ⟨UpperHalfPlane.I, ⟨0, by rw [geodesicLine_zero, one_smul]⟩, rfl⟩
  set v : PSL(2, ℝ) := ((dilation t₀ : SL(2, ℝ)) : PSL(2, ℝ))⁻¹ * u
  have hvI : v • UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [show v = ((dilation t₀ : SL(2, ℝ)) : PSL(2, ℝ))⁻¹ * u from rfl, mul_smul, ← ht₀,
      inv_smul_eq_iff, ← geodesicLine_zero]
    conv_rhs => rw [← one_mul ((dilation t₀ : SL(2, ℝ)) : PSL(2, ℝ))]
    rw [geodesicLine_mul_dilation, add_zero]
  obtain ⟨θ, hθ⟩ := Matrix.ProjectiveSpecialLinearGroup.exists_rotation_eq_of_smul_I_eq_I hvI
  have hv_range : v • Set.range (geodesicLine 1) = Set.range (geodesicLine 1) := by
    rw [show v = ((dilation t₀ : SL(2, ℝ)) : PSL(2, ℝ))⁻¹ * u from rfl, mul_smul, hu_range,
      ← QuotientGroup.mk_inv, dilation_inv, smul_range_geodesicLine, mul_one,
      ← one_mul ((dilation (-t₀) : SL(2, ℝ)) : PSL(2, ℝ)), range_geodesicLine_mul_dilation]
  have hv1 : (v • geodesicLine 1 1).re = 0 := by
    obtain ⟨r, hr⟩ : v • geodesicLine 1 1 ∈ Set.range (geodesicLine 1) := by
      rw [← hv_range]; exact ⟨geodesicLine 1 1, ⟨1, rfl⟩, rfl⟩
    rw [← hr, geodesicLine_one_apply]; rfl
  rw [hθ, UpperHalfPlane.pslMk_smul, geodesicLine_one_apply, re_rotation_smul_mk] at hv1
  have hden : 0 < Complex.normSq ((Real.cos θ : ℂ) - Complex.I * Real.exp 1 * Real.sin θ) :=
    Complex.normSq_pos.mpr fun h0 ↦ by
      have hre := congrArg Complex.re h0; have him := congrArg Complex.im h0
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.zero_re,
        Complex.zero_im, zero_mul, one_mul, sub_zero, zero_add] at hre him
      have : Real.sin θ = 0 := by nlinarith [Real.exp_pos 1]
      nlinarith [Real.sin_sq_add_cos_sq θ]
  have hsc : Real.sin θ * Real.cos θ = 0 :=
    (mul_eq_zero.mp ((div_eq_zero_iff.mp hv1).resolve_right hden.ne')).resolve_right
      (by nlinarith [Real.one_lt_exp_iff.mpr one_pos])
  rcases mul_eq_zero.mp hsc with hsin | hcos
  · left; refine ⟨t₀, ?_⟩
    have hv_one : v = 1 := by
      rw [hθ]
      rcases sq_eq_one_iff.mp (by nlinarith [Real.sin_sq_add_cos_sq θ] : Real.cos θ ^ 2 = 1) with
        hc | hc
      · rw [show rotation θ = 1 by ext i j; fin_cases i <;> fin_cases j <;> simp [hc, hsin],
          QuotientGroup.mk_one]
      · rw [show rotation θ = -1 by ext i j; fin_cases i <;> fin_cases j <;> simp [hc, hsin],
          Matrix.ProjectiveSpecialLinearGroup.mk_neg, QuotientGroup.mk_one]
    have hu_eq : ((dilation t₀ : SL(2, ℝ)) : PSL(2, ℝ)) * v = u := by dsimp [v]; group
    rw [hv_one, mul_one] at hu_eq; rw [hu_eq]; dsimp [u]; group
  · right; refine ⟨-t₀, ?_⟩
    have hv_pslS : v = TauCeti.pslS := by
      rw [hθ, ← pslMk_rotation_pi_div_two]
      rcases sq_eq_one_iff.mp
        (by nlinarith [Real.sin_sq_add_cos_sq θ] : Real.sin θ ^ 2 = 1) with hs' | hs'
      · congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [hcos, hs']
      · rw [← Matrix.ProjectiveSpecialLinearGroup.mk_neg]
        congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [hcos, hs']
    have hcomm : ((dilation t₀ : SL(2, ℝ)) : PSL(2, ℝ)) * TauCeti.pslS =
        TauCeti.pslS * ((dilation (-t₀) : SL(2, ℝ)) : PSL(2, ℝ)) := by
      calc ((dilation t₀ : SL(2, ℝ)) : PSL(2, ℝ)) * TauCeti.pslS
          = TauCeti.pslS * (TauCeti.pslS * ((dilation t₀ : SL(2, ℝ)) : PSL(2, ℝ)) *
              TauCeti.pslS) := by rw [← mul_assoc, ← mul_assoc, pslS_mul_self, one_mul]
        _ = TauCeti.pslS * ((dilation (-t₀) : SL(2, ℝ)) : PSL(2, ℝ)) := by
              rw [pslS_mul_dilation_mul_pslS]
    have hu_eq : u = ((dilation t₀ : SL(2, ℝ)) : PSL(2, ℝ)) * TauCeti.pslS := by
      rw [← hv_pslS]; dsimp [v]; group
    rw [mul_assoc, ← hcomm, ← hu_eq]; dsimp [u]; group

/-- Every nontrivial deck element `γ ∈ hyperbolicSurfaceGroup g hg` conjugates to a positive
dilation `dilation ℓ` (`ℓ > 0`) along its unique invariant geodesic axis. -/
theorem exists_positive_invariant_geodesicAxis {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) :
    ∃ (h : PSL(2, ℝ)) (ℓ : ℝ), 0 < ℓ ∧
      γ = h * ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) * h⁻¹ ∧
      (∀ t : ℝ, γ • geodesicLine h t = geodesicLine h (t + ℓ)) ∧
      γ • Set.range (geodesicLine h) = Set.range (geodesicLine h) ∧
      ∀ k : PSL(2, ℝ),
        γ • Set.range (geodesicLine k) = Set.range (geodesicLine k) →
        Set.range (geodesicLine k) = Set.range (geodesicLine h) := by
  obtain ⟨h, s, hs, hact, hinv, huniq⟩ :=
    exists_unique_invariant_geodesicAxis_of_mem_hyperbolicSurfaceGroup hg hγ hne
  have hconj : γ = h * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * h⁻¹ := by
    have hinv1 : Set.range (geodesicLine 1) = Set.range (geodesicLine (h⁻¹ * γ * h)) := by
      rw [← mul_one (h⁻¹ * γ * h), ← smul_range_geodesicLine, mul_smul, mul_smul,
        smul_range_geodesicLine, mul_one, hinv, smul_range_geodesicLine, inv_mul_cancel]
    have hfix : ∀ t : ℝ, (h⁻¹ * γ * h) • geodesicLine 1 t = geodesicLine 1 (t + s) := fun t ↦ by
      rw [mul_smul, mul_smul, smul_geodesicLine, mul_one, hact t, smul_geodesicLine, inv_mul_cancel]
    have hu_eq : h⁻¹ * γ * h = ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) := by
      rcases eq_mul_dilation_or_pslS_of_range_geodesicLine_eq hinv1 with ⟨r, hr⟩ | ⟨r, hr⟩
      · rw [one_mul] at hr
        have h0 := hfix 0
        rw [hr, smul_geodesicLine, mul_one, ← one_mul ((dilation r : SL(2, ℝ)) : PSL(2, ℝ)),
          geodesicLine_mul_dilation, add_zero, zero_add] at h0
        rw [hr, geodesicLine_injective 1 h0]
      · exfalso; rw [one_mul] at hr
        have h0 := hfix 0; have h1 := hfix 1
        have hstep : ∀ t : ℝ, (TauCeti.pslS * ((dilation r : SL(2, ℝ)) : PSL(2, ℝ))) •
            geodesicLine 1 t = geodesicLine 1 (-(r + t)) := fun t ↦ by
          rw [mul_smul, smul_geodesicLine, mul_one, ← one_mul ((dilation r : SL(2, ℝ)) : PSL(2, ℝ)),
            geodesicLine_mul_dilation, smul_geodesicLine, mul_one, ← one_mul TauCeti.pslS,
            geodesicLine_mul_pslS]
        rw [hr, hstep 0] at h0; rw [hr, hstep 1] at h1
        have := geodesicLine_injective 1 h0; have := geodesicLine_injective 1 h1; linarith
    rw [← hu_eq]; group
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · refine ⟨h * TauCeti.pslS, -s, neg_pos.mpr hneg, ?_, ?_, ?_, ?_⟩
    · calc γ = h * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * h⁻¹ := hconj
        _ = h * (TauCeti.pslS * ((dilation (-s) : SL(2, ℝ)) : PSL(2, ℝ)) * TauCeti.pslS) *
              h⁻¹ := by rw [pslS_mul_dilation_mul_pslS, neg_neg]
        _ = h * TauCeti.pslS * ((dilation (-s) : SL(2, ℝ)) : PSL(2, ℝ)) *
              (h * TauCeti.pslS)⁻¹ := by rw [mul_inv_rev, pslS_inv_eq]; group
    · intro t; rw [geodesicLine_mul_pslS, hact (-t), geodesicLine_mul_pslS]; congr 1; ring
    · rw [range_geodesicLine_mul_pslS]; exact hinv
    · intro k hk; rw [range_geodesicLine_mul_pslS]; exact huniq k hk
  · exact ⟨h, s, hpos, hconj, hact, hinv, huniq⟩

/-- Chosen `PSL(2, ℝ)` frame for the unique invariant geodesic axis of a nontrivial deck element
`γ ∈ hyperbolicSurfaceGroup g hg`, oriented so `γ` translates positively along it. -/
def hyperbolicAxisFrame (g : ℕ) (hg : 2 ≤ g) (γ : PSL(2, ℝ))
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) : PSL(2, ℝ) :=
  (exists_positive_invariant_geodesicAxis hg hγ hne).choose

/-- Positive hyperbolic translation length `ℓ > 0` of a nontrivial deck element `γ`. -/
def hyperbolicTranslationLength (g : ℕ) (hg : 2 ≤ g) (γ : PSL(2, ℝ))
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) : ℝ :=
  (exists_positive_invariant_geodesicAxis hg hγ hne).choose_spec.choose

theorem hyperbolicTranslationLength_pos (g : ℕ) (hg : 2 ≤ g) (γ : PSL(2, ℝ))
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) :
    0 < hyperbolicTranslationLength g hg γ hγ hne :=
  (exists_positive_invariant_geodesicAxis hg hγ hne).choose_spec.choose_spec.1

theorem eq_conj_dilation_hyperbolicAxisFrame (g : ℕ) (hg : 2 ≤ g) (γ : PSL(2, ℝ))
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) :
    γ = hyperbolicAxisFrame g hg γ hγ hne *
      ((dilation (hyperbolicTranslationLength g hg γ hγ hne) : SL(2, ℝ)) : PSL(2, ℝ)) *
      (hyperbolicAxisFrame g hg γ hγ hne)⁻¹ :=
  (exists_positive_invariant_geodesicAxis hg hγ hne).choose_spec.choose_spec.2.1

theorem smul_geodesicLine_hyperbolicAxisFrame (g : ℕ) (hg : 2 ≤ g) (γ : PSL(2, ℝ))
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) (t : ℝ) :
    γ • geodesicLine (hyperbolicAxisFrame g hg γ hγ hne) t =
      geodesicLine (hyperbolicAxisFrame g hg γ hγ hne)
        (t + hyperbolicTranslationLength g hg γ hγ hne) :=
  (exists_positive_invariant_geodesicAxis hg hγ hne).choose_spec.choose_spec.2.2.1 t

/-- The unique invariant hyperbolic geodesic axis `L_γ ⊆ ℍ` of a nontrivial deck element
`γ ∈ hyperbolicSurfaceGroup g hg`. -/
def hyperbolicAxis (g : ℕ) (hg : 2 ≤ g) (γ : PSL(2, ℝ))
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) : Set ℍ :=
  Set.range (geodesicLine (hyperbolicAxisFrame g hg γ hγ hne))

theorem hyperbolicAxis_def (g : ℕ) (hg : 2 ≤ g) (γ : PSL(2, ℝ))
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) :
    hyperbolicAxis g hg γ hγ hne = Set.range (geodesicLine (hyperbolicAxisFrame g hg γ hγ hne)) :=
  rfl

@[simp] theorem smul_hyperbolicAxis_self (g : ℕ) (hg : 2 ≤ g) (γ : PSL(2, ℝ))
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) :
    γ • hyperbolicAxis g hg γ hγ hne = hyperbolicAxis g hg γ hγ hne :=
  (exists_positive_invariant_geodesicAxis hg hγ hne).choose_spec.choose_spec.2.2.2.1

theorem hyperbolicAxis_eq_of_smul_eq {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) {k : PSL(2, ℝ)}
    (hk : γ • Set.range (geodesicLine k) = Set.range (geodesicLine k)) :
    Set.range (geodesicLine k) = hyperbolicAxis g hg γ hγ hne :=
  (exists_positive_invariant_geodesicAxis hg hγ hne).choose_spec.choose_spec.2.2.2.2 k hk

/-- Repelling (backward) endpoint of `hyperbolicAxis g hg γ hγ hne` on `Metric.sphere (0 : ℂ) 1`. -/
def hyperbolicAxisBackward (g : ℕ) (hg : 2 ≤ g) (γ : PSL(2, ℝ))
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) : Metric.sphere (0 : ℂ) 1 :=
  onePointCayleyEquiv (hyperbolicAxisFrame g hg γ hγ hne • ((0 : ℝ) : OnePoint ℝ))

/-- Attracting (forward) endpoint of `hyperbolicAxis g hg γ hγ hne` on `Metric.sphere (0 : ℂ) 1`. -/
def hyperbolicAxisForward (g : ℕ) (hg : 2 ≤ g) (γ : PSL(2, ℝ))
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) : Metric.sphere (0 : ℂ) 1 :=
  onePointCayleyEquiv (hyperbolicAxisFrame g hg γ hγ hne • (∞ : OnePoint ℝ))

theorem hyperbolicAxisBackward_ne_forward (g : ℕ) (hg : 2 ≤ g) (γ : PSL(2, ℝ))
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) :
    hyperbolicAxisBackward g hg γ hγ hne ≠ hyperbolicAxisForward g hg γ hγ hne :=
  onePointCayleyEquiv.injective.ne ((MulAction.injective _).ne (OnePoint.coe_ne_infty 0))

/-- The two-element boundary endpoint set of `hyperbolicAxis g hg γ hγ hne` on `sphere 0 1`. -/
def hyperbolicAxisEndpoints (g : ℕ) (hg : 2 ≤ g) (γ : PSL(2, ℝ))
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) : Set (Metric.sphere (0 : ℂ) 1) :=
  {hyperbolicAxisBackward g hg γ hγ hne, hyperbolicAxisForward g hg γ hγ hne}

theorem zpow_ne_one_of_mem_hyperbolicSurfaceGroup {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) {n : ℤ} (hn : n ≠ 0) : γ ^ n ≠ 1 := by
  set h := hyperbolicAxisFrame g hg γ hγ hne
  set ℓ := hyperbolicTranslationLength g hg γ hγ hne
  have hconj := eq_conj_dilation_hyperbolicAxisFrame g hg γ hγ hne
  intro h0
  have h1 : h * ((dilation ((n : ℝ) * ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) * h⁻¹ =
      h * ((dilation 0 : SL(2, ℝ)) : PSL(2, ℝ)) * h⁻¹ := by
    rw [Matrix.SpecialLinearGroup.dilation_zero, QuotientGroup.mk_one, mul_one, mul_inv_cancel,
      ← h0, hconj, conj_zpow, psl_zpow_dilation]
  exact mul_ne_zero (Int.cast_ne_zero.mpr hn) (hyperbolicTranslationLength_pos g hg γ hγ hne).ne'
    ((conj_dilation_eq_iff h _ _).mp h1)

theorem smul_hyperbolicAxis_eq_conj {g : ℕ} (hg : 2 ≤ g) {γ k : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1)
    (hk : k ∈ hyperbolicSurfaceGroup g hg) :
    k • hyperbolicAxis g hg γ hγ hne =
      hyperbolicAxis g hg (k * γ * k⁻¹)
        ((hyperbolicSurfaceGroup g hg).mul_mem ((hyperbolicSurfaceGroup g hg).mul_mem hk hγ)
          ((hyperbolicSurfaceGroup g hg).inv_mem hk))
        (fun h0 ↦ hne (by
          have : k⁻¹ * (k * γ * k⁻¹) * k = 1 := by rw [h0]; group
          simpa [mul_assoc] using this)) := by
  have hcm := (hyperbolicSurfaceGroup g hg).mul_mem ((hyperbolicSurfaceGroup g hg).mul_mem hk hγ)
    ((hyperbolicSurfaceGroup g hg).inv_mem hk)
  have hcn : k * γ * k⁻¹ ≠ 1 := fun h0 ↦ hne (by
    have : k⁻¹ * (k * γ * k⁻¹) * k = 1 := by rw [h0]; group
    simpa [mul_assoc] using this)
  rw [hyperbolicAxis_def, smul_range_geodesicLine]
  refine hyperbolicAxis_eq_of_smul_eq hg hcm hcn ?_
  rw [← smul_range_geodesicLine, ← mul_smul, show k * γ * k⁻¹ * k = k * γ by group,
    mul_smul, ← hyperbolicAxis_def, smul_hyperbolicAxis_self]

theorem hyperbolicAxis_zpow {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) {n : ℤ} (hn : n ≠ 0) :
    hyperbolicAxis g hg (γ ^ n) ((hyperbolicSurfaceGroup g hg).zpow_mem hγ n)
      (zpow_ne_one_of_mem_hyperbolicSurfaceGroup hg hγ hne hn) =
      hyperbolicAxis g hg γ hγ hne := by
  set h := hyperbolicAxisFrame g hg γ hγ hne
  set ℓ := hyperbolicTranslationLength g hg γ hγ hne
  have hconj := eq_conj_dilation_hyperbolicAxisFrame g hg γ hγ hne
  symm
  refine hyperbolicAxis_eq_of_smul_eq hg ((hyperbolicSurfaceGroup g hg).zpow_mem hγ n)
    (zpow_ne_one_of_mem_hyperbolicSurfaceGroup hg hγ hne hn) ?_
  have hgn : γ ^ n = h * ((dilation ((n : ℝ) * ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) * h⁻¹ := by
    rw [hconj, conj_zpow, psl_zpow_dilation]
  rw [hgn, smul_range_geodesicLine, mul_assoc, mul_assoc, inv_mul_cancel, mul_one,
    range_geodesicLine_mul_dilation]

/-- The subgroup of `hyperbolicSurfaceGroup g hg` preserving `hyperbolicAxis g hg γ hγ hne`
setwise. -/
def axisStabilizer (g : ℕ) (hg : 2 ≤ g) (γ : PSL(2, ℝ))
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) : Subgroup PSL(2, ℝ) where
  carrier := {k : PSL(2, ℝ) |
    k ∈ hyperbolicSurfaceGroup g hg ∧ k • hyperbolicAxis g hg γ hγ hne =
      hyperbolicAxis g hg γ hγ hne}
  mul_mem' := fun ha hb ↦
    ⟨(hyperbolicSurfaceGroup g hg).mul_mem ha.1 hb.1, by rw [mul_smul, hb.2, ha.2]⟩
  one_mem' := ⟨(hyperbolicSurfaceGroup g hg).one_mem, one_smul _ _⟩
  inv_mem' := fun ha ↦ ⟨(hyperbolicSurfaceGroup g hg).inv_mem ha.1, by rw [inv_smul_eq_iff, ha.2]⟩

@[simp] theorem mem_axisStabilizer_iff {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) {k : PSL(2, ℝ)} :
    k ∈ axisStabilizer g hg γ hγ hne ↔
      k ∈ hyperbolicSurfaceGroup g hg ∧
        k • hyperbolicAxis g hg γ hγ hne = hyperbolicAxis g hg γ hγ hne := Iff.rfl

theorem axisStabilizer_le_hyperbolicSurfaceGroup (g : ℕ) (hg : 2 ≤ g) (γ : PSL(2, ℝ))
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) :
    axisStabilizer g hg γ hγ hne ≤ hyperbolicSurfaceGroup g hg := fun _ hk ↦ hk.1

theorem mem_axisStabilizer_self (g : ℕ) (hg : 2 ≤ g) (γ : PSL(2, ℝ))
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) :
    γ ∈ axisStabilizer g hg γ hγ hne := ⟨hγ, smul_hyperbolicAxis_self g hg γ hγ hne⟩

/-- A deck element `δ ∈ hyperbolicSurfaceGroup g hg` is *primitive* if `δ ≠ 1` and `δ` is not a
proper positive power `h ^ n` (`n ≥ 2`) in `hyperbolicSurfaceGroup g hg`. -/
def IsPrimitiveHyp (g : ℕ) (hg : 2 ≤ g) (δ : PSL(2, ℝ)) : Prop :=
  δ ∈ hyperbolicSurfaceGroup g hg ∧ δ ≠ 1 ∧
    ∀ h ∈ hyperbolicSurfaceGroup g hg, ∀ n : ℕ, 2 ≤ n → h ^ n ≠ δ

theorem isPrimitiveHyp_inv {g : ℕ} (hg : 2 ≤ g) {δ : PSL(2, ℝ)} :
    IsPrimitiveHyp g hg δ⁻¹ ↔ IsPrimitiveHyp g hg δ := by
  have h1 : ∀ {u : PSL(2, ℝ)}, IsPrimitiveHyp g hg u → IsPrimitiveHyp g hg u⁻¹ :=
    fun ⟨hu, hu1, hpow⟩ ↦ ⟨(hyperbolicSurfaceGroup g hg).inv_mem hu, inv_ne_one.mpr hu1,
      fun k hk n hn hkn ↦ hpow k⁻¹ ((hyperbolicSurfaceGroup g hg).inv_mem hk) n hn
        (by rw [inv_pow, hkn, inv_inv])⟩
  exact ⟨fun h ↦ by simpa using h1 h, h1⟩

theorem isPrimitiveHyp_conj {g : ℕ} (hg : 2 ≤ g) {δ k : PSL(2, ℝ)}
    (hk : k ∈ hyperbolicSurfaceGroup g hg) :
    IsPrimitiveHyp g hg (k * δ * k⁻¹) ↔ IsPrimitiveHyp g hg δ := by
  have hfwd : ∀ {u m : PSL(2, ℝ)}, m ∈ hyperbolicSurfaceGroup g hg →
      IsPrimitiveHyp g hg u → IsPrimitiveHyp g hg (m * u * m⁻¹) := by
    intro u m hm ⟨hu, hu1, hpow⟩
    refine ⟨(hyperbolicSurfaceGroup g hg).mul_mem ((hyperbolicSurfaceGroup g hg).mul_mem hm hu)
      ((hyperbolicSurfaceGroup g hg).inv_mem hm), fun h0 ↦ hu1 (by
        have : m⁻¹ * (m * u * m⁻¹) * m = 1 := by rw [h0]; group
        simpa [mul_assoc] using this), fun a ha n hn han ↦ ?_⟩
    refine hpow (m⁻¹ * a * m) ((hyperbolicSurfaceGroup g hg).mul_mem
      ((hyperbolicSurfaceGroup g hg).mul_mem ((hyperbolicSurfaceGroup g hg).inv_mem hm) ha) hm)
      n hn ?_
    have hcp : (m⁻¹ * a * m) ^ n = m⁻¹ * a ^ n * m := by
      simpa using (conj_pow (a := m⁻¹) (b := a) (i := n))
    rw [hcp, han]; group
  exact ⟨fun h ↦ by simpa [mul_assoc] using hfwd ((hyperbolicSurfaceGroup g hg).inv_mem hk) h,
    hfwd hk⟩

/-- Every element of `axisStabilizer g hg γ hγ hne` is a pure translation along
`hyperbolicAxis g hg γ hγ hne`. -/
theorem exists_eq_conj_dilation_of_mem_axisStabilizer {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) {k : PSL(2, ℝ)}
    (hk : k ∈ axisStabilizer g hg γ hγ hne) :
    ∃ t : ℝ, k = hyperbolicAxisFrame g hg γ hγ hne *
      ((dilation t : SL(2, ℝ)) : PSL(2, ℝ)) * (hyperbolicAxisFrame g hg γ hγ hne)⁻¹ := by
  set h := hyperbolicAxisFrame g hg γ hγ hne
  by_cases hk1 : k = 1
  · refine ⟨0, ?_⟩
    rw [hk1, Matrix.SpecialLinearGroup.dilation_zero, QuotientGroup.mk_one, mul_one, mul_inv_cancel]
  · obtain ⟨h', s', _, hk_eq, _, _, huniq'⟩ := exists_positive_invariant_geodesicAxis hg hk.1 hk1
    have hconj_r : ∀ r : ℝ, ((dilation r : SL(2, ℝ)) : PSL(2, ℝ)) *
        ((dilation s' : SL(2, ℝ)) : PSL(2, ℝ)) * ((dilation r : SL(2, ℝ)) : PSL(2, ℝ))⁻¹ =
        ((dilation s' : SL(2, ℝ)) : PSL(2, ℝ)) := fun r ↦ by
      rw [← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.dilation_inv, ← QuotientGroup.mk_mul,
        ← QuotientGroup.mk_mul, ← Matrix.SpecialLinearGroup.dilation_add,
        ← Matrix.SpecialLinearGroup.dilation_add]; congr 2; ring
    rcases eq_mul_dilation_or_pslS_of_range_geodesicLine_eq (huniq' h hk.2) with
      ⟨r, hr⟩ | ⟨r, hr⟩
    · refine ⟨s', ?_⟩
      calc k = h * (((dilation r : SL(2, ℝ)) : PSL(2, ℝ)) *
              ((dilation s' : SL(2, ℝ)) : PSL(2, ℝ)) *
              ((dilation r : SL(2, ℝ)) : PSL(2, ℝ))⁻¹) * h⁻¹ := by
            rw [hk_eq, hr, mul_inv_rev]; group
        _ = h * ((dilation s' : SL(2, ℝ)) : PSL(2, ℝ)) * h⁻¹ := by rw [hconj_r r]
    · refine ⟨-s', ?_⟩
      calc k = h * (TauCeti.pslS * (((dilation r : SL(2, ℝ)) : PSL(2, ℝ)) *
              ((dilation s' : SL(2, ℝ)) : PSL(2, ℝ)) *
              ((dilation r : SL(2, ℝ)) : PSL(2, ℝ))⁻¹) * TauCeti.pslS) * h⁻¹ := by
            rw [hk_eq, hr, mul_inv_rev, mul_inv_rev, pslS_inv_eq]; group
        _ = h * ((dilation (-s') : SL(2, ℝ)) : PSL(2, ℝ)) * h⁻¹ := by
            rw [hconj_r r, pslS_mul_dilation_mul_pslS]

/-- The axis stabilizer `axisStabilizer g hg γ hγ hne` is infinite cyclic, generated by a primitive
hyperbolic element `δ` with `γ = δ ^ k` (`k ≥ 1`). -/
theorem exists_primitive_generator_axisStabilizer {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) :
    ∃ δ : PSL(2, ℝ), IsPrimitiveHyp g hg δ ∧
      axisStabilizer g hg γ hγ hne = Subgroup.zpowers δ ∧
      ∃ k : ℕ, 1 ≤ k ∧ δ ^ k = γ := by
  set h := hyperbolicAxisFrame g hg γ hγ hne
  set ℓ := hyperbolicTranslationLength g hg γ hγ hne
  have hℓ : 0 < ℓ := hyperbolicTranslationLength_pos g hg γ hγ hne
  set S := axisStabilizer g hg γ hγ hne
  let τ : S → ℝ :=
      fun u ↦ (exists_eq_conj_dilation_of_mem_axisStabilizer hg hγ hne u.property).choose
  have hτ_eq : ∀ u : S, (u : PSL(2, ℝ)) =
      h * ((dilation (τ u) : SL(2, ℝ)) : PSL(2, ℝ)) * h⁻¹ := fun u ↦
    (exists_eq_conj_dilation_of_mem_axisStabilizer hg hγ hne u.property).choose_spec
  have hτ_inj : Function.Injective τ := fun u v huv ↦ Subtype.ext (by rw [hτ_eq u, hτ_eq v, huv])
  have hτ_mul : ∀ u v : S, τ (u * v) = τ u + τ v := fun u v ↦
    (conj_dilation_eq_iff h _ _).mp <| by
      rw [← hτ_eq (u * v), Subgroup.coe_mul, hτ_eq u, hτ_eq v,
        Matrix.SpecialLinearGroup.dilation_add, QuotientGroup.mk_mul]; group
  have hτ_one : τ 1 = 0 := by have := hτ_mul 1 1; rw [mul_one] at this; linarith
  have hτ_inv : ∀ u : S, τ u⁻¹ = -τ u := fun u ↦ by
    have := hτ_mul u u⁻¹; rw [mul_inv_cancel, hτ_one] at this; linarith
  have hτ_zpow : ∀ (u : S) (n : ℤ), τ (u ^ n) = (n : ℝ) * τ u := fun u n ↦ by
    induction n using Int.induction_on with
    | zero => simp [hτ_one]
    | succ k ih => rw [zpow_add_one, hτ_mul, ih]; push_cast; ring
    | pred k ih => rw [zpow_sub_one, hτ_mul, hτ_inv, ih]; push_cast; ring
  have hτ_γ : τ ⟨γ, mem_axisStabilizer_self g hg γ hγ hne⟩ = ℓ :=
    (conj_dilation_eq_iff h _ _).mp <|
      (hτ_eq ⟨γ, mem_axisStabilizer_self g hg γ hγ hne⟩).symm.trans
        (eq_conj_dilation_hyperbolicAxisFrame g hg γ hγ hne)
  let K : Set ℍ := Metric.closedBall (h • UpperHalfPlane.I) ℓ
  have hfin_G : Set.Finite {k : hyperbolicSurfaceGroup g hg | (k • K ∩ K).Nonempty} := by
    simpa [Set.image_smul] using
      ProperlyDiscontinuousSMul.finite_disjoint_inter_image (isCompact_closedBall _ _)
        (isCompact_closedBall _ _)
  let posSet : Set S := {u : S | 0 < τ u ∧ τ u ≤ ℓ}
  have hpos_fin : posSet.Finite := by
    let incl : S → hyperbolicSurfaceGroup g hg := fun u ↦ ⟨u.val, u.property.1⟩
    have hinj : Function.Injective incl := fun u v huv ↦
      Subtype.ext (congrArg (Subtype.val : hyperbolicSurfaceGroup g hg → PSL(2, ℝ)) huv)
    refine Set.Finite.of_finite_image (f := incl) (hfin_G.subset ?_) hinj.injOn
    rintro _ ⟨u, ⟨hu0, huℓ⟩, rfl⟩
    refine ⟨(u : PSL(2, ℝ)) • (h • UpperHalfPlane.I),
      ⟨h • UpperHalfPlane.I, Metric.mem_closedBall_self hℓ.le, rfl⟩, ?_⟩
    rw [Metric.mem_closedBall, hτ_eq u]
    have hd : dist ((h * ((dilation (τ u) : SL(2, ℝ)) : PSL(2, ℝ)) * h⁻¹) • (h • UpperHalfPlane.I))
        (h • UpperHalfPlane.I) = |τ u| := by
      rw [mul_smul, mul_smul, inv_smul_smul, ← one_smul PSL(2, ℝ) UpperHalfPlane.I,
        ← geodesicLine_zero 1, smul_geodesicLine, mul_one,
        ← one_mul ((dilation (τ u) : SL(2, ℝ)) : PSL(2, ℝ)), geodesicLine_mul_dilation, add_zero,
        smul_geodesicLine, mul_one, smul_geodesicLine, mul_one, dist_geodesicLine, sub_zero]
    rw [hd, abs_of_pos hu0]; exact huℓ
  have hpos_ne : posSet.Nonempty :=
    ⟨⟨γ, mem_axisStabilizer_self g hg γ hγ hne⟩, by
      rw [Set.mem_ofPred_eq, hτ_γ]; exact ⟨hℓ, le_rfl⟩⟩
  obtain ⟨δS, hδ_mem, hδ_min⟩ :=
    hpos_fin.toFinset.exists_min_image τ (by simpa using hpos_ne)
  rw [Set.Finite.mem_toFinset] at hδ_mem
  have hδ0 : 0 < τ δS := hδ_mem.1
  have hmin : ∀ u : S, 0 < τ u → τ δS ≤ τ u := fun u hu0 ↦ by
    rcases le_or_gt (τ u) ℓ with hle | hgt
    · exact hδ_min u (hpos_fin.mem_toFinset.mpr ⟨hu0, hle⟩)
    · exact hδ_mem.2.trans hgt.le
  have hgen : ∀ u : S, ∃ n : ℤ, u = δS ^ n := fun u ↦ by
    set n : ℤ := ⌊τ u / τ δS⌋
    have hrem_nn : 0 ≤ τ (u * (δS ^ n)⁻¹) := by
      rw [hτ_mul, hτ_inv, hτ_zpow]
      nlinarith [Int.floor_le (τ u / τ δS), div_mul_cancel₀ (τ u) hδ0.ne']
    have hrem_lt : τ (u * (δS ^ n)⁻¹) < τ δS := by
      rw [hτ_mul, hτ_inv, hτ_zpow]
      nlinarith [Int.lt_floor_add_one (τ u / τ δS), div_mul_cancel₀ (τ u) hδ0.ne']
    have hrem0 : τ (u * (δS ^ n)⁻¹) = 0 :=
      (eq_or_lt_of_le hrem_nn).elim Eq.symm fun hp ↦ absurd (hmin _ hp) (not_le_of_gt hrem_lt)
    exact ⟨n, eq_of_mul_inv_eq_one (hτ_inj (hrem0.trans hτ_one.symm))⟩
  have hS_eq : S = Subgroup.zpowers (δS : PSL(2, ℝ)) := by
    ext x; rw [Subgroup.mem_zpowers_iff]
    exact ⟨fun hx ↦ let ⟨n, hn⟩ := hgen ⟨x, hx⟩; ⟨n, by simpa using (congrArg Subtype.val hn).symm⟩,
      fun ⟨n, hn⟩ ↦ hn ▸ S.zpow_mem δS.property n⟩
  have hδ1 : (δS : PSL(2, ℝ)) ≠ 1 := fun h1 ↦ by
    have : τ δS = 0 := by rw [show δS = 1 from Subtype.ext h1, hτ_one]
    linarith
  have hprim : IsPrimitiveHyp g hg (δS : PSL(2, ℝ)) := by
    refine ⟨δS.property.1, hδ1, fun u hu n hn hun ↦ ?_⟩
    have hu_axis : u • hyperbolicAxis g hg γ hγ hne = hyperbolicAxis g hg γ hγ hne := by
      have hcomm : (δS : PSL(2, ℝ)) * u = u * (δS : PSL(2, ℝ)) := by
        rw [← hun]; exact (Commute.pow_self u n).eq
      have hδ_axis : hyperbolicAxis g hg (δS : PSL(2, ℝ)) δS.property.1 hδ1 =
          hyperbolicAxis g hg γ hγ hne :=
        (hyperbolicAxis_eq_of_smul_eq hg δS.property.1 hδ1 δS.property.2).symm
      rw [← hδ_axis, hyperbolicAxis_def, smul_range_geodesicLine]
      refine hyperbolicAxis_eq_of_smul_eq hg δS.property.1 hδ1 ?_
      rw [← smul_range_geodesicLine, ← mul_smul, hcomm, mul_smul, ← hyperbolicAxis_def,
        smul_hyperbolicAxis_self]
    obtain ⟨m, hm⟩ := hgen ⟨u, hu, hu_axis⟩
    have hmn : m * (n : ℤ) = 1 := by
      have hpow_eq : δS ^ (m * (n : ℤ)) = δS := Subtype.ext <| by
        rw [Subgroup.coe_zpow, zpow_mul, zpow_natCast,
          show (δS : PSL(2, ℝ)) ^ m = u from by simpa using (congrArg Subtype.val hm).symm, hun]
      have hτmn : ((m * (n : ℤ) : ℤ) : ℝ) * τ δS = 1 * τ δS := by
        rw [← hτ_zpow, hpow_eq, one_mul]
      exact_mod_cast (by simpa using mul_right_cancel₀ hδ0.ne' hτmn :
        ((m * (n : ℤ) : ℤ) : ℝ) = (1 : ℤ))
    have hle := Int.le_of_dvd one_pos ⟨m, by rw [mul_comm]; exact hmn.symm⟩
    omega
  obtain ⟨m, hm⟩ := hgen ⟨γ, mem_axisStabilizer_self g hg γ hγ hne⟩
  have hm_pos : 0 < m := by
    have : (0 : ℝ) < (m : ℝ) := by nlinarith [show ℓ = (m : ℝ) * τ δS by rw [← hτ_γ, hm, hτ_zpow]]
    exact_mod_cast this
  refine ⟨(δS : PSL(2, ℝ)), hprim, hS_eq, m.toNat, by omega, ?_⟩
  have := congrArg Subtype.val hm
  rw [Subgroup.coe_zpow, ← Int.toNat_of_nonneg hm_pos.le, zpow_natCast] at this
  exact this.symm

/-- Every nontrivial deck element `γ ∈ hyperbolicSurfaceGroup g hg` admits a unique factorization
`γ = δ ^ k` with `δ` primitive hyperbolic and `k ≥ 1`. -/
theorem exists_unique_primitive_pow_eq {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) :
    ∃! p : PSL(2, ℝ) × ℕ, IsPrimitiveHyp g hg p.1 ∧ 1 ≤ p.2 ∧ p.1 ^ p.2 = γ := by
  obtain ⟨δ, hprim, hstab, k, hk, hδk⟩ := exists_primitive_generator_axisStabilizer hg hγ hne
  refine ⟨(δ, k), ⟨hprim, hk, hδk⟩, fun ⟨δ', k'⟩ ⟨hprim', hk', hδk'⟩ ↦ ?_⟩
  have hδ'_stab : δ' ∈ axisStabilizer g hg γ hγ hne := by
    refine ⟨hprim'.1, ?_⟩
    rw [hyperbolicAxis_def, smul_range_geodesicLine]
    refine hyperbolicAxis_eq_of_smul_eq hg hγ hne ?_
    rw [← smul_range_geodesicLine, ← mul_smul,
      show γ * δ' = δ' * γ by rw [← hδk']; exact (Commute.pow_self δ' k').eq,
      mul_smul, ← hyperbolicAxis_def, smul_hyperbolicAxis_self]
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hstab ▸ hδ'_stab)
  have hm_ne : m ≠ 0 := by rintro rfl; rw [zpow_zero] at hm; exact hprim'.2.1 hm.symm
  have hm_abs : m = 1 ∨ m = -1 := by
    by_contra hnot
    have hge : 2 ≤ m.natAbs := by omega
    rcases lt_or_gt_of_ne hm_ne with hneg | hpos
    · exact hprim'.2.2 δ⁻¹ ((hyperbolicSurfaceGroup g hg).inv_mem hprim.1) m.natAbs hge
        (by rw [inv_pow, ← zpow_natCast, ← zpow_neg, show -(m.natAbs : ℤ) = m by omega, hm])
    · exact hprim'.2.2 δ hprim.1 m.natAbs hge
        (by rw [← zpow_natCast, show (m.natAbs : ℤ) = m by omega, hm])
  have hmk : m * (k' : ℤ) = (k : ℤ) := by
    have hpow : δ ^ (m * (k' : ℤ) - (k : ℤ)) = 1 := by
      rw [zpow_sub, zpow_mul, hm, zpow_natCast, zpow_natCast, hδk', hδk, mul_inv_cancel]
    by_contra hne'
    exact zpow_ne_one_of_mem_hyperbolicSurfaceGroup hg hprim.1 hprim.2.1 (sub_ne_zero.mpr hne') hpow
  rcases hm_abs with rfl | rfl
  · rw [zpow_one] at hm; exact Prod.ext hm.symm (by omega)
  · omega

/-- Two primitive hyperbolic elements with the same invariant axis are equal or inverses. -/
theorem eq_or_eq_inv_of_isPrimitiveHyp_of_axis_eq {g : ℕ} (hg : 2 ≤ g) {δ₁ δ₂ : PSL(2, ℝ)}
    (h₁ : IsPrimitiveHyp g hg δ₁) (h₂ : IsPrimitiveHyp g hg δ₂)
    (haxis : hyperbolicAxis g hg δ₁ h₁.1 h₁.2.1 = hyperbolicAxis g hg δ₂ h₂.1 h₂.2.1) :
    δ₂ = δ₁ ∨ δ₂ = δ₁⁻¹ := by
  obtain ⟨δ, hprim, hstab, k, hk, hδk⟩ := exists_primitive_generator_axisStabilizer hg h₁.1 h₁.2.1
  have hδ_eq : δ = δ₁ := congrArg Prod.fst <|
    (exists_unique_primitive_pow_eq hg h₁.1 h₁.2.1).unique (y₁ := (δ, k)) (y₂ := (δ₁, 1))
      ⟨hprim, hk, hδk⟩ ⟨h₁, le_rfl, pow_one δ₁⟩
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp <|
    show δ₂ ∈ Subgroup.zpowers δ₁ from hδ_eq ▸ hstab ▸
      ⟨h₂.1, by rw [haxis, smul_hyperbolicAxis_self]⟩
  have hm_ne : m ≠ 0 := by rintro rfl; rw [zpow_zero] at hm; exact h₂.2.1 hm.symm
  by_cases h1 : m = 1
  · left; rw [h1, zpow_one] at hm; exact hm.symm
  by_cases h2 : m = -1
  · right; rw [h2, zpow_neg_one] at hm; exact hm.symm
  exfalso
  have hge : 2 ≤ m.natAbs := by omega
  rcases lt_or_gt_of_ne hm_ne with hneg | hpos
  · exact h₂.2.2 δ₁⁻¹ ((hyperbolicSurfaceGroup g hg).inv_mem h₁.1) m.natAbs hge
      (by rw [inv_pow, ← zpow_natCast, ← zpow_neg, show -(m.natAbs : ℤ) = m by omega, hm])
  · exact h₂.2.2 δ₁ h₁.1 m.natAbs hge
      (by rw [← zpow_natCast, show (m.natAbs : ℤ) = m by omega, hm])

end HyperbolicAxisStabilizer

end TopologicalSpace
