module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Ray

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer

/-!
# Cayley Ideal Boundary and the Discrete Hyperbolic Morse Lemma

This module builds the geometric core in the upper half-plane `ℍ` needed to extend quasi-isometries
and Fuchsian group automorphisms to the ideal boundary `∂ℍ = OnePoint ℝ ≃ₜ Circle`:

1. **Cayley boundary homeomorphism and exact separation identity**:
   `cayleyBoundary : OnePoint ℝ ≃ₜ Circle` extends `TauCeti.boundaryCayley` by sending `∞ ↦ 1`,
   and `norm_discCoordinate_I_sub` proves
   `‖discCoordinate I z - discCoordinate I w‖ =`
   `sinh (d(z,w)/2) / (cosh (d(z,I)/2) * cosh (d(w,I)/2))`.
2. **Closed-disc Möbius extension**:
   Every `g ∈ PSL(2, ℝ)` extends continuously (in fact Lipschitz) to `closedBall (0 : ℂ) 1` in
   Cayley coordinates, intertwining the actions on `ℍ` and `OnePoint ℝ`
   (`tendsto_discCoordinate_I_smul`, `continuous_psl_smul_onePoint`). Rotations fixing `I` act by
   Euclidean isometries on `Circle`, while dilations satisfy explicit Schottky contraction bounds.
3. **Orthogonal geodesic projection and Discrete Hyperbolic Morse Lemma**:
   `imagAxisProj` and `geodesicProj` orthogonally project `ℍ` onto any geodesic line with
   exponential contraction `dist (π z₁) (π z₂) ≤ 2 * sinh (dist z₁ z₂ / 2) / cosh R` outside the
   `R`-neighborhood. From this we prove the discrete hyperbolic Morse lemma
   (`dist_geodesicProj_le_morseConstant`), boundary convergence of every discrete quasi-geodesic
   ray (`exists_tendsto_discCoordinate_I_of_quasiGeodesicRay`), and infinite-ray Morse stability
   (`exists_rayToward_approx_of_quasiGeodesicRay`).
-/

public section

noncomputable section

open Filter Metric MulAction Set Topology UpperHalfPlane
open scoped MatrixGroups Pointwise OnePoint

namespace TauCeti.UpperHalfPlane

open Matrix.SpecialLinearGroup (dilation rotation)

/-! ### 1. Cayley Boundary Homeomorphism and Disc-Coordinate Geometry -/

/-- The canonical Cayley bijection `OnePoint ℝ ≃ Circle`, sending each real point `x` to
`TauCeti.boundaryCayley x = (x - i) / (x + i)` and `∞` to `1`. -/
def cayleyBoundaryEquiv : OnePoint ℝ ≃ Circle where
  toFun ξ := OnePoint.elim ξ 1 TauCeti.boundaryCayley
  invFun u := by
    classical
    exact if u = 1 then ∞
      else (((Complex.I * (1 + (u : ℂ)) / (1 - (u : ℂ))).re : ℝ) : OnePoint ℝ)
  left_inv ξ := by
    classical
    induction ξ using OnePoint.rec with
    | infty => simp
    | coe x =>
      have hne : TauCeti.boundaryCayley x ≠ 1 := TauCeti.boundaryCayley_ne_one x
      simp only [OnePoint.elim_some, hne, ↓reduceIte, TauCeti.coe_boundaryCayley,
        TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub
          (TauCeti.add_I_ne_zero_of_im_nonneg (by simp : (0 : ℝ) ≤ (x : ℂ).im)),
        Complex.ofReal_re]
  right_inv u := by
    classical
    by_cases hu : u = 1
    · simp [hu]
    · simp only [hu, ↓reduceIte, OnePoint.elim_some]
      have hu1 : (u : ℂ) ≠ 1 := fun h ↦ hu (Circle.coe_injective (by simpa using h))
      set z : ℂ := Complex.I * (1 + (u : ℂ)) / (1 - (u : ℂ))
      have hz_mem : (u : ℂ) ∈ closedBall (0 : ℂ) 1 \ {1} :=
        ⟨mem_closedBall_zero_iff.mpr (by simp), hu1⟩
      have hz_im_nonneg : 0 ≤ z.im :=
        TauCeti.bijOn_I_mul_one_add_div_one_sub_closedBall_sdiff.mapsTo hz_mem
      have hz_inv : (z - Complex.I) / (z + Complex.I) = (u : ℂ) := by
        have hsub : (1 : ℂ) - (u : ℂ) ≠ 0 := sub_ne_zero.mpr hu1.symm
        dsimp [z]; field_simp; ring
      have hz_add : z + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg hz_im_nonneg
      have hz_im_zero : z.im = 0 := by
        by_contra hne
        have hpos : 0 < z.im := lt_of_le_of_ne hz_im_nonneg (Ne.symm hne)
        have hlt := (TauCeti.norm_sub_I_div_add_I_lt_one_iff hz_add).mpr hpos
        rw [hz_inv] at hlt
        simp at hlt
      have hz_real : (z.re : ℂ) = z := Complex.ext rfl (by simp [hz_im_zero])
      apply Circle.coe_injective
      rw [TauCeti.coe_boundaryCayley, hz_real, hz_inv]

/-- Definitional unfolding of `cayleyBoundaryEquiv`. -/
theorem cayleyBoundaryEquiv_def :
    cayleyBoundaryEquiv.toFun = fun ξ ↦ OnePoint.elim ξ 1 TauCeti.boundaryCayley := (rfl)

/-- `cayleyBoundaryEquiv` is continuous. -/
theorem continuous_cayleyBoundaryEquiv : Continuous cayleyBoundaryEquiv := by
  rw [continuous_iff_continuousAt]
  intro ξ
  induction ξ using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty']
    have hcomp : (cayleyBoundaryEquiv ∘ ((↑) : ℝ → OnePoint ℝ)) = TauCeti.boundaryCayley := rfl
    have h1 : cayleyBoundaryEquiv (∞ : OnePoint ℝ) = 1 := rfl
    rw [hcomp, h1, Metric.tendsto_nhds]
    have hcob : Tendsto ((↑) : ℝ → ℂ) (coclosedCompact ℝ) (Bornology.cobounded ℂ) := by
      rw [hasBasis_coclosedCompact.tendsto_iff (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ))]
      intro R _
      refine ⟨closedBall (0 : ℝ) R, ⟨isClosed_closedBall, isCompact_closedBall _ _⟩, fun x hx ↦ ?_⟩
      simpa only [mem_compl_iff, mem_closedBall_zero_iff, Complex.norm_real] using hx
    have hlim : Tendsto (fun x : ℝ ↦ (TauCeti.boundaryCayley x : ℂ))
        (coclosedCompact ℝ) (𝓝 ((1 : Circle) : ℂ)) := by
      simpa only [Function.comp_def, TauCeti.coe_boundaryCayley, Circle.coe_one] using
        TauCeti.tendsto_sub_I_div_add_I_cobounded.comp hcob
    intro ε hε
    exact Metric.tendsto_nhds.mp hlim ε hε
  | coe x =>
    rw [OnePoint.continuousAt_coe]
    have hcomp : (cayleyBoundaryEquiv ∘ ((↑) : ℝ → OnePoint ℝ)) = TauCeti.boundaryCayley := rfl
    rw [hcomp, ContinuousAt, Metric.tendsto_nhds]
    have hlim : Tendsto (fun y : ℝ ↦ (TauCeti.boundaryCayley y : ℂ))
        (𝓝 x) (𝓝 (TauCeti.boundaryCayley x : ℂ)) := by
      have hc := (TauCeti.continuousAt_sub_I_div_add_I x).comp
        Complex.continuous_ofReal.continuousAt
      simpa only [Function.comp_def, TauCeti.coe_boundaryCayley] using hc.tendsto
    exact fun ε hε ↦ Metric.tendsto_nhds.mp hlim ε hε

/-- The canonical Cayley homeomorphism `OnePoint ℝ ≃ₜ Circle`, sending each real point `x` to
`TauCeti.boundaryCayley x = (x - i) / (x + i)` and `∞` to `1`. -/
def cayleyBoundary : OnePoint ℝ ≃ₜ Circle :=
  continuous_cayleyBoundaryEquiv.homeoOfEquivCompactToT2

/-- Definitional unfolding of `cayleyBoundary`. -/
theorem cayleyBoundary_def :
    cayleyBoundary = continuous_cayleyBoundaryEquiv.homeoOfEquivCompactToT2 := (rfl)

/-- On real points, `cayleyBoundary` agrees with `TauCeti.boundaryCayley`. -/
@[simp]
theorem cayleyBoundary_coe (x : ℝ) :
    cayleyBoundary (x : OnePoint ℝ) = TauCeti.boundaryCayley x := (rfl)

/-- `cayleyBoundary` sends `∞` to `1`. -/
@[simp]
theorem cayleyBoundary_infty : cayleyBoundary (∞ : OnePoint ℝ) = 1 := (rfl)

/-- `cayleyBoundary` sends `0` to `-1`. -/
theorem cayleyBoundary_zero : (cayleyBoundary ((0 : ℝ) : OnePoint ℝ) : ℂ) = -1 := by
  simp [TauCeti.coe_boundaryCayley]

/-- The Cayley disc coordinate centred at `I` is `(z - i) / (z + i)`. -/
theorem discCoordinate_I_eq (z : ℍ) :
    discCoordinate UpperHalfPlane.I z = ((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I) := by
  rw [discCoordinate_def, UpperHalfPlane.coe_I, Complex.conj_I, sub_neg_eq_add]

/-- **Exact Cayley separation identity**: the Euclidean distance between the Cayley disc coordinates
of `z, w ∈ ℍ` equals `sinh (dist z w / 2) / (cosh (dist z I / 2) * cosh (dist w I / 2))`. -/
theorem norm_discCoordinate_I_sub (z w : ℍ) :
    ‖discCoordinate UpperHalfPlane.I z - discCoordinate UpperHalfPlane.I w‖ =
      Real.sinh (dist z w / 2) /
        (Real.cosh (dist z UpperHalfPlane.I / 2) * Real.cosh (dist w UpperHalfPlane.I / 2)) := by
  rw [discCoordinate_I_eq, discCoordinate_I_eq,
    TauCeti.sub_I_div_add_I_sub_sub_I_div_add_I
      (TauCeti.add_I_ne_zero_of_im_nonneg z.im_pos.le)
      (TauCeti.add_I_ne_zero_of_im_nonneg w.im_pos.le)]
  have hsinh : ‖(z : ℂ) - (w : ℂ)‖ =
      2 * √(z.im * w.im) * Real.sinh (dist z w / 2) := by
    have h := UpperHalfPlane.sinh_half_dist z w
    rw [Complex.dist_eq] at h
    have hpos : 0 < 2 * √(z.im * w.im) := by positivity
    rw [h, mul_div_cancel₀ _ hpos.ne']
  have hcosh (u : ℍ) : ‖(u : ℂ) + Complex.I‖ =
      2 * √u.im * Real.cosh (dist u UpperHalfPlane.I / 2) := by
    have h := UpperHalfPlane.cosh_half_dist u UpperHalfPlane.I
    rw [Complex.dist_eq, UpperHalfPlane.coe_I, Complex.conj_I, sub_neg_eq_add,
      UpperHalfPlane.I_im, mul_one] at h
    have hpos : 0 < 2 * √u.im := by positivity
    rw [h, mul_div_cancel₀ _ hpos.ne']
  rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    hsinh, hcosh z, hcosh w, Real.sqrt_mul z.im_pos.le]
  have hz : √z.im ≠ 0 := (Real.sqrt_pos.mpr z.im_pos).ne'
  have hw : √w.im ≠ 0 := (Real.sqrt_pos.mpr w.im_pos).ne'
  have hcz : Real.cosh (dist z UpperHalfPlane.I / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have hcw : Real.cosh (dist w UpperHalfPlane.I / 2) ≠ 0 := (Real.cosh_pos _).ne'
  field_simp

/-- Along the upward imaginary axis, the Cayley disc coordinate is `tanh (t / 2)`. -/
@[simp]
theorem discCoordinate_I_geodesicLine_one (t : ℝ) :
    discCoordinate UpperHalfPlane.I (geodesicLine (1 : PSL(2, ℝ)) t) =
      ((Real.tanh (t / 2) : ℝ) : ℂ) := by
  rw [discCoordinate_I_eq, geodesicLine_one_apply, UpperHalfPlane.coe_mk]
  have he : (⟨0, Real.exp t⟩ : ℂ) = (Real.exp t : ℂ) * Complex.I := by
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
  rw [he]
  have h1 : (Real.exp t : ℂ) * Complex.I - Complex.I = ((Real.exp t - 1 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : (Real.exp t : ℂ) * Complex.I + Complex.I = ((Real.exp t + 1 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, h2, mul_div_mul_right _ _ Complex.I_ne_zero, ← Complex.ofReal_div]
  congr 1
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hpos : 0 < Real.exp (t / 2) := Real.exp_pos _
  have hexp : Real.exp t = Real.exp (t / 2) * Real.exp (t / 2) := by
    rw [← Real.exp_add, add_halves]
  have hneg : Real.exp (-(t / 2)) = (Real.exp (t / 2))⁻¹ := Real.exp_neg _
  rw [hexp, hneg]
  field_simp

/-! ### 2. Complex Möbius Action on the Closed Unit Disc -/

private def discMobiusAlpha (A : SL(2, ℝ)) : ℂ :=
  ⟨(A 0 0 + A 1 1) / 2, (A 0 1 - A 1 0) / 2⟩

private def discMobiusBeta (A : SL(2, ℝ)) : ℂ :=
  ⟨(A 0 0 - A 1 1) / 2, -(A 0 1 + A 1 0) / 2⟩

private def discMobius (A : SL(2, ℝ)) (w : ℂ) : ℂ :=
  (discMobiusAlpha A * w + discMobiusBeta A) /
    (starRingEnd ℂ (discMobiusBeta A) * w + starRingEnd ℂ (discMobiusAlpha A))

private theorem normSq_discMobiusAlpha_sub_beta (A : SL(2, ℝ)) :
    Complex.normSq (discMobiusAlpha A) - Complex.normSq (discMobiusBeta A) = 1 := by
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact A.det_coe
  simp only [discMobiusAlpha, discMobiusBeta, Complex.normSq_apply]
  linear_combination hdet

private theorem norm_discMobiusBeta_lt_alpha (A : SL(2, ℝ)) :
    ‖discMobiusBeta A‖ < ‖discMobiusAlpha A‖ := by
  have h := normSq_discMobiusAlpha_sub_beta A
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (discMobiusAlpha A), norm_nonneg (discMobiusBeta A)]

private theorem discMobius_denom_lower (A : SL(2, ℝ)) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖discMobiusAlpha A‖ - ‖discMobiusBeta A‖ ≤
      ‖starRingEnd ℂ (discMobiusBeta A) * w + starRingEnd ℂ (discMobiusAlpha A)‖ := by
  have h1 := norm_sub_norm_le (starRingEnd ℂ (discMobiusAlpha A))
    (-(starRingEnd ℂ (discMobiusBeta A) * w))
  simp only [sub_neg_eq_add, norm_neg, Complex.norm_conj, norm_mul] at h1
  rw [add_comm] at h1
  linarith [mul_le_of_le_one_right (norm_nonneg (discMobiusBeta A)) hw]

private theorem discMobius_denom_ne_zero (A : SL(2, ℝ)) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    starRingEnd ℂ (discMobiusBeta A) * w + starRingEnd ℂ (discMobiusAlpha A) ≠ 0 :=
  norm_pos_iff.mp ((sub_pos.mpr (norm_discMobiusBeta_lt_alpha A)).trans_le
    (discMobius_denom_lower A hw))

private theorem discMobius_sub_eq (A : SL(2, ℝ)) {w₁ w₂ : ℂ}
    (hw₁ : ‖w₁‖ ≤ 1) (hw₂ : ‖w₂‖ ≤ 1) :
    discMobius A w₁ - discMobius A w₂ =
      (w₁ - w₂) /
        ((starRingEnd ℂ (discMobiusBeta A) * w₁ + starRingEnd ℂ (discMobiusAlpha A)) *
         (starRingEnd ℂ (discMobiusBeta A) * w₂ + starRingEnd ℂ (discMobiusAlpha A))) := by
  rw [discMobius, discMobius,
    div_sub_div _ _ (discMobius_denom_ne_zero A hw₁) (discMobius_denom_ne_zero A hw₂)]
  congr 1
  have h1 : discMobiusAlpha A * starRingEnd ℂ (discMobiusAlpha A) -
      discMobiusBeta A * starRingEnd ℂ (discMobiusBeta A) = 1 := by
    rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_sub,
      normSq_discMobiusAlpha_sub_beta, Complex.ofReal_one]
  linear_combination (w₁ - w₂) * h1

private theorem norm_discMobius_sub_le (A : SL(2, ℝ)) {w₁ w₂ : ℂ}
    (hw₁ : ‖w₁‖ ≤ 1) (hw₂ : ‖w₂‖ ≤ 1) :
    ‖discMobius A w₁ - discMobius A w₂‖ ≤
      (‖discMobiusAlpha A‖ + ‖discMobiusBeta A‖) ^ 2 * ‖w₁ - w₂‖ := by
  rw [discMobius_sub_eq A hw₁ hw₂, norm_div, norm_mul]
  have hgap : (‖discMobiusAlpha A‖ - ‖discMobiusBeta A‖) *
      (‖discMobiusAlpha A‖ + ‖discMobiusBeta A‖) = 1 := by
    have h := normSq_discMobiusAlpha_sub_beta A
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
    nlinarith
  have hpos : 0 < ‖discMobiusAlpha A‖ - ‖discMobiusBeta A‖ :=
    sub_pos.mpr (norm_discMobiusBeta_lt_alpha A)
  have hinv : (‖discMobiusAlpha A‖ - ‖discMobiusBeta A‖)⁻¹ =
      ‖discMobiusAlpha A‖ + ‖discMobiusBeta A‖ :=
    inv_eq_of_mul_eq_one_right hgap
  have hprod : (‖discMobiusAlpha A‖ - ‖discMobiusBeta A‖) ^ 2 ≤
      ‖starRingEnd ℂ (discMobiusBeta A) * w₁ + starRingEnd ℂ (discMobiusAlpha A)‖ *
        ‖starRingEnd ℂ (discMobiusBeta A) * w₂ + starRingEnd ℂ (discMobiusAlpha A)‖ := by
    rw [sq]
    exact mul_le_mul (discMobius_denom_lower A hw₁) (discMobius_denom_lower A hw₂)
      hpos.le (norm_nonneg _)
  rw [div_eq_mul_inv, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [← hinv, inv_pow]
  exact inv_anti₀ (pow_pos hpos 2) hprod

private theorem continuousOn_discMobius (A : SL(2, ℝ)) :
    ContinuousOn (discMobius A) (closedBall (0 : ℂ) 1) := by
  intro w hw
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set K := (‖discMobiusAlpha A‖ + ‖discMobiusBeta A‖) ^ 2 + 1
  have hK : 0 < K := by positivity
  refine ⟨ε / K, div_pos hε hK, fun w' hw' hdist ↦ ?_⟩
  rw [Complex.dist_eq] at hdist ⊢
  have hlip := norm_discMobius_sub_le A (mem_closedBall_zero_iff.mp hw')
    (mem_closedBall_zero_iff.mp hw)
  have hle : (‖discMobiusAlpha A‖ + ‖discMobiusBeta A‖) ^ 2 * ‖w' - w‖ ≤ K * ‖w' - w‖ :=
    mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (norm_nonneg _)
  exact (hlip.trans hle).trans_lt
    ((mul_lt_mul_of_pos_left hdist hK).trans_eq (mul_div_cancel₀ _ hK.ne'))

private theorem discMobius_cayley_formula (A : SL(2, ℝ)) {z : ℂ} (hz : z + Complex.I ≠ 0) :
    discMobius A ((z - Complex.I) / (z + Complex.I)) =
      (((A 0 0 : ℂ) * z + (A 0 1 : ℂ)) - Complex.I * ((A 1 0 : ℂ) * z + (A 1 1 : ℂ))) /
        (((A 0 0 : ℂ) * z + (A 0 1 : ℂ)) + Complex.I * ((A 1 0 : ℂ) * z + (A 1 1 : ℂ))) := by
  have hnum : discMobiusAlpha A * (z - Complex.I) + discMobiusBeta A * (z + Complex.I) =
      ((A 0 0 : ℂ) * z + (A 0 1 : ℂ)) - Complex.I * ((A 1 0 : ℂ) * z + (A 1 1 : ℂ)) := by
    apply Complex.ext <;> simp [discMobiusAlpha, discMobiusBeta] <;> ring
  have hden : starRingEnd ℂ (discMobiusBeta A) * (z - Complex.I) +
      starRingEnd ℂ (discMobiusAlpha A) * (z + Complex.I) =
      ((A 0 0 : ℂ) * z + (A 0 1 : ℂ)) + Complex.I * ((A 1 0 : ℂ) * z + (A 1 1 : ℂ)) := by
    apply Complex.ext <;> simp [discMobiusAlpha, discMobiusBeta] <;> ring
  rw [discMobius, ← hnum, ← hden]
  field_simp

private theorem discMobius_discCoordinate_I (A : SL(2, ℝ)) (z : ℍ) :
    discMobius A (discCoordinate UpperHalfPlane.I z) =
      discCoordinate UpperHalfPlane.I ((A : PSL(2, ℝ)) • z) := by
  rw [discCoordinate_I_eq, discCoordinate_I_eq, UpperHalfPlane.pslMk_smul,
    UpperHalfPlane.coe_specialLinearGroup_apply,
    discMobius_cayley_formula A (TauCeti.add_I_ne_zero_of_im_nonneg z.im_pos.le)]
  have hcz : (A 1 0 : ℂ) * (z : ℂ) + (A 1 1 : ℂ) ≠ 0 := by
    have h := UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ A) z
    simpa [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix,
      Algebra.algebraMap_self] using h
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  have hcz' : (z : ℂ) * (A 1 0 : ℂ) + (A 1 1 : ℂ) ≠ 0 := by rwa [mul_comm]
  field_simp

private theorem discMobius_cayleyBoundary (A : SL(2, ℝ)) (ξ : OnePoint ℝ) :
    discMobius A (cayleyBoundary ξ : ℂ) = (cayleyBoundary ((A : PSL(2, ℝ)) • ξ) : ℂ) := by
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact A.det_coe
  induction ξ using OnePoint.rec with
  | infty =>
    rw [cayleyBoundary_infty, Circle.coe_one, discMobius, mul_one, mul_one]
    have hsum : discMobiusAlpha A + discMobiusBeta A = (A 0 0 : ℂ) - Complex.I * (A 1 0 : ℂ) := by
      apply Complex.ext <;> simp [discMobiusAlpha, discMobiusBeta] <;> ring
    have hcsum : starRingEnd ℂ (discMobiusBeta A) + starRingEnd ℂ (discMobiusAlpha A) =
        (A 0 0 : ℂ) + Complex.I * (A 1 0 : ℂ) := by
      apply Complex.ext <;> simp [discMobiusAlpha, discMobiusBeta] <;> ring
    rw [hsum, hcsum, OnePoint.pslMk_smul, OnePoint.smul_infty_eq_ite]
    simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
    by_cases hc : A 1 0 = 0
    · simp only [hc, ↓reduceIte, cayleyBoundary_infty, Circle.coe_one, Complex.ofReal_zero,
        mul_zero, sub_zero, add_zero]
      have ha : (A 0 0 : ℂ) ≠ 0 := by
        refine Complex.ofReal_ne_zero.mpr fun h0 ↦ ?_
        rw [h0, hc] at hdet; norm_num at hdet
      exact div_self ha
    · simp only [hc, ↓reduceIte, cayleyBoundary_coe, TauCeti.coe_boundaryCayley,
        Complex.ofReal_div]
      have hc' : (A 1 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
      field_simp
  | coe x =>
    rw [cayleyBoundary_coe, TauCeti.coe_boundaryCayley,
      discMobius_cayley_formula A (TauCeti.add_I_ne_zero_of_im_nonneg (by simp)),
      OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
    simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
    by_cases hden : A 1 0 * x + A 1 1 = 0
    · simp only [hden, ↓reduceIte, cayleyBoundary_infty, Circle.coe_one]
      have hdenC : (A 1 0 : ℂ) * (x : ℂ) + (A 1 1 : ℂ) = 0 := by exact_mod_cast hden
      have hnum : (A 0 0 : ℂ) * (x : ℂ) + (A 0 1 : ℂ) ≠ 0 := by
        intro h0
        have h0R : A 0 0 * x + A 0 1 = 0 := by exact_mod_cast h0
        have : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0 := by
          linear_combination A 0 0 * hden - A 1 0 * h0R
        linarith
      rw [hdenC, mul_zero, sub_zero, add_zero, div_self hnum]
    · simp only [hden, ↓reduceIte, cayleyBoundary_coe, TauCeti.coe_boundaryCayley,
        Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul]
      have hdenC : (A 1 0 : ℂ) * (x : ℂ) + (A 1 1 : ℂ) ≠ 0 := by exact_mod_cast hden
      have hdenC' : (x : ℂ) * (A 1 0 : ℂ) + (A 1 1 : ℂ) ≠ 0 := by rwa [mul_comm]
      field_simp

/-- Every `g ∈ PSL(2, ℝ)` acts as a Lipschitz transformation on the ideal boundary in Cayley
coordinates. -/
theorem exists_lipschitz_cayleyBoundary_smul (g : PSL(2, ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ ξ η : OnePoint ℝ,
      ‖(cayleyBoundary (g • ξ) : ℂ) - (cayleyBoundary (g • η) : ℂ)‖ ≤
        K * ‖(cayleyBoundary ξ : ℂ) - (cayleyBoundary η : ℂ)‖ := by
  induction g using QuotientGroup.induction_on with | H A => ?_
  refine ⟨(‖discMobiusAlpha A‖ + ‖discMobiusBeta A‖) ^ 2 + 1, by positivity, fun ξ η ↦ ?_⟩
  rw [← discMobius_cayleyBoundary A ξ, ← discMobius_cayleyBoundary A η]
  have h1 := norm_discMobius_sub_le A (w₁ := (cayleyBoundary ξ : ℂ)) (w₂ := (cayleyBoundary η : ℂ))
    (by simp) (by simp)
  nlinarith [norm_nonneg ((cayleyBoundary ξ : ℂ) - (cayleyBoundary η : ℂ))]

private theorem discMobius_rotation_eq (θ : ℝ) (w : ℂ) :
    discMobius (rotation θ) w = discMobius (rotation θ) 1 * w := by
  have hbeta : discMobiusBeta (rotation θ) = 0 := by
    apply Complex.ext <;> simp [discMobiusBeta]
  simp [discMobius, hbeta]
  ring

/-- Every rotation in `PSL(2, ℝ)` fixing `I` acts as a Euclidean isometry on the ideal circle
in Cayley coordinates. -/
theorem norm_cayleyBoundary_smul_sub_of_smul_I {k : PSL(2, ℝ)}
    (hk : k • UpperHalfPlane.I = UpperHalfPlane.I) (ξ η : OnePoint ℝ) :
    ‖(cayleyBoundary (k • ξ) : ℂ) - (cayleyBoundary (k • η) : ℂ)‖ =
      ‖(cayleyBoundary ξ : ℂ) - (cayleyBoundary η : ℂ)‖ := by
  obtain ⟨θ, rfl⟩ := Matrix.ProjectiveSpecialLinearGroup.exists_rotation_eq_of_smul_I_eq_I hk
  rw [← discMobius_cayleyBoundary (rotation θ) ξ, ← discMobius_cayleyBoundary (rotation θ) η,
    discMobius_rotation_eq θ (cayleyBoundary ξ : ℂ),
    discMobius_rotation_eq θ (cayleyBoundary η : ℂ),
    ← mul_sub, norm_mul, ← Circle.coe_one, ← cayleyBoundary_infty,
    discMobius_cayleyBoundary, Circle.norm_coe, one_mul]

/-- The Möbius action of any `g ∈ PSL(2, ℝ)` on the ideal boundary `OnePoint ℝ` is continuous. -/
theorem continuous_psl_smul_onePoint (g : PSL(2, ℝ)) :
    Continuous (fun ξ : OnePoint ℝ ↦ g • ξ) := by
  induction g using QuotientGroup.induction_on with | H A => ?_
  have hcomp : Continuous (fun ξ : OnePoint ℝ ↦ (cayleyBoundary ((A : PSL(2, ℝ)) • ξ) : ℂ)) := by
    have hfun : (fun ξ : OnePoint ℝ ↦ (cayleyBoundary ((A : PSL(2, ℝ)) • ξ) : ℂ)) =
        discMobius A ∘ (fun ξ : OnePoint ℝ ↦ (cayleyBoundary ξ : ℂ)) := by
      funext ξ; exact (discMobius_cayleyBoundary A ξ).symm
    rw [hfun]
    exact (continuousOn_discMobius A).comp_continuous
      (continuous_subtypeVal.comp cayleyBoundary.continuous)
      fun ξ ↦ mem_closedBall_zero_iff.mpr (by simp)
  have hcirc : Continuous (fun ξ : OnePoint ℝ ↦ cayleyBoundary ((A : PSL(2, ℝ)) • ξ)) :=
    Topology.IsInducing.subtypeVal.continuous_iff.mpr hcomp
  have hinv : (fun ξ : OnePoint ℝ ↦ (A : PSL(2, ℝ)) • ξ) =
      cayleyBoundary.symm ∘ (fun ξ ↦ cayleyBoundary ((A : PSL(2, ℝ)) • ξ)) := by
    funext ξ; simp
  rw [hinv]
  exact cayleyBoundary.symm.continuous.comp hcirc

/-- The `PSL(2, ℝ)` action on `ℍ` extends continuously to the ideal boundary in Cayley
coordinates: if `discCoordinate I (x n) → cayleyBoundary ξ`, then
`discCoordinate I (g • x n) → cayleyBoundary (g • ξ)`. -/
theorem tendsto_discCoordinate_I_smul {ι : Type*} {l : Filter ι} (g : PSL(2, ℝ))
    {x : ι → ℍ} {ξ : OnePoint ℝ}
    (hx : Tendsto (fun i ↦ discCoordinate UpperHalfPlane.I (x i)) l
      (𝓝 (cayleyBoundary ξ : ℂ))) :
    Tendsto (fun i ↦ discCoordinate UpperHalfPlane.I (g • x i)) l
      (𝓝 (cayleyBoundary (g • ξ) : ℂ)) := by
  induction g using QuotientGroup.induction_on with | H A => ?_
  have hcont : ContinuousWithinAt (discMobius A) (closedBall (0 : ℂ) 1) (cayleyBoundary ξ : ℂ) :=
    continuousOn_discMobius A _ (mem_closedBall_zero_iff.mpr (by simp))
  have hx' : Tendsto (fun i ↦ discCoordinate UpperHalfPlane.I (x i)) l
      (𝓝[closedBall (0 : ℂ) 1] (cayleyBoundary ξ : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx
      (Eventually.of_forall fun i ↦
        mem_closedBall_zero_iff.mpr (norm_discCoordinate_lt_one _ _).le)
  have hlim := hcont.tendsto.comp hx'
  rw [discMobius_cayleyBoundary A ξ] at hlim
  exact hlim.congr fun i ↦ discMobius_discCoordinate_I A (x i)

/-- Every geodesic line passing through `I` at parameter `0` is a straight Euclidean diameter in
Cayley coordinates: `discCoordinate I (geodesicLine g t) = cayleyBoundary (g • ∞) * tanh (t/2)`. -/
theorem discCoordinate_I_geodesicLine_of_smul_I {g : PSL(2, ℝ)}
    (hg : g • UpperHalfPlane.I = UpperHalfPlane.I) (t : ℝ) :
    discCoordinate UpperHalfPlane.I (geodesicLine g t) =
      (cayleyBoundary (g • (∞ : OnePoint ℝ)) : ℂ) * ((Real.tanh (t / 2) : ℝ) : ℂ) := by
  obtain ⟨θ, rfl⟩ := Matrix.ProjectiveSpecialLinearGroup.exists_rotation_eq_of_smul_I_eq_I hg
  have hline : geodesicLine (↑(rotation θ) : PSL(2, ℝ)) t =
      (↑(rotation θ) : PSL(2, ℝ)) • geodesicLine (1 : PSL(2, ℝ)) t := by
    rw [smul_geodesicLine, mul_one]
  rw [hline, ← discMobius_discCoordinate_I (rotation θ), discMobius_rotation_eq,
    discCoordinate_I_geodesicLine_one, ← Circle.coe_one, ← cayleyBoundary_infty,
    discMobius_cayleyBoundary]

/-- Along `rayToward I (.inr ξ)`, the Cayley coordinate is `cayleyBoundary ξ * tanh (t / 2)`. -/
@[simp]
theorem discCoordinate_I_rayToward (ξ : OnePoint ℝ) (t : ℝ) :
    discCoordinate UpperHalfPlane.I
        (geodesicLine (UpperHalfPlane.rayToward UpperHalfPlane.I (.inr ξ)) t) =
      (cayleyBoundary ξ : ℂ) * ((Real.tanh (t / 2) : ℝ) : ℂ) := by
  have hg : UpperHalfPlane.rayToward UpperHalfPlane.I (.inr ξ) • UpperHalfPlane.I =
      UpperHalfPlane.I := by
    rw [← geodesicLine_zero, UpperHalfPlane.geodesicLine_rayToward_zero]
  rw [discCoordinate_I_geodesicLine_of_smul_I hg t, UpperHalfPlane.rayToward_inr_smul_infty]

private theorem discMobiusAlpha_dilation (s : ℝ) :
    discMobiusAlpha (dilation s) = (Real.cosh (s / 2) : ℂ) := by
  apply Complex.ext
  · simp only [discMobiusAlpha, Complex.ofReal_re, Real.cosh_eq,
      Matrix.SpecialLinearGroup.coe_dilation, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  · simp only [discMobiusAlpha, Complex.ofReal_im, Matrix.SpecialLinearGroup.coe_dilation,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, sub_self, zero_div]

private theorem discMobiusBeta_dilation (s : ℝ) :
    discMobiusBeta (dilation s) = (Real.sinh (s / 2) : ℂ) := by
  apply Complex.ext
  · simp only [discMobiusBeta, Complex.ofReal_re, Real.sinh_eq,
      Matrix.SpecialLinearGroup.coe_dilation, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  · simp only [discMobiusBeta, Complex.ofReal_im, Matrix.SpecialLinearGroup.coe_dilation,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, add_zero, neg_zero, zero_div]

private theorem norm_dilation_denom_lower {s : ℝ} (hs : 1 ≤ s) {w : ℂ} (hw : ‖w‖ = 1) :
    Real.exp (s / 2) / 3 * ‖w + 1‖ ≤
      ‖starRingEnd ℂ (discMobiusBeta (dilation s)) * w +
        starRingEnd ℂ (discMobiusAlpha (dilation s))‖ := by
  rw [discMobiusAlpha_dilation, discMobiusBeta_dilation, Complex.conj_ofReal, Complex.conj_ofReal]
  have hwsq : w.re ^ 2 + w.im ^ 2 = 1 := by
    have h := Complex.sq_norm w
    rw [hw, one_pow, Complex.normSq_apply] at h
    linarith
  have hw1 : ‖w + 1‖ ^ 2 = 2 * (1 + w.re) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
    linarith
  have hd : ‖(Real.sinh (s / 2) : ℂ) * w + (Real.cosh (s / 2) : ℂ)‖ ^ 2 =
      (Real.cosh (s / 2) - Real.sinh (s / 2)) ^ 2 +
        Real.sinh (s / 2) * Real.cosh (s / 2) * ‖w + 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hw1]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.add_im, Complex.mul_im, add_zero]
    linear_combination Real.sinh (s / 2) ^ 2 * hwsq
  have hshch : Real.exp s / 9 ≤ Real.sinh (s / 2) * Real.cosh (s / 2) := by
    have h2 : Real.sinh (s / 2) * Real.cosh (s / 2) = (Real.exp s - Real.exp (-s)) / 4 := by
      rw [Real.sinh_eq, Real.cosh_eq]
      have h1 : Real.exp (s / 2) * Real.exp (s / 2) = Real.exp s := by
        rw [← Real.exp_add, add_halves]
      have h2 : Real.exp (-(s / 2)) * Real.exp (-(s / 2)) = Real.exp (-s) := by
        rw [← Real.exp_add]; congr 1; ring
      nlinarith
    have he2 : 2 ≤ Real.exp s := by
      calc (2 : ℝ) = 1 + 1 := by norm_num
        _ ≤ Real.exp 1 := Real.add_one_le_exp 1
        _ ≤ Real.exp s := Real.exp_le_exp.mpr hs
    have hneg : Real.exp (-s) ≤ Real.exp s / 4 := by
      rw [Real.exp_neg, le_div_iff₀ (by norm_num : (0 : ℝ) < 4), inv_mul_le_iff₀ (Real.exp_pos s)]
      nlinarith
    linarith
  have hexpsq : (Real.exp (s / 2) / 3 * ‖w + 1‖) ^ 2 ≤
      ‖(Real.sinh (s / 2) : ℂ) * w + (Real.cosh (s / 2) : ℂ)‖ ^ 2 := by
    rw [hd]
    have hexp : Real.exp (s / 2) ^ 2 = Real.exp s := by
      rw [sq, ← Real.exp_add, add_halves]
    nlinarith [sq_nonneg (Real.cosh (s / 2) - Real.sinh (s / 2)), sq_nonneg ‖w + 1‖]
  exact le_of_sq_le_sq hexpsq (norm_nonneg _)

private theorem norm_cayleyBoundary_dilation_sub_one_mul_aux (s : ℝ) :
    Real.exp (-s) * (Real.exp (s / 2) * Real.exp (s / 2)) = 1 := by
  rw [← Real.exp_add, add_halves, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- **Schottky contraction toward `1` for positive dilations**: for `s ≥ 1` and `ξ ∈ OnePoint ℝ`,
`‖cayleyBoundary (dilation s • ξ) - 1‖ * ‖cayleyBoundary ξ + 1‖ ≤ 6 * exp (-s)`. -/
theorem norm_cayleyBoundary_dilation_sub_one_mul {s : ℝ} (hs : 1 ≤ s) (ξ : OnePoint ℝ) :
    ‖(cayleyBoundary (((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) • ξ) : ℂ) - 1‖ *
        ‖(cayleyBoundary ξ : ℂ) + 1‖ ≤ 6 * Real.exp (-s) := by
  have h1 := discMobius_cayleyBoundary (dilation s) ξ
  have hinf := discMobius_cayleyBoundary (dilation s) (∞ : OnePoint ℝ)
  rw [dilation_smul_infty, cayleyBoundary_infty, Circle.coe_one] at hinf
  have hdiff : (cayleyBoundary (((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) • ξ) : ℂ) - 1 =
      discMobius (dilation s) (cayleyBoundary ξ : ℂ) - discMobius (dilation s) 1 := by
    rw [h1, hinf]
  rw [hdiff, discMobius_sub_eq (dilation s) (by simp) (by simp), norm_div, norm_mul]
  have hd_inf : ‖starRingEnd ℂ (discMobiusBeta (dilation s)) * 1 +
      starRingEnd ℂ (discMobiusAlpha (dilation s))‖ = Real.exp (s / 2) := by
    rw [mul_one, discMobiusAlpha_dilation, discMobiusBeta_dilation, Complex.conj_ofReal,
      Complex.conj_ofReal, ← Complex.ofReal_add, Real.sinh_add_cosh, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [hd_inf]
  have hw2 : ‖(cayleyBoundary ξ : ℂ) - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans_eq (by norm_num)
  have hden := norm_dilation_denom_lower hs (Circle.norm_coe (cayleyBoundary ξ))
  set D := ‖starRingEnd ℂ (discMobiusBeta (dilation s)) * (cayleyBoundary ξ : ℂ) +
      starRingEnd ℂ (discMobiusAlpha (dilation s))‖
  have hDpos : 0 < D := norm_pos_iff.mpr (discMobius_denom_ne_zero (dilation s) (by simp))
  rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hDpos (Real.exp_pos _))]
  calc ‖(cayleyBoundary ξ : ℂ) - 1‖ * ‖(cayleyBoundary ξ : ℂ) + 1‖
      ≤ 2 * ‖(cayleyBoundary ξ : ℂ) + 1‖ := mul_le_mul_of_nonneg_right hw2 (norm_nonneg _)
    _ = 6 * Real.exp (-s) * ((Real.exp (s / 2) / 3 * ‖(cayleyBoundary ξ : ℂ) + 1‖) *
          Real.exp (s / 2)) := by
        linear_combination -2 * ‖(cayleyBoundary ξ : ℂ) + 1‖ *
          norm_cayleyBoundary_dilation_sub_one_mul_aux s
    _ ≤ 6 * Real.exp (-s) * (D * Real.exp (s / 2)) := by gcongr

/-- **Schottky Lipschitz contraction for positive dilations**: away from `-1` (the repelling fixed
point `0`), `dilation s` contracts Cayley distances by `9 * exp (-s) / δ ^ 2`. -/
theorem norm_cayleyBoundary_dilation_sub_le {s δ : ℝ} (hs : 1 ≤ s) (hδ : 0 < δ)
    {ξ η : OnePoint ℝ}
    (hξ : δ ≤ ‖(cayleyBoundary ξ : ℂ) + 1‖) (hη : δ ≤ ‖(cayleyBoundary η : ℂ) + 1‖) :
    ‖(cayleyBoundary (((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) • ξ) : ℂ) -
        (cayleyBoundary (((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) • η) : ℂ)‖ ≤
      (9 * Real.exp (-s) / δ ^ 2) * ‖(cayleyBoundary ξ : ℂ) - (cayleyBoundary η : ℂ)‖ := by
  rw [← discMobius_cayleyBoundary (dilation s) ξ, ← discMobius_cayleyBoundary (dilation s) η,
    discMobius_sub_eq (dilation s) (by simp) (by simp), norm_div, norm_mul]
  have h1 := (mul_le_mul_of_nonneg_left hξ (by positivity)).trans
    (norm_dilation_denom_lower hs (Circle.norm_coe (cayleyBoundary ξ)))
  have h2 := (mul_le_mul_of_nonneg_left hη (by positivity)).trans
    (norm_dilation_denom_lower hs (Circle.norm_coe (cayleyBoundary η)))
  have hprod := mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
  rw [← sq] at hprod
  rw [div_eq_mul_inv, mul_comm]
  refine mul_le_mul_of_nonneg_right ((inv_anti₀ (by positivity) hprod).trans_eq ?_) (norm_nonneg _)
  have hexp : Real.exp (s / 2) ^ 2 = Real.exp s := by rw [sq, ← Real.exp_add, add_halves]
  rw [mul_pow, div_pow, hexp, Real.exp_neg]; field_simp; norm_num

/-! ### 3. Orthogonal Geodesic Projection and Discrete Hyperbolic Morse Lemma -/

/-- The orthogonal hyperbolic projection of `z ∈ ℍ` onto the imaginary axis `{w | w.re = 0}`,
sending `z` to `i * ‖z‖`. -/
def imagAxisProj (z : ℍ) : ℍ :=
  UpperHalfPlane.mk ⟨0, ‖(z : ℂ)‖⟩ (norm_pos_iff.mpr (UpperHalfPlane.ne_zero z))

/-- Definitional unfolding of `imagAxisProj`. -/
theorem imagAxisProj_def (z : ℍ) :
    imagAxisProj z =
      UpperHalfPlane.mk ⟨0, ‖(z : ℂ)‖⟩ (norm_pos_iff.mpr (UpperHalfPlane.ne_zero z)) := (rfl)

/-- The real part of `imagAxisProj z` is `0`. -/
@[simp]
theorem imagAxisProj_re (z : ℍ) : (imagAxisProj z).re = 0 := (rfl)

/-- The imaginary part of `imagAxisProj z` is `‖(z : ℂ)‖`. -/
@[simp]
theorem imagAxisProj_im (z : ℍ) : (imagAxisProj z).im = ‖(z : ℂ)‖ := (rfl)

/-- `imagAxisProj z` lies on the imaginary axis `Set.range (geodesicLine 1)`. -/
theorem imagAxisProj_mem_range_one (z : ℍ) :
    imagAxisProj z ∈ Set.range (geodesicLine (1 : PSL(2, ℝ))) := by
  rw [range_geodesicLine_one]
  exact imagAxisProj_re z

/-- `imagAxisProj` fixes every point on the imaginary axis. -/
theorem imagAxisProj_eq_self {z : ℍ} (hz : z.re = 0) : imagAxisProj z = z := by
  apply UpperHalfPlane.ext_re_im
  · exact hz.symm
  · rw [imagAxisProj_im, Complex.norm_eq_sqrt_sq_add_sq]
    simp [hz, Real.sqrt_sq z.im_pos.le]

/-- Exact distance formula to the imaginary axis: `cosh (dist z (imagAxisProj z)) = ‖z‖ / z.im`. -/
theorem cosh_dist_imagAxisProj (z : ℍ) :
    Real.cosh (dist z (imagAxisProj z)) = ‖(z : ℂ)‖ / z.im := by
  rw [UpperHalfPlane.cosh_dist', imagAxisProj_re, imagAxisProj_im, sub_zero]
  have hsq : z.re ^ 2 + z.im ^ 2 = ‖(z : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; ring
  have hnorm : ‖(z : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (UpperHalfPlane.ne_zero z)
  have him : z.im ≠ 0 := z.im_pos.ne'
  calc (z.re ^ 2 + z.im ^ 2 + ‖(z : ℂ)‖ ^ 2) / (2 * z.im * ‖(z : ℂ)‖)
      = (2 * ‖(z : ℂ)‖ ^ 2) / (2 * z.im * ‖(z : ℂ)‖) := by rw [hsq]; ring
    _ = ‖(z : ℂ)‖ / z.im := by field_simp

/-- `imagAxisProj z` is the closest point on the imaginary axis to `z`. -/
theorem dist_imagAxisProj_le (z : ℍ) {w : ℍ} (hw : w.re = 0) :
    dist z (imagAxisProj z) ≤ dist z w := by
  have hcosh : Real.cosh (dist z (imagAxisProj z)) ≤ Real.cosh (dist z w) := by
    rw [cosh_dist_imagAxisProj, UpperHalfPlane.cosh_dist', hw, sub_zero]
    have hsq : z.re ^ 2 + z.im ^ 2 = ‖(z : ℂ)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; ring
    rw [hsq, div_le_div_iff₀ z.im_pos (by positivity)]
    nlinarith [sq_nonneg (‖(z : ℂ)‖ - w.im), z.im_pos]
  simpa only [abs_dist] using Real.cosh_le_cosh.mp hcosh

/-- **Exponential contraction of orthogonal projection onto the imaginary axis**: if both `z₁` and
`z₂` lie at distance at least `R ≥ 0` from the imaginary axis, then
`sinh (dist (π z₁) (π z₂) / 2) ≤ sinh (dist z₁ z₂ / 2) / cosh R`. -/
theorem sinh_half_dist_imagAxisProj_le {z₁ z₂ : ℍ} {R : ℝ} (hR : 0 ≤ R)
    (h₁ : R ≤ dist z₁ (imagAxisProj z₁)) (h₂ : R ≤ dist z₂ (imagAxisProj z₂)) :
    Real.sinh (dist (imagAxisProj z₁) (imagAxisProj z₂) / 2) ≤
      Real.sinh (dist z₁ z₂ / 2) / Real.cosh R := by
  rw [UpperHalfPlane.sinh_half_dist, UpperHalfPlane.sinh_half_dist,
    imagAxisProj_im, imagAxisProj_im]
  have hc (z : ℍ) (hz : R ≤ dist z (imagAxisProj z)) : z.im * Real.cosh R ≤ ‖(z : ℂ)‖ := by
    have h : Real.cosh R ≤ Real.cosh (dist z (imagAxisProj z)) :=
      Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg hR, abs_dist]; exact hz)
    rw [cosh_dist_imagAxisProj, le_div_iff₀ z.im_pos] at h
    linarith
  have hsqrt : √(z₁.im * z₂.im) * Real.cosh R ≤ √(‖(z₁ : ℂ)‖ * ‖(z₂ : ℂ)‖) := by
    have hsq : z₁.im * z₂.im * Real.cosh R ^ 2 ≤ ‖(z₁ : ℂ)‖ * ‖(z₂ : ℂ)‖ := by
      have hm := mul_le_mul (hc z₁ h₁) (hc z₂ h₂) (by positivity) (norm_nonneg _)
      linarith
    calc √(z₁.im * z₂.im) * Real.cosh R
        = √(z₁.im * z₂.im * Real.cosh R ^ 2) := by
            rw [Real.sqrt_mul (mul_nonneg z₁.im_pos.le z₂.im_pos.le) (Real.cosh R ^ 2),
              Real.sqrt_sq (Real.cosh_pos R).le]
      _ ≤ √(‖(z₁ : ℂ)‖ * ‖(z₂ : ℂ)‖) := Real.sqrt_le_sqrt hsq
  have hnum : dist (imagAxisProj z₁ : ℂ) (imagAxisProj z₂ : ℂ) ≤ dist (z₁ : ℂ) (z₂ : ℂ) := by
    rw [Complex.dist_eq, Complex.dist_eq]
    have hsub : (imagAxisProj z₁ : ℂ) - (imagAxisProj z₂ : ℂ) =
        ((‖(z₁ : ℂ)‖ - ‖(z₂ : ℂ)‖ : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [imagAxisProj_def]
    rw [hsub, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    exact abs_norm_sub_norm_le (z₁ : ℂ) (z₂ : ℂ)
  rw [div_div]
  have hden : 0 < 2 * √(z₁.im * z₂.im) * Real.cosh R := by positivity
  exact div_le_div₀ dist_nonneg hnum hden (by linarith)

/-- `imagAxisProj` is 1-Lipschitz on `ℍ`. -/
theorem dist_imagAxisProj_le_dist (z₁ z₂ : ℍ) :
    dist (imagAxisProj z₁) (imagAxisProj z₂) ≤ dist z₁ z₂ := by
  have h := sinh_half_dist_imagAxisProj_le (z₁ := z₁) (z₂ := z₂) le_rfl dist_nonneg dist_nonneg
  rw [Real.cosh_zero, div_one] at h
  have h2 := Real.sinh_le_sinh.mp h
  linarith

/-- Orthogonal hyperbolic projection onto any geodesic line `geodesicLine g`. -/
def geodesicProj (g : PSL(2, ℝ)) (z : ℍ) : ℍ :=
  g • imagAxisProj (g⁻¹ • z)

/-- Definitional unfolding of `geodesicProj`. -/
theorem geodesicProj_def (g : PSL(2, ℝ)) (z : ℍ) :
    geodesicProj g z = g • imagAxisProj (g⁻¹ • z) := (rfl)

/-- `geodesicProj g z` lies on `geodesicLine g`. -/
theorem geodesicProj_mem_range (g : PSL(2, ℝ)) (z : ℍ) :
    geodesicProj g z ∈ Set.range (geodesicLine g) := by
  rw [geodesicProj_def, mem_range_geodesicLine_iff, inv_smul_smul, imagAxisProj_re]

/-- `geodesicProj g` fixes every point on `geodesicLine g`. -/
theorem geodesicProj_eq_self {g : PSL(2, ℝ)} {z : ℍ} (hz : z ∈ Set.range (geodesicLine g)) :
    geodesicProj g z = z := by
  rw [geodesicProj_def, imagAxisProj_eq_self ((mem_range_geodesicLine_iff g z).mp hz),
    smul_inv_smul]

/-- `geodesicProj g z` is the closest point of `geodesicLine g` to `z`. -/
theorem dist_geodesicProj_le (g : PSL(2, ℝ)) (z : ℍ) {w : ℍ}
    (hw : w ∈ Set.range (geodesicLine g)) :
    dist z (geodesicProj g z) ≤ dist z w := by
  rw [geodesicProj_def, ← (isometry_smul ℍ g⁻¹).dist_eq, inv_smul_smul,
    ← (isometry_smul ℍ g⁻¹).dist_eq z w]
  exact dist_imagAxisProj_le (g⁻¹ • z) ((mem_range_geodesicLine_iff g w).mp hw)

/-- `geodesicProj g` is 1-Lipschitz on `ℍ`. -/
theorem dist_geodesicProj_le_dist (g : PSL(2, ℝ)) (z₁ z₂ : ℍ) :
    dist (geodesicProj g z₁) (geodesicProj g z₂) ≤ dist z₁ z₂ := by
  rw [geodesicProj_def, geodesicProj_def, (isometry_smul ℍ g).dist_eq]
  simpa only [(isometry_smul ℍ g⁻¹).dist_eq] using dist_imagAxisProj_le_dist (g⁻¹ • z₁) (g⁻¹ • z₂)

/-- **Exponential contraction of orthogonal projection onto any geodesic line**: if `z₁, z₂` lie at
distance at least `R ≥ 0` from `geodesicLine g`, then
`dist (geodesicProj g z₁) (geodesicProj g z₂) ≤ 2 * sinh (dist z₁ z₂ / 2) / cosh R`. -/
theorem dist_geodesicProj_le_contraction (g : PSL(2, ℝ)) {z₁ z₂ : ℍ} {R : ℝ} (hR : 0 ≤ R)
    (h₁ : R ≤ dist z₁ (geodesicProj g z₁)) (h₂ : R ≤ dist z₂ (geodesicProj g z₂)) :
    dist (geodesicProj g z₁) (geodesicProj g z₂) ≤
      2 * Real.sinh (dist z₁ z₂ / 2) / Real.cosh R := by
  have h₁' : R ≤ dist (g⁻¹ • z₁) (imagAxisProj (g⁻¹ • z₁)) := by
    rw [geodesicProj_def, ← (isometry_smul ℍ g⁻¹).dist_eq, inv_smul_smul] at h₁; exact h₁
  have h₂' : R ≤ dist (g⁻¹ • z₂) (imagAxisProj (g⁻¹ • z₂)) := by
    rw [geodesicProj_def, ← (isometry_smul ℍ g⁻¹).dist_eq, inv_smul_smul] at h₂; exact h₂
  have hsinh := sinh_half_dist_imagAxisProj_le hR h₁' h₂'
  rw [(isometry_smul ℍ g⁻¹).dist_eq] at hsinh
  have hself : dist (geodesicProj g z₁) (geodesicProj g z₂) / 2 ≤
      Real.sinh (dist (geodesicProj g z₁) (geodesicProj g z₂) / 2) :=
    Real.self_le_sinh_iff.mpr (by positivity)
  rw [geodesicProj_def, geodesicProj_def, (isometry_smul ℍ g).dist_eq] at hself ⊢
  rw [mul_div_assoc]
  linarith

private lemma dist_le_mul_of_step {X : Type*} [PseudoMetricSpace X] (f : ℕ → X) (c : ℝ)
    {p m : ℕ} (hstep : ∀ i < m, dist (f (p + i)) (f (p + i + 1)) ≤ c) :
    dist (f p) (f (p + m)) ≤ m * c := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hprev := ih fun i hi ↦ hstep i (Nat.lt_succ_of_lt hi)
    have hlast := hstep m (Nat.lt_succ_self m)
    have htri := dist_triangle (f p) (f (p + m)) (f (p + m + 1))
    rw [← Nat.add_assoc]
    push_cast
    linarith

/-- Explicit Morse neighborhood radius `R₀(L, C)` at which orthogonal projection onto a geodesic
contracts `(L + C)`-steps to at most `1 / (2 L)`. -/
def morseThreshold (L C : ℝ) : ℝ :=
  max 0 (Real.log (8 * L * Real.sinh ((L + C) / 2) + 1))

/-- Explicit Morse stability constant bounding the distance from a discrete `(L, C)`-quasi-geodesic
segment in `ℍ` to the geodesic joining its endpoints. -/
def morseConstant (L C : ℝ) : ℝ :=
  morseThreshold L C + C + 2 * L ^ 2 * (2 * morseThreshold L C + 2 * L + 3 * C)

/-- Definitional unfolding of `morseThreshold`. -/
theorem morseThreshold_def (L C : ℝ) :
    morseThreshold L C = max 0 (Real.log (8 * L * Real.sinh ((L + C) / 2) + 1)) := (rfl)

/-- Definitional unfolding of `morseConstant`. -/
theorem morseConstant_def (L C : ℝ) :
    morseConstant L C =
      morseThreshold L C + C + 2 * L ^ 2 * (2 * morseThreshold L C + 2 * L + 3 * C) := (rfl)

private lemma exp_div_two_le_cosh (x : ℝ) : Real.exp x / 2 ≤ Real.cosh x := by
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-x)]

/-- **Discrete Hyperbolic Morse Lemma**: every finite discrete `(L, C)`-quasi-geodesic sequence
`x : ℕ → ℍ` whose endpoints `x 0` and `x N` lie on `geodesicLine g` stays within hyperbolic
distance `morseConstant L C` of `geodesicLine g`. -/
theorem dist_geodesicProj_le_morseConstant {L C : ℝ} (hL : 1 ≤ L) (hC : 0 ≤ C)
    (g : PSL(2, ℝ)) (x : ℕ → ℍ) {N : ℕ}
    (h0 : x 0 ∈ Set.range (geodesicLine g)) (hN : x N ∈ Set.range (geodesicLine g))
    (hqg : ∀ i ≤ N, ∀ j ≤ N,
      L⁻¹ * |(i : ℝ) - j| - C ≤ dist (x i) (x j) ∧
        dist (x i) (x j) ≤ L * |(i : ℝ) - j| + C) :
    ∀ k ≤ N, dist (x k) (geodesicProj g (x k)) ≤ morseConstant L C := by
  classical
  set R₀ := morseThreshold L C
  have hR₀_nonneg : 0 ≤ R₀ := le_max_left _ _
  have hLpos : 0 < L := by linarith
  have hsinh_nonneg : 0 ≤ Real.sinh ((L + C) / 2) :=
    Real.sinh_nonneg_iff.mpr (by positivity)
  have hR₀_contract : 2 * Real.sinh ((L + C) / 2) / Real.cosh R₀ ≤ 1 / (2 * L) := by
    have hlog : Real.log (8 * L * Real.sinh ((L + C) / 2) + 1) ≤ R₀ := le_max_right _ _
    have harg : 0 < 8 * L * Real.sinh ((L + C) / 2) + 1 := by positivity
    have hexp : 8 * L * Real.sinh ((L + C) / 2) + 1 ≤ Real.exp R₀ := by
      simpa only [Real.exp_log harg] using Real.exp_le_exp.mpr hlog
    have hcosh : 4 * L * Real.sinh ((L + C) / 2) < Real.cosh R₀ := by
      linarith [exp_div_two_le_cosh R₀]
    rw [div_le_div_iff₀ (Real.cosh_pos R₀) (by positivity)]
    linarith
  have hmc_ge : R₀ ≤ morseConstant L C := by
    rw [morseConstant_def]
    nlinarith [sq_nonneg L]
  intro k hkN
  by_cases hle : dist (x k) (geodesicProj g (x k)) ≤ R₀
  · exact hle.trans hmc_ge
  · push Not at hle
    have hd0 : dist (x 0) (geodesicProj g (x 0)) ≤ R₀ := by
      rw [geodesicProj_eq_self h0, dist_self]; exact hR₀_nonneg
    have hdN : dist (x N) (geodesicProj g (x N)) ≤ R₀ := by
      rw [geodesicProj_eq_self hN, dist_self]; exact hR₀_nonneg
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by subst hk0; linarith
    have hk_lt : k < N := lt_of_le_of_ne hkN fun hkEq ↦ by subst hkEq; linarith
    set Sleft := (Finset.range k).filter (fun i ↦ dist (x i) (geodesicProj g (x i)) ≤ R₀)
    have h0left : 0 ∈ Sleft := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_pos, hd0⟩
    set a := Sleft.max' ⟨0, h0left⟩
    have ha_mem := Finset.max'_mem Sleft ⟨0, h0left⟩
    have ha_lt : a < k := Finset.mem_range.mp (Finset.mem_filter.mp ha_mem).1
    have hda : dist (x a) (geodesicProj g (x a)) ≤ R₀ := (Finset.mem_filter.mp ha_mem).2
    set Sright := (Finset.Ioc k N).filter (fun i ↦ dist (x i) (geodesicProj g (x i)) ≤ R₀)
    have hNright : N ∈ Sright :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hk_lt, le_rfl⟩, hdN⟩
    set b := Sright.min' ⟨N, hNright⟩
    have hb_mem := Finset.min'_mem Sright ⟨N, hNright⟩
    have hb_gt : k < b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hb_mem).1).1
    have hbN : b ≤ N := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hb_mem).1).2
    have hdb : dist (x b) (geodesicProj g (x b)) ≤ R₀ := (Finset.mem_filter.mp hb_mem).2
    have hgt : ∀ j, a < j → j < b → R₀ < dist (x j) (geodesicProj g (x j)) := by
      intro j haj hjb
      rcases lt_trichotomy j k with hjk | rfl | hkj
      · by_contra hle'
        push Not at hle'
        exact haj.not_ge (Finset.le_max' Sleft j
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjk, hle'⟩))
      · exact hle
      · by_contra hle'
        push Not at hle'
        exact hjb.not_ge (Finset.min'_le Sright j
          (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hkj, hjb.le.trans hbN⟩, hle'⟩))
    have hstep_dist : ∀ j, j + 1 ≤ N → dist (x j) (x (j + 1)) ≤ L + C := by
      intro j hjN
      have h := (hqg j (Nat.le_of_succ_le hjN) (j + 1) hjN).2
      have habs : |(j : ℝ) - ((j + 1 : ℕ) : ℝ)| = 1 := by
        push_cast; rw [show (j : ℝ) - ((j : ℝ) + 1) = -1 by ring, abs_neg, abs_one]
      rw [habs, mul_one] at h; exact h
    set m := (b - 1) - (a + 1)
    have hpm : a + 1 + m = b - 1 := by omega
    have hinner : dist (geodesicProj g (x (a + 1))) (geodesicProj g (x (b - 1))) ≤
        (m : ℝ) * (1 / (2 * L)) := by
      rw [← hpm]
      refine dist_le_mul_of_step (fun i ↦ geodesicProj g (x i)) (1 / (2 * L)) fun i hi ↦ ?_
      have hcontr := dist_geodesicProj_le_contraction g hR₀_nonneg
        (hgt (a + 1 + i) (by omega) (by omega)).le
        (hgt (a + 1 + i + 1) (by omega) (by omega)).le
      have hsinh_le : Real.sinh (dist (x (a + 1 + i)) (x (a + 1 + i + 1)) / 2) ≤
          Real.sinh ((L + C) / 2) :=
        Real.sinh_le_sinh.mpr (by linarith [hstep_dist (a + 1 + i) (by omega)])
      have hdiv : 2 * Real.sinh (dist (x (a + 1 + i)) (x (a + 1 + i + 1)) / 2) / Real.cosh R₀ ≤
          2 * Real.sinh ((L + C) / 2) / Real.cosh R₀ :=
        div_le_div_of_nonneg_right (by linarith) (Real.cosh_pos R₀).le
      exact hcontr.trans (hdiv.trans hR₀_contract)
    have hleft_step : dist (geodesicProj g (x a)) (geodesicProj g (x (a + 1))) ≤ L + C :=
      (dist_geodesicProj_le_dist g _ _).trans (hstep_dist a (by omega))
    have hright_step : dist (geodesicProj g (x (b - 1))) (geodesicProj g (x b)) ≤ L + C := by
      have := (dist_geodesicProj_le_dist g (x (b - 1)) (x (b - 1 + 1))).trans
        (hstep_dist (b - 1) (by omega))
      rwa [show b - 1 + 1 = b by omega] at this
    have hm_le : (m : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
      linarith [show (m : ℝ) + (a : ℝ) ≤ (b : ℝ) by exact_mod_cast (show m + a ≤ b by omega)]
    have hproj_ab : dist (geodesicProj g (x a)) (geodesicProj g (x b)) ≤
        2 * (L + C) + ((b : ℝ) - (a : ℝ)) / (2 * L) := by
      have ht1 := dist_triangle4 (geodesicProj g (x a)) (geodesicProj g (x (a + 1)))
        (geodesicProj g (x (b - 1))) (geodesicProj g (x b))
      have hm_mul : (m : ℝ) * (1 / (2 * L)) ≤ ((b : ℝ) - (a : ℝ)) / (2 * L) := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right hm_le (by positivity)
      linarith
    have hdist_ab_hi : dist (x a) (x b) ≤
        2 * R₀ + 2 * (L + C) + ((b : ℝ) - (a : ℝ)) / (2 * L) := by
      have ht := dist_triangle4 (x a) (geodesicProj g (x a)) (geodesicProj g (x b)) (x b)
      rw [dist_comm (geodesicProj g (x b)) (x b)] at ht; linarith
    have hdist_ab_lo : L⁻¹ * ((b : ℝ) - (a : ℝ)) - C ≤ dist (x a) (x b) := by
      have h := (hqg a (by omega) b hbN).1
      have hab : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast (ha_lt.trans hb_gt).le
      rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)] at h
    have hba_bound : (b : ℝ) - (a : ℝ) ≤ 2 * L * (2 * R₀ + 2 * L + 3 * C) := by
      have hlinv : L⁻¹ * ((b : ℝ) - (a : ℝ)) = 2 * (((b : ℝ) - (a : ℝ)) / (2 * L)) := by field_simp
      have hdiff : ((b : ℝ) - (a : ℝ)) / (2 * L) ≤ 2 * R₀ + 2 * L + 3 * C := by linarith
      exact (div_le_iff₀ (by positivity)).mp hdiff |>.trans_eq (by ring)
    have hka_le : (k : ℝ) - (a : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
      linarith [show (k : ℝ) ≤ (b : ℝ) by exact_mod_cast hb_gt.le]
    have hdist_ka : dist (x k) (x a) ≤ L * ((b : ℝ) - (a : ℝ)) + C := by
      have h := (hqg k hkN a (by omega)).2
      have hka0 : 0 ≤ (k : ℝ) - (a : ℝ) := by
        linarith [show (a : ℝ) ≤ (k : ℝ) by exact_mod_cast ha_lt.le]
      rw [abs_of_nonneg hka0] at h; exact h.trans (by nlinarith)
    have hdk := dist_geodesicProj_le g (x k) (geodesicProj_mem_range g (x a))
    have htri := dist_triangle (x k) (x a) (geodesicProj g (x a))
    rw [morseConstant_def]; nlinarith

/-! ### 4. Boundary Convergence and Infinite-Ray Morse Stability -/

/-- A discrete `(L, C)`-quasi-geodesic ray `x : ℕ → ℍ` has exponentially decaying Cayley step
lengths, hence converges in `ℂ` to a unique point on `Circle` with an explicit geometric tail
bound. -/
theorem exists_tendsto_discCoordinate_I_of_quasiGeodesicRay {L C : ℝ} (hL : 1 ≤ L) (hC : 0 ≤ C)
    {x : ℕ → ℍ}
    (hx : ∀ m n : ℕ, L⁻¹ * |(m : ℝ) - n| - C ≤ dist (x m) (x n) ∧
      dist (x m) (x n) ≤ L * |(m : ℝ) - n| + C) :
    ∃ ξ : OnePoint ℝ,
      Tendsto (fun n : ℕ ↦ discCoordinate UpperHalfPlane.I (x n)) atTop
        (𝓝 (cayleyBoundary ξ : ℂ)) ∧
      ∀ n : ℕ, ‖discCoordinate UpperHalfPlane.I (x n) - (cayleyBoundary ξ : ℂ)‖ ≤
        (2 * Real.sinh ((L + C) / 2) * Real.exp ((C + dist (x 0) UpperHalfPlane.I) / 2)) *
          (Real.exp (-(L⁻¹ / 2))) ^ n / (1 - Real.exp (-(L⁻¹ / 2))) := by
  have hLpos : 0 < L := by linarith
  set B₀ := C + dist (x 0) UpperHalfPlane.I
  set A := 2 * Real.sinh ((L + C) / 2) * Real.exp (B₀ / 2)
  set q := Real.exp (-(L⁻¹ / 2))
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by linarith [inv_pos.mpr hLpos])
  have hdist_lo : ∀ n : ℕ, L⁻¹ * (n : ℝ) - B₀ ≤ dist (x n) UpperHalfPlane.I := by
    intro n
    have h := (hx n 0).1
    simp only [Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at h
    have htri := dist_triangle (x n) UpperHalfPlane.I (x 0)
    rw [dist_comm UpperHalfPlane.I (x 0)] at htri
    linarith
  have hstep : ∀ n : ℕ,
      dist (discCoordinate UpperHalfPlane.I (x n))
        (discCoordinate UpperHalfPlane.I (x (n + 1))) ≤ A * q ^ n := by
    intro n
    rw [Complex.dist_eq, norm_discCoordinate_I_sub]
    have hdn : dist (x n) (x (n + 1)) ≤ L + C := by
      have h := (hx n (n + 1)).2
      have habs : |(n : ℝ) - ((n + 1 : ℕ) : ℝ)| = 1 := by
        push_cast; rw [show (n : ℝ) - ((n : ℝ) + 1) = -1 by ring, abs_neg, abs_one]
      rw [habs, mul_one] at h; exact h
    have hnum : Real.sinh (dist (x n) (x (n + 1)) / 2) ≤ Real.sinh ((L + C) / 2) :=
      Real.sinh_le_sinh.mpr (by linarith)
    have hcosh1 : Real.exp ((L⁻¹ * (n : ℝ) - B₀) / 2) / 2 ≤
        Real.cosh (dist (x n) UpperHalfPlane.I / 2) :=
      (div_le_div_of_nonneg_right
        (Real.exp_le_exp.mpr (by linarith [hdist_lo n])) zero_le_two).trans
        (exp_div_two_le_cosh _)
    have hcosh2 : 1 ≤ Real.cosh (dist (x (n + 1)) UpperHalfPlane.I / 2) := Real.one_le_cosh _
    have hden_lo : Real.exp ((L⁻¹ * (n : ℝ) - B₀) / 2) / 2 ≤
        Real.cosh (dist (x n) UpperHalfPlane.I / 2) *
          Real.cosh (dist (x (n + 1)) UpperHalfPlane.I / 2) := by
      nlinarith [Real.exp_pos ((L⁻¹ * (n : ℝ) - B₀) / 2)]
    have hdiv := div_le_div₀ (Real.sinh_nonneg_iff.mpr (by positivity)) hnum
      (by positivity : 0 < Real.exp ((L⁻¹ * (n : ℝ) - B₀) / 2) / 2) hden_lo
    refine hdiv.trans_eq ?_
    dsimp [A, q]
    rw [← Real.exp_natCast_mul, div_div_eq_mul_div, div_eq_mul_inv, ← Real.exp_neg]
    have hmul : Real.exp (-((L⁻¹ * (n : ℝ) - B₀) / 2)) =
        Real.exp (B₀ / 2) * Real.exp ((n : ℝ) * -(L⁻¹ / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hmul]; ring
  have hcauchy : CauchySeq (fun n : ℕ ↦ discCoordinate UpperHalfPlane.I (x n)) :=
    cauchySeq_of_le_geometric q A hq_lt hstep
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hdist_top : Tendsto (fun n : ℕ ↦ dist (x n) UpperHalfPlane.I) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨⌈L * (max M 0 + B₀)⌉₊, fun n hn ↦ ?_⟩
    have hn' : L * (max M 0 + B₀) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have hmul := mul_le_mul_of_nonneg_left hn' (inv_nonneg.mpr hLpos.le)
    rw [inv_mul_cancel_left₀ hLpos.ne'] at hmul; linarith [hdist_lo n, le_max_left M 0]
  have hnorm_lim : Tendsto (fun n : ℕ ↦ ‖discCoordinate UpperHalfPlane.I (x n)‖) atTop (𝓝 1) :=
    (Real.tendsto_tanh_atTop.comp (hdist_top.atTop_div_const zero_lt_two)).congr
      fun n ↦ (UpperHalfPlane.norm_discCoordinate UpperHalfPlane.I (x n)).symm
  set u : Circle := ⟨w, mem_sphere_zero_iff_norm.mpr (tendsto_nhds_unique hw.norm hnorm_lim)⟩
  refine ⟨cayleyBoundary.symm u, by rw [Homeomorph.apply_symm_apply]; exact hw, fun n ↦ ?_⟩
  rw [Homeomorph.apply_symm_apply]
  simpa only [u, Complex.dist_eq] using dist_le_of_le_geometric_of_tendsto q A hq_lt hstep hw n

/-- Infinite-ray Morse stability: every discrete `(L, C)`-quasi-geodesic ray `x : ℕ → ℍ`
converging to `ξ ∈ OnePoint ℝ` stays within bounded distance of `rayToward I (.inr ξ)` at
parameters tending to `+∞`. -/
theorem exists_rayToward_approx_of_quasiGeodesicRay {L C : ℝ} (hL : 1 ≤ L) (hC : 0 ≤ C)
    {x : ℕ → ℍ} {ξ : OnePoint ℝ}
    (hx : ∀ m n : ℕ, L⁻¹ * |(m : ℝ) - n| - C ≤ dist (x m) (x n) ∧
      dist (x m) (x n) ≤ L * |(m : ℝ) - n| + C)
    (hlim : Tendsto (fun n : ℕ ↦ discCoordinate UpperHalfPlane.I (x n)) atTop
      (𝓝 (cayleyBoundary ξ : ℂ))) :
    ∃ (B : ℝ) (m : ℕ → ℕ), 0 ≤ B ∧ Tendsto m atTop atTop ∧
      ∀ᶠ k in atTop,
        dist (x k) (geodesicLine (UpperHalfPlane.rayToward UpperHalfPlane.I (.inr ξ)) (m k : ℝ)) ≤
          B := by
  classical
  have hLpos : 0 < L := by linarith
  let x' : ℕ → ℍ := fun n ↦ match n with | 0 => UpperHalfPlane.I | n + 1 => x n
  set C' := C + L + dist (x 0) UpperHalfPlane.I
  have hC' : 0 ≤ C' := by positivity
  have hx' : ∀ i j : ℕ, L⁻¹ * |(i : ℝ) - j| - C' ≤ dist (x' i) (x' j) ∧
      dist (x' i) (x' j) ≤ L * |(i : ℝ) - j| + C' := by
    have hx'0 : ∀ n : ℕ, L⁻¹ * (n + 1 : ℝ) - C' ≤ dist UpperHalfPlane.I (x n) ∧
        dist UpperHalfPlane.I (x n) ≤ L * (n + 1 : ℝ) + C' := by
      intro n
      have h := hx n 0
      simp only [Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at h
      have htri1 := dist_triangle (x n) UpperHalfPlane.I (x 0)
      have htri2 := dist_triangle UpperHalfPlane.I (x 0) (x n)
      rw [dist_comm (x n) UpperHalfPlane.I] at htri1
      rw [dist_comm (x 0) (x n)] at htri2
      have hinv_le : L⁻¹ ≤ L := (inv_le_one_of_one_le₀ hL).trans hL
      constructor <;> nlinarith [dist_comm UpperHalfPlane.I (x 0)]
    intro i j
    have hCle : C ≤ C' := by dsimp [C']; linarith [dist_nonneg (x := x 0) (y := UpperHalfPlane.I)]
    cases i with
    | zero =>
      cases j with
      | zero =>
        simp only [Nat.cast_zero, sub_self, abs_zero, mul_zero, zero_sub, dist_self,
          Left.neg_nonpos_iff, zero_add, and_self, hC']
      | succ j =>
        have habs : |((0 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)| = (j : ℝ) + 1 := by
          rw [Nat.cast_zero, abs_sub_comm, sub_zero, Nat.cast_add, Nat.cast_one,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)]
        dsimp only [x']
        rw [habs]
        exact hx'0 j
    | succ i =>
      cases j with
      | zero =>
        have habs : |((i + 1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)| = (i : ℝ) + 1 := by
          rw [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ (i : ℝ) + 1)]
        dsimp only [x']
        rw [habs, dist_comm]
        exact hx'0 i
      | succ j =>
        have h := hx i j
        have habs : |((i + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)| = |(i : ℝ) - (j : ℝ)| := by
          push_cast; ring_nf
        dsimp only [x']
        rw [habs]
        exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hdist_top : Tendsto (fun N : ℕ ↦ dist UpperHalfPlane.I (x N)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨⌈L * (max M 0 + C')⌉₊, fun N hN ↦ ?_⟩
    have hN' : L * (max M 0 + C') ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
    have hmul := mul_le_mul_of_nonneg_left hN' (inv_nonneg.mpr hLpos.le)
    rw [inv_mul_cancel_left₀ hLpos.ne'] at hmul
    have hlo := (hx' (N + 1) 0).1
    simp only [x', Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1), dist_comm] at hlo
    have hinv_pos : 0 < L⁻¹ := inv_pos.mpr hLpos
    linarith [le_max_left M 0]
  let gN : ℕ → PSL(2, ℝ) := fun N ↦ geodesicBetween UpperHalfPlane.I (x N)
  have hu_lim : Tendsto (fun N : ℕ ↦ (cayleyBoundary (gN N • (∞ : OnePoint ℝ)) : ℂ)) atTop
      (𝓝 (cayleyBoundary ξ : ℂ)) := by
    have htanh_lim :
        Tendsto (fun N : ℕ ↦ ((Real.tanh (dist UpperHalfPlane.I (x N) / 2) : ℝ) : ℂ))
          atTop (𝓝 (1 : ℂ)) := by
      simpa only [Function.comp_def, Complex.ofReal_one] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp
          (Real.tendsto_tanh_atTop.comp (hdist_top.atTop_div_const zero_lt_two))
    have hdiv := hlim.div htanh_lim one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hdist_top.eventually_gt_atTop 0] with N hN
    dsimp only [Pi.div_apply]
    have hsmul : gN N • UpperHalfPlane.I = UpperHalfPlane.I := by
      rw [← geodesicLine_zero, geodesicLine_geodesicBetween_zero]
    have hdisc := discCoordinate_I_geodesicLine_of_smul_I hsmul (dist UpperHalfPlane.I (x N))
    rw [geodesicLine_geodesicBetween_dist] at hdisc
    have htpos : Real.tanh (dist UpperHalfPlane.I (x N) / 2) ≠ 0 :=
      (show (0 : ℝ) < Real.tanh (dist UpperHalfPlane.I (x N) / 2) by
        rw [← Real.tanh_zero]; exact Real.tanh_strictMono (half_pos hN)).ne'
    rw [hdisc, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr htpos)]
  set B₀ := morseConstant L C'
  have hB₀ : 0 ≤ B₀ := by
    dsimp [B₀]; rw [morseConstant_def]
    have : 0 ≤ morseThreshold L C' := le_max_left _ _
    nlinarith [sq_nonneg L]
  have hex_t : ∀ k : ℕ, ∃ t : ℝ,
      dist (x k) (geodesicLine (rayToward UpperHalfPlane.I (.inr ξ)) t) ≤ B₀ + 1 := by
    intro k
    set Mk := dist (x k) UpperHalfPlane.I + B₀
    have hMk : 0 ≤ Mk := by positivity
    have hε : 0 < Real.sinh (1 / 2) / Real.cosh (Mk / 2) ^ 2 := by
      have : 0 < Real.sinh (1 / 2) := Real.sinh_pos_iff.mpr (by norm_num)
      positivity
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hu_lim _ hε
    set N := max (k + 1) N₁
    have hN_gt : k < N := lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_left _ _)
    have hmorse := dist_geodesicProj_le_morseConstant hL hC' (gN N) x' (N := N + 1)
      ⟨0, geodesicLine_geodesicBetween_zero _ _⟩
      ⟨dist UpperHalfPlane.I (x N), geodesicLine_geodesicBetween_dist _ _⟩
      (fun i _ j _ ↦ hx' i j) (k + 1) (Nat.succ_le_succ hN_gt.le)
    obtain ⟨t, ht⟩ := geodesicProj_mem_range (gN N) (x k)
    set w1 := geodesicLine (gN N) t
    set w2 := geodesicLine (UpperHalfPlane.rayToward UpperHalfPlane.I (.inr ξ)) t
    have hdist_xk : dist (x k) w1 ≤ B₀ := by rw [ht]; exact hmorse
    have hdw1 : dist w1 UpperHalfPlane.I = |t| := by
      rw [← geodesicLine_geodesicBetween_zero UpperHalfPlane.I (x N), dist_geodesicLine, sub_zero]
    have hdw2 : dist w2 UpperHalfPlane.I = |t| := by
      rw [← UpperHalfPlane.geodesicLine_rayToward_zero UpperHalfPlane.I (.inr ξ),
        dist_geodesicLine, sub_zero]
    have ht_le : |t| ≤ Mk := by
      have htri := dist_triangle w1 (x k) UpperHalfPlane.I
      rw [dist_comm w1 (x k)] at htri; linarith
    have hsmulN : gN N • UpperHalfPlane.I = UpperHalfPlane.I := by
      rw [← geodesicLine_zero, geodesicLine_geodesicBetween_zero]
    have hdiff : ‖discCoordinate UpperHalfPlane.I w1 - discCoordinate UpperHalfPlane.I w2‖ ≤
        ‖(cayleyBoundary (gN N • (∞ : OnePoint ℝ)) : ℂ) - (cayleyBoundary ξ : ℂ)‖ := by
      rw [discCoordinate_I_geodesicLine_of_smul_I hsmulN t, discCoordinate_I_rayToward,
        ← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (abs_le.mpr ⟨(Real.neg_one_lt_tanh _).le, (Real.tanh_lt_one _).le⟩)
    have hsinh_w : Real.sinh (dist w1 w2 / 2) ≤ Real.sinh (1 / 2) := by
      have hsep := norm_discCoordinate_I_sub w1 w2
      rw [hdw1, hdw2] at hsep
      have hpos : 0 < Real.cosh (|t| / 2) * Real.cosh (|t| / 2) := by positivity
      rw [← (eq_div_iff hpos.ne').mp hsep]
      have hc_le : Real.cosh (|t| / 2) ≤ Real.cosh (Mk / 2) :=
        Real.cosh_le_cosh.mpr <| by
          rw [abs_of_nonneg (div_nonneg (abs_nonneg t) zero_le_two),
            abs_of_nonneg (div_nonneg hMk zero_le_two)]; linarith
      have hprod : Real.cosh (|t| / 2) * Real.cosh (|t| / 2) ≤ Real.cosh (Mk / 2) ^ 2 := by
        rw [sq]; exact mul_le_mul hc_le hc_le (Real.cosh_pos _).le (Real.cosh_pos _).le
      have hu_lt : ‖(cayleyBoundary (gN N • (∞ : OnePoint ℝ)) : ℂ) - (cayleyBoundary ξ : ℂ)‖ <
          Real.sinh (1 / 2) / Real.cosh (Mk / 2) ^ 2 := by
        simpa only [Complex.dist_eq] using hN₁ N (le_max_right _ _)
      exact (mul_le_mul (hdiff.trans hu_lt.le) hprod (by positivity) (by positivity)).trans_eq
        (div_mul_cancel₀ _ (by positivity))
    exact ⟨t, (dist_triangle (x k) w1 w2).trans (by linarith [Real.sinh_le_sinh.mp hsinh_w])⟩
  choose t ht using hex_t
  have ht_top : Tendsto t atTop atTop := by
    have hdiff0 : Tendsto
        (fun k : ℕ ↦ ‖discCoordinate UpperHalfPlane.I (x k) -
          (cayleyBoundary ξ : ℂ) * ((Real.tanh (t k / 2) : ℝ) : ℂ)‖) atTop (𝓝 0) := by
      have hstep : ∀ n : ℕ, ‖discCoordinate UpperHalfPlane.I (x n) -
          (cayleyBoundary ξ : ℂ) * ((Real.tanh (t n / 2) : ℝ) : ℂ)‖ ≤
          Real.sinh ((B₀ + 1) / 2) / Real.cosh (dist (x n) UpperHalfPlane.I / 2) := by
        intro k
        rw [← discCoordinate_I_rayToward ξ (t k), norm_discCoordinate_I_sub]
        have hnum : Real.sinh (dist (x k)
            (geodesicLine (UpperHalfPlane.rayToward UpperHalfPlane.I (.inr ξ)) (t k)) / 2) ≤
            Real.sinh ((B₀ + 1) / 2) :=
          Real.sinh_le_sinh.mpr (by linarith [ht k])
        have hden : Real.cosh (dist (x k) UpperHalfPlane.I / 2) ≤
            Real.cosh (dist (x k) UpperHalfPlane.I / 2) *
              Real.cosh (dist (geodesicLine
                (UpperHalfPlane.rayToward UpperHalfPlane.I (.inr ξ)) (t k)) UpperHalfPlane.I / 2) :=
          le_mul_of_one_le_right (Real.cosh_pos _).le (Real.one_le_cosh _)
        exact div_le_div₀ (Real.sinh_nonneg_iff.mpr (by positivity)) hnum (Real.cosh_pos _) hden
      have hc_top : Tendsto (fun k : ℕ ↦ Real.cosh (dist (x k) UpperHalfPlane.I / 2))
          atTop atTop :=
        (Real.tendsto_cosh_atTop.comp (hdist_top.atTop_div_const zero_lt_two)).congr
          fun k ↦ by dsimp only [Function.comp_def]; rw [dist_comm]
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hstep
        (by simpa using tendsto_const_nhds.div_atTop hc_top)
    have hray_lim : Tendsto
        (fun k : ℕ ↦ (cayleyBoundary ξ : ℂ) * ((Real.tanh (t k / 2) : ℝ) : ℂ)) atTop
        (𝓝 (cayleyBoundary ξ : ℂ)) := by
      simpa using hlim.sub (tendsto_zero_iff_norm_tendsto_zero.mpr hdiff0)
    have htanh_lim : Tendsto (fun k : ℕ ↦ Real.tanh (t k / 2)) atTop (𝓝 1) := by
      have hne : (cayleyBoundary ξ : ℂ) ≠ 0 := Circle.coe_ne_zero _
      have hdiv := hray_lim.const_mul (cayleyBoundary ξ : ℂ)⁻¹
      simp only [inv_mul_cancel_left₀ hne, inv_mul_cancel₀ hne] at hdiv
      simpa only [Function.comp_def, Complex.ofReal_re, Complex.one_re] using
        Complex.continuous_re.continuousAt.tendsto.comp hdiv
    rw [tendsto_atTop_atTop]
    intro M
    obtain ⟨K, hK⟩ :=
      Filter.eventually_atTop.mp ((tendsto_order.mp htanh_lim).1 _ (Real.tanh_lt_one (M / 2)))
    exact ⟨K, fun k hk ↦ by linarith [Real.tanh_lt_tanh_iff.mp (hK k hk)]⟩
  refine ⟨B₀ + 2, fun k ↦ ⌊t k⌋₊, by positivity, tendsto_nat_floor_atTop.comp ht_top, ?_⟩
  filter_upwards [ht_top.eventually_ge_atTop 0] with k hk
  have hstep : dist (geodesicLine (UpperHalfPlane.rayToward UpperHalfPlane.I (.inr ξ)) (t k))
      (geodesicLine (UpperHalfPlane.rayToward UpperHalfPlane.I (.inr ξ)) (⌊t k⌋₊ : ℝ)) ≤ 1 := by
    rw [dist_geodesicLine, abs_of_nonneg (by linarith [Nat.floor_le hk])]
    linarith [Nat.lt_floor_add_one (t k)]
  exact (dist_triangle _ _ _).trans (by linarith [ht k])

end TauCeti.UpperHalfPlane

end
