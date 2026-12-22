module

public import PaperLib.Geometry.MeanCurvatureBernstein.GraphCutoff

import PaperLib.Geometry.MeanCurvatureBernstein.AreaBlowup
import PaperLib.Geometry.MeanCurvatureBernstein.HopfUmlaufsatz
import PaperLib.Geometry.MeanCurvatureBernstein.RegularLevelDomain
import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
import TauCeti.Analysis.InnerProductSpace.NormDet.Compression
import TauCeti.Analysis.InnerProductSpace.NormDet.Derivative
import TauCeti.Analysis.InnerProductSpace.NormDet.Hyperplane
import TauCeti.MeasureTheory.Function.AreaFormula.Curve
import TauCeti.MeasureTheory.Function.Coarea.Bochner

/-!
# Smooth Graph Gauss–Bonnet, Tangential Position Flux, and Coarea Area–Curvature Bound

For a smooth function `v : ℂ → ℝ` with `v 0 = 0`, this file proves the smooth coarea-averaged
area–curvature inequality on origin components `Ω₀(v, r) = cOriginComp v r`:

1. **Graph Gauss–Bonnet** on every regular level-set boundary `B : RegularLevelBoundary v r`:
   using the orthonormal graph frame `e₁, e₂`, connection 1-form `ω₁₂ = P dx + Q dy` with
   `Green.curl P Q = (-cGaussCurv v) * cAreaElem v`, and homotopy invariance of the turning
   integral along `λ ↦ λ • v`, we bound the total geodesic curvature of `∂Ω₀(v, r)` by
   `2 π + ∫_{Ω₀(v, r)} max (-cGaussCurv v) 0 * cAreaElem v`.
2. **Tangential position flux & sign-safe geodesic comparison**: the tangential projection
   `(U₁, U₂)` of the 3D position vector satisfies
   `PaperLib.Green.planarDiv U₁ U₂ = 2 W + (v - x v_x - y v_y) H_v`, and along each Hamiltonian
   boundary curve `γ` on `cSqDist v = r²`,
   `PaperLib.Green.fluxFun U₁ U₂ γ t ≤ r² * geodCurvSpeed v γ t + 2 r³ W √(cEnergy v)`.
3. **Coarea averaging**: combining Parts 1–2 with the curve area formula and real weighted coarea
   for `cDist v` yields `smooth_coarea_area_curvature_bound` for all `0 < r_a < r_b`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric Function Complex TauCeti
open scoped Topology ContDiff ENNReal NNReal RealInnerProductSpace

namespace TauCeti

/-! ### Part 1: Differential helpers, connection 1-form, and smooth graph Gauss–Bonnet -/

section SmoothGaussBonnet

private theorem hasFDerivAt_div_real {f g : ℂ → ℝ} {f' g' : ℂ →L[ℝ] ℝ} {z : ℂ}
    (hf : HasFDerivAt f f' z) (hg : HasFDerivAt g g' z) (hne : g z ≠ 0) :
    HasFDerivAt (fun w ↦ f w / g w) ((g z)⁻¹ • f' + (-(f z / g z ^ 2)) • g') z := by
  have hinv := (hasDerivAt_inv hne).comp_hasFDerivAt z hg
  have hfun : (fun w ↦ f w / g w) = f * (fun y ↦ y⁻¹) ∘ g :=
    funext fun w ↦ div_eq_mul_inv (f w) (g w)
  have hEq : (g z)⁻¹ • f' + (-(f z / g z ^ 2)) • g' =
      f z • (-(g z ^ 2)⁻¹ • g') + ((fun y ↦ y⁻¹) ∘ g) z • f' := by
    ext w
    simp only [add_apply, smul_apply, smul_eq_mul, comp_apply]
    field_simp [hne]; ring
  rw [hfun, hEq]
  exact hf.mul hinv

private theorem hasFDerivAt_sqrt_real {f : ℂ → ℝ} {f' : ℂ →L[ℝ] ℝ} {z : ℂ}
    (hf : HasFDerivAt f f' z) (hne : f z ≠ 0) :
    HasFDerivAt (fun w ↦ √(f w)) ((2 * √(f z))⁻¹ • f') z :=
  ((Real.hasDerivAt_sqrt hne).congr_deriv (one_div _)).comp_hasFDerivAt z hf

private theorem cDerivXX_eq_cDerivX (v : ℂ → ℝ) (z : ℂ) :
    cDerivXX v z = cDerivX (cDerivX v) z := by rw [cDerivXX_apply, cDerivX_apply]

private theorem cDerivXY_eq_cDerivY (v : ℂ → ℝ) (z : ℂ) :
    cDerivXY v z = cDerivY (cDerivX v) z := by rw [cDerivXY_apply, cDerivY_apply]

private theorem cDerivYY_eq_cDerivY (v : ℂ → ℝ) (z : ℂ) :
    cDerivYY v z = cDerivY (cDerivY v) z := by rw [cDerivYY_apply, cDerivY_apply]

private theorem contDiff_cDerivX_top {v : ℂ → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContDiff ℝ (⊤ : ℕ∞) (cDerivX v) :=
  contDiff_cDerivX (n := ⊤) (by simpa using hv)

private theorem contDiff_cDerivY_top {v : ℂ → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContDiff ℝ (⊤ : ℕ∞) (cDerivY v) :=
  contDiff_cDerivY (n := ⊤) (by simpa using hv)

private theorem contDiff_cAreaElem_top {v : ℂ → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContDiff ℝ (⊤ : ℕ∞) (cAreaElem v) :=
  contDiff_cAreaElem (n := ⊤) (by simpa using hv)

private theorem contDiff_cDerivXX {v : ℂ → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContDiff ℝ (⊤ : ℕ∞) (cDerivXX v) := by
  rw [show cDerivXX v = cDerivX (cDerivX v) from funext (cDerivXX_eq_cDerivX v)]
  exact contDiff_cDerivX_top (contDiff_cDerivX_top hv)

private theorem contDiff_cDerivXY {v : ℂ → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContDiff ℝ (⊤ : ℕ∞) (cDerivXY v) := by
  rw [show cDerivXY v = cDerivY (cDerivX v) from funext (cDerivXY_eq_cDerivY v)]
  exact contDiff_cDerivY_top (contDiff_cDerivX_top hv)

private theorem contDiff_cDerivYY {v : ℂ → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContDiff ℝ (⊤ : ℕ∞) (cDerivYY v) := by
  rw [show cDerivYY v = cDerivY (cDerivY v) from funext (cDerivYY_eq_cDerivY v)]
  exact contDiff_cDerivY_top (contDiff_cDerivY_top hv)

private theorem continuous_cGaussCurv_top {v : ℂ → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    Continuous (cGaussCurv v) := by
  have heq : cGaussCurv v = fun z ↦
      (cDerivXX v z * cDerivYY v z - cDerivXY v z ^ 2) / cAreaElem v z ^ 4 :=
    funext (cGaussCurv_apply v)
  rw [heq]
  exact (((contDiff_cDerivXX hv).continuous.mul (contDiff_cDerivYY hv).continuous).sub
    ((contDiff_cDerivXY hv).continuous.pow 2)).div
    ((contDiff_cAreaElem_top hv).continuous.pow 4)
    fun z ↦ pow_ne_zero 4 (cAreaElem_pos v z).ne'

private theorem continuous_cMeanCurv_top {v : ℂ → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    Continuous (cMeanCurv v) := by
  have heq : cMeanCurv v = fun z ↦
      ((1 + cDerivY v z ^ 2) * cDerivXX v z - 2 * cDerivX v z * cDerivY v z * cDerivXY v z +
        (1 + cDerivX v z ^ 2) * cDerivYY v z) / cAreaElem v z ^ 3 :=
    funext (cMeanCurv_apply v)
  rw [heq]
  have hpx := (contDiff_cDerivX_top hv).continuous
  have hpy := (contDiff_cDerivY_top hv).continuous
  exact ((((continuous_const.add (hpy.pow 2)).mul (contDiff_cDerivXX hv).continuous).sub
    (((continuous_const.mul hpx).mul hpy).mul (contDiff_cDerivXY hv).continuous)).add
    ((continuous_const.add (hpx.pow 2)).mul (contDiff_cDerivYY hv).continuous)).div
    ((contDiff_cAreaElem_top hv).continuous.pow 3)
    fun z ↦ pow_ne_zero 3 (cAreaElem_pos v z).ne'

private theorem continuous_cEnergy_top {v : ℂ → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    Continuous (cEnergy v) := by
  have heq : cEnergy v = fun z ↦ cMeanCurv v z ^ 2 - 2 * cGaussCurv v z :=
    funext (cEnergy_apply v)
  rw [heq]
  exact ((continuous_cMeanCurv_top hv).pow 2).sub
    (continuous_const.mul (continuous_cGaussCurv_top hv))

private theorem contDiff_one_deriv {γ : ℝ → ℂ} (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) :
    ContDiff ℝ 1 (deriv γ) :=
  (contDiff_succ_iff_deriv.mp (hγ.of_le (by simp) : ContDiff ℝ 2 γ)).2.2

private theorem fderiv_apply_re_im (f : ℂ → ℝ) (z w : ℂ) :
    fderiv ℝ f z w = cDerivX f z * w.re + cDerivY f z * w.im := by
  have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by apply Complex.ext <;> simp
  conv_lhs => rw [hw]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← cDerivX_apply, ← cDerivY_apply]
  ring

private theorem hasDerivAt_comp_curve {f : ℂ → ℝ} {γ : ℝ → ℂ} {t : ℝ}
    (hf : DifferentiableAt ℝ f (γ t)) (hγ : DifferentiableAt ℝ γ t) :
    HasDerivAt (fun s ↦ f (γ s))
      (cDerivX f (γ t) * (deriv γ t).re + cDerivY f (γ t) * (deriv γ t).im) t := by
  have hc := hf.hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  rwa [fderiv_apply_re_im f (γ t) (deriv γ t)] at hc

private theorem hasFDerivAt_cAreaElem {v : ℂ → ℝ} {z : ℂ} (hv : ContDiff ℝ 2 v) :
    HasFDerivAt (cAreaElem v)
      ((2 * cAreaElem v z)⁻¹ •
        ((2 * cDerivX v z) • fderiv ℝ (cDerivX v) z +
          (2 * cDerivY v z) • fderiv ℝ (cDerivY v) z)) z := by
  have hpx : DifferentiableAt ℝ (cDerivX v) z :=
    (contDiff_cDerivX (n := 1) hv).differentiable one_ne_zero z
  have hpy : DifferentiableAt ℝ (cDerivY v) z :=
    (contDiff_cDerivY (n := 1) hv).differentiable one_ne_zero z
  have hinner : HasFDerivAt (fun w ↦ 1 + cDerivX v w ^ 2 + cDerivY v w ^ 2)
      ((2 * cDerivX v z) • fderiv ℝ (cDerivX v) z +
        (2 * cDerivY v z) • fderiv ℝ (cDerivY v) z) z := by
    convert ((hasFDerivAt_const (1 : ℝ) z).add (hpx.hasFDerivAt.pow 2)).add
      (hpy.hasFDerivAt.pow 2) using 1
    ext w; simp [smul_eq_mul]
  have hsqrt := hasFDerivAt_sqrt_real hinner (by positivity)
  rw [show cAreaElem v = fun w ↦ √(1 + cDerivX v w ^ 2 + cDerivY v w ^ 2) from
    funext (cAreaElem_apply v)]
  exact hsqrt

private theorem cDerivX_cAreaElem {v : ℂ → ℝ} {z : ℂ} (hv : ContDiff ℝ 2 v) :
    cDerivX (cAreaElem v) z =
      (cDerivX v z * cDerivXX v z + cDerivY v z * cDerivXY v z) / cAreaElem v z := by
  rw [cDerivX_apply, (hasFDerivAt_cAreaElem hv).fderiv]
  simp only [smul_apply, add_apply, smul_eq_mul]
  rw [← cDerivXX_apply, cDerivY_cDerivX_eq_cDerivX_cDerivY hv.contDiffAt]
  have hW : cAreaElem v z ≠ 0 := (cAreaElem_pos v z).ne'
  field_simp [hW]

private theorem cDerivY_cAreaElem {v : ℂ → ℝ} {z : ℂ} (hv : ContDiff ℝ 2 v) :
    cDerivY (cAreaElem v) z =
      (cDerivX v z * cDerivXY v z + cDerivY v z * cDerivYY v z) / cAreaElem v z := by
  rw [cDerivY_apply, (hasFDerivAt_cAreaElem hv).fderiv]
  simp only [smul_apply, add_apply, smul_eq_mul]
  rw [← cDerivXY_apply, ← cDerivYY_apply]
  have hW : cAreaElem v z ≠ 0 := (cAreaElem_pos v z).ne'
  field_simp [hW]

/-- Connection 1-form x-component `P_v = v_y v_{xx} / (W (1 + v_x²))`. -/
private def connP (v : ℂ → ℝ) (z : ℂ) : ℝ :=
  cDerivY v z * cDerivXX v z / (cAreaElem v z * (1 + cDerivX v z ^ 2))

/-- Connection 1-form y-component `Q_v = v_y v_{xy} / (W (1 + v_x²))`. -/
private def connQ (v : ℂ → ℝ) (z : ℂ) : ℝ :=
  cDerivY v z * cDerivXY v z / (cAreaElem v z * (1 + cDerivX v z ^ 2))

private theorem contDiff_connP {v : ℂ → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContDiff ℝ 1 (connP v) :=
  (((contDiff_cDerivY_top hv).of_le (by simp)).mul ((contDiff_cDerivXX hv).of_le (by simp))).div
    (((contDiff_cAreaElem_top hv).of_le (by simp)).mul
      (contDiff_const.add (((contDiff_cDerivX_top hv).of_le (by simp)).pow 2)))
    fun z ↦ mul_ne_zero (cAreaElem_pos v z).ne' (by positivity)

private theorem contDiff_connQ {v : ℂ → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContDiff ℝ 1 (connQ v) :=
  (((contDiff_cDerivY_top hv).of_le (by simp)).mul ((contDiff_cDerivXY hv).of_le (by simp))).div
    (((contDiff_cAreaElem_top hv).of_le (by simp)).mul
      (contDiff_const.add (((contDiff_cDerivX_top hv).of_le (by simp)).pow 2)))
    fun z ↦ mul_ne_zero (cAreaElem_pos v z).ne' (by positivity)

/-- **Gauss–Codazzi curl identity**: `Green.curl (connP v) (connQ v) z = (-K_v) * W_v`. -/
private theorem curl_connPQ {v : ℂ → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) (z : ℂ) :
    Green.curl (connP v) (connQ v) z = -cGaussCurv v z * cAreaElem v z := by
  have hv2 : ContDiff ℝ 2 v := hv.of_le (by simp)
  let fac : ℂ → ℝ := fun w ↦ cDerivY v w / (cAreaElem v w * (1 + cDerivX v w ^ 2))
  have hpx_d : DifferentiableAt ℝ (cDerivX v) z :=
    (contDiff_cDerivX_top hv).differentiable (by simp) z
  have hpy_d : DifferentiableAt ℝ (cDerivY v) z :=
    (contDiff_cDerivY_top hv).differentiable (by simp) z
  have hW_d : DifferentiableAt ℝ (cAreaElem v) z :=
    (contDiff_cAreaElem_top hv).differentiable (by simp) z
  have hden_ne : cAreaElem v z * (1 + cDerivX v z ^ 2) ≠ 0 :=
    mul_ne_zero (cAreaElem_pos v z).ne' (by positivity)
  have hden_fd : HasFDerivAt (fun w ↦ cAreaElem v w * (1 + cDerivX v w ^ 2))
      (cAreaElem v z • ((2 * cDerivX v z) • fderiv ℝ (cDerivX v) z) +
        (1 + cDerivX v z ^ 2) • fderiv ℝ (cAreaElem v) z) z := by
    have h1 : HasFDerivAt (fun w ↦ 1 + cDerivX v w ^ 2)
        ((2 * cDerivX v z) • fderiv ℝ (cDerivX v) z) z := by
      convert (hasFDerivAt_const (1 : ℝ) z).add (hpx_d.hasFDerivAt.pow 2) using 1
      ext w; simp [smul_eq_mul]
    exact hW_d.hasFDerivAt.mul h1
  have hfac_fd := hasFDerivAt_div_real hpy_d.hasFDerivAt hden_fd hden_ne
  have hxx_d : DifferentiableAt ℝ (cDerivXX v) z :=
    (contDiff_cDerivXX hv).differentiable (by simp) z
  have hxy_d : DifferentiableAt ℝ (cDerivXY v) z :=
    (contDiff_cDerivXY hv).differentiable (by simp) z
  have hP_eq : connP v = fun w ↦ fac w * cDerivXX v w := by
    ext w; simp only [connP, fac]; ring
  have hQ_eq : connQ v = fun w ↦ fac w * cDerivXY v w := by
    ext w; simp only [connQ, fac]; ring
  rw [hP_eq, hQ_eq, PaperLib.Green.curl_mul_left hfac_fd.differentiableAt hxx_d hxy_d]
  have hcurl_zero : Green.curl (cDerivXX v) (cDerivXY v) z = 0 := by
    rw [PaperLib.Green.curl_apply]
    have hcd2 : ContDiffAt ℝ 2 (cDerivX v) z :=
      ((contDiff_cDerivX_top hv).of_le (by simp)).contDiffAt
    have h1 : cDerivXY v = cDerivY (cDerivX v) := funext (cDerivXY_eq_cDerivY v)
    have h2 : cDerivXX v = cDerivX (cDerivX v) := funext (cDerivXX_eq_cDerivX v)
    rw [h1, h2, cDerivY_cDerivX_eq_cDerivX_cDerivY hcd2, cDerivXY_apply, sub_self]
  rw [hcurl_zero, mul_zero, zero_add, hfac_fd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [cDerivY_cDerivX_eq_cDerivX_cDerivY hv2.contDiffAt, ← cDerivXX_apply, ← cDerivXY_apply,
    ← cDerivYY_apply, ← cDerivX_apply, ← cDerivY_apply,
    cDerivX_cAreaElem hv2, cDerivY_cAreaElem hv2, cGaussCurv_apply]
  have hW_ne : cAreaElem v z ≠ 0 := (cAreaElem_pos v z).ne'
  have hp_ne : 1 + cDerivX v z ^ 2 ≠ 0 := by positivity
  have hW2 : cAreaElem v z ^ 2 = 1 + cDerivX v z ^ 2 + cDerivY v z ^ 2 := sq_cAreaElem v z
  field_simp [hW_ne, hp_ne]
  linear_combination
    (cDerivXY v z ^ 2 - cDerivXX v z * cDerivYY v z) * (1 + cDerivX v z ^ 2) * hW2

/-- Geodesic curvature times 3D lifted speed `κ_g |Γ'|` of `Γ(t) = (γ(t), v(γ(t)))`
in terms of 2D derivatives of `γ` and `v`. -/
private def geodCurvSpeed (v : ℂ → ℝ) (γ : ℝ → ℂ) (t : ℝ) : ℝ :=
  let z := γ t
  let xp := (deriv γ t).re
  let yp := (deriv γ t).im
  let xpp := (deriv (deriv γ) t).re
  let ypp := (deriv (deriv γ) t).im
  let p := cDerivX v z
  let q := cDerivY v z
  let W := cAreaElem v z
  let IIv := cDerivXX v z * xp ^ 2 + 2 * cDerivXY v z * xp * yp + cDerivYY v z * yp ^ 2
  let gpSq := xp ^ 2 + yp ^ 2 + (p * xp + q * yp) ^ 2
  ((xp * ypp - yp * xpp) * W ^ 2 + (q * xp - p * yp) * IIv) / (W * gpSq)

/-- Orthonormal-frame velocity `w(t) = ⟨a x' + (p q / a) y', (W / a) y'⟩ : ℂ` of `Γ(t)`
in the graph frame `(e₁, e₂)`. -/
private def frameVel (v : ℂ → ℝ) (γ : ℝ → ℂ) (t : ℝ) : ℂ :=
  let z := γ t
  let p := cDerivX v z
  let q := cDerivY v z
  let a := √(1 + p ^ 2)
  let W := cAreaElem v z
  ⟨a * (deriv γ t).re + (p * q / a) * (deriv γ t).im, (W / a) * (deriv γ t).im⟩

private theorem norm_sq_frameVel (v : ℂ → ℝ) (γ : ℝ → ℂ) (t : ℝ) :
    ‖frameVel v γ t‖ ^ 2 =
      (deriv γ t).re ^ 2 + (deriv γ t).im ^ 2 +
        (cDerivX v (γ t) * (deriv γ t).re + cDerivY v (γ t) * (deriv γ t).im) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  dsimp only [frameVel]
  set p := cDerivX v (γ t)
  set q := cDerivY v (γ t)
  set a := √(1 + p ^ 2)
  set W := cAreaElem v (γ t)
  have ha_ne : a ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have ha2 : a ^ 2 = 1 + p ^ 2 := Real.sq_sqrt (by positivity)
  have hW2 : W ^ 2 = 1 + p ^ 2 + q ^ 2 := sq_cAreaElem v (γ t)
  field_simp [ha_ne]
  rw [ha2, hW2]; ring

private theorem gpSq_pos_of_deriv_ne {v : ℂ → ℝ} {γ : ℝ → ℂ} {t : ℝ}
    (hγ : deriv γ t ≠ 0) :
    0 < (deriv γ t).re ^ 2 + (deriv γ t).im ^ 2 +
      (cDerivX v (γ t) * (deriv γ t).re + cDerivY v (γ t) * (deriv γ t).im) ^ 2 := by
  have hnorm : ‖deriv γ t‖ ^ 2 = (deriv γ t).re ^ 2 + (deriv γ t).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hpos : 0 < ‖deriv γ t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hγ)
  nlinarith [sq_nonneg (cDerivX v (γ t) * (deriv γ t).re + cDerivY v (γ t) * (deriv γ t).im)]

private theorem frameVel_ne_zero {v : ℂ → ℝ} {γ : ℝ → ℂ} {t : ℝ}
    (hγ : deriv γ t ≠ 0) :
    frameVel v γ t ≠ 0 := by
  intro h0
  have hsq := norm_sq_frameVel v γ t
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
  linarith [gpSq_pos_of_deriv_ne (v := v) hγ]

/-- Explicit time derivative of `frameVel v γ` at `t` for smooth `v, γ`. -/
private theorem hasDerivAt_frameVel {v : ℂ → ℝ} {γ : ℝ → ℂ}
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) (t : ℝ) :
    let z := γ t
    let xp := (deriv γ t).re
    let yp := (deriv γ t).im
    let xpp := (deriv (deriv γ) t).re
    let ypp := (deriv (deriv γ) t).im
    let p := cDerivX v z
    let q := cDerivY v z
    let a := √(1 + p ^ 2)
    let W := cAreaElem v z
    let pp := cDerivXX v z * xp + cDerivXY v z * yp
    let qp := cDerivXY v z * xp + cDerivYY v z * yp
    let ap := p * pp / a
    let Wp := (p * pp + q * qp) / W
    HasDerivAt (frameVel v γ)
      ⟨ap * xp + a * xpp + (((pp * q + p * qp) * a - p * q * ap) / a ^ 2) * yp +
          (p * q / a) * ypp,
       ((Wp * a - W * ap) / a ^ 2) * yp + (W / a) * ypp⟩ t := by
  intro z xp yp xpp ypp p q a W pp qp ap Wp
  have hv2 : ContDiff ℝ 2 v := hv.of_le (by simp)
  have hγ_d : DifferentiableAt ℝ γ t := hγ.differentiable (by simp) t
  have hdγ_d : DifferentiableAt ℝ (deriv γ) t :=
    (contDiff_one_deriv hγ).differentiable one_ne_zero t
  have hxp_d : HasDerivAt (fun s ↦ (deriv γ s).re) xpp t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hdγ_d.hasDerivAt
  have hyp_d : HasDerivAt (fun s ↦ (deriv γ s).im) ypp t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hdγ_d.hasDerivAt
  have hp_d : HasDerivAt (fun s ↦ cDerivX v (γ s)) pp t := by
    have hc := hasDerivAt_comp_curve ((contDiff_cDerivX_top hv).differentiable (by simp) z) hγ_d
    rwa [← cDerivXX_eq_cDerivX, ← cDerivXY_eq_cDerivY] at hc
  have hq_d : HasDerivAt (fun s ↦ cDerivY v (γ s)) qp t := by
    have hc := hasDerivAt_comp_curve ((contDiff_cDerivY_top hv).differentiable (by simp) z) hγ_d
    rwa [cDerivX_apply, cDerivY_cDerivX_eq_cDerivX_cDerivY hv2.contDiffAt,
      ← cDerivYY_eq_cDerivY] at hc
  have ha_ne : a ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hW_ne : W ≠ 0 := (cAreaElem_pos v z).ne'
  have ha_d : HasDerivAt (fun s ↦ √(1 + cDerivX v (γ s) ^ 2)) ap t := by
    have h1 : HasDerivAt (fun s ↦ 1 + cDerivX v (γ s) ^ 2) (2 * p * pp) t := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using (hp_d.pow 2).const_add (1 : ℝ)
    refine ((Real.hasDerivAt_sqrt (by positivity)).comp t h1).congr_deriv ?_
    dsimp only [ap, a]; field_simp [ha_ne]; ring
  have hW_d : HasDerivAt (fun s ↦ cAreaElem v (γ s)) Wp t := by
    have h1 : HasDerivAt (fun s ↦ 1 + cDerivX v (γ s) ^ 2 + cDerivY v (γ s) ^ 2)
        (2 * p * pp + 2 * q * qp) t := by
      convert ((hp_d.pow 2).const_add (1 : ℝ)).add (hq_d.pow 2) using 1
      dsimp only [p, q, z]; ring
    have heq : (fun s ↦ cAreaElem v (γ s)) =
        fun s ↦ √(1 + cDerivX v (γ s) ^ 2 + cDerivY v (γ s) ^ 2) :=
      funext fun s ↦ cAreaElem_apply v (γ s)
    rw [heq]
    refine ((Real.hasDerivAt_sqrt (by positivity)).comp t h1).congr_deriv ?_
    dsimp only [Wp, W]; rw [cAreaElem_apply]; field_simp [hW_ne]; ring
  have hre_d : HasDerivAt (fun s ↦ (frameVel v γ s).re)
      (ap * xp + a * xpp + (((pp * q + p * qp) * a - p * q * ap) / a ^ 2) * yp +
        (p * q / a) * ypp) t :=
    ((ha_d.mul hxp_d).add (((hp_d.mul hq_d).div ha_d ha_ne).mul hyp_d)).congr_deriv (by
      dsimp only [Pi.mul_apply, Pi.div_apply, z, xp, yp, xpp, ypp, p, q, a, W, pp, qp, ap, Wp]
      ring)
  have him_d : HasDerivAt (fun s ↦ (frameVel v γ s).im)
      (((Wp * a - W * ap) / a ^ 2) * yp + (W / a) * ypp) t :=
    ((hW_d.div ha_d ha_ne).mul hyp_d).congr_deriv (by
      dsimp only [Pi.div_apply, z, xp, yp, xpp, ypp, p, q, a, W, pp, qp, ap, Wp])
  have hcx := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hre_d).add
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t him_d).mul_const Complex.I)
  convert hcx using 1
  · ext s; exact (Complex.re_add_im _).symm
  · apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofRealCLM_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, sub_zero, add_zero, zero_add]

/-- **Exact geodesic curvature decomposition**:
`geodCurvSpeed v γ t = angleDeriv (frameVel v γ) t + Green.circulationFun (connP v) (connQ v) γ`.
-/
private theorem geodCurvSpeed_eq_angleDeriv_add_circulation {v : ℂ → ℝ} {γ : ℝ → ℂ}
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) {t : ℝ}
    (hne : deriv γ t ≠ 0) :
    geodCurvSpeed v γ t =
      angleDeriv (frameVel v γ) t + Green.circulationFun (connP v) (connQ v) γ t := by
  have hwd := hasDerivAt_frameVel hv hγ t
  rw [angleDeriv_apply, hwd.deriv, norm_sq_frameVel, PaperLib.Green.circulationFun_apply]
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  dsimp only [geodCurvSpeed, frameVel, connP, connQ]
  set z := γ t
  set xp := (deriv γ t).re
  set yp := (deriv γ t).im
  set xpp := (deriv (deriv γ) t).re
  set ypp := (deriv (deriv γ) t).im
  set p := cDerivX v z
  set q := cDerivY v z
  set a := √(1 + p ^ 2)
  set W := cAreaElem v z
  have ha_ne : a ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hW_ne : W ≠ 0 := (cAreaElem_pos v z).ne'
  have ha2 : a ^ 2 = 1 + p ^ 2 := Real.sq_sqrt (by positivity)
  have hW2 : W ^ 2 = 1 + p ^ 2 + q ^ 2 := sq_cAreaElem v z
  have hgp_ne : xp ^ 2 + yp ^ 2 + (xp * p + yp * q) ^ 2 ≠ 0 := by
    have h := (gpSq_pos_of_deriv_ne (v := v) hne).ne'
    convert h using 2; ring
  have hp1_ne : 1 + p ^ 2 ≠ 0 := by positivity
  field_simp [ha_ne, hW_ne, hgp_ne, hp1_ne]
  rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, ha2, hW2]
  ring

private theorem continuous_mk_complex {X : Type*} [TopologicalSpace X] {f : X → ℂ}
    (hre : Continuous fun x ↦ (f x).re) (him : Continuous fun x ↦ (f x).im) : Continuous f := by
  have heq : f = fun x ↦ ((f x).re : ℂ) + ((f x).im : ℂ) * Complex.I :=
    funext fun x ↦ (Complex.re_add_im _).symm
  rw [heq]
  exact (Complex.continuous_ofReal.comp hre).add
    ((Complex.continuous_ofReal.comp him).mul continuous_const)

/-- Homotopy invariance of the frame-velocity turning integral: scaling `v ↦ lam • v`
on `[0, 1]` connects `deriv γ` (at `lam = 0`) to `frameVel v γ` (at `lam = 1`). -/
private theorem integral_angleDeriv_frameVel {v : ℂ → ℝ} {γ : ℝ → ℂ} {T : ℝ}
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hγ : ContDiff ℝ (⊤ : ℕ∞) γ)
    (hT : 0 < T) (hper : Function.Periodic γ T) (hinj : InjOn γ (Ico 0 T))
    (hne : ∀ t, deriv γ t ≠ 0) :
    (∫ t in (0 : ℝ)..T, angleDeriv (frameVel v γ) t) =
      2 * Real.pi * (Contour.jordanSign γ 0 T : ℝ) := by
  let pF : ℝ → ℝ := fun t ↦ cDerivX v (γ t)
  let qF : ℝ → ℝ := fun t ↦ cDerivY v (γ t)
  let ppF : ℝ → ℝ :=
    fun t ↦ cDerivXX v (γ t) * (deriv γ t).re + cDerivXY v (γ t) * (deriv γ t).im
  let qpF : ℝ → ℝ :=
    fun t ↦ cDerivXY v (γ t) * (deriv γ t).re + cDerivYY v (γ t) * (deriv γ t).im
  let aL : ℝ → ℝ → ℝ := fun lam t ↦ √(1 + (lam * pF t) ^ 2)
  let WL : ℝ → ℝ → ℝ := fun lam t ↦ √(1 + (lam * pF t) ^ 2 + (lam * qF t) ^ 2)
  let Wf : ℝ → ℝ → ℂ := fun lam t ↦
    ⟨aL lam t * (deriv γ t).re + (lam ^ 2 * pF t * qF t / aL lam t) * (deriv γ t).im,
     (WL lam t / aL lam t) * (deriv γ t).im⟩
  let Wt : ℝ → ℝ → ℂ := fun lam t ↦
    let a := aL lam t
    let W := WL lam t
    let p := lam * pF t
    let q := lam * qF t
    let pp := lam * ppF t
    let qp := lam * qpF t
    let ap := p * pp / a
    let Wp := (p * pp + q * qp) / W
    ⟨ap * (deriv γ t).re + a * (deriv (deriv γ) t).re +
        (((pp * q + p * qp) * a - p * q * ap) / a ^ 2) * (deriv γ t).im +
        (p * q / a) * (deriv (deriv γ) t).im,
     ((Wp * a - W * ap) / a ^ 2) * (deriv γ t).im + (W / a) * (deriv (deriv γ) t).im⟩
  have hγ_c : Continuous γ := hγ.continuous
  have hdγ_c : Continuous (deriv γ) := (contDiff_one_deriv hγ).continuous
  have hddγ_c : Continuous (deriv (deriv γ)) := (contDiff_one_deriv hγ).continuous_deriv le_rfl
  have hp_c : Continuous pF := (contDiff_cDerivX_top hv).continuous.comp hγ_c
  have hq_c : Continuous qF := (contDiff_cDerivY_top hv).continuous.comp hγ_c
  have hpp_c : Continuous ppF :=
    (((contDiff_cDerivXX hv).continuous.comp hγ_c).mul (Complex.continuous_re.comp hdγ_c)).add
      (((contDiff_cDerivXY hv).continuous.comp hγ_c).mul (Complex.continuous_im.comp hdγ_c))
  have hqp_c : Continuous qpF :=
    (((contDiff_cDerivXY hv).continuous.comp hγ_c).mul (Complex.continuous_re.comp hdγ_c)).add
      (((contDiff_cDerivYY hv).continuous.comp hγ_c).mul (Complex.continuous_im.comp hdγ_c))
  have hp2 : Continuous (fun q : ℝ × ℝ ↦ q.1 * pF q.2) :=
    continuous_fst.mul (hp_c.comp continuous_snd)
  have hq2 : Continuous (fun q : ℝ × ℝ ↦ q.1 * qF q.2) :=
    continuous_fst.mul (hq_c.comp continuous_snd)
  have haL_c : Continuous (fun q : ℝ × ℝ ↦ aL q.1 q.2) :=
    (continuous_const.add (hp2.pow 2)).sqrt
  have hWL_c : Continuous (fun q : ℝ × ℝ ↦ WL q.1 q.2) :=
    ((continuous_const.add (hp2.pow 2)).add (hq2.pow 2)).sqrt
  have haL_ne : ∀ lam t, aL lam t ≠ 0 := fun lam t ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hWL_ne : ∀ lam t, WL lam t ≠ 0 := fun lam t ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hxp : Continuous (fun q : ℝ × ℝ ↦ (deriv γ q.2).re) :=
    Complex.continuous_re.comp (hdγ_c.comp continuous_snd)
  have hyp : Continuous (fun q : ℝ × ℝ ↦ (deriv γ q.2).im) :=
    Complex.continuous_im.comp (hdγ_c.comp continuous_snd)
  have hWf_cont : Continuous (fun q : ℝ × ℝ ↦ Wf q.1 q.2) :=
    continuous_mk_complex
      ((haL_c.mul hxp).add
        (((((continuous_fst.pow 2).mul (hp_c.comp continuous_snd)).mul
          (hq_c.comp continuous_snd)).div haL_c fun q ↦ haL_ne q.1 q.2).mul hyp))
      ((hWL_c.div haL_c fun q ↦ haL_ne q.1 q.2).mul hyp)
  have hWt_cont : Continuous (fun q : ℝ × ℝ ↦ Wt q.1 q.2) := by
    have hpp2 : Continuous (fun q : ℝ × ℝ ↦ q.1 * ppF q.2) :=
      continuous_fst.mul (hpp_c.comp continuous_snd)
    have hqp2 : Continuous (fun q : ℝ × ℝ ↦ q.1 * qpF q.2) :=
      continuous_fst.mul (hqp_c.comp continuous_snd)
    have hap : Continuous (fun q : ℝ × ℝ ↦ (q.1 * pF q.2) * (q.1 * ppF q.2) / aL q.1 q.2) :=
      (hp2.mul hpp2).div haL_c fun q ↦ haL_ne q.1 q.2
    have hWp : Continuous (fun q : ℝ × ℝ ↦
        ((q.1 * pF q.2) * (q.1 * ppF q.2) + (q.1 * qF q.2) * (q.1 * qpF q.2)) / WL q.1 q.2) :=
      ((hp2.mul hpp2).add (hq2.mul hqp2)).div hWL_c fun q ↦ hWL_ne q.1 q.2
    have hxpp : Continuous (fun q : ℝ × ℝ ↦ (deriv (deriv γ) q.2).re) :=
      Complex.continuous_re.comp (hddγ_c.comp continuous_snd)
    have hypp : Continuous (fun q : ℝ × ℝ ↦ (deriv (deriv γ) q.2).im) :=
      Complex.continuous_im.comp (hddγ_c.comp continuous_snd)
    refine continuous_mk_complex
      ((((hap.mul hxp).add (haL_c.mul hxpp)).add
        (((((hpp2.mul hq2).add (hp2.mul hqp2)).mul haL_c).sub ((hp2.mul hq2).mul hap)).div
          (haL_c.pow 2) (fun q ↦ pow_ne_zero 2 (haL_ne q.1 q.2)) |>.mul hyp)).add
        (((hp2.mul hq2).div haL_c fun q ↦ haL_ne q.1 q.2).mul hypp))
      (((((hWp.mul haL_c).sub (hWL_c.mul hap)).div (haL_c.pow 2)
        fun q ↦ pow_ne_zero 2 (haL_ne q.1 q.2)).mul hyp).add
        ((hWL_c.div haL_c fun q ↦ haL_ne q.1 q.2).mul hypp))
  have hpx_sc : ∀ lam : ℝ,
      cDerivX (fun z ↦ lam * v z) = fun z ↦ lam * cDerivX v z := fun lam ↦ by
    ext z; rw [cDerivX_apply, ((hv.differentiable (by simp) z).hasFDerivAt.const_mul lam).fderiv]
    simp [cDerivX_apply]
  have hpy_sc : ∀ lam : ℝ,
      cDerivY (fun z ↦ lam * v z) = fun z ↦ lam * cDerivY v z := fun lam ↦ by
    ext z; rw [cDerivY_apply, ((hv.differentiable (by simp) z).hasFDerivAt.const_mul lam).fderiv]
    simp [cDerivY_apply]
  have hWf_eq_scale : ∀ lam : ℝ, Wf lam = frameVel (fun z ↦ lam * v z) γ := fun lam ↦ by
    funext t; apply Complex.ext
    · simp only [Wf, frameVel, aL, pF, qF, hpx_sc, hpy_sc]; ring
    · simp only [Wf, frameVel, aL, WL, pF, qF, cAreaElem_apply, hpx_sc, hpy_sc]
  have hWf_ne : ∀ lam ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, Wf lam t ≠ 0 := by
    intro lam _ t _; rw [hWf_eq_scale lam]; exact frameVel_ne_zero (hne t)
  have hWf_deriv : ∀ lam ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivAt (Wf lam) (Wt lam t) t := by
    intro lam _ t _
    rw [hWf_eq_scale lam]
    have hd := hasDerivAt_frameVel (v := fun z ↦ lam * v z) (contDiff_const.mul hv) hγ t
    have hdxx : cDerivXX (fun z ↦ lam * v z) (γ t) = lam * cDerivXX v (γ t) := by
      rw [cDerivXX_apply, hpx_sc,
        (((contDiff_cDerivX_top hv).differentiable (by simp) (γ t)).hasFDerivAt.const_mul
          lam).fderiv]
      simp [cDerivXX_apply]
    have hdxy : cDerivXY (fun z ↦ lam * v z) (γ t) = lam * cDerivXY v (γ t) := by
      rw [cDerivXY_apply, hpx_sc,
        (((contDiff_cDerivX_top hv).differentiable (by simp) (γ t)).hasFDerivAt.const_mul
          lam).fderiv]
      simp [cDerivXY_apply]
    have hdyy : cDerivYY (fun z ↦ lam * v z) (γ t) = lam * cDerivYY v (γ t) := by
      rw [cDerivYY_apply, hpy_sc,
        (((contDiff_cDerivY_top hv).differentiable (by simp) (γ t)).hasFDerivAt.const_mul
          lam).fderiv]
      simp [cDerivYY_apply]
    refine hd.congr_deriv ?_
    apply Complex.ext
    · simp only [Wt, aL, pF, qF, ppF, qpF, hpx_sc, hpy_sc, hdxx, hdxy, hdyy]; ring
    · simp only [Wt, aL, WL, pF, qF, ppF, qpF, cAreaElem_apply, hpx_sc, hpy_sc, hdxx, hdxy, hdyy]
      ring
  have hWf_closed : ∀ lam ∈ Icc (0 : ℝ) 1,
      (‖Wf lam 0‖⁻¹ : ℝ) • Wf lam 0 = (‖Wf lam T‖⁻¹ : ℝ) • Wf lam T := by
    intro lam _
    have hγT : γ T = γ 0 := by simpa using hper 0
    have hdγT : deriv γ T = deriv γ 0 := by
      have h1 := ((hγ.differentiable (by simp) (0 + T)).hasDerivAt).scomp 0
        ((hasDerivAt_id' 0).add_const T)
      have hfun : (γ ∘ fun s ↦ s + T) = γ := funext hper
      rw [hfun] at h1
      simpa using h1.deriv.symm
    have heq : Wf lam T = Wf lam 0 := by simp only [Wf, aL, WL, pF, qF, hγT, hdγT]
    rw [heq]
  have hhom := integral_angleDeriv_homotopy hT.le hWf_cont.continuousOn hWt_cont.continuousOn
    hWf_ne hWf_deriv hWf_closed
  have hW0 : Wf 0 = deriv γ := by ext t; simp [Wf, aL, WL]
  have hW1 : Wf 1 = frameVel v γ := by
    rw [hWf_eq_scale 1, show (fun z ↦ (1 : ℝ) * v z) = v from funext fun z ↦ one_mul (v z)]
  rw [hW0, hW1] at hhom
  rw [← hhom, ← turningIntegral_def]
  exact turningIntegral_eq_two_pi_mul_jordanSign hT (hγ.of_le (by simp)) hper hne hinj

/-- **Smooth graph Gauss–Bonnet inequality** on `B : RegularLevelBoundary v r`:
`∑ j, ∫_0^{T_j} geodCurvSpeed v (γ j) ≤ 2 π + ∫_{Ω₀(v, r)} max (-K_v) 0 * W_v`. -/
private theorem sum_integral_geodCurvSpeed_le {v : ℂ → ℝ} {r : ℝ}
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hr : 0 < r) (B : RegularLevelBoundary v r) :
    (∑ j : Fin B.count, ∫ t in (0 : ℝ)..B.period j, geodCurvSpeed v (B.curve j) t) ≤
      2 * Real.pi + ∫ z in cOriginComp v r, max (-cGaussCurv v z) 0 * cAreaElem v z := by
  have hsplit : ∀ j : Fin B.count,
      (∫ t in (0 : ℝ)..B.period j, geodCurvSpeed v (B.curve j) t) =
        2 * Real.pi * (Contour.jordanSign (B.curve j) 0 (B.period j) : ℝ) +
          ∫ t in (0 : ℝ)..B.period j,
            Green.circulationFun (connP v) (connQ v) (B.curve j) t := by
    intro j
    have heq : geodCurvSpeed v (B.curve j) =
        fun t ↦ angleDeriv (frameVel v (B.curve j)) t +
          Green.circulationFun (connP v) (connQ v) (B.curve j) t :=
      funext fun t ↦
        geodCurvSpeed_eq_angleDeriv_add_circulation hv (B.contDiff j) (B.deriv_ne j t)
    have hcont_ang : Continuous (angleDeriv (frameVel v (B.curve j))) := by
      have heq_a : angleDeriv (frameVel v (B.curve j)) = fun t ↦
          ((starRingEnd ℂ (frameVel v (B.curve j) t)) * deriv (frameVel v (B.curve j)) t).im /
            ‖frameVel v (B.curve j) t‖ ^ 2 := funext (angleDeriv_apply _)
      rw [heq_a]
      have hcd_w : ContDiff ℝ 1 (frameVel v (B.curve j)) := by
        have hγ := B.contDiff j
        have hγ1 : ContDiff ℝ 1 (B.curve j) := hγ.of_le (by simp)
        have hdγ : ContDiff ℝ 1 (deriv (B.curve j)) := contDiff_one_deriv hγ
        have hpx : ContDiff ℝ 1 (fun t ↦ cDerivX v (B.curve j t)) :=
          ((contDiff_cDerivX_top hv).of_le (by simp)).comp hγ1
        have hpy : ContDiff ℝ 1 (fun t ↦ cDerivY v (B.curve j t)) :=
          ((contDiff_cDerivY_top hv).of_le (by simp)).comp hγ1
        have hW : ContDiff ℝ 1 (fun t ↦ cAreaElem v (B.curve j t)) :=
          ((contDiff_cAreaElem_top hv).of_le (by simp)).comp hγ1
        have ha : ContDiff ℝ 1 (fun t ↦ √(1 + cDerivX v (B.curve j t) ^ 2)) :=
          (contDiff_const.add (hpx.pow 2)).sqrt fun _ ↦ by positivity
        have hre : ContDiff ℝ 1 (fun t ↦ (frameVel v (B.curve j) t).re) :=
          (ha.mul (Complex.reCLM.contDiff.comp hdγ)).add
            (((hpx.mul hpy).div ha fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne').mul
              (Complex.imCLM.contDiff.comp hdγ))
        have him : ContDiff ℝ 1 (fun t ↦ (frameVel v (B.curve j) t).im) :=
          (hW.div ha fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne').mul
            (Complex.imCLM.contDiff.comp hdγ)
        have hsum : frameVel v (B.curve j) =
            fun t ↦ ((frameVel v (B.curve j) t).re : ℂ) +
              ((frameVel v (B.curve j) t).im : ℂ) * Complex.I :=
          funext fun t ↦ (Complex.re_add_im _).symm
        rw [hsum]
        exact (Complex.ofRealCLM.contDiff.comp hre).add
          ((Complex.ofRealCLM.contDiff.comp him).mul contDiff_const)
      exact (Complex.continuous_im.comp
        ((Complex.continuous_conj.comp hcd_w.continuous).mul (hcd_w.continuous_deriv le_rfl))).div
        (hcd_w.continuous.norm.pow 2)
        fun t ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (frameVel_ne_zero (B.deriv_ne j t)))
    have hcont_circ : Continuous (Green.circulationFun (connP v) (connQ v) (B.curve j)) := by
      have heq_c : Green.circulationFun (connP v) (connQ v) (B.curve j) = fun t ↦
          connP v (B.curve j t) * (deriv (B.curve j) t).re +
            connQ v (B.curve j t) * (deriv (B.curve j) t).im :=
        funext (PaperLib.Green.circulationFun_apply _ _ _)
      rw [heq_c]
      have hdγ_c : Continuous (deriv (B.curve j)) := (contDiff_one_deriv (B.contDiff j)).continuous
      exact (((contDiff_connP hv).continuous.comp (B.contDiff j).continuous).mul
        (Complex.continuous_re.comp hdγ_c)).add
        (((contDiff_connQ hv).continuous.comp (B.contDiff j).continuous).mul
          (Complex.continuous_im.comp hdγ_c))
    rw [heq, intervalIntegral.integral_add
      (hcont_ang.intervalIntegrable _ _) (hcont_circ.intervalIntegrable _ _),
      integral_angleDeriv_frameVel hv (B.contDiff j) (B.period_pos j) (B.periodic j)
        (B.injOn j) (B.deriv_ne j)]
  rw [Finset.sum_congr rfl fun j _ ↦ hsplit j, Finset.sum_add_distrib, ← Finset.mul_sum,
    green_curl_cOriginComp hv.continuous hr B (contDiff_connP hv).contDiffOn
      (contDiff_connQ hv).contDiffOn]
  have hjs :
      (∑ j : Fin B.count, (Contour.jordanSign (B.curve j) 0 (B.period j) : ℝ)) ≤ 1 := by
    exact_mod_cast B.sum_jordanSign_le_one
  have hterm1 : 2 * Real.pi *
      (∑ j : Fin B.count, (Contour.jordanSign (B.curve j) 0 (B.period j) : ℝ)) ≤
        2 * Real.pi := by
    nlinarith [Real.pi_pos]
  have hcurl_le : (∫ z in cOriginComp v r, Green.curl (connP v) (connQ v) z) ≤
      ∫ z in cOriginComp v r, max (-cGaussCurv v z) 0 * cAreaElem v z := by
    have hK_c := continuous_cGaussCurv_top hv
    have hW_c := (contDiff_cAreaElem_top hv).continuous
    have hsub : cOriginComp v r ⊆ closedBall 0 r :=
      (cOriginComp_subset_ball hr).trans ball_subset_closedBall
    have hInt1 : IntegrableOn (Green.curl (connP v) (connQ v)) (cOriginComp v r) := by
      rw [show Green.curl (connP v) (connQ v) = fun z ↦ -cGaussCurv v z * cAreaElem v z from
        funext (curl_connPQ hv)]
      exact ((hK_c.neg.mul hW_c).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 r)).mono_set hsub
    have hInt2 : IntegrableOn (fun z ↦ max (-cGaussCurv v z) 0 * cAreaElem v z)
        (cOriginComp v r) :=
      (((hK_c.neg.max continuous_const).mul hW_c).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 r)).mono_set hsub
    exact setIntegral_mono_on hInt1 hInt2 (isOpen_cOriginComp hv.continuous r).measurableSet
      fun z _ ↦ by
        rw [curl_connPQ hv z]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (cAreaElem_pos v z).le
  linarith

end SmoothGaussBonnet

/-! ### Part 2: Tangential position field, divergence identity, and boundary flux inequality -/

section TangentialPositionFlux

/-- First component of tangential position flux `U₁ = W x + (v - x v_x - y v_y) (v_x / W)`. -/
private def tanPosX (v : ℂ → ℝ) (z : ℂ) : ℝ :=
  ((1 + cDerivY v z ^ 2) * (z.re + v z * cDerivX v z) -
    cDerivX v z * cDerivY v z * (z.im + v z * cDerivY v z)) / cAreaElem v z

/-- Second component of tangential position flux `U₂ = W y + (v - x v_x - y v_y) (v_y / W)`. -/
private def tanPosY (v : ℂ → ℝ) (z : ℂ) : ℝ :=
  (-cDerivX v z * cDerivY v z * (z.re + v z * cDerivX v z) +
    (1 + cDerivX v z ^ 2) * (z.im + v z * cDerivY v z)) / cAreaElem v z

private theorem tanPosX_eq_decomp (v : ℂ → ℝ) (z : ℂ) :
    tanPosX v z =
      cAreaElem v z * z.re + (v z - z.re * cDerivX v z - z.im * cDerivY v z) *
        (cDerivX v z / cAreaElem v z) := by
  dsimp only [tanPosX]
  have hW_ne : cAreaElem v z ≠ 0 := (cAreaElem_pos v z).ne'
  have hW2 : cAreaElem v z ^ 2 = 1 + cDerivX v z ^ 2 + cDerivY v z ^ 2 := sq_cAreaElem v z
  field_simp [hW_ne]
  linear_combination -z.re * hW2

private theorem tanPosY_eq_decomp (v : ℂ → ℝ) (z : ℂ) :
    tanPosY v z =
      cAreaElem v z * z.im + (v z - z.re * cDerivX v z - z.im * cDerivY v z) *
        (cDerivY v z / cAreaElem v z) := by
  dsimp only [tanPosY]
  have hW_ne : cAreaElem v z ≠ 0 := (cAreaElem_pos v z).ne'
  have hW2 : cAreaElem v z ^ 2 = 1 + cDerivX v z ^ 2 + cDerivY v z ^ 2 := sq_cAreaElem v z
  field_simp [hW_ne]
  linear_combination -z.im * hW2

private theorem contDiff_tanPosX {v : ℂ → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContDiff ℝ 1 (tanPosX v) := by
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by simp)
  have hpx : ContDiff ℝ 1 (cDerivX v) := (contDiff_cDerivX_top hv).of_le (by simp)
  have hpy : ContDiff ℝ 1 (cDerivY v) := (contDiff_cDerivY_top hv).of_le (by simp)
  have hW : ContDiff ℝ 1 (cAreaElem v) := (contDiff_cAreaElem_top hv).of_le (by simp)
  exact (((contDiff_const.add (hpy.pow 2)).mul (Complex.reCLM.contDiff.add (hv1.mul hpx))).sub
    ((hpx.mul hpy).mul (Complex.imCLM.contDiff.add (hv1.mul hpy)))).div hW
    fun z ↦ (cAreaElem_pos v z).ne'

private theorem contDiff_tanPosY {v : ℂ → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContDiff ℝ 1 (tanPosY v) := by
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by simp)
  have hpx : ContDiff ℝ 1 (cDerivX v) := (contDiff_cDerivX_top hv).of_le (by simp)
  have hpy : ContDiff ℝ 1 (cDerivY v) := (contDiff_cDerivY_top hv).of_le (by simp)
  have hW : ContDiff ℝ 1 (cAreaElem v) := (contDiff_cAreaElem_top hv).of_le (by simp)
  exact ((((hpx.neg).mul hpy).mul (Complex.reCLM.contDiff.add (hv1.mul hpx))).add
    ((contDiff_const.add (hpx.pow 2)).mul (Complex.imCLM.contDiff.add (hv1.mul hpy)))).div hW
    fun z ↦ (cAreaElem_pos v z).ne'

/-- **Exact divergence identity for the tangential position field**:
`PaperLib.Green.planarDiv (tanPosX v) (tanPosY v) z = 2 W + (v - x v_x - y v_y) H_v`. -/
private theorem planarDiv_tanPos {v : ℂ → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) (z : ℂ) :
    PaperLib.Green.planarDiv (tanPosX v) (tanPosY v) z =
      2 * cAreaElem v z +
        (v z - z.re * cDerivX v z - z.im * cDerivY v z) * cMeanCurv v z := by
  have hv2 : ContDiff ℝ 2 v := hv.of_le (by simp)
  have hv_d : DifferentiableAt ℝ v z := hv.differentiable (by simp) z
  have hpx_d : DifferentiableAt ℝ (cDerivX v) z :=
    (contDiff_cDerivX_top hv).differentiable (by simp) z
  have hpy_d : DifferentiableAt ℝ (cDerivY v) z :=
    (contDiff_cDerivY_top hv).differentiable (by simp) z
  have hW_d : DifferentiableAt ℝ (cAreaElem v) z :=
    (contDiff_cAreaElem_top hv).differentiable (by simp) z
  have hW_ne : cAreaElem v z ≠ 0 := (cAreaElem_pos v z).ne'
  have hs_d := (hv_d.hasFDerivAt.sub (Complex.reCLM.hasFDerivAt.mul hpx_d.hasFDerivAt)).sub
    (Complex.imCLM.hasFDerivAt.mul hpy_d.hasFDerivAt)
  have hq1_d := hasFDerivAt_div_real hpx_d.hasFDerivAt hW_d.hasFDerivAt hW_ne
  have hq2_d := hasFDerivAt_div_real hpy_d.hasFDerivAt hW_d.hasFDerivAt hW_ne
  have hX_fd := (hW_d.hasFDerivAt.mul Complex.reCLM.hasFDerivAt).add (hs_d.mul hq1_d)
  have hY_fd := (hW_d.hasFDerivAt.mul Complex.imCLM.hasFDerivAt).add (hs_d.mul hq2_d)
  have hX_eq : tanPosX v = cAreaElem v * ⇑Complex.reCLM +
      (v - ⇑Complex.reCLM * cDerivX v - ⇑Complex.imCLM * cDerivY v) *
        fun w ↦ cDerivX v w / cAreaElem v w :=
    funext (tanPosX_eq_decomp v)
  have hY_eq : tanPosY v = cAreaElem v * ⇑Complex.imCLM +
      (v - ⇑Complex.reCLM * cDerivX v - ⇑Complex.imCLM * cDerivY v) *
        fun w ↦ cDerivY v w / cAreaElem v w :=
    funext (tanPosY_eq_decomp v)
  rw [PaperLib.Green.planarDiv_apply, hX_eq, hY_eq, hX_fd.fderiv, hY_fd.fderiv]
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, Pi.sub_apply, Pi.mul_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero]
  rw [← cDerivX_apply v, ← cDerivY_apply v, ← cDerivXX_apply, ← cDerivXY_apply,
    ← cDerivYY_apply, cDerivY_cDerivX_eq_cDerivX_cDerivY hv2.contDiffAt,
    ← cDerivX_apply (cAreaElem v), ← cDerivY_apply (cAreaElem v),
    cDerivX_cAreaElem hv2, cDerivY_cAreaElem hv2, cMeanCurv_apply]
  have hW2 : cAreaElem v z ^ 2 = 1 + cDerivX v z ^ 2 + cDerivY v z ^ 2 := sq_cAreaElem v z
  field_simp [hW_ne]
  linear_combination
    (v z - z.re * cDerivX v z - z.im * cDerivY v z) *
      (cDerivXX v z + cDerivYY v z) * hW2

/-- Cauchy–Schwarz support bound `|v - x v_x - y v_y| ≤ r W` whenever `cSqDist v z ≤ r²`. -/
private theorem abs_supportFun_le {v : ℂ → ℝ} {z : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hsq : cSqDist v z ≤ r ^ 2) :
    |v z - z.re * cDerivX v z - z.im * cDerivY v z| ≤ r * cAreaElem v z := by
  have hsq_le :
      (v z - z.re * cDerivX v z - z.im * cDerivY v z) ^ 2 ≤ (r * cAreaElem v z) ^ 2 := by
    rw [mul_pow, sq_cAreaElem]
    rw [cSqDist_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq
    have hcs :
        (z.re * z.re + z.im * z.im + v z ^ 2) * (1 + cDerivX v z ^ 2 + cDerivY v z ^ 2) -
          (v z - z.re * cDerivX v z - z.im * cDerivY v z) ^ 2 =
        (z.re + v z * cDerivX v z) ^ 2 + (z.im + v z * cDerivY v z) ^ 2 +
          (z.re * cDerivY v z - z.im * cDerivX v z) ^ 2 := by ring
    nlinarith [sq_nonneg (z.re + v z * cDerivX v z), sq_nonneg (z.im + v z * cDerivY v z),
      sq_nonneg (z.re * cDerivY v z - z.im * cDerivX v z),
      sq_nonneg (cDerivX v z), sq_nonneg (cDerivY v z)]
  rw [← sq_abs] at hsq_le
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hr (cAreaElem_pos v z).le)).mp hsq_le

/-- Pure-algebraic second fundamental form bound: for any nonzero tangent velocity `(xp, yp)`,
`(II(v, v) / (W |Γ'|²))² ≤ cEnergy v z`. -/
private theorem sq_secondFundForm_le_cEnergy {v : ℂ → ℝ} (z : ℂ) (xp yp : ℝ)
    (hgp : 0 < xp ^ 2 + yp ^ 2 + (cDerivX v z * xp + cDerivY v z * yp) ^ 2) :
    let p := cDerivX v z
    let q := cDerivY v z
    let W := cAreaElem v z
    let IIv := cDerivXX v z * xp ^ 2 + 2 * cDerivXY v z * xp * yp + cDerivYY v z * yp ^ 2
    let gpSq := xp ^ 2 + yp ^ 2 + (p * xp + q * yp) ^ 2
    (IIv / (W * gpSq)) ^ 2 ≤ cEnergy v z := by
  intro p q W IIv gpSq
  set rxx := cDerivXX v z
  set rxy := cDerivXY v z
  set ryy := cDerivYY v z
  have hW_ne : W ≠ 0 := (cAreaElem_pos v z).ne'
  have hgp_ne : gpSq ≠ 0 := hgp.ne'
  set u1 := (-p * q * xp - (1 + q ^ 2) * yp) / W
  set u2 := ((1 + p ^ 2) * xp + p * q * yp) / W
  set IIvu := rxx * xp * u1 + rxy * (xp * u2 + yp * u1) + ryy * yp * u2
  set IIuu := rxx * u1 ^ 2 + 2 * rxy * u1 * u2 + ryy * u2 ^ 2
  have hsum : cEnergy v z = (IIv ^ 2 + 2 * IIvu ^ 2 + IIuu ^ 2) / (W ^ 2 * gpSq ^ 2) := by
    rw [cEnergy_apply, cMeanCurv_apply, cGaussCurv_apply]
    dsimp only [IIv, IIvu, IIuu, u1, u2, gpSq, p, q, W, rxx, rxy, ryy]
    have hgp_ne' : xp ^ 2 + yp ^ 2 + (cDerivX v z * xp + cDerivY v z * yp) ^ 2 ≠ 0 := hgp_ne
    have hW_ne' : cAreaElem v z ≠ 0 := hW_ne
    field_simp [hW_ne', hgp_ne']
    rw [sq_cAreaElem]
    ring
  rw [hsum, div_pow, mul_pow]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg IIvu, sq_nonneg IIuu]) (by positivity)

/-- **Sign-safe boundary flux comparison**: along each Hamiltonian boundary orbit `γ = B.curve j`
on `cSqDist v = r²`,
`PaperLib.Green.fluxFun (tanPosX v) (tanPosY v) γ t ≤ r² * geodCurvSpeed v γ t + 2 r³ W √E`. -/
private theorem fluxFun_tanPos_le_geodCurv {v : ℂ → ℝ} {r : ℝ}
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hr : 0 < r) (B : RegularLevelBoundary v r)
    (j : Fin B.count) (t : ℝ) :
    PaperLib.Green.fluxFun (tanPosX v) (tanPosY v) (B.curve j) t ≤
      r ^ 2 * geodCurvSpeed v (B.curve j) t +
        2 * r ^ 3 * cAreaElem v (B.curve j t) * √(cEnergy v (B.curve j t)) := by
  have hv2 : ContDiff ℝ 2 v := hv.of_le (by simp)
  set γ := B.curve j
  set z := γ t
  set p := cDerivX v z
  set q := cDerivY v z
  set rxx := cDerivXX v z
  set rxy := cDerivXY v z
  set ryy := cDerivYY v z
  set W := cAreaElem v z
  set xp := (deriv γ t).re
  set yp := (deriv γ t).im
  set xpp := (deriv (deriv γ) t).re
  set ypp := (deriv (deriv γ) t).im
  have hγ_d : DifferentiableAt ℝ γ t := (B.contDiff j).differentiable (by simp) t
  have hre_fun : (fun s ↦ (deriv γ s).re) =
      fun s ↦ -2 * ((γ s).im + v (γ s) * cDerivY v (γ s)) := by
    ext s
    have h1 := congrArg Complex.re (B.deriv_eq j s)
    rw [cHamField_re, cDerivY_apply,
      fderiv_cSqDist_apply (hv.differentiable (by simp) (γ s)) Complex.I] at h1
    simpa [cDerivY_apply] using h1
  have him_fun : (fun s ↦ (deriv γ s).im) =
      fun s ↦ 2 * ((γ s).re + v (γ s) * cDerivX v (γ s)) := by
    ext s
    have h1 := congrArg Complex.im (B.deriv_eq j s)
    rw [cHamField_im, cDerivX_apply,
      fderiv_cSqDist_apply (hv.differentiable (by simp) (γ s)) 1] at h1
    simpa [cDerivX_apply] using h1
  have hxp_eq : xp = -2 * (z.im + v z * q) := congrFun hre_fun t
  have hyp_eq : yp = 2 * (z.re + v z * p) := congrFun him_fun t
  have hx_d : HasDerivAt (fun s ↦ (γ s).re) xp t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hγ_d.hasDerivAt
  have hy_d : HasDerivAt (fun s ↦ (γ s).im) yp t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hγ_d.hasDerivAt
  have hv_cd : HasDerivAt (fun s ↦ v (γ s)) (p * xp + q * yp) t :=
    hasDerivAt_comp_curve (hv.differentiable (by simp) z) hγ_d
  have hp_cd : HasDerivAt (fun s ↦ cDerivX v (γ s)) (rxx * xp + rxy * yp) t := by
    have hc := hasDerivAt_comp_curve ((contDiff_cDerivX_top hv).differentiable (by simp) z) hγ_d
    rwa [← cDerivXX_eq_cDerivX, ← cDerivXY_eq_cDerivY] at hc
  have hq_cd : HasDerivAt (fun s ↦ cDerivY v (γ s)) (rxy * xp + ryy * yp) t := by
    have hc := hasDerivAt_comp_curve ((contDiff_cDerivY_top hv).differentiable (by simp) z) hγ_d
    rwa [cDerivX_apply, cDerivY_cDerivX_eq_cDerivX_cDerivY hv2.contDiffAt,
      ← cDerivYY_eq_cDerivY] at hc
  have hdγ_d : DifferentiableAt ℝ (deriv γ) t :=
    (contDiff_one_deriv (B.contDiff j)).differentiable one_ne_zero t
  have hxpp_eq : xpp = -2 * (yp + (p * xp + q * yp) * q + v z * (rxy * xp + ryy * yp)) := by
    have hd1 : HasDerivAt (fun s ↦ (deriv γ s).re) xpp t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hdγ_d.hasDerivAt
    have hd2 := (hy_d.add (hv_cd.mul hq_cd)).const_mul (-2)
    rw [hre_fun] at hd1
    linarith [hd1.unique hd2]
  have hypp_eq : ypp = 2 * (xp + (p * xp + q * yp) * p + v z * (rxx * xp + rxy * yp)) := by
    have hd1 : HasDerivAt (fun s ↦ (deriv γ s).im) ypp t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hdγ_d.hasDerivAt
    have hd2 := (hx_d.add (hv_cd.mul hp_cd)).const_mul 2
    rw [him_fun] at hd1
    linarith [hd1.unique hd2]
  set IIv := rxx * xp ^ 2 + 2 * rxy * xp * yp + ryy * yp ^ 2
  set gpSq := xp ^ 2 + yp ^ 2 + (p * xp + q * yp) ^ 2
  have hgp_pos : 0 < gpSq := gpSq_pos_of_deriv_ne (v := v) (B.deriv_ne j t)
  have hW_pos : 0 < W := cAreaElem_pos v z
  have hW_ne : W ≠ 0 := hW_pos.ne'
  have hW2 : W ^ 2 = 1 + p ^ 2 + q ^ 2 := sq_cAreaElem v z
  have hr2 : z.re ^ 2 + z.im ^ 2 + v z ^ 2 = r ^ 2 := by
    have h := B.sqDist_eq j t
    rw [cSqDist_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
    linear_combination h
  have hmiracle :
      r ^ 2 * geodCurvSpeed v γ t - PaperLib.Green.fluxFun (tanPosX v) (tanPosY v) γ t =
        2 * (v z - z.re * p - z.im * q) ^ 2 / W +
          2 * r ^ 2 * (v z - z.re * p - z.im * q) * (IIv / (W * gpSq)) := by
    rw [PaperLib.Green.fluxFun_apply]
    dsimp only [geodCurvSpeed, tanPosX, tanPosY]
    change r ^ 2 * (((xp * ypp - yp * xpp) * W ^ 2 + (q * xp - p * yp) * IIv) / (W * gpSq)) -
        (((1 + q ^ 2) * (z.re + v z * p) - p * q * (z.im + v z * q)) / W * yp -
          (-p * q * (z.re + v z * p) + (1 + p ^ 2) * (z.im + v z * q)) / W * xp) =
      2 * (v z - z.re * p - z.im * q) ^ 2 / W +
        2 * r ^ 2 * (v z - z.re * p - z.im * q) * (IIv / (W * gpSq))
    field_simp [hW_ne, hgp_pos.ne']
    rw [hxpp_eq, hypp_eq, hxp_eq, hyp_eq]
    dsimp only [IIv, gpSq]
    rw [hxp_eq, hyp_eq, ← hr2, hW2]
    ring
  have h1_nn : 0 ≤ 2 * (v z - z.re * p - z.im * q) ^ 2 / W :=
    div_nonneg (by positivity) hW_pos.le
  have hsup : |v z - z.re * p - z.im * q| ≤ r * W :=
    abs_supportFun_le hr.le (B.sqDist_eq j t).le
  have hII : |IIv / (W * gpSq)| ≤ √(cEnergy v z) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (sq_secondFundForm_le_cEnergy (v := v) z xp yp hgp_pos)
  have hterm2 :
      |2 * r ^ 2 * (v z - z.re * p - z.im * q) * (IIv / (W * gpSq))| ≤
        2 * r ^ 3 * W * √(cEnergy v z) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * r ^ 2)]
    calc 2 * r ^ 2 * |v z - z.re * p - z.im * q| * |IIv / (W * gpSq)|
        ≤ 2 * r ^ 2 * (r * W) * √(cEnergy v z) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsup (by positivity)) hII
            (abs_nonneg _) (by positivity)
      _ = 2 * r ^ 3 * W * √(cEnergy v z) := by ring
  linarith [neg_abs_le (2 * r ^ 2 * (v z - z.re * p - z.im * q) * (IIv / (W * gpSq)))]

end TangentialPositionFlux

/-! ### Part 3: Coarea-averaged smooth area–curvature inequality -/

section SmoothCoareaBound

private theorem closure_cOriginComp_subset {v : ℂ → ℝ} (hv : Continuous v)
    (hv0 : v 0 = 0) {r r_b : ℝ} (hr : 0 < r) (hlt : r < r_b) :
    closure (cOriginComp v r) ⊆ cOriginComp v r_b := by
  have hpre : IsPreconnected (closure (cOriginComp v r)) := by
    have hp : IsPreconnected (cOriginComp v r) := by
      rw [cOriginComp_def]; exact isPreconnected_connectedComponentIn
    exact hp.closure
  have hsub : closure (cOriginComp v r) ⊆ {z : ℂ | cSqDist v z < r_b ^ 2} := by
    have hle : closure (cOriginComp v r) ⊆ {z : ℂ | cSqDist v z ≤ r ^ 2} := by
      have hcont : Continuous (cSqDist v) := by
        rw [show cSqDist v = fun z ↦ ‖z‖ ^ 2 + v z ^ 2 from funext (cSqDist_apply v)]
        exact (continuous_norm.pow 2).add (hv.pow 2)
      refine (isClosed_le hcont continuous_const).closure_subset_iff.mpr fun z hz ↦ ?_
      rw [cOriginComp_def] at hz
      exact le_of_lt (connectedComponentIn_subset _ _ hz)
    intro z hz
    exact lt_of_le_of_lt (hle hz) ((sq_lt_sq₀ hr.le (hr.trans hlt).le).mpr hlt)
  conv_rhs => rw [cOriginComp_def]
  exact hpre.subset_connectedComponentIn (subset_closure (zero_mem_cOriginComp hv0 hr)) hsub

private theorem normDet_adjoint_fderiv_cDist {v : ℂ → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    {z : ℂ} (hpos : 0 < cSqDist v z) :
    DifferentiableAt ℝ (cDist v) z ∧
      (fderiv ℝ (cDist v) z).adjoint.normDet = ‖cGradF v z‖ / (2 * cDist v z) := by
  have hF_d : DifferentiableAt ℝ (cSqDist v) z := (contDiff_cSqDist hv).differentiable (by simp) z
  have hfd : HasFDerivAt (cDist v) ((2 * cDist v z)⁻¹ • fderiv ℝ (cSqDist v) z) z := by
    rw [show cDist v = fun w ↦ √(cSqDist v w) from funext (cDist_apply v)]
    exact hasFDerivAt_sqrt_real hF_d.hasFDerivAt hpos.ne'
  refine ⟨hfd.differentiableAt, ?_⟩
  have hcd_pos : 0 < cDist v z := by rw [cDist_apply]; exact Real.sqrt_pos.mpr hpos
  rw [ContinuousLinearMap.normDet_adjoint_eq_norm, hfd.fderiv, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (mul_pos two_pos hcd_pos)), inv_mul_eq_div]
  congr 1
  have hclm : fderiv ℝ (cSqDist v) z = innerSL ℝ (cGradF v z) := by
    ext w
    rw [fderiv_cSqDist_eq_grad_dot (hv.differentiable (by simp) z) w, innerSL_apply_apply,
      Complex.inner]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  rw [hclm, innerSL_apply_norm]

/-- **Smooth coarea-averaged area–curvature bound** on origin components `Ω₀(v, r)` for smooth
`v : ℂ → ℝ` with `v 0 = 0` and radii `0 < r_a < r_b`. -/
theorem smooth_coarea_area_curvature_bound {v : ℂ → ℝ} {r_a r_b : ℝ}
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hv0 : v 0 = 0) (hra : 0 < r_a) (hlab : r_a < r_b) :
    2 * cOriginArea v r_a / r_b ^ 2 ≤
      2 * Real.pi +
      (1 / r_a) * (∫ z in cOriginComp v r_b, |cMeanCurv v z| * cAreaElem v z) +
      (∫ z in cOriginComp v r_b, max (-cGaussCurv v z) 0 * cAreaElem v z) +
      (1 / (r_b - r_a)) * (∫ z in cOriginComp v r_b, √(cEnergy v z) * cAreaElem v z) := by
  have hrb : 0 < r_b := hra.trans hlab
  have hW_c : Continuous (cAreaElem v) := (contDiff_cAreaElem_top hv).continuous
  have hK_c : Continuous (cGaussCurv v) := continuous_cGaussCurv_top hv
  have hH_c : Continuous (cMeanCurv v) := continuous_cMeanCurv_top hv
  have hE_c : Continuous (cEnergy v) := continuous_cEnergy_top hv
  have hdist_c : Continuous (cDist v) := by
    rw [show cDist v = fun z ↦ √(cSqDist v z) from funext (cDist_apply v)]
    exact (contDiff_cSqDist hv).continuous.sqrt
  have hgrad_c : Continuous (cGradF v) := (contDiff_cGradF hv).continuous
  -- Regular annulus set `S_reg` for the real weighted coarea formula of `cDist v`.
  let S_reg : Set ℂ :=
    cOriginComp v r_b ∩ {z : ℂ | r_a < cDist v z} ∩ {z : ℂ | cDist v z < r_b} ∩
      {z : ℂ | cGradF v z ≠ 0}
  have hS_open : IsOpen S_reg :=
    (((isOpen_cOriginComp hv.continuous r_b).inter (isOpen_lt continuous_const hdist_c)).inter
      (isOpen_lt hdist_c continuous_const)).inter (isOpen_ne_fun hgrad_c continuous_const)
  have hS_meas : NullMeasurableSet S_reg volume := hS_open.measurableSet.nullMeasurableSet
  have hS_pos : ∀ z ∈ S_reg, 0 < cSqDist v z := fun z hz ↦ by
    have hlt : 0 < cDist v z := hra.trans hz.1.1.2
    rw [cDist_apply] at hlt; exact Real.sqrt_pos.mp hlt
  have hS_diff : ∀ z ∈ S_reg, DifferentiableAt ℝ (cDist v) z := fun z hz ↦
    (normDet_adjoint_fderiv_cDist hv (hS_pos z hz)).1
  have hS_surj : ∀ z ∈ S_reg, Surjective (fderiv ℝ (cDist v) z) := by
    intro z hz y
    have hnd := (normDet_adjoint_fderiv_cDist hv (hS_pos z hz)).2
    rw [ContinuousLinearMap.normDet_adjoint_eq_norm] at hnd
    have hfd_ne : fderiv ℝ (cDist v) z ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hnd
      have hpos : 0 < ‖cGradF v z‖ / (2 * cDist v z) :=
        div_pos (norm_pos_iff.mpr hz.2) (mul_pos two_pos (hra.trans hz.1.1.2))
      linarith
    obtain ⟨w, hw⟩ : ∃ w : ℂ, fderiv ℝ (cDist v) z w ≠ 0 := by
      by_contra hall; push Not at hall; exact hfd_ne (ContinuousLinearMap.ext hall)
    refine ⟨(y / fderiv ℝ (cDist v) z w) • w, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hw]
  -- Nonnegative measurable weight `g : ℂ → ℝ≥0`,
  -- equal to `(2 r / ‖∇F‖) W √E` on `S_reg`.
  let g_real : ℂ → ℝ := fun z ↦
    if cGradF v z = 0 then 0 else
      (2 * cDist v z / ‖cGradF v z‖) * (cAreaElem v z * √(cEnergy v z))
  have hg_nn : ∀ z, 0 ≤ g_real z := fun z ↦ by
    dsimp only [g_real]; split_ifs
    · exact le_rfl
    · have hd_nn : 0 ≤ cDist v z := by rw [cDist_apply]; exact Real.sqrt_nonneg _
      have hW_nn : 0 ≤ cAreaElem v z := (cAreaElem_pos v z).le
      positivity
  let g : ℂ → ℝ≥0 := fun z ↦ ⟨g_real z, hg_nn z⟩
  have hg_meas : Measurable g :=
    Measurable.nonnegMk
      (Measurable.ite (isClosed_eq hgrad_c continuous_const).measurableSet measurable_const
        (((measurable_const.mul hdist_c.measurable).div hgrad_c.norm.measurable).mul
          (hW_c.measurable.mul hE_c.sqrt.measurable)))
      hg_nn
  have hjac_eq : ∀ z ∈ S_reg,
      (fderiv ℝ (cDist v) z).adjoint.normDet * (g z : ℝ) =
        cAreaElem v z * √(cEnergy v z) := by
    intro z hz
    rw [(normDet_adjoint_fderiv_cDist hv (hS_pos z hz)).2]
    change ‖cGradF v z‖ / (2 * cDist v z) * g_real z = _
    have hgn0 : cGradF v z ≠ 0 := hz.2
    dsimp only [g_real]; simp only [hgn0, ↓reduceIte]
    have hgn : ‖cGradF v z‖ ≠ 0 := norm_ne_zero_iff.mpr hgn0
    have hdn : cDist v z ≠ 0 := (hra.trans hz.1.1.2).ne'
    field_simp [hgn, hdn]
  have hS_sub_rb : S_reg ⊆ cOriginComp v r_b := fun z hz ↦ hz.1.1.1
  have hrb_sub_cl : cOriginComp v r_b ⊆ closedBall 0 r_b :=
    (cOriginComp_subset_ball hrb).trans ball_subset_closedBall
  have hInt_E_rb : IntegrableOn (fun z ↦ √(cEnergy v z) * cAreaElem v z) (cOriginComp v r_b) :=
    ((hE_c.sqrt.mul hW_c).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 r_b)).mono_set hrb_sub_cl
  have hInt_H_rb : IntegrableOn (fun z ↦ |cMeanCurv v z| * cAreaElem v z) (cOriginComp v r_b) :=
    ((hH_c.abs.mul hW_c).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 r_b)).mono_set hrb_sub_cl
  have hInt_K_rb : IntegrableOn (fun z ↦ max (-cGaussCurv v z) 0 * cAreaElem v z)
      (cOriginComp v r_b) :=
    (((hK_c.neg.max continuous_const).mul hW_c).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 r_b)).mono_set hrb_sub_cl
  have hInt_jac : IntegrableOn (fun z ↦ (fderiv ℝ (cDist v) z).adjoint.normDet * (g z : ℝ))
      S_reg :=
    ((hInt_E_rb.mono_set hS_sub_rb).congr_fun (fun z _ ↦ mul_comm _ _)
      hS_open.measurableSet).congr_fun (fun z hz ↦ (hjac_eq z hz).symm) hS_open.measurableSet
  have hdim : Module.finrank ℝ ℂ - Module.finrank ℝ ℝ = 1 := by
    rw [Complex.finrank_real_complex, Module.finrank_self]
  let Φ : ℝ → ℝ := fun r ↦ ∫ z in S_reg ∩ (cDist v) ⁻¹' {r}, (g z : ℝ) ∂μHE[1]
  have hΦ_int : Integrable Φ volume := by
    simpa only [hdim] using
      integrable_setIntegral_fiber_of_integrableOn_normDet_adjoint_fderiv_smul
        hS_meas hS_diff hS_surj hInt_jac
  have hΦ_ae_fiber : ∀ᵐ r ∂volume,
      IntegrableOn (fun z ↦ (g z : ℝ)) (S_reg ∩ (cDist v) ⁻¹' {r}) μHE[1] := by
    simpa only [hdim] using
      ae_integrableOn_fiber_of_integrableOn_normDet_adjoint_fderiv_smul
        hS_meas hS_diff hS_surj hInt_jac
  have hcoarea : (∫ r in Ioo r_a r_b, Φ r) ≤
      ∫ z in cOriginComp v r_b, √(cEnergy v z) * cAreaElem v z := by
    have hco := integral_normDet_adjoint_fderiv_smul_eq_integral_setIntegral_fiber
      hS_meas hS_diff hS_surj hInt_jac
    simp only [hdim] at hco
    have h1 : (∫ r in Ioo r_a r_b, Φ r) ≤ ∫ r : ℝ, Φ r := by
      have hle := setIntegral_mono_set hΦ_int.integrableOn
        (Eventually.of_forall fun r ↦ integral_nonneg fun z ↦ (g z).coe_nonneg)
        (Eventually.of_forall (subset_univ (Ioo r_a r_b)))
      rwa [setIntegral_univ] at hle
    have h2 : (∫ r : ℝ, Φ r) = ∫ z in S_reg, √(cEnergy v z) * cAreaElem v z := by
      rw [← hco]
      refine setIntegral_congr_fun hS_open.measurableSet fun z hz ↦ ?_
      rw [smul_eq_mul, hjac_eq z hz, mul_comm]
    have h3 : (∫ z in S_reg, √(cEnergy v z) * cAreaElem v z) ≤
        ∫ z in cOriginComp v r_b, √(cEnergy v z) * cAreaElem v z :=
      setIntegral_mono_set hInt_E_rb
        (Eventually.of_forall fun z ↦ mul_nonneg (Real.sqrt_nonneg _) (cAreaElem_pos v z).le)
        (Eventually.of_forall hS_sub_rb)
    linarith
  set C₀ : ℝ :=
    2 * Real.pi +
      (1 / r_a) * (∫ z in cOriginComp v r_b, |cMeanCurv v z| * cAreaElem v z) +
      (∫ z in cOriginComp v r_b, max (-cGaussCurv v z) 0 * cAreaElem v z)
  have hae_bound : ∀ᵐ r ∂volume.restrict (Ioo r_a r_b),
      2 * cOriginArea v r_a / r_b ^ 2 ≤ C₀ + Φ r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (ae_regular_cSqDist_radius hv), ae_restrict_of_ae hΦ_ae_fiber]
      with r hr_ioo hreg hfib
    have hr : 0 < r := hra.trans hr_ioo.1
    obtain ⟨B⟩ := exists_regularLevelBoundary hv hv0 hr (hreg hr)
    have hsub_r_rb : cOriginComp v r ⊆ cOriginComp v r_b := cOriginComp_mono hr hr_ioo.2.le
    have harea_mono : cOriginArea v r_a ≤ cOriginArea v r :=
      cOriginArea_mono (hv.of_le (by simp)) hra hr_ioo.1.le
    -- Part A: Flux–divergence lower bound on `2 * cOriginArea v r`.
    have hdiv_bound : 2 * cOriginArea v r ≤
        (∑ j : Fin B.count, ∫ t in (0 : ℝ)..B.period j,
          PaperLib.Green.fluxFun (tanPosX v) (tanPosY v) (B.curve j) t) +
        r * ∫ z in cOriginComp v r_b, |cMeanCurv v z| * cAreaElem v z := by
      rw [green_flux_cOriginComp hv.continuous hr B (contDiff_tanPosX hv).contDiffOn
        (contDiff_tanPosY hv).contDiffOn]
      have hW_int : IntegrableOn (cAreaElem v) (cOriginComp v r) :=
        (hW_c.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
          ((cOriginComp_subset_ball hr).trans ball_subset_closedBall)
      have hH_int_r : IntegrableOn (fun z ↦ |cMeanCurv v z| * cAreaElem v z) (cOriginComp v r) :=
        hInt_H_rb.mono_set hsub_r_rb
      have hdiv_int :
          IntegrableOn (PaperLib.Green.planarDiv (tanPosX v) (tanPosY v)) (cOriginComp v r) := by
        rw [show PaperLib.Green.planarDiv (tanPosX v) (tanPosY v) = fun z ↦
            2 * cAreaElem v z + (v z - z.re * cDerivX v z - z.im * cDerivY v z) * cMeanCurv v z
          from funext (planarDiv_tanPos hv)]
        have hcont : Continuous (fun z ↦ 2 * cAreaElem v z +
            (v z - z.re * cDerivX v z - z.im * cDerivY v z) * cMeanCurv v z) :=
          (continuous_const.mul hW_c).add
            (((hv.continuous.sub
              (Complex.continuous_re.mul (contDiff_cDerivX_top hv).continuous)).sub
              (Complex.continuous_im.mul (contDiff_cDerivY_top hv).continuous)).mul hH_c)
        exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
          ((cOriginComp_subset_ball hr).trans ball_subset_closedBall)
      have hle1 : 2 * cOriginArea v r ≤
          (∫ z in cOriginComp v r, PaperLib.Green.planarDiv (tanPosX v) (tanPosY v) z) +
          r * ∫ z in cOriginComp v r, |cMeanCurv v z| * cAreaElem v z := by
        rw [cOriginArea_def, ← integral_const_mul, ← integral_const_mul,
          ← integral_add hdiv_int (hH_int_r.const_mul r)]
        refine setIntegral_mono_on (hW_int.const_mul 2) (hdiv_int.add (hH_int_r.const_mul r))
          (isOpen_cOriginComp hv.continuous r).measurableSet fun z hz ↦ ?_
        rw [planarDiv_tanPos hv z]
        have hsq : cSqDist v z ≤ r ^ 2 := by
          rw [cOriginComp_def] at hz; exact le_of_lt (connectedComponentIn_subset _ _ hz)
        have habs : |(v z - z.re * cDerivX v z - z.im * cDerivY v z) * cMeanCurv v z| ≤
            r * (|cMeanCurv v z| * cAreaElem v z) := by
          rw [abs_mul]
          calc |v z - z.re * cDerivX v z - z.im * cDerivY v z| * |cMeanCurv v z|
              ≤ (r * cAreaElem v z) * |cMeanCurv v z| :=
                mul_le_mul_of_nonneg_right (abs_supportFun_le hr.le hsq) (abs_nonneg _)
            _ = r * (|cMeanCurv v z| * cAreaElem v z) := by ring
        linarith [neg_abs_le ((v z - z.re * cDerivX v z - z.im * cDerivY v z) * cMeanCurv v z)]
      have hmonoH : (∫ z in cOriginComp v r, |cMeanCurv v z| * cAreaElem v z) ≤
          ∫ z in cOriginComp v r_b, |cMeanCurv v z| * cAreaElem v z :=
        setIntegral_mono_set hInt_H_rb
          (Eventually.of_forall fun z ↦ mul_nonneg (abs_nonneg _) (cAreaElem_pos v z).le)
          (Eventually.of_forall hsub_r_rb)
      nlinarith
    -- Part B: Boundary flux bounded by `r² * (geodCurvSpeed + 2 r W √E)`.
    have hflux_le :
        (∑ j : Fin B.count, ∫ t in (0 : ℝ)..B.period j,
          PaperLib.Green.fluxFun (tanPosX v) (tanPosY v) (B.curve j) t) ≤
        r ^ 2 * (∑ j : Fin B.count, ∫ t in (0 : ℝ)..B.period j,
          geodCurvSpeed v (B.curve j) t) +
        r ^ 2 * (∑ j : Fin B.count, ∫ t in (0 : ℝ)..B.period j,
          2 * r * cAreaElem v (B.curve j t) * √(cEnergy v (B.curve j t))) := by
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hdγ_c : Continuous (deriv (B.curve j)) := (contDiff_one_deriv (B.contDiff j)).continuous
      have hddγ_c : Continuous (deriv (deriv (B.curve j))) :=
        (contDiff_one_deriv (B.contDiff j)).continuous_deriv le_rfl
      have hflux_c : Continuous (PaperLib.Green.fluxFun (tanPosX v) (tanPosY v) (B.curve j)) := by
        rw [show PaperLib.Green.fluxFun (tanPosX v) (tanPosY v) (B.curve j) = fun t ↦
            tanPosX v (B.curve j t) * (deriv (B.curve j) t).im -
              tanPosY v (B.curve j t) * (deriv (B.curve j) t).re
          from funext (PaperLib.Green.fluxFun_apply _ _ _)]
        exact (((contDiff_tanPosX hv).continuous.comp (B.contDiff j).continuous).mul
          (Complex.continuous_im.comp hdγ_c)).sub
          (((contDiff_tanPosY hv).continuous.comp (B.contDiff j).continuous).mul
            (Complex.continuous_re.comp hdγ_c))
      have hgc_c : Continuous (geodCurvSpeed v (B.curve j)) := by
        have hpx_c := (contDiff_cDerivX_top hv).continuous.comp (B.contDiff j).continuous
        have hpy_c := (contDiff_cDerivY_top hv).continuous.comp (B.contDiff j).continuous
        have hxx_c := (contDiff_cDerivXX hv).continuous.comp (B.contDiff j).continuous
        have hxy_c := (contDiff_cDerivXY hv).continuous.comp (B.contDiff j).continuous
        have hyy_c := (contDiff_cDerivYY hv).continuous.comp (B.contDiff j).continuous
        have hWj_c := hW_c.comp (B.contDiff j).continuous
        have hxp := Complex.continuous_re.comp hdγ_c
        have hyp := Complex.continuous_im.comp hdγ_c
        have hxpp := Complex.continuous_re.comp hddγ_c
        have hypp := Complex.continuous_im.comp hddγ_c
        have hII : Continuous (fun t ↦ cDerivXX v (B.curve j t) * (deriv (B.curve j) t).re ^ 2 +
            2 * cDerivXY v (B.curve j t) * (deriv (B.curve j) t).re * (deriv (B.curve j) t).im +
            cDerivYY v (B.curve j t) * (deriv (B.curve j) t).im ^ 2) :=
          ((hxx_c.mul (hxp.pow 2)).add (((continuous_const.mul hxy_c).mul hxp).mul hyp)).add
            (hyy_c.mul (hyp.pow 2))
        have hgp : Continuous (fun t ↦
            (deriv (B.curve j) t).re ^ 2 + (deriv (B.curve j) t).im ^ 2 +
            (cDerivX v (B.curve j t) * (deriv (B.curve j) t).re +
              cDerivY v (B.curve j t) * (deriv (B.curve j) t).im) ^ 2) :=
          ((hxp.pow 2).add (hyp.pow 2)).add (((hpx_c.mul hxp).add (hpy_c.mul hyp)).pow 2)
        refine (((((hxp.mul hypp).sub (hyp.mul hxpp)).mul (hWj_c.pow 2)).add
          (((hpy_c.mul hxp).sub (hpx_c.mul hyp)).mul hII)).div (hWj_c.mul hgp)) fun t ↦
          mul_ne_zero (cAreaElem_pos v _).ne' (gpSq_pos_of_deriv_ne (v := v) (B.deriv_ne j t)).ne'
      have herr_c : Continuous (fun t ↦
          2 * r * cAreaElem v (B.curve j t) * √(cEnergy v (B.curve j t))) :=
        (continuous_const.mul (hW_c.comp (B.contDiff j).continuous)).mul
          (hE_c.sqrt.comp (B.contDiff j).continuous)
      rw [← intervalIntegral.integral_add (hgc_c.intervalIntegrable _ _)
        (herr_c.intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (B.period_pos j).le
        (hflux_c.intervalIntegrable _ _)
        (((hgc_c.add herr_c).const_mul (r ^ 2)).intervalIntegrable _ _) fun t _ ↦ ?_
      linarith [fluxFun_tanPos_le_geodCurv hv hr B j t]
    -- Part C: Bound the boundary error sum by `Φ r` via the curve area formula.
    have herr_le_Φ :
        (∑ j : Fin B.count, ∫ t in (0 : ℝ)..B.period j,
          2 * r * cAreaElem v (B.curve j t) * √(cEnergy v (B.curve j t))) ≤ Φ r := by
      have hterm_le : ∀ j : Fin B.count,
          ENNReal.ofReal (∫ t in (0 : ℝ)..B.period j,
            2 * r * cAreaElem v (B.curve j t) * √(cEnergy v (B.curve j t))) ≤
          ∫⁻ y in B.curve j '' uIcc 0 (B.period j), (g y : ℝ≥0∞) ∂μHE[1] := by
        intro j
        set T := B.period j
        set γ := B.curve j
        have hT : 0 < T := B.period_pos j
        have hdγ_c : Continuous (deriv γ) := (contDiff_one_deriv (B.contDiff j)).continuous
        obtain ⟨M_lip, hM_lip⟩ :=
          (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hdγ_c.continuousOn
        set K_lip : ℝ≥0 := ⟨max M_lip 0, le_max_right _ _⟩
        have hlip : LipschitzOnWith K_lip γ (Icc 0 T) :=
          Convex.lipschitzOnWith_of_nnNorm_deriv_le
            (fun t _ ↦ (B.contDiff j).differentiable (by simp) t)
            (fun t ht ↦ by
              rw [← NNReal.coe_le_coe, coe_nnNorm]
              exact (hM_lip t ht).trans (le_max_left _ _))
            (convex_Icc 0 T)
        have hspeed : ∀ t : ℝ,
            2 * r * cAreaElem v (γ t) * √(cEnergy v (γ t)) =
              ‖deriv γ t‖ * (g (γ t) : ℝ) := by
          intro t
          have hd_eq : cDist v (γ t) = r := by
            rw [cDist_apply, B.sqDist_eq j t, Real.sqrt_sq hr.le]
          have hgn : cGradF v (γ t) ≠ 0 := by
            have hne := B.deriv_ne j t; rw [B.deriv_eq j t, cHamField_apply] at hne
            exact right_ne_zero_of_mul hne
          change _ = ‖deriv γ t‖ * g_real (γ t)
          dsimp only [g_real]
          simp only [hgn, ↓reduceIte]
          rw [hd_eq, B.deriv_eq j t, norm_cHamField]
          have hgn' : ‖cGradF v (γ t)‖ ≠ 0 := norm_ne_zero_iff.mpr hgn
          field_simp [hgn']; ring
        let gp : ℝ → ℝ≥0∞ := (Ico 0 T).indicator (fun t ↦ (g (γ t) : ℝ≥0∞))
        have hgp_meas : Measurable gp :=
          (hg_meas.coe_nnreal_ennreal.comp (B.contDiff j).continuous.measurable).indicator
            measurableSet_Ico
        have hLHS_eq : ENNReal.ofReal (∫ t in (0 : ℝ)..T,
              2 * r * cAreaElem v (γ t) * √(cEnergy v (γ t))) =
            ∫⁻ t in Icc 0 T, ‖deriv γ t‖ₑ * gp t := by
          rw [intervalIntegral.integral_of_le hT.le, setIntegral_congr_set Ioc_ae_eq_Icc]
          have hcont_int :
              Continuous (fun t ↦ 2 * r * cAreaElem v (γ t) * √(cEnergy v (γ t))) :=
            (continuous_const.mul (hW_c.comp (B.contDiff j).continuous)).mul
              (hE_c.sqrt.comp (B.contDiff j).continuous)
          rw [ofReal_integral_eq_lintegral_ofReal
            (hcont_int.continuousOn.integrableOn_compact isCompact_Icc)
            (Eventually.of_forall fun t ↦ mul_nonneg (mul_nonneg (by positivity)
              (cAreaElem_pos v _).le) (Real.sqrt_nonneg _))]
          refine setLIntegral_congr_fun_ae measurableSet_Icc ?_
          filter_upwards [volume.ae_ne T] with t htT ht_icc
          have ht_ico : t ∈ Ico 0 T := ⟨ht_icc.1, lt_of_le_of_ne ht_icc.2 htT⟩
          rw [hspeed t, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm,
            ENNReal.ofReal_coe_nnreal]
          dsimp only [gp]; rw [Set.indicator_of_mem ht_ico]
        rw [hLHS_eq, hlip.lintegral_enorm_deriv_mul_eq_lintegral_tsum hgp_meas]
        have himg_eq : γ '' Ico 0 T = γ '' uIcc 0 T := by
          rw [uIcc_of_le hT.le]
          refine Subset.antisymm (image_mono Ico_subset_Icc_self) ?_
          rintro y ⟨t, ht, rfl⟩
          rcases ht.2.eq_or_lt with rfl | hlt
          · exact ⟨0, ⟨le_rfl, hT⟩, by simpa using (B.periodic j 0).symm⟩
          · exact ⟨t, ⟨ht.1, hlt⟩, rfl⟩
        have htsum_eq : ∀ y : ℂ,
            (∑' t : ↥(Icc 0 T ∩ γ ⁻¹' {y}), gp t) =
              (γ '' uIcc 0 T).indicator (fun z ↦ (g z : ℝ≥0∞)) y := by
          intro y
          by_cases hy : y ∈ γ '' Ico 0 T
          · obtain ⟨t₀, ht₀, rfl⟩ := hy
            rw [Set.indicator_of_mem (himg_eq ▸ ⟨t₀, ht₀, rfl⟩)]
            let a₀ : ↥(Icc 0 T ∩ γ ⁻¹' {γ t₀}) :=
              ⟨t₀, ⟨Ico_subset_Icc_self ht₀, rfl⟩⟩
            rw [tsum_eq_single a₀]
            · dsimp only [gp, a₀]; rw [Set.indicator_of_mem ht₀]
            · intro b hb; dsimp only [gp]
              by_cases hb_ico : b.val ∈ Ico 0 T
              · have hbeq : B.curve j b.val = B.curve j t₀ := b.property.2
                exact absurd (Subtype.ext (B.injOn j hb_ico ht₀ hbeq)) hb
              · rw [Set.indicator_of_notMem hb_ico]
          · rw [Set.indicator_of_notMem (himg_eq ▸ hy)]
            refine tsum_eq_zero_iff.mpr fun b ↦ ?_
            dsimp only [gp]
            by_cases hb_ico : b.val ∈ Ico 0 T
            · exact absurd ⟨b.val, hb_ico, b.property.2⟩ hy
            · rw [Set.indicator_of_notMem hb_ico]
        simp_rw [htsum_eq]
        rw [lintegral_indicator
          (isCompact_uIcc.image (B.contDiff j).continuous).isClosed.measurableSet]
      have hfr_sub : frontier (cOriginComp v r) ⊆ S_reg ∩ (cDist v) ⁻¹' {r} := by
        intro z hz
        have hsq : cSqDist v z = r ^ 2 :=
          cSqDist_eq_of_mem_frontier_cOriginComp hv.continuous hr hz
        have hd_eq : cDist v z = r := by rw [cDist_apply, hsq, Real.sqrt_sq hr.le]
        exact ⟨⟨⟨⟨closure_cOriginComp_subset hv.continuous hv0 hr hr_ioo.2
            (frontier_subset_closure hz), by simpa [hd_eq] using hr_ioo.1⟩,
          by simpa [hd_eq] using hr_ioo.2⟩,
          cGradF_ne_zero_of_fderiv_ne_zero (hv.differentiable (by simp) z)
            (hreg hr z hsq)⟩, hd_eq⟩
      have hsum_nn : ∀ j : Fin B.count,
          0 ≤ ∫ t in (0 : ℝ)..B.period j,
            2 * r * cAreaElem v (B.curve j t) * √(cEnergy v (B.curve j t)) := fun j ↦
        intervalIntegral.integral_nonneg (B.period_pos j).le fun t _ ↦
          mul_nonneg (mul_nonneg (by positivity) (cAreaElem_pos v _).le) (Real.sqrt_nonneg _)
      have henn : ENNReal.ofReal
            (∑ j : Fin B.count, ∫ t in (0 : ℝ)..B.period j,
              2 * r * cAreaElem v (B.curve j t) * √(cEnergy v (B.curve j t))) ≤
          ENNReal.ofReal (Φ r) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hsum_nn j)]
        have h1 : (∑ j : Fin B.count, ENNReal.ofReal (∫ t in (0 : ℝ)..B.period j,
              2 * r * cAreaElem v (B.curve j t) * √(cEnergy v (B.curve j t)))) ≤
            ∑ j : Fin B.count,
              ∫⁻ y in B.curve j '' uIcc 0 (B.period j), (g y : ℝ≥0∞) ∂μHE[1] :=
          Finset.sum_le_sum fun j _ ↦ hterm_le j
        have h2 : (∑ j : Fin B.count,
              ∫⁻ y in B.curve j '' uIcc 0 (B.period j), (g y : ℝ≥0∞) ∂μHE[1]) =
            ∫⁻ y in ⋃ j : Fin B.count, B.curve j '' uIcc 0 (B.period j),
              (g y : ℝ≥0∞) ∂μHE[1] := by
          have hU : (⋃ j : Fin B.count, B.curve j '' uIcc 0 (B.period j)) =
              ⋃ j ∈ (Finset.univ : Finset (Fin B.count)), B.curve j '' uIcc 0 (B.period j) := by
            simp
          symm
          rw [hU, lintegral_biUnion_finset]
          · intro i _ j _ hij; exact B.disjoint_traces i j hij
          · intro j _
            exact (isCompact_uIcc.image (B.contDiff j).continuous).isClosed.measurableSet
        have h3 : (∫⁻ y in ⋃ j : Fin B.count, B.curve j '' uIcc 0 (B.period j),
              (g y : ℝ≥0∞) ∂μHE[1]) ≤
            ∫⁻ y in S_reg ∩ (cDist v) ⁻¹' {r}, (g y : ℝ≥0∞) ∂μHE[1] := by
          rw [B.iUnion_traces_eq_frontier]; exact lintegral_mono_set hfr_sub
        have h4 : (∫⁻ y in S_reg ∩ (cDist v) ⁻¹' {r}, (g y : ℝ≥0∞) ∂μHE[1]) =
            ENNReal.ofReal (Φ r) := lintegral_coe_eq_integral g hfib
        exact h1.trans (h2.le.trans (h3.trans h4.le))
      exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun z ↦ (g z).coe_nonneg)).mp henn
    -- Combine Parts A, B, C, and `sum_integral_geodCurvSpeed_le`, then divide by `r²`.
    have hGB := sum_integral_geodCurvSpeed_le hv hr B
    have hK_mono : (∫ z in cOriginComp v r, max (-cGaussCurv v z) 0 * cAreaElem v z) ≤
        ∫ z in cOriginComp v r_b, max (-cGaussCurv v z) 0 * cAreaElem v z :=
      setIntegral_mono_set hInt_K_rb
        (Eventually.of_forall fun z ↦ mul_nonneg (le_max_right _ _) (cAreaElem_pos v z).le)
        (Eventually.of_forall hsub_r_rb)
    have hcomb : 2 * cOriginArea v r_a ≤
        r ^ 2 * (2 * Real.pi +
          (∫ z in cOriginComp v r_b, max (-cGaussCurv v z) 0 * cAreaElem v z) + Φ r) +
        r * ∫ z in cOriginComp v r_b, |cMeanCurv v z| * cAreaElem v z := by
      nlinarith [sq_nonneg r]
    have hdiv_r2 : 2 * cOriginArea v r_a / r ^ 2 ≤
        2 * Real.pi +
          (1 / r) * (∫ z in cOriginComp v r_b, |cMeanCurv v z| * cAreaElem v z) +
          (∫ z in cOriginComp v r_b, max (-cGaussCurv v z) 0 * cAreaElem v z) + Φ r := by
      rw [div_le_iff₀ (sq_pos_of_pos hr)]
      have hrne : r ≠ 0 := hr.ne'
      have halg : (2 * Real.pi +
          1 / r * (∫ z in cOriginComp v r_b, |cMeanCurv v z| * cAreaElem v z) +
          (∫ z in cOriginComp v r_b, max (-cGaussCurv v z) 0 * cAreaElem v z) + Φ r) * r ^ 2 =
          r ^ 2 * (2 * Real.pi +
            (∫ z in cOriginComp v r_b, max (-cGaussCurv v z) 0 * cAreaElem v z) + Φ r) +
          r * ∫ z in cOriginComp v r_b, |cMeanCurv v z| * cAreaElem v z := by
        field_simp [hrne]; ring
      linarith
    have hH_nn : 0 ≤ ∫ z in cOriginComp v r_b, |cMeanCurv v z| * cAreaElem v z :=
      setIntegral_nonneg (isOpen_cOriginComp hv.continuous r_b).measurableSet fun z _ ↦
        mul_nonneg (abs_nonneg _) (cAreaElem_pos v z).le
    have harea_nn : 0 ≤ cOriginArea v r_a := by
      rw [cOriginArea_def]
      exact setIntegral_nonneg (isOpen_cOriginComp hv.continuous r_a).measurableSet fun z _ ↦
        (cAreaElem_pos v z).le
    have hrb_le : 2 * cOriginArea v r_a / r_b ^ 2 ≤ 2 * cOriginArea v r_a / r ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hr)
        ((sq_le_sq₀ hr.le hrb.le).mpr hr_ioo.2.le)
    have hH_mul : 1 / r * (∫ z in cOriginComp v r_b, |cMeanCurv v z| * cAreaElem v z) ≤
        1 / r_a * (∫ z in cOriginComp v r_b, |cMeanCurv v z| * cAreaElem v z) :=
      mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hra hr_ioo.1.le) hH_nn
    dsimp only [C₀]; linarith
  -- Integrate `2 * cOriginArea v r_a / r_b² ≤ C₀ + Φ r` over `r ∈ Ioo r_a r_b` and divide.
  have hvol_ioo : volume (Ioo r_a r_b) ≠ ⊤ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hint_lhs : IntegrableOn (fun _ : ℝ ↦ 2 * cOriginArea v r_a / r_b ^ 2) (Ioo r_a r_b) :=
    integrableOn_const hvol_ioo
  have hint_rhs : IntegrableOn (fun r : ℝ ↦ C₀ + Φ r) (Ioo r_a r_b) :=
    (integrableOn_const hvol_ioo).add hΦ_int.integrableOn
  have hint_ineq := setIntegral_mono_ae_restrict hint_lhs hint_rhs hae_bound
  rw [setIntegral_const, integral_add (integrableOn_const hvol_ioo) hΦ_int.integrableOn,
    setIntegral_const, smul_eq_mul, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_pos.mpr hlab).le] at hint_ineq
  have hsub_pos : 0 < r_b - r_a := sub_pos.mpr hlab
  have hdiv := div_le_div_of_nonneg_right
    (hint_ineq.trans (add_le_add le_rfl hcoarea)) hsub_pos.le
  have hL : (r_b - r_a) * (2 * cOriginArea v r_a / r_b ^ 2) / (r_b - r_a) =
      2 * cOriginArea v r_a / r_b ^ 2 := by field_simp [hsub_pos.ne']
  have hR : ((r_b - r_a) * C₀ + ∫ z in cOriginComp v r_b, √(cEnergy v z) * cAreaElem v z) /
      (r_b - r_a) =
      C₀ + (1 / (r_b - r_a)) *
        (∫ z in cOriginComp v r_b, √(cEnergy v z) * cAreaElem v z) := by
    field_simp [hsub_pos.ne']
  rw [hL, hR] at hdiv
  exact hdiv

end SmoothCoareaBound

end TauCeti

end
