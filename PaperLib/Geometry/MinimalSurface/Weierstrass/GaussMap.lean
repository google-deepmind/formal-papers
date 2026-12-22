module

public import PaperLib.Geometry.MinimalSurface.Weierstrass.Tangents
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# Orthonormal Moving Frame and Stereographic Gauss Map

Normalizations of the Weierstrass tangent vectors into an orthonormal Darboux--Gauss frame
together with the stereographic Gauss normal map and its differential calculus:

1. **Orthonormal moving frame**: `weierstrassFrameU`, `weierstrassFrameV`, and `weierstrassNormal`,
   right-handed cross-product identities (`e_u × e_v = ν`, `ν × e_u = e_v`, `ν × e_v = -e_u`),
   orthonormality (`orthonormal_weierstrassFrame`), and dyadic decomposition
   `dyad_weierstrassFrame_add_eq_tangentProjector`.
2. **Stereographic Gauss map geometry**: `weierstrassNormal_ne_e3`, `weierstrassNormal_injective`,
   and `range_weierstrassNormal` (`Metric.sphere 0 1 \ {e3}`).
3. **Smoothness and conformal differential pullback**: `contDiff_weierstrassNormal`,
   `differentiable_weierstrassNormal`, `fderiv_weierstrassNormal_apply`,
   `inner_fderiv_weierstrassNormal`, `norm_fderiv_weierstrassNormal`, and coordinate normal
   derivatives `fderiv_weierstrassNormal_one`, `fderiv_weierstrassNormal_I` (with polar forms).

## Main declarations

- `WeierstrassMinimalSurface.weierstrassFrameU`,
  `WeierstrassMinimalSurface.weierstrassFrameV`,
  `WeierstrassMinimalSurface.weierstrassNormal`,
  `WeierstrassMinimalSurface.norm_weierstrassNormal`,
  `WeierstrassMinimalSurface.cross_weierstrassTangentU_weierstrassTangentV`,
  `WeierstrassMinimalSurface.cross_weierstrassFrameU_weierstrassFrameV`,
  `WeierstrassMinimalSurface.orthonormal_weierstrassFrame`,
  `WeierstrassMinimalSurface.dyad_weierstrassFrame_add_eq_tangentProjector`.
- `WeierstrassMinimalSurface.weierstrassNormal_injective`,
  `WeierstrassMinimalSurface.range_weierstrassNormal`,
  `WeierstrassMinimalSurface.contDiff_weierstrassNormal`,
  `WeierstrassMinimalSurface.differentiable_weierstrassNormal`,
  `WeierstrassMinimalSurface.inner_fderiv_weierstrassNormal`,
  `WeierstrassMinimalSurface.norm_fderiv_weierstrassNormal`,
  `WeierstrassMinimalSurface.fderiv_weierstrassNormal_one`,
  `WeierstrassMinimalSurface.fderiv_weierstrassNormal_I`.

## References

* Ande M. Sonnet, Epifanio G. Virga, *Neutral Deformation Modes of Minimal Surfaces*,
  arXiv:2510.12987 (2025) (source licensed under CC BY 4.0).
-/

open Function Matrix WithLp
open scoped ComplexConjugate ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

namespace WeierstrassMinimalSurface

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Orthonormal Tangent Frame and Stereographic Gauss Map -/

section FrameAndGaussMap

private lemma norm_sq_eq_re_sq_add_im_sq (z : ℂ) :
    ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]

public section

/-- Normalized first tangent frame vector `e_u = r_{,u} / |r_{,u}|`. -/
@[expose] def weierstrassFrameU (F : ℂ → ℂ) (w : ℂ) : ℝ³ :=
  (weierstrassMetricFactor F w)⁻¹ • weierstrassTangentU F w

/-- Defining formula for `weierstrassFrameU`. -/
theorem weierstrassFrameU_def (F : ℂ → ℂ) (w : ℂ) :
    weierstrassFrameU F w = (weierstrassMetricFactor F w)⁻¹ • weierstrassTangentU F w := rfl

/-- Normalized second tangent frame vector `e_v = r_{,v} / |r_{,v}|`. -/
@[expose] def weierstrassFrameV (F : ℂ → ℂ) (w : ℂ) : ℝ³ :=
  (weierstrassMetricFactor F w)⁻¹ • weierstrassTangentV F w

/-- Defining formula for `weierstrassFrameV`. -/
theorem weierstrassFrameV_def (F : ℂ → ℂ) (w : ℂ) :
    weierstrassFrameV F w = (weierstrassMetricFactor F w)⁻¹ • weierstrassTangentV F w := rfl

/-- Stereographic Gauss normal vector
`ν(w) = (2 Re w, 2 Im w, ‖w‖² - 1) / (1 + ‖w‖²)` in `ℝ³`. -/
@[expose] def weierstrassNormal (w : ℂ) : ℝ³ :=
  toLp 2 ![(2 * w.re) / (1 + ‖w‖ ^ 2), (2 * w.im) / (1 + ‖w‖ ^ 2),
    (‖w‖ ^ 2 - 1) / (1 + ‖w‖ ^ 2)]

/-- Defining formula for `weierstrassNormal`. -/
theorem weierstrassNormal_def (w : ℂ) :
    weierstrassNormal w =
      toLp 2 ![(2 * w.re) / (1 + ‖w‖ ^ 2), (2 * w.im) / (1 + ‖w‖ ^ 2),
        (‖w‖ ^ 2 - 1) / (1 + ‖w‖ ^ 2)] := rfl

@[simp, grind =]
theorem weierstrassNormal_apply_zero (w : ℂ) :
    weierstrassNormal w 0 = (2 * w.re) / (1 + ‖w‖ ^ 2) := rfl

@[simp, grind =]
theorem weierstrassNormal_apply_one (w : ℂ) :
    weierstrassNormal w 1 = (2 * w.im) / (1 + ‖w‖ ^ 2) := rfl

@[simp, grind =]
theorem weierstrassNormal_apply_two (w : ℂ) :
    weierstrassNormal w 2 = (‖w‖ ^ 2 - 1) / (1 + ‖w‖ ^ 2) := rfl

/-- Ambient basis expansion of `weierstrassNormal w`. -/
theorem weierstrassNormal_eq_smul_e (w : ℂ) :
    weierstrassNormal w =
      (1 / (1 + ‖w‖ ^ 2)) • ((2 * w.re) • e1 + (2 * w.im) • e2 + (‖w‖ ^ 2 - 1) • e3) := by
  ext k; fin_cases k <;> simp [div_eq_inv_mul, mul_comm]

end

private lemma one_add_norm_sq_pos (w : ℂ) : 0 < 1 + ‖w‖ ^ 2 := by positivity

public section

/-- `1 + ‖w‖ ^ 2` never vanishes on `ℂ`. -/
theorem one_add_norm_sq_ne_zero (w : ℂ) : 1 + ‖w‖ ^ 2 ≠ 0 :=
  (one_add_norm_sq_pos w).ne'

/-- When `F w ≠ 0`, `weierstrassTangentU` equals `weierstrassMetricFactor • weierstrassFrameU`. -/
theorem weierstrassTangentU_eq_metricFactor_smul {F : ℂ → ℂ} {w : ℂ} (hF : F w ≠ 0) :
    weierstrassTangentU F w = weierstrassMetricFactor F w • weierstrassFrameU F w := by
  rw [weierstrassFrameU_def, smul_inv_smul₀ (weierstrassMetricFactor_ne_zero hF)]

/-- When `F w ≠ 0`, `weierstrassTangentV` equals `weierstrassMetricFactor • weierstrassFrameV`. -/
theorem weierstrassTangentV_eq_metricFactor_smul {F : ℂ → ℂ} {w : ℂ} (hF : F w ≠ 0) :
    weierstrassTangentV F w = weierstrassMetricFactor F w • weierstrassFrameV F w := by
  rw [weierstrassFrameV_def, smul_inv_smul₀ (weierstrassMetricFactor_ne_zero hF)]

/-- When `F w ≠ 0`, `‖weierstrassFrameU F w‖ = 1`. -/
theorem norm_weierstrassFrameU {F : ℂ → ℂ} {w : ℂ} (hF : F w ≠ 0) :
    ‖weierstrassFrameU F w‖ = 1 := by
  rw [weierstrassFrameU_def, norm_smul, norm_inv, Real.norm_of_nonneg
    (weierstrassMetricFactor_nonneg F w), norm_weierstrassTangentU,
    inv_mul_cancel₀ (weierstrassMetricFactor_ne_zero hF)]

/-- When `F w ≠ 0`, `‖weierstrassFrameV F w‖ = 1`. -/
theorem norm_weierstrassFrameV {F : ℂ → ℂ} {w : ℂ} (hF : F w ≠ 0) :
    ‖weierstrassFrameV F w‖ = 1 := by
  rw [weierstrassFrameV_def, norm_smul, norm_inv, Real.norm_of_nonneg
    (weierstrassMetricFactor_nonneg F w), norm_weierstrassTangentV,
    inv_mul_cancel₀ (weierstrassMetricFactor_ne_zero hF)]

/-- For every `w : ℂ`, `weierstrassNormal w` is a unit vector: `‖weierstrassNormal w‖ = 1`. -/
@[simp, grind =]
theorem norm_weierstrassNormal (w : ℂ) : ‖weierstrassNormal w‖ = 1 := by
  have hpos : 0 < 1 + ‖w‖ ^ 2 := one_add_norm_sq_pos w
  have hsq : ‖weierstrassNormal w‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [weierstrassNormal_apply_zero, weierstrassNormal_apply_one,
      weierstrassNormal_apply_two, RCLike.inner_apply, conj_trivial]
    have hns : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := (norm_sq_eq_re_sq_add_im_sq w).symm
    field_simp [hpos.ne']
    linear_combination 4 * hns
  nlinarith [norm_nonneg (weierstrassNormal w)]

/-- Self inner product of the stereographic unit normal `weierstrassNormal w`. -/
@[grind =]
theorem inner_weierstrassNormal_self (w : ℂ) :
    inner ℝ (weierstrassNormal w) (weierstrassNormal w) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_weierstrassNormal, one_pow]

theorem inner_weierstrassFrameU_self {F : ℂ → ℂ} {w : ℂ} (hF : F w ≠ 0) :
    inner ℝ (weierstrassFrameU F w) (weierstrassFrameU F w) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_weierstrassFrameU hF, one_pow]

theorem inner_weierstrassFrameV_self {F : ℂ → ℂ} {w : ℂ} (hF : F w ≠ 0) :
    inner ℝ (weierstrassFrameV F w) (weierstrassFrameV F w) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_weierstrassFrameV hF, one_pow]

/-- Orthogonality of `weierstrassFrameU` and `weierstrassFrameV`. -/
@[simp, grind =]
theorem inner_weierstrassFrameU_weierstrassFrameV (F : ℂ → ℂ) (w : ℂ) :
    inner ℝ (weierstrassFrameU F w) (weierstrassFrameV F w) = 0 := by
  rw [weierstrassFrameU_def, weierstrassFrameV_def, real_inner_smul_left, real_inner_smul_right,
    inner_weierstrassTangentU_weierstrassTangentV, mul_zero, mul_zero]

@[simp, grind =]
theorem inner_weierstrassFrameV_weierstrassFrameU (F : ℂ → ℂ) (w : ℂ) :
    inner ℝ (weierstrassFrameV F w) (weierstrassFrameU F w) = 0 := by
  rw [real_inner_comm, inner_weierstrassFrameU_weierstrassFrameV]

/-- **Cross product of unnormalized Weierstrass tangents.**
`r_{,u}(w) × r_{,v}(w) = weierstrassMetricFactor F w ^ 2 • weierstrassNormal w`. -/
theorem cross_weierstrassTangentU_weierstrassTangentV (F : ℂ → ℂ) (w : ℂ) :
    toLp 2 (ofLp (weierstrassTangentU F w) ⨯₃ ofLp (weierstrassTangentV F w)) =
      weierstrassMetricFactor F w ^ 2 • weierstrassNormal w := by
  have hpos : 1 + ‖w‖ ^ 2 ≠ 0 := one_add_norm_sq_ne_zero w
  have hFsq : ‖F w‖ ^ 2 = (F w).re ^ 2 + (F w).im ^ 2 := norm_sq_eq_re_sq_add_im_sq (F w)
  have hwsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := norm_sq_eq_re_sq_add_im_sq w
  ext k
  fin_cases k
  · simp [cross_apply, weierstrassMetricFactor_def, sq]
    field_simp [hpos]; rw [hFsq, hwsq]; ring
  · simp [cross_apply, weierstrassMetricFactor_def, sq]
    field_simp [hpos]; rw [hFsq, hwsq]; ring
  · simp [cross_apply, weierstrassMetricFactor_def, sq]
    field_simp [hpos]; rw [hFsq, hwsq]; ring

/-- **Right-handed Gauss frame identity (`e_u × e_v = ν`).** When `F w ≠ 0`,
`toLp 2 (ofLp (weierstrassFrameU F w) ⨯₃ ofLp (weierstrassFrameV F w)) = weierstrassNormal w`. -/
theorem cross_weierstrassFrameU_weierstrassFrameV {F : ℂ → ℂ} {w : ℂ} (hF : F w ≠ 0) :
    toLp 2 (ofLp (weierstrassFrameU F w) ⨯₃ ofLp (weierstrassFrameV F w)) =
      weierstrassNormal w := by
  have hm : weierstrassMetricFactor F w ≠ 0 := weierstrassMetricFactor_ne_zero hF
  have hcross : ofLp (weierstrassFrameU F w) ⨯₃ ofLp (weierstrassFrameV F w) =
      (weierstrassMetricFactor F w ^ 2)⁻¹ •
        (ofLp (weierstrassTangentU F w) ⨯₃ ofLp (weierstrassTangentV F w)) := by
    ext k
    fin_cases k
    · simp [weierstrassFrameU_def, weierstrassFrameV_def, cross_apply, sq]; ring
    · simp [weierstrassFrameU_def, weierstrassFrameV_def, cross_apply, sq]; ring
    · simp [weierstrassFrameU_def, weierstrassFrameV_def, cross_apply, sq]; ring
  rw [hcross, toLp_smul, cross_weierstrassTangentU_weierstrassTangentV,
    inv_smul_smul₀ (pow_ne_zero 2 hm)]

/-- Orthogonality of `weierstrassTangentU` and `weierstrassNormal`. -/
@[simp, grind =]
theorem inner_weierstrassTangentU_weierstrassNormal (F : ℂ → ℂ) (w : ℂ) :
    inner ℝ (weierstrassTangentU F w) (weierstrassNormal w) = 0 := by
  by_cases hF : F w = 0
  · have h0 : weierstrassTangentU F w = 0 := by
      ext k; simp [weierstrassTangentU_apply, weierstrassPhi_apply, hF]
    rw [h0, inner_zero_left]
  · have hm : weierstrassMetricFactor F w ^ 2 ≠ 0 :=
      pow_ne_zero 2 (weierstrassMetricFactor_ne_zero hF)
    have hdot : inner ℝ (weierstrassTangentU F w)
        (weierstrassMetricFactor F w ^ 2 • weierstrassNormal w) = 0 := by
      rw [← cross_weierstrassTangentU_weierstrassTangentV]
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, dot_self_cross]
    rw [real_inner_smul_right] at hdot
    exact (mul_eq_zero.mp hdot).resolve_left hm

@[simp, grind =]
theorem inner_weierstrassNormal_weierstrassTangentU (F : ℂ → ℂ) (w : ℂ) :
    inner ℝ (weierstrassNormal w) (weierstrassTangentU F w) = 0 := by
  rw [real_inner_comm, inner_weierstrassTangentU_weierstrassNormal]

/-- Orthogonality of `weierstrassTangentV` and `weierstrassNormal`. -/
@[simp, grind =]
theorem inner_weierstrassTangentV_weierstrassNormal (F : ℂ → ℂ) (w : ℂ) :
    inner ℝ (weierstrassTangentV F w) (weierstrassNormal w) = 0 := by
  by_cases hF : F w = 0
  · have h0 : weierstrassTangentV F w = 0 := by
      ext k; simp [weierstrassTangentV_apply, weierstrassPhi_apply, hF]
    rw [h0, inner_zero_left]
  · have hm : weierstrassMetricFactor F w ^ 2 ≠ 0 :=
      pow_ne_zero 2 (weierstrassMetricFactor_ne_zero hF)
    have hdot : inner ℝ (weierstrassTangentV F w)
        (weierstrassMetricFactor F w ^ 2 • weierstrassNormal w) = 0 := by
      rw [← cross_weierstrassTangentU_weierstrassTangentV]
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, dot_cross_self]
    rw [real_inner_smul_right] at hdot
    exact (mul_eq_zero.mp hdot).resolve_left hm

@[simp, grind =]
theorem inner_weierstrassNormal_weierstrassTangentV (F : ℂ → ℂ) (w : ℂ) :
    inner ℝ (weierstrassNormal w) (weierstrassTangentV F w) = 0 := by
  rw [real_inner_comm, inner_weierstrassTangentV_weierstrassNormal]

/-- Orthogonality of `weierstrassFrameU` and `weierstrassNormal`. -/
@[simp, grind =]
theorem inner_weierstrassFrameU_weierstrassNormal (F : ℂ → ℂ) (w : ℂ) :
    inner ℝ (weierstrassFrameU F w) (weierstrassNormal w) = 0 := by
  rw [weierstrassFrameU_def, real_inner_smul_left, inner_weierstrassTangentU_weierstrassNormal,
    mul_zero]

@[simp, grind =]
theorem inner_weierstrassNormal_weierstrassFrameU (F : ℂ → ℂ) (w : ℂ) :
    inner ℝ (weierstrassNormal w) (weierstrassFrameU F w) = 0 := by
  rw [real_inner_comm, inner_weierstrassFrameU_weierstrassNormal]

/-- Orthogonality of `weierstrassFrameV` and `weierstrassNormal`. -/
@[simp, grind =]
theorem inner_weierstrassFrameV_weierstrassNormal (F : ℂ → ℂ) (w : ℂ) :
    inner ℝ (weierstrassFrameV F w) (weierstrassNormal w) = 0 := by
  rw [weierstrassFrameV_def, real_inner_smul_left, inner_weierstrassTangentV_weierstrassNormal,
    mul_zero]

@[simp, grind =]
theorem inner_weierstrassNormal_weierstrassFrameV (F : ℂ → ℂ) (w : ℂ) :
    inner ℝ (weierstrassNormal w) (weierstrassFrameV F w) = 0 := by
  rw [real_inner_comm, inner_weierstrassFrameV_weierstrassNormal]

/-- Orthonormality of the moving Darboux--Gauss frame
`![weierstrassFrameU F w, weierstrassFrameV F w, weierstrassNormal w]` when `F w ≠ 0`. -/
theorem orthonormal_weierstrassFrame {F : ℂ → ℂ} {w : ℂ} (hF : F w ≠ 0) :
    Orthonormal ℝ ![weierstrassFrameU F w, weierstrassFrameV F w, weierstrassNormal w] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [norm_weierstrassFrameU hF, norm_weierstrassFrameV hF]

end

private lemma cross_cross_eq_smul_sub (a b c : ℝ³) :
    toLp 2 ((ofLp a ⨯₃ ofLp b) ⨯₃ ofLp c) = inner ℝ a c • b - inner ℝ b c • a := by
  ext k
  fin_cases k
  · simp [cross_apply, PiLp.inner_apply, Fin.sum_univ_three]; ring
  · simp [cross_apply, PiLp.inner_apply, Fin.sum_univ_three]; ring
  · simp [cross_apply, PiLp.inner_apply, Fin.sum_univ_three]; ring

public section

/-- **Right-handed cyclic cross product `ν × e_u = e_v`.** -/
theorem cross_weierstrassNormal_weierstrassFrameU {F : ℂ → ℂ} {w : ℂ} (hF : F w ≠ 0) :
    toLp 2 (ofLp (weierstrassNormal w) ⨯₃ ofLp (weierstrassFrameU F w)) =
      weierstrassFrameV F w := by
  rw [← cross_weierstrassFrameU_weierstrassFrameV hF, ofLp_toLp, cross_cross_eq_smul_sub,
    inner_weierstrassFrameU_self hF, inner_weierstrassFrameV_weierstrassFrameU, one_smul,
    zero_smul, sub_zero]

/-- **Right-handed cyclic cross product `ν × e_v = -e_u`.** -/
theorem cross_weierstrassNormal_weierstrassFrameV {F : ℂ → ℂ} {w : ℂ} (hF : F w ≠ 0) :
    toLp 2 (ofLp (weierstrassNormal w) ⨯₃ ofLp (weierstrassFrameV F w)) =
      -weierstrassFrameU F w := by
  rw [← cross_weierstrassFrameU_weierstrassFrameV hF, ofLp_toLp, cross_cross_eq_smul_sub,
    inner_weierstrassFrameU_weierstrassFrameV, inner_weierstrassFrameV_self hF, zero_smul,
    one_smul, zero_sub]

end

private lemma dyad_add_dyad_add_dyad_eq_one {u v n : ℝ³} (ho : Orthonormal ℝ ![u, v, n]) :
    dyad u u + dyad v v + dyad n n = 1 := by
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range ![u, v, n]) := by
    rw [ho.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)]
  let b : OrthonormalBasis (Fin 3) ℝ ℝ³ := OrthonormalBasis.mk ho hsp
  have hb0 : b 0 = u := by simp [b]
  have hb1 : b 1 = v := by simp [b]
  have hb2 : b 2 = n := by simp [b]
  have hexp (x : ℝ³) :
      ofLp (inner ℝ u x • u + inner ℝ v x • v + inner ℝ n x • n) = ofLp x := by
    have hsum := b.sum_repr' x
    rw [Fin.sum_univ_three, hb0, hb1, hb2] at hsum
    exact congrArg ofLp hsum
  ext i j
  let ej : ℝ³ := EuclideanSpace.single j 1
  have hij := congrFun (hexp ej) i
  have hmul : ((dyad u u + dyad v v + dyad n n) *ᵥ ofLp ej) i = (1 *ᵥ ofLp ej) i := by
    rw [Matrix.add_mulVec, Matrix.add_mulVec, dyad_mulVec, dyad_mulVec, dyad_mulVec,
      Matrix.one_mulVec]
    exact hij
  simpa [ej, Matrix.mulVec, dotProduct, EuclideanSpace.single, PiLp.single_apply,
    Finset.sum_ite_eq'] using hmul

public section

/-- **Dyadic decomposition of `tangentProjector`.** When `F w ≠ 0`,
`e_u ⊗ e_u + e_v ⊗ e_v = I - ν ⊗ ν = tangentProjector (weierstrassNormal w)`. -/
theorem dyad_weierstrassFrame_add_eq_tangentProjector {F : ℂ → ℂ} {w : ℂ} (hF : F w ≠ 0) :
    dyad (weierstrassFrameU F w) (weierstrassFrameU F w) +
        dyad (weierstrassFrameV F w) (weierstrassFrameV F w) =
      tangentProjector (weierstrassNormal w) := by
  rw [tangentProjector_def, eq_sub_iff_add_eq]
  exact dyad_add_dyad_add_dyad_eq_one (orthonormal_weierstrassFrame hF)

/-- Expanding any ambient vector orthogonal to `weierstrassNormal w` in `(e_u, e_v)`. -/
theorem eq_inner_smul_weierstrassFrame_of_inner_normal_eq_zero {F : ℂ → ℂ} {w : ℂ}
    (hF : F w ≠ 0) {x : ℝ³} (hx : inner ℝ (weierstrassNormal w) x = 0) :
    x = inner ℝ (weierstrassFrameU F w) x • weierstrassFrameU F w +
        inner ℝ (weierstrassFrameV F w) x • weierstrassFrameV F w := by
  have hproj := tangentProjector_mulVec_of_inner_eq_zero hx
  rw [← dyad_weierstrassFrame_add_eq_tangentProjector hF, Matrix.add_mulVec, dyad_mulVec,
    dyad_mulVec] at hproj
  exact (ofLp_injective 2) hproj.symm

/-- `weierstrassNormal w` never hits the north pole `e3 = (0, 0, 1)`. -/
theorem weierstrassNormal_ne_e3 (w : ℂ) : weierstrassNormal w ≠ e3 := by
  intro h
  have h2 := congrArg (fun x : ℝ³ ↦ x 2) h
  simp only [weierstrassNormal_apply_two, e3_apply, ↓reduceIte] at h2
  have hpos : 0 < 1 + ‖w‖ ^ 2 := one_add_norm_sq_pos w
  rw [div_eq_one_iff_eq hpos.ne'] at h2
  linarith

end

private lemma one_sub_weierstrassNormal_two (w : ℂ) :
    1 - weierstrassNormal w 2 = 2 / (1 + ‖w‖ ^ 2) := by
  rw [weierstrassNormal_apply_two]
  field_simp [one_add_norm_sq_ne_zero w]
  ring

public section

/-- **Injectivity of the stereographic Gauss map.** `weierstrassNormal : ℂ → ℝ³` is injective. -/
theorem weierstrassNormal_injective : Injective weierstrassNormal := by
  intro z w h
  have hz2 := one_sub_weierstrassNormal_two z
  have hw2 := one_sub_weierstrassNormal_two w
  have h2 : 1 - weierstrassNormal z 2 = 1 - weierstrassNormal w 2 := by rw [h]
  rw [hz2, hw2] at h2
  have hden : 1 + ‖z‖ ^ 2 = 1 + ‖w‖ ^ 2 := by
    have hz_pos := one_add_norm_sq_ne_zero z
    have hw_pos := one_add_norm_sq_ne_zero w
    field_simp [hz_pos, hw_pos] at h2
    linarith
  have h0 := congrArg (fun x : ℝ³ ↦ x 0) h
  have h1 := congrArg (fun x : ℝ³ ↦ x 1) h
  simp only [weierstrassNormal_apply_zero, weierstrassNormal_apply_one, hden] at h0 h1
  have hpos := one_add_norm_sq_ne_zero w
  have hre : z.re = w.re := by field_simp [hpos] at h0; linarith
  have him : z.im = w.im := by field_simp [hpos] at h1; linarith
  exact Complex.ext hre him

/-- **Range of the stereographic Gauss map.** The image of `weierstrassNormal` is the punctured
unit sphere `Metric.sphere 0 1 \ {e3}`. -/
theorem range_weierstrassNormal :
    Set.range weierstrassNormal = Metric.sphere (0 : ℝ³) 1 \ {e3} := by
  ext y
  simp only [Set.mem_range, Set.mem_sdiff, Metric.mem_sphere, dist_zero_right,
    Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, rfl⟩
    exact ⟨norm_weierstrassNormal w, weierstrassNormal_ne_e3 w⟩
  · rintro ⟨hnorm, hne⟩
    have hy_sq : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
      have h1 : inner ℝ y y = 1 := by rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
      rw [PiLp.inner_apply, Fin.sum_univ_three] at h1
      simpa [sq] using h1
    have hy2_ne : 1 - y 2 ≠ 0 := by
      intro hsub
      have hy2 : y 2 = 1 := by linarith
      have hy01 : y 0 ^ 2 + y 1 ^ 2 = 0 := by nlinarith
      have hy0 : y 0 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
      have hy1 : y 1 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
      apply hne
      ext k; fin_cases k <;> simp [hy0, hy1, hy2]
    let w : ℂ := ⟨y 0 / (1 - y 2), y 1 / (1 - y 2)⟩
    refine ⟨w, ?_⟩
    have hw_sq : 1 + ‖w‖ ^ 2 = 2 / (1 - y 2) := by
      rw [norm_sq_eq_re_sq_add_im_sq]
      change 1 + ((y 0 / (1 - y 2)) ^ 2 + (y 1 / (1 - y 2)) ^ 2) = 2 / (1 - y 2)
      field_simp [hy2_ne]
      linear_combination hy_sq
    have hw_sub : ‖w‖ ^ 2 - 1 = 2 * y 2 / (1 - y 2) := by
      linarith [hw_sq, (by field_simp [hy2_ne]; ring : 2 / (1 - y 2) - 2 = 2 * y 2 / (1 - y 2))]
    ext k
    fin_cases k
    · change (2 * (y 0 / (1 - y 2))) / (1 + ‖w‖ ^ 2) = y 0
      rw [hw_sq]; field_simp [hy2_ne]
    · change (2 * (y 1 / (1 - y 2))) / (1 + ‖w‖ ^ 2) = y 1
      rw [hw_sq]; field_simp [hy2_ne]
    · change (‖w‖ ^ 2 - 1) / (1 + ‖w‖ ^ 2) = y 2
      rw [hw_sub, hw_sq]
      field_simp [hy2_ne]

end

private def normalFDerivCLM (w : ℂ) : ℂ →L[ℝ] ℝ³ :=
  let d := 1 + ‖w‖ ^ 2
  let cLin : ℂ →L[ℝ] ℝ := (2 * w.re) • Complex.reCLM + (2 * w.im) • Complex.imCLM
  (((2 / d) • Complex.reCLM - ((2 * w.re / d ^ 2) • cLin)).smulRight e1 +
    ((2 / d) • Complex.imCLM - ((2 * w.im / d ^ 2) • cLin)).smulRight e2) +
    ((2 / d ^ 2) • cLin).smulRight e3

private lemma hasFDerivAt_one_add_norm_sq (w : ℂ) :
    HasFDerivAt (fun z : ℂ ↦ 1 + ‖z‖ ^ 2)
      ((2 * w.re) • Complex.reCLM + (2 * w.im) • Complex.imCLM) w := by
  have hfun : (fun z : ℂ ↦ 1 + ‖z‖ ^ 2) =
      fun z : ℂ ↦ 1 + (Complex.reCLM z * Complex.reCLM z + Complex.imCLM z * Complex.imCLM z) := by
    funext z; rw [norm_sq_eq_re_sq_add_im_sq]; simp [sq]
  rw [hfun]
  have hre := Complex.reCLM.hasFDerivAt (x := w)
  have him := Complex.imCLM.hasFDerivAt (x := w)
  convert (hasFDerivAt_const (1 : ℝ) w).add ((hre.mul hre).add (him.mul him)) using 1
  ext v; simp; ring

private lemma hasFDerivAt_weierstrassNormal (w : ℂ) :
    HasFDerivAt weierstrassNormal (normalFDerivCLM w) w := by
  have hd := hasFDerivAt_one_add_norm_sq w
  have hd_ne : 1 + ‖w‖ ^ 2 ≠ 0 := one_add_norm_sq_ne_zero w
  have hd_inv : HasFDerivAt (fun z : ℂ ↦ (1 + ‖z‖ ^ 2)⁻¹)
      (-((1 + ‖w‖ ^ 2) ^ 2)⁻¹ • ((2 * w.re) • Complex.reCLM + (2 * w.im) • Complex.imCLM)) w := by
    have hcomp := (hasDerivAt_inv hd_ne).hasFDerivAt.comp w hd
    refine hcomp.congr_fderiv ?_
    ext v; simp; ring
  have h0 := ((Complex.reCLM.hasFDerivAt (x := w)).const_mul 2).mul hd_inv
  have h1 := ((Complex.imCLM.hasFDerivAt (x := w)).const_mul 2).mul hd_inv
  have h2_raw := (hasFDerivAt_const (1 : ℝ) w).sub (hd_inv.const_mul 2)
  have hfun : weierstrassNormal = fun z : ℂ ↦
      ((2 * Complex.reCLM z) * (1 + ‖z‖ ^ 2)⁻¹) • e1 +
        ((2 * Complex.imCLM z) * (1 + ‖z‖ ^ 2)⁻¹) • e2 +
        (1 - 2 * (1 + ‖z‖ ^ 2)⁻¹) • e3 := by
    funext z
    ext k; fin_cases k
    · simp [div_eq_mul_inv]
    · simp [div_eq_mul_inv]
    · simp; field_simp [one_add_norm_sq_ne_zero z]; ring
  rw [hfun]
  refine ((h0.smul_const e1).fun_add (h1.smul_const e2)).fun_add (h2_raw.smul_const e3)
    |>.congr_fderiv ?_
  ext v k
  fin_cases k
  · simp [normalFDerivCLM]; field_simp [hd_ne]; ring
  · simp [normalFDerivCLM]; field_simp [hd_ne]; ring
  · simp [normalFDerivCLM]; field_simp [hd_ne]; ring

public section

/-- `weierstrassNormal` is smooth (`C^∞`) over `ℝ` on `ℂ`. -/
theorem contDiff_weierstrassNormal : ContDiff ℝ ∞ weierstrassNormal := by
  have hden : ContDiff ℝ ∞ (fun z : ℂ ↦ 1 + ‖z‖ ^ 2) := by
    have hfun : (fun z : ℂ ↦ 1 + ‖z‖ ^ 2) =
        fun z ↦ 1 + (Complex.reCLM z ^ 2 + Complex.imCLM z ^ 2) := by
      funext z; rw [norm_sq_eq_re_sq_add_im_sq]; rfl
    rw [hfun]
    exact contDiff_const.add ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2))
  have hne : ∀ z : ℂ, 1 + ‖z‖ ^ 2 ≠ 0 := one_add_norm_sq_ne_zero
  have hfun : weierstrassNormal = fun z : ℂ ↦
      ((2 * Complex.reCLM z) / (1 + ‖z‖ ^ 2)) • e1 +
        ((2 * Complex.imCLM z) / (1 + ‖z‖ ^ 2)) • e2 +
        (((1 + ‖z‖ ^ 2) - 2) / (1 + ‖z‖ ^ 2)) • e3 := by
    funext z
    ext k; fin_cases k
    · simp
    · simp
    · simp; ring
  rw [hfun]
  exact ((((contDiff_const.mul Complex.reCLM.contDiff).div hden hne).smul contDiff_const).add
    (((contDiff_const.mul Complex.imCLM.contDiff).div hden hne).smul contDiff_const)).add
    (((hden.sub contDiff_const).div hden hne).smul contDiff_const)

/-- `weierstrassNormal` is differentiable everywhere over `ℝ`. -/
theorem differentiable_weierstrassNormal : Differentiable ℝ weierstrassNormal :=
  fun w ↦ (hasFDerivAt_weierstrassNormal w).differentiableAt

/-- Explicit coordinate formula for `fderiv ℝ weierstrassNormal w v`. -/
theorem fderiv_weierstrassNormal_apply (w v : ℂ) :
    fderiv ℝ weierstrassNormal w v =
      (2 / (1 + ‖w‖ ^ 2) ^ 2) •
        (((1 - w.re ^ 2 + w.im ^ 2) * v.re - 2 * w.re * w.im * v.im) • e1 +
          ((-2 * w.re * w.im) * v.re + (1 + w.re ^ 2 - w.im ^ 2) * v.im) • e2 +
          (2 * w.re * v.re + 2 * w.im * v.im) • e3) := by
  rw [(hasFDerivAt_weierstrassNormal w).fderiv]
  have hd_ne : 1 + ‖w‖ ^ 2 ≠ 0 := one_add_norm_sq_ne_zero w
  have hw_sq : 1 + ‖w‖ ^ 2 = 1 + w.re ^ 2 + w.im ^ 2 := by
    rw [norm_sq_eq_re_sq_add_im_sq]; ring
  ext k
  fin_cases k
  · simp [normalFDerivCLM]; field_simp [hd_ne]; rw [hw_sq]; ring
  · simp [normalFDerivCLM]; field_simp [hd_ne]; rw [hw_sq]; ring
  · simp [normalFDerivCLM]; field_simp [hd_ne]

/-- **Stereographic conformal metric pullback.** For all `w, u, v : ℂ`,
`⟪Dν(w) u, Dν(w) v⟫ = (4 / (1 + ‖w‖²)²) Re(u v̄)`. -/
theorem inner_fderiv_weierstrassNormal (w u v : ℂ) :
    inner ℝ (fderiv ℝ weierstrassNormal w u) (fderiv ℝ weierstrassNormal w v) =
      (4 / (1 + ‖w‖ ^ 2) ^ 2) * (u * star v).re := by
  rw [fderiv_weierstrassNormal_apply w u, fderiv_weierstrassNormal_apply w v, PiLp.inner_apply,
    Fin.sum_univ_three]
  have hd_ne : 1 + ‖w‖ ^ 2 ≠ 0 := one_add_norm_sq_ne_zero w
  have hw_sq : 1 + ‖w‖ ^ 2 = 1 + w.re ^ 2 + w.im ^ 2 := by
    rw [norm_sq_eq_re_sq_add_im_sq]; ring
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e1_apply, e2_apply, e3_apply,
    ↓reduceIte, Fin.isValue, Fin.reduceEq, RCLike.inner_apply, conj_trivial, Complex.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  field_simp [hd_ne]
  rw [hw_sq]
  ring

/-- **Norm of the stereographic differential.** For all `w, v : ℂ`,
`‖fderiv ℝ weierstrassNormal w v‖ = (2 / (1 + ‖w‖²)) * ‖v‖`. -/
theorem norm_fderiv_weierstrassNormal (w v : ℂ) :
    ‖fderiv ℝ weierstrassNormal w v‖ = (2 / (1 + ‖w‖ ^ 2)) * ‖v‖ := by
  have hpos : 0 ≤ (2 / (1 + ‖w‖ ^ 2)) * ‖v‖ := by
    have hd := one_add_norm_sq_pos w; positivity
  have hsq : ‖fderiv ℝ weierstrassNormal w v‖ ^ 2 = ((2 / (1 + ‖w‖ ^ 2)) * ‖v‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_fderiv_weierstrassNormal, Complex.star_def,
      Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    field_simp [one_add_norm_sq_ne_zero w]; ring
  nlinarith [norm_nonneg (fderiv ℝ weierstrassNormal w v)]

/-- `fderiv ℝ weierstrassNormal w v` is always orthogonal to `weierstrassNormal w`. -/
@[simp, grind =]
theorem inner_weierstrassNormal_fderiv_weierstrassNormal (w v : ℂ) :
    inner ℝ (weierstrassNormal w) (fderiv ℝ weierstrassNormal w v) = 0 := by
  rw [fderiv_weierstrassNormal_apply, PiLp.inner_apply, Fin.sum_univ_three]
  have hd_ne : 1 + ‖w‖ ^ 2 ≠ 0 := one_add_norm_sq_ne_zero w
  have hw_sq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := norm_sq_eq_re_sq_add_im_sq w
  simp only [weierstrassNormal_apply_zero, weierstrassNormal_apply_one,
    weierstrassNormal_apply_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e1_apply, e2_apply,
    e3_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq, RCLike.inner_apply, conj_trivial]
  field_simp [hd_ne]
  rw [hw_sq]
  ring

/-- **Normal partial derivative `ν_{,u}` in `(weierstrassFrameU, weierstrassFrameV)`.**
When `F w ≠ 0`,
`Dν(w)(1) = (2 / (1 + ‖w‖²)) ((Re F(w) / ‖F(w)‖) e_u - (Im F(w) / ‖F(w)‖) e_v)`. -/
theorem fderiv_weierstrassNormal_one {F : ℂ → ℂ} {w : ℂ} (hF : F w ≠ 0) :
    fderiv ℝ weierstrassNormal w 1 =
      (2 / (1 + ‖w‖ ^ 2)) •
        (((F w).re / ‖F w‖) • weierstrassFrameU F w -
          ((F w).im / ‖F w‖) • weierstrassFrameV F w) := by
  have hnF : ‖F w‖ ≠ 0 := norm_ne_zero_iff.mpr hF
  have hd_ne : 1 + ‖w‖ ^ 2 ≠ 0 := one_add_norm_sq_ne_zero w
  have hFsq : ‖F w‖ ^ 2 = (F w).re ^ 2 + (F w).im ^ 2 := norm_sq_eq_re_sq_add_im_sq (F w)
  rw [fderiv_weierstrassNormal_apply, weierstrassFrameU_def, weierstrassFrameV_def,
    weierstrassMetricFactor_def, weierstrassTangentU_eq_smul_e, weierstrassTangentV_eq_smul_e]
  ext k
  fin_cases k
  · simp; field_simp [hnF, hd_ne]; rw [hFsq]; ring
  · simp; field_simp [hnF, hd_ne]; rw [hFsq]; ring
  · simp; field_simp [hnF, hd_ne]; rw [hFsq]; ring

/-- **Normal partial derivative `ν_{,v}` in `(weierstrassFrameU, weierstrassFrameV)`.**
When `F w ≠ 0`,
`Dν(w)(i) = -(2 / (1 + ‖w‖²)) ((Im F(w) / ‖F(w)‖) e_u + (Re F(w) / ‖F(w)‖) e_v)`. -/
theorem fderiv_weierstrassNormal_I {F : ℂ → ℂ} {w : ℂ} (hF : F w ≠ 0) :
    fderiv ℝ weierstrassNormal w Complex.I =
      -(2 / (1 + ‖w‖ ^ 2)) •
        (((F w).im / ‖F w‖) • weierstrassFrameU F w +
          ((F w).re / ‖F w‖) • weierstrassFrameV F w) := by
  have hnF : ‖F w‖ ≠ 0 := norm_ne_zero_iff.mpr hF
  have hd_ne : 1 + ‖w‖ ^ 2 ≠ 0 := one_add_norm_sq_ne_zero w
  have hFsq : ‖F w‖ ^ 2 = (F w).re ^ 2 + (F w).im ^ 2 := norm_sq_eq_re_sq_add_im_sq (F w)
  rw [fderiv_weierstrassNormal_apply, weierstrassFrameU_def, weierstrassFrameV_def,
    weierstrassMetricFactor_def, weierstrassTangentU_eq_smul_e, weierstrassTangentV_eq_smul_e]
  ext k
  fin_cases k
  · simp [neg_smul]; field_simp [hnF, hd_ne]; rw [hFsq]; ring
  · simp [neg_smul]; field_simp [hnF, hd_ne]; rw [hFsq]; ring
  · simp [neg_smul]; field_simp [hnF, hd_ne]; rw [hFsq]; ring

/-- Polar specialization of `ν_{,u}` when `F w = Complex.exp (Phi + Complex.I * chi)`. -/
theorem fderiv_weierstrassNormal_one_of_exp {F : ℂ → ℂ} {w : ℂ} {Phi chi : ℝ}
    (hF : F w = Complex.exp ((Phi : ℂ) + Complex.I * (chi : ℂ))) :
    fderiv ℝ weierstrassNormal w 1 =
      (2 / (1 + ‖w‖ ^ 2)) •
        (Real.cos chi • weierstrassFrameU F w - Real.sin chi • weierstrassFrameV F w) := by
  have hne : F w ≠ 0 := hF ▸ Complex.exp_ne_zero _
  obtain ⟨hre, him⟩ := exp_ofReal_add_I_mul_re_im Phi chi
  have hn := norm_exp_ofReal_add_I_mul Phi chi
  have hexp_ne : Real.exp Phi ≠ 0 := (Real.exp_pos Phi).ne'
  rw [fderiv_weierstrassNormal_one hne, hF, hre, him, hn,
    mul_div_cancel_left₀ _ hexp_ne, mul_div_cancel_left₀ _ hexp_ne]

/-- Polar specialization of `ν_{,v}` when `F w = Complex.exp (Phi + Complex.I * chi)`. -/
theorem fderiv_weierstrassNormal_I_of_exp {F : ℂ → ℂ} {w : ℂ} {Phi chi : ℝ}
    (hF : F w = Complex.exp ((Phi : ℂ) + Complex.I * (chi : ℂ))) :
    fderiv ℝ weierstrassNormal w Complex.I =
      -(2 / (1 + ‖w‖ ^ 2)) •
        (Real.sin chi • weierstrassFrameU F w + Real.cos chi • weierstrassFrameV F w) := by
  have hne : F w ≠ 0 := hF ▸ Complex.exp_ne_zero _
  obtain ⟨hre, him⟩ := exp_ofReal_add_I_mul_re_im Phi chi
  have hn := norm_exp_ofReal_add_I_mul Phi chi
  have hexp_ne : Real.exp Phi ≠ 0 := (Real.exp_pos Phi).ne'
  rw [fderiv_weierstrassNormal_I hne, hF, hre, him, hn,
    mul_div_cancel_left₀ _ hexp_ne, mul_div_cancel_left₀ _ hexp_ne]

end

end FrameAndGaussMap

end WeierstrassMinimalSurface
end
