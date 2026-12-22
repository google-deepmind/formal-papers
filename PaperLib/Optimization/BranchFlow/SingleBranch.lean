module

public import PaperLib.Optimization.BranchFlow.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Single-Branch AC-Exact Conic Reduction and Minimum-Loss Dispatch

Single-branch receiving-end elimination, planar elliptic geometry, principal-axis diagonalization,
closed-form minimum-current dispatch, lossless current residual bounds, and two-bus `BranchFlow`
network bridges for AC-exact power flow under receiving-end reactive compensation:

- Receiving-end linear elimination (`Optimization.singleBranchSendingFlow`,
  `Optimization.singleBranchReceivingVoltage`, `Optimization.singleBranch_ohm_iff`), sum-of-squares
  voltage product identity `Optimization.mul_singleBranch_ohm_eq_sq_add_sq`, and automatic
  receiving-end voltage nonnegativity `Optimization.singleBranch_receivingVoltage_nonneg` (§1).
- Planar AC-exact conic polynomial and locus (`Optimization.singleBranchConicPoly`,
  `Optimization.singleBranchConicLocus`), quadratic coefficients and elliptic discriminant
  `Optimization.singleBranchConicDiscriminant`, center coordinates
  (`Optimization.singleBranchConicCenterL`, `Optimization.singleBranchConicCenterU`) with Cramer
  quotients, unique gradient stationarity, completing-the-square identity, and central symmetry,
  principal-axis rotation angle `Optimization.singleBranchConicAngle` with cross-term elimination,
  reactive-control derivative `Optimization.hasDerivAt_singleBranchConicPoly_u`, closedness,
  compactness, and sublevel convexity (§2).
- Closed-form minimum-current and minimum-loss reactive control
  (`Optimization.singleBranchMinCurrent`, `Optimization.singleBranchMinControl`) with attainment,
  global lower bound, uniqueness, loadability threshold
  `Optimization.nonempty_singleBranchConicLocus_iff`, and lossless current residual and forward-flow
  voltage overestimate bounds (`Optimization.singleBranchLosslessCurrent`,
  `Optimization.mul_sub_singleBranchLosslessCurrent`,
  `Optimization.singleBranchReceivingVoltage_le_approx_of_forward`) (§3).
- Exact two-bus `Fin 2` bridge to `Optimization.IsDistFlowOhm` and `Optimization.IsBranchACExact`,
  concrete strictly positive resistive-inductive minimum-loss witness, and loadability boundary
  sharpness witness (§4).

## Main declarations

- `Optimization.singleBranchSendingFlow`, `Optimization.singleBranchReceivingVoltage`,
  `Optimization.singleBranch_ohm_iff`, `Optimization.mul_singleBranch_ohm_eq_sq_add_sq`,
  `Optimization.singleBranch_receivingVoltage_nonneg`.
- `Optimization.singleBranchConicPoly`, `Optimization.singleBranchConicLocus`,
  `Optimization.singleBranchConicPoly_eq_quad`, `Optimization.singleBranchConicDiscriminant`,
  `Optimization.singleBranchConicDiscriminant_neg`, `Optimization.singleBranchConicCenterL`,
  `Optimization.singleBranchConicCenterU`, `Optimization.singleBranchConicCenterU_eq`,
  `Optimization.singleBranchConicCenter_eq_conicQuotient`,
  `Optimization.singleBranchConicPoly_grad_eq_zero_iff`,
  `Optimization.singleBranchConicPoly_eq_centered`,
  `Optimization.singleBranchConicPoly_center_symm`, `Optimization.singleBranchConicAngle`,
  `Optimization.singleBranchConicAngle_radicand_pos`,
  `Optimization.singleBranchConicAngle_crossTerm_eq_zero`,
  `Optimization.singleBranchConicQuad_rotate_general`,
  `Optimization.singleBranchConicQuad_rotate_eq`,
  `Optimization.hasDerivAt_singleBranchConicPoly_u`,
  `Optimization.hasDerivAt_singleBranchConicPoly_snd`,
  `Optimization.isClosed_singleBranchConicLocus`,
  `Optimization.isCompact_singleBranchConicLocus`,
  `Optimization.convexOn_singleBranchConicPoly`,
  `Optimization.convex_singleBranchConicSublevel`,
  `Optimization.mem_rotatedSecondOrderCone_iff_singleBranchConicPoly_nonpos`.
- `Optimization.singleBranchMinCurrent`, `Optimization.singleBranchMinControl`,
  `Optimization.singleBranchMinCurrent_nonneg`, `Optimization.mem_singleBranchConicLocus_min`,
  `Optimization.nonempty_singleBranchConicLocus_iff`, `Optimization.singleBranchMinCurrent_le`,
  `Optimization.eq_min_iff_of_mem_singleBranchConicLocus`,
  `Optimization.singleBranchLosslessCurrent`,
  `Optimization.mul_sub_singleBranchLosslessCurrent`,
  `Optimization.singleBranchReceivingVoltage_le_approx_of_forward`.
- `Optimization.twoBus_ohm_acExact_iff_singleBranchConicLocus`,
  `Optimization.twoBus_nodalNetBranchFlow_iff_singleBranchSendingFlow`,
  `Optimization.singleBranch_positive_minLoss_witness`,
  `Optimization.singleBranchConicLocus_sharpness_empty`,
  `Optimization.not_twoBus_acExact_ohm_of_loadability_exceeded`.

## References

* Rabayet Sadnan, Tom Asaki, Anamika Dubey, *Online Distributed Optimization in Radial Power
  Distribution Systems: Closed-Form Expressions*, arXiv:2109.01208 (2021) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace Optimization

/-! ### 1. Receiving-End Linear Elimination and Voltage Nonnegativity -/

section ReceivingElimination

/-- Sending-end branch flow `pOut + r * l` reconstructing receiving-end outflow `pOut` plus series
loss `r * l` at squared current `l`. -/
def singleBranchSendingFlow (pOut r l : ℝ) : ℝ := pOut + r * l

theorem singleBranchSendingFlow_def (pOut r l : ℝ) :
    singleBranchSendingFlow pOut r l = pOut + r * l := rfl

@[simp, grind =] theorem singleBranchSendingFlow_zero_current (pOut r : ℝ) :
    singleBranchSendingFlow pOut r 0 = pOut := by
  rw [singleBranchSendingFlow_def, mul_zero, add_zero]

@[simp, grind =] theorem singleBranchSendingFlow_zero_param (pOut l : ℝ) :
    singleBranchSendingFlow pOut 0 l = pOut := by
  rw [singleBranchSendingFlow_def, zero_mul, add_zero]

/-- Receiving-end squared voltage `vIn - 2 * (r * pOut + x * qOut) - (r ^ 2 + x ^ 2) * l` obtained
by eliminating sending-end flows in favor of receiving-end outflows `(pOut, qOut)`. -/
def singleBranchReceivingVoltage (vIn pOut qOut r x l : ℝ) : ℝ :=
  vIn - 2 * (r * pOut + x * qOut) - (r ^ 2 + x ^ 2) * l

theorem singleBranchReceivingVoltage_def (vIn pOut qOut r x l : ℝ) :
    singleBranchReceivingVoltage vIn pOut qOut r x l =
      vIn - 2 * (r * pOut + x * qOut) - (r ^ 2 + x ^ 2) * l := rfl

@[simp, grind =] theorem singleBranchReceivingVoltage_zero_current (vIn pOut qOut r x : ℝ) :
    singleBranchReceivingVoltage vIn pOut qOut r x 0 = vIn - 2 * (r * pOut + x * qOut) := by
  rw [singleBranchReceivingVoltage_def, mul_zero, sub_zero]

/-- Monotonicity in reverse: `singleBranchReceivingVoltage vIn pOut qOut r x` is antitone in the
squared branch current `l`. -/
theorem singleBranchReceivingVoltage_antitone (vIn pOut qOut r x : ℝ) :
    Antitone (singleBranchReceivingVoltage vIn pOut qOut r x) := by
  intro l₁ l₂ hl
  simp only [singleBranchReceivingVoltage_def]
  have hnonneg : 0 ≤ (r ^ 2 + x ^ 2) * (l₂ - l₁) :=
    mul_nonneg (add_nonneg (sq_nonneg r) (sq_nonneg x)) (sub_nonneg.mpr hl)
  linarith

/-- Linear Ohm voltage-drop equivalence between sending-end flow coordinates `(pIn, qIn)` and
receiving-end outflow coordinates `(pOut, qOut)`. -/
theorem singleBranch_ohm_iff {vIn vOut pIn qIn pOut qOut r x l : ℝ}
    (hp : pIn = singleBranchSendingFlow pOut r l)
    (hq : qIn = singleBranchSendingFlow qOut x l) :
    vOut = vIn - 2 * (r * pIn + x * qIn) + (r ^ 2 + x ^ 2) * l ↔
      vOut = singleBranchReceivingVoltage vIn pOut qOut r x l := by
  subst hp hq
  rw [singleBranchSendingFlow_def, singleBranchSendingFlow_def, singleBranchReceivingVoltage_def]
  constructor <;> intro h <;> linarith

/-- Exact sum-of-squares factorization of `vIn * vOut` along any AC-exact branch satisfying Ohm's
voltage-drop law. -/
theorem mul_singleBranch_ohm_eq_sq_add_sq {vIn vOut pIn qIn r x l : ℝ}
    (hac : pIn ^ 2 + qIn ^ 2 = vIn * l)
    (hvOut : vOut = vIn - 2 * (r * pIn + x * qIn) + (r ^ 2 + x ^ 2) * l) :
    vIn * vOut = (vIn - r * pIn - x * qIn) ^ 2 + (x * pIn - r * qIn) ^ 2 := by
  rw [hvOut]
  linear_combination (r ^ 2 + x ^ 2) * hac.symm

/-- Automatic nonnegativity of the receiving-end squared voltage `vOut` whenever `0 < vIn`, the
sending-end AC-exact relation `pIn ^ 2 + qIn ^ 2 = vIn * l` holds, and Ohm's law holds. -/
theorem singleBranch_receivingVoltage_nonneg {vIn vOut pIn qIn r x l : ℝ}
    (hvIn : 0 < vIn) (hac : pIn ^ 2 + qIn ^ 2 = vIn * l)
    (hvOut : vOut = vIn - 2 * (r * pIn + x * qIn) + (r ^ 2 + x ^ 2) * l) :
    0 ≤ vOut := by
  have hprod : 0 ≤ vIn * vOut := by
    rw [mul_singleBranch_ohm_eq_sq_add_sq hac hvOut]
    positivity
  exact nonneg_of_mul_nonneg_right hprod hvIn

end ReceivingElimination

/-! ### 2. Planar Conic Polynomial, Elliptic Geometry, and Principal-Axis Rotation -/

section PlanarConic

/-- Planar quadratic polynomial `(pOut + r * l) ^ 2 + (qOut - u + x * l) ^ 2 - vIn * l` governing
single-branch AC-exactness in squared current `l` and receiving-end reactive control `u`. -/
def singleBranchConicPoly (pOut qOut vIn r x l u : ℝ) : ℝ :=
  (pOut + r * l) ^ 2 + (qOut - u + x * l) ^ 2 - vIn * l

theorem singleBranchConicPoly_def (pOut qOut vIn r x l u : ℝ) :
    singleBranchConicPoly pOut qOut vIn r x l u =
      (pOut + r * l) ^ 2 + (qOut - u + x * l) ^ 2 - vIn * l := rfl

@[simp, grind =] theorem singleBranchConicPoly_zero_current (pOut qOut vIn r x u : ℝ) :
    singleBranchConicPoly pOut qOut vIn r x 0 u = pOut ^ 2 + (qOut - u) ^ 2 := by
  rw [singleBranchConicPoly_def]; ring

/-- Planar zero locus `{lu : ℝ × ℝ | singleBranchConicPoly pOut qOut vIn r x lu.1 lu.2 = 0}` of
AC-exact single-branch operating pairs `(l, u)`. -/
def singleBranchConicLocus (pOut qOut vIn r x : ℝ) : Set (ℝ × ℝ) :=
  {lu | singleBranchConicPoly pOut qOut vIn r x lu.1 lu.2 = 0}

theorem singleBranchConicLocus_def (pOut qOut vIn r x : ℝ) :
    singleBranchConicLocus pOut qOut vIn r x =
      {lu | singleBranchConicPoly pOut qOut vIn r x lu.1 lu.2 = 0} := rfl

@[simp, grind =] theorem mem_singleBranchConicLocus_iff {pOut qOut vIn r x : ℝ} {lu : ℝ × ℝ} :
    lu ∈ singleBranchConicLocus pOut qOut vIn r x ↔
      singleBranchConicPoly pOut qOut vIn r x lu.1 lu.2 = 0 := .rfl

/-- Every point `(l, u)` on `singleBranchConicLocus` with `0 < vIn` has nonnegative squared current
`0 ≤ l`. -/
theorem fst_nonneg_of_mem_singleBranchConicLocus {pOut qOut vIn r x : ℝ} {lu : ℝ × ℝ}
    (hvIn : 0 < vIn) (hlu : lu ∈ singleBranchConicLocus pOut qOut vIn r x) :
    0 ≤ lu.1 := by
  rw [mem_singleBranchConicLocus_iff, singleBranchConicPoly_def] at hlu
  have hprod : 0 ≤ vIn * lu.1 := by
    nlinarith [sq_nonneg (pOut + r * lu.1), sq_nonneg (qOut - lu.2 + x * lu.1)]
  exact nonneg_of_mul_nonneg_right hprod hvIn

/-- Expanded planar conic form `A * l ^ 2 + B * l * u + C * u ^ 2 + D * l + E * u + F` of
`singleBranchConicPoly`. -/
theorem singleBranchConicPoly_eq_quad (pOut qOut vIn r x l u : ℝ) :
    singleBranchConicPoly pOut qOut vIn r x l u =
      (r ^ 2 + x ^ 2) * l ^ 2 + (-2 * x) * l * u + u ^ 2 +
        (2 * pOut * r + 2 * qOut * x - vIn) * l + (-2 * qOut) * u +
        (pOut ^ 2 + qOut ^ 2) := by
  rw [singleBranchConicPoly_def]; ring

/-- Planar conic discriminant `B ^ 2 - 4 * A * C = (-2 * x) ^ 2 - 4 * (r ^ 2 + x ^ 2) * 1` of
`singleBranchConicPoly`. -/
def singleBranchConicDiscriminant (r x : ℝ) : ℝ :=
  (-2 * x) ^ 2 - 4 * (r ^ 2 + x ^ 2) * 1

theorem singleBranchConicDiscriminant_def (r x : ℝ) :
    singleBranchConicDiscriminant r x = (-2 * x) ^ 2 - 4 * (r ^ 2 + x ^ 2) * 1 := rfl

@[simp, grind =] theorem singleBranchConicDiscriminant_eq (r x : ℝ) :
    singleBranchConicDiscriminant r x = -4 * r ^ 2 := by
  rw [singleBranchConicDiscriminant_def]; ring

/-- Whenever branch resistance `r` is nonzero, `singleBranchConicDiscriminant r x < 0` (elliptic
type). -/
theorem singleBranchConicDiscriminant_neg {r : ℝ} (hr : r ≠ 0) (x : ℝ) :
    singleBranchConicDiscriminant r x < 0 := by
  rw [singleBranchConicDiscriminant_eq]
  nlinarith [sq_pos_of_ne_zero hr]

/-- Current coordinate `(vIn - 2 * pOut * r) / (2 * r ^ 2)` of the center of
`singleBranchConicLocus`. -/
noncomputable def singleBranchConicCenterL (pOut vIn r : ℝ) : ℝ :=
  (vIn - 2 * pOut * r) / (2 * r ^ 2)

theorem singleBranchConicCenterL_def (pOut vIn r : ℝ) :
    singleBranchConicCenterL pOut vIn r = (vIn - 2 * pOut * r) / (2 * r ^ 2) := rfl

/-- Reactive-control coordinate `(vIn * x + 2 * qOut * r ^ 2 - 2 * pOut * r * x) / (2 * r ^ 2)` of
the center of `singleBranchConicLocus`. -/
noncomputable def singleBranchConicCenterU (pOut qOut vIn r x : ℝ) : ℝ :=
  (vIn * x + 2 * qOut * r ^ 2 - 2 * pOut * r * x) / (2 * r ^ 2)

theorem singleBranchConicCenterU_def (pOut qOut vIn r x : ℝ) :
    singleBranchConicCenterU pOut qOut vIn r x =
      (vIn * x + 2 * qOut * r ^ 2 - 2 * pOut * r * x) / (2 * r ^ 2) := rfl

/-- Affine relation `u_c = qOut + x * l_c` between the conic center coordinates when `r ≠ 0`. -/
theorem singleBranchConicCenterU_eq {r : ℝ} (hr : r ≠ 0) (pOut qOut vIn x : ℝ) :
    singleBranchConicCenterU pOut qOut vIn r x =
      qOut + x * singleBranchConicCenterL pOut vIn r := by
  rw [singleBranchConicCenterU_def, singleBranchConicCenterL_def]
  field_simp [hr]
  ring

/-- Agreement of `(singleBranchConicCenterL, singleBranchConicCenterU)` with the classical planar
conic center Cramer quotients `(2 * C * D - B * E) / (B ^ 2 - 4 * A * C)` and
`(2 * A * E - B * D) / (B ^ 2 - 4 * A * C)` for `r ≠ 0`. -/
theorem singleBranchConicCenter_eq_conicQuotient {r : ℝ} (hr : r ≠ 0) (pOut qOut vIn x : ℝ) :
    let A := r ^ 2 + x ^ 2
    let B := -2 * x
    let C : ℝ := 1
    let D := 2 * pOut * r + 2 * qOut * x - vIn
    let E := -2 * qOut
    singleBranchConicCenterL pOut vIn r = (2 * C * D - B * E) / (B ^ 2 - 4 * A * C) ∧
      singleBranchConicCenterU pOut qOut vIn r x = (2 * A * E - B * D) / (B ^ 2 - 4 * A * C) := by
  intro A B C D E
  have hdisc : B ^ 2 - 4 * A * C = -4 * r ^ 2 := by dsimp [A, B, C]; ring
  rw [hdisc, singleBranchConicCenterL_def, singleBranchConicCenterU_def]
  dsimp [A, B, C, D, E]
  exact ⟨by field_simp [hr]; ring, by field_simp [hr]; ring⟩

/-- Unique gradient stationarity of `singleBranchConicPoly` at
`(singleBranchConicCenterL, singleBranchConicCenterU)` when `r ≠ 0`. -/
theorem singleBranchConicPoly_grad_eq_zero_iff {r : ℝ} (hr : r ≠ 0) (pOut qOut vIn x l u : ℝ) :
    2 * (r ^ 2 + x ^ 2) * l + (-2 * x) * u + (2 * pOut * r + 2 * qOut * x - vIn) = 0 ∧
        (-2 * x) * l + 2 * u + (-2 * qOut) = 0 ↔
      l = singleBranchConicCenterL pOut vIn r ∧
        u = singleBranchConicCenterU pOut qOut vIn r x := by
  have hr2 : 2 * r ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hr)
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun ⟨hl, hu⟩ ↦ ?_⟩
  · have hu_eq : u = qOut + x * l := by linarith
    have hl_lin : 2 * r ^ 2 * l = vIn - 2 * pOut * r := by
      rw [hu_eq] at h₁; linarith
    have hl_eq : l = singleBranchConicCenterL pOut vIn r := by
      rw [singleBranchConicCenterL_def, eq_div_iff hr2]; linarith
    exact ⟨hl_eq, by rw [hu_eq, hl_eq, singleBranchConicCenterU_eq hr]⟩
  · rw [hl, hu, singleBranchConicCenterU_eq hr, singleBranchConicCenterL_def]
    exact ⟨by field_simp [hr2]; ring, by ring⟩

/-- Completing-the-square decomposition of `singleBranchConicPoly` around
`(singleBranchConicCenterL, singleBranchConicCenterU)` when `r ≠ 0`. -/
theorem singleBranchConicPoly_eq_centered {r : ℝ} (hr : r ≠ 0) (pOut qOut vIn x l u : ℝ) :
    singleBranchConicPoly pOut qOut vIn r x l u =
      r ^ 2 * (l - singleBranchConicCenterL pOut vIn r) ^ 2 +
        (x * (l - singleBranchConicCenterL pOut vIn r) -
          (u - singleBranchConicCenterU pOut qOut vIn r x)) ^ 2 -
        vIn * (vIn - 4 * pOut * r) / (4 * r ^ 2) := by
  rw [singleBranchConicPoly_def, singleBranchConicCenterU_eq hr, singleBranchConicCenterL_def]
  field_simp [hr]
  ring

/-- Central symmetry of `singleBranchConicPoly` with respect to
`(singleBranchConicCenterL, singleBranchConicCenterU)` for `r ≠ 0`. -/
theorem singleBranchConicPoly_center_symm {r : ℝ} (hr : r ≠ 0) (pOut qOut vIn x dl du : ℝ) :
    singleBranchConicPoly pOut qOut vIn r x
        (singleBranchConicCenterL pOut vIn r - dl)
        (singleBranchConicCenterU pOut qOut vIn r x - du) =
      singleBranchConicPoly pOut qOut vIn r x
        (singleBranchConicCenterL pOut vIn r + dl)
        (singleBranchConicCenterU pOut qOut vIn r x + du) := by
  rw [singleBranchConicPoly_eq_centered hr, singleBranchConicPoly_eq_centered hr]
  ring

/-- Principal-axis rotation angle `θ(r, x)` diagonalizing the quadratic form of
`singleBranchConicPoly` when `x ≠ 0`. -/
noncomputable def singleBranchConicAngle (r x : ℝ) : ℝ :=
  Real.arctan (-(1 / (2 * x)) *
    (1 - (r ^ 2 + x ^ 2) - Real.sqrt (((r ^ 2 + x ^ 2) - 1) ^ 2 + 4 * x ^ 2)))

theorem singleBranchConicAngle_def (r x : ℝ) :
    singleBranchConicAngle r x = Real.arctan (-(1 / (2 * x)) *
      (1 - (r ^ 2 + x ^ 2) - Real.sqrt (((r ^ 2 + x ^ 2) - 1) ^ 2 + 4 * x ^ 2))) := rfl

/-- Strict positivity of the radicand `((r ^ 2 + x ^ 2) - 1) ^ 2 + 4 * x ^ 2` inside
`singleBranchConicAngle` whenever `x ≠ 0`. -/
theorem singleBranchConicAngle_radicand_pos {x : ℝ} (hx : x ≠ 0) (r : ℝ) :
    0 < ((r ^ 2 + x ^ 2) - 1) ^ 2 + 4 * x ^ 2 := by
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  positivity

private lemma sin_two_mul_arctan (t : ℝ) :
    Real.sin (2 * Real.arctan t) = 2 * t / (1 + t ^ 2) := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  calc
    2 * (t / Real.sqrt (1 + t ^ 2)) * (1 / Real.sqrt (1 + t ^ 2))
      = 2 * t / (Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2)) := by ring
    _ = 2 * t / (1 + t ^ 2) := by rw [Real.mul_self_sqrt hpos.le]

private lemma cos_two_mul_arctan (t : ℝ) :
    Real.cos (2 * Real.arctan t) = (1 - t ^ 2) / (1 + t ^ 2) := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  rw [Real.cos_two_mul', Real.sin_arctan, Real.cos_arctan, div_pow, div_pow,
    Real.sq_sqrt hpos.le]
  ring

/-- Exact vanishing of the principal-axis trigonometric cross-term coefficient at
`singleBranchConicAngle r x` when `x ≠ 0`. -/
theorem singleBranchConicAngle_crossTerm_eq_zero {x : ℝ} (hx : x ≠ 0) (r : ℝ) :
    (1 - (r ^ 2 + x ^ 2)) * Real.sin (2 * singleBranchConicAngle r x) +
      (-2 * x) * Real.cos (2 * singleBranchConicAngle r x) = 0 := by
  set S := Real.sqrt (((r ^ 2 + x ^ 2) - 1) ^ 2 + 4 * x ^ 2)
  set m := 1 - (r ^ 2 + x ^ 2)
  set t := -(1 / (2 * x)) * (m - S)
  change m * Real.sin (2 * Real.arctan t) + (-2 * x) * Real.cos (2 * Real.arctan t) = 0
  rw [sin_two_mul_arctan, cos_two_mul_arctan]
  have hS_sq : S ^ 2 = m ^ 2 + 4 * x ^ 2 := by
    have hrad : ((r ^ 2 + x ^ 2) - 1) ^ 2 + 4 * x ^ 2 = m ^ 2 + 4 * x ^ 2 := by
      dsimp [m]; ring
    dsimp [S]
    rw [Real.sq_sqrt (by positivity), hrad]
  have hxt : 2 * x * t = S - m := by
    dsimp [t]; field_simp [hx]; ring
  have hnum : m * (2 * t) + (-2 * x) * (1 - t ^ 2) = 0 := by
    have hmul : 2 * x * (m * (2 * t) + (-2 * x) * (1 - t ^ 2)) = 0 := by
      calc
        2 * x * (m * (2 * t) + (-2 * x) * (1 - t ^ 2))
          = (2 * x * t) ^ 2 + 2 * m * (2 * x * t) - 4 * x ^ 2 := by ring
        _ = (S - m) ^ 2 + 2 * m * (S - m) - 4 * x ^ 2 := by rw [hxt]
        _ = S ^ 2 - (m ^ 2 + 4 * x ^ 2) := by ring
        _ = 0 := by rw [hS_sq]; ring
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero hx)
  have hpos : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  calc
    m * (2 * t / (1 + t ^ 2)) + (-2 * x) * ((1 - t ^ 2) / (1 + t ^ 2))
      = (m * (2 * t) + (-2 * x) * (1 - t ^ 2)) / (1 + t ^ 2) := by ring
    _ = 0 := by rw [hnum, zero_div]

/-- Orthogonal rotation expansion of the homogeneous quadratic part of `singleBranchConicPoly` at
arbitrary angle `θ`. -/
theorem singleBranchConicQuad_rotate_general (r x θ ξ η : ℝ) :
    let l := ξ * Real.cos θ - η * Real.sin θ
    let u := ξ * Real.sin θ + η * Real.cos θ
    (r ^ 2 + x ^ 2) * l ^ 2 + (-2 * x) * l * u + u ^ 2 =
      ((r ^ 2 + x ^ 2) * Real.cos θ ^ 2 - 2 * x * Real.sin θ * Real.cos θ + Real.sin θ ^ 2) *
          ξ ^ 2 +
        ((1 - (r ^ 2 + x ^ 2)) * Real.sin (2 * θ) + (-2 * x) * Real.cos (2 * θ)) * ξ * η +
        ((r ^ 2 + x ^ 2) * Real.sin θ ^ 2 + 2 * x * Real.sin θ * Real.cos θ + Real.cos θ ^ 2) *
          η ^ 2 := by
  intro l u
  rw [Real.sin_two_mul, Real.cos_two_mul']
  dsimp [l, u]
  ring

/-- Principal-axis diagonalization of `(r ^ 2 + x ^ 2) * l ^ 2 + (-2 * x) * l * u + u ^ 2` with
vanishing `ξ * η` cross-term under `(l, u) = (ξ * cos θ - η * sin θ, ξ * sin θ + η * cos θ)` at
`θ = singleBranchConicAngle r x` when `x ≠ 0`. -/
theorem singleBranchConicQuad_rotate_eq {x : ℝ} (hx : x ≠ 0) (r ξ η : ℝ) :
    let θ := singleBranchConicAngle r x
    let l := ξ * Real.cos θ - η * Real.sin θ
    let u := ξ * Real.sin θ + η * Real.cos θ
    (r ^ 2 + x ^ 2) * l ^ 2 + (-2 * x) * l * u + u ^ 2 =
      ((r ^ 2 + x ^ 2) * Real.cos θ ^ 2 - 2 * x * Real.sin θ * Real.cos θ + Real.sin θ ^ 2) *
          ξ ^ 2 +
        ((r ^ 2 + x ^ 2) * Real.sin θ ^ 2 + 2 * x * Real.sin θ * Real.cos θ + Real.cos θ ^ 2) *
          η ^ 2 := by
  intro θ l u
  have hrot := singleBranchConicQuad_rotate_general r x θ ξ η
  dsimp only at hrot
  rw [hrot, singleBranchConicAngle_crossTerm_eq_zero hx r]
  ring

/-- Exact derivative `-2 * (qOut + x * l - u)` of the sending-end squared apparent-power map
`u ↦ (pOut + r * l) ^ 2 + (qOut + x * l - u) ^ 2` with respect to reactive control `u`. -/
theorem hasDerivAt_singleBranchConicPoly_u (pOut qOut r x l u : ℝ) :
    HasDerivAt (fun u ↦ (pOut + r * l) ^ 2 + (qOut + x * l - u) ^ 2)
      (-2 * (qOut + x * l - u)) u := by
  have hlin : HasDerivAt (fun u ↦ qOut + x * l - u) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub (qOut + x * l)
  have hsq : HasDerivAt (fun u ↦ (qOut + x * l - u) ^ 2) (-2 * (qOut + x * l - u)) u := by
    convert hlin.pow 2 using 1; ring
  exact hsq.const_add ((pOut + r * l) ^ 2)

/-- Exact partial derivative of `singleBranchConicPoly pOut qOut vIn r x l` with respect to `u`. -/
theorem hasDerivAt_singleBranchConicPoly_snd (pOut qOut vIn r x l u : ℝ) :
    HasDerivAt (singleBranchConicPoly pOut qOut vIn r x l) (-2 * (qOut + x * l - u)) u := by
  have heq : singleBranchConicPoly pOut qOut vIn r x l =
      fun u ↦ ((pOut + r * l) ^ 2 + (qOut + x * l - u) ^ 2) - vIn * l := by
    ext w; rw [singleBranchConicPoly_def]; ring
  rw [heq]
  simpa using (hasDerivAt_singleBranchConicPoly_u pOut qOut r x l u).sub_const (vIn * l)

/-- Closedness of the planar AC-exact locus `singleBranchConicLocus pOut qOut vIn r x`. -/
theorem isClosed_singleBranchConicLocus (pOut qOut vIn r x : ℝ) :
    IsClosed (singleBranchConicLocus pOut qOut vIn r x) := by
  rw [singleBranchConicLocus_def]
  have hcont : Continuous (fun lu : ℝ × ℝ ↦
      singleBranchConicPoly pOut qOut vIn r x lu.1 lu.2) := by
    simp only [singleBranchConicPoly_def]; fun_prop
  exact isClosed_eq hcont continuous_const

/-- Compactness of `singleBranchConicLocus pOut qOut vIn r x` in `ℝ × ℝ` whenever `r ≠ 0`. -/
theorem isCompact_singleBranchConicLocus {r : ℝ} (hr : r ≠ 0) (pOut qOut vIn x : ℝ) :
    IsCompact (singleBranchConicLocus pOut qOut vIn r x) := by
  set lc := singleBranchConicCenterL pOut vIn r
  set uc := singleBranchConicCenterU pOut qOut vIn r x
  set K := max (vIn * (vIn - 4 * pOut * r) / (4 * r ^ 2)) 0
  set Rl := Real.sqrt K / |r|
  set Ru := |x| * Rl + Real.sqrt K
  refine IsCompact.of_isClosed_subset
    ((isCompact_Icc (a := lc - Rl) (b := lc + Rl)).prod
      (isCompact_Icc (a := uc - Ru) (b := uc + Ru)))
    (isClosed_singleBranchConicLocus pOut qOut vIn r x) ?_
  intro lu hlu
  rw [mem_singleBranchConicLocus_iff, singleBranchConicPoly_eq_centered hr] at hlu
  have hK_nonneg : 0 ≤ K := le_max_right _ 0
  have hsum_le : r ^ 2 * (lu.1 - lc) ^ 2 + (x * (lu.1 - lc) - (lu.2 - uc)) ^ 2 ≤ K := by
    have heq : r ^ 2 * (lu.1 - lc) ^ 2 + (x * (lu.1 - lc) - (lu.2 - uc)) ^ 2 =
        vIn * (vIn - 4 * pOut * r) / (4 * r ^ 2) := by linarith
    exact heq.trans_le (le_max_left _ 0)
  have hr_pos : 0 < |r| := abs_pos.mpr hr
  have hdl_sq : (|r| * |lu.1 - lc|) ^ 2 ≤ (Real.sqrt K) ^ 2 := by
    rw [mul_pow, sq_abs, sq_abs, Real.sq_sqrt hK_nonneg]
    nlinarith [sq_nonneg (x * (lu.1 - lc) - (lu.2 - uc))]
  have hdl_mul : |r| * |lu.1 - lc| ≤ Real.sqrt K :=
    (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg K)).mp hdl_sq
  have hdl : |lu.1 - lc| ≤ Rl := by
    dsimp [Rl]; rwa [le_div_iff₀' hr_pos]
  have hw_sq : |x * (lu.1 - lc) - (lu.2 - uc)| ^ 2 ≤ (Real.sqrt K) ^ 2 := by
    rw [sq_abs, Real.sq_sqrt hK_nonneg]
    nlinarith [sq_nonneg (r * (lu.1 - lc))]
  have hw : |x * (lu.1 - lc) - (lu.2 - uc)| ≤ Real.sqrt K :=
    (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg K)).mp hw_sq
  have hdu : |lu.2 - uc| ≤ Ru := by
    have htri : |lu.2 - uc| ≤ |x * (lu.1 - lc)| + |x * (lu.1 - lc) - (lu.2 - uc)| :=
      calc
        |lu.2 - uc| = |x * (lu.1 - lc) - (x * (lu.1 - lc) - (lu.2 - uc))| :=
          congrArg abs (by ring)
        _ ≤ |x * (lu.1 - lc)| + |x * (lu.1 - lc) - (lu.2 - uc)| := by
          simpa only [Real.norm_eq_abs] using
            norm_sub_le (x * (lu.1 - lc)) (x * (lu.1 - lc) - (lu.2 - uc))
    rw [abs_mul] at htri
    exact htri.trans (add_le_add (mul_le_mul_of_nonneg_left hdl (abs_nonneg x)) hw)
  exact ⟨⟨by linarith [(abs_le.mp hdl).1], by linarith [(abs_le.mp hdl).2]⟩,
    ⟨by linarith [(abs_le.mp hdu).1], by linarith [(abs_le.mp hdu).2]⟩⟩

/-- Joint convexity of `(l, u) ↦ singleBranchConicPoly pOut qOut vIn r x l u` on `ℝ × ℝ`. -/
theorem convexOn_singleBranchConicPoly (pOut qOut vIn r x : ℝ) :
    ConvexOn ℝ Set.univ (fun lu : ℝ × ℝ ↦ singleBranchConicPoly pOut qOut vIn r x lu.1 lu.2) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  simp only [singleBranchConicPoly_def, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul]
  let X₁ := pOut + r * z₁.1
  let X₂ := pOut + r * z₂.1
  let Y₁ := qOut - z₁.2 + x * z₁.1
  let Y₂ := qOut - z₂.2 + x * z₂.1
  have hX : pOut + r * (a * z₁.1 + b * z₂.1) = a * X₁ + b * X₂ := by
    calc
      pOut + r * (a * z₁.1 + b * z₂.1) = (a + b) * pOut + r * (a * z₁.1 + b * z₂.1) := by
        rw [hab, one_mul]
      _ = a * X₁ + b * X₂ := by dsimp [X₁, X₂]; ring
  have hY : qOut - (a * z₁.2 + b * z₂.2) + x * (a * z₁.1 + b * z₂.1) = a * Y₁ + b * Y₂ := by
    calc
      qOut - (a * z₁.2 + b * z₂.2) + x * (a * z₁.1 + b * z₂.1) =
          (a + b) * qOut - (a * z₁.2 + b * z₂.2) + x * (a * z₁.1 + b * z₂.1) := by
        rw [hab, one_mul]
      _ = a * Y₁ + b * Y₂ := by dsimp [Y₁, Y₂]; ring
  rw [hX, hY]
  have hb_eq : b = 1 - a := by linarith
  have hident :
      (a * (X₁ ^ 2 + Y₁ ^ 2 - vIn * z₁.1) + b * (X₂ ^ 2 + Y₂ ^ 2 - vIn * z₂.1)) -
        ((a * X₁ + b * X₂) ^ 2 + (a * Y₁ + b * Y₂) ^ 2 - vIn * (a * z₁.1 + b * z₂.1)) =
      a * b * ((X₁ - X₂) ^ 2 + (Y₁ - Y₂) ^ 2) := by
    rw [hb_eq]; ring
  have hnonneg : 0 ≤ a * b * ((X₁ - X₂) ^ 2 + (Y₁ - Y₂) ^ 2) := by positivity
  linarith

/-- Convexity of the SOCP sublevel set
`{lu : ℝ × ℝ | singleBranchConicPoly pOut qOut vIn r x lu.1 lu.2 ≤ 0}`. -/
theorem convex_singleBranchConicSublevel (pOut qOut vIn r x : ℝ) :
    Convex ℝ {lu : ℝ × ℝ | singleBranchConicPoly pOut qOut vIn r x lu.1 lu.2 ≤ 0} := by
  simpa using (convexOn_singleBranchConicPoly pOut qOut vIn r x).convex_le 0

/-- Exact bridge between `ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin 2))` and the
nonnegative-current sublevel condition `0 ≤ l ∧ singleBranchConicPoly pOut qOut vIn r x l u ≤ 0`
when `0 ≤ vIn`. -/
theorem mem_rotatedSecondOrderCone_iff_singleBranchConicPoly_nonpos {vIn : ℝ} (hvIn : 0 ≤ vIn)
    (pOut qOut r x l u : ℝ) :
    WithLp.toLp 2 (WithLp.toLp 2 (vIn / 2, l),
        (!₂[pOut + r * l, qOut - u + x * l] : EuclideanSpace ℝ (Fin 2))) ∈
      ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin 2)) ↔
      0 ≤ l ∧ singleBranchConicPoly pOut qOut vIn r x l u ≤ 0 := by
  rw [mem_rotatedSecondOrderCone_branch_iff, singleBranchConicPoly_def]
  exact ⟨fun ⟨_, hl, hpq⟩ ↦ ⟨hl, sub_nonpos.mpr hpq⟩,
    fun ⟨hl, hpq⟩ ↦ ⟨hvIn, hl, sub_nonpos.mp hpq⟩⟩

end PlanarConic

/-! ### 3. Minimum-Current Dispatch and Lossless Current Approximation -/

section MinLossAndLossless

/-- Closed-form minimum squared branch current
`(vIn - 2 * pOut * r - √(vIn ^ 2 - 4 * vIn * pOut * r)) / (2 * r ^ 2)` on
`singleBranchConicLocus`. -/
noncomputable def singleBranchMinCurrent (pOut vIn r : ℝ) : ℝ :=
  (vIn - 2 * pOut * r - Real.sqrt (vIn ^ 2 - 4 * vIn * pOut * r)) / (2 * r ^ 2)

theorem singleBranchMinCurrent_def (pOut vIn r : ℝ) :
    singleBranchMinCurrent pOut vIn r =
      (vIn - 2 * pOut * r - Real.sqrt (vIn ^ 2 - 4 * vIn * pOut * r)) / (2 * r ^ 2) := rfl

/-- Closed-form minimum-loss reactive control `qOut + x * singleBranchMinCurrent pOut vIn r`
canceling sending-end reactive power flow at `singleBranchMinCurrent`. -/
noncomputable def singleBranchMinControl (pOut qOut vIn r x : ℝ) : ℝ :=
  qOut + x * singleBranchMinCurrent pOut vIn r

theorem singleBranchMinControl_def (pOut qOut vIn r x : ℝ) :
    singleBranchMinControl pOut qOut vIn r x = qOut + x * singleBranchMinCurrent pOut vIn r := rfl

/-- Nonnegativity of `singleBranchMinCurrent pOut vIn r` under `r ≠ 0`, `0 < vIn`, and the
loadability bound `4 * pOut * r ≤ vIn`. -/
theorem singleBranchMinCurrent_nonneg {pOut vIn r : ℝ} (hr : r ≠ 0) (hvIn : 0 < vIn)
    (hfeas : 4 * pOut * r ≤ vIn) :
    0 ≤ singleBranchMinCurrent pOut vIn r := by
  have hb : 0 ≤ vIn - 2 * pOut * r := by linarith
  have hsq : Real.sqrt (vIn ^ 2 - 4 * vIn * pOut * r) ≤ vIn - 2 * pOut * r :=
    Real.sqrt_le_iff.mpr ⟨hb, by nlinarith [sq_nonneg (pOut * r)]⟩
  have hden : 0 < 2 * r ^ 2 := mul_pos zero_lt_two (sq_pos_of_ne_zero hr)
  rw [singleBranchMinCurrent_def]
  exact div_nonneg (sub_nonneg.mpr hsq) hden.le

private lemma nonneg_of_div_nonneg_pos {a b : ℝ} (h : 0 ≤ a / b) (hb : 0 < b) : 0 ≤ a := by
  have hmul : 0 ≤ (a / b) * b := mul_nonneg h hb.le
  rwa [div_mul_cancel₀ a hb.ne'] at hmul

/-- Membership of `(singleBranchMinCurrent, singleBranchMinControl)` in `singleBranchConicLocus`
whenever `r ≠ 0`, `0 < vIn`, and `4 * pOut * r ≤ vIn`. -/
theorem mem_singleBranchConicLocus_min {pOut vIn r : ℝ} (hr : r ≠ 0) (hvIn : 0 < vIn)
    (hfeas : 4 * pOut * r ≤ vIn) (qOut x : ℝ) :
    (singleBranchMinCurrent pOut vIn r, singleBranchMinControl pOut qOut vIn r x) ∈
      singleBranchConicLocus pOut qOut vIn r x := by
  have hΔ : 0 ≤ vIn ^ 2 - 4 * vIn * pOut * r := by nlinarith
  set S := Real.sqrt (vIn ^ 2 - 4 * vIn * pOut * r)
  have hS : S ^ 2 = vIn ^ 2 - 4 * vIn * pOut * r := Real.sq_sqrt hΔ
  rw [mem_singleBranchConicLocus_iff, singleBranchConicPoly_def, singleBranchMinControl_def,
    singleBranchMinCurrent_def]
  set lMin := (vIn - 2 * pOut * r - S) / (2 * r ^ 2)
  change (pOut + r * lMin) ^ 2 + (qOut - (qOut + x * lMin) + x * lMin) ^ 2 - vIn * lMin = 0
  have hq : qOut - (qOut + x * lMin) + x * lMin = 0 := by ring
  have hp : pOut + r * lMin = (vIn - S) / (2 * r) := by
    dsimp [lMin]; field_simp [hr]; ring
  rw [hq, hp]
  dsimp [lMin]
  calc
    ((vIn - S) / (2 * r)) ^ 2 + 0 ^ 2 - vIn * ((vIn - 2 * pOut * r - S) / (2 * r ^ 2))
      = (S ^ 2 - (vIn ^ 2 - 4 * vIn * pOut * r)) / (4 * r ^ 2) := by field_simp [hr]; ring
    _ = 0 := by rw [hS, sub_self, zero_div]

/-- Exact solvability criterion for `singleBranchConicLocus` when `r ≠ 0` and `0 < vIn`: the locus
is nonempty if and only if `4 * pOut * r ≤ vIn`. -/
theorem nonempty_singleBranchConicLocus_iff {pOut vIn r : ℝ} (hr : r ≠ 0) (hvIn : 0 < vIn)
    (qOut x : ℝ) :
    (singleBranchConicLocus pOut qOut vIn r x).Nonempty ↔ 4 * pOut * r ≤ vIn := by
  refine ⟨fun ⟨lu, hlu⟩ ↦ ?_, fun hfeas ↦
    ⟨(singleBranchMinCurrent pOut vIn r, singleBranchMinControl pOut qOut vIn r x),
      mem_singleBranchConicLocus_min hr hvIn hfeas qOut x⟩⟩
  rw [mem_singleBranchConicLocus_iff, singleBranchConicPoly_eq_centered hr] at hlu
  have hdiv : 0 ≤ vIn * (vIn - 4 * pOut * r) / (4 * r ^ 2) := by
    nlinarith [sq_nonneg (r * (lu.1 - singleBranchConicCenterL pOut vIn r)),
      sq_nonneg (x * (lu.1 - singleBranchConicCenterL pOut vIn r) -
        (lu.2 - singleBranchConicCenterU pOut qOut vIn r x))]
  have hnum : 0 ≤ vIn * (vIn - 4 * pOut * r) :=
    nonneg_of_div_nonneg_pos hdiv (by positivity)
  have hsub : 0 ≤ vIn - 4 * pOut * r := nonneg_of_mul_nonneg_right hnum hvIn
  linarith

/-- Global minimum-current optimality: for `r ≠ 0`, every `(l, u)` in `singleBranchConicLocus`
satisfies `singleBranchMinCurrent pOut vIn r ≤ l`. -/
theorem singleBranchMinCurrent_le {pOut qOut vIn r x : ℝ} (hr : r ≠ 0) {lu : ℝ × ℝ}
    (hlu : lu ∈ singleBranchConicLocus pOut qOut vIn r x) :
    singleBranchMinCurrent pOut vIn r ≤ lu.1 := by
  rw [mem_singleBranchConicLocus_iff, singleBranchConicPoly_eq_centered hr] at hlu
  set lc := singleBranchConicCenterL pOut vIn r
  set Δ := vIn ^ 2 - 4 * vIn * pOut * r
  have hΔ_div : r ^ 2 * (lu.1 - lc) ^ 2 ≤ Δ / (4 * r ^ 2) := by
    have h1 : Δ = vIn * (vIn - 4 * pOut * r) := by dsimp [Δ]; ring
    rw [h1]
    nlinarith [sq_nonneg (x * (lu.1 - lc) - (lu.2 - singleBranchConicCenterU pOut qOut vIn r x))]
  have hΔ : 0 ≤ Δ :=
    nonneg_of_div_nonneg_pos (le_trans (by positivity) hΔ_div) (by positivity)
  have hsq_rad : (lu.1 - lc) ^ 2 ≤ (Real.sqrt Δ / (2 * r ^ 2)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hΔ]
    have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
    calc
      (lu.1 - lc) ^ 2 = (r ^ 2 * (lu.1 - lc) ^ 2) / r ^ 2 := by field_simp [hr]
      _ ≤ (Δ / (4 * r ^ 2)) / r ^ 2 := div_le_div_of_nonneg_right hΔ_div hr2.le
      _ = Δ / (2 * r ^ 2) ^ 2 := by ring
  have habs : |lu.1 - lc| ≤ Real.sqrt Δ / (2 * r ^ 2) :=
    (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rwa [sq_abs])
  have hlow : -(Real.sqrt Δ / (2 * r ^ 2)) ≤ lu.1 - lc := (abs_le.mp habs).1
  have hmin_eq : singleBranchMinCurrent pOut vIn r = lc - Real.sqrt Δ / (2 * r ^ 2) := by
    dsimp [lc, Δ]
    rw [singleBranchMinCurrent_def, singleBranchConicCenterL_def]
    ring
  linarith

/-- Uniqueness of minimum-loss dispatch on `singleBranchConicLocus` when `r ≠ 0`: any locus point
`lu` achieves `lu.1 = singleBranchMinCurrent pOut vIn r` if and only if
`lu = (singleBranchMinCurrent pOut vIn r, singleBranchMinControl pOut qOut vIn r x)`. -/
theorem eq_min_iff_of_mem_singleBranchConicLocus {pOut qOut vIn r x : ℝ} (hr : r ≠ 0)
    {lu : ℝ × ℝ} (hlu : lu ∈ singleBranchConicLocus pOut qOut vIn r x) :
    lu.1 = singleBranchMinCurrent pOut vIn r ↔
      lu = (singleBranchMinCurrent pOut vIn r, singleBranchMinControl pOut qOut vIn r x) := by
  refine ⟨fun hl1 ↦ Prod.ext hl1 ?_, fun hpair ↦ congrArg Prod.fst hpair⟩
  rw [mem_singleBranchConicLocus_iff, singleBranchConicPoly_eq_centered hr] at hlu
  set lc := singleBranchConicCenterL pOut vIn r
  set Δ := vIn ^ 2 - 4 * vIn * pOut * r
  have hΔ : 0 ≤ Δ := by
    have hnonneg : 0 ≤ Δ / (4 * r ^ 2) := by
      have h1 : Δ = vIn * (vIn - 4 * pOut * r) := by dsimp [Δ]; ring
      rw [h1]
      nlinarith [sq_nonneg (r * (lu.1 - lc)),
        sq_nonneg (x * (lu.1 - lc) - (lu.2 - singleBranchConicCenterU pOut qOut vIn r x))]
    exact nonneg_of_div_nonneg_pos hnonneg (by positivity)
  have hdl : lu.1 - lc = -Real.sqrt Δ / (2 * r ^ 2) := by
    rw [hl1, singleBranchMinCurrent_def]
    dsimp [lc, Δ]
    rw [singleBranchConicCenterL_def]; ring
  have hr_term : r ^ 2 * (lu.1 - lc) ^ 2 = vIn * (vIn - 4 * pOut * r) / (4 * r ^ 2) := by
    rw [hdl, div_pow, neg_sq, Real.sq_sqrt hΔ]
    dsimp [Δ]; field_simp [hr]; ring
  have hzero_sq :
      (x * (lu.1 - lc) - (lu.2 - singleBranchConicCenterU pOut qOut vIn r x)) ^ 2 = 0 := by
    linarith
  have hzero := sq_eq_zero_iff.mp hzero_sq
  rw [singleBranchConicCenterU_eq hr] at hzero
  rw [singleBranchMinControl_def, ← hl1]
  dsimp [lc] at hzero
  linarith

/-- Lossless current approximation `(pOut ^ 2 + (qOut - u) ^ 2) / vIn` neglecting series branch
losses in the sending-end apparent power numerator. -/
noncomputable def singleBranchLosslessCurrent (pOut qOut vIn u : ℝ) : ℝ :=
  (pOut ^ 2 + (qOut - u) ^ 2) / vIn

theorem singleBranchLosslessCurrent_def (pOut qOut vIn u : ℝ) :
    singleBranchLosslessCurrent pOut qOut vIn u = (pOut ^ 2 + (qOut - u) ^ 2) / vIn := rfl

/-- Exact residual identity between the AC-exact squared current `lu.1` and
`singleBranchLosslessCurrent` on `singleBranchConicLocus` when `0 < vIn`. -/
theorem mul_sub_singleBranchLosslessCurrent {pOut qOut vIn r x : ℝ} (hvIn : 0 < vIn)
    {lu : ℝ × ℝ} (hlu : lu ∈ singleBranchConicLocus pOut qOut vIn r x) :
    vIn * (lu.1 - singleBranchLosslessCurrent pOut qOut vIn lu.2) =
      2 * (r * pOut + x * (qOut - lu.2)) * lu.1 + (r ^ 2 + x ^ 2) * lu.1 ^ 2 := by
  rw [mem_singleBranchConicLocus_iff, singleBranchConicPoly_def] at hlu
  rw [singleBranchLosslessCurrent_def, mul_sub, mul_div_cancel₀ _ hvIn.ne']
  linear_combination -hlu

/-- In the forward power-flow regime `0 ≤ r * pOut + x * (qOut - lu.2)` with `0 < vIn`, the
lossless current approximation underestimates the AC-exact current and overestimates the
receiving-end squared voltage. -/
theorem singleBranchReceivingVoltage_le_approx_of_forward {pOut qOut vIn r x : ℝ}
    (hvIn : 0 < vIn) {lu : ℝ × ℝ} (hlu : lu ∈ singleBranchConicLocus pOut qOut vIn r x)
    (hfwd : 0 ≤ r * pOut + x * (qOut - lu.2)) :
    singleBranchLosslessCurrent pOut qOut vIn lu.2 ≤ lu.1 ∧
      singleBranchReceivingVoltage vIn pOut (qOut - lu.2) r x lu.1 ≤
        singleBranchReceivingVoltage vIn pOut (qOut - lu.2) r x
          (singleBranchLosslessCurrent pOut qOut vIn lu.2) := by
  have hl_nonneg : 0 ≤ lu.1 := fst_nonneg_of_mem_singleBranchConicLocus hvIn hlu
  have hres := mul_sub_singleBranchLosslessCurrent hvIn hlu
  have hrhs : 0 ≤ 2 * (r * pOut + x * (qOut - lu.2)) * lu.1 + (r ^ 2 + x ^ 2) * lu.1 ^ 2 :=
    add_nonneg (mul_nonneg (mul_nonneg zero_le_two hfwd) hl_nonneg)
      (mul_nonneg (add_nonneg (sq_nonneg r) (sq_nonneg x)) (sq_nonneg lu.1))
  have hdiff : 0 ≤ lu.1 - singleBranchLosslessCurrent pOut qOut vIn lu.2 :=
    nonneg_of_mul_nonneg_right (hres ▸ hrhs) hvIn
  have hle : singleBranchLosslessCurrent pOut qOut vIn lu.2 ≤ lu.1 := sub_nonneg.mp hdiff
  exact ⟨hle, singleBranchReceivingVoltage_antitone vIn pOut (qOut - lu.2) r x hle⟩

end MinLossAndLossless

/-! ### 4. Two-Bus `BranchFlow` Network Bridge and Concrete Witnesses -/

section TwoBusBridgeAndWitnesses

/-- Exact equivalence on the two-bus feeder `0 → 1` (`radialFrom 1`, `radialTo 1`) with `0 < vIn`
between coupled `IsDistFlowOhm` + `IsBranchACExact` and membership in `singleBranchConicLocus`
paired with `singleBranchReceivingVoltage`. -/
theorem twoBus_ohm_acExact_iff_singleBranchConicLocus {vIn : ℝ} (hvIn : 0 < vIn)
    (pOut qOut r x l u vOut : ℝ) :
    let P : Fin 1 → ℝ := ![singleBranchSendingFlow pOut r l]
    let Q : Fin 1 → ℝ := ![singleBranchSendingFlow (qOut - u) x l]
    (IsDistFlowOhm (radialFrom 1) (radialTo 1) ![r] ![x] P Q ![vIn, vOut] ![l] ∧
        IsBranchACExact (radialFrom 1) P Q ![vIn, vOut] ![l]) ↔
      (l, u) ∈ singleBranchConicLocus pOut qOut vIn r x ∧
        vOut = singleBranchReceivingVoltage vIn pOut (qOut - u) r x l := by
  intro P Q
  rw [isDistFlowOhm_iff, isBranchACExact_iff, mem_singleBranchConicLocus_iff]
  refine ⟨fun ⟨hohm, _, hac⟩ ↦ ?_, fun ⟨hconic, hvOut⟩ ↦ ?_⟩
  · have hohm0 := hohm 0
    simp only [radialFrom_apply, radialTo_apply, Fin.succ_zero_eq_one, Fin.castSucc_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hohm0
    have hac0 := (hac 0).2
    simp only [radialFrom_apply, Fin.castSucc_zero, Matrix.cons_val_zero] at hac0
    have hconic : singleBranchConicPoly pOut qOut vIn r x l u = 0 := by
      simp only [P, Q, Matrix.cons_val_zero, singleBranchSendingFlow_def] at hac0
      rw [singleBranchConicPoly_def]; linarith
    have hvOut : vOut = singleBranchReceivingVoltage vIn pOut (qOut - u) r x l :=
      (singleBranch_ohm_iff (pIn := P 0) (qIn := Q 0) rfl rfl).mp hohm0
    exact ⟨hconic, hvOut⟩
  · have hl_nonneg : 0 ≤ l :=
      fst_nonneg_of_mem_singleBranchConicLocus hvIn (mem_singleBranchConicLocus_iff.mpr hconic)
    have hac0 : (P 0) ^ 2 + (Q 0) ^ 2 = vIn * l := by
      simp only [P, Q, Matrix.cons_val_zero, singleBranchSendingFlow_def]
      rw [singleBranchConicPoly_def] at hconic
      linarith
    have hohm0 : vOut = vIn - 2 * (r * P 0 + x * Q 0) + (r ^ 2 + x ^ 2) * l :=
      (singleBranch_ohm_iff (pIn := P 0) (qIn := Q 0) rfl rfl).mpr hvOut
    have hvOut_nonneg : 0 ≤ vOut := singleBranch_receivingVoltage_nonneg hvIn hac0 hohm0
    refine ⟨fun e ↦ ?_, fun i ↦ ?_, fun e ↦ ?_⟩
    · rw [Subsingleton.elim e 0]
      simp only [radialFrom_apply, radialTo_apply, Fin.succ_zero_eq_one, Fin.castSucc_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact hohm0
    · fin_cases i
      · exact hvIn.le
      · exact hvOut_nonneg
    · rw [Subsingleton.elim e 0]
      simp only [radialFrom_apply, Fin.castSucc_zero, Matrix.cons_val_zero]
      exact ⟨hl_nonneg, hac0⟩

/-- Non-slack nodal conservation on the two-bus feeder `0 → 1` is equivalent to reconstructing
`P 0` via `singleBranchSendingFlow (-inj 1) (r 0) (l 0)`. -/
theorem twoBus_nodalNetBranchFlow_iff_singleBranchSendingFlow (r P l : Fin 1 → ℝ)
    (inj : Fin 2 → ℝ) :
    (∀ i : Fin 2, i ≠ 0 → nodalNetBranchFlow (radialFrom 1) (radialTo 1) r P l i = -inj i) ↔
      P 0 = singleBranchSendingFlow (-inj 1) (r 0) (l 0) := by
  rw [singleBranchSendingFlow_def]
  refine ⟨fun h ↦ ?_, fun h i hi ↦ ?_⟩
  · have h1 := h 1 (by decide)
    simp only [nodalNetBranchFlow_apply, Fin.sum_univ_one, radialTo_apply, Fin.succ_zero_eq_one,
      ↓reduceIte, radialFrom_apply, Fin.castSucc_zero, one_ne_zero, sub_zero] at h1
    linarith
  · fin_cases i
    · exact absurd rfl hi
    · simp only [Fin.mk_one, nodalNetBranchFlow_apply, Fin.sum_univ_one, radialTo_apply,
        Fin.succ_zero_eq_one, ↓reduceIte, radialFrom_apply, Fin.castSucc_zero, one_ne_zero,
        sub_zero]
      linarith

/-- Concrete positive resistive-inductive minimum-loss witness (`r = x = 1/10`, `vIn = 1`,
`pOut = 1/5`, `qOut = 3/10`): the minimum-loss pair `(lMin, uMin)` has `0 < lMin < 1`,
`3/10 < uMin`, rational receiving-end squared voltage `24/25`, and induces an AC-exact and
`IsSOCPDistFlowFeasible` two-bus state. -/
theorem singleBranch_positive_minLoss_witness :
    let r : ℝ := 1 / 10
    let x : ℝ := 1 / 10
    let vIn : ℝ := 1
    let pOut : ℝ := 1 / 5
    let qOut : ℝ := 3 / 10
    let lMin := singleBranchMinCurrent pOut vIn r
    let uMin := singleBranchMinControl pOut qOut vIn r x
    let P : Fin 1 → ℝ := ![singleBranchSendingFlow pOut r lMin]
    let Q : Fin 1 → ℝ := ![singleBranchSendingFlow (qOut - uMin) x lMin]
    let v : Fin 2 → ℝ := ![vIn, 24 / 25]
    0 < lMin ∧ lMin < 1 ∧ 3 / 10 < uMin ∧
      (lMin, uMin) ∈ singleBranchConicLocus pOut qOut vIn r x ∧
      singleBranchReceivingVoltage vIn pOut (qOut - uMin) r x lMin = 24 / 25 ∧
      IsBranchACExact (radialFrom 1) P Q v ![lMin] ∧
      IsSOCPDistFlowFeasible (radialFrom 1) (radialTo 1) 0 vIn ![r] ![x] ![1]
        ![81 / 100, 81 / 100] ![121 / 100, 121 / 100]
        ![P 0, -pOut] ![0, -(qOut - uMin)] P Q v ![lMin] := by
  intro r x vIn pOut qOut lMin uMin P Q v
  have hr : r ≠ 0 := by norm_num [r]
  have hvIn : 0 < vIn := by norm_num [vIn]
  have hfeas : 4 * pOut * r ≤ vIn := by norm_num [pOut, r, vIn]
  have hmem : (lMin, uMin) ∈ singleBranchConicLocus pOut qOut vIn r x :=
    mem_singleBranchConicLocus_min hr hvIn hfeas qOut x
  have hsqrt_lt : Real.sqrt (vIn ^ 2 - 4 * vIn * pOut * r) < 24 / 25 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num [vIn, pOut, r]
  have hsqrt_gt : (47 / 50 : ℝ) < Real.sqrt (vIn ^ 2 - 4 * vIn * pOut * r) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num [vIn, pOut, r]
  have hv_sub : vIn - 2 * pOut * r = 24 / 25 := by norm_num [vIn, pOut, r]
  have hr2 : 2 * r ^ 2 = 1 / 50 := by norm_num [r]
  have hl_pos : 0 < lMin := by
    dsimp [lMin]; rw [singleBranchMinCurrent_def, hv_sub, hr2]
    exact div_pos (sub_pos.mpr hsqrt_lt) (by norm_num)
  have hl_lt : lMin < 1 := by
    dsimp [lMin]; rw [singleBranchMinCurrent_def, hv_sub, hr2, div_lt_one (by norm_num)]
    exact sub_lt_iff_lt_add'.mpr (by linarith [hsqrt_gt])
  have hu_gt : 3 / 10 < uMin := by
    dsimp [uMin]; rw [singleBranchMinControl_def]
    have hx_pos : (0 : ℝ) < x := by norm_num [x]
    have hq_eq : qOut = 3 / 10 := rfl
    nlinarith [hl_pos]
  have hvOut_eq : singleBranchReceivingVoltage vIn pOut (qOut - uMin) r x lMin = 24 / 25 := by
    rw [singleBranchReceivingVoltage_def]
    dsimp [uMin]
    rw [singleBranchMinControl_def]
    norm_num [vIn, pOut, qOut, r, x]
    ring
  obtain ⟨hohm, hac⟩ := (twoBus_ohm_acExact_iff_singleBranchConicLocus hvIn pOut qOut r x
    lMin uMin (24 / 25)).mpr ⟨hmem, hvOut_eq.symm⟩
  refine ⟨hl_pos, hl_lt, hu_gt, hmem, hvOut_eq, hac, ?_⟩
  rw [isSOCPDistFlowFeasible_iff]
  refine ⟨rfl, ?_, ?_, hohm, hac.isBranchSOCPRelaxed, ?_, ?_⟩
  · rw [twoBus_nodalNetBranchFlow_iff_singleBranchSendingFlow]
    simp [P]
  · rw [twoBus_nodalNetBranchFlow_iff_singleBranchSendingFlow]
    simp [Q]
  · rw [isVoltageBounded_iff]
    intro i; fin_cases i <;> simp [v, vIn] <;> norm_num
  · rw [isBranchThermalBounded_iff]
    intro e
    rw [Subsingleton.elim e 0]
    have hac0 := (hac.2 0).2
    simp only [radialFrom_apply, Fin.castSucc_zero, Matrix.cons_val_zero] at hac0 ⊢
    refine ⟨by norm_num, ?_⟩
    dsimp only [P, Q]
    simp only [Matrix.cons_val_zero]
    rw [hac0]
    have hvIn_eq : vIn = 1 := rfl
    rw [hvIn_eq, one_mul, one_pow]
    exact hl_lt.le

/-- Sharpness witness beyond the single-branch loadability boundary (`vIn = 1`, `r = 1/2`,
`x = 1/10`, `pOut = 1`, `qOut = 0`, where `4 * pOut * r = 2 > 1 = vIn`): the AC-exact conic locus
is empty. -/
theorem singleBranchConicLocus_sharpness_empty :
    singleBranchConicLocus 1 0 1 (1 / 2) (1 / 10) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro lu hlu
  have hfeas := (nonempty_singleBranchConicLocus_iff (by norm_num : (1 / 2 : ℝ) ≠ 0)
    zero_lt_one 0 (1 / 10)).mp ⟨lu, hlu⟩
  norm_num at hfeas

/-- Two-bus network insolvability corollary at `vIn = 1`, `r = 1/2`, `x = 1/10`, `pOut = 1`,
`qOut = 0`: no `(l, u, vOut)` satisfies coupled `IsDistFlowOhm` and `IsBranchACExact`. -/
theorem not_twoBus_acExact_ohm_of_loadability_exceeded (l u vOut : ℝ) :
    let P : Fin 1 → ℝ := ![singleBranchSendingFlow 1 (1 / 2) l]
    let Q : Fin 1 → ℝ := ![singleBranchSendingFlow (0 - u) (1 / 10) l]
    ¬ (IsDistFlowOhm (radialFrom 1) (radialTo 1) ![1 / 2] ![1 / 10] P Q ![1, vOut] ![l] ∧
        IsBranchACExact (radialFrom 1) P Q ![1, vOut] ![l]) := by
  intro P Q h
  have hmem := ((twoBus_ohm_acExact_iff_singleBranchConicLocus zero_lt_one 1 0 (1 / 2) (1 / 10)
    l u vOut).mp h).1
  rw [singleBranchConicLocus_sharpness_empty] at hmem
  exact hmem

end TwoBusBridgeAndWitnesses

end Optimization
