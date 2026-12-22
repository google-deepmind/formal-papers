module

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import PaperLib.NumericalAnalysis.TimeIntegration.OperatorSplitting

import Mathlib.Tactic.Module

/-!
# HLL / HLLC Approximate Riemann Solvers and Godunov's Order-Barrier Theorem

Reusable finite-volume Riemann-solver and linear-advection stencil theory directly on canonical
real vector spaces (`[AddCommGroup E] [Module ℝ E]`) and `ℤ → ℝ` (zero proxy structs):

1. **Harten–Lax–van Leer (HLL) two-wave Riemann solver**:
   intermediate integral-average state `hllState`, intermediate flux `hllStarFlux`, full
   piecewise numerical flux `hllFlux`, Rankine–Hugoniot jump identities across both bounding waves
   (`hllStarFlux_sub_left`, `hllStarFlux_sub_right`) and uniqueness
   (`eq_hllState_and_hllStarFlux_of_rankineHugoniot`), diagonal consistency (`hllState_self`,
   `hllStarFlux_self`, `hllFlux_self`), wave-boundary continuity (`hllStarFlux_zero_left`,
   `hllStarFlux_zero_right`), exact reflection anti-symmetry (`hllStarFlux_reverse`,
   `hllFlux_reverse`), reduction to the Lax–Friedrichs / Rusanov flux (`hllStarFlux_symm`,
   `hllFlux_symm_eq_laxFriedrichsFlux`, `hllFlux_symm_eq_rusanovFlux`), Bouchut–Toro
   convex-combination decomposition (`hllState_eq_convex_comb`), and scalar invariant-domain
   bounds (`hllState_mem_Icc_min_max`).
2. **Harten–Lax–van Leer–Contact (HLLC) three-wave Riemann solver**:
   star-region Rankine–Hugoniot flux `hllcStarFlux`, three-wave numerical flux `hllcFlux`,
   wave-jump identity (`hllcStarFlux_rankineHugoniot`), diagonal consistency (`hllcFlux_self`),
   integral-consistency equivalence with the contact Rankine–Hugoniot jump
   (`hllc_integral_consistency_iff_contact_rankineHugoniot`), collapse to HLL when
   `uStarL = uStarR` (`hllcStarFlux_eq_hllStarFlux_of_integral_consistency`,
   `hllcFlux_eq_hllFlux_of_integral_consistency`), and exact reflection anti-symmetry
   (`hllcFlux_reverse`).
3. **Godunov's order-barrier theorem for linear finite-stencil schemes on `ℤ → ℝ`**:
   linear finite-stencil update `linearStencilStep`, monotonicity predicate
   `IsMonotoneLinearStencil` (with positive/negative witnesses and equivalence
   `isMonotoneLinearStencil_iff_nonneg`), second-order advection consistency predicate
   `IsSecondOrderAdvectionStencil` (with Lax–Wendroff positive witness and first-order upwind
   negative witness), the unit-sum TVD equivalence on `ℤ → ℝ`
   (`isTVD_iff_nonneg_of_sum_eq_one`, `isTVD_iff_isMonotoneLinearStencil_of_sum_eq_one`),
   **Godunov's order-barrier theorem** (`godunov_order_barrier`,
   `not_monotone_and_secondOrder_of_mem_Ioo`), and its **TVD order-barrier corollary**
   (`godunov_tvd_order_barrier`).

## Main declarations

- `NumericalAnalysis.FiniteVolume`: `hllState`, `hllState_def`, `hllStarFlux`, `hllStarFlux_def`,
  `hllFlux`, `hllFlux_def`, `hllFlux_of_nonneg_left`, `hllFlux_of_nonpos_right`,
  `hllFlux_of_neg_of_pos`, `smul_hllState`, `smul_hllStarFlux`, `hllStarFlux_sub_left`,
  `hllStarFlux_sub_right`, `eq_hllState_and_hllStarFlux_of_rankineHugoniot`, `hllState_self`,
  `hllStarFlux_self`, `hllFlux_self`, `hllStarFlux_zero_left`, `hllStarFlux_zero_right`,
  `hllStarFlux_reverse`, `hllFlux_reverse`, `hllStarFlux_symm`,
  `hllFlux_symm_eq_laxFriedrichsFlux`, `hllFlux_symm_eq_rusanovFlux`,
  `laxFriedrichsFlux_eq_rusanovFlux`, `hllState_eq_convex_comb`, `hllState_mem_Icc_min_max`,
  `hllcStarFlux`, `hllcStarFlux_def`, `hllcFlux`, `hllcFlux_def`,
  `hllcStarFlux_rankineHugoniot`, `hllcStarFlux_self`, `hllcStarFlux_zero_speed`,
  `hllcStarFlux_reverse`, `hllcFlux_self`,
  `hllcStarFlux_eq_hllStarFlux_of_integral_consistency`,
  `hllc_integral_consistency_iff_contact_rankineHugoniot`,
  `hllcFlux_eq_hllFlux_of_integral_consistency`, `hllcFlux_reverse`, `linearStencilStep`,
  `linearStencilStep_def`, `IsMonotoneLinearStencil`, `isMonotoneLinearStencil_def`,
  `isMonotoneLinearStencil_iff`, `isMonotoneLinearStencil_upwind`,
  `not_isMonotoneLinearStencil_laxWendroff_half`, `isMonotoneLinearStencil_iff_nonneg`,
  `IsSecondOrderAdvectionStencil`, `isSecondOrderAdvectionStencil_def`,
  `isSecondOrderAdvectionStencil_iff`, `isSecondOrderAdvectionStencil_laxWendroff`,
  `not_isSecondOrderAdvectionStencil_upwind_half`, `godunov_order_barrier`,
  `not_monotone_and_secondOrder_of_mem_Ioo`, `hasBoundedDiscreteTV_linearStencilStep_unitStep`,
  `discreteTotalVariation_linearStencilStep_unitStep`, `isTVD_iff_nonneg_of_sum_eq_one`,
  `isTVD_iff_isMonotoneLinearStencil_of_sum_eq_one`, `godunov_tvd_order_barrier`.

## References

* Philippe G. LeFloch, Carlos Parés, Ernesto Pimentel-García, *A Class of Well-Balanced
  Algorithms for Relativistic Fluids on a Schwarzschild Background*, arXiv:2011.07587 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace NumericalAnalysis.FiniteVolume

/-! ### 1. Harten–Lax–van Leer (HLL) Two-Wave Approximate Riemann Solver -/

section HLL

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Integral-average intermediate state of the Harten–Lax–van Leer (HLL) two-wave Riemann solver
for bounding wave speeds $s_L, s_R \in \mathbb{R}$, left/right states $u_L, u_R \in E$, and
left/right physical fluxes $f_L, f_R \in E$:
$u^{\mathrm{HLL}} = (s_R - s_L)^{-1} (s_R u_R - s_L u_L - (f_R - f_L))$. -/
noncomputable def hllState (sL sR : ℝ) (uL uR fL fR : E) : E :=
  (sR - sL)⁻¹ • (sR • uR - sL • uL - (fR - fL))

/-- Definitional unfolding of `hllState`. -/
theorem hllState_def (sL sR : ℝ) (uL uR fL fR : E) :
    hllState sL sR uL uR fL fR = (sR - sL)⁻¹ • (sR • uR - sL • uL - (fR - fL)) := rfl

/-- Intermediate star-region numerical flux of the HLL two-wave Riemann solver:
$F^{\mathrm{HLL}}_* = (s_R - s_L)^{-1}(s_R f_L - s_L f_R + s_L s_R (u_R - u_L))$. -/
noncomputable def hllStarFlux (sL sR : ℝ) (uL uR fL fR : E) : E :=
  (sR - sL)⁻¹ • (sR • fL - sL • fR + (sL * sR) • (uR - uL))

/-- Definitional unfolding of `hllStarFlux`. -/
theorem hllStarFlux_def (sL sR : ℝ) (uL uR fL fR : E) :
    hllStarFlux sL sR uL uR fL fR =
      (sR - sL)⁻¹ • (sR • fL - sL • fR + (sL * sR) • (uR - uL)) := rfl

/-- Full piecewise HLL numerical flux across an interface with wave speeds $s_L, s_R$:
returns $f_L$ for supersonic right-going flow ($0 \le s_L$), $f_R$ for supersonic left-going flow
($s_R \le 0$), and `hllStarFlux sL sR uL uR fL fR` in the subsonic regime ($s_L < 0 < s_R$). -/
noncomputable def hllFlux (sL sR : ℝ) (uL uR fL fR : E) : E :=
  if 0 ≤ sL then fL else if sR ≤ 0 then fR else hllStarFlux sL sR uL uR fL fR

/-- Definitional unfolding of `hllFlux`. -/
theorem hllFlux_def (sL sR : ℝ) (uL uR fL fR : E) :
    hllFlux sL sR uL uR fL fR =
      if 0 ≤ sL then fL else if sR ≤ 0 then fR else hllStarFlux sL sR uL uR fL fR := rfl

/-- Supersonic right-going branch of `hllFlux`: when $0 \le s_L$, `hllFlux` equals $f_L$. -/
theorem hllFlux_of_nonneg_left {sL : ℝ} (hsL : 0 ≤ sL) (sR : ℝ) (uL uR fL fR : E) :
    hllFlux sL sR uL uR fL fR = fL := by
  simp [hllFlux_def, hsL]

/-- Supersonic left-going branch of `hllFlux`: when $s_L < 0$ and $s_R \le 0$, `hllFlux` equals
$f_R$. -/
theorem hllFlux_of_nonpos_right {sL sR : ℝ} (hsL : sL < 0) (hsR : sR ≤ 0) (uL uR fL fR : E) :
    hllFlux sL sR uL uR fL fR = fR := by
  simp [hllFlux_def, not_le.mpr hsL, hsR]

/-- Subsonic branch of `hllFlux`: when $s_L < 0 < s_R$, `hllFlux` equals `hllStarFlux`. -/
theorem hllFlux_of_neg_of_pos {sL sR : ℝ} (hsL : sL < 0) (hsR : 0 < sR) (uL uR fL fR : E) :
    hllFlux sL sR uL uR fL fR = hllStarFlux sL sR uL uR fL fR := by
  simp [hllFlux_def, not_le.mpr hsL, not_le.mpr hsR]

/-- Scaling identity for the HLL intermediate state when $s_L \ne s_R$. -/
theorem smul_hllState {sL sR : ℝ} (h : sL ≠ sR) (uL uR fL fR : E) :
    (sR - sL) • hllState sL sR uL uR fL fR = sR • uR - sL • uL - (fR - fL) := by
  rw [hllState_def, smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr h.symm), one_smul]

/-- Scaling identity for the HLL star flux when $s_L \ne s_R$. -/
theorem smul_hllStarFlux {sL sR : ℝ} (h : sL ≠ sR) (uL uR fL fR : E) :
    (sR - sL) • hllStarFlux sL sR uL uR fL fR =
      sR • fL - sL • fR + (sL * sR) • (uR - uL) := by
  rw [hllStarFlux_def, smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr h.symm), one_smul]

/-- Left Rankine–Hugoniot jump relation for the HLL solver whenever $s_L \ne s_R$:
$F^{\mathrm{HLL}}_* - f_L = s_L (u^{\mathrm{HLL}} - u_L)$. -/
theorem hllStarFlux_sub_left {sL sR : ℝ} (h : sL ≠ sR) (uL uR fL fR : E) :
    hllStarFlux sL sR uL uR fL fR - fL = sL • (hllState sL sR uL uR fL fR - uL) := by
  apply smul_right_injective E (sub_ne_zero.mpr h.symm)
  dsimp only
  rw [smul_sub, smul_hllStarFlux h, smul_comm (sR - sL) sL, smul_sub (sR - sL), smul_hllState h]
  module

/-- Right Rankine–Hugoniot jump relation for the HLL solver whenever $s_L \ne s_R$:
$F^{\mathrm{HLL}}_* - f_R = s_R (u^{\mathrm{HLL}} - u_R)$. -/
theorem hllStarFlux_sub_right {sL sR : ℝ} (h : sL ≠ sR) (uL uR fL fR : E) :
    hllStarFlux sL sR uL uR fL fR - fR = sR • (hllState sL sR uL uR fL fR - uR) := by
  apply smul_right_injective E (sub_ne_zero.mpr h.symm)
  dsimp only
  rw [smul_sub, smul_hllStarFlux h, smul_comm (sR - sL) sR, smul_sub (sR - sL), smul_hllState h]
  module

/-- Uniqueness of the HLL intermediate state and flux: any pair $(u_*, F_*)$ satisfying both
left and right Rankine–Hugoniot jump relations for distinct wave speeds $s_L \ne s_R$ coincides
with `(hllState sL sR uL uR fL fR, hllStarFlux sL sR uL uR fL fR)`. -/
theorem eq_hllState_and_hllStarFlux_of_rankineHugoniot {sL sR : ℝ} (h : sL ≠ sR)
    {uL uR fL fR uStar fStar : E}
    (hL : fStar - fL = sL • (uStar - uL)) (hR : fStar - fR = sR • (uStar - uR)) :
    uStar = hllState sL sR uL uR fL fR ∧ fStar = hllStarFlux sL sR uL uR fL fR := by
  have hu : uStar = hllState sL sR uL uR fL fR := by
    apply smul_right_injective E (sub_ne_zero.mpr h.symm)
    dsimp only
    rw [smul_hllState h]
    have hdiff : (fStar - fL) - (fStar - fR) = sL • (uStar - uL) - sR • (uStar - uR) := by
      rw [hL, hR]
    have hsub : fR - fL = sL • (uStar - uL) - sR • (uStar - uR) := by
      simpa only [sub_sub_sub_cancel_left] using hdiff
    rw [hsub]
    module
  refine ⟨hu, ?_⟩
  rw [← sub_eq_zero]
  have h1 := hllStarFlux_sub_left h uL uR fL fR
  rw [← hu] at h1
  rw [show fStar - hllStarFlux sL sR uL uR fL fR =
      (fStar - fL) - (hllStarFlux sL sR uL uR fL fR - fL) by abel, hL, h1, sub_self]

/-- Diagonal consistency of `hllState`: for $s_L \ne s_R$, `hllState sL sR u u f f = u`. -/
theorem hllState_self {sL sR : ℝ} (h : sL ≠ sR) (u f : E) :
    hllState sL sR u u f f = u := by
  apply smul_right_injective E (sub_ne_zero.mpr h.symm)
  dsimp only
  rw [smul_hllState h]
  module

/-- Diagonal consistency of `hllStarFlux`: for $s_L \ne s_R$, `hllStarFlux sL sR u u f f = f`. -/
theorem hllStarFlux_self {sL sR : ℝ} (h : sL ≠ sR) (u f : E) :
    hllStarFlux sL sR u u f f = f := by
  apply smul_right_injective E (sub_ne_zero.mpr h.symm)
  dsimp only
  rw [smul_hllStarFlux h]
  module

/-- Diagonal consistency of `hllFlux`: for $s_L < s_R$, `hllFlux sL sR u u f f = f`. -/
theorem hllFlux_self {sL sR : ℝ} (h : sL < sR) (u f : E) :
    hllFlux sL sR u u f f = f := by
  rw [hllFlux_def]
  split_ifs
  · rfl
  · rfl
  · exact hllStarFlux_self h.ne u f

/-- Continuity of `hllStarFlux` at the left sonic boundary $s_L = 0$ (for $s_R \ne 0$). -/
theorem hllStarFlux_zero_left {sR : ℝ} (hsR : sR ≠ 0) (uL uR fL fR : E) :
    hllStarFlux 0 sR uL uR fL fR = fL := by
  rw [hllStarFlux_def, sub_zero, zero_smul, sub_zero, zero_mul, zero_smul, add_zero, smul_smul,
    inv_mul_cancel₀ hsR, one_smul]

/-- Continuity of `hllStarFlux` at the right sonic boundary $s_R = 0$ (for $s_L \ne 0$). -/
theorem hllStarFlux_zero_right {sL : ℝ} (hsL : sL ≠ 0) (uL uR fL fR : E) :
    hllStarFlux sL 0 uL uR fL fR = fR := by
  rw [hllStarFlux_def, zero_sub, zero_smul, zero_sub, mul_zero, zero_smul, add_zero,
    inv_neg, neg_smul, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hsL, one_smul]

/-- Reflection anti-symmetry of `hllStarFlux` under interface orientation reversal
$(s_L, s_R, u_L, u_R, f_L, f_R) \mapsto (-s_R, -s_L, u_R, u_L, -f_R, -f_L)$. -/
theorem hllStarFlux_reverse (sL sR : ℝ) (uL uR fL fR : E) :
    hllStarFlux (-sR) (-sL) uR uL (-fR) (-fL) = -hllStarFlux sL sR uL uR fL fR := by
  rw [hllStarFlux_def, hllStarFlux_def, show -sL - -sR = sR - sL by ring, ← smul_neg]
  congr 1
  module

/-- Reflection anti-symmetry of the full `hllFlux` for all ordered wave speeds $s_L < s_R$,
including the sonic boundary cases $s_L = 0$ and $s_R = 0$: essential for discrete conservation on
unstructured meshes where each face is visited with opposite orientations. -/
theorem hllFlux_reverse {sL sR : ℝ} (h : sL < sR) (uL uR fL fR : E) :
    hllFlux (-sR) (-sL) uR uL (-fR) (-fL) = -hllFlux sL sR uL uR fL fR := by
  rcases lt_trichotomy sL 0 with hsL | rfl | hsL
  · rcases lt_trichotomy sR 0 with hsR | rfl | hsR
    · rw [hllFlux_of_nonneg_left (by linarith), hllFlux_of_nonpos_right hsL hsR.le]
    · rw [hllFlux_of_nonneg_left (by norm_num), hllFlux_of_nonpos_right hsL le_rfl]
    · rw [hllFlux_of_neg_of_pos (by linarith) (by linarith),
        hllFlux_of_neg_of_pos hsL hsR, hllStarFlux_reverse]
  · rw [hllFlux_of_nonpos_right (by linarith) (by norm_num),
      hllFlux_of_nonneg_left le_rfl]
  · rw [hllFlux_of_nonpos_right (by linarith) (by linarith),
      hllFlux_of_nonneg_left hsL.le]

/-- Symmetric wave speeds $(s_L, s_R) = (-\alpha, \alpha)$ with $\alpha \ne 0$ reduce `hllStarFlux`
to the Lax–Friedrichs / Rusanov flux formula
$\frac{1}{2}(f_L + f_R) - \frac{\alpha}{2}(u_R - u_L)$. -/
theorem hllStarFlux_symm {α : ℝ} (hα : α ≠ 0) (uL uR fL fR : E) :
    hllStarFlux (-α) α uL uR fL fR =
      (1 / 2 : ℝ) • (fL + fR) - (α / 2) • (uR - uL) := by
  have hne : α - (-α) ≠ 0 := by
    rw [sub_neg_eq_add, ← two_mul]
    exact mul_ne_zero two_ne_zero hα
  apply smul_right_injective E hne
  dsimp only
  rw [smul_hllStarFlux (sub_ne_zero.mp hne).symm]
  module

/-- For any $\alpha > 0$, the symmetric HLL flux `hllFlux (-α) α` coincides identically with the
global Lax–Friedrichs numerical flux `laxFriedrichsFlux`. -/
theorem hllFlux_symm_eq_laxFriedrichsFlux (f : E → E) {α : ℝ} (hα : 0 < α) (uL uR : E) :
    hllFlux (-α) α uL uR (f uL) (f uR) = laxFriedrichsFlux f α uL uR := by
  rw [hllFlux_of_neg_of_pos (neg_lt_zero.mpr hα) hα, hllStarFlux_symm hα.ne',
    laxFriedrichsFlux_def]
  module

/-- On `ℝ`, for any $\alpha > 0$, `hllFlux (-α) α` coincides identically with `rusanovFlux`. -/
theorem hllFlux_symm_eq_rusanovFlux (f : ℝ → ℝ) {α : ℝ} (hα : 0 < α) (uL uR : ℝ) :
    hllFlux (-α) α uL uR (f uL) (f uR) = rusanovFlux f α uL uR := by
  rw [hllFlux_of_neg_of_pos (neg_lt_zero.mpr hα) hα, hllStarFlux_symm hα.ne', rusanovFlux_def]
  simp only [smul_eq_mul]

/-- On `ℝ`, `laxFriedrichsFlux` and `rusanovFlux` coincide for all parameters $\alpha, u_L, u_R$. -/
theorem laxFriedrichsFlux_eq_rusanovFlux (f : ℝ → ℝ) (α uL uR : ℝ) :
    laxFriedrichsFlux f α uL uR = rusanovFlux f α uL uR := by
  rw [laxFriedrichsFlux_def, rusanovFlux_def]
  simp only [smul_eq_mul]
  ring

/-- Bouchut–Toro convex-combination decomposition of the HLL intermediate state in the subsonic
regime $s_L < 0 < s_R$:
$u^{\mathrm{HLL}} = \frac{s_R}{s_R - s_L}(u_R - s_R^{-1} f_R)
  + \frac{-s_L}{s_R - s_L}(u_L - s_L^{-1} f_L)$,
with strictly positive weights summing to $1$. -/
theorem hllState_eq_convex_comb {sL sR : ℝ} (hsL : sL < 0) (hsR : 0 < sR) (uL uR fL fR : E) :
    hllState sL sR uL uR fL fR =
      (sR / (sR - sL)) • (uR - sR⁻¹ • fR) + ((-sL) / (sR - sL)) • (uL - sL⁻¹ • fL) := by
  have hne : sR - sL ≠ 0 := by linarith
  apply smul_right_injective E hne
  dsimp only
  rw [smul_hllState (by linarith), smul_add, smul_smul, smul_smul,
    mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hne, smul_sub, smul_sub,
    smul_smul, mul_inv_cancel₀ hsR.ne', one_smul,
    smul_smul, neg_mul, mul_inv_cancel₀ hsL.ne]
  module

/-- Invariant-domain / discrete maximum principle for the scalar HLL intermediate state:
if the physical flux difference satisfies the secant wave-speed bound
$f(u_R) - f(u_L) = a (u_R - u_L)$ with $s_L \le a \le s_R$ and $s_L < s_R$, then
`hllState sL sR uL uR (f uL) (f uR)` is a convex combination of $u_L$ and $u_R$ and therefore lies
in $[\min(u_L, u_R), \max(u_L, u_R)]$. -/
theorem hllState_mem_Icc_min_max {sL sR a uL uR fL fR : ℝ} (hs : sL < sR)
    (hf : fR - fL = a * (uR - uL)) (haL : sL ≤ a) (haR : a ≤ sR) :
    hllState sL sR uL uR fL fR ∈ Set.Icc (min uL uR) (max uL uR) := by
  have hpos : 0 < sR - sL := sub_pos.mpr hs
  have hcomb : hllState sL sR uL uR fL fR =
      ((sR - a) / (sR - sL)) * uR + ((a - sL) / (sR - sL)) * uL := by
    rw [hllState_def, smul_eq_mul, smul_eq_mul, smul_eq_mul, hf]
    field_simp [hpos.ne']
    ring
  have hwR : 0 ≤ (sR - a) / (sR - sL) := div_nonneg (sub_nonneg.mpr haR) hpos.le
  have hwL : 0 ≤ (a - sL) / (sR - sL) := div_nonneg (sub_nonneg.mpr haL) hpos.le
  have hw_sum : (sR - a) / (sR - sL) + (a - sL) / (sR - sL) = 1 := by
    field_simp [hpos.ne']; ring
  rw [Set.mem_Icc, hcomb]
  constructor
  · calc min uL uR = ((sR - a) / (sR - sL) + (a - sL) / (sR - sL)) * min uL uR := by
          rw [hw_sum, one_mul]
      _ = ((sR - a) / (sR - sL)) * min uL uR + ((a - sL) / (sR - sL)) * min uL uR := by ring
      _ ≤ ((sR - a) / (sR - sL)) * uR + ((a - sL) / (sR - sL)) * uL :=
          add_le_add (mul_le_mul_of_nonneg_left (min_le_right uL uR) hwR)
            (mul_le_mul_of_nonneg_left (min_le_left uL uR) hwL)
  · calc ((sR - a) / (sR - sL)) * uR + ((a - sL) / (sR - sL)) * uL
      _ ≤ ((sR - a) / (sR - sL)) * max uL uR + ((a - sL) / (sR - sL)) * max uL uR :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_right uL uR) hwR)
            (mul_le_mul_of_nonneg_left (le_max_left uL uR) hwL)
      _ = ((sR - a) / (sR - sL) + (a - sL) / (sR - sL)) * max uL uR := by ring
      _ = max uL uR := by rw [hw_sum, one_mul]

end HLL

/-! ### 2. Harten–Lax–van Leer–Contact (HLLC) Three-Wave Approximate Riemann Solver -/

section HLLC

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Rankine–Hugoniot star-region numerical flux across an outer wave of speed $s_K$:
$F_{*K} = f_K + s_K (u_{*K} - u_K)$. -/
def hllcStarFlux (sK : ℝ) (uK fK uStarK : E) : E :=
  fK + sK • (uStarK - uK)

/-- Definitional unfolding of `hllcStarFlux`. -/
theorem hllcStarFlux_def (sK : ℝ) (uK fK uStarK : E) :
    hllcStarFlux sK uK fK uStarK = fK + sK • (uStarK - uK) := rfl

/-- Three-wave HLLC numerical flux for ordered wave speeds $s_L, s_*, s_R$, outer states
$(u_L, u_R)$, physical fluxes $(f_L, f_R)$, and star-region states $(u_{*L}, u_{*R})$. -/
noncomputable def hllcFlux (sL sStar sR : ℝ) (uL uR fL fR uStarL uStarR : E) : E :=
  if 0 ≤ sL then fL
  else if 0 ≤ sStar then hllcStarFlux sL uL fL uStarL
  else if sR ≤ 0 then fR
  else hllcStarFlux sR uR fR uStarR

/-- Definitional unfolding of `hllcFlux`. -/
theorem hllcFlux_def (sL sStar sR : ℝ) (uL uR fL fR uStarL uStarR : E) :
    hllcFlux sL sStar sR uL uR fL fR uStarL uStarR =
      if 0 ≤ sL then fL
      else if 0 ≤ sStar then hllcStarFlux sL uL fL uStarL
      else if sR ≤ 0 then fR
      else hllcStarFlux sR uR fR uStarR := rfl

/-- Rankine–Hugoniot jump relation for `hllcStarFlux`:
$F_{*K} - f_K = s_K (u_{*K} - u_K)$. -/
theorem hllcStarFlux_rankineHugoniot (sK : ℝ) (uK fK uStarK : E) :
    hllcStarFlux sK uK fK uStarK - fK = sK • (uStarK - uK) := by
  rw [hllcStarFlux_def, add_sub_cancel_left]

/-- Consistency of `hllcStarFlux` when the star state matches the outer state. -/
@[simp, grind =]
theorem hllcStarFlux_self (sK : ℝ) (u f : E) :
    hllcStarFlux sK u f u = f := by
  simp [hllcStarFlux]

/-- Continuity of `hllcStarFlux` when the outer wave speed vanishes ($s_K = 0$). -/
@[simp, grind =]
theorem hllcStarFlux_zero_speed (uK fK uStarK : E) :
    hllcStarFlux 0 uK fK uStarK = fK := by
  simp [hllcStarFlux]

/-- Reflection anti-symmetry of `hllcStarFlux` under $(s_K, u_K, f_K, u_{*K}) \mapsto
(-s_K, u_K, -f_K, u_{*K})$. -/
theorem hllcStarFlux_reverse (sK : ℝ) (uK fK uStarK : E) :
    hllcStarFlux (-sK) uK (-fK) uStarK = -hllcStarFlux sK uK fK uStarK := by
  rw [hllcStarFlux_def, hllcStarFlux_def, neg_smul, neg_add]

/-- Diagonal consistency of `hllcFlux`: when $u_L = u_R = u_{*L} = u_{*R} = u$ and
$f_L = f_R = f$, `hllcFlux` returns $f$ for all wave speeds $(s_L, s_*, s_R)$. -/
@[simp, grind =]
theorem hllcFlux_self (sL sStar sR : ℝ) (u f : E) :
    hllcFlux sL sStar sR u u f f u u = f := by
  rw [hllcFlux_def]
  split_ifs <;> simp

/-- Integral consistency of the HLLC solver: whenever the weighted star-state average matches
the HLL integral average
$(s_* - s_L) u_{*L} + (s_R - s_*) u_{*R} = (s_R - s_L) u^{\mathrm{HLL}}$
with $s_L \ne s_R$ and the contact jump vanishes ($u_{*L} = u_{*R}$), the common star state
equals `hllState sL sR uL uR fL fR`, and both HLLC star fluxes equal
`hllStarFlux sL sR uL uR fL fR`. -/
theorem hllcStarFlux_eq_hllStarFlux_of_integral_consistency {sL sStar sR : ℝ} (h : sL ≠ sR)
    {uL uR fL fR uStarL uStarR : E}
    (hint : (sStar - sL) • uStarL + (sR - sStar) • uStarR =
      (sR - sL) • hllState sL sR uL uR fL fR)
    (hjump : uStarL = uStarR) :
    uStarL = hllState sL sR uL uR fL fR ∧
      hllcStarFlux sL uL fL uStarL = hllStarFlux sL sR uL uR fL fR ∧
      hllcStarFlux sR uR fR uStarR = hllStarFlux sL sR uL uR fL fR := by
  subst hjump
  have hsmul : (sR - sL) • uStarL = (sR - sL) • hllState sL sR uL uR fL fR := by
    rw [← hint]; module
  have hu : uStarL = hllState sL sR uL uR fL fR :=
    smul_right_injective E (sub_ne_zero.mpr h.symm) hsmul
  have hFL : hllcStarFlux sL uL fL uStarL = hllStarFlux sL sR uL uR fL fR := by
    rw [hllcStarFlux_def, hu, ← hllStarFlux_sub_left h uL uR fL fR, add_sub_cancel]
  have hFR : hllcStarFlux sR uR fR uStarL = hllStarFlux sL sR uL uR fL fR := by
    rw [hllcStarFlux_def, hu, ← hllStarFlux_sub_right h uL uR fL fR, add_sub_cancel]
  exact ⟨hu, hFL, hFR⟩

/-- Equivalence of HLLC integral consistency with the contact Rankine–Hugoniot condition:
the weighted star-state average satisfies
$(s_* - s_L) u_{*L} + (s_R - s_*) u_{*R} = (s_R - s_L) u^{\mathrm{HLL}}$
if and only if the HLLC star fluxes satisfy the contact Rankine–Hugoniot jump relation
$F_{*R} - F_{*L} = s_* (u_{*R} - u_{*L})$ (for $s_L \ne s_R$). -/
theorem hllc_integral_consistency_iff_contact_rankineHugoniot {sL sStar sR : ℝ} (h : sL ≠ sR)
    (uL uR fL fR uStarL uStarR : E) :
    (sStar - sL) • uStarL + (sR - sStar) • uStarR = (sR - sL) • hllState sL sR uL uR fL fR ↔
      hllcStarFlux sR uR fR uStarR - hllcStarFlux sL uL fL uStarL =
        sStar • (uStarR - uStarL) := by
  rw [smul_hllState h, hllcStarFlux_def, hllcStarFlux_def]
  constructor
  · intro hint
    have hsub : (sStar - sL) • uStarL + (sR - sStar) • uStarR -
        (sR • uR - sL • uL - (fR - fL)) = 0 := sub_eq_zero.mpr hint
    rw [← sub_eq_zero, ← hsub]
    module
  · intro hcontact
    have hsub : fR + sR • (uStarR - uR) - (fL + sL • (uStarL - uL)) -
        sStar • (uStarR - uStarL) = 0 := sub_eq_zero.mpr hcontact
    rw [← sub_eq_zero, ← hsub]
    module

/-- Collapse of the full `hllcFlux` to `hllFlux` when $s_L < s_* < s_R$, the contact jump vanishes
($u_{*L} = u_{*R}$), and the HLLC star states satisfy integral consistency. -/
theorem hllcFlux_eq_hllFlux_of_integral_consistency {sL sStar sR : ℝ}
    (hL : sL < sStar) (hR : sStar < sR) {uL uR fL fR uStarL uStarR : E}
    (hint : (sStar - sL) • uStarL + (sR - sStar) • uStarR =
      (sR - sL) • hllState sL sR uL uR fL fR)
    (hjump : uStarL = uStarR) :
    hllcFlux sL sStar sR uL uR fL fR uStarL uStarR = hllFlux sL sR uL uR fL fR := by
  obtain ⟨_, hFL, hFR⟩ :=
    hllcStarFlux_eq_hllStarFlux_of_integral_consistency (hL.trans hR).ne hint hjump
  rw [hllcFlux_def, hllFlux_def]
  by_cases hsL : 0 ≤ sL
  · simp [hsL]
  · by_cases hsR : sR ≤ 0
    · have hsStar : ¬ 0 ≤ sStar := not_le.mpr (hR.trans_le hsR)
      simp [hsL, hsStar, hsR]
    · by_cases hsStar : 0 ≤ sStar
      · simp [hsL, hsStar, hsR, hFL]
      · simp [hsL, hsStar, hsR, hFR]

/-- Reflection anti-symmetry of the full three-wave `hllcFlux` under interface orientation reversal
for ordered wave speeds $s_L < s_* < s_R$, assuming the contact Rankine–Hugoniot relation
$F_{*R} - F_{*L} = s_* (u_{*R} - u_{*L})$ (which ensures flux continuity across $s_* = 0$). -/
theorem hllcFlux_reverse {sL sStar sR : ℝ} (hL : sL < sStar) (hR : sStar < sR)
    {uL uR fL fR uStarL uStarR : E}
    (hcontact : hllcStarFlux sR uR fR uStarR - hllcStarFlux sL uL fL uStarL =
      sStar • (uStarR - uStarL)) :
    hllcFlux (-sR) (-sStar) (-sL) uR uL (-fR) (-fL) uStarR uStarL =
      -hllcFlux sL sStar sR uL uR fL fR uStarL uStarR := by
  rw [hllcFlux_def, hllcFlux_def]
  rcases lt_trichotomy sL 0 with hsL | rfl | hsL
  · rcases lt_trichotomy sStar 0 with hsStar | rfl | hsStar
    · rcases lt_trichotomy sR 0 with hsR | rfl | hsR
      · simp [show 0 ≤ -sR by linarith, not_le.mpr hsL, not_le.mpr hsStar, hsR.le]
      · simp [not_le.mpr hsL, not_le.mpr hsStar]
      · simp [not_le.mpr (show -sR < 0 by linarith), show 0 ≤ -sStar by linarith,
          not_le.mpr hsL, not_le.mpr hsStar, not_le.mpr hsR, hllcStarFlux_reverse]
    · have hEq : hllcStarFlux sR uR fR uStarR = hllcStarFlux sL uL fL uStarL := by
        rw [zero_smul, sub_eq_zero] at hcontact
        exact hcontact
      simp [not_le.mpr (show -sR < 0 by linarith), not_le.mpr hsL,
        hllcStarFlux_reverse, hEq]
    · simp [not_le.mpr (show -sR < 0 by linarith), not_le.mpr (show -sStar < 0 by linarith),
        not_le.mpr (show 0 < -sL by linarith), not_le.mpr hsL, hsStar.le, hllcStarFlux_reverse]
  · simp [not_le.mpr (show -sR < 0 by linarith), not_le.mpr (show -sStar < 0 by linarith)]
  · simp [not_le.mpr (show -sR < 0 by linarith), not_le.mpr (show -sStar < 0 by linarith),
      show -sL ≤ 0 by linarith, hsL.le]

end HLLC

/-! ### 3. Godunov's Order-Barrier Theorem for Linear Finite-Stencil Schemes on `ℤ → ℝ` -/

section GodunovOrderBarrier

/-- Single step of a linear finite-stencil finite-difference / finite-volume scheme on `ℤ → ℝ`:
$(L u)_j = \sum_{k \in c} w_k\,u_{j + k}$. -/
def linearStencilStep (c : Finset ℤ) (w : ℤ → ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  ∑ k ∈ c, w k * u (j + k)

/-- Definitional unfolding of `linearStencilStep`. -/
theorem linearStencilStep_def (c : Finset ℤ) (w : ℤ → ℝ) (u : ℤ → ℝ) (j : ℤ) :
    linearStencilStep c w u j = ∑ k ∈ c, w k * u (j + k) := rfl

/-- A linear stencil `(c, w)` is monotone if `linearStencilStep c w` preserves pointwise order on
`ℤ → ℝ`. -/
def IsMonotoneLinearStencil (c : Finset ℤ) (w : ℤ → ℝ) : Prop :=
  ∀ u v : ℤ → ℝ, (∀ j : ℤ, u j ≤ v j) → ∀ j : ℤ,
    linearStencilStep c w u j ≤ linearStencilStep c w v j

/-- Definitional unfolding of `IsMonotoneLinearStencil`. -/
theorem isMonotoneLinearStencil_def (c : Finset ℤ) (w : ℤ → ℝ) :
    IsMonotoneLinearStencil c w =
      (∀ u v : ℤ → ℝ, (∀ j : ℤ, u j ≤ v j) → ∀ j : ℤ,
        linearStencilStep c w u j ≤ linearStencilStep c w v j) := rfl

/-- Characterization of `IsMonotoneLinearStencil`. -/
@[simp, grind =]
theorem isMonotoneLinearStencil_iff (c : Finset ℤ) (w : ℤ → ℝ) :
    IsMonotoneLinearStencil c w ↔
      ∀ u v : ℤ → ℝ, (∀ j : ℤ, u j ≤ v j) → ∀ j : ℤ,
        linearStencilStep c w u j ≤ linearStencilStep c w v j := Iff.rfl

/-- Characterization of monotonicity for linear finite-stencil schemes: `(c, w)` is monotone if
and only if every stencil weight `w k` for `k ∈ c` is nonnegative. -/
theorem isMonotoneLinearStencil_iff_nonneg (c : Finset ℤ) (w : ℤ → ℝ) :
    IsMonotoneLinearStencil c w ↔ ∀ k ∈ c, 0 ≤ w k := by
  constructor
  · intro hmono k hk
    let δ : ℤ → ℝ := fun j ↦ if j = k then 1 else 0
    have h0le : ∀ j : ℤ, (0 : ℝ) ≤ δ j := fun j ↦ by
      dsimp only [δ]; split_ifs <;> norm_num
    have hstep := hmono (fun _ ↦ 0) δ h0le 0
    rw [linearStencilStep_def, linearStencilStep_def] at hstep
    simp only [mul_zero, Finset.sum_const_zero, zero_add] at hstep
    have hsum : ∑ m ∈ c, w m * δ m = w k := by
      rw [Finset.sum_eq_single k]
      · simp [δ]
      · intro m _ hmk; simp [δ, hmk]
      · intro hnot; exact absurd hk hnot
    linarith [hsum ▸ hstep]
  · intro hw u v huv j
    rw [linearStencilStep_def, linearStencilStep_def]
    exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (huv (j + k)) (hw k hk)

/-- A linear stencil `(c, w)` is second-order accurate for linear advection at Courant number `ν`
if its zeroth, first, and second discrete moments satisfy
$\sum_{k \in c} w_k = 1$, $\sum_{k \in c} k\,w_k = -\nu$, and $\sum_{k \in c} k^2 w_k = \nu^2$
(equivalently, exactness on quadratic polynomials under the advection shift $x \mapsto x - \nu$). -/
def IsSecondOrderAdvectionStencil (ν : ℝ) (c : Finset ℤ) (w : ℤ → ℝ) : Prop :=
  (∑ k ∈ c, w k) = 1 ∧ (∑ k ∈ c, (k : ℝ) * w k) = -ν ∧
    (∑ k ∈ c, ((k : ℝ) ^ 2) * w k) = ν ^ 2

/-- Definitional unfolding of `IsSecondOrderAdvectionStencil`. -/
theorem isSecondOrderAdvectionStencil_def (ν : ℝ) (c : Finset ℤ) (w : ℤ → ℝ) :
    IsSecondOrderAdvectionStencil ν c w =
      ((∑ k ∈ c, w k) = 1 ∧ (∑ k ∈ c, (k : ℝ) * w k) = -ν ∧
        (∑ k ∈ c, ((k : ℝ) ^ 2) * w k) = ν ^ 2) := rfl

/-- Characterization of `IsSecondOrderAdvectionStencil`. -/
@[simp, grind =]
theorem isSecondOrderAdvectionStencil_iff (ν : ℝ) (c : Finset ℤ) (w : ℤ → ℝ) :
    IsSecondOrderAdvectionStencil ν c w ↔
      (∑ k ∈ c, w k) = 1 ∧ (∑ k ∈ c, (k : ℝ) * w k) = -ν ∧
        (∑ k ∈ c, ((k : ℝ) ^ 2) * w k) = ν ^ 2 := Iff.rfl

/-- Positive witness for `IsMonotoneLinearStencil`: the first-order upwind scheme
`u_j^{n+1} = (1 - ν) u_j + ν u_{j - 1}` on `{-1, 0}` is monotone for `ν ∈ [0, 1]`. -/
theorem isMonotoneLinearStencil_upwind {ν : ℝ} (h0 : 0 ≤ ν) (h1 : ν ≤ 1) :
    IsMonotoneLinearStencil ({(-1 : ℤ), 0} : Finset ℤ)
      (fun k ↦ if k = -1 then ν else if k = 0 then 1 - ν else 0) := by
  rw [isMonotoneLinearStencil_iff_nonneg]
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl
  · simp [h0]
  · simp; linarith

/-- Positive witness for `IsSecondOrderAdvectionStencil`: the three-point Lax–Wendroff scheme on
`{-1, 0, 1}` is second-order accurate for every Courant number `ν : ℝ`. -/
theorem isSecondOrderAdvectionStencil_laxWendroff (ν : ℝ) :
    IsSecondOrderAdvectionStencil ν ({(-1 : ℤ), 0, 1} : Finset ℤ)
      (fun k ↦ if k = -1 then (ν + ν ^ 2) / 2
        else if k = 0 then 1 - ν ^ 2
        else if k = 1 then (ν ^ 2 - ν) / 2
        else 0) := by
  rw [isSecondOrderAdvectionStencil_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
      Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)),
      Finset.sum_singleton]
    norm_num
    ring
  · simp only [Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
      Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)),
      Finset.sum_singleton]
    norm_num
    ring
  · simp only [Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
      Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)),
      Finset.sum_singleton]
    norm_num
    ring

/-- Negative separation witness for `IsMonotoneLinearStencil`: the Lax–Wendroff scheme at
$\nu = 1/2$ has negative weight $w_1 = -1/8$ and is therefore not monotone. -/
theorem not_isMonotoneLinearStencil_laxWendroff_half :
    ¬ IsMonotoneLinearStencil ({(-1 : ℤ), 0, 1} : Finset ℤ)
      (fun k ↦ if k = -1 then ((1 / 2 : ℝ) + (1 / 2 : ℝ) ^ 2) / 2
        else if k = 0 then 1 - (1 / 2 : ℝ) ^ 2
        else if k = 1 then ((1 / 2 : ℝ) ^ 2 - (1 / 2 : ℝ)) / 2
        else 0) := by
  rw [isMonotoneLinearStencil_iff_nonneg]
  push Not
  refine ⟨1, by decide, ?_⟩
  norm_num

/-- Negative separation witness for `IsSecondOrderAdvectionStencil`: the first-order upwind scheme
at $\nu = 1/2$ has second moment $1/2 \ne 1/4$ and is not second-order accurate. -/
theorem not_isSecondOrderAdvectionStencil_upwind_half :
    ¬ IsSecondOrderAdvectionStencil (1 / 2 : ℝ) ({(-1 : ℤ), 0} : Finset ℤ)
      (fun k ↦ if k = -1 then (1 / 2 : ℝ) else if k = 0 then 1 - (1 / 2 : ℝ) else 0) := by
  rw [isSecondOrderAdvectionStencil_iff]
  rintro ⟨_, _, h2⟩
  simp only [Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0} : Finset ℤ)),
    Finset.sum_singleton] at h2
  norm_num at h2

/-- **Godunov's Order-Barrier Theorem (1959)**: every monotone, second-order accurate linear
finite-stencil scheme for linear advection at Courant number $\nu$ forces $\nu$ to be an integer
(i.e. a pure grid shift). -/
theorem godunov_order_barrier {ν : ℝ} {c : Finset ℤ} {w : ℤ → ℝ}
    (hmono : IsMonotoneLinearStencil c w) (hord : IsSecondOrderAdvectionStencil ν c w) :
    ∃ m : ℤ, ν = m := by
  have hw : ∀ k ∈ c, 0 ≤ w k := (isMonotoneLinearStencil_iff_nonneg c w).mp hmono
  rcases hord with ⟨h0, h1, h2⟩
  have hvar : ∑ k ∈ c, w k * ((k : ℝ) + ν) ^ 2 = 0 := by
    have hexpand : ∀ k ∈ c, w k * ((k : ℝ) + ν) ^ 2 =
        ((k : ℝ) ^ 2) * w k + (2 * ν) * ((k : ℝ) * w k) + (ν ^ 2) * w k := fun k _ ↦ by ring
    rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, h2, h1, h0]
    ring
  have hterm_zero : ∀ k ∈ c, w k * ((k : ℝ) + ν) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦ mul_nonneg (hw k hk) (sq_nonneg _)).mp hvar
  have hex_pos : ∃ k ∈ c, 0 < w k := by
    by_contra hnone
    push Not at hnone
    have hzero : ∑ k ∈ c, w k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ le_antisymm (hnone k hk) (hw k hk)
    linarith
  obtain ⟨k, hkc, hwk⟩ := hex_pos
  have hsq : ((k : ℝ) + ν) ^ 2 = 0 :=
    (mul_eq_zero.mp (hterm_zero k hkc)).resolve_left hwk.ne'
  have hsum_eq : (k : ℝ) + ν = 0 := sq_eq_zero_iff.mp hsq
  refine ⟨-k, ?_⟩
  push_cast
  linarith

/-- Immediate CFL-range form of Godunov's order barrier: for any strictly fractional Courant
number $\nu \in (0, 1)$, no linear finite-stencil scheme can be both monotone and second-order
accurate. -/
theorem not_monotone_and_secondOrder_of_mem_Ioo {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1)
    (c : Finset ℤ) (w : ℤ → ℝ) :
    ¬ (IsMonotoneLinearStencil c w ∧ IsSecondOrderAdvectionStencil ν c w) := by
  rintro ⟨hmono, hord⟩
  obtain ⟨m, rfl⟩ := godunov_order_barrier hmono hord
  have hm0 : (0 : ℤ) < m := by exact_mod_cast h0
  have hm1 : m < (1 : ℤ) := by exact_mod_cast h1
  omega

private lemma linearStencilStep_unitStep_forward_diff (c : Finset ℤ) (w : ℤ → ℝ) (j : ℤ) :
    linearStencilStep c w (fun i : ℤ ↦ if 0 ≤ i then (1 : ℝ) else 0) (j + 1) -
      linearStencilStep c w (fun i : ℤ ↦ if 0 ≤ i then (1 : ℝ) else 0) j =
      if (-1 - j) ∈ c then w (-1 - j) else 0 := by
  rw [linearStencilStep_def, linearStencilStep_def, ← Finset.sum_sub_distrib]
  have hterm : ∀ k : ℤ,
      w k * (if 0 ≤ j + 1 + k then (1 : ℝ) else 0) - w k * (if 0 ≤ j + k then (1 : ℝ) else 0) =
        if k = -1 - j then w k else 0 := fun k ↦ by
    by_cases hk : k = -1 - j
    · subst hk
      have h1 : 0 ≤ j + 1 + (-1 - j) := by omega
      simp [h1]
    · by_cases hjk : 0 ≤ j + k
      · have h1 : 0 ≤ j + 1 + k := by omega
        simp [hk, hjk, h1]
      · have h1 : ¬ 0 ≤ j + 1 + k := by omega
        simp [hk, hjk, h1]
  simp_rw [hterm]
  by_cases hm : (-1 - j) ∈ c
  · simp only [hm, ↓reduceIte]
    rw [Finset.sum_eq_single (-1 - j)]
    · simp
    · intro k _ hkne; simp [hkne]
    · intro hnot; exact absurd hm hnot
  · simp only [hm, ↓reduceIte]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkne : k ≠ -1 - j := fun h ↦ hm (h ▸ hk)
    simp [hkne]

/-- Applying any linear finite-stencil scheme to the discrete Heaviside step function yields a
profile of bounded discrete total variation. -/
theorem hasBoundedDiscreteTV_linearStencilStep_unitStep (c : Finset ℤ) (w : ℤ → ℝ) :
    HasBoundedDiscreteTV
      (linearStencilStep c w (fun i : ℤ ↦ if 0 ≤ i then (1 : ℝ) else 0)) := by
  rw [hasBoundedDiscreteTV_iff]
  refine summable_of_ne_finset_zero (s := c.image (fun k : ℤ ↦ -1 - k)) fun j hj ↦ ?_
  rw [linearStencilStep_unitStep_forward_diff]
  have hnot : (-1 - j) ∉ c := by
    intro hmem
    apply hj
    rw [Finset.mem_image]
    exact ⟨-1 - j, hmem, by omega⟩
  simp [hnot]

/-- Exact discrete total variation of a linear finite-stencil step applied to the discrete
Heaviside step function: $\mathrm{TV}(L\,\mathbf{1}_{\ge 0}) = \sum_{k \in c} |w_k|$. -/
theorem discreteTotalVariation_linearStencilStep_unitStep (c : Finset ℤ) (w : ℤ → ℝ) :
    discreteTotalVariation (linearStencilStep c w (fun i : ℤ ↦ if 0 ≤ i then (1 : ℝ) else 0)) =
      ∑ k ∈ c, |w k| := by
  rw [discreteTotalVariation_def]
  simp_rw [linearStencilStep_unitStep_forward_diff]
  let e : ℤ ≃ ℤ :=
    { toFun := fun k ↦ -1 - k
      invFun := fun j ↦ -1 - j
      left_inv := fun k ↦ by dsimp only; omega
      right_inv := fun j ↦ by dsimp only; omega }
  rw [← e.tsum_eq]
  have he : ∀ k : ℤ, -1 - e k = k := fun k ↦ e.left_inv k
  simp_rw [he]
  rw [tsum_eq_sum (s := c)]
  · refine Finset.sum_congr rfl fun k hk ↦ by simp [hk]
  · intro k hk; simp [hk]

/-- TVD-monotonicity equivalence for consistent (unit-sum) linear finite-stencil schemes:
if $\sum_{k \in c} w_k = 1$, then the scheme is total-variation diminishing on bounded-TV data
if and only if every weight $w_k$ ($k \in c$) is nonnegative (equivalently, the scheme is
monotone). -/
theorem isTVD_iff_nonneg_of_sum_eq_one {c : Finset ℤ} {w : ℤ → ℝ}
    (hsum : ∑ k ∈ c, w k = 1) :
    (∀ u : ℤ → ℝ, HasBoundedDiscreteTV u →
      discreteTotalVariation (linearStencilStep c w u) ≤ discreteTotalVariation u) ↔
      ∀ k ∈ c, 0 ≤ w k := by
  constructor
  · intro htvd
    have hstep := htvd _ hasBoundedDiscreteTV_unitStep
    rw [discreteTotalVariation_linearStencilStep_unitStep, discreteTotalVariation_unitStep] at hstep
    have habs_le : ∑ k ∈ c, |w k| ≤ ∑ k ∈ c, w k := hstep.trans_eq hsum.symm
    have hdiff_zero : ∑ k ∈ c, (|w k| - w k) = 0 := by
      have hge : 0 ≤ ∑ k ∈ c, (|w k| - w k) :=
        Finset.sum_nonneg fun k _ ↦ sub_nonneg.mpr (le_abs_self (w k))
      rw [Finset.sum_sub_distrib] at hge ⊢
      linarith
    have hterm :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sub_nonneg.mpr (le_abs_self (w k))).mp hdiff_zero
    intro k hk
    have hEq : |w k| = w k := sub_eq_zero.mp (hterm k hk)
    rw [← hEq]
    exact abs_nonneg (w k)
  · intro hw u hu
    have hterm_sum : ∀ k ∈ c, Summable (fun j : ℤ ↦ w k * |u (j + 1 + k) - u (j + k)|) := by
      intro k _
      have hshift : Summable (fun j : ℤ ↦ |u (j + 1 + k) - u (j + k)|) := by
        have hEq : (fun j : ℤ ↦ |u (j + 1 + k) - u (j + k)|) =
            fun j : ℤ ↦ |u ((j + k) + 1) - u (j + k)| := by
          funext j
          rw [show j + 1 + k = j + k + 1 by omega]
        rw [hEq]
        exact (Equiv.addRight k).summable_iff.mpr hu
      exact hshift.mul_left (w k)
    have hmaj_sum : Summable (fun j : ℤ ↦ ∑ k ∈ c, w k * |u (j + 1 + k) - u (j + k)|) :=
      summable_sum hterm_sum
    have hpt : ∀ j : ℤ,
        |linearStencilStep c w u (j + 1) - linearStencilStep c w u j| ≤
          ∑ k ∈ c, w k * |u (j + 1 + k) - u (j + k)| := fun j ↦ by
      rw [linearStencilStep_def, linearStencilStep_def, ← Finset.sum_sub_distrib]
      calc |∑ k ∈ c, (w k * u (j + 1 + k) - w k * u (j + k))|
        _ ≤ ∑ k ∈ c, |w k * u (j + 1 + k) - w k * u (j + k)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ c, w k * |u (j + 1 + k) - u (j + k)| := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [← mul_sub, abs_mul, abs_of_nonneg (hw k hk)]
    have hLu_sum : HasBoundedDiscreteTV (linearStencilStep c w u) :=
      hmaj_sum.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hpt
    rw [discreteTotalVariation_def, discreteTotalVariation_def]
    refine (Summable.tsum_le_tsum hpt hLu_sum hmaj_sum).trans_eq ?_
    rw [Summable.tsum_finsetSum hterm_sum]
    have hinner : ∀ k ∈ c,
        (∑' j : ℤ, w k * |u (j + 1 + k) - u (j + k)|) =
          w k * ∑' j : ℤ, |u (j + 1) - u j| := fun k _ ↦ by
      rw [tsum_mul_left]
      congr 1
      have hEq : (fun j : ℤ ↦ |u (j + 1 + k) - u (j + k)|) =
          fun j : ℤ ↦ |u ((j + k) + 1) - u (j + k)| := by
        funext j
        rw [show j + 1 + k = j + k + 1 by omega]
      rw [hEq]
      exact (Equiv.addRight k).tsum_eq (fun m : ℤ ↦ |u (m + 1) - u m|)
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, hsum, one_mul]

/-- For consistent (unit-sum) linear finite-stencil schemes, the TVD property on bounded-TV data
is equivalent to monotonicity. -/
theorem isTVD_iff_isMonotoneLinearStencil_of_sum_eq_one {c : Finset ℤ} {w : ℤ → ℝ}
    (hsum : ∑ k ∈ c, w k = 1) :
    (∀ u : ℤ → ℝ, HasBoundedDiscreteTV u →
      discreteTotalVariation (linearStencilStep c w u) ≤ discreteTotalVariation u) ↔
      IsMonotoneLinearStencil c w :=
  (isTVD_iff_nonneg_of_sum_eq_one hsum).trans (isMonotoneLinearStencil_iff_nonneg c w).symm

/-- **Godunov's TVD Order-Barrier Corollary**: every total-variation diminishing, second-order
accurate linear finite-stencil scheme for linear advection at Courant number $\nu$ forces $\nu$
to be an integer. -/
theorem godunov_tvd_order_barrier {ν : ℝ} {c : Finset ℤ} {w : ℤ → ℝ}
    (htvd : ∀ u : ℤ → ℝ, HasBoundedDiscreteTV u →
      discreteTotalVariation (linearStencilStep c w u) ≤ discreteTotalVariation u)
    (hord : IsSecondOrderAdvectionStencil ν c w) :
    ∃ m : ℤ, ν = m :=
  godunov_order_barrier ((isTVD_iff_isMonotoneLinearStencil_of_sum_eq_one hord.1).mp htvd) hord

end GodunovOrderBarrier

end NumericalAnalysis.FiniteVolume
