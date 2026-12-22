module

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta

/-!
# Third-Order WENO Reconstruction, HJ-WENO3 Derivatives, and TVDRK3 Time Stepping

Reusable finite-difference WENO3 infrastructure directly on `ℝ` and `EuclideanSpace ℝ (Fin d)`:
1. **WENO3 nonlinear weights** (Jiang–Shu / Liu–Osher–Chan): smoothness indicators `weno3Beta0`,
   `weno3Beta1`, unnormalized weights `weno3Alpha0`, `weno3Alpha1`, normalized weights
   `weno3Weight0`, `weno3Weight1`, positivity, partition of unity, `(0, 1)` bounds, shift
   invariance, and exact ideal `(1/3, 2/3)` weight recovery when `β₀ = β₁`.
2. **Conservative WENO3 reconstruction (1D and multi-D)**: `weno3ReconPos`, `weno3ReconNeg`,
   `weno3LinearPos`, `weno3LinearNeg`, constant/affine exactness, cell-average quadratic exactness,
   cubic derivative conservation, exact deviation
   `|weno3ReconPos - weno3LinearPos| = (1/2) * |ω₀ - 1/3| * |vL - 2 vC + vR|`, and the
   multi-dimensional Lax–Friedrichs conservative operator `weno3LFDivOp` (1D telescoping, multi-D
   periodic conservation, constant-state annihilation).
3. **HJ-WENO3 derivative reconstruction (1D and multi-D)** (Jiang–Peng): `hjWeno3Ratio`,
   `hjWeno3Weight`, `hjWeno3Left`, `hjWeno3Right`, exact equivalence with
   `weno3ReconPos`/`weno3ReconNeg`, 1D constant/linear/quadratic exactness, cubic exactness of
   `hjWeno3LinearDerivLeft`/`hjWeno3LinearDerivRight`, and multi-D upwind `hjWeno3AdvectionOp`
   exact on constants, affine, and general quadratics.
4. **TVDRK3 / SSP-RK3 bridge**: `tvdrk3Step` via `shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta`,
   explicit 3-stage Shu–Osher and forward-Euler forms, constant-state preservation,
   convex-functional stability via `shuOsherRK3_strong_stability`, and convex-set / `Set.Icc`
   invariance.
5. **Discontinuity witnesses**: `weno3Weight0 (1/100) 0 0 1 > 99/100` and separation from linear.

## Main declarations

* `NumericalAnalysis.weno3Beta0`, `weno3Beta1`, `weno3Alpha0`, `weno3Alpha1`, `weno3Weight0`,
  `weno3Weight1`, `weno3Weight0_add_weno3Weight1`, `weno3Weight0_mem_Ioo`, `weno3Weight1_mem_Ioo`,
  `weno3Weight0_eq_one_third_of_beta_eq`, `weno3Weight1_eq_two_thirds_of_beta_eq`.
* `NumericalAnalysis.weno3ReconPos`, `weno3ReconNeg`, `weno3LinearPos`, `weno3LinearNeg`,
  `weno3ReconPos_const`, `weno3ReconNeg_const`, `weno3ReconPos_affine`, `weno3ReconNeg_affine`,
  `weno3LinearPos_quadratic_cellAvg`, `weno3LinearPos_diff_cubic`, `weno3LinearNeg_diff_cubic`,
  `abs_weno3ReconPos_sub_weno3LinearPos`, `abs_weno3ReconNeg_sub_weno3LinearNeg`, `lfFluxPos`,
  `lfFluxNeg`, `weno3LFFlux`, `weno3LFDivOp`, `weno3LFDivOp_telescoping`,
  `weno3LFDivOp_sum_periodic_eq_zero`, `weno3LFDivOp_const`.
* `NumericalAnalysis.hjWeno3Ratio`, `hjWeno3Weight`, `hjWeno3Left`, `hjWeno3Right`,
  `hjWeno3LinearLeft`, `hjWeno3LinearRight`, `hjWeno3Weight_eq_weno3Weight0`,
  `hjWeno3Left_eq_weno3ReconPos`, `hjWeno3Right_eq_weno3ReconNeg`, `hjWeno3DerivLeft`,
  `hjWeno3DerivRight`, `hjWeno3LinearDerivLeft`, `hjWeno3LinearDerivRight`,
  `hjWeno3DerivLeft_quadratic`, `hjWeno3DerivRight_quadratic`, `hjWeno3LinearDerivLeft_cubic`,
  `hjWeno3LinearDerivRight_cubic`, `hjWeno3PartialLeft`, `hjWeno3PartialRight`,
  `hjWeno3AdvectionOp`, `hjWeno3AdvectionOp_const`, `hjWeno3AdvectionOp_affine`,
  `hjWeno3AdvectionOp_quadratic`.
* `NumericalAnalysis.tvdrk3Step`, `tvdrk3Step_eq_stages`, `tvdrk3Step_eq_forwardEuler`,
  `tvdrk3Step_const`, `tvdrk3Step_neg_weno3LFDivOp_const`,
  `tvdrk3Step_neg_hjWeno3AdvectionOp_const`, `tvdrk3Step_convex_stability`, `tvdrk3Step_mem_convex`,
  `tvdrk3Step_mem_Icc`, `weno3Weight0_step_gt`, `weno3Weight1_revStep_gt`,
  `weno3ReconPos_step_ne_linear`.

## Source correspondence

Standard Jiang–Shu (1996) / Liu–Osher–Chan (1994) third-order conservative WENO3,
Jiang–Peng (2000) third-order HJ-WENO3, and Gottlieb–Shu–Osher (2001) SSP-RK3.

## References

* Samala Rathan, G. Naga Raju, Ashlesha A. Bhise, *Simple smoothness indicator WENO-Z scheme for
  hyperbolic conservation laws*, arXiv:1909.13023 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace NumericalAnalysis

/-! ### 1. Third-Order WENO3 Smoothness Indicators and Nonlinear Weights -/
section Weno3Weights
/-- Left two-point smoothness indicator $\beta_0 = (v_C - v_L)^2$ for third-order WENO3. -/
def weno3Beta0 (vL vC : ℝ) : ℝ := (vC - vL) ^ 2

/-- Right two-point smoothness indicator $\beta_1 = (v_R - v_C)^2$ for third-order WENO3. -/
def weno3Beta1 (vC vR : ℝ) : ℝ := (vR - vC) ^ 2

/-- Unnormalized left nonlinear WENO3 weight $\alpha_0 = (1/3) / (\varepsilon + \beta_0)^2$. -/
noncomputable def weno3Alpha0 (ε vL vC : ℝ) : ℝ := (1 / 3) / (ε + weno3Beta0 vL vC) ^ 2

/-- Unnormalized right nonlinear WENO3 weight $\alpha_1 = (2/3) / (\varepsilon + \beta_1)^2$. -/
noncomputable def weno3Alpha1 (ε vC vR : ℝ) : ℝ := (2 / 3) / (ε + weno3Beta1 vC vR) ^ 2

/-- Normalized left nonlinear WENO3 weight $\omega_0 = \alpha_0 / (\alpha_0 + \alpha_1)$. -/
noncomputable def weno3Weight0 (ε vL vC vR : ℝ) : ℝ :=
  weno3Alpha0 ε vL vC / (weno3Alpha0 ε vL vC + weno3Alpha1 ε vC vR)

/-- Normalized right nonlinear WENO3 weight $\omega_1 = \alpha_1 / (\alpha_0 + \alpha_1)$. -/
noncomputable def weno3Weight1 (ε vL vC vR : ℝ) : ℝ :=
  weno3Alpha1 ε vC vR / (weno3Alpha0 ε vL vC + weno3Alpha1 ε vC vR)

lemma weno3Beta0_def (vL vC : ℝ) : weno3Beta0 vL vC = (vC - vL) ^ 2 := rfl

lemma weno3Beta1_def (vC vR : ℝ) : weno3Beta1 vC vR = (vR - vC) ^ 2 := rfl

lemma weno3Alpha0_def (ε vL vC : ℝ) :
    weno3Alpha0 ε vL vC = (1 / 3) / (ε + weno3Beta0 vL vC) ^ 2 := rfl

lemma weno3Alpha1_def (ε vC vR : ℝ) :
    weno3Alpha1 ε vC vR = (2 / 3) / (ε + weno3Beta1 vC vR) ^ 2 := rfl

lemma weno3Weight0_def (ε vL vC vR : ℝ) :
    weno3Weight0 ε vL vC vR =
      weno3Alpha0 ε vL vC / (weno3Alpha0 ε vL vC + weno3Alpha1 ε vC vR) := rfl

lemma weno3Weight1_def (ε vL vC vR : ℝ) :
    weno3Weight1 ε vL vC vR =
      weno3Alpha1 ε vC vR / (weno3Alpha0 ε vL vC + weno3Alpha1 ε vC vR) := rfl

@[simp, grind =] lemma weno3Beta0_self (c : ℝ) : weno3Beta0 c c = 0 := by simp [weno3Beta0]

@[simp, grind =] lemma weno3Beta1_self (c : ℝ) : weno3Beta1 c c = 0 := by simp [weno3Beta1]

@[simp, grind =] lemma weno3Beta0_add_const (vL vC c : ℝ) :
    weno3Beta0 (vL + c) (vC + c) = weno3Beta0 vL vC := by simp [weno3Beta0]

@[simp, grind =] lemma weno3Beta1_add_const (vC vR c : ℝ) :
    weno3Beta1 (vC + c) (vR + c) = weno3Beta1 vC vR := by simp [weno3Beta1]

@[simp, grind =] lemma weno3Alpha0_add_const (ε vL vC c : ℝ) :
    weno3Alpha0 ε (vL + c) (vC + c) = weno3Alpha0 ε vL vC := by simp [weno3Alpha0]

@[simp, grind =] lemma weno3Alpha1_add_const (ε vC vR c : ℝ) :
    weno3Alpha1 ε (vC + c) (vR + c) = weno3Alpha1 ε vC vR := by simp [weno3Alpha1]

@[simp, grind =] lemma weno3Weight0_add_const (ε vL vC vR c : ℝ) :
    weno3Weight0 ε (vL + c) (vC + c) (vR + c) = weno3Weight0 ε vL vC vR := by simp [weno3Weight0]

@[simp, grind =] lemma weno3Weight1_add_const (ε vL vC vR c : ℝ) :
    weno3Weight1 ε (vL + c) (vC + c) (vR + c) = weno3Weight1 ε vL vC vR := by simp [weno3Weight1]

/-- Smoothness indicator `weno3Beta0` is nonnegative. -/
theorem weno3Beta0_nonneg (vL vC : ℝ) : 0 ≤ weno3Beta0 vL vC := sq_nonneg _

/-- Smoothness indicator `weno3Beta1` is nonnegative. -/
theorem weno3Beta1_nonneg (vC vR : ℝ) : 0 ≤ weno3Beta1 vC vR := sq_nonneg _

/-- For `0 < ε`, `ε + weno3Beta0 vL vC` is strictly positive. -/
theorem add_weno3Beta0_pos {ε : ℝ} (hε : 0 < ε) (vL vC : ℝ) : 0 < ε + weno3Beta0 vL vC :=
  add_pos_of_pos_of_nonneg hε (weno3Beta0_nonneg vL vC)

/-- For `0 < ε`, `ε + weno3Beta1 vC vR` is strictly positive. -/
theorem add_weno3Beta1_pos {ε : ℝ} (hε : 0 < ε) (vC vR : ℝ) : 0 < ε + weno3Beta1 vC vR :=
  add_pos_of_pos_of_nonneg hε (weno3Beta1_nonneg vC vR)

/-- For `0 < ε`, `weno3Alpha0` is strictly positive. -/
theorem weno3Alpha0_pos {ε : ℝ} (hε : 0 < ε) (vL vC : ℝ) : 0 < weno3Alpha0 ε vL vC :=
  div_pos (by norm_num) (sq_pos_of_pos (add_weno3Beta0_pos hε vL vC))

/-- For `0 < ε`, `weno3Alpha1` is strictly positive. -/
theorem weno3Alpha1_pos {ε : ℝ} (hε : 0 < ε) (vC vR : ℝ) : 0 < weno3Alpha1 ε vC vR :=
  div_pos (by norm_num) (sq_pos_of_pos (add_weno3Beta1_pos hε vC vR))

/-- For `0 < ε`, `weno3Weight0` is strictly positive. -/
theorem weno3Weight0_pos {ε : ℝ} (hε : 0 < ε) (vL vC vR : ℝ) : 0 < weno3Weight0 ε vL vC vR :=
  div_pos (weno3Alpha0_pos hε vL vC) (add_pos (weno3Alpha0_pos hε vL vC) (weno3Alpha1_pos hε vC vR))

/-- For `0 < ε`, `weno3Weight1` is strictly positive. -/
theorem weno3Weight1_pos {ε : ℝ} (hε : 0 < ε) (vL vC vR : ℝ) : 0 < weno3Weight1 ε vL vC vR :=
  div_pos (weno3Alpha1_pos hε vC vR) (add_pos (weno3Alpha0_pos hε vL vC) (weno3Alpha1_pos hε vC vR))

/-- Partition of unity: for `0 < ε`, `weno3Weight0 + weno3Weight1 = 1`. -/
theorem weno3Weight0_add_weno3Weight1 {ε : ℝ} (hε : 0 < ε) (vL vC vR : ℝ) :
    weno3Weight0 ε vL vC vR + weno3Weight1 ε vL vC vR = 1 := by
  have hsum : weno3Alpha0 ε vL vC + weno3Alpha1 ε vC vR ≠ 0 :=
    (add_pos (weno3Alpha0_pos hε vL vC) (weno3Alpha1_pos hε vC vR)).ne'
  rw [weno3Weight0_def, weno3Weight1_def, ← add_div, div_self hsum]

/-- Complement formula `weno3Weight1 = 1 - weno3Weight0` for `0 < ε`. -/
theorem weno3Weight1_eq_one_sub {ε : ℝ} (hε : 0 < ε) (vL vC vR : ℝ) :
    weno3Weight1 ε vL vC vR = 1 - weno3Weight0 ε vL vC vR := by
  linarith [weno3Weight0_add_weno3Weight1 hε vL vC vR]

/-- For `0 < ε`, `weno3Weight0 ε vL vC vR < 1`. -/
theorem weno3Weight0_lt_one {ε : ℝ} (hε : 0 < ε) (vL vC vR : ℝ) : weno3Weight0 ε vL vC vR < 1 := by
  linarith [weno3Weight0_add_weno3Weight1 hε vL vC vR, weno3Weight1_pos hε vL vC vR]

/-- For `0 < ε`, `weno3Weight1 ε vL vC vR < 1`. -/
theorem weno3Weight1_lt_one {ε : ℝ} (hε : 0 < ε) (vL vC vR : ℝ) : weno3Weight1 ε vL vC vR < 1 := by
  linarith [weno3Weight0_add_weno3Weight1 hε vL vC vR, weno3Weight0_pos hε vL vC vR]

/-- For `0 < ε`, `weno3Weight0 ε vL vC vR ∈ Set.Ioo 0 1`. -/
theorem weno3Weight0_mem_Ioo {ε : ℝ} (hε : 0 < ε) (vL vC vR : ℝ) :
    weno3Weight0 ε vL vC vR ∈ Set.Ioo 0 1 :=
  ⟨weno3Weight0_pos hε vL vC vR, weno3Weight0_lt_one hε vL vC vR⟩

/-- For `0 < ε`, `weno3Weight1 ε vL vC vR ∈ Set.Ioo 0 1`. -/
theorem weno3Weight1_mem_Ioo {ε : ℝ} (hε : 0 < ε) (vL vC vR : ℝ) :
    weno3Weight1 ε vL vC vR ∈ Set.Ioo 0 1 :=
  ⟨weno3Weight1_pos hε vL vC vR, weno3Weight1_lt_one hε vL vC vR⟩

/-- When `weno3Beta0 vL vC = weno3Beta1 vC vR` and `0 < ε`, `weno3Weight0` recovers `1 / 3`. -/
theorem weno3Weight0_eq_one_third_of_beta_eq {ε vL vC vR : ℝ} (hε : 0 < ε)
    (hβ : weno3Beta0 vL vC = weno3Beta1 vC vR) : weno3Weight0 ε vL vC vR = 1 / 3 := by
  have hd : ε + weno3Beta0 vL vC ≠ 0 := (add_weno3Beta0_pos hε vL vC).ne'
  rw [weno3Weight0_def, weno3Alpha0_def, weno3Alpha1_def, ← hβ]; field_simp; ring

/-- When `weno3Beta0 vL vC = weno3Beta1 vC vR` and `0 < ε`, `weno3Weight1` recovers `2 / 3`. -/
theorem weno3Weight1_eq_two_thirds_of_beta_eq {ε vL vC vR : ℝ} (hε : 0 < ε)
    (hβ : weno3Beta0 vL vC = weno3Beta1 vC vR) : weno3Weight1 ε vL vC vR = 2 / 3 := by
  rw [weno3Weight1_eq_one_sub hε, weno3Weight0_eq_one_third_of_beta_eq hε hβ]; norm_num

/-- On a constant stencil `(c, c, c)` with `0 < ε`, `weno3Weight0 = 1 / 3`. -/
@[simp, grind =] theorem weno3Weight0_const {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    weno3Weight0 ε c c c = 1 / 3 := weno3Weight0_eq_one_third_of_beta_eq hε (by simp)

/-- On a constant stencil `(c, c, c)` with `0 < ε`, `weno3Weight1 = 2 / 3`. -/
@[simp, grind =] theorem weno3Weight1_const {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    weno3Weight1 ε c c c = 2 / 3 := weno3Weight1_eq_two_thirds_of_beta_eq hε (by simp)
end Weno3Weights

/-! ### 2. Conservative WENO3 Interface Reconstruction (1D and Multi-D) -/
section ConservativeWeno3
/-- Left-biased (`+`) third-order WENO3 interface reconstruction at `i + 1/2` from `(vL, vC, vR)`.
-/
noncomputable def weno3ReconPos (ε vL vC vR : ℝ) : ℝ :=
  weno3Weight0 ε vL vC vR * (-(1 / 2) * vL + (3 / 2) * vC) +
    weno3Weight1 ε vL vC vR * ((1 / 2) * vC + (1 / 2) * vR)

/-- Right-biased (`-`) third-order WENO3 interface reconstruction by mirror symmetry. -/
noncomputable def weno3ReconNeg (ε vL vC vR : ℝ) : ℝ := weno3ReconPos ε vR vC vL

/-- Ideal third-order linear left-biased interface stencil `-(1/6) vL + (5/6) vC + (1/3) vR`. -/
noncomputable def weno3LinearPos (vL vC vR : ℝ) : ℝ := -(1 / 6) * vL + (5 / 6) * vC + (1 / 3) * vR

/-- Ideal third-order linear right-biased interface stencil `(1/3) vL + (5/6) vC - (1/6) vR`. -/
noncomputable def weno3LinearNeg (vL vC vR : ℝ) : ℝ := (1 / 3) * vL + (5 / 6) * vC - (1 / 6) * vR

lemma weno3ReconPos_def (ε vL vC vR : ℝ) :
    weno3ReconPos ε vL vC vR =
      weno3Weight0 ε vL vC vR * (-(1 / 2) * vL + (3 / 2) * vC) +
        weno3Weight1 ε vL vC vR * ((1 / 2) * vC + (1 / 2) * vR) := rfl

lemma weno3ReconNeg_def (ε vL vC vR : ℝ) :
    weno3ReconNeg ε vL vC vR = weno3ReconPos ε vR vC vL := rfl

lemma weno3LinearPos_def (vL vC vR : ℝ) :
    weno3LinearPos vL vC vR = -(1 / 6) * vL + (5 / 6) * vC + (1 / 3) * vR := rfl

lemma weno3LinearNeg_def (vL vC vR : ℝ) :
    weno3LinearNeg vL vC vR = (1 / 3) * vL + (5 / 6) * vC - (1 / 6) * vR := rfl

/-- Mirror symmetry between `weno3LinearNeg` and `weno3LinearPos`. -/
theorem weno3LinearNeg_eq_weno3LinearPos_mirror (vL vC vR : ℝ) :
    weno3LinearNeg vL vC vR = weno3LinearPos vR vC vL := by
  rw [weno3LinearNeg_def, weno3LinearPos_def]; ring

/-- Constant exactness of `weno3LinearPos`. -/
@[simp, grind =] theorem weno3LinearPos_const (c : ℝ) : weno3LinearPos c c c = c := by
  rw [weno3LinearPos_def]; ring

/-- Constant exactness of `weno3LinearNeg`. -/
@[simp, grind =] theorem weno3LinearNeg_const (c : ℝ) : weno3LinearNeg c c c = c := by
  rw [weno3LinearNeg_def]; ring

/-- Constant exactness of `weno3ReconPos` for `0 < ε`. -/
@[simp, grind =] theorem weno3ReconPos_const {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    weno3ReconPos ε c c c = c := by
  rw [weno3ReconPos_def, weno3Weight0_const hε, weno3Weight1_const hε]; ring

/-- Constant exactness of `weno3ReconNeg` for `0 < ε`. -/
@[simp, grind =] theorem weno3ReconNeg_const {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    weno3ReconNeg ε c c c = c := weno3ReconPos_const hε c

/-- Shift equivariance of `weno3ReconPos` for `0 < ε`. -/
theorem weno3ReconPos_add_const {ε : ℝ} (hε : 0 < ε) (vL vC vR c : ℝ) :
    weno3ReconPos ε (vL + c) (vC + c) (vR + c) = weno3ReconPos ε vL vC vR + c := by
  rw [weno3ReconPos_def, weno3ReconPos_def, weno3Weight0_add_const, weno3Weight1_add_const]
  linear_combination c * weno3Weight0_add_weno3Weight1 hε vL vC vR

/-- Shift equivariance of `weno3ReconNeg` for `0 < ε`. -/
theorem weno3ReconNeg_add_const {ε : ℝ} (hε : 0 < ε) (vL vC vR c : ℝ) :
    weno3ReconNeg ε (vL + c) (vC + c) (vR + c) = weno3ReconNeg ε vL vC vR + c :=
  weno3ReconPos_add_const hε vR vC vL c

/-- Affine exactness of `weno3ReconPos`: `(a - b, a, a + b)` reconstructs `a + b / 2`. -/
theorem weno3ReconPos_affine {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    weno3ReconPos ε (a - b) a (a + b) = a + b / 2 := by
  rw [weno3ReconPos_def, weno3Weight1_eq_one_sub hε]; ring

/-- Affine exactness of `weno3ReconNeg`: `(a - b, a, a + b)` reconstructs `a - b / 2`. -/
theorem weno3ReconNeg_affine {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    weno3ReconNeg ε (a - b) a (a + b) = a - b / 2 := by
  rw [weno3ReconNeg_def]
  have h := weno3ReconPos_affine hε a (-b)
  rw [show a - -b = a + b by ring, show a + -b = a - b by ring] at h
  linarith

/-- Quadratic cell-average exactness of `weno3LinearPos`: for `p(t) = c₀ + c₁ t + c₂ t²`, applying
`weno3LinearPos` to sliding cell averages `p̄(y, h) = c₀ + c₁ y + c₂ (y² + h² / 12)` at
`x - h, x, x + h` recovers `p(x + h / 2)`. -/
theorem weno3LinearPos_quadratic_cellAvg (c₀ c₁ c₂ x h : ℝ) :
    let cellAvg := fun y ↦ c₀ + c₁ * y + c₂ * (y ^ 2 + h ^ 2 / 12)
    weno3LinearPos (cellAvg (x - h)) (cellAvg x) (cellAvg (x + h)) =
      c₀ + c₁ * (x + h / 2) + c₂ * (x + h / 2) ^ 2 := by
  dsimp only; rw [weno3LinearPos_def]; ring

/-- Point-value quadratic identity: on nodal values of `p(t) = c₀ + c₁ t + c₂ t²`,
`weno3LinearPos` equals the Shu implicit flux value `p(x + h / 2) - c₂ * h² / 12`. -/
theorem weno3LinearPos_quadratic_point (c₀ c₁ c₂ x h : ℝ) :
    let p := fun y ↦ c₀ + c₁ * y + c₂ * y ^ 2
    weno3LinearPos (p (x - h)) (p x) (p (x + h)) = p (x + h / 2) - c₂ * h ^ 2 / 12 := by
  dsimp only; rw [weno3LinearPos_def]; ring

/-- Exact cubic derivative recovery of `weno3LinearPos` when differenced across `[x - h/2, x + h/2]`
(`h ≠ 0`). -/
theorem weno3LinearPos_diff_cubic (c₀ c₁ c₂ c₃ x : ℝ) {h : ℝ} (hh : h ≠ 0) :
    let f := fun y ↦ c₀ + c₁ * y + c₂ * y ^ 2 + c₃ * y ^ 3
    (weno3LinearPos (f (x - h)) (f x) (f (x + h)) -
      weno3LinearPos (f (x - 2 * h)) (f (x - h)) (f x)) / h =
      c₁ + 2 * c₂ * x + 3 * c₃ * x ^ 2 := by
  dsimp only; rw [weno3LinearPos_def, weno3LinearPos_def]; field_simp; ring

/-- Exact cubic derivative recovery of `weno3LinearNeg` when differenced across `[x - h/2, x + h/2]`
(`h ≠ 0`). -/
theorem weno3LinearNeg_diff_cubic (c₀ c₁ c₂ c₃ x : ℝ) {h : ℝ} (hh : h ≠ 0) :
    let f := fun y ↦ c₀ + c₁ * y + c₂ * y ^ 2 + c₃ * y ^ 3
    (weno3LinearNeg (f x) (f (x + h)) (f (x + 2 * h)) -
      weno3LinearNeg (f (x - h)) (f x) (f (x + h))) / h =
      c₁ + 2 * c₂ * x + 3 * c₃ * x ^ 2 := by
  dsimp only; rw [weno3LinearNeg_def, weno3LinearNeg_def]; field_simp; ring

/-- Exact signed deviation of `weno3ReconPos` from `weno3LinearPos` for `0 < ε`. -/
theorem weno3ReconPos_sub_weno3LinearPos {ε : ℝ} (hε : 0 < ε) (vL vC vR : ℝ) :
    weno3ReconPos ε vL vC vR - weno3LinearPos vL vC vR =
      -(1 / 2) * (weno3Weight0 ε vL vC vR - 1 / 3) * (vL - 2 * vC + vR) := by
  rw [weno3ReconPos_def, weno3LinearPos_def, weno3Weight1_eq_one_sub hε]; ring

/-- Quantitative algebraic error identity:
`|weno3ReconPos - weno3LinearPos| = (1/2) * |weno3Weight0 - 1/3| * |vL - 2 vC + vR|`. -/
theorem abs_weno3ReconPos_sub_weno3LinearPos {ε : ℝ} (hε : 0 < ε) (vL vC vR : ℝ) :
    |weno3ReconPos ε vL vC vR - weno3LinearPos vL vC vR| =
      (1 / 2) * |weno3Weight0 ε vL vC vR - 1 / 3| * |vL - 2 * vC + vR| := by
  rw [weno3ReconPos_sub_weno3LinearPos hε, abs_mul, abs_mul, abs_neg,
    abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)]

/-- Quantitative algebraic error identity for `weno3ReconNeg`. -/
theorem abs_weno3ReconNeg_sub_weno3LinearNeg {ε : ℝ} (hε : 0 < ε) (vL vC vR : ℝ) :
    |weno3ReconNeg ε vL vC vR - weno3LinearNeg vL vC vR| =
      (1 / 2) * |weno3Weight0 ε vR vC vL - 1 / 3| * |vL - 2 * vC + vR| := by
  rw [weno3ReconNeg_def, weno3LinearNeg_eq_weno3LinearPos_mirror,
    abs_weno3ReconPos_sub_weno3LinearPos hε]
  congr 1; rw [show vR - 2 * vC + vL = vL - 2 * vC + vR by ring]

/-- Positive Lax–Friedrichs flux splitting `f⁺ = (1 / 2) * (f + α * u)`. -/
noncomputable def lfFluxPos (α f u : ℝ) : ℝ := (1 / 2) * (f + α * u)

/-- Negative Lax–Friedrichs flux splitting `f⁻ = (1 / 2) * (f - α * u)`. -/
noncomputable def lfFluxNeg (α f u : ℝ) : ℝ := (1 / 2) * (f - α * u)

lemma lfFluxPos_def (α f u : ℝ) : lfFluxPos α f u = (1 / 2) * (f + α * u) := rfl

lemma lfFluxNeg_def (α f u : ℝ) : lfFluxNeg α f u = (1 / 2) * (f - α * u) := rfl

/-- Consistency of Lax–Friedrichs flux splitting: `f⁺ + f⁻ = f`. -/
@[simp, grind =] theorem lfFluxPos_add_lfFluxNeg (α f u : ℝ) :
    lfFluxPos α f u + lfFluxNeg α f u = f := by rw [lfFluxPos_def, lfFluxNeg_def]; ring

@[simp, grind =] lemma lfFluxPos_zero (α : ℝ) : lfFluxPos α 0 0 = 0 := by rw [lfFluxPos_def]; ring

@[simp, grind =] lemma lfFluxNeg_zero (α : ℝ) : lfFluxNeg α 0 0 = 0 := by rw [lfFluxNeg_def]; ring

private lemma add_single_add_single {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) (a b : ℝ) :
    x + EuclideanSpace.single k a + EuclideanSpace.single k b =
      x + EuclideanSpace.single k (a + b) := by
  ext j; simp only [PiLp.add_apply, PiLp.single_apply]; split_ifs <;> ring

private lemma sum_single_apply {d : ℕ} (f : Fin d → ℝ) (j : Fin d) :
    (∑ i : Fin d, EuclideanSpace.single i (f i)) j = f j := by
  change (WithLp.ofLp (∑ i : Fin d, EuclideanSpace.single i (f i))) j = f j
  rw [WithLp.ofLp_sum, Finset.sum_apply]; simp [PiLp.single_apply]

section MultiDLF
variable {d : ℕ}

/-- Right-interface (`i + 1/2`) Lax–Friedrichs WENO3 numerical flux in coordinate direction `k`
on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def weno3LFFlux (ε h α : ℝ)
    (Fk : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let fP : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ lfFluxPos α (Fk y (u y)) (u y)
  let fM : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ lfFluxNeg α (Fk y (u y)) (u y)
  weno3ReconPos ε
      (fP (x + EuclideanSpace.single k (-h))) (fP x) (fP (x + EuclideanSpace.single k h)) +
    weno3ReconNeg ε
      (fM x) (fM (x + EuclideanSpace.single k h)) (fM (x + EuclideanSpace.single k (2 * h)))

lemma weno3LFFlux_def (ε h α : ℝ)
    (Fk : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    weno3LFFlux ε h α Fk u k x =
      let fP : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ lfFluxPos α (Fk y (u y)) (u y)
      let fM : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ lfFluxNeg α (Fk y (u y)) (u y)
      weno3ReconPos ε
          (fP (x + EuclideanSpace.single k (-h))) (fP x) (fP (x + EuclideanSpace.single k h)) +
        weno3ReconNeg ε
          (fM x) (fM (x + EuclideanSpace.single k h)) (fM (x + EuclideanSpace.single k (2 * h))) :=
  rfl

/-- On a constant state `u ≡ c` and spatially constant flux `Fk y c = fc`, `weno3LFFlux` equals
`fc` for `0 < ε`. -/
theorem weno3LFFlux_const {ε : ℝ} (hε : 0 < ε) (h α c fc : ℝ)
    {Fk : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hF : ∀ y, Fk y c = fc)
    (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) : weno3LFFlux ε h α Fk (fun _ ↦ c) k x = fc := by
  rw [weno3LFFlux_def]
  simp only [hF, weno3ReconPos_const hε, weno3ReconNeg_const hε, lfFluxPos_add_lfFluxNeg]

@[simp] lemma weno3LFFlux_const_flux {ε : ℝ} (hε : 0 < ε) (h α c fc : ℝ)
    (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    weno3LFFlux ε h α (fun _ _ ↦ fc) (fun _ ↦ c) k x = fc :=
  weno3LFFlux_const hε h α c fc (fun _ ↦ rfl) k x

/-- Periodicity of `weno3LFFlux` under a shift `P` along direction `k`. -/
theorem weno3LFFlux_periodic (ε h α P : ℝ)
    {Fk : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d}
    (hu : ∀ y, u (y + EuclideanSpace.single k P) = u y)
    (hF : ∀ y s, Fk (y + EuclideanSpace.single k P) s = Fk y s)
    (x : EuclideanSpace ℝ (Fin d)) :
    weno3LFFlux ε h α Fk u k (x + EuclideanSpace.single k P) = weno3LFFlux ε h α Fk u k x := by
  have hsh : ∀ s : ℝ, x + EuclideanSpace.single k P + EuclideanSpace.single k s =
      x + EuclideanSpace.single k s + EuclideanSpace.single k P := fun s ↦ by
    rw [add_single_add_single, add_single_add_single, add_comm P s]
  rw [weno3LFFlux_def, weno3LFFlux_def]; simp only [hsh, hu, hF]

/-- Multi-dimensional conservative Lax–Friedrichs WENO3 divergence operator on
`EuclideanSpace ℝ (Fin d)`: `∑ k, (F̂_k(x) - F̂_k(x - dx_k e_k)) / dx_k`. -/
noncomputable def weno3LFDivOp (ε : ℝ) (dx α : Fin d → ℝ)
    (F : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin d,
    (weno3LFFlux ε (dx k) (α k) (F k) u k x -
      weno3LFFlux ε (dx k) (α k) (F k) u k (x + EuclideanSpace.single k (-dx k))) / dx k

lemma weno3LFDivOp_def (ε : ℝ) (dx α : Fin d → ℝ)
    (F : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    weno3LFDivOp ε dx α F u x =
      ∑ k : Fin d,
        (weno3LFFlux ε (dx k) (α k) (F k) u k x -
          weno3LFFlux ε (dx k) (α k) (F k) u k (x + EuclideanSpace.single k (-dx k))) / dx k := rfl

/-- Zero divergence on constant states when each flux component is spatially constant (`0 < ε`). -/
theorem weno3LFDivOp_const {ε : ℝ} (hε : 0 < ε) (dx α : Fin d → ℝ) (c : ℝ) (fc : Fin d → ℝ)
    {F : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hF : ∀ k y, F k y c = fc k)
    (x : EuclideanSpace ℝ (Fin d)) : weno3LFDivOp ε dx α F (fun _ ↦ c) x = 0 := by
  rw [weno3LFDivOp_def]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [weno3LFFlux_const hε _ _ c (fc k) (hF k), weno3LFFlux_const hε _ _ c (fc k) (hF k),
    sub_self, zero_div]

@[simp] lemma weno3LFDivOp_const_flux {ε : ℝ} (hε : 0 < ε) (dx α : Fin d → ℝ) (c : ℝ)
    (fc : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    weno3LFDivOp ε dx α (fun k _ _ ↦ fc k) (fun _ ↦ c) x = 0 :=
  weno3LFDivOp_const hε dx α c fc (fun _ _ ↦ rfl) x

/-- Exact 1D telescoping flux conservation along any coordinate direction `k : Fin d` with
`dx k ≠ 0`. -/
theorem weno3LFDivOp_telescoping (ε : ℝ) (dx α : Fin d → ℝ)
    (F : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : Fin d) (hdx : dx k ≠ 0) (x₀ : EuclideanSpace ℝ (Fin d)) (N : ℕ) :
    dx k *
      (∑ j ∈ Finset.range N,
        (weno3LFFlux ε (dx k) (α k) (F k) u k (x₀ + EuclideanSpace.single k ((j : ℝ) * dx k)) -
          weno3LFFlux ε (dx k) (α k) (F k) u k
            (x₀ + EuclideanSpace.single k ((j : ℝ) * dx k) + EuclideanSpace.single k (-dx k))) /
          dx k) =
      weno3LFFlux ε (dx k) (α k) (F k) u k (x₀ + EuclideanSpace.single k (((N : ℝ) - 1) * dx k)) -
        weno3LFFlux ε (dx k) (α k) (F k) u k (x₀ + EuclideanSpace.single k (-dx k)) := by
  let g : ℕ → ℝ := fun j ↦
    weno3LFFlux ε (dx k) (α k) (F k) u k (x₀ + EuclideanSpace.single k (((j : ℝ) - 1) * dx k))
  rw [Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.range N,
      dx k *
        ((weno3LFFlux ε (dx k) (α k) (F k) u k (x₀ + EuclideanSpace.single k ((j : ℝ) * dx k)) -
          weno3LFFlux ε (dx k) (α k) (F k) u k
            (x₀ + EuclideanSpace.single k ((j : ℝ) * dx k) + EuclideanSpace.single k (-dx k))) /
          dx k) = g (j + 1) - g j := fun j _ ↦ by
    rw [mul_div_cancel₀ _ hdx, add_single_add_single]
    congr 2 <;> push_cast <;> ring_nf
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub g N]; simp [g]

private def finPrevEquiv (n : ℕ) : Fin n ≃ Fin n where
  toFun i := ⟨if i.val = 0 then n - 1 else i.val - 1, by have := i.isLt; split_ifs <;> omega⟩
  invFun i := ⟨if i.val + 1 = n then 0 else i.val + 1, by have := i.isLt; split_ifs <;> omega⟩
  left_inv i := Fin.ext (by
    dsimp only; have := i.isLt
    by_cases h : i.val = 0 <;> simp only [h, ↓reduceIte] <;> split_ifs <;> omega)
  right_inv i := Fin.ext (by
    dsimp only; have := i.isLt
    by_cases h : i.val + 1 = n
    · simp only [h, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel])

private def gridShiftPrevEquiv (N : Fin d → ℕ) (k : Fin d) :
    ((j : Fin d) → Fin (N j)) ≃ ((j : Fin d) → Fin (N j)) :=
  Equiv.piCongrRight fun j ↦ if j = k then finPrevEquiv (N j) else Equiv.refl (Fin (N j))

private lemma gridShiftPrevEquiv_apply (N : Fin d → ℕ) (k : Fin d)
    (p : (j : Fin d) → Fin (N j)) (j : Fin d) :
    gridShiftPrevEquiv N k p j = if j = k then finPrevEquiv (N j) (p j) else p j := by
  by_cases h : j = k <;> simp [gridShiftPrevEquiv, h]

/-- Exact multi-dimensional discrete conservation on any periodic Cartesian grid: when `u` and
each `F k` are periodic along axis `k` with period `(N k : ℝ) * dx k`, the sum of `weno3LFDivOp`
over the full periodic grid vanishes identically. -/
theorem weno3LFDivOp_sum_periodic_eq_zero (ε : ℝ) (dx α : Fin d → ℝ)
    (F : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (N : Fin d → ℕ) (x₀ : EuclideanSpace ℝ (Fin d))
    (hu : ∀ k y, u (y + EuclideanSpace.single k ((N k : ℝ) * dx k)) = u y)
    (hF : ∀ k y s, F k (y + EuclideanSpace.single k ((N k : ℝ) * dx k)) s = F k y s) :
    ∑ p : (j : Fin d) → Fin (N j),
      weno3LFDivOp ε dx α F u
        (x₀ + ∑ j : Fin d, EuclideanSpace.single j (((p j : ℕ) : ℝ) * dx j)) = 0 := by
  let xGrid : ((j : Fin d) → Fin (N j)) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ x₀ + ∑ j : Fin d, EuclideanSpace.single j (((p j : ℕ) : ℝ) * dx j)
  change ∑ p, weno3LFDivOp ε dx α F u (xGrid p) = 0
  simp_rw [weno3LFDivOp_def]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  suffices hshift :
      ∑ p : (j : Fin d) → Fin (N j),
        weno3LFFlux ε (dx k) (α k) (F k) u k (xGrid p + EuclideanSpace.single k (-dx k)) =
      ∑ p : (j : Fin d) → Fin (N j), weno3LFFlux ε (dx k) (α k) (F k) u k (xGrid p) by
    rw [hshift, sub_self, zero_div]
  have hcomp : ∀ p : (j : Fin d) → Fin (N j),
      weno3LFFlux ε (dx k) (α k) (F k) u k (xGrid p + EuclideanSpace.single k (-dx k)) =
        weno3LFFlux ε (dx k) (α k) (F k) u k (xGrid (gridShiftPrevEquiv N k p)) := fun p ↦ by
    have hpos : 0 < N k := Nat.pos_of_ne_zero (by have := (p k).isLt; omega)
    have hx : xGrid (gridShiftPrevEquiv N k p) =
        xGrid p + EuclideanSpace.single k (-dx k) +
          if (p k).val = 0 then EuclideanSpace.single k ((N k : ℝ) * dx k) else 0 := by
      ext j
      simp only [xGrid, PiLp.add_apply, sum_single_apply, PiLp.single_apply,
        gridShiftPrevEquiv_apply]
      by_cases hjk : j = k
      · subst hjk
        by_cases hp0 : (p j).val = 0
        · simp only [↓reduceIte, finPrevEquiv, Equiv.coe_fn_mk, hp0, Nat.cast_zero, zero_mul,
            PiLp.single_apply, Nat.cast_sub (Nat.succ_le_of_lt hpos), Nat.cast_one]; ring
        · have hp1 : 1 ≤ (p j).val := Nat.one_le_iff_ne_zero.mpr hp0
          simp only [↓reduceIte, finPrevEquiv, Equiv.coe_fn_mk, hp0, PiLp.zero_apply,
            Nat.cast_sub hp1, Nat.cast_one]; ring
      · split_ifs <;> simp [hjk]
    by_cases hp0 : (p k).val = 0
    · simp only [hx, hp0, ↓reduceIte,
        weno3LFFlux_periodic ε (dx k) (α k) ((N k : ℝ) * dx k) (hu k) (hF k)]
    · simp only [hx, hp0, ↓reduceIte, add_zero]
  simp_rw [hcomp]
  exact Equiv.sum_comp (gridShiftPrevEquiv N k)
    (fun p ↦ weno3LFFlux ε (dx k) (α k) (F k) u k (xGrid p))

end MultiDLF
end ConservativeWeno3

/-! ### 3. Hamilton–Jacobi WENO3 (HJ-WENO3) Derivative Reconstruction -/
section HjWeno3
/-- Jiang–Peng HJ-WENO3 smoothness ratio `r⁻ = (ε + (d2 - d1)²) / (ε + (d3 - d2)²)`. -/
noncomputable def hjWeno3Ratio (ε d1 d2 d3 : ℝ) : ℝ :=
  (ε + (d2 - d1) ^ 2) / (ε + (d3 - d2) ^ 2)

/-- Jiang–Peng HJ-WENO3 nonlinear weight `ω⁻ = 1 / (1 + 2 * (r⁻)²)`. -/
noncomputable def hjWeno3Weight (ε d1 d2 d3 : ℝ) : ℝ :=
  1 / (1 + 2 * (hjWeno3Ratio ε d1 d2 d3) ^ 2)

/-- Left-biased (`∂⁻`) HJ-WENO3 derivative reconstruction from divided differences `(d1, d2, d3)`:
`(1/2)(d2 + d3) - (ω⁻/2)(d1 - 2 d2 + d3)`. -/
noncomputable def hjWeno3Left (ε d1 d2 d3 : ℝ) : ℝ :=
  (1 / 2) * (d2 + d3) - (hjWeno3Weight ε d1 d2 d3 / 2) * (d1 - 2 * d2 + d3)

/-- Right-biased (`∂⁺`) HJ-WENO3 derivative reconstruction by mirror symmetry from `(d2, d3, d4)`.
-/
noncomputable def hjWeno3Right (ε d2 d3 d4 : ℝ) : ℝ := hjWeno3Left ε d4 d3 d2

/-- Ideal third-order linear left-biased HJ-WENO3 stencil `-(1/6) d1 + (5/6) d2 + (1/3) d3`. -/
noncomputable def hjWeno3LinearLeft (d1 d2 d3 : ℝ) : ℝ :=
  -(1 / 6) * d1 + (5 / 6) * d2 + (1 / 3) * d3

/-- Ideal third-order linear right-biased HJ-WENO3 stencil `(1/3) d2 + (5/6) d3 - (1/6) d4`. -/
noncomputable def hjWeno3LinearRight (d2 d3 d4 : ℝ) : ℝ :=
  (1 / 3) * d2 + (5 / 6) * d3 - (1 / 6) * d4

lemma hjWeno3Ratio_def (ε d1 d2 d3 : ℝ) :
    hjWeno3Ratio ε d1 d2 d3 = (ε + (d2 - d1) ^ 2) / (ε + (d3 - d2) ^ 2) := rfl

lemma hjWeno3Weight_def (ε d1 d2 d3 : ℝ) :
    hjWeno3Weight ε d1 d2 d3 = 1 / (1 + 2 * (hjWeno3Ratio ε d1 d2 d3) ^ 2) := rfl

lemma hjWeno3Left_def (ε d1 d2 d3 : ℝ) :
    hjWeno3Left ε d1 d2 d3 =
      (1 / 2) * (d2 + d3) - (hjWeno3Weight ε d1 d2 d3 / 2) * (d1 - 2 * d2 + d3) := rfl

lemma hjWeno3Right_def (ε d2 d3 d4 : ℝ) : hjWeno3Right ε d2 d3 d4 = hjWeno3Left ε d4 d3 d2 := rfl

lemma hjWeno3LinearLeft_def (d1 d2 d3 : ℝ) :
    hjWeno3LinearLeft d1 d2 d3 = -(1 / 6) * d1 + (5 / 6) * d2 + (1 / 3) * d3 := rfl

lemma hjWeno3LinearRight_def (d2 d3 d4 : ℝ) :
    hjWeno3LinearRight d2 d3 d4 = (1 / 3) * d2 + (5 / 6) * d3 - (1 / 6) * d4 := rfl

@[simp, grind =] lemma hjWeno3Ratio_add_const (ε d1 d2 d3 c : ℝ) :
    hjWeno3Ratio ε (d1 + c) (d2 + c) (d3 + c) = hjWeno3Ratio ε d1 d2 d3 := by
  simp [hjWeno3Ratio]

@[simp, grind =] lemma hjWeno3Ratio_const {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    hjWeno3Ratio ε c c c = 1 := by simp [hjWeno3Ratio, hε.ne']

@[simp, grind =] lemma hjWeno3Weight_add_const (ε d1 d2 d3 c : ℝ) :
    hjWeno3Weight ε (d1 + c) (d2 + c) (d3 + c) = hjWeno3Weight ε d1 d2 d3 := by
  simp [hjWeno3Weight]

@[simp, grind =] lemma hjWeno3Weight_const {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    hjWeno3Weight ε c c c = 1 / 3 := by simp [hjWeno3Weight, hε]; norm_num

@[simp, grind =] lemma hjWeno3Left_const (ε c : ℝ) : hjWeno3Left ε c c c = c := by
  rw [hjWeno3Left_def]; ring

@[simp, grind =] lemma hjWeno3Right_const (ε c : ℝ) : hjWeno3Right ε c c c = c :=
  hjWeno3Left_const ε c

@[simp, grind =] lemma hjWeno3LinearLeft_const (c : ℝ) : hjWeno3LinearLeft c c c = c := by
  rw [hjWeno3LinearLeft_def]; ring

@[simp, grind =] lemma hjWeno3LinearRight_const (c : ℝ) : hjWeno3LinearRight c c c = c := by
  rw [hjWeno3LinearRight_def]; ring

/-- Exact algebraic equivalence between Jiang–Peng `hjWeno3Weight` and `weno3Weight0` (`0 < ε`). -/
theorem hjWeno3Weight_eq_weno3Weight0 {ε : ℝ} (hε : 0 < ε) (d1 d2 d3 : ℝ) :
    hjWeno3Weight ε d1 d2 d3 = weno3Weight0 ε d1 d2 d3 := by
  have ha : ε + (d2 - d1) ^ 2 ≠ 0 := (add_weno3Beta0_pos hε d1 d2).ne'
  have hb : ε + (d3 - d2) ^ 2 ≠ 0 := (add_weno3Beta1_pos hε d2 d3).ne'
  have hden : (ε + (d3 - d2) ^ 2) ^ 2 + 2 * (ε + (d2 - d1) ^ 2) ^ 2 ≠ 0 := by positivity
  rw [hjWeno3Weight_def, hjWeno3Ratio_def, weno3Weight0_def, weno3Alpha0_def, weno3Alpha1_def,
    weno3Beta0_def, weno3Beta1_def]; field_simp

/-- Exact algebraic equivalence between Jiang–Peng `hjWeno3Left` and `weno3ReconPos` (`0 < ε`). -/
theorem hjWeno3Left_eq_weno3ReconPos {ε : ℝ} (hε : 0 < ε) (d1 d2 d3 : ℝ) :
    hjWeno3Left ε d1 d2 d3 = weno3ReconPos ε d1 d2 d3 := by
  rw [hjWeno3Left_def, hjWeno3Weight_eq_weno3Weight0 hε, weno3ReconPos_def,
    weno3Weight1_eq_one_sub hε]; ring

/-- Exact algebraic equivalence between Jiang–Peng `hjWeno3Right` and `weno3ReconNeg` (`0 < ε`). -/
theorem hjWeno3Right_eq_weno3ReconNeg {ε : ℝ} (hε : 0 < ε) (d2 d3 d4 : ℝ) :
    hjWeno3Right ε d2 d3 d4 = weno3ReconNeg ε d2 d3 d4 :=
  hjWeno3Left_eq_weno3ReconPos hε d4 d3 d2

/-- `hjWeno3Left` is exact on any arithmetic progression `(a - b, a, a + b)`. -/
theorem hjWeno3Left_arithmetic (ε a b : ℝ) : hjWeno3Left ε (a - b) a (a + b) = a + b / 2 := by
  rw [hjWeno3Left_def]; ring

/-- `hjWeno3Right` is exact on any arithmetic progression `(a - b, a, a + b)`. -/
theorem hjWeno3Right_arithmetic (ε a b : ℝ) : hjWeno3Right ε (a - b) a (a + b) = a - b / 2 := by
  rw [hjWeno3Right_def, hjWeno3Left_def]; ring

/-- 1D left-biased HJ-WENO3 derivative operator `∂⁻ u(x)` at spacing `h`. -/
noncomputable def hjWeno3DerivLeft (ε h : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  hjWeno3Left ε ((u (x - h) - u (x - 2 * h)) / h) ((u x - u (x - h)) / h) ((u (x + h) - u x) / h)

/-- 1D right-biased HJ-WENO3 derivative operator `∂⁺ u(x)` at spacing `h`. -/
noncomputable def hjWeno3DerivRight (ε h : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  hjWeno3Right ε ((u x - u (x - h)) / h) ((u (x + h) - u x) / h) ((u (x + 2 * h) - u (x + h)) / h)

/-- 1D ideal linear left-biased HJ-WENO3 derivative operator at spacing `h`. -/
noncomputable def hjWeno3LinearDerivLeft (h : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  hjWeno3LinearLeft
    ((u (x - h) - u (x - 2 * h)) / h) ((u x - u (x - h)) / h) ((u (x + h) - u x) / h)

/-- 1D ideal linear right-biased HJ-WENO3 derivative operator at spacing `h`. -/
noncomputable def hjWeno3LinearDerivRight (h : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  hjWeno3LinearRight
    ((u x - u (x - h)) / h) ((u (x + h) - u x) / h) ((u (x + 2 * h) - u (x + h)) / h)

lemma hjWeno3DerivLeft_def (ε h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    hjWeno3DerivLeft ε h u x =
      hjWeno3Left ε
        ((u (x - h) - u (x - 2 * h)) / h) ((u x - u (x - h)) / h) ((u (x + h) - u x) / h) := rfl

lemma hjWeno3DerivRight_def (ε h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    hjWeno3DerivRight ε h u x =
      hjWeno3Right ε
        ((u x - u (x - h)) / h) ((u (x + h) - u x) / h) ((u (x + 2 * h) - u (x + h)) / h) := rfl

lemma hjWeno3LinearDerivLeft_def (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    hjWeno3LinearDerivLeft h u x =
      hjWeno3LinearLeft
        ((u (x - h) - u (x - 2 * h)) / h) ((u x - u (x - h)) / h) ((u (x + h) - u x) / h) := rfl

lemma hjWeno3LinearDerivRight_def (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    hjWeno3LinearDerivRight h u x =
      hjWeno3LinearRight
        ((u x - u (x - h)) / h) ((u (x + h) - u x) / h) ((u (x + 2 * h) - u (x + h)) / h) := rfl

/-- Constant exactness of `hjWeno3DerivLeft`. -/
@[simp] theorem hjWeno3DerivLeft_const (ε h c x : ℝ) : hjWeno3DerivLeft ε h (fun _ ↦ c) x = 0 := by
  simp [hjWeno3DerivLeft_def]

/-- Constant exactness of `hjWeno3DerivRight`. -/
@[simp] theorem hjWeno3DerivRight_const (ε h c x : ℝ) :
    hjWeno3DerivRight ε h (fun _ ↦ c) x = 0 := by simp [hjWeno3DerivRight_def]

@[simp] lemma hjWeno3LinearDerivLeft_const (h c x : ℝ) :
    hjWeno3LinearDerivLeft h (fun _ ↦ c) x = 0 := by simp [hjWeno3LinearDerivLeft_def]

@[simp] lemma hjWeno3LinearDerivRight_const (h c x : ℝ) :
    hjWeno3LinearDerivRight h (fun _ ↦ c) x = 0 := by simp [hjWeno3LinearDerivRight_def]

/-- Quadratic exactness of `hjWeno3DerivLeft` (`h ≠ 0`): recovers `c₁ + 2 c₂ x`. -/
theorem hjWeno3DerivLeft_quadratic (ε : ℝ) {h : ℝ} (hh : h ≠ 0) (c₀ c₁ c₂ x : ℝ) :
    hjWeno3DerivLeft ε h (fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2) x = c₁ + 2 * c₂ * x := by
  rw [hjWeno3DerivLeft_def]
  have h1 := hjWeno3Left_arithmetic ε (c₁ + 2 * c₂ * x - c₂ * h) (2 * c₂ * h)
  convert h1 using 1 <;> [congr 1; skip] <;> (field_simp; ring)

/-- Quadratic exactness of `hjWeno3DerivRight` (`h ≠ 0`): recovers `c₁ + 2 c₂ x`. -/
theorem hjWeno3DerivRight_quadratic (ε : ℝ) {h : ℝ} (hh : h ≠ 0) (c₀ c₁ c₂ x : ℝ) :
    hjWeno3DerivRight ε h (fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2) x = c₁ + 2 * c₂ * x := by
  rw [hjWeno3DerivRight_def]
  have h1 := hjWeno3Right_arithmetic ε (c₁ + 2 * c₂ * x + c₂ * h) (2 * c₂ * h)
  convert h1 using 1 <;> [congr 1; skip] <;> (field_simp; ring)

/-- Linear exactness of `hjWeno3DerivLeft` (`h ≠ 0`). -/
theorem hjWeno3DerivLeft_linear (ε : ℝ) {h : ℝ} (hh : h ≠ 0) (a b x : ℝ) :
    hjWeno3DerivLeft ε h (fun t ↦ a * t + b) x = a := by
  simpa [add_comm] using hjWeno3DerivLeft_quadratic ε hh b a 0 x

/-- Linear exactness of `hjWeno3DerivRight` (`h ≠ 0`). -/
theorem hjWeno3DerivRight_linear (ε : ℝ) {h : ℝ} (hh : h ≠ 0) (a b x : ℝ) :
    hjWeno3DerivRight ε h (fun t ↦ a * t + b) x = a := by
  simpa [add_comm] using hjWeno3DerivRight_quadratic ε hh b a 0 x

/-- Cubic exactness of `hjWeno3LinearDerivLeft` (`h ≠ 0`). -/
theorem hjWeno3LinearDerivLeft_cubic {h : ℝ} (hh : h ≠ 0) (c₀ c₁ c₂ c₃ x : ℝ) :
    hjWeno3LinearDerivLeft h (fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3) x =
      c₁ + 2 * c₂ * x + 3 * c₃ * x ^ 2 := by
  rw [hjWeno3LinearDerivLeft_def, hjWeno3LinearLeft_def]; field_simp; ring

/-- Cubic exactness of `hjWeno3LinearDerivRight` (`h ≠ 0`). -/
theorem hjWeno3LinearDerivRight_cubic {h : ℝ} (hh : h ≠ 0) (c₀ c₁ c₂ c₃ x : ℝ) :
    hjWeno3LinearDerivRight h (fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3) x =
      c₁ + 2 * c₂ * x + 3 * c₃ * x ^ 2 := by
  rw [hjWeno3LinearDerivRight_def, hjWeno3LinearRight_def]; field_simp; ring

section MultiDHj
variable {d : ℕ}
/-- Directional left-biased (`∂_k⁻`) HJ-WENO3 partial derivative on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def hjWeno3PartialLeft (ε h : ℝ) (k : Fin d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  hjWeno3DerivLeft ε h (fun t ↦ u (x + EuclideanSpace.single k t)) 0

/-- Directional right-biased (`∂_k⁺`) HJ-WENO3 partial derivative on `EuclideanSpace ℝ (Fin d)`.
-/
noncomputable def hjWeno3PartialRight (ε h : ℝ) (k : Fin d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  hjWeno3DerivRight ε h (fun t ↦ u (x + EuclideanSpace.single k t)) 0

lemma hjWeno3PartialLeft_def (ε h : ℝ) (k : Fin d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hjWeno3PartialLeft ε h k u x =
      hjWeno3DerivLeft ε h (fun t ↦ u (x + EuclideanSpace.single k t)) 0 := rfl

lemma hjWeno3PartialRight_def (ε h : ℝ) (k : Fin d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hjWeno3PartialRight ε h k u x =
      hjWeno3DerivRight ε h (fun t ↦ u (x + EuclideanSpace.single k t)) 0 := rfl

@[simp] lemma hjWeno3PartialLeft_const (ε h : ℝ) (k : Fin d) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : hjWeno3PartialLeft ε h k (fun _ ↦ c) x = 0 :=
  hjWeno3DerivLeft_const ε h c 0

@[simp] lemma hjWeno3PartialRight_const (ε h : ℝ) (k : Fin d) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : hjWeno3PartialRight ε h k (fun _ ↦ c) x = 0 :=
  hjWeno3DerivRight_const ε h c 0

private lemma quadratic_along_axis (c₀ : ℝ) (b : Fin d → ℝ) (A : Fin d → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) (t : ℝ) :
    c₀ + ∑ i : Fin d, b i * (x + EuclideanSpace.single k t) i +
        ∑ i : Fin d, ∑ j : Fin d,
          A i j * (x + EuclideanSpace.single k t) i * (x + EuclideanSpace.single k t) j =
      (c₀ + ∑ i : Fin d, b i * x i + ∑ i : Fin d, ∑ j : Fin d, A i j * x i * x j) +
        (b k + ∑ j : Fin d, (A k j + A j k) * x j) * t + A k k * t ^ 2 := by
  have hlin : ∑ i : Fin d, b i * (x + EuclideanSpace.single k t) i =
      (∑ i : Fin d, b i * x i) + b k * t := by
    simp only [PiLp.add_apply, PiLp.single_apply, mul_add, Finset.sum_add_distrib, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hquad : ∑ i : Fin d, ∑ j : Fin d,
      A i j * (x + EuclideanSpace.single k t) i * (x + EuclideanSpace.single k t) j =
      (∑ i : Fin d, ∑ j : Fin d, A i j * x i * x j) +
        (∑ j : Fin d, (A k j + A j k) * x j) * t + A k k * t ^ 2 := by
    have hsplit : ∀ i j : Fin d,
        A i j * (x + EuclideanSpace.single k t) i * (x + EuclideanSpace.single k t) j =
          A i j * x i * x j + (if i = k then A i j * x j * t else 0) +
          (if j = k then A i j * x i * t else 0) +
          (if i = k then if j = k then A i j * t ^ 2 else 0 else 0) := fun i j ↦ by
      simp only [PiLp.add_apply, PiLp.single_apply]; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin d, ∑ j : Fin d, (if i = k then A i j * x j * t else 0) =
        (∑ j : Fin d, A k j * x j) * t := by
      rw [Finset.sum_eq_single k (fun i _ hi ↦ by simp [hi])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]; simp [Finset.sum_mul]
    have h2 : ∑ i : Fin d, ∑ j : Fin d, (if j = k then A i j * x i * t else 0) =
        (∑ i : Fin d, A i k * x i) * t := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
    have h3 : ∑ i : Fin d, ∑ j : Fin d,
        (if i = k then if j = k then A i j * t ^ 2 else 0 else 0) = A k k * t ^ 2 := by
      rw [Finset.sum_eq_single k (fun i _ hi ↦ by simp [hi])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]; simp
    have hcomb : (∑ j : Fin d, A k j * x j) + ∑ i : Fin d, A i k * x i =
        ∑ j : Fin d, (A k j + A j k) * x j := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, h2, h3]; linear_combination hcomb * t
  rw [hlin, hquad]; ring

/-- Multi-dimensional quadratic exactness of `hjWeno3PartialLeft` (`h ≠ 0`). -/
theorem hjWeno3PartialLeft_quadratic (ε : ℝ) {h : ℝ} (hh : h ≠ 0) (k : Fin d)
    (c₀ : ℝ) (b : Fin d → ℝ) (A : Fin d → Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hjWeno3PartialLeft ε h k
        (fun y ↦ c₀ + ∑ i : Fin d, b i * y i + ∑ i : Fin d, ∑ j : Fin d, A i j * y i * y j) x =
      b k + ∑ j : Fin d, (A k j + A j k) * x j := by
  rw [hjWeno3PartialLeft_def, funext (quadratic_along_axis c₀ b A x k)]
  simpa using hjWeno3DerivLeft_quadratic ε hh
    (c₀ + ∑ i : Fin d, b i * x i + ∑ i : Fin d, ∑ j : Fin d, A i j * x i * x j)
    (b k + ∑ j : Fin d, (A k j + A j k) * x j) (A k k) 0

/-- Multi-dimensional quadratic exactness of `hjWeno3PartialRight` (`h ≠ 0`). -/
theorem hjWeno3PartialRight_quadratic (ε : ℝ) {h : ℝ} (hh : h ≠ 0) (k : Fin d)
    (c₀ : ℝ) (b : Fin d → ℝ) (A : Fin d → Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hjWeno3PartialRight ε h k
        (fun y ↦ c₀ + ∑ i : Fin d, b i * y i + ∑ i : Fin d, ∑ j : Fin d, A i j * y i * y j) x =
      b k + ∑ j : Fin d, (A k j + A j k) * x j := by
  rw [hjWeno3PartialRight_def, funext (quadratic_along_axis c₀ b A x k)]
  simpa using hjWeno3DerivRight_quadratic ε hh
    (c₀ + ∑ i : Fin d, b i * x i + ∑ i : Fin d, ∑ j : Fin d, A i j * x i * x j)
    (b k + ∑ j : Fin d, (A k j + A j k) * x j) (A k k) 0

/-- Multi-dimensional upwind HJ-WENO3 advection operator `v(x) · ∇_WENO3 u(x)` on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def hjWeno3AdvectionOp (ε : ℝ) (dx : Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin d,
    (max (v x k) 0 * hjWeno3PartialLeft ε (dx k) k u x +
      min (v x k) 0 * hjWeno3PartialRight ε (dx k) k u x)

lemma hjWeno3AdvectionOp_def (ε : ℝ) (dx : Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hjWeno3AdvectionOp ε dx v u x =
      ∑ k : Fin d,
        (max (v x k) 0 * hjWeno3PartialLeft ε (dx k) k u x +
          min (v x k) 0 * hjWeno3PartialRight ε (dx k) k u x) := rfl

/-- Constant exactness of `hjWeno3AdvectionOp`. -/
@[simp] theorem hjWeno3AdvectionOp_const (ε : ℝ) (dx : Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hjWeno3AdvectionOp ε dx v (fun _ ↦ c) x = 0 := by simp [hjWeno3AdvectionOp_def]

/-- Multi-dimensional quadratic exactness of `hjWeno3AdvectionOp` (`∀ k, dx k ≠ 0`). -/
theorem hjWeno3AdvectionOp_quadratic (ε : ℝ) {dx : Fin d → ℝ}
    (hdx : ∀ k, dx k ≠ 0) (v : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (c₀ : ℝ) (b : Fin d → ℝ) (A : Fin d → Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hjWeno3AdvectionOp ε dx v
        (fun y ↦ c₀ + ∑ i : Fin d, b i * y i + ∑ i : Fin d, ∑ j : Fin d, A i j * y i * y j) x =
      ∑ k : Fin d, v x k * (b k + ∑ j : Fin d, (A k j + A j k) * x j) := by
  rw [hjWeno3AdvectionOp_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hjWeno3PartialLeft_quadratic ε (hdx k) k c₀ b A x,
    hjWeno3PartialRight_quadratic ε (hdx k) k c₀ b A x, ← add_mul, max_add_min, add_zero]

/-- Multi-dimensional affine exactness of `hjWeno3AdvectionOp` (`∀ k, dx k ≠ 0`). -/
theorem hjWeno3AdvectionOp_affine (ε : ℝ) {dx : Fin d → ℝ}
    (hdx : ∀ k, dx k ≠ 0) (v : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (c₀ : ℝ) (b : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hjWeno3AdvectionOp ε dx v (fun y ↦ c₀ + ∑ i : Fin d, b i * y i) x =
      ∑ k : Fin d, v x k * b k := by
  simpa using hjWeno3AdvectionOp_quadratic ε hdx v c₀ b (fun _ _ ↦ 0) x
end MultiDHj
end HjWeno3

/-! ### 4. TVDRK3 / SSP-RK3 Time-Integration Bridge -/
section Tvdrk3Bridge
variable {d : ℕ}
/-- Third-order TVDRK3 / SSP-RK3 time step on `EuclideanSpace ℝ (Fin d) → ℝ`, defined directly
via `shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta`. -/
noncomputable def tvdrk3Step
    (L : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (dt : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u 3

lemma tvdrk3Step_def
    (L : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (dt : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    tvdrk3Step L dt u = shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u 3 := rfl

private lemma shuOsherRK3_stage1_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V → V) (dt : ℝ) (u : V) :
    shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u 1 = u + dt • L u := by
  have h := (ButcherTableau.isStageSolution_iff_forall.mp
    (shuOsherRK3Tableau_isStageSolution L dt u) 1).symm
  rw [Fin.sum_univ_three] at h
  simpa [shuOsherRK3Tableau_matrix_of_le (le_refl (1 : Fin 3)),
    shuOsherRK3Tableau_matrix_of_le (show (1 : Fin 3) ≤ 2 by decide)] using h

private lemma shuOsherRK3_stage2_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V → V) (dt : ℝ) (u : V) :
    let u₁ := u + dt • L u
    shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u 2 =
      (3 / 4 : ℝ) • u + (1 / 4 : ℝ) • u₁ + (dt / 4 : ℝ) • L u₁ := by
  dsimp only
  have h := (ButcherTableau.isStageSolution_iff_forall.mp
    (shuOsherRK3Tableau_isStageSolution L dt u) 2).symm
  rw [Fin.sum_univ_three] at h
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    shuOsherRK3Tableau_matrix_two_zero, shuOsherRK3Tableau_matrix_two_one,
    shuOsherRK3Tableau_matrix_of_le (le_refl (2 : Fin 3)), zero_smul, add_zero,
    shuOsherStages_zero, shuOsherRK3_stage1_eq] at h
  rw [h]; module

/-- Explicit three-stage Shu–Osher formula for `tvdrk3Step`. -/
theorem tvdrk3Step_eq_stages
    (L : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (dt : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    let u₁ := u + dt • L u
    let u₂ := (3 / 4 : ℝ) • u + (1 / 4 : ℝ) • u₁ + (dt / 4 : ℝ) • L u₁
    tvdrk3Step L dt u = (1 / 3 : ℝ) • u + (2 / 3 : ℝ) • u₂ + (2 / 3 * dt : ℝ) • L u₂ := by
  dsimp only
  rw [tvdrk3Step_def, shuOsherStages_three_eq_stageOut, ButcherTableau.stageOut_apply,
    Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    shuOsherRK3Tableau_weights_zero, shuOsherRK3Tableau_weights_one,
    shuOsherRK3Tableau_weights_two, shuOsherStages_zero, shuOsherRK3_stage1_eq,
    shuOsherRK3_stage2_eq]; module

/-- Forward-Euler convex-combination representation of `tvdrk3Step`. -/
theorem tvdrk3Step_eq_forwardEuler
    (L : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (dt : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    let u₁ := forwardEulerStep L dt u
    let u₂ := (3 / 4 : ℝ) • u + (1 / 4 : ℝ) • forwardEulerStep L dt u₁
    tvdrk3Step L dt u = (1 / 3 : ℝ) • u + (2 / 3 : ℝ) • forwardEulerStep L dt u₂ := by
  dsimp only; rw [tvdrk3Step_eq_stages]
  have hu₂ : (3 / 4 : ℝ) • u + (1 / 4 : ℝ) • forwardEulerStep L dt (forwardEulerStep L dt u) =
      (3 / 4 : ℝ) • u + (1 / 4 : ℝ) • (u + dt • L u) + (dt / 4 : ℝ) • L (u + dt • L u) := by
    simp only [forwardEulerStep_apply]; module
  rw [hu₂, forwardEulerStep_apply]; module

/-- At step size `dt = 0`, `tvdrk3Step` is the identity map. -/
@[simp, grind =] theorem tvdrk3Step_zero
    (L : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : tvdrk3Step L 0 u = u := by
  rw [tvdrk3Step_eq_stages]; simp only [zero_smul, add_zero, zero_div, mul_zero]; module

/-- Constant-state preservation: if `L (fun _ ↦ c) = 0`, `tvdrk3Step L dt` fixes `fun _ ↦ c`. -/
theorem tvdrk3Step_const
    {L : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {c : ℝ} (hL : L (fun _ ↦ c) = 0) (dt : ℝ) : tvdrk3Step L dt (fun _ ↦ c) = fun _ ↦ c := by
  rw [tvdrk3Step_eq_forwardEuler]
  have hfe : forwardEulerStep L dt (fun _ ↦ c) = fun _ ↦ c := by
    rw [forwardEulerStep_apply, hL, smul_zero, add_zero]
  have h1 : (3 / 4 : ℝ) • (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) +
      (1 / 4 : ℝ) • (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) = fun _ ↦ c := by module
  have h2 : (1 / 3 : ℝ) • (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) +
      (2 / 3 : ℝ) • (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) = fun _ ↦ c := by module
  rw [hfe, hfe, h1, hfe, h2]

/-- TVDRK3 coupled with conservative Lax–Friedrichs WENO3 preserves constant states when `F` is
spatially constant (`0 < ε`). -/
theorem tvdrk3Step_neg_weno3LFDivOp_const {ε : ℝ} (hε : 0 < ε) (dx α : Fin d → ℝ)
    (c : ℝ) (fc : Fin d → ℝ) {F : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hF : ∀ k y, F k y c = fc k) (dt : ℝ) :
    tvdrk3Step (fun u x ↦ -weno3LFDivOp ε dx α F u x) dt (fun _ ↦ c) = fun _ ↦ c :=
  tvdrk3Step_const (funext fun x ↦ by simp [weno3LFDivOp_const hε dx α c fc hF x]) dt

/-- TVDRK3 coupled with upwind HJ-WENO3 advection preserves every constant state. -/
theorem tvdrk3Step_neg_hjWeno3AdvectionOp_const (ε : ℝ) (dx : Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) (c dt : ℝ) :
    tvdrk3Step (fun u x ↦ -hjWeno3AdvectionOp ε dx v u x) dt (fun _ ↦ c) = fun _ ↦ c :=
  tvdrk3Step_const (funext fun x ↦ by simp) dt

/-- Convex-functional strong stability of `tvdrk3Step` under `0 ≤ dt ≤ τ_FE`, bridging directly
to `shuOsherRK3_strong_stability`. -/
theorem tvdrk3Step_convex_stability
    {J : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {L : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {τ_FE dt : ℝ} (u : EuclideanSpace ℝ (Fin d) → ℝ) (hJ : ConvexOn ℝ Set.univ J)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ w : EuclideanSpace ℝ (Fin d) → ℝ,
      J (forwardEulerStep L τ w) ≤ J w)
    (hdt_nonneg : 0 ≤ dt) (hdt_le : dt ≤ τ_FE) : J (tvdrk3Step L dt u) ≤ J u :=
  (shuOsherRK3_strong_stability u hJ hFE hdt_nonneg hdt_le).2

/-- Convex-set invariance of `tvdrk3Step`: any convex set `S` preserved by forward Euler at step
size `dt` is preserved by `tvdrk3Step L dt`. -/
theorem tvdrk3Step_mem_convex
    {L : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {S : Set (EuclideanSpace ℝ (Fin d) → ℝ)} {dt : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hS : Convex ℝ S) (hFE : ∀ w ∈ S, forwardEulerStep L dt w ∈ S) (hu : u ∈ S) :
    tvdrk3Step L dt u ∈ S := by
  rw [tvdrk3Step_eq_forwardEuler]
  have hu₁' : forwardEulerStep L dt (forwardEulerStep L dt u) ∈ S := hFE _ (hFE u hu)
  have hu₂ : (3 / 4 : ℝ) • u + (1 / 4 : ℝ) • forwardEulerStep L dt (forwardEulerStep L dt u) ∈ S :=
    hS hu hu₁' (by norm_num) (by norm_num) (by norm_num)
  exact hS hu (hFE _ hu₂) (by norm_num) (by norm_num) (by norm_num)

/-- Pointwise `[a, b]`-invariance (discrete maximum principle) of `tvdrk3Step`: whenever forward
Euler at step size `dt` preserves `∀ x, w x ∈ Set.Icc a b`, so does `tvdrk3Step L dt`. -/
theorem tvdrk3Step_mem_Icc
    {L : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {dt a b : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hFE : ∀ w : EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ x, w x ∈ Set.Icc a b) → ∀ x, forwardEulerStep L dt w x ∈ Set.Icc a b)
    (hu : ∀ x, u x ∈ Set.Icc a b) (x : EuclideanSpace ℝ (Fin d)) :
    tvdrk3Step L dt u x ∈ Set.Icc a b :=
  tvdrk3Step_mem_convex (S := {w : EuclideanSpace ℝ (Fin d) → ℝ | ∀ y, w y ∈ Set.Icc a b})
    (fun _ hw₁ _ hw₂ _ _ hc₁ hc₂ hc y ↦ convex_Icc a b (hw₁ y) (hw₂ y) hc₁ hc₂ hc) hFE hu x

end Tvdrk3Bridge

/-! ### 5. Non-Oscillatory Discontinuity Witnesses -/
section Witnesses
/-- Non-oscillatory weight concentration near a unit step `(0, 0, 1)` at `ε = 1 / 100`: the smooth
left stencil receives weight `10201 / 10203 > 99 / 100`. -/
theorem weno3Weight0_step_gt : (99 / 100 : ℝ) < weno3Weight0 (1 / 100) 0 0 1 := by
  rw [weno3Weight0_def, weno3Alpha0_def, weno3Alpha1_def, weno3Beta0_def, weno3Beta1_def]; norm_num

/-- Mirror discontinuity witness `(1, 0, 0)` at `ε = 1 / 100`: the smooth right stencil receives
weight `20402 / 20403 > 99 / 100`. -/
theorem weno3Weight1_revStep_gt : (99 / 100 : ℝ) < weno3Weight1 (1 / 100) 1 0 0 := by
  rw [weno3Weight1_def, weno3Alpha0_def, weno3Alpha1_def, weno3Beta0_def, weno3Beta1_def]; norm_num

/-- Strict separation witness: near `(0, 0, 1)` at `ε = 1 / 100`, nonlinear WENO3 reconstruction
(`1 / 10203`) strictly differs from the ideal linear stencil (`1 / 3`). -/
theorem weno3ReconPos_step_ne_linear : weno3ReconPos (1 / 100) 0 0 1 ≠ weno3LinearPos 0 0 1 := by
  rw [weno3ReconPos_def, weno3LinearPos_def, weno3Weight0_def, weno3Weight1_def,
    weno3Alpha0_def, weno3Alpha1_def, weno3Beta0_def, weno3Beta1_def]; norm_num
end Witnesses

end NumericalAnalysis
