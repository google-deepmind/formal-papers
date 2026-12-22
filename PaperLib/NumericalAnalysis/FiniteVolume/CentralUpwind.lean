module

public import PaperLib.NumericalAnalysis.FiniteVolume.RiemannSolver
public import PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Module

/-!
# Generalized Minmod Reconstruction, Characteristic Limiting, and Central-Upwind Fluxes

Reusable high-resolution finite-volume infrastructure directly on `ℝ`, `ℤ → ℝ`, and `Fin m → ℝ`
(zero proxy structs):

1. **Three-argument `minmod3` limiter**:
   `minmod3 a b c = minmod (minmod a b) c`, piecewise sign-matching characterization
   (`minmod3_eq_ite`), symmetries (`minmod3_comm_left`, `minmod3_comm_right`), idempotence, zeros,
   oddness, positive homogeneity, contraction bounds (`abs_minmod3_le`, `abs_minmod3_le_left`,
   `abs_minmod3_le_mid`, `abs_minmod3_le_right`), sign/one-sided bounds, and concrete witnesses.
2. **Generalized $\theta$-minmod slope and MUSCL reconstruction**
: `genMinmodSlope`,
   `genMinmodInterp`, `genMusclLeftPlus`, `genMusclRightMinus`, reduction at $\theta = 1$ to
   `minmodSlope` / `musclLeftPlus` / `musclRightMinus`, cell-edge evaluation, exact cell-integral
   conservation (`intervalIntegral_genMinmodInterp_cell`), constant/affine exactness
   ($1 \le \theta$), extremum clipping, invariant-interval bounds for $0 \le \theta \le 2$
   (`genMusclLeftPlus_mem_Icc`, `genMusclRightMinus_mem_Icc`), nonnegativity preservation, and the
   sharpness counterexample for $\theta > 2$ (`exists_genMusclRightMinus_gt_max_of_two_lt`).
3. **Componentwise and local-characteristic reconstruction on `Fin m → ℝ`**
: `piMinmod`, `piGenMinmodSlope`,
   `piGenMusclLeftPlus`, `piGenMusclRightMinus`, `charMusclLeftPlus`, `charMusclRightMinus`,
   midpoint conservation (`charMuscl_midpoint_eq`), and exactness on constant and affine vector
   states (`charMuscl_const`, `charMuscl_affine`).
4. **Kurganov–Lin (2007) central-upwind numerical flux and SSP-RK3 semi-discrete conservation**
: built-in anti-diffusion
   `cuAntiDiffusion`, central-upwind flux `cuFlux`, semi-discrete finite-volume right-hand side
   `cuSemiDiscreteRhs`, HLL decomposition `cuFlux_eq_hllStarFlux_sub`, consistency `cuFlux_self`,
   sonic-boundary limits (`cuFlux_zero_left`, `cuFlux_zero_right`), exact reflection anti-symmetry
   (`cuFlux_reverse`), half-jump anti-diffusion bound (`abs_cuAntiDiffusion_le_half`), discrete
   conservation (`sum_Icc_cuSemiDiscreteRhs`, `sum_Icc_cuSemiDiscreteRhs_eq_zero_of_flux_eq`), and
   3-stage SSP-RK3 semi-discrete mass conservation (`shuOsherRK3_cuSemiDiscrete_sum_eq`).

## Main declarations

- `NumericalAnalysis.FiniteVolume`: `minmod3`, `minmod3_def`, `minmod3_eq_ite`,
  `minmod3_comm_left`, `minmod3_comm_right`, `minmod3_self`, `minmod3_zero_left`,
  `minmod3_zero_mid`, `minmod3_zero_right`, `minmod3_neg`, `minmod3_mul_of_nonneg`,
  `minmod3_div_of_pos`, `abs_minmod3_le`, `abs_minmod3_le_left`, `abs_minmod3_le_mid`,
  `abs_minmod3_le_right`, `minmod3_nonneg_of_nonneg`, `minmod3_nonpos_of_nonpos`,
  `minmod3_le_left_of_nonneg`, `minmod3_le_right_of_nonneg`, `left_le_minmod3_of_nonpos`,
  `right_le_minmod3_of_nonpos`, `minmod3_one_two_three`, `minmod3_one_neg_one_two`,
  `genMinmodSlope`, `genMinmodInterp`, `genMusclLeftPlus`, `genMusclRightMinus`,
  `dx_mul_genMinmodSlope`, `genMinmodSlope_one_eq_minmodSlope`,
  `genMusclLeftPlus_one_eq_musclLeftPlus`, `genMusclRightMinus_one_eq_musclRightMinus`,
  `genMinmodInterp_cellLeftEdge`, `genMinmodInterp_cellRightEdge`,
  `genMusclLeftPlus_add_genMusclRightMinus_div_two`, `intervalIntegral_genMinmodInterp_cell`,
  `genMinmodSlope_const`, `genMinmodInterp_const`, `genMusclLeftPlus_const`,
  `genMusclRightMinus_const`, `genMinmodSlope_affine`, `genMinmodInterp_affine`,
  `genMusclLeftPlus_affine`, `genMusclRightMinus_affine`, `genMinmodSlope_eq_zero_of_extremum`,
  `genMusclLeftPlus_eq_of_extremum`, `genMusclRightMinus_eq_of_extremum`,
  `genMusclLeftPlus_mem_Icc`, `genMusclRightMinus_mem_Icc`, `genMusclLeftPlus_nonneg`,
  `genMusclRightMinus_nonneg`, `exists_genMusclRightMinus_gt_max_of_two_lt`, `piMinmod`,
  `piGenMinmodSlope`, `piGenMusclLeftPlus`, `piGenMusclRightMinus`, `charMusclLeftPlus`,
  `charMusclRightMinus`, `charMuscl_midpoint_eq`, `charMuscl_const`, `charMuscl_affine`,
  `cuAntiDiffusion`, `cuFlux`, `cuSemiDiscreteRhs`, `cuFlux_eq_hllStarFlux_sub`, `cuFlux_self`,
  `cuFlux_zero_left`, `cuFlux_zero_right`, `cuFlux_reverse`, `abs_cuAntiDiffusion_le_half`,
  `sum_Icc_cuSemiDiscreteRhs`, `sum_Icc_cuSemiDiscreteRhs_eq_zero_of_flux_eq`,
  `shuOsherRK3_cuSemiDiscrete_sum_eq`.

## References

* Shaoshuai Chu, Alexander Kurganov, Saeed Mohammadian, Zuduo Zheng, *Central-Upwind Scheme for
  the Phase-Transition Traffic Flow Model*, arXiv:2504.12153 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace NumericalAnalysis.FiniteVolume

/-! ### 1. Three-Argument Minmod Limiter -/

section Minmod3

/-- Three-argument `minmod` slope limiter $\mathrm{minmod3}(a, b, c) :=
\mathrm{minmod}(\mathrm{minmod}(a, b), c)$: returns the smallest-magnitude argument when $a, b, c$
share strict sign, and $0$ otherwise. -/
noncomputable def minmod3 (a b c : ℝ) : ℝ := minmod (minmod a b) c

theorem minmod3_def (a b c : ℝ) : minmod3 a b c = minmod (minmod a b) c := rfl

/-- Piecewise sign-matching characterization of `minmod3`. -/
theorem minmod3_eq_ite (a b c : ℝ) :
    minmod3 a b c =
      if 0 < a ∧ 0 < b ∧ 0 < c then min a (min b c)
      else if a < 0 ∧ b < 0 ∧ c < 0 then max a (max b c)
      else 0 := by
  rw [minmod3_def, minmod_def, minmod_def]
  split_ifs <;> first | exact min_assoc a b c | exact max_assoc a b c | rfl | grind

/-- Symmetry of `minmod3` in its first two arguments. -/
theorem minmod3_comm_left (a b c : ℝ) : minmod3 a b c = minmod3 b a c := by
  rw [minmod3_def, minmod3_def, minmod_comm a b]

/-- Symmetry of `minmod3` in its last two arguments. -/
theorem minmod3_comm_right (a b c : ℝ) : minmod3 a b c = minmod3 a c b := by
  rw [minmod3_eq_ite, minmod3_eq_ite]
  by_cases hp : 0 < a ∧ 0 < b ∧ 0 < c
  · simp [hp.1, hp.2.1, hp.2.2, min_comm b c]
  · by_cases hn : a < 0 ∧ b < 0 ∧ c < 0
    · simp [hn.1, hn.2.1, hn.2.2, not_lt.mpr hn.1.le, max_comm b c]
    · have hp' : ¬ (0 < a ∧ 0 < c ∧ 0 < b) := fun h ↦ hp ⟨h.1, h.2.2, h.2.1⟩
      have hn' : ¬ (a < 0 ∧ c < 0 ∧ b < 0) := fun h ↦ hn ⟨h.1, h.2.2, h.2.1⟩
      simp [hp, hp', hn, hn']

@[simp, grind =] theorem minmod3_self (a : ℝ) : minmod3 a a a = a := by simp [minmod3_def]

@[simp, grind =] theorem minmod3_zero_left (b c : ℝ) : minmod3 0 b c = 0 := by simp [minmod3_def]

@[simp, grind =] theorem minmod3_zero_mid (a c : ℝ) : minmod3 a 0 c = 0 := by simp [minmod3_def]

@[simp, grind =] theorem minmod3_zero_right (a b : ℝ) : minmod3 a b 0 = 0 := by simp [minmod3_def]

/-- Oddness: $\mathrm{minmod3}(-a, -b, -c) = -\mathrm{minmod3}(a, b, c)$. -/
theorem minmod3_neg (a b c : ℝ) : minmod3 (-a) (-b) (-c) = -minmod3 a b c := by
  rw [minmod3_def, minmod3_def, minmod_neg, minmod_neg]

/-- Positive homogeneity: $\mathrm{minmod3}(d a, d b, d c) = d\,\mathrm{minmod3}(a, b, c)$ for
$d \ge 0$. -/
theorem minmod3_mul_of_nonneg {d : ℝ} (hd : 0 ≤ d) (a b c : ℝ) :
    minmod3 (d * a) (d * b) (d * c) = d * minmod3 a b c := by
  rw [minmod3_def, minmod3_def, minmod_mul_of_nonneg hd, minmod_mul_of_nonneg hd]

/-- Positive scaling under division: $\mathrm{minmod3}(a/d, b/d, c/d) =
\mathrm{minmod3}(a, b, c)/d$ for $d > 0$. -/
theorem minmod3_div_of_pos {d : ℝ} (hd : 0 < d) (a b c : ℝ) :
    minmod3 (a / d) (b / d) (c / d) = minmod3 a b c / d := by
  rw [minmod3_def, minmod3_def, minmod_div_of_pos hd, minmod_div_of_pos hd]

/-- Joint contraction bound: $|\mathrm{minmod3}(a, b, c)| \le \min(|a|, \min(|b|, |c|))$. -/
theorem abs_minmod3_le (a b c : ℝ) : |minmod3 a b c| ≤ min |a| (min |b| |c|) := by
  rw [minmod3_def, ← min_assoc]
  exact (abs_minmod_le_min (minmod a b) c).trans (min_le_min (abs_minmod_le_min a b) le_rfl)

/-- Componentwise contraction bounds for `minmod3`. -/
theorem abs_minmod3_le_left (a b c : ℝ) : |minmod3 a b c| ≤ |a| :=
  (abs_minmod3_le a b c).trans (min_le_left _ _)

theorem abs_minmod3_le_mid (a b c : ℝ) : |minmod3 a b c| ≤ |b| :=
  (abs_minmod3_le a b c).trans ((min_le_right _ _).trans (min_le_left _ _))

theorem abs_minmod3_le_right (a b c : ℝ) : |minmod3 a b c| ≤ |c| :=
  (abs_minmod3_le a b c).trans ((min_le_right _ _).trans (min_le_right _ _))

/-- Sign preservation and one-sided bounds for `minmod3`. -/
theorem minmod3_nonneg_of_nonneg {a b c : ℝ} (ha : 0 ≤ a) : 0 ≤ minmod3 a b c := by
  rw [minmod3_def]; exact minmod_nonneg_of_nonneg (minmod_nonneg_of_nonneg ha)

theorem minmod3_nonpos_of_nonpos {a b c : ℝ} (ha : a ≤ 0) : minmod3 a b c ≤ 0 := by
  rw [minmod3_def]; exact minmod_nonpos_of_nonpos (minmod_nonpos_of_nonpos ha)

theorem minmod3_le_left_of_nonneg {a b c : ℝ} (ha : 0 ≤ a) : minmod3 a b c ≤ a := by
  rw [minmod3_def]
  exact (minmod_le_left_of_nonneg (minmod_nonneg_of_nonneg ha)).trans (minmod_le_left_of_nonneg ha)

theorem minmod3_le_right_of_nonneg {a b c : ℝ} (hc : 0 ≤ c) : minmod3 a b c ≤ c := by
  rw [minmod3_comm_right, minmod3_comm_left]; exact minmod3_le_left_of_nonneg hc

theorem left_le_minmod3_of_nonpos {a b c : ℝ} (ha : a ≤ 0) : a ≤ minmod3 a b c := by
  rw [minmod3_def]
  exact (minmod_ge_left_of_nonpos ha).trans (minmod_ge_left_of_nonpos (minmod_nonpos_of_nonpos ha))

theorem right_le_minmod3_of_nonpos {a b c : ℝ} (hc : c ≤ 0) : c ≤ minmod3 a b c := by
  rw [minmod3_comm_right, minmod3_comm_left]; exact left_le_minmod3_of_nonpos hc

/-- Concrete witnesses for `minmod3`: active positive selection and sign-mismatch clipping. -/
theorem minmod3_one_two_three : minmod3 1 2 3 = 1 := by rw [minmod3_eq_ite]; norm_num

theorem minmod3_one_neg_one_two : minmod3 1 (-1) 2 = 0 := by rw [minmod3_eq_ite]; norm_num
end Minmod3
/-! ### 2. Generalized $\theta$-Minmod Slope and MUSCL Reconstruction -/
section GeneralizedMinmod

private lemma minmod3_mid_avg (a b : ℝ) : minmod3 a ((a + b) / 2) b = minmod a b := by
  rw [minmod3_eq_ite, minmod_def]
  split_ifs <;> try rfl
  · rw [← min_assoc, min_comm a ((a + b) / 2), min_assoc]
    exact min_eq_right (by rcases le_total a b with h | h <;> simp [h] <;> linarith)
  all_goals first
    | (rw [← max_assoc, max_comm a ((a + b) / 2), max_assoc]
       exact max_eq_right (by rcases le_total a b with h | h <;> simp [h] <;> linarith))
    | grind

private lemma minmod3_mul_self_mul {θ : ℝ} (hθ : 1 ≤ θ) (s : ℝ) :
    minmod3 (θ * s) s (θ * s) = s := by
  have hθpos : 0 < θ := lt_of_lt_of_le zero_lt_one hθ
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hθs : θ * s ≤ s := by nlinarith
    have hneg : θ * s < 0 := mul_neg_of_pos_of_neg hθpos hs
    rw [minmod3_eq_ite]; split_ifs with hp hn
    · exfalso; linarith [hp.2.1]
    · rw [max_eq_left hθs, max_eq_right hθs]
    · exact absurd ⟨hneg, hs, hneg⟩ hn
  · simp
  · have hθs : s ≤ θ * s := le_mul_of_one_le_left hs.le hθ
    have hpos : 0 < θ * s := mul_pos hθpos hs
    rw [minmod3_eq_ite]; split_ifs with hp hn
    · rw [min_eq_left hθs, min_eq_right hθs]
    · exfalso; linarith [hn.2.1]
    · exact absurd ⟨hpos, hs, hpos⟩ hp

private lemma minmod3_eq_zero_of_mul_nonpos {θ a b c : ℝ} (hθ : 0 ≤ θ) (h : a * c ≤ 0) :
    minmod3 (θ * a) b (θ * c) = 0 := by
  rw [minmod3_comm_right, minmod3_def]
  have hac : (θ * a) * (θ * c) ≤ 0 := by
    rw [show (θ * a) * (θ * c) = (θ * θ) * (a * c) by ring]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hθ hθ) h
  rw [minmod_eq_zero_of_mul_nonpos hac, minmod_zero_left]

/-- Generalized $\theta$-minmod cell-centered slope on uniform grid spacing `dx`:
$\mathrm{minmod3}\bigl(\theta (u_C - u_L)/\Delta x,\, (u_R - u_L)/(2\,\Delta x),\,
\theta (u_R - u_C)/\Delta x\bigr)$. -/
noncomputable def genMinmodSlope (θ dx uL uC uR : ℝ) : ℝ :=
  minmod3 (θ * ((uC - uL) / dx)) ((uR - uL) / (2 * dx)) (θ * ((uR - uC) / dx))

/-- Piecewise-linear generalized minmod cell interpolant centered at `xC`. -/
noncomputable def genMinmodInterp (θ dx uL uC uR xC x : ℝ) : ℝ :=
  uC + genMinmodSlope θ dx uL uC uR * (x - xC)

/-- Generalized $\theta$-minmod MUSCL left-edge reconstruction ($i - 1/2^+$). -/
noncomputable def genMusclLeftPlus (θ uL uC uR : ℝ) : ℝ :=
  uC - (1 / 2 : ℝ) * minmod3 (θ * (uC - uL)) ((uR - uL) / 2) (θ * (uR - uC))

/-- Generalized $\theta$-minmod MUSCL right-edge reconstruction ($i + 1/2^-$). -/
noncomputable def genMusclRightMinus (θ uL uC uR : ℝ) : ℝ :=
  uC + (1 / 2 : ℝ) * minmod3 (θ * (uC - uL)) ((uR - uL) / 2) (θ * (uR - uC))

theorem genMinmodSlope_def (θ dx uL uC uR : ℝ) :
    genMinmodSlope θ dx uL uC uR =
      minmod3 (θ * ((uC - uL) / dx)) ((uR - uL) / (2 * dx)) (θ * ((uR - uC) / dx)) := rfl

theorem genMinmodInterp_def (θ dx uL uC uR xC x : ℝ) :
    genMinmodInterp θ dx uL uC uR xC x =
      uC + genMinmodSlope θ dx uL uC uR * (x - xC) := rfl

theorem genMusclLeftPlus_def (θ uL uC uR : ℝ) :
    genMusclLeftPlus θ uL uC uR =
      uC - (1 / 2 : ℝ) * minmod3 (θ * (uC - uL)) ((uR - uL) / 2) (θ * (uR - uC)) := rfl

theorem genMusclRightMinus_def (θ uL uC uR : ℝ) :
    genMusclRightMinus θ uL uC uR =
      uC + (1 / 2 : ℝ) * minmod3 (θ * (uC - uL)) ((uR - uL) / 2) (θ * (uR - uC)) := rfl

/-- Scaling `genMinmodSlope` by $\Delta x > 0$ clears the grid denominator. -/
theorem dx_mul_genMinmodSlope {dx : ℝ} (hdx : 0 < dx) (θ uL uC uR : ℝ) :
    dx * genMinmodSlope θ dx uL uC uR =
      minmod3 (θ * (uC - uL)) ((uR - uL) / 2) (θ * (uR - uC)) := by
  rw [genMinmodSlope_def,
    show θ * ((uC - uL) / dx) = (θ * (uC - uL)) / dx by ring,
    show (uR - uL) / (2 * dx) = ((uR - uL) / 2) / dx by ring,
    show θ * ((uR - uC) / dx) = (θ * (uR - uC)) / dx by ring,
    minmod3_div_of_pos hdx, mul_div_cancel₀ _ hdx.ne']

/-- Reduction at $\theta = 1$ to `minmodSlope` (for $\Delta x > 0$), `musclLeftPlus`, and
`musclRightMinus`. -/
theorem genMinmodSlope_one_eq_minmodSlope {dx : ℝ} (hdx : 0 < dx) (uL uC uR : ℝ) :
    genMinmodSlope 1 dx uL uC uR = minmodSlope dx uL uC uR := by
  apply mul_left_cancel₀ hdx.ne'
  rw [dx_mul_genMinmodSlope hdx, dx_mul_minmodSlope hdx, one_mul, one_mul,
    show (uR - uL) / 2 = ((uC - uL) + (uR - uC)) / 2 by ring, minmod3_mid_avg]

theorem genMusclLeftPlus_one_eq_musclLeftPlus (uL uC uR : ℝ) :
    genMusclLeftPlus 1 uL uC uR = musclLeftPlus uL uC uR := by
  rw [genMusclLeftPlus_def, musclLeftPlus_def, one_mul, one_mul,
    show (uR - uL) / 2 = ((uC - uL) + (uR - uC)) / 2 by ring, minmod3_mid_avg]

theorem genMusclRightMinus_one_eq_musclRightMinus (uL uC uR : ℝ) :
    genMusclRightMinus 1 uL uC uR = musclRightMinus uL uC uR := by
  rw [genMusclRightMinus_def, musclRightMinus_def, one_mul, one_mul,
    show (uR - uL) / 2 = ((uC - uL) + (uR - uC)) / 2 by ring, minmod3_mid_avg]

/-- Evaluating `genMinmodInterp` at cell edges $x_{j \mp 1/2}$ recovers `genMusclLeftPlus` and
`genMusclRightMinus` for $\Delta x > 0$. -/
theorem genMinmodInterp_cellLeftEdge {dx : ℝ} (hdx : 0 < dx) (θ uL uC uR : ℝ) (j : ℤ) :
    genMinmodInterp θ dx uL uC uR (cellCenter dx j) (cellLeftEdge dx j) =
      genMusclLeftPlus θ uL uC uR := by
  rw [genMinmodInterp_def, cellLeftEdge_def, cellCenter_def, genMusclLeftPlus_def,
    show ((j : ℝ) - 1 / 2) * dx - (j : ℝ) * dx = -(1 / 2 : ℝ) * dx by ring,
    show genMinmodSlope θ dx uL uC uR * (-(1 / 2 : ℝ) * dx) =
      -(1 / 2 : ℝ) * (dx * genMinmodSlope θ dx uL uC uR) by ring,
    dx_mul_genMinmodSlope hdx]
  ring

theorem genMinmodInterp_cellRightEdge {dx : ℝ} (hdx : 0 < dx) (θ uL uC uR : ℝ) (j : ℤ) :
    genMinmodInterp θ dx uL uC uR (cellCenter dx j) (cellRightEdge dx j) =
      genMusclRightMinus θ uL uC uR := by
  rw [genMinmodInterp_def, cellRightEdge_def, cellCenter_def, genMusclRightMinus_def,
    show ((j : ℝ) + 1 / 2) * dx - (j : ℝ) * dx = (1 / 2 : ℝ) * dx by ring,
    show genMinmodSlope θ dx uL uC uR * ((1 / 2 : ℝ) * dx) =
      (1 / 2 : ℝ) * (dx * genMinmodSlope θ dx uL uC uR) by ring,
    dx_mul_genMinmodSlope hdx]

/-- Midpoint cell-average conservation of generalized MUSCL edge values. -/
theorem genMusclLeftPlus_add_genMusclRightMinus_div_two (θ uL uC uR : ℝ) :
    (genMusclLeftPlus θ uL uC uR + genMusclRightMinus θ uL uC uR) / 2 = uC := by
  rw [genMusclLeftPlus_def, genMusclRightMinus_def]; ring

/-- Exact cell-integral conservation of `genMinmodInterp` over $[x_{j - 1/2}, x_{j + 1/2}]$ for
$\Delta x > 0$. -/
theorem intervalIntegral_genMinmodInterp_cell {dx : ℝ} (hdx : 0 < dx)
    (θ uL uC uR : ℝ) (j : ℤ) :
    (∫ x in cellLeftEdge dx j..cellRightEdge dx j,
        genMinmodInterp θ dx uL uC uR (cellCenter dx j) x) = dx * uC := by
  let s : ℝ := genMinmodSlope θ dx uL uC uR
  let xC : ℝ := cellCenter dx j
  let F : ℝ → ℝ := fun x ↦ uC * x + s * (x - xC) ^ 2 / 2
  have hcont : Continuous (fun x ↦ genMinmodInterp θ dx uL uC uR xC x) := by
    simp_rw [genMinmodInterp_def]; fun_prop
  have hd : ∀ x ∈ Set.uIcc (cellLeftEdge dx j) (cellRightEdge dx j),
      HasDerivAt F (genMinmodInterp θ dx uL uC uR xC x) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ uC * t) uC x := by
      simpa using (hasDerivAt_id x).const_mul uC
    have h2 : HasDerivAt (fun t : ℝ ↦ s * (t - xC) ^ 2 / 2) (s * (x - xC)) x :=
      (((((hasDerivAt_id x).sub_const xC).pow 2).const_mul s).div_const 2).congr_deriv
        (by dsimp; ring)
    exact (h1.add h2).congr_deriv (by simp [genMinmodInterp_def, s, xC])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
  have hwidth : cellRightEdge dx j - cellLeftEdge dx j = dx := cellRightEdge_sub_cellLeftEdge dx j
  have hmid : (cellLeftEdge dx j + cellRightEdge dx j) / 2 = xC :=
    (cellCenter_eq_midpoint dx j).symm
  have hsq_eq : (cellRightEdge dx j - xC) ^ 2 = (cellLeftEdge dx j - xC) ^ 2 := by
    have hsum : (cellRightEdge dx j - xC) + (cellLeftEdge dx j - xC) = 0 := by linarith
    nlinarith
  dsimp only [F]
  rw [show uC * cellRightEdge dx j + s * (cellRightEdge dx j - xC) ^ 2 / 2 -
      (uC * cellLeftEdge dx j + s * (cellLeftEdge dx j - xC) ^ 2 / 2) =
      uC * (cellRightEdge dx j - cellLeftEdge dx j) +
        s * ((cellRightEdge dx j - xC) ^ 2 - (cellLeftEdge dx j - xC) ^ 2) / 2 by ring,
    hwidth, hsq_eq, sub_self, mul_zero, zero_div, add_zero, mul_comm]

@[simp, grind =] theorem genMinmodSlope_const (θ dx u : ℝ) :
    genMinmodSlope θ dx u u u = 0 := by simp [genMinmodSlope_def]

@[simp, grind =] theorem genMinmodInterp_const (θ dx u xC x : ℝ) :
    genMinmodInterp θ dx u u u xC x = u := by simp [genMinmodInterp_def]

@[simp, grind =] theorem genMusclLeftPlus_const (θ u : ℝ) :
    genMusclLeftPlus θ u u u = u := by simp [genMusclLeftPlus_def]

@[simp, grind =] theorem genMusclRightMinus_const (θ u : ℝ) :
    genMusclRightMinus θ u u u = u := by simp [genMusclRightMinus_def]

/-- Exactness on affine states for $1 \le \theta$ (and $\Delta x > 0$ for slope/interpolant). -/
theorem genMinmodSlope_affine {θ dx : ℝ} (hθ : 1 ≤ θ) (hdx : 0 < dx) (a s : ℝ) :
    genMinmodSlope θ dx (a - s * dx) a (a + s * dx) = s := by
  apply mul_left_cancel₀ hdx.ne'
  rw [dx_mul_genMinmodSlope hdx, show a - (a - s * dx) = s * dx by ring,
    show (a + s * dx - (a - s * dx)) / 2 = s * dx by ring,
    show a + s * dx - a = s * dx by ring, minmod3_mul_self_mul hθ, mul_comm]

theorem genMinmodInterp_affine {θ dx : ℝ} (hθ : 1 ≤ θ) (hdx : 0 < dx) (a s xC x : ℝ) :
    genMinmodInterp θ dx (a - s * dx) a (a + s * dx) xC x = a + s * (x - xC) := by
  rw [genMinmodInterp_def, genMinmodSlope_affine hθ hdx]

theorem genMusclLeftPlus_affine {θ : ℝ} (hθ : 1 ≤ θ) (a s : ℝ) :
    genMusclLeftPlus θ (a - s) a (a + s) = a - (1 / 2 : ℝ) * s := by
  rw [genMusclLeftPlus_def, show a - (a - s) = s by ring,
    show (a + s - (a - s)) / 2 = s by ring, show a + s - a = s by ring, minmod3_mul_self_mul hθ]

theorem genMusclRightMinus_affine {θ : ℝ} (hθ : 1 ≤ θ) (a s : ℝ) :
    genMusclRightMinus θ (a - s) a (a + s) = a + (1 / 2 : ℝ) * s := by
  rw [genMusclRightMinus_def, show a - (a - s) = s by ring,
    show (a + s - (a - s)) / 2 = s by ring, show a + s - a = s by ring, minmod3_mul_self_mul hθ]

/-- Extremum clipping for $\theta \ge 0$: at any local extremum $(u_C - u_L)(u_R - u_C) \le 0$,
the limited slope vanishes and both edge values reduce to $u_C$. -/
theorem genMinmodSlope_eq_zero_of_extremum {θ : ℝ} (hθ : 0 ≤ θ) (dx : ℝ) {uL uC uR : ℝ}
    (hext : (uC - uL) * (uR - uC) ≤ 0) : genMinmodSlope θ dx uL uC uR = 0 := by
  rw [genMinmodSlope_def]; apply minmod3_eq_zero_of_mul_nonpos hθ
  rw [div_mul_div_comm, ← sq]; exact div_nonpos_of_nonpos_of_nonneg hext (sq_nonneg dx)

theorem genMusclLeftPlus_eq_of_extremum {θ : ℝ} (hθ : 0 ≤ θ) {uL uC uR : ℝ}
    (hext : (uC - uL) * (uR - uC) ≤ 0) : genMusclLeftPlus θ uL uC uR = uC := by
  rw [genMusclLeftPlus_def, minmod3_eq_zero_of_mul_nonpos hθ hext, mul_zero, sub_zero]

theorem genMusclRightMinus_eq_of_extremum {θ : ℝ} (hθ : 0 ≤ θ) {uL uC uR : ℝ}
    (hext : (uC - uL) * (uR - uC) ≤ 0) : genMusclRightMinus θ uL uC uR = uC := by
  rw [genMusclRightMinus_def, minmod3_eq_zero_of_mul_nonpos hθ hext, mul_zero, add_zero]

/-- Invariant-interval bound for `genMusclLeftPlus`: for $0 \le \theta \le 2$, the left edge
value lies in $[\min(u_L, u_C), \max(u_L, u_C)]$. -/
theorem genMusclLeftPlus_mem_Icc {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) (uL uC uR : ℝ) :
    genMusclLeftPlus θ uL uC uR ∈ Set.Icc (min uL uC) (max uL uC) := by
  rw [genMusclLeftPlus_def, Set.mem_Icc]
  rcases le_total uL uC with hle | hle
  · have hd0 : 0 ≤ θ * (uC - uL) := mul_nonneg hθ0 (sub_nonneg.mpr hle)
    have hlo : minmod3 (θ * (uC - uL)) ((uR - uL) / 2) (θ * (uR - uC)) ≤ 2 * (uC - uL) :=
      (minmod3_le_left_of_nonneg hd0).trans (mul_le_mul_of_nonneg_right hθ2 (sub_nonneg.mpr hle))
    have hhi : 0 ≤ minmod3 (θ * (uC - uL)) ((uR - uL) / 2) (θ * (uR - uC)) :=
      minmod3_nonneg_of_nonneg hd0
    exact ⟨le_trans (min_le_left _ _) (by linarith), le_trans (by linarith) (le_max_right _ _)⟩
  · have hd0 : θ * (uC - uL) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ0 (sub_nonpos.mpr hle)
    have hhi : 2 * (uC - uL) ≤ minmod3 (θ * (uC - uL)) ((uR - uL) / 2) (θ * (uR - uC)) :=
      (mul_le_mul_of_nonpos_right hθ2 (sub_nonpos.mpr hle)).trans
        (left_le_minmod3_of_nonpos hd0)
    have hlo : minmod3 (θ * (uC - uL)) ((uR - uL) / 2) (θ * (uR - uC)) ≤ 0 :=
      minmod3_nonpos_of_nonpos hd0
    exact ⟨le_trans (min_le_right _ _) (by linarith), le_trans (by linarith) (le_max_left _ _)⟩

/-- Invariant-interval bound for `genMusclRightMinus`: for $0 \le \theta \le 2$, the right edge
value lies in $[\min(u_C, u_R), \max(u_C, u_R)]$. -/
theorem genMusclRightMinus_mem_Icc {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) (uL uC uR : ℝ) :
    genMusclRightMinus θ uL uC uR ∈ Set.Icc (min uC uR) (max uC uR) := by
  rw [genMusclRightMinus_def, Set.mem_Icc]
  rcases le_total uC uR with hle | hle
  · have hd0 : 0 ≤ θ * (uR - uC) := mul_nonneg hθ0 (sub_nonneg.mpr hle)
    have hhi : minmod3 (θ * (uC - uL)) ((uR - uL) / 2) (θ * (uR - uC)) ≤ 2 * (uR - uC) :=
      (minmod3_le_right_of_nonneg hd0).trans
        (mul_le_mul_of_nonneg_right hθ2 (sub_nonneg.mpr hle))
    have hlo : 0 ≤ minmod3 (θ * (uC - uL)) ((uR - uL) / 2) (θ * (uR - uC)) := by
      rw [minmod3_comm_right, minmod3_comm_left]; exact minmod3_nonneg_of_nonneg hd0
    exact ⟨le_trans (min_le_left _ _) (by linarith), le_trans (by linarith) (le_max_right _ _)⟩
  · have hd0 : θ * (uR - uC) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ0 (sub_nonpos.mpr hle)
    have hlo : 2 * (uR - uC) ≤ minmod3 (θ * (uC - uL)) ((uR - uL) / 2) (θ * (uR - uC)) :=
      (mul_le_mul_of_nonpos_right hθ2 (sub_nonpos.mpr hle)).trans (right_le_minmod3_of_nonpos hd0)
    have hhi : minmod3 (θ * (uC - uL)) ((uR - uL) / 2) (θ * (uR - uC)) ≤ 0 := by
      rw [minmod3_comm_right, minmod3_comm_left]; exact minmod3_nonpos_of_nonpos hd0
    exact ⟨le_trans (min_le_right _ _) (by linarith), le_trans (by linarith) (le_max_left _ _)⟩

/-- Nonnegativity preservation for `genMusclLeftPlus` and `genMusclRightMinus` when
$0 \le \theta \le 2$. -/
theorem genMusclLeftPlus_nonneg {θ uL uC : ℝ} (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2)
    (huL : 0 ≤ uL) (huC : 0 ≤ uC) (uR : ℝ) : 0 ≤ genMusclLeftPlus θ uL uC uR :=
  le_trans (le_min huL huC) (genMusclLeftPlus_mem_Icc hθ0 hθ2 uL uC uR).1

theorem genMusclRightMinus_nonneg {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) (uL : ℝ)
    {uC uR : ℝ} (huC : 0 ≤ uC) (huR : 0 ≤ uR) : 0 ≤ genMusclRightMinus θ uL uC uR :=
  le_trans (le_min huC huR) (genMusclRightMinus_mem_Icc hθ0 hθ2 uL uC uR).1

/-- Sharpness of $\theta \le 2$: for every $\theta > 2$, there exist cell averages $(u_L, u_C, u_R)$
such that `genMusclRightMinus θ uL uC uR` strictly exceeds $\max(u_L, u_C, u_R)$. -/
theorem exists_genMusclRightMinus_gt_max_of_two_lt {θ : ℝ} (hθ : 2 < θ) :
    ∃ uL uC uR : ℝ, max uL (max uC uR) < genMusclRightMinus θ uL uC uR := by
  refine ⟨-(2 * θ), 0, 1, ?_⟩
  have hθ0 : 0 < θ := by linarith
  have h1 : θ ≤ θ * (0 - -(2 * θ)) := by nlinarith
  have h2 : θ ≤ (1 - -(2 * θ)) / 2 := by linarith
  have hmin1 : min ((1 - -(2 * θ)) / 2) (θ * (1 - 0)) = θ := by
    rw [sub_zero, mul_one]; exact min_eq_right h2
  have hmin2 : min (θ * (0 - -(2 * θ))) θ = θ := min_eq_right (by simpa using h1)
  have hpos1 : 0 < θ * (0 - -(2 * θ)) := by nlinarith
  have hpos2 : 0 < (1 - -(2 * θ)) / 2 := by linarith
  have hpos3 : 0 < θ * (1 - 0) := by linarith
  have hmax : max (-(2 * θ)) (max (0 : ℝ) 1) = 1 := by
    rw [max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]; exact max_eq_right (by linarith)
  rw [genMusclRightMinus_def, minmod3_eq_ite]
  simp only [hpos1, hpos2, hpos3, and_self, ↓reduceIte, hmin1, hmin2, hmax]
  linarith

end GeneralizedMinmod
/-! ### 3. Componentwise and Local-Characteristic Reconstruction on `Fin m → ℝ` -/
section CharacteristicReconstruction
open Matrix

/-- Componentwise two-argument `minmod` limiter on `Fin m → ℝ`. -/
noncomputable def piMinmod {m : ℕ} (a b : Fin m → ℝ) : Fin m → ℝ :=
  fun k ↦ minmod (a k) (b k)

theorem piMinmod_def {m : ℕ} (a b : Fin m → ℝ) :
    piMinmod a b = fun k ↦ minmod (a k) (b k) := rfl

@[simp, grind =] theorem piMinmod_apply {m : ℕ} (a b : Fin m → ℝ) (k : Fin m) :
    piMinmod a b k = minmod (a k) (b k) := rfl

@[simp, grind =] theorem piMinmod_self {m : ℕ} (a : Fin m → ℝ) :
    piMinmod a a = a := by ext k; simp

@[simp, grind =] theorem piMinmod_zero_left {m : ℕ} (b : Fin m → ℝ) :
    piMinmod 0 b = 0 := by ext k; simp

@[simp, grind =] theorem piMinmod_zero_right {m : ℕ} (a : Fin m → ℝ) :
    piMinmod a 0 = 0 := by ext k; simp

/-- Componentwise generalized $\theta$-minmod cell-centered slope on `Fin m → ℝ`. -/
noncomputable def piGenMinmodSlope {m : ℕ} (θ dx : ℝ) (uL uC uR : Fin m → ℝ) : Fin m → ℝ :=
  fun k ↦ genMinmodSlope θ dx (uL k) (uC k) (uR k)

theorem piGenMinmodSlope_def {m : ℕ} (θ dx : ℝ) (uL uC uR : Fin m → ℝ) :
    piGenMinmodSlope θ dx uL uC uR = fun k ↦ genMinmodSlope θ dx (uL k) (uC k) (uR k) := rfl

@[simp, grind =] theorem piGenMinmodSlope_apply {m : ℕ} (θ dx : ℝ)
    (uL uC uR : Fin m → ℝ) (k : Fin m) :
    piGenMinmodSlope θ dx uL uC uR k = genMinmodSlope θ dx (uL k) (uC k) (uR k) := rfl

@[simp, grind =] theorem piGenMinmodSlope_const {m : ℕ} (θ dx : ℝ) (u : Fin m → ℝ) :
    piGenMinmodSlope θ dx u u u = 0 := by ext k; simp

/-- Componentwise generalized $\theta$-minmod MUSCL left-edge reconstruction on `Fin m → ℝ`. -/
noncomputable def piGenMusclLeftPlus {m : ℕ} (θ : ℝ) (uL uC uR : Fin m → ℝ) : Fin m → ℝ :=
  fun k ↦ genMusclLeftPlus θ (uL k) (uC k) (uR k)

theorem piGenMusclLeftPlus_def {m : ℕ} (θ : ℝ) (uL uC uR : Fin m → ℝ) :
    piGenMusclLeftPlus θ uL uC uR = fun k ↦ genMusclLeftPlus θ (uL k) (uC k) (uR k) := rfl

@[simp, grind =] theorem piGenMusclLeftPlus_apply {m : ℕ} (θ : ℝ)
    (uL uC uR : Fin m → ℝ) (k : Fin m) :
    piGenMusclLeftPlus θ uL uC uR k = genMusclLeftPlus θ (uL k) (uC k) (uR k) := rfl

@[simp, grind =] theorem piGenMusclLeftPlus_const {m : ℕ} (θ : ℝ) (u : Fin m → ℝ) :
    piGenMusclLeftPlus θ u u u = u := by ext k; simp

/-- Componentwise generalized $\theta$-minmod MUSCL right-edge reconstruction on `Fin m → ℝ`. -/
noncomputable def piGenMusclRightMinus {m : ℕ} (θ : ℝ) (uL uC uR : Fin m → ℝ) : Fin m → ℝ :=
  fun k ↦ genMusclRightMinus θ (uL k) (uC k) (uR k)

theorem piGenMusclRightMinus_def {m : ℕ} (θ : ℝ) (uL uC uR : Fin m → ℝ) :
    piGenMusclRightMinus θ uL uC uR = fun k ↦ genMusclRightMinus θ (uL k) (uC k) (uR k) := rfl

@[simp, grind =] theorem piGenMusclRightMinus_apply {m : ℕ} (θ : ℝ)
    (uL uC uR : Fin m → ℝ) (k : Fin m) :
    piGenMusclRightMinus θ uL uC uR k = genMusclRightMinus θ (uL k) (uC k) (uR k) := rfl

@[simp, grind =] theorem piGenMusclRightMinus_const {m : ℕ} (θ : ℝ) (u : Fin m → ℝ) :
    piGenMusclRightMinus θ u u u = u := by ext k; simp

/-- Local characteristic-variable MUSCL left-edge reconstruction: transforms cell averages into
characteristic variables via `Rinv`, applies componentwise generalized $\theta$-minmod MUSCL
reconstruction, and maps back via `R`. -/
noncomputable def charMusclLeftPlus {m : ℕ} (R Rinv : Matrix (Fin m) (Fin m) ℝ)
    (θ : ℝ) (uL uC uR : Fin m → ℝ) : Fin m → ℝ :=
  R *ᵥ piGenMusclLeftPlus θ (Rinv *ᵥ uL) (Rinv *ᵥ uC) (Rinv *ᵥ uR)

theorem charMusclLeftPlus_def {m : ℕ} (R Rinv : Matrix (Fin m) (Fin m) ℝ)
    (θ : ℝ) (uL uC uR : Fin m → ℝ) :
    charMusclLeftPlus R Rinv θ uL uC uR =
      R *ᵥ piGenMusclLeftPlus θ (Rinv *ᵥ uL) (Rinv *ᵥ uC) (Rinv *ᵥ uR) := rfl

@[simp, grind =] theorem charMusclLeftPlus_apply {m : ℕ} (R Rinv : Matrix (Fin m) (Fin m) ℝ)
    (θ : ℝ) (uL uC uR : Fin m → ℝ) (k : Fin m) :
    charMusclLeftPlus R Rinv θ uL uC uR k =
      (R *ᵥ piGenMusclLeftPlus θ (Rinv *ᵥ uL) (Rinv *ᵥ uC) (Rinv *ᵥ uR)) k := rfl

/-- Local characteristic-variable MUSCL right-edge reconstruction: transforms cell averages into
characteristic variables via `Rinv`, applies componentwise generalized $\theta$-minmod MUSCL
reconstruction, and maps back via `R`. -/
noncomputable def charMusclRightMinus {m : ℕ} (R Rinv : Matrix (Fin m) (Fin m) ℝ)
    (θ : ℝ) (uL uC uR : Fin m → ℝ) : Fin m → ℝ :=
  R *ᵥ piGenMusclRightMinus θ (Rinv *ᵥ uL) (Rinv *ᵥ uC) (Rinv *ᵥ uR)

theorem charMusclRightMinus_def {m : ℕ} (R Rinv : Matrix (Fin m) (Fin m) ℝ)
    (θ : ℝ) (uL uC uR : Fin m → ℝ) :
    charMusclRightMinus R Rinv θ uL uC uR =
      R *ᵥ piGenMusclRightMinus θ (Rinv *ᵥ uL) (Rinv *ᵥ uC) (Rinv *ᵥ uR) := rfl

@[simp, grind =] theorem charMusclRightMinus_apply {m : ℕ} (R Rinv : Matrix (Fin m) (Fin m) ℝ)
    (θ : ℝ) (uL uC uR : Fin m → ℝ) (k : Fin m) :
    charMusclRightMinus R Rinv θ uL uC uR k =
      (R *ᵥ piGenMusclRightMinus θ (Rinv *ᵥ uL) (Rinv *ᵥ uC) (Rinv *ᵥ uR)) k := rfl

/-- Cell-average conservation for characteristic MUSCL reconstruction whenever `R * Rinv = 1`. -/
theorem charMuscl_midpoint_eq {m : ℕ} {R Rinv : Matrix (Fin m) (Fin m) ℝ}
    (hR : R * Rinv = 1) (θ : ℝ) (uL uC uR : Fin m → ℝ) :
    (1 / 2 : ℝ) • (charMusclLeftPlus R Rinv θ uL uC uR +
      charMusclRightMinus R Rinv θ uL uC uR) = uC := by
  have hmid : (1 / 2 : ℝ) •
      (piGenMusclLeftPlus θ (Rinv *ᵥ uL) (Rinv *ᵥ uC) (Rinv *ᵥ uR) +
        piGenMusclRightMinus θ (Rinv *ᵥ uL) (Rinv *ᵥ uC) (Rinv *ᵥ uR)) = Rinv *ᵥ uC := by
    ext k
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, piGenMusclLeftPlus_apply,
      piGenMusclRightMinus_apply]
    linarith [genMusclLeftPlus_add_genMusclRightMinus_div_two θ ((Rinv *ᵥ uL) k) ((Rinv *ᵥ uC) k)
      ((Rinv *ᵥ uR) k)]
  rw [charMusclLeftPlus_def, charMusclRightMinus_def, ← Matrix.mulVec_add,
    ← Matrix.mulVec_smul, hmid, Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]

/-- Constant-state preservation for characteristic MUSCL reconstruction whenever `R * Rinv = 1`. -/
theorem charMuscl_const {m : ℕ} {R Rinv : Matrix (Fin m) (Fin m) ℝ}
    (hR : R * Rinv = 1) (θ : ℝ) (u : Fin m → ℝ) :
    charMusclLeftPlus R Rinv θ u u u = u ∧ charMusclRightMinus R Rinv θ u u u = u := by
  constructor
  · rw [charMusclLeftPlus_def, piGenMusclLeftPlus_const, Matrix.mulVec_mulVec, hR,
      Matrix.one_mulVec]
  · rw [charMusclRightMinus_def, piGenMusclRightMinus_const, Matrix.mulVec_mulVec, hR,
      Matrix.one_mulVec]

/-- Exactness of characteristic MUSCL reconstruction on affine vector states
$(a - s, a, a + s)$ whenever `R * Rinv = 1` and $1 \le \theta$. -/
theorem charMuscl_affine {m : ℕ} {R Rinv : Matrix (Fin m) (Fin m) ℝ}
    (hR : R * Rinv = 1) {θ : ℝ} (hθ : 1 ≤ θ) (a s : Fin m → ℝ) :
    charMusclLeftPlus R Rinv θ (a - s) a (a + s) = a - (1 / 2 : ℝ) • s ∧
      charMusclRightMinus R Rinv θ (a - s) a (a + s) = a + (1 / 2 : ℝ) • s := by
  have hpiL : piGenMusclLeftPlus θ (Rinv *ᵥ (a - s)) (Rinv *ᵥ a) (Rinv *ᵥ (a + s)) =
      Rinv *ᵥ a - (1 / 2 : ℝ) • (Rinv *ᵥ s) := by
    ext k
    simp only [piGenMusclLeftPlus_apply, Matrix.mulVec_sub, Matrix.mulVec_add, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact genMusclLeftPlus_affine hθ ((Rinv *ᵥ a) k) ((Rinv *ᵥ s) k)
  have hpiR : piGenMusclRightMinus θ (Rinv *ᵥ (a - s)) (Rinv *ᵥ a) (Rinv *ᵥ (a + s)) =
      Rinv *ᵥ a + (1 / 2 : ℝ) • (Rinv *ᵥ s) := by
    ext k
    simp only [piGenMusclRightMinus_apply, Matrix.mulVec_sub, Matrix.mulVec_add, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact genMusclRightMinus_affine hθ ((Rinv *ᵥ a) k) ((Rinv *ᵥ s) k)
  constructor
  · rw [charMusclLeftPlus_def, hpiL, Matrix.mulVec_sub, Matrix.mulVec_smul]
    simp_rw [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
  · rw [charMusclRightMinus_def, hpiR, Matrix.mulVec_add, Matrix.mulVec_smul]
    simp_rw [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]

end CharacteristicReconstruction
/-! ### 4. Kurganov–Lin (2007) Central-Upwind Flux and Semi-Discrete Conservation -/
section CentralUpwindFlux

private lemma abs_minmod_le_half_abs_add (a b : ℝ) : |minmod a b| ≤ |a + b| / 2 := by
  rw [minmod_def]
  split_ifs with hp hn
  · rw [abs_of_pos (lt_min hp.1 hp.2), abs_of_pos (add_pos hp.1 hp.2)]
    linarith [min_le_left a b, min_le_right a b]
  · rw [abs_of_neg (max_lt hn.1 hn.2), abs_of_neg (add_neg hn.1 hn.2)]
    linarith [le_max_left a b, le_max_right a b]
  · rw [abs_zero]; positivity

private lemma hllState_reverse {E : Type*} [AddCommGroup E] [Module ℝ E]
    (aMinus aPlus : ℝ) (uMinus uPlus fMinus fPlus : E) :
    hllState (-aPlus) (-aMinus) uPlus uMinus (-fPlus) (-fMinus) =
      hllState aMinus aPlus uMinus uPlus fMinus fPlus := by
  rw [hllState_def, hllState_def, show -aMinus - -aPlus = aPlus - aMinus by ring]
  congr 1; module

/-- Built-in anti-diffusion term $\bm{Q}$ of the Kurganov–Lin (2007) central-upwind numerical
flux: $\bm{Q} = \mathrm{minmod}(\bm{u}_+ - \bm{u}^*, \bm{u}^* - \bm{u}_-)$, where $\bm{u}^*$ is
the HLL intermediate state `hllState`. -/
noncomputable def cuAntiDiffusion {m : ℕ} (aMinus aPlus : ℝ)
    (uMinus uPlus fMinus fPlus : Fin m → ℝ) : Fin m → ℝ :=
  piMinmod (uPlus - hllState aMinus aPlus uMinus uPlus fMinus fPlus)
    (hllState aMinus aPlus uMinus uPlus fMinus fPlus - uMinus)

theorem cuAntiDiffusion_def {m : ℕ} (aMinus aPlus : ℝ)
    (uMinus uPlus fMinus fPlus : Fin m → ℝ) :
    cuAntiDiffusion aMinus aPlus uMinus uPlus fMinus fPlus =
      piMinmod (uPlus - hllState aMinus aPlus uMinus uPlus fMinus fPlus)
        (hllState aMinus aPlus uMinus uPlus fMinus fPlus - uMinus) := rfl

@[simp, grind =] theorem cuAntiDiffusion_apply {m : ℕ} (aMinus aPlus : ℝ)
    (uMinus uPlus fMinus fPlus : Fin m → ℝ) (k : Fin m) :
    cuAntiDiffusion aMinus aPlus uMinus uPlus fMinus fPlus k =
      minmod (uPlus k - hllState aMinus aPlus uMinus uPlus fMinus fPlus k)
        (hllState aMinus aPlus uMinus uPlus fMinus fPlus k - uMinus k) := rfl

/-- Kurganov–Lin (2007) central-upwind numerical flux on `Fin m → ℝ`:
$\frac{a^+ \bm{f}_- - a^- \bm{f}_+}{a^+ - a^-} +
\frac{a^+ a^-}{a^+ - a^-}(\bm{u}_+ - \bm{u}_- - \bm{Q})$. -/
noncomputable def cuFlux {m : ℕ} (aMinus aPlus : ℝ)
    (uMinus uPlus fMinus fPlus : Fin m → ℝ) : Fin m → ℝ :=
  (aPlus / (aPlus - aMinus)) • fMinus - (aMinus / (aPlus - aMinus)) • fPlus +
    ((aPlus * aMinus) / (aPlus - aMinus)) •
      (uPlus - uMinus - cuAntiDiffusion aMinus aPlus uMinus uPlus fMinus fPlus)

theorem cuFlux_def {m : ℕ} (aMinus aPlus : ℝ)
    (uMinus uPlus fMinus fPlus : Fin m → ℝ) :
    cuFlux aMinus aPlus uMinus uPlus fMinus fPlus =
      (aPlus / (aPlus - aMinus)) • fMinus - (aMinus / (aPlus - aMinus)) • fPlus +
        ((aPlus * aMinus) / (aPlus - aMinus)) •
          (uPlus - uMinus - cuAntiDiffusion aMinus aPlus uMinus uPlus fMinus fPlus) := rfl

@[simp, grind =] theorem cuFlux_apply {m : ℕ} (aMinus aPlus : ℝ)
    (uMinus uPlus fMinus fPlus : Fin m → ℝ) (k : Fin m) :
    cuFlux aMinus aPlus uMinus uPlus fMinus fPlus k =
      (aPlus / (aPlus - aMinus)) * fMinus k - (aMinus / (aPlus - aMinus)) * fPlus k +
        ((aPlus * aMinus) / (aPlus - aMinus)) *
          (uPlus k - uMinus k - cuAntiDiffusion aMinus aPlus uMinus uPlus fMinus fPlus k) := rfl

/-- Semi-discrete finite-volume right-hand side $-\frac{1}{\Delta x}(F_j - F_{j - 1})$ on
`Fin m → ℝ`. -/
noncomputable def cuSemiDiscreteRhs {m : ℕ} (dx : ℝ)
    (flux : ℤ → Fin m → ℝ) (j : ℤ) : Fin m → ℝ :=
  -(1 / dx) • (flux j - flux (j - 1))

theorem cuSemiDiscreteRhs_def {m : ℕ} (dx : ℝ) (flux : ℤ → Fin m → ℝ) (j : ℤ) :
    cuSemiDiscreteRhs dx flux j = -(1 / dx) • (flux j - flux (j - 1)) := rfl

@[simp, grind =] theorem cuSemiDiscreteRhs_apply {m : ℕ} (dx : ℝ)
    (flux : ℤ → Fin m → ℝ) (j : ℤ) (k : Fin m) :
    cuSemiDiscreteRhs dx flux j k = -(1 / dx) * (flux j k - flux (j - 1) k) := rfl

/-- Decomposition of `cuFlux` into `hllStarFlux` minus the limited anti-diffusion correction
whenever $a_- \ne a_+$. -/
theorem cuFlux_eq_hllStarFlux_sub {m : ℕ} {aMinus aPlus : ℝ} (h : aMinus ≠ aPlus)
    (uMinus uPlus fMinus fPlus : Fin m → ℝ) :
    cuFlux aMinus aPlus uMinus uPlus fMinus fPlus =
      hllStarFlux aMinus aPlus uMinus uPlus fMinus fPlus -
        ((aPlus * aMinus) / (aPlus - aMinus)) •
          cuAntiDiffusion aMinus aPlus uMinus uPlus fMinus fPlus := by
  have hne : aPlus - aMinus ≠ 0 := sub_ne_zero.mpr h.symm
  apply smul_right_injective (Fin m → ℝ) hne
  dsimp only
  rw [smul_sub, smul_hllStarFlux h, cuFlux_def, smul_add, smul_sub, smul_smul, smul_smul,
    smul_smul, smul_smul, mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hne,
    mul_comm aMinus aPlus]
  module

/-- Diagonal consistency of `cuFlux`: for $a_- \ne a_+$, `cuFlux aMinus aPlus u u f f = f`. -/
theorem cuFlux_self {m : ℕ} {aMinus aPlus : ℝ} (h : aMinus ≠ aPlus) (u f : Fin m → ℝ) :
    cuFlux aMinus aPlus u u f f = f := by
  have hQ : cuAntiDiffusion aMinus aPlus u u f f = 0 := by
    rw [cuAntiDiffusion_def, hllState_self h, sub_self, piMinmod_self]
  rw [cuFlux_eq_hllStarFlux_sub h, hllStarFlux_self h, hQ, smul_zero, sub_zero]

/-- Sonic-boundary limits of `cuFlux`: when $a_- = 0$ ($a_+ \ne 0$) it equals $f_-$, and when
$a_+ = 0$ ($a_- \ne 0$) it equals $f_+$. -/
theorem cuFlux_zero_left {m : ℕ} {aPlus : ℝ} (haPlus : aPlus ≠ 0)
    (uMinus uPlus fMinus fPlus : Fin m → ℝ) :
    cuFlux 0 aPlus uMinus uPlus fMinus fPlus = fMinus := by
  rw [cuFlux_eq_hllStarFlux_sub haPlus.symm, hllStarFlux_zero_left haPlus, mul_zero, zero_div,
    zero_smul, sub_zero]

theorem cuFlux_zero_right {m : ℕ} {aMinus : ℝ} (haMinus : aMinus ≠ 0)
    (uMinus uPlus fMinus fPlus : Fin m → ℝ) :
    cuFlux aMinus 0 uMinus uPlus fMinus fPlus = fPlus := by
  rw [cuFlux_eq_hllStarFlux_sub haMinus, hllStarFlux_zero_right haMinus, zero_mul, zero_div,
    zero_smul, sub_zero]

/-- Exact reflection anti-symmetry of `cuFlux` under interface orientation reversal
$(a_-, a_+, u_-, u_+, f_-, f_+) \mapsto (-a_+, -a_-, u_+, u_-, -f_+, -f_-)$. -/
theorem cuFlux_reverse {m : ℕ} (aMinus aPlus : ℝ)
    (uMinus uPlus fMinus fPlus : Fin m → ℝ) :
    cuFlux (-aPlus) (-aMinus) uPlus uMinus (-fPlus) (-fMinus) =
      -cuFlux aMinus aPlus uMinus uPlus fMinus fPlus := by
  have hQ : cuAntiDiffusion (-aPlus) (-aMinus) uPlus uMinus (-fPlus) (-fMinus) =
      -cuAntiDiffusion aMinus aPlus uMinus uPlus fMinus fPlus := by
    ext k
    rw [cuAntiDiffusion_apply, Pi.neg_apply, cuAntiDiffusion_apply, hllState_reverse,
      ← minmod_neg, minmod_comm]
    simp only [neg_sub]
  rw [cuFlux_def, cuFlux_def, hQ, show -aMinus - -aPlus = aPlus - aMinus by ring]
  simp only [div_eq_mul_inv, neg_mul, mul_neg, neg_neg, smul_neg, neg_smul, sub_neg_eq_add]
  module

/-- Componentwise half-jump bound on the central-upwind anti-diffusion:
$|\bm{Q}_k| \le \frac{1}{2}|(\bm{u}_+)_k - (\bm{u}_-)_k|$. -/
theorem abs_cuAntiDiffusion_le_half {m : ℕ} (aMinus aPlus : ℝ)
    (uMinus uPlus fMinus fPlus : Fin m → ℝ) (k : Fin m) :
    |cuAntiDiffusion aMinus aPlus uMinus uPlus fMinus fPlus k| ≤ |uPlus k - uMinus k| / 2 := by
  rw [cuAntiDiffusion_apply]
  have hsum : uPlus k - hllState aMinus aPlus uMinus uPlus fMinus fPlus k +
      (hllState aMinus aPlus uMinus uPlus fMinus fPlus k - uMinus k) = uPlus k - uMinus k := by
    ring
  simpa [hsum] using abs_minmod_le_half_abs_add
    (uPlus k - hllState aMinus aPlus uMinus uPlus fMinus fPlus k)
    (hllState aMinus aPlus uMinus uPlus fMinus fPlus k - uMinus k)

/-- Exact semi-discrete conservation telescoping over $[j_-, j_+]$ for `cuSemiDiscreteRhs`. -/
theorem sum_Icc_cuSemiDiscreteRhs {m : ℕ} (dx : ℝ) (flux : ℤ → Fin m → ℝ)
    {jMin jMax : ℤ} (h : jMin ≤ jMax) :
    ∑ j ∈ Finset.Icc jMin jMax, cuSemiDiscreteRhs dx flux j =
      -(1 / dx) • (flux jMax - flux (jMin - 1)) := by
  simp_rw [cuSemiDiscreteRhs_def]
  rw [← Finset.smul_sum, sum_Icc_sub_pred_int flux h]

/-- Vanishing of the total semi-discrete finite-volume sum whenever the outgoing boundary flux
matches the incoming boundary flux ($F_{j_+} = F_{j_- - 1}$). -/
theorem sum_Icc_cuSemiDiscreteRhs_eq_zero_of_flux_eq {m : ℕ} (dx : ℝ)
    (flux : ℤ → Fin m → ℝ) {jMin jMax : ℤ} (h : jMin ≤ jMax)
    (hflux : flux jMax = flux (jMin - 1)) :
    ∑ j ∈ Finset.Icc jMin jMax, cuSemiDiscreteRhs dx flux j = 0 := by
  rw [sum_Icc_cuSemiDiscreteRhs dx flux h, hflux, sub_self, smul_zero]

private lemma shuOsherStages_cuSemiDiscrete_sum_eq {m : ℕ} (dx Δt : ℝ)
    (α β : ℕ → ℕ → ℝ) (fluxOp : (ℤ → Fin m → ℝ) → ℤ → Fin m → ℝ)
    (u₀ : ℤ → Fin m → ℝ) {jMin jMax : ℤ} (h : jMin ≤ jMax) {s : ℕ}
    (hα_sum : ∀ i, 1 ≤ i → i ≤ s → (∑ k : Fin i, α i k) = 1)
    (hflux : ∀ k < s,
      fluxOp (shuOsherStages α β (fun u ↦ cuSemiDiscreteRhs dx (fluxOp u)) Δt u₀ k) jMax =
      fluxOp (shuOsherStages α β (fun u ↦ cuSemiDiscreteRhs dx (fluxOp u)) Δt u₀ k) (jMin - 1)) :
    ∀ i ≤ s,
      ∑ j ∈ Finset.Icc jMin jMax,
        shuOsherStages α β (fun u ↦ cuSemiDiscreteRhs dx (fluxOp u)) Δt u₀ i j =
        ∑ j ∈ Finset.Icc jMin jMax, u₀ j := by
  let L : (ℤ → Fin m → ℝ) → ℤ → Fin m → ℝ := fun u ↦ cuSemiDiscreteRhs dx (fluxOp u)
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => simp [shuOsherStages_zero]
    | succ r =>
      rw [shuOsherStages_succ]
      simp_rw [Finset.sum_apply]
      rw [Finset.sum_comm]
      have hterm : ∀ k : Fin (r + 1),
          (∑ j ∈ Finset.Icc jMin jMax,
            (α (r + 1) k • shuOsherStages α β L Δt u₀ k +
              (Δt * β (r + 1) k) • L (shuOsherStages α β L Δt u₀ k)) j) =
            α (r + 1) k • ∑ j ∈ Finset.Icc jMin jMax, u₀ j := fun k ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib]
        rw [← Finset.smul_sum, ← Finset.smul_sum,
          ih k k.isLt ((Nat.le_of_lt_succ k.isLt).trans (Nat.le_of_succ_le hi)),
          sum_Icc_cuSemiDiscreteRhs_eq_zero_of_flux_eq dx
            (fluxOp (shuOsherStages α β L Δt u₀ k)) h (hflux k (lt_of_lt_of_le k.isLt hi)),
          smul_zero, add_zero]
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.sum_smul,
        hα_sum (r + 1) (Nat.succ_pos r) hi, one_smul]

/-- Exact discrete mass conservation of the 3-stage SSP-RK3 time integration applied to the
semi-discrete central-upwind RHS `cuSemiDiscreteRhs` whenever outgoing and incoming boundary
fluxes match at each stage ($k = 0, 1, 2$). -/
theorem shuOsherRK3_cuSemiDiscrete_sum_eq {m : ℕ} (dx Δt : ℝ)
    (fluxOp : (ℤ → Fin m → ℝ) → ℤ → Fin m → ℝ) (u₀ : ℤ → Fin m → ℝ)
    {jMin jMax : ℤ} (h : jMin ≤ jMax)
    (hflux : ∀ k < 3,
      fluxOp (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (fun u ↦ cuSemiDiscreteRhs dx (fluxOp u)) Δt u₀ k) jMax =
      fluxOp (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (fun u ↦ cuSemiDiscreteRhs dx (fluxOp u)) Δt u₀ k) (jMin - 1)) :
    ∑ j ∈ Finset.Icc jMin jMax,
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (fun u ↦ cuSemiDiscreteRhs dx (fluxOp u)) Δt u₀ 3 j =
      ∑ j ∈ Finset.Icc jMin jMax, u₀ j := by
  refine shuOsherStages_cuSemiDiscrete_sum_eq dx Δt shuOsherRK3Alpha shuOsherRK3Beta
    fluxOp u₀ h ?_ hflux 3 le_rfl
  intro i hi1 hi3
  interval_cases i
  · rw [Fin.sum_univ_one]; exact show shuOsherRK3Alpha 1 0 = 1 by rfl
  · rw [Fin.sum_univ_two]
    have h0 : shuOsherRK3Alpha 2 0 = 3 / 4 := rfl
    have h1 : shuOsherRK3Alpha 2 1 = 1 / 4 := rfl
    rw [Fin.val_zero, Fin.val_one, h0, h1]; norm_num
  · rw [Fin.sum_univ_three]
    have h0 : shuOsherRK3Alpha 3 0 = 1 / 3 := rfl
    have h1 : shuOsherRK3Alpha 3 1 = 0 := rfl
    have h2 : shuOsherRK3Alpha 3 2 = 2 / 3 := rfl
    rw [Fin.val_zero, Fin.val_one, Fin.val_two, h0, h1, h2]; norm_num

end CentralUpwindFlux
end NumericalAnalysis.FiniteVolume
