module

public import PaperLib.Analysis.FunctionalSpaces.SobolevCutoff

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent

/-!
# Inhomogeneous Sobolev Spaces, Scaling Laws, and Whole-Space Gagliardo--Nirenberg Inequalities

Inhomogeneous first-order Sobolev membership (`MeasureTheory.MemSobolevW1`), critical Sobolev and
Gagliardo--Nirenberg scaling exponents, dilation invariance, whole-space Gagliardo--Nirenberg
inequalities on finite-dimensional real normed spaces with additive Haar measure (requiring only
`MemLp u q μ`, with no extraneous `MemLp u r μ` assumption), and the Del Pino--Dolbeault exponent
and scalar-equivalence bridge.

## Main declarations

* `MeasureTheory.MemSobolevW1`, `MeasureTheory.memSobolevW1_def`, `MeasureTheory.memSobolevW1_iff`,
  `MeasureTheory.memSobolevW1_zero`, `MeasureTheory.memSobolevW1_of_hasCompactSupport`,
  `MeasureTheory.memSobolevW1_gaussianPlanarWitness`, `MeasureTheory.not_memSobolevW1_const`,
  `MeasureTheory.not_memSobolevW1_const_one_planar`.
* `MeasureTheory.sobolevCriticalExponent`, `MeasureTheory.gagliardoNirenbergExponent`,
  `MeasureTheory.gagliardoNirenbergExponent_dim_one`,
  `MeasureTheory.gagliardoNirenbergExponent_dim_two`,
  `MeasureTheory.inv_eq_sub_mul_inv_add_mul_inv_sobolevCritical`,
  `MeasureTheory.neg_dim_div_eq_gagliardoNirenberg_balance`,
  `MeasureTheory.rpow_gagliardoNirenberg_dilation`, `MeasureTheory.forall_dilation_le_iff`,
  `MeasureTheory.forall_dilation_gagliardoNirenberg_iff`.
* `MeasureTheory.eLpNorm_le_mul_rpow_fderiv_gagliardoNirenberg`,
  `MeasureTheory.eLpNorm_le_mul_rpow_fderiv_gagliardoNirenberg_of_hasCompactSupport`,
  `MeasureTheory.eLpNorm_le_mul_rpow_fderiv_gagliardoNirenberg_of_finiteDimensional`,
  `MeasureTheory.MemSobolevW1.memLp_of_le`,
  `MeasureTheory.toReal_eLpNorm_le_mul_rpow_fderiv_gagliardoNirenberg`,
  `MeasureTheory.integral_abs_rpow_le_gagliardoNirenberg`,
  `MeasureTheory.integral_abs_rpow_le_gagliardoNirenberg_of_hasCompactSupport`.
* `MeasureTheory.delPinoDolbeaultQ`, `MeasureTheory.delPinoDolbeaultThetaSub`,
  `MeasureTheory.delPinoDolbeaultThetaSuper`,
  `MeasureTheory.delPinoDolbeaultThetaSub_eq_gagliardoNirenbergExponent`,
  `MeasureTheory.delPinoDolbeaultThetaSuper_eq_gagliardoNirenbergExponent`,
  `MeasureTheory.le_const_div_rpow_iff_mul_div_rpow_le`,
  `MeasureTheory.delPinoDolbeaultSub_ineq_iff`,
  `MeasureTheory.delPinoDolbeaultThreshold_ineq_iff`.

## References

* Yunyan Yang, *Adams type inequalities and related elliptic partial differential equations in
  dimension four*, arXiv:1105.1528 (2011) (source licensed under CC BY 3.0).
-/

public section
noncomputable section
namespace MeasureTheory

open Filter Module Set
open scoped ENNReal NNReal Topology

/-! ### Inhomogeneous first-order Sobolev space predicate -/

section MemSobolevW1

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Inhomogeneous first-order Sobolev predicate `W^{1,(q,r)}(μ)` for `C¹` maps `u : E → F`. -/
@[expose] def MemSobolevW1 (u : E → F) (q r : ℝ≥0∞) (μ : Measure E) : Prop :=
  ContDiff ℝ 1 u ∧ MemLp u q μ ∧ MemLp (fderiv ℝ u) r μ

theorem memSobolevW1_def (u : E → F) (q r : ℝ≥0∞) (μ : Measure E) :
    MemSobolevW1 u q r μ = (ContDiff ℝ 1 u ∧ MemLp u q μ ∧ MemLp (fderiv ℝ u) r μ) := rfl

@[simp, grind =] theorem memSobolevW1_iff {u : E → F} {q r : ℝ≥0∞} {μ : Measure E} :
    MemSobolevW1 u q r μ ↔ ContDiff ℝ 1 u ∧ MemLp u q μ ∧ MemLp (fderiv ℝ u) r μ := Iff.rfl

theorem MemSobolevW1.contDiff {u : E → F} {q r : ℝ≥0∞} {μ : Measure E}
    (hu : MemSobolevW1 u q r μ) : ContDiff ℝ 1 u := hu.1

theorem MemSobolevW1.memLp {u : E → F} {q r : ℝ≥0∞} {μ : Measure E}
    (hu : MemSobolevW1 u q r μ) : MemLp u q μ := hu.2.1

theorem MemSobolevW1.memLp_fderiv {u : E → F} {q r : ℝ≥0∞} {μ : Measure E}
    (hu : MemSobolevW1 u q r μ) : MemLp (fderiv ℝ u) r μ := hu.2.2

theorem memSobolevW1_zero (q r : ℝ≥0∞) (μ : Measure E) :
    MemSobolevW1 (0 : E → F) q r μ := by
  refine ⟨contDiff_zero_fun, MemLp.zero, ?_⟩
  rw [show fderiv ℝ (0 : E → F) = 0 by ext x v; simp]; exact MemLp.zero

/-- Scalar multiplication preserves `MemSobolevW1`. -/
theorem MemSobolevW1.const_smul {u : E → F} {q r : ℝ≥0∞} {μ : Measure E}
    (hu : MemSobolevW1 u q r μ) (c : ℝ) : MemSobolevW1 (c • u) q r μ := by
  refine ⟨contDiff_const.smul hu.contDiff, hu.memLp.const_smul c, ?_⟩
  rw [show fderiv ℝ (c • u) = c • fderiv ℝ u by
    ext x v
    exact DFunLike.congr_fun (fderiv_const_smul (hu.contDiff.differentiable one_ne_zero x) c) v]
  exact hu.memLp_fderiv.const_smul c

/-- Addition preserves `MemSobolevW1`. -/
theorem MemSobolevW1.add {u v : E → F} {q r : ℝ≥0∞} {μ : Measure E}
    (hu : MemSobolevW1 u q r μ) (hv : MemSobolevW1 v q r μ) : MemSobolevW1 (u + v) q r μ := by
  refine ⟨hu.contDiff.add hv.contDiff, hu.memLp.add hv.memLp, ?_⟩
  rw [show fderiv ℝ (u + v) = fderiv ℝ u + fderiv ℝ v by
    ext x w; exact DFunLike.congr_fun (fderiv_add (hu.contDiff.differentiable one_ne_zero x)
      (hv.contDiff.differentiable one_ne_zero x)) w]
  exact hu.memLp_fderiv.add hv.memLp_fderiv

/-- Compactly supported `C¹` maps lie in `MemSobolevW1 u q r μ` for locally finite `μ`. -/
theorem memSobolevW1_of_hasCompactSupport [OpensMeasurableSpace E] {μ : Measure E}
    [IsFiniteMeasureOnCompacts μ] {u : E → F} (hu : ContDiff ℝ 1 u)
    (huc : HasCompactSupport u) (q r : ℝ≥0∞) : MemSobolevW1 u q r μ :=
  ⟨hu, hu.continuous.memLp_of_hasCompactSupport huc,
    (hu.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (huc.fderiv (𝕜 := ℝ))⟩

/-- Nonzero constants fail `MemSobolevW1 _ q r μ` on infinite-measure spaces for `0 < q < ∞`. -/
theorem not_memSobolevW1_const {μ : Measure E} (hμ : μ Set.univ = ∞) {c : F} (hc : c ≠ 0)
    {q r : ℝ≥0∞} (hq0 : q ≠ 0) (hqtop : q ≠ ∞) : ¬ MemSobolevW1 (fun _ : E ↦ c) q r μ := by
  intro hmem; have hμ0 : μ ≠ 0 := fun h0 ↦ by simp [h0] at hμ
  exact hmem.memLp.eLpNorm_lt_top.ne <| by
    rw [eLpNorm_const c hq0 hμ0, hμ,
      ENNReal.top_rpow_of_pos (one_div_pos.mpr (ENNReal.toReal_pos hq0 hqtop)),
      ENNReal.mul_top (eNorm_ne_zero.mpr hc)]

end MemSobolevW1

/-- Positive witness: `gaussianPlanarWitness ∈ MemSobolevW1 _ q r volume` for nonzero `q, r`. -/
theorem memSobolevW1_gaussianPlanarWitness (q r : ℝ≥0∞) (hq : q ≠ 0) (hr : r ≠ 0) :
    MemSobolevW1 gaussianPlanarWitness q r volume := by
  let g : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℝ :=
    (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.reCLM)
      (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 2)) (b := 1) (by simp))
  have hg : (g : EuclideanSpace ℝ (Fin 2) → ℝ) = gaussianPlanarWitness := by
    ext x; change Complex.reCLM (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 2)) (b := 1)
      (by simp) x) = gaussianPlanarWitness x
    rw [SchwartzMap.gaussian_apply, gaussianPlanarWitness_apply,
      show (-(1 : ℂ) * (‖x‖ : ℂ) ^ 2) = ((-‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp]; rfl
  refine ⟨contDiff_gaussianPlanarWitness.of_le (by simp), memLp_gaussianPlanarWitness q hq, ?_⟩
  rw [show fderiv ℝ gaussianPlanarWitness =
      ((SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin 2)) ℝ g :
        SchwartzMap (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) :
        EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) by
    ext x v; rw [← hg, SchwartzMap.fderivCLM_apply]]
  exact (SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin 2)) ℝ g).memLp r hr volume

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: constant `1` fails `MemSobolevW1`. -/
theorem not_memSobolevW1_const_one_planar {q r : ℝ≥0∞} (hq0 : q ≠ 0) (hqtop : q ≠ ∞) :
    ¬ MemSobolevW1 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) q r volume :=
  not_memSobolevW1_const
    (measure_univ_of_isAddLeftInvariant (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    one_ne_zero hq0 hqtop

/-! ### Critical Sobolev and Gagliardo--Nirenberg exponents and scaling laws -/
section ExponentsAndScaling
/-- Critical Sobolev conjugate exponent `r* = n * r / (n - r)`, guarded by `0` at `r = n`. -/
@[expose] def sobolevCriticalExponent (n : ℕ) (r : ℝ) : ℝ :=
  if (n : ℝ) - r = 0 then 0 else (n : ℝ) * r / ((n : ℝ) - r)

theorem sobolevCriticalExponent_def (n : ℕ) (r : ℝ) :
    sobolevCriticalExponent n r = if (n : ℝ) - r = 0 then 0 else (n : ℝ) * r / ((n : ℝ) - r) := rfl

theorem sobolevCriticalExponent_of_ne {n : ℕ} {r : ℝ} (hr : r ≠ n) :
    sobolevCriticalExponent n r = (n : ℝ) * r / ((n : ℝ) - r) := by
  simp [sobolevCriticalExponent, sub_ne_zero.mpr hr.symm]

@[simp] theorem sobolevCriticalExponent_self (n : ℕ) : sobolevCriticalExponent n n = 0 := by
  simp [sobolevCriticalExponent]

@[simp] theorem sobolevCriticalExponent_two {n : ℕ} (hn : n ≠ 2) :
    sobolevCriticalExponent n 2 = 2 * (n : ℝ) / ((n : ℝ) - 2) := by
  rw [sobolevCriticalExponent_of_ne (by exact_mod_cast hn.symm), mul_comm]

/-- Positivity of `sobolevCriticalExponent n r` for `0 < r < n`. -/
theorem sobolevCriticalExponent_pos {n : ℕ} {r : ℝ} (hr0 : 0 < r) (hrn : r < n) :
    0 < sobolevCriticalExponent n r := by
  rw [sobolevCriticalExponent_of_ne hrn.ne]
  exact div_pos (mul_pos (hr0.trans hrn) hr0) (sub_pos.mpr hrn)

/-- Strict comparison `2 < sobolevCriticalExponent n 2` for `2 < n`. -/
theorem two_lt_sobolevCriticalExponent {n : ℕ} (hn : 2 < n) : 2 < sobolevCriticalExponent n 2 := by
  have h : (2 : ℝ) < n := by exact_mod_cast hn
  rw [sobolevCriticalExponent_two hn.ne', lt_div_iff₀ (sub_pos.mpr h)]; nlinarith

/-- Gagliardo--Nirenberg interpolation exponent
`θ = n * r * (1 - q / p) / (n * r - q * (n - r))`, guarded by `0` on zero denominators. -/
@[expose] def gagliardoNirenbergExponent (n : ℕ) (p q r : ℝ) : ℝ :=
  if p = 0 ∨ r = 0 ∨ (n : ℝ) * r - q * ((n : ℝ) - r) = 0 then 0
  else (n : ℝ) * r * (1 - q / p) / ((n : ℝ) * r - q * ((n : ℝ) - r))

theorem gagliardoNirenbergExponent_def (n : ℕ) (p q r : ℝ) :
    gagliardoNirenbergExponent n p q r =
      if p = 0 ∨ r = 0 ∨ (n : ℝ) * r - q * ((n : ℝ) - r) = 0 then 0
      else (n : ℝ) * r * (1 - q / p) / ((n : ℝ) * r - q * ((n : ℝ) - r)) := rfl

theorem gagliardoNirenbergExponent_of_ne {n : ℕ} {p q r : ℝ} (hp : p ≠ 0) (hr : r ≠ 0)
    (hden : (n : ℝ) * r - q * ((n : ℝ) - r) ≠ 0) : gagliardoNirenbergExponent n p q r =
      (n : ℝ) * r * (1 - q / p) / ((n : ℝ) * r - q * ((n : ℝ) - r)) := by
  simp [gagliardoNirenbergExponent, hp, hr, hden]

@[simp] theorem gagliardoNirenbergExponent_self (n : ℕ) (q r : ℝ) :
    gagliardoNirenbergExponent n q q r = 0 := by
  by_cases hq : q = 0 <;> simp [gagliardoNirenbergExponent, hq]

@[simp] theorem gagliardoNirenbergExponent_zero_dim (p q r : ℝ) :
    gagliardoNirenbergExponent 0 p q r = 0 := by simp [gagliardoNirenbergExponent]

/-- In dimension `1` with `r = 2`, `θ = 2 * (1 - q / p) / (2 + q)` for `p ≠ 0` and `2 + q ≠ 0`. -/
theorem gagliardoNirenbergExponent_dim_one {p q : ℝ} (hp : p ≠ 0) (hq : 2 + q ≠ 0) :
    gagliardoNirenbergExponent 1 p q 2 = 2 * (1 - q / p) / (2 + q) := by
  have hden : ((1 : ℕ) : ℝ) * 2 - q * (((1 : ℕ) : ℝ) - 2) = 2 + q := by push_cast; ring
  rw [gagliardoNirenbergExponent_of_ne hp two_ne_zero (hden.symm ▸ hq), hden]; norm_num

/-- In dimension `2` with `r = 2`, `θ = 1 - q / p` for `p ≠ 0`. -/
theorem gagliardoNirenbergExponent_dim_two {p q : ℝ} (hp : p ≠ 0) :
    gagliardoNirenbergExponent 2 p q 2 = 1 - q / p := by
  rw [gagliardoNirenbergExponent_of_ne hp two_ne_zero (by norm_num)]; norm_num

private lemma gn_den_pos {n : ℕ} {q r : ℝ} (hn : 0 < n) (hr0 : 0 < r) (hq0 : 0 ≤ q)
    (hqr : r < n → q < sobolevCriticalExponent n r) : 0 < (n : ℝ) * r - q * ((n : ℝ) - r) := by
  rcases lt_or_ge r n with hrn | hnr
  · have h := hqr hrn; rw [sobolevCriticalExponent_of_ne hrn.ne, lt_div_iff₀ (sub_pos.mpr hrn)] at h
    linarith
  · linarith [mul_nonpos_of_nonneg_of_nonpos hq0 (sub_nonpos.mpr hnr),
      mul_pos (Nat.cast_pos.mpr hn) hr0]

private lemma gn_den_pos_of_le {n : ℕ} {q r : ℝ} (hn : 0 < n) (hr0 : 0 < r) (hq0 : 0 ≤ q)
    (hden0 : (n : ℝ) * r - q * ((n : ℝ) - r) ≠ 0)
    (hqr : r < n → q ≤ sobolevCriticalExponent n r) : 0 < (n : ℝ) * r - q * ((n : ℝ) - r) :=
  gn_den_pos hn hr0 hq0 fun hrn ↦ lt_of_le_of_ne (hqr hrn) fun heq ↦ hden0 <| by
    rw [heq, sobolevCriticalExponent_of_ne hrn.ne]
    have hsub : (n : ℝ) - r ≠ 0 := (sub_pos.mpr hrn).ne'; field_simp; ring

/-- Nonnegativity of `gagliardoNirenbergExponent n p q r` across `r < n` and `n ≤ r`. -/
theorem gagliardoNirenbergExponent_nonneg {n : ℕ} {p q r : ℝ} (hr0 : 0 < r) (hq0 : 0 < q)
    (hqp : q ≤ p) (hqr : r < n → q ≤ sobolevCriticalExponent n r) :
    0 ≤ gagliardoNirenbergExponent n p q r := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  by_cases hden0 : (n : ℝ) * r - q * ((n : ℝ) - r) = 0; · simp [gagliardoNirenbergExponent, hden0]
  have hp0 : 0 < p := hq0.trans_le hqp; have hden := gn_den_pos_of_le hn hr0 hq0.le hden0 hqr
  rw [gagliardoNirenbergExponent_of_ne hp0.ne' hr0.ne' hden.ne']
  exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hr0.le)
    (sub_nonneg.mpr ((div_le_one hp0).mpr hqp))) hden.le

/-- Strict positivity of `gagliardoNirenbergExponent n p q r`. -/
theorem gagliardoNirenbergExponent_pos {n : ℕ} {p q r : ℝ} (hn : 0 < n) (hr0 : 0 < r)
    (hq0 : 0 < q) (hqp : q < p) (hqr : r < n → q < sobolevCriticalExponent n r) :
    0 < gagliardoNirenbergExponent n p q r := by
  have hp0 : 0 < p := hq0.trans hqp; have hden := gn_den_pos hn hr0 hq0.le hqr
  rw [gagliardoNirenbergExponent_of_ne hp0.ne' hr0.ne' hden.ne']
  exact div_pos (mul_pos (mul_pos (Nat.cast_pos.mpr hn) hr0)
    (sub_pos.mpr ((div_lt_one hp0).mpr hqp))) hden

/-- Upper bound `gagliardoNirenbergExponent n p q r ≤ 1`. -/
theorem gagliardoNirenbergExponent_le_one {n : ℕ} {p q r : ℝ} (hr0 : 0 < r) (hq0 : 0 < q)
    (hqp : q ≤ p) (hpr : r < n → p ≤ sobolevCriticalExponent n r) :
    gagliardoNirenbergExponent n p q r ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  by_cases hden0 : (n : ℝ) * r - q * ((n : ℝ) - r) = 0; · simp [gagliardoNirenbergExponent, hden0]
  have hp0 : 0 < p := hq0.trans_le hqp
  have hden := gn_den_pos_of_le hn hr0 hq0.le hden0 fun hrn ↦ hqp.trans (hpr hrn)
  rw [gagliardoNirenbergExponent_of_ne hp0.ne' hr0.ne' hden.ne', div_le_one hden, ← sub_nonneg,
    show (n : ℝ) * r - q * ((n : ℝ) - r) - (n : ℝ) * r * (1 - q / p) =
      (q / p) * ((n : ℝ) * r - p * ((n : ℝ) - r)) by field_simp [hp0.ne']; ring]
  refine mul_nonneg (div_nonneg hq0.le hp0.le) ?_
  rcases lt_or_ge r n with hrn | hnr
  · have h := hpr hrn; rw [sobolevCriticalExponent_of_ne hrn.ne, le_div_iff₀ (sub_pos.mpr hrn)] at h
    linarith
  · linarith [mul_nonpos_of_nonneg_of_nonpos hp0.le (sub_nonpos.mpr hnr),
      mul_nonneg (Nat.cast_nonneg n) hr0.le]

/-- Strict upper bound `gagliardoNirenbergExponent n p q r < 1` (covering `r < n` and `n ≤ r`). -/
theorem gagliardoNirenbergExponent_lt_one {n : ℕ} {p q r : ℝ} (hn : 0 < n) (hr0 : 0 < r)
    (hq0 : 0 < q) (hqp : q ≤ p) (hpr : r < n → p < sobolevCriticalExponent n r) :
    gagliardoNirenbergExponent n p q r < 1 := by
  have hp0 : 0 < p := hq0.trans_le hqp
  have hden := gn_den_pos hn hr0 hq0.le fun hrn ↦ hqp.trans_lt (hpr hrn)
  rw [gagliardoNirenbergExponent_of_ne hp0.ne' hr0.ne' hden.ne', div_lt_one hden, ← sub_pos,
    show (n : ℝ) * r - q * ((n : ℝ) - r) - (n : ℝ) * r * (1 - q / p) =
      (q / p) * ((n : ℝ) * r - p * ((n : ℝ) - r)) by field_simp [hp0.ne']; ring]
  exact mul_pos (div_pos hq0 hp0) (gn_den_pos hn hr0 hp0.le hpr)

/-- Key interpolation identity `p⁻¹ = (1 - θ) * q⁻¹ + θ * (sobolevCriticalExponent n r)⁻¹`. -/
theorem inv_eq_sub_mul_inv_add_mul_inv_sobolevCritical {n : ℕ} {p q r : ℝ}
    (hn : n ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hrn : r ≠ n)
    (hden : (n : ℝ) * r - q * ((n : ℝ) - r) ≠ 0) :
    p⁻¹ = (1 - gagliardoNirenbergExponent n p q r) * q⁻¹ +
      gagliardoNirenbergExponent n p q r * (sobolevCriticalExponent n r)⁻¹ := by
  rw [gagliardoNirenbergExponent_of_ne hp hr hden, sobolevCriticalExponent_of_ne hrn]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hsub : (n : ℝ) - r ≠ 0 := sub_ne_zero.mpr hrn.symm; field_simp; ring

/-- Scaling balance `-n / p = θ * (1 - n / r) + (1 - θ) * (-n / q)`. -/
theorem neg_dim_div_eq_gagliardoNirenberg_balance {n : ℕ} {p q r : ℝ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hden : (n : ℝ) * r - q * ((n : ℝ) - r) ≠ 0) :
    -(n : ℝ) / p = gagliardoNirenbergExponent n p q r * (1 - (n : ℝ) / r) +
      (1 - gagliardoNirenbergExponent n p q r) * (-(n : ℝ) / q) := by
  rw [gagliardoNirenbergExponent_of_ne hp hr hden]; field_simp; ring

private lemma rpow_dilation_factor_eq {n : ℕ} {r q θ s G Uq : ℝ}
    (hs : 0 < s) (hG : 0 ≤ G) (hUq : 0 ≤ Uq) :
    (s ^ (1 - (n : ℝ) / r) * G) ^ θ * (s ^ (-(n : ℝ) / q) * Uq) ^ (1 - θ) =
      s ^ (θ * (1 - (n : ℝ) / r) + (1 - θ) * (-(n : ℝ) / q)) * (G ^ θ * Uq ^ (1 - θ)) := by
  rw [Real.mul_rpow (Real.rpow_nonneg hs.le _) hG, Real.mul_rpow (Real.rpow_nonneg hs.le _) hUq,
    ← Real.rpow_mul hs.le, ← Real.rpow_mul hs.le,
    show s ^ ((1 - (n : ℝ) / r) * θ) * G ^ θ * (s ^ (-(n : ℝ) / q * (1 - θ)) * Uq ^ (1 - θ)) =
      (s ^ (θ * (1 - (n : ℝ) / r)) * s ^ ((1 - θ) * (-(n : ℝ) / q))) *
        (G ^ θ * Uq ^ (1 - θ)) by ring_nf, ← Real.rpow_add hs]

/-- Multiplicative `rpow` dilation identity for `gagliardoNirenbergExponent n p q r`. -/
theorem rpow_gagliardoNirenberg_dilation {n : ℕ} {p q r s G Uq : ℝ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hden : (n : ℝ) * r - q * ((n : ℝ) - r) ≠ 0)
    (hs : 0 < s) (hG : 0 ≤ G) (hUq : 0 ≤ Uq) :
    (s ^ (1 - (n : ℝ) / r) * G) ^ gagliardoNirenbergExponent n p q r *
        (s ^ (-(n : ℝ) / q) * Uq) ^ (1 - gagliardoNirenbergExponent n p q r) =
      s ^ (-(n : ℝ) / p) * (G ^ gagliardoNirenbergExponent n p q r *
          Uq ^ (1 - gagliardoNirenbergExponent n p q r)) := by
  rw [rpow_dilation_factor_eq hs hG hUq, ← neg_dim_div_eq_gagliardoNirenberg_balance hp hq hr hden]

/-- Characterization of scale invariance for scalar triples `(Up, G, Uq)`. -/
theorem forall_dilation_le_iff {n : ℕ} {p q r θ C Up G Uq : ℝ}
    (hUp : 0 < Up) (hG : 0 ≤ G) (hUq : 0 ≤ Uq) :
    (∀ s : ℝ, 0 < s → s ^ (-(n : ℝ) / p) * Up ≤
        C * (s ^ (1 - (n : ℝ) / r) * G) ^ θ * (s ^ (-(n : ℝ) / q) * Uq) ^ (1 - θ)) ↔
      (-(n : ℝ) / p = θ * (1 - (n : ℝ) / r) + (1 - θ) * (-(n : ℝ) / q) ∧
        Up ≤ C * G ^ θ * Uq ^ (1 - θ)) := by
  refine ⟨fun hforall ↦ ?_, fun ⟨hbal, hle⟩ s hs ↦ ?_⟩
  · have h1 : Up ≤ C * G ^ θ * Uq ^ (1 - θ) := by simpa using hforall 1 one_pos
    set M := C * G ^ θ * Uq ^ (1 - θ)
    have hMpos : 0 < M := hUp.trans_le h1
    set α : ℝ := θ * (1 - (n : ℝ) / r) + (1 - θ) * (-(n : ℝ) / q) - -(n : ℝ) / p
    have hscale (s : ℝ) (hs : 0 < s) : Up / M ≤ s ^ α := by
      have hs1 := hforall s hs
      rw [mul_assoc C, rpow_dilation_factor_eq hs hG hUq, ← mul_assoc C, mul_right_comm C,
        show C * (G ^ θ * Uq ^ (1 - θ)) = M by dsimp [M]; ring] at hs1
      have hmul := mul_le_mul_of_nonneg_left hs1 (Real.rpow_nonneg hs.le ((n : ℝ) / p))
      rw [show s ^ ((n : ℝ) / p) * (s ^ (-(n : ℝ) / p) * Up) = Up by
          rw [← mul_assoc, ← Real.rpow_add hs, show (n : ℝ) / p + -(n : ℝ) / p = 0 by ring,
            Real.rpow_zero, one_mul],
        show s ^ ((n : ℝ) / p) * (M * s ^ (θ * (1 - (n : ℝ) / r) + (1 - θ) * (-(n : ℝ) / q))) =
          M * s ^ α by rw [mul_left_comm, ← Real.rpow_add hs]; congr 2; dsimp [α]; ring] at hmul
      exact (div_le_iff₀' hMpos).mpr hmul
    have hα0 : α = 0 := by
      rcases lt_trichotomy α 0 with hneg | hzero | hpos
      · have hlim : Tendsto (fun s : ℝ ↦ s ^ α) atTop (𝓝 0) := by
          simpa using tendsto_rpow_neg_atTop (neg_pos.mpr hneg)
        linarith [div_pos hUp hMpos,
          ge_of_tendsto hlim ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦ hscale s hs)]
      · exact hzero
      · have hlim : Tendsto (fun s : ℝ ↦ s ^ α) (𝓝[>] 0) (𝓝 0) :=
          (by simpa [Real.zero_rpow hpos.ne'] using
            (Real.continuousAt_rpow_const 0 α (Or.inr hpos.le)).tendsto :
            Tendsto (fun s : ℝ ↦ s ^ α) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds
        linarith [div_pos hUp hMpos,
          ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun s hs ↦ hscale s hs)]
    exact ⟨by linarith [show α = 0 from hα0], h1⟩
  · rw [mul_assoc C, rpow_dilation_factor_eq hs hG hUq, ← hbal, mul_left_comm C, ← mul_assoc C]
    exact mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hs.le _)

/-- Under `θ = gagliardoNirenbergExponent n p q r`, scale invariance holds iff the unscaled
inequality holds. -/
theorem forall_dilation_gagliardoNirenberg_iff {n : ℕ} {p q r C Up G Uq : ℝ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hden : (n : ℝ) * r - q * ((n : ℝ) - r) ≠ 0)
    (hG : 0 ≤ G) (hUq : 0 ≤ Uq) :
    let θ := gagliardoNirenbergExponent n p q r
    (∀ s : ℝ, 0 < s → s ^ (-(n : ℝ) / p) * Up ≤
        C * (s ^ (1 - (n : ℝ) / r) * G) ^ θ * (s ^ (-(n : ℝ) / q) * Uq) ^ (1 - θ)) ↔
      Up ≤ C * G ^ θ * Uq ^ (1 - θ) := by
  intro θ; refine ⟨fun h ↦ by simpa using h 1 one_pos, fun hle s hs ↦ ?_⟩
  rw [mul_assoc C, rpow_gagliardoNirenberg_dilation hp hq hr hden hs hG hUq, mul_left_comm C,
    ← mul_assoc C]
  exact mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hs.le _)
end ExponentsAndScaling

/-! ### Whole-space Gagliardo--Nirenberg inequalities -/

section WholeSpaceGagliardoNirenberg

private lemma gn_interp_params {n : ℕ} {p q r : ℝ≥0} (hr : 1 ≤ r) (hnr : (r : ℝ) < n)
    (hq : 0 < q) (hqp : q ≤ p) (hpr : (p : ℝ) ≤ sobolevCriticalExponent n r) :
    ∃ r' : ℝ≥0, (r' : ℝ)⁻¹ = (r : ℝ)⁻¹ - (n : ℝ)⁻¹ ∧ p ≤ r' ∧
      gagliardoNirenbergExponent n p q r ∈ Set.Icc (0 : ℝ) 1 ∧
      (p : ℝ)⁻¹ = (1 - gagliardoNirenbergExponent n p q r) * (q : ℝ)⁻¹ +
        gagliardoNirenbergExponent n p q r * (r' : ℝ)⁻¹ := by
  have hr_pos : (0 : ℝ) < r := zero_lt_one.trans_le (mod_cast hr)
  have hn_real : (0 : ℝ) < n := hr_pos.trans hnr
  have hinv_pos : 0 < (r : ℝ)⁻¹ - (n : ℝ)⁻¹ := by
    rw [sub_pos, inv_lt_inv₀ hn_real hr_pos]; exact hnr
  let r' : ℝ≥0 := ((r : ℝ)⁻¹ - (n : ℝ)⁻¹).toNNReal⁻¹
  have hr'_inv : (r' : ℝ)⁻¹ = (r : ℝ)⁻¹ - (n : ℝ)⁻¹ := by
    simp [r', Real.coe_toNNReal _ hinv_pos.le]
  have hr'_eq : (r' : ℝ) = sobolevCriticalExponent n r := by
    rw [sobolevCriticalExponent_of_ne hnr.ne, ← inv_inv (r' : ℝ), hr'_inv]
    have hn_ne : (n : ℝ) ≠ 0 := hn_real.ne'
    have hsub : (n : ℝ) - r ≠ 0 := (sub_pos.mpr hnr).ne'; field_simp
  have hq0 : (0 : ℝ) < q := mod_cast hq
  have hqp_real : (q : ℝ) ≤ p := mod_cast hqp
  refine ⟨r', hr'_inv, by exact_mod_cast hpr.trans_eq hr'_eq.symm,
    ⟨gagliardoNirenbergExponent_nonneg hr_pos hq0 hqp_real fun _ ↦ hqp_real.trans hpr,
     gagliardoNirenbergExponent_le_one hr_pos hq0 hqp_real fun _ ↦ hpr⟩, ?_⟩
  by_cases hden0 : (n : ℝ) * r - q * ((n : ℝ) - r) = 0
  · have hq_eq : (q : ℝ) = sobolevCriticalExponent n r := by
      rw [sobolevCriticalExponent_of_ne hnr.ne, eq_div_iff (sub_pos.mpr hnr).ne']; linarith
    have hqp_eq : q = p := le_antisymm hqp (by exact_mod_cast hpr.trans_eq hq_eq.symm)
    subst hqp_eq; simp [gagliardoNirenbergExponent, hden0]
  · rw [hr'_eq]
    exact inv_eq_sub_mul_inv_add_mul_inv_sobolevCritical (Nat.cast_ne_zero.mp hn_real.ne')
      (hq0.trans_le hqp_real).ne' hq0.ne' hr_pos.ne' hnr.ne hden0

/-- Expresses `∫ ‖f x‖ ^ (s : ℝ) ∂μ` as `(eLpNorm f s μ).toReal ^ (s : ℝ)` for `s > 0`. -/
theorem integral_norm_rpow_eq_toReal_eLpNorm {E G : Type*} [MeasurableSpace E] (μ : Measure E)
    [NormedAddCommGroup G] {f : E → G} {s : ℝ≥0} (hs : s ≠ 0) (hf : AEStronglyMeasurable f μ) :
    ∫ x, ‖f x‖ ^ (s : ℝ) ∂μ = (eLpNorm f s μ).toReal ^ (s : ℝ) := by
  rw [toReal_eLpNorm, lpNorm_nnreal_eq_integral_norm_rpow hs hf,
    Real.rpow_inv_rpow (integral_nonneg fun _ ↦ by positivity) (NNReal.coe_ne_zero.mpr hs)]

/-- Converts a finite-valued `.toReal` multiplicative `eLpNorm` bound for `u : E → ℝ` into
integrability of `|u|^p` and the corresponding scalar Lebesgue integral inequality. -/
theorem integral_abs_rpow_le_of_toReal_eLpNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) {p q r : ℝ≥0} {u : E → ℝ} {K θ : ℝ}
    (hK : 0 ≤ K) (hp_pos : 0 < p) (hq : 0 < q) (hr_pos : 0 < r)
    (hu_meas : AEStronglyMeasurable u μ) (hdu_meas : AEStronglyMeasurable (fderiv ℝ u) μ)
    (hmem_p : MemLp u p μ)
    (hle : (eLpNorm u p μ).toReal ≤
      K * (eLpNorm u q μ).toReal ^ (1 - θ) * (eLpNorm (fderiv ℝ u) r μ).toReal ^ θ) :
    Integrable (fun x ↦ |u x| ^ (p : ℝ)) μ ∧
      ∫ x, |u x| ^ (p : ℝ) ∂μ ≤
        K ^ (p : ℝ) * (∫ x, |u x| ^ (q : ℝ) ∂μ) ^ ((p : ℝ) * (1 - θ) / (q : ℝ)) *
          (∫ x, ‖fderiv ℝ u x‖ ^ (r : ℝ) ∂μ) ^ ((p : ℝ) * θ / (r : ℝ)) := by
  refine ⟨by simpa [Real.norm_eq_abs] using
    hmem_p.integrable_norm_rpow (ENNReal.coe_ne_zero.mpr hp_pos.ne') ENNReal.coe_ne_top, ?_⟩
  rw [show ∫ x, |u x| ^ (p : ℝ) ∂μ = (eLpNorm u p μ).toReal ^ (p : ℝ) by
    simpa [Real.norm_eq_abs] using integral_norm_rpow_eq_toReal_eLpNorm μ hp_pos.ne' hu_meas]
  refine (Real.rpow_le_rpow ENNReal.toReal_nonneg hle (NNReal.coe_nonneg p)).trans_eq ?_
  rw [Real.mul_rpow (mul_nonneg hK (Real.rpow_nonneg ENNReal.toReal_nonneg _))
        (Real.rpow_nonneg ENNReal.toReal_nonneg _),
    Real.mul_rpow hK (Real.rpow_nonneg ENNReal.toReal_nonneg _),
    ← Real.rpow_mul ENNReal.toReal_nonneg, ← Real.rpow_mul ENNReal.toReal_nonneg,
    show ∫ x, |u x| ^ (q : ℝ) ∂μ = (eLpNorm u q μ).toReal ^ (q : ℝ) by
      simpa [Real.norm_eq_abs] using integral_norm_rpow_eq_toReal_eLpNorm μ hq.ne' hu_meas,
    integral_norm_rpow_eq_toReal_eLpNorm μ hr_pos.ne' hdu_meas,
    ← Real.rpow_mul ENNReal.toReal_nonneg, ← Real.rpow_mul ENNReal.toReal_nonneg]
  have := NNReal.coe_ne_zero.mpr hq.ne'
  have := NNReal.coe_ne_zero.mpr hr_pos.ne'
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl ?_) ?_ <;> congr 1 <;> field_simp

private lemma eLpNorm_interp_of_sobolev {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Measure E)
    {C : ℝ≥0} {p q r r' : ℝ≥0} {θ : ℝ} (hq : 0 < q) (hqp : q ≤ p) (hpr' : p ≤ r')
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hrel : (p : ℝ)⁻¹ = (1 - θ) * (q : ℝ)⁻¹ + θ * (r' : ℝ)⁻¹)
    {u : E → F} (hgns : eLpNorm u r' μ ≤ C * eLpNorm (fderiv ℝ u) r μ) :
    eLpNorm u p μ ≤ (C : ℝ≥0∞) ^ θ * eLpNorm u q μ ^ (1 - θ) * eLpNorm (fderiv ℝ u) r μ ^ θ := by
  have hp := hq.trans_le hqp
  calc eLpNorm u p μ ≤ eLpNorm u q μ ^ (1 - θ) * eLpNorm u r' μ ^ θ :=
        eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow hθ
          (inv_coe_eq_ofReal_interp hp hq (hp.trans_le hpr') hθ.1 hθ.2 hrel)
    _ ≤ eLpNorm u q μ ^ (1 - θ) * ((C : ℝ≥0∞) * eLpNorm (fderiv ℝ u) r μ) ^ θ := by
        gcongr; exact hθ.1
    _ = (C : ℝ≥0∞) ^ θ * eLpNorm u q μ ^ (1 - θ) * eLpNorm (fderiv ℝ u) r μ ^ θ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hθ.1]; ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Whole-space multiplicative Gagliardo--Nirenberg inequality (Hilbert codomain)** for
`1 ≤ r < n` and `0 < q ≤ p ≤ r*`, requiring only `ContDiff ℝ 1 u` and `MemLp u q μ`. -/
theorem eLpNorm_le_mul_rpow_fderiv_gagliardoNirenberg
    {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] {p q r : ℝ≥0} {u : E → F'}
    (hu : ContDiff ℝ 1 u) (hmem : MemLp u q μ) (hr : 1 ≤ r) (hnr : (r : ℝ) < finrank ℝ E)
    (hq : 0 < q) (hqp : q ≤ p) (hpr : (p : ℝ) ≤ sobolevCriticalExponent (finrank ℝ E) r) :
    eLpNorm u p μ ≤
      (eLpNormLESNormFDerivOfEqInnerConst μ r : ℝ≥0∞) ^
          gagliardoNirenbergExponent (finrank ℝ E) p q r *
        eLpNorm u q μ ^ (1 - gagliardoNirenbergExponent (finrank ℝ E) p q r) *
        eLpNorm (fderiv ℝ u) r μ ^ gagliardoNirenbergExponent (finrank ℝ E) p q r := by
  obtain ⟨r', hr'_inv, hpr', hθ, hrel⟩ := gn_interp_params hr hnr hq hqp hpr
  exact eLpNorm_interp_of_sobolev μ hq hqp hpr' hθ hrel
    (eLpNorm_le_eLpNorm_fderiv_of_eq_inner_of_memLp_le μ hu hmem hr hnr hr'_inv hq (hqp.trans hpr'))

/-- Compact-support corollary of `eLpNorm_le_mul_rpow_fderiv_gagliardoNirenberg`. -/
theorem eLpNorm_le_mul_rpow_fderiv_gagliardoNirenberg_of_hasCompactSupport
    {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] {p q r : ℝ≥0} {u : E → F'}
    (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u) (hr : 1 ≤ r) (hnr : (r : ℝ) < finrank ℝ E)
    (hq : 0 < q) (hqp : q ≤ p) (hpr : (p : ℝ) ≤ sobolevCriticalExponent (finrank ℝ E) r) :
    eLpNorm u p μ ≤
      (eLpNormLESNormFDerivOfEqInnerConst μ r : ℝ≥0∞) ^
          gagliardoNirenbergExponent (finrank ℝ E) p q r *
        eLpNorm u q μ ^ (1 - gagliardoNirenbergExponent (finrank ℝ E) p q r) *
        eLpNorm (fderiv ℝ u) r μ ^ gagliardoNirenbergExponent (finrank ℝ E) p q r :=
  eLpNorm_le_mul_rpow_fderiv_gagliardoNirenberg μ hu
    (hu.continuous.memLp_of_hasCompactSupport huc) hr hnr hq hqp hpr

/-- **Whole-space Gagliardo--Nirenberg inequality (finite-dimensional Banach codomain)** for
`1 ≤ r < n` and `0 < q ≤ p ≤ r*`, requiring only `ContDiff ℝ 1 u` and `MemLp u q μ`. -/
theorem eLpNorm_le_mul_rpow_fderiv_gagliardoNirenberg_of_finiteDimensional
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {p q r : ℝ≥0} {u : E → F} (hu : ContDiff ℝ 1 u) (hmem : MemLp u q μ) (hr : 1 ≤ r)
    (hnr : (r : ℝ) < finrank ℝ E) (hq : 0 < q) (hqp : q ≤ p)
    (hpr : (p : ℝ) ≤ sobolevCriticalExponent (finrank ℝ E) r) :
    eLpNorm u p μ ≤
      (SNormLESNormFDerivOfEqConst F μ r : ℝ≥0∞) ^
          gagliardoNirenbergExponent (finrank ℝ E) p q r *
        eLpNorm u q μ ^ (1 - gagliardoNirenbergExponent (finrank ℝ E) p q r) *
        eLpNorm (fderiv ℝ u) r μ ^ gagliardoNirenbergExponent (finrank ℝ E) p q r := by
  obtain ⟨r', hr'_inv, hpr', hθ, hrel⟩ := gn_interp_params hr hnr hq hqp hpr
  exact eLpNorm_interp_of_sobolev μ hq hqp hpr' hθ hrel
    (eLpNorm_le_eLpNorm_fderiv_of_eq_of_memLp_le μ hu hmem hr hnr hr'_inv hq (hqp.trans hpr'))

/-- `MemSobolevW1 u q r μ` implies `MemLp u p μ` up to the critical exponent `r*` (`1 ≤ r < n`). -/
theorem MemSobolevW1.memLp_of_le {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
    {p q r : ℝ≥0} {u : E → F'} (hu : MemSobolevW1 u q r μ) (hr : 1 ≤ r)
    (hnr : (r : ℝ) < finrank ℝ E) (hq : 0 < q) (hqp : q ≤ p)
    (hpr : (p : ℝ) ≤ sobolevCriticalExponent (finrank ℝ E) r) : MemLp u p μ := by
  obtain ⟨r', hr'_inv, hpr', -, -⟩ := gn_interp_params hr hnr hq hqp hpr
  have hmem_r' : MemLp u r' μ :=
    (memLp_iff_eLpNorm_of_pos (ENNReal.coe_pos.mpr (hq.trans_le (hqp.trans hpr')))).mpr
      ((eLpNorm_le_eLpNorm_fderiv_of_eq_inner_of_memLp_le μ hu.contDiff hu.memLp hr hnr hr'_inv hq
        (hqp.trans hpr')).trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top hu.memLp_fderiv.eLpNorm_lt_top))
  exact hu.memLp.of_le_of_le hmem_r'
    (ENNReal.coe_ne_zero.mpr hq.ne') (ENNReal.coe_le_coe.mpr hqp) (ENNReal.coe_le_coe.mpr hpr')

/-- Real-valued `.toReal` whole-space Gagliardo--Nirenberg inequality under `MemSobolevW1`. -/
theorem toReal_eLpNorm_le_mul_rpow_fderiv_gagliardoNirenberg
    {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] {p q r : ℝ≥0} {u : E → F'}
    (hu : MemSobolevW1 u q r μ) (hr : 1 ≤ r) (hnr : (r : ℝ) < finrank ℝ E)
    (hq : 0 < q) (hqp : q ≤ p) (hpr : (p : ℝ) ≤ sobolevCriticalExponent (finrank ℝ E) r) :
    (eLpNorm u p μ).toReal ≤
      (eLpNormLESNormFDerivOfEqInnerConst μ r : ℝ) ^
          gagliardoNirenbergExponent (finrank ℝ E) p q r *
        (eLpNorm u q μ).toReal ^ (1 - gagliardoNirenbergExponent (finrank ℝ E) p q r) *
        (eLpNorm (fderiv ℝ u) r μ).toReal ^ gagliardoNirenbergExponent (finrank ℝ E) p q r := by
  obtain ⟨-, -, -, hθ, -⟩ := gn_interp_params hr hnr hq hqp hpr
  have hrhs : (eLpNormLESNormFDerivOfEqInnerConst μ r : ℝ≥0∞) ^
      gagliardoNirenbergExponent (finrank ℝ E) p q r *
      eLpNorm u q μ ^ (1 - gagliardoNirenbergExponent (finrank ℝ E) p q r) *
      eLpNorm (fderiv ℝ u) r μ ^ gagliardoNirenbergExponent (finrank ℝ E) p q r ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hθ.1 ENNReal.coe_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hθ.2) hu.memLp.eLpNorm_ne_top))
      (ENNReal.rpow_ne_top_of_nonneg hθ.1 hu.memLp_fderiv.eLpNorm_ne_top)
  have hreal := ENNReal.toReal_mono hrhs
    (eLpNorm_le_mul_rpow_fderiv_gagliardoNirenberg μ hu.contDiff hu.memLp hr hnr hq hqp hpr)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ← ENNReal.toReal_rpow, ENNReal.coe_toReal] at hreal

/-- Whole-space scalar Gagliardo--Nirenberg integral inequality for `u : E → ℝ` (`1 ≤ r < n`). -/
theorem integral_abs_rpow_le_gagliardoNirenberg
    {p q r : ℝ≥0} {u : E → ℝ} (hu : MemSobolevW1 u q r μ) (hr : 1 ≤ r)
    (hnr : (r : ℝ) < finrank ℝ E) (hq : 0 < q) (hqp : q ≤ p)
    (hpr : (p : ℝ) ≤ sobolevCriticalExponent (finrank ℝ E) r) :
    Integrable (fun x ↦ |u x| ^ (p : ℝ)) μ ∧
      ∫ x, |u x| ^ (p : ℝ) ∂μ ≤
        (eLpNormLESNormFDerivOfEqInnerConst μ r : ℝ) ^
            ((p : ℝ) * gagliardoNirenbergExponent (finrank ℝ E) p q r) *
          (∫ x, |u x| ^ (q : ℝ) ∂μ) ^
            ((p : ℝ) * (1 - gagliardoNirenbergExponent (finrank ℝ E) p q r) / (q : ℝ)) *
          (∫ x, ‖fderiv ℝ u x‖ ^ (r : ℝ) ∂μ) ^
            ((p : ℝ) * gagliardoNirenbergExponent (finrank ℝ E) p q r / (r : ℝ)) := by
  have h := integral_abs_rpow_le_of_toReal_eLpNorm μ (Real.rpow_nonneg NNReal.zero_le_coe _)
    (hq.trans_le hqp) hq (zero_lt_one.trans_le hr) hu.contDiff.continuous.aestronglyMeasurable
    (hu.contDiff.continuous_fderiv one_ne_zero).aestronglyMeasurable
    (hu.memLp_of_le μ hr hnr hq hqp hpr)
    (toReal_eLpNorm_le_mul_rpow_fderiv_gagliardoNirenberg μ hu hr hnr hq hqp hpr)
  refine ⟨h.1, h.2.trans_eq ?_⟩
  rw [← Real.rpow_mul NNReal.zero_le_coe, mul_comm (gagliardoNirenbergExponent _ _ _ _)]

/-- Compact-support scalar Gagliardo--Nirenberg integral inequality on whole space. -/
theorem integral_abs_rpow_le_gagliardoNirenberg_of_hasCompactSupport
    {p q r : ℝ≥0} {u : E → ℝ} (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u)
    (hr : 1 ≤ r) (hnr : (r : ℝ) < finrank ℝ E) (hq : 0 < q) (hqp : q ≤ p)
    (hpr : (p : ℝ) ≤ sobolevCriticalExponent (finrank ℝ E) r) :
    Integrable (fun x ↦ |u x| ^ (p : ℝ)) μ ∧
      ∫ x, |u x| ^ (p : ℝ) ∂μ ≤
        (eLpNormLESNormFDerivOfEqInnerConst μ r : ℝ) ^
            ((p : ℝ) * gagliardoNirenbergExponent (finrank ℝ E) p q r) *
          (∫ x, |u x| ^ (q : ℝ) ∂μ) ^
            ((p : ℝ) * (1 - gagliardoNirenbergExponent (finrank ℝ E) p q r) / (q : ℝ)) *
          (∫ x, ‖fderiv ℝ u x‖ ^ (r : ℝ) ∂μ) ^
            ((p : ℝ) * gagliardoNirenbergExponent (finrank ℝ E) p q r / (r : ℝ)) :=
  integral_abs_rpow_le_gagliardoNirenberg μ (memSobolevW1_of_hasCompactSupport hu huc q r)
    hr hnr hq hqp hpr

end WholeSpaceGagliardoNirenberg

/-! ### Del Pino--Dolbeault exponents and functional equivalence bridge -/

section DelPinoDolbeault

/-- Del Pino--Dolbeault parameter `q = 1 / (2p - 1)`, guarded by `0` at `2p - 1 = 0`. -/
@[expose] def delPinoDolbeaultQ (p : ℝ) : ℝ := if 2 * p - 1 = 0 then 0 else 1 / (2 * p - 1)

theorem delPinoDolbeaultQ_def (p : ℝ) :
    delPinoDolbeaultQ p = if 2 * p - 1 = 0 then 0 else 1 / (2 * p - 1) := rfl

theorem delPinoDolbeaultQ_of_ne {p : ℝ} (hp : 2 * p - 1 ≠ 0) :
    delPinoDolbeaultQ p = 1 / (2 * p - 1) := by simp [delPinoDolbeaultQ, hp]

@[simp] theorem delPinoDolbeaultQ_one : delPinoDolbeaultQ 1 = 1 := by norm_num [delPinoDolbeaultQ]

/-- Positivity `0 < delPinoDolbeaultQ p` when `1 / 2 < p`. -/
theorem delPinoDolbeaultQ_pos {p : ℝ} (hp : 1 / 2 < p) : 0 < delPinoDolbeaultQ p := by
  have h : 0 < 2 * p - 1 := by linarith
  rw [delPinoDolbeaultQ_of_ne h.ne']; exact one_div_pos.mpr h

/-- Recovers `p = (q + 1) / (2 * q)` from `q = delPinoDolbeaultQ p`. -/
theorem add_one_div_two_mul_delPinoDolbeaultQ {p : ℝ} (hp : 2 * p - 1 ≠ 0) :
    (delPinoDolbeaultQ p + 1) / (2 * delPinoDolbeaultQ p) = p := by
  rw [delPinoDolbeaultQ_of_ne hp]; field_simp; ring

/-- Subcritical Del Pino--Dolbeault exponent `(n / q) * (q - 1) / (n + 2 - q * (n - 2))`. -/
@[expose] def delPinoDolbeaultThetaSub (n : ℕ) (q : ℝ) : ℝ :=
  if q = 0 ∨ (n : ℝ) + 2 - q * ((n : ℝ) - 2) = 0 then 0
  else (n : ℝ) / q * (q - 1) / ((n : ℝ) + 2 - q * ((n : ℝ) - 2))

theorem delPinoDolbeaultThetaSub_def (n : ℕ) (q : ℝ) :
    delPinoDolbeaultThetaSub n q = if q = 0 ∨ (n : ℝ) + 2 - q * ((n : ℝ) - 2) = 0 then 0
      else (n : ℝ) / q * (q - 1) / ((n : ℝ) + 2 - q * ((n : ℝ) - 2)) := rfl

theorem delPinoDolbeaultThetaSub_of_ne {n : ℕ} {q : ℝ} (hq : q ≠ 0)
    (hden : (n : ℝ) + 2 - q * ((n : ℝ) - 2) ≠ 0) :
    delPinoDolbeaultThetaSub n q = (n : ℝ) / q * (q - 1) / ((n : ℝ) + 2 - q * ((n : ℝ) - 2)) := by
  simp [delPinoDolbeaultThetaSub, hq, hden]

@[simp] theorem delPinoDolbeaultThetaSub_one (n : ℕ) : delPinoDolbeaultThetaSub n 1 = 0 := by
  simp [delPinoDolbeaultThetaSub]

/-- Identification of `delPinoDolbeaultThetaSub n q` with `gagliardoNirenbergExponent`. -/
theorem delPinoDolbeaultThetaSub_eq_gagliardoNirenbergExponent (n : ℕ) (q : ℝ) :
    delPinoDolbeaultThetaSub n q = gagliardoNirenbergExponent n (2 * q) (q + 1) 2 := by
  have heq : (n : ℝ) * 2 - (q + 1) * ((n : ℝ) - 2) = (n : ℝ) + 2 - q * ((n : ℝ) - 2) := by ring
  by_cases hq : q = 0; · subst hq; simp [delPinoDolbeaultThetaSub, gagliardoNirenbergExponent]
  by_cases hden : (n : ℝ) + 2 - q * ((n : ℝ) - 2) = 0
  · simp [delPinoDolbeaultThetaSub, gagliardoNirenbergExponent, hden, heq.trans hden]
  · rw [delPinoDolbeaultThetaSub_of_ne hq hden,
      gagliardoNirenbergExponent_of_ne (mul_ne_zero two_ne_zero hq) two_ne_zero
        (fun h ↦ hden (heq ▸ h)), heq]; field_simp; ring

/-- Positivity `0 < delPinoDolbeaultThetaSub n q` for `1 ≤ n`, `1 < q`, and `q ≤ n / (n - 2)`. -/
theorem delPinoDolbeaultThetaSub_pos {n : ℕ} {q : ℝ} (hn : 1 ≤ n) (hq : 1 < q)
    (hqn : 2 < n → q ≤ (n : ℝ) / ((n : ℝ) - 2)) : 0 < delPinoDolbeaultThetaSub n q := by
  rw [delPinoDolbeaultThetaSub_eq_gagliardoNirenbergExponent]
  refine gagliardoNirenbergExponent_pos hn two_pos (by linarith) (by linarith) fun h2n ↦ ?_
  have hsub : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hqle := hqn (by exact_mod_cast h2n); rw [le_div_iff₀ hsub] at hqle
  rw [sobolevCriticalExponent_two (by exact_mod_cast h2n.ne'), lt_div_iff₀ hsub]; linarith

/-- Critical threshold: `delPinoDolbeaultThetaSub n (n / (n - 2)) = 1` for `2 < n`. -/
theorem delPinoDolbeaultThetaSub_threshold {n : ℕ} (hn : 2 < n) :
    delPinoDolbeaultThetaSub n ((n : ℝ) / ((n : ℝ) - 2)) = 1 := by
  have hsub : (0 : ℝ) < (n : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast hn)
  have hden : (n : ℝ) + 2 - ((n : ℝ) / ((n : ℝ) - 2)) * ((n : ℝ) - 2) ≠ 0 := by
    rw [div_mul_cancel₀ _ hsub.ne']; norm_num
  rw [delPinoDolbeaultThetaSub_of_ne (div_pos (by linarith) hsub).ne' hden,
    div_mul_cancel₀ _ hsub.ne']; field_simp; ring

/-- Supercritical Del Pino--Dolbeault exponent `n * (1 - q) / ((q + 1) * (n - q * (n - 2)))`. -/
@[expose] def delPinoDolbeaultThetaSuper (n : ℕ) (q : ℝ) : ℝ :=
  if q + 1 = 0 ∨ (n : ℝ) - q * ((n : ℝ) - 2) = 0 then 0
  else (n : ℝ) * (1 - q) / ((q + 1) * ((n : ℝ) - q * ((n : ℝ) - 2)))

theorem delPinoDolbeaultThetaSuper_def (n : ℕ) (q : ℝ) :
    delPinoDolbeaultThetaSuper n q = if q + 1 = 0 ∨ (n : ℝ) - q * ((n : ℝ) - 2) = 0 then 0
      else (n : ℝ) * (1 - q) / ((q + 1) * ((n : ℝ) - q * ((n : ℝ) - 2))) := rfl

theorem delPinoDolbeaultThetaSuper_of_ne {n : ℕ} {q : ℝ} (hq : q + 1 ≠ 0)
    (hden : (n : ℝ) - q * ((n : ℝ) - 2) ≠ 0) : delPinoDolbeaultThetaSuper n q =
      (n : ℝ) * (1 - q) / ((q + 1) * ((n : ℝ) - q * ((n : ℝ) - 2))) := by
  simp [delPinoDolbeaultThetaSuper, hq, hden]

@[simp] theorem delPinoDolbeaultThetaSuper_one (n : ℕ) : delPinoDolbeaultThetaSuper n 1 = 0 := by
  simp [delPinoDolbeaultThetaSuper]

/-- Identification of `delPinoDolbeaultThetaSuper n q` with `gagliardoNirenbergExponent`. -/
theorem delPinoDolbeaultThetaSuper_eq_gagliardoNirenbergExponent (n : ℕ) (q : ℝ) :
    delPinoDolbeaultThetaSuper n q = gagliardoNirenbergExponent n (q + 1) (2 * q) 2 := by
  have heq : (n : ℝ) * 2 - 2 * q * ((n : ℝ) - 2) = 2 * ((n : ℝ) - q * ((n : ℝ) - 2)) := by ring
  by_cases hq : q + 1 = 0; · simp [delPinoDolbeaultThetaSuper, gagliardoNirenbergExponent, hq]
  by_cases hden : (n : ℝ) - q * ((n : ℝ) - 2) = 0
  · simp [delPinoDolbeaultThetaSuper, gagliardoNirenbergExponent, hden,
      show (n : ℝ) * 2 - 2 * q * ((n : ℝ) - 2) = 0 by rw [heq, hden, mul_zero]]
  · rw [delPinoDolbeaultThetaSuper_of_ne hq hden,
      gagliardoNirenbergExponent_of_ne hq two_ne_zero (heq ▸ mul_ne_zero two_ne_zero hden), heq]
    field_simp; ring

/-- Positivity `0 < delPinoDolbeaultThetaSuper n q` for `1 ≤ n` and `0 < q < 1`. -/
theorem delPinoDolbeaultThetaSuper_pos {n : ℕ} {q : ℝ} (hn : 1 ≤ n) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < delPinoDolbeaultThetaSuper n q := by
  rw [delPinoDolbeaultThetaSuper_eq_gagliardoNirenbergExponent]
  refine gagliardoNirenbergExponent_pos hn two_pos (by linarith) (by linarith) fun h2n ↦ ?_
  rw [sobolevCriticalExponent_two (by exact_mod_cast h2n.ne'), lt_div_iff₀ (by linarith)]; nlinarith

/-- Subcritical Del Pino--Dolbeault scaling balance identity. -/
theorem delPinoDolbeaultThetaSub_scaling_balance {n : ℕ} {q : ℝ} (hq : q ≠ 0) (hq1 : q + 1 ≠ 0)
    (hden : (n : ℝ) + 2 - q * ((n : ℝ) - 2) ≠ 0) :
    -(n : ℝ) / (2 * q) = delPinoDolbeaultThetaSub n q * (1 - (n : ℝ) / 2) +
      (1 - delPinoDolbeaultThetaSub n q) * (-(n : ℝ) / (q + 1)) := by
  rw [delPinoDolbeaultThetaSub_eq_gagliardoNirenbergExponent]
  refine neg_dim_div_eq_gagliardoNirenberg_balance (mul_ne_zero two_ne_zero hq) hq1 two_ne_zero ?_
  rwa [show (n : ℝ) * 2 - (q + 1) * ((n : ℝ) - 2) = (n : ℝ) + 2 - q * ((n : ℝ) - 2) by ring]

/-- Supercritical Del Pino--Dolbeault scaling balance identity. -/
theorem delPinoDolbeaultThetaSuper_scaling_balance {n : ℕ} {q : ℝ} (hq0 : q ≠ 0) (hq1 : q + 1 ≠ 0)
    (hden : (n : ℝ) - q * ((n : ℝ) - 2) ≠ 0) :
    -(n : ℝ) / (q + 1) = delPinoDolbeaultThetaSuper n q * (1 - (n : ℝ) / 2) +
      (1 - delPinoDolbeaultThetaSuper n q) * (-(n : ℝ) / (2 * q)) := by
  rw [delPinoDolbeaultThetaSuper_eq_gagliardoNirenbergExponent]
  refine neg_dim_div_eq_gagliardoNirenberg_balance hq1 (mul_ne_zero two_ne_zero hq0) two_ne_zero ?_
  rw [show (n : ℝ) * 2 - 2 * q * ((n : ℝ) - 2) = 2 * ((n : ℝ) - q * ((n : ℝ) - 2)) by ring]
  exact mul_ne_zero two_ne_zero hden

/-- Scalar equivalence `B ≤ (K / γ)^{θ/2} G^θ A^{1-θ} ↔ γ (B / A)^{2(1-θ)/θ} ≤ K G^2 / B^2`. -/
theorem le_const_div_rpow_iff_mul_div_rpow_le {A B G K γ θ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hG : 0 ≤ G) (hK : 0 ≤ K) (hγ : 0 < γ) (hθ0 : 0 < θ) :
    B ≤ (K / γ) ^ (θ / 2) * G ^ θ * A ^ (1 - θ) ↔
      γ * (B / A) ^ (2 * (1 - θ) / θ) ≤ K * G ^ 2 / B ^ 2 := by
  have hKγ : 0 ≤ K / γ := div_nonneg hK hγ.le
  rw [← Real.rpow_le_rpow_iff hB.le (mul_nonneg (mul_nonneg (Real.rpow_nonneg hKγ _)
      (Real.rpow_nonneg hG _)) (Real.rpow_nonneg hA.le _)) (div_pos two_pos hθ0),
    Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hKγ _) (Real.rpow_nonneg hG _))
      (Real.rpow_nonneg hA.le _), Real.mul_rpow (Real.rpow_nonneg hKγ _) (Real.rpow_nonneg hG _),
    ← Real.rpow_mul hKγ, ← Real.rpow_mul hG, ← Real.rpow_mul hA.le,
    show θ / 2 * (2 / θ) = 1 by field_simp [hθ0.ne'],
    show θ * (2 / θ) = 2 by field_simp [hθ0.ne'],
    show (1 - θ) * (2 / θ) = 2 * (1 - θ) / θ by ring, Real.rpow_one, Real.rpow_two]
  have hBA : (B / A) ^ (2 * (1 - θ) / θ) * A ^ (2 * (1 - θ) / θ) * B ^ 2 = B ^ (2 / θ) := by
    rw [Real.div_rpow hB.le hA.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hA _).ne',
      ← Real.rpow_two B, ← Real.rpow_add hB]; congr 1; field_simp [hθ0.ne']; ring
  calc B ^ (2 / θ) ≤ K / γ * G ^ 2 * A ^ (2 * (1 - θ) / θ)
      ↔ B ^ (2 / θ) * γ ≤ K * G ^ 2 * A ^ (2 * (1 - θ) / θ) := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hγ]
    _ ↔ (γ * (B / A) ^ (2 * (1 - θ) / θ)) * B ^ 2 * A ^ (2 * (1 - θ) / θ) ≤
          (K * G ^ 2) * A ^ (2 * (1 - θ) / θ) := by
          rw [show (γ * (B / A) ^ (2 * (1 - θ) / θ)) * B ^ 2 * A ^ (2 * (1 - θ) / θ) =
            B ^ (2 / θ) * γ by rw [← hBA]; ring]
    _ ↔ γ * (B / A) ^ (2 * (1 - θ) / θ) * B ^ 2 ≤ K * G ^ 2 :=
          mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hA _)
    _ ↔ γ * (B / A) ^ (2 * (1 - θ) / θ) ≤ K * G ^ 2 / B ^ 2 := (le_div_iff₀ (sq_pos_of_pos hB)).symm

/-- Subcritical Del Pino--Dolbeault scalar equivalence with
`J = (B / A) ^ (4 q (q + 1) / (n (q - 1)))` and exponent `1 - n (1 - p)`, `p = (q + 1) / (2q)`. -/
theorem delPinoDolbeaultSub_ineq_iff {n : ℕ} {q A B G K γ : ℝ}
    (hn : 1 ≤ n) (hq : 1 < q) (hqn : 2 < n → q ≤ (n : ℝ) / ((n : ℝ) - 2))
    (hA : 0 < A) (hB : 0 < B) (hG : 0 ≤ G) (hK : 0 ≤ K) (hγ : 0 < γ) :
    let θ := delPinoDolbeaultThetaSub n q; let p := (q + 1) / (2 * q)
    B ≤ (K / γ) ^ (θ / 2) * G ^ θ * A ^ (1 - θ) ↔
      γ * ((B / A) ^ (4 * q * (q + 1) / ((n : ℝ) * (q - 1)))) ^ (1 - (n : ℝ) * (1 - p)) ≤
        K * G ^ 2 / B ^ 2 := by
  intro θ p; have hθ0 : 0 < θ := delPinoDolbeaultThetaSub_pos hn hq hqn
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'; have hq1 : q - 1 ≠ 0 := (sub_pos.mpr hq).ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden : (n : ℝ) + 2 - q * ((n : ℝ) - 2) ≠ 0 := fun h0 ↦ by
    have : θ = 0 := by simp [θ, delPinoDolbeaultThetaSub, h0]
    linarith
  rw [le_const_div_rpow_iff_mul_div_rpow_le hA hB hG hK hγ hθ0,
    ← Real.rpow_mul (div_nonneg hB.le hA.le),
    show 2 * (1 - θ) / θ = 4 * q * (q + 1) / ((n : ℝ) * (q - 1)) * (1 - (n : ℝ) * (1 - p)) by
      dsimp [θ, p]; rw [delPinoDolbeaultThetaSub_of_ne hq0 hden]; field_simp; ring]

/-- Critical Sobolev threshold equivalence at `q = n / (n - 2)` (`2 < n`), where `θ = 1`. -/
theorem delPinoDolbeaultThreshold_ineq_iff {n : ℕ} {A B G K γ : ℝ} (hn : 2 < n)
    (hB : 0 < B) (hG : 0 ≤ G) (hK : 0 ≤ K) (hγ : 0 < γ) :
    let q := (n : ℝ) / ((n : ℝ) - 2); let θ := delPinoDolbeaultThetaSub n q
    θ = 1 ∧ (B ≤ (K / γ) ^ (θ / 2) * G ^ θ * A ^ (1 - θ) ↔ γ ≤ K * G ^ 2 / B ^ 2) := by
  intro q θ; have hθ1 : θ = 1 := delPinoDolbeaultThetaSub_threshold hn; refine ⟨hθ1, ?_⟩
  rw [hθ1, sub_self, Real.rpow_zero, mul_one, Real.rpow_one]
  simpa using le_const_div_rpow_iff_mul_div_rpow_le one_pos hB hG hK hγ one_pos
end DelPinoDolbeault
end MeasureTheory
end
