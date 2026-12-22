module

public import PaperLib.Analysis.OperatorAlgebraClassification.BottLinearize

import PaperLib.Analysis.CStarAlgebra.ProjectionHomotopy
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Analytic Bott Idempotent and Kaplansky Homotopy for Linear Loops

Analytic idempotent construction for elementary Bott periodicity:
1. Zero-series Cauchy integrals on the unit circle (`integral_circlePhase_div_sub_of_one_lt_norm`,
   `integral_circlePhase_div_sub_of_norm_lt_one`, and their shifted/rescaled corollaries).
2. The analytic Riesz idempotent $e = \int_0^1 \zeta x ((1 - x) + \zeta x)^{-1}\,dt$ for any
   invertible standard linear loop $(1 - x) + \zeta x$: radius independence via parametric
   differentiation and 1D FTC, idempotence $e^2 = e$ via Fubini + resolvent identity, and
   commutation $e x = x e$.
3. Singularity-free two-corner homotopy connecting `linearLoop x` to `linearLoop e`, followed by
   Kaplansky's affine orthogonalization path connecting `linearLoop e` to `linearLoop p` for a
   $*$-projection $p$ (`exists_starProjection_unitPath_linearLoop`).

## Main declarations

* Unit-circle Cauchy integrals: `circlePhase_ne_zero`, `circlePhase_sub_int`,
  `integral_circlePhase_div_sub_of_one_lt_norm`, `integral_circlePhase_div_sub_of_norm_lt_one`,
  `integral_rho_circlePhase_div_sub_of_one_lt`, `integral_mul_circlePhase_div_sub_of_norm_lt_one`.
* Analytic Riesz idempotent: `linElem`, `linInv`, `circleIdempotentAt`, `circleIdempotent`,
  `exists_annulus_linElem_isUnit`, `circleIdempotentAt_eq_circleIdempotent`,
  `isIdempotentElem_circleIdempotent`, `commute_circleIdempotent`.
* Homotopy to a $*$-projection: `isUnit_linearLoop_of_isIdempotentElem`,
  `isUnit_linearLoop_affine_circleIdempotent`, `exists_starProjection_unitPath_linearLoop`.
-/

@[expose] public section

open scoped CStarAlgebra Topology
open MeasureTheory

namespace CStarAlgebra

/-! ### Section 1: Zero-Series Geometric Cauchy Integrals -/

section CauchyIntegrals

/-- The circle phase $e^{2\pi i t}$ is nonzero for every $t \in \mathbb{R}$. -/
lemma circlePhase_ne_zero (t : ℝ) : circlePhase t ≠ 0 := fun h0 ↦ by
  have h := norm_circlePhase t
  rw [h0, norm_zero] at h
  norm_num at h

/-- Subtracting an integer $k \in \mathbb{Z}$ leaves `circlePhase` unchanged. -/
lemma circlePhase_sub_int (t : ℝ) (k : ℤ) : circlePhase (t - (k : ℝ)) = circlePhase t := by
  have hk : circlePhase (k : ℝ) = 1 := by
    have h1 := circlePhase_zpow k 1
    rw [circlePhase_one, one_zpow, mul_one] at h1
    exact h1.symm
  rw [circlePhase_sub, hk, inv_one, mul_one]

/-- For $w \in \mathbb{C}$ with $\|w\| > 1$,
$\int_0^1 \frac{e^{2\pi i t}}{w - e^{2\pi i t}}\,dt = 0$. -/
theorem integral_circlePhase_div_sub_of_one_lt_norm {w : ℂ} (hw : 1 < ‖w‖) :
    ∫ t in (0 : ℝ)..1, circlePhase t / (w - circlePhase t) = 0 := by
  have hw0 : w ≠ 0 := fun h ↦ by rw [h, norm_zero] at hw; linarith
  have hden_lb : ∀ t : ℝ, ‖w‖ - 1 ≤ ‖w - circlePhase t‖ := fun t ↦ by
    have h := norm_sub_norm_le w (circlePhase t)
    rw [norm_circlePhase] at h
    exact h
  have hden_ne : ∀ t : ℝ, w - circlePhase t ≠ 0 := fun t h0 ↦ by
    have := hden_lb t
    rw [h0, norm_zero] at this
    linarith
  have hf_cont : Continuous fun t : ℝ ↦ circlePhase t / (w - circlePhase t) :=
    continuous_circlePhase.div (continuous_const.sub continuous_circlePhase) hden_ne
  let S : ℕ → ℝ → ℂ := fun N t ↦ ∑ k ∈ Finset.range N, (circlePhase t / w) ^ (k + 1)
  have h_alg : ∀ N t,
      circlePhase t / (w - circlePhase t) - S N t =
        (circlePhase t / (w - circlePhase t)) * (circlePhase t / w) ^ N := by
    intro N t
    induction N with
    | zero => simp [S]
    | succ N ih =>
      simp only [S, Finset.sum_range_succ] at ih ⊢
      rw [sub_add_eq_sub_sub, ih, pow_succ', ← sub_mul]
      have h1 : circlePhase t / (w - circlePhase t) - circlePhase t / w =
          (circlePhase t / (w - circlePhase t)) * (circlePhase t / w) := by
        have hd := hden_ne t
        field_simp [hw0, hd]
        ring
      rw [h1, mul_assoc]
  have hS_cont : ∀ N, Continuous (S N) := fun N ↦
    continuous_finsetSum _ fun k _ ↦ (continuous_circlePhase.div_const w).pow (k + 1)
  have hS_int : ∀ N, ∫ t in (0 : ℝ)..1, S N t = 0 := fun N ↦ by
    dsimp only [S]
    have hci : ∀ k ∈ Finset.range N,
        IntervalIntegrable (fun t : ℝ ↦ (circlePhase t / w) ^ (k + 1)) volume 0 1 := fun k _ ↦
      ((continuous_circlePhase.div_const w).pow (k + 1)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_finsetSum hci]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hrew : (fun t : ℝ ↦ (circlePhase t / w) ^ (k + 1)) =
        fun t : ℝ ↦ (w ^ (k + 1))⁻¹ * circlePhase t ^ ((k + 1 : ℕ) : ℤ) := by
      funext t
      rw [div_pow, div_eq_mul_inv, mul_comm, zpow_natCast]
    rw [hrew, intervalIntegral.integral_const_mul, integral_circlePhase_zpow]
    have hne : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
    simp only [hne, ↓reduceIte, mul_zero]
  have hbound : ∀ N : ℕ, ‖∫ t in (0 : ℝ)..1, circlePhase t / (w - circlePhase t)‖ ≤
      (‖w‖ - 1)⁻¹ * (‖w‖⁻¹) ^ N := fun N ↦ by
    have hdiff : ∫ t in (0 : ℝ)..1, circlePhase t / (w - circlePhase t) =
        ∫ t in (0 : ℝ)..1, (circlePhase t / (w - circlePhase t) - S N t) := by
      rw [intervalIntegral.integral_sub (hf_cont.intervalIntegrable 0 1)
        ((hS_cont N).intervalIntegrable 0 1), hS_int N, sub_zero]
    rw [hdiff]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t : ℝ ↦ circlePhase t / (w - circlePhase t) - S N t)
      (a := (0 : ℝ)) (b := 1) (C := (‖w‖ - 1)⁻¹ * (‖w‖⁻¹) ^ N) fun t _ ↦ by
        rw [h_alg N t, norm_mul, norm_div, norm_circlePhase, norm_pow, norm_div,
          norm_circlePhase, one_div, one_div]
        have hinv : ‖w - circlePhase t‖⁻¹ ≤ (‖w‖ - 1)⁻¹ :=
          inv_anti₀ (by linarith) (hden_lb t)
        exact mul_le_mul_of_nonneg_right hinv (by positivity)
    simpa using hle
  have htend : Filter.Tendsto (fun N : ℕ ↦ (‖w‖ - 1)⁻¹ * (‖w‖⁻¹) ^ N)
      Filter.atTop (𝓝 ((‖w‖ - 1)⁻¹ * 0)) := by
    refine Filter.Tendsto.const_mul _ (tendsto_pow_atTop_nhds_zero_of_lt_one ?_ ?_)
    · positivity
    · exact inv_lt_one_of_one_lt₀ hw
  rw [mul_zero] at htend
  have hle0 : ‖∫ t in (0 : ℝ)..1, circlePhase t / (w - circlePhase t)‖ ≤ 0 :=
    ge_of_tendsto htend (Filter.Eventually.of_forall hbound)
  exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))

/-- For $w \in \mathbb{C}$ with $\|w\| < 1$,
$\int_0^1 \frac{e^{2\pi i t}}{e^{2\pi i t} - w}\,dt = 1$. -/
theorem integral_circlePhase_div_sub_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) :
    ∫ t in (0 : ℝ)..1, circlePhase t / (circlePhase t - w) = 1 := by
  have hden_lb : ∀ t : ℝ, 1 - ‖w‖ ≤ ‖circlePhase t - w‖ := fun t ↦ by
    have h := norm_sub_norm_le (circlePhase t) w
    rw [norm_circlePhase] at h
    exact h
  have hden_ne : ∀ t : ℝ, circlePhase t - w ≠ 0 := fun t h0 ↦ by
    have := hden_lb t
    rw [h0, norm_zero] at this
    linarith
  have hf_cont : Continuous fun t : ℝ ↦ circlePhase t / (circlePhase t - w) :=
    continuous_circlePhase.div (continuous_circlePhase.sub continuous_const) hden_ne
  let T : ℕ → ℝ → ℂ := fun N t ↦ ∑ k ∈ Finset.range (N + 1), (w / circlePhase t) ^ k
  have h_alg : ∀ N t,
      circlePhase t / (circlePhase t - w) - T N t =
        (circlePhase t / (circlePhase t - w)) * (w / circlePhase t) ^ (N + 1) := by
    intro N t
    induction N with
    | zero =>
      have h0 : T 0 t = 1 := by simp [T]
      rw [h0, zero_add, pow_one]
      have hd := hden_ne t
      have hz := circlePhase_ne_zero t
      field_simp [hd, hz]
      ring
    | succ N ih =>
      simp only [T, Finset.sum_range_succ] at ih ⊢
      rw [sub_add_eq_sub_sub, ih, ← sub_one_mul]
      have h1 : circlePhase t / (circlePhase t - w) - 1 = w / (circlePhase t - w) := by
        have hd := hden_ne t
        field_simp [hd]
        ring
      rw [h1, pow_succ]
      have hd := hden_ne t
      have hz := circlePhase_ne_zero t
      have h2 : w / (circlePhase t - w) =
          (circlePhase t / (circlePhase t - w)) * (w / circlePhase t) := by
        field_simp [hd, hz]
      rw [h2]
      ring
  have hT_cont : ∀ N, Continuous (T N) := fun N ↦
    continuous_finsetSum _ fun k _ ↦
      (continuous_const.div continuous_circlePhase circlePhase_ne_zero).pow k
  have hT_int : ∀ N, ∫ t in (0 : ℝ)..1, T N t = 1 := fun N ↦ by
    dsimp only [T]
    have hci : ∀ k ∈ Finset.range (N + 1),
        IntervalIntegrable (fun t : ℝ ↦ (w / circlePhase t) ^ k) volume 0 1 := fun k _ ↦
      ((continuous_const.div continuous_circlePhase circlePhase_ne_zero).pow k).intervalIntegrable
        0 1
    rw [intervalIntegral.integral_finsetSum hci]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      have hrew : (fun t : ℝ ↦ (w / circlePhase t) ^ k) =
          fun t : ℝ ↦ w ^ k * circlePhase t ^ (-(k : ℤ)) := by
        funext t
        rw [div_pow, div_eq_mul_inv, zpow_neg, zpow_natCast]
      rw [hrew, intervalIntegral.integral_const_mul, integral_circlePhase_zpow]
      have hneg : -(k : ℤ) ≠ 0 := by omega
      simp [hneg]
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ N)) h0
  have hbound : ∀ N : ℕ,
      ‖(∫ t in (0 : ℝ)..1, circlePhase t / (circlePhase t - w)) - 1‖ ≤
        (1 - ‖w‖)⁻¹ * ‖w‖ ^ (N + 1) := fun N ↦ by
    have hdiff : (∫ t in (0 : ℝ)..1, circlePhase t / (circlePhase t - w)) - 1 =
        ∫ t in (0 : ℝ)..1, (circlePhase t / (circlePhase t - w) - T N t) := by
      rw [intervalIntegral.integral_sub (hf_cont.intervalIntegrable 0 1)
        ((hT_cont N).intervalIntegrable 0 1), hT_int N]
    rw [hdiff]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t : ℝ ↦ circlePhase t / (circlePhase t - w) - T N t)
      (a := (0 : ℝ)) (b := 1) (C := (1 - ‖w‖)⁻¹ * ‖w‖ ^ (N + 1)) fun t _ ↦ by
        rw [h_alg N t, norm_mul, norm_div, norm_circlePhase, norm_pow, norm_div,
          norm_circlePhase, div_one, one_div]
        have hinv : ‖circlePhase t - w‖⁻¹ ≤ (1 - ‖w‖)⁻¹ :=
          inv_anti₀ (by linarith) (hden_lb t)
        exact mul_le_mul_of_nonneg_right hinv (by positivity)
    simpa using hle
  have htend : Filter.Tendsto (fun N : ℕ ↦ (1 - ‖w‖)⁻¹ * ‖w‖ ^ (N + 1))
      Filter.atTop (𝓝 ((1 - ‖w‖)⁻¹ * 0)) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg w) hw
    exact Filter.Tendsto.const_mul _ (hpow.comp (Filter.tendsto_add_atTop_nat 1))
  rw [mul_zero] at htend
  have hle0 : ‖(∫ t in (0 : ℝ)..1, circlePhase t / (circlePhase t - w)) - 1‖ ≤ 0 :=
    ge_of_tendsto htend (Filter.Eventually.of_forall hbound)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _)))

/-- Rescaled interior Cauchy integral: for $\rho > 1$ and $\|z\| = 1$,
$\int_0^1 \frac{\rho e^{2\pi i s}}{\rho e^{2\pi i s} - z}\,ds = 1$. -/
theorem integral_rho_circlePhase_div_sub_of_one_lt {ρ : ℝ} (hρ : 1 < ρ) {z : ℂ}
    (hz : ‖z‖ = 1) :
    ∫ s in (0 : ℝ)..1,
      ((ρ : ℂ) * circlePhase s) / ((ρ : ℂ) * circlePhase s - z) = 1 := by
  have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hw : ‖z / (ρ : ℂ)‖ < 1 := by
    rw [norm_div, hz, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ ρ), one_div]
    exact inv_lt_one_of_one_lt₀ hρ
  have hrew : (fun s : ℝ ↦ ((ρ : ℂ) * circlePhase s) / ((ρ : ℂ) * circlePhase s - z)) =
      fun s : ℝ ↦ circlePhase s / (circlePhase s - z / (ρ : ℂ)) := by
    funext s
    have h1 : (ρ : ℂ) * circlePhase s - z = (ρ : ℂ) * (circlePhase s - z / (ρ : ℂ)) := by
      rw [mul_sub, mul_div_cancel₀ _ hρ_ne]
    rw [h1, mul_div_mul_left _ _ hρ_ne]
  rw [hrew]
  exact integral_circlePhase_div_sub_of_norm_lt_one hw

/-- Singularity-free exterior Cauchy integral: for $\|c\| < 1$ and $\|z\| = 1$,
$\int_0^1 \frac{c e^{2\pi i t}}{z - c e^{2\pi i t}}\,dt = 0$. -/
theorem integral_mul_circlePhase_div_sub_of_norm_lt_one {c z : ℂ} (hc : ‖c‖ < 1)
    (hz : ‖z‖ = 1) :
    ∫ t in (0 : ℝ)..1, (c * circlePhase t) / (z - c * circlePhase t) = 0 := by
  by_cases hc0 : c = 0
  · subst hc0; simp
  · have hw : 1 < ‖z / c‖ := by
      rw [norm_div, hz, one_div]
      exact one_lt_inv₀ (norm_pos_iff.mpr hc0) |>.mpr hc
    have hrew : (fun t : ℝ ↦ (c * circlePhase t) / (z - c * circlePhase t)) =
        fun t : ℝ ↦ circlePhase t / (z / c - circlePhase t) := by
      funext t
      have h1 : z - c * circlePhase t = c * (z / c - circlePhase t) := by
        rw [mul_sub, mul_div_cancel₀ _ hc0]
      rw [h1, mul_div_mul_left _ _ hc0]
    rw [hrew]
    exact integral_circlePhase_div_sub_of_one_lt_norm hw

end CauchyIntegrals

/-! ### Section 2: Analytic Circle Idempotent for Invertible Standard Linear Loops -/

section AnalyticIdempotent

variable {B : Type*} [CStarAlgebra B]

/-- Linear pencil $a(r, t) = (1 - x) + r e^{2\pi i t} x$. -/
noncomputable def linElem (x : B) (r t : ℝ) : B :=
  (1 - x) + ((r : ℂ) * circlePhase t) • x

/-- At radius $1$ and phase $t = 0$, the linear pencil evaluates to $1$. -/
@[simp] lemma linElem_one_zero (x : B) : linElem x 1 0 = 1 := by
  simp [linElem]

/-- Resolvent $a(r, t)^{-1}$ via `Ring.inverse`. -/
noncomputable def linInv (x : B) (r t : ℝ) : B :=
  Ring.inverse (linElem x r t)

/-- At radius $1$ and phase $t = 0$, the resolvent `linInv` evaluates to $1$. -/
@[simp] lemma linInv_one_zero (x : B) : linInv x 1 0 = 1 := by
  simp [linInv]

/-- Circle contour integral $E(r) = \int_0^1 r e^{2\pi i t} x a(r, t)^{-1}\,dt$. -/
noncomputable def circleIdempotentAt (x : B) (r : ℝ) : B :=
  ∫ t in (0 : ℝ)..1, (((r : ℂ) * circlePhase t) • (x * linInv x r t))

/-- The analytic Riesz idempotent
$e = E(1) = \int_0^1 e^{2\pi i t} x ((1 - x) + e^{2\pi i t} x)^{-1}\,dt$. -/
noncomputable def circleIdempotent (x : B) : B :=
  circleIdempotentAt x 1

/-- For $x = 0$, the contour integral `circleIdempotentAt 0 r` vanishes for every radius $r$. -/
@[simp] lemma circleIdempotentAt_zero_arg (r : ℝ) : circleIdempotentAt (0 : B) r = 0 := by
  simp [circleIdempotentAt]

/-- The analytic Riesz idempotent of $0$ is $0$. -/
@[simp] lemma circleIdempotent_zero : circleIdempotent (0 : B) = 0 := by
  simp [circleIdempotent]

private lemma norm_one_le_one_b : ‖(1 : B)‖ ≤ 1 := by
  have h1sq : ‖(1 : B)‖ ^ 2 = ‖(1 : B)‖ := by
    have h := CStarRing.norm_star_mul_self (x := (1 : B))
    simpa [sq] using h.symm
  nlinarith [norm_nonneg (1 : B)]

/-- The element $x$ commutes with the linear pencil `linElem x r t`. -/
lemma commute_x_linElem (x : B) (r t : ℝ) : Commute x (linElem x r t) := by
  dsimp only [Commute, SemiconjBy, linElem]
  rw [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]

/-- Whenever `linElem x r t` is invertible, $x$ commutes with its resolvent `linInv x r t`. -/
lemma commute_x_linInv (x : B) (r t : ℝ) (hu : IsUnit (linElem x r t)) :
    Commute x (linInv x r t) := by
  obtain ⟨u, hu⟩ := hu
  dsimp only [linInv]
  rw [← hu, Ring.inverse_unit]
  have hcomm : Commute x (u : B) := hu ▸ commute_x_linElem x r t
  exact hcomm.units_inv_right

/-- Invertibility of `linearLoop x` implies invertibility of `linElem x 1 t` for all
$t \in \mathbb{R}$. -/
lemma isUnit_linElem_one_of_linearLoop {x : B} (hx : IsUnit (linearLoop x)) (t : ℝ) :
    IsUnit (linElem x 1 t) := by
  let s : ℝ := t - (⌊t⌋ : ℝ)
  have hs0 : 0 ≤ s := sub_nonneg.mpr (Int.floor_le t)
  have hs1 : s ≤ 1 := by
    have hlt := Int.lt_floor_add_one t
    dsimp only [s]; linarith
  have hsu : IsUnit ((linearLoop x).toContinuousMap ⟨s, hs0, hs1⟩) :=
    (UnitalLoop.isUnit_iff _).mp hx ⟨s, hs0, hs1⟩
  have heq : linElem x 1 t = (linearLoop x).toContinuousMap ⟨s, hs0, hs1⟩ := by
    dsimp only [linElem]
    rw [linearLoop_apply, Complex.ofReal_one, one_mul]
    congr 2
    exact (circlePhase_sub_int t ⌊t⌋).symm
  rwa [heq]

/-- Joint continuity of the linear pencil $(r, t) \mapsto \mathrm{linElem}\, x\, r\, t$ on
$\mathbb{R} \times \mathbb{R}$. -/
lemma continuous_linElem (x : B) : Continuous fun p : ℝ × ℝ ↦ linElem x p.1 p.2 := by
  dsimp only [linElem]
  exact continuous_const.add
    (((Complex.continuous_ofReal.comp continuous_fst).mul
      (continuous_circlePhase.comp continuous_snd)).smul continuous_const)

/-- Annulus invertibility and uniform resolvent bound around the unit circle. -/
theorem exists_annulus_linElem_isUnit {x : B} (hx : IsUnit (linearLoop x)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
      (∀ r ∈ Set.Icc (1 - δ) (1 + δ), ∀ t : ℝ, IsUnit (linElem x r t)) ∧
      ∃ M : ℝ, 0 ≤ M ∧
        ∀ r ∈ Set.Icc (1 - δ) (1 + δ), ∀ t : ℝ, ‖linInv x r t‖ ≤ M := by
  have hinv1_cont : Continuous fun t : ℝ ↦ linInv x 1 t := by
    rw [continuous_iff_continuousAt]
    intro t
    obtain ⟨u, hu⟩ := isUnit_linElem_one_of_linearLoop hx t
    have h1 := NormedRing.inverse_continuousAt u
    rw [hu] at h1
    have h2 : Continuous fun s : ℝ ↦ linElem x 1 s :=
      (continuous_linElem x).comp (continuous_const.prodMk continuous_id)
    exact h1.comp h2.continuousAt
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hinv1_cont.continuousOn
  set C : ℝ := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right _ _
  have hC_bound : ∀ t : ℝ, ‖linInv x 1 t‖ ≤ C := fun t ↦ by
    let s : ℝ := t - (⌊t⌋ : ℝ)
    have hs0 : 0 ≤ s := sub_nonneg.mpr (Int.floor_le t)
    have hs1 : s ≤ 1 := by linarith [Int.lt_floor_add_one t]
    have heq : linInv x 1 t = linInv x 1 s := by
      dsimp only [linInv, linElem]
      rw [circlePhase_sub_int t ⌊t⌋]
    rw [heq]
    exact (hC₀ s ⟨hs0, hs1⟩).trans (le_max_left _ _)
  let δ : ℝ := min (1 / 4) (1 / (2 * (‖x‖ * C + 1)))
  have hδ_pos : 0 < δ := by
    refine lt_min (by norm_num) ?_
    have : 0 < ‖x‖ * C + 1 := by positivity
    positivity
  have hδ_lt : δ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ_mul : δ * (‖x‖ * C) ≤ 1 / 2 := by
    have h1 : δ ≤ 1 / (2 * (‖x‖ * C + 1)) := min_le_right _ _
    have hpos : 0 < ‖x‖ * C + 1 := by positivity
    have h2 : δ * (2 * (‖x‖ * C + 1)) ≤ 1 := by
      calc δ * (2 * (‖x‖ * C + 1))
          ≤ (1 / (2 * (‖x‖ * C + 1))) * (2 * (‖x‖ * C + 1)) := by gcongr
        _ = 1 := by field_simp
    nlinarith [hδ_pos]
  have hmain : ∀ r ∈ Set.Icc (1 - δ) (1 + δ), ∀ t : ℝ,
      IsUnit (linElem x r t) ∧ ‖linInv x r t‖ ≤ 2 * C := fun r hr t ↦ by
    obtain ⟨u₁, hu₁⟩ := isUnit_linElem_one_of_linearLoop hx t
    let d : B := linInv x 1 t * ((((r - 1 : ℝ) : ℂ) * circlePhase t) • x)
    have hdist : |r - 1| ≤ δ := abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hd_norm : ‖d‖ ≤ 1 / 2 := by
      calc ‖d‖
          ≤ ‖linInv x 1 t‖ * ‖(((r - 1 : ℝ) : ℂ) * circlePhase t) • x‖ := norm_mul_le _ _
        _ = ‖linInv x 1 t‖ * (|r - 1| * ‖x‖) := by
          rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_circlePhase, mul_one]
        _ ≤ C * (δ * ‖x‖) := by
          gcongr
          exact hC_bound t
        _ = δ * (‖x‖ * C) := by ring
        _ ≤ 1 / 2 := hδ_mul
    have hnd_lt : ‖-d‖ < 1 := by rw [norm_neg]; linarith
    let v : Bˣ := Units.oneSub (-d) hnd_lt
    have hv_val : (v : B) = 1 + d := by simp [v]
    have hfac : linElem x r t = (u₁ : B) * (v : B) := by
      rw [hv_val, mul_add, mul_one]
      have hlin1 : (u₁ : B) * linInv x 1 t = 1 := by
        dsimp only [linInv]; rw [← hu₁, Ring.inverse_unit, Units.mul_inv]
      dsimp only [d]
      rw [← mul_assoc, hlin1, one_mul, hu₁]
      dsimp only [linElem]
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul, sub_smul]
      abel
    have hunit : IsUnit (linElem x r t) := by
      rw [hfac]; exact u₁.isUnit.mul v.isUnit
    have hv_inv_norm : ‖((v⁻¹ : Bˣ) : B)‖ ≤ 2 := by
      have heq : ((v⁻¹ : Bˣ) : B) = 1 + (-d) * ((v⁻¹ : Bˣ) : B) := by
        have hmul : (1 + d) * ((v⁻¹ : Bˣ) : B) = 1 := by rw [← hv_val]; exact v.mul_inv
        rw [add_mul, one_mul] at hmul
        calc ((v⁻¹ : Bˣ) : B) = 1 - d * ((v⁻¹ : Bˣ) : B) := eq_sub_of_add_eq hmul
          _ = 1 + (-d) * ((v⁻¹ : Bˣ) : B) := by rw [neg_mul, sub_eq_add_neg]
      have h1 : ‖((v⁻¹ : Bˣ) : B)‖ ≤
          ‖(1 : B)‖ + ‖-d‖ * ‖((v⁻¹ : Bˣ) : B)‖ := by
        conv_lhs => rw [heq]
        exact (norm_add_le _ _).trans (add_le_add_right (norm_mul_le _ _) _)
      have h2 : ‖-d‖ ≤ 1 / 2 := by rw [norm_neg]; exact hd_norm
      have h1le : ‖(1 : B)‖ ≤ 1 := norm_one_le_one_b
      nlinarith [norm_nonneg ((v⁻¹ : Bˣ) : B)]
    have hinv_eq : linInv x r t = ((v⁻¹ : Bˣ) : B) * linInv x 1 t := by
      dsimp only [linInv]
      rw [hfac, ← Units.val_mul, Ring.inverse_unit, mul_inv_rev, Units.val_mul, ← hu₁,
        Ring.inverse_unit]
    have hinv_norm : ‖linInv x r t‖ ≤ 2 * C := by
      rw [hinv_eq]
      exact (norm_mul_le _ _).trans
        (mul_le_mul hv_inv_norm (hC_bound t) (norm_nonneg _) (by positivity))
    exact ⟨hunit, hinv_norm⟩
  exact ⟨δ, hδ_pos, hδ_lt, fun r hr t ↦ (hmain r hr t).1, 2 * C, by positivity,
    fun r hr t ↦ (hmain r hr t).2⟩

/-- General derivative rule for `Ring.inverse ∘ f` along a real parameter. -/
private lemma hasDerivAt_ringInverse_comp {f : ℝ → B} {f' : B} {s₀ : ℝ}
    (hf : HasDerivAt f f' s₀) (hu : IsUnit (f s₀)) :
    HasDerivAt (fun s ↦ Ring.inverse (f s))
      (-(Ring.inverse (f s₀) * f' * Ring.inverse (f s₀))) s₀ := by
  obtain ⟨u₀, hu₀⟩ := hu
  have hinv_cont : ContinuousAt (fun s ↦ Ring.inverse (f s)) s₀ := by
    have h1 := NormedRing.inverse_continuousAt u₀
    rw [hu₀] at h1
    exact h1.comp hf.continuousAt
  have hev_unit : ∀ᶠ s in 𝓝 s₀, IsUnit (f s) :=
    hf.continuousAt.eventually (hu₀ ▸ Units.nhds u₀)
  have hslope_f : Filter.Tendsto (slope f s₀) (𝓝[≠] s₀) (𝓝 f') :=
    hasDerivAt_iff_tendsto_slope.mp hf
  have hslope_eq : (fun s ↦ slope (fun r ↦ Ring.inverse (f r)) s₀ s) =ᶠ[𝓝[≠] s₀]
      fun s ↦ -(Ring.inverse (f s) * slope f s₀ s * Ring.inverse (f s₀)) := by
    filter_upwards [nhdsWithin_le_nhds hev_unit, self_mem_nhdsWithin] with s hs_u hs_ne
    obtain ⟨us, hus⟩ := hs_u
    have hres : Ring.inverse (f s) - Ring.inverse (f s₀) =
        -(Ring.inverse (f s) * (f s - f s₀) * Ring.inverse (f s₀)) := by
      rw [← hus, ← hu₀, Ring.inverse_unit, Ring.inverse_unit]
      have h1 : ((us⁻¹ : Bˣ) : B) * ((us : B) - (u₀ : B)) * ((u₀⁻¹ : Bˣ) : B) =
          ((u₀⁻¹ : Bˣ) : B) - ((us⁻¹ : Bˣ) : B) := by
        rw [mul_sub, sub_mul, Units.inv_mul, one_mul, mul_assoc, Units.mul_inv, mul_one]
      rw [h1, neg_sub]
    rw [slope_def_module, slope_def_module, hres, smul_neg, ← smul_mul_assoc, ← mul_smul_comm]
  rw [hasDerivAt_iff_tendsto_slope]
  refine Filter.Tendsto.congr' hslope_eq.symm ?_
  have ht1 : Filter.Tendsto (fun s ↦ Ring.inverse (f s)) (𝓝[≠] s₀)
      (𝓝 (Ring.inverse (f s₀))) :=
    hinv_cont.tendsto.mono_left nhdsWithin_le_nhds
  exact ((ht1.mul hslope_f).mul tendsto_const_nhds).neg

/-- Independence of $E(r)$ from the radius $r \in (1 - \delta, 1 + \delta)$. -/
theorem circleIdempotentAt_eq_circleIdempotent {x : B}
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1 / 2)
    (hunit : ∀ r ∈ Set.Icc (1 - δ) (1 + δ), ∀ t : ℝ, IsUnit (linElem x r t))
    {M : ℝ} (hM : ∀ r ∈ Set.Icc (1 - δ) (1 + δ), ∀ t : ℝ, ‖linInv x r t‖ ≤ M)
    {r : ℝ} (hr : r ∈ Set.Ioo (1 - δ) (1 + δ)) :
    circleIdempotentAt x r = circleIdempotent x := by
  let F : ℝ → ℝ → B := fun ρ t ↦ ((ρ : ℂ) * circlePhase t) • (x * linInv x ρ t)
  let G : ℝ → ℝ → B := fun ρ t ↦
    circlePhase t • (x * linInv x ρ t) -
      ((ρ : ℂ) * circlePhase t ^ 2) • (x * linInv x ρ t * x * linInv x ρ t)
  have hF_deriv_r : ∀ ρ ∈ Set.Ioo (1 - δ) (1 + δ), ∀ t : ℝ,
      HasDerivAt (fun s ↦ F s t) (G ρ t) ρ := fun ρ hρ t ↦ by
    have hcoeff : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * circlePhase t) (circlePhase t) ρ := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) ρ := by
        simpa only [id_eq, Complex.ofReal_one] using (hasDerivAt_id ρ).ofReal_comp
      simpa using h1.mul_const (circlePhase t)
    have hlin : HasDerivAt (fun s : ℝ ↦ linElem x s t) (circlePhase t • x) ρ := by
      simpa [linElem] using (hcoeff.smul_const x).const_add (1 - x)
    have hinv := hasDerivAt_ringInverse_comp hlin (hunit ρ ⟨le_of_lt hρ.1, le_of_lt hρ.2⟩ t)
    have hxinv : HasDerivAt (fun s : ℝ ↦ x * linInv x s t)
        (x * (-(linInv x ρ t * (circlePhase t • x) * linInv x ρ t))) ρ :=
      hinv.const_mul x
    have hprod := hcoeff.smul hxinv
    refine hprod.congr_deriv ?_
    dsimp only [G]
    rw [mul_neg, smul_neg, sub_eq_add_neg, add_comm]
    congr 1
    congr 1
    rw [mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    · ring
    · simp only [mul_assoc]
  have hF_deriv_t : ∀ ρ ∈ Set.Ioo (1 - δ) (1 + δ), ∀ t : ℝ,
      HasDerivAt (fun s ↦ F ρ s) ((((2 * Real.pi * ρ : ℝ) : ℂ) * Complex.I) • G ρ t) t :=
    fun ρ hρ t ↦ by
      have hcoeff : HasDerivAt (fun s : ℝ ↦ (ρ : ℂ) * circlePhase s)
          ((ρ : ℂ) * ((2 * Real.pi : ℂ) * Complex.I * circlePhase t)) t :=
        (hasDerivAt_circlePhase t).const_mul (ρ : ℂ)
      have hlin : HasDerivAt (fun s : ℝ ↦ linElem x ρ s)
          (((ρ : ℂ) * ((2 * Real.pi : ℂ) * Complex.I * circlePhase t)) • x) t := by
        simpa [linElem] using (hcoeff.smul_const x).const_add (1 - x)
      have hinv :=
        hasDerivAt_ringInverse_comp hlin (hunit ρ ⟨le_of_lt hρ.1, le_of_lt hρ.2⟩ t)
      have hxinv : HasDerivAt (fun s : ℝ ↦ x * linInv x ρ s)
          (x * (-(linInv x ρ t *
            (((ρ : ℂ) * ((2 * Real.pi : ℂ) * Complex.I * circlePhase t)) • x) *
              linInv x ρ t))) t :=
        hinv.const_mul x
      have hprod := hcoeff.smul hxinv
      refine hprod.congr_deriv ?_
      dsimp only [G]
      rw [smul_sub, smul_smul, smul_smul, mul_neg, smul_neg, sub_eq_add_neg, add_comm]
      congr 1
      · congr 1; push_cast; ring
      · congr 1
        rw [mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_smul]
        congr 1
        · push_cast; ring
        · simp only [mul_assoc]
  have hinv_cont_t : ∀ ρ ∈ Set.Ioo (1 - δ) (1 + δ),
      Continuous fun t : ℝ ↦ linInv x ρ t := fun ρ hρ ↦ by
    rw [continuous_iff_continuousAt]
    intro t
    obtain ⟨u, hu⟩ := hunit ρ ⟨le_of_lt hρ.1, le_of_lt hρ.2⟩ t
    have h1 := NormedRing.inverse_continuousAt u
    rw [hu] at h1
    exact h1.comp
      ((continuous_linElem x).comp (continuous_const.prodMk continuous_id)).continuousAt
  have hF_cont_t : ∀ ρ ∈ Set.Ioo (1 - δ) (1 + δ), Continuous fun t : ℝ ↦ F ρ t :=
    fun ρ hρ ↦
      (continuous_const.mul continuous_circlePhase).smul
        (continuous_const.mul (hinv_cont_t ρ hρ))
  have hG_cont_t : ∀ ρ ∈ Set.Ioo (1 - δ) (1 + δ), Continuous fun t : ℝ ↦ G ρ t :=
    fun ρ hρ ↦ by
      have hi := hinv_cont_t ρ hρ
      exact (continuous_circlePhase.smul (continuous_const.mul hi)).sub
        ((continuous_const.mul (continuous_circlePhase.pow 2)).smul
          (((continuous_const.mul hi).mul continuous_const).mul hi))
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 1 ⟨by linarith, by linarith⟩ 0)
  have hG_bound : ∀ ρ ∈ Set.Ioo (1 - δ) (1 + δ), ∀ t : ℝ,
      ‖G ρ t‖ ≤ ‖x‖ * M + (1 + δ) * (‖x‖ * M * ‖x‖ * M) := fun ρ hρ t ↦ by
    have hρ_mem : ρ ∈ Set.Icc (1 - δ) (1 + δ) := ⟨le_of_lt hρ.1, le_of_lt hρ.2⟩
    have hρ_pos : 0 ≤ ρ := by linarith [hρ.1, hδ_lt]
    have hinvM : ‖linInv x ρ t‖ ≤ M := hM ρ hρ_mem t
    have h1 : ‖circlePhase t • (x * linInv x ρ t)‖ ≤ ‖x‖ * M := by
      rw [norm_smul, norm_circlePhase, one_mul]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hinvM (norm_nonneg _))
    have h2 : ‖((ρ : ℂ) * circlePhase t ^ 2) • (x * linInv x ρ t * x * linInv x ρ t)‖ ≤
        (1 + δ) * (‖x‖ * M * ‖x‖ * M) := by
      rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos, norm_pow,
        norm_circlePhase, one_pow, mul_one]
      have hprod : ‖x * linInv x ρ t * x * linInv x ρ t‖ ≤ ‖x‖ * M * ‖x‖ * M := by
        calc ‖x * linInv x ρ t * x * linInv x ρ t‖
            ≤ ‖x * linInv x ρ t * x‖ * ‖linInv x ρ t‖ := norm_mul_le _ _
          _ ≤ (‖x * linInv x ρ t‖ * ‖x‖) * ‖linInv x ρ t‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
          _ ≤ ((‖x‖ * ‖linInv x ρ t‖) * ‖x‖) * ‖linInv x ρ t‖ := by
            gcongr; exact norm_mul_le _ _
          _ ≤ ‖x‖ * M * ‖x‖ * M := by gcongr
      exact mul_le_mul (le_of_lt hρ.2) hprod (norm_nonneg _) (by positivity)
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  have hderiv : ∀ ρ ∈ Set.Ioo (1 - δ) (1 + δ), HasDerivAt (circleIdempotentAt x) 0 ρ := by
    intro ρ hρ
    have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := G) (x₀ := ρ) (s := Set.Ioo (1 - δ) (1 + δ))
      (bound := fun _ ↦ ‖x‖ * M + (1 + δ) * (‖x‖ * M * ‖x‖ * M))
      (a := (0 : ℝ)) (b := 1) (μ := volume)
      (isOpen_Ioo.mem_nhds hρ)
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hρ) fun s hs ↦
        (hF_cont_t s hs).aestronglyMeasurable)
      ((hF_cont_t ρ hρ).intervalIntegrable 0 1)
      (hG_cont_t ρ hρ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t _ s hs ↦ hG_bound s hs t)
      (intervalIntegrable_const)
      (Filter.Eventually.of_forall fun t _ s hs ↦ hF_deriv_r s hs t)
    have hint_zero : ∫ t in (0 : ℝ)..1, G ρ t = 0 := by
      have hc_ne : ((2 * Real.pi * ρ : ℝ) : ℂ) * Complex.I ≠ 0 := by
        have hρ_pos : 0 < ρ := by linarith [hρ.1, hδ_lt]
        have hpi_pos : 0 < Real.pi := Real.pi_pos
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero
      have hftc : ∫ t in (0 : ℝ)..1,
          (((2 * Real.pi * ρ : ℝ) : ℂ) * Complex.I) • G ρ t = F ρ 1 - F ρ 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ hF_deriv_t ρ hρ t)
          ((continuous_const.smul (hG_cont_t ρ hρ)).intervalIntegrable 0 1)
      have hF01 : F ρ 1 = F ρ 0 := by
        dsimp only [F, linInv, linElem]
        simp [circlePhase_zero, circlePhase_one]
      rw [hF01, sub_self, intervalIntegral.integral_smul] at hftc
      exact (smul_eq_zero.mp hftc).resolve_left hc_ne
    rw [hint_zero] at hres
    exact hres.2
  have h1_mem : (1 : ℝ) ∈ Set.Ioo (1 - δ) (1 + δ) := ⟨by linarith, by linarith⟩
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs ↦ (hderiv s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hderiv s hs).deriv) hr h1_mem

/-- The analytic contour integral `circleIdempotent x` is idempotent: $e^2 = e$. -/
theorem isIdempotentElem_circleIdempotent {x : B} (hx : IsUnit (linearLoop x)) :
    IsIdempotentElem (circleIdempotent x) := by
  obtain ⟨δ, hδ_pos, hδ_lt, hunit, M, _, hM⟩ := exists_annulus_linElem_isUnit hx
  set ρ : ℝ := 1 + δ / 2
  have hρ_gt : 1 < ρ := by dsimp only [ρ]; linarith
  have hρ_mem : ρ ∈ Set.Ioo (1 - δ) (1 + δ) :=
    ⟨by dsimp only [ρ]; linarith, by dsimp only [ρ]; linarith⟩
  have hEρ : circleIdempotentAt x ρ = circleIdempotent x :=
    circleIdempotentAt_eq_circleIdempotent hδ_pos hδ_lt hunit hM hρ_mem
  rw [IsIdempotentElem]
  nth_rw 2 [← hEρ]
  let g₁ : ℝ → B := fun t ↦ circlePhase t • (x * linInv x 1 t)
  let g₂ : ℝ → B := fun s ↦ ((ρ : ℂ) * circlePhase s) • (x * linInv x ρ s)
  have hg₁_cont : Continuous g₁ := by
    have hinv : Continuous fun t : ℝ ↦ linInv x 1 t := by
      rw [continuous_iff_continuousAt]
      intro t
      obtain ⟨u, hu⟩ := hunit 1 ⟨by linarith, by linarith⟩ t
      have h1 := NormedRing.inverse_continuousAt u
      rw [hu] at h1
      exact h1.comp
        ((continuous_linElem x).comp (continuous_const.prodMk continuous_id)).continuousAt
    exact continuous_circlePhase.smul (continuous_const.mul hinv)
  have hg₂_cont : Continuous g₂ := by
    have hinv : Continuous fun s : ℝ ↦ linInv x ρ s := by
      rw [continuous_iff_continuousAt]
      intro s
      obtain ⟨u, hu⟩ := hunit ρ ⟨le_of_lt hρ_mem.1, le_of_lt hρ_mem.2⟩ s
      have h1 := NormedRing.inverse_continuousAt u
      rw [hu] at h1
      exact h1.comp
        ((continuous_linElem x).comp (continuous_const.prodMk continuous_id)).continuousAt
    exact (continuous_const.mul continuous_circlePhase).smul (continuous_const.mul hinv)
  have hE1_eq : circleIdempotent x = ∫ t in (0 : ℝ)..1, g₁ t := by
    dsimp only [circleIdempotent, circleIdempotentAt, g₁]
    simp only [Complex.ofReal_one, one_mul]
  have hEρ_eq : circleIdempotentAt x ρ = ∫ s in (0 : ℝ)..1, g₂ s := rfl
  have hprod_eq : circleIdempotent x * circleIdempotentAt x ρ =
      ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, g₁ t * g₂ s := by
    rw [hE1_eq, hEρ_eq]
    have hL : (∫ t in (0 : ℝ)..1, g₁ t) * (∫ s in (0 : ℝ)..1, g₂ s) =
        ∫ t in (0 : ℝ)..1, g₁ t * (∫ s in (0 : ℝ)..1, g₂ s) := by
      let R : B →L[ℂ] B := (ContinuousLinearMap.mul ℂ B).flip (∫ s in (0 : ℝ)..1, g₂ s)
      exact (R.intervalIntegral_comp_comm (hg₁_cont.intervalIntegrable 0 1)).symm
    rw [hL]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    let L : B →L[ℂ] B := ContinuousLinearMap.mul ℂ B (g₁ t)
    exact (L.intervalIntegral_comp_comm (hg₂_cont.intervalIntegrable 0 1)).symm
  have hden_ne : ∀ t s : ℝ, (ρ : ℂ) * circlePhase s - circlePhase t ≠ 0 :=
    fun t s h0 ↦ by
      have h := norm_sub_norm_le ((ρ : ℂ) * circlePhase s) (circlePhase t)
      rw [h0, norm_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ ρ),
        norm_circlePhase, mul_one, norm_circlePhase] at h
      linarith
  let K₁ : ℝ → ℝ → B := fun t s ↦
    (((ρ : ℂ) * circlePhase s) / ((ρ : ℂ) * circlePhase s - circlePhase t)) • g₁ t
  let K₂ : ℝ → ℝ → B := fun t s ↦
    (circlePhase t / ((ρ : ℂ) * circlePhase s - circlePhase t)) • g₂ s
  have hres_pt : ∀ t s : ℝ, g₁ t * g₂ s = K₁ t s - K₂ t s := fun t s ↦ by
    have hu₁ := hunit 1 ⟨by linarith, by linarith⟩ t
    have hu₂ := hunit ρ ⟨le_of_lt hρ_mem.1, le_of_lt hρ_mem.2⟩ s
    obtain ⟨u₁, hu₁_eq⟩ := hu₁
    obtain ⟨u₂, hu₂_eq⟩ := hu₂
    have hdiff : linElem x ρ s - linElem x 1 t =
        ((ρ : ℂ) * circlePhase s - circlePhase t) • x := by
      dsimp only [linElem]
      rw [Complex.ofReal_one, one_mul, sub_smul]
      abel
    have hres_inv : linInv x 1 t - linInv x ρ s =
        ((ρ : ℂ) * circlePhase s - circlePhase t) • (linInv x 1 t * x * linInv x ρ s) := by
      dsimp only [linInv]
      rw [← hu₁_eq, ← hu₂_eq, Ring.inverse_unit, Ring.inverse_unit]
      have h1 : ((u₁⁻¹ : Bˣ) : B) * (linElem x ρ s - linElem x 1 t) *
          ((u₂⁻¹ : Bˣ) : B) = ((u₁⁻¹ : Bˣ) : B) - ((u₂⁻¹ : Bˣ) : B) := by
        rw [← hu₁_eq, ← hu₂_eq, mul_sub, sub_mul, mul_assoc, Units.mul_inv, mul_one,
          Units.inv_mul, one_mul]
      rw [← h1, hdiff, mul_smul_comm, smul_mul_assoc]
    have hmul_id : x * linInv x 1 t * (x * linInv x ρ s) =
        (((ρ : ℂ) * circlePhase s - circlePhase t)⁻¹) •
          (x * (linInv x 1 t - linInv x ρ s)) := by
      rw [hres_inv, mul_smul_comm, smul_smul, inv_mul_cancel₀ (hden_ne t s), one_smul]
      have hassoc : x * linInv x 1 t * (x * linInv x ρ s) =
          x * (linInv x 1 t * x * linInv x ρ s) := by simp only [mul_assoc]
      exact hassoc
    dsimp only [g₁, g₂, K₁, K₂]
    rw [smul_mul_smul_comm, hmul_id, smul_smul, mul_sub, smul_sub, smul_smul, smul_smul]
    congr 1 <;> (congr 1; field_simp [hden_ne t s])
  have hK₁_cont : Continuous (Function.uncurry K₁) := by
    refine Continuous.smul ?_ (hg₁_cont.comp continuous_fst)
    refine (continuous_const.mul (continuous_circlePhase.comp continuous_snd)).div ?_
      (fun p ↦ hden_ne p.1 p.2)
    exact (continuous_const.mul (continuous_circlePhase.comp continuous_snd)).sub
      (continuous_circlePhase.comp continuous_fst)
  have hK₂_cont : Continuous (Function.uncurry K₂) := by
    refine Continuous.smul ?_ (hg₂_cont.comp continuous_snd)
    refine (continuous_circlePhase.comp continuous_fst).div ?_ (fun p ↦ hden_ne p.1 p.2)
    exact (continuous_const.mul (continuous_circlePhase.comp continuous_snd)).sub
      (continuous_circlePhase.comp continuous_fst)
  rw [hprod_eq]
  have hsplit : (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, g₁ t * g₂ s) =
      (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, K₁ t s) -
        (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, K₂ t s) := by
    have hinner : ∀ t : ℝ, (∫ s in (0 : ℝ)..1, g₁ t * g₂ s) =
        (∫ s in (0 : ℝ)..1, K₁ t s) - (∫ s in (0 : ℝ)..1, K₂ t s) := fun t ↦ by
      have h1 : IntervalIntegrable (fun s : ℝ ↦ K₁ t s) volume 0 1 :=
        (hK₁_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
      have h2 : IntervalIntegrable (fun s : ℝ ↦ K₂ t s) volume 0 1 :=
        (hK₂_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
      rw [← intervalIntegral.integral_sub h1 h2]
      exact intervalIntegral.integral_congr fun s _ ↦ hres_pt t s
    have hK₁_t : Continuous fun t : ℝ ↦ ∫ s in (0 : ℝ)..1, K₁ t s := by
      have heq : (fun t : ℝ ↦ ∫ s in (0 : ℝ)..1, K₁ t s) = g₁ := by
        funext t
        dsimp only [K₁]
        rw [intervalIntegral.integral_smul_const,
          integral_rho_circlePhase_div_sub_of_one_lt hρ_gt (norm_circlePhase t), one_smul]
      rw [heq]; exact hg₁_cont
    have hK₂_t : Continuous fun t : ℝ ↦ ∫ s in (0 : ℝ)..1, K₂ t s := by
      have heq : (fun t : ℝ ↦ ∫ s in (0 : ℝ)..1, K₂ t s) =
          fun t : ℝ ↦ (∫ s in (0 : ℝ)..1, K₁ t s) -
            g₁ t * (∫ s in (0 : ℝ)..1, g₂ s) := by
        funext t
        have hL : g₁ t * (∫ s in (0 : ℝ)..1, g₂ s) =
            ∫ s in (0 : ℝ)..1, g₁ t * g₂ s := by
          let L : B →L[ℂ] B := ContinuousLinearMap.mul ℂ B (g₁ t)
          exact (L.intervalIntegral_comp_comm (hg₂_cont.intervalIntegrable 0 1)).symm
        rw [hL, hinner t]
        abel
      rw [heq]
      exact hK₁_t.sub (hg₁_cont.mul continuous_const)
    have hcongr : (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, g₁ t * g₂ s) =
        ∫ t in (0 : ℝ)..1,
          ((∫ s in (0 : ℝ)..1, K₁ t s) - (∫ s in (0 : ℝ)..1, K₂ t s)) :=
      intervalIntegral.integral_congr fun t _ ↦ hinner t
    rw [hcongr, intervalIntegral.integral_sub (hK₁_t.intervalIntegrable 0 1)
      (hK₂_t.intervalIntegrable 0 1)]
  rw [hsplit]
  have hI₁ : (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, K₁ t s) = circleIdempotent x := by
    rw [hE1_eq]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [K₁]
    rw [intervalIntegral.integral_smul_const,
      integral_rho_circlePhase_div_sub_of_one_lt hρ_gt (norm_circlePhase t), one_smul]
  have hI₂ : (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, K₂ t s) = 0 := by
    have hint : IntegrableOn (Function.uncurry K₂) (Set.uIoc 0 1 ×ˢ Set.uIoc 0 1) := by
      have hsub : Set.uIoc (0 : ℝ) 1 ×ˢ Set.uIoc (0 : ℝ) 1 ⊆
          Set.uIcc (0 : ℝ) 1 ×ˢ Set.uIcc (0 : ℝ) 1 :=
        Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc
      exact (hK₂_cont.continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc)).mono_set hsub
    rw [MeasureTheory.intervalIntegral_intervalIntegral_swap hint]
    have hzero : ∀ s : ℝ, ∫ t in (0 : ℝ)..1, K₂ t s = 0 := fun s ↦ by
      dsimp only [K₂]
      rw [intervalIntegral.integral_smul_const]
      have hnorm : 1 < ‖(ρ : ℂ) * circlePhase s‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ ρ),
          norm_circlePhase, mul_one]
        exact hρ_gt
      rw [integral_circlePhase_div_sub_of_one_lt_norm hnorm, zero_smul]
    simp [hzero]
  rw [hI₁, hI₂, sub_zero]

/-- The analytic idempotent $e = \mathrm{circleIdempotent}\, x$ commutes with $x$. -/
theorem commute_circleIdempotent {x : B} (hx : IsUnit (linearLoop x)) :
    Commute x (circleIdempotent x) := by
  have hg_cont : Continuous fun t : ℝ ↦ circlePhase t • (x * linInv x 1 t) := by
    have hinv : Continuous fun t : ℝ ↦ linInv x 1 t := by
      rw [continuous_iff_continuousAt]
      intro t
      obtain ⟨u, hu⟩ := isUnit_linElem_one_of_linearLoop hx t
      have h1 := NormedRing.inverse_continuousAt u
      rw [hu] at h1
      exact h1.comp
        ((continuous_linElem x).comp (continuous_const.prodMk continuous_id)).continuousAt
    exact continuous_circlePhase.smul (continuous_const.mul hinv)
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ circlePhase t • (x * linInv x 1 t)) volume 0 1 :=
    hg_cont.intervalIntegrable 0 1
  dsimp only [Commute, SemiconjBy, circleIdempotent, circleIdempotentAt]
  simp only [Complex.ofReal_one, one_mul]
  let L : B →L[ℂ] B := ContinuousLinearMap.mul ℂ B x
  let R : B →L[ℂ] B := (ContinuousLinearMap.mul ℂ B).flip x
  change L (∫ t in (0 : ℝ)..1, circlePhase t • (x * linInv x 1 t)) =
    R (∫ t in (0 : ℝ)..1, circlePhase t • (x * linInv x 1 t))
  rw [← L.intervalIntegral_comp_comm hint, ← R.intervalIntegral_comp_comm hint]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  dsimp only [L, R, ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply]
  rw [mul_smul_comm, smul_mul_assoc]
  congr 1
  have hcomm := commute_x_linInv x 1 t (isUnit_linElem_one_of_linearLoop hx t)
  calc x * (x * linInv x 1 t) = x * (linInv x 1 t * x) := by rw [hcomm.eq]
    _ = (x * linInv x 1 t) * x := by rw [mul_assoc]

end AnalyticIdempotent

/-! ### Section 3: Singularity-Free Two-Corner Homotopy and Kaplansky Orthogonalization -/

section HomotopyToProjection

variable {B : Type*} [CStarAlgebra B]

/-- For any idempotent $f \in B$, the standard linear loop $(1 - f) + z f$ is invertible with
pointwise inverse $(1 - f) + z^{-1} f$. -/
theorem isUnit_linearLoop_of_isIdempotentElem {f : B} (hf : IsIdempotentElem f) :
    IsUnit (linearLoop f) := by
  rw [UnitalLoop.isUnit_iff]
  intro t
  let z : ℂ := circlePhase (t : ℝ)
  have hz : z ≠ 0 := circlePhase_ne_zero (t : ℝ)
  refine ⟨⟨(1 - f) + z • f, (1 - f) + z⁻¹ • f, ?_, ?_⟩, rfl⟩
  · calc ((1 - f) + z • f) * ((1 - f) + z⁻¹ • f)
        = (1 - f) * (1 - f) + z⁻¹ • ((1 - f) * f) + z • (f * (1 - f)) +
            (z * z⁻¹) • (f * f) := by
          rw [add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, smul_mul_smul_comm]
          abel
      _ = (1 - f) + 0 + 0 + (1 : ℂ) • f := by
          rw [hf.one_sub.eq, hf.one_sub_mul_self, hf.mul_one_sub_self, hf.eq,
            mul_inv_cancel₀ hz, smul_zero, smul_zero]
      _ = 1 := by rw [add_zero, add_zero, one_smul]; abel
  · calc ((1 - f) + z⁻¹ • f) * ((1 - f) + z • f)
        = (1 - f) * (1 - f) + z • ((1 - f) * f) + z⁻¹ • (f * (1 - f)) +
            (z⁻¹ * z) • (f * f) := by
          rw [add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, smul_mul_smul_comm]
          abel
      _ = (1 - f) + 0 + 0 + (1 : ℂ) • f := by
          rw [hf.one_sub.eq, hf.one_sub_mul_self, hf.mul_one_sub_self, hf.eq,
            inv_mul_cancel₀ hz, smul_zero, smul_zero]
      _ = 1 := by rw [add_zero, add_zero, one_smul]; abel

private lemma norm_convex_one_circle_lt_one {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {z : ℂ} (hz_norm : ‖z‖ = 1) (hz_ne : z ≠ 1) :
    ‖((1 - s : ℝ) : ℂ) + (s : ℂ) * z‖ < 1 := by
  have hz_sq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq z
    rw [hz_norm, one_pow, Complex.normSq_apply] at h
    nlinarith
  have hre_lt : z.re < 1 := by
    by_contra hge
    push Not at hge
    have hre1 : z.re = 1 := by nlinarith [sq_nonneg z.im]
    have him0 : z.im = 0 := by nlinarith
    exact hz_ne (Complex.ext hre1 him0)
  have hnsq : Complex.normSq (((1 - s : ℝ) : ℂ) + (s : ℂ) * z) < 1 := by
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.add_im, Complex.mul_im, zero_add]
    have hprod : 0 < s * (1 - s) := mul_pos hs0 (sub_pos.mpr hs1)
    nlinarith [hz_sq, hprod, hre_lt]
  have hsq : ‖((1 - s : ℝ) : ℂ) + (s : ℂ) * z‖ ^ 2 < 1 := by
    rwa [← Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg (((1 - s : ℝ) : ℂ) + (s : ℂ) * z)]

/-- Singularity-free two-corner homotopy: for $s \in [0, 1]$ and $x_s = (1 - s) x + s e$ with
$e = \mathrm{circleIdempotent}\, x$, the linear loop `linearLoop x_s` is invertible. -/
theorem isUnit_linearLoop_affine_circleIdempotent {x : B} (hx : IsUnit (linearLoop x))
    (s : unitInterval) :
    IsUnit (linearLoop
      (((1 - (s : ℝ) : ℝ) : ℂ) • x + ((s : ℝ) : ℂ) • circleIdempotent x)) := by
  set e : B := circleIdempotent x
  have he : IsIdempotentElem e := isIdempotentElem_circleIdempotent hx
  have hcomm_xe : Commute x e := commute_circleIdempotent hx
  by_cases hs0 : (s : ℝ) = 0
  · have hxs : ((1 - (s : ℝ) : ℝ) : ℂ) • x + ((s : ℝ) : ℂ) • e = x := by
      rw [hs0]; simp
    rw [hxs]; exact hx
  by_cases hs1 : (s : ℝ) = 1
  · have hxs : ((1 - (s : ℝ) : ℝ) : ℂ) • x + ((s : ℝ) : ℂ) • e = e := by
      rw [hs1]; simp
    rw [hxs]; exact isUnit_linearLoop_of_isIdempotentElem he
  have hs_pos : 0 < (s : ℝ) := lt_of_le_of_ne s.property.1 (Ne.symm hs0)
  have hs_lt1 : (s : ℝ) < 1 := lt_of_le_of_ne s.property.2 hs1
  have hinv_cont : Continuous fun t : ℝ ↦ linInv x 1 t := by
    rw [continuous_iff_continuousAt]
    intro t
    obtain ⟨u, hu⟩ := isUnit_linElem_one_of_linearLoop hx t
    have h1 := NormedRing.inverse_continuousAt u
    rw [hu] at h1
    exact h1.comp
      ((continuous_linElem x).comp (continuous_const.prodMk continuous_id)).continuousAt
  rw [UnitalLoop.isUnit_iff]
  intro t₀
  let z : ℂ := circlePhase (t₀ : ℝ)
  have hz_norm : ‖z‖ = 1 := norm_circlePhase (t₀ : ℝ)
  set xs : B := ((1 - (s : ℝ) : ℝ) : ℂ) • x + ((s : ℝ) : ℂ) • e
  change IsUnit ((1 - xs) + z • xs)
  by_cases hz1 : z = 1
  · rw [hz1, one_smul, sub_add_cancel]; exact isUnit_one
  let c : ℂ := ((1 - (s : ℝ) : ℝ) : ℂ) + ((s : ℝ) : ℂ) * z
  let w' : ℂ := ((s : ℝ) : ℂ) + ((1 - (s : ℝ) : ℝ) : ℂ) * z
  have hc_lt : ‖c‖ < 1 := norm_convex_one_circle_lt_one hs_pos hs_lt1 hz_norm hz1
  have hw'_lt : ‖w'‖ < 1 := by
    have hrew : w' = ((1 - (1 - (s : ℝ)) : ℝ) : ℂ) + ((1 - (s : ℝ) : ℝ) : ℂ) * z := by
      dsimp only [w']; push_cast; ring
    rw [hrew]
    exact norm_convex_one_circle_lt_one (by linarith) (by linarith) hz_norm hz1
  have hden_pos : ∀ t : ℝ, z - c * circlePhase t ≠ 0 := fun t h0 ↦ by
    have h := norm_sub_norm_le z (c * circlePhase t)
    rw [h0, norm_zero, hz_norm, norm_mul, norm_circlePhase, mul_one] at h
    linarith
  have hden_neg : ∀ t : ℝ, circlePhase t - w' ≠ 0 := fun t h0 ↦ by
    have h := norm_sub_norm_le (circlePhase t) w'
    rw [h0, norm_zero, norm_circlePhase] at h
    linarith
  let fPlus : ℝ → B := fun t ↦ (circlePhase t / (z - c * circlePhase t)) • linInv x 1 t
  let fMinus : ℝ → B := fun t ↦ (circlePhase t / (circlePhase t - w')) • linInv x 1 t
  have hfPlus_cont : Continuous fPlus :=
    (continuous_circlePhase.div
      (continuous_const.sub (continuous_const.mul continuous_circlePhase)) hden_pos).smul hinv_cont
  have hfMinus_cont : Continuous fMinus :=
    (continuous_circlePhase.div
      (continuous_circlePhase.sub continuous_const) hden_neg).smul hinv_cont
  let Splus : B := ∫ t in (0 : ℝ)..1, fPlus t
  let Tminus : B := ∫ t in (0 : ℝ)..1, fMinus t
  let a : B := (1 - xs) + z • xs
  let aPlus : B := c • (1 - x) + z • x
  let aMinus : B := (1 - x) + w' • x
  have hea : e * a = e * aPlus := by
    dsimp only [a, aPlus, xs]
    have hex : e * (((1 - (s : ℝ) : ℝ) : ℂ) • x + ((s : ℝ) : ℂ) • e) =
        ((1 - (s : ℝ) : ℝ) : ℂ) • (e * x) + ((s : ℝ) : ℂ) • e := by
      rw [mul_add, mul_smul_comm, mul_smul_comm, he.eq]
    have h1 : (1 : ℂ) - ((s : ℝ) : ℂ) + z * ((s : ℝ) : ℂ) = c := by
      dsimp only [c]; push_cast; ring
    have h2 : -((1 - (s : ℝ) : ℝ) : ℂ) + z * ((1 - (s : ℝ) : ℝ) : ℂ) = -c + z := by
      dsimp only [c]; push_cast; ring
    calc e * (1 - (((1 - (s : ℝ) : ℝ) : ℂ) • x + ((s : ℝ) : ℂ) • e) +
            z • (((1 - (s : ℝ) : ℝ) : ℂ) • x + ((s : ℝ) : ℂ) • e))
        = e - (((1 - (s : ℝ) : ℝ) : ℂ) • (e * x) + ((s : ℝ) : ℂ) • e) +
            z • (((1 - (s : ℝ) : ℝ) : ℂ) • (e * x) + ((s : ℝ) : ℂ) • e) := by
          rw [mul_add, mul_sub, mul_one, mul_smul_comm, hex]
      _ = ((1 : ℂ) - ((s : ℝ) : ℂ) + z * ((s : ℝ) : ℂ)) • e +
            (-((1 - (s : ℝ) : ℝ) : ℂ) + z * ((1 - (s : ℝ) : ℝ) : ℂ)) • (e * x) := by
          rw [smul_add, smul_smul, smul_smul, add_smul, sub_smul, one_smul, add_smul, neg_smul]
          abel
      _ = c • e + (-c + z) • (e * x) := by rw [h1, h2]
      _ = e * (c • (1 - x) + z • x) := by
          rw [mul_add, mul_smul_comm, mul_smul_comm, mul_sub, mul_one, smul_sub,
            add_smul (-c) z, neg_smul]
          abel
  have h1ea : (1 - e) * a = (1 - e) * aMinus := by
    dsimp only [a, aMinus, xs, w']
    have h1ex : (1 - e) * (((1 - (s : ℝ) : ℝ) : ℂ) • x + ((s : ℝ) : ℂ) • e) =
        ((1 - (s : ℝ) : ℝ) : ℂ) • ((1 - e) * x) := by
      rw [mul_add, mul_smul_comm, mul_smul_comm, he.one_sub_mul_self, smul_zero, add_zero]
    rw [mul_add, mul_sub, mul_one, mul_smul_comm, h1ex, mul_add, mul_sub, mul_one, mul_smul_comm]
    have hcoeff : -((1 - (s : ℝ) : ℝ) : ℂ) + z * ((1 - (s : ℝ) : ℝ) : ℂ) =
        -(1 : ℂ) + (((s : ℝ) : ℂ) + ((1 - (s : ℝ) : ℝ) : ℂ) * z) := by push_cast; ring
    calc (1 - e) - ((1 - (s : ℝ) : ℝ) : ℂ) • ((1 - e) * x) +
          z • ((1 - (s : ℝ) : ℝ) : ℂ) • ((1 - e) * x)
        = (1 - e) + (-((1 - (s : ℝ) : ℝ) : ℂ) + z * ((1 - (s : ℝ) : ℝ) : ℂ)) •
            ((1 - e) * x) := by rw [smul_smul, add_smul, neg_smul]; abel
      _ = (1 - e) + (-(1 : ℂ) + (((s : ℝ) : ℂ) + ((1 - (s : ℝ) : ℝ) : ℂ) * z)) •
            ((1 - e) * x) := by rw [hcoeff]
      _ = _ := by rw [add_smul, neg_smul, one_smul]; abel
  have hlin_inv_r : ∀ t : ℝ, linElem x 1 t * linInv x 1 t = 1 := fun t ↦ by
    obtain ⟨u, hu⟩ := isUnit_linElem_one_of_linearLoop hx t
    dsimp only [linInv]; rw [← hu, Ring.inverse_unit, Units.mul_inv]
  have haPlus_S : aPlus * Splus = e := by
    let L : B →L[ℂ] B := ContinuousLinearMap.mul ℂ B aPlus
    rw [show aPlus * Splus = L Splus from rfl,
      ← L.intervalIntegral_comp_comm (hfPlus_cont.intervalIntegrable 0 1)]
    have hpt : ∀ t : ℝ, L (fPlus t) =
        ((c * circlePhase t) / (z - c * circlePhase t)) • (1 : B) +
          circlePhase t • (x * linInv x 1 t) := fun t ↦ by
      dsimp only [L, ContinuousLinearMap.mul_apply', fPlus, aPlus]
      have hdecomp : c • (1 - x) + z • x =
          c • linElem x 1 t + (z - c * circlePhase t) • x := by
        dsimp only [linElem]
        rw [Complex.ofReal_one, one_mul, smul_add, smul_smul, sub_smul]
        abel
      have hmul : (c • (1 - x) + z • x) * linInv x 1 t =
          c • (1 : B) + (z - c * circlePhase t) • (x * linInv x 1 t) := by
        rw [hdecomp, add_mul, smul_mul_assoc, hlin_inv_r t, smul_mul_assoc]
      rw [mul_smul_comm, hmul, smul_add, smul_smul, smul_smul]
      congr 1
      · congr 1; ring
      · congr 1; exact div_mul_cancel₀ _ (hden_pos t)
    have hg1 : Continuous fun t : ℝ ↦
        ((c * circlePhase t) / (z - c * circlePhase t)) • (1 : B) :=
      ((continuous_const.mul continuous_circlePhase).div
        (continuous_const.sub (continuous_const.mul continuous_circlePhase)) hden_pos).smul
        continuous_const
    have hg2 : Continuous fun t : ℝ ↦ circlePhase t • (x * linInv x 1 t) :=
      continuous_circlePhase.smul (continuous_const.mul hinv_cont)
    have hcongr : (∫ t in (0 : ℝ)..1, L (fPlus t)) =
        ∫ t in (0 : ℝ)..1,
          (((c * circlePhase t) / (z - c * circlePhase t)) • (1 : B) +
            circlePhase t • (x * linInv x 1 t)) :=
      intervalIntegral.integral_congr fun t _ ↦ hpt t
    rw [hcongr, intervalIntegral.integral_add (hg1.intervalIntegrable 0 1)
      (hg2.intervalIntegrable 0 1), intervalIntegral.integral_smul_const,
      integral_mul_circlePhase_div_sub_of_norm_lt_one hc_lt hz_norm, zero_smul, zero_add]
    dsimp only [e, circleIdempotent, circleIdempotentAt]
    simp only [Complex.ofReal_one, one_mul]
  have haMinus_T : aMinus * Tminus = 1 - e := by
    let L : B →L[ℂ] B := ContinuousLinearMap.mul ℂ B aMinus
    rw [show aMinus * Tminus = L Tminus from rfl,
      ← L.intervalIntegral_comp_comm (hfMinus_cont.intervalIntegrable 0 1)]
    have hpt : ∀ t : ℝ, L (fMinus t) =
        (circlePhase t / (circlePhase t - w')) • (1 : B) -
          circlePhase t • (x * linInv x 1 t) := fun t ↦ by
      dsimp only [L, ContinuousLinearMap.mul_apply', fMinus, aMinus]
      have hdecomp : (1 - x) + w' • x =
          linElem x 1 t - (circlePhase t - w') • x := by
        dsimp only [linElem]
        rw [Complex.ofReal_one, one_mul, sub_smul]
        abel
      have hmul : ((1 - x) + w' • x) * linInv x 1 t =
          (1 : B) - (circlePhase t - w') • (x * linInv x 1 t) := by
        rw [hdecomp, sub_mul, hlin_inv_r t, smul_mul_assoc]
      rw [mul_smul_comm, hmul, smul_sub, smul_smul]
      congr 1
      congr 1; field_simp [hden_neg t]
    have hg1 : Continuous fun t : ℝ ↦ (circlePhase t / (circlePhase t - w')) • (1 : B) :=
      (continuous_circlePhase.div
        (continuous_circlePhase.sub continuous_const) hden_neg).smul continuous_const
    have hg2 : Continuous fun t : ℝ ↦ circlePhase t • (x * linInv x 1 t) :=
      continuous_circlePhase.smul (continuous_const.mul hinv_cont)
    have hcongr : (∫ t in (0 : ℝ)..1, L (fMinus t)) =
        ∫ t in (0 : ℝ)..1,
          ((circlePhase t / (circlePhase t - w')) • (1 : B) -
            circlePhase t • (x * linInv x 1 t)) :=
      intervalIntegral.integral_congr fun t _ ↦ hpt t
    rw [hcongr, intervalIntegral.integral_sub (hg1.intervalIntegrable 0 1)
      (hg2.intervalIntegrable 0 1), intervalIntegral.integral_smul_const,
      integral_circlePhase_div_sub_of_norm_lt_one hw'_lt, one_smul]
    dsimp only [e, circleIdempotent, circleIdempotentAt]
    simp only [Complex.ofReal_one, one_mul]
  have hcomm_e_a : Commute e a := by
    dsimp only [a, xs]
    have hcomm_e_xs : Commute e xs :=
      (hcomm_xe.symm.smul_right _).add_right ((Commute.refl e).smul_right _)
    exact ((Commute.one_right e).sub_right hcomm_e_xs).add_right (hcomm_e_xs.smul_right _)
  have hcomm_e_S : Commute e Splus := by
    have hcomm_pt : ∀ t : ℝ, Commute e (linInv x 1 t) := fun t ↦ by
      have hcomm_el : Commute e (linElem x 1 t) := by
        dsimp only [linElem]
        exact ((Commute.one_right e).sub_right hcomm_xe.symm).add_right
          (hcomm_xe.symm.smul_right _)
      obtain ⟨u, hu⟩ := isUnit_linElem_one_of_linearLoop hx t
      dsimp only [linInv]; rw [← hu, Ring.inverse_unit]
      exact (hu ▸ hcomm_el).units_inv_right
    let L : B →L[ℂ] B := ContinuousLinearMap.mul ℂ B e
    let R : B →L[ℂ] B := (ContinuousLinearMap.mul ℂ B).flip e
    change L (∫ t in (0 : ℝ)..1, fPlus t) = R (∫ t in (0 : ℝ)..1, fPlus t)
    rw [← L.intervalIntegral_comp_comm (hfPlus_cont.intervalIntegrable 0 1),
      ← R.intervalIntegral_comp_comm (hfPlus_cont.intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [L, R, ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply, fPlus]
    rw [mul_smul_comm, smul_mul_assoc, (hcomm_pt t).eq]
  have hcomm_e_T : Commute e Tminus := by
    have hcomm_pt : ∀ t : ℝ, Commute e (linInv x 1 t) := fun t ↦ by
      have hcomm_el : Commute e (linElem x 1 t) := by
        dsimp only [linElem]
        exact ((Commute.one_right e).sub_right hcomm_xe.symm).add_right
          (hcomm_xe.symm.smul_right _)
      obtain ⟨u, hu⟩ := isUnit_linElem_one_of_linearLoop hx t
      dsimp only [linInv]; rw [← hu, Ring.inverse_unit]
      exact (hu ▸ hcomm_el).units_inv_right
    let L : B →L[ℂ] B := ContinuousLinearMap.mul ℂ B e
    let R : B →L[ℂ] B := (ContinuousLinearMap.mul ℂ B).flip e
    change L (∫ t in (0 : ℝ)..1, fMinus t) = R (∫ t in (0 : ℝ)..1, fMinus t)
    rw [← L.intervalIntegral_comp_comm (hfMinus_cont.intervalIntegrable 0 1),
      ← R.intervalIntegral_comp_comm (hfMinus_cont.intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [L, R, ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply, fMinus]
    rw [mul_smul_comm, smul_mul_assoc, (hcomm_pt t).eq]
  have hcomm_a_S : Commute aPlus Splus := by
    let L : B →L[ℂ] B := ContinuousLinearMap.mul ℂ B aPlus
    let R : B →L[ℂ] B := (ContinuousLinearMap.mul ℂ B).flip aPlus
    change L (∫ t in (0 : ℝ)..1, fPlus t) = R (∫ t in (0 : ℝ)..1, fPlus t)
    rw [← L.intervalIntegral_comp_comm (hfPlus_cont.intervalIntegrable 0 1),
      ← R.intervalIntegral_comp_comm (hfPlus_cont.intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [L, R, ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply, fPlus]
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    have hc1 := commute_x_linInv x 1 t (isUnit_linElem_one_of_linearLoop hx t)
    dsimp only [aPlus]
    exact (((Commute.one_left _).sub_left hc1).smul_left c).add_left (hc1.smul_left z)
  have hcomm_a_T : Commute aMinus Tminus := by
    let L : B →L[ℂ] B := ContinuousLinearMap.mul ℂ B aMinus
    let R : B →L[ℂ] B := (ContinuousLinearMap.mul ℂ B).flip aMinus
    change L (∫ t in (0 : ℝ)..1, fMinus t) = R (∫ t in (0 : ℝ)..1, fMinus t)
    rw [← L.intervalIntegral_comp_comm (hfMinus_cont.intervalIntegrable 0 1),
      ← R.intervalIntegral_comp_comm (hfMinus_cont.intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [L, R, ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply, fMinus]
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    have hc1 := commute_x_linInv x 1 t (isUnit_linElem_one_of_linearLoop hx t)
    dsimp only [aMinus]
    exact ((Commute.one_left _).sub_left hc1).add_left (hc1.smul_left w')
  let b : B := e * Splus + (1 - e) * Tminus
  have hab : a * b = 1 := by
    dsimp only [b]
    rw [mul_add, ← mul_assoc, ← hcomm_e_a.eq, hea, mul_assoc, haPlus_S, he.eq,
      ← mul_assoc, ← ((Commute.one_left a).sub_left hcomm_e_a).eq, h1ea, mul_assoc, haMinus_T,
      he.one_sub.eq]
    abel
  have hba : b * a = 1 := by
    dsimp only [b]
    rw [add_mul]
    have h1 : e * Splus * a = e := by
      calc e * Splus * a
          = Splus * (e * a) := by rw [hcomm_e_S.eq, mul_assoc]
        _ = Splus * (e * aPlus) := by rw [hea]
        _ = e * (Splus * aPlus) := by rw [← mul_assoc, ← hcomm_e_S.eq, mul_assoc]
        _ = e * (aPlus * Splus) := by rw [hcomm_a_S.eq]
        _ = e * e := by rw [haPlus_S]
        _ = e := he.eq
    have h2 : (1 - e) * Tminus * a = 1 - e := by
      have hcomm1eT : Commute (1 - e) Tminus := (Commute.one_left Tminus).sub_left hcomm_e_T
      calc (1 - e) * Tminus * a
          = Tminus * ((1 - e) * a) := by rw [hcomm1eT.eq, mul_assoc]
        _ = Tminus * ((1 - e) * aMinus) := by rw [h1ea]
        _ = (1 - e) * (Tminus * aMinus) := by rw [← mul_assoc, ← hcomm1eT.eq, mul_assoc]
        _ = (1 - e) * (aMinus * Tminus) := by rw [hcomm_a_T.eq]
        _ = (1 - e) * (1 - e) := by rw [haMinus_T]
        _ = 1 - e := he.one_sub.eq
    rw [h1, h2]; abel
  exact ⟨⟨a, b, hab, hba⟩, rfl⟩

/-- Any invertible standard linear loop `linearLoop x` in `UnitalLoop B` is connected by a
continuous path of invertible loops to `linearLoop p` for a $*$-projection `p : B`. -/
theorem exists_starProjection_unitPath_linearLoop [PartialOrder B] [StarOrderedRing B]
    {x : B} (hx : IsUnit (linearLoop x)) :
    ∃ (p : B) (_ : IsStarProjection p) (g : unitInterval → UnitalLoop B),
      Continuous g ∧ (∀ s, IsUnit (g s)) ∧ g 0 = linearLoop x ∧ g 1 = linearLoop p := by
  let e : B := circleIdempotent x
  have he : IsIdempotentElem e := isIdempotentElem_circleIdempotent hx
  let p : B := kaplanskyOrthogonalize e
  have hp : IsStarProjection p := isStarProjection_kaplanskyOrthogonalize he
  have hlin_cont : Continuous (linearLoop (B := B)) := by
    rw [Metric.continuous_iff]
    intro y ε hε
    refine ⟨ε / 2, by positivity, fun z hz ↦ ?_⟩
    rw [dist_eq_norm] at hz ⊢
    refine lt_of_le_of_lt ((UnitalLoop.norm_le_iff _ (by positivity)).mpr fun t ↦ ?_)
      (by linarith : 2 * ‖z - y‖ < ε)
    change ‖((1 - z) + circlePhase (t : ℝ) • z) -
        ((1 - y) + circlePhase (t : ℝ) • y)‖ ≤ 2 * ‖z - y‖
    have heq : ((1 - z) + circlePhase (t : ℝ) • z) - ((1 - y) + circlePhase (t : ℝ) • y) =
        -(z - y) + circlePhase (t : ℝ) • (z - y) := by rw [smul_sub]; abel
    rw [heq]
    calc ‖-(z - y) + circlePhase (t : ℝ) • (z - y)‖
        ≤ ‖-(z - y)‖ + ‖circlePhase (t : ℝ) • (z - y)‖ := norm_add_le _ _
      _ = ‖z - y‖ + ‖z - y‖ := by rw [norm_neg, norm_smul, norm_circlePhase, one_mul]
      _ = 2 * ‖z - y‖ := by ring
  let q₁ : unitInterval → B :=
    fun s ↦ ((1 - (s : ℝ) : ℝ) : ℂ) • x + ((s : ℝ) : ℂ) • e
  let q₂ : unitInterval → B :=
    fun s ↦ ((1 - (s : ℝ) : ℝ) : ℂ) • e + ((s : ℝ) : ℂ) • p
  have hq₁_cont : Continuous q₁ :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtypeVal)).smul
      continuous_const).add
      ((Complex.continuous_ofReal.comp continuous_subtypeVal).smul continuous_const)
  have hq₂_cont : Continuous q₂ :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtypeVal)).smul
      continuous_const).add
      ((Complex.continuous_ofReal.comp continuous_subtypeVal).smul continuous_const)
  let γ₁ : Path (linearLoop x) (linearLoop e) :=
    { toFun := fun s ↦ linearLoop (q₁ s)
      continuous_toFun := hlin_cont.comp hq₁_cont
      source' := by simp [q₁]
      target' := by simp [q₁] }
  let γ₂ : Path (linearLoop e) (linearLoop p) :=
    { toFun := fun s ↦ linearLoop (q₂ s)
      continuous_toFun := hlin_cont.comp hq₂_cont
      source' := by simp [q₂]
      target' := by simp [q₂] }
  let γ : Path (linearLoop x) (linearLoop p) := γ₁.trans γ₂
  refine ⟨p, hp, γ, γ.continuous, fun s ↦ ?_, γ.source, γ.target⟩
  by_cases hs : (s : ℝ) ≤ 2⁻¹
  · have hval : γ s = γ₁ ⟨2 * (s : ℝ), by linarith [s.property.1], by linarith⟩ := by
      simp [γ, Path.trans_apply, hs]
    rw [hval]
    exact isUnit_linearLoop_affine_circleIdempotent hx _
  · have hval : γ s = γ₂ ⟨2 * (s : ℝ) - 1, by linarith, by linarith [s.property.2]⟩ := by
      simp [γ, Path.trans_apply, hs]
    rw [hval]
    exact isUnit_linearLoop_of_isIdempotentElem (he.affine_kaplanskyOrthogonalize _)

end HomotopyToProjection

end CStarAlgebra
