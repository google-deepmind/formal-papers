/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MeanInequalities.RealClamp
public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs

import PaperLib.Probability.SingularSPDE.WholeLineSHE.HeatEstimates
import PaperLib.Probability.SingularSPDE.WholeLineSHE.VolterraGronwall
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshCalculus
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshMoments
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshShift
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# White-Noise Finite-Dimensional Laws and Clamped Space-Time Grid Schemes

Provides two law-uniqueness primitives for the whole-line 1D multiplicative stochastic heat
equation, proved unconditionally under standard Lean axioms:

## Main definitions

* `PaperLib.ProbabilityTheory.ClampGrid`: parameters specifying a finite space-time grid on
  `(a₀, T] × (-L, L]`, symmetric clamp threshold `R > 0`, and finitely many query points.
* `PaperLib.ProbabilityTheory.ClampGrid.dt`, `tGrid`, `nX`, `dx`, `yGrid`, `cell`, `stepKern`,
  `schemeIntegrand`: temporal and spatial mesh parameters, space-time grid cells, localized
  heat-kernel step test functions, and piecewise-constant clamped Walsh integrands.
* `PaperLib.ProbabilityTheory.ClampGrid.IsClampGridRealization`: realization of the explicit
  clamped grid scheme on a Walsh probability space with exact Walsh-integral identities.

## Main results

* `PaperLib.ProbabilityTheory.isLineSpaceTimeWhiteNoise_map_vec_eq`,
  `PaperLib.ProbabilityTheory.isLineSpaceTimeWhiteNoise_integral_cexp_eq`: any finite tuple of
  $L^2(\nu)$ test functions evaluated against two space-time white noises has the same joint law
  and hence the same complex exponential expectation under any measurable real functional.
* `PaperLib.ProbabilityTheory.ClampGrid.exists_clampGrid_pair`: unified explicit finite-grid
  clamped time-stepping scheme on $(a_0, T] \times (-L, L]$ realized simultaneously on any two
  Walsh probability spaces with identical query characteristic functions and exact Walsh-integral
  residual identities.

## References

* P. Billingsley, *Convergence of Probability Measures*, 2nd ed., John Wiley & Sons (1999),
  DOI `10.1002/9780470316962`.
* O. Kallenberg, *Foundations of Modern Probability*, 2nd ed., Springer (2002),
  DOI `10.1007/978-1-4757-4015-8`.
* I. Gyöngy, *Lattice Approximations for Stochastic Quasi-Linear Parabolic Partial Differential
  Equations Driven by Space-Time White Noise I*, Potential Analysis 9 (1998), 1–25,
  DOI `10.1023/a:1008615012377`.
* I. Gyöngy, *Lattice Approximations for Stochastic Quasi-Linear Parabolic Partial Differential
  Equations driven by Space-Time White Noise II*, Potential Analysis 11 (1999), 1–37,
  DOI `10.1023/a:1008699504438`.
* L. Bertini and G. Giacomin, *Stochastic Burgers and KPZ Equations from Particle Systems*,
  Communications in Mathematical Physics 183 (1997), 571–607, DOI `10.1007/s002200050044`.
-/

public section

open MeasureTheory Set Filter Real ProbabilityTheory PaperLib.Real
open scoped Topology ENNReal NNReal InnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### 1. Finite-Dimensional White-Noise Law Identity -/

section WhiteNoiseJointLaw

private lemma whiteNoise_vec_charFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsLineSpaceTimeWhiteNoise μ W)
    {ι : Type*} [Fintype ι] {ψ : ι → ℝ × ℝ → ℝ}
    (hψ : ∀ i, MemLp (ψ i) 2 posHalfLineSpaceTimeMeasure) (ξ : EuclideanSpace ℝ ι) :
    charFun (μ.map (fun om ↦ WithLp.toLp 2 (fun i : ι ↦ W (ψ i) om))) ξ =
      ∫ x : ℝ, Complex.exp (↑x * Complex.I) ∂
        gaussianReal 0
          (∫ z, (∑ i : ι, ξ.ofLp i • ψ i) z ^ 2 ∂posHalfLineSpaceTimeMeasure).toNNReal := by
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  let vecW : Ω → ι → ℝ := fun om i ↦ W (ψ i) om
  have hvec_aem : AEMeasurable vecW μ :=
    AEMeasurable.of_eval fun i ↦ (hW.isGaussianProcess.hasGaussianLaw_eval (ψ i)).aemeasurable
  let φ : Ω → EuclideanSpace ℝ ι := fun om ↦ WithLp.toLp 2 (vecW om)
  have hφ_aem : AEMeasurable φ μ := (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable hvec_aem
  have hcont_exp : Continuous (fun x : EuclideanSpace ℝ ι ↦
      Complex.exp (↑⟪x, ξ⟫_ℝ * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul continuous_const)
  rw [charFun_apply, integral_map hφ_aem hcont_exp.aestronglyMeasurable]
  let ψ_lin : ℝ × ℝ → ℝ := ∑ i : ι, ξ.ofLp i • ψ i
  have hψ_lin : MemLp ψ_lin 2 posHalfLineSpaceTimeMeasure :=
    memLp_finset_sum_pi Finset.univ fun i _ ↦ (hψ i).const_smul (ξ.ofLp i)
  have hae_sum : (fun om ↦ ⟪φ om, ξ⟫_ℝ) =ᵐ[μ] W ψ_lin := by
    have h1 := hW.map_finset_sum Finset.univ fun i _ ↦ (hψ i).const_smul (ξ.ofLp i)
    have h2 : ∀ᵐ om ∂μ, ∀ i : ι, W (ξ.ofLp i • ψ i) om = ξ.ofLp i * W (ψ i) om :=
      ae_all_iff.mpr fun i ↦ hW.map_smul (ξ.ofLp i) (ψ i) (hψ i)
    filter_upwards [h1, h2] with om hom1 hom2
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    change (∑ i : ι, ξ.ofLp i * W (ψ i) om) = W ψ_lin om
    rw [hom1]
    exact Finset.sum_congr rfl fun i _ ↦ (hom2 i).symm
  have hcongr : ∫ om, Complex.exp (↑⟪φ om, ξ⟫_ℝ * Complex.I) ∂μ =
      ∫ om, Complex.exp (↑(W ψ_lin om) * Complex.I) ∂μ :=
    integral_congr_ae (hae_sum.mono fun om hom ↦ by dsimp only at hom ⊢; rw [hom])
  rw [hcongr]
  have hgl : HasGaussianLaw (W ψ_lin) μ := hW.isGaussianProcess.hasGaussianLaw_eval ψ_lin
  have hcexp_cont : Continuous (fun x : ℝ ↦ Complex.exp (↑x * Complex.I)) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  rw [← integral_map hgl.aemeasurable hcexp_cont.aestronglyMeasurable,
    hW.map_eq_gaussianReal hψ_lin]

/-- Any finite tuple of $L^2(\nu)$ test functions evaluated against two space-time white noises
has the exact same joint law. -/
theorem isLineSpaceTimeWhiteNoise_map_vec_eq {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    {W₁ : (ℝ × ℝ → ℝ) → Ω₁ → ℝ} {W₂ : (ℝ × ℝ → ℝ) → Ω₂ → ℝ}
    (hW₁ : IsLineSpaceTimeWhiteNoise μ₁ W₁) (hW₂ : IsLineSpaceTimeWhiteNoise μ₂ W₂)
    {ι : Type*} [Finite ι] {ψ : ι → ℝ × ℝ → ℝ}
    (hψ : ∀ i, MemLp (ψ i) 2 posHalfLineSpaceTimeMeasure) :
    μ₁.map (fun om i ↦ W₁ (ψ i) om) = μ₂.map (fun om i ↦ W₂ (ψ i) om) := by
  have : Fintype ι := Fintype.ofFinite ι
  have : IsProbabilityMeasure μ₁ := hW₁.isProbabilityMeasure
  have : IsProbabilityMeasure μ₂ := hW₂.isProbabilityMeasure
  let vecW₁ : Ω₁ → ι → ℝ := fun om i ↦ W₁ (ψ i) om
  let vecW₂ : Ω₂ → ι → ℝ := fun om i ↦ W₂ (ψ i) om
  have hv₁ : AEMeasurable vecW₁ μ₁ :=
    AEMeasurable.of_eval fun i ↦ (hW₁.isGaussianProcess.hasGaussianLaw_eval (ψ i)).aemeasurable
  have hv₂ : AEMeasurable vecW₂ μ₂ :=
    AEMeasurable.of_eval fun i ↦ (hW₂.isGaussianProcess.hasGaussianLaw_eval (ψ i)).aemeasurable
  let φ₁ : Ω₁ → EuclideanSpace ℝ ι := fun om ↦ WithLp.toLp 2 (vecW₁ om)
  let φ₂ : Ω₂ → EuclideanSpace ℝ ι := fun om ↦ WithLp.toLp 2 (vecW₂ om)
  have hφ₁ : AEMeasurable φ₁ μ₁ := (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable hv₁
  have hφ₂ : AEMeasurable φ₂ μ₂ := (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable hv₂
  have hφ_eq : μ₁.map φ₁ = μ₂.map φ₂ :=
    Measure.ext_of_charFun (funext fun ξ ↦
      (whiteNoise_vec_charFun hW₁ hψ ξ).trans (whiteNoise_vec_charFun hW₂ hψ ξ).symm)
  refine Measure.ext fun s hs ↦ ?_
  have hofLp_m : Measurable (WithLp.ofLp : EuclideanSpace ℝ ι → ι → ℝ) :=
    (PiLp.continuous_ofLp 2 _).measurable
  have h1 : μ₁.map vecW₁ s = (μ₁.map φ₁) (WithLp.ofLp ⁻¹' s) := by
    rw [Measure.map_apply_of_aemeasurable hv₁ hs,
      Measure.map_apply_of_aemeasurable hφ₁ (hofLp_m hs)]
    rfl
  have h2 : μ₂.map vecW₂ s = (μ₂.map φ₂) (WithLp.ofLp ⁻¹' s) := by
    rw [Measure.map_apply_of_aemeasurable hv₂ hs,
      Measure.map_apply_of_aemeasurable hφ₂ (hofLp_m hs)]
    rfl
  rw [h1, h2, hφ_eq]

/-- Any measurable real functional of finitely many $L^2(\nu)$ white-noise pairings has the same
complex exponential expectation under any two space-time white noises. -/
theorem isLineSpaceTimeWhiteNoise_integral_cexp_eq {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    {W₁ : (ℝ × ℝ → ℝ) → Ω₁ → ℝ} {W₂ : (ℝ × ℝ → ℝ) → Ω₂ → ℝ}
    (hW₁ : IsLineSpaceTimeWhiteNoise μ₁ W₁) (hW₂ : IsLineSpaceTimeWhiteNoise μ₂ W₂)
    {ι : Type*} [Finite ι] {ψ : ι → ℝ × ℝ → ℝ}
    (hψ : ∀ i, MemLp (ψ i) 2 posHalfLineSpaceTimeMeasure)
    {Φ : (ι → ℝ) → ℝ} (hΦ : Measurable Φ) :
    ∫ om, Complex.exp (↑(Φ (fun i ↦ W₁ (ψ i) om)) * Complex.I) ∂μ₁ =
      ∫ om, Complex.exp (↑(Φ (fun i ↦ W₂ (ψ i) om)) * Complex.I) ∂μ₂ := by
  have hv₁ : AEMeasurable (fun om i ↦ W₁ (ψ i) om) μ₁ :=
    AEMeasurable.of_eval fun i ↦ (hW₁.isGaussianProcess.hasGaussianLaw_eval (ψ i)).aemeasurable
  have hv₂ : AEMeasurable (fun om i ↦ W₂ (ψ i) om) μ₂ :=
    AEMeasurable.of_eval fun i ↦ (hW₂.isGaussianProcess.hasGaussianLaw_eval (ψ i)).aemeasurable
  have hm : Measurable (fun v : ι → ℝ ↦ Complex.exp (↑(Φ v) * Complex.I)) :=
    Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp hΦ).mul measurable_const)
  rw [← integral_map hv₁ hm.aestronglyMeasurable, ← integral_map hv₂ hm.aestronglyMeasurable,
    isLineSpaceTimeWhiteNoise_map_vec_eq hW₁ hW₂ hψ]

end WhiteNoiseJointLaw

/-! ### 2. Unified Explicit Finite-Grid Clamped Time-Stepping Scheme -/

section ClampedGridScheme

/-- Parameters specifying a finite clamped space-time grid on $(a_0, T] \times (-L, L]$ together
with finitely many query points $(t_q, x_q)$. -/
structure ClampGrid where
  /-- Diffusivity $\alpha > 0$. -/
  α : ℝ
  /-- Coupling constant $\lambda \in \mathbb{R}$. -/
  lam : ℝ
  /-- Terminal time $T > 0$. -/
  T : ℝ
  /-- Lower temporal cutoff $a_0 \in [0, T)$. -/
  a₀ : ℝ
  /-- Number of temporal steps $K \ge 1$. -/
  K : ℕ
  /-- Integer spatial cutoff radius $L \ge 1$. -/
  lNat : ℕ
  /-- Spatial subdivisions per unit interval $mX \ge 1$. -/
  mX : ℕ
  /-- Symmetric clamp threshold $R > 0$. -/
  R : ℝ
  /-- Number of query points. -/
  r : ℕ
  /-- Query times in $[0, T]$. -/
  tq : Fin r → ℝ
  /-- Query spatial coordinates. -/
  xq : Fin r → ℝ
  hα : 0 < α
  ha₀ : 0 ≤ a₀
  ha₀T : a₀ < T
  hK : 1 ≤ K
  hL : 1 ≤ lNat
  hMx : 1 ≤ mX
  hR : 0 < R
  htq : ∀ q, tq q ∈ Icc (0 : ℝ) T

namespace ClampGrid

/-- Temporal mesh step $\Delta t = (T - a_0) / K$. -/
@[expose] noncomputable def dt (g : ClampGrid) : ℝ := (g.T - g.a₀) / (g.K : ℝ)

lemma dt_def (g : ClampGrid) : g.dt = (g.T - g.a₀) / (g.K : ℝ) := rfl

lemma dt_pos (g : ClampGrid) : 0 < g.dt :=
  div_pos (sub_pos.mpr g.ha₀T) (Nat.cast_pos.mpr g.hK)

/-- Temporal grid node $t_k = a_0 + k \Delta t$. -/
@[expose] noncomputable def tGrid (g : ClampGrid) (k : ℕ) : ℝ := g.a₀ + (k : ℝ) * g.dt

lemma tGrid_def (g : ClampGrid) (k : ℕ) : g.tGrid k = g.a₀ + (k : ℝ) * g.dt := rfl

lemma tGrid_zero (g : ClampGrid) : g.tGrid 0 = g.a₀ := by simp [tGrid]

lemma tGrid_K (g : ClampGrid) : g.tGrid g.K = g.T := by
  dsimp only [tGrid, dt]
  have hKne : (g.K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp g.hK)
  field_simp [hKne]; ring

lemma tGrid_nonneg (g : ClampGrid) (k : ℕ) : 0 ≤ g.tGrid k :=
  add_nonneg g.ha₀ (mul_nonneg (Nat.cast_nonneg k) g.dt_pos.le)

lemma tGrid_ge_a₀ (g : ClampGrid) (k : ℕ) : g.a₀ ≤ g.tGrid k :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) g.dt_pos.le)

lemma tGrid_le_T (g : ClampGrid) {k : ℕ} (hk : k ≤ g.K) : g.tGrid k ≤ g.T := by
  rw [← g.tGrid_K]
  dsimp only [tGrid]
  have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hk) g.dt_pos.le
  linarith

lemma tGrid_mono (g : ClampGrid) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : g.tGrid k₁ ≤ g.tGrid k₂ := by
  dsimp only [tGrid]
  have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr h) g.dt_pos.le
  linarith

lemma tGrid_strictMono (g : ClampGrid) : StrictMono g.tGrid := fun _ _ h ↦ by
  dsimp only [tGrid]
  have := mul_lt_mul_of_pos_right (Nat.cast_lt (α := ℝ).mpr h) g.dt_pos
  linarith

lemma tGrid_succ_sub (g : ClampGrid) (k : ℕ) : g.tGrid (k + 1) - g.tGrid k = g.dt := by
  dsimp only [tGrid]; push_cast; ring

/-- Total number of spatial grid cells $nX = 2 L mX$. -/
@[expose] def nX (g : ClampGrid) : ℕ := 2 * g.lNat * g.mX

lemma nX_def (g : ClampGrid) : g.nX = 2 * g.lNat * g.mX := rfl

lemma nX_pos (g : ClampGrid) : 0 < g.nX := by
  dsimp only [nX]; have := g.hL; have := g.hMx; positivity

/-- Spatial mesh step $\Delta x = 1 / mX$. -/
@[expose] noncomputable def dx (g : ClampGrid) : ℝ := 1 / (g.mX : ℝ)

lemma dx_def (g : ClampGrid) : g.dx = 1 / (g.mX : ℝ) := rfl

lemma dx_pos (g : ClampGrid) : 0 < g.dx := div_pos one_pos (Nat.cast_pos.mpr g.hMx)

lemma dx_le_one (g : ClampGrid) : g.dx ≤ 1 := by
  dsimp only [dx]
  exact div_le_one_of_le₀ (by exact_mod_cast g.hMx) (Nat.cast_nonneg _)

/-- Spatial grid node $y_j = -L + j \Delta x$. -/
@[expose] noncomputable def yGrid (g : ClampGrid) (j : ℕ) : ℝ := -(g.lNat : ℝ) + (j : ℝ) * g.dx

lemma yGrid_def (g : ClampGrid) (j : ℕ) :
    g.yGrid j = -(g.lNat : ℝ) + (j : ℝ) * g.dx := rfl

lemma yGrid_zero (g : ClampGrid) : g.yGrid 0 = -(g.lNat : ℝ) := by simp [yGrid]

lemma yGrid_nX (g : ClampGrid) : g.yGrid g.nX = (g.lNat : ℝ) := by
  dsimp only [yGrid, nX, dx]
  have hMne : (g.mX : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp g.hMx)
  push_cast; field_simp [hMne]; ring

lemma yGrid_strictMono (g : ClampGrid) : StrictMono g.yGrid := fun _ _ h ↦ by
  dsimp only [yGrid]
  have := mul_lt_mul_of_pos_right (Nat.cast_lt (α := ℝ).mpr h) g.dx_pos
  linarith

lemma yGrid_succ_sub (g : ClampGrid) (j : ℕ) : g.yGrid (j + 1) - g.yGrid j = g.dx := by
  dsimp only [yGrid]; push_cast; ring

/-- Every spatial cell $[y_l, y_{l+1}]$ lies inside a single unit integer interval $[m, m+1]$
with $|m| \le L$. -/
lemma cell_y_mem_intBox (g : ClampGrid) (l : Fin g.nX) :
    ∃ m : ℤ, |(m : ℝ)| ≤ (g.lNat : ℝ) ∧
      g.yGrid l.val ∈ Icc (m : ℝ) ((m : ℝ) + 1) ∧
      g.yGrid (l.val + 1) ∈ Icc (m : ℝ) ((m : ℝ) + 1) := by
  let q : ℕ := l.val / g.mX
  let rem : ℕ := l.val % g.mX
  have hMpos : 0 < g.mX := g.hMx
  have hMne : (g.mX : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
  have hdiv : l.val = q * g.mX + rem := (Nat.div_add_mod' l.val g.mX).symm
  have hrem_lt : rem < g.mX := Nat.mod_lt l.val hMpos
  have hq_lt : q < 2 * g.lNat := by
    have hl : l.val < 2 * g.lNat * g.mX := l.isLt
    exact (Nat.div_lt_iff_lt_mul hMpos).mpr hl
  let m : ℤ := -(g.lNat : ℤ) + (q : ℤ)
  refine ⟨m, ?_, ?_, ?_⟩
  · have hm_ge : -(g.lNat : ℝ) ≤ (m : ℝ) := by dsimp only [m]; push_cast; linarith
    have hm_le : (m : ℝ) ≤ (g.lNat : ℝ) := by
      dsimp only [m]; push_cast
      have hq_le : (q : ℝ) ≤ 2 * (g.lNat : ℝ) := by exact_mod_cast hq_lt.le
      linarith
    exact abs_le.mpr ⟨hm_ge, hm_le⟩
  · have hy : g.yGrid l.val = (m : ℝ) + (rem : ℝ) / (g.mX : ℝ) := by
      dsimp only [yGrid, dx, m]
      rw [hdiv]; push_cast; field_simp [hMne]; ring
    rw [hy]
    have hnn : (0 : ℝ) ≤ (rem : ℝ) / (g.mX : ℝ) := by positivity
    have hle : (rem : ℝ) / (g.mX : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast hrem_lt.le) (Nat.cast_nonneg _)
    exact ⟨by linarith, by linarith⟩
  · have hy : g.yGrid (l.val + 1) = (m : ℝ) + ((rem : ℝ) + 1) / (g.mX : ℝ) := by
      dsimp only [yGrid, dx, m]
      rw [hdiv]; push_cast; field_simp [hMne]; ring
    rw [hy]
    have hnn : (0 : ℝ) ≤ ((rem : ℝ) + 1) / (g.mX : ℝ) := by positivity
    have hle : ((rem : ℝ) + 1) / (g.mX : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast Nat.succ_le_of_lt hrem_lt) (Nat.cast_nonneg _)
    exact ⟨by linarith, by linarith⟩

/-- Space-time grid cell $(t_m, t_{m+1}] \times (y_l, y_{l+1}]$. -/
@[expose] noncomputable def cell (g : ClampGrid) (m : Fin g.K) (l : Fin g.nX) : Set (ℝ × ℝ) :=
  Ioc (g.tGrid m.val) (g.tGrid (m.val + 1)) ×ˢ Ioc (g.yGrid l.val) (g.yGrid (l.val + 1))

lemma cell_def (g : ClampGrid) (m : Fin g.K) (l : Fin g.nX) :
    g.cell m l = Ioc (g.tGrid m.val) (g.tGrid (m.val +
        1)) ×ˢ Ioc (g.yGrid l.val) (g.yGrid (l.val + 1)) :=
  rfl

lemma cell_unique (g : ClampGrid) {m₁ m₂ : Fin g.K} {l₁ l₂ : Fin g.nX} {z : ℝ × ℝ}
    (h₁ : z ∈ g.cell m₁ l₁) (h₂ : z ∈ g.cell m₂ l₂) : m₁ = m₂ ∧ l₁ = l₂ := by
  have hm : m₁ = m₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : g.tGrid (m₁.val + 1) ≤ g.tGrid m₂.val := g.tGrid_mono (Nat.succ_le_of_lt hlt)
      linarith [h₁.1.2, h₂.1.1]
    · have hle : g.tGrid (m₂.val + 1) ≤ g.tGrid m₁.val := g.tGrid_mono (Nat.succ_le_of_lt hgt)
      linarith [h₂.1.2, h₁.1.1]
  have hl : l₁ = l₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : g.yGrid (l₁.val + 1) ≤ g.yGrid l₂.val :=
        g.yGrid_strictMono.monotone (Nat.succ_le_of_lt hlt)
      linarith [h₁.2.2, h₂.2.1]
    · have hle : g.yGrid (l₂.val + 1) ≤ g.yGrid l₁.val :=
        g.yGrid_strictMono.monotone (Nat.succ_le_of_lt hgt)
      linarith [h₂.2.2, h₁.2.1]
  exact ⟨hm, hl⟩

private lemma exists_fin_Ioc_of_step {N : ℕ} {a b d : ℝ} (hd : 0 < d)
    (hb : b = a + (N : ℝ) * d) {u : ℝ} (hu : u ∈ Ioc a b) :
    ∃ i : Fin N, u ∈ Ioc (a + (i.val : ℝ) * d) (a + ((i.val + 1 : ℕ) : ℝ) * d) := by
  have hpos : 0 < (u - a) / d := div_pos (sub_pos.mpr hu.1) hd
  let q : ℕ := ⌈(u - a) / d⌉₊ - 1
  have hceil_pos : 1 ≤ ⌈(u - a) / d⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
  have hq_succ : q + 1 = ⌈(u - a) / d⌉₊ := Nat.sub_add_cancel hceil_pos
  have hle_N : ⌈(u - a) / d⌉₊ ≤ N := by
    refine Nat.ceil_le.mpr ?_
    rw [div_le_iff₀ hd]
    linarith [hu.2, hb]
  have hq_lt : q < N := by omega
  refine ⟨⟨q, hq_lt⟩, ?_, ?_⟩
  · have hlt : (q : ℝ) < (u - a) / d := by
      have : q < ⌈(u - a) / d⌉₊ := by omega
      exact (Nat.lt_ceil (a := (u - a) / d) (n := q)).mp this
    have hmul := (lt_div_iff₀ hd).mp hlt
    linarith
  · have hle : (u - a) / d ≤ ((q + 1 : ℕ) : ℝ) := by
      rw [hq_succ]; exact Nat.le_ceil _
    have hmul := (div_le_iff₀ hd).mp hle
    linarith

lemma exists_cell_mem_iff (g : ClampGrid) (z : ℝ × ℝ) :
    (∃ (m : Fin g.K) (l : Fin g.nX), z ∈ g.cell m l) ↔
      z.1 ∈ Ioc g.a₀ g.T ∧ z.2 ∈ Ioc (-(g.lNat : ℝ)) (g.lNat : ℝ) := by
  constructor
  · rintro ⟨m, l, hz⟩
    refine ⟨⟨(g.tGrid_ge_a₀ m.val).trans_lt hz.1.1, hz.1.2.trans (g.tGrid_le_T m.isLt)⟩,
      ⟨?_, ?_⟩⟩
    · have h0 : -(g.lNat : ℝ) ≤ g.yGrid l.val := by
        rw [← g.yGrid_zero]; exact g.yGrid_strictMono.monotone (Nat.zero_le _)
      exact h0.trans_lt hz.2.1
    · have hN : g.yGrid (l.val + 1) ≤ (g.lNat : ℝ) := by
        rw [← g.yGrid_nX]; exact g.yGrid_strictMono.monotone l.isLt
      exact hz.2.2.trans hN
  · rintro ⟨hz1, hz2⟩
    obtain ⟨m, hm⟩ := exists_fin_Ioc_of_step g.dt_pos g.tGrid_K.symm hz1
    obtain ⟨l, hl⟩ := exists_fin_Ioc_of_step g.dx_pos g.yGrid_nX.symm hz2
    exact ⟨m, l, hm, hl⟩

/-- Exact heat-kernel test function restricted to a single grid cell $(m, l)$. -/
@[expose] noncomputable def stepKern (g : ClampGrid) (t x : ℝ) (m : Fin g.K) (l : Fin g.nX)
    (z : ℝ × ℝ) : ℝ :=
  (g.cell m l).indicator
    (fun z ↦ if 0 < z.1 ∧ z.1 < t then g.lam * lineHeatKernel g.α (t - z.1) (x - z.2) else 0) z

lemma stepKern_def (g : ClampGrid) (t x : ℝ) (m : Fin g.K) (l : Fin g.nX) (z : ℝ × ℝ) :
    g.stepKern t x m l z = (g.cell m l).indicator
      (fun z ↦ if 0 < z.1 ∧ z.1 < t then g.lam * lineHeatKernel g.α (t - z.1) (x - z.2) else 0)
      z := rfl

lemma stepKern_eq_zero_of_not_mem (g : ClampGrid) (t x : ℝ) (m : Fin g.K) (l : Fin g.nX)
    {z : ℝ × ℝ} (hz : z.1 ∉ Ioc (g.tGrid m.val) (g.tGrid (m.val + 1))) :
    g.stepKern t x m l z = 0 :=
  indicator_of_notMem (fun (h : z ∈ g.cell m l) ↦ hz h.1) _

lemma stepKern_eq_zero_of_lt (g : ClampGrid) (t x : ℝ) (m : Fin g.K) (l : Fin g.nX)
    {z : ℝ × ℝ} (hz : t < z.1) : g.stepKern t x m l z = 0 := by
  dsimp only [stepKern]
  by_cases hc : z ∈ g.cell m l
  · rw [indicator_of_mem hc, ite_eq_right fun h ↦ not_lt_of_gt hz h.2]
  · exact indicator_of_notMem hc _

lemma stepKern_eq_zero_of_le_tGrid (g : ClampGrid) {t : ℝ} (x : ℝ)
    {m : Fin g.K} (hm : t ≤ g.tGrid m.val) (l : Fin g.nX) :
    g.stepKern t x m l = 0 := by
  ext z
  by_cases hc : z ∈ g.cell m l
  · exact g.stepKern_eq_zero_of_lt t x m l (hm.trans_lt hc.1.1)
  · exact indicator_of_notMem hc _

@[fun_prop] lemma measurable_stepKern (g : ClampGrid) (t x : ℝ) (m : Fin g.K) (l : Fin g.nX) :
    Measurable (g.stepKern t x m l) := by
  have hm : MeasurableSet {z : ℝ × ℝ | 0 < z.1 ∧ z.1 < t} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const)
  have hcell : MeasurableSet (g.cell m l) := measurableSet_Ioc.prod measurableSet_Ioc
  exact ((measurable_const.mul ((measurable_lineHeatKernel g.α).comp
    ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd)))).ite
    hm measurable_const).indicator hcell

lemma memLp_stepKern (g : ClampGrid) (t x : ℝ) (m : Fin g.K) (l : Fin g.nX) :
    MemLp (g.stepKern t x m l) 2 posHalfLineSpaceTimeMeasure := by
  have hmeas := g.measurable_stepKern t x m l
  by_cases ht : 0 < t
  · refine (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr ?_
    let F : ℝ × ℝ → ℝ := fun z ↦
      if 0 < z.1 ∧ z.1 < t then (g.lam * lineHeatKernel g.α (t - z.1) (x - z.2)) ^ 2 else 0
    have hF_int : Integrable F posHalfLineSpaceTimeMeasure := by
      have hF_meas : Measurable F := by
        have hm : MeasurableSet {z : ℝ × ℝ | 0 < z.1 ∧ z.1 < t} :=
          (measurableSet_lt measurable_const measurable_fst).inter
            (measurableSet_lt measurable_fst measurable_const)
        exact ((measurable_const.mul ((measurable_lineHeatKernel g.α).comp
          ((measurable_const.sub measurable_fst).prodMk
            (measurable_const.sub measurable_snd)))).pow_const 2).ite hm measurable_const
      refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
      have hinner : ∀ s : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal ‖F (s, y)‖ =
          (Ioc 0 t).indicator
            (fun s ↦ ENNReal.ofReal (g.lam ^ 2 * (2 * √(Real.pi * g.α * (t - s)))⁻¹)) s := by
        intro s
        by_cases hs : 0 < s ∧ s < t
        · rw [indicator_of_mem (show s ∈ Ioc 0 t from ⟨hs.1, hs.2.le⟩)]
          have hcongr : ∀ y : ℝ, ENNReal.ofReal ‖F (s, y)‖ =
              ENNReal.ofReal (g.lam ^ 2 * lineHeatKernel g.α (t - s) (x - y) ^ 2) := fun y ↦ by
            dsimp only [F]; rw [ite_eq_left hs, Real.norm_of_nonneg (sq_nonneg _), mul_pow]
          rw [lintegral_congr hcongr,
            ← ofReal_integral_eq_lintegral_ofReal
              ((integrable_lineHeatKernel_sq g.hα (sub_pos.mpr hs.2) x).const_mul (g.lam ^ 2))
              (.of_forall fun _ ↦ by positivity),
            MeasureTheory.integral_const_mul, integral_lineHeatKernel_sq g.hα (sub_pos.mpr hs.2) x]
        · by_cases hst : s = t
          · rw [hst, indicator_of_mem (show t ∈ Ioc 0 t from ⟨ht, le_rfl⟩)]
            have h0 : ∀ y : ℝ, F (t, y) = 0 := fun y ↦ by
              dsimp only [F]; exact ite_eq_right fun h ↦ lt_irrefl _ h.2
            simp [h0, sub_self]
          · have hnot : s ∉ Ioc 0 t := fun h ↦ hs ⟨h.1, lt_of_le_of_ne h.2 hst⟩
            rw [indicator_of_notMem hnot]
            have h0 : ∀ y : ℝ, F (s, y) = 0 := fun y ↦ by
              dsimp only [F]; exact ite_eq_right hs
            simp [h0]
      change ∫⁻ z, ‖F z‖ₑ ∂posHalfLineSpaceTimeMeasure < ⊤
      have hen : ∀ z, ‖F z‖ₑ = ENNReal.ofReal ‖F z‖ := fun z ↦ by
        rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
      simp_rw [hen]
      rw [posHalfLineSpaceTimeMeasure_def,
        lintegral_prod _ hF_meas.norm.ennreal_ofReal.aemeasurable]
      simp_rw [hinner]
      rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_self_of_subset_left Ioc_subset_Ioi_self]
      have hint_s : IntegrableOn (fun s : ℝ ↦ g.lam ^ 2 * (2 * √(Real.pi * g.α * (t - s)))⁻¹)
          (Ioc 0 t) := by
        have h := integrableOn_inv_sqrt_sub ht.le
        rw [← integrableOn_Ioc_iff_integrableOn_Ioo] at h
        have h' : IntegrableOn (fun s : ℝ ↦ g.lam ^ 2 / (2 * √(Real.pi * g.α)) * (√(t - s))⁻¹)
            (Ioc 0 t) := h.const_mul (g.lam ^ 2 / (2 * √(Real.pi * g.α)))
        refine h'.congr_fun (fun s _ ↦ ?_) measurableSet_Ioc
        have hα := g.hα
        rw [Real.sqrt_mul (by positivity : 0 ≤ Real.pi * g.α)]
        have hne1 : √(Real.pi * g.α) ≠ 0 := by positivity
        field_simp [hne1]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_s (.of_forall fun _ ↦ by positivity)]
      exact ENNReal.ofReal_lt_top
    refine hF_int.mono' (hmeas.pow_const 2).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [stepKern, F]
    by_cases hc : z ∈ g.cell m l
    · rw [indicator_of_mem hc]
      by_cases hlt : 0 < z.1 ∧ z.1 < t
      · rw [ite_eq_left hlt, ite_eq_left hlt]
      · rw [ite_eq_right hlt, ite_eq_right hlt, zero_pow two_ne_zero]
    · rw [indicator_of_notMem hc, zero_pow two_ne_zero]
      split_ifs <;> positivity
  · have hzero : g.stepKern t x m l = 0 := by
      ext z; dsimp only [stepKern]
      by_cases hc : z ∈ g.cell m l
      · rw [indicator_of_mem hc, ite_eq_right fun h ↦ ht (h.1.trans h.2)]; rfl
      · rw [indicator_of_notMem hc]; rfl
    rw [hzero]; exact MemLp.zero

/-- Piecewise-constant space-time Walsh integrand generated by a clamped grid array `V`. -/
@[expose] noncomputable def schemeIntegrand {Ω : Type*} (g : ClampGrid)
    (V : Fin g.K → Fin g.nX → Ω → ℝ) (t x : ℝ) (z : ℝ × ℝ) (om : Ω) : ℝ :=
  ∑ m : Fin g.K, ∑ l : Fin g.nX, g.stepKern t x m l z * clampR g.R (V m l om)

lemma schemeIntegrand_def {Ω : Type*} (g : ClampGrid)
    (V : Fin g.K → Fin g.nX → Ω → ℝ) (t x : ℝ) (z : ℝ × ℝ) (om : Ω) :
    g.schemeIntegrand V t x z om =
      ∑ m : Fin g.K, ∑ l : Fin g.nX, g.stepKern t x m l z * clampR g.R (V m l om) := rfl

lemma schemeIntegrand_of_mem_cell {Ω : Type*} (g : ClampGrid)
    (V : Fin g.K → Fin g.nX → Ω → ℝ) (t x : ℝ) {m : Fin g.K} {l : Fin g.nX} {z : ℝ × ℝ}
    (hz : z ∈ g.cell m l) (ht : 0 < z.1 ∧ z.1 < t) (om : Ω) :
    g.schemeIntegrand V t x z om =
      g.lam * lineHeatKernel g.α (t - z.1) (x - z.2) * clampR g.R (V m l om) := by
  dsimp only [schemeIntegrand]
  rw [Finset.sum_eq_single m]
  · rw [Finset.sum_eq_single l]
    · dsimp only [stepKern]; rw [indicator_of_mem hz, ite_eq_left ht]
    · intro l' _ hne
      have hnot : z ∉ g.cell m l' := fun h ↦ hne (g.cell_unique h hz).2
      dsimp only [stepKern]; rw [indicator_of_notMem hnot, zero_mul]
    · intro hl; exact absurd (Finset.mem_univ l) hl
  · intro m' _ hne
    refine Finset.sum_eq_zero fun l' _ ↦ ?_
    have hnot : z ∉ g.cell m' l' := fun h ↦ hne (g.cell_unique h hz).1
    dsimp only [stepKern]; rw [indicator_of_notMem hnot, zero_mul]
  · intro hm; exact absurd (Finset.mem_univ m) hm

lemma schemeIntegrand_of_not_mem {Ω : Type*} (g : ClampGrid)
    (V : Fin g.K → Fin g.nX → Ω → ℝ) (t x : ℝ) {z : ℝ × ℝ} (om : Ω)
    (hnot : ¬(z.1 ∈ Ioc g.a₀ g.T ∧ z.2 ∈ Ioc (-(g.lNat : ℝ)) (g.lNat : ℝ)) ∨
      ¬(0 < z.1 ∧ z.1 < t)) :
    g.schemeIntegrand V t x z om = 0 := by
  dsimp only [schemeIntegrand]
  refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  rcases hnot with hbox | ht
  · have hc : z ∉ g.cell m l := fun h ↦ hbox ((g.exists_cell_mem_iff z).mp ⟨m, l, h⟩)
    dsimp only [stepKern]; rw [indicator_of_notMem hc, zero_mul]
  · dsimp only [stepKern]
    by_cases hc : z ∈ g.cell m l
    · rw [indicator_of_mem hc, ite_eq_right ht, zero_mul]
    · rw [indicator_of_notMem hc, zero_mul]

/-- A realization of the clamped grid scheme `(g, P)` on a Walsh probability space
`(μ, ℱ, W, J)` with exact Walsh-integral representation at every grid and query point. -/
structure IsClampGridRealization {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (ℱ : Filtration ℝ mΩ) (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ)
    (g : ClampGrid) (P : ℝ → ℝ → ℝ)
    (V_grid : Fin g.K → Fin g.nX → Ω → ℝ) (V_query : Fin g.r → Ω → ℝ) : Prop where
  grid_meas : ∀ (m : Fin g.K) (l : Fin g.nX), Measurable[ℱ (g.tGrid m.val)] (V_grid m l)
  grid_memLp : ∀ (m : Fin g.K) (l : Fin g.nX), MemLp (V_grid m l) 2 μ
  query_memLp : ∀ q : Fin g.r, MemLp (V_query q) 2 μ
  scheme_pred : ∀ t x : ℝ, IsLinePredictableWalshIntegrand μ ℱ g.T (g.schemeIntegrand V_grid t x)
  grid_eq : ∀ (m : Fin g.K) (l : Fin g.nX),
    V_grid m l =ᵐ[μ] fun om ↦
      P (g.tGrid m.val) (g.yGrid l.val) +
          J (g.schemeIntegrand V_grid (g.tGrid m.val) (g.yGrid l.val)) om
  query_eq : ∀ q : Fin g.r,
    V_query q =ᵐ[μ] fun om ↦
      P (g.tq q) (g.xq q) + J (g.schemeIntegrand V_grid (g.tq q) (g.xq q)) om

private abbrev Idx (g : ClampGrid) : Type :=
  ((Fin g.K × Fin g.nX) ⊕ Fin g.r) × (Fin g.K × Fin g.nX)

private noncomputable def idxKern (g : ClampGrid) (idx : Idx g) : ℝ × ℝ → ℝ :=
  match idx.1 with
  | Sum.inl (k, j) => g.stepKern (g.tGrid k.val) (g.yGrid j.val) idx.2.1 idx.2.2
  | Sum.inr q => g.stepKern (g.tq q) (g.xq q) idx.2.1 idx.2.2

private lemma memLp_idxKern (g : ClampGrid) (idx : Idx g) :
    MemLp (idxKern g idx) 2 posHalfLineSpaceTimeMeasure := by
  rcases idx with ⟨a | q, m, l⟩
  · rcases a with ⟨k, j⟩; exact g.memLp_stepKern _ _ m l
  · exact g.memLp_stepKern _ _ m l

private noncomputable def gridValDet (g : ClampGrid) (P : ℝ → ℝ → ℝ) (w : Idx g → ℝ) :
    (k : ℕ) → Fin g.nX → ℝ
  | 0, j => P (g.tGrid 0) (g.yGrid j.val)
  | k + 1, j =>
    if hk : k + 1 < g.K then
      P (g.tGrid (k + 1)) (g.yGrid j.val) +
        ∑ m : Fin (k + 1), ∑ l : Fin g.nX,
          clampR g.R (gridValDet g P w m.val l) *
            w (Sum.inl (⟨k + 1, hk⟩, j), (⟨m.val, Nat.lt_trans m.isLt hk⟩, l))
    else 0

private noncomputable def queryValDet (g : ClampGrid) (P : ℝ → ℝ → ℝ) (w : Idx g → ℝ)
    (q : Fin g.r) : ℝ :=
  P (g.tq q) (g.xq q) +
    ∑ m : Fin g.K, ∑ l : Fin g.nX,
      clampR g.R (gridValDet g P w m.val l) * w (Sum.inr q, (m, l))

private noncomputable def gridValMeas {Ω : Type*} (g : ClampGrid) (P : ℝ → ℝ → ℝ)
    (Y : Fin g.K → Fin g.nX → Fin g.K → Fin g.nX → Ω → ℝ) :
    (k : ℕ) → Fin g.nX → Ω → ℝ
  | 0, j, _ => P (g.tGrid 0) (g.yGrid j.val)
  | k + 1, j, om =>
    if hk : k + 1 < g.K then
      P (g.tGrid (k + 1)) (g.yGrid j.val) +
        ∑ m : Fin (k + 1), ∑ l : Fin g.nX,
          clampR g.R (gridValMeas g P Y m.val l om) *
            Y ⟨k + 1, hk⟩ j ⟨m.val, Nat.lt_trans m.isLt hk⟩ l om
    else 0

private lemma measurable_gridValDet (g : ClampGrid) (P : ℝ → ℝ → ℝ) :
    ∀ (k : ℕ) (j : Fin g.nX), Measurable (fun w : Idx g → ℝ ↦ gridValDet g P w k j)
  | 0, j => by
    have heq : (fun w : Idx g → ℝ ↦ gridValDet g P w 0 j) = fun _ ↦ P (g.tGrid 0) (g.yGrid j.val) :=
      funext fun _ ↦ by rw [gridValDet]
    rw [heq]; exact measurable_const
  | k + 1, j => by
    have heq : (fun w : Idx g → ℝ ↦ gridValDet g P w (k + 1) j) = fun w ↦
        if hk : k + 1 < g.K then
          P (g.tGrid (k + 1)) (g.yGrid j.val) +
            ∑ m : Fin (k + 1), ∑ l : Fin g.nX,
              clampR g.R (gridValDet g P w m.val l) *
                w (Sum.inl (⟨k + 1, hk⟩, j), (⟨m.val, Nat.lt_trans m.isLt hk⟩, l))
        else 0 := funext fun w ↦ by rw [gridValDet]
    rw [heq]
    by_cases hk : k + 1 < g.K
    · simp only [dite_eq_left hk]
      refine measurable_const.add (Finset.measurable_sum _ fun m _ ↦
        Finset.measurable_sum _ fun l _ ↦ ?_)
      exact ((measurable_clampR g.R).comp (measurable_gridValDet g P m.val l)).mul
        (measurable_pi_apply _)
    · simp only [dite_eq_right hk]; exact measurable_const

private lemma measurable_queryValDet (g : ClampGrid) (P : ℝ → ℝ → ℝ) (q : Fin g.r) :
    Measurable (fun w : Idx g → ℝ ↦ queryValDet g P w q) :=
  measurable_const.add (Finset.measurable_sum _ fun m _ ↦ Finset.measurable_sum _ fun l _ ↦
    ((measurable_clampR g.R).comp (measurable_gridValDet g P m.val l)).mul (measurable_pi_apply _))

private lemma exists_realization_of_walsh {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (g : ClampGrid) (hJ : IsLineWalshIntegralFor μ ℱ g.T W J) (P : ℝ → ℝ → ℝ) :
    ∃ (V_grid : Fin g.K → Fin g.nX → Ω → ℝ) (V_query : Fin g.r → Ω → ℝ),
      IsClampGridRealization μ ℱ J g P V_grid V_query ∧
      ∀ q : Fin g.r,
        V_query q =ᵐ[μ] fun om ↦ queryValDet g P (fun idx ↦ W (idxKern g idx) om) q := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let vecW : Ω → Idx g → ℝ := fun om idx ↦ W (idxKern g idx) om
  choose Y hY_meas hY_ae using fun (k : Fin g.K) (j : Fin g.nX) (m : Fin g.K) (l : Fin g.nX) ↦
    hJ.causal_past (g.tGrid k.val) (g.tGrid_nonneg k.val)
      (g.stepKern (g.tGrid k.val) (g.yGrid j.val) m l) (g.memLp_stepKern _ _ m l)
      (fun z hz ↦ g.stepKern_eq_zero_of_lt _ _ m l hz)
  have hV_rec_meas : ∀ (k : ℕ) (hk : k < g.K) (j : Fin g.nX),
      Measurable[ℱ (g.tGrid k)] (gridValMeas g P Y k j) := fun k ↦
    Nat.strongRecOn k fun k ih hk j ↦ by
      cases k with
      | zero =>
        have heq : gridValMeas g P Y 0 j = fun _ ↦ P (g.tGrid 0) (g.yGrid j.val) :=
          funext fun _ ↦ by rw [gridValMeas]
        rw [heq]; exact measurable_const
      | succ k' =>
        have heq : gridValMeas g P Y (k' + 1) j = fun om ↦ P (g.tGrid (k' + 1)) (g.yGrid j.val) +
            ∑ m : Fin (k' + 1), ∑ l : Fin g.nX,
              clampR g.R (gridValMeas g P Y m.val l om) *
                Y ⟨k' + 1, hk⟩ j ⟨m.val, Nat.lt_trans m.isLt hk⟩ l om :=
          funext fun om ↦ by rw [gridValMeas, dite_eq_left hk]
        rw [heq]
        refine measurable_const.add (Finset.measurable_sum _ fun m _ ↦
          Finset.measurable_sum _ fun l _ ↦ ?_)
        have hm_meas : Measurable[ℱ (g.tGrid (k' + 1))] (gridValMeas g P Y m.val l) :=
          (ih m.val m.isLt (Nat.lt_trans m.isLt hk) l).mono (ℱ.mono (g.tGrid_mono m.isLt.le)) le_rfl
        exact ((measurable_clampR g.R).comp hm_meas).mul (hY_meas ⟨k' + 1, hk⟩ j _ l)
  have hV_rec_ae : ∀ (k : ℕ) (hk : k < g.K) (j : Fin g.nX),
      gridValMeas g P Y k j =ᵐ[μ] fun om ↦ gridValDet g P (vecW om) k j := fun k ↦
    Nat.strongRecOn k fun k ih hk j ↦ by
      cases k with
      | zero =>
        exact .of_forall fun _ ↦ by dsimp only; simp only [gridValMeas, gridValDet]
      | succ k' =>
        have h1 : ∀ᵐ om ∂μ, ∀ (m : Fin (k' + 1)) (l : Fin g.nX),
            gridValMeas g P Y m.val l om = gridValDet g P (vecW om) m.val l :=
          ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun l ↦ ih m.val m.isLt (Nat.lt_trans m.isLt hk) l
        have h2 : ∀ᵐ om ∂μ, ∀ (m : Fin (k' + 1)) (l : Fin g.nX),
            Y ⟨k' + 1, hk⟩ j ⟨m.val, Nat.lt_trans m.isLt hk⟩ l om =
              vecW om (Sum.inl (⟨k' + 1, hk⟩, j), (⟨m.val, Nat.lt_trans m.isLt hk⟩, l)) :=
          ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun l ↦
            (hY_ae ⟨k' + 1, hk⟩ j ⟨m.val, Nat.lt_trans m.isLt hk⟩ l).symm
        filter_upwards [h1, h2] with om hom1 hom2
        rw [gridValMeas, dite_eq_left hk, gridValDet, dite_eq_left hk]
        congr 1
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hom1 m l, hom2 m l]
  let V_grid : Fin g.K → Fin g.nX → Ω → ℝ := fun m l ↦ gridValMeas g P Y m.val l
  let V_query : Fin g.r → Ω → ℝ := fun q om ↦ queryValDet g P (vecW om) q
  have hgrid_meas : ∀ (m : Fin g.K) (l : Fin g.nX), Measurable[ℱ (g.tGrid m.val)] (V_grid m l) :=
    fun m l ↦ hV_rec_meas m.val m.isLt l
  have hclamp_inf : ∀ (m : Fin g.K) (l : Fin g.nX),
      MemLp (fun om ↦ clampR g.R (V_grid m l om)) ⊤ μ := fun m l ↦
    memLp_top_of_bound
      (((measurable_clampR g.R).comp ((hgrid_meas m l).mono (ℱ.le _) le_rfl)).aestronglyMeasurable)
      g.R (.of_forall fun om ↦ by rw [Real.norm_eq_abs]; exact abs_clampR_le g.hR.le _)
  have hterm_pred : ∀ (t x : ℝ) (m : Fin g.K) (l : Fin g.nX),
      IsLinePredictableWalshIntegrand μ ℱ g.T
        (fun z om ↦ g.stepKern t x m l z * clampR g.R (V_grid m l om)) := fun t x m l ↦
    isLinePredictableWalshIntegrand_of_L2_mul_bounded (g.tGrid_nonneg m.val)
      (g.tGrid_mono (Nat.le_succ m.val)) (g.tGrid_le_T m.isLt) (g.memLp_stepKern t x m l)
      (fun z hz ↦ g.stepKern_eq_zero_of_not_mem t x m l hz)
      ((measurable_clampR g.R).comp (hgrid_meas m l)) (hclamp_inf m l)
  have hscheme_pred : ∀ t x : ℝ,
      IsLinePredictableWalshIntegrand μ ℱ g.T (g.schemeIntegrand V_grid t x) := fun t x ↦ by
    have heq : g.schemeIntegrand V_grid t x =
        ∑ m : Fin g.K, ∑ l : Fin g.nX,
          (fun z om ↦ g.stepKern t x m l z * clampR g.R (V_grid m l om)) := by
      ext z om; simp [schemeIntegrand]
    rw [heq]
    exact IsLinePredictableWalshIntegrand.finset_sum Finset.univ fun m _ ↦
      IsLinePredictableWalshIntegrand.finset_sum Finset.univ fun l _ ↦ hterm_pred t x m l
  have hJ_scheme : ∀ t x : ℝ,
      J (g.schemeIntegrand V_grid t x) =ᵐ[μ] fun om ↦
        ∑ m : Fin g.K, ∑ l : Fin g.nX,
          clampR g.R (V_grid m l om) * W (g.stepKern t x m l) om := fun t x ↦ by
    have heq : g.schemeIntegrand V_grid t x =
        ∑ m : Fin g.K, ∑ l : Fin g.nX,
          (fun z om ↦ g.stepKern t x m l z * clampR g.R (V_grid m l om)) := by
      ext z om; simp [schemeIntegrand]
    rw [heq]
    have hsum1 := hJ.map_finset_sum Finset.univ (H := fun m : Fin g.K ↦
        ∑ l : Fin g.nX, (fun z om ↦ g.stepKern t x m l z * clampR g.R (V_grid m l om)))
      fun m _ ↦ IsLinePredictableWalshIntegrand.finset_sum Finset.univ fun l _ ↦
        hterm_pred t x m l
    have hsum2 : ∀ᵐ om ∂μ, ∀ m : Fin g.K,
        J (∑ l : Fin g.nX, (fun z om' ↦ g.stepKern t x m l z * clampR g.R (V_grid m l om'))) om =
          ∑ l : Fin g.nX,
            J (fun z om' ↦ g.stepKern t x m l z * clampR g.R (V_grid m l om')) om :=
      ae_all_iff.mpr fun m ↦ hJ.map_finset_sum Finset.univ fun l _ ↦ hterm_pred t x m l
    have hmul : ∀ᵐ om ∂μ, ∀ (m : Fin g.K) (l : Fin g.nX),
        J (fun z om' ↦ g.stepKern t x m l z * clampR g.R (V_grid m l om')) om =
          clampR g.R (V_grid m l om) * W (g.stepKern t x m l) om :=
      ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun l ↦
        hJ.mul_bounded_ae_eq (g.tGrid_nonneg m.val) (g.tGrid_mono (Nat.le_succ m.val))
          (g.tGrid_le_T m.isLt) (g.memLp_stepKern t x m l)
          (fun z hz ↦ g.stepKern_eq_zero_of_not_mem t x m l hz)
          ((measurable_clampR g.R).comp (hgrid_meas m l)) (hclamp_inf m l)
    filter_upwards [hsum1, hsum2, hmul] with om hs1 hs2 hm
    rw [hs1]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hs2 m]
    exact Finset.sum_congr rfl fun l _ ↦ hm m l
  have hgrid_eq : ∀ (k : Fin g.K) (j : Fin g.nX),
      V_grid k j =ᵐ[μ] fun om ↦
        P (g.tGrid k.val) (g.yGrid j.val) +
          J (g.schemeIntegrand V_grid (g.tGrid k.val) (g.yGrid j.val)) om := fun k j ↦ by
    have hJ0 := hJ_scheme (g.tGrid k.val) (g.yGrid j.val)
    have hvan : ∀ᵐ om ∂μ, ∀ (m : Fin g.K) (l : Fin g.nX), k.val ≤ m.val →
        W (g.stepKern (g.tGrid k.val) (g.yGrid j.val) m l) om = 0 := by
      refine ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun l ↦ ?_
      by_cases hkm : k.val ≤ m.val
      · have hzero : g.stepKern (g.tGrid k.val) (g.yGrid j.val) m l = 0 :=
          g.stepKern_eq_zero_of_le_tGrid (g.yGrid j.val) (g.tGrid_mono hkm) l
        filter_upwards [hJ.whiteNoise.map_zero] with om hom _
        rw [hzero]; exact hom
      · exact .of_forall fun _ h ↦ absurd h hkm
    have hY_all : ∀ᵐ om ∂μ, ∀ (m : Fin g.K) (l : Fin g.nX),
        Y k j m l om = W (g.stepKern (g.tGrid k.val) (g.yGrid j.val) m l) om :=
      ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun l ↦ (hY_ae k j m l).symm
    filter_upwards [hJ0, hvan, hY_all] with om hJom hvanom hYom
    rw [hJom]
    rcases k with ⟨k, hk⟩
    cases k with
    | zero =>
      dsimp only [V_grid]
      rw [gridValMeas]
      have hsum0 : (∑ m : Fin g.K, ∑ l : Fin g.nX,
          clampR g.R (V_grid m l om) * W (g.stepKern (g.tGrid 0) (g.yGrid j.val) m l) om) = 0 :=
        Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun l _ ↦ by
          rw [hvanom m l (Nat.zero_le _), mul_zero]
      rw [hsum0, add_zero]
    | succ k' =>
      dsimp only [V_grid]
      rw [gridValMeas, dite_eq_left hk]
      congr 1
      have hsum_split : (∑ m : Fin g.K, ∑ l : Fin g.nX,
            clampR g.R (gridValMeas g P Y m.val l om) *
              W (g.stepKern (g.tGrid (k' + 1)) (g.yGrid j.val) m l) om) =
          ∑ m : Fin g.K, if m.val < k' + 1 then
            ∑ l : Fin g.nX, clampR g.R (gridValMeas g P Y m.val l om) *
              W (g.stepKern (g.tGrid (k' + 1)) (g.yGrid j.val) m l) om
          else 0 := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases hlt : m.val < k' + 1
        · rw [ite_eq_left hlt]
        · rw [ite_eq_right hlt]
          exact Finset.sum_eq_zero fun l _ ↦ by
            rw [hvanom m l (not_lt.mp hlt), mul_zero]
      rw [hsum_split, ← Finset.sum_filter]
      refine Finset.sum_bij (fun (m : Fin (k' + 1)) _ ↦ (⟨m.val, Nat.lt_trans m.isLt hk⟩ : Fin g.K))
        (fun m _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.isLt⟩)
        (fun m₁ _ m₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin g.K → ℕ) h))
        (fun m hm ↦ ⟨⟨m.val, (Finset.mem_filter.mp hm).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_)
      rw [hYom ⟨m.val, Nat.lt_trans m.isLt hk⟩ l]
  have hquery_eq : ∀ q : Fin g.r,
      V_query q =ᵐ[μ] fun om ↦
        P (g.tq q) (g.xq q) + J (g.schemeIntegrand V_grid (g.tq q) (g.xq q)) om := fun q ↦ by
    have hV_all : ∀ᵐ om ∂μ, ∀ (m : Fin g.K) (l : Fin g.nX),
        V_grid m l om = gridValDet g P (vecW om) m.val l :=
      ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun l ↦ hV_rec_ae m.val m.isLt l
    filter_upwards [hJ_scheme (g.tq q) (g.xq q), hV_all] with om hJom hVom
    rw [hJom]
    dsimp only [V_query, queryValDet]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hVom m l]; rfl
  have hgrid_lp : ∀ (m : Fin g.K) (l : Fin g.nX), MemLp (V_grid m l) 2 μ := fun m l ↦
    ((memLp_const _).add (hJ.isometry _ (hscheme_pred _ _)).1).ae_eq (hgrid_eq m l).symm
  have hquery_lp : ∀ q : Fin g.r, MemLp (V_query q) 2 μ := fun q ↦
    ((memLp_const _).add (hJ.isometry _ (hscheme_pred _ _)).1).ae_eq (hquery_eq q).symm
  exact ⟨V_grid, V_query,
    ⟨hgrid_meas, hgrid_lp, hquery_lp, hscheme_pred, hgrid_eq, hquery_eq⟩,
    fun q ↦ .of_forall fun _ ↦ rfl⟩

/-- Simultaneous realization of the clamped space-time grid scheme `(g, P)` on any two Walsh
probability spaces, with identical query characteristic functions and exact Walsh-integral
representation on each space. -/
theorem exists_clampGrid_pair {Ω₁ Ω₂ : Type*} [mΩ₁ : MeasurableSpace Ω₁] [mΩ₂ : MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {ℱ₁ : Filtration ℝ mΩ₁}
    {W₁ : (ℝ × ℝ → ℝ) → Ω₁ → ℝ} {J₁ : (ℝ × ℝ → Ω₁ → ℝ) → Ω₁ → ℝ}
    {μ₂ : Measure Ω₂} {ℱ₂ : Filtration ℝ mΩ₂}
    {W₂ : (ℝ × ℝ → ℝ) → Ω₂ → ℝ} {J₂ : (ℝ × ℝ → Ω₂ → ℝ) → Ω₂ → ℝ}
    (g : ClampGrid)
    (hJ₁ : IsLineWalshIntegralFor μ₁ ℱ₁ g.T W₁ J₁)
    (hJ₂ : IsLineWalshIntegralFor μ₂ ℱ₂ g.T W₂ J₂)
    (P : ℝ → ℝ → ℝ) :
    ∃ (V₁_grid : Fin g.K → Fin g.nX → Ω₁ → ℝ) (V₁_query : Fin g.r → Ω₁ → ℝ)
      (V₂_grid : Fin g.K → Fin g.nX → Ω₂ → ℝ) (V₂_query : Fin g.r → Ω₂ → ℝ),
      IsClampGridRealization μ₁ ℱ₁ J₁ g P V₁_grid V₁_query ∧
      IsClampGridRealization μ₂ ℱ₂ J₂ g P V₂_grid V₂_query ∧
      ∀ ξ : Fin g.r → ℝ,
        ∫ om, Complex.exp (↑(∑ q : Fin g.r, ξ q * V₁_query q om) * Complex.I) ∂μ₁ =
          ∫ om, Complex.exp (↑(∑ q : Fin g.r, ξ q * V₂_query q om) * Complex.I) ∂μ₂ := by
  obtain ⟨V₁_g, V₁_q, hR₁, hq₁⟩ := exists_realization_of_walsh g hJ₁ P
  obtain ⟨V₂_g, V₂_q, hR₂, hq₂⟩ := exists_realization_of_walsh g hJ₂ P
  refine ⟨V₁_g, V₁_q, V₂_g, V₂_q, hR₁, hR₂, fun ξ ↦ ?_⟩
  let Φ : (Idx g → ℝ) → ℝ := fun w ↦ ∑ q : Fin g.r, ξ q * queryValDet g P w q
  have hΦ : Measurable Φ :=
    Finset.measurable_sum _ fun q _ ↦ measurable_const.mul (measurable_queryValDet g P q)
  have h1 : ∫ om, Complex.exp (↑(∑ q : Fin g.r, ξ q * V₁_q q om) * Complex.I) ∂μ₁ =
      ∫ om, Complex.exp (↑(Φ (fun idx ↦ W₁ (idxKern g idx) om)) * Complex.I) ∂μ₁ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr hq₁] with om hom
    dsimp only [Φ]
    congr 3; exact Finset.sum_congr rfl fun q _ ↦ by rw [hom q]
  have h2 : ∫ om, Complex.exp (↑(∑ q : Fin g.r, ξ q * V₂_q q om) * Complex.I) ∂μ₂ =
      ∫ om, Complex.exp (↑(Φ (fun idx ↦ W₂ (idxKern g idx) om)) * Complex.I) ∂μ₂ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr hq₂] with om hom
    dsimp only [Φ]
    congr 3; exact Finset.sum_congr rfl fun q _ ↦ by rw [hom q]
  rw [h1, h2]
  exact isLineSpaceTimeWhiteNoise_integral_cexp_eq
    hJ₁.whiteNoise hJ₂.whiteNoise (memLp_idxKern g) hΦ

end ClampGrid

/-! ### 3. Non-Vacuity Witness -/

-- Concrete non-degenerate `ClampGrid` inhabitant with `K = 2`, `mX = 2`, `r = 2`.
example : ∃ g : ClampGrid, g.dt = 1 / 2 ∧ g.nX = 4 ∧ g.dx = 1 / 2 := by
  let g : ClampGrid :=
    { α := 1
      lam := 1
      T := 1
      a₀ := 0
      K := 2
      lNat := 1
      mX := 2
      R := 1
      r := 2
      tq := fun q ↦ if q.val = 0 then 1 / 4 else 3 / 4
      xq := fun q ↦ if q.val = 0 then -1 / 2 else 1 / 2
      hα := zero_lt_one
      ha₀ := le_rfl
      ha₀T := zero_lt_one
      hK := by norm_num
      hL := le_rfl
      hMx := by norm_num
      hR := zero_lt_one
      htq := fun q ↦ by split_ifs <;> constructor <;> norm_num }
  exact ⟨g, by norm_num [ClampGrid.dt, g], by decide, by norm_num [ClampGrid.dx, g]⟩

end ClampedGridScheme

end PaperLib.ProbabilityTheory
