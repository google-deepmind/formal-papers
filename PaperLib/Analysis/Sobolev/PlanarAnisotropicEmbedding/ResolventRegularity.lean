module

public import PaperLib.Analysis.Sobolev.AnisotropicMorrey.Basic
public import PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding.WeakResolvent
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

import PaperLib.Analysis.Sobolev.AnisotropicMorrey.Embedding
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import TauCeti.Analysis.Fourier.L2Multiplier.DilationLimit
import TauCeti.Analysis.Fourier.L2Multiplier.L1
import TauCeti.Analysis.Fourier.L2Multiplier.Operator
import TauCeti.Analysis.Fourier.L2Multiplier.SquareIntegrableSymbol
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent

/-!
# Resolvent Regularity and $W^{(2,1)}_2 \cap C_0$ Bootstrap for Weak KP-II Solutions

$L^p$ bootstrap, $L^2$-bounded derivative symbols, anisotropic Sobolev regularity
$W^{(2,1)}_2(\mathbb{R}^2) \cap C_0(\mathbb{R}^2) \cap L^\infty(\mathbb{R}^2)$, and pointwise
PDE identity for weak stationary planar KP-II solutions on `E₂ := EuclideanSpace ℝ (Fin 2)`.

1. **Finite-step $L^p$ bootstrap**:
   Starting from $u \in L^6(\mathbb{R}^2)$ and the weak resolvent decomposition in
   `PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding.WeakResolvent`, iterating along
   $1/s_{k+1} = \max(1/12, (p-1)/s_k - 2/3)$ yields $u \in L^{12}(\mathbb{R}^2)$ and hence
   $g = (1 + \lambda) u + f(u) \in L^2(\mathbb{R}^2)$ (`memLp_g_two_of_weak`).
2. **Anisotropic $W^{(2,1)}_2 \cap C_0 \cap L^\infty$ regularity and strong KP-II identity**:
   Using the bounded Hermitian-symmetric symbols `kpSymXx`, `kpSymY`, `kpSymW`, and
   `kpSymAntiderivDyy`, `exists_anisoW21_and_pde_of_weak` establishes
   `MemAnisoW21 2 u.val uxx uy`, a continuous vanishing-at-infinity bounded representative
   `u_cont : C₀(E₂, ℝ)`, weak derivatives $\partial_x(D_x^{-1} u_y) = u_y$ and
   $\partial_x w_{zz} = \partial_y(D_x^{-1} u_y)$, and the a.e. PDE identity
   $-u_{xx} + w_{zz} - \lambda u = f(u)$, together with a zero-solution sanity check
   `exists_weak_kp_regularity_zero`.

## Main declarations

* `PlanarKP.memLp_g_two_of_weak`, `PlanarKP.exists_anisoW21_and_pde_of_weak`,
  `PlanarKP.exists_weak_kp_regularity_zero`

## References

* Claudianor O. Alves, Rui Ding, Chao Ji, *Existence and multiplicity of normalized solutions
  for the generalized Kadomtsev-Petviashvili equation in $\mathbb{R}^2$*, arXiv:2506.04967
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PlanarKP

open Filter FourierMultiplier FourierTransform MeasureTheory Metric Set TauCeti.PlanarKPEnergy
  Topology
open TauCeti (MemAnisoW21 PlanarKPEnergy memAnisoW21_iff)
open scoped ComplexInnerProductSpace ContDiff ENNReal InnerProductSpace LineDeriv NNReal Real
  SchwartzMap ZeroAtInfty

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "e₀" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e₁" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

local instance instFactOneLeOfRealSixFifthsReg : Fact (1 ≤ ENNReal.ofReal (6 / 5 : ℝ)) :=
  ⟨by norm_num⟩

local instance instFactOneLeOfRealTwoReg : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) :=
  PaperLib.Analysis.Fourier.fact_one_le_ofReal (by norm_num)

local instance instFactOneLeOfRealSixReg : Fact (1 ≤ ENNReal.ofReal (6 : ℝ)) :=
  PaperLib.Analysis.Fourier.fact_one_le_ofReal (by norm_num)

section RegularitySymbolsAndBootstrap

open PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding

private def kpSymXx (ξ : E₂) : ℂ :=
  (-((2 * Real.pi * ξ 0) ^ 2 : ℝ) : ℂ) * anisotropicEmbedSym0 ξ

private lemma kpSymXx_def (ξ : E₂) :
    kpSymXx ξ = (-((2 * Real.pi * ξ 0) ^ 2 : ℝ) : ℂ) * anisotropicEmbedSym0 ξ := by rfl

private def kpSymY (ξ : E₂) : ℂ :=
  if ξ 0 = 0 then 0 else (2 * Real.pi * Complex.I * (ξ 1 : ℂ)) * anisotropicEmbedSym0 ξ

private lemma kpSymY_def (ξ : E₂) :
    kpSymY ξ = if ξ 0 = 0 then 0 else
      (2 * Real.pi * Complex.I * (ξ 1 : ℂ)) * anisotropicEmbedSym0 ξ := by rfl

private def kpSymW (ξ : E₂) : ℂ :=
  if ξ 0 = 0 then 0 else ((ξ 1 / ξ 0 : ℝ) : ℂ) * anisotropicEmbedSym0 ξ

private lemma kpSymW_def (ξ : E₂) :
    kpSymW ξ = if ξ 0 = 0 then 0 else
      ((ξ 1 / ξ 0 : ℝ) : ℂ) * anisotropicEmbedSym0 ξ := by rfl

private def kpSymAntiderivDyy (ξ : E₂) : ℂ :=
  if ξ 0 = 0 then 0 else (((ξ 1 / ξ 0) ^ 2 : ℝ) : ℂ) * anisotropicEmbedSym0 ξ

private lemma kpSymAntiderivDyy_def (ξ : E₂) :
    kpSymAntiderivDyy ξ = if ξ 0 = 0 then 0 else
      (((ξ 1 / ξ 0) ^ 2 : ℝ) : ℂ) * anisotropicEmbedSym0 ξ := by rfl

@[simp]
private lemma kpSymXx_eq_zero {ξ : E₂} (h0 : ξ 0 = 0) : kpSymXx ξ = 0 := by
  simp [kpSymXx_def, h0]

@[simp]
private lemma kpSymXx_zero : kpSymXx 0 = 0 := kpSymXx_eq_zero rfl

@[simp]
private lemma kpSymY_eq_zero {ξ : E₂} (h0 : ξ 0 = 0) : kpSymY ξ = 0 := by
  simp [kpSymY_def, h0]

@[simp]
private lemma kpSymY_zero : kpSymY 0 = 0 := kpSymY_eq_zero rfl

@[simp]
private lemma kpSymW_eq_zero {ξ : E₂} (h0 : ξ 0 = 0) : kpSymW ξ = 0 := by
  simp [kpSymW_def, h0]

@[simp]
private lemma kpSymW_zero : kpSymW 0 = 0 := kpSymW_eq_zero rfl

@[simp]
private lemma kpSymAntiderivDyy_eq_zero {ξ : E₂} (h0 : ξ 0 = 0) : kpSymAntiderivDyy ξ = 0 := by
  simp [kpSymAntiderivDyy_def, h0]

@[simp]
private lemma kpSymAntiderivDyy_zero : kpSymAntiderivDyy 0 = 0 := kpSymAntiderivDyy_eq_zero rfl

private lemma kpSymXx_norm_le (ξ : E₂) : ‖kpSymXx ξ‖ ≤ 1 := by
  have hD_eq : anisotropicDenom ξ = 1 + (2 * Real.pi * ξ 0) ^ 2 + (ξ 1 / ξ 0) ^ 2 := rfl
  have hSym0_eq : anisotropicEmbedSym0 ξ = ((1 / anisotropicDenom ξ : ℝ) : ℂ) := rfl
  have hDpos : 0 < anisotropicDenom ξ := by linarith [one_le_anisotropicDenom ξ]
  rw [kpSymXx_def, hSym0_eq, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _), Complex.norm_real,
    Real.norm_of_nonneg (one_div_nonneg.2 hDpos.le), mul_one_div]
  refine div_le_one_of_le₀ ?_ hDpos.le
  rw [hD_eq]
  linarith [sq_nonneg (ξ 1 / ξ 0)]

private lemma kpSymY_norm_le (ξ : E₂) : ‖kpSymY ξ‖ ≤ Real.pi := by
  rw [kpSymY_def]; split_ifs with h0
  · rw [norm_zero]; positivity
  · have hD_eq : anisotropicDenom ξ = 1 + (2 * Real.pi * ξ 0) ^ 2 + (ξ 1 / ξ 0) ^ 2 := rfl
    have hSym0_eq : anisotropicEmbedSym0 ξ = ((1 / anisotropicDenom ξ : ℝ) : ℂ) := rfl
    have hDpos : 0 < anisotropicDenom ξ := by linarith [one_le_anisotropicDenom ξ]
    have ham := two_mul_le_add_sq |2 * Real.pi * ξ 0| |ξ 1 / ξ 0|
    rw [sq_abs, sq_abs] at ham
    have hD_ge : 2 * Real.pi * |ξ 1| ≤ anisotropicDenom ξ := by
      have heq : 2 * |2 * Real.pi * ξ 0| * |ξ 1 / ξ 0| = 4 * Real.pi * |ξ 1| := by
        rw [abs_mul, abs_of_pos Real.two_pi_pos, abs_div]
        have hx0 : 0 < |ξ 0| := abs_pos.2 h0
        field_simp [hx0.ne']; ring
      have h2pi : 2 * Real.pi * |ξ 1| ≤ 4 * Real.pi * |ξ 1| := by
        nlinarith [abs_nonneg (ξ 1), Real.pi_pos]
      rw [hD_eq]; linarith [heq, ham, h2pi]
    rw [norm_mul, norm_mul, norm_mul,
      show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, hSym0_eq, Complex.norm_real,
      Real.norm_of_nonneg (one_div_nonneg.2 hDpos.le), mul_one_div, div_le_iff₀ hDpos]
    calc 2 * Real.pi * |ξ 1| ≤ anisotropicDenom ξ := hD_ge
      _ ≤ Real.pi * anisotropicDenom ξ := by
          have : 1 ≤ Real.pi := by linarith [Real.two_le_pi]
          nlinarith [hDpos]

private lemma kpSymW_norm_le (ξ : E₂) : ‖kpSymW ξ‖ ≤ 1 / 2 := by
  rw [kpSymW_def]; split_ifs with h0
  · rw [norm_zero]; norm_num
  · have hD_eq : anisotropicDenom ξ = 1 + (2 * Real.pi * ξ 0) ^ 2 + (ξ 1 / ξ 0) ^ 2 := rfl
    have hSym0_eq : anisotropicEmbedSym0 ξ = ((1 / anisotropicDenom ξ : ℝ) : ℂ) := rfl
    have hDpos : 0 < anisotropicDenom ξ := by linarith [one_le_anisotropicDenom ξ]
    have ham : 2 * |ξ 1 / ξ 0| ≤ 1 + (ξ 1 / ξ 0) ^ 2 := by
      simpa [sq_abs] using two_mul_le_add_sq (1 : ℝ) |ξ 1 / ξ 0|
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hSym0_eq,
      Complex.norm_real, Real.norm_of_nonneg (one_div_nonneg.2 hDpos.le), mul_one_div,
      div_le_iff₀ hDpos, hD_eq]
    linarith [sq_nonneg (2 * Real.pi * ξ 0), ham]

private lemma kpSymAntiderivDyy_norm_le (ξ : E₂) : ‖kpSymAntiderivDyy ξ‖ ≤ 1 := by
  rw [kpSymAntiderivDyy_def]; split_ifs with h0
  · rw [norm_zero]; exact zero_le_one
  · have hD_eq : anisotropicDenom ξ = 1 + (2 * Real.pi * ξ 0) ^ 2 + (ξ 1 / ξ 0) ^ 2 := rfl
    have hSym0_eq : anisotropicEmbedSym0 ξ = ((1 / anisotropicDenom ξ : ℝ) : ℂ) := rfl
    have hDpos : 0 < anisotropicDenom ξ := by linarith [one_le_anisotropicDenom ξ]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
      hSym0_eq, Complex.norm_real,
      Real.norm_of_nonneg (one_div_nonneg.2 hDpos.le), mul_one_div]
    refine div_le_one_of_le₀ ?_ hDpos.le
    rw [hD_eq]; linarith [sq_nonneg (2 * Real.pi * ξ 0)]

private lemma kpSymXx_neg (ξ : E₂) : kpSymXx (-ξ) = star (kpSymXx ξ) := by
  simp [kpSymXx_def, anisotropicEmbedSym0_neg, mul_comm]

private lemma kpSymY_neg (ξ : E₂) : kpSymY (-ξ) = star (kpSymY ξ) := by
  by_cases h0 : ξ 0 = 0
  · simp [h0]
  · simp [kpSymY_def, h0, anisotropicEmbedSym0_neg, mul_comm]

private lemma kpSymW_neg (ξ : E₂) : kpSymW (-ξ) = star (kpSymW ξ) := by
  by_cases h0 : ξ 0 = 0
  · simp [h0]
  · simp [kpSymW_def, h0, anisotropicEmbedSym0_neg, mul_comm]

private lemma kpSymAntiderivDyy_neg (ξ : E₂) :
    kpSymAntiderivDyy (-ξ) = star (kpSymAntiderivDyy ξ) := by
  by_cases h0 : ξ 0 = 0
  · simp [h0]
  · simp [kpSymAntiderivDyy_def, h0, anisotropicEmbedSym0_neg, mul_comm]

private lemma volume_coord0_eq_zero : (volume : Measure E₂) {ξ : E₂ | ξ 0 = 0} = 0 :=
  Measure.addHaar_submodule volume
    (LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toLinearMap) fun htop ↦ by
      have : e₀ ∈ LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toLinearMap :=
        htop ▸ Submodule.mem_top
      simp at this

private lemma kpEmbedSym0_memLp_top_loc :
    MemLp anisotropicEmbedSym0 ∞ (volume : Measure E₂) :=
  memLp_top_of_bound measurable_anisotropicEmbedSym0.aestronglyMeasurable 1
    (.of_forall norm_anisotropicEmbedSym0_le)

private lemma kpSymXx_memLp_top : MemLp kpSymXx ∞ (volume : Measure E₂) :=
  memLp_top_of_bound (Measurable.aestronglyMeasurable (by
    rw [show kpSymXx = fun ξ : E₂ ↦ (-(((2 * Real.pi * ξ 0) ^ 2 : ℝ) : ℂ)) *
        anisotropicEmbedSym0 ξ from funext fun ξ ↦ by simp [kpSymXx_def]]
    have m0 : Measurable (fun ξ : E₂ ↦ ξ 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable
    exact (Complex.continuous_ofReal.measurable.comp
      ((measurable_const.mul m0).pow_const 2)).neg.mul measurable_anisotropicEmbedSym0))
    1 (.of_forall kpSymXx_norm_le)

private lemma measurable_kpSym_ite {g : E₂ → ℂ} (hg : Measurable g) :
    Measurable (fun ξ : E₂ ↦ if ξ 0 = 0 then 0 else g ξ * anisotropicEmbedSym0 ξ) :=
  Measurable.ite (measurableSet_eq_fun
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable measurable_const)
    measurable_const (hg.mul measurable_anisotropicEmbedSym0)

private lemma kpSymY_memLp_top : MemLp kpSymY ∞ (volume : Measure E₂) :=
  memLp_top_of_bound (Measurable.aestronglyMeasurable (by
    rw [show kpSymY = fun ξ : E₂ ↦ if ξ 0 = 0 then 0 else
        (2 * Real.pi * Complex.I * (ξ 1 : ℂ)) * anisotropicEmbedSym0 ξ
      from funext kpSymY_def]
    exact measurable_kpSym_ite (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.measurable))))
    Real.pi (.of_forall kpSymY_norm_le)

private lemma kpSymW_memLp_top : MemLp kpSymW ∞ (volume : Measure E₂) :=
  memLp_top_of_bound (Measurable.aestronglyMeasurable (by
    rw [show kpSymW = fun ξ : E₂ ↦ if ξ 0 = 0 then 0 else
        ((ξ 1 / ξ 0 : ℝ) : ℂ) * anisotropicEmbedSym0 ξ from funext kpSymW_def]
    exact measurable_kpSym_ite (Complex.continuous_ofReal.measurable.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.measurable.div
        (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable))))
    (1 / 2) (.of_forall kpSymW_norm_le)

private lemma kpSymAntiderivDyy_memLp_top :
    MemLp kpSymAntiderivDyy ∞ (volume : Measure E₂) :=
  memLp_top_of_bound (Measurable.aestronglyMeasurable (by
    rw [show kpSymAntiderivDyy = fun ξ : E₂ ↦ if ξ 0 = 0 then 0 else
        (((ξ 1 / ξ 0) ^ 2 : ℝ) : ℂ) * anisotropicEmbedSym0 ξ
      from funext kpSymAntiderivDyy_def]
    exact measurable_kpSym_ite (Complex.continuous_ofReal.measurable.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.measurable.div
        (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable).pow_const 2))))
    1 (.of_forall kpSymAntiderivDyy_norm_le)

private lemma memLp_val_bootstrap {u : PlanarKPEnergy} {lambda_ : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) {q p C_f : ℝ} (hq : 2 < q) (hqp : q ≤ p) (hp : p < 6) (hC : 0 ≤ C_f)
    (hfb : ∀ t : ℝ, |f t| ≤ C_f * (|t| ^ (q - 1) + |t| ^ (p - 1)))
    (h12 : MemLp (u.val : E₂ → ℝ) (ENNReal.ofReal 12) volume) :
    MemLp (fun z : E₂ ↦ (1 + lambda_) * u.val z + f (u.val z)) (ENNReal.ofReal 2) volume := by
  have hg2 := memLp_kpResolventLowPart lambda_ u hf hq hqp hC hfb
  have hgh2 := memLp_kpResolventHighPart_of_le u hf hqp hC hfb (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 12) (by linarith) h12
  exact (hg2.add hgh2).ae_eq (.of_forall fun z ↦ kpResolventLowPart_add_highPart lambda_ f u z)

private lemma memLp_val_twelve_of_weak {u : PlanarKPEnergy} {lambda_ : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) {q p C_f : ℝ} (hq : 2 < q) (hqp : q ≤ p) (hp : p < 6) (hC : 0 ≤ C_f)
    (hfb : ∀ t : ℝ, |f t| ≤ C_f * (|t| ^ (q - 1) + |t| ^ (p - 1)))
    (hweak : ∀ v : PlanarKPEnergy,
      ⟪u.dx, v.dx⟫_ℝ + ⟪u.antiderivDy, v.antiderivDy⟫_ℝ - lambda_ * ⟪u.val, v.val⟫_ℝ -
        ∫ z : E₂, f (u.val z) * v.val z = 0) :
    MemLp (u.val : E₂ → ℝ) (ENNReal.ofReal 12) volume := by
  obtain ⟨C₂₂, -, hm₂₂⟩ := exists_isEuclideanLpMultiplier_kpEmbedSym0_of_le (r := 2) (s := 2)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C₆₅₂, -, hm₆₅₂⟩ := exists_isEuclideanLpMultiplier_kpEmbedSym0_of_le (r := 6 / 5) (s := 2)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C₂₁₂, -, hm₂₁₂⟩ := exists_isEuclideanLpMultiplier_kpEmbedSym0_of_le (r := 2) (s := 12)
    (by norm_num) (by norm_num) (by norm_num)
  have hu_rep := val_ae_eq_kpEmbedSym0_add_of_weak hf hq hqp hp hC hfb hweak hm₂₂ hm₆₅₂
  let g₂ := kpResolventLowPart lambda_ f u
  let g_high := kpResolventHighPart f u
  have hg₂ : MemLp g₂ (ENNReal.ofReal 2) volume :=
    memLp_kpResolventLowPart lambda_ u hf hq hqp hC hfb
  have hg_high65 : MemLp g_high (ENNReal.ofReal (6 / 5)) volume :=
    memLp_kpResolventHighPart_six_fifths u hf hqp hp hC hfb
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (6 / 5)) := ⟨by norm_num⟩
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal 12) := ⟨by norm_num⟩
  have hT₂_mem :
      MemLp (PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM hm₂₁₂ (hg₂.toLp g₂) : E₂ → ℝ)
        (ENNReal.ofReal 12) volume := Lp.memLp _
  have hT₂_ae :
      (PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM hm₂₂ (hg₂.toLp g₂) : E₂ → ℝ)
        =ᵐ[volume]
        (PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM hm₂₁₂ (hg₂.toLp g₂) : E₂ → ℝ) :=
    realEuclideanLpMultiplierCLM_ae_eq_of_memLp
      anisotropicEmbedSym0_neg hm₂₂ hm₂₁₂ hg₂ hg₂
  have hstep : ∀ {s : ℝ}, 6 ≤ s → s ≤ 12 → MemLp (u.val : E₂ → ℝ) (ENNReal.ofReal s) volume →
      MemLp (u.val : E₂ → ℝ)
        (ENNReal.ofReal (1 / max (1 / 12) ((p - 1) / s - 2 / 3))) volume := by
    intro s hs6 hs12 hus
    set r : ℝ := s / (p - 1)
    set t : ℝ := 1 / max (1 / 12) ((p - 1) / s - 2 / 3)
    have hp1 : 1 < p - 1 := by linarith
    have hs0 : 0 < s := by linarith
    have hr1 : 1 < r := by dsimp [r]; rw [one_lt_div (by positivity)]; linarith
    have hrt : r ≤ t := by
      dsimp [t, r]; rw [le_div_iff₀ (lt_max_of_lt_left (by norm_num))]
      have hmax : max (1 / 12) ((p - 1) / s - 2 / 3) ≤ (p - 1) / s :=
        max_le (by rw [le_div_iff₀ hs0]; linarith) (by linarith)
      calc s / (p - 1) * max (1 / 12) ((p - 1) / s - 2 / 3) ≤
            s / (p - 1) * ((p - 1) / s) := mul_le_mul_of_nonneg_left hmax (by positivity)
        _ = 1 := by field_simp
    have hgap : 1 / r - 1 / t ≤ 2 / 3 := by
      dsimp [t, r]; rw [one_div_div, one_div_one_div]
      linarith [le_max_right (1 / 12 : ℝ) ((p - 1) / s - 2 / 3)]
    have ht1 : 1 ≤ t := by
      dsimp [t]; rw [one_le_div (lt_max_of_lt_left (by norm_num))]
      exact max_le (by norm_num) (by rw [sub_le_iff_le_add, div_le_iff₀ hs0]; linarith)
    have : Fact (1 ≤ ENNReal.ofReal r) := ⟨by simpa using ENNReal.ofReal_le_ofReal hr1.le⟩
    have : Fact (1 ≤ ENNReal.ofReal t) := ⟨by simpa using ENNReal.ofReal_le_ofReal ht1⟩
    obtain ⟨Crt, -, hmrt⟩ := exists_isEuclideanLpMultiplier_kpEmbedSym0_of_le hr1 hrt hgap
    have hgr : MemLp g_high (ENNReal.ofReal r) volume :=
      memLp_kpResolventHighPart_of_le u hf hqp hC hfb (by positivity) hs0
        (by dsimp [r]; rw [mul_div_cancel₀ _ (by linarith)]) hus
    have hcons := realEuclideanLpMultiplierCLM_ae_eq_of_memLp
      anisotropicEmbedSym0_neg hm₆₅₂ hmrt hg_high65 hgr
    have hTgh_mem : MemLp
        (PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM hmrt (hgr.toLp g_high) : E₂ → ℝ)
        (ENNReal.ofReal t) volume := Lp.memLp _
    have ht_le12 : t ≤ 12 := by
      dsimp [t]; rw [div_le_iff₀ (lt_max_of_lt_left (by norm_num))]
      nlinarith [le_max_left (1 / 12 : ℝ) ((p - 1) / s - 2 / 3)]
    have ht2 : 2 ≤ t := by
      dsimp [t]; rw [le_div_iff₀ (lt_max_of_lt_left (by norm_num)), mul_comm]
      have hmax2 : max (1 / 12) ((p - 1) / s - 2 / 3) ≤ 1 / 2 :=
        max_le (by norm_num) (by rw [sub_le_iff_le_add, div_le_iff₀ hs0]; nlinarith)
      linarith
    have hT2_t :
        MemLp (PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM hm₂₁₂ (hg₂.toLp g₂) : E₂ → ℝ)
          (ENNReal.ofReal t) volume := by
      have hu2 : MemLp
          (PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM hm₂₂ (hg₂.toLp g₂) : E₂ → ℝ)
          (ENNReal.ofReal 2) volume := Lp.memLp _
      exact (hu2.ae_eq hT₂_ae).of_le_of_le hT₂_mem (by norm_num)
        (ENNReal.ofReal_le_ofReal ht2) (ENNReal.ofReal_le_ofReal ht_le12)
    refine (hT2_t.add hTgh_mem).ae_eq ?_
    filter_upwards [hu_rep, hT₂_ae, hcons] with z hz1 hz2 hz3
    rw [hz1, hz2, hz3]; rfl
  let inv_s : ℕ → ℝ := Nat.rec (1 / 6) fun _ x ↦ max (1 / 12) ((p - 1) * x - 2 / 3)
  have hinv_le (k : ℕ) : inv_s k ≤ 1 / 6 := by
    induction k with
    | zero => simp [inv_s]
    | succ k ih => dsimp [inv_s]; exact max_le (by norm_num) (by nlinarith)
  have hinv_ge (k : ℕ) : 1 / 12 ≤ inv_s k := by
    induction k with
    | zero => norm_num [inv_s]
    | succ k _ => exact le_max_left _ _
  have hu_iter (k : ℕ) : MemLp (u.val : E₂ → ℝ) (ENNReal.ofReal (1 / inv_s k)) volume := by
    induction k with
    | zero => simpa [inv_s] using memLp_val_of_two_le_le_six (by norm_num) le_rfl u
    | succ k ih =>
      have hs6 : 6 ≤ 1 / inv_s k := by
        rw [le_div_iff₀ (lt_of_lt_of_le (by norm_num) (hinv_ge k))]; linarith [hinv_le k]
      have hs12 : 1 / inv_s k ≤ 12 := by
        rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) (hinv_ge k))]; linarith [hinv_ge k]
      have hid : 1 / max (1 / 12) ((p - 1) / (1 / inv_s k) - 2 / 3) = 1 / inv_s (k + 1) := by
        congr 1; simp [inv_s]
      simpa only [hid] using hstep hs6 hs12 ih
  set δ : ℝ := (6 - p) / 6
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hdrop (k : ℕ) : inv_s (k + 1) ≤ max (1 / 12) (inv_s k - δ) := by
    dsimp [inv_s]; refine max_le_max le_rfl ?_
    have hk : inv_s k ≤ 1 / 6 := hinv_le k
    nlinarith [show (p - 1) * inv_s k - 2 / 3 - (inv_s k - δ) = (p - 2) * (inv_s k - 1 / 6) by
      dsimp [δ]; ring]
  have hdrop_k (k : ℕ) : inv_s k ≤ max (1 / 12) (1 / 6 - k * δ) := by
    induction k with
    | zero => norm_num [inv_s]
    | succ k ih =>
      refine (hdrop k).trans ?_; rw [Nat.cast_add, Nat.cast_one]
      rcases le_max_iff.1 ih with h | h
      · exact max_le (le_max_left _ _) (le_max_of_le_left (by linarith))
      · exact max_le_max le_rfl (by linarith)
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / (12 * δ))
  have hinvK : inv_s K = 1 / 12 := by
    refine le_antisymm ?_ (hinv_ge K)
    refine (hdrop_k K).trans (max_le le_rfl ?_)
    have hK' : 1 < (K : ℝ) * (12 * δ) := (div_lt_iff₀ (by positivity)).1 hK
    linarith
  simpa [hinvK] using hu_iter K

/-- **Full $L^2$ regularity of the right-hand side**: every weak solution `u : PlanarKPEnergy`
satisfies $g = (1 + \lambda) u + f(u) \in L^2(\mathbb{R}^2)$. -/
theorem memLp_g_two_of_weak {u : PlanarKPEnergy} {lambda_ : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    {q p C_f : ℝ} (hq : 2 < q) (hqp : q ≤ p) (hp : p < 6) (hC : 0 ≤ C_f)
    (hfb : ∀ t : ℝ, |f t| ≤ C_f * (|t| ^ (q - 1) + |t| ^ (p - 1)))
    (hweak : ∀ v : PlanarKPEnergy,
      ⟪u.dx, v.dx⟫_ℝ + ⟪u.antiderivDy, v.antiderivDy⟫_ℝ - lambda_ * ⟪u.val, v.val⟫_ℝ -
        ∫ z : E₂, f (u.val z) * v.val z = 0) :
    MemLp (fun z : E₂ ↦ (1 + lambda_) * u.val z + f (u.val z)) (ENNReal.ofReal 2) volume :=
  memLp_val_bootstrap hf hq hqp hp hC hfb (memLp_val_twelve_of_weak hf hq hqp hp hC hfb hweak)

private lemma star_fourier_ofReal_schwartz (φ : 𝓢(E₂, ℝ)) (ξ : E₂) :
    star (𝓕 (φ.postcompCLM Complex.ofRealCLM) ξ) =
      𝓕 (φ.postcompCLM Complex.ofRealCLM) (-ξ) := by
  change star ((𝓕 (φ.postcompCLM Complex.ofRealCLM) : 𝓢(E₂, ℂ)) ξ) =
    (𝓕 (φ.postcompCLM Complex.ofRealCLM) : 𝓢(E₂, ℂ)) (-ξ)
  rw [SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
  simp only [Complex.star_def]; rw [← integral_conj]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp [Circle.smul_def, Real.fourierChar_apply, inner_neg_right, ← Complex.exp_conj,
    Complex.conj_ofReal, Complex.conj_ofNat, SchwartzMap.postcompCLM_apply]

private lemma fourierMultiplierCLM_real_eq {m : E₂ → ℂ} (hm : MemLp m ∞ volume)
    (hm_sym : ∀ ξ : E₂, m (-ξ) = star (m ξ)) (g_lp : Lp ℝ 2 (volume : Measure E₂)) :
    let H := Lp.fourierMultiplierCLM ℂ (hm.toLp m) (Complex.ofRealCLM.compLp g_lp)
    Complex.ofRealCLM.compLp (Complex.reCLM.compLp H) = H := by
  let LHS : Lp ℝ 2 (volume : Measure E₂) →L[ℝ] Lp ℂ 2 (volume : Measure E₂) :=
    (Complex.ofRealCLM.compLpL 2 volume ∘L Complex.reCLM.compLpL 2 volume) ∘L
      ((Lp.fourierMultiplierCLM ℂ (hm.toLp m)).restrictScalars ℝ ∘L
        Complex.ofRealCLM.compLpL 2 volume)
  let RHS : Lp ℝ 2 (volume : Measure E₂) →L[ℝ] Lp ℂ 2 (volume : Measure E₂) :=
    (Lp.fourierMultiplierCLM ℂ (hm.toLp m)).restrictScalars ℝ ∘L Complex.ofRealCLM.compLpL 2 volume
  change LHS g_lp = RHS g_lp
  refine DenseRange.induction_on (SchwartzMap.denseRange_toLpCLM (E := E₂) (F := ℝ) (p := 2)
      (μ := volume) ENNReal.ofNat_ne_top) g_lp (isClosed_eq LHS.continuous RHS.continuous)
    fun φ ↦ ?_
  let Φ := φ.postcompCLM Complex.ofRealCLM
  have hofR_φ : Complex.ofRealCLM.compLp (φ.toLp 2 volume) = Φ.toLp 2 volume := Lp.ext <| by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (φ.toLp 2 volume),
      φ.coeFn_toLp (p := 2) (by norm_num) volume,
      Φ.coeFn_toLp (p := 2) (by norm_num) volume] with z h1 h2 h3
    simp [Φ, h1, h2, h3, SchwartzMap.postcompCLM_apply]
  let H := Lp.fourierMultiplierCLM ℂ (hm.toLp m) (Φ.toLp 2 volume)
  have him0 : Complex.imCLM.compLp H = 0 := by
    have hae : (Complex.imCLM.compLp H : E₂ → ℝ) =ᵐ[volume] 0 := by
      refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
        ((Lp.memLp (Complex.imCLM.compLp H)).locallyIntegrable one_le_two) fun ψ hψ hψc ↦ ?_
      let ψs : 𝓢(E₂, ℝ) := hψc.toSchwartzMap hψ
      let Ψ : 𝓢(E₂, ℂ) := ψs.postcompCLM Complex.ofRealCLM
      have hpair : ∫ z : E₂, ψ z * (Complex.imCLM.compLp H : E₂ → ℝ) z =
          (⟪Ψ.toLp 2 volume, H⟫_ℂ).im := by
        have hψ_coe : (ψs : E₂ → ℝ) = ψ := funext (hψc.toSchwartzMap_toFun hψ)
        have hre_int : ⟪Ψ.toLp 2 volume, H⟫_ℂ = ∫ z : E₂, ψ z * (H : E₂ → ℂ) z := by
          rw [L2.inner_def]; refine integral_congr_ae ?_
          filter_upwards [Ψ.coeFn_toLp (p := 2) (by norm_num) volume] with z h1
          rw [h1]; simp [Ψ, ψs, RCLike.inner_apply, SchwartzMap.postcompCLM_apply, mul_comm]
        have him_int : (∫ z : E₂, ψ z * (H : E₂ → ℂ) z).im =
            ∫ z : E₂, ψ z * (Complex.imCLM.compLp H : E₂ → ℝ) z := by
          have hint : Integrable (fun z : E₂ ↦ ψ z * (H : E₂ → ℂ) z) volume :=
            (Complex.ofRealCLM.comp_memLp' (ψs.memLp 2 (by norm_num) volume)).integrable_mul
              (Lp.memLp H) |>.congr (.of_forall fun z ↦ by simp [ψs, hψ_coe])
          have him_ae : (fun z : E₂ ↦ (ψ z * (H : E₂ → ℂ) z).im) =ᵐ[volume]
              fun z : E₂ ↦ ψ z * (Complex.imCLM.compLp H : E₂ → ℝ) z := by
            filter_upwards [Complex.imCLM.coeFn_compLp H] with z hz
            simp [hz, Complex.imCLM_apply]
          rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint]
          simpa [Complex.imCLM_apply] using integral_congr_ae him_ae
        rw [← him_int, ← hre_int]
      have hinner_eq : ⟪Ψ.toLp 2 volume, H⟫_ℂ =
          ∫ ξ : E₂, m ξ * star (𝓕 Ψ ξ) * 𝓕 Φ ξ := by
        rw [Lp.inner_fourierMultiplierCLM_apply]; refine integral_congr_ae ?_
        filter_upwards [hm.coeFn_toLp, (𝓕 Ψ).coeFn_toLp (p := 2) (by norm_num) volume,
          (𝓕 Φ).coeFn_toLp (p := 2) (by norm_num) volume] with ξ h1 h2 h3
        rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq, h1, h2, h3,
          RCLike.inner_apply, starRingEnd_apply]
        ring
      have hconj : star (⟪Ψ.toLp 2 volume, H⟫_ℂ) = ⟪Ψ.toLp 2 volume, H⟫_ℂ := by
        rw [hinner_eq, Complex.star_def, ← integral_conj]
        have hneg (ξ : E₂) : star (m ξ * star (𝓕 Ψ ξ) * 𝓕 Φ ξ) =
            m (-ξ) * star (𝓕 Ψ (-ξ)) * 𝓕 Φ (-ξ) := by
          have h1 := star_fourier_ofReal_schwartz ψs ξ
          have h2 := star_fourier_ofReal_schwartz φ ξ
          change star (m ξ * star ((𝓕 Ψ : 𝓢(E₂, ℂ)) ξ) * (𝓕 Φ : 𝓢(E₂, ℂ)) ξ) =
            m (-ξ) * star ((𝓕 Ψ : 𝓢(E₂, ℂ)) (-ξ)) * (𝓕 Φ : 𝓢(E₂, ℂ)) (-ξ)
          rw [star_mul, star_mul, star_star, ← hm_sym ξ, ← h1, star_star, h2]
          ring
        simp_rw [starRingEnd_apply, hneg]
        exact integral_neg_eq_self (fun ξ : E₂ ↦ m ξ * star (𝓕 Ψ ξ) * 𝓕 Φ ξ) volume
      have him_zero : (⟪Ψ.toLp 2 volume, H⟫_ℂ).im = 0 := by
        have hci := congrArg Complex.im hconj
        simp only [Complex.star_def, Complex.conj_im] at hci; linarith
      have hzero : ∫ z : E₂, ψ z * (Complex.imCLM.compLp H : E₂ → ℝ) z = 0 :=
        hpair.trans him_zero
      simpa [smul_eq_mul, mul_comm] using hzero
    exact Lp.ext (hae.trans (Lp.coeFn_zero ℝ 2 volume).symm)
  have hRHS_eq : RHS (φ.toLp 2 volume) = H := by
    change Lp.fourierMultiplierCLM ℂ (hm.toLp m) (Complex.ofRealCLM.compLp (φ.toLp 2 volume)) = H
    rw [hofR_φ]
  change Complex.ofRealCLM.compLp (Complex.reCLM.compLp (RHS (φ.toLp 2 volume))) =
    RHS (φ.toLp 2 volume)
  rw [hRHS_eq]; apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp H),
    Complex.reCLM.coeFn_compLp H, Complex.imCLM.coeFn_compLp H,
    show (Complex.imCLM.compLp H : E₂ → ℝ) =ᵐ[volume] 0 from him0 ▸ Lp.coeFn_zero ℝ 2 volume]
    with z h1 h2 h3 h4
  rw [h1, Complex.ofRealCLM_apply, h2, Complex.reCLM_apply]
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    have him : (H z).im = 0 := by simpa [Complex.imCLM_apply] using h3.symm.trans h4
    exact him.symm

private lemma integral_re_fourierMultiplier_schwartz {m : E₂ → ℂ} (hm : MemLp m ∞ volume)
    (hm_sym : ∀ ξ : E₂, m (-ξ) = star (m ξ)) (g_lp : Lp ℝ 2 (volume : Measure E₂))
    (φ : 𝓢(E₂, ℝ)) :
    ((∫ z : E₂, (Complex.reCLM.compLp (Lp.fourierMultiplierCLM ℂ (hm.toLp m)
        (Complex.ofRealCLM.compLp g_lp))) z * φ z : ℝ) : ℂ) =
      ∫ ξ : E₂, m ξ * star (𝓕 (φ.postcompCLM Complex.ofRealCLM) ξ) *
        ((𝓕 (Complex.ofRealCLM.compLp g_lp) : Lp ℂ 2 volume) : E₂ → ℂ) ξ := by
  let G := Complex.ofRealCLM.compLp g_lp
  let H := Lp.fourierMultiplierCLM ℂ (hm.toLp m) G
  let Φ := φ.postcompCLM Complex.ofRealCLM
  have hreal : Complex.ofRealCLM.compLp (Complex.reCLM.compLp H) = H :=
    fourierMultiplierCLM_real_eq hm hm_sym g_lp
  have hLHS : ((∫ z : E₂, (Complex.reCLM.compLp H) z * φ z : ℝ) : ℂ) =
      ⟪Φ.toLp 2 volume, H⟫_ℂ := by
    rw [← integral_complex_ofReal, L2.inner_def]; refine integral_congr_ae ?_
    have hH_ae : (H : E₂ → ℂ) =ᵐ[volume] fun z ↦ ((Complex.reCLM.compLp H) z : ℂ) := by
      have h1 : (Complex.ofRealCLM.compLp (Complex.reCLM.compLp H) : E₂ → ℂ) =ᵐ[volume] H := by
        rw [hreal]
      filter_upwards [Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp H), h1] with z ha hb
      rw [← hb, ha, Complex.ofRealCLM_apply]
    filter_upwards [Φ.coeFn_toLp (p := 2) (by norm_num) volume, hH_ae] with z h1 h2
    rw [h1, h2]; simp [Φ, RCLike.inner_apply, SchwartzMap.postcompCLM_apply, mul_comm]
  rw [hLHS, Lp.inner_fourierMultiplierCLM_apply]; refine integral_congr_ae ?_
  filter_upwards [hm.coeFn_toLp, (𝓕 Φ).coeFn_toLp (p := 2) (by norm_num) volume] with ξ h1 h2
  rw [SchwartzMap.toLp_fourier_eq, h1, h2, RCLike.inner_apply, starRingEnd_apply]; ring

private lemma fourier_lineDerivOp_postcomp_ofReal (φ : 𝓢(E₂, ℝ)) (v : E₂) (ξ : E₂) :
    star (𝓕 (((∂_{v} φ : 𝓢(E₂, ℝ))).postcompCLM Complex.ofRealCLM) ξ) =
      (-(2 * Real.pi * Complex.I * (inner ℝ ξ v : ℂ))) *
        star (𝓕 (φ.postcompCLM Complex.ofRealCLM) ξ) := by
  have hcomm : ((∂_{v} φ : 𝓢(E₂, ℝ))).postcompCLM Complex.ofRealCLM =
      ∂_{v} (φ.postcompCLM Complex.ofRealCLM) := by
    ext z; simp [SchwartzMap.lineDerivOp_postcompCLM]
  rw [hcomm, SchwartzMap.fourier_lineDerivOp_apply, smul_eq_mul, star_mul]
  simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_ofNat, Complex.conj_I]
  ring

private lemma w_eq_antiderivDy_of_weak_eq {u : PlanarKPEnergy}
    (w₀ : Lp ℝ 2 (volume : Measure E₂))
    (hw₀ : ∀ φ : 𝓢(E₂, ℝ),
      ∫ z : E₂, w₀ z * ∂_{e₀} φ z = ∫ z : E₂, u.val z * ∂_{e₁} φ z) :
    w₀ = u.antiderivDy := by
  suffices h : w₀ - u.antiderivDy = 0 from sub_eq_zero.1 h
  set d := w₀ - u.antiderivDy
  set U : Lp ℂ 2 (volume : Measure E₂) := Complex.ofRealCLM.compLp d
  have hd_zero : ∀ T : 𝓢(E₂, ℝ), ∫ z : E₂, d z * ∂_{e₀} T z = 0 := fun T ↦ by
    have hae : (fun z : E₂ ↦ d z * ∂_{e₀} T z) =ᵐ[volume]
        fun z ↦ w₀ z * ∂_{e₀} T z - u.antiderivDy z * ∂_{e₀} T z :=
      (Lp.coeFn_sub w₀ u.antiderivDy).mono fun z hz ↦ by
        dsimp only [d]; rw [hz, Pi.sub_apply, sub_mul]
    have h1 : Integrable (fun z : E₂ ↦ w₀ z * ∂_{e₀} T z) volume :=
      (Lp.memLp w₀).integrable_mul ((∂_{e₀} T).memLp 2 (by norm_num) volume)
    have h2 : Integrable (fun z : E₂ ↦ u.antiderivDy z * ∂_{e₀} T z) volume :=
      (Lp.memLp u.antiderivDy).integrable_mul ((∂_{e₀} T).memLp 2 (by norm_num) volume)
    rw [integral_congr_ae hae, integral_sub h1 h2, hw₀ T,
      integral_antiderivDy_mul_lineDeriv_schwartz, sub_self]
  have hdist0 : ∂_{e₀} (U : 𝓢'(E₂, ℂ)) = 0 := by
    ext φ; rw [TemperedDistribution.lineDerivOp_apply_apply, map_neg,
      Lp.toTemperedDistribution_ofRealCLM_compLp_apply, zero_apply, neg_eq_zero]
    have hsplit : (fun z ↦ (∂_{e₀} φ z) * (d z : ℂ)) = fun z ↦
        (((d z * ∂_{e₀} (φ.postcompCLM Complex.reCLM) z : ℝ) : ℂ) +
          Complex.I * ((d z * ∂_{e₀} (φ.postcompCLM Complex.imCLM) z : ℝ) : ℂ)) :=
      funext fun z ↦ by
        simp only [SchwartzMap.lineDerivOp_postcompCLM, SchwartzMap.postcompCLM_apply,
          Complex.reCLM_apply, Complex.imCLM_apply]
        apply Complex.ext <;> simp [mul_comm]
    have hint : ∀ C : ℂ →L[ℝ] ℝ, Integrable (fun z ↦
        ((d z * ∂_{e₀} (φ.postcompCLM C) z : ℝ) : ℂ)) volume := fun C ↦
      ((Lp.memLp d).integrable_mul
        ((∂_{e₀} (φ.postcompCLM C)).memLp 2 (by norm_num) volume)).ofReal
    rw [hsplit, integral_add (hint _) ((hint _).const_mul Complex.I), integral_complex_ofReal,
      integral_const_mul, integral_complex_ofReal, hd_zero, hd_zero]
    simp
  have hfour := congrArg 𝓕 hdist0
  rw [FourierTransform.fourier_zero, TemperedDistribution.fourier_lineDerivOp_eq] at hfour
  have hsmul : TemperedDistribution.smulLeftCLM ℂ (fun ξ : E₂ ↦ (inner ℝ ξ e₀ : ℂ))
      (𝓕 (U : 𝓢'(E₂, ℂ))) = 0 :=
    (smul_eq_zero.mp (by
      simp only [← hfour] : (2 * Real.pi * Complex.I) • TemperedDistribution.smulLeftCLM ℂ
        (fun ξ : E₂ ↦ (inner ℝ ξ e₀ : ℂ)) (𝓕 (U : 𝓢'(E₂, ℂ))) = 0)).resolve_left
      (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
  set F : Lp ℂ 2 (volume : Measure E₂) := 𝓕 U
  have hw_tg : (fun ξ : E₂ ↦ (inner ℝ ξ e₀ : ℂ)).HasTemperateGrowth := by fun_prop
  have hae0 : (0 : Lp ℂ 2 (volume : Measure E₂)) =ᵐ[volume]
      fun ξ : E₂ ↦ (inner ℝ ξ e₀ : ℂ) * F ξ := by
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq 0 (by simpa only [mul_comm] using
      ((Lp.memLp F).locallyIntegrable one_le_two).continuous_mul hw_tg.1.continuous) fun φ ↦ ?_
    have h0 := congrArg (fun T : 𝓢'(E₂, ℂ) ↦ T φ) hsmul
    rw [Lp.fourier_toTemperedDistribution_eq U,
      Lp.smulLeftCLM_toTemperedDistribution_apply hw_tg F φ] at h0
    simpa [smul_eq_mul] using h0.symm
  have hF0 : F = 0 := by
    rw [Lp.ext_iff]; filter_upwards [hae0, Lp.coeFn_zero ℂ 2 (volume : Measure E₂),
      ae_iff.mpr (by simpa using volume_coord0_eq_zero :
        volume {ξ : E₂ | ¬ξ 0 ≠ 0} = 0)] with ξ hξ h0 hne
    rw [h0, Pi.zero_apply] at hξ
    rw [h0, Pi.zero_apply, (mul_eq_zero.mp hξ.symm).resolve_left
      (by simpa [PiLp.inner_apply] using Complex.ofReal_ne_zero.mpr hne)]
  have hnorm : ‖U‖ = ‖d‖ := by
    rw [Lp.norm_def, Lp.norm_def]; congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp d] with z hz; simp [U, hz]
  exact norm_eq_zero.mp (hnorm ▸ by rw [← Lp.norm_fourier_eq U]; change ‖F‖ = 0; simp [hF0])

/-- **$W^{(2,1)}_2(\mathbb{R}^2) \cap C_0(\mathbb{R}^2) \cap L^\infty(\mathbb{R}^2)$ regularity and
strong KP-II PDE identity for weak solutions**: for any weak solution `u : PlanarKPEnergy` under
subcritical growth bounds $2 < q \le p < 6$, `u.val` belongs to `MemAnisoW21 2 u.val uxx uy`,
admits a continuous vanishing-at-infinity bounded representative `u_cont : C₀(E₂, ℝ)`, `uy` is the
weak $\partial_x$-derivative of `u.antiderivDy`, `wzz` satisfies $\partial_x w_{zz} = \partial_y
(D_x^{-1} u_y)$, and `-uxx + wzz - λ • u.val = f ∘ u.val` almost everywhere. -/
theorem exists_anisoW21_and_pde_of_weak {u : PlanarKPEnergy} {lambda_ : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) {q p C_f : ℝ} (hq : 2 < q) (hqp : q ≤ p) (hp : p < 6) (hC : 0 ≤ C_f)
    (hfb : ∀ t : ℝ, |f t| ≤ C_f * (|t| ^ (q - 1) + |t| ^ (p - 1)))
    (hweak : ∀ v : PlanarKPEnergy,
      ⟪u.dx, v.dx⟫_ℝ + ⟪u.antiderivDy, v.antiderivDy⟫_ℝ - lambda_ * ⟪u.val, v.val⟫_ℝ -
        ∫ z : E₂, f (u.val z) * v.val z = 0) :
    ∃ (uxx uy wzz : Lp ℝ 2 volume) (u_cont : C₀(E₂, ℝ)),
      MemAnisoW21 2 u.val uxx uy ∧
      (u.val : E₂ → ℝ) =ᵐ[volume] u_cont ∧
      (∀ z : E₂, |u_cont z| ≤ ‖u_cont‖) ∧
      (∀ φ : 𝓢(E₂, ℝ), ∫ z : E₂, u.antiderivDy z * ∂_{e₀} φ z = -∫ z : E₂, uy z * φ z) ∧
      (∀ φ : 𝓢(E₂, ℝ), ∫ z : E₂, wzz z * ∂_{e₀} φ z = ∫ z : E₂, u.antiderivDy z * ∂_{e₁} φ z) ∧
      (fun z : E₂ ↦ -uxx z + wzz z - lambda_ * u.val z) =ᵐ[volume]
        fun z : E₂ ↦ f (u.val z) := by
  let g_fun : E₂ → ℝ := fun z ↦ (1 + lambda_) * u.val z + f (u.val z)
  have hg_ofR : MemLp g_fun (ENNReal.ofReal 2) volume :=
    memLp_g_two_of_weak hf hq hqp hp hC hfb hweak
  have hg2_real : MemLp g_fun 2 volume := by simpa using hg_ofR
  let g_lp : Lp ℝ 2 volume := hg2_real.toLp g_fun
  let G : Lp ℂ 2 volume := Complex.ofRealCLM.compLp g_lp
  let m₀_lp : Lp ℂ ∞ volume := kpEmbedSym0_memLp_top_loc.toLp anisotropicEmbedSym0
  let mxx_lp : Lp ℂ ∞ volume := kpSymXx_memLp_top.toLp kpSymXx
  let my_lp : Lp ℂ ∞ volume := kpSymY_memLp_top.toLp kpSymY
  let mw_lp : Lp ℂ ∞ volume := kpSymW_memLp_top.toLp kpSymW
  let mzz_lp : Lp ℂ ∞ volume := kpSymAntiderivDyy_memLp_top.toLp kpSymAntiderivDyy
  let u₂ : Lp ℝ 2 volume := Complex.reCLM.compLp (Lp.fourierMultiplierCLM ℂ m₀_lp G)
  let uxx : Lp ℝ 2 volume := Complex.reCLM.compLp (Lp.fourierMultiplierCLM ℂ mxx_lp G)
  let uy : Lp ℝ 2 volume := Complex.reCLM.compLp (Lp.fourierMultiplierCLM ℂ my_lp G)
  let w₀ : Lp ℝ 2 volume := Complex.reCLM.compLp (Lp.fourierMultiplierCLM ℂ mw_lp G)
  let wzz : Lp ℝ 2 volume := Complex.reCLM.compLp (Lp.fourierMultiplierCLM ℂ mzz_lp G)
  have hu_eq_u₂ : u.val = u₂ := by
    obtain ⟨C₂₂, -, hm₂₂⟩ := exists_isEuclideanLpMultiplier_kpEmbedSym0_of_le (r := 2) (s := 2)
      (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨C₆₅₂, -, hm₆₅₂⟩ :=
      exists_isEuclideanLpMultiplier_kpEmbedSym0_of_le (r := 6 / 5) (s := 2)
        (by norm_num) (by norm_num) (by norm_num)
    have h12 := memLp_val_twelve_of_weak hf hq hqp hp hC hfb hweak
    have hu_rep := val_ae_eq_kpEmbedSym0_add_of_weak hf hq hqp hp hC hfb hweak hm₂₂ hm₆₅₂
    let g₂ := kpResolventLowPart lambda_ f u
    let g_high := kpResolventHighPart f u
    have hg₂ : MemLp g₂ (ENNReal.ofReal 2) volume :=
      memLp_kpResolventLowPart lambda_ u hf hq hqp hC hfb
    have hg_high65 : MemLp g_high (ENNReal.ofReal (6 / 5)) volume :=
      memLp_kpResolventHighPart_six_fifths u hf hqp hp hC hfb
    have hg_high2 : MemLp g_high (ENNReal.ofReal 2) volume :=
      memLp_kpResolventHighPart_of_le u hf hqp hC hfb (by norm_num : (0 : ℝ) < 2)
        (by norm_num : (0 : ℝ) < 12) (by linarith) h12
    have hcons := realEuclideanLpMultiplierCLM_ae_eq_of_memLp
      anisotropicEmbedSym0_neg hm₆₅₂ hm₂₂ hg_high65 hg_high2
    have hsum_lp : hg₂.toLp g₂ + hg_high2.toLp g_high = hg_ofR.toLp g_fun := Lp.ext <| by
      filter_upwards [hg₂.coeFn_toLp, hg_high2.coeFn_toLp, hg_ofR.coeFn_toLp,
        Lp.coeFn_add (hg₂.toLp g₂) (hg_high2.toLp g_high)] with z h1 h2 h3 h4
      rw [h4, Pi.add_apply, h1, h2, h3]; exact kpResolventLowPart_add_highPart lambda_ f u z
    have hT_eq := PaperLib.Analysis.Fourier.ofRealCLM_compLpL_realEuclideanLpMultiplierCLM hm₂₂
      anisotropicEmbedSym0_neg (hg_ofR.toLp g_fun)
    have h2_eq :=
      PaperLib.Analysis.Fourier.euclideanLpMultiplierCLM_eq_fourierMultiplierCLM hm₂₂ m₀_lp
        kpEmbedSym0_memLp_top_loc.coeFn_toLp
        (Complex.ofRealCLM.compLpL (ENNReal.ofReal 2) volume (hg_ofR.toLp g_fun)) G (by
          filter_upwards [ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM (hg_ofR.toLp g_fun),
            hg_ofR.coeFn_toLp, Complex.ofRealCLM.coeFn_compLp g_lp,
            hg2_real.coeFn_toLp] with z ha hb hc hd
          rw [ha, Complex.ofRealCLM_apply, hb, hc, Complex.ofRealCLM_apply, hd])
    have hmap : PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM hm₂₂ (hg₂.toLp g₂) +
        PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM hm₂₂ (hg_high2.toLp g_high) =
        PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM hm₂₂ (hg_ofR.toLp g_fun) := by
      rw [← map_add, hsum_lp]
    have hadd_ae :
        (PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM hm₂₂ (hg₂.toLp g₂) : E₂ → ℝ) +
          (PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM hm₂₂
            (hg_high2.toLp g_high) : E₂ → ℝ) =ᵐ[volume]
          (PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM hm₂₂
            (hg_ofR.toLp g_fun) : E₂ → ℝ) := by
      filter_upwards [Lp.coeFn_add
          (PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM hm₂₂ (hg₂.toLp g₂))
          (PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM hm₂₂
            (hg_high2.toLp g_high))] with z hz
      rw [← hz, hmap]
    apply Lp.ext
    filter_upwards [hu_rep, hcons, hadd_ae,
      Complex.reCLM.coeFn_compLp (Lp.fourierMultiplierCLM ℂ m₀_lp G), h2_eq,
      ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM
        (PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM hm₂₂ (hg_ofR.toLp g_fun))]
      with z hz1 hz2 hadd hzre h2z hcomp
    have hT_z : (PaperLib.Analysis.Fourier.euclideanLpMultiplierCLM hm₂₂
        (Complex.ofRealCLM.compLpL (ENNReal.ofReal 2) volume (hg_ofR.toLp g_fun)) : E₂ → ℂ) z =
        ((PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM hm₂₂
          (hg_ofR.toLp g_fun) z : ℝ) : ℂ) := by
      rw [← hT_eq, hcomp, Complex.ofRealCLM_apply]
    have hu_r : u.val z = ((Lp.fourierMultiplierCLM ℂ m₀_lp G : E₂ → ℂ) z).re := by
      have hz_real : u.val z = (PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM hm₂₂
          (hg_ofR.toLp g_fun) : E₂ → ℝ) z := by
        rw [hz1, hz2]; exact hadd
      rw [hz_real]
      exact (congrArg Complex.re (h2z.symm.trans hT_z)).symm
    change u.val z = (Complex.reCLM.compLp (Lp.fourierMultiplierCLM ℂ m₀_lp G) : E₂ → ℝ) z
    rw [hzre, Complex.reCLM_apply]; exact hu_r
  have h_uxx_schwartz (φ : 𝓢(E₂, ℝ)) :
      ∫ z : E₂, u₂ z * ∂_{e₀} (∂_{e₀} φ) z = ∫ z : E₂, uxx z * φ z := by
    apply Complex.ofReal_injective
    rw [integral_re_fourierMultiplier_schwartz kpEmbedSym0_memLp_top_loc
        anisotropicEmbedSym0_neg g_lp (∂_{e₀} (∂_{e₀} φ)),
      integral_re_fourierMultiplier_schwartz kpSymXx_memLp_top kpSymXx_neg g_lp φ]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [fourier_lineDerivOp_postcomp_ofReal (∂_{e₀} φ) e₀ ξ,
      fourier_lineDerivOp_postcomp_ofReal φ e₀ ξ]
    have hpi : (inner ℝ ξ e₀ : ℂ) = (ξ 0 : ℂ) := by
      simp [PiLp.inner_apply, EuclideanSpace.single]
    rw [hpi, kpSymXx_def]; push_cast; ring_nf; simp [Complex.I_sq]
  have h_uy_schwartz (φ : 𝓢(E₂, ℝ)) :
      ∫ z : E₂, u₂ z * ∂_{e₁} φ z = -∫ z : E₂, uy z * φ z := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_neg,
      integral_re_fourierMultiplier_schwartz kpEmbedSym0_memLp_top_loc
        anisotropicEmbedSym0_neg g_lp (∂_{e₁} φ),
      integral_re_fourierMultiplier_schwartz kpSymY_memLp_top kpSymY_neg g_lp φ, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (by simpa using volume_coord0_eq_zero :
      volume {ξ : E₂ | ¬ξ 0 ≠ 0} = 0)] with ξ h0
    rw [fourier_lineDerivOp_postcomp_ofReal φ e₁ ξ]
    have hpi : (inner ℝ ξ e₁ : ℂ) = (ξ 1 : ℂ) := by
      simp [PiLp.inner_apply, EuclideanSpace.single]
    rw [hpi, kpSymY_def, ite_eq_right h0]; ring
  have h_w0_schwartz (φ : 𝓢(E₂, ℝ)) :
      ∫ z : E₂, w₀ z * ∂_{e₀} φ z = ∫ z : E₂, u₂ z * ∂_{e₁} φ z := by
    apply Complex.ofReal_injective
    rw [integral_re_fourierMultiplier_schwartz kpSymW_memLp_top kpSymW_neg g_lp (∂_{e₀} φ),
      integral_re_fourierMultiplier_schwartz kpEmbedSym0_memLp_top_loc
        anisotropicEmbedSym0_neg g_lp (∂_{e₁} φ)]
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (by simpa using volume_coord0_eq_zero :
      volume {ξ : E₂ | ¬ξ 0 ≠ 0} = 0)] with ξ h0
    rw [fourier_lineDerivOp_postcomp_ofReal φ e₀ ξ, fourier_lineDerivOp_postcomp_ofReal φ e₁ ξ]
    have hp0 : (inner ℝ ξ e₀ : ℂ) = (ξ 0 : ℂ) := by
      simp [PiLp.inner_apply, EuclideanSpace.single]
    have hp1 : (inner ℝ ξ e₁ : ℂ) = (ξ 1 : ℂ) := by
      simp [PiLp.inner_apply, EuclideanSpace.single]
    rw [hp0, hp1, kpSymW_def, ite_eq_right h0]; push_cast; field_simp [h0]
  have hw₀_eq : w₀ = u.antiderivDy :=
    w_eq_antiderivDy_of_weak_eq w₀ fun φ ↦ by simpa [hu_eq_u₂] using h_w0_schwartz φ
  have h_wzz_schwartz (φ : 𝓢(E₂, ℝ)) :
      ∫ z : E₂, wzz z * ∂_{e₀} φ z = ∫ z : E₂, u.antiderivDy z * ∂_{e₁} φ z := by
    rw [← hw₀_eq]; apply Complex.ofReal_injective
    rw [integral_re_fourierMultiplier_schwartz kpSymAntiderivDyy_memLp_top
        kpSymAntiderivDyy_neg g_lp (∂_{e₀} φ),
      integral_re_fourierMultiplier_schwartz kpSymW_memLp_top kpSymW_neg g_lp (∂_{e₁} φ)]
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (by simpa using volume_coord0_eq_zero :
      volume {ξ : E₂ | ¬ξ 0 ≠ 0} = 0)] with ξ h0
    rw [fourier_lineDerivOp_postcomp_ofReal φ e₀ ξ, fourier_lineDerivOp_postcomp_ofReal φ e₁ ξ]
    have hp0 : (inner ℝ ξ e₀ : ℂ) = (ξ 0 : ℂ) := by
      simp [PiLp.inner_apply, EuclideanSpace.single]
    have hp1 : (inner ℝ ξ e₁ : ℂ) = (ξ 1 : ℂ) := by
      simp [PiLp.inner_apply, EuclideanSpace.single]
    rw [hp0, hp1, kpSymAntiderivDyy_def, kpSymW_def, ite_eq_right h0, ite_eq_right h0]
    push_cast; field_simp [h0]
  have hMem : MemAnisoW21 2 u.val uxx uy := by
    rw [memAnisoW21_iff]
    refine ⟨by simpa using Lp.memLp u.val, by simpa using Lp.memLp uxx,
      by simpa using Lp.memLp uy, fun φ hφ hφc ↦ ?_⟩
    let φs : 𝓢(E₂, ℝ) := hφc.toSchwartzMap hφ
    have hφ_coe : (φs : E₂ → ℝ) = φ := funext (hφc.toSchwartzMap_toFun hφ)
    have hd1 (z : E₂) : fderiv ℝ φ z e₁ = ((∂_{e₁} φs : 𝓢(E₂, ℝ)) : E₂ → ℝ) z := by
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hφ_coe]
    have hd0 : (fun w : E₂ ↦ fderiv ℝ φ w e₀) = ((∂_{e₀} φs : 𝓢(E₂, ℝ)) : E₂ → ℝ) :=
      funext fun w ↦ by rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hφ_coe]
    have hd00 (z : E₂) :
        fderiv ℝ (fun w ↦ fderiv ℝ φ w e₀) z e₀ =
          ((∂_{e₀} (∂_{e₀} φs : 𝓢(E₂, ℝ)) : 𝓢(E₂, ℝ)) : E₂ → ℝ) z := by
      rw [hd0]
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    refine ⟨?_, ?_⟩
    · simp_rw [hd00, ← hφ_coe, hu_eq_u₂]; exact h_uxx_schwartz φs
    · simp_rw [hd1, ← hφ_coe, hu_eq_u₂]; exact h_uy_schwartz φs
  obtain ⟨_, _, hC_morrey⟩ :=
    TauCeti.exists_continuous_ae_eq_of_memAnisoW21 (by norm_num : (3 / 2 : ℝ) < 2)
  obtain ⟨w_cont, hw_ae, _, hw_lim⟩ := hC_morrey hMem
  let u_cont : C₀(E₂, ℝ) := ⟨w_cont, hw_lim⟩
  have h_pde_C : Lp.fourierMultiplierCLM ℂ m₀_lp G - Lp.fourierMultiplierCLM ℂ mxx_lp G +
      Lp.fourierMultiplierCLM ℂ mzz_lp G = G := by
    apply (Lp.fourierTransformₗᵢ E₂ ℂ).injective
    apply Lp.ext
    have hfour_add_sub : (Lp.fourierTransformₗᵢ E₂ ℂ) (Lp.fourierMultiplierCLM ℂ m₀_lp G -
        Lp.fourierMultiplierCLM ℂ mxx_lp G + Lp.fourierMultiplierCLM ℂ mzz_lp G) =
        m₀_lp • 𝓕 G - mxx_lp • 𝓕 G + mzz_lp • 𝓕 G := by
      rw [map_add, map_sub]
      change 𝓕 (Lp.fourierMultiplierCLM ℂ m₀_lp G) - 𝓕 (Lp.fourierMultiplierCLM ℂ mxx_lp G) +
        𝓕 (Lp.fourierMultiplierCLM ℂ mzz_lp G) = _
      rw [Lp.fourier_fourierMultiplierCLM, Lp.fourier_fourierMultiplierCLM,
        Lp.fourier_fourierMultiplierCLM]
    change ((Lp.fourierTransformₗᵢ E₂ ℂ) (Lp.fourierMultiplierCLM ℂ m₀_lp G -
        Lp.fourierMultiplierCLM ℂ mxx_lp G + Lp.fourierMultiplierCLM ℂ mzz_lp G) : E₂ → ℂ)
      =ᵐ[volume] ((Lp.fourierTransformₗᵢ E₂ ℂ) G : E₂ → ℂ)
    rw [hfour_add_sub]
    filter_upwards [Lp.coeFn_add (m₀_lp • 𝓕 G - mxx_lp • 𝓕 G : Lp ℂ 2 volume) (mzz_lp • 𝓕 G),
      Lp.coeFn_sub (m₀_lp • 𝓕 G : Lp ℂ 2 volume) (mxx_lp • 𝓕 G),
      Lp.coeFn_lpSMul (r := 2) m₀_lp (𝓕 G), Lp.coeFn_lpSMul (r := 2) mxx_lp (𝓕 G),
      Lp.coeFn_lpSMul (r := 2) mzz_lp (𝓕 G), kpEmbedSym0_memLp_top_loc.coeFn_toLp,
      kpSymXx_memLp_top.coeFn_toLp, kpSymAntiderivDyy_memLp_top.coeFn_toLp,
      ae_iff.mpr (by simpa using volume_coord0_eq_zero :
        volume {ξ : E₂ | ¬ξ 0 ≠ 0} = 0)] with ξ hadd hsub h0 hxx hzz hm0 hmxx hmzz hnz
    change _ = ((𝓕 G : Lp ℂ 2 volume) : E₂ → ℂ) ξ
    rw [hadd, Pi.add_apply, hsub, Pi.sub_apply, h0, hxx, hzz, Pi.smul_apply', Pi.smul_apply',
      Pi.smul_apply', smul_eq_mul, smul_eq_mul, smul_eq_mul, hm0, hmxx, hmzz]
    have hD_eq : anisotropicDenom ξ = 1 + (2 * Real.pi * ξ 0) ^ 2 + (ξ 1 / ξ 0) ^ 2 := rfl
    have hSym0_eq : anisotropicEmbedSym0 ξ = ((1 / anisotropicDenom ξ : ℝ) : ℂ) := rfl
    have hD0 : anisotropicDenom ξ ≠ 0 := by linarith [one_le_anisotropicDenom ξ]
    have hsum1 : anisotropicEmbedSym0 ξ - kpSymXx ξ + kpSymAntiderivDyy ξ = 1 := by
      rw [kpSymXx_def, kpSymAntiderivDyy_def, ite_eq_right hnz, hSym0_eq]
      have hreal : 1 / anisotropicDenom ξ -
          (-((2 * Real.pi * ξ 0) ^ 2)) * (1 / anisotropicDenom ξ) +
          (ξ 1 / ξ 0) ^ 2 * (1 / anisotropicDenom ξ) = 1 := by
        calc _ = (1 + (2 * Real.pi * ξ 0) ^ 2 + (ξ 1 / ξ 0) ^ 2) /
              anisotropicDenom ξ := by ring
          _ = anisotropicDenom ξ / anisotropicDenom ξ := by rw [← hD_eq]
          _ = 1 := div_self hD0
      exact_mod_cast hreal
    rw [← sub_mul, ← add_mul, hsum1, one_mul]
  have h_pde_R : u₂ - uxx + wzz = g_lp := by
    have hre := congrArg (Complex.reCLM.compLpL 2 volume) h_pde_C
    rw [map_add, map_sub] at hre
    have hG_re : Complex.reCLM.compLpL 2 volume G = g_lp := Lp.ext <| by
      filter_upwards [ContinuousLinearMap.coeFn_compLpL Complex.reCLM G,
        Complex.ofRealCLM.coeFn_compLp g_lp] with z h1 h2
      rw [h1]
      dsimp [G]
      rw [h2]
      simp
    exact hre.trans hG_re
  have h_pde_ae : (fun z : E₂ ↦ -uxx z + wzz z - lambda_ * u.val z) =ᵐ[volume]
      fun z : E₂ ↦ f (u.val z) := by
    filter_upwards [Lp.coeFn_add (u₂ - uxx) wzz, Lp.coeFn_sub u₂ uxx,
      hg2_real.coeFn_toLp] with z hadd hsub hg
    have hp : ((u₂ - uxx + wzz : Lp ℝ 2 volume) : E₂ → ℝ) z = (g_lp : E₂ → ℝ) z :=
      congrFun (congrArg (fun q : Lp ℝ 2 volume ↦ (q : E₂ → ℝ)) h_pde_R) z
    have hu₂z : (u₂ : E₂ → ℝ) z = u.val z := by rw [hu_eq_u₂]
    rw [hadd, Pi.add_apply, hsub, Pi.sub_apply, hu₂z, hg] at hp
    dsimp only [g_fun] at hp
    linarith
  refine ⟨uxx, uy, wzz, u_cont, hMem, hw_ae.symm, fun z ↦ ?_, ?_, h_wzz_schwartz, h_pde_ae⟩
  · simpa [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] using u_cont.toBCF.norm_coe_le_norm z
  · intro φ
    rw [integral_antiderivDy_mul_lineDeriv_schwartz]
    simpa [hu_eq_u₂] using h_uy_schwartz φ

/-- Sanity check on the zero weak KP-II solution `u = 0`: `0 : PlanarKPEnergy` satisfies the
weak stationary equation for every `lambda_ : ℝ` and satisfies all regularity conclusions of
`PlanarKP.exists_anisoW21_and_pde_of_weak` with `uxx = uy = wzz = 0` and `u_cont = 0`. -/
theorem exists_weak_kp_regularity_zero {lambda_ : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    {q p C_f : ℝ} (hq : 2 < q) (hqp : q ≤ p) (hp : p < 6) (hC : 0 ≤ C_f)
    (hfb : ∀ t : ℝ, |f t| ≤ C_f * (|t| ^ (q - 1) + |t| ^ (p - 1))) (hf0 : f 0 = 0) :
    (∀ v : PlanarKPEnergy,
      ⟪(0 : PlanarKPEnergy).dx, v.dx⟫_ℝ +
        ⟪(0 : PlanarKPEnergy).antiderivDy, v.antiderivDy⟫_ℝ -
        lambda_ * ⟪(0 : PlanarKPEnergy).val, v.val⟫_ℝ -
        ∫ z : E₂, f ((0 : PlanarKPEnergy).val z) * v.val z = 0) ∧
    MemAnisoW21 2 (0 : PlanarKPEnergy).val (0 : Lp ℝ 2 volume) (0 : Lp ℝ 2 volume) ∧
    ((0 : PlanarKPEnergy).val : E₂ → ℝ) =ᵐ[volume] (0 : C₀(E₂, ℝ)) ∧
    (∀ z : E₂, |(0 : C₀(E₂, ℝ)) z| ≤ ‖(0 : C₀(E₂, ℝ))‖) ∧
    (∀ φ : 𝓢(E₂, ℝ),
      ∫ z : E₂, (0 : PlanarKPEnergy).antiderivDy z * ∂_{e₀} φ z =
        -∫ z : E₂, (0 : Lp ℝ 2 volume) z * φ z) ∧
    (∀ φ : 𝓢(E₂, ℝ),
      ∫ z : E₂, (0 : Lp ℝ 2 volume) z * ∂_{e₀} φ z =
        ∫ z : E₂, (0 : PlanarKPEnergy).antiderivDy z * ∂_{e₁} φ z) ∧
    (fun z : E₂ ↦ -(0 : Lp ℝ 2 volume) z + (0 : Lp ℝ 2 volume) z -
        lambda_ * (0 : PlanarKPEnergy).val z) =ᵐ[volume]
      fun z : E₂ ↦ f ((0 : PlanarKPEnergy).val z) := by
  have hweak0 : ∀ v : PlanarKPEnergy,
      ⟪(0 : PlanarKPEnergy).dx, v.dx⟫_ℝ +
        ⟪(0 : PlanarKPEnergy).antiderivDy, v.antiderivDy⟫_ℝ -
        lambda_ * ⟪(0 : PlanarKPEnergy).val, v.val⟫_ℝ -
        ∫ z : E₂, f ((0 : PlanarKPEnergy).val z) * v.val z = 0 := fun v ↦ by
    have hae : (fun z : E₂ ↦ f ((0 : PlanarKPEnergy).val z) * v.val z) =ᵐ[volume] 0 := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure E₂)] with z hz
      rw [val_zero, hz, Pi.zero_apply, hf0, zero_mul]
    rw [integral_congr_ae hae]
    simp [dx_zero, antiderivDy_zero]
  obtain ⟨uxx, uy, wzz, u_cont, hW, hae, hbd, huy, hwzz, hpde⟩ :=
    exists_anisoW21_and_pde_of_weak hf hq hqp hp hC hfb hweak0
  have h0val : ((0 : PlanarKPEnergy).val : E₂ → ℝ) =ᵐ[volume] 0 := by
    rw [val_zero]; exact Lp.coeFn_zero ℝ 2 (volume : Measure E₂)
  have huxx0 : uxx = 0 := by
    refine Lp.ext (EventuallyEq.trans (ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((Lp.memLp uxx).locallyIntegrable one_le_two) fun φ hφ hφc ↦ ?_)
      (Lp.coeFn_zero ℝ 2 (volume : Measure E₂)).symm)
    have h1 := ((TauCeti.memAnisoW21_iff _ _ _ _).mp hW).2.2.2 φ hφ hφc |>.1
    have hlhs : ∫ z : E₂, (0 : PlanarKPEnergy).val z *
        fderiv ℝ (fun w ↦ fderiv ℝ φ w e₀) z e₀ = 0 := by
      refine integral_eq_zero_of_ae (h0val.mono fun z hz ↦ ?_)
      dsimp only; rw [hz, Pi.zero_apply, zero_mul]
    rw [hlhs] at h1
    simpa only [smul_eq_mul, mul_comm] using h1.symm
  have huy0 : uy = 0 := by
    refine Lp.ext (EventuallyEq.trans (ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((Lp.memLp uy).locallyIntegrable one_le_two) fun φ hφ hφc ↦ ?_)
      (Lp.coeFn_zero ℝ 2 (volume : Measure E₂)).symm)
    have h2 := ((TauCeti.memAnisoW21_iff _ _ _ _).mp hW).2.2.2 φ hφ hφc |>.2
    have hlhs : ∫ z : E₂, (0 : PlanarKPEnergy).val z * fderiv ℝ φ z e₁ = 0 := by
      refine integral_eq_zero_of_ae (h0val.mono fun z hz ↦ ?_)
      dsimp only; rw [hz, Pi.zero_apply, zero_mul]
    rw [hlhs] at h2
    have hneg : ∫ z : E₂, uy z * φ z = 0 := by linarith
    simpa only [smul_eq_mul, mul_comm] using hneg
  have hu_cont0 : u_cont = 0 := by
    have hae_u0 : (u_cont : E₂ → ℝ) =ᵐ[volume] 0 := h0val.symm.trans hae |>.symm
    ext z; by_contra hne
    have hopen : IsOpen {w : E₂ | u_cont w ≠ 0} := isOpen_ne.preimage u_cont.continuous
    have hpos : 0 < volume {w : E₂ | u_cont w ≠ 0} := hopen.measure_pos volume ⟨z, hne⟩
    exact hpos.ne' (ae_iff.1 hae_u0)
  have hwzz0 : wzz = 0 := by
    refine Lp.ext (EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 (volume : Measure E₂)).symm)
    filter_upwards [hpde, h0val,
      huxx0 ▸ (Lp.coeFn_zero ℝ 2 (volume : Measure E₂))] with z hz h0z huxxz
    simp only [Pi.zero_apply] at h0z huxxz ⊢
    rw [huxxz, h0z, hf0] at hz; linarith
  subst huxx0 huy0 hwzz0 hu_cont0
  exact ⟨hweak0, hW, hae, hbd, huy, hwzz, hpde⟩

end RegularitySymbolsAndBootstrap

end PlanarKP
