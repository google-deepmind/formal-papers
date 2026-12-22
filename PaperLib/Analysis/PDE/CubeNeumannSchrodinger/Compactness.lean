module

public import PaperLib.Analysis.Fourier.SpectralBarron.Algebra
public import PaperLib.Analysis.Fourier.SpectralBarron.Basic
public import PaperLib.Analysis.Fourier.SpectralBarron.CosineBasis
public import PaperLib.Analysis.Fourier.SpectralBarron.CosineModes
public import PaperLib.Analysis.Fourier.SpectralBarron.Regularity
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Cosine Integration by Parts and Rellich–Kondrachov Compactness on $(0, 1)^d$

This module establishes the weak Neumann Fourier-cosine calculus and Rellich–Kondrachov
compactness of $H^1((0, 1)^d) \hookrightarrow L^2((0, 1)^d)$ in every dimension $d \in \mathbb{N}$:

* Smooth interior cutoffs on $(0, 1)^d$ yield exact coordinatewise integration by parts for
  multidimensional cosine modes against arbitrary $u \in H^1((0, 1)^d)$
  (`setIntegral_gradient_cosineMode_coord_mul`), with vanishing boundary terms because
  $\partial_i \Phi_k$ vanishes linearly on $\{x_i \in \{0, 1\}\}$.
* By density of finite cosine truncations in $\mathcal{B}^{s + 2}([0, 1]^d)$, every
  $w \in \mathcal{B}^{s + 2}([0, 1]^d)$ ($s \ge 0$) satisfies the exact Neumann Green identity
  $\langle \nabla w, \nabla u \rangle_{L^2} = \langle -\Delta w, u \rangle_{L^2}$ for all
  $u \in H^1((0, 1)^d)$ (`inner_gradient_toW1p_eq_inner_negLaplacian`).
* Bessel's inequality for mixed sine-cosine modes yields the spectral gradient bound
  `sum_freq_sq_mul_inner_cosineHilbertBasis_sq_le`, which in turn proves operator-norm convergence
  of finite-rank cosine projections and hence Rellich–Kondrachov compactness
  `isCompactOperator_valueL_unitOpenCube` for all $d \in \mathbb{N}$.

## Main declarations

* `TauCeti.PDE.L2Cube`, `TauCeti.PDE.H1Cube`: canonical $L^2((0, 1)^d)$ and $H^1((0, 1)^d)$
  abbreviations.
* `TauCeti.PDE.setIntegral_gradient_cosineMode_coord_mul`: coordinatewise weak integration by parts
  for cosine modes against $H^1((0, 1)^d)$.
* `TauCeti.PDE.inner_gradient_toW1p_eq_inner_negLaplacian`: exact Neumann Green identity for
  spectral Barron functions against $H^1((0, 1)^d)$.
* `TauCeti.PDE.sum_freq_sq_mul_inner_cosineHilbertBasis_sq_le`: Bessel gradient inequality for
  cosine coefficients of $H^1((0, 1)^d)$ functions.
* `TauCeti.PDE.isCompactOperator_valueL_unitOpenCube`,
  `TauCeti.PDE.denseRange_valueL_unitOpenCube`, `TauCeti.PDE.valueL_unitOpenCube_ne_zero`:
  Rellich–Kondrachov compactness, dense range, and non-vanishing of `W1p.valueL` on $(0, 1)^d$.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter _root_.MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Real

/-- Probability-measure instance on `volume.restrict (unitOpenCubeOpens d : Set _)`. -/
instance instIsProbabilityMeasureUnitOpenCubeOpens (d : ℕ) :
    IsProbabilityMeasure
      (volume.restrict
        (SpectralBarron.unitOpenCubeOpens d : Set (EuclideanSpace ℝ (Fin d)))) := by
  rw [SpectralBarron.coe_unitOpenCubeOpens]
  infer_instance

/-- The canonical Hilbert space $L^2((0, 1)^d)$ on the open unit cube. -/
abbrev L2Cube (d : ℕ) :=
  Lp ℝ 2 (volume.restrict (SpectralBarron.unitOpenCube d))

/-- The canonical Sobolev Hilbert space $H^1((0, 1)^d) = W^{1,2}((0, 1)^d)$ on the open unit cube.
-/
abbrev H1Cube (d : ℕ) :=
  TauCeti.W1p volume (SpectralBarron.unitOpenCubeOpens d) 2

/-! ### Smooth $1$-dimensional interior cutoff on $(0, 1)$ -/

section Cutoff

/-- Smooth $1$-dimensional cutoff supported in $[\varepsilon/2, 1 - \varepsilon/2]$ and equal to
$1$ on $[\varepsilon, 1 - \varepsilon]$. -/
private def cubeCutoff1D (ε t : ℝ) : ℝ :=
  Real.smoothTransition ((t - ε / 2) / (ε / 2)) *
    Real.smoothTransition ((1 - ε / 2 - t) / (ε / 2))

private lemma contDiff_cubeCutoff1D (ε : ℝ) : ContDiff ℝ ∞ (cubeCutoff1D ε) := by
  unfold cubeCutoff1D
  have h1 : ContDiff ℝ ∞ (fun t : ℝ ↦ (t - ε / 2) / (ε / 2)) :=
    (contDiff_id.sub contDiff_const).div_const (ε / 2)
  have h2 : ContDiff ℝ ∞ (fun t : ℝ ↦ (1 - ε / 2 - t) / (ε / 2)) :=
    (contDiff_const.sub contDiff_id).div_const (ε / 2)
  exact (Real.smoothTransition.contDiff.comp h1).mul (Real.smoothTransition.contDiff.comp h2)

private lemma cubeCutoff1D_nonneg (ε t : ℝ) : 0 ≤ cubeCutoff1D ε t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma cubeCutoff1D_le_one (ε t : ℝ) : cubeCutoff1D ε t ≤ 1 := by
  have h1 := Real.smoothTransition.le_one ((t - ε / 2) / (ε / 2))
  have h2 := Real.smoothTransition.le_one ((1 - ε / 2 - t) / (ε / 2))
  have h3 := Real.smoothTransition.nonneg ((t - ε / 2) / (ε / 2))
  have h4 := Real.smoothTransition.nonneg ((1 - ε / 2 - t) / (ε / 2))
  unfold cubeCutoff1D; nlinarith

private lemma abs_cubeCutoff1D_le_one (ε t : ℝ) : |cubeCutoff1D ε t| ≤ 1 := by
  rw [abs_of_nonneg (cubeCutoff1D_nonneg ε t)]
  exact cubeCutoff1D_le_one ε t

private lemma cubeCutoff1D_eq_zero_of_le {ε t : ℝ} (hε : 0 < ε) (ht : t ≤ ε / 2) :
    cubeCutoff1D ε t = 0 := by
  unfold cubeCutoff1D
  have harg : (t - ε / 2) / (ε / 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  rw [Real.smoothTransition.zero_of_nonpos harg, zero_mul]

private lemma cubeCutoff1D_eq_zero_of_ge {ε t : ℝ} (hε : 0 < ε) (ht : 1 - ε / 2 ≤ t) :
    cubeCutoff1D ε t = 0 := by
  unfold cubeCutoff1D
  have harg : (1 - ε / 2 - t) / (ε / 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  rw [Real.smoothTransition.zero_of_nonpos harg, mul_zero]

private lemma cubeCutoff1D_eq_one_of_mem {ε t : ℝ} (hε : 0 < ε) (ht1 : ε ≤ t)
    (ht2 : t ≤ 1 - ε) : cubeCutoff1D ε t = 1 := by
  unfold cubeCutoff1D
  have h1 : 1 ≤ (t - ε / 2) / (ε / 2) := (one_le_div (by positivity)).mpr (by linarith)
  have h2 : 1 ≤ (1 - ε / 2 - t) / (ε / 2) := (one_le_div (by positivity)).mpr (by linarith)
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, mul_one]

private lemma tsupport_cubeCutoff1D_subset {ε : ℝ} (hε : 0 < ε) :
    tsupport (cubeCutoff1D ε) ⊆ Icc (ε / 2) (1 - ε / 2) := by
  refine closure_minimal (fun t ht ↦ ?_) isClosed_Icc
  by_contra hnot
  rw [mem_Icc, not_and_or, not_le, not_le] at hnot
  rcases hnot with hlt | hgt
  · exact ht (cubeCutoff1D_eq_zero_of_le hε hlt.le)
  · exact ht (cubeCutoff1D_eq_zero_of_ge hε hgt.le)

private lemma exists_bound_deriv_smoothTransition :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, |deriv Real.smoothTransition s| ≤ M := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) (continuous_abs.comp hcont).continuousOn
  refine ⟨|deriv Real.smoothTransition s₀|, abs_nonneg _, fun s ↦ ?_⟩
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · exact hs₀ hs
  · rw [mem_Icc, not_and_or, not_le, not_le] at hs
    have hzero : deriv Real.smoothTransition s = 0 := by
      rcases hs with hlt | hgt
      · have hev : Real.smoothTransition =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (Iio_mem_nhds hlt) fun y hy ↦
            Real.smoothTransition.zero_of_nonpos hy.le
        rw [hev.deriv_eq, deriv_const]
      · have hev : Real.smoothTransition =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) :=
          Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun y hy ↦
            Real.smoothTransition.one_of_one_le hy.le
        rw [hev.deriv_eq, deriv_const]
    rw [hzero, abs_zero]
    exact abs_nonneg _

private lemma deriv_cubeCutoff1D_eq_zero_of_mem_Ioo {ε t : ℝ} (hε : 0 < ε)
    (ht : t ∈ Ioo ε (1 - ε)) : deriv (cubeCutoff1D ε) t = 0 := by
  have hev : cubeCutoff1D ε =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun y hy ↦
      cubeCutoff1D_eq_one_of_mem hε hy.1.le hy.2.le
  rw [hev.deriv_eq, deriv_const]

private lemma abs_deriv_cubeCutoff1D_le {M : ℝ}
    (hM : ∀ s : ℝ, |deriv Real.smoothTransition s| ≤ M)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    |deriv (cubeCutoff1D ε) t| ≤ 4 * M / ε := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hf1 : HasDerivAt (fun r : ℝ ↦ (r - ε / 2) / (ε / 2)) (2 / ε) t := by
    have h := ((hasDerivAt_id' t).sub_const (ε / 2)).div_const (ε / 2)
    have hval : (1 : ℝ) / (ε / 2) = 2 / ε := by field_simp [hε.ne']
    exact hval ▸ h
  have hf2 : HasDerivAt (fun r : ℝ ↦ (1 - ε / 2 - r) / (ε / 2)) (-(2 / ε)) t := by
    have hsub : HasDerivAt (fun r : ℝ ↦ 1 - ε / 2 - r) (0 - 1) t :=
      (hasDerivAt_const t (1 - ε / 2)).sub (hasDerivAt_id' t)
    have h := hsub.div_const (ε / 2)
    have hval : (0 - 1 : ℝ) / (ε / 2) = -(2 / ε) := by field_simp [hε.ne']; ring
    exact hval ▸ h
  have hd_st : ∀ y : ℝ, DifferentiableAt ℝ Real.smoothTransition y := fun y ↦
    (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero y
  have hg1 := (hd_st _).hasDerivAt.comp t hf1
  have hg2 := (hd_st _).hasDerivAt.comp t hf2
  have hprod : HasDerivAt (cubeCutoff1D ε)
      ((deriv Real.smoothTransition ((t - ε / 2) / (ε / 2)) * (2 / ε)) *
          Real.smoothTransition ((1 - ε / 2 - t) / (ε / 2)) +
        Real.smoothTransition ((t - ε / 2) / (ε / 2)) *
          (deriv Real.smoothTransition ((1 - ε / 2 - t) / (ε / 2)) * (-(2 / ε)))) t :=
    hg1.mul hg2
  rw [hprod.deriv]
  have h1 : |deriv Real.smoothTransition ((t - ε / 2) / (ε / 2)) * (2 / ε) *
      Real.smoothTransition ((1 - ε / 2 - t) / (ε / 2))| ≤ 2 * M / ε := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / ε),
      abs_of_nonneg (Real.smoothTransition.nonneg _)]
    have ha := hM ((t - ε / 2) / (ε / 2))
    have hb := Real.smoothTransition.le_one ((1 - ε / 2 - t) / (ε / 2))
    have hst := Real.smoothTransition.nonneg ((1 - ε / 2 - t) / (ε / 2))
    have hmul :
        |deriv Real.smoothTransition ((t - ε / 2) / (ε / 2))| * (2 / ε) ≤ M * (2 / ε) :=
      mul_le_mul_of_nonneg_right ha (by positivity)
    calc |deriv Real.smoothTransition ((t - ε / 2) / (ε / 2))| * (2 / ε) *
          Real.smoothTransition ((1 - ε / 2 - t) / (ε / 2))
        ≤ (M * (2 / ε)) * 1 := mul_le_mul hmul hb hst (by positivity)
      _ = 2 * M / ε := by ring
  have h2 : |Real.smoothTransition ((t - ε / 2) / (ε / 2)) *
      (deriv Real.smoothTransition ((1 - ε / 2 - t) / (ε / 2)) * (-(2 / ε)))| ≤
      2 * M / ε := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 / ε),
      abs_of_nonneg (Real.smoothTransition.nonneg _)]
    have ha := Real.smoothTransition.le_one ((t - ε / 2) / (ε / 2))
    have hb := hM ((1 - ε / 2 - t) / (ε / 2))
    have hmul : |deriv Real.smoothTransition ((1 - ε / 2 - t) / (ε / 2))| * (2 / ε) ≤
        M * (2 / ε) := mul_le_mul_of_nonneg_right hb (by positivity)
    calc Real.smoothTransition ((t - ε / 2) / (ε / 2)) *
          (|deriv Real.smoothTransition ((1 - ε / 2 - t) / (ε / 2))| * (2 / ε))
        ≤ 1 * (M * (2 / ε)) := mul_le_mul ha hmul (by positivity) zero_le_one
      _ = 2 * M / ε := by ring
  calc _ ≤ _ + _ := abs_add_le _ _
    _ ≤ 2 * M / ε + 2 * M / ε := add_le_add h1 h2
    _ = 4 * M / ε := by ring

private lemma abs_deriv_cubeCutoff1D_mul_sin_le {M : ℝ}
    (hM : ∀ s : ℝ, |deriv Real.smoothTransition s| ≤ M)
    {ε : ℝ} (hε : 0 < ε) (m : ℕ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    |deriv (cubeCutoff1D ε) t * Real.sin (π * (m : ℝ) * t)| ≤ 4 * M * π * (m : ℝ) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  by_cases hmid : t ∈ Ioo ε (1 - ε)
  · rw [deriv_cubeCutoff1D_eq_zero_of_mem_Ioo hε hmid, zero_mul, abs_zero]
    positivity
  · rw [abs_mul]
    have hsin : |Real.sin (π * (m : ℝ) * t)| ≤ π * (m : ℝ) * ε := by
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hmid
      rcases hmid with hle | hge
      · calc |Real.sin (π * (m : ℝ) * t)|
            ≤ |π * (m : ℝ) * t| := Real.abs_sin_le_abs
          _ = π * (m : ℝ) * t := abs_of_nonneg (mul_nonneg (by positivity) ht.1.le)
          _ ≤ π * (m : ℝ) * ε := by gcongr
      · have heq : |Real.sin (π * (m : ℝ) * t)| = |Real.sin (π * (m : ℝ) * (1 - t))| := by
          have h1 : π * (m : ℝ) * (1 - t) = -(π * (m : ℝ) * t) + (m : ℤ) * π := by
            push_cast; ring
          rw [h1, Real.sin_add_int_mul_pi, abs_mul, Real.sin_neg, abs_neg]
          have hpow : |((-1 : ℝ) ^ (m : ℤ))| = 1 := by
            rw [← Real.norm_eq_abs, norm_zpow, Real.norm_eq_abs, abs_neg, abs_one, one_zpow]
          rw [hpow, one_mul]
        rw [heq]
        calc |Real.sin (π * (m : ℝ) * (1 - t))|
            ≤ |π * (m : ℝ) * (1 - t)| := Real.abs_sin_le_abs
          _ = π * (m : ℝ) * (1 - t) :=
              abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ht.2.le))
          _ ≤ π * (m : ℝ) * ε := by gcongr; linarith
    calc |deriv (cubeCutoff1D ε) t| * |Real.sin (π * (m : ℝ) * t)|
        ≤ (4 * M / ε) * (π * (m : ℝ) * ε) :=
          mul_le_mul (abs_deriv_cubeCutoff1D_le hM hε t) hsin (abs_nonneg _) (by positivity)
      _ = 4 * M * π * (m : ℝ) := by field_simp [hε.ne']

end Cutoff

/-! ### Weak integration by parts for cosine modes and spectral Barron functions -/

section WeakIBP

/-- **Coordinatewise weak integration by parts for cosine modes on $(0, 1)^d$**: for every
$u \in H^1((0, 1)^d)$, every multi-index $k : \mathrm{Fin}\,d \to \mathbb{N}$, and every
coordinate $i : \mathrm{Fin}\,d$,
$$
\int_{(0, 1)^d} (\partial_i \Phi_k)(x)\,(\partial_i u)(x)\,dx
= (\pi k_i)^2 \int_{(0, 1)^d} \Phi_k(x)\,u(x)\,dx.
$$
Because $\partial_i \Phi_k$ vanishes linearly on the faces $x_i \in \{0, 1\}$, no boundary term
survives in the smooth cutoff limit. -/
theorem setIntegral_gradient_cosineMode_coord_mul {d : ℕ} (u : H1Cube d) (k : Fin d → ℕ)
    (i : Fin d) :
    ∫ x in SpectralBarron.unitOpenCube d,
        (∇ (SpectralBarron.cosineMode k) x i) * (TauCeti.W1p.gradient u x i) =
      (π * (k i : ℝ)) ^ 2 *
        ∫ x in SpectralBarron.unitOpenCube d,
          SpectralBarron.cosineMode k x * TauCeti.W1p.value u x := by
  let μ := volume.restrict (SpectralBarron.unitOpenCube d)
  let eᵢ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 4)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by dsimp only [ε]; positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (4 : ℝ))))
    exact h.congr fun n ↦ by simp [ε]
  obtain ⟨M, hM0, hM⟩ := exists_bound_deriv_smoothTransition
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∇ (SpectralBarron.cosineMode k) x i
  have hg_eq : ∀ x : EuclideanSpace ℝ (Fin d),
      g x = -(π * (k i : ℝ)) *
        (∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * x j)) *
          Real.sin (π * (k i : ℝ) * x i) :=
    fun x ↦ SpectralBarron.gradient_cosineMode_apply k x i
  have hg_smooth : ContDiff ℝ ∞ g := by
    have hfun : g = fun x : EuclideanSpace ℝ (Fin d) ↦
        -(π * (k i : ℝ)) *
          (∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * x j)) *
            Real.sin (π * (k i : ℝ) * x i) := funext hg_eq
    rw [hfun]
    refine (contDiff_const.mul (contDiff_prod fun j _ ↦ ?_)).mul ?_
    · exact Real.contDiff_cos.comp
        (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff)
    · exact Real.contDiff_sin.comp
        (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff)
  let χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun n x ↦ ∏ j : Fin d, cubeCutoff1D (ε n) (x j)
  have hχ_smooth : ∀ n : ℕ, ContDiff ℝ ∞ (χ n) := fun n ↦
    contDiff_prod fun j _ ↦
      (contDiff_cubeCutoff1D (ε n)).comp (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  let φ_fun : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦ χ n x * g x
  have hφ_tsupport : ∀ n : ℕ, tsupport (φ_fun n) ⊆
      {x : EuclideanSpace ℝ (Fin d) | ∀ j, x j ∈ Icc (ε n / 2) (1 - ε n / 2)} :=
    fun n ↦ by
    have hclosed : IsClosed
        {x : EuclideanSpace ℝ (Fin d) | ∀ j, x j ∈ Icc (ε n / 2) (1 - ε n / 2)} := by
      have heq : {x : EuclideanSpace ℝ (Fin d) | ∀ j, x j ∈ Icc (ε n / 2) (1 - ε n / 2)} =
          ⋂ j : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) ⁻¹'
            Icc (ε n / 2) (1 - ε n / 2) := by ext x; simp
      rw [heq]
      exact isClosed_iInter fun j ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ j)
    refine closure_minimal (fun x hx j ↦ ?_) hclosed
    have hχ_ne : χ n x ≠ 0 := left_ne_zero_of_mul hx
    have hj_ne : cubeCutoff1D (ε n) (x j) ≠ 0 := fun h0 ↦
      hχ_ne (Finset.prod_eq_zero (Finset.mem_univ j) h0)
    exact tsupport_cubeCutoff1D_subset (hε_pos n) (subset_tsupport _ hj_ne)
  have hφ_compact : ∀ n : ℕ, HasCompactSupport (φ_fun n) := fun n ↦
    HasCompactSupport.of_support_subset_isCompact (SpectralBarron.isCompact_unitClosedCube d)
      fun x hx j ↦ by
        have hmem := hφ_tsupport n (subset_tsupport _ hx) j
        exact ⟨by linarith [hε_pos n, hmem.1], by linarith [hε_pos n, hmem.2]⟩
  have hφ_sub : ∀ n : ℕ,
      tsupport (φ_fun n) ⊆ (SpectralBarron.unitOpenCubeOpens d : Set _) :=
    fun n x hx j ↦ by
      have hmem := hφ_tsupport n hx j
      exact ⟨by linarith [hε_pos n, hmem.1], by linarith [hε_pos n, hmem.2]⟩
  have hline : ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      lineDeriv ℝ (φ_fun n) x eᵢ =
        (∏ j ∈ Finset.univ.erase i,
          cubeCutoff1D (ε n) (x j) * Real.cos (π * (k j : ℝ) * x j)) *
          (-(π * (k i : ℝ)) * deriv (cubeCutoff1D (ε n)) (x i) *
              Real.sin (π * (k i : ℝ) * x i) -
            (π * (k i : ℝ)) ^ 2 * cubeCutoff1D (ε n) (x i) *
              Real.cos (π * (k i : ℝ) * x i)) := by
    intro n x
    let C : ℝ := ∏ j ∈ Finset.univ.erase i,
      cubeCutoff1D (ε n) (x j) * Real.cos (π * (k j : ℝ) * x j)
    have hslice : (fun t : ℝ ↦ φ_fun n (x + t • eᵢ)) =
        fun t : ℝ ↦ C * (cubeCutoff1D (ε n) (x i + t) *
          (-(π * (k i : ℝ)) * Real.sin (π * (k i : ℝ) * (x i + t)))) := by
      ext t
      have hcoord : ∀ j : Fin d, (x + t • eᵢ) j = if j = i then x i + t else x j :=
        fun j ↦ by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eᵢ]
          by_cases hj : j = i
          · subst hj; simp [EuclideanSpace.single]
          · simp [EuclideanSpace.single, hj]
      dsimp only [φ_fun, χ]
      rw [hg_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hcoord i,
        ite_eq_left rfl]
      have herase : ∏ j ∈ Finset.univ.erase i, cubeCutoff1D (ε n) ((x + t • eᵢ) j) =
          ∏ j ∈ Finset.univ.erase i, cubeCutoff1D (ε n) (x j) :=
        Finset.prod_congr rfl fun j hj ↦ by
          rw [hcoord j, ite_eq_right (Finset.ne_of_mem_erase hj)]
      have herase_cos :
          ∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * (x + t • eᵢ) j) =
          ∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * x j) :=
        Finset.prod_congr rfl fun j hj ↦ by
          rw [hcoord j, ite_eq_right (Finset.ne_of_mem_erase hj)]
      rw [herase, herase_cos]
      have hC : C = (∏ j ∈ Finset.univ.erase i, cubeCutoff1D (ε n) (x j)) *
          (∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * x j)) := by
        dsimp only [C]; rw [Finset.prod_mul_distrib]
      rw [hC]; ring
    have hadd : HasDerivAt (fun t : ℝ ↦ x i + t) 1 (0 : ℝ) :=
      (hasDerivAt_id (0 : ℝ)).const_add (x i)
    have hd1 : HasDerivAt (fun t : ℝ ↦ cubeCutoff1D (ε n) (x i + t))
        (deriv (cubeCutoff1D (ε n)) (x i)) 0 := by
      have hd_cut : HasDerivAt (cubeCutoff1D (ε n)) (deriv (cubeCutoff1D (ε n)) (x i + 0))
          (x i + 0) :=
        ((contDiff_cubeCutoff1D (ε n)).differentiable (by simp) (x i + 0)).hasDerivAt
      simpa only [Function.comp_def, add_zero, mul_one] using hd_cut.comp (0 : ℝ) hadd
    have hd2 :
        HasDerivAt (fun t : ℝ ↦ -(π * (k i : ℝ)) * Real.sin (π * (k i : ℝ) * (x i + t)))
        (-((π * (k i : ℝ)) ^ 2) * Real.cos (π * (k i : ℝ) * x i)) 0 := by
      have hlin :
          HasDerivAt (fun t : ℝ ↦ π * (k i : ℝ) * (x i + t)) (π * (k i : ℝ)) 0 := by
        simpa only [mul_one] using hadd.const_mul (π * (k i : ℝ))
      have hsin := (Real.hasDerivAt_sin (π * (k i : ℝ) * (x i + 0))).comp (0 : ℝ) hlin
      have hmul := hsin.const_mul (-(π * (k i : ℝ)))
      have hval :
          -(π * (k i : ℝ)) * (Real.cos (π * (k i : ℝ) * (x i + 0)) * (π * (k i : ℝ))) =
          -((π * (k i : ℝ)) ^ 2) * Real.cos (π * (k i : ℝ) * x i) := by
        rw [add_zero]; ring
      exact hval ▸ hmul
    have hd_all : HasDerivAt
        (fun t : ℝ ↦ C * (cubeCutoff1D (ε n) (x i + t) *
          (-(π * (k i : ℝ)) * Real.sin (π * (k i : ℝ) * (x i + t)))))
        (C * (deriv (cubeCutoff1D (ε n)) (x i) *
            (-(π * (k i : ℝ)) * Real.sin (π * (k i : ℝ) * (x i + 0))) +
          cubeCutoff1D (ε n) (x i + 0) *
            (-((π * (k i : ℝ)) ^ 2) * Real.cos (π * (k i : ℝ) * x i)))) 0 :=
      (hd1.mul hd2).const_mul C
    change deriv (fun t : ℝ ↦ φ_fun n (x + t • eᵢ)) 0 = _
    rw [hslice, hd_all.deriv]
    simp only [add_zero]; ring
  have hibp : ∀ n : ℕ,
      ∫ x in SpectralBarron.unitOpenCube d,
          lineDeriv ℝ (φ_fun n) x eᵢ * TauCeti.W1p.value u x =
        -∫ x in SpectralBarron.unitOpenCube d,
          φ_fun n x * TauCeti.W1p.gradient u x i := fun n ↦ by
    let ψ : 𝓓(SpectralBarron.unitOpenCubeOpens d, ℝ) :=
      ⟨φ_fun n, (hχ_smooth n).mul hg_smooth, hφ_compact n, hφ_sub n⟩
    have hweak :=
      ((TauCeti.hasWeakFDerivOn_iff.mp (TauCeti.W1p.hasWeakFDerivOn u))
        eᵢ).integral_lineDeriv_smul_eq_neg_integral_smul ψ
    have hψ_coe : (ψ : EuclideanSpace ℝ (Fin d) → ℝ) = φ_fun n := rfl
    have hlhs : ∫ x in SpectralBarron.unitOpenCube d,
          lineDeriv ℝ (φ_fun n) x eᵢ * TauCeti.W1p.value u x =
        ∫ x, lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x eᵢ •
          TauCeti.W1p.value u x := by
      rw [← hψ_coe]
      simpa only [smul_eq_mul, SpectralBarron.coe_unitOpenCubeOpens] using
        TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
          (μ := volume) (Ω := SpectralBarron.unitOpenCubeOpens d)
          (w := TauCeti.W1p.value u) ψ eᵢ
    have hrhs : ∫ x in SpectralBarron.unitOpenCube d,
          φ_fun n x * TauCeti.W1p.gradient u x i =
        ∫ x, (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x •
          (innerSL ℝ (TauCeti.W1p.gradient u x) eᵢ) := by
      have hinner : ∀ x : EuclideanSpace ℝ (Fin d),
          innerSL ℝ (TauCeti.W1p.gradient u x) eᵢ = TauCeti.W1p.gradient u x i := fun x ↦ by
        rw [innerSL_apply_apply, EuclideanSpace.inner_single_right]; simp
      simp_rw [hinner]
      rw [← hψ_coe]
      simpa only [smul_eq_mul, SpectralBarron.coe_unitOpenCubeOpens] using
        TauCeti.setIntegral_smul_eq_integral_smul
          (μ := volume) (Ω := SpectralBarron.unitOpenCubeOpens d)
          (w := fun x ↦ TauCeti.W1p.gradient u x i) ψ
    rw [hlhs, hrhs, hweak]
  have hval_int : Integrable (fun x ↦ ‖TauCeti.W1p.value u x‖) μ := by
    have hm : MemLp (TauCeti.W1p.value u) 2 μ := by
      simpa only [μ, ← SpectralBarron.coe_unitOpenCubeOpens] using Lp.memLp (TauCeti.W1p.value u)
    exact (hm.integrable one_le_two).norm
  have hgrad_int : Integrable (fun x ↦ ‖TauCeti.W1p.gradient u x i‖) μ := by
    have hgm : MemLp (TauCeti.W1p.gradient u) 2 μ := by
      simpa only [μ, ← SpectralBarron.coe_unitOpenCubeOpens] using
        Lp.memLp (TauCeti.W1p.gradient u)
    have hgi : Integrable (fun x ↦ ‖TauCeti.W1p.gradient u x‖) μ :=
      (hgm.integrable one_le_two).norm
    refine hgi.mono' ?_ (Eventually.of_forall fun x ↦ ?_)
    · exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_aestronglyMeasurable
        hgm.aestronglyMeasurable).norm
    · rw [Real.norm_eq_abs, abs_norm]
      exact PiLp.norm_apply_le (TauCeti.W1p.gradient u x) i
  have hlim_lhs : Tendsto (fun n : ℕ ↦
        ∫ x in SpectralBarron.unitOpenCube d,
          lineDeriv ℝ (φ_fun n) x eᵢ * TauCeti.W1p.value u x)
      atTop (𝓝 (-((π * (k i : ℝ)) ^ 2) *
        ∫ x in SpectralBarron.unitOpenCube d,
          SpectralBarron.cosineMode k x * TauCeti.W1p.value u x)) := by
    rw [← integral_const_mul]
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ ((4 * M + 1) * (π * (k i : ℝ)) ^ 2) * ‖TauCeti.W1p.value u x‖) ?_ ?_ ?_ ?_
    · intro n
      have hld_cont : Continuous (fun x ↦ lineDeriv ℝ (φ_fun n) x eᵢ) := by
        have heq : (fun x ↦ lineDeriv ℝ (φ_fun n) x eᵢ) =
            fun x ↦ fderiv ℝ (φ_fun n) x eᵢ := funext fun x ↦
          (((hχ_smooth n).mul hg_smooth).differentiable (by simp) x).lineDeriv_eq_fderiv
        rw [heq]
        exact (((hχ_smooth n).mul hg_smooth).continuous_fderiv (by simp)).clm_apply
          continuous_const
      have hvm : AEStronglyMeasurable (TauCeti.W1p.value u) μ := by
        simpa only [μ, ← SpectralBarron.coe_unitOpenCubeOpens] using
          Lp.aestronglyMeasurable (TauCeti.W1p.value u)
      exact hld_cont.aestronglyMeasurable.mul hvm
    · exact hval_int.const_mul _
    · intro n
      refine (ae_restrict_mem (SpectralBarron.isOpen_unitOpenCube d).measurableSet).mono
        fun x hx ↦ ?_
      rw [hline n x, Real.norm_eq_abs, abs_mul]
      have hprod_le : |∏ j ∈ Finset.univ.erase i,
          cubeCutoff1D (ε n) (x j) * Real.cos (π * (k j : ℝ) * x j)| ≤ 1 := by
        rw [Finset.abs_prod]
        refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
        rw [abs_mul]
        have ha := abs_cubeCutoff1D_le_one (ε n) (x j)
        have hb := Real.abs_cos_le_one (π * (k j : ℝ) * x j)
        nlinarith [abs_nonneg (cubeCutoff1D (ε n) (x j)),
          abs_nonneg (Real.cos (π * (k j : ℝ) * x j))]
      have hterm1 : |-(π * (k i : ℝ)) * deriv (cubeCutoff1D (ε n)) (x i) *
          Real.sin (π * (k i : ℝ) * x i)| ≤ 4 * M * (π * (k i : ℝ)) ^ 2 := by
        have hrew : -(π * (k i : ℝ)) * deriv (cubeCutoff1D (ε n)) (x i) *
            Real.sin (π * (k i : ℝ) * x i) =
            -(π * (k i : ℝ)) * (deriv (cubeCutoff1D (ε n)) (x i) *
              Real.sin (π * (k i : ℝ) * x i)) := by ring
        rw [hrew, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ π * (k i : ℝ))]
        calc π * (k i : ℝ) *
              |deriv (cubeCutoff1D (ε n)) (x i) * Real.sin (π * (k i : ℝ) * x i)|
            ≤ π * (k i : ℝ) * (4 * M * π * (k i : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (abs_deriv_cubeCutoff1D_mul_sin_le hM (hε_pos n) (k i) (hx i))
                (by positivity)
          _ = 4 * M * (π * (k i : ℝ)) ^ 2 := by ring
      have hterm2 : |(π * (k i : ℝ)) ^ 2 * cubeCutoff1D (ε n) (x i) *
          Real.cos (π * (k i : ℝ) * x i)| ≤ (π * (k i : ℝ)) ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
        calc (π * (k i : ℝ)) ^ 2 * |cubeCutoff1D (ε n) (x i)| *
              |Real.cos (π * (k i : ℝ) * x i)|
            ≤ (π * (k i : ℝ)) ^ 2 * 1 * 1 := by
              gcongr
              · exact abs_cubeCutoff1D_le_one _ _
              · exact Real.abs_cos_le_one _
          _ = (π * (k i : ℝ)) ^ 2 := by ring
      have hbrack : |-(π * (k i : ℝ)) * deriv (cubeCutoff1D (ε n)) (x i) *
          Real.sin (π * (k i : ℝ) * x i) -
          (π * (k i : ℝ)) ^ 2 * cubeCutoff1D (ε n) (x i) *
            Real.cos (π * (k i : ℝ) * x i)| ≤
          (4 * M + 1) * (π * (k i : ℝ)) ^ 2 := by
        calc _ ≤ _ + _ := abs_sub _ _
          _ ≤ 4 * M * (π * (k i : ℝ)) ^ 2 + (π * (k i : ℝ)) ^ 2 := add_le_add hterm1 hterm2
          _ = (4 * M + 1) * (π * (k i : ℝ)) ^ 2 := by ring
      rw [abs_mul]
      calc |∏ j ∈ Finset.univ.erase i,
              cubeCutoff1D (ε n) (x j) * Real.cos (π * (k j : ℝ) * x j)| *
            |-(π * (k i : ℝ)) * deriv (cubeCutoff1D (ε n)) (x i) *
              Real.sin (π * (k i : ℝ) * x i) -
              (π * (k i : ℝ)) ^ 2 * cubeCutoff1D (ε n) (x i) *
                Real.cos (π * (k i : ℝ) * x i)| *
            |TauCeti.W1p.value u x|
          ≤ 1 * ((4 * M + 1) * (π * (k i : ℝ)) ^ 2) * |TauCeti.W1p.value u x| := by
            gcongr
        _ = (4 * M + 1) * (π * (k i : ℝ)) ^ 2 * ‖TauCeti.W1p.value u x‖ := by
            rw [one_mul, Real.norm_eq_abs]
    · refine (ae_restrict_mem (SpectralBarron.isOpen_unitOpenCube d).measurableSet).mono
        fun x hx ↦ ?_
      have hev : ∀ᶠ n : ℕ in atTop,
          lineDeriv ℝ (φ_fun n) x eᵢ * TauCeti.W1p.value u x =
            -((π * (k i : ℝ)) ^ 2) *
              (SpectralBarron.cosineMode k x * TauCeti.W1p.value u x) := by
        have hev_all : ∀ j : Fin d, ∀ᶠ n : ℕ in atTop, ε n < min (x j) (1 - x j) :=
          fun j ↦ hε_lim.eventually (gt_mem_nhds (lt_min (hx j).1 (sub_pos.mpr (hx j).2)))
        filter_upwards [eventually_all.mpr hev_all] with n hn
        have hcut : ∀ j : Fin d, cubeCutoff1D (ε n) (x j) = 1 := fun j ↦
          cubeCutoff1D_eq_one_of_mem (hε_pos n) (lt_min_iff.mp (hn j)).1.le
            (by linarith [(lt_min_iff.mp (hn j)).2])
        have hder : deriv (cubeCutoff1D (ε n)) (x i) = 0 :=
          deriv_cubeCutoff1D_eq_zero_of_mem_Ioo (hε_pos n)
            ⟨(lt_min_iff.mp (hn i)).1, by linarith [(lt_min_iff.mp (hn i)).2]⟩
        rw [hline n x, hder, hcut i]
        have herase : ∏ j ∈ Finset.univ.erase i,
            cubeCutoff1D (ε n) (x j) * Real.cos (π * (k j : ℝ) * x j) =
            ∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * x j) :=
          Finset.prod_congr rfl fun j _ ↦ by rw [hcut j, one_mul]
        rw [herase, SpectralBarron.cosineMode_split k x i]; ring
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hlim_rhs : Tendsto (fun n : ℕ ↦
        -∫ x in SpectralBarron.unitOpenCube d, φ_fun n x * TauCeti.W1p.gradient u x i)
      atTop (𝓝 (-∫ x in SpectralBarron.unitOpenCube d, g x * TauCeti.W1p.gradient u x i)) := by
    refine Tendsto.neg ?_
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ (π * (k i : ℝ)) * ‖TauCeti.W1p.gradient u x i‖) ?_ ?_ ?_ ?_
    · intro n
      have hgm : AEStronglyMeasurable (TauCeti.W1p.gradient u) μ := by
        simpa only [μ, ← SpectralBarron.coe_unitOpenCubeOpens] using
          Lp.aestronglyMeasurable (TauCeti.W1p.gradient u)
      exact (((hχ_smooth n).mul hg_smooth).continuous.aestronglyMeasurable).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_aestronglyMeasurable hgm)
    · exact hgrad_int.const_mul _
    · intro n
      refine Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      have hχ_le : |χ n x| ≤ 1 := by
        dsimp only [χ]; rw [Finset.abs_prod]
        exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _)
          fun j _ ↦ abs_cubeCutoff1D_le_one _ _
      have hg_le : |g x| ≤ π * (k i : ℝ) := by
        rw [hg_eq, abs_mul, abs_mul, abs_neg,
          abs_of_nonneg (by positivity : 0 ≤ π * (k i : ℝ)), Finset.abs_prod]
        have hp : ∏ j ∈ Finset.univ.erase i, |Real.cos (π * (k j : ℝ) * x j)| ≤ 1 :=
          Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun _ _ ↦ Real.abs_cos_le_one _
        calc π * (k i : ℝ) *
              (∏ j ∈ Finset.univ.erase i, |Real.cos (π * (k j : ℝ) * x j)|) *
              |Real.sin (π * (k i : ℝ) * x i)|
            ≤ π * (k i : ℝ) * 1 * 1 := by gcongr; exact Real.abs_sin_le_one _
          _ = π * (k i : ℝ) := by ring
      dsimp only [φ_fun]
      rw [abs_mul]
      calc |χ n x| * |g x| * |TauCeti.W1p.gradient u x i|
          ≤ 1 * (π * (k i : ℝ)) * |TauCeti.W1p.gradient u x i| := by gcongr
        _ = π * (k i : ℝ) * ‖TauCeti.W1p.gradient u x i‖ := by rw [one_mul, Real.norm_eq_abs]
    · refine (ae_restrict_mem (SpectralBarron.isOpen_unitOpenCube d).measurableSet).mono
        fun x hx ↦ ?_
      have hev : ∀ᶠ n : ℕ in atTop,
          φ_fun n x * TauCeti.W1p.gradient u x i = g x * TauCeti.W1p.gradient u x i := by
        have hev_all : ∀ j : Fin d, ∀ᶠ n : ℕ in atTop, ε n < min (x j) (1 - x j) :=
          fun j ↦ hε_lim.eventually (gt_mem_nhds (lt_min (hx j).1 (sub_pos.mpr (hx j).2)))
        filter_upwards [eventually_all.mpr hev_all] with n hn
        have hχ1 : χ n x = 1 := Finset.prod_eq_one fun j _ ↦
          cubeCutoff1D_eq_one_of_mem (hε_pos n) (lt_min_iff.mp (hn j)).1.le
            (by linarith [(lt_min_iff.mp (hn j)).2])
        simp [φ_fun, hχ1]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have heq := tendsto_nhds_unique (hlim_lhs.congr fun n ↦ hibp n) hlim_rhs
  linarith

/-- Frequency truncation equals the finite sum of single cosine modes in `SpectralBarron d s`. -/
private lemma truncation_eq_sum_single {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (N : ℕ)
    (w : SpectralBarron d s) :
    SpectralBarron.truncation d hs le_rfl N w =
      ∑ k ∈ SpectralBarron.freqBox d N, w.coeff k • SpectralBarron.single k 1 := by
  apply SpectralBarron.ext_coeff
  intro j
  rw [SpectralBarron.coeff_truncation]
  have hsum : ∀ (T : Finset (Fin d → ℕ)),
      (∑ k ∈ T, w.coeff k • SpectralBarron.single (s := s) k 1).coeff j =
        ∑ k ∈ T, (w.coeff k • SpectralBarron.single (s := s) k 1).coeff j := fun T ↦ by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, SpectralBarron.coeff_add, ih]
  rw [hsum]
  by_cases hj : j ∈ SpectralBarron.freqBox d N
  · rw [ite_eq_left hj, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Ne.symm hkj]
    · intro h; exact (h hj).elim
  · rw [ite_eq_right hj, Finset.sum_eq_zero]
    intro k hk
    have hjk : j ≠ k := fun h ↦ hj (h ▸ hk)
    simp [hjk]

/-- Frequency truncation `truncation d hs le_rfl N w` converges to `w` in `SpectralBarron d s`. -/
private lemma tendsto_truncation_self {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (w : SpectralBarron d s) :
    Tendsto (fun N : ℕ ↦ SpectralBarron.truncation d hs le_rfl N w) atTop (𝓝 w) := by
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  have hhasSum :
      HasSum (fun k : Fin d → ℕ ↦ SpectralBarron.barronWeight s k * |w.coeff k|) ‖w‖ := by
    rw [SpectralBarron.norm_eq_tsum]
    exact (SpectralBarron.summable_barronWeight_mul_abs_coeff w).hasSum
  obtain ⟨F, hF⟩ := (Metric.tendsto_atTop.mp hhasSum) ε hε
  let N₀ : ℕ := F.sup fun k ↦ Finset.univ.sup k
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hFsub : F ⊆ SpectralBarron.freqBox d N := fun k hk ↦ by
    rw [SpectralBarron.mem_freqBox_iff]
    intro i
    exact ((Finset.le_sup (f := k) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun k ↦ Finset.univ.sup k) hk)).trans hN
  have hdiff : ∀ k : Fin d → ℕ, (SpectralBarron.truncation d hs le_rfl N w - w).coeff k =
      if k ∈ SpectralBarron.freqBox d N then 0 else -w.coeff k := fun k ↦ by
    rw [SpectralBarron.coeff_sub, SpectralBarron.coeff_truncation]
    split_ifs <;> ring
  have hsum_split :
      ∑ k ∈ SpectralBarron.freqBox d N, SpectralBarron.barronWeight s k * |w.coeff k| +
        ‖SpectralBarron.truncation d hs le_rfl N w - w‖ = ‖w‖ := by
    rw [SpectralBarron.norm_eq_tsum (SpectralBarron.truncation d hs le_rfl N w - w),
      SpectralBarron.norm_eq_tsum w]
    have hsplit := (SpectralBarron.summable_barronWeight_mul_abs_coeff w).sum_add_tsum_compl
      (s := SpectralBarron.freqBox d N)
    rw [← hsplit]
    congr 1
    rw [← tsum_subtype_eq_of_support_subset
      (s := (SpectralBarron.freqBox d N : Set (Fin d → ℕ))ᶜ)]
    · refine tsum_congr fun k ↦ ?_
      have hk : k.val ∉ SpectralBarron.freqBox d N := k.property
      rw [hdiff k.val, ite_eq_right hk, abs_neg]
    · intro k hk
      simp only [Function.mem_support, ne_eq, hdiff] at hk
      by_contra hmem
      simp only [Set.mem_compl_iff, Finset.mem_coe, not_not] at hmem
      exact hk (by simp [hmem])
  have hdist := hF (SpectralBarron.freqBox d N) hFsub
  have hnn : 0 ≤ ‖w‖ - ∑ k ∈ SpectralBarron.freqBox d N,
      SpectralBarron.barronWeight s k * |w.coeff k| := by
    linarith [norm_nonneg (SpectralBarron.truncation d hs le_rfl N w - w)]
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hnn] at hdist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  linarith

/-- **Neumann Green identity for spectral Barron functions**: for every $s \ge 0$, every
$w \in \mathcal{B}^{s + 2}([0, 1]^d)$, and every $u \in H^1((0, 1)^d)$,
$$
\langle \nabla w, \nabla u \rangle_{L^2((0, 1)^d)}
= \langle (-\Delta w), u \rangle_{L^2((0, 1)^d)}.
$$ -/
theorem inner_gradient_toW1p_eq_inner_negLaplacian {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (w : SpectralBarron d (s + 2)) (u : H1Cube d) :
    ⟪TauCeti.W1p.gradient (SpectralBarron.toW1p d (by linarith : (1 : ℝ) ≤ s + 2) w),
        TauCeti.W1p.gradient u⟫_ℝ =
      ⟪SpectralBarron.toL2 d s (SpectralBarron.negLaplacian d hs w),
        TauCeti.W1p.value u⟫_ℝ := by
  have hs1 : (1 : ℝ) ≤ s + 2 := by linarith
  have hs2 : 0 ≤ s + 2 := by linarith
  let uVal : L2Cube d := TauCeti.W1p.value u
  have hsingle : ∀ k : Fin d → ℕ,
      ⟪TauCeti.W1p.gradient (SpectralBarron.toW1p d hs1 (SpectralBarron.single k 1)),
          TauCeti.W1p.gradient u⟫_ℝ =
        ⟪SpectralBarron.toL2 d s (SpectralBarron.negLaplacian d hs (SpectralBarron.single k 1)),
          uVal⟫_ℝ := fun k ↦ by
    have hgrad_single : ∇ (SpectralBarron.single (d := d) (s := s + 2) k 1).eval =
        ∇ (SpectralBarron.cosineMode k) := by
      congr 1; ext x; simp
    have hlhs : ⟪TauCeti.W1p.gradient (SpectralBarron.toW1p d hs1 (SpectralBarron.single k 1)),
        TauCeti.W1p.gradient u⟫_ℝ =
        ∑ i : Fin d, ∫ x in SpectralBarron.unitOpenCube d,
          (∇ (SpectralBarron.cosineMode k) x i) * (TauCeti.W1p.gradient u x i) := by
      rw [L2.inner_def]
      change ∫ x in SpectralBarron.unitOpenCube d,
          ⟪TauCeti.W1p.gradient (SpectralBarron.toW1p d hs1 (SpectralBarron.single k 1)) x,
            TauCeti.W1p.gradient u x⟫_ℝ = _
      have hcongr : ∫ x in SpectralBarron.unitOpenCube d,
          ⟪TauCeti.W1p.gradient (SpectralBarron.toW1p d hs1 (SpectralBarron.single k 1)) x,
            TauCeti.W1p.gradient u x⟫_ℝ =
          ∫ x in SpectralBarron.unitOpenCube d,
            ∑ i : Fin d,
              (∇ (SpectralBarron.cosineMode k) x i) * (TauCeti.W1p.gradient u x i) := by
        refine integral_congr_ae ?_
        filter_upwards [SpectralBarron.gradient_toW1p_ae hs1 (SpectralBarron.single k 1)] with x hx
        rw [hx, hgrad_single, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hcongr, integral_finsetSum]
      intro i _
      have hgm : MemLp (TauCeti.W1p.gradient u) 2
          (volume.restrict (SpectralBarron.unitOpenCube d)) := by
        simpa only [← SpectralBarron.coe_unitOpenCubeOpens] using
          Lp.memLp (TauCeti.W1p.gradient u)
      have hint_g : Integrable (fun x ↦ ‖TauCeti.W1p.gradient u x i‖)
          (volume.restrict (SpectralBarron.unitOpenCube d)) :=
        ((hgm.integrable one_le_two).norm).mono'
          (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_aestronglyMeasurable
            hgm.aestronglyMeasurable).norm)
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_norm]; exact PiLp.norm_apply_le _ i)
      refine (hint_g.const_mul (π * (k i : ℝ))).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
      · have hcont_g : Continuous
            (fun x : EuclideanSpace ℝ (Fin d) ↦ ∇ (SpectralBarron.cosineMode k) x i) := by
          have hfun :
              (fun x : EuclideanSpace ℝ (Fin d) ↦ ∇ (SpectralBarron.cosineMode k) x i) =
              fun x ↦ -(π * (k i : ℝ)) *
                (∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * x j)) *
                  Real.sin (π * (k i : ℝ) * x i) :=
            funext fun x ↦ SpectralBarron.gradient_cosineMode_apply k x i
          rw [hfun]; fun_prop
        exact hcont_g.aestronglyMeasurable.mul
          ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_aestronglyMeasurable
            hgm.aestronglyMeasurable)
      · rw [Real.norm_eq_abs, abs_mul, SpectralBarron.gradient_cosineMode_apply, abs_mul, abs_mul,
          abs_neg, abs_of_nonneg (by positivity : 0 ≤ π * (k i : ℝ)), Finset.abs_prod]
        have hp : ∏ j ∈ Finset.univ.erase i, |Real.cos (π * (k j : ℝ) * x j)| ≤ 1 :=
          Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun _ _ ↦ Real.abs_cos_le_one _
        calc π * (k i : ℝ) *
              (∏ j ∈ Finset.univ.erase i, |Real.cos (π * (k j : ℝ) * x j)|) *
              |Real.sin (π * (k i : ℝ) * x i)| * |TauCeti.W1p.gradient u x i|
            ≤ π * (k i : ℝ) * 1 * 1 * ‖TauCeti.W1p.gradient u x i‖ := by
              rw [Real.norm_eq_abs]; gcongr; exact Real.abs_sin_le_one _
          _ = π * (k i : ℝ) * ‖TauCeti.W1p.gradient u x i‖ := by ring
    have hrhs :
        ⟪SpectralBarron.toL2 d s (SpectralBarron.negLaplacian d hs (SpectralBarron.single k 1)),
            uVal⟫_ℝ =
          (π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2) *
            ∫ x in SpectralBarron.unitOpenCube d,
              SpectralBarron.cosineMode k x * TauCeti.W1p.value u x := by
      have hneg : SpectralBarron.negLaplacian d hs (SpectralBarron.single k 1) =
          (π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2) • SpectralBarron.single k 1 := by
        apply SpectralBarron.ext_coeff; intro j
        simp only [SpectralBarron.coeff_negLaplacian, SpectralBarron.coeff_smul,
          SpectralBarron.coeff_single]
        split_ifs with hjk
        · subst hjk; ring
        · ring
      rw [hneg, map_smul, real_inner_smul_left, L2.inner_def]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [SpectralBarron.coeFn_toL2 (SpectralBarron.single (s := s) k 1)] with x hx
      rw [RCLike.inner_apply, conj_trivial, hx, SpectralBarron.eval_single, one_mul, mul_comm]
      rfl
    rw [hlhs, hrhs]
    simp_rw [setIntegral_gradient_cosineMode_coord_mul u k]
    rw [← Finset.sum_mul, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have htrunc : ∀ N : ℕ,
      ⟪TauCeti.W1p.gradient
          (SpectralBarron.toW1p d hs1 (SpectralBarron.truncation d hs2 le_rfl N w)),
          TauCeti.W1p.gradient u⟫_ℝ =
        ⟪SpectralBarron.toL2 d s
            (SpectralBarron.negLaplacian d hs (SpectralBarron.truncation d hs2 le_rfl N w)),
          uVal⟫_ℝ := fun N ↦ by
    rw [truncation_eq_sum_single hs2 N w, map_sum, map_sum,
      sum_inner, map_sum, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_smul, real_inner_smul_left, hsingle k]
  have hlim_l : Tendsto (fun N : ℕ ↦
        ⟪TauCeti.W1p.gradient
            (SpectralBarron.toW1p d hs1 (SpectralBarron.truncation d hs2 le_rfl N w)),
          TauCeti.W1p.gradient u⟫_ℝ)
      atTop
      (𝓝 ⟪TauCeti.W1p.gradient (SpectralBarron.toW1p d hs1 w),
        TauCeti.W1p.gradient u⟫_ℝ) := by
    have hcont : Continuous (fun v : SpectralBarron d (s + 2) ↦
        ⟪TauCeti.W1p.gradient (SpectralBarron.toW1p d hs1 v), TauCeti.W1p.gradient u⟫_ℝ) :=
      ((TauCeti.W1p.gradient.comp (SpectralBarron.toW1p d hs1)).continuous).inner
        continuous_const
    exact (hcont.tendsto w).comp (tendsto_truncation_self hs2 w)
  have hlim_r : Tendsto (fun N : ℕ ↦
        ⟪SpectralBarron.toL2 d s
            (SpectralBarron.negLaplacian d hs (SpectralBarron.truncation d hs2 le_rfl N w)),
          uVal⟫_ℝ)
      atTop
      (𝓝 ⟪SpectralBarron.toL2 d s (SpectralBarron.negLaplacian d hs w), uVal⟫_ℝ) := by
    have hcont : Continuous (fun v : SpectralBarron d (s + 2) ↦
        ⟪SpectralBarron.toL2 d s (SpectralBarron.negLaplacian d hs v), uVal⟫_ℝ) :=
      (((SpectralBarron.toL2 d s).comp (SpectralBarron.negLaplacian d hs)).continuous).inner
        continuous_const
    exact (hcont.tendsto w).comp (tendsto_truncation_self hs2 w)
  exact tendsto_nhds_unique (hlim_l.congr htrunc) hlim_r

end WeakIBP

/-! ### Bessel gradient inequality and Rellich–Kondrachov compactness on $(0, 1)^d$ -/

section RellichKondrachov

private lemma setIntegral_Ioo_zero_one_sin_mul_sin {m n : ℕ} (hn : n ≠ 0) :
    ∫ t in Ioo (0 : ℝ) 1, Real.sin (π * (m : ℝ) * t) * Real.sin (π * (n : ℝ) * t) =
      if m = n then 2⁻¹ else 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hsub : ∫ t in (0 : ℝ)..1, Real.sin (π * (m : ℝ) * t) * Real.sin (π * (n : ℝ) * t) =
      π⁻¹ * ∫ θ in (0 : ℝ)..π, Real.sin ((m : ℝ) * θ) * Real.sin ((n : ℝ) * θ) := by
    let g : ℝ → ℝ := fun θ ↦ Real.sin ((m : ℝ) * θ) * Real.sin ((n : ℝ) * θ)
    have hcomp :=
      intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1) g Real.pi_ne_zero
    simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [g]; congr 2 <;> ring
  rw [hsub]
  have hprod : ∀ θ : ℝ, Real.sin ((m : ℝ) * θ) * Real.sin ((n : ℝ) * θ) =
      2⁻¹ * Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ) -
        2⁻¹ * Real.cos ((((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * θ) := fun θ ↦ by
    push_cast; rw [sub_mul, add_mul]
    linarith [Real.cos_sub ((m : ℝ) * θ) ((n : ℝ) * θ),
      Real.cos_add ((m : ℝ) * θ) ((n : ℝ) * θ)]
  simp_rw [hprod]
  rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    TauCeti.integral_cos_int_mul, TauCeti.integral_cos_int_mul]
  have hsum_ne : (m : ℤ) + (n : ℤ) ≠ 0 := by omega
  by_cases hmn : m = n
  · subst hmn
    simp only [sub_self, ↓reduceIte, hsum_ne, mul_zero, sub_zero]
    field_simp [Real.pi_ne_zero]
  · have hdiff_ne : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
    simp [hmn, hdiff_ne, hsum_ne]

private lemma setIntegral_Ioo_zero_one_cos_mul_cos (m n : ℕ) :
    ∫ t in Ioo (0 : ℝ) 1, Real.cos (π * (m : ℝ) * t) * Real.cos (π * (n : ℝ) * t) =
      if m = n then (if m = 0 then 1 else 2⁻¹) else 0 := by
  have h1 := SpectralBarron.setIntegral_unitOpenCube_cosineMode_mul
    (d := 1) (fun _ ↦ m) (fun _ ↦ n)
  have h2 : ∫ x in SpectralBarron.unitOpenCube 1,
      SpectralBarron.cosineMode (fun _ : Fin 1 ↦ m) x *
        SpectralBarron.cosineMode (fun _ : Fin 1 ↦ n) x =
      ∫ t in Ioo (0 : ℝ) 1, Real.cos (π * (m : ℝ) * t) * Real.cos (π * (n : ℝ) * t) := by
    have hmul : ∀ x : EuclideanSpace ℝ (Fin 1),
        SpectralBarron.cosineMode (fun _ : Fin 1 ↦ m) x *
          SpectralBarron.cosineMode (fun _ : Fin 1 ↦ n) x =
          ∏ i : Fin 1,
            (Real.cos (π * (m : ℝ) * x i) * Real.cos (π * (n : ℝ) * x i)) := fun x ↦ by
      simp [SpectralBarron.cosineMode_apply]
    simp_rw [hmul]
    rw [SpectralBarron.setIntegral_unitOpenCube_prod
        (fun _ t ↦ Real.cos (π * (m : ℝ) * t) * Real.cos (π * (n : ℝ) * t)),
      Fin.prod_univ_one]
  rw [← h2, h1]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte]
    by_cases hm : m = 0
    · subst hm; simp
    · have hfilt : (Finset.univ.filter fun _ : Fin 1 ↦ m ≠ 0).card = 1 := by simp [hm]
      rw [hfilt, pow_one, ite_eq_right hm]
  · have hne : (fun _ : Fin 1 ↦ m) ≠ fun _ : Fin 1 ↦ n := fun h ↦ hmn (congrFun h 0)
    simp [hmn, hne]

/-- Normalized sine-in-coordinate-`i`, cosine-in-other-coordinates mode on $(0, 1)^d$. -/
private def mixedSinCosMode {d : ℕ} (i : Fin d) (k : Fin d → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  SpectralBarron.cosineModeNormFactor k *
    Real.sin (π * (k i : ℝ) * x i) *
      ∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * x j)

private lemma memLp_mixedSinCosMode {d : ℕ} (i : Fin d) (k : Fin d → ℕ) :
    MemLp (mixedSinCosMode i k) 2 (volume.restrict (SpectralBarron.unitOpenCube d)) := by
  refine MemLp.of_bound (by unfold mixedSinCosMode; fun_prop)
    (SpectralBarron.cosineModeNormFactor k) (Eventually.of_forall fun x ↦ ?_)
  unfold mixedSinCosMode
  rw [Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (SpectralBarron.cosineModeNormFactor_pos k), Finset.abs_prod]
  have hp : ∏ j ∈ Finset.univ.erase i, |Real.cos (π * (k j : ℝ) * x j)| ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun _ _ ↦ Real.abs_cos_le_one _
  have h1 : SpectralBarron.cosineModeNormFactor k * |Real.sin (π * (k i : ℝ) * x i)| ≤
      SpectralBarron.cosineModeNormFactor k :=
    mul_le_of_le_one_right (SpectralBarron.cosineModeNormFactor_pos k).le (Real.abs_sin_le_one _)
  exact (mul_le_of_le_one_right
    (mul_nonneg (SpectralBarron.cosineModeNormFactor_pos k).le (abs_nonneg _)) hp).trans h1

private def mixedSinCosModeLp {d : ℕ} (i : Fin d) (k : Fin d → ℕ) : L2Cube d :=
  (memLp_mixedSinCosMode i k).toLp (mixedSinCosMode i k)

private lemma orthonormal_mixedSinCosModeLp {d : ℕ} (i : Fin d) :
    Orthonormal ℝ (fun k : {k : Fin d → ℕ // k i ≠ 0} ↦ mixedSinCosModeLp i k.val) := by
  rw [orthonormal_iff_ite]
  intro k m
  rw [L2.inner_def]
  have hcongr : ∫ x in SpectralBarron.unitOpenCube d,
        ⟪mixedSinCosModeLp i k.val x, mixedSinCosModeLp i m.val x⟫_ℝ =
      ∫ x in SpectralBarron.unitOpenCube d,
        mixedSinCosMode i k.val x * mixedSinCosMode i m.val x := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_mixedSinCosMode i k.val).coeFn_toLp,
      (memLp_mixedSinCosMode i m.val).coeFn_toLp] with x hx1 hx2
    unfold mixedSinCosModeLp
    rw [RCLike.inner_apply, conj_trivial, hx1, hx2, mul_comm]
  rw [hcongr]
  let f : Fin d → ℝ → ℝ := fun j t ↦
    ((if k.val j = 0 then (1 : ℝ) else Real.sqrt 2) *
      (if m.val j = 0 then (1 : ℝ) else Real.sqrt 2)) *
    (if j = i then Real.sin (π * (k.val j : ℝ) * t) * Real.sin (π * (m.val j : ℝ) * t)
      else Real.cos (π * (k.val j : ℝ) * t) * Real.cos (π * (m.val j : ℝ) * t))
  have hprod : ∀ x : EuclideanSpace ℝ (Fin d),
      mixedSinCosMode i k.val x * mixedSinCosMode i m.val x = ∏ j : Fin d, f j (x j) := fun x ↦ by
    unfold mixedSinCosMode
    dsimp only [f]
    rw [SpectralBarron.cosineModeNormFactor_eq_prod, SpectralBarron.cosineModeNormFactor_eq_prod,
      Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have hsplit1 := (Finset.mul_prod_erase Finset.univ
      (fun j : Fin d ↦ if j = i then
          Real.sin (π * (k.val j : ℝ) * x j) * Real.sin (π * (m.val j : ℝ) * x j)
        else Real.cos (π * (k.val j : ℝ) * x j) * Real.cos (π * (m.val j : ℝ) * x j))
      (Finset.mem_univ i)).symm
    rw [hsplit1, ite_eq_left rfl]
    have herase : ∏ j ∈ Finset.univ.erase i,
        (if j = i then Real.sin (π * (k.val j : ℝ) * x j) * Real.sin (π * (m.val j : ℝ) * x j)
          else Real.cos (π * (k.val j : ℝ) * x j) * Real.cos (π * (m.val j : ℝ) * x j)) =
        (∏ j ∈ Finset.univ.erase i, Real.cos (π * (k.val j : ℝ) * x j)) *
          (∏ j ∈ Finset.univ.erase i, Real.cos (π * (m.val j : ℝ) * x j)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j hj ↦ ite_eq_right (Finset.ne_of_mem_erase hj)
    rw [herase]; ring
  simp_rw [hprod]
  rw [SpectralBarron.setIntegral_unitOpenCube_prod f]
  have hcoord : ∀ j : Fin d,
      ∫ t in Ioo (0 : ℝ) 1, f j t = if k.val j = m.val j then 1 else 0 := fun j ↦ by
    dsimp only [f]
    rw [integral_const_mul]
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, k.property, m.property, Real.mul_self_sqrt zero_le_two]
      rw [setIntegral_Ioo_zero_one_sin_mul_sin m.property]
      split_ifs <;> norm_num
    · simp only [ite_eq_right hji, setIntegral_Ioo_zero_one_cos_mul_cos]
      by_cases hkm : k.val j = m.val j
      · rw [hkm, ite_eq_left rfl, ite_eq_left rfl]
        by_cases hm0 : m.val j = 0
        · simp [hm0]
        · simp [hm0, Real.mul_self_sqrt zero_le_two]
      · simp [hkm]
  simp_rw [hcoord]
  by_cases hkm : k = m
  · subst hkm; simp
  · rw [ite_eq_right hkm]
    have ⟨j, hj⟩ : ∃ j : Fin d, k.val j ≠ m.val j := by
      by_contra hall; push Not at hall
      exact hkm (Subtype.ext (funext hall))
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

/-- **Bessel gradient inequality for cosine coefficients on $(0, 1)^d$**: for every
$u \in H^1((0, 1)^d)$ and every finite set $F$ of multi-indices,
$$
\sum_{k \in F} \Bigl(\pi^2 \sum_{i=1}^d k_i^2\Bigr)
  \langle u, e_k \rangle_{L^2((0, 1)^d)}^2
\le \|\nabla u\|_{L^2((0, 1)^d)}^2,
$$
where $(e_k)$ is the orthonormal cosine basis `SpectralBarron.cosineHilbertBasis d`. -/
theorem sum_freq_sq_mul_inner_cosineHilbertBasis_sq_le {d : ℕ} (u : H1Cube d)
    (F : Finset (Fin d → ℕ)) :
    ∑ k ∈ F, (π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2) *
        ⟪(TauCeti.W1p.value u : L2Cube d), SpectralBarron.cosineHilbertBasis d k⟫_ℝ ^ 2 ≤
      ‖TauCeti.W1p.gradient u‖ ^ 2 := by
  let uVal : L2Cube d := TauCeti.W1p.value u
  let uGrad : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (SpectralBarron.unitOpenCube d)) :=
    TauCeti.W1p.gradient u
  let gradCoord : Fin d → L2Cube d := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).compLpL 2
      (volume.restrict (SpectralBarron.unitOpenCube d)) uGrad
  have hgradCoord_ae : ∀ i : Fin d,
      ⇑(gradCoord i) =ᵐ[volume.restrict (SpectralBarron.unitOpenCube d)]
        fun x ↦ TauCeti.W1p.gradient u x i :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).coeFn_compLpL uGrad
  have hcoord_le : ∀ i : Fin d,
      ∑ k ∈ F, (π * (k i : ℝ)) ^ 2 *
          ⟪uVal, SpectralBarron.cosineHilbertBasis d k⟫_ℝ ^ 2 ≤
        ‖gradCoord i‖ ^ 2 := fun i ↦ by
    classical
    let Ff : Finset (Fin d → ℕ) := F.filter fun k ↦ k i ≠ 0
    let emb : {k // k ∈ Ff} ↪ {k : Fin d → ℕ // k i ≠ 0} :=
      ⟨fun x ↦ ⟨x.val, (Finset.mem_filter.mp x.property).2⟩,
        fun a b h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
    let Fpos : Finset {k : Fin d → ℕ // k i ≠ 0} := Ff.attach.map emb
    have hbessel :=
      (orthonormal_mixedSinCosModeLp i).sum_inner_products_le (s := Fpos) (gradCoord i)
    have hterm : ∀ k : {k : Fin d → ℕ // k i ≠ 0},
        ‖⟪mixedSinCosModeLp i k.val, gradCoord i⟫_ℝ‖ ^ 2 =
          (π * (k.val i : ℝ)) ^ 2 *
            ⟪uVal, SpectralBarron.cosineHilbertBasis d k.val⟫_ℝ ^ 2 := fun k ↦ by
      have hinner_m : -(π * (k.val i : ℝ)) * ⟪mixedSinCosModeLp i k.val, gradCoord i⟫_ℝ =
          (π * (k.val i : ℝ)) ^ 2 *
            ⟪uVal, SpectralBarron.cosineHilbertBasis d k.val⟫_ℝ := by
        have h1 : -(π * (k.val i : ℝ)) * ⟪mixedSinCosModeLp i k.val, gradCoord i⟫_ℝ =
            SpectralBarron.cosineModeNormFactor k.val *
              ∫ x in SpectralBarron.unitOpenCube d,
                (∇ (SpectralBarron.cosineMode k.val) x i) * (TauCeti.W1p.gradient u x i) := by
          rw [L2.inner_def, ← integral_const_mul, ← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [(memLp_mixedSinCosMode i k.val).coeFn_toLp, hgradCoord_ae i]
            with x hx1 hx2
          unfold mixedSinCosModeLp
          rw [RCLike.inner_apply, conj_trivial, hx1, hx2, SpectralBarron.gradient_cosineMode_apply]
          unfold mixedSinCosMode; ring
        have h2 : ⟪uVal, SpectralBarron.cosineHilbertBasis d k.val⟫_ℝ =
            SpectralBarron.cosineModeNormFactor k.val *
              ∫ x in SpectralBarron.unitOpenCube d,
                SpectralBarron.cosineMode k.val x * TauCeti.W1p.value u x := by
          rw [L2.inner_def, ← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [SpectralBarron.coeFn_cosineHilbertBasis k.val] with x hx
          rw [RCLike.inner_apply, conj_trivial, hx, SpectralBarron.normCosineMode_apply]
          change _ = _ * (SpectralBarron.cosineMode k.val x * uVal x); ring
        rw [h1, h2, setIntegral_gradient_cosineMode_coord_mul u k.val i]; ring
      have hne : (π * (k.val i : ℝ)) ≠ 0 :=
        mul_ne_zero Real.pi_ne_zero (Nat.cast_ne_zero.mpr k.property)
      have heq_inner : -⟪mixedSinCosModeLp i k.val, gradCoord i⟫_ℝ =
          (π * (k.val i : ℝ)) * ⟪uVal, SpectralBarron.cosineHilbertBasis d k.val⟫_ℝ := by
        apply mul_left_cancel₀ hne; linarith
      rw [Real.norm_eq_abs, sq_abs, ← neg_sq, heq_inner, mul_pow]
    have hsum_eq : ∑ k ∈ Fpos, ‖⟪mixedSinCosModeLp i k.val, gradCoord i⟫_ℝ‖ ^ 2 =
        ∑ k ∈ F, (π * (k i : ℝ)) ^ 2 *
          ⟪uVal, SpectralBarron.cosineHilbertBasis d k⟫_ℝ ^ 2 := by
      simp_rw [hterm]
      dsimp only [Fpos]
      rw [Finset.sum_map]
      have hsum_attach :
          ∑ x ∈ Ff.attach,
              (π * ((emb x).val i : ℝ)) ^ 2 *
                ⟪uVal, SpectralBarron.cosineHilbertBasis d (emb x).val⟫_ℝ ^ 2 =
            ∑ k ∈ Ff, (π * (k i : ℝ)) ^ 2 *
              ⟪uVal, SpectralBarron.cosineHilbertBasis d k⟫_ℝ ^ 2 :=
        Finset.sum_attach Ff (fun k ↦
          (π * (k i : ℝ)) ^ 2 * ⟪uVal, SpectralBarron.cosineHilbertBasis d k⟫_ℝ ^ 2)
      rw [hsum_attach]
      have hfilt : ∑ k ∈ Ff, (π * (k i : ℝ)) ^ 2 *
            ⟪uVal, SpectralBarron.cosineHilbertBasis d k⟫_ℝ ^ 2 =
          ∑ k ∈ F, (π * (k i : ℝ)) ^ 2 *
            ⟪uVal, SpectralBarron.cosineHilbertBasis d k⟫_ℝ ^ 2 := by
        refine Finset.sum_subset (Finset.filter_subset _ F) fun k hk hkn ↦ ?_
        have hki : k i = 0 := by
          by_contra hne
          exact hkn (Finset.mem_filter.mpr ⟨hk, hne⟩)
        simp [hki]
      exact hfilt
    simpa only [hsum_eq] using hbessel
  have hsum_grad : ∑ i : Fin d, ‖gradCoord i‖ ^ 2 = ‖TauCeti.W1p.gradient u‖ ^ 2 := by
    change ∑ i : Fin d, ‖gradCoord i‖ ^ 2 = ‖uGrad‖ ^ 2
    simp_rw [← Lp.integral_norm_sq_eq_norm_sq]
    rw [← integral_finsetSum]
    · refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.mpr hgradCoord_ae] with x hx
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hx i]; rfl
    · intro i _
      exact (Lp.memLp (gradCoord i)).norm.integrable_sq
  calc ∑ k ∈ F, (π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2) *
          ⟪uVal, SpectralBarron.cosineHilbertBasis d k⟫_ℝ ^ 2
      = ∑ i : Fin d, ∑ k ∈ F, (π * (k i : ℝ)) ^ 2 *
          ⟪uVal, SpectralBarron.cosineHilbertBasis d k⟫_ℝ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i : Fin d, ‖gradCoord i‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord_le i
    _ = ‖TauCeti.W1p.gradient u‖ ^ 2 := hsum_grad

/-- The Sobolev value embedding $H^1((0, 1)^d) \to L^2((0, 1)^d)$ typed with `H1Cube`/`L2Cube`. -/
private abbrev valueLCube (d : ℕ) : H1Cube d →L[ℝ] L2Cube d :=
  TauCeti.W1p.value (mu := volume) (Omega := SpectralBarron.unitOpenCubeOpens d) (p := 2)

/-- Finite-rank cosine projection on $H^1((0, 1)^d) \to L^2((0, 1)^d)$ onto `freqBox d N`. -/
private def cosineProjL (d N : ℕ) : H1Cube d →L[ℝ] L2Cube d :=
  ∑ k ∈ SpectralBarron.freqBox d N,
    ((innerSL ℝ (SpectralBarron.cosineHilbertBasis d k)).comp
      (valueLCube d)).smulRight (SpectralBarron.cosineHilbertBasis d k)

private lemma cosineProjL_apply (d N : ℕ) (u : H1Cube d) :
    cosineProjL d N u =
      ∑ k ∈ SpectralBarron.freqBox d N,
        ⟪SpectralBarron.cosineHilbertBasis d k, (TauCeti.W1p.value u : L2Cube d)⟫_ℝ •
          SpectralBarron.cosineHilbertBasis d k := by
  unfold cosineProjL
  rw [sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rfl

private lemma isCompactOperator_cosineProjL (d N : ℕ) :
    IsCompactOperator (cosineProjL d N) := by
  have hfr : (cosineProjL d N : H1Cube d →ₗ[ℝ] L2Cube d).HasFiniteRange := by
    let e := SpectralBarron.cosineHilbertBasis d
    let S : Set (L2Cube d) := (fun k ↦ e k) '' (SpectralBarron.freqBox d N : Set (Fin d → ℕ))
    have hle : LinearMap.range (cosineProjL d N : H1Cube d →ₗ[ℝ] L2Cube d) ≤
        Submodule.span ℝ S := by
      rintro _ ⟨u, rfl⟩
      change cosineProjL d N u ∈ Submodule.span ℝ S
      rw [cosineProjL_apply]
      refine Submodule.sum_mem _ fun k hk ↦ ?_
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, Finset.mem_coe.mpr hk, rfl⟩)
    have hfin : FiniteDimensional ℝ (Submodule.span ℝ S) :=
      FiniteDimensional.span_of_finite ℝ ((Finset.finite_toSet _).image _)
    have : FiniteDimensional ℝ
        (LinearMap.range (cosineProjL d N : H1Cube d →ₗ[ℝ] L2Cube d)) :=
      Submodule.finiteDimensional_of_le hle
    rw [LinearMap.hasFiniteRange_iff_range, ← Module.Finite.iff_fg]
    infer_instance
  exact hfr.isCompactOperator

private lemma inner_cosineHilbertBasis_sub_cosineProjL (d N : ℕ) (u : H1Cube d)
    (k : Fin d → ℕ) :
    ⟪SpectralBarron.cosineHilbertBasis d k, (valueLCube d - cosineProjL d N) u⟫_ℝ =
      if k ∈ SpectralBarron.freqBox d N then 0
      else ⟪SpectralBarron.cosineHilbertBasis d k, (TauCeti.W1p.value u : L2Cube d)⟫_ℝ := by
  let e := SpectralBarron.cosineHilbertBasis d
  let uVal : L2Cube d := TauCeti.W1p.value u
  rw [sub_apply, cosineProjL_apply, inner_sub_right, inner_sum]
  have hval : valueLCube d u = uVal := rfl
  rw [hval]
  have hterm : ∀ m ∈ SpectralBarron.freqBox d N,
      ⟪e k, ⟪e m, uVal⟫_ℝ • e m⟫_ℝ = if k = m then ⟪e k, uVal⟫_ℝ else 0 :=
    fun m _ ↦ by
      rw [inner_smul_right, (orthonormal_iff_ite.mp e.orthonormal) k m]
      split_ifs with hkm
      · subst hkm; ring
      · ring
  rw [Finset.sum_congr rfl hterm]
  by_cases hk : k ∈ SpectralBarron.freqBox d N
  · rw [ite_eq_left hk, Finset.sum_eq_single k (fun m _ hmk ↦ ite_eq_right (Ne.symm hmk))
      (fun h ↦ (h hk).elim), ite_eq_left rfl, sub_self]
  · rw [ite_eq_right hk,
      Finset.sum_eq_zero fun m hm ↦ ite_eq_right (fun (h : k = m) ↦ hk (h ▸ hm)), sub_zero]

private lemma opNorm_valueL_sub_cosineProjL_le (d N : ℕ) :
    ‖valueLCube d - cosineProjL d N‖ ≤ (π * ((N : ℝ) + 1))⁻¹ := by
  let e := SpectralBarron.cosineHilbertBasis d
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  let uVal : L2Cube d := TauCeti.W1p.value u
  let diff : L2Cube d := (valueLCube d - cosineProjL d N) u
  have hdiff_sq : ‖diff‖ ^ 2 ≤ ((π * ((N : ℝ) + 1))⁻¹ * ‖u‖) ^ 2 := by
    have hparseval :
        HasSum (fun k : Fin d → ℕ ↦ ⟪e k, diff⟫_ℝ ^ 2) (‖diff‖ ^ 2) := by
      have h := e.hasSum_inner_mul_inner diff diff
      rw [real_inner_self_eq_norm_sq] at h
      refine h.congr_fun fun k ↦ ?_
      rw [real_inner_comm diff (e k), sq]
    have hle_sum : ∀ F : Finset (Fin d → ℕ),
        ∑ k ∈ F, ⟪e k, diff⟫_ℝ ^ 2 ≤ ((π * ((N : ℝ) + 1))⁻¹ * ‖u‖) ^ 2 :=
      fun F ↦ by
        have hpos_den : 0 < (π * ((N : ℝ) + 1)) ^ 2 := by positivity
        have hmul_le :
            (π * ((N : ℝ) + 1)) ^ 2 * ∑ k ∈ F, ⟪e k, diff⟫_ℝ ^ 2 ≤
              ‖TauCeti.W1p.gradient u‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine (Finset.sum_le_sum fun k _ ↦ ?_).trans
            (sum_freq_sq_mul_inner_cosineHilbertBasis_sq_le u F)
          have hinner : ⟪e k, diff⟫_ℝ =
              if k ∈ SpectralBarron.freqBox d N then 0 else ⟪uVal, e k⟫_ℝ := by
            rw [inner_cosineHilbertBasis_sub_cosineProjL d N u k]
            split_ifs
            · rfl
            · exact real_inner_comm uVal (e k)
          rw [hinner]
          by_cases hk : k ∈ SpectralBarron.freqBox d N
          · rw [ite_eq_left hk, zero_pow two_ne_zero, mul_zero]; positivity
          · rw [ite_eq_right hk]
            have hk_ge : ((N : ℝ) + 1) ^ 2 ≤ ∑ i : Fin d, (k i : ℝ) ^ 2 := by
              rw [SpectralBarron.mem_freqBox_iff] at hk
              push Not at hk
              obtain ⟨i, hi⟩ := hk
              have h1 : (N : ℝ) + 1 ≤ (k i : ℝ) := by exact_mod_cast hi
              have h2 : ((N : ℝ) + 1) ^ 2 ≤ (k i : ℝ) ^ 2 := by nlinarith
              exact h2.trans (Finset.single_le_sum (f := fun j : Fin d ↦ (k j : ℝ) ^ 2)
                (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
            have hcoeff :
                (π * ((N : ℝ) + 1)) ^ 2 ≤ π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2 := by
              rw [mul_pow]; exact mul_le_mul_of_nonneg_left hk_ge (sq_nonneg π)
            exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
        have hgrad_le : ‖TauCeti.W1p.gradient u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
          have h := TauCeti.W1p.norm_gradient_le u
          nlinarith [norm_nonneg (TauCeti.W1p.gradient u), norm_nonneg u]
        have hstep :
            (π * ((N : ℝ) + 1)) ^ 2 * ∑ k ∈ F, ⟪e k, diff⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2 :=
          hmul_le.trans hgrad_le
        rw [mul_pow, inv_pow, ← div_eq_inv_mul, le_div_iff₀' hpos_den]
        exact hstep
    have htsum_le : ∑' k : Fin d → ℕ, ⟪e k, diff⟫_ℝ ^ 2 ≤
        ((π * ((N : ℝ) + 1))⁻¹ * ‖u‖) ^ 2 :=
      hparseval.summable.tsum_le_of_sum_le hle_sum
    rwa [hparseval.tsum_eq] at htsum_le
  nlinarith [norm_nonneg diff,
    mul_nonneg (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ π * ((N : ℝ) + 1)))
      (norm_nonneg u)]

/-- **Rellich–Kondrachov compactness on the unit cube $(0, 1)^d$**: for every dimension
$d \in \mathbb{N}$, the Sobolev value embedding `W1p.value : H1Cube d →L[ℝ] L2Cube d` is a
compact operator. -/
theorem isCompactOperator_valueL_unitOpenCube (d : ℕ) :
    IsCompactOperator
      (TauCeti.W1p.value (mu := volume) (Omega := SpectralBarron.unitOpenCubeOpens d)
        (p := 2)) := by
  have htend : Tendsto (cosineProjL d) atTop (𝓝 (valueLCube d)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun N : ℕ ↦ (π * ((N : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop Real.pi_pos)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hlim
    rw [norm_sub_rev]
    exact opNorm_valueL_sub_cosineProjL_le d N
  exact isCompactOperator_of_tendsto htend (Eventually.of_forall (isCompactOperator_cosineProjL d))

/-- The Sobolev value map `W1p.value : H1Cube d →L[ℝ] L2Cube d` has dense range in
$L^2((0, 1)^d)$. -/
theorem denseRange_valueL_unitOpenCube (d : ℕ) :
    DenseRange
      (TauCeti.W1p.value (mu := volume) (Omega := SpectralBarron.unitOpenCubeOpens d)
        (p := 2)) := by
  refine (SpectralBarron.dense_range_toL2 d 1).mono ?_
  rintro _ ⟨w, rfl⟩
  exact ⟨SpectralBarron.toW1p d le_rfl w, SpectralBarron.value_toW1p le_rfl w⟩

/-- The Sobolev value map `W1p.value : H1Cube d →L[ℝ] L2Cube d` is nonzero (witnessed by the
constant function $1$). -/
theorem valueL_unitOpenCube_ne_zero (d : ℕ) :
    TauCeti.W1p.value (mu := volume) (Omega := SpectralBarron.unitOpenCubeOpens d)
      (p := 2) ≠ 0 := by
  intro h0
  have h1 : TauCeti.W1p.value
      (TauCeti.W1p.const (mu := volume) (Omega := SpectralBarron.unitOpenCubeOpens d) (p := 2) 1) =
      0 := by
    have h := DFunLike.congr_fun h0
      (TauCeti.W1p.const (mu := volume) (Omega := SpectralBarron.unitOpenCubeOpens d) (p := 2) 1)
    rw [zero_apply] at h
    exact h
  rw [TauCeti.W1p.value_const] at h1
  have hnorm := congrArg norm h1
  rw [norm_zero, Lp.norm_const] at hnorm
  · simp [Measure.real] at hnorm
  · norm_num

end RellichKondrachov

end TauCeti.PDE
