module

public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
public import TauCeti.Analysis.Fourier.L2Multiplier.DilationLimit
public import TauCeti.Analysis.Fourier.L2Multiplier.L1
public import TauCeti.Analysis.Fourier.L2Multiplier.Operator
public import TauCeti.Analysis.Fourier.L2Multiplier.SquareIntegrableSymbol

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.LittlewoodPaley
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.LittlewoodPaley
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.MihlinHormander
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Intertwining, Half-Line Projections, and 1D Homogeneous Littlewood–Paley

This module develops the one-dimensional Fourier multiplier primitives used for the product
Littlewood–Paley and Marcinkiewicz multiplier theorems:

1. **Structural intertwining of `Lp.fourierMultiplierCLM`**: commutation with continuous linear
   maps `L.compLpL` and orthogonal changes of coordinates `LinearIsometryEquiv`.
2. **One-dimensional half-line projections**: $L^p$ boundedness of the Riesz projection
   $\mathbf{1}_{(0, \infty)}$ via the Mihlin–Hörmander theorem on $\mathbb{R}$, and its uniform
   $\ell^2$-valued extension to arbitrary finite families of shifted half-line projections
   $\{\mathbf{1}_{(t_i, \infty)}\}_{i \in s}$ on $L^p(\mathbb{R}; F)$.
3. **One-dimensional homogeneous Littlewood–Paley inequalities**: forward and reverse square
   function bounds for the homogeneous dyadic partition $\psi_j(\xi) = \varphi(2^{-j}\xi) -
   \varphi(2^{1-j}\xi)$ ($j \in \mathbb{Z}$), derived from TauCeti's inhomogeneous theorem by
   dilation + monotone convergence (forward) and banded duality (reverse).
-/

public section

noncomputable section

open scoped ContDiff ENNReal FourierTransform InnerProductSpace NNReal SchwartzMap Topology
open ContinuousLinearMap Filter FourierTransform MeasureTheory Metric Module

namespace TauCeti.PDE

/-! ### Structural Intertwining of `Lp.fourierMultiplierCLM` -/

section Intertwining

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

private theorem fourier_compLpL (L : F →L[ℂ] G) (f : Lp F 2 (volume : Measure E)) :
    𝓕 (L.compLpL 2 volume f) = L.compLpL 2 volume (𝓕 f) := by
  have hcont1 : Continuous fun u : Lp F 2 (volume : Measure E) ↦ 𝓕 (L.compLpL 2 volume u) :=
    (Lp.fourierTransformₗᵢ E G).continuous.comp (L.compLpL 2 volume).continuous
  have hcont2 : Continuous fun u : Lp F 2 (volume : Measure E) ↦ L.compLpL 2 volume (𝓕 u) :=
    (L.compLpL 2 volume).continuous.comp (Lp.fourierTransformₗᵢ E F).continuous
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (E := E) (F := F) (p := 2) (μ := volume) ENNReal.ofNat_ne_top)
    f (isClosed_eq hcont1 hcont2) fun φ ↦ ?_
  change 𝓕 (L.compLpL 2 volume (φ.toLp 2 (volume : Measure E))) =
    L.compLpL 2 volume (𝓕 (φ.toLp 2 (volume : Measure E)))
  have hpost : L.compLpL 2 volume (φ.toLp 2 (volume : Measure E)) =
      (SchwartzMap.postcompCLM L φ).toLp 2 (volume : Measure E) := by
    apply Lp.ext
    filter_upwards [L.coeFn_compLpL (φ.toLp 2 (volume : Measure E)),
      φ.coeFn_toLp (p := 2) two_ne_zero (volume : Measure E),
      (SchwartzMap.postcompCLM L φ).coeFn_toLp (p := 2) two_ne_zero (volume : Measure E)]
      with x h1 h2 h3
    rw [h1, h2, h3]
    rfl
  rw [hpost, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [
    (𝓕 (SchwartzMap.postcompCLM L φ)).coeFn_toLp (p := 2) two_ne_zero (volume : Measure E),
    L.coeFn_compLpL ((𝓕 φ).toLp 2 (volume : Measure E)),
    (𝓕 φ).coeFn_toLp (p := 2) two_ne_zero (volume : Measure E)] with ξ h1 h2 h3
  rw [h1, h2, h3]
  have hneg := SchwartzMap.fourierInv_postcompCLM_apply L φ (-ξ)
  simpa only [SchwartzMap.fourierInv_apply_eq_fourier_neg, neg_neg] using hneg

/-- Every continuous complex-linear map between complex Hilbert spaces commutes with `L²` Fourier
multipliers. -/
theorem compLpL_kyedMultiplierCLM_fn (L : F →L[ℂ] G) (m : Lp ℂ ∞ (volume : Measure E))
    (f : Lp F 2 (volume : Measure E)) :
    L.compLpL 2 volume (Lp.fourierMultiplierCLM F m f) =
      Lp.fourierMultiplierCLM G m (L.compLpL 2 volume f) := by
  refine (Lp.fourierTransformₗᵢ E G).injective ?_
  change 𝓕 (L.compLpL 2 volume (Lp.fourierMultiplierCLM F m f)) =
    𝓕 (Lp.fourierMultiplierCLM G m (L.compLpL 2 volume f))
  rw [fourier_compLpL, Lp.fourier_fourierMultiplierCLM, Lp.fourier_fourierMultiplierCLM,
    fourier_compLpL]
  apply Lp.ext
  filter_upwards [L.coeFn_compLpL (m • 𝓕 f : Lp F 2 (volume : Measure E)),
    Lp.coeFn_lpSMul (r := 2) m (𝓕 f),
    Lp.coeFn_lpSMul (r := 2) m (L.compLpL 2 volume (𝓕 f)),
    L.coeFn_compLpL (𝓕 f)] with ξ h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply', map_smul, h3, Pi.smul_apply', h4]

private theorem fourier_compMeasurePreserving_linearIsometryEquiv (A : E ≃ₗᵢ[ℝ] E)
    (f : Lp F 2 (volume : Measure E)) :
    𝓕 (Lp.compMeasurePreserving A A.measurePreserving f) =
      Lp.compMeasurePreserving A A.measurePreserving (𝓕 f) := by
  have hcont1 : Continuous fun u : Lp F 2 (volume : Measure E) ↦
      𝓕 (Lp.compMeasurePreserving A A.measurePreserving u) :=
    (Lp.fourierTransformₗᵢ E F).continuous.comp
      (Lp.compMeasurePreservingₗᵢ ℂ A A.measurePreserving).continuous
  have hcont2 : Continuous fun u : Lp F 2 (volume : Measure E) ↦
      Lp.compMeasurePreserving A A.measurePreserving (𝓕 u) :=
    (Lp.compMeasurePreservingₗᵢ ℂ A A.measurePreserving).continuous.comp
      (Lp.fourierTransformₗᵢ E F).continuous
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (E := E) (F := F) (p := 2) (μ := volume) ENNReal.ofNat_ne_top)
    f (isClosed_eq hcont1 hcont2) fun φ ↦ ?_
  change 𝓕 (Lp.compMeasurePreserving A A.measurePreserving (φ.toLp 2 (volume : Measure E))) =
    Lp.compMeasurePreserving A A.measurePreserving (𝓕 (φ.toLp 2 (volume : Measure E)))
  have hint : Integrable (fun x ↦ φ (A x)) volume :=
    (A.measurePreserving.integrable_comp_emb
      A.toHomeomorph.isClosedEmbedding.measurableEmbedding).2 φ.integrable
  have h2 : MemLp (fun x ↦ φ (A x)) 2 volume :=
    (φ.memLp 2 two_ne_zero volume).comp_measurePreserving A.measurePreserving
  have hcomp : Lp.compMeasurePreserving A A.measurePreserving (φ.toLp 2 (volume : Measure E)) =
      h2.toLp (fun x ↦ φ (A x)) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (φ.toLp 2 (volume : Measure E))
        A.measurePreserving,
      A.measurePreserving.quasiMeasurePreserving.ae_eq_comp
        (φ.coeFn_toLp (p := 2) two_ne_zero (volume : Measure E)),
      h2.coeFn_toLp] with x h1 h2' h3
    rw [h1, h2', h3]; rfl
  rw [hcomp, SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [hint.coeFn_fourier_toLp h2,
    Lp.coeFn_compMeasurePreserving ((𝓕 φ).toLp 2 (volume : Measure E)) A.measurePreserving,
    A.measurePreserving.quasiMeasurePreserving.ae_eq_comp
      ((𝓕 φ).coeFn_toLp (p := 2) two_ne_zero (volume : Measure E))] with ξ h1 h2' h3
  rw [h1, h2', h3]
  change 𝓕 ((φ : E → F) ∘ A) ξ = 𝓕 (φ : E → F) (A ξ)
  exact Real.fourier_comp_linearIsometry A (φ : E → F) ξ

/-- Orthogonal coordinate changes conjugate `L²` Fourier multipliers by precomposing the symbol. -/
theorem compMeasurePreserving_fourierMultiplierCLM (A : E ≃ₗᵢ[ℝ] E)
    (m : Lp ℂ ∞ (volume : Measure E)) (f : Lp F 2 (volume : Measure E)) :
    Lp.compMeasurePreserving A A.measurePreserving (Lp.fourierMultiplierCLM F m f) =
      Lp.fourierMultiplierCLM F (Lp.compMeasurePreserving A A.measurePreserving m)
        (Lp.compMeasurePreserving A A.measurePreserving f) := by
  refine (Lp.fourierTransformₗᵢ E F).injective ?_
  change 𝓕 (Lp.compMeasurePreserving A A.measurePreserving (Lp.fourierMultiplierCLM F m f)) =
    𝓕 (Lp.fourierMultiplierCLM F (Lp.compMeasurePreserving A A.measurePreserving m)
      (Lp.compMeasurePreserving A A.measurePreserving f))
  rw [fourier_compMeasurePreserving_linearIsometryEquiv, Lp.fourier_fourierMultiplierCLM,
    Lp.fourier_fourierMultiplierCLM, fourier_compMeasurePreserving_linearIsometryEquiv]
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (m • 𝓕 f : Lp F 2 (volume : Measure E))
      A.measurePreserving,
    A.measurePreserving.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_lpSMul (r := 2) m (𝓕 f)),
    Lp.coeFn_lpSMul (r := 2) (Lp.compMeasurePreserving A A.measurePreserving m)
      (Lp.compMeasurePreserving A A.measurePreserving (𝓕 f)),
    Lp.coeFn_compMeasurePreserving m A.measurePreserving,
    Lp.coeFn_compMeasurePreserving (𝓕 f) A.measurePreserving] with ξ h1 h2 h3 h4 h5
  rw [h1, h2, h3, Function.comp_apply, Pi.smul_apply', Pi.smul_apply', h4, h5]
  rfl

end Intertwining

/-! ### One-Dimensional Half-Line Projections -/

section HalfLine1D

/-- Indicator symbol $\mathbf{1}_{(t, \infty)}$ on $\mathbb{R}$. -/
def halfLineIndicator (t : ℝ) : ℝ → ℂ :=
  Set.indicator (Set.Ioi t) fun _ ↦ (1 : ℂ)

lemma halfLineIndicator_apply (t ξ : ℝ) :
    halfLineIndicator t ξ = if t < ξ then 1 else 0 := by
  simp [halfLineIndicator, Set.indicator_apply]

lemma memLp_halfLineIndicator (t : ℝ) : MemLp (halfLineIndicator t) ∞ (volume : Measure ℝ) :=
  memLp_top_of_bound (measurable_const.indicator measurableSet_Ioi).aestronglyMeasurable 1 <|
    Eventually.of_forall fun ξ ↦ by
      rw [halfLineIndicator_apply]
      split_ifs <;> simp

/-- The half-line indicator symbol $\mathbf{1}_{(t, \infty)}$ as an element of
$L^\infty(\mathbb{R})$. -/
def halfLineLp (t : ℝ) : Lp ℂ ∞ (volume : Measure ℝ) :=
  (memLp_halfLineIndicator t).toLp (halfLineIndicator t)

lemma coeFn_halfLineLp (t : ℝ) :
    (halfLineLp t : ℝ → ℂ) =ᵐ[volume] halfLineIndicator t :=
  (memLp_halfLineIndicator t).coeFn_toLp

private lemma contDiffAt_halfLineIndicator_zero {ξ : ℝ} (hξ : ξ ≠ 0) :
    ContDiffAt ℝ ∞ (halfLineIndicator 0) ξ := by
  rcases lt_or_gt_of_ne hξ with hlt | hgt
  · refine contDiffAt_const (c := (0 : ℂ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hlt] with y hy
    simp [halfLineIndicator_apply, (Set.mem_Iio.1 hy).le]
  · refine contDiffAt_const (c := (1 : ℂ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hgt] with y hy
    simp [halfLineIndicator_apply, Set.mem_Ioi.1 hy]

private lemma iteratedFDeriv_halfLineIndicator_zero_of_pos {k : ℕ} (hk : 0 < k) {ξ : ℝ}
    (hξ : ξ ≠ 0) : iteratedFDeriv ℝ k (halfLineIndicator 0) ξ = 0 := by
  rw [← iteratedFDerivWithin_univ]
  rcases lt_or_gt_of_ne hξ with hlt | hgt
  · have heq : halfLineIndicator 0 =ᶠ[𝓝 ξ] fun _ : ℝ ↦ (0 : ℂ) := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with y hy
      simp [halfLineIndicator_apply, (Set.mem_Iio.1 hy).le]
    rw [(heq.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq heq.self_of_nhds k,
      iteratedFDerivWithin_univ, iteratedFDeriv_const_of_ne hk.ne', Pi.zero_apply]
  · have heq : halfLineIndicator 0 =ᶠ[𝓝 ξ] fun _ : ℝ ↦ (1 : ℂ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with y hy
      simp [halfLineIndicator_apply, Set.mem_Ioi.1 hy]
    rw [(heq.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq heq.self_of_nhds k,
      iteratedFDerivWithin_univ, iteratedFDeriv_const_of_ne hk.ne', Pi.zero_apply]

/-- The one-dimensional Riesz projection $\mathbf{1}_{(0, \infty)}$ is bounded on
$L^p(\mathbb{R}; F)$ for every $1 < p < \infty$ and every complex Hilbert space $F$. -/
theorem exists_eLpNorm_halfLine_zero_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ f : Lp F 2 (volume : Measure ℝ),
      eLpNorm (Lp.fourierMultiplierCLM F (halfLineLp 0) f) p volume ≤ C * eLpNorm f p volume := by
  have hN : finrank ℝ ℝ < 2 * 1 := by simp
  obtain ⟨C, hC⟩ := TauCeti.exists_eLpNorm_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le
    (V := ℝ) (F := F) hN hp hp_top
  refine ⟨C, fun f ↦ ?_⟩
  have hsm : ContDiffOn ℝ ∞ (halfLineIndicator 0) {0}ᶜ :=
    fun ξ hξ ↦ (contDiffAt_halfLineIndicator_zero hξ).contDiffWithinAt
  have hmA : ∀ k ≤ 1, ∀ ξ ≠ (0 : ℝ),
      ‖iteratedFDeriv ℝ k (halfLineIndicator 0) ξ‖ ≤ (1 : ℝ≥0) / ‖ξ‖ ^ k := by
    intro k _ ξ hξ
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [iteratedFDeriv_zero_eq_comp, pow_zero, div_one, NNReal.coe_one,
        Function.comp_apply, LinearIsometryEquiv.norm_map, halfLineIndicator_apply]
      split_ifs <;> simp
    · rw [iteratedFDeriv_halfLineIndicator_zero_of_pos hk hξ, norm_zero]
      positivity
  simpa using hC (hsm.of_le (by simp)) hmA (halfLineLp 0) (coeFn_halfLineLp 0) f

private lemma continuous_coe_fourierChar_mul (t : ℝ) :
    Continuous fun x : ℝ ↦ ((𝐞 (x * t) : Circle) : ℂ) := by
  have h : Continuous fun x : ℝ ↦ 𝐞 (x * t) • (1 : ℂ) :=
    (Real.continuous_fourierChar.comp (continuous_id.mul continuous_const)).smul continuous_const
  simpa only [Circle.smul_def, smul_eq_mul, mul_one] using h

private def charLp (t : ℝ) : Lp ℂ ∞ (volume : Measure ℝ) :=
  (memLp_top_of_bound (continuous_coe_fourierChar_mul t).aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by simp)).toLp (fun x : ℝ ↦ ((𝐞 (x * t) : Circle) : ℂ))

private lemma coeFn_charLp (t : ℝ) :
    (charLp t : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ ((𝐞 (x * t) : Circle) : ℂ) :=
  MemLp.coeFn_toLp _

private def modulateLp {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (t : ℝ) :
    Lp F 2 (volume : Measure ℝ) →L[ℂ] Lp F 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ charLp t • f
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [Lp.coeFn_lpSMul (r := 2) (charLp t) (f + g),
          Lp.coeFn_add f g, Lp.coeFn_add (charLp t • f) (charLp t • g),
          Lp.coeFn_lpSMul (r := 2) (charLp t) f,
          Lp.coeFn_lpSMul (r := 2) (charLp t) g] with x h1 h2 h3 h4 h5
        rw [h1, Pi.smul_apply', h2, Pi.add_apply, h3, Pi.add_apply, h4, h5, Pi.smul_apply',
          Pi.smul_apply', smul_add]
      map_smul' := fun c f ↦ by
        dsimp only [RingHom.id_apply]
        apply Lp.ext
        filter_upwards [Lp.coeFn_lpSMul (r := 2) (charLp t) (c • f),
          Lp.coeFn_smul c f, Lp.coeFn_smul c (charLp t • f),
          Lp.coeFn_lpSMul (r := 2) (charLp t) f] with x h1 h2 h3 h4
        rw [h1, Pi.smul_apply', h2, Pi.smul_apply, h3, Pi.smul_apply, h4, Pi.smul_apply',
          smul_comm] }
    ‖charLp t‖ (fun f ↦ Lp.norm_smul_le (charLp t) f)

private lemma coeFn_modulateLp {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (t : ℝ) (f : Lp F 2 (volume : Measure ℝ)) :
    (modulateLp t f : ℝ → F) =ᵐ[volume]
      fun x ↦ ((𝐞 (x * t) : Circle) : ℂ) • f x := by
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (charLp t) f, coeFn_charLp t] with x h1 h2
  change ((charLp t • f : Lp F 2 (volume : Measure ℝ)) : ℝ → F) x = _
  rw [h1, Pi.smul_apply', h2]

private lemma fourier_modulateLp {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (t : ℝ) (f : Lp F 2 (volume : Measure ℝ)) :
    𝓕 (modulateLp t f) =
      Lp.compMeasurePreserving (fun ξ : ℝ ↦ ξ - t)
        (measurePreserving_sub_right volume t) (𝓕 f) := by
  have hcont1 : Continuous fun u : Lp F 2 (volume : Measure ℝ) ↦ 𝓕 (modulateLp t u) :=
    (Lp.fourierTransformₗᵢ ℝ F).continuous.comp (modulateLp t).continuous
  have hcont2 : Continuous fun u : Lp F 2 (volume : Measure ℝ) ↦
      Lp.compMeasurePreserving (fun ξ : ℝ ↦ ξ - t)
        (measurePreserving_sub_right volume t) (𝓕 u) :=
    (Lp.compMeasurePreservingₗᵢ ℂ (fun ξ : ℝ ↦ ξ - t)
      (measurePreserving_sub_right volume t)).continuous.comp
      (Lp.fourierTransformₗᵢ ℝ F).continuous
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := F) (p := 2) (μ := volume)
      ENNReal.ofNat_ne_top)
    f (isClosed_eq hcont1 hcont2) fun φ ↦ ?_
  change 𝓕 (modulateLp t (φ.toLp 2 (volume : Measure ℝ))) =
    Lp.compMeasurePreserving (fun ξ : ℝ ↦ ξ - t) (measurePreserving_sub_right volume t)
      (𝓕 (φ.toLp 2 (volume : Measure ℝ)))
  have hmeas :
      AEStronglyMeasurable (fun x : ℝ ↦ ((𝐞 (x * t) : Circle) : ℂ) • φ x) volume :=
    ((continuous_coe_fourierChar_mul t).smul φ.continuous).aestronglyMeasurable
  have hint : Integrable (fun x : ℝ ↦ ((𝐞 (x * t) : Circle) : ℂ) • φ x) volume :=
    φ.integrable.norm.mono' hmeas (Eventually.of_forall fun x ↦ by
      rw [norm_smul, Circle.norm_coe, one_mul])
  have h2 : MemLp (fun x : ℝ ↦ ((𝐞 (x * t) : Circle) : ℂ) • φ x) 2 volume :=
    (φ.memLp 2 two_ne_zero volume).norm.mono' hmeas (Eventually.of_forall fun x ↦ by
      rw [norm_smul, Circle.norm_coe, one_mul])
  have hmod : modulateLp t (φ.toLp 2 (volume : Measure ℝ)) =
      h2.toLp (fun x : ℝ ↦ ((𝐞 (x * t) : Circle) : ℂ) • φ x) := by
    apply Lp.ext
    filter_upwards [coeFn_modulateLp t (φ.toLp 2 (volume : Measure ℝ)),
      φ.coeFn_toLp (p := 2) two_ne_zero (volume : Measure ℝ), h2.coeFn_toLp] with x h1 h2' h3
    rw [h1, h2', h3]
  rw [hmod, SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [hint.coeFn_fourier_toLp h2,
    Lp.coeFn_compMeasurePreserving ((𝓕 φ).toLp 2 (volume : Measure ℝ))
      (measurePreserving_sub_right volume t),
    (measurePreserving_sub_right volume t).quasiMeasurePreserving.ae_eq_comp
      ((𝓕 φ).coeFn_toLp (p := 2) two_ne_zero (volume : Measure ℝ))] with ξ h1 h2' h3
  rw [h1, h2', h3]
  have hsm := TauCeti.fourier_fourierChar_smul (φ : ℝ → F) t ξ
  simpa only [Function.comp_apply, SchwartzMap.fourier_coe, RCLike.inner_apply, conj_trivial,
    mul_comm t, Circle.smul_def] using hsm

private lemma halfLine_eq_modulate_conj {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (t : ℝ) (f : Lp F 2 (volume : Measure ℝ)) :
    Lp.fourierMultiplierCLM F (halfLineLp t) f =
      modulateLp t (Lp.fourierMultiplierCLM F (halfLineLp 0) (modulateLp (-t) f)) := by
  refine (Lp.fourierTransformₗᵢ ℝ F).injective ?_
  change 𝓕 (Lp.fourierMultiplierCLM F (halfLineLp t) f) =
    𝓕 (modulateLp t (Lp.fourierMultiplierCLM F (halfLineLp 0) (modulateLp (-t) f)))
  rw [Lp.fourier_fourierMultiplierCLM, fourier_modulateLp, Lp.fourier_fourierMultiplierCLM,
    fourier_modulateLp]
  apply Lp.ext
  have hmp1 := measurePreserving_sub_right (volume : Measure ℝ) t
  have hmp2 := measurePreserving_sub_right (volume : Measure ℝ) (-t)
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (halfLineLp t) (𝓕 f), coeFn_halfLineLp t,
    Lp.coeFn_compMeasurePreserving
      ((halfLineLp 0) • Lp.compMeasurePreserving (fun ξ : ℝ ↦ ξ - -t) hmp2 (𝓕 f) :
        Lp F 2 (volume : Measure ℝ)) hmp1,
    hmp1.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_lpSMul (r := 2) (halfLineLp 0)
        (Lp.compMeasurePreserving (fun ξ : ℝ ↦ ξ - -t) hmp2 (𝓕 f))),
    hmp1.quasiMeasurePreserving.ae_eq_comp (coeFn_halfLineLp 0),
    hmp1.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving (𝓕 f) hmp2)] with ξ h1 h2 h3 h4 h5 h6
  rw [h1, Pi.smul_apply', h2, h3, h4]
  simp only [Function.comp_apply, Pi.smul_apply'] at h5 h6 ⊢
  rw [h5, h6]
  simp only [sub_neg_eq_add, sub_add_cancel, halfLineIndicator_apply, sub_pos]

/-- **Vector-valued half-line projection inequality on $\mathbb{R}$**: for every $1 < p < \infty$
and complex Hilbert space $F$, there is a uniform constant $C$ such that for any finite family of
thresholds $t_i \in \mathbb{R}$ and functions $f_i \in L^2(\mathbb{R}; F)$,
$\|(\sum_{i \in s} \|T_{\mathbf{1}_{(t_i, \infty)}} f_i\|^2)^{1/2}\|_p \le
C \|(\sum_{i \in s} \|f_i\|^2)^{1/2}\|_p$. -/
theorem exists_eLpNorm_halfLine_family_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ {ι : Type*} (s : Finset ι) (t : ι → ℝ)
      (f : ι → Lp F 2 (volume : Measure ℝ)),
      eLpNorm (fun x ↦ (∑ i ∈ s,
          ‖Lp.fourierMultiplierCLM F (halfLineLp (t i)) (f i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
        p volume ≤
        C * eLpNorm (fun x ↦ (∑ i ∈ s, ‖f i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_halfLine_zero_le (F := lp (fun _ : ℕ ↦ F) 2) hp hp_top
  refine ⟨C, fun {ι} s t f ↦ ?_⟩
  let e := s.equivFin
  let g : Lp (lp (fun _ : ℕ ↦ F) 2) 2 (volume : Measure ℝ) :=
    ∑ k : Fin s.card,
      (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ F) 2 k.val).compLpL 2 volume
        (modulateLp (-t (e.symm k).val) (f (e.symm k).val))
  have hTg : Lp.fourierMultiplierCLM (lp (fun _ : ℕ ↦ F) 2) (halfLineLp 0) g =
      ∑ k : Fin s.card,
        (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ F) 2 k.val).compLpL 2 volume
          (Lp.fourierMultiplierCLM F (halfLineLp 0)
            (modulateLp (-t (e.symm k).val) (f (e.symm k).val))) := by
    simp only [g, map_sum, compLpL_kyedMultiplierCLM_fn]
  have hval_inj : Function.Injective (fun k : Fin s.card ↦ k.val) := Fin.val_injective
  have hLHS : (fun x ↦ (∑ i ∈ s,
        ‖Lp.fourierMultiplierCLM F (halfLineLp (t i)) (f i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
      =ᵐ[volume]
      fun x ↦ ‖Lp.fourierMultiplierCLM (lp (fun _ : ℕ ↦ F) 2) (halfLineLp 0) g x‖ₑ := by
    rw [hTg]
    have hcomp := ae_all_iff.2 fun k : Fin s.card ↦
      (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ F) 2 k.val).coeFn_compLpL
        (Lp.fourierMultiplierCLM F (halfLineLp 0) (modulateLp (-t (e.symm k).val) (f
            (e.symm k).val)))
    have hmod := ae_all_iff.2 fun k : Fin s.card ↦
      coeFn_modulateLp (t (e.symm k).val)
        (Lp.fourierMultiplierCLM F (halfLineLp 0) (modulateLp (-t (e.symm k).val) (f
            (e.symm k).val)))
    have hconj : ∀ k : Fin s.card,
        (Lp.fourierMultiplierCLM F (halfLineLp (t (e.symm k).val)) (f (e.symm k).val) : ℝ → F) =
          (modulateLp (t (e.symm k).val)
            (Lp.fourierMultiplierCLM F (halfLineLp 0)
              (modulateLp (-t (e.symm k).val) (f (e.symm k).val))) : ℝ → F) := fun k ↦
      congrArg (fun u : Lp F 2 (volume : Measure ℝ) ↦ (u : ℝ → F))
        (halfLine_eq_modulate_conj (t (e.symm k).val) (f (e.symm k).val))
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.univ : Finset (Fin s.card)) fun k ↦
        (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ F) 2 k.val).compLpL 2 volume
          (Lp.fourierMultiplierCLM F (halfLineLp 0)
            (modulateLp (-t (e.symm k).val) (f (e.symm k).val))),
      hcomp, hmod] with x hsum h1 h2
    rw [hsum]
    have hreidx : ∑ k : Fin s.card, lp.single 2 k.val
          (Lp.fourierMultiplierCLM F (halfLineLp 0)
            (modulateLp (-t (e.symm k).val) (f (e.symm k).val)) x) =
        ∑ n ∈ Finset.univ.image (fun k : Fin s.card ↦ k.val), lp.single 2 n
          (if hn : n < s.card then
            Lp.fourierMultiplierCLM F (halfLineLp 0)
              (modulateLp (-t (e.symm ⟨n, hn⟩).val) (f (e.symm ⟨n, hn⟩).val)) x else 0) := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ hval_inj hab)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [k.isLt]
    have hsum' : ∑ k : Fin s.card,
        ((lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ F) 2 k.val).compLpL 2 volume
          (Lp.fourierMultiplierCLM F (halfLineLp 0)
            (modulateLp (-t (e.symm k).val) (f (e.symm k).val)))) x =
        ∑ k : Fin s.card, lp.single 2 k.val
          (Lp.fourierMultiplierCLM F (halfLineLp 0)
            (modulateLp (-t (e.symm k).val) (f (e.symm k).val)) x) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [h1 k, lp.singleContinuousLinearMap_apply]
    rw [hsum', hreidx, lp.enorm_sum_single, Finset.sum_image (fun a _ b _ hab ↦ hval_inj hab)]
    congr 1
    rw [← Finset.sum_coe_sort s, Fintype.sum_equiv e _ (fun k : Fin s.card ↦
        ‖Lp.fourierMultiplierCLM F (halfLineLp (t (e.symm k).val)) (f (e.symm k).val) x‖ₑ ^ 2)
        (fun i ↦ by simp)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [k.isLt, ↓reduceDIte]
    have h3k := congrFun (hconj k) x
    have he : ‖((𝐞 (x * t (e.symm k).val) : Circle) : ℂ)‖ₑ = 1 := by
      rw [← ofReal_norm, Circle.norm_coe, ENNReal.ofReal_one]
    rw [h3k, h2 k, eNorm_smul, he, one_mul]
  have hRHS : (fun x ↦ (∑ i ∈ s, ‖f i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
      =ᵐ[volume] fun x ↦ ‖g x‖ₑ := by
    have hcomp := ae_all_iff.2 fun k : Fin s.card ↦
      (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ F) 2 k.val).coeFn_compLpL
        (modulateLp (-t (e.symm k).val) (f (e.symm k).val))
    have hmod := ae_all_iff.2 fun k : Fin s.card ↦
      coeFn_modulateLp (-t (e.symm k).val) (f (e.symm k).val)
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.univ : Finset (Fin s.card)) fun k ↦
        (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ F) 2 k.val).compLpL 2 volume
          (modulateLp (-t (e.symm k).val) (f (e.symm k).val)),
      hcomp, hmod] with x hsum h1 h2
    rw [hsum]
    have hreidx : ∑ k : Fin s.card, lp.single 2 k.val
          (modulateLp (-t (e.symm k).val) (f (e.symm k).val) x) =
        ∑ n ∈ Finset.univ.image (fun k : Fin s.card ↦ k.val), lp.single 2 n
          (if hn : n < s.card then
            modulateLp (-t (e.symm ⟨n, hn⟩).val) (f (e.symm ⟨n, hn⟩).val) x else 0) := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ hval_inj hab)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [k.isLt]
    have hsum' : ∑ k : Fin s.card,
        ((lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ F) 2 k.val).compLpL 2 volume
          (modulateLp (-t (e.symm k).val) (f (e.symm k).val))) x =
        ∑ k : Fin s.card, lp.single 2 k.val
          (modulateLp (-t (e.symm k).val) (f (e.symm k).val) x) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [h1 k, lp.singleContinuousLinearMap_apply]
    rw [hsum', hreidx, lp.enorm_sum_single, Finset.sum_image (fun a _ b _ hab ↦ hval_inj hab)]
    congr 1
    rw [← Finset.sum_coe_sort s, Fintype.sum_equiv e _ (fun k : Fin s.card ↦
        ‖f (e.symm k).val x‖ₑ ^ 2) (fun i ↦ by simp)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [k.isLt, ↓reduceDIte]
    have he : ‖((𝐞 (x * -t (e.symm k).val) : Circle) : ℂ)‖ₑ = 1 := by
      rw [← ofReal_norm, Circle.norm_coe, ENNReal.ofReal_one]
    rw [h2 k, eNorm_smul, he, one_mul]
  rw [eLpNorm_congr_ae hLHS, eLpNorm_congr_ae hRHS,
    eLpNorm_eNorm _ (Lp.aestronglyMeasurable _), eLpNorm_eNorm _ (Lp.aestronglyMeasurable _)]
  exact hC g

end HalfLine1D

/-! ### One-Dimensional Homogeneous Littlewood–Paley -/

section HomLP1D

/-- Standard radial smooth bump function on $\mathbb{R}$ equal to $1$ on $[-1, 1]$ and supported
in $(-2, 2)$. -/
def stdBump1D : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- Inner radius of `stdBump1D` equals `1`. -/
@[simp]
lemma stdBump1D_rIn : stdBump1D.rIn = 1 := by rfl

/-- Outer radius of `stdBump1D` equals `2`. -/
@[simp]
lemma stdBump1D_rOut : stdBump1D.rOut = 2 := by rfl

/-- The $j$-th homogeneous Littlewood–Paley cutoff $\psi_j(\xi) = \varphi(2^{-j}\xi) -
\varphi(2^{1-j}\xi)$ on $\mathbb{R}$ as a complex Schwartz function. -/
def homLPSymbol1D (j : ℤ) : 𝓢(ℝ, ℂ) :=
  ((HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) (2 ^ j * 2))
    fun _ hξ ↦ mem_closedBall_zero_iff.2
      (stdBump1D.tsupport_littlewoodPaley_subset j (subset_tsupport _ hξ)).2).comp_left
    Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (stdBump1D.contDiff_littlewoodPaley j))

@[simp]
lemma homLPSymbol1D_apply (j : ℤ) (ξ : ℝ) :
    homLPSymbol1D j ξ = (stdBump1D.littlewoodPaley j ξ : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ ξ

private lemma homLP1D_mul_eq_zero {j k : ℤ} (hjk : j + 3 ≤ k) (ξ : ℝ) :
    stdBump1D.littlewoodPaley j ξ * stdBump1D.littlewoodPaley k ξ = 0 := by
  by_cases hj : stdBump1D.littlewoodPaley j ξ = 0
  · rw [hj, zero_mul]
  · have hle : ‖ξ‖ ≤ (2 : ℝ) ^ j * 2 :=
      (stdBump1D.tsupport_littlewoodPaley_subset j (subset_tsupport _ hj)).2
    have hpow : (2 : ℝ) ^ j * 2 ≤ (2 : ℝ) ^ (k - 1) * 1 := by
      rw [mul_one, ← zpow_add_one₀ two_ne_zero]
      exact zpow_le_zpow_right₀ one_le_two (by omega)
    rw [stdBump1D.littlewoodPaley_eq_zero_of_norm_le (hle.trans hpow), mul_zero]

private lemma sum_homLP1D_Icc_mul (j : ℤ) (ξ : ℝ) :
    (∑ k ∈ Finset.Icc (j - 2) (j + 2), stdBump1D.littlewoodPaley k ξ) *
      stdBump1D.littlewoodPaley j ξ = stdBump1D.littlewoodPaley j ξ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · have h0 : stdBump1D.littlewoodPaley j 0 = 0 :=
      stdBump1D.littlewoodPaley_eq_zero_of_norm_le
        (by simp only [norm_zero]; exact mul_nonneg (by positivity) stdBump1D.rIn_pos.le)
    rw [h0, mul_zero]
  · have hsum : ∑ k ∈ Finset.Icc (j - 2) (j + 2),
        stdBump1D.littlewoodPaley k ξ * stdBump1D.littlewoodPaley j ξ =
        stdBump1D.littlewoodPaley j ξ := by
      have hs := (stdBump1D.hasSum_littlewoodPaley hξ).mul_right (stdBump1D.littlewoodPaley j ξ)
      rw [one_mul] at hs
      refine (hs.unique (hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_)).symm
      simp only [Finset.mem_Icc, not_and_or, not_le] at hk
      rcases hk with hlt | hgt
      · exact homLP1D_mul_eq_zero (by omega) ξ
      · rw [mul_comm]; exact homLP1D_mul_eq_zero (by omega) ξ
    rwa [← Finset.sum_mul] at hsum

private lemma fourier_dilateLp_real {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {r : ℝ} (hr : 0 < r) (f : Lp F 2 (volume : Measure ℝ)) :
    𝓕 (Measure.dilateLp volume ℂ 2 r hr f) =
      Measure.dilateLp volume ℂ 2 r⁻¹ (inv_pos.2 hr) (𝓕 f) := by
  have hcont1 : Continuous fun u : Lp F 2 (volume : Measure ℝ) ↦
      𝓕 (Measure.dilateLp volume ℂ 2 r hr u) :=
    (Lp.fourierTransformₗᵢ ℝ F).continuous.comp (Measure.dilateLp volume ℂ 2 r hr).continuous
  have hcont2 : Continuous fun u : Lp F 2 (volume : Measure ℝ) ↦
      Measure.dilateLp volume ℂ 2 r⁻¹ (inv_pos.2 hr) (𝓕 u) :=
    (Measure.dilateLp volume ℂ 2 r⁻¹ (inv_pos.2 hr)).continuous.comp
      (Lp.fourierTransformₗᵢ ℝ F).continuous
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := F) (p := 2) (μ := volume)
      ENNReal.ofNat_ne_top)
    f (isClosed_eq hcont1 hcont2) fun φ ↦ ?_
  change 𝓕 (Measure.dilateLp volume ℂ 2 r hr (φ.toLp 2 (volume : Measure ℝ))) =
    Measure.dilateLp volume ℂ 2 r⁻¹ (inv_pos.2 hr) (𝓕 (φ.toLp 2 (volume : Measure ℝ)))
  set c : ℝ := r ^ (-(1 / 2 : ℝ))
  have hint : Integrable (fun x : ℝ ↦ c • φ (r⁻¹ • x)) volume :=
    (φ.integrable.comp_smul (inv_ne_zero hr.ne')).smul c
  have h2 : MemLp (fun x : ℝ ↦ c • φ (r⁻¹ • x)) 2 volume := by
    have hsm : MemLp (fun x : ℝ ↦ φ (r⁻¹ • x)) 2 volume := by
      rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, Measure.eLpNorm_comp_inv_smul volume _ hr.ne']
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (φ.memLp 2 two_ne_zero volume).eLpNorm_lt_top
    exact hsm.const_smul c
  have hdil : Measure.dilateLp volume ℂ 2 r hr (φ.toLp 2 (volume : Measure ℝ)) =
      h2.toLp (fun x : ℝ ↦ c • φ (r⁻¹ • x)) := by
    apply Lp.ext
    filter_upwards [Measure.coeFn_dilateLp (𝕜 := ℂ) hr (φ.toLp 2 (volume : Measure ℝ)),
      (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hr.ne')).ae_eq_comp
        (φ.coeFn_toLp (p := 2) two_ne_zero (volume : Measure ℝ)), h2.coeFn_toLp] with x h1 h2' h3
    rw [h1, h3]
    simp only [Function.comp_apply] at h2'
    rw [h2']
    simp [c]
  rw [hdil, SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [hint.coeFn_fourier_toLp h2,
    Measure.coeFn_dilateLp (𝕜 := ℂ) (inv_pos.2 hr) ((𝓕 φ).toLp 2 (volume : Measure ℝ)),
    (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
      (inv_ne_zero (inv_pos.2 hr).ne')).ae_eq_comp
      ((𝓕 φ).coeFn_toLp (p := 2) two_ne_zero (volume : Measure ℝ))] with ξ h1 h2' h3
  rw [h1, h2']
  simp only [Function.comp_apply, inv_inv] at h3 ⊢
  rw [h3]
  have hfc :
      𝓕 (fun x : ℝ ↦ c • φ (r⁻¹ • x)) ξ = c • 𝓕 (fun x : ℝ ↦ φ (r⁻¹ • x)) ξ := by
    simp only [Real.fourier_eq]
    simp_rw [smul_comm (𝐞 _) c]
    exact integral_smul c _
  rw [hfc, TauCeti.fourier_comp_smul (φ : ℝ → F) r⁻¹ ξ, smul_smul]
  simp only [Module.finrank_self, pow_one, inv_inv, abs_of_pos (inv_pos.2 hr), inv_inv]
  congr 1
  simp only [c, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, neg_neg]
  rw [← Real.rpow_add_one hr.ne']
  norm_num

private lemma dilateLp_homLP1D_eq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (N k : ℕ) (f : Lp F 2 (volume : Measure ℝ)) :
    Lp.fourierMultiplierCLM F ((homLPSymbol1D ((k + 1 : ℕ) - (N : ℤ))).toLp ∞ volume) f =
      Measure.dilateLp volume ℂ 2 ((2 : ℝ) ^ N) (by positivity)
        (Lp.fourierMultiplierCLM F ((homLPSymbol1D (k + 1 : ℕ)).toLp ∞ volume)
          (Measure.dilateLp volume ℂ 2 (((2 : ℝ) ^ N)⁻¹) (by positivity) f)) := by
  have hr : 0 < (2 : ℝ) ^ N := by positivity
  refine (Lp.fourierTransformₗᵢ ℝ F).injective ?_
  change 𝓕 (Lp.fourierMultiplierCLM F
      ((homLPSymbol1D ((k + 1 : ℕ) - (N : ℤ))).toLp ∞ volume) f) =
    𝓕 (Measure.dilateLp volume ℂ 2 ((2 : ℝ) ^ N) hr
      (Lp.fourierMultiplierCLM F ((homLPSymbol1D (k + 1 : ℕ)).toLp ∞ volume)
        (Measure.dilateLp volume ℂ 2 (((2 : ℝ) ^ N)⁻¹) (inv_pos.2 hr) f)))
  rw [Lp.fourier_fourierMultiplierCLM, fourier_dilateLp_real hr, Lp.fourier_fourierMultiplierCLM,
    fourier_dilateLp_real (inv_pos.2 hr)]
  apply Lp.ext
  have hq1 := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
    (inv_ne_zero (inv_pos.2 hr).ne')
  filter_upwards [Lp.coeFn_lpSMul (r := 2)
      ((homLPSymbol1D ((k + 1 : ℕ) - (N : ℤ))).toLp ∞ volume) (𝓕 f),
    (homLPSymbol1D ((k + 1 : ℕ) - (N : ℤ))).coeFn_toLp (p := ∞) ENNReal.top_ne_zero volume,
    Measure.coeFn_dilateLp (𝕜 := ℂ) (inv_pos.2 hr)
      (((homLPSymbol1D (k + 1 : ℕ)).toLp ∞ volume) •
        Measure.dilateLp volume ℂ 2 ((2 : ℝ) ^ N)⁻¹⁻¹ (inv_pos.2 (inv_pos.2 hr)) (𝓕 f) :
          Lp F 2 (volume : Measure ℝ)),
    hq1.ae_eq_comp (Lp.coeFn_lpSMul (r := 2) ((homLPSymbol1D (k + 1 : ℕ)).toLp ∞ volume)
      (Measure.dilateLp volume ℂ 2 ((2 : ℝ) ^ N)⁻¹⁻¹ (inv_pos.2 (inv_pos.2 hr)) (𝓕 f))),
    hq1.ae_eq_comp ((homLPSymbol1D (k + 1 : ℕ)).coeFn_toLp (p := ∞) ENNReal.top_ne_zero volume),
    hq1.ae_eq_comp (Measure.coeFn_dilateLp (𝕜 := ℂ) (inv_pos.2 (inv_pos.2 hr)) (𝓕 f))]
    with ξ h1 h2 h3 h4 h5 h6
  rw [h1, Pi.smul_apply', h2, h3]
  simp only [Function.comp_apply, inv_inv, Pi.smul_apply'] at h4 h5 h6 ⊢
  rw [h4, h5, h6, smul_smul, inv_mul_cancel₀ hr.ne', one_smul,
    smul_comm (((2 : ℝ) ^ N)⁻¹ ^ (-((finrank ℝ ℝ : ℝ) / (2 : ℝ≥0∞).toReal)))]
  have hcancel : (((2 : ℝ) ^ N)⁻¹ ^ (-((finrank ℝ ℝ : ℝ) / (2 : ℝ≥0∞).toReal))) *
      (((2 : ℝ) ^ N) ^ (-((finrank ℝ ℝ : ℝ) / (2 : ℝ≥0∞).toReal))) = 1 := by
    rw [← Real.mul_rpow (inv_nonneg.2 hr.le) hr.le, inv_mul_cancel₀ hr.ne', Real.one_rpow]
  rw [smul_smul, hcancel, one_smul]
  congr 1
  simp only [homLPSymbol1D_apply, ContDiffBump.littlewoodPaley_apply]
  congr 2
  · rw [smul_smul, ← zpow_natCast]
    congr 1
    rw [zpow_sub₀ (two_ne_zero (α := ℝ)), inv_div, div_eq_inv_mul, mul_comm]
  · rw [smul_smul, ← zpow_natCast]
    congr 1
    rw [show ((k + 1 : ℕ) : ℤ) - (N : ℤ) - 1 = ((k + 1 : ℕ) - 1) - (N : ℤ) by omega,
      zpow_sub₀ (two_ne_zero (α := ℝ)), inv_div, div_eq_inv_mul, mul_comm]

/-- **Forward one-dimensional homogeneous Littlewood–Paley inequality**: for every $1 < p < \infty$
and complex Hilbert space $F$,
$\|(\sum_{j \in \mathbb{Z}} \|\Delta_j f\|^2)^{1/2}\|_p \le C \|f\|_p$. -/
theorem exists_eLpNorm_homLP1D_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ f : Lp F 2 (volume : Measure ℝ),
      eLpNorm (fun x ↦ (∑' j : ℤ,
          ‖Lp.fourierMultiplierCLM F ((homLPSymbol1D j).toLp ∞ volume) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
        p volume ≤ C * eLpNorm f p volume := by
  obtain ⟨C, hC⟩ := TauCeti.exists_eLpNorm_tsum_enorm_fourierMultiplierCLM_sq_rpow_le
    (V := ℝ) (F := F) stdBump1D hp hp_top
  refine ⟨C, fun f ↦ ?_⟩
  set G : ℕ → ℝ → ℝ≥0∞ := fun N x ↦
    (∑ j ∈ Finset.Icc (1 - (N : ℤ)) (N : ℤ),
      ‖Lp.fourierMultiplierCLM F ((homLPSymbol1D j).toLp ∞ volume) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  have hmeas : ∀ N, AEMeasurable (G N) := fun N ↦
    (Finset.aemeasurable_fun_sum _ fun j _ ↦
      (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _
  have hmono : ∀ x, Monotone fun N ↦ G N x := fun x a b hab ↦ ENNReal.rpow_le_rpow
    (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc (by omega) (by omega))) (by norm_num)
  have hsup : ∀ x, (∑' j : ℤ,
      ‖Lp.fourierMultiplierCLM F ((homLPSymbol1D j).toLp ∞ volume) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) =
      ⨆ N, G N x := fun x ↦ by
    rw [← ENNReal.iSup_rpow_of_pos (by norm_num)]
    congr 1
    rw [tsum_eq_iSup_sum]
    refine le_antisymm (iSup_le fun s ↦ ?_)
      (iSup_le fun N ↦ le_iSup (fun s : Finset ℤ ↦ ∑ j ∈ s,
        ‖Lp.fourierMultiplierCLM F ((homLPSymbol1D j).toLp ∞ volume) f x‖ₑ ^ 2)
        (Finset.Icc (1 - (N : ℤ)) N))
    obtain ⟨N, hN⟩ : ∃ N : ℕ, s ⊆ Finset.Icc (1 - (N : ℤ)) N := by
      refine ⟨s.sup (fun j : ℤ ↦ j.natAbs) + 1, fun j hj ↦ Finset.mem_Icc.2 ?_⟩
      have hle : j.natAbs ≤ s.sup (fun j : ℤ ↦ j.natAbs) := Finset.le_sup hj
      omega
    exact (Finset.sum_le_sum_of_subset hN).trans
      (le_iSup (fun i : ℕ ↦ ∑ j ∈ Finset.Icc (1 - (i : ℤ)) i,
        ‖Lp.fourierMultiplierCLM F ((homLPSymbol1D j).toLp ∞ volume) f x‖ₑ ^ 2) N)
  simp_rw [hsup]
  rw [eLpNorm_iSup_eq_iSup_eLpNorm hmeas (.of_forall hmono)]
  refine iSup_le fun N ↦ ?_
  have hr : 0 < (2 : ℝ) ^ N := by positivity
  set g : Lp F 2 (volume : Measure ℝ) :=
    Measure.dilateLp volume ℂ 2 (((2 : ℝ) ^ N)⁻¹) (inv_pos.2 hr) f
  -- Prepare the inhomogeneous symbol family for `stdBump1D`.
  let m : ℕ → Lp ℂ ∞ (volume : Measure ℝ) := fun j ↦
    if j = 0 then
      (memLp_top_of_bound (Complex.continuous_ofReal.comp stdBump1D.continuous).aestronglyMeasurable
        1 (Eventually.of_forall fun ξ ↦ by
          simp only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg stdBump1D.nonneg]
          exact stdBump1D.le_one)).toLp (fun ξ ↦ (stdBump1D ξ : ℂ))
    else (homLPSymbol1D (j : ℤ)).toLp ∞ volume
  have hm : ∀ j : ℕ, m j =ᵐ[volume] fun ξ ↦ (stdBump1D.inhomogeneousLittlewoodPaley j ξ : ℂ) := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simpa [m] using MemLp.coeFn_toLp _
    · filter_upwards
        [(homLPSymbol1D (j : ℤ)).coeFn_toLp (p := ∞) ENNReal.top_ne_zero volume] with ξ hξ
      simp only [m, hj.ne', ↓reduceIte]
      rw [hξ, homLPSymbol1D_apply, stdBump1D.inhomogeneousLittlewoodPaley_of_ne_zero hj.ne']
  have hm_succ : ∀ k : ℕ, m (k + 1) = (homLPSymbol1D (k + 1 : ℕ)).toLp ∞ volume := fun k ↦ by
    simp [m]
  -- Pointwise domination of `G N` by the dilated inhomogeneous square function of `g`.
  set S : ℝ → ℝ≥0∞ := fun x ↦ (∑' j : ℕ, ‖Lp.fourierMultiplierCLM F (m j) g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  have hGN_le : G N ≤ᵐ[volume] fun x ↦
      ENNReal.ofReal (((2 : ℝ) ^ N) ^ (-(1 / 2 : ℝ))) * S (((2 : ℝ) ^ N)⁻¹ • x) := by
    have hdil_ae := ae_all_iff.2 fun k : ℕ ↦ Measure.coeFn_dilateLp (𝕜 := ℂ) hr
      (Lp.fourierMultiplierCLM F ((homLPSymbol1D (k + 1 : ℕ)).toLp ∞ volume) g)
    filter_upwards [hdil_ae] with x hx
    have hreidx : ∑ j ∈ Finset.Icc (1 - (N : ℤ)) (N : ℤ),
          ‖Lp.fourierMultiplierCLM F ((homLPSymbol1D j).toLp ∞ volume) f x‖ₑ ^ 2 =
        ∑ k ∈ Finset.range (2 * N), ‖Lp.fourierMultiplierCLM F
          ((homLPSymbol1D ((k + 1 : ℕ) - (N : ℤ))).toLp ∞ volume) f x‖ₑ ^ 2 := by
      refine (Finset.sum_bij (fun (k : ℕ) _ ↦ ((k + 1 : ℕ) : ℤ) - (N : ℤ))
        (fun k hk ↦ Finset.mem_Icc.2 (by simp only [Finset.mem_range] at hk; omega))
        (fun a _ b _ hab ↦ by omega)
        (fun j hj ↦ ⟨(j + N - 1).toNat,
          Finset.mem_range.2 (by simp only [Finset.mem_Icc] at hj; omega),
          by simp only [Finset.mem_Icc] at hj; omega⟩)
        (fun _ _ ↦ rfl)).symm
    have hterm : ∀ k : ℕ,
        ‖Lp.fourierMultiplierCLM F ((homLPSymbol1D ((k + 1 : ℕ) - (N : ℤ))).toLp ∞ volume) f x‖ₑ =
          ENNReal.ofReal (((2 : ℝ) ^ N) ^ (-(1 / 2 : ℝ))) *
            ‖Lp.fourierMultiplierCLM F (m (k + 1)) g (((2 : ℝ) ^ N)⁻¹ • x)‖ₑ := fun k ↦ by
      rw [dilateLp_homLP1D_eq N k f, hx k, hm_succ k, eNorm_smul,
        Real.eNorm_eq_ofReal (by positivity)]
      congr 2
      norm_num
    simp only [G, S, hreidx, hterm, mul_pow, ← Finset.mul_sum]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    have hpow2 : (ENNReal.ofReal (((2 : ℝ) ^ N) ^ (-(1 / 2 : ℝ))) ^ 2) ^ (2⁻¹ : ℝ) =
        ENNReal.ofReal (((2 : ℝ) ^ N) ^ (-(1 / 2 : ℝ))) := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rw [hpow2]
    gcongr
    calc ∑ k ∈ Finset.range (2 * N),
            ‖Lp.fourierMultiplierCLM F (m (k + 1)) g (((2 : ℝ) ^ N)⁻¹ • x)‖ₑ ^ 2
        = ∑ j ∈ (Finset.range (2 * N)).image (· + 1),
            ‖Lp.fourierMultiplierCLM F (m j) g (((2 : ℝ) ^ N)⁻¹ • x)‖ₑ ^ 2 := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
      _ ≤ ∑' j : ℕ, ‖Lp.fourierMultiplierCLM F (m j) g (((2 : ℝ) ^ N)⁻¹ • x)‖ₑ ^ 2 :=
          sum_le_tsum _
  have hg_eLp : eLpNorm g p volume =
      ENNReal.ofReal (((2 : ℝ) ^ N) ^ (1 / 2 : ℝ)) *
        ENNReal.ofReal ((((2 : ℝ) ^ N)⁻¹) ^ (1 / p.toReal)) * eLpNorm f p volume := by
    rw [eLpNorm_congr_ae (Measure.coeFn_dilateLp (𝕜 := ℂ) (inv_pos.2 hr) f),
      show (fun x : ℝ ↦ (((2 : ℝ) ^ N)⁻¹ ^ (-((finrank ℝ ℝ : ℝ) / (2 : ℝ≥0∞).toReal))) •
          f ((((2 : ℝ) ^ N)⁻¹)⁻¹ • x)) =
        (((2 : ℝ) ^ N)⁻¹ ^ (-((finrank ℝ ℝ : ℝ) / (2 : ℝ≥0∞).toReal))) •
          fun x : ℝ ↦ f ((((2 : ℝ) ^ N)⁻¹)⁻¹ • x) from rfl,
      eLpNorm_const_smul,
      Measure.eLpNorm_comp_inv_smul volume (f : ℝ → F) (inv_ne_zero hr.ne'), ← mul_assoc]
    congr 1
    simp only [Module.finrank_self, Nat.cast_one,
      abs_of_pos (inv_pos.2 hr), Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, neg_neg,
      show (1 : ℝ) / (2 : ℝ≥0∞).toReal = 1 / 2 by norm_num]
    rw [Real.eNorm_eq_ofReal (by positivity)]
  have hbound : eLpNorm (G N) p volume ≤
      ENNReal.ofReal (((2 : ℝ) ^ N) ^ (-(1 / 2 : ℝ))) *
        ENNReal.ofReal (((2 : ℝ) ^ N) ^ (1 / p.toReal)) * eLpNorm S p volume := by
    refine (eLpNorm_mono_eNorm_ae
      (g := fun x ↦ ENNReal.ofReal (((2 : ℝ) ^ N) ^ (-(1 / 2 : ℝ))) * S (((2 : ℝ) ^ N)⁻¹ • x))
      (hmeas N).aestronglyMeasurable
      (hGN_le.mono fun x hx ↦ by simpa only [eNorm_eq_self] using hx)).trans_eq ?_
    rw [eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans hp),
      Measure.eLpNorm_comp_inv_smul volume S hr.ne',
      Module.finrank_self, Nat.cast_one, abs_of_pos hr, mul_assoc]
  calc eLpNorm (G N) p volume
      ≤ ENNReal.ofReal (((2 : ℝ) ^ N) ^ (-(1 / 2 : ℝ))) *
          ENNReal.ofReal (((2 : ℝ) ^ N) ^ (1 / p.toReal)) * eLpNorm S p volume := hbound
    _ ≤ ENNReal.ofReal (((2 : ℝ) ^ N) ^ (-(1 / 2 : ℝ))) *
          ENNReal.ofReal (((2 : ℝ) ^ N) ^ (1 / p.toReal)) * (C * eLpNorm g p volume) := by
        gcongr
        exact hC m hm g
    _ = C * eLpNorm f p volume := by
        rw [hg_eLp]
        have hfac : ENNReal.ofReal (((2 : ℝ) ^ N) ^ (-(1 / 2 : ℝ))) *
            ENNReal.ofReal (((2 : ℝ) ^ N) ^ (1 / p.toReal)) *
            (ENNReal.ofReal (((2 : ℝ) ^ N) ^ (1 / 2 : ℝ)) *
              ENNReal.ofReal ((((2 : ℝ) ^ N)⁻¹) ^ (1 / p.toReal))) = 1 := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          have h1 : (((2 : ℝ) ^ N) ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ N) ^ (1 / p.toReal)) *
              (((2 : ℝ) ^ N) ^ (1 / 2 : ℝ) * (((2 : ℝ) ^ N)⁻¹) ^ (1 / p.toReal)) = 1 := by
            rw [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le]
            calc (((2 : ℝ) ^ N) ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ N) ^ (1 / p.toReal)) *
                  (((2 : ℝ) ^ N) ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ N) ^ (-(1 / p.toReal)))
                = (((2 : ℝ) ^ N) ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ N) ^ (1 / 2 : ℝ)) *
                  (((2 : ℝ) ^ N) ^ (1 / p.toReal) * ((2 : ℝ) ^ N) ^ (-(1 / p.toReal))) := by ring
              _ = 1 := by
                  rw [← Real.rpow_add hr, ← Real.rpow_add hr]
                  simp
          rw [h1, ENNReal.ofReal_one]
        calc ENNReal.ofReal (((2 : ℝ) ^ N) ^ (-(1 / 2 : ℝ))) *
              ENNReal.ofReal (((2 : ℝ) ^ N) ^ (1 / p.toReal)) *
              (↑C * (ENNReal.ofReal (((2 : ℝ) ^ N) ^ (1 / 2 : ℝ)) *
                ENNReal.ofReal ((((2 : ℝ) ^ N)⁻¹) ^ (1 / p.toReal)) * eLpNorm f p volume))
            = ↑C * ((ENNReal.ofReal (((2 : ℝ) ^ N) ^ (-(1 / 2 : ℝ))) *
                ENNReal.ofReal (((2 : ℝ) ^ N) ^ (1 / p.toReal)) *
                (ENNReal.ofReal (((2 : ℝ) ^ N) ^ (1 / 2 : ℝ)) *
                  ENNReal.ofReal ((((2 : ℝ) ^ N)⁻¹) ^ (1 / p.toReal)))) * eLpNorm f p volume) := by
              ring
          _ = ↑C * eLpNorm f p volume := by rw [hfac, one_mul]

private lemma tendsto_sum_homLP1D {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (f : Lp F 2 (volume : Measure ℝ)) :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.Ioc (-(N : ℤ)) N,
      Lp.fourierMultiplierCLM F ((homLPSymbol1D j).toLp ∞ volume) f) atTop (𝓝 f) := by
  have hcoe : ∀ N : ℕ, (∑ j ∈ Finset.Ioc (-(N : ℤ)) N, (homLPSymbol1D j).toLp ∞ volume :
      Lp ℂ ∞ (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ ↦ ((stdBump1D (((2 : ℝ) ^ (N : ℤ))⁻¹ • ξ) -
        stdBump1D (((2 : ℝ) ^ (-(N : ℤ)))⁻¹ • ξ) : ℝ) : ℂ) := fun N ↦ by
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.Ioc (-(N : ℤ)) N) fun j ↦
        (homLPSymbol1D j).toLp ∞ (volume : Measure ℝ),
      ae_all_iff.2 fun j ↦
        (homLPSymbol1D j).coeFn_toLp (p := ∞) ENNReal.top_ne_zero (volume : Measure ℝ)]
      with ξ h1 h2
    rw [h1]
    simp only [h2, homLPSymbol1D_apply, ← Complex.ofReal_sum,
      stdBump1D.sum_littlewoodPaley_Ioc (by omega : -(N : ℤ) ≤ N)]
  let oneLp : Lp ℂ ∞ (volume : Measure ℝ) :=
    (memLp_top_const (1 : ℂ)).toLp (fun _ : ℝ ↦ (1 : ℂ))
  have hone : (oneLp : ℝ → ℂ) =ᵐ[volume] fun _ ↦ (1 : ℂ) :=
    (memLp_top_const (1 : ℂ)).coeFn_toLp
  have h1 : Lp.fourierMultiplierCLM F oneLp f = f := by
    rw [Lp.fourierMultiplierCLM_of_ae_eq_const (c := 1) hone]
    simp
  have h := Lp.tendsto_fourierMultiplierCLM_apply (F := F) (l := atTop) (C := 1)
    (m := fun N : ℕ ↦ ∑ j ∈ Finset.Ioc (-(N : ℤ)) N, (homLPSymbol1D j).toLp ∞ volume)
    (m₀ := oneLp) (Eventually.of_forall fun N ↦ ?_) ?_ f
  · simpa only [Lp.fourierMultiplierCLM_sum, sum_apply, h1] using h
  · rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
    refine ENNReal.toReal_le_of_le_ofReal zero_le_one (eLpNormEssSup_le_of_ae_bound ?_)
    filter_upwards [hcoe N] with ξ hξ
    rw [hξ, Complex.norm_real, Real.norm_eq_abs]
    have h₁ := stdBump1D.nonneg (x := ((2 : ℝ) ^ (N : ℤ))⁻¹ • ξ)
    have h₂ := stdBump1D.le_one (x := ((2 : ℝ) ^ (N : ℤ))⁻¹ • ξ)
    have h₃ := stdBump1D.nonneg (x := ((2 : ℝ) ^ (-(N : ℤ)))⁻¹ • ξ)
    have h₄ := stdBump1D.le_one (x := ((2 : ℝ) ^ (-(N : ℤ)))⁻¹ • ξ)
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  · filter_upwards [ae_all_iff.2 hcoe, hone, Measure.ae_ne (volume : Measure ℝ) 0] with
      ξ h₁ h₂ hξ
    simp only [h₁, h₂]
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt ‖ξ‖
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ‖ξ‖)
    have hξpos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨max N₁ N₂, fun N hN ↦ ?_⟩)
    have h2N : (N : ℝ) ≤ (2 : ℝ) ^ N := by
      exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
    have hle1 : ‖((2 : ℝ) ^ (N : ℤ))⁻¹ • ξ‖ ≤ 1 := by
      rw [norm_smul, norm_inv, zpow_natCast, Real.norm_eq_abs, abs_of_pos (by positivity),
        inv_mul_le_iff₀ (by positivity), mul_one]
      have hN1' : (N₁ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hN
      linarith
    have hge2 : 2 ≤ ‖((2 : ℝ) ^ (-(N : ℤ)))⁻¹ • ξ‖ := by
      rw [zpow_neg, inv_inv, zpow_natCast, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
        ← div_le_iff₀ hξpos]
      have hN2' : (N₂ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hN
      linarith
    have hhi : stdBump1D (((2 : ℝ) ^ (N : ℤ))⁻¹ • ξ) = 1 :=
      stdBump1D.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (by simpa [stdBump1D] using hle1))
    have hlo : stdBump1D (((2 : ℝ) ^ (-(N : ℤ)))⁻¹ • ξ) = 0 :=
      stdBump1D.zero_of_le_dist (by simpa [stdBump1D, dist_zero_right] using hge2)
    dsimp only
    rw [hhi, hlo, sub_zero, Complex.ofReal_one]

private lemma banded_sum_Icc_le (N : ℕ) (a b : ℤ → ℝ≥0∞) :
    ∑ j ∈ Finset.Ioc (-(N : ℤ)) N, ∑ k ∈ Finset.Icc (j - 2) (j + 2), a j * b k ≤
      5 * ((∑' j : ℤ, a j ^ 2) ^ (2⁻¹ : ℝ) *
        (∑' k : ℤ, b k ^ 2) ^ (2⁻¹ : ℝ)) := by
  have hrew : ∀ j : ℤ, ∑ k ∈ Finset.Icc (j - 2) (j + 2), a j * b k =
      ∑ m ∈ Finset.Icc (-2 : ℤ) 2, a j * b (j + m) := fun j ↦ by
    refine (Finset.sum_bij (fun m _ ↦ j + m)
      (fun m hm ↦ Finset.mem_Icc.2 (by simp only [Finset.mem_Icc] at hm; omega))
      (fun m₁ _ m₂ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - j,
        Finset.mem_Icc.2 (by simp only [Finset.mem_Icc] at hk; omega), by omega⟩)
      (fun _ _ ↦ rfl)).symm
  simp_rw [hrew]
  rw [Finset.sum_comm]
  calc ∑ m ∈ Finset.Icc (-2 : ℤ) 2, ∑ j ∈ Finset.Ioc (-(N : ℤ)) N, a j * b (j + m)
      ≤ ∑ m ∈ Finset.Icc (-2 : ℤ) 2,
          ((∑' j : ℤ, a j ^ 2) ^ (2⁻¹ : ℝ) *
            (∑' k : ℤ, b k ^ 2) ^ (2⁻¹ : ℝ)) := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        have hcs := ENNReal.inner_le_Lp_mul_Lq (Finset.Ioc (-(N : ℤ)) N) a (fun j ↦ b (j + m))
          Real.HolderConjugate.two_two
        refine hcs.trans ?_
        rw [one_div]
        gcongr
        · simpa only [ENNReal.rpow_two] using
            sum_le_tsum (Finset.Ioc (-(N : ℤ)) N) (f := fun j ↦ a j ^ 2)
        · have hinj : Function.Injective (fun j : ℤ ↦ j + m) := add_left_injective m
          calc ∑ j ∈ Finset.Ioc (-(N : ℤ)) N, b (j + m) ^ (2 : ℝ)
              = ∑ k ∈ (Finset.Ioc (-(N : ℤ)) N).image (fun j : ℤ ↦ j + m), b k ^ 2 := by
                rw [Finset.sum_image (fun x _ y _ h ↦ hinj h)]
                simp
            _ ≤ ∑' k : ℤ, b k ^ 2 := sum_le_tsum _
    _ = 5 * ((∑' j : ℤ, a j ^ 2) ^ (2⁻¹ : ℝ) *
          (∑' k : ℤ, b k ^ 2) ^ (2⁻¹ : ℝ)) := by
        rw [Finset.sum_const]
        have hcard : (Finset.Icc (-2 : ℤ) 2).card = 5 := by decide
        rw [hcard, nsmul_eq_mul]
        norm_num

/-- **Reverse one-dimensional homogeneous Littlewood–Paley inequality**: for every
$1 < p < \infty$ and complex Hilbert space $F$,
$\|f\|_p \le C \|(\sum_{j \in \mathbb{Z}} \|\Delta_j f\|^2)^{1/2}\|_p$. -/
theorem exists_eLpNorm_le_homLP1D {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ f : Lp F 2 (volume : Measure ℝ),
      eLpNorm f p volume ≤ C * eLpNorm (fun x ↦ (∑' j : ℤ,
        ‖Lp.fourierMultiplierCLM F ((homLPSymbol1D j).toLp ∞ volume) f x‖ₑ ^ 2) ^
          (2⁻¹ : ℝ))
        p volume := by
  set P := p.toReal
  have hP : 1 < P := by simpa using (ENNReal.toReal_lt_toReal (by norm_num) hp_top).2 hp
  set q := ENNReal.ofReal (P / (P - 1))
  have hq : 1 < q := ENNReal.one_lt_ofReal.2 (by rw [lt_div_iff₀ (by linarith)]; linarith)
  have hpq : p.HolderConjugate q := by
    refine ENNReal.HolderConjugate.of_toReal ?_
    rw [ENNReal.toReal_ofReal (div_nonneg (by linarith) (by linarith))]
    exact Real.HolderConjugate.conjExponent hP
  obtain ⟨C, hC⟩ := exists_eLpNorm_homLP1D_le (F := F) hq ENNReal.ofReal_ne_top
  refine ⟨5 * C, fun f ↦ ?_⟩
  set M : ℤ → Lp F 2 (volume : Measure ℝ) →L[ℂ] Lp F 2 (volume : Measure ℝ) :=
    fun j ↦ Lp.fourierMultiplierCLM F ((homLPSymbol1D j).toLp ∞ volume)
  set S : Lp F 2 (volume : Measure ℝ) → ℝ → ℝ≥0∞ := fun u x ↦
    (∑' j : ℤ, ‖M j u x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  have hS : ∀ u, AEMeasurable (S u) := fun u ↦
    (AEMeasurable.tsum fun j ↦ (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _
  have hstar : ∀ k : ℤ, star ((homLPSymbol1D k).toLp ∞ volume) =
      (homLPSymbol1D k).toLp ∞ volume := fun k ↦ by
    apply Lp.ext
    filter_upwards [Lp.coeFn_star ((homLPSymbol1D k).toLp ∞ volume),
      (homLPSymbol1D k).coeFn_toLp (p := ∞) ENNReal.top_ne_zero volume] with ξ h1 h2
    rw [h1, Pi.star_apply, h2, homLPSymbol1D_apply]
    simp
  have hinner_j : ∀ (j : ℤ) (u v : Lp F 2 (volume : Measure ℝ)),
      ⟪M j u, v⟫_ℂ = ∑ k ∈ Finset.Icc (j - 2) (j + 2), ⟪M j u, M k v⟫_ℂ :=
    fun j u v ↦ by
      have hsum_sym : ∑ k ∈ Finset.Icc (j - 2) (j + 2),
          ((homLPSymbol1D k).toLp ∞ volume • (homLPSymbol1D j).toLp ∞ volume :
            Lp ℂ ∞ (volume : Measure ℝ)) = (homLPSymbol1D j).toLp ∞ volume := by
        apply Lp.ext
        filter_upwards [Lp.coeFn_fun_finsetSum (Finset.Icc (j - 2) (j + 2)) fun k ↦
            ((homLPSymbol1D k).toLp ∞ volume • (homLPSymbol1D j).toLp ∞ volume :
              Lp ℂ ∞ (volume : Measure ℝ)),
          ae_all_iff.2 fun k ↦ Lp.coeFn_lpSMul (r := ∞) ((homLPSymbol1D k).toLp ∞ volume)
            ((homLPSymbol1D j).toLp ∞ volume),
          ae_all_iff.2 fun k ↦
            (homLPSymbol1D k).coeFn_toLp (p := ∞) ENNReal.top_ne_zero volume] with ξ h1 h2 h3
        rw [h1]
        simp_rw [h2]
        simp only [Pi.smul_apply', h3, homLPSymbol1D_apply, smul_eq_mul, ← Complex.ofReal_mul,
          ← Complex.ofReal_sum, ← Finset.sum_mul, sum_homLP1D_Icc_mul]
      have hMj : M j u = ∑ k ∈ Finset.Icc (j - 2) (j + 2), M k (M j u) := by
        simp only [M, Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply, ← sum_apply,
          ← Lp.fourierMultiplierCLM_sum, hsum_sym]
      conv_lhs => rw [hMj]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← adjoint_inner_right, Lp.adjoint_fourierMultiplierCLM, hstar]
  have hpair_le : ∀ (u v : Lp F 2 (volume : Measure ℝ)),
      ‖⟪u, v⟫_ℂ‖ₑ ≤ 5 * ∫⁻ x, S u x * S v x := fun u v ↦ by
    refine le_of_tendsto' ((continuous_eNorm.tendsto _).comp
      ((tendsto_sum_homLP1D u).inner tendsto_const_nhds)) fun N ↦ ?_
    have hmeas_jk : ∀ j k : ℤ, AEMeasurable (fun x ↦ ‖M j u x‖ₑ * ‖M k v x‖ₑ) :=
      fun j k ↦ (Lp.aestronglyMeasurable _).eNorm.mul (Lp.aestronglyMeasurable _).eNorm
    calc ‖⟪∑ j ∈ Finset.Ioc (-(N : ℤ)) N, M j u, v⟫_ℂ‖ₑ
        = ‖∑ j ∈ Finset.Ioc (-(N : ℤ)) N, ∑ k ∈ Finset.Icc (j - 2) (j + 2),
            ∫ x, ⟪M j u x, M k v x⟫_ℂ‖ₑ := by
          rw [sum_inner]
          refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
          rw [hinner_j]
          simp only [L2.inner_def]
      _ ≤ ∑ j ∈ Finset.Ioc (-(N : ℤ)) N, ∑ k ∈ Finset.Icc (j - 2) (j + 2),
            ∫⁻ x, ‖M j u x‖ₑ * ‖M k v x‖ₑ :=
          (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (eNorm_sum_le _ _).trans
            (Finset.sum_le_sum fun k _ ↦ (eNorm_integral_le_lintegral_eNorm _).trans
              (lintegral_mono fun x ↦ eNorm_inner_le_eNorm _ _)))
      _ = ∫⁻ x, ∑ j ∈ Finset.Ioc (-(N : ℤ)) N, ∑ k ∈ Finset.Icc (j - 2) (j + 2),
            ‖M j u x‖ₑ * ‖M k v x‖ₑ := by
          rw [lintegral_finsetSum' _ fun j _ ↦
            Finset.aemeasurable_fun_sum _ fun k _ ↦ hmeas_jk j k]
          exact Finset.sum_congr rfl fun j _ ↦
            (lintegral_finsetSum' _ fun k _ ↦ hmeas_jk j k).symm
      _ ≤ ∫⁻ x, 5 * (S u x * S v x) := lintegral_mono fun x ↦ banded_sum_Icc_le N _ _
      _ = 5 * ∫⁻ x, S u x * S v x := lintegral_const_mul' _ _ (by finiteness)
  refine (Lp.aestronglyMeasurable f).eLpNorm_le_of_forall_enorm_integral_inner_le (𝕜 := ℂ)
    (q' := q) fun g s hs hgs hg ↦ ?_
  have hg2 : MemLp g 2 volume := hg.mono_exponent_of_measure_support_ne_top hgs hs le_top
  set G := hg2.toLp g
  have hGg : (G : ℝ → F) =ᵐ[volume] g := hg2.coeFn_toLp
  have hpair : ∫ x, ⟪f x, g x⟫_ℂ = ⟪f, G⟫_ℂ := by
    rw [L2.inner_def]
    exact integral_congr_ae (hGg.mono fun x hx ↦ by simp only [hx])
  have hHolder : ∫⁻ x, S f x * S G x ≤ eLpNorm (S f) p volume * eLpNorm (S G) q volume := by
    have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm_of_pos (μ := volume) (p := p) (q := q)
      (r := 1) (fun a b : ℝ≥0∞ ↦ a * b) 1 (f := S f) (g := S G)
      (fun _ _ ↦ ((hS f).mul (hS G)).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by simp) zero_lt_one
    rw [eLpNorm_one_eq_lintegral_eNorm (f := fun x ↦ S f x * S G x)
      ((hS f).mul (hS G)).aestronglyMeasurable] at h
    simpa only [eNorm_eq_self, one_mul] using h
  have hSG : eLpNorm (S G) q volume ≤ C * eLpNorm g q volume := by
    rw [← eLpNorm_congr_ae hGg]
    exact hC G
  rw [hpair]
  calc ‖⟪f, G⟫_ℂ‖ₑ ≤ 5 * ∫⁻ x, S f x * S G x := hpair_le f G
    _ ≤ 5 * (eLpNorm (S f) p volume * (C * eLpNorm g q volume)) := by
        gcongr
        exact hHolder.trans (by gcongr)
    _ = ↑(5 * C) * eLpNorm (S f) p volume * eLpNorm g q volume := by
        push_cast
        ring

end HomLP1D

end TauCeti.PDE
