module

public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
public import TauCeti.Analysis.Fourier.L2Multiplier.DilationLimit
public import TauCeti.Analysis.Fourier.L2Multiplier.L1
public import TauCeti.Analysis.Fourier.L2Multiplier.Operator
public import TauCeti.Analysis.Fourier.L2Multiplier.SquareIntegrableSymbol

import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.RieszTransform.Basic
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Function.Lp.Product
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Vector-Valued Frequency Projections onto Equal-Sidelength Cubes

Proves the `L^p → ℓ^p(L^p)` inequality (`vector_cube_projection_le`, `2 ≤ p < ∞`) for sharp
frequency projections onto pairwise disjoint-interior equal-sidelength closed cubes in
`EuclideanSpace ℝ (Fin d)`, via the uniform single-cube `L^p` bound
(`exists_eLpNorm_cubeFreqProj_le`, `1 < p < ∞`) and the bounded-overlap smooth affine multiplier
estimate (`smooth_multiplier_lp_sum_le`, `smooth_affine_lp_sum_le`, `smooth_affine_linfty_le`).

## Main declarations

- `PaperLib.MeasureTheory.closedCube`: closed coordinate cube `{ξ | ∀ i, |ξ i - a i| ≤ r}`.
- `PaperLib.MeasureTheory.cubeIndicatorSymbol`: `L^∞` indicator symbol of a closed coordinate
  cube.
- `PaperLib.MeasureTheory.cubeFreqProj`: sharp Fourier frequency projection onto `closedCube a r`
  on `L²`.
- `PaperLib.MeasureTheory.smoothCubeSymbol`: smooth Schwartz bump adapted to `closedCube a r`
  (`r > 0`).
- `PaperLib.MeasureTheory.smoothCubeFreqProj`: smooth Fourier multiplier adapted to
  `closedCube a r`.
- `PaperLib.MeasureTheory.intervalFreqProj`: sharp 1D frequency projection onto `[a, b]` on `L²(ℝ)`.
- `PaperLib.MeasureTheory.exists_eLpNorm_intervalFreqProj_le`: uniform `L^p` bound for 1D
  interval projections (`1 < p < ∞`).
- `PaperLib.MeasureTheory.exists_eLpNorm_cubeFreqProj_le`: uniform `L^p` bound for a single
  sharp cube projection (`1 < p < ∞`).
- `PaperLib.MeasureTheory.smooth_multiplier_lp_sum_le`: general bounded-overlap smooth
  multiplier vector inequality (`2 ≤ p < ∞`) via Riesz–Thorin interpolation.
- `PaperLib.MeasureTheory.smooth_affine_lp_sum_le`: bounded-overlap smooth affine multiplier
  vector inequality (`2 ≤ p < ∞`).
- `PaperLib.MeasureTheory.smooth_affine_linfty_le`: `L^∞` endpoint for smooth affine multipliers.
- `PaperLib.MeasureTheory.vector_cube_projection_le`: uniform `L^p → ℓ^p(L^p)` cube projection
  inequality (`2 ≤ p < ∞`).
- `PaperLib.MeasureTheory.vector_cube_projection_singleton`: non-vacuity witness for a singleton
  cube family.

## References

- J. L. Rubio de Francia, *A Littlewood–Paley inequality for arbitrary intervals*,
  Rev. Mat. Iberoam. **1** (1985), no. 2, 1–14, DOI:10.4171/rmi/7.
- J. Bourgain and C. Demeter, *The proof of the l^2 decoupling conjecture*,
  Ann. of Math. (2) **182** (2015), no. 1, 351–389, DOI:10.4007/annals.2015.182.1.9.
- L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Grad. Texts in Math. **250**,
  Springer, 2014, DOI:10.1007/978-1-4939-1230-8.
- C. Demeter, *Fourier Restriction, Decoupling, and Applications*,
  Cambridge Stud. Adv. Math. **184**, Cambridge Univ. Press, 2019,
  DOI:10.1017/9781108584401.
* Changkeun Oh, *On decoupling and restriction estimates*, arXiv:2503.14276 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace
  ComplexInnerProductSpace Convolution Topology
open FourierTransform MeasureTheory Filter Set ContinuousLinearMap

namespace PaperLib.MeasureTheory

private theorem memLp_indicator_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : MeasurableSet s) : MemLp (s.indicator fun _ : α ↦ (1 : ℂ)) ∞ μ :=
  memLp_top_of_bound (aestronglyMeasurable_const.indicator hs) 1
    (Eventually.of_forall fun x ↦ by by_cases h : x ∈ s <;> simp [h])

private abbrev Ed (d : ℕ) := EuclideanSpace ℝ (Fin d)

private abbrev L2d (d : ℕ) := Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))

private abbrev L2R := Lp ℂ 2 (volume : Measure ℝ)

private abbrev indLp {V : Type*} [MeasureSpace V] {s : Set V}
    (hs : MeasurableSet s) : Lp ℂ ∞ (volume : Measure V) :=
  (memLp_indicator_one hs).toLp _

/-! ### Closed cubes and sharp cube frequency projections -/

section Cubes
variable {d : ℕ}

/-- The closed coordinate cube `{ξ | ∀ i, |ξ i - a i| ≤ r}` centered at `a` of sidelength `2 r`. -/
def closedCube (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {ξ | ∀ i, |ξ i - a i| ≤ r}

@[grind =]
theorem mem_closedCube_iff {a ξ : EuclideanSpace ℝ (Fin d)} {r : ℝ} :
    ξ ∈ closedCube a r ↔ ∀ i, |ξ i - a i| ≤ r := Iff.rfl

theorem isClosed_closedCube (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) : IsClosed (closedCube a r) := by
  rw [show closedCube a r = ⋂ i : Fin d, {ξ : Ed d | |ξ i - a i| ≤ r} by ext ξ; simp [closedCube]]
  exact isClosed_iInter fun i ↦
    isClosed_le ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).sub continuous_const).abs
      continuous_const

theorem measurableSet_closedCube (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    MeasurableSet (closedCube a r) := (isClosed_closedCube a r).measurableSet

theorem isCompact_closedCube (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    IsCompact (closedCube a r) := by
  refine (isCompact_closedBall a (Real.sqrt d * max r 0)).of_isClosed_subset
    (isClosed_closedCube a r) fun ξ hξ ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq,
    ← Real.sqrt_sq (le_max_right r 0), ← Real.sqrt_mul (Nat.cast_nonneg d)]
  refine Real.sqrt_le_sqrt <| (Finset.sum_le_sum (g := fun _ : Fin d ↦ (max r 0) ^ 2)
    fun i _ ↦ ?_).trans_eq (by simp)
  simpa [Real.norm_eq_abs] using sq_le_sq'
    (by linarith [abs_nonneg (ξ i - a i), (hξ i).trans (le_max_left r 0)])
    ((hξ i).trans (le_max_left r 0))

/-- Non-vacuity witness: the center of a closed cube of nonnegative radius belongs to the cube. -/
theorem self_mem_closedCube (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    a ∈ closedCube a r := fun _ ↦ by simpa using hr

/-- Non-vacuity witness: in positive dimension, every closed cube omits some point. -/
theorem exists_notMem_closedCube (hd : 0 < d) (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ∃ ξ, ξ ∉ closedCube a r := by
  refine ⟨a + WithLp.toLp 2 (fun _ : Fin d ↦ max r 0 + 1), ?_⟩
  rw [mem_closedCube_iff]; push Not
  exact ⟨⟨0, hd⟩, by
    simpa [abs_of_nonneg (by positivity : 0 ≤ max r 0 + 1)] using
      lt_of_le_of_lt (le_max_left r 0) (lt_add_one _)⟩

/-- The `L^∞` indicator symbol `χ_{closedCube a r}` in `EuclideanSpace ℝ (Fin d)`. -/
def cubeIndicatorSymbol (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (memLp_top_of_bound (aestronglyMeasurable_const.indicator (measurableSet_closedCube a r)) 1
    (Eventually.of_forall fun x ↦ by by_cases h : x ∈ closedCube a r <;> simp [h])).toLp
    ((closedCube a r).indicator fun _ ↦ (1 : ℂ))

theorem coeFn_cubeIndicatorSymbol (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ⇑(cubeIndicatorSymbol a r) =ᵐ[volume] (closedCube a r).indicator fun _ ↦ (1 : ℂ) :=
  MemLp.coeFn_toLp _

theorem norm_cubeIndicatorSymbol_le (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ‖cubeIndicatorSymbol a r‖ ≤ 1 := by
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one (eLpNormEssSup_le_of_ae_bound ?_)
  filter_upwards [coeFn_cubeIndicatorSymbol a r] with ξ hξ
  rw [hξ]; by_cases h : ξ ∈ closedCube a r <;> simp [h]

/-- The sharp Fourier frequency projection onto `closedCube a r` on `L²(ℝ^d)`. -/
def cubeFreqProj (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  Lp.fourierMultiplierCLM ℂ (cubeIndicatorSymbol a r)

theorem cubeFreqProj_def (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    cubeFreqProj a r = Lp.fourierMultiplierCLM ℂ (cubeIndicatorSymbol a r) := by rfl

@[simp]
theorem fourier_cubeFreqProj (a : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    𝓕 (cubeFreqProj a r f) =
      (cubeIndicatorSymbol a r • 𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
  Lp.fourier_fourierMultiplierCLM _ f

theorem norm_cubeFreqProj_le (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) : ‖cubeFreqProj a r‖ ≤ 1 :=
  (Lp.norm_fourierMultiplierCLM_le _).trans (norm_cubeIndicatorSymbol_le a r)

@[simp]
theorem cubeFreqProj_cubeFreqProj (a : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    cubeFreqProj a r (cubeFreqProj a r f) = cubeFreqProj a r f := by
  rw [cubeFreqProj_def, Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply]; congr 2; apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := ∞) (cubeIndicatorSymbol a r) (cubeIndicatorSymbol a r),
    coeFn_cubeIndicatorSymbol a r] with ξ hmul hχ
  rw [hmul, Pi.smul_apply', hχ, smul_eq_mul]; by_cases h : ξ ∈ closedCube a r <;> simp [h]

/-- On Schwartz functions, `𝓕 (cubeFreqProj a r (f.toLp 2))` agrees a.e. with `χ_q · 𝓕 f`. -/
theorem coeFn_fourier_cubeFreqProj_toLp_schwartz (a : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ⇑(𝓕 (cubeFreqProj a r (f.toLp 2 volume)) :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) =ᵐ[volume]
      fun ξ ↦ (closedCube a r).indicator (fun _ ↦ (1 : ℂ)) ξ * 𝓕 (f : _ → ℂ) ξ := by
  rw [fourier_cubeFreqProj, SchwartzMap.toLp_fourier_eq]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (cubeIndicatorSymbol a r) ((𝓕 f).toLp 2 volume),
    coeFn_cubeIndicatorSymbol a r, SchwartzMap.coeFn_toLp (𝓕 f) two_ne_zero volume] with ξ h₁ h₂ h₃
  rw [h₁, Pi.smul_apply', h₂, h₃, smul_eq_mul, SchwartzMap.fourier_coe]

end Cubes

/-! ### Smooth tensor-product cube bump and affine Schwartz symbols -/

section SmoothBump

/-- Canonical 1D smooth bump function equal to `1` on `[-1, 1]` and supported in `(-3/2, 3/2)`. -/
def unitCubeBump1D : ContDiffBump (0 : ℝ) :=
  { rIn := 1, rOut := 3 / 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }

theorem unitCubeBump1D_eq_one {t : ℝ} (ht : |t| ≤ 1) : unitCubeBump1D t = 1 :=
  unitCubeBump1D.one_of_mem_closedBall (by simpa [unitCubeBump1D, Real.dist_eq] using ht)

theorem unitCubeBump1D_eq_zero {t : ℝ} (ht : 3 / 2 ≤ |t|) : unitCubeBump1D t = 0 := by
  by_contra h
  have hmem : t ∈ Metric.ball (0 : ℝ) unitCubeBump1D.rOut :=
    unitCubeBump1D.support_eq ▸ Function.mem_support.2 h
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hmem; exact not_lt.2 ht hmem

/-- Canonical smooth tensor-product bump equal to `1` on `closedCube 0 1` and vanishing outside
`closedCube 0 (3 / 2)`. -/
def cubeBumpSchwartz (d : ℕ) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  HasCompactSupport.toSchwartzMap
    (f := fun ξ : EuclideanSpace ℝ (Fin d) ↦ ((∏ i : Fin d, unitCubeBump1D (ξ i) : ℝ) : ℂ))
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedCube (0 : _) (3 / 2))
      fun ξ hξ i ↦ by
        rw [Function.mem_support, Complex.ofReal_ne_zero] at hξ
        rw [PiLp.zero_apply, sub_zero]; by_contra hgt; push Not at hgt
        exact hξ (Finset.prod_eq_zero (Finset.mem_univ i) (unitCubeBump1D_eq_zero hgt.le)))
    (Complex.ofRealCLM.contDiff.comp <|
      contDiff_prod (t := Finset.univ)
        (f := fun i (ξ : EuclideanSpace ℝ (Fin d)) ↦ unitCubeBump1D (ξ i)) fun i _ ↦
        unitCubeBump1D.contDiff.comp
          (PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff)

@[simp, grind =]
theorem cubeBumpSchwartz_apply (d : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    cubeBumpSchwartz d ξ = ((∏ i : Fin d, unitCubeBump1D (ξ i) : ℝ) : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ ξ

theorem cubeBumpSchwartz_eq_one_of_mem_closedCube {d : ℕ} {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : ξ ∈ closedCube 0 1) : cubeBumpSchwartz d ξ = 1 := by
  rw [cubeBumpSchwartz_apply,
    Finset.prod_eq_one fun i _ ↦ unitCubeBump1D_eq_one (by simpa using hξ i), Complex.ofReal_one]

theorem cubeBumpSchwartz_eq_zero_of_exists_ge {d : ℕ} {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : ∃ i, 3 / 2 ≤ |ξ i|) : cubeBumpSchwartz d ξ = 0 := by
  obtain ⟨i, hi⟩ := hξ
  rw [cubeBumpSchwartz_apply, Finset.prod_eq_zero (Finset.mem_univ i) (unitCubeBump1D_eq_zero hi),
    Complex.ofReal_zero]

theorem norm_cubeBumpSchwartz_le_one (d : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖cubeBumpSchwartz d ξ‖ ≤ 1 := by
  rw [cubeBumpSchwartz_apply, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ unitCubeBump1D.nonneg)]
  exact Finset.prod_le_one₀ (fun _ _ ↦ unitCubeBump1D.nonneg) (fun _ _ ↦ unitCubeBump1D.le_one)

/-- Affine pullback `ξ ↦ φ (A ξ + b)` of a Schwartz function `φ : 𝓢(E, ℂ)`. -/
def affineSchwartz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : 𝓢(E, ℂ)) (A : E ≃L[ℝ] E) (b : E) : 𝓢(E, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A (φ.compSubConstCLM ℂ (-b))

@[simp, grind =]
theorem affineSchwartz_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : 𝓢(E, ℂ)) (A : E ≃L[ℝ] E) (b ξ : E) :
    affineSchwartz φ A b ξ = φ (A ξ + b) := by simp [affineSchwartz, sub_neg_eq_add]

/-- Smooth bump symbol adapted to `closedCube a r` (`r > 0`). -/
def smoothCubeSymbol {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  affineSchwartz (cubeBumpSchwartz d)
    (ContinuousLinearEquiv.smulLeft (Units.mk0 r⁻¹ (inv_ne_zero hr.ne'))) (-(r⁻¹ • a))

@[simp, grind =]
theorem smoothCubeSymbol_apply {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    smoothCubeSymbol a hr ξ = cubeBumpSchwartz d (r⁻¹ • (ξ - a)) := by
  simp [smoothCubeSymbol, sub_eq_add_neg]

theorem smoothCubeSymbol_eq_one_of_mem_closedCube {d : ℕ} {a ξ : EuclideanSpace ℝ (Fin d)}
    {r : ℝ} (hr : 0 < r) (hξ : ξ ∈ closedCube a r) : smoothCubeSymbol a hr ξ = 1 := by
  rw [smoothCubeSymbol_apply]; refine cubeBumpSchwartz_eq_one_of_mem_closedCube fun i ↦ ?_
  simp only [PiLp.zero_apply, sub_zero, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_mul,
    abs_inv, abs_of_pos hr]
  rw [inv_mul_le_iff₀ hr, mul_one]; exact hξ i

theorem norm_smoothCubeSymbol_le_one {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (ξ : EuclideanSpace ℝ (Fin d)) : ‖smoothCubeSymbol a hr ξ‖ ≤ 1 := by
  rw [smoothCubeSymbol_apply]; exact norm_cubeBumpSchwartz_le_one d _

/-- Smooth Fourier multiplier on `L²(ℝ^d)` adapted to `closedCube a r` (`r > 0`). -/
def smoothCubeFreqProj {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  Lp.fourierMultiplierCLM ℂ ((smoothCubeSymbol a hr).toLp ∞ volume)

theorem smoothCubeFreqProj_def {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    smoothCubeFreqProj a hr =
      Lp.fourierMultiplierCLM ℂ ((smoothCubeSymbol a hr).toLp ∞ volume) := by rfl

theorem cubeFreqProj_smoothCubeFreqProj {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 < r) (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    cubeFreqProj a r (smoothCubeFreqProj a hr f) = cubeFreqProj a r f := by
  rw [cubeFreqProj_def, smoothCubeFreqProj_def, Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply]
  congr 2; apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := ∞) (cubeIndicatorSymbol a r)
      ((smoothCubeSymbol a hr).toLp ∞ volume), coeFn_cubeIndicatorSymbol a r,
    SchwartzMap.coeFn_toLp (smoothCubeSymbol a hr) ENNReal.top_ne_zero volume] with ξ hmul hχ hψ
  rw [hmul, Pi.smul_apply', hχ, hψ, smul_eq_mul]
  by_cases h : ξ ∈ closedCube a r <;> simp [h, smoothCubeSymbol_eq_one_of_mem_closedCube hr]

end SmoothBump

/-! ### Step 1a: 1D interval frequency projections via the Hilbert transform -/

section OneDimInterval

/-- The `L^∞` indicator symbol `χ_{[a, b]}` on `ℝ`. -/
def intervalIndicatorSymbol (a b : ℝ) : Lp ℂ ∞ (volume : Measure ℝ) :=
  (memLp_top_of_bound (aestronglyMeasurable_const.indicator (measurableSet_Icc (a := a) (b := b))) 1
    (Eventually.of_forall fun x ↦ by by_cases h : x ∈ Icc a b <;> simp [h])).toLp
    ((Icc a b).indicator fun _ ↦ (1 : ℂ))

theorem coeFn_intervalIndicatorSymbol (a b : ℝ) :
    ⇑(intervalIndicatorSymbol a b) =ᵐ[volume] (Icc a b).indicator fun _ ↦ (1 : ℂ) :=
  MemLp.coeFn_toLp _

/-- The sharp 1D frequency projection onto `[a, b]` on `L²(ℝ)`. -/
def intervalFreqProj (a b : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.fourierMultiplierCLM ℂ (intervalIndicatorSymbol a b)

theorem intervalFreqProj_def (a b : ℝ) :
    intervalFreqProj a b = Lp.fourierMultiplierCLM ℂ (intervalIndicatorSymbol a b) := by rfl

private def halfLineFreqProj (a : ℝ) : L2R →L[ℂ] L2R :=
  Lp.fourierMultiplierCLM ℂ (indLp (measurableSet_Ici (a := a)))

private theorem memLp_modSymbolFun (a : ℝ) :
    MemLp (fun x : ℝ ↦ (𝐞 (x * a) : ℂ)) ∞ (volume : Measure ℝ) :=
  memLp_top_of_bound ((continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
    (continuous_id.mul continuous_const))).aestronglyMeasurable) 1
    (Eventually.of_forall fun _ ↦ by simp)

private def modulationCLM (a : ℝ) : L2R →L[ℂ] L2R :=
  (lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL volume ∞ 2 2 ((memLp_modSymbolFun a).toLp _)

private theorem coeFn_modulationCLM (a : ℝ) (f : L2R) :
    ⇑(modulationCLM a f) =ᵐ[volume] fun x : ℝ ↦ (𝐞 (x * a) : ℂ) * f x := by
  filter_upwards [(lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder (r := 2)
      ((memLp_modSymbolFun a).toLp _) f, (memLp_modSymbolFun a).coeFn_toLp] with x h₁ h₂
  simp [modulationCLM, h₁, h₂]

private theorem eLpNorm_modulationCLM (a : ℝ) (f : L2R) (p : ℝ≥0∞) :
    eLpNorm (modulationCLM a f) p volume = eLpNorm f p volume :=
  (eLpNorm_congr_ae (coeFn_modulationCLM a f)).trans <| eLpNorm_congr_norm_ae
    ((memLp_modSymbolFun a).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Lp.aestronglyMeasurable f) (Eventually.of_forall fun _ ↦ by simp)

private theorem fourier_modulationCLM (a : ℝ) (f : L2R) :
    𝓕 (modulationCLM a f) = Lp.compMeasurePreservingₗᵢ ℂ (fun ξ : ℝ ↦ ξ - a)
      (measurePreserving_sub_right volume a) (𝓕 f) := by
  have hmp := measurePreserving_sub_right (volume : Measure ℝ) a
  refine DenseRange.induction_on (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2)
    (μ := volume) ENNReal.ofNat_ne_top) f
    (isClosed_eq ((fourierCLM ℂ _).comp (modulationCLM a)).cont
      (((Lp.compMeasurePreservingₗᵢ ℂ _ hmp).toContinuousLinearMap).comp (fourierCLM ℂ _)).cont)
    fun φ ↦ ?_
  change 𝓕 (modulationCLM a (φ.toLp 2 volume)) =
    Lp.compMeasurePreservingₗᵢ ℂ _ hmp (𝓕 (φ.toLp 2 volume))
  set g : ℝ → ℂ := fun x ↦ (𝐞 (x * a) : ℂ) * φ x
  have hgm := (memLp_modSymbolFun a).aestronglyMeasurable.mul φ.continuous.aestronglyMeasurable
  have hg_int : Integrable g volume :=
    φ.integrable.norm.mono' hgm (Eventually.of_forall fun _ ↦ by simp [g])
  have hg_mem2 : MemLp g 2 volume :=
    (φ.memLp 2 two_ne_zero volume).norm.mono' hgm (Eventually.of_forall fun _ ↦ by simp [g])
  have hmod : modulationCLM a (φ.toLp 2 volume) = hg_mem2.toLp g := Lp.ext <| by
    filter_upwards [coeFn_modulationCLM a (φ.toLp 2 volume),
      SchwartzMap.coeFn_toLp φ two_ne_zero volume, hg_mem2.coeFn_toLp] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
  rw [hmod, Lp.compMeasurePreservingₗᵢ_apply]; apply Lp.ext
  filter_upwards [hg_int.coeFn_fourier_toLp hg_mem2,
    Lp.coeFn_compMeasurePreserving (𝓕 (φ.toLp 2 volume)) hmp,
    hmp.quasiMeasurePreserving.ae_eq_comp
      (SchwartzMap.coeFn_toLp (𝓕 φ) two_ne_zero volume)] with ξ h₁ h₂ h₃
  rw [h₁, h₂, Function.comp_apply, SchwartzMap.toLp_fourier_eq]
  rw [Function.comp_apply] at h₃; rw [h₃, SchwartzMap.fourier_coe,
    show g = fun x : ℝ ↦ 𝐞 ⟪x, a⟫ • (φ : ℝ → ℂ) x from
      funext fun x ↦ by simp [g, Circle.smul_def, mul_comm], TauCeti.fourier_fourierChar_smul]; rfl

private theorem halfLineFreqProj_eq_conj (a : ℝ) :
    halfLineFreqProj a = modulationCLM a ∘L halfLineFreqProj 0 ∘L modulationCLM (-a) := by
  refine (Lp.eq_fourierMultiplierCLM_iff.2 fun f ↦ ?_).symm
  rw [comp_apply, comp_apply, fourier_modulationCLM, halfLineFreqProj,
    Lp.fourier_fourierMultiplierCLM, fourier_modulationCLM,
    Lp.compMeasurePreservingₗᵢ_apply, Lp.compMeasurePreservingₗᵢ_apply]; apply Lp.ext
  have hsub := measurePreserving_sub_right (volume : Measure ℝ) a
  have hneg := measurePreserving_sub_right (volume : Measure ℝ) (-a)
  set m0 := indLp (measurableSet_Ici (a := (0 : ℝ)))
  filter_upwards [Lp.coeFn_compMeasurePreserving
      ((m0 • Lp.compMeasurePreserving _ hneg (𝓕 f) : L2R)) hsub,
    hsub.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_lpSMul (r := 2) m0 (Lp.compMeasurePreserving _ hneg (𝓕 f))),
    hsub.quasiMeasurePreserving.ae_eq_comp
      (memLp_indicator_one (measurableSet_Ici (a := (0 : ℝ)))).coeFn_toLp,
    hsub.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving (𝓕 f) hneg),
    Lp.coeFn_lpSMul (r := 2) (indLp (measurableSet_Ici (a := a))) (𝓕 f),
    (memLp_indicator_one (measurableSet_Ici (a := a))).coeFn_toLp] with ξ h₁ h₂ h₃ h₄ h₅ h₆
  simp only [Function.comp_apply] at h₁ h₂ h₃ h₄
  rw [h₁, h₂, Pi.smul_apply', h₃, h₄, sub_neg_eq_add, sub_add_cancel, h₅, Pi.smul_apply', h₆]
  by_cases hξ : a ≤ ξ
  · simp [Set.mem_Ici, hξ, sub_nonneg.2 hξ]
  · simp [Set.mem_Ici, hξ, show ¬ (0 : ℝ) ≤ ξ - a from fun h ↦ hξ (sub_nonneg.1 h)]

private theorem halfLineFreqProj_zero_eq :
    halfLineFreqProj 0 = (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ L2R +
      (Complex.I / 2 : ℂ) • TauCeti.rieszTransform ℂ (1 : ℝ) := by
  refine (Lp.eq_fourierMultiplierCLM_iff.2 fun f ↦ ?_).symm
  rw [add_apply, smul_apply, smul_apply, id_apply]
  change fourierCLM ℂ L2R ((1 / 2 : ℂ) • f +
    (Complex.I / 2 : ℂ) • TauCeti.rieszTransform ℂ (1 : ℝ) f) = _
  rw [map_add, map_smul, map_smul, fourierCLM_apply, fourierCLM_apply,
    TauCeti.fourier_rieszTransform]; apply Lp.ext
  filter_upwards [Lp.coeFn_add ((1 / 2 : ℂ) • (𝓕 f : L2R))
      ((Complex.I / 2 : ℂ) • (TauCeti.rieszSymbolLp (1 : ℝ) • 𝓕 f)),
    Lp.coeFn_smul (1 / 2 : ℂ) (𝓕 f : L2R),
    Lp.coeFn_smul (Complex.I / 2 : ℂ) (TauCeti.rieszSymbolLp (1 : ℝ) • 𝓕 f),
    Lp.coeFn_lpSMul (r := 2) (TauCeti.rieszSymbolLp (1 : ℝ)) (𝓕 f),
    TauCeti.coeFn_rieszSymbolLp (1 : ℝ),
    Lp.coeFn_lpSMul (r := 2) (indLp (measurableSet_Ici (a := (0 : ℝ)))) (𝓕 f),
    (memLp_indicator_one (measurableSet_Ici (a := (0 : ℝ)))).coeFn_toLp,
    Measure.ae_ne (volume : Measure ℝ) (0 : ℝ)]
    with ξ hadd hs1 hs2 hrm hr hχm hχ hne
  simp only [Pi.add_apply, Pi.smul_apply, Pi.smul_apply', smul_eq_mul] at *
  rw [hadd, hs1, hs2, hrm, hr, hχm, hχ, TauCeti.rieszSymbol_apply]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [show (⟪ξ, (1 : ℝ)⟫ / ‖ξ‖ : ℝ) = -1 by
      simp [RCLike.inner_apply, Real.norm_eq_abs, abs_of_neg h, div_neg, div_self hne],
      Set.indicator_of_notMem (not_le.2 h)]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  · rw [show (⟪ξ, (1 : ℝ)⟫ / ‖ξ‖ : ℝ) = 1 by
      simp [RCLike.inner_apply, Real.norm_eq_abs, abs_of_pos h, div_self hne],
      Set.indicator_of_mem h.le]; push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- Uniform `L^p` bound for 1D interval frequency projections (`1 < p < ∞`). -/
theorem exists_eLpNorm_intervalFreqProj_le {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (a b : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)),
      eLpNorm (intervalFreqProj a b f) p volume ≤ C * eLpNorm f p volume := by
  obtain ⟨CR, hCR⟩ := TauCeti.exists_eLpNorm_rieszTransform_le (E := ℝ) (F := ℂ) hp hp_top
  have hhalf (a : ℝ) (f : L2R) : eLpNorm (halfLineFreqProj a f) p volume ≤
      ((1 / 2 + CR / 2 : ℝ≥0) : ℝ≥0∞) * eLpNorm f p volume := by
    rw [halfLineFreqProj_eq_conj a, comp_apply, comp_apply, eLpNorm_modulationCLM]
    set g := modulationCLM (-a) f
    suffices eLpNorm (halfLineFreqProj 0 g) p volume ≤
        ((1 / 2 + CR / 2 : ℝ≥0) : ℝ≥0∞) * eLpNorm g p volume by
      exact this.trans_eq (by rw [eLpNorm_modulationCLM])
    rw [halfLineFreqProj_zero_eq, add_apply, smul_apply, smul_apply, id_apply,
      eLpNorm_congr_ae (Lp.coeFn_add _ _)]
    refine (eLpNorm_add_le hp.le).trans ?_
    rw [eLpNorm_congr_ae (Lp.coeFn_smul _ _), eLpNorm_congr_ae (Lp.coeFn_smul _ _),
      eLpNorm_const_smul, eLpNorm_const_smul,
      show ‖(1 / 2 : ℂ)‖ₑ = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by
        rw [eNorm_eq_nnNorm, ENNReal.coe_inj]; ext; norm_num,
      show ‖(Complex.I / 2 : ℂ)‖ₑ = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by
        rw [eNorm_eq_nnNorm, ENNReal.coe_inj]; ext; norm_num]
    exact (add_le_add le_rfl (mul_le_mul_right (by simpa using hCR (1 : ℝ) g) _)).trans_eq
      (by push_cast [div_eq_mul_inv]; ring)
  refine ⟨1 + CR, fun a b f ↦ ?_⟩
  by_cases hab : a ≤ b
  · have hsym : intervalIndicatorSymbol a b =
        indLp (measurableSet_Ici (a := a)) - indLp (measurableSet_Ici (a := b)) := Lp.ext <| by
      filter_upwards [coeFn_intervalIndicatorSymbol a b,
        Lp.coeFn_sub (indLp (measurableSet_Ici (a := a))) (indLp (measurableSet_Ici (a := b))),
        (memLp_indicator_one (measurableSet_Ici (a := a))).coeFn_toLp,
        (memLp_indicator_one (measurableSet_Ici (a := b))).coeFn_toLp,
        Measure.ae_ne (volume : Measure ℝ) b] with ξ h1 h2 h3 h4 hneb
      rw [h1, h2, Pi.sub_apply, h3, h4]
      by_cases hξa : a ≤ ξ
      · by_cases hξb : ξ ≤ b
        · simp [Set.mem_Icc, Set.mem_Ici, hξa, hξb, not_le.2 (lt_of_le_of_ne hξb hneb)]
        · simp [Set.mem_Icc, Set.mem_Ici, hξa, hξb, (not_le.1 hξb).le]
      · simp [Set.mem_Icc, Set.mem_Ici, hξa, show ¬ b ≤ ξ from fun h ↦ hξa (hab.trans h)]
    have hsub : intervalFreqProj a b f = halfLineFreqProj a f - halfLineFreqProj b f := by
      rw [intervalFreqProj_def, hsym, sub_eq_add_neg, Lp.fourierMultiplierCLM_add,
        ← neg_one_smul ℂ (indLp (measurableSet_Ici (a := b))), Lp.fourierMultiplierCLM_smul,
        add_apply, smul_apply, neg_one_smul ℂ, ← sub_eq_add_neg]; rfl
    rw [hsub, eLpNorm_congr_ae (Lp.coeFn_sub _ _)]
    refine (eLpNorm_sub_le hp.le).trans ((add_le_add (hhalf a f) (hhalf b f)).trans_eq ?_)
    rw [← add_mul, ← ENNReal.coe_add,
      show (1 / 2 + CR / 2 : ℝ≥0) + (1 / 2 + CR / 2 : ℝ≥0) = 1 + CR by ext; push_cast; ring]
  · have hzero : intervalIndicatorSymbol a b = 0 := Lp.ext <| by
      filter_upwards [coeFn_intervalIndicatorSymbol a b,
        Lp.coeFn_zero ℂ ∞ (volume : Measure ℝ)] with ξ h1 h2
      rw [h1, h2, Pi.zero_apply, Set.Icc_eq_empty hab, Set.indicator_empty]
    rw [intervalFreqProj_def, hzero, Lp.fourierMultiplierCLM_zero, zero_apply,
      eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)), eLpNorm_zero]; exact bot_le

end OneDimInterval

/-! ### Step 1b: Coordinate slicing and uniform `L^p` bound for a sharp cube projection -/

section CubeSingleLp

private theorem adjoint_fourierMultiplierCLM_indicator {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : Set E} (hs : MeasurableSet s) :
    ContinuousLinearMap.adjoint (Lp.fourierMultiplierCLM ℂ (indLp hs)) =
      Lp.fourierMultiplierCLM ℂ (indLp hs) := by
  rw [Lp.adjoint_fourierMultiplierCLM]; congr 1; apply Lp.ext
  filter_upwards [Lp.coeFn_star (indLp hs), (memLp_indicator_one hs).coeFn_toLp] with ξ h1 h2
  rw [h1, Pi.star_apply, h2]; by_cases h : ξ ∈ s <;> simp [h]

private theorem ae_eq_zero_of_forall_intervalIntegral_rat {h : ℝ → ℂ} (hh : MemLp h 2 volume)
    (hq : ∀ q : ℚ, ∫ t in (0 : ℝ)..(q : ℝ), h t = 0) : h =ᵐ[volume] 0 := by
  have hloc := hh.locallyIntegrable one_le_two
  have hF0 : (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, h t) = fun _ ↦ 0 := Rat.denseRange_cast.equalizer
    (intervalIntegral.continuous_primitive (fun _ _ ↦ intervalIntegrable_iff.2
      ((hloc.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)) 0)
    continuous_const (funext hq)
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hloc] with x hx
  exact (hx 0).unique (show HasDerivAt (fun x ↦ ∫ t in (0 : ℝ)..x, h t) 0 x by
    rw [hF0]; exact hasDerivAt_const x (0 : ℂ))

private def coordSplitEquiv {n : ℕ} (i : Fin (n + 1)) : Ed (n + 1) ≃ᵐ Ed n × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).trans
      (MeasurableEquiv.prodComm.trans
        (MeasurableEquiv.prodCongr (MeasurableEquiv.toLp 2 (Fin n → ℝ)) (MeasurableEquiv.refl ℝ))))

private theorem measurePreserving_coordSplitEquiv {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving (coordSplitEquiv i) volume (volume.prod volume) :=
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm.prod
    (MeasurePreserving.id (volume : Measure ℝ))).comp
    ((Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (Fin n → ℝ)))).comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).comp
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1)))))

private theorem inner_coordSplitEquiv_symm {n : ℕ} (i : Fin (n + 1)) (y η : Ed n) (t τ : ℝ) :
    ⟪(coordSplitEquiv i).symm (y, t), (coordSplitEquiv i).symm (η, τ)⟫ = ⟪y, η⟫ + t * τ := by
  have hs (z : Ed n) (s : ℝ) :
      (coordSplitEquiv i).symm (z, s) = WithLp.toLp 2 (i.insertNth s (WithLp.ofLp z)) := rfl
  simp only [hs, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fin.sum_univ_succAbove _ i, add_comm]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun j _ ↦ by simp [Fin.insertNth_apply_succAbove])
    (by simp [Fin.insertNth_apply_same, mul_comm])

private def tensorL2 {n : ℕ} (i : Fin (n + 1)) (v₁ : L2d n) (v₂ : L2R) : L2d (n + 1) :=
  Lp.compMeasurePreservingₗᵢ ℂ (coordSplitEquiv i) (measurePreserving_coordSplitEquiv i)
    (Lp.prodMul v₁ v₂)

private theorem fourier_tensorL2 {n : ℕ} (i : Fin (n + 1)) (v₁ : L2d n) (v₂ : L2R) :
    𝓕 (tensorL2 i v₁ v₂) = tensorL2 i (𝓕 v₁) (𝓕 v₂) := by
  have hmp := measurePreserving_coordSplitEquiv i
  have hcl (w : L2R) : Continuous (fun u : L2d n ↦ tensorL2 i u w) := by
    have hfun : (fun u : L2d n ↦ tensorL2 i u w) =
        ⇑(Lp.compMeasurePreservingₗᵢ ℂ (coordSplitEquiv i) hmp) ∘
          ⇑((Lp.prodMulL (𝕜 := ℂ) (μ := volume) (ν := volume)).flip w) :=
      funext fun u ↦ by
        simp only [Function.comp_apply, ContinuousLinearMap.flip_apply, Lp.prodMulL_apply, tensorL2]
    rw [hfun]
    exact (Lp.compMeasurePreservingₗᵢ ℂ _ hmp).continuous.comp
      ((Lp.prodMulL (𝕜 := ℂ) (μ := volume) (ν := volume)).flip w).continuous
  have hcr (u : L2d n) : Continuous (fun w : L2R ↦ tensorL2 i u w) := by
    have hfun : (fun w : L2R ↦ tensorL2 i u w) =
        ⇑(Lp.compMeasurePreservingₗᵢ ℂ (coordSplitEquiv i) hmp) ∘
          ⇑((Lp.prodMulL (𝕜 := ℂ) (μ := volume) (ν := volume)) u) :=
      funext fun w ↦ by simp only [Function.comp_apply, Lp.prodMulL_apply, tensorL2]
    rw [hfun]
    exact (Lp.compMeasurePreservingₗᵢ ℂ _ hmp).continuous.comp
      ((Lp.prodMulL (𝕜 := ℂ) (μ := volume) (ν := volume)) u).continuous
  refine DenseRange.induction_on (SchwartzMap.denseRange_toLpCLM (E := Ed n) (F := ℂ) (p := 2)
    (μ := volume) ENNReal.ofNat_ne_top) v₁ (isClosed_eq ((fourierCLM ℂ _).continuous.comp (hcl v₂))
      ((hcl (𝓕 v₂)).comp (fourierCLM ℂ _).continuous)) fun φ₁ ↦ ?_
  refine DenseRange.induction_on (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2)
    (μ := volume) ENNReal.ofNat_ne_top) v₂ (isClosed_eq ((fourierCLM ℂ _).continuous.comp (hcr _))
      ((hcr _).comp (fourierCLM ℂ _).continuous)) fun φ₂ ↦ ?_
  change 𝓕 (tensorL2 i (φ₁.toLp 2 volume) (φ₂.toLp 2 volume)) =
    tensorL2 i (𝓕 (φ₁.toLp 2 volume)) (𝓕 (φ₂.toLp 2 volume))
  set g : Ed (n + 1) → ℂ := fun x ↦ φ₁ (coordSplitEquiv i x).1 * φ₂ (coordSplitEquiv i x).2
  have hg_int : Integrable g volume := memLp_one_iff_integrable.1
    ((memLp_one_iff_integrable.2 (φ₁.integrable.mul_prod φ₂.integrable)).comp_measurePreserving hmp)
  have hg_mem2 : MemLp g 2 volume :=
    ((φ₁.memLp 2 two_ne_zero volume).mul_prod
      (φ₂.memLp 2 two_ne_zero volume)).comp_measurePreserving hmp
  have hq1 := Measure.quasiMeasurePreserving_fst.comp hmp.quasiMeasurePreserving
  have hq2 := Measure.quasiMeasurePreserving_snd.comp hmp.quasiMeasurePreserving
  have hten : tensorL2 i (φ₁.toLp 2 volume) (φ₂.toLp 2 volume) = hg_mem2.toLp g := Lp.ext <| by
    rw [tensorL2, Lp.compMeasurePreservingₗᵢ_apply]
    filter_upwards [Lp.coeFn_compMeasurePreserving
        (Lp.prodMul (φ₁.toLp 2 volume) (φ₂.toLp 2 volume)) hmp,
      hmp.quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_prodMul (φ₁.toLp 2 volume) (φ₂.toLp 2 volume)),
      hq1.ae_eq_comp (SchwartzMap.coeFn_toLp φ₁ two_ne_zero volume),
      hq2.ae_eq_comp (SchwartzMap.coeFn_toLp φ₂ two_ne_zero volume), hg_mem2.coeFn_toLp] with
      x h1 h2 h3 h4 h5
    simp only [Function.comp_apply] at h1 h2 h3 h4; rw [h1, h2, h3, h4, h5]
  rw [hten, tensorL2, Lp.compMeasurePreservingₗᵢ_apply]; apply Lp.ext
  filter_upwards [hg_int.coeFn_fourier_toLp hg_mem2,
    Lp.coeFn_compMeasurePreserving (Lp.prodMul (𝓕 (φ₁.toLp 2 volume)) (𝓕 (φ₂.toLp 2 volume))) hmp,
    hmp.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_prodMul (𝓕 (φ₁.toLp 2 volume)) (𝓕 (φ₂.toLp 2 volume))),
    hq1.ae_eq_comp (SchwartzMap.coeFn_toLp (𝓕 φ₁) two_ne_zero volume),
    hq2.ae_eq_comp (SchwartzMap.coeFn_toLp (𝓕 φ₂) two_ne_zero volume)] with ξ h1 h2 h3 h4 h5
  simp only [Function.comp_apply] at h2 h3 h4 h5
  rw [h1, h2, h3, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq, h4, h5,
    SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  set η := (coordSplitEquiv i ξ).1; set τ := (coordSplitEquiv i ξ).2
  have hξ : ξ = (coordSplitEquiv i).symm (η, τ) := ((coordSplitEquiv i).symm_apply_apply ξ).symm
  rw [Real.fourier_eq, ← hmp.symm.integral_comp' (g := fun x ↦ 𝐞 (-⟪x, ξ⟫) • g x)]
  have hint1 : Integrable (fun y : Ed n ↦ (𝐞 (-⟪y, η⟫) : ℂ) * φ₁ y) volume :=
    φ₁.integrable.norm.mono' ((continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
      (continuous_id.inner continuous_const).neg)).mul φ₁.continuous).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ by simp)
  have hint2 : Integrable (fun t : ℝ ↦ (𝐞 (-t * τ) : ℂ) * φ₂ t) volume :=
    φ₂.integrable.norm.mono' ((continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
      (continuous_id.neg.mul continuous_const))).mul φ₂.continuous).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ by simp)
  rw [show (fun p : Ed n × ℝ ↦ 𝐞 (-⟪(coordSplitEquiv i).symm p, ξ⟫) •
        g ((coordSplitEquiv i).symm p)) =
      fun p ↦ ((𝐞 (-⟪p.1, η⟫) : ℂ) * φ₁ p.1) * ((𝐞 (-p.2 * τ) : ℂ) * φ₂ p.2) from
    funext fun ⟨y, t⟩ ↦ by
      simp only [g, MeasurableEquiv.apply_symm_apply]; conv_lhs => rw [hξ]
      rw [inner_coordSplitEquiv_symm, neg_add, AddChar.map_add_eq_mul, Circle.smul_def,
        Circle.coe_mul, neg_mul, smul_eq_mul]; ring,
    integral_prod _ (hint1.mul_prod hint2)]
  simp_rw [integral_const_mul, integral_mul_const]; rw [Real.fourier_eq, Real.fourier_eq]
  exact congrArg₂ (· * ·)
    (integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [Circle.smul_def]))
    (integral_congr_ae (Eventually.of_forall fun t ↦ by
      simp only [Circle.smul_def, smul_eq_mul, RCLike.inner_apply, conj_trivial]
      rw [mul_comm τ t, neg_mul]))

private theorem measurableSet_coordInterval {n : ℕ} (i : Fin (n + 1)) (α β : ℝ) :
    MeasurableSet ((fun ξ : Ed (n + 1) ↦ ξ i) ⁻¹' Icc α β) :=
  measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) i).measurable

private def coordIntervalProj {n : ℕ} (i : Fin (n + 1)) (α β : ℝ) : L2d (n + 1) →L[ℂ] L2d (n + 1) :=
  Lp.fourierMultiplierCLM ℂ (indLp (measurableSet_coordInterval i α β))

private theorem coordIntervalProj_tensorL2 {n : ℕ} (i : Fin (n + 1)) (α β : ℝ)
    (v₁ : L2d n) (v₂ : L2R) :
    coordIntervalProj i α β (tensorL2 i v₁ v₂) = tensorL2 i v₁ (intervalFreqProj α β v₂) := by
  refine (Lp.fourierTransformₗᵢ (Ed (n + 1)) ℂ).injective ?_
  change 𝓕 (coordIntervalProj i α β (tensorL2 i v₁ v₂)) =
    𝓕 (tensorL2 i v₁ (intervalFreqProj α β v₂))
  rw [coordIntervalProj, Lp.fourier_fourierMultiplierCLM, fourier_tensorL2, fourier_tensorL2,
    intervalFreqProj_def, Lp.fourier_fourierMultiplierCLM]
  have hmp := measurePreserving_coordSplitEquiv i
  have hqmp := Measure.quasiMeasurePreserving_snd.comp hmp.quasiMeasurePreserving
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (indLp (measurableSet_coordInterval i α β))
      (tensorL2 i (𝓕 v₁) (𝓕 v₂)),
    (memLp_indicator_one (measurableSet_coordInterval i α β)).coeFn_toLp,
    Lp.coeFn_compMeasurePreserving (Lp.prodMul (𝓕 v₁) (𝓕 v₂)) hmp,
    hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_prodMul (𝓕 v₁) (𝓕 v₂)),
    Lp.coeFn_compMeasurePreserving (Lp.prodMul (𝓕 v₁) (intervalIndicatorSymbol α β • 𝓕 v₂)) hmp,
    hmp.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_prodMul (𝓕 v₁) (intervalIndicatorSymbol α β • 𝓕 v₂)),
    hqmp.ae_eq_comp (Lp.coeFn_lpSMul (r := 2) (intervalIndicatorSymbol α β) (𝓕 v₂)),
    hqmp.ae_eq_comp (coeFn_intervalIndicatorSymbol α β)] with ξ h1 h2 h3 h4 h5 h6 h7 h8
  simp only [Function.comp_apply] at h3 h4 h5 h6 h7 h8
  rw [h1, Pi.smul_apply', h2]; simp only [tensorL2, Lp.compMeasurePreservingₗᵢ_apply]
  rw [h3, h4, h5, h6, h7, Pi.smul_apply', h8, smul_eq_mul, smul_eq_mul]
  change (Icc α β).indicator (fun _ ↦ (1 : ℂ)) (ξ i) * _ = _
  rw [show (coordSplitEquiv i ξ).2 = ξ i from rfl]; ring

private theorem ae_integral_coordIntervalProj_slice {n : ℕ} (i : Fin (n + 1)) (α β : ℝ)
    (f : L2d (n + 1)) (v₂ : L2R) :
    ∀ᵐ y ∂(volume : Measure (Ed n)),
      ∫ t : ℝ, star (v₂ t) * (Lp.compMeasurePreservingₗᵢ ℂ (coordSplitEquiv i).symm
          (measurePreserving_coordSplitEquiv i).symm (coordIntervalProj i α β f)) (y, t) =
        ∫ t : ℝ, star ((intervalFreqProj α β v₂) t) * (Lp.compMeasurePreservingₗᵢ ℂ
          (coordSplitEquiv i).symm (measurePreserving_coordSplitEquiv i).symm f) (y, t) := by
  have hmp := measurePreserving_coordSplitEquiv i
  have hint_prod (w : L2R) (zp : Lp ℂ 2 ((volume : Measure (Ed n)).prod (volume : Measure ℝ)))
      {s : Set (Ed n)} (hs : MeasurableSet s) (hsfin : volume s < ∞) :
      Integrable (fun q : Ed n × ℝ ↦ (s.indicator (fun _ ↦ (1 : ℂ)) q.1) * (star (w q.2) * zp q))
        (volume.prod volume) :=
    (memLp_one_iff_integrable.1 (((memLp_indicator_const 2 hs.nullMeasurableSet (1 : ℂ)
      (Or.inr hsfin.ne)).mul_prod (Lp.memLp w).star).smul (Lp.memLp zp))).congr
      (Eventually.of_forall fun q ↦ by simp only [smul_eq_mul, Pi.mul_apply, Pi.star_apply,
        mul_assoc])
  have hint_on (w : L2R) (zp : Lp ℂ 2 ((volume : Measure (Ed n)).prod (volume : Measure ℝ)))
      (s : Set (Ed n)) (hs : MeasurableSet s) (hsfin : volume s < ∞) :
      IntegrableOn (fun y ↦ ∫ t : ℝ, star (w t) * zp (y, t)) s volume :=
    (integrable_indicator_iff hs).1 ((hint_prod w zp hs hsfin).integral_prod_left.congr
      (Eventually.of_forall fun y ↦ by by_cases hy : y ∈ s <;> simp [hy]))
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (hint_on v₂ _)
    (hint_on (intervalFreqProj α β v₂) _) fun s hs hsfin ↦ ?_
  let v₁ : L2d n := indicatorConstLp 2 hs hsfin.ne (1 : ℂ)
  have hpair (w : L2R) (z : L2d (n + 1)) : inner ℂ (tensorL2 i v₁ w) z =
      ∫ y in s, ∫ t : ℝ, star (w t) *
        (Lp.compMeasurePreservingₗᵢ ℂ (coordSplitEquiv i).symm hmp.symm z) (y, t) := by
    let zp := Lp.compMeasurePreservingₗᵢ ℂ (coordSplitEquiv i).symm hmp.symm z
    have hinner : inner ℂ (tensorL2 i v₁ w) z = inner ℂ (Lp.prodMul v₁ w) zp := by
      rw [tensorL2, L2.inner_def, L2.inner_def, ← hmp.symm.integral_comp']
      refine integral_congr_ae ?_
      filter_upwards [hmp.symm.quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_compMeasurePreserving (Lp.prodMul v₁ w) hmp),
        Lp.coeFn_compMeasurePreserving z hmp.symm] with q h1 h2
      simp only [Function.comp_apply, MeasurableEquiv.apply_symm_apply] at h1 h2
      change inner ℂ ((Lp.compMeasurePreserving (coordSplitEquiv i) hmp (Lp.prodMul v₁ w)) _) _ = _
      rw [h1, show zp q = z ((coordSplitEquiv i).symm q) from h2]
    have hprod_eq :
        ∫ q : Ed n × ℝ, inner ℂ ((Lp.prodMul v₁ w) q) (zp q) ∂(volume.prod volume) =
          ∫ q : Ed n × ℝ, s.indicator (fun _ ↦ (1 : ℂ)) q.1 * (star (w q.2) * zp q)
            ∂(volume.prod volume) := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_prodMul v₁ w, Measure.quasiMeasurePreserving_fst.ae_eq_comp
          (indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hsfin.ne) (c := (1 : ℂ)))]
        with q h1 h2
      simp only [Function.comp_apply] at h2
      rw [h1, h2, RCLike.inner_apply, map_mul]
      by_cases hq : q.1 ∈ s <;> simp [hq, mul_comm]
    rw [hinner, L2.inner_def, hprod_eq, integral_prod _ (hint_prod w zp hs hsfin),
      ← integral_indicator hs]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by by_cases hy : y ∈ s <;> simp [hy, zp])
  rw [← hpair v₂ (coordIntervalProj i α β f), ← hpair (intervalFreqProj α β v₂) f,
    ← coordIntervalProj_tensorL2 i α β v₁ v₂, ← ContinuousLinearMap.adjoint_inner_left,
    coordIntervalProj, adjoint_fourierMultiplierCLM_indicator (measurableSet_coordInterval i α β)]

private theorem eLpNorm_coordIntervalProj_le {n : ℕ} (i : Fin (n + 1)) {p : ℝ≥0∞} {C : ℝ≥0}
    (h1D : ∀ (a b : ℝ) (g : L2R),
      eLpNorm (intervalFreqProj a b g) p volume ≤ C * eLpNorm g p volume)
    (α β : ℝ) (f : L2d (n + 1)) :
    eLpNorm (coordIntervalProj i α β f) p volume ≤ C * eLpNorm f p volume := by
  have hmp := measurePreserving_coordSplitEquiv i
  let fp := Lp.compMeasurePreservingₗᵢ ℂ (coordSplitEquiv i).symm hmp.symm f
  let up := Lp.compMeasurePreservingₗᵢ ℂ (coordSplitEquiv i).symm hmp.symm
    (coordIntervalProj i α β f)
  let ratSet : ℚ → Set ℝ := fun q ↦ if (0 : ℝ) ≤ q then Ioc 0 q else Ioc q 0
  have hrm (q : ℚ) : MeasurableSet (ratSet q) := by
    dsimp [ratSet]; split_ifs <;> exact measurableSet_Ioc
  have hrf (q : ℚ) : volume (ratSet q) ≠ ∞ := by
    dsimp [ratSet]; split_ifs <;> exact measure_Ioc_lt_top.ne
  let ratInd (q : ℚ) : L2R := indicatorConstLp 2 (hrm q) (hrf q) (1 : ℂ)
  have hslice : ∀ᵐ y ∂(volume : Measure (Ed n)),
      eLpNorm (fun t : ℝ ↦ up (y, t)) p volume ≤ C * eLpNorm (fun t : ℝ ↦ fp (y, t)) p volume := by
    filter_upwards [(Lp.memLp fp).ae_memLp_prod_right, (Lp.memLp up).ae_memLp_prod_right,
      ae_all_iff.2 fun q : ℚ ↦ ae_integral_coordIntervalProj_slice i α β f (ratInd q)]
      with y hfy huy hrat
    let fy : L2R := hfy.toLp _; let uy : L2R := huy.toLp _
    have hdiff : (uy : ℝ → ℂ) - (intervalFreqProj α β fy : ℝ → ℂ) =ᵐ[volume] 0 := by
      refine ae_eq_zero_of_forall_intervalIntegral_rat
        ((Lp.memLp uy).sub (Lp.memLp (intervalFreqProj α β fy))) fun q ↦ ?_
      have hset (g : L2R) : ∫ t in ratSet q, g t = inner ℂ (ratInd q) g := by
        rw [L2.inner_def, ← integral_indicator (hrm q)]; refine integral_congr_ae ?_
        filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hrm q) (hμs := hrf q)
          (c := (1 : ℂ))] with t ht
        rw [RCLike.inner_apply, ht]; by_cases h : t ∈ ratSet q <;> simp [h]
      have hinner : inner ℂ (ratInd q) uy = inner ℂ (ratInd q) (intervalFreqProj α β fy) := by
        have hadj : ContinuousLinearMap.adjoint (intervalFreqProj α β) = intervalFreqProj α β := by
          rw [intervalFreqProj_def, show intervalIndicatorSymbol α β = indLp measurableSet_Icc from
            Lp.ext ((coeFn_intervalIndicatorSymbol α β).trans
              (memLp_indicator_one measurableSet_Icc).coeFn_toLp.symm)]
          exact adjoint_fourierMultiplierCLM_indicator measurableSet_Icc
        rw [← ContinuousLinearMap.adjoint_inner_left, hadj, L2.inner_def, L2.inner_def]
        have hl : ∫ t : ℝ, inner ℂ (ratInd q t) (uy t) =
            ∫ t : ℝ, star (ratInd q t) * up (y, t) :=
          integral_congr_ae (huy.coeFn_toLp.mono fun t ht ↦ by
            dsimp only [uy]; rw [ht, RCLike.inner_apply, mul_comm]; rfl)
        have hr : ∫ t : ℝ, inner ℂ ((intervalFreqProj α β (ratInd q)) t) (fy t) =
            ∫ t : ℝ, star ((intervalFreqProj α β (ratInd q)) t) * fp (y, t) :=
          integral_congr_ae (hfy.coeFn_toLp.mono fun t ht ↦ by
            dsimp only [fy]; rw [ht, RCLike.inner_apply, mul_comm]; rfl)
        rw [hl, hr]; exact hrat q
      have hint (g : L2R) : IntegrableOn g (ratSet q) volume := by
        have hloc := (Lp.memLp g).locallyIntegrable one_le_two
        dsimp only [ratSet]; split_ifs <;>
          exact (hloc.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hsub : ∫ t in ratSet q, ((uy : ℝ → ℂ) - (intervalFreqProj α β fy : ℝ → ℂ)) t = 0 := by
        simp only [Pi.sub_apply]
        rw [integral_sub (hint uy) (hint (intervalFreqProj α β fy)), hset, hset, hinner, sub_self]
      by_cases hq0 : (0 : ℝ) ≤ q
      · rw [intervalIntegral.integral_of_le hq0]; simpa only [ratSet, hq0, ↓reduceIte] using hsub
      · rw [intervalIntegral.integral_of_ge (not_le.1 hq0).le]
        simpa only [ratSet, hq0, ↓reduceIte, neg_zero] using congrArg Neg.neg hsub
    have huy_eq : (fun t : ℝ ↦ up (y, t)) =ᵐ[volume] ⇑(intervalFreqProj α β fy) := by
      filter_upwards [huy.coeFn_toLp, hdiff] with t h1 h2
      rw [← h1]; exact sub_eq_zero.1 h2
    rw [eLpNorm_congr_ae huy_eq]
    exact (h1D α β fy).trans_eq (by rw [eLpNorm_congr_ae hfy.coeFn_toLp])
  have hcomp_eq (g : L2d (n + 1)) : eLpNorm g p volume =
      eLpNorm (Lp.compMeasurePreservingₗᵢ ℂ (coordSplitEquiv i).symm hmp.symm g) p
        (volume.prod volume) := by
    rw [Lp.compMeasurePreservingₗᵢ_apply, eLpNorm_congr_ae (Lp.coeFn_compMeasurePreserving _ _)]
    exact (eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _) hmp.symm).symm
  rw [hcomp_eq (coordIntervalProj i α β f), hcomp_eq f,
    TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm (Lp.aestronglyMeasurable up),
    TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm (Lp.aestronglyMeasurable fp)]
  exact (eLpNorm_mono_eNorm_ae (Lp.aestronglyMeasurable up).eLpNorm_prod_right
    (hslice.mono fun _ hy ↦ by simpa only [eNorm_eq_self] using hy)).trans_eq
    (eLpNorm_const_mul_ennreal (Lp.aestronglyMeasurable fp).eLpNorm_prod_right)

/-- Uniform `L^p` bound for a single sharp cube projection (`1 < p < ∞`), independent of `a, r`. -/
theorem exists_eLpNorm_cubeFreqProj_le {d : ℕ} {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ)
      (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      eLpNorm (cubeFreqProj a r f) p volume ≤ C * eLpNorm f p volume := by
  cases d with
  | zero =>
    refine ⟨1, fun a r f ↦ ?_⟩
    rw [show cubeFreqProj a r = ContinuousLinearMap.id ℂ _ by
      rw [cubeFreqProj_def, Lp.fourierMultiplierCLM_of_ae_eq_const (c := 1), one_smul]
      exact (coeFn_cubeIndicatorSymbol a r).mono fun ξ hξ ↦ by
        rw [hξ, Set.indicator_of_mem (fun i ↦ Fin.elim0 i)], id_apply, ENNReal.coe_one, one_mul]
  | succ n =>
    obtain ⟨C1, hC1⟩ := exists_eLpNorm_intervalFreqProj_le hp hp_top
    refine ⟨C1 ^ (n + 1), fun a r f ↦ ?_⟩
    let S (k : ℕ) : Set (Ed (n + 1)) :=
      ⋂ (i : Fin (n + 1)) (_ : i.val < k), (fun ξ ↦ ξ i) ⁻¹' Icc (a i - r) (a i + r)
    have hS_meas (k : ℕ) : MeasurableSet (S k) := MeasurableSet.iInter fun i ↦
      MeasurableSet.iInter fun _ ↦ measurableSet_coordInterval i (a i - r) (a i + r)
    have hpartial : ∀ (k : ℕ) (_ : k ≤ n + 1) (g : L2d (n + 1)),
        eLpNorm (Lp.fourierMultiplierCLM ℂ (indLp (hS_meas k)) g) p volume ≤
          (C1 ^ k : ℝ≥0) * eLpNorm g p volume := fun k ↦ by
      induction k with
      | zero =>
        intro _ g
        rw [show Lp.fourierMultiplierCLM ℂ (indLp (hS_meas 0)) = ContinuousLinearMap.id ℂ _ by
          rw [Lp.fourierMultiplierCLM_of_ae_eq_const (c := 1), one_smul]
          exact (memLp_indicator_one (hS_meas 0)).coeFn_toLp.mono fun ξ hξ ↦ by
            rw [hξ, Set.indicator_of_mem]; simp [S], id_apply, pow_zero, ENNReal.coe_one, one_mul]
      | succ k ih =>
        intro hk g; let ik : Fin (n + 1) := ⟨k, hk⟩
        have hS_succ : S (k + 1) =
            ((fun ξ : Ed (n + 1) ↦ ξ ik) ⁻¹' Icc (a ik - r) (a ik + r)) ∩ S k := by
          ext ξ; simp only [S, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
          refine ⟨fun h ↦ ⟨h ik (Nat.lt_succ_self k), fun i hi ↦ h i (Nat.lt_succ_of_lt hi)⟩,
            fun ⟨hik, hlt⟩ i hi ↦ (Nat.lt_succ_iff_lt_or_eq.1 hi).elim (hlt i) fun h ↦
              Fin.ext (show i.val = ik.val from h) ▸ hik⟩
        rw [show Lp.fourierMultiplierCLM ℂ (indLp (hS_meas (k + 1))) g =
            coordIntervalProj ik (a ik - r) (a ik + r)
              (Lp.fourierMultiplierCLM ℂ (indLp (hS_meas k)) g) by
          rw [coordIntervalProj, Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply]; congr 2
          apply Lp.ext
          filter_upwards [(memLp_indicator_one (hS_meas (k + 1))).coeFn_toLp,
            Lp.coeFn_lpSMul (r := ∞) (indLp (measurableSet_coordInterval ik _ _))
              (indLp (hS_meas k)),
            (memLp_indicator_one (measurableSet_coordInterval ik (a ik - r) (a ik + r))).coeFn_toLp,
            (memLp_indicator_one (hS_meas k)).coeFn_toLp] with ξ h1 h2 h3 h4
          rw [h1, h2, Pi.smul_apply', h3, h4, smul_eq_mul, hS_succ]
          by_cases h1' : ξ ik ∈ Icc (a ik - r) (a ik + r) <;> by_cases h2' : ξ ∈ S k <;>
            simp [h1', h2']]
        exact (eLpNorm_coordIntervalProj_le ik hC1 _ _ _).trans <|
          (mul_le_mul_right (ih (Nat.le_of_succ_le hk) g) _).trans_eq
            (by rw [← mul_assoc, ← ENNReal.coe_mul, pow_succ'])
    have hS_full : closedCube a r = S (n + 1) := by
      ext ξ; simp only [mem_closedCube_iff, S, Set.mem_iInter, Set.mem_preimage, Fin.isLt,
        forall_true_left, Set.mem_Icc, abs_sub_le_iff]
      exact forall_congr' fun _ ↦
        ⟨fun h ↦ ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩,
          fun h ↦ ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩⟩
    rw [show cubeFreqProj a r f = Lp.fourierMultiplierCLM ℂ (indLp (hS_meas (n + 1))) f by
      rw [cubeFreqProj_def]; congr 2; apply Lp.ext
      filter_upwards [coeFn_cubeIndicatorSymbol a r,
        (memLp_indicator_one (hS_meas (n + 1))).coeFn_toLp] with ξ h1 h2; rw [h1, h2, hS_full]]
    exact hpartial (n + 1) le_rfl f

end CubeSingleLp

/-! ### Step 2: Bounded-overlap smooth affine multipliers via Riesz–Thorin -/

section SmoothVectorRieszThorin
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Affine invariance of `‖𝓕⁻ φ‖₁` for Schwartz functions under `ξ ↦ A ξ + b`. -/
theorem eLpNorm_fourierInv_affineSchwartz (φ : 𝓢(E, ℂ)) (A : E ≃L[ℝ] E) (b : E) :
    eLpNorm (𝓕⁻ (affineSchwartz φ A b : E → ℂ)) 1 volume =
      eLpNorm (𝓕⁻ (φ : E → ℂ)) 1 volume := by
  have htrans (x : E) : ‖𝓕⁻ (fun η : E ↦ φ (η + b)) x‖ = ‖𝓕⁻ (φ : E → ℂ) x‖ := by
    rw [show 𝓕⁻ (fun η : E ↦ φ (η + b)) x = 𝐞 (-⟪b, x⟫) • 𝓕⁻ (φ : E → ℂ) x by
      rw [Real.fourierInv_eq, Real.fourierInv_eq, Circle.smul_def, smul_eq_mul,
        ← integral_const_mul,
        ← integral_add_right_eq_self (fun η : E ↦ (𝐞 (-⟪b, x⟫) : ℂ) * (𝐞 ⟪η, x⟫ • φ η)) b]
      refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
      simp only [Circle.smul_def, smul_eq_mul, ← mul_assoc]
      exact congrArg (· * φ (η + b)) (by
        rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_add_left]; congr 2; ring),
      Circle.norm_smul]
  have hcomp (x : E) : ‖𝓕⁻ (affineSchwartz φ A b : E → ℂ) x‖ =
      |A.toLinearEquiv.toLinearMap.det|⁻¹ *
        ‖𝓕⁻ (φ : E → ℂ) (ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E) x)‖ := by
    rw [show (affineSchwartz φ A b : E → ℂ) = (fun η : E ↦ φ (η + b)) ∘ A from
      funext fun _ ↦ by simp [affineSchwartz_apply],
      A.fourierInv_comp, norm_smul, norm_inv, Real.norm_eq_abs, abs_abs, htrans]
  let B : E ≃L[ℝ] E :=
    { toLinearEquiv := LinearEquiv.ofLinearMap
        (ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E)).toLinearMap
        (ContinuousLinearMap.adjoint (A : E →L[ℝ] E)).toLinearMap
        (by ext x; simp [← comp_apply, ← adjoint_comp, adjoint_id])
        (by ext x; simp [← comp_apply, ← adjoint_comp, adjoint_id])
      continuous_toFun := (ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E)).continuous
      continuous_invFun := (ContinuousLinearMap.adjoint (A : E →L[ℝ] E)).continuous }
  have hdetA : A.toLinearEquiv.toLinearMap.det ≠ 0 := A.toLinearEquiv.isUnit_det'.ne_zero
  have hdetB : B.toLinearEquiv.toLinearMap.det = (A.toLinearEquiv.toLinearMap.det)⁻¹ := by
    let ob := stdOrthonormalBasis ℝ E
    change LinearMap.det (LinearMap.adjoint (A.symm : E →L[ℝ] E).toLinearMap) = _
    rw [← LinearMap.det_toMatrix ob.toBasis, LinearMap.toMatrix_adjoint,
      Matrix.det_conjTranspose, star_trivial, LinearMap.det_toMatrix]
    exact eq_inv_of_mul_eq_one_left (by
      rw [← LinearMap.det_comp, show (A.symm : E →L[ℝ] E).toLinearMap.comp
        A.toLinearEquiv.toLinearMap = LinearMap.id from LinearMap.ext fun _ ↦ by simp,
        LinearMap.det_id])
  rw [← SchwartzMap.fourierInv_coe, ← SchwartzMap.fourierInv_coe,
    eLpNorm_one_eq_lintegral_eNorm (𝓕⁻ (affineSchwartz φ A b)).continuous.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_eNorm (𝓕⁻ φ).continuous.aestronglyMeasurable]
  have hcov := lintegral_map_equiv (μ := (volume : Measure E))
    (fun y : E ↦ ‖(𝓕⁻ φ : 𝓢(E, ℂ)) y‖ₑ) B.toHomeomorph.toMeasurableEquiv
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure E)
    B.toLinearEquiv.isUnit_det'.ne_zero
  simp only [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv] at hmap
  simp only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph] at hcov
  rw [hmap, lintegral_smul_measure, smul_eq_mul] at hcov
  calc ∫⁻ x, ‖(𝓕⁻ (affineSchwartz φ A b) : 𝓢(E, ℂ)) x‖ₑ
      = ENNReal.ofReal |A.toLinearEquiv.toLinearMap.det|⁻¹ *
          ∫⁻ x, ‖(𝓕⁻ φ : 𝓢(E, ℂ)) (B x)‖ₑ := by
        rw [← lintegral_const_mul _ ((𝓕⁻ φ).continuous.comp B.continuous).eNorm.measurable]
        exact lintegral_congr fun x ↦ by
          rw [← ofReal_norm, SchwartzMap.fourierInv_coe, hcomp x,
            ENNReal.ofReal_mul (by positivity), ofReal_norm, ← SchwartzMap.fourierInv_coe]; rfl
    _ = ENNReal.ofReal |A.toLinearEquiv.toLinearMap.det|⁻¹ *
          (ENNReal.ofReal |(B.toLinearEquiv.toLinearMap.det)⁻¹| *
            ∫⁻ y, ‖(𝓕⁻ φ : 𝓢(E, ℂ)) y‖ₑ) := by rw [← hcov]
    _ = ∫⁻ y, ‖(𝓕⁻ φ : 𝓢(E, ℂ)) y‖ₑ := by
        rw [hdetB, inv_inv, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          inv_mul_cancel₀ (abs_pos.2 hdetA).ne', ENNReal.ofReal_one, one_mul]

private theorem aestronglyMeasurable_fin_prod {k : ℕ} {f : Fin k × E → ℂ}
    (hf : ∀ i : Fin k, AEStronglyMeasurable (fun x : E ↦ f (i, x)) volume) :
    AEStronglyMeasurable f (Measure.count.prod (volume : Measure E)) := by
  rw [show f = fun z : Fin k × E ↦ ∑ i : Fin k, (({i} : Set (Fin k)) ×ˢ (univ : Set E)).indicator
      (fun w : Fin k × E ↦ f (i, w.2)) z from funext fun ⟨j, x⟩ ↦ by
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [Set.indicator, hij.symm])
      (fun h ↦ absurd (Finset.mem_univ j) h)]; simp]
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ((hf i).comp_snd).indicator
    ((MeasurableSet.of_discrete (s := ({i} : Set (Fin k)))).prod MeasurableSet.univ)

private theorem ae_eq_fin_prod {k : ℕ} {f g : Fin k × E → ℂ}
    (h : ∀ i : Fin k, (fun x : E ↦ f (i, x)) =ᵐ[volume] fun x : E ↦ g (i, x)) :
    f =ᵐ[Measure.count.prod (volume : Measure E)] g := by
  have hmem (i : Fin k) : ∃ N : Set E, MeasurableSet N ∧ volume N = 0 ∧
      ∀ x ∉ N, f (i, x) = g (i, x) := by
    obtain ⟨N, hsub, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (h i))
    exact ⟨N, hN0.1, hN0.2, fun x hx ↦ by_contra fun hne ↦ hx (hsub hne)⟩
  choose N _ hN0 hNeq using hmem
  rw [Filter.EventuallyEq, ae_iff]
  exact measure_mono_null (fun z hz ↦ Set.mem_iUnion.2 ⟨z.1, Set.mem_prod.2
    ⟨Set.mem_singleton z.1, by_contra fun hnot ↦ hz (hNeq z.1 z.2 hnot)⟩⟩)
    (measure_iUnion_null fun i ↦ by rw [Measure.prod_prod, hN0 i, mul_zero])

private theorem eLpNorm_count_fin {k : ℕ} (g : Fin k → ℝ≥0∞)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞) :
    eLpNorm g p Measure.count = (∑ i : Fin k, g i ^ p.toReal) ^ (1 / p.toReal) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
    (Measurable.of_discrete (f := g)).aestronglyMeasurable]
  simp only [eNorm_eq_self, lintegral_count, tsum_fintype]

private theorem eLpNorm_top_conv_schwartz_le (σ : 𝓢(E, ℂ)) {g : E → ℂ}
    (hg : AEStronglyMeasurable g volume) :
    eLpNorm (⇑(𝓕⁻ σ : 𝓢(E, ℂ)) ⋆[lsmul ℂ ℂ, volume] g) ∞ volume ≤
      eLpNorm (𝓕⁻ (σ : E → ℂ)) 1 volume * eLpNorm g ∞ volume := by
  rw [← SchwartzMap.fourierInv_coe]
  refine (eLpNorm_convolution_le (L := lsmul ℂ ℂ) (𝓕⁻ σ).continuous.aestronglyMeasurable hg
    (p := ∞) le_top).trans ?_; grw [opENorm_lsmul_le, one_mul]

/-- `L^∞` bound for a Schwartz Fourier multiplier via Young's convolution inequality. -/
theorem eLpNorm_top_fourierMultiplierCLM_schwartz_le (σ : 𝓢(E, ℂ))
    (f : Lp ℂ 2 (volume : Measure E)) :
    eLpNorm (Lp.fourierMultiplierCLM ℂ (σ.toLp ∞ volume) f) ∞ volume ≤
      eLpNorm (𝓕⁻ (σ : E → ℂ)) 1 volume * eLpNorm f ∞ volume := by
  rw [eLpNorm_congr_ae (SchwartzMap.coeFn_fourierMultiplierCLM_toLp σ f),
    show (fun x : E ↦ ∫ y, 𝓕⁻ σ (x - y) • f y) =
      ⇑(𝓕⁻ σ : 𝓢(E, ℂ)) ⋆[lsmul ℂ ℂ, volume] (f : E → ℂ) from
      funext fun x ↦ by rw [convolution_eq_swap]; rfl]
  exact eLpNorm_top_conv_schwartz_le σ (Lp.aestronglyMeasurable f)

private theorem eLpNorm_two_fin_multiplier_vec_le {k : ℕ} (mf : Fin k → 𝓢(E, ℂ)) {B : ℝ≥0}
    (hB : ∀ ξ : E, ∑ j : Fin k, ‖mf j ξ‖ ^ 2 ≤ B) (g : Lp ℂ 2 (volume : Measure E)) :
    eLpNorm (fun z : Fin k × E ↦ (Lp.fourierMultiplierCLM ℂ ((mf z.1).toLp ∞ volume) g) z.2) 2
      (Measure.count.prod (volume : Measure E)) ≤
      ((Real.sqrt B).toNNReal : ℝ≥0∞) * eLpNorm g 2 volume := by
  rw [TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm
      (aestronglyMeasurable_fin_prod fun j ↦ by dsimp only; exact Lp.aestronglyMeasurable _),
    eLpNorm_count_fin _ two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat, one_div,
    ← ENNReal.rpow_le_rpow_iff (by positivity : (0 : ℝ) < 2),
    ENNReal.rpow_inv_rpow (by norm_num : (2 : ℝ) ≠ 0),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    show (((Real.sqrt B).toNNReal : ℝ≥0∞) ^ (2 : ℝ)) = (B : ℝ≥0∞) by
      rw [← ENNReal.coe_rpow_of_nonneg _ (by positivity)]; congr 1; ext
      simp [Real.sq_sqrt B.coe_nonneg]]
  have hpl2 (u : Lp ℂ 2 (volume : Measure E)) : eLpNorm u 2 volume ^ (2 : ℝ) =
      ∫⁻ ξ : E, ‖(𝓕 u : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ (2 : ℝ) := by
    rw [show eLpNorm u 2 volume = eLpNorm (𝓕 u : Lp ℂ 2 (volume : Measure E)) 2 volume by
        rw [← Lp.eNorm_def, ← Lp.eNorm_def, ← ofReal_norm,
          ← ofReal_norm, Lp.norm_fourier_eq],
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable _), ENNReal.toReal_ofNat, one_div,
      ENNReal.rpow_inv_rpow (by norm_num : (2 : ℝ) ≠ 0)]
  have hterm (j : Fin k) :
      eLpNorm (Lp.fourierMultiplierCLM ℂ ((mf j).toLp ∞ volume) g) 2 volume ^ (2 : ℝ) =
        ∫⁻ ξ : E, ‖mf j ξ‖ₑ ^ (2 : ℝ) * ‖(𝓕 g : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ (2 : ℝ) := by
    rw [hpl2, Lp.fourier_fourierMultiplierCLM]; refine lintegral_congr_ae ?_
    filter_upwards [Lp.coeFn_lpSMul (r := 2) ((mf j).toLp ∞ volume) (𝓕 g),
      SchwartzMap.coeFn_toLp (mf j) ENNReal.top_ne_zero volume] with ξ h1 h2
    rw [h1, Pi.smul_apply', h2, eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  simp_rw [hterm]
  rw [← tsum_fintype (L := SummationFilter.unconditional _),
    ← lintegral_tsum (f := fun j ξ ↦
      ‖mf j ξ‖ₑ ^ (2 : ℝ) * ‖(𝓕 g : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ (2 : ℝ)) fun j ↦
      ((mf j).continuous.aestronglyMeasurable.eNorm.pow_const 2).mul
        ((Lp.aestronglyMeasurable (𝓕 g : Lp ℂ 2 volume)).eNorm.pow_const 2),
    hpl2 g, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono fun ξ ↦ ?_
  rw [tsum_fintype, ← Finset.sum_mul]; gcongr
  calc ∑ j : Fin k, ‖mf j ξ‖ₑ ^ (2 : ℝ)
      = ENNReal.ofReal (∑ j : Fin k, ‖mf j ξ‖ ^ 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [← ofReal_norm, ← Real.rpow_two,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
    _ ≤ (B : ℝ≥0∞) := (ENNReal.ofReal_le_ofReal (hB ξ)).trans_eq ENNReal.ofReal_coe_nnreal

private theorem eLpNorm_fin_multiplier_vec_le {k : ℕ} (mf : Fin k → 𝓢(E, ℂ)) {B M : ℝ≥0}
    (hB0 : B ≠ 0) (hM0 : M ≠ 0) (hB : ∀ ξ : E, ∑ j : Fin k, ‖mf j ξ‖ ^ 2 ≤ B)
    (hM : ∀ j : Fin k, eLpNorm (𝓕⁻ (mf j : E → ℂ)) 1 volume ≤ M)
    {p : ℝ≥0∞} (hp2 : 2 < p) (hp_top : p ≠ ∞) (f : Lp ℂ 2 (volume : Measure E)) :
    eLpNorm (fun z : Fin k × E ↦ (Lp.fourierMultiplierCLM ℂ ((mf z.1).toLp ∞ volume) f) z.2) p
      (Measure.count.prod (volume : Measure E)) ≤
      ((B ^ (1 / p.toReal) * M ^ (1 - 2 / p.toReal) : ℝ≥0) : ℝ≥0∞) * eLpNorm f p volume := by
  let ν : Measure (Fin k × E) := Measure.count.prod (volume : Measure E)
  let M₀ : ℝ≥0 := (Real.sqrt B).toNNReal
  let Mop (j : Fin k) := Lp.fourierMultiplierCLM ℂ ((mf j).toLp ∞ volume)
  have hM₀_ne : M₀ ≠ 0 := fun h ↦ by
    have := Real.toNNReal_eq_zero.1 h
    have := Real.sqrt_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hB0)); linarith
  have hL2 := eLpNorm_two_fin_multiplier_vec_le mf hB
  let Tfun (g : Lp ℂ 2 (volume : Measure E)) (z : Fin k × E) : ℂ := (Mop z.1 g) z.2
  have hTmem (g : Lp ℂ 2 (volume : Measure E)) : MemLp (Tfun g) 2 ν :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ((hL2 g).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_ne_top.lt_top (Lp.memLp g).eLpNorm_lt_top))
  let T : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 ν := LinearMap.mkContinuous
    { toFun := fun g ↦ (hTmem g).toLp (Tfun g)
      map_add' := fun g₁ g₂ ↦ Lp.ext <| ((hTmem (g₁ + g₂)).coeFn_toLp.trans <| (ae_eq_fin_prod
        fun j ↦ (Lp.coeFn_add (Mop j g₁) (Mop j g₂)).mono fun x hx ↦ by
          simp only [Tfun, map_add, hx, Pi.add_apply]).trans
        ((hTmem g₁).coeFn_toLp.symm.add (hTmem g₂).coeFn_toLp.symm)).trans (Lp.coeFn_add _ _).symm
      map_smul' := fun c g ↦ Lp.ext <| ((hTmem (c • g)).coeFn_toLp.trans <| (ae_eq_fin_prod
        fun j ↦ (Lp.coeFn_smul c (Mop j g)).mono fun x hx ↦ by
          simp only [Tfun, map_smul, hx, Pi.smul_apply]).trans
        ((hTmem g).coeFn_toLp.symm.const_smul c)).trans (Lp.coeFn_smul c _).symm }
    M₀ fun g ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((hL2 g).trans (by
        rw [ENNReal.ofReal_mul M₀.coe_nonneg, ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g)]))
  have hT_coe (g : Lp ℂ 2 (volume : Measure E)) : ⇑(T g) =ᵐ[ν] Tfun g := (hTmem g).coeFn_toLp
  have hcm (g : SimpleFunc E ℂ) : AEStronglyMeasurable
      (fun z : Fin k × E ↦ (⇑(𝓕⁻ (mf z.1) : 𝓢(E, ℂ)) ⋆[lsmul ℂ ℂ, volume] g) z.2) ν :=
    aestronglyMeasurable_fin_prod fun j ↦ by
      dsimp only
      exact (𝓕⁻ (mf j)).continuous.aestronglyMeasurable.convolution (lsmul ℂ ℂ)
        g.aestronglyMeasurable
  have hci (j : Fin k) (g : SimpleFunc E ℂ) (x : E) :
      Integrable (fun y : E ↦ (𝓕⁻ (mf j) : 𝓢(E, ℂ)) (x - y) • g y) volume := by
    obtain ⟨C, hC⟩ := g.exists_forall_norm_le
    exact (((𝓕⁻ (mf j)).integrable.comp_sub_left x).norm.const_mul C).mono'
      (((𝓕⁻ (mf j)).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul
        g.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ by rw [norm_smul, mul_comm]; gcongr; exact hC y)
  let U : SimpleFunc E ℂ →ₗ[ℂ] (Fin k × E →ₘ[ν] ℂ) :=
    { toFun := fun g ↦ AEEqFun.mk _ (hcm g)
      map_add' := fun g₁ g₂ ↦ by
        rw [AEEqFun.mk_add_mk]; refine AEEqFun.mk_eq_mk.2 (Eventually.of_forall fun ⟨j, x⟩ ↦ ?_)
        simp only [convolution_eq_swap, lsmul_apply, FunLike.coe_add, Pi.add_apply,
          smul_add]; exact integral_add (hci j g₁ x) (hci j g₂ x)
      map_smul' := fun c g ↦ by
        rw [AEEqFun.smul_mk]; refine AEEqFun.mk_eq_mk.2 (Eventually.of_forall fun ⟨j, x⟩ ↦ ?_)
        simp only [convolution_eq_swap, lsmul_apply, FunLike.coe_smul, Pi.smul_apply,
          RingHom.id_apply, smul_comm _ c, integral_smul] }
  have hUT (g : SimpleFunc E ℂ) (hg : MemLp g 2 volume) : ⇑(U g) =ᵐ[ν] ⇑(T (hg.toLp g)) :=
    (AEEqFun.coeFn_mk _ _).trans <| (ae_eq_fin_prod fun j ↦
      (SchwartzMap.coeFn_fourierMultiplierCLM_toLp (mf j) (hg.toLp g)).mono fun x hx ↦ by
        dsimp only [Tfun, Mop]; rw [hx, convolution_eq_swap]
        exact integral_congr_ae (hg.coeFn_toLp.mono fun y hy ↦ by simp [hy])).trans
      (hT_coe (hg.toLp g)).symm
  have hU2 (g : SimpleFunc E ℂ) : eLpNorm (U g) 2 ν ≤ M₀ * eLpNorm g 2 volume := by
    by_cases hg : MemLp g 2 volume
    · rw [eLpNorm_congr_ae (hUT g hg), eLpNorm_congr_ae (hT_coe (hg.toLp g))]
      exact (hL2 (hg.toLp g)).trans_eq (by rw [eLpNorm_congr_ae hg.coeFn_toLp])
    · rw [show eLpNorm g 2 volume = ∞ from
        by_contra fun hne ↦ hg ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
          (lt_top_iff_ne_top.2 hne)),
        ENNReal.mul_top (ENNReal.coe_ne_zero.2 hM₀_ne)]; exact le_top
  have hUtop (g : SimpleFunc E ℂ) : eLpNorm (U g) ∞ ν ≤ M * eLpNorm g ∞ volume := by
    change eLpNorm (AEEqFun.mk _ (hcm g)) ∞ ν ≤ _
    rw [eLpNorm_congr_ae (AEEqFun.coeFn_mk _ _), TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm (hcm g),
      eLpNorm_exponent_top (Measurable.of_discrete.aestronglyMeasurable)]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun j ↦ ?_)
    rw [eNorm_eq_self]
    exact (eLpNorm_top_conv_schwartz_le (mf j) g.aestronglyMeasurable).trans
      (mul_le_mul_left (hM j) _)
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (two_pos.trans hp2).ne' hp_top
  set θ : ℝ := 1 - 2 / p.toReal
  have hθ : θ ∈ Ioo (0 : ℝ) 1 := ⟨by
    rw [sub_pos, div_lt_one hp_pos]; simpa using ENNReal.toReal_strict_mono hp_top hp2,
    by rw [sub_lt_self_iff]; positivity⟩
  have hpθ : p⁻¹ = ENNReal.ofReal (1 - θ) * 2⁻¹ + ENNReal.ofReal θ * ∞⁻¹ := by
    rw [ENNReal.inv_top, mul_zero, add_zero, show 1 - θ = 2 / p.toReal by ring,
      ENNReal.ofReal_div_of_pos hp_pos, ENNReal.ofReal_ofNat, div_eq_mul_inv, mul_comm,
      ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul,
      ENNReal.ofReal_toReal hp_top]
  have hconst : (M₀ ^ (1 - θ) * M ^ θ : ℝ≥0) = B ^ (1 / p.toReal) * M ^ (1 - 2 / p.toReal) := by
    congr 1; ext; rw [NNReal.coe_rpow, NNReal.coe_rpow, show 1 - θ = 2 / p.toReal by ring,
      show (M₀ : ℝ) = (B : ℝ) ^ (1 / 2 : ℝ) by
        rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.sqrt_eq_rpow],
      ← Real.rpow_mul B.coe_nonneg]; congr 1; ring
  have hsimple (g : SimpleFunc E ℂ) (hg : MemLp g 2 volume) :
      eLpNorm (T (hg.toLp g)) p ν ≤
        ↑(B ^ (1 / p.toReal) * M ^ (1 - 2 / p.toReal)) * eLpNorm g p volume := by
    rw [← eLpNorm_congr_ae (hUT g hg), ← hconst]
    exact TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top one_le_two le_top hθ hpθ hpθ
      hp_top hU2 hUtop g
  rw [← eLpNorm_congr_ae (hT_coe f)]
  by_cases hf : MemLp f p volume
  · exact T.continuous.eLpNorm_apply_le_of_forall_simpleFunc ENNReal.ofNat_ne_top hsimple f
  · rw [show eLpNorm f p volume = ∞ from
      by_contra fun hne ↦ hf ((memLp_iff_eLpNorm_of_ne_zero (two_pos.trans hp2).ne').2
        (lt_top_iff_ne_top.2 hne)),
      ENNReal.mul_top (ENNReal.coe_ne_zero.2 (mul_ne_zero
        (NNReal.rpow_pos (pos_iff_ne_zero.2 hB0)).ne'
        (NNReal.rpow_pos (pos_iff_ne_zero.2 hM0)).ne'))]; exact le_top

/-- **General bounded-overlap smooth multiplier vector inequality (`2 ≤ p < ∞`)** via Riesz–Thorin
interpolation between `p = 2` (Plancherel) and `p = ∞` (Young). -/
theorem smooth_multiplier_lp_sum_le {ι : Type*} (s : Finset ι) (m : ι → 𝓢(E, ℂ)) {B M : ℝ≥0}
    (hB : ∀ ξ : E, ∑ i ∈ s, ‖m i ξ‖ ^ 2 ≤ B)
    (hM : ∀ i ∈ s, eLpNorm (𝓕⁻ (m i : E → ℂ)) 1 volume ≤ M)
    {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp_top : p ≠ ∞) (f : Lp ℂ 2 (volume : Measure E)) :
    (∑ i ∈ s, eLpNorm (Lp.fourierMultiplierCLM ℂ ((m i).toLp ∞ volume) f) p volume ^ p.toReal) ^
        (1 / p.toReal) ≤
      ((B ^ (1 / p.toReal) * M ^ (1 - 2 / p.toReal) : ℝ≥0) : ℝ≥0∞) * eLpNorm f p volume := by
  have hp0 : p ≠ 0 := (two_pos.trans_le hp2).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hvanish (c : ℝ≥0∞) (hm0 : ∀ i ∈ s, (m i).toLp ∞ (volume : Measure E) = 0) :
      (∑ i ∈ s, eLpNorm (Lp.fourierMultiplierCLM ℂ ((m i).toLp ∞ volume) f) p volume ^ p.toReal) ^
        (1 / p.toReal) ≤ c * eLpNorm f p volume := by
    rw [Finset.sum_eq_zero fun i hi ↦ by
      rw [hm0 i hi, Lp.fourierMultiplierCLM_zero, zero_apply,
        eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 volume), eLpNorm_zero, ENNReal.zero_rpow_of_pos hp_pos],
      ENNReal.zero_rpow_of_pos (by positivity)]; exact bot_le
  rcases eq_or_ne B 0 with rfl | hB0
  · refine hvanish _ fun i hi ↦ Lp.ext ?_
    filter_upwards [SchwartzMap.coeFn_toLp (m i) ENNReal.top_ne_zero volume,
      Lp.coeFn_zero ℂ ∞ volume] with ξ h1 h2
    rw [h1, h2, Pi.zero_apply]
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm
      ((Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖m j ξ‖) hi).trans (by simpa using hB ξ))
      (sq_nonneg _)))
  rcases eq_or_ne M 0 with rfl | hM0
  · refine hvanish _ fun i hi ↦ ?_
    have hK0 : ⇑(𝓕⁻ (m i) : 𝓢(E, ℂ)) =ᵐ[volume] (0 : E → ℂ) := by
      have h := (eLpNorm_eq_zero_iff one_ne_zero).1 (le_antisymm (by simpa using hM i hi) bot_le)
      rwa [← SchwartzMap.fourierInv_coe] at h
    have hmi : m i = 0 := by
      simpa using congrArg (SchwartzMap.fourierTransformCLM ℂ) (show 𝓕⁻ (m i) = 0 by
        ext x
        exact congrFun (((𝓕⁻ (m i)).continuous.ae_eq_iff_eq volume continuous_const).1 hK0) x)
    rw [hmi]; exact map_zero (SchwartzMap.toLpCLM ℂ ℂ ∞ volume)
  let e : Fin s.card ≃ ↥s := s.equivFin.symm
  let mf : Fin s.card → 𝓢(E, ℂ) := fun j ↦ m (e j).val
  have hBf (ξ : E) : ∑ j : Fin s.card, ‖mf j ξ‖ ^ 2 ≤ B := by
    rw [show ∑ j : Fin s.card, ‖mf j ξ‖ ^ 2 = ∑ i ∈ s, ‖m i ξ‖ ^ 2 by
      rw [← Finset.sum_coe_sort s]; exact Equiv.sum_comp e fun i : ↥s ↦ ‖m i.val ξ‖ ^ 2]; exact hB ξ
  rw [show (∑ i ∈ s, eLpNorm (Lp.fourierMultiplierCLM ℂ ((m i).toLp ∞ volume) f) p volume ^
        p.toReal) ^ (1 / p.toReal) = eLpNorm (fun z : Fin s.card × E ↦
        (Lp.fourierMultiplierCLM ℂ ((mf z.1).toLp ∞ volume) f) z.2) p
      (Measure.count.prod (volume : Measure E)) by
    rw [TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm
        (aestronglyMeasurable_fin_prod fun j ↦ by dsimp only; exact Lp.aestronglyMeasurable _),
      eLpNorm_count_fin _ hp0 hp_top, ← Finset.sum_coe_sort s]
    exact congrArg (· ^ (1 / p.toReal)) (Equiv.sum_comp e fun i : ↥s ↦
      eLpNorm (Lp.fourierMultiplierCLM ℂ ((m i.val).toLp ∞ volume) f) p volume ^ p.toReal).symm]
  rcases hp2.eq_or_lt with rfl | hp2_lt
  · rw [show (B ^ (1 / (2 : ℝ≥0∞).toReal) * M ^ (1 - 2 / (2 : ℝ≥0∞).toReal) : ℝ≥0) =
        (Real.sqrt B).toNNReal by
      ext; simp only [ENNReal.toReal_ofNat, one_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        div_self, sub_self, NNReal.rpow_zero, mul_one, NNReal.coe_rpow, Real.sqrt_eq_rpow]
      exact (Real.coe_toNNReal _ (by positivity)).symm]
    exact eLpNorm_two_fin_multiplier_vec_le mf hBf f
  · exact eLpNorm_fin_multiplier_vec_le mf hB0 hM0 hBf (fun j ↦ hM (e j).val
      (e j).property) hp2_lt hp_top f

/-- **Bounded-overlap smooth affine multiplier vector inequality (`2 ≤ p < ∞`)**: for a fixed
Schwartz bump `φ : 𝓢(E, ℂ)` and invertible affine pullbacks `ξ ↦ A_i ξ + b_i`. -/
theorem smooth_affine_lp_sum_le {ι : Type*} (φ : 𝓢(E, ℂ)) (s : Finset ι)
    (A : ι → (E ≃L[ℝ] E)) (b : ι → E) {B : ℝ≥0}
    (hB : ∀ ξ : E, ∑ i ∈ s, ‖φ (A i ξ + b i)‖ ^ 2 ≤ B)
    {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp_top : p ≠ ∞) (f : Lp ℂ 2 (volume : Measure E)) :
    (∑ i ∈ s, eLpNorm (Lp.fourierMultiplierCLM ℂ ((affineSchwartz φ (A i) (b i)).toLp ∞ volume) f)
        p volume ^ p.toReal) ^ (1 / p.toReal) ≤
      ((B ^ (1 / p.toReal) *
          (eLpNorm (𝓕⁻ (φ : E → ℂ)) 1 volume).toNNReal ^ (1 - 2 / p.toReal) : ℝ≥0) : ℝ≥0∞) *
        eLpNorm f p volume := by
  have hK_fin : eLpNorm (𝓕⁻ (φ : E → ℂ)) 1 volume ≠ ∞ := by
    rw [← SchwartzMap.fourierInv_coe]
    exact ((𝓕⁻ φ).memLp 1 one_ne_zero volume).eLpNorm_lt_top.ne
  exact smooth_multiplier_lp_sum_le s (fun i ↦ affineSchwartz φ (A i) (b i)) (B := B)
    (M := (eLpNorm (𝓕⁻ (φ : E → ℂ)) 1 volume).toNNReal)
    (fun ξ ↦ by simpa only [affineSchwartz_apply] using hB ξ)
    (fun _ _ ↦ by rw [eLpNorm_fourierInv_affineSchwartz, ENNReal.coe_toNNReal hK_fin]) hp2 hp_top f

/-- `L^∞` endpoint of `smooth_affine_lp_sum_le`. -/
theorem smooth_affine_linfty_le (φ : 𝓢(E, ℂ)) (A : E ≃L[ℝ] E) (b : E)
    (f : Lp ℂ 2 (volume : Measure E)) :
    eLpNorm (Lp.fourierMultiplierCLM ℂ ((affineSchwartz φ A b).toLp ∞ volume) f) ∞ volume ≤
      eLpNorm (𝓕⁻ (φ : E → ℂ)) 1 volume * eLpNorm f ∞ volume := by
  rw [← eLpNorm_fourierInv_affineSchwartz φ A b]
  exact eLpNorm_top_fourierMultiplierCLM_schwartz_le (affineSchwartz φ A b) f

end SmoothVectorRieszThorin

/-! ### Step 3: Vector-valued cube projection inequality (`vector_cube_projection_le`) -/

section VectorCubeProjection

/-- **Finite overlap of dilated smooth cube bumps**: at most `2 ^ d` of the dilated bumps
`smoothCubeSymbol a hr` are nonzero at any frequency `ξ`. -/
theorem sum_norm_smoothCubeSymbol_sq_le {d : ℕ} (s : Finset (EuclideanSpace ℝ (Fin d)))
    {r : ℝ} (hr : 0 < r) (hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∃ i, 2 * r ≤ |a i - b i|)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ∑ a ∈ s, ‖smoothCubeSymbol a hr ξ‖ ^ 2 ≤ ((2 ^ d : ℕ) : ℝ) := by
  classical
  let active := s.filter fun a ↦ smoothCubeSymbol a hr ξ ≠ 0
  have hsum : ∑ a ∈ s, ‖smoothCubeSymbol a hr ξ‖ ^ 2 ≤ (active.card : ℝ) := by
    rw [show ∑ a ∈ s, ‖smoothCubeSymbol a hr ξ‖ ^ 2 =
        ∑ a ∈ active, ‖smoothCubeSymbol a hr ξ‖ ^ 2 by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases h : smoothCubeSymbol a hr ξ = 0
      · simp only [h, norm_zero, ne_eq, not_true_eq_false, ↓reduceIte]; norm_num
      · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]]
    exact (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun a _ ↦ by
      nlinarith [norm_smoothCubeSymbol_le_one a hr ξ,
        norm_nonneg (smoothCubeSymbol a hr ξ)]).trans_eq (by simp)
  have hinj : Set.InjOn (fun a : Ed d ↦ fun i : Fin d ↦ decide (ξ i ≤ a i))
      (active : Set (Ed d)) := by
    intro a ha b hb hEq; by_contra hne
    obtain ⟨has, ha_nz⟩ := Finset.mem_filter.1 ha; obtain ⟨hbs, hb_nz⟩ := Finset.mem_filter.1 hb
    obtain ⟨i, hi⟩ := hdisj a has b hbs hne
    have hclose (c : Ed d) (hc : smoothCubeSymbol c hr ξ ≠ 0) : |ξ i - c i| < 3 / 2 * r := by
      by_contra hge; push Not at hge; apply hc; rw [smoothCubeSymbol_apply]
      refine cubeBumpSchwartz_eq_zero_of_exists_ge ⟨i, ?_⟩
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hr]
      rwa [le_inv_mul_iff₀ hr, mul_comm]
    have ha_lt := abs_sub_lt_iff.1 (hclose a ha_nz); have hb_lt := abs_sub_lt_iff.1 (hclose b hb_nz)
    have hbool : decide (ξ i ≤ a i) = decide (ξ i ≤ b i) := congrFun hEq i
    by_cases hia : ξ i ≤ a i
    · have hib : ξ i ≤ b i := by simpa [hia] using hbool
      linarith [(abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩ : |a i - b i| < 2 * r)]
    · have hib : ¬ ξ i ≤ b i := by simpa [hia] using hbool
      linarith [(abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩ : |a i - b i| < 2 * r)]
  exact hsum.trans (by exact_mod_cast (Finset.card_le_card_of_injOn _
    (fun _ _ ↦ Finset.mem_univ _) hinj).trans_eq (by simp : Fintype.card (Fin d → Bool) = 2 ^ d))

/-- **Vector-valued cube projection inequality** (`2 ≤ p < ∞`), uniform in `r > 0` and the finite
collection `s` of pairwise disjoint-interior closed cubes `closedCube a r`. -/
theorem vector_cube_projection_le {d : ℕ} {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ {r : ℝ}, 0 < r → ∀ (s : Finset (EuclideanSpace ℝ (Fin d))),
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∃ i, 2 * r ≤ |a i - b i|) →
      ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        (∑ a ∈ s, eLpNorm (cubeFreqProj a r f) p volume ^ p.toReal) ^ (1 / p.toReal) ≤
          C * eLpNorm f p volume := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (two_pos.trans_le hp2).ne' hp_top
  obtain ⟨C1, hC1⟩ := exists_eLpNorm_cubeFreqProj_le (d := d)
    (lt_of_lt_of_le (by norm_num : (1 : ℝ≥0∞) < 2) hp2) hp_top
  set M : ℝ≥0 := (eLpNorm (𝓕⁻ (cubeBumpSchwartz d : _ → ℂ)) 1 volume).toNNReal
  set C2 : ℝ≥0 := ((2 ^ d : ℕ) : ℝ≥0) ^ (1 / p.toReal) * M ^ (1 - 2 / p.toReal)
  refine ⟨C1 * C2, fun {r} hr s hdisj f ↦ ?_⟩
  have hstep1 (a : Ed d) (_ : a ∈ s) : eLpNorm (cubeFreqProj a r f) p volume ^ p.toReal ≤
      (C1 : ℝ≥0∞) ^ p.toReal * eLpNorm (smoothCubeFreqProj a hr f) p volume ^ p.toReal := by
    rw [← cubeFreqProj_smoothCubeFreqProj a hr f, ← ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
    exact ENNReal.rpow_le_rpow (hC1 a r (smoothCubeFreqProj a hr f)) hp_pos.le
  let Ar : Ed d ≃L[ℝ] Ed d := ContinuousLinearEquiv.smulLeft (Units.mk0 r⁻¹ (inv_ne_zero hr.ne'))
  have hstep2 : (∑ a ∈ s, eLpNorm (smoothCubeFreqProj a hr f) p volume ^ p.toReal) ^
      (1 / p.toReal) ≤ (C2 : ℝ≥0∞) * eLpNorm f p volume := by
    simpa only [C2, M, Ar, smoothCubeFreqProj, smoothCubeSymbol] using
      smooth_affine_lp_sum_le (cubeBumpSchwartz d) s (fun _ ↦ Ar) (fun a ↦ -(r⁻¹ • a))
        (B := ((2 ^ d : ℕ) : ℝ≥0)) (fun ξ ↦ by
          simpa only [Ar, smoothCubeSymbol, affineSchwartz_apply, NNReal.coe_natCast] using
            sum_norm_smoothCubeSymbol_sq_le s hr hdisj ξ) hp2 hp_top f
  calc (∑ a ∈ s, eLpNorm (cubeFreqProj a r f) p volume ^ p.toReal) ^ (1 / p.toReal)
      ≤ ((C1 : ℝ≥0∞) ^ p.toReal * ∑ a ∈ s,
          eLpNorm (smoothCubeFreqProj a hr f) p volume ^ p.toReal) ^ (1 / p.toReal) := by
        rw [Finset.mul_sum]; exact ENNReal.rpow_le_rpow (Finset.sum_le_sum hstep1) (by positivity)
    _ = C1 * (∑ a ∈ s, eLpNorm (smoothCubeFreqProj a hr f) p volume ^ p.toReal) ^
          (1 / p.toReal) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div,
          ENNReal.rpow_rpow_inv hp_pos.ne']
    _ ≤ (C1 : ℝ≥0∞) * ((C2 : ℝ≥0∞) * eLpNorm f p volume) := mul_le_mul_right hstep2 _
    _ = ((C1 * C2 : ℝ≥0) : ℝ≥0∞) * eLpNorm f p volume := by
        simp only [C2, ENNReal.coe_mul, mul_assoc]

/-- Non-vacuity witness: a single cube `{a}` reduces the vector sum to `‖cubeFreqProj a r f‖_p`. -/
theorem vector_cube_projection_singleton {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (∑ c ∈ ({a} : Finset _), eLpNorm (cubeFreqProj c r f) p volume ^ p.toReal) ^ (1 / p.toReal) =
      eLpNorm (cubeFreqProj a r f) p volume := by
  rw [Finset.sum_singleton, one_div, ENNReal.rpow_rpow_inv (ENNReal.toReal_pos hp0 hp_top).ne']

end VectorCubeProjection

end PaperLib.MeasureTheory
