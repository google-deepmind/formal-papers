module

public import PaperLib.Analysis.Distribution.Homogeneous.Dilation
public import TauCeti.Analysis.Distribution.SmulLeft

import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Analysis.Distribution.Order
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Positively Homogeneous Distributions and Euler's Homogeneous Distribution Theorem

This module builds on `PaperLib.Analysis.Distribution.Homogeneous.Dilation` to develop
positively homogeneous distributions of real degree on open cones, degree-shift calculus under
directional differentiation and homogeneous smooth multiplication, homogeneity and parity of the
Dirac distribution at the origin and its iterated directional derivatives, the coordinate-free
radial Euler operator on distributions, and Euler's differential characterization of positively
homogeneous distributions together with concrete non-vacuity and degree-separation witnesses.

## Main declarations

* `Distribution.dilatePos`, `Distribution.IsPosHomogeneous`, `Distribution.posHomogeneousSubmodule`:
  totalized positive-scalar dilation on an open cone `Ω`, positive homogeneity of degree `deg : ℝ`,
  its geometric pullback and pointwise characterizations
  (`isPosHomogeneous_iff_homothetyPullbackCLM`, `isPosHomogeneous_iff_apply`), and the linear
  subspace of positively homogeneous distributions of fixed degree.
* `Distribution.IsPosHomogeneous.lineDerivOp`, `Distribution.IsPosHomogeneous.iteratedLineDerivOp`,
  `Distribution.IsPosHomogeneous.smulLeftCLM`: degree-shift laws under directional differentiation
  and smooth homogeneous multiplication.
* `Distribution.eulerOp`, `Distribution.eulerOp_eq_sum_basis`: coordinate-free radial Euler
  operator on `𝓓'(Ω, F)` and its finite-basis expansion `∑ i, b_i^* (∂_{b_i} T)`.
* `Distribution.homothetyPullbackCLM_ofFun`, `Distribution.isEven_delta_zero`,
  `Distribution.isPosHomogeneous_delta_zero`,
  `Distribution.isPosHomogeneous_iteratedLineDerivOp_delta_zero`,
  `Distribution.reflectCLM_iteratedLineDerivOp_delta_zero`: homothety pullback of regular
  distributions and parity/homogeneity of `delta 0` and its iterated directional derivatives.
* `Distribution.hasDerivAt_dilatePos_apply`, `Distribution.isPosHomogeneous_iff_eulerOp_eq_smul`,
  `Distribution.isPosHomogeneous_iff_sum_basis_eq_smul`: radial differentiability of dilation
  pairings and Euler's homogeneous distribution theorem
  `IsPosHomogeneous hΩ deg T ↔ eulerOp T = deg • T`.
* `Distribution.exists_not_isOpenCone`, `Distribution.delta_zero_ne_zero`,
  `Distribution.lineDerivOp_one_delta_zero_ne_zero`, `Distribution.delta_zero_real_witness`,
  `Distribution.lineDerivOp_one_delta_zero_real_witness`: non-vacuity and degree-separation
  witnesses on the real line.

## References

* Ricardo Estrada, Kevin Kellinsky-Gonzalez, *Distributional point values and delta sequences*,
  arXiv:2102.13641 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Filter Metric Set TopologicalSpace MeasureTheory
open scoped ContDiff Distributions LineDeriv Topology

/-! ### Positively homogeneous distributions, radial Euler operator, and Euler's theorem -/

namespace Distribution

section TopologicalVectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E} {n : ℕ∞}
  {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F] {r s : ℝ}

/-- Totalized positive-scalar dilation on an open cone `Ω`: equals `dilateCLM hr.ne' (hΩ hr)` for
`0 < r` and `0` for `r ≤ 0`. -/
def dilatePos (hΩ : IsOpenCone Ω) (r : ℝ) : 𝓓'^{n}(Ω, F) →L[ℝ] 𝓓'^{n}(Ω, F) :=
  if hr : 0 < r then dilateCLM hr.ne' (hΩ.mapsTo hr) else 0

/-- Definitional unfolding of `Distribution.dilatePos`. -/
theorem dilatePos_def (hΩ : IsOpenCone Ω) (r : ℝ) :
    (dilatePos hΩ r : 𝓓'^{n}(Ω, F) →L[ℝ] 𝓓'^{n}(Ω, F)) =
      if hr : 0 < r then dilateCLM hr.ne' (hΩ.mapsTo hr) else 0 := rfl

/-- For `0 < r`, `dilatePos hΩ r` equals `dilateCLM hr.ne' (hΩ.mapsTo hr)`. -/
theorem dilatePos_of_pos (hΩ : IsOpenCone Ω) (hr : 0 < r) :
    (dilatePos hΩ r : 𝓓'^{n}(Ω, F) →L[ℝ] 𝓓'^{n}(Ω, F)) = dilateCLM hr.ne' (hΩ.mapsTo hr) := by
  simp [dilatePos_def, hr]

/-- For `r ≤ 0`, `dilatePos hΩ r` is the zero operator. -/
theorem dilatePos_of_nonpos (hΩ : IsOpenCone Ω) (hr : r ≤ 0) :
    (dilatePos hΩ r : 𝓓'^{n}(Ω, F) →L[ℝ] 𝓓'^{n}(Ω, F)) = 0 := by simp [dilatePos_def, not_lt.2 hr]

/-- At `r = 1`, `dilatePos hΩ 1` acts as the identity. -/
@[simp]
theorem dilatePos_one (hΩ : IsOpenCone Ω) (T : 𝓓'^{n}(Ω, F)) :
    dilatePos hΩ 1 T = T := by rw [dilatePos_of_pos hΩ one_pos, dilateCLM_one]

/-- Semigroup law for `dilatePos` on positive scalars:
`dilatePos hΩ (r * s) T = dilatePos hΩ r (dilatePos hΩ s T)`. -/
theorem dilatePos_mul (hΩ : IsOpenCone Ω) (hr : 0 < r) (hs : 0 < s) (T : 𝓓'^{n}(Ω, F)) :
    dilatePos hΩ (r * s) T = dilatePos hΩ r (dilatePos hΩ s T) := by
  rw [dilatePos_of_pos hΩ (mul_pos hr hs), dilatePos_of_pos hΩ hr, dilatePos_of_pos hΩ hs]
  exact dilateCLM_mul hr.ne' hs.ne' (hΩ.mapsTo hr) (hΩ.mapsTo hs) (hΩ.mapsTo (mul_pos hr hs)) T

/-- A distribution `T ∈ 𝓓'^{n}(Ω, F)` on an open cone `Ω` is positively homogeneous of degree
`deg : ℝ` if `D_r^* T = r ^ ((finrank ℝ E : ℝ) + deg) • T` for every `r > 0` (equivalently
`σ_r^* T = r ^ deg • T`). -/
def IsPosHomogeneous (hΩ : IsOpenCone Ω) (deg : ℝ)
    (T : 𝓓'^{n}(Ω, F)) : Prop :=
  ∀ ⦃r : ℝ⦄ (hr : 0 < r),
    dilateCLM hr.ne' (hΩ hr) T = (r ^ ((Module.finrank ℝ E : ℝ) + deg)) • T

/-- Definitional characterization of `Distribution.IsPosHomogeneous`. -/
@[simp, grind =]
theorem isPosHomogeneous_iff (hΩ : IsOpenCone Ω) (deg : ℝ)
    (T : 𝓓'^{n}(Ω, F)) :
    IsPosHomogeneous hΩ deg T ↔
      ∀ ⦃r : ℝ⦄ (hr : 0 < r),
        dilateCLM hr.ne' (hΩ hr) T = (r ^ ((Module.finrank ℝ E : ℝ) + deg)) • T := Iff.rfl

/-- Characterization of positive homogeneity in terms of the geometric homothety pullback:
`IsPosHomogeneous hΩ deg T ↔ ∀ r > 0, σ_r^* T = r ^ deg • T`. -/
theorem isPosHomogeneous_iff_homothetyPullbackCLM (hΩ : IsOpenCone Ω)
    (deg : ℝ) (T : 𝓓'^{n}(Ω, F)) :
    IsPosHomogeneous hΩ deg T ↔
      ∀ ⦃r : ℝ⦄ (hr : 0 < r), homothetyPullbackCLM hr (hΩ hr) T = (r ^ deg) • T := by
  refine ⟨fun hT r hr ↦ ?_, fun hT r hr ↦ ?_⟩
  · rw [homothetyPullbackCLM_def, smul_apply, hT hr, smul_smul,
      ← Real.rpow_add hr, neg_add_cancel_left]
  · have h := congrArg ((r ^ (Module.finrank ℝ E : ℝ)) • ·) (hT hr)
    simpa only [homothetyPullbackCLM_def, smul_apply, smul_smul,
      ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, one_smul] using h

/-- Pointwise test-function pairing characterization of positive homogeneity. -/
theorem isPosHomogeneous_iff_apply (hΩ : IsOpenCone Ω) (deg : ℝ)
    (T : 𝓓'^{n}(Ω, F)) :
    IsPosHomogeneous hΩ deg T ↔
      ∀ ⦃r : ℝ⦄ (hr : 0 < r) (φ : 𝓓^{n}(Ω, ℝ)),
        T (TestFunction.dilateCLM hr.ne' (hΩ hr) φ) =
          (r ^ ((Module.finrank ℝ E : ℝ) + deg)) • T φ :=
  ⟨fun hT r hr φ ↦ by rw [← dilateCLM_apply, hT hr, smul_apply],
    fun hT r hr ↦ by ext φ; rw [dilateCLM_apply, smul_apply]; exact hT hr φ⟩

/-- Evaluation of `dilatePos` on a positively homogeneous distribution for `0 < r`. -/
theorem IsPosHomogeneous.dilatePos_eq {hΩ : IsOpenCone Ω} {deg : ℝ}
    {T : 𝓓'^{n}(Ω, F)} (hT : IsPosHomogeneous hΩ deg T) (hr : 0 < r) :
    dilatePos hΩ r T = (r ^ ((Module.finrank ℝ E : ℝ) + deg)) • T := by
  rw [dilatePos_of_pos hΩ hr]
  exact hT hr

/-- The zero distribution is positively homogeneous of every degree `deg`. -/
theorem isPosHomogeneous_zero (hΩ : IsOpenCone Ω) (deg : ℝ) :
    IsPosHomogeneous hΩ deg (0 : 𝓓'^{n}(Ω, F)) := by
  intro r hr
  simp

/-- Positively homogeneous distributions of fixed degree `deg` are closed under addition. -/
theorem IsPosHomogeneous.add {hΩ : IsOpenCone Ω} {deg : ℝ}
    {T₁ T₂ : 𝓓'^{n}(Ω, F)} (h₁ : IsPosHomogeneous hΩ deg T₁)
    (h₂ : IsPosHomogeneous hΩ deg T₂) : IsPosHomogeneous hΩ deg (T₁ + T₂) := by
  intro r hr
  rw [map_add, h₁ hr, h₂ hr, smul_add]

/-- Positively homogeneous distributions of fixed degree `deg` are closed under negation. -/
theorem IsPosHomogeneous.neg {hΩ : IsOpenCone Ω} {deg : ℝ}
    {T : 𝓓'^{n}(Ω, F)} (hT : IsPosHomogeneous hΩ deg T) : IsPosHomogeneous hΩ deg (-T) := by
  intro r hr
  rw [map_neg, hT hr, smul_neg]

/-- Positively homogeneous distributions of fixed degree `deg` are closed under subtraction. -/
theorem IsPosHomogeneous.sub {hΩ : IsOpenCone Ω} {deg : ℝ}
    {T₁ T₂ : 𝓓'^{n}(Ω, F)} (h₁ : IsPosHomogeneous hΩ deg T₁)
    (h₂ : IsPosHomogeneous hΩ deg T₂) : IsPosHomogeneous hΩ deg (T₁ - T₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Positively homogeneous distributions of fixed degree `deg` are closed under real scalar
multiplication. -/
theorem IsPosHomogeneous.smul {hΩ : IsOpenCone Ω} {deg : ℝ}
    {T : 𝓓'^{n}(Ω, F)} (hT : IsPosHomogeneous hΩ deg T) (c : ℝ) :
    IsPosHomogeneous hΩ deg (c • T) := by
  intro r hr
  rw [map_smul, hT hr, smul_comm]

/-- Linear subspace of distributions in `𝓓'^{n}(Ω, F)` that are positively homogeneous of degree
`deg : ℝ`. -/
def posHomogeneousSubmodule (hΩ : IsOpenCone Ω) (deg : ℝ) :
    Submodule ℝ 𝓓'^{n}(Ω, F) where
  carrier := {T | IsPosHomogeneous hΩ deg T}
  zero_mem' := isPosHomogeneous_zero hΩ deg
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' c _ hT := hT.smul c

/-- Membership in `Distribution.posHomogeneousSubmodule` is equivalent to `IsPosHomogeneous`. -/
@[simp, grind =]
theorem mem_posHomogeneousSubmodule (hΩ : IsOpenCone Ω) (deg : ℝ)
    (T : 𝓓'^{n}(Ω, F)) :
    T ∈ posHomogeneousSubmodule hΩ deg ↔ IsPosHomogeneous hΩ deg T := Iff.rfl

/-- Directional differentiation lowers the degree of a positively homogeneous distribution by `1`:
if `T` is positively homogeneous of degree `deg`, then `∂_{v} T` is positively homogeneous of
degree `deg - 1`. -/
theorem IsPosHomogeneous.lineDerivOp {hΩ : IsOpenCone Ω} {deg : ℝ}
    {T : 𝓓'(Ω, F)} (hT : IsPosHomogeneous hΩ deg T) (v : E) :
    IsPosHomogeneous hΩ (deg - 1) (∂_{v} T) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  intro r hr
  rw [dilateCLM_lineDerivOp, hT hr, LineDeriv.lineDerivOp_smul, smul_smul]
  congr 1
  rw [show d + (deg - 1) = (d + deg) - 1 by ring, Real.rpow_sub hr, Real.rpow_one,
    inv_mul_eq_div]

/-- Iterated directional differentiation along `m : Fin k → E` lowers the degree of a positively
homogeneous distribution by `k`. -/
theorem IsPosHomogeneous.iteratedLineDerivOp {hΩ : IsOpenCone Ω}
    {deg : ℝ} {T : 𝓓'(Ω, F)} (hT : IsPosHomogeneous hΩ deg T) {k : ℕ} (m : Fin k → E) :
    IsPosHomogeneous hΩ (deg - k) (∂^{m} T) := by
  induction k generalizing deg with
  | zero => simpa using hT
  | succ k ih =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left]
    simpa [Nat.cast_add, Nat.cast_one, sub_sub] using (ih hT (Fin.tail m)).lineDerivOp (m 0)

/-- Multiplication by a `C^n` positively homogeneous scalar function `g` of degree `μ` shifts the
degree of a positively homogeneous distribution `T` of degree `deg` to `deg + μ`. -/
theorem IsPosHomogeneous.smulLeftCLM {hΩ : IsOpenCone Ω} {deg μ : ℝ}
    {g : E → ℝ} (hg : ContDiff ℝ n g) (hhom : ∀ ⦃r : ℝ⦄, 0 < r → ∀ x, g (r • x) = r ^ μ * g x)
    {T : 𝓓'^{n}(Ω, F)} (hT : IsPosHomogeneous hΩ deg T) :
    IsPosHomogeneous hΩ (deg + μ) (smulLeftCLM Ω F n g T) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  intro r hr
  ext φ
  rw [dilateCLM_apply, coe_smulLeftCLM, Function.comp_apply,
    TestFunction.smulLeftCLM_dilateCLM hg hhom hr, map_smul,
    ← dilateCLM_apply hr.ne' (hΩ.mapsTo hr), hT hr]
  simp only [smul_apply, coe_smulLeftCLM, Function.comp_apply, smul_smul, ← Real.rpow_add hr]
  congr 2
  ring

/-- Coordinate-free radial Euler operator `eulerOp : 𝓓'(Ω, F) →L[ℝ] 𝓓'(Ω, F)` defined by
transposition as `(eulerOp T) φ = -T (eulerCLM φ + (finrank ℝ E) • φ)`. -/
def eulerOp : 𝓓'(Ω, F) →L[ℝ] 𝓓'(Ω, F) :=
  -(TestFunction.eulerCLM +
    (Module.finrank ℝ E : ℝ) • ContinuousLinearMap.id ℝ 𝓓(Ω, ℝ)).precompCompactConvergenceCLM F

/-- Definitional unfolding of `Distribution.eulerOp`. -/
theorem eulerOp_def :
    (eulerOp : 𝓓'(Ω, F) →L[ℝ] 𝓓'(Ω, F)) =
      -(TestFunction.eulerCLM +
        (Module.finrank ℝ E : ℝ) •
          ContinuousLinearMap.id ℝ 𝓓(Ω, ℝ)).precompCompactConvergenceCLM F := rfl

/-- Pairing of `Distribution.eulerOp T` with a test function `φ`. -/
@[simp, grind =]
theorem eulerOp_apply (T : 𝓓'(Ω, F)) (φ : 𝓓(Ω, ℝ)) :
    eulerOp T φ = -T (TestFunction.eulerCLM φ + (Module.finrank ℝ E : ℝ) • φ) := rfl

/-- Basis expansion of the radial Euler operator: for any finite basis `b` of `E`,
`eulerOp T = ∑ i, b_i^* (∂_{b_i} T)`. -/
theorem eulerOp_eq_sum_basis [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) (T : 𝓓'(Ω, F)) :
    eulerOp T =
      ∑ i, smulLeftCLM Ω F ⊤ (LinearMap.toContinuousLinearMap (b.coord i)) (∂_{b i} T) := by
  ext φ
  have hrhs : (∑ i, smulLeftCLM Ω F ⊤ (LinearMap.toContinuousLinearMap (b.coord i))
      (∂_{b i} T)) φ =
      ∑ i, -T (∂_{b i} (TestFunction.smulLeftCLM Ω ℝ ⊤
        (LinearMap.toContinuousLinearMap (b.coord i)) φ)) := by
    rw [show (∑ i, smulLeftCLM Ω F ⊤ (LinearMap.toContinuousLinearMap (b.coord i))
        (∂_{b i} T)) φ = ∑ i, smulLeftCLM Ω F ⊤ (LinearMap.toContinuousLinearMap (b.coord i))
        (∂_{b i} T) φ by simp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coe_smulLeftCLM, Function.comp_apply, lineDerivOp_apply_apply, map_neg]
  rw [eulerOp_apply, hrhs, Finset.sum_neg_distrib, ← map_sum,
    TestFunction.sum_lineDerivOp_smulLeftCLM_coord b φ]

end TopologicalVectorSpace

section DiracAndOfFun

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V Ω : Opens E} {n : ℕ∞}

/-- On a finite-dimensional real normed space `E` equipped with an additive Haar measure `μ`, the
geometric homothety pullback `σ_r^*` sends the regular distribution of a locally integrable
function `f` on `Ω` to that of `x ↦ f (r • x)` on `V`. -/
theorem homothetyPullbackCLM_ofFun [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℝ} (hr : 0 < r)
    (hVO : Set.MapsTo (fun x : E ↦ r • x) V Ω) (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → F}
    (hf : LocallyIntegrableOn f Ω μ) :
    homothetyPullbackCLM hr hVO (ofFun Ω f μ n) = ofFun V (fun x ↦ f (r • x)) μ n := by
  rw [homothetyPullbackCLM_eq_compCLMOfContinuousLinearEquiv,
    compCLMOfContinuousLinearEquiv_ofFun _ _ μ hf]
  rfl

/-- The Dirac distribution `delta 0` at the origin is even on any symmetric open set `Ω`. -/
theorem isEven_delta_zero (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) :
    IsEven hΩ (delta 0 : 𝓓'^{n}(Ω, ℝ)) := by
  rw [isEven_iff]
  ext φ
  simp

/-- On any open cone `Ω`, the Dirac distribution `delta 0` is positively homogeneous of degree
`-(finrank ℝ E : ℝ)`. -/
theorem isPosHomogeneous_delta_zero (hΩ : IsOpenCone Ω) :
    IsPosHomogeneous hΩ (-(Module.finrank ℝ E : ℝ)) (delta 0 : 𝓓'^{n}(Ω, ℝ)) := by
  intro r hr
  ext φ
  simp

/-- For any directions `m : Fin k → E` on an open cone `Ω`, the iterated directional derivative
`∂^{m} (delta 0)` is positively homogeneous of degree `-(finrank ℝ E : ℝ) - k`. -/
theorem isPosHomogeneous_iteratedLineDerivOp_delta_zero
    (hΩ : IsOpenCone Ω) {k : ℕ} (m : Fin k → E) :
    IsPosHomogeneous hΩ (-(Module.finrank ℝ E : ℝ) - k) (∂^{m} (delta 0 : 𝓓'(Ω, ℝ))) :=
  (isPosHomogeneous_delta_zero hΩ).iteratedLineDerivOp m

/-- On any symmetric open set `Ω`, the `k`-th iterated directional derivative `∂^{m} (delta 0)`
transforms under reflection with parity `(-1) ^ k`. -/
theorem reflectCLM_iteratedLineDerivOp_delta_zero (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω)
    {k : ℕ} (m : Fin k → E) :
    reflectCLM hΩ (∂^{m} (delta 0 : 𝓓'(Ω, ℝ))) =
      (-1 : ℝ) ^ k • ∂^{m} (delta 0 : 𝓓'(Ω, ℝ)) := by
  rw [reflectCLM_iteratedLineDerivOp, isEven_delta_zero hΩ]

end DiracAndOfFun

section EulerTheorem

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E}

/-- Auxiliary radial derivative in the inverse dilation variable `u ↦ dilatePos hΩ u⁻¹ T φ` at
`u > 0`, proved on an arbitrary normed space `E` via local finite order and the uniform parameter
Taylor remainder estimate `HasCompactSupport.exists_norm_iteratedFDeriv_prod_right_sub_sub_le`. -/
private theorem hasDerivAt_dilateInv_apply (hΩ : IsOpenCone Ω) (T : 𝓓'(Ω, F))
    (φ : 𝓓(Ω, ℝ)) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun t : ℝ ↦ dilatePos hΩ t⁻¹ T φ)
      (u⁻¹ • T (TestFunction.dilateCLM (inv_ne_zero hu.ne') (hΩ.mapsTo (inv_pos.2 hu))
        (TestFunction.eulerCLM φ))) u := by
  let c : ContDiffBump u := ⟨u / 4, u / 2, by linarith, by linarith⟩
  have hrIn : c.rIn = u / 4 := rfl
  have hrOut : c.rOut = u / 2 := rfl
  let g : ℝ × E → ℝ := fun p ↦ c p.1 * φ (p.1 • p.2)
  have hg : ContDiff ℝ ∞ g :=
    (c.contDiff.comp contDiff_fst).mul (φ.contDiff.comp (contDiff_fst.smul contDiff_snd))
  have hc_sub : tsupport (c : ℝ → ℝ) ⊆ Icc (u / 2) (3 * u / 2) := by
    rw [c.tsupport_eq, Real.closedBall_eq_Icc, hrOut]
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hS_compact : IsCompact ((fun q : ℝ × E ↦ (q.1, q.1⁻¹ • q.2)) ''
      (Icc (u / 2) (3 * u / 2) ×ˢ tsupport (φ : E → ℝ))) := by
    refine (isCompact_Icc.prod φ.hasCompactSupport).image_of_continuousOn ?_
    refine continuousOn_fst.prodMk (ContinuousOn.smul ?_ continuousOn_snd)
    exact ContinuousOn.inv₀ continuousOn_fst fun q hq ↦ by linarith [hq.1.1]
  have hgc : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact hS_compact fun p hp ↦ ?_
    rw [Function.mem_support, mul_ne_zero_iff] at hp
    have hp1 : p.1 ∈ Icc (u / 2) (3 * u / 2) := hc_sub (subset_tsupport _ hp.1)
    have hp1_ne : p.1 ≠ 0 := by linarith [hp1.1]
    exact ⟨(p.1, p.1 • p.2), ⟨hp1, subset_tsupport _ hp.2⟩, by simp [smul_smul, hp1_ne]⟩
  let Kset : Set E := (fun q : ℝ × E ↦ q.1⁻¹ • q.2) ''
    (Icc (u / 2) (3 * u / 2) ×ˢ tsupport (φ : E → ℝ))
  have hK_compact : IsCompact Kset := by
    refine (isCompact_Icc.prod φ.hasCompactSupport).image_of_continuousOn ?_
    exact (ContinuousOn.inv₀ continuousOn_fst fun q hq ↦ by linarith [hq.1.1]).smul continuousOn_snd
  let K : Compacts E := ⟨Kset, hK_compact⟩
  have hKΩ : (K : Set E) ⊆ Ω := by
    rintro _ ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩
    exact hΩ.mapsTo (inv_pos.2 (by linarith [ht.1])) (φ.tsupport_subset hz)
  obtain ⟨N, C, _, _, hT⟩ := T.exists_norm_apply_le (K := K) hKΩ
  have ht_pos : ∀ {h : ℝ}, ‖h‖ ≤ u / 4 → 0 < u + h := fun hh ↦ by
    rw [Real.norm_eq_abs, abs_le] at hh; linarith
  have ht_mem : ∀ {h : ℝ}, ‖h‖ ≤ u / 4 → u + h ∈ Icc (u / 2) (3 * u / 2) := fun hh ↦ by
    rw [Real.norm_eq_abs, abs_le] at hh; exact ⟨by linarith, by linarith⟩
  let ψ₀ : 𝓓(Ω, ℝ) := TestFunction.dilateCLM (inv_ne_zero hu.ne') (hΩ.mapsTo (inv_pos.2 hu)) φ
  let ψe : 𝓓(Ω, ℝ) :=
    TestFunction.dilateCLM (inv_ne_zero hu.ne') (hΩ.mapsTo (inv_pos.2 hu)) (TestFunction.eulerCLM φ)
  let R (h : ℝ) : 𝓓(Ω, ℝ) :=
    if hh : ‖h‖ ≤ u / 4 then
      TestFunction.dilateCLM (inv_ne_zero (ht_pos hh).ne') (hΩ.mapsTo (inv_pos.2 (ht_pos hh))) φ -
        ψ₀ - (h * u⁻¹) • ψe
    else 0
  have htsupp_dil : ∀ {t : ℝ} (ht : t ∈ Icc (u / 2) (3 * u / 2)) (χ : 𝓓(Ω, ℝ)),
      tsupport χ ⊆ tsupport φ →
      tsupport (TestFunction.dilateCLM (inv_ne_zero (by linarith [ht.1] : (0 : ℝ) < t).ne')
        (hΩ.mapsTo (inv_pos.2 (by linarith [ht.1]))) χ : E → ℝ) ⊆ K := by
    intro t ht χ hχ
    have ht0 : (0 : ℝ) < t := by linarith [ht.1]
    refine closure_minimal (fun x hx ↦ ?_) K.isCompact.isClosed
    rw [Function.mem_support, TestFunction.dilateCLM_apply, inv_inv] at hx
    exact ⟨(t, t • x), ⟨ht, hχ (subset_tsupport _ hx)⟩, by simp [smul_smul, ht0.ne']⟩
  have hu_mem : u ∈ Icc (u / 2) (3 * u / 2) := ⟨by linarith, by linarith⟩
  have hR_eq : ∀ {h : ℝ} (hh : ‖h‖ ≤ u / 4),
      (R h : E → ℝ) = fun x ↦ g (u + h, x) - g (u, x) - fderiv ℝ g (u, x) (h, 0) := by
    intro h hh
    ext x
    have hc1 : c (u + h) = 1 := c.one_of_mem_closedBall <| by
      rw [mem_closedBall, Real.dist_eq, hrIn]
      simpa [Real.norm_eq_abs] using hh
    have hcu : c u = 1 := c.one_of_mem_closedBall <| by
      rw [hrIn]
      exact mem_closedBall_self (by linarith)
    have hrIn_pos : 0 < c.rIn := by rw [hrIn]; linarith
    have hslice_ev : (fun t : ℝ ↦ g (t, x)) =ᶠ[𝓝 u] fun t : ℝ ↦ φ (t • x) := by
      filter_upwards [closedBall_mem_nhds u hrIn_pos] with t ht
      simp [g, c.one_of_mem_closedBall ht]
    have hprod : HasDerivAt (fun t : ℝ ↦ (t, x)) ((1 : ℝ), (0 : E)) u :=
      ((hasFDerivAt_id u).prodMk (hasFDerivAt_const x u)).hasDerivAt
    have hd1 : HasDerivAt (fun t : ℝ ↦ g (t, x)) (fderiv ℝ g (u, x) (1, 0)) u := by
      have hg_at : HasFDerivAt g (fderiv ℝ g (u, x)) ((fun t : ℝ ↦ (t, x)) u) :=
        (hg.differentiable (by simp) (u, x)).hasFDerivAt
      exact hg_at.comp_hasDerivAt u hprod
    have hd2 : HasDerivAt (fun t : ℝ ↦ φ (t • x)) (fderiv ℝ (φ : E → ℝ) (u • x) x) u := by
      have hd2' : HasDerivAt (fun t : ℝ ↦ φ (t • x))
          (fderiv ℝ (φ : E → ℝ) (u • x) ((1 : ℝ) • x)) u :=
        (φ.contDiff.differentiable (by simp) (u • x)).hasFDerivAt.comp_hasDerivAt u
          ((hasDerivAt_id u).smul_const x)
      rwa [one_smul] at hd2'
    have hdf1 : fderiv ℝ g (u, x) (1, 0) = fderiv ℝ (φ : E → ℝ) (u • x) x :=
      hd1.unique (hd2.congr_of_eventuallyEq hslice_ev)
    have hdf : fderiv ℝ g (u, x) (h, 0) = h * fderiv ℝ (φ : E → ℝ) (u • x) x := by
      have hvec : ((h, (0 : E)) : ℝ × E) = h • ((1 : ℝ), (0 : E)) := by simp
      rw [hvec, map_smul, hdf1, smul_eq_mul]
    have hR_dite : R h =
        TestFunction.dilateCLM (inv_ne_zero (ht_pos hh).ne') (hΩ.mapsTo (inv_pos.2 (ht_pos hh))) φ -
          ψ₀ - (h * u⁻¹) • ψe :=
      dite_eq_left_of_eq_true (eq_true hh)
    have hRh : R h x = φ ((u + h) • x) - φ (u • x) -
        (h * u⁻¹) * fderiv ℝ (φ : E → ℝ) (u • x) (u • x) := by
      rw [hR_dite]
      simp [ψ₀, ψe]
    rw [hRh, hdf]
    simp only [g, hc1, hcu, one_mul, map_smul, smul_eq_mul]
    field_simp [hu.ne']
  have hu4_pos : 0 < u / 4 := by linarith
  have hδ' : ∀ᶠ h in 𝓝 (0 : ℝ), ‖h‖ ≤ u / 4 := by
    filter_upwards [closedBall_mem_nhds (0 : ℝ) hu4_pos] with h hh using
      mem_closedBall_zero_iff.1 hh
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine (isLittleO_apply_of_norm_iteratedFDeriv_le (R := R) hT ?_ fun i _ ε hε ↦ ?_).congr'
    ?_ EventuallyEq.rfl
  · filter_upwards [hδ'] with h hh
    have hsub1 := htsupp_dil (ht_mem hh) φ Subset.rfl
    have hsub2 := htsupp_dil hu_mem φ Subset.rfl
    have hsub3 := htsupp_dil hu_mem _ (TestFunction.tsupport_eulerCLM_subset φ)
    refine closure_minimal (fun x hx ↦ ?_) K.isCompact.isClosed
    by_contra hxK
    apply hx
    have h1 : TestFunction.dilateCLM (inv_ne_zero (ht_pos hh).ne')
        (hΩ.mapsTo (inv_pos.2 (ht_pos hh))) φ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ hxK (hsub1 hm)
    have h2 : ψ₀ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hxK (hsub2 hm)
    have h3 : ψe x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hxK (hsub3 hm)
    have hRh : R h =
        TestFunction.dilateCLM (inv_ne_zero (ht_pos hh).ne') (hΩ.mapsTo (inv_pos.2 (ht_pos hh))) φ -
          ψ₀ - (h * u⁻¹) • ψe :=
      dite_eq_left_of_eq_true (eq_true hh)
    rw [hRh]
    simp [h1, h2, h3]
  · obtain ⟨δ, hδ, hrem⟩ := hgc.exists_norm_iteratedFDeriv_prod_right_sub_sub_le
      hg (n := ∞) (i := i) (by exact_mod_cast le_top) u hε
    filter_upwards [hδ', ball_mem_nhds (0 : ℝ) hδ] with h hh hhr
    rw [hR_eq hh]
    exact hrem h (mem_ball_zero_iff.1 hhr)
  · filter_upwards [hδ'] with h hh
    simp only [R, hh, dite_true, map_sub, map_smul, smul_smul,
      dilatePos_of_pos hΩ (inv_pos.2 (ht_pos hh)), dilatePos_of_pos hΩ (inv_pos.2 hu),
      dilateCLM_apply, ψ₀, ψe]

/-- Radial derivative of the dilation pairing `s ↦ (D_s^* T) φ` on an open cone `Ω` at `r > 0`:
`d/ds [(D_s^* T) φ] |_{s = r} = r⁻¹ • (D_r^* ((finrank ℝ E) • T + eulerOp T)) φ`. -/
theorem hasDerivAt_dilatePos_apply (hΩ : IsOpenCone Ω) (T : 𝓓'(Ω, F))
    (φ : 𝓓(Ω, ℝ)) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ ↦ dilatePos hΩ s T φ)
      (r⁻¹ • dilatePos hΩ r ((Module.finrank ℝ E : ℝ) • T + eulerOp T) φ) r := by
  have hcomp := (hasDerivAt_dilateInv_apply hΩ T φ (inv_pos.2 hr)).scomp r (hasDerivAt_inv hr.ne')
  have hfun : ((fun t : ℝ ↦ dilatePos hΩ t⁻¹ T φ) ∘ Inv.inv) = fun s : ℝ ↦ dilatePos hΩ s T φ := by
    ext s
    simp
  rw [hfun] at hcomp
  refine hcomp.congr_deriv ?_
  have hval : dilatePos hΩ r ((Module.finrank ℝ E : ℝ) • T + eulerOp T) φ =
      -T (TestFunction.dilateCLM hr.ne' (hΩ.mapsTo hr) (TestFunction.eulerCLM φ)) := by
    rw [dilatePos_of_pos hΩ hr, dilateCLM_apply]
    simp [TestFunction.dilateCLM_eulerCLM]
  have hdil : TestFunction.dilateCLM (inv_ne_zero (inv_pos.2 hr).ne')
      (hΩ.mapsTo (inv_pos.2 (inv_pos.2 hr))) (TestFunction.eulerCLM φ) =
      TestFunction.dilateCLM hr.ne' (hΩ.mapsTo hr) (TestFunction.eulerCLM φ) := by ext x; simp
  have hsc : -(r ^ 2)⁻¹ * r⁻¹⁻¹ = -r⁻¹ := by
    field_simp [hr.ne']
  rw [hdil, hval, smul_neg, smul_smul, hsc, neg_smul]

/-- Euler's homogeneous distribution theorem: on an open cone `Ω`, a distribution
`T ∈ 𝓓'(Ω, F)` is positively homogeneous of degree `deg : ℝ` if and only if
`eulerOp T = deg • T`. -/
theorem isPosHomogeneous_iff_eulerOp_eq_smul (hΩ : IsOpenCone Ω)
    (deg : ℝ) (T : 𝓓'(Ω, F)) :
    IsPosHomogeneous hΩ deg T ↔ eulerOp T = deg • T := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  constructor
  · intro hT
    ext φ
    have h1 := hasDerivAt_dilatePos_apply hΩ T φ one_pos
    have hev : (fun s : ℝ ↦ dilatePos hΩ s T φ) =ᶠ[𝓝 1] fun s : ℝ ↦ (s ^ (d + deg)) • T φ := by
      filter_upwards [Ioi_mem_nhds one_pos] with s hs
      rw [hT.dilatePos_eq hs, smul_apply]
    have h2 : HasDerivAt (fun s : ℝ ↦ (s ^ (d + deg)) • T φ) ((d + deg) • T φ) 1 := by
      simpa using (Real.hasDerivAt_rpow_const (p := d + deg) (Or.inl one_ne_zero)).smul_const (T φ)
    have heq := (h2.congr_of_eventuallyEq hev).unique h1
    rw [inv_one, one_smul, dilatePos_one, add_apply, smul_apply, add_smul] at heq
    exact add_left_cancel heq.symm
  · intro hE r hr
    ext φ
    let g : ℝ → F := fun s ↦ (s ^ (-(d + deg))) • dilatePos hΩ s T φ
    have hg_deriv : ∀ {s : ℝ}, 0 < s → HasDerivAt g 0 s := by
      intro s hs
      have h1 := Real.hasDerivAt_rpow_const (x := s) (p := -(d + deg)) (Or.inl hs.ne')
      have h2 := hasDerivAt_dilatePos_apply hΩ T φ hs
      have hE' : d • T + eulerOp T = (d + deg) • T := by rw [hE, ← add_smul]
      rw [hE'] at h2
      have h3 := h1.smul h2
      refine h3.congr_deriv ?_
      rw [dilatePos_of_pos hΩ hs, map_smul, smul_apply, smul_smul, smul_smul]
      have hsc : s ^ (-(d + deg)) * s⁻¹ * (d + deg) + -(d + deg) * s ^ (-(d + deg) - 1) = 0 := by
        have hpow : s ^ (-(d + deg) - 1) = s ^ (-(d + deg)) * s⁻¹ := by
          rw [Real.rpow_sub hs, Real.rpow_one, div_eq_mul_inv]
        rw [hpow]
        ring
      rw [← add_smul, hsc, zero_smul]
    have hconst : g r = g 1 := by
      refine Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (convex_Ioi 0)
        (fun s hs ↦ (HasDerivAt.differentiableAt (hg_deriv (mem_Ioi.1 hs))).differentiableWithinAt)
        (fun s hs ↦ ?_) hr one_pos
      have hgd : HasDerivAt g 0 s := hg_deriv (mem_Ioi.1 hs)
      rw [fderivWithin_eq_fderiv (isOpen_Ioi.uniqueDiffWithinAt hs) hgd.differentiableAt,
        hgd.hasFDerivAt.fderiv]
      ext
      simp
    have hg1 : g 1 = T φ := by simp [g]
    have hgr : (r ^ (d + deg)) • g r = dilateCLM hr.ne' (hΩ.mapsTo hr) T φ := by
      simp only [g, dilatePos_of_pos hΩ hr, smul_smul, ← Real.rpow_add hr, add_neg_cancel,
        Real.rpow_zero, one_smul]
    rw [← hgr, hconst, hg1, smul_apply]

/-- Basis-expanded form of Euler's homogeneous distribution theorem on a finite-dimensional real
normed space `E`: for any basis `b` of `E` and open cone `Ω`, `T ∈ 𝓓'(Ω, F)` is positively
homogeneous of degree `deg` if and only if `∑ i, b_i^* (∂_{b_i} T) = deg • T`. -/
theorem isPosHomogeneous_iff_sum_basis_eq_smul [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) (hΩ : IsOpenCone Ω) (deg : ℝ) (T : 𝓓'(Ω, F)) :
    IsPosHomogeneous hΩ deg T ↔
      ∑ i, smulLeftCLM Ω F ⊤ (LinearMap.toContinuousLinearMap (b.coord i)) (∂_{b i} T) =
        deg • T := by
  rw [← eulerOp_eq_sum_basis b T, isPosHomogeneous_iff_eulerOp_eq_smul]

end EulerTheorem

/-! ### Non-vacuity and degree-separation witnesses on the real line -/

section Witnesses

/-- Concrete open subset of `ℝ` that is not an open cone (`(1, 2)` is not dilation-invariant). -/
theorem exists_not_isOpenCone : ∃ Ω : Opens ℝ, ¬ IsOpenCone Ω := by
  refine ⟨⟨Ioo (1 : ℝ) 2, isOpen_Ioo⟩, fun hΩ ↦ ?_⟩
  have hmem : (2 : ℝ) • (3 / 2 : ℝ) ∈ Ioo (1 : ℝ) 2 :=
    hΩ.mapsTo two_pos (show (3 / 2 : ℝ) ∈ Ioo (1 : ℝ) 2 by constructor <;> norm_num)
  norm_num at hmem

private def bumpZeroTest : 𝓓((⊤ : Opens ℝ), ℝ) :=
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  ⟨b, b.contDiff, b.hasCompactSupport, subset_univ _⟩

private theorem bumpZeroTest_zero : bumpZeroTest (0 : ℝ) = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  change b 0 = 1
  exact b.one_of_mem_closedBall (mem_closedBall_self zero_le_one)

private def linearBumpZeroTest : 𝓓((⊤ : Opens ℝ), ℝ) :=
  TestFunction.smulLeftCLM (⊤ : Opens ℝ) ℝ ⊤ (id : ℝ → ℝ) bumpZeroTest

private theorem lineDerivOp_one_linearBumpZeroTest_zero :
    (∂_{(1 : ℝ)} linearBumpZeroTest) (0 : ℝ) = 1 := by
  rw [TestFunction.lineDerivOp_one_apply_eq_deriv]
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hev : (linearBumpZeroTest : ℝ → ℝ) =ᶠ[𝓝 (0 : ℝ)] id := by
    filter_upwards [closedBall_mem_nhds (0 : ℝ) zero_lt_one] with x hx
    have hbx : b x = 1 := b.one_of_mem_closedBall hx
    rw [linearBumpZeroTest, TestFunction.smulLeftCLM_apply contDiff_id]
    change x * b x = x
    rw [hbx, mul_one]
  exact ((hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq hev).deriv

/-- On `(⊤ : Opens ℝ)`, the Dirac distribution `delta 0` is nonzero. -/
theorem delta_zero_ne_zero : (delta (0 : ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ)) ≠ 0 := by
  intro h0
  have h := congr($h0 bumpZeroTest)
  simp [bumpZeroTest_zero] at h

/-- On `(⊤ : Opens ℝ)`, the derivative `∂_{1} (delta 0)` is nonzero. -/
theorem lineDerivOp_one_delta_zero_ne_zero :
    ∂_{(1 : ℝ)} (delta (0 : ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ)) ≠ 0 := by
  intro h0
  have h := congr($h0 linearBumpZeroTest)
  rw [lineDerivOp_apply_apply, map_neg, delta_apply, lineDerivOp_one_linearBumpZeroTest_zero,
    zero_apply] at h
  norm_num at h

/-- On `(⊤ : Opens ℝ)`, `delta 0` is even, not odd, and positively homogeneous of degree `-1`
(with `eulerOp (delta 0) = (-1 : ℝ) • delta 0`) and not of degree `-2`. -/
theorem delta_zero_real_witness :
    let hsym : Set.MapsTo Neg.neg ((⊤ : Opens ℝ) : Set ℝ) (⊤ : Opens ℝ) := fun _ _ ↦ trivial
    let T : 𝓓'((⊤ : Opens ℝ), ℝ) := delta (0 : ℝ)
    T ≠ 0 ∧ IsEven hsym T ∧ ¬ IsOdd hsym T ∧
      IsPosHomogeneous isOpenCone_top (-1) T ∧
      eulerOp T = (-1 : ℝ) • T ∧
      ¬ IsPosHomogeneous isOpenCone_top (-2) T := by
  intro hsym T
  have heven : IsEven hsym T := isEven_delta_zero hsym
  have hnot_odd : ¬ IsOdd hsym T := fun hodd ↦
    delta_zero_ne_zero (eq_zero_of_isEven_of_isOdd heven hodd)
  have hhom : IsPosHomogeneous isOpenCone_top (-1) T := by
    simpa using isPosHomogeneous_delta_zero (Ω := (⊤ : Opens ℝ)) isOpenCone_top
  have heuler : eulerOp T = (-1 : ℝ) • T :=
    (isPosHomogeneous_iff_eulerOp_eq_smul isOpenCone_top (-1) T).1 hhom
  have hnot_hom2 : ¬ IsPosHomogeneous isOpenCone_top (-2) T := by
    intro h2
    have he2 := (isPosHomogeneous_iff_eulerOp_eq_smul isOpenCone_top (-2) T).1 h2
    have hdiff : ((-1 : ℝ) - (-2 : ℝ)) • T = 0 := by rw [sub_smul, ← heuler, ← he2, sub_self]
    norm_num at hdiff
    exact delta_zero_ne_zero hdiff
  exact ⟨delta_zero_ne_zero, heven, hnot_odd, hhom, heuler, hnot_hom2⟩

/-- On `(⊤ : Opens ℝ)`, `∂_{1} (delta 0)` is odd, not even, and positively homogeneous of degree
`-2` (with `eulerOp (∂_{1} (delta 0)) = (-2 : ℝ) • ∂_{1} (delta 0)`) and not of degree `-1`. -/
theorem lineDerivOp_one_delta_zero_real_witness :
    let hsym : Set.MapsTo Neg.neg ((⊤ : Opens ℝ) : Set ℝ) (⊤ : Opens ℝ) := fun _ _ ↦ trivial
    let T : 𝓓'((⊤ : Opens ℝ), ℝ) := ∂_{(1 : ℝ)} (delta (0 : ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ))
    T ≠ 0 ∧ IsOdd hsym T ∧ ¬ IsEven hsym T ∧
      IsPosHomogeneous isOpenCone_top (-2) T ∧
      eulerOp T = (-2 : ℝ) • T ∧
      ¬ IsPosHomogeneous isOpenCone_top (-1) T := by
  intro hsym T
  dsimp only [T]
  have hodd : IsOdd hsym (∂_{(1 : ℝ)} (delta (0 : ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ))) :=
    (isEven_delta_zero hsym).isOdd_lineDerivOp 1
  have hnot_even : ¬ IsEven hsym (∂_{(1 : ℝ)} (delta (0 : ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ))) :=
    fun heven ↦
    lineDerivOp_one_delta_zero_ne_zero (eq_zero_of_isEven_of_isOdd heven hodd)
  have hhom : IsPosHomogeneous isOpenCone_top (-2)
      (∂_{(1 : ℝ)} (delta (0 : ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ))) := by
    have h0 : IsPosHomogeneous isOpenCone_top (-1) (delta (0 : ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ)) := by
      simpa using isPosHomogeneous_delta_zero (Ω := (⊤ : Opens ℝ)) isOpenCone_top
    exact (by norm_num : (-1 : ℝ) - 1 = -2) ▸ h0.lineDerivOp (1 : ℝ)
  have heuler : eulerOp (∂_{(1 : ℝ)} (delta (0 : ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ))) =
      (-2 : ℝ) • ∂_{(1 : ℝ)} (delta (0 : ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ)) :=
    (isPosHomogeneous_iff_eulerOp_eq_smul isOpenCone_top (-2) _).1 hhom
  have hnot_hom1 : ¬ IsPosHomogeneous isOpenCone_top (-1)
      (∂_{(1 : ℝ)} (delta (0 : ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ))) := by
    intro h1
    have he1 := (isPosHomogeneous_iff_eulerOp_eq_smul isOpenCone_top (-1) _).1 h1
    have hdiff : ((-1 : ℝ) - (-2 : ℝ)) •
        (∂_{(1 : ℝ)} (delta (0 : ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ))) = 0 := by
      rw [sub_smul, ← he1, ← heuler, sub_self]
    norm_num at hdiff
    exact lineDerivOp_one_delta_zero_ne_zero hdiff
  exact ⟨lineDerivOp_one_delta_zero_ne_zero, hodd, hnot_even, hhom, heuler, hnot_hom1⟩

end Witnesses

end Distribution

end
