module

public import TauCeti.Analysis.Distribution.LinearEquiv
public import TauCeti.Analysis.Distribution.TestFunction.Dilation
public import TauCeti.Analysis.Distribution.TestFunction.SmulLeft

import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Dilations, Reflection, Parity, and Open Cones on Test Functions and Distributions

This module develops continuous linear dilation, reflection, and radial Euler operators on test
functions together with distributional dilations, geometric homothety pullbacks, reflections, open
cones, and even/odd parity decomposition on distributions.

## Main declarations

* `TestFunction.dilateCLM`, `TestFunction.reflectCLM`, `TestFunction.eulerCLM`: continuous linear
  dilation `S_r φ (x) = φ (r⁻¹ • x)`, reflection `φ ↦ (x ↦ φ (-x))`, and coordinate-free radial
  Euler operator `φ ↦ (x ↦ Dφ(x)(x))` on `𝓓^{n}(V, F)` / `𝓓(Ω, F)`, with functoriality,
  directional-derivative scaling, homogeneous multiplier commutation, and finite-basis divergence
  expansion (`TestFunction.eulerCLM_eq_sum_basis`,
  `TestFunction.sum_lineDerivOp_smulLeftCLM_coord`).
* `Distribution.IsOpenCone`, `Distribution.isOpenCone_top`, `Distribution.isOpenCone_compl_zero`:
  positive-dilation-invariant open cones in a real normed vector space.
* `Distribution.dilateCLM`, `Distribution.homothetyPullbackCLM`: continuous linear distributional
  dilation `(D_r^* T) φ = T (S_r φ)` and geometric homothety pullback `σ_r^* T = r^{-d} D_r^* T`,
  with functoriality (`dilateCLM_one`, `dilateCLM_mul`), directional-derivative scaling
  (`lineDerivOp_dilateCLM`, `dilateCLM_lineDerivOp`, `iteratedLineDerivOp_dilateCLM`,
  `dilateCLM_iteratedLineDerivOp`), and the bridge
  `homothetyPullbackCLM_eq_compCLMOfContinuousLinearEquiv`.
* `Distribution.reflectCLM`, `Distribution.IsEven`, `Distribution.IsOdd`, `Distribution.evenPart`,
  `Distribution.oddPart`: reflection on symmetric open sets, even and odd distributions, unique
  parity decomposition (`evenPart_add_oddPart`, `isEven_evenPart`, `isOdd_oddPart`,
  `eq_evenPart_and_eq_oddPart_of_add_eq`), and parity swap under `∂_{v}`
  (`lineDerivOp_reflectCLM`, `IsEven.isOdd_lineDerivOp`, `IsOdd.isEven_lineDerivOp`).

## References

* Ricardo Estrada, Kevin Kellinsky-Gonzalez, *Distributional point values and delta sequences*,
  arXiv:2102.13641 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Set TopologicalSpace
open scoped ContDiff Distributions LineDeriv

/-! ### Dilation, reflection, and radial Euler operator on test functions -/

namespace TestFunction

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {W V Ω : Opens E} {n : ℕ∞} {r s : ℝ}

/-- Continuous linear dilation of test functions by a nonzero real scalar `r`: when `r • V ⊆ Ω`,
`dilateCLM hr hVO` sends `φ ∈ 𝓓^{n}(V, F)` to `x ↦ φ (r⁻¹ • x)` in `𝓓^{n}(Ω, F)`. -/
def dilateCLM (hr : r ≠ 0) (hVO : Set.MapsTo (fun x : E ↦ r • x) V Ω) :
    𝓓^{n}(V, F) →L[ℝ] 𝓓^{n}(Ω, F) :=
  ((Units.mk0 r hr) • ContinuousLinearEquiv.refl ℝ E).transportTestFunction ℝ
    (hVO.congr fun _ _ ↦ by simp)

/-- Definitional unfolding of `TestFunction.dilateCLM` via transport along scalar multiplication
by `r`. -/
theorem dilateCLM_def (hr : r ≠ 0) (hVO : Set.MapsTo (fun x : E ↦ r • x) V Ω) :
    (dilateCLM hr hVO : 𝓓^{n}(V, F) →L[ℝ] 𝓓^{n}(Ω, F)) =
      ((Units.mk0 r hr) • ContinuousLinearEquiv.refl ℝ E).transportTestFunction ℝ
        (hVO.congr fun _ _ ↦ by simp) := rfl

/-- Pointwise evaluation of a dilated test function: `dilateCLM hr hVO φ x = φ (r⁻¹ • x)`. -/
@[simp, grind =]
theorem dilateCLM_apply (hr : r ≠ 0) (hVO : Set.MapsTo (fun x : E ↦ r • x) V Ω)
    (φ : 𝓓^{n}(V, F)) (x : E) :
    dilateCLM hr hVO φ x = φ (r⁻¹ • x) := by
  rw [dilateCLM_def, ContinuousLinearEquiv.transportTestFunction_apply]
  rfl

/-- At smoothness order `⊤`, `TestFunction.dilateCLM` has underlying map
`TauCeti.dilateTestFunction`. -/
theorem coe_dilateCLM_eq_dilateTestFunction (hr : r ≠ 0)
    (hVO : Set.MapsTo (fun x : E ↦ r • x) V Ω) :
    ⇑(dilateCLM hr hVO : 𝓓(V, F) →L[ℝ] 𝓓(Ω, F)) = TauCeti.dilateTestFunction hr hVO := by
  ext φ x
  simp

/-- At smoothness order `⊤`, `TestFunction.dilateCLM` agrees on every test function with
`TauCeti.dilateTestFunction`. -/
theorem dilateCLM_eq_dilateTestFunction (hr : r ≠ 0)
    (hVO : Set.MapsTo (fun x : E ↦ r • x) V Ω) (φ : 𝓓(V, F)) :
    dilateCLM hr hVO φ = TauCeti.dilateTestFunction hr hVO φ := by ext x; simp

/-- Dilating a test function by `1` acts as the identity. -/
@[simp]
theorem dilateCLM_one (hΩ : Set.MapsTo (fun x : E ↦ (1 : ℝ) • x) Ω Ω) (φ : 𝓓^{n}(Ω, F)) :
    dilateCLM one_ne_zero hΩ φ = φ := by ext x; simp

/-- Functoriality of test-function dilation: `S_{r * s} φ = S_r (S_s φ)`. -/
theorem dilateCLM_mul (hr : r ≠ 0) (hs : s ≠ 0)
    (hWV : Set.MapsTo (fun x : E ↦ s • x) W V) (hVO : Set.MapsTo (fun x : E ↦ r • x) V Ω)
    (hWO : Set.MapsTo (fun x : E ↦ (r * s) • x) W Ω) (φ : 𝓓^{n}(W, F)) :
    dilateCLM (mul_ne_zero hr hs) hWO φ = dilateCLM hr hVO (dilateCLM hs hWV φ) := by
  ext x
  simp [mul_comm, smul_smul]

/-- Chain rule for directional derivatives of dilated test functions:
`∂_{v} (S_r φ) = r⁻¹ • S_r (∂_{v} φ)`. -/
theorem lineDerivOp_dilateCLM (hr : r ≠ 0) (hVO : Set.MapsTo (fun x : E ↦ r • x) V Ω)
    (φ : 𝓓(V, F)) (v : E) :
    ∂_{v} (dilateCLM hr hVO φ) = r⁻¹ • dilateCLM hr hVO (∂_{v} φ) := by
  ext x
  rw [dilateCLM_eq_dilateTestFunction, lineDerivOp_apply, TauCeti.lineDeriv_dilateTestFunction]
  simp

/-- Commutation of test-function dilation with a positively homogeneous `C^n` multiplier:
if `g (r • x) = r ^ μ * g x` for `0 < r`, then `M_g (S_r φ) = r ^ μ • S_r (M_g φ)`. -/
theorem smulLeftCLM_dilateCLM {g : E → ℝ} {μ : ℝ} (hg : ContDiff ℝ n g)
    (hhom : ∀ ⦃t : ℝ⦄, 0 < t → ∀ x, g (t • x) = t ^ μ * g x) (hr : 0 < r)
    (hVO : Set.MapsTo (fun x : E ↦ r • x) V Ω) (φ : 𝓓^{n}(V, F)) :
    smulLeftCLM Ω F n g (dilateCLM hr.ne' hVO φ) =
      (r ^ μ) • dilateCLM hr.ne' hVO (smulLeftCLM V F n g φ) := by
  ext x
  have hgx : g x = r ^ μ * g (r⁻¹ • x) := by
    conv_lhs => rw [← smul_inv_smul₀ hr.ne' x]
    exact hhom hr (r⁻¹ • x)
  simp only [smulLeftCLM_apply hg, dilateCLM_apply, FunLike.coe_smul, Pi.smul_apply, hgx, mul_smul]

/-- Continuous linear reflection `φ ↦ (x ↦ φ (-x))` of test functions on a symmetric open set
`Ω` (`-Ω ⊆ Ω`). -/
def reflectCLM (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) :
    𝓓^{n}(Ω, F) →L[ℝ] 𝓓^{n}(Ω, F) :=
  (ContinuousLinearEquiv.neg ℝ : E ≃L[ℝ] E).transportTestFunction ℝ
    (hΩ.congr fun _ _ ↦ rfl)

/-- Definitional unfolding of `TestFunction.reflectCLM` via transport along negation. -/
theorem reflectCLM_def (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) :
    (reflectCLM hΩ : 𝓓^{n}(Ω, F) →L[ℝ] 𝓓^{n}(Ω, F)) =
      (ContinuousLinearEquiv.neg ℝ : E ≃L[ℝ] E).transportTestFunction ℝ
        (hΩ.congr fun _ _ ↦ rfl) := rfl

/-- Pointwise evaluation of a reflected test function: `reflectCLM hΩ φ x = φ (-x)`. -/
@[simp, grind =]
theorem reflectCLM_apply (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) (φ : 𝓓^{n}(Ω, F)) (x : E) :
    reflectCLM hΩ φ x = φ (-x) := by
  rw [reflectCLM_def, ContinuousLinearEquiv.transportTestFunction_apply]
  rfl

/-- Reflection of test functions coincides with dilation by `-1`. -/
theorem reflectCLM_eq_dilateCLM (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) :
    (reflectCLM hΩ : 𝓓^{n}(Ω, F) →L[ℝ] 𝓓^{n}(Ω, F)) =
      dilateCLM (r := -1) (by norm_num) (by simpa using hΩ) := by ext φ x; simp

/-- Reflection of test functions is an involution. -/
@[simp]
theorem reflectCLM_reflectCLM (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) (φ : 𝓓^{n}(Ω, F)) :
    reflectCLM hΩ (reflectCLM hΩ φ) = φ := by ext x; simp

/-- Directional differentiation anticommutes with reflection on test functions:
`∂_{v} (reflectCLM hΩ φ) = -reflectCLM hΩ (∂_{v} φ)`. -/
theorem lineDerivOp_reflectCLM (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) (φ : 𝓓(Ω, F)) (v : E) :
    ∂_{v} (reflectCLM hΩ φ) = -reflectCLM hΩ (∂_{v} φ) := by
  rw [reflectCLM_eq_dilateCLM hΩ, lineDerivOp_dilateCLM]
  ext x
  simp

/-- Coordinate-free radial Euler operator `φ ↦ (x ↦ Dφ(x)(x))` as a continuous linear map on
`𝓓(Ω, F)`. -/
def eulerCLM : 𝓓(Ω, F) →L[ℝ] 𝓓(Ω, F) :=
  bilinLeftCLM (ContinuousLinearMap.id ℝ (E →L[ℝ] F)) contDiff_id ∘L fderivCLM ℝ ⊤ ⊤

/-- Definitional unfolding of `TestFunction.eulerCLM`. -/
theorem eulerCLM_def :
    (eulerCLM : 𝓓(Ω, F) →L[ℝ] 𝓓(Ω, F)) =
      bilinLeftCLM (ContinuousLinearMap.id ℝ (E →L[ℝ] F)) contDiff_id ∘L fderivCLM ℝ ⊤ ⊤ := rfl

/-- Pointwise evaluation of the radial Euler operator on test functions:
`eulerCLM φ x = fderiv ℝ φ x x`. -/
@[simp, grind =]
theorem eulerCLM_apply (φ : 𝓓(Ω, F)) (x : E) :
    eulerCLM φ x = fderiv ℝ (φ : E → F) x x := by simp [eulerCLM_def]

/-- The radial Euler operator does not enlarge the topological support of a test function. -/
theorem tsupport_eulerCLM_subset (φ : 𝓓(Ω, F)) :
    tsupport (eulerCLM φ : E → F) ⊆ tsupport (φ : E → F) := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)
  rw [Function.mem_support, eulerCLM_apply] at hx
  exact support_fderiv_subset ℝ fun h0 ↦ hx (by simp [h0])

/-- The radial Euler operator commutes with test-function dilation for every nonzero scalar `r`. -/
theorem dilateCLM_eulerCLM (hr : r ≠ 0) (hVO : Set.MapsTo (fun x : E ↦ r • x) V Ω)
    (φ : 𝓓(V, F)) :
    dilateCLM hr hVO (eulerCLM φ) = eulerCLM (dilateCLM hr hVO φ) := by
  ext x
  rw [dilateCLM_apply, eulerCLM_apply, eulerCLM_apply,
    coe_dilateCLM_eq_dilateTestFunction, TauCeti.fderiv_dilateTestFunction]
  simp

/-- Expansion of `TestFunction.eulerCLM` in any finite basis `b` of `E`:
`eulerCLM φ = ∑ i, b_i^* • ∂_{b_i} φ`. -/
theorem eulerCLM_eq_sum_basis [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) (φ : 𝓓(Ω, F)) :
    eulerCLM φ =
      ∑ i, smulLeftCLM Ω F ⊤ (LinearMap.toContinuousLinearMap (b.coord i)) (∂_{b i} φ) := by
  ext x
  have hsum : ((∑ i, smulLeftCLM Ω F ⊤ (LinearMap.toContinuousLinearMap (b.coord i))
      (∂_{b i} φ) : 𝓓(Ω, F))) x = ∑ i, b.repr x i • fderiv ℝ (φ : E → F) x (b i) := by
    rw [show ((∑ i, smulLeftCLM Ω F ⊤ (LinearMap.toContinuousLinearMap (b.coord i))
        (∂_{b i} φ) : 𝓓(Ω, F))) x =
        ∑ i, (smulLeftCLM Ω F ⊤ (LinearMap.toContinuousLinearMap (b.coord i))
          (∂_{b i} φ)) x by simp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [smulLeftCLM_apply (LinearMap.toContinuousLinearMap (b.coord i)).contDiff,
      lineDerivOp_apply_eq_fderiv]
    rfl
  rw [eulerCLM_apply, hsum]
  have hlin : ∑ i, b.repr x i • fderiv ℝ (φ : E → F) x (b i) =
      fderiv ℝ (φ : E → F) x (∑ i, b.repr x i • b i) := by simp_rw [← map_smul, ← map_sum]
  rw [hlin, b.sum_repr]

/-- Divergence-form Leibniz identity on test functions in any finite basis `b` of `E`:
`∑ i, ∂_{b_i} (b_i^* • φ) = eulerCLM φ + (finrank ℝ E) • φ`. -/
theorem sum_lineDerivOp_smulLeftCLM_coord [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) (φ : 𝓓(Ω, F)) :
    ∑ i, ∂_{b i} (smulLeftCLM Ω F ⊤ (LinearMap.toContinuousLinearMap (b.coord i)) φ) =
      eulerCLM φ + (Module.finrank ℝ E : ℝ) • φ := by
  ext x
  have hlhs : ((∑ i, ∂_{b i} (smulLeftCLM Ω F ⊤ (LinearMap.toContinuousLinearMap (b.coord i))
      φ) : 𝓓(Ω, F))) x = ∑ i, (b.repr x i • fderiv ℝ (φ : E → F) x (b i) + φ x) := by
    rw [show ((∑ i, ∂_{b i} (smulLeftCLM Ω F ⊤ (LinearMap.toContinuousLinearMap (b.coord i))
        φ) : 𝓓(Ω, F))) x =
        ∑ i, ∂_{b i} (smulLeftCLM Ω F ⊤ (LinearMap.toContinuousLinearMap (b.coord i))
          φ) x by simp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let L : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (b.coord i)
    have hcoe : (smulLeftCLM Ω F ⊤ L φ : E → F) = fun y ↦ L y • φ y :=
      smulLeftCLM_apply L.contDiff φ
    rw [lineDerivOp_apply, hcoe,
      lineDeriv_fun_smul_of_differentiableOn L.differentiable.differentiableOn φ le_top x (b i),
      (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, L.fderiv]
    have hbi : L (b i) = 1 := by simp [L]
    have hLx : L x = b.repr x i := rfl
    rw [hLx, hbi, one_smul]
  rw [hlhs, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ← Module.finrank_eq_card_basis b, ← Nat.cast_smul_eq_nsmul ℝ, FunLike.coe_add, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, eulerCLM_apply]
  congr 1
  have hlin : ∑ i, b.repr x i • fderiv ℝ (φ : E → F) x (b i) =
      fderiv ℝ (φ : E → F) x (∑ i, b.repr x i • b i) := by simp_rw [← map_smul, ← map_sum]
  rw [hlin, b.sum_repr]

end TestFunction

/-! ### Open cones, distributional dilations, reflection, and parity decomposition -/

namespace Distribution

section Cone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}

/-- An open subset `Ω ⊆ E` is an open cone if it is invariant under positive real scalar
multiplication (`r • x ∈ Ω` for all `x ∈ Ω` and `0 < r`). -/
def IsOpenCone (Ω : Opens E) : Prop :=
  ∀ ⦃r : ℝ⦄, 0 < r → Set.MapsTo (fun x : E ↦ r • x) Ω Ω

/-- Definitional characterization of `Distribution.IsOpenCone`. -/
@[simp, grind =]
theorem isOpenCone_iff :
    IsOpenCone Ω ↔ ∀ ⦃r : ℝ⦄, 0 < r → Set.MapsTo (fun x : E ↦ r • x) Ω Ω := Iff.rfl

/-- The whole space `(⊤ : Opens E)` is an open cone. -/
theorem isOpenCone_top : IsOpenCone (⊤ : Opens E) :=
  fun _ _ _ _ ↦ trivial

/-- Projection from `IsOpenCone Ω` to `Set.MapsTo` for a positive scalar `r > 0`. -/
theorem IsOpenCone.mapsTo {r : ℝ} (hΩ : IsOpenCone Ω) (hr : 0 < r) :
    Set.MapsTo (fun x : E ↦ r • x) Ω Ω :=
  hΩ hr

/-- The punctured space `E \ {0}` is an open cone. -/
theorem isOpenCone_compl_zero :
    IsOpenCone (⟨({0} : Set E)ᶜ, isOpen_compl_singleton⟩ : Opens E) :=
  fun _ hr _ hx ↦ smul_ne_zero hr.ne' hx

end Cone

section TopologicalVectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W V Ω : Opens E} {n : ℕ∞}
  {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F] {r s : ℝ}

/-- Distributional dilation operator (without Jacobian factor) for a nonzero scalar `r` with
`r • V ⊆ Ω`: `(D_r^* T) φ = T (x ↦ φ (r⁻¹ • x))`. -/
def dilateCLM (hr : r ≠ 0) (hVO : Set.MapsTo (fun x : E ↦ r • x) V Ω) :
    𝓓'^{n}(Ω, F) →L[ℝ] 𝓓'^{n}(V, F) :=
  transportCLM ((Units.mk0 r hr) • ContinuousLinearEquiv.refl ℝ E)
    (hVO.congr fun _ _ ↦ by simp)

/-- Definitional unfolding of `Distribution.dilateCLM` via transport along scalar multiplication
by `r`. -/
theorem dilateCLM_def (hr : r ≠ 0) (hVO : Set.MapsTo (fun x : E ↦ r • x) V Ω) :
    (dilateCLM hr hVO : 𝓓'^{n}(Ω, F) →L[ℝ] 𝓓'^{n}(V, F)) =
      transportCLM ((Units.mk0 r hr) • ContinuousLinearEquiv.refl ℝ E)
        (hVO.congr fun _ _ ↦ by simp) := rfl

/-- Evaluation of a dilated distribution on a test function:
`dilateCLM hr hVO T φ = T (TestFunction.dilateCLM hr hVO φ)`. -/
@[simp, grind =]
theorem dilateCLM_apply (hr : r ≠ 0) (hVO : Set.MapsTo (fun x : E ↦ r • x) V Ω)
    (T : 𝓓'^{n}(Ω, F)) (φ : 𝓓^{n}(V, ℝ)) :
    dilateCLM hr hVO T φ = T (TestFunction.dilateCLM hr hVO φ) := by
  rw [dilateCLM_def, transportCLM_apply, TestFunction.dilateCLM_def]

/-- Dilating a distribution by `1` acts as the identity. -/
@[simp]
theorem dilateCLM_one (hΩ : Set.MapsTo (fun x : E ↦ (1 : ℝ) • x) Ω Ω) (T : 𝓓'^{n}(Ω, F)) :
    dilateCLM one_ne_zero hΩ T = T := by ext φ; simp

/-- Functoriality of distributional dilation: `D_{r * s}^* T = D_r^* (D_s^* T)`. -/
theorem dilateCLM_mul (hr : r ≠ 0) (hs : s ≠ 0)
    (hWV : Set.MapsTo (fun x : E ↦ r • x) W V) (hVO : Set.MapsTo (fun x : E ↦ s • x) V Ω)
    (hWO : Set.MapsTo (fun x : E ↦ (r * s) • x) W Ω) (T : 𝓓'^{n}(Ω, F)) :
    dilateCLM (mul_ne_zero hr hs) hWO T = dilateCLM hr hWV (dilateCLM hs hVO T) := by
  ext φ
  rw [dilateCLM_apply, dilateCLM_apply, dilateCLM_apply]
  congr 1
  have hWO' : Set.MapsTo (fun x : E ↦ (s * r) • x) W Ω := by simpa [mul_comm] using hWO
  simpa [mul_comm] using TestFunction.dilateCLM_mul hs hr hWV hVO hWO' φ

/-- Directional derivative of a dilated distribution:
`∂_{v} (D_r^* T) = r • D_r^* (∂_{v} T)`. -/
theorem lineDerivOp_dilateCLM (hr : r ≠ 0) (hVO : Set.MapsTo (fun x : E ↦ r • x) V Ω)
    (T : 𝓓'(Ω, F)) (v : E) :
    ∂_{v} (dilateCLM hr hVO T) = r • dilateCLM hr hVO (∂_{v} T) := by
  ext φ
  have hφ : TestFunction.dilateCLM hr hVO (∂_{v} φ) =
      r • ∂_{v} (TestFunction.dilateCLM hr hVO φ) := by
    rw [TestFunction.lineDerivOp_dilateCLM, smul_inv_smul₀ hr]
  rw [lineDerivOp_apply_apply, dilateCLM_apply, map_neg, map_neg, hφ, map_smul, smul_apply,
    dilateCLM_apply, lineDerivOp_apply_apply, map_neg, smul_neg]

/-- Dilation of a directional derivative of a distribution:
`D_r^* (∂_{v} T) = r⁻¹ • ∂_{v} (D_r^* T)`. -/
theorem dilateCLM_lineDerivOp (hr : r ≠ 0) (hVO : Set.MapsTo (fun x : E ↦ r • x) V Ω)
    (T : 𝓓'(Ω, F)) (v : E) :
    dilateCLM hr hVO (∂_{v} T) = r⁻¹ • ∂_{v} (dilateCLM hr hVO T) := by
  rw [lineDerivOp_dilateCLM, inv_smul_smul₀ hr]

/-- Iterated directional derivative of a dilated distribution:
`∂^{m} (D_r^* T) = (r ^ k) • D_r^* (∂^{m} T)`. -/
theorem iteratedLineDerivOp_dilateCLM (hr : r ≠ 0) (hVO : Set.MapsTo (fun x : E ↦ r • x) V Ω)
    (T : 𝓓'(Ω, F)) {k : ℕ} (m : Fin k → E) :
    ∂^{m} (dilateCLM hr hVO T) = (r ^ k) • dilateCLM hr hVO (∂^{m} T) := by
  induction k generalizing T with
  | zero => simp
  | succ k ih =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left, LineDeriv.iteratedLineDerivOp_succ_left, ih,
      LineDeriv.lineDerivOp_smul, lineDerivOp_dilateCLM, smul_smul, pow_succ, mul_comm]

/-- Dilation of an iterated directional derivative of a distribution:
`D_r^* (∂^{m} T) = (r⁻¹ ^ k) • ∂^{m} (D_r^* T)`. -/
theorem dilateCLM_iteratedLineDerivOp (hr : r ≠ 0) (hVO : Set.MapsTo (fun x : E ↦ r • x) V Ω)
    (T : 𝓓'(Ω, F)) {k : ℕ} (m : Fin k → E) :
    dilateCLM hr hVO (∂^{m} T) = (r⁻¹ ^ k) • ∂^{m} (dilateCLM hr hVO T) := by
  rw [iteratedLineDerivOp_dilateCLM, inv_pow, inv_smul_smul₀ (pow_ne_zero k hr)]

/-- Geometric pullback `σ_r^* T = r^{-(finrank ℝ E)} D_r^* T` of a distribution along a
positive homothety `x ↦ r • x` (matching the Jacobian factor `r^{-d}` when `dim_ℝ E = d < ∞`). -/
def homothetyPullbackCLM (hr : 0 < r)
    (hVO : Set.MapsTo (fun x : E ↦ r • x) V Ω) :
    𝓓'^{n}(Ω, F) →L[ℝ] 𝓓'^{n}(V, F) :=
  (r ^ (-(Module.finrank ℝ E : ℝ))) • dilateCLM hr.ne' hVO

/-- Definitional unfolding of `Distribution.homothetyPullbackCLM`. -/
theorem homothetyPullbackCLM_def (hr : 0 < r)
    (hVO : Set.MapsTo (fun x : E ↦ r • x) V Ω) :
    (homothetyPullbackCLM hr hVO : 𝓓'^{n}(Ω, F) →L[ℝ] 𝓓'^{n}(V, F)) =
      (r ^ (-(Module.finrank ℝ E : ℝ))) • dilateCLM hr.ne' hVO := rfl

/-- Pointwise pairing of the geometric homothety pullback `σ_r^* T` with a test function `φ`. -/
@[simp, grind =]
theorem homothetyPullbackCLM_apply (hr : 0 < r)
    (hVO : Set.MapsTo (fun x : E ↦ r • x) V Ω) (T : 𝓓'^{n}(Ω, F)) (φ : 𝓓^{n}(V, ℝ)) :
    homothetyPullbackCLM hr hVO T φ =
      (r ^ (-(Module.finrank ℝ E : ℝ))) • T (TestFunction.dilateCLM hr.ne' hVO φ) := by
  rw [homothetyPullbackCLM_def, smul_apply, smul_apply, dilateCLM_apply]

/-- Bridge identifying `Distribution.homothetyPullbackCLM` with the Jacobian pullback
`Distribution.compCLMOfContinuousLinearEquiv` along `x ↦ r • x`. -/
theorem homothetyPullbackCLM_eq_compCLMOfContinuousLinearEquiv
    (hr : 0 < r) (hVO : Set.MapsTo (fun x : E ↦ r • x) V Ω) :
    (homothetyPullbackCLM hr hVO : 𝓓'^{n}(Ω, F) →L[ℝ] 𝓓'^{n}(V, F)) =
      compCLMOfContinuousLinearEquiv ((Units.mk0 r hr.ne') • ContinuousLinearEquiv.refl ℝ E)
        (hVO.congr fun _ _ ↦ by simp) := by
  rw [homothetyPullbackCLM_def, compCLMOfContinuousLinearEquiv_eq_smul_transportCLM, dilateCLM_def]
  congr 1
  have hdet : LinearMap.det
      ((((Units.mk0 r hr.ne') • ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →ₗ[ℝ] E)) =
      r ^ Module.finrank ℝ E := by
    change LinearMap.det (r • (LinearMap.id : E →ₗ[ℝ] E)) = r ^ Module.finrank ℝ E
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
  rw [hdet, abs_of_pos (pow_pos hr _), Real.rpow_neg hr.le, Real.rpow_natCast]

/-- Distributional reflection `R^* T` on a symmetric open set `Ω` (`-Ω ⊆ Ω`), pairing `φ` with
`T (x ↦ φ (-x))`. -/
def reflectCLM (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) :
    𝓓'^{n}(Ω, F) →L[ℝ] 𝓓'^{n}(Ω, F) :=
  transportCLM (ContinuousLinearEquiv.neg ℝ : E ≃L[ℝ] E)
    (hΩ.congr fun _ _ ↦ rfl)

/-- Definitional unfolding of `Distribution.reflectCLM` via transport along negation. -/
theorem reflectCLM_def (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) :
    (reflectCLM hΩ : 𝓓'^{n}(Ω, F) →L[ℝ] 𝓓'^{n}(Ω, F)) =
      transportCLM (ContinuousLinearEquiv.neg ℝ : E ≃L[ℝ] E)
        (hΩ.congr fun _ _ ↦ rfl) := rfl

/-- Evaluation of a reflected distribution on a test function. -/
@[simp, grind =]
theorem reflectCLM_apply (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) (T : 𝓓'^{n}(Ω, F))
    (φ : 𝓓^{n}(Ω, ℝ)) :
    reflectCLM hΩ T φ = T (TestFunction.reflectCLM hΩ φ) := by
  rw [reflectCLM_def, transportCLM_apply, TestFunction.reflectCLM_def]

/-- Distributional reflection coincides with distributional dilation by `-1`. -/
theorem reflectCLM_eq_dilateCLM (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) :
    (reflectCLM hΩ : 𝓓'^{n}(Ω, F) →L[ℝ] 𝓓'^{n}(Ω, F)) =
      dilateCLM (r := -1) (by norm_num) (by simpa using hΩ) := by
  ext T φ
  rw [reflectCLM_apply, dilateCLM_apply, TestFunction.reflectCLM_eq_dilateCLM]

/-- Distributional reflection is an involution: `R^* (R^* T) = T`. -/
@[simp]
theorem reflectCLM_reflectCLM (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) (T : 𝓓'^{n}(Ω, F)) :
    reflectCLM hΩ (reflectCLM hΩ T) = T := by ext φ; simp

/-- Directional differentiation anticommutes with distributional reflection:
`∂_{v} (R^* T) = -R^* (∂_{v} T)`. -/
theorem lineDerivOp_reflectCLM (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) (T : 𝓓'(Ω, F)) (v : E) :
    ∂_{v} (reflectCLM hΩ T) = -reflectCLM hΩ (∂_{v} T) := by
  rw [reflectCLM_eq_dilateCLM hΩ, lineDerivOp_dilateCLM, neg_one_smul]

/-- Reflection of a directional derivative of a distribution:
`R^* (∂_{v} T) = -∂_{v} (R^* T)`. -/
theorem reflectCLM_lineDerivOp (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) (T : 𝓓'(Ω, F)) (v : E) :
    reflectCLM hΩ (∂_{v} T) = -∂_{v} (reflectCLM hΩ T) := by rw [lineDerivOp_reflectCLM, neg_neg]

/-- Reflection of an iterated directional derivative of a distribution acquires the sign
`(-1) ^ k`. -/
theorem reflectCLM_iteratedLineDerivOp (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) (T : 𝓓'(Ω, F))
    {k : ℕ} (m : Fin k → E) :
    reflectCLM hΩ (∂^{m} T) = (-1 : ℝ) ^ k • ∂^{m} (reflectCLM hΩ T) := by
  rw [reflectCLM_eq_dilateCLM hΩ, dilateCLM_iteratedLineDerivOp]
  simp

/-- A distribution `T` on a symmetric open set `Ω` is even if `reflectCLM hΩ T = T`. -/
def IsEven (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) (T : 𝓓'^{n}(Ω, F)) : Prop :=
  reflectCLM hΩ T = T

/-- Definitional characterization of `Distribution.IsEven`. -/
@[simp, grind =]
theorem isEven_iff (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) (T : 𝓓'^{n}(Ω, F)) :
    IsEven hΩ T ↔ reflectCLM hΩ T = T := Iff.rfl

/-- A distribution `T` on a symmetric open set `Ω` is odd if `reflectCLM hΩ T = -T`. -/
def IsOdd (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) (T : 𝓓'^{n}(Ω, F)) : Prop :=
  reflectCLM hΩ T = -T

/-- Definitional characterization of `Distribution.IsOdd`. -/
@[simp, grind =]
theorem isOdd_iff (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) (T : 𝓓'^{n}(Ω, F)) :
    IsOdd hΩ T ↔ reflectCLM hΩ T = -T := Iff.rfl

/-- The zero distribution is even. -/
theorem isEven_zero (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) :
    IsEven hΩ (0 : 𝓓'^{n}(Ω, F)) := by simp

/-- The zero distribution is odd. -/
theorem isOdd_zero (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) :
    IsOdd hΩ (0 : 𝓓'^{n}(Ω, F)) := by simp

/-- Even distributions are closed under addition. -/
theorem IsEven.add {hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω} {T₁ T₂ : 𝓓'^{n}(Ω, F)}
    (h₁ : IsEven hΩ T₁) (h₂ : IsEven hΩ T₂) : IsEven hΩ (T₁ + T₂) := by
  rw [isEven_iff, map_add, h₁, h₂]

/-- Odd distributions are closed under addition. -/
theorem IsOdd.add {hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω} {T₁ T₂ : 𝓓'^{n}(Ω, F)}
    (h₁ : IsOdd hΩ T₁) (h₂ : IsOdd hΩ T₂) : IsOdd hΩ (T₁ + T₂) := by
  rw [isOdd_iff, map_add, h₁, h₂, neg_add]

/-- Even distributions are closed under negation. -/
theorem IsEven.neg {hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω} {T : 𝓓'^{n}(Ω, F)}
    (hT : IsEven hΩ T) : IsEven hΩ (-T) := by rw [isEven_iff, map_neg, hT]

/-- Odd distributions are closed under negation. -/
theorem IsOdd.neg {hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω} {T : 𝓓'^{n}(Ω, F)}
    (hT : IsOdd hΩ T) : IsOdd hΩ (-T) := by rw [isOdd_iff, map_neg, hT]

/-- Even distributions are closed under real scalar multiplication. -/
theorem IsEven.smul {hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω} {T : 𝓓'^{n}(Ω, F)}
    (hT : IsEven hΩ T) (c : ℝ) : IsEven hΩ (c • T) := by rw [isEven_iff, map_smul, hT]

/-- Odd distributions are closed under real scalar multiplication. -/
theorem IsOdd.smul {hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω} {T : 𝓓'^{n}(Ω, F)}
    (hT : IsOdd hΩ T) (c : ℝ) : IsOdd hΩ (c • T) := by rw [isOdd_iff, map_smul, hT, smul_neg]

/-- A distribution that is simultaneously even and odd vanishes identically. -/
theorem eq_zero_of_isEven_of_isOdd {hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω} {T : 𝓓'^{n}(Ω, F)}
    (he : IsEven hΩ T) (ho : IsOdd hΩ T) : T = 0 := by
  have h2 : (2 : ℝ) • T = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.2 (he.symm.trans ho)
  simpa using congrArg ((2⁻¹ : ℝ) • ·) h2

/-- Even part `T ↦ 2⁻¹ • (T + R^* T)` of a distribution on a symmetric open set `Ω`. -/
def evenPart (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) :
    𝓓'^{n}(Ω, F) →L[ℝ] 𝓓'^{n}(Ω, F) :=
  (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ 𝓓'^{n}(Ω, F) + reflectCLM hΩ)

/-- Definitional unfolding of `Distribution.evenPart`. -/
theorem evenPart_def (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) :
    (evenPart hΩ : 𝓓'^{n}(Ω, F) →L[ℝ] 𝓓'^{n}(Ω, F)) =
      (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ 𝓓'^{n}(Ω, F) + reflectCLM hΩ) := rfl

/-- Evaluation of `Distribution.evenPart` on a distribution:
`evenPart hΩ T = 2⁻¹ • (T + reflectCLM hΩ T)`. -/
@[simp, grind =]
theorem evenPart_apply (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) (T : 𝓓'^{n}(Ω, F)) :
    evenPart hΩ T = (2⁻¹ : ℝ) • (T + reflectCLM hΩ T) := rfl

/-- Odd part `T ↦ 2⁻¹ • (T - R^* T)` of a distribution on a symmetric open set `Ω`. -/
def oddPart (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) :
    𝓓'^{n}(Ω, F) →L[ℝ] 𝓓'^{n}(Ω, F) :=
  (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ 𝓓'^{n}(Ω, F) - reflectCLM hΩ)

/-- Definitional unfolding of `Distribution.oddPart`. -/
theorem oddPart_def (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) :
    (oddPart hΩ : 𝓓'^{n}(Ω, F) →L[ℝ] 𝓓'^{n}(Ω, F)) =
      (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ 𝓓'^{n}(Ω, F) - reflectCLM hΩ) := rfl

/-- Evaluation of `Distribution.oddPart` on a distribution:
`oddPart hΩ T = 2⁻¹ • (T - reflectCLM hΩ T)`. -/
@[simp, grind =]
theorem oddPart_apply (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) (T : 𝓓'^{n}(Ω, F)) :
    oddPart hΩ T = (2⁻¹ : ℝ) • (T - reflectCLM hΩ T) := rfl

/-- Every distribution on a symmetric open set is the sum of its even and odd parts. -/
theorem evenPart_add_oddPart (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) (T : 𝓓'^{n}(Ω, F)) :
    evenPart hΩ T + oddPart hΩ T = T := by
  rw [evenPart_apply, oddPart_apply, ← smul_add, add_add_sub_cancel, ← two_smul ℝ T,
    inv_smul_smul₀ two_ne_zero]

/-- The even part of any distribution is even. -/
theorem isEven_evenPart (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) (T : 𝓓'^{n}(Ω, F)) :
    IsEven hΩ (evenPart hΩ T) := by
  rw [isEven_iff, evenPart_apply, map_smul, map_add, reflectCLM_reflectCLM, add_comm]

/-- The odd part of any distribution is odd. -/
theorem isOdd_oddPart (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) (T : 𝓓'^{n}(Ω, F)) :
    IsOdd hΩ (oddPart hΩ T) := by
  rw [isOdd_iff, oddPart_apply, map_smul, map_sub, reflectCLM_reflectCLM, ← smul_neg, neg_sub]

/-- Uniqueness of the even/odd parity decomposition: if `T = T₁ + T₂` with `T₁` even and `T₂` odd,
then `T₁ = evenPart hΩ T` and `T₂ = oddPart hΩ T`. -/
theorem eq_evenPart_and_eq_oddPart_of_add_eq {hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω}
    {T T₁ T₂ : 𝓓'^{n}(Ω, F)} (he : IsEven hΩ T₁) (ho : IsOdd hΩ T₂) (hsum : T₁ + T₂ = T) :
    T₁ = evenPart hΩ T ∧ T₂ = oddPart hΩ T := by
  have hrefl : reflectCLM hΩ T = T₁ - T₂ := by rw [← hsum, map_add, he, ho, sub_eq_add_neg]
  refine ⟨?_, ?_⟩
  · rw [evenPart_apply, hrefl, ← hsum, add_add_sub_cancel, ← two_smul ℝ T₁,
      inv_smul_smul₀ two_ne_zero]
  · rw [oddPart_apply, hrefl, ← hsum, add_sub_sub_cancel, ← two_smul ℝ T₂,
      inv_smul_smul₀ two_ne_zero]

/-- Directional differentiation sends an even distribution to an odd distribution. -/
theorem IsEven.isOdd_lineDerivOp {hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω} {T : 𝓓'(Ω, F)}
    (hT : IsEven hΩ T) (v : E) : IsOdd hΩ (∂_{v} T) := by rw [isOdd_iff, reflectCLM_lineDerivOp, hT]

/-- Directional differentiation sends an odd distribution to an even distribution. -/
theorem IsOdd.isEven_lineDerivOp {hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω} {T : 𝓓'(Ω, F)}
    (hT : IsOdd hΩ T) (v : E) : IsEven hΩ (∂_{v} T) := by
  rw [isEven_iff, reflectCLM_lineDerivOp, hT, LineDeriv.lineDerivOp_neg, neg_neg]

end TopologicalVectorSpace

end Distribution

end
