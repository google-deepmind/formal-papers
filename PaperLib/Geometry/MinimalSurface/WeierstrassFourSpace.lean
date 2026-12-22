module

public import PaperLib.Geometry.DifferentialGeometry.MeanCurvature
public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.HasPrimitives

/-!
# Weierstrass--Enneper Representation in Euclidean Four-Space

Foundational complex-analytic and extrinsic differential-geometric theory of conformal minimal
immersions $\mathbb{R}^2 \to \mathbb{R}^4$ (`EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4)`),
bridging holomorphic null curves in $\mathbb{C}^4$ directly to `TauCeti.meanCurvatureVector` and
`TauCeti.IsMinimalAt`:

1. **Conformal harmonic immersions in arbitrary codimension (`MinimalSurface.IsConformalAt2D`,
   `MinimalSurface.IsHarmonicAt2D`,
   `MinimalSurface.isMinimalAt_of_isConformalAt2D_isHarmonicAt2D`)**:
   coordinate conformality and harmonicity for planar parametrizations `X : ℝ² → E` into any real
   inner product space `E`, showing that `D X(p)` is injective whenever `∂₀X(p) ≠ 0` and that any
   `C²` regular conformal harmonic parametrization is minimal (`TauCeti.IsMinimalAt X p`).
2. **Kawakami--Watanabe and Toda--Güler Weierstrass--Enneper 1-forms
   (`MinimalSurface.kawakamiWatanabeForm`, `MinimalSurface.weierstrassFourForm`)**:
   explicit holomorphic 1-form coefficients in `ℂ⁴`, built-in isotropy / nullity
   `∑ k, Φ k ^ 2 = 0`, Hermitian norm-squared identity
   `∑ k, ‖Φ k‖ ^ 2 = (1 / 2) * ‖f‖ ^ 2 * (1 + 2 * ‖g‖ ^ 2 + 2 * ‖h‖ ^ 2 + ‖g ^ 2 + h ^ 2‖ ^ 2)`,
   and nonvanishing equivalence `weierstrassFourForm f g h ≠ 0 ↔ f ≠ 0`.
3. **Real-part minimal immersions and local primitives (`MinimalSurface.complexCurveRealPart`,
   `MinimalSurface.isMinimalAt_weierstrassFour`,
   `MinimalSurface.exists_weierstrassFourPrimitive_ball`)**:
   Cauchy--Riemann tangent formulas `∂₀X(p) - i ∂₁X(p) = Φ(ω)`, automatic conformality and
   harmonicity of real parts of holomorphic null curves, minimality at every point where `f(ω) ≠ 0`,
   and existence of holomorphic primitives on open disks via Morera's theorem.
4. **Integral-free Toda--Güler seed representation (`MinimalSurface.todaGulerSeedCurve`)**:
   holomorphic null curve generated from a single holomorphic seed `Φ` and complex parameter `λ`,
   differentiation to `weierstrassFourForm (Φ''' ω) ω (λ * ω)`, minimality away from `{Φ''' = 0}`,
   algebraic recovery of `Φ` when `1 + λ ^ 2 ≠ 0`, and planar `ℝ³` reduction at `λ = 0`.

## Main declarations

- `MinimalSurface.IsConformalAt2D`, `MinimalSurface.IsHarmonicAt2D`,
  `MinimalSurface.injective_fderiv_of_isConformalAt2D`,
  `MinimalSurface.isMinimalAt_of_isConformalAt2D_isHarmonicAt2D`.
- `MinimalSurface.kawakamiWatanabeForm`, `MinimalSurface.kawakamiWatanabeForm_null`,
  `MinimalSurface.weierstrassFourForm`, `MinimalSurface.weierstrassFourForm_null`,
  `MinimalSurface.weierstrassFourForm_norm_sq`, `MinimalSurface.weierstrassFourForm_eq_zero_iff`.
- `MinimalSurface.r2ToComplex`, `MinimalSurface.complexCurveRealPart`,
  `MinimalSurface.paramTangent2D_complexCurveRealPart`,
  `MinimalSurface.isConformalAt2D_complexCurveRealPart_of_null`,
  `MinimalSurface.contDiffAt_and_isHarmonicAt2D_complexCurveRealPart`,
  `MinimalSurface.isMinimalAt_weierstrassFour`,
  `MinimalSurface.exists_weierstrassFourPrimitive_ball`.
- `MinimalSurface.todaGulerSeedCurve`, `MinimalSurface.hasDerivAt_todaGulerSeedCurve`,
  `MinimalSurface.isMinimalAt_todaGulerSeedCurve`, `MinimalSurface.todaGulerSeed_recovery`,
  `MinimalSurface.todaGulerSeedCurve_zero_three`.

## References

* Erhan Güler, Magdalena Toda, *Henneberg-Type Minimal Immersions in $\mathbb{R}^4$*,
  arXiv:2512.07852 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function MeasureTheory Metric Set WithLp
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace MinimalSurface

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

/-! ### Conformal and harmonic planar immersions into arbitrary inner product spaces -/

section ConformalHarmonic2D

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Coordinate tangent vector `∂ᵢ X(p)` of a map `X : ℝ² → E` into an arbitrary real normed
space `E`. -/
def paramTangent2D (X : ℝ² → E) (p : ℝ²) (i : Fin 2) : E :=
  fderiv ℝ X p (EuclideanSpace.single i 1)

/-- Unfolding identity for `MinimalSurface.paramTangent2D`. -/
theorem paramTangent2D_def (X : ℝ² → E) (p : ℝ²) (i : Fin 2) :
    paramTangent2D X p i = fderiv ℝ X p (EuclideanSpace.single i 1) := rfl

/-- Second coordinate partial derivative `∂ᵢ ∂ⱼ X(p)` of a map `X : ℝ² → E`. -/
def paramSecondDeriv2D (X : ℝ² → E) (p : ℝ²) (i j : Fin 2) : E :=
  fderiv ℝ (fun q ↦ paramTangent2D X q j) p (EuclideanSpace.single i 1)

/-- Unfolding identity for `MinimalSurface.paramSecondDeriv2D`. -/
theorem paramSecondDeriv2D_def (X : ℝ² → E) (p : ℝ²) (i j : Fin 2) :
    paramSecondDeriv2D X p i j =
      fderiv ℝ (fun q ↦ paramTangent2D X q j) p (EuclideanSpace.single i 1) := rfl

/-- A planar parametrization `X : ℝ² → E` is **conformal** (isothermal) at `p` if its two
coordinate tangent vectors have equal length and are orthogonal. -/
def IsConformalAt2D (X : ℝ² → E) (p : ℝ²) : Prop :=
  ⟪paramTangent2D X p 0, paramTangent2D X p 0⟫ = ⟪paramTangent2D X p 1, paramTangent2D X p 1⟫ ∧
    ⟪paramTangent2D X p 0, paramTangent2D X p 1⟫ = 0

/-- Unfolding equivalence for `MinimalSurface.IsConformalAt2D`. -/
@[simp, grind =]
theorem isConformalAt2D_iff {X : ℝ² → E} {p : ℝ²} :
    IsConformalAt2D X p ↔
      ⟪paramTangent2D X p 0, paramTangent2D X p 0⟫ = ⟪paramTangent2D X p 1, paramTangent2D X p 1⟫ ∧
        ⟪paramTangent2D X p 0, paramTangent2D X p 1⟫ = 0 := Iff.rfl

/-- A planar parametrization `X : ℝ² → E` is **harmonic** at `p` if
`∂₀∂₀X(p) + ∂₁∂₁X(p) = 0`. -/
def IsHarmonicAt2D (X : ℝ² → E) (p : ℝ²) : Prop :=
  paramSecondDeriv2D X p 0 0 + paramSecondDeriv2D X p 1 1 = 0

/-- Unfolding equivalence for `MinimalSurface.IsHarmonicAt2D`. -/
@[simp, grind =]
theorem isHarmonicAt2D_iff {X : ℝ² → E} {p : ℝ²} :
    IsHarmonicAt2D X p ↔ paramSecondDeriv2D X p 0 0 + paramSecondDeriv2D X p 1 1 = 0 := Iff.rfl

private lemma fderiv_apply_fin2 (X : ℝ² → E) (p v : ℝ²) :
    fderiv ℝ X p v = v 0 • paramTangent2D X p 0 + v 1 • paramTangent2D X p 1 := by
  have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp [EuclideanSpace.single]
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, paramTangent2D_def, paramTangent2D_def]

/-- At a conformal point where `∂₀X(p) ≠ 0`, the differential `DX(p)` is injective. -/
theorem injective_fderiv_of_isConformalAt2D {X : ℝ² → E} {p : ℝ²}
    (hconf : IsConformalAt2D X p) (h0 : paramTangent2D X p 0 ≠ 0) :
    Function.Injective (fderiv ℝ X p) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hinner : ⟪fderiv ℝ X p v, fderiv ℝ X p v⟫ =
      ⟪paramTangent2D X p 0, paramTangent2D X p 0⟫ * (v 0 ^ 2 + v 1 ^ 2) := by
    rw [fderiv_apply_fin2]
    have h10 : ⟪paramTangent2D X p 1, paramTangent2D X p 0⟫ = 0 := by
      rw [real_inner_comm, hconf.2]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hconf.2, h10, ← hconf.1]
    ring
  rw [hv, inner_zero_left] at hinner
  have hc : ⟪paramTangent2D X p 0, paramTangent2D X p 0⟫ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr h0)
  have hsum : v 0 ^ 2 + v 1 ^ 2 = 0 :=
    (mul_eq_zero.mp hinner.symm).resolve_left hc
  ext i; fin_cases i
  · change v 0 = 0; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  · change v 1 = 0; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

private lemma paramSecondDeriv2D_eq_fderiv_fderiv {X : ℝ² → E} {p : ℝ²}
    (hX : ContDiffAt ℝ 2 X p) (i j : Fin 2) :
    paramSecondDeriv2D X p i j =
      fderiv ℝ (fderiv ℝ X) p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ X) p :=
    (hX.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hcomp : (fun q ↦ paramTangent2D X q j) =
      ⇑((ContinuousLinearMap.apply ℝ E (EuclideanSpace.single j 1))) ∘ fderiv ℝ X := rfl
  rw [paramSecondDeriv2D_def, hcomp,
    ((ContinuousLinearMap.apply ℝ E (EuclideanSpace.single j 1)).hasFDerivAt.comp p
      hd.hasFDerivAt).fderiv]
  rfl

/-- **Conformal harmonic planar parametrizations are minimal in arbitrary codimension.**
If `X : ℝ² → E` is `C²`, conformal, harmonic, and regular (`∂₀X(p) ≠ 0`), then `X` is minimal at `p`
in the sense of `TauCeti.IsMinimalAt`. -/
theorem isMinimalAt_of_isConformalAt2D_isHarmonicAt2D {X : ℝ² → E} {p : ℝ²}
    (hX : ContDiffAt ℝ 2 X p) (h0 : paramTangent2D X p 0 ≠ 0)
    (hconf : IsConformalAt2D X p) (hharm : IsHarmonicAt2D X p) :
    TauCeti.IsMinimalAt X p := by
  have hinj := injective_fderiv_of_isConformalAt2D hconf h0
  rw [TauCeti.isMinimalAt_iff]
  refine ⟨hinj, ?_⟩
  set c : ℝ := ‖paramTangent2D X p 0‖
  have hc_pos : 0 < c := norm_pos_iff.mpr h0
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have h1_norm : ‖paramTangent2D X p 1‖ = c := by
    have hsq : ‖paramTangent2D X p 1‖ ^ 2 = c ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← hconf.1, real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg (paramTangent2D X p 1)]
  let e : Fin 2 → ℝ² := fun k ↦ c⁻¹ • EuclideanSpace.single k 1
  let vrange : Fin 2 → (fderiv ℝ X p).range :=
    fun k ↦ ⟨fderiv ℝ X p (e k), LinearMap.mem_range_self _ _⟩
  have hortho : Orthonormal ℝ vrange := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪fderiv ℝ X p (e i), fderiv ℝ X p (e j)⟫ = if i = j then 1 else 0
    simp only [e, map_smul, real_inner_smul_left, real_inner_smul_right,
      ← paramTangent2D_def]
    fin_cases i <;> fin_cases j
    · simp only [↓reduceIte, real_inner_self_eq_norm_sq]
      change (c⁻¹ * (c⁻¹ * ‖paramTangent2D X p 0‖ ^ 2)) = 1
      dsimp only [c]; field_simp [hc_ne]
    · simp [hconf.2]
    · simp [real_inner_comm, hconf.2]
    · simp only [↓reduceIte, real_inner_self_eq_norm_sq]
      change (c⁻¹ * (c⁻¹ * ‖paramTangent2D X p 1‖ ^ 2)) = 1
      rw [h1_norm]; field_simp [hc_ne]
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range vrange) := by
    rintro ⟨y, v, hv⟩ _
    have hvy : y = (v 0 * c) • (vrange 0 : E) + (v 1 * c) • (vrange 1 : E) := by
      rw [← hv]
      change fderiv ℝ X p v = _
      rw [fderiv_apply_fin2]
      simp only [vrange, e, map_smul, smul_smul, paramTangent2D_def, mul_assoc,
        mul_inv_cancel₀ hc_ne, mul_one]
    have hsub : (⟨y, v, hv⟩ : (fderiv ℝ X p).range) =
        (v 0 * c) • vrange 0 + (v 1 * c) • vrange 1 := by
      ext; exact hvy
    rw [hsub]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  let b : OrthonormalBasis (Fin 2) ℝ (fderiv ℝ X p).range := OrthonormalBasis.mk hortho hspan
  have hb : ∀ k : Fin 2, fderiv ℝ X p (e k) = (b k : E) := fun k ↦ by
    have hbk := OrthonormalBasis.coe_mk hortho hspan
    exact congrArg (fun f : Fin 2 → (fderiv ℝ X p).range ↦ (f k : E)) hbk.symm
  rw [TauCeti.meanCurvatureVector_eq_sum hinj b hb, Fin.sum_univ_two,
    TauCeti.secondFundamentalForm_apply, TauCeti.secondFundamentalForm_apply, ← map_add]
  have hsum_d2 : fderiv ℝ (fderiv ℝ X) p (e 0) (e 0) + fderiv ℝ (fderiv ℝ X) p (e 1) (e 1) = 0 := by
    have h00 : fderiv ℝ (fderiv ℝ X) p (e 0) (e 0) =
        (c⁻¹ * c⁻¹) • paramSecondDeriv2D X p 0 0 := by
      simp only [e, map_smul, smul_apply, smul_smul, paramSecondDeriv2D_eq_fderiv_fderiv hX]
    have h11 : fderiv ℝ (fderiv ℝ X) p (e 1) (e 1) =
        (c⁻¹ * c⁻¹) • paramSecondDeriv2D X p 1 1 := by
      simp only [e, map_smul, smul_apply, smul_smul, paramSecondDeriv2D_eq_fderiv_fderiv hX]
    rw [h00, h11, ← smul_add, hharm, smul_zero]
  rw [hsum_d2, map_zero]

end ConformalHarmonic2D

/-! ### Kawakami--Watanabe and Toda--Güler Weierstrass--Enneper 1-forms in `ℂ⁴` -/

section WeierstrassForms

/-- The **Kawakami--Watanabe holomorphic 1-form coefficients** in `ℂ⁴` determined by two
meromorphic functions `(g₁, g₂)` and a holomorphic differential factor `h`. -/
def kawakamiWatanabeForm (g₁ g₂ h : ℂ) : Fin 4 → ℂ :=
  ![1 / 2 * (1 + g₁ * g₂) * h,
    Complex.I / 2 * (1 - g₁ * g₂) * h,
    1 / 2 * (g₁ - g₂) * h,
    -(Complex.I / 2) * (g₁ + g₂) * h]

/-- Built-in nullity `∑ k, φ_k² = 0` of the Kawakami--Watanabe 1-form. -/
theorem kawakamiWatanabeForm_null (g₁ g₂ h : ℂ) :
    ∑ k : Fin 4, kawakamiWatanabeForm g₁ g₂ h k ^ 2 = 0 := by
  rw [Fin.sum_univ_four]
  simp only [kawakamiWatanabeForm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  calc
    (1 / 2 * (1 + g₁ * g₂) * h) ^ 2 + (Complex.I / 2 * (1 - g₁ * g₂) * h) ^ 2 +
        (1 / 2 * (g₁ - g₂) * h) ^ 2 + (-(Complex.I / 2) * (g₁ + g₂) * h) ^ 2
      = h ^ 2 * ((1 / 4) * ((1 + g₁ * g₂) ^ 2 + Complex.I ^ 2 * (1 - g₁ * g₂) ^ 2 +
          (g₁ - g₂) ^ 2 + Complex.I ^ 2 * (g₁ + g₂) ^ 2)) := by ring
    _ = 0 := by rw [Complex.I_sq]; ring

/-- The **Toda--Güler Weierstrass--Enneper 1-form coefficients** in `ℂ⁴` determined by three
holomorphic functions `(f, g, h)`:
`Φ = (1/2 f (1 - g² - h²), i/2 f (1 + g² + h²), f g, f h)`. -/
def weierstrassFourForm (f g h : ℂ) : Fin 4 → ℂ :=
  ![1 / 2 * f * (1 - g ^ 2 - h ^ 2),
    Complex.I / 2 * f * (1 + g ^ 2 + h ^ 2),
    f * g,
    f * h]

/-- Unfolding identity for `weierstrassFourForm`. -/
theorem weierstrassFourForm_def (f g h : ℂ) :
    weierstrassFourForm f g h =
      ![1 / 2 * f * (1 - g ^ 2 - h ^ 2),
        Complex.I / 2 * f * (1 + g ^ 2 + h ^ 2),
        f * g,
        f * h] := rfl

@[simp]
theorem weierstrassFourForm_apply_zero (f g h : ℂ) :
    weierstrassFourForm f g h 0 = 1 / 2 * f * (1 - g ^ 2 - h ^ 2) := rfl

@[simp]
theorem weierstrassFourForm_apply_one (f g h : ℂ) :
    weierstrassFourForm f g h 1 = Complex.I / 2 * f * (1 + g ^ 2 + h ^ 2) := rfl

@[simp]
theorem weierstrassFourForm_apply_two (f g h : ℂ) :
    weierstrassFourForm f g h 2 = f * g := rfl

@[simp]
theorem weierstrassFourForm_apply_three (f g h : ℂ) :
    weierstrassFourForm f g h 3 = f * h := rfl

/-- Built-in nullity `∑ k, Φ_k² = 0` of the Toda--Güler Weierstrass--Enneper 1-form. -/
theorem weierstrassFourForm_null (f g h : ℂ) :
    ∑ k : Fin 4, weierstrassFourForm f g h k ^ 2 = 0 := by
  rw [Fin.sum_univ_four]
  simp only [weierstrassFourForm_apply_zero, weierstrassFourForm_apply_one,
    weierstrassFourForm_apply_two, weierstrassFourForm_apply_three]
  calc
    (1 / 2 * f * (1 - g ^ 2 - h ^ 2)) ^ 2 + (Complex.I / 2 * f * (1 + g ^ 2 + h ^ 2)) ^ 2 +
        (f * g) ^ 2 + (f * h) ^ 2
      = f ^ 2 * ((1 / 4) * ((1 - g ^ 2 - h ^ 2) ^ 2 + Complex.I ^ 2 * (1 + g ^ 2 + h ^ 2) ^ 2) +
          g ^ 2 + h ^ 2) := by ring
    _ = 0 := by rw [Complex.I_sq]; ring

/-- Hermitian squared-norm identity for `MinimalSurface.weierstrassFourForm`:
`∑ k, ‖Φ_k‖² = (1/2) ‖f‖² (1 + 2‖g‖² + 2‖h‖² + ‖g² + h²‖²)`. -/
theorem weierstrassFourForm_norm_sq (f g h : ℂ) :
    ∑ k : Fin 4, ‖weierstrassFourForm f g h k‖ ^ 2 =
      (1 / 2) * ‖f‖ ^ 2 * (1 + 2 * ‖g‖ ^ 2 + 2 * ‖h‖ ^ 2 + ‖g ^ 2 + h ^ 2‖ ^ 2) := by
  rw [Fin.sum_univ_four]
  simp only [weierstrassFourForm_apply_zero, weierstrassFourForm_apply_one,
    weierstrassFourForm_apply_two, weierstrassFourForm_apply_three, norm_mul, norm_div,
    Complex.norm_ofNat, Complex.norm_I, norm_one, mul_pow, div_pow]
  set u : ℂ := g ^ 2 + h ^ 2
  have h1 : 1 - g ^ 2 - h ^ 2 = 1 - u := by simp [u]; ring
  have h2 : 1 + g ^ 2 + h ^ 2 = 1 + u := by simp [u]; ring
  rw [h1, h2]
  have hpar : ‖1 - u‖ ^ 2 + ‖1 + u‖ ^ 2 = 2 * (1 + ‖u‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_add,
      Complex.normSq_one]
    ring
  calc
    1 ^ 2 / 2 ^ 2 * ‖f‖ ^ 2 * ‖1 - u‖ ^ 2 + 1 ^ 2 / 2 ^ 2 * ‖f‖ ^ 2 * ‖1 + u‖ ^ 2 +
        ‖f‖ ^ 2 * ‖g‖ ^ 2 + ‖f‖ ^ 2 * ‖h‖ ^ 2
      = ‖f‖ ^ 2 * ((1 / 4) * (‖1 - u‖ ^ 2 + ‖1 + u‖ ^ 2) + ‖g‖ ^ 2 + ‖h‖ ^ 2) := by ring
    _ = ‖f‖ ^ 2 * ((1 / 4) * (2 * (1 + ‖u‖ ^ 2)) + ‖g‖ ^ 2 + ‖h‖ ^ 2) := by rw [hpar]
    _ = (1 / 2) * ‖f‖ ^ 2 * (1 + 2 * ‖g‖ ^ 2 + 2 * ‖h‖ ^ 2 + ‖u‖ ^ 2) := by ring

/-- `weierstrassFourForm f g h` vanishes identically if and only if `f = 0`. -/
theorem weierstrassFourForm_eq_zero_iff (f g h : ℂ) :
    weierstrassFourForm f g h = 0 ↔ f = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hf ↦ ?_⟩
  · have hsum : ∑ k : Fin 4, ‖weierstrassFourForm f g h k‖ ^ 2 = 0 := by simp [h0]
    rw [weierstrassFourForm_norm_sq] at hsum
    have hpos : 0 < 1 + 2 * ‖g‖ ^ 2 + 2 * ‖h‖ ^ 2 + ‖g ^ 2 + h ^ 2‖ ^ 2 := by
      nlinarith [sq_nonneg ‖g‖, sq_nonneg ‖h‖, sq_nonneg ‖g ^ 2 + h ^ 2‖]
    have hf2 : ‖f‖ ^ 2 = 0 := by nlinarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hf2)
  · ext k; fin_cases k <;> simp [hf]

end WeierstrassForms

/-! ### Real-part surfaces of holomorphic curves in `ℂ⁴` -/

section ComplexCurves

/-- Identification `(u, v) ↦ u + i v` from `ℝ²` to `ℂ`. -/
def r2ToComplex (p : ℝ²) : ℂ := ⟨p 0, p 1⟩

/-- Unfolding identity for `MinimalSurface.r2ToComplex`. -/
theorem r2ToComplex_def (p : ℝ²) : r2ToComplex p = ⟨p 0, p 1⟩ := rfl

@[simp]
theorem r2ToComplex_re (p : ℝ²) : (r2ToComplex p).re = p 0 := rfl

@[simp]
theorem r2ToComplex_im (p : ℝ²) : (r2ToComplex p).im = p 1 := rfl

private noncomputable def r2ToComplexCLM : ℝ² →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := r2ToComplex
      map_add' := fun p q ↦ by apply Complex.ext <;> simp [r2ToComplex]
      map_smul' := fun c p ↦ by apply Complex.ext <;> simp [r2ToComplex] }

private lemma hasFDerivAt_r2ToComplex (p : ℝ²) : HasFDerivAt r2ToComplex r2ToComplexCLM p :=
  r2ToComplexCLM.hasFDerivAt

/-- Real part `p ↦ Re(𝒳(p₀ + i p₁))` in `ℝ⁴` of a complex curve `𝒳 : ℂ → Fin 4 → ℂ`. -/
def complexCurveRealPart (𝒳 : ℂ → Fin 4 → ℂ) (p : ℝ²) : ℝ⁴ :=
  WithLp.toLp 2 fun k ↦ (𝒳 (r2ToComplex p) k).re

/-- Unfolding identity for `MinimalSurface.complexCurveRealPart`. -/
theorem complexCurveRealPart_def (𝒳 : ℂ → Fin 4 → ℂ) (p : ℝ²) :
    complexCurveRealPart 𝒳 p = WithLp.toLp 2 fun k ↦ (𝒳 (r2ToComplex p) k).re := rfl

@[simp]
theorem complexCurveRealPart_apply (𝒳 : ℂ → Fin 4 → ℂ) (p : ℝ²) (k : Fin 4) :
    complexCurveRealPart 𝒳 p k = (𝒳 (r2ToComplex p) k).re := rfl

private noncomputable def toLpFourCLM : (Fin 4 → ℝ) →L[ℝ] ℝ⁴ :=
  LinearMap.toContinuousLinearMap
    { toFun := WithLp.toLp 2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma hasFDerivAt_complexCurveRealPart {𝒳 : ℂ → Fin 4 → ℂ} {Φ : Fin 4 → ℂ} {p : ℝ²}
    (h𝒳 : ∀ k, HasDerivAt (fun w ↦ 𝒳 w k) (Φ k) (r2ToComplex p)) :
    HasFDerivAt (complexCurveRealPart 𝒳)
      (toLpFourCLM.comp (ContinuousLinearMap.pi fun k ↦
        Complex.reCLM.comp
          (((ContinuousLinearMap.toSpanSingleton ℂ (Φ k)).restrictScalars ℝ).comp
            r2ToComplexCLM))) p := by
  have hpi : HasFDerivAt (fun q : ℝ² ↦ fun k : Fin 4 ↦ (𝒳 (r2ToComplex q) k).re)
      (ContinuousLinearMap.pi fun k ↦
        Complex.reCLM.comp
          (((ContinuousLinearMap.toSpanSingleton ℂ (Φ k)).restrictScalars ℝ).comp
            r2ToComplexCLM)) p :=
    hasFDerivAt_pi.mpr fun k ↦
      Complex.reCLM.hasFDerivAt.comp p
        (((h𝒳 k).hasFDerivAt.restrictScalars ℝ).comp p (hasFDerivAt_r2ToComplex p))
  exact toLpFourCLM.hasFDerivAt.comp p hpi

/-- Coordinate tangent vectors of `complexCurveRealPart 𝒳` when `𝒳'(w) = Φ`:
`∂₀X(p) = Re(Φ)` and `∂₁X(p) = -Im(Φ)`. -/
theorem paramTangent2D_complexCurveRealPart {𝒳 : ℂ → Fin 4 → ℂ} {Φ : Fin 4 → ℂ} {p : ℝ²}
    (h𝒳 : ∀ k, HasDerivAt (fun w ↦ 𝒳 w k) (Φ k) (r2ToComplex p)) :
    paramTangent2D (complexCurveRealPart 𝒳) p 0 = WithLp.toLp 2 (fun k ↦ (Φ k).re) ∧
      paramTangent2D (complexCurveRealPart 𝒳) p 1 = WithLp.toLp 2 (fun k ↦ -(Φ k).im) := by
  rw [paramTangent2D_def, paramTangent2D_def, (hasFDerivAt_complexCurveRealPart h𝒳).fderiv]
  refine ⟨?_, ?_⟩
  · ext k
    simp [toLpFourCLM, r2ToComplexCLM, r2ToComplex, EuclideanSpace.single]
    rfl
  · ext k
    simp [toLpFourCLM, r2ToComplexCLM, r2ToComplex, EuclideanSpace.single, mul_comm]
    rfl

/-- Cauchy--Riemann identity `∂₀X(p)_k - i ∂₁X(p)_k = Φ_k`. -/
theorem paramTangent2D_complexCurveRealPart_sub_I {𝒳 : ℂ → Fin 4 → ℂ} {Φ : Fin 4 → ℂ} {p : ℝ²}
    (h𝒳 : ∀ k, HasDerivAt (fun w ↦ 𝒳 w k) (Φ k) (r2ToComplex p)) (k : Fin 4) :
    (paramTangent2D (complexCurveRealPart 𝒳) p 0 k : ℂ) -
      Complex.I * (paramTangent2D (complexCurveRealPart 𝒳) p 1 k : ℂ) = Φ k := by
  obtain ⟨h0, h1⟩ := paramTangent2D_complexCurveRealPart h𝒳
  rw [h0, h1]
  apply Complex.ext <;> simp

/-- If `𝒳'(w) = Φ` is null (`∑ k, Φ k ^ 2 = 0`), then `complexCurveRealPart 𝒳` is conformal at `p`
with conformal factor `⟪∂₀X(p), ∂₀X(p)⟫ = (1 / 2) * ∑ k, ‖Φ k‖ ^ 2`. -/
theorem isConformalAt2D_complexCurveRealPart_of_null {𝒳 : ℂ → Fin 4 → ℂ} {Φ : Fin 4 → ℂ} {p : ℝ²}
    (h𝒳 : ∀ k, HasDerivAt (fun w ↦ 𝒳 w k) (Φ k) (r2ToComplex p))
    (hnull : ∑ k : Fin 4, Φ k ^ 2 = 0) :
    IsConformalAt2D (complexCurveRealPart 𝒳) p ∧
      ⟪paramTangent2D (complexCurveRealPart 𝒳) p 0,
        paramTangent2D (complexCurveRealPart 𝒳) p 0⟫ = (1 / 2) * ∑ k : Fin 4, ‖Φ k‖ ^ 2 := by
  obtain ⟨h0, h1⟩ := paramTangent2D_complexCurveRealPart h𝒳
  have hre : ∑ k : Fin 4, ((Φ k).re ^ 2 - (Φ k).im ^ 2) = 0 := by
    have := congrArg Complex.re hnull
    simp only [Complex.re_sum, sq, Complex.mul_re, Complex.zero_re] at this
    simpa [sq] using this
  have him : ∑ k : Fin 4, 2 * (Φ k).re * (Φ k).im = 0 := by
    have := congrArg Complex.im hnull
    simp only [Complex.im_sum, sq, Complex.mul_im, Complex.zero_im] at this
    convert this using 2 with k _; ring
  have hinner0 : ⟪paramTangent2D (complexCurveRealPart 𝒳) p 0,
      paramTangent2D (complexCurveRealPart 𝒳) p 0⟫ = ∑ k : Fin 4, (Φ k).re ^ 2 := by
    rw [h0, PiLp.inner_apply]; simp [sq]
  have hinner1 : ⟪paramTangent2D (complexCurveRealPart 𝒳) p 1,
      paramTangent2D (complexCurveRealPart 𝒳) p 1⟫ = ∑ k : Fin 4, (Φ k).im ^ 2 := by
    rw [h1, PiLp.inner_apply]; simp [sq]
  have hinner01 : ⟪paramTangent2D (complexCurveRealPart 𝒳) p 0,
      paramTangent2D (complexCurveRealPart 𝒳) p 1⟫ = ∑ k : Fin 4, -((Φ k).re * (Φ k).im) := by
    rw [h0, h1, PiLp.inner_apply]; simp [RCLike.inner_apply, mul_comm]
  have heq_norm : ∑ k : Fin 4, (Φ k).re ^ 2 = ∑ k : Fin 4, (Φ k).im ^ 2 := by
    have : ∑ k : Fin 4, (Φ k).re ^ 2 - ∑ k : Fin 4, (Φ k).im ^ 2 = 0 := by
      rw [← Finset.sum_sub_distrib]; exact hre
    linarith
  have horth : ∑ k : Fin 4, -((Φ k).re * (Φ k).im) = 0 := by
    have : 2 * ∑ k : Fin 4, (Φ k).re * (Φ k).im = 0 := by
      rw [Finset.mul_sum]; convert him using 2 with k _; ring
    simp only [Finset.sum_neg_distrib, neg_eq_zero]
    linarith
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hinner0, hinner1, heq_norm]
  · rw [hinner01, horth]
  · rw [hinner0]
    have hnorm_sum : ∑ k : Fin 4, ‖Φ k‖ ^ 2 =
        ∑ k : Fin 4, ((Φ k).re ^ 2 + (Φ k).im ^ 2) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hnorm_sum, Finset.sum_add_distrib, ← heq_norm]
    ring

/-- If `𝒳` is holomorphic on an open set `U` containing `r2ToComplex p`, then
`complexCurveRealPart 𝒳` is `C∞` and harmonic at `p`. -/
theorem contDiffAt_and_isHarmonicAt2D_complexCurveRealPart {𝒳 : ℂ → Fin 4 → ℂ}
    {Φ : ℂ → Fin 4 → ℂ} {U : Set ℂ} {p : ℝ²}
    (hU : IsOpen U) (hp : r2ToComplex p ∈ U)
    (h𝒳 : ∀ w ∈ U, ∀ k, HasDerivAt (fun z ↦ 𝒳 z k) (Φ w k) w) :
    ContDiffAt ℝ 2 (complexCurveRealPart 𝒳) p ∧
      IsHarmonicAt2D (complexCurveRealPart 𝒳) p := by
  have hdiff_𝒳 : ∀ k, DifferentiableOn ℂ (fun z ↦ 𝒳 z k) U := fun k w hw ↦
    (h𝒳 w hw k).differentiableAt.differentiableWithinAt
  have hanalytic_𝒳 : ∀ k, AnalyticAt ℂ (fun z ↦ 𝒳 z k) (r2ToComplex p) := fun k ↦
    (hdiff_𝒳 k).analyticAt (hU.mem_nhds hp)
  have hcont_𝒳 : ContDiffAt ℝ 2 (complexCurveRealPart 𝒳) p := by
    have hcomp : ∀ k, ContDiffAt ℝ 2 (fun q : ℝ² ↦ (𝒳 (r2ToComplex q) k).re) p := by
      intro k
      have hc : ContDiffAt ℂ 2 (fun z ↦ 𝒳 z k) (r2ToComplex p) := (hanalytic_𝒳 k).contDiffAt
      exact Complex.reCLM.contDiff.contDiffAt.comp p
        ((ContDiffAt.restrict_scalars ℝ hc).comp p r2ToComplexCLM.contDiff.contDiffAt)
    have hpi : ContDiffAt ℝ 2
        (fun q : ℝ² ↦ fun k : Fin 4 ↦ (𝒳 (r2ToComplex q) k).re) p :=
      contDiffAt_pi.mpr hcomp
    exact toLpFourCLM.contDiff.contDiffAt.comp p hpi
  have hdiff_Φ : ∀ k, DifferentiableOn ℂ (fun z ↦ Φ z k) U := fun k ↦ by
    have heq : Set.EqOn (fun z ↦ Φ z k) (deriv (fun z ↦ 𝒳 z k)) U := fun z hz ↦
      (h𝒳 z hz k).deriv.symm
    exact ((hdiff_𝒳 k).deriv hU).congr heq
  have hanalytic_Φ : ∀ k, AnalyticAt ℂ (fun z ↦ Φ z k) (r2ToComplex p) := fun k ↦
    (hdiff_Φ k).analyticAt (hU.mem_nhds hp)
  let Ψ : Fin 4 → ℂ := fun k ↦ deriv (fun z ↦ Φ z k) (r2ToComplex p)
  have hΨ : ∀ k, HasDerivAt (fun z ↦ Φ z k) (Ψ k) (r2ToComplex p) := fun k ↦
    ((hanalytic_Φ k).differentiableAt).hasDerivAt
  have hev0 : (fun q ↦ paramTangent2D (complexCurveRealPart 𝒳) q 0) =ᶠ[𝓝 p]
      fun q ↦ WithLp.toLp 2 (fun k ↦ (Φ (r2ToComplex q) k).re) := by
    filter_upwards [(hasFDerivAt_r2ToComplex p).continuousAt.preimage_mem_nhds (hU.mem_nhds hp)]
      with q hq
    exact (paramTangent2D_complexCurveRealPart (h𝒳 (r2ToComplex q) hq)).1
  have hev1 : (fun q ↦ paramTangent2D (complexCurveRealPart 𝒳) q 1) =ᶠ[𝓝 p]
      fun q ↦ WithLp.toLp 2 (fun k ↦ -(Φ (r2ToComplex q) k).im) := by
    filter_upwards [(hasFDerivAt_r2ToComplex p).continuousAt.preimage_mem_nhds (hU.mem_nhds hp)]
      with q hq
    exact (paramTangent2D_complexCurveRealPart (h𝒳 (r2ToComplex q) hq)).2
  have hd00 : paramSecondDeriv2D (complexCurveRealPart 𝒳) p 0 0 =
      WithLp.toLp 2 (fun k ↦ (Ψ k).re) := by
    rw [paramSecondDeriv2D_def, hev0.fderiv_eq]
    let L : Fin 4 → ℝ² →L[ℝ] ℝ := fun k ↦
      Complex.reCLM.comp
        (((ContinuousLinearMap.toSpanSingleton ℂ (Ψ k)).restrictScalars ℝ).comp r2ToComplexCLM)
    have hcomp : ∀ k : Fin 4, HasFDerivAt (fun q : ℝ² ↦ (Φ (r2ToComplex q) k).re) (L k) p :=
      fun k ↦ Complex.reCLM.hasFDerivAt.comp p
        (((hΨ k).hasFDerivAt.restrictScalars ℝ).comp p (hasFDerivAt_r2ToComplex p))
    have hfn : (fun q : ℝ² ↦ WithLp.toLp 2 fun k ↦ (Φ (r2ToComplex q) k).re) =
        ⇑toLpFourCLM ∘ fun q : ℝ² ↦ fun k : Fin 4 ↦ (Φ (r2ToComplex q) k).re := rfl
    rw [hfn, (toLpFourCLM.hasFDerivAt.comp p (hasFDerivAt_pi.mpr hcomp)).fderiv]
    ext k
    simp [L, toLpFourCLM, r2ToComplexCLM, r2ToComplex, EuclideanSpace.single]
    rfl
  have hd11 : paramSecondDeriv2D (complexCurveRealPart 𝒳) p 1 1 =
      WithLp.toLp 2 (fun k ↦ -(Ψ k).re) := by
    rw [paramSecondDeriv2D_def, hev1.fderiv_eq]
    let L : Fin 4 → ℝ² →L[ℝ] ℝ := fun k ↦
      -(Complex.imCLM.comp
        (((ContinuousLinearMap.toSpanSingleton ℂ (Ψ k)).restrictScalars ℝ).comp r2ToComplexCLM))
    have hcomp : ∀ k : Fin 4, HasFDerivAt (fun q : ℝ² ↦ -(Φ (r2ToComplex q) k).im) (L k) p :=
      fun k ↦ (Complex.imCLM.hasFDerivAt.comp p
        (((hΨ k).hasFDerivAt.restrictScalars ℝ).comp p (hasFDerivAt_r2ToComplex p))).neg
    have hfn : (fun q : ℝ² ↦ WithLp.toLp 2 fun k ↦ -(Φ (r2ToComplex q) k).im) =
        ⇑toLpFourCLM ∘ fun q : ℝ² ↦ fun k : Fin 4 ↦ -(Φ (r2ToComplex q) k).im := rfl
    rw [hfn, (toLpFourCLM.hasFDerivAt.comp p (hasFDerivAt_pi.mpr hcomp)).fderiv]
    ext k
    simp [L, toLpFourCLM, r2ToComplexCLM, r2ToComplex, EuclideanSpace.single]
    rfl
  refine ⟨hcont_𝒳, ?_⟩
  rw [isHarmonicAt2D_iff, hd00, hd11]
  ext k; simp

/-- **Toda--Güler Weierstrass--Enneper Minimal Immersion Theorem in `ℝ⁴`.**
If `𝒳 : ℂ → Fin 4 → ℂ` is a holomorphic primitive of `weierstrassFourForm (f w) (g w) (h w)` on
an open set `U ⊆ ℂ`, then `X = complexCurveRealPart 𝒳 : ℝ² → ℝ⁴` is `C²`, conformal, harmonic,
and minimal (`TauCeti.IsMinimalAt X p`) at every point `p` with `r2ToComplex p ∈ U` and
`f (r2ToComplex p) ≠ 0`. -/
theorem isMinimalAt_weierstrassFour {f g h : ℂ → ℂ} {𝒳 : ℂ → Fin 4 → ℂ} {U : Set ℂ} {p : ℝ²}
    (hU : IsOpen U) (hp : r2ToComplex p ∈ U)
    (h𝒳 : ∀ w ∈ U, ∀ k, HasDerivAt (fun z ↦ 𝒳 z k)
      (weierstrassFourForm (f w) (g w) (h w) k) w)
    (hf : f (r2ToComplex p) ≠ 0) :
    TauCeti.IsMinimalAt (complexCurveRealPart 𝒳) p := by
  obtain ⟨hcont, hharm⟩ := contDiffAt_and_isHarmonicAt2D_complexCurveRealPart hU hp h𝒳
  obtain ⟨hconf, hnorm⟩ := isConformalAt2D_complexCurveRealPart_of_null (h𝒳 (r2ToComplex p) hp)
    (weierstrassFourForm_null _ _ _)
  have htan0 : paramTangent2D (complexCurveRealPart 𝒳) p 0 ≠ 0 := by
    intro h0
    rw [h0, inner_zero_left, weierstrassFourForm_norm_sq] at hnorm
    have hpos : 0 < 1 + 2 * ‖g (r2ToComplex p)‖ ^ 2 + 2 * ‖h (r2ToComplex p)‖ ^ 2 +
        ‖g (r2ToComplex p) ^ 2 + h (r2ToComplex p) ^ 2‖ ^ 2 := by
      nlinarith [sq_nonneg ‖g (r2ToComplex p)‖, sq_nonneg ‖h (r2ToComplex p)‖,
        sq_nonneg ‖g (r2ToComplex p) ^ 2 + h (r2ToComplex p) ^ 2‖]
    have hf2 : ‖f (r2ToComplex p)‖ ^ 2 = 0 := by nlinarith
    exact hf (norm_eq_zero.mp (sq_eq_zero_iff.mp hf2))
  exact isMinimalAt_of_isConformalAt2D_isHarmonicAt2D hcont htan0 hconf hharm

/-- **Existence of local Weierstrass--Enneper primitives on open disks.**
For any holomorphic data `(f, g, h)` on an open ball `Metric.ball c r`, there exists a
holomorphic curve `𝒳 : ℂ → Fin 4 → ℂ` on `Metric.ball c r` with derivative
`weierstrassFourForm (f w) (g w) (h w)`. -/
theorem exists_weierstrassFourPrimitive_ball {f g h : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball c r))
    (hg : DifferentiableOn ℂ g (Metric.ball c r))
    (hh : DifferentiableOn ℂ h (Metric.ball c r)) :
    ∃ 𝒳 : ℂ → Fin 4 → ℂ, ∀ w ∈ Metric.ball c r, ∀ k : Fin 4,
      HasDerivAt (fun z ↦ 𝒳 z k) (weierstrassFourForm (f w) (g w) (h w) k) w := by
  have hΦ : ∀ k : Fin 4, DifferentiableOn ℂ (fun w ↦ weierstrassFourForm (f w) (g w) (h w) k)
      (Metric.ball c r) := by
    intro k; fin_cases k
    · exact ((hf.const_mul (1 / 2)).mul
        (((differentiableOn_const 1).sub (hg.pow 2)).sub (hh.pow 2)))
    · exact ((hf.const_mul (Complex.I / 2)).mul
        (((differentiableOn_const 1).add (hg.pow 2)).add (hh.pow 2)))
    · exact hf.mul hg
    · exact hf.mul hh
  have hex : ∀ k : Fin 4, ∃ g_k : ℂ → ℂ, ∀ w ∈ Metric.ball c r,
      HasDerivAt g_k (weierstrassFourForm (f w) (g w) (h w) k) w :=
    fun k ↦ (hΦ k).isExactOn_ball
  choose 𝒳 h𝒳 using hex
  exact ⟨fun w k ↦ 𝒳 k w, fun w hw k ↦ h𝒳 k w hw⟩

end ComplexCurves

/-! ### Integral-free Toda--Güler seed representation in `ℝ⁴` -/

section IntegralFree

/-- The **integral-free Toda--Güler curve** `k(w) = (k₁, k₂, k₃, k₄)(w)` in `ℂ⁴` generated by a
seed function `Φ` (with first and second derivatives `dΦ`, `ddΦ`) and complex parameter `λ`. -/
def todaGulerSeedCurve (Φ dΦ ddΦ : ℂ → ℂ) (lam w : ℂ) : Fin 4 → ℂ :=
  ![1 / 2 * (1 - (1 + lam ^ 2) * w ^ 2) * ddΦ w + (1 + lam ^ 2) * w * dΦ w -
      (1 + lam ^ 2) * Φ w,
    Complex.I / 2 * (1 + (1 + lam ^ 2) * w ^ 2) * ddΦ w -
      Complex.I * (1 + lam ^ 2) * w * dΦ w + Complex.I * (1 + lam ^ 2) * Φ w,
    w * ddΦ w - dΦ w,
    lam * (w * ddΦ w - dΦ w)]

/-- Unfolding identity for `MinimalSurface.todaGulerSeedCurve`. -/
theorem todaGulerSeedCurve_def (Φ dΦ ddΦ : ℂ → ℂ) (lam w : ℂ) :
    todaGulerSeedCurve Φ dΦ ddΦ lam w =
      ![1 / 2 * (1 - (1 + lam ^ 2) * w ^ 2) * ddΦ w + (1 + lam ^ 2) * w * dΦ w -
          (1 + lam ^ 2) * Φ w,
        Complex.I / 2 * (1 + (1 + lam ^ 2) * w ^ 2) * ddΦ w -
          Complex.I * (1 + lam ^ 2) * w * dΦ w + Complex.I * (1 + lam ^ 2) * Φ w,
        w * ddΦ w - dΦ w,
        lam * (w * ddΦ w - dΦ w)] := rfl

/-- Differentiating `todaGulerSeedCurve Φ dΦ ddΦ lam` recovers
`weierstrassFourForm (dddΦ w) w (lam * w)`. -/
theorem hasDerivAt_todaGulerSeedCurve {Φ dΦ ddΦ : ℂ → ℂ} {lam w dddΦ₀ : ℂ}
    (h1 : HasDerivAt Φ (dΦ w) w) (h2 : HasDerivAt dΦ (ddΦ w) w) (h3 : HasDerivAt ddΦ dddΦ₀ w) :
    ∀ k : Fin 4, HasDerivAt (fun z ↦ todaGulerSeedCurve Φ dΦ ddΦ lam z k)
      (weierstrassFourForm dddΦ₀ w (lam * w) k) w := by
  have hid : HasDerivAt (fun z : ℂ ↦ z) 1 w := hasDerivAt_id w
  have hsq : HasDerivAt (fun z : ℂ ↦ z ^ 2) (2 * w) w := by
    simpa using hasDerivAt_pow 2 w
  intro k; fin_cases k
  · dsimp [todaGulerSeedCurve, weierstrassFourForm]
    have ha : HasDerivAt (fun z ↦ 1 / 2 * (1 - (1 + lam ^ 2) * z ^ 2) * ddΦ z)
        (1 / 2 * (0 - (1 + lam ^ 2) * (2 * w)) * ddΦ w +
          1 / 2 * (1 - (1 + lam ^ 2) * w ^ 2) * dddΦ₀) w :=
      (((hasDerivAt_const w (1 : ℂ)).sub (hsq.const_mul (1 + lam ^ 2))).const_mul (1 / 2)).mul h3
    have hb : HasDerivAt (fun z ↦ (1 + lam ^ 2) * z * dΦ z)
        ((1 + lam ^ 2) * 1 * dΦ w + (1 + lam ^ 2) * w * ddΦ w) w :=
      (hid.const_mul (1 + lam ^ 2)).mul h2
    have hc : HasDerivAt (fun z ↦ (1 + lam ^ 2) * Φ z) ((1 + lam ^ 2) * dΦ w) w :=
      h1.const_mul (1 + lam ^ 2)
    convert (ha.add hb).sub hc using 1
    ring
  · dsimp [todaGulerSeedCurve, weierstrassFourForm]
    have ha : HasDerivAt (fun z ↦ Complex.I / 2 * (1 + (1 + lam ^ 2) * z ^ 2) * ddΦ z)
        (Complex.I / 2 * (0 + (1 + lam ^ 2) * (2 * w)) * ddΦ w +
          Complex.I / 2 * (1 + (1 + lam ^ 2) * w ^ 2) * dddΦ₀) w :=
      (((hasDerivAt_const w (1 : ℂ)).add (hsq.const_mul (1 + lam ^ 2))).const_mul
        (Complex.I / 2)).mul h3
    have hb : HasDerivAt (fun z ↦ Complex.I * (1 + lam ^ 2) * z * dΦ z)
        (Complex.I * (1 + lam ^ 2) * 1 * dΦ w + Complex.I * (1 + lam ^ 2) * w * ddΦ w) w :=
      (hid.const_mul (Complex.I * (1 + lam ^ 2))).mul h2
    have hc : HasDerivAt (fun z ↦ Complex.I * (1 + lam ^ 2) * Φ z)
        (Complex.I * (1 + lam ^ 2) * dΦ w) w :=
      h1.const_mul (Complex.I * (1 + lam ^ 2))
    convert (ha.sub hb).add hc using 1
    ring
  · dsimp [todaGulerSeedCurve, weierstrassFourForm]
    have ha : HasDerivAt (fun z ↦ z * ddΦ z) (1 * ddΦ w + w * dddΦ₀) w := hid.mul h3
    convert ha.sub h2 using 1
    ring
  · dsimp [todaGulerSeedCurve, weierstrassFourForm]
    have ha : HasDerivAt (fun z ↦ z * ddΦ z) (1 * ddΦ w + w * dddΦ₀) w := hid.mul h3
    convert (ha.sub h2).const_mul lam using 1
    ring

/-- **Minimality of the integral-free Toda--Güler surface.**
If `Φ` is holomorphic on an open set `U` containing `r2ToComplex p` and `Φ'''(r2ToComplex p) ≠ 0`,
then `complexCurveRealPart (todaGulerSeedCurve Φ (deriv Φ) (deriv^[2] Φ) lam)` is minimal at `p`. -/
theorem isMinimalAt_todaGulerSeedCurve {Φ : ℂ → ℂ} {lam : ℂ} {U : Set ℂ} {p : ℝ²}
    (hU : IsOpen U) (hp : r2ToComplex p ∈ U) (hΦ : DifferentiableOn ℂ Φ U)
    (hddd : deriv (deriv (deriv Φ)) (r2ToComplex p) ≠ 0) :
    TauCeti.IsMinimalAt
      (complexCurveRealPart (todaGulerSeedCurve Φ (deriv Φ) (deriv (deriv Φ)) lam)) p := by
  have hd1 : DifferentiableOn ℂ (deriv Φ) U := hΦ.deriv hU
  have hd2 : DifferentiableOn ℂ (deriv (deriv Φ)) U := hd1.deriv hU
  refine isMinimalAt_weierstrassFour (f := deriv (deriv (deriv Φ)))
    (g := fun z ↦ z) (h := fun z ↦ lam * z) hU hp (fun w hw k ↦ ?_) hddd
  have h1 : HasDerivAt Φ (deriv Φ w) w :=
    ((hΦ.analyticAt (hU.mem_nhds hw)).differentiableAt).hasDerivAt
  have h2 : HasDerivAt (deriv Φ) (deriv (deriv Φ) w) w :=
    ((hd1.analyticAt (hU.mem_nhds hw)).differentiableAt).hasDerivAt
  have h3 : HasDerivAt (deriv (deriv Φ)) (deriv (deriv (deriv Φ)) w) w :=
    ((hd2.analyticAt (hU.mem_nhds hw)).differentiableAt).hasDerivAt
  exact hasDerivAt_todaGulerSeedCurve h1 h2 h3 k

/-- **Algebraic recovery of the seed `Φ` from the integral-free curve `(k₁, k₂, k₃, k₄)`**
whenever `1 + λ² ≠ 0`. -/
theorem todaGulerSeed_recovery (Φ dΦ ddΦ : ℂ → ℂ) {lam : ℂ} (hlam : 1 + lam ^ 2 ≠ 0) (w : ℂ) :
    let k := todaGulerSeedCurve Φ dΦ ddΦ lam w
    ((1 + lam ^ 2) * w ^ 2 - 1) / (2 * (1 + lam ^ 2)) * k 0 -
      Complex.I * (((1 + lam ^ 2) * w ^ 2 + 1) / (2 * (1 + lam ^ 2))) * k 1 -
      w / (1 + lam ^ 2) * (k 2 + lam * k 3) = Φ w := by
  simp only [todaGulerSeedCurve, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h2lam : 2 * (1 + lam ^ 2) ≠ 0 := mul_ne_zero two_ne_zero hlam
  field_simp [hlam, h2lam]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- At `λ = 0`, the fourth component of `todaGulerSeedCurve` vanishes identically. -/
@[simp]
theorem todaGulerSeedCurve_zero_three (Φ dΦ ddΦ : ℂ → ℂ) (w : ℂ) :
    todaGulerSeedCurve Φ dΦ ddΦ 0 w 3 = 0 := by
  simp [todaGulerSeedCurve]

end IntegralFree

end MinimalSurface
