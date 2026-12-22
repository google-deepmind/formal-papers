module

public import PaperLib.Geometry.Complex.HermitianForm
public import PaperLib.Geometry.Complex.WeaklyMeromorphic
public import Mathlib.Geometry.Manifold.Complex
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Distribution.IntegralManifold.WeakEmbeddedness
public import TauCeti.Geometry.Manifold.Foliation.Horizontal
public import TauCeti.Geometry.Manifold.TwoForm.Kernel

import TauCeti.Geometry.Manifold.AnalyticSubmanifold.Transport
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Complex.Compact
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.Geometry.Manifold.DifferentialForm.Opens.ModelSpace
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph

/-!
# Zero Foliations of Semipositive `(1, 1)`-Forms and Compact Complex Curves

Cauchy--Schwarz inequality and kernel characterization for semipositive `(1, 1)`-forms on complex
manifolds, the characteristic foliation of a closed constant-rank semipositive `(1, 1)`-form,
Stokes vanishing for exact semipositive `(1, 1)`-forms on compact Riemann surfaces, holomorphic leaf
factorization via Frobenius weak embeddedness, Liouville / maximum-modulus non-existence of compact
complex curves when leaves admit injective holomorphic immersions into complex normed spaces, and
concrete `[Nontrivial]` witnesses on `ℂ × ℂ` and `ℍ × ℂ`.

## Main declarations

- **Cauchy--Schwarz and kernel characterization**:
  `TauCeti.SmoothTwoForm.sq_eval₂_le_mul_eval₂_J`,
  `TauCeti.SmoothTwoForm.sq_eval₂_J_le_mul_eval₂_J`,
  `TauCeti.SmoothTwoForm.mem_ker_bilinFormAt_iff_eval₂_J_eq_zero`,
  `TauCeti.SmoothTwoForm.J_mem_ker_bilinFormAt`,
  `TauCeti.SmoothTwoForm.J_mem_ker_bilinFormAt_iff`,
  `TauCeti.SmoothTwoForm.mfderiv_mem_ker_bilinFormAt_of_mpullback_eval₂_eq_zero`,
  `TauCeti.SmoothTwoForm.mfderiv_mem_ker_bilinFormAt_iff_mpullback_eval₂_eq_zero`.
- **Characteristic foliation**:
  `TauCeti.SmoothTwoForm.mem_characteristicFoliation_iff_eval₂_J_eq_zero`.
- **Stokes vanishing and horizontality on compact Riemann surfaces**:
  `TauCeti.SmoothTwoForm.eval_basis_nonneg_of_isSemipositive`,
  `TauCeti.SmoothTwoForm.eval_complexBasis_nonneg_of_isSemipositive`,
  `TauCeti.SmoothTwoForm.exists_pos_eval_basis_of_isSemipositive_of_ne_zero`,
  `TauCeti.SmoothTwoForm.eq_zero_of_isSemipositive_of_exact`,
  `TauCeti.SmoothTwoForm.mpullback_eq_zero_of_isSemipositive_of_exact`,
  `TauCeti.SmoothTwoForm.isHorizontalMap_characteristicFoliation_of_exact`.
- **Leaf factorization and non-existence of compact complex curves**:
  `TauCeti.SmoothTwoForm.range_subset_leaf_of_exact`,
  `TauCeti.SmoothTwoForm.exists_holomorphic_factor_of_integralManifold`,
  `TauCeti.SmoothTwoForm.eq_const_of_leaf_manifold_holomorphic_normedSpace`,
  `TauCeti.SmoothTwoForm.eq_const_of_leaf_holomorphic_normedSpace`,
  `TauCeti.SmoothTwoForm.not_isCompact_isComplexCurveSubmanifold_of_leaf_manifold`,
  `TauCeti.SmoothTwoForm.not_isCompact_isComplexCurveSubmanifold`.
- **Concrete witnesses on `ℂ × ℂ` and `ℍ × ℂ`**:
  `Complex.SemipositiveFoliation.prodComplexTransverseNormSq`,
  `Complex.SemipositiveFoliation.prodComplexTransverseSemipositiveForm`,
  `Complex.SemipositiveFoliation.isSemipositive_prodComplexTransverseSemipositiveForm`,
  `Complex.SemipositiveFoliation.finrank_ker_prodComplexTransverseSemipositiveForm`,
  `Complex.SemipositiveFoliation.leaf_prodComplexTransverseSemipositiveForm`,
  `Complex.SemipositiveFoliation.not_isCompact_isComplexCurveSubmanifold_prodComplex`,
  `Complex.SemipositiveFoliation.upperHalfProdComplex`,
  `Complex.SemipositiveFoliation.upperHalfProdTransverseSemipositiveForm`,
  `Complex.SemipositiveFoliation.isSemipositive_upperHalfProdTransverseSemipositiveForm`,
  `Complex.SemipositiveFoliation.not_isCompact_isComplexCurveSubmanifold_upperHalfProdComplex`.

## References

* Sima Verbitsky, *Curves on Oeljeklaus-Toma Manifolds*, arXiv:1111.3828 (2011) (source licensed
  under CC BY 3.0).
-/

public section

noncomputable section

open Filter Function Module Set Topology
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti.SmoothTwoForm

/-! ### 1. Cauchy--Schwarz and Kernel Characterization of Semipositive `(1, 1)`-Forms -/

section CauchySchwarzAndKernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

private lemma quad_nonneg_sq_le {a b c : ℝ} (ha : 0 ≤ a)
    (h : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * b * t + c) : b ^ 2 ≤ a * c := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb : b = 0 := by
      by_contra hb
      have h1 := h (-(c + 1) / (2 * b))
      have h2 : 0 * (-(c + 1) / (2 * b)) ^ 2 + 2 * b * (-(c + 1) / (2 * b)) + c = -1 := by
        field_simp
        ring
      linarith
    rw [hb]
    norm_num
  · have h1 := h (-b / a)
    have h2 : a * (-b / a) ^ 2 + 2 * b * (-b / a) + c = (a * c - b ^ 2) / a := by
      field_simp
      ring
    rw [h2, div_nonneg_iff] at h1
    rcases h1 with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith

/-- **Cauchy--Schwarz inequality for semipositive `(1, 1)`-forms.** For any semipositive
`(1, 1)`-form `σ` on `M`, `x : M`, and tangent vectors `u, v : TangentSpace 𝓘(ℝ, E) x`,
`(σ_x(u, v))^2 ≤ σ_x(u, J_M u) * σ_x(v, J_M v)`. -/
theorem sq_eval₂_le_mul_eval₂_J {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsSemipositive E)
    (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    (σ.eval₂ x u v) ^ 2 ≤
      σ.eval₂ x u (SmoothAlmostComplexStructure.ofComplexManifold E M x u) *
        σ.eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v) := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  refine quad_nonneg_sq_le (hσ.eval₂_nonneg x u) fun t ↦ ?_
  have hnonneg := hσ.eval₂_nonneg x (t • u - J x v)
  have hJsub : J x (t • u - J x v) = t • J x u + v := by
    change (J.toEndomorphism x) (t • u - J x v) = t • J x u + v
    rw [map_sub, map_smul]
    change t • J x u - J x (J x v) = t • J x u + v
    rw [J.apply_apply x v, sub_neg_eq_add]
  have hJvu : σ.eval₂ x (J x v) (J x u) = -σ.eval₂ x u v := by
    rw [invariant_iff.mp (isRealOneOne_iff.mp hσ.isRealOneOne) x v u,
      SmoothBundleForm.eval₂_swap σ x v u]
  have hJvv : σ.eval₂ x (J x v) v = -σ.eval₂ x v (J x v) :=
    SmoothBundleForm.eval₂_swap σ x (J x v) v
  rw [hJsub] at hnonneg
  simp only [← SmoothForm.bilinFormAt_apply, map_sub, map_add, map_smul,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hnonneg
  simp only [SmoothForm.bilinFormAt_apply] at hnonneg
  rw [hJvu, hJvv] at hnonneg
  simp only [sub_neg_eq_add] at hnonneg
  linarith

/-- **Hermitian Cauchy--Schwarz inequality** for semipositive `(1, 1)`-forms:
`(σ_x(u, J_M v))^2 ≤ σ_x(u, J_M u) * σ_x(v, J_M v)`. -/
theorem sq_eval₂_J_le_mul_eval₂_J {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsSemipositive E)
    (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    (σ.eval₂ x u (SmoothAlmostComplexStructure.ofComplexManifold E M x v)) ^ 2 ≤
      σ.eval₂ x u (SmoothAlmostComplexStructure.ofComplexManifold E M x u) *
        σ.eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v) := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have hcs := sq_eval₂_le_mul_eval₂_J hσ x u (J x v)
  have hJJv : J x (J x v) = -v := J.apply_apply x v
  have hdiag : σ.eval₂ x (J x v) (J x (J x v)) = σ.eval₂ x v (J x v) := by
    rw [hJJv, SmoothBundleForm.eval₂_neg_right, SmoothBundleForm.eval₂_swap σ x (J x v) v,
      neg_neg]
  rwa [hdiag] at hcs

/-- **Kernel characterization of semipositive `(1, 1)`-forms:** a tangent vector `u` at `x` lies
in `ker σ_x` if and only if `σ_x(u, J_M u) = 0`. -/
theorem mem_ker_bilinFormAt_iff_eval₂_J_eq_zero {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsSemipositive E) (x : M) (u : TangentSpace 𝓘(ℝ, E) x) :
    u ∈ LinearMap.ker (σ.bilinFormAt x) ↔
      σ.eval₂ x u (SmoothAlmostComplexStructure.ofComplexManifold E M x u) = 0 := by
  rw [LinearMap.mem_ker]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [SmoothForm.bilinFormAt_apply] using
      congrArg (fun L : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] ℝ ↦
        L (SmoothAlmostComplexStructure.ofComplexManifold E M x u)) h
  · ext v
    rw [SmoothForm.bilinFormAt_apply, LinearMap.zero_apply]
    have hcs := sq_eval₂_le_mul_eval₂_J hσ x u v
    rw [h, zero_mul] at hcs
    exact sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))

/-- The kernel `ker σ_x` of a semipositive `(1, 1)`-form is invariant under `J_M`. -/
theorem J_mem_ker_bilinFormAt {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsSemipositive E)
    (x : M) {u : TangentSpace 𝓘(ℝ, E) x} (hu : u ∈ LinearMap.ker (σ.bilinFormAt x)) :
    SmoothAlmostComplexStructure.ofComplexManifold E M x u ∈ LinearMap.ker (σ.bilinFormAt x) := by
  rw [mem_ker_bilinFormAt_iff_eval₂_J_eq_zero hσ x] at hu ⊢
  rw [invariant_iff.mp (isRealOneOne_iff.mp hσ.isRealOneOne) x u]
  exact hu

/-- A tangent vector `J_M u` lies in `ker σ_x` if and only if `u` lies in `ker σ_x`. -/
theorem J_mem_ker_bilinFormAt_iff {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsSemipositive E)
    (x : M) (u : TangentSpace 𝓘(ℝ, E) x) :
    SmoothAlmostComplexStructure.ofComplexManifold E M x u ∈ LinearMap.ker (σ.bilinFormAt x) ↔
      u ∈ LinearMap.ker (σ.bilinFormAt x) := by
  refine ⟨fun h ↦ ?_, J_mem_ker_bilinFormAt hσ x⟩
  have hneg := J_mem_ker_bilinFormAt hσ x h
  rw [(SmoothAlmostComplexStructure.ofComplexManifold E M).apply_apply x u] at hneg
  exact (Submodule.neg_mem_iff _).mp hneg

/-- For a holomorphic map `f : N → M` and a semipositive `(1, 1)`-form `σ` on `M`, `df_x(v)` lies
in `ker σ_{f(x)}` if and only if `(f^* σ)_x(v, J_N v) = 0`. -/
theorem mfderiv_mem_ker_bilinFormAt_iff_mpullback_eval₂_eq_zero
    {E' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsSemipositive E)
    {f : N → M} (hf : ContMDiff 𝓘(ℂ, E') 𝓘(ℂ, E) ∞ f)
    {hfR : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ f}
    (x : N) (v : TangentSpace 𝓘(ℝ, E') x) :
    mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) f x v ∈ LinearMap.ker (σ.bilinFormAt (f x)) ↔
      (SmoothForm.mpullback f hfR σ).eval₂ x v
        (SmoothAlmostComplexStructure.ofComplexManifold E' N x v) = 0 := by
  rw [mem_ker_bilinFormAt_iff_eval₂_J_eq_zero hσ (f x)]
  have hJ := isPseudoholomorphic_ofComplexManifold_iff.mpr (hf.mdifferentiable (by simp))
  rw [← (isPseudoholomorphic_iff.mp hJ x).mfderiv_apply_commute v,
    SmoothForm.eval₂_mpullback f hfR σ x v]

/-- If `f : N → M` is holomorphic and `(f^* σ)_x(v, J_N v) = 0` for a semipositive `(1, 1)`-form
`σ`, then `df_x(v) ∈ ker σ_{f(x)}`. -/
theorem mfderiv_mem_ker_bilinFormAt_of_mpullback_eval₂_eq_zero
    {E' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsSemipositive E)
    {f : N → M} (hf : ContMDiff 𝓘(ℂ, E') 𝓘(ℂ, E) ∞ f)
    {hfR : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ f}
    {x : N} {v : TangentSpace 𝓘(ℝ, E') x}
    (h0 : (SmoothForm.mpullback f hfR σ).eval₂ x v
      (SmoothAlmostComplexStructure.ofComplexManifold E' N x v) = 0) :
    mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) f x v ∈ LinearMap.ker (σ.bilinFormAt (f x)) :=
  (mfderiv_mem_ker_bilinFormAt_iff_mpullback_eval₂_eq_zero hσ hf x v).mpr h0

end CauchySchwarzAndKernel

/-! ### 2. Characteristic Foliation of a Closed Constant-Rank Semipositive `(1, 1)`-Form -/

/-- On a complex manifold, membership in the characteristic foliation distribution of a closed
constant-rank semipositive `(1, 1)`-form is characterized by `σ_x(v, J_M v) = 0`. -/
theorem mem_characteristicFoliation_iff_eval₂_J_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {n : ℕ∞ω} [ENat.LEInfty n] [IsManifold 𝓘(ℝ, E) (n + 1) M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsSemipositive E) (hclosed : σ.IsClosed)
    {k : ℕ} (hk : ∀ x, Module.finrank ℝ (LinearMap.ker (σ.bilinFormAt x)) = k) (hn : 1 ≤ n)
    (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    v ∈ (σ.characteristicFoliation hclosed hk hn).distribution x ↔
      σ.eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v) = 0 := by
  have _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  rw [SmoothForm.characteristicFoliation_distribution,
    mem_ker_bilinFormAt_iff_eval₂_J_eq_zero hσ x v]

/-! ### 3. Stokes Vanishing for Exact Semipositive `(1, 1)`-Forms on Compact Riemann Surfaces -/

section RiemannSurfaceStokes

section PositivityOnCurve

variable {C : Type*} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ∞ C]

private lemma orientationAt_reindex_complex_eq (x : C) :
    ((complexManifoldOrientation ℂ C).reindex (finCongr (by simp))).orientationAt x =
      Complex.orientation := by
  rw [Manifold.Orientation.orientationAt_reindex,
    orientationAt_complexManifoldOrientation_eq_complexOrientation]
  exact reindex_complexOrientation_complex

private lemma eval_complex_basisOneI_eq (τ : SmoothTwoForm 𝓘(ℝ, ℂ) C) (x : C) :
    let b : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) x) := Complex.basisOneI
    let u₁ : TangentSpace 𝓘(ℝ, ℂ) x := (1 : ℂ)
    τ.val x b =
      τ.eval₂ x u₁ (SmoothAlmostComplexStructure.ofComplexManifold ℂ C x u₁) := by
  intro b u₁
  have heval := SmoothBundleForm.eval₂_apply τ x u₁
    (SmoothAlmostComplexStructure.ofComplexManifold ℂ C x u₁)
  have hJu₁ : SmoothAlmostComplexStructure.ofComplexManifold ℂ C x u₁ =
      (Complex.I : TangentSpace 𝓘(ℝ, ℂ) x) :=
    (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ) x (1 : ℂ)).trans
      (smul_eq_mul Complex.I 1 ▸ mul_one Complex.I)
  rw [heval, hJu₁]
  congr 1
  exact Complex.coe_basisOneI

private lemma eval₂_J_eq_normSq_mul_basisOneI {τ : SmoothTwoForm 𝓘(ℝ, ℂ) C}
    (_ : τ.IsRealOneOne ℂ) (x : C) (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    let b : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) x) := Complex.basisOneI
    let z : ℂ := v
    τ.eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold ℂ C x v) =
      (z.re ^ 2 + z.im ^ 2) * τ.val x b := by
  intro b z
  let J := SmoothAlmostComplexStructure.ofComplexManifold ℂ C
  let u₁ : TangentSpace 𝓘(ℝ, ℂ) x := (1 : ℂ)
  have hJu₁ : J x u₁ = (Complex.I : TangentSpace 𝓘(ℝ, ℂ) x) :=
    (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ) x (1 : ℂ)).trans
      (smul_eq_mul Complex.I 1 ▸ mul_one Complex.I)
  have hv : v = z.re • u₁ + z.im • J x u₁ := by
    rw [hJu₁]
    change z = z.re • (1 : ℂ) + z.im • Complex.I
    simp [Complex.re_add_im]
  have hJv : J x v = z.re • J x u₁ - z.im • u₁ := by
    have hlin : J x (z.re • u₁ + z.im • J x u₁) =
        z.re • J x u₁ + z.im • J x (J x u₁) := by
      change (J.toEndomorphism x) (z.re • u₁ + z.im • J x u₁) =
        z.re • (J.toEndomorphism x) u₁ + z.im • (J.toEndomorphism x) (J x u₁)
      rw [map_add, map_smul, map_smul]
    rw [hv, hlin, J.apply_apply x u₁, smul_neg, ← sub_eq_add_neg]
  have h1 : τ.eval₂ x u₁ u₁ = 0 := SmoothBundleForm.eval₂_self τ x u₁
  have h2 : τ.eval₂ x (J x u₁) (J x u₁) = 0 := SmoothBundleForm.eval₂_self τ x (J x u₁)
  have h3 : τ.eval₂ x (J x u₁) u₁ = -τ.eval₂ x u₁ (J x u₁) :=
    SmoothBundleForm.eval₂_swap τ x (J x u₁) u₁
  rw [hJv, hv]
  simp only [sub_eq_add_neg, SmoothBundleForm.eval₂_add_left, SmoothBundleForm.eval₂_add_right,
    SmoothBundleForm.eval₂_neg_right, SmoothBundleForm.eval₂_smul_left,
    SmoothBundleForm.eval₂_smul_right, h1, h2, h3, smul_eq_mul]
  rw [eval_complex_basisOneI_eq]
  ring

/-- On a `1`-dimensional complex manifold `C`, any semipositive `(1, 1)`-form evaluates
nonnegatively on every positively oriented real tangent basis `c` (indexed by `Fin 2`). -/
theorem eval_basis_nonneg_of_isSemipositive {τ : SmoothTwoForm 𝓘(ℝ, ℂ) C}
    (hτ : τ.IsSemipositive ℂ) (x : C)
    (c : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) x))
    (hc : c.orientation =
      ((complexManifoldOrientation ℂ C).reindex (finCongr (by simp))).orientationAt x) :
    0 ≤ τ.val x c := by
  let b : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) x) := Complex.basisOneI
  have hb_orient : b.orientation = c.orientation := by
    change Complex.orientation = c.orientation
    exact (orientationAt_reindex_complex_eq x).symm.trans hc.symm
  have hdet : 0 < b.det c := (Module.Basis.orientation_eq_iff_det_pos b c).mp hb_orient
  rw [ContinuousAlternatingMap.apply_eq_det_mul (τ.val x) b, eval_complex_basisOneI_eq]
  exact mul_nonneg hdet.le (hτ.eval₂_nonneg x ((1 : ℂ) : TangentSpace 𝓘(ℝ, ℂ) x))

/-- On a `1`-dimensional complex manifold `C`, any semipositive `(1, 1)`-form evaluates
nonnegatively on every positively oriented real tangent basis `c` indexed by
`Fin (2 * Module.finrank ℂ ℂ)`. -/
theorem eval_complexBasis_nonneg_of_isSemipositive {τ : SmoothTwoForm 𝓘(ℝ, ℂ) C}
    (hτ : τ.IsSemipositive ℂ) (x : C)
    (c : Module.Basis (Fin (2 * Module.finrank ℂ ℂ)) ℝ (TangentSpace 𝓘(ℝ, ℂ) x))
    (hc : c.orientation = (complexManifoldOrientation ℂ C).orientationAt x) :
    0 ≤ τ.val x (c ∘ (finCongr (by simp : 2 * Module.finrank ℂ ℂ = 2)).symm) := by
  let eIdx : Fin (2 * Module.finrank ℂ ℂ) ≃ Fin 2 := finCongr (by simp)
  let c2 : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) x) := c.reindex eIdx
  have hc2 : c2.orientation =
      ((complexManifoldOrientation ℂ C).reindex (finCongr (by simp))).orientationAt x := by
    rw [Module.Basis.orientation_reindex, hc, Manifold.Orientation.orientationAt_reindex]
  have hnn := eval_basis_nonneg_of_isSemipositive hτ x c2 hc2
  have hcoe : (c2 : Fin 2 → TangentSpace 𝓘(ℝ, ℂ) x) =
      c ∘ (finCongr (by simp : 2 * Module.finrank ℂ ℂ = 2)).symm :=
    Module.Basis.coe_reindex c eIdx
  rwa [hcoe] at hnn

/-- A nonzero semipositive `(1, 1)`-form on a `1`-dimensional complex manifold is strictly
positive on a positively oriented real basis at some point. -/
theorem exists_pos_eval_basis_of_isSemipositive_of_ne_zero {τ : SmoothTwoForm 𝓘(ℝ, ℂ) C}
    (hτ : τ.IsSemipositive ℂ) (hne : τ ≠ 0) :
    ∃ (x₀ : C) (c₀ : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) x₀)),
      c₀.orientation =
        ((complexManifoldOrientation ℂ C).reindex (finCongr (by simp))).orientationAt x₀ ∧
        0 < τ.val x₀ c₀ := by
  have hex : ∃ x₀ : C,
      τ.val x₀ (Complex.basisOneI : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) x₀)) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    refine hτ.isRealOneOne.eq_zero_of_forall_eval₂_J_eq_zero fun x v ↦ ?_
    rw [eval₂_J_eq_normSq_mul_basisOneI hτ.isRealOneOne x v]
    change ((v : ℂ).re ^ 2 + (v : ℂ).im ^ 2) * τ.val x Complex.basisOneI = 0
    rw [hall x, mul_zero]
  obtain ⟨x₀, hx₀⟩ := hex
  let c₀ : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) x₀) := Complex.basisOneI
  have hc₀ : c₀.orientation =
      ((complexManifoldOrientation ℂ C).reindex (finCongr (by simp))).orientationAt x₀ := by
    change Complex.orientation = _
    exact (orientationAt_reindex_complex_eq x₀).symm
  have hge : 0 ≤ τ.val x₀ c₀ := by
    rw [eval_complex_basisOneI_eq]
    exact hτ.eval₂_nonneg x₀ ((1 : ℂ) : TangentSpace 𝓘(ℝ, ℂ) x₀)
  exact ⟨x₀, c₀, hc₀, lt_of_le_of_ne hge (Ne.symm hx₀)⟩

end PositivityOnCurve

section CompactCurveVanishing

variable {C : Type*} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ∞ C]
  [T2Space C] [CompactSpace C]

/-- **Stokes vanishing for exact semipositive `(1, 1)`-forms on compact Riemann surfaces.**
Every exact semipositive `(1, 1)`-form on a compact Hausdorff `1`-dimensional complex manifold
vanishes identically. -/
theorem eq_zero_of_isSemipositive_of_exact {τ : SmoothTwoForm 𝓘(ℝ, ℂ) C}
    (hτ : τ.IsSemipositive ℂ) {η : SmoothForm 𝓘(ℝ, ℂ) C ℝ 1}
    (hη : mextDerivₗ 𝓘(ℝ, ℂ) 1 η = τ) : τ = 0 := by
  by_contra hne
  obtain ⟨x₀, c₀, hc₀, hpos₀⟩ := exists_pos_eval_basis_of_isSemipositive_of_ne_zero hτ hne
  let o : Manifold.Orientation 𝓘(ℝ, ℂ) C (Fin 2) :=
    (complexManifoldOrientation ℂ C).reindex (finCongr (by simp))
  have hzero : integralTopForm o τ.val = 0 := by
    have hη_smooth : IsSmoothForm 𝓘(ℝ, ℂ) 1 η.val := η.isSmoothForm.of_le (by simp)
    have hη_cpt : IsCompact (_root_.tsupport (α := ℂ [⋀^Fin 1]→L[ℝ] ℝ) η.val) :=
      (isClosed_tsupport _).isCompact
    have hstokes := integralTopForm_mextDeriv_eq_zero (I := 𝓘(ℝ, ℂ)) (M := C) o hη_smooth hη_cpt
    have hmext : TauCeti.mextDeriv η.val = τ.val := by
      have h1 := congrArg (fun φ : SmoothTwoForm 𝓘(ℝ, ℂ) C ↦ φ.val) hη
      rwa [mextDerivₗ_apply] at h1
    rwa [hmext] at hstokes
  have hpos : 0 < integralTopForm o τ.val :=
    integralTopForm_pos o (τ.isSmoothForm.of_le bot_le) (isClosed_tsupport _).isCompact
      (eval_basis_nonneg_of_isSemipositive hτ) ⟨x₀, c₀, hc₀, hpos₀⟩
  exact lt_irrefl 0 (hzero ▸ hpos)

/-- Pulling back an exact semipositive `(1, 1)`-form along any holomorphic map from a compact
Hausdorff Riemann surface yields zero. -/
theorem mpullback_eq_zero_of_isSemipositive_of_exact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsSemipositive E)
    {η : SmoothForm 𝓘(ℝ, E) M ℝ 1} (hη : mextDerivₗ 𝓘(ℝ, E) 1 η = σ)
    {f : C → M} (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ∞ f)
    (hfR : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f) :
    SmoothForm.mpullback f hfR σ = 0 := by
  have hpb_semi : SmoothTwoForm.IsSemipositive ℂ (SmoothForm.mpullback f hfR σ) :=
    hσ.mpullback_of_holomorphic hf
  have hpb_exact : mextDerivₗ 𝓘(ℝ, ℂ) 1 (SmoothForm.mpullback f hfR η) =
      SmoothForm.mpullback f hfR σ := by
    rw [SmoothForm.mextDerivₗ_mpullback, hη]
  exact eq_zero_of_isSemipositive_of_exact hpb_semi hpb_exact

/-- Any holomorphic map from a compact Hausdorff Riemann surface into a complex manifold carrying
an exact closed constant-rank semipositive `(1, 1)`-form is horizontal for its characteristic
foliation. -/
theorem isHorizontalMap_characteristicFoliation_of_exact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {n : ℕ∞ω} [ENat.LEInfty n] [IsManifold 𝓘(ℝ, E) (n + 1) M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsSemipositive E) (hclosed : σ.IsClosed)
    {k : ℕ} (hk : ∀ x, Module.finrank ℝ (LinearMap.ker (σ.bilinFormAt x)) = k) (hn : 1 ≤ n)
    {η : SmoothForm 𝓘(ℝ, E) M ℝ 1} (hη : mextDerivₗ 𝓘(ℝ, E) 1 η = σ)
    {f : C → M} (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ∞ f) :
    TauCeti.IsHorizontalMap 𝓘(ℝ, ℂ) (σ.characteristicFoliation hclosed hk hn).distribution f := by
  have hfR : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f := by
    simpa only [modelWithCornersSelf_restrictScalars] using (hf.restrictScalars ℝ)
  have hpb_zero : SmoothForm.mpullback f hfR σ = 0 :=
    mpullback_eq_zero_of_isSemipositive_of_exact hσ hη hf hfR
  rw [TauCeti.isHorizontalMap_iff]
  intro x v
  rw [SmoothForm.characteristicFoliation_distribution]
  refine mfderiv_mem_ker_bilinFormAt_of_mpullback_eval₂_eq_zero hσ hf (hfR := hfR) ?_
  rw [hpb_zero]
  simp [SmoothBundleForm.eval₂_apply]

end CompactCurveVanishing

end RiemannSurfaceStokes

/-! ### 4. Holomorphic Leaf Factorization and Non-Existence of Compact Complex Curves -/

section LeafFactorizationAndNonExistence

private lemma mdifferentiable_of_comp_holomorphic_immersion
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    {N' : Type*} [TopologicalSpace N'] [ChartedSpace E' N'] [IsManifold 𝓘(ℂ, E') ∞ N']
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {ι : N → M} (hι : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ ι)
    (hι_inj : ∀ y, Function.Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι y))
    {h : N' → N} (hhR : MDifferentiable 𝓘(ℝ, E') 𝓘(ℝ, F) h)
    (hcomp : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) (ι ∘ h)) :
    MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, F) h := by
  rw [← isPseudoholomorphic_ofComplexManifold_iff, isPseudoholomorphic_iff]
  intro x
  refine isPseudoholomorphicAt_iff_mfderiv.mpr ⟨hhR x, fun v ↦ ?_⟩
  apply hι_inj (h x)
  have hιR : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) ι (h x) := by
    have h1 : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι := by
      simpa only [modelWithCornersSelf_restrictScalars] using (hι.restrictScalars ℝ)
    exact h1.mdifferentiableAt (by simp)
  have hJι := isPseudoholomorphic_iff.mp
    (isPseudoholomorphic_ofComplexManifold_iff.mpr (hι.mdifferentiable (by simp))) (h x)
  have hJcomp := isPseudoholomorphic_iff.mp
    (isPseudoholomorphic_ofComplexManifold_iff.mpr hcomp) x
  have hcomp_v : mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) (ι ∘ h) x v =
      mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι (h x) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, F) h x v) :=
    DFunLike.congr_fun (mfderiv_comp x hιR (hhR x)) v
  have h1 : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι (h x)
      (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, F) h x
        (SmoothAlmostComplexStructure.ofComplexManifold E' N' x v)) =
      mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) (ι ∘ h) x
        (SmoothAlmostComplexStructure.ofComplexManifold E' N' x v) :=
    (DFunLike.congr_fun (mfderiv_comp x hιR (hhR x))
      (SmoothAlmostComplexStructure.ofComplexManifold E' N' x v)).symm
  have h2 : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι (h x)
      (SmoothAlmostComplexStructure.ofComplexManifold F N (h x)
        (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, F) h x v)) =
      mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) (ι ∘ h) x
        (SmoothAlmostComplexStructure.ofComplexManifold E' N' x v) := by
    rw [hJι.mfderiv_apply_commute, ← hcomp_v]
    exact (hJcomp.mfderiv_apply_commute v).symm
  exact h1.trans h2.symm

/-- **Leaf containment for holomorphic maps from compact connected Riemann surfaces.**
If `C` is a compact connected Hausdorff Riemann surface and `f : C → M` is holomorphic into a
complex manifold carrying an exact closed constant-rank semipositive `(1, 1)`-form `σ`, then
`Set.range f` is contained in a single leaf of `σ.characteristicFoliation`. -/
theorem range_subset_leaf_of_exact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {n : ℕ∞ω} [ENat.LEInfty n] [IsManifold 𝓘(ℝ, E) (n + 1) M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsSemipositive E) (hclosed : σ.IsClosed)
    {k : ℕ} (hk : ∀ x, Module.finrank ℝ (LinearMap.ker (σ.bilinFormAt x)) = k) (hn : 1 ≤ n)
    {η : SmoothForm 𝓘(ℝ, E) M ℝ 1} (hη : mextDerivₗ 𝓘(ℝ, E) 1 η = σ)
    {C : Type*} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ∞ C]
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    {f : C → M} (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ∞ f) (x₀ : C) :
    Set.range f ⊆ (σ.characteristicFoliation hclosed hk hn).leaf (f x₀) := by
  have hhor := isHorizontalMap_characteristicFoliation_of_exact hσ hclosed hk hn hη hf
  have hfR : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 f := by
    have hinf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f := by
      simpa only [modelWithCornersSelf_restrictScalars] using (hf.restrictScalars ℝ)
    exact hinf.of_le (by simp)
  have _ : IsManifold 𝓘(ℝ, ℂ) 1 C := IsManifold.of_le (n := ∞) (by simp)
  exact TauCeti.Foliation.range_subset_leaf_of_isHorizontalMap
    (σ.characteristicFoliation hclosed hk hn) hhor hfR x₀

/-- **Holomorphic factorization through an injective holomorphic integral manifold.**
If `ι : N → M` is an injective holomorphic integral immersion of `σ.characteristicFoliation` with
`N` second countable, and `f : C → M` is a holomorphic map whose range lies in `Set.range ι`, then
`f` factors holomorphically through `ι`. -/
theorem exists_holomorphic_factor_of_integralManifold
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {n : ℕ∞ω} [ENat.LEInfty n] [IsManifold 𝓘(ℝ, E) (n + 1) M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hclosed : σ.IsClosed)
    {k : ℕ} (hk : ∀ x, Module.finrank ℝ (LinearMap.ker (σ.bilinFormAt x)) = k) (hn : 1 ≤ n)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]
    [SecondCountableTopology N]
    {ι : N → M} (hinj : Function.Injective ι) (hι : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ ι)
    (hint : IsIntegralManifold 𝓘(ℝ, F) ∞
      (σ.characteristicFoliation hclosed hk hn).distribution ι)
    {C : Type*} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ∞ C]
    {f : C → M} (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ∞ f) (hrange : Set.range f ⊆ Set.range ι) :
    ∃ h : C → N, MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, F) h ∧
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, F) ∞ h ∧ ι ∘ h = f := by
  have _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have _ : FiniteDimensional ℝ F := .trans ℝ ℂ F
  have _ : IsManifold 𝓘(ℝ, E) (((⊤ : ℕ∞) : ℕ∞ω) + 1) M :=
    ‹IsManifold 𝓘(ℂ, E) ∞ M›.restrictScalars_of_ne_zero _ (by simp)
  have hfR : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ((⊤ : ℕ∞) : ℕ∞ω) f := by
    have hinf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f := by
      simpa only [modelWithCornersSelf_restrictScalars] using (hf.restrictScalars ℝ)
    exact hinf.of_le (by simp)
  have hDeq : (σ.characteristicFoliation hclosed hk hn).distribution =
      fun x ↦ LinearMap.ker (σ.bilinFormAt x) :=
    funext (SmoothForm.characteristicFoliation_distribution σ hclosed hk hn)
  let hmr : ((⊤ : ℕ∞) : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) := by simp
  have hinv' :
      let _ : IsManifold 𝓘(ℝ, E) 1 M :=
        .of_le ((show (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) + 1 from le_add_self).trans hmr)
      IsInvolutiveDistribution 𝓘(ℝ, E)
        (σ.characteristicFoliation hclosed hk hn).distribution := by
    convert (σ.characteristicFoliation hclosed hk hn).isInvolutiveDistribution
  have hD' :
      let _ : IsManifold 𝓘(ℝ, E) 1 M :=
        .of_le ((show (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) + 1 from le_add_self).trans hmr)
      IsContMDiffDistribution 𝓘(ℝ, E) (⊤ : ℕ∞) k
        (σ.characteristicFoliation hclosed hk hn).distribution := by
    rw [hDeq]
    convert (σ : SmoothForm 𝓘(ℝ, E) M ℝ 2).isContMDiffDistribution_ker_bilinFormAt
      (n := ((⊤ : ℕ∞) : ℕ∞ω)) hk
  obtain ⟨h, hhR, hcomp⟩ := hint.exists_contMDiff_factor (m := (⊤ : ℕ∞)) (r := ∞) le_top hinj
    hmr hinv' hD' le_rfl hfR hrange
  have hh_md : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, F) h := by
    refine mdifferentiable_of_comp_holomorphic_immersion hι
      (fun y ↦ hint.isImmersion.mfderiv_injective (by simp) y)
      (hhR.mdifferentiable (by simp)) ?_
    rw [hcomp]
    exact hf.mdifferentiable (by simp)
  have _ : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  exact ⟨h, hh_md, hh_md.contMDiff, hcomp⟩

/-- **Constancy of holomorphic maps from compact connected Riemann surfaces (manifold leaf
version).** If `C` is a compact connected Hausdorff Riemann surface, `f : C → M` is holomorphic,
`σ` is semipositive and exact, and the leaf through `f x₀` admits an injective holomorphic integral
immersion `ι : N → M` together with an injective holomorphic map `ψ : N → F` into a complex normed
space `F`, then `f` is constant. -/
theorem eq_const_of_leaf_manifold_holomorphic_normedSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {n : ℕ∞ω} [ENat.LEInfty n] [IsManifold 𝓘(ℝ, E) (n + 1) M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsSemipositive E) (hclosed : σ.IsClosed)
    {k : ℕ} (hk : ∀ x, Module.finrank ℝ (LinearMap.ker (σ.bilinFormAt x)) = k) (hn : 1 ≤ n)
    {η : SmoothForm 𝓘(ℝ, E) M ℝ 1} (hη : mextDerivₗ 𝓘(ℝ, E) 1 η = σ)
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
    {N : Type*} [TopologicalSpace N] [ChartedSpace F' N] [IsManifold 𝓘(ℂ, F') ∞ N]
    [SecondCountableTopology N]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {C : Type*} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ∞ C]
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    {f : C → M} (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ∞ f) (x₀ : C)
    {ι : N → M} (hinj : Function.Injective ι) (hι : ContMDiff 𝓘(ℂ, F') 𝓘(ℂ, E) ∞ ι)
    (hint : IsIntegralManifold 𝓘(ℝ, F') ∞
      (σ.characteristicFoliation hclosed hk hn).distribution ι)
    (hleaf : (σ.characteristicFoliation hclosed hk hn).leaf (f x₀) ⊆ Set.range ι)
    {ψ : N → F} (hψ_inj : Function.Injective ψ) (hψ : MDifferentiable 𝓘(ℂ, F') 𝓘(ℂ, F) ψ) :
    ∃ y₀ : M, ∀ x : C, f x = y₀ := by
  have _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have hsub := (range_subset_leaf_of_exact hσ hclosed hk hn hη hf x₀).trans hleaf
  obtain ⟨h, hh_md, _, hcomp⟩ :=
    exists_holomorphic_factor_of_integralManifold hclosed hk hn hinj hι hint hf hsub
  have hconst : ∀ x : C, (ψ ∘ h) x = (ψ ∘ h) x₀ := fun x ↦
    (hψ.comp hh_md).apply_eq_of_compactSpace x x₀
  refine ⟨f x₀, fun x ↦ ?_⟩
  have hhx : h x = h x₀ := hψ_inj (hconst x)
  rw [← hcomp, Function.comp_apply, hhx]
  rfl

/-- **Constancy of holomorphic maps from compact connected Riemann surfaces.** If `F` is a
finite-dimensional complex normed space (such as `Fin t → ℂ` or `ℂ`) and every leaf of
`σ.characteristicFoliation` admits an injective holomorphic integral immersion from `F`, then every
holomorphic map `f : C → M` from a compact connected Hausdorff Riemann surface `C` is constant. -/
theorem eq_const_of_leaf_holomorphic_normedSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {n : ℕ∞ω} [ENat.LEInfty n] [IsManifold 𝓘(ℝ, E) (n + 1) M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsSemipositive E) (hclosed : σ.IsClosed)
    {k : ℕ} (hk : ∀ x, Module.finrank ℝ (LinearMap.ker (σ.bilinFormAt x)) = k) (hn : 1 ≤ n)
    {η : SmoothForm 𝓘(ℝ, E) M ℝ 1} (hη : mextDerivₗ 𝓘(ℝ, E) 1 η = σ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (hleaf : ∀ y : M, ∃ ι : F → M, Function.Injective ι ∧ ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ ι ∧
      IsIntegralManifold 𝓘(ℝ, F) ∞ (σ.characteristicFoliation hclosed hk hn).distribution ι ∧
      (σ.characteristicFoliation hclosed hk hn).leaf y ⊆ Set.range ι)
    {C : Type*} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ∞ C]
    [T2Space C] [CompactSpace C] [hconn : ConnectedSpace C]
    {f : C → M} (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ∞ f) :
    ∃ y₀ : M, ∀ x : C, f x = y₀ := by
  obtain ⟨x₀⟩ := hconn.toNonempty
  obtain ⟨ι, hinj, hι, hint, hsub⟩ := hleaf (f x₀)
  exact eq_const_of_leaf_manifold_holomorphic_normedSpace hσ hclosed hk hn hη hf x₀ hinj hι
    hint hsub Function.injective_id mdifferentiable_id

/-- **Non-existence of compact complex curves (manifold leaf version).**
On a Hausdorff complex manifold `M` carrying an exact closed constant-rank semipositive
`(1, 1)`-form `σ` whose leaves admit injective holomorphic integral immersions into complex
manifolds admitting injective holomorphic maps into complex normed spaces, no subset `C ⊆ M` can
satisfy both `Complex.IsComplexCurveSubmanifold 𝓘(ℂ, E) C` and `IsCompact C`. -/
theorem not_isCompact_isComplexCurveSubmanifold_of_leaf_manifold
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {n : ℕ∞ω} [ENat.LEInfty n] [IsManifold 𝓘(ℝ, E) (n + 1) M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsSemipositive E) (hclosed : σ.IsClosed)
    {k : ℕ} (hk : ∀ x, Module.finrank ℝ (LinearMap.ker (σ.bilinFormAt x)) = k) (hn : 1 ≤ n)
    {η : SmoothForm 𝓘(ℝ, E) M ℝ 1} (hη : mextDerivₗ 𝓘(ℝ, E) 1 η = σ)
    (F' : Type*) [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (hleaf : ∀ y : M, ∃ (N : Type*) (_ : TopologicalSpace N) (_ : ChartedSpace F' N)
      (_ : IsManifold 𝓘(ℂ, F') ∞ N) (_ : SecondCountableTopology N)
      (ι : N → M) (ψ : N → F),
      Function.Injective ι ∧ ContMDiff 𝓘(ℂ, F') 𝓘(ℂ, E) ∞ ι ∧
      IsIntegralManifold 𝓘(ℝ, F') ∞ (σ.characteristicFoliation hclosed hk hn).distribution ι ∧
      (σ.characteristicFoliation hclosed hk hn).leaf y ⊆ Set.range ι ∧
      Function.Injective ψ ∧ MDifferentiable 𝓘(ℂ, F') 𝓘(ℂ, F) ψ)
    {C : Set M} (hC : Complex.IsComplexCurveSubmanifold 𝓘(ℂ, E) C) (hcpt : IsCompact C) :
    False := by
  have _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have _ : FiniteDimensional ℝ F' := .trans ℝ ℂ F'
  have _ : IsManifold 𝓘(ℂ, E) ω M := ‹IsManifold 𝓘(ℂ, E) ∞ M›.of_ne_zero ω (by simp)
  obtain ⟨m, e, hM⟩ := hC
  obtain ⟨cs, hman, hval⟩ := hM.exists_isManifold
  let _ : ChartedSpace (Fin 1 → ℂ) C := cs
  let _ : IsManifold 𝓘(ℂ, Fin 1 → ℂ) ω C := hman
  have _ : IsManifold 𝓘(ℂ, Fin 1 → ℂ) ∞ C := IsManifold.of_le le_top
  obtain ⟨p₀, hp₀⟩ := hM.nonempty
  let x₀ : C := ⟨p₀, hp₀⟩
  let _ : LocallyConnectedSpace C := ChartedSpace.locallyConnectedSpace (Fin 1 → ℂ) C
  let U : TopologicalSpace.Opens C := ⟨connectedComponent x₀, isOpen_connectedComponent⟩
  have _ : CompactSpace C := isCompact_iff_compactSpace.mp hcpt
  have hU_cpt : IsCompact (connectedComponent x₀) := isClosed_connectedComponent.isCompact
  have _ : CompactSpace U := isCompact_iff_compactSpace.mp hU_cpt
  have _ : ConnectedSpace U := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have hval_inf : ContMDiff 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, E) ∞ (Subtype.val : C → M) :=
    hval.of_le le_top
  have hinc_inf : ContMDiff 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ) ∞ (Subtype.val : U → C) :=
    contMDiff_subtypeVal.of_le le_top
  let Φ : (Fin 1 → ℂ) ≃ₘ^∞⟮𝓘(ℂ, Fin 1 → ℂ), 𝓘(ℂ, ℂ)⟯ ℂ :=
    (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).toDiffeomorph
  let _ : ChartedSpace ℂ U := Φ.toHomeomorph.chartedSpaceComp U
  have _ : IsManifold 𝓘(ℂ, ℂ) ∞ U := Φ.isManifold_chartedSpaceComp U
  let fU : U → M := fun y ↦ (y : M)
  have hfU : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ∞ fU :=
    (Φ.contMDiff_chartedSpaceComp_left_iff (M := U)).mpr (hval_inf.comp hinc_inf)
  let y₀ : U := ⟨x₀, mem_connectedComponent⟩
  obtain ⟨N, _, _, _, _, ι, ψ, hinj, hι, hint, hsub, hψ_inj, hψ⟩ := hleaf (fU y₀)
  obtain ⟨z₀, hz₀⟩ := eq_const_of_leaf_manifold_holomorphic_normedSpace hσ hclosed hk hn hη hfU y₀
    hinj hι hint hsub hψ_inj hψ
  have hfU_inj : Function.Injective fU := Subtype.val_injective.comp Subtype.val_injective
  have huniv : ({y₀} : Set U) = Set.univ := by
    ext y
    refine ⟨fun _ ↦ Set.mem_univ y, fun _ ↦ ?_⟩
    exact Set.mem_singleton_iff.mpr (hfU_inj ((hz₀ y).trans (hz₀ y₀).symm))
  have hopen_sing : IsOpen ({y₀} : Set U) := huniv ▸ isOpen_univ
  have hpre : IsOpen ((extChartAt 𝓘(ℂ, ℂ) y₀).target ∩
      (extChartAt 𝓘(ℂ, ℂ) y₀).symm ⁻¹' ({y₀} : Set U)) :=
    (continuousOn_extChartAt_symm y₀).isOpen_inter_preimage
      (isOpen_extChartAt_target y₀) hopen_sing
  have hsing_C : ({extChartAt 𝓘(ℂ, ℂ) y₀ y₀} : Set ℂ) =
      (extChartAt 𝓘(ℂ, ℂ) y₀).target ∩
        (extChartAt 𝓘(ℂ, ℂ) y₀).symm ⁻¹' ({y₀} : Set U) := by
    ext z
    refine ⟨fun hz ↦ ?_, fun ⟨hzT, hz⟩ ↦ ?_⟩
    · rw [Set.mem_singleton_iff.mp hz]
      exact ⟨mem_extChartAt_target y₀, by simp⟩
    · have h1 := (extChartAt 𝓘(ℂ, ℂ) y₀).right_inv hzT
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hz
      rw [hz] at h1
      exact Set.mem_singleton_iff.mpr h1.symm
  exact not_isOpen_singleton (extChartAt 𝓘(ℂ, ℂ) y₀ y₀) (hsing_C ▸ hpre)

/-- **Non-existence of compact complex curves.** On a Hausdorff complex manifold `M` carrying an
exact closed constant-rank semipositive `(1, 1)`-form `σ` whose leaves admit injective holomorphic
integral immersions from a finite-dimensional complex normed space `F` (such as `Fin t → ℂ` or
`ℂ`), no subset `C ⊆ M` can satisfy both `Complex.IsComplexCurveSubmanifold 𝓘(ℂ, E) C` and
`IsCompact C`. -/
theorem not_isCompact_isComplexCurveSubmanifold
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {n : ℕ∞ω} [ENat.LEInfty n] [IsManifold 𝓘(ℝ, E) (n + 1) M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsSemipositive E) (hclosed : σ.IsClosed)
    {k : ℕ} (hk : ∀ x, Module.finrank ℝ (LinearMap.ker (σ.bilinFormAt x)) = k) (hn : 1 ≤ n)
    {η : SmoothForm 𝓘(ℝ, E) M ℝ 1} (hη : mextDerivₗ 𝓘(ℝ, E) 1 η = σ)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (hleaf : ∀ y : M, ∃ ι : F → M, Function.Injective ι ∧ ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ ι ∧
      IsIntegralManifold 𝓘(ℝ, F) ∞ (σ.characteristicFoliation hclosed hk hn).distribution ι ∧
      (σ.characteristicFoliation hclosed hk hn).leaf y ⊆ Set.range ι)
    {C : Set M} (hC : Complex.IsComplexCurveSubmanifold 𝓘(ℂ, E) C) (hcpt : IsCompact C) :
    False := by
  have _ : FiniteDimensional ℝ F := .trans ℝ ℂ F
  refine not_isCompact_isComplexCurveSubmanifold_of_leaf_manifold hσ hclosed hk hn hη F F
    (fun y ↦ ?_) hC hcpt
  obtain ⟨ι, hinj, hι, hint, hsub⟩ := hleaf y
  exact ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, ι, id, hinj, hι, hint,
    hsub, Function.injective_id, mdifferentiable_id⟩

end LeafFactorizationAndNonExistence

end TauCeti.SmoothTwoForm

/-! ### 5. Concrete `[Nontrivial]` Witnesses on `ℂ × ℂ` and `ℍ × ℂ` -/

namespace Complex.SemipositiveFoliation

open TauCeti

section Witnesses

private lemma isImmersion_prodMk_right_model (a : ℂ) :
    Manifold.IsImmersion 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (fun w : ℂ ↦ (a, w)) := by
  have h₀ : Manifold.IsImmersionOfComplement ℂ 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun w : ℂ ↦ (w, (0 : ℂ))) :=
    fun w ↦ Manifold.IsImmersionAtOfComplement.mk_of_continuousAt_of_extChartAt
      (continuous_id.prodMk continuous_const).continuousAt
      (ContinuousLinearEquiv.refl ℝ (ℂ × ℂ)) (fun _ _ ↦ rfl)
  let fTo : ℂ × ℂ → ℂ × ℂ := fun x ↦ (a, 0) + (x.2, x.1)
  let fInv : ℂ × ℂ → ℂ × ℂ := fun x ↦ (x.2, -a + x.1)
  have hfTo : ContDiff ℝ ∞ fTo :=
    contDiff_const.add (contDiff_snd.prodMk contDiff_fst)
  have hfInv : ContDiff ℝ ∞ fInv :=
    contDiff_snd.prodMk (contDiff_const.add contDiff_fst)
  let Φ : (ℂ × ℂ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℂ), 𝓘(ℝ, ℂ × ℂ)⟯ (ℂ × ℂ) :=
    { toEquiv :=
        { toFun := fTo
          invFun := fInv
          left_inv := fun x ↦ by ext <;> simp [fTo, fInv]
          right_inv := fun x ↦ by ext <;> simp [fTo, fInv] }
      contMDiff_toFun := hfTo.contMDiff
      contMDiff_invFun := hfInv.contMDiff }
  have hcomp : Manifold.IsImmersion 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
      (Φ ∘ fun w : ℂ ↦ (w, (0 : ℂ))) := h₀.isImmersion.comp_diffeomorph Φ
  have hfun : (Φ ∘ fun w : ℂ ↦ (w, (0 : ℂ))) = fun w : ℂ ↦ (a, w) := by
    change (fun w : ℂ ↦ fTo (w, (0 : ℂ))) = fun w : ℂ ↦ (a, w)
    ext w <;> simp [fTo]
  rwa [hfun] at hcomp

/-- Smooth transverse squared-norm potential `φ(z₁, z₂) = ‖z₁‖² = z₁.re^2 + z₁.im^2` on `ℂ × ℂ`. -/
def prodComplexTransverseNormSq : C^∞⟮𝓘(ℝ, ℂ × ℂ), ℂ × ℂ; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun p ↦ p.1.re * p.1.re + p.1.im * p.1.im,
    (((Complex.reCLM.contDiff.comp contDiff_fst).mul
        (Complex.reCLM.contDiff.comp contDiff_fst)).add
      ((Complex.imCLM.contDiff.comp contDiff_fst).mul
        (Complex.imCLM.contDiff.comp contDiff_fst))).contMDiff⟩

@[simp]
theorem prodComplexTransverseNormSq_apply (p : ℂ × ℂ) :
    prodComplexTransverseNormSq p = p.1.re * p.1.re + p.1.im * p.1.im := (rfl)

/-- Exact semipositive `(1, 1)`-form `σ = i ∂ ∂bar ‖z₁‖² = 2 dx₁ ∧ dy₁` on `ℂ × ℂ`. -/
def prodComplexTransverseSemipositiveForm : SmoothTwoForm 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) :=
  realIDelDelBar (ℂ × ℂ) prodComplexTransverseNormSq

/-- `prodComplexTransverseSemipositiveForm` is `d`-closed on `ℂ × ℂ`. -/
theorem isClosed_prodComplexTransverseSemipositiveForm :
    prodComplexTransverseSemipositiveForm.IsClosed :=
  isClosed_realIDelDelBar prodComplexTransverseNormSq

/-- Explicit evaluation of `prodComplexTransverseSemipositiveForm` on tangent vectors `(v, w)` at
`p : ℂ × ℂ`: `σ_p(v, w) = 2 (v₁.re w₁.im - v₁.im w₁.re)`. -/
theorem prodComplexTransverseSemipositiveForm_eval₂ (p v w : ℂ × ℂ) :
    prodComplexTransverseSemipositiveForm.eval₂ p v w =
      2 * (v.1.re * w.1.im - v.1.im * w.1.re) := by
  have hφ_fn : (prodComplexTransverseNormSq : ℂ × ℂ → ℝ) =
      fun q ↦ q.1.re * q.1.re + q.1.im * q.1.im := funext prodComplexTransverseNormSq_apply
  have hre : ∀ q : ℂ × ℂ, HasFDerivAt (fun x : ℂ × ℂ ↦ x.1.re)
      (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) q := fun q ↦
    (Complex.reCLM.hasFDerivAt (x := q.1)).comp q hasFDerivAt_fst
  have him : ∀ q : ℂ × ℂ, HasFDerivAt (fun x : ℂ × ℂ ↦ x.1.im)
      (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) q := fun q ↦
    (Complex.imCLM.hasFDerivAt (x := q.1)).comp q hasFDerivAt_fst
  have hΘ : ∀ (q u : ℂ × ℂ),
      (realHalfDC (ℂ × ℂ) prodComplexTransverseNormSq).val q ![u] =
        q.1.re * u.1.im - q.1.im * u.1.re := by
    intro q u
    rw [realHalfDC_apply (E := ℂ × ℂ) prodComplexTransverseNormSq q u,
      mvfderiv_eq_fderiv_apply, hφ_fn]
    have huJ : (SmoothAlmostComplexStructure.ofComplexManifold (ℂ × ℂ) (ℂ × ℂ) q u : ℂ × ℂ) =
        Complex.I • u :=
      SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ × ℂ) q u
    have hd1 : HasFDerivAt (fun x : ℂ × ℂ ↦ x.1.re * x.1.re + x.1.im * x.1.im)
        ((q.1.re • (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) +
          q.1.re • (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))) +
        (q.1.im • (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) +
          q.1.im • (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)))) q :=
      ((hre q).fun_mul (hre q)).fun_add ((him q).fun_mul (him q))
    rw [huJ, hd1.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', Complex.reCLM_apply, Complex.imCLM_apply, Prod.smul_fst,
      smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, zero_add]
    ring
  let Θ : (ℂ × ℂ) → (ℂ × ℂ) [⋀^Fin 1]→L[ℝ] ℝ :=
    (realHalfDC (ℂ × ℂ) prodComplexTransverseNormSq).val
  have hdΘ : Differentiable ℝ Θ :=
    (isSmoothForm_modelSpace_iff.1
      (realHalfDC (ℂ × ℂ) prodComplexTransverseNormSq).isSmoothForm).differentiable (by simp)
  let v' : TangentSpace 𝓘(ℝ, ℂ × ℂ) p := v
  let w' : TangentSpace 𝓘(ℝ, ℂ × ℂ) p := w
  have heval : prodComplexTransverseSemipositiveForm.eval₂ p v w =
      (prodComplexTransverseSemipositiveForm.val p) ![v', w'] :=
    SmoothBundleForm.eval₂_apply prodComplexTransverseSemipositiveForm p v' w'
  rw [heval, prodComplexTransverseSemipositiveForm, coe_realIDelDelBar]
  change (mextDeriv Θ p) ![v, w] = 2 * (v.1.re * w.1.im - v.1.im * w.1.re)
  rw [mextDeriv_eq_extDeriv Θ p]
  change (extDeriv Θ p) ![v, w] = 2 * (v.1.re * w.1.im - v.1.im * w.1.re)
  rw [extDeriv_apply_pair_of_differentiableAt (hdΘ p) v w]
  have hcoord : ∀ (u q : ℂ × ℂ), Θ q (fun _ ↦ u) = q.1.re * u.1.im - q.1.im * u.1.re := by
    intro u q
    have hu : (fun _ : Fin 1 ↦ u) = ![u] := funext fun i ↦ match i with | ⟨0, _⟩ => rfl
    rw [hu]
    exact hΘ q u
  have hd_u : ∀ u : ℂ × ℂ, HasFDerivAt (fun q : ℂ × ℂ ↦ Θ q (fun _ ↦ u))
      (u.1.im • (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) -
        u.1.re • (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))) p := by
    intro u
    have hfun : (fun q : ℂ × ℂ ↦ Θ q (fun _ ↦ u)) =
        fun q : ℂ × ℂ ↦ u.1.im * q.1.re - u.1.re * q.1.im := by
      ext q
      rw [hcoord u q]
      ring
    rw [hfun]
    exact ((hre p).const_mul u.1.im).sub ((him p).const_mul u.1.re)
  rw [(hd_u w).fderiv, (hd_u v).fderiv]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  ring

/-- `prodComplexTransverseSemipositiveForm` is semipositive on `ℂ × ℂ`. -/
theorem isSemipositive_prodComplexTransverseSemipositiveForm :
    prodComplexTransverseSemipositiveForm.IsSemipositive (ℂ × ℂ) := by
  rw [SmoothTwoForm.isSemipositive_iff]
  refine ⟨invariant_realIDelDelBar prodComplexTransverseNormSq, fun p v ↦ ?_⟩
  let v₀ : ℂ × ℂ := v
  have hJ : SmoothAlmostComplexStructure.ofComplexManifold (ℂ × ℂ) (ℂ × ℂ) p v =
      ((Complex.I • v₀ : ℂ × ℂ) : TangentSpace 𝓘(ℝ, ℂ × ℂ) p) :=
    SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ × ℂ) p v₀
  rw [hJ, prodComplexTransverseSemipositiveForm_eval₂ p v₀ (Complex.I • v₀)]
  simp only [Prod.smul_fst, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, zero_add]
  nlinarith [sq_nonneg v₀.1.re, sq_nonneg v₀.1.im]

/-- At every point `p : ℂ × ℂ`, the kernel of `prodComplexTransverseSemipositiveForm` is `{0} × ℂ`.
-/
theorem mem_ker_prodComplexTransverseSemipositiveForm_iff (p : ℂ × ℂ)
    (v : TangentSpace 𝓘(ℝ, ℂ × ℂ) p) :
    v ∈ LinearMap.ker (prodComplexTransverseSemipositiveForm.bilinFormAt p) ↔
      (v : ℂ × ℂ).1 = 0 := by
  rw [SmoothTwoForm.mem_ker_bilinFormAt_iff_eval₂_J_eq_zero
    isSemipositive_prodComplexTransverseSemipositiveForm p v]
  let v₀ : ℂ × ℂ := v
  have hJ : SmoothAlmostComplexStructure.ofComplexManifold (ℂ × ℂ) (ℂ × ℂ) p v =
      ((Complex.I • v₀ : ℂ × ℂ) : TangentSpace 𝓘(ℝ, ℂ × ℂ) p) :=
    SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ × ℂ) p v₀
  rw [hJ, prodComplexTransverseSemipositiveForm_eval₂ p v₀ (Complex.I • v₀)]
  simp only [Prod.smul_fst, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, zero_add]
  change 2 * (v₀.1.re * v₀.1.re - v₀.1.im * -v₀.1.im) = 0 ↔ v₀.1 = 0
  constructor
  · intro h
    have hre : v₀.1.re = 0 := by nlinarith [sq_nonneg v₀.1.re, sq_nonneg v₀.1.im]
    have him : v₀.1.im = 0 := by nlinarith [sq_nonneg v₀.1.re, sq_nonneg v₀.1.im]
    exact Complex.ext hre him
  · intro h
    rw [h]
    simp

/-- The kernel of `prodComplexTransverseSemipositiveForm` has constant real dimension `2`. -/
theorem finrank_ker_prodComplexTransverseSemipositiveForm (p : ℂ × ℂ) :
    Module.finrank ℝ (LinearMap.ker (prodComplexTransverseSemipositiveForm.bilinFormAt p)) = 2 := by
  let e : TangentSpace 𝓘(ℝ, ℂ × ℂ) p ≃ₗ[ℝ] ℂ × ℂ :=
    { toFun := fun x ↦ x
      invFun := fun x ↦ x
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker : LinearMap.ker (prodComplexTransverseSemipositiveForm.bilinFormAt p) =
      (LinearMap.range (LinearMap.inr ℝ ℂ ℂ)).comap e.toLinearMap := by
    ext v
    rw [mem_ker_prodComplexTransverseSemipositiveForm_iff p v, Submodule.mem_comap,
      LinearMap.mem_range]
    exact ⟨fun h ↦ ⟨(e v).2, Prod.ext h.symm rfl⟩, fun ⟨w, hw⟩ ↦ by
      have hw' : e v = (0, w) := hw.symm
      change (e v).1 = 0
      rw [hw']⟩
  rw [hker, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq,
    LinearMap.finrank_range_of_inj (fun a b h ↦ congrArg Prod.snd h)]
  exact Complex.finrank_real_complex

/-- Each vertical slice `w ↦ (y.1, w)` is an injective holomorphic integral immersion of the
characteristic foliation of `prodComplexTransverseSemipositiveForm`, and its image is the leaf
through `y`. -/
theorem leaf_prodComplexTransverseSemipositiveForm (y : ℂ × ℂ) :
    let ι : ℂ → ℂ × ℂ := fun w ↦ (y.1, w)
    Function.Injective ι ∧ ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ ι ∧
      IsIntegralManifold 𝓘(ℝ, ℂ) ∞
        (prodComplexTransverseSemipositiveForm.characteristicFoliation
          isClosed_prodComplexTransverseSemipositiveForm
          finrank_ker_prodComplexTransverseSemipositiveForm le_rfl).distribution ι ∧
      (prodComplexTransverseSemipositiveForm.characteristicFoliation
        isClosed_prodComplexTransverseSemipositiveForm
        finrank_ker_prodComplexTransverseSemipositiveForm le_rfl).leaf y = Set.range ι := by
  intro ι
  have hinj : Function.Injective ι := fun w₁ w₂ h ↦ congrArg Prod.snd h
  have hιC : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ ι :=
    (contDiff_const.prodMk contDiff_id).contMDiff
  have hιR : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ ι :=
    (contDiff_const.prodMk contDiff_id).contMDiff
  have hmf : ∀ w : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ι w = ContinuousLinearMap.inr ℝ ℂ ℂ := by
    intro w
    rw [mfderiv_eq_fderiv]
    exact ((hasFDerivAt_const y.1 w).prodMk (hasFDerivAt_id w)).fderiv
  have hint : IsIntegralManifold 𝓘(ℝ, ℂ) ∞
      (prodComplexTransverseSemipositiveForm.characteristicFoliation
        isClosed_prodComplexTransverseSemipositiveForm
        finrank_ker_prodComplexTransverseSemipositiveForm le_rfl).distribution ι := by
    rw [isIntegralManifold_iff]
    refine ⟨⟨0⟩, isImmersion_prodMk_right_model y.1, fun w ↦ ?_⟩
    rw [Submodule.ext_iff]
    intro v
    rw [SmoothForm.characteristicFoliation_distribution,
      mem_ker_prodComplexTransverseSemipositiveForm_iff (ι w) v, hmf w, LinearMap.mem_range]
    change (∃ u : ℂ, ((0, u) : ℂ × ℂ) = (v : ℂ × ℂ)) ↔ (v : ℂ × ℂ).1 = 0
    exact ⟨fun ⟨u, hu⟩ ↦ by rw [← hu], fun h ↦ ⟨(v : ℂ × ℂ).2, Prod.ext h.symm rfl⟩⟩
  refine ⟨hinj, hιC, hint, ?_⟩
  set F := prodComplexTransverseSemipositiveForm.characteristicFoliation
    isClosed_prodComplexTransverseSemipositiveForm
    finrank_ker_prodComplexTransverseSemipositiveForm le_rfl
  refine Set.Subset.antisymm ?_ ?_
  · have hr : Equivalence fun a b : ℂ × ℂ ↦ b.1 = a.1 :=
      ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₂.trans h₁⟩
    have hsame : F.SameLeaf ≤ fun a b : ℂ × ℂ ↦ b.1 = a.1 := by
      refine F.sameLeaf_le hr fun a b hab ↦ ?_
      obtain ⟨γ, hpath, rfl, rfl⟩ := F.joinedByTangentCurve_iff.mp hab
      obtain ⟨hγ, htan⟩ := F.isLeafwisePath_iff.mp hpath
      have hdiff : DifferentiableOn ℝ γ (Set.Icc 0 1) :=
        (contMDiffOn_iff_contDiffOn.mp hγ).differentiableOn one_ne_zero
      have hconst := constant_of_derivWithin_zero
        ((ContinuousLinearMap.fst ℝ ℂ ℂ).differentiable.comp_differentiableOn hdiff)
        (fun u hu ↦ ?_) 1 (right_mem_Icc.mpr zero_le_one)
      · exact hconst
      · have hu' : u ∈ Set.Icc (0 : ℝ) 1 := Ico_subset_Icc_self hu
        rw [((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivWithinAt u
          ((hdiff u hu').hasDerivWithinAt)).derivWithin (uniqueDiffOn_Icc zero_lt_one u hu')]
        have hmem := htan u hu'
        rw [TauCeti.Manifold.curveVelocityWithin_eq_derivWithin,
          SmoothForm.characteristicFoliation_distribution] at hmem
        exact (mem_ker_prodComplexTransverseSemipositiveForm_iff (γ u)
          (derivWithin γ (Set.Icc 0 1) u)).mp hmem
    intro z hz
    exact ⟨z.2, Prod.ext (hsame y z (F.mem_leaf.mp hz)).symm rfl⟩
  · have hhor : TauCeti.IsHorizontalMap 𝓘(ℝ, ℂ) F.distribution ι :=
      TauCeti.isHorizontalMap_iff_range_mfderiv_le.mpr fun w ↦ (hint.range_mfderiv w).le
    have hsub := F.range_subset_leaf_of_isHorizontalMap hhor (hιR.of_le (by simp)) y.2
    have hy_eq : ι y.2 = y := Prod.ext rfl rfl
    rwa [hy_eq] at hsub

/-- **Concrete `[Nontrivial]` non-existence witness on `ℂ × ℂ`**: no subset `C ⊆ ℂ × ℂ` can be
both a `1`-dimensional complex analytic submanifold and compact. -/
theorem not_isCompact_isComplexCurveSubmanifold_prodComplex :
    Nontrivial (ℂ × ℂ) ∧
      ∀ C : Set (ℂ × ℂ), Complex.IsComplexCurveSubmanifold 𝓘(ℂ, ℂ × ℂ) C → IsCompact C → False := by
  refine ⟨inferInstance, fun C hC hcpt ↦ ?_⟩
  refine SmoothTwoForm.not_isCompact_isComplexCurveSubmanifold
    isSemipositive_prodComplexTransverseSemipositiveForm
    isClosed_prodComplexTransverseSemipositiveForm
    finrank_ker_prodComplexTransverseSemipositiveForm le_rfl
    (realIDelDelBar_def prodComplexTransverseNormSq).symm ℂ
    (fun y ↦ ?_) hC hcpt
  obtain ⟨hinj, hι, hint, hleaf⟩ := leaf_prodComplexTransverseSemipositiveForm y
  exact ⟨fun w ↦ (y.1, w), hinj, hι, hint, hleaf.subset⟩

/-- Open upper-half-plane product domain `ℍ × ℂ = {(z₁, z₂) ∈ ℂ × ℂ | 0 < Im z₁}` as an open
complex submanifold of `ℂ × ℂ`. -/
def upperHalfProdComplex : TopologicalSpace.Opens (ℂ × ℂ) :=
  ⟨{p : ℂ × ℂ | 0 < p.1.im}, isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)⟩

/-- Smooth potential `φ(z₁, z₂) = (Im z₁)⁻¹` on `ℍ × ℂ`. -/
def upperHalfProdInvIm :
    C^∞⟮𝓘(ℝ, ℂ × ℂ), upperHalfProdComplex; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun p : upperHalfProdComplex ↦ (p.val.1.im)⁻¹, by
    have him : ContDiff ℝ ∞ (fun p : ℂ × ℂ ↦ p.1.im) :=
      Complex.imCLM.contDiff.comp contDiff_fst
    have hcomp : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞
        (fun p : upperHalfProdComplex ↦ p.val.1.im) :=
      him.contMDiff.comp contMDiff_subtypeVal
    exact hcomp.inv₀ fun (p : upperHalfProdComplex) ↦ ne_of_gt p.property⟩

/-- Exact semipositive `(1, 1)`-form `σ = i ∂ ∂bar ((Im z₁)⁻¹)` on `ℍ × ℂ`. -/
def upperHalfProdTransverseSemipositiveForm :
    SmoothTwoForm 𝓘(ℝ, ℂ × ℂ) upperHalfProdComplex :=
  realIDelDelBar (ℂ × ℂ) upperHalfProdInvIm

private lemma upperHalfProdTransverseSemipositiveForm_eval₂ (p : upperHalfProdComplex)
    (v w : ℂ × ℂ) :
    upperHalfProdTransverseSemipositiveForm.eval₂ p v w =
      ((p.val.1.im) ^ 3)⁻¹ * (v.1.re * w.1.im - v.1.im * w.1.re) := by
  let g : ℂ × ℂ → ℝ := fun q ↦ (q.1.im)⁻¹
  have him_fderiv : ∀ q : ℂ × ℂ, HasFDerivAt (fun x : ℂ × ℂ ↦ x.1.im)
      (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) q := fun q ↦
    (Complex.imCLM.hasFDerivAt (x := q.1)).comp q hasFDerivAt_fst
  have hg_fderiv : ∀ q ∈ upperHalfProdComplex.carrier, HasFDerivAt g
      ((-(q.1.im ^ 2)⁻¹) • (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))) q := by
    intro q hq
    have hq_ne : q.1.im ≠ 0 := ne_of_gt hq
    refine ((hasFDerivAt_inv hq_ne).comp q (him_fderiv q)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun u ↦ ?_
    simp [ContinuousLinearMap.toSpanSingleton_apply, mul_comm]
  have hΘ_amb : ∀ (q : ℂ × ℂ) (hq : q ∈ upperHalfProdComplex.carrier) (u : ℂ × ℂ),
      -(2⁻¹ : ℝ) * fderiv ℝ g q (Complex.I • u) = (2 * q.1.im ^ 2)⁻¹ * u.1.re := by
    intro q hq u
    have hq_ne : q.1.im ≠ 0 := ne_of_gt hq
    rw [(hg_fderiv q hq).fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', Complex.imCLM_apply, Prod.smul_fst, smul_eq_mul,
      Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
    field_simp
  have hΘ : ∀ (q : upperHalfProdComplex) (u : TangentSpace 𝓘(ℝ, ℂ × ℂ) q),
      (realHalfDC (ℂ × ℂ) upperHalfProdInvIm).val q ![u] =
        (2 * q.val.1.im ^ 2)⁻¹ * (u : ℂ × ℂ).1.re := by
    intro q u
    let u₀ : ℂ × ℂ := u
    rw [realHalfDC_apply (E := ℂ × ℂ) upperHalfProdInvIm q u]
    have hcomp_eq : (upperHalfProdInvIm : upperHalfProdComplex → ℝ) = g ∘ Subtype.val := rfl
    have hmd_g : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) g q.val :=
      (hg_fderiv q.val q.property).differentiableAt.mdifferentiableAt
    have hmd_val : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ)
        (Subtype.val : upperHalfProdComplex → ℂ × ℂ) q :=
      contMDiff_subtypeVal.mdifferentiableAt (n := 1) (by simp)
    rw [hcomp_eq, mvfderiv_comp q hmd_g hmd_val, mvfderiv_eq_fderiv,
      TauCeti.Manifold.mfderiv_subtype_val]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe]
    have huJ : (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.val)
        ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℂ × ℂ)) q)
          (SmoothAlmostComplexStructure.ofComplexManifold (ℂ × ℂ) upperHalfProdComplex q u)) =
        Complex.I • u₀ := by
      rw [NormedSpace.fromTangentSpace_apply, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
      exact SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ × ℂ) q u₀
    rw [huJ]
    exact hΘ_amb q.val q.property u₀
  let Θ : upperHalfProdComplex → (ℂ × ℂ) [⋀^Fin 1]→L[ℝ] ℝ :=
    (realHalfDC (ℂ × ℂ) upperHalfProdInvIm).val
  let baseAlt : (ℂ × ℂ) [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.ofSubsingleton ℝ (ℂ × ℂ) ℝ (0 : Fin 1)
      (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))
  let Θ_amb : (ℂ × ℂ) → (ℂ × ℂ) [⋀^Fin 1]→L[ℝ] ℝ :=
    fun q ↦ (2 * q.1.im ^ 2)⁻¹ • baseAlt
  have hΘ_eq : ∀ q : upperHalfProdComplex, Θ q = Θ_amb q.val := by
    intro q
    ext u
    have hu : u = ![u 0] := (FinVec.etaExpand_eq u).symm
    have h1 := hΘ q (u 0)
    rw [hu]
    change (realHalfDC (ℂ × ℂ) upperHalfProdInvIm).val q ![u 0] =
      ((2 * q.val.1.im ^ 2)⁻¹ • baseAlt) ![u 0]
    rw [h1, smul_apply, smul_eq_mul]
    simp [baseAlt]
  have hΘ_amb_on : ContDiffOn ℝ ∞ Θ_amb upperHalfProdComplex.carrier := by
    have him2 : ContDiffOn ℝ ∞ (fun q : ℂ × ℂ ↦ 2 * q.1.im ^ 2) upperHalfProdComplex.carrier :=
      (contDiff_const.mul ((Complex.imCLM.contDiff.comp contDiff_fst).pow 2)).contDiffOn
    have hinv2 : ContDiffOn ℝ ∞ (fun q : ℂ × ℂ ↦ (2 * q.1.im ^ 2)⁻¹) upperHalfProdComplex.carrier :=
      him2.inv fun q hq ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (ne_of_gt hq))
    exact hinv2.smul contDiffOn_const
  have hdΘ_amb : DifferentiableAt ℝ Θ_amb p.val :=
    (hΘ_amb_on.differentiableOn (by simp)).differentiableAt
      (upperHalfProdComplex.is_open'.mem_nhds p.property)
  have hmext_eq : mextDeriv (I := 𝓘(ℝ, ℂ × ℂ)) Θ p = extDeriv Θ_amb p.val :=
    TauCeti.mextDeriv_opens_eq_extDeriv hΘ_eq p
  let v' : TangentSpace 𝓘(ℝ, ℂ × ℂ) p := v
  let w' : TangentSpace 𝓘(ℝ, ℂ × ℂ) p := w
  have heval : upperHalfProdTransverseSemipositiveForm.eval₂ p v w =
      (upperHalfProdTransverseSemipositiveForm.val p) ![v', w'] :=
    SmoothBundleForm.eval₂_apply upperHalfProdTransverseSemipositiveForm p v' w'
  rw [heval, upperHalfProdTransverseSemipositiveForm, coe_realIDelDelBar]
  change (mextDeriv Θ p) ![v, w] = ((p.val.1.im) ^ 3)⁻¹ * (v.1.re * w.1.im - v.1.im * w.1.re)
  rw [hmext_eq]
  change (extDeriv Θ_amb p.val) ![v, w] =
    ((p.val.1.im) ^ 3)⁻¹ * (v.1.re * w.1.im - v.1.im * w.1.re)
  rw [extDeriv_apply_pair_of_differentiableAt hdΘ_amb v w]
  have hp_ne : p.val.1.im ≠ 0 := ne_of_gt p.property
  have hcoord : ∀ (u q : ℂ × ℂ), Θ_amb q (fun _ ↦ u) = (2 * q.1.im ^ 2)⁻¹ * u.1.re := by
    intro u q
    simp [Θ_amb, baseAlt]
  have hinv_sq : HasFDerivAt (fun q : ℂ × ℂ ↦ (2 * q.1.im ^ 2)⁻¹)
      ((-(p.val.1.im ^ 3)⁻¹) • (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))) p.val := by
    have him2 : HasFDerivAt (fun q : ℂ × ℂ ↦ 2 * q.1.im ^ 2)
        ((4 * p.val.1.im) • (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))) p.val := by
      refine (((him_fderiv p.val).pow 2).const_mul 2).congr_fderiv
        (ContinuousLinearMap.ext fun u ↦ ?_)
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', Complex.imCLM_apply, smul_eq_mul]
      ring
    refine ((hasFDerivAt_inv (mul_ne_zero two_ne_zero (pow_ne_zero 2 hp_ne))).comp
      p.val him2).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun u ↦ ?_
    simp [ContinuousLinearMap.toSpanSingleton_apply]
    field_simp
    ring
  have hd_u : ∀ u : ℂ × ℂ, HasFDerivAt (fun q : ℂ × ℂ ↦ Θ_amb q (fun _ ↦ u))
      ((-(p.val.1.im ^ 3)⁻¹ * u.1.re) •
        (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))) p.val := by
    intro u
    have hfun : (fun q : ℂ × ℂ ↦ Θ_amb q (fun _ ↦ u)) =
        fun q : ℂ × ℂ ↦ (2 * q.1.im ^ 2)⁻¹ * u.1.re := funext (hcoord u)
    rw [hfun]
    refine (hinv_sq.mul_const u.1.re).congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', Complex.imCLM_apply, smul_eq_mul]
    ring
  rw [(hd_u w).fderiv, (hd_u v).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', Complex.imCLM_apply, smul_eq_mul]
  ring

/-- `upperHalfProdTransverseSemipositiveForm` is semipositive on `ℍ × ℂ`. -/
theorem isSemipositive_upperHalfProdTransverseSemipositiveForm :
    upperHalfProdTransverseSemipositiveForm.IsSemipositive (ℂ × ℂ) := by
  rw [SmoothTwoForm.isSemipositive_iff]
  refine ⟨invariant_realIDelDelBar upperHalfProdInvIm, fun p v ↦ ?_⟩
  let v₀ : ℂ × ℂ := v
  have hJ : SmoothAlmostComplexStructure.ofComplexManifold (ℂ × ℂ) upperHalfProdComplex p v =
      ((Complex.I • v₀ : ℂ × ℂ) : TangentSpace 𝓘(ℝ, ℂ × ℂ) p) :=
    SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ × ℂ) p v₀
  rw [hJ, upperHalfProdTransverseSemipositiveForm_eval₂ p v₀ (Complex.I • v₀)]
  simp only [Prod.smul_fst, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, zero_add]
  have him_pos : 0 < ((p.val.1.im) ^ 3)⁻¹ := inv_pos.mpr (pow_pos p.property 3)
  have hsq : 0 ≤ v₀.1.re * v₀.1.re - v₀.1.im * -v₀.1.im := by
    nlinarith [sq_nonneg v₀.1.re, sq_nonneg v₀.1.im]
  exact mul_nonneg him_pos.le hsq

/-- **Concrete `[Nontrivial]` non-existence witness on `ℍ × ℂ`**: no subset `C ⊆ ℍ × ℂ` can be
both a `1`-dimensional complex analytic submanifold and compact. -/
theorem not_isCompact_isComplexCurveSubmanifold_upperHalfProdComplex :
    Nontrivial upperHalfProdComplex ∧
      ∀ C : Set upperHalfProdComplex,
        Complex.IsComplexCurveSubmanifold 𝓘(ℂ, ℂ × ℂ) C → IsCompact C → False := by
  have hnontriv : Nontrivial upperHalfProdComplex := by
    refine ⟨⟨⟨(Complex.I, 0), by simp [upperHalfProdComplex]⟩,
      ⟨(Complex.I, 1), by simp [upperHalfProdComplex]⟩, ?_⟩⟩
    intro h
    have h01 : (0 : ℂ) = 1 := congrArg Prod.snd (congrArg Subtype.val h)
    exact zero_ne_one h01
  refine ⟨hnontriv, fun C hC hcpt ↦ ?_⟩
  have hclosed : upperHalfProdTransverseSemipositiveForm.IsClosed :=
    isClosed_realIDelDelBar upperHalfProdInvIm
  have hker_iff : ∀ (p : upperHalfProdComplex) (v : TangentSpace 𝓘(ℝ, ℂ × ℂ) p),
      v ∈ LinearMap.ker (upperHalfProdTransverseSemipositiveForm.bilinFormAt p) ↔
        (v : ℂ × ℂ).1 = 0 := by
    intro p v
    rw [SmoothTwoForm.mem_ker_bilinFormAt_iff_eval₂_J_eq_zero
      isSemipositive_upperHalfProdTransverseSemipositiveForm p v]
    let v₀ : ℂ × ℂ := v
    have hJ : SmoothAlmostComplexStructure.ofComplexManifold (ℂ × ℂ) upperHalfProdComplex p v =
        ((Complex.I • v₀ : ℂ × ℂ) : TangentSpace 𝓘(ℝ, ℂ × ℂ) p) :=
      SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ × ℂ) p v₀
    rw [hJ, upperHalfProdTransverseSemipositiveForm_eval₂ p v₀ (Complex.I • v₀)]
    simp only [Prod.smul_fst, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, zero_mul, one_mul, zero_sub, zero_add]
    have him_ne : ((p.val.1.im ^ 3)⁻¹) ≠ 0 := inv_ne_zero (pow_ne_zero 3 (ne_of_gt p.property))
    change (p.val.1.im ^ 3)⁻¹ * (v₀.1.re * v₀.1.re - v₀.1.im * -v₀.1.im) = 0 ↔ v₀.1 = 0
    constructor
    · intro h
      have h0 : v₀.1.re ^ 2 + v₀.1.im ^ 2 = 0 := by
        have h' := (mul_eq_zero.mp h).resolve_left him_ne
        linarith
      have hre : v₀.1.re = 0 := sq_eq_zero_iff.mp
        (le_antisymm (by linarith [sq_nonneg v₀.1.im]) (sq_nonneg v₀.1.re))
      have him : v₀.1.im = 0 := sq_eq_zero_iff.mp
        (le_antisymm (by linarith [sq_nonneg v₀.1.re]) (sq_nonneg v₀.1.im))
      exact Complex.ext hre him
    · intro h
      rw [h]
      simp
  have hk : ∀ p : upperHalfProdComplex,
      Module.finrank ℝ (LinearMap.ker (upperHalfProdTransverseSemipositiveForm.bilinFormAt p)) =
        2 := by
    intro p
    let e : TangentSpace 𝓘(ℝ, ℂ × ℂ) p ≃ₗ[ℝ] ℂ × ℂ :=
      { toFun := fun x ↦ x
        invFun := fun x ↦ x
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hker : LinearMap.ker (upperHalfProdTransverseSemipositiveForm.bilinFormAt p) =
        (LinearMap.range (LinearMap.inr ℝ ℂ ℂ)).comap e.toLinearMap := by
      ext v
      rw [hker_iff p v, Submodule.mem_comap, LinearMap.mem_range]
      exact ⟨fun h ↦ ⟨(e v).2, Prod.ext h.symm rfl⟩, fun ⟨w, hw⟩ ↦ by
        have hw' : e v = (0, w) := hw.symm
        change (e v).1 = 0
        rw [hw']⟩
    rw [hker, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq,
      LinearMap.finrank_range_of_inj (fun a b h ↦ congrArg Prod.snd h)]
    exact Complex.finrank_real_complex
  refine SmoothTwoForm.not_isCompact_isComplexCurveSubmanifold
    isSemipositive_upperHalfProdTransverseSemipositiveForm hclosed hk le_rfl
    (realIDelDelBar_def upperHalfProdInvIm).symm ℂ
    (fun y ↦ ?_) hC hcpt
  let ι : ℂ → upperHalfProdComplex := fun w ↦ ⟨(y.val.1, w), y.property⟩
  have hinj : Function.Injective ι := fun w₁ w₂ h ↦
    congrArg Prod.snd (congrArg Subtype.val h)
  have hιC : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ ι :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff upperHalfProdComplex ι).mp
      (contDiff_const.prodMk contDiff_id).contMDiff
  have hιR : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ ι :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff upperHalfProdComplex ι).mp
      (contDiff_const.prodMk contDiff_id).contMDiff
  have hmf : ∀ w : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ι w = ContinuousLinearMap.inr ℝ ℂ ℂ := by
    intro w
    refine ContinuousLinearMap.ext fun z ↦ ?_
    rw [← TauCeti.Manifold.mfderiv_subtype_val_comp_apply (U := upperHalfProdComplex) z]
    have hcomp_eq : (Subtype.val ∘ ι : ℂ → ℂ × ℂ) = fun s ↦ (y.val.1, id s) := rfl
    rw [hcomp_eq, mfderiv_eq_fderiv,
      ((hasFDerivAt_const y.val.1 w).prodMk (hasFDerivAt_id w)).fderiv]
    rfl
  have hint : IsIntegralManifold 𝓘(ℝ, ℂ) ∞
      (upperHalfProdTransverseSemipositiveForm.characteristicFoliation hclosed hk
        le_rfl).distribution ι := by
    rw [isIntegralManifold_iff]
    refine ⟨⟨0⟩, hιR.isImmersion_of_injective_mfderiv (by simp) fun w ↦ ?_, fun w ↦ ?_⟩
    · rw [hmf w]
      exact fun a b h ↦ congrArg Prod.snd h
    · rw [Submodule.ext_iff]
      intro v
      rw [SmoothForm.characteristicFoliation_distribution, hker_iff (ι w) v, hmf w,
        LinearMap.mem_range]
      change (∃ u : ℂ, ((0, u) : ℂ × ℂ) = (v : ℂ × ℂ)) ↔ (v : ℂ × ℂ).1 = 0
      exact ⟨fun ⟨u, hu⟩ ↦ by rw [← hu], fun h ↦ ⟨(v : ℂ × ℂ).2, Prod.ext h.symm rfl⟩⟩
  set F := upperHalfProdTransverseSemipositiveForm.characteristicFoliation hclosed hk le_rfl
  refine ⟨ι, hinj, hιC, hint, ?_⟩
  have hr : Equivalence fun a b : upperHalfProdComplex ↦ b.val.1 = a.val.1 :=
    ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₂.trans h₁⟩
  have hsame : F.SameLeaf ≤ fun a b : upperHalfProdComplex ↦ b.val.1 = a.val.1 := by
    refine F.sameLeaf_le hr fun a b hab ↦ ?_
    obtain ⟨γ, hpath, rfl, rfl⟩ := F.joinedByTangentCurve_iff.mp hab
    obtain ⟨hγ, htan⟩ := F.isLeafwisePath_iff.mp hpath
    have hval_γ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ × ℂ) 1 (Subtype.val ∘ γ) (Set.Icc 0 1) :=
      (TauCeti.ContMDiffOn.subtypeVal_comp_iff upperHalfProdComplex γ (Set.Icc 0 1)).mpr hγ
    have hdiff : DifferentiableOn ℝ (Subtype.val ∘ γ) (Set.Icc 0 1) :=
      (contMDiffOn_iff_contDiffOn.mp hval_γ).differentiableOn one_ne_zero
    have hconst := constant_of_derivWithin_zero
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).differentiable.comp_differentiableOn hdiff)
      (fun u hu ↦ ?_) 1 (right_mem_Icc.mpr zero_le_one)
    · exact hconst
    · have hu' : u ∈ Set.Icc (0 : ℝ) 1 := Ico_subset_Icc_self hu
      rw [((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivWithinAt u
        ((hdiff u hu').hasDerivWithinAt)).derivWithin (uniqueDiffOn_Icc zero_lt_one u hu')]
      have hmem := htan u hu'
      rw [SmoothForm.characteristicFoliation_distribution] at hmem
      have hmem' := (hker_iff (γ u)
        (TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, ℂ × ℂ) γ (Set.Icc 0 1) u)).mp hmem
      have hvel : TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, ℂ × ℂ)
          (Subtype.val ∘ γ) (Set.Icc 0 1) u =
          mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (Subtype.val : upperHalfProdComplex → ℂ × ℂ) (γ u)
            (TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, ℂ × ℂ) γ (Set.Icc 0 1) u) :=
        TauCeti.Manifold.curveVelocityWithin_map
          (contMDiff_subtypeVal.mdifferentiableAt (n := 1) (by simp))
          (uniqueDiffOn_Icc zero_lt_one u hu')
          ((hγ.mdifferentiableOn one_ne_zero) u hu')
      rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
        TauCeti.Manifold.tangentSpaceOpenEquiv_apply,
        TauCeti.Manifold.curveVelocityWithin_eq_derivWithin] at hvel
      have hvel' : derivWithin (Subtype.val ∘ γ) (Set.Icc 0 1) u =
          (TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, ℂ × ℂ) γ (Set.Icc 0 1) u : ℂ × ℂ) := hvel
      exact (congrArg Prod.fst hvel').trans hmem'
  intro z hz
  exact ⟨z.val.2, Subtype.ext (Prod.ext (hsame y z (F.mem_leaf.mp hz)).symm rfl)⟩

end Witnesses

end Complex.SemipositiveFoliation
