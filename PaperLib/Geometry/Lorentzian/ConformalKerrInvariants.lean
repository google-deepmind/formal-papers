module

public import PaperLib.Geometry.Lorentzian.PetrovTypeD
public import PaperLib.Geometry.PseudoRiemannian.Conformal.ConformalEinstein

import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.Orientation.Pullback

/-!
# Conformal Kerr Invariants and Ferrando--Sáez Obstruction Tensors

Conformal differential invariants of four-dimensional oriented pseudo-Riemannian and Lorentzian
manifolds built from `weylScalarW` and `goverNurowskiForm`:

1. **Differential of `weylScalarW` and conformal Weyl 1-form $\lambda_a$**: `gradWeylScalarW`,
   `conformalWeylOneForm`, smoothness of `weylScalarA`/`weylScalarB`, orientation conjugation,
   Einstein reduction, naturality, and $\lambda_{g_0} = \Theta^2 \lambda_g$.
2. **Quadratic gradient scalars $Z$ and $z$**: `covectorContraction`, `weylGradSqScalar`,
   `conformalKerrGradSqScalar`, dual-basis/Lorentzian-frame expansions, and
   $z_{g_0} = \Theta^6 z_g$.
3. **Bilinear Kerr obstruction tensors $\Xi_{ac}$ and $\xi_{ac}$**: `weylContractionBilin`,
   `kerrWeylGradBilin`, `conformalKerrBilin`, frame expansions, and $\xi_{g_0} = \Theta^6 \xi_g$.
4. **Ferrando--Sáez rank-one and algebraic sign conditions**: `IsComplexSymmetricRankOne`,
   `kerrNutScalar`, `kerrDenomScalar`, `kerrSignCondition`, scaling/conjugation laws, and
   conformal invariance under nowhere-vanishing conformal rescalings.

## References

* A. García-Parrado, *An ideal conformally covariant characterization of the Kerr conformal
  structure*, arXiv:2308.04783 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Manifold TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric
open TauCeti.Manifold.Orientation TopologicalSpace
open LinearMap (BilinForm)
open scoped ContDiff Manifold Topology

noncomputable section

namespace Lorentzian

/-! ### Private Helpers -/

section Helpers

private def prodBilinComplex {V : Type*} [AddCommGroup V] [Module ℝ V] (f₁ f₂ : V →ₗ[ℝ] ℂ) :
    V →ₗ[ℝ] V →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ (fun x y ↦ f₁ x * f₂ y)
    (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [Complex.real_smul, mul_assoc])
    (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [Complex.real_smul, mul_left_comm])

private lemma sum_dualBasis_complex_eq {V ι₁ ι₂ : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (g : BilinForm ℝ V) (hnd : g.Nondegenerate) (L : V →ₗ[ℝ] V →ₗ[ℝ] ℂ)
    (b₁ : Module.Basis ι₁ ℝ V) (b₂ : Module.Basis ι₂ ℝ V) :
    ∑ i, L (g.dualBasis hnd b₁ i) (b₁ i) = ∑ j, L (g.dualBasis hnd b₂ j) (b₂ j) := by
  let mb (f : ℂ →ₗ[ℝ] ℝ) : BilinForm ℝ V := LinearMap.mk₂ ℝ (fun u v ↦ f (L u v))
    (fun _ _ _ ↦ by simp) (fun r u v ↦ by rw [L.map_smul, LinearMap.smul_apply, f.map_smul])
    (fun _ _ _ ↦ by simp) (fun r u v ↦ by rw [(L _).map_smul, f.map_smul])
  refine Complex.ext ?_ ?_ <;> simp only [Complex.re_sum, Complex.im_sum]
  · simpa [mb] using
      (g.metricTrace_eq_sum_dualBasis hnd (mb Complex.reCLM.toLinearMap) b₁).symm.trans
        (g.metricTrace_eq_sum_dualBasis hnd (mb Complex.reCLM.toLinearMap) b₂)
  · simpa [mb] using
      (g.metricTrace_eq_sum_dualBasis hnd (mb Complex.imCLM.toLinearMap) b₁).symm.trans
        (g.metricTrace_eq_sum_dualBasis hnd (mb Complex.imCLM.toLinearMap) b₂)

private lemma sum_dualBasis_complex_swap {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [Fintype ι] [DecidableEq ι] {g : BilinForm ℝ V} (hg : g.IsSymm)
    (hnd : g.Nondegenerate) (L : V →ₗ[ℝ] V →ₗ[ℝ] ℂ) (b : Module.Basis ι ℝ V) :
    ∑ i, L (b i) (g.dualBasis hnd b i) = ∑ i, L (g.dualBasis hnd b i) (b i) := by
  obtain ⟨e, ε, hε, he⟩ := LinearMap.BilinForm.exists_pseudoOrthonormal_basis hg hnd
  have hd (k) : g.dualBasis hnd e k = ε k • e k :=
    congrFun ((g.dualBasis_eq_iff hnd e fun j ↦ ε j • e j).2 fun j l ↦ by
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, he j l]; split_ifs <;> simp_all [← sq]) k
  exact (sum_dualBasis_complex_eq g hnd L.flip b e).trans
    ((Finset.sum_congr rfl fun k _ ↦ by
      rw [hd k]; simp only [LinearMap.flip_apply, map_smul, LinearMap.smul_apply]).trans
      (sum_dualBasis_complex_eq g hnd L e b))

private lemma sum_dualBasis₂_complex_eq {V ι₁ ι₂ : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (g : BilinForm ℝ V) (hnd : g.Nondegenerate) (Φ Ψ : V →ₗ[ℝ] V →ₗ[ℝ] ℂ)
    (b₁ : Module.Basis ι₁ ℝ V) (b₂ : Module.Basis ι₂ ℝ V) :
    ∑ p, ∑ q, Φ (g.dualBasis hnd b₁ p) (g.dualBasis hnd b₁ q) * Ψ (b₁ p) (b₁ q) =
      ∑ p, ∑ q, Φ (g.dualBasis hnd b₂ p) (g.dualBasis hnd b₂ q) * Ψ (b₂ p) (b₂ q) := by
  let d₁ := g.dualBasis hnd b₁; let d₂ := g.dualBasis hnd b₂
  have hq (u₁ u₂) := sum_dualBasis_complex_eq g hnd (prodBilinComplex (Φ u₁) (Ψ u₂)) b₁ b₂
  have hp (v₁ v₂) := sum_dualBasis_complex_eq g hnd (prodBilinComplex (Φ.flip v₁) (Ψ.flip v₂)) b₁ b₂
  exact (Finset.sum_congr rfl fun p _ ↦ hq (d₁ p) (b₁ p)).trans (Finset.sum_comm.trans
    ((Finset.sum_congr rfl fun q _ ↦ hp (d₂ q) (b₂ q)).trans Finset.sum_comm))

private lemma dualBasis_eq_lorentzBasis {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : BilinForm ℝ V) (hnd : g.Nondegenerate) (e : Module.Basis (Fin 4) ℝ V)
    (he : ∀ i j : Fin 4, g (e i) (e j) = if i = j then lorentzSign4 i else 0) (i : Fin 4) :
    g.dualBasis hnd e i = lorentzSign4 i • e i :=
  congrFun ((g.dualBasis_eq_iff hnd e fun k ↦ lorentzSign4 k • e k).2 fun k j ↦ by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, he k j]
    split_ifs with h1 h2 h2 <;> [ (subst h1; simpa only [sq] using lorentzSign4_sq k);
      exact (h2 h1.symm).elim; exact (h1 h2.symm).elim; simp ]) i

private lemma re_ofReal_pow_mul (r : ℝ) (n : ℕ) (z : ℂ) : ((r : ℂ) ^ n * z).re = r ^ n * z.re := by
  rw [← Complex.ofReal_pow, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma im_ofReal_pow_mul (r : ℝ) (n : ℕ) (z : ℂ) : ((r : ℂ) ^ n * z).im = r ^ n * z.im := by
  rw [← Complex.ofReal_pow, Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

section ManifoldHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private lemma finrank_eq_four_of_orientation4 [FiniteDimensional ℝ E]
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) : Module.finrank ℝ E = 4 :=
  o.card_eq.symm.trans (Fintype.card_fin 4)

private lemma mvfderiv_mul_sq {Θ h : M → ℝ} {x : M} (hΘ : MDiffAt Θ x) (hΘx : Θ x ≠ 0)
    (hh : MDiffAt h x) :
    mvfderiv I (fun y ↦ Θ y ^ 2 * h y) x =
      Θ x ^ 2 • ((2 * h x) • logDerivForm (I := I) Θ x + mvfderiv I h x) := by
  have hsq : mvfderiv I (Θ * Θ) x = (2 * Θ x) • mvfderiv I Θ x := by
    rw [mvfderiv_mul hΘ hΘ]; ext v; simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  rw [show (fun y ↦ Θ y ^ 2 * h y) = (Θ * Θ) * h by ext y; simp [sq],
    mvfderiv_mul (hΘ.mul hΘ) hh, hsq, logDerivForm_def]
  ext v; simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, Pi.mul_apply]; field_simp
  ring

private lemma mvfderiv_comp_subtype_val (U : Opens M) (h : M → ℝ) (x : U) (v : TangentSpace I x) :
    mvfderiv I (fun y : U ↦ h y) x v = mvfderiv I h x (tangentSpaceOpenEquiv (I := I) x v) := by
  by_cases hd : MDiffAt h (x : M)
  · have hsub : MDiffAt (Subtype.val : U → M) x :=
      (contMDiff_subtypeVal (I := I) (U := U) (n := ∞)).mdifferentiableAt (by simp)
    simpa only [Function.comp_def, mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] using
      mvfderiv_comp_apply (I := I) (I' := I) x hd hsub v
  · have hdU : ¬ MDiffAt (fun y : U ↦ h y) x := fun h' ↦
      hd ((TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff (J := I) (I := 𝓘(ℝ))
        (U := U) (f := h) (x := x)).mp h')
    rw [TauCeti.mvfderiv_eq_zero_iff.mpr (mfderiv_zero_of_not_mdifferentiableAt hdU),
      TauCeti.mvfderiv_eq_zero_iff.mpr (mfderiv_zero_of_not_mdifferentiableAt hd)]
    simp only [_root_.zero_apply]

variable [IsManifold I ∞ M]

private lemma dualBasis_conformalScaleNeZero {ι : Type*} [Finite ι] [DecidableEq ι]
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ)
    (hΘ_ne : ∀ x, Θ x ≠ 0) (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) (i : ι) :
    (g₀ x).toBilinForm.dualBasis (g₀.nondegenerate x) b i =
      (Θ x ^ 2) • ((g₀.conformalScaleNeZero Θ hΘ hΘ_ne x).toBilinForm.dualBasis
        ((g₀.conformalScaleNeZero Θ hΘ hΘ_ne).nondegenerate x) b i) := by
  let _ := Fintype.ofFinite ι; let g := g₀.conformalScaleNeZero Θ hΘ hΘ_ne
  refine congrFun ((LinearMap.BilinForm.dualBasis_eq_iff (g₀.nondegenerate x) b
    (fun k ↦ (Θ x ^ 2) • ((g x).toBilinForm.dualBasis (g.nondegenerate x) b k))).2 fun k j ↦ ?_) i
  have hsc := g₀.conformalScaleNeZero_apply Θ hΘ hΘ_ne x
    ((g x).toBilinForm.dualBasis (g.nondegenerate x) b k) (b j)
  have hdual := (g x).toBilinForm.apply_dualBasis_left (g.nondegenerate x) b k j
  simp only [ContinuousLinearMap.toBilinForm_apply] at hdual ⊢
  rw [map_smul, _root_.smul_apply, smul_eq_mul, ← hsc, hdual]

private lemma dualBasis_isLocalIsometry {F H' N ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J ∞ N] [Finite ι] [DecidableEq ι]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g' : ContMDiffNondegenerateMetric (I := J) (M := N)} {f : M → N}
    (hf : g.IsLocalIsometry g' f) (x : M) (e : TangentSpace I x ≃L[ℝ] TangentSpace J (f x))
    (he : (e : TangentSpace I x →L[ℝ] TangentSpace J (f x)) = mfderiv I J f x)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (i : ι) :
    mfderiv I J f x (((g x).toBilinForm.dualBasis (g.nondegenerate x) b) i) =
      ((g' (f x)).toBilinForm.dualBasis (g'.nondegenerate (f x)) (b.map e.toLinearEquiv)) i := by
  let _ := Fintype.ofFinite ι
  refine congrFun (((LinearMap.BilinForm.dualBasis_eq_iff (g'.nondegenerate (f x))
    (b.map e.toLinearEquiv)
    (fun j ↦ mfderiv I J f x (((g x).toBilinForm.dualBasis (g.nondegenerate x) b) j))).2
    fun j k ↦ ?_).symm) i
  rw [ContinuousLinearMap.toBilinForm_apply,
    show (b.map e.toLinearEquiv) k = mfderiv I J f x (b k) by simp [← he], hf.apply_mfderiv]
  exact (g x).toBilinForm.apply_dualBasis_left (g.nondegenerate x) b j k

private lemma goverNurowskiForm_isLocalIsometry [FiniteDimensional ℝ E] [T2Space M]
    {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J ∞ N] [T2Space N] {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g' : ContMDiffNondegenerateMetric (I := J) (M := N)} {f : M → N}
    (hf : g.IsLocalIsometry g' f) (x : M) (u : TangentSpace I x) :
    g.goverNurowskiForm x u = g'.goverNurowskiForm (f x) (mfderiv I J f x u) := by
  obtain ⟨e, he⟩ := hf.isInvertible_mfderiv x; let b := Module.finBasis ℝ (TangentSpace I x)
  rw [g.goverNurowskiForm_eq_sum_dualBasis x b u,
    g'.goverNurowskiForm_eq_sum_dualBasis (f x) (b.map e.toLinearEquiv) (mfderiv I J f x u),
    weylScalar_isLocalIsometry hf x]
  congr 1; iterate 3 (refine Finset.sum_congr rfl fun _ _ ↦ ?_)
  have hbm (k) : (b.map e.toLinearEquiv) k = mfderiv I J f x (b k) := by simp [← he]
  simp only [weylTensor_isLocalIsometry hf, cottonTensor_isLocalIsometry hf,
    dualBasis_isLocalIsometry hf x e he b, hbm]

end ManifoldHelpers

end Helpers

/-! ### 1. Conformal Weyl 1-Form, Gradient Scalars, and Bilinear Obstruction Tensors -/

section CoreDefinitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- Metric contraction $g^{ab} \alpha_a \beta_b$ of two complex-valued 1-forms at `x : M`. -/
def covectorContraction (x : M) (α β : TangentSpace I x →L[ℝ] ℂ) : ℂ :=
  let b := Module.finBasis ℝ (TangentSpace I x)
  ∑ p, α ((g x).toBilinForm.dualBasis (g.nondegenerate x) b p) * β (b p)

theorem covectorContraction_def (x : M) (α β : TangentSpace I x →L[ℝ] ℂ) :
    covectorContraction g x α β =
      let b := Module.finBasis ℝ (TangentSpace I x)
      ∑ p, α ((g x).toBilinForm.dualBasis (g.nondegenerate x) b p) * β (b p) := by rfl

/-- Basis-independent dual-basis evaluation of `covectorContraction`. -/
theorem covectorContraction_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (α β : TangentSpace I x →L[ℝ] ℂ) :
    covectorContraction g x α β =
      ∑ p, α ((g x).toBilinForm.dualBasis (g.nondegenerate x) b p) * β (b p) :=
  sum_dualBasis_complex_eq (g x).toBilinForm (g.nondegenerate x)
    (prodBilinComplex α.toLinearMap β.toLinearMap) (Module.finBasis ℝ (TangentSpace I x)) b

/-- Evaluation of `covectorContraction` in any Lorentzian orthonormal basis `e`. -/
theorem covectorContraction_eq_sum_lorentzBasis (x : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (he : ∀ i j : Fin 4, g x (e i) (e j) = if i = j then lorentzSign4 i else 0)
    (α β : TangentSpace I x →L[ℝ] ℂ) :
    covectorContraction g x α β = ∑ p : Fin 4, (lorentzSign4 p : ℂ) * α (e p) * β (e p) := by
  rw [covectorContraction_eq_sum_dualBasis g x e α β]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [dualBasis_eq_lorentzBasis (g x).toBilinForm (g.nondegenerate x) e he p, map_smul,
    Complex.real_smul]

/-- Symmetry of `covectorContraction`. -/
theorem covectorContraction_comm (x : M) (α β : TangentSpace I x →L[ℝ] ℂ) :
    covectorContraction g x α β = covectorContraction g x β α := by
  rw [covectorContraction_def]
  exact (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _).trans <|
    sum_dualBasis_complex_swap (g.symm x) (g.nondegenerate x)
      (prodBilinComplex β.toLinearMap α.toLinearMap) (Module.finBasis ℝ (TangentSpace I x))

/-- Left `ℂ`-scalar linearity of `covectorContraction`. -/
@[simp] theorem covectorContraction_smul_left (x : M) (c : ℂ) (α β : TangentSpace I x →L[ℝ] ℂ) :
    covectorContraction g x (c • α) β = c * covectorContraction g x α β := by
  simp only [covectorContraction_def, _root_.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Right `ℂ`-scalar linearity of `covectorContraction`. -/
@[simp] theorem covectorContraction_smul_right (x : M) (c : ℂ) (α β : TangentSpace I x →L[ℝ] ℂ) :
    covectorContraction g x α (c • β) = c * covectorContraction g x α β := by
  rw [covectorContraction_comm, covectorContraction_smul_left, covectorContraction_comm]

variable [T2Space M] (o : TauCeti.Manifold.Orientation I M (Fin 4))

/-- Pointwise smoothness (`C^∞`) of `weylScalarA`. -/
theorem contMDiffAt_weylScalarA (x : M) : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (weylScalarA g o) x :=
  contMDiff_weylScalarA g o x

/-- Pointwise smoothness (`C^∞`) of `weylScalarB`. -/
theorem contMDiffAt_weylScalarB (x : M) : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (weylScalarB g o) x :=
  contMDiff_weylScalarB g o x

/-- On a 4D Lorentzian manifold, `g.weylScalar x ≠ 0` implies `weylScalarA g o x ≠ 0`. -/
theorem weylScalarA_ne_zero_of_isLorentzianMetric (hg : IsLorentzianMetric 3 g) {x : M}
    (hW : g.weylScalar x ≠ 0) : weylScalarA g o x ≠ 0 := by
  intro h0
  have hre := re_weylScalarA_eq_half_weylScalar_of_isLorentzianMetric g hg o x
  rw [h0, Complex.zero_re] at hre; exact hW (by linarith)

private lemma mdifferentiableAt_weylScalarW_re {x : M} (ha : weylScalarA g o x ≠ 0) :
    MDiffAt (fun y ↦ (weylScalarW g o y).re) x :=
  (Complex.reCLM.contDiff.comp_contMDiffAt (contMDiffAt_weylScalarW g o ha)).mdifferentiableAt
    (by simp)

private lemma mdifferentiableAt_weylScalarW_im {x : M} (ha : weylScalarA g o x ≠ 0) :
    MDiffAt (fun y ↦ (weylScalarW g o y).im) x :=
  (Complex.imCLM.contDiff.comp_contMDiffAt (contMDiffAt_weylScalarW g o ha)).mdifferentiableAt
    (by simp)

/-- The **complex exterior differential** $\nabla_a w$ of `weylScalarW g o` at `x : M`. -/
def gradWeylScalarW (x : M) : TangentSpace I x →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (mvfderiv I (fun y ↦ (weylScalarW g o y).re) x) +
    Complex.I • Complex.ofRealCLM.comp (mvfderiv I (fun y ↦ (weylScalarW g o y).im) x)

theorem gradWeylScalarW_def (x : M) :
    gradWeylScalarW g o x =
      Complex.ofRealCLM.comp (mvfderiv I (fun y ↦ (weylScalarW g o y).re) x) +
        Complex.I • Complex.ofRealCLM.comp (mvfderiv I (fun y ↦ (weylScalarW g o y).im) x) := by rfl

@[simp, grind =] theorem gradWeylScalarW_apply (x : M) (v : TangentSpace I x) :
    gradWeylScalarW g o x v =
      (mvfderiv I (fun y ↦ (weylScalarW g o y).re) x v : ℂ) +
        Complex.I * (mvfderiv I (fun y ↦ (weylScalarW g o y).im) x v : ℂ) := by
  simp only [gradWeylScalarW_def, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]

/-- Reversing orientation conjugates `gradWeylScalarW` on real tangent vectors. -/
theorem gradWeylScalarW_neg_apply (x : M) (v : TangentSpace I x) :
    gradWeylScalarW g (-o) x v = star (gradWeylScalarW g o x v) := by
  have hre : (fun y ↦ (weylScalarW g (-o) y).re) = fun y ↦ (weylScalarW g o y).re :=
    funext fun y ↦ by simp
  have him : (fun y ↦ (weylScalarW g (-o) y).im) = (-1 : ℝ) • fun y ↦ (weylScalarW g o y).im :=
    funext fun y ↦ by simp
  rw [gradWeylScalarW_apply, gradWeylScalarW_apply, hre, him, TauCeti.mvfderiv_const_smul_field]
  simp only [_root_.smul_apply, smul_eq_mul, neg_mul, one_mul, Complex.ofReal_neg,
    Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring

/-- The **conformal Weyl 1-form** $\lambda_a = 2 w \Lambda_a + \nabla_a w$ at `x : M`. -/
def conformalWeylOneForm (x : M) : TangentSpace I x →L[ℝ] ℂ :=
  (2 * weylScalarW g o x) • (Complex.ofRealCLM.comp (g.goverNurowskiForm x)) +
    gradWeylScalarW g o x

theorem conformalWeylOneForm_def (x : M) :
    conformalWeylOneForm g o x =
      (2 * weylScalarW g o x) • (Complex.ofRealCLM.comp (g.goverNurowskiForm x)) +
        gradWeylScalarW g o x := by rfl

@[simp, grind =] theorem conformalWeylOneForm_apply (x : M) (v : TangentSpace I x) :
    conformalWeylOneForm g o x v =
      2 * weylScalarW g o x * (g.goverNurowskiForm x v : ℂ) + gradWeylScalarW g o x v := by
  simp only [conformalWeylOneForm_def, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]

/-- Reversing orientation conjugates `conformalWeylOneForm` on real tangent vectors. -/
theorem conformalWeylOneForm_neg_apply (x : M) (v : TangentSpace I x) :
    conformalWeylOneForm g (-o) x v = star (conformalWeylOneForm g o x v) := by
  simp only [conformalWeylOneForm_apply, weylScalarW_neg, gradWeylScalarW_neg_apply,
    Complex.star_def, map_add, map_mul, map_ofNat, Complex.conj_ofReal]

/-- On any Einstein metric, `conformalWeylOneForm` coincides with `gradWeylScalarW`. -/
theorem conformalWeylOneForm_eq_gradWeylScalarW_of_isEinstein {g} (hE : g.IsEinstein)
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    conformalWeylOneForm g o x = gradWeylScalarW g o x := by
  ext v; simp [conformalWeylOneForm_apply, hE.goverNurowskiForm_eq_zero x]

/-- The **complex Weyl gradient square scalar** $Z = g^{ab} (\nabla_a w)(\nabla_b w)$. -/
def weylGradSqScalar (x : M) : ℂ :=
  covectorContraction g x (gradWeylScalarW g o x) (gradWeylScalarW g o x)

theorem weylGradSqScalar_def (x : M) :
    weylGradSqScalar g o x =
      covectorContraction g x (gradWeylScalarW g o x) (gradWeylScalarW g o x) := by rfl

/-- The **conformal Kerr gradient square scalar** $z = g^{ab} \lambda_a \lambda_b$. -/
def conformalKerrGradSqScalar (x : M) : ℂ :=
  covectorContraction g x (conformalWeylOneForm g o x) (conformalWeylOneForm g o x)

theorem conformalKerrGradSqScalar_def (x : M) :
    conformalKerrGradSqScalar g o x =
      covectorContraction g x (conformalWeylOneForm g o x) (conformalWeylOneForm g o x) := by rfl

/-- Reversing orientation conjugates `weylGradSqScalar`. -/
@[simp] theorem weylGradSqScalar_neg (x : M) :
    weylGradSqScalar g (-o) x = star (weylGradSqScalar g o x) := by
  simp only [weylGradSqScalar_def, covectorContraction_def, gradWeylScalarW_neg_apply,
    Complex.star_def, map_sum, map_mul]

/-- Reversing orientation conjugates `conformalKerrGradSqScalar`. -/
@[simp] theorem conformalKerrGradSqScalar_neg (x : M) :
    conformalKerrGradSqScalar g (-o) x = star (conformalKerrGradSqScalar g o x) := by
  simp only [conformalKerrGradSqScalar_def, covectorContraction_def, conformalWeylOneForm_neg_apply,
    Complex.star_def, map_sum, map_mul]

/-- On any Einstein metric, `conformalKerrGradSqScalar` coincides with `weylGradSqScalar`. -/
theorem conformalKerrGradSqScalar_eq_weylGradSqScalar_of_isEinstein {g} (hE : g.IsEinstein)
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    conformalKerrGradSqScalar g o x = weylGradSqScalar g o x := by
  rw [conformalKerrGradSqScalar_def, weylGradSqScalar_def,
    conformalWeylOneForm_eq_gradWeylScalarW_of_isEinstein hE]

private def shiftedSelfDualWeylBilin (x : M) (a c : TangentSpace I x) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ selfDualWeyl g o x a u c v - weylScalarW g o x * selfDualMetricG g o x a u c v)
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, Complex.real_smul]; ring)
    (fun _ _ _ ↦ by simp only [map_add]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, Complex.real_smul]; ring)

/-- The **shifted self-dual Weyl contraction bilinear form**
$(\mathcal{W}_{abcd} - w \mathcal{G}_{abcd}) g^{bp} g^{dq} \alpha_p \beta_q$ at `x : M`. -/
def weylContractionBilin (x : M) (α β : TangentSpace I x →L[ℝ] ℂ) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ :=
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  LinearMap.mk₂ ℝ
    (fun a c ↦ ∑ p, ∑ q,
      (selfDualWeyl g o x a (d p) c (d q) -
        weylScalarW g o x * selfDualMetricG g o x a (d p) c (d q)) * α (b p) * β (b q))
    (fun _ _ _ ↦ by
      simp only [map_add, LinearMap.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by
      simp only [map_smul, LinearMap.smul_apply, Complex.real_smul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by
      simp only [map_add, LinearMap.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by
      simp only [map_smul, LinearMap.smul_apply, Complex.real_smul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)

theorem weylContractionBilin_def (x : M) (α β : TangentSpace I x →L[ℝ] ℂ)
    (a c : TangentSpace I x) :
    weylContractionBilin g o x α β a c =
      let b := Module.finBasis ℝ (TangentSpace I x)
      let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
      ∑ p, ∑ q,
        (selfDualWeyl g o x a (d p) c (d q) -
          weylScalarW g o x * selfDualMetricG g o x a (d p) c (d q)) * α (b p) * β (b q) := by rfl

@[simp, grind =] theorem weylContractionBilin_apply (x : M) (α β : TangentSpace I x →L[ℝ] ℂ)
    (a c : TangentSpace I x) :
    weylContractionBilin g o x α β a c =
      let b := Module.finBasis ℝ (TangentSpace I x)
      let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
      ∑ p, ∑ q,
        (selfDualWeyl g o x a (d p) c (d q) -
          weylScalarW g o x * selfDualMetricG g o x a (d p) c (d q)) * α (b p) * β (b q) := by rfl

/-- Basis-independent dual-basis evaluation of `weylContractionBilin`. -/
theorem weylContractionBilin_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (α β : TangentSpace I x →L[ℝ] ℂ)
    (a c : TangentSpace I x) :
    weylContractionBilin g o x α β a c =
      let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
      ∑ p, ∑ q,
        (selfDualWeyl g o x a (d p) c (d q) -
          weylScalarW g o x * selfDualMetricG g o x a (d p) c (d q)) * α (b p) * β (b q) := by
  have h := sum_dualBasis₂_complex_eq (g x).toBilinForm (g.nondegenerate x)
    (shiftedSelfDualWeylBilin g o x a c) (prodBilinComplex α.toLinearMap β.toLinearMap)
    (Module.finBasis ℝ (TangentSpace I x)) b
  simpa only [weylContractionBilin_def, shiftedSelfDualWeylBilin, prodBilinComplex,
    LinearMap.mk₂_apply, ContinuousLinearMap.coe_coe, mul_assoc] using h

/-- Evaluation of `weylContractionBilin` in any Lorentzian orthonormal basis `e`. -/
theorem weylContractionBilin_eq_sum_lorentzBasis (x : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (he : ∀ i j : Fin 4, g x (e i) (e j) = if i = j then lorentzSign4 i else 0)
    (α β : TangentSpace I x →L[ℝ] ℂ) (a c : TangentSpace I x) :
    weylContractionBilin g o x α β a c =
      ∑ p : Fin 4, ∑ q : Fin 4,
        (lorentzSign4 p : ℂ) * (lorentzSign4 q : ℂ) *
          (selfDualWeyl g o x a (e p) c (e q) -
            weylScalarW g o x * selfDualMetricG g o x a (e p) c (e q)) * α (e p) * β (e q) := by
  rw [weylContractionBilin_eq_sum_dualBasis g o x e α β a c]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [dualBasis_eq_lorentzBasis (g x).toBilinForm (g.nondegenerate x) e he p,
    dualBasis_eq_lorentzBasis (g x).toBilinForm (g.nondegenerate x) e he q]
  simp only [map_smul, LinearMap.smul_apply, Complex.real_smul]; ring

/-- Left `ℂ`-scalar linearity of `weylContractionBilin`. -/
@[simp] theorem weylContractionBilin_smul_left (x : M) (r : ℂ)
    (α β : TangentSpace I x →L[ℝ] ℂ) :
    weylContractionBilin g o x (r • α) β = r • weylContractionBilin g o x α β := by
  ext a c
  simp only [weylContractionBilin_apply, LinearMap.smul_apply, _root_.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Right `ℂ`-scalar linearity of `weylContractionBilin`. -/
@[simp] theorem weylContractionBilin_smul_right (x : M) (r : ℂ)
    (α β : TangentSpace I x →L[ℝ] ℂ) :
    weylContractionBilin g o x α (r • β) = r • weylContractionBilin g o x α β := by
  ext a c
  simp only [weylContractionBilin_apply, LinearMap.smul_apply, _root_.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The **Kerr Weyl-gradient obstruction bilinear form** $\Xi_{ac}$. -/
def kerrWeylGradBilin (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ :=
  weylContractionBilin g o x (gradWeylScalarW g o x) (gradWeylScalarW g o x)

theorem kerrWeylGradBilin_def (x : M) :
    kerrWeylGradBilin g o x =
      weylContractionBilin g o x (gradWeylScalarW g o x) (gradWeylScalarW g o x) := by rfl

/-- The **conformal Kerr obstruction bilinear form** $\xi_{ac}$. -/
def conformalKerrBilin (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ :=
  weylContractionBilin g o x (conformalWeylOneForm g o x) (conformalWeylOneForm g o x)

theorem conformalKerrBilin_def (x : M) :
    conformalKerrBilin g o x =
      weylContractionBilin g o x (conformalWeylOneForm g o x) (conformalWeylOneForm g o x) := by rfl

/-- Reversing orientation conjugates `kerrWeylGradBilin` on real tangent vectors. -/
theorem kerrWeylGradBilin_neg_apply (x : M) (a c : TangentSpace I x) :
    kerrWeylGradBilin g (-o) x a c = star (kerrWeylGradBilin g o x a c) := by
  simp only [kerrWeylGradBilin_def, weylContractionBilin_apply, selfDualWeyl_neg_apply,
    weylScalarW_neg, selfDualMetricG_neg_apply, gradWeylScalarW_neg_apply, Complex.star_def,
    map_sum, map_mul, map_sub]

/-- Reversing orientation conjugates `conformalKerrBilin` on real tangent vectors. -/
theorem conformalKerrBilin_neg_apply (x : M) (a c : TangentSpace I x) :
    conformalKerrBilin g (-o) x a c = star (conformalKerrBilin g o x a c) := by
  simp only [conformalKerrBilin_def, weylContractionBilin_apply, selfDualWeyl_neg_apply,
    weylScalarW_neg, selfDualMetricG_neg_apply, conformalWeylOneForm_neg_apply, Complex.star_def,
    map_sum, map_mul, map_sub]

/-- On any Einstein metric, `conformalKerrBilin` coincides with `kerrWeylGradBilin`. -/
theorem conformalKerrBilin_eq_kerrWeylGradBilin_of_isEinstein {g} (hE : g.IsEinstein)
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    conformalKerrBilin g o x = kerrWeylGradBilin g o x := by
  rw [conformalKerrBilin_def, kerrWeylGradBilin_def,
    conformalWeylOneForm_eq_gradWeylScalarW_of_isEinstein hE]

end CoreDefinitions

/-! ### 2. Local-Isometry and Open-Submanifold Naturality -/

section Naturality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {g' : ContMDiffNondegenerateMetric (I := J) (M := N)} {f : M → N}

private lemma covectorContraction_isLocalIsometry (hf : g.IsLocalIsometry g' f) {x : M}
    {α β : TangentSpace I x →L[ℝ] ℂ} {α' β' : TangentSpace J (f x) →L[ℝ] ℂ}
    (hα : ∀ v, α v = α' (mfderiv I J f x v)) (hβ : ∀ v, β v = β' (mfderiv I J f x v)) :
    covectorContraction g x α β = covectorContraction g' (f x) α' β' := by
  obtain ⟨e, he⟩ := hf.isInvertible_mfderiv x; let b := Module.finBasis ℝ (TangentSpace I x)
  rw [covectorContraction_eq_sum_dualBasis g x b α β,
    covectorContraction_eq_sum_dualBasis g' (f x) (b.map e.toLinearEquiv) α' β']
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [hα, hβ, dualBasis_isLocalIsometry hf x e he b p,
      show (b.map e.toLinearEquiv) p = mfderiv I J f x (b p) by simp [← he]]

variable [T2Space M] [T2Space N]
  (o : TauCeti.Manifold.Orientation I M (Fin 4))
  (o' : TauCeti.Manifold.Orientation J N (Fin 4))

private lemma weylContractionBilin_isLocalIsometry (hf : g.IsLocalIsometry g' f) {x : M}
    (ho : IsOrientationPreservingAt o o' f x) {α β : TangentSpace I x →L[ℝ] ℂ}
    {α' β' : TangentSpace J (f x) →L[ℝ] ℂ}
    (hα : ∀ v, α v = α' (mfderiv I J f x v)) (hβ : ∀ v, β v = β' (mfderiv I J f x v))
    (a c : TangentSpace I x) :
    weylContractionBilin g o x α β a c =
      weylContractionBilin g' o' (f x) α' β' (mfderiv I J f x a) (mfderiv I J f x c) := by
  obtain ⟨e, he⟩ := hf.isInvertible_mfderiv x; let b := Module.finBasis ℝ (TangentSpace I x)
  rw [weylContractionBilin_eq_sum_dualBasis g o x b α β a c,
    weylContractionBilin_eq_sum_dualBasis g' o' (f x) (b.map e.toLinearEquiv) α' β']
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  have hbm (k) : (b.map e.toLinearEquiv) k = mfderiv I J f x (b k) := by simp [← he]
  rw [selfDualWeyl_isLocalIsometry hf o o' ho, weylScalarW_isLocalIsometry hf o o' ho,
    selfDualMetricG_isLocalIsometry hf o o' ho, hα, hβ,
    dualBasis_isLocalIsometry hf x e he b p, dualBasis_isLocalIsometry hf x e he b q, hbm, hbm]

/-- Local isometries preserve `gradWeylScalarW` where `weylScalarA g o x ≠ 0`. -/
theorem gradWeylScalarW_isLocalIsometry (hf : g.IsLocalIsometry g' f) {x : M}
    (ho : IsOrientationPreservingAt o o' f x) (ha : weylScalarA g o x ≠ 0)
    (v : TangentSpace I x) :
    gradWeylScalarW g o x v = gradWeylScalarW g' o' (f x) (mfderiv I J f x v) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  let _ : IsManifold J 1 N := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  have hnhds : ∀ᶠ y in 𝓝 x, weylScalarW g o y = weylScalarW g' o' (f y) :=
    (eventually_isOrientationPreservingAt (hf.contMDiff.contMDiffAt.of_le (by simp)) ho).mono
      fun y hy ↦ weylScalarW_isLocalIsometry hf o o' hy
  have ha' : weylScalarA g' o' (f x) ≠ 0 := by rwa [← weylScalarA_isLocalIsometry hf o o' ho]
  have hre : (fun y ↦ (weylScalarW g o y).re) =ᶠ[𝓝 x]
      (fun z ↦ (weylScalarW g' o' z).re) ∘ f := hnhds.mono fun _ hy ↦ congrArg Complex.re hy
  have him : (fun y ↦ (weylScalarW g o y).im) =ᶠ[𝓝 x]
      (fun z ↦ (weylScalarW g' o' z).im) ∘ f := hnhds.mono fun _ hy ↦ congrArg Complex.im hy
  have hfd : MDiffAt f x := hf.contMDiff.mdifferentiableAt (by simp)
  rw [gradWeylScalarW_apply, gradWeylScalarW_apply, hre.mvfderiv_eq, him.mvfderiv_eq,
    mvfderiv_comp_apply x (mdifferentiableAt_weylScalarW_re g' o' ha') hfd v,
    mvfderiv_comp_apply x (mdifferentiableAt_weylScalarW_im g' o' ha') hfd v]

/-- Local isometries preserve `conformalWeylOneForm` where `weylScalarA g o x ≠ 0`. -/
theorem conformalWeylOneForm_isLocalIsometry (hf : g.IsLocalIsometry g' f) {x : M}
    (ho : IsOrientationPreservingAt o o' f x) (ha : weylScalarA g o x ≠ 0)
    (v : TangentSpace I x) :
    conformalWeylOneForm g o x v = conformalWeylOneForm g' o' (f x) (mfderiv I J f x v) := by
  simp only [conformalWeylOneForm_apply, weylScalarW_isLocalIsometry hf o o' ho,
    goverNurowskiForm_isLocalIsometry hf x v, gradWeylScalarW_isLocalIsometry o o' hf ho ha v]

/-- Local isometries preserve `weylGradSqScalar` where `weylScalarA g o x ≠ 0`. -/
theorem weylGradSqScalar_isLocalIsometry (hf : g.IsLocalIsometry g' f) {x : M}
    (ho : IsOrientationPreservingAt o o' f x) (ha : weylScalarA g o x ≠ 0) :
    weylGradSqScalar g o x = weylGradSqScalar g' o' (f x) :=
  covectorContraction_isLocalIsometry hf (gradWeylScalarW_isLocalIsometry o o' hf ho ha)
    (gradWeylScalarW_isLocalIsometry o o' hf ho ha)

/-- Local isometries preserve `conformalKerrGradSqScalar` where `weylScalarA g o x ≠ 0`. -/
theorem conformalKerrGradSqScalar_isLocalIsometry (hf : g.IsLocalIsometry g' f) {x : M}
    (ho : IsOrientationPreservingAt o o' f x) (ha : weylScalarA g o x ≠ 0) :
    conformalKerrGradSqScalar g o x = conformalKerrGradSqScalar g' o' (f x) :=
  covectorContraction_isLocalIsometry hf (conformalWeylOneForm_isLocalIsometry o o' hf ho ha)
    (conformalWeylOneForm_isLocalIsometry o o' hf ho ha)

/-- Local isometries preserve `kerrWeylGradBilin` where `weylScalarA g o x ≠ 0`. -/
theorem kerrWeylGradBilin_isLocalIsometry (hf : g.IsLocalIsometry g' f) {x : M}
    (ho : IsOrientationPreservingAt o o' f x) (ha : weylScalarA g o x ≠ 0)
    (a c : TangentSpace I x) :
    kerrWeylGradBilin g o x a c =
      kerrWeylGradBilin g' o' (f x) (mfderiv I J f x a) (mfderiv I J f x c) :=
  weylContractionBilin_isLocalIsometry o o' hf ho (gradWeylScalarW_isLocalIsometry o o' hf ho ha)
    (gradWeylScalarW_isLocalIsometry o o' hf ho ha) a c

/-- Local isometries preserve `conformalKerrBilin` where `weylScalarA g o x ≠ 0`. -/
theorem conformalKerrBilin_isLocalIsometry (hf : g.IsLocalIsometry g' f) {x : M}
    (ho : IsOrientationPreservingAt o o' f x) (ha : weylScalarA g o x ≠ 0)
    (a c : TangentSpace I x) :
    conformalKerrBilin g o x a c =
      conformalKerrBilin g' o' (f x) (mfderiv I J f x a) (mfderiv I J f x c) :=
  weylContractionBilin_isLocalIsometry o o' hf ho
    (conformalWeylOneForm_isLocalIsometry o o' hf ho ha)
    (conformalWeylOneForm_isLocalIsometry o o' hf ho ha) a c

end Naturality

section OpenRestriction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (o : TauCeti.Manifold.Orientation I M (Fin 4)) (U : Opens M)

/-- Restriction of `gradWeylScalarW` to an open submanifold `U`. -/
theorem gradWeylScalarW_restrictOpenTangentSpace (x : U) (v : TangentSpace I x) :
    gradWeylScalarW (g.restrictOpenTangentSpace U) (o.restrict U) x v =
      gradWeylScalarW g o x (tangentSpaceOpenEquiv (I := I) x v) := by
  have hre : (fun y : U ↦ (weylScalarW (g.restrictOpenTangentSpace U) (o.restrict U) y).re) =
      fun y : U ↦ (weylScalarW g o y).re := funext fun y ↦ by simp
  have him : (fun y : U ↦ (weylScalarW (g.restrictOpenTangentSpace U) (o.restrict U) y).im) =
      fun y : U ↦ (weylScalarW g o y).im := funext fun y ↦ by simp
  rw [gradWeylScalarW_apply, gradWeylScalarW_apply, hre, him,
    mvfderiv_comp_subtype_val U (fun y ↦ (weylScalarW g o y).re) x v,
    mvfderiv_comp_subtype_val U (fun y ↦ (weylScalarW g o y).im) x v]

/-- Restriction of `conformalWeylOneForm` to an open submanifold `U`. -/
theorem conformalWeylOneForm_restrictOpenTangentSpace (x : U) (v : TangentSpace I x) :
    conformalWeylOneForm (g.restrictOpenTangentSpace U) (o.restrict U) x v =
      conformalWeylOneForm g o x (tangentSpaceOpenEquiv (I := I) x v) := by
  simp only [conformalWeylOneForm_apply, weylScalarW_restrictOpenTangentSpace,
    goverNurowskiForm_restrictOpenTangentSpace, gradWeylScalarW_restrictOpenTangentSpace]

/-- Restriction of `weylGradSqScalar` to an open submanifold `U`. -/
@[simp] theorem weylGradSqScalar_restrictOpenTangentSpace (x : U) :
    weylGradSqScalar (g.restrictOpenTangentSpace U) (o.restrict U) x = weylGradSqScalar g o x :=
  covectorContraction_isLocalIsometry (g.isLocalIsometry_subtype_val U)
    (fun v ↦ by
      simpa [mfderiv_subtype_val] using gradWeylScalarW_restrictOpenTangentSpace g o U x v)
    (fun v ↦ by
      simpa [mfderiv_subtype_val] using gradWeylScalarW_restrictOpenTangentSpace g o U x v)

/-- Restriction of `conformalKerrGradSqScalar` to an open submanifold `U`. -/
@[simp] theorem conformalKerrGradSqScalar_restrictOpenTangentSpace (x : U) :
    conformalKerrGradSqScalar (g.restrictOpenTangentSpace U) (o.restrict U) x =
      conformalKerrGradSqScalar g o x :=
  covectorContraction_isLocalIsometry (g.isLocalIsometry_subtype_val U)
    (fun v ↦ by
      simpa [mfderiv_subtype_val] using conformalWeylOneForm_restrictOpenTangentSpace g o U x v)
    (fun v ↦ by
      simpa [mfderiv_subtype_val] using conformalWeylOneForm_restrictOpenTangentSpace g o U x v)

/-- Restriction of `kerrWeylGradBilin` to an open submanifold `U`. -/
theorem kerrWeylGradBilin_restrictOpenTangentSpace (x : U) (a c : TangentSpace I x) :
    kerrWeylGradBilin (g.restrictOpenTangentSpace U) (o.restrict U) x a c =
      kerrWeylGradBilin g o x (tangentSpaceOpenEquiv (I := I) x a)
        (tangentSpaceOpenEquiv (I := I) x c) := by
  rw [kerrWeylGradBilin_def, kerrWeylGradBilin_def]
  simpa only [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] using
    weylContractionBilin_isLocalIsometry (o.restrict U) o (g.isLocalIsometry_subtype_val U)
      (o.isOrientationPreservingAt_restrict U x)
      (fun v ↦ by
        simpa [mfderiv_subtype_val] using gradWeylScalarW_restrictOpenTangentSpace g o U x v)
      (fun v ↦ by
        simpa [mfderiv_subtype_val] using gradWeylScalarW_restrictOpenTangentSpace g o U x v) a c

/-- Restriction of `conformalKerrBilin` to an open submanifold `U`. -/
theorem conformalKerrBilin_restrictOpenTangentSpace (x : U) (a c : TangentSpace I x) :
    conformalKerrBilin (g.restrictOpenTangentSpace U) (o.restrict U) x a c =
      conformalKerrBilin g o x (tangentSpaceOpenEquiv (I := I) x a)
        (tangentSpaceOpenEquiv (I := I) x c) := by
  rw [conformalKerrBilin_def, conformalKerrBilin_def]
  simpa only [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] using
    weylContractionBilin_isLocalIsometry (o.restrict U) o (g.isLocalIsometry_subtype_val U)
      (o.isOrientationPreservingAt_restrict U x)
      (fun v ↦ by
        simpa [mfderiv_subtype_val] using conformalWeylOneForm_restrictOpenTangentSpace g o U x v)
      (fun v ↦ by
        simpa [mfderiv_subtype_val] using conformalWeylOneForm_restrictOpenTangentSpace g o U x v)
      a c

end OpenRestriction

/-! ### 3. Conformal Rescaling Laws under Nowhere-Vanishing Factors -/

section ConformalScaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
  (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0)

/-- Conformal rescaling law of `covectorContraction` under `conformalScaleNeZero`. -/
theorem covectorContraction_conformalScaleNeZero (x : M) (α β : TangentSpace I x →L[ℝ] ℂ) :
    covectorContraction g₀ x α β =
      (Θ x : ℂ) ^ 2 * covectorContraction (g₀.conformalScaleNeZero Θ hΘ hΘ_ne) x α β := by
  simp only [covectorContraction_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [dualBasis_conformalScaleNeZero g₀ Θ hΘ hΘ_ne x _ p, map_smul, Complex.real_smul,
      Complex.ofReal_pow, mul_assoc]

variable [T2Space M] (o : TauCeti.Manifold.Orientation I M (Fin 4))

private lemma weylScalarA_conformalScaleNeZero_ne_zero (hg₀ : IsLorentzianMetric 3 g₀) {x : M}
    (hW : g₀.weylScalar x ≠ 0) : weylScalarA (g₀.conformalScaleNeZero Θ hΘ hΘ_ne) o x ≠ 0 := by
  intro h0
  exact weylScalarA_ne_zero_of_isLorentzianMetric g₀ o hg₀ hW
    (by rw [weylScalarA_conformalScaleNeZero g₀ Θ hΘ hΘ_ne o x, h0, mul_zero])

/-- Conformal rescaling law of `gradWeylScalarW` under `g = g₀.conformalScaleNeZero Θ hΘ hΘ_ne`. -/
theorem gradWeylScalarW_conformalScaleNeZero {x : M}
    (ha : weylScalarA (g₀.conformalScaleNeZero Θ hΘ hΘ_ne) o x ≠ 0) :
    let g := g₀.conformalScaleNeZero Θ hΘ hΘ_ne
    gradWeylScalarW g₀ o x =
      (Θ x : ℂ) ^ 2 • ((2 * weylScalarW g o x) •
        (Complex.ofRealCLM.comp (logDerivForm (I := I) Θ x)) + gradWeylScalarW g o x) := by
  intro g
  have hre : (fun y ↦ (weylScalarW g₀ o y).re) = fun y ↦ Θ y ^ 2 * (weylScalarW g o y).re :=
    funext fun y ↦ by rw [weylScalarW_conformalScaleNeZero g₀ Θ hΘ hΘ_ne o y, re_ofReal_pow_mul]
  have him : (fun y ↦ (weylScalarW g₀ o y).im) = fun y ↦ Θ y ^ 2 * (weylScalarW g o y).im :=
    funext fun y ↦ by rw [weylScalarW_conformalScaleNeZero g₀ Θ hΘ hΘ_ne o y, im_ofReal_pow_mul]
  have hΘd : MDiffAt Θ x := (hΘ x).mdifferentiableAt (by simp)
  ext v
  rw [gradWeylScalarW_apply, hre, him,
    mvfderiv_mul_sq hΘd (hΘ_ne x) (mdifferentiableAt_weylScalarW_re g o ha),
    mvfderiv_mul_sq hΘd (hΘ_ne x) (mdifferentiableAt_weylScalarW_im g o ha)]
  simp only [_root_.smul_apply, _root_.add_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, gradWeylScalarW_apply, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_ofNat]
  conv_rhs => rw [← Complex.re_add_im (weylScalarW g o x)]
  ring

/-- Conformal rescaling law of `conformalWeylOneForm`: $\lambda_{g_0} = \Theta^2 \lambda_g$. -/
theorem conformalWeylOneForm_conformalScaleNeZero {x : M} (hW : g₀.weylScalar x ≠ 0)
    (ha : weylScalarA (g₀.conformalScaleNeZero Θ hΘ hΘ_ne) o x ≠ 0) :
    conformalWeylOneForm g₀ o x =
      (Θ x : ℂ) ^ 2 • conformalWeylOneForm (g₀.conformalScaleNeZero Θ hΘ hΘ_ne) o x := by
  have hΛ := g₀.goverNurowskiForm_conformalScaleNeZero (finrank_eq_four_of_orientation4 o)
    Θ hΘ hΘ_ne hW
  have hdw := gradWeylScalarW_conformalScaleNeZero g₀ Θ hΘ hΘ_ne o ha
  ext v
  simp only [conformalWeylOneForm_apply, _root_.smul_apply, smul_eq_mul,
    weylScalarW_conformalScaleNeZero g₀ Θ hΘ hΘ_ne o x, hΛ, _root_.sub_apply, Complex.ofReal_sub]
  have hdwv := congr($hdw v)
  simp only [_root_.smul_apply, _root_.add_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, smul_eq_mul] at hdwv
  rw [hdwv]; ring

/-- Lorentzian specialization of `conformalWeylOneForm_conformalScaleNeZero`. -/
theorem conformalWeylOneForm_conformalScaleNeZero_of_isLorentzianMetric
    (hg₀ : IsLorentzianMetric 3 g₀) {x : M} (hW : g₀.weylScalar x ≠ 0) :
    conformalWeylOneForm g₀ o x =
      (Θ x : ℂ) ^ 2 • conformalWeylOneForm (g₀.conformalScaleNeZero Θ hΘ hΘ_ne) o x :=
  conformalWeylOneForm_conformalScaleNeZero g₀ Θ hΘ hΘ_ne o hW
    (weylScalarA_conformalScaleNeZero_ne_zero g₀ Θ hΘ hΘ_ne o hg₀ hW)

/-- Conformal rescaling law of `conformalKerrGradSqScalar`: $z(g_0) = \Theta^6 z(g)$. -/
theorem conformalKerrGradSqScalar_conformalScaleNeZero {x : M} (hW : g₀.weylScalar x ≠ 0)
    (ha : weylScalarA (g₀.conformalScaleNeZero Θ hΘ hΘ_ne) o x ≠ 0) :
    conformalKerrGradSqScalar g₀ o x =
      (Θ x : ℂ) ^ 6 * conformalKerrGradSqScalar (g₀.conformalScaleNeZero Θ hΘ hΘ_ne) o x := by
  rw [conformalKerrGradSqScalar_def, conformalKerrGradSqScalar_def,
    conformalWeylOneForm_conformalScaleNeZero g₀ Θ hΘ hΘ_ne o hW ha,
    covectorContraction_conformalScaleNeZero g₀ Θ hΘ hΘ_ne,
    covectorContraction_smul_left, covectorContraction_smul_right]; ring

/-- Lorentzian specialization of `conformalKerrGradSqScalar_conformalScaleNeZero`. -/
theorem conformalKerrGradSqScalar_conformalScaleNeZero_of_isLorentzianMetric
    (hg₀ : IsLorentzianMetric 3 g₀) {x : M} (hW : g₀.weylScalar x ≠ 0) :
    conformalKerrGradSqScalar g₀ o x =
      (Θ x : ℂ) ^ 6 * conformalKerrGradSqScalar (g₀.conformalScaleNeZero Θ hΘ hΘ_ne) o x :=
  conformalKerrGradSqScalar_conformalScaleNeZero g₀ Θ hΘ hΘ_ne o hW
    (weylScalarA_conformalScaleNeZero_ne_zero g₀ Θ hΘ hΘ_ne o hg₀ hW)

/-- When `g₀` is Einstein, `weylGradSqScalar g₀ o x = Θ(x)⁶ * conformalKerrGradSqScalar g o x`. -/
theorem weylGradSqScalar_conformalScaleNeZero_of_isEinstein (hE : g₀.IsEinstein) {x : M}
    (hW : g₀.weylScalar x ≠ 0)
    (ha : weylScalarA (g₀.conformalScaleNeZero Θ hΘ hΘ_ne) o x ≠ 0) :
    weylGradSqScalar g₀ o x =
      (Θ x : ℂ) ^ 6 * conformalKerrGradSqScalar (g₀.conformalScaleNeZero Θ hΘ hΘ_ne) o x := by
  rw [← conformalKerrGradSqScalar_eq_weylGradSqScalar_of_isEinstein hE]
  exact conformalKerrGradSqScalar_conformalScaleNeZero g₀ Θ hΘ hΘ_ne o hW ha

/-- Conformal rescaling law of `weylContractionBilin`: factor `(Θ x : ℂ) ^ 2`. -/
theorem weylContractionBilin_conformalScaleNeZero (x : M) (α β : TangentSpace I x →L[ℝ] ℂ) :
    weylContractionBilin g₀ o x α β =
      (Θ x : ℂ) ^ 2 • weylContractionBilin (g₀.conformalScaleNeZero Θ hΘ hΘ_ne) o x α β := by
  have hΘC : (Θ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hΘ_ne x)
  ext a c
  simp only [weylContractionBilin_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [selfDualWeyl_conformalScaleNeZero g₀ Θ hΘ hΘ_ne o x,
    weylScalarW_conformalScaleNeZero g₀ Θ hΘ hΘ_ne o x,
    selfDualMetricG_conformalScaleNeZero g₀ Θ hΘ hΘ_ne o x,
    dualBasis_conformalScaleNeZero g₀ Θ hΘ hΘ_ne x _ p,
    dualBasis_conformalScaleNeZero g₀ Θ hΘ hΘ_ne x _ q]
  simp only [LinearMap.smul_apply, map_smul, Complex.real_smul, Complex.ofReal_pow, smul_eq_mul]
  field_simp

/-- Conformal rescaling law of `conformalKerrBilin`: $\xi_{ac}(g_0) = \Theta^6 \xi_{ac}(g)$. -/
theorem conformalKerrBilin_conformalScaleNeZero {x : M} (hW : g₀.weylScalar x ≠ 0)
    (ha : weylScalarA (g₀.conformalScaleNeZero Θ hΘ hΘ_ne) o x ≠ 0) :
    conformalKerrBilin g₀ o x =
      (Θ x : ℂ) ^ 6 • conformalKerrBilin (g₀.conformalScaleNeZero Θ hΘ hΘ_ne) o x := by
  rw [conformalKerrBilin_def, conformalKerrBilin_def,
    conformalWeylOneForm_conformalScaleNeZero g₀ Θ hΘ hΘ_ne o hW ha,
    weylContractionBilin_conformalScaleNeZero g₀ Θ hΘ hΘ_ne,
    weylContractionBilin_smul_left, weylContractionBilin_smul_right, smul_smul, smul_smul]
  congr 1; ring

/-- Lorentzian specialization of `conformalKerrBilin_conformalScaleNeZero`. -/
theorem conformalKerrBilin_conformalScaleNeZero_of_isLorentzianMetric
    (hg₀ : IsLorentzianMetric 3 g₀) {x : M} (hW : g₀.weylScalar x ≠ 0) :
    conformalKerrBilin g₀ o x =
      (Θ x : ℂ) ^ 6 • conformalKerrBilin (g₀.conformalScaleNeZero Θ hΘ hΘ_ne) o x :=
  conformalKerrBilin_conformalScaleNeZero g₀ Θ hΘ hΘ_ne o hW
    (weylScalarA_conformalScaleNeZero_ne_zero g₀ Θ hΘ hΘ_ne o hg₀ hW)

/-- When `g₀` is Einstein, `kerrWeylGradBilin g₀ o x = Θ(x)⁶ • conformalKerrBilin g o x`. -/
theorem kerrWeylGradBilin_conformalScaleNeZero_of_isEinstein (hE : g₀.IsEinstein) {x : M}
    (hW : g₀.weylScalar x ≠ 0)
    (ha : weylScalarA (g₀.conformalScaleNeZero Θ hΘ hΘ_ne) o x ≠ 0) :
    kerrWeylGradBilin g₀ o x =
      (Θ x : ℂ) ^ 6 • conformalKerrBilin (g₀.conformalScaleNeZero Θ hΘ hΘ_ne) o x := by
  rw [← conformalKerrBilin_eq_kerrWeylGradBilin_of_isEinstein hE]
  exact conformalKerrBilin_conformalScaleNeZero g₀ Θ hΘ hΘ_ne o hW ha

end ConformalScaling

/-! ### 4. Ferrando--Sáez Rank-1 and Algebraic Scalar Conditions + Conformal Invariance -/

section FerrandoSaezConditions

section RankOne

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The **Ferrando--Sáez complex rank-one real-direction condition** on a bilinear form `B`. -/
def IsComplexSymmetricRankOne (B : V →ₗ[ℝ] V →ₗ[ℝ] ℂ) : Prop :=
  ∀ a b c d : V, B a b * star (B c d) - B a c * star (B b d) = 0

theorem isComplexSymmetricRankOne_def (B : V →ₗ[ℝ] V →ₗ[ℝ] ℂ) :
    IsComplexSymmetricRankOne B ↔
      ∀ a b c d : V, B a b * star (B c d) - B a c * star (B b d) = 0 := Iff.rfl

@[simp, grind =] theorem isComplexSymmetricRankOne_iff (B : V →ₗ[ℝ] V →ₗ[ℝ] ℂ) :
    IsComplexSymmetricRankOne B ↔
      ∀ a b c d : V, B a b * star (B c d) = B a c * star (B b d) := by
  simp only [isComplexSymmetricRankOne_def, sub_eq_zero]

/-- Nonzero complex scaling preserves `IsComplexSymmetricRankOne`. -/
theorem isComplexSymmetricRankOne_smul_iff {c : ℂ} (hc : c ≠ 0) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℂ) :
    IsComplexSymmetricRankOne (c • B) ↔ IsComplexSymmetricRankOne B := by
  have hcs : c * star c ≠ 0 := mul_ne_zero hc (star_ne_zero.mpr hc)
  refine ⟨fun h a b u d ↦ ?_, fun h a b u d ↦ ?_⟩
  · have h' := h a b u d; simp only [LinearMap.smul_apply, smul_eq_mul, star_mul'] at h'
    exact (mul_eq_zero.mp (by linear_combination h' :
      c * star c * (B a b * star (B u d) - B a u * star (B b d)) = 0)).resolve_left hcs
  · simp only [LinearMap.smul_apply, smul_eq_mul, star_mul']
    linear_combination c * star c * h a b u d

/-- Entrywise complex conjugation preserves `IsComplexSymmetricRankOne`. -/
theorem isComplexSymmetricRankOne_star_iff {B B' : V →ₗ[ℝ] V →ₗ[ℝ] ℂ}
    (hB : ∀ a b, B' a b = star (B a b)) :
    IsComplexSymmetricRankOne B' ↔ IsComplexSymmetricRankOne B := by
  simp only [isComplexSymmetricRankOne_def, hB, star_star]
  refine forall₄_congr fun a b c d ↦ ?_
  rw [show star (B a b) * B c d - star (B a c) * B b d =
      star (B a b * star (B c d) - B a c * star (B b d)) by
    simp only [Complex.star_def, map_sub, map_mul, starRingEnd_self_apply], star_eq_zero]

/-- Any bilinear form `B a b = c * (φ a * φ b : ℂ)` with `φ : V → ℝ` satisfies
`IsComplexSymmetricRankOne`. -/
theorem isComplexSymmetricRankOne_of_eq_mul_real_prod {B : V →ₗ[ℝ] V →ₗ[ℝ] ℂ} (c : ℂ) (φ : V → ℝ)
    (hB : ∀ a b, B a b = c * ((φ a * φ b : ℝ) : ℂ)) : IsComplexSymmetricRankOne B :=
      fun a b u d ↦ by
  simp only [hB, Complex.ofReal_mul, Complex.star_def, map_mul, Complex.conj_ofReal]; ring

/-- Every complex multiple of the symmetric square of a real linear functional satisfies
`IsComplexSymmetricRankOne`. -/
theorem isComplexSymmetricRankOne_of_rank_one_real (c : ℂ) (φ : V →ₗ[ℝ] ℝ) :
    IsComplexSymmetricRankOne
      (LinearMap.mk₂ ℝ (fun a b ↦ c * ((φ a * φ b : ℝ) : ℂ))
        (fun _ _ _ ↦ by simp only [map_add, Complex.ofReal_mul, Complex.ofReal_add]; ring)
        (fun _ _ _ ↦ by
          simp only [map_smul, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul]; ring)
        (fun _ _ _ ↦ by simp only [map_add, Complex.ofReal_mul, Complex.ofReal_add]; ring)
        (fun _ _ _ ↦ by
          simp only [map_smul, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul]; ring)) :=
  isComplexSymmetricRankOne_of_eq_mul_real_prod c φ fun _ _ ↦ rfl

end RankOne

/-- The **Ferrando--Sáez Kerr--NUT algebraic numerator** $Z^3 \bar{w}^8$. -/
def kerrNutScalar (w Z : ℂ) : ℂ := Z ^ 3 * star w ^ 8

theorem kerrNutScalar_def (w Z : ℂ) : kerrNutScalar w Z = Z ^ 3 * star w ^ 8 := by rfl

/-- The **Ferrando--Sáez Kerr denominator** $18 \mathrm{Re}(w^3 \bar{Z}) - |Z|^2$. -/
def kerrDenomScalar (w Z : ℂ) : ℝ := 18 * (w ^ 3 * star Z).re - Complex.normSq Z

theorem kerrDenomScalar_def (w Z : ℂ) :
    kerrDenomScalar w Z = 18 * (w ^ 3 * star Z).re - Complex.normSq Z := by rfl

/-- The **Ferrando--Sáez Kerr algebraic sign condition** on `(w, Z)`. -/
def kerrSignCondition (w Z : ℂ) : Prop :=
  (kerrDenomScalar w Z ≠ 0 → (kerrNutScalar w Z).re / kerrDenomScalar w Z ^ 3 < 0) ∧
    (kerrDenomScalar w Z = 0 → (kerrNutScalar w Z).re = 0)

theorem kerrSignCondition_def (w Z : ℂ) :
    kerrSignCondition w Z ↔
      (kerrDenomScalar w Z ≠ 0 → (kerrNutScalar w Z).re / kerrDenomScalar w Z ^ 3 < 0) ∧
        (kerrDenomScalar w Z = 0 → (kerrNutScalar w Z).re = 0) := Iff.rfl

@[simp, grind =] theorem kerrSignCondition_iff (w Z : ℂ) :
    kerrSignCondition w Z ↔
      (kerrDenomScalar w Z ≠ 0 → (kerrNutScalar w Z).re / kerrDenomScalar w Z ^ 3 < 0) ∧
        (kerrDenomScalar w Z = 0 → (kerrNutScalar w Z).re = 0) := Iff.rfl

/-- Complex conjugation conjugates `kerrNutScalar`. -/
theorem kerrNutScalar_star (w Z : ℂ) :
    kerrNutScalar (star w) (star Z) = star (kerrNutScalar w Z) := by
  simp only [kerrNutScalar_def, Complex.star_def, map_mul, map_pow, starRingEnd_self_apply]

/-- Complex conjugation preserves `kerrDenomScalar`. -/
theorem kerrDenomScalar_star (w Z : ℂ) :
    kerrDenomScalar (star w) (star Z) = kerrDenomScalar w Z := by
  have hre : (star w ^ 3 * star (star Z)).re = (w ^ 3 * star Z).re := by
    rw [show star w ^ 3 * star (star Z) = star (w ^ 3 * star Z) by
      simp only [Complex.star_def, map_mul, map_pow, starRingEnd_self_apply],
      Complex.star_def, Complex.conj_re]
  rw [kerrDenomScalar_def, kerrDenomScalar_def, hre, Complex.star_def, Complex.normSq_conj]

/-- Complex conjugation preserves `kerrSignCondition`. -/
theorem kerrSignCondition_star_iff (w Z : ℂ) :
    kerrSignCondition (star w) (star Z) ↔ kerrSignCondition w Z := by
  rw [kerrSignCondition_iff, kerrSignCondition_iff, kerrDenomScalar_star, kerrNutScalar_star,
    Complex.star_def, Complex.conj_re]

/-- Weight-`34` real scaling law of `kerrNutScalar`. -/
theorem kerrNutScalar_mul (θ : ℝ) (w z : ℂ) :
    kerrNutScalar ((θ : ℂ) ^ 2 * w) ((θ : ℂ) ^ 6 * z) = (θ : ℂ) ^ 34 * kerrNutScalar w z := by
  simp only [kerrNutScalar_def, Complex.star_def, map_mul, map_pow, Complex.conj_ofReal]; ring

/-- Weight-`12` real scaling law of `kerrDenomScalar`. -/
theorem kerrDenomScalar_mul (θ : ℝ) (w z : ℂ) :
    kerrDenomScalar ((θ : ℂ) ^ 2 * w) ((θ : ℂ) ^ 6 * z) = θ ^ 12 * kerrDenomScalar w z := by
  have h1 : (((θ : ℂ) ^ 2 * w) ^ 3 * star ((θ : ℂ) ^ 6 * z)).re = θ ^ 12 * (w ^ 3 * star z).re := by
    rw [show ((θ : ℂ) ^ 2 * w) ^ 3 * star ((θ : ℂ) ^ 6 * z) = (θ : ℂ) ^ 12 * (w ^ 3 * star z) by
      simp only [Complex.star_def, map_mul, map_pow, Complex.conj_ofReal]; ring, re_ofReal_pow_mul]
  have h2 : Complex.normSq ((θ : ℂ) ^ 6 * z) = θ ^ 12 * Complex.normSq z := by
    rw [map_mul, map_pow, Complex.normSq_ofReal]; ring
  simp only [kerrDenomScalar_def, h1, h2]; ring

/-- Exact weight-`(-2)` scaling law of the Ferrando--Sáez Kerr ratio for `θ ≠ 0`. -/
theorem kerrNutScalar_re_div_kerrDenomScalar_cube_mul {θ : ℝ} (hθ : θ ≠ 0) (w z : ℂ) :
    (kerrNutScalar ((θ : ℂ) ^ 2 * w) ((θ : ℂ) ^ 6 * z)).re /
        kerrDenomScalar ((θ : ℂ) ^ 2 * w) ((θ : ℂ) ^ 6 * z) ^ 3 =
      (θ ^ 2)⁻¹ * ((kerrNutScalar w z).re / kerrDenomScalar w z ^ 3) := by
  have hnum : (kerrNutScalar ((θ : ℂ) ^ 2 * w) ((θ : ℂ) ^ 6 * z)).re =
      θ ^ 34 * (kerrNutScalar w z).re := by rw [kerrNutScalar_mul, re_ofReal_pow_mul]
  rw [hnum, kerrDenomScalar_mul, mul_pow]
  by_cases hd : kerrDenomScalar w z = 0 <;> [simp [hd]; field_simp]

/-- Scale invariance of `kerrSignCondition` under nonzero real weights `(θ², θ⁶)`. -/
theorem kerrSignCondition_mul_iff {θ : ℝ} (hθ : θ ≠ 0) (w z : ℂ) :
    kerrSignCondition ((θ : ℂ) ^ 2 * w) ((θ : ℂ) ^ 6 * z) ↔ kerrSignCondition w z := by
  have hθ12 : θ ^ 12 ≠ 0 := pow_ne_zero 12 hθ
  have hθ34 : θ ^ 34 ≠ 0 := pow_ne_zero 34 hθ
  have hinv_pos : 0 < (θ ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_ne_zero hθ)
  have hnum : (kerrNutScalar ((θ : ℂ) ^ 2 * w) ((θ : ℂ) ^ 6 * z)).re =
      θ ^ 34 * (kerrNutScalar w z).re := by rw [kerrNutScalar_mul, re_ofReal_pow_mul]
  rw [kerrSignCondition_iff, kerrSignCondition_iff,
    kerrNutScalar_re_div_kerrDenomScalar_cube_mul hθ, kerrDenomScalar_mul, hnum]
  simp only [ne_eq, mul_eq_zero, hθ12, hθ34, false_or, mul_neg_iff, hinv_pos, true_and,
    hinv_pos.not_gt, false_and, or_false]

section ConformalInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
  (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0)
  (o : TauCeti.Manifold.Orientation I M (Fin 4))

/-- Orientation-independence of `IsComplexSymmetricRankOne` for `conformalKerrBilin`. -/
theorem isComplexSymmetricRankOne_conformalKerrBilin_neg_iff (x : M) :
    IsComplexSymmetricRankOne (conformalKerrBilin g₀ (-o) x) ↔
      IsComplexSymmetricRankOne (conformalKerrBilin g₀ o x) :=
  isComplexSymmetricRankOne_star_iff (conformalKerrBilin_neg_apply g₀ o x)

/-- Orientation-independence of `kerrSignCondition` for `(weylScalarW, conformalKerrGradSqScalar)`.
-/
theorem kerrSignCondition_conformalKerr_neg_iff (x : M) :
    kerrSignCondition (weylScalarW g₀ (-o) x) (conformalKerrGradSqScalar g₀ (-o) x) ↔
      kerrSignCondition (weylScalarW g₀ o x) (conformalKerrGradSqScalar g₀ o x) := by
  rw [weylScalarW_neg, conformalKerrGradSqScalar_neg, kerrSignCondition_star_iff]

/-- Conformal invariance of `IsComplexSymmetricRankOne` for `conformalKerrBilin`. -/
theorem isComplexSymmetricRankOne_conformalKerrBilin_conformalScaleNeZero_iff {x : M}
    (hW : g₀.weylScalar x ≠ 0)
    (ha : weylScalarA (g₀.conformalScaleNeZero Θ hΘ hΘ_ne) o x ≠ 0) :
    IsComplexSymmetricRankOne (conformalKerrBilin g₀ o x) ↔
      IsComplexSymmetricRankOne (conformalKerrBilin (g₀.conformalScaleNeZero Θ hΘ hΘ_ne) o x) := by
  rw [conformalKerrBilin_conformalScaleNeZero g₀ Θ hΘ hΘ_ne o hW ha]
  exact isComplexSymmetricRankOne_smul_iff (pow_ne_zero 6 (Complex.ofReal_ne_zero.mpr (hΘ_ne x))) _

/-- Conformal equivalence of `IsComplexSymmetricRankOne` for `kerrWeylGradBilin` (Einstein `g₀`)
and `conformalKerrBilin` (`g = Θ² g₀`). -/
theorem isComplexSymmetricRankOne_kerrWeylGradBilin_conformalScaleNeZero_of_isEinstein_iff
    (hE : g₀.IsEinstein) {x : M} (hW : g₀.weylScalar x ≠ 0)
    (ha : weylScalarA (g₀.conformalScaleNeZero Θ hΘ hΘ_ne) o x ≠ 0) :
    IsComplexSymmetricRankOne (kerrWeylGradBilin g₀ o x) ↔
      IsComplexSymmetricRankOne (conformalKerrBilin (g₀.conformalScaleNeZero Θ hΘ hΘ_ne) o x) := by
  rw [← conformalKerrBilin_eq_kerrWeylGradBilin_of_isEinstein hE]
  exact isComplexSymmetricRankOne_conformalKerrBilin_conformalScaleNeZero_iff g₀ Θ hΘ hΘ_ne o hW ha

/-- Conformal invariance of `kerrSignCondition` for `(weylScalarW, conformalKerrGradSqScalar)`. -/
theorem kerrSignCondition_conformalScaleNeZero_iff {x : M} (hW : g₀.weylScalar x ≠ 0)
    (ha : weylScalarA (g₀.conformalScaleNeZero Θ hΘ hΘ_ne) o x ≠ 0) :
    kerrSignCondition (weylScalarW g₀ o x) (conformalKerrGradSqScalar g₀ o x) ↔
      kerrSignCondition (weylScalarW (g₀.conformalScaleNeZero Θ hΘ hΘ_ne) o x)
        (conformalKerrGradSqScalar (g₀.conformalScaleNeZero Θ hΘ hΘ_ne) o x) := by
  rw [weylScalarW_conformalScaleNeZero g₀ Θ hΘ hΘ_ne o x,
    conformalKerrGradSqScalar_conformalScaleNeZero g₀ Θ hΘ hΘ_ne o hW ha]
  exact kerrSignCondition_mul_iff (hΘ_ne x) _ _

/-- Conformal equivalence of `kerrSignCondition` for `(weylScalarW, weylGradSqScalar)` (Einstein
`g₀`) and `(weylScalarW, conformalKerrGradSqScalar)` (`g = Θ² g₀`). -/
theorem kerrSignCondition_conformalScaleNeZero_of_isEinstein_iff (hE : g₀.IsEinstein) {x : M}
    (hW : g₀.weylScalar x ≠ 0)
    (ha : weylScalarA (g₀.conformalScaleNeZero Θ hΘ hΘ_ne) o x ≠ 0) :
    kerrSignCondition (weylScalarW g₀ o x) (weylGradSqScalar g₀ o x) ↔
      kerrSignCondition (weylScalarW (g₀.conformalScaleNeZero Θ hΘ hΘ_ne) o x)
        (conformalKerrGradSqScalar (g₀.conformalScaleNeZero Θ hΘ hΘ_ne) o x) := by
  rw [← conformalKerrGradSqScalar_eq_weylGradSqScalar_of_isEinstein hE]
  exact kerrSignCondition_conformalScaleNeZero_iff g₀ Θ hΘ hΘ_ne o hW ha

end ConformalInvariance

end FerrandoSaezConditions

end Lorentzian

end
