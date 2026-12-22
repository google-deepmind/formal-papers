module

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.Conformal.ConformalChange
public import PaperLib.Geometry.PseudoRiemannian.Conformal.LorentzianProduct
public import TauCeti.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Geometry.Manifold.Orientation.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Self-Dual Weyl Curvature and Complex Weyl Scalars

Four-dimensional oriented pseudo-Riemannian and Lorentzian Weyl curvature algebra, complex
self-dual Weyl invariants, and conformal rescaling laws:

1. **Oriented four-dimensional metric volume form and Lorentzian frames**: constructs
   `Lorentzian.lorentzianVolumeForm g o x` on any oriented four-dimensional smooth nondegenerate
   pseudo-Riemannian manifold, proves basis-independence across positively-oriented bases,
   constructs positively-oriented Lorentzian orthonormal bases (`exists_oriented_lorentzBasis`),
   and establishes orientation-negation and conformal scaling laws.
2. **Penrose--Rindler Weyl tensor, right Hodge dual, self-dual Weyl curvature, and Weyl scalars**:
   constructs `penroseWeylTensor`, `weylRightDual`, `selfDualWeyl`, `bivectorMetricG`,
   `selfDualMetricG`, `selfDualWeylCompose`, the complex scalar invariants `weylScalarA`,
   `weylScalarB`, `weylScalarW`, and the quadratic concomitant `petrovTensorD`, proving
   basis-independence, dual-basis/orthonormal-frame contractions, and orientation-reversal
   conjugation laws.
3. **Pointwise and manifold conformal rescaling laws**: establishes pointwise (`c ≠ 0`) and
   global positive conformal (`ContMDiffNondegenerateMetric.conformalScale`) rescaling identities,
   including conformal invariance (`petrovTensorD_conformalScale`) of `petrovTensorD`.

## Main declarations

- `Lorentzian.lorentzianVolumeForm`, `Lorentzian.lorentzianVolumeForm_eq_of_orientation`,
  `Lorentzian.exists_oriented_lorentzBasis`,
  `Lorentzian.lorentzianVolumeForm_eq_det_of_lorentzBasis`,
  `Lorentzian.lorentzianVolumeForm_conformalScale_inv`.
- `Lorentzian.penroseWeylTensor`, `Lorentzian.weylRightDual`, `Lorentzian.selfDualWeyl`,
  `Lorentzian.bivectorMetricG`, `Lorentzian.selfDualMetricG`, `Lorentzian.selfDualWeylCompose`,
  `Lorentzian.weylScalarA`, `Lorentzian.weylScalarB`, `Lorentzian.weylScalarW`,
  `Lorentzian.petrovTensorD`.
- `Lorentzian.selfDualWeyl_conformalScale`, `Lorentzian.weylScalarA_conformalScale`,
  `Lorentzian.weylScalarB_conformalScale`, `Lorentzian.weylScalarW_conformalScale`,
  `Lorentzian.petrovTensorD_conformalScale`.

## References

* A. García-Parrado, *An ideal conformally covariant characterization of the Kerr conformal
  structure*, arXiv:2308.04783 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped ContDiff Manifold Matrix
open LinearMap (BilinForm)
open TauCeti.Manifold

noncomputable section

namespace Lorentzian

/-! ### 1. Multilinear & Dual-Basis Contraction Helpers -/

section LinearHelpers

private def mkQuadLinear {V α : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup α] [Module ℝ α]
    (f : V → V → V → V → α)
    (h1_add : ∀ a₁ a₂ b c d, f (a₁ + a₂) b c d = f a₁ b c d + f a₂ b c d)
    (h1_smul : ∀ (r : ℝ) a b c d, f (r • a) b c d = r • f a b c d)
    (h2_add : ∀ a b₁ b₂ c d, f a (b₁ + b₂) c d = f a b₁ c d + f a b₂ c d)
    (h2_smul : ∀ (r : ℝ) a b c d, f a (r • b) c d = r • f a b c d)
    (h3_add : ∀ a b c₁ c₂ d, f a b (c₁ + c₂) d = f a b c₁ d + f a b c₂ d)
    (h3_smul : ∀ (r : ℝ) a b c d, f a b (r • c) d = r • f a b c d)
    (h4_add : ∀ a b c d₁ d₂, f a b c (d₁ + d₂) = f a b c d₁ + f a b c d₂)
    (h4_smul : ∀ (r : ℝ) a b c d, f a b c (r • d) = r • f a b c d) :
    V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] α where
  toFun a :=
    { toFun b :=
        { toFun c :=
            { toFun d := f a b c d
              map_add' d₁ d₂ := h4_add a b c d₁ d₂
              map_smul' r d := h4_smul r a b c d }
          map_add' c₁ c₂ := by ext d; exact h3_add a b c₁ c₂ d
          map_smul' r c := by ext d; exact h3_smul r a b c d }
      map_add' b₁ b₂ := by ext c d; exact h2_add a b₁ b₂ c d
      map_smul' r b := by ext c d; exact h2_smul r a b c d }
  map_add' a₁ a₂ := by ext b c d; exact h1_add a₁ a₂ b c d
  map_smul' r a := by ext b c d; exact h1_smul r a b c d

private def complexifyQuadLinear {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℂ :=
  mkQuadLinear (fun a b c d ↦ (T a b c d : ℂ))
    (fun _ _ _ _ _ ↦ by simp) (fun _ _ _ _ _ ↦ by simp [Complex.real_smul])
    (fun _ _ _ _ _ ↦ by simp) (fun _ _ _ _ _ ↦ by simp [Complex.real_smul])
    (fun _ _ _ _ _ ↦ by simp) (fun _ _ _ _ _ ↦ by simp [Complex.real_smul])
    (fun _ _ _ _ _ ↦ by simp) (fun _ _ _ _ _ ↦ by simp [Complex.real_smul])

private lemma complexifyQuadLinear_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (a b c d : V) :
    complexifyQuadLinear T a b c d = (T a b c d : ℂ) := rfl

private def swapPairsQuadLinear {V : Type*} [AddCommGroup V] [Module ℝ V]
    (W : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℂ) : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℂ :=
  mkQuadLinear (fun h e p q ↦ W p q h e)
    (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
    (fun _ _ _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
    (fun _ _ _ _ _ ↦ by simp only [map_add]) (fun _ _ _ _ _ ↦ by simp only [map_smul])
    (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
    (fun _ _ _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
    (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
    (fun _ _ _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])

private lemma swapPairsQuadLinear_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (W : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℂ) (h e p q : V) :
    swapPairsQuadLinear W h e p q = W p q h e := rfl

private lemma update_vec4_0 {V : Type*} (v₀ a b c d : V) :
    Function.update ![v₀, b, c, d] 0 a = ![a, b, c, d] := by ext i; fin_cases i <;> rfl

private lemma update_vec4_1 {V : Type*} (v₁ a b c d : V) :
    Function.update ![a, v₁, c, d] 1 b = ![a, b, c, d] := by ext i; fin_cases i <;> rfl

private lemma update_vec4_2 {V : Type*} (v₂ a b c d : V) :
    Function.update ![a, b, v₂, d] 2 c = ![a, b, c, d] := by ext i; fin_cases i <;> rfl

private lemma update_vec4_3 {V : Type*} (v₃ a b c d : V) :
    Function.update ![a, b, c, v₃] 3 d = ![a, b, c, d] := by ext i; fin_cases i <;> rfl

private def altFourToQuadLinear {V : Type*} [AddCommGroup V] [Module ℝ V]
    (η : V [⋀^Fin 4]→ₗ[ℝ] ℝ) : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  mkQuadLinear (fun a b c d ↦ η ![a, b, c, d])
    (fun a₁ a₂ b c d ↦ by
      rw [← update_vec4_0 0 (a₁ + a₂) b c d, η.map_update_add, update_vec4_0, update_vec4_0])
    (fun r a b c d ↦ by
      rw [← update_vec4_0 0 (r • a) b c d, η.map_update_smul, update_vec4_0, smul_eq_mul])
    (fun a b₁ b₂ c d ↦ by
      rw [← update_vec4_1 0 a (b₁ + b₂) c d, η.map_update_add, update_vec4_1, update_vec4_1])
    (fun r a b c d ↦ by
      rw [← update_vec4_1 0 a (r • b) c d, η.map_update_smul, update_vec4_1, smul_eq_mul])
    (fun a b c₁ c₂ d ↦ by
      rw [← update_vec4_2 0 a b (c₁ + c₂) d, η.map_update_add, update_vec4_2, update_vec4_2])
    (fun r a b c d ↦ by
      rw [← update_vec4_2 0 a b (r • c) d, η.map_update_smul, update_vec4_2, smul_eq_mul])
    (fun a b c d₁ d₂ ↦ by
      rw [← update_vec4_3 0 a b c (d₁ + d₂), η.map_update_add, update_vec4_3, update_vec4_3])
    (fun r a b c d ↦ by
      rw [← update_vec4_3 0 a b c (r • d), η.map_update_smul, update_vec4_3, smul_eq_mul])

private lemma altFourToQuadLinear_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (η : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (a b c d : V) : altFourToQuadLinear η a b c d = η ![a, b, c, d] := rfl

private def prodBilinComplex {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f₁ f₂ : V →ₗ[ℝ] ℂ) : V →ₗ[ℝ] V →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ (fun x y ↦ f₁ x * f₂ y)
    (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [Complex.real_smul, mul_assoc])
    (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [Complex.real_smul, mul_left_comm])

private lemma dualBasis_eq_pseudoOrthonormal {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Finite ι] [DecidableEq ι] (g : BilinForm ℝ V) (hnd : g.Nondegenerate)
    (b : Module.Basis ι ℝ V) (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0) (i : ι) :
    g.dualBasis hnd b i = ε i • b i := by
  refine congrFun ((g.dualBasis_eq_iff hnd b fun k ↦ ε k • b k).2 fun k j ↦ ?_) i
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hb k j]
  split_ifs with h1 h2 h2
  · subst h1; simpa only [sq] using hε k
  · exact (h2 h1.symm).elim
  · exact (h1 h2.symm).elim
  · simp

private lemma dualBasis_scale_apply {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Finite ι] [DecidableEq ι] {g g₀ : BilinForm ℝ V} (hnd : g.Nondegenerate)
    (hnd₀ : g₀.Nondegenerate) {c : ℝ} (hc : c ≠ 0) (hscale : ∀ u v, g u v = c * g₀ u v)
    (b : Module.Basis ι ℝ V) (i : ι) :
    g.dualBasis hnd b i = c⁻¹ • g₀.dualBasis hnd₀ b i :=
  congrFun ((g.dualBasis_eq_iff hnd b fun k ↦ c⁻¹ • g₀.dualBasis hnd₀ b k).2 fun k j ↦ by
    rw [hscale, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hc,
      g₀.apply_dualBasis_left]) i

private lemma sum_dualBasis_real_eq {V ι₁ ι₂ : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (g : BilinForm ℝ V) (hnd : g.Nondegenerate) (L : BilinForm ℝ V)
    (b₁ : Module.Basis ι₁ ℝ V) (b₂ : Module.Basis ι₂ ℝ V) :
    ∑ i, L (g.dualBasis hnd b₁ i) (b₁ i) = ∑ j, L (g.dualBasis hnd b₂ j) (b₂ j) :=
  (g.metricTrace_eq_sum_dualBasis hnd L b₁).symm.trans (g.metricTrace_eq_sum_dualBasis hnd L b₂)

private lemma sum_dualBasis_complex_eq {V ι₁ ι₂ : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (g : BilinForm ℝ V) (hnd : g.Nondegenerate) (L : V →ₗ[ℝ] V →ₗ[ℝ] ℂ)
    (b₁ : Module.Basis ι₁ ℝ V) (b₂ : Module.Basis ι₂ ℝ V) :
    ∑ i, L (g.dualBasis hnd b₁ i) (b₁ i) = ∑ j, L (g.dualBasis hnd b₂ j) (b₂ j) := by
  let Lre : BilinForm ℝ V := LinearMap.mk₂ ℝ (fun u v ↦ (L u v).re)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp [Complex.real_smul])
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp [Complex.real_smul])
  let Lim : BilinForm ℝ V := LinearMap.mk₂ ℝ (fun u v ↦ (L u v).im)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp [Complex.real_smul])
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp [Complex.real_smul])
  exact Complex.ext
    (by simpa only [Complex.re_sum, Lre, LinearMap.mk₂_apply] using
      sum_dualBasis_real_eq g hnd Lre b₁ b₂)
    (by simpa only [Complex.im_sum, Lim, LinearMap.mk₂_apply] using
      sum_dualBasis_real_eq g hnd Lim b₁ b₂)

private lemma sum_dualBasis_complex_swap {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [Fintype ι] [DecidableEq ι] {g : BilinForm ℝ V} (hg : g.IsSymm)
    (hnd : g.Nondegenerate) (L : V →ₗ[ℝ] V →ₗ[ℝ] ℂ) (b : Module.Basis ι ℝ V) :
    ∑ i, L (b i) (g.dualBasis hnd b i) = ∑ i, L (g.dualBasis hnd b i) (b i) := by
  obtain ⟨e, ε, hε, he⟩ := LinearMap.BilinForm.exists_pseudoOrthonormal_basis hg hnd
  refine (sum_dualBasis_complex_eq g hnd L.flip b e).trans
    ((Finset.sum_congr rfl fun k _ ↦ ?_).trans (sum_dualBasis_complex_eq g hnd L e b))
  rw [dualBasis_eq_pseudoOrthonormal g hnd e ε hε he k]
  simp only [LinearMap.flip_apply, map_smul, LinearMap.smul_apply]

private lemma sum_dualBasis₂_real_eq {V ι₁ ι₂ : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (g : BilinForm ℝ V) (hnd : g.Nondegenerate) (Φ Ψ : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (b₁ : Module.Basis ι₁ ℝ V) (b₂ : Module.Basis ι₂ ℝ V) :
    ∑ p, ∑ q, Φ (b₁ p) (b₁ q) * Ψ (g.dualBasis hnd b₁ p) (g.dualBasis hnd b₁ q) =
      ∑ p, ∑ q, Φ (b₂ p) (b₂ q) * Ψ (g.dualBasis hnd b₂ p) (g.dualBasis hnd b₂ q) := by
  let d₁ := g.dualBasis hnd b₁; let d₂ := g.dualBasis hnd b₂
  have hq (u₁ u₂ : V) : ∑ q, Φ u₁ (b₁ q) * Ψ u₂ (d₁ q) = ∑ q, Φ u₁ (b₂ q) * Ψ u₂ (d₂ q) := by
    simpa only [LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul, mul_comm] using
      sum_dualBasis_real_eq g hnd ((Ψ u₂).smulRight (Φ u₁)) b₁ b₂
  have hp (v₁ v₂ : V) : ∑ p, Φ (b₁ p) v₁ * Ψ (d₁ p) v₂ = ∑ p, Φ (b₂ p) v₁ * Ψ (d₂ p) v₂ := by
    simpa only [LinearMap.smulRight_apply, LinearMap.smul_apply, LinearMap.flip_apply,
      smul_eq_mul, mul_comm] using
      sum_dualBasis_real_eq g hnd ((Ψ.flip v₂).smulRight (Φ.flip v₁)) b₁ b₂
  exact (Finset.sum_congr rfl fun p _ ↦ hq (b₁ p) (d₁ p)).trans
    (Finset.sum_comm.trans
      ((Finset.sum_congr rfl fun q _ ↦ hp (b₂ q) (d₂ q)).trans Finset.sum_comm))

private lemma sum_dualBasis₂_complex_eq {V ι₁ ι₂ : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (g : BilinForm ℝ V) (hnd : g.Nondegenerate) (Φ Ψ : V →ₗ[ℝ] V →ₗ[ℝ] ℂ)
    (b₁ : Module.Basis ι₁ ℝ V) (b₂ : Module.Basis ι₂ ℝ V) :
    ∑ p, ∑ q, Φ (g.dualBasis hnd b₁ p) (g.dualBasis hnd b₁ q) * Ψ (b₁ p) (b₁ q) =
      ∑ p, ∑ q, Φ (g.dualBasis hnd b₂ p) (g.dualBasis hnd b₂ q) * Ψ (b₂ p) (b₂ q) := by
  let d₁ := g.dualBasis hnd b₁; let d₂ := g.dualBasis hnd b₂
  have hq (u₁ u₂ : V) := sum_dualBasis_complex_eq g hnd (prodBilinComplex (Φ u₁) (Ψ u₂)) b₁ b₂
  have hp (v₁ v₂ : V) :=
    sum_dualBasis_complex_eq g hnd (prodBilinComplex (Φ.flip v₁) (Ψ.flip v₂)) b₁ b₂
  exact (Finset.sum_congr rfl fun p _ ↦ hq (d₁ p) (b₁ p)).trans
    (Finset.sum_comm.trans
      ((Finset.sum_congr rfl fun q _ ↦ hp (d₂ q) (b₂ q)).trans Finset.sum_comm))

private lemma sum_dualBasis₂_complex_swap {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [Fintype ι] [DecidableEq ι] {g : BilinForm ℝ V} (hg : g.IsSymm)
    (hnd : g.Nondegenerate) (Φ Ψ : V →ₗ[ℝ] V →ₗ[ℝ] ℂ) (b : Module.Basis ι ℝ V) :
    ∑ p, ∑ q, Φ (b p) (b q) * Ψ (g.dualBasis hnd b p) (g.dualBasis hnd b q) =
      ∑ p, ∑ q, Φ (g.dualBasis hnd b p) (g.dualBasis hnd b q) * Ψ (b p) (b q) := by
  let d := g.dualBasis hnd b
  have hq (u₁ u₂ : V) := sum_dualBasis_complex_swap hg hnd (prodBilinComplex (Φ u₁) (Ψ u₂)) b
  have hp (v₁ v₂ : V) :=
    sum_dualBasis_complex_swap hg hnd (prodBilinComplex (Φ.flip v₁) (Ψ.flip v₂)) b
  exact (Finset.sum_congr rfl fun p _ ↦ hq (b p) (d p)).trans
    (Finset.sum_comm.trans ((Finset.sum_congr rfl fun q _ ↦ hp (d q) (b q)).trans Finset.sum_comm))

end LinearHelpers

/-! ### 2. Oriented Four-Dimensional Metric Volume Form and Lorentzian Frames -/

section VolumeForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
private lemma finrank_ne_two_of_orientation4
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) : Module.finrank ℝ E ≠ 2 := by
  have h := o.card_eq; simp at h; omega

private lemma volumeForm_basis_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : BilinForm ℝ V) (b₁ b₂ : Module.Basis (Fin 4) ℝ V) (hb : b₁.orientation = b₂.orientation) :
    √|(B.toMatrix b₁).det| • b₁.det = √|(B.toMatrix b₂).det| • b₂.det := by
  have hpos : 0 < b₁.det b₂ := (b₁.orientation_eq_iff_det_pos b₂).mp hb
  have hdet_p : b₁.det b₂ = (b₁.toMatrix b₂).det := b₁.det_apply b₂
  have hmat_id : LinearMap.toMatrix b₂ b₁ LinearMap.id = b₁.toMatrix b₂ := by
    ext i j; simp [LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply]
  have hmat : B.toMatrix b₂ = (b₁.toMatrix b₂)ᵀ * B.toMatrix b₁ * b₁.toMatrix b₂ := by
    rw [← hmat_id, ← B.toMatrix_comp]; rfl
  set p : ℝ := (b₁.toMatrix b₂).det
  have hp_pos : 0 < p := by rwa [← hdet_p]
  have hdet_B : (B.toMatrix b₂).det = p ^ 2 * (B.toMatrix b₁).det := by
    rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
  have hsqrt : √|(B.toMatrix b₂).det| = p * √|(B.toMatrix b₁).det| := by
    rw [hdet_B, abs_mul, abs_pow, sq_abs, Real.sqrt_mul (sq_nonneg p), Real.sqrt_sq hp_pos.le]
  have hb₁_det : b₁.det = p • b₂.det := by rw [← hdet_p]; exact b₁.det.eq_smul_basis_det b₂
  rw [hsqrt, mul_comm p, ← smul_smul, ← hb₁_det]

private def canonicalOrientedBasis (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    Module.Basis (Fin 4) ℝ (TangentSpace I x) :=
  (Module.finBasisOfFinrankEq ℝ (TangentSpace I x)
    (by simpa using o.finrank_tangentSpace_eq x)).adjustToOrientation (o.orientationAt x)

private lemma orientation_canonicalOrientedBasis
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    (canonicalOrientedBasis o x).orientation = o.orientationAt x :=
  Module.Basis.orientation_adjustToOrientation _ _

section BasicVolume

variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (o : TauCeti.Manifold.Orientation I M (Fin 4))

/-- The **metric volume `4`-form** $\eta_{abcd}$ at `x : M` induced by `(g, o)`. -/
def lorentzianVolumeForm (x : M) : (TangentSpace I x) [⋀^Fin 4]→ₗ[ℝ] ℝ :=
  let b₀ := canonicalOrientedBasis o x
  √|((g x).toBilinForm.toMatrix b₀).det| • b₀.det

theorem lorentzianVolumeForm_def (x : M) :
    lorentzianVolumeForm g o x =
      √|((g x).toBilinForm.toMatrix
          ((Module.finBasisOfFinrankEq ℝ (TangentSpace I x)
            (by simpa using o.finrank_tangentSpace_eq x)).adjustToOrientation
              (o.orientationAt x))).det| •
        ((Module.finBasisOfFinrankEq ℝ (TangentSpace I x)
          (by simpa using o.finrank_tangentSpace_eq x)).adjustToOrientation
            (o.orientationAt x)).det := by rfl

/-- **Basis-independence of `lorentzianVolumeForm`** across positively-oriented bases. -/
theorem lorentzianVolumeForm_eq_of_orientation (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x)) (hb : b.orientation = o.orientationAt x) :
    lorentzianVolumeForm g o x = √|((g x).toBilinForm.toMatrix b).det| • b.det :=
  volumeForm_basis_eq (g x).toBilinForm (canonicalOrientedBasis o x) b
    ((orientation_canonicalOrientedBasis o x).trans hb.symm)

/-- Reversing the manifold orientation `o` negates `lorentzianVolumeForm`. -/
@[simp] theorem lorentzianVolumeForm_neg (x : M) :
    lorentzianVolumeForm g (-o) x = -lorentzianVolumeForm g o x := by
  let b := canonicalOrientedBasis o x
  have hb : b.orientation = o.orientationAt x := orientation_canonicalOrientedBasis o x
  let w : Fin 4 → ℝˣ := Function.update 1 0 (-1)
  let b' := b.unitsSMul w
  have hb' : b'.orientation = (-o).orientationAt x := by
    rw [TauCeti.Manifold.Orientation.orientationAt_neg, ← hb]; exact b.orientation_neg_single 0
  rw [lorentzianVolumeForm_eq_of_orientation g (-o) x b' hb',
    lorentzianVolumeForm_eq_of_orientation g o x b hb]
  have hb'_det : b'.det = -b.det := by
    ext v; simp [b', w, b.det_unitsSMul, Finset.prod_update_of_mem]
  have hw_det : (b.toMatrix b').det = -1 := by
    rw [← b.det_apply b']; dsimp only [b']
    rw [b.det_unitsSMul_self]; simp [w, Fin.prod_univ_four]
  have hmat_id : LinearMap.toMatrix b' b LinearMap.id = b.toMatrix b' := by
    ext i j; simp [LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply]
  have hmat : (g x).toBilinForm.toMatrix b' =
      (b.toMatrix b')ᵀ * (g x).toBilinForm.toMatrix b * b.toMatrix b' := by
    rw [← hmat_id, ← (g x).toBilinForm.toMatrix_comp]; rfl
  have hdet_eq : ((g x).toBilinForm.toMatrix b').det = ((g x).toBilinForm.toMatrix b).det := by
    rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hw_det]; ring
  rw [hdet_eq, hb'_det, smul_neg]

/-- Any `Fin 4` basis `e` of `TangentSpace I x` with diagonal metric pairing `lorentzSign4`
certifies pointwise Lorentzian signature `g.signature x = (3, 1)`. -/
theorem signature_eq_of_lorentzBasis (x : M) (e : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (he : ∀ i j : Fin 4, g x (e i) (e j) = if i = j then lorentzSign4 i else 0) :
    g.signature x = (3, 1) := by
  have hdim : Module.finrank ℝ (TangentSpace I x) = 4 := by
    simpa using (Module.finrank_eq_card_basis e)
  have hortho_pos : (g x).toBilinForm.iIsOrtho (fun k : Fin 3 ↦ e k.succ) := by
    rw [LinearMap.BilinForm.iIsOrtho_def]; intro i j hij
    simpa [show i.succ ≠ j.succ from fun h ↦ hij (Fin.succ_inj.mp h)] using he i.succ j.succ
  have hpos_val : ∀ k : Fin 3, 0 < (g x).toBilinForm (e k.succ) (e k.succ) := fun k ↦ by
    fin_cases k <;> simp [he, lorentzSign4_one, lorentzSign4_two, lorentzSign4_three]
  have h3 : 3 ≤ sigPos (g x).toBilinForm.toQuadraticMap := by
    simpa using LinearMap.BilinForm.card_le_sigPos_toQuadraticMap_of_iIsOrtho
      (g x).toBilinForm hortho_pos hpos_val
  have hortho_neg : (g x).toBilinForm.iIsOrtho (fun _ : Fin 1 ↦ e 0) := by
    rw [LinearMap.BilinForm.iIsOrtho_def]; intro i j hij; exact (hij (Subsingleton.elim i j)).elim
  have hneg_val : ∀ _ : Fin 1, (g x).toBilinForm (e 0) (e 0) < 0 := fun _ ↦ by
    simp [he, lorentzSign4_zero]
  have h1 : 1 ≤ sigNeg (g x).toBilinForm.toQuadraticMap := by
    simpa using LinearMap.BilinForm.card_le_sigNeg_toQuadraticMap_of_iIsOrtho
      (g x).toBilinForm hortho_neg hneg_val
  have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := (g x).toBilinForm.toQuadraticMap)
  rw [hdim] at hsum
  exact Prod.ext (by rw [ContMDiffNondegenerateMetric.signature_fst]; omega)
    (by rw [ContMDiffNondegenerateMetric.signature_snd]; omega)

/-- In any positively-oriented Lorentzian orthonormal basis `e`, `lorentzianVolumeForm g o x`
equals `e.det`. -/
theorem lorentzianVolumeForm_eq_det_of_lorentzBasis (x : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I x)) (horient : e.orientation = o.orientationAt x)
    (he : ∀ i j : Fin 4, g x (e i) (e j) = if i = j then lorentzSign4 i else 0) :
    lorentzianVolumeForm g o x = e.det := by
  rw [lorentzianVolumeForm_eq_of_orientation g o x e horient]
  have hmat : (g x).toBilinForm.toMatrix e = Matrix.diagonal lorentzSign4 := by
    ext i j; simp [LinearMap.BilinForm.toMatrix_apply, he i j, Matrix.diagonal]
  have hdet : ((g x).toBilinForm.toMatrix e).det = -1 := by
    rw [hmat, Matrix.det_diagonal, Fin.prod_univ_four, lorentzSign4_zero, lorentzSign4_one,
      lorentzSign4_two, lorentzSign4_three]; norm_num
  rw [hdet, abs_neg, abs_one, Real.sqrt_one, one_smul]

/-- Evaluated on `(e 0, e 1, e 2, e 3)` for a positively-oriented Lorentzian orthonormal basis
`e`, `lorentzianVolumeForm g o x` equals `1`. -/
theorem lorentzianVolumeForm_lorentzBasis_self (x : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I x)) (horient : e.orientation = o.orientationAt x)
    (he : ∀ i j : Fin 4, g x (e i) (e j) = if i = j then lorentzSign4 i else 0) :
    lorentzianVolumeForm g o x ![e 0, e 1, e 2, e 3] = 1 := by
  rw [lorentzianVolumeForm_eq_det_of_lorentzBasis g o x e horient he]
  have hvec : ![e 0, e 1, e 2, e 3] = (e : Fin 4 → TangentSpace I x) := by
    ext i; fin_cases i <;> rfl
  rw [hvec, e.det_self]

end BasicVolume

/-- Pointwise conformal rescaling law of `lorentzianVolumeForm`. -/
theorem lorentzianVolumeForm_scale_pointwise {g g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) {x : M} {c : ℝ}
    (hc : c ≠ 0) (hscale : ∀ u v, g x u v = c ^ 2 * g₀ x u v) :
    lorentzianVolumeForm g o x = (c ^ 4) • lorentzianVolumeForm g₀ o x := by
  let b := canonicalOrientedBasis o x
  have hb : b.orientation = o.orientationAt x := orientation_canonicalOrientedBasis o x
  rw [lorentzianVolumeForm_eq_of_orientation g o x b hb,
    lorentzianVolumeForm_eq_of_orientation g₀ o x b hb]
  have hbilin : (g x).toBilinForm = (c ^ 2) • (g₀ x).toBilinForm := by ext u v; exact hscale u v
  have hdet : ((g x).toBilinForm.toMatrix b).det =
      c ^ 8 * ((g₀ x).toBilinForm.toMatrix b).det := by
    rw [hbilin, map_smul, Matrix.det_smul, Fintype.card_fin]; ring
  have hc4 : 0 ≤ c ^ 4 := by positivity
  have hc8 : c ^ 8 = (c ^ 4) ^ 2 := by ring
  rw [hdet, abs_mul, hc8, abs_of_nonneg (sq_nonneg (c ^ 4)),
    Real.sqrt_mul (sq_nonneg (c ^ 4)), Real.sqrt_sq hc4, mul_smul]

/-- Inverse pointwise conformal rescaling law of `lorentzianVolumeForm`. -/
theorem lorentzianVolumeForm_scale_pointwise_inv
    {g g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) {x : M} {c : ℝ}
    (hc : c ≠ 0) (hscale : ∀ u v, g x u v = c ^ 2 * g₀ x u v) :
    lorentzianVolumeForm g₀ o x = (c ^ 4)⁻¹ • lorentzianVolumeForm g o x := by
  rw [lorentzianVolumeForm_scale_pointwise o hc hscale, inv_smul_smul₀ (pow_ne_zero 4 hc)]

/-- Conformal rescaling law of `lorentzianVolumeForm` for `g₀.conformalScale Θ hΘ hΘ_pos`. -/
theorem lorentzianVolumeForm_conformalScale (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x)
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    lorentzianVolumeForm (g₀.conformalScale Θ hΘ hΘ_pos) o x =
      (Θ x ^ 4) • lorentzianVolumeForm g₀ o x :=
  lorentzianVolumeForm_scale_pointwise o (hΘ_pos x).ne' (g₀.conformalScale_apply Θ hΘ hΘ_pos x)

/-- Inverse conformal rescaling law of `lorentzianVolumeForm` for
`g₀.conformalScale Θ hΘ hΘ_pos`. -/
theorem lorentzianVolumeForm_conformalScale_inv
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
    (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x)
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    lorentzianVolumeForm g₀ o x =
      (Θ x ^ 4)⁻¹ • lorentzianVolumeForm (g₀.conformalScale Θ hΘ hΘ_pos) o x :=
  lorentzianVolumeForm_scale_pointwise_inv o (hΘ_pos x).ne' (g₀.conformalScale_apply Θ hΘ hΘ_pos x)

/-- Every `ads2H2Metric a b` has global four-dimensional Lorentzian signature `(3, 1)`. -/
theorem isLorentzianMetric_ads2H2Metric (a b : ℝ) : IsLorentzianMetric 3 (ads2H2Metric a b) :=
  (isLorentzianMetric_iff 3 (ads2H2Metric a b)).mpr fun x ↦
    signature_eq_of_lorentzBasis (ads2H2Metric a b) x (ads2H2Basis a b x)
      (ads2H2Metric_basis a b x)

/-- **Existence of a positively-oriented Lorentzian orthonormal basis** at every point `x : M` of
an oriented four-dimensional Lorentzian manifold `(M, g, o)`. -/
theorem exists_oriented_lorentzBasis
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hg : IsLorentzianMetric 3 g)
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    ∃ e : Module.Basis (Fin 4) ℝ (TangentSpace I x),
      e.orientation = o.orientationAt x ∧
        ∀ i j : Fin 4, g x (e i) (e j) = if i = j then lorentzSign4 i else 0 := by
  have hgx : g.signature x = (3, 1) := (isLorentzianMetric_iff 3 g).mp hg x
  have hdim : Module.finrank ℝ (TangentSpace I x) = 4 := by simpa using o.finrank_tangentSpace_eq x
  obtain ⟨b₀, ε₀, hε₀, hb₀⟩ :=
    LinearMap.BilinForm.exists_pseudoOrthonormal_basis (g.symm x) (g.nondegenerate x)
  let eqv := finCongr hdim
  let b₁ : Module.Basis (Fin 4) ℝ (TangentSpace I x) := b₀.reindex eqv
  let ε₁ : Fin 4 → ℝ := fun i ↦ ε₀ (eqv.symm i)
  have hε₁ (i : Fin 4) : ε₁ i = 1 ∨ ε₁ i = -1 := sq_eq_one_iff.mp (hε₀ (eqv.symm i))
  have hb₁ (i j : Fin 4) : g x (b₁ i) (b₁ j) = if i = j then ε₁ i else 0 := by
    simpa [b₁, ε₁, Equiv.apply_eq_iff_eq] using hb₀ (eqv.symm i) (eqv.symm j)
  let Sneg : Finset (Fin 4) := Finset.univ.filter (fun i ↦ ε₁ i < 0)
  let Spos : Finset (Fin 4) := Finset.univ.filter (fun i ↦ 0 < ε₁ i)
  have hcard_neg : Sneg.card ≤ 1 := by
    have hortho : (g x).toBilinForm.iIsOrtho (fun i : Sneg ↦ b₁ i.val) := by
      rw [LinearMap.BilinForm.iIsOrtho_def]; intro i j hij
      simpa [show i.val ≠ j.val from fun h ↦ hij (Subtype.ext h)] using hb₁ i.val j.val
    have hc := LinearMap.BilinForm.card_le_sigNeg_toQuadraticMap_of_iIsOrtho (g x).toBilinForm
      hortho fun i ↦ by simpa [hb₁] using (Finset.mem_filter.mp i.property).2
    have hsig : sigNeg (g x).toBilinForm.toQuadraticMap = 1 := by
      rw [← ContMDiffNondegenerateMetric.signature_snd g x, hgx]
    simpa [hsig] using hc
  have hcard_pos : Spos.card ≤ 3 := by
    have hortho : (g x).toBilinForm.iIsOrtho (fun i : Spos ↦ b₁ i.val) := by
      rw [LinearMap.BilinForm.iIsOrtho_def]; intro i j hij
      simpa [show i.val ≠ j.val from fun h ↦ hij (Subtype.ext h)] using hb₁ i.val j.val
    have hc := LinearMap.BilinForm.card_le_sigPos_toQuadraticMap_of_iIsOrtho (g x).toBilinForm
      hortho fun i ↦ by simpa [hb₁] using (Finset.mem_filter.mp i.property).2
    have hsig : sigPos (g x).toBilinForm.toQuadraticMap = 3 := by
      rw [← ContMDiffNondegenerateMetric.signature_fst g x, hgx]
    simpa [hsig] using hc
  have hdisj : Disjoint Sneg Spos := by
    rw [Finset.disjoint_left]; intro i hi₁ hi₂
    linarith [(Finset.mem_filter.mp hi₁).2, (Finset.mem_filter.mp hi₂).2]
  have hunion : Sneg ∪ Spos = Finset.univ := by
    ext i; simp only [Sneg, Spos, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    rcases hε₁ i with h | h <;> [right; left] <;> linarith
  have hsum_cards : Sneg.card + Spos.card = 4 := by
    have h := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at h; exact h.symm
  obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp (show Sneg.card = 1 by omega)
  have hi₀_mem : i₀ ∈ Sneg := hi₀_eq ▸ Finset.mem_singleton_self i₀
  have hi₀_val : ε₁ i₀ = -1 :=
    (hε₁ i₀).resolve_left fun h ↦ by linarith [(Finset.mem_filter.mp hi₀_mem).2]
  have hother_val {i : Fin 4} (hi : i ≠ i₀) : ε₁ i = 1 :=
    (hε₁ i).resolve_right fun h ↦
      hi (Finset.mem_singleton.mp (hi₀_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, by linarith⟩))
  let b₂ : Module.Basis (Fin 4) ℝ (TangentSpace I x) := b₁.reindex (Equiv.swap 0 i₀)
  have hb₂ (i j : Fin 4) : g x (b₂ i) (b₂ j) = if i = j then lorentzSign4 i else 0 := by
    simp only [b₂, Module.Basis.coe_reindex, Function.comp_apply, Equiv.symm_swap, hb₁,
      Equiv.apply_eq_iff_eq]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      by_cases hi0 : i = 0
      · subst hi0; simp [hi₀_val, lorentzSign4_zero]
      · have hswap_ne : Equiv.swap 0 i₀ i ≠ i₀ := fun h ↦
          hi0 ((Equiv.swap 0 i₀).injective (h.trans (Equiv.swap_apply_left 0 i₀).symm))
        rw [hother_val hswap_ne]
        fin_cases i <;> simp_all [lorentzSign4_one, lorentzSign4_two, lorentzSign4_three]
    · simp [hij]
  let e := b₂.adjustToOrientation (o.orientationAt x)
  refine ⟨e, b₂.orientation_adjustToOrientation (o.orientationAt x), fun i j ↦ ?_⟩
  have hnot_neg (k : Fin 4) (hk : b₂ k = -b₂ k) : False := by
    have h2 : (2 : ℝ) • b₂ k = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hk
    exact b₂.ne_zero k ((smul_eq_zero.mp h2).resolve_left two_ne_zero)
  rcases b₂.adjustToOrientation_apply_eq_or_eq_neg (o.orientationAt x) i with hi | hi <;>
    rcases b₂.adjustToOrientation_apply_eq_or_eq_neg (o.orientationAt x) j with hj | hj
  · dsimp only [e]; rw [hi, hj, hb₂]
  · dsimp only [e]; rw [hi, hj, map_neg]
    by_cases hij : i = j
    · subst hij; exact (hnot_neg i (hi.symm.trans hj)).elim
    · simp [hb₂ i j, hij]
  · dsimp only [e]; rw [hi, hj, map_neg, _root_.neg_apply]
    by_cases hij : i = j
    · subst hij; exact (hnot_neg i (hj.symm.trans hi)).elim
    · simp [hb₂ i j, hij]
  · dsimp only [e]; rw [hi, hj, map_neg, map_neg, _root_.neg_apply, neg_neg, hb₂]

/-! ### 3. Penrose--Rindler Weyl Tensor, Self-Dual Weyl Curvature, and Weyl Scalars -/

omit [FiniteDimensional ℝ E] in
/-- The **metric bivector `(0, 4)`-tensor** $G_{abcd} = g_{ac} g_{bd} - g_{ad} g_{bc}$ at `x`. -/
def bivectorMetricG (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  mkQuadLinear (fun a b c d ↦ g x a c * g x b d - g x a d * g x b c)
    (fun _ _ _ _ _ ↦ by simp only [map_add, _root_.add_apply]; ring)
    (fun _ _ _ _ _ ↦ by simp only [map_smul, _root_.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ _ _ ↦ by simp only [map_add, _root_.add_apply]; ring)
    (fun _ _ _ _ _ ↦ by simp only [map_smul, _root_.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ _ _ ↦ by simp only [map_add]; ring)
    (fun _ _ _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring)
    (fun _ _ _ _ _ ↦ by simp only [map_add]; ring)
    (fun _ _ _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring)

omit [FiniteDimensional ℝ E] in
theorem bivectorMetricG_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (a b c d : TangentSpace I x) :
    bivectorMetricG g x a b c d = g x a c * g x b d - g x a d * g x b c := by rfl

omit [FiniteDimensional ℝ E] in
@[simp, grind =] theorem bivectorMetricG_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (a b c d : TangentSpace I x) :
    bivectorMetricG g x a b c d = g x a c * g x b d - g x a d * g x b c := by rfl

omit [FiniteDimensional ℝ E] in
/-- First-pair antisymmetry of `bivectorMetricG`. -/
theorem bivectorMetricG_antisymm_first (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (a b c d : TangentSpace I x) :
    bivectorMetricG g x a b c d = -bivectorMetricG g x b a c d := by
  simp only [bivectorMetricG_apply]; ring

omit [FiniteDimensional ℝ E] in
/-- Last-pair antisymmetry of `bivectorMetricG`. -/
theorem bivectorMetricG_antisymm_last (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (a b c d : TangentSpace I x) :
    bivectorMetricG g x a b c d = -bivectorMetricG g x a b d c := by
  simp only [bivectorMetricG_apply]; ring

omit [FiniteDimensional ℝ E] in
/-- Pointwise rescaling law of `bivectorMetricG`. -/
theorem bivectorMetricG_scale_pointwise {g g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {x : M} {c : ℝ} (hc : c ≠ 0) (hscale : ∀ u v, g x u v = c ^ 2 * g₀ x u v) :
    bivectorMetricG g₀ x = (c ^ 4)⁻¹ • bivectorMetricG g x := by
  ext a u w z; simp only [LinearMap.smul_apply, smul_eq_mul, bivectorMetricG_apply, hscale]
  field_simp

omit [FiniteDimensional ℝ E] in
/-- Conformal rescaling law of `bivectorMetricG`. -/
theorem bivectorMetricG_conformalScale (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x) (x : M) :
    bivectorMetricG g₀ x = (Θ x ^ 4)⁻¹ • bivectorMetricG (g₀.conformalScale Θ hΘ hΘ_pos) x :=
  bivectorMetricG_scale_pointwise (hΘ_pos x).ne' (g₀.conformalScale_apply Θ hΘ hΘ_pos x)

/-- The **complex self-dual bivector metric tensor**
$\mathcal{G}_{abcd} = \frac{1}{2}(-i \eta_{abcd} + G_{abcd})$ at `x`. -/
def selfDualMetricG (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ :=
  (1 / 2 : ℂ) •
    ((-Complex.I) • complexifyQuadLinear (altFourToQuadLinear (lorentzianVolumeForm g o x)) +
      complexifyQuadLinear (bivectorMetricG g x))

theorem selfDualMetricG_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) (a b c d : TangentSpace I x) :
    selfDualMetricG g o x a b c d =
      (1 / 2 : ℂ) * (-Complex.I * (lorentzianVolumeForm g o x ![a, b, c, d] : ℂ) +
        (bivectorMetricG g x a b c d : ℂ)) := by
  simp only [selfDualMetricG, LinearMap.smul_apply, LinearMap.add_apply,
    complexifyQuadLinear_apply, altFourToQuadLinear_apply, smul_eq_mul]

@[simp, grind =] theorem selfDualMetricG_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) (a b c d : TangentSpace I x) :
    selfDualMetricG g o x a b c d =
      (1 / 2 : ℂ) * (-Complex.I * (lorentzianVolumeForm g o x ![a, b, c, d] : ℂ) +
        (bivectorMetricG g x a b c d : ℂ)) :=
  selfDualMetricG_def g o x a b c d

/-- Reversing orientation conjugates `selfDualMetricG` on real tangent vectors. -/
theorem selfDualMetricG_neg_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) (a b c d : TangentSpace I x) :
    selfDualMetricG g (-o) x a b c d = star (selfDualMetricG g o x a b c d) := by
  rw [selfDualMetricG_def, selfDualMetricG_def, lorentzianVolumeForm_neg]
  simp only [_root_.neg_apply, Complex.ofReal_neg, Complex.star_def, map_mul, map_add, map_neg,
    map_div₀, map_one, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring

/-- Pointwise rescaling law of `selfDualMetricG`. -/
theorem selfDualMetricG_scale_pointwise {g g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) {x : M} {c : ℝ} (hc : c ≠ 0)
    (hscale : ∀ u v, g x u v = c ^ 2 * g₀ x u v) :
    selfDualMetricG g₀ o x = ((c : ℂ) ^ 4)⁻¹ • selfDualMetricG g o x := by
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  ext a u w z
  have hbg := congr($(bivectorMetricG_scale_pointwise hc hscale) a u w z)
  simp only [LinearMap.smul_apply, smul_eq_mul] at hbg
  rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    smul_eq_mul, selfDualMetricG_def, selfDualMetricG_def,
    lorentzianVolumeForm_scale_pointwise_inv o hc hscale, hbg]
  simp only [_root_.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_pow]; field_simp

/-- Conformal rescaling law of `selfDualMetricG`. -/
theorem selfDualMetricG_conformalScale (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x)
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    selfDualMetricG g₀ o x =
      ((Θ x : ℂ) ^ 4)⁻¹ • selfDualMetricG (g₀.conformalScale Θ hΘ hΘ_pos) o x :=
  selfDualMetricG_scale_pointwise o (hΘ_pos x).ne' (g₀.conformalScale_apply Θ hΘ hΘ_pos x)

end VolumeForm

section SelfDualWeylTensors

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

section CoreTensors

variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (o : TauCeti.Manifold.Orientation I M (Fin 4))

/-- The **Penrose--Rindler lowered `(0, 4)` Weyl curvature tensor**
`penroseWeylTensor g x = -g.weylTensor g.leviCivitaConnection x`. -/
def penroseWeylTensor (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  -g.weylTensor g.leviCivitaConnection x

theorem penroseWeylTensor_def (x : M) :
    penroseWeylTensor g x = -g.weylTensor g.leviCivitaConnection x := by rfl

@[simp, grind =] theorem penroseWeylTensor_apply (x : M) (a b c d : TangentSpace I x) :
    penroseWeylTensor g x a b c d = -g.weylTensor g.leviCivitaConnection x a b c d := by rfl

/-- Away from dimension `2`, `penroseWeylTensor g x` is an algebraic Weyl tensor. -/
theorem isAlgebraicWeyl_penroseWeylTensor (hn : Module.finrank ℝ E ≠ 2) (x : M) :
    (g x).toBilinForm.IsAlgebraicWeyl (g.nondegenerate x) (penroseWeylTensor g x) := by
  rw [penroseWeylTensor_def, show -g.weylTensor g.leviCivitaConnection x =
    (-1 : ℝ) • g.weylTensor g.leviCivitaConnection x by ext; simp]
  exact (g.isAlgebraicWeyl_weylTensor hn x).smul (-1 : ℝ)

/-- First Bianchi identity for `penroseWeylTensor g x`. -/
theorem penroseWeylTensor_cyclic_eq_zero (x : M) (u v w z : TangentSpace I x) :
    penroseWeylTensor g x u v w z + penroseWeylTensor g x v w u z +
      penroseWeylTensor g x w u v z = 0 := by
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  have hc := hlc.isMetricCompatible.weylTensor_cyclic_eq_zero hlc.torsion x u v w z
  simp only [penroseWeylTensor_apply]; linarith

/-- The **right Hodge dual** $W^*_{abcd} = \frac{1}{2}\eta_{cdpq} g^{pr} g^{qs} W_{abrs}$ of
`penroseWeylTensor g x`. -/
def weylRightDual (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  let η := altFourToQuadLinear (lorentzianVolumeForm g o x)
  let W := penroseWeylTensor g x
  mkQuadLinear (fun u v w z ↦ (1 / 2 : ℝ) * ∑ p, ∑ q, η w z (b p) (b q) * W u v (d p) (d q))
    (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, mul_add, Finset.sum_add_distrib])
    (fun _ _ _ _ _ ↦ by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, mul_add, Finset.sum_add_distrib])
    (fun _ _ _ _ _ ↦ by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ _ _ ↦ by
      simp only [map_add, LinearMap.add_apply, add_mul, Finset.sum_add_distrib, mul_add])
    (fun _ _ _ _ _ ↦ by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ _ _ ↦ by
      simp only [map_add, LinearMap.add_apply, add_mul, Finset.sum_add_distrib, mul_add])
    (fun _ _ _ _ _ ↦ by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)

theorem weylRightDual_def (x : M) (a b c d : TangentSpace I x) :
    weylRightDual g o x a b c d =
      let e := Module.finBasis ℝ (TangentSpace I x)
      let ed := (g x).toBilinForm.dualBasis (g.nondegenerate x) e
      (1 / 2 : ℝ) * ∑ p, ∑ q,
        lorentzianVolumeForm g o x ![c, d, e p, e q] *
          penroseWeylTensor g x a b (ed p) (ed q) := by rfl

/-- Reversing orientation negates `weylRightDual`. -/
@[simp] theorem weylRightDual_neg (x : M) : weylRightDual g (-o) x = -weylRightDual g o x := by
  ext a b c d
  simp only [LinearMap.neg_apply, weylRightDual_def, lorentzianVolumeForm_neg,
    _root_.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg]

/-- The **complex self-dual Weyl curvature tensor**
$\mathcal{W}_{abcd} = \frac{1}{2}(W_{abcd} - i W^*_{abcd})$ at `x : M`. -/
def selfDualWeyl (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ :=
  (1 / 2 : ℂ) • (complexifyQuadLinear (penroseWeylTensor g x) -
    Complex.I • complexifyQuadLinear (weylRightDual g o x))

theorem selfDualWeyl_def (x : M) (a b c d : TangentSpace I x) :
    selfDualWeyl g o x a b c d =
      (1 / 2 : ℂ) * ((penroseWeylTensor g x a b c d : ℂ) -
        Complex.I * (weylRightDual g o x a b c d : ℂ)) := by
  simp only [selfDualWeyl, LinearMap.smul_apply, LinearMap.sub_apply, complexifyQuadLinear_apply,
    smul_eq_mul]

@[simp, grind =] theorem selfDualWeyl_apply (x : M) (a b c d : TangentSpace I x) :
    selfDualWeyl g o x a b c d =
      (1 / 2 : ℂ) * ((penroseWeylTensor g x a b c d : ℂ) -
        Complex.I * (weylRightDual g o x a b c d : ℂ)) :=
  selfDualWeyl_def g o x a b c d

/-- Reversing orientation conjugates `selfDualWeyl` on real tangent vectors. -/
theorem selfDualWeyl_neg_apply (x : M) (a b c d : TangentSpace I x) :
    selfDualWeyl g (-o) x a b c d = star (selfDualWeyl g o x a b c d) := by
  rw [selfDualWeyl_def, selfDualWeyl_def, weylRightDual_neg]
  simp only [LinearMap.neg_apply, Complex.ofReal_neg, Complex.star_def, map_mul, map_sub,
    map_div₀, map_one, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring

/-- The **quadratic self-dual Weyl contraction**
$(\mathcal{W} \circ \mathcal{W})_{abhe} = \mathcal{W}_{abcd} g^{cp} g^{dq} \mathcal{W}_{pqhe}$ at
`x`. -/
def selfDualWeylCompose (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ :=
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  let W := selfDualWeyl g o x
  mkQuadLinear (fun a u h e ↦ ∑ p, ∑ q, W a u (d p) (d q) * W (b p) (b q) h e)
    (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ _ _ ↦ by
      simp only [map_smul, LinearMap.smul_apply, Complex.real_smul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ _ _ ↦ by
      simp only [map_smul, LinearMap.smul_apply, Complex.real_smul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, mul_add, Finset.sum_add_distrib])
    (fun _ _ _ _ _ ↦ by
      simp only [map_smul, LinearMap.smul_apply, Complex.real_smul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ _ _ ↦ by simp only [map_add, mul_add, Finset.sum_add_distrib])
    (fun _ _ _ _ _ ↦ by
      simp only [map_smul, Complex.real_smul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)

theorem selfDualWeylCompose_def (x : M) (a b h e : TangentSpace I x) :
    selfDualWeylCompose g o x a b h e =
      let eb := Module.finBasis ℝ (TangentSpace I x)
      let ed := (g x).toBilinForm.dualBasis (g.nondegenerate x) eb
      ∑ p, ∑ q,
        selfDualWeyl g o x a b (ed p) (ed q) * selfDualWeyl g o x (eb p) (eb q) h e := by rfl

/-- Reversing orientation conjugates `selfDualWeylCompose` on real tangent vectors. -/
theorem selfDualWeylCompose_neg_apply (x : M) (a b h e : TangentSpace I x) :
    selfDualWeylCompose g (-o) x a b h e = star (selfDualWeylCompose g o x a b h e) := by
  simp only [selfDualWeylCompose_def, selfDualWeyl_neg_apply, Complex.star_def, map_sum, map_mul]

/-- The **quadratic complex Weyl scalar** $a = \mathcal{W}_{abcd}\mathcal{W}^{abcd}$ at `x`. -/
def weylScalarA (x : M) : ℂ :=
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  ∑ i, ∑ j, ∑ k, ∑ l,
    selfDualWeyl g o x (d i) (d j) (d k) (d l) * selfDualWeyl g o x (b i) (b j) (b k) (b l)

theorem weylScalarA_def (x : M) :
    weylScalarA g o x =
      let b := Module.finBasis ℝ (TangentSpace I x)
      let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
      ∑ i, ∑ j, ∑ k, ∑ l,
        selfDualWeyl g o x (d i) (d j) (d k) (d l) *
          selfDualWeyl g o x (b i) (b j) (b k) (b l) := by rfl

/-- Reversing orientation conjugates `weylScalarA`. -/
@[simp] theorem weylScalarA_neg (x : M) : weylScalarA g (-o) x = star (weylScalarA g o x) := by
  simp only [weylScalarA_def, selfDualWeyl_neg_apply, Complex.star_def, map_sum, map_mul]

/-- The **cubic complex Weyl scalar**
$b = \mathcal{W}_{abcd} \mathcal{W}^{cd}{}_{he} \mathcal{W}^{heab}$ at `x`. -/
def weylScalarB (x : M) : ℂ :=
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n,
    selfDualWeyl g o x (d i) (d j) (b k) (b l) *
      selfDualWeyl g o x (d k) (d l) (b m) (b n) *
      selfDualWeyl g o x (d m) (d n) (b i) (b j)

theorem weylScalarB_def (x : M) :
    weylScalarB g o x =
      let b := Module.finBasis ℝ (TangentSpace I x)
      let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n,
        selfDualWeyl g o x (d i) (d j) (b k) (b l) *
          selfDualWeyl g o x (d k) (d l) (b m) (b n) *
          selfDualWeyl g o x (d m) (d n) (b i) (b j) := by rfl

/-- Reversing orientation conjugates `weylScalarB`. -/
@[simp] theorem weylScalarB_neg (x : M) : weylScalarB g (-o) x = star (weylScalarB g o x) := by
  simp only [weylScalarB_def, selfDualWeyl_neg_apply, Complex.star_def, map_sum, map_mul]

/-- The **complex Weyl eigenvalue scalar** $w = -b / (2a)$ at `x`. -/
def weylScalarW (x : M) : ℂ := -weylScalarB g o x / (2 * weylScalarA g o x)

theorem weylScalarW_def (x : M) :
    weylScalarW g o x = -weylScalarB g o x / (2 * weylScalarA g o x) := by rfl

/-- Reversing orientation conjugates `weylScalarW`. -/
@[simp] theorem weylScalarW_neg (x : M) : weylScalarW g (-o) x = star (weylScalarW g o x) := by
  simp only [weylScalarW_def, weylScalarA_neg, weylScalarB_neg, map_div₀, map_neg, map_mul,
    Complex.star_def, map_ofNat]

/-- The **Ferrando--Sáez Petrov type D concomitant tensor**
$\mathcal{D}_{abhe} = (\mathcal{W} \circ \mathcal{W})_{abhe} - \frac{a}{6}\mathcal{G}_{abhe} -
\frac{b}{a}\mathcal{W}_{abhe}$ at `x`. -/
def petrovTensorD (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ :=
  selfDualWeylCompose g o x - (weylScalarA g o x / 6) • selfDualMetricG g o x -
    (weylScalarB g o x / weylScalarA g o x) • selfDualWeyl g o x

theorem petrovTensorD_def (x : M) :
    petrovTensorD g o x =
      selfDualWeylCompose g o x - (weylScalarA g o x / 6) • selfDualMetricG g o x -
        (weylScalarB g o x / weylScalarA g o x) • selfDualWeyl g o x := by rfl

@[simp, grind =] theorem petrovTensorD_apply (x : M) (a b h e : TangentSpace I x) :
    petrovTensorD g o x a b h e =
      selfDualWeylCompose g o x a b h e - (weylScalarA g o x / 6) * selfDualMetricG g o x a b h e -
        (weylScalarB g o x / weylScalarA g o x) * selfDualWeyl g o x a b h e := by
  simp only [petrovTensorD_def, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]

/-- Reversing orientation conjugates `petrovTensorD` on real tangent vectors. -/
theorem petrovTensorD_neg_apply (x : M) (a b h e : TangentSpace I x) :
    petrovTensorD g (-o) x a b h e = star (petrovTensorD g o x a b h e) := by
  simp only [petrovTensorD_apply, selfDualWeylCompose_neg_apply, selfDualMetricG_neg_apply,
    selfDualWeyl_neg_apply, weylScalarA_neg, weylScalarB_neg, map_sub, map_mul, map_div₀,
    Complex.star_def, map_ofNat]

/-- Vanishing of `petrovTensorD` is independent of manifold orientation. -/
@[simp] theorem petrovTensorD_neg_eq_zero_iff (x : M) :
    petrovTensorD g (-o) x = 0 ↔ petrovTensorD g o x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext a b u v
    have h0 := congr($h a b u v)
    simp only [petrovTensorD_neg_apply, LinearMap.zero_apply, star_eq_zero] at h0
    simpa only [LinearMap.zero_apply] using h0
  · ext a b u v; simp only [petrovTensorD_neg_apply, h, LinearMap.zero_apply, star_zero]

end CoreTensors

/-- Basis-independent dual-basis evaluation of `weylRightDual g o x`. -/
theorem weylRightDual_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (a u c d : TangentSpace I x) :
    weylRightDual g o x a u c d =
      (1 / 2 : ℝ) * ∑ p, ∑ q,
        lorentzianVolumeForm g o x ![c, d, b p, b q] *
          penroseWeylTensor g x a u ((g x).toBilinForm.dualBasis (g.nondegenerate x) b p)
            ((g x).toBilinForm.dualBasis (g.nondegenerate x) b q) := by
  rw [weylRightDual_def]; dsimp only; congr 1
  exact sum_dualBasis₂_real_eq (g x).toBilinForm (g.nondegenerate x)
    (altFourToQuadLinear (lorentzianVolumeForm g o x) c d)
    (penroseWeylTensor g x a u) (Module.finBasis ℝ (TangentSpace I x)) b

/-- Evaluation of `weylRightDual g o x` in a Lorentzian orthonormal basis `e`. -/
theorem weylRightDual_eq_sum_lorentzBasis (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (he : ∀ i j : Fin 4, g x (e i) (e j) = if i = j then lorentzSign4 i else 0)
    (a u c d : TangentSpace I x) :
    weylRightDual g o x a u c d =
      (1 / 2 : ℝ) * ∑ p : Fin 4, ∑ q : Fin 4,
        lorentzSign4 p * lorentzSign4 q *
          lorentzianVolumeForm g o x ![c, d, e p, e q] * penroseWeylTensor g x a u (e p) (e q) := by
  rw [weylRightDual_eq_sum_dualBasis g o x e a u c d]; congr 1
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [dualBasis_eq_pseudoOrthonormal (g x).toBilinForm (g.nondegenerate x) e lorentzSign4
      lorentzSign4_sq he p,
    dualBasis_eq_pseudoOrthonormal (g x).toBilinForm (g.nondegenerate x) e lorentzSign4
      lorentzSign4_sq he q]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

/-- Basis-independent dual-basis evaluation of `selfDualWeylCompose g o x`. -/
theorem selfDualWeylCompose_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (a u h e : TangentSpace I x) :
    selfDualWeylCompose g o x a u h e =
      ∑ p, ∑ q,
        selfDualWeyl g o x a u ((g x).toBilinForm.dualBasis (g.nondegenerate x) b p)
          ((g x).toBilinForm.dualBasis (g.nondegenerate x) b q) *
          selfDualWeyl g o x (b p) (b q) h e :=
  sum_dualBasis₂_complex_eq (g x).toBilinForm (g.nondegenerate x)
    (selfDualWeyl g o x a u) (swapPairsQuadLinear (selfDualWeyl g o x) h e)
    (Module.finBasis ℝ (TangentSpace I x)) b

/-- Evaluation of `selfDualWeylCompose g o x` in a Lorentzian orthonormal basis `e`. -/
theorem selfDualWeylCompose_eq_sum_lorentzBasis
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (he : ∀ i j : Fin 4, g x (e i) (e j) = if i = j then lorentzSign4 i else 0)
    (a u h w : TangentSpace I x) :
    selfDualWeylCompose g o x a u h w =
      ∑ p : Fin 4, ∑ q : Fin 4,
        (lorentzSign4 p : ℂ) * (lorentzSign4 q : ℂ) *
          selfDualWeyl g o x a u (e p) (e q) * selfDualWeyl g o x (e p) (e q) h w := by
  rw [selfDualWeylCompose_eq_sum_dualBasis g o x e a u h w]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [dualBasis_eq_pseudoOrthonormal (g x).toBilinForm (g.nondegenerate x) e lorentzSign4
      lorentzSign4_sq he p,
    dualBasis_eq_pseudoOrthonormal (g x).toBilinForm (g.nondegenerate x) e lorentzSign4
      lorentzSign4_sq he q]
  simp only [map_smul, LinearMap.smul_apply, Complex.real_smul]; ring

/-- Basis-independent dual-basis evaluation of `weylScalarA g o x`. -/
theorem weylScalarA_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) :
    weylScalarA g o x =
      let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
      ∑ i, ∑ j, ∑ k, ∑ l,
        selfDualWeyl g o x (d i) (d j) (d k) (d l) *
          selfDualWeyl g o x (b i) (b j) (b k) (b l) := by
  let b₀ := Module.finBasis ℝ (TangentSpace I x)
  let d₀ := (g x).toBilinForm.dualBasis (g.nondegenerate x) b₀
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  let W := selfDualWeyl g o x
  have h1 : weylScalarA g o x =
      ∑ i, ∑ j, ∑ k, ∑ l, W (d₀ i) (d₀ j) (d k) (d l) * W (b₀ i) (b₀ j) (b k) (b l) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      sum_dualBasis₂_complex_eq (g x).toBilinForm (g.nondegenerate x)
        (W (d₀ i) (d₀ j)) (W (b₀ i) (b₀ j)) b₀ b
  have h2 (k l) :
      ∑ i, ∑ j, W (d₀ i) (d₀ j) (d k) (d l) * W (b₀ i) (b₀ j) (b k) (b l) =
        ∑ i, ∑ j, W (d i) (d j) (d k) (d l) * W (b i) (b j) (b k) (b l) :=
    sum_dualBasis₂_complex_eq (g x).toBilinForm (g.nondegenerate x)
      (swapPairsQuadLinear W (d k) (d l)) (swapPairsQuadLinear W (b k) (b l)) b₀ b
  rw [h1]
  calc ∑ i, ∑ j, ∑ k, ∑ l, _
      = ∑ k, ∑ l, ∑ i, ∑ j, _ :=
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans
          (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
            (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm))
    _ = ∑ k, ∑ l, ∑ i, ∑ j, W (d i) (d j) (d k) (d l) * W (b i) (b j) (b k) (b l) :=
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ h2 k l
    _ = ∑ i, ∑ j, ∑ k, ∑ l, _ :=
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans
          (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
            (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm))

/-- Equivalence of `weylScalarA` with $g^{ac} g^{be} g^{fq} g^{pd} \mathcal{W}_{abpf}
\mathcal{W}_{cedq}$. -/
theorem weylScalarA_eq_sum_dualBasis_swapped {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) :
    weylScalarA g o x =
      let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
      ∑ a, ∑ e, ∑ p, ∑ f,
        selfDualWeyl g o x (b a) (b e) (b p) (b f) *
          selfDualWeyl g o x (d a) (d e) (d p) (d f) := by
  rw [weylScalarA_eq_sum_dualBasis g o x b]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Evaluation of `weylScalarA` in a Lorentzian orthonormal basis `e`. -/
theorem weylScalarA_eq_sum_lorentzBasis (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (he : ∀ i j : Fin 4, g x (e i) (e j) = if i = j then lorentzSign4 i else 0) :
    weylScalarA g o x =
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        (lorentzSign4 i : ℂ) * (lorentzSign4 j : ℂ) *
          (lorentzSign4 k : ℂ) * (lorentzSign4 l : ℂ) *
            selfDualWeyl g o x (e i) (e j) (e k) (e l) ^ 2 := by
  rw [weylScalarA_eq_sum_dualBasis g o x e]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [dualBasis_eq_pseudoOrthonormal (g x).toBilinForm (g.nondegenerate x) e lorentzSign4
      lorentzSign4_sq he i,
    dualBasis_eq_pseudoOrthonormal (g x).toBilinForm (g.nondegenerate x) e lorentzSign4
      lorentzSign4_sq he j,
    dualBasis_eq_pseudoOrthonormal (g x).toBilinForm (g.nondegenerate x) e lorentzSign4
      lorentzSign4_sq he k,
    dualBasis_eq_pseudoOrthonormal (g x).toBilinForm (g.nondegenerate x) e lorentzSign4
      lorentzSign4_sq he l]
  simp only [map_smul, LinearMap.smul_apply, Complex.real_smul]; ring

private lemma sum4_swap {ι₁ ι₂ ι₃ ι₄ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
    {α : Type*} [AddCommMonoid α] (f : ι₁ → ι₂ → ι₃ → ι₄ → α) :
    ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans
    (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm))

/-- Expression of `weylScalarB` as the full contraction of `selfDualWeylCompose` against
`selfDualWeyl` in any finite basis `b`. -/
theorem weylScalarB_eq_sum_compose_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) :
    weylScalarB g o x =
      let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
      ∑ i, ∑ j, ∑ m, ∑ n,
        selfDualWeylCompose g o x (d i) (d j) (d m) (d n) *
          selfDualWeyl g o x (b m) (b n) (b i) (b j) := by
  let b₀ := Module.finBasis ℝ (TangentSpace I x)
  let d₀ := (g x).toBilinForm.dualBasis (g.nondegenerate x) b₀
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  let W := selfDualWeyl g o x; let C := selfDualWeylCompose g o x
  have h1 : weylScalarB g o x =
      ∑ i, ∑ j, ∑ m, ∑ n, C (d₀ i) (d₀ j) (b₀ m) (b₀ n) * W (d₀ m) (d₀ n) (b₀ i) (b₀ j) := by
    rw [weylScalarB_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sum4_swap]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    have hmul :
        ∑ k, ∑ l, W (d₀ i) (d₀ j) (b₀ k) (b₀ l) * W (d₀ k) (d₀ l) (b₀ m) (b₀ n) *
            W (d₀ m) (d₀ n) (b₀ i) (b₀ j) =
          (∑ k, ∑ l, W (d₀ i) (d₀ j) (b₀ k) (b₀ l) * W (d₀ k) (d₀ l) (b₀ m) (b₀ n)) *
            W (d₀ m) (d₀ n) (b₀ i) (b₀ j) := by
      simp only [Finset.sum_mul]
    rw [hmul]; congr 1
    exact (sum_dualBasis₂_complex_swap (g.symm x) (g.nondegenerate x)
      (W (d₀ i) (d₀ j)) (swapPairsQuadLinear W (b₀ m) (b₀ n)) b₀).trans
      (selfDualWeylCompose_eq_sum_dualBasis g o x b₀ (d₀ i) (d₀ j) (b₀ m) (b₀ n)).symm
  have h2 (i j) :
      ∑ m, ∑ n, C (d₀ i) (d₀ j) (b₀ m) (b₀ n) * W (d₀ m) (d₀ n) (b₀ i) (b₀ j) =
        ∑ m, ∑ n, C (d₀ i) (d₀ j) (d m) (d n) * W (b m) (b n) (b₀ i) (b₀ j) :=
    (sum_dualBasis₂_complex_swap (g.symm x) (g.nondegenerate x)
      (C (d₀ i) (d₀ j)) (swapPairsQuadLinear W (b₀ i) (b₀ j)) b₀).trans
      (sum_dualBasis₂_complex_eq (g x).toBilinForm (g.nondegenerate x)
        (C (d₀ i) (d₀ j)) (swapPairsQuadLinear W (b₀ i) (b₀ j)) b₀ b)
  have h3 (m n) :
      ∑ i, ∑ j, C (d₀ i) (d₀ j) (d m) (d n) * W (b m) (b n) (b₀ i) (b₀ j) =
        ∑ i, ∑ j, C (d i) (d j) (d m) (d n) * W (b m) (b n) (b i) (b j) :=
    sum_dualBasis₂_complex_eq (g x).toBilinForm (g.nondegenerate x)
      (swapPairsQuadLinear C (d m) (d n)) (W (b m) (b n)) b₀ b
  rw [h1]
  refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ h2 i j).trans ?_
  exact (sum4_swap _).trans
    ((Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ h3 m n).trans (sum4_swap _))

/-- Basis-independent dual-basis evaluation of `weylScalarB g o x` in any finite basis `b`. -/
theorem weylScalarB_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) :
    weylScalarB g o x =
      let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n,
        selfDualWeyl g o x (d i) (d j) (b k) (b l) *
          selfDualWeyl g o x (d k) (d l) (b m) (b n) *
          selfDualWeyl g o x (d m) (d n) (b i) (b j) := by
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b; let W := selfDualWeyl g o x
  rw [weylScalarB_eq_sum_compose_dualBasis g o x b]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  refine (sum_dualBasis₂_complex_swap (g.symm x) (g.nondegenerate x)
    (selfDualWeylCompose g o x (d i) (d j)) (swapPairsQuadLinear W (b i) (b j)) b).symm.trans ?_
  have hexp (m n) :
      selfDualWeylCompose g o x (d i) (d j) (b m) (b n) * W (d m) (d n) (b i) (b j) =
        ∑ k, ∑ l,
          W (d i) (d j) (b k) (b l) * W (d k) (d l) (b m) (b n) * W (d m) (d n) (b i) (b j) := by
    have hswap := sum_dualBasis₂_complex_swap (g.symm x) (g.nondegenerate x)
      (W (d i) (d j)) (swapPairsQuadLinear W (b m) (b n)) b
    simp only [swapPairsQuadLinear_apply] at hswap
    rw [selfDualWeylCompose_eq_sum_dualBasis g o x b (d i) (d j) (b m) (b n), ← hswap,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
  exact (Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ hexp m n).trans (sum4_swap _)

/-! ### 4. Pointwise & Manifold Conformal Rescaling Laws -/

section PointwiseScale

variable {g g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)}
  (o : TauCeti.Manifold.Orientation I M (Fin 4)) {x : M} {c : ℝ} (hc : c ≠ 0)
  (hscale : ∀ u v, g x u v = c ^ 2 * g₀ x u v)
  (hweyl : penroseWeylTensor g x = (c ^ 2) • penroseWeylTensor g₀ x)

include hc hscale hweyl in
/-- Pointwise rescaling law of `weylRightDual`. -/
theorem weylRightDual_scale_pointwise : weylRightDual g o x = (c ^ 2) • weylRightDual g₀ o x := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  ext a u w z
  simp only [LinearMap.smul_apply, smul_eq_mul, weylRightDual_def,
    lorentzianVolumeForm_scale_pointwise o hc hscale, hweyl, _root_.smul_apply]
  rw [← mul_assoc, mul_comm (c ^ 2) (1 / 2 : ℝ), mul_assoc]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [dualBasis_scale_apply (g.nondegenerate x) (g₀.nondegenerate x) hc2 hscale _ p,
    dualBasis_scale_apply (g.nondegenerate x) (g₀.nondegenerate x) hc2 hscale _ q]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; field_simp

include hc hscale hweyl in
/-- Pointwise rescaling law of `selfDualWeyl`. -/
theorem selfDualWeyl_scale_pointwise :
    selfDualWeyl g₀ o x = ((c : ℂ) ^ 2)⁻¹ • selfDualWeyl g o x := by
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  ext a u w z
  rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    smul_eq_mul, selfDualWeyl_def, selfDualWeyl_def,
    weylRightDual_scale_pointwise o hc hscale hweyl, hweyl]
  simp only [LinearMap.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow]; field_simp

include hc hscale hweyl in
/-- Pointwise conformal invariance of `selfDualWeylCompose`. -/
theorem selfDualWeylCompose_scale_pointwise :
    selfDualWeylCompose g₀ o x = selfDualWeylCompose g o x := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  ext a u h e; rw [selfDualWeylCompose_def, selfDualWeylCompose_def]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [selfDualWeyl_scale_pointwise o hc hscale hweyl,
    dualBasis_scale_apply (g.nondegenerate x) (g₀.nondegenerate x) hc2 hscale _ p,
    dualBasis_scale_apply (g.nondegenerate x) (g₀.nondegenerate x) hc2 hscale _ q]
  simp only [LinearMap.smul_apply, map_smul, Complex.real_smul, smul_eq_mul,
    Complex.ofReal_inv, Complex.ofReal_pow]; field_simp

include hc hscale hweyl in
/-- Pointwise rescaling law of `weylScalarA`. -/
theorem weylScalarA_scale_pointwise : weylScalarA g₀ o x = (c : ℂ) ^ 4 * weylScalarA g o x := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  simp only [weylScalarA_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [selfDualWeyl_scale_pointwise o hc hscale hweyl,
    dualBasis_scale_apply (g.nondegenerate x) (g₀.nondegenerate x) hc2 hscale _ i,
    dualBasis_scale_apply (g.nondegenerate x) (g₀.nondegenerate x) hc2 hscale _ j,
    dualBasis_scale_apply (g.nondegenerate x) (g₀.nondegenerate x) hc2 hscale _ k,
    dualBasis_scale_apply (g.nondegenerate x) (g₀.nondegenerate x) hc2 hscale _ l]
  simp only [LinearMap.smul_apply, map_smul, Complex.real_smul, smul_eq_mul,
    Complex.ofReal_inv, Complex.ofReal_pow]; field_simp

include hc hscale hweyl in
/-- Pointwise rescaling law of `weylScalarB`. -/
theorem weylScalarB_scale_pointwise : weylScalarB g₀ o x = (c : ℂ) ^ 6 * weylScalarB g o x := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  let b := Module.finBasis ℝ (TangentSpace I x)
  rw [weylScalarB_eq_sum_compose_dualBasis g₀ o x b, weylScalarB_eq_sum_compose_dualBasis g o x b]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rw [selfDualWeylCompose_scale_pointwise o hc hscale hweyl,
    selfDualWeyl_scale_pointwise o hc hscale hweyl,
    dualBasis_scale_apply (g.nondegenerate x) (g₀.nondegenerate x) hc2 hscale b i,
    dualBasis_scale_apply (g.nondegenerate x) (g₀.nondegenerate x) hc2 hscale b j,
    dualBasis_scale_apply (g.nondegenerate x) (g₀.nondegenerate x) hc2 hscale b m,
    dualBasis_scale_apply (g.nondegenerate x) (g₀.nondegenerate x) hc2 hscale b n]
  simp only [LinearMap.smul_apply, map_smul, Complex.real_smul, smul_eq_mul,
    Complex.ofReal_inv, Complex.ofReal_pow]; field_simp

include hc hscale hweyl in
/-- Pointwise rescaling law of `weylScalarW` (valid unconditionally for all `c ≠ 0`). -/
theorem weylScalarW_scale_pointwise : weylScalarW g₀ o x = (c : ℂ) ^ 2 * weylScalarW g o x := by
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  rw [weylScalarW_def, weylScalarW_def, weylScalarA_scale_pointwise o hc hscale hweyl,
    weylScalarB_scale_pointwise o hc hscale hweyl]
  by_cases ha : weylScalarA g o x = 0 <;> [simp [ha]; field_simp]

include hc hscale hweyl in
/-- Pointwise conformal invariance of `petrovTensorD` (valid unconditionally for all `c ≠ 0`). -/
theorem petrovTensorD_scale_pointwise : petrovTensorD g₀ o x = petrovTensorD g o x := by
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  ext a u h e
  rw [petrovTensorD_apply, petrovTensorD_apply,
    selfDualWeylCompose_scale_pointwise o hc hscale hweyl,
    selfDualMetricG_scale_pointwise o hc hscale,
    selfDualWeyl_scale_pointwise o hc hscale hweyl,
    weylScalarA_scale_pointwise o hc hscale hweyl,
    weylScalarB_scale_pointwise o hc hscale hweyl]
  simp only [LinearMap.smul_apply, smul_eq_mul]
  by_cases ha : weylScalarA g o x = 0 <;> [simp [ha]; field_simp]

end PointwiseScale

section ConformalScale

variable (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
  (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x)

/-- Conformal rescaling law of `penroseWeylTensor` (`dim E ≠ 2`). -/
theorem penroseWeylTensor_conformalScale (hn : Module.finrank ℝ E ≠ 2) (x : M) :
    penroseWeylTensor (g₀.conformalScale Θ hΘ hΘ_pos) x =
      (Θ x ^ 2) • penroseWeylTensor g₀ x := by
  ext u v w z
  simp only [penroseWeylTensor_apply, g₀.weylTensor_conformalScale Θ hΘ hΘ_pos hn x,
    LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Conformal rescaling law of `weylRightDual`. -/
theorem weylRightDual_conformalScale (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    weylRightDual (g₀.conformalScale Θ hΘ hΘ_pos) o x = (Θ x ^ 2) • weylRightDual g₀ o x :=
  weylRightDual_scale_pointwise o (hΘ_pos x).ne' (g₀.conformalScale_apply Θ hΘ hΘ_pos x)
    (penroseWeylTensor_conformalScale g₀ Θ hΘ hΘ_pos (finrank_ne_two_of_orientation4 o) x)

/-- Conformal rescaling law of `selfDualWeyl`. -/
theorem selfDualWeyl_conformalScale (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    selfDualWeyl g₀ o x =
      ((Θ x : ℂ) ^ 2)⁻¹ • selfDualWeyl (g₀.conformalScale Θ hΘ hΘ_pos) o x :=
  selfDualWeyl_scale_pointwise o (hΘ_pos x).ne' (g₀.conformalScale_apply Θ hΘ hΘ_pos x)
    (penroseWeylTensor_conformalScale g₀ Θ hΘ hΘ_pos (finrank_ne_two_of_orientation4 o) x)

/-- Conformal invariance of `selfDualWeylCompose`. -/
theorem selfDualWeylCompose_conformalScale (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    selfDualWeylCompose g₀ o x = selfDualWeylCompose (g₀.conformalScale Θ hΘ hΘ_pos) o x :=
  selfDualWeylCompose_scale_pointwise o (hΘ_pos x).ne' (g₀.conformalScale_apply Θ hΘ hΘ_pos x)
    (penroseWeylTensor_conformalScale g₀ Θ hΘ hΘ_pos (finrank_ne_two_of_orientation4 o) x)

/-- Conformal rescaling law of `weylScalarA`. -/
theorem weylScalarA_conformalScale (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    weylScalarA g₀ o x = (Θ x : ℂ) ^ 4 * weylScalarA (g₀.conformalScale Θ hΘ hΘ_pos) o x :=
  weylScalarA_scale_pointwise o (hΘ_pos x).ne' (g₀.conformalScale_apply Θ hΘ hΘ_pos x)
    (penroseWeylTensor_conformalScale g₀ Θ hΘ hΘ_pos (finrank_ne_two_of_orientation4 o) x)

/-- Conformal rescaling law of `weylScalarB`. -/
theorem weylScalarB_conformalScale (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    weylScalarB g₀ o x = (Θ x : ℂ) ^ 6 * weylScalarB (g₀.conformalScale Θ hΘ hΘ_pos) o x :=
  weylScalarB_scale_pointwise o (hΘ_pos x).ne' (g₀.conformalScale_apply Θ hΘ hΘ_pos x)
    (penroseWeylTensor_conformalScale g₀ Θ hΘ hΘ_pos (finrank_ne_two_of_orientation4 o) x)

/-- Conformal rescaling law of `weylScalarW`. -/
theorem weylScalarW_conformalScale (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    weylScalarW g₀ o x = (Θ x : ℂ) ^ 2 * weylScalarW (g₀.conformalScale Θ hΘ hΘ_pos) o x :=
  weylScalarW_scale_pointwise o (hΘ_pos x).ne' (g₀.conformalScale_apply Θ hΘ hΘ_pos x)
    (penroseWeylTensor_conformalScale g₀ Θ hΘ hΘ_pos (finrank_ne_two_of_orientation4 o) x)

/-- Conformal invariance of `petrovTensorD`. -/
theorem petrovTensorD_conformalScale (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    petrovTensorD g₀ o x = petrovTensorD (g₀.conformalScale Θ hΘ hΘ_pos) o x :=
  petrovTensorD_scale_pointwise o (hΘ_pos x).ne' (g₀.conformalScale_apply Θ hΘ hΘ_pos x)
    (penroseWeylTensor_conformalScale g₀ Θ hΘ hΘ_pos (finrank_ne_two_of_orientation4 o) x)

end ConformalScale

end SelfDualWeylTensors

end Lorentzian

end
