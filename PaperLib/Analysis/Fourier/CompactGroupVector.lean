module

public import PaperLib.RepresentationTheory.Continuous.CompactMultiplier.FourierSynthesis
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.RepresentationTheory.Compact.PeterWeyl

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Vector-Valued Fourier Analysis and Weighted Sequence Spaces on Compact Groups

This module develops Banach-space-valued Fourier analysis on compact topological groups over
`TauCeti`'s Peter–Weyl skeleton infrastructure (`TauCeti.IrrepModel`, `TauCeti.IsIrrepSkeleton`,
`TauCeti.haarProb`, and `TauCeti.peterWeylCoeff`), together with weighted matrix-coefficient
sequence spaces $\mathscr{S}_p(\mathrm{models}, E)$ (`p : ℝ≥0∞`) and finite-support vector Fourier
synthesis:

1. **Sesquilinear vector-valued Fourier coefficients**: `CompactGroupHarmonic.fourierSesqFun`,
   `CompactGroupHarmonic.fourierSesq`, and `CompactGroupHarmonic.lpFourierSesq`, with Bochner
   integrability, uniform $L^1$-norm bounds, bounded linear operator naturality, scalar bridges to
   `TauCeti.IrrepModel.fourierOp` and `TauCeti.peterWeylCoeff`, and $L^1$ / $L^p$ Bochner Fourier
   uniqueness without separability hypotheses on the target Banach space $E$.
2. **Weighted matrix-coefficient sequence spaces**: `CompactGroupHarmonic.IrrepCoeffIndex`,
   `CompactGroupHarmonic.SchattenSesq`, `CompactGroupHarmonic.MemSchattenSeq`, and
   `CompactGroupHarmonic.SchattenSeq` (`p : ℝ≥0∞`), equipped with unconditional module, norm, and
   linear equivalence `CompactGroupHarmonic.schattenSeqLinearEquiv` onto
   $\ell^p(\mathrm{IrrepCoeffIndex}, E)$, plus Banach-space structure and the linear isometric
   equivalence `CompactGroupHarmonic.schattenSeqEquivLp` for $1 \le p \le \infty$. Despite the
   `Schatten*` identifier names, for general $p \neq 2$ these are basis-dependent entrywise
   weighted $\ell^p$ matrix-coefficient spaces with respect to `(models i).basis`, coinciding with
   the basis-independent Schatten-$2$ (Hilbert–Schmidt) class at $p = 2$.
3. **Block $\ell^p$–$\ell^q$ comparison and vector Fourier synthesis**:
   `CompactGroupHarmonic.sum_rpow_le_rpow_sum_rpow`,
   `CompactGroupHarmonic.schattenBlock_norm_rpow_le`, `CompactGroupHarmonic.vecFourierSynthesis`,
   Schur synthesis orthogonality `CompactGroupHarmonic.fourierSesqFun_vecFourierSynthesis`, and
   uniform Weierstrass synthesis `CompactGroupHarmonic.exists_continuousMap_fourierSesqFun_eq` for
   $\mathscr{S}_1$ coefficient families.

## Main declarations

* `CompactGroupHarmonic.fourierSesqFun`, `CompactGroupHarmonic.fourierSesq`,
  `CompactGroupHarmonic.lpFourierSesq`: sesquilinear vector-valued Fourier transform on $G \to E$,
  $L^1(G; E)$, and $L^p(G; E)$ ($1 \le p \le \infty$).
* `CompactGroupHarmonic.integrable_adjoint_inner_smul`,
  `CompactGroupHarmonic.norm_fourierSesqFun_le`,
  `CompactGroupHarmonic.continuousLinearMap_comp_fourierSesqFun`: Bochner integrability, norm
  bound, and operator naturality.
* `CompactGroupHarmonic.fourierSesqFun_complex_eq_inner_fourierOp`,
  `CompactGroupHarmonic.peterWeylCoeff_eq_fourierSesqFun`: scalar bridges to
  `TauCeti.IrrepModel.fourierOp` and `TauCeti.peterWeylCoeff`.
* `CompactGroupHarmonic.ae_eq_zero_of_fourierSesqFun_eq_zero`,
  `CompactGroupHarmonic.eq_zero_of_lpFourierSesq_eq_zero`: Bochner Fourier uniqueness on
  $L^1(G; E)$ and $L^p(G; E)$ for arbitrary complex Banach spaces $E$.
* `CompactGroupHarmonic.IrrepCoeffIndex`, `CompactGroupHarmonic.SchattenSesq`,
  `CompactGroupHarmonic.MemSchattenSeq`, `CompactGroupHarmonic.SchattenSeq`,
  `CompactGroupHarmonic.schattenSeqLinearEquiv`, `CompactGroupHarmonic.schattenSeqEquivLp`,
  `CompactGroupHarmonic.schattenSeq_norm_eq`, `CompactGroupHarmonic.schattenSeq_norm_rpow_eq`:
  dimension-weighted $\mathscr{S}_p$ sequence spaces (`p : ℝ≥0∞`) and $\ell^p$ identification.
* `CompactGroupHarmonic.sum_rpow_le_rpow_sum_rpow`,
  `CompactGroupHarmonic.schattenBlock_norm_rpow_le`: finite-sum and representation-block
  $\ell^p$–$\ell^q$ comparison estimates ($0 < p \le q$).
* `CompactGroupHarmonic.vecFourierSynthesis`, `CompactGroupHarmonic.norm_vecFourierSynthesis_le`,
  `CompactGroupHarmonic.fourierSesqFun_vecFourierSynthesis`,
  `CompactGroupHarmonic.exists_continuousMap_fourierSesqFun_eq`: finite-support vector Fourier
  synthesis, Schur orthogonality, and $\mathscr{S}_1$ uniform convergence to $C(G; E)$.

## References

* Yaogan Mensah, *Sobolev spaces of vector-valued functions on compact groups*, arXiv:2406.10191
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory TauCeti Topology
open scoped ENNReal InnerProductSpace

namespace CompactGroupHarmonic

/-! ### Sesquilinear vector-valued Fourier coefficients and Bochner uniqueness -/

section VectorFourierCoefficients

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Sesquilinear vector-valued Fourier coefficient
$\widehat{f}(m)(\xi, \eta) = \int_G \langle m.\mathrm{rep}(x)^* \xi, \eta \rangle_{\mathbb{C}}
\cdot f(x)\,d\mu(x)$ of `f : G → E` at `m : IrrepModel ℂ G` with respect to `haarProb G`. -/
noncomputable def fourierSesqFun (m : IrrepModel ℂ G) (f : G → E)
    (ξ η : EuclideanSpace ℂ (Fin m.dim)) : E :=
  ∫ x : G, ⟪(m.rep x).adjoint ξ, η⟫_ℂ • f x ∂haarProb G

/-- Unfolding identity for `fourierSesqFun` as a Bochner integral against `haarProb G`. -/
theorem fourierSesqFun_def (m : IrrepModel ℂ G) (f : G → E)
    (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    fourierSesqFun m f ξ η = ∫ x : G, ⟪(m.rep x).adjoint ξ, η⟫_ℂ • f x ∂haarProb G :=
  (rfl)

/-- Evaluation formula for `fourierSesqFun` (alias for `fourierSesqFun_def`). -/
theorem fourierSesqFun_apply (m : IrrepModel ℂ G) (f : G → E)
    (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    fourierSesqFun m f ξ η = ∫ x : G, ⟪(m.rep x).adjoint ξ, η⟫_ℂ • f x ∂haarProb G :=
  (rfl)

/-- Almost-everywhere congruence for `fourierSesqFun`. -/
theorem fourierSesqFun_congr_ae (m : IrrepModel ℂ G) {f₁ f₂ : G → E}
    (h : f₁ =ᵐ[haarProb G] f₂) (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    fourierSesqFun m f₁ ξ η = fourierSesqFun m f₂ ξ η := by
  rw [fourierSesqFun_def, fourierSesqFun_def]
  exact integral_congr_ae (h.mono fun x hx ↦ congrArg (⟪(m.rep x).adjoint ξ, η⟫_ℂ • ·) hx)

/-- Bochner integrability of `x ↦ ⟪(m.rep x).adjoint ξ, η⟫_ℂ • f x` when
`Integrable f (haarProb G)`. -/
theorem integrable_adjoint_inner_smul (m : IrrepModel ℂ G) {f : G → E}
    (hf : Integrable f (haarProb G)) (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    Integrable (fun x : G ↦ ⟪(m.rep x).adjoint ξ, η⟫_ℂ • f x) (haarProb G) := by
  have hcont : Continuous fun x : G ↦ ⟪(m.rep x).adjoint ξ, η⟫_ℂ := by
    have heq : (fun x : G ↦ ⟪(m.rep x).adjoint ξ, η⟫_ℂ) = fun x : G ↦ ⟪ξ, m.rep x η⟫_ℂ :=
      funext fun x ↦ ContinuousLinearMap.adjoint_inner_left (m.rep x) η ξ
    rw [heq]
    exact continuous_const.inner (m.continuous_rep.clm_apply continuous_const)
  refine (hf.norm.const_mul (‖ξ‖ * ‖η‖)).mono'
    (hcont.aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [norm_smul (⟪(m.rep x).adjoint ξ, η⟫_ℂ) (f x), ContinuousLinearMap.adjoint_inner_left]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (f x))
  calc ‖⟪ξ, m.rep x η⟫_ℂ‖
      ≤ ‖ξ‖ * ‖m.rep x η‖ := norm_inner_le_norm ξ (m.rep x η)
    _ ≤ ‖ξ‖ * ‖η‖ := by
        gcongr
        exact (m.isUnitary.norm_map x η).le

/-- The sesquilinear Fourier coefficient of the zero function vanishes. -/
@[simp]
theorem fourierSesqFun_zero (m : IrrepModel ℂ G) (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    fourierSesqFun m (0 : G → E) ξ η = 0 := by
  rw [fourierSesqFun_def]
  simp

/-- Scalar homogeneity of `fourierSesqFun` in the function argument. -/
@[simp]
theorem fourierSesqFun_smul (m : IrrepModel ℂ G) (c : ℂ) (f : G → E)
    (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    fourierSesqFun m (c • f) ξ η = c • fourierSesqFun m f ξ η := by
  rw [fourierSesqFun_def, fourierSesqFun_def]
  simp_rw [Pi.smul_apply, smul_comm _ c]
  exact integral_smul c _

/-- Negation compatibility of `fourierSesqFun` in the function argument. -/
@[simp]
theorem fourierSesqFun_neg (m : IrrepModel ℂ G) (f : G → E)
    (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    fourierSesqFun m (-f) ξ η = -fourierSesqFun m f ξ η := by
  rw [fourierSesqFun_def, fourierSesqFun_def]
  simp_rw [Pi.neg_apply, smul_neg]
  exact integral_neg _

/-- Additivity of `fourierSesqFun` on Bochner-integrable functions. -/
theorem fourierSesqFun_add (m : IrrepModel ℂ G) {f₁ f₂ : G → E}
    (hf₁ : Integrable f₁ (haarProb G)) (hf₂ : Integrable f₂ (haarProb G))
    (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    fourierSesqFun m (f₁ + f₂) ξ η = fourierSesqFun m f₁ ξ η + fourierSesqFun m f₂ ξ η := by
  rw [fourierSesqFun_def, fourierSesqFun_def, fourierSesqFun_def]
  simp_rw [Pi.add_apply, smul_add]
  exact integral_add (integrable_adjoint_inner_smul m hf₁ ξ η)
    (integrable_adjoint_inner_smul m hf₂ ξ η)

/-- Subtraction compatibility of `fourierSesqFun` on Bochner-integrable functions. -/
theorem fourierSesqFun_sub (m : IrrepModel ℂ G) {f₁ f₂ : G → E}
    (hf₁ : Integrable f₁ (haarProb G)) (hf₂ : Integrable f₂ (haarProb G))
    (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    fourierSesqFun m (f₁ - f₂) ξ η = fourierSesqFun m f₁ ξ η - fourierSesqFun m f₂ ξ η := by
  rw [sub_eq_add_neg, fourierSesqFun_add m hf₁ hf₂.neg, fourierSesqFun_neg, ← sub_eq_add_neg]

/-- Uniform $L^1$-norm bound for `fourierSesqFun` on Bochner-integrable functions:
`‖fourierSesqFun m f ξ η‖ ≤ ‖ξ‖ * ‖η‖ * ∫ x : G, ‖f x‖ ∂haarProb G`. -/
theorem norm_fourierSesqFun_le (m : IrrepModel ℂ G) {f : G → E}
    (hf : Integrable f (haarProb G)) (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    ‖fourierSesqFun m f ξ η‖ ≤ ‖ξ‖ * ‖η‖ * ∫ x : G, ‖f x‖ ∂haarProb G := by
  rw [fourierSesqFun_def]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (hf.norm.const_mul (‖ξ‖ * ‖η‖)) (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [norm_smul (⟪(m.rep x).adjoint ξ, η⟫_ℂ) (f x), ContinuousLinearMap.adjoint_inner_left]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (f x))
  calc ‖⟪ξ, m.rep x η⟫_ℂ‖
      ≤ ‖ξ‖ * ‖m.rep x η‖ := norm_inner_le_norm ξ (m.rep x η)
    _ ≤ ‖ξ‖ * ‖η‖ := by
        gcongr
        exact (m.isUnitary.norm_map x η).le

/-- Naturality of `fourierSesqFun` under continuous linear maps `T : E →L[ℂ] F`. -/
theorem continuousLinearMap_comp_fourierSesqFun {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
    (T : E →L[ℂ] F) (m : IrrepModel ℂ G) {f : G → E}
    (hf : Integrable f (haarProb G)) (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    T (fourierSesqFun m f ξ η) = fourierSesqFun m (T ∘ f) ξ η := by
  rw [fourierSesqFun_def, fourierSesqFun_def,
    ← T.integral_comp_comm (integrable_adjoint_inner_smul m hf ξ η)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [Function.comp_apply, map_smul]

private lemma fourierSesqFun_add_left (m : IrrepModel ℂ G) {f : G → E}
    (hf : Integrable f (haarProb G)) (ξ₁ ξ₂ η : EuclideanSpace ℂ (Fin m.dim)) :
    fourierSesqFun m f (ξ₁ + ξ₂) η =
      fourierSesqFun m f ξ₁ η + fourierSesqFun m f ξ₂ η := by
  rw [fourierSesqFun_def, fourierSesqFun_def, fourierSesqFun_def]
  simp only [map_add, inner_add_left, add_smul]
  exact integral_add (integrable_adjoint_inner_smul m hf ξ₁ η)
    (integrable_adjoint_inner_smul m hf ξ₂ η)

private lemma fourierSesqFun_smul_left (m : IrrepModel ℂ G) (f : G → E)
    (c : ℂ) (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    fourierSesqFun m f (c • ξ) η = (starRingEnd ℂ c) • fourierSesqFun m f ξ η := by
  rw [fourierSesqFun_def, fourierSesqFun_def]
  simp only [map_smul, inner_smul_left, mul_smul]
  exact integral_smul (starRingEnd ℂ c) _

private lemma fourierSesqFun_add_right (m : IrrepModel ℂ G) {f : G → E}
    (hf : Integrable f (haarProb G)) (ξ η₁ η₂ : EuclideanSpace ℂ (Fin m.dim)) :
    fourierSesqFun m f ξ (η₁ + η₂) =
      fourierSesqFun m f ξ η₁ + fourierSesqFun m f ξ η₂ := by
  rw [fourierSesqFun_def, fourierSesqFun_def, fourierSesqFun_def]
  simp only [inner_add_right, add_smul]
  exact integral_add (integrable_adjoint_inner_smul m hf ξ η₁)
    (integrable_adjoint_inner_smul m hf ξ η₂)

private lemma fourierSesqFun_smul_right (m : IrrepModel ℂ G) (f : G → E)
    (c : ℂ) (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    fourierSesqFun m f ξ (c • η) = c • fourierSesqFun m f ξ η := by
  rw [fourierSesqFun_def, fourierSesqFun_def]
  simp only [inner_smul_right, mul_smul]
  exact integral_smul c _

/-- Bundled sesquilinear vector-valued Fourier coefficient of `f ∈ L¹(haarProb G)` at
`m : IrrepModel ℂ G`, conjugate-linear in the first argument and linear in the second. -/
noncomputable def fourierSesq (m : IrrepModel ℂ G) {f : G → E}
    (hf : Integrable f (haarProb G)) :
    EuclideanSpace ℂ (Fin m.dim) →ₗ⋆[ℂ] EuclideanSpace ℂ (Fin m.dim) →ₗ[ℂ] E where
  toFun ξ :=
    { toFun := fun η ↦ fourierSesqFun m f ξ η
      map_add' := fourierSesqFun_add_right m hf ξ
      map_smul' := fun c η ↦ fourierSesqFun_smul_right m f c ξ η }
  map_add' ξ₁ ξ₂ := LinearMap.ext fun η ↦ fourierSesqFun_add_left m hf ξ₁ ξ₂ η
  map_smul' c ξ := LinearMap.ext fun η ↦ fourierSesqFun_smul_left m f c ξ η

/-- Evaluation of the bundled sesquilinear Fourier coefficient `fourierSesq`. -/
@[simp, grind =]
theorem fourierSesq_apply (m : IrrepModel ℂ G) {f : G → E}
    (hf : Integrable f (haarProb G)) (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    fourierSesq m hf ξ η = fourierSesqFun m f ξ η :=
  (rfl)

/-- Sesquilinear vector-valued Fourier coefficient of an `Lp E p (haarProb G)` class
(`1 ≤ p ≤ ∞`). -/
noncomputable def lpFourierSesq (m : IrrepModel ℂ G) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp E p (haarProb G)) :
    EuclideanSpace ℂ (Fin m.dim) →ₗ⋆[ℂ] EuclideanSpace ℂ (Fin m.dim) →ₗ[ℂ] E :=
  fourierSesq m ((Lp.memLp f).integrable (Fact.out : 1 ≤ p))

/-- Evaluation of `lpFourierSesq` on `Lp E p (haarProb G)`. -/
@[simp, grind =]
theorem lpFourierSesq_apply (m : IrrepModel ℂ G) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp E p (haarProb G)) (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    lpFourierSesq m f ξ η = fourierSesqFun m f ξ η :=
  (rfl)

/-- Additivity of `lpFourierSesq` on `Lp E p (haarProb G)`. -/
theorem lpFourierSesq_add (m : IrrepModel ℂ G) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f₁ f₂ : Lp E p (haarProb G)) :
    lpFourierSesq m (f₁ + f₂) = lpFourierSesq m f₁ + lpFourierSesq m f₂ := by
  ext ξ η
  simp only [lpFourierSesq_apply, LinearMap.add_apply]
  exact (fourierSesqFun_congr_ae m (Lp.coeFn_add f₁ f₂) ξ η).trans
    (fourierSesqFun_add m ((Lp.memLp f₁).integrable Fact.out)
      ((Lp.memLp f₂).integrable Fact.out) ξ η)

/-- Scalar homogeneity of `lpFourierSesq` on `Lp E p (haarProb G)`. -/
theorem lpFourierSesq_smul (m : IrrepModel ℂ G) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (c : ℂ) (f : Lp E p (haarProb G)) :
    lpFourierSesq m (c • f) = c • lpFourierSesq m f := by
  ext ξ η
  simp only [lpFourierSesq_apply, LinearMap.smul_apply]
  exact (fourierSesqFun_congr_ae m (Lp.coeFn_smul c f) ξ η).trans
    (fourierSesqFun_smul m c f ξ η)

/-- Negation compatibility of `lpFourierSesq` on `Lp E p (haarProb G)`. -/
theorem lpFourierSesq_neg (m : IrrepModel ℂ G) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp E p (haarProb G)) :
    lpFourierSesq m (-f) = -lpFourierSesq m f := by
  ext ξ η
  simp only [lpFourierSesq_apply, LinearMap.neg_apply]
  exact (fourierSesqFun_congr_ae m (Lp.coeFn_neg f) ξ η).trans (fourierSesqFun_neg m f ξ η)

/-- Subtraction compatibility of `lpFourierSesq` on `Lp E p (haarProb G)`. -/
theorem lpFourierSesq_sub (m : IrrepModel ℂ G) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f₁ f₂ : Lp E p (haarProb G)) :
    lpFourierSesq m (f₁ - f₂) = lpFourierSesq m f₁ - lpFourierSesq m f₂ := by
  rw [sub_eq_add_neg, lpFourierSesq_add, lpFourierSesq_neg, ← sub_eq_add_neg]

/-- Scalar bridge between `fourierSesqFun` (for `E = ℂ`) and `IrrepModel.fourierOp`:
because `m.fourierOp g` integrates `g x • (m.rep x).adjoint` so that
`⟪ξ, m.fourierOp g η⟫_ℂ = ∫ x, g x * ⟪m.rep x ξ, η⟫_ℂ ∂haarProb G`, inversion invariance of
`haarProb G` identifies `fourierSesqFun m f ξ η` with `⟪ξ, m.fourierOp (fun x ↦ f x⁻¹) η⟫_ℂ`. -/
theorem fourierSesqFun_complex_eq_inner_fourierOp (m : IrrepModel ℂ G)
    {f : G → ℂ} (hf : Integrable f (haarProb G))
    (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    fourierSesqFun m f ξ η = ⟪ξ, m.fourierOp (fun x ↦ f x⁻¹) η⟫_ℂ := by
  have hf_inv : Integrable (fun x : G ↦ f x⁻¹) (haarProb G) :=
    (Measure.measurePreserving_inv (haarProb G)).integrable_comp_emb
      (MeasurableEquiv.inv G).measurableEmbedding |>.mpr hf
  rw [m.inner_fourierOp_right hf_inv ξ η, fourierSesqFun_def,
    ← integral_inv_eq_self (μ := haarProb G) (fun x : G ↦ ⟪(m.rep x).adjoint ξ, η⟫_ℂ • f x)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]
  congr 1
  rw [m.isUnitary.adjoint_eq_inv, inv_inv]

/-- Bridge between `TauCeti.peterWeylCoeff` and `fourierSesqFun`:
`peterWeylCoeff models f ⟨i, a, b⟩ = √d_i * fourierSesqFun (models i) f (basis b) (basis a)`. -/
theorem peterWeylCoeff_eq_fourierSesqFun {ι : Type*} (models : ι → IrrepModel ℂ G)
    (f : Lp ℂ 2 (haarProb G)) (i : ι) (a b : Fin (models i).dim) :
    peterWeylCoeff models f ⟨i, a, b⟩ =
      (Real.sqrt (models i).dim : ℂ) *
        fourierSesqFun (models i) f ((models i).basis b) ((models i).basis a) := by
  rw [peterWeylCoeff_def, fourierSesqFun_def, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
  simp only [ContRepresentation.matrixCoeff_apply, map_mul, RCLike.conj_ofReal,
    inner_conj_symm, ContinuousLinearMap.adjoint_inner_left ((models i).rep g)
      ((models i).basis a) ((models i).basis b), smul_eq_mul, mul_assoc]
  rfl

/-- Bochner $L^1$ Fourier uniqueness on compact groups: for any irreducible skeleton
`h : IsIrrepSkeleton models` and any complex Banach space $E$ (without separability assumptions),
if `f ∈ L¹(haarProb G; E)` satisfies `fourierSesqFun (models i) f ξ η = 0` for all `i, ξ, η`, then
`f =ᵐ[haarProb G] 0`. -/
theorem ae_eq_zero_of_fourierSesqFun_eq_zero {ι : Type*} {models : ι → IrrepModel ℂ G}
    [CompleteSpace E] (h : IsIrrepSkeleton models) {f : G → E}
    (hf : Integrable f (haarProb G))
    (hfour : ∀ (i : ι) (ξ η : EuclideanSpace ℂ (Fin (models i).dim)),
      fourierSesqFun (models i) f ξ η = 0) :
    f =ᵐ[haarProb G] 0 := by
  rcases hf.aestronglyMeasurable.isSeparable_ae_range with ⟨u, hu_sep, hu⟩
  refine ae_eq_zero_of_forall_dual_of_isSeparable ℂ hu_sep (fun ℓ ↦ ?_) hu
  have hℓf : Integrable (fun x : G ↦ ℓ (f x)) (haarProb G) := ℓ.integrable_comp hf
  let g : G → ℂ := fun x ↦ ℓ (f x⁻¹)
  have hg : Integrable g (haarProb G) :=
    (Measure.measurePreserving_inv (haarProb G)).integrable_comp_emb
      (MeasurableEquiv.inv G).measurableEmbedding |>.mpr hℓf
  have hg_four : ∀ i : ι, (models i).fourierOp g = 0 := by
    intro i
    refine ContinuousLinearMap.ext fun η ↦ ext_inner_left ℂ fun ξ ↦ ?_
    rw [zero_apply, inner_zero_right,
      ← fourierSesqFun_complex_eq_inner_fourierOp (models i) hℓf ξ η]
    change fourierSesqFun (models i) (⇑ℓ ∘ f) ξ η = 0
    rw [← continuousLinearMap_comp_fourierSesqFun ℓ (models i) hf ξ η, hfour i ξ η, map_zero]
  have hg_ae : g =ᵐ[haarProb G] 0 := ae_eq_zero_of_fourierOp_eq_zero h hg hg_four
  have hcomp :=
    (Measure.measurePreserving_inv (haarProb G)).quasiMeasurePreserving.ae_eq_comp hg_ae
  refine hcomp.mono fun x hx ↦ ?_
  simpa [g] using hx

/-- Bochner $L^p$ Fourier uniqueness on compact groups (`1 ≤ p ≤ ∞`): if
`f : Lp E p (haarProb G)` has vanishing sesquilinear Fourier coefficients over an irreducible
skeleton, then `f = 0`. -/
theorem eq_zero_of_lpFourierSesq_eq_zero {ι : Type*} {models : ι → IrrepModel ℂ G}
    [CompleteSpace E] (h : IsIrrepSkeleton models) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {f : Lp E p (haarProb G)} (hfour : ∀ i : ι, lpFourierSesq (models i) f = 0) :
    f = 0 := by
  rw [Lp.ext_iff]
  refine (ae_eq_zero_of_fourierSesqFun_eq_zero h
    ((Lp.memLp f).integrable (Fact.out : 1 ≤ p)) fun i ξ η ↦ ?_).trans
    (Lp.coeFn_zero E p (haarProb G)).symm
  have hi := hfour i
  rw [← lpFourierSesq_apply (models i) f ξ η, hi, LinearMap.zero_apply, LinearMap.zero_apply]

end VectorFourierCoefficients

/-! ### Weighted matrix-coefficient sequence spaces `SchattenSeq models p E` -/

section SchattenSequenceSpace

variable {G ι : Type*} [Group G] [TopologicalSpace G]

/-- Matrix-coefficient index type `Σ i : ι, Fin (models i).dim × Fin (models i).dim` attached to
a family `models : ι → IrrepModel ℂ G`. -/
abbrev IrrepCoeffIndex (models : ι → IrrepModel ℂ G) : Type _ :=
  Σ i : ι, Fin (models i).dim × Fin (models i).dim

/-- Family of sesquilinear forms `EuclideanSpace ℂ (Fin (models i).dim) →ₗ⋆[ℂ]
EuclideanSpace ℂ (Fin (models i).dim) →ₗ[ℂ] E` indexed by `i : ι`. -/
abbrev SchattenSesq (models : ι → IrrepModel ℂ G)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] : Type _ :=
  ∀ i : ι, EuclideanSpace ℂ (Fin (models i).dim) →ₗ⋆[ℂ]
    EuclideanSpace ℂ (Fin (models i).dim) →ₗ[ℂ] E

/-- Membership predicate for the basis-dependent entrywise dimension-weighted matrix-coefficient
sequence space $\mathscr{S}_p(\mathrm{models}, E)$ (`p : ℝ≥0∞`), defined as `Memℓp` of the
dimension-weighted basis matrix coefficients
`x ↦ (models x.1).dim ^ (p⁻¹).toReal • φ x.1 (basis x.2.2) (basis x.2.1)`.

Despite the `Schatten*` name, for $p \neq 2$ this is an entrywise $\ell^p$ condition with respect
to the fixed orthonormal bases `(models i).basis` rather than the basis-independent Schatten-$p$
singular-value norm; at $p = 2$ it coincides with the Hilbert–Schmidt (Schatten-$2$) norm. -/
def MemSchattenSeq (models : ι → IrrepModel ℂ G) (p : ℝ≥0∞)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (φ : SchattenSesq models E) : Prop :=
  Memℓp (fun x : IrrepCoeffIndex models ↦
    ((((models x.1).dim : ℝ) ^ (p⁻¹).toReal : ℝ) : ℂ) •
      φ x.1 ((models x.1).basis x.2.2) ((models x.1).basis x.2.1)) p

/-- Unfolding identity for `MemSchattenSeq`. -/
theorem memSchattenSeq_def (models : ι → IrrepModel ℂ G) (p : ℝ≥0∞)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (φ : SchattenSesq models E) :
    MemSchattenSeq models p φ =
      Memℓp (fun x : IrrepCoeffIndex models ↦
        ((((models x.1).dim : ℝ) ^ (p⁻¹).toReal : ℝ) : ℂ) •
          φ x.1 ((models x.1).basis x.2.2) ((models x.1).basis x.2.1)) p :=
  (rfl)

/-- Equivalence between `MemSchattenSeq models p φ` and `Memℓp` of the dimension-weighted
basis matrix coefficients (`p : ℝ≥0∞`). -/
theorem memSchattenSeq_iff_memℓp (models : ι → IrrepModel ℂ G) (p : ℝ≥0∞)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (φ : SchattenSesq models E) :
    MemSchattenSeq models p φ ↔
      Memℓp (fun x : IrrepCoeffIndex models ↦
        ((((models x.1).dim : ℝ) ^ (p⁻¹).toReal : ℝ) : ℂ) •
          φ x.1 ((models x.1).basis x.2.2) ((models x.1).basis x.2.1)) p :=
  Iff.rfl

/-- Basis-dependent entrywise dimension-weighted matrix-coefficient sequence space
$\mathscr{S}_p(\mathrm{models}, E)$ of sesquilinear families `φ` with `MemSchattenSeq models p φ`
(`p : ℝ≥0∞`). For $p = 2$ this coincides with the basis-independent Hilbert–Schmidt (Schatten-$2$)
space; for $p \neq 2$ the norm depends on the chosen orthonormal bases `(models i).basis`. -/
@[ext]
structure SchattenSeq (models : ι → IrrepModel ℂ G) (p : ℝ≥0∞)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  /-- The underlying family of sesquilinear forms on the model spaces. -/
  toSesq : SchattenSesq models E
  /-- Membership of the dimension-weighted basis matrix coefficients in `ℓ^p`. -/
  mem_schatten : MemSchattenSeq models p toSesq

namespace SchattenSeq

variable {models : ι → IrrepModel ℂ G} {p : ℝ≥0∞}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem toSesq_injective :
    Function.Injective (toSesq (models := models) (p := p) (E := E)) :=
  fun _ _ h ↦ SchattenSeq.ext h

end SchattenSeq

section SchattenHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma schattenWeight_pos (m : IrrepModel ℂ G) (p : ℝ≥0∞) :
    0 < (m.dim : ℝ) ^ (p⁻¹).toReal :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr m.dim_pos) (p⁻¹).toReal

private lemma norm_schattenWeight_smul_rpow (m : IrrepModel ℂ G) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hptop : p ≠ ∞) (v : E) :
    ‖(((m.dim : ℝ) ^ (p⁻¹).toReal : ℝ) : ℂ) • v‖ ^ p.toReal =
      (m.dim : ℝ) * ‖v‖ ^ p.toReal := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hw : 0 ≤ (m.dim : ℝ) ^ (p⁻¹).toReal := (schattenWeight_pos m p).le
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hw,
    Real.mul_rpow hw (norm_nonneg v), ← Real.rpow_mul (Nat.cast_nonneg m.dim),
    ENNReal.toReal_inv, inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]

/-- Orthonormal-basis reconstruction identity for a sesquilinear form on
`EuclideanSpace ℂ (Fin d)`. -/
theorem sesq_basis_reconstruct {d : ℕ}
    (e : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)))
    (T : EuclideanSpace ℂ (Fin d) →ₗ⋆[ℂ] EuclideanSpace ℂ (Fin d) →ₗ[ℂ] E)
    (ξ η : EuclideanSpace ℂ (Fin d)) :
    T ξ η = ∑ a : Fin d, ∑ b : Fin d,
      ((starRingEnd ℂ) (e.repr ξ b) * e.repr η a) • T (e b) (e a) := by
  conv_lhs => rw [← e.sum_repr ξ, ← e.sum_repr η]
  simp only [map_sum, map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply,
    RingHom.id_apply, Finset.smul_sum, smul_smul]
  simp_rw [mul_comm]

/-- Orthonormal-basis evaluation identity for sesquilinear matrix reconstruction on
`EuclideanSpace ℂ (Fin d)`. -/
theorem sesq_basis_eval {d : ℕ}
    (e : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)))
    (M : Fin d × Fin d → E) (a₀ b₀ : Fin d) :
    (∑ a : Fin d, ∑ b : Fin d,
      ((starRingEnd ℂ) (e.repr (e b₀) b) * e.repr (e a₀) a) • M (a, b)) = M (a₀, b₀) := by
  classical
  simp only [e.repr_self, PiLp.single_apply]
  rw [Finset.sum_eq_single a₀]
  · rw [Finset.sum_eq_single b₀]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hb0
      exact absurd (Finset.mem_univ b₀) hb0
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp [ha]
  · intro ha0
    exact absurd (Finset.mem_univ a₀) ha0

private lemma sesq_ext_basis {d : ℕ}
    (e : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)))
    {T₁ T₂ : EuclideanSpace ℂ (Fin d) →ₗ⋆[ℂ] EuclideanSpace ℂ (Fin d) →ₗ[ℂ] E}
    (h : ∀ a b : Fin d, T₁ (e b) (e a) = T₂ (e b) (e a)) :
    T₁ = T₂ := by
  ext ξ η
  rw [sesq_basis_reconstruct e T₁ ξ η, sesq_basis_reconstruct e T₂ ξ η]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [h a b]

/-- Summability characterization of `MemSchattenSeq models p φ` for `0 < p < ∞`. -/
theorem memSchattenSeq_iff (models : ι → IrrepModel ℂ G) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hptop : p ≠ ∞) (φ : SchattenSesq models E) :
    MemSchattenSeq models p φ ↔
      Summable fun i : ι ↦
        ((models i).dim : ℝ) *
          ∑ a : Fin (models i).dim, ∑ b : Fin (models i).dim,
            ‖φ i ((models i).basis b) ((models i).basis a)‖ ^ p.toReal := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  rw [memSchattenSeq_iff_memℓp, memℓp_gen_iff hp_pos,
    summable_sigma_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    and_iff_right (fun _ ↦ Summable.of_finite)]
  refine summable_congr fun i ↦ ?_
  rw [tsum_fintype, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  exact norm_schattenWeight_smul_rpow (models i) hp0 hptop _

/-- Summability characterization of `MemSchattenSeq models (ENNReal.ofReal r) φ` for `0 < r`. -/
theorem memSchattenSeq_ofReal_iff (models : ι → IrrepModel ℂ G) {r : ℝ} (hr : 0 < r)
    (φ : SchattenSesq models E) :
    MemSchattenSeq models (ENNReal.ofReal r) φ ↔
      Summable fun i : ι ↦
        ((models i).dim : ℝ) *
          ∑ a : Fin (models i).dim, ∑ b : Fin (models i).dim,
            ‖φ i ((models i).basis b) ((models i).basis a)‖ ^ r := by
  rw [memSchattenSeq_iff models (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top φ,
    ENNReal.toReal_ofReal hr.le]

/-- Summability characterization of `MemSchattenSeq models 1 φ`. -/
theorem memSchattenSeq_one_iff (models : ι → IrrepModel ℂ G) (φ : SchattenSesq models E) :
    MemSchattenSeq models 1 φ ↔
      Summable fun i : ι ↦
        ((models i).dim : ℝ) *
          ∑ a : Fin (models i).dim, ∑ b : Fin (models i).dim,
            ‖φ i ((models i).basis b) ((models i).basis a)‖ := by
  simpa only [ENNReal.toReal_one, Real.rpow_one] using
    memSchattenSeq_iff models one_ne_zero ENNReal.one_ne_top φ

/-- Summability characterization of `MemSchattenSeq models 2 φ`. -/
theorem memSchattenSeq_two_iff (models : ι → IrrepModel ℂ G) (φ : SchattenSesq models E) :
    MemSchattenSeq models 2 φ ↔
      Summable fun i : ι ↦
        ((models i).dim : ℝ) *
          ∑ a : Fin (models i).dim, ∑ b : Fin (models i).dim,
            ‖φ i ((models i).basis b) ((models i).basis a)‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    memSchattenSeq_iff models (p := 2) (by norm_num) ENNReal.ofNat_ne_top φ

end SchattenHelpers

section SchattenBanach

noncomputable instance SchattenSeq.instAddCommGroup
    {models : ι → IrrepModel ℂ G} {p : ℝ≥0∞}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    AddCommGroup (SchattenSeq models p E) :=
  let _ : Zero (SchattenSeq models p E) := ⟨⟨0, by
    rw [memSchattenSeq_iff_memℓp]
    have h0 : (fun x : IrrepCoeffIndex models ↦
        ((((models x.1).dim : ℝ) ^ (p⁻¹).toReal : ℝ) : ℂ) •
          (0 : SchattenSesq models E) x.1 ((models x.1).basis x.2.2) ((models x.1).basis x.2.1)) =
        0 := by ext x; simp
    rw [h0]
    exact zero_memℓp⟩⟩
  let _ : Add (SchattenSeq models p E) := ⟨fun φ ψ ↦ ⟨φ.toSesq + ψ.toSesq, by
    have hφ := (memSchattenSeq_iff_memℓp models p φ.toSesq).mp φ.mem_schatten
    have hψ := (memSchattenSeq_iff_memℓp models p ψ.toSesq).mp ψ.mem_schatten
    have hsum : (fun x : IrrepCoeffIndex models ↦
        ((((models x.1).dim : ℝ) ^ (p⁻¹).toReal : ℝ) : ℂ) •
          (φ.toSesq + ψ.toSesq) x.1 ((models x.1).basis x.2.2) ((models x.1).basis x.2.1)) =
        (fun x : IrrepCoeffIndex models ↦
          ((((models x.1).dim : ℝ) ^ (p⁻¹).toReal : ℝ) : ℂ) •
            φ.toSesq x.1 ((models x.1).basis x.2.2) ((models x.1).basis x.2.1)) +
        (fun x : IrrepCoeffIndex models ↦
          ((((models x.1).dim : ℝ) ^ (p⁻¹).toReal : ℝ) : ℂ) •
            ψ.toSesq x.1 ((models x.1).basis x.2.2) ((models x.1).basis x.2.1)) := by
      ext x; simp [smul_add]
    rw [memSchattenSeq_iff_memℓp, hsum]
    exact hφ.add hψ⟩⟩
  let _ : Neg (SchattenSeq models p E) := ⟨fun φ ↦ ⟨-φ.toSesq, by
    have hφ := (memSchattenSeq_iff_memℓp models p φ.toSesq).mp φ.mem_schatten
    have hneg : (fun x : IrrepCoeffIndex models ↦
        ((((models x.1).dim : ℝ) ^ (p⁻¹).toReal : ℝ) : ℂ) •
          (-φ.toSesq) x.1 ((models x.1).basis x.2.2) ((models x.1).basis x.2.1)) =
        -fun x : IrrepCoeffIndex models ↦
          ((((models x.1).dim : ℝ) ^ (p⁻¹).toReal : ℝ) : ℂ) •
            φ.toSesq x.1 ((models x.1).basis x.2.2) ((models x.1).basis x.2.1) := by
      ext x; simp
    rw [memSchattenSeq_iff_memℓp, hneg]
    exact hφ.neg⟩⟩
  let _ : Sub (SchattenSeq models p E) := ⟨fun φ ψ ↦ ⟨φ.toSesq - ψ.toSesq, by
    have hφ := (memSchattenSeq_iff_memℓp models p φ.toSesq).mp φ.mem_schatten
    have hψ := (memSchattenSeq_iff_memℓp models p ψ.toSesq).mp ψ.mem_schatten
    have hsub : (fun x : IrrepCoeffIndex models ↦
        ((((models x.1).dim : ℝ) ^ (p⁻¹).toReal : ℝ) : ℂ) •
          (φ.toSesq - ψ.toSesq) x.1 ((models x.1).basis x.2.2) ((models x.1).basis x.2.1)) =
        (fun x : IrrepCoeffIndex models ↦
          ((((models x.1).dim : ℝ) ^ (p⁻¹).toReal : ℝ) : ℂ) •
            φ.toSesq x.1 ((models x.1).basis x.2.2) ((models x.1).basis x.2.1)) -
        (fun x : IrrepCoeffIndex models ↦
          ((((models x.1).dim : ℝ) ^ (p⁻¹).toReal : ℝ) : ℂ) •
            ψ.toSesq x.1 ((models x.1).basis x.2.2) ((models x.1).basis x.2.1)) := by
      ext x; simp [smul_sub]
    rw [memSchattenSeq_iff_memℓp, hsub]
    exact hφ.sub hψ⟩⟩
  let _ : SMul ℕ (SchattenSeq models p E) := ⟨fun n φ ↦ ⟨n • φ.toSesq, by
    have hφ := (memSchattenSeq_iff_memℓp models p φ.toSesq).mp φ.mem_schatten
    have hsm : (fun x : IrrepCoeffIndex models ↦
        ((((models x.1).dim : ℝ) ^ (p⁻¹).toReal : ℝ) : ℂ) •
          (n • φ.toSesq) x.1 ((models x.1).basis x.2.2) ((models x.1).basis x.2.1)) =
        (n : ℂ) • fun x : IrrepCoeffIndex models ↦
          ((((models x.1).dim : ℝ) ^ (p⁻¹).toReal : ℝ) : ℂ) •
            φ.toSesq x.1 ((models x.1).basis x.2.2) ((models x.1).basis x.2.1) := by
      ext x; simp [← Nat.cast_smul_eq_nsmul ℂ n, smul_comm _ (n : ℂ)]
    rw [memSchattenSeq_iff_memℓp, hsm]
    exact hφ.const_smul (n : ℂ)⟩⟩
  let _ : SMul ℤ (SchattenSeq models p E) := ⟨fun n φ ↦ ⟨n • φ.toSesq, by
    have hφ := (memSchattenSeq_iff_memℓp models p φ.toSesq).mp φ.mem_schatten
    have hsm : (fun x : IrrepCoeffIndex models ↦
        ((((models x.1).dim : ℝ) ^ (p⁻¹).toReal : ℝ) : ℂ) •
          (n • φ.toSesq) x.1 ((models x.1).basis x.2.2) ((models x.1).basis x.2.1)) =
        (n : ℂ) • fun x : IrrepCoeffIndex models ↦
          ((((models x.1).dim : ℝ) ^ (p⁻¹).toReal : ℝ) : ℂ) •
            φ.toSesq x.1 ((models x.1).basis x.2.2) ((models x.1).basis x.2.1) := by
      ext x; simp [← Int.cast_smul_eq_zsmul ℂ n, smul_comm _ (n : ℂ)]
    rw [memSchattenSeq_iff_memℓp, hsm]
    exact hφ.const_smul (n : ℂ)⟩⟩
  fast_instance% SchattenSeq.toSesq_injective.addCommGroup SchattenSeq.toSesq
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance SchattenSeq.instModule
    {models : ι → IrrepModel ℂ G} {p : ℝ≥0∞}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    Module ℂ (SchattenSeq models p E) :=
  let _ : SMul ℂ (SchattenSeq models p E) := ⟨fun c φ ↦ ⟨c • φ.toSesq, by
    have hφ := (memSchattenSeq_iff_memℓp models p φ.toSesq).mp φ.mem_schatten
    have hsm : (fun x : IrrepCoeffIndex models ↦
        ((((models x.1).dim : ℝ) ^ (p⁻¹).toReal : ℝ) : ℂ) •
          (c • φ.toSesq) x.1 ((models x.1).basis x.2.2) ((models x.1).basis x.2.1)) =
        c • fun x : IrrepCoeffIndex models ↦
          ((((models x.1).dim : ℝ) ^ (p⁻¹).toReal : ℝ) : ℂ) •
            φ.toSesq x.1 ((models x.1).basis x.2.2) ((models x.1).basis x.2.1) := by
      ext x; simp [smul_comm _ c]
    rw [memSchattenSeq_iff_memℓp, hsm]
    exact hφ.const_smul c⟩⟩
  fast_instance% SchattenSeq.toSesq_injective.module ℂ
    { toFun := SchattenSeq.toSesq, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

@[simp]
theorem SchattenSeq.zero_toSesq
    {models : ι → IrrepModel ℂ G} {p : ℝ≥0∞}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    (0 : SchattenSeq models p E).toSesq = 0 :=
  rfl

@[simp]
theorem SchattenSeq.add_toSesq
    {models : ι → IrrepModel ℂ G} {p : ℝ≥0∞}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (φ ψ : SchattenSeq models p E) :
    (φ + ψ).toSesq = φ.toSesq + ψ.toSesq :=
  rfl

@[simp]
theorem SchattenSeq.neg_toSesq
    {models : ι → IrrepModel ℂ G} {p : ℝ≥0∞}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (φ : SchattenSeq models p E) :
    (-φ).toSesq = -φ.toSesq :=
  rfl

@[simp]
theorem SchattenSeq.sub_toSesq
    {models : ι → IrrepModel ℂ G} {p : ℝ≥0∞}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (φ ψ : SchattenSeq models p E) :
    (φ - ψ).toSesq = φ.toSesq - ψ.toSesq :=
  rfl

@[simp]
theorem SchattenSeq.smul_toSesq
    {models : ι → IrrepModel ℂ G} {p : ℝ≥0∞}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℂ) (φ : SchattenSeq models p E) :
    (c • φ).toSesq = c • φ.toSesq :=
  rfl

/-- Linear equivalence between `SchattenSeq models p E` and
`lp (fun _ : IrrepCoeffIndex models ↦ E) p` for all `p : ℝ≥0∞`. -/
noncomputable def schattenSeqLinearEquiv (models : ι → IrrepModel ℂ G) (p : ℝ≥0∞)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    SchattenSeq models p E ≃ₗ[ℂ]
      lp (fun _ : IrrepCoeffIndex models ↦ E) p where
  toFun φ :=
    ⟨fun x : IrrepCoeffIndex models ↦
      ((((models x.1).dim : ℝ) ^ (p⁻¹).toReal : ℝ) : ℂ) •
        φ.toSesq x.1 ((models x.1).basis x.2.2) ((models x.1).basis x.2.1),
      (memSchattenSeq_iff_memℓp models p φ.toSesq).mp φ.mem_schatten⟩
  invFun u :=
    ⟨fun i : ι ↦
      { toFun := fun ξ ↦
          { toFun := fun η ↦ ∑ a : Fin (models i).dim, ∑ b : Fin (models i).dim,
              ((starRingEnd ℂ) ((models i).basis.repr ξ b) * (models i).basis.repr η a) •
                (((((models i).dim : ℝ) ^ (p⁻¹).toReal : ℝ) : ℂ)⁻¹ • u ⟨i, a, b⟩)
            map_add' := fun η₁ η₂ ↦ by
              simp only [map_add, PiLp.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
            map_smul' := fun c η ↦ by
              simp only [map_smul, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
                Finset.smul_sum, smul_smul]
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
              rw [mul_left_comm, mul_assoc] }
        map_add' := fun ξ₁ ξ₂ ↦ LinearMap.ext fun η ↦ by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
            PiLp.add_apply, add_mul, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c ξ ↦ LinearMap.ext fun η ↦ by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
            PiLp.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [map_mul]
          congr 1
          ring },
      by
        rw [memSchattenSeq_iff_memℓp]
        have heq : (fun x : IrrepCoeffIndex models ↦
            ((((models x.1).dim : ℝ) ^ (p⁻¹).toReal : ℝ) : ℂ) •
              (∑ a : Fin (models x.1).dim, ∑ b : Fin (models x.1).dim,
                ((starRingEnd ℂ) ((models x.1).basis.repr ((models x.1).basis x.2.2) b) *
                  (models x.1).basis.repr ((models x.1).basis x.2.1) a) •
                  (((((models x.1).dim : ℝ) ^ (p⁻¹).toReal : ℝ) : ℂ)⁻¹ • u ⟨x.1, a, b⟩))) =
            u := by
          ext x
          rcases x with ⟨i, a₀, b₀⟩
          dsimp only
          have hne : ((((models i).dim : ℝ) ^ (p⁻¹).toReal : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (schattenWeight_pos (models i) p).ne'
          rw [sesq_basis_eval (models i).basis
            (fun ab ↦ ((((models i).dim : ℝ) ^ (p⁻¹).toReal : ℝ) : ℂ)⁻¹ • u ⟨i, ab⟩) a₀ b₀,
            smul_smul, mul_inv_cancel₀ hne, one_smul]
        simpa only [LinearMap.coe_mk, AddHom.coe_mk, heq] using lp.memℓp u⟩
  left_inv φ := by
    ext i ξ η
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hne : ((((models i).dim : ℝ) ^ (p⁻¹).toReal : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (schattenWeight_pos (models i) p).ne'
    conv_rhs => rw [sesq_basis_reconstruct (models i).basis (φ.toSesq i) ξ η]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [lp.coe_mk]
    rw [smul_smul, smul_smul]
    refine congrArg (fun c : ℂ ↦ c • φ.toSesq i ((models i).basis b) ((models i).basis a)) ?_
    calc (starRingEnd ℂ) ((models i).basis.repr ξ b) * (models i).basis.repr η a *
          ((((models i).dim : ℝ) ^ (p⁻¹).toReal : ℝ) : ℂ)⁻¹ *
          ((((models i).dim : ℝ) ^ (p⁻¹).toReal : ℝ) : ℂ)
        = (starRingEnd ℂ) ((models i).basis.repr ξ b) * (models i).basis.repr η a *
            (((((models i).dim : ℝ) ^ (p⁻¹).toReal : ℝ) : ℂ)⁻¹ *
              ((((models i).dim : ℝ) ^ (p⁻¹).toReal : ℝ) : ℂ)) := by ring
      _ = (starRingEnd ℂ) ((models i).basis.repr ξ b) * (models i).basis.repr η a := by
          rw [inv_mul_cancel₀ hne, mul_one]
  right_inv u := by
    ext x
    rcases x with ⟨i, a₀, b₀⟩
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hne : ((((models i).dim : ℝ) ^ (p⁻¹).toReal : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (schattenWeight_pos (models i) p).ne'
    simp only [lp.coe_mk]
    rw [sesq_basis_eval (models i).basis
      (fun ab ↦ ((((models i).dim : ℝ) ^ (p⁻¹).toReal : ℝ) : ℂ)⁻¹ • u ⟨i, ab⟩) a₀ b₀,
      smul_smul, mul_inv_cancel₀ hne, one_smul]
  map_add' φ ψ := by
    ext x
    rw [FunLike.coe_add, Pi.add_apply]
    change ((((models x.1).dim : ℝ) ^ (p⁻¹).toReal : ℝ) : ℂ) •
        ((φ.toSesq x.1 + ψ.toSesq x.1) ((models x.1).basis x.2.2) ((models x.1).basis x.2.1)) =
      ((((models x.1).dim : ℝ) ^ (p⁻¹).toReal : ℝ) : ℂ) •
        (φ.toSesq x.1 ((models x.1).basis x.2.2) ((models x.1).basis x.2.1)) +
      ((((models x.1).dim : ℝ) ^ (p⁻¹).toReal : ℝ) : ℂ) •
        (ψ.toSesq x.1 ((models x.1).basis x.2.2) ((models x.1).basis x.2.1))
    simp [smul_add]
  map_smul' c φ := by
    ext x
    rw [FunLike.coe_smul, Pi.smul_apply]
    change ((((models x.1).dim : ℝ) ^ (p⁻¹).toReal : ℝ) : ℂ) •
        ((c • φ.toSesq x.1) ((models x.1).basis x.2.2) ((models x.1).basis x.2.1)) =
      c • ((((models x.1).dim : ℝ) ^ (p⁻¹).toReal : ℝ) : ℂ) •
        (φ.toSesq x.1 ((models x.1).basis x.2.2) ((models x.1).basis x.2.1))
    simp [smul_comm _ c]

/-- Evaluation of `schattenSeqLinearEquiv` at an index `x : IrrepCoeffIndex models`. -/
@[simp]
theorem schattenSeqLinearEquiv_apply (models : ι → IrrepModel ℂ G) (p : ℝ≥0∞)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (φ : SchattenSeq models p E) (x : IrrepCoeffIndex models) :
    schattenSeqLinearEquiv models p E φ x =
      ((((models x.1).dim : ℝ) ^ (p⁻¹).toReal : ℝ) : ℂ) •
        φ.toSesq x.1 ((models x.1).basis x.2.2) ((models x.1).basis x.2.1) :=
  (rfl)

/-- Norm on `SchattenSeq models p E` for all `p : ℝ≥0∞`, induced from `lp`. -/
noncomputable instance SchattenSeq.instNorm
    {models : ι → IrrepModel ℂ G} {p : ℝ≥0∞}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    Norm (SchattenSeq models p E) where
  norm φ := ‖schattenSeqLinearEquiv models p E φ‖

theorem SchattenSeq.norm_def
    {models : ι → IrrepModel ℂ G} {p : ℝ≥0∞}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (φ : SchattenSeq models p E) :
    ‖φ‖ = ‖schattenSeqLinearEquiv models p E φ‖ :=
  rfl

noncomputable instance SchattenSeq.instNormedAddCommGroup
    {models : ι → IrrepModel ℂ G} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    NormedAddCommGroup (SchattenSeq models p E) :=
  fast_instance% AddGroupNorm.toNormedAddCommGroup
    { toFun := fun φ ↦ ‖schattenSeqLinearEquiv models p E φ‖
      map_zero' := by simp
      neg' := fun φ ↦ by simp
      add_le' := fun φ ψ ↦ by
        simpa only [map_add] using norm_add_le
          (schattenSeqLinearEquiv models p E φ) (schattenSeqLinearEquiv models p E ψ)
      eq_zero_of_map_eq_zero' := fun φ h ↦
        (schattenSeqLinearEquiv models p E).injective (by simpa using norm_eq_zero.mp h) }

noncomputable instance SchattenSeq.instNormedSpace
    {models : ι → IrrepModel ℂ G} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    NormedSpace ℂ (SchattenSeq models p E) where
  norm_smul_le c φ := by
    change ‖schattenSeqLinearEquiv models p E (c • φ)‖ ≤
      ‖c‖ * ‖schattenSeqLinearEquiv models p E φ‖
    rw [map_smul]
    exact norm_smul_le c (schattenSeqLinearEquiv models p E φ)

/-- Linear isometric equivalence between `SchattenSeq models p E` and
`lp (fun _ : IrrepCoeffIndex models ↦ E) p` for `1 ≤ p ≤ ∞`. -/
noncomputable def schattenSeqEquivLp (models : ι → IrrepModel ℂ G) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    SchattenSeq models p E ≃ₗᵢ[ℂ]
      lp (fun _ : IrrepCoeffIndex models ↦ E) p where
  __ := schattenSeqLinearEquiv models p E
  norm_map' _ := rfl

/-- Evaluation of `schattenSeqEquivLp` at an index `x : IrrepCoeffIndex models`. -/
@[simp]
theorem schattenSeqEquivLp_apply (models : ι → IrrepModel ℂ G) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (φ : SchattenSeq models p E) (x : IrrepCoeffIndex models) :
    schattenSeqEquivLp models p E φ x =
      ((((models x.1).dim : ℝ) ^ (p⁻¹).toReal : ℝ) : ℂ) •
        φ.toSesq x.1 ((models x.1).basis x.2.2) ((models x.1).basis x.2.1) :=
  (rfl)

noncomputable instance SchattenSeq.instCompleteSpace
    {models : ι → IrrepModel ℂ G} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] :
    CompleteSpace (SchattenSeq models p E) :=
  (schattenSeqEquivLp models p E).toIsometryEquiv.completeSpace_iff.2 inferInstance

/-- Norm-power formula in `SchattenSeq models p E` (`0 < p < ∞`):
`‖φ‖ ^ p.toReal = ∑' i, (models i).dim * ∑ a, ∑ b, ‖φ.toSesq i (basis b) (basis a)‖ ^ p.toReal`.
-/
theorem schattenSeq_norm_rpow_eq {models : ι → IrrepModel ℂ G} {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (φ : SchattenSeq models p E) :
    ‖φ‖ ^ p.toReal = ∑' i : ι, ((models i).dim : ℝ) *
      ∑ a : Fin (models i).dim, ∑ b : Fin (models i).dim,
        ‖φ.toSesq i ((models i).basis b) ((models i).basis a)‖ ^ p.toReal := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  rw [SchattenSeq.norm_def, lp.norm_rpow_eq_tsum hp_pos]
  have hsum : Summable fun x : IrrepCoeffIndex models ↦
      ‖schattenSeqLinearEquiv models p E φ x‖ ^ p.toReal :=
    (lp.memℓp (schattenSeqLinearEquiv models p E φ)).summable hp_pos
  rw [hsum.tsum_sigma' (fun _ ↦ Summable.of_finite)]
  refine tsum_congr fun i ↦ ?_
  rw [tsum_fintype, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [schattenSeqLinearEquiv_apply]
  exact norm_schattenWeight_smul_rpow (models i) hp0 hptop _

/-- Norm formula in `SchattenSeq models p E` (`0 < p < ∞`):
`‖φ‖ = (∑' i, (models i).dim * ∑ a, ∑ b, ‖φ.toSesq i (basis b) (basis a)‖ ^ p.toReal) ^
(1 / p.toReal)`. -/
theorem schattenSeq_norm_eq {models : ι → IrrepModel ℂ G} {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (φ : SchattenSeq models p E) :
    ‖φ‖ = (∑' i : ι, ((models i).dim : ℝ) *
      ∑ a : Fin (models i).dim, ∑ b : Fin (models i).dim,
        ‖φ.toSesq i ((models i).basis b) ((models i).basis a)‖ ^ p.toReal) ^ (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hnn : 0 ≤ ‖φ‖ := lp.norm_nonneg' (schattenSeqLinearEquiv models p E φ)
  rw [← schattenSeq_norm_rpow_eq hp0 hptop φ, ← Real.rpow_mul hnn,
    mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- Norm-power formula in `SchattenSeq models (ENNReal.ofReal r) E` for `0 < r`. -/
theorem schattenSeq_ofReal_norm_rpow_eq {models : ι → IrrepModel ℂ G} {r : ℝ} (hr : 0 < r)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (φ : SchattenSeq models (ENNReal.ofReal r) E) :
    ‖φ‖ ^ r = ∑' i : ι, ((models i).dim : ℝ) *
      ∑ a : Fin (models i).dim, ∑ b : Fin (models i).dim,
        ‖φ.toSesq i ((models i).basis b) ((models i).basis a)‖ ^ r := by
  simpa only [ENNReal.toReal_ofReal hr.le] using
    schattenSeq_norm_rpow_eq (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top φ

/-- Norm formula in `SchattenSeq models (ENNReal.ofReal r) E` for `0 < r`. -/
theorem schattenSeq_ofReal_norm_eq {models : ι → IrrepModel ℂ G} {r : ℝ} (hr : 0 < r)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (φ : SchattenSeq models (ENNReal.ofReal r) E) :
    ‖φ‖ = (∑' i : ι, ((models i).dim : ℝ) *
      ∑ a : Fin (models i).dim, ∑ b : Fin (models i).dim,
        ‖φ.toSesq i ((models i).basis b) ((models i).basis a)‖ ^ r) ^ (1 / r) := by
  simpa only [ENNReal.toReal_ofReal hr.le] using
    schattenSeq_norm_eq (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top φ

end SchattenBanach

end SchattenSequenceSpace

/-! ### Finite-dimensional `ℓᵖ`–`ℓᵠ` comparison and vector Fourier synthesis -/

section SynthesisAndComparison

/-- Finite-sum $\ell^p$–$\ell^q$ comparison (`0 < p ≤ q`): for any finite set `s : Finset α` and
nonnegative function `f : α → ℝ` on `s`,
`(∑ x ∈ s, f x ^ p) ^ (1 / p) ≤ (s.card : ℝ) ^ (1 / p - 1 / q) * (∑ x ∈ s, f x ^ q) ^ (1 / q)`. -/
theorem sum_rpow_le_rpow_sum_rpow {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    (∑ x ∈ s, f x ^ p) ^ (1 / p) ≤
      (s.card : ℝ) ^ (1 / p - 1 / q) * (∑ x ∈ s, f x ^ q) ^ (1 / q) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [Finset.sum_empty, Real.zero_rpow (one_div_ne_zero hp.ne')]
    positivity
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hq : 0 < q := hp.trans_le hpq
  have hr : 1 ≤ q / p := (one_le_div hp).mpr hpq
  let w : α → ℝ := fun _ ↦ (s.card : ℝ)⁻¹
  let z : α → ℝ := fun x ↦ f x ^ p
  have hw_nonneg : ∀ x ∈ s, 0 ≤ w x := fun _ _ ↦ by positivity
  have hw_sum : ∑ x ∈ s, w x = 1 := by
    simp [w, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  have hz_nonneg : ∀ x ∈ s, 0 ≤ z x := fun x hx ↦ Real.rpow_nonneg (hf x hx) p
  have hjensen := Real.rpow_arith_mean_le_arith_mean_rpow s w z hw_nonneg hw_sum hz_nonneg hr
  have hlhs_eq : ∑ x ∈ s, w x * z x = (s.card : ℝ)⁻¹ * ∑ x ∈ s, f x ^ p := by
    simp [w, z, Finset.mul_sum]
  have hrhs_eq : ∑ x ∈ s, w x * z x ^ (q / p) = (s.card : ℝ)⁻¹ * ∑ x ∈ s, f x ^ q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp only [w, z, ← Real.rpow_mul (hf x hx), mul_div_cancel₀ q hp.ne']
  rw [hlhs_eq, hrhs_eq] at hjensen
  have h1q : 0 ≤ (1 / q : ℝ) := by positivity
  have hrpow := Real.rpow_le_rpow
    (Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr hcard_pos.le)
      (Finset.sum_nonneg fun x hx ↦ Real.rpow_nonneg (hf x hx) p)) (q / p))
    hjensen h1q
  have hexp1 : (q / p) * (1 / q) = 1 / p := by
    field_simp [hp.ne', hq.ne']
  rw [← Real.rpow_mul (mul_nonneg (inv_nonneg.mpr hcard_pos.le)
      (Finset.sum_nonneg fun x hx ↦ Real.rpow_nonneg (hf x hx) p)),
    hexp1,
    Real.mul_rpow (inv_nonneg.mpr hcard_pos.le)
      (Finset.sum_nonneg fun x hx ↦ Real.rpow_nonneg (hf x hx) p),
    Real.mul_rpow (inv_nonneg.mpr hcard_pos.le)
      (Finset.sum_nonneg fun x hx ↦ Real.rpow_nonneg (hf x hx) q)] at hrpow
  have hmul := mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg hcard_pos.le (1 / p))
  have hcancel : (s.card : ℝ) ^ (1 / p) * ((s.card : ℝ)⁻¹) ^ (1 / p) = 1 := by
    rw [← Real.mul_rpow hcard_pos.le (inv_nonneg.mpr hcard_pos.le),
      mul_inv_cancel₀ hcard_pos.ne', Real.one_rpow]
  have hexp2 : (s.card : ℝ) ^ (1 / p) * ((s.card : ℝ)⁻¹) ^ (1 / q) =
      (s.card : ℝ) ^ (1 / p - 1 / q) := by
    rw [Real.inv_rpow hcard_pos.le, ← Real.rpow_neg hcard_pos.le,
      ← Real.rpow_add hcard_pos, ← sub_eq_add_neg]
  calc (∑ x ∈ s, f x ^ p) ^ (1 / p)
      = ((s.card : ℝ) ^ (1 / p) * ((s.card : ℝ)⁻¹) ^ (1 / p)) *
          (∑ x ∈ s, f x ^ p) ^ (1 / p) := by rw [hcancel, one_mul]
    _ = (s.card : ℝ) ^ (1 / p) *
          (((s.card : ℝ)⁻¹) ^ (1 / p) * (∑ x ∈ s, f x ^ p) ^ (1 / p)) := by ring
    _ ≤ (s.card : ℝ) ^ (1 / p) *
          (((s.card : ℝ)⁻¹) ^ (1 / q) * (∑ x ∈ s, f x ^ q) ^ (1 / q)) := hmul
    _ = ((s.card : ℝ) ^ (1 / p) * ((s.card : ℝ)⁻¹) ^ (1 / q)) *
          (∑ x ∈ s, f x ^ q) ^ (1 / q) := by ring
    _ = (s.card : ℝ) ^ (1 / p - 1 / q) * (∑ x ∈ s, f x ^ q) ^ (1 / q) := by rw [hexp2]

section VectorSynthesis

variable {G E : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Entrywise representation-block $\ell^p$–$\ell^q$ comparison (`0 < p ≤ q`): on the `dim × dim`
matrix-coefficient block of `models i` in the basis `(models i).basis`,
`(∑ a, ∑ b, ‖φ i (basis b) (basis a)‖ ^ p) ^ (1 / p) ≤ ((models i).dim ^ 2) ^ (1 / p - 1 / q) *
(∑ a, ∑ b, ‖φ i (basis b) (basis a)‖ ^ q) ^ (1 / q)`. -/
theorem schattenBlock_norm_rpow_le {ι : Type*} (models : ι → IrrepModel ℂ G)
    (φ : SchattenSesq models E) (i : ι) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    (∑ a : Fin (models i).dim, ∑ b : Fin (models i).dim,
        ‖φ i ((models i).basis b) ((models i).basis a)‖ ^ p) ^ (1 / p) ≤
      (((models i).dim : ℝ) ^ 2) ^ (1 / p - 1 / q) *
        (∑ a : Fin (models i).dim, ∑ b : Fin (models i).dim,
          ‖φ i ((models i).basis b) ((models i).basis a)‖ ^ q) ^ (1 / q) := by
  have h := sum_rpow_le_rpow_sum_rpow
    (Finset.univ : Finset (Fin (models i).dim × Fin (models i).dim))
    (f := fun ab ↦ ‖φ i ((models i).basis ab.2) ((models i).basis ab.1)‖)
    (fun _ _ ↦ norm_nonneg _) hp hpq
  simpa [Fintype.sum_prod_type, sq] using h

/-- Finite-support vector-valued Fourier synthesis $\mathcal{F}_S^{-1}(\varphi) \in C(G, E)$
defined by
`x ↦ ∑ i ∈ S, (models i).dim • ∑ a, ∑ b, ⟪(models i).rep x (basis a), basis b⟫_ℂ •
φ i (basis b) (basis a)`. -/
noncomputable def vecFourierSynthesis {ι : Type*} (models : ι → IrrepModel ℂ G)
    (S : Finset ι) (φ : SchattenSesq models E) : C(G, E) :=
  ∑ i ∈ S,
    { toFun := fun x ↦ ((models i).dim : ℂ) •
        ∑ a : Fin (models i).dim, ∑ b : Fin (models i).dim,
          ⟪(models i).rep x ((models i).basis a), (models i).basis b⟫_ℂ •
            φ i ((models i).basis b) ((models i).basis a)
      continuous_toFun := by
        have hrep := (models i).continuous_rep
        fun_prop }

/-- Pointwise evaluation formula for `vecFourierSynthesis`. -/
@[simp, grind =]
theorem vecFourierSynthesis_apply {ι : Type*} (models : ι → IrrepModel ℂ G)
    (S : Finset ι) (φ : SchattenSesq models E) (x : G) :
    vecFourierSynthesis models S φ x =
      ∑ i ∈ S, ((models i).dim : ℂ) •
        ∑ a : Fin (models i).dim, ∑ b : Fin (models i).dim,
          ⟪(models i).rep x ((models i).basis a), (models i).basis b⟫_ℂ •
            φ i ((models i).basis b) ((models i).basis a) := by
  rw [vecFourierSynthesis, FunLike.coe_sum, Finset.sum_apply]
  rfl

/-- Pointwise norm bound for `vecFourierSynthesis`. -/
theorem norm_vecFourierSynthesis_apply_le {ι : Type*} (models : ι → IrrepModel ℂ G)
    (S : Finset ι) (φ : SchattenSesq models E) (x : G) :
    ‖vecFourierSynthesis models S φ x‖ ≤
      ∑ i ∈ S, ((models i).dim : ℝ) *
        ∑ a : Fin (models i).dim, ∑ b : Fin (models i).dim,
          ‖φ i ((models i).basis b) ((models i).basis a)‖ := by
  rw [vecFourierSynthesis_apply]
  refine (norm_sum_le S _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
  rw [norm_smul]
  have hcoeff : ‖⟪(models i).rep x ((models i).basis a), (models i).basis b⟫_ℂ‖ ≤ 1 := by
    have hle := (models i).isUnitary.norm_inner_map_le x ((models i).basis a) ((models i).basis b)
    simpa [(models i).basis.norm_eq_one a, (models i).basis.norm_eq_one b] using hle
  exact mul_le_of_le_one_left (norm_nonneg _) hcoeff

/-- Uniform norm bound in `C(G, E)` for `vecFourierSynthesis`. -/
theorem norm_vecFourierSynthesis_le [CompactSpace G] {ι : Type*} (models : ι → IrrepModel ℂ G)
    (S : Finset ι) (φ : SchattenSesq models E) :
    ‖vecFourierSynthesis models S φ‖ ≤
      ∑ i ∈ S, ((models i).dim : ℝ) *
        ∑ a : Fin (models i).dim, ∑ b : Fin (models i).dim,
          ‖φ i ((models i).basis b) ((models i).basis a)‖ := by
  rw [ContinuousMap.norm_le _ (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ norm_nonneg _))]
  exact norm_vecFourierSynthesis_apply_le models S φ

end VectorSynthesis

end SynthesisAndComparison

section CompactSynthesis

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Schur synthesis orthogonality for `vecFourierSynthesis`: for any irreducible skeleton
`h : IsIrrepSkeleton models`, finite set `S : Finset ι`, sesquilinear family `φ`, and `i₀ : ι`,
`fourierSesqFun (models i₀) (vecFourierSynthesis models S φ) ξ η = if i₀ ∈ S then φ i₀ ξ η else 0`.
-/
theorem fourierSesqFun_vecFourierSynthesis {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) (S : Finset ι) (φ : SchattenSesq models E) (i₀ : ι)
    [Decidable (i₀ ∈ S)] (ξ η : EuclideanSpace ℂ (Fin (models i₀).dim)) :
    fourierSesqFun (models i₀) (vecFourierSynthesis models S φ) ξ η =
      if i₀ ∈ S then φ i₀ ξ η else 0 := by
  let g : C(G, E) := vecFourierSynthesis models S φ
  let hg : Integrable g (haarProb G) := integrable_continuousMap G g
  let LHS : EuclideanSpace ℂ (Fin (models i₀).dim) →ₗ⋆[ℂ]
      EuclideanSpace ℂ (Fin (models i₀).dim) →ₗ[ℂ] E := fourierSesq (models i₀) hg
  let RHS : EuclideanSpace ℂ (Fin (models i₀).dim) →ₗ⋆[ℂ]
      EuclideanSpace ℂ (Fin (models i₀).dim) →ₗ[ℂ] E := if i₀ ∈ S then φ i₀ else 0
  have heq : LHS = RHS := by
    refine sesq_ext_basis (models i₀).basis fun c d' ↦ ?_
    change fourierSesqFun (models i₀) g ((models i₀).basis d') ((models i₀).basis c) =
      (if i₀ ∈ S then φ i₀ else 0) ((models i₀).basis d') ((models i₀).basis c)
    rw [fourierSesqFun_def]
    have hfun : (fun x : G ↦
        ⟪((models i₀).rep x).adjoint ((models i₀).basis d'), (models i₀).basis c⟫_ℂ • g x) =
        fun x : G ↦ ∑ i ∈ S, ∑ a : Fin (models i).dim, ∑ b : Fin (models i).dim,
          (((models i).dim : ℂ) *
            ((starRingEnd ℂ) ⟪(models i₀).rep x ((models i₀).basis c), (models i₀).basis d'⟫_ℂ *
              ⟪(models i).rep x ((models i).basis a), (models i).basis b⟫_ℂ)) •
            φ i ((models i).basis b) ((models i).basis a) := by
      ext x
      simp only [g, vecFourierSynthesis_apply, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦
        Finset.sum_congr rfl fun b _ ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left ((models i₀).rep x)
        ((models i₀).basis c) ((models i₀).basis d'), inner_conj_symm]
      ring_nf
    rw [hfun]
    have hint : ∀ (i : ι) (a b : Fin (models i).dim),
        Integrable (fun x : G ↦
          (((models i).dim : ℂ) *
            ((starRingEnd ℂ) ⟪(models i₀).rep x ((models i₀).basis c), (models i₀).basis d'⟫_ℂ *
              ⟪(models i).rep x ((models i).basis a), (models i).basis b⟫_ℂ)) •
            φ i ((models i).basis b) ((models i).basis a)) (haarProb G) := fun i a b ↦ by
      have hrep0 := (models i₀).continuous_rep
      have hrepi := (models i).continuous_rep
      have hc : Continuous fun x : G ↦
          (((models i).dim : ℂ) *
            ((starRingEnd ℂ) ⟪(models i₀).rep x ((models i₀).basis c), (models i₀).basis d'⟫_ℂ *
              ⟪(models i).rep x ((models i).basis a), (models i).basis b⟫_ℂ)) := by fun_prop
      exact (hc.smul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum S fun i _ ↦ integrable_finsetSum _ fun a _ ↦
      integrable_finsetSum _ fun b _ ↦ hint i a b]
    have hsum_eq : (∑ i ∈ S, ∫ x : G, ∑ a : Fin (models i).dim, ∑ b : Fin (models i).dim,
        (((models i).dim : ℂ) *
          ((starRingEnd ℂ) ⟪(models i₀).rep x ((models i₀).basis c), (models i₀).basis d'⟫_ℂ *
            ⟪(models i).rep x ((models i).basis a), (models i).basis b⟫_ℂ)) •
          φ i ((models i).basis b) ((models i).basis a) ∂haarProb G) =
        ∑ i ∈ S, ∑ a : Fin (models i).dim, ∑ b : Fin (models i).dim,
          (((models i).dim : ℂ) *
            ⟪ContRepresentation.matrixCoeffLp (models i₀).rep (models i₀).continuous_rep
                ((models i₀).basis c) ((models i₀).basis d'),
              ContRepresentation.matrixCoeffLp (models i).rep (models i).continuous_rep
                ((models i).basis a) ((models i).basis b)⟫_ℂ) •
            φ i ((models i).basis b) ((models i).basis a) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint i a b]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_finsetSum _ fun b _ ↦ hint i a b]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [integral_smul_const, integral_const_mul, ContRepresentation.inner_matrixCoeffLp]
      simp_rw [mul_comm]
    rw [hsum_eq]
    by_cases hmem : i₀ ∈ S
    · simp only [hmem, ↓reduceIte]
      rw [Finset.sum_eq_single i₀]
      · have hd0 : ((models i₀).dim : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (models i₀).dim_pos.ne'
        have hterm : ∀ (a b : Fin (models i₀).dim),
            (((models i₀).dim : ℂ) *
              ⟪ContRepresentation.matrixCoeffLp (models i₀).rep (models i₀).continuous_rep
                  ((models i₀).basis c) ((models i₀).basis d'),
                ContRepresentation.matrixCoeffLp (models i₀).rep (models i₀).continuous_rep
                  ((models i₀).basis a) ((models i₀).basis b)⟫_ℂ) •
              φ i₀ ((models i₀).basis b) ((models i₀).basis a) =
              ((if c = a then (1 : ℂ) else 0) * (if d' = b then (1 : ℂ) else 0)) •
                φ i₀ ((models i₀).basis b) ((models i₀).basis a) := by
          intro a b
          rw [(models i₀).rep.schur_orthogonality_basis (models i₀).continuous_rep
            (models i₀).isUnitary (models i₀).isIrreducible (models i₀).basis d' c b a,
            ← mul_assoc, mul_inv_cancel₀ hd0, one_mul]
        simp_rw [hterm]
        rw [Finset.sum_eq_single c]
        · rw [Finset.sum_eq_single d']
          · simp
          · intro b _ hb
            simp [hb.symm]
          · intro hd0'
            exact absurd (Finset.mem_univ d') hd0'
        · intro a _ ha
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          simp [ha.symm]
        · intro hc0
          exact absurd (Finset.mem_univ c) hc0
      · intro i _ hne
        refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
        rw [(models i₀).rep.schur_orthogonality (models i₀).continuous_rep
          (models i).rep (models i).continuous_rep (models i).isUnitary
          (models i₀).isIrreducible (models i).isIrreducible
          (h.pairwise_isEmpty_equiv hne.symm), mul_zero, zero_smul]
      · intro hnot
        exact absurd hmem hnot
    · simp only [hmem, ↓reduceIte, LinearMap.zero_apply]
      refine Finset.sum_eq_zero fun i hiS ↦
        Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      have hne : i₀ ≠ i := fun heq ↦ hmem (heq ▸ hiS)
      rw [(models i₀).rep.schur_orthogonality (models i₀).continuous_rep
        (models i).rep (models i).continuous_rep (models i).isUnitary
        (models i₀).isIrreducible (models i).isIrreducible
        (h.pairwise_isEmpty_equiv hne), mul_zero, zero_smul]
  have heval := DFunLike.congr_fun (DFunLike.congr_fun heq ξ) η
  by_cases hmem : i₀ ∈ S
  · simpa only [LHS, RHS, ite_eq_left hmem, fourierSesq_apply] using heval
  · simpa only [LHS, RHS, ite_eq_right hmem, LinearMap.zero_apply, fourierSesq_apply] using heval

/-- Uniform Weierstrass synthesis for $\mathscr{S}_1$ coefficient families: if
`h : IsIrrepSkeleton models`, `[CompleteSpace E]`, and `φ : SchattenSesq models E` satisfies
`Summable fun i ↦ (models i).dim * ∑ a, ∑ b, ‖φ i (basis b) (basis a)‖`, then there exists
`g : C(G, E)` such that `fourierSesqFun (models i) g ξ η = φ i ξ η` for all `i, ξ, η`. -/
theorem exists_continuousMap_fourierSesqFun_eq {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) (φ : SchattenSesq models E)
    (hφ : Summable fun i : ι ↦ ((models i).dim : ℝ) *
      ∑ a : Fin (models i).dim, ∑ b : Fin (models i).dim,
        ‖φ i ((models i).basis b) ((models i).basis a)‖) :
    ∃ g : C(G, E), ∀ (i : ι) (ξ η : EuclideanSpace ℂ (Fin (models i).dim)),
      fourierSesqFun (models i) g ξ η = φ i ξ η := by
  classical
  have hcomp : CompleteSpace C(G, E) :=
    (ContinuousMap.isometryEquivBoundedOfCompact G E).completeSpace_iff.2 inferInstance
  let u : ι → C(G, E) := fun i ↦ vecFourierSynthesis models {i} φ
  have hu_norm : Summable fun i : ι ↦ ‖u i‖ := by
    refine Summable.of_nonneg_of_le (fun i ↦ norm_nonneg (u i)) (fun i ↦ ?_) hφ
    simpa [u] using norm_vecFourierSynthesis_le models {i} φ
  have hu_sum : Summable u := hu_norm.of_norm
  let g : C(G, E) := ∑' i : ι, u i
  refine ⟨g, fun i₀ ξ η ↦ ?_⟩
  let L : C(G, E) →L[ℂ] E := LinearMap.mkContinuous
    { toFun := fun f ↦ fourierSesqFun (models i₀) f ξ η
      map_add' := fun f₁ f₂ ↦ fourierSesqFun_add (models i₀)
        (integrable_continuousMap G f₁) (integrable_continuousMap G f₂) ξ η
      map_smul' := fun c f ↦ fourierSesqFun_smul (models i₀) c f ξ η }
    (‖ξ‖ * ‖η‖) fun f ↦ by
      refine (norm_fourierSesqFun_le (models i₀) (integrable_continuousMap G f) ξ η).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg ξ) (norm_nonneg η))
      have hint_le : ∫ x : G, ‖f x‖ ∂haarProb G ≤ ∫ _ : G, ‖f‖ ∂haarProb G :=
        integral_mono (integrable_continuousMap G f).norm (integrable_const ‖f‖)
          fun x ↦ f.norm_coe_le_norm x
      simpa using hint_le
  have htend_g : Tendsto (fun S : Finset ι ↦ vecFourierSynthesis models S φ) atTop (𝓝 g) := by
    have hsum_eq : (fun S : Finset ι ↦ ∑ i ∈ S, u i) =
        fun S : Finset ι ↦ vecFourierSynthesis models S φ := by
      ext S x
      simp [u, vecFourierSynthesis_apply]
    simpa [HasSum, hsum_eq] using hu_sum.hasSum
  have htend_L : Tendsto
      (fun S : Finset ι ↦ fourierSesqFun (models i₀) (vecFourierSynthesis models S φ) ξ η)
      atTop (𝓝 (fourierSesqFun (models i₀) g ξ η)) :=
    L.continuous.tendsto g |>.comp htend_g
  have hevent : ∀ᶠ S : Finset ι in atTop,
      fourierSesqFun (models i₀) (vecFourierSynthesis models S φ) ξ η = φ i₀ ξ η := by
    refine Filter.eventually_atTop.2 ⟨{i₀}, fun S hS ↦ ?_⟩
    have hi₀ : i₀ ∈ S := hS (Finset.mem_singleton_self i₀)
    rw [fourierSesqFun_vecFourierSynthesis h S φ i₀ ξ η, ite_eq_left hi₀]
  exact tendsto_nhds_unique htend_L (tendsto_const_nhds.congr' (hevent.mono fun _ hx ↦ hx.symm))

end CompactSynthesis

end CompactGroupHarmonic
