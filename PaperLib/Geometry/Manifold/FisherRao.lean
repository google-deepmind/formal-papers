module

public import PaperLib.Geometry.Diffeomorphism.Orientation
public import PaperLib.Geometry.Manifold.PositiveDensity

import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables
import TauCeti.Geometry.Manifold.Diffeomorph.Extend
import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation

/-!
# Diffeomorphism Pushforward and the Infinite-Dimensional Fisher–Rao Metric

Pushforward actions of smooth diffeomorphisms on differential forms and positive/probability
densities, localized radial chart perturbations, and the infinite-dimensional Fisher–Rao
Riemannian metric on $\mathrm{Dens}_+(M)$ and $\mathrm{Prob}(M)$:

1. **Diffeomorphism pushforward and volume-preserving diffeomorphisms**: pushforward
   `Manifold.mpushforward` (`φ_* a = (φ⁻¹)^* a`) as a left `Diff I M ∞`-action by linear
   automorphisms `Manifold.mpushforwardLinearEquiv`, preservation of positive densities
   `Manifold.PositiveDensity.mpushforward`, top-form integrals
   `Manifold.integralTopForm_mpushforward`, and probability densities
   `Manifold.ProbabilityDensity.mpushforward`, Radon–Nikodym equivariance
   `Manifold.smoothTopFormRatio_mpushforward`, and subgroup closure of volume-preserving
   diffeomorphisms `Manifold.IsVolumePreserving` (with circle translation witnesses
   `Manifold.isVolumePreserving_addCircleAddRight`).
2. **Localized radial chart perturbations**: `Manifold.exists_radial_chart_diffeomorph`
   constructing an orientation-preserving diffeomorphism supported inside a closed chart ball with
   prescribed nontrivial Jacobian `(1 + c)⁻¹ ^ k` at a chosen point `x₀`, and corollary
   `Manifold.exists_not_isVolumePreserving` in positive dimension.
3. **The infinite-dimensional Fisher–Rao Riemannian metric**: `Manifold.fisherRaoMetric`
   ($G_\mu(a, b) = \int_M (a/\mu)(b/\mu)\,\mu$), background-density representation
   `Manifold.fisherRaoMetric_eq_integral_lam`, symmetry, bilinearity, strict positive
   definiteness, Cauchy–Schwarz inequality `Manifold.fisherRaoMetric_sq_le`, full
   $\mathrm{Diff}_+(M)$-invariance `Manifold.fisherRaoMetric_mpushforward`, unit radial norm
   `Manifold.fisherRaoMetric_prob_self`, and radial orthogonality
   `Manifold.fisherRaoMetric_probTangent_right` on $T_\mu \mathrm{Prob}(M)$.

## Main declarations

- `Manifold.mpushforward`, `Manifold.mpushforwardLinearEquiv`,
  `Manifold.IsPositiveTopForm.mpushforward`, `Manifold.PositiveDensity.mpushforward`,
  `Manifold.integralTopForm_mpushforward`, `Manifold.integralTopForm_funSMulₗ_mpushforward`,
  `Manifold.IsProbTangent.mpushforward`, `Manifold.ProbabilityDensity.mpushforward`,
  `Manifold.smoothTopFormRatio_mpushforward`,
  `Manifold.smoothTopFormRatio_mpushforward_comp_pos`.
- `Manifold.IsVolumePreserving`, `Manifold.IsVolumePreserving.one`,
  `Manifold.IsVolumePreserving.mul`, `Manifold.IsVolumePreserving.inv`,
  `Manifold.isVolumePreserving_iff_mpullback`,
  `Manifold.isVolumePreserving_addCircleAddRight`.
- `Manifold.exists_radial_chart_diffeomorph`, `Manifold.exists_not_isVolumePreserving`.
- `Manifold.fisherRaoMetric`, `Manifold.fisherRaoMetric_eq_integral_lam`,
  `Manifold.fisherRaoMetric_self_pos`, `Manifold.fisherRaoMetric_self_eq_zero_iff`,
  `Manifold.eq_zero_of_forall_fisherRaoMetric_eq_zero`, `Manifold.fisherRaoMetric_sq_le`,
  `Manifold.fisherRaoMetric_mpushforward`, `Manifold.fisherRaoMetric_self_apply`,
  `Manifold.fisherRaoMetric_prob_self`, `Manifold.fisherRaoMetric_probTangent_right`.

## References

* Martin Bauer, Alice Le Brigant, Cy Maor, *A Riemannian viewpoint on the Amari-Cencov
  $α$-connections and Proudman-Johnson equations*, arXiv:2508.00371 (2025) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Bundle FiberBundle Filter MeasureTheory Metric Set
open scoped ContDiff Manifold NNReal Topology

namespace Manifold

open TauCeti

/-! ### Diffeomorphism pushforward on smooth differential forms -/

section Pushforward

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

/-- Pushforward of a smooth differential form along a smooth diffeomorphism `φ : Diff I M ∞`,
defined as pullback along the inverse diffeomorphism: `φ_* a = (φ⁻¹)^* a`. -/
def mpushforward (φ : Diff I M ∞) (a : SmoothForm I M ℝ k) : SmoothForm I M ℝ k :=
  SmoothForm.mpullback φ.symm φ.symm.contMDiff a

/-- Definitional formula for `mpushforward`. -/
theorem mpushforward_def (φ : Diff I M ∞) (a : SmoothForm I M ℝ k) :
    mpushforward φ a = SmoothForm.mpullback φ.symm φ.symm.contMDiff a := (rfl)

@[simp, grind =]
theorem mpushforward_apply (φ : Diff I M ∞) (a : SmoothForm I M ℝ k)
    (x : M) (v : Fin k → TangentSpace I x) :
    (mpushforward φ a).val x v =
      a.val (φ.symm x) (fun i ↦ mfderiv I I φ.symm x (v i)) :=
  SmoothForm.mpullback_apply φ.symm φ.symm.contMDiff a x v

@[simp, grind =]
theorem mpushforward_one (a : SmoothForm I M ℝ k) :
    mpushforward (1 : Diff I M ∞) a = a := by
  ext x v; rw [mpushforward_apply]
  have h1 : ((1 : Diff I M ∞).symm : M → M) = id := (rfl)
  rw [h1, mfderiv_id]; rfl

@[simp, grind =]
theorem mpushforward_mul (φ ψ : Diff I M ∞) (a : SmoothForm I M ℝ k) :
    mpushforward (φ * ψ) a = mpushforward φ (mpushforward ψ a) := by
  apply Subtype.ext
  rw [mpushforward_def, mpushforward_def, mpushforward_def,
    SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, SmoothForm.coe_mpullback,
    ← TauCeti.mpullback_comp (φ.symm.mdifferentiable (by simp))
      (ψ.symm.mdifferentiable (by simp))]
  rfl

@[simp, grind =]
theorem mpushforward_inv_mpushforward (φ : Diff I M ∞) (a : SmoothForm I M ℝ k) :
    mpushforward φ⁻¹ (mpushforward φ a) = a := by
  rw [← mpushforward_mul, inv_mul_cancel, mpushforward_one]

@[simp, grind =]
theorem mpushforward_mpushforward_inv (φ : Diff I M ∞) (a : SmoothForm I M ℝ k) :
    mpushforward φ (mpushforward φ⁻¹ a) = a := by
  rw [← mpushforward_mul, mul_inv_cancel, mpushforward_one]

@[simp, grind =]
theorem mpushforward_zero (φ : Diff I M ∞) :
    mpushforward φ (0 : SmoothForm I M ℝ k) = 0 :=
  map_zero (SmoothForm.mpullback φ.symm φ.symm.contMDiff)

@[simp, grind =]
theorem mpushforward_add (φ : Diff I M ∞) (a b : SmoothForm I M ℝ k) :
    mpushforward φ (a + b) = mpushforward φ a + mpushforward φ b :=
  map_add (SmoothForm.mpullback φ.symm φ.symm.contMDiff) a b

@[simp, grind =]
theorem mpushforward_smul (φ : Diff I M ∞) (c : ℝ) (a : SmoothForm I M ℝ k) :
    mpushforward φ (c • a) = c • mpushforward φ a :=
  map_smul (SmoothForm.mpullback φ.symm φ.symm.contMDiff) c a

@[simp, grind =]
theorem mpushforward_neg (φ : Diff I M ∞) (a : SmoothForm I M ℝ k) :
    mpushforward φ (-a) = -mpushforward φ a :=
  map_neg (SmoothForm.mpullback φ.symm φ.symm.contMDiff) a

@[simp, grind =]
theorem mpushforward_sub (φ : Diff I M ∞) (a b : SmoothForm I M ℝ k) :
    mpushforward φ (a - b) = mpushforward φ a - mpushforward φ b :=
  map_sub (SmoothForm.mpullback φ.symm φ.symm.contMDiff) a b

/-- Pushforward of `f • a` satisfies `φ_* (f • a) = (f ∘ φ⁻¹) • (φ_* a)`. -/
theorem mpushforward_funSMulₗ (φ : Diff I M ∞) (f : C^∞⟮I, M; ℝ⟯) (a : SmoothForm I M ℝ k) :
    mpushforward φ (SmoothForm.funSMulₗ f a) =
      SmoothForm.funSMulₗ (f.comp φ.symm.toContMDiffMap) (mpushforward φ a) := by
  ext x v
  rw [mpushforward_apply, SmoothForm.coe_funSMulₗ, SmoothForm.coe_funSMulₗ,
    smul_apply, smul_apply, mpushforward_apply]
  rfl

/-- Real-linear automorphism of `SmoothForm I M ℝ k` induced by diffeomorphism pushforward,
with inverse `mpushforward φ⁻¹`. -/
def mpushforwardLinearEquiv (φ : Diff I M ∞) : SmoothForm I M ℝ k ≃ₗ[ℝ] SmoothForm I M ℝ k where
  toFun := mpushforward φ
  map_add' := mpushforward_add φ
  map_smul' := mpushforward_smul φ
  invFun := mpushforward φ⁻¹
  left_inv := mpushforward_inv_mpushforward φ
  right_inv := mpushforward_mpushforward_inv φ

@[simp, grind =]
theorem mpushforwardLinearEquiv_apply (φ : Diff I M ∞) (a : SmoothForm I M ℝ k) :
    mpushforwardLinearEquiv φ a = mpushforward φ a := (rfl)

@[simp, grind =]
theorem mpushforwardLinearEquiv_symm_apply (φ : Diff I M ∞) (a : SmoothForm I M ℝ k) :
    (mpushforwardLinearEquiv φ).symm a = mpushforward φ⁻¹ a := (rfl)

end Pushforward

/-! ### Pushforward on densities, volume preservation, radial perturbations, and Fisher–Rao -/

section PositivePushforwardAndFisherRao

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

/-- Pushforward by an orientation-preserving diffeomorphism preserves positive top forms. -/
theorem IsPositiveTopForm.mpushforward {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {μ : SmoothForm I M ℝ k} (hμ : IsPositiveTopForm o μ) {φ : Diff I M ∞}
    (hφ : Diffeomorph.IsOrientationPreserving o o φ) :
    IsPositiveTopForm o (Manifold.mpushforward φ μ) := by
  rw [isPositiveTopForm_iff] at hμ ⊢
  intro x b hb
  obtain ⟨e, he, hor⟩ := (TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff
    o o φ.symm x).mp (hφ.symm (by simp) x)
  have hval : (Manifold.mpushforward φ μ).val x b =
      μ.val (φ.symm x) (b.map e.toLinearEquiv) := by
    rw [mpushforward_apply]; congr 1; ext i; rw [Module.Basis.map_apply, ← he]; rfl
  rw [hval]
  exact hμ (φ.symm x) (b.map e.toLinearEquiv)
    (by rw [Module.Basis.orientation_map, hb]; exact hor)

/-- Pushforward of a `PositiveDensity` by an orientation-preserving diffeomorphism. -/
def PositiveDensity.mpushforward {o : TauCeti.Manifold.Orientation I M (Fin k)}
    (μ : PositiveDensity o) (φ : Diff I M ∞)
    (hφ : Diffeomorph.IsOrientationPreserving o o φ) : PositiveDensity o :=
  ⟨Manifold.mpushforward φ μ.toSmoothForm, μ.isPositive.mpushforward hφ⟩

/-- Definitional formula for `PositiveDensity.mpushforward`. -/
theorem PositiveDensity.mpushforward_def {o : TauCeti.Manifold.Orientation I M (Fin k)}
    (μ : PositiveDensity o) (φ : Diff I M ∞)
    (hφ : Diffeomorph.IsOrientationPreserving o o φ) :
    μ.mpushforward φ hφ =
      ⟨Manifold.mpushforward φ μ.toSmoothForm, μ.isPositive.mpushforward hφ⟩ := (rfl)

@[simp, grind =]
theorem PositiveDensity.toSmoothForm_mpushforward {o : TauCeti.Manifold.Orientation I M (Fin k)}
    (μ : PositiveDensity o) (φ : Diff I M ∞)
    (hφ : Diffeomorph.IsOrientationPreserving o o φ) :
    (μ.mpushforward φ hφ).toSmoothForm = Manifold.mpushforward φ μ.toSmoothForm := (rfl)

@[simp, grind =]
theorem PositiveDensity.mpushforward_one {o : TauCeti.Manifold.Orientation I M (Fin k)}
    (μ : PositiveDensity o) (h1 : Diffeomorph.IsOrientationPreserving o o (1 : Diff I M ∞)) :
    μ.mpushforward 1 h1 = μ :=
  PositiveDensity.ext (Manifold.mpushforward_one μ.toSmoothForm)

/-- Group action compatibility `(φ * ψ)_* μ = φ_* (ψ_* μ)` on `PositiveDensity o`. -/
theorem PositiveDensity.mpushforward_mul {o : TauCeti.Manifold.Orientation I M (Fin k)}
    (μ : PositiveDensity o) (φ ψ : Diff I M ∞)
    (hφ : Diffeomorph.IsOrientationPreserving o o φ)
    (hψ : Diffeomorph.IsOrientationPreserving o o ψ) :
    μ.mpushforward (φ * ψ) (hφ.mul hψ) = (μ.mpushforward ψ hψ).mpushforward φ hφ :=
  PositiveDensity.ext (Manifold.mpushforward_mul φ ψ μ.toSmoothForm)

/-- On an oriented smooth manifold, pushforward along an orientation-preserving diffeomorphism
preserves top-form integrals: `∫_M φ_* a = ∫_M a`. -/
theorem integralTopForm_mpushforward
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (φ : Diff I M ∞)
    (hφ : Diffeomorph.IsOrientationPreserving o o φ) (a : SmoothForm I M ℝ k) :
    integralTopForm o (mpushforward φ a).val = integralTopForm o a.val := by
  rw [mpushforward_def, SmoothForm.coe_mpullback]
  have hsurj : Function.Surjective (φ.symm : M → M) := φ.symm.surjective
  have hrange : _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) a.val ⊆ range (φ.symm : M → M) := by
    rw [hsurj.range_eq]; exact subset_univ _
  exact φ.symm.toHomeomorph.isOpenEmbedding.integralTopForm_mpullback_of_isOrientationPreservingAt
    (fun x ↦ hφ.symm (by simp) x) hrange

/-- Change-of-variables identity `∫_M f • (φ_* a) = ∫_M (f ∘ φ) • a` for smooth functions and
top forms under orientation-preserving pushforward. -/
theorem integralTopForm_funSMulₗ_mpushforward
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (φ : Diff I M ∞)
    (hφ : Diffeomorph.IsOrientationPreserving o o φ) (f : C^∞⟮I, M; ℝ⟯)
    (a : SmoothForm I M ℝ k) :
    integralTopForm o (SmoothForm.funSMulₗ f (mpushforward φ a)).val =
      integralTopForm o (SmoothForm.funSMulₗ (f.comp φ.toContMDiffMap) a).val := by
  have hcomp : (f.comp φ.toContMDiffMap).comp φ.symm.toContMDiffMap = f := by
    ext x; simp [ContMDiffMap.comp_apply]
  rw [← integralTopForm_mpushforward o φ hφ (SmoothForm.funSMulₗ (f.comp φ.toContMDiffMap) a),
    mpushforward_funSMulₗ, hcomp]

/-- Orientation-preserving pushforward preserves zero-integral tangent vectors to `Prob(M)`. -/
theorem IsProbTangent.mpushforward
    {o : TauCeti.Manifold.Orientation I M (Fin k)} {a : SmoothForm I M ℝ k}
    (ha : IsProbTangent o a) {φ : Diff I M ∞}
    (hφ : Diffeomorph.IsOrientationPreserving o o φ) :
    IsProbTangent o (Manifold.mpushforward φ a) := by
  rw [isProbTangent_iff] at ha ⊢
  rw [integralTopForm_mpushforward o φ hφ, ha]

/-- Pushforward of a `ProbabilityDensity` by an orientation-preserving diffeomorphism. -/
def ProbabilityDensity.mpushforward
    {o : TauCeti.Manifold.Orientation I M (Fin k)} (μ : ProbabilityDensity o) (φ : Diff I M ∞)
    (hφ : Diffeomorph.IsOrientationPreserving o o φ) : ProbabilityDensity o :=
  ⟨μ.toPositiveDensity.mpushforward φ hφ, by
    rw [PositiveDensity.toSmoothForm_mpushforward, integralTopForm_mpushforward o φ hφ]
    exact μ.integral_eq_one⟩

/-- Definitional formula for `ProbabilityDensity.mpushforward`. -/
theorem ProbabilityDensity.mpushforward_def
    {o : TauCeti.Manifold.Orientation I M (Fin k)} (μ : ProbabilityDensity o) (φ : Diff I M ∞)
    (hφ : Diffeomorph.IsOrientationPreserving o o φ) :
    μ.mpushforward φ hφ = ⟨μ.toPositiveDensity.mpushforward φ hφ, by
      rw [PositiveDensity.toSmoothForm_mpushforward, integralTopForm_mpushforward o φ hφ]
      exact μ.integral_eq_one⟩ := (rfl)

@[simp, grind =]
theorem ProbabilityDensity.toPositiveDensity_mpushforward
    {o : TauCeti.Manifold.Orientation I M (Fin k)} (μ : ProbabilityDensity o) (φ : Diff I M ∞)
    (hφ : Diffeomorph.IsOrientationPreserving o o φ) :
    (μ.mpushforward φ hφ).toPositiveDensity = μ.toPositiveDensity.mpushforward φ hφ := (rfl)

/-- Underlying smooth top form of `ProbabilityDensity.mpushforward`. -/
@[grind =]
theorem ProbabilityDensity.toSmoothForm_mpushforward
    {o : TauCeti.Manifold.Orientation I M (Fin k)} (μ : ProbabilityDensity o) (φ : Diff I M ∞)
    (hφ : Diffeomorph.IsOrientationPreserving o o φ) :
    (μ.mpushforward φ hφ).toSmoothForm = Manifold.mpushforward φ μ.toSmoothForm := by
  rw [toPositiveDensity_mpushforward, PositiveDensity.toSmoothForm_mpushforward]

@[simp, grind =]
theorem ProbabilityDensity.mpushforward_one
    {o : TauCeti.Manifold.Orientation I M (Fin k)} (μ : ProbabilityDensity o)
    (h1 : Diffeomorph.IsOrientationPreserving o o (1 : Diff I M ∞)) :
    μ.mpushforward 1 h1 = μ :=
  ProbabilityDensity.ext <| by rw [toSmoothForm_mpushforward, Manifold.mpushforward_one]

/-- Group action compatibility `(φ * ψ)_* μ = φ_* (ψ_* μ)` on `ProbabilityDensity o`. -/
theorem ProbabilityDensity.mpushforward_mul
    {o : TauCeti.Manifold.Orientation I M (Fin k)} (μ : ProbabilityDensity o)
    (φ ψ : Diff I M ∞) (hφ : Diffeomorph.IsOrientationPreserving o o φ)
    (hψ : Diffeomorph.IsOrientationPreserving o o ψ) :
    μ.mpushforward (φ * ψ) (hφ.mul hψ) = (μ.mpushforward ψ hψ).mpushforward φ hφ :=
  ProbabilityDensity.ext <| by
    rw [toSmoothForm_mpushforward, toSmoothForm_mpushforward, toSmoothForm_mpushforward,
      Manifold.mpushforward_mul]

/-- Function-level equivariance of the Radon–Nikodym ratio under pushforward:
`(φ_* a) / (φ_* μ) = (a / μ) ∘ φ⁻¹`. -/
theorem smoothTopFormRatio_mpushforward_eq_comp [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (φ : Diff I M ∞)
    (hφ : Diffeomorph.IsOrientationPreserving o o φ) (a : SmoothForm I M ℝ k)
    (μ : PositiveDensity o) :
    smoothTopFormRatio o (mpushforward φ a) (μ.mpushforward φ hφ) =
      (smoothTopFormRatio o a μ).comp φ.symm.toContMDiffMap := by
  refine smoothTopFormRatio_eq_of_funSMulₗ o ?_
  rw [PositiveDensity.toSmoothForm_mpushforward, ← mpushforward_funSMulₗ,
    funSMulₗ_smoothTopFormRatio]

/-- Pointwise equivariance of the Radon–Nikodym ratio under pushforward:
`((φ_* a) / (φ_* μ))(x) = (a / μ)(φ⁻¹(x))`. -/
theorem smoothTopFormRatio_mpushforward [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (φ : Diff I M ∞) (hφ : Diffeomorph.IsOrientationPreserving o o φ)
    (a : SmoothForm I M ℝ k) (μ : PositiveDensity o) (x : M) :
    smoothTopFormRatio o (mpushforward φ a) (μ.mpushforward φ hφ) x =
      smoothTopFormRatio o a μ (φ.symm x) :=
  congrArg (fun f : C^∞⟮I, M; ℝ⟯ ↦ f x) (smoothTopFormRatio_mpushforward_eq_comp o φ hφ a μ)

/-- Strict positivity of the pullback-composed Jacobian `(φ_* lam / lam) ∘ φ`. -/
theorem smoothTopFormRatio_mpushforward_comp_pos [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (φ : Diff I M ∞)
    (hφ : Diffeomorph.IsOrientationPreserving o o φ) (lam : PositiveDensity o) (x : M) :
    0 < ((smoothTopFormRatio o (mpushforward φ lam.toSmoothForm) lam).comp
      φ.toContMDiffMap) x :=
  smoothTopFormRatio_pos o (lam.mpushforward φ hφ) lam (φ x)

/-- A diffeomorphism `φ` preserves a positive density `lam` if `φ_* lam = lam`. -/
def IsVolumePreserving (o : TauCeti.Manifold.Orientation I M (Fin k)) (φ : Diff I M ∞)
    (lam : PositiveDensity o) : Prop :=
  mpushforward φ lam.toSmoothForm = lam.toSmoothForm

/-- Definitional formula for `IsVolumePreserving`. -/
theorem isVolumePreserving_def (o : TauCeti.Manifold.Orientation I M (Fin k)) (φ : Diff I M ∞)
    (lam : PositiveDensity o) :
    IsVolumePreserving o φ lam = (mpushforward φ lam.toSmoothForm = lam.toSmoothForm) := (rfl)

@[simp, grind =]
theorem isVolumePreserving_iff (o : TauCeti.Manifold.Orientation I M (Fin k)) (φ : Diff I M ∞)
    (lam : PositiveDensity o) :
    IsVolumePreserving o φ lam ↔ mpushforward φ lam.toSmoothForm = lam.toSmoothForm := Iff.rfl

/-- The identity diffeomorphism `1` preserves every positive density. -/
theorem IsVolumePreserving.one (o : TauCeti.Manifold.Orientation I M (Fin k))
    (lam : PositiveDensity o) : IsVolumePreserving o 1 lam :=
  mpushforward_one lam.toSmoothForm

/-- Volume-preserving diffeomorphisms are closed under group multiplication `φ * ψ`. -/
theorem IsVolumePreserving.mul {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {φ ψ : Diff I M ∞} {lam : PositiveDensity o}
    (hφ : IsVolumePreserving o φ lam) (hψ : IsVolumePreserving o ψ lam) :
    IsVolumePreserving o (φ * ψ) lam := by
  rw [isVolumePreserving_iff] at hφ hψ ⊢
  rw [mpushforward_mul, hψ, hφ]

/-- Volume-preserving diffeomorphisms are closed under group inversion `φ⁻¹`. -/
theorem IsVolumePreserving.inv {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {φ : Diff I M ∞} {lam : PositiveDensity o} (hφ : IsVolumePreserving o φ lam) :
    IsVolumePreserving o φ⁻¹ lam := by
  rw [isVolumePreserving_iff] at hφ ⊢
  nth_rw 1 [← hφ]
  exact mpushforward_inv_mpushforward φ lam.toSmoothForm

/-- Pullback characterization of volume preservation: `φ_* lam = lam` if and only if
`φ^* lam = lam`. -/
theorem isVolumePreserving_iff_mpullback (o : TauCeti.Manifold.Orientation I M (Fin k))
    (φ : Diff I M ∞) (lam : PositiveDensity o) :
    IsVolumePreserving o φ lam ↔
      SmoothForm.mpullback φ φ.contMDiff lam.toSmoothForm = lam.toSmoothForm := by
  have hpull : SmoothForm.mpullback φ φ.contMDiff lam.toSmoothForm =
      mpushforward φ⁻¹ lam.toSmoothForm := (rfl)
  rw [hpull]
  exact ⟨fun h ↦ h.inv, fun h ↦ inv_inv φ ▸ IsVolumePreserving.inv (φ := φ⁻¹) h⟩

/-! ### Localized radial chart perturbations -/

/-- On any Hausdorff boundaryless oriented manifold of positive dimension, around any point `x₀`
there exist an orientation-preserving smooth diffeomorphism `φ`, a closed set `K_M ⊆ M`, and a
point `q ∉ K_M` such that `(φ_* lam / lam)(φ z) = 1` outside `K_M` while
`(φ_* lam / lam)(φ x₀) = (1 + c)⁻¹ ^ k` for some `c > 0`. -/
theorem exists_radial_chart_diffeomorph [BoundarylessManifold I M] [T2Space M] [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam : PositiveDensity o) (x₀ : M) :
    ∃ (φ : Diff I M ∞) (K_M : Set M) (q : M),
      Diffeomorph.IsOrientationPreserving o o φ ∧ IsClosed K_M ∧
      (∀ z ∉ K_M, smoothTopFormRatio o (mpushforward φ lam.toSmoothForm) lam (φ z) = 1) ∧
      q ∉ K_M ∧
      ∃ c > (0 : ℝ),
        smoothTopFormRatio o (mpushforward φ lam.toSmoothForm) lam (φ x₀) = (1 + c)⁻¹ ^ k := by
  set e := extChartAt I x₀
  set y₀ := e x₀
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp
    (isOpen_interior.mem_nhds
      ((I.isInteriorPoint_iff).1 BoundarylessManifold.isInteriorPoint) :
      interior e.target ∈ 𝓝 y₀)
  set K := closedBall y₀ (r / 4)
  have hKc : IsCompact K := isCompact_closedBall y₀ (r / 4)
  have hKt : K ⊆ interior e.target := (closedBall_subset_ball (by linarith)).trans hr_sub
  have hKt' : K ⊆ e.target := hKt.trans interior_subset
  let ρ : ContDiffBump y₀ := ⟨r / 8, r / 4, by positivity, by linarith⟩
  let u : E → E := fun y ↦ ρ y • (y - y₀)
  have hu_smooth : ContDiff ℝ ∞ u := ρ.contDiff.smul (contDiff_id.sub contDiff_const)
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport ρ.hasCompactSupport.smul_right
    (hu_smooth.of_le (by simp)) one_ne_zero
  set c₀ : ℝ := 1 / (2 * ((L : ℝ) + 1))
  have hc₀ : 0 < c₀ := by positivity
  have hLc₀ : (L : ℝ) * c₀ < 1 := by
    dsimp only [c₀]; rw [mul_one_div, div_lt_one (by positivity)]; linarith [L.coe_nonneg]
  let κ : ℝ → ℝ := fun t ↦ c₀ * (t / (1 + t ^ 2))
  have hκ_smooth : ContDiff ℝ ∞ κ :=
    contDiff_const.mul (contDiff_id.div (contDiff_const.add (contDiff_id.pow 2)) fun t ↦
      by positivity)
  have hlt (t : ℝ) : ‖κ t‖₊ * L < 1 := by
    have h_abs : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
    have hden : 0 < 1 + t ^ 2 := by positivity
    have hκ_le : ‖κ t‖ ≤ c₀ := by
      dsimp only [κ]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hc₀, abs_div, abs_of_pos hden]
      exact mul_le_of_le_one_right hc₀.le ((div_le_one hden).mpr h_abs)
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, coe_nnNorm, NNReal.coe_one, mul_comm]
    exact (mul_le_mul_of_nonneg_left hκ_le L.coe_nonneg).trans_lt hLc₀
  have hlip (t : ℝ) : LipschitzWith (‖κ t‖₊ * L) (fun y ↦ κ t • u y) :=
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      rw [dist_eq_norm, ← smul_sub, norm_smul, ← dist_eq_norm, NNReal.coe_mul, coe_nnNorm,
        mul_assoc]
      exact mul_le_mul_of_nonneg_left (hL.dist_le_mul y₁ y₂) (norm_nonneg _)
  let τ := fun t : ℝ ↦
    (hlip t).idAddDiffeomorph (hlt t) (contDiff_const.smul hu_smooth) (by simp)
  have hτ (t : ℝ) (y : E) : τ t y = y + κ t • u y :=
    congrFun ((hlip t).coe_idAddDiffeomorph (hlt t) (contDiff_const.smul hu_smooth) (by simp)) y
  have hτK (t : ℝ) (p : E) (hp : p ∉ K) : τ t p = p := by
    have hp_dist : ρ.rOut ≤ dist p y₀ := not_lt.mp fun hlt' ↦ hp (mem_closedBall.mpr hlt'.le)
    rw [hτ]; dsimp only [u]; rw [ρ.zero_of_le_dist hp_dist, zero_smul, smul_zero, add_zero]
  let Φ : ℝ → Diff I M ∞ := fun t ↦ (τ t).chartExtend x₀ hKc hKt (hτK t)
  have hΦ_smooth : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M ↦ Φ q.1 q.2) := by
    have hτ_joint : ContDiff ℝ ∞ (fun q : ℝ × E ↦ τ q.1 q.2) := by
      simp only [hτ]
      exact contDiff_snd.add ((hκ_smooth.comp contDiff_fst).smul (hu_smooth.comp contDiff_snd))
    have hτ_mdiff := contMDiff_iff_contDiff.mpr hτ_joint
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hτ_mdiff
    exact Diffeomorph.contMDiff_chartExtend hτ_mdiff hτK
  set φ : Diff I M ∞ := Φ 1
  have hφ : Diffeomorph.IsOrientationPreserving o o φ := fun z ↦ by
    have hfam := TauCeti.Manifold.Orientation.isOrientationPreservingAt_family_iff
      (L := 𝓘(ℝ, ℝ)) o o (hΦ_smooth.of_le (by simp)) z
      (fun t ↦ (Φ t).isInvertible_mfderiv (by simp)) 1 0
    have hΦ0 : (Φ 0 : M → M) = id := by
      have hτ0 : (τ 0 : E → E) = id := by ext y; simp [hτ, κ]
      ext w; simp [Φ, hτ0, chartExtend_id]
    refine hfam.mpr ?_
    change o.IsOrientationPreservingAt o (Φ 0) z
    rw [hΦ0]; exact TauCeti.Manifold.Orientation.isOrientationPreservingAt_id o z
  set K_M : Set M := e.symm '' K
  have hKM_closed : IsClosed K_M := (isCompact_extChartAt_symm_image_closedBall hKt').isClosed
  have hφ_id (z : M) (hz : z ∉ K_M) : φ z = z := Diffeomorph.chartExtend_eq_self hz
  have hφ_symm_id (z : M) (hz : z ∉ K_M) : φ.symm z = z := φ.symm_apply_eq.mpr (hφ_id z hz).symm
  have hJ_outside (z : M) (hz : z ∉ K_M) :
      smoothTopFormRatio o (mpushforward φ lam.toSmoothForm) lam (φ z) = 1 := by
    rw [hφ_id z hz]
    have hev : (φ.symm : M → M) =ᶠ[𝓝 z] id := by
      filter_upwards [hKM_closed.isOpen_compl.mem_nhds hz] with w hw using hφ_symm_id w hw
    have hmfd : mfderiv I I φ.symm z =
        (tangentSpaceCast I z (φ.symm z)).toContinuousLinearMap := by
      simpa using ((hasMFDerivAt_id z).congr_of_eventuallyEq hev).mfderiv
    have heval (p : M) (hp : p = z) (D : TangentSpace I z →L[ℝ] TangentSpace I p)
        (hD : D = (tangentSpaceCast I z p).toContinuousLinearMap) (v : Fin k → TangentSpace I z) :
        lam.toSmoothForm.val p (fun i ↦ D (v i)) = lam.toSmoothForm.val z v := by
      cases hp; rw [hD]; rfl
    have hpush : (mpushforward φ lam.toSmoothForm).val z = (1 : ℝ) • lam.toSmoothForm.val z := by
      ext v; rw [mpushforward_apply, smul_apply, one_smul]
      exact heval (φ.symm z) (hφ_symm_id z hz) (mfderiv I I φ.symm z) hmfd v
    exact smul_left_injective ℝ (lam.isPositive.ne_zero z)
      ((smoothTopFormRatio_smul_apply o _ lam z).trans hpush)
  have hcard : Module.finrank ℝ E = k := by simpa [Fintype.card_fin] using o.card_eq.symm
  let B := Module.finBasisOfFinrankEq ℝ E hcard
  let v : E := (‖B 0‖)⁻¹ • B 0
  have hv_norm : ‖v‖ = 1 := by
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (B.ne_zero 0))]
  let y₂ : E := y₀ + (2 * r / 3) • v
  have hy₂_tgt : y₂ ∈ e.target := interior_subset <| hr_sub <| by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), hv_norm, mul_one]; linarith
  have hq_notMem : e.symm y₂ ∉ K_M := by
    rintro ⟨p, hpK, hpq⟩
    have hpy₂ : p = y₂ := by
      have h1 := congrArg e hpq; rwa [e.right_inv (hKt' hpK), e.right_inv hy₂_tgt] at h1
    rw [hpy₂, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), hv_norm, mul_one] at hpK
    linarith
  set c : ℝ := κ 1
  have hc_pos : 0 < c := by dsimp only [c, κ]; positivity
  have hφ_x₀ : φ x₀ = x₀ := by
    have hx₀_src : x₀ ∈ e.source := mem_extChartAt_source x₀
    have h1 := Diffeomorph.chartExtend_extChartAt_symm (φ := τ 1) (x := x₀) (hK := hKc)
      (hKt := hKt) (hφ := hτK 1) (mem_extChartAt_target x₀)
    change φ (e.symm y₀) = e.symm (τ 1 y₀) at h1
    have hτ_y₀ : τ 1 y₀ = y₀ := by
      rw [hτ]; dsimp only [u]; rw [sub_self, smul_zero, smul_zero, add_zero]
    rwa [e.left_inv hx₀_src, hτ_y₀, e.left_inv hx₀_src] at h1
  have hφ_symm_x₀ : φ.symm x₀ = x₀ := φ.symm_apply_eq.mpr hφ_x₀.symm
  have he_phi_ev : (e ∘ φ) =ᶠ[𝓝 x₀] (fun y : E ↦ (1 + c) • y - c • y₀) ∘ e := by
    have hU₀ : e.source ∩ e ⁻¹' ball y₀ (r / 8) ∈ 𝓝 x₀ :=
      (isOpen_extChartAt_preimage' x₀ (isOpen_ball (x := y₀) (ε := r / 8))).mem_nhds
        ⟨mem_extChartAt_source x₀, mem_ball_self (by positivity)⟩
    filter_upwards [hU₀] with z ⟨hz_s, hz_b⟩
    have hφz : φ z = e.symm (τ 1 (e z)) := by
      have h1 := Diffeomorph.chartExtend_extChartAt_symm (φ := τ 1) (x := x₀) (hK := hKc)
        (hKt := hKt) (hφ := hτK 1) (e.map_source hz_s)
      rwa [e.left_inv hz_s] at h1
    have hzK : e z ∈ K :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) hz_b
    have hτz_tgt : τ 1 (e z) ∈ e.target := hKt' (by_contra fun hnot ↦ by
      have hfix : e z = τ 1 (e z) := (τ 1).injective (hτK 1 (τ 1 (e z)) hnot).symm
      exact hnot (hfix ▸ hzK))
    have hρ1 : ρ (e z) = 1 := ρ.one_of_mem_closedBall (ball_subset_closedBall hz_b)
    change e (φ z) = (1 + c) • e z - c • y₀
    rw [hφz, e.right_inv hτz_tgt, hτ]
    dsimp only [u]
    rw [hρ1, one_smul]
    module
  have h_ephi_deriv :
      HasMFDerivAt I 𝓘(ℝ, E) (e ∘ φ) x₀ ((1 + c) • ContinuousLinearMap.id ℝ E) := by
    have hg : HasFDerivAt (fun y : E ↦ (1 + c) • y - c • y₀)
        ((1 + c) • ContinuousLinearMap.id ℝ E - 0) y₀ :=
      ((hasFDerivAt_id y₀).const_smul (1 + c)).sub (hasFDerivAt_const (c • y₀) y₀)
    rw [sub_zero] at hg
    have hcomp := (hg.hasMFDerivAt.comp x₀
      (TauCeti.hasMFDerivAt_extChartAt_self x₀)).congr_of_eventuallyEq_abuse he_phi_ev
    exact hcomp.congr_mfderiv (by ext v; rfl)
  have h_eval_x₀ (p : M) (hp : p = x₀) (D : TangentSpace I x₀ →L[ℝ] TangentSpace I p)
      (hD : ∀ z : TangentSpace I x₀,
        (mfderiv I 𝓘(ℝ, E) (e ∘ φ) p (D z) : E) = (mfderiv I 𝓘(ℝ, E) e x₀ z : E))
      (w : Fin k → TangentSpace I x₀) :
      lam.toSmoothForm.val p (fun i ↦ D (w i)) = ((1 + c)⁻¹ ^ k) * lam.toSmoothForm.val x₀ w := by
    cases hp
    have hD_u (z : TangentSpace I x₀) : D z = (1 + c)⁻¹ • z := by
      have hz := hD z
      rw [h_ephi_deriv.mfderiv, TauCeti.mfderiv_extChartAt_eq_id x₀] at hz
      have hz' : (1 + c) • D z = z := hz
      have hmul : (1 + c)⁻¹ • ((1 + c) • D z) = (1 + c)⁻¹ • z :=
        congrArg ((1 + c)⁻¹ • ·) hz'
      rwa [smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at hmul
    have hsmul : (fun i ↦ D (w i)) = fun i ↦ (1 + c)⁻¹ • w i := funext fun i ↦ hD_u (w i)
    rw [hsmul, (lam.toSmoothForm.val x₀).map_smul_univ (fun _ ↦ (1 + c)⁻¹) w]
    simp [Finset.prod_const, smul_eq_mul]
  have hJ_x₀ : smoothTopFormRatio o (mpushforward φ lam.toSmoothForm) lam (φ x₀) =
      (1 + c)⁻¹ ^ k := by
    rw [hφ_x₀]
    have hmd : MDifferentiableAt I 𝓘(ℝ, E) (e ∘ φ) (φ.symm x₀) :=
      hφ_symm_x₀.symm ▸ h_ephi_deriv.mdifferentiableAt
    have hid_comp : ((e ∘ φ) ∘ φ.symm) = e := funext fun z ↦ congrArg e (φ.apply_symm_apply z)
    have hD (z : TangentSpace I x₀) :
        (mfderiv I 𝓘(ℝ, E) (e ∘ φ) (φ.symm x₀) (mfderiv I I φ.symm x₀ z) : E) =
          (mfderiv I 𝓘(ℝ, E) e x₀ z : E) := by
      have h1 := congrArg (fun f : M → E ↦ (mfderiv I 𝓘(ℝ, E) f x₀ z : E)) hid_comp
      have h2 := DFunLike.congr_fun
        (mfderiv_comp x₀ hmd (φ.symm.mdifferentiable (by simp) x₀)) z
      exact h2.symm.trans h1
    have hpush : (mpushforward φ lam.toSmoothForm).val x₀ =
        ((1 + c)⁻¹ ^ k) • lam.toSmoothForm.val x₀ := by
      ext w; rw [mpushforward_apply, smul_apply, smul_eq_mul]
      exact h_eval_x₀ (φ.symm x₀) hφ_symm_x₀ (mfderiv I I φ.symm x₀) hD w
    exact smul_left_injective ℝ (lam.isPositive.ne_zero x₀)
      ((smoothTopFormRatio_smul_apply o _ lam x₀).trans hpush)
  exact ⟨φ, K_M, e.symm y₂, hφ, hKM_closed, hJ_outside, hq_notMem, c, hc_pos, hJ_x₀⟩

/-- On any nonempty Hausdorff boundaryless oriented manifold of positive dimension, for every
positive density `lam` there exists an orientation-preserving smooth diffeomorphism that does not
preserve `lam`. -/
theorem exists_not_isVolumePreserving [BoundarylessManifold I M] [T2Space M] [Nonempty M]
    [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam : PositiveDensity o) :
    ∃ φ : Diff I M ∞,
      Diffeomorph.IsOrientationPreserving o o φ ∧ ¬ IsVolumePreserving o φ lam := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  obtain ⟨φ, _, _, hφ, _, _, _, c, hc_pos, hJ_x₀⟩ := exists_radial_chart_diffeomorph o lam x₀
  refine ⟨φ, hφ, fun hvol ↦ ?_⟩
  rw [(isVolumePreserving_iff o φ lam).mp hvol, smoothTopFormRatio_self,
    ContMDiffMap.coe_one, Pi.one_apply] at hJ_x₀
  have hlt : (1 + c)⁻¹ ^ k < 1 :=
    pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by linarith)) (NeZero.ne k)
  exact hlt.ne hJ_x₀.symm

/-! ### The infinite-dimensional Fisher–Rao Riemannian metric -/

/-- The infinite-dimensional Fisher–Rao Riemannian metric on $\mathrm{Dens}_+(M)$ (and by
restriction on $\mathrm{Prob}(M)$): $G_\mu(a, b) = \int_M \frac{a}{\mu}\frac{b}{\mu}\,\mu$. -/
def fisherRaoMetric [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (μ : PositiveDensity o) (a b : SmoothForm I M ℝ k) : ℝ :=
  integralTopForm o
    (SmoothForm.funSMulₗ (smoothTopFormRatio o a μ * smoothTopFormRatio o b μ)
      μ.toSmoothForm).val

/-- Definitional formula for `fisherRaoMetric`. -/
theorem fisherRaoMetric_def [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (μ : PositiveDensity o) (a b : SmoothForm I M ℝ k) :
    fisherRaoMetric o μ a b = integralTopForm o
      (SmoothForm.funSMulₗ (smoothTopFormRatio o a μ * smoothTopFormRatio o b μ)
        μ.toSmoothForm).val := (rfl)

/-- Background-density integral representation of `fisherRaoMetric`: for any reference positive
density `lam`,
$G_\mu(a, b) = \int_M (\mu / \lambda)^{-1} (a / \lambda) (b / \lambda)\,\lambda$. -/
theorem fisherRaoMetric_eq_integral_lam [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (lam μ : PositiveDensity o) (a b : SmoothForm I M ℝ k) :
    fisherRaoMetric o μ a b = integralTopForm o
      (SmoothForm.funSMulₗ
        (smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam) (smoothTopFormRatio_pos o μ lam)
          (-1) * smoothTopFormRatio o a lam * smoothTopFormRatio o b lam)
        lam.toSmoothForm).val := by
  rw [fisherRaoMetric_def]
  congr 1; apply congrArg Subtype.val; ext x v
  have hμpos : 0 < smoothTopFormRatio o μ.toSmoothForm lam x := smoothTopFormRatio_pos o μ lam x
  have hμlam := DFunLike.congr_fun (smoothTopFormRatio_smul_apply o μ.toSmoothForm lam x) v
  simp only [smul_apply, smul_eq_mul] at hμlam
  rw [SmoothForm.coe_funSMulₗ, SmoothForm.coe_funSMulₗ, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul]
  simp only [ContMDiffMap.coe_mul, Pi.mul_apply, smoothRpow_apply, Real.rpow_neg_one]
  rw [smoothTopFormRatio_eq_div o a μ lam x, smoothTopFormRatio_eq_div o b μ lam x, ← hμlam]
  field_simp [hμpos.ne']

/-- Symmetry of the Fisher–Rao metric. -/
theorem fisherRaoMetric_symm [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (μ : PositiveDensity o) (a b : SmoothForm I M ℝ k) :
    fisherRaoMetric o μ a b = fisherRaoMetric o μ b a := by
  rw [fisherRaoMetric_def, fisherRaoMetric_def]
  refine integralTopForm_funSMulₗ_congr o _ fun x ↦ ?_
  simp only [ContMDiffMap.coe_mul, Pi.mul_apply]; ring

/-- Additivity of the Fisher–Rao metric in the first tangent argument. -/
theorem fisherRaoMetric_add_left [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : PositiveDensity o)
    (a₁ a₂ b : SmoothForm I M ℝ k) :
    fisherRaoMetric o μ (a₁ + a₂) b =
      fisherRaoMetric o μ a₁ b + fisherRaoMetric o μ a₂ b := by
  rw [fisherRaoMetric_def, fisherRaoMetric_def, fisherRaoMetric_def,
    ← integralTopForm_funSMulₗ_add]
  refine integralTopForm_funSMulₗ_congr o _ fun x ↦ ?_
  simp only [smoothTopFormRatio_add, ContMDiffMap.coe_mul, ContMDiffMap.coe_add,
    Pi.mul_apply, Pi.add_apply]
  ring

/-- Additivity of the Fisher–Rao metric in the second tangent argument. -/
theorem fisherRaoMetric_add_right [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : PositiveDensity o)
    (a b₁ b₂ : SmoothForm I M ℝ k) :
    fisherRaoMetric o μ a (b₁ + b₂) =
      fisherRaoMetric o μ a b₁ + fisherRaoMetric o μ a b₂ := by
  rw [fisherRaoMetric_symm, fisherRaoMetric_add_left,
    fisherRaoMetric_symm o μ b₁, fisherRaoMetric_symm o μ b₂]

/-- Scalar homogeneity of the Fisher–Rao metric in the first tangent argument. -/
theorem fisherRaoMetric_smul_left [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (μ : PositiveDensity o) (c : ℝ) (a b : SmoothForm I M ℝ k) :
    fisherRaoMetric o μ (c • a) b = c * fisherRaoMetric o μ a b := by
  rw [fisherRaoMetric_def, fisherRaoMetric_def, ← integralTopForm_funSMulₗ_smul]
  refine integralTopForm_funSMulₗ_congr o _ fun x ↦ ?_
  simp only [smoothTopFormRatio_smul, ContMDiffMap.coe_mul, ContMDiffMap.coe_smul,
    Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Scalar homogeneity of the Fisher–Rao metric in the second tangent argument. -/
theorem fisherRaoMetric_smul_right [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (μ : PositiveDensity o) (c : ℝ) (a b : SmoothForm I M ℝ k) :
    fisherRaoMetric o μ a (c • b) = c * fisherRaoMetric o μ a b := by
  rw [fisherRaoMetric_symm, fisherRaoMetric_smul_left, fisherRaoMetric_symm]

@[simp, grind =]
theorem fisherRaoMetric_zero_left [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (μ : PositiveDensity o) (b : SmoothForm I M ℝ k) :
    fisherRaoMetric o μ 0 b = 0 := by
  simpa using fisherRaoMetric_smul_left o μ 0 0 b

@[simp, grind =]
theorem fisherRaoMetric_zero_right [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (μ : PositiveDensity o) (a : SmoothForm I M ℝ k) :
    fisherRaoMetric o μ a 0 = 0 := by
  rw [fisherRaoMetric_symm, fisherRaoMetric_zero_left]

@[simp, grind =]
theorem fisherRaoMetric_neg_left [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (μ : PositiveDensity o) (a b : SmoothForm I M ℝ k) :
    fisherRaoMetric o μ (-a) b = -fisherRaoMetric o μ a b := by
  rw [← neg_one_smul ℝ a, fisherRaoMetric_smul_left, neg_one_mul]

@[simp, grind =]
theorem fisherRaoMetric_neg_right [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (μ : PositiveDensity o) (a b : SmoothForm I M ℝ k) :
    fisherRaoMetric o μ a (-b) = -fisherRaoMetric o μ a b := by
  rw [fisherRaoMetric_symm, fisherRaoMetric_neg_left, fisherRaoMetric_symm]

/-- Linearity of the Fisher–Rao metric under subtraction in the first argument. -/
theorem fisherRaoMetric_sub_left [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : PositiveDensity o)
    (a₁ a₂ b : SmoothForm I M ℝ k) :
    fisherRaoMetric o μ (a₁ - a₂) b =
      fisherRaoMetric o μ a₁ b - fisherRaoMetric o μ a₂ b := by
  rw [sub_eq_add_neg, fisherRaoMetric_add_left, fisherRaoMetric_neg_left, ← sub_eq_add_neg]

/-- Linearity of the Fisher–Rao metric under subtraction in the second argument. -/
theorem fisherRaoMetric_sub_right [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : PositiveDensity o)
    (a b₁ b₂ : SmoothForm I M ℝ k) :
    fisherRaoMetric o μ a (b₁ - b₂) =
      fisherRaoMetric o μ a b₁ - fisherRaoMetric o μ a b₂ := by
  rw [sub_eq_add_neg, fisherRaoMetric_add_right, fisherRaoMetric_neg_right, ← sub_eq_add_neg]

/-- Nonnegativity of `fisherRaoMetric o μ a a`. -/
theorem fisherRaoMetric_self_nonneg [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (μ : PositiveDensity o) (a : SmoothForm I M ℝ k) : 0 ≤ fisherRaoMetric o μ a a := by
  rw [fisherRaoMetric_def]
  exact integralTopForm_funSMulₗ_nonneg μ.isPositive fun _ ↦ mul_self_nonneg _

/-- Strict positivity of `fisherRaoMetric o μ a a` for any nonzero smooth top form `a` on a
compact oriented manifold. -/
theorem fisherRaoMetric_self_pos [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : PositiveDensity o)
    {a : SmoothForm I M ℝ k} (ha : a ≠ 0) : 0 < fisherRaoMetric o μ a a := by
  have hx : ∃ x : M, smoothTopFormRatio o a μ x ≠ 0 := by
    by_contra h; push Not at h
    exact ha ((smoothTopFormRatio_eq_zero_iff o a μ).mp (by ext x; exact h x))
  obtain ⟨x₀, hx₀⟩ := hx
  rw [fisherRaoMetric_def]
  exact integralTopForm_funSMulₗ_pos μ.isPositive (fun _ ↦ mul_self_nonneg _)
    (x₀ := x₀) (mul_self_pos.mpr hx₀)

@[simp, grind =]
theorem fisherRaoMetric_self_eq_zero_iff [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : PositiveDensity o)
    (a : SmoothForm I M ℝ k) :
    fisherRaoMetric o μ a a = 0 ↔ a = 0 :=
  ⟨fun h ↦ by_contra fun ha ↦ (fisherRaoMetric_self_pos o μ ha).ne' h,
    fun h ↦ h ▸ fisherRaoMetric_zero_left o μ 0⟩

/-- Nondegeneracy of the Fisher–Rao metric on a compact oriented manifold: if `G_μ(a, c) = 0`
for all `c`, then `a = 0`. -/
theorem eq_zero_of_forall_fisherRaoMetric_eq_zero [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : PositiveDensity o)
    {a : SmoothForm I M ℝ k} (h : ∀ c, fisherRaoMetric o μ a c = 0) : a = 0 :=
  (fisherRaoMetric_self_eq_zero_iff o μ a).mp (h a)

/-- Cauchy–Schwarz inequality for the Fisher–Rao metric on a compact oriented manifold:
$(G_\mu(a, b))^2 \le G_\mu(a, a)\,G_\mu(b, b)$. -/
theorem fisherRaoMetric_sq_le [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : PositiveDensity o)
    (a b : SmoothForm I M ℝ k) :
    (fisherRaoMetric o μ a b) ^ 2 ≤ fisherRaoMetric o μ a a * fisherRaoMetric o μ b b := by
  by_cases hb : b = 0
  · subst hb; simp
  · set A := fisherRaoMetric o μ a a
    set B := fisherRaoMetric o μ b b
    set C := fisherRaoMetric o μ a b
    have hB : 0 < B := fisherRaoMetric_self_pos o μ hb
    let t : ℝ := -C / B
    have hnn := fisherRaoMetric_self_nonneg o μ (a + t • b)
    rw [fisherRaoMetric_add_left, fisherRaoMetric_add_right,
      fisherRaoMetric_add_right, fisherRaoMetric_smul_right,
      fisherRaoMetric_smul_left, fisherRaoMetric_smul_left,
      fisherRaoMetric_smul_right, fisherRaoMetric_symm o μ b a] at hnn
    have hmul : 0 ≤ B * (A + t * C + (t * C + t * (t * B))) := mul_nonneg hB.le hnn
    have hid : B * (A + t * C + (t * C + t * (t * B))) = A * B - C ^ 2 := by
      dsimp only [t]; field_simp [hB.ne']; ring
    linarith

/-- Full $\mathrm{Diff}_+(M)$ invariance of the Fisher–Rao metric on an oriented smooth
manifold. -/
theorem fisherRaoMetric_mpushforward [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (φ : Diff I M ∞)
    (hφ : Diffeomorph.IsOrientationPreserving o o φ)
    (μ : PositiveDensity o) (a b : SmoothForm I M ℝ k) :
    fisherRaoMetric o (μ.mpushforward φ hφ) (mpushforward φ a) (mpushforward φ b) =
      fisherRaoMetric o μ a b := by
  rw [fisherRaoMetric_def, fisherRaoMetric_def]
  have hform :
      SmoothForm.funSMulₗ
        (smoothTopFormRatio o (mpushforward φ a) (μ.mpushforward φ hφ) *
          smoothTopFormRatio o (mpushforward φ b) (μ.mpushforward φ hφ))
        (μ.mpushforward φ hφ).toSmoothForm =
      mpushforward φ
        (SmoothForm.funSMulₗ (smoothTopFormRatio o a μ * smoothTopFormRatio o b μ)
          μ.toSmoothForm) := by
    rw [mpushforward_funSMulₗ, PositiveDensity.toSmoothForm_mpushforward]
    refine congrArg (fun f ↦ SmoothForm.funSMulₗ f (mpushforward φ μ.toSmoothForm)) ?_
    ext x
    simp only [ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.comp_apply, Diffeomorph.coe_coe,
      smoothTopFormRatio_mpushforward]
  rw [hform]; exact integralTopForm_mpushforward o φ hφ _

/-- Pairing against the base density `μ` itself under `fisherRaoMetric` evaluates the total
integral: $G_\mu(\mu, a) = \int_M a$. -/
theorem fisherRaoMetric_self_apply [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (μ : PositiveDensity o) (a : SmoothForm I M ℝ k) :
    fisherRaoMetric o μ μ.toSmoothForm a = integralTopForm o a.val := by
  rw [fisherRaoMetric_def, smoothTopFormRatio_self, one_mul, funSMulₗ_smoothTopFormRatio]

/-- Every probability density has unit squared radial Fisher–Rao norm: $G_\mu(\mu, \mu) = 1$. -/
@[simp, grind =]
theorem fisherRaoMetric_prob_self [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (μ : ProbabilityDensity o) :
    fisherRaoMetric o μ.toPositiveDensity μ.toSmoothForm μ.toSmoothForm = 1 := by
  rw [fisherRaoMetric_self_apply, μ.integral_eq_one]

/-- Every probability-tangent top form `a` (`∫_M a = 0`) is Fisher–Rao orthogonal to the radial
direction `μ` on the right: $G_\mu(\mu, a) = 0$. -/
theorem fisherRaoMetric_probTangent_right [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : PositiveDensity o)
    {a : SmoothForm I M ℝ k} (ha : IsProbTangent o a) :
    fisherRaoMetric o μ μ.toSmoothForm a = 0 := by
  rw [fisherRaoMetric_self_apply, (isProbTangent_iff o a).mp ha]

/-- Every probability-tangent top form `a` (`∫_M a = 0`) is Fisher–Rao orthogonal to the radial
direction `μ` on the left: $G_\mu(a, \mu) = 0$. -/
theorem fisherRaoMetric_probTangent_left [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : PositiveDensity o)
    {a : SmoothForm I M ℝ k} (ha : IsProbTangent o a) :
    fisherRaoMetric o μ a μ.toSmoothForm = 0 := by
  rw [fisherRaoMetric_symm, fisherRaoMetric_probTangent_right o μ ha]

end PositivePushforwardAndFisherRao

/-! ### Circle translation invariance -/

section AddCircle

/-- Every circle translation `θ ↦ θ + c` on `AddCircle p` (`p > 0`) preserves the canonical
circle volume density `addCirclePosDensity p`. -/
theorem isVolumePreserving_addCircleAddRight (p : ℝ) [Fact (0 < p)] (c : AddCircle p) :
    IsVolumePreserving (AddCircle.orientation p) (Diffeomorph.addCircleAddRight p ∞ c)
      (addCirclePosDensity p) := by
  rw [isVolumePreserving_iff, toSmoothForm_addCirclePosDensity]
  apply Subtype.ext
  rw [mpushforward_def, SmoothForm.coe_mpullback]
  have hsymm : ((Diffeomorph.addCircleAddRight p ∞ c).symm : AddCircle p → AddCircle p) =
      (· + (-c)) := by ext x; simp
  rw [hsymm]
  exact AddCircle.mpullback_add_right_timeForm p (-c)

end AddCircle

end Manifold
