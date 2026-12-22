module

public import PaperLib.Analysis.Microlocal.SingularSupport
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import TauCeti.Analysis.Distribution.Regularization
public import TauCeti.Analysis.Distribution.WaveFrontSet.Localization

import PaperLib.Analysis.Microlocal.NonstationaryPhase
import TauCeti.Analysis.Distribution.TestFunction.Convolution
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.PositiveDefinite.FourierAtom

/-!
# Normal Sets, Cotangent Pullbacks, Parametric Non-Stationary Phase, and Regularization Bridge

This module provides the geometric and analytic foundation for Hörmander's distributional pullback:
1. `NormalAndCotangentPullback`: the normal set $N_f(\Omega_1)$ and cotangent pullback
   $f^*\Lambda$ along smooth maps between open subsets of Hilbert spaces, with conic invariance,
   monotonicity, congruence, identity, composition functoriality, and submersion/disjointness
   criteria.
2. `ParametricNonstationaryPhase`: the uniform parametric non-stationary phase decay estimate
   `Distribution.exists_uniform_oscillatory_decay` on compact subsets where
   $c_0 (\|\eta\| + \|\xi\|) \le \|(Df(x))^\dagger \eta - \xi\|$.
3. `RegularizationFourierBridge`: normalized radial bump test functions
   `Distribution.bumpTestFunction` and the Fourier-regularization convergence theorem
   `Distribution.tendsto_integral_mul_translatePairing_eq_fourier`.

## Main declarations

* `Distribution.normalSet`, `Distribution.cotangentPullback`: the normal set
  $N_f(\Omega_1) = \{(f(x), \eta) : x \in \Omega_1,\, \eta \neq 0,\, (Df(x))^\dagger \eta = 0\}$
  and cotangent pullback $f^*\Lambda = \{(x, (Df(x))^\dagger \eta) : x \in \Omega_1,\,
  (f(x), \eta) \in \Lambda\}$.
* `Distribution.exists_uniform_oscillatory_decay`: uniform parametric non-stationary phase decay.
* `Distribution.bumpTestFunction`: normalized smooth radial bump `ρ.normed volume` as a test
  function on `⊤ : Opens E`.
* `Distribution.tendsto_integral_mul_translatePairing_eq_fourier`: mollifier convergence for
  oscillatory-Fourier pullback integrals.

## References

* Brian Sherson, *Wavefront sets of convolutions of distributions with (weighted) line integral
  distributions*, arXiv:1507.06704 (2015) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set TopologicalSpace TestFunction
open scoped Distributions Topology FourierTransform RealInnerProductSpace InnerProduct ContDiff
  CompactConvergenceCLM Convolution Pointwise Gradient

namespace Distribution

/-! ### Normal Set and Cotangent Pullback -/

section NormalAndCotangentPullback

variable {E₀ E₁ E₂ : Type*}
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [CompleteSpace E₀]
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

/-- The **normal set** (conormal set of $f$ over $\Omega_1$)
$N_f(\Omega_1) = \{(f(x), \eta) \in E_2 \times (E_2 \setminus \{0\}) : x \in \Omega_1,\,
(Df(x))^\dagger \eta = 0\}$ consisting of nonzero covectors at images of $\Omega_1$ annihilated by
the Hilbert adjoint of $Df(x)$. -/
@[expose] def normalSet (f : E₁ → E₂) (Ω₁ : Opens E₁) : Set (E₂ × E₂) :=
  {q | q.2 ≠ 0 ∧ ∃ x ∈ Ω₁, f x = q.1 ∧ ((fderiv ℝ f x)†) q.2 = 0}

theorem normalSet_def (f : E₁ → E₂) (Ω₁ : Opens E₁) :
    normalSet f Ω₁ = {q | q.2 ≠ 0 ∧ ∃ x ∈ Ω₁, f x = q.1 ∧ ((fderiv ℝ f x)†) q.2 = 0} := rfl

@[simp, grind =] theorem mem_normalSet_iff {f : E₁ → E₂} {Ω₁ : Opens E₁} {y η : E₂} :
    (y, η) ∈ normalSet f Ω₁ ↔ η ≠ 0 ∧ ∃ x ∈ Ω₁, f x = y ∧ ((fderiv ℝ f x)†) η = 0 := Iff.rfl

/-- Positive scalar conic invariance of `normalSet` in the covector variable. -/
theorem smul_mem_normalSet_iff {f : E₁ → E₂} {Ω₁ : Opens E₁} {y η : E₂} {t : ℝ} (ht : 0 < t) :
    (y, t • η) ∈ normalSet f Ω₁ ↔ (y, η) ∈ normalSet f Ω₁ := by
  simp [mem_normalSet_iff, smul_eq_zero, ht.ne']

/-- Nonzero scalar invariance of `normalSet` in the covector variable. -/
theorem smul_mem_normalSet_iff_of_ne_zero {f : E₁ → E₂} {Ω₁ : Opens E₁} {y η : E₂} {t : ℝ}
    (ht : t ≠ 0) : (y, t • η) ∈ normalSet f Ω₁ ↔ (y, η) ∈ normalSet f Ω₁ := by
  simp [mem_normalSet_iff, smul_eq_zero, ht]

/-- Negation invariance of `normalSet` in the covector variable. -/
theorem neg_mem_normalSet_iff {f : E₁ → E₂} {Ω₁ : Opens E₁} {y η : E₂} :
    (y, -η) ∈ normalSet f Ω₁ ↔ (y, η) ∈ normalSet f Ω₁ := by
  simp [mem_normalSet_iff]

/-- Monotonicity of `normalSet` with respect to the open source domain `Ω₁`. -/
theorem normalSet_mono {f : E₁ → E₂} {Ω₁ Ω₁' : Opens E₁} (h : Ω₁ ≤ Ω₁') :
    normalSet f Ω₁ ⊆ normalSet f Ω₁' := fun ⟨_, _⟩ ⟨hη, x, hx, hfx, hker⟩ ↦
  ⟨hη, x, h hx, hfx, hker⟩

/-- `normalSet` depends only on the values of `f` on the open set `Ω₁`. -/
theorem normalSet_congr {f₁ f₂ : E₁ → E₂} {Ω₁ : Opens E₁} (h : EqOn f₁ f₂ Ω₁) :
    normalSet f₁ Ω₁ = normalSet f₂ Ω₁ := by
  ext ⟨y, η⟩; simp only [mem_normalSet_iff]
  refine ⟨fun ⟨hη, x, hx, hfx, hker⟩ ↦ ?_, fun ⟨hη, x, hx, hfx, hker⟩ ↦ ?_⟩
  · have hev : f₁ =ᶠ[𝓝 x] f₂ :=
      Filter.eventually_of_mem (Ω₁.isOpen.mem_nhds hx) fun _ hz ↦ h hz
    exact ⟨hη, x, hx, (h hx).symm.trans hfx, by rwa [← hev.fderiv_eq]⟩
  · have hev : f₁ =ᶠ[𝓝 x] f₂ :=
      Filter.eventually_of_mem (Ω₁.isOpen.mem_nhds hx) fun _ hz ↦ h hz
    exact ⟨hη, x, hx, (h hx).trans hfx, by rwa [hev.fderiv_eq]⟩

/-- For a submersion (surjective Fréchet derivative at every point of `Ω₁`), the normal set
`normalSet f Ω₁` is empty. -/
theorem normalSet_eq_empty_of_surjective_fderiv {f : E₁ → E₂} {Ω₁ : Opens E₁}
    (h : ∀ x ∈ Ω₁, Surjective (fderiv ℝ f x)) : normalSet f Ω₁ = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro ⟨y, η⟩ ⟨hη, x, hx, -, hker⟩
  obtain ⟨v, hv⟩ := h x hx η
  exact hη (inner_self_eq_zero.mp <| by
    calc ⟪η, η⟫ = ⟪η, fderiv ℝ f x v⟫ := by rw [hv]
      _ = ⟪((fderiv ℝ f x)†) η, v⟫ := (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
      _ = 0 := by rw [hker, inner_zero_left])

@[simp] theorem normalSet_id (Ω : Opens E₁) : normalSet (id : E₁ → E₁) Ω = ∅ :=
  normalSet_eq_empty_of_surjective_fderiv fun _ _ ↦ by
    rw [fderiv_id]; exact fun y ↦ ⟨y, rfl⟩

/-- The **cotangent pullback** $f^*\Lambda = \{(x, (Df(x))^\dagger \eta) : x \in \Omega_1,\,
(f(x), \eta) \in \Lambda\}$ of a subset $\Lambda \subseteq E_2 \times E_2$ over $\Omega_1$. -/
@[expose] def cotangentPullback (f : E₁ → E₂) (Ω₁ : Opens E₁) (Λ : Set (E₂ × E₂)) :
    Set (E₁ × E₁) :=
  {p | p.1 ∈ Ω₁ ∧ ∃ η, (f p.1, η) ∈ Λ ∧ ((fderiv ℝ f p.1)†) η = p.2}

theorem cotangentPullback_def (f : E₁ → E₂) (Ω₁ : Opens E₁) (Λ : Set (E₂ × E₂)) :
    cotangentPullback f Ω₁ Λ =
      {p | p.1 ∈ Ω₁ ∧ ∃ η, (f p.1, η) ∈ Λ ∧ ((fderiv ℝ f p.1)†) η = p.2} := rfl

@[simp, grind =] theorem mem_cotangentPullback_iff {f : E₁ → E₂} {Ω₁ : Opens E₁}
    {Λ : Set (E₂ × E₂)} {x ξ : E₁} :
    (x, ξ) ∈ cotangentPullback f Ω₁ Λ ↔
      x ∈ Ω₁ ∧ ∃ η, (f x, η) ∈ Λ ∧ ((fderiv ℝ f x)†) η = ξ := Iff.rfl

@[simp, grind =] theorem cotangentPullback_empty (f : E₁ → E₂) (Ω₁ : Opens E₁) :
    cotangentPullback f Ω₁ ∅ = ∅ := by ext ⟨x, ξ⟩; simp

@[simp, grind =] theorem cotangentPullback_union (f : E₁ → E₂) (Ω₁ : Opens E₁)
    (Λ₁ Λ₂ : Set (E₂ × E₂)) :
    cotangentPullback f Ω₁ (Λ₁ ∪ Λ₂) =
      cotangentPullback f Ω₁ Λ₁ ∪ cotangentPullback f Ω₁ Λ₂ := by
  ext ⟨x, ξ⟩; simp only [mem_cotangentPullback_iff, mem_union]; aesop

/-- Monotonicity of `cotangentPullback` in the target set `Λ`. -/
theorem cotangentPullback_mono {f : E₁ → E₂} {Ω₁ : Opens E₁} {Λ₁ Λ₂ : Set (E₂ × E₂)}
    (h : Λ₁ ⊆ Λ₂) : cotangentPullback f Ω₁ Λ₁ ⊆ cotangentPullback f Ω₁ Λ₂ :=
  fun ⟨_, _⟩ ⟨hx, η, hη, hξ⟩ ↦ ⟨hx, η, h hη, hξ⟩

/-- Monotonicity of `cotangentPullback` in the open source domain `Ω₁`. -/
theorem cotangentPullback_mono_opens {f : E₁ → E₂} {Ω₁ Ω₁' : Opens E₁} (h : Ω₁ ≤ Ω₁')
    (Λ : Set (E₂ × E₂)) : cotangentPullback f Ω₁ Λ ⊆ cotangentPullback f Ω₁' Λ :=
  fun ⟨_, _⟩ ⟨hx, η, hη, hξ⟩ ↦ ⟨h hx, η, hη, hξ⟩

/-- `cotangentPullback` depends only on the values of `f` on the open set `Ω₁`. -/
theorem cotangentPullback_congr {f₁ f₂ : E₁ → E₂} {Ω₁ : Opens E₁} (h : EqOn f₁ f₂ Ω₁)
    (Λ : Set (E₂ × E₂)) : cotangentPullback f₁ Ω₁ Λ = cotangentPullback f₂ Ω₁ Λ := by
  ext ⟨x, ξ⟩; simp only [mem_cotangentPullback_iff]
  refine ⟨fun ⟨hx, η, hη, hξ⟩ ↦ ?_, fun ⟨hx, η, hη, hξ⟩ ↦ ?_⟩
  · have hev : f₁ =ᶠ[𝓝 x] f₂ :=
      Filter.eventually_of_mem (Ω₁.isOpen.mem_nhds hx) fun _ hz ↦ h hz
    exact ⟨hx, η, by rwa [← h hx], by rwa [← hev.fderiv_eq]⟩
  · have hev : f₁ =ᶠ[𝓝 x] f₂ :=
      Filter.eventually_of_mem (Ω₁.isOpen.mem_nhds hx) fun _ hz ↦ h hz
    exact ⟨hx, η, by rwa [h hx], by rwa [hev.fderiv_eq]⟩

/-- Positive conic invariance transfers from `Λ` to `cotangentPullback f Ω₁ Λ`. -/
theorem smul_mem_cotangentPullback_iff {f : E₁ → E₂} {Ω₁ : Opens E₁} {Λ : Set (E₂ × E₂)}
    (hΛ : ∀ y η, ∀ t : ℝ, 0 < t → ((y, t • η) ∈ Λ ↔ (y, η) ∈ Λ)) {x ξ : E₁} {t : ℝ}
    (ht : 0 < t) :
    (x, t • ξ) ∈ cotangentPullback f Ω₁ Λ ↔ (x, ξ) ∈ cotangentPullback f Ω₁ Λ := by
  simp only [mem_cotangentPullback_iff]
  exact ⟨fun ⟨hx, η, hη, hξ⟩ ↦ ⟨hx, t⁻¹ • η, (hΛ (f x) η t⁻¹ (inv_pos.mpr ht)).mpr hη,
      by rw [map_smul, hξ, inv_smul_smul₀ ht.ne']⟩,
    fun ⟨hx, η, hη, hξ⟩ ↦ ⟨hx, t • η, (hΛ (f x) η t ht).mpr hη, by rw [map_smul, hξ]⟩⟩

/-- Cotangent pullback along the identity map restricts the base point to `Ω`. -/
theorem cotangentPullback_id (Ω : Opens E₁) (Λ : Set (E₁ × E₁)) :
    cotangentPullback (id : E₁ → E₁) Ω Λ = Λ ∩ (Ω : Set E₁) ×ˢ univ := by
  ext ⟨x, ξ⟩
  simp [mem_cotangentPullback_iff, fderiv_id, ContinuousLinearMap.adjoint_id, and_comm]

/-- Cotangent pullback along `id` fixes any set `Λ` lying over `Ω`. -/
theorem cotangentPullback_id_of_subset {Ω : Opens E₁} {Λ : Set (E₁ × E₁)}
    (hΛ : ∀ p ∈ Λ, p.1 ∈ Ω) : cotangentPullback (id : E₁ → E₁) Ω Λ = Λ := by
  rw [cotangentPullback_id, inter_eq_left]; exact fun p hp ↦ ⟨hΛ p hp, mem_univ _⟩

/-- Contravariant functoriality $(f \circ g)^*\Lambda = g^*(f^*\Lambda)$ of `cotangentPullback`
along differentiable maps. -/
theorem cotangentPullback_comp {g : E₀ → E₁} {f : E₁ → E₂} {Ω₀ : Opens E₀} {Ω₁ : Opens E₁}
    (hg : ∀ x ∈ Ω₀, DifferentiableAt ℝ g x) (hf : ∀ y ∈ Ω₁, DifferentiableAt ℝ f y)
    (hmaps : MapsTo g Ω₀ Ω₁) (Λ : Set (E₂ × E₂)) :
    cotangentPullback (f ∘ g) Ω₀ Λ = cotangentPullback g Ω₀ (cotangentPullback f Ω₁ Λ) := by
  ext ⟨x, ζ⟩; simp only [mem_cotangentPullback_iff, Function.comp_apply]
  refine ⟨fun ⟨hx, η, hη, hζ⟩ ↦ ?_, fun ⟨hx, ξ, ⟨_, η, hη, hξ⟩, hζ⟩ ↦ ?_⟩
  · rw [fderiv_comp x (hf (g x) (hmaps hx)) (hg x hx), ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.comp_apply] at hζ
    exact ⟨hx, ((fderiv ℝ f (g x))†) η, ⟨hmaps hx, η, hη, rfl⟩, hζ⟩
  · refine ⟨hx, η, hη, ?_⟩
    rw [fderiv_comp x (hf (g x) (hmaps hx)) (hg x hx), ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.comp_apply, hξ, hζ]

/-- If `Λ` is disjoint from `normalSet (f ∘ g) Ω₀`, then `cotangentPullback f Ω₁ Λ` is disjoint
from `normalSet g Ω₀`. -/
theorem disjoint_normalSet_cotangentPullback {g : E₀ → E₁} {f : E₁ → E₂}
    {Ω₀ : Opens E₀} {Ω₁ : Opens E₁} (hg : ∀ x ∈ Ω₀, DifferentiableAt ℝ g x)
    (hf : ∀ y ∈ Ω₁, DifferentiableAt ℝ f y) (hmaps : MapsTo g Ω₀ Ω₁) {Λ : Set (E₂ × E₂)}
    (hΛ : Disjoint (normalSet (f ∘ g) Ω₀) Λ) :
    Disjoint (normalSet g Ω₀) (cotangentPullback f Ω₁ Λ) := by
  rw [disjoint_left]
  rintro ⟨y, ξ⟩ h1 h2
  rw [mem_normalSet_iff] at h1
  rw [mem_cotangentPullback_iff] at h2
  obtain ⟨hξ, x, hx, rfl, hker_g⟩ := h1
  obtain ⟨-, η, hηΛ, rfl⟩ := h2
  refine disjoint_left.mp hΛ ⟨fun h0 ↦ hξ (by dsimp at h0; rw [h0, map_zero]), x, hx, rfl, ?_⟩
    hηΛ
  rw [fderiv_comp x (hf (g x) (hmaps hx)) (hg x hx), ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.comp_apply, hker_g]

end NormalAndCotangentPullback

/-! ### Parametric Non-Stationary Phase and Regularization-Fourier Bridge -/

section ParametricNonstationaryPhase

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]

private def pullbackPhase (f : E₁ → E₂) (q : E₂ × E₁) (x : E₁) : ℝ :=
  2 * Real.pi * (⟪f x, q.1⟫ - ⟪x, q.2⟫)

omit [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] [FiniteDimensional ℝ E₂] in
private lemma contDiffOn_pullbackPhase {f : E₁ → E₂} {U : Set E₁} (hf : ContDiffOn ℝ ∞ f U)
    (q : E₂ × E₁) : ContDiffOn ℝ ∞ (pullbackPhase f q) U :=
  (contDiffOn_const (c := 2 * Real.pi) |>.mul
    (((innerSL ℝ q.1).contDiff.comp_contDiffOn hf).sub (innerSL ℝ q.2).contDiff.contDiffOn)
    ).congr fun x _ ↦ by
      simp only [pullbackPhase, Function.comp_apply, innerSL_apply_apply]
      rw [real_inner_comm q.1 (f x), real_inner_comm q.2 x]

omit [MeasurableSpace E₁] [BorelSpace E₁] in
private lemma gradient_pullbackPhase {f : E₁ → E₂} {U : Set E₁} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (q : E₂ × E₁) {x : E₁} (hx : x ∈ U) :
    ∇ (pullbackPhase f q) x = (2 * Real.pi) • (((fderiv ℝ f x)†) q.1 - q.2) := by
  have hfx : HasFDerivAt f (fderiv ℝ f x) x :=
    ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasFDerivAt (fun y : E₁ ↦ ⟪f y, q.1⟫) ((innerSL ℝ q.1).comp (fderiv ℝ f x)) x :=
    ((innerSL ℝ q.1).hasFDerivAt.comp x hfx).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ real_inner_comm q.1 (f y))
  have h2 : HasFDerivAt (fun y : E₁ ↦ ⟪y, q.2⟫) (innerSL ℝ q.2) x :=
    (innerSL ℝ q.2).hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ real_inner_comm q.2 y)
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr
    (((h1.sub h2).const_mul (2 * Real.pi)).congr_fderiv ?_))
  ext v; simp [ContinuousLinearMap.adjoint_inner_left]

omit [MeasurableSpace E₁] [BorelSpace E₁] in
private lemma contDiffOn_joint_phaseVectorField {f : E₁ → E₂} {U : Set E₁} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {O_q : Set (E₂ × E₁)} (_hOq : IsOpen O_q)
    (hgrad : ∀ q ∈ O_q, ∀ x ∈ U, ((fderiv ℝ f x)†) q.1 - q.2 ≠ 0) :
    ContDiffOn ℝ ∞ (fun p : (E₂ × E₁) × E₁ ↦
      Microlocal.phaseVectorField (pullbackPhase f p.1) p.2) (O_q ×ˢ U) := by
  let adjCLM : (E₁ →L[ℝ] E₂) →L[ℝ] (E₂ →L[ℝ] E₁) :=
    (ContinuousLinearMap.adjoint
      (𝕜 := ℝ) (E := E₁) (F := E₂)).toLinearIsometry.toContinuousLinearMap
  let G : (E₂ × E₁) × E₁ → E₁ :=
    fun p ↦ (2 * Real.pi) • (adjCLM (fderiv ℝ f p.2) p.1.1 - p.1.2)
  have hG_smooth : ContDiffOn ℝ ∞ G (O_q ×ˢ U) := contDiffOn_const.smul
    (((adjCLM.contDiff.comp_contDiffOn ((hf.fderiv_of_isOpen hU (by simp)).comp
      (contDiff_snd (E := E₂ × E₁) (F := E₁)).contDiffOn (fun _ h ↦ h.2 :
        MapsTo Prod.snd (O_q ×ˢ U) U))).clm_apply
        (contDiff_fst.comp contDiff_fst).contDiffOn).sub
          (contDiff_snd.comp contDiff_fst).contDiffOn)
  have hinv_smooth : ContDiffOn ℝ ∞ (fun v : E₁ ↦ (‖v‖ ^ 2)⁻¹ • v) ({0}ᶜ : Set E₁) :=
    ((contDiff_norm_sq ℝ).contDiffOn.inv fun v hv ↦
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (mem_compl_singleton_iff.mp hv))).smul contDiffOn_id
  refine (hinv_smooth.comp hG_smooth fun ⟨q, x⟩ ⟨hq, hx⟩ ↦ mem_compl_singleton_iff.mpr
    (smul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (hgrad q hq x hx))).congr
      fun ⟨q, x⟩ ⟨hq, hx⟩ ↦ ?_
  rw [Microlocal.phaseVectorField_apply, gradient_pullbackPhase hU hf q hx]; rfl

omit [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] in
private lemma transposeVecFieldOp_congr_on_tsupport {X₁ X₂ : E₁ → E₁} {u : E₁ → ℂ}
    (hX : ∀ x ∈ tsupport u, X₁ =ᶠ[𝓝 x] X₂) :
    Microlocal.transposeVecFieldOp X₁ u = Microlocal.transposeVecFieldOp X₂ u := by
  ext x; by_cases hx : x ∈ tsupport u
  · have hev := hX x hx
    rw [Microlocal.transposeVecFieldOp_apply, Microlocal.transposeVecFieldOp_apply,
      hev.fderiv_eq, hev.self_of_nhds]
  · simp [Microlocal.transposeVecFieldOp_apply, image_eq_zero_of_notMem_tsupport hx,
      fderiv_of_notMem_tsupport ℝ hx]

omit [MeasurableSpace E₁] [BorelSpace E₁] [NormedAddCommGroup E₂]
  [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂] in
private lemma exists_norm_iteratedFDeriv_transposeVecFieldOp_le
    {P : Set (E₂ × E₁)} {Y : (E₂ × E₁) → E₁ → E₁}
    (hY_smooth : ∀ q ∈ P, ContDiff ℝ ∞ (Y q))
    (hY_bd : ∀ k : ℕ, ∃ M ≥ 0, ∀ q ∈ P, ∀ x : E₁, ‖iteratedFDeriv ℝ k (Y q) x‖ ≤ M) (m : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ q ∈ P, ∀ u : E₁ → ℂ, ContDiff ℝ ∞ u → ∀ B : ℝ, 0 ≤ B →
      (∀ j ≤ m + 1, ∀ x, ‖iteratedFDeriv ℝ j u x‖ ≤ B) →
      ∀ x : E₁, ‖iteratedFDeriv ℝ m (Microlocal.transposeVecFieldOp (Y q) u) x‖ ≤ A * B := by
  let trCLM : (E₁ →L[ℝ] E₁) →L[ℝ] ℝ :=
    { toLinearMap := (LinearMap.trace ℝ E₁).comp (ContinuousLinearMap.coeLM ℝ)
      cont := ((LinearMap.trace ℝ E₁).comp
        (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional }
  choose M hM0 hM using hY_bd
  set D := 1 + ∑ l ∈ Finset.range (m + 2), M l
  have hD0 : 0 ≤ D := add_nonneg zero_le_one (Finset.sum_nonneg fun i _ ↦ hM0 i)
  have hM_le {l : ℕ} (hl : l ≤ m + 1) {q : E₂ × E₁} (hq : q ∈ P) (x : E₁) :
      ‖iteratedFDeriv ℝ l (Y q) x‖ ≤ D :=
    (hM l q hq x).trans ((Finset.single_le_sum (fun i _ ↦ hM0 i)
      (Finset.mem_range.mpr (by omega))).trans (le_add_of_nonneg_left zero_le_one))
  refine ⟨∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * (‖trCLM‖ * D + D),
    Finset.sum_nonneg fun _ _ ↦ by positivity, fun q hq u hu B hB0 hBu x ↦ ?_⟩
  have hYq := hY_smooth q hq
  let term₁ : E₁ → ℂ := fun z ↦ -(trCLM (fderiv ℝ (Y q) z)) • u z
  let term₂ : E₁ → ℂ := fun z ↦ fderiv ℝ u z (Y q z)
  have hfun : Microlocal.transposeVecFieldOp (Y q) u = term₁ - term₂ := by ext z; rfl
  have ht₁ : ContDiff ℝ ∞ term₁ :=
    (trCLM.contDiff.comp (hYq.fderiv_right (by simp))).neg.smul hu
  have ht₂ : ContDiff ℝ ∞ term₂ := (hu.fderiv_right (by simp)).clm_apply hYq
  rw [hfun, iteratedFDeriv_sub_apply (ht₁.contDiffAt.of_le (by simp))
    (ht₂.contDiffAt.of_le (by simp)), Finset.sum_mul]
  refine (norm_sub_le _ _).trans ?_
  have hb₁ : ‖iteratedFDeriv ℝ m term₁ x‖ ≤
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * (‖trCLM‖ * D) * B := by
    rw [← iteratedFDerivWithin_univ]
    refine (norm_iteratedFDerivWithin_smul_le (s := univ)
      (trCLM.contDiff.comp (hYq.fderiv_right (by simp))).neg.contDiffOn hu.contDiffOn
      uniqueDiffOn_univ (mem_univ x) (by simp)).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [iteratedFDerivWithin_univ, iteratedFDerivWithin_univ]
    have htr_j : ‖iteratedFDeriv ℝ j (fun z ↦ -trCLM (fderiv ℝ (Y q) z)) x‖ ≤ ‖trCLM‖ * D := by
      have hneg_eq : (fun z ↦ -trCLM (fderiv ℝ (Y q) z)) = (-trCLM) ∘ fderiv ℝ (Y q) := rfl
      rw [hneg_eq]
      refine ((-trCLM).norm_iteratedFDeriv_comp_left
        (hYq.fderiv_right (m := (j : ℕ∞ω)) (by simp)).contDiffAt (by simp)).trans ?_
      rw [norm_neg, norm_iteratedFDeriv_fderiv]
      exact mul_le_mul_of_nonneg_left (hM_le (by omega) hq x) (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left htr_j (Nat.cast_nonneg _)) (norm_nonneg _)).trans ?_
    gcongr; exact hBu (m - j) (by omega) x
  have hb₂ : ‖iteratedFDeriv ℝ m term₂ x‖ ≤
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * D * B := by
    rw [← iteratedFDerivWithin_univ]
    refine (norm_iteratedFDerivWithin_clm_apply (s := univ)
      (hu.fderiv_right (by simp)).contDiffOn hYq.contDiffOn uniqueDiffOn_univ (mem_univ x)
      (by simp)).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [iteratedFDerivWithin_univ, iteratedFDerivWithin_univ, norm_iteratedFDeriv_fderiv]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hBu (j + 1) (by omega) x) (Nat.cast_nonneg _)) (norm_nonneg _)).trans ?_
    refine (mul_le_mul_of_nonneg_left (hM_le (by omega) hq x)
      (mul_nonneg (Nat.cast_nonneg _) hB0)).trans_eq (by ring)
  refine (add_le_add hb₁ hb₂).trans_eq ?_
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring

omit [MeasurableSpace E₁] [BorelSpace E₁] [NormedAddCommGroup E₂]
  [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂] in
private lemma exists_iterate_nonstationaryOp_bound
    {P : Set (E₂ × E₁)} {Y : (E₂ × E₁) → E₁ → E₁}
    (hY_smooth : ∀ q ∈ P, ContDiff ℝ ∞ (Y q))
    (hY_bd : ∀ k : ℕ, ∃ M ≥ 0, ∀ q ∈ P, ∀ x : E₁, ‖iteratedFDeriv ℝ k (Y q) x‖ ≤ M)
    (N m : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ q ∈ P, ∀ u : E₁ → ℂ, ContDiff ℝ ∞ u → ∀ B : ℝ, 0 ≤ B →
      (∀ j ≤ m + N, ∀ x, ‖iteratedFDeriv ℝ j u x‖ ≤ B) →
      ∀ x : E₁, ‖iteratedFDeriv ℝ m ((fun v ↦ (-Complex.I) •
        Microlocal.transposeVecFieldOp (Y q) v)^[N] u) x‖ ≤ A * B := by
  induction N generalizing m with
  | zero => exact ⟨1, zero_le_one, fun _ _ u _ B _ hBu x ↦ by simpa using hBu m (by omega) x⟩
  | succ N ih =>
    obtain ⟨A₁, hA₁0, hA₁⟩ := ih m
    choose C hC0 hC using fun r ↦
      exists_norm_iteratedFDeriv_transposeVecFieldOp_le hY_smooth hY_bd r
    set C_max := ∑ r ∈ Finset.range (m + N + 1), C r
    have hC_max0 : 0 ≤ C_max := Finset.sum_nonneg fun r _ ↦ hC0 r
    refine ⟨A₁ * C_max, mul_nonneg hA₁0 hC_max0, fun q hq u hu B hB0 hBu x ↦ ?_⟩
    rw [Function.iterate_succ_apply]
    let u₁ : E₁ → ℂ := (-Complex.I) • Microlocal.transposeVecFieldOp (Y q) u
    have hu₁ : ContDiff ℝ ∞ u₁ := contDiff_const.smul
      (Microlocal.contDiff_transposeVecFieldOp (n := ∞) isOpen_univ
        (hY_smooth q hq).contDiffOn hu (subset_univ _))
    refine (hA₁ q hq u₁ hu₁ (C_max * B) (mul_nonneg hC_max0 hB0) (fun r hr z ↦ ?_) x).trans_eq
      (mul_assoc _ _ _).symm
    have hsmul : iteratedFDeriv ℝ r u₁ z =
        (-Complex.I) • iteratedFDeriv ℝ r (Microlocal.transposeVecFieldOp (Y q) u) z :=
      iteratedFDeriv_const_smul_apply (a := -Complex.I)
        ((Microlocal.contDiff_transposeVecFieldOp (n := ∞) isOpen_univ
          (hY_smooth q hq).contDiffOn hu (subset_univ _)).contDiffAt.of_le (by simp))
    rw [hsmul, norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact (hC r q hq u hu B hB0 (fun j hj y ↦ hBu j (by omega) y) z).trans
      (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun i _ ↦ hC0 i) (Finset.mem_range.mpr (by omega))) hB0)

/-- **Uniform parametric non-stationary phase estimate.** For a smooth map `f` on an open set `U`,
a compact subset `K ⊆ U`, and a positive lower bound `c₀ > 0`, there exist an open neighborhood
`W` of `K` with compact closure `closure W ⊆ U` and constants `C_N ≥ 0` such that whenever
`c₀ * (‖η‖ + ‖ξ‖) ≤ ‖((fderiv ℝ f x)†) η - ξ‖` holds on `closure W`, the oscillatory integral
`∫ x, u x * 𝐞 (⟪f x, η⟫ - ⟪x, ξ⟫)` decays as `(1 + ‖η‖ + ‖ξ‖)^{-N}` uniformly in `(η, ξ)` and in
the `C^N` seminorm of `u` supported in `K`. -/
theorem exists_uniform_oscillatory_decay {f : E₁ → E₂} {U K : Set E₁}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hK : IsCompact K) (hKU : K ⊆ U)
    {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ W : Set E₁, IsOpen W ∧ K ⊆ W ∧ IsCompact (closure W) ∧ closure W ⊆ U ∧
      ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ (η : E₂) (ξ : E₁),
          (∀ x ∈ closure W, c₀ * (‖η‖ + ‖ξ‖) ≤ ‖((fderiv ℝ f x)†) η - ξ‖) →
          ∀ (u : E₁ → ℂ), ContDiff ℝ ∞ u → tsupport u ⊆ K →
            ∀ B : ℝ, 0 ≤ B → (∀ j ≤ N, ∀ x, ‖iteratedFDeriv ℝ j u x‖ ≤ B) →
              (1 + ‖η‖ + ‖ξ‖) ^ N * ‖∫ x : E₁, u x * 𝐞 (⟪f x, η⟫ - ⟪x, ξ⟫)‖ ≤ C * B := by
  obtain ⟨W, hW_open, hKW, hWU, hW_cpt⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  refine ⟨W, hW_open, hKW, hW_cpt, hWU, ?_⟩
  obtain ⟨M_f, hM_f⟩ := hW_cpt.exists_bound_of_continuousOn
    ((hf.continuousOn_fderiv_of_isOpen hU (by simp)).mono hWU)
  let L_f : ℝ := max 1 M_f
  have hLf_pos : 0 < L_f := lt_of_lt_of_le one_pos (le_max_left _ _)
  let P : Set (E₂ × E₁) :=
    {q | ‖q.1‖ + ‖q.2‖ = 1 ∧ ∀ x ∈ closure W, c₀ ≤ ‖((fderiv ℝ f x)†) q.1 - q.2‖}
  have hP_closed : IsClosed P := (isClosed_eq (continuous_fst.norm.add continuous_snd.norm)
    continuous_const).inter <| by
      change IsClosed {q : E₂ × E₁ | ∀ x ∈ closure W, c₀ ≤ ‖((fderiv ℝ f x)†) q.1 - q.2‖}
      simp only [ofPred_forall]
      exact isClosed_biInter fun x _ ↦ isClosed_le continuous_const
        ((((fderiv ℝ f x)†).continuous.comp continuous_fst).sub continuous_snd).norm
  have hP_cpt : IsCompact P := (isCompact_closedBall (0 : E₂) 1 |>.prod
    (isCompact_closedBall (0 : E₁) 1)).of_isClosed_subset hP_closed fun q hq ↦ by
      simp only [mem_prod, mem_closedBall_zero_iff]
      exact ⟨by linarith [hq.1, norm_nonneg q.2], by linarith [hq.1, norm_nonneg q.1]⟩
  let r_P : ℝ := c₀ / (4 * (L_f + 1))
  have hr_P : 0 < r_P := div_pos hc₀ (by positivity)
  let O_q : Set (E₂ × E₁) := ⋃ q₀ ∈ P, ball q₀ r_P
  have hOq_open : IsOpen O_q := isOpen_biUnion fun _ _ ↦ isOpen_ball
  have hP_sub_Oq : P ⊆ O_q := fun q hq ↦ mem_biUnion hq (mem_ball_self hr_P)
  have hOq_grad : ∀ q ∈ O_q, ∀ x ∈ W, ((fderiv ℝ f x)†) q.1 - q.2 ≠ 0 := by
    intro q hq x hxW hzero; obtain ⟨q₀, hq₀P, hdist⟩ := mem_iUnion₂.mp hq
    rw [mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hdist
    have hd1 : ‖q.1 - q₀.1‖ < r_P := lt_of_le_of_lt (le_max_left _ _) hdist
    have hd2 : ‖q.2 - q₀.2‖ < r_P := lt_of_le_of_lt (le_max_right _ _) hdist
    have hfx_le : ‖(fderiv ℝ f x)†‖ ≤ L_f := by
      rw [LinearIsometryEquiv.norm_map]
      exact (hM_f x (subset_closure hxW)).trans (le_max_right _ _)
    have hdiff : ‖(((fderiv ℝ f x)†) q₀.1 - q₀.2) - (((fderiv ℝ f x)†) q.1 - q.2)‖ ≤
        (L_f + 1) * r_P := by
      rw [show (((fderiv ℝ f x)†) q₀.1 - q₀.2) - (((fderiv ℝ f x)†) q.1 - q.2) =
          ((fderiv ℝ f x)†) (q₀.1 - q.1) - (q₀.2 - q.2) from by simp [map_sub]; abel]
      refine (norm_sub_le _ _).trans ?_
      calc ‖((fderiv ℝ f x)†) (q₀.1 - q.1)‖ + ‖q₀.2 - q.2‖
          ≤ ‖(fderiv ℝ f x)†‖ * ‖q₀.1 - q.1‖ + ‖q₀.2 - q.2‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖(fderiv ℝ f x)†‖ * ‖q.1 - q₀.1‖ + ‖q.2 - q₀.2‖ := by
            rw [norm_sub_rev q₀.1, norm_sub_rev q₀.2]
        _ ≤ L_f * r_P + 1 * r_P := by gcongr; linarith
        _ = (L_f + 1) * r_P := by ring
    have hc₀_le := hq₀P.2 x (subset_closure hxW); rw [hzero, sub_zero] at hdiff
    have hr_calc : (L_f + 1) * r_P = c₀ / 4 := by dsimp [r_P]; field_simp
    linarith
  obtain ⟨η_K, hη_smooth, -, hη_one, hη_cpt, hη_sub⟩ := hK.exists_contDiff_cutoff hW_open hKW
  let Y : (E₂ × E₁) → E₁ → E₁ := fun q x ↦
    η_K x • Microlocal.phaseVectorField (pullbackPhase f q) x
  have hY_joint : ContDiffOn ℝ ∞ (fun p : (E₂ × E₁) × E₁ ↦ Y p.1 p.2) (O_q ×ˢ univ) := by
    intro ⟨q, x⟩ ⟨hq, _⟩; by_cases hxW : x ∈ W
    · exact ((hη_smooth.comp contDiff_snd).contDiffAt.smul
        ((contDiffOn_joint_phaseVectorField hW_open (hf.mono (subset_closure.trans hWU))
          hOq_open hOq_grad).contDiffAt
            ((hOq_open.prod hW_open).mem_nhds ⟨hq, hxW⟩))).contDiffWithinAt
    · refine (contDiffAt_const (c := (0 : E₁)).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [(isOpen_univ.prod (isClosed_tsupport η_K).isOpen_compl).mem_nhds
        ⟨mem_univ q, fun hm ↦ hxW (hη_sub hm)⟩] with p hp
      simp [Y, image_eq_zero_of_notMem_tsupport hp.2]
  have hY_smooth : ∀ q ∈ P, ContDiff ℝ ∞ (Y q) := fun q hq ↦ contDiff_iff_contDiffAt.mpr fun x ↦
    (hY_joint.contDiffAt ((hOq_open.prod isOpen_univ).mem_nhds (x := (q, x))
      ⟨hP_sub_Oq hq, trivial⟩)).comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hY_bd : ∀ k : ℕ, ∃ M ≥ 0, ∀ q ∈ P, ∀ x : E₁, ‖iteratedFDeriv ℝ k (Y q) x‖ ≤ M := by
    intro k
    have hcont_k : ContinuousOn (fun p : (E₂ × E₁) × E₁ ↦
        iteratedFDerivWithin ℝ k (fun r : (E₂ × E₁) × E₁ ↦ Y r.1 r.2) (O_q ×ˢ univ) p)
        (O_q ×ˢ univ) :=
      hY_joint.continuousOn_iteratedFDerivWithin (by simp)
        (hOq_open.prod isOpen_univ).uniqueDiffOn
    obtain ⟨M₀, hM₀⟩ := (hP_cpt.prod hη_cpt.isCompact).exists_bound_of_continuousOn
      (hcont_k.mono (prod_mono hP_sub_Oq (subset_univ _)))
    let inrCLM : E₁ →L[ℝ] (E₂ × E₁) × E₁ := ContinuousLinearMap.inr ℝ (E₂ × E₁) E₁
    refine ⟨max 0 M₀ * ‖inrCLM‖ ^ k, by positivity, fun q hq x ↦ ?_⟩
    by_cases hx_supp : x ∈ tsupport η_K
    · have hmem : (q, x) ∈ O_q ×ˢ (univ : Set E₁) := ⟨hP_sub_Oq hq, trivial⟩
      let s_shift : Set ((E₂ × E₁) × E₁) := (fun r ↦ (q, (0 : E₁)) + r) ⁻¹' (O_q ×ˢ univ)
      have hs_shift_open : IsOpen s_shift :=
        (hOq_open.prod isOpen_univ).preimage (continuous_const.add continuous_id)
      have hpre_univ : inrCLM ⁻¹' s_shift = univ := by
        ext z; simp [s_shift, inrCLM, hP_sub_Oq hq]
      let g_joint : (E₂ × E₁) × E₁ → E₁ := fun r ↦ Y r.1 r.2
      let g_shift : (E₂ × E₁) × E₁ → E₁ := fun r ↦ g_joint ((q, (0 : E₁)) + r)
      have h1 : iteratedFDeriv ℝ k (Y q) x =
          (iteratedFDerivWithin ℝ k g_shift s_shift (inrCLM x)).compContinuousLinearMap
            fun _ ↦ inrCLM := by
        rw [show Y q = g_shift ∘ inrCLM from funext fun z ↦ by simp [g_shift, g_joint, inrCLM],
          ← iteratedFDerivWithin_univ, ← hpre_univ]
        exact inrCLM.iteratedFDerivWithin_comp_right (hY_joint.comp (contDiff_const.add
          contDiff_id).contDiffOn fun _ hr ↦ hr) hs_shift_open.uniqueDiffOn
            (by simp [hpre_univ]) (by simp [s_shift, inrCLM, hP_sub_Oq hq]) (by simp)
      have h2 : iteratedFDerivWithin ℝ k g_shift s_shift (inrCLM x) =
          iteratedFDerivWithin ℝ k g_joint (O_q ×ˢ univ) (q, x) := by
        rw [iteratedFDerivWithin_of_isOpen k hs_shift_open
            (by simp [s_shift, inrCLM, hP_sub_Oq hq]),
          iteratedFDerivWithin_of_isOpen k (hOq_open.prod isOpen_univ) hmem,
          iteratedFDeriv_comp_add_left k (q, (0 : E₁)) (inrCLM x)]; simp [inrCLM]
      rw [h1, h2]; refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      gcongr; exact (hM₀ (q, x) ⟨hq, hx_supp⟩).trans (le_max_right _ _)
    · have hev : Y q =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport η_K).isOpen_compl.mem_nhds hx_supp] with z hz
        simp [Y, image_eq_zero_of_notMem_tsupport hz]
      rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
      positivity
  intro N; obtain ⟨A_N, hA_N0, hA_N⟩ := exists_iterate_nonstationaryOp_bound hY_smooth hY_bd N 0
  have hvol0 : 0 ≤ volume.real K := measureReal_nonneg
  refine ⟨2 ^ N * max 1 A_N * volume.real K, by positivity,
    fun η ξ hbound u hu huK B hB0 hBu ↦ ?_⟩
  have hint_norm_le {v : E₁ → ℂ} (hv_cont : Continuous v) (hvK : tsupport v ⊆ K) {D : ℝ}
      (hD0 : 0 ≤ D) (hvD : ∀ x, ‖v x‖ ≤ D) : ∫ x : E₁, ‖v x‖ ≤ D * volume.real K := by
    calc ∫ x : E₁, ‖v x‖ ≤ ∫ x : E₁, K.indicator (fun _ ↦ D) x := integral_mono
          (hv_cont.integrable_of_hasCompactSupport (hK.of_isClosed_subset (isClosed_tsupport v)
            hvK)).norm ((integrable_indicator_iff hK.isClosed.measurableSet).mpr
              (integrableOn_const hK.measure_lt_top.ne)) fun x ↦ by
          by_cases hxK : x ∈ K
          · simp [hxK, hvD x]
          · simp [hxK, image_eq_zero_of_notMem_tsupport fun hm ↦ hxK (hvK hm)]
      _ = D * volume.real K := by
          rw [integral_indicator_const _ hK.isClosed.measurableSet, smul_eq_mul, mul_comm]
  have h0_bound : ‖∫ x : E₁, u x * 𝐞 (⟪f x, η⟫ - ⟪x, ξ⟫)‖ ≤ B * volume.real K := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [show (fun x : E₁ ↦ ‖u x * 𝐞 (⟪f x, η⟫ - ⟪x, ξ⟫)‖) = fun x ↦ ‖u x‖ from
      funext fun x ↦ by simp]
    exact hint_norm_le hu.continuous huK hB0 fun x ↦ by simpa using hBu 0 (Nat.zero_le _) x
  set w : ℝ := ‖η‖ + ‖ξ‖
  rcases le_or_gt w 1 with hw1 | hw1
  · calc (1 + ‖η‖ + ‖ξ‖) ^ N * ‖∫ x : E₁, u x * 𝐞 (⟪f x, η⟫ - ⟪x, ξ⟫)‖
        = (1 + w) ^ N * ‖∫ x : E₁, u x * 𝐞 (⟪f x, η⟫ - ⟪x, ξ⟫)‖ := by simp [w, add_assoc]
      _ ≤ 2 ^ N * (B * volume.real K) := by gcongr; linarith
      _ ≤ 2 ^ N * max 1 A_N * volume.real K * B := by
          rw [show 2 ^ N * (B * volume.real K) = 2 ^ N * 1 * volume.real K * B from by ring]
          gcongr; exact le_max_left _ _
  · have hw_pos : 0 < w := lt_trans zero_lt_one hw1
    let q : E₂ × E₁ := (w⁻¹ • η, w⁻¹ • ξ)
    have hqP : q ∈ P := ⟨by
        simp only [q, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), ← mul_add]
        exact inv_mul_cancel₀ hw_pos.ne',
      fun x hxcl ↦ by
        rw [show ((fderiv ℝ f x)†) q.1 - q.2 = w⁻¹ • (((fderiv ℝ f x)†) η - ξ) from by
            simp [q, smul_sub], norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le)]
        exact (le_inv_mul_iff₀ hw_pos).mpr (by simpa [w, mul_comm] using hbound x hxcl)⟩
    have hgrad_W : ∀ x ∈ W, ∇ (pullbackPhase f q) x ≠ 0 := fun x hxW ↦ by
      rw [gradient_pullbackPhase hW_open (hf.mono (subset_closure.trans hWU)) q hxW]
      exact smul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
        (hOq_grad q (hP_sub_Oq hqP) x hxW)
    have hosc_eq : (∫ x : E₁, u x * 𝐞 (⟪f x, η⟫ - ⟪x, ξ⟫)) =
        Microlocal.oscillatoryPhaseIntegral (pullbackPhase f q) u w := by
      rw [Microlocal.oscillatoryPhaseIntegral_def]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
      rw [Real.fourierChar_apply, smul_eq_mul, mul_comm (u x)]
      congr 2; simp only [pullbackPhase, q, real_inner_smul_right, ← mul_sub]; push_cast
      have hwc : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
      field_simp
    have hiter_eq : ∀ n : ℕ, (Microlocal.nonstationaryPhaseOp (pullbackPhase f q))^[n] u =
        ((fun v ↦ (-Complex.I) • Microlocal.transposeVecFieldOp (Y q) v)^[n] u) ∧
        tsupport ((Microlocal.nonstationaryPhaseOp (pullbackPhase f q))^[n] u) ⊆ K := by
      intro n; induction n with
      | zero => exact ⟨rfl, huK⟩
      | succ n ih =>
        have hstep_ts : tsupport ((Microlocal.nonstationaryPhaseOp (pullbackPhase f q))^[n + 1]
            u) ⊆ K :=
          (Microlocal.tsupport_iterate_nonstationaryPhaseOp_subset _ u (n + 1)).trans huK
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        refine ⟨?_, by simpa [Function.iterate_succ_apply'] using hstep_ts⟩
        rw [ih.1, funext (Microlocal.nonstationaryPhaseOp_apply (pullbackPhase f q) _)]
        have hcongr := transposeVecFieldOp_congr_on_tsupport (u := (fun v ↦ (-Complex.I) •
            Microlocal.transposeVecFieldOp (Y q) v)^[n] u)
          (X₁ := Microlocal.phaseVectorField (pullbackPhase f q)) (X₂ := Y q) fun z hz ↦ by
          filter_upwards [isOpen_interior.mem_nhds
            (hη_one (ih.2 (by rw [ih.1]; exact hz)))] with y hy
          simp [Y, show η_K y = 1 from interior_subset hy]
        ext x; simp only [Pi.smul_apply]; congr 1; exact congrFun hcongr x
    have hN_bound := Microlocal.abs_pow_mul_norm_oscillatoryPhaseIntegral_le hW_open
      (contDiffOn_pullbackPhase (hf.mono (subset_closure.trans hWU)) q) hgrad_W hu
      (hK.of_isClosed_subset (isClosed_tsupport u) huK) (huK.trans hKW) N hw_pos.ne'
    rw [abs_of_pos hw_pos, ← hosc_eq] at hN_bound
    have hLN_int := hint_norm_le (Microlocal.contDiff_iterate_nonstationaryPhaseOp hW_open
      (contDiffOn_pullbackPhase (hf.mono (subset_closure.trans hWU)) q) hgrad_W hu
      (huK.trans hKW) N).continuous (hiter_eq N).2 (mul_nonneg hA_N0 hB0) fun x ↦ by
      rw [(hiter_eq N).1, ← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
      exact hA_N q hqP u hu B hB0 (fun j hj y ↦ hBu j (by omega) y) x
    have hw_pow_pos : 0 < w ^ N := pow_pos hw_pos N
    have hosc_le : ‖∫ x : E₁, u x * 𝐞 (⟪f x, η⟫ - ⟪x, ξ⟫)‖ ≤
        (A_N * B * volume.real K) / w ^ N := (le_div_iff₀' hw_pow_pos).mpr (hN_bound.trans hLN_int)
    calc (1 + ‖η‖ + ‖ξ‖) ^ N * ‖∫ x : E₁, u x * 𝐞 (⟪f x, η⟫ - ⟪x, ξ⟫)‖
        = (1 + w) ^ N * ‖∫ x : E₁, u x * 𝐞 (⟪f x, η⟫ - ⟪x, ξ⟫)‖ := by simp [w, add_assoc]
      _ ≤ (2 * w) ^ N * ((A_N * B * volume.real K) / w ^ N) := by gcongr; linarith
      _ = 2 ^ N * A_N * volume.real K * B := by rw [mul_pow]; field_simp [hw_pow_pos.ne']
      _ ≤ 2 ^ N * max 1 A_N * volume.real K * B := by gcongr; exact le_max_right _ _

end ParametricNonstationaryPhase

section RegularizationFourierBridge

/-- Normalized smooth radial bump `ρ.normed volume` packaged as a test function on
`⊤ : Opens E`. -/
def bumpTestFunction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ρ : ContDiffBump (0 : E)) : 𝓓((⊤ : Opens E), ℝ) :=
  ⟨ρ.normed volume, ρ.contDiff_normed, ρ.hasCompactSupport_normed, subset_univ _⟩

@[simp, grind =] theorem coe_bumpTestFunction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ρ : ContDiffBump (0 : E)) :
    ⇑(bumpTestFunction ρ) = ρ.normed volume := by rfl

@[simp, grind =] theorem bumpTestFunction_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ρ : ContDiffBump (0 : E)) (y : E) :
    bumpTestFunction ρ y = ρ.normed volume y := by rfl

theorem tsupport_bumpTestFunction_subset {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ρ : ContDiffBump (0 : E)) :
    tsupport (bumpTestFunction ρ : E → ℝ) ⊆ closedBall (0 : E) ρ.rOut := by
  rw [coe_bumpTestFunction, tsupport, ρ.support_normed_eq]
  exact closure_ball_subset_closedBall

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂]
  {Ω₁ : Opens E₁} {Ω₂ : Opens E₂}

/-- Pushforward of `χ₂ • T` from `Ω₂` to `⊤ : Opens E₂` as a compactly supported distribution on
the ambient space `E₂`. -/
private def cutoffAmbientDist (T : 𝓓'(Ω₂, ℂ)) (χ₂ : 𝓓(Ω₂, ℂ)) : 𝓓'((⊤ : Opens E₂), ℂ) :=
  let hcut := χ₂.hasCompactSupport.isCompact.exists_contDiff_cutoff Ω₂.isOpen χ₂.tsupport_subset
  let ψ₂ : E₂ → ℝ := hcut.choose
  have hψ₂_smooth : ContDiff ℝ ∞ ψ₂ := hcut.choose_spec.1
  have hψ₂_sub : tsupport ψ₂ ∩ (⊤ : Opens E₂) ⊆ Ω₂ :=
    inter_subset_left.trans hcut.choose_spec.2.2.2.2
  (T.complexPairing.restrictScalars ℝ) ∘L
    bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ) χ₂.contDiff ∘L
    postcompCLM (𝕜 := ℝ) Complex.ofRealCLM ∘L
    TestFunction.cutoffCLM hψ₂_smooth hψ₂_sub

omit [MeasurableSpace E₂] [BorelSpace E₂] in
private lemma cutoffAmbientDist_apply_eq (T : 𝓓'(Ω₂, ℂ)) (χ₂ : 𝓓(Ω₂, ℂ))
    {θ : 𝓓((⊤ : Opens E₂), ℝ)} {ψ : 𝓓(Ω₂, ℂ)} (hψ : ∀ z, ψ z = χ₂ z * (θ z : ℂ)) :
    cutoffAmbientDist T χ₂ θ = T.complexPairing ψ := by
  dsimp only [cutoffAmbientDist]
  set hcut := χ₂.hasCompactSupport.isCompact.exists_contDiff_cutoff Ω₂.isOpen χ₂.tsupport_subset
  change T.complexPairing _ = T.complexPairing ψ
  congr 1
  ext z
  change (bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ) χ₂.contDiff
    (postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
      (TestFunction.cutoffCLM hcut.choose_spec.1
        (inter_subset_left.trans hcut.choose_spec.2.2.2.2) θ))) z =
    ψ z
  rw [bilinLeftCLM_apply]
  dsimp only
  rw [ContinuousLinearMap.mul_apply', postcompCLM_apply,
    Function.comp_apply, Complex.ofRealCLM_apply, TestFunction.cutoffCLM_apply, smul_eq_mul, hψ z]
  by_cases hz : z ∈ tsupport χ₂
  · have h1 : hcut.choose z = 1 := interior_subset (hcut.choose_spec.2.2.1 hz)
    simp [h1, mul_comm]
  · simp [image_eq_zero_of_notMem_tsupport hz]

omit [MeasurableSpace E₂] [BorelSpace E₂] in
private lemma complexPairing_cutoffAmbientDist_eq (T : 𝓓'(Ω₂, ℂ)) (χ₂ : 𝓓(Ω₂, ℂ))
    {θ : 𝓓((⊤ : Opens E₂), ℂ)} {ψ : 𝓓(Ω₂, ℂ)} (hψ : ∀ z, ψ z = χ₂ z * θ z) :
    (cutoffAmbientDist T χ₂).complexPairing θ = T.complexPairing ψ := by
  let hcut := χ₂.hasCompactSupport.isCompact.exists_contDiff_cutoff Ω₂.isOpen χ₂.tsupport_subset
  let cut (φ : 𝓓((⊤ : Opens E₂), ℝ)) : 𝓓(Ω₂, ℂ) :=
    (TestFunction.smulLeftOnCLM (𝕜 := ℂ) (F := ℂ) χ₂.contDiff.contDiffOn).restrictScalars ℝ
      (postcompCLM (𝕜 := ℝ) ofRealCLM (TestFunction.cutoffCLM hcut.choose_spec.1
        (inter_subset_left.trans hcut.choose_spec.2.2.2.2) φ))
  have hcut_val : ∀ φ z, cut φ z = χ₂ z * (φ z : ℂ) := fun φ z ↦ by
    simp only [cut, ContinuousLinearMap.coe_restrictScalars', smulLeftOnCLM_apply,
      postcompCLM_apply, Function.comp_apply, ofRealCLM_apply, TestFunction.cutoffCLM_apply,
      smul_eq_mul]
    by_cases hz : z ∈ tsupport χ₂
    · have h1 : hcut.choose z = 1 := interior_subset (hcut.choose_spec.2.2.1 hz)
      simp [h1]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have hre_eq : cutoffAmbientDist T χ₂ (postcompCLM reCLM θ) =
      T.complexPairing (cut (postcompCLM reCLM θ)) :=
    cutoffAmbientDist_apply_eq T χ₂ fun z ↦ hcut_val _ z
  have him_eq : cutoffAmbientDist T χ₂ (postcompCLM imCLM θ) =
      T.complexPairing (cut (postcompCLM imCLM θ)) :=
    cutoffAmbientDist_apply_eq T χ₂ fun z ↦ hcut_val _ z
  have hψ_split : ψ = cut (postcompCLM reCLM θ) + Complex.I • cut (postcompCLM imCLM θ) := by
    ext z
    simp only [add_apply, smul_apply, hcut_val, postcompCLM_apply, Function.comp_apply,
      reCLM_apply, imCLM_apply, smul_eq_mul, hψ z]
    rw [mul_left_comm Complex.I (χ₂ z), ← mul_add, mul_comm Complex.I, Complex.re_add_im]
  rw [complexPairing_apply, hre_eq, him_eq, hψ_split, map_add, map_smul, smul_eq_mul]

omit [MeasurableSpace E₂] [BorelSpace E₂] in
private lemma contDiff_and_hasCompactSupport_cutoffTranslatePairing (T : 𝓓'(Ω₂, ℂ))
    (χ₂ : 𝓓(Ω₂, ℂ)) (ρ : 𝓓((⊤ : Opens E₂), ℝ)) :
    ContDiff ℝ ∞ ((cutoffAmbientDist T χ₂).translatePairing ρ) ∧
      tsupport ((cutoffAmbientDist T χ₂).translatePairing ρ) ⊆ tsupport χ₂ - tsupport ρ ∧
      HasCompactSupport ((cutoffAmbientDist T χ₂).translatePairing ρ) := by
  have hcont : ContDiff ℝ ∞ ((cutoffAmbientDist T χ₂).translatePairing ρ) := by
    rw [← contDiffOn_univ, show (univ : Set E₂) =
        {y : E₂ | MapsTo (· + y) (tsupport ρ) (⊤ : Opens E₂)} from
      (eq_univ_of_forall fun _ _ _ ↦ trivial).symm]
    exact (cutoffAmbientDist T χ₂).contDiffOn_translatePairing ρ
  have hK_cpt : IsCompact (tsupport χ₂ - tsupport ρ) := by
    simpa [sub_eq_add_neg] using
      χ₂.hasCompactSupport.isCompact.add ρ.hasCompactSupport.isCompact.neg
  have hsub : tsupport ((cutoffAmbientDist T χ₂).translatePairing ρ) ⊆
      tsupport χ₂ - tsupport ρ := by
    refine closure_minimal (fun y hy ↦ ?_) hK_cpt.isClosed
    by_contra hnot
    have hzero : (cutoffAmbientDist T χ₂).translatePairing ρ y = 0 := by
      let θ : 𝓓((⊤ : Opens E₂), ℝ) :=
        TauCeti.translateTestFunction (h := y) (fun _ _ ↦ trivial) ρ
      rw [translatePairing_eq (cutoffAmbientDist T χ₂) (φ := θ)
          (fun _ ↦ TauCeti.translateTestFunction_apply _ _ _),
        cutoffAmbientDist_apply_eq T χ₂ (ψ := 0) fun z ↦ ?_, map_zero]
      by_cases hz : z ∈ tsupport χ₂
      · have hzρ : z - y ∉ tsupport ρ := fun hm ↦ hnot ⟨z, hz, z - y, hm, sub_sub_cancel z y⟩
        have hθz : θ z = 0 := by
          rw [show θ z = ρ (z - y) from TauCeti.translateTestFunction_apply _ _ _]
          exact image_eq_zero_of_notMem_tsupport hzρ
        rw [hθz]; simp
      · simp [image_eq_zero_of_notMem_tsupport hz]
    exact hy hzero
  exact ⟨hcont, hsub, hK_cpt.of_isClosed_subset (isClosed_tsupport _) hsub⟩

/-- Exact Fourier transform of the regularized cutoff distribution:
`𝓕 ((χ₂ T).translatePairing ρ) η = 𝓕 (ρ : E₂ → ℂ) (-η) * T.localFourier χ₂ η`. -/
private lemma fourier_cutoffTranslatePairing (T : 𝓓'(Ω₂, ℂ)) (χ₂ : 𝓓(Ω₂, ℂ))
    (ρ : 𝓓((⊤ : Opens E₂), ℝ)) (η : E₂) :
    𝓕 ((cutoffAmbientDist T χ₂).translatePairing ρ) η =
      𝓕 (fun w : E₂ ↦ (ρ w : ℂ)) (-η) * T.localFourier χ₂ η := by
  set S := cutoffAmbientDist T χ₂
  obtain ⟨hS_smooth, hS_sub, _⟩ :=
    contDiff_and_hasCompactSupport_cutoffTranslatePairing T χ₂ ρ
  let K : Set E₂ := tsupport χ₂ - tsupport ρ
  have hK_cpt : IsCompact K := by
    simpa [K, sub_eq_add_neg] using
      χ₂.hasCompactSupport.isCompact.add ρ.hasCompactSupport.isCompact.neg
  obtain ⟨ψ₀, hψ₀_smooth, -, hψ₀_one, hψ₀_cpt, -⟩ :=
    hK_cpt.exists_contDiff_cutoff isOpen_univ (subset_univ K)
  let h : E₂ → ℂ := fun y ↦ (ψ₀ y : ℂ) * 𝐞 (-⟪y, η⟫)
  have hh_smooth : ContDiff ℝ ∞ h := (Complex.ofRealCLM.contDiff.comp hψ₀_smooth).mul (by
    have heq : (fun y : E₂ ↦ (𝐞 (-⟪y, η⟫) : ℂ)) = TauCeti.fourierAtom η := by
      ext y; exact (TauCeti.fourierAtom_eq_fourierChar η y).symm
    rw [heq]; exact TauCeti.contDiff_fourierAtom η)
  have hh_cpt : HasCompactSupport h := (hψ₀_cpt.comp_left Complex.ofReal_zero).mul_right
  have hfour_eq : 𝓕 (S.translatePairing ρ) η = ∫ y : E₂, h y * S.translatePairing ρ y := by
    rw [Real.fourier_eq]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [Circle.smul_def, smul_eq_mul]
    by_cases hy : y ∈ tsupport (S.translatePairing ρ)
    · have h1 : ψ₀ y = 1 := interior_subset (hψ₀_one (hS_sub hy))
      simp [h, h1]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  let h_re : E₂ → ℝ := fun y ↦ (h y).re
  let h_im : E₂ → ℝ := fun y ↦ (h y).im
  have hh_re_smooth : ContDiff ℝ ∞ h_re := Complex.reCLM.contDiff.comp hh_smooth
  have hh_im_smooth : ContDiff ℝ ∞ h_im := Complex.imCLM.contDiff.comp hh_smooth
  have hh_re_cpt : HasCompactSupport h_re := hh_cpt.comp_left Complex.zero_re
  have hh_im_cpt : HasCompactSupport h_im := hh_cpt.comp_left Complex.zero_im
  let conv_re : 𝓓((⊤ : Opens E₂), ℝ) :=
    ⟨h_re ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ρ,
      ρ.hasCompactSupport.contDiff_convolution_right _
        hh_re_smooth.continuous.locallyIntegrable ρ.contDiff,
      hh_re_cpt.convolution _ ρ.hasCompactSupport, subset_univ _⟩
  let conv_im : 𝓓((⊤ : Opens E₂), ℝ) :=
    ⟨h_im ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ρ,
      ρ.hasCompactSupport.contDiff_convolution_right _
        hh_im_smooth.continuous.locallyIntegrable ρ.contDiff,
      hh_im_cpt.convolution _ ρ.hasCompactSupport, subset_univ _⟩
  have hinter_re := S.apply_eq_integral_smul_translatePairing ρ
    (hh_re_smooth.continuous.integrable_of_hasCompactSupport hh_re_cpt) hh_re_cpt
    (fun _ _ _ _ ↦ trivial) (ψ := conv_re) rfl
  have hinter_im := S.apply_eq_integral_smul_translatePairing ρ
    (hh_im_smooth.continuous.integrable_of_hasCompactSupport hh_im_cpt) hh_im_cpt
    (fun _ _ _ _ ↦ trivial) (ψ := conv_im) rfl
  let conv_c : 𝓓((⊤ : Opens E₂), ℂ) :=
    postcompCLM (𝕜 := ℝ) ofRealCLM conv_re + Complex.I • postcompCLM (𝕜 := ℝ) ofRealCLM conv_im
  have hint_S_re : Integrable (fun y ↦ h_re y • S.translatePairing ρ y) :=
    ((Complex.ofRealCLM.continuous.comp hh_re_smooth.continuous).mul hS_smooth.continuous
      |>.integrable_of_hasCompactSupport ((hh_re_cpt.comp_left Complex.ofReal_zero).mul_right)
      ).congr (Eventually.of_forall fun y ↦ by dsimp only [S]; simp [Complex.real_smul])
  have hint_S_im : Integrable (fun y ↦ h_im y • S.translatePairing ρ y) :=
    ((Complex.ofRealCLM.continuous.comp hh_im_smooth.continuous).mul hS_smooth.continuous
      |>.integrable_of_hasCompactSupport ((hh_im_cpt.comp_left Complex.ofReal_zero).mul_right)
      ).congr (Eventually.of_forall fun y ↦ by dsimp only [S]; simp [Complex.real_smul])
  have hint_eq : ∫ y : E₂, h y * S.translatePairing ρ y = S.complexPairing conv_c := by
    have hsplit : (fun y : E₂ ↦ h y * S.translatePairing ρ y) = fun y ↦
        h_re y • S.translatePairing ρ y + Complex.I * (h_im y • S.translatePairing ρ y) := by
      ext y; conv_lhs => rw [← Complex.re_add_im (h y)]
      simp only [Complex.real_smul, h_re, h_im]; ring
    rw [hsplit, integral_add hint_S_re (hint_S_im.const_mul Complex.I), integral_const_mul,
      ← hinter_re, ← hinter_im]
    simp [conv_c]
  rw [hfour_eq, hint_eq]
  let atom_χ₂ : 𝓓(Ω₂, ℂ) :=
    bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ) (TauCeti.contDiff_fourierAtom η) χ₂
  have hlocal : T.localFourier χ₂ η = T.complexPairing atom_χ₂ := localFourier_eq T χ₂ fun z ↦ by
    simp [atom_χ₂, bilinLeftCLM_apply, TauCeti.fourierAtom_eq_fourierChar,
      -TauCeti.fourierAtom_apply]
  rw [hlocal, ← smul_eq_mul, ← T.complexPairing.map_smul,
    complexPairing_cutoffAmbientDist_eq T χ₂ (ψ := 𝓕 (fun w : E₂ ↦ (ρ w : ℂ)) (-η) • atom_χ₂)]
  intro z
  by_cases hz : z ∈ tsupport χ₂
  · have hconv_z : conv_c z = 𝐞 (-⟪z, η⟫) * 𝓕 (fun w : E₂ ↦ (ρ w : ℂ)) (-η) := by
      have hre_int : Integrable (fun y ↦ h_re y * ρ (z - y)) :=
        ρ.hasCompactSupport.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ)
          (μ := volume) hh_re_smooth.continuous.locallyIntegrable ρ.contDiff.continuous z
      have him_int : Integrable (fun y ↦ h_im y * ρ (z - y)) :=
        ρ.hasCompactSupport.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ)
          (μ := volume) hh_im_smooth.continuous.locallyIntegrable ρ.contDiff.continuous z
      have hconv_val : conv_c z = ∫ y : E₂, h y * (ρ (z - y) : ℂ) := by
        have hsum_fn : (fun y : E₂ ↦ h y * (ρ (z - y) : ℂ)) = fun y ↦
            ((h_re y * ρ (z - y) : ℝ) : ℂ) + Complex.I * ((h_im y * ρ (z - y) : ℝ) : ℂ) := by
          ext y; rw [← Complex.re_add_im (h y)]
          simp only [h_re, h_im, Complex.ofReal_mul]; ring
        have hre_c : Integrable (fun y ↦ ((h_re y * ρ (z - y) : ℝ) : ℂ)) :=
          Complex.ofRealCLM.integrable_comp hre_int
        have him_c : Integrable (fun y ↦ ((h_im y * ρ (z - y) : ℝ) : ℂ)) :=
          Complex.ofRealCLM.integrable_comp him_int
        rw [hsum_fn, integral_add hre_c (him_c.const_mul Complex.I), integral_const_mul]
        simp only [conv_c, conv_re, conv_im, add_apply, smul_apply, postcompCLM_apply,
          Function.comp_apply, ofRealCLM_apply, coe_mk, convolution_def,
          ContinuousLinearMap.lsmul_apply, smul_eq_mul]
        have hi1 := Complex.ofRealCLM.integral_comp_comm hre_int
        have hi2 := Complex.ofRealCLM.integral_comp_comm him_int
        simp only [ofRealCLM_apply] at hi1 hi2
        rw [hi1, hi2]
      rw [hconv_val, ← integral_sub_left_eq_self (fun y ↦ h y * (ρ (z - y) : ℂ)) volume z]
      have hsub_eq : (fun w : E₂ ↦ h (z - w) * (ρ (z - (z - w)) : ℂ)) =
          fun w ↦ (𝐞 (-⟪z, η⟫) : ℂ) * ((𝐞 (-⟪w, -η⟫) : ℂ) * (ρ w : ℂ)) := by
        ext w; rw [sub_sub_cancel]
        by_cases hw : w ∈ tsupport ρ
        · have h1 : ψ₀ (z - w) = 1 := interior_subset (hψ₀_one ⟨z, hz, w, hw, rfl⟩)
          have hchar : (𝐞 (-⟪z - w, η⟫) : ℂ) =
              (𝐞 (-⟪z, η⟫) : ℂ) * (𝐞 (-⟪w, -η⟫) : ℂ) := by
            rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
            congr 1; simp only [inner_neg_right]; rw [inner_sub_left]; abel_nf; rfl
          simp only [h, h1, Complex.ofReal_one, one_mul, hchar]; ring
        · simp [image_eq_zero_of_notMem_tsupport hw]
      rw [hsub_eq, integral_const_mul, Real.fourier_eq]; rfl
    rw [hconv_z]
    simp only [smul_apply, atom_χ₂, bilinLeftCLM_apply, ContinuousLinearMap.mul_apply',
      TauCeti.fourierAtom_eq_fourierChar, smul_eq_mul]; ring
  · simp [atom_χ₂, bilinLeftCLM_apply, image_eq_zero_of_notMem_tsupport hz]

/-- Fubini + Schwartz Fourier inversion bridge between the `ρ`-mollified oscillatory-Fourier
integral and spatial pairing against `(χ₂ T).translatePairing ρ (f x)`. -/
private theorem integral_fourier_bump_mul_localFourier_eq (T : 𝓓'(Ω₂, ℂ)) (χ₂ : 𝓓(Ω₂, ℂ))
    {f : E₁ → E₂} (hf : ContDiffOn ℝ ∞ f Ω₁) (ρ : ContDiffBump (0 : E₂)) (φ : 𝓓(Ω₁, ℂ)) :
    (∫ η : E₂, 𝓕 (fun w : E₂ ↦ (bumpTestFunction ρ w : ℂ)) (-η) * T.localFourier χ₂ η *
        ∫ x : E₁, φ x * 𝐞 ⟪f x, η⟫) =
      ∫ x : E₁, φ x * (cutoffAmbientDist T χ₂).translatePairing (bumpTestFunction ρ) (f x) := by
  set g := (cutoffAmbientDist T χ₂).translatePairing (bumpTestFunction ρ)
  obtain ⟨hg_smooth, -, hg_cpt⟩ :=
    contDiff_and_hasCompactSupport_cutoffTranslatePairing T χ₂ (bumpTestFunction ρ)
  let g_S : SchwartzMap E₂ ℂ := hg_cpt.toSchwartzMap hg_smooth
  have hg_coe : ⇑g_S = g := funext (hg_cpt.toSchwartzMap_toFun hg_smooth)
  have hFg_int : Integrable (𝓕 g) := by
    have h1 : ⇑(𝓕 g_S : SchwartzMap E₂ ℂ) = 𝓕 g := by rw [SchwartzMap.fourier_coe, hg_coe]
    exact h1 ▸ (𝓕 g_S : SchwartzMap E₂ ℂ).integrable
  have hFg_eq : ∀ η : E₂,
      𝓕 g η = 𝓕 (fun w : E₂ ↦ (bumpTestFunction ρ w : ℂ)) (-η) * T.localFourier χ₂ η :=
    fourier_cutoffTranslatePairing T χ₂ (bumpTestFunction ρ)
  have hg_inv : ∀ y : E₂, g y = ∫ η : E₂, (𝐞 ⟪y, η⟫ : ℂ) * 𝓕 g η := fun y ↦ by
    have hinv := congrFun (hg_smooth.continuous.fourierInv_fourier_eq
      (hg_smooth.continuous.integrable_of_hasCompactSupport hg_cpt) hFg_int) y
    change 𝓕⁻ (𝓕 g) y = g y at hinv
    rw [← hinv, Real.fourierInv_eq]
    exact integral_congr_ae (Eventually.of_forall fun η ↦ by
      simp [Circle.smul_def, real_inner_comm])
  have hprod_int : Integrable (fun p : E₂ × E₁ ↦
      𝓕 g p.1 * (φ p.2 * (𝐞 ⟪f p.2, p.1⟫ : ℂ))) (volume.prod volume) := by
    have hf_cont_φ : Continuous (fun p : E₂ × E₁ ↦ φ p.2 * (𝐞 ⟪f p.2, p.1⟫ : ℂ)) := by
      refine continuous_iff_continuousAt.mpr fun ⟨η₀, x₀⟩ ↦ ?_
      by_cases hx₀ : x₀ ∈ Ω₁
      · have hfx₀ : ContinuousAt (fun p : E₂ × E₁ ↦ f p.2) (η₀, x₀) :=
          (hf.continuousOn.continuousAt (Ω₁.isOpen.mem_nhds hx₀)).comp continuous_snd.continuousAt
        exact (φ.continuous.comp continuous_snd).continuousAt.mul
          ((continuous_subtypeVal.comp Real.continuous_fourierChar).continuousAt.comp
            (hfx₀.inner continuous_fst.continuousAt))
      · have hev : (fun p : E₂ × E₁ ↦ φ p.2 * (𝐞 ⟪f p.2, p.1⟫ : ℂ)) =ᶠ[𝓝 (η₀, x₀)] 0 := by
          filter_upwards [(isOpen_univ.prod (isClosed_tsupport φ).isOpen_compl).mem_nhds
            ⟨trivial, fun hm ↦ hx₀ (φ.tsupport_subset hm)⟩] with p hp
          simp [image_eq_zero_of_notMem_tsupport hp.2]
        exact (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq hev
    refine (hFg_int.norm.mul_prod
      (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).norm).mono'
      ((hFg_int.aestronglyMeasurable.comp_fst).mul hf_cont_φ.aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ by simp)
  have hswap := integral_integral_swap
    (f := fun η x ↦ 𝓕 g η * (φ x * (𝐞 ⟪f x, η⟫ : ℂ))) hprod_int
  simp_rw [← hFg_eq, ← integral_const_mul]
  rw [hswap]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [hg_inv (f x), ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun η ↦ by ring)

private lemma cutoffTranslatePairing_eq_translatePairing (T : 𝓓'(Ω₂, ℂ)) (χ₂ : 𝓓(Ω₂, ℂ))
    (ρ : ContDiffBump (0 : E₂)) {y : E₂} (h1 : ∀ z ∈ closedBall y ρ.rOut, χ₂ z = 1) :
    (cutoffAmbientDist T χ₂).translatePairing (bumpTestFunction ρ) y =
      T.translatePairing (bumpTestFunction ρ) y := by
  have hmaps : MapsTo (· + y) (tsupport (bumpTestFunction ρ)) Ω₂ := fun w hw ↦
    χ₂.tsupport_subset (subset_tsupport _ (by
      simp [h1 (w + y) (by
        simpa [mem_closedBall, dist_eq_norm] using
          mem_closedBall_zero_iff.mp (tsupport_bumpTestFunction_subset ρ hw))]))
  let θ_top : 𝓓((⊤ : Opens E₂), ℝ) :=
    TauCeti.translateTestFunction (h := y) (fun _ _ ↦ trivial) (bumpTestFunction ρ)
  let θ_Ω₂ : 𝓓(Ω₂, ℝ) :=
    ⟨θ_top, θ_top.contDiff, θ_top.hasCompactSupport, by
      have hcoe : (θ_top : E₂ → ℝ) = fun z ↦ bumpTestFunction ρ (z - y) :=
        funext fun z ↦ TauCeti.translateTestFunction_apply _ _ _
      rw [hcoe, TauCeti.tsupport_comp_sub_right]
      exact fun z hz ↦ by simpa using hmaps hz⟩
  rw [translatePairing_eq (cutoffAmbientDist T χ₂) (φ := θ_top)
      (fun _ ↦ TauCeti.translateTestFunction_apply _ _ _),
    translatePairing_eq T (φ := θ_Ω₂) (fun _ ↦ by
      change θ_top _ = _; exact TauCeti.translateTestFunction_apply _ _ _),
    ← complexPairing_postcompCLM_ofRealCLM T θ_Ω₂]
  refine cutoffAmbientDist_apply_eq T χ₂ fun z ↦ ?_
  have hθz : θ_top z = bumpTestFunction ρ (z - y) := TauCeti.translateTestFunction_apply _ _ _
  change (θ_top z : ℂ) = χ₂ z * (θ_top z : ℂ)
  rw [hθz]
  by_cases hz : z - y ∈ tsupport (bumpTestFunction ρ)
  · simp [h1 z (by
      simpa [mem_closedBall, dist_eq_norm] using
        mem_closedBall_zero_iff.mp (tsupport_bumpTestFunction_subset ρ hz))]
  · simp [image_eq_zero_of_notMem_tsupport hz]

private lemma norm_fourier_bumpTestFunction_le_one (ρ : ContDiffBump (0 : E₂)) (ζ : E₂) :
    ‖𝓕 (fun w : E₂ ↦ (bumpTestFunction ρ w : ℂ)) ζ‖ ≤ 1 := by
  calc ‖𝓕 (fun w : E₂ ↦ (bumpTestFunction ρ w : ℂ)) ζ‖
      ≤ ∫ w : E₂, ‖(bumpTestFunction ρ w : ℂ)‖ := Real.norm_fourier_le_integral_norm _ ζ
    _ = ∫ w : E₂, ρ.normed volume w := integral_congr_ae (Eventually.of_forall fun w ↦ by
        simp [Complex.norm_real, Real.norm_of_nonneg (ρ.nonneg_normed w)])
    _ = 1 := ρ.integral_normed

private lemma norm_fourier_bumpTestFunction_sub_one_le (ρ : ContDiffBump (0 : E₂)) (ζ : E₂) :
    ‖𝓕 (fun w : E₂ ↦ (bumpTestFunction ρ w : ℂ)) ζ - 1‖ ≤ 2 * Real.pi * ρ.rOut * ‖ζ‖ := by
  have h1 : (1 : ℂ) = ∫ w : E₂, (bumpTestFunction ρ w : ℂ) := by
    simp only [bumpTestFunction_apply]
    rw [← Complex.ofReal_one, ← ρ.integral_normed (μ := volume)]
    exact (Complex.ofRealCLM.integral_comp_comm ρ.integrable_normed).symm
  rw [h1, Real.fourier_eq]
  have hint1 : Integrable (fun w : E₂ ↦ 𝐞 (-⟪w, ζ⟫) • (bumpTestFunction ρ w : ℂ)) := by
    rw [show (fun w : E₂ ↦ 𝐞 (-⟪w, ζ⟫) • (bumpTestFunction ρ w : ℂ)) =
        fun w ↦ (𝐞 (-⟪w, ζ⟫) : ℂ) * (bumpTestFunction ρ w : ℂ) from
      funext fun w ↦ by simp [Circle.smul_def]]
    exact (((continuous_subtypeVal.comp Real.continuous_fourierChar).comp
      (continuous_id.inner (continuous_const (y := ζ))).neg).mul
        (Complex.ofRealCLM.continuous.comp ρ.continuous_normed)).integrable_of_hasCompactSupport
          ((ρ.hasCompactSupport_normed.comp_left Complex.ofReal_zero).mul_left)
  have hint2 : Integrable (fun w : E₂ ↦ (bumpTestFunction ρ w : ℂ)) :=
    (Complex.ofRealCLM.continuous.comp ρ.continuous_normed).integrable_of_hasCompactSupport
      (ρ.hasCompactSupport_normed.comp_left Complex.ofReal_zero)
  rw [← integral_sub hint1 hint2]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ w : E₂, ‖𝐞 (-⟪w, ζ⟫) • (bumpTestFunction ρ w : ℂ) - (bumpTestFunction ρ w : ℂ)‖
      ≤ ∫ w : E₂, (2 * Real.pi * ρ.rOut * ‖ζ‖) * ρ.normed volume w := by
        refine integral_mono (hint1.sub hint2).norm
          ((ρ.continuous_normed.integrable_of_hasCompactSupport
            ρ.hasCompactSupport_normed).const_mul _) fun w ↦ ?_
        rw [Circle.smul_def, smul_eq_mul, ← sub_one_mul, norm_mul, bumpTestFunction_apply,
          Complex.norm_real, Real.norm_of_nonneg (ρ.nonneg_normed w)]
        by_cases hw : w ∈ tsupport (bumpTestFunction ρ)
        · have hw_le : ‖w‖ ≤ ρ.rOut :=
            mem_closedBall_zero_iff.mp (tsupport_bumpTestFunction_subset ρ hw)
          have hch : ‖(𝐞 (-⟪w, ζ⟫) : ℂ) - 1‖ ≤ 2 * Real.pi * ρ.rOut * ‖ζ‖ := by
            rw [Real.fourierChar_apply, mul_comm _ Complex.I]
            refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
              abs_of_pos two_pos, abs_of_pos Real.pi_pos]
            calc 2 * Real.pi * |⟪w, ζ⟫| ≤ 2 * Real.pi * (‖w‖ * ‖ζ‖) := by
                  gcongr; exact abs_real_inner_le_norm w ζ
              _ ≤ 2 * Real.pi * (ρ.rOut * ‖ζ‖) := by gcongr
              _ = 2 * Real.pi * ρ.rOut * ‖ζ‖ := by ring
          exact mul_le_mul_of_nonneg_right hch (ρ.nonneg_normed w)
        · have hw0 : ρ.normed volume w = 0 := by
            rw [← bumpTestFunction_apply]; exact image_eq_zero_of_notMem_tsupport hw
          simp [hw0]
    _ = 2 * Real.pi * ρ.rOut * ‖ζ‖ := by rw [integral_const_mul, ρ.integral_normed, mul_one]

/-- **Mollifier convergence for oscillatory-Fourier pullback integrals.** If `χ₂ = 1` on an open
neighborhood `W₂` of `f '' tsupport φ` and `η ↦ T.localFourier χ₂ η * ∫ x, φ x * 𝐞 ⟪f x, η⟫`
is integrable on `E₂`, then the `ρ`-regularized pairings `∫ x, φ x * (T * ρ_i)(f x)` converge to
`∫ η, T.localFourier χ₂ η * ∫ x, φ x * 𝐞 ⟪f x, η⟫`. -/
theorem tendsto_integral_mul_translatePairing_eq_fourier {ι : Type*} {l : Filter ι}
    (T : 𝓓'(Ω₂, ℂ)) {χ₂ : 𝓓(Ω₂, ℂ)} {W₂ : Set E₂} (hW₂ : IsOpen W₂)
    (hχ₂_one : ∀ y ∈ W₂, χ₂ y = 1) {f : E₁ → E₂} (hf : ContDiffOn ℝ ∞ f Ω₁)
    (φ : 𝓓(Ω₁, ℂ)) (hf_maps : f '' tsupport φ ⊆ W₂)
    (h_int : Integrable (fun η : E₂ ↦ T.localFourier χ₂ η * ∫ x : E₁, φ x * 𝐞 ⟪f x, η⟫))
    {ρ : ι → ContDiffBump (0 : E₂)} (hρ : Tendsto (fun i ↦ (ρ i).rOut) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ x : E₁, φ x * T.translatePairing (bumpTestFunction (ρ i)) (f x)) l
      (𝓝 (∫ η : E₂, T.localFourier χ₂ η * ∫ x : E₁, φ x * 𝐞 ⟪f x, η⟫)) := by
  let g : E₂ → ℂ := fun η ↦ T.localFourier χ₂ η * ∫ x : E₁, φ x * 𝐞 ⟪f x, η⟫
  change Tendsto (fun i ↦ ∫ x : E₁, φ x * T.translatePairing (bumpTestFunction (ρ i)) (f x)) l
    (𝓝 (∫ η : E₂, g η))
  have hK : IsCompact (f '' tsupport φ) :=
    φ.hasCompactSupport.isCompact.image_of_continuousOn (hf.continuousOn.mono φ.tsupport_subset)
  obtain ⟨r₀, hr₀, hr₀W⟩ := hK.exists_cthickening_subset_open hW₂ hf_maps
  have hev : (fun i ↦ ∫ x : E₁, φ x * T.translatePairing (bumpTestFunction (ρ i)) (f x)) =ᶠ[l]
      fun i ↦ ∫ η : E₂, 𝓕 (fun w : E₂ ↦ (bumpTestFunction (ρ i) w : ℂ)) (-η) * g η := by
    filter_upwards [hρ.eventually (gt_mem_nhds hr₀)] with i hi
    have hcongr : ∀ x : E₁,
        φ x * T.translatePairing (bumpTestFunction (ρ i)) (f x) =
          φ x * (cutoffAmbientDist T χ₂).translatePairing (bumpTestFunction (ρ i)) (f x) := by
      intro x; by_cases hx : x ∈ tsupport φ
      · rw [cutoffTranslatePairing_eq_translatePairing T χ₂ (ρ i) fun z hz ↦ hχ₂_one z ?_]
        exact hr₀W (Metric.mem_cthickening_of_dist_le z (f x) r₀ (f '' tsupport φ) ⟨x, hx, rfl⟩
          (by simpa [mem_closedBall] using hz.trans hi.le))
      · simp [image_eq_zero_of_notMem_tsupport hx]
    simp_rw [hcongr, ← integral_fourier_bump_mul_localFourier_eq T χ₂ hf (ρ i) φ, mul_assoc]
    rfl
  refine Tendsto.congr' hev.symm ?_
  rw [Metric.tendsto_nhds]; intro ε hε
  have htail_lim : Tendsto (fun n : ℕ ↦
      ∫ η : E₂, (closedBall (0 : E₂) n).indicator (fun y ↦ ‖g y‖) η) atTop
      (𝓝 (∫ η : E₂, ‖g η‖)) :=
    MeasureTheory.tendsto_integral_of_dominated_convergence (fun y ↦ ‖g y‖)
      (fun n ↦ h_int.norm.aestronglyMeasurable.indicator measurableSet_closedBall) h_int.norm
      (fun n ↦ Eventually.of_forall fun y ↦ by
        by_cases hy : y ∈ closedBall (0 : E₂) n <;> simp [hy])
      (Eventually.of_forall fun y ↦ by
        obtain ⟨n₀, hn₀⟩ := exists_nat_ge ‖y‖
        exact tendsto_atTop_of_eventually_const (i₀ := n₀) fun n hn ↦ by
          rw [indicator_of_mem (mem_closedBall_zero_iff.mpr (hn₀.trans (Nat.cast_le.mpr hn)))])
  obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp htail_lim (ε / 4) (by linarith)).exists
  let R : ℝ := max 1 N
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hcompl_le : ∫ η in (closedBall (0 : E₂) R)ᶜ, ‖g η‖ ≤ ε / 4 := by
    have hle1 : ∫ η in (closedBall (0 : E₂) N)ᶜ, ‖g η‖ < ε / 4 := by
      have hdiff : ∫ η in (closedBall (0 : E₂) N)ᶜ, ‖g η‖ =
          (∫ η : E₂, ‖g η‖) - ∫ η, (closedBall (0 : E₂) N).indicator (fun y ↦ ‖g y‖) η := by
        rw [integral_indicator measurableSet_closedBall,
          ← integral_add_compl measurableSet_closedBall h_int.norm]; ring
      rw [hdiff]
      exact lt_of_le_of_lt (le_abs_self _) (by simpa [Real.dist_eq, abs_sub_comm] using hN)
    exact (setIntegral_mono_set h_int.norm.integrableOn (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall (compl_subset_compl.mpr
        (closedBall_subset_closedBall (le_max_right _ _))))).trans hle1.le
  set M_g := 1 + ∫ η : E₂, ‖g η‖
  have hM_g : 0 < M_g :=
    add_pos_of_pos_of_nonneg zero_lt_one (integral_nonneg fun _ ↦ norm_nonneg _)
  let δ : ℝ := ε / (4 * (2 * Real.pi * R * M_g))
  filter_upwards [hρ.eventually (gt_mem_nhds (div_pos hε (by positivity) : 0 < δ))] with i hi
  have hro : 0 ≤ (ρ i).rOut := (ρ i).rOut_pos.le
  rw [dist_eq_norm]
  have hF_int : Integrable (fun η : E₂ ↦
      𝓕 (fun w : E₂ ↦ (bumpTestFunction (ρ i) w : ℂ)) (-η) * g η) := by
    have hcont : Continuous fun η : E₂ ↦
        𝓕 (fun w : E₂ ↦ (bumpTestFunction (ρ i) w : ℂ)) (-η) :=
      (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂
        ((Complex.ofRealCLM.continuous.comp (ρ i).continuous_normed).integrable_of_hasCompactSupport
          ((ρ i).hasCompactSupport_normed.comp_left Complex.ofReal_zero))).comp continuous_neg
    refine h_int.norm.mono' (hcont.aestronglyMeasurable.mul h_int.aestronglyMeasurable)
      (Eventually.of_forall fun η ↦ ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_fourier_bumpTestFunction_le_one (ρ i) (-η))
  rw [← integral_sub hF_int h_int]
  refine (norm_integral_le_integral_norm _).trans_lt ?_
  have hdiff_int : Integrable (fun η : E₂ ↦
      ‖𝓕 (fun w : E₂ ↦ (bumpTestFunction (ρ i) w : ℂ)) (-η) * g η - g η‖) :=
    (hF_int.sub h_int).norm
  rw [← integral_add_compl measurableSet_closedBall (s := closedBall (0 : E₂) R) hdiff_int]
  have hball_bd : ∫ η in closedBall (0 : E₂) R,
      ‖𝓕 (fun w : E₂ ↦ (bumpTestFunction (ρ i) w : ℂ)) (-η) * g η - g η‖ < ε / 2 := by
    have hpt : ∀ η ∈ closedBall (0 : E₂) R,
        ‖𝓕 (fun w : E₂ ↦ (bumpTestFunction (ρ i) w : ℂ)) (-η) * g η - g η‖ ≤
          (2 * Real.pi * (ρ i).rOut * R) * ‖g η‖ := fun η hη ↦ by
      rw [← sub_one_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right
        ((norm_fourier_bumpTestFunction_sub_one_le (ρ i) (-η)).trans (by
          rw [norm_neg]
          exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hη)
            (mul_nonneg (mul_nonneg two_pos.le Real.pi_pos.le) hro))) (norm_nonneg _)
    calc ∫ η in closedBall (0 : E₂) R,
          ‖𝓕 (fun w : E₂ ↦ (bumpTestFunction (ρ i) w : ℂ)) (-η) * g η - g η‖
        ≤ ∫ η in closedBall (0 : E₂) R, (2 * Real.pi * (ρ i).rOut * R) * ‖g η‖ :=
          setIntegral_mono_on hdiff_int.integrableOn (h_int.norm.integrableOn.const_mul _)
            measurableSet_closedBall hpt
      _ ≤ ∫ η : E₂, (2 * Real.pi * (ρ i).rOut * R) * ‖g η‖ :=
          setIntegral_le_integral (h_int.norm.const_mul _)
            (Eventually.of_forall fun _ ↦ mul_nonneg (by positivity) (norm_nonneg _))
      _ = (2 * Real.pi * (ρ i).rOut * R) * ∫ η : E₂, ‖g η‖ := integral_const_mul _ _
      _ ≤ (2 * Real.pi * (ρ i).rOut * R) * M_g :=
          mul_le_mul_of_nonneg_left (lt_one_add _).le (by positivity)
      _ < (2 * Real.pi * δ * R) * M_g := by gcongr
      _ = ε / 4 := by dsimp [δ]; field_simp
      _ < ε / 2 := by linarith
  have hcompl_bd : ∫ η in (closedBall (0 : E₂) R)ᶜ,
      ‖𝓕 (fun w : E₂ ↦ (bumpTestFunction (ρ i) w : ℂ)) (-η) * g η - g η‖ ≤ ε / 2 := by
    have hpt : ∀ η : E₂,
        ‖𝓕 (fun w : E₂ ↦ (bumpTestFunction (ρ i) w : ℂ)) (-η) * g η - g η‖ ≤
          2 * ‖g η‖ := fun η ↦ by
      rw [← sub_one_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc ‖𝓕 (fun w : E₂ ↦ (bumpTestFunction (ρ i) w : ℂ)) (-η) - 1‖
          ≤ ‖𝓕 (fun w : E₂ ↦ (bumpTestFunction (ρ i) w : ℂ)) (-η)‖ + ‖(1 : ℂ)‖ :=
            norm_sub_le _ _
        _ ≤ 1 + 1 := by
            gcongr
            · exact norm_fourier_bumpTestFunction_le_one (ρ i) (-η)
            · simp
        _ = 2 := by norm_num
    calc ∫ η in (closedBall (0 : E₂) R)ᶜ,
          ‖𝓕 (fun w : E₂ ↦ (bumpTestFunction (ρ i) w : ℂ)) (-η) * g η - g η‖
        ≤ ∫ η in (closedBall (0 : E₂) R)ᶜ, 2 * ‖g η‖ :=
          setIntegral_mono_on hdiff_int.integrableOn (h_int.norm.const_mul 2).integrableOn
            measurableSet_closedBall.compl fun η _ ↦ hpt η
      _ = 2 * ∫ η in (closedBall (0 : E₂) R)ᶜ, ‖g η‖ := integral_const_mul _ _
      _ ≤ 2 * (ε / 4) := by gcongr
      _ = ε / 2 := by ring
  linarith

end RegularizationFourierBridge

end Distribution
