module

public import PaperLib.Dynamics.Hamiltonian.SymplecticHenon.SymplecticMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Dynamics.Flow.TimeDependent
import TauCeti.Dynamics.Flow.Variational
import TauCeti.Geometry.Symplectic.Duality
import TauCeti.Geometry.Symplectic.Lagrangian.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Global Symplectic Isotopy Extension via Smooth Alexander Rescaling

Smooth radial Alexander rescaling `Φ₀(t, z) = ∫₀¹ DΦ(s t z)(z) ds` of global symplectic immersions
`Φ : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin n ⊕ Fin n)`, the radial Poincaré
primitive `g(t, z) = ∫₀¹ ω₀(∂_t Φ₀(t, τ z), D_z Φ₀(t, τ z)(z)) dτ` of the exact isotopy velocity
`1`-form, symplectic tubular normal-bundle local Hamiltonians, smooth cutoff partition-of-unity
gluing around compact trajectory tubes, and global compactly supported time-dependent Hamiltonian
isotopy extension realizing `Φ` on any compact subset `Ω` as `ψ₁ ∘ DΦ(0) + Φ(0)`.

## Main declarations

- `Dynamics.alexanderSymplecticRescaling`: smooth radial Alexander rescaling
  `Φ₀(t, z) = ∫₀¹ DΦ(s t z)(z) ds` interpolating between `DΦ(0)` at `t = 0` and `Φ - Φ(0)` at
  `t = 1`.
- `Dynamics.contDiff_alexanderSymplecticRescaling`, `Dynamics.alexanderSymplecticRescaling_zero`,
  `Dynamics.smul_alexanderSymplecticRescaling`, `Dynamics.alexanderSymplecticRescaling_one`,
  `Dynamics.fderiv_alexanderSymplecticRescaling`,
  `Dynamics.euclidJacobian_alexanderSymplecticRescaling`,
  `Dynamics.isSymplecticMap_alexanderSymplecticRescaling`,
  `Dynamics.injective_alexanderSymplecticRescaling`: joint smoothness, endpoint evaluations, spatial
  derivative and Jacobian formulas, slicewise symplecticity, and slicewise injectivity.
- `Dynamics.alexanderSymplecticPrimitive`, `Dynamics.contDiff_alexanderSymplecticPrimitive`,
  `Dynamics.fderiv_alexanderSymplecticPrimitive`: radial Poincaré primitive of the closed isotopy
  contraction `1`-form `v ↦ ω₀(∂_t Φ₀(t, z), D_z Φ₀(t, z)(v))`, its joint `C^∞` smoothness, and the
  Cartan--Schwarz exactness identity `d_z g(t, z) = α_t(z)`.
- `Dynamics.exists_compactSupport_hamiltonianFlow_comp_linear_eq_on_compact`,
  `Dynamics.exists_compactSupport_hamiltonianFlow_comp_symplecticGroup_eq_on_compact`: global
  compactly supported smooth Hamiltonian isotopy extension for injective `C^∞` symplectic embeddings
  `ℝ^{2k} → ℝ^{2n}` on compact subsets `Ω ⊆ ℝ^{2k}`, with the `k = n` specialization.

## References

* Yongsheng Chen, Wei Guo, Qi Tang, Xinghui Zhong, *Reduced-order modeling of Hamiltonian
  dynamics based on symplectic neural networks*, arXiv:2508.11911 (2025) (source licensed under
  CC BY 4.0).
-/

public section

namespace Dynamics

open Filter Function MeasureTheory Metric Set
open scoped ContDiff NNReal Topology unitInterval

/-! ### Parametric unit-interval and curried-slice smoothness helpers -/

section SmoothnessHelpers

private lemma contDiff_intervalIntegral_zero_one {P F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ∞}
    {G : P × ℝ → F} (hG : ContDiff ℝ m G) :
    ContDiff ℝ m (fun p : P ↦ ∫ s in (0 : ℝ)..1, G (p, s)) := by
  rw [← contDiffOn_univ]
  refine (TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := (volume : Measure I))
    (integrable_const (1 : ℝ)) continuous_subtypeVal isOpen_univ hG.contDiffOn
    fun _ _ _ ↦ Set.mem_univ _).congr fun p _ ↦ ?_
  rw [TauCeti.intervalIntegral_eq_integral_unitInterval]; simp only [one_smul]

private lemma contDiff_uncurry_slice {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {m : WithTop ℕ∞} {f : A → B → C} (hf : ContDiff ℝ m (Function.uncurry f)) (a : A) :
    ContDiff ℝ m (f a) := hf.comp (contDiff_const.prodMk contDiff_id)

private lemma contDiff_uncurry_left {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {m : WithTop ℕ∞} {f : A → B → C} (hf : ContDiff ℝ m (Function.uncurry f)) (b : B) :
    ContDiff ℝ m (fun a ↦ f a b) := hf.comp (contDiff_id.prodMk contDiff_const)

private lemma hasDerivAt_clm_comp_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β : E → E →L[ℝ] ℝ} {z v : E} {τ : ℝ} (hβ : DifferentiableAt ℝ β (τ • z)) :
    HasDerivAt (fun s : ℝ ↦ β (s • z) v) (fderiv ℝ β (τ • z) z v) τ := by
  have hsm : HasDerivAt (fun s : ℝ ↦ s • z) z τ := by simpa using (hasDerivAt_id τ).smul_const z
  exact (((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (τ • z)
    hβ.hasFDerivAt).comp_hasDerivAt τ hsm).congr_deriv rfl

end SmoothnessHelpers

/-! ### Smooth Alexander rescaling of symplectic immersions -/

section AlexanderRescalingDefs

variable {k n : ℕ}

/-- Smooth radial Alexander rescaling `Φ₀(t, z) = ∫₀¹ DΦ((s * t) • z)(z) ds` of a map
`Φ : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
noncomputable def alexanderSymplecticRescaling
    (Φ : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (t : ℝ) (z : EuclideanSpace ℝ (Fin k ⊕ Fin k)) : EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  ∫ s in (0 : ℝ)..1, fderiv ℝ Φ ((s * t) • z) z

theorem alexanderSymplecticRescaling_def
    (Φ : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (t : ℝ) (z : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    alexanderSymplecticRescaling Φ t z = ∫ s in (0 : ℝ)..1, fderiv ℝ Φ ((s * t) • z) z := by rfl

/-- At `t = 0`, `alexanderSymplecticRescaling Φ 0` coincides with `fderiv ℝ Φ 0`. -/
@[simp, grind =]
theorem alexanderSymplecticRescaling_zero
    (Φ : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (z : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    alexanderSymplecticRescaling Φ 0 z = fderiv ℝ Φ 0 z := by simp [alexanderSymplecticRescaling]

@[simp, grind =]
theorem alexanderSymplecticRescaling_apply_zero
    (Φ : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin n ⊕ Fin n)) (t : ℝ) :
    alexanderSymplecticRescaling Φ t 0 = 0 := by simp [alexanderSymplecticRescaling]

end AlexanderRescalingDefs

section AlexanderRescalingProps

variable {k n : ℕ} {Φ : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}

/-- If `Φ` is `C^{m + 1}` (`m : ℕ∞`), then `(t, z) ↦ alexanderSymplecticRescaling Φ t z` is jointly
`C^m` on `ℝ × EuclideanSpace ℝ (Fin k ⊕ Fin k)`. -/
theorem contDiff_alexanderSymplecticRescaling_of_succ {m : ℕ∞} (hΦ : ContDiff ℝ (m + 1) Φ) :
    ContDiff ℝ m (Function.uncurry (alexanderSymplecticRescaling Φ)) := by
  have harg : ContDiff ℝ m
      (fun q : (ℝ × EuclideanSpace ℝ (Fin k ⊕ Fin k)) × ℝ ↦ (q.2 * q.1.1) • q.1.2) :=
    (contDiff_snd.mul contDiff_fst.fst).smul contDiff_fst.snd
  exact contDiff_intervalIntegral_zero_one
    (((hΦ.fderiv_right (m := m) le_rfl).comp harg).clm_apply contDiff_fst.snd)

/-- If `Φ` is `C^∞`, then `(t, z) ↦ alexanderSymplecticRescaling Φ t z` is jointly `C^∞` on
`ℝ × EuclideanSpace ℝ (Fin k ⊕ Fin k)`. -/
theorem contDiff_alexanderSymplecticRescaling (hΦ : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ ∞ (Function.uncurry (alexanderSymplecticRescaling Φ)) :=
  contDiff_alexanderSymplecticRescaling_of_succ (m := (⊤ : ℕ∞)) (by simpa using hΦ)

/-- Each fixed-time slice `alexanderSymplecticRescaling Φ t` of a `C^∞` map `Φ` is `C^∞`. -/
theorem contDiff_alexanderSymplecticRescaling_apply (hΦ : ContDiff ℝ ∞ Φ) (t : ℝ) :
    ContDiff ℝ ∞ (alexanderSymplecticRescaling Φ t) :=
  contDiff_uncurry_slice (contDiff_alexanderSymplecticRescaling hΦ) t

/-- Fundamental-theorem-of-calculus rescaling law `t • Φ₀(t, z) = Φ(t • z) - Φ(0)` for any `C¹`
map `Φ`. -/
theorem smul_alexanderSymplecticRescaling (hΦ : ContDiff ℝ 1 Φ) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    t • alexanderSymplecticRescaling Φ t z = Φ (t • z) - Φ 0 := by
  have hΦd : Differentiable ℝ Φ := hΦ.differentiable one_ne_zero
  have hγ : ∀ s : ℝ,
      HasDerivAt (fun r : ℝ ↦ Φ ((r * t) • z)) (t • fderiv ℝ Φ ((s * t) • z) z) s := fun s ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ (r * t) • z) (t • z) s := by
      simpa [one_mul] using ((hasDerivAt_id s).mul_const t).smul_const z
    exact ((hΦd ((s * t) • z)).hasFDerivAt.comp_hasDerivAt s hlin).congr_deriv (by simp [map_smul])
  have hdf : Continuous (fderiv ℝ Φ) := hΦ.continuous_fderiv one_ne_zero
  have hcont : Continuous (fun s : ℝ ↦ t • fderiv ℝ Φ ((s * t) • z) z) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hγ s) (hcont.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_smul, ← alexanderSymplecticRescaling_def] at hftc
  simpa using hftc

/-- Difference-quotient formula `Φ₀(t, z) = t⁻¹ • (Φ(t • z) - Φ(0))` for `t ≠ 0` and `C¹` `Φ`. -/
theorem alexanderSymplecticRescaling_of_ne_zero (hΦ : ContDiff ℝ 1 Φ) {t : ℝ} (ht : t ≠ 0)
    (z : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    alexanderSymplecticRescaling Φ t z = t⁻¹ • (Φ (t • z) - Φ 0) := by
  rw [← smul_alexanderSymplecticRescaling hΦ t z, inv_smul_smul₀ ht]

/-- At `t = 1`, the Alexander rescaling of a `C¹` map `Φ` equals `Φ z - Φ 0`. -/
theorem alexanderSymplecticRescaling_one (hΦ : ContDiff ℝ 1 Φ)
    (z : EuclideanSpace ℝ (Fin k ⊕ Fin k)) : alexanderSymplecticRescaling Φ 1 z = Φ z - Φ 0 := by
  simpa using smul_alexanderSymplecticRescaling hΦ 1 z

private lemma hasFDerivAt_alexanderSymplecticRescaling (hΦ : ContDiff ℝ 1 Φ) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    HasFDerivAt (alexanderSymplecticRescaling Φ t) (fderiv ℝ Φ (t • z)) z := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [funext (alexanderSymplecticRescaling_zero Φ), zero_smul]; exact (fderiv ℝ Φ 0).hasFDerivAt
  · rw [funext (alexanderSymplecticRescaling_of_ne_zero hΦ ht)]
    have hΦd := (hΦ.differentiable one_ne_zero (t • z)).hasFDerivAt
    refine (((hΦd.comp z ((hasFDerivAt_id z).const_smul t)).sub_const (Φ 0)).const_smul
      t⁻¹).congr_fderiv ?_
    ext v; simp [smul_smul, inv_mul_cancel₀ ht]

/-- Spatial Fréchet derivative `D_z Φ₀(t, z) = DΦ(t • z)` for any `C¹` map `Φ`. -/
theorem fderiv_alexanderSymplecticRescaling (hΦ : ContDiff ℝ 1 Φ) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    fderiv ℝ (alexanderSymplecticRescaling Φ t) z = fderiv ℝ Φ (t • z) :=
  (hasFDerivAt_alexanderSymplecticRescaling hΦ t z).fderiv

/-- Spatial Euclidean Jacobian `euclidJacobian (Φ₀ t) z = euclidJacobian Φ (t • z)` for `C¹` `Φ`. -/
theorem euclidJacobian_alexanderSymplecticRescaling (hΦ : ContDiff ℝ 1 Φ) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    euclidJacobian (alexanderSymplecticRescaling Φ t) z = euclidJacobian Φ (t • z) := by
  rw [euclidJacobian_def, euclidJacobian_def, fderiv_alexanderSymplecticRescaling hΦ]

/-- Every fixed-time slice `alexanderSymplecticRescaling Φ t` of a `C¹` symplectic map `Φ` is a
global symplectic map. -/
theorem isSymplecticMap_alexanderSymplecticRescaling (hΦ : ContDiff ℝ 1 Φ)
    (hΦ_symp : IsSymplecticMap Φ) (t : ℝ) : IsSymplecticMap (alexanderSymplecticRescaling Φ t) := by
  rw [isSymplecticMap_iff]
  refine fun z ↦ ⟨(hasFDerivAt_alexanderSymplecticRescaling hΦ t z).differentiableAt, ?_⟩
  rw [euclidJacobian_alexanderSymplecticRescaling hΦ t z]
  exact (isSymplecticMap_iff.mp hΦ_symp (t • z)).2

/-- If `Φ` is an injective `C¹` symplectic map, then every fixed-time slice
`alexanderSymplecticRescaling Φ t` is globally injective on `EuclideanSpace ℝ (Fin k ⊕ Fin k)`. -/
theorem injective_alexanderSymplecticRescaling (hΦ : ContDiff ℝ 1 Φ)
    (hΦ_inj : Function.Injective Φ) (hΦ_symp : IsSymplecticMap Φ) (t : ℝ) :
    Function.Injective (alexanderSymplecticRescaling Φ t) := by
  rcases eq_or_ne t 0 with rfl | ht
  · intro z₁ z₂ hz; rw [alexanderSymplecticRescaling_zero, alexanderSymplecticRescaling_zero] at hz
    exact injective_fderiv_of_isSymplecticMapAt (isSymplecticMap_iff.mp hΦ_symp 0).2 hz
  · intro z₁ z₂ hz; have hsmul := congrArg (t • ·) hz
    rw [smul_alexanderSymplecticRescaling hΦ, smul_alexanderSymplecticRescaling hΦ,
      sub_left_inj] at hsmul
    exact smul_right_injective _ ht (hΦ_inj hsmul)

end AlexanderRescalingProps

/-! ### Radial Poincaré primitive of the Alexander isotopy 1-form -/

section AlexanderPrimitiveDefs

variable {k n : ℕ}

/-- Radial Poincaré primitive
`g(t, z) = ∫₀¹ ω₀(∂_t Φ₀(t, τ • z), D_z Φ₀(t, τ • z)(z)) dτ` of the exact isotopy velocity
`1`-form along `alexanderSymplecticRescaling Φ`. -/
noncomputable def alexanderSymplecticPrimitive
    (Φ : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (t : ℝ) (z : EuclideanSpace ℝ (Fin k ⊕ Fin k)) : ℝ :=
  ∫ τ in (0 : ℝ)..1,
    canonicalSymplecticForm n
      (deriv (fun s ↦ alexanderSymplecticRescaling Φ s (τ • z)) t)
      (fderiv ℝ (alexanderSymplecticRescaling Φ t) (τ • z) z)

theorem alexanderSymplecticPrimitive_def
    (Φ : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (t : ℝ) (z : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    alexanderSymplecticPrimitive Φ t z =
      ∫ τ in (0 : ℝ)..1,
        canonicalSymplecticForm n
          (deriv (fun s ↦ alexanderSymplecticRescaling Φ s (τ • z)) t)
          (fderiv ℝ (alexanderSymplecticRescaling Φ t) (τ • z) z) := by rfl

@[simp, grind =]
theorem alexanderSymplecticPrimitive_apply_zero
    (Φ : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin n ⊕ Fin n)) (t : ℝ) :
    alexanderSymplecticPrimitive Φ t 0 = 0 := by simp [alexanderSymplecticPrimitive]

private noncomputable def alexanderVelocityOneForm
    (Φ : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (t : ℝ) (w : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    EuclideanSpace ℝ (Fin k ⊕ Fin k) →L[ℝ] ℝ :=
  ((canonicalSymplecticForm n).toBilinForm.toContinuousBilinearMap
    (deriv (fun s ↦ alexanderSymplecticRescaling Φ s w) t)).comp
      (fderiv ℝ (alexanderSymplecticRescaling Φ t) w)

private lemma alexanderVelocityOneForm_apply
    (Φ : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (t : ℝ) (w v : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    alexanderVelocityOneForm Φ t w v =
      canonicalSymplecticForm n (deriv (fun s ↦ alexanderSymplecticRescaling Φ s w) t)
        (fderiv ℝ (alexanderSymplecticRescaling Φ t) w v) := by simp [alexanderVelocityOneForm]

end AlexanderPrimitiveDefs

section AlexanderPrimitiveProps

variable {k n : ℕ} {Φ : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}

private lemma deriv_alexanderSymplecticRescaling_eq_timeFDeriv (hΦ : ContDiff ℝ ∞ Φ) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    deriv (fun s ↦ alexanderSymplecticRescaling Φ s z) t =
      timeFDeriv (Function.uncurry (alexanderSymplecticRescaling Φ)) t z :=
  (hasDerivAt_parameterCurve
    ((contDiff_alexanderSymplecticRescaling hΦ).differentiable (by simp) (t, z))).deriv

private lemma contDiff_deriv_alexanderSymplecticRescaling (hΦ : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦
      deriv (fun s ↦ alexanderSymplecticRescaling Φ s p.2) p.1) := by
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦
      deriv (fun s ↦ alexanderSymplecticRescaling Φ s p.2) p.1) =
      fun p ↦ fderiv ℝ (Function.uncurry (alexanderSymplecticRescaling Φ)) p (1, 0) := by
    funext ⟨t, z⟩; rw [deriv_alexanderSymplecticRescaling_eq_timeFDeriv hΦ, timeFDeriv_apply]
  rw [heq]
  exact ((contDiff_alexanderSymplecticRescaling hΦ).fderiv_right (m := ∞) (by simp)).clm_apply
    contDiff_const

private lemma contDiff_alexanderVelocityOneForm (hΦ : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ ∞ (Function.uncurry (alexanderVelocityOneForm Φ)) := by
  have hF := contDiff_alexanderSymplecticRescaling hΦ
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦
      fderiv ℝ (alexanderSymplecticRescaling Φ p.1) p.2) =
      fun p ↦ (fderiv ℝ (Function.uncurry (alexanderSymplecticRescaling Φ)) p).comp
        (ContinuousLinearMap.inr ℝ ℝ _) := funext fun ⟨t, w⟩ ↦
    (fderiv_timeSlice (hF.differentiable (by simp) (t, w))).trans (spatialFDeriv_def _ _ _)
  let B := (canonicalSymplecticForm n).toBilinForm.toContinuousBilinearMap
  exact (B.contDiff.comp (contDiff_deriv_alexanderSymplecticRescaling hΦ)).clm_comp
    (heq ▸ (hF.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const)

/-- If `Φ` is `C^∞`, then the radial Poincaré primitive `alexanderSymplecticPrimitive Φ` is jointly
`C^∞` on `ℝ × EuclideanSpace ℝ (Fin k ⊕ Fin k)`. -/
theorem contDiff_alexanderSymplecticPrimitive (hΦ : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ ∞ (Function.uncurry (alexanderSymplecticPrimitive Φ)) := by
  have harg : ContDiff ℝ ∞
      (fun q : (ℝ × EuclideanSpace ℝ (Fin k ⊕ Fin k)) × ℝ ↦ (q.1.1, q.2 • q.1.2)) :=
    contDiff_fst.fst.prodMk (contDiff_snd.smul contDiff_fst.snd)
  have heq : Function.uncurry (alexanderSymplecticPrimitive Φ) =
      fun p : ℝ × EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦
        ∫ τ in (0 : ℝ)..1, alexanderVelocityOneForm Φ p.1 (τ • p.2) p.2 := by
    funext ⟨t, z⟩
    simp only [Function.uncurry_apply_pair, alexanderSymplecticPrimitive_def,
      alexanderVelocityOneForm_apply]
  rw [heq]
  exact contDiff_intervalIntegral_zero_one
    (((contDiff_alexanderVelocityOneForm hΦ).comp harg).clm_apply contDiff_fst.snd)

/-- Each fixed-time slice `alexanderSymplecticPrimitive Φ t` of a `C^∞` map `Φ` is `C^∞`. -/
theorem contDiff_alexanderSymplecticPrimitive_apply (hΦ : ContDiff ℝ ∞ Φ) (t : ℝ) :
    ContDiff ℝ ∞ (alexanderSymplecticPrimitive Φ t) :=
  contDiff_uncurry_slice (contDiff_alexanderSymplecticPrimitive hΦ) t

/-- Closedness (symmetry of the spatial derivative) of `alexanderVelocityOneForm Φ t` for a `C^∞`
symplectic map `Φ`, via Schwarz symmetry of `D²_z Φ₀` and time-differentiation of
`Φ₀(s, ·)^* ω₀ = ω₀`. -/
private lemma fderiv_alexanderVelocityOneForm_symm (hΦ : ContDiff ℝ ∞ Φ)
    (hΦ_symp : IsSymplecticMap Φ) (t : ℝ) (w u v : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    fderiv ℝ (alexanderVelocityOneForm Φ t) w u v =
      fderiv ℝ (alexanderVelocityOneForm Φ t) w v u := by
  set F := Function.uncurry (alexanderSymplecticRescaling Φ)
  have hF : ContDiff ℝ ∞ F := contDiff_alexanderSymplecticRescaling hΦ
  set V : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin n ⊕ Fin n) := timeFDeriv F t
  have hV_diff : DifferentiableAt ℝ V w :=
    (hF.contDiffAt.of_le (by simp)).differentiableAt_timeFDeriv
  have hΦ₀_smooth := contDiff_alexanderSymplecticRescaling_apply hΦ t
  have hD_diff := (hΦ₀_smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp) w
  let B := (canonicalSymplecticForm n).toBilinForm.toContinuousBilinearMap
  have hα_diff :=
    (contDiff_uncurry_slice (contDiff_alexanderVelocityOneForm hΦ) t).differentiable (by simp) w
  have hexpand : ∀ a b : EuclideanSpace ℝ (Fin k ⊕ Fin k),
      fderiv ℝ (alexanderVelocityOneForm Φ t) w a b =
        canonicalSymplecticForm n (fderiv ℝ V w a) (fderiv ℝ (alexanderSymplecticRescaling Φ t) w b)
          + canonicalSymplecticForm n (V w)
              (fderiv ℝ (fderiv ℝ (alexanderSymplecticRescaling Φ t)) w a b) := fun a b ↦ by
    have hlhs := (ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp w hα_diff.hasFDerivAt
    have hrhs := B.hasFDerivAt_of_bilinear hV_diff.hasFDerivAt
      ((ContinuousLinearMap.apply ℝ _ b).hasFDerivAt.comp w hD_diff.hasFDerivAt)
    have hfun : (fun y ↦ B (V y)
        (((ContinuousLinearMap.apply ℝ _ b) ∘ fderiv ℝ (alexanderSymplecticRescaling Φ t)) y)) =
        fun y ↦ alexanderVelocityOneForm Φ t y b := by
      funext y
      rw [Function.comp_apply, ContinuousLinearMap.apply_apply, alexanderVelocityOneForm_apply,
        deriv_alexanderSymplecticRescaling_eq_timeFDeriv hΦ t y]; rfl
    rw [hfun] at hrhs
    have heq := congrArg (fun L : _ →L[ℝ] ℝ ↦ L a) (hlhs.unique hrhs)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, add_apply,
      ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
      ContinuousLinearMap.compL_apply, Function.comp_apply,
      LinearMap.toContinuousBilinearMap_apply, B] at heq
    linarith
  rw [hexpand u v, hexpand v u, hΦ₀_smooth.contDiffAt.isSymmSndFDerivAt (by simp) u v]
  have hp : HasDerivAt (fun s ↦ spatialFDeriv (𝕜 := ℝ) F w s u) (fderiv ℝ V w u) t :=
    ((hasDerivAt_spatialFDeriv (hF.contDiffAt.of_le (by simp))).clm_apply
      (hasDerivAt_const t u)).congr_deriv (by rw [map_zero, add_zero])
  have hq : HasDerivAt (fun s ↦ spatialFDeriv (𝕜 := ℝ) F w s v) (fderiv ℝ V w v) t :=
    ((hasDerivAt_spatialFDeriv (hF.contDiffAt.of_le (by simp))).clm_apply
      (hasDerivAt_const t v)).congr_deriv (by rw [map_zero, add_zero])
  have hpair := (canonicalSymplecticForm n).hasDerivAt_apply_comp hp hq
  have hconst_pull : (fun s ↦ canonicalSymplecticForm n (spatialFDeriv (𝕜 := ℝ) F w s u)
      (spatialFDeriv (𝕜 := ℝ) F w s v)) = fun _ ↦ canonicalSymplecticForm k u v := by
    funext s
    have hslice : spatialFDeriv (𝕜 := ℝ) F w s = fderiv ℝ (alexanderSymplecticRescaling Φ s) w :=
      (fderiv_timeSlice (hF.differentiable (by simp) (s, w))).symm
    rw [hslice]
    have hsymp_s := isSymplecticMap_alexanderSymplecticRescaling (hΦ.of_le (by simp)) hΦ_symp s
    exact (isSymplecticMap_iff_forall_canonicalSymplecticForm_fderiv
      hsymp_s.differentiable).mp hsymp_s w u v
  rw [hconst_pull] at hpair
  have hzero := hpair.unique (hasDerivAt_const t (canonicalSymplecticForm k u v))
  have hslice_t : spatialFDeriv (𝕜 := ℝ) F w t = fderiv ℝ (alexanderSymplecticRescaling Φ t) w :=
    (fderiv_timeSlice (hF.differentiable (by simp) (t, w))).symm
  rw [hslice_t] at hzero
  linarith [(canonicalSymplecticForm n).neg_eq
    (fderiv ℝ V w v) (fderiv ℝ (alexanderSymplecticRescaling Φ t) w u)]

/-- Spatial exactness identity `d_z g(t, z)(v) = ω₀(∂_t Φ₀(t, z), D_z Φ₀(t, z)(v))` for the radial
Poincaré primitive `alexanderSymplecticPrimitive Φ` of a `C^∞` symplectic map `Φ`. -/
theorem fderiv_alexanderSymplecticPrimitive (hΦ : ContDiff ℝ ∞ Φ) (hΦ_symp : IsSymplecticMap Φ)
    (t : ℝ) (z v : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    fderiv ℝ (alexanderSymplecticPrimitive Φ t) z v =
      canonicalSymplecticForm n (deriv (fun s ↦ alexanderSymplecticRescaling Φ s z) t)
        (fderiv ℝ (alexanderSymplecticRescaling Φ t) z v) := by
  have hβ_smooth := contDiff_uncurry_slice (contDiff_alexanderVelocityOneForm hΦ) t
  have hg_diff := (contDiff_alexanderSymplecticPrimitive_apply hΦ t).differentiable (by simp) z
  have hline : HasDerivAt (fun r : ℝ ↦ z + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hlhs := hg_diff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  let G : ℝ × ℝ → ℝ := fun q ↦ alexanderVelocityOneForm Φ t (q.2 • (z + q.1 • v)) (z + q.1 • v)
  have hG_smooth : ContDiff ℝ ∞ G :=
    (hβ_smooth.comp (contDiff_snd.smul (contDiff_const.add (contDiff_fst.smul contDiff_const))))
      |>.clm_apply (contDiff_const.add (contDiff_fst.smul contDiff_const))
  have hparam := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ
    (hG_smooth.of_le (by simp)).contDiffOn (x₀ := (0 : ℝ)) (a := 0) (b := 1)
    (fun _ _ ↦ Set.mem_univ _)).2
  have hG_eq : (fun r : ℝ ↦ ∫ τ in (0 : ℝ)..1, G (r, τ)) =
      fun r : ℝ ↦ alexanderSymplecticPrimitive Φ t (z + r • v) := by
    funext r; simp only [G, alexanderSymplecticPrimitive_def, alexanderVelocityOneForm_apply]
  rw [hG_eq] at hparam; rw [hlhs.unique hparam]
  have hpart : ∀ τ : ℝ, fderiv ℝ G (0, τ) (1, 0) =
      1 * alexanderVelocityOneForm Φ t (τ • z) v +
        τ * fderiv ℝ (alexanderVelocityOneForm Φ t) (τ • z) z v := fun τ ↦ by
    have hslice := (hasDerivAt_parameterCurve
      (hG_smooth.differentiable (by simp) (0, τ))).congr_deriv (timeFDeriv_apply G 0 τ)
    have hβ_deriv := (hβ_smooth.differentiable (by simp) (τ • z)).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) (hline.const_smul τ) (by simp)
    have hprod : HasDerivAt
        (fun r : ℝ ↦ alexanderVelocityOneForm Φ t (τ • (z + r • v)) (z + r • v))
        (fderiv ℝ (alexanderVelocityOneForm Φ t) (τ • z) (τ • v) z +
          alexanderVelocityOneForm Φ t (τ • z) v) 0 :=
      (hβ_deriv.clm_apply hline).congr_deriv (by simp)
    rw [hslice.unique hprod, map_smul, smul_apply, smul_eq_mul,
      fderiv_alexanderVelocityOneForm_symm hΦ hΦ_symp t (τ • z) v z]; ring
  have hτ_deriv : ∀ τ : ℝ,
      HasDerivAt (fun s : ℝ ↦ s * alexanderVelocityOneForm Φ t (s • z) v)
        (1 * alexanderVelocityOneForm Φ t (τ • z) v +
          τ * fderiv ℝ (alexanderVelocityOneForm Φ t) (τ • z) z v) τ := fun τ ↦
    ((hasDerivAt_id τ).mul
      (hasDerivAt_clm_comp_smul (hβ_smooth.differentiable (by simp) (τ • z)))).congr_deriv rfl
  have hc1 : Continuous (fun τ : ℝ ↦ alexanderVelocityOneForm Φ t (τ • z) v) :=
    (hβ_smooth.continuous.comp (continuous_id.smul continuous_const)).clm_apply continuous_const
  have hc2 : Continuous (fun τ : ℝ ↦ fderiv ℝ (alexanderVelocityOneForm Φ t) (τ • z) z v) :=
    (((hβ_smooth.fderiv_right (m := ∞) (by simp)).continuous.comp
      (continuous_id.smul continuous_const)).clm_apply continuous_const).clm_apply continuous_const
  have hcont_rhs : Continuous (fun τ : ℝ ↦ 1 * alexanderVelocityOneForm Φ t (τ • z) v +
      τ * fderiv ℝ (alexanderVelocityOneForm Φ t) (τ • z) z v) := by fun_prop
  calc ∫ τ in (0 : ℝ)..1, fderiv ℝ G (0, τ) (1, 0)
      = ∫ τ in (0 : ℝ)..1, (1 * alexanderVelocityOneForm Φ t (τ • z) v +
          τ * fderiv ℝ (alexanderVelocityOneForm Φ t) (τ • z) z v) := by simp only [hpart]
    _ = 1 * alexanderVelocityOneForm Φ t ((1 : ℝ) • z) v -
          0 * alexanderVelocityOneForm Φ t ((0 : ℝ) • z) v :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hτ_deriv τ)
          (hcont_rhs.intervalIntegrable 0 1)
    _ = _ := by simp [alexanderVelocityOneForm_apply]

end AlexanderPrimitiveProps

/-! ### Smooth partition of unity and tubular local Hamiltonians -/

section TubularCharts

/-- Smooth compactly supported cutoff partition of unity equal to `1` on an open neighborhood of a
compact set `Γ` covered by compact sets `L i ⊆ W i`. -/
private lemma exists_contDiff_cutoff_partition_of_compact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Γ : Set E} (hΓ : IsCompact Γ) {ι : Type*} (S : Finset ι)
    {L W : ι → Set E} (hL : ∀ i, IsCompact (L i)) (hW : ∀ i, IsOpen (W i))
    (hLW : ∀ i, L i ⊆ W i) (hcover : Γ ⊆ ⋃ i ∈ S, L i) :
    ∃ (θ : ι → E → ℝ) (V₀ : Set E), IsOpen V₀ ∧ Γ ⊆ V₀ ∧
      (∀ i, ContDiff ℝ ∞ (θ i) ∧ HasCompactSupport (θ i) ∧ tsupport (θ i) ⊆ W i) ∧
      ∀ y ∈ V₀, ∑ i ∈ S, θ i y = 1 := by
  choose ρ hρ_smooth hρ_range hρ_one hρ_cpt hρ_tsupp using fun i ↦
    (hL i).exists_contDiff_cutoff (hW i) (hLW i)
  have hρ_nonneg : ∀ i y, 0 ≤ ρ i y := fun i y ↦ (hρ_range i (Set.mem_range_self y)).1
  let sum_ρ : E → ℝ := fun y ↦ ∑ i ∈ S, ρ i y
  have hsum_smooth : ContDiff ℝ ∞ sum_ρ := ContDiff.sum fun i _ ↦ hρ_smooth i
  have hsum_nonneg : ∀ y, 0 ≤ sum_ρ y := fun y ↦ Finset.sum_nonneg fun i _ ↦ hρ_nonneg i y
  let U_pos : Set E := {y | 0 < sum_ρ y}
  have hU_open : IsOpen U_pos := isOpen_lt continuous_const hsum_smooth.continuous
  have hΓ_sub : Γ ⊆ U_pos := fun y hy ↦ by
    obtain ⟨i, hiS, hyL⟩ := Set.mem_iUnion₂.mp (hcover hy)
    have h1 : ρ i y = 1 := interior_subset (hρ_one i hyL)
    have hle : ρ i y ≤ sum_ρ y := Finset.single_le_sum (fun j _ ↦ hρ_nonneg j y) hiS
    change 0 < sum_ρ y; linarith
  obtain ⟨χ₀, hχ₀_smooth, hχ₀_range, hχ₀_one, _, hχ₀_tsupp⟩ :=
    hΓ.exists_contDiff_cutoff hU_open hΓ_sub
  let denom : E → ℝ := fun y ↦ (1 - χ₀ y) + sum_ρ y
  have hdenom_smooth : ContDiff ℝ ∞ denom := (contDiff_const.sub hχ₀_smooth).add hsum_smooth
  have hdenom_pos : ∀ y, 0 < denom y := fun y ↦ by
    have hχ_mem := hχ₀_range (Set.mem_range_self y)
    by_cases hy : y ∈ U_pos
    · change 0 < sum_ρ y at hy; change 0 < (1 - χ₀ y) + sum_ρ y; linarith [hχ_mem.2]
    · have hχ0 : χ₀ y = 0 := image_eq_zero_of_notMem_tsupport fun hts ↦ hy (hχ₀_tsupp hts)
      change 0 < (1 - χ₀ y) + sum_ρ y; linarith [hsum_nonneg y]
  let θ : ι → E → ℝ := fun i y ↦ χ₀ y * ρ i y / denom y
  refine ⟨θ, interior (χ₀ ⁻¹' {1}), isOpen_interior, hχ₀_one, fun i ↦ ⟨?_, ?_, ?_⟩, fun y hy ↦ ?_⟩
  · exact (hχ₀_smooth.mul (hρ_smooth i)).div hdenom_smooth fun y ↦ (hdenom_pos y).ne'
  · have heq : θ i = fun y ↦ ρ i y * (χ₀ y / denom y) := by funext y; ring
    rw [heq]; exact (hρ_cpt i).mul_right
  · refine (closure_mono ?_).trans (hρ_tsupp i)
    intro y hy hρ0; exact hy (by simp [θ, hρ0])
  · have hχ1 : χ₀ y = 1 := interior_subset hy
    have hdenom_eq : denom y = sum_ρ y := by simp [denom, hχ1]
    calc ∑ i ∈ S, θ i y
        = ∑ i ∈ S, ρ i y / sum_ρ y := Finset.sum_congr rfl fun i _ ↦ by simp [θ, hχ1, hdenom_eq]
      _ = sum_ρ y / sum_ρ y := (Finset.sum_div S (fun i ↦ ρ i y) (sum_ρ y)).symm
      _ = 1 := div_self (hdenom_eq ▸ (hdenom_pos y).ne')

private abbrev PhaseSpace (m : ℕ) := EuclideanSpace ℝ (Fin m ⊕ Fin m)

variable {k n : ℕ}

private noncomputable def alexanderTubeMap (Φ : PhaseSpace k → PhaseSpace n)
    (p : ℝ × PhaseSpace k) : ℝ × PhaseSpace n :=
  (p.1, alexanderSymplecticRescaling Φ p.1 p.2)

private lemma contDiff_alexanderTubeMap {Φ : PhaseSpace k → PhaseSpace n}
    (hΦ_smooth : ContDiff ℝ ∞ Φ) : ContDiff ℝ ∞ (alexanderTubeMap Φ) :=
  contDiff_fst.prodMk (contDiff_alexanderSymplecticRescaling hΦ_smooth)

private lemma injective_alexanderTubeMap {Φ : PhaseSpace k → PhaseSpace n}
    (hΦ : ContDiff ℝ 1 Φ) (hΦ_inj : Function.Injective Φ) (hΦ_symp : IsSymplecticMap Φ) :
    Function.Injective (alexanderTubeMap Φ) := by
  rintro ⟨t₁, z₁⟩ ⟨t₂, z₂⟩ h
  obtain rfl : t₁ = t₂ := congrArg Prod.fst h
  exact Prod.ext rfl
    (injective_alexanderSymplecticRescaling hΦ hΦ_inj hΦ_symp t₁ (congrArg Prod.snd h))

private noncomputable def alexanderNormalSubmodule (Φ : PhaseSpace k → PhaseSpace n)
    (p₀ : ℝ × PhaseSpace k) : Submodule ℝ (PhaseSpace n) :=
  (canonicalSymplecticForm n).orthogonal
    (LinearMap.range (fderiv ℝ (alexanderSymplecticRescaling Φ p₀.1) p₀.2).toLinearMap)

/-- Inverse-function-theorem normal chart around `(p₀, 0)` for `((t, z), ν) ↦ (t, Φ₀ t z + ν)`. -/
private lemma exists_tubular_normal_chart {Φ : PhaseSpace k → PhaseSpace n}
    (hΦ_smooth : ContDiff ℝ ∞ Φ) (hΦ_symp : IsSymplecticMap Φ) (p₀ : ℝ × PhaseSpace k) :
    ∃ Θ : OpenPartialHomeomorph
        ((ℝ × PhaseSpace k) × alexanderNormalSubmodule Φ p₀) (ℝ × PhaseSpace n),
      (∀ q, Θ q = (q.1.1, alexanderSymplecticRescaling Φ q.1.1 q.1.2 + (q.2 : _))) ∧
      (p₀, (0 : alexanderNormalSubmodule Φ p₀)) ∈ Θ.source ∧
      alexanderTubeMap Φ p₀ ∈ Θ.target ∧ ContDiffOn ℝ ∞ Θ.symm Θ.target ∧
      ∀ p, (p, (0 : alexanderNormalSubmodule Φ p₀)) ∈ Θ.source → ∀ u : PhaseSpace n,
        ∃ (a : PhaseSpace k) (ν : alexanderNormalSubmodule Φ p₀),
          fderiv ℝ (alexanderSymplecticRescaling Φ p.1) p.2 a + (ν : _) = u := by
  have hΦ₁ : ContDiff ℝ 1 Φ := hΦ_smooth.of_le (by simp)
  have hF_smooth := contDiff_alexanderTubeMap hΦ_smooth
  let L : Submodule ℝ (PhaseSpace n) :=
    LinearMap.range (fderiv ℝ (alexanderSymplecticRescaling Φ p₀.1) p₀.2).toLinearMap
  have hSympL : (canonicalSymplecticForm n).IsSymplectic L := by
    rw [TauCeti.SymplecticForm.isSymplectic_iff_disjoint, Submodule.disjoint_def]
    intro v hv hvo; obtain ⟨a, rfl⟩ := LinearMap.mem_range.mp hv
    have ha0 : a = 0 := (canonicalSymplecticForm k).nondegenerate.2 a fun b ↦ by
      have hsymp_p₀ := isSymplecticMap_alexanderSymplecticRescaling hΦ₁ hΦ_symp p₀.1
      change canonicalSymplecticForm k b a = 0
      rw [← (isSymplecticMap_iff_forall_canonicalSymplecticForm_fderiv
        hsymp_p₀.differentiable).mp hsymp_p₀ p₀.2 b a]
      exact (TauCeti.SymplecticForm.mem_orthogonal_iff.mp hvo)
        (fderiv ℝ (alexanderSymplecticRescaling Φ p₀.1) p₀.2 b) ⟨b, rfl⟩
    simp [ha0]
  have hCompl : IsCompl L (alexanderNormalSubmodule Φ p₀) := hSympL.isCompl
  let N := alexanderNormalSubmodule Φ p₀
  let E_map : (ℝ × PhaseSpace k) × N → ℝ × PhaseSpace n :=
    fun q ↦ (q.1.1, alexanderSymplecticRescaling Φ q.1.1 q.1.2 + (q.2 : _))
  have hE_smooth : ContDiff ℝ ∞ E_map := contDiff_fst.fst.prodMk
    (((contDiff_alexanderSymplecticRescaling hΦ_smooth).comp contDiff_fst).add
      (N.subtypeL.contDiff.comp contDiff_snd))
  have hdE_apply : ∀ (p : ℝ × PhaseSpace k) (δt : ℝ) (δz : PhaseSpace k) (δν : N),
      fderiv ℝ E_map (p, 0) ((δt, δz), δν) = fderiv ℝ (alexanderTubeMap Φ) p (δt, 0) +
        (0, fderiv ℝ (alexanderSymplecticRescaling Φ p.1) p.2 δz + (δν : _)) := by
    intro p δt δz δν
    have hE_eq : E_map = fun q : (ℝ × PhaseSpace k) × N ↦
        alexanderTubeMap Φ q.1 + ((0 : ℝ), (q.2 : PhaseSpace n)) := by
      funext q; simp [E_map, alexanderTubeMap]
    have hdF := (hF_smooth.differentiable (by simp) p).hasFDerivAt
    have hdN := (hasFDerivAt_const (0 : ℝ) (p, (0 : N))).prodMk
      (N.subtypeL.hasFDerivAt.comp (p, 0) hasFDerivAt_snd)
    have hdE : HasFDerivAt E_map
        ((fderiv ℝ (alexanderTubeMap Φ) p).comp (ContinuousLinearMap.fst ℝ _ N) +
          ((0 : _ →L[ℝ] ℝ)).prod (N.subtypeL.comp (ContinuousLinearMap.snd ℝ _ N))) (p, 0) := by
      rw [hE_eq]; exact (hdF.comp (p, 0) hasFDerivAt_fst).add hdN
    have hslice : fderiv ℝ (alexanderTubeMap Φ) p (0, δz) =
        (0, fderiv ℝ (alexanderSymplecticRescaling Φ p.1) p.2 δz) := by
      have h1 := hdF.comp p.2 ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))
      have h2 : HasFDerivAt (alexanderTubeMap Φ ∘ fun z ↦ (p.1, z))
          ((0 : _ →L[ℝ] ℝ).prod (fderiv ℝ (alexanderSymplecticRescaling Φ p.1) p.2)) p.2 :=
        (hasFDerivAt_const p.1 p.2).prodMk
          ((contDiff_alexanderSymplecticRescaling_apply hΦ_smooth p.1).differentiable
            (by simp) p.2).hasFDerivAt
      exact congrArg (fun M : _ →L[ℝ] _ ↦ M δz) (h1.unique h2)
    rw [hdE.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.coe_snd',
      Submodule.subtypeL_apply]
    have hsplit : (δt, δz) = (δt, (0 : PhaseSpace k)) + (0, δz) := by simp
    rw [hsplit, map_add, hslice]; exact Prod.ext (by simp) (by simp [add_assoc])
  have hdF_fst : ∀ (p : ℝ × PhaseSpace k) (δt : ℝ),
      (fderiv ℝ (alexanderTubeMap Φ) p (δt, 0)).1 = δt := fun p δt ↦ by
    have h1 := (ContinuousLinearMap.fst ℝ ℝ (PhaseSpace n)).hasFDerivAt.comp p
      (hF_smooth.differentiable (by simp) p).hasFDerivAt
    exact congrArg (fun M : _ →L[ℝ] ℝ ↦ M (δt, 0)) (h1.unique hasFDerivAt_fst)
  have hdE_bij : Function.Bijective (fderiv ℝ E_map (p₀, 0)) := by
    refine ⟨(LinearMap.ker_eq_bot (f := (fderiv ℝ E_map (p₀, 0)).toLinearMap)).mp ?_, ?_⟩
    · rw [Submodule.eq_bot_iff]; rintro ⟨⟨δt, δz⟩, δν⟩ hker
      change fderiv ℝ E_map (p₀, 0) ((δt, δz), δν) = 0 at hker; rw [hdE_apply] at hker
      obtain rfl : δt = 0 := by simpa [hdF_fst] using congrArg Prod.fst hker
      simp only [Prod.mk_zero_zero, map_zero, zero_add, Prod.mk_eq_zero, true_and] at hker
      have hν_coe : (δν : PhaseSpace n) = 0 := neg_eq_zero.mp <|
        Submodule.disjoint_def.mp hCompl.disjoint _
          ⟨δz, by rw [eq_neg_iff_add_eq_zero]; exact hker⟩ (N.neg_mem δν.property)
      rw [hν_coe, add_zero] at hker
      have hsymp_p₀ := isSymplecticMap_alexanderSymplecticRescaling hΦ₁ hΦ_symp p₀.1
      have hδz : δz = 0 := injective_fderiv_of_isSymplecticMapAt
        (isSymplecticMap_iff.mp hsymp_p₀ p₀.2).2 (by simpa using hker)
      have hδν : δν = 0 := Subtype.ext hν_coe
      simp [hδz, hδν]
    · rintro ⟨τ, w⟩
      obtain ⟨u, v, huL, hvN, huv⟩ := Submodule.codisjoint_iff_exists_add_eq.mp hCompl.codisjoint
        (w - (fderiv ℝ (alexanderTubeMap Φ) p₀ (τ, 0)).2)
      obtain ⟨δz, rfl⟩ := LinearMap.mem_range.mp huL
      refine ⟨((τ, δz), ⟨v, hvN⟩), ?_⟩
      rw [hdE_apply]; refine Prod.ext (by simp [hdF_fst]) ?_
      dsimp only [Prod.snd_add, ContinuousLinearMap.coe_coe] at huv ⊢; rw [huv, add_sub_cancel]
  let e₀ := (LinearEquiv.ofBijective
    (fderiv ℝ E_map (p₀, 0)).toLinearMap hdE_bij).toContinuousLinearEquiv
  have he₀ : (e₀ : _ →L[ℝ] _) = fderiv ℝ E_map (p₀, 0) := ContinuousLinearMap.coeFn_injective rfl
  have hstrict : HasStrictFDerivAt E_map (e₀ : _ →L[ℝ] _) (p₀, 0) :=
    hE_smooth.contDiffAt.hasStrictFDerivAt
      (he₀ ▸ (hE_smooth.differentiable (by simp) (p₀, 0)).hasFDerivAt) (by simp)
  let Θ := hstrict.toOpenPartialHomeomorph E_map
  have hp₀_src : (p₀, (0 : N)) ∈ Θ.source := hstrict.mem_toOpenPartialHomeomorph_source
  refine ⟨Θ, fun _ ↦ rfl, hp₀_src, by simpa [Θ, E_map, alexanderTubeMap] using Θ.map_source hp₀_src,
    hstrict.contDiffOn_toOpenPartialHomeomorph_symm hE_smooth.contDiffOn, fun p hp_src u ↦ ?_⟩
  obtain ⟨e_p, he_p⟩ := hstrict.isInvertible_of_mem_toOpenPartialHomeomorph_source hp_src
    (hE_smooth.differentiable (by simp) (p, 0)).hasFDerivAt
  obtain ⟨⟨⟨δt, a⟩, ν⟩, hspan⟩ := e_p.surjective ((0 : ℝ), u)
  have hspan' : fderiv ℝ E_map (p, (0 : N)) ((δt, a), ν) = (0, u) := he_p ▸ hspan
  rw [hdE_apply] at hspan'
  obtain rfl : δt = 0 := by simpa [hdF_fst] using congrArg Prod.fst hspan'
  simp only [Prod.mk_zero_zero, map_zero, zero_add, Prod.mk.injEq, true_and] at hspan'
  exact ⟨a, ν, hspan'⟩

/-- Local smooth Hamiltonian `h_loc` on a shrunk tubular neighborhood `W'`. -/
private lemma exists_local_hamiltonian_chart {Φ : PhaseSpace k → PhaseSpace n}
    (hΦ_smooth : ContDiff ℝ ∞ Φ) (hΦ_inj : Function.Injective Φ) (hΦ_symp : IsSymplecticMap Φ)
    {K₀ : Set (ℝ × PhaseSpace k)} (hK₀ : IsCompact K₀) (p₀ : ℝ × PhaseSpace k) :
    ∃ (W' : Set (ℝ × PhaseSpace n)) (h_loc : ℝ × PhaseSpace n → ℝ),
      IsOpen W' ∧ alexanderTubeMap Φ p₀ ∈ W' ∧ ContDiffOn ℝ ∞ h_loc W' ∧
        ∀ p ∈ K₀, alexanderTubeMap Φ p ∈ W' →
          h_loc (alexanderTubeMap Φ p) = alexanderSymplecticPrimitive Φ p.1 p.2 ∧
          ∀ u : PhaseSpace n,
            fderiv ℝ (fun w ↦ h_loc (p.1, w)) (alexanderSymplecticRescaling Φ p.1 p.2) u =
              canonicalSymplecticForm n
                (deriv (fun s ↦ alexanderSymplecticRescaling Φ s p.2) p.1) u := by
  have hF_cont := (contDiff_alexanderTubeMap hΦ_smooth).continuous
  have hF_inj := injective_alexanderTubeMap (hΦ_smooth.of_le (by simp)) hΦ_inj hΦ_symp
  obtain ⟨Θ, hΘ_app, hp₀_src, hFp₀_tgt, hΘ_symm_smooth, hΘ_span⟩ :=
    exists_tubular_normal_chart hΦ_smooth hΦ_symp p₀
  let N := alexanderNormalSubmodule Φ p₀
  let U_tz : Set (ℝ × PhaseSpace k) := {p | (p, (0 : N)) ∈ Θ.source}
  have hU_tz_open : IsOpen U_tz := Θ.open_source.preimage (continuous_id.prodMk continuous_const)
  let C_bad : Set (ℝ × PhaseSpace n) := alexanderTubeMap Φ '' (K₀ \ U_tz)
  have hFp₀_not_bad : alexanderTubeMap Φ p₀ ∉ C_bad := fun ⟨p, hp, hp_eq⟩ ↦
    hp.2 (hF_inj hp_eq ▸ hp₀_src)
  let W' : Set (ℝ × PhaseSpace n) := Θ.target \ C_bad
  have hW'_open : IsOpen W' := Θ.open_target.sdiff ((hK₀.diff hU_tz_open).image hF_cont).isClosed
  let z_hat : ℝ × PhaseSpace n → PhaseSpace k := fun y ↦ (Θ.symm y).1.2
  let ν_hat : ℝ × PhaseSpace n → PhaseSpace n := fun y ↦ ((Θ.symm y).2 : _)
  let B := (canonicalSymplecticForm n).toBilinForm.toContinuousBilinearMap
  let h_loc : ℝ × PhaseSpace n → ℝ := fun y ↦ alexanderSymplecticPrimitive Φ y.1 (z_hat y) +
    B (deriv (fun s ↦ alexanderSymplecticRescaling Φ s (z_hat y)) y.1) (ν_hat y)
  have hh_loc_smooth : ContDiffOn ℝ ∞ h_loc W' := by
    have hsymm_W' : ContDiffOn ℝ ∞ Θ.symm W' := hΘ_symm_smooth.mono sdiff_subset
    have htz := contDiffOn_fst.prodMk ((contDiff_snd.comp contDiff_fst).comp_contDiffOn hsymm_W')
    exact ((contDiff_alexanderSymplecticPrimitive hΦ_smooth).comp_contDiffOn htz).add
      ((B.contDiff.comp_contDiffOn
        ((contDiff_deriv_alexanderSymplecticRescaling hΦ_smooth).comp_contDiffOn htz)).clm_apply
          ((N.subtypeL.contDiff.comp contDiff_snd).comp_contDiffOn hsymm_W'))
  refine ⟨W', h_loc, hW'_open, ⟨hFp₀_tgt, hFp₀_not_bad⟩, hh_loc_smooth, fun p hpK₀ hpW' ↦ ?_⟩
  have hp_src : (p, (0 : N)) ∈ Θ.source := by
    by_contra hnot; exact hpW'.2 ⟨p, ⟨hpK₀, hnot⟩, rfl⟩
  have hsymm_Fp : Θ.symm (alexanderTubeMap Φ p) = (p, (0 : N)) := by
    have hFp_eq : Θ (p, (0 : N)) = alexanderTubeMap Φ p := by simp [hΘ_app, alexanderTubeMap]
    rw [← hFp_eq, Θ.left_inv hp_src]
  refine ⟨by simp only [h_loc, z_hat, ν_hat, hsymm_Fp, Submodule.coe_zero, map_zero, add_zero]; rfl,
    fun u ↦ ?_⟩
  obtain ⟨a, ν, rfl⟩ := hΘ_span p hp_src u
  let γ : ℝ → PhaseSpace n := fun ε ↦ alexanderSymplecticRescaling Φ p.1 (p.2 + ε • a) + ε • (ν : _)
  have hlin : HasDerivAt (fun ε : ℝ ↦ p.2 + ε • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add p.2
  have hγ_deriv : HasDerivAt γ
      (fderiv ℝ (alexanderSymplecticRescaling Φ p.1) p.2 a + (ν : _)) 0 := by
    have h2 := ((contDiff_alexanderSymplecticRescaling_apply hΦ_smooth p.1).differentiable
      (by simp) p.2).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hlin (by simp)
    have h3 : HasDerivAt (fun ε : ℝ ↦ ε • (ν : PhaseSpace n)) (ν : _) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (ν : PhaseSpace n)
    exact h2.add h3
  have hh_slice_diff : DifferentiableAt ℝ (fun w ↦ h_loc (p.1, w))
      (alexanderSymplecticRescaling Φ p.1 p.2) :=
    ((hh_loc_smooth.contDiffAt (hW'_open.mem_nhds hpW')).comp
      (alexanderSymplecticRescaling Φ p.1 p.2)
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hlhs_deriv : HasDerivAt (fun ε : ℝ ↦ h_loc (p.1, γ ε))
      (fderiv ℝ (fun w ↦ h_loc (p.1, w)) (alexanderSymplecticRescaling Φ p.1 p.2)
        (fderiv ℝ (alexanderSymplecticRescaling Φ p.1) p.2 a + (ν : _))) 0 :=
    hh_slice_diff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ_deriv (by simp [γ])
  have hev : (fun ε : ℝ ↦ alexanderSymplecticPrimitive Φ p.1 (p.2 + ε • a) +
        ε * B (deriv (fun s ↦ alexanderSymplecticRescaling Φ s (p.2 + ε • a)) p.1) (ν : _))
      =ᶠ[𝓝 0] fun ε : ℝ ↦ h_loc (p.1, γ ε) := by
    let q_curve : ℝ → (ℝ × PhaseSpace k) × N := fun ε ↦ ((p.1, p.2 + ε • a), ε • ν)
    have hq_cont : Continuous q_curve :=
      (continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const))).prodMk
        (continuous_id.smul continuous_const)
    have hq0 : q_curve 0 = (p, (0 : N)) := by ext <;> simp [q_curve]
    filter_upwards [hq_cont.continuousAt (by rw [hq0]; exact Θ.open_source.mem_nhds hp_src)]
      with ε hε
    have hsymm_q : Θ.symm (p.1, γ ε) = q_curve ε := by
      have hΘq : Θ (q_curve ε) = (p.1, γ ε) := by simp [hΘ_app, q_curve, γ]
      rw [← hΘq, Θ.left_inv hε]
    simp only [h_loc, z_hat, ν_hat, hsymm_q, q_curve, Submodule.coe_smul_of_tower, map_smul,
      smul_eq_mul]
  have hg_d : HasDerivAt (fun ε : ℝ ↦ alexanderSymplecticPrimitive Φ p.1 (p.2 + ε • a))
      (fderiv ℝ (alexanderSymplecticPrimitive Φ p.1) p.2 a) 0 :=
    ((contDiff_alexanderSymplecticPrimitive_apply hΦ_smooth p.1).differentiable
      (by simp) p.2).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hlin (by simp)
  let φ_ν : ℝ → ℝ :=
    fun ε ↦ B (deriv (fun s ↦ alexanderSymplecticRescaling Φ s (p.2 + ε • a)) p.1) (ν : _)
  have hφ_smooth : ContDiff ℝ ∞ φ_ν :=
    (B.contDiff.comp ((contDiff_deriv_alexanderSymplecticRescaling hΦ_smooth).comp
      (contDiff_const.prodMk (contDiff_const.add (contDiff_id.smul contDiff_const))))).clm_apply
      contDiff_const
  have hφ_d : HasDerivAt (fun ε : ℝ ↦ ε * φ_ν ε)
      (B (deriv (fun s ↦ alexanderSymplecticRescaling Φ s p.2) p.1) (ν : _)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul
      (hφ_smooth.differentiable (by simp) 0).hasDerivAt).congr_deriv (by simp [φ_ν])
  rw [(hlhs_deriv.congr_of_eventuallyEq hev).unique (hg_d.add hφ_d),
    fderiv_alexanderSymplecticPrimitive hΦ_smooth hΦ_symp p.1 p.2 a]
  simp only [B, LinearMap.toContinuousBilinearMap_apply, map_add]

/-- Smooth partition-of-unity gluing of the local tubular Hamiltonians around the compact trajectory
tube `Γ = {(t, Φ₀(t, z)) : (t, z) ∈ [0, 1] × closedBall 0 R}`. -/
private lemma exists_compactSupport_hamiltonian_along_rescaling {Φ : PhaseSpace k → PhaseSpace n}
    (hΦ_smooth : ContDiff ℝ ∞ Φ) (hΦ_inj : Function.Injective Φ) (hΦ_symp : IsSymplecticMap Φ)
    (R : ℝ) :
    ∃ H : ℝ → PhaseSpace n → ℝ,
      ContDiff ℝ ∞ (Function.uncurry H) ∧ HasCompactSupport (Function.uncurry H) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Metric.closedBall (0 : PhaseSpace k) R, ∀ u : PhaseSpace n,
        fderiv ℝ (H t) (alexanderSymplecticRescaling Φ t z) u =
          canonicalSymplecticForm n (deriv (fun s ↦ alexanderSymplecticRescaling Φ s z) t) u := by
  let K_tube : Set (ℝ × PhaseSpace k) := Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall 0 R
  let K₀ : Set (ℝ × PhaseSpace k) := Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall 0 (R + 1)
  have hK₀_cpt : IsCompact K₀ := isCompact_Icc.prod (isCompact_closedBall 0 (R + 1))
  have hK_sub : K_tube ⊆ K₀ :=
    Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith))
  let Γ : Set (ℝ × PhaseSpace n) := alexanderTubeMap Φ '' K_tube
  have hΓ_cpt : IsCompact Γ := (isCompact_Icc.prod (isCompact_closedBall 0 R)).image
    (contDiff_alexanderTubeMap hΦ_smooth).continuous
  choose W' h_loc hW'_open hFp_mem hh_loc h_agree using
    fun p : ℝ × PhaseSpace k ↦ exists_local_hamiltonian_chart hΦ_smooth hΦ_inj hΦ_symp hK₀_cpt p
  have hex_rad : ∀ p, ∃ r > 0, Metric.closedBall (alexanderTubeMap Φ p) r ⊆ W' p := fun p ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hW'_open p) (alexanderTubeMap Φ p) (hFp_mem p)
    exact ⟨ε / 2, half_pos hε, (closedBall_subset_ball (half_lt_self hε)).trans hball⟩
  choose rad hrad_pos hrad_sub using hex_rad
  obtain ⟨t_sub, _, ht_fin, ht_cover⟩ := hΓ_cpt.elim_finite_subcover_image
    (fun p _ ↦ Metric.isOpen_ball) (by
      rintro _ ⟨p, hp, rfl⟩; exact Set.mem_biUnion hp (Metric.mem_ball_self (hrad_pos p)))
  let S : Finset (ℝ × PhaseSpace k) := ht_fin.toFinset
  have hS_cover : Γ ⊆ ⋃ p ∈ S, Metric.closedBall (alexanderTubeMap Φ p) (rad p) := fun y hy ↦ by
    obtain ⟨p, hp_sub, hy_ball⟩ := Set.mem_iUnion₂.mp (ht_cover hy)
    exact Set.mem_iUnion₂.mpr ⟨p, ht_fin.mem_toFinset.mpr hp_sub,
      Metric.ball_subset_closedBall hy_ball⟩
  obtain ⟨θ, V₀, hV₀_open, hΓ_V₀, hθ_props, hθ_sum_one⟩ :=
    exists_contDiff_cutoff_partition_of_compact hΓ_cpt S
      (fun p ↦ isCompact_closedBall (alexanderTubeMap Φ p) (rad p)) hW'_open hrad_sub hS_cover
  let H_piece : (ℝ × PhaseSpace k) → (ℝ × PhaseSpace n) → ℝ := fun p y ↦ θ p y • h_loc p y
  have hH_piece_smooth : ∀ p, ContDiff ℝ ∞ (H_piece p) := fun p ↦
    (hh_loc p).contDiff_smul_of_tsupport_subset (hW'_open p) (hθ_props p).1.contDiffOn
      (hθ_props p).2.2
  let H : ℝ → PhaseSpace n → ℝ := fun t w ↦ ∑ p ∈ S, H_piece p (t, w)
  have hH_unc : Function.uncurry H = fun y ↦ ∑ p ∈ S, H_piece p y := by funext ⟨t, w⟩; rfl
  refine ⟨H, hH_unc ▸ ContDiff.sum fun p _ ↦ hH_piece_smooth p,
    by
      have hH_sum : Function.uncurry H = ∑ p ∈ S, H_piece p := by
        funext ⟨t, w⟩; simp [H, Finset.sum_apply]
      exact hH_sum ▸ HasCompactSupport.finset_sum fun p _ ↦ (hθ_props p).2.1.smul_right,
    fun t ht z hz u ↦ ?_⟩
  have htz_K₀ : (t, z) ∈ K₀ := hK_sub ⟨ht, hz⟩
  have hFtz_V₀ : alexanderTubeMap Φ (t, z) ∈ V₀ := hΓ_V₀ ⟨(t, z), ⟨ht, hz⟩, rfl⟩
  set w₀ : PhaseSpace n := alexanderSymplecticRescaling Φ t z with hw₀_def
  have hpiece_deriv : ∀ p ∈ S, fderiv ℝ (fun w ↦ H_piece p (t, w)) w₀ u =
      fderiv ℝ (fun w ↦ θ p (t, w)) w₀ u * alexanderSymplecticPrimitive Φ t z +
        θ p (t, w₀) *
          canonicalSymplecticForm n (deriv (fun s ↦ alexanderSymplecticRescaling Φ s z) t) u := by
    intro p _
    by_cases hmem : alexanderTubeMap Φ (t, z) ∈ W' p
    · have hdθ : DifferentiableAt ℝ (fun w ↦ θ p (t, w)) w₀ :=
        (contDiff_uncurry_slice (f := fun s w ↦ θ p (s, w)) (hθ_props p).1 t).differentiable
          (by simp) w₀
      have hdh : DifferentiableAt ℝ (fun w ↦ h_loc p (t, w)) w₀ :=
        (((hh_loc p).contDiffAt ((hW'_open p).mem_nhds hmem)).comp w₀
          (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
      have happ := congrArg (fun L : _ →L[ℝ] ℝ ↦ L u) (hdθ.hasFDerivAt.smul hdh.hasFDerivAt).fderiv
      obtain ⟨hval, hdf⟩ := h_agree p (t, z) htz_K₀ hmem
      have hdfu := hdf u
      dsimp only [alexanderTubeMap] at hval hdfu; rw [← hw₀_def] at hval hdfu
      change fderiv ℝ ((fun w ↦ θ p (t, w)) • fun w ↦ h_loc p (t, w)) w₀ u = _
      rw [happ]
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, hval,
        hdfu]
      ring
    · have hnot_ts : (t, w₀) ∉ tsupport (θ p) := fun hts ↦ hmem ((hθ_props p).2.2 hts)
      have hev_θ : (fun w ↦ θ p (t, w)) =ᶠ[𝓝 w₀] 0 :=
        (continuous_const.prodMk continuous_id).continuousAt.eventually
          (notMem_tsupport_iff_eventuallyEq.mp hnot_ts)
      have hev_H : (fun w ↦ H_piece p (t, w)) =ᶠ[𝓝 w₀] 0 :=
        hev_θ.mono fun w hw ↦ by change θ p (t, w) • h_loc p (t, w) = 0; simp [hw]
      rw [hev_H.fderiv_eq, hev_θ.fderiv_eq, image_eq_zero_of_notMem_tsupport hnot_ts]; simp
  have hsum_θ_one : (fun w ↦ ∑ p ∈ S, θ p (t, w)) =ᶠ[𝓝 w₀] fun _ ↦ (1 : ℝ) := by
    have hev_V₀ : ∀ᶠ w in 𝓝 w₀, (t, w) ∈ V₀ :=
      (continuous_const.prodMk continuous_id).continuousAt (hV₀_open.mem_nhds hFtz_V₀)
    exact hev_V₀.mono fun w hw ↦ hθ_sum_one (t, w) hw
  have hsum_θ_fderiv : fderiv ℝ (fun w ↦ ∑ p ∈ S, θ p (t, w)) w₀ u = 0 := by
    rw [hsum_θ_one.fderiv_eq]; simp
  have hd_pieces : ∀ p ∈ S, DifferentiableAt ℝ (fun w ↦ H_piece p (t, w)) w₀ := fun p _ ↦
    (contDiff_uncurry_slice (f := fun s w ↦ H_piece p (s, w)) (hH_piece_smooth p) t).differentiable
      (by simp) w₀
  have hd_θs : ∀ p ∈ S, DifferentiableAt ℝ (fun w ↦ θ p (t, w)) w₀ := fun p _ ↦
    (contDiff_uncurry_slice (f := fun s w ↦ θ p (s, w)) (hθ_props p).1 t).differentiable
      (by simp) w₀
  change fderiv ℝ (fun w ↦ ∑ p ∈ S, H_piece p (t, w)) w₀ u = _
  rw [fderiv_fun_sum hd_pieces, sum_apply,
    Finset.sum_congr rfl fun p hp ↦ hpiece_deriv p hp, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul, ← sum_apply, ← fderiv_fun_sum hd_θs,
    hsum_θ_fderiv, hθ_sum_one (t, w₀) hFtz_V₀, zero_mul, one_mul, zero_add]

end TubularCharts

/-! ### Global compact-support Hamiltonian isotopy extension -/

section IsotopyExtension

variable {k n : ℕ}

private lemma apply_fderiv_timeDependentFlow_hamiltonianVectorField
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (ω₀ : TauCeti.SymplecticForm V) {H : ℝ → V → ℝ} {K : ℝ≥0}
    (hv : LipschitzWith K
      (TauCeti.timeDependentSuspension (fun t y ↦ ω₀.hamiltonianVectorField (H t) y)))
    (hV : ContDiff ℝ 1 (fun p : ℝ × V ↦ ω₀.hamiltonianVectorField (H p.1) p.2))
    (hH2 : ∀ t, ContDiff ℝ 2 (H t)) (s t : ℝ) (z u v : V) :
    ω₀ (fderiv ℝ (TauCeti.timeDependentFlow
          (fun r y ↦ ω₀.hamiltonianVectorField (H r) y) hv s t) z u)
      (fderiv ℝ (TauCeti.timeDependentFlow
          (fun r y ↦ ω₀.hamiltonianVectorField (H r) y) hv s t) z v) =
      ω₀ u v := by
  let X := fun r y ↦ ω₀.hamiltonianVectorField (H r) y
  let g : ℝ → ℝ := fun r ↦
    ω₀ (fderiv ℝ (TauCeti.timeDependentFlow X hv s r) z u)
      (fderiv ℝ (TauCeti.timeDependentFlow X hv s r) z v)
  have hg_deriv : ∀ r : ℝ, HasDerivAt g 0 r := fun r ↦ by
    have hD := TauCeti.hasDerivAt_fderiv_timeDependentFlow hv hV s r z
    have hu : HasDerivAt (fun τ ↦ fderiv ℝ (TauCeti.timeDependentFlow X hv s τ) z u)
        (fderiv ℝ (X r) (TauCeti.timeDependentFlow X hv s r z)
          (fderiv ℝ (TauCeti.timeDependentFlow X hv s r) z u)) r :=
      (hD.clm_apply (hasDerivAt_const r u)).congr_deriv (by simp [X])
    have hv' : HasDerivAt (fun τ ↦ fderiv ℝ (TauCeti.timeDependentFlow X hv s τ) z v)
        (fderiv ℝ (X r) (TauCeti.timeDependentFlow X hv s r z)
          (fderiv ℝ (TauCeti.timeDependentFlow X hv s r) z v)) r :=
      (hD.clm_apply (hasDerivAt_const r v)).congr_deriv (by simp [X])
    exact (ω₀.hasDerivAt_apply_comp hu hv').congr_deriv
      (ω₀.apply_fderiv_hamiltonianVectorField_add (hH2 r).contDiffAt _ _)
  have hconst : g t = g s :=
    is_const_of_deriv_eq_zero (fun r ↦ (hg_deriv r).differentiableAt) (fun r ↦ (hg_deriv r).deriv)
      t s
  have hself : TauCeti.timeDependentFlow X hv s s = id :=
    funext (TauCeti.timeDependentFlow_self X hv s)
  simpa [g, hself] using hconst

/-- **Global compact-support Hamiltonian isotopy extension of symplectic embeddings**: for any
injective `C^∞` symplectic map
`Φ : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin n ⊕ Fin n)` and any compact subset
`Ω ⊆ EuclideanSpace ℝ (Fin k ⊕ Fin k)`, one has `k ≤ n`,
`euclidJacobian Φ 0 ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ`, and there exist `R_H > 0`, a
`C^∞` compactly supported time-dependent Hamiltonian `H` vanishing for `‖z‖ ≥ R_H`, and its smooth
bijective symplectic Hamiltonian flow `ψ` starting at `id` such that
`ψ 1 (Matrix.toEuclideanLin (euclidJacobian Φ 0) z) + Φ 0 = Φ z` for all `z ∈ Ω`. -/
theorem exists_compactSupport_hamiltonianFlow_comp_linear_eq_on_compact
    {Φ : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hΦ_smooth : ContDiff ℝ ∞ Φ) (hΦ_inj : Function.Injective Φ) (hΦ_symp : IsSymplecticMap Φ)
    {Ω : Set (EuclideanSpace ℝ (Fin k ⊕ Fin k))} (hΩ : IsCompact Ω) :
    k ≤ n ∧ euclidJacobian Φ 0 ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ ∧
      ∃ (R_H : ℝ) (H : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ)
        (ψ : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)),
        0 < R_H ∧ ContDiff ℝ ∞ (Function.uncurry H) ∧ HasCompactSupport (Function.uncurry H) ∧
          (∀ t z, R_H ≤ ‖z‖ → H t z = 0) ∧ (∀ z, ψ 0 z = z) ∧
          (∀ t z,
            HasDerivAt (fun s ↦ ψ s z)
              ((canonicalSymplecticForm n).hamiltonianVectorField (H t) (ψ t z)) t) ∧
          (∀ t, IsSymplecticMap (ψ t) ∧ Function.Bijective (ψ t) ∧ ContDiff ℝ ∞ (ψ t)) ∧
          ∀ z ∈ Ω, ψ 1 (Matrix.toEuclideanLin (euclidJacobian Φ 0) z) + Φ 0 = Φ z := by
  have hSt : euclidJacobian Φ 0 ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ :=
    mem_symplecticStiefelSet_iff_poissonMatrix.mpr (isSymplecticMap_iff.mp hΦ_symp 0).2
  refine ⟨by simpa using Matrix.card_le_of_mem_symplecticStiefelSet hSt, hSt, ?_⟩
  let ω₀ := canonicalSymplecticForm n
  obtain ⟨R₀, hR₀⟩ := hΩ.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin k ⊕ Fin k))
  let R : ℝ := max 1 R₀
  have hΩ_sub : Ω ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k ⊕ Fin k)) R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_right 1 R₀))
  obtain ⟨H, hH_smooth, hH_cpt, hH_tube⟩ :=
    exists_compactSupport_hamiltonian_along_rescaling hΦ_smooth hΦ_inj hΦ_symp R
  obtain ⟨B_H, hB_H⟩ := (hH_cpt.isCompact.image continuous_snd).isBounded.subset_closedBall
    (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n))
  let R_H : ℝ := max 1 (B_H + 1)
  have hH_vanish : ∀ t (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)), R_H ≤ ‖z‖ → H t z = 0 :=
    fun t z hz ↦ by
      change Function.uncurry H (t, z) = 0
      refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
      have hz_mem := hB_H ⟨(t, z), hmem, rfl⟩
      rw [mem_closedBall_zero_iff] at hz_mem
      linarith [le_max_right 1 (B_H + 1)]
  let X_H : ℝ → PhaseSpace n → PhaseSpace n := fun t z ↦ ω₀.hamiltonianVectorField (H t) z
  let V_H : ℝ × PhaseSpace n → PhaseSpace n := fun p ↦ X_H p.1 p.2
  have hVH_eq : V_H = fun p ↦ ω₀.toBilinForm.toContinuousBilinearMap.inverse
      ((fderiv ℝ (Function.uncurry H) p).comp (ContinuousLinearMap.inr ℝ ℝ _)) := by
    funext ⟨t, x⟩
    rw [show V_H (t, x) = ω₀.hamiltonianVectorField (H t) x from rfl,
      ω₀.hamiltonianVectorField_def]
    exact congrArg _
      ((fderiv_timeSlice (hH_smooth.differentiable (by simp) (t, x))).trans
        (spatialFDeriv_def _ _ _))
  have hVH_smooth : ContDiff ℝ ∞ V_H := by
    rw [hVH_eq]
    exact ω₀.toBilinForm.toContinuousBilinearMap.inverse.contDiff.comp
      ((hH_smooth.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const)
  have hVH_cpt : HasCompactSupport V_H :=
    HasCompactSupport.of_support_subset_isCompact hH_cpt.isCompact fun ⟨t, x⟩ hp ↦
      by_contra fun hnot ↦ hp (ω₀.hamiltonianVectorField_eq_zero_of_notMem_tsupport_uncurry hnot)
  obtain ⟨K, hK⟩ := (hVH_smooth.of_le (by simp) :
    ContDiff ℝ 1 V_H).lipschitzWith_of_hasCompactSupport hVH_cpt one_ne_zero
  have hLip : LipschitzWith K (TauCeti.timeDependentSuspension X_H) :=
    TauCeti.lipschitzWith_timeDependentSuspension hK
  let ψ : ℝ → PhaseSpace n → PhaseSpace n := fun t z ↦ TauCeti.timeDependentFlow X_H hLip 0 t z
  have hψ_zero : ∀ z, ψ 0 z = z := fun z ↦ TauCeti.timeDependentFlow_self X_H hLip 0 z
  have hψ_deriv : ∀ t z, HasDerivAt (fun s ↦ ψ s z) (ω₀.hamiltonianVectorField (H t) (ψ t z)) t :=
    fun t z ↦ TauCeti.hasDerivAt_timeDependentFlow X_H hLip 0 t z
  have hψ_smooth : ∀ t, ContDiff ℝ ∞ (ψ t) := fun t ↦
    TauCeti.contDiff_timeDependentFlow_apply hLip (r := ⊤) hVH_smooth 0 t
  have hψ_symp : ∀ t, IsSymplecticMap (ψ t) := fun t ↦
    (isSymplecticMap_iff_forall_canonicalSymplecticForm_fderiv
      ((hψ_smooth t).differentiable (by simp))).mpr fun z u v ↦
        apply_fderiv_timeDependentFlow_hamiltonianVectorField ω₀ hLip (hVH_smooth.of_le (by simp))
          (fun r ↦ (contDiff_uncurry_slice hH_smooth r).of_le (by simp)) 0 t z u v
  refine ⟨R_H, H, ψ, lt_of_lt_of_le one_pos (le_max_left _ _), hH_smooth, hH_cpt, hH_vanish,
    hψ_zero, hψ_deriv,
    fun t ↦ ⟨hψ_symp t, TauCeti.bijective_timeDependentFlow X_H hLip 0 t, hψ_smooth t⟩,
    fun z hzΩ ↦ ?_⟩
  have hΦ₀_curve := contDiff_uncurry_left (contDiff_alexanderSymplecticRescaling hΦ_smooth) z
  have hΦ₀_ode : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ alexanderSymplecticRescaling Φ s z)
      (ω₀.hamiltonianVectorField (H t) (alexanderSymplecticRescaling Φ t z)) t := fun t ht ↦ by
    have hvel := (ω₀.eq_hamiltonianVectorField_iff (H t) (alexanderSymplecticRescaling Φ t z) _).mpr
      fun u ↦ (hH_tube t ht z (hΩ_sub hzΩ) u).symm
    rw [← hvel]; exact (hΦ₀_curve.differentiable (by simp) t).hasDerivAt
  have hv_lip : ∀ t : ℝ, LipschitzWith K (X_H t) :=
    TauCeti.lipschitzWith_of_lipschitzWith_timeDependentSuspension X_H hLip
  have hdist := dist_le_of_trajectories_ODE hv_lip
    (fun t _ ↦ (hψ_deriv t (alexanderSymplecticRescaling Φ 0 z)).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hψ_deriv t (alexanderSymplecticRescaling Φ 0 z)).hasDerivWithinAt)
    hΦ₀_curve.continuous.continuousOn
    (fun t ht ↦ (hΦ₀_ode t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (by rw [hψ_zero, dist_self]) 1 ⟨zero_le_one, le_rfl⟩
  rw [zero_mul] at hdist
  rw [toEuclideanLin_euclidJacobian_apply, ← alexanderSymplecticRescaling_zero,
    dist_le_zero.mp hdist, alexanderSymplecticRescaling_one (hΦ_smooth.of_le (by simp)) z,
    sub_add_cancel]

/-- Equidimensional (`k = n`) specialization of
`exists_compactSupport_hamiltonianFlow_comp_linear_eq_on_compact`: for any injective `C^∞`
symplectic map `Φ` on `EuclideanSpace ℝ (Fin n ⊕ Fin n)` and compact `Ω`, `euclidJacobian Φ 0`
belongs to `Matrix.symplecticGroup (Fin n) ℝ` and `Φ` agrees on `Ω` with
`ψ 1 ∘ DΦ(0) + Φ(0)` for a compactly supported `C^∞` time-dependent Hamiltonian flow `ψ`. -/
theorem exists_compactSupport_hamiltonianFlow_comp_symplecticGroup_eq_on_compact
    {Φ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hΦ_smooth : ContDiff ℝ ∞ Φ) (hΦ_inj : Function.Injective Φ) (hΦ_symp : IsSymplecticMap Φ)
    {Ω : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} (hΩ : IsCompact Ω) :
    euclidJacobian Φ 0 ∈ Matrix.symplecticGroup (Fin n) ℝ ∧
      ∃ (R_H : ℝ) (H : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ)
        (ψ : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)),
        0 < R_H ∧ ContDiff ℝ ∞ (Function.uncurry H) ∧ HasCompactSupport (Function.uncurry H) ∧
          (∀ t z, R_H ≤ ‖z‖ → H t z = 0) ∧ (∀ z, ψ 0 z = z) ∧
          (∀ t z,
            HasDerivAt (fun s ↦ ψ s z)
              ((canonicalSymplecticForm n).hamiltonianVectorField (H t) (ψ t z)) t) ∧
          (∀ t, IsSymplecticMap (ψ t) ∧ Function.Bijective (ψ t) ∧ ContDiff ℝ ∞ (ψ t)) ∧
          ∀ z ∈ Ω, ψ 1 (Matrix.toEuclideanLin (euclidJacobian Φ 0) z) + Φ 0 = Φ z := by
  obtain ⟨_, _, hflow⟩ :=
    exists_compactSupport_hamiltonianFlow_comp_linear_eq_on_compact hΦ_smooth hΦ_inj hΦ_symp hΩ
  exact ⟨mem_symplecticGroup_iff_poissonMatrix.mpr (isSymplecticMap_iff.mp hΦ_symp 0).2, hflow⟩

end IsotopyExtension

end Dynamics
