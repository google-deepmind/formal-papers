module

public import PaperLib.Geometry.Manifold.PoissonManifold.Symplectic
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.ContMDiffMap.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic

/-!
# Hamiltonian Flows, Conservation Laws, and Smooth Poisson Diffeomorphisms

Let `M` be a Hausdorff boundaryless `C^∞` real manifold modeled on a finite-dimensional real
normed space `E`, equipped with an algebraic Poisson bracket `B` (`LinearMap.IsPoissonBracket`) on
`C^∞⟮I, M; ℝ⟯`. All declarations in this module are proved under standard Lean axioms:

1. **Smoothness and global flow adapter**: `IsPoissonBracket.contMDiff_hamiltonianVectorField`
   records `C^∞` regularity of `hB.hamiltonianVectorField H`, packaging its complete flow into
   `hamiltonianFlowDiffeomorph` and `hamiltonianFlowMap` with group laws (`0`, `s + t`, `-t`).
2. **Time evolution and conservation laws**: Hamilton's equation along integral curves and global
   flows (`hasDerivAt_comp_isMIntegralCurve`, `hasDerivAt_comp_globalFlow`), energy conservation
   (`comp_hamiltonianFlowMap_self`), and Casimir invariance
   (`comp_hamiltonianFlowMap_of_mem_poissonCenter`).
3. **Hamiltonian flows are smooth Poisson maps**: every time-`t` map of a complete Hamiltonian
   vector field preserves `B` (`isPoissonSmoothMap_hamiltonianFlowMap`), inducing negative-field
   invariance, `mfderiv` pushforward of Hamiltonian vector fields, and `sharpAt` covariance.
4. **Euclidean witnesses and sharpness**: explicit `SO(3)` rotation flow of `x ↦ x 2` on
   `EuclideanSpace ℝ (Fin 3)` for `so3LiePoissonBracket` preserving `so3QuadraticCasimir`, and
   radial Euler scaling `x ↦ (2 : ℝ) • x` on `EuclideanSpace ℝ (Fin 2)` failing
   `IsPoissonSmoothMap` for `darbouxPoissonBracket`.

## Main declarations

- `LinearMap.IsPoissonBracket.contMDiff_hamiltonianVectorField`, `hamiltonianFlowDiffeomorph`,
  `hamiltonianFlowMap`, `hasDerivAt_comp_isMIntegralCurve`, `hasDerivAt_comp_globalFlow`,
  `comp_hamiltonianFlowMap_self`, `comp_hamiltonianFlowMap_of_mem_poissonCenter`.
- `LinearMap.IsPoissonBracket.hasDerivAt_mvfderiv_comp_hamiltonianFlowMap_zero`,
  `hasDerivAt_bracket_comp_hamiltonianFlowMap_zero`, `isPoissonSmoothMap_hamiltonianFlowMap`,
  `isPoissonSmoothMap_globalFlowDiffeomorph`, `isPoissonSmoothMap_neg_hamiltonianVectorField`,
  `mfderiv_hamiltonianFlowMap_hamiltonianVectorField`, `mfderiv_hamiltonianFlowMap_sharpAt`.
- `EuclideanSpace.so3AxisHamiltonian`, `so3ZRotation`, `isCompleteVectorField_so3AxisHamiltonian`,
  `hamiltonianFlowMap_so3AxisHamiltonian_pi_ne_id`, `planarScalingDiffeomorph`,
  `not_isPoissonSmoothMap_planarScalingDiffeomorph`.

## Source correspondence

- Jerrold E. Marsden and Tudor S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed.,
  Texts in Applied Mathematics 17, Springer, 1999, Section 10.3 (Theorem 10.3.1).

## References

* Christopher Eldred, François Gay-Balmaz, Sofiia Huraka, Vakhtang Putkaradze, *Lie-Poisson
  Neural Networks (LPNets): Data-Based Computing of Hamiltonian Systems with Symmetries*,
  arXiv:2308.15349 (2023) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace LinearMap
section HamiltonianFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}

/-! ### Smoothness of Hamiltonian vector fields and global flow adapters -/

/-- `hB.hamiltonianVectorField H` is `C^∞` as a map into `TangentBundle I M`. -/
theorem IsPoissonBracket.contMDiff_hamiltonianVectorField (hB : B.IsPoissonBracket)
    (H : C^∞⟮I, M; ℝ⟯) :
    ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, hB.hamiltonianVectorField H y⟩ : TangentBundle I M)) :=
  (hB.hamiltonianVectorField H).contMDiff

/-- `hB.hamiltonianVectorField H` is `C^n` into `TangentBundle I M` for every `n ≤ ∞`. -/
theorem IsPoissonBracket.contMDiff_hamiltonianVectorField_of_le (hB : B.IsPoissonBracket)
    (H : C^∞⟮I, M; ℝ⟯) {n : ℕ∞ω} (hn : n ≤ ∞) :
    ContMDiff I I.tangent n (fun y ↦ (⟨y, hB.hamiltonianVectorField H y⟩ : TangentBundle I M)) :=
  (hB.contMDiff_hamiltonianVectorField H).of_le hn

/-- Bundled `C^∞` time-`t` self-diffeomorphism of a complete Hamiltonian vector field `X_H`. -/
noncomputable def IsPoissonBracket.hamiltonianFlowDiffeomorph (hB : B.IsPoissonBracket)
    (H : C^∞⟮I, M; ℝ⟯) (hc : IsCompleteVectorField (hB.hamiltonianVectorField H)) (t : ℝ) :
    M ≃ₘ^∞⟮I, I⟯ M := globalFlowDiffeomorph hc (le_top : (1 : ℕ∞) ≤ ⊤)
  (hB.contMDiff_hamiltonianVectorField_of_le H (by simp)) t

/-- Definitional formula for `IsPoissonBracket.hamiltonianFlowDiffeomorph`. -/
theorem IsPoissonBracket.hamiltonianFlowDiffeomorph_def (hB : B.IsPoissonBracket) (H : C^∞⟮I, M; ℝ⟯)
    (hc : IsCompleteVectorField (hB.hamiltonianVectorField H)) (t : ℝ) :
    hB.hamiltonianFlowDiffeomorph H hc t = globalFlowDiffeomorph hc (le_top : (1 : ℕ∞) ≤ ⊤)
      (hB.contMDiff_hamiltonianVectorField_of_le H (by simp)) t := by rfl

/-- Pointwise evaluation of `hB.hamiltonianFlowDiffeomorph H hc t` via `TauCeti.globalFlow`. -/
theorem IsPoissonBracket.hamiltonianFlowDiffeomorph_apply (hB : B.IsPoissonBracket)
    (H : C^∞⟮I, M; ℝ⟯) (hc : IsCompleteVectorField (hB.hamiltonianVectorField H)) (t : ℝ) (x : M) :
    hB.hamiltonianFlowDiffeomorph H hc t x = globalFlow (hB.hamiltonianVectorField H)
      (hB.contMDiff_hamiltonianVectorField_of_le H (by simp)) hc t x :=
  globalFlowDiffeomorph_apply hc le_top (hB.contMDiff_hamiltonianVectorField_of_le H (by simp)) t x

/-- Pointwise evaluation of `(hB.hamiltonianFlowDiffeomorph H hc t).symm` as time `-t`. -/
theorem IsPoissonBracket.hamiltonianFlowDiffeomorph_symm_apply (hB : B.IsPoissonBracket)
    (H : C^∞⟮I, M; ℝ⟯) (hc : IsCompleteVectorField (hB.hamiltonianVectorField H)) (t : ℝ) (x : M) :
    (hB.hamiltonianFlowDiffeomorph H hc t).symm x = globalFlow (hB.hamiltonianVectorField H)
      (hB.contMDiff_hamiltonianVectorField_of_le H (by simp)) hc (-t) x :=
  globalFlowDiffeomorph_symm_apply hc le_top
    (hB.contMDiff_hamiltonianVectorField_of_le H (by simp)) t x

/-- At time `0`, `hB.hamiltonianFlowDiffeomorph H hc 0` is `Diffeomorph.refl I M ∞`. -/
@[simp, grind =] theorem IsPoissonBracket.hamiltonianFlowDiffeomorph_zero (hB : B.IsPoissonBracket)
    (H : C^∞⟮I, M; ℝ⟯) (hc : IsCompleteVectorField (hB.hamiltonianVectorField H)) :
    hB.hamiltonianFlowDiffeomorph H hc 0 = Diffeomorph.refl I M ∞ := by
  ext x; rw [hamiltonianFlowDiffeomorph_apply, Flow.map_zero_apply]; rfl

/-- Group law `φ_{s + t} = φ_t.trans φ_s` for `hB.hamiltonianFlowDiffeomorph`. -/
theorem IsPoissonBracket.hamiltonianFlowDiffeomorph_add (hB : B.IsPoissonBracket) (H : C^∞⟮I, M; ℝ⟯)
    (hc : IsCompleteVectorField (hB.hamiltonianVectorField H)) (s t : ℝ) :
    hB.hamiltonianFlowDiffeomorph H hc (s + t) =
      (hB.hamiltonianFlowDiffeomorph H hc t).trans (hB.hamiltonianFlowDiffeomorph H hc s) := by
  ext x; change hB.hamiltonianFlowDiffeomorph H hc (s + t) x =
    hB.hamiltonianFlowDiffeomorph H hc s (hB.hamiltonianFlowDiffeomorph H hc t x)
  rw [hamiltonianFlowDiffeomorph_apply, hamiltonianFlowDiffeomorph_apply,
    hamiltonianFlowDiffeomorph_apply, Flow.map_add]

/-- The inverse of `hB.hamiltonianFlowDiffeomorph H hc t` is time `-t`. -/
@[simp, grind =] theorem IsPoissonBracket.hamiltonianFlowDiffeomorph_symm (hB : B.IsPoissonBracket)
    (H : C^∞⟮I, M; ℝ⟯) (hc : IsCompleteVectorField (hB.hamiltonianVectorField H)) (t : ℝ) :
    (hB.hamiltonianFlowDiffeomorph H hc t).symm = hB.hamiltonianFlowDiffeomorph H hc (-t) := by
  ext x; rw [hamiltonianFlowDiffeomorph_symm_apply, hamiltonianFlowDiffeomorph_apply]

/-- Bundled smooth time-`t` map `C^∞⟮I, M; I, M⟯` of a complete Hamiltonian vector field `X_H`. -/
noncomputable def IsPoissonBracket.hamiltonianFlowMap (hB : B.IsPoissonBracket) (H : C^∞⟮I, M; ℝ⟯)
    (hc : IsCompleteVectorField (hB.hamiltonianVectorField H)) (t : ℝ) : C^∞⟮I, M; I, M⟯ :=
  hB.hamiltonianFlowDiffeomorph H hc t

/-- Definitional formula for `IsPoissonBracket.hamiltonianFlowMap`. -/
theorem IsPoissonBracket.hamiltonianFlowMap_def (hB : B.IsPoissonBracket) (H : C^∞⟮I, M; ℝ⟯)
    (hc : IsCompleteVectorField (hB.hamiltonianVectorField H)) (t : ℝ) :
    hB.hamiltonianFlowMap H hc t = (hB.hamiltonianFlowDiffeomorph H hc t : C^∞⟮I, M; I, M⟯) := by
  rfl

/-- Evaluating `hB.hamiltonianFlowMap H hc t` at `x` agrees with `hamiltonianFlowDiffeomorph`. -/
@[simp, grind =] theorem IsPoissonBracket.hamiltonianFlowMap_apply (hB : B.IsPoissonBracket)
    (H : C^∞⟮I, M; ℝ⟯) (hc : IsCompleteVectorField (hB.hamiltonianVectorField H)) (t : ℝ) (x : M) :
    hB.hamiltonianFlowMap H hc t x = hB.hamiltonianFlowDiffeomorph H hc t x := by rfl

/-- At time `0`, `hB.hamiltonianFlowMap H hc 0` is `ContMDiffMap.id`. -/
@[simp, grind =] theorem IsPoissonBracket.hamiltonianFlowMap_zero (hB : B.IsPoissonBracket)
    (H : C^∞⟮I, M; ℝ⟯) (hc : IsCompleteVectorField (hB.hamiltonianVectorField H)) :
    hB.hamiltonianFlowMap H hc 0 = ContMDiffMap.id := by
  ext x; rw [hamiltonianFlowMap_apply, hamiltonianFlowDiffeomorph_zero]; rfl

/-- Group law `φ (s + t) = (φ s).comp (φ t)` in `C^∞⟮I, M; I, M⟯` for Hamiltonian flows. -/
theorem IsPoissonBracket.hamiltonianFlowMap_add (hB : B.IsPoissonBracket) (H : C^∞⟮I, M; ℝ⟯)
    (hc : IsCompleteVectorField (hB.hamiltonianVectorField H)) (s t : ℝ) :
    hB.hamiltonianFlowMap H hc (s + t) =
      (hB.hamiltonianFlowMap H hc s).comp (hB.hamiltonianFlowMap H hc t) := by
  ext x; exact congrArg (· x) (hB.hamiltonianFlowDiffeomorph_add H hc s t)

/-- Left-inverse identity `(φ (-t)).comp (φ t) = ContMDiffMap.id` for `hamiltonianFlowMap`. -/
@[simp, grind =] theorem IsPoissonBracket.hamiltonianFlowMap_neg_comp (hB : B.IsPoissonBracket)
    (H : C^∞⟮I, M; ℝ⟯) (hc : IsCompleteVectorField (hB.hamiltonianVectorField H)) (t : ℝ) :
    (hB.hamiltonianFlowMap H hc (-t)).comp (hB.hamiltonianFlowMap H hc t) = ContMDiffMap.id := by
  rw [← hamiltonianFlowMap_add, neg_add_cancel, hamiltonianFlowMap_zero]

/-- Right-inverse identity `(φ t).comp (φ (-t)) = ContMDiffMap.id` for `hamiltonianFlowMap`. -/
@[simp, grind =] theorem IsPoissonBracket.hamiltonianFlowMap_comp_neg (hB : B.IsPoissonBracket)
    (H : C^∞⟮I, M; ℝ⟯) (hc : IsCompleteVectorField (hB.hamiltonianVectorField H)) (t : ℝ) :
    (hB.hamiltonianFlowMap H hc t).comp (hB.hamiltonianFlowMap H hc (-t)) = ContMDiffMap.id := by
  rw [← hamiltonianFlowMap_add, add_neg_cancel, hamiltonianFlowMap_zero]

/-- Each orbit `t ↦ hB.hamiltonianFlowMap H hc t x` is an integral curve of `X_H`. -/
theorem IsPoissonBracket.isMIntegralCurve_hamiltonianFlowMap (hB : B.IsPoissonBracket)
    (H : C^∞⟮I, M; ℝ⟯) (hc : IsCompleteVectorField (hB.hamiltonianVectorField H)) (x : M) :
    IsMIntegralCurve (fun t ↦ hB.hamiltonianFlowMap H hc t x) (hB.hamiltonianVectorField H) := by
  simpa only [hamiltonianFlowMap_apply, hamiltonianFlowDiffeomorph_apply] using
    isMIntegralCurve_globalFlow (hB.contMDiff_hamiltonianVectorField_of_le H (by simp)) hc x

/-- `(t, x) ↦ hB.hamiltonianFlowMap H hc t x` is jointly `C^∞` on `ℝ × M`. -/
theorem IsPoissonBracket.contMDiff_hamiltonianFlowMap_uncurry (hB : B.IsPoissonBracket)
    (H : C^∞⟮I, M; ℝ⟯) (hc : IsCompleteVectorField (hB.hamiltonianVectorField H)) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ hB.hamiltonianFlowMap H hc p.1 p.2) := by
  simpa only [hamiltonianFlowMap_apply, hamiltonianFlowDiffeomorph_apply] using
    contMDiff_globalFlow_uncurry hc (le_top : (1 : ℕ∞) ≤ ⊤)
      (hB.contMDiff_hamiltonianVectorField_of_le H (by simp))

/-! ### Time evolution of observables and conservation laws -/

/-- **Hamilton's equation along an integral curve**: `d/ds (g ∘ γ)(t) = B H g (γ t)`. -/
theorem IsPoissonBracket.hasDerivAt_comp_isMIntegralCurve (hB : B.IsPoissonBracket)
    (H g : C^∞⟮I, M; ℝ⟯) {γ : ℝ → M} (hγ : IsMIntegralCurve γ (hB.hamiltonianVectorField H))
    (t : ℝ) : HasDerivAt (fun s ↦ g (γ s)) (B H g (γ t)) t := by
  have hd := TauCeti.Manifold.hasDerivAt_comp_curve (g.contMDiff.mdifferentiableAt (by simp)) (hγ t)
  rwa [hB.mvfderiv_hamiltonianVectorField] at hd

/-- **Hamilton's equation along the global flow**: `d/ds g(φ_s x)|_t = B H g (φ_t x)`. -/
theorem IsPoissonBracket.hasDerivAt_comp_globalFlow (hB : B.IsPoissonBracket) (H : C^∞⟮I, M; ℝ⟯)
    (hc : IsCompleteVectorField (hB.hamiltonianVectorField H)) (g : C^∞⟮I, M; ℝ⟯) (t : ℝ) (x : M) :
    HasDerivAt (fun s ↦ g (hB.hamiltonianFlowMap H hc s x))
      (B H g (hB.hamiltonianFlowMap H hc t x)) t :=
  hB.hasDerivAt_comp_isMIntegralCurve H g (hB.isMIntegralCurve_hamiltonianFlowMap H hc x) t

/-- Any `f` satisfying `B H f = 0` is constant along every integral curve `γ` of `X_H`. -/
theorem IsPoissonBracket.apply_isMIntegralCurve_of_poissonBracket_eq_zero (hB : B.IsPoissonBracket)
    {H f : C^∞⟮I, M; ℝ⟯} (hf : B H f = 0) {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ (hB.hamiltonianVectorField H)) (t s : ℝ) : f (γ t) = f (γ s) := by
  have h0 : ∀ u : ℝ, HasDerivAt (fun r ↦ f (γ r)) 0 u := fun u ↦ by
    have hu := hB.hasDerivAt_comp_isMIntegralCurve H f hγ u
    rwa [hf, ContMDiffMap.coe_zero, Pi.zero_apply] at hu
  exact is_const_of_deriv_eq_zero (fun u ↦ (h0 u).differentiableAt) (fun u ↦ (h0 u).deriv) t s

/-- **Conservation of energy along an integral curve** of `hB.hamiltonianVectorField H`. -/
theorem IsPoissonBracket.apply_isMIntegralCurve_self (hB : B.IsPoissonBracket) (H : C^∞⟮I, M; ℝ⟯)
    {γ : ℝ → M} (hγ : IsMIntegralCurve γ (hB.hamiltonianVectorField H)) (t s : ℝ) :
    H (γ t) = H (γ s) :=
  hB.apply_isMIntegralCurve_of_poissonBracket_eq_zero (hB.apply_self H) hγ t s

/-- **Casimir conservation along an integral curve** of `hB.hamiltonianVectorField H`. -/
theorem IsPoissonBracket.apply_isMIntegralCurve_of_mem_poissonCenter (hB : B.IsPoissonBracket)
    (H : C^∞⟮I, M; ℝ⟯) {C : C^∞⟮I, M; ℝ⟯} (hC : C ∈ hB.poissonCenter) {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ (hB.hamiltonianVectorField H)) (t s : ℝ) : C (γ t) = C (γ s) := by
  refine hB.apply_isMIntegralCurve_of_poissonBracket_eq_zero ?_ hγ t s
  rw [hB.skew H C, hB.mem_poissonCenter_iff.mp hC H, neg_zero]

/-- Any `f : C^∞⟮I, M; ℝ⟯` satisfying `B H f = 0` is invariant under `hamiltonianFlowMap`. -/
theorem IsPoissonBracket.comp_hamiltonianFlowMap_of_poissonBracket_eq_zero (hB : B.IsPoissonBracket)
    {H f : C^∞⟮I, M; ℝ⟯} (hc : IsCompleteVectorField (hB.hamiltonianVectorField H))
    (hf : B H f = 0) (t : ℝ) : f.comp (hB.hamiltonianFlowMap H hc t) = f := by
  ext x; have h := hB.apply_isMIntegralCurve_of_poissonBracket_eq_zero hf
    (hB.isMIntegralCurve_hamiltonianFlowMap H hc x) t 0
  rwa [hamiltonianFlowMap_zero] at h

/-- **Conservation of energy**: `H` is invariant under its own Hamiltonian flow. -/
@[simp, grind =] theorem IsPoissonBracket.comp_hamiltonianFlowMap_self (hB : B.IsPoissonBracket)
    (H : C^∞⟮I, M; ℝ⟯) (hc : IsCompleteVectorField (hB.hamiltonianVectorField H)) (t : ℝ) :
    H.comp (hB.hamiltonianFlowMap H hc t) = H :=
  hB.comp_hamiltonianFlowMap_of_poissonBracket_eq_zero hc (hB.apply_self H) t

/-- Pointwise conservation of energy `H (φ_t x) = H x` along the global Hamiltonian flow. -/
@[grind =] theorem IsPoissonBracket.apply_hamiltonianFlowMap_self (hB : B.IsPoissonBracket)
    (H : C^∞⟮I, M; ℝ⟯) (hc : IsCompleteVectorField (hB.hamiltonianVectorField H)) (t : ℝ) (x : M) :
    H (hB.hamiltonianFlowMap H hc t x) = H x :=
  congrArg (· x) (hB.comp_hamiltonianFlowMap_self H hc t)

/-- **Conservation of Casimir functions** under any complete Hamiltonian flow. -/
theorem IsPoissonBracket.comp_hamiltonianFlowMap_of_mem_poissonCenter (hB : B.IsPoissonBracket)
    (H : C^∞⟮I, M; ℝ⟯) (hc : IsCompleteVectorField (hB.hamiltonianVectorField H))
    {C : C^∞⟮I, M; ℝ⟯} (hC : C ∈ hB.poissonCenter) (t : ℝ) :
    C.comp (hB.hamiltonianFlowMap H hc t) = C := by
  refine hB.comp_hamiltonianFlowMap_of_poissonBracket_eq_zero hc ?_ t
  rw [hB.skew H C, hB.mem_poissonCenter_iff.mp hC H, neg_zero]

/-- Pointwise Casimir conservation `C (φ_t x) = C x` along the global Hamiltonian flow. -/
theorem IsPoissonBracket.apply_hamiltonianFlowMap_of_mem_poissonCenter (hB : B.IsPoissonBracket)
    (H : C^∞⟮I, M; ℝ⟯) (hc : IsCompleteVectorField (hB.hamiltonianVectorField H))
    {C : C^∞⟮I, M; ℝ⟯} (hC : C ∈ hB.poissonCenter) (t : ℝ) (x : M) :
    C (hB.hamiltonianFlowMap H hc t x) = C x :=
  congrArg (· x) (hB.comp_hamiltonianFlowMap_of_mem_poissonCenter H hc hC t)

/-! ### Smooth Poisson diffeomorphisms -/

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M] in
private lemma comp_id_eq (k : C^∞⟮I, M; ℝ⟯) : k.comp ContMDiffMap.id = k := by ext; rfl

private lemma contMDiff_finset_sum {ι E_P G P : Type*} [NormedAddCommGroup E_P]
    [NormedSpace ℝ E_P] [TopologicalSpace G] {J : ModelWithCorners ℝ E_P G} [TopologicalSpace P]
    [ChartedSpace G P] (s : Finset ι) (f : ι → P → ℝ)
    (hf : ∀ i ∈ s, ContMDiff J 𝓘(ℝ, ℝ) ∞ (f i)) :
    ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun p ↦ ∑ i ∈ s, f i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contMDiff_const (c := (0 : ℝ)))
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]; change ContMDiff J 𝓘(ℝ, ℝ) ∞ (f a + fun p ↦ ∑ i ∈ s, f i p)
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contMDiffAt_bracket_comp_hamiltonianFlowMap (hB : B.IsPoissonBracket)
    (fH : C^∞⟮I, M; ℝ⟯) (hc : IsCompleteVectorField (hB.hamiltonianVectorField fH))
    (f g : C^∞⟮I, M; ℝ⟯) (x₀ : M) : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M ↦ B (f.comp (hB.hamiltonianFlowMap fH hc p.1))
        (g.comp (hB.hamiltonianFlowMap fH hc p.1)) p.2) (0, x₀) := by
  obtain ⟨F_chart, hF_chart⟩ := exists_contMDiffMap_eventuallyEq_extChartAt (I := I) x₀
  let b := Module.finBasis ℝ E
  let φ_coord (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
  let c (i : Fin (Module.finrank ℝ E)) : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun y ↦ φ_coord i (F_chart y), (φ_coord i).contMDiff.comp F_chart.contMDiff⟩
  let e := trivializationAt E (TangentSpace I) x₀
  obtain ⟨V, hV_smooth, hV_eq⟩ :=
    e.exists_contMDiff_eventuallyEq_localFrame (I := I) b le_rfl
      (mem_baseSet_trivializationAt _ _ x₀)
  have hslice (k : C^∞⟮I, M; ℝ⟯) (i : Fin (Module.finrank ℝ E)) :
      ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M ↦ mvfderiv I (k.comp (hB.hamiltonianFlowMap fH hc p.1)) p.2 (V i p.2)) := by
    let K : ℝ × M → ℝ := fun p ↦ k (hB.hamiltonianFlowMap fH hc p.1 p.2)
    have hK : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ K :=
      k.contMDiff.comp (hB.contMDiff_hamiltonianFlowMap_uncurry fH hc)
    have hW : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent ∞
        (fun p : ℝ × M ↦ (⟨p, ((0 : ℝ), V i p.2)⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) :=
      (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := I) (M' := M)).comp
        (((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)).comp
          contMDiff_fst).prodMk ((hV_smooth i).comp contMDiff_snd))
    have h_eq : (fun p : ℝ × M ↦
          mvfderiv I (k.comp (hB.hamiltonianFlowMap fH hc p.1)) p.2 (V i p.2)) =
        fun p : ℝ × M ↦ mvfderiv (𝓘(ℝ, ℝ).prod I) K p ((0 : ℝ), V i p.2) := by
      ext p; have hι : HasMFDerivAt I (𝓘(ℝ, ℝ).prod I) (fun y : M ↦ (p.1, y)) p.2
          ((0 : TangentSpace I p.2 →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) p.1).prod
            (ContinuousLinearMap.id ℝ (TangentSpace I p.2))) :=
        (hasMFDerivAt_const (I := I) (I' := 𝓘(ℝ, ℝ)) p.1 p.2).prodMk (hasMFDerivAt_id p.2)
      have hcomp := mvfderiv_comp_apply (f := fun y : M ↦ (p.1, y)) (g := K) p.2
        (hK.mdifferentiableAt (by simp)) hι.mdifferentiableAt (V i p.2)
      rwa [hι.mfderiv] at hcomp
    rw [h_eq]; exact hK.mvfderiv hW (by simp)
  have hsum : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M ↦ ∑ i, ∑ j,
      (mvfderiv I (f.comp (hB.hamiltonianFlowMap fH hc p.1)) p.2 (V i p.2) *
        mvfderiv I (g.comp (hB.hamiltonianFlowMap fH hc p.1)) p.2 (V j p.2)) * B (c i) (c j) p.2) :=
    contMDiff_finset_sum Finset.univ _ fun i _ ↦ contMDiff_finset_sum Finset.univ _ fun j _ ↦
      ((hslice f i).mul (hslice g j)).mul ((B (c i) (c j)).contMDiff.comp contMDiff_snd)
  refine (hsum.contMDiffAt (x := (0, x₀))).congr_of_eventuallyEq ?_
  have hU : ∀ᶠ y in 𝓝 x₀, ∀ k : C^∞⟮I, M; ℝ⟯,
      mvfderiv I k y = ∑ i, mvfderiv I k y (V i y) • mvfderiv I (c i) y := by
    filter_upwards [hF_chart.eventuallyEq_nhds,
      (chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀),
      e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ x₀),
      hV_eq] with y hFy hy hye hVy k
    ext w; rw [FunLike.coe_sum, Finset.sum_apply]
    have hFd : MDiffAt F_chart y := F_chart.contMDiff.mdifferentiable (by simp) y
    have hci (i : Fin (Module.finrank ℝ E)) (v : TangentSpace I y) :
        mvfderiv I (c i) y v = b.repr (e.continuousLinearMapAt ℝ y v) i := by
      have hci' : mvfderiv I (φ_coord i ∘ F_chart) y v =
          b.coord i (mvfderiv I (extChartAt I x₀) y v) := by
        rw [← hFy.mvfderiv_eq, mvfderiv_comp y (φ_coord i).mdifferentiableAt hFd,
          ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv, (φ_coord i).fderiv,
          ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
          ContinuousLinearEquiv.coe_coe, ← mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply]
      have ht := e.continuousLinearMapAt_apply_of_mem (R := ℝ) (b := y) hye v
      have ht' := ht; rw [TangentBundle.continuousLinearMapAt_trivializationAt hy] at ht'
      have htriv : e.continuousLinearMapAt ℝ y v = mvfderiv I (extChartAt I x₀) y v := by
        rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
        exact ht.trans ht'.symm
      rw [show (c i : M → ℝ) = φ_coord i ∘ F_chart from rfl, hci', ← htriv, b.coord_apply]
    conv_lhs => rw [b.eq_sum_repr_continuousLinearMapAt_smul_localFrame hye w, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_apply, map_smul, hci, congrArg (mvfderiv I k y) (hVy i), smul_eq_mul, smul_eq_mul,
      mul_comm]
  filter_upwards [continuousAt_snd.eventually hU] with p hp
  conv_lhs =>
    rw [← hB.bivectorAt_mvfderiv, hp (f.comp (hB.hamiltonianFlowMap fH hc p.1)),
      hp (g.comp (hB.hamiltonianFlowMap fH hc p.1))]
    simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul, smul_apply, smul_eq_mul,
      hB.bivectorAt_mvfderiv, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Infinitesimal pullback of exact differentials along a Hamiltonian flow**: at `s = 0`,
`d(f ∘ φ_s)_x` has velocity `d(B H f)_x` in `E →L[ℝ] ℝ`. -/
theorem IsPoissonBracket.hasDerivAt_mvfderiv_comp_hamiltonianFlowMap_zero (hB : B.IsPoissonBracket)
    (H : C^∞⟮I, M; ℝ⟯) (hc : IsCompleteVectorField (hB.hamiltonianVectorField H))
    (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    HasDerivAt (F := E →L[ℝ] ℝ) (fun s ↦ mvfderiv I (f.comp (hB.hamiltonianFlowMap H hc s)) x)
      (mvfderiv I (B H f) x) 0 := by
  let F : ℝ → M → ℝ := fun s y ↦ f (hB.hamiltonianFlowMap H hc s y)
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry F) :=
    f.contMDiff.comp (hB.contMDiff_hamiltonianFlowMap_uncurry H hc)
  let c : ℝ → E →L[ℝ] ℝ := fun s ↦ mvfderiv I (F s) x
  have hcd : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E →L[ℝ] ℝ) 1 c 0 :=
    TauCeti.Manifold.contMDiffAt_mvfderiv_of_contMDiffAt_uncurry hF.contMDiffAt (by simp)
  have hd : HasDerivAt c (_root_.deriv c 0) 0 :=
    ((contMDiffAt_iff_contDiffAt.mp hcd).differentiableAt one_ne_zero).hasDerivAt
  have hderiv_F : (fun y ↦ _root_.deriv (fun s ↦ F s y) 0) = ⇑(B H f) := by
    ext y; have hy := hB.hasDerivAt_comp_globalFlow H hc f 0 y
    rw [hamiltonianFlowMap_zero] at hy; exact hy.deriv
  refine hd.congr_deriv ?_; ext (v : E)
  have hv1 : HasDerivAt (fun s ↦ c s v) (_root_.deriv c 0 v) 0 := by
    simpa only [map_zero, add_zero] using hd.clm_apply (hasDerivAt_const 0 v)
  have hv2 : HasDerivAt (fun s ↦ c s v) ((mvfderiv I (B H f) x : E →L[ℝ] ℝ) v) 0 := by
    have hm := TauCeti.Manifold.hasDerivAt_mvfderiv_apply (F := F) (t := 0) (x := x)
      (hF.contMDiffAt.of_le (by simp)) v
    rwa [hderiv_F] at hm
  exact hv1.unique hv2

/-- **Infinitesimal Poisson derivation identity along a Hamiltonian flow**: at `s = 0`,
`B (f ∘ φ_s) (g ∘ φ_s) x` has derivative `B H (B f g) x`. -/
theorem IsPoissonBracket.hasDerivAt_bracket_comp_hamiltonianFlowMap_zero (hB : B.IsPoissonBracket)
    (H : C^∞⟮I, M; ℝ⟯) (hc : IsCompleteVectorField (hB.hamiltonianVectorField H))
    (f g : C^∞⟮I, M; ℝ⟯) (x : M) : HasDerivAt
      (fun s ↦ B (f.comp (hB.hamiltonianFlowMap H hc s))
        (g.comp (hB.hamiltonianFlowMap H hc s)) x) (B H (B f g) x) 0 := by
  let Bx : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ := hB.bivectorAt x
  have hdf := hB.hasDerivAt_mvfderiv_comp_hamiltonianFlowMap_zero H hc f x
  have hdg := hB.hasDerivAt_mvfderiv_comp_hamiltonianFlowMap_zero H hc g x
  have hbf : HasDerivAt (F := (E →L[ℝ] ℝ) →L[ℝ] ℝ)
      (fun s ↦ Bx (mvfderiv I (f.comp (hB.hamiltonianFlowMap H hc s)) x))
      (Bx (mvfderiv I (B H f) x)) 0 :=
    (ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) Bx).comp_hasDerivAt 0 hdf
  have hprod := hbf.clm_apply hdg
  change HasDerivAt (fun s ↦ hB.bivectorAt x (mvfderiv I (f.comp (hB.hamiltonianFlowMap H hc s)) x)
        (mvfderiv I (g.comp (hB.hamiltonianFlowMap H hc s)) x))
      (hB.bivectorAt x (mvfderiv I (B H f) x) (mvfderiv I (g.comp (hB.hamiltonianFlowMap H hc 0)) x)
        + hB.bivectorAt x (mvfderiv I (f.comp (hB.hamiltonianFlowMap H hc 0)) x)
          (mvfderiv I (B H g) x)) 0 at hprod
  simp only [hB.bivectorAt_mvfderiv, hamiltonianFlowMap_zero, comp_id_eq] at hprod
  refine hprod.congr_deriv ?_
  have hjac := congrArg (· x) (hB.leibniz_bracket H f g)
  rw [ContMDiffMap.coe_add, Pi.add_apply] at hjac; linarith

/-- **Smooth Poisson map theorem for Hamiltonian flows**: every time-`t` map of a complete
Hamiltonian vector field `X_H` is a smooth Poisson map `(M, B) → (M, B)`. -/
theorem IsPoissonBracket.isPoissonSmoothMap_hamiltonianFlowMap (hB : B.IsPoissonBracket)
    (H : C^∞⟮I, M; ℝ⟯) (hc : IsCompleteVectorField (hB.hamiltonianVectorField H)) (t : ℝ) :
    IsPoissonSmoothMap B B (hB.hamiltonianFlowMap H hc t) := by
  rw [isPoissonSmoothMap_iff]; intro f g; ext y
  let z₀ := hB.hamiltonianFlowMap H hc t y
  let u : ℝ → ℝ := fun r ↦ B (f.comp (hB.hamiltonianFlowMap H hc r))
    (g.comp (hB.hamiltonianFlowMap H hc r)) (hB.hamiltonianFlowMap H hc (-r) z₀)
  have hu_deriv : ∀ t₀ : ℝ, HasDerivAt u 0 t₀ := fun t₀ ↦ by
    let x := hB.hamiltonianFlowMap H hc (-t₀) z₀
    let f₁ := f.comp (hB.hamiltonianFlowMap H hc t₀)
    let g₁ := g.comp (hB.hamiltonianFlowMap H hc t₀)
    let F : ℝ → M → ℝ := fun s z ↦
      B (f₁.comp (hB.hamiltonianFlowMap H hc s)) (g₁.comp (hB.hamiltonianFlowMap H hc s)) z
    let γ : ℝ → M := fun s ↦ hB.hamiltonianFlowMap H hc (-s) x
    have hshift : (fun s ↦ u (t₀ + s)) = fun s ↦ F s (γ s) := by
      ext s
      have hf_add : f.comp (hB.hamiltonianFlowMap H hc (t₀ + s)) =
          f₁.comp (hB.hamiltonianFlowMap H hc s) := by rw [hB.hamiltonianFlowMap_add H hc t₀ s]; rfl
      have hg_add : g.comp (hB.hamiltonianFlowMap H hc (t₀ + s)) =
          g₁.comp (hB.hamiltonianFlowMap H hc s) := by rw [hB.hamiltonianFlowMap_add H hc t₀ s]; rfl
      have hx_neg : hB.hamiltonianFlowMap H hc (-(t₀ + s)) z₀ = γ s := by
        rw [show -(t₀ + s) = -s + -t₀ by ring, hB.hamiltonianFlowMap_add H hc (-s) (-t₀),
          ContMDiffMap.comp_apply]
      dsimp only [u, F]; rw [hf_add, hg_add, hx_neg]
    have hγ0 : γ 0 = x := by
      rw [show γ 0 = hB.hamiltonianFlowMap H hc (-0) x from rfl, neg_zero,
        hB.hamiltonianFlowMap_zero]; rfl
    have hF_γ0 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry F) ((0 : ℝ), γ 0) :=
      hγ0 ▸ contMDiffAt_bracket_comp_hamiltonianFlowMap hB H hc f₁ g₁ x
    have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
      (hB.contMDiff_hamiltonianFlowMap_uncurry H hc).comp (contMDiff_id.neg.prodMk contMDiff_const)
    have hγ_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0 := hγ_smooth.mdifferentiableAt (by simp)
    have hFγ_smooth : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun s ↦ F s (γ s)) 0 :=
      (hF_γ0.of_le (by simp)).comp 0 (contMDiffAt_id.prodMk (hγ_smooth.contMDiffAt.of_le (by simp)))
    have hFγ_hd : HasDerivAt (fun s ↦ F s (γ s)) (_root_.deriv (fun s ↦ F s (γ s)) 0) 0 :=
      ((contMDiffAt_iff_contDiffAt.mp hFγ_smooth).differentiableAt one_ne_zero).hasDerivAt
    have hF0 : F 0 = ⇑(B f₁ g₁) := by ext z; simp [F, comp_id_eq]
    have hvel := TauCeti.Manifold.curveVelocity_apply_curve (I' := 𝓘(ℝ, ℝ)) (f := F) (t := (0 : ℝ))
      (hF_γ0.mdifferentiableAt (by simp)) hγ_mdiff
    have hmap := TauCeti.Manifold.curveVelocityWithin_map (I := I) (J := 𝓘(ℝ, ℝ)) (f := F 0)
      (γ := γ) (s := Set.univ) (t := (0 : ℝ))
      (by rw [hF0]; exact (B f₁ g₁).contMDiff.mdifferentiableAt (by simp))
      (uniqueDiffOn_univ 0 (Set.mem_univ 0)) hγ_mdiff.mdifferentiableWithinAt
    rw [TauCeti.Manifold.curveVelocityWithin_univ, TauCeti.Manifold.curveVelocityWithin_univ]
      at hmap
    rw [← hmap, TauCeti.Manifold.curveVelocity_eq_deriv, TauCeti.Manifold.curveVelocity_eq_deriv,
      TauCeti.Manifold.curveVelocity_eq_deriv] at hvel
    have hvel' : _root_.deriv (fun s ↦ F s (γ s)) 0 =
        _root_.deriv (fun s ↦ F s (γ 0)) 0 + _root_.deriv (F 0 ∘ γ) 0 := hvel
    have hpos : HasDerivAt (fun s ↦ B f₁ g₁ (hB.hamiltonianFlowMap H hc s x))
        (B H (B f₁ g₁) x) (-(0 : ℝ)) := by
      rw [neg_zero]; have hp := hB.hasDerivAt_comp_globalFlow H hc (B f₁ g₁) 0 x
      rwa [hB.hamiltonianFlowMap_zero] at hp
    have hγ_d : HasDerivAt (⇑(B f₁ g₁) ∘ γ) (-B H (B f₁ g₁) x) 0 :=
      (hpos.comp (0 : ℝ) (hasDerivAt_neg' (0 : ℝ))).congr_deriv (by ring)
    rw [hγ0, (hB.hasDerivAt_bracket_comp_hamiltonianFlowMap_zero H hc f₁ g₁ x).deriv, hF0,
      hγ_d.deriv, add_neg_cancel] at hvel'
    have hzero : HasDerivAt (fun s ↦ u (t₀ + s)) 0 0 := by
      rw [hshift]; exact hFγ_hd.congr_deriv hvel'
    let sub_t₀ : ℝ → ℝ := fun r ↦ r - t₀
    have hsub : HasDerivAt sub_t₀ 1 t₀ := (hasDerivAt_id' t₀).sub_const t₀
    have hzero' : HasDerivAt (fun s ↦ u (t₀ + s)) 0 (sub_t₀ t₀) := by dsimp [sub_t₀]; rwa [sub_self]
    simpa only [Function.comp_def, sub_t₀, add_sub_cancel, zero_mul] using hzero'.comp t₀ hsub
  have hu_const : u t = u 0 := is_const_of_deriv_eq_zero (fun r ↦ (hu_deriv r).differentiableAt)
    (fun r ↦ (hu_deriv r).deriv) t 0
  have hz₀_inv : hB.hamiltonianFlowMap H hc (-t) z₀ = y :=
    congrArg (· y) (hB.hamiltonianFlowMap_neg_comp H hc t)
  dsimp only [u] at hu_const
  rw [hz₀_inv, neg_zero, hB.hamiltonianFlowMap_zero, comp_id_eq, comp_id_eq] at hu_const
  exact hu_const

/-- `globalFlowDiffeomorph` of a complete Hamiltonian vector field is a smooth Poisson map. -/
theorem IsPoissonBracket.isPoissonSmoothMap_globalFlowDiffeomorph (hB : B.IsPoissonBracket)
    (H : C^∞⟮I, M; ℝ⟯) (hc : IsCompleteVectorField (hB.hamiltonianVectorField H))
    (hv : ContMDiff I I.tangent (⊤ : ℕ∞)
      (fun y ↦ (⟨y, hB.hamiltonianVectorField H y⟩ : TangentBundle I M))) (t : ℝ) :
    IsPoissonSmoothMap B B (globalFlowDiffeomorph hc (le_top : (1 : ℕ∞) ≤ ⊤) hv t :
      C^∞⟮I, M; I, M⟯) := by
  have heq : (globalFlowDiffeomorph hc (le_top : (1 : ℕ∞) ≤ ⊤) hv t : C^∞⟮I, M; I, M⟯) =
      hB.hamiltonianFlowMap H hc t := by ext x; simp [hamiltonianFlowDiffeomorph_apply]
  rw [heq]; exact hB.isPoissonSmoothMap_hamiltonianFlowMap H hc t

/-- Bracket pullback `B (f ∘ φ_t) (g ∘ φ_t) = (B f g) ∘ φ_t` along a complete Hamiltonian flow. -/
@[simp, grind =] theorem IsPoissonBracket.poissonBracket_comp_hamiltonianFlowMap
    (hB : B.IsPoissonBracket) (H : C^∞⟮I, M; ℝ⟯)
    (hc : IsCompleteVectorField (hB.hamiltonianVectorField H)) (f g : C^∞⟮I, M; ℝ⟯) (t : ℝ) :
    B (f.comp (hB.hamiltonianFlowMap H hc t)) (g.comp (hB.hamiltonianFlowMap H hc t)) =
      (B f g).comp (hB.hamiltonianFlowMap H hc t) :=
  (isPoissonSmoothMap_iff B B (hB.hamiltonianFlowMap H hc t)).mp
    (hB.isPoissonSmoothMap_hamiltonianFlowMap H hc t) f g

/-- Completeness of `-hB.hamiltonianVectorField H` is equivalent to completeness of `X_{-H}`. -/
theorem IsPoissonBracket.isCompleteVectorField_neg_hamiltonianVectorField (hB : B.IsPoissonBracket)
    (H : C^∞⟮I, M; ℝ⟯) : IsCompleteVectorField (fun x ↦ -hB.hamiltonianVectorField H x) ↔
      IsCompleteVectorField (hB.hamiltonianVectorField (-H)) := by
  rw [show (fun x ↦ -hB.hamiltonianVectorField H x) = ⇑(hB.hamiltonianVectorField (-H)) by
    rw [map_neg]; rfl]

/-- The global flow of `-hB.hamiltonianVectorField H` is a smooth Poisson map (`-X_H = X_{-H}`). -/
theorem IsPoissonBracket.isPoissonSmoothMap_neg_hamiltonianVectorField (hB : B.IsPoissonBracket)
    (H : C^∞⟮I, M; ℝ⟯) (hc : IsCompleteVectorField (fun x ↦ -hB.hamiltonianVectorField H x))
    (hv : ContMDiff I I.tangent (⊤ : ℕ∞)
      (fun y ↦ (⟨y, -hB.hamiltonianVectorField H y⟩ : TangentBundle I M))) (t : ℝ) :
    IsPoissonSmoothMap B B (globalFlowDiffeomorph hc (le_top : (1 : ℕ∞) ≤ ⊤) hv t :
      C^∞⟮I, M; I, M⟯) := by
  have hneg : (fun x ↦ -hB.hamiltonianVectorField H x) = ⇑(hB.hamiltonianVectorField (-H)) := by
    rw [map_neg]; rfl
  have hc' : IsCompleteVectorField (hB.hamiltonianVectorField (-H)) := hneg ▸ hc
  have heq : (globalFlowDiffeomorph hc (le_top : (1 : ℕ∞) ≤ ⊤) hv t : C^∞⟮I, M; I, M⟯) =
      hB.hamiltonianFlowMap (-H) hc' t := by
    ext x; simp only [Diffeomorph.coe_coe, globalFlowDiffeomorph_apply, hamiltonianFlowMap_apply,
      hamiltonianFlowDiffeomorph_apply, globalFlow_apply]; congr 1
  rw [heq]; exact hB.isPoissonSmoothMap_hamiltonianFlowMap (-H) hc' t

/-- `(hB.hamiltonianFlowDiffeomorph H hc t).symm` is a smooth Poisson map. -/
theorem IsPoissonBracket.isPoissonSmoothMap_hamiltonianFlowDiffeomorph_symm
    (hB : B.IsPoissonBracket) (H : C^∞⟮I, M; ℝ⟯)
    (hc : IsCompleteVectorField (hB.hamiltonianVectorField H)) (t : ℝ) :
    IsPoissonSmoothMap B B ((hB.hamiltonianFlowDiffeomorph H hc t).symm : C^∞⟮I, M; I, M⟯) := by
  rw [hB.hamiltonianFlowDiffeomorph_symm]; exact hB.isPoissonSmoothMap_hamiltonianFlowMap H hc (-t)

/-- Differential pushforward `d(φ_t)_y (X_{f ∘ φ_t}(y)) = X_f(φ_t y)` along a Hamiltonian flow. -/
theorem IsPoissonBracket.mfderiv_hamiltonianFlowMap_hamiltonianVectorField (hB : B.IsPoissonBracket)
    (H : C^∞⟮I, M; ℝ⟯) (hc : IsCompleteVectorField (hB.hamiltonianVectorField H))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (y : M) :
    mfderiv I I (hB.hamiltonianFlowMap H hc t) y
      (hB.hamiltonianVectorField (f.comp (hB.hamiltonianFlowMap H hc t)) y) =
      hB.hamiltonianVectorField f (hB.hamiltonianFlowMap H hc t y) :=
  (hB.isPoissonSmoothMap_iff_mfderiv_hamiltonianVectorField hB
    (hB.hamiltonianFlowMap H hc t)).mp (hB.isPoissonSmoothMap_hamiltonianFlowMap H hc t) f y

/-- Covariance of `hB.sharpAt` under `mfderiv` of a complete Hamiltonian flow. -/
theorem IsPoissonBracket.mfderiv_hamiltonianFlowMap_sharpAt (hB : B.IsPoissonBracket)
    (H : C^∞⟮I, M; ℝ⟯) (hc : IsCompleteVectorField (hB.hamiltonianVectorField H)) (t : ℝ) (y : M)
    (α : TangentSpace I (hB.hamiltonianFlowMap H hc t y) →L[ℝ] ℝ) :
    mfderiv I I (hB.hamiltonianFlowMap H hc t) y
        (hB.sharpAt y (α.comp (mfderiv I I (hB.hamiltonianFlowMap H hc t) y))) =
      hB.sharpAt (hB.hamiltonianFlowMap H hc t y) α :=
  (hB.isPoissonSmoothMap_iff_sharpAt hB (hB.hamiltonianFlowMap H hc t)).mp
    (hB.isPoissonSmoothMap_hamiltonianFlowMap H hc t) y α

end HamiltonianFlow
end LinearMap

/-! ### Euclidean rotation witness on `𝔰𝔬(3)*` and radial scaling sharpness on `ℝ²` -/

namespace EuclideanSpace
section FlowWitnesses

/-- Linear `z`-axis coordinate Hamiltonian `H(x) = x 2` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def so3AxisHamiltonian :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ :=
  ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).smoothCoord 2

/-- Evaluating `so3AxisHamiltonian` at `x` returns `x 2`. -/
@[simp, grind =] theorem so3AxisHamiltonian_apply (x : EuclideanSpace ℝ (Fin 3)) :
    so3AxisHamiltonian x = x 2 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  change b.smoothCoord 2 x = x 2; rw [b.smoothCoord_apply, b.coord_apply]; simp [b]

/-- Explicit `SO(3)` rotation about the `x₂`-axis on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def so3ZRotation (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (x 0 * Real.cos t + x 1 * Real.sin t) • EuclideanSpace.basisFun (Fin 3) ℝ 0 +
    (-x 0 * Real.sin t + x 1 * Real.cos t) • EuclideanSpace.basisFun (Fin 3) ℝ 1 +
    x 2 • EuclideanSpace.basisFun (Fin 3) ℝ 2

private lemma so3AxisHamiltonian_vectorField_apply (x : EuclideanSpace ℝ (Fin 3)) :
    isPoissonBracket_so3LiePoissonBracket.hamiltonianVectorField so3AxisHamiltonian x =
      x 1 • EuclideanSpace.basisFun (Fin 3) ℝ 0 - x 0 • EuclideanSpace.basisFun (Fin 3) ℝ 1 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x :=
    x 1 • EuclideanSpace.basisFun (Fin 3) ℝ 0 - x 0 • EuclideanSpace.basisFun (Fin 3) ℝ 1
  change _ = v; apply tangentToPointDerivation_injective x
  ext (g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯)
  rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply,
    isPoissonBracket_so3LiePoissonBracket.mvfderiv_hamiltonianVectorField, mvfderiv_eq_fderiv_apply]
  change so3LiePoissonBracket so3AxisHamiltonian g x = fderiv ℝ g x
    (x 1 • EuclideanSpace.basisFun (Fin 3) ℝ 0 - x 0 • EuclideanSpace.basisFun (Fin 3) ℝ 1)
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hd : so3LiePoissonBracket so3AxisHamiltonian g =
      b.smoothCoord 1 * lineDerivation ℝ (b 0) g - b.smoothCoord 0 * lineDerivation ℝ (b 1) g := by
    have hb := b.lineDerivation_smoothCoord; rw [so3AxisHamiltonian, so3LiePoissonBracket_def]
    dsimp only; rw [show (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis = b from rfl,
      hb 0 2, hb 1 2, hb 2 2]
    simp only [↓reduceIte, Fin.isValue, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide]; ring
  rw [hd, ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, ContMDiffMap.coe_mul, Pi.sub_apply,
    Pi.mul_apply, Pi.mul_apply, lineDerivation_apply_apply, lineDerivation_apply_apply,
    b.smoothCoord_apply, b.smoothCoord_apply, b.coord_apply, b.coord_apply]; simp [b]

/-- `t ↦ so3ZRotation t x` is an integral curve of `X_{so3AxisHamiltonian}`. -/
theorem isMIntegralCurve_so3ZRotation (x : EuclideanSpace ℝ (Fin 3)) :
    IsMIntegralCurve (fun t ↦ so3ZRotation t x)
      (isPoissonBracket_so3LiePoissonBracket.hamiltonianVectorField so3AxisHamiltonian) := by
  intro t; let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hc0 : HasDerivAt (fun s ↦ x 0 * Real.cos s + x 1 * Real.sin s)
      (-x 0 * Real.sin t + x 1 * Real.cos t) t :=
    (((Real.hasDerivAt_cos t).const_mul (x 0)).fun_add
      ((Real.hasDerivAt_sin t).const_mul (x 1))).congr_deriv (by ring)
  have hc1 : HasDerivAt (fun s ↦ -x 0 * Real.sin s + x 1 * Real.cos s)
      (-(x 0 * Real.cos t + x 1 * Real.sin t)) t :=
    (((Real.hasDerivAt_sin t).const_mul (-x 0)).fun_add
      ((Real.hasDerivAt_cos t).const_mul (x 1))).congr_deriv (by ring)
  have hrot : HasDerivAt (fun s ↦ so3ZRotation s x) ((-x 0 * Real.sin t + x 1 * Real.cos t) • e 0 +
      (-(x 0 * Real.cos t + x 1 * Real.sin t)) • e 1 + (0 : ℝ) • e 2) t :=
    ((hc0.smul_const (e 0)).fun_add (hc1.smul_const (e 1))).fun_add
      ((hasDerivAt_const t (x 2)).smul_const (e 2))
  have hvel : (-x 0 * Real.sin t + x 1 * Real.cos t) • e 0 +
      (-(x 0 * Real.cos t + x 1 * Real.sin t)) • e 1 + (0 : ℝ) • e 2 =
      isPoissonBracket_so3LiePoissonBracket.hamiltonianVectorField so3AxisHamiltonian
        (so3ZRotation t x) := by
    rw [so3AxisHamiltonian_vectorField_apply]
    have h0 : (so3ZRotation t x) 0 = x 0 * Real.cos t + x 1 * Real.sin t := by
      simp [so3ZRotation, EuclideanSpace.basisFun_apply]
    have h1 : (so3ZRotation t x) 1 = -x 0 * Real.sin t + x 1 * Real.cos t := by
      simp [so3ZRotation, EuclideanSpace.basisFun_apply]
    rw [h0, h1]; ext i; fin_cases i <;> simp [e]
  exact (hrot.congr_deriv hvel).hasFDerivAt.hasMFDerivAt

/-- `X_{so3AxisHamiltonian}` on `(ℝ³, so3LiePoissonBracket)` is complete. -/
theorem isCompleteVectorField_so3AxisHamiltonian : IsCompleteVectorField
    (isPoissonBracket_so3LiePoissonBracket.hamiltonianVectorField so3AxisHamiltonian) := by
  refine isCompleteVectorField_of_forall_exists_isMIntegralCurve fun x ↦
    ⟨fun t ↦ so3ZRotation t x, ?_, isMIntegralCurve_so3ZRotation x⟩
  ext i; fin_cases i <;> simp [so3ZRotation, EuclideanSpace.basisFun_apply]

/-- Evaluating the global Hamiltonian flow of `so3AxisHamiltonian` recovers `so3ZRotation t x`. -/
@[grind =] theorem hamiltonianFlowMap_so3AxisHamiltonian_apply (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    isPoissonBracket_so3LiePoissonBracket.hamiltonianFlowMap so3AxisHamiltonian
        isCompleteVectorField_so3AxisHamiltonian t x = so3ZRotation t x := by
  have h0 : so3ZRotation 0 x = x := by
    ext i; fin_cases i <;> simp [so3ZRotation, EuclideanSpace.basisFun_apply]
  rw [LinearMap.IsPoissonBracket.hamiltonianFlowMap_apply,
    LinearMap.IsPoissonBracket.hamiltonianFlowDiffeomorph_apply]
  conv_lhs => rw [← h0]
  exact globalFlow_eq_of_isMIntegralCurve
    (isPoissonBracket_so3LiePoissonBracket.contMDiff_hamiltonianVectorField_of_le
      so3AxisHamiltonian (by simp))
    isCompleteVectorField_so3AxisHamiltonian (isMIntegralCurve_so3ZRotation x) t

/-- At `t = π`, the Hamiltonian flow of `so3AxisHamiltonian` is nontrivial (`≠ ContMDiffMap.id`). -/
theorem hamiltonianFlowMap_so3AxisHamiltonian_pi_ne_id :
    isPoissonBracket_so3LiePoissonBracket.hamiltonianFlowMap so3AxisHamiltonian
        isCompleteVectorField_so3AxisHamiltonian Real.pi ≠
      (ContMDiffMap.id : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3);
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3)⟯) := by
  intro hid; let e0 := EuclideanSpace.basisFun (Fin 3) ℝ 0
  have heval := congrArg (fun φ ↦ (φ e0) 0) hid
  rw [hamiltonianFlowMap_so3AxisHamiltonian_apply] at heval
  change (so3ZRotation Real.pi e0) 0 = e0 0 at heval
  have hrot : (so3ZRotation Real.pi e0) 0 = -1 := by
    simp [so3ZRotation, e0, EuclideanSpace.basisFun_apply]
  have he0 : e0 0 = 1 := by simp [e0, EuclideanSpace.basisFun_apply]
  linarith

/-- Time-`t` maps of `so3AxisHamiltonian` are smooth Poisson maps for `so3LiePoissonBracket`. -/
theorem isPoissonSmoothMap_hamiltonianFlowMap_so3AxisHamiltonian (t : ℝ) :
    LinearMap.IsPoissonSmoothMap so3LiePoissonBracket so3LiePoissonBracket
      (isPoissonBracket_so3LiePoissonBracket.hamiltonianFlowMap so3AxisHamiltonian
        isCompleteVectorField_so3AxisHamiltonian t) :=
  isPoissonBracket_so3LiePoissonBracket.isPoissonSmoothMap_hamiltonianFlowMap so3AxisHamiltonian
    isCompleteVectorField_so3AxisHamiltonian t

/-- The Hamiltonian flow of `so3AxisHamiltonian` preserves `so3QuadraticCasimir`. -/
@[simp, grind =] theorem so3QuadraticCasimir_comp_hamiltonianFlowMap_so3AxisHamiltonian (t : ℝ) :
    so3QuadraticCasimir.comp
        (isPoissonBracket_so3LiePoissonBracket.hamiltonianFlowMap so3AxisHamiltonian
          isCompleteVectorField_so3AxisHamiltonian t) = so3QuadraticCasimir :=
  isPoissonBracket_so3LiePoissonBracket.comp_hamiltonianFlowMap_of_mem_poissonCenter
    so3AxisHamiltonian isCompleteVectorField_so3AxisHamiltonian
    so3QuadraticCasimir_mem_poissonCenter t

/-- Smooth radial scaling self-diffeomorphism `x ↦ (2 : ℝ) • x` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarScalingDiffeomorph :
    EuclideanSpace ℝ (Fin 2) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2) where
  toEquiv := { toFun := fun x ↦ (2 : ℝ) • x, invFun := fun x ↦ (2⁻¹ : ℝ) • x
               left_inv := fun x ↦ by simp [smul_smul], right_inv := fun x ↦ by simp [smul_smul] }
  contMDiff_toFun := (contDiff_const.smul contDiff_id).contMDiff
  contMDiff_invFun := (contDiff_const.smul contDiff_id).contMDiff

/-- Pointwise evaluation of `planarScalingDiffeomorph`. -/
@[simp, grind =] theorem planarScalingDiffeomorph_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarScalingDiffeomorph x = (2 : ℝ) • x := by rfl

/-- Pointwise evaluation of `planarScalingDiffeomorph.symm`. -/
@[simp, grind =] theorem planarScalingDiffeomorph_symm_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarScalingDiffeomorph.symm x = (2⁻¹ : ℝ) • x := by rfl

/-- The radial Euler vector field `x ↦ x` on `EuclideanSpace ℝ (Fin 2)` is complete. -/
theorem isCompleteVectorField_planarEuler :
    IsCompleteVectorField (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ x) := by
  refine isCompleteVectorField_of_forall_exists_isMIntegralCurve fun x ↦
    ⟨fun t ↦ Real.exp t • x, by simp, fun t ↦ ?_⟩
  exact ((Real.hasDerivAt_exp t).smul_const x).hasFDerivAt.hasMFDerivAt

/-- At time `Real.log 2`, the radial Euler flow equals `planarScalingDiffeomorph`. -/
theorem globalFlow_planarEuler_log_two (x : EuclideanSpace ℝ (Fin 2)) :
    globalFlow (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (fun y : EuclideanSpace ℝ (Fin 2) ↦ y)
        (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_id)
        isCompleteVectorField_planarEuler (Real.log 2) x = planarScalingDiffeomorph x := by
  have hγ : IsMIntegralCurve (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (fun t : ℝ ↦ Real.exp t • x) (fun y ↦ y) := fun t ↦
    ((Real.hasDerivAt_exp t).smul_const x).hasFDerivAt.hasMFDerivAt
  have h0 : Real.exp 0 • x = x := by simp
  conv_lhs => rw [← h0]
  rw [globalFlow_eq_of_isMIntegralCurve _ isCompleteVectorField_planarEuler hγ (Real.log 2),
    Real.exp_log (by positivity), planarScalingDiffeomorph_apply]

/-- **Sharpness of the Hamiltonian hypothesis**: `planarScalingDiffeomorph` (`x ↦ (2 : ℝ) • x`, the
time-`log 2` flow of the radial Euler field) is NOT a smooth Poisson map for
`darbouxPoissonBracket` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_isPoissonSmoothMap_planarScalingDiffeomorph :
    ¬ LinearMap.IsPoissonSmoothMap darbouxPoissonBracket darbouxPoissonBracket
      (planarScalingDiffeomorph : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2);
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2)⟯) := by
  intro hP; let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let φ : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2);
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2)⟯ := planarScalingDiffeomorph
  have hcomp (i : Fin 2) : (b.smoothCoord i).comp φ = (2 : ℝ) • b.smoothCoord i := by
    ext x; simp [φ, b.smoothCoord_apply]
  have hqp : darbouxPoissonBracket (b.smoothCoord 0) (b.smoothCoord 1) = 1 := by
    rw [darbouxPoissonBracket_def, show (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis = b from rfl,
      b.lineDerivation_smoothCoord 0 0, b.lineDerivation_smoothCoord 1 1,
      b.lineDerivation_smoothCoord 1 0, b.lineDerivation_smoothCoord 0 1]
    simp only [↓reduceIte, Fin.isValue, Fin.zero_ne_one, one_ne_zero]; ring
  have hpull := (LinearMap.isPoissonSmoothMap_iff darbouxPoissonBracket darbouxPoissonBracket φ).mp
    hP (b.smoothCoord 0) (b.smoothCoord 1)
  rw [hcomp 0, hcomp 1, map_smul, map_smul, LinearMap.smul_apply, smul_smul, hqp] at hpull
  have heval := congrArg (· (0 : EuclideanSpace ℝ (Fin 2))) hpull
  norm_num [ContMDiffMap.coe_smul, ContMDiffMap.coe_one] at heval

end FlowWitnesses
end EuclideanSpace
