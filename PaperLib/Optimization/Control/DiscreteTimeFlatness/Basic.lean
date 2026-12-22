module

public import PaperLib.Optimization.Control.DiscreteTimeFlatness.ShiftJets
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Basis.Prod

/-!
# Discrete-Time Control Plants, Extensions, and Difference Flatness

Foundational definitions and structural properties for smooth nonlinear time-invariant
discrete-time control systems `x^+ = f(x, u)`, partial and total Jacobian rank characterizations,
local diffeomorphic extensions `(x^+, \zeta) = (f(x, u), g(x, u))`, time-mirrored associated
systems, equilibria, trajectories, local difference flatness (including forward- and
backward-flatness), positive shift-order bounds, and plant-congruence invariance of
forward-flatness.

All results are proved under standard Lean axioms.

## Main declarations

- **Jacobians and rank characterizations**: `Dynamics.DiscreteTime.jacX`,
  `Dynamics.DiscreteTime.jacU`, `Dynamics.DiscreteTime.jacXU`,
  `Dynamics.DiscreteTime.rank_jacU_eq_m_iff_injective`,
  `Dynamics.DiscreteTime.rank_jacXU_eq_n_iff_surjective`.
- **Discrete-time plants and local extensions**: `Dynamics.DiscreteTime.DiscretePlant`,
  `Dynamics.DiscreteTime.ExtendedPlant`, `Dynamics.DiscreteTime.exists_extendedPlant_around`,
  `Dynamics.DiscreteTime.ExtendedPlant.associated`.
- **Equilibria, trajectories, and flatness**: `Dynamics.DiscreteTime.IsEquilibrium`,
  `Dynamics.DiscreteTime.IsTrajectory`, `Dynamics.DiscreteTime.IsExtendedTrajectory`,
  `Dynamics.DiscreteTime.FlatRepresentation`, `Dynamics.DiscreteTime.FlatRepresentation.eqOutput`,
  `Dynamics.DiscreteTime.FlatRepresentation.isEquilibrium`,
  `Dynamics.DiscreteTime.FlatRepresentation.one_le_shift_order`,
  `Dynamics.DiscreteTime.IsFlatAt`, `Dynamics.DiscreteTime.IsForwardFlatAt`,
  `Dynamics.DiscreteTime.IsBackwardFlatAt`, `Dynamics.DiscreteTime.isForwardFlatAt_congr_plant`.

## References

* Johannes Schrotshamer, Bernd Kolar, Markus Schöberl, *Testing Backward-Flatness of Nonlinear
  Discrete-Time Systems*, arXiv:2602.08385 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics.DiscreteTime

open Filter Function Matrix Set Topology
open scoped ContDiff

/-! ### 1. Partial and Total Jacobians -/

/-- Partial Jacobian matrix `\partial_x f(x, u)` of `f : ℝ^n × ℝ^m → ℝ^n`. -/
noncomputable def jacX {n m : ℕ}
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) (u : Fin m → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ deriv (fun t : ℝ ↦ f (x + t • Pi.single j 1) u i) 0

/-- Partial Jacobian matrix `\partial_u f(x, u)` of `f : ℝ^n × ℝ^m → ℝ^n`. -/
noncomputable def jacU {n m : ℕ}
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) (u : Fin m → ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ deriv (fun t : ℝ ↦ f x (u + t • Pi.single j 1) i) 0

/-- Full state-input Jacobian matrix `\partial_{(x, u)} f(x, u)` of `f : ℝ^n × ℝ^m → ℝ^n`. -/
noncomputable def jacXU {n m : ℕ}
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) (u : Fin m → ℝ) : Matrix (Fin n) (Fin n ⊕ Fin m) ℝ :=
  Matrix.of fun i ↦ Sum.elim (fun j ↦ jacX f x u i j) (fun j ↦ jacU f x u i j)

theorem jacX_apply {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) (u : Fin m → ℝ) (i j : Fin n) :
    jacX f x u i j = deriv (fun t : ℝ ↦ f (x + t • Pi.single j 1) u i) 0 := by
  dsimp only [jacX, Matrix.of_apply]

theorem jacU_apply {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) (u : Fin m → ℝ) (i : Fin n) (j : Fin m) :
    jacU f x u i j = deriv (fun t : ℝ ↦ f x (u + t • Pi.single j 1) i) 0 := by
  dsimp only [jacU, Matrix.of_apply]

@[simp]
theorem jacXU_apply_inl {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) (u : Fin m → ℝ) (i j : Fin n) :
    jacXU f x u i (Sum.inl j) = jacX f x u i j := by
  dsimp only [jacXU, Matrix.of_apply, Sum.elim_inl]

@[simp]
theorem jacXU_apply_inr {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) (u : Fin m → ℝ) (i : Fin n) (j : Fin m) :
    jacXU f x u i (Sum.inr j) = jacU f x u i j := by
  dsimp only [jacXU, Matrix.of_apply, Sum.elim_inr]

private theorem deriv_comp_add_single {k n : ℕ} {g : (Fin k → ℝ) → (Fin n → ℝ)}
    {L : (Fin k → ℝ) →L[ℝ] (Fin n → ℝ)} {z : (Fin k → ℝ)}
    (hg : HasFDerivAt g L z) (i : Fin n) (j : Fin k) :
    deriv (fun t : ℝ ↦ g (z + t • Pi.single j 1) i) 0 = L (Pi.single j 1) i := by
  have hline : HasDerivAt (fun t : ℝ ↦ z + t • Pi.single j 1) (Pi.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add z
  have hg0 : HasFDerivAt g L (z + (0 : ℝ) • Pi.single j 1) := by simpa using hg
  have hcomp : HasDerivAt (fun t : ℝ ↦ g (z + t • Pi.single j 1)) (L (Pi.single j 1)) 0 :=
    hg0.comp_hasDerivAt 0 hline
  have hcoord : HasDerivAt (fun t : ℝ ↦ g (z + t • Pi.single j 1) i)
      ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) (L (Pi.single j 1))) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
      0 hcomp
  exact hcoord.deriv

theorem jacX_apply_of_hasFDerivAt {n m : ℕ}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} {u : Fin m → ℝ} {L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    (hf : HasFDerivAt (fun x' ↦ f x' u) L x) (i j : Fin n) :
    jacX f x u i j = L (Pi.single j 1) i :=
  deriv_comp_add_single hf i j

theorem jacU_apply_of_hasFDerivAt {n m : ℕ}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} {u : Fin m → ℝ} {L : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)}
    (hf : HasFDerivAt (fun u' ↦ f x u') L u) (i : Fin n) (j : Fin m) :
    jacU f x u i j = L (Pi.single j 1) i :=
  deriv_comp_add_single hf i j

theorem jacX_eq_toMatrix_fderiv {n m : ℕ}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} {u : Fin m → ℝ}
    (hf : DifferentiableAt ℝ (fun x' ↦ f x' u) x) :
    jacX f x u = LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n))
      (fderiv ℝ (fun x' ↦ f x' u) x : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) := by
  ext i j
  rw [jacX_apply_of_hasFDerivAt hf.hasFDerivAt, LinearMap.toMatrix_apply]
  simp

theorem jacU_eq_toMatrix_fderiv {n m : ℕ}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} {u : Fin m → ℝ}
    (hf : DifferentiableAt ℝ (fun u' ↦ f x u') u) :
    jacU f x u = LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin n))
      (fderiv ℝ (fun u' ↦ f x u') u : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) := by
  ext i j
  rw [jacU_apply_of_hasFDerivAt hf.hasFDerivAt, LinearMap.toMatrix_apply]
  simp

theorem jacXU_eq_toMatrix_fderiv {n m : ℕ}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} {u : Fin m → ℝ}
    (hf : DifferentiableAt ℝ f.uncurry (x, u)) :
    jacXU f x u = LinearMap.toMatrix
      ((Pi.basisFun ℝ (Fin n)).prod (Pi.basisFun ℝ (Fin m)))
      (Pi.basisFun ℝ (Fin n))
      (fderiv ℝ f.uncurry (x, u) : ((Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] (Fin n → ℝ)) := by
  have hfx : HasFDerivAt (fun x' ↦ f x' u)
      ((fderiv ℝ f.uncurry (x, u)).comp
        ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod 0)) x := by
    change HasFDerivAt (fun x' ↦ f.uncurry (id x', u)) _ x
    exact hf.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const (𝕜 := ℝ) u x))
  have hfu : HasFDerivAt (fun u' ↦ f x u')
      ((fderiv ℝ f.uncurry (x, u)).comp
        ((0 : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)).prod (ContinuousLinearMap.id ℝ (Fin m → ℝ)))) u := by
    change HasFDerivAt (fun u' ↦ f.uncurry (x, id u')) _ u
    exact hf.hasFDerivAt.comp u ((hasFDerivAt_const (𝕜 := ℝ) x u).prodMk (hasFDerivAt_id u))
  ext i j
  cases j with
  | inl j =>
    rw [jacXU_apply_inl, jacX_apply_of_hasFDerivAt hfx, LinearMap.toMatrix_apply]
    simp [Module.Basis.prod_apply]
  | inr j =>
    rw [jacXU_apply_inr, jacU_apply_of_hasFDerivAt hfu, LinearMap.toMatrix_apply]
    simp [Module.Basis.prod_apply]

/-- The input Jacobian `\partial_u f(x, u)` has full column rank `m` iff the partial
Fréchet derivative `D_u f(x, u)` is injective. -/
theorem rank_jacU_eq_m_iff_injective {n m : ℕ}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} {u : Fin m → ℝ}
    (hf : DifferentiableAt ℝ (fun u' ↦ f x u') u) :
    (jacU f x u).rank = m ↔ Function.Injective (fderiv ℝ (fun u' ↦ f x u') u) := by
  let L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    (fderiv ℝ (fun u' ↦ f x u') u : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
  have hmat : jacU f x u = LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin n)) L :=
    jacU_eq_toMatrix_fderiv hf
  have hrank : (jacU f x u).rank = Module.finrank ℝ (LinearMap.range L) := by
    rw [hmat, Matrix.rank_eq_finrank_range_toLin _ (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin m)),
      Matrix.toLin_toMatrix]
  rw [hrank]
  change Module.finrank ℝ (LinearMap.range L) = m ↔ Function.Injective L
  rw [← LinearMap.ker_eq_bot (f := L)]
  have hdim := LinearMap.finrank_range_add_finrank_ker L
  rw [Module.finrank_fin_fun ℝ] at hdim
  constructor
  · intro hr
    have hker : Module.finrank ℝ (LinearMap.ker L) = 0 := by omega
    exact (Submodule.finrank_eq_zero).mp hker
  · intro hker
    rw [hker, finrank_bot ℝ (Fin m → ℝ)] at hdim
    omega

/-- The state-input Jacobian `\partial_{(x, u)} f(x, u)` has full row rank `n` iff the
total Fréchet derivative `D f(x, u)` is surjective. -/
theorem rank_jacXU_eq_n_iff_surjective {n m : ℕ}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} {u : Fin m → ℝ}
    (hf : DifferentiableAt ℝ f.uncurry (x, u)) :
    (jacXU f x u).rank = n ↔ Function.Surjective (fderiv ℝ f.uncurry (x, u)) := by
  let b := (Pi.basisFun ℝ (Fin n)).prod (Pi.basisFun ℝ (Fin m))
  let L : ((Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] (Fin n → ℝ) :=
    (fderiv ℝ f.uncurry (x, u) : ((Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] (Fin n → ℝ))
  have hmat : jacXU f x u = LinearMap.toMatrix b (Pi.basisFun ℝ (Fin n)) L :=
    jacXU_eq_toMatrix_fderiv hf
  have hrank : (jacXU f x u).rank = Module.finrank ℝ (LinearMap.range L) := by
    rw [hmat, Matrix.rank_eq_finrank_range_toLin _ (Pi.basisFun ℝ (Fin n)) b, Matrix.toLin_toMatrix]
  rw [hrank]
  change Module.finrank ℝ (LinearMap.range L) = n ↔ Function.Surjective L
  rw [← LinearMap.range_eq_top (f := L)]
  constructor
  · intro hr
    apply Submodule.eq_top_of_finrank_eq
    simpa [Module.finrank_fin_fun ℝ] using hr
  · intro htop
    rw [htop, finrank_top, Module.finrank_fin_fun ℝ]

/-! ### 2. Discrete-Time Plants, Extensions, and Associated Systems -/

/-- Smooth nonlinear time-invariant discrete-time system `x^+ = f(x, u)` with independent inputs
and submersivity on an open state-input domain. -/
@[ext]
structure DiscretePlant (n m : ℕ) where
  /-- Open state-input domain of definition. -/
  domain : Set ((Fin n → ℝ) × (Fin m → ℝ))
  /-- Openness of `domain`. -/
  isOpen_domain : IsOpen domain
  /-- State update map `f(x, u)`. -/
  f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)
  /-- Smoothness of `f` on `domain`. -/
  contDiffOn_f : ContDiffOn ℝ ∞ f.uncurry domain
  /-- Independent inputs condition `\mathrm{rank}(\partial_u f) = m`. -/
  rank_jacU : ∀ x u, (x, u) ∈ domain → (jacU f x u).rank = m
  /-- Submersivity condition `\mathrm{rank}(\partial_{(x, u)} f) = n`. -/
  rank_jacXU : ∀ x u, (x, u) ∈ domain → (jacXU f x u).rank = n

/-- Local diffeomorphic extension `(x^+, \zeta) = (f(x, u), g(x, u))` of a discrete-time
plant with smooth inverse `(x, u) = (\psi_x(x^+, \zeta), \psi_u(x^+, \zeta))`. -/
@[ext]
structure ExtendedPlant (n m : ℕ) extends DiscretePlant n m where
  /-- Open codomain `(x^+, \zeta)` in `ℝ^n × ℝ^m`. -/
  codomain : Set ((Fin n → ℝ) × (Fin m → ℝ))
  /-- Openness of `codomain`. -/
  isOpen_codomain : IsOpen codomain
  /-- Complementing extension map `\zeta = g(x, u)`. -/
  g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)
  /-- Inverse state component `x = \psi_x(x^+, \zeta)`. -/
  ψx : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)
  /-- Inverse input component `u = \psi_u(x^+, \zeta)`. -/
  ψu : (Fin n → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)
  /-- Smoothness of `g` on `domain`. -/
  contDiffOn_g : ContDiffOn ℝ ∞ g.uncurry domain
  /-- Smoothness of `\psi_x` on `codomain`. -/
  contDiffOn_ψx : ContDiffOn ℝ ∞ ψx.uncurry codomain
  /-- Smoothness of `\psi_u` on `codomain`. -/
  contDiffOn_ψu : ContDiffOn ℝ ∞ ψu.uncurry codomain
  /-- Forward map `(f, g)` sends `domain` into `codomain`. -/
  maps_into : ∀ x u, (x, u) ∈ domain → (f x u, g x u) ∈ codomain
  /-- Inverse map `(\psi_x, \psi_u)` sends `codomain` into `domain`. -/
  inv_maps_into : ∀ z v, (z, v) ∈ codomain → (ψx z v, ψu z v) ∈ domain
  /-- Left inverse identity `(\psi_x, \psi_u) \circ (f, g) = \mathrm{id}` on `domain`. -/
  left_inv : ∀ x u, (x, u) ∈ domain → ψx (f x u) (g x u) = x ∧ ψu (f x u) (g x u) = u
  /-- Right inverse identity `(f, g) \circ (\psi_x, \psi_u) = \mathrm{id}` on `codomain`. -/
  right_inv : ∀ z v, (z, v) ∈ codomain → f (ψx z v) (ψu z v) = z ∧ g (ψx z v) (ψu z v) = v

/-- Every discrete-time plant admits a local diffeomorphic extension `(f, g)` around any point
`(x₀, u₀)` in its domain. -/
theorem exists_extendedPlant_around {n m : ℕ} (P : DiscretePlant n m)
    (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ) (h0 : (x₀, u₀) ∈ P.domain) :
    ∃ E : ExtendedPlant n m, (x₀, u₀) ∈ E.domain ∧ E.domain ⊆ P.domain ∧ E.f = P.f := by
  classical
  have hf_diff0 : ContDiffAt ℝ ∞ P.f.uncurry (x₀, u₀) :=
    P.contDiffOn_f.contDiffAt (P.isOpen_domain.mem_nhds h0)
  have hf_fderiv0 : DifferentiableAt ℝ P.f.uncurry (x₀, u₀) :=
    hf_diff0.differentiableAt (by simp)
  let A : ((Fin n → ℝ) × (Fin m → ℝ)) →L[ℝ] (Fin n → ℝ) := fderiv ℝ P.f.uncurry (x₀, u₀)
  have hA_surj : Function.Surjective (A : ((Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] (Fin n → ℝ)) :=
    (rank_jacXU_eq_n_iff_surjective hf_fderiv0).mp (P.rank_jacXU x₀ u₀ h0)
  have hA_range : LinearMap.range (A : ((Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] (Fin n → ℝ)) = ⊤ :=
    LinearMap.range_eq_top.mpr hA_surj
  have hdim_ker : Module.finrank ℝ
      (LinearMap.ker (A : ((Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] (Fin n → ℝ))) = m := by
    have h := LinearMap.finrank_range_add_finrank_ker
      (A : ((Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] (Fin n → ℝ))
    rw [hA_range, finrank_top, Module.finrank_prod, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at h
    omega
  let e_ker : LinearMap.ker (A : ((Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] (Fin n → ℝ)) ≃ₗ[ℝ]
      (Fin m → ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hdim_ker, Module.finrank_fin_fun])
  obtain ⟨R, hAR⟩ := LinearMap.exists_rightInverse_of_surjective
    (A : ((Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] (Fin n → ℝ)) hA_range
  let π_ker : ((Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ]
      LinearMap.ker (A : ((Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] (Fin n → ℝ)) :=
    { toFun := fun v ↦ ⟨v - R (A v), by
        rw [LinearMap.mem_ker, map_sub]
        have hcomp : A (R (A v)) = A v := LinearMap.congr_fun hAR (A v)
        simp [hcomp]⟩
      map_add' := fun v₁ v₂ ↦ by
        ext1
        simp only [Submodule.coe_add, map_add]
        abel
      map_smul' := fun r v ↦ by
        ext1
        simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, map_smul]
        module }
  let B_lin : ((Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] (Fin m → ℝ) := e_ker.toLinearMap.comp π_ker
  let B : ((Fin n → ℝ) × (Fin m → ℝ)) →L[ℝ] (Fin m → ℝ) :=
    { toLinearMap := B_lin, cont := B_lin.continuous_of_finiteDimensional }
  let L_lin : ((Fin n → ℝ) × (Fin m → ℝ)) ≃ₗ[ℝ] ((Fin n → ℝ) × (Fin m → ℝ)) :=
    { toFun := fun v ↦ (A v, B v)
      invFun := fun zw ↦ R zw.1 + (e_ker.symm zw.2 : (Fin n → ℝ) × (Fin m → ℝ))
      map_add' := fun v₁ v₂ ↦ by ext <;> simp [map_add]
      map_smul' := fun r v ↦ by ext <;> simp [map_smul]
      left_inv := fun v ↦ by
        have h1 : B v = e_ker (π_ker v) := rfl
        simp only [h1, LinearEquiv.symm_apply_apply]
        dsimp [π_ker]
        abel
      right_inv := fun ⟨z, w⟩ ↦ by
        have hz : A (e_ker.symm w : (Fin n → ℝ) × (Fin m → ℝ)) = 0 :=
          LinearMap.mem_ker.mp (e_ker.symm w).property
        have hARz : A (R z) = z := LinearMap.congr_fun hAR z
        have hπ : π_ker (R z + (e_ker.symm w : (Fin n → ℝ) × (Fin m → ℝ))) = e_ker.symm w := by
          ext1
          change R z + (e_ker.symm w : (Fin n → ℝ) × (Fin m → ℝ)) -
            R (A (R z + (e_ker.symm w : (Fin n → ℝ) × (Fin m → ℝ)))) = _
          rw [map_add, hz, add_zero, hARz]
          abel
        ext1
        · simp [map_add, hz, hARz]
        · change e_ker (π_ker (R z + (e_ker.symm w : (Fin n → ℝ) × (Fin m → ℝ)))) = w
          rw [hπ, LinearEquiv.apply_symm_apply] }
  let L : ((Fin n → ℝ) × (Fin m → ℝ)) ≃L[ℝ] ((Fin n → ℝ) × (Fin m → ℝ)) :=
    L_lin.toContinuousLinearEquiv
  let g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) := fun x u ↦ B (x, u)
  let H : ((Fin n → ℝ) × (Fin m → ℝ)) → ((Fin n → ℝ) × (Fin m → ℝ)) :=
    fun p ↦ (P.f p.1 p.2, g p.1 p.2)
  have hH_contDiff : ContDiffOn ℝ ∞ H P.domain :=
    P.contDiffOn_f.prodMk (B.contDiff.contDiffOn)
  have hH_diff0 : ContDiffAt ℝ ∞ H (x₀, u₀) :=
    hH_contDiff.contDiffAt (P.isOpen_domain.mem_nhds h0)
  have hH_fderiv0 : HasFDerivAt H (L : ((Fin n → ℝ) × (Fin m → ℝ)) →L[ℝ] _) (x₀, u₀) := by
    have hL_eq : (L : ((Fin n → ℝ) × (Fin m → ℝ)) →L[ℝ] _) = A.prod B := by
      ext v <;> rfl
    rw [hL_eq]
    exact hf_fderiv0.hasFDerivAt.prodMk B.hasFDerivAt
  let φ := hH_diff0.toOpenPartialHomeomorph H hH_fderiv0 (by simp)
  have hcont_fderiv : ContinuousOn (fderiv ℝ H) P.domain :=
    hH_contDiff.continuousOn_fderiv_of_isOpen P.isOpen_domain (by simp)
  have hnhds_unit : { p ∈ P.domain | ∃ e : ((Fin n → ℝ) × (Fin m → ℝ)) ≃L[ℝ]
      ((Fin n → ℝ) × (Fin m → ℝ)), (e : ((Fin n → ℝ) × (Fin m → ℝ)) →L[ℝ] _) = fderiv ℝ H p } ∈
      𝓝 (x₀, u₀) := by
    have hL_nhds : { f' : ((Fin n → ℝ) × (Fin m → ℝ)) →L[ℝ]
        ((Fin n → ℝ) × (Fin m → ℝ)) | ∃ e : ((Fin n → ℝ) × (Fin m → ℝ)) ≃L[ℝ]
          ((Fin n → ℝ) × (Fin m → ℝ)), (e : ((Fin n → ℝ) × (Fin m → ℝ)) →L[ℝ] _) = f' } ∈
        𝓝 (fderiv ℝ H (x₀, u₀)) := by
      rw [hH_fderiv0.fderiv]
      exact L.nhds
    exact Filter.inter_mem (P.isOpen_domain.mem_nhds h0)
      ((hcont_fderiv.continuousAt (P.isOpen_domain.mem_nhds h0)).preimage_mem_nhds hL_nhds)
  obtain ⟨W, hW_sub, hW_open, hW0⟩ := mem_nhds_iff.mp hnhds_unit
  let U : Set ((Fin n → ℝ) × (Fin m → ℝ)) := φ.source ∩ W
  have hU_open : IsOpen U := φ.open_source.inter hW_open
  have hU_sub_src : U ⊆ φ.source := Set.inter_subset_left
  have hU_sub_P : U ⊆ P.domain := fun _ hp ↦ (hW_sub hp.2).1
  have hU0 : (x₀, u₀) ∈ U := ⟨hH_diff0.mem_toOpenPartialHomeomorph_source hH_fderiv0 (by simp), hW0⟩
  let V : Set ((Fin n → ℝ) × (Fin m → ℝ)) := φ.target ∩ φ.symm ⁻¹' U
  have hV_open : IsOpen V := φ.isOpen_inter_preimage_symm hU_open
  have hφ_maps : ∀ p ∈ U, H p ∈ V := fun p hp ↦
    ⟨φ.map_source (hU_sub_src hp), by
      change φ.symm (φ p) ∈ U
      rw [φ.left_inv (hU_sub_src hp)]
      exact hp⟩
  have hφ_symm_maps : ∀ q ∈ V, φ.symm q ∈ U := fun _ hq ↦ hq.2
  have hsymm_contDiff : ContDiffOn ℝ ∞ φ.symm V := by
    intro q hq
    have hq_tgt : q ∈ φ.target := hq.1
    have hp_U : φ.symm q ∈ U := hq.2
    have hp_W : φ.symm q ∈ W := hp_U.2
    obtain ⟨hp_P, e, he⟩ := hW_sub hp_W
    have hH_p : ContDiffAt ℝ ∞ H (φ.symm q) :=
      hH_contDiff.contDiffAt (P.isOpen_domain.mem_nhds hp_P)
    have hH_deriv_p : HasFDerivAt H (e : ((Fin n → ℝ) × (Fin m → ℝ)) →L[ℝ] _) (φ.symm q) := by
      rw [he]
      exact (hH_p.differentiableAt (by simp)).hasFDerivAt
    exact (φ.contDiffAt_symm hq_tgt hH_deriv_p hH_p).contDiffWithinAt
  refine ⟨{
    domain := U
    isOpen_domain := hU_open
    f := P.f
    contDiffOn_f := P.contDiffOn_f.mono hU_sub_P
    rank_jacU := fun x u hxu ↦ P.rank_jacU x u (hU_sub_P hxu)
    rank_jacXU := fun x u hxu ↦ P.rank_jacXU x u (hU_sub_P hxu)
    codomain := V
    isOpen_codomain := hV_open
    g := g
    ψx := fun z v ↦ (φ.symm (z, v)).1
    ψu := fun z v ↦ (φ.symm (z, v)).2
    contDiffOn_g := B.contDiff.contDiffOn
    contDiffOn_ψx := hsymm_contDiff.fst
    contDiffOn_ψu := hsymm_contDiff.snd
    maps_into := fun x u hxu ↦ hφ_maps (x, u) hxu
    inv_maps_into := fun z v hzv ↦ hφ_symm_maps (z, v) hzv
    left_inv := fun x u hxu ↦ by
      have h := φ.left_inv (hU_sub_src hxu)
      have h' : φ (x, u) = (P.f x u, g x u) := rfl
      rw [h'] at h
      exact Prod.ext_iff.mp h
    right_inv := fun z v hzv ↦ by
      have h := φ.right_inv hzv.1
      have h' : φ (φ.symm (z, v)) = (P.f (φ.symm (z, v)).1 (φ.symm (z, v)).2,
          g (φ.symm (z, v)).1 (φ.symm (z, v)).2) := rfl
      rw [h'] at h
      exact Prod.ext_iff.mp h
  }, hU0, hU_sub_P, rfl⟩

/-- Time-mirrored associated system `z^+ = \psi_x(z, v), \eta = \psi_u(z, v)` of an extended
discrete-time plant. -/
noncomputable def ExtendedPlant.associated {n m : ℕ} (E : ExtendedPlant n m) :
    ExtendedPlant n m where
  domain := E.codomain
  isOpen_domain := E.isOpen_codomain
  f := E.ψx
  contDiffOn_f := E.contDiffOn_ψx
  rank_jacU := fun z v hzv ↦ by
    have hxu : (E.ψx z v, E.ψu z v) ∈ E.domain := E.inv_maps_into z v hzv
    let F : ((Fin n → ℝ) × (Fin m → ℝ)) → ((Fin n → ℝ) × (Fin m → ℝ)) :=
      fun p ↦ (E.f p.1 p.2, E.g p.1 p.2)
    let Ψ : ((Fin n → ℝ) × (Fin m → ℝ)) → ((Fin n → ℝ) × (Fin m → ℝ)) :=
      fun q ↦ (E.ψx q.1 q.2, E.ψu q.1 q.2)
    have hF_diff : DifferentiableAt ℝ F (E.ψx z v, E.ψu z v) :=
      ((E.contDiffOn_f.prodMk E.contDiffOn_g).contDiffAt
        (E.isOpen_domain.mem_nhds hxu)).differentiableAt (by simp)
    have hΨ_diff : DifferentiableAt ℝ Ψ (z, v) :=
      ((E.contDiffOn_ψx.prodMk E.contDiffOn_ψu).contDiffAt
        (E.isOpen_codomain.mem_nhds hzv)).differentiableAt (by simp)
    have hFΨ : F ∘ Ψ =ᶠ[𝓝 (z, v)] id := by
      filter_upwards [E.isOpen_codomain.mem_nhds hzv] with q hq
      exact Prod.ext (E.right_inv q.1 q.2 hq).1 (E.right_inv q.1 q.2 hq).2
    have hcomp_deriv : (fderiv ℝ F (E.ψx z v, E.ψu z v)).comp (fderiv ℝ Ψ (z, v)) =
        ContinuousLinearMap.id ℝ ((Fin n → ℝ) × (Fin m → ℝ)) := by
      have h1 : HasFDerivAt (F ∘ Ψ)
          ((fderiv ℝ F (E.ψx z v, E.ψu z v)).comp (fderiv ℝ Ψ (z, v))) (z, v) :=
        hF_diff.hasFDerivAt.comp (z, v) hΨ_diff.hasFDerivAt
      have h2 : HasFDerivAt (F ∘ Ψ)
          (ContinuousLinearMap.id ℝ ((Fin n → ℝ) × (Fin m → ℝ))) (z, v) :=
        (hasFDerivAt_id (z, v)).congr_of_eventuallyEq hFΨ
      exact h1.unique h2
    have hψx_diff : DifferentiableAt ℝ (fun v' ↦ E.ψx z v') v :=
      (E.contDiffOn_ψx.contDiffAt (E.isOpen_codomain.mem_nhds hzv)).differentiableAt (by simp)
        |>.comp v ((hasFDerivAt_const z v).prodMk (hasFDerivAt_id v) |>.differentiableAt)
    have hfu_diff : DifferentiableAt ℝ (fun u' ↦ E.f (E.ψx z v) u') (E.ψu z v) :=
      (E.contDiffOn_f.contDiffAt (E.isOpen_domain.mem_nhds hxu)).differentiableAt (by simp)
        |>.comp (E.ψu z v)
          ((hasFDerivAt_const (𝕜 := ℝ) (E.ψx z v) (E.ψu z v)).prodMk
            (hasFDerivAt_id (E.ψu z v)) |>.differentiableAt)
    have hfu_inj : Function.Injective (fderiv ℝ (fun u' ↦ E.f (E.ψx z v) u') (E.ψu z v)) :=
      (rank_jacU_eq_m_iff_injective hfu_diff).mp (E.rank_jacU (E.ψx z v) (E.ψu z v) hxu)
    rw [rank_jacU_eq_m_iff_injective hψx_diff]
    intro v₁ v₂ hv
    have hker : fderiv ℝ (fun v' ↦ E.ψx z v') v (v₁ - v₂) = 0 := by
      rw [map_sub, hv, sub_self]
    suffices hzero : v₁ - v₂ = 0 from sub_eq_zero.mp hzero
    let dv := v₁ - v₂
    have hΨ_fst : (fderiv ℝ Ψ (z, v) (0, dv)).1 = 0 := by
      have h1 : HasFDerivAt (fun v' ↦ E.ψx z v')
          ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)).comp
            ((fderiv ℝ Ψ (z, v)).comp
              ((0 : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)).prod
                (ContinuousLinearMap.id ℝ (Fin m → ℝ))))) v :=
        (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)).hasFDerivAt.comp v
          (hΨ_diff.hasFDerivAt.comp v
            ((hasFDerivAt_const (𝕜 := ℝ) z v).prodMk (hasFDerivAt_id v)))
      have h1f := DFunLike.congr_fun h1.fderiv dv
      exact h1f.symm.trans hker
    let du : Fin m → ℝ := (fderiv ℝ Ψ (z, v) (0, dv)).2
    have hΨ_eq : fderiv ℝ Ψ (z, v) (0, dv) = (0, du) := Prod.ext hΨ_fst rfl
    have hF_apply : fderiv ℝ F (E.ψx z v, E.ψu z v) (0, du) = (0, dv) := by
      rw [← hΨ_eq]
      exact DFunLike.congr_fun hcomp_deriv (0, dv)
    have hF_fst : fderiv ℝ (fun u' ↦ E.f (E.ψx z v) u') (E.ψu z v) du = 0 := by
      have h1 : HasFDerivAt (fun u' ↦ E.f (E.ψx z v) u')
          ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)).comp
            ((fderiv ℝ F (E.ψx z v, E.ψu z v)).comp
              ((0 : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)).prod
                (ContinuousLinearMap.id ℝ (Fin m → ℝ))))) (E.ψu z v) :=
        (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)).hasFDerivAt.comp (E.ψu z v)
          (hF_diff.hasFDerivAt.comp (E.ψu z v)
            ((hasFDerivAt_const (𝕜 := ℝ) (E.ψx z v) (E.ψu z v)).prodMk
              (hasFDerivAt_id (E.ψu z v))))
      rw [h1.fderiv]
      change (fderiv ℝ F (E.ψx z v, E.ψu z v) (0, du)).1 = 0
      rw [hF_apply]
    have hdu : du = 0 := hfu_inj (by rw [hF_fst, map_zero])
    rw [hdu] at hF_apply
    have hzero_vec : (0, (0 : Fin m → ℝ)) = (0 : (Fin n → ℝ) × (Fin m → ℝ)) := rfl
    rw [hzero_vec, map_zero] at hF_apply
    exact (Prod.ext_iff.mp hF_apply).2.symm
  rank_jacXU := fun z v hzv ↦ by
    have hxu : (E.ψx z v, E.ψu z v) ∈ E.domain := E.inv_maps_into z v hzv
    let F : ((Fin n → ℝ) × (Fin m → ℝ)) → ((Fin n → ℝ) × (Fin m → ℝ)) :=
      fun p ↦ (E.f p.1 p.2, E.g p.1 p.2)
    let Ψ : ((Fin n → ℝ) × (Fin m → ℝ)) → ((Fin n → ℝ) × (Fin m → ℝ)) :=
      fun q ↦ (E.ψx q.1 q.2, E.ψu q.1 q.2)
    have hF_diff : DifferentiableAt ℝ F (E.ψx z v, E.ψu z v) :=
      ((E.contDiffOn_f.prodMk E.contDiffOn_g).contDiffAt
        (E.isOpen_domain.mem_nhds hxu)).differentiableAt (by simp)
    have hΨ_diff : DifferentiableAt ℝ Ψ (z, v) :=
      ((E.contDiffOn_ψx.prodMk E.contDiffOn_ψu).contDiffAt
        (E.isOpen_codomain.mem_nhds hzv)).differentiableAt (by simp)
    have hψx_diff : DifferentiableAt ℝ E.ψx.uncurry (z, v) :=
      (E.contDiffOn_ψx.contDiffAt (E.isOpen_codomain.mem_nhds hzv)).differentiableAt (by simp)
    rw [rank_jacXU_eq_n_iff_surjective hψx_diff]
    intro w
    let q := fderiv ℝ F (E.ψx z v, E.ψu z v) (w, 0)
    refine ⟨q, ?_⟩
    have h1 : HasFDerivAt E.ψx.uncurry
        ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)).comp (fderiv ℝ Ψ (z, v))) (z, v) :=
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)).hasFDerivAt.comp (z, v)
        hΨ_diff.hasFDerivAt
    have hΨF : Ψ ∘ F =ᶠ[𝓝 (E.ψx z v, E.ψu z v)] id := by
      filter_upwards [E.isOpen_domain.mem_nhds hxu] with p hp
      exact Prod.ext (E.left_inv p.1 p.2 hp).1 (E.left_inv p.1 p.2 hp).2
    have hF_at : F (E.ψx z v, E.ψu z v) = (z, v) :=
      Prod.ext (E.right_inv z v hzv).1 (E.right_inv z v hzv).2
    have hΨ_at : HasFDerivAt Ψ (fderiv ℝ Ψ (z, v)) (F (E.ψx z v, E.ψu z v)) := by
      rw [hF_at]
      exact hΨ_diff.hasFDerivAt
    have hcomp2 : (fderiv ℝ Ψ (z, v)).comp (fderiv ℝ F (E.ψx z v, E.ψu z v)) =
        ContinuousLinearMap.id ℝ ((Fin n → ℝ) × (Fin m → ℝ)) := by
      have ha : HasFDerivAt (Ψ ∘ F)
          ((fderiv ℝ Ψ (z, v)).comp (fderiv ℝ F (E.ψx z v, E.ψu z v))) (E.ψx z v, E.ψu z v) :=
        hΨ_at.comp (E.ψx z v, E.ψu z v) hF_diff.hasFDerivAt
      have hb : HasFDerivAt (Ψ ∘ F)
          (ContinuousLinearMap.id ℝ ((Fin n → ℝ) × (Fin m → ℝ))) (E.ψx z v, E.ψu z v) :=
        (hasFDerivAt_id _).congr_of_eventuallyEq hΨF
      exact ha.unique hb
    rw [h1.fderiv]
    change (fderiv ℝ Ψ (z, v) (fderiv ℝ F (E.ψx z v, E.ψu z v) (w, 0))).1 = w
    have hq' := DFunLike.congr_fun hcomp2 (w, 0)
    change fderiv ℝ Ψ (z, v) (fderiv ℝ F (E.ψx z v, E.ψu z v) (w, 0)) = (w, 0) at hq'
    rw [hq']
  codomain := E.domain
  isOpen_codomain := E.isOpen_domain
  g := E.ψu
  ψx := E.f
  ψu := E.g
  contDiffOn_g := E.contDiffOn_ψu
  contDiffOn_ψx := E.contDiffOn_f
  contDiffOn_ψu := E.contDiffOn_g
  maps_into := E.inv_maps_into
  inv_maps_into := E.maps_into
  left_inv := E.right_inv
  right_inv := E.left_inv

@[simp]
theorem associated_associated_eq {n m : ℕ} (E : ExtendedPlant n m) :
    E.associated.associated = E := by
  dsimp only [ExtendedPlant.associated]

@[simp]
theorem associated_f {n m : ℕ} (E : ExtendedPlant n m) : E.associated.f = E.ψx := by
  dsimp only [ExtendedPlant.associated]

@[simp]
theorem associated_g {n m : ℕ} (E : ExtendedPlant n m) : E.associated.g = E.ψu := by
  dsimp only [ExtendedPlant.associated]

@[simp]
theorem associated_ψx {n m : ℕ} (E : ExtendedPlant n m) : E.associated.ψx = E.f := by
  dsimp only [ExtendedPlant.associated]

@[simp]
theorem associated_ψu {n m : ℕ} (E : ExtendedPlant n m) : E.associated.ψu = E.g := by
  dsimp only [ExtendedPlant.associated]

@[simp]
theorem associated_domain {n m : ℕ} (E : ExtendedPlant n m) :
    E.associated.domain = E.codomain := by
  dsimp only [ExtendedPlant.associated]

@[simp]
theorem associated_codomain {n m : ℕ} (E : ExtendedPlant n m) :
    E.associated.codomain = E.domain := by
  dsimp only [ExtendedPlant.associated]

/-! ### 3. Equilibria, Trajectories, and Difference Flatness -/

/-- Equilibrium condition `(x₀, u₀) ∈ P.domain` and `P.f x₀ u₀ = x₀` for a discrete-time plant. -/
def IsEquilibrium {n m : ℕ} (P : DiscretePlant n m) (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ) : Prop :=
  (x₀, u₀) ∈ P.domain ∧ P.f x₀ u₀ = x₀

theorem isEquilibrium_iff {n m : ℕ} (P : DiscretePlant n m)
    (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ) :
    IsEquilibrium P x₀ u₀ ↔ (x₀, u₀) ∈ P.domain ∧ P.f x₀ u₀ = x₀ := by
  dsimp only [IsEquilibrium]
  rfl

/-- Bi-infinite state-input trajectory `(x, u)` satisfying `(x t, u t) ∈ P.domain` and
`x (t + 1) = P.f (x t) (u t)` at every integer time step. -/
def IsTrajectory {n m : ℕ} (P : DiscretePlant n m)
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) : Prop :=
  ∀ t : ℤ, (x t, u t) ∈ P.domain ∧ x (t + 1) = P.f (x t) (u t)

theorem isTrajectory_iff {n m : ℕ} (P : DiscretePlant n m)
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) :
    IsTrajectory P x u ↔ ∀ t : ℤ, (x t, u t) ∈ P.domain ∧ x (t + 1) = P.f (x t) (u t) := by
  dsimp only [IsTrajectory]
  rfl

/-- Bi-infinite extended trajectory `(x, u, \zeta)` satisfying `x^+ = f(x, u)` and
`\zeta = g(x, u)` at every integer time step. -/
def IsExtendedTrajectory {n m : ℕ} (E : ExtendedPlant n m)
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) (ζ : ℤ → Fin m → ℝ) : Prop :=
  ∀ t : ℤ, (x t, u t) ∈ E.domain ∧ x (t + 1) = E.f (x t) (u t) ∧ ζ t = E.g (x t) (u t)

theorem isExtendedTrajectory_iff {n m : ℕ} (E : ExtendedPlant n m)
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) (ζ : ℤ → Fin m → ℝ) :
    IsExtendedTrajectory E x u ζ ↔
      ∀ t : ℤ, (x t, u t) ∈ E.domain ∧ x (t + 1) = E.f (x t) (u t) ∧ ζ t = E.g (x t) (u t) := by
  dsimp only [IsExtendedTrajectory]
  rfl

theorem IsExtendedTrajectory.isTrajectory {n m : ℕ} {E : ExtendedPlant n m}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ} {ζ : ℤ → Fin m → ℝ}
    (h : IsExtendedTrajectory E x u ζ) :
    IsTrajectory E.toDiscretePlant x u :=
  fun t ↦ ⟨(h t).1, (h t).2.1⟩

/-- Finite-window extended trajectory `(x, u, \zeta)` on `[a, b]`, satisfying
`(x t, u t) ∈ E.domain`, `x (t + 1) = E.f (x t) (u t)`, and `\zeta t = E.g (x t) (u t)`
for all `a ≤ t ≤ b`. -/
def IsExtendedTrajectoryOn {n m : ℕ} (E : ExtendedPlant n m) (a b : ℤ)
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) (ζ : ℤ → Fin m → ℝ) : Prop :=
  ∀ t : ℤ, a ≤ t → t ≤ b →
    (x t, u t) ∈ E.domain ∧ x (t + 1) = E.f (x t) (u t) ∧ ζ t = E.g (x t) (u t)

theorem isExtendedTrajectoryOn_iff {n m : ℕ} (E : ExtendedPlant n m) (a b : ℤ)
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) (ζ : ℤ → Fin m → ℝ) :
    IsExtendedTrajectoryOn E a b x u ζ ↔
      ∀ t : ℤ, a ≤ t → t ≤ b →
        (x t, u t) ∈ E.domain ∧ x (t + 1) = E.f (x t) (u t) ∧ ζ t = E.g (x t) (u t) := by
  dsimp only [IsExtendedTrajectoryOn]
  rfl

theorem IsExtendedTrajectory.isExtendedTrajectoryOn {n m : ℕ} {E : ExtendedPlant n m}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ} {ζ : ℤ → Fin m → ℝ}
    (h : IsExtendedTrajectory E x u ζ) (a b : ℤ) :
    IsExtendedTrajectoryOn E a b x u ζ :=
  fun t _ _ ↦ h t

/-- Local smooth difference-flat representation of an extended plant `E` around `(x₀, u₀)` with
flat-output shift orders `Q₁, Q₂` and parameterizing shift orders `R₁, R₂`. -/
@[ext]
structure FlatRepresentation {n m : ℕ} (E : ExtendedPlant n m)
    (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ) (Q₁ Q₂ R₁ R₂ : Fin m → ℕ) where
  /-- Open neighborhood of `x₀` in state space. -/
  stateNbhd : Set (Fin n → ℝ)
  /-- Open neighborhood of `u₀` in input space. -/
  inputNbhd : Set (Fin m → ℝ)
  /-- Open neighborhood of `E.g x₀ u₀` in extension space. -/
  extNbhd : Set (Fin m → ℝ)
  /-- Open domain of the state parameterization `Fx`. -/
  fxNbhd : Set (ShiftJet m (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1))
  /-- Open domain of the input parameterization `Fu`. -/
  flatNbhd : Set (ShiftJet m (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)))
  /-- Openness of `stateNbhd`. -/
  isOpen_stateNbhd : IsOpen stateNbhd
  /-- Openness of `inputNbhd`. -/
  isOpen_inputNbhd : IsOpen inputNbhd
  /-- Openness of `extNbhd`. -/
  isOpen_extNbhd : IsOpen extNbhd
  /-- Openness of `fxNbhd`. -/
  isOpen_fxNbhd : IsOpen fxNbhd
  /-- Openness of `flatNbhd`. -/
  isOpen_flatNbhd : IsOpen flatNbhd
  /-- Membership `x₀ ∈ stateNbhd`. -/
  x₀_mem_stateNbhd : x₀ ∈ stateNbhd
  /-- Membership `u₀ ∈ inputNbhd`. -/
  u₀_mem_inputNbhd : u₀ ∈ inputNbhd
  /-- Membership `E.g x₀ u₀ ∈ extNbhd`. -/
  g_mem_extNbhd : E.g x₀ u₀ ∈ extNbhd
  /-- Product neighborhood lies in `E.domain`. -/
  nbhd_subset_domain : stateNbhd ×ˢ inputNbhd ⊆ E.domain
  /-- Flat-output map `y = \varphi(\zeta_{[-Q₁, -1]}, x, u, u_{[1, Q₂]})`. -/
  φ : ShiftJet m (fun j ↦ -(Q₁ j : ℤ)) (fun _ ↦ -1) → (Fin n → ℝ) → (Fin m → ℝ) →
      ShiftJet m (fun _ ↦ 1) (fun j ↦ (Q₂ j : ℤ)) → (Fin m → ℝ)
  /-- State parameterizing map `x = F_x(y_{[-R₁, R₂ - 1]})`. -/
  Fx : ShiftJet m (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) → (Fin n → ℝ)
  /-- Input parameterizing map `u = F_u(y_{[-R₁, R₂]})`. -/
  Fu : ShiftJet m (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) → (Fin m → ℝ)
  /-- Smoothness of `\varphi` on the product cylinder neighborhood. -/
  contDiffOn_φ : ContDiffOn ℝ ∞
    (fun p : ShiftJet m (fun j ↦ -(Q₁ j : ℤ)) (fun _ ↦ -1) ×
        ((Fin n → ℝ) × (Fin m → ℝ)) ×
        ShiftJet m (fun _ ↦ 1) (fun j ↦ (Q₂ j : ℤ)) ↦
      φ p.1 p.2.1.1 p.2.1.2 p.2.2)
    ((jetCylinder extNbhd) ×ˢ (stateNbhd ×ˢ inputNbhd) ×ˢ (jetCylinder inputNbhd))
  /-- Smoothness of `F_x` on `fxNbhd`. -/
  contDiffOn_Fx : ContDiffOn ℝ ∞ Fx fxNbhd
  /-- Smoothness of `F_u` on `flatNbhd`. -/
  contDiffOn_Fu : ContDiffOn ℝ ∞ Fu flatNbhd
  /-- Projection from `flatNbhd` lands in `fxNbhd`, and `F_u` lands in `inputNbhd`. -/
  flatNbhd_compat : ∀ w ∈ flatNbhd,
    shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega) w ∈ fxNbhd ∧ Fu w ∈ inputNbhd
  /-- `F_x` maps `fxNbhd` into `stateNbhd`. -/
  Fx_mem_stateNbhd : ∀ w ∈ fxNbhd, Fx w ∈ stateNbhd
  /-- Equilibrium consistency of the flat-output neighborhood and parameterization. -/
  eq_consistent :
    let y₀ := φ (trajJet (fun _ ↦ E.g x₀ u₀) _ _ 0) x₀ u₀ (trajJet (fun _ ↦ u₀) _ _ 0)
    let y₀_jet := trajJet (fun _ ↦ y₀) (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) 0
    y₀_jet ∈ flatNbhd ∧
      Fx (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega) y₀_jet) = x₀ ∧ Fu y₀_jet = u₀
  /-- Forward correspondence for the state parameterization `Fx` on the reduced finite window
  `[t₀ - (sup R₁ + sup Q₁), t₀ + (sup R₂ - 1 + sup Q₂)]`. -/
  traj_to_flat_Fx : ∀ (t₀ : ℤ) (x : ℤ → Fin n → ℝ) (u ζ : ℤ → Fin m → ℝ),
    IsExtendedTrajectoryOn E
      (t₀ - ((Finset.univ.sup R₁ + Finset.univ.sup Q₁ : ℕ) : ℤ))
      (t₀ + (((Finset.univ.sup R₂ : ℕ) : ℤ) - 1 + (Finset.univ.sup Q₂ : ℕ))) x u ζ →
    x t₀ ∈ stateNbhd →
    (∀ t : ℤ,
      t₀ - ((Finset.univ.sup R₁ + Finset.univ.sup Q₁ : ℕ) : ℤ) ≤ t →
      t ≤ t₀ + (((Finset.univ.sup R₂ : ℕ) : ℤ) - 1 + (Finset.univ.sup Q₂ : ℕ)) →
      x t ∈ stateNbhd ∧ u t ∈ inputNbhd ∧ ζ t ∈ extNbhd) →
    let y := fun t ↦ φ (trajJet ζ _ _ t) (x t) (u t) (trajJet u _ _ t)
    trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) t₀ ∈ fxNbhd ∧
      Fx (trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) t₀) = x t₀
  /-- Forward correspondence from local finite-window extended trajectories in the neighborhood
  to flat-output jets and inverse recovery of `(x t₀, u t₀)`. -/
  traj_to_flat : ∀ (t₀ : ℤ) (x : ℤ → Fin n → ℝ) (u ζ : ℤ → Fin m → ℝ),
    IsExtendedTrajectoryOn E
      (t₀ - ((Finset.univ.sup R₁ + Finset.univ.sup Q₁ : ℕ) : ℤ))
      (t₀ + ((Finset.univ.sup R₂ + Finset.univ.sup Q₂ : ℕ) : ℤ)) x u ζ →
    (∀ t : ℤ,
      t₀ - ((Finset.univ.sup R₁ + Finset.univ.sup Q₁ : ℕ) : ℤ) ≤ t →
      t ≤ t₀ + ((Finset.univ.sup R₂ + Finset.univ.sup Q₂ : ℕ) : ℤ) →
      x t ∈ stateNbhd ∧ u t ∈ inputNbhd ∧ ζ t ∈ extNbhd) →
    let y := fun t ↦ φ (trajJet ζ _ _ t) (x t) (u t) (trajJet u _ _ t)
    trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) t₀ ∈ flatNbhd ∧
      Fx (trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) t₀) = x t₀ ∧
      Fu (trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) t₀) = u t₀
  /-- Inverse step correspondence from a local flat-output jet `w ∈ flatNbhd` (with shifted
  state jet in `fxNbhd`) to plant dynamics at `t₀`. -/
  flat_to_step : ∀ (t₀ : ℤ) (y : ℤ → Fin m → ℝ),
    let w := trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) t₀
    w ∈ flatNbhd →
    (shiftJetStep (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1))
      (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega) w) ∈ fxNbhd →
    let x := fun t ↦ Fx (trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) t)
    let u := Fu w
    let ζ := E.g (x t₀) u
    (x t₀, u) ∈ E.domain ∧ x (t₀ + 1) = E.f (x t₀) u ∧
      x t₀ ∈ stateNbhd ∧ u ∈ inputNbhd ∧ ζ ∈ extNbhd
  /-- Inverse output recovery from local finite-window flat-output jets in `flatNbhd`. -/
  flat_to_output : ∀ (t₀ : ℤ) (y : ℤ → Fin m → ℝ),
    (∀ s : ℤ,
      t₀ - ((Finset.univ.sup Q₁ : ℕ) : ℤ) ≤ s →
      s ≤ t₀ + ((Finset.univ.sup Q₂ : ℕ) : ℤ) →
      trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) s ∈ flatNbhd) →
    let x := fun t ↦ Fx (trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) t)
    let u := fun t ↦ Fu (trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) t)
    let ζ := fun t ↦ E.g (x t) (u t)
    φ (trajJet ζ _ _ t₀) (x t₀) (u t₀) (trajJet u _ _ t₀) = y t₀

/-- Bi-infinite specialization of `FlatRepresentation.traj_to_flat`. -/
theorem FlatRepresentation.traj_to_flat_biinfinite {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂)
    (x : ℤ → Fin n → ℝ) (u ζ : ℤ → Fin m → ℝ)
    (htraj : IsExtendedTrajectory E x u ζ)
    (hnbhd : ∀ t, x t ∈ F.stateNbhd ∧ u t ∈ F.inputNbhd ∧ ζ t ∈ F.extNbhd) :
    let y := fun t ↦ F.φ (trajJet ζ _ _ t) (x t) (u t) (trajJet u _ _ t)
    ∀ t, trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) t ∈ F.flatNbhd ∧
      F.Fx (trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) t) = x t ∧
      F.Fu (trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) t) = u t :=
  by
    dsimp only
    intro t
    exact F.traj_to_flat t x u ζ (htraj.isExtendedTrajectoryOn _ _) (fun s _ _ ↦ hnbhd s)

private theorem FlatRepresentation.step_proj_mem_fxNbhd {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂) {y : ℤ → Fin m → ℝ} {t : ℤ}
    (ht1 : trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) (t + 1) ∈ F.flatNbhd) :
    (shiftJetStep (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1))
      (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega)
        (trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) t)) ∈ F.fxNbhd := by
  rw [shiftJetProj_trajJet, shiftJetStep_trajJet, ← shiftJetProj_trajJet (A := fun j ↦ -(R₁ j : ℤ))
    (B := fun j ↦ (R₂ j : ℤ)) y (fun _ ↦ le_rfl) (fun j ↦ by omega) (t + 1)]
  exact (F.flatNbhd_compat _ ht1).1

/-- Bi-infinite specialization of `FlatRepresentation.flat_to_step` and
`FlatRepresentation.flat_to_output`. -/
theorem FlatRepresentation.flat_to_traj_biinfinite {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂)
    (y : ℤ → Fin m → ℝ)
    (hy : ∀ t, trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) t ∈ F.flatNbhd) :
    let x := fun t ↦ F.Fx (trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) t)
    let u := fun t ↦ F.Fu (trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) t)
    let ζ := fun t ↦ E.g (x t) (u t)
    IsExtendedTrajectory E x u ζ ∧
      (∀ t, x t ∈ F.stateNbhd ∧ u t ∈ F.inputNbhd ∧ ζ t ∈ F.extNbhd) ∧
      (∀ t, F.φ (trajJet ζ _ _ t) (x t) (u t) (trajJet u _ _ t) = y t) :=
  ⟨fun t ↦
      let h := F.flat_to_step t y (hy t) (F.step_proj_mem_fxNbhd (hy (t + 1)))
      ⟨h.1, h.2.1, rfl⟩,
    fun t ↦
      let h := F.flat_to_step t y (hy t) (F.step_proj_mem_fxNbhd (hy (t + 1)))
      ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
    fun t ↦ F.flat_to_output t y (fun s _ _ ↦ hy s)⟩

/-- Equilibrium flat output associated with a `FlatRepresentation`. -/
noncomputable def FlatRepresentation.eqOutput {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂) : Fin m → ℝ :=
  F.φ (trajJet (fun _ ↦ E.g x₀ u₀) _ _ 0) x₀ u₀ (trajJet (fun _ ↦ u₀) _ _ 0)

theorem FlatRepresentation.eqOutput_def {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂) :
    F.eqOutput = F.φ (trajJet (fun _ ↦ E.g x₀ u₀) _ _ 0) x₀ u₀ (trajJet (fun _ ↦ u₀) _ _ 0) := by
  dsimp only [FlatRepresentation.eqOutput]

/-- Any point admitting a `FlatRepresentation` is an equilibrium of `E`. -/
theorem FlatRepresentation.isEquilibrium {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂) :
    IsEquilibrium E.toDiscretePlant x₀ u₀ := by
  refine ⟨F.nbhd_subset_domain ⟨F.x₀_mem_stateNbhd, F.u₀_mem_inputNbhd⟩, ?_⟩
  obtain ⟨hmem, hFx, hFu⟩ := F.eq_consistent
  have hconst : ∀ t, trajJet (fun _ ↦ F.eqOutput)
      (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) t ∈ F.flatNbhd := by
    intro t
    rw [trajJet_const_eq F.eqOutput _ _ t 0]
    exact hmem
  have htraj := (F.flat_to_traj_biinfinite (fun _ ↦ F.eqOutput) hconst).1
  have hstep := (htraj 0).2.1
  have hproj : shiftJetProj (A := fun j ↦ -(R₁ j : ℤ)) (B := fun j ↦ (R₂ j : ℤ))
      (A' := fun j ↦ -(R₁ j : ℤ)) (B' := fun j ↦ (R₂ j : ℤ) - 1)
      (fun _ ↦ le_rfl) (fun j ↦ by omega)
      (trajJet (fun _ ↦ F.eqOutput) (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) 0) =
      trajJet (fun _ ↦ F.eqOutput) (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) 0 :=
    shiftJetProj_trajJet _ _ _ 0
  have hx0 : F.Fx (trajJet (fun _ ↦ F.eqOutput)
      (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) 0) = x₀ := by
    rw [← hproj]
    exact hFx
  have hx1 : F.Fx (trajJet (fun _ ↦ F.eqOutput)
      (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) (0 + 1)) = x₀ := by
    rw [trajJet_const_eq F.eqOutput _ _ (0 + 1) 0]
    exact hx0
  have hu0 : F.Fu (trajJet (fun _ ↦ F.eqOutput)
      (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) 0) = u₀ := hFu
  dsimp only at hstep
  rw [hx0, hx1, hu0] at hstep
  exact hstep.symm

/-- Every flat-output component `j` must appear with at least one shift (`R₁ j + R₂ j ≥ 1`) in any
`FlatRepresentation`. -/
theorem FlatRepresentation.one_le_shift_order {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂) (j : Fin m) :
    1 ≤ R₁ j + R₂ j := by
  by_contra hlt
  have hR1 : R₁ j = 0 := by omega
  have hR2 : R₂ j = 0 := by omega
  let y₀ : Fin m → ℝ := F.eqOutput
  let y₀_fu : ShiftJet m (fun k ↦ -(R₁ k : ℤ)) (fun k ↦ (R₂ k : ℤ)) :=
    trajJet (fun _ ↦ y₀) (fun k ↦ -(R₁ k : ℤ)) (fun k ↦ (R₂ k : ℤ)) 0
  let y₀_fx : ShiftJet m (fun k ↦ -(R₁ k : ℤ)) (fun k ↦ (R₂ k : ℤ) - 1) :=
    trajJet (fun _ ↦ y₀) (fun k ↦ -(R₁ k : ℤ)) (fun k ↦ (R₂ k : ℤ) - 1) 0
  obtain ⟨hmem0, hFx0, hFu0⟩ := F.eq_consistent
  have hproj0 : shiftJetProj (A := fun k ↦ -(R₁ k : ℤ)) (B := fun k ↦ (R₂ k : ℤ))
      (A' := fun k ↦ -(R₁ k : ℤ)) (B' := fun k ↦ (R₂ k : ℤ) - 1)
      (fun _ ↦ le_rfl) (fun k ↦ by omega) y₀_fu = y₀_fx :=
    shiftJetProj_trajJet _ _ _ 0
  have hFx_y₀ : F.Fx y₀_fx = x₀ := by
    rw [← hproj0]
    exact hFx0
  have hFu_y₀ : F.Fu y₀_fu = u₀ := hFu0
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp F.isOpen_flatNbhd y₀_fu hmem0
  let y_h : ℝ → ℤ → Fin m → ℝ := fun h t k ↦ if t = 0 ∧ k = j then y₀ j + h else y₀ k
  let e_j : ShiftJet m (fun k ↦ -(R₁ k : ℤ)) (fun k ↦ (R₂ k : ℤ)) :=
    fun idx ↦ if idx.1 = j ∧ idx.2.val = 0 then 1 else 0
  have he_norm : ‖e_j‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro idx
    dsimp only [e_j]
    split_ifs <;> norm_num
  have hjet_fx : ∀ (h : ℝ) (t : ℤ),
      trajJet (y_h h) (fun k ↦ -(R₁ k : ℤ)) (fun k ↦ (R₂ k : ℤ) - 1) t = y₀_fx := by
    intro h t
    ext ⟨k, s, hs⟩
    simp only [trajJet_apply, y_h, y₀_fx]
    by_cases hkj : k = j
    · subst hkj
      have hs1 : (-(R₁ k : ℤ)) ≤ s := hs.1
      have hs2 : s ≤ (R₂ k : ℤ) - 1 := hs.2
      omega
    · simp [hkj]
  have hjet_fu_ne : ∀ (h : ℝ) {t : ℤ} (_ht : t ≠ 0),
      trajJet (y_h h) (fun k ↦ -(R₁ k : ℤ)) (fun k ↦ (R₂ k : ℤ)) t = y₀_fu := by
    intro h t ht
    ext ⟨k, s, hs⟩
    simp only [trajJet_apply, y_h, y₀_fu]
    by_cases hkj : k = j
    · subst hkj
      have hs1 : (-(R₁ k : ℤ)) ≤ s := hs.1
      have hs2 : s ≤ (R₂ k : ℤ) := hs.2
      have hs0 : s = 0 := by omega
      subst hs0
      simp [ht]
    · simp [hkj]
  have hjet_fu_zero : ∀ h : ℝ,
      trajJet (y_h h) (fun k ↦ -(R₁ k : ℤ)) (fun k ↦ (R₂ k : ℤ)) 0 = y₀_fu + h • e_j := by
    intro h
    ext ⟨k, s, hs⟩
    simp only [trajJet_apply, y_h, y₀_fu, e_j, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hkj : k = j
    · subst hkj
      have hs1 : (-(R₁ k : ℤ)) ≤ s := hs.1
      have hs2 : s ≤ (R₂ k : ℤ) := hs.2
      have hs0 : s = 0 := by omega
      subst hs0
      simp
    · simp [hkj]
  have hmem_ball : ∀ h ∈ Metric.ball (0 : ℝ) δ, y₀_fu + h • e_j ∈ Metric.ball y₀_fu δ := by
    intro h hh
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    rw [Metric.mem_ball, dist_zero_right] at hh
    calc ‖h‖ * ‖e_j‖ ≤ ‖h‖ * 1 := mul_le_mul_of_nonneg_left he_norm (norm_nonneg h)
      _ = ‖h‖ := mul_one _
      _ < δ := hh
  have hflat_all : ∀ h ∈ Metric.ball (0 : ℝ) δ, ∀ t : ℤ,
      trajJet (y_h h) (fun k ↦ -(R₁ k : ℤ)) (fun k ↦ (R₂ k : ℤ)) t ∈ F.flatNbhd := by
    intro h hh t
    by_cases ht : t = 0
    · subst ht
      rw [hjet_fu_zero]
      exact hball (hmem_ball h hh)
    · rw [hjet_fu_ne h ht]
      exact hmem0
  let γ : ℝ → Fin m → ℝ := fun h ↦ F.Fu (y₀_fu + h • e_j)
  have hγ_step : ∀ h ∈ Metric.ball (0 : ℝ) δ, (x₀, γ h) ∈ E.domain ∧ E.f x₀ (γ h) = x₀ := by
    intro h hh
    have htraj := (F.flat_to_traj_biinfinite (y_h h) (hflat_all h hh)).1 0
    dsimp only at htraj
    rw [hjet_fx h 0, hjet_fx h (0 + 1), hjet_fu_zero h, hFx_y₀] at htraj
    exact ⟨htraj.1, htraj.2.1.symm⟩
  have hγ_diff : DifferentiableOn ℝ γ (Metric.ball (0 : ℝ) δ) := by
    intro h hh
    have haff : ContDiffAt ℝ ∞ (fun r : ℝ ↦ y₀_fu + r • e_j) h :=
      contDiff_const.add (contDiff_id.smul contDiff_const) |>.contDiffAt
    have hFu_at : ContDiffAt ℝ ∞ F.Fu (y₀_fu + h • e_j) :=
      F.contDiffOn_Fu.contDiffAt (F.isOpen_flatNbhd.mem_nhds (hball (hmem_ball h hh)))
    exact ((hFu_at.comp h haff).differentiableAt (by simp)).differentiableWithinAt
  have hγ_deriv : ∀ h ∈ Metric.ball (0 : ℝ) δ, deriv γ h = 0 := by
    intro h hh
    obtain ⟨hdom_h, _⟩ := hγ_step h hh
    have hFu_diff_h : DifferentiableAt ℝ γ h :=
      (hγ_diff h hh).differentiableAt (Metric.isOpen_ball.mem_nhds hh)
    have hf_cont_h : ContDiffAt ℝ ∞ E.f.uncurry (x₀, γ h) :=
      E.contDiffOn_f.contDiffAt (E.isOpen_domain.mem_nhds hdom_h)
    have hfu_diff_h : DifferentiableAt ℝ (fun u' ↦ E.f x₀ u') (γ h) :=
      (hf_cont_h.differentiableAt (by simp)).comp (γ h)
        ((hasFDerivAt_const (𝕜 := ℝ) x₀ (γ h)).prodMk (hasFDerivAt_id (γ h)) |>.differentiableAt)
    have hcomp : HasDerivAt (fun r ↦ E.f x₀ (γ r))
        ((fderiv ℝ (fun u' ↦ E.f x₀ u') (γ h)) (deriv γ h)) h :=
      hfu_diff_h.hasFDerivAt.comp_hasDerivAt h hFu_diff_h.hasDerivAt
    have hev : (fun r ↦ E.f x₀ (γ r)) =ᶠ[𝓝 h] fun _ ↦ x₀ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hh] with r hr
      exact (hγ_step r hr).2
    have hderiv_zero : deriv (fun r ↦ E.f x₀ (γ r)) h = 0 := by
      rw [hev.deriv_eq, deriv_const]
    have hker : (fderiv ℝ (fun u' ↦ E.f x₀ u') (γ h)) (deriv γ h) =
        (fderiv ℝ (fun u' ↦ E.f x₀ u') (γ h)) 0 := by
      rw [← hcomp.deriv, hderiv_zero, map_zero]
    exact ((rank_jacU_eq_m_iff_injective hfu_diff_h).mp (E.rank_jacU x₀ (γ h) hdom_h)) hker
  have hγ_const : ∀ h ∈ Metric.ball (0 : ℝ) δ, γ h = γ 0 := by
    intro h hh
    refine (convex_ball (0 : ℝ) δ).is_const_of_fderivWithin_eq_zero hγ_diff (fun r hr ↦ ?_)
      hh (Metric.mem_ball_self hδ)
    have hγ_at : DifferentiableAt ℝ γ r :=
      (hγ_diff r hr).differentiableAt (Metric.isOpen_ball.mem_nhds hr)
    rw [hγ_at.fderivWithin (Metric.isOpen_ball.uniqueDiffWithinAt hr)]
    have hfderiv_eq : HasFDerivAt γ ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv γ r)) r :=
      hγ_at.hasDerivAt.hasFDerivAt
    rw [hfderiv_eq.fderiv, hγ_deriv r hr, ContinuousLinearMap.smulRight_zero]
  have hhalf_mem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by linarith)]
    linarith
  have hγ_half : γ (δ / 2) = u₀ := by
    rw [hγ_const (δ / 2) hhalf_mem]
    simp [γ, hFu_y₀]
  have hinv0 := (F.flat_to_traj_biinfinite (y_h (δ / 2)) (hflat_all (δ / 2) hhalf_mem)).2.2 0
  dsimp only at hinv0
  have hx_all : ∀ t, F.Fx (trajJet (y_h (δ / 2))
      (fun k ↦ -(R₁ k : ℤ)) (fun k ↦ (R₂ k : ℤ) - 1) t) = x₀ := fun t ↦ by
    rw [hjet_fx (δ / 2) t, hFx_y₀]
  have hu_all : ∀ t, F.Fu (trajJet (y_h (δ / 2))
      (fun k ↦ -(R₁ k : ℤ)) (fun k ↦ (R₂ k : ℤ)) t) = u₀ := by
    intro t
    by_cases ht : t = 0
    · subst ht
      rw [hjet_fu_zero]
      exact hγ_half
    · rw [hjet_fu_ne (δ / 2) ht, hFu_y₀]
  simp_rw [hx_all, hu_all] at hinv0
  have hy_eq_j : y₀ j = y_h (δ / 2) 0 j := congrFun hinv0 j
  change y₀ j = (if (0 : ℤ) = 0 ∧ j = j then y₀ j + δ / 2 else y₀ j) at hy_eq_j
  simp only [and_self, ↓reduceIte] at hy_eq_j
  linarith

/-- In a forward-flat representation (`R₁ = 0`), every flat-output component has `R₂ j ≥ 1`. -/
theorem FlatRepresentation.one_le_R2_of_forward {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₂ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ 0 Q₂ 0 R₂) (j : Fin m) :
    1 ≤ R₂ j := by
  have h := F.one_le_shift_order j
  simp only [Pi.zero_apply, zero_add] at h
  exact h

/-- In a backward-flat representation (`R₂ = 0`), every flat-output component has `R₁ j ≥ 1`. -/
theorem FlatRepresentation.one_le_R1_of_backward {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ R₁ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ 0 R₁ 0) (j : Fin m) :
    1 ≤ R₁ j := by
  have h := F.one_le_shift_order j
  simp only [Pi.zero_apply, add_zero] at h
  exact h

/-- Difference flatness of `E` around `(x₀, u₀)`. -/
def IsFlatAt {n m : ℕ} (E : ExtendedPlant n m) (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ) : Prop :=
  ∃ Q₁ Q₂ R₁ R₂ : Fin m → ℕ, Nonempty (FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂)

theorem isFlatAt_def {n m : ℕ} (E : ExtendedPlant n m) (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ) :
    IsFlatAt E x₀ u₀ =
      (∃ Q₁ Q₂ R₁ R₂ : Fin m → ℕ, Nonempty (FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂)) := by
  dsimp only [IsFlatAt]

theorem isFlatAt_iff {n m : ℕ} (E : ExtendedPlant n m) (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ) :
    IsFlatAt E x₀ u₀ ↔
      ∃ Q₁ Q₂ R₁ R₂ : Fin m → ℕ, Nonempty (FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂) := by
  dsimp only [IsFlatAt]
  rfl

/-- Forward-flatness (`Q₁ = 0`, `R₁ = 0`) of `E` around `(x₀, u₀)`. -/
def IsForwardFlatAt {n m : ℕ} (E : ExtendedPlant n m)
    (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ) : Prop :=
  ∃ Q₂ R₂ : Fin m → ℕ, Nonempty (FlatRepresentation E x₀ u₀ 0 Q₂ 0 R₂)

theorem isForwardFlatAt_def {n m : ℕ} (E : ExtendedPlant n m)
    (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ) :
    IsForwardFlatAt E x₀ u₀ =
      (∃ Q₂ R₂ : Fin m → ℕ, Nonempty (FlatRepresentation E x₀ u₀ 0 Q₂ 0 R₂)) := by
  dsimp only [IsForwardFlatAt]

theorem isForwardFlatAt_iff {n m : ℕ} (E : ExtendedPlant n m)
    (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ) :
    IsForwardFlatAt E x₀ u₀ ↔
      ∃ Q₂ R₂ : Fin m → ℕ, Nonempty (FlatRepresentation E x₀ u₀ 0 Q₂ 0 R₂) := by
  dsimp only [IsForwardFlatAt]
  rfl

theorem IsForwardFlatAt.isFlatAt {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} (h : IsForwardFlatAt E x₀ u₀) :
    IsFlatAt E x₀ u₀ := by
  obtain ⟨Q₂, R₂, hF⟩ := h
  exact ⟨0, Q₂, 0, R₂, hF⟩

/-- Backward-flatness (`Q₂ = 0`, `R₂ = 0`) of `E` around `(x₀, u₀)`. -/
def IsBackwardFlatAt {n m : ℕ} (E : ExtendedPlant n m)
    (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ) : Prop :=
  ∃ Q₁ R₁ : Fin m → ℕ, Nonempty (FlatRepresentation E x₀ u₀ Q₁ 0 R₁ 0)

theorem isBackwardFlatAt_def {n m : ℕ} (E : ExtendedPlant n m)
    (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ) :
    IsBackwardFlatAt E x₀ u₀ =
      (∃ Q₁ R₁ : Fin m → ℕ, Nonempty (FlatRepresentation E x₀ u₀ Q₁ 0 R₁ 0)) := by
  dsimp only [IsBackwardFlatAt]

theorem isBackwardFlatAt_iff {n m : ℕ} (E : ExtendedPlant n m)
    (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ) :
    IsBackwardFlatAt E x₀ u₀ ↔
      ∃ Q₁ R₁ : Fin m → ℕ, Nonempty (FlatRepresentation E x₀ u₀ Q₁ 0 R₁ 0) := by
  dsimp only [IsBackwardFlatAt]
  rfl

theorem IsBackwardFlatAt.isFlatAt {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} (h : IsBackwardFlatAt E x₀ u₀) :
    IsFlatAt E x₀ u₀ := by
  obtain ⟨Q₁, R₁, hF⟩ := h
  exact ⟨Q₁, 0, R₁, 0, hF⟩

private lemma isEmpty_shiftIndex_zero_negOne (m : ℕ) :
    IsEmpty (ShiftIndex m (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun _ ↦ -1)) :=
  ⟨fun idx ↦ by
    have h1 : (0 : ℤ) ≤ idx.2.val := idx.2.property.1
    have h2 : idx.2.val ≤ -1 := idx.2.property.2
    omega⟩

private theorem forwardFlatRepresentationTransfer {n m : ℕ} {E₁ E₂ : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₂ R₂ : Fin m → ℕ}
    (hf : E₁.f = E₂.f) (hdom : E₁.domain = E₂.domain)
    (F : FlatRepresentation E₁ x₀ u₀ 0 Q₂ 0 R₂) :
    Nonempty (FlatRepresentation E₂ x₀ u₀ 0 Q₂ 0 R₂) := by
  have hempty : IsEmpty (ShiftIndex m (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun _ ↦ -1)) :=
    isEmpty_shiftIndex_zero_negOne m
  have h0_dom₁ : (x₀, u₀) ∈ E₁.domain :=
    F.nbhd_subset_domain ⟨F.x₀_mem_stateNbhd, F.u₀_mem_inputNbhd⟩
  have hg_cont : ContinuousOn E₁.g.uncurry E₁.domain := E₁.contDiffOn_g.continuousOn
  have hnhds_prod : (F.stateNbhd ×ˢ F.inputNbhd) ∩
      (E₁.domain ∩ E₁.g.uncurry ⁻¹' F.extNbhd) ∈ 𝓝 (x₀, u₀) :=
    Filter.inter_mem
      ((F.isOpen_stateNbhd.prod F.isOpen_inputNbhd).mem_nhds
        ⟨F.x₀_mem_stateNbhd, F.u₀_mem_inputNbhd⟩)
      ((hg_cont.continuousAt (E₁.isOpen_domain.mem_nhds h0_dom₁)).preimage_mem_nhds
        (F.isOpen_extNbhd.mem_nhds F.g_mem_extNbhd) |> Filter.inter_mem
        (E₁.isOpen_domain.mem_nhds h0_dom₁))
  obtain ⟨Ux, Uu, hUx_open, hx₀_Ux, hUu_open, hu₀_Uu, hUxUu_sub⟩ :=
    mem_nhds_prod_iff'.mp hnhds_prod
  obtain ⟨hy₀_mem, hy₀_Fx, hy₀_Fu⟩ := F.eq_consistent
  let y₀ := F.φ (trajJet (fun _ ↦ E₁.g x₀ u₀)
    (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun _ ↦ -1) 0) x₀ u₀
    (trajJet (fun _ ↦ u₀) (fun _ ↦ 1) (fun j ↦ (Q₂ j : ℤ)) 0)
  let y₀_jet := trajJet (fun _ ↦ y₀)
    (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun j ↦ (R₂ j : ℤ)) 0
  let fxNbhd' : Set (ShiftJet m (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1)) :=
    F.fxNbhd ∩ F.Fx ⁻¹' Ux
  have hfx'_open : IsOpen fxNbhd' :=
    F.contDiffOn_Fx.continuousOn.isOpen_inter_preimage F.isOpen_fxNbhd hUx_open
  have hfx'_mem : shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega) y₀_jet ∈ fxNbhd' :=
    ⟨(F.flatNbhd_compat y₀_jet hy₀_mem).1, by
      change F.Fx (shiftJetProj _ _ y₀_jet) ∈ Ux
      rw [hy₀_Fx]
      exact hx₀_Ux⟩
  let flatNbhd' : Set (ShiftJet m (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun j ↦ (R₂ j : ℤ))) :=
    (F.flatNbhd ∩ F.Fu ⁻¹' Uu) ∩ (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega)) ⁻¹' fxNbhd'
  have hflat'_open : IsOpen flatNbhd' :=
    ((F.contDiffOn_Fu.continuousOn.isOpen_inter_preimage F.isOpen_flatNbhd hUu_open).inter
      (hfx'_open.preimage (ContinuousLinearMap.continuous _)))
  have hflat'_mem : y₀_jet ∈ flatNbhd' :=
    ⟨⟨hy₀_mem, by
      change F.Fu y₀_jet ∈ Uu
      rw [hy₀_Fu]
      exact hu₀_Uu⟩, hfx'_mem⟩
  refine ⟨{
    stateNbhd := Ux
    inputNbhd := Uu
    extNbhd := Set.univ
    fxNbhd := fxNbhd'
    flatNbhd := flatNbhd'
    isOpen_stateNbhd := hUx_open
    isOpen_inputNbhd := hUu_open
    isOpen_extNbhd := isOpen_univ
    isOpen_fxNbhd := hfx'_open
    isOpen_flatNbhd := hflat'_open
    x₀_mem_stateNbhd := hx₀_Ux
    u₀_mem_inputNbhd := hu₀_Uu
    g_mem_extNbhd := trivial
    nbhd_subset_domain := fun p hp ↦ hdom ▸ (hUxUu_sub hp).2.1
    φ := F.φ
    Fx := F.Fx
    Fu := F.Fu
    contDiffOn_φ := F.contDiffOn_φ.mono fun p hp ↦ by
      refine ⟨(mem_jetCylinder_iff _ _).mpr fun idx ↦ hempty.elim idx,
        (hUxUu_sub hp.2.1).1, ?_⟩
      refine jetCylinder_mono (fun u hu ↦ ?_) hp.2.2
      exact (hUxUu_sub (Set.mk_mem_prod hx₀_Ux hu)).1.2
    contDiffOn_Fx := F.contDiffOn_Fx.mono Set.inter_subset_left
    contDiffOn_Fu := F.contDiffOn_Fu.mono (Set.inter_subset_left.trans Set.inter_subset_left)
    flatNbhd_compat := fun w hw ↦ ⟨hw.2, hw.1.2⟩
    Fx_mem_stateNbhd := fun _ hw ↦ hw.2
    eq_consistent := by
      have hjet_eq : trajJet (fun _ ↦ E₂.g x₀ u₀)
          (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun _ ↦ -1) 0 =
          trajJet (fun _ ↦ E₁.g x₀ u₀)
          (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun _ ↦ -1) 0 := by
        ext idx
        exact hempty.elim idx
      dsimp only
      rw [hjet_eq]
      exact ⟨hflat'_mem, hy₀_Fx, hy₀_Fu⟩
    traj_to_flat_Fx := fun t₀ x u ζ htraj hx₀ hnbhd ↦ by
      let ζ₁ : ℤ → Fin m → ℝ := fun t ↦ E₁.g (x t) (u t)
      have htraj₁ : IsExtendedTrajectoryOn E₁ _ _ x u ζ₁ := fun t ht1 ht2 ↦
        ⟨hdom ▸ (htraj t ht1 ht2).1, hf ▸ (htraj t ht1 ht2).2.1, rfl⟩
      have hnbhd₁ : ∀ t : ℤ,
          t₀ - ((Finset.univ.sup (0 : Fin m → ℕ) + Finset.univ.sup (0 : Fin m → ℕ) : ℕ) : ℤ) ≤ t →
          t ≤ t₀ + (((Finset.univ.sup R₂ : ℕ) : ℤ) - 1 + (Finset.univ.sup Q₂ : ℕ)) →
          x t ∈ F.stateNbhd ∧ u t ∈ F.inputNbhd ∧ ζ₁ t ∈ F.extNbhd := by
        intro t ht1 ht2
        have hxu := hUxUu_sub (Set.mk_mem_prod (hnbhd t ht1 ht2).1 (hnbhd t ht1 ht2).2.1)
        exact ⟨hxu.1.1, hxu.1.2, hxu.2.2⟩
      obtain ⟨hmem_fx, hFx_s⟩ := F.traj_to_flat_Fx t₀ x u ζ₁ htraj₁
        (hUxUu_sub (Set.mk_mem_prod hx₀ hu₀_Uu)).1.1 hnbhd₁
      have hy_eq : (fun r ↦ F.φ (trajJet ζ _ _ r) (x r) (u r) (trajJet u _ _ r)) =
          (fun r ↦ F.φ (trajJet ζ₁ _ _ r) (x r) (u r) (trajJet u _ _ r)) := funext fun r ↦ by
        have hjet_r : trajJet ζ (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun _ ↦ -1) r =
            trajJet ζ₁ (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun _ ↦ -1) r := by
          ext idx
          exact hempty.elim idx
        rw [hjet_r]
      dsimp only
      rw [← hy_eq] at hmem_fx hFx_s
      refine ⟨⟨hmem_fx, ?_⟩, hFx_s⟩
      change F.Fx _ ∈ Ux
      rw [hFx_s]
      exact hx₀
    traj_to_flat := fun t₀ x u ζ htraj hnbhd ↦ by
      let ζ₁ : ℤ → Fin m → ℝ := fun t ↦ E₁.g (x t) (u t)
      have htraj₁ : IsExtendedTrajectoryOn E₁ _ _ x u ζ₁ := fun t ht1 ht2 ↦
        ⟨hdom ▸ (htraj t ht1 ht2).1, hf ▸ (htraj t ht1 ht2).2.1, rfl⟩
      have hnbhd₁ : ∀ t : ℤ,
          t₀ - ((Finset.univ.sup (0 : Fin m → ℕ) + Finset.univ.sup (0 : Fin m → ℕ) : ℕ) : ℤ) ≤ t →
          t ≤ t₀ + ((Finset.univ.sup R₂ + Finset.univ.sup Q₂ : ℕ) : ℤ) →
          x t ∈ F.stateNbhd ∧ u t ∈ F.inputNbhd ∧ ζ₁ t ∈ F.extNbhd := by
        intro t ht1 ht2
        have hxu := hUxUu_sub (Set.mk_mem_prod (hnbhd t ht1 ht2).1 (hnbhd t ht1 ht2).2.1)
        exact ⟨hxu.1.1, hxu.1.2, hxu.2.2⟩
      obtain ⟨hmem_s, hFx_s, hFu_s⟩ := F.traj_to_flat t₀ x u ζ₁ htraj₁ hnbhd₁
      have hφ_eq : ∀ r,
          F.φ (trajJet ζ _ _ r) (x r) (u r) (trajJet u _ _ r) =
          F.φ (trajJet ζ₁ _ _ r) (x r) (u r) (trajJet u _ _ r) := fun r ↦ by
        have hjet_r : trajJet ζ (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun _ ↦ -1) r =
            trajJet ζ₁ (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun _ ↦ -1) r := by
          ext idx
          exact hempty.elim idx
        rw [hjet_r]
      have hy_eq : (fun r ↦ F.φ (trajJet ζ _ _ r) (x r) (u r) (trajJet u _ _ r)) =
          (fun r ↦ F.φ (trajJet ζ₁ _ _ r) (x r) (u r) (trajJet u _ _ r)) := funext hφ_eq
      have ht₀_mem := hnbhd t₀ (by omega) (by omega)
      dsimp only
      rw [← hy_eq] at hmem_s hFx_s hFu_s
      refine ⟨⟨⟨hmem_s, ?_⟩, ?_⟩, hFx_s, hFu_s⟩
      · change F.Fu _ ∈ Uu
        rw [hFu_s]
        exact ht₀_mem.2.1
      · change shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega)
            (trajJet (fun r ↦ F.φ (trajJet ζ _ _ r) (x r) (u r) (trajJet u _ _ r))
              (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun j ↦ (R₂ j : ℤ)) t₀) ∈ fxNbhd'
        have hproj_s : shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega)
            (trajJet (fun r ↦ F.φ (trajJet ζ _ _ r) (x r) (u r) (trajJet u _ _ r))
              (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun j ↦ (R₂ j : ℤ)) t₀) =
            trajJet (fun r ↦ F.φ (trajJet ζ _ _ r) (x r) (u r) (trajJet u _ _ r))
              (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) t₀ :=
          shiftJetProj_trajJet _ _ _ t₀
        rw [hproj_s]
        refine ⟨?_, ?_⟩
        · have hproj_mem := (F.flatNbhd_compat _ hmem_s).1
          rw [hproj_s] at hproj_mem
          exact hproj_mem
        · change F.Fx _ ∈ Ux
          rw [hFx_s]
          exact ht₀_mem.1
    flat_to_step := fun t₀ y hy hstep ↦ by
      have hinv₁ := F.flat_to_step t₀ y hy.1.1 hstep.1
      refine ⟨hdom ▸ hinv₁.1, hf ▸ hinv₁.2.1, ?_, hy.1.2, trivial⟩
      have hproj_t : shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega)
          (trajJet y (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun j ↦ (R₂ j : ℤ)) t₀) =
          trajJet y (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) t₀ :=
        shiftJetProj_trajJet _ _ _ t₀
      have hfx_t : shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega)
          (trajJet y (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun j ↦ (R₂ j : ℤ)) t₀) ∈
          fxNbhd' := hy.2
      rw [hproj_t] at hfx_t
      exact hfx_t.2
    flat_to_output := fun t₀ y hy ↦ by
      have hy₁ : ∀ s : ℤ,
          t₀ - ((Finset.univ.sup (0 : Fin m → ℕ) : ℕ) : ℤ) ≤ s →
          s ≤ t₀ + ((Finset.univ.sup Q₂ : ℕ) : ℤ) →
          trajJet y (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun j ↦ (R₂ j : ℤ)) s ∈ F.flatNbhd :=
        fun s hs1 hs2 ↦ (hy s hs1 hs2).1.1
      have hinv₁ := F.flat_to_output t₀ y hy₁
      have hjet_t : trajJet (fun s ↦ E₂.g
            (F.Fx (trajJet y (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) s))
            (F.Fu (trajJet y (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun j ↦ (R₂ j : ℤ)) s)))
            (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun _ ↦ -1) t₀ =
          trajJet (fun s ↦ E₁.g
            (F.Fx (trajJet y (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) s))
            (F.Fu (trajJet y (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun j ↦ (R₂ j : ℤ)) s)))
            (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun _ ↦ -1) t₀ := by
        ext idx
        exact hempty.elim idx
      dsimp only
      rw [hjet_t]
      exact hinv₁
  }⟩

/-- Forward-flatness depends only on the plant dynamics `f` and domain, not on the choice of
extending function `g`. -/
theorem isForwardFlatAt_congr_plant {n m : ℕ} {E₁ E₂ : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ}
    (hf : E₁.f = E₂.f) (hdom : E₁.domain = E₂.domain) :
    IsForwardFlatAt E₁ x₀ u₀ ↔ IsForwardFlatAt E₂ x₀ u₀ := by
  constructor
  · rintro ⟨Q₂, R₂, ⟨F⟩⟩
    exact ⟨Q₂, R₂, forwardFlatRepresentationTransfer hf hdom F⟩
  · rintro ⟨Q₂, R₂, ⟨F⟩⟩
    exact ⟨Q₂, R₂, forwardFlatRepresentationTransfer hf.symm hdom.symm F⟩

end Dynamics.DiscreteTime
