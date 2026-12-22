module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import TauCeti.Topology.FilledHull

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Planar Analytic Centers: Equilibria, Enclosed Orbits, Conjugacy, and Canonical Families

Foundational definitions and API for planar autonomous vector fields `X : ℝ × ℝ → ℝ × ℝ`,
non-degenerate singular points, global integral curves on open sets, periodic orbits surrounding an
equilibrium (via `TauCeti.filledHull`), minimal positive periods, period annuli, real-analytic
partial diffeomorphisms and conjugacies, rotational Poincaré normal forms, potential Hamiltonian
systems, and linear involutive reversibility.

## Main declarations

- `Dynamics.IsPlanarSingularPt`, `Dynamics.planarJacobianDet`, `Dynamics.planarTrace`,
  `Dynamics.IsNonDegenerateSingularPt`, `Dynamics.planarJacobianDet_eq_partials`,
  `Dynamics.planarTrace_eq_partials`: singular points and partial-derivative linear invariants.
- `Dynamics.IsPlanarIntegralCurveIn`, `Dynamics.IsPlanarIntegralCurveIn.eq_of_contDiffOn`,
  `Dynamics.IsPeriodicOrbitSurrounding`, `Dynamics.orbitMinimalPeriod`,
  `Dynamics.DefinesPeriodicOrbitSurrounding`, `Dynamics.periodAnnulus`,
  `Dynamics.centerPeriodFun`, `Dynamics.IsPlanarCenter`, `Dynamics.IsNonDegeneratePlanarCenter`:
  global integral curves, enclosed periodic orbits, minimal periods, period annuli, and centers.
- `Dynamics.IsAnalyticDiffeomorph`, `Dynamics.AreAnalyticallyConjugateOn`,
  `Dynamics.AreLocallyAnalyticallyConjugateAt`: real-analytic diffeomorphisms and conjugacies,
  derivative similarity at equilibria, and pushforward of orbits, periods, and enclosure.
- `Dynamics.rotationalVectorField`, `Dynamics.rotationalEnergyPrimitive`,
  `Dynamics.rotationalHamiltonian`, `Dynamics.potentialVectorField`,
  `Dynamics.potentialHamiltonian`, `Dynamics.IsLinearInvolution`, `Dynamics.planarFlipY`,
  `Dynamics.IsReversibleOn`: canonical center families, reversibility, and benchmark witnesses.

## References

* F. J. S. Nascimento, *Analytic conjugation between planar differential systems and potential
  systems*, arXiv:2404.02036 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter Function Metric Set
open scoped ContDiff Topology

namespace Dynamics

/-! ### 1. Singular Points, Planar Trace, and Jacobian Determinant -/

section SingularAndLinearInvariants

private noncomputable def planarStdBasis : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
  (Pi.basisFun ℝ (Fin 2)).map (LinearEquiv.finTwoArrow ℝ ℝ)

private lemma planarStdBasis_eval :
    planarStdBasis 0 = ((1 : ℝ), (0 : ℝ)) ∧ planarStdBasis 1 = ((0 : ℝ), (1 : ℝ)) := by
  simp [planarStdBasis, LinearEquiv.finTwoArrow]

private lemma planarStdBasis_repr (v : ℝ × ℝ) :
    planarStdBasis.repr v 0 = v.1 ∧ planarStdBasis.repr v 1 = v.2 := by
  simp [planarStdBasis, LinearEquiv.finTwoArrow]

private lemma linearMap_det_planar (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) :
    LinearMap.det L = (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 := by
  rw [← LinearMap.det_toMatrix planarStdBasis, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, planarStdBasis_eval.1, planarStdBasis_eval.2,
    (planarStdBasis_repr _).1, (planarStdBasis_repr _).2]

private lemma linearMap_trace_planar (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) :
    LinearMap.trace ℝ (ℝ × ℝ) L = (L (1, 0)).1 + (L (0, 1)).2 := by
  rw [LinearMap.trace_eq_matrix_trace ℝ planarStdBasis L, Matrix.trace_fin_two]
  simp only [LinearMap.toMatrix_apply, planarStdBasis_eval.1, planarStdBasis_eval.2,
    (planarStdBasis_repr _).1, (planarStdBasis_repr _).2]

/-- A point `p ∈ ℝ × ℝ` is a singular point (equilibrium) of `X` if `X p = 0`. -/
def IsPlanarSingularPt (X : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : Prop := X p = 0

theorem isPlanarSingularPt_def (X : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    IsPlanarSingularPt X p = (X p = 0) := rfl

@[simp, grind =] theorem isPlanarSingularPt_iff {X : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ} :
    IsPlanarSingularPt X p ↔ X p = 0 := Iff.rfl

/-- The Jacobian determinant `det (DX(p))` of a planar vector field `X` at `p`. -/
noncomputable def planarJacobianDet (X : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ :=
  LinearMap.det (fderiv ℝ X p).toLinearMap

theorem planarJacobianDet_def (X : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    planarJacobianDet X p = LinearMap.det (fderiv ℝ X p).toLinearMap := rfl

/-- The linear trace `tr (DX(p))` of a planar vector field `X` at `p`. -/
noncomputable def planarTrace (X : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ :=
  LinearMap.trace ℝ (ℝ × ℝ) (fderiv ℝ X p).toLinearMap

theorem planarTrace_def (X : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    planarTrace X p = LinearMap.trace ℝ (ℝ × ℝ) (fderiv ℝ X p).toLinearMap := rfl

/-- Expression of `planarJacobianDet X p` in terms of `fderiv ℝ X p` on `(1, 0)` and `(0, 1)`. -/
theorem planarJacobianDet_eq_fderiv (X : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : planarJacobianDet X p =
    (fderiv ℝ X p (1, 0)).1 * (fderiv ℝ X p (0, 1)).2 -
      (fderiv ℝ X p (0, 1)).1 * (fderiv ℝ X p (1, 0)).2 :=
  linearMap_det_planar (fderiv ℝ X p).toLinearMap

/-- Expression of `planarTrace X p` in terms of `fderiv ℝ X p` on `(1, 0)` and `(0, 1)`. -/
theorem planarTrace_eq_fderiv (X : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    planarTrace X p = (fderiv ℝ X p (1, 0)).1 + (fderiv ℝ X p (0, 1)).2 :=
  linearMap_trace_planar (fderiv ℝ X p).toLinearMap

@[simp] theorem planarJacobianDet_const (c p : ℝ × ℝ) : planarJacobianDet (fun _ ↦ c) p = 0 := by
  simp [planarJacobianDet_eq_fderiv]

@[simp] theorem planarTrace_const (c p : ℝ × ℝ) : planarTrace (fun _ ↦ c) p = 0 := by
  simp [planarTrace_eq_fderiv]

@[simp] theorem planarJacobianDet_neg (X : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    planarJacobianDet (-X) p = planarJacobianDet X p := by
  rw [planarJacobianDet_eq_fderiv, planarJacobianDet_eq_fderiv, fderiv_neg]
  simp only [neg_apply, Prod.fst_neg, Prod.snd_neg]; ring

@[simp] theorem planarTrace_neg (X : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    planarTrace (-X) p = -planarTrace X p := by
  rw [planarTrace_eq_fderiv, planarTrace_eq_fderiv, fderiv_neg]
  simp only [neg_apply, Prod.fst_neg, Prod.snd_neg]; ring

private lemma partials_of_differentiableAt {X : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hX : DifferentiableAt ℝ X p) :
    HasDerivAt (fun x ↦ (X (x, p.2)).1) (fderiv ℝ X p (1, 0)).1 p.1 ∧
      HasDerivAt (fun x ↦ (X (x, p.2)).2) (fderiv ℝ X p (1, 0)).2 p.1 ∧
      HasDerivAt (fun y ↦ (X (p.1, y)).1) (fderiv ℝ X p (0, 1)).1 p.2 ∧
      HasDerivAt (fun y ↦ (X (p.1, y)).2) (fderiv ℝ X p (0, 1)).2 p.2 := by
  have hx : HasDerivAt (fun x ↦ X (x, p.2)) (fderiv ℝ X p (1, 0)) p.1 := by
    simpa [Function.comp_def] using hX.hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
  have hy : HasDerivAt (fun y ↦ X (p.1, y)) (fderiv ℝ X p (0, 1)) p.2 := by
    simpa [Function.comp_def] using hX.hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
  exact ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.1 hx,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.1 hx,
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.2 hy,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.2 hy⟩

/-- Partial-derivative formula `P_x Q_y - P_y Q_x` for `planarJacobianDet X p`. -/
theorem planarJacobianDet_eq_partials {X : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hX : DifferentiableAt ℝ X p) : planarJacobianDet X p =
      deriv (fun x ↦ (X (x, p.2)).1) p.1 * deriv (fun y ↦ (X (p.1, y)).2) p.2 -
        deriv (fun y ↦ (X (p.1, y)).1) p.2 * deriv (fun x ↦ (X (x, p.2)).2) p.1 := by
  obtain ⟨hx1, hx2, hy1, hy2⟩ := partials_of_differentiableAt hX
  rw [planarJacobianDet_eq_fderiv, ← hx1.deriv, ← hy2.deriv, ← hy1.deriv, ← hx2.deriv]

/-- Partial-derivative formula `P_x + Q_y` for `planarTrace X p`. -/
theorem planarTrace_eq_partials {X : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ} (hX : DifferentiableAt ℝ X p) :
    planarTrace X p = deriv (fun x ↦ (X (x, p.2)).1) p.1 + deriv (fun y ↦ (X (p.1, y)).2) p.2 := by
  obtain ⟨hx1, _, _, hy2⟩ := partials_of_differentiableAt hX
  rw [planarTrace_eq_fderiv, ← hx1.deriv, ← hy2.deriv]

/-- Non-degenerate singular point of `X`: `X p = 0` and `planarJacobianDet X p ≠ 0`. -/
def IsNonDegenerateSingularPt (X : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : Prop :=
  IsPlanarSingularPt X p ∧ planarJacobianDet X p ≠ 0

theorem isNonDegenerateSingularPt_def (X : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    IsNonDegenerateSingularPt X p = (IsPlanarSingularPt X p ∧ planarJacobianDet X p ≠ 0) := rfl

@[simp, grind =] theorem isNonDegenerateSingularPt_iff {X : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ} :
    IsNonDegenerateSingularPt X p ↔ X p = 0 ∧ planarJacobianDet X p ≠ 0 := by
  rw [isNonDegenerateSingularPt_def, isPlanarSingularPt_iff]

end SingularAndLinearInvariants

/-! ### 2. Integral Curves, Enclosed Periodic Orbits, Period Annulus, and Centers -/

section OrbitsAndCenters

variable {X : ℝ × ℝ → ℝ × ℝ} {Ω Ω₁ Ω₂ U : Set (ℝ × ℝ)} {p q : ℝ × ℝ} {γ γ₁ γ₂ : ℝ → ℝ × ℝ}

/-- Global integral curve of `X` in `Ω` starting at `q`. -/
def IsPlanarIntegralCurveIn (X : ℝ × ℝ → ℝ × ℝ) (Ω : Set (ℝ × ℝ)) (q : ℝ × ℝ)
    (γ : ℝ → ℝ × ℝ) : Prop := γ 0 = q ∧ (∀ t, γ t ∈ Ω) ∧ ∀ t, HasDerivAt γ (X (γ t)) t

theorem isPlanarIntegralCurveIn_def (X : ℝ × ℝ → ℝ × ℝ) (Ω : Set (ℝ × ℝ)) (q : ℝ × ℝ)
    (γ : ℝ → ℝ × ℝ) : IsPlanarIntegralCurveIn X Ω q γ =
      (γ 0 = q ∧ (∀ t, γ t ∈ Ω) ∧ ∀ t, HasDerivAt γ (X (γ t)) t) := rfl

@[simp, grind =] theorem isPlanarIntegralCurveIn_iff : IsPlanarIntegralCurveIn X Ω q γ ↔
    γ 0 = q ∧ (∀ t, γ t ∈ Ω) ∧ ∀ t, HasDerivAt γ (X (γ t)) t := Iff.rfl

/-- Every global integral curve of `X` in `Ω` is continuous on `ℝ`. -/
theorem IsPlanarIntegralCurveIn.continuous (hγ : IsPlanarIntegralCurveIn X Ω q γ) : Continuous γ :=
  continuous_iff_continuousAt.mpr fun t ↦ (hγ.2.2 t).continuousAt

/-- Enlarging the domain `Ω` preserves `IsPlanarIntegralCurveIn`. -/
theorem IsPlanarIntegralCurveIn.mono_domain (hsub : Ω₁ ⊆ Ω₂)
    (hγ : IsPlanarIntegralCurveIn X Ω₁ q γ) : IsPlanarIntegralCurveIn X Ω₂ q γ :=
  ⟨hγ.1, fun t ↦ hsub (hγ.2.1 t), hγ.2.2⟩

/-- Time-translation `t ↦ γ (t + s)` is an integral curve starting at `γ s`. -/
theorem IsPlanarIntegralCurveIn.shift (hγ : IsPlanarIntegralCurveIn X Ω q γ) (s : ℝ) :
    IsPlanarIntegralCurveIn X Ω (γ s) (fun t ↦ γ (t + s)) :=
  ⟨by simp, fun t ↦ hγ.2.1 (t + s), fun t ↦ by
    simpa [Function.comp_def] using (hγ.2.2 (t + s)).scomp t ((hasDerivAt_id' t).add_const s)⟩

/-- Time-reversal maps integral curves of `X` in `Ω` to integral curves of `-X` in `Ω`. -/
theorem IsPlanarIntegralCurveIn.comp_neg (hγ : IsPlanarIntegralCurveIn X Ω q γ) :
    IsPlanarIntegralCurveIn (-X) Ω q (fun t ↦ γ (-t)) :=
  ⟨by simpa using hγ.1, fun t ↦ hγ.2.1 (-t), fun t ↦ by
    simpa [Function.comp_def] using (hγ.2.2 (-t)).scomp t (hasDerivAt_neg t)⟩

/-- The constant curve at a singular point `p ∈ Ω` is a global integral curve of `X` in `Ω`. -/
theorem IsPlanarIntegralCurveIn.const_of_isPlanarSingularPt (hpΩ : p ∈ Ω)
    (hp : IsPlanarSingularPt X p) : IsPlanarIntegralCurveIn X Ω p (fun _ ↦ p) :=
  ⟨rfl, fun _ ↦ hpΩ, fun t ↦ by
    rw [isPlanarSingularPt_iff] at hp; simpa [hp] using hasDerivAt_const t p⟩

/-- Global Cauchy–Lipschitz uniqueness for `C¹` autonomous planar vector fields on open `Ω`. -/
theorem IsPlanarIntegralCurveIn.eq_of_contDiffOn (hΩ : IsOpen Ω) (hX : ContDiffOn ℝ 1 X Ω)
    (hγ₁ : IsPlanarIntegralCurveIn X Ω q γ₁) (hγ₂ : IsPlanarIntegralCurveIn X Ω q γ₂) :
    γ₁ = γ₂ := by
  let S : Set ℝ := {t : ℝ | γ₁ t = γ₂ t}
  have hS_closed : IsClosed S := isClosed_eq hγ₁.continuous hγ₂.continuous
  have hS_open : IsOpen S := isOpen_iff_eventually.mpr fun t₀ (ht₀ : γ₁ t₀ = γ₂ t₀) ↦ by
    obtain ⟨K, V, hV_nhds, hLip⟩ :=
      (hX.contDiffAt (hΩ.mem_nhds (hγ₁.2.1 t₀))).exists_lipschitzOnWith
    have hγ₁V : ∀ᶠ t in 𝓝 t₀, HasDerivAt γ₁ (X (γ₁ t)) t ∧ γ₁ t ∈ V :=
      (Eventually.of_forall hγ₁.2.2).and (hγ₁.continuous.continuousAt.preimage_mem_nhds hV_nhds)
    have hγ₂V : ∀ᶠ t in 𝓝 t₀, HasDerivAt γ₂ (X (γ₂ t)) t ∧ γ₂ t ∈ V :=
      (Eventually.of_forall hγ₂.2.2).and
        (hγ₂.continuous.continuousAt.preimage_mem_nhds (ht₀ ▸ hV_nhds))
    exact ODE_solution_unique_of_eventually (v := fun _ ↦ X) (s := fun _ ↦ V)
      (Eventually.of_forall fun _ ↦ hLip) hγ₁V hγ₂V ht₀
  have hSuniv : S = univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨0, hγ₁.1.trans hγ₂.1.symm⟩
  funext t; exact (hSuniv.symm ▸ mem_univ t : t ∈ S)

/-- Global uniqueness of integral curves for real-analytic planar vector fields on open sets. -/
theorem IsPlanarIntegralCurveIn.eq_of_analyticOnNhd (hΩ : IsOpen Ω) (hX : AnalyticOnNhd ℝ X Ω)
    (hγ₁ : IsPlanarIntegralCurveIn X Ω q γ₁) (hγ₂ : IsPlanarIntegralCurveIn X Ω q γ₂) : γ₁ = γ₂ :=
  hγ₁.eq_of_contDiffOn hΩ (fun z hz ↦ (hX z hz).contDiffAt.contDiffWithinAt) hγ₂

/-- Periodic orbit surrounding `p` via positive period and `TauCeti.filledHull` enclosure. -/
def IsPeriodicOrbitSurrounding (p : ℝ × ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  (∃ T > 0, Function.Periodic γ T) ∧ p ∈ TauCeti.filledHull (Set.range γ) \ Set.range γ

theorem isPeriodicOrbitSurrounding_def (p : ℝ × ℝ) (γ : ℝ → ℝ × ℝ) :
    IsPeriodicOrbitSurrounding p γ = ((∃ T > 0, Function.Periodic γ T) ∧
      p ∈ TauCeti.filledHull (Set.range γ) \ Set.range γ) := rfl

@[simp, grind =] theorem isPeriodicOrbitSurrounding_iff :
    IsPeriodicOrbitSurrounding p γ ↔ (∃ T > 0, Function.Periodic γ T) ∧
      p ∈ TauCeti.filledHull (Set.range γ) \ Set.range γ := Iff.rfl

/-- The minimal positive period `inf {T > 0 | Periodic γ T}` of a curve `γ : ℝ → ℝ × ℝ`. -/
noncomputable def orbitMinimalPeriod (γ : ℝ → ℝ × ℝ) : ℝ :=
  sInf {T : ℝ | 0 < T ∧ Function.Periodic γ T}

theorem orbitMinimalPeriod_def (γ : ℝ → ℝ × ℝ) :
    orbitMinimalPeriod γ = sInf {T : ℝ | 0 < T ∧ Function.Periodic γ T} := rfl

/-- Any positive period `T > 0` of `γ` bounds `orbitMinimalPeriod γ` above. -/
theorem orbitMinimalPeriod_le_of_periodic {T : ℝ} (hT : 0 < T) (hper : Function.Periodic γ T) :
    orbitMinimalPeriod γ ≤ T := csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hT, hper⟩

@[simp] theorem orbitMinimalPeriod_shift (γ : ℝ → ℝ × ℝ) (s : ℝ) :
    orbitMinimalPeriod (fun t ↦ γ (t + s)) = orbitMinimalPeriod γ := by
  have hper_iff : ∀ T : ℝ, Function.Periodic (fun t ↦ γ (t + s)) T ↔ Function.Periodic γ T :=
    fun T ↦ ⟨fun h t ↦ by
        have h1 : γ ((t - s + T) + s) = γ ((t - s) + s) := h (t - s)
        rwa [sub_add_cancel, show t - s + T + s = t + T by ring] at h1,
      fun h t ↦ by simpa [add_right_comm] using h (t + s)⟩
  simp_rw [orbitMinimalPeriod_def, hper_iff]

/-- A periodic orbit surrounding `p` never passes through `p`. -/
theorem IsPeriodicOrbitSurrounding.ne_center (hγ : IsPeriodicOrbitSurrounding p γ) (t : ℝ) :
    γ t ≠ p := fun h ↦ hγ.2.2 ⟨t, h⟩

/-- A periodic orbit surrounding `p` is non-constant. -/
theorem IsPeriodicOrbitSurrounding.exists_ne_zero (hγ : IsPeriodicOrbitSurrounding p γ) :
    ∃ t : ℝ, γ t ≠ γ 0 := by
  by_contra hconst; push Not at hconst
  have hrange : Set.range γ = {γ 0} :=
    Subset.antisymm (by rintro _ ⟨t, rfl⟩; exact mem_singleton_iff.mpr (hconst t))
      (singleton_subset_iff.mpr ⟨0, rfl⟩)
  have hfill : TauCeti.filledHull {γ 0} = {γ 0} := by
    simpa using TauCeti.filledHull_sphere (γ 0) le_rfl
  have hp : p ∈ TauCeti.filledHull {γ 0} \ {γ 0} := hrange ▸ hγ.2
  rw [hfill] at hp; exact hp.2 hp.1

/-- Time-translation preserves `IsPeriodicOrbitSurrounding`. -/
theorem IsPeriodicOrbitSurrounding.shift (hγ : IsPeriodicOrbitSurrounding p γ) (s : ℝ) :
    IsPeriodicOrbitSurrounding p (fun t ↦ γ (t + s)) := by
  have hrange : Set.range (fun t ↦ γ (t + s)) = Set.range γ := by
    ext x; exact ⟨fun ⟨t, ht⟩ ↦ ⟨t + s, ht⟩, fun ⟨t, ht⟩ ↦ ⟨t - s, by simpa using ht⟩⟩
  obtain ⟨⟨T, hT, hper⟩, hfill⟩ := hγ
  exact ⟨⟨T, hT, fun t ↦ by simpa [add_right_comm] using hper (t + s)⟩, hrange ▸ hfill⟩

/-- For continuous `γ` surrounding `p`, `orbitMinimalPeriod γ` is its least positive period. -/
theorem IsPeriodicOrbitSurrounding.isLeast_orbitMinimalPeriod (hcont : Continuous γ)
    (hγ : IsPeriodicOrbitSurrounding p γ) :
    IsLeast {T : ℝ | 0 < T ∧ Function.Periodic γ T} (orbitMinimalPeriod γ) := by
  let G : AddSubgroup ℝ :=
    { carrier := {T : ℝ | Function.Periodic γ T}
      zero_mem' := fun t ↦ by simp
      add_mem' := fun {a b} ha hb t ↦ by rw [← add_assoc, hb, ha]
      neg_mem' := fun {a} ha t ↦ by simpa [sub_eq_add_neg] using (ha (t - a)).symm }
  have hG_closed : IsClosed (G : Set ℝ) := by
    rw [show (G : Set ℝ) = ⋂ t : ℝ, {T : ℝ | γ (t + T) = γ t} by ext T; simp [G]]
    exact isClosed_iInter fun t ↦
      isClosed_eq (hcont.comp (continuous_const.add continuous_id)) continuous_const
  obtain ⟨T₀, hT₀_pos, hT₀_per⟩ := hγ.1
  have hG_ne_bot : G ≠ ⊥ := fun hbot ↦
    hT₀_pos.ne' (AddSubgroup.mem_bot.mp (hbot ▸ hT₀_per : T₀ ∈ (⊥ : AddSubgroup ℝ)))
  have hmin : ∃ a : ℝ, IsLeast {g : ℝ | g ∈ G ∧ 0 < g} a := by
    by_contra hno
    have huniv : (G : Set ℝ) = univ :=
      hG_closed.closure_eq ▸ (AddSubgroup.dense_of_no_min G hG_ne_bot hno).closure_eq
    obtain ⟨t, ht⟩ := hγ.exists_ne_zero
    exact ht (by simpa using (huniv.symm ▸ mem_univ t : t ∈ (G : Set ℝ)) 0)
  obtain ⟨a, ha⟩ := hmin
  have ha' : IsLeast {T : ℝ | 0 < T ∧ Function.Periodic γ T} a :=
    (show {T : ℝ | 0 < T ∧ Function.Periodic γ T} = {g : ℝ | g ∈ G ∧ 0 < g} by
      ext; exact and_comm) ▸ ha
  rwa [orbitMinimalPeriod_def, ha'.csInf_eq]

/-- The minimal positive period of a continuous periodic orbit surrounding `p` is positive. -/
theorem IsPeriodicOrbitSurrounding.orbitMinimalPeriod_pos (hcont : Continuous γ)
    (hγ : IsPeriodicOrbitSurrounding p γ) : 0 < orbitMinimalPeriod γ :=
  (hγ.isLeast_orbitMinimalPeriod hcont).1.1

/-- A continuous periodic orbit surrounding `p` is `orbitMinimalPeriod γ`-periodic. -/
theorem IsPeriodicOrbitSurrounding.periodic_orbitMinimalPeriod (hcont : Continuous γ)
    (hγ : IsPeriodicOrbitSurrounding p γ) : Function.Periodic γ (orbitMinimalPeriod γ) :=
  (hγ.isLeast_orbitMinimalPeriod hcont).1.2

/-- Point `q` defines a periodic orbit of `X` in `Ω` surrounding `p`. -/
def DefinesPeriodicOrbitSurrounding (X : ℝ × ℝ → ℝ × ℝ) (Ω : Set (ℝ × ℝ)) (p q : ℝ × ℝ) : Prop :=
  ∃ δ : ℝ → ℝ × ℝ, IsPlanarIntegralCurveIn X Ω q δ ∧ IsPeriodicOrbitSurrounding p δ

theorem definesPeriodicOrbitSurrounding_def (X : ℝ × ℝ → ℝ × ℝ) (Ω : Set (ℝ × ℝ)) (p q : ℝ × ℝ) :
    DefinesPeriodicOrbitSurrounding X Ω p q =
      ∃ δ : ℝ → ℝ × ℝ, IsPlanarIntegralCurveIn X Ω q δ ∧ IsPeriodicOrbitSurrounding p δ := rfl

@[simp, grind =] theorem definesPeriodicOrbitSurrounding_iff :
    DefinesPeriodicOrbitSurrounding X Ω p q ↔
      ∃ δ : ℝ → ℝ × ℝ, IsPlanarIntegralCurveIn X Ω q δ ∧ IsPeriodicOrbitSurrounding p δ := Iff.rfl

/-- Enlarging `Ω` preserves `DefinesPeriodicOrbitSurrounding`. -/
theorem DefinesPeriodicOrbitSurrounding.mono_domain (hsub : Ω₁ ⊆ Ω₂)
    (h : DefinesPeriodicOrbitSurrounding X Ω₁ p q) : DefinesPeriodicOrbitSurrounding X Ω₂ p q :=
  let ⟨δ, hδ, hper⟩ := h; ⟨δ, hδ.mono_domain hsub, hper⟩

/-- Any point `q` defining a periodic orbit surrounding `p` satisfies `q ∈ Ω` and `q ≠ p`. -/
theorem DefinesPeriodicOrbitSurrounding.mem_and_ne
    (h : DefinesPeriodicOrbitSurrounding X Ω p q) : q ∈ Ω ∧ q ≠ p :=
  let ⟨_, hδ, hper⟩ := h; ⟨hδ.1 ▸ hδ.2.1 0, hδ.1 ▸ hper.ne_center 0⟩

/-- The maximal open period-annulus neighborhood of `p` in `Ω`. -/
noncomputable def periodAnnulus (X : ℝ × ℝ → ℝ × ℝ) (Ω : Set (ℝ × ℝ)) (p : ℝ × ℝ) : Set (ℝ × ℝ) :=
  interior {r ∈ Ω | r = p ∨ DefinesPeriodicOrbitSurrounding X Ω p r}

theorem periodAnnulus_def (X : ℝ × ℝ → ℝ × ℝ) (Ω : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    periodAnnulus X Ω p = interior {r ∈ Ω | r = p ∨ DefinesPeriodicOrbitSurrounding X Ω p r} := rfl

/-- `periodAnnulus X Ω p` is open. -/
theorem isOpen_periodAnnulus (X : ℝ × ℝ → ℝ × ℝ) (Ω : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    IsOpen (periodAnnulus X Ω p) := isOpen_interior

/-- `periodAnnulus X Ω p` is contained in `Ω`. -/
theorem periodAnnulus_subset (X : ℝ × ℝ → ℝ × ℝ) (Ω : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    periodAnnulus X Ω p ⊆ Ω := interior_subset.trans fun _ h ↦ h.1

/-- Maximality of `periodAnnulus` among open subsets `U ⊆ Ω` of enclosed periodic orbits. -/
theorem subset_periodAnnulus_of_isOpen (hU : IsOpen U) (hUΩ : U ⊆ Ω)
    (hper : ∀ r ∈ U \ {p}, DefinesPeriodicOrbitSurrounding X Ω p r) : U ⊆ periodAnnulus X Ω p :=
  interior_maximal
    (fun r hr ↦ ⟨hUΩ hr, if hrp : r = p then Or.inl hrp else Or.inr (hper r ⟨hr, hrp⟩)⟩) hU

/-- Every point `q ≠ p` in `periodAnnulus X Ω p` defines a periodic orbit surrounding `p`. -/
theorem definesPeriodicOrbitSurrounding_of_mem_periodAnnulus (hq : q ∈ periodAnnulus X Ω p)
    (hqp : q ≠ p) : DefinesPeriodicOrbitSurrounding X Ω p q :=
  ((interior_subset hq).2).resolve_left hqp

/-- The minimal period function of `X` in `Ω` at `q`. -/
noncomputable def centerPeriodFun (X : ℝ × ℝ → ℝ × ℝ) (Ω : Set (ℝ × ℝ)) (q : ℝ × ℝ) : ℝ :=
  sInf {T : ℝ | 0 < T ∧ ∃ δ : ℝ → ℝ × ℝ, IsPlanarIntegralCurveIn X Ω q δ ∧ Function.Periodic δ T}

theorem centerPeriodFun_def (X : ℝ × ℝ → ℝ × ℝ) (Ω : Set (ℝ × ℝ)) (q : ℝ × ℝ) :
    centerPeriodFun X Ω q = sInf {T : ℝ | 0 < T ∧
      ∃ δ : ℝ → ℝ × ℝ, IsPlanarIntegralCurveIn X Ω q δ ∧ Function.Periodic δ T} := rfl

/-- On open `Ω` with `C¹` `X`, `centerPeriodFun X Ω q` equals `orbitMinimalPeriod γ`. -/
theorem centerPeriodFun_eq_orbitMinimalPeriod (hΩ : IsOpen Ω) (hX : ContDiffOn ℝ 1 X Ω)
    (hγ : IsPlanarIntegralCurveIn X Ω q γ) : centerPeriodFun X Ω q = orbitMinimalPeriod γ := by
  rw [centerPeriodFun_def, orbitMinimalPeriod_def]; congr 1; ext T
  exact ⟨fun ⟨hT, δ, hδ, hper⟩ ↦ ⟨hT, hδ.eq_of_contDiffOn hΩ hX hγ ▸ hper⟩,
    fun ⟨hT, hper⟩ ↦ ⟨hT, γ, hγ, hper⟩⟩

/-- Planar center of `X` in `Ω` at `p`. -/
def IsPlanarCenter (X : ℝ × ℝ → ℝ × ℝ) (Ω : Set (ℝ × ℝ)) (p : ℝ × ℝ) : Prop :=
  p ∈ Ω ∧ IsPlanarSingularPt X p ∧
    ∃ V ⊆ Ω, IsOpen V ∧ p ∈ V ∧ ∀ r ∈ V \ {p}, DefinesPeriodicOrbitSurrounding X Ω p r

theorem isPlanarCenter_def (X : ℝ × ℝ → ℝ × ℝ) (Ω : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    IsPlanarCenter X Ω p = (p ∈ Ω ∧ IsPlanarSingularPt X p ∧
      ∃ V ⊆ Ω, IsOpen V ∧ p ∈ V ∧ ∀ r ∈ V \ {p}, DefinesPeriodicOrbitSurrounding X Ω p r) := rfl

@[simp, grind =] theorem isPlanarCenter_iff : IsPlanarCenter X Ω p ↔ p ∈ Ω ∧ X p = 0 ∧
    ∃ V ⊆ Ω, IsOpen V ∧ p ∈ V ∧ ∀ r ∈ V \ {p}, DefinesPeriodicOrbitSurrounding X Ω p r := by
  rw [isPlanarCenter_def, isPlanarSingularPt_iff]

/-- Enlarging the domain `Ω₁ ⊆ Ω₂` preserves `IsPlanarCenter`. -/
theorem IsPlanarCenter.mono_domain (hsub : Ω₁ ⊆ Ω₂) (hc : IsPlanarCenter X Ω₁ p) :
    IsPlanarCenter X Ω₂ p :=
  let ⟨hpΩ₁, hsing, V, hVΩ₁, hVopen, hpV, hper⟩ := hc
  ⟨hsub hpΩ₁, hsing, V, hVΩ₁.trans hsub, hVopen, hpV, fun r hr ↦ (hper r hr).mono_domain hsub⟩

/-- Characterization of `IsPlanarCenter` via membership `p ∈ periodAnnulus X Ω p`. -/
theorem isPlanarCenter_iff_mem_periodAnnulus :
    IsPlanarCenter X Ω p ↔ p ∈ Ω ∧ IsPlanarSingularPt X p ∧ p ∈ periodAnnulus X Ω p :=
  ⟨fun ⟨hpΩ, hsing, _, hVΩ, hVopen, hpV, hper⟩ ↦
    ⟨hpΩ, hsing, subset_periodAnnulus_of_isOpen hVopen hVΩ hper hpV⟩,
    fun ⟨hpΩ, hsing, hpA⟩ ↦
      ⟨hpΩ, hsing, periodAnnulus X Ω p, periodAnnulus_subset X Ω p,
        isOpen_periodAnnulus X Ω p, hpA,
        fun _ hr ↦ definesPeriodicOrbitSurrounding_of_mem_periodAnnulus hr.1 hr.2⟩⟩

/-- Non-degenerate planar center of `X` in `Ω` at `p`. -/
def IsNonDegeneratePlanarCenter (X : ℝ × ℝ → ℝ × ℝ) (Ω : Set (ℝ × ℝ)) (p : ℝ × ℝ) : Prop :=
  IsPlanarCenter X Ω p ∧ IsNonDegenerateSingularPt X p

theorem isNonDegeneratePlanarCenter_def (X : ℝ × ℝ → ℝ × ℝ) (Ω : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    IsNonDegeneratePlanarCenter X Ω p =
      (IsPlanarCenter X Ω p ∧ IsNonDegenerateSingularPt X p) := rfl

@[simp, grind =] theorem isNonDegeneratePlanarCenter_iff : IsNonDegeneratePlanarCenter X Ω p ↔
    IsPlanarCenter X Ω p ∧ IsNonDegenerateSingularPt X p := Iff.rfl

/-- Enlarging the domain `Ω₁ ⊆ Ω₂` preserves `IsNonDegeneratePlanarCenter`. -/
theorem IsNonDegeneratePlanarCenter.mono_domain (hsub : Ω₁ ⊆ Ω₂)
    (hc : IsNonDegeneratePlanarCenter X Ω₁ p) : IsNonDegeneratePlanarCenter X Ω₂ p :=
  ⟨hc.1.mono_domain hsub, hc.2⟩

end OrbitsAndCenters

/-! ### 3. Real-Analytic Diffeomorphisms and Conjugacy Invariance -/

section AnalyticConjugacy

variable {h h₁ h₂ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} {X Y Z : ℝ × ℝ → ℝ × ℝ}
  {Ω Ω₁ Ω₂ Ω₃ : Set (ℝ × ℝ)} {p₁ p₂ p₃ q : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}

private lemma restrOpen_target_subset (h : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    {s : Set (ℝ × ℝ)} (hs : IsOpen s) : (h.restrOpen s hs).target ⊆ h.target := fun w hw ↦ by
  have hsrc := (h.restrOpen s hs).map_target hw
  rw [OpenPartialHomeomorph.restrOpen_source] at hsrc
  rw [← (h.restrOpen s hs).right_inv hw]; exact h.map_source hsrc.1

/-- Real-analytic partial diffeomorphism on `ℝ × ℝ`. -/
def IsAnalyticDiffeomorph (h : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) : Prop :=
  AnalyticOnNhd ℝ h h.source ∧ AnalyticOnNhd ℝ h.symm h.target

theorem isAnalyticDiffeomorph_def (h : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) :
    IsAnalyticDiffeomorph h = (AnalyticOnNhd ℝ h h.source ∧ AnalyticOnNhd ℝ h.symm h.target) := rfl

@[simp, grind =] theorem isAnalyticDiffeomorph_iff :
    IsAnalyticDiffeomorph h ↔ AnalyticOnNhd ℝ h h.source ∧ AnalyticOnNhd ℝ h.symm h.target :=
  Iff.rfl

/-- The identity `OpenPartialHomeomorph` on `ℝ × ℝ` is a real-analytic diffeomorphism. -/
theorem IsAnalyticDiffeomorph.refl : IsAnalyticDiffeomorph (OpenPartialHomeomorph.refl (ℝ × ℝ)) :=
  ⟨fun _ _ ↦ analyticAt_id, fun _ _ ↦ analyticAt_id⟩

/-- Symmetry of `IsAnalyticDiffeomorph` under `.symm`. -/
theorem IsAnalyticDiffeomorph.symm (hh : IsAnalyticDiffeomorph h) :
    IsAnalyticDiffeomorph h.symm := ⟨hh.2, hh.1⟩

theorem isAnalyticDiffeomorph_symm_iff :
    IsAnalyticDiffeomorph h.symm ↔ IsAnalyticDiffeomorph h := ⟨fun hh ↦ hh.symm, fun hh ↦ hh.symm⟩

/-- Composition closure of `IsAnalyticDiffeomorph` under `OpenPartialHomeomorph.trans`. -/
theorem IsAnalyticDiffeomorph.trans (hh₁ : IsAnalyticDiffeomorph h₁)
    (hh₂ : IsAnalyticDiffeomorph h₂) : IsAnalyticDiffeomorph (h₁.trans h₂) := by
  refine ⟨fun q hq ↦ ?_, fun w hw ↦ ?_⟩
  · rw [OpenPartialHomeomorph.coe_trans]; exact (hh₂.1 (h₁ q) hq.2).comp (hh₁.1 q hq.1)
  · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.coe_trans]
    exact (hh₁.2 (h₂.symm w) hw.2).comp (hh₂.2 w hw.1)

/-- Restriction of a real-analytic diffeomorphism to an open set is real-analytic. -/
theorem IsAnalyticDiffeomorph.restrOpen (hh : IsAnalyticDiffeomorph h) (s : Set (ℝ × ℝ))
    (hs : IsOpen s) : IsAnalyticDiffeomorph (h.restrOpen s hs) :=
  ⟨by simpa [OpenPartialHomeomorph.restrOpen_source] using hh.1.mono inter_subset_left,
    hh.2.mono (restrOpen_target_subset h hs)⟩

/-- Any continuous linear equivalence of `ℝ × ℝ` induces a global real-analytic diffeomorphism. -/
theorem isAnalyticDiffeomorph_continuousLinearEquiv (L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) :
    IsAnalyticDiffeomorph L.toHomeomorph.toOpenPartialHomeomorph :=
  ⟨L.analyticOnNhd _, L.symm.analyticOnNhd _⟩

/-- For a real-analytic diffeomorphism `h` and `q ∈ h.source`, `Dh⁻¹(h q) ∘ Dh(q) = id`. -/
theorem IsAnalyticDiffeomorph.fderiv_symm_comp_fderiv (hh : IsAnalyticDiffeomorph h)
    (hq : q ∈ h.source) :
    (fderiv ℝ h.symm (h q)).comp (fderiv ℝ h q) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  simpa [h.left_inv hq] using h.fderiv_symm_comp_fderiv (h.map_source hq)
    (by rw [h.left_inv hq]; exact (hh.1 q hq).differentiableAt)
    (hh.2 (h q) (h.map_source hq)).differentiableAt

/-- For a real-analytic diffeomorphism `h` and `q ∈ h.source`, `Dh(q) ∘ Dh⁻¹(h q) = id`. -/
theorem IsAnalyticDiffeomorph.fderiv_comp_fderiv_symm (hh : IsAnalyticDiffeomorph h)
    (hq : q ∈ h.source) :
    (fderiv ℝ h q).comp (fderiv ℝ h.symm (h q)) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  simpa [h.left_inv hq] using hh.symm.fderiv_symm_comp_fderiv (h.map_source hq)

/-- Bundled continuous linear equivalence `Dh(q) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)` at `q ∈ h.source`. -/
noncomputable def IsAnalyticDiffeomorph.fderivEquiv (hh : IsAnalyticDiffeomorph h)
    (hq : q ∈ h.source) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.ofContinuousLinearMap (fderiv ℝ h q) (fderiv ℝ h.symm (h q))
    (hh.fderiv_comp_fderiv_symm hq) (hh.fderiv_symm_comp_fderiv hq)

@[simp] theorem IsAnalyticDiffeomorph.coe_fderivEquiv (hh : IsAnalyticDiffeomorph h)
    (hq : q ∈ h.source) : (hh.fderivEquiv hq : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = fderiv ℝ h q := rfl

@[simp] theorem IsAnalyticDiffeomorph.coe_fderivEquiv_symm (hh : IsAnalyticDiffeomorph h)
    (hq : q ∈ h.source) :
    ((hh.fderivEquiv hq).symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = fderiv ℝ h.symm (h q) := rfl

/-- Global real-analytic conjugacy of planar vector fields `X` on `Ω₁` and `Y` on `Ω₂`. -/
def AreAnalyticallyConjugateOn (X Y : ℝ × ℝ → ℝ × ℝ) (Ω₁ Ω₂ : Set (ℝ × ℝ)) : Prop :=
  IsOpen Ω₁ ∧ IsOpen Ω₂ ∧ AnalyticOnNhd ℝ X Ω₁ ∧ AnalyticOnNhd ℝ Y Ω₂ ∧
    ∃ φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ), φ.source = Ω₁ ∧ φ.target = Ω₂ ∧
      IsAnalyticDiffeomorph φ ∧ ∀ r ∈ Ω₁, fderiv ℝ φ r (X r) = Y (φ r)

theorem areAnalyticallyConjugateOn_def (X Y : ℝ × ℝ → ℝ × ℝ) (Ω₁ Ω₂ : Set (ℝ × ℝ)) :
    AreAnalyticallyConjugateOn X Y Ω₁ Ω₂ = (IsOpen Ω₁ ∧ IsOpen Ω₂ ∧ AnalyticOnNhd ℝ X Ω₁ ∧
      AnalyticOnNhd ℝ Y Ω₂ ∧ ∃ φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ), φ.source = Ω₁ ∧
        φ.target = Ω₂ ∧ IsAnalyticDiffeomorph φ ∧ ∀ r ∈ Ω₁, fderiv ℝ φ r (X r) = Y (φ r)) := rfl

@[simp, grind =] theorem areAnalyticallyConjugateOn_iff :
    AreAnalyticallyConjugateOn X Y Ω₁ Ω₂ ↔ IsOpen Ω₁ ∧ IsOpen Ω₂ ∧ AnalyticOnNhd ℝ X Ω₁ ∧
      AnalyticOnNhd ℝ Y Ω₂ ∧ ∃ φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ), φ.source = Ω₁ ∧
        φ.target = Ω₂ ∧ IsAnalyticDiffeomorph φ ∧ ∀ r ∈ Ω₁, fderiv ℝ φ r (X r) = Y (φ r) := Iff.rfl

/-- Pointed local real-analytic conjugacy `(X, p₁) ~ (Y, p₂)` between planar vector fields. -/
def AreLocallyAnalyticallyConjugateAt (X Y : ℝ × ℝ → ℝ × ℝ) (p₁ p₂ : ℝ × ℝ) : Prop :=
  ∃ φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ), p₁ ∈ φ.source ∧ φ p₁ = p₂ ∧ IsAnalyticDiffeomorph φ ∧
    AnalyticOnNhd ℝ X φ.source ∧ AnalyticOnNhd ℝ Y φ.target ∧
    ∀ r ∈ φ.source, fderiv ℝ φ r (X r) = Y (φ r)

theorem areLocallyAnalyticallyConjugateAt_def (X Y : ℝ × ℝ → ℝ × ℝ) (p₁ p₂ : ℝ × ℝ) :
    AreLocallyAnalyticallyConjugateAt X Y p₁ p₂ = ∃ φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      p₁ ∈ φ.source ∧ φ p₁ = p₂ ∧ IsAnalyticDiffeomorph φ ∧ AnalyticOnNhd ℝ X φ.source ∧
      AnalyticOnNhd ℝ Y φ.target ∧ ∀ r ∈ φ.source, fderiv ℝ φ r (X r) = Y (φ r) := rfl

@[simp, grind =] theorem areLocallyAnalyticallyConjugateAt_iff :
    AreLocallyAnalyticallyConjugateAt X Y p₁ p₂ ↔ ∃ φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      p₁ ∈ φ.source ∧ φ p₁ = p₂ ∧ IsAnalyticDiffeomorph φ ∧ AnalyticOnNhd ℝ X φ.source ∧
      AnalyticOnNhd ℝ Y φ.target ∧ ∀ r ∈ φ.source, fderiv ℝ φ r (X r) = Y (φ r) := Iff.rfl

/-- Inverse pushforward identity: `h.symm` conjugates `Y` on `h.target` to `X` on `h.source`. -/
theorem IsAnalyticDiffeomorph.fderiv_symm_conj (hh : IsAnalyticDiffeomorph h)
    (hconj : ∀ r ∈ h.source, fderiv ℝ h r (X r) = Y (h r)) {w : ℝ × ℝ} (hw : w ∈ h.target) :
    fderiv ℝ h.symm w (Y w) = X (h.symm w) := by
  have hq : h.symm w ∈ h.source := h.map_target hw
  have hinv := DFunLike.congr_fun (hh.fderiv_symm_comp_fderiv hq) (X (h.symm w))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, h.right_inv hw] at hinv
  rwa [hconj (h.symm w) hq, h.right_inv hw] at hinv

/-- Reflexivity of global real-analytic conjugacy on an open domain of analyticity. -/
theorem AreAnalyticallyConjugateOn.refl (hΩ : IsOpen Ω) (hX : AnalyticOnNhd ℝ X Ω) :
    AreAnalyticallyConjugateOn X X Ω Ω := by
  refine ⟨hΩ, hΩ, hX, hX, (OpenPartialHomeomorph.refl (ℝ × ℝ)).restrOpen Ω hΩ,
    by simp, by simp, IsAnalyticDiffeomorph.refl.restrOpen Ω hΩ, fun r _ ↦ ?_⟩
  change fderiv ℝ id r (X r) = X r; simp

/-- Symmetry of global real-analytic conjugacy. -/
theorem AreAnalyticallyConjugateOn.symm (hc : AreAnalyticallyConjugateOn X Y Ω₁ Ω₂) :
    AreAnalyticallyConjugateOn Y X Ω₂ Ω₁ := by
  obtain ⟨hΩ₁, hΩ₂, hX, hY, φ, hsrc, htgt, hφ, hconj⟩ := hc
  exact ⟨hΩ₂, hΩ₁, hY, hX, φ.symm, htgt, hsrc, hφ.symm,
    fun w hw ↦ hφ.fderiv_symm_conj (fun r hr ↦ hconj r (hsrc ▸ hr)) (htgt.symm ▸ hw)⟩

/-- Transitivity of global real-analytic conjugacy. -/
theorem AreAnalyticallyConjugateOn.trans (h₁₂ : AreAnalyticallyConjugateOn X Y Ω₁ Ω₂)
    (h₂₃ : AreAnalyticallyConjugateOn Y Z Ω₂ Ω₃) : AreAnalyticallyConjugateOn X Z Ω₁ Ω₃ := by
  obtain ⟨hΩ₁, _, hX, _, φ₁, hsrc₁, htgt₁, hφ₁, hconj₁⟩ := h₁₂
  obtain ⟨_, hΩ₃, _, hZ, φ₂, hsrc₂, htgt₂, hφ₂, hconj₂⟩ := h₂₃
  refine ⟨hΩ₁, hΩ₃, hX, hZ, φ₁.trans φ₂, ?_, ?_, hφ₁.trans hφ₂, fun r hr ↦ ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, hsrc₁, hsrc₂, ← htgt₁]
    exact inter_eq_left.mpr fun x hx ↦ φ₁.map_source (hsrc₁.symm ▸ hx)
  · rw [OpenPartialHomeomorph.trans_target, htgt₂, htgt₁, ← hsrc₂]
    exact inter_eq_left.mpr fun z hz ↦ φ₂.map_target (htgt₂.symm ▸ hz)
  · have hr₁ : r ∈ φ₁.source := hsrc₁.symm ▸ hr
    have hr₂ : φ₁ r ∈ φ₂.source := hsrc₂.symm ▸ htgt₁ ▸ φ₁.map_source hr₁
    rw [OpenPartialHomeomorph.coe_trans,
      fderiv_comp r (hφ₂.1 (φ₁ r) hr₂).differentiableAt (hφ₁.1 r hr₁).differentiableAt,
      ContinuousLinearMap.comp_apply, hconj₁ r hr, hconj₂ (φ₁ r) (hsrc₂ ▸ hr₂)]
    rfl

/-- Reflexivity of pointed local real-analytic conjugacy at any point where `X` is analytic. -/
theorem AreLocallyAnalyticallyConjugateAt.refl_of_analyticAt {p : ℝ × ℝ}
    (hX : AnalyticAt ℝ X p) : AreLocallyAnalyticallyConjugateAt X X p p := by
  let U : Set (ℝ × ℝ) := {r | AnalyticAt ℝ X r}
  have hU : IsOpen U := isOpen_analyticAt ℝ X
  refine ⟨(OpenPartialHomeomorph.refl (ℝ × ℝ)).restrOpen U hU, ⟨trivial, hX⟩, rfl,
    IsAnalyticDiffeomorph.refl.restrOpen U hU, fun r hr ↦ hr.2, fun r hr ↦ hr.2, fun r _ ↦ ?_⟩
  change fderiv ℝ id r (X r) = X r; simp

/-- Symmetry of pointed local real-analytic conjugacy. -/
theorem AreLocallyAnalyticallyConjugateAt.symm (hc : AreLocallyAnalyticallyConjugateAt X Y p₁ p₂) :
    AreLocallyAnalyticallyConjugateAt Y X p₂ p₁ := by
  obtain ⟨φ, hp₁, hp₂, hφ, hX, hY, hconj⟩ := hc
  exact ⟨φ.symm, hp₂ ▸ φ.map_source hp₁, hp₂ ▸ φ.left_inv hp₁, hφ.symm, hY, hX,
    fun w hw ↦ hφ.fderiv_symm_conj hconj hw⟩

/-- Transitivity of pointed local real-analytic conjugacy. -/
theorem AreLocallyAnalyticallyConjugateAt.trans (h₁₂ : AreLocallyAnalyticallyConjugateAt X Y p₁ p₂)
    (h₂₃ : AreLocallyAnalyticallyConjugateAt Y Z p₂ p₃) :
    AreLocallyAnalyticallyConjugateAt X Z p₁ p₃ := by
  obtain ⟨φ₁, hp₁, hp₁₂, hφ₁, hX, _, hconj₁⟩ := h₁₂
  obtain ⟨φ₂, hp₂, hp₂₃, hφ₂, _, hZ, hconj₂⟩ := h₂₃
  refine ⟨φ₁.trans φ₂, ⟨hp₁, by simpa [hp₁₂] using hp₂⟩, by simp [hp₁₂, hp₂₃],
    hφ₁.trans hφ₂, hX.mono inter_subset_left, ?_, fun r hr ↦ ?_⟩
  · rw [OpenPartialHomeomorph.trans_target]; exact hZ.mono inter_subset_left
  · rw [OpenPartialHomeomorph.coe_trans,
      fderiv_comp r (hφ₂.1 (φ₁ r) hr.2).differentiableAt (hφ₁.1 r hr.1).differentiableAt,
      ContinuousLinearMap.comp_apply, hconj₁ r hr.1, hconj₂ (φ₁ r) hr.2]
    rfl

/-- Local real-analytic conjugacy respects germ equality `X₁ =ᶠ[𝓝 p₁] X₂` on the left. -/
theorem AreLocallyAnalyticallyConjugateAt.congr_left {X₁ X₂ : ℝ × ℝ → ℝ × ℝ}
    (hEq : X₁ =ᶠ[𝓝 p₁] X₂) (hc : AreLocallyAnalyticallyConjugateAt X₁ Y p₁ p₂) :
    AreLocallyAnalyticallyConjugateAt X₂ Y p₁ p₂ := by
  obtain ⟨W, hW_sub, hW_open, hp₁W⟩ := _root_.eventually_nhds_iff.mp hEq
  obtain ⟨φ, hp₁_src, hp₁₂, hφ, hX₁, hY, hconj⟩ := hc
  refine ⟨φ.restrOpen W hW_open, ⟨hp₁_src, hp₁W⟩, hp₁₂, hφ.restrOpen W hW_open,
    fun r hr ↦ (hX₁ r hr.1).congr
      (eventually_of_mem (hW_open.mem_nhds hr.2) fun z hz ↦ hW_sub z hz),
    hY.mono (restrOpen_target_subset φ hW_open), fun r hr ↦ ?_⟩
  change fderiv ℝ φ r (X₂ r) = Y (φ r); rw [← hW_sub r hr.2]; exact hconj r hr.1

/-- Local real-analytic conjugacy respects germ equality `Y₁ =ᶠ[𝓝 p₂] Y₂` on the right. -/
theorem AreLocallyAnalyticallyConjugateAt.congr_right {Y₁ Y₂ : ℝ × ℝ → ℝ × ℝ}
    (hEq : Y₁ =ᶠ[𝓝 p₂] Y₂) (hc : AreLocallyAnalyticallyConjugateAt X Y₁ p₁ p₂) :
    AreLocallyAnalyticallyConjugateAt X Y₂ p₁ p₂ := (hc.symm.congr_left hEq).symm

/-- Real-analytic conjugacy preserves equilibria pointwise on `h.source`. -/
theorem IsAnalyticDiffeomorph.eq_zero_iff_of_conj (hh : IsAnalyticDiffeomorph h)
    (hconj : ∀ r ∈ h.source, fderiv ℝ h r (X r) = Y (h r)) (hq : q ∈ h.source) :
    X q = 0 ↔ Y (h q) = 0 := by
  rw [← hconj q hq, ← hh.coe_fderivEquiv hq]
  exact (ContinuousLinearEquiv.map_eq_zero_iff (hh.fderivEquiv hq)).symm

/-- Real-analytic conjugacy preserves `IsPlanarSingularPt` on `h.source`. -/
theorem IsAnalyticDiffeomorph.isPlanarSingularPt_iff_of_conj (hh : IsAnalyticDiffeomorph h)
    (hconj : ∀ r ∈ h.source, fderiv ℝ h r (X r) = Y (h r)) (hq : q ∈ h.source) :
    IsPlanarSingularPt X q ↔ IsPlanarSingularPt Y (h q) := hh.eq_zero_iff_of_conj hconj hq

private lemma differentiableAt_of_conj (hh : IsAnalyticDiffeomorph h)
    (hconj : ∀ r ∈ h.source, fderiv ℝ h r (X r) = Y (h r)) (hp₁ : p₁ ∈ h.source)
    (hXd : DifferentiableAt ℝ X p₁) : DifferentiableAt ℝ Y (h p₁) := by
  have hdfh : DifferentiableAt ℝ (fderiv ℝ h) (h.symm (h p₁)) := by
    rw [h.left_inv hp₁]
    exact (((hh.1 p₁ hp₁).contDiffAt (n := (2 : ℕ))).fderiv_right_succ).differentiableAt one_ne_zero
  have hsymm_d : DifferentiableAt ℝ h.symm (h p₁) :=
    (hh.2 (h p₁) (h.map_source hp₁)).differentiableAt
  have hev : Y =ᶠ[𝓝 (h p₁)] fun w ↦ fderiv ℝ h (h.symm w) (X (h.symm w)) := by
    filter_upwards [h.open_target.mem_nhds (h.map_source hp₁)] with w hw
    simpa [h.right_inv hw] using (hconj (h.symm w) (h.map_target hw)).symm
  have h2 : DifferentiableAt ℝ (fun w ↦ X (h.symm w)) (h p₁) :=
    (show DifferentiableAt ℝ X (h.symm (h p₁)) by rwa [h.left_inv hp₁]).comp (h p₁) hsymm_d
  exact ((hdfh.comp (h p₁) hsymm_d).clm_apply h2).congr_of_eventuallyEq hev

/-- At `p₁ ∈ h.source` with `X p₁ = 0`, `DY(h p₁) ∘ Dh(p₁) = Dh(p₁) ∘ DX(p₁)`. -/
theorem IsAnalyticDiffeomorph.fderiv_conj_at_singularPt (hh : IsAnalyticDiffeomorph h)
    (hconj : ∀ r ∈ h.source, fderiv ℝ h r (X r) = Y (h r))
    (hp₁ : p₁ ∈ h.source) (hX0 : X p₁ = 0) :
    (fderiv ℝ Y (h p₁)).comp (fderiv ℝ h p₁) = (fderiv ℝ h p₁).comp (fderiv ℝ X p₁) := by
  by_cases hXd : DifferentiableAt ℝ X p₁
  · have hYd := differentiableAt_of_conj hh hconj hp₁ hXd
    have hdfh : DifferentiableAt ℝ (fderiv ℝ h) p₁ :=
      (((hh.1 p₁ hp₁).contDiffAt (n := (2 : ℕ))).fderiv_right_succ).differentiableAt one_ne_zero
    have hlhs := hYd.hasFDerivAt.comp p₁ (hh.1 p₁ hp₁).differentiableAt.hasFDerivAt
    have hrhs := hdfh.hasFDerivAt.clm_apply hXd.hasFDerivAt
    have hev : (fun r ↦ fderiv ℝ h r (X r)) =ᶠ[𝓝 p₁] (Y ∘ h) :=
      eventually_of_mem (h.open_source.mem_nhds hp₁) fun r hr ↦ hconj r hr
    have heq := hlhs.unique (hrhs.congr_of_eventuallyEq hev.symm)
    apply ContinuousLinearMap.ext; intro v
    simpa [hX0] using DFunLike.congr_fun heq v
  · have hYd : ¬ DifferentiableAt ℝ Y (h p₁) := fun hYd ↦ hXd <| by
      have hX' := differentiableAt_of_conj hh.symm
        (fun w hw ↦ hh.fderiv_symm_conj hconj hw) (h.map_source hp₁) hYd
      have hleft : h.symm (h p₁) = p₁ := h.left_inv hp₁
      rwa [hleft] at hX'
    simp [fderiv_zero_of_not_differentiableAt hXd, fderiv_zero_of_not_differentiableAt hYd]

private lemma fderiv_conj_mul_at_singularPt (hh : IsAnalyticDiffeomorph h)
    (hconj : ∀ r ∈ h.source, fderiv ℝ h r (X r) = Y (h r))
    (hp₁ : p₁ ∈ h.source) (hX0 : X p₁ = 0) :
    (fderiv ℝ Y (h p₁)).toLinearMap = (fderiv ℝ h p₁).toLinearMap *
        (fderiv ℝ X p₁).toLinearMap * (fderiv ℝ h.symm (h p₁)).toLinearMap ∧
      (fderiv ℝ h.symm (h p₁)).toLinearMap * (fderiv ℝ h p₁).toLinearMap = 1 := by
  have hint := hh.fderiv_conj_at_singularPt hconj hp₁ hX0
  refine ⟨LinearMap.ext fun v ↦ ?_,
    LinearMap.ext fun v ↦ DFunLike.congr_fun (hh.fderiv_symm_comp_fderiv hp₁) v⟩
  have h1 : fderiv ℝ Y (h p₁) =
      ((fderiv ℝ h p₁).comp (fderiv ℝ X p₁)).comp (fderiv ℝ h.symm (h p₁)) := by
    rw [← hint, ContinuousLinearMap.comp_assoc, hh.fderiv_comp_fderiv_symm hp₁,
      ContinuousLinearMap.comp_id]
  exact DFunLike.congr_fun h1 v

/-- At `p₁ ∈ h.source` with `X p₁ = 0`, real-analytic conjugacy preserves `planarJacobianDet`. -/
theorem IsAnalyticDiffeomorph.planarJacobianDet_eq_of_conj (hh : IsAnalyticDiffeomorph h)
    (hconj : ∀ r ∈ h.source, fderiv ℝ h r (X r) = Y (h r))
    (hp₁ : p₁ ∈ h.source) (hX0 : X p₁ = 0) :
    planarJacobianDet Y (h p₁) = planarJacobianDet X p₁ := by
  obtain ⟨hmul, hinv⟩ := fderiv_conj_mul_at_singularPt hh hconj hp₁ hX0
  have hdet_inv : LinearMap.det (fderiv ℝ h.symm (h p₁)).toLinearMap *
      LinearMap.det (fderiv ℝ h p₁).toLinearMap = 1 := by rw [← map_mul, hinv, map_one]
  rw [planarJacobianDet_def, planarJacobianDet_def, hmul, map_mul, map_mul]
  calc LinearMap.det (fderiv ℝ h p₁).toLinearMap * LinearMap.det (fderiv ℝ X p₁).toLinearMap *
        LinearMap.det (fderiv ℝ h.symm (h p₁)).toLinearMap
      = (LinearMap.det (fderiv ℝ h.symm (h p₁)).toLinearMap *
          LinearMap.det (fderiv ℝ h p₁).toLinearMap) *
          LinearMap.det (fderiv ℝ X p₁).toLinearMap := by ring
    _ = LinearMap.det (fderiv ℝ X p₁).toLinearMap := by rw [hdet_inv, one_mul]

/-- At `p₁ ∈ h.source` with `X p₁ = 0`, real-analytic conjugacy preserves `planarTrace`. -/
theorem IsAnalyticDiffeomorph.planarTrace_eq_of_conj (hh : IsAnalyticDiffeomorph h)
    (hconj : ∀ r ∈ h.source, fderiv ℝ h r (X r) = Y (h r))
    (hp₁ : p₁ ∈ h.source) (hX0 : X p₁ = 0) : planarTrace Y (h p₁) = planarTrace X p₁ := by
  obtain ⟨hmul, hinv⟩ := fderiv_conj_mul_at_singularPt hh hconj hp₁ hX0
  rw [planarTrace_def, planarTrace_def, hmul, LinearMap.trace_mul_cycle, hinv, one_mul]

/-- Real-analytic conjugacy preserves `IsNonDegenerateSingularPt` at every `p₁ ∈ h.source`. -/
theorem IsAnalyticDiffeomorph.isNonDegenerateSingularPt_iff_of_conj (hh : IsAnalyticDiffeomorph h)
    (hconj : ∀ r ∈ h.source, fderiv ℝ h r (X r) = Y (h r)) (hp₁ : p₁ ∈ h.source) :
    IsNonDegenerateSingularPt X p₁ ↔ IsNonDegenerateSingularPt Y (h p₁) := by
  refine ⟨fun ⟨hsing, hdet⟩ ↦ ⟨(hh.isPlanarSingularPt_iff_of_conj hconj hp₁).mp hsing, ?_⟩,
    fun ⟨hsing, hdet⟩ ↦ ?_⟩
  · rwa [hh.planarJacobianDet_eq_of_conj hconj hp₁ hsing]
  · have hsingX := (hh.isPlanarSingularPt_iff_of_conj hconj hp₁).mpr hsing
    exact ⟨hsingX, by rwa [← hh.planarJacobianDet_eq_of_conj hconj hp₁ hsingX]⟩

/-- Pointed local real-analytic conjugacy preserves `IsNonDegenerateSingularPt`. -/
theorem AreLocallyAnalyticallyConjugateAt.isNonDegenerateSingularPt_iff
    (hc : AreLocallyAnalyticallyConjugateAt X Y p₁ p₂) :
    IsNonDegenerateSingularPt X p₁ ↔ IsNonDegenerateSingularPt Y p₂ := by
  obtain ⟨φ, hp₁, hp₁₂, hφ, _, _, hconj⟩ := hc
  exact hp₁₂ ▸ hφ.isNonDegenerateSingularPt_iff_of_conj hconj hp₁

/-- Pushforward of global integral curves under a conjugating real-analytic diffeomorphism `h`. -/
theorem IsAnalyticDiffeomorph.isPlanarIntegralCurveIn_comp (hh : IsAnalyticDiffeomorph h)
    (hconj : ∀ r ∈ h.source, fderiv ℝ h r (X r) = Y (h r))
    (hγ : IsPlanarIntegralCurveIn X h.source q γ) :
    IsPlanarIntegralCurveIn Y h.target (h q) (h ∘ γ) := by
  refine ⟨by simp [hγ.1], fun t ↦ h.map_source (hγ.2.1 t), fun t ↦ ?_⟩
  have hd := (hh.1 (γ t) (hγ.2.1 t)).differentiableAt.hasFDerivAt.comp_hasDerivAt t (hγ.2.2 t)
  simpa [Function.comp_def, hconj (γ t) (hγ.2.1 t)] using hd

/-- Composing a curve staying in `h.source` with `h` preserves `orbitMinimalPeriod`. -/
theorem _root_.OpenPartialHomeomorph.orbitMinimalPeriod_comp
    (h : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (hmem : ∀ t, γ t ∈ h.source) :
    orbitMinimalPeriod (h ∘ γ) = orbitMinimalPeriod γ := by
  have hper_iff : ∀ T : ℝ, Function.Periodic (h ∘ γ) T ↔ Function.Periodic γ T :=
    fun T ↦ ⟨fun hp t ↦ h.injOn (hmem (t + T)) (hmem t) (hp t), fun hp ↦ hp.comp h⟩
  simp_rw [orbitMinimalPeriod_def, hper_iff]

/-- Pushforward of `orbitMinimalPeriod` along an integral curve in `h.source`. -/
theorem IsPlanarIntegralCurveIn.orbitMinimalPeriod_comp
    (h : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (hγ : IsPlanarIntegralCurveIn X h.source q γ) :
    orbitMinimalPeriod (h ∘ γ) = orbitMinimalPeriod γ := h.orbitMinimalPeriod_comp hγ.2.1

/-- Pushforward of `IsPeriodicOrbitSurrounding` when `TauCeti.filledHull (range γ) ⊆ h.source`. -/
theorem _root_.OpenPartialHomeomorph.isPeriodicOrbitSurrounding_comp
    (h : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (hcont : Continuous γ)
    (hper : IsPeriodicOrbitSurrounding p₁ γ)
    (hsub : TauCeti.filledHull (Set.range γ) ⊆ h.source) :
    IsPeriodicOrbitSurrounding (h p₁) (h ∘ γ) := by
  obtain ⟨⟨T, hT_pos, hT_per⟩, hp₁_mem⟩ := hper
  refine ⟨⟨T, hT_pos, hT_per.comp h⟩, ?_⟩
  let Γ : Set (ℝ × ℝ) := Set.range γ
  let K : Set (ℝ × ℝ) := TauCeti.filledHull Γ
  let S : Set (ℝ × ℝ) := K \ Γ
  have hΓ_eq : Γ = γ '' Icc 0 T := Subset.antisymm (fun _ ⟨t, hγt⟩ ↦ by
      let k : ℤ := ⌊t / T⌋
      let s : ℝ := t - k * T
      have hs0 : 0 ≤ s := sub_nonneg.mpr ((le_div_iff₀ hT_pos).mp (Int.floor_le (t / T)))
      have hsT : s ≤ T := by linarith [(div_lt_iff₀ hT_pos).mp (Int.lt_floor_add_one (t / T))]
      exact ⟨s, ⟨hs0, hsT⟩, ((sub_add_cancel t (k * T) ▸ (hT_per.int_mul k s).symm).trans hγt)⟩)
    (image_subset_range γ (Icc 0 T))
  have hΓ_compact : IsCompact Γ := hΓ_eq ▸ isCompact_Icc.image hcont
  have hK_compact : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded hΓ_compact.isClosed.isClosed_filledHull
      (TauCeti.isBounded_filledHull.mpr hΓ_compact.isBounded)
  have hS_src : S ⊆ h.source := sdiff_subset.trans hsub
  have himgS_open : IsOpen (h '' S) :=
    h.isOpen_image_of_subset_source hΓ_compact.isClosed.isOpen_filledHull_sdiff hS_src
  have himgK_compact : IsCompact (h '' K) :=
    hK_compact.image_of_continuousOn (h.continuousOn.mono hsub)
  have himgS_bdd : IsBounded (h '' S) := himgK_compact.isBounded.subset (image_mono sdiff_subset)
  have hfr_sub : frontier (h '' S) ⊆ Set.range (h ∘ γ) := fun w hw ↦ by
    rw [frontier, himgS_open.interior_eq] at hw
    obtain ⟨x, hxK, rfl⟩ := closure_minimal (image_mono sdiff_subset) himgK_compact.isClosed hw.1
    have hxΓ : x ∈ Γ := by by_contra hxnotΓ; exact hw.2 ⟨x, ⟨hxK, hxnotΓ⟩, rfl⟩
    exact range_comp h γ ▸ ⟨x, hxΓ, rfl⟩
  refine ⟨TauCeti.subset_filledHull_of_frontier_subset himgS_bdd hfr_sub ⟨p₁, hp₁_mem, rfl⟩,
    fun ⟨t, ht⟩ ↦ hp₁_mem.2 ⟨t, h.injOn ((TauCeti.subset_filledHull.trans hsub) ⟨t, rfl⟩)
      (hS_src hp₁_mem) ht⟩⟩

/-- Pushforward of `DefinesPeriodicOrbitSurrounding` under a conjugating real-analytic
diffeomorphism when the orbit's filled hull lies in `h.source`. -/
theorem IsAnalyticDiffeomorph.definesPeriodicOrbitSurrounding_of_conj (hh : IsAnalyticDiffeomorph h)
    (hconj : ∀ r ∈ h.source, fderiv ℝ h r (X r) = Y (h r))
    (hγ : IsPlanarIntegralCurveIn X h.source q γ) (hper : IsPeriodicOrbitSurrounding p₁ γ)
    (hsub : TauCeti.filledHull (Set.range γ) ⊆ h.source) :
    DefinesPeriodicOrbitSurrounding Y h.target (h p₁) (h q) :=
  ⟨h ∘ γ, hh.isPlanarIntegralCurveIn_comp hconj hγ,
    h.isPeriodicOrbitSurrounding_comp hγ.continuous hper hsub⟩

end AnalyticConjugacy

/-! ### 4. Rotational Normal Forms, Potential Vector Fields, and Reversibility -/

section CanonicalFamiliesAndReversibility

/-- Rotational Poincaré normal form `X_f(ξ, η) = (f(ξ² + η²) * η, -f(ξ² + η²) * ξ)`. -/
def rotationalVectorField (f : ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (f (q.1 ^ 2 + q.2 ^ 2) * q.2, -f (q.1 ^ 2 + q.2 ^ 2) * q.1)

theorem rotationalVectorField_def (f : ℝ → ℝ) (q : ℝ × ℝ) :
    rotationalVectorField f q = (f (q.1 ^ 2 + q.2 ^ 2) * q.2, -f (q.1 ^ 2 + q.2 ^ 2) * q.1) := rfl

@[simp, grind =] theorem rotationalVectorField_apply (f : ℝ → ℝ) (q : ℝ × ℝ) :
    rotationalVectorField f q = (f (q.1 ^ 2 + q.2 ^ 2) * q.2, -f (q.1 ^ 2 + q.2 ^ 2) * q.1) := rfl

/-- Radial energy primitive `F(z) = (1 / 2) * ∫ s in 0..z, f s` of a rotational profile `f`. -/
noncomputable def rotationalEnergyPrimitive (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..z, f s

theorem rotationalEnergyPrimitive_def (f : ℝ → ℝ) (z : ℝ) :
    rotationalEnergyPrimitive f z = (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..z, f s := rfl

@[simp, grind =] theorem rotationalEnergyPrimitive_zero (f : ℝ → ℝ) :
    rotationalEnergyPrimitive f 0 = 0 := by simp [rotationalEnergyPrimitive_def]

/-- Rotational Hamiltonian `H_f(ξ, η) = F(ξ² + η²)` associated to `rotationalVectorField f`. -/
noncomputable def rotationalHamiltonian (f : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  rotationalEnergyPrimitive f (q.1 ^ 2 + q.2 ^ 2)

theorem rotationalHamiltonian_def (f : ℝ → ℝ) (q : ℝ × ℝ) :
    rotationalHamiltonian f q = rotationalEnergyPrimitive f (q.1 ^ 2 + q.2 ^ 2) := rfl

@[simp, grind =] theorem rotationalHamiltonian_apply (f : ℝ → ℝ) (q : ℝ × ℝ) :
    rotationalHamiltonian f q = rotationalEnergyPrimitive f (q.1 ^ 2 + q.2 ^ 2) := rfl

/-- Newtonian potential Hamiltonian vector field `Y_V(x, y) = (y, -V'(x))`. -/
noncomputable def potentialVectorField (V : ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (q.2, -deriv V q.1)

theorem potentialVectorField_def (V : ℝ → ℝ) (q : ℝ × ℝ) :
    potentialVectorField V q = (q.2, -deriv V q.1) := rfl

@[simp, grind =] theorem potentialVectorField_apply (V : ℝ → ℝ) (q : ℝ × ℝ) :
    potentialVectorField V q = (q.2, -deriv V q.1) := rfl

/-- Mechanical energy Hamiltonian `H_V(x, y) = y² / 2 + V(x)` for `potentialVectorField V`. -/
noncomputable def potentialHamiltonian (V : ℝ → ℝ) (q : ℝ × ℝ) : ℝ := q.2 ^ 2 / 2 + V q.1

theorem potentialHamiltonian_def (V : ℝ → ℝ) (q : ℝ × ℝ) :
    potentialHamiltonian V q = q.2 ^ 2 / 2 + V q.1 := rfl

@[simp, grind =] theorem potentialHamiltonian_apply (V : ℝ → ℝ) (q : ℝ × ℝ) :
    potentialHamiltonian V q = q.2 ^ 2 / 2 + V q.1 := rfl

/-- A linear map `R : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)` is a linear involution if `R ≠ id` and `R² = id`. -/
def IsLinearInvolution (R : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) : Prop :=
  R ≠ LinearMap.id ∧ R.comp R = LinearMap.id

theorem isLinearInvolution_def (R : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) :
    IsLinearInvolution R = (R ≠ LinearMap.id ∧ R.comp R = LinearMap.id) := rfl

@[simp, grind =] theorem isLinearInvolution_iff {R : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)} :
    IsLinearInvolution R ↔ R ≠ LinearMap.id ∧ R.comp R = LinearMap.id := Iff.rfl

/-- Pointwise involution law `R (R q) = q` for any `IsLinearInvolution R`. -/
theorem IsLinearInvolution.apply_apply {R : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)} (hR : IsLinearInvolution R)
    (q : ℝ × ℝ) : R (R q) = q := DFunLike.congr_fun hR.2 q

/-- Canonical vertical reflection `(u, v) ↦ (u, -v)` on `ℝ × ℝ`. -/
def planarFlipY : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun q := (q.1, -q.2)
  map_add' p q := by ext <;> simp; ring
  map_smul' c q := by ext <;> simp

theorem planarFlipY_def (q : ℝ × ℝ) : planarFlipY q = (q.1, -q.2) := rfl

@[simp, grind =] theorem planarFlipY_apply (q : ℝ × ℝ) : planarFlipY q = (q.1, -q.2) := rfl

/-- The canonical vertical reflection `planarFlipY` is a linear involution on `ℝ × ℝ`. -/
theorem isLinearInvolution_planarFlipY : IsLinearInvolution planarFlipY := by
  refine ⟨fun h ↦ ?_, LinearMap.ext fun q ↦ by ext <;> simp⟩
  have h01 := DFunLike.congr_fun h (0, 1); simp at h01; linarith

/-- A planar vector field `X` is `R`-reversible on `Ω` if `R (X q) = -X (R q)` for all `q ∈ Ω`. -/
def IsReversibleOn (R : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (X : ℝ × ℝ → ℝ × ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ q ∈ Ω, R (X q) = -X (R q)

theorem isReversibleOn_def (R : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (X : ℝ × ℝ → ℝ × ℝ) (Ω : Set (ℝ × ℝ)) :
    IsReversibleOn R X Ω = ∀ q ∈ Ω, R (X q) = -X (R q) := rfl

@[simp, grind =] theorem isReversibleOn_iff {R : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)}
    {X : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)} :
    IsReversibleOn R X Ω ↔ ∀ q ∈ Ω, R (X q) = -X (R q) := Iff.rfl

/-- Restricting the domain `Ω₁ ⊆ Ω₂` preserves `IsReversibleOn`. -/
theorem IsReversibleOn.mono {R : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)} {X : ℝ × ℝ → ℝ × ℝ}
    {Ω₁ Ω₂ : Set (ℝ × ℝ)} (hsub : Ω₁ ⊆ Ω₂) (hrev : IsReversibleOn R X Ω₂) :
    IsReversibleOn R X Ω₁ := fun q hq ↦ hrev q (hsub hq)

/-- Every `rotationalVectorField f` is `planarFlipY`-reversible on any domain `Ω ⊆ ℝ × ℝ`. -/
theorem isReversibleOn_rotationalVectorField (f : ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsReversibleOn planarFlipY (rotationalVectorField f) Ω := fun _ _ ↦ by ext <;> simp

/-- Every `potentialVectorField V` is `planarFlipY`-reversible on any domain `Ω ⊆ ℝ × ℝ`. -/
theorem isReversibleOn_potentialVectorField (V : ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsReversibleOn planarFlipY (potentialVectorField V) Ω := fun _ _ ↦ by ext <;> simp

private lemma hasFDerivAt_rotationalVectorField_zero {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f 0) :
    HasFDerivAt (rotationalVectorField f)
      (f 0 • (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (-ContinuousLinearMap.fst ℝ ℝ ℝ)) (0, 0) := by
  let J : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (-ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hg : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ f (q.1 ^ 2 + q.2 ^ 2)) (0, 0) :=
    (show DifferentiableAt ℝ f ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2) by simpa using hf).comp (0, 0)
      (by fun_prop)
  convert hg.hasFDerivAt.fun_smul J.hasFDerivAt using 1
  · funext q; ext <;> simp [J, mul_comm]
  · apply ContinuousLinearMap.ext; intro v; ext <;> simp [J]

/-- Jacobian determinant `f(0)²` at `(0, 0)` of `rotationalVectorField f`. -/
theorem planarJacobianDet_rotationalVectorField_zero {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f 0) :
    planarJacobianDet (rotationalVectorField f) (0, 0) = f 0 ^ 2 := by
  rw [planarJacobianDet_eq_fderiv, (hasFDerivAt_rotationalVectorField_zero hf).fderiv]; simp; ring

/-- Vanishing planar trace at `(0, 0)` of `rotationalVectorField f`. -/
theorem planarTrace_rotationalVectorField_zero {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f 0) :
    planarTrace (rotationalVectorField f) (0, 0) = 0 := by
  rw [planarTrace_eq_fderiv, (hasFDerivAt_rotationalVectorField_zero hf).fderiv]; simp

end CanonicalFamiliesAndReversibility

/-! ### 5. Positive and Sharpness Benchmark Witnesses -/

section BenchmarkWitnesses

/-- Positive witness: `rotationalVectorField (fun _ ↦ 1)` is `planarFlipY`-reversible on `univ`. -/
theorem isReversibleOn_rotationalVectorField_one :
    IsReversibleOn planarFlipY (rotationalVectorField (fun _ ↦ 1)) Set.univ :=
  isReversibleOn_rotationalVectorField (fun _ ↦ 1) Set.univ

/-- Positive witness: `rotationalVectorField (fun _ ↦ 1)` has unit Jacobian determinant at `0`. -/
theorem planarJacobianDet_rotationalVectorField_one_zero :
    planarJacobianDet (rotationalVectorField (fun _ ↦ 1)) (0, 0) = 1 := by
  simpa using planarJacobianDet_rotationalVectorField_zero (differentiableAt_const (1 : ℝ))

/-- Positive witness: `(0, 0)` is a non-degenerate singular point of `rotationalVectorField 1`. -/
theorem isNonDegenerateSingularPt_rotationalVectorField_one_zero :
    IsNonDegenerateSingularPt (rotationalVectorField (fun _ ↦ 1)) (0, 0) :=
  ⟨by simp, by rw [planarJacobianDet_rotationalVectorField_one_zero]; exact one_ne_zero⟩

/-- Sharpness witness: the radial source `q ↦ (q.1, q.2)` is not `planarFlipY`-reversible. -/
theorem not_isReversibleOn_radial_univ :
    ¬ IsReversibleOn planarFlipY (fun q : ℝ × ℝ ↦ (q.1, q.2)) Set.univ := by
  intro hrev
  have h10 := congrArg Prod.fst (hrev (1, 0) (mem_univ _))
  simp at h10; linarith

/-- The unit ray `t ↦ (Real.exp t, 0)` is a global integral curve of `q ↦ (q.1, q.2)` in `univ`. -/
theorem isPlanarIntegralCurveIn_exp_ray :
    IsPlanarIntegralCurveIn (fun q : ℝ × ℝ ↦ (q.1, q.2)) Set.univ (1, 0)
      (fun t ↦ (Real.exp t, (0 : ℝ))) :=
  ⟨by simp, fun _ ↦ mem_univ _, fun t ↦ (Real.hasDerivAt_exp t).prodMk (hasDerivAt_const t 0)⟩

/-- Sharpness witness: the unit-ray trajectory `t ↦ (Real.exp t, 0)` admits no period `T > 0`. -/
theorem not_periodic_exp_ray {T : ℝ} (hT : 0 < T) :
    ¬ Function.Periodic (fun t : ℝ ↦ (Real.exp t, (0 : ℝ))) T := by
  intro hper
  have h0 := congrArg Prod.fst (hper 0)
  simp only [zero_add, Real.exp_zero] at h0
  exact (Real.one_lt_exp_iff.mpr hT).ne' h0

/-- Sharpness witness: `t ↦ (Real.exp t, 0)` is not a periodic orbit surrounding `(0, 0)`. -/
theorem not_isPeriodicOrbitSurrounding_exp_ray :
    ¬ IsPeriodicOrbitSurrounding (0, 0) (fun t : ℝ ↦ (Real.exp t, (0 : ℝ))) :=
  fun ⟨⟨_, hT, hper⟩, _⟩ ↦ not_periodic_exp_ray hT hper

end BenchmarkWitnesses

end Dynamics
