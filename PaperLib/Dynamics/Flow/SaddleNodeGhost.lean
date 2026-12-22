/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Flow.HyperbolicSpectrum

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Generalized Saddle-Node Equilibria and Saddle-Node Ghosts

This module develops kinetic slowness functionals, generalized $(j, k)$ saddle-node equilibria,
attracting and non-attracting saddle-node ghosts, the open eigenvalue-crossing conjecture along
center directions, and a concrete planar fold-ghost witness on `EuclideanSpace ℝ (Fin 2)`. All
results are proved under standard Lean axioms, with the open eigenvalue-crossing conjecture stated
purely as a `Prop` predicate.

## Main definitions

* `Dynamics.kineticSlowness`: kinetic slowness functional $Q_\rho(x) = \frac{1}{2}\|f(x, \rho)\|^2$
  for a parameter-dependent autonomous vector field $f : \mathbb{R}^n \times \mathbb{R}^m \to
  \mathbb{R}^n$.
* `Dynamics.IsSaddleNodeEquilibrium`: generalized $(j, k)$ saddle-node equilibria
  $(x^*, \rho_{\mathrm{crit}})$ of $f \in C^\omega(\mathbb{R}^n \times \mathbb{R}^m,
  \mathbb{R}^n)$ with semi-simple zero eigenvalue of multiplicity $j \ge 1$, continuous right/left
  eigenfamilies near $\rho_{\mathrm{crit}}$, parameter transversality, quadratic non-degeneracy on
  $\ker D_x f(x^*, \rho_{\mathrm{crit}})$, and $(k, n - j - k)$ hyperbolic eigenvalue counts.
* `Dynamics.IsGhostCandidateAt`, `Dynamics.ghostParamSet`, `Dynamics.ghostPoint`: strict positive
  global minimizers of $Q_\rho$ on forward non-invariant subsets $\mathcal{A} \subseteq
  \mathbb{R}^n$, their parameter domain, and canonical selector.
* `Dynamics.IsSaddleNodeGhost`, `Dynamics.IsAttractingGhost`, `Dynamics.IsNonAttractingGhost`:
  ghosts of generalized $(j, k)$ saddle-nodes on closed bounded sets, partitioned into attracting
  ($k = 0$) and non-attracting ($k > 0$) types.
* `Dynamics.GhostEigenvalueCrossingConjecture`: open eigenvalue-crossing conjecture along $j$
  linearly independent unit directions near an interior $(j, k)$ saddle-node ghost.
* `Dynamics.planarFoldGhostField`: planar quadratic fold family
  $f(x, \mu) = (\mu_0 + x_0^2, -x_1)$ on `EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)`.

## Main results

* `Dynamics.kineticSlowness_nonneg`, `Dynamics.kineticSlowness_eq_zero_iff`,
  `Dynamics.kineticSlowness_pos_iff`: non-negativity and equilibrium characterization of kinetic
  slowness.
* `Dynamics.IsSaddleNodeEquilibrium.pos_dim`, `Dynamics.IsSaddleNodeEquilibrium.add_le_dim`,
  `Dynamics.IsSaddleNodeEquilibrium.eq_zero`,
  `Dynamics.IsSaddleNodeEquilibrium.not_isHyperbolicSingularity`: basic structural properties and
  non-hyperbolicity of generalized saddle-node equilibria.
* `Dynamics.IsGhostCandidateAt.unique`, `Dynamics.ghostPoint_eq_of_isGhostCandidateAt`,
  `Dynamics.ghostPoint_mem_of_mem_ghostParamSet`: uniqueness and membership of ghost candidates.
* `Dynamics.IsSaddleNodeGhost.parental_mem_and_not_mem_paramSet`,
  `Dynamics.IsSaddleNodeGhost.attracting_or_nonAttracting`: cluster-point non-vacuity, closure
  containment of the parental saddle-node, parameter exclusion, and attracting/non-attracting
  dichotomy.
* `Dynamics.GhostEigenvalueCrossingConjecture.exists_unit_crossing`: conditional existence of at
  least one linear eigenvalue-crossing unit direction at an interior ghost.
* `Dynamics.isSaddleNodeEquilibrium_planarFoldGhostField`,
  `Dynamics.isAttractingGhost_planarFoldGhostField`,
  `Dynamics.not_isGhostCandidateAt_planarFoldGhostField_zero`: non-vacuity and critical-parameter
  sharpness on `EuclideanSpace ℝ (Fin 2)`.

## References

* Y. A. Kuznetsov, *Elements of Applied Bifurcation Theory*, 3rd ed., Applied Mathematical
  Sciences **112**, Springer, New York, 2004, `doi:10.1007/978-1-4757-3978-7`.
* J. Guckenheimer and P. Holmes, *Nonlinear Oscillations, Dynamical Systems, and Bifurcations of
  Vector Fields*, Applied Mathematical Sciences **42**, Springer-Verlag, New York, 1983,
  `doi:10.1007/978-1-4612-1140-2`.
* S. H. Strogatz, *Nonlinear Dynamics and Chaos*, 2nd ed., CRC Press, Boca Raton, FL, 2018,
  `doi:10.1201/9780429492563`.
* S. H. Strogatz and R. M. Westervelt, *Predicted power laws for delayed switching of charge
  density waves*, Phys. Rev. B **40** (1989), 10501–10508.
* S. T. Trickey and L. N. Virgin, *Bottlenecking phenomenon near a saddle-node remnant in a Duffing
  oscillator*, Phys. Lett. A **248** (1998), 185–190, `doi:10.1016/s0375-9601(98)00665-3`.
* L. F. S. Amaral and M. V. Mello, *J. Differential Equations* **253** (2012), 2973–2989.
* D. Koch and A. P. Nandan, *Generalized saddle-node ghosts and their composite structures in
  dynamical systems*, 2026.
-/

public section

namespace Dynamics

open Set Filter Topology
open scoped ContDiff

/-! ### Kinetic slowness -/

section KineticSlowness

/-- The kinetic slowness $Q_\rho(x) = \frac{1}{2} \|f(x, \rho)\|^2$ associated with a
parameter-dependent autonomous vector field $f \colon \mathbb{R}^n \times \mathbb{R}^m \to
\mathbb{R}^n$ at parameter $\rho \in \mathbb{R}^m$ and state $x \in \mathbb{R}^n$. -/
@[expose] noncomputable def kineticSlowness {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (ρ : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖f x ρ‖ ^ 2

/-- Definitional equality for `Dynamics.kineticSlowness`. -/
lemma kineticSlowness_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (ρ : EuclideanSpace ℝ (Fin m)) :
    kineticSlowness f ρ = fun x ↦ (1 / 2 : ℝ) * ‖f x ρ‖ ^ 2 := rfl

/-- Pointwise evaluation of `Dynamics.kineticSlowness`. -/
@[simp, grind =]
lemma kineticSlowness_apply {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (ρ : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    kineticSlowness f ρ x = (1 / 2 : ℝ) * ‖f x ρ‖ ^ 2 := rfl

/-- Kinetic slowness is everywhere non-negative: $0 \le Q_\rho(x)$. -/
lemma kineticSlowness_nonneg {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (ρ : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ kineticSlowness f ρ x := by
  rw [kineticSlowness_apply]; positivity

/-- Kinetic slowness vanishes at $x$ if and only if $x$ is an equilibrium $f(x, \rho) = 0$. -/
lemma kineticSlowness_eq_zero_iff {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {ρ : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} :
    kineticSlowness f ρ x = 0 ↔ f x ρ = 0 := by
  rw [kineticSlowness_apply, mul_eq_zero]; simp

/-- Kinetic slowness is strictly positive at $x$ if and only if $f(x, \rho) \neq 0$. -/
lemma kineticSlowness_pos_iff {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {ρ : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} :
    0 < kineticSlowness f ρ x ↔ f x ρ ≠ 0 := by
  rw [kineticSlowness_apply, mul_pos_iff_of_pos_left (by norm_num), sq_pos_iff, norm_ne_zero_iff]

end KineticSlowness

/-! ### Generalized $(j, k)$ saddle-node equilibria -/

section SaddleNodeEquilibrium

/-- Predicate that $x^* \in \mathbb{R}^n$ is a generalized saddle-node equilibrium of type $(j, k)$
at bifurcation parameter $\rho_{\mathrm{crit}} \in \mathbb{R}^m$ for $\dot{x} = f(x, \rho)$
($1 \le j$, $j + k \le n$): $f \in C^\omega$, $f(x^*, \rho_{\mathrm{crit}}) = 0$, $0$ has algebraic
and geometric multiplicity $j$ in $D_x f(x^*, \rho_{\mathrm{crit}})$ with continuous right/left
eigenfamilies $(v_i, w_i, \lambda_i)$ near $\rho_{\mathrm{crit}}$, parameter transversality,
basis-independent quadratic non-degeneracy on $\ker D_x f(x^*, \rho_{\mathrm{crit}})$, and
$(k, n - j - k)$ open right/left half-plane eigenvalue counts. -/
@[expose] def IsSaddleNodeEquilibrium {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (j k : ℕ) (xStar : EuclideanSpace ℝ (Fin n)) (ρCrit : EuclideanSpace ℝ (Fin m)) : Prop :=
  let A : EuclideanSpace ℝ (Fin m) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun ρ ↦ fderiv ℝ (fun x ↦ f x ρ) xStar
  (1 ≤ j ∧ j + k ≤ n) ∧ ContDiff ℝ ω (Function.uncurry f) ∧ f xStar ρCrit = 0 ∧
    ((complexCharpoly (A ρCrit).toLinearMap).roots.count 0 = j ∧
      Module.finrank ℝ (LinearMap.ker (A ρCrit).toLinearMap) = j) ∧
    (∃ (U : Set (EuclideanSpace ℝ (Fin m)))
      (v : Fin j → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
      (w : Fin j → EuclideanSpace ℝ (Fin m) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
      (eig : Fin j → EuclideanSpace ℝ (Fin m) → ℝ),
      IsOpen U ∧ ρCrit ∈ U ∧ (∀ i : Fin j, ContinuousOn (v i) U) ∧
        (∀ i : Fin j, ContinuousOn (w i) U) ∧ (∀ i : Fin j, ContinuousOn (eig i) U) ∧
        (∀ i : Fin j, eig i ρCrit = 0) ∧
        (∀ ρ ∈ U, LinearIndependent ℝ (fun i : Fin j ↦ v i ρ)) ∧
        (∀ ρ ∈ U, LinearIndependent ℝ (fun i : Fin j ↦ w i ρ)) ∧
        (∀ ρ ∈ U, ∀ i : Fin j, A ρ (v i ρ) = eig i ρ • v i ρ) ∧
        (∀ ρ ∈ U, ∀ i : Fin j, (w i ρ).comp (A ρ) = eig i ρ • w i ρ) ∧
        (∀ i : Fin j, ∃ l : Fin m,
          w i ρCrit (fderiv ℝ (fun ρ ↦ f xStar ρ) ρCrit (EuclideanSpace.single l 1)) ≠ 0) ∧
        (∀ u : EuclideanSpace ℝ (Fin n), u ≠ 0 → A ρCrit u = 0 →
          ∃ i : Fin j,
            w i ρCrit (iteratedFDeriv ℝ 2 (fun x ↦ f x ρCrit) xStar ![u, u]) ≠ 0)) ∧
    (posRealPartEigenCount (A ρCrit).toLinearMap = k ∧
      negRealPartEigenCount (A ρCrit).toLinearMap = n - j - k)

/-- Characterization of `Dynamics.IsSaddleNodeEquilibrium`. -/
lemma isSaddleNodeEquilibrium_iff {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {j k : ℕ} {xStar : EuclideanSpace ℝ (Fin n)} {ρCrit : EuclideanSpace ℝ (Fin m)} :
    IsSaddleNodeEquilibrium f j k xStar ρCrit ↔
      let A : EuclideanSpace ℝ (Fin m) →
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
        fun ρ ↦ fderiv ℝ (fun x ↦ f x ρ) xStar
      (1 ≤ j ∧ j + k ≤ n) ∧ ContDiff ℝ ω (Function.uncurry f) ∧ f xStar ρCrit = 0 ∧
        ((complexCharpoly (A ρCrit).toLinearMap).roots.count 0 = j ∧
          Module.finrank ℝ (LinearMap.ker (A ρCrit).toLinearMap) = j) ∧
        (∃ (U : Set (EuclideanSpace ℝ (Fin m)))
          (v : Fin j → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
          (w : Fin j → EuclideanSpace ℝ (Fin m) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
          (eig : Fin j → EuclideanSpace ℝ (Fin m) → ℝ),
          IsOpen U ∧ ρCrit ∈ U ∧ (∀ i : Fin j, ContinuousOn (v i) U) ∧
            (∀ i : Fin j, ContinuousOn (w i) U) ∧ (∀ i : Fin j, ContinuousOn (eig i) U) ∧
            (∀ i : Fin j, eig i ρCrit = 0) ∧
            (∀ ρ ∈ U, LinearIndependent ℝ (fun i : Fin j ↦ v i ρ)) ∧
            (∀ ρ ∈ U, LinearIndependent ℝ (fun i : Fin j ↦ w i ρ)) ∧
            (∀ ρ ∈ U, ∀ i : Fin j, A ρ (v i ρ) = eig i ρ • v i ρ) ∧
            (∀ ρ ∈ U, ∀ i : Fin j, (w i ρ).comp (A ρ) = eig i ρ • w i ρ) ∧
            (∀ i : Fin j, ∃ l : Fin m,
              w i ρCrit (fderiv ℝ (fun ρ ↦ f xStar ρ) ρCrit (EuclideanSpace.single l 1)) ≠ 0) ∧
            (∀ u : EuclideanSpace ℝ (Fin n), u ≠ 0 → A ρCrit u = 0 →
              ∃ i : Fin j,
                w i ρCrit (iteratedFDeriv ℝ 2 (fun x ↦ f x ρCrit) xStar ![u, u]) ≠ 0)) ∧
        (posRealPartEigenCount (A ρCrit).toLinearMap = k ∧
          negRealPartEigenCount (A ρCrit).toLinearMap = n - j - k) := Iff.rfl

/-- Any saddle-node equilibrium of type $(j, k)$ has strictly positive center dimension $0 < j$. -/
lemma IsSaddleNodeEquilibrium.pos_dim {n m j k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {ρCrit : EuclideanSpace ℝ (Fin m)}
    (h : IsSaddleNodeEquilibrium f j k xStar ρCrit) : 0 < j :=
  (isSaddleNodeEquilibrium_iff.mp h).1.1

/-- Any saddle-node equilibrium of type $(j, k)$ in $\mathbb{R}^n$ satisfies $j + k \le n$. -/
lemma IsSaddleNodeEquilibrium.add_le_dim {n m j k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {ρCrit : EuclideanSpace ℝ (Fin m)}
    (h : IsSaddleNodeEquilibrium f j k xStar ρCrit) : j + k ≤ n :=
  (isSaddleNodeEquilibrium_iff.mp h).1.2

/-- A saddle-node equilibrium $x^*$ at $\rho_{\mathrm{crit}}$ satisfies
$f(x^*, \rho_{\mathrm{crit}}) = 0$. -/
lemma IsSaddleNodeEquilibrium.eq_zero {n m j k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {ρCrit : EuclideanSpace ℝ (Fin m)}
    (h : IsSaddleNodeEquilibrium f j k xStar ρCrit) : f xStar ρCrit = 0 :=
  (isSaddleNodeEquilibrium_iff.mp h).2.2.1

/-- Every saddle-node equilibrium is non-hyperbolic because $0 \in \sigma_{\mathbb{C}}(D_x
f(x^*, \rho_{\mathrm{crit}})_{\mathbb{C}})$ has $\mathrm{Re}(0) = 0$. -/
theorem IsSaddleNodeEquilibrium.not_isHyperbolicSingularity {n m j k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {ρCrit : EuclideanSpace ℝ (Fin m)}
    (h : IsSaddleNodeEquilibrium f j k xStar ρCrit) :
    ¬ IsHyperbolicSingularity (fun x ↦ f x ρCrit) xStar := by
  rcases isSaddleNodeEquilibrium_iff.mp h with ⟨⟨hj, -⟩, -, -, ⟨-, hker⟩, -⟩
  intro hhyp
  have hpos : 0 < Module.finrank ℝ
      (LinearMap.ker (fderiv ℝ (fun x ↦ f x ρCrit) xStar).toLinearMap) := hker ▸ hj
  have hne : LinearMap.ker (fderiv ℝ (fun x ↦ f x ρCrit) xStar).toLinearMap ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hpos; exact Nat.lt_irrefl 0 hpos
  obtain ⟨u, hu_ker, hu_ne⟩ := (Submodule.ne_bot_iff _).mp hne
  exact hhyp.2.2 0
    (zero_mem_complexifiedSpectrum_of_ker_ne_bot hu_ne (LinearMap.mem_ker.mp hu_ker)) rfl

end SaddleNodeEquilibrium

/-! ### Ghost candidates, ghost branches, and saddle-node ghosts -/

section SaddleNodeGhost

/-- Predicate that $x_g \in \mathcal{A}$ is a ghost candidate for $\dot{x} = f(x, \rho)$ on
$\mathcal{A} \subseteq \mathbb{R}^n$: $x_g$ is the strict global minimizer of the strictly
positive kinetic slowness $Q_\rho$ on $\mathcal{A}$, and $\mathcal{A}$ contains no integral curve
on $[0, \infty)$. -/
@[expose] def IsGhostCandidateAt {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (ρ : EuclideanSpace ℝ (Fin m)) (A : Set (EuclideanSpace ℝ (Fin n)))
    (xg : EuclideanSpace ℝ (Fin n)) : Prop :=
  xg ∈ A ∧ 0 < kineticSlowness f ρ xg ∧
    (∀ x ∈ A, x ≠ xg → kineticSlowness f ρ xg < kineticSlowness f ρ x) ∧
    ¬ ∃ γ, IsIntegralCurveOn γ (fun _ x ↦ f x ρ) (Set.Ici (0 : ℝ)) ∧
      ∀ t ∈ Set.Ici (0 : ℝ), γ t ∈ A

/-- Characterization of `Dynamics.IsGhostCandidateAt`. -/
@[simp, grind =]
lemma isGhostCandidateAt_iff {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {ρ : EuclideanSpace ℝ (Fin m)} {A : Set (EuclideanSpace ℝ (Fin n))}
    {xg : EuclideanSpace ℝ (Fin n)} :
    IsGhostCandidateAt f ρ A xg ↔
      xg ∈ A ∧ 0 < kineticSlowness f ρ xg ∧
        (∀ x ∈ A, x ≠ xg → kineticSlowness f ρ xg < kineticSlowness f ρ x) ∧
        ¬ ∃ γ, IsIntegralCurveOn γ (fun _ x ↦ f x ρ) (Set.Ici (0 : ℝ)) ∧
          ∀ t ∈ Set.Ici (0 : ℝ), γ t ∈ A := Iff.rfl

/-- At a fixed parameter $\rho$ and subset $\mathcal{A}$, any ghost candidate $x_g$ is unique
because it is the strict global minimizer of kinetic slowness on $\mathcal{A}$. -/
lemma IsGhostCandidateAt.unique {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {ρ : EuclideanSpace ℝ (Fin m)} {A : Set (EuclideanSpace ℝ (Fin n))}
    {xg₁ xg₂ : EuclideanSpace ℝ (Fin n)}
    (h₁ : IsGhostCandidateAt f ρ A xg₁) (h₂ : IsGhostCandidateAt f ρ A xg₂) :
    xg₁ = xg₂ := by
  rw [isGhostCandidateAt_iff] at h₁ h₂
  by_contra hne
  exact lt_asymm (h₁.2.2.1 xg₂ h₂.1 (Ne.symm hne)) (h₂.2.2.1 xg₁ h₁.1 hne)

/-- The set of parameters $\rho \in \mathbb{R}^m$ for which $\dot{x} = f(x, \rho)$ admits a ghost
candidate on $\mathcal{A} \subseteq \mathbb{R}^n$. -/
@[expose] def ghostParamSet {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin m)) :=
  {ρ | ∃ xg, IsGhostCandidateAt f ρ A xg}

/-- Definitional equality for `Dynamics.ghostParamSet`. -/
lemma ghostParamSet_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    ghostParamSet f A = {ρ | ∃ xg, IsGhostCandidateAt f ρ A xg} := rfl

/-- Membership characterization for `Dynamics.ghostParamSet`. -/
@[simp, grind =]
lemma mem_ghostParamSet_iff {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {A : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin m)} :
    ρ ∈ ghostParamSet f A ↔ ∃ xg, IsGhostCandidateAt f ρ A xg := Iff.rfl

/-- Canonical selector for the ghost candidate point $x_g(\rho) \in \mathbb{R}^n$ on $\mathcal{A}$
at parameter $\rho \in \mathbb{R}^m$. -/
@[expose] noncomputable def ghostPoint {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) (ρ : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  Classical.epsilon (fun xg ↦ IsGhostCandidateAt f ρ A xg)

/-- Definitional equality for `Dynamics.ghostPoint`. -/
lemma ghostPoint_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) (ρ : EuclideanSpace ℝ (Fin m)) :
    ghostPoint f A ρ = Classical.epsilon (fun xg ↦ IsGhostCandidateAt f ρ A xg) := rfl

/-- Whenever $x_g$ is a ghost candidate for $f(\cdot, \rho)$ on $\mathcal{A}$,
`Dynamics.ghostPoint f A ρ` equals $x_g$. -/
lemma ghostPoint_eq_of_isGhostCandidateAt {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {ρ : EuclideanSpace ℝ (Fin m)} {A : Set (EuclideanSpace ℝ (Fin n))}
    {xg : EuclideanSpace ℝ (Fin n)} (h : IsGhostCandidateAt f ρ A xg) :
    ghostPoint f A ρ = xg :=
  (Classical.epsilon_spec ⟨xg, h⟩).unique h

/-- For every $\rho \in \mathrm{ghostParamSet}(f, \mathcal{A})$, `ghostPoint f A ρ` belongs to
$\mathcal{A}$. -/
lemma ghostPoint_mem_of_mem_ghostParamSet {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {A : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin m)}
    (hρ : ρ ∈ ghostParamSet f A) :
    ghostPoint f A ρ ∈ A :=
  (isGhostCandidateAt_iff.mp (Classical.epsilon_spec hρ)).1

/-- Predicate that $x_g \in \mathcal{A}$ is a ghost of a generalized $(j, k)$ saddle-node for
$\dot{x} = f(x, \rho)$ on a closed bounded set $\mathcal{A} \subseteq \mathbb{R}^n$:
$f \in C^\omega$, $\mathcal{A}$ is closed and bounded, $x_g$ is a ghost candidate at $\rho$ on
$\mathcal{A}$, and $x_g(\rho') \to x_{\mathrm{sn}}$ along $\mathrm{ghostParamSet}(f, \mathcal{A})$
at a unique nearest saddle-node parameter $\rho_{\mathrm{crit}} \in
\overline{\mathrm{ghostParamSet}(f, \mathcal{A})}$. -/
@[expose] def IsSaddleNodeGhost {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (j k : ℕ) (ρ : EuclideanSpace ℝ (Fin m)) (A : Set (EuclideanSpace ℝ (Fin n)))
    (xg : EuclideanSpace ℝ (Fin n)) : Prop :=
  ContDiff ℝ ω (Function.uncurry f) ∧ IsClosed A ∧ Bornology.IsBounded A ∧
    IsGhostCandidateAt f ρ A xg ∧
    ∃ xSn ρCrit, IsSaddleNodeEquilibrium f j k xSn ρCrit ∧
      ρCrit ∈ closure (ghostParamSet f A) ∧
      Filter.Tendsto (ghostPoint f A) (nhdsWithin ρCrit (ghostParamSet f A)) (nhds xSn) ∧
      ∀ jHat kHat xHatSn ρHatCrit,
        IsSaddleNodeEquilibrium f jHat kHat xHatSn ρHatCrit → ρHatCrit ≠ ρCrit →
        ‖ρ - ρCrit‖ < ‖ρ - ρHatCrit‖

/-- Characterization of `Dynamics.IsSaddleNodeGhost`. -/
lemma isSaddleNodeGhost_iff {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {j k : ℕ} {ρ : EuclideanSpace ℝ (Fin m)} {A : Set (EuclideanSpace ℝ (Fin n))}
    {xg : EuclideanSpace ℝ (Fin n)} :
    IsSaddleNodeGhost f j k ρ A xg ↔
      ContDiff ℝ ω (Function.uncurry f) ∧ IsClosed A ∧ Bornology.IsBounded A ∧
        IsGhostCandidateAt f ρ A xg ∧
        ∃ xSn ρCrit, IsSaddleNodeEquilibrium f j k xSn ρCrit ∧
          ρCrit ∈ closure (ghostParamSet f A) ∧
          Filter.Tendsto (ghostPoint f A) (nhdsWithin ρCrit (ghostParamSet f A)) (nhds xSn) ∧
          ∀ jHat kHat xHatSn ρHatCrit,
            IsSaddleNodeEquilibrium f jHat kHat xHatSn ρHatCrit → ρHatCrit ≠ ρCrit →
            ‖ρ - ρCrit‖ < ‖ρ - ρHatCrit‖ := Iff.rfl

/-- For any saddle-node ghost $x_g \in \mathcal{A}$, the parental saddle-node witness
$(x_{\mathrm{sn}}, \rho_{\mathrm{crit}})$ satisfies $x_{\mathrm{sn}} \in \mathcal{A}$,
$\rho_{\mathrm{crit}} \notin \mathrm{ghostParamSet}(f, \mathcal{A})$, $\rho \neq
\rho_{\mathrm{crit}}$, and `Filter.NeBot (nhdsWithin ρCrit (ghostParamSet f A))`. -/
theorem IsSaddleNodeGhost.parental_mem_and_not_mem_paramSet {n m j k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {ρ : EuclideanSpace ℝ (Fin m)} {A : Set (EuclideanSpace ℝ (Fin n))}
    {xg : EuclideanSpace ℝ (Fin n)} (h : IsSaddleNodeGhost f j k ρ A xg) :
    ∃ xSn ρCrit, IsSaddleNodeEquilibrium f j k xSn ρCrit ∧
      Filter.NeBot (nhdsWithin ρCrit (ghostParamSet f A)) ∧ xSn ∈ A ∧
      ρCrit ∉ ghostParamSet f A ∧ ρ ≠ ρCrit := by
  rcases isSaddleNodeGhost_iff.mp h with ⟨-, hclosed, -, hc, xSn, ρCrit, hsn, hclos, htend, -⟩
  have hnebot : Filter.NeBot (nhdsWithin ρCrit (ghostParamSet f A)) :=
    mem_closure_iff_nhdsWithin_neBot.mp hclos
  have hxSn_mem : xSn ∈ A := hclosed.mem_of_tendsto htend
    (eventually_of_mem self_mem_nhdsWithin fun _ hρ' ↦ ghostPoint_mem_of_mem_ghostParamSet hρ')
  have hnot_mem : ρCrit ∉ ghostParamSet f A := by
    intro hmem
    obtain ⟨y, hy⟩ := mem_ghostParamSet_iff.mp hmem
    rcases isGhostCandidateAt_iff.mp hy with ⟨-, hy_pos, hy_min, -⟩
    have hzero : kineticSlowness f ρCrit xSn = 0 := kineticSlowness_eq_zero_iff.mpr hsn.eq_zero
    rcases eq_or_ne xSn y with rfl | hne <;> [linarith; linarith [hy_min xSn hxSn_mem hne]]
  have hρ_mem : ρ ∈ ghostParamSet f A := mem_ghostParamSet_iff.mpr ⟨xg, hc⟩
  exact ⟨xSn, ρCrit, hsn, hnebot, hxSn_mem, hnot_mem, fun heq ↦ hnot_mem (heq ▸ hρ_mem)⟩

/-- Predicate that $x_g \in \mathcal{A}$ is an attracting ghost of dimension $j$ (originating from
a $(j, 0)$ saddle-node equilibrium with no unstable directions). -/
@[expose] def IsAttractingGhost {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (j : ℕ) (ρ : EuclideanSpace ℝ (Fin m)) (A : Set (EuclideanSpace ℝ (Fin n)))
    (xg : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsSaddleNodeGhost f j 0 ρ A xg

/-- Characterization of `Dynamics.IsAttractingGhost`. -/
@[simp, grind =]
lemma isAttractingGhost_iff {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {j : ℕ} {ρ : EuclideanSpace ℝ (Fin m)} {A : Set (EuclideanSpace ℝ (Fin n))}
    {xg : EuclideanSpace ℝ (Fin n)} :
    IsAttractingGhost f j ρ A xg ↔ IsSaddleNodeGhost f j 0 ρ A xg := Iff.rfl

/-- Predicate that $x_g \in \mathcal{A}$ is a non-attracting ghost of type $(j, k)$ (originating
from a $(j, k)$ saddle-node equilibrium with $k > 0$ unstable directions). -/
@[expose] def IsNonAttractingGhost {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (j k : ℕ) (ρ : EuclideanSpace ℝ (Fin m)) (A : Set (EuclideanSpace ℝ (Fin n)))
    (xg : EuclideanSpace ℝ (Fin n)) : Prop :=
  0 < k ∧ IsSaddleNodeGhost f j k ρ A xg

/-- Characterization of `Dynamics.IsNonAttractingGhost`. -/
@[simp, grind =]
lemma isNonAttractingGhost_iff {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {j k : ℕ} {ρ : EuclideanSpace ℝ (Fin m)} {A : Set (EuclideanSpace ℝ (Fin n))}
    {xg : EuclideanSpace ℝ (Fin n)} :
    IsNonAttractingGhost f j k ρ A xg ↔ 0 < k ∧ IsSaddleNodeGhost f j k ρ A xg := Iff.rfl

/-- Every saddle-node ghost of type $(j, k)$ is either attracting ($k = 0$) or non-attracting
($k > 0$). -/
lemma IsSaddleNodeGhost.attracting_or_nonAttracting {n m j k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {ρ : EuclideanSpace ℝ (Fin m)} {A : Set (EuclideanSpace ℝ (Fin n))}
    {xg : EuclideanSpace ℝ (Fin n)} (h : IsSaddleNodeGhost f j k ρ A xg) :
    IsAttractingGhost f j ρ A xg ∨ IsNonAttractingGhost f j k ρ A xg := by
  rcases Nat.eq_zero_or_pos k with rfl | hk <;> [exact Or.inl h; exact Or.inr ⟨hk, h⟩]

end SaddleNodeGhost

/-! ### Open conjecture: eigenvalue crossing along ghost center directions -/

section GhostConjecture

/-- **Eigenvalue Crossing Conjecture for Saddle-Node Ghosts** (open problem; strictly a `Prop`
definition, following D. Koch and A. P. Nandan, *Generalized saddle-node ghosts and their composite
structures in dynamical systems*, 2026): for any interior $(j, k)$ saddle-node ghost
$x_g \in \mathrm{int}(\mathcal{A})$ of $\dot{x} = f(x, \rho)$, there exist $j$ linearly independent
unit directions $u_i \in \mathbb{R}^n$, radii $\delta_i > 0$, slopes $c_i > 0$, and continuous
branches $\lambda_i \colon \mathbb{R} \to \mathbb{R}$ on $B(0, \delta_i)$ ($i \in \mathrm{Fin}\, j$)
with $\lambda_i(0) = 0$ such that $x_g + t u_i \in \mathcal{A}$ and
$(\lambda_i(t) : \mathbb{C}) \in \sigma_{\mathbb{C}}(D_x f(x_g + t u_i, \rho)_{\mathbb{C}})$ on
$B(0, \delta_i)$, $\lambda_i(t) < 0$ for $t < 0$, $\lambda_i(t) > 0$ for $t > 0$, and
$\lim_{t \to 0} (\lambda_i(t) - c_i t) / t = 0$. -/
@[expose] def GhostEigenvalueCrossingConjecture : Prop :=
  ∀ (n m j k : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (ρ : EuclideanSpace ℝ (Fin m)) (A : Set (EuclideanSpace ℝ (Fin n)))
    (xg : EuclideanSpace ℝ (Fin n)),
    IsSaddleNodeGhost f j k ρ A xg → xg ∈ interior A →
    ∃ (u : Fin j → EuclideanSpace ℝ (Fin n)) (δ c : Fin j → ℝ) (ev : Fin j → ℝ → ℝ),
      LinearIndependent ℝ u ∧
      ∀ i : Fin j, ‖u i‖ = 1 ∧ 0 < δ i ∧ 0 < c i ∧
        ContinuousOn (ev i) (Metric.ball (0 : ℝ) (δ i)) ∧ ev i 0 = 0 ∧
        (∀ t ∈ Metric.ball (0 : ℝ) (δ i), xg + t • u i ∈ A) ∧
        (∀ t ∈ Metric.ball (0 : ℝ) (δ i),
          (ev i t : ℂ) ∈
            complexifiedSpectrum (fderiv ℝ (fun x ↦ f x ρ) (xg + t • u i)).toLinearMap) ∧
        (∀ t ∈ Metric.ball (0 : ℝ) (δ i), t < 0 → ev i t < 0) ∧
        (∀ t ∈ Metric.ball (0 : ℝ) (δ i), 0 < t → 0 < ev i t) ∧
        Filter.Tendsto (fun t ↦ (ev i t - c i * t) / t) (nhdsWithin 0 {0}ᶜ) (nhds 0)

/-- Characterization of `Dynamics.GhostEigenvalueCrossingConjecture`. -/
@[simp]
lemma ghostEigenvalueCrossingConjecture_iff :
    GhostEigenvalueCrossingConjecture ↔
      ∀ (n m j k : ℕ)
        (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
        (ρ : EuclideanSpace ℝ (Fin m)) (A : Set (EuclideanSpace ℝ (Fin n)))
        (xg : EuclideanSpace ℝ (Fin n)),
        IsSaddleNodeGhost f j k ρ A xg → xg ∈ interior A →
        ∃ (u : Fin j → EuclideanSpace ℝ (Fin n)) (δ c : Fin j → ℝ) (ev : Fin j → ℝ → ℝ),
          LinearIndependent ℝ u ∧
          ∀ i : Fin j, ‖u i‖ = 1 ∧ 0 < δ i ∧ 0 < c i ∧
            ContinuousOn (ev i) (Metric.ball (0 : ℝ) (δ i)) ∧ ev i 0 = 0 ∧
            (∀ t ∈ Metric.ball (0 : ℝ) (δ i), xg + t • u i ∈ A) ∧
            (∀ t ∈ Metric.ball (0 : ℝ) (δ i),
              (ev i t : ℂ) ∈
                complexifiedSpectrum (fderiv ℝ (fun x ↦ f x ρ) (xg + t • u i)).toLinearMap) ∧
            (∀ t ∈ Metric.ball (0 : ℝ) (δ i), t < 0 → ev i t < 0) ∧
            (∀ t ∈ Metric.ball (0 : ℝ) (δ i), 0 < t → 0 < ev i t) ∧
            Filter.Tendsto (fun t ↦ (ev i t - c i * t) / t) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
  Iff.rfl

/-- Conditional consequence under standard Lean axioms: assuming
`Dynamics.GhostEigenvalueCrossingConjecture`, every interior $(j, k)$ saddle-node ghost admits at
least one unit direction $u$ along which an instantaneous real eigenvalue crosses $0$ linearly
from negative to positive inside $\mathcal{A}$. -/
theorem GhostEigenvalueCrossingConjecture.exists_unit_crossing
    (hconj : GhostEigenvalueCrossingConjecture) {n m j k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {ρ : EuclideanSpace ℝ (Fin m)} {A : Set (EuclideanSpace ℝ (Fin n))}
    {xg : EuclideanSpace ℝ (Fin n)}
    (hghost : IsSaddleNodeGhost f j k ρ A xg) (hint : xg ∈ interior A) :
    ∃ (u : EuclideanSpace ℝ (Fin n)) (δ c : ℝ) (ev : ℝ → ℝ),
      ‖u‖ = 1 ∧ 0 < δ ∧ 0 < c ∧ ContinuousOn ev (Metric.ball (0 : ℝ) δ) ∧ ev 0 = 0 ∧
      (∀ t ∈ Metric.ball (0 : ℝ) δ, xg + t • u ∈ A) ∧
      (∀ t ∈ Metric.ball (0 : ℝ) δ,
        (ev t : ℂ) ∈
          complexifiedSpectrum (fderiv ℝ (fun x ↦ f x ρ) (xg + t • u)).toLinearMap) ∧
      (∀ t ∈ Metric.ball (0 : ℝ) δ, t < 0 → ev t < 0) ∧
      (∀ t ∈ Metric.ball (0 : ℝ) δ, 0 < t → 0 < ev t) ∧
      Filter.Tendsto (fun t ↦ (ev t - c * t) / t) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  have hj : 0 < j := by
    rcases (isSaddleNodeGhost_iff.mp hghost).2.2.2.2 with ⟨xSn, ρCrit, hsn, -⟩; exact hsn.pos_dim
  obtain ⟨u, δ, c, ev, _, hi⟩ := hconj n m j k f ρ A xg hghost hint
  exact ⟨u ⟨0, hj⟩, δ ⟨0, hj⟩, c ⟨0, hj⟩, ev ⟨0, hj⟩, hi ⟨0, hj⟩⟩

end GhostConjecture

/-! ### Concrete planar `[Nontrivial]` fold-ghost witness on `EuclideanSpace ℝ (Fin 2)` -/

section PlanarWitness

private noncomputable def e2Proj (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap

private noncomputable def e1Proj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap

private noncomputable def diagTwoCLM (a b : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (a • e2Proj 0).smulRight (WithLp.toLp 2 ![1, 0]) +
    (b • e2Proj 1).smulRight (WithLp.toLp 2 ![0, 1])

private lemma diagTwoCLM_apply (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    diagTwoCLM a b x i = (if i = 0 then a else b) * x i := by
  fin_cases i <;> simp [diagTwoCLM, e2Proj]

/-- Planar parameter-dependent quadratic fold vector field
$f(x, \mu) = (\mu_0 + x_0^2, -x_1)$ on `EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)`. -/
@[expose] noncomputable def planarFoldGhostField
    (x : EuclideanSpace ℝ (Fin 2)) (μ : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![μ 0 + x 0 ^ 2, -(x 1)]

/-- Coordinate evaluation of `Dynamics.planarFoldGhostField`. -/
@[simp, grind =]
lemma planarFoldGhostField_apply
    (x : EuclideanSpace ℝ (Fin 2)) (μ : EuclideanSpace ℝ (Fin 1)) :
    planarFoldGhostField x μ = WithLp.toLp 2 ![μ 0 + x 0 ^ 2, -(x 1)] := rfl

private lemma contDiff_omega_planarFoldGhostField :
    ContDiff ℝ ω (Function.uncurry planarFoldGhostField) := by
  let toE := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
  let fst := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1))
  let snd := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1))
  refine toE.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i <;> [exact (e1Proj.comp snd).contDiff.add (((e2Proj 0).comp fst).contDiff.pow 2);
    exact ((e2Proj 1).comp fst).contDiff.neg]

private lemma hasFDerivAt_planarFoldGhostField
    (x : EuclideanSpace ℝ (Fin 2)) (μ : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun y ↦ planarFoldGhostField y μ) (diagTwoCLM (2 * x 0) (-1)) x := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ μ 0 + (e2Proj 0 y) ^ 2)
      ((2 * x 0) • e2Proj 0) x := by
    convert (hasFDerivAt_const (μ 0) x).add (((e2Proj 0).hasFDerivAt (x := x)).pow 2) using 1
    ext v; simp [e2Proj]
  have hsum := (h0.smul_const e₀).add (((e2Proj 1).hasFDerivAt (x := x)).neg.smul_const e₁)
  have hfn : ((fun y : EuclideanSpace ℝ (Fin 2) ↦ (μ 0 + e2Proj 0 y ^ 2) • e₀) +
      fun y : EuclideanSpace ℝ (Fin 2) ↦ (-⇑(e2Proj 1)) y • e₁) =
      fun y ↦ planarFoldGhostField y μ := by ext y i; fin_cases i <;> simp [e₀, e₁, e2Proj]
  have hlin : ((2 * x 0) • e2Proj 0).smulRight e₀ + (-e2Proj 1).smulRight e₁ =
      diagTwoCLM (2 * x 0) (-1) := by
    ext y i; fin_cases i <;> simp [e₀, e₁, diagTwoCLM_apply, e2Proj]
  rw [hfn, hlin] at hsum; exact hsum

private noncomputable def foldSecondBilinear :
    EuclideanSpace ℝ (Fin 2) →L[ℝ]
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
  LinearMap.toContinuousBilinearMap
    { toFun := fun u ↦
        { toFun := fun v ↦ WithLp.toLp 2 ![2 * u 0 * v 0, 0]
          map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring
          map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring }
      map_add' := fun _ _ ↦ by ext v i; fin_cases i <;> simp; ring
      map_smul' := fun _ _ ↦ by ext v i; fin_cases i <;> simp; ring }

private lemma iteratedFDeriv_two_planarFoldGhostField
    (μ : EuclideanSpace ℝ (Fin 1)) (u : EuclideanSpace ℝ (Fin 2)) :
    iteratedFDeriv ℝ 2 (fun y ↦ planarFoldGhostField y μ) 0 ![u, u] =
      WithLp.toLp 2 ![2 * u 0 ^ 2, 0] := by
  have hfn : (fun y ↦ fderiv ℝ (fun z ↦ planarFoldGhostField z μ) y) =
      fun y ↦ foldSecondBilinear y + diagTwoCLM 0 (-1) := by
    ext y v i; rw [(hasFDerivAt_planarFoldGhostField y μ).fderiv]
    fin_cases i <;> simp [foldSecondBilinear, diagTwoCLM_apply]
  have hdf : HasFDerivAt (fun y ↦ fderiv ℝ (fun z ↦ planarFoldGhostField z μ) y)
      foldSecondBilinear 0 := by
    rw [hfn]; convert foldSecondBilinear.hasFDerivAt.add (hasFDerivAt_const _ 0) using 1
    exact (add_zero _).symm
  rw [iteratedFDeriv_two_apply, hdf.fderiv]; ext i; fin_cases i <;> simp [foldSecondBilinear]; ring

private noncomputable def kerPlanarFoldZeroEquiv (μ : EuclideanSpace ℝ (Fin 1)) :
    LinearMap.ker (fderiv ℝ (fun x ↦ planarFoldGhostField x μ) 0).toLinearMap ≃ₗ[ℝ] ℝ where
  toFun u := u.val 0
  invFun c := ⟨WithLp.toLp 2 ![c, 0], by
    change (fderiv ℝ (fun x ↦ planarFoldGhostField x μ) 0) _ = 0
    rw [(hasFDerivAt_planarFoldGhostField 0 μ).fderiv]
    ext i; fin_cases i <;> simp [diagTwoCLM_apply]⟩
  left_inv u := by
    let v : EuclideanSpace ℝ (Fin 2) := u.val
    have hu : diagTwoCLM 0 (-1) v = 0 := by
      have h : (fderiv ℝ (fun x ↦ planarFoldGhostField x μ) 0) v = 0 := u.property
      rwa [(hasFDerivAt_planarFoldGhostField 0 μ).fderiv, PiLp.zero_apply, mul_zero] at h
    have hu1 : v 1 = 0 := by
      simpa [diagTwoCLM_apply] using congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hu
    ext i; fin_cases i <;> simp [v, hu1]
  right_inv _ := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma roots_planarFoldGhostField_zero (μ : EuclideanSpace ℝ (Fin 1)) :
    (complexCharpoly
        (fderiv ℝ (fun x ↦ planarFoldGhostField x μ) 0).toLinearMap).roots =
      {(0 : ℂ), (-1 : ℂ)} := by
  rw [complexCharpoly_def, (hasFDerivAt_planarFoldGhostField 0 μ).fderiv, PiLp.zero_apply,
    mul_zero]
  let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hmat : LinearMap.toMatrix e e (diagTwoCLM 0 (-1)).toLinearMap =
      Matrix.diagonal ![0, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e, LinearMap.toMatrix_apply, diagTwoCLM_apply]
  have hcp : (diagTwoCLM 0 (-1)).toLinearMap.charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C (-1)) := by
    rw [← LinearMap.charpoly_toMatrix (diagTwoCLM 0 (-1)).toLinearMap e, hmat,
      Matrix.charpoly, Matrix.charmatrix_diagonal, Matrix.det_diagonal, Fin.prod_univ_two]; simp
  rw [hcp, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, Polynomial.roots_mul
      (mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_X, Polynomial.roots_X_sub_C]; simp

/-- On the `[Nontrivial]` space `EuclideanSpace ℝ (Fin 2)`, $(0, 0)$ is a generalized $(1, 0)$
saddle-node equilibrium of `Dynamics.planarFoldGhostField`. -/
theorem isSaddleNodeEquilibrium_planarFoldGhostField :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      IsSaddleNodeEquilibrium planarFoldGhostField 1 0 0 0 := by
  refine ⟨inferInstance, isSaddleNodeEquilibrium_iff.mpr ?_⟩
  have hsing : ({(-1 : ℂ)} : Multiset ℂ) = (-1 : ℂ) ::ₘ 0 := rfl
  refine ⟨⟨le_rfl, by omega⟩, contDiff_omega_planarFoldGhostField,
    by ext i; fin_cases i <;> simp, ?_, ?_, ?_⟩
  · exact ⟨by rw [roots_planarFoldGhostField_zero 0, Multiset.insert_eq_cons,
      Multiset.count_cons_self, hsing, Multiset.count_cons_of_ne (by norm_num),
      Multiset.count_zero], by rw [(kerPlanarFoldZeroEquiv 0).finrank_eq, Module.finrank_self]⟩
  · refine ⟨Set.univ, fun _ _ ↦ WithLp.toLp 2 ![1, 0], fun _ _ ↦ e2Proj 0, fun _ _ ↦ 0,
      isOpen_univ, mem_univ _, fun _ ↦ continuousOn_const, fun _ ↦ continuousOn_const,
      fun _ ↦ continuousOn_const, fun _ ↦ rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ρ _; rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
      simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
    · intro ρ _; rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
      simpa [e2Proj] using DFunLike.congr_fun hc (WithLp.toLp 2 ![1, 0])
    · intro ρ _ i; fin_cases i; dsimp only; rw [(hasFDerivAt_planarFoldGhostField 0 ρ).fderiv]
      ext r; fin_cases r <;> simp [diagTwoCLM_apply]
    · intro ρ _ i; fin_cases i; dsimp only; rw [(hasFDerivAt_planarFoldGhostField 0 ρ).fderiv]
      ext y; simp [e2Proj, diagTwoCLM_apply]
    · intro i; fin_cases i; refine ⟨0, ?_⟩
      have hp : HasFDerivAt (fun ρ : EuclideanSpace ℝ (Fin 1) ↦ planarFoldGhostField 0 ρ)
          (e1Proj.smulRight (WithLp.toLp 2 ![1, 0])) 0 := by
        convert (e1Proj.hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin 1)))).smul_const
          (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) using 1
        ext ρ r; fin_cases r <;> simp [e1Proj]
      rw [hp.fderiv]; simp [e1Proj, e2Proj]
    · intro u hu hker
      have hu1 : u 1 = 0 := by
        dsimp only at hker; rw [(hasFDerivAt_planarFoldGhostField 0 0).fderiv] at hker
        simpa [diagTwoCLM_apply] using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hker
      have hu0 : u 0 ≠ 0 := fun h0 ↦ hu (by ext r; fin_cases r <;> simp [h0, hu1])
      exact ⟨0, by rw [iteratedFDeriv_two_planarFoldGhostField]; simp [e2Proj, hu0]⟩
  · classical
    refine ⟨?_, ?_⟩
    · rw [posRealPartEigenCount_def, roots_planarFoldGhostField_zero 0, Multiset.insert_eq_cons,
        Multiset.countP_cons, hsing, Multiset.countP_cons, Multiset.countP_zero]; simp
    · rw [negRealPartEigenCount_def, roots_planarFoldGhostField_zero 0, Multiset.insert_eq_cons,
        Multiset.countP_cons, hsing, Multiset.countP_cons, Multiset.countP_zero]; simp

private lemma isGhostCandidateAt_planarFoldGhostField_zero {r : ℝ} (hr : 0 < r)
    {μ : EuclideanSpace ℝ (Fin 1)} (hμ : 0 < μ 0) :
    IsGhostCandidateAt planarFoldGhostField μ (Metric.closedBall 0 r) 0 := by
  rw [isGhostCandidateAt_iff]
  refine ⟨Metric.mem_closedBall_self hr.le, ?_, ?_, ?_⟩
  · rw [kineticSlowness_pos_iff]; intro hz
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hz; simp at h0; linarith
  · intro x _ hx
    rw [kineticSlowness_apply, kineticSlowness_apply, mul_lt_mul_iff_right₀ (by norm_num),
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [planarFoldGhostField_apply, PiLp.zero_apply, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, neg_zero]
    rcases (by by_contra! hb; exact hx (by ext i; fin_cases i <;> [exact hb.1; exact hb.2]) :
        x 0 ≠ 0 ∨ x 1 ≠ 0) with hx0 | hx1
    · nlinarith [sq_pos_iff.mpr hx0, sq_nonneg (x 0 ^ 2), sq_nonneg (x 1)]
    · nlinarith [sq_pos_iff.mpr hx1, sq_nonneg (x 0)]
  · rintro ⟨γ, hγ, hball⟩
    let g : ℝ → ℝ := fun t ↦ γ t 0
    have hg : ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt g ((planarFoldGhostField (γ t) μ) 0) (Set.Ici 0) t :=
      fun t ht ↦ (e2Proj 0).hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht)
    let T : ℝ := max 0 ((r - g 0 + 1) / μ 0)
    have hT0 : 0 ≤ T := le_max_left 0 _
    have hmvt : 0 ≤ T → μ 0 * (T - 0) ≤ g T - g 0 :=
      (convex_Ici (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv
        (fun t ht ↦ (hg t ht).continuousWithinAt)
        (by rw [interior_Ici]; exact fun t (ht : 0 < t) ↦
          ((hg t ht.le).hasDerivAt (Ici_mem_nhds ht)).differentiableAt.differentiableWithinAt)
        (by rw [interior_Ici]; intro t (ht : 0 < t)
            rw [((hg t ht.le).hasDerivAt (Ici_mem_nhds ht)).deriv]
            simp only [planarFoldGhostField_apply, Matrix.cons_val_zero]
            linarith [sq_nonneg (γ t 0)])
        0 (by simp) T hT0
    have habs : |g T| ≤ r := by
      simpa [g, Real.norm_eq_abs] using (PiLp.norm_apply_le (γ T) 0).trans
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hball T hT0)
    linarith [hmvt hT0, (div_le_iff₀' hμ).mp (le_max_right 0 _ : (r - g 0 + 1) / μ 0 ≤ T),
      (abs_le.mp habs).2]

/-- On the `[Nontrivial]` space `EuclideanSpace ℝ (Fin 2)`, for every $\mu_0 > 0$ and radius
$r > 0$, the origin $x_g = 0$ is a $1$-dimensional attracting ghost of
`Dynamics.planarFoldGhostField` on `Metric.closedBall 0 r`. -/
theorem isAttractingGhost_planarFoldGhostField {r : ℝ} (hr : 0 < r)
    {μ : EuclideanSpace ℝ (Fin 1)} (hμ : 0 < μ 0) :
    IsAttractingGhost planarFoldGhostField 1 μ (Metric.closedBall 0 r) 0 := by
  rw [isAttractingGhost_iff, isSaddleNodeGhost_iff]
  refine ⟨contDiff_omega_planarFoldGhostField, Metric.isClosed_closedBall,
    Metric.isBounded_closedBall, isGhostCandidateAt_planarFoldGhostField_zero hr hμ,
    0, 0, isSaddleNodeEquilibrium_planarFoldGhostField.2, ?_, ?_, ?_⟩
  · rw [Metric.mem_closure_iff]; intro ε hε
    let μ' : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (ε / 2)
    refine ⟨μ', mem_ghostParamSet_iff.mpr
      ⟨0, isGhostCandidateAt_planarFoldGhostField_zero hr (by simp [μ']; linarith)⟩, ?_⟩
    rw [dist_zero_left, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with μ' hμ'
    obtain ⟨xg, hxg⟩ := mem_ghostParamSet_iff.mp hμ'
    rcases isGhostCandidateAt_iff.mp hxg with ⟨hmem, -, hmin, -⟩
    have hks : kineticSlowness planarFoldGhostField μ' (-xg) =
        kineticSlowness planarFoldGhostField μ' xg := by
      rw [kineticSlowness_apply, kineticSlowness_apply, PiLp.norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    have hneg : -xg = xg := by
      by_contra hne
      linarith [hmin (-xg) (by simpa [Metric.mem_closedBall, dist_zero_right] using hmem) hne]
    have h0 : xg = 0 := (smul_eq_zero.mp (show (2 : ℝ) • xg = 0 by
      rw [two_smul ℝ xg]; nth_rw 1 [← hneg]; exact neg_add_cancel xg)).resolve_left (by norm_num)
    exact (ghostPoint_eq_of_isGhostCandidateAt (h0 ▸ hxg)).symm
  · intro jHat kHat xHatSn ρHatCrit hsn hne
    have h0_eq := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hsn.eq_zero
    simp only [planarFoldGhostField_apply, Matrix.cons_val_zero, PiLp.zero_apply] at h0_eq
    have hlt : ρHatCrit 0 < 0 := lt_of_le_of_ne (by nlinarith [sq_nonneg (xHatSn 0)])
      (fun hz ↦ hne (by ext i; fin_cases i; exact hz))
    refine (abs_lt_of_sq_lt_sq' ?_ (norm_nonneg _)).2
    rw [sub_zero, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; nlinarith

/-- Sharpness at the critical parameter $\mu = 0$: whenever $0 \in \mathcal{A}$, no point
$x_g \in \mathcal{A}$ is a ghost candidate for `Dynamics.planarFoldGhostField`. -/
theorem not_isGhostCandidateAt_planarFoldGhostField_zero
    {A : Set (EuclideanSpace ℝ (Fin 2))} (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ A)
    (xg : EuclideanSpace ℝ (Fin 2)) :
    ¬ IsGhostCandidateAt planarFoldGhostField 0 A xg := by
  rintro ⟨_, hpos, hmin, _⟩
  have hzero : kineticSlowness planarFoldGhostField 0 0 = 0 := by
    rw [kineticSlowness_eq_zero_iff]; ext i; fin_cases i <;> simp
  rcases eq_or_ne xg 0 with rfl | hne
  · linarith
  · linarith [hmin 0 h0 hne.symm, kineticSlowness_nonneg planarFoldGhostField 0 xg]

end PlanarWitness

end Dynamics
