module

public import PaperLib.Analysis.Sobolev.GeometricRigidity

import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
import PaperLib.Analysis.Sobolev.GeometricRigidity.BallRigidity
import PaperLib.Analysis.Sobolev.GeometricRigidity.LipschitzPatching

/-!
# The Friesecke–James–Müller $L^2$ Geometric Rigidity Theorem and Convex Corollaries

This leaf module proves the quantitative nonlinear $L^2$ geometric rigidity theorem of Friesecke,
James, and Müller (G. Friesecke, R. D. James, and S. Müller, *A theorem on geometric rigidity and
the derivation of nonlinear plate theory from three-dimensional elasticity*, Comm. Pure Appl. Math.
55 (2002), 1461–1506, Theorem 3.1) for connected bounded Lipschitz domains in
`EuclideanSpace ℝ (Fin n)` (`2 ≤ n`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), together with its consequences for uniformly scaled domain families and nonempty
bounded open convex sets:

* `GeometricRigidity.friesecke_james_mueller_rigidity`: on every connected, bounded open Lipschitz
  domain `U : Opens (EuclideanSpace ℝ (Fin n))` (`2 ≤ n`), there exists `C > 0` such that
  `HasGeometricRigidityBound U C`.
* `GeometricRigidity.exists_uniform_geometricRigidity_smul` and
  `GeometricRigidity.exists_uniform_geometricRigidity_vadd_smul`: a single constant `C > 0` serves
  uniformly across all positive dilations `Opens.smulPos hα U` (`0 < α`) and translations
  `Opens.vadd a _`.
* `GeometricRigidity.exists_geometricRigidity_of_convex` and
  `GeometricRigidity.exists_uniform_geometricRigidity_smul_of_convex`: every nonempty, bounded, open
  convex set `U : Opens (EuclideanSpace ℝ (Fin n))` (`2 ≤ n`) unconditionally satisfies both
  conclusions, discharging connectedness via `Convex.isConnected` and Lipschitz-boundary regularity
  via `Convex.isLipschitzDomain_of_affineIsometryEquiv`.

For base cases ($n = 1$ and affine deformations) and the two-ball Lipschitz counterexample
establishing the sharpness of `IsConnected U` under standard Lean axioms, see
`PaperLib.Analysis.Sobolev.GeometricRigidity`.

## Main declarations

* `GeometricRigidity.friesecke_james_mueller_rigidity`.
* `GeometricRigidity.exists_uniform_geometricRigidity_smul`,
  `GeometricRigidity.exists_uniform_geometricRigidity_vadd_smul`.
* `GeometricRigidity.exists_geometricRigidity_of_convex`,
  `GeometricRigidity.exists_uniform_geometricRigidity_smul_of_convex`.

## References

* Alexisz Tamás Gaál, *Long range order in a hard disk model in statistical mechanics*,
  arXiv:1311.5523 (2013) (source licensed under CC BY 3.0).
-/

public section

namespace GeometricRigidity

open Bornology PaperLib.GeometricRigidity TopologicalSpace

/-! ### 1. Friesecke–James–Müller $L^2$ Geometric Rigidity -/

/-- **Friesecke–James–Müller $L^2$ Geometric Rigidity Theorem** (G. Friesecke, R. D. James, and
S. Müller, *A theorem on geometric rigidity and the derivation of nonlinear plate theory from
three-dimensional elasticity*, Comm. Pure Appl. Math. 55 (2002), 1461–1506, Theorem 3.1): for every
dimension `2 ≤ n` and every connected, bounded open Lipschitz domain
`U : Opens (EuclideanSpace ℝ (Fin n))`, there exists a constant `C > 0` depending only on `U` such
that `HasGeometricRigidityBound U C`. -/
theorem friesecke_james_mueller_rigidity
    {n : ℕ} (hn : 2 ≤ n) (U : Opens (EuclideanSpace ℝ (Fin n)))
    (hconn : IsConnected (U : Set (EuclideanSpace ℝ (Fin n))))
    (hbdd : IsBounded (U : Set (EuclideanSpace ℝ (Fin n))))
    (hlip : (U : Set (EuclideanSpace ℝ (Fin n))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (n - 1)))) :
    ∃ C : ℝ, 0 < C ∧ HasGeometricRigidityBound U C := by
  obtain ⟨C₀, hC₀, hball⟩ := exists_interior_ball_rigidity hn
  exact exists_hasGeometricRigidityBound_of_interior_ball_rigidity hn
    (θ := 1 / 32) (by norm_num) (by norm_num) hC₀ hball U hconn hbdd hlip

/-! ### 2. Scaling and Convex-Domain Corollaries -/

/-- **Uniform scale-free $L^2$ geometric rigidity**: for any connected, bounded open Lipschitz
domain `U : Opens (EuclideanSpace ℝ (Fin n))` (`2 ≤ n`), there exists a single constant `C > 0`
such that `HasGeometricRigidityBound (Opens.smulPos hα U) C` holds uniformly for all `α > 0`. -/
theorem exists_uniform_geometricRigidity_smul
    {n : ℕ} (hn : 2 ≤ n) (U : Opens (EuclideanSpace ℝ (Fin n)))
    (hconn : IsConnected (U : Set (EuclideanSpace ℝ (Fin n))))
    (hbdd : IsBounded (U : Set (EuclideanSpace ℝ (Fin n))))
    (hlip : (U : Set (EuclideanSpace ℝ (Fin n))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (n - 1)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (hα : 0 < α), HasGeometricRigidityBound (Opens.smulPos hα U) C := by
  obtain ⟨C, hCpos, hCU⟩ := friesecke_james_mueller_rigidity hn U hconn hbdd hlip
  exact ⟨C, hCpos, fun _ hα ↦ hCU.smulPos hα⟩

/-- **Uniform dilation-and-translation $L^2$ geometric rigidity**: a single constant `C > 0` holds
uniformly across all homothetic translates `Opens.vadd a (Opens.smulPos hα U)` (`α > 0`). -/
theorem exists_uniform_geometricRigidity_vadd_smul
    {n : ℕ} (hn : 2 ≤ n) (U : Opens (EuclideanSpace ℝ (Fin n)))
    (hconn : IsConnected (U : Set (EuclideanSpace ℝ (Fin n))))
    (hbdd : IsBounded (U : Set (EuclideanSpace ℝ (Fin n))))
    (hlip : (U : Set (EuclideanSpace ℝ (Fin n))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (n - 1)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (hα : 0 < α) (a : EuclideanSpace ℝ (Fin n)),
      HasGeometricRigidityBound (Opens.vadd a (Opens.smulPos hα U)) C := by
  obtain ⟨C, hCpos, hCU⟩ := friesecke_james_mueller_rigidity hn U hconn hbdd hlip
  exact ⟨C, hCpos, fun _ hα a ↦ (hCU.smulPos hα).vadd a⟩

/-- **Geometric rigidity on bounded open convex domains**: every nonempty, bounded, open convex set
`U : Opens (EuclideanSpace ℝ (Fin n))` (`2 ≤ n`) admits a positive geometric rigidity constant
`C > 0`. -/
theorem exists_geometricRigidity_of_convex
    {n : ℕ} (hn : 2 ≤ n) (U : Opens (EuclideanSpace ℝ (Fin n)))
    (hne : (U : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hbdd : IsBounded (U : Set (EuclideanSpace ℝ (Fin n))))
    (hconv : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ C : ℝ, 0 < C ∧ HasGeometricRigidityBound U C :=
  friesecke_james_mueller_rigidity hn U (hconv.isConnected hne) hbdd
    (hconv.isLipschitzDomain_of_affineIsometryEquiv U.isOpen
      (euclideanSplitAffineIsometryEquiv (by omega)))

/-- **Uniform scale-free geometric rigidity on bounded open convex domains**: for every nonempty,
bounded, open convex set `U : Opens (EuclideanSpace ℝ (Fin n))` (`2 ≤ n`), there exists a single
constant `C > 0` serving uniformly across all positive dilations `Opens.smulPos hα U` (`α > 0`). -/
theorem exists_uniform_geometricRigidity_smul_of_convex
    {n : ℕ} (hn : 2 ≤ n) (U : Opens (EuclideanSpace ℝ (Fin n)))
    (hne : (U : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hbdd : IsBounded (U : Set (EuclideanSpace ℝ (Fin n))))
    (hconv : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (hα : 0 < α), HasGeometricRigidityBound (Opens.smulPos hα U) C :=
  exists_uniform_geometricRigidity_smul hn U (hconv.isConnected hne) hbdd
    (hconv.isLipschitzDomain_of_affineIsometryEquiv U.isOpen
      (euclideanSplitAffineIsometryEquiv (by omega)))

end GeometricRigidity

end
