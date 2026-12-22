/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Harmonic.Polyharmonic
public import PaperLib.Analysis.Sobolev.SharpFractionalTrace
public import PaperLib.Geometry.Riemannian.SphereLaplacian
public import PaperLib.Geometry.Riemannian.SphereSobolev.Stereographic

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Conformal
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary.Chart
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Weak
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Conformal
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Hessian.WithMetric
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

/-!
# Spherical GJMS Differential Operators and Stereographic Conformal Intertwining

On the round unit sphere `Sⁿ = Metric.sphere (0 : E) 1` of a real inner product space `E` of
dimension `n + 1`, the conformally covariant differential operator `P_{2m}` of Graham, Jenne,
Mason, and Sparling factors into `m` commuting shifted Laplace–Beltrami operators:
`P_{2m} = ∏_{i = 0}^{m - 1} (-Δ_{Sⁿ} - (i + n / 2) (i - n / 2 + 1))`.

Under equatorial stereographic coordinates `Φ_z : ℝⁿ → Sⁿ \ {z}` with conformal factor
`Ω(x) = 2 / (1 + ‖x‖²)`, `P_{2m}` intertwines directly with the flat polyharmonic operator
`(-Δ)^m` on `ℝⁿ`:
`(P_{2m} v)(Φ_z(x)) = Ω(x)^{-(n + 2m) / 2} (-Δ)^m (Ω^{(n - 2m) / 2} (v ∘ Φ_z))(x)`.

All declarations in this module live in `namespace ConformalGeometry` and rely strictly on
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `ConformalGeometry.gjmsFactor`, `ConformalGeometry.gjmsOperator`,
  `ConformalGeometry.gjmsQCurvature`: shifted second-order factor, recursive `2m`-th order
  spherical GJMS operator, and Branson `Q_{2m}`-curvature constant, with `_def`, smoothness
  (`contMDiff_gjmsOperator`, `contMDiff_infty_gjmsOperator`), and linearity lemmas.
* `ConformalGeometry.gjmsOperator_const_prod`, `ConformalGeometry.gjmsOperator_const`,
  `ConformalGeometry.gjmsOperator_const_odd`, `ConformalGeometry.half_sub_mul_gjmsQCurvature`,
  `ConformalGeometry.integral_mul_gjmsOperator_eq`, `ConformalGeometry.integral_gjmsOperator`,
  `ConformalGeometry.laplaceBeltrami_comp_unitSphereEquiv`,
  `ConformalGeometry.gjmsOperator_comp_unitSphereEquiv`: action on constants, `Q_{2m}` identity,
  formal self-adjointness on `Sⁿ`, mean-value formula, and `O(n + 1)` isometry equivariance.
* `ConformalGeometry.gjmsPolyEigenvalue`,
  `ConformalGeometry.gjmsOperator_of_mem_sphericalHarmonicSubmodule`,
  `ConformalGeometry.gjmsPolyEigenvalue_eq_gjmsEigenvalue`,
  `ConformalGeometry.gjmsPolyEigenvalue_ne_zero`,
  `ConformalGeometry.abs_gjmsPolyEigenvalue_strictMono`,
  `ConformalGeometry.gjmsPolyEigenvalue_pos_of_two_mul_eq_succ`,
  `ConformalGeometry.gjmsPolyEigenvalue_zero_neg_of_two_mul_eq_succ`,
  `ConformalGeometry.exists_lower_bound_gjmsPolyEigenvalue`,
  `ConformalGeometry.exists_upper_bound_inv_abs_gjmsPolyEigenvalue`: spherical harmonic spectrum,
  Gamma-ratio formula, strict monotonicity, sign in `2m = n + 1`, and elliptic growth bounds.
* `ConformalGeometry.laplaceBeltrami_comp_equatorialStereoInv`,
  `ConformalGeometry.laplacian_euler`,
  `ConformalGeometry.iteratedLaplacian_mul_inv_conformalFactor`,
  `ConformalGeometry.gjmsOperator_comp_equatorialStereoInv`: stereographic Laplace–Beltrami
  representation, Euclidean commutators, and exact stereographic conformal intertwining.
* `ConformalGeometry.gjmsOperator_const_two_three`, `ConformalGeometry.gjmsQCurvature_two_three`,
  `ConformalGeometry.gjmsQCurvature_three_three`, `ConformalGeometry.gjmsQCurvature_three_five`:
  concrete rational evaluations at `(m, n) = (2, 3)`, `(3, 3)`, and `(3, 5)`.

## References

* C. R. Graham, R. Jenne, L. J. Mason, and G. A. J. Sparling, *Conformally invariant powers of
  the Laplacian, I: Existence*, J. London Math. Soc. (2) 46 (1992), 557–565.
* F. Hang, *On the higher order conformal covariant operators on the sphere*, Commun. Contemp.
  Math. 9 (2007), 279–299, Section 2.
* Ali Hyder, Quôc Anh Ngô, *On the Hang-Yang conjecture for GJMS equations on $\mathbb S^n$*,
  arXiv:2307.05401 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter InnerProductSpace Laplacian Manifold MeasureTheory Metric Module Topology
open scoped ContDiff Gradient InnerProductSpace Laplacian Manifold Real

namespace ConformalGeometry

/-! ### Section 1: Spherical GJMS Operator, Q-Curvature, Smoothness, and Linearity -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Single second-order factor `-Δ_{Sⁿ} - (i + n / 2) (i - n / 2 + 1)` of the spherical GJMS
operator on `Sⁿ = Metric.sphere (0 : E) 1`. -/
def gjmsFactor (n i : ℕ) [Fact (finrank ℝ E = n + 1)]
    (v : sphere (0 : E) 1 → ℝ) (x : sphere (0 : E) 1) : ℝ :=
  -TauCeti.Manifold.laplaceBeltrami (𝓡 n) v x -
    ((i : ℝ) + (n : ℝ) / 2) * ((i : ℝ) - (n : ℝ) / 2 + 1) * v x

/-- Unapplied definitional formula for `gjmsFactor`. -/
theorem gjmsFactor_def (n i : ℕ) [Fact (finrank ℝ E = n + 1)] (v : sphere (0 : E) 1 → ℝ) :
    gjmsFactor n i v = fun x ↦ -TauCeti.Manifold.laplaceBeltrami (𝓡 n) v x -
      ((i : ℝ) + (n : ℝ) / 2) * ((i : ℝ) - (n : ℝ) / 2 + 1) * v x := by rfl

@[simp, grind =]
theorem gjmsFactor_apply (n i : ℕ) [Fact (finrank ℝ E = n + 1)]
    (v : sphere (0 : E) 1 → ℝ) (x : sphere (0 : E) 1) :
    gjmsFactor n i v x = -TauCeti.Manifold.laplaceBeltrami (𝓡 n) v x -
      ((i : ℝ) + (n : ℝ) / 2) * ((i : ℝ) - (n : ℝ) / 2 + 1) * v x := by rfl

/-- The `2m`-th order spherical GJMS differential operator `P_{2m}` on the round unit sphere
`Sⁿ = Metric.sphere (0 : E) 1`, defined recursively as the composition of `gjmsFactor n i` for
`0 ≤ i < m`. -/
def gjmsOperator : ℕ → (n : ℕ) → [Fact (finrank ℝ E = n + 1)] →
    (sphere (0 : E) 1 → ℝ) → sphere (0 : E) 1 → ℝ
  | 0, _, _, v => v
  | m + 1, n, _, v => gjmsFactor n m (gjmsOperator m n v)

/-- Unapplied structural recursion formula for `gjmsOperator`. -/
theorem gjmsOperator_def (m n : ℕ) [Fact (finrank ℝ E = n + 1)] (v : sphere (0 : E) 1 → ℝ) :
    gjmsOperator m n v =
      Nat.rec (motive := fun _ ↦ sphere (0 : E) 1 → ℝ) v (fun i acc ↦ gjmsFactor n i acc) m := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (gjmsFactor n m) ih

@[simp, grind =]
theorem gjmsOperator_zero (n : ℕ) [Fact (finrank ℝ E = n + 1)] (v : sphere (0 : E) 1 → ℝ) :
    gjmsOperator 0 n v = v := by rfl

@[simp, grind =]
theorem gjmsOperator_succ (m n : ℕ) [Fact (finrank ℝ E = n + 1)] (v : sphere (0 : E) 1 → ℝ) :
    gjmsOperator (m + 1) n v = gjmsFactor n m (gjmsOperator m n v) := by rfl

/-- Constant Branson `Q_{2m}`-curvature of the round unit sphere `Sⁿ`:
`Q_{2m} = (2 / (n - 2m)) * (Γ(n / 2 + m) / Γ(n / 2 - m))`. -/
def gjmsQCurvature (m n : ℕ) : ℝ :=
  (2 / ((n : ℝ) - 2 * (m : ℝ))) *
    (Real.Gamma ((n : ℝ) / 2 + (m : ℝ)) / Real.Gamma ((n : ℝ) / 2 - (m : ℝ)))

/-- Definitional formula for `gjmsQCurvature`. -/
theorem gjmsQCurvature_def (m n : ℕ) :
    gjmsQCurvature m n = (2 / ((n : ℝ) - 2 * (m : ℝ))) *
      (Real.Gamma ((n : ℝ) / 2 + (m : ℝ)) / Real.Gamma ((n : ℝ) / 2 - (m : ℝ))) := by rfl

/-- Each second-order factor `gjmsFactor n i` lowers `C^k` regularity on `Sⁿ` by two orders. -/
theorem contMDiff_gjmsFactor {n i : ℕ} [Fact (finrank ℝ E = n + 1)]
    {k : ℕ∞ω} {v : sphere (0 : E) 1 → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) (k + 2) v) :
    ContMDiff (𝓡 n) 𝓘(ℝ) k (gjmsFactor n i v) := by
  have : FiniteDimensional ℝ E :=
    Module.finite_of_finrank_pos (by rw [Fact.out (p := finrank ℝ E = n + 1)]; omega)
  have hlap := TauCeti.Manifold.contMDiff_laplaceBeltrami (m := ω) (k := ω) le_top le_top hv
  rw [gjmsFactor_def]
  exact hlap.neg.sub (contMDiff_const.mul (hv.of_le (by simp)))

/-- The `2m`-th order GJMS operator lowers `C^k` manifold regularity on `Sⁿ` by `2m` orders. -/
theorem contMDiff_gjmsOperator {m n : ℕ} [Fact (finrank ℝ E = n + 1)]
    {k : ℕ∞ω} {v : sphere (0 : E) 1 → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) (k + (2 * m : ℕ)) v) :
    ContMDiff (𝓡 n) 𝓘(ℝ) k (gjmsOperator m n v) := by
  induction m generalizing k with
  | zero => simpa only [Nat.mul_zero, Nat.cast_zero, add_zero, gjmsOperator_zero] using hv
  | succ m ih =>
    rw [gjmsOperator_succ]
    refine contMDiff_gjmsFactor (ih ?_)
    have hcast : ((2 * (m + 1) : ℕ) : ℕ∞ω) = 2 + ((2 * m : ℕ) : ℕ∞ω) := by
      rw [show 2 * (m + 1) = 2 + 2 * m by omega, Nat.cast_add]; rfl
    rwa [add_assoc, ← hcast]

private lemma contMDiff_two_gjmsOperator_of_succ {m n : ℕ} [Fact (finrank ℝ E = n + 1)]
    {v : sphere (0 : E) 1 → ℝ} (hv : ContMDiff (𝓡 n) 𝓘(ℝ) (2 * (m + 1) : ℕ) v) :
    ContMDiff (𝓡 n) 𝓘(ℝ) 2 (gjmsOperator m n v) := by
  have hstep : (2 : ℕ∞ω) + ((2 * m : ℕ) : ℕ∞ω) = ((2 * (m + 1) : ℕ) : ℕ∞ω) := by
    rw [← show 2 + 2 * m = 2 * (m + 1) by omega, Nat.cast_add]; rfl
  exact contMDiff_gjmsOperator (by rwa [hstep])

private lemma contMDiff_two_mul_of_succ {m n : ℕ} [Fact (finrank ℝ E = n + 1)]
    {v : sphere (0 : E) 1 → ℝ} (hv : ContMDiff (𝓡 n) 𝓘(ℝ) (2 * (m + 1) : ℕ) v) :
    ContMDiff (𝓡 n) 𝓘(ℝ) (2 * m : ℕ) v :=
  hv.of_le (by exact_mod_cast (by omega : 2 * m ≤ 2 * (m + 1)))

/-- Smooth (`C^∞`) functions on `Sⁿ` are mapped to smooth (`C^∞`) functions by `gjmsOperator`. -/
theorem contMDiff_infty_gjmsOperator {m n : ℕ} [Fact (finrank ℝ E = n + 1)]
    {v : sphere (0 : E) 1 → ℝ} (hv : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v) :
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (gjmsOperator m n v) := by
  have heq : (∞ : ℕ∞ω) + ((2 * m : ℕ) : ℕ∞ω) = (∞ : ℕ∞ω) := by
    change ((⊤ : ℕ∞) : WithTop ℕ∞) + (((2 * m : ℕ) : ℕ∞) : WithTop ℕ∞) = ((⊤ : ℕ∞) : WithTop ℕ∞)
    rw [← WithTop.coe_add, top_add]
  exact contMDiff_gjmsOperator (by rwa [heq])

private theorem gjmsFactor_zero_fun (n i : ℕ) [Fact (finrank ℝ E = n + 1)] :
    gjmsFactor n i (0 : sphere (0 : E) 1 → ℝ) = 0 := by
  have : FiniteDimensional ℝ E :=
    Module.finite_of_finrank_pos (by rw [Fact.out (p := finrank ℝ E = n + 1)]; omega)
  ext x; simp [TauCeti.Manifold.laplaceBeltrami_zero]

/-- `gjmsOperator` maps the zero function to the zero function. -/
@[simp, grind =]
theorem gjmsOperator_zero_fun (m n : ℕ) [Fact (finrank ℝ E = n + 1)] :
    gjmsOperator m n (0 : sphere (0 : E) 1 → ℝ) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [gjmsOperator_succ, ih, gjmsFactor_zero_fun]

private theorem gjmsFactor_add {n i : ℕ} [Fact (finrank ℝ E = n + 1)]
    {u v : sphere (0 : E) 1 → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) (hv : ContMDiff (𝓡 n) 𝓘(ℝ) 2 v) :
    gjmsFactor n i (u + v) = gjmsFactor n i u + gjmsFactor n i v := by
  have : FiniteDimensional ℝ E :=
    Module.finite_of_finrank_pos (by rw [Fact.out (p := finrank ℝ E = n + 1)]; omega)
  ext x
  simp only [gjmsFactor_apply, Pi.add_apply, TauCeti.Manifold.laplaceBeltrami_add (𝓡 n) hu hv]
  ring

/-- Additivity of `gjmsOperator m n` on `C^{2m}` functions on `Sⁿ`. -/
theorem gjmsOperator_add {m n : ℕ} [Fact (finrank ℝ E = n + 1)]
    {u v : sphere (0 : E) 1 → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ) (2 * m : ℕ) u)
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) (2 * m : ℕ) v) :
    gjmsOperator m n (u + v) = gjmsOperator m n u + gjmsOperator m n v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [gjmsOperator_succ, gjmsOperator_succ, gjmsOperator_succ,
      ih (contMDiff_two_mul_of_succ hu) (contMDiff_two_mul_of_succ hv),
      gjmsFactor_add (contMDiff_two_gjmsOperator_of_succ hu)
        (contMDiff_two_gjmsOperator_of_succ hv)]

private theorem gjmsFactor_smul {n i : ℕ} [Fact (finrank ℝ E = n + 1)] (c : ℝ)
    {v : sphere (0 : E) 1 → ℝ} (hv : ContMDiff (𝓡 n) 𝓘(ℝ) 2 v) :
    gjmsFactor n i (c • v) = c • gjmsFactor n i v := by
  have : FiniteDimensional ℝ E :=
    Module.finite_of_finrank_pos (by rw [Fact.out (p := finrank ℝ E = n + 1)]; omega)
  ext x
  simp only [gjmsFactor_apply, Pi.smul_apply, smul_eq_mul,
    TauCeti.Manifold.laplaceBeltrami_smul (𝓡 n) c hv]
  ring

/-- Scalar homogeneity of `gjmsOperator m n` on `C^{2m}` functions on `Sⁿ`. -/
theorem gjmsOperator_smul {m n : ℕ} [Fact (finrank ℝ E = n + 1)] (c : ℝ)
    {v : sphere (0 : E) 1 → ℝ} (hv : ContMDiff (𝓡 n) 𝓘(ℝ) (2 * m : ℕ) v) :
    gjmsOperator m n (c • v) = c • gjmsOperator m n v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [gjmsOperator_succ, gjmsOperator_succ, ih (contMDiff_two_mul_of_succ hv),
      gjmsFactor_smul c (contMDiff_two_gjmsOperator_of_succ hv)]

/-- Negation commutes with `gjmsOperator m n` on `C^{2m}` functions on `Sⁿ`. -/
theorem gjmsOperator_neg {m n : ℕ} [Fact (finrank ℝ E = n + 1)]
    {v : sphere (0 : E) 1 → ℝ} (hv : ContMDiff (𝓡 n) 𝓘(ℝ) (2 * m : ℕ) v) :
    gjmsOperator m n (-v) = -gjmsOperator m n v := by
  simpa only [neg_one_smul] using gjmsOperator_smul (-1 : ℝ) hv

/-- Subtraction commutes with `gjmsOperator m n` on `C^{2m}` functions on `Sⁿ`. -/
theorem gjmsOperator_sub {m n : ℕ} [Fact (finrank ℝ E = n + 1)]
    {u v : sphere (0 : E) 1 → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ) (2 * m : ℕ) u)
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) (2 * m : ℕ) v) :
    gjmsOperator m n (u - v) = gjmsOperator m n u - gjmsOperator m n v := by
  rw [sub_eq_add_neg, gjmsOperator_add hu (v := -v) hv.neg, gjmsOperator_neg hv, ← sub_eq_add_neg]

end Definitions

/-! ### Section 2: Constants, Q-Curvature, Integration, Symmetry, and Isometry Equivariance -/

section ConstantsAndSymmetry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Polynomial spectral eigenvalue of `gjmsOperator m n` on spherical harmonics of degree `d`:
`λ_{m, n}(d) = ∏_{i = 0}^{m - 1} (d (d + n - 1) - (i + n / 2) (i - n / 2 + 1))`. -/
def gjmsPolyEigenvalue (m n d : ℕ) : ℝ :=
  ∏ i ∈ Finset.range m,
    ((d : ℝ) * ((d : ℝ) + (n : ℝ) - 1) -
      ((i : ℝ) + (n : ℝ) / 2) * ((i : ℝ) - (n : ℝ) / 2 + 1))

/-- Definitional formula for `gjmsPolyEigenvalue`. -/
theorem gjmsPolyEigenvalue_def (m n d : ℕ) :
    gjmsPolyEigenvalue m n d =
      ∏ i ∈ Finset.range m,
        ((d : ℝ) * ((d : ℝ) + (n : ℝ) - 1) -
          ((i : ℝ) + (n : ℝ) / 2) * ((i : ℝ) - (n : ℝ) / 2 + 1)) := by
  rfl

@[simp, grind =]
theorem gjmsPolyEigenvalue_zero_left (n d : ℕ) : gjmsPolyEigenvalue 0 n d = 1 := by
  simp [gjmsPolyEigenvalue_def]

theorem gjmsPolyEigenvalue_succ_left (m n d : ℕ) :
    gjmsPolyEigenvalue (m + 1) n d =
      gjmsPolyEigenvalue m n d *
        ((d : ℝ) * ((d : ℝ) + (n : ℝ) - 1) -
          ((m : ℝ) + (n : ℝ) / 2) * ((m : ℝ) - (n : ℝ) / 2 + 1)) := by
  rw [gjmsPolyEigenvalue_def, gjmsPolyEigenvalue_def, Finset.prod_range_succ]

private theorem gjmsPolyEigenvalue_eq_linear_prod (m n d : ℕ) :
    gjmsPolyEigenvalue m n d =
      ∏ j ∈ Finset.range (2 * m), ((d : ℝ) + (n : ℝ) / 2 - (m : ℝ) + (j : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [gjmsPolyEigenvalue_succ_left, ih, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
      Finset.prod_range_succ', Finset.prod_range_succ]
    simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    have hshift :
        (∏ k ∈ Finset.range (2 * m),
          ((d : ℝ) + (n : ℝ) / 2 - ((m : ℝ) + 1) + ((k : ℝ) + 1))) =
        ∏ j ∈ Finset.range (2 * m), ((d : ℝ) + (n : ℝ) / 2 - (m : ℝ) + (j : ℝ)) :=
      Finset.prod_congr rfl fun j _ ↦ by ring
    rw [hshift]; ring

private theorem prod_range_add_div_Gamma {s : ℝ} {k : ℕ}
    (hs : ∀ r : ℕ, s ≠ -(r : ℝ)) :
    Real.Gamma (s + (k : ℝ)) / Real.Gamma s = ∏ j ∈ Finset.range k, (s + (j : ℝ)) := by
  induction k with
  | zero => simp [Real.Gamma_ne_zero hs]
  | succ k ih =>
    have hsk : s + (k : ℝ) ≠ 0 := fun h ↦ hs k (by linarith)
    rw [Finset.prod_range_succ, ← ih, show s + ((k + 1 : ℕ) : ℝ) = (s + (k : ℝ)) + 1 by
      push_cast; ring, Real.Gamma_add_one hsk]
    ring

private theorem gamma_div_gamma_eq_linear_prod {m n d : ℕ} (hn : 1 ≤ n)
    (hpole : ∀ j < 2 * m, (d : ℝ) + (n : ℝ) / 2 - (m : ℝ) + (j : ℝ) ≠ 0) :
    gjmsPolyEigenvalue m n d =
      Real.Gamma ((d : ℝ) + (n : ℝ) / 2 + (m : ℝ)) /
        Real.Gamma ((d : ℝ) + (n : ℝ) / 2 - (m : ℝ)) := by
  rw [gjmsPolyEigenvalue_eq_linear_prod]
  set s : ℝ := (d : ℝ) + (n : ℝ) / 2 - (m : ℝ)
  have hs : ∀ r : ℕ, s ≠ -(r : ℝ) := fun r hr ↦ by
    by_cases hlt : r < 2 * m
    · exact hpole r hlt (by dsimp [s] at hr ⊢; linarith)
    · have hge : (2 * (m : ℝ)) ≤ (r : ℝ) := by exact_mod_cast (Nat.le_of_not_lt hlt)
      have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      dsimp [s] at hr; linarith
  have htop : (d : ℝ) + (n : ℝ) / 2 + (m : ℝ) = s + ((2 * m : ℕ) : ℝ) := by
    dsimp [s]; push_cast; ring
  rw [htop, prod_range_add_div_Gamma hs]

private theorem odd_shifted_ne_zero (m : ℕ) {n : ℕ} (hodd : Odd n) (d j : ℕ) :
    (d : ℝ) + (n : ℝ) / 2 - (m : ℝ) + (j : ℝ) ≠ 0 := by
  obtain ⟨k, rfl⟩ := hodd
  intro h
  have h2 : ((2 * d + (2 * k + 1) - 2 * m + 2 * j : ℤ) : ℝ) = 0 := by
    push_cast at h ⊢; linarith
  have hint : (2 * d + (2 * k + 1) - 2 * m + 2 * j : ℤ) = 0 := by exact_mod_cast h2
  omega

/-- Action of `gjmsOperator m n` on any constant function `fun _ ↦ c` on `Sⁿ`, expressed as the
explicit product `∏_{i = 0}^{m - 1} (-(i + n / 2) (i - n / 2 + 1)) * c`. -/
theorem gjmsOperator_const_prod (m n : ℕ) [Fact (finrank ℝ E = n + 1)]
    (c : ℝ) (x : sphere (0 : E) 1) :
    gjmsOperator m n (fun _ : sphere (0 : E) 1 ↦ c) x =
      (∏ i ∈ Finset.range m,
        (-((i : ℝ) + (n : ℝ) / 2) * ((i : ℝ) - (n : ℝ) / 2 + 1))) * c := by
  have : FiniteDimensional ℝ E :=
    Module.finite_of_finrank_pos (by rw [Fact.out (p := finrank ℝ E = n + 1)]; omega)
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [gjmsOperator_succ, funext ih, gjmsFactor_apply, TauCeti.Manifold.laplaceBeltrami_const,
      Finset.prod_range_succ]
    ring

/-- Action of `gjmsOperator m n` on constants via `Γ(n / 2 + m) / Γ(n / 2 - m)` for `1 ≤ n`
whenever none of the `2m` linear factors `n / 2 - m + j` (`0 ≤ j < 2m`) vanishes. -/
theorem gjmsOperator_const {m n : ℕ} [Fact (finrank ℝ E = n + 1)]
    (hn : 1 ≤ n) (hpole : ∀ j < 2 * m, (n : ℝ) / 2 - (m : ℝ) + (j : ℝ) ≠ 0)
    (c : ℝ) (x : sphere (0 : E) 1) :
    gjmsOperator m n (fun _ : sphere (0 : E) 1 ↦ c) x =
      (Real.Gamma ((n : ℝ) / 2 + (m : ℝ)) / Real.Gamma ((n : ℝ) / 2 - (m : ℝ))) * c := by
  rw [gjmsOperator_const_prod]
  have heq : (∏ i ∈ Finset.range m,
      (-((i : ℝ) + (n : ℝ) / 2) * ((i : ℝ) - (n : ℝ) / 2 + 1))) = gjmsPolyEigenvalue m n 0 := by
    rw [gjmsPolyEigenvalue_def]; exact Finset.prod_congr rfl fun _ _ ↦ by ring
  have hgam := gamma_div_gamma_eq_linear_prod (m := m) (n := n) (d := 0) hn
    (fun j hj ↦ by simpa using hpole j hj)
  simp only [Nat.cast_zero, zero_add] at hgam
  rw [heq, hgam]

/-- In every odd dimension `n`, `gjmsOperator m n` maps a constant `c` to
`(Γ(n / 2 + m) / Γ(n / 2 - m)) * c` unconditionally for all orders `m`. -/
theorem gjmsOperator_const_odd (m : ℕ) {n : ℕ} [Fact (finrank ℝ E = n + 1)]
    (hodd : Odd n) (c : ℝ) (x : sphere (0 : E) 1) :
    gjmsOperator m n (fun _ : sphere (0 : E) 1 ↦ c) x =
      (Real.Gamma ((n : ℝ) / 2 + (m : ℝ)) / Real.Gamma ((n : ℝ) / 2 - (m : ℝ))) * c := by
  have hn : 1 ≤ n := by obtain ⟨k, rfl⟩ := hodd; omega
  exact gjmsOperator_const hn (fun j _ ↦ by simpa using odd_shifted_ne_zero m hodd 0 j) c x

/-- Branson's `Q_{2m}`-curvature identity `((n - 2m) / 2) * Q_{2m} = Γ(n / 2 + m) / Γ(n / 2 - m)`
in every non-critical dimension `n ≠ 2m`. -/
theorem half_sub_mul_gjmsQCurvature {m n : ℕ} (h : n ≠ 2 * m) :
    (((n : ℝ) - 2 * (m : ℝ)) / 2) * gjmsQCurvature m n =
      Real.Gamma ((n : ℝ) / 2 + (m : ℝ)) / Real.Gamma ((n : ℝ) / 2 - (m : ℝ)) := by
  have hne : (n : ℝ) - 2 * (m : ℝ) ≠ 0 := fun h0 ↦
    h (by exact_mod_cast (show (n : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; linarith))
  rw [gjmsQCurvature_def]; field_simp [hne]

private theorem integral_mul_gjmsFactor_eq {n : ℕ} (i : ℕ)
    [FiniteDimensional ℝ E] [Fact (finrank ℝ E = n + 1)] [MeasurableSpace E] [BorelSpace E]
    {u v : sphere (0 : E) 1 → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) (hv : ContMDiff (𝓡 n) 𝓘(ℝ) 2 v) :
    ∫ x, u x * gjmsFactor n i v x ∂TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1) =
      ∫ x, gjmsFactor n i u x * v x ∂TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1) := by
  let μ := TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1)
  have : IsFiniteMeasure μ := TauCeti.isFiniteMeasure_riemannianVolume_sphere
  set c : ℝ := ((i : ℝ) + (n : ℝ) / 2) * ((i : ℝ) - (n : ℝ) / 2 + 1)
  have h1 : Integrable (fun x ↦ -(u x * TauCeti.Manifold.laplaceBeltrami (𝓡 n) v x)) μ :=
    (hu.continuous.mul (TauCeti.Manifold.continuous_laplaceBeltrami hv)).neg
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun x ↦ c * (u x * v x)) μ :=
    (continuous_const.mul (hu.continuous.mul hv.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h3 : Integrable (fun x ↦ -(TauCeti.Manifold.laplaceBeltrami (𝓡 n) u x * v x)) μ :=
    ((TauCeti.Manifold.continuous_laplaceBeltrami hu).mul hv.continuous).neg
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hL : (fun x ↦ u x * gjmsFactor n i v x) =
      fun x ↦ -(u x * TauCeti.Manifold.laplaceBeltrami (𝓡 n) v x) - c * (u x * v x) := by
    ext x; simp only [gjmsFactor_apply, c]; ring
  have hR : (fun x ↦ gjmsFactor n i u x * v x) =
      fun x ↦ -(TauCeti.Manifold.laplaceBeltrami (𝓡 n) u x * v x) - c * (u x * v x) := by
    ext x; simp only [gjmsFactor_apply, c]; ring
  change ∫ x, u x * gjmsFactor n i v x ∂μ = ∫ x, gjmsFactor n i u x * v x ∂μ
  rw [hL, hR, integral_sub h1 h2, integral_sub h3 h2, integral_neg, integral_neg,
    TauCeti.Manifold.integral_mul_laplaceBeltrami_right_eq_left hu
      (HasCompactSupport.of_compactSpace u) hv]

private theorem gjmsFactor_comm {n : ℕ} (i j : ℕ) [Fact (finrank ℝ E = n + 1)]
    {v : sphere (0 : E) 1 → ℝ} (hv : ContMDiff (𝓡 n) 𝓘(ℝ) 4 v) :
    gjmsFactor n i (gjmsFactor n j v) = gjmsFactor n j (gjmsFactor n i v) := by
  have : FiniteDimensional ℝ E :=
    Module.finite_of_finrank_pos (by rw [Fact.out (p := finrank ℝ E = n + 1)]; omega)
  set ci : ℝ := ((i : ℝ) + (n : ℝ) / 2) * ((i : ℝ) - (n : ℝ) / 2 + 1)
  set cj : ℝ := ((j : ℝ) + (n : ℝ) / 2) * ((j : ℝ) - (n : ℝ) / 2 + 1)
  have hv2 : ContMDiff (𝓡 n) 𝓘(ℝ) 2 v := hv.of_le (by norm_num)
  have hv22 : ContMDiff (𝓡 n) 𝓘(ℝ) ((2 : ℕ∞ω) + 2) v := by
    rwa [show ((2 : ℕ∞ω) + 2) = 4 by norm_num]
  let w : sphere (0 : E) 1 → ℝ := TauCeti.Manifold.laplaceBeltrami (𝓡 n) v
  have hw2 : ContMDiff (𝓡 n) 𝓘(ℝ) 2 w :=
    TauCeti.Manifold.contMDiff_laplaceBeltrami (m := ω) (k := ω) le_top le_top hv22
  have heqi : gjmsFactor n i v = -w - ci • v := by
    ext x; simp [gjmsFactor_apply, ci, w, smul_eq_mul]
  have heqj : gjmsFactor n j v = -w - cj • v := by
    ext x; simp [gjmsFactor_apply, cj, w, smul_eq_mul]
  ext x
  rw [heqj, heqi, gjmsFactor_apply, gjmsFactor_apply,
    TauCeti.Manifold.laplaceBeltrami_sub (𝓡 n) (f := -w) (g := cj • v) hw2.neg
      (contMDiff_const.mul hv2) x,
    TauCeti.Manifold.laplaceBeltrami_neg (𝓡 n) (f := w) hw2 x,
    TauCeti.Manifold.laplaceBeltrami_smul (𝓡 n) cj hv2 x,
    TauCeti.Manifold.laplaceBeltrami_sub (𝓡 n) (f := -w) (g := ci • v) hw2.neg
      (contMDiff_const.mul hv2) x,
    TauCeti.Manifold.laplaceBeltrami_neg (𝓡 n) (f := w) hw2 x,
    TauCeti.Manifold.laplaceBeltrami_smul (𝓡 n) ci hv2 x]
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, ci, cj]
  ring

private theorem gjmsOperator_gjmsFactor_comm {m n : ℕ} (j : ℕ) [Fact (finrank ℝ E = n + 1)]
    {v : sphere (0 : E) 1 → ℝ} (hv : ContMDiff (𝓡 n) 𝓘(ℝ) (2 * (m + 1) : ℕ) v) :
    gjmsOperator m n (gjmsFactor n j v) = gjmsFactor n j (gjmsOperator m n v) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h4 : (4 : ℕ∞ω) + ((2 * m : ℕ) : ℕ∞ω) = ((2 * (m + 2) : ℕ) : ℕ∞ω) := by
      rw [← show 4 + 2 * m = 2 * (m + 2) by omega, Nat.cast_add]; rfl
    have hv_m4 : ContMDiff (𝓡 n) 𝓘(ℝ) 4 (gjmsOperator m n v) :=
      contMDiff_gjmsOperator (by rwa [h4])
    rw [gjmsOperator_succ, ih (contMDiff_two_mul_of_succ hv), gjmsFactor_comm m j hv_m4,
      gjmsOperator_succ]

/-- **Formal self-adjointness of `gjmsOperator` on `Sⁿ`.** For `C^{2m}` functions `u, v` on `Sⁿ`,
`∫ u (P_{2m} v) dV = ∫ (P_{2m} u) v dV`. -/
theorem integral_mul_gjmsOperator_eq {m n : ℕ}
    [FiniteDimensional ℝ E] [Fact (finrank ℝ E = n + 1)] [MeasurableSpace E] [BorelSpace E]
    {u v : sphere (0 : E) 1 → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ) (2 * m : ℕ) u)
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) (2 * m : ℕ) v) :
    ∫ x, u x * gjmsOperator m n v x ∂TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1) =
      ∫ x, gjmsOperator m n u x * v x ∂TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1) := by
  induction m generalizing u v with
  | zero => rfl
  | succ m ih =>
    have hstep : ((2 * m : ℕ) : ℕ∞ω) + 2 = ((2 * (m + 1) : ℕ) : ℕ∞ω) := by
      rw [← show 2 * m + 2 = 2 * (m + 1) by omega, Nat.cast_add]; rfl
    have hu_2 : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u :=
      hu.of_le (by exact_mod_cast (by omega : 2 ≤ 2 * (m + 1)))
    have hfu : ContMDiff (𝓡 n) 𝓘(ℝ) (2 * m : ℕ) (gjmsFactor n m u) :=
      contMDiff_gjmsFactor (by rwa [hstep])
    rw [gjmsOperator_succ, integral_mul_gjmsFactor_eq m hu_2
      (contMDiff_two_gjmsOperator_of_succ hv), ih hfu (contMDiff_two_mul_of_succ hv),
      gjmsOperator_gjmsFactor_comm m hu, ← gjmsOperator_succ]

/-- **Spherical integral formula for `gjmsOperator`.** Integrating `P_{2m} v` against the round
volume measure multiplies `∫ v dV` by the constant-mode eigenvalue
`∏_{i = 0}^{m - 1} (-(i + n / 2) (i - n / 2 + 1))`. -/
theorem integral_gjmsOperator {m n : ℕ}
    [FiniteDimensional ℝ E] [Fact (finrank ℝ E = n + 1)] [MeasurableSpace E] [BorelSpace E]
    {v : sphere (0 : E) 1 → ℝ} (hv : ContMDiff (𝓡 n) 𝓘(ℝ) (2 * m : ℕ) v) :
    ∫ x, gjmsOperator m n v x ∂TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1) =
      (∏ i ∈ Finset.range m,
        (-((i : ℝ) + (n : ℝ) / 2) * ((i : ℝ) - (n : ℝ) / 2 + 1))) *
        ∫ x, v x ∂TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1) := by
  have h1 : (fun x ↦ gjmsOperator m n v x) =
      fun x ↦ (1 : ℝ) * gjmsOperator m n v x := funext fun _ ↦ (one_mul _).symm
  rw [h1, integral_mul_gjmsOperator_eq contMDiff_const hv]
  have hconst : (fun x ↦ gjmsOperator m n (fun _ : sphere (0 : E) 1 ↦ (1 : ℝ)) x * v x) =
      fun x ↦ (∏ i ∈ Finset.range m,
        (-((i : ℝ) + (n : ℝ) / 2) * ((i : ℝ) - (n : ℝ) / 2 + 1))) * v x := by
    ext x; rw [gjmsOperator_const_prod, mul_one]
  rw [hconst, integral_const_mul]

private theorem isLocalRiemannianIsometry_laplaceBeltrami_comp
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I : ModelWithCorners ℝ E₁ H₁}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H₁ M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E₁ (fun x : M ↦ TangentSpace I x)]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {J : ModelWithCorners ℝ E₂ H₂}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H₂ N] [IsManifold J 2 N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J 1 E₂ (fun y : N ↦ TangentSpace J y)]
    {f : M → N} (hf : TauCeti.IsLocalRiemannianIsometry I J f)
    {φ : N → ℝ} {x : M} (hφ : ContMDiffAt J 𝓘(ℝ) 2 φ (f x)) :
    TauCeti.Manifold.laplaceBeltrami I (φ ∘ f) x =
      TauCeti.Manifold.laplaceBeltrami J φ (f x) := by
  obtain ⟨e, he⟩ := hf.exists_linearIsometryEquiv_eq_mfderiv x
  let b := stdOrthonormalBasis ℝ (TangentSpace J (f x))
  rw [TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian I (φ ∘ f) x (b.map e.symm),
    TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian J φ (f x) b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hf.hessian_comp hφ, OrthonormalBasis.map_apply, ← he, e.apply_symm_apply]

/-- **`O(n + 1)` Riemannian isometry equivariance of `laplaceBeltrami` on `Sⁿ`.** -/
theorem laplaceBeltrami_comp_unitSphereEquiv
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}
    [Fact (finrank ℝ E = n + 1)] [Fact (finrank ℝ F = n + 1)]
    (e : E ≃ₗᵢ[ℝ] F) {v : sphere (0 : F) 1 → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) 2 v) (x : sphere (0 : E) 1) :
    TauCeti.Manifold.laplaceBeltrami (𝓡 n) (v ∘ e.unitSphereEquiv) x =
      TauCeti.Manifold.laplaceBeltrami (𝓡 n) v (e.unitSphereEquiv x) := by
  have : FiniteDimensional ℝ E :=
    Module.finite_of_finrank_pos (by rw [Fact.out (p := finrank ℝ E = n + 1)]; omega)
  have : FiniteDimensional ℝ F :=
    Module.finite_of_finrank_pos (by rw [Fact.out (p := finrank ℝ F = n + 1)]; omega)
  have hΦ := (e.unitSphereRiemannianIsometry (n := n) (k := n)).isLocalRiemannianIsometry
  rw [LinearIsometryEquiv.coe_unitSphereRiemannianIsometry] at hΦ
  exact isLocalRiemannianIsometry_laplaceBeltrami_comp hΦ (hv (e.unitSphereEquiv x))

/-- **`O(n + 1)` Riemannian isometry equivariance of `gjmsOperator` on `Sⁿ`.** -/
theorem gjmsOperator_comp_unitSphereEquiv
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (m n : ℕ)
    [Fact (finrank ℝ E = n + 1)] [Fact (finrank ℝ F = n + 1)]
    (e : E ≃ₗᵢ[ℝ] F) {v : sphere (0 : F) 1 → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v) (x : sphere (0 : E) 1) :
    gjmsOperator m n (v ∘ e.unitSphereEquiv) x =
      gjmsOperator m n v (e.unitSphereEquiv x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    have hv_m : ContMDiff (𝓡 n) 𝓘(ℝ) 2 (gjmsOperator m n v) :=
      (contMDiff_infty_gjmsOperator hv).of_le (by simp)
    rw [gjmsOperator_succ, show gjmsOperator m n (v ∘ e.unitSphereEquiv) =
      (gjmsOperator m n v) ∘ e.unitSphereEquiv from funext ih, gjmsFactor_apply,
      laplaceBeltrami_comp_unitSphereEquiv e hv_m x]
    rfl

end ConstantsAndSymmetry

/-! ### Section 3: Spectral Action on Spherical Harmonics and Eigenvalue Properties -/

section SpectralProperties

local instance instFactFinrankEuclideanSphereSucc (n : ℕ) :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  TauCeti.finrank_euclideanSpace_fin_succ_fact n

/-- **Spherical harmonic eigenvalue theorem for `gjmsOperator`.** Every spherical harmonic
`Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (n + 1)) d` on `Sⁿ ⊂ ℝⁿ⁺¹` is an eigenfunction
of `gjmsOperator m n` with polynomial eigenvalue `gjmsPolyEigenvalue m n d`. -/
theorem gjmsOperator_of_mem_sphericalHarmonicSubmodule (m n d : ℕ)
    {Y : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (n + 1)) d)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    gjmsOperator m n (Y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) x =
      gjmsPolyEigenvalue m n d * Y x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have hfun : gjmsOperator m n (Y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) =
        gjmsPolyEigenvalue m n d • (Y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) :=
      funext ih
    have hY2 : ContMDiff (𝓡 n) 𝓘(ℝ) 2 (Y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) :=
      (MvPolynomial.contMDiff_of_mem_sphericalHarmonicSubmodule hY).of_le (by simp)
    rw [gjmsOperator_succ, hfun, gjmsFactor_apply,
      TauCeti.Manifold.laplaceBeltrami_smul (𝓡 n) (gjmsPolyEigenvalue m n d) hY2 x,
      MvPolynomial.laplaceBeltrami_of_mem_sphericalHarmonicSubmodule hY x,
      gjmsPolyEigenvalue_succ_left]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- **Agreement with the fractional Gamma-ratio multiplier in odd dimensions.** When `Odd n`,
`gjmsPolyEigenvalue m n d` equals `TauCeti.Sobolev.gjmsEigenvalue n (m : ℝ) d`. -/
theorem gjmsPolyEigenvalue_eq_gjmsEigenvalue (m : ℕ) {n : ℕ} (hodd : Odd n) (d : ℕ) :
    gjmsPolyEigenvalue m n d = TauCeti.Sobolev.gjmsEigenvalue n (m : ℝ) d := by
  have hn : 1 ≤ n := by obtain ⟨k, rfl⟩ := hodd; omega
  rw [TauCeti.Sobolev.gjmsEigenvalue_def]
  exact gamma_div_gamma_eq_linear_prod hn (fun j _ ↦ odd_shifted_ne_zero m hodd d j)

/-- In odd dimension `n`, `gjmsPolyEigenvalue m n d` never vanishes for any order `m` and degree
`d`. -/
theorem gjmsPolyEigenvalue_ne_zero (m : ℕ) {n : ℕ} (hodd : Odd n) (d : ℕ) :
    gjmsPolyEigenvalue m n d ≠ 0 := by
  rw [gjmsPolyEigenvalue_eq_linear_prod]
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ odd_shifted_ne_zero m hodd d j

/-- **Strict monotonicity of `|gjmsPolyEigenvalue m n d|` in `d` for `Odd n` and `1 ≤ m`.** -/
theorem abs_gjmsPolyEigenvalue_strictMono {m n : ℕ} (hodd : Odd n) (hm : 1 ≤ m) (d : ℕ) :
    |gjmsPolyEigenvalue m n d| < |gjmsPolyEigenvalue m n (d + 1)| := by
  rw [gjmsPolyEigenvalue_eq_linear_prod, gjmsPolyEigenvalue_eq_linear_prod,
    Finset.abs_prod, Finset.abs_prod]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
  conv_lhs => rw [Finset.prod_range_succ']
  conv_rhs => rw [Finset.prod_range_succ]
  simp only [Nat.cast_zero, add_zero]
  set P : ℝ := ∏ j ∈ Finset.range (2 * k + 1),
    |((d + 1 : ℕ) : ℝ) + (n : ℝ) / 2 - ((k + 1 : ℕ) : ℝ) + (j : ℝ)|
  have hmid : (∏ j ∈ Finset.range (2 * k + 1),
      |(d : ℝ) + (n : ℝ) / 2 - ((k + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ)|) = P :=
    Finset.prod_congr rfl fun j _ ↦ by congr 1; push_cast; ring
  have hmid_pos : 0 < P :=
    Finset.prod_pos fun j _ ↦ abs_pos.mpr (odd_shifted_ne_zero (k + 1) hodd (d + 1) j)
  rw [hmid]
  refine mul_lt_mul_of_pos_left ?_ hmid_pos
  have hlt : |(d : ℝ) + (n : ℝ) / 2 - ((k + 1 : ℕ) : ℝ)| <
      ((d + 1 : ℕ) : ℝ) + (n : ℝ) / 2 - ((k + 1 : ℕ) : ℝ) + ((2 * k + 1 : ℕ) : ℝ) := by
    rw [abs_lt]
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    obtain ⟨r, rfl⟩ := hodd
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    constructor <;> (push_cast; linarith)
  rwa [abs_of_pos (lt_of_le_of_lt (abs_nonneg _) hlt)]

/-- In the supercritical boundary regime `2m = n + 1`, `gjmsPolyEigenvalue m n d > 0` for all
degrees `d ≥ 1`. -/
theorem gjmsPolyEigenvalue_pos_of_two_mul_eq_succ {m n d : ℕ}
    (hmn : 2 * m = n + 1) (hd : 1 ≤ d) :
    0 < gjmsPolyEigenvalue m n d := by
  rw [gjmsPolyEigenvalue_eq_linear_prod]
  refine Finset.prod_pos fun j _ ↦ ?_
  have hmnR : (2 : ℝ) * (m : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hmn
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hjR : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  linarith

/-- In the supercritical boundary regime `2m = n + 1` with `1 ≤ m`, the constant-mode eigenvalue
`gjmsPolyEigenvalue m n 0` is strictly negative. -/
theorem gjmsPolyEigenvalue_zero_neg_of_two_mul_eq_succ {m n : ℕ}
    (hm : 1 ≤ m) (hmn : 2 * m = n + 1) :
    gjmsPolyEigenvalue m n 0 < 0 := by
  rw [gjmsPolyEigenvalue_eq_linear_prod]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Finset.prod_range_succ']
  simp only [Nat.cast_zero, zero_add, add_zero]
  have hmnR : (2 : ℝ) * ((k + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hmn
  have hfirst : (n : ℝ) / 2 - ((k + 1 : ℕ) : ℝ) = -(1 / 2 : ℝ) := by push_cast at hmnR ⊢; linarith
  have htail : 0 < ∏ j ∈ Finset.range (2 * k + 1),
      ((n : ℝ) / 2 - ((k + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ)) := by
    refine Finset.prod_pos fun j _ ↦ ?_
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    push_cast at hmnR ⊢; linarith
  set T : ℝ := ∏ j ∈ Finset.range (2 * k + 1),
      ((n : ℝ) / 2 - ((k + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ))
  change T * ((n : ℝ) / 2 - ((k + 1 : ℕ) : ℝ)) < 0
  rw [hfirst]; linarith

private lemma one_add_mul_pos (n d : ℕ) : 0 < 1 + (d : ℝ) * ((d : ℝ) + (n : ℝ) - 1) := by
  rcases d with _ | d'
  · simp
  · have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hd' : (0 : ℝ) ≤ d' := Nat.cast_nonneg d'
    push_cast; nlinarith

private lemma half_pow_mul_le_gjmsPolyEigenvalue_of_large (m n : ℕ) :
    let S : ℝ := ((m : ℝ) + (n : ℝ) / 2) * ((m : ℝ) + (n : ℝ) / 2 + 1) + 1
    let d₀ : ℕ := Nat.ceil (2 * S) + 2
    ∀ {d : ℕ}, d₀ ≤ d →
      ((1 / 2 : ℝ) * (1 + (d : ℝ) * ((d : ℝ) + (n : ℝ) - 1))) ^ m ≤ gjmsPolyEigenvalue m n d := by
  intro S d₀ d hd_ge
  have hd2 : (2 : ℝ) ≤ d := by
    exact_mod_cast le_trans (show 2 ≤ d₀ by dsimp [d₀]; omega) hd_ge
  have hdS : 2 * S ≤ (d : ℝ) := by
    have hceil : 2 * S ≤ (Nat.ceil (2 * S) : ℝ) := Nat.le_ceil (2 * S)
    have hd0_le : (Nat.ceil (2 * S) : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast le_trans (Nat.le_add_right _ 2) hd_ge
    linarith
  have hLam_ge : 2 * S ≤ (d : ℝ) * ((d : ℝ) + (n : ℝ) - 1) := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hS_pos : 1 ≤ S := by
    have : 0 ≤ ((m : ℝ) + (n : ℝ) / 2) * ((m : ℝ) + (n : ℝ) / 2 + 1) := by positivity
    dsimp [S]; linarith
  have hconst_prod :
      ((1 / 2 : ℝ) * (1 + (d : ℝ) * ((d : ℝ) + (n : ℝ) - 1))) ^ m =
        ∏ _i ∈ Finset.range m, ((1 / 2 : ℝ) * (1 + (d : ℝ) * ((d : ℝ) + (n : ℝ) - 1))) := by
    rw [Finset.prod_const, Finset.card_range]
  have hbase_nn : 0 ≤ (1 / 2 : ℝ) * (1 + (d : ℝ) * ((d : ℝ) + (n : ℝ) - 1)) := by linarith
  rw [gjmsPolyEigenvalue_def, hconst_prod]
  gcongr with i hi
  rw [Finset.mem_range] at hi
  have hiR : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast hi.le
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hshift_le : ((i : ℝ) + (n : ℝ) / 2) * ((i : ℝ) - (n : ℝ) / 2 + 1) ≤ S - 1 := by
    dsimp [S]; nlinarith
  linarith

/-- **Gårding-type polynomial lower bound for `gjmsPolyEigenvalue m n d`.** For any `m, n : ℕ`,
there exist constants `c₁ > 0` and `c₂ ≥ 0` such that
`c₁ * (1 + d * (d + n - 1)) ^ m - c₂ ≤ gjmsPolyEigenvalue m n d` for every degree `d : ℕ`. -/
theorem exists_lower_bound_gjmsPolyEigenvalue (m n : ℕ) :
    ∃ c₁ > 0, ∃ c₂ ≥ 0, ∀ d : ℕ,
      c₁ * (1 + (d : ℝ) * ((d : ℝ) + (n : ℝ) - 1)) ^ m - c₂ ≤ gjmsPolyEigenvalue m n d := by
  let S : ℝ := ((m : ℝ) + (n : ℝ) / 2) * ((m : ℝ) + (n : ℝ) / 2 + 1) + 1
  let d₀ : ℕ := Nat.ceil (2 * S) + 2
  let term : ℕ → ℝ := fun k ↦
    (1 / 2 : ℝ) ^ m * (1 + (k : ℝ) * ((k : ℝ) + (n : ℝ) - 1)) ^ m + |gjmsPolyEigenvalue m n k|
  let M : ℝ := ∑ k ∈ Finset.range d₀, term k
  have hterm_nn : ∀ k : ℕ, 0 ≤ term k := fun k ↦
    add_nonneg (mul_nonneg (by positivity) (pow_nonneg (one_add_mul_pos n k).le m)) (abs_nonneg _)
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun k _ ↦ hterm_nn k
  refine ⟨(1 / 2 : ℝ) ^ m, by positivity, M, hM_nn, fun d ↦ ?_⟩
  by_cases hd : d < d₀
  · have hle_M : term d ≤ M :=
      Finset.single_le_sum (fun k _ ↦ hterm_nn k) (Finset.mem_range.mpr hd)
    have hneg := neg_abs_le (gjmsPolyEigenvalue m n d)
    dsimp [term] at hle_M
    linarith
  · have hprod := half_pow_mul_le_gjmsPolyEigenvalue_of_large m n (Nat.le_of_not_lt hd)
    rw [mul_pow] at hprod
    linarith

/-- **Uniform elliptic upper bound on `|gjmsPolyEigenvalue m n d|⁻¹` in odd dimensions.**
For `Odd n`, there exists `C > 0` with
`(1 + d * (d + n - 1)) ^ m ≤ C * |gjmsPolyEigenvalue m n d|` for every `d : ℕ`. -/
theorem exists_upper_bound_inv_abs_gjmsPolyEigenvalue (m : ℕ) {n : ℕ} (hodd : Odd n) :
    ∃ C > 0, ∀ d : ℕ,
      (1 + (d : ℝ) * ((d : ℝ) + (n : ℝ) - 1)) ^ m ≤ C * |gjmsPolyEigenvalue m n d| := by
  let S : ℝ := ((m : ℝ) + (n : ℝ) / 2) * ((m : ℝ) + (n : ℝ) / 2 + 1) + 1
  let d₀ : ℕ := Nat.ceil (2 * S) + 2
  let rterm : ℕ → ℝ := fun k ↦
    (1 + (k : ℝ) * ((k : ℝ) + (n : ℝ) - 1)) ^ m / |gjmsPolyEigenvalue m n k|
  let C₀ : ℝ := (2 : ℝ) ^ m + ∑ k ∈ Finset.range d₀, rterm k
  have hrterm_nn : ∀ k : ℕ, 0 ≤ rterm k := fun k ↦
    div_nonneg (pow_nonneg (one_add_mul_pos n k).le m) (abs_nonneg _)
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range d₀, rterm k := Finset.sum_nonneg fun k _ ↦ hrterm_nn k
  refine ⟨C₀, add_pos_of_pos_of_nonneg (by positivity) hsum_nn, fun d ↦ ?_⟩
  have hpos_abs : 0 < |gjmsPolyEigenvalue m n d| :=
    abs_pos.mpr (gjmsPolyEigenvalue_ne_zero m hodd d)
  by_cases hd : d < d₀
  · have hterm : rterm d ≤ ∑ k ∈ Finset.range d₀, rterm k :=
      Finset.single_le_sum (fun k _ ↦ hrterm_nn k) (Finset.mem_range.mpr hd)
    have h2m : 0 ≤ (2 : ℝ) ^ m := by positivity
    exact (div_le_iff₀ hpos_abs).mp (by dsimp [C₀]; linarith)
  · have hprod := half_pow_mul_le_gjmsPolyEigenvalue_of_large m n (Nat.le_of_not_lt hd)
    have h2m_le : (2 : ℝ) ^ m ≤ C₀ := by dsimp [C₀]; linarith
    calc (1 + (d : ℝ) * ((d : ℝ) + (n : ℝ) - 1)) ^ m
        = (2 : ℝ) ^ m * ((1 / 2 : ℝ) * (1 + (d : ℝ) * ((d : ℝ) + (n : ℝ) - 1))) ^ m := by
          rw [mul_pow, ← mul_assoc, ← mul_pow]; norm_num
      _ ≤ (2 : ℝ) ^ m * |gjmsPolyEigenvalue m n d| :=
          mul_le_mul_of_nonneg_left (hprod.trans (le_abs_self _)) (by positivity)
      _ ≤ C₀ * |gjmsPolyEigenvalue m n d| :=
          mul_le_mul_of_nonneg_right h2m_le (abs_nonneg _)

end SpectralProperties

/-! ### Section 4: Stereographic Conformal Intertwining Identity -/

section StereographicIntertwining

/-- **Stereographic Laplace–Beltrami formula.** For any pole `z ∈ Sⁿ`, any `C²` function
`v : Sⁿ → ℝ`, and `w(x) = v(Φ_z(x))` with conformal factor `Ω(x) = 2 / (1 + ‖x‖²)`,
`Δ_{Sⁿ} v (Φ_z(x)) = Ω(x)⁻² Δw(x) - (n - 2) Ω(x)⁻¹ ⟪x, ∇w(x)⟫`. -/
theorem laplaceBeltrami_comp_equatorialStereoInv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    [Fact (finrank ℝ E = n + 1)] (z : sphere (0 : E) 1) {v : sphere (0 : E) 1 → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) 2 v) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.Manifold.laplaceBeltrami (𝓡 n) v (TauCeti.equatorialStereoInv n z x) =
      (PaperLib.stereoConformalFactor x)⁻¹ ^ 2 *
          Δ (fun y ↦ v (TauCeti.equatorialStereoInv n z y)) x -
        ((n : ℝ) - 2) * (PaperLib.stereoConformalFactor x)⁻¹ *
          ⟪x, ∇ (fun y ↦ v (TauCeti.equatorialStereoInv n z y)) x⟫_ℝ := by
  have : FiniteDimensional ℝ E :=
    Module.finite_of_finrank_pos (by rw [Fact.out (p := finrank ℝ E = n + 1)]; omega)
  let M := EuclideanSpace ℝ (Fin n)
  let g₀ : ContMDiffRiemannianMetric 𝓘(ℝ, M) ∞ M (fun y : M ↦ TangentSpace 𝓘(ℝ, M) y) :=
    Bundle.ContMDiffRiemannianMetric.ofLE (riemannianMetricVectorSpace M) le_top
  let f : M → ℝ := fun y ↦ PaperLib.stereoConformalFactor y ^ 2
  have hf_cd : ContDiff ℝ ∞ f := PaperLib.contDiff_stereoConformalFactor.pow 2
  have hf_cmd : ContMDiff 𝓘(ℝ, M) 𝓘(ℝ) ∞ f := hf_cd.contMDiff
  have hf_pos : ∀ y : M, 0 < f y := fun y ↦ sq_pos_of_pos (PaperLib.stereoConformalFactor_pos y)
  let g_conf := g₀.rescale f hf_cmd hf_pos
  let Φ : TauCeti.WithMetric g_conf → sphere (0 : E) 1 :=
    TauCeti.equatorialStereoInv n z ∘ TauCeti.WithMetric.ofWithMetric
  have hmfd : ∀ (p : TauCeti.WithMetric g_conf) (c : TangentSpace 𝓘(ℝ, M) p),
      mfderiv 𝓘(ℝ, M) (𝓡 n) Φ p c =
        mfderiv (𝓡 n) (𝓡 n) (TauCeti.equatorialStereoInv n z) p.ofWithMetric
          (mfderiv 𝓘(ℝ, M) 𝓘(ℝ, M) TauCeti.WithMetric.ofWithMetric p c) := fun p c ↦
    DFunLike.congr_fun (TauCeti.WithMetric.mfderiv_comp_ofWithMetric
      (I := 𝓘(ℝ, M)) (I' := 𝓡 n) (TauCeti.equatorialStereoInv n z) p) c
  have hΦ_iso : TauCeti.IsLocalRiemannianIsometry 𝓘(ℝ, M) (𝓡 n) Φ := by
    have hiso_inner : ∀ (p : TauCeti.WithMetric g_conf) (a b : TangentSpace 𝓘(ℝ, M) p),
        ⟪mfderiv 𝓘(ℝ, M) (𝓡 n) Φ p a, mfderiv 𝓘(ℝ, M) (𝓡 n) Φ p b⟫_ℝ = ⟪a, b⟫_ℝ := by
      intro p a b
      rw [hmfd p a, hmfd p b,
        TauCeti.inner_mfderiv_equatorialStereoInv n z p.ofWithMetric
          (mfderiv 𝓘(ℝ, M) 𝓘(ℝ, M) TauCeti.WithMetric.ofWithMetric p a)
          (mfderiv 𝓘(ℝ, M) 𝓘(ℝ, M) TauCeti.WithMetric.ofWithMetric p b),
        ← PaperLib.stereoConformalFactor_def, TauCeti.WithMetric.inner_rescale]
      change f p.ofWithMetric * _ = f p.ofWithMetric * _
      congr 1
      rw [Bundle.ContMDiffRiemannianMetric.ofLE_inner]; rfl
    refine ⟨((TauCeti.contMDiff_equatorialStereoInv n z).of_le le_top).comp
      TauCeti.WithMetric.contMDiff_ofWithMetric, ?_, hiso_inner⟩
    intro p
    have hlin_inj : Function.Injective (mfderiv 𝓘(ℝ, M) (𝓡 n) Φ p).toLinearMap := by
      intro a b hab
      have hdiff : mfderiv 𝓘(ℝ, M) (𝓡 n) Φ p (a - b) = 0 := by
        rw [map_sub]; exact sub_eq_zero.mpr hab
      have h0 : ⟪a - b, a - b⟫_ℝ = 0 := by
        rw [← hiso_inner p (a - b) (a - b), hdiff, inner_zero_left]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
    have hdim_eq : finrank ℝ (TangentSpace 𝓘(ℝ, M) p) = finrank ℝ (TangentSpace (𝓡 n) (Φ p)) := by
      rw [TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace]
    have hbij : Function.Bijective (mfderiv 𝓘(ℝ, M) (𝓡 n) Φ p).toLinearMap :=
      ⟨hlin_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hlin_inj⟩
    exact ⟨(LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv, rfl⟩
  let w : M → ℝ := fun y ↦ v (TauCeti.equatorialStereoInv n z y)
  have hw_cmd : ContMDiff 𝓘(ℝ, M) 𝓘(ℝ) 2 w :=
    hv.comp ((TauCeti.contMDiff_equatorialStereoInv n z).of_le (by simp))
  have hw_cd : ContDiff ℝ 2 w := contMDiff_iff_contDiff.mp hw_cmd
  have hiso_lap : TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, M) (v ∘ Φ)
      (TauCeti.WithMetric.toWithMetric g_conf x) =
      TauCeti.Manifold.laplaceBeltrami (𝓡 n) v (TauCeti.equatorialStereoInv n z x) :=
    isLocalRiemannianIsometry_laplaceBeltrami_comp hΦ_iso (hv _)
  have hcomp_eq : v ∘ Φ = w ∘ TauCeti.WithMetric.ofWithMetric := rfl
  have hresc := g₀.laplaceBeltrami_rescale (by simp : (1 : ℕ∞ω) ≤ ∞) hf_cmd hf_pos (hw_cmd x)
  have hwith_resc : TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, M) (w ∘ TauCeti.WithMetric.ofWithMetric)
      (TauCeti.WithMetric.toWithMetric g_conf x) =
      (f x)⁻¹ * (Δ w x + ((finrank ℝ M : ℝ) - 2) / (2 * f x) * ⟪∇ f x, ∇ w x⟫_ℝ) := by
    have hwith : TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, M) (w ∘ TauCeti.WithMetric.ofWithMetric)
        (TauCeti.WithMetric.toWithMetric g_conf x) =
        (let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, M) y) :=
            ⟨g_conf.toRiemannianMetric⟩;
          let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, M) 1 M (fun y : M ↦ TangentSpace 𝓘(ℝ, M) y) :=
            IsContMDiffRiemannianBundle.of_le (by simp : (1 : ℕ∞ω) ≤ ∞);
          TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, M) w x) := by
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, M) y) := ⟨g_conf.toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, M) 1 M (fun y : M ↦ TangentSpace 𝓘(ℝ, M) y) :=
        IsContMDiffRiemannianBundle.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
      have hiso_id : TauCeti.IsLocalRiemannianIsometry 𝓘(ℝ, M) 𝓘(ℝ, M)
          (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g_conf → M) := by
        refine ⟨TauCeti.WithMetric.contMDiff_ofWithMetric, ?_, ?_⟩
        · intro y; rw [TauCeti.WithMetric.mfderiv_ofWithMetric]
          exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
        · intro y a b; exact (TauCeti.WithMetric.inner_def y a b).symm
      exact isLocalRiemannianIsometry_laplaceBeltrami_comp hiso_id (hw_cmd x)
    rw [hwith]
    dsimp only [g_conf]
    rw [hresc]
    have hrb :
        (⟨g₀.toRiemannianMetric⟩ :
          RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, M) y)) =
          instRiemannianBundleTangentSpaceRealModelWithCornersSelf :=
      congrArg RiemannianBundle.mk
        (Bundle.ContMDiffRiemannianMetric.toRiemannianMetric_ofLE _ _)
    have hcongr (r₁ r₂ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, M) y))
        (i₁ : let _ := r₁;
          IsContMDiffRiemannianBundle 𝓘(ℝ, M) 1 M (fun y : M ↦ TangentSpace 𝓘(ℝ, M) y))
        (i₂ : let _ := r₂;
          IsContMDiffRiemannianBundle 𝓘(ℝ, M) 1 M (fun y : M ↦ TangentSpace 𝓘(ℝ, M) y))
        (hr : r₁ = r₂) :
        (let _ := r₁; let _ := i₁
          (f x)⁻¹ * (TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, M) w x +
            ((finrank ℝ M : ℝ) - 2) / (2 * f x) *
              ⟪TauCeti.Manifold.mgradient 𝓘(ℝ, M) f x,
                TauCeti.Manifold.mgradient 𝓘(ℝ, M) w x⟫_ℝ)) =
        (let _ := r₂; let _ := i₂
          (f x)⁻¹ * (TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, M) w x +
            ((finrank ℝ M : ℝ) - 2) / (2 * f x) *
              ⟪TauCeti.Manifold.mgradient 𝓘(ℝ, M) f x,
                TauCeti.Manifold.mgradient 𝓘(ℝ, M) w x⟫_ℝ)) := by
      subst hr; rfl
    rw [hcongr _ instRiemannianBundleTangentSpaceRealModelWithCornersSelf _
      (IsContMDiffRiemannianBundle.of_le (by simp : (1 : ℕ∞ω) ≤ ω)) hrb]
    dsimp only
    have hlap0 : TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, M) w x = Δ w x :=
      TauCeti.Manifold.laplaceBeltrami_eq_laplacian hw_cd x
    have hgrad_f := TauCeti.Manifold.mgradient_eq_gradient f x
    have hgrad_w := TauCeti.Manifold.mgradient_eq_gradient w x
    dsimp only at hgrad_f hgrad_w
    rw [hlap0, hgrad_f, hgrad_w]
    congr 2
  rw [← hiso_lap, hcomp_eq, hwith_resc, finrank_euclideanSpace_fin]
  have hf_grad : ∇ f x = (-(2 * PaperLib.stereoConformalFactor x ^ 3)) • x := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * PaperLib.stereoConformalFactor x)
        (PaperLib.stereoConformalFactor x) := by
      simpa using hasDerivAt_pow 2 (PaperLib.stereoConformalFactor x)
    have hf_fderiv : HasFDerivAt f
        ((2 * PaperLib.stereoConformalFactor x) •
          ((-(4 / (1 + ‖x‖ ^ 2) ^ 2)) • innerSL ℝ x)) x :=
      hsq.comp_hasFDerivAt x (PaperLib.hasFDerivAt_stereoConformalFactor x)
    apply ext_inner_right ℝ; intro u
    rw [inner_gradient_left, hf_fderiv.fderiv]
    simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left,
      PaperLib.stereoConformalFactor_def, smul_eq_mul]
    have : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
    field_simp; ring
  rw [hf_grad, real_inner_smul_left]
  dsimp only [f]
  have hΩ_ne : PaperLib.stereoConformalFactor x ≠ 0 := (PaperLib.stereoConformalFactor_pos x).ne'
  field_simp [hΩ_ne]
  ring

/-- **Euclidean radial-Euler Laplacian commutator.** For any smooth scalar function `h : E → ℝ` on
a finite-dimensional real inner product space `E`,
`Δ (fun x ↦ ⟪x, ∇ h x⟫) y = ⟪y, ∇ (Δ h) y⟫ + 2 * Δ h y`. -/
theorem laplacian_euler {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {h : E → ℝ} (hh : ContDiff ℝ ∞ h) (y : E) :
    Δ (fun x ↦ ⟪x, ∇ h x⟫_ℝ) y = ⟪y, ∇ (Δ h) y⟫_ℝ + 2 * Δ h y := by
  let b := stdOrthonormalBasis ℝ E
  have hh_2 : ContDiff ℝ 2 h := hh.of_le (by simp)
  let φ : Fin (finrank ℝ E) → E → ℝ := fun i x ↦ ⟪b i, x⟫_ℝ
  let ψ : Fin (finrank ℝ E) → E → ℝ := fun i x ↦ ⟪b i, ∇ h x⟫_ℝ
  have hcoord : ∀ x : E, ⟪x, ∇ h x⟫_ℝ = ∑ i, ⟪b i, x⟫_ℝ * ⟪b i, ∇ h x⟫_ℝ := fun x ↦ by
    have hlin : ∀ z : E, ⟪x, z⟫_ℝ = ∑ i, ⟪b i, x⟫_ℝ * ⟪b i, z⟫_ℝ := fun z ↦ by
      conv_lhs => rw [← b.sum_repr x]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left, OrthonormalBasis.repr_apply_apply, real_inner_comm x (b i)]
    exact hlin (∇ h x)
  have hcoord_eq : (fun x ↦ ⟪x, ∇ h x⟫_ℝ) = fun x ↦ ∑ i, φ i x * ψ i x := funext hcoord
  have hφ_cd : ∀ i, ContDiff ℝ ∞ (φ i) := fun i ↦ (innerSL ℝ (b i)).contDiff
  have hψ_cd : ∀ i, ContDiff ℝ ∞ (ψ i) := fun i ↦
    (innerSL ℝ (b i)).contDiff.comp (hh.gradient_right (by simp))
  have hsum_lap : Δ (fun x ↦ ∑ i, φ i x * ψ i x) y = ∑ i, Δ (fun x ↦ φ i x * ψ i x) y := by
    have hmul_cd : ∀ i, ContDiff ℝ 2 (fun x ↦ φ i x * ψ i x) := fun i ↦
      ((hφ_cd i).mul (hψ_cd i)).of_le (by simp)
    have : ∀ s : Finset (Fin (finrank ℝ E)),
        Δ (fun x ↦ ∑ i ∈ s, φ i x * ψ i x) y = ∑ i ∈ s, Δ (fun x ↦ φ i x * ψ i x) y := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact congrFun (laplacian_const (E := E) (c := (0 : ℝ))) y
      | insert a s ha ih =>
        have hfn : (fun x ↦ ∑ i ∈ insert a s, φ i x * ψ i x) =
            (fun x ↦ φ a x * ψ a x) + (fun x ↦ ∑ i ∈ s, φ i x * ψ i x) := by
          ext x; exact Finset.sum_insert ha
        rw [hfn, Finset.sum_insert ha, ContDiffAt.laplacian_add (hmul_cd a).contDiffAt
          (ContDiff.sum fun j _ ↦ hmul_cd j).contDiffAt, ih]
    exact this Finset.univ
  change Δ (fun x ↦ ⟪x, ∇ h x⟫_ℝ) y = _
  rw [hcoord_eq, hsum_lap]
  have hφ_grad : ∀ i x, ∇ (φ i) x = b i := fun i x ↦ by
    apply ext_inner_right ℝ; intro u
    have hf : HasFDerivAt (φ i) (innerSL ℝ (b i)) x := (innerSL ℝ (b i)).hasFDerivAt
    rw [inner_gradient_left, hf.fderiv, innerSL_apply_apply]
  have hφ_lap : ∀ i x, Δ (φ i) x = 0 := fun i x ↦ by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
      (((hφ_cd i).of_le (by simp) : ContDiff ℝ 2 (φ i)).contDiffAt.fderiv_right
        (m := 1) (by norm_num) |>.differentiableAt one_ne_zero)]
    have hconst : ∀ j, (fun z ↦ fderiv ℝ (φ i) z (b j)) = fun _ ↦ ⟪b i, b j⟫_ℝ := fun j ↦ by
      ext z; rw [← inner_gradient_left, hφ_grad]
    simp_rw [hconst, fderiv_const_apply, zero_apply, Finset.sum_const_zero]
  have hψ_lap : ∀ i, Δ (ψ i) y = ⟪b i, ∇ (Δ h) y⟫_ℝ := fun i ↦ by
    have hΔ_sum : ∀ z, Δ h z = ∑ j, fderiv ℝ (ψ j) z (b j) := fun z ↦ by
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
        ((hh_2.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have heq : (fun w ↦ fderiv ℝ h w (b j)) = ψ j := by
        ext w; dsimp [ψ]; rw [real_inner_comm, inner_gradient_left]
      rw [heq]
    have hψ_symm : ∀ j z, fderiv ℝ (ψ i) z (b j) = fderiv ℝ (ψ j) z (b i) := fun j z ↦ by
      have hH := TauCeti.isSymmetric_of_hasFDerivAt_gradient
        (Filter.Eventually.of_forall fun w ↦ hh.differentiable (by simp) w)
        ((hh.gradient_right (m := 1) (by simp)).differentiable one_ne_zero z).hasFDerivAt
      have hL : ∀ k u, fderiv ℝ (ψ k) z u = ⟪b k, fderiv ℝ (∇ h) z u⟫_ℝ := fun k u ↦ by
        have hd : HasFDerivAt (ψ k) ((innerSL ℝ (b k)).comp (fderiv ℝ (∇ h) z)) z :=
          (innerSL ℝ (b k)).hasFDerivAt.comp z
            ((hh.gradient_right (m := 1) (by simp)).differentiable one_ne_zero z).hasFDerivAt
        rw [hd.fderiv, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      rw [hL i (b j), hL j (b i), real_inner_comm (fderiv ℝ (∇ h) z (b j)) (b i)]
      exact hH (b j) (b i)
    have hΔ_fderiv : fderiv ℝ (Δ h) y (b i) =
        ∑ j, fderiv ℝ (fun z ↦ fderiv ℝ (ψ j) z (b j)) y (b i) := by
      have hfn : Δ h = ∑ j, fun z ↦ fderiv ℝ (ψ j) z (b j) := by
        ext z; rw [Finset.sum_apply, hΔ_sum z]
      have hdiff_j : ∀ j, DifferentiableAt ℝ (fun z ↦ fderiv ℝ (ψ j) z (b j)) y := fun j ↦ by
        have hcd : ContDiff ℝ ∞ (fun z ↦ fderiv ℝ (ψ j) z (b j)) :=
          ((ContinuousLinearMap.apply ℝ ℝ (b j)).contDiff).comp ((hψ_cd j).fderiv_right (by simp))
        exact hcd.differentiable (by simp) y
      rw [hfn, fderiv_sum (fun j _ ↦ hdiff_j j)]
      simp only [FunLike.coe_sum, Finset.sum_apply]
    have hschwarz : ∀ j,
        fderiv ℝ (fun z ↦ fderiv ℝ (ψ j) z (b j)) y (b i) =
          fderiv ℝ (fun z ↦ fderiv ℝ (ψ i) z (b j)) y (b j) := fun j ↦ by
      have hψ2 : ContDiffAt ℝ 2 (ψ j) y :=
        ((hψ_cd j).of_le (by simp) : ContDiff ℝ 2 (ψ j)).contDiffAt
      have hsymm_j : (fderiv ℝ (fderiv ℝ (ψ j)) y) (b i) (b j) =
          (fderiv ℝ (fderiv ℝ (ψ j)) y) (b j) (b i) :=
        hψ2.isSymmSndFDerivAt (by simp) (b i) (b j)
      have happ : ∀ (g : E → ℝ) (hg : ContDiff ℝ ∞ g) (u w : E),
          fderiv ℝ (fun z ↦ fderiv ℝ g z w) y u = fderiv ℝ (fderiv ℝ g) y u w := fun g hg u w ↦ by
        have hd : HasFDerivAt (fun z ↦ fderiv ℝ g z w)
            ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ g) y)) y :=
          (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp y
            ((hg.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero y).hasFDerivAt
        rw [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
      have hswap_fn : (fun z ↦ fderiv ℝ (ψ j) z (b i)) = (fun z ↦ fderiv ℝ (ψ i) z (b j)) :=
        funext fun z ↦ (hψ_symm j z).symm
      rw [happ (ψ j) (hψ_cd j) (b i) (b j), hsymm_j, ← happ (ψ j) (hψ_cd j) (b j) (b i), hswap_fn]
    rw [real_inner_comm, inner_gradient_left, hΔ_fderiv]
    simp_rw [hschwarz]
    exact TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
      (((hψ_cd i).of_le (by simp) : ContDiff ℝ 2 (ψ i)).contDiffAt.fderiv_right
        (m := 1) (by norm_num) |>.differentiableAt one_ne_zero)
  have hterm : ∀ i, Δ (fun x ↦ φ i x * ψ i x) y =
      φ i y * ⟪b i, ∇ (Δ h) y⟫_ℝ + 2 * fderiv ℝ (ψ i) y (b i) := fun i ↦ by
    rw [ContDiffAt.laplacian_fun_mul
      (((hφ_cd i).of_le (by simp) : ContDiff ℝ 2 (φ i)).contDiffAt)
      (((hψ_cd i).of_le (by simp) : ContDiff ℝ 2 (ψ i)).contDiffAt),
      hφ_lap i y, mul_zero, add_zero, hψ_lap i, hφ_grad i y, real_inner_comm (∇ (ψ i) y) (b i),
      inner_gradient_left]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ i, φ i y * ⟪b i, ∇ (Δ h) y⟫_ℝ = ⟪y, ∇ (Δ h) y⟫_ℝ := by
    have hlin : ∀ z : E, ∑ i, φ i y * ⟪b i, z⟫_ℝ = ⟪y, z⟫_ℝ := fun z ↦ by
      dsimp [φ]
      conv_rhs => rw [← b.sum_repr y]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left, OrthonormalBasis.repr_apply_apply, real_inner_comm y (b i)]
    exact hlin (∇ (Δ h) y)
  have h2 : ∑ i, fderiv ℝ (ψ i) y (b i) = Δ h y := by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
      ((hh_2.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heq : ψ i = fun z ↦ fderiv ℝ h z (b i) := by
      ext z; dsimp [ψ]; rw [real_inner_comm, inner_gradient_left]
    rw [heq]
  rw [h1, h2]

private theorem gradient_inv_conformalFactor {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖x‖ ^ 2) / 2) y = y := by
  have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖x‖ ^ 2) / 2) =
      fun x ↦ (1 : ℝ) / 2 * ‖x‖ ^ 2 + (1 / 2 : ℝ) := by
    ext x; ring
  rw [heq, TauCeti.gradient_mul_norm_sq_add 1 (1 / 2) y, one_smul]

private theorem laplacian_inv_conformalFactor {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    InnerProductSpace.iteratedLaplacian 1
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖x‖ ^ 2) / 2) y = (n : ℝ) := by
  rw [InnerProductSpace.iteratedLaplacian_one]
  let f₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ 1 / 2
  let f₁ : EuclideanSpace ℝ (Fin n) → ℝ := (1 / 2 : ℝ) • fun x ↦ ‖x‖ ^ 2
  have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖x‖ ^ 2) / 2) = f₀ + f₁ := by
    ext x; simp [f₀, f₁, smul_eq_mul]; ring
  rw [heq, ContDiffAt.laplacian_add (f₁ := f₀) (f₂ := f₁) contDiffAt_const
    (((contDiff_norm_sq ℝ (n := 2)).const_smul (1 / 2 : ℝ)).contDiffAt),
    show f₀ = fun _ ↦ (1 / 2 : ℝ) from rfl, laplacian_const, Pi.zero_apply, zero_add,
    show f₁ = (1 / 2 : ℝ) • fun x ↦ ‖x‖ ^ 2 from rfl,
    laplacian_smul (1 / 2 : ℝ) (contDiff_norm_sq ℝ).contDiffAt, TauCeti.laplacian_norm_sq,
    finrank_euclideanSpace_fin, smul_eq_mul]
  ring

private lemma contDiff_infty_iteratedLaplacian {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (k : ℕ) {h : F → ℝ}
    (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (InnerProductSpace.iteratedLaplacian k h) := by
  refine hh.iteratedLaplacian ?_
  have heq : (∞ : WithTop ℕ∞) + ((2 * k : ℕ) : WithTop ℕ∞) = (∞ : WithTop ℕ∞) := by
    change ((⊤ : ℕ∞) : WithTop ℕ∞) + (((2 * k : ℕ) : ℕ∞) : WithTop ℕ∞) = ((⊤ : ℕ∞) : WithTop ℕ∞)
    rw [← WithTop.coe_add, top_add]
  exact heq.le

/-- **Euclidean iterated Laplacian commutator with `(1 + ‖x‖²) / 2`.** For any smooth function
`h : ℝⁿ → ℝ` and every `k : ℕ`, `Δ^{k + 1} (((1 + ‖x‖²) / 2) h)(y)` equals
`((1 + ‖y‖²) / 2) Δ^{k + 1} h(y) + (k + 1) (2 ⟪y, ∇(Δ^k h)(y)⟫ + (n + 2k) Δ^k h(y))`. -/
theorem iteratedLaplacian_mul_inv_conformalFactor {n : ℕ} (k : ℕ)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ContDiff ℝ ∞ h) (y : EuclideanSpace ℝ (Fin n)) :
    InnerProductSpace.iteratedLaplacian (k + 1)
        (fun x ↦ ((1 + ‖x‖ ^ 2) / 2) * h x) y =
      ((1 + ‖y‖ ^ 2) / 2) * InnerProductSpace.iteratedLaplacian (k + 1) h y +
        ((k + 1 : ℕ) : ℝ) *
          (2 * ⟪y, ∇ (InnerProductSpace.iteratedLaplacian k h) y⟫_ℝ +
            ((n : ℝ) + 2 * (k : ℝ)) * InnerProductSpace.iteratedLaplacian k h y) := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (1 + ‖x‖ ^ 2) / 2
  have hg_cd : ContDiff ℝ ∞ g := (contDiff_const.add (contDiff_norm_sq ℝ)).div_const 2
  have hbase : ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ ∞ φ →
      ∀ z : EuclideanSpace ℝ (Fin n),
        Δ (fun x ↦ g x * φ x) z = g z * Δ φ z + 2 * ⟪z, ∇ φ z⟫_ℝ + (n : ℝ) * φ z := by
    intro φ hφ z
    rw [ContDiffAt.laplacian_fun_mul ((hg_cd.of_le (by simp) : ContDiff ℝ 2 g).contDiffAt)
      ((hφ.of_le (by simp) : ContDiff ℝ 2 φ).contDiffAt),
      gradient_inv_conformalFactor z, ← InnerProductSpace.iteratedLaplacian_one g,
      laplacian_inv_conformalFactor z]
    ring
  induction k generalizing y with
  | zero =>
    simp only [InnerProductSpace.iteratedLaplacian_zero, InnerProductSpace.iteratedLaplacian_one,
      Nat.zero_add, Nat.cast_one, Nat.cast_zero, mul_zero, add_zero, one_mul]
    rw [hbase h hh y]; ring
  | succ k ih =>
    have hfun : InnerProductSpace.iteratedLaplacian (k + 1) (fun x ↦ g x * h x) =
        fun z ↦ g z * InnerProductSpace.iteratedLaplacian (k + 1) h z +
          ((k + 1 : ℕ) : ℝ) *
            (2 * ⟪z, ∇ (InnerProductSpace.iteratedLaplacian k h) z⟫_ℝ +
              ((n : ℝ) + 2 * (k : ℝ)) * InnerProductSpace.iteratedLaplacian k h z) := funext ih
    have hk_cd : ContDiff ℝ ∞ (InnerProductSpace.iteratedLaplacian k h) :=
      contDiff_infty_iteratedLaplacian k hh
    have hk1_cd : ContDiff ℝ ∞ (InnerProductSpace.iteratedLaplacian (k + 1) h) :=
      contDiff_infty_iteratedLaplacian (k + 1) hh
    set c₁ : ℝ := 2 * ((k + 1 : ℕ) : ℝ)
    set c₂ : ℝ := ((k + 1 : ℕ) : ℝ) * ((n : ℝ) + 2 * (k : ℝ))
    let A : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun z ↦ g z * InnerProductSpace.iteratedLaplacian (k + 1) h z
    let E_eu : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun z ↦ ⟪z, ∇ (InnerProductSpace.iteratedLaplacian k h) z⟫_ℝ
    have hA_cd : ContDiff ℝ 2 A := (hg_cd.mul hk1_cd).of_le (by simp)
    have hE_cd : ContDiff ℝ 2 E_eu :=
      (contDiff_id.inner ℝ (hk_cd.gradient_right (m := ∞) (by simp))).of_le (by simp)
    have hB1_cd : ContDiff ℝ 2 (c₁ • E_eu) := contDiff_const.smul hE_cd
    have hB2_cd : ContDiff ℝ 2 (c₂ • InnerProductSpace.iteratedLaplacian k h) :=
      contDiff_const.smul (hk_cd.of_le (by simp))
    have hB_cd : ContDiff ℝ 2 (c₁ • E_eu + c₂ • InnerProductSpace.iteratedLaplacian k h) :=
      hB1_cd.add hB2_cd
    have hsplit : (fun z ↦ g z * InnerProductSpace.iteratedLaplacian (k + 1) h z +
          ((k + 1 : ℕ) : ℝ) *
            (2 * ⟪z, ∇ (InnerProductSpace.iteratedLaplacian k h) z⟫_ℝ +
              ((n : ℝ) + 2 * (k : ℝ)) * InnerProductSpace.iteratedLaplacian k h z)) =
        A + (c₁ • E_eu + c₂ • InnerProductSpace.iteratedLaplacian k h) := by
      ext z; simp only [A, E_eu, c₁, c₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    change InnerProductSpace.iteratedLaplacian ((k + 1) + 1) (fun x ↦ g x * h x) y = _
    rw [InnerProductSpace.iteratedLaplacian_succ (k + 1), hfun, hsplit,
      ContDiffAt.laplacian_add (f₁ := A)
        (f₂ := c₁ • E_eu + c₂ • InnerProductSpace.iteratedLaplacian k h)
        hA_cd.contDiffAt hB_cd.contDiffAt,
      ContDiffAt.laplacian_add (f₁ := c₁ • E_eu)
        (f₂ := c₂ • InnerProductSpace.iteratedLaplacian k h)
        hB1_cd.contDiffAt hB2_cd.contDiffAt,
      laplacian_smul c₁ hE_cd.contDiffAt,
      laplacian_smul c₂ (hk_cd.of_le (by simp) : ContDiff ℝ 2 _).contDiffAt,
      show A = fun z ↦ g z * InnerProductSpace.iteratedLaplacian (k + 1) h z from rfl,
      hbase _ hk1_cd y,
      show E_eu = fun z ↦ ⟪z, ∇ (InnerProductSpace.iteratedLaplacian k h) z⟫_ℝ from rfl,
      laplacian_euler hk_cd y,
      ← InnerProductSpace.iteratedLaplacian_succ k,
      ← InnerProductSpace.iteratedLaplacian_succ (k + 1)]
    simp only [g, c₁, c₂, smul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring

private theorem hasFDerivAt_inv_conformalFactor {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖y‖ ^ 2) / 2) (innerSL ℝ x) x := by
  have hg_cd : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖y‖ ^ 2) / 2) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).div_const 2
  have hdiff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖y‖ ^ 2) / 2) x :=
    hg_cd.differentiable (by simp) x
  have heq : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖y‖ ^ 2) / 2) x = innerSL ℝ x := by
    ext u
    rw [innerSL_apply_apply, ← inner_gradient_left, gradient_inv_conformalFactor x]
  exact heq ▸ hdiff.hasFDerivAt

private theorem gradient_inv_conformalFactor_rpow {n : ℕ} (a : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ (((1 + ‖y‖ ^ 2) / 2 : ℝ) ^ a)) x =
      (a * ((1 + ‖x‖ ^ 2) / 2) ^ (a - 1)) • x := by
  have hg_pos : 0 < (1 + ‖x‖ ^ 2) / 2 := by positivity
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (((1 + ‖y‖ ^ 2) / 2 : ℝ) ^ a))
      ((a * ((1 + ‖x‖ ^ 2) / 2) ^ (a - 1)) • innerSL ℝ x) x := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_rpow_const (p := a) (Or.inl hg_pos.ne')).comp_hasFDerivAt x
        (hasFDerivAt_inv_conformalFactor x)
  apply ext_inner_right ℝ; intro u
  rw [inner_gradient_left, hd.fderiv, smul_apply, innerSL_apply_apply, real_inner_smul_left]
  rfl

private theorem laplacian_inv_conformalFactor_rpow {n : ℕ} (a : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    InnerProductSpace.iteratedLaplacian 1
        (fun y : EuclideanSpace ℝ (Fin n) ↦ (((1 + ‖y‖ ^ 2) / 2 : ℝ) ^ a)) x =
      a * (2 * a + (n : ℝ) - 2) * ((1 + ‖x‖ ^ 2) / 2) ^ (a - 1) -
        a * (a - 1) * ((1 + ‖x‖ ^ 2) / 2) ^ (a - 2) := by
  rw [InnerProductSpace.iteratedLaplacian_one]
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (1 + ‖y‖ ^ 2) / 2
  have hg_pos : ∀ y, 0 < g y := fun y ↦ by dsimp [g]; positivity
  have hg_cd : ContDiff ℝ ∞ g := (contDiff_const.add (contDiff_norm_sq ℝ)).div_const 2
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))
  have hrpow_cd : ContDiff ℝ ∞ (fun y ↦ g y ^ a) :=
    hg_cd.rpow_const_of_ne fun y ↦ (hg_pos y).ne'
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
    (((hrpow_cd.of_le (by simp) : ContDiff ℝ 2 _).contDiffAt.fderiv_right
      (m := 1) (by norm_num)).differentiableAt one_ne_zero)]
  have hcoef_fderiv : HasFDerivAt (fun y ↦ a * g y ^ (a - 1))
      ((a * ((a - 1) * g x ^ (a - 1 - 1))) • innerSL ℝ x) x := by
    have hr := (Real.hasDerivAt_rpow_const (p := a - 1)
      (Or.inl (hg_pos x).ne')).comp_hasFDerivAt x (hasFDerivAt_inv_conformalFactor x)
    simpa only [Function.comp_def, smul_smul] using hr.const_mul a
  have hterm : ∀ i, fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ g z ^ a) y (b i)) x (b i) =
      a * (a - 1) * g x ^ (a - 2) * ⟪x, b i⟫_ℝ ^ 2 + a * g x ^ (a - 1) := fun i ↦ by
    have heq : (fun y ↦ fderiv ℝ (fun z ↦ g z ^ a) y (b i)) =
        fun y ↦ (a * g y ^ (a - 1)) * ⟪b i, y⟫_ℝ := by
      ext y
      rw [← inner_gradient_left, gradient_inv_conformalFactor_rpow a y, real_inner_smul_left,
        real_inner_comm]
    have hprod_fd := hcoef_fderiv.mul (innerSL ℝ (b i)).hasFDerivAt
    change HasFDerivAt (fun y ↦ (a * g y ^ (a - 1)) * ⟪b i, y⟫_ℝ) _ x at hprod_fd
    rw [heq, hprod_fd.fderiv]
    simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
      real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one i, one_pow,
      real_inner_comm (b i) x]
    rw [show a - 1 - 1 = a - 2 by ring]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, b.sum_sq_inner_left x,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, finrank_euclideanSpace_fin,
    nsmul_eq_mul]
  have hnorm : ‖x‖ ^ 2 = 2 * g x - 1 := by dsimp [g]; ring
  have hg1 : g x ^ (a - 1) = g x * g x ^ (a - 2) := by
    rw [show a - 1 = 1 + (a - 2) by ring, Real.rpow_add (hg_pos x), Real.rpow_one]
  change a * (a - 1) * g x ^ (a - 2) * ‖x‖ ^ 2 + a * ((n : ℝ) * g x ^ (a - 1)) =
    a * (2 * a + (n : ℝ) - 2) * g x ^ (a - 1) - a * (a - 1) * g x ^ (a - 2)
  rw [hnorm, hg1]
  ring

/-- **Exact stereographic conformal intertwining identity for `gjmsOperator`**
(Graham–Jenne–Mason–Sparling 1992; Hang 2007, Section 2). Under equatorial stereographic
coordinates `Φ_z : ℝⁿ → Sⁿ \ {z}` with conformal factor `Ω(x) = 2 / (1 + ‖x‖²)`,
`(P_{2m} v)(Φ_z(x)) = Ω(x)^{-(n + 2m) / 2} (-1)^m Δ^m (Ω^{(n - 2m) / 2} (v ∘ Φ_z))(x)`. -/
theorem gjmsOperator_comp_equatorialStereoInv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m n : ℕ)
    [Fact (finrank ℝ E = n + 1)] (z : sphere (0 : E) 1) {v : sphere (0 : E) 1 → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v) (x : EuclideanSpace ℝ (Fin n)) :
    gjmsOperator m n v (TauCeti.equatorialStereoInv n z x) =
      PaperLib.stereoConformalFactor x ^ (-(((n : ℝ) + 2 * (m : ℝ)) / 2)) *
        ((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m
          (fun y ↦ PaperLib.stereoConformalFactor y ^ (((n : ℝ) - 2 * (m : ℝ)) / 2) *
            v (TauCeti.equatorialStereoInv n z y)) x) := by
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ v (TauCeti.equatorialStereoInv n z y)
  have hw_cd : ContDiff ℝ ∞ w := contMDiff_iff_contDiff.mp
    (hv.comp ((TauCeti.contMDiff_equatorialStereoInv n z).of_le le_top))
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (1 + ‖y‖ ^ 2) / 2
  have hg_pos : ∀ y, 0 < g y := fun y ↦ by dsimp [g]; positivity
  have hg_cd : ContDiff ℝ ∞ g := (contDiff_const.add (contDiff_norm_sq ℝ)).div_const 2
  have hΩ_inv : ∀ y, (PaperLib.stereoConformalFactor y)⁻¹ = g y := fun y ↦ by
    rw [PaperLib.stereoConformalFactor_def, inv_div]
  have hΩ_rpow_neg : ∀ (a : ℝ) y, PaperLib.stereoConformalFactor y ^ (-a) = g y ^ a := fun a y ↦ by
    rw [Real.rpow_neg (PaperLib.stereoConformalFactor_pos y).le,
      ← Real.inv_rpow (PaperLib.stereoConformalFactor_pos y).le, hΩ_inv]
  induction m generalizing x with
  | zero =>
    simp only [gjmsOperator_zero, Nat.cast_zero, mul_zero, add_zero, sub_zero, pow_zero, one_mul,
      InnerProductSpace.iteratedLaplacian_zero]
    rw [← mul_assoc, ← Real.rpow_add (PaperLib.stereoConformalFactor_pos x), neg_add_cancel,
      Real.rpow_zero, one_mul]
  | succ m ih =>
    let u_m : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun y ↦ PaperLib.stereoConformalFactor y ^ (((n : ℝ) - 2 * (m : ℝ)) / 2) * w y
    let u_succ : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun y ↦ PaperLib.stereoConformalFactor y ^ (((n : ℝ) - 2 * ((m + 1 : ℕ) : ℝ)) / 2) * w y
    have hu_m_cd : ContDiff ℝ ∞ u_m :=
      (PaperLib.contDiff_stereoConformalFactor.rpow_const_of_ne
        fun y ↦ (PaperLib.stereoConformalFactor_pos y).ne').mul hw_cd
    have hu_rel : u_succ = fun y ↦ g y * u_m y := by
      ext y; dsimp [u_succ, u_m]
      rw [show ((n : ℝ) - 2 * ((m + 1 : ℕ) : ℝ)) / 2 = -1 + ((n : ℝ) - 2 * (m : ℝ)) / 2 by
          push_cast; ring,
        Real.rpow_add (PaperLib.stereoConformalFactor_pos y),
        show (-1 : ℝ) = -(1 : ℝ) from rfl, hΩ_rpow_neg 1 y, Real.rpow_one, mul_assoc]
    let ψ : EuclideanSpace ℝ (Fin n) → ℝ := InnerProductSpace.iteratedLaplacian m u_m
    have hψ_cd : ContDiff ℝ ∞ ψ := contDiff_infty_iteratedLaplacian m hu_m_cd
    set α : ℝ := ((n : ℝ) + 2 * (m : ℝ)) / 2
    let W : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun y ↦ gjmsOperator m n v (TauCeti.equatorialStereoInv n z y)
    have hW_eq : W = ((-1 : ℝ) ^ m) • (fun y ↦ g y ^ α * ψ y) := by
      ext y; simp only [Pi.smul_apply, smul_eq_mul]
      dsimp [W, ψ, u_m, w]
      rw [ih y, hΩ_rpow_neg α y]; ring
    have hgα_cd : ContDiff ℝ ∞ (fun y ↦ g y ^ α) :=
      hg_cd.rpow_const_of_ne fun y ↦ (hg_pos y).ne'
    have hgαψ_cd : ContDiff ℝ 2 (fun y ↦ g y ^ α * ψ y) := (hgα_cd.mul hψ_cd).of_le (by simp)
    have hW_grad : ∇ W x = ((-1 : ℝ) ^ m) •
        (g x ^ α • ∇ ψ x + (α * g x ^ (α - 1) * ψ x) • x) := by
      rw [hW_eq, TauCeti.gradient_const_smul, conj_trivial]
      congr 1
      have hd1 := (hgα_cd.differentiable (by simp) x).hasFDerivAt
      have hd2 := (hψ_cd.differentiable (by simp) x).hasFDerivAt
      have hprod := hd1.mul hd2
      change HasFDerivAt (fun y ↦ g y ^ α * ψ y) _ x at hprod
      apply ext_inner_right ℝ; intro u
      rw [inner_gradient_left, hprod.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, inner_add_left, real_inner_smul_left,
        ← inner_gradient_left]
      change g x ^ α * ⟪∇ ψ x, u⟫_ℝ +
          ψ x * ⟪∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ (((1 + ‖y‖ ^ 2) / 2 : ℝ) ^ α)) x, u⟫_ℝ = _
      rw [gradient_inv_conformalFactor_rpow α x, real_inner_smul_left]
      set gα1 := ((1 + ‖x‖ ^ 2) / 2) ^ (α - 1)
      change g x ^ α * ⟪∇ ψ x, u⟫_ℝ + ψ x * ((α * gα1) * ⟪x, u⟫_ℝ) =
        g x ^ α * ⟪∇ ψ x, u⟫_ℝ + (α * gα1 * ψ x) * ⟪x, u⟫_ℝ
      ring
    have hW_lap : Δ W x = (-1 : ℝ) ^ m *
        (g x ^ α * Δ ψ x + 2 * α * g x ^ (α - 1) * ⟪x, ∇ ψ x⟫_ℝ +
          (α * (2 * α + (n : ℝ) - 2) * g x ^ (α - 1) -
            α * (α - 1) * g x ^ (α - 2)) * ψ x) := by
      rw [hW_eq, laplacian_smul _ hgαψ_cd.contDiffAt, smul_eq_mul,
        ContDiffAt.laplacian_fun_mul
          ((hgα_cd.of_le (by simp) : ContDiff ℝ 2 _).contDiffAt)
          ((hψ_cd.of_le (by simp) : ContDiff ℝ 2 _).contDiffAt),
        gradient_inv_conformalFactor_rpow α x,
        ← InnerProductSpace.iteratedLaplacian_one (fun y ↦ g y ^ α),
        laplacian_inv_conformalFactor_rpow α x, real_inner_smul_left]
      set gα1 := ((1 + ‖x‖ ^ 2) / 2) ^ (α - 1)
      set gα2 := ((1 + ‖x‖ ^ 2) / 2) ^ (α - 2)
      change (-1 : ℝ) ^ m *
          (g x ^ α * Δ ψ x + 2 * ((α * gα1) * ⟪x, ∇ ψ x⟫_ℝ) +
            ψ x * (α * (2 * α + (n : ℝ) - 2) * gα1 - α * (α - 1) * gα2)) =
        (-1 : ℝ) ^ m *
          (g x ^ α * Δ ψ x + 2 * α * gα1 * ⟪x, ∇ ψ x⟫_ℝ +
            (α * (2 * α + (n : ℝ) - 2) * gα1 - α * (α - 1) * gα2) * ψ x)
      ring
    have hv_m : ContMDiff (𝓡 n) 𝓘(ℝ) 2 (gjmsOperator m n v) :=
      (contMDiff_infty_gjmsOperator hv).of_le (by simp)
    rw [gjmsOperator_succ, gjmsFactor_apply, laplaceBeltrami_comp_equatorialStereoInv z hv_m x]
    change -((PaperLib.stereoConformalFactor x)⁻¹ ^ 2 * Δ W x -
        ((n : ℝ) - 2) * (PaperLib.stereoConformalFactor x)⁻¹ * ⟪x, ∇ W x⟫_ℝ) -
        ((m : ℝ) + (n : ℝ) / 2) * ((m : ℝ) - (n : ℝ) / 2 + 1) * W x =
      PaperLib.stereoConformalFactor x ^ (-(((n : ℝ) + 2 * ((m + 1 : ℕ) : ℝ)) / 2)) *
        ((-1 : ℝ) ^ (m + 1) * InnerProductSpace.iteratedLaplacian (m + 1) u_succ x)
    have hcomm := iteratedLaplacian_mul_inv_conformalFactor m hu_m_cd x
    change InnerProductSpace.iteratedLaplacian (m + 1) (fun y ↦ g y * u_m y) x =
      g x * InnerProductSpace.iteratedLaplacian (m + 1) u_m x +
        ((m + 1 : ℕ) : ℝ) * (2 * ⟪x, ∇ ψ x⟫_ℝ + ((n : ℝ) + 2 * (m : ℝ)) * ψ x) at hcomm
    have hWx : W x = (-1 : ℝ) ^ m * (g x ^ α * ψ x) := by rw [hW_eq, Pi.smul_apply, smul_eq_mul]
    have hinner_grad : ⟪x, ∇ W x⟫_ℝ = (-1 : ℝ) ^ m *
        (g x ^ α * ⟪x, ∇ ψ x⟫_ℝ + α * g x ^ (α - 1) * ψ x * ‖x‖ ^ 2) := by
      rw [hW_grad, real_inner_smul_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hnorm : ‖x‖ ^ 2 = 2 * g x - 1 := by dsimp [g]; ring
    have hne : g x ≠ 0 := (hg_pos x).ne'
    have hp1 : g x ^ (α - 1) = (g x)⁻¹ * g x ^ α := by
      have : g x * g x ^ (α - 1) = g x ^ α := by
        conv_rhs => rw [show α = 1 + (α - 1) by ring, Real.rpow_add (hg_pos x), Real.rpow_one]
      rw [← this]; field_simp [hne]
    have hp2 : g x ^ (α - 2) = (g x)⁻¹ ^ 2 * g x ^ α := by
      have : g x ^ 2 * g x ^ (α - 2) = g x ^ α := by
        rw [← Real.rpow_natCast (g x) 2, ← Real.rpow_add (hg_pos x)]; push_cast; ring_nf
      rw [← this]; field_simp [hne]
    have hg_succ : PaperLib.stereoConformalFactor x ^
        (-(((n : ℝ) + 2 * ((m + 1 : ℕ) : ℝ)) / 2)) = g x ^ α * g x := by
      rw [hΩ_rpow_neg, show ((n : ℝ) + 2 * ((m + 1 : ℕ) : ℝ)) / 2 = α + 1 by
        dsimp [α]; push_cast; ring, Real.rpow_add (hg_pos x), Real.rpow_one]
    rw [hΩ_inv x, hu_rel, hcomm, hg_succ, hW_lap, hinner_grad, hWx, hnorm,
      InnerProductSpace.iteratedLaplacian_succ m u_m]
    change -(g x ^ 2 * ((-1 : ℝ) ^ m *
          (g x ^ α * Δ ψ x + 2 * α * g x ^ (α - 1) * ⟪x, ∇ ψ x⟫_ℝ +
            (α * (2 * α + (n : ℝ) - 2) * g x ^ (α - 1) -
              α * (α - 1) * g x ^ (α - 2)) * ψ x)) -
        ((n : ℝ) - 2) * g x * ((-1 : ℝ) ^ m *
          (g x ^ α * ⟪x, ∇ ψ x⟫_ℝ + α * g x ^ (α - 1) * ψ x * (2 * g x - 1)))) -
        ((m : ℝ) + (n : ℝ) / 2) * ((m : ℝ) - (n : ℝ) / 2 + 1) *
          ((-1 : ℝ) ^ m * (g x ^ α * ψ x)) =
      (g x ^ α * g x) * ((-1 : ℝ) ^ (m + 1) *
        (g x * Δ ψ x + ((m + 1 : ℕ) : ℝ) * (2 * ⟪x, ∇ ψ x⟫_ℝ + ((n : ℝ) + 2 * (m : ℝ)) * ψ x)))
    rw [hp1, hp2, pow_succ (-1 : ℝ) m]
    set gα := g x ^ α
    dsimp [α]; push_cast; field_simp [hne]; ring

end StereographicIntertwining

/-! ### Section 5: Concrete Rational Evaluations and Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- On `S³` (`n = 3`), the Paneitz operator `gjmsOperator 2 3` maps the constant `1` to
`-15 / 16`. -/
theorem gjmsOperator_const_two_three
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 4)]
    (x : sphere (0 : E) 1) :
    gjmsOperator 2 3 (fun _ : sphere (0 : E) 1 ↦ (1 : ℝ)) x = -15 / 16 := by
  have : Fact (finrank ℝ E = 3 + 1) := ‹_›
  rw [gjmsOperator_const_prod 2 3 1 x, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_zero]
  norm_num

/-- On `S³` (`n = 3`), Branson's fourth-order curvature constant `gjmsQCurvature 2 3` equals
`15 / 8`. -/
theorem gjmsQCurvature_two_three : gjmsQCurvature 2 3 = 15 / 8 := by
  have hodd : Odd 3 := ⟨1, by omega⟩
  have hgam := gamma_div_gamma_eq_linear_prod (m := 2) (n := 3) (d := 0) (by omega)
    (fun j _ ↦ odd_shifted_ne_zero 2 hodd 0 j)
  simp only [Nat.cast_zero, zero_add] at hgam
  rw [gjmsQCurvature_def, ← hgam, gjmsPolyEigenvalue_def, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num

/-- On `S³` (`n = 3`), the sixth-order supercritical curvature constant `gjmsQCurvature 3 3`
equals `-105 / 32`. -/
theorem gjmsQCurvature_three_three : gjmsQCurvature 3 3 = -105 / 32 := by
  have hodd : Odd 3 := ⟨1, by omega⟩
  have hgam := gamma_div_gamma_eq_linear_prod (m := 3) (n := 3) (d := 0) (by omega)
    (fun j _ ↦ odd_shifted_ne_zero 3 hodd 0 j)
  simp only [Nat.cast_zero, zero_add] at hgam
  rw [gjmsQCurvature_def, ← hgam, gjmsPolyEigenvalue_def]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num

/-- On `S⁵` (`n = 5`), the sixth-order subcritical curvature constant `gjmsQCurvature 3 5`
equals `945 / 32`. -/
theorem gjmsQCurvature_three_five : gjmsQCurvature 3 5 = 945 / 32 := by
  have hodd : Odd 5 := ⟨2, by omega⟩
  have hgam := gamma_div_gamma_eq_linear_prod (m := 3) (n := 5) (d := 0) (by omega)
    (fun j _ ↦ odd_shifted_ne_zero 3 hodd 0 j)
  simp only [Nat.cast_zero, zero_add] at hgam
  rw [gjmsQCurvature_def, ← hgam, gjmsPolyEigenvalue_def]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num

end ConcreteWitnesses

end ConformalGeometry
