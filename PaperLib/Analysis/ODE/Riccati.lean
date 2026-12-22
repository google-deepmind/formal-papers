module

public import PaperLib.Algebra.Field.CrossRatio
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Cotangent

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Scalar Riccati Equations, Cole–Hopf Disconjugacy, and Weyl–Cartan Cross-Ratio Invariance

This module develops the theory of scalar Riccati differential equations
`w'(t) = a₀(t) + a₁(t) * w(t) + a₂(t) * w(t) ^ 2` over nontrivially normed fields and over `ℝ`,
their Cole–Hopf logarithmic-derivative correspondence with self-adjoint Sturm–Liouville equations
in quasi-derivative form, the Euler–Bernoulli linear reduction from a particular solution, and the
Weyl–Cartan invariance of `Field.crossRatio` of any four solutions with Möbius superposition.

## Main declarations

* `ODE.IsRiccatiSolOn`, `ODE.IsRiccatiSol`: local and global scalar Riccati solution predicates,
  with `ODE.isRiccatiSolOn_def`, `ODE.isRiccatiSolOn_iff`, `ODE.isRiccatiSol_def`,
  `ODE.isRiccatiSol_iff`, `ODE.isRiccatiSolOn_univ`, `ODE.IsRiccatiSolOn.mono`,
  `ODE.IsRiccatiSolOn.continuousOn`, `ODE.IsRiccatiSol.continuous`, `ODE.IsRiccatiSolOn.neg`,
  `ODE.IsRiccatiSolOn.affine_gauge`, and `ODE.isRiccatiSolOn_curvatureCotangent`.
* `ODE.isRiccatiSolOn_neg_div_of_quasiDeriv`, `ODE.coleHopfSol`,
  `ODE.coleHopfSol_quasiDeriv_correspondence`,
  `ODE.exists_pos_quasiDeriv_iff_exists_isRiccatiSolOn`,
  `ODE.exists_ne_zero_quasiDeriv_iff_exists_isRiccatiSolOn`,
  `ODE.exists_pos_quasiDeriv_Icc_iff_exists_isRiccatiSolOn`: Cole–Hopf correspondence and Riccati
  disconjugacy equivalences on order-connected and compact intervals.
* `ODE.hasDerivWithinAt_sub_of_isRiccatiSolOn`,
  `ODE.hasDerivWithinAt_sub_bernoulli_of_isRiccatiSolOn`,
  `ODE.hasDerivWithinAt_inv_sub_of_isRiccatiSolOn`, `ODE.isRiccatiSolOn_add_inv_of_linear`,
  `ODE.isRiccatiSolOn_add_inv_iff`: Euler–Bernoulli difference and reciprocal linearization.
* `ODE.hasDerivWithinAt_crossRatio_of_isRiccatiSolOn`, `ODE.crossRatio_eq_of_isRiccatiSolOn`,
  `ODE.riccatiSuperposition`, `ODE.crossRatio_riccatiSuperposition`,
  `ODE.eq_riccatiSuperposition_of_crossRatio_eq`, `ODE.eq_riccatiSuperposition_of_isRiccatiSolOn`:
  Weyl–Cartan cross-ratio invariance and nonlinear Möbius superposition.
* `ODE.isRiccatiSolOn_tan`, `ODE.not_exists_isRiccatiSolOn_one_zero_one_Icc_pi`,
  `ODE.isRiccatiSol_neg_tanh`, `ODE.crossRatio_inv_add_const_Ici`,
  `ODE.not_isRiccatiSol_zero_zero_one_id`: domain-authentic blowup, global, and cross-ratio
  witnesses.

## References

* Bjørn Jensen, *A novel isospectral deformation chain in supersymmetric quantum mechanics*,
  arXiv:1208.1243 (2012) (source licensed under CC BY 3.0).
-/

public section

namespace ODE

/-! ### 1. Scalar Riccati equations and gauge transformations over normed fields -/

section NormedField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- A function `w : 𝕜 → 𝕜` solves the scalar Riccati differential equation with coefficients
`(a₀, a₁, a₂)` on a subset `S ⊆ 𝕜` if at every `t ∈ S`, `w` has derivative
`a₀ t + a₁ t * w t + a₂ t * w t ^ 2` within `S`. -/
def IsRiccatiSolOn (a₀ a₁ a₂ w : 𝕜 → 𝕜) (S : Set 𝕜) : Prop :=
  ∀ t ∈ S, HasDerivWithinAt w (a₀ t + a₁ t * w t + a₂ t * w t ^ 2) S t

/-- Explicit defining formula for `ODE.IsRiccatiSolOn`. -/
theorem isRiccatiSolOn_def (a₀ a₁ a₂ w : 𝕜 → 𝕜) (S : Set 𝕜) :
    IsRiccatiSolOn a₀ a₁ a₂ w S =
      (∀ t ∈ S, HasDerivWithinAt w (a₀ t + a₁ t * w t + a₂ t * w t ^ 2) S t) := by rfl

/-- Characterization of `ODE.IsRiccatiSolOn` via pointwise `HasDerivWithinAt` on `S`. -/
@[grind =]
theorem isRiccatiSolOn_iff {a₀ a₁ a₂ w : 𝕜 → 𝕜} {S : Set 𝕜} :
    IsRiccatiSolOn a₀ a₁ a₂ w S ↔
      ∀ t ∈ S, HasDerivWithinAt w (a₀ t + a₁ t * w t + a₂ t * w t ^ 2) S t := by rfl

/-- A function `w : 𝕜 → 𝕜` solves the global scalar Riccati differential equation with coefficients
`(a₀, a₁, a₂)` if at every `t : 𝕜`, `w` has derivative `a₀ t + a₁ t * w t + a₂ t * w t ^ 2`. -/
def IsRiccatiSol (a₀ a₁ a₂ w : 𝕜 → 𝕜) : Prop :=
  ∀ t : 𝕜, HasDerivAt w (a₀ t + a₁ t * w t + a₂ t * w t ^ 2) t

/-- Explicit defining formula for `ODE.IsRiccatiSol`. -/
theorem isRiccatiSol_def (a₀ a₁ a₂ w : 𝕜 → 𝕜) :
    IsRiccatiSol a₀ a₁ a₂ w =
      (∀ t : 𝕜, HasDerivAt w (a₀ t + a₁ t * w t + a₂ t * w t ^ 2) t) := by rfl

/-- Characterization of `ODE.IsRiccatiSol` via pointwise `HasDerivAt` on `𝕜`. -/
@[grind =]
theorem isRiccatiSol_iff {a₀ a₁ a₂ w : 𝕜 → 𝕜} :
    IsRiccatiSol a₀ a₁ a₂ w ↔
      ∀ t : 𝕜, HasDerivAt w (a₀ t + a₁ t * w t + a₂ t * w t ^ 2) t := by rfl

/-- Solving the scalar Riccati equation within `Set.univ` is equivalent to solving it globally. -/
theorem isRiccatiSolOn_univ {a₀ a₁ a₂ w : 𝕜 → 𝕜} :
    IsRiccatiSolOn a₀ a₁ a₂ w Set.univ ↔ IsRiccatiSol a₀ a₁ a₂ w := by
  simp [isRiccatiSolOn_iff, isRiccatiSol_iff, hasDerivWithinAt_univ]

/-- Every profile vacuously solves the scalar Riccati equation on the empty set. -/
theorem isRiccatiSolOn_empty (a₀ a₁ a₂ w : 𝕜 → 𝕜) : IsRiccatiSolOn a₀ a₁ a₂ w ∅ := by
  simp [isRiccatiSolOn_iff]

/-- Every global Riccati solution restricts to a Riccati solution on any subset `S`. -/
theorem IsRiccatiSol.isRiccatiSolOn {a₀ a₁ a₂ w : 𝕜 → 𝕜} (hw : IsRiccatiSol a₀ a₁ a₂ w)
    (S : Set 𝕜) : IsRiccatiSolOn a₀ a₁ a₂ w S :=
  fun t _ ↦ (hw t).hasDerivWithinAt

/-- Subset monotonicity for `ODE.IsRiccatiSolOn`. -/
theorem IsRiccatiSolOn.mono {a₀ a₁ a₂ w : 𝕜 → 𝕜} {S T : Set 𝕜}
    (hw : IsRiccatiSolOn a₀ a₁ a₂ w T) (hST : S ⊆ T) : IsRiccatiSolOn a₀ a₁ a₂ w S :=
  fun t ht ↦ (hw t (hST ht)).mono hST

/-- Congruence of `ODE.IsRiccatiSolOn` under pointwise equality on `S`. -/
theorem IsRiccatiSolOn.congr {a₀ a₁ a₂ b₀ b₁ b₂ w v : 𝕜 → 𝕜} {S : Set 𝕜}
    (hw : IsRiccatiSolOn a₀ a₁ a₂ w S)
    (h₀ : Set.EqOn a₀ b₀ S) (h₁ : Set.EqOn a₁ b₁ S) (h₂ : Set.EqOn a₂ b₂ S)
    (hwv : Set.EqOn w v S) :
    IsRiccatiSolOn b₀ b₁ b₂ v S := by
  intro t ht
  refine ((hw t ht).congr hwv.symm (hwv ht).symm).congr_deriv ?_
  rw [h₀ ht, h₁ ht, h₂ ht, hwv ht]

/-- Every Riccati solution on `S` is continuous on `S` without coefficient continuity. -/
theorem IsRiccatiSolOn.continuousOn {a₀ a₁ a₂ w : 𝕜 → 𝕜} {S : Set 𝕜}
    (hw : IsRiccatiSolOn a₀ a₁ a₂ w S) : ContinuousOn w S :=
  fun t ht ↦ (hw t ht).continuousWithinAt

/-- Every global solution of a scalar Riccati equation is continuous on `𝕜`. -/
theorem IsRiccatiSol.continuous {a₀ a₁ a₂ w : 𝕜 → 𝕜} (hw : IsRiccatiSol a₀ a₁ a₂ w) :
    Continuous w :=
  continuous_iff_continuousAt.mpr fun t ↦ (hw t).continuousAt

/-- Negation symmetry of `ODE.IsRiccatiSolOn`: `-w` solves with coefficients `(-a₀, a₁, -a₂)`. -/
theorem IsRiccatiSolOn.neg {a₀ a₁ a₂ w : 𝕜 → 𝕜} {S : Set 𝕜}
    (hw : IsRiccatiSolOn a₀ a₁ a₂ w S) :
    IsRiccatiSolOn (-a₀) a₁ (-a₂) (-w) S := by
  intro t ht
  refine (hw t ht).neg.congr_deriv ?_
  simp only [Pi.neg_apply]
  ring

/-- Global negation symmetry for `ODE.IsRiccatiSol`. -/
theorem IsRiccatiSol.neg {a₀ a₁ a₂ w : 𝕜 → 𝕜} (hw : IsRiccatiSol a₀ a₁ a₂ w) :
    IsRiccatiSol (-a₀) a₁ (-a₂) (-w) := by
  rw [← isRiccatiSolOn_univ]
  exact (hw.isRiccatiSolOn Set.univ).neg

/-- Affine gauge covariance of `ODE.IsRiccatiSolOn`: for nonvanishing `α` with derivative `α'` and
shift `β` with derivative `β'` within `S`, `α * w + β` solves the transformed Riccati equation. -/
theorem IsRiccatiSolOn.affine_gauge {a₀ a₁ a₂ w α α' β β' : 𝕜 → 𝕜} {S : Set 𝕜}
    (hw : IsRiccatiSolOn a₀ a₁ a₂ w S)
    (hα : ∀ t ∈ S, HasDerivWithinAt α (α' t) S t)
    (hα0 : ∀ t ∈ S, α t ≠ 0)
    (hβ : ∀ t ∈ S, HasDerivWithinAt β (β' t) S t) :
    IsRiccatiSolOn
      (fun t ↦ β' t - α' t * β t / α t + α t * a₀ t - a₁ t * β t + a₂ t * β t ^ 2 / α t)
      (fun t ↦ α' t / α t + a₁ t - 2 * a₂ t * β t / α t)
      (fun t ↦ a₂ t / α t)
      (fun t ↦ α t * w t + β t) S := by
  intro t ht
  have hne : α t ≠ 0 := hα0 t ht
  refine (((hα t ht).fun_mul (hw t ht)).add (hβ t ht)).congr_deriv ?_
  field_simp [hne]
  ring

/-- Global affine gauge covariance of `ODE.IsRiccatiSol` under `v(t) = α(t) * w(t) + β(t)`. -/
theorem IsRiccatiSol.affine_gauge {a₀ a₁ a₂ w α α' β β' : 𝕜 → 𝕜}
    (hw : IsRiccatiSol a₀ a₁ a₂ w)
    (hα : ∀ t : 𝕜, HasDerivAt α (α' t) t)
    (hα0 : ∀ t : 𝕜, α t ≠ 0)
    (hβ : ∀ t : 𝕜, HasDerivAt β (β' t) t) :
    IsRiccatiSol
      (fun t ↦ β' t - α' t * β t / α t + α t * a₀ t - a₁ t * β t + a₂ t * β t ^ 2 / α t)
      (fun t ↦ α' t / α t + a₁ t - 2 * a₂ t * β t / α t)
      (fun t ↦ a₂ t / α t)
      (fun t ↦ α t * w t + β t) := by
  rw [← isRiccatiSolOn_univ]
  exact (hw.isRiccatiSolOn Set.univ).affine_gauge
    (fun t _ ↦ (hα t).hasDerivWithinAt) (fun t _ ↦ hα0 t) (fun t _ ↦ (hβ t).hasDerivWithinAt)

/-! ### 2. Sturm–Liouville quasi-derivatives to Riccati & Euler–Bernoulli linear reduction -/

/-- **Sturm–Liouville to Riccati correspondence**: if `(u, u₁)` satisfies the quasi-derivative
system `u' = u₁ / p` and `u₁' = -q * u` within `S`, and both `p` and `u` are nonvanishing on `S`,
then the negative logarithmic quasi-derivative `w(t) = -u₁(t) / u(t)` solves the scalar Riccati
equation `w' = q + p⁻¹ * w ^ 2` on `S`. -/
theorem isRiccatiSolOn_neg_div_of_quasiDeriv {p q u u₁ : 𝕜 → 𝕜} {S : Set 𝕜}
    (hp : ∀ t ∈ S, p t ≠ 0) (hu : ∀ t ∈ S, u t ≠ 0)
    (hdu : ∀ t ∈ S, HasDerivWithinAt u (u₁ t / p t) S t)
    (hdu₁ : ∀ t ∈ S, HasDerivWithinAt u₁ (-(q t * u t)) S t) :
    IsRiccatiSolOn q 0 (fun t ↦ (p t)⁻¹) (fun t ↦ -u₁ t / u t) S := by
  intro t ht
  have hpt : p t ≠ 0 := hp t ht
  have hut : u t ≠ 0 := hu t ht
  refine (((hdu₁ t ht).fun_neg).div (hdu t ht) hut).congr_deriv ?_
  simp only [Pi.zero_apply, zero_mul, add_zero]
  field_simp [hpt, hut]
  ring

/-- Global Sturm–Liouville to Riccati correspondence for `ODE.IsRiccatiSol`. -/
theorem isRiccatiSol_neg_div_of_quasiDeriv {p q u u₁ : 𝕜 → 𝕜}
    (hp : ∀ t : 𝕜, p t ≠ 0) (hu : ∀ t : 𝕜, u t ≠ 0)
    (hdu : ∀ t : 𝕜, HasDerivAt u (u₁ t / p t) t)
    (hdu₁ : ∀ t : 𝕜, HasDerivAt u₁ (-(q t * u t)) t) :
    IsRiccatiSol q 0 (fun t ↦ (p t)⁻¹) (fun t ↦ -u₁ t / u t) := by
  rw [← isRiccatiSolOn_univ]
  exact isRiccatiSolOn_neg_div_of_quasiDeriv (fun t _ ↦ hp t) (fun t _ ↦ hu t)
    (fun t _ ↦ (hdu t).hasDerivWithinAt) (fun t _ ↦ (hdu₁ t).hasDerivWithinAt)

/-- Factorized difference law for two solutions `w, w₁` of the same scalar Riccati equation on `S`:
their difference `w - w₁` has derivative `(a₁(t) + a₂(t) * (w(t) + w₁(t))) * (w(t) - w₁(t))`
within `S` at `t ∈ S`. -/
theorem hasDerivWithinAt_sub_of_isRiccatiSolOn {a₀ a₁ a₂ w w₁ : 𝕜 → 𝕜} {S : Set 𝕜}
    (hw : IsRiccatiSolOn a₀ a₁ a₂ w S) (hw₁ : IsRiccatiSolOn a₀ a₁ a₂ w₁ S)
    {t : 𝕜} (ht : t ∈ S) :
    HasDerivWithinAt (fun s ↦ w s - w₁ s)
      ((a₁ t + a₂ t * (w t + w₁ t)) * (w t - w₁ t)) S t := by
  refine ((hw t ht).sub (hw₁ t ht)).congr_deriv ?_
  ring

/-- **Bernoulli difference equation**: if `w` and `w₁` both solve `w' = a₀ + a₁ * w + a₂ * w ^ 2`
within `S`, then `v = w - w₁` satisfies the homogeneous quadratic Bernoulli equation
`v' = (a₁ + 2 * a₂ * w₁) * v + a₂ * v ^ 2` within `S`. -/
theorem hasDerivWithinAt_sub_bernoulli_of_isRiccatiSolOn {a₀ a₁ a₂ w w₁ : 𝕜 → 𝕜} {S : Set 𝕜}
    (hw : IsRiccatiSolOn a₀ a₁ a₂ w S) (hw₁ : IsRiccatiSolOn a₀ a₁ a₂ w₁ S)
    {t : 𝕜} (ht : t ∈ S) :
    HasDerivWithinAt (fun s ↦ w s - w₁ s)
      ((a₁ t + 2 * a₂ t * w₁ t) * (w t - w₁ t) + a₂ t * (w t - w₁ t) ^ 2) S t := by
  refine (hasDerivWithinAt_sub_of_isRiccatiSolOn hw hw₁ ht).congr_deriv ?_
  ring

/-- **Euler–Bernoulli reciprocal linearization**: if `w` and `w₁` both solve the scalar Riccati
equation `w' = a₀ + a₁ * w + a₂ * w ^ 2` on `S` and `w t ≠ w₁ t` at `t ∈ S`, then the reciprocal
difference `z(s) = (w(s) - w₁(s))⁻¹` has derivative
`-(a₁ t + 2 * a₂ t * w₁ t) * z t - a₂ t` within `S` at `t`. -/
theorem hasDerivWithinAt_inv_sub_of_isRiccatiSolOn {a₀ a₁ a₂ w w₁ : 𝕜 → 𝕜} {S : Set 𝕜}
    (hw : IsRiccatiSolOn a₀ a₁ a₂ w S) (hw₁ : IsRiccatiSolOn a₀ a₁ a₂ w₁ S)
    {t : 𝕜} (ht : t ∈ S) (hne : w t ≠ w₁ t) :
    HasDerivWithinAt (fun s ↦ (w s - w₁ s)⁻¹)
      (-(a₁ t + 2 * a₂ t * w₁ t) * (w t - w₁ t)⁻¹ - a₂ t) S t := by
  have hsub : w t - w₁ t ≠ 0 := sub_ne_zero.mpr hne
  refine ((hasDerivWithinAt_sub_bernoulli_of_isRiccatiSolOn hw hw₁ ht).inv hsub).congr_deriv ?_
  field_simp [hsub]
  ring

/-- Global Euler–Bernoulli reciprocal linearization for `ODE.IsRiccatiSol`. -/
theorem hasDerivAt_inv_sub_of_isRiccatiSol {a₀ a₁ a₂ w w₁ : 𝕜 → 𝕜}
    (hw : IsRiccatiSol a₀ a₁ a₂ w) (hw₁ : IsRiccatiSol a₀ a₁ a₂ w₁)
    {t : 𝕜} (hne : w t ≠ w₁ t) :
    HasDerivAt (fun s ↦ (w s - w₁ s)⁻¹)
      (-(a₁ t + 2 * a₂ t * w₁ t) * (w t - w₁ t)⁻¹ - a₂ t) t := by
  rw [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_inv_sub_of_isRiccatiSolOn (hw.isRiccatiSolOn Set.univ)
    (hw₁.isRiccatiSolOn Set.univ) (Set.mem_univ t) hne

/-- **Converse Euler–Bernoulli reconstruction**: if `w₁` solves `w' = a₀ + a₁ * w + a₂ * w ^ 2` on
`S` and `z` is nonvanishing on `S` solving the linear equation
`z' = -(a₁ + 2 * a₂ * w₁) * z - a₂` within `S`, then `w(t) = w₁(t) + z(t)⁻¹` solves the same
scalar Riccati equation on `S` and is everywhere distinct from `w₁` on `S`. -/
theorem isRiccatiSolOn_add_inv_of_linear {a₀ a₁ a₂ w₁ z : 𝕜 → 𝕜} {S : Set 𝕜}
    (hw₁ : IsRiccatiSolOn a₀ a₁ a₂ w₁ S)
    (hz0 : ∀ t ∈ S, z t ≠ 0)
    (hz : ∀ t ∈ S, HasDerivWithinAt z (-(a₁ t + 2 * a₂ t * w₁ t) * z t - a₂ t) S t) :
    IsRiccatiSolOn a₀ a₁ a₂ (fun t ↦ w₁ t + (z t)⁻¹) S ∧
      ∀ t ∈ S, w₁ t + (z t)⁻¹ ≠ w₁ t := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hzt : z t ≠ 0 := hz0 t ht
    refine ((hw₁ t ht).add ((hz t ht).inv hzt)).congr_deriv ?_
    field_simp [hzt]
    ring
  · simp [hz0 t ht]

/-- **Euler–Bernoulli linearization equivalence**: given a particular Riccati solution `w₁` on `S`
and a nonvanishing function `z` on `S`, the perturbation `w₁ + z⁻¹` solves
`w' = a₀ + a₁ * w + a₂ * w ^ 2` on `S` if and only if `z` solves the first-order linear equation
`z' = -(a₁ + 2 * a₂ * w₁) * z - a₂` within `S`. -/
theorem isRiccatiSolOn_add_inv_iff {a₀ a₁ a₂ w₁ z : 𝕜 → 𝕜} {S : Set 𝕜}
    (hw₁ : IsRiccatiSolOn a₀ a₁ a₂ w₁ S) (hz0 : ∀ t ∈ S, z t ≠ 0) :
    IsRiccatiSolOn a₀ a₁ a₂ (fun t ↦ w₁ t + (z t)⁻¹) S ↔
      ∀ t ∈ S, HasDerivWithinAt z (-(a₁ t + 2 * a₂ t * w₁ t) * z t - a₂ t) S t := by
  constructor
  · intro hw t ht
    have hne : w₁ t + (z t)⁻¹ ≠ w₁ t := by simp [hz0 t ht]
    have hlin := hasDerivWithinAt_inv_sub_of_isRiccatiSolOn hw hw₁ ht hne
    have hcongr : Set.EqOn z (fun s ↦ (w₁ s + (z s)⁻¹ - w₁ s)⁻¹) S := fun s _ ↦ by simp
    exact (hlin.congr hcongr (hcongr ht)).congr_deriv (by simp)
  · exact fun hz ↦ (isRiccatiSolOn_add_inv_of_linear hw₁ hz0 hz).1

/-! ### 3. Infinitesimal Weyl–Cartan cross-ratio invariance and Möbius superposition -/

/-- **Infinitesimal Weyl–Cartan cross-ratio invariance**: over any nontrivially normed field `𝕜`,
if `w₁, w₂, w₃, w₄ : 𝕜 → 𝕜` solve the same scalar Riccati equation `w' = a₀ + a₁ * w + a₂ * w ^ 2`
within `S` (with arbitrary, possibly discontinuous coefficients `a₀, a₁, a₂`) and satisfy
`w₁ t ≠ w₂ t` and `w₄ t ≠ w₃ t` at `t ∈ S`, then `s ↦ Field.crossRatio (w₁ s) (w₂ s) (w₃ s) (w₄ s)`
has derivative `0` within `S` at `t`. -/
theorem hasDerivWithinAt_crossRatio_of_isRiccatiSolOn {a₀ a₁ a₂ w₁ w₂ w₃ w₄ : 𝕜 → 𝕜}
    {S : Set 𝕜}
    (hw₁ : IsRiccatiSolOn a₀ a₁ a₂ w₁ S) (hw₂ : IsRiccatiSolOn a₀ a₁ a₂ w₂ S)
    (hw₃ : IsRiccatiSolOn a₀ a₁ a₂ w₃ S) (hw₄ : IsRiccatiSolOn a₀ a₁ a₂ w₄ S)
    {t : 𝕜} (ht : t ∈ S) (h₁₂ : w₁ t ≠ w₂ t) (h₄₃ : w₄ t ≠ w₃ t) :
    HasDerivWithinAt (fun s ↦ Field.crossRatio (w₁ s) (w₂ s) (w₃ s) (w₄ s)) 0 S t := by
  have hd₄₁ := hasDerivWithinAt_sub_of_isRiccatiSolOn hw₄ hw₁ ht
  have hd₂₃ := hasDerivWithinAt_sub_of_isRiccatiSolOn hw₂ hw₃ ht
  have hd₄₃ := hasDerivWithinAt_sub_of_isRiccatiSolOn hw₄ hw₃ ht
  have hd₂₁ := hasDerivWithinAt_sub_of_isRiccatiSolOn hw₂ hw₁ ht
  have hden : (w₄ t - w₃ t) * (w₂ t - w₁ t) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr h₄₃) (sub_ne_zero.mpr h₁₂.symm)
  have hfn : (fun s ↦ Field.crossRatio (w₁ s) (w₂ s) (w₃ s) (w₄ s)) =
      fun s ↦ ((w₄ s - w₁ s) * (w₂ s - w₃ s)) / ((w₄ s - w₃ s) * (w₂ s - w₁ s)) :=
    funext fun s ↦ Field.crossRatio_def (w₁ s) (w₂ s) (w₃ s) (w₄ s)
  rw [hfn]
  refine ((hd₄₁.fun_mul hd₂₃).div (hd₄₃.fun_mul hd₂₁) hden).congr_deriv ?_
  field_simp [hden]
  ring

/-- Global ordinary-derivative form of Weyl–Cartan cross-ratio invariance for four solutions of
`ODE.IsRiccatiSol`. -/
theorem hasDerivAt_crossRatio_of_isRiccatiSol {a₀ a₁ a₂ w₁ w₂ w₃ w₄ : 𝕜 → 𝕜}
    (hw₁ : IsRiccatiSol a₀ a₁ a₂ w₁) (hw₂ : IsRiccatiSol a₀ a₁ a₂ w₂)
    (hw₃ : IsRiccatiSol a₀ a₁ a₂ w₃) (hw₄ : IsRiccatiSol a₀ a₁ a₂ w₄)
    {t : 𝕜} (h₁₂ : w₁ t ≠ w₂ t) (h₄₃ : w₄ t ≠ w₃ t) :
    HasDerivAt (fun s ↦ Field.crossRatio (w₁ s) (w₂ s) (w₃ s) (w₄ s)) 0 t := by
  rw [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_crossRatio_of_isRiccatiSolOn
    (hw₁.isRiccatiSolOn Set.univ) (hw₂.isRiccatiSolOn Set.univ)
    (hw₃.isRiccatiSolOn Set.univ) (hw₄.isRiccatiSolOn Set.univ)
    (Set.mem_univ t) h₁₂ h₄₃

end NormedField

section Superposition

variable {K : Type*} [Field K]

/-- The **Möbius superposition**
`(w₁ * (w₂ - w₃) - c * w₃ * (w₂ - w₁)) / ((w₂ - w₃) - c * (w₂ - w₁))` recovering a fourth
trajectory from three reference trajectories `w₁, w₂, w₃` and cross-ratio parameter `c`. -/
def riccatiSuperposition (w₁ w₂ w₃ : K → K) (c : K) (t : K) : K :=
  (w₁ t * (w₂ t - w₃ t) - c * w₃ t * (w₂ t - w₁ t)) /
    ((w₂ t - w₃ t) - c * (w₂ t - w₁ t))

/-- Explicit defining formula for `ODE.riccatiSuperposition`. -/
theorem riccatiSuperposition_def (w₁ w₂ w₃ : K → K) (c : K) (t : K) :
    riccatiSuperposition w₁ w₂ w₃ c t =
      (w₁ t * (w₂ t - w₃ t) - c * w₃ t * (w₂ t - w₁ t)) /
        ((w₂ t - w₃ t) - c * (w₂ t - w₁ t)) := by rfl

/-- At cross-ratio parameter `c = 0`, `ODE.riccatiSuperposition` recovers the first trajectory `w₁`
whenever `w₂ t ≠ w₃ t`. -/
@[simp, grind =]
theorem riccatiSuperposition_zero {w₁ w₂ w₃ : K → K} {t : K} (h₂₃ : w₂ t ≠ w₃ t) :
    riccatiSuperposition w₁ w₂ w₃ 0 t = w₁ t := by
  have hsub : w₂ t - w₃ t ≠ 0 := sub_ne_zero.mpr h₂₃
  rw [riccatiSuperposition_def, zero_mul, zero_mul, sub_zero, sub_zero,
    mul_div_cancel_right₀ _ hsub]

/-- At cross-ratio parameter `c = 1`, `ODE.riccatiSuperposition` recovers the second trajectory `w₂`
whenever `w₁ t ≠ w₃ t`. -/
@[simp, grind =]
theorem riccatiSuperposition_one {w₁ w₂ w₃ : K → K} {t : K} (h₁₃ : w₁ t ≠ w₃ t) :
    riccatiSuperposition w₁ w₂ w₃ 1 t = w₂ t := by
  have hden : (w₂ t - w₃ t) - 1 * (w₂ t - w₁ t) ≠ 0 := by
    have heq : (w₂ t - w₃ t) - 1 * (w₂ t - w₁ t) = w₁ t - w₃ t := by ring
    rw [heq]
    exact sub_ne_zero.mpr h₁₃
  rw [riccatiSuperposition_def, div_eq_iff hden]
  ring

/-- Whenever `w₁ t ≠ w₃ t`, `w₂ t ≠ w₃ t`, and the Möbius denominator
`(w₂ t - w₃ t) - c * (w₂ t - w₁ t)` is nonzero, `riccatiSuperposition w₁ w₂ w₃ c t` is distinct
from `w₃ t`. -/
theorem riccatiSuperposition_ne_third {w₁ w₂ w₃ : K → K} {c t : K}
    (h₁₃ : w₁ t ≠ w₃ t) (h₂₃ : w₂ t ≠ w₃ t)
    (hden : (w₂ t - w₃ t) - c * (w₂ t - w₁ t) ≠ 0) :
    riccatiSuperposition w₁ w₂ w₃ c t ≠ w₃ t := by
  rw [riccatiSuperposition_def, ne_eq, div_eq_iff hden]
  intro heq
  have hprod : (w₁ t - w₃ t) * (w₂ t - w₃ t) = 0 := by linear_combination heq
  rcases mul_eq_zero.mp hprod with h₁ | h₂
  · exact h₁₃ (sub_eq_zero.mp h₁)
  · exact h₂₃ (sub_eq_zero.mp h₂)

/-- Evaluating `Field.crossRatio` on `(w₁ t, w₂ t, w₃ t, riccatiSuperposition w₁ w₂ w₃ c t)` returns
`c` whenever `w₁ t, w₂ t, w₃ t` are pairwise distinct and the Möbius denominator is nonzero. -/
theorem crossRatio_riccatiSuperposition {w₁ w₂ w₃ : K → K} {c t : K}
    (h₁₂ : w₁ t ≠ w₂ t) (h₁₃ : w₁ t ≠ w₃ t) (h₂₃ : w₂ t ≠ w₃ t)
    (hden : (w₂ t - w₃ t) - c * (w₂ t - w₁ t) ≠ 0) :
    Field.crossRatio (w₁ t) (w₂ t) (w₃ t) (riccatiSuperposition w₁ w₂ w₃ c t) = c := by
  have h₄₃ : riccatiSuperposition w₁ w₂ w₃ c t ≠ w₃ t :=
    riccatiSuperposition_ne_third h₁₃ h₂₃ hden
  have hden_cr : (riccatiSuperposition w₁ w₂ w₃ c t - w₃ t) * (w₂ t - w₁ t) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr h₄₃) (sub_ne_zero.mpr h₁₂.symm)
  rw [Field.crossRatio_def, div_eq_iff hden_cr, riccatiSuperposition_def]
  field_simp [hden]
  ring

/-- **Algebraic Möbius recovery from cross-ratio**: if `w₁ t, w₂ t, w₃ t` are pairwise distinct,
`w₄ t ≠ w₃ t`, and `Field.crossRatio (w₁ t) (w₂ t) (w₃ t) (w₄ t) = c`, then the Möbius denominator
`(w₂ t - w₃ t) - c * (w₂ t - w₁ t)` is automatically nonzero and
`w₄ t = riccatiSuperposition w₁ w₂ w₃ c t`. -/
theorem eq_riccatiSuperposition_of_crossRatio_eq {w₁ w₂ w₃ w₄ : K → K} {c t : K}
    (h₁₂ : w₁ t ≠ w₂ t) (h₁₃ : w₁ t ≠ w₃ t) (h₂₃ : w₂ t ≠ w₃ t) (h₄₃ : w₄ t ≠ w₃ t)
    (hcr : Field.crossRatio (w₁ t) (w₂ t) (w₃ t) (w₄ t) = c) :
    w₄ t = riccatiSuperposition w₁ w₂ w₃ c t := by
  have hden_cr : (w₄ t - w₃ t) * (w₂ t - w₁ t) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr h₄₃) (sub_ne_zero.mpr h₁₂.symm)
  have hlin : (w₄ t - w₁ t) * (w₂ t - w₃ t) = c * ((w₄ t - w₃ t) * (w₂ t - w₁ t)) := by
    rwa [Field.crossRatio_def, div_eq_iff hden_cr] at hcr
  have hden_sup : (w₂ t - w₃ t) - c * (w₂ t - w₁ t) ≠ 0 := by
    intro hzero
    have hmul : (w₄ t - w₃ t) * ((w₂ t - w₃ t) - c * (w₂ t - w₁ t)) = 0 := by
      rw [hzero, mul_zero]
    have hdiff : (w₃ t - w₁ t) * (w₂ t - w₃ t) = 0 := by linear_combination hlin - hmul
    rcases mul_eq_zero.mp hdiff with h₃₁ | h₂₃_eq
    · exact h₁₃ (sub_eq_zero.mp h₃₁).symm
    · exact h₂₃ (sub_eq_zero.mp h₂₃_eq)
  rw [riccatiSuperposition_def, eq_div_iff hden_sup]
  linear_combination hlin

end Superposition

/-! ### 4. Real Cole–Hopf disconjugacy correspondence and Weyl–Cartan constancy -/

section RealTheory

private lemma hasDerivWithinAt_integral_of_ordConnected {J : Set ℝ} (hJc : J.OrdConnected)
    {g : ℝ → ℝ} (hg : ContinuousOn g J) {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    HasDerivWithinAt (fun u ↦ ∫ s in t₀..u, g s) (g t) J t := by
  have hunion : J = (J ∩ Set.Ici t) ∪ (J ∩ Set.Iic t) :=
    Set.ext fun x ↦ ⟨fun hx ↦ (le_total t x).imp (⟨hx, ·⟩) (⟨hx, ·⟩), (·.elim And.left And.left)⟩
  have h_int : IntervalIntegrable g MeasureTheory.volume t₀ t :=
    (hg.mono (hJc.uIcc_subset ht₀ ht)).intervalIntegrable
  have h_sing : HasDerivWithinAt (fun u ↦ ∫ s in t₀..u, g s) (g t) {t} t := by
    rw [hasDerivWithinAt_iff_isLittleO]; simp [nhdsWithin_singleton]
  have h_icc {a b : ℝ} (hsub : Set.Icc a b ⊆ J) (hmem : t ∈ Set.Icc a b) :
      HasDerivWithinAt (fun u ↦ ∫ s in t₀..u, g s) (g t) (Set.Icc a b) t :=
    have hftc : Fact (t ∈ Set.Icc a b) := ⟨hmem⟩
    intervalIntegral.integral_hasDerivWithinAt_right h_int
      ((hg.mono hsub).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      ((hg t ht).mono hsub)
  have h_right : HasDerivWithinAt (fun u ↦ ∫ s in t₀..u, g s) (g t) (J ∩ Set.Ici t) t := by
    by_cases hex : ∃ b ∈ J, t < b
    · obtain ⟨b, hb, htb⟩ := hex
      exact ((h_icc (hJc.out ht hb) ⟨le_rfl, htb.le⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE htb)).mono Set.inter_subset_right
    · push Not at hex
      exact h_sing.mono fun x ⟨hxJ, htx⟩ ↦ Set.mem_singleton_iff.mpr (le_antisymm (hex x hxJ) htx)
  have h_left : HasDerivWithinAt (fun u ↦ ∫ s in t₀..u, g s) (g t) (J ∩ Set.Iic t) t := by
    by_cases hex : ∃ a ∈ J, a < t
    · obtain ⟨a, ha, hat⟩ := hex
      exact ((h_icc (hJc.out ha ht) ⟨hat.le, le_rfl⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE hat)).mono Set.inter_subset_right
    · push Not at hex
      exact h_sing.mono fun x ⟨hxJ, hxt⟩ ↦ Set.mem_singleton_iff.mpr (le_antisymm hxt (hex x hxJ))
  exact hunion ▸ h_right.union h_left

/-- The **Cole–Hopf exponential Sturm–Liouville reconstruction**
`u(t) = exp (-∫ s in t₀..t, w s / p s)` anchored at `t₀` associated to weight `p` and Riccati
trajectory `w`. -/
noncomputable def coleHopfSol (p w : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  Real.exp (-∫ s in t₀..t, w s / p s)

/-- Explicit defining formula for `ODE.coleHopfSol`. -/
theorem coleHopfSol_def (p w : ℝ → ℝ) (t₀ t : ℝ) :
    coleHopfSol p w t₀ t = Real.exp (-∫ s in t₀..t, w s / p s) := by rfl

/-- Evaluation of `ODE.coleHopfSol` at its anchor point `t₀`. -/
@[simp, grind =]
theorem coleHopfSol_self (p w : ℝ → ℝ) (t₀ : ℝ) : coleHopfSol p w t₀ t₀ = 1 := by
  simp [coleHopfSol_def]

/-- `ODE.coleHopfSol` is strictly positive everywhere on `ℝ`. -/
theorem coleHopfSol_pos (p w : ℝ → ℝ) (t₀ t : ℝ) : 0 < coleHopfSol p w t₀ t := Real.exp_pos _

/-- `ODE.coleHopfSol` is nowhere zero on `ℝ`. -/
theorem coleHopfSol_ne_zero (p w : ℝ → ℝ) (t₀ t : ℝ) : coleHopfSol p w t₀ t ≠ 0 :=
  (coleHopfSol_pos p w t₀ t).ne'

/-- First quasi-derivative law for `ODE.coleHopfSol`: on an order-connected interval `J ⊆ ℝ` where
`p` is continuous and nonvanishing and `w` is continuous, `coleHopfSol p w t₀` has derivative
`(-w t * coleHopfSol p w t₀ t) / p t` within `J` at every `t ∈ J`. -/
theorem hasDerivWithinAt_coleHopfSol {p w : ℝ → ℝ} {J : Set ℝ} (hJc : J.OrdConnected)
    (hp_cont : ContinuousOn p J) (hp_ne : ∀ t ∈ J, p t ≠ 0) (hw_cont : ContinuousOn w J)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    HasDerivWithinAt (coleHopfSol p w t₀)
      ((-w t * coleHopfSol p w t₀ t) / p t) J t := by
  have hg_cont : ContinuousOn (fun s ↦ w s / p s) J := hw_cont.div hp_cont hp_ne
  have hint := hasDerivWithinAt_integral_of_ordConnected hJc hg_cont ht₀ ht
  have hexp : HasDerivWithinAt (fun u ↦ Real.exp (-∫ s in t₀..u, w s / p s))
      (Real.exp (-∫ s in t₀..t, w s / p s) * -(w t / p t)) J t :=
    hint.neg.exp
  have hfn : coleHopfSol p w t₀ = fun u ↦ Real.exp (-∫ s in t₀..u, w s / p s) :=
    funext fun u ↦ coleHopfSol_def p w t₀ u
  rw [coleHopfSol_def p w t₀ t, hfn]
  exact hexp.congr_deriv (by ring)

/-- Second quasi-derivative law for `ODE.coleHopfSol`: if `w` solves `w' = q + p⁻¹ * w ^ 2` within
an order-connected interval `J ⊆ ℝ` and `p` is continuous and nonvanishing on `J`, then the
quasi-derivative `u₁(t) = -w(t) * coleHopfSol p w t₀ t` has derivative
`-(q t * coleHopfSol p w t₀ t)` within `J` at every `t ∈ J` (using `hw.continuousOn` with zero
extra continuity assumption on `w` or `q`). -/
theorem hasDerivWithinAt_neg_mul_coleHopfSol {p q w : ℝ → ℝ} {J : Set ℝ} (hJc : J.OrdConnected)
    (hp_cont : ContinuousOn p J) (hp_ne : ∀ t ∈ J, p t ≠ 0)
    (hw : IsRiccatiSolOn q 0 (fun t ↦ (p t)⁻¹) w J)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    HasDerivWithinAt (fun s ↦ -w s * coleHopfSol p w t₀ s)
      (-(q t * coleHopfSol p w t₀ t)) J t := by
  have hdu := hasDerivWithinAt_coleHopfSol hJc hp_cont hp_ne hw.continuousOn ht₀ ht
  have hpt : p t ≠ 0 := hp_ne t ht
  refine (((hw t ht).fun_neg).fun_mul hdu).congr_deriv ?_
  simp only [Pi.zero_apply, zero_mul, add_zero]
  field_simp [hpt]
  ring

/-- **Cole–Hopf Riccati-to-Sturm–Liouville correspondence**: on an order-connected interval
`J ⊆ ℝ` with `t₀ ∈ J`, `p` continuous and strictly positive on `J`, and `w` solving
`w' = q + p⁻¹ * w ^ 2` within `J`, the pair `u = coleHopfSol p w t₀` and
`u₁ = fun t ↦ -w t * coleHopfSol p w t₀ t` forms a strictly positive Sturm–Liouville solution on `J`
satisfying `u(t₀) = 1` and `-u₁(t) / u(t) = w(t)` for all `t ∈ J`. -/
theorem coleHopfSol_quasiDeriv_correspondence {p q w : ℝ → ℝ} {J : Set ℝ} (hJc : J.OrdConnected)
    (hp_cont : ContinuousOn p J) (hp_pos : ∀ t ∈ J, 0 < p t)
    (hw : IsRiccatiSolOn q 0 (fun t ↦ (p t)⁻¹) w J) {t₀ : ℝ} (ht₀ : t₀ ∈ J) :
    coleHopfSol p w t₀ t₀ = 1 ∧
      ∀ t ∈ J,
        0 < coleHopfSol p w t₀ t ∧
        HasDerivWithinAt (coleHopfSol p w t₀)
          ((-w t * coleHopfSol p w t₀ t) / p t) J t ∧
        HasDerivWithinAt (fun s ↦ -w s * coleHopfSol p w t₀ s)
          (-(q t * coleHopfSol p w t₀ t)) J t ∧
        -(-w t * coleHopfSol p w t₀ t) / coleHopfSol p w t₀ t = w t := by
  have hp_ne : ∀ t ∈ J, p t ≠ 0 := fun t ht ↦ (hp_pos t ht).ne'
  refine ⟨coleHopfSol_self p w t₀, fun t ht ↦ ⟨coleHopfSol_pos p w t₀ t,
    hasDerivWithinAt_coleHopfSol hJc hp_cont hp_ne hw.continuousOn ht₀ ht,
    hasDerivWithinAt_neg_mul_coleHopfSol hJc hp_cont hp_ne hw ht₀ ht, ?_⟩⟩
  have hu_ne : coleHopfSol p w t₀ t ≠ 0 := coleHopfSol_ne_zero p w t₀ t
  field_simp [hu_ne]

/-- **Riccati Disconjugacy Equivalence (positive Sturm–Liouville form)**: on any nonempty
order-connected interval `J ⊆ ℝ` with `p` continuous and strictly positive on `J` (and arbitrary
potential `q`), the Sturm–Liouville system `u' = u₁ / p`, `u₁' = -q * u` admits a strictly positive
solution on `J` if and only if the scalar Riccati equation `w' = q + p⁻¹ * w ^ 2` admits a solution
on `J`. -/
theorem exists_pos_quasiDeriv_iff_exists_isRiccatiSolOn {p q : ℝ → ℝ} {J : Set ℝ}
    (hJc : J.OrdConnected) (hJne : J.Nonempty)
    (hp_cont : ContinuousOn p J) (hp_pos : ∀ t ∈ J, 0 < p t) :
    (∃ u u₁ : ℝ → ℝ, ∀ t ∈ J,
      0 < u t ∧ HasDerivWithinAt u (u₁ t / p t) J t ∧ HasDerivWithinAt u₁ (-(q t * u t)) J t) ↔
    ∃ w : ℝ → ℝ, IsRiccatiSolOn q 0 (fun t ↦ (p t)⁻¹) w J := by
  constructor
  · rintro ⟨u, u₁, hu⟩
    exact ⟨fun t ↦ -u₁ t / u t, isRiccatiSolOn_neg_div_of_quasiDeriv
      (fun t ht ↦ (hp_pos t ht).ne') (fun t ht ↦ (hu t ht).1.ne')
      (fun t ht ↦ (hu t ht).2.1) (fun t ht ↦ (hu t ht).2.2)⟩
  · rintro ⟨w, hw⟩
    obtain ⟨t₀, ht₀⟩ := hJne
    have hcorr := (coleHopfSol_quasiDeriv_correspondence hJc hp_cont hp_pos hw ht₀).2
    exact ⟨coleHopfSol p w t₀, fun s ↦ -w s * coleHopfSol p w t₀ s,
      fun t ht ↦ ⟨(hcorr t ht).1, (hcorr t ht).2.1, (hcorr t ht).2.2.1⟩⟩

private lemma exists_ne_zero_quasiDeriv_iff_exists_pos_quasiDeriv {p q : ℝ → ℝ} {J : Set ℝ}
    (hJc : J.OrdConnected) :
    (∃ u u₁ : ℝ → ℝ, ∀ t ∈ J,
      u t ≠ 0 ∧ HasDerivWithinAt u (u₁ t / p t) J t ∧ HasDerivWithinAt u₁ (-(q t * u t)) J t) ↔
    (∃ u u₁ : ℝ → ℝ, ∀ t ∈ J,
      0 < u t ∧ HasDerivWithinAt u (u₁ t / p t) J t ∧ HasDerivWithinAt u₁ (-(q t * u t)) J t) := by
  constructor
  · rintro ⟨u, u₁, hu⟩
    have hu_cont : ContinuousOn u J := fun t ht ↦ (hu t ht).2.1.continuousWithinAt
    rcases hJc.isPreconnected.mapsTo_Ioi_or_Iio hu_cont (fun t ht ↦ (hu t ht).1) with hpos | hneg
    · exact ⟨u, u₁, fun t ht ↦ ⟨hpos ht, (hu t ht).2⟩⟩
    · refine ⟨-u, -u₁, fun t ht ↦ ⟨neg_pos.mpr (hneg ht), ?_, ?_⟩⟩
      · exact (hu t ht).2.1.neg.congr_deriv (by simp [neg_div])
      · exact (hu t ht).2.2.neg.congr_deriv (by simp)
  · rintro ⟨u, u₁, hu⟩
    exact ⟨u, u₁, fun t ht ↦ ⟨(hu t ht).1.ne', (hu t ht).2⟩⟩

/-- **Riccati Disconjugacy Equivalence (nonvanishing Sturm–Liouville form)**: on any nonempty
order-connected interval `J ⊆ ℝ` with `p` continuous and strictly positive on `J`, the
Sturm–Liouville system admits a nowhere-vanishing solution `u` on `J` if and only if the scalar
Riccati equation `w' = q + p⁻¹ * w ^ 2` admits a solution on `J`. -/
theorem exists_ne_zero_quasiDeriv_iff_exists_isRiccatiSolOn {p q : ℝ → ℝ} {J : Set ℝ}
    (hJc : J.OrdConnected) (hJne : J.Nonempty)
    (hp_cont : ContinuousOn p J) (hp_pos : ∀ t ∈ J, 0 < p t) :
    (∃ u u₁ : ℝ → ℝ, ∀ t ∈ J,
      u t ≠ 0 ∧ HasDerivWithinAt u (u₁ t / p t) J t ∧ HasDerivWithinAt u₁ (-(q t * u t)) J t) ↔
    ∃ w : ℝ → ℝ, IsRiccatiSolOn q 0 (fun t ↦ (p t)⁻¹) w J :=
  (exists_ne_zero_quasiDeriv_iff_exists_pos_quasiDeriv hJc).trans
    (exists_pos_quasiDeriv_iff_exists_isRiccatiSolOn hJc hJne hp_cont hp_pos)

/-- Specialization of the Riccati disconjugacy equivalence to a compact interval `[a, b]`
(`a ≤ b`): a strictly positive Sturm–Liouville solution exists on `[a, b]` if and only if
`w' = q + p⁻¹ * w ^ 2` admits a solution on `[a, b]`. -/
theorem exists_pos_quasiDeriv_Icc_iff_exists_isRiccatiSolOn {p q : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hp_cont : ContinuousOn p (Set.Icc a b)) (hp_pos : ∀ t ∈ Set.Icc a b, 0 < p t) :
    (∃ u u₁ : ℝ → ℝ, ∀ t ∈ Set.Icc a b, 0 < u t ∧
      HasDerivWithinAt u (u₁ t / p t) (Set.Icc a b) t ∧
      HasDerivWithinAt u₁ (-(q t * u t)) (Set.Icc a b) t) ↔
    ∃ w : ℝ → ℝ, IsRiccatiSolOn q 0 (fun t ↦ (p t)⁻¹) w (Set.Icc a b) :=
  exists_pos_quasiDeriv_iff_exists_isRiccatiSolOn Set.ordConnected_Icc
    (Set.nonempty_Icc.mpr hab) hp_cont hp_pos

/-- Compact-interval nonvanishing Riccati disconjugacy equivalence on `[a, b]` (`a ≤ b`). -/
theorem exists_ne_zero_quasiDeriv_Icc_iff_exists_isRiccatiSolOn {p q : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hp_cont : ContinuousOn p (Set.Icc a b)) (hp_pos : ∀ t ∈ Set.Icc a b, 0 < p t) :
    (∃ u u₁ : ℝ → ℝ, ∀ t ∈ Set.Icc a b, u t ≠ 0 ∧
      HasDerivWithinAt u (u₁ t / p t) (Set.Icc a b) t ∧
      HasDerivWithinAt u₁ (-(q t * u t)) (Set.Icc a b) t) ↔
    ∃ w : ℝ → ℝ, IsRiccatiSolOn q 0 (fun t ↦ (p t)⁻¹) w (Set.Icc a b) :=
  exists_ne_zero_quasiDeriv_iff_exists_isRiccatiSolOn Set.ordConnected_Icc
    (Set.nonempty_Icc.mpr hab) hp_cont hp_pos

/-- **Weyl–Cartan Cross-Ratio Invariance**: on any convex subset `J ⊆ ℝ` (including singletons,
open, half-open, closed, or unbounded intervals, with zero `UniqueDiffOn` or coefficient-continuity
hypotheses), if `w₁, w₂, w₃, w₄ : ℝ → ℝ` solve the scalar Riccati equation
`w' = a₀ + a₁ * w + a₂ * w ^ 2` within `J` and satisfy `w₁ t ≠ w₂ t` and `w₄ t ≠ w₃ t` for all
`t ∈ J`, then their affine cross-ratio `Field.crossRatio (w₁ t) (w₂ t) (w₃ t) (w₄ t)` is constant
across all `t₀, t ∈ J`. -/
theorem crossRatio_eq_of_isRiccatiSolOn {a₀ a₁ a₂ w₁ w₂ w₃ w₄ : ℝ → ℝ} {J : Set ℝ}
    (hJ : Convex ℝ J)
    (hw₁ : IsRiccatiSolOn a₀ a₁ a₂ w₁ J) (hw₂ : IsRiccatiSolOn a₀ a₁ a₂ w₂ J)
    (hw₃ : IsRiccatiSolOn a₀ a₁ a₂ w₃ J) (hw₄ : IsRiccatiSolOn a₀ a₁ a₂ w₄ J)
    (h₁₂ : ∀ t ∈ J, w₁ t ≠ w₂ t) (h₄₃ : ∀ t ∈ J, w₄ t ≠ w₃ t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    Field.crossRatio (w₁ t) (w₂ t) (w₃ t) (w₄ t) =
      Field.crossRatio (w₁ t₀) (w₂ t₀) (w₃ t₀) (w₄ t₀) := by
  have hd : ∀ s ∈ J, HasDerivWithinAt
      (fun u ↦ Field.crossRatio (w₁ u) (w₂ u) (w₃ u) (w₄ u)) 0 J s :=
    fun s hs ↦ hasDerivWithinAt_crossRatio_of_isRiccatiSolOn hw₁ hw₂ hw₃ hw₄ hs
      (h₁₂ s hs) (h₄₃ s hs)
  have h := hJ.norm_image_sub_le_of_norm_hasDerivWithin_le hd (C := 0)
    (fun _ _ ↦ norm_zero.le) ht₀ ht
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at h

/-- Global Weyl–Cartan cross-ratio invariance on `ℝ` for four global Riccati solutions. -/
theorem crossRatio_eq_of_isRiccatiSol {a₀ a₁ a₂ w₁ w₂ w₃ w₄ : ℝ → ℝ}
    (hw₁ : IsRiccatiSol a₀ a₁ a₂ w₁) (hw₂ : IsRiccatiSol a₀ a₁ a₂ w₂)
    (hw₃ : IsRiccatiSol a₀ a₁ a₂ w₃) (hw₄ : IsRiccatiSol a₀ a₁ a₂ w₄)
    (h₁₂ : ∀ t : ℝ, w₁ t ≠ w₂ t) (h₄₃ : ∀ t : ℝ, w₄ t ≠ w₃ t)
    (t₀ t : ℝ) :
    Field.crossRatio (w₁ t) (w₂ t) (w₃ t) (w₄ t) =
      Field.crossRatio (w₁ t₀) (w₂ t₀) (w₃ t₀) (w₄ t₀) :=
  crossRatio_eq_of_isRiccatiSolOn convex_univ
    (hw₁.isRiccatiSolOn Set.univ) (hw₂.isRiccatiSolOn Set.univ)
    (hw₃.isRiccatiSolOn Set.univ) (hw₄.isRiccatiSolOn Set.univ)
    (fun s _ ↦ h₁₂ s) (fun s _ ↦ h₄₃ s) (Set.mem_univ t₀) (Set.mem_univ t)

/-- **Weyl–Cartan Nonlinear Superposition Principle**: on a convex interval `J ⊆ ℝ`, any solution
`w₄` of `w' = a₀ + a₁ * w + a₂ * w ^ 2` distinct from `w₃` on `J` is recovered algebraically at
every `t ∈ J` by `ODE.riccatiSuperposition` from three pairwise distinct solutions `w₁, w₂, w₃` on
`J` and the single initial cross-ratio `c = Field.crossRatio (w₁ t₀) (w₂ t₀) (w₃ t₀) (w₄ t₀)`. -/
theorem eq_riccatiSuperposition_of_isRiccatiSolOn {a₀ a₁ a₂ w₁ w₂ w₃ w₄ : ℝ → ℝ} {J : Set ℝ}
    (hJ : Convex ℝ J)
    (hw₁ : IsRiccatiSolOn a₀ a₁ a₂ w₁ J) (hw₂ : IsRiccatiSolOn a₀ a₁ a₂ w₂ J)
    (hw₃ : IsRiccatiSolOn a₀ a₁ a₂ w₃ J) (hw₄ : IsRiccatiSolOn a₀ a₁ a₂ w₄ J)
    (h₁₂ : ∀ t ∈ J, w₁ t ≠ w₂ t) (h₁₃ : ∀ t ∈ J, w₁ t ≠ w₃ t)
    (h₂₃ : ∀ t ∈ J, w₂ t ≠ w₃ t) (h₄₃ : ∀ t ∈ J, w₄ t ≠ w₃ t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    w₄ t = riccatiSuperposition w₁ w₂ w₃
      (Field.crossRatio (w₁ t₀) (w₂ t₀) (w₃ t₀) (w₄ t₀)) t :=
  eq_riccatiSuperposition_of_crossRatio_eq (h₁₂ t ht) (h₁₃ t ht) (h₂₃ t ht) (h₄₃ t ht)
    (crossRatio_eq_of_isRiccatiSolOn hJ hw₁ hw₂ hw₃ hw₄ h₁₂ h₄₃ ht₀ ht)

/-! ### 5. Domain-authentic Riccati witnesses, `TauCeti` curvature bridge, and finite-time blowup -/

/-- For every constant sectional curvature `κ : ℝ`, `TauCeti.curvatureCotangent κ` solves the
scalar Riccati equation `w' = -κ - w ^ 2` on `{t : ℝ | TauCeti.curvatureSine κ t ≠ 0}`. -/
theorem isRiccatiSolOn_curvatureCotangent (κ : ℝ) :
    IsRiccatiSolOn (fun _ ↦ -κ) 0 (-1) (TauCeti.curvatureCotangent κ)
      {t : ℝ | TauCeti.curvatureSine κ t ≠ 0} := fun t ht ↦
  (TauCeti.hasDerivAt_curvatureCotangent ht).hasDerivWithinAt.congr_deriv
    (by simp only [Pi.zero_apply, Pi.neg_apply, Pi.one_apply]; ring)

/-- `Real.tan` solves the scalar Riccati equation `w' = 1 + w ^ 2` on its regular open interval
`(-π / 2, π / 2)`. -/
theorem isRiccatiSolOn_tan :
    IsRiccatiSolOn 1 0 1 Real.tan (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
  intro t ht
  refine (Real.hasDerivAt_tan_of_mem_Ioo ht).hasDerivWithinAt.congr_deriv ?_
  have hcos : Real.cos t ≠ 0 := (Real.cos_pos_of_mem_Ioo ht).ne'
  rw [Real.tan_eq_sin_div_cos]
  simp only [Pi.one_apply, Pi.zero_apply, zero_mul, add_zero]
  field_simp [hcos]
  linear_combination -(Real.sin_sq_add_cos_sq t)

/-- **Finite-time Riccati blowup and failure of disconjugacy on `[0, π]`**: the scalar Riccati
equation `w' = 1 + w ^ 2` admits no solution on the compact interval `[0, π]`, witnessing that
`u'' + u = 0` (`p = 1`, `q = 1`) fails to be disconjugate on `[0, π]`. -/
theorem not_exists_isRiccatiSolOn_one_zero_one_Icc_pi :
    ¬ ∃ w : ℝ → ℝ, IsRiccatiSolOn 1 0 1 w (Set.Icc 0 Real.pi) := by
  rintro ⟨w, hw⟩
  have hpi : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, hpi⟩
  have hpi_mem : Real.pi ∈ Set.Icc 0 Real.pi := ⟨hpi, le_rfl⟩
  have hp_pos : ∀ t ∈ Set.Icc 0 Real.pi, (0 : ℝ) < (1 : ℝ → ℝ) t := fun _ _ ↦ zero_lt_one
  have hw' : IsRiccatiSolOn 1 0 (fun t ↦ ((1 : ℝ → ℝ) t)⁻¹) w (Set.Icc 0 Real.pi) :=
    hw.congr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ inv_one.symm) (fun _ _ ↦ rfl)
  have hcorr :=
    (coleHopfSol_quasiDeriv_correspondence (p := 1) Set.ordConnected_Icc continuousOn_const
      hp_pos hw' h0_mem).2
  set u := coleHopfSol (1 : ℝ → ℝ) w 0
  set u₁ := fun s ↦ -w s * coleHopfSol (1 : ℝ → ℝ) w 0 s
  have hW_deriv : ∀ t ∈ Set.Icc 0 Real.pi,
      HasDerivWithinAt (fun s ↦ u s * Real.cos s - u₁ s * Real.sin s) 0
        (Set.Icc 0 Real.pi) t := by
    intro t ht
    have hdu : HasDerivWithinAt u (u₁ t) (Set.Icc 0 Real.pi) t := by
      refine (hcorr t ht).2.1.congr_deriv ?_
      simp [u, u₁]
    have hdu₁ : HasDerivWithinAt u₁ (-u t) (Set.Icc 0 Real.pi) t := by
      refine (hcorr t ht).2.2.1.congr_deriv ?_
      simp [u]
    have hdcos := (Real.hasDerivAt_cos t).hasDerivWithinAt (s := Set.Icc 0 Real.pi)
    have hdsin := (Real.hasDerivAt_sin t).hasDerivWithinAt (s := Set.Icc 0 Real.pi)
    refine ((hdu.fun_mul hdcos).sub (hdu₁.fun_mul hdsin)).congr_deriv ?_
    ring
  have hW_const :
      u Real.pi * Real.cos Real.pi - u₁ Real.pi * Real.sin Real.pi =
        u 0 * Real.cos 0 - u₁ 0 * Real.sin 0 := by
    have h := (convex_Icc 0 Real.pi).norm_image_sub_le_of_norm_hasDerivWithin_le hW_deriv
      (C := 0) (fun _ _ ↦ norm_zero.le) h0_mem hpi_mem
    rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  simp only [Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero, mul_neg, mul_one, mul_zero,
    sub_zero] at hW_const
  have hu0 : 0 < u 0 := (hcorr 0 h0_mem).1
  have hupi : 0 < u Real.pi := (hcorr Real.pi hpi_mem).1
  linarith

/-- `-Real.tanh` solves the global Riccati equation `w' = -1 + w ^ 2` on `ℝ` (`u'' - u = 0`). -/
theorem isRiccatiSol_neg_tanh :
    IsRiccatiSol (-1) 0 1 (fun t ↦ -Real.tanh t) := by
  intro t
  have hcosh : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  refine (Real.hasDerivAt_tanh t).neg.congr_deriv ?_
  simp only [Pi.neg_apply, Pi.one_apply, Pi.zero_apply]
  have htanh : 1 / Real.cosh t ^ 2 = 1 - Real.tanh t ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hcosh]
    exact (Real.cosh_sq_sub_sinh_sq t).symm
  rw [htanh]
  ring

/-- Constant equilibrium solutions `w ≡ 1` and `w ≡ -1` of `w' = -1 + w ^ 2` on `ℝ`. -/
theorem isRiccatiSol_const_one_and_neg_one :
    IsRiccatiSol (𝕜 := ℝ) (-1) 0 1 1 ∧ IsRiccatiSol (𝕜 := ℝ) (-1) 0 1 (-1) :=
  ⟨fun t ↦ (hasDerivAt_const t (1 : ℝ)).congr_deriv (by norm_num),
    fun t ↦ (hasDerivAt_const t (-1 : ℝ)).congr_deriv (by norm_num)⟩

/-- For every shift `c : ℝ`, `t ↦ (t + c)⁻¹` solves `w' = -w ^ 2` on `{t : ℝ | t + c ≠ 0}`. -/
theorem isRiccatiSolOn_inv_add_const (c : ℝ) :
    IsRiccatiSolOn 0 0 (-1) (fun t ↦ (t + c)⁻¹) {t : ℝ | t + c ≠ 0} := fun t (ht : t + c ≠ 0) ↦
  (((hasDerivAt_id t).add_const c).inv ht).hasDerivWithinAt.congr_deriv
    (by simp only [id_eq, Pi.zero_apply, Pi.neg_apply, Pi.one_apply]; field_simp [ht]; ring)

/-- Explicit four-solution cross-ratio witness on `[0, ∞)`: the four pairwise distinct solutions
`0`, `(t + 1)⁻¹`, `(t + 2)⁻¹`, `(t + 3)⁻¹` of `w' = -w ^ 2` on `Set.Ici (0 : ℝ)` have constant
harmonic cross-ratio `-1` at every `t ≥ 0`. -/
theorem crossRatio_inv_add_const_Ici :
    IsRiccatiSolOn (𝕜 := ℝ) 0 0 (-1) (fun _ ↦ 0) (Set.Ici 0) ∧
    IsRiccatiSolOn (𝕜 := ℝ) 0 0 (-1) (fun t ↦ (t + 1)⁻¹) (Set.Ici 0) ∧
    IsRiccatiSolOn (𝕜 := ℝ) 0 0 (-1) (fun t ↦ (t + 2)⁻¹) (Set.Ici 0) ∧
    IsRiccatiSolOn (𝕜 := ℝ) 0 0 (-1) (fun t ↦ (t + 3)⁻¹) (Set.Ici 0) ∧
    ∀ t ∈ Set.Ici (0 : ℝ),
      List.Pairwise (· ≠ ·) [(0 : ℝ), (t + 1)⁻¹, (t + 2)⁻¹, (t + 3)⁻¹] ∧
      Field.crossRatio (0 : ℝ) (t + 1)⁻¹ (t + 2)⁻¹ (t + 3)⁻¹ = -1 := by
  have hw0 : IsRiccatiSolOn (𝕜 := ℝ) 0 0 (-1) (fun _ ↦ 0) (Set.Ici 0) := fun t _ ↦
    (hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) (0 : ℝ)).congr_deriv (by norm_num)
  have hwc (c : ℝ) (hc : 0 < c) :
      IsRiccatiSolOn (𝕜 := ℝ) 0 0 (-1) (fun t ↦ (t + c)⁻¹) (Set.Ici 0) :=
    (isRiccatiSolOn_inv_add_const c).mono fun t (ht : 0 ≤ t) ↦ show t + c ≠ 0 by linarith
  have hw1 := hwc 1 zero_lt_one
  have hw2 := hwc 2 zero_lt_two
  have hw3 := hwc 3 (by norm_num)
  have h0c : ∀ c > (0 : ℝ), ∀ s ∈ Set.Ici (0 : ℝ), (0 : ℝ) ≠ (s + c)⁻¹ :=
    fun c hc s (hs : 0 ≤ s) ↦ (inv_pos.mpr (by linarith)).ne
  have hcc : ∀ {c₁ c₂ : ℝ}, c₁ ≠ c₂ → ∀ s : ℝ, (s + c₁)⁻¹ ≠ (s + c₂)⁻¹ :=
    fun hne s ↦ inv_inj.not.mpr fun h ↦ hne (add_left_cancel h)
  refine ⟨hw0, hw1, hw2, hw3, fun t ht ↦ ⟨?_, ?_⟩⟩
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true]
    exact ⟨⟨h0c 1 zero_lt_one t ht, h0c 2 zero_lt_two t ht, h0c 3 (by norm_num) t ht⟩,
      ⟨hcc (by norm_num) t, hcc (by norm_num) t⟩, hcc (by norm_num) t, fun _ ↦ False.elim⟩
  · have hcr := crossRatio_eq_of_isRiccatiSolOn (convex_Ici 0) hw0 hw1 hw2 hw3
      (h0c 1 zero_lt_one) (fun s _ ↦ hcc (by norm_num) s) Set.self_mem_Ici ht
    rw [hcr, Field.crossRatio_def]
    norm_num

/-- Non-tautology witness: the identity function `id : ℝ → ℝ` does not solve `w' = w ^ 2`. -/
theorem not_isRiccatiSol_zero_zero_one_id :
    ¬ IsRiccatiSol (𝕜 := ℝ) 0 0 1 id := by
  intro h
  have hd0 := h 0
  have hd1 : HasDerivAt (id : ℝ → ℝ) 1 0 := hasDerivAt_id 0
  have heq := hd1.unique hd0
  norm_num at heq

/-- Positive and negative `[Nontrivial]` witnesses for `ODE.IsRiccatiSol` on `ℝ`. -/
theorem exists_isRiccatiSol_and_not_isRiccatiSol :
    (∃ w : ℝ → ℝ, IsRiccatiSol (-1) 0 1 w) ∧
    (∃ w : ℝ → ℝ, ¬ IsRiccatiSol 0 0 1 w) :=
  ⟨⟨fun t ↦ -Real.tanh t, isRiccatiSol_neg_tanh⟩, ⟨id, not_isRiccatiSol_zero_zero_one_id⟩⟩

end RealTheory

end ODE

end
