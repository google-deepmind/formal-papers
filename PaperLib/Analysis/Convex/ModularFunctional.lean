/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Convex Modular Functionals and Luxemburg--Orlicz Duality

Theory of extended-nonnegative-real grounded convex modular functionals `ρ : V → ℝ≥0∞` on real
vector spaces `V` (`ρ 0 = 0` and segment convexity), modular cones and Luxemburg gauges,
symmetric modular submodules and Luxemburg/Orlicz seminormed spaces, Fenchel--Moreau biconjugation
for dual pairings `B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ`, fundamental Luxemburg--Orlicz pairing inequalities and
dual operator-norm identities, and sharpness of the factor-two Orlicz--Luxemburg comparison on the
real quadratic modular, proved under standard Lean axioms.

## Main declarations

* `Convex.modularDomain`, `Convex.symmetrization`, `Convex.modularCone`,
  `Convex.luxemburgFunctional`, `Convex.IsLeftContinuous`, `Convex.IsGroundedConvex`,
  `Convex.IsPosHomogeneous`, `Convex.HasDelta2`, `Convex.HasNabla2`, `Convex.convexConjugate`,
  `Convex.orliczFunctional`.
* `ConvexOn.add_smul_add_sub_smul_le`, `Convex.IsGroundedConvex.add_smul_add_sub_smul_le`,
  `Convex.IsGroundedConvex.convex_epigraph`, `Convex.IsGroundedConvex.convex_modularDomain`,
  `Convex.IsGroundedConvex.mono_smul`, `Convex.IsGroundedConvex.mem_modularCone_iff`,
  `Convex.IsGroundedConvex.luxemburgFunctional_lt_top_iff`,
  `Convex.IsGroundedConvex.luxemburgFunctional_smul`,
  `Convex.IsGroundedConvex.luxemburgFunctional_add_le`,
  `Convex.IsGroundedConvex.luxemburgFunctional_le_one_add`,
  `Convex.IsGroundedConvex.le_one_iff_luxemburgFunctional_le_one`,
  `Convex.IsGroundedConvex.isLeftContinuous_of_lowerSemicontinuous`.
* `Convex.IsGroundedConvex.modularConeSubmodule`, `Convex.IsGroundedConvex.luxemburgSeminorm`,
  `Convex.IsGroundedConvex.LuxemburgModule`, `Convex.IsGroundedConvex.orliczSeminorm`,
  `Convex.IsGroundedConvex.OrliczModule`.
* `Convex.IsGroundedConvex.convexConjugate_isGroundedConvex`,
  `Convex.lowerSemicontinuous_convexConjugate`,
  `Convex.lowerSemicontinuous_convexConjugate_flip`,
  `Convex.IsGroundedConvex.convexConjugate_convexConjugate_eq`.
* `Convex.orliczFunctional_le_two_mul_luxemburgFunctional`,
  `Convex.IsGroundedConvex.pairing_le_luxemburgFunctional_mul_orliczFunctional`,
  `Convex.IsGroundedConvex.mem_modularCone_iff_orliczFunctional_lt_top`,
  `Convex.IsGroundedConvex.luxemburgFunctional_le_orliczFunctional`,
  `Convex.IsGroundedConvex.pairing_le_orliczFunctional_mul_luxemburgFunctional`,
  `Convex.IsGroundedConvex.toLuxemburgCLM`, `Convex.IsGroundedConvex.toOrliczCLM`,
  `Convex.IsGroundedConvex.orliczFunctional_dual_eq_opNorm`,
  `Convex.IsGroundedConvex.luxemburgFunctional_dual_eq_opNorm`.
* `Convex.quadraticModular`, `Convex.isGroundedConvex_quadraticModular`,
  `Convex.not_isPosHomogeneous_one_quadraticModular`, `Convex.convexConjugate_quadraticModular`,
  `Convex.luxemburgFunctional_quadraticModular`, `Convex.orliczFunctional_quadraticModular`,
  `Convex.orliczFunctional_quadraticModular_eq_two_mul_luxemburgFunctional`.

## References

* Simon Puchert, Marcel Schmidt, *Nonlinear resistance forms*, arXiv:2507.03426 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace ConvexOn

/-- Midpoint-contraction inequality for globally convex real-valued functions: for `|c| ≤ 1`,
`f (x + c • y) + f (x - c • y) ≤ f (x + y) + f (x - y)`. -/
theorem add_smul_add_sub_smul_le {V : Type*} [AddCommGroup V] [Module ℝ V] {f : V → ℝ}
    (hf : ConvexOn ℝ univ f) (x y : V) {c : ℝ} (hc : |c| ≤ 1) :
    f (x + c • y) + f (x - c • y) ≤ f (x + y) + f (x - y) := by
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp hc
  set t : ℝ := (1 + c) / 2; set s : ℝ := (1 - c) / 2
  have ht : 0 ≤ t := by simp only [t]; linarith
  have hs : 0 ≤ s := by simp only [s]; linarith
  have hts : t + s = 1 := by simp [t, s]; ring
  have hp : x + c • y = t • (x + y) + s • (x - y) := by simp only [t, s]; module
  have hm : x - c • y = s • (x + y) + t • (x - y) := by simp only [t, s]; module
  have h1 := hf.2 (mem_univ (x + y)) (mem_univ (x - y)) ht hs hts
  have h2 := hf.2 (mem_univ (x + y)) (mem_univ (x - y)) hs ht (by linarith)
  rw [← hp, smul_eq_mul, smul_eq_mul] at h1; rw [← hm, smul_eq_mul, smul_eq_mul] at h2
  calc f (x + c • y) + f (x - c • y)
    _ ≤ (t * f (x + y) + s * f (x - y)) + (s * f (x + y) + t * f (x - y)) := add_le_add h1 h2
    _ = (t + s) * f (x + y) + (t + s) * f (x - y) := by ring
    _ = f (x + y) + f (x - y) := by rw [hts, one_mul, one_mul]

end ConvexOn

namespace Convex

/-! ### 1. Core Definitions and Basic Predicate API -/

section CoreDefs

/-- The effective domain `{x | ρ x < ⊤}` where `ρ : V → ℝ≥0∞` takes finite values. -/
def modularDomain {V : Type*} (ρ : V → ℝ≥0∞) : Set V := {x | ρ x < ⊤}

/-- Definitional expansion of `Convex.modularDomain`. -/
theorem modularDomain_def {V : Type*} (ρ : V → ℝ≥0∞) :
    modularDomain ρ = {x | ρ x < ⊤} := by rfl

@[simp, grind =]
theorem mem_modularDomain_iff {V : Type*} (ρ : V → ℝ≥0∞) (x : V) :
    x ∈ modularDomain ρ ↔ ρ x < ⊤ := by rfl

/-- Membership in `modularDomain ρ` expressed via `≠ ⊤`. -/
theorem mem_modularDomain_iff_ne_top {V : Type*} (ρ : V → ℝ≥0∞) (x : V) :
    x ∈ modularDomain ρ ↔ ρ x ≠ ⊤ := lt_top_iff_ne_top (a := ρ x)

/-- Even symmetrization `x ↦ (1 / 2) * (ρ x + ρ (-x))` of a functional `ρ : V → ℝ≥0∞`. -/
def symmetrization {V : Type*} [Neg V] (ρ : V → ℝ≥0∞) (x : V) : ℝ≥0∞ :=
  (1 / 2 : ℝ≥0∞) * (ρ x + ρ (-x))

/-- Definitional expansion of `Convex.symmetrization`. -/
theorem symmetrization_def {V : Type*} [Neg V] (ρ : V → ℝ≥0∞) :
    symmetrization ρ = fun x ↦ (1 / 2 : ℝ≥0∞) * (ρ x + ρ (-x)) := by rfl

@[simp, grind =]
theorem symmetrization_apply {V : Type*} [Neg V] (ρ : V → ℝ≥0∞) (x : V) :
    symmetrization ρ x = (1 / 2 : ℝ≥0∞) * (ρ x + ρ (-x)) := by rfl

/-- Symmetrization is invariant under negation. -/
theorem symmetrization_neg {V : Type*} [InvolutiveNeg V] (ρ : V → ℝ≥0∞) (x : V) :
    symmetrization ρ (-x) = symmetrization ρ x := by simp [add_comm]

/-- A symmetric functional coincides with its symmetrization. -/
theorem symmetrization_eq_self {V : Type*} [Neg V] {ρ : V → ℝ≥0∞}
    (hsym : ∀ x, ρ (-x) = ρ x) (x : V) : symmetrization ρ x = ρ x := by
  rw [symmetrization_apply, hsym x, ← two_mul, ← mul_assoc,
    ENNReal.div_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- The modular cone `{x | ρ (α • x) → 0 as α → 0⁺}` of a functional `ρ : V → ℝ≥0∞`. -/
def modularCone {V : Type*} [SMul ℝ V] (ρ : V → ℝ≥0∞) : Set V :=
  {x | Tendsto (fun α : ℝ ↦ ρ (α • x)) (nhdsWithin 0 (Ioi 0)) (nhds 0)}

/-- Definitional expansion of `Convex.modularCone`. -/
theorem modularCone_def {V : Type*} [SMul ℝ V] (ρ : V → ℝ≥0∞) :
    modularCone ρ = {x | Tendsto (fun α : ℝ ↦ ρ (α • x)) (nhdsWithin 0 (Ioi 0)) (nhds 0)} := by
  rfl

/-- Filter-limit characterization of membership in `Convex.modularCone`. -/
@[grind =]
theorem mem_modularCone_iff_tendsto {V : Type*} [SMul ℝ V] (ρ : V → ℝ≥0∞) (x : V) :
    x ∈ modularCone ρ ↔ Tendsto (fun α : ℝ ↦ ρ (α • x)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by rfl

/-- The Luxemburg gauge functional `inf {c > 0 | ρ (c⁻¹ • x) ≤ 1}` in `ℝ≥0∞`. -/
def luxemburgFunctional {V : Type*} [SMul ℝ V] (ρ : V → ℝ≥0∞) (x : V) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ c : ℝ, 0 < c ∧ r = ENNReal.ofReal c ∧ ρ (c⁻¹ • x) ≤ 1}

/-- Definitional expansion of `Convex.luxemburgFunctional`. -/
theorem luxemburgFunctional_def {V : Type*} [SMul ℝ V] (ρ : V → ℝ≥0∞) :
    luxemburgFunctional ρ =
      fun x ↦ sInf {r : ℝ≥0∞ | ∃ c : ℝ, 0 < c ∧ r = ENNReal.ofReal c ∧ ρ (c⁻¹ • x) ≤ 1} := by rfl

/-- Pointwise evaluation formula for `Convex.luxemburgFunctional`. -/
@[grind =]
theorem luxemburgFunctional_apply {V : Type*} [SMul ℝ V] (ρ : V → ℝ≥0∞) (x : V) :
    luxemburgFunctional ρ x =
      sInf {r : ℝ≥0∞ | ∃ c : ℝ, 0 < c ∧ r = ENNReal.ofReal c ∧ ρ (c⁻¹ • x) ≤ 1} := by rfl

/-- Upper bound on `luxemburgFunctional ρ x` from a single feasible scale `c > 0`. -/
theorem luxemburgFunctional_le_ofReal {V : Type*} [SMul ℝ V] {ρ : V → ℝ≥0∞} {x : V} {c : ℝ}
    (hc : 0 < c) (hcx : ρ (c⁻¹ • x) ≤ 1) : luxemburgFunctional ρ x ≤ ENNReal.ofReal c := by
  rw [luxemburgFunctional_apply]; exact sInf_le ⟨c, hc, rfl, hcx⟩

/-- Symmetry of `luxemburgFunctional` when `ρ` is even. -/
theorem luxemburgFunctional_neg_of_symm {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ρ : V → ℝ≥0∞} (hsym : ∀ x, ρ (-x) = ρ x) (x : V) :
    luxemburgFunctional ρ (-x) = luxemburgFunctional ρ x := by
  simp only [luxemburgFunctional_apply, smul_neg, hsym]

/-- Radial left-continuity at `1`: `ρ (r • x) → ρ x` as `r → 1⁻` for every `x : V`. -/
def IsLeftContinuous {V : Type*} [SMul ℝ V] (ρ : V → ℝ≥0∞) : Prop :=
  ∀ x : V, Tendsto (fun r : ℝ ↦ ρ (r • x)) (nhdsWithin 1 (Iio 1)) (nhds (ρ x))

/-- Definitional expansion of `Convex.IsLeftContinuous`. -/
theorem isLeftContinuous_def {V : Type*} [SMul ℝ V] (ρ : V → ℝ≥0∞) : IsLeftContinuous ρ =
    (∀ x : V, Tendsto (fun r : ℝ ↦ ρ (r • x)) (nhdsWithin 1 (Iio 1)) (nhds (ρ x))) := by rfl

@[simp, grind =]
theorem isLeftContinuous_iff {V : Type*} [SMul ℝ V] (ρ : V → ℝ≥0∞) : IsLeftContinuous ρ ↔
    ∀ x : V, Tendsto (fun r : ℝ ↦ ρ (r • x)) (nhdsWithin 1 (Iio 1)) (nhds (ρ x)) := by rfl

/-- A functional `ρ : V → ℝ≥0∞` is grounded convex if `ρ 0 = 0` and `ρ` is convex on segments. -/
def IsGroundedConvex {V : Type*} [AddCommGroup V] [Module ℝ V] (ρ : V → ℝ≥0∞) : Prop :=
  ρ 0 = 0 ∧ ∀ ⦃x y : V⦄ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
    ρ (a • x + b • y) ≤ ENNReal.ofReal a * ρ x + ENNReal.ofReal b * ρ y

/-- Definitional expansion of `Convex.IsGroundedConvex`. -/
theorem isGroundedConvex_def {V : Type*} [AddCommGroup V] [Module ℝ V] (ρ : V → ℝ≥0∞) :
    IsGroundedConvex ρ = (ρ 0 = 0 ∧ ∀ ⦃x y : V⦄ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ρ (a • x + b • y) ≤ ENNReal.ofReal a * ρ x + ENNReal.ofReal b * ρ y) := by rfl

@[simp, grind =]
theorem isGroundedConvex_iff {V : Type*} [AddCommGroup V] [Module ℝ V] (ρ : V → ℝ≥0∞) :
    IsGroundedConvex ρ ↔ ρ 0 = 0 ∧ ∀ ⦃x y : V⦄ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ρ (a • x + b • y) ≤ ENNReal.ofReal a * ρ x + ENNReal.ofReal b * ρ y := by rfl

/-- Groundedness property `ρ 0 = 0` of a grounded convex functional. -/
theorem IsGroundedConvex.map_zero {V : Type*} [AddCommGroup V] [Module ℝ V] {ρ : V → ℝ≥0∞}
    (hρ : IsGroundedConvex ρ) : ρ 0 = 0 := hρ.1

/-- Convex combination inequality for a grounded convex functional. -/
theorem IsGroundedConvex.convex_combo {V : Type*} [AddCommGroup V] [Module ℝ V] {ρ : V → ℝ≥0∞}
    (hρ : IsGroundedConvex ρ) {x y : V} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ρ (a • x + b • y) ≤ ENNReal.ofReal a * ρ x + ENNReal.ofReal b * ρ y := hρ.2 ha hb hab

/-- Positive homogeneity of degree `p`: `ρ (c • x) = ENNReal.ofReal (c ^ p) * ρ x` for `c ≥ 0`. -/
def IsPosHomogeneous {V : Type*} [SMul ℝ V] (p : ℝ) (ρ : V → ℝ≥0∞) : Prop :=
  ∀ (x : V) (c : ℝ), 0 ≤ c → ρ (c • x) = ENNReal.ofReal (c ^ p) * ρ x

/-- Definitional expansion of `Convex.IsPosHomogeneous`. -/
theorem isPosHomogeneous_def {V : Type*} [SMul ℝ V] (p : ℝ) (ρ : V → ℝ≥0∞) :
    IsPosHomogeneous p ρ =
      (∀ (x : V) (c : ℝ), 0 ≤ c → ρ (c • x) = ENNReal.ofReal (c ^ p) * ρ x) := by rfl

@[simp, grind =]
theorem isPosHomogeneous_iff {V : Type*} [SMul ℝ V] (p : ℝ) (ρ : V → ℝ≥0∞) :
    IsPosHomogeneous p ρ ↔
      ∀ (x : V) (c : ℝ), 0 ≤ c → ρ (c • x) = ENNReal.ofReal (c ^ p) * ρ x := by rfl

/-- Scaling identity for a `p`-positively homogeneous functional. -/
theorem IsPosHomogeneous.smul {V : Type*} [SMul ℝ V] {p : ℝ} {ρ : V → ℝ≥0∞}
    (hp : IsPosHomogeneous p ρ) (x : V) {c : ℝ} (hc : 0 ≤ c) :
    ρ (c • x) = ENNReal.ofReal (c ^ p) * ρ x := hp x c hc

/-- Global `Δ_2` doubling condition on `modularDomain ρ`. -/
def HasDelta2 {V : Type*} [SMul ℝ V] (ρ : V → ℝ≥0∞) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ modularDomain ρ, ρ ((2 : ℝ) • x) ≤ ENNReal.ofReal C * ρ x

/-- Definitional expansion of `Convex.HasDelta2`. -/
theorem hasDelta2_def {V : Type*} [SMul ℝ V] (ρ : V → ℝ≥0∞) : HasDelta2 ρ =
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ modularDomain ρ, ρ ((2 : ℝ) • x) ≤ ENNReal.ofReal C * ρ x) := by rfl

@[simp, grind =]
theorem hasDelta2_iff {V : Type*} [SMul ℝ V] (ρ : V → ℝ≥0∞) : HasDelta2 ρ ↔
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ modularDomain ρ, ρ ((2 : ℝ) • x) ≤ ENNReal.ofReal C * ρ x := by rfl

/-- Global `∇_2` super-quadratic growth condition on `modularDomain ρ`. -/
def HasNabla2 {V : Type*} [SMul ℝ V] (ρ : V → ℝ≥0∞) : Prop :=
  ∃ K : ℝ, 2 < K ∧ ∀ x ∈ modularDomain ρ, ENNReal.ofReal K * ρ x ≤ ρ ((2 : ℝ) • x)

/-- Definitional expansion of `Convex.HasNabla2`. -/
theorem hasNabla2_def {V : Type*} [SMul ℝ V] (ρ : V → ℝ≥0∞) : HasNabla2 ρ =
    (∃ K : ℝ, 2 < K ∧ ∀ x ∈ modularDomain ρ, ENNReal.ofReal K * ρ x ≤ ρ ((2 : ℝ) • x)) := by rfl

@[simp, grind =]
theorem hasNabla2_iff {V : Type*} [SMul ℝ V] (ρ : V → ℝ≥0∞) : HasNabla2 ρ ↔
    ∃ K : ℝ, 2 < K ∧ ∀ x ∈ modularDomain ρ, ENNReal.ofReal K * ρ x ≤ ρ ((2 : ℝ) • x) := by rfl

/-- Extended-nonnegative Legendre--Fenchel conjugate `φ ↦ ⨆ x, ENNReal.ofReal (B φ x) - ρ x`. -/
def convexConjugate {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
    (B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ρ : V → ℝ≥0∞) (φ : V') : ℝ≥0∞ :=
  ⨆ x : V, ENNReal.ofReal (B φ x) - ρ x

/-- Definitional expansion of `Convex.convexConjugate`. -/
theorem convexConjugate_def {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V']
    [Module ℝ V'] (B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ρ : V → ℝ≥0∞) :
    convexConjugate B ρ = fun φ ↦ ⨆ x : V, ENNReal.ofReal (B φ x) - ρ x := by rfl

/-- Pointwise supremum formula for `Convex.convexConjugate`. -/
@[grind =]
theorem convexConjugate_apply {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V']
    [Module ℝ V'] (B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ρ : V → ℝ≥0∞) (φ : V') :
    convexConjugate B ρ φ = ⨆ x : V, ENNReal.ofReal (B φ x) - ρ x := by rfl

/-- The Orlicz gauge functional `x ↦ ⨆ (φ : V') (_ : convexConjugate B ρ φ ≤ 1),
ENNReal.ofReal (B φ x)`. -/
def orliczFunctional {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
    (B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ρ : V → ℝ≥0∞) (x : V) : ℝ≥0∞ :=
  ⨆ (φ : V') (_ : convexConjugate B ρ φ ≤ 1), ENNReal.ofReal (B φ x)

/-- Definitional expansion of `Convex.orliczFunctional`. -/
theorem orliczFunctional_def {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V']
    [Module ℝ V'] (B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ρ : V → ℝ≥0∞) :
    orliczFunctional B ρ =
      fun x ↦ ⨆ (φ : V') (_ : convexConjugate B ρ φ ≤ 1), ENNReal.ofReal (B φ x) := by rfl

/-- Pointwise supremum formula for `Convex.orliczFunctional`. -/
@[grind =]
theorem orliczFunctional_apply {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V']
    [Module ℝ V'] (B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ρ : V → ℝ≥0∞) (x : V) :
    orliczFunctional B ρ x =
      ⨆ (φ : V') (_ : convexConjugate B ρ φ ≤ 1), ENNReal.ofReal (B φ x) := by rfl

end CoreDefs

/-! ### 2. Grounded Convex Modulars, Midpoint Contraction, and Luxemburg Gauge -/

section GroundedConvexLuxemburg

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ρ : V → ℝ≥0∞}

/-- Midpoint-contraction inequality for grounded convex `ℝ≥0∞`-valued functionals. -/
theorem IsGroundedConvex.add_smul_add_sub_smul_le (hρ : IsGroundedConvex ρ)
    (x y : V) {c : ℝ} (hc : |c| ≤ 1) :
    ρ (x + c • y) + ρ (x - c • y) ≤ ρ (x + y) + ρ (x - y) := by
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp hc
  set t : ℝ := (1 + c) / 2; set s : ℝ := (1 - c) / 2
  have ht : 0 ≤ t := by simp only [t]; linarith
  have hs : 0 ≤ s := by simp only [s]; linarith
  have hts : t + s = 1 := by simp [t, s]; ring
  have hts1 : ENNReal.ofReal t + ENNReal.ofReal s = 1 := by
    rw [← ENNReal.ofReal_add ht hs, hts, ENNReal.ofReal_one]
  have hp : x + c • y = t • (x + y) + s • (x - y) := by simp only [t, s]; module
  have hm : x - c • y = s • (x + y) + t • (x - y) := by simp only [t, s]; module
  have h1 := hρ.convex_combo (x := x + y) (y := x - y) ht hs hts
  have h2 := hρ.convex_combo (x := x + y) (y := x - y) hs ht (by linarith)
  rw [← hp] at h1; rw [← hm] at h2
  calc ρ (x + c • y) + ρ (x - c • y)
    _ ≤ (ENNReal.ofReal t * ρ (x + y) + ENNReal.ofReal s * ρ (x - y)) +
        (ENNReal.ofReal s * ρ (x + y) + ENNReal.ofReal t * ρ (x - y)) := add_le_add h1 h2
    _ = (ENNReal.ofReal t + ENNReal.ofReal s) * ρ (x + y) +
        (ENNReal.ofReal t + ENNReal.ofReal s) * ρ (x - y) := by ring
    _ = ρ (x + y) + ρ (x - y) := by rw [hts1, one_mul, one_mul]

/-- The symmetrization of a grounded convex functional is grounded convex. -/
theorem IsGroundedConvex.symmetrization (hρ : IsGroundedConvex ρ) :
    IsGroundedConvex (symmetrization ρ) := by
  refine ⟨by simp [hρ.map_zero], fun x y a b ha hb hab ↦ ?_⟩
  have h1 := hρ.convex_combo (x := x) (y := y) ha hb hab
  have h2 := hρ.convex_combo (x := -x) (y := -y) ha hb hab
  have hneg : -(a • x + b • y) = a • (-x) + b • (-y) := by simp only [smul_neg, neg_add]
  simp only [symmetrization_apply, hneg]
  calc (1 / 2 : ℝ≥0∞) * (ρ (a • x + b • y) + ρ (a • (-x) + b • (-y)))
    _ ≤ (1 / 2 : ℝ≥0∞) * ((ENNReal.ofReal a * ρ x + ENNReal.ofReal b * ρ y) +
        (ENNReal.ofReal a * ρ (-x) + ENNReal.ofReal b * ρ (-y))) := by gcongr
    _ = ENNReal.ofReal a * ((1 / 2 : ℝ≥0∞) * (ρ x + ρ (-x))) +
        ENNReal.ofReal b * ((1 / 2 : ℝ≥0∞) * (ρ y + ρ (-y))) := by ring

/-- The real epigraph `{(x, r) : V × ℝ | (ρ x : EReal) ≤ r}` of a grounded convex functional is
convex. -/
theorem IsGroundedConvex.convex_epigraph (hρ : IsGroundedConvex ρ) :
    Convex ℝ {p : V × ℝ | (ρ p.1 : EReal) ≤ p.2} := by
  rintro ⟨x, r⟩ hxr ⟨y, s⟩ hys a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
    smul_eq_mul] at hxr hys ⊢
  have hr0 : 0 ≤ r := EReal.coe_le_coe_iff.mp ((EReal.coe_ennreal_nonneg (ρ x)).trans hxr)
  have hs0 : 0 ≤ s := EReal.coe_le_coe_iff.mp ((EReal.coe_ennreal_nonneg (ρ y)).trans hys)
  have hxr' : ρ x ≤ ENNReal.ofReal r := by
    rwa [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hr0]
  have hys' : ρ y ≤ ENNReal.ofReal s := by
    rwa [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hs0]
  have hrs0 : 0 ≤ a * r + b * s := add_nonneg (mul_nonneg ha hr0) (mul_nonneg hb hs0)
  have hcoe : ((a * r + b * s : ℝ) : EReal) = ((ENNReal.ofReal (a * r + b * s) : ℝ≥0∞) : EReal) :=
    by rw [EReal.coe_ennreal_ofReal, max_eq_left hrs0]
  rw [hcoe, EReal.coe_ennreal_le_coe_ennreal_iff]
  calc ρ (a • x + b • y)
    _ ≤ ENNReal.ofReal a * ρ x + ENNReal.ofReal b * ρ y := hρ.convex_combo ha hb hab
    _ ≤ ENNReal.ofReal a * ENNReal.ofReal r + ENNReal.ofReal b * ENNReal.ofReal s := by gcongr
    _ = ENNReal.ofReal (a * r + b * s) := by
        rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
          ← ENNReal.ofReal_add (mul_nonneg ha hr0) (mul_nonneg hb hs0)]

/-- The effective domain `modularDomain ρ` of a grounded convex functional is convex. -/
theorem IsGroundedConvex.convex_modularDomain (hρ : IsGroundedConvex ρ) :
    Convex ℝ (modularDomain ρ) := by
  intro x hx y hy a b ha hb hab; simp only [mem_modularDomain_iff] at hx hy ⊢
  exact (hρ.convex_combo ha hb hab).trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hy⟩)

/-- Zero lies in `modularDomain ρ` for any grounded convex functional. -/
theorem IsGroundedConvex.zero_mem_modularDomain (hρ : IsGroundedConvex ρ) :
    (0 : V) ∈ modularDomain ρ := by simp [hρ.map_zero]

/-- Star-shaped contraction for `t ∈ [0, 1]`: `ρ (t • x) ≤ ENNReal.ofReal t * ρ x`. -/
theorem IsGroundedConvex.smul_le_of_le_one (hρ : IsGroundedConvex ρ) (x : V) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : ρ (t • x) ≤ ENNReal.ofReal t * ρ x := by
  simpa [hρ.map_zero] using
    hρ.convex_combo (x := (0 : V)) (y := x) (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)

/-- Star-shaped expansion for `1 ≤ c`: `ENNReal.ofReal c * ρ x ≤ ρ (c • x)`. -/
theorem IsGroundedConvex.le_smul_of_one_le (hρ : IsGroundedConvex ρ) (x : V) {c : ℝ}
    (hc : 1 ≤ c) : ENNReal.ofReal c * ρ x ≤ ρ (c • x) := by
  have hcpos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have h := hρ.smul_le_of_le_one (c • x) (inv_nonneg.mpr hcpos.le) (inv_le_one_of_one_le₀ hc)
  rw [smul_smul, inv_mul_cancel₀ hcpos.ne', one_smul] at h
  calc ENNReal.ofReal c * ρ x
    _ ≤ ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * ρ (c • x)) := by gcongr
    _ = ρ (c • x) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hcpos.le, mul_inv_cancel₀ hcpos.ne',
          ENNReal.ofReal_one, one_mul]

/-- Radial monotonicity along nonnegative rays: `0 ≤ a ≤ b → ρ (a • x) ≤ ρ (b • x)`. -/
theorem IsGroundedConvex.mono_smul (hρ : IsGroundedConvex ρ) (x : V) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) : ρ (a • x) ≤ ρ (b • x) := by
  rcases eq_or_lt_of_le (ha.trans hab) with rfl | hb
  · obtain rfl : a = 0 := le_antisymm hab ha; rfl
  · have h := hρ.smul_le_of_le_one (b • x) (div_nonneg ha hb.le) ((div_le_one hb).mpr hab)
    rw [smul_smul, div_mul_cancel₀ a hb.ne'] at h
    exact h.trans (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr ((div_le_one hb).mpr hab)))

/-- Characterization of `modularCone ρ` via radial scaling into `modularDomain ρ`. -/
theorem IsGroundedConvex.mem_modularCone_iff (hρ : IsGroundedConvex ρ) (x : V) :
    x ∈ modularCone ρ ↔ ∃ c : ℝ, 0 < c ∧ c • x ∈ modularDomain ρ := by
  constructor
  · intro hx
    have hev : ∀ᶠ α : ℝ in nhdsWithin 0 (Ioi 0), ρ (α • x) < 1 :=
      (mem_modularCone_iff_tendsto ρ x).mp hx (Iio_mem_nhds zero_lt_one)
    have hmem : ∀ᶠ α : ℝ in nhdsWithin 0 (Ioi 0), α ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    obtain ⟨c, hc0, hc1⟩ := (hmem.and hev).exists
    exact ⟨c, hc0, hc1.trans ENNReal.one_lt_top⟩
  · rintro ⟨c, hc, hcx⟩; rw [mem_modularCone_iff_tendsto]
    set M : ℝ := (ρ (c • x)).toReal
    have hM : ρ (c • x) = ENNReal.ofReal M := (ENNReal.ofReal_toReal (ne_top_of_lt hcx)).symm
    have htend : Tendsto (fun α : ℝ ↦ ENNReal.ofReal ((α / c) * M))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
      ((ENNReal.continuous_ofReal.comp
        ((continuous_id.div_const c).mul continuous_const)).tendsto'
        0 0 (by simp)).mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [Ioo_mem_nhdsGT hc] with α hα
    have hle := hρ.smul_le_of_le_one (c • x) (div_nonneg hα.1.le hc.le)
      ((div_le_one hc).mpr hα.2.le)
    rwa [smul_smul, div_mul_cancel₀ α hc.ne', hM,
      ← ENNReal.ofReal_mul (div_nonneg hα.1.le hc.le)] at hle

/-- Every point of `modularDomain ρ` belongs to `modularCone ρ`. -/
theorem IsGroundedConvex.modularDomain_subset_modularCone (hρ : IsGroundedConvex ρ) :
    modularDomain ρ ⊆ modularCone ρ :=
  fun x hx ↦ (hρ.mem_modularCone_iff x).mpr ⟨1, zero_lt_one, by simpa using hx⟩

/-- Zero belongs to `modularCone ρ`. -/
theorem IsGroundedConvex.zero_mem_modularCone (hρ : IsGroundedConvex ρ) :
    (0 : V) ∈ modularCone ρ := hρ.modularDomain_subset_modularCone hρ.zero_mem_modularDomain

/-- The Luxemburg gauge of a grounded convex functional vanishes at `0`. -/
@[grind =]
theorem IsGroundedConvex.luxemburgFunctional_zero (hρ : IsGroundedConvex ρ) :
    luxemburgFunctional ρ 0 = 0 := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_) bot_le
  rcases eq_or_ne r ⊤ with rfl | htop
  · exact le_top
  · have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr.ne' htop
    exact (luxemburgFunctional_le_ofReal (ρ := ρ) (x := (0 : V)) hrpos
      (by simp [hρ.map_zero])).trans_eq (ENNReal.ofReal_toReal htop)

private lemma luxemburgFunctional_set_nonempty_of_lt_top {x : V}
    (hlt : luxemburgFunctional ρ x < ⊤) :
    {r : ℝ≥0∞ | ∃ c : ℝ, 0 < c ∧ r = ENNReal.ofReal c ∧ ρ (c⁻¹ • x) ≤ 1}.Nonempty := by
  by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
  simp [luxemburgFunctional_apply, hemp] at hlt

/-- Finiteness characterization of `luxemburgFunctional ρ x`: finite iff `x ∈ modularCone ρ`. -/
theorem IsGroundedConvex.luxemburgFunctional_lt_top_iff (hρ : IsGroundedConvex ρ) (x : V) :
    luxemburgFunctional ρ x < ⊤ ↔ x ∈ modularCone ρ := by
  rw [hρ.mem_modularCone_iff]; constructor
  · intro hlt
    obtain ⟨_, ⟨c, hc, rfl, hcx⟩, -⟩ :=
      exists_lt_of_csInf_lt (luxemburgFunctional_set_nonempty_of_lt_top hlt) hlt
    exact ⟨c⁻¹, inv_pos.mpr hc, lt_of_le_of_lt hcx ENNReal.one_lt_top⟩
  · rintro ⟨c, hc, hcx⟩
    rcases le_or_gt (ρ (c • x)) 1 with hle1 | hgt1
    · exact (luxemburgFunctional_le_ofReal (inv_pos.mpr hc) (by simpa using hle1)).trans_lt
        ENNReal.ofReal_lt_top
    · set M : ℝ := (ρ (c • x)).toReal
      have hMpos : 0 < M := ENNReal.toReal_pos (zero_lt_one.trans hgt1).ne' (ne_top_of_lt hcx)
      have hM : ρ (c • x) = ENNReal.ofReal M := (ENNReal.ofReal_toReal (ne_top_of_lt hcx)).symm
      have hM1 : 1 ≤ M := (ENNReal.ofReal_le_ofReal_iff hMpos.le).mp
        (by rw [← hM, ENNReal.ofReal_one]; exact hgt1.le)
      have h1 := hρ.smul_le_of_le_one (c • x) (inv_nonneg.mpr hMpos.le)
        (inv_le_one_of_one_le₀ hM1)
      rw [smul_smul, hM, ← ENNReal.ofReal_mul (inv_nonneg.mpr hMpos.le),
        inv_mul_cancel₀ hMpos.ne', ENNReal.ofReal_one] at h1
      refine (luxemburgFunctional_le_ofReal (div_pos hMpos hc) ?_).trans_lt ENNReal.ofReal_lt_top
      rwa [inv_div, div_eq_inv_mul]

/-- Positive homogeneity of `luxemburgFunctional ρ` for nonnegative scalars `a ≥ 0`. -/
theorem IsGroundedConvex.luxemburgFunctional_smul (hρ : IsGroundedConvex ρ) (x : V) {a : ℝ}
    (ha : 0 ≤ a) :
    luxemburgFunctional ρ (a • x) = ENNReal.ofReal a * luxemburgFunctional ρ x := by
  have hle : ∀ (y : V) {b : ℝ}, 0 < b →
      luxemburgFunctional ρ (b • y) ≤ ENNReal.ofReal b * luxemburgFunctional ρ y := by
    intro y b hb
    rw [← ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.mpr hb).ne' ENNReal.ofReal_ne_top]
    refine le_sInf ?_; rintro _ ⟨c, hc, rfl, hcy⟩
    rw [ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.mpr hb).ne' ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_mul hb.le]
    refine luxemburgFunctional_le_ofReal (mul_pos hb hc) ?_
    rwa [mul_inv_rev, mul_smul, inv_smul_smul₀ hb.ne']
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [hρ.luxemburgFunctional_zero]
  · refine le_antisymm (hle x ha_pos) ?_
    have hinv := hle (a • x) (inv_pos.mpr ha_pos)
    rw [inv_smul_smul₀ ha_pos.ne'] at hinv
    calc ENNReal.ofReal a * luxemburgFunctional ρ x
      _ ≤ ENNReal.ofReal a * (ENNReal.ofReal a⁻¹ * luxemburgFunctional ρ (a • x)) := by gcongr
      _ = luxemburgFunctional ρ (a • x) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul ha_pos.le, mul_inv_cancel₀ ha_pos.ne',
            ENNReal.ofReal_one, one_mul]

/-- Absolute homogeneity of `luxemburgFunctional ρ` when `ρ` is symmetric. -/
theorem IsGroundedConvex.luxemburgFunctional_smul_of_symm (hρ : IsGroundedConvex ρ)
    (hsym : ∀ z, ρ (-z) = ρ z) (a : ℝ) (x : V) :
    luxemburgFunctional ρ (a • x) = ENNReal.ofReal |a| * luxemburgFunctional ρ x := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha, hρ.luxemburgFunctional_smul x ha]
  · have hneg : a • x = -((-a) • x) := by rw [neg_smul, neg_neg]
    rw [abs_of_nonpos ha, hneg, luxemburgFunctional_neg_of_symm hsym,
      hρ.luxemburgFunctional_smul x (neg_nonneg.mpr ha)]

/-- Subadditivity of `luxemburgFunctional ρ` on `V`. -/
theorem IsGroundedConvex.luxemburgFunctional_add_le (hρ : IsGroundedConvex ρ) (x y : V) :
    luxemburgFunctional ρ (x + y) ≤ luxemburgFunctional ρ x + luxemburgFunctional ρ y := by
  have hpair : ∀ {r s : ℝ}, 0 < r → ρ (r⁻¹ • x) ≤ 1 → 0 < s → ρ (s⁻¹ • y) ≤ 1 →
      luxemburgFunctional ρ (x + y) ≤ ENNReal.ofReal r + ENNReal.ofReal s := by
    intro r s hr hrx hs hsy
    have hrs : 0 < r + s := add_pos hr hs
    rw [← ENNReal.ofReal_add hr.le hs.le]
    refine luxemburgFunctional_le_ofReal hrs ?_
    have hcombo : (r + s)⁻¹ • (x + y) =
        (r / (r + s)) • (r⁻¹ • x) + (s / (r + s)) • (s⁻¹ • y) := by
      simp only [smul_add, smul_smul]; congr 1 <;> congr 1 <;> field_simp
    rw [hcombo]
    calc ρ ((r / (r + s)) • (r⁻¹ • x) + (s / (r + s)) • (s⁻¹ • y))
      _ ≤ ENNReal.ofReal (r / (r + s)) * 1 + ENNReal.ofReal (s / (r + s)) * 1 :=
          (hρ.convex_combo (div_nonneg hr.le hrs.le) (div_nonneg hs.le hrs.le)
            (by field_simp)).trans (by gcongr)
      _ = 1 := by
        rw [mul_one, mul_one, ← ENNReal.ofReal_add (div_nonneg hr.le hrs.le)
          (div_nonneg hs.le hrs.le), show r / (r + s) + s / (r + s) = 1 by field_simp,
          ENNReal.ofReal_one]
  refine tsub_le_iff_right.mp ?_
  change luxemburgFunctional ρ (x + y) - luxemburgFunctional ρ y ≤
    sInf {r : ℝ≥0∞ | ∃ c : ℝ, 0 < c ∧ r = ENNReal.ofReal c ∧ ρ (c⁻¹ • x) ≤ 1}
  refine le_sInf fun u ⟨r, hr, hru, hrx⟩ ↦ ?_; subst hru
  rw [tsub_le_iff_right, add_comm (ENNReal.ofReal r) (luxemburgFunctional ρ y)]
  change luxemburgFunctional ρ (x + y) ≤ luxemburgFunctional ρ y + ENNReal.ofReal r
  rw [← tsub_le_iff_right]
  change luxemburgFunctional ρ (x + y) - ENNReal.ofReal r ≤
    sInf {s' : ℝ≥0∞ | ∃ s : ℝ, 0 < s ∧ s' = ENNReal.ofReal s ∧ ρ (s⁻¹ • y) ≤ 1}
  refine le_sInf fun v ⟨s, hs, hvs, hsy⟩ ↦ ?_; subst hvs
  exact tsub_le_iff_right.mpr ((hpair hr hrx hs hsy).trans_eq (add_comm _ _))

private lemma luxemburgFunctional_le_of_le_one {x : V} (hx : ρ x ≤ 1) :
    luxemburgFunctional ρ x ≤ 1 := by
  simpa using luxemburgFunctional_le_ofReal (ρ := ρ) zero_lt_one (by simpa using hx)

/-- If `1 ≤ ρ x`, then `luxemburgFunctional ρ x ≤ ρ x`. -/
theorem IsGroundedConvex.luxemburgFunctional_le_of_one_le (hρ : IsGroundedConvex ρ) {x : V}
    (hx : 1 ≤ ρ x) : luxemburgFunctional ρ x ≤ ρ x := by
  rcases eq_or_ne (ρ x) ⊤ with htop | hne
  · simp [htop]
  · set c : ℝ := (ρ x).toReal
    have hcpos : 0 < c := ENNReal.toReal_pos (zero_lt_one.trans_le hx).ne' hne
    have hc : ρ x = ENNReal.ofReal c := (ENNReal.ofReal_toReal hne).symm
    have hc1 : 1 ≤ c := by rwa [← ENNReal.ofReal_le_ofReal_iff hcpos.le, ← hc, ENNReal.ofReal_one]
    have hsmul : ρ (c⁻¹ • x) ≤ 1 := by
      have h1 := hρ.smul_le_of_le_one x (inv_nonneg.mpr hcpos.le) (inv_le_one_of_one_le₀ hc1)
      rwa [hc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hcpos.le), inv_mul_cancel₀ hcpos.ne',
        ENNReal.ofReal_one] at h1
    exact (luxemburgFunctional_le_ofReal hcpos hsmul).trans_eq hc.symm

/-- Global modular domination: `luxemburgFunctional ρ x ≤ 1 + ρ x` for every `x : V`. -/
theorem IsGroundedConvex.luxemburgFunctional_le_one_add (hρ : IsGroundedConvex ρ) (x : V) :
    luxemburgFunctional ρ x ≤ 1 + ρ x := by
  rcases le_total (ρ x) 1 with hx | hx
  · exact (luxemburgFunctional_le_of_le_one hx).trans le_self_add
  · exact (hρ.luxemburgFunctional_le_of_one_le hx).trans le_add_self

/-- Unit-ball equivalence under radial left-continuity:
`ρ x ≤ 1 ↔ luxemburgFunctional ρ x ≤ 1`. -/
theorem IsGroundedConvex.le_one_iff_luxemburgFunctional_le_one (hρ : IsGroundedConvex ρ)
    (hlc : IsLeftContinuous ρ) (x : V) : ρ x ≤ 1 ↔ luxemburgFunctional ρ x ≤ 1 := by
  refine ⟨luxemburgFunctional_le_of_le_one, fun hlux ↦ ?_⟩
  have hev : ∀ᶠ r : ℝ in nhdsWithin 1 (Iio 1), ρ (r • x) ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hr_lt : (1 : ℝ≥0∞) < ENNReal.ofReal r⁻¹ := by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hr.1)]
      exact one_lt_inv_iff₀.mpr hr
    obtain ⟨_, ⟨c, hc, rfl, hcx⟩, hcu⟩ := exists_lt_of_csInf_lt
      (luxemburgFunctional_set_nonempty_of_lt_top (hlux.trans_lt ENNReal.one_lt_top))
      (hlux.trans_lt hr_lt)
    have h1 : c < r⁻¹ := (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hr.1)).mp hcu
    have hrc : r ≤ c⁻¹ := by simpa using ((inv_lt_inv₀ (inv_pos.mpr hr.1) hc).mpr h1).le
    exact (hρ.mono_smul x hr.1.le hrc).trans hcx
  exact le_of_tendsto (hlc x) hev

/-- Lower semicontinuity implies radial left-continuity for grounded convex functionals. -/
theorem IsGroundedConvex.isLeftContinuous_of_lowerSemicontinuous [TopologicalSpace V]
    [ContinuousSMul ℝ V] (hρ : IsGroundedConvex ρ) (hlsc : LowerSemicontinuous ρ) :
    IsLeftContinuous ρ := by
  intro x; rw [tendsto_order]; refine ⟨fun a ha ↦ ?_, fun c hc ↦ ?_⟩
  · exact nhdsWithin_le_nhds ((hlsc.comp (continuous_id.smul continuous_const)) 1 a (by simpa))
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact (by simpa using hρ.mono_smul x hr.1.le hr.2.le : ρ (r • x) ≤ ρ x).trans_lt hc

end GroundedConvexLuxemburg

/-! ### 3. Symmetric Modular Cone Submodule and Luxemburg Seminorm -/

section SymmetricModularSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ρ : V → ℝ≥0∞}

private lemma neg_mem_modularCone_of_symm (hsym : ∀ x, ρ (-x) = ρ x) {x : V}
    (hx : x ∈ modularCone ρ) : -x ∈ modularCone ρ := by
  simpa only [mem_modularCone_iff_tendsto, smul_neg, hsym] using hx

/-- For a symmetric grounded convex functional `ρ`, `modularCone ρ` is an `ℝ`-submodule of `V`. -/
def IsGroundedConvex.modularConeSubmodule (hρ : IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) : Submodule ℝ V where
  carrier := modularCone ρ
  zero_mem' := hρ.zero_mem_modularCone
  add_mem' {x y} hx hy := by
    rw [hρ.mem_modularCone_iff] at hx hy ⊢
    obtain ⟨c₁, hc₁, hcx⟩ := hx; obtain ⟨c₂, hc₂, hcy⟩ := hy
    set c : ℝ := min c₁ c₂ / 2
    have hc : 0 < c := by positivity
    refine ⟨c, hc, ?_⟩
    have hcombo : c • (x + y) = (1 / 2 : ℝ) • ((2 * c) • x) + (1 / 2 : ℝ) • ((2 * c) • y) := by
      simp only [smul_add, smul_smul]; congr 1 <;> congr 1 <;> ring
    rw [mem_modularDomain_iff, hcombo]
    have hx' : ρ ((2 * c) • x) < ⊤ := (hρ.mono_smul x (by positivity)
      (by simp only [c]; linarith [min_le_left c₁ c₂])).trans_lt hcx
    have hy' : ρ ((2 * c) • y) < ⊤ := (hρ.mono_smul y (by positivity)
      (by simp only [c]; linarith [min_le_right c₁ c₂])).trans_lt hcy
    exact (hρ.convex_combo (by norm_num) (by norm_num) (by norm_num)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx',
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hy'⟩)
  smul_mem' a x hx := by
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · rw [hρ.mem_modularCone_iff] at hx ⊢
      obtain ⟨c, hc, hcx⟩ := hx
      refine ⟨c / (-a), div_pos hc (neg_pos.mpr ha), ?_⟩
      have heq : (c / (-a)) • (a • x) = -(c • x) := by
        rw [smul_smul, ← neg_smul]; congr 1
        rw [div_mul_eq_mul_div, mul_comm c a, div_neg, mul_div_cancel_left₀ c ha.ne]
      rwa [mem_modularDomain_iff, heq, hsym]
    · rw [zero_smul]; exact hρ.zero_mem_modularCone
    · rw [hρ.mem_modularCone_iff] at hx ⊢
      obtain ⟨c, hc, hcx⟩ := hx
      refine ⟨c / a, div_pos hc ha, ?_⟩
      rwa [smul_smul, div_mul_cancel₀ c ha.ne']

@[simp, grind =]
theorem IsGroundedConvex.coe_modularConeSubmodule (hρ : IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) : (hρ.modularConeSubmodule hsym : Set V) = modularCone ρ := by rfl

@[simp, grind =]
theorem IsGroundedConvex.mem_modularConeSubmodule (hρ : IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) {x : V} :
    x ∈ hρ.modularConeSubmodule hsym ↔ x ∈ modularCone ρ := by rfl

/-- The Luxemburg seminorm on `hρ.modularConeSubmodule hsym` for a symmetric grounded convex
functional `ρ`. -/
def IsGroundedConvex.luxemburgSeminorm (hρ : IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) : Seminorm ℝ (hρ.modularConeSubmodule hsym) :=
  Seminorm.of (fun x ↦ (luxemburgFunctional ρ x.val).toReal)
    (fun x y ↦ by
      have hx := ((hρ.luxemburgFunctional_lt_top_iff x.val).mpr x.property).ne
      have hy := ((hρ.luxemburgFunctional_lt_top_iff y.val).mpr y.property).ne
      exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hx, hy⟩)
        (hρ.luxemburgFunctional_add_le x.val y.val)).trans_eq (ENNReal.toReal_add hx hy))
    (fun a x ↦ by
      change (luxemburgFunctional ρ (a • x.val)).toReal = ‖a‖ * (luxemburgFunctional ρ x.val).toReal
      rw [hρ.luxemburgFunctional_smul_of_symm hsym a x.val, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (abs_nonneg a), Real.norm_eq_abs])

@[simp, grind =]
theorem IsGroundedConvex.luxemburgSeminorm_apply (hρ : IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) (x : hρ.modularConeSubmodule hsym) :
    hρ.luxemburgSeminorm hsym x = (luxemburgFunctional ρ x.val).toReal := by rfl

/-- Type copy of `hρ.modularConeSubmodule hsym` equipped with the Luxemburg seminorm. -/
@[expose]
def IsGroundedConvex.LuxemburgModule (hρ : IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) : Type _ := hρ.modularConeSubmodule hsym

/-- Canonical `SeminormedAddCommGroup` instance on `hρ.LuxemburgModule hsym`. -/
instance IsGroundedConvex.instSeminormedAddCommGroupLuxemburgModule (hρ : IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) : SeminormedAddCommGroup (hρ.LuxemburgModule hsym) :=
  (hρ.luxemburgSeminorm hsym).toAddGroupSeminorm.toSeminormedAddCommGroup

/-- Canonical `NormedSpace ℝ` instance on `hρ.LuxemburgModule hsym`. -/
instance IsGroundedConvex.instNormedSpaceLuxemburgModule (hρ : IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) : NormedSpace ℝ (hρ.LuxemburgModule hsym) where
  toModule := (hρ.modularConeSubmodule hsym).module
  norm_smul_le a x := (map_smul_eq_mul (hρ.luxemburgSeminorm hsym) a x).le

/-- Coercion of `hρ.LuxemburgModule hsym` to the ambient vector space `V`. -/
instance IsGroundedConvex.instCoeOutLuxemburgModule (hρ : IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) : CoeOut (hρ.LuxemburgModule hsym) V := ⟨Subtype.val⟩

/-- Linear equivalence `hρ.modularConeSubmodule hsym ≃ₗ[ℝ] hρ.LuxemburgModule hsym`. -/
@[expose]
def IsGroundedConvex.toLuxemburgModule (hρ : IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x) :
    hρ.modularConeSubmodule hsym ≃ₗ[ℝ] hρ.LuxemburgModule hsym := LinearEquiv.refl ℝ _

/-- Every vector in `hρ.LuxemburgModule hsym` belongs to `modularCone ρ`. -/
theorem IsGroundedConvex.coe_luxemburgModule_mem (hρ : IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) (x : hρ.LuxemburgModule hsym) :
    (x : V) ∈ modularCone ρ := (hρ.mem_modularConeSubmodule hsym).mp x.property

@[simp, grind =]
theorem IsGroundedConvex.coe_toLuxemburgModule (hρ : IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) (x : hρ.modularConeSubmodule hsym) :
    ((hρ.toLuxemburgModule hsym x : hρ.LuxemburgModule hsym) : V) = x.val := by rfl

@[simp, grind =]
theorem IsGroundedConvex.norm_luxemburgModule (hρ : IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) (x : hρ.LuxemburgModule hsym) :
    ‖x‖ = (luxemburgFunctional ρ (x : V)).toReal := hρ.luxemburgSeminorm_apply hsym x

end SymmetricModularSpace

/-! ### 4. Conjugate Grounded Convexity, Weak Lower Semicontinuity, and Fenchel--Moreau -/

section ConjugateAndFenchelMoreau

variable {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']

@[simp, grind =]
theorem convexConjugate_zero (B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ρ : V → ℝ≥0∞) :
    convexConjugate B ρ 0 = 0 := by simp [convexConjugate_apply]

@[simp, grind =]
theorem orliczFunctional_zero (B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ρ : V → ℝ≥0∞) :
    orliczFunctional B ρ 0 = 0 := by simp [orliczFunctional_apply]

/-- Symmetry of `convexConjugate B ρ` when `ρ` is even. -/
theorem convexConjugate_neg_of_symm (B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ) {ρ : V → ℝ≥0∞}
    (hsym : ∀ x, ρ (-x) = ρ x) (φ : V') :
    convexConjugate B ρ (-φ) = convexConjugate B ρ φ := by
  rw [convexConjugate_apply, convexConjugate_apply]
  refine le_antisymm (iSup_le fun x ↦ ?_) (iSup_le fun x ↦ ?_)
  · simpa [hsym x] using le_iSup (fun y : V ↦ ENNReal.ofReal (B φ y) - ρ y) (-x)
  · simpa [hsym x] using le_iSup (fun y : V ↦ ENNReal.ofReal (B (-φ) y) - ρ y) (-x)

/-- Symmetry of `orliczFunctional B ρ` when `ρ` is even. -/
theorem orliczFunctional_neg_of_symm (B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ) {ρ : V → ℝ≥0∞}
    (hsym : ∀ x, ρ (-x) = ρ x) (x : V) :
    orliczFunctional B ρ (-x) = orliczFunctional B ρ x := by
  rw [orliczFunctional_apply, orliczFunctional_apply]
  refine le_antisymm (iSup₂_le fun φ hφ ↦ ?_) (iSup₂_le fun φ hφ ↦ ?_)
  · simpa using le_iSup₂ (f := fun ψ (_ : convexConjugate B ρ ψ ≤ 1) ↦ ENNReal.ofReal (B ψ x))
      (-φ) (by rwa [convexConjugate_neg_of_symm B hsym])
  · simpa using le_iSup₂ (f := fun ψ (_ : convexConjugate B ρ ψ ≤ 1) ↦ ENNReal.ofReal (B ψ (-x)))
      (-φ) (by rwa [convexConjugate_neg_of_symm B hsym])

/-- Subadditivity of `orliczFunctional B ρ` on `V`. -/
theorem orliczFunctional_add_le (B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ρ : V → ℝ≥0∞) (x y : V) :
    orliczFunctional B ρ (x + y) ≤ orliczFunctional B ρ x + orliczFunctional B ρ y := by
  refine iSup₂_le fun φ hφ ↦ ?_
  rw [map_add]
  exact ENNReal.ofReal_add_le.trans
    (add_le_add (le_iSup₂ (f := fun ψ (_ : convexConjugate B ρ ψ ≤ 1) ↦ ENNReal.ofReal (B ψ x))
      φ hφ) (le_iSup₂ (f := fun ψ (_ : convexConjugate B ρ ψ ≤ 1) ↦ ENNReal.ofReal (B ψ y))
      φ hφ))

/-- Positive homogeneity of `orliczFunctional B ρ` for nonnegative scalars `a ≥ 0`. -/
theorem orliczFunctional_smul (B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ρ : V → ℝ≥0∞)
    (x : V) {a : ℝ} (ha : 0 ≤ a) :
    orliczFunctional B ρ (a • x) = ENNReal.ofReal a * orliczFunctional B ρ x := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  · simp only [orliczFunctional_apply, map_smul, smul_eq_mul, ENNReal.ofReal_mul ha_pos.le]
    simp_rw [ENNReal.mul_iSup]

/-- The Legendre--Fenchel conjugate of a grounded convex functional is grounded convex. -/
theorem IsGroundedConvex.convexConjugate_isGroundedConvex (B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    {ρ : V → ℝ≥0∞} (hρ : IsGroundedConvex ρ) :
    IsGroundedConvex (convexConjugate B ρ) := by
  have h0 : 0 ≤ convexConjugate B ρ 0 := by
    rw [convexConjugate_apply]
    exact (by simp [hρ.map_zero] : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (B 0 0) - ρ 0).trans
      (le_iSup (fun x : V ↦ ENNReal.ofReal (B 0 x) - ρ x) 0)
  refine ⟨le_antisymm (by rw [convexConjugate_zero]) h0,
    fun φ ψ a b ha hb hab ↦ iSup_le fun x ↦ ?_⟩
  rw [convexConjugate_apply]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  have h1 : ENNReal.ofReal (a * B φ x + b * B ψ x) ≤
      ENNReal.ofReal a * ENNReal.ofReal (B φ x) + ENNReal.ofReal b * ENNReal.ofReal (B ψ x) := by
    rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb]
    exact ENNReal.ofReal_add_le
  have hsub : ∀ χ : V', ENNReal.ofReal (B χ x) ≤ convexConjugate B ρ χ + ρ x := fun χ ↦
    tsub_le_iff_right.mp (by
      rw [convexConjugate_apply]
      exact le_iSup (fun y : V ↦ ENNReal.ofReal (B χ y) - ρ y) x)
  have h2 := calc
    ENNReal.ofReal a * ENNReal.ofReal (B φ x) + ENNReal.ofReal b * ENNReal.ofReal (B ψ x)
      ≤ ENNReal.ofReal a * (convexConjugate B ρ φ + ρ x) +
          ENNReal.ofReal b * (convexConjugate B ρ ψ + ρ x) :=
        add_le_add (mul_le_mul_of_nonneg_left (hsub φ) bot_le)
          (mul_le_mul_of_nonneg_left (hsub ψ) bot_le)
    _ = ENNReal.ofReal a * convexConjugate B ρ φ + ENNReal.ofReal b * convexConjugate B ρ ψ +
          (ENNReal.ofReal a + ENNReal.ofReal b) * ρ x := by ring
    _ = ENNReal.ofReal a * convexConjugate B ρ φ +
          ENNReal.ofReal b * convexConjugate B ρ ψ + ρ x := by
        rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one, one_mul]
  exact tsub_le_iff_right.mpr (h1.trans h2)

private lemma coe_ennreal_sub_eq_max (r : ℝ) (u : ℝ≥0∞) :
    ((ENNReal.ofReal r - u : ℝ≥0∞) : EReal) = max ((r : EReal) - (u : EReal)) 0 := by
  induction u using ENNReal.recTopCoe with
  | top => simp
  | coe t =>
    have ht_coe : ((t : ℝ≥0∞) : EReal) = ((t : ℝ) : EReal) := rfl
    rcases le_or_gt r (t : ℝ) with hrt | htr
    · have h1 : ENNReal.ofReal r ≤ (t : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hrt
      have h2 : (r : EReal) - ((t : ℝ≥0∞) : EReal) ≤ 0 := by
        rw [ht_coe, ← EReal.coe_sub, EReal.coe_nonpos]; exact sub_nonpos.mpr hrt
      rw [tsub_eq_zero_of_le h1, max_eq_right h2]; rfl
    · have hsub0 : 0 ≤ r - (t : ℝ) := sub_nonneg.mpr htr.le
      have h1 : ENNReal.ofReal r - (t : ℝ≥0∞) = ENNReal.ofReal (r - (t : ℝ)) := by
        rw [← ENNReal.ofReal_coe_nnreal]; exact (ENNReal.ofReal_sub r t.val_nonneg).symm
      have h2 : (0 : EReal) ≤ (r : EReal) - ((t : ℝ≥0∞) : EReal) := by
        rw [ht_coe, ← EReal.coe_sub, EReal.coe_nonneg]; exact hsub0
      rw [h1, max_eq_left h2, EReal.coe_ennreal_ofReal, max_eq_left hsub0, ht_coe, EReal.coe_sub]

private lemma coe_ennreal_iSup {ι : Type*} [Nonempty ι] (g : ι → ℝ≥0∞) :
    ((⨆ i : ι, g i : ℝ≥0∞) : EReal) = ⨆ i : ι, ((g i : ℝ≥0∞) : EReal) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ EReal.coe_ennreal_le_coe_ennreal_iff.mpr (le_iSup g i))
  set S : EReal := ⨆ i : ι, ((g i : ℝ≥0∞) : EReal)
  rcases eq_or_ne S ⊤ with htop | hne
  · rw [htop]; exact le_top
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hS0 : (0 : EReal) ≤ S :=
      (EReal.coe_ennreal_nonneg (g i₀)).trans (le_iSup (fun i ↦ ((g i : ℝ≥0∞) : EReal)) i₀)
    have hSeq : S = ((ENNReal.ofReal S.toReal : ℝ≥0∞) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left (EReal.toReal_nonneg hS0),
        EReal.coe_toReal hne (ne_bot_of_le_ne_bot EReal.zero_ne_bot hS0)]
    rw [hSeq, EReal.coe_ennreal_le_coe_ennreal_iff]; refine iSup_le fun i ↦ ?_
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, ← hSeq]
    exact le_iSup (fun j ↦ ((g j : ℝ≥0∞) : EReal)) i

private lemma coe_convexConjugate_eq_fenchelConjugate (B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    {ρ : V → ℝ≥0∞} (hρ0 : ρ 0 = 0) (φ : V') :
    ((convexConjugate B ρ φ : ℝ≥0∞) : EReal) =
      TauCeti.fenchelConjugate B.flip (fun x ↦ (ρ x : EReal)) φ := by
  rw [convexConjugate_apply, coe_ennreal_iSup, TauCeti.fenchelConjugate_apply]
  have h0 : (0 : EReal) ≤ ⨆ x : V, ((B.flip x φ : EReal) - (ρ x : EReal)) := by
    simpa [hρ0] using le_iSup (fun x : V ↦ ((B.flip x φ : EReal) - (ρ x : EReal))) 0
  refine le_antisymm (iSup_le fun x ↦ ?_) (iSup_le fun x ↦ ?_)
  · rw [coe_ennreal_sub_eq_max]
    exact max_le (le_iSup (fun y : V ↦ ((B.flip y φ : EReal) - (ρ y : EReal))) x) h0
  · refine le_trans ?_ (le_iSup (fun y : V ↦ ((ENNReal.ofReal (B φ y) - ρ y : ℝ≥0∞) : EReal)) x)
    rw [coe_ennreal_sub_eq_max]; exact le_max_left _ _

omit [AddCommGroup V] [Module ℝ V] in
private lemma lowerSemicontinuous_coe_ennreal_comp [TopologicalSpace V] {ρ : V → ℝ≥0∞}
    (hlsc : LowerSemicontinuous ρ) : LowerSemicontinuous (fun x ↦ (ρ x : EReal)) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]; intro y
  induction y with
  | bot => convert isOpen_univ using 1; ext x; simp [bot_lt_iff_ne_bot]
  | top => convert isOpen_empty using 1; ext x; simp
  | coe r =>
    rcases lt_or_ge r 0 with hr | hr
    · convert isOpen_univ using 1; ext x; simp only [mem_preimage, mem_Ioi, mem_univ, iff_true]
      exact (EReal.coe_lt_coe_iff.mpr hr).trans_le (EReal.coe_ennreal_nonneg _)
    · convert hlsc.isOpen_preimage (ENNReal.ofReal r) using 1
      ext x; simp only [mem_preimage, mem_Ioi]
      rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hr]

/-- Lower semicontinuity of `convexConjugate B ρ` with respect to any topology on `V'` making
each evaluation `φ ↦ B φ x` continuous. -/
theorem lowerSemicontinuous_convexConjugate_of_continuous [TopologicalSpace V']
    (B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hBc : ∀ x : V, Continuous fun φ : V' ↦ B φ x)
    (ρ : V → ℝ≥0∞) : LowerSemicontinuous (convexConjugate B ρ) := by
  rw [convexConjugate_def]
  refine lowerSemicontinuous_iSup fun x ↦ lowerSemicontinuous_iff_isOpen_preimage.mpr fun a ↦ ?_
  rcases eq_or_ne (ρ x) ⊤ with hx | hx
  · convert isOpen_empty using 1; ext φ; simp [hx]
  · convert isOpen_lt (continuous_const (y := a + ρ x))
      (ENNReal.continuous_ofReal.comp (hBc x)) using 1
    ext φ; simp [lt_tsub_iff_right]

/-- Weak-$*$ lower semicontinuity of `convexConjugate B ρ` on `WeakBilin B`. -/
theorem lowerSemicontinuous_convexConjugate (B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ρ : V → ℝ≥0∞) :
    LowerSemicontinuous (convexConjugate B ρ : WeakBilin B → ℝ≥0∞) :=
  lowerSemicontinuous_convexConjugate_of_continuous (V' := WeakBilin B) B
    (LinearMap.IsWeak.continuous_eval (WeakBilin.pairing B)) ρ

/-- Weak lower semicontinuity of `convexConjugate B.flip ψ` on `WeakBilin B.flip`. -/
theorem lowerSemicontinuous_convexConjugate_flip (B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ψ : V' → ℝ≥0∞) :
    LowerSemicontinuous (convexConjugate B.flip ψ : WeakBilin B.flip → ℝ≥0∞) :=
  lowerSemicontinuous_convexConjugate B.flip ψ

/-- **Fenchel--Moreau biconjugation** for grounded convex lower semicontinuous functionals
`ρ : V → ℝ≥0∞` when `B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ` represents every continuous linear functional
on `V`. -/
theorem IsGroundedConvex.convexConjugate_convexConjugate_eq [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
    {B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hB : ∀ ℓ : V →L[ℝ] ℝ, ∃ φ : V', ∀ x : V, B φ x = ℓ x)
    {ρ : V → ℝ≥0∞} (hρ : IsGroundedConvex ρ) (hlsc : LowerSemicontinuous ρ) :
    convexConjugate B.flip (convexConjugate B ρ) = ρ := by
  have hfm := TauCeti.fenchelConjugate_flip_fenchelConjugate_eq (B := B.flip)
    (fun ℓ ↦ hB ℓ) hρ.convex_epigraph (lowerSemicontinuous_coe_ennreal_comp hlsc)
    (fun _ ↦ EReal.coe_ennreal_ne_bot _)
  ext x
  rw [← EReal.coe_ennreal_eq_coe_ennreal_iff,
    coe_convexConjugate_eq_fenchelConjugate B.flip (convexConjugate_zero B ρ),
    funext (coe_convexConjugate_eq_fenchelConjugate B hρ.map_zero)]
  exact congr_fun hfm x

/-- Pointwise Fenchel--Moreau identity `convexConjugate B.flip (convexConjugate B ρ) x = ρ x`. -/
theorem IsGroundedConvex.convexConjugate_convexConjugate_apply [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
    {B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hB : ∀ ℓ : V →L[ℝ] ℝ, ∃ φ : V', ∀ x : V, B φ x = ℓ x)
    {ρ : V → ℝ≥0∞} (hρ : IsGroundedConvex ρ) (hlsc : LowerSemicontinuous ρ) (x : V) :
    convexConjugate B.flip (convexConjugate B ρ) x = ρ x :=
  congr_fun (hρ.convexConjugate_convexConjugate_eq hB hlsc) x

end ConjugateAndFenchelMoreau

/-! ### 5. Fundamental Luxemburg--Orlicz Inequalities and Dual Operator Norms -/

section LuxemburgOrliczDuality

variable {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']

/-- **Orlicz--Luxemburg upper bound**: `orliczFunctional B ρ x ≤ 2 * luxemburgFunctional ρ x`
for every functional `ρ : V → ℝ≥0∞` and every `x : V`. -/
theorem orliczFunctional_le_two_mul_luxemburgFunctional
    (B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ρ : V → ℝ≥0∞) (x : V) :
    orliczFunctional B ρ x ≤ 2 * luxemburgFunctional ρ x := by
  set S : Set ℝ≥0∞ := {r : ℝ≥0∞ | ∃ c : ℝ, 0 < c ∧ r = ENNReal.ofReal c ∧ ρ (c⁻¹ • x) ≤ 1}
  rw [luxemburgFunctional_apply]; change orliczFunctional B ρ x ≤ 2 * sInf S
  rcases S.eq_empty_or_nonempty with hS | hneS
  · simp [hS]
  · have : Nonempty S := hneS.to_subtype
    rw [sInf_eq_iInf', ENNReal.mul_iInf (by simp), orliczFunctional_apply]
    refine le_iInf fun ⟨_, c, hc, rfl, hcx⟩ ↦ iSup₂_le fun φ hφ ↦ ?_
    rw [convexConjugate_apply] at hφ
    have hyf := (le_iSup (fun y : V ↦ ENNReal.ofReal (B φ y) - ρ y) (c⁻¹ • x)).trans hφ
    have hle2 : ENNReal.ofReal (B φ (c⁻¹ • x)) ≤ 2 :=
      (tsub_le_iff_right.mp hyf).trans
        ((add_le_add_right hcx 1).trans_eq (by norm_num : (1 : ℝ≥0∞) + 1 = 2))
    rw [map_smul, smul_eq_mul] at hle2
    calc ENNReal.ofReal (B φ x)
      _ = ENNReal.ofReal c * ENNReal.ofReal (c⁻¹ * B φ x) := by
          rw [← ENNReal.ofReal_mul hc.le, mul_inv_cancel_left₀ hc.ne']
      _ ≤ ENNReal.ofReal c * 2 := by gcongr
      _ = 2 * ENNReal.ofReal c := mul_comm _ _

/-- **Luxemburg--Orlicz generalized Hölder inequality**:
`ENNReal.ofReal (B φ x)` is bounded by
`luxemburgFunctional (convexConjugate B ρ) φ * orliczFunctional B ρ x`. -/
theorem IsGroundedConvex.pairing_le_luxemburgFunctional_mul_orliczFunctional
    (B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ) {ρ : V → ℝ≥0∞} (hρ : IsGroundedConvex ρ)
    {φ : V'} (hφ : φ ∈ modularCone (convexConjugate B ρ))
    {x : V} (hx : orliczFunctional B ρ x < ⊤) :
    ENNReal.ofReal (B φ x) ≤
      luxemburgFunctional (convexConjugate B ρ) φ * orliczFunctional B ρ x := by
  set S : Set ℝ≥0∞ :=
    {r : ℝ≥0∞ | ∃ c : ℝ, 0 < c ∧ r = ENNReal.ofReal c ∧ convexConjugate B ρ (c⁻¹ • φ) ≤ 1}
  have : Nonempty S := (luxemburgFunctional_set_nonempty_of_lt_top
    (((hρ.convexConjugate_isGroundedConvex B).luxemburgFunctional_lt_top_iff φ).mpr
      hφ)).to_subtype
  rw [mul_comm, luxemburgFunctional_apply]
  change ENNReal.ofReal (B φ x) ≤ orliczFunctional B ρ x * sInf S
  rw [sInf_eq_iInf', ENNReal.mul_iInf fun htop _ ↦ absurd htop hx.ne]
  refine le_iInf fun ⟨_, c, hc, rfl, hcs⟩ ↦ ?_
  have h1 : ENNReal.ofReal (B (c⁻¹ • φ) x) ≤ orliczFunctional B ρ x := by
    rw [orliczFunctional_apply]
    exact le_iSup₂ (f := fun ψ (_ : convexConjugate B ρ ψ ≤ 1) ↦ ENNReal.ofReal (B ψ x))
      (c⁻¹ • φ) hcs
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
  calc ENNReal.ofReal (B φ x)
    _ = ENNReal.ofReal c * ENNReal.ofReal (c⁻¹ * B φ x) := by
        rw [← ENNReal.ofReal_mul hc.le, mul_inv_cancel_left₀ hc.ne']
    _ ≤ ENNReal.ofReal c * orliczFunctional B ρ x := by gcongr
    _ = orliczFunctional B ρ x * ENNReal.ofReal c := mul_comm _ _

private lemma IsGroundedConvex.rho_inv_smul_le_one_of_orliczFunctional_le
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
    {B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hB : ∀ ℓ : V →L[ℝ] ℝ, ∃ φ : V', ∀ x : V, B φ x = ℓ x)
    {ρ : V → ℝ≥0∞} (hρ : IsGroundedConvex ρ) (hlsc : LowerSemicontinuous ρ)
    {x : V} {c : ℝ} (hc : 0 < c) (hx : orliczFunctional B ρ x ≤ ENNReal.ofReal c) :
    ρ (c⁻¹ • x) ≤ 1 := by
  rw [← hρ.convexConjugate_convexConjugate_apply hB hlsc (c⁻¹ • x), convexConjugate_apply]
  rw [orliczFunctional_apply] at hx; refine iSup_le fun φ ↦ ?_
  rcases le_or_gt (convexConjugate B ρ φ) 1 with hψ1 | hψ1
  · have hBx : ENNReal.ofReal (B φ x) ≤ ENNReal.ofReal c :=
      (le_iSup₂ (f := fun ψ (_ : convexConjugate B ρ ψ ≤ 1) ↦ ENNReal.ofReal (B ψ x))
        φ hψ1).trans hx
    have hBcx : ENNReal.ofReal (B φ (c⁻¹ • x)) ≤ 1 := by
      rw [map_smul, smul_eq_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
      calc ENNReal.ofReal c⁻¹ * ENNReal.ofReal (B φ x)
        _ ≤ ENNReal.ofReal c⁻¹ * ENNReal.ofReal c := by gcongr
        _ = 1 := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), inv_mul_cancel₀ hc.ne',
            ENNReal.ofReal_one]
    exact tsub_le_iff_right.mpr ((LinearMap.flip_apply B φ (c⁻¹ • x) ▸ hBcx).trans le_self_add)
  · rcases eq_or_ne (convexConjugate B ρ φ) ⊤ with htop | hne
    · simp [htop]
    · set r : ℝ := (convexConjugate B ρ φ).toReal
      have hr0 : 0 < r := ENNReal.toReal_pos (zero_lt_one.trans hψ1).ne' hne
      have hr1 : 1 < r := (ENNReal.ofReal_lt_ofReal_iff hr0).mp
        (by rwa [ENNReal.ofReal_one, ENNReal.ofReal_toReal hne])
      have hconj1 : convexConjugate B ρ (r⁻¹ • φ) ≤ 1 := by
        refine ((hρ.convexConjugate_isGroundedConvex B).smul_le_of_le_one φ
          (inv_nonneg.mpr hr0.le) (inv_le_one_of_one_le₀ hr1.le)).trans_eq ?_
        rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_mul (inv_nonneg.mpr hr0.le),
          inv_mul_cancel₀ hr0.ne', ENNReal.ofReal_one]
      have hBx : ENNReal.ofReal (r⁻¹ * B φ x) ≤ ENNReal.ofReal c := by
        have hle := le_iSup₂ (f := fun ψ (_ : convexConjugate B ρ ψ ≤ 1) ↦ ENNReal.ofReal (B ψ x))
          (r⁻¹ • φ) hconj1
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at hle; exact hle.trans hx
      have hle_psi : ENNReal.ofReal (B φ (c⁻¹ • x)) ≤ convexConjugate B ρ φ := by
        rw [map_smul, smul_eq_mul, ← ENNReal.ofReal_toReal hne]
        calc ENNReal.ofReal (c⁻¹ * B φ x)
          _ = ENNReal.ofReal (c⁻¹ * r) * ENNReal.ofReal (r⁻¹ * B φ x) := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
          _ ≤ ENNReal.ofReal (c⁻¹ * r) * ENNReal.ofReal c := by gcongr
          _ = ENNReal.ofReal r := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
      rw [LinearMap.flip_apply, tsub_eq_zero_of_le hle_psi]; exact zero_le_one

/-- **Luxemburg--Orlicz inequality**: `luxemburgFunctional ρ x ≤ orliczFunctional B ρ x`
when `ρ` is grounded convex and lower semicontinuous and `B` represents `V →L[ℝ] ℝ`. -/
theorem IsGroundedConvex.luxemburgFunctional_le_orliczFunctional
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
    {B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hB : ∀ ℓ : V →L[ℝ] ℝ, ∃ φ : V', ∀ x : V, B φ x = ℓ x)
    {ρ : V → ℝ≥0∞} (hρ : IsGroundedConvex ρ) (hlsc : LowerSemicontinuous ρ) (x : V) :
    luxemburgFunctional ρ x ≤ orliczFunctional B ρ x := by
  refine le_of_forall_gt_imp_ge_of_dense fun u hu ↦ ?_
  rcases eq_or_ne u ⊤ with rfl | hne
  · exact le_top
  · have hu0 : 0 < u.toReal := ENNReal.toReal_pos (bot_le.trans_lt hu).ne' hne
    have hueq : u = ENNReal.ofReal u.toReal := (ENNReal.ofReal_toReal hne).symm
    exact (luxemburgFunctional_le_ofReal hu0
      (hρ.rho_inv_smul_le_one_of_orliczFunctional_le hB hlsc hu0 (hu.le.trans_eq hueq))).trans_eq
      hueq.symm

/-- Equivalence of finiteness of `orliczFunctional B ρ x` and membership in `modularCone ρ`. -/
theorem IsGroundedConvex.mem_modularCone_iff_orliczFunctional_lt_top
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
    {B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hB : ∀ ℓ : V →L[ℝ] ℝ, ∃ φ : V', ∀ x : V, B φ x = ℓ x)
    {ρ : V → ℝ≥0∞} (hρ : IsGroundedConvex ρ) (hlsc : LowerSemicontinuous ρ) (x : V) :
    orliczFunctional B ρ x < ⊤ ↔ x ∈ modularCone ρ := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · set c : ℝ := (orliczFunctional B ρ x).toReal + 1
    have hc : 0 < c := by positivity
    have hle : orliczFunctional B ρ x ≤ ENNReal.ofReal c := by
      rw [← ENNReal.ofReal_toReal hx.ne, ENNReal.ofReal_le_ofReal_iff hc.le]; linarith
    exact (hρ.mem_modularCone_iff x).mpr ⟨c⁻¹, inv_pos.mpr hc,
      (hρ.rho_inv_smul_le_one_of_orliczFunctional_le hB hlsc hc hle).trans_lt ENNReal.one_lt_top⟩
  · exact (orliczFunctional_le_two_mul_luxemburgFunctional B ρ x).trans_lt
      (ENNReal.mul_lt_top (by norm_num) ((hρ.luxemburgFunctional_lt_top_iff x).mpr hx))

/-- **Orlicz--Luxemburg pairing inequality**: `ENNReal.ofReal (B φ x)` is bounded by
`orliczFunctional B.flip (convexConjugate B ρ) φ * luxemburgFunctional ρ x`. -/
theorem IsGroundedConvex.pairing_le_orliczFunctional_mul_luxemburgFunctional
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
    {B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hB : ∀ ℓ : V →L[ℝ] ℝ, ∃ φ : V', ∀ x : V, B φ x = ℓ x)
    {ρ : V → ℝ≥0∞} (hρ : IsGroundedConvex ρ) (hlsc : LowerSemicontinuous ρ)
    {φ : V'} (hφ : orliczFunctional B.flip (convexConjugate B ρ) φ < ⊤)
    {x : V} (hx : x ∈ modularCone ρ) :
    ENNReal.ofReal (B φ x) ≤
      orliczFunctional B.flip (convexConjugate B ρ) φ * luxemburgFunctional ρ x := by
  have hx' : x ∈ modularCone (convexConjugate B.flip (convexConjugate B ρ)) := by
    rwa [hρ.convexConjugate_convexConjugate_eq hB hlsc]
  have h :=
    (hρ.convexConjugate_isGroundedConvex B).pairing_le_luxemburgFunctional_mul_orliczFunctional
      B.flip hx' hφ
  rwa [hρ.convexConjugate_convexConjugate_eq hB hlsc, LinearMap.flip_apply, mul_comm] at h

/-- Finiteness of `orliczFunctional B ρ x` on `modularCone ρ` (without `hlsc` or `hB`). -/
theorem IsGroundedConvex.orliczFunctional_lt_top_of_mem_modularCone
    (B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ) {ρ : V → ℝ≥0∞} (hρ : IsGroundedConvex ρ)
    {x : V} (hx : x ∈ modularCone ρ) : orliczFunctional B ρ x < ⊤ :=
  (orliczFunctional_le_two_mul_luxemburgFunctional B ρ x).trans_lt
    (ENNReal.mul_lt_top (by norm_num) ((hρ.luxemburgFunctional_lt_top_iff x).mpr hx))

/-- The Orlicz seminorm on `hρ.modularConeSubmodule hsym` for a symmetric grounded convex
functional `ρ`. -/
def IsGroundedConvex.orliczSeminorm {ρ : V → ℝ≥0∞} (hρ : IsGroundedConvex ρ)
    (B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hsym : ∀ x, ρ (-x) = ρ x) :
    Seminorm ℝ (hρ.modularConeSubmodule hsym) :=
  Seminorm.of (fun x ↦ (orliczFunctional B ρ x.val).toReal)
    (fun x y ↦ by
      have hx := (hρ.orliczFunctional_lt_top_of_mem_modularCone B x.property).ne
      have hy := (hρ.orliczFunctional_lt_top_of_mem_modularCone B y.property).ne
      exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hx, hy⟩)
        (orliczFunctional_add_le B ρ x.val y.val)).trans_eq (ENNReal.toReal_add hx hy))
    (fun a x ↦ by
      change (orliczFunctional B ρ (a • x.val)).toReal = ‖a‖ * (orliczFunctional B ρ x.val).toReal
      rcases le_total 0 a with ha | ha
      · rw [orliczFunctional_smul B ρ x.val ha, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal ha, Real.norm_of_nonneg ha]
      · have hneg : a • x.val = -((-a) • x.val) := by rw [neg_smul, neg_neg]
        rw [hneg, orliczFunctional_neg_of_symm B hsym, orliczFunctional_smul B ρ x.val
          (neg_nonneg.mpr ha), ENNReal.toReal_mul, ENNReal.toReal_ofReal (neg_nonneg.mpr ha),
          Real.norm_of_nonpos ha])

@[simp, grind =]
theorem IsGroundedConvex.orliczSeminorm_apply {ρ : V → ℝ≥0∞} (hρ : IsGroundedConvex ρ)
    (B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hsym : ∀ x, ρ (-x) = ρ x) (x : hρ.modularConeSubmodule hsym) :
    hρ.orliczSeminorm B hsym x = (orliczFunctional B ρ x.val).toReal := by rfl

/-- Type copy of `hρ.modularConeSubmodule hsym` equipped with the Orlicz seminorm. -/
@[expose]
def IsGroundedConvex.OrliczModule {ρ : V → ℝ≥0∞} (hρ : IsGroundedConvex ρ) :
    (V' →ₗ[ℝ] V →ₗ[ℝ] ℝ) → (∀ x, ρ (-x) = ρ x) → Type _ :=
  fun _ hsym ↦ hρ.modularConeSubmodule hsym

/-- Canonical `SeminormedAddCommGroup` instance on `hρ.OrliczModule B hsym`. -/
instance IsGroundedConvex.instSeminormedAddCommGroupOrliczModule {ρ : V → ℝ≥0∞}
    (hρ : IsGroundedConvex ρ) (B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hsym : ∀ x, ρ (-x) = ρ x) :
    SeminormedAddCommGroup (hρ.OrliczModule B hsym) :=
  (hρ.orliczSeminorm B hsym).toAddGroupSeminorm.toSeminormedAddCommGroup

/-- Canonical `NormedSpace ℝ` instance on `hρ.OrliczModule B hsym`. -/
instance IsGroundedConvex.instNormedSpaceOrliczModule {ρ : V → ℝ≥0∞} (hρ : IsGroundedConvex ρ)
    (B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hsym : ∀ x, ρ (-x) = ρ x) : NormedSpace ℝ (hρ.OrliczModule B hsym)
    where
  toModule := (hρ.modularConeSubmodule hsym).module
  norm_smul_le a x := (map_smul_eq_mul (hρ.orliczSeminorm B hsym) a x).le

/-- Coercion of `hρ.OrliczModule B hsym` to the ambient vector space `V`. -/
instance IsGroundedConvex.instCoeOutOrliczModule {ρ : V → ℝ≥0∞} (hρ : IsGroundedConvex ρ)
    (B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hsym : ∀ x, ρ (-x) = ρ x) : CoeOut (hρ.OrliczModule B hsym) V :=
  ⟨Subtype.val⟩

/-- Linear equivalence `hρ.modularConeSubmodule hsym ≃ₗ[ℝ] hρ.OrliczModule B hsym`. -/
@[expose]
def IsGroundedConvex.toOrliczModule {ρ : V → ℝ≥0∞} (hρ : IsGroundedConvex ρ)
    (B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hsym : ∀ x, ρ (-x) = ρ x) :
    hρ.modularConeSubmodule hsym ≃ₗ[ℝ] hρ.OrliczModule B hsym := LinearEquiv.refl ℝ _

/-- Every vector in `hρ.OrliczModule B hsym` belongs to `modularCone ρ`. -/
theorem IsGroundedConvex.coe_orliczModule_mem {ρ : V → ℝ≥0∞} (hρ : IsGroundedConvex ρ)
    (B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hsym : ∀ x, ρ (-x) = ρ x) (x : hρ.OrliczModule B hsym) :
    (x : V) ∈ modularCone ρ := (hρ.mem_modularConeSubmodule hsym).mp x.property

@[simp, grind =]
theorem IsGroundedConvex.coe_toOrliczModule {ρ : V → ℝ≥0∞} (hρ : IsGroundedConvex ρ)
    (B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hsym : ∀ x, ρ (-x) = ρ x) (x : hρ.modularConeSubmodule hsym) :
    ((hρ.toOrliczModule B hsym x : hρ.OrliczModule B hsym) : V) = x.val := by rfl

@[simp, grind =]
theorem IsGroundedConvex.norm_orliczModule {ρ : V → ℝ≥0∞} (hρ : IsGroundedConvex ρ)
    (B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hsym : ∀ x, ρ (-x) = ρ x) (x : hρ.OrliczModule B hsym) :
    ‖x‖ = (orliczFunctional B ρ (x : V)).toReal := hρ.orliczSeminorm_apply B hsym x

private lemma abs_le_toReal_mul_of_pairing {r : ℝ} {M N : ℝ≥0∞} (hM : M ≠ ⊤) (hN : N ≠ ⊤)
    (hpos : ENNReal.ofReal r ≤ M * N) (hneg : ENNReal.ofReal (-r) ≤ M * N) :
    |r| ≤ M.toReal * N.toReal := by
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hM, ENNReal.ofReal_toReal hN]
  rcases le_total 0 r with h | h
  · rwa [abs_of_nonneg h]
  · rwa [abs_of_nonpos h]

private lemma opNorm_luxemburg_eq_iSup {B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ} {ρ : V → ℝ≥0∞}
    (hρ : IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x) (φ : V')
    (f : hρ.LuxemburgModule hsym →L[ℝ] ℝ)
    (hf : ∀ x : hρ.LuxemburgModule hsym, f x = B φ (x : V)) :
    ENNReal.ofReal ‖f‖ = ⨆ (x : V) (_ : ρ x ≤ 1), ENNReal.ofReal (B φ x) := by
  set S : ℝ≥0∞ := ⨆ (x : V) (_ : ρ x ≤ 1), ENNReal.ofReal (B φ x)
  refine le_antisymm ?_ (iSup₂_le fun x hx ↦ ?_)
  · rcases eq_or_ne S ⊤ with htop | hne
    · rw [htop]; exact le_top
    · rw [← ENNReal.ofReal_toReal hne, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg]
      refine ContinuousLinearMap.opNorm_le_bound f ENNReal.toReal_nonneg fun x ↦ ?_
      rw [Real.norm_eq_abs, hf x, hρ.norm_luxemburgModule hsym x]
      have hxlux : luxemburgFunctional ρ (x : V) < ⊤ :=
        (hρ.luxemburgFunctional_lt_top_iff (x : V)).mpr (hρ.coe_luxemburgModule_mem hsym x)
      set T : Set ℝ≥0∞ :=
        {r : ℝ≥0∞ | ∃ c : ℝ, 0 < c ∧ r = ENNReal.ofReal c ∧ ρ (c⁻¹ • (x : V)) ≤ 1}
      have : Nonempty T := (luxemburgFunctional_set_nonempty_of_lt_top hxlux).to_subtype
      have hunit : ∀ y : V, ρ y ≤ 1 → ENNReal.ofReal |B φ y| ≤ S := fun y hy ↦ by
        rcases le_total 0 (B φ y) with hBy | hBy
        · rw [abs_of_nonneg hBy]
          exact le_iSup₂ (f := fun z (_ : ρ z ≤ 1) ↦ ENNReal.ofReal (B φ z)) y hy
        · rw [abs_of_nonpos hBy, ← map_neg]
          exact le_iSup₂ (f := fun z (_ : ρ z ≤ 1) ↦ ENNReal.ofReal (B φ z)) (-y) (by rwa [hsym])
      have hbound : ENNReal.ofReal |B φ (x : V)| ≤ S * luxemburgFunctional ρ (x : V) := by
        rw [luxemburgFunctional_apply]; change ENNReal.ofReal |B φ (x : V)| ≤ S * sInf T
        rw [sInf_eq_iInf', ENNReal.mul_iInf fun hS _ ↦ absurd hS hne]
        refine le_iInf fun ⟨_, c, hc, rfl, hcx⟩ ↦ ?_
        have hBcx := hunit (c⁻¹ • (x : V)) hcx
        rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hc)] at hBcx
        calc ENNReal.ofReal |B φ (x : V)|
          _ = ENNReal.ofReal c * ENNReal.ofReal (c⁻¹ * |B φ (x : V)|) := by
              rw [← ENNReal.ofReal_mul hc.le, mul_inv_cancel_left₀ hc.ne']
          _ ≤ ENNReal.ofReal c * S := by gcongr
          _ = S * ENNReal.ofReal c := mul_comm _ _
      exact abs_le_toReal_mul_of_pairing hne hxlux.ne
        ((ENNReal.ofReal_le_ofReal (le_abs_self _)).trans hbound)
        ((ENNReal.ofReal_le_ofReal (neg_le_abs _)).trans hbound)
  · set x' : hρ.LuxemburgModule hsym := hρ.toLuxemburgModule hsym
      ⟨x, (hρ.mem_modularConeSubmodule hsym).mpr
        (hρ.modularDomain_subset_modularCone (hx.trans_lt ENNReal.one_lt_top))⟩
    have hxnorm : ‖x'‖ ≤ 1 := by
      rw [hρ.norm_luxemburgModule hsym x', hρ.coe_toLuxemburgModule hsym]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top
        (luxemburgFunctional_le_of_le_one hx)).trans_eq ENNReal.toReal_one
    exact ENNReal.ofReal_le_ofReal ((hf x').symm.trans_le ((le_abs_self _).trans
      ((f.le_opNorm x').trans (mul_le_of_le_one_right (norm_nonneg f) hxnorm))))

/-- Restriction of `φ : V'` to a continuous linear functional on `hρ.LuxemburgModule hsym` when
`orliczFunctional B.flip (convexConjugate B ρ) φ < ⊤`. -/
def IsGroundedConvex.toLuxemburgCLM [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] {B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hB : ∀ ℓ : V →L[ℝ] ℝ, ∃ φ : V', ∀ x : V, B φ x = ℓ x)
    {ρ : V → ℝ≥0∞} (hρ : IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x)
    (hlsc : LowerSemicontinuous ρ) (φ : V')
    (hφ : orliczFunctional B.flip (convexConjugate B ρ) φ < ⊤) :
    hρ.LuxemburgModule hsym →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ((B φ).comp ((hρ.modularConeSubmodule hsym).subtype.comp
      (hρ.toLuxemburgModule hsym).symm.toLinearMap))
    (orliczFunctional B.flip (convexConjugate B ρ) φ).toReal
    (fun x ↦ by
      rw [Real.norm_eq_abs, hρ.norm_luxemburgModule hsym x]
      change |B φ (x : V)| ≤ (orliczFunctional B.flip (convexConjugate B ρ) φ).toReal *
        (luxemburgFunctional ρ (x : V)).toReal
      have hx := hρ.coe_luxemburgModule_mem hsym x
      have hneg := hρ.pairing_le_orliczFunctional_mul_luxemburgFunctional hB hlsc
        (by rwa [orliczFunctional_neg_of_symm B.flip (convexConjugate_neg_of_symm B hsym)]) hx
      rw [orliczFunctional_neg_of_symm B.flip (convexConjugate_neg_of_symm B hsym),
        map_neg, LinearMap.neg_apply] at hneg
      exact abs_le_toReal_mul_of_pairing hφ.ne
        ((hρ.luxemburgFunctional_lt_top_iff (x : V)).mpr hx).ne
        (hρ.pairing_le_orliczFunctional_mul_luxemburgFunctional hB hlsc hφ hx) hneg)

@[simp, grind =]
theorem IsGroundedConvex.toLuxemburgCLM_apply [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] {B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hB : ∀ ℓ : V →L[ℝ] ℝ, ∃ φ : V', ∀ x : V, B φ x = ℓ x)
    {ρ : V → ℝ≥0∞} (hρ : IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x)
    (hlsc : LowerSemicontinuous ρ) (φ : V')
    (hφ : orliczFunctional B.flip (convexConjugate B ρ) φ < ⊤) (x : hρ.LuxemburgModule hsym) :
    hρ.toLuxemburgCLM hB hsym hlsc φ hφ x = B φ (x : V) := by rfl

/-- **Dual Orlicz norm = Luxemburg operator norm** (for any `ContinuousLinearMap` representing
`φ` on `hρ.LuxemburgModule hsym`). -/
theorem IsGroundedConvex.orliczFunctional_dual_eq_opNorm_of_clm
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
    {B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hB : ∀ ℓ : V →L[ℝ] ℝ, ∃ φ : V', ∀ x : V, B φ x = ℓ x)
    {ρ : V → ℝ≥0∞} (hρ : IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x)
    (hlsc : LowerSemicontinuous ρ) (φ : V') (f : hρ.LuxemburgModule hsym →L[ℝ] ℝ)
    (hf : ∀ x : hρ.LuxemburgModule hsym, f x = B φ (x : V)) :
    ENNReal.ofReal ‖f‖ = orliczFunctional B.flip (convexConjugate B ρ) φ := by
  rw [opNorm_luxemburg_eq_iSup hρ hsym φ f hf, orliczFunctional_apply,
    hρ.convexConjugate_convexConjugate_eq hB hlsc]; rfl

/-- **Dual Orlicz norm = operator norm of `hρ.toLuxemburgCLM`**. -/
theorem IsGroundedConvex.orliczFunctional_dual_eq_opNorm
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
    {B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hB : ∀ ℓ : V →L[ℝ] ℝ, ∃ φ : V', ∀ x : V, B φ x = ℓ x)
    {ρ : V → ℝ≥0∞} (hρ : IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x)
    (hlsc : LowerSemicontinuous ρ) (φ : V')
    (hφ : orliczFunctional B.flip (convexConjugate B ρ) φ < ⊤) :
    ENNReal.ofReal ‖hρ.toLuxemburgCLM hB hsym hlsc φ hφ‖ =
      orliczFunctional B.flip (convexConjugate B ρ) φ :=
  hρ.orliczFunctional_dual_eq_opNorm_of_clm hB hsym hlsc φ _
    (hρ.toLuxemburgCLM_apply hB hsym hlsc φ hφ)

/-- Restriction of `φ : V'` to a continuous linear functional on `hρ.OrliczModule B hsym` when
`φ ∈ modularCone (convexConjugate B ρ)`. -/
def IsGroundedConvex.toOrliczCLM {ρ : V → ℝ≥0∞} (hρ : IsGroundedConvex ρ)
    (B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hsym : ∀ x, ρ (-x) = ρ x) (φ : V')
    (hφ : φ ∈ modularCone (convexConjugate B ρ)) : hρ.OrliczModule B hsym →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ((B φ).comp ((hρ.modularConeSubmodule hsym).subtype.comp
      (hρ.toOrliczModule B hsym).symm.toLinearMap))
    (luxemburgFunctional (convexConjugate B ρ) φ).toReal
    (fun x ↦ by
      rw [Real.norm_eq_abs, hρ.norm_orliczModule B hsym x]
      change |B φ (x : V)| ≤ (luxemburgFunctional (convexConjugate B ρ) φ).toReal *
        (orliczFunctional B ρ (x : V)).toReal
      have hx := hρ.coe_orliczModule_mem B hsym x
      have hxorl := hρ.orliczFunctional_lt_top_of_mem_modularCone B hx
      have hneg := hρ.pairing_le_luxemburgFunctional_mul_orliczFunctional B
        (neg_mem_modularCone_of_symm (convexConjugate_neg_of_symm B hsym) hφ) hxorl
      rw [luxemburgFunctional_neg_of_symm (convexConjugate_neg_of_symm B hsym),
        map_neg, LinearMap.neg_apply] at hneg
      exact abs_le_toReal_mul_of_pairing
        ((hρ.convexConjugate_isGroundedConvex B).luxemburgFunctional_lt_top_iff φ |>.mpr hφ).ne
        hxorl.ne (hρ.pairing_le_luxemburgFunctional_mul_orliczFunctional B hφ hxorl) hneg)

@[simp, grind =]
theorem IsGroundedConvex.toOrliczCLM_apply {ρ : V → ℝ≥0∞} (hρ : IsGroundedConvex ρ)
    (B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hsym : ∀ x, ρ (-x) = ρ x) (φ : V')
    (hφ : φ ∈ modularCone (convexConjugate B ρ)) (x : hρ.OrliczModule B hsym) :
    hρ.toOrliczCLM B hsym φ hφ x = B φ (x : V) := by rfl

/-- **Dual Luxemburg norm = Orlicz operator norm** (for any `ContinuousLinearMap` representing
`φ` on `hρ.OrliczModule B hsym`). -/
theorem IsGroundedConvex.luxemburgFunctional_dual_eq_opNorm_of_clm
    (B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ) {ρ : V → ℝ≥0∞} (hρ : IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) (φ : V') (f : hρ.OrliczModule B hsym →L[ℝ] ℝ)
    (hf : ∀ x : hρ.OrliczModule B hsym, f x = B φ (x : V)) :
    ENNReal.ofReal ‖f‖ = luxemburgFunctional (convexConjugate B ρ) φ := by
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne (luxemburgFunctional (convexConjugate B ρ) φ) ⊤ with htop | hne
    · rw [htop]; exact le_top
    · rw [← ENNReal.ofReal_toReal hne, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg]
      refine ContinuousLinearMap.opNorm_le_bound f ENNReal.toReal_nonneg fun x ↦ ?_
      rw [Real.norm_eq_abs, hf x, hρ.norm_orliczModule B hsym x]
      have hx := hρ.coe_orliczModule_mem B hsym x
      have hφ : φ ∈ modularCone (convexConjugate B ρ) :=
        ((hρ.convexConjugate_isGroundedConvex B).luxemburgFunctional_lt_top_iff φ).mp hne.lt_top
      have hxorl := hρ.orliczFunctional_lt_top_of_mem_modularCone B hx
      have hneg := hρ.pairing_le_luxemburgFunctional_mul_orliczFunctional B
        (neg_mem_modularCone_of_symm (convexConjugate_neg_of_symm B hsym) hφ) hxorl
      rw [luxemburgFunctional_neg_of_symm (convexConjugate_neg_of_symm B hsym),
        map_neg, LinearMap.neg_apply] at hneg
      exact abs_le_toReal_mul_of_pairing hne hxorl.ne
        (hρ.pairing_le_luxemburgFunctional_mul_orliczFunctional B hφ hxorl) hneg
  · have horl_le : ∀ x : V, orliczFunctional B ρ x ≤ 1 + ρ x := fun x ↦ by
      rw [orliczFunctional_apply]; refine iSup₂_le fun ψ hψ ↦ tsub_le_iff_right.mp ?_
      rw [convexConjugate_apply] at hψ
      exact (le_iSup (fun y : V ↦ ENNReal.ofReal (B ψ y) - ρ y) x).trans hψ
    have hconj_le : ∀ {c : ℝ}, 0 < c →
        (∀ x ∈ modularDomain ρ, B φ x ≤ c * (orliczFunctional B ρ x).toReal) →
        convexConjugate B ρ (c⁻¹ • φ) ≤ 1 := fun {c} hc hBc ↦ by
      rw [convexConjugate_apply]; refine iSup_le fun x ↦ ?_
      rcases eq_or_ne (ρ x) ⊤ with htop | hfin
      · simp [htop]
      · have hxdom : x ∈ modularDomain ρ := hfin.lt_top
        have hxorl : orliczFunctional B ρ x ≠ ⊤ :=
          (hρ.orliczFunctional_lt_top_of_mem_modularCone B
            (hρ.modularDomain_subset_modularCone hxdom)).ne
        have h1 : ENNReal.ofReal (B (c⁻¹ • φ) x) ≤ orliczFunctional B ρ x := by
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ← ENNReal.ofReal_toReal hxorl]
          exact ENNReal.ofReal_le_ofReal ((inv_mul_le_iff₀ hc).mpr (hBc x hxdom))
        exact tsub_le_iff_right.mpr (h1.trans (horl_le x))
    rcases eq_or_lt_of_le (norm_nonneg f) with h0 | hpos
    · refine (le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_).trans bot_le
      rcases eq_or_ne r ⊤ with rfl | hrne
      · exact le_top
      · have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr.ne' hrne
        refine (luxemburgFunctional_le_ofReal hrpos (hconj_le hrpos fun x hxdom ↦ ?_)).trans_eq
          (ENNReal.ofReal_toReal hrne)
        set x' : hρ.OrliczModule B hsym := hρ.toOrliczModule B hsym
          ⟨x, (hρ.mem_modularConeSubmodule hsym).mpr
            (hρ.modularDomain_subset_modularCone hxdom)⟩
        have hBx0 : B φ x = 0 := abs_nonpos_iff.mp
          (by simpa [hf x', x', hρ.coe_toOrliczModule B hsym, ← h0] using f.le_opNorm x')
        rw [hBx0]; exact mul_nonneg hrpos.le ENNReal.toReal_nonneg
    · refine luxemburgFunctional_le_ofReal hpos (hconj_le hpos fun x hxdom ↦ ?_)
      set x' : hρ.OrliczModule B hsym := hρ.toOrliczModule B hsym
        ⟨x, (hρ.mem_modularConeSubmodule hsym).mpr (hρ.modularDomain_subset_modularCone hxdom)⟩
      exact ((hf x').symm.trans_le ((le_abs_self _).trans (f.le_opNorm x'))).trans_eq
        (congrArg (‖f‖ * ·) (hρ.norm_orliczModule B hsym x'))

/-- **Dual Luxemburg norm = operator norm of `hρ.toOrliczCLM`**. -/
theorem IsGroundedConvex.luxemburgFunctional_dual_eq_opNorm
    (B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ) {ρ : V → ℝ≥0∞} (hρ : IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) (φ : V') (hφ : φ ∈ modularCone (convexConjugate B ρ)) :
    ENNReal.ofReal ‖hρ.toOrliczCLM B hsym φ hφ‖ =
      luxemburgFunctional (convexConjugate B ρ) φ :=
  hρ.luxemburgFunctional_dual_eq_opNorm_of_clm B hsym φ _ (hρ.toOrliczCLM_apply B hsym φ hφ)

end LuxemburgOrliczDuality

/-! ### 6. Quadratic Modular Witness and Sharpness of Factor-Two Duality -/

section QuadraticModularWitness

/-- The canonical quadratic modular functional `x ↦ ENNReal.ofReal (x ^ 2 / 2)` on `ℝ`. -/
def quadraticModular (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (x ^ 2 / 2)

/-- Definitional expansion of `Convex.quadraticModular`. -/
theorem quadraticModular_def : quadraticModular = fun x : ℝ ↦ ENNReal.ofReal (x ^ 2 / 2) := by rfl

@[simp, grind =]
theorem quadraticModular_apply (x : ℝ) : quadraticModular x = ENNReal.ofReal (x ^ 2 / 2) := by rfl

/-- Evenness of `quadraticModular`. -/
theorem quadraticModular_neg (x : ℝ) : quadraticModular (-x) = quadraticModular x := by simp

/-- Grounded convexity of `quadraticModular`. -/
theorem isGroundedConvex_quadraticModular : IsGroundedConvex quadraticModular := by
  refine ⟨by simp, fun x y a b ha hb hab ↦ ?_⟩
  simp only [quadraticModular_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [show 0 ≤ a * b * (x - y) ^ 2 by positivity])

/-- Lower semicontinuity of `quadraticModular` on `ℝ`. -/
theorem lowerSemicontinuous_quadraticModular : LowerSemicontinuous quadraticModular := by
  rw [quadraticModular_def]
  exact (ENNReal.continuous_ofReal.comp ((continuous_pow 2).div_const 2)).lowerSemicontinuous

/-- `quadraticModular` is not positively homogeneous of degree `1`. -/
theorem not_isPosHomogeneous_one_quadraticModular : ¬ IsPosHomogeneous 1 quadraticModular := by
  intro h; have h2 := h 2 2 (by norm_num)
  simp only [quadraticModular_apply, smul_eq_mul, Real.rpow_one] at h2
  rw [← ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)] at h2
  norm_num at h2

/-- Self-conjugacy of `quadraticModular` under the standard multiplication pairing on `ℝ`. -/
theorem convexConjugate_quadraticModular (φ : ℝ) :
    convexConjugate (LinearMap.mul ℝ ℝ) quadraticModular φ = quadraticModular φ := by
  rw [convexConjugate_apply, quadraticModular_apply]
  refine le_antisymm (iSup_le fun x ↦ ?_) ?_
  · rw [quadraticModular_apply, tsub_le_iff_right,
      ← ENNReal.ofReal_add (by positivity : 0 ≤ φ ^ 2 / 2) (by positivity : 0 ≤ x ^ 2 / 2)]
    exact ENNReal.ofReal_le_ofReal
      (by simp only [LinearMap.mul_apply']; nlinarith [sq_nonneg (x - φ)])
  · refine le_trans ?_ (le_iSup (fun x : ℝ ↦
      ENNReal.ofReal (LinearMap.mul ℝ ℝ φ x) - quadraticModular x) φ)
    simp only [LinearMap.mul_apply', quadraticModular_apply,
      ← ENNReal.ofReal_sub _ (by positivity : 0 ≤ φ ^ 2 / 2)]
    exact le_of_eq (by ring_nf)

/-- Exact Luxemburg gauge of `quadraticModular`: `|x| / √2`. -/
theorem luxemburgFunctional_quadraticModular (x : ℝ) :
    luxemburgFunctional quadraticModular x = ENNReal.ofReal (|x| / √2) := by
  have hsq2 : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : luxemburgFunctional quadraticModular 1 = ENNReal.ofReal (1 / √2) := by
    refine le_antisymm ?_ ?_
    · refine luxemburgFunctional_le_ofReal (div_pos zero_lt_one hsq2) ?_
      simp [quadraticModular_apply, one_div]
    · rw [luxemburgFunctional_apply]; refine le_sInf ?_; rintro _ ⟨c, hc, rfl, hcx⟩
      simp only [quadraticModular_apply, smul_eq_mul, mul_one] at hcx
      have hc1 : c⁻¹ ^ 2 / 2 ≤ 1 := ENNReal.ofReal_le_one.mp hcx
      have h : 1 ≤ 2 * c ^ 2 := by
        rw [inv_pow, inv_eq_one_div, div_div, div_le_one (by positivity)] at hc1; linarith
      have hc2 : 1 ≤ (√2 * c) ^ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀' hsq2).mpr (by nlinarith [mul_pos hsq2 hc]))
  conv_lhs => rw [show x = x • (1 : ℝ) by simp]
  rw [isGroundedConvex_quadraticModular.luxemburgFunctional_smul_of_symm quadraticModular_neg,
    h1, ← ENNReal.ofReal_mul (abs_nonneg x), mul_one_div]

/-- Exact Orlicz gauge of `quadraticModular`: `√2 * |x|`. -/
theorem orliczFunctional_quadraticModular (x : ℝ) :
    orliczFunctional (LinearMap.mul ℝ ℝ) quadraticModular x = ENNReal.ofReal (√2 * |x|) := by
  have h1 : orliczFunctional (LinearMap.mul ℝ ℝ) quadraticModular 1 = ENNReal.ofReal √2 := by
    rw [orliczFunctional_apply]
    refine le_antisymm (iSup₂_le fun φ hφ ↦ ?_) ?_
    · rw [convexConjugate_quadraticModular, quadraticModular_apply] at hφ
      have hφ1 : φ ^ 2 / 2 ≤ 1 := ENNReal.ofReal_le_one.mp hφ
      have hφ2 : φ ≤ √2 := by
        by_contra! hlt
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      simpa using ENNReal.ofReal_le_ofReal hφ2
    · refine le_trans ?_ (le_iSup₂
        (f := fun ψ (_ : convexConjugate (LinearMap.mul ℝ ℝ) quadraticModular ψ ≤ 1) ↦
          ENNReal.ofReal (LinearMap.mul ℝ ℝ ψ 1)) √2 (by simp [convexConjugate_quadraticModular]))
      simp
  rcases le_total 0 x with hx0 | hx0
  · conv_lhs => rw [show x = x • (1 : ℝ) by simp]
    rw [orliczFunctional_smul _ _ 1 hx0, h1,
      ← ENNReal.ofReal_mul hx0, abs_of_nonneg hx0, mul_comm]
  · conv_lhs => rw [show x = -((-x) • (1 : ℝ)) by simp]
    rw [orliczFunctional_neg_of_symm _ quadraticModular_neg,
      orliczFunctional_smul _ _ 1 (neg_nonneg.mpr hx0), h1,
      ← ENNReal.ofReal_mul (neg_nonneg.mpr hx0), abs_of_nonpos hx0, mul_comm]

/-- Sharpness of the constant `2` in `orliczFunctional_le_two_mul_luxemburgFunctional`: for the
quadratic modular on `ℝ`, the Orlicz gauge equals `2` times the Luxemburg gauge everywhere. -/
theorem orliczFunctional_quadraticModular_eq_two_mul_luxemburgFunctional (x : ℝ) :
    orliczFunctional (LinearMap.mul ℝ ℝ) quadraticModular x =
      2 * luxemburgFunctional quadraticModular x := by
  rw [orliczFunctional_quadraticModular, luxemburgFunctional_quadraticModular,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; have hne : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp; rw [Real.sq_sqrt (by norm_num)]; ring

end QuadraticModularWitness

end Convex
