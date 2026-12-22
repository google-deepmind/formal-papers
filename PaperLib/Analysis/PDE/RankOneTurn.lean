/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Rank-One Turning Operators, Formal Adjoints, and Weighted Pseudo-Inverses

General measure-theoretic rank-one velocity turning operators
`(L φ)(v) = μ (q(v) ∫ φ dν - φ(v))` and their formal adjoints
`(L* φ)(v) = μ (∫ q φ dν - φ(v))` on arbitrary measurable spaces `(V, ν)`, together with
formal duality, nullspace characterizations, weighted `L²_{q⁻¹}` and `L²_q` pseudo-inverse and
exact range theorems, even-kernel odd-observable solvability, and concrete `AddCircle (2π)`
witnesses and unweighted-mean-zero counterexamples.

## Main declarations

- Operators & algebraic API: `rankOneTurnOp`, `rankOneTurnAdjoint`, `rankOneTurnOp_def`,
  `rankOneTurnAdjoint_def`, `rankOneTurnOp_apply`, `rankOneTurnAdjoint_apply`,
  `integral_mul_rankOneTurnOp_eq`.
- Nullspaces: `rankOneTurnOp_smul_self`, `eq_integral_smul_of_rankOneTurnOp_eq_zero`,
  `rankOneTurnOp_eq_zero_iff`, `rankOneTurnAdjoint_const`,
  `eq_const_integral_of_rankOneTurnAdjoint_eq_zero`, `rankOneTurnAdjoint_eq_zero_iff`.
- Forward weighted `L²_{q⁻¹}` pseudo-inverse & range: `integral_rankOneTurnOp_eq_zero`,
  `rankOneTurnOp_pseudoInv`, `rankOneTurnOp_eq_of_integral_eq_zero`,
  `exists_rankOneTurnOp_eq_iff`, `integral_mul_rankOneTurnOp_div_eq`.
- Adjoint weighted `L²_q` pseudo-inverse & range: `integral_mul_rankOneTurnAdjoint_eq_zero`,
  `rankOneTurnAdjoint_pseudoInv`, `rankOneTurnAdjoint_eq_of_integral_mul_eq_zero`,
  `exists_rankOneTurnAdjoint_eq_iff`, `integral_mul_mul_rankOneTurnAdjoint_eq`,
  `exists_rankOneTurnAdjoint_eq_iff_of_uniform`, `integral_mul_eq_zero_of_symm`,
  `rankOneTurnAdjoint_neg_inv_of_symm`.
- Concrete `AddCircle (2π)` witnesses & sharpness counterexamples:
  `integral_haarAddCircle_cos_two_smul_eq_zero`,
  `integral_nonUniform_mul_cos_two_smul_haarAddCircle`,
  `rankOneTurnAdjoint_nonUniform_even_witness`,
  `not_exists_rankOneTurnAdjoint_eq_of_mean_zero_witness`,
  `rankOneTurnAdjoint_neg_inv_ne_of_mean_zero_witness`,
  `rankOneTurnOp_nonUniform_even_witness`,
  `rankOneTurnOp_const_and_adjoint_self_ne_zero_witness`.

## References

* Thomas Hillen, Maria R. D'Orsogna, Jacob C. Mantooth, Alan E. Lindsay, *Mean First Passage
  Times for Transport Equations*, arXiv:2404.00400 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Filter

namespace KineticTransport

section Operators

variable {V : Type*} [MeasurableSpace V]

/-! ### 1. Pointwise rank-one turning operator, formal adjoint, and algebraic API -/

/-- Pointwise rank-one turning operator `(L φ)(v) = μ * (q(v) * ∫ φ dν - φ(v))` on `(V, ν)`. -/
def rankOneTurnOp (ν : Measure V) (μ : ℝ) (q φ : V → ℝ) (v : V) : ℝ :=
  μ * (q v * ∫ v', φ v' ∂ν - φ v)

/-- Unfolding lemma for `rankOneTurnOp`. -/
theorem rankOneTurnOp_def (ν : Measure V) (μ : ℝ) (q φ : V → ℝ) :
    rankOneTurnOp ν μ q φ = fun v ↦ μ * (q v * ∫ v', φ v' ∂ν - φ v) := by
  funext v; rw [rankOneTurnOp]

/-- Pointwise evaluation lemma for `rankOneTurnOp`. -/
@[simp, grind =] theorem rankOneTurnOp_apply (ν : Measure V) (μ : ℝ) (q φ : V → ℝ) (v : V) :
    rankOneTurnOp ν μ q φ v = μ * (q v * ∫ v', φ v' ∂ν - φ v) := by
  rw [rankOneTurnOp]

/-- `rankOneTurnOp` vanishes on the zero function. -/
@[simp] theorem rankOneTurnOp_zero (ν : Measure V) (μ : ℝ) (q : V → ℝ) :
    rankOneTurnOp ν μ q 0 = 0 := by
  ext v; simp

/-- `rankOneTurnOp` vanishes when the turning rate is zero. -/
@[simp] theorem rankOneTurnOp_zero_rate (ν : Measure V) (q φ : V → ℝ) :
    rankOneTurnOp ν 0 q φ = 0 := by
  ext v; simp

/-- Negation equivariance of `rankOneTurnOp`. -/
@[simp] theorem rankOneTurnOp_neg (ν : Measure V) (μ : ℝ) (q φ : V → ℝ) :
    rankOneTurnOp ν μ q (-φ) = -rankOneTurnOp ν μ q φ := by
  ext v; simp [integral_neg]; ring

/-- Scalar homogeneity of `rankOneTurnOp`. -/
@[simp] theorem rankOneTurnOp_smul (ν : Measure V) (μ c : ℝ) (q φ : V → ℝ) :
    rankOneTurnOp ν μ q (c • φ) = c • rankOneTurnOp ν μ q φ := by
  ext v
  simp only [rankOneTurnOp_apply, Pi.smul_apply, smul_eq_mul, integral_const_mul]
  ring

/-- Additivity of `rankOneTurnOp` on integrable functions. -/
theorem rankOneTurnOp_add {ν : Measure V} (μ : ℝ) (q : V → ℝ) {φ ψ : V → ℝ}
    (hφ : Integrable φ ν) (hψ : Integrable ψ ν) :
    rankOneTurnOp ν μ q (φ + ψ) = rankOneTurnOp ν μ q φ + rankOneTurnOp ν μ q ψ := by
  ext v; simp [integral_add hφ hψ]; ring

/-- Subtractivity of `rankOneTurnOp` on integrable functions. -/
theorem rankOneTurnOp_sub {ν : Measure V} (μ : ℝ) (q : V → ℝ) {φ ψ : V → ℝ}
    (hφ : Integrable φ ν) (hψ : Integrable ψ ν) :
    rankOneTurnOp ν μ q (φ - ψ) = rankOneTurnOp ν μ q φ - rankOneTurnOp ν μ q ψ := by
  ext v; simp [integral_sub hφ hψ]; ring

/-- Almost-everywhere congruence of `rankOneTurnOp`. -/
theorem rankOneTurnOp_congr_ae {ν : Measure V} (μ : ℝ) (q : V → ℝ) {φ ψ : V → ℝ}
    (h : φ =ᵐ[ν] ψ) : rankOneTurnOp ν μ q φ =ᵐ[ν] rankOneTurnOp ν μ q ψ := by
  filter_upwards [h] with v hv
  simp [integral_congr_ae h, hv]

/-- Integrability of `rankOneTurnOp ν μ q φ` when `q` and `φ` are integrable. -/
theorem integrable_rankOneTurnOp {ν : Measure V} (μ : ℝ) {q φ : V → ℝ}
    (hq : Integrable q ν) (hφ : Integrable φ ν) :
    Integrable (rankOneTurnOp ν μ q φ) ν := by
  simp_rw [rankOneTurnOp_def]
  exact ((hq.mul_const (∫ v', φ v' ∂ν)).sub hφ).const_mul μ

/-- Pointwise formal adjoint turning operator `(L* φ)(v) = μ * (∫ q * φ dν - φ(v))` on `(V, ν)`. -/
def rankOneTurnAdjoint (ν : Measure V) (μ : ℝ) (q φ : V → ℝ) (v : V) : ℝ :=
  μ * (∫ v', q v' * φ v' ∂ν - φ v)

/-- Unfolding lemma for `rankOneTurnAdjoint`. -/
theorem rankOneTurnAdjoint_def (ν : Measure V) (μ : ℝ) (q φ : V → ℝ) :
    rankOneTurnAdjoint ν μ q φ = fun v ↦ μ * (∫ v', q v' * φ v' ∂ν - φ v) := by
  funext v; rw [rankOneTurnAdjoint]

/-- Pointwise evaluation lemma for `rankOneTurnAdjoint`. -/
@[simp, grind =] theorem rankOneTurnAdjoint_apply (ν : Measure V) (μ : ℝ) (q φ : V → ℝ) (v : V) :
    rankOneTurnAdjoint ν μ q φ v = μ * (∫ v', q v' * φ v' ∂ν - φ v) := by
  rw [rankOneTurnAdjoint]

/-- `rankOneTurnAdjoint` vanishes on the zero function. -/
@[simp] theorem rankOneTurnAdjoint_zero (ν : Measure V) (μ : ℝ) (q : V → ℝ) :
    rankOneTurnAdjoint ν μ q 0 = 0 := by
  ext v; simp

/-- `rankOneTurnAdjoint` vanishes when the turning rate is zero. -/
@[simp] theorem rankOneTurnAdjoint_zero_rate (ν : Measure V) (q φ : V → ℝ) :
    rankOneTurnAdjoint ν 0 q φ = 0 := by
  ext v; simp

/-- Negation equivariance of `rankOneTurnAdjoint`. -/
@[simp] theorem rankOneTurnAdjoint_neg (ν : Measure V) (μ : ℝ) (q φ : V → ℝ) :
    rankOneTurnAdjoint ν μ q (-φ) = -rankOneTurnAdjoint ν μ q φ := by
  ext v; simp [mul_neg, integral_neg]; ring

/-- Scalar homogeneity of `rankOneTurnAdjoint`. -/
@[simp] theorem rankOneTurnAdjoint_smul (ν : Measure V) (μ c : ℝ) (q φ : V → ℝ) :
    rankOneTurnAdjoint ν μ q (c • φ) = c • rankOneTurnAdjoint ν μ q φ := by
  ext v
  simp only [rankOneTurnAdjoint_apply, Pi.smul_apply, smul_eq_mul]
  have hrew : (fun v' ↦ q v' * (c * φ v')) = fun v' ↦ c * (q v' * φ v') :=
    funext fun _ ↦ by ring
  rw [hrew, integral_const_mul]
  ring

/-- Additivity of `rankOneTurnAdjoint` on `q`-weighted integrable functions. -/
theorem rankOneTurnAdjoint_add {ν : Measure V} (μ : ℝ) {q φ ψ : V → ℝ}
    (hφ : Integrable (fun v ↦ q v * φ v) ν) (hψ : Integrable (fun v ↦ q v * ψ v) ν) :
    rankOneTurnAdjoint ν μ q (φ + ψ) =
      rankOneTurnAdjoint ν μ q φ + rankOneTurnAdjoint ν μ q ψ := by
  ext v
  simp only [rankOneTurnAdjoint_apply, Pi.add_apply]
  have hrew : (fun v' ↦ q v' * (φ v' + ψ v')) = fun v' ↦ q v' * φ v' + q v' * ψ v' :=
    funext fun _ ↦ by ring
  rw [hrew, integral_add hφ hψ]
  ring

/-- Subtractivity of `rankOneTurnAdjoint` on `q`-weighted integrable functions. -/
theorem rankOneTurnAdjoint_sub {ν : Measure V} (μ : ℝ) {q φ ψ : V → ℝ}
    (hφ : Integrable (fun v ↦ q v * φ v) ν) (hψ : Integrable (fun v ↦ q v * ψ v) ν) :
    rankOneTurnAdjoint ν μ q (φ - ψ) =
      rankOneTurnAdjoint ν μ q φ - rankOneTurnAdjoint ν μ q ψ := by
  ext v
  simp only [rankOneTurnAdjoint_apply, Pi.sub_apply]
  have hrew : (fun v' ↦ q v' * (φ v' - ψ v')) = fun v' ↦ q v' * φ v' - q v' * ψ v' :=
    funext fun _ ↦ by ring
  rw [hrew, integral_sub hφ hψ]
  ring

/-- Almost-everywhere congruence of `rankOneTurnAdjoint`. -/
theorem rankOneTurnAdjoint_congr_ae {ν : Measure V} (μ : ℝ) {q φ ψ : V → ℝ}
    (h : φ =ᵐ[ν] ψ) : rankOneTurnAdjoint ν μ q φ =ᵐ[ν] rankOneTurnAdjoint ν μ q ψ := by
  have hq : (fun v' ↦ q v' * φ v') =ᵐ[ν] fun v' ↦ q v' * ψ v' :=
    h.mono fun _ hv ↦ by simp only [hv]
  filter_upwards [h] with v hv
  simp [integral_congr_ae hq, hv]

/-- Integrability of `rankOneTurnAdjoint ν μ q φ` on a finite measure space when `φ` is
integrable. -/
theorem integrable_rankOneTurnAdjoint {ν : Measure V} [IsFiniteMeasure ν] (μ : ℝ)
    (q : V → ℝ) {φ : V → ℝ} (hφ : Integrable φ ν) :
    Integrable (rankOneTurnAdjoint ν μ q φ) ν := by
  simp_rw [rankOneTurnAdjoint_def]
  exact ((integrable_const (∫ v', q v' * φ v' ∂ν)).sub hφ).const_mul μ

/-! ### 2. Formal duality identity -/

/-- Integrability of `ψ * L φ` when `q * ψ` and `ψ * φ` are integrable. -/
theorem integrable_mul_rankOneTurnOp {ν : Measure V} (μ : ℝ) {q φ ψ : V → ℝ}
    (hqψ : Integrable (fun v ↦ q v * ψ v) ν) (hψφ : Integrable (fun v ↦ ψ v * φ v) ν) :
    Integrable (fun v ↦ ψ v * rankOneTurnOp ν μ q φ v) ν := by
  have hrew : (fun v ↦ ψ v * rankOneTurnOp ν μ q φ v) =
      fun v ↦ (μ * ∫ v', φ v' ∂ν) * (q v * ψ v) - μ * (ψ v * φ v) := funext fun v ↦ by
    rw [rankOneTurnOp_apply]; ring
  rw [hrew]
  exact (hqψ.const_mul _).sub (hψφ.const_mul μ)

/-- Integrability of `L* ψ * φ` when `φ` and `ψ * φ` are integrable. -/
theorem integrable_rankOneTurnAdjoint_mul {ν : Measure V} (μ : ℝ) (q : V → ℝ) {φ ψ : V → ℝ}
    (hφ : Integrable φ ν) (hψφ : Integrable (fun v ↦ ψ v * φ v) ν) :
    Integrable (fun v ↦ rankOneTurnAdjoint ν μ q ψ v * φ v) ν := by
  have hrew : (fun v ↦ rankOneTurnAdjoint ν μ q ψ v * φ v) =
      fun v ↦ (μ * ∫ v', q v' * ψ v' ∂ν) * φ v - μ * (ψ v * φ v) := funext fun v ↦ by
    rw [rankOneTurnAdjoint_apply]; ring
  rw [hrew]
  exact (hφ.const_mul _).sub (hψφ.const_mul μ)

/-- **Formal duality identity**: `∫ ψ (L φ) dν = ∫ (L* ψ) φ dν` under explicit integrability
guards on `φ`, `q * ψ`, and `ψ * φ`. -/
theorem integral_mul_rankOneTurnOp_eq {ν : Measure V} (μ : ℝ) {q φ ψ : V → ℝ}
    (hφ : Integrable φ ν) (hqψ : Integrable (fun v ↦ q v * ψ v) ν)
    (hψφ : Integrable (fun v ↦ ψ v * φ v) ν) :
    ∫ v, ψ v * rankOneTurnOp ν μ q φ v ∂ν =
      ∫ v, rankOneTurnAdjoint ν μ q ψ v * φ v ∂ν := by
  have hlhs : (fun v ↦ ψ v * rankOneTurnOp ν μ q φ v) =
      fun v ↦ (μ * ∫ v', φ v' ∂ν) * (q v * ψ v) - μ * (ψ v * φ v) := funext fun v ↦ by
    rw [rankOneTurnOp_apply]; ring
  have hrhs : (fun v ↦ rankOneTurnAdjoint ν μ q ψ v * φ v) =
      fun v ↦ (μ * ∫ v', q v' * ψ v' ∂ν) * φ v - μ * (ψ v * φ v) := funext fun v ↦ by
    rw [rankOneTurnAdjoint_apply]; ring
  rw [hlhs, hrhs, integral_sub (hqψ.const_mul _) (hψφ.const_mul μ),
    integral_sub (hφ.const_mul _) (hψφ.const_mul μ)]
  simp_rw [integral_const_mul]
  ring

/-! ### 3. Nullspace characterizations -/

/-- Every scalar multiple `c • q` lies in `ker L` whenever `∫ q dν = 1`. -/
theorem rankOneTurnOp_smul_self {ν : Measure V} (μ c : ℝ) {q : V → ℝ}
    (hq : ∫ v, q v ∂ν = 1) : rankOneTurnOp ν μ q (c • q) = 0 := by
  ext v
  simp only [rankOneTurnOp_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
    integral_const_mul, hq]
  ring

/-- Any `φ ∈ ker L` with nonzero rate `μ ≠ 0` satisfies `φ = (∫ φ dν) • q` (without requiring
normalization `∫ q dν = 1`). -/
theorem eq_integral_smul_of_rankOneTurnOp_eq_zero {ν : Measure V} {μ : ℝ} (hμ : μ ≠ 0)
    {q φ : V → ℝ} (h : rankOneTurnOp ν μ q φ = 0) :
    φ = (∫ v', φ v' ∂ν) • q := by
  ext v
  have hv := congrFun h v
  rw [rankOneTurnOp_apply, Pi.zero_apply, mul_eq_zero] at hv
  rcases hv with rfl | hv
  · exact absurd rfl hμ
  · rw [Pi.smul_apply, smul_eq_mul]; linarith

/-- General nullspace equation for `L` (`μ ≠ 0`) without assuming `∫ q dν = 1`. -/
theorem rankOneTurnOp_eq_zero_iff_eq_mul_integral {ν : Measure V} {μ : ℝ} (hμ : μ ≠ 0)
    {q φ : V → ℝ} :
    rankOneTurnOp ν μ q φ = 0 ↔ ∀ v, φ v = q v * ∫ v', φ v' ∂ν := by
  constructor
  · intro h v
    have h1 := congrFun (eq_integral_smul_of_rankOneTurnOp_eq_zero hμ h) v
    rw [Pi.smul_apply, smul_eq_mul, mul_comm] at h1
    exact h1
  · intro h
    ext v; rw [rankOneTurnOp_apply, Pi.zero_apply, ← h v, sub_self, mul_zero]

/-- **Nullspace of `L`**: when `μ ≠ 0` and `∫ q dν = 1`, `L φ = 0` iff `φ = c • q` for some
`c : ℝ`. -/
theorem rankOneTurnOp_eq_zero_iff {ν : Measure V} {μ : ℝ} (hμ : μ ≠ 0) {q φ : V → ℝ}
    (hq : ∫ v, q v ∂ν = 1) :
    rankOneTurnOp ν μ q φ = 0 ↔ ∃ c : ℝ, φ = c • q :=
  ⟨fun h ↦ ⟨∫ v', φ v' ∂ν, eq_integral_smul_of_rankOneTurnOp_eq_zero hμ h⟩,
   fun ⟨c, hc⟩ ↦ hc ▸ rankOneTurnOp_smul_self μ c hq⟩

/-- Every constant function lies in `ker L*` whenever `∫ q dν = 1`. -/
theorem rankOneTurnAdjoint_const {ν : Measure V} (μ c : ℝ) {q : V → ℝ}
    (hq : ∫ v, q v ∂ν = 1) : rankOneTurnAdjoint ν μ q (fun _ ↦ c) = 0 := by
  ext v; simp [integral_mul_const, hq]

/-- Any `φ ∈ ker L*` with nonzero rate `μ ≠ 0` is constant equal to `∫ q * φ dν` (without
requiring normalization `∫ q dν = 1`). -/
theorem eq_const_integral_of_rankOneTurnAdjoint_eq_zero {ν : Measure V} {μ : ℝ} (hμ : μ ≠ 0)
    {q φ : V → ℝ} (h : rankOneTurnAdjoint ν μ q φ = 0) :
    φ = fun _ ↦ ∫ v', q v' * φ v' ∂ν := by
  ext v
  have hv := congrFun h v
  rw [rankOneTurnAdjoint_apply, Pi.zero_apply, mul_eq_zero] at hv
  rcases hv with rfl | hv
  · exact absurd rfl hμ
  · linarith

/-- General nullspace equation for `L*` (`μ ≠ 0`) without assuming `∫ q dν = 1`. -/
theorem rankOneTurnAdjoint_eq_zero_iff_eq_integral {ν : Measure V} {μ : ℝ} (hμ : μ ≠ 0)
    {q φ : V → ℝ} :
    rankOneTurnAdjoint ν μ q φ = 0 ↔ ∀ v, φ v = ∫ v', q v' * φ v' ∂ν := by
  constructor
  · intro h v; exact congrFun (eq_const_integral_of_rankOneTurnAdjoint_eq_zero hμ h) v
  · intro h; ext v; rw [rankOneTurnAdjoint_apply, Pi.zero_apply, ← h v, sub_self, mul_zero]

/-- **Nullspace of `L*`**: when `μ ≠ 0` and `∫ q dν = 1`, `L* φ = 0` iff `φ` is constant. -/
theorem rankOneTurnAdjoint_eq_zero_iff {ν : Measure V} {μ : ℝ} (hμ : μ ≠ 0) {q φ : V → ℝ}
    (hq : ∫ v, q v ∂ν = 1) :
    rankOneTurnAdjoint ν μ q φ = 0 ↔ ∃ c : ℝ, φ = fun _ ↦ c :=
  ⟨fun h ↦ ⟨∫ v', q v' * φ v' ∂ν, eq_const_integral_of_rankOneTurnAdjoint_eq_zero hμ h⟩,
   fun ⟨c, hc⟩ ↦ hc ▸ rankOneTurnAdjoint_const μ c hq⟩

/-! ### 4. Weighted `L²_{q⁻¹}` pseudo-inverse and exact range for `rankOneTurnOp` -/

/-- Mass conservation for `L`: `∫ (L ψ) dν = 0` whenever `q` and `ψ` are integrable with
`∫ q dν = 1`. -/
theorem integral_rankOneTurnOp_eq_zero {ν : Measure V} (μ : ℝ) {q ψ : V → ℝ}
    (hq_int : Integrable q ν) (hq_unit : ∫ v, q v ∂ν = 1) (hψ : Integrable ψ ν) :
    ∫ v, rankOneTurnOp ν μ q ψ v ∂ν = 0 := by
  simp_rw [rankOneTurnOp_def]
  rw [integral_const_mul, integral_sub (hq_int.mul_const _) hψ, integral_mul_const,
    hq_unit, one_mul, sub_self, mul_zero]

/-- Forward pseudo-inverse: on mean-zero functions `∫ φ dν = 0`, `L (-(μ⁻¹) • φ) = φ` for
`μ ≠ 0`. -/
theorem rankOneTurnOp_pseudoInv {ν : Measure V} {μ : ℝ} (hμ : μ ≠ 0) (q : V → ℝ) {φ : V → ℝ}
    (hφ : ∫ v, φ v ∂ν = 0) :
    rankOneTurnOp ν μ q (-(μ⁻¹) • φ) = φ := by
  ext v
  have hrew : (fun v' ↦ (-(μ⁻¹) • φ) v') = fun v' ↦ -(μ⁻¹) * φ v' :=
    funext fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]
  rw [rankOneTurnOp_apply, hrew, integral_const_mul, hφ, mul_zero, mul_zero, zero_sub]
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

/-- General decomposition of any solution `L ψ = φ` (`μ ≠ 0`): `ψ = -(μ⁻¹) • φ + (∫ ψ dν) • q`. -/
theorem eq_neg_inv_smul_add_integral_smul_of_rankOneTurnOp_eq {ν : Measure V} {μ : ℝ}
    (hμ : μ ≠ 0) {q ψ φ : V → ℝ} (heq : rankOneTurnOp ν μ q ψ = φ) :
    ψ = -(μ⁻¹) • φ + (∫ v', ψ v' ∂ν) • q := by
  ext v
  have hv : μ * (q v * ∫ v', ψ v' ∂ν - ψ v) = φ v := by
    rw [← rankOneTurnOp_apply ν μ q ψ v, heq]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  linarith

/-- Unique mean-zero representative for `L ψ = φ` (`μ ≠ 0`): if `∫ ψ dν = 0`, then
`ψ = -(μ⁻¹) • φ`. -/
theorem rankOneTurnOp_eq_of_integral_eq_zero {ν : Measure V} {μ : ℝ} (hμ : μ ≠ 0)
    {q ψ φ : V → ℝ} (hψ : ∫ v, ψ v ∂ν = 0) (heq : rankOneTurnOp ν μ q ψ = φ) :
    ψ = -(μ⁻¹) • φ := by
  have h := eq_neg_inv_smul_add_integral_smul_of_rankOneTurnOp_eq hμ heq
  ext v
  simpa [hψ] using congrFun h v

/-- **Exact range of `L`**: for `μ ≠ 0` and integrable `q` with `∫ q dν = 1`, an integrable
target `φ` satisfies `L ψ = φ` for some integrable `ψ` iff `∫ φ dν = 0`. -/
theorem exists_rankOneTurnOp_eq_iff {ν : Measure V} {μ : ℝ} (hμ : μ ≠ 0) {q φ : V → ℝ}
    (hq_int : Integrable q ν) (hq_unit : ∫ v, q v ∂ν = 1) (hφ : Integrable φ ν) :
    (∃ ψ, Integrable ψ ν ∧ rankOneTurnOp ν μ q ψ = φ) ↔ ∫ v, φ v ∂ν = 0 := by
  refine ⟨fun ⟨ψ, hψ_int, hψ_eq⟩ ↦ ?_, fun hφ_zero ↦ ?_⟩
  · rw [← hψ_eq]
    exact integral_rankOneTurnOp_eq_zero μ hq_int hq_unit hψ_int
  · exact ⟨-(μ⁻¹) • φ, hφ.smul (-(μ⁻¹)), rankOneTurnOp_pseudoInv hμ q hφ_zero⟩

/-- Weighted `L²_{q⁻¹}` symmetry of `rankOneTurnOp` whenever `∀ v, q v ≠ 0`:
`∫ ψ₁ (L ψ₂) / q dν = ∫ (L ψ₁) ψ₂ / q dν`. -/
theorem integral_mul_rankOneTurnOp_div_eq {ν : Measure V} (μ : ℝ) {q ψ₁ ψ₂ : V → ℝ}
    (hq_ne : ∀ v, q v ≠ 0) (hψ₁ : Integrable ψ₁ ν) (hψ₂ : Integrable ψ₂ ν)
    (hdiv : Integrable (fun v ↦ ψ₁ v * ψ₂ v / q v) ν) :
    ∫ v, ψ₁ v * rankOneTurnOp ν μ q ψ₂ v / q v ∂ν =
      ∫ v, rankOneTurnOp ν μ q ψ₁ v * ψ₂ v / q v ∂ν := by
  have hlhs : (fun v ↦ ψ₁ v * rankOneTurnOp ν μ q ψ₂ v / q v) =
      fun v ↦ (μ * ∫ v', ψ₂ v' ∂ν) * ψ₁ v - μ * (ψ₁ v * ψ₂ v / q v) := funext fun v ↦ by
    have hq := hq_ne v
    rw [rankOneTurnOp_apply]
    field_simp
  have hrhs : (fun v ↦ rankOneTurnOp ν μ q ψ₁ v * ψ₂ v / q v) =
      fun v ↦ (μ * ∫ v', ψ₁ v' ∂ν) * ψ₂ v - μ * (ψ₁ v * ψ₂ v / q v) := funext fun v ↦ by
    have hq := hq_ne v
    rw [rankOneTurnOp_apply]
    field_simp
  rw [hlhs, hrhs, integral_sub (hψ₁.const_mul _) (hdiv.const_mul μ),
    integral_sub (hψ₂.const_mul _) (hdiv.const_mul μ)]
  simp_rw [integral_const_mul]
  ring

/-! ### 5. Exact weighted `L²_q` pseudo-inverse and range for `rankOneTurnAdjoint` -/

/-- Integrability of `q * (L* ψ)` when `q` and `q * ψ` are integrable. -/
theorem integrable_mul_rankOneTurnAdjoint {ν : Measure V} (μ : ℝ) {q ψ : V → ℝ}
    (hq_int : Integrable q ν) (hqψ : Integrable (fun v ↦ q v * ψ v) ν) :
    Integrable (fun v ↦ q v * rankOneTurnAdjoint ν μ q ψ v) ν := by
  have hrew : (fun v ↦ q v * rankOneTurnAdjoint ν μ q ψ v) =
      fun v ↦ (μ * ∫ v', q v' * ψ v' ∂ν) * q v - μ * (q v * ψ v) := funext fun v ↦ by
    rw [rankOneTurnAdjoint_apply]; ring
  rw [hrew]
  exact (hq_int.const_mul _).sub (hqψ.const_mul μ)

/-- **$q$-weighted conservation for `L*`**: `∫ q (L* ψ) dν = 0` whenever `q` and `q * ψ` are
integrable with `∫ q dν = 1`. -/
theorem integral_mul_rankOneTurnAdjoint_eq_zero {ν : Measure V} (μ : ℝ) {q ψ : V → ℝ}
    (hq_int : Integrable q ν) (hq_unit : ∫ v, q v ∂ν = 1)
    (hqψ : Integrable (fun v ↦ q v * ψ v) ν) :
    ∫ v, q v * rankOneTurnAdjoint ν μ q ψ v ∂ν = 0 := by
  have hrew : (fun v ↦ q v * rankOneTurnAdjoint ν μ q ψ v) =
      fun v ↦ (μ * ∫ v', q v' * ψ v' ∂ν) * q v - μ * (q v * ψ v) := funext fun v ↦ by
    rw [rankOneTurnAdjoint_apply]; ring
  rw [hrew, integral_sub (hq_int.const_mul _) (hqψ.const_mul μ),
    integral_const_mul, integral_const_mul, hq_unit, mul_one, sub_self]

/-- Adjoint pseudo-inverse: on `q`-orthogonal functions `∫ q * φ dν = 0`, `L* (-(μ⁻¹) • φ) = φ`
for `μ ≠ 0`. -/
theorem rankOneTurnAdjoint_pseudoInv {ν : Measure V} {μ : ℝ} (hμ : μ ≠ 0) {q φ : V → ℝ}
    (hφ : ∫ v, q v * φ v ∂ν = 0) :
    rankOneTurnAdjoint ν μ q (-(μ⁻¹) • φ) = φ := by
  ext v
  have hmul : (fun v' ↦ q v' * (-(μ⁻¹) • φ) v') = fun v' ↦ -(μ⁻¹) * (q v' * φ v') :=
    funext fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [rankOneTurnAdjoint_apply, hmul, integral_const_mul, hφ, mul_zero, zero_sub]
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

/-- General decomposition of any solution `L* ψ = φ` (`μ ≠ 0`):
`ψ = -(μ⁻¹) • φ + fun _ ↦ ∫ q * ψ dν`. -/
theorem eq_neg_inv_smul_add_const_of_rankOneTurnAdjoint_eq {ν : Measure V} {μ : ℝ} (hμ : μ ≠ 0)
    {q ψ φ : V → ℝ} (heq : rankOneTurnAdjoint ν μ q ψ = φ) :
    ψ = -(μ⁻¹) • φ + fun _ ↦ ∫ v', q v' * ψ v' ∂ν := by
  ext v
  have hv : μ * (∫ v', q v' * ψ v' ∂ν - ψ v) = φ v := by
    rw [← rankOneTurnAdjoint_apply ν μ q ψ v, heq]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  linarith

/-- Unique `q`-mean-zero representative for `L* ψ = φ` (`μ ≠ 0`): if `∫ q * ψ dν = 0`, then
`ψ = -(μ⁻¹) • φ`. -/
theorem rankOneTurnAdjoint_eq_of_integral_mul_eq_zero {ν : Measure V} {μ : ℝ} (hμ : μ ≠ 0)
    {q ψ φ : V → ℝ} (hψ : ∫ v, q v * ψ v ∂ν = 0) (heq : rankOneTurnAdjoint ν μ q ψ = φ) :
    ψ = -(μ⁻¹) • φ := by
  have h := eq_neg_inv_smul_add_const_of_rankOneTurnAdjoint_eq hμ heq
  ext v
  simpa [hψ] using congrFun h v

/-- **Exact range of `L*`**: for `μ ≠ 0` and integrable `q` with `∫ q dν = 1`, a target `φ` with
`q * φ` integrable satisfies `L* ψ = φ` for some `q`-weighted integrable `ψ` iff
`∫ q * φ dν = 0`. -/
theorem exists_rankOneTurnAdjoint_eq_iff {ν : Measure V} {μ : ℝ} (hμ : μ ≠ 0) {q φ : V → ℝ}
    (hq_int : Integrable q ν) (hq_unit : ∫ v, q v ∂ν = 1)
    (hφ : Integrable (fun v ↦ q v * φ v) ν) :
    (∃ ψ, Integrable (fun v ↦ q v * ψ v) ν ∧ rankOneTurnAdjoint ν μ q ψ = φ) ↔
      ∫ v, q v * φ v ∂ν = 0 := by
  refine ⟨fun ⟨ψ, hψ_int, hψ_eq⟩ ↦ ?_, fun hφ_zero ↦ ?_⟩
  · rw [← hψ_eq]
    exact integral_mul_rankOneTurnAdjoint_eq_zero μ hq_int hq_unit hψ_int
  · have hint : Integrable (fun v ↦ q v * (-(μ⁻¹) • φ) v) ν := by
      have hrew : (fun v ↦ q v * (-(μ⁻¹) • φ) v) = fun v ↦ -(μ⁻¹) * (q v * φ v) :=
        funext fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [hrew]
      exact hφ.const_mul _
    exact ⟨-(μ⁻¹) • φ, hint, rankOneTurnAdjoint_pseudoInv hμ hφ_zero⟩

/-- Weighted `L²_q` symmetry of `rankOneTurnAdjoint`:
`∫ q * ψ₁ * (L* ψ₂) dν = ∫ q * (L* ψ₁) * ψ₂ dν`. -/
theorem integral_mul_mul_rankOneTurnAdjoint_eq {ν : Measure V} (μ : ℝ) {q ψ₁ ψ₂ : V → ℝ}
    (hqψ₁ : Integrable (fun v ↦ q v * ψ₁ v) ν) (hqψ₂ : Integrable (fun v ↦ q v * ψ₂ v) ν)
    (hqψ₁₂ : Integrable (fun v ↦ q v * ψ₁ v * ψ₂ v) ν) :
    ∫ v, q v * ψ₁ v * rankOneTurnAdjoint ν μ q ψ₂ v ∂ν =
      ∫ v, q v * rankOneTurnAdjoint ν μ q ψ₁ v * ψ₂ v ∂ν := by
  have hlhs : (fun v ↦ q v * ψ₁ v * rankOneTurnAdjoint ν μ q ψ₂ v) =
      fun v ↦ (μ * ∫ v', q v' * ψ₂ v' ∂ν) * (q v * ψ₁ v) - μ * (q v * ψ₁ v * ψ₂ v) :=
    funext fun v ↦ by rw [rankOneTurnAdjoint_apply]; ring
  have hrhs : (fun v ↦ q v * rankOneTurnAdjoint ν μ q ψ₁ v * ψ₂ v) =
      fun v ↦ (μ * ∫ v', q v' * ψ₁ v' ∂ν) * (q v * ψ₂ v) - μ * (q v * ψ₁ v * ψ₂ v) :=
    funext fun v ↦ by rw [rankOneTurnAdjoint_apply]; ring
  rw [hlhs, hrhs, integral_sub (hqψ₁.const_mul _) (hqψ₁₂.const_mul μ),
    integral_sub (hqψ₂.const_mul _) (hqψ₁₂.const_mul μ)]
  simp_rw [integral_const_mul]
  ring

private theorem integral_uniform_mul_eq_zero_iff {ν : Measure V} (hν : 0 < ν.real Set.univ)
    (φ : V → ℝ) :
    ∫ v, (ν.real Set.univ)⁻¹ * φ v ∂ν = 0 ↔ ∫ v, φ v ∂ν = 0 := by
  rw [integral_const_mul, mul_eq_zero, inv_eq_zero, or_iff_right hν.ne']

/-- **Uniform special case**: on a finite positive measure space with `q ≡ |V|⁻¹`, solvability
of `L* ψ = φ` reduces to `∫ φ dν = 0`. -/
theorem exists_rankOneTurnAdjoint_eq_iff_of_uniform {ν : Measure V} [IsFiniteMeasure ν]
    (hν : 0 < ν.real Set.univ) {μ : ℝ} (hμ : μ ≠ 0) {φ : V → ℝ} (hφ : Integrable φ ν) :
    (∃ ψ, Integrable ψ ν ∧ rankOneTurnAdjoint ν μ (fun _ ↦ (ν.real Set.univ)⁻¹) ψ = φ) ↔
      ∫ v, φ v ∂ν = 0 := by
  have hinv_ne : (ν.real Set.univ)⁻¹ ≠ 0 := inv_ne_zero hν.ne'
  have hq_int : Integrable (fun _ : V ↦ (ν.real Set.univ)⁻¹) ν := integrable_const _
  have hq_unit : ∫ _ : V, (ν.real Set.univ)⁻¹ ∂ν = 1 := by
    rw [integral_const, smul_eq_mul, mul_inv_cancel₀ hν.ne']
  have hiff := exists_rankOneTurnAdjoint_eq_iff hμ hq_int hq_unit (hφ.const_mul _)
  rw [integral_uniform_mul_eq_zero_iff hν] at hiff
  refine ⟨fun ⟨ψ, hψ, heq⟩ ↦ hiff.mp ⟨ψ, hψ.const_mul _, heq⟩, fun h0 ↦ ?_⟩
  obtain ⟨ψ, hψ, heq⟩ := hiff.mpr h0
  exact ⟨ψ, (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hinv_ne) ψ).mp hψ, heq⟩

/-- **Symmetry-parity vanishing**: on a negation-invariant measure space, any even kernel `q` and
odd observable `f` satisfy `∫ q * f dν = 0`. -/
theorem integral_mul_eq_zero_of_symm [Neg V] [MeasurableNeg V] {ν : Measure V}
    (hν : Measure.map (fun v : V ↦ -v) ν = ν) {q f : V → ℝ}
    (hq_even : ∀ v, q (-v) = q v) (hf_odd : ∀ v, f (-v) = -f v)
    (hint : Integrable (fun v ↦ q v * f v) ν) :
    ∫ v, q v * f v ∂ν = 0 := by
  have hneg : ∫ v, q (-v) * f (-v) ∂ν = ∫ v, q v * f v ∂ν := by
    calc ∫ v, q (-v) * f (-v) ∂ν
        = ∫ v, q v * f v ∂(Measure.map (fun v : V ↦ -v) ν) :=
          (integral_map measurable_neg.aemeasurable (hν ▸ hint.aestronglyMeasurable)).symm
      _ = ∫ v, q v * f v ∂ν := by rw [hν]
  have hflip : ∫ v, q (-v) * f (-v) ∂ν = -(∫ v, q v * f v ∂ν) := by
    rw [← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun v ↦ by simp [hq_even v, hf_odd v])
  linarith

/-- **True mechanism behind the first-order backward corrector**: for any even kernel `q` on a
negation-invariant measure space and any odd `f` (`f (-v) = -f v`), `L* (-(μ⁻¹) • f) = f` even
when `q` is non-uniform. -/
theorem rankOneTurnAdjoint_neg_inv_of_symm [Neg V] [MeasurableNeg V] {ν : Measure V}
    (hν : Measure.map (fun v : V ↦ -v) ν = ν) {μ : ℝ} (hμ : μ ≠ 0) {q f : V → ℝ}
    (hq_even : ∀ v, q (-v) = q v) (hf_odd : ∀ v, f (-v) = -f v)
    (hint : Integrable (fun v ↦ q v * f v) ν) :
    rankOneTurnAdjoint ν μ q (-(μ⁻¹) • f) = f :=
  rankOneTurnAdjoint_pseudoInv hμ (integral_mul_eq_zero_of_symm hν hq_even hf_odd hint)

end Operators

/-! ### 6. Concrete `AddCircle (2π)` witnesses and sharpness counterexamples -/

section CircleWitnesses

local instance instFactTwoPiPosRankOneTurn : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private theorem continuous_cos_lift :
    Continuous fun θ : AddCircle (2 * Real.pi) ↦ Real.cos_periodic.lift θ :=
  Real.continuous_cos.quotient_liftOn' _

private theorem continuous_sin_lift :
    Continuous fun θ : AddCircle (2 * Real.pi) ↦ Real.sin_periodic.lift θ :=
  Real.continuous_sin.quotient_liftOn' _

private theorem cos_lift_neg (θ : AddCircle (2 * Real.pi)) :
    Real.cos_periodic.lift (-θ) = Real.cos_periodic.lift θ := by
  induction θ using QuotientAddGroup.induction_on with | H x =>
  rw [← QuotientAddGroup.mk_neg, Function.Periodic.lift_coe, Function.Periodic.lift_coe,
    Real.cos_neg]

private theorem sin_lift_neg (θ : AddCircle (2 * Real.pi)) :
    Real.sin_periodic.lift (-θ) = -Real.sin_periodic.lift θ := by
  induction θ using QuotientAddGroup.induction_on with | H x =>
  rw [← QuotientAddGroup.mk_neg, Function.Periodic.lift_coe, Function.Periodic.lift_coe,
    Real.sin_neg]

private theorem neg_one_le_cos_lift (θ : AddCircle (2 * Real.pi)) :
    (-1 : ℝ) ≤ Real.cos_periodic.lift θ := by
  induction θ using QuotientAddGroup.induction_on with | H x =>
  rw [Function.Periodic.lift_coe]
  exact Real.neg_one_le_cos x

private theorem integrable_haarAddCircle_of_continuous {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Continuous f) : Integrable f AddCircle.haarAddCircle :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem integral_haarAddCircle_cos_two_smul_sq_aux :
    ∫ θ : AddCircle (2 * Real.pi), Real.cos_periodic.lift (2 • θ) ^ 2 ∂AddCircle.haarAddCircle =
      1 / 2 := by
  rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0,
    zero_add, smul_eq_mul]
  have hrew : ∀ x : ℝ,
      Real.cos_periodic.lift (2 • (x : AddCircle (2 * Real.pi))) ^ 2 = Real.cos (2 * x) ^ 2 :=
    fun x ↦ by
      rw [← QuotientAddGroup.mk_nsmul, Function.Periodic.lift_coe, nsmul_eq_mul, Nat.cast_ofNat]
  simp_rw [hrew]
  rw [intervalIntegral.integral_comp_mul_left (fun u ↦ Real.cos u ^ 2) (two_ne_zero' ℝ),
    mul_zero, integral_cos_sq, show 2 * (2 * Real.pi) = (4 : ℕ) * Real.pi by ring,
    Real.sin_nat_mul_pi, Real.sin_zero]
  simp only [smul_eq_mul, mul_zero, sub_self, zero_add, sub_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  norm_num

/-- The second harmonic `θ ↦ cos (2θ)` has zero mean over `AddCircle (2π)` (`φ ∈ ⟨1⟩^⊥`). -/
theorem integral_haarAddCircle_cos_two_smul_eq_zero :
    ∫ θ : AddCircle (2 * Real.pi), Real.cos_periodic.lift (2 • θ) ∂AddCircle.haarAddCircle =
      0 := by
  rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0,
    zero_add, smul_eq_mul]
  have hrew : ∀ x : ℝ,
      Real.cos_periodic.lift (2 • (x : AddCircle (2 * Real.pi))) = Real.cos (2 * x) :=
    fun x ↦ by
      rw [← QuotientAddGroup.mk_nsmul, Function.Periodic.lift_coe, nsmul_eq_mul, Nat.cast_ofNat]
  simp_rw [hrew]
  rw [intervalIntegral.integral_comp_mul_left Real.cos (two_ne_zero' ℝ), mul_zero,
    integral_cos, show 2 * (2 * Real.pi) = (4 : ℕ) * Real.pi by ring,
    Real.sin_nat_mul_pi, Real.sin_zero]
  simp

/-- With non-uniform even kernel `q(θ) = 1 + (1/2) cos(2θ)`, the unweighted mean-zero function
`φ(θ) = cos(2θ)` has nonzero `q`-weighted integral `∫ q * φ dσ = 1 / 4`. -/
theorem integral_nonUniform_mul_cos_two_smul_haarAddCircle :
    ∫ θ : AddCircle (2 * Real.pi),
      (1 + (1 / 2 : ℝ) * Real.cos_periodic.lift (2 • θ)) * Real.cos_periodic.lift (2 • θ)
        ∂AddCircle.haarAddCircle = 1 / 4 := by
  have hcos : Integrable (fun θ : AddCircle (2 * Real.pi) ↦ Real.cos_periodic.lift (2 • θ))
      AddCircle.haarAddCircle :=
    integrable_haarAddCircle_of_continuous (continuous_cos_lift.comp (continuous_nsmul 2))
  have hsq : Integrable (fun θ : AddCircle (2 * Real.pi) ↦
      (1 / 2 : ℝ) * Real.cos_periodic.lift (2 • θ) ^ 2) AddCircle.haarAddCircle :=
    integrable_haarAddCircle_of_continuous
      (continuous_const.mul ((continuous_cos_lift.comp (continuous_nsmul 2)).pow 2))
  have hrew : (fun θ : AddCircle (2 * Real.pi) ↦
      (1 + (1 / 2 : ℝ) * Real.cos_periodic.lift (2 • θ)) * Real.cos_periodic.lift (2 • θ)) =
      fun θ ↦ Real.cos_periodic.lift (2 • θ) + (1 / 2 : ℝ) * Real.cos_periodic.lift (2 • θ) ^ 2 :=
    funext fun _ ↦ by ring
  rw [hrew, integral_add hcos hsq, integral_const_mul,
    integral_haarAddCircle_cos_two_smul_eq_zero, integral_haarAddCircle_cos_two_smul_sq_aux]
  norm_num

private theorem integral_nonUniform_circleKernel_eq_one :
    ∫ θ : AddCircle (2 * Real.pi),
      (1 + (1 / 2 : ℝ) * Real.cos_periodic.lift (2 • θ)) ∂AddCircle.haarAddCircle = 1 := by
  have h2 : Integrable (fun θ : AddCircle (2 * Real.pi) ↦
      (1 / 2 : ℝ) * Real.cos_periodic.lift (2 • θ)) AddCircle.haarAddCircle :=
    integrable_haarAddCircle_of_continuous
      (continuous_const.mul (continuous_cos_lift.comp (continuous_nsmul 2)))
  rw [integral_add (integrable_const (1 : ℝ)) h2, integral_const, smul_eq_mul,
    Measure.real, measure_univ, ENNReal.toReal_one, one_mul, integral_const_mul,
    integral_haarAddCircle_cos_two_smul_eq_zero, mul_zero, add_zero]

/-- **Positive active witness on `AddCircle (2π)`**: for the strictly positive normalized even
non-uniform density `q(θ) = 1 + (1/2) cos(2θ)` and odd observable `φ₁(θ) = sin θ`, `q` is even,
`φ₁` is odd, `∫ q * φ₁ dσ = 0`, and `L* (-(μ⁻¹) • φ₁) = φ₁` for every `μ ≠ 0`. -/
theorem rankOneTurnAdjoint_nonUniform_even_witness {μ : ℝ} (hμ : μ ≠ 0) :
    let q : AddCircle (2 * Real.pi) → ℝ :=
      fun θ ↦ 1 + (1 / 2 : ℝ) * Real.cos_periodic.lift (2 • θ)
    let φ₁ : AddCircle (2 * Real.pi) → ℝ := fun θ ↦ Real.sin_periodic.lift θ
    (∀ θ, 0 < q θ) ∧
      Integrable q AddCircle.haarAddCircle ∧
      (∫ θ, q θ ∂AddCircle.haarAddCircle = 1) ∧
      (∀ θ, q (-θ) = q θ) ∧
      (∀ θ, φ₁ (-θ) = -φ₁ θ) ∧
      Integrable (fun θ ↦ q θ * φ₁ θ) AddCircle.haarAddCircle ∧
      (∫ θ, q θ * φ₁ θ ∂AddCircle.haarAddCircle = 0) ∧
      rankOneTurnAdjoint AddCircle.haarAddCircle μ q (-(μ⁻¹) • φ₁) = φ₁ := by
  let q : AddCircle (2 * Real.pi) → ℝ :=
    fun θ ↦ 1 + (1 / 2 : ℝ) * Real.cos_periodic.lift (2 • θ)
  let φ₁ : AddCircle (2 * Real.pi) → ℝ := fun θ ↦ Real.sin_periodic.lift θ
  have hcos_cont : Continuous fun θ : AddCircle (2 * Real.pi) ↦ Real.cos_periodic.lift (2 • θ) :=
    continuous_cos_lift.comp (continuous_nsmul 2)
  have hq_cont : Continuous q := continuous_const.add (continuous_const.mul hcos_cont)
  have hq_int : Integrable q AddCircle.haarAddCircle :=
    integrable_haarAddCircle_of_continuous hq_cont
  have hq_pos : ∀ θ, 0 < q θ := fun θ ↦ by
    have hge := neg_one_le_cos_lift (2 • θ)
    dsimp [q]; linarith
  have hq_unit : ∫ θ, q θ ∂AddCircle.haarAddCircle = 1 :=
    integral_nonUniform_circleKernel_eq_one
  have hq_even : ∀ θ, q (-θ) = q θ := fun θ ↦ by
    dsimp [q]; rw [smul_neg, cos_lift_neg]
  have hφ₁_odd : ∀ θ, φ₁ (-θ) = -φ₁ θ := fun θ ↦ sin_lift_neg θ
  have hint : Integrable (fun θ ↦ q θ * φ₁ θ) AddCircle.haarAddCircle :=
    integrable_haarAddCircle_of_continuous (hq_cont.mul continuous_sin_lift)
  have hzero : ∫ θ, q θ * φ₁ θ ∂AddCircle.haarAddCircle = 0 :=
    integral_mul_eq_zero_of_symm (Measure.map_neg_eq_self AddCircle.haarAddCircle)
      hq_even hφ₁_odd hint
  exact ⟨hq_pos, hq_int, hq_unit, hq_even, hφ₁_odd, hint, hzero,
    rankOneTurnAdjoint_pseudoInv hμ hzero⟩

/-- **Sharpness counterexample (non-solvability on `⟨1⟩^⊥`)**: on `AddCircle (2π)` with normalized
Haar measure, the strictly positive normalized even kernel `q(θ) = 1 + (1/2) cos(2θ)` and
unweighted mean-zero target `φ(θ) = cos(2θ)` satisfy `∫ φ dσ = 0` (`φ ∈ ⟨1⟩^⊥`), yet no
`q`-weighted integrable `ψ` solves `L* ψ = φ`. -/
theorem not_exists_rankOneTurnAdjoint_eq_of_mean_zero_witness :
    ¬ ∃ ψ, Integrable (fun θ : AddCircle (2 * Real.pi) ↦
        (1 + (1 / 2 : ℝ) * Real.cos_periodic.lift (2 • θ)) * ψ θ) AddCircle.haarAddCircle ∧
      rankOneTurnAdjoint AddCircle.haarAddCircle 1
        (fun θ ↦ 1 + (1 / 2 : ℝ) * Real.cos_periodic.lift (2 • θ)) ψ =
        fun θ ↦ Real.cos_periodic.lift (2 • θ) := by
  let q : AddCircle (2 * Real.pi) → ℝ :=
    fun θ ↦ 1 + (1 / 2 : ℝ) * Real.cos_periodic.lift (2 • θ)
  let φ : AddCircle (2 * Real.pi) → ℝ := fun θ ↦ Real.cos_periodic.lift (2 • θ)
  have hcos_cont : Continuous φ := continuous_cos_lift.comp (continuous_nsmul 2)
  have hq_cont : Continuous q := continuous_const.add (continuous_const.mul hcos_cont)
  have hq_int : Integrable q AddCircle.haarAddCircle :=
    integrable_haarAddCircle_of_continuous hq_cont
  have hqφ_int : Integrable (fun θ ↦ q θ * φ θ) AddCircle.haarAddCircle :=
    integrable_haarAddCircle_of_continuous (hq_cont.mul hcos_cont)
  rw [exists_rankOneTurnAdjoint_eq_iff (one_ne_zero' ℝ) hq_int
    integral_nonUniform_circleKernel_eq_one hqφ_int]
  rw [integral_nonUniform_mul_cos_two_smul_haarAddCircle]
  norm_num

/-- **Sharpness counterexample (unweighted pseudo-inverse fails)**: on `AddCircle (2π)` with
`q(θ) = 1 + (1/2) cos(2θ)` and unweighted mean-zero `φ(θ) = cos(2θ)`,
`L* (-(1⁻¹) • φ) ≠ φ`. -/
theorem rankOneTurnAdjoint_neg_inv_ne_of_mean_zero_witness :
    rankOneTurnAdjoint AddCircle.haarAddCircle 1
        (fun θ : AddCircle (2 * Real.pi) ↦ 1 + (1 / 2 : ℝ) * Real.cos_periodic.lift (2 • θ))
        (-((1 : ℝ)⁻¹ • fun θ ↦ Real.cos_periodic.lift (2 • θ))) ≠
      fun θ ↦ Real.cos_periodic.lift (2 • θ) := by
  intro heq
  have hint : Integrable (fun θ : AddCircle (2 * Real.pi) ↦
      (1 + (1 / 2 : ℝ) * Real.cos_periodic.lift (2 • θ)) *
        (-((1 : ℝ)⁻¹ • fun θ' ↦ Real.cos_periodic.lift (2 • θ')) θ))
      AddCircle.haarAddCircle := by
    refine integrable_haarAddCircle_of_continuous ?_
    exact (continuous_const.add (continuous_const.mul
      (continuous_cos_lift.comp (continuous_nsmul 2)))).mul
      (continuous_const.smul (continuous_cos_lift.comp (continuous_nsmul 2))).neg
  exact not_exists_rankOneTurnAdjoint_eq_of_mean_zero_witness ⟨_, hint, heq⟩

/-- **Positive witness for `rankOneTurnOp` on `AddCircle (2π)`**: for `q(θ) = 1 + (1/2) cos(2θ)`
and `φ(θ) = cos(2θ)`, `L q = 0`, `∫ φ dσ = 0`, and `L (-(μ⁻¹) • φ) = φ` for all `μ ≠ 0`. -/
theorem rankOneTurnOp_nonUniform_even_witness {μ : ℝ} (hμ : μ ≠ 0) :
    let q : AddCircle (2 * Real.pi) → ℝ :=
      fun θ ↦ 1 + (1 / 2 : ℝ) * Real.cos_periodic.lift (2 • θ)
    let φ : AddCircle (2 * Real.pi) → ℝ := fun θ ↦ Real.cos_periodic.lift (2 • θ)
    rankOneTurnOp AddCircle.haarAddCircle μ q q = 0 ∧
      (∫ θ, φ θ ∂AddCircle.haarAddCircle = 0) ∧
      rankOneTurnOp AddCircle.haarAddCircle μ q (-(μ⁻¹) • φ) = φ :=
  ⟨by simpa using rankOneTurnOp_smul_self μ (1 : ℝ) integral_nonUniform_circleKernel_eq_one,
    integral_haarAddCircle_cos_two_smul_eq_zero,
    rankOneTurnOp_pseudoInv hμ _ integral_haarAddCircle_cos_two_smul_eq_zero⟩

/-- **Negative witness (`ker L ≠ ker L*`)**: for non-uniform `q(θ) = 1 + (1/2) cos(2θ)`, the
constant function `1` is not in `ker L` and `q` is not in `ker L*`. -/
theorem rankOneTurnOp_const_and_adjoint_self_ne_zero_witness :
    let q : AddCircle (2 * Real.pi) → ℝ :=
      fun θ ↦ 1 + (1 / 2 : ℝ) * Real.cos_periodic.lift (2 • θ)
    rankOneTurnOp AddCircle.haarAddCircle 1 q (fun _ ↦ 1) ≠ 0 ∧
      rankOneTurnAdjoint AddCircle.haarAddCircle 1 q q ≠ 0 := by
  have hcos0 : Real.cos_periodic.lift (2 • (0 : AddCircle (2 * Real.pi))) = 1 := by
    rw [smul_zero, ← QuotientAddGroup.mk_zero, Function.Periodic.lift_coe, Real.cos_zero]
  have hcospi :
      Real.cos_periodic.lift (2 • ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))) = -1 := by
    rw [← QuotientAddGroup.mk_nsmul, Function.Periodic.lift_coe, nsmul_eq_mul, Nat.cast_ofNat,
      mul_div_cancel₀ _ two_ne_zero, Real.cos_pi]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrFun h 0
    rw [rankOneTurnOp_apply, Pi.zero_apply, integral_const, smul_eq_mul, Measure.real,
      measure_univ, ENNReal.toReal_one, one_mul, one_mul, hcos0] at h0
    norm_num at h0
  · rw [rankOneTurnAdjoint_eq_zero_iff (one_ne_zero' ℝ)
      integral_nonUniform_circleKernel_eq_one] at h
    rcases h with ⟨c, hc⟩
    have h0 := congrFun hc 0
    have hpi := congrFun hc ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))
    rw [hcos0] at h0
    rw [hcospi] at hpi
    linarith

end CircleWitnesses

end KineticTransport
