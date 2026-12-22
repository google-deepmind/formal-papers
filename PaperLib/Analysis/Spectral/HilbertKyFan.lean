/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Analysis.InnerProductSpace.Variational.EigenExpansion

/-!
# Weighted Ky Fan Variational Principle for Hilbert Bases and Coercive Forms

Variational trace bounds, subspace eigenvalue comparison estimates, and coercive variational /
self-adjoint operator corollaries for spectral energies attached to `ℕ`-indexed Hilbert bases:

* **Spectral energy and bilinear spectral form** (`HilbertBasis.spectralEnergy`,
  `HilbertBasis.HasFiniteSpectralEnergy`, `HilbertBasis.spectralForm`): quadratic spectral energy
  `∑' n, lam n * ⟪b n, u⟫_ℝ ^ 2`, summability predicate, and polarized bilinear form with
  linearity, parallelogram, and polarization identities on finite-energy vectors.
* **Weighted Ky Fan variational trace principle** (`HilbertBasis.kyFan_sum_le_spectralEnergy`,
  `HilbertBasis.isLeast_kyFan_spectralEnergy`,
  `HilbertBasis.kyFan_sum_le_spectralEnergy_orth_zero`,
  `HilbertBasis.isLeast_kyFan_spectralEnergy_orth_zero`): lower bounds and `IsLeast` attainment
  characterizations for antitone nonnegative weights `ω : Fin k → ℝ` against monotone spectral
  sequences `lam : ℕ → ℝ`, both on the full Hilbert space and on the orthogonal complement `{b 0}ᗮ`.
* **Subspace isometric eigenvalue comparison**
  (`HilbertBasis.eigenvalue_le_of_isometry_spectralEnergy`,
  `HilbertBasis.eigenvalue_le_add_spectralEnergy_sub`,
  `HilbertBasis.eigenvalue_eq_of_range_subset`):
  monotonicity `lam i ≤ lam' i` (`1 ≤ i`), quantitative upper error bound
  `lam' i ≤ lam i + b.spectralEnergy lam (b i - ι (b' i))`, and exact spectral matching when the
  isometric subspace contains preimages of `b 1, ..., b k` (handling multiplicity `> 1`).
* **Coercive variational forms and bounded self-adjoint operators**
  (`IsCoercive.spectralEnergy_eq_of_injective`, `IsCoercive.isLeast_kyFan_form_orth_zero`,
  `IsSelfAdjoint.hasSum_one_sub_spectralEnergy`, `IsSelfAdjoint.isLeast_kyFan_one_sub_orth_zero`):
  `B`-orthonormal eigenbasis expansion and Parseval energy identity (built on
  `TauCeti.Analysis.InnerProductSpace.Variational.EigenExpansion`) for injective compact
  embeddings `J : V →L[ℝ] H`, Ky Fan characterization of coercive forms on `{basis 0}ᗮ`, and
  analogous results for `1 - T` when `T : H →L[ℝ] H` is self-adjoint.
* **Concrete witnesses on `ℓ²(ℕ, ℝ)`** (`HilbertBasis.kyFan_lp_nat_attainment_witness`,
  `HilbertBasis.kyFan_lp_nat_orth_zero_attainment_witness`,
  `HilbertBasis.kyFan_not_monotone_sharpness_witness`): explicit attainment witnesses and a
  non-monotone eigenvalue counterexample showing sharpness of monotonicity.

## Main declarations

* `HilbertBasis.spectralEnergy`, `HilbertBasis.HasFiniteSpectralEnergy`,
  `HilbertBasis.spectralForm`, `HilbertBasis.spectralEnergy_add`, `HilbertBasis.spectralEnergy_sub`,
  `HilbertBasis.spectralEnergy_parallelogram`, `HilbertBasis.spectralEnergy_polarization`.
* `HilbertBasis.kyFan_sum_le_spectralEnergy`, `HilbertBasis.isLeast_kyFan_spectralEnergy`,
  `HilbertBasis.kyFan_sum_le_spectralEnergy_orth_zero`,
  `HilbertBasis.isLeast_kyFan_spectralEnergy_orth_zero`.
* `HilbertBasis.eigenvalue_le_of_isometry_spectralEnergy`,
  `HilbertBasis.eigenvalue_le_add_spectralEnergy_sub`, `HilbertBasis.eigenvalue_eq_of_range_subset`.
* `ContinuousLinearMap.orthonormal_energy_eigvec`, `IsCoercive.hasSum_energy_eigvec_of_injective`,
  `IsCoercive.hasFiniteSpectralEnergy`, `IsCoercive.spectralEnergy_eq_of_injective`,
  `IsCoercive.isLeast_kyFan_form_orth_zero`, `IsCoercive.exists_hilbertBasis_nat_spectralEnergy`.
* `IsSelfAdjoint.hasSum_one_sub_spectralEnergy`, `IsSelfAdjoint.one_sub_spectralEnergy_eq`,
  `IsSelfAdjoint.isLeast_kyFan_one_sub_orth_zero`.
* `HilbertBasis.kyFan_lp_nat_attainment_witness`,
  `HilbertBasis.kyFan_lp_nat_orth_zero_attainment_witness`,
  `HilbertBasis.kyFan_not_monotone_sharpness_witness`.

## References

* Wei Zhang, Christof Schütte, *Understanding recent deep-learning techniques for identifying
  collective variables of molecular dynamics*, arXiv:2307.00365 (2023) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal InnerProductSpace

namespace HilbertBasis

/-! ### 1. Spectral energy and bilinear spectral form -/

section SpectralEnergy

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The spectral energy of `u : H` with respect to a Hilbert basis `b : HilbertBasis ι ℝ H` and
weight family `lam : ι → ℝ`, defined by `∑' n, lam n * ⟪b n, u⟫_ℝ ^ 2`. -/
def spectralEnergy (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) (u : H) : ℝ :=
  ∑' n, lam n * ⟪b n, u⟫_ℝ ^ 2

/-- Definitional expansion of `HilbertBasis.spectralEnergy`. -/
theorem spectralEnergy_def (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) (u : H) :
    b.spectralEnergy lam u = ∑' n, lam n * ⟪b n, u⟫_ℝ ^ 2 :=
  rfl

/-- Predicate expressing that `u : H` has summable spectral energy series with respect to a
Hilbert basis `b : HilbertBasis ι ℝ H` and weight family `lam : ι → ℝ`. -/
def HasFiniteSpectralEnergy (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) (u : H) : Prop :=
  Summable (fun n ↦ lam n * ⟪b n, u⟫_ℝ ^ 2)

/-- Definitional characterization of `HilbertBasis.HasFiniteSpectralEnergy`. -/
theorem hasFiniteSpectralEnergy_def (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) (u : H) :
    b.HasFiniteSpectralEnergy lam u ↔ Summable (fun n ↦ lam n * ⟪b n, u⟫_ℝ ^ 2) :=
  Iff.rfl

@[simp, grind =]
theorem hasFiniteSpectralEnergy_iff (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) (u : H) :
    b.HasFiniteSpectralEnergy lam u ↔ Summable (fun n ↦ lam n * ⟪b n, u⟫_ℝ ^ 2) :=
  Iff.rfl

/-- The polarized bilinear spectral form attached to a Hilbert basis `b : HilbertBasis ι ℝ H` and
weight family `lam : ι → ℝ`, defined by `∑' n, lam n * ⟪b n, u⟫_ℝ * ⟪b n, v⟫_ℝ`. -/
def spectralForm (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) (u v : H) : ℝ :=
  ∑' n, lam n * ⟪b n, u⟫_ℝ * ⟪b n, v⟫_ℝ

/-- Definitional expansion of `HilbertBasis.spectralForm`. -/
theorem spectralForm_def (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) (u v : H) :
    b.spectralForm lam u v = ∑' n, lam n * ⟪b n, u⟫_ℝ * ⟪b n, v⟫_ℝ :=
  rfl

@[simp, grind =]
theorem spectralForm_self (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) (u : H) :
    b.spectralForm lam u u = b.spectralEnergy lam u := by
  simp only [spectralForm_def, spectralEnergy_def, sq, mul_assoc]

/-- Symmetry of `HilbertBasis.spectralForm`. -/
theorem spectralForm_comm (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) (u v : H) :
    b.spectralForm lam u v = b.spectralForm lam v u := by
  simp only [spectralForm_def]
  congr 1
  ext n
  ring

private lemma inner_basis_eq_ite [DecidableEq ι] (b : HilbertBasis ι ℝ H) (m n : ι) :
    ⟪b m, b n⟫_ℝ = if m = n then 1 else 0 :=
  orthonormal_iff_ite.mp b.orthonormal m n

@[simp, grind =]
theorem spectralEnergy_basis (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) (n : ι) :
    b.spectralEnergy lam (b n) = lam n := by
  classical
  rw [spectralEnergy_def]
  have hterm : (fun k ↦ lam k * ⟪b k, b n⟫_ℝ ^ 2) = fun k ↦ if k = n then lam n else 0 := by
    ext k
    rw [inner_basis_eq_ite]
    split_ifs with h
    · subst h; simp
    · simp
  rw [hterm, tsum_ite_eq]

theorem hasFiniteSpectralEnergy_basis (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) (n : ι) :
    b.HasFiniteSpectralEnergy lam (b n) := by
  classical
  rw [hasFiniteSpectralEnergy_iff]
  refine summable_of_ne_finset_zero (s := {n}) fun k hk ↦ ?_
  have hne : k ≠ n := Finset.mem_singleton.not.mp hk
  rw [inner_basis_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  simp

@[simp, grind =]
theorem spectralForm_basis_left (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) (n : ι) (v : H) :
    b.spectralForm lam (b n) v = lam n * ⟪b n, v⟫_ℝ := by
  classical
  rw [spectralForm_def]
  have hterm : (fun k ↦ lam k * ⟪b k, b n⟫_ℝ * ⟪b k, v⟫_ℝ) =
      fun k ↦ if k = n then lam n * ⟪b n, v⟫_ℝ else 0 := by
    ext k
    rw [inner_basis_eq_ite]
    split_ifs with h
    · subst h; simp
    · simp
  rw [hterm, tsum_ite_eq]

@[simp, grind =]
theorem spectralForm_basis_right (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) (u : H) (n : ι) :
    b.spectralForm lam u (b n) = lam n * ⟪b n, u⟫_ℝ := by
  rw [spectralForm_comm, spectralForm_basis_left]

@[simp, grind =]
theorem spectralEnergy_zero (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) :
    b.spectralEnergy lam 0 = 0 := by
  simp [spectralEnergy_def]

theorem hasFiniteSpectralEnergy_zero (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) :
    b.HasFiniteSpectralEnergy lam 0 := by
  simp [hasFiniteSpectralEnergy_iff]

@[simp, grind =]
theorem spectralForm_zero_left (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) (v : H) :
    b.spectralForm lam 0 v = 0 := by
  simp [spectralForm_def]

@[simp, grind =]
theorem spectralForm_zero_right (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) (u : H) :
    b.spectralForm lam u 0 = 0 := by
  simp [spectralForm_def]

@[simp, grind =]
theorem spectralEnergy_neg (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) (u : H) :
    b.spectralEnergy lam (-u) = b.spectralEnergy lam u := by
  simp [spectralEnergy_def]

theorem hasFiniteSpectralEnergy_neg (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) (u : H) :
    b.HasFiniteSpectralEnergy lam (-u) ↔ b.HasFiniteSpectralEnergy lam u := by
  simp [hasFiniteSpectralEnergy_iff]

@[simp, grind =]
theorem spectralEnergy_smul (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) (c : ℝ) (u : H) :
    b.spectralEnergy lam (c • u) = c ^ 2 * b.spectralEnergy lam u := by
  simp only [spectralEnergy_def, inner_smul_right]
  have hterm : (fun n ↦ lam n * (c * ⟪b n, u⟫_ℝ) ^ 2) =
      fun n ↦ c ^ 2 * (lam n * ⟪b n, u⟫_ℝ ^ 2) := by
    ext n
    ring
  rw [hterm, tsum_mul_left]

/-- Scalar multiplication preserves `HilbertBasis.HasFiniteSpectralEnergy`. -/
theorem hasFiniteSpectralEnergy_smul (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} {u : H}
    (hu : b.HasFiniteSpectralEnergy lam u) (c : ℝ) :
    b.HasFiniteSpectralEnergy lam (c • u) := by
  rw [hasFiniteSpectralEnergy_iff] at hu ⊢
  have hterm : (fun n ↦ lam n * ⟪b n, c • u⟫_ℝ ^ 2) =
      fun n ↦ c ^ 2 * (lam n * ⟪b n, u⟫_ℝ ^ 2) := by
    ext n
    rw [inner_smul_right]
    ring
  rw [hterm]
  exact hu.const_smul (c ^ 2)

/-- Nonnegative spectral weights yield nonnegative spectral energy for every vector. -/
theorem spectralEnergy_nonneg (b : HilbertBasis ι ℝ H) {lam : ι → ℝ}
    (hlam : ∀ n, 0 ≤ lam n) (u : H) :
    0 ≤ b.spectralEnergy lam u :=
  tsum_nonneg fun n ↦ mul_nonneg (hlam n) (sq_nonneg _)

/-- The bilinear spectral form series is summable whenever both arguments have finite spectral
energy. -/
theorem summable_spectralForm (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} {u v : H}
    (hu : b.HasFiniteSpectralEnergy lam u) (hv : b.HasFiniteSpectralEnergy lam v) :
    Summable (fun n ↦ lam n * ⟪b n, u⟫_ℝ * ⟪b n, v⟫_ℝ) := by
  have habs : Summable (fun n ↦ (|lam n * ⟪b n, u⟫_ℝ ^ 2| + |lam n * ⟪b n, v⟫_ℝ ^ 2|) / 2) :=
    (hu.abs.add hv.abs).div_const 2
  refine Summable.of_norm_bounded habs fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow]
  nlinarith [abs_nonneg (lam n), two_mul_le_add_sq |⟪b n, u⟫_ℝ| |⟪b n, v⟫_ℝ|]

/-- Sum of two finite-energy vectors has finite spectral energy. -/
theorem hasFiniteSpectralEnergy_add (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} {u v : H}
    (hu : b.HasFiniteSpectralEnergy lam u) (hv : b.HasFiniteSpectralEnergy lam v) :
    b.HasFiniteSpectralEnergy lam (u + v) := by
  rw [hasFiniteSpectralEnergy_iff]
  have hform := (b.summable_spectralForm hu hv).const_smul (2 : ℝ)
  have hsum : Summable (fun n ↦ lam n * ⟪b n, u⟫_ℝ ^ 2 +
      2 * (lam n * ⟪b n, u⟫_ℝ * ⟪b n, v⟫_ℝ) + lam n * ⟪b n, v⟫_ℝ ^ 2) :=
    (hu.add hform).add hv
  refine hsum.congr fun n ↦ ?_
  rw [inner_add_right]
  ring

/-- Difference of two finite-energy vectors has finite spectral energy. -/
theorem hasFiniteSpectralEnergy_sub (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} {u v : H}
    (hu : b.HasFiniteSpectralEnergy lam u) (hv : b.HasFiniteSpectralEnergy lam v) :
    b.HasFiniteSpectralEnergy lam (u - v) := by
  rw [sub_eq_add_neg]
  exact b.hasFiniteSpectralEnergy_add hu ((b.hasFiniteSpectralEnergy_neg lam v).mpr hv)

/-- Left additivity of `HilbertBasis.spectralForm` on finite-energy vectors. -/
theorem spectralForm_add_left (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} {u₁ u₂ v : H}
    (hu₁ : b.HasFiniteSpectralEnergy lam u₁) (hu₂ : b.HasFiniteSpectralEnergy lam u₂)
    (hv : b.HasFiniteSpectralEnergy lam v) :
    b.spectralForm lam (u₁ + u₂) v = b.spectralForm lam u₁ v + b.spectralForm lam u₂ v := by
  simp only [spectralForm_def]
  have h1 := b.summable_spectralForm hu₁ hv
  have h2 := b.summable_spectralForm hu₂ hv
  rw [← h1.tsum_add h2]
  congr 1
  ext n
  rw [inner_add_right]
  ring

/-- Right additivity of `HilbertBasis.spectralForm` on finite-energy vectors. -/
theorem spectralForm_add_right (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} {u v₁ v₂ : H}
    (hu : b.HasFiniteSpectralEnergy lam u) (hv₁ : b.HasFiniteSpectralEnergy lam v₁)
    (hv₂ : b.HasFiniteSpectralEnergy lam v₂) :
    b.spectralForm lam u (v₁ + v₂) = b.spectralForm lam u v₁ + b.spectralForm lam u v₂ := by
  rw [spectralForm_comm, b.spectralForm_add_left hv₁ hv₂ hu, spectralForm_comm b lam u v₁,
    spectralForm_comm b lam u v₂]

/-- Left scalar homogeneity of `HilbertBasis.spectralForm`. -/
theorem spectralForm_smul_left (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) (c : ℝ) (u v : H) :
    b.spectralForm lam (c • u) v = c * b.spectralForm lam u v := by
  simp only [spectralForm_def, inner_smul_right]
  have hterm : (fun n ↦ lam n * (c * ⟪b n, u⟫_ℝ) * ⟪b n, v⟫_ℝ) =
      fun n ↦ c * (lam n * ⟪b n, u⟫_ℝ * ⟪b n, v⟫_ℝ) := by
    ext n
    ring
  rw [hterm, tsum_mul_left]

/-- Right scalar homogeneity of `HilbertBasis.spectralForm`. -/
theorem spectralForm_smul_right (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) (c : ℝ) (u v : H) :
    b.spectralForm lam u (c • v) = c * b.spectralForm lam u v := by
  rw [spectralForm_comm, b.spectralForm_smul_left, spectralForm_comm]

/-- Expansion of `b.spectralEnergy lam (u + v)` for finite-energy vectors. -/
theorem spectralEnergy_add (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} {u v : H}
    (hu : b.HasFiniteSpectralEnergy lam u) (hv : b.HasFiniteSpectralEnergy lam v) :
    b.spectralEnergy lam (u + v) =
      b.spectralEnergy lam u + 2 * b.spectralForm lam u v + b.spectralEnergy lam v := by
  rw [← spectralForm_self, b.spectralForm_add_left hu hv (b.hasFiniteSpectralEnergy_add hu hv),
    b.spectralForm_add_right hu hu hv, b.spectralForm_add_right hv hu hv, spectralForm_self,
    spectralForm_self, spectralForm_comm b lam v u]
  ring

/-- Expansion of `b.spectralEnergy lam (u - v)` for finite-energy vectors. -/
theorem spectralEnergy_sub (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} {u v : H}
    (hu : b.HasFiniteSpectralEnergy lam u) (hv : b.HasFiniteSpectralEnergy lam v) :
    b.spectralEnergy lam (u - v) =
      b.spectralEnergy lam u - 2 * b.spectralForm lam u v + b.spectralEnergy lam v := by
  rw [sub_eq_add_neg,
    b.spectralEnergy_add hu ((b.hasFiniteSpectralEnergy_neg lam v).mpr hv),
    spectralEnergy_neg, ← neg_one_smul ℝ v, spectralForm_smul_right]
  ring

/-- Parallelogram identity for `HilbertBasis.spectralEnergy` on finite-energy vectors. -/
theorem spectralEnergy_parallelogram (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} {u v : H}
    (hu : b.HasFiniteSpectralEnergy lam u) (hv : b.HasFiniteSpectralEnergy lam v) :
    b.spectralEnergy lam (u + v) + b.spectralEnergy lam (u - v) =
      2 * b.spectralEnergy lam u + 2 * b.spectralEnergy lam v := by
  rw [b.spectralEnergy_add hu hv, b.spectralEnergy_sub hu hv]
  ring

/-- Polarization identity expressing `HilbertBasis.spectralForm` via `HilbertBasis.spectralEnergy`.
-/
theorem spectralEnergy_polarization (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} {u v : H}
    (hu : b.HasFiniteSpectralEnergy lam u) (hv : b.HasFiniteSpectralEnergy lam v) :
    4 * b.spectralForm lam u v =
      b.spectralEnergy lam (u + v) - b.spectralEnergy lam (u - v) := by
  rw [b.spectralEnergy_add hu hv, b.spectralEnergy_sub hu hv]
  ring

end SpectralEnergy

/-! ### 2. Weighted Ky Fan variational trace principle -/

section KyFan

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma unweighted_kyFan_sum_le (b : HilbertBasis ℕ ℝ H) {lam : ℕ → ℝ}
    (hlam : Monotone lam) (k : ℕ) {u : Fin k → H} (hu_orth : Orthonormal ℝ u)
    (hu_energy : ∀ i, b.HasFiniteSpectralEnergy lam (u i)) :
    ∑ i : Fin k, lam i.val ≤ ∑ i : Fin k, b.spectralEnergy lam (u i) := by
  cases k with
  | zero => simp
  | succ r =>
    let c : ℕ → ℝ := fun n ↦ ∑ j : Fin (r + 1), ⟪b n, u j⟫_ℝ ^ 2
    have hc_nonneg : ∀ n, 0 ≤ c n := fun n ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hc_le_one : ∀ n, c n ≤ 1 := fun n ↦ by
      have hbessel := hu_orth.sum_inner_products_le (s := Finset.univ) (b n)
      have hnorm : ‖b n‖ ^ 2 = 1 := by rw [b.orthonormal.1 n, one_pow]
      have hsq : ∑ j : Fin (r + 1), ‖⟪u j, b n⟫_ℝ‖ ^ 2 = c n := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
      linarith
    have hc_hasSum : HasSum c (r + 1 : ℝ) := by
      have hj : ∀ j ∈ (Finset.univ : Finset (Fin (r + 1))),
          HasSum (fun n ↦ ⟪b n, u j⟫_ℝ ^ 2) 1 := by
        intro j _
        have hp := b.hasSum_norm_inner_sq (u j)
        have hu1 : ‖u j‖ ^ 2 = 1 := by rw [hu_orth.1 j, one_pow]
        rw [hu1] at hp
        refine hp.congr_fun fun n ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
      simpa [c] using hasSum_sum hj
    have henergy_hasSum :
        HasSum (fun n ↦ lam n * c n) (∑ j : Fin (r + 1), b.spectralEnergy lam (u j)) := by
      have hj : ∀ j ∈ (Finset.univ : Finset (Fin (r + 1))),
          HasSum (fun n ↦ lam n * ⟪b n, u j⟫_ℝ ^ 2) (b.spectralEnergy lam (u j)) :=
        fun j _ ↦ (hu_energy j).hasSum
      have hsum := hasSum_sum hj
      refine hsum.congr_fun fun n ↦ ?_
      simp [c, Finset.mul_sum]
    have hc_shift : HasSum (fun n ↦ c (n + (r + 1)))
        ((r + 1 : ℝ) - ∑ i ∈ Finset.range (r + 1), c i) :=
      (hasSum_nat_add_iff' (r + 1)).mpr hc_hasSum
    have henergy_shift : HasSum (fun n ↦ lam (n + (r + 1)) * c (n + (r + 1)))
        ((∑ j : Fin (r + 1), b.spectralEnergy lam (u j)) -
          ∑ i ∈ Finset.range (r + 1), lam i * c i) :=
      (hasSum_nat_add_iff' (r + 1)).mpr henergy_hasSum
    have htail_le :
        lam r * ((r + 1 : ℝ) - ∑ i ∈ Finset.range (r + 1), c i) ≤
          (∑ j : Fin (r + 1), b.spectralEnergy lam (u j)) -
            ∑ i ∈ Finset.range (r + 1), lam i * c i := by
      refine hasSum_le (fun n ↦ ?_) (hc_shift.mul_left (lam r)) henergy_shift
      exact mul_le_mul_of_nonneg_right (hlam (by omega)) (hc_nonneg _)
    have hhead_le :
        (∑ i ∈ Finset.range (r + 1), lam i) - ∑ i ∈ Finset.range (r + 1), lam i * c i ≤
          lam r * ((r + 1 : ℝ) - ∑ i ∈ Finset.range (r + 1), c i) := by
      have hsum_id :
          (∑ i ∈ Finset.range (r + 1), lam i) - ∑ i ∈ Finset.range (r + 1), lam i * c i =
            ∑ i ∈ Finset.range (r + 1), lam i * (1 - c i) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      have hrhs_id :
          lam r * ((r + 1 : ℝ) - ∑ i ∈ Finset.range (r + 1), c i) =
            ∑ i ∈ Finset.range (r + 1), lam r * (1 - c i) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
      rw [hsum_id, hrhs_id]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact mul_le_mul_of_nonneg_right (hlam hir) (sub_nonneg.mpr (hc_le_one i))
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ lam i)]
    linarith

/-- **Weighted Ky Fan variational trace inequality.** For a monotone spectral sequence `lam : ℕ → ℝ`
and antitone nonnegative weights `ω : Fin k → ℝ`, the weighted sum of the first `k` eigenvalues
is bounded above by the weighted spectral energy of any finite-energy orthonormal family
`u : Fin k → H`. -/
theorem kyFan_sum_le_spectralEnergy (b : HilbertBasis ℕ ℝ H) {lam : ℕ → ℝ}
    (hlam : Monotone lam) {k : ℕ} {ω : Fin k → ℝ} (hω_anti : Antitone ω)
    (hω_nonneg : ∀ i, 0 ≤ ω i) {u : Fin k → H} (hu_orth : Orthonormal ℝ u)
    (hu_energy : ∀ i, b.HasFiniteSpectralEnergy lam (u i)) :
    ∑ i : Fin k, ω i * lam i.val ≤ ∑ i : Fin k, ω i * b.spectralEnergy lam (u i) := by
  induction k with
  | zero => simp
  | succ m ih =>
    let ω' : Fin m → ℝ := fun i ↦ ω i.castSucc - ω (Fin.last m)
    have hω'_anti : Antitone ω' := fun i j hij ↦
      sub_le_sub_right (hω_anti (Fin.castSucc_le_castSucc_iff.mpr hij)) _
    have hω'_nonneg : ∀ i : Fin m, 0 ≤ ω' i := fun i ↦
      sub_nonneg.mpr (hω_anti (Fin.le_last i.castSucc))
    have hu'_orth : Orthonormal ℝ (u ∘ Fin.castSucc) :=
      hu_orth.comp Fin.castSucc (Fin.castSucc_injective m)
    have hu'_energy : ∀ i : Fin m, b.HasFiniteSpectralEnergy lam ((u ∘ Fin.castSucc) i) :=
      fun i ↦ hu_energy i.castSucc
    have h_ih := ih hω'_anti hω'_nonneg hu'_orth hu'_energy
    have h_unw := unweighted_kyFan_sum_le b hlam (m + 1) hu_orth hu_energy
    have h_last := mul_le_mul_of_nonneg_left h_unw (hω_nonneg (Fin.last m))
    have hlhs :
        ∑ i : Fin (m + 1), ω i * lam i.val =
          (∑ i : Fin m, ω' i * lam i.val) + ω (Fin.last m) * ∑ j : Fin (m + 1), lam j.val := by
      rw [Fin.sum_univ_castSucc (fun i : Fin (m + 1) ↦ ω i * lam i.val),
        Fin.sum_univ_castSucc (fun j : Fin (m + 1) ↦ lam j.val)]
      simp only [ω', Fin.val_castSucc, Fin.val_last, sub_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
      ring
    have hrhs :
        ∑ i : Fin (m + 1), ω i * b.spectralEnergy lam (u i) =
          (∑ i : Fin m, ω' i * b.spectralEnergy lam (u i.castSucc)) +
            ω (Fin.last m) * ∑ j : Fin (m + 1), b.spectralEnergy lam (u j) := by
      rw [Fin.sum_univ_castSucc (fun i : Fin (m + 1) ↦ ω i * b.spectralEnergy lam (u i)),
        Fin.sum_univ_castSucc (fun j : Fin (m + 1) ↦ b.spectralEnergy lam (u j))]
      simp only [ω', sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    rw [hlhs, hrhs]
    exact add_le_add h_ih h_last

/-- **Ky Fan variational minimum characterization.** For monotone `lam : ℕ → ℝ` and antitone
nonnegative weights `ω : Fin k → ℝ`, the sum `∑ i : Fin k, ω i * lam i.1` is the least weighted
spectral energy over all finite-energy orthonormal families `u : Fin k → H`, attained at
`u i = b i.1`. -/
theorem isLeast_kyFan_spectralEnergy (b : HilbertBasis ℕ ℝ H) {lam : ℕ → ℝ}
    (hlam : Monotone lam) {k : ℕ} {ω : Fin k → ℝ} (hω_anti : Antitone ω)
    (hω_nonneg : ∀ i, 0 ≤ ω i) :
    IsLeast
      { s : ℝ | ∃ u : Fin k → H, Orthonormal ℝ u ∧
        (∀ i, b.HasFiniteSpectralEnergy lam (u i)) ∧
        s = ∑ i : Fin k, ω i * b.spectralEnergy lam (u i) }
      (∑ i : Fin k, ω i * lam i.val) := by
  refine ⟨⟨fun i : Fin k ↦ b i.val, b.orthonormal.comp Fin.val Fin.val_injective,
    fun i ↦ b.hasFiniteSpectralEnergy_basis lam i.val, ?_⟩, ?_⟩
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [b.spectralEnergy_basis]
  · rintro _ ⟨u, hu_orth, hu_energy, rfl⟩
    exact b.kyFan_sum_le_spectralEnergy hlam hω_anti hω_nonneg hu_orth hu_energy

/-- **Weighted Ky Fan variational trace inequality on `{b 0}ᗮ`.** For any finite-energy
orthonormal family `u : Fin k → H` orthogonal to `b 0`, the weighted spectral energy bounds
`∑ i : Fin k, ω i * lam (i.1 + 1)` from below. -/
theorem kyFan_sum_le_spectralEnergy_orth_zero (b : HilbertBasis ℕ ℝ H) {lam : ℕ → ℝ}
    (hlam : Monotone lam) {k : ℕ} {ω : Fin k → ℝ} (hω_anti : Antitone ω)
    (hω_nonneg : ∀ i, 0 ≤ ω i) {u : Fin k → H} (hu_orth : Orthonormal ℝ u)
    (hu_zero : ∀ i, ⟪b 0, u i⟫_ℝ = 0)
    (hu_energy : ∀ i, b.HasFiniteSpectralEnergy lam (u i)) :
    ∑ i : Fin k, ω i * lam (i.val + 1) ≤ ∑ i : Fin k, ω i * b.spectralEnergy lam (u i) := by
  cases k with
  | zero => simp
  | succ m =>
    let ω' : Fin (m + 2) → ℝ := Fin.cases (ω 0) ω
    have hω'_anti : Antitone ω' := by
      intro x y hxy
      refine Fin.cases (fun hxy' ↦ ?_) (fun i hxy' ↦ ?_) x hxy
      · refine Fin.cases (fun _ ↦ le_rfl) (fun j _ ↦ hω_anti (Fin.zero_le j)) y hxy'
      · refine Fin.cases (fun h0 ↦ by have : (i.succ : ℕ) ≤ 0 := h0; simp at this)
          (fun j hij ↦ hω_anti (Fin.succ_le_succ_iff.mp hij)) y hxy'
    have hω'_nonneg : ∀ j : Fin (m + 2), 0 ≤ ω' j :=
      Fin.cases (hω_nonneg 0) hω_nonneg
    let u' : Fin (m + 2) → H := Fin.cases (b 0) u
    have hu'_orth : Orthonormal ℝ u' := by
      rw [orthonormal_iff_ite]
      intro x y
      refine Fin.cases ?_ (fun i ↦ ?_) x
      · refine Fin.cases ?_ (fun j ↦ ?_) y
        · simp [u', b.orthonormal.1 0]
        · dsimp only [u']
          rw [Fin.cases_zero, Fin.cases_succ, hu_zero j,
            ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.succ_ne_zero j).symm]
      · refine Fin.cases ?_ (fun j ↦ ?_) y
        · dsimp only [u']
          have h0 : ⟪u i, b 0⟫_ℝ = 0 := by rw [real_inner_comm, hu_zero i]
          rw [Fin.cases_succ, Fin.cases_zero, h0,
            ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.succ_ne_zero i)]
        · simp only [u', Fin.cases_succ, Fin.succ_inj]
          exact orthonormal_iff_ite.mp hu_orth i j
    have hu'_energy : ∀ j : Fin (m + 2), b.HasFiniteSpectralEnergy lam (u' j) :=
      Fin.cases (b.hasFiniteSpectralEnergy_basis lam 0) hu_energy
    have hle := b.kyFan_sum_le_spectralEnergy hlam hω'_anti hω'_nonneg hu'_orth hu'_energy
    rw [Fin.sum_univ_succ (fun j : Fin (m + 2) ↦ ω' j * lam j.val),
      Fin.sum_univ_succ (fun j : Fin (m + 2) ↦ ω' j * b.spectralEnergy lam (u' j))] at hle
    simp only [ω', u', Fin.cases_zero, Fin.cases_succ, Fin.val_zero, Fin.val_succ,
      b.spectralEnergy_basis] at hle
    linarith

/-- **Ky Fan variational minimum characterization on `{b 0}ᗮ`.** For monotone `lam : ℕ → ℝ` and
antitone nonnegative weights `ω : Fin k → ℝ`, the sum `∑ i : Fin k, ω i * lam (i.1 + 1)` is the
least weighted spectral energy over finite-energy orthonormal families `u : Fin k → H` orthogonal
to `b 0`, attained at `u i = b (i.1 + 1)`. -/
theorem isLeast_kyFan_spectralEnergy_orth_zero (b : HilbertBasis ℕ ℝ H) {lam : ℕ → ℝ}
    (hlam : Monotone lam) {k : ℕ} {ω : Fin k → ℝ} (hω_anti : Antitone ω)
    (hω_nonneg : ∀ i, 0 ≤ ω i) :
    IsLeast
      { s : ℝ | ∃ u : Fin k → H, Orthonormal ℝ u ∧ (∀ i, ⟪b 0, u i⟫_ℝ = 0) ∧
        (∀ i, b.HasFiniteSpectralEnergy lam (u i)) ∧
        s = ∑ i : Fin k, ω i * b.spectralEnergy lam (u i) }
      (∑ i : Fin k, ω i * lam (i.val + 1)) := by
  refine ⟨⟨fun i : Fin k ↦ b (i.val + 1),
    b.orthonormal.comp (fun i : Fin k ↦ i.val + 1) (fun i j hij ↦ Fin.ext (Nat.succ.inj hij)),
    fun i ↦ ?_, fun i ↦ b.hasFiniteSpectralEnergy_basis lam (i.val + 1), ?_⟩, ?_⟩
  · rw [inner_basis_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero i.val).symm]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [b.spectralEnergy_basis]
  · rintro _ ⟨u, hu_orth, hu_zero, hu_energy, rfl⟩
    exact b.kyFan_sum_le_spectralEnergy_orth_zero hlam hω_anti hω_nonneg hu_orth hu_zero hu_energy

end KyFan

/-! ### 3. Subspace isometric eigenvalue comparison -/

section SubspaceComparison

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H']

/-- **Subspace isometric eigenvalue lower bound.** If `ι : H' →ₗ[ℝ] H` is isometric, sends `b' 0`
to `b 0`, and preserves spectral energy on finite-energy vectors, then `lam i ≤ lam' i` for every
`i ≥ 1`. -/
theorem eigenvalue_le_of_isometry_spectralEnergy
    (b : HilbertBasis ℕ ℝ H) {lam : ℕ → ℝ} (hlam : Monotone lam)
    (b' : HilbertBasis ℕ ℝ H') {lam' : ℕ → ℝ} (hlam' : Monotone lam')
    (ι : H' →ₗ[ℝ] H) (hι_inner : ∀ u v : H', ⟪ι u, ι v⟫_ℝ = ⟪u, v⟫_ℝ)
    (hι_zero : ι (b' 0) = b 0)
    (hι_energy : ∀ v : H', b'.HasFiniteSpectralEnergy lam' v →
      b.HasFiniteSpectralEnergy lam (ι v) ∧
        b.spectralEnergy lam (ι v) = b'.spectralEnergy lam' v)
    {i : ℕ} (hi : 1 ≤ i) :
    lam i ≤ lam' i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  let v' : Fin (m + 1) → H' := fun j ↦ b' (j.val + 1)
  have hv'_orth : Orthonormal ℝ v' :=
    b'.orthonormal.comp (fun j : Fin (m + 1) ↦ j.val + 1)
      (fun a b hab ↦ Fin.ext (Nat.succ.inj hab))
  let W' : Submodule ℝ H' := Submodule.span ℝ (Set.range v')
  have hfin_W' : FiniteDimensional ℝ W' := FiniteDimensional.span_of_finite ℝ (Set.finite_range v')
  have hdim_W' : Module.finrank ℝ W' = m + 1 := by
    rw [finrank_span_eq_card hv'_orth.linearIndependent, Fintype.card_fin]
  let Φ : W' →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun w j ↦ ⟪b (j.val + 1), ι w⟫_ℝ
      map_add' := fun x y ↦ by
        ext j
        simp [map_add, inner_add_right]
      map_smul' := fun c x ↦ by
        ext j
        simp [map_smul, inner_smul_right] }
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  have hle_rk : Module.finrank ℝ (LinearMap.range Φ) ≤ m := by
    simpa using Submodule.finrank_le (LinearMap.range Φ)
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker Φ) := by omega
  have hker_ne : LinearMap.ker Φ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hw_coe_ne : (w : H') ≠ 0 := Subtype.coe_injective.ne hw_ne
  have hw_sq_pos : 0 < ‖(w : H')‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_coe_ne)
  obtain ⟨c, hc_eq⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp w.property
  have hw_sum : ∑ j : Fin (m + 1), c j • b' (j.val + 1) = (w : H') := by
    simpa [v', Finsupp.sum_fintype] using hc_eq
  have hw_coord : ∀ n : ℕ, ⟪b' n, (w : H')⟫_ℝ = ∑ j : Fin (m + 1), c j * ⟪b' n, b' (j.val + 1)⟫_ℝ :=
    fun n ↦ by
      rw [← hw_sum, inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_right]
  have hw_zero : ⟪b' 0, (w : H')⟫_ℝ = 0 := by
    rw [hw_coord 0]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [inner_basis_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero j.val).symm,
      mul_zero]
  have hw_tail : ∀ n : ℕ, m + 1 < n → ⟪b' n, (w : H')⟫_ℝ = 0 := fun n hn ↦ by
    rw [hw_coord n]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj : j.val + 1 ≤ m + 1 := j.isLt
    rw [inner_basis_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), mul_zero]
  have hw_en' : b'.HasFiniteSpectralEnergy lam' (w : H') := by
    rw [hasFiniteSpectralEnergy_iff]
    refine summable_of_ne_finset_zero (s := Finset.range (m + 2)) fun n hn ↦ ?_
    have hgt : m + 1 < n := by
      have := Finset.mem_range.not.mp hn
      omega
    rw [hw_tail n hgt]
    simp
  have hw_ub : b'.spectralEnergy lam' (w : H') ≤ lam' (m + 1) * ‖(w : H')‖ ^ 2 := by
    have hparseval : HasSum (fun n ↦ lam' (m + 1) * ⟪b' n, (w : H')⟫_ℝ ^ 2)
        (lam' (m + 1) * ‖(w : H')‖ ^ 2) := by
      have hp := (b'.hasSum_norm_inner_sq (w : H')).mul_left (lam' (m + 1))
      refine hp.congr_fun fun n ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    refine hasSum_le (fun n ↦ ?_) hw_en'.hasSum hparseval
    rcases le_or_gt n (m + 1) with hn | hn
    · exact mul_le_mul_of_nonneg_right (hlam' hn) (sq_nonneg _)
    · rw [hw_tail n hn]
      simp
  obtain ⟨hιw_en, hιw_eq⟩ := hι_energy (w : H') hw_en'
  have hιw_head : ∀ n : ℕ, n < m + 1 → ⟪b n, ι (w : H')⟫_ℝ = 0 := fun n hn ↦ by
    cases n with
    | zero => rw [← hι_zero, hι_inner, hw_zero]
    | succ k =>
      have hk : k < m := by omega
      have hker := LinearMap.mem_ker.mp hw_mem
      have hj := congrFun hker ⟨k, hk⟩
      simpa [Φ] using hj
  have hιw_lb : lam (m + 1) * ‖(w : H')‖ ^ 2 ≤ b.spectralEnergy lam (ι (w : H')) := by
    have hnorm_ι : ‖ι (w : H')‖ ^ 2 = ‖(w : H')‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hι_inner, real_inner_self_eq_norm_sq]
    have hparseval : HasSum (fun n ↦ lam (m + 1) * ⟪b n, ι (w : H')⟫_ℝ ^ 2)
        (lam (m + 1) * ‖(w : H')‖ ^ 2) := by
      rw [← hnorm_ι]
      have hp := (b.hasSum_norm_inner_sq (ι (w : H'))).mul_left (lam (m + 1))
      refine hp.congr_fun fun n ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    refine hasSum_le (fun n ↦ ?_) hparseval hιw_en.hasSum
    rcases lt_or_ge n (m + 1) with hn | hn
    · rw [hιw_head n hn]
      simp
    · exact mul_le_mul_of_nonneg_right (hlam hn) (sq_nonneg _)
  have hmul : lam (m + 1) * ‖(w : H')‖ ^ 2 ≤ lam' (m + 1) * ‖(w : H')‖ ^ 2 := by
    linarith
  exact le_of_mul_le_mul_right hmul hw_sq_pos

/-- **Quantitative upper eigenvalue error bound.** Under isometric energy-preserving embedding `ι`
and nonnegative eigenvalues `lam`, the `i`-th subspace eigenvalue exceeds `lam i` by at most the
spectral energy of the basis defect `b i - ι (b' i)`. -/
theorem eigenvalue_le_add_spectralEnergy_sub
    (b : HilbertBasis ℕ ℝ H) {lam : ℕ → ℝ} (hlam_nonneg : ∀ n, 0 ≤ lam n)
    (b' : HilbertBasis ℕ ℝ H') {lam' : ℕ → ℝ}
    (ι : H' →ₗ[ℝ] H) (hι_inner : ∀ u v : H', ⟪ι u, ι v⟫_ℝ = ⟪u, v⟫_ℝ)
    (hι_energy : ∀ v : H', b'.HasFiniteSpectralEnergy lam' v →
      b.HasFiniteSpectralEnergy lam (ι v) ∧
        b.spectralEnergy lam (ι v) = b'.spectralEnergy lam' v)
    (i : ℕ) :
    lam' i ≤ lam i + b.spectralEnergy lam (b i - ι (b' i)) := by
  have hbi_en : b.HasFiniteSpectralEnergy lam (b i) := b.hasFiniteSpectralEnergy_basis lam i
  obtain ⟨hιbi_en, hιbi_eq⟩ :=
    hι_energy (b' i) (b'.hasFiniteSpectralEnergy_basis lam' i)
  have hsub := b.spectralEnergy_sub hbi_en hιbi_en
  rw [b.spectralEnergy_basis, hιbi_eq, b'.spectralEnergy_basis,
    b.spectralForm_basis_left] at hsub
  have hcs : ⟪b i, ι (b' i)⟫_ℝ ≤ 1 := by
    have h1 := real_inner_le_norm (b i) (ι (b' i))
    have hb1 : ‖b i‖ = 1 := b.orthonormal.1 i
    have hι1 : ‖ι (b' i)‖ = 1 := by
      have hsq : ‖ι (b' i)‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, hι_inner, real_inner_self_eq_norm_sq,
          b'.orthonormal.1 i, one_pow]
      nlinarith [norm_nonneg (ι (b' i))]
    rw [hb1, hι1, mul_one] at h1
    exact h1
  have hnonneg : 0 ≤ 2 * lam i * (1 - ⟪b i, ι (b' i)⟫_ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) (hlam_nonneg i)) (sub_nonneg.mpr hcs)
  linarith

/-- **Exact spectral matching from subspace preimages.** If `u : Fin k → H'` maps onto
`b 1, ..., b k` under `ι` with finite `b'`-spectral energy, then `lam' (i.1 + 1) = lam (i.1 + 1)`
for every `i : Fin k`, regardless of eigenvalue multiplicity. -/
theorem eigenvalue_eq_of_range_subset
    (b : HilbertBasis ℕ ℝ H) {lam : ℕ → ℝ} (hlam : Monotone lam)
    (b' : HilbertBasis ℕ ℝ H') {lam' : ℕ → ℝ} (hlam' : Monotone lam')
    (ι : H' →ₗ[ℝ] H) (hι_inner : ∀ x y : H', ⟪ι x, ι y⟫_ℝ = ⟪x, y⟫_ℝ)
    (hι_zero : ι (b' 0) = b 0)
    (hι_energy : ∀ v : H', b'.HasFiniteSpectralEnergy lam' v →
      b.HasFiniteSpectralEnergy lam (ι v) ∧
        b.spectralEnergy lam (ι v) = b'.spectralEnergy lam' v)
    {k : ℕ} {u : Fin k → H'} (hu_eq : ∀ j : Fin k, ι (u j) = b (j.val + 1))
    (hu_energy : ∀ j : Fin k, b'.HasFiniteSpectralEnergy lam' (u j))
    (i : Fin k) :
    lam' (i.val + 1) = lam (i.val + 1) := by
  have hle : ∀ j ∈ (Finset.univ : Finset (Fin k)), lam (j.val + 1) ≤ lam' (j.val + 1) :=
    fun j _ ↦ b.eigenvalue_le_of_isometry_spectralEnergy hlam b' hlam' ι hι_inner hι_zero
      hι_energy (by omega)
  have hu_orth : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro j₁ j₂
    rw [← hι_inner, hu_eq j₁, hu_eq j₂, inner_basis_eq_ite]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (Fin.ext (Nat.succ.inj h1)) h2
    · subst h2; exact absurd rfl h1
    · rfl
  have hu_zero : ∀ j : Fin k, ⟪b' 0, u j⟫_ℝ = 0 := fun j ↦ by
    rw [← hι_inner, hι_zero, hu_eq j, inner_basis_eq_ite,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero j.val).symm]
  have hky := b'.kyFan_sum_le_spectralEnergy_orth_zero hlam'
    (ω := fun _ : Fin k ↦ (1 : ℝ)) antitone_const (fun _ ↦ zero_le_one)
    hu_orth hu_zero hu_energy
  have hsum_le : ∑ j : Fin k, lam' (j.val + 1) ≤ ∑ j : Fin k, lam (j.val + 1) := by
    have hrhs : ∑ j : Fin k, (1 : ℝ) * b'.spectralEnergy lam' (u j) =
        ∑ j : Fin k, lam (j.val + 1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_mul, ← (hι_energy (u j) (hu_energy j)).2, hu_eq j, b.spectralEnergy_basis]
    have hlhs : ∑ j : Fin k, (1 : ℝ) * lam' (j.val + 1) = ∑ j : Fin k, lam' (j.val + 1) := by
      simp
    linarith
  have hsum_eq : ∑ j : Fin k, lam (j.val + 1) = ∑ j : Fin k, lam' (j.val + 1) :=
    le_antisymm (Finset.sum_le_sum hle) hsum_le
  exact ((Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq i (Finset.mem_univ i)).symm

end SubspaceComparison

end HilbertBasis

/-! ### 4. Coercive variational forms and bounded self-adjoint operators -/

namespace ContinuousLinearMap

section OrthonormalEigenvec

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The normalized variational eigenfunctions `(eigval n)⁻¹.sqrt • eigvec n` form a `B`-orthonormal
sequence in `V`. -/
theorem orthonormal_energy_eigvec (B : V →L[ℝ] V →L[ℝ] ℝ)
    {J : V →L[ℝ] H} (basis : HilbertBasis ℕ ℝ H) (eigval : ℕ → ℝ) (eigvec : ℕ → V)
    (hpos : ∀ n, 0 < eigval n) (hJeq : ∀ n, J (eigvec n) = basis n)
    (heig : ∀ (n : ℕ) (v : V), B (eigvec n) v = eigval n * ⟪J (eigvec n), J v⟫_ℝ) :
    (∀ n, B ((eigval n)⁻¹.sqrt • eigvec n) ((eigval n)⁻¹.sqrt • eigvec n) = 1) ∧
      Pairwise fun m n ↦
        B ((eigval m)⁻¹.sqrt • eigvec m) ((eigval n)⁻¹.sqrt • eigvec n) = 0 := by
  have hinner : ∀ m n : ℕ,
      B ((eigval m)⁻¹.sqrt • eigvec m) ((eigval n)⁻¹.sqrt • eigvec n) =
        if m = n then 1 else 0 := fun m n ↦ by
    simp only [map_smul, smul_apply, smul_eq_mul, heig m (eigvec n), hJeq m, hJeq n]
    classical
    rw [orthonormal_iff_ite.mp basis.orthonormal m n]
    split_ifs with h
    · subst h
      have hm : 0 < eigval m := hpos m
      have hsq : (eigval m)⁻¹.sqrt * (eigval m)⁻¹.sqrt = (eigval m)⁻¹ :=
        Real.mul_self_sqrt (inv_nonneg.mpr hm.le)
      calc
        (eigval m)⁻¹.sqrt * ((eigval m)⁻¹.sqrt * (eigval m * 1))
            = ((eigval m)⁻¹.sqrt * (eigval m)⁻¹.sqrt) * eigval m := by ring
        _ = (eigval m)⁻¹ * eigval m := by rw [hsq]
        _ = 1 := inv_mul_cancel₀ hm.ne'
    · simp
  refine ⟨fun n ↦ ?_, fun m n hmn ↦ ?_⟩
  · simpa using hinner n n
  · simpa [hmn] using hinner m n

end OrthonormalEigenvec

end ContinuousLinearMap

namespace IsCoercive

section CoerciveEnergy

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : V →L[ℝ] V →L[ℝ] ℝ}

/-- Every vector `u : V` has finite spectral energy in `basis` for a variational eigenbasis of a
symmetric coercive form `B`. -/
theorem hasFiniteSpectralEnergy (hB : IsCoercive B)
    (hsymm : ∀ u v : V, B u v = B v u) {J : V →L[ℝ] H}
    {ι : Type*} (basis : HilbertBasis ι ℝ H) (eigval : ι → ℝ) (eigvec : ι → V)
    (hJeq : ∀ n, J (eigvec n) = basis n)
    (heig : ∀ (n : ι) (v : V), B (eigvec n) v = eigval n * ⟪J (eigvec n), J v⟫_ℝ)
    (u : V) :
    basis.HasFiniteSpectralEnergy eigval (J u) :=
  hB.summable_mul_inner_sq hsymm hJeq heig u

section CompleteDomain

variable [CompleteSpace V]

/-- **B-orthogonal eigenbasis expansion in `V`.** Under injectivity of `J`, every `u : V` admits
the unconditional eigenfunction expansion along `(eigval n)⁻¹.sqrt • eigvec n`. -/
theorem hasSum_energy_eigvec_of_injective (hB : IsCoercive B)
    (hsymm : ∀ u v : V, B u v = B v u) {J : V →L[ℝ] H} (hJinj : Function.Injective J)
    (basis : HilbertBasis ℕ ℝ H) (eigval : ℕ → ℝ) (eigvec : ℕ → V)
    (hpos : ∀ n, 0 < eigval n) (hJeq : ∀ n, J (eigvec n) = basis n)
    (heig : ∀ (n : ℕ) (v : V), B (eigvec n) v = eigval n * ⟪J (eigvec n), J v⟫_ℝ)
    (u : V) :
    HasSum (fun n ↦ B ((eigval n)⁻¹.sqrt • eigvec n) u • ((eigval n)⁻¹.sqrt • eigvec n)) u := by
  have hg := hB.hasSum_inner_smul hsymm hJinj hJeq heig u
  refine hg.congr_fun fun n ↦ ?_
  rw [map_smul, smul_apply, smul_eq_mul, heig n u, hJeq n, smul_smul]
  have hn : 0 < eigval n := hpos n
  have hsq : (eigval n)⁻¹.sqrt * (eigval n)⁻¹.sqrt = (eigval n)⁻¹ :=
    Real.mul_self_sqrt (inv_nonneg.mpr hn.le)
  have hcoef : (eigval n)⁻¹.sqrt * (eigval n * ⟪basis n, J u⟫_ℝ) * (eigval n)⁻¹.sqrt =
      ⟪basis n, J u⟫_ℝ := by
    calc
      (eigval n)⁻¹.sqrt * (eigval n * ⟪basis n, J u⟫_ℝ) * (eigval n)⁻¹.sqrt
          = ((eigval n)⁻¹.sqrt * (eigval n)⁻¹.sqrt) * eigval n * ⟪basis n, J u⟫_ℝ := by ring
      _ = (eigval n)⁻¹ * eigval n * ⟪basis n, J u⟫_ℝ := by rw [hsq]
      _ = 1 * ⟪basis n, J u⟫_ℝ := by rw [inv_mul_cancel₀ hn.ne']
      _ = ⟪basis n, J u⟫_ℝ := one_mul _
  rw [hcoef]

/-- Identification of the coercive quadratic form `B u u` with `basis.spectralEnergy eigval (J u)`.
-/
theorem spectralEnergy_eq_of_injective (hB : IsCoercive B)
    (hsymm : ∀ u v : V, B u v = B v u) {J : V →L[ℝ] H} (hJinj : Function.Injective J)
    {ι : Type*} (basis : HilbertBasis ι ℝ H) (eigval : ι → ℝ) (eigvec : ι → V)
    (hJeq : ∀ n, J (eigvec n) = basis n)
    (heig : ∀ (n : ι) (v : V), B (eigvec n) v = eigval n * ⟪J (eigvec n), J v⟫_ℝ)
    (u : V) :
    basis.spectralEnergy eigval (J u) = B u u :=
  (hB.hasSum_mul_inner_sq hsymm hJinj hJeq heig u).tsum_eq

/-- **Ky Fan variational minimum characterization for coercive forms on `{basis 0}ᗮ`.** Over
`J`-orthonormal families `v : Fin k → V` satisfying `⟪basis 0, J (v i)⟫_ℝ = 0`, the minimum of
`∑ i : Fin k, ω i * B (v i) (v i)` is `∑ i : Fin k, ω i * eigval (i.1 + 1)`, attained at
`v i = eigvec (i.1 + 1)`. -/
theorem isLeast_kyFan_form_orth_zero (hB : IsCoercive B)
    (hsymm : ∀ u v : V, B u v = B v u) {J : V →L[ℝ] H} (hJinj : Function.Injective J)
    (basis : HilbertBasis ℕ ℝ H) (eigval : ℕ → ℝ) (eigvec : ℕ → V)
    (hmono : Monotone eigval)
    (hJeq : ∀ n, J (eigvec n) = basis n)
    (heig : ∀ (n : ℕ) (v : V), B (eigvec n) v = eigval n * ⟪J (eigvec n), J v⟫_ℝ)
    {k : ℕ} {ω : Fin k → ℝ} (hω_anti : Antitone ω) (hω_nonneg : ∀ i, 0 ≤ ω i) :
    IsLeast
      { s : ℝ | ∃ v : Fin k → V, Orthonormal ℝ (J ∘ v) ∧ (∀ i, ⟪basis 0, J (v i)⟫_ℝ = 0) ∧
        s = ∑ i : Fin k, ω i * B (v i) (v i) }
      (∑ i : Fin k, ω i * eigval (i.val + 1)) := by
  refine ⟨⟨fun i : Fin k ↦ eigvec (i.val + 1), ?_, ?_, ?_⟩, ?_⟩
  · have hcomp : J ∘ (fun i : Fin k ↦ eigvec (i.val + 1)) = fun i : Fin k ↦ basis (i.val + 1) := by
      ext i
      exact hJeq (i.val + 1)
    rw [hcomp]
    exact basis.orthonormal.comp (fun i : Fin k ↦ i.val + 1)
      (fun i j hij ↦ Fin.ext (Nat.succ.inj hij))
  · intro i
    dsimp only [Function.comp_apply]
    rw [hJeq (i.val + 1)]
    classical
    rw [orthonormal_iff_ite.mp basis.orthonormal 0 (i.val + 1),
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero i.val).symm]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [heig (i.val + 1) (eigvec (i.val + 1)), hJeq (i.val + 1), real_inner_self_eq_norm_sq,
      basis.orthonormal.1 (i.val + 1), one_pow, mul_one]
  · rintro _ ⟨v, hv_orth, hv_zero, rfl⟩
    have hky := basis.kyFan_sum_le_spectralEnergy_orth_zero hmono hω_anti hω_nonneg
      (u := J ∘ v) hv_orth hv_zero fun i ↦
        hB.hasFiniteSpectralEnergy hsymm basis eigval eigvec hJeq heig (v i)
    refine hky.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [hB.spectralEnergy_eq_of_injective hsymm hJinj basis eigval eigvec hJeq heig (v i)]

end CompleteDomain

section CompleteCodomain

variable [CompleteSpace V] [CompleteSpace H]

/-- **Existence of variational spectral sequence with Parseval energy identity.** Packages
`IsCoercive.exists_hilbertBasis_nat_monotone` together with the Parseval energy identity
`HasSum (fun n ↦ eigval n * ⟪basis n, J u⟫_ℝ ^ 2) (B u u)` when `J` is injective and compact with
dense range. -/
theorem exists_hilbertBasis_nat_spectralEnergy (hB : IsCoercive B) {J : V →L[ℝ] H}
    (hJ : IsCompactOperator J) (hdense : DenseRange J) (hJinj : Function.Injective J)
    (hsymm : ∀ u v : V, B u v = B v u) (hinf : ¬ FiniteDimensional ℝ H) :
    ∃ (basis : HilbertBasis ℕ ℝ H) (eigval : ℕ → ℝ) (eigvec : ℕ → V),
      (∀ n, 0 < eigval n) ∧
      Monotone eigval ∧
      Tendsto eigval atTop atTop ∧
      (∀ n, J (eigvec n) = basis n) ∧
      (∀ (n : ℕ) (v : V), B (eigvec n) v = eigval n * ⟪J (eigvec n), J v⟫_ℝ) ∧
      (∀ u : V, HasSum (fun n ↦ eigval n * ⟪basis n, J u⟫_ℝ ^ 2) (B u u)) ∧
      (∀ u : V, basis.spectralEnergy eigval (J u) = B u u) := by
  obtain ⟨basis, eigval, eigvec, hmono, htend, hpos, hJeq, heig, -, -⟩ :=
    hB.exists_hilbertBasis_nat_monotone hJ hdense hsymm hinf
  exact ⟨basis, eigval, eigvec, hpos, hmono, htend, hJeq, heig,
    fun u ↦ hB.hasSum_mul_inner_sq hsymm hJinj hJeq heig u,
    fun u ↦ hB.spectralEnergy_eq_of_injective hsymm hJinj basis eigval eigvec hJeq heig u⟩

end CompleteCodomain

end CoerciveEnergy

end IsCoercive

namespace IsSelfAdjoint

section BoundedOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Spectral energy identity for `1 - T`.** For a self-adjoint operator `T : H →L[ℝ] H`
diagonalized by an `ℕ`-indexed Hilbert basis `b` with eigenvalues `nu : ℕ → ℝ`, the quadratic form
`⟪(1 - T) u, u⟫_ℝ` equals the spectral energy of `u` with weights `1 - nu n`. -/
theorem hasSum_one_sub_spectralEnergy {T : H →L[ℝ] H} (hT : IsSelfAdjoint T)
    (b : HilbertBasis ℕ ℝ H) (nu : ℕ → ℝ) (hTb : ∀ n, T (b n) = nu n • b n) (u : H) :
    HasSum (fun n ↦ (1 - nu n) * ⟪b n, u⟫_ℝ ^ 2) ⟪(1 - T) u, u⟫_ℝ := by
  have hparseval : HasSum (fun n ↦ ⟪b n, u⟫_ℝ ^ 2) ⟪u, u⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    exact (b.hasSum_norm_inner_sq u).congr_fun fun n ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hTu_sum : HasSum (fun n ↦ (nu n * ⟪b n, u⟫_ℝ) • b n) (T u) := by
    have hmap := T.hasSum (b.hasSum_repr u)
    refine hmap.congr_fun fun n ↦ ?_
    rw [map_smul, hTb n, b.repr_apply_apply, smul_smul, mul_comm]
  have hinner_Tu : HasSum (fun n ↦ nu n * ⟪b n, u⟫_ℝ ^ 2) ⟪T u, u⟫_ℝ := by
    have hmap := (innerSL ℝ u).hasSum hTu_sum
    have hsym : ⟪u, T u⟫_ℝ = ⟪T u, u⟫_ℝ := (hT.isSymmetric u u).symm
    rw [innerSL_apply_apply, hsym] at hmap
    refine hmap.congr_fun fun n ↦ ?_
    rw [innerSL_apply_apply, inner_smul_right, real_inner_comm u (b n)]
    ring
  have hsub := hparseval.sub hinner_Tu
  have hquad : ⟪u, u⟫_ℝ - ⟪T u, u⟫_ℝ = ⟪(1 - T) u, u⟫_ℝ := by
    rw [sub_apply, one_apply_eq_self, inner_sub_left]
  rw [hquad] at hsub
  refine hsub.congr_fun fun n ↦ ?_
  ring

/-- Every vector `u : H` has finite spectral energy with respect to `fun n ↦ 1 - nu n` when
`T : H →L[ℝ] H` is self-adjoint and diagonalized by `b`. -/
theorem hasFiniteSpectralEnergy_one_sub {T : H →L[ℝ] H} (hT : IsSelfAdjoint T)
    (b : HilbertBasis ℕ ℝ H) (nu : ℕ → ℝ) (hTb : ∀ n, T (b n) = nu n • b n) (u : H) :
    b.HasFiniteSpectralEnergy (fun n ↦ 1 - nu n) u :=
  (hT.hasSum_one_sub_spectralEnergy b nu hTb u).summable

/-- Identification of `⟪(1 - T) u, u⟫_ℝ` with `b.spectralEnergy (fun n ↦ 1 - nu n) u`. -/
theorem one_sub_spectralEnergy_eq {T : H →L[ℝ] H} (hT : IsSelfAdjoint T)
    (b : HilbertBasis ℕ ℝ H) (nu : ℕ → ℝ) (hTb : ∀ n, T (b n) = nu n • b n) (u : H) :
    b.spectralEnergy (fun n ↦ 1 - nu n) u = ⟪(1 - T) u, u⟫_ℝ :=
  (hT.hasSum_one_sub_spectralEnergy b nu hTb u).tsum_eq

/-- **Ky Fan variational minimum characterization for `1 - T` on `{b 0}ᗮ`.** For a self-adjoint
operator `T : H →L[ℝ] H` diagonalized by `b` with antitone eigenvalues `nu : ℕ → ℝ`, the minimum of
`∑ i : Fin k, ω i * ⟪(1 - T) (u i), u i⟫_ℝ` over orthonormal families `u : Fin k → H` orthogonal
to `b 0` is `∑ i : Fin k, ω i * (1 - nu (i.1 + 1))`, attained at `u i = b (i.1 + 1)`. -/
theorem isLeast_kyFan_one_sub_orth_zero {T : H →L[ℝ] H} (hT : IsSelfAdjoint T)
    (b : HilbertBasis ℕ ℝ H) (nu : ℕ → ℝ) (hTb : ∀ n, T (b n) = nu n • b n)
    (hnu_anti : Antitone nu) {k : ℕ} {ω : Fin k → ℝ} (hω_anti : Antitone ω)
    (hω_nonneg : ∀ i, 0 ≤ ω i) :
    IsLeast
      { s : ℝ | ∃ u : Fin k → H, Orthonormal ℝ u ∧ (∀ i, ⟪b 0, u i⟫_ℝ = 0) ∧
        s = ∑ i : Fin k, ω i * ⟪(1 - T) (u i), u i⟫_ℝ }
      (∑ i : Fin k, ω i * (1 - nu (i.val + 1))) := by
  have hmono : Monotone (fun n ↦ 1 - nu n) := fun m n hmn ↦ sub_le_sub_left (hnu_anti hmn) 1
  refine ⟨⟨fun i : Fin k ↦ b (i.val + 1),
    b.orthonormal.comp (fun i : Fin k ↦ i.val + 1) (fun i j hij ↦ Fin.ext (Nat.succ.inj hij)),
    fun i ↦ ?_, ?_⟩, ?_⟩
  · classical
    rw [orthonormal_iff_ite.mp b.orthonormal 0 (i.val + 1),
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero i.val).symm]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hT.one_sub_spectralEnergy_eq b nu hTb, b.spectralEnergy_basis]
  · rintro _ ⟨u, hu_orth, hu_zero, rfl⟩
    have hky := b.kyFan_sum_le_spectralEnergy_orth_zero hmono hω_anti hω_nonneg hu_orth hu_zero
      fun i ↦ hT.hasFiniteSpectralEnergy_one_sub b nu hTb (u i)
    refine hky.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [hT.one_sub_spectralEnergy_eq b nu hTb]

/-- Nonnegativity of `⟪(1 - T) u, u⟫_ℝ` when `T` is self-adjoint with `nu 0 = 1` and antitone
eigenvalues `nu`. -/
theorem inner_one_sub_self_nonneg_of_antitone {T : H →L[ℝ] H} (hT : IsSelfAdjoint T)
    (b : HilbertBasis ℕ ℝ H) (nu : ℕ → ℝ) (hTb : ∀ n, T (b n) = nu n • b n)
    (hnu_zero : nu 0 = 1) (hnu_anti : Antitone nu) (u : H) :
    0 ≤ ⟪(1 - T) u, u⟫_ℝ := by
  rw [← hT.one_sub_spectralEnergy_eq b nu hTb]
  refine b.spectralEnergy_nonneg (fun n ↦ ?_) u
  have hn : nu n ≤ nu 0 := hnu_anti (Nat.zero_le n)
  linarith

end BoundedOperator

end IsSelfAdjoint

/-! ### 5. Non-vacuity and sharpness witnesses on `ℓ²(ℕ, ℝ)` -/

namespace HilbertBasis

section Witnesses

/-- Concrete positive attainment witness on `ℓ²(ℕ, ℝ)`: for the canonical Hilbert basis, linear
eigenvalues `lam n = n + 1`, and weights `ω = ![2, 1]`, the Ky Fan minimum `2 * 1 + 1 * 2 = 4` is
attained at `(e₀, e₁)`. -/
theorem kyFan_lp_nat_attainment_witness :
    let b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
      HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
    let lam : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
    let ω : Fin 2 → ℝ := ![2, 1]
    IsLeast
      { s : ℝ | ∃ u : Fin 2 → lp (fun _ : ℕ ↦ ℝ) 2, Orthonormal ℝ u ∧
        (∀ i, b.HasFiniteSpectralEnergy lam (u i)) ∧
        s = ∑ i : Fin 2, ω i * b.spectralEnergy lam (u i) }
      4 := by
  intro b lam ω
  have hlam : Monotone lam := fun m n hmn ↦ by
    dsimp only [lam]
    exact add_le_add_left (Nat.cast_le.mpr hmn) 1
  have hω_anti : Antitone ω := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [ω]
  have hω_nonneg : ∀ i : Fin 2, 0 ≤ ω i := by
    intro i
    fin_cases i <;> simp [ω]
  have hleast := b.isLeast_kyFan_spectralEnergy hlam hω_anti hω_nonneg
  have hval : ∑ i : Fin 2, ω i * lam i.val = 4 := by
    rw [Fin.sum_univ_two]
    norm_num [ω, lam]
  simpa [hval] using hleast

/-- Concrete positive attainment witness on `{e₀}ᗮ ⊆ ℓ²(ℕ, ℝ)`: for `lam n = n + 1` and
`ω = ![2, 1]`, the orthogonal-complement Ky Fan minimum `2 * 2 + 1 * 3 = 7` is attained at
`(e₁, e₂)`. -/
theorem kyFan_lp_nat_orth_zero_attainment_witness :
    let b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
      HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
    let lam : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
    let ω : Fin 2 → ℝ := ![2, 1]
    IsLeast
      { s : ℝ | ∃ u : Fin 2 → lp (fun _ : ℕ ↦ ℝ) 2, Orthonormal ℝ u ∧
        (∀ i, ⟪b 0, u i⟫_ℝ = 0) ∧
        (∀ i, b.HasFiniteSpectralEnergy lam (u i)) ∧
        s = ∑ i : Fin 2, ω i * b.spectralEnergy lam (u i) }
      7 := by
  intro b lam ω
  have hlam : Monotone lam := fun m n hmn ↦ by
    dsimp only [lam]
    exact add_le_add_left (Nat.cast_le.mpr hmn) 1
  have hω_anti : Antitone ω := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [ω]
  have hω_nonneg : ∀ i : Fin 2, 0 ≤ ω i := by
    intro i
    fin_cases i <;> simp [ω]
  have hleast := b.isLeast_kyFan_spectralEnergy_orth_zero hlam hω_anti hω_nonneg
  have hval : ∑ i : Fin 2, ω i * lam (i.val + 1) = 7 := by
    rw [Fin.sum_univ_two]
    norm_num [ω, lam]
  simpa [hval] using hleast

/-- Concrete sharpness counterexample on `ℓ²(ℕ, ℝ)` showing that monotonicity of `lam` in
`HilbertBasis.kyFan_sum_le_spectralEnergy` cannot be omitted: for `lam 0 = 2`, `lam n = 1`
(`n ≥ 1`), `ω = ![1]`, and `u = ![e₁]`, all other hypotheses hold while
`∑ i, ω i * lam i.1 = 2 > 1 = ∑ i, ω i * b.spectralEnergy lam (u i)`. -/
theorem kyFan_not_monotone_sharpness_witness :
    let b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
      HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
    let lam : ℕ → ℝ := fun n ↦ if n = 0 then 2 else 1
    let ω : Fin 1 → ℝ := fun _ ↦ 1
    let u : Fin 1 → lp (fun _ : ℕ ↦ ℝ) 2 := fun _ ↦ b 1
    (∀ n, 0 ≤ lam n) ∧
      ¬ Monotone lam ∧
      Antitone ω ∧
      (∀ i, 0 ≤ ω i) ∧
      Orthonormal ℝ u ∧
      (∀ i, b.HasFiniteSpectralEnergy lam (u i)) ∧
      ¬ (∑ i : Fin 1, ω i * lam i.val ≤ ∑ i : Fin 1, ω i * b.spectralEnergy lam (u i)) := by
  intro b lam ω u
  refine ⟨fun n ↦ ?_, fun hmono ↦ ?_, antitone_const, fun _ ↦ zero_le_one, ?_, ?_, ?_⟩
  · dsimp only [lam]
    split_ifs <;> norm_num
  · have h01 := hmono (show (0 : ℕ) ≤ 1 by decide)
    norm_num [lam] at h01
  · exact b.orthonormal.comp (fun _ : Fin 1 ↦ 1) (fun a b _ ↦ Subsingleton.elim a b)
  · intro i
    exact b.hasFiniteSpectralEnergy_basis lam 1
  · simp [u, b.spectralEnergy_basis, lam, ω]

end Witnesses

end HilbertBasis
