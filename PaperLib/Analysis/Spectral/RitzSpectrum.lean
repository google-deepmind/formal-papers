/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum
public import TauCeti.Analysis.Normed.Operator.Coercive

import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer.MinMax
import TauCeti.Analysis.InnerProductSpace.Variational.Rayleigh

/-!
# Canonical Variational Spectrum and Finite-Dimensional Ritz Discretization

Monotone variational spectral decomposition and finite-dimensional Rayleigh--Ritz discretization
for symmetric coercive continuous bilinear forms `M` on a real Hilbert space `V` relative to a
compact operator `J : V →L[ℝ] X`.

* **Canonical monotone variational spectrum**: extracts `IsCoercive.variationalBasis`,
  `IsCoercive.variationalEigval`, and `IsCoercive.variationalEigenvec` from
  `IsCoercive.exists_hilbertBasis_nat_monotone`, establishes Rayleigh quotient
  minimization (`IsCoercive.variationalEigval_zero_eq_sInf`), finite-span upper and orthogonal
  lower bounds, spectral completeness (`IsCoercive.exists_variationalEigval_eq_of_forall_apply_eq`),
  and form monotonicity (`IsCoercive.variationalEigval_le_of_apply_self_le`).
* **Finite-dimensional Ritz discretization & matrix pencil equivalence**: equips `V` with the
  `M`-inner product via `InnerProductSpace.ofCore` to extract positive monotone Ritz eigenvalues
  `IsCoercive.ritzEigval` and `J`-orthonormal Ritz eigenvectors `IsCoercive.ritzEigvec`, proves the
  corresponding Ritz span bounds, and establishes positive definiteness and equivalence with the
  generalized matrix eigenvalue problem `G *ᵥ x = μ • (L *ᵥ x)` (`IsCoercive.ritzStiffnessMatrix`,
  `IsCoercive.ritzMassMatrix`).

## Main declarations

* `IsCoercive.variationalBasis`, `IsCoercive.variationalEigval`,
  `IsCoercive.variationalEigenvec`, `IsCoercive.variationalEigval_zero_eq_sInf`,
  `IsCoercive.variationalEigval_zero_eq_inv_norm`,
  `IsCoercive.apply_self_le_variationalEigval_mul_sq`,
  `IsCoercive.variationalEigval_mul_sq_le_apply_self`,
  `IsCoercive.exists_variationalEigval_eq_of_forall_apply_eq`,
  `IsCoercive.variationalEigval_le_of_apply_self_le`.
* `IsCoercive.exists_ritzBasis_of_core`, `IsCoercive.ritzEigval`, `IsCoercive.ritzEigvec`,
  `IsCoercive.ritzEigval_pos`, `IsCoercive.ritzEigval_monotone`, `IsCoercive.inner_ritzEigvec`,
  `IsCoercive.ritzEigvec_apply_eq`, `IsCoercive.apply_self_le_ritzEigval_mul_sq`,
  `IsCoercive.ritzEigval_mul_sq_le_apply_self`, `IsCoercive.ritzStiffnessMatrix`,
  `IsCoercive.ritzMassMatrix`, `IsCoercive.posDef_ritzStiffnessMatrix`,
  `IsCoercive.posDef_ritzMassMatrix`,
  `IsCoercive.forall_apply_eq_iff_ritzStiffnessMatrix_mulVec`.

## References

* X. Liu, *A framework of verified eigenvalue bounds for self-adjoint differential operators*,
  Appl. Math. Comput. 267 (2015), 341–355.
* H. F. Weinberger, *Variational Methods for Eigenvalue Approximation*, SIAM, 1974.
* Kouta Sekine, Kazuaki Tanaka, Shin'ichi Oishi, *Inverse norm estimation of perturbed Laplace
  operators and corresponding eigenvalue problems*, arXiv:1910.02200 (2019) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Module Topology
open scoped InnerProductSpace Matrix

namespace IsCoercive

private lemma exists_mem_span_ne_zero_forall_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {k : ℕ} (f : Fin (k + 1) → V) (hf : LinearIndependent ℝ f) (g : Fin k → V →ₗ[ℝ] ℝ) :
    ∃ w ∈ Submodule.span ℝ (Set.range f), w ≠ 0 ∧ ∀ j : Fin k, g j w = 0 := by
  let W : Submodule ℝ V := Submodule.span ℝ (Set.range f)
  have hWdim : Module.finrank ℝ W = k + 1 := by rw [finrank_span_eq_card hf, Fintype.card_fin]
  have : FiniteDimensional ℝ W := Module.finite_of_finrank_pos (by omega)
  let F : W →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun w j ↦ g j w.val
      map_add' := fun w₁ w₂ ↦ by ext j; simp [map_add]
      map_smul' := fun r w ↦ by ext j; simp [map_smul] }
  have hlt : Module.finrank ℝ (Fin k → ℝ) < Module.finrank ℝ W := by
    rw [Module.finrank_fin_fun, hWdim]; exact Nat.lt_succ_self k
  obtain ⟨w, hwker, hwne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := F) hlt)
  refine ⟨w.val, w.property, fun h ↦ hwne (Subtype.ext h), fun j ↦ ?_⟩
  exact congrFun (LinearMap.mem_ker.mp hwker) j

/-! ### 1. Canonical Monotone Variational Spectrum -/

section VariationalSpectrum

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] {M : V →L[ℝ] V →L[ℝ] ℝ}
  (hM : IsCoercive M) (hsymm : ∀ u v : V, M u v = M v u) (J : V →L[ℝ] X)
  (hJ : IsCompactOperator J) (hdense : DenseRange J) (hinf : ¬ FiniteDimensional ℝ X)

/-- Canonical `ℕ`-indexed orthonormal eigenbasis in `X` associated with `M` and `J`. -/
def variationalBasis : HilbertBasis ℕ ℝ X :=
  Classical.choose (hM.exists_hilbertBasis_nat_monotone hJ hdense hsymm hinf)

theorem variationalBasis_def :
    hM.variationalBasis hsymm J hJ hdense hinf = Classical.choose
      (hM.exists_hilbertBasis_nat_monotone hJ hdense hsymm hinf) := rfl

/-- Canonical nondecreasing sequence of variational eigenvalues `0 < λ₀ ≤ λ₁ ≤ ⋯ → ∞`. -/
def variationalEigval : ℕ → ℝ :=
  Classical.choose (Classical.choose_spec
    (hM.exists_hilbertBasis_nat_monotone hJ hdense hsymm hinf))

theorem variationalEigval_def :
    hM.variationalEigval hsymm J hJ hdense hinf = Classical.choose (Classical.choose_spec
      (hM.exists_hilbertBasis_nat_monotone hJ hdense hsymm hinf)) := rfl

/-- Canonical variational eigenfunctions in `V` corresponding to `IsCoercive.variationalEigval`. -/
def variationalEigenvec : ℕ → V :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    (hM.exists_hilbertBasis_nat_monotone hJ hdense hsymm hinf)))

theorem variationalEigenvec_def :
    hM.variationalEigenvec hsymm J hJ hdense hinf =
      Classical.choose (Classical.choose_spec (Classical.choose_spec
        (hM.exists_hilbertBasis_nat_monotone hJ hdense hsymm hinf))) := rfl

private lemma variational_spec :
    Monotone (hM.variationalEigval hsymm J hJ hdense hinf) ∧
    Tendsto (hM.variationalEigval hsymm J hJ hdense hinf) atTop atTop ∧
    (∀ n, 0 < hM.variationalEigval hsymm J hJ hdense hinf n) ∧
    (∀ n, J (hM.variationalEigenvec hsymm J hJ hdense hinf n) =
      hM.variationalBasis hsymm J hJ hdense hinf n) ∧
    (∀ (n : ℕ) (v : V), M (hM.variationalEigenvec hsymm J hJ hdense hinf n) v =
      hM.variationalEigval hsymm J hJ hdense hinf n *
        ⟪J (hM.variationalEigenvec hsymm J hJ hdense hinf n), J v⟫_ℝ) ∧
    (∀ κ' : ℝ, (∃ w : V, w ≠ 0 ∧ ∀ v : V, M w v = κ' * ⟪J w, J v⟫_ℝ) ↔
      ∃ n : ℕ, hM.variationalEigval hsymm J hJ hdense hinf n = κ') ∧
    ∀ x : X, HasSum (fun n ↦ (hM.variationalEigval hsymm J hJ hdense hinf n)⁻¹ •
        (hM.variationalBasis hsymm J hJ hdense hinf).repr x n •
          hM.variationalBasis hsymm J hJ hdense hinf n) (hM.formSolutionOperator J x) :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (hM.exists_hilbertBasis_nat_monotone hJ hdense hsymm hinf)))

/-- Every canonical variational eigenvalue is strictly positive. -/
theorem variationalEigval_pos (n : ℕ) :
    0 < hM.variationalEigval hsymm J hJ hdense hinf n :=
  (variational_spec hM hsymm J hJ hdense hinf).2.2.1 n

/-- The canonical variational eigenvalue sequence is nondecreasing. -/
theorem variationalEigval_monotone :
    Monotone (hM.variationalEigval hsymm J hJ hdense hinf) :=
  (variational_spec hM hsymm J hJ hdense hinf).1

/-- The canonical variational eigenvalue sequence diverges to `+∞`. -/
theorem variationalEigval_tendsto_atTop :
    Tendsto (hM.variationalEigval hsymm J hJ hdense hinf) atTop atTop :=
  (variational_spec hM hsymm J hJ hdense hinf).2.1

/-- Each canonical variational eigenfunction maps under `J` to the corresponding basis vector. -/
@[simp, grind =]
theorem map_variationalEigenvec (n : ℕ) :
    J (hM.variationalEigenvec hsymm J hJ hdense hinf n) =
      hM.variationalBasis hsymm J hJ hdense hinf n :=
  (variational_spec hM hsymm J hJ hdense hinf).2.2.2.1 n

/-- Variational eigenvalue equation satisfied by every canonical eigenpair. -/
theorem variationalEigenvec_apply_eq (n : ℕ) (v : V) :
    M (hM.variationalEigenvec hsymm J hJ hdense hinf n) v =
      hM.variationalEigval hsymm J hJ hdense hinf n *
        ⟪J (hM.variationalEigenvec hsymm J hJ hdense hinf n), J v⟫_ℝ :=
  (variational_spec hM hsymm J hJ hdense hinf).2.2.2.2.1 n v

/-- Eigenfunction expansion of the Lax--Milgram solution operator in the canonical basis. -/
theorem hasSum_variationalBasis_formSolutionOperator (x : X) :
    HasSum (fun n ↦ (hM.variationalEigval hsymm J hJ hdense hinf n)⁻¹ •
        (hM.variationalBasis hsymm J hJ hdense hinf).repr x n •
          hM.variationalBasis hsymm J hJ hdense hinf n) (hM.formSolutionOperator J x) :=
  (variational_spec hM hsymm J hJ hdense hinf).2.2.2.2.2.2 x

/-- Every canonical variational eigenfunction is nonzero. -/
theorem variationalEigenvec_ne_zero (n : ℕ) :
    hM.variationalEigenvec hsymm J hJ hdense hinf n ≠ 0 := by
  intro hzero
  have h1 := congrArg J hzero
  rw [map_zero, map_variationalEigenvec] at h1
  exact (hM.variationalBasis hsymm J hJ hdense hinf).orthonormal.ne_zero n h1

/-- The canonical variational eigenfunctions are linearly independent in `V`. -/
theorem linearIndependent_variationalEigenvec :
    LinearIndependent ℝ (hM.variationalEigenvec hsymm J hJ hdense hinf) := by
  have horth := (hM.variationalBasis hsymm J hJ hdense hinf).orthonormal.linearIndependent
  have hcomp : J.toLinearMap ∘ hM.variationalEigenvec hsymm J hJ hdense hinf =
      hM.variationalBasis hsymm J hJ hdense hinf := by ext n; simp
  rw [← hcomp] at horth
  exact LinearIndependent.of_comp J.toLinearMap horth

/-- Diagonal evaluation of `hM.formSolutionOperator J` on canonical basis vectors. -/
theorem formSolutionOperator_variationalBasis (n : ℕ) :
    hM.formSolutionOperator J (hM.variationalBasis hsymm J hJ hdense hinf n) =
      (hM.variationalEigval hsymm J hJ hdense hinf n)⁻¹ •
        hM.variationalBasis hsymm J hJ hdense hinf n := by
  classical
  let b := hM.variationalBasis hsymm J hJ hdense hinf
  let eigval := hM.variationalEigval hsymm J hJ hdense hinf
  refine (hM.hasSum_variationalBasis_formSolutionOperator hsymm J hJ hdense hinf (b n)).unique ?_
  convert hasSum_single (f := fun m ↦ (eigval m)⁻¹ • b.repr (b n) m • b m) n
    (fun m hm ↦ by simp [b.repr_self, hm]) using 1
  simp [b.repr_self, b, eigval]

/-- **Upper bound on the finite eigenfunction span**: for any `v` in the span of the first `i + 1`
variational eigenfunctions, `M v v ≤ eigval i * ‖J v‖ ^ 2`. -/
theorem apply_self_le_variationalEigval_mul_sq {i : ℕ} {v : V}
    (hv : v ∈ Submodule.span ℝ (hM.variationalEigenvec hsymm J hJ hdense hinf '' Set.Iic i)) :
    M v v ≤ hM.variationalEigval hsymm J hJ hdense hinf i * ‖J v‖ ^ 2 := by
  classical
  let b := hM.variationalBasis hsymm J hJ hdense hinf
  let eigval := hM.variationalEigval hsymm J hJ hdense hinf
  let eigvec := hM.variationalEigenvec hsymm J hJ hdense hinf
  have himg : eigvec '' Set.Iic i = Set.range (fun k : Fin (i + 1) ↦ eigvec k.val) := by
    ext x
    exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨⟨k, Nat.lt_succ_of_le hk⟩, h⟩,
      fun ⟨k, h⟩ ↦ ⟨k.val, Nat.le_of_lt_succ k.isLt, h⟩⟩
  rw [himg] at hv
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
  have hMpair : ∀ k l : Fin (i + 1),
      M (eigvec k.val) (eigvec l.val) = if k = l then eigval k.val else 0 := fun k l ↦ by
    rw [hM.variationalEigenvec_apply_eq hsymm J hJ hdense hinf k.val (eigvec l.val),
      map_variationalEigenvec, map_variationalEigenvec,
      orthonormal_iff_ite.mp b.orthonormal k.val l.val]
    by_cases hkl : k = l
    · subst hkl; simp [eigval]
    · simp [hkl, Fin.val_ne_of_ne hkl]
  have hMsum : M (∑ k : Fin (i + 1), c k • eigvec k.val) (∑ l : Fin (i + 1), c l • eigvec l.val) =
      ∑ k : Fin (i + 1), c k ^ 2 * eigval k.val := by
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [show (∑ l, c l * ∑ k, c k * M (eigvec k.val) (eigvec l.val)) =
        ∑ k, ∑ l, c l * (c k * M (eigvec k.val) (eigvec l.val)) by
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hrow : ∀ l : Fin (i + 1), c l * (c k * M (eigvec k.val) (eigvec l.val)) =
        if l = k then c k ^ 2 * eigval k.val else 0 := fun l ↦ by
      rw [hMpair k l]
      by_cases hlk : l = k
      · subst hlk; simp [sq]; ring
      · simp [hlk, Ne.symm hlk]
    rw [Finset.sum_congr rfl fun l _ ↦ hrow l]; simp
  have hJsum : ‖J (∑ k : Fin (i + 1), c k • eigvec k.val)‖ ^ 2 = ∑ k : Fin (i + 1), c k ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, map_sum]
    simp only [map_smul, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hrow : ∀ l : Fin (i + 1), c k * (c l * ⟪J (eigvec l.val), J (eigvec k.val)⟫_ℝ) =
        if l = k then c k ^ 2 else 0 := fun l ↦ by
      rw [map_variationalEigenvec, map_variationalEigenvec,
        orthonormal_iff_ite.mp b.orthonormal l.val k.val]
      by_cases hlk : l = k
      · subst hlk; simp [sq]
      · simp [hlk, Fin.val_ne_of_ne hlk]
    rw [Finset.mul_sum, Finset.sum_congr rfl fun l _ ↦ hrow l]; simp
  rw [hMsum, hJsum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [mul_comm (eigval i)]
  exact mul_le_mul_of_nonneg_left
    (hM.variationalEigval_monotone hsymm J hJ hdense hinf (Nat.le_of_lt_succ k.isLt)) (sq_nonneg _)

/-- **Lower bound on the orthogonal complement of the first `i` modes**: if `⟪basis k, J v⟫_ℝ = 0`
for all `k < i`, then `eigval i * ‖J v‖ ^ 2 ≤ M v v`. -/
theorem variationalEigval_mul_sq_le_apply_self {i : ℕ} {v : V}
    (horth : ∀ k < i, ⟪hM.variationalBasis hsymm J hJ hdense hinf k, J v⟫_ℝ = 0) :
    hM.variationalEigval hsymm J hJ hdense hinf i * ‖J v‖ ^ 2 ≤ M v v := by
  let b := hM.variationalBasis hsymm J hJ hdense hinf
  let eigval := hM.variationalEigval hsymm J hJ hdense hinf
  rcases eq_or_ne (J v) 0 with hJv0 | hJvne
  · rw [hJv0, norm_zero, sq, mul_zero, mul_zero]; exact hM.apply_self_nonneg v
  · let w : V := hM.formSolutionMap J (J v)
    have hwv : M w v = ‖J v‖ ^ 2 := by
      rw [show w = hM.formSolutionMap J (J v) from rfl, apply_formSolutionMap,
        real_inner_self_eq_norm_sq]
    have hS : HasSum (fun n ↦ (eigval n)⁻¹ * ⟪b n, J v⟫_ℝ ^ 2) (M w w) := by
      rw [show M w w = ⟪J v, hM.formSolutionOperator J (J v)⟫_ℝ by
        rw [show w = hM.formSolutionMap J (J v) from rfl, apply_formSolutionMap,
          formSolutionOperator_apply]]
      have hsum :=
        (hM.hasSum_variationalBasis_formSolutionOperator hsymm J hJ hdense hinf (J v)).mapL
          (innerSL ℝ (J v))
      refine hsum.congr_fun fun n ↦ ?_
      rw [innerSL_apply_apply, inner_smul_right, inner_smul_right, b.repr_apply_apply,
        real_inner_comm (J v) (b n)]
      ring
    have hnorm : HasSum (fun n ↦ (eigval i)⁻¹ * ⟪b n, J v⟫_ℝ ^ 2) ((eigval i)⁻¹ * ‖J v‖ ^ 2) := by
      have hp := (b.hasSum_inner_mul_inner (J v) (J v)).mul_left (eigval i)⁻¹
      rw [real_inner_self_eq_norm_sq] at hp
      exact hp.congr_fun fun n ↦ by rw [real_inner_comm (J v) (b n), sq]
    have hww : M w w ≤ (eigval i)⁻¹ * ‖J v‖ ^ 2 := by
      refine hasSum_le (fun n ↦ ?_) hS hnorm
      rcases lt_or_ge n i with hlt | hge
      · rw [show ⟪b n, J v⟫_ℝ = 0 from horth n hlt]; simp
      · exact mul_le_mul_of_nonneg_right
          (inv_anti₀ (hM.variationalEigval_pos hsymm J hJ hdense hinf i)
            (hM.variationalEigval_monotone hsymm J hJ hdense hinf hge)) (sq_nonneg _)
    have hcs : M w v ^ 2 ≤ M w w * M v v :=
      M.toBilinForm.apply_sq_le_of_symm hM.apply_self_nonneg ⟨hsymm⟩ w v
    rw [hwv] at hcs
    have hstep : ‖J v‖ ^ 2 ≤ (eigval i)⁻¹ * M v v := by
      refine le_of_mul_le_mul_left ?_ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hJvne))
      calc ‖J v‖ ^ 2 * ‖J v‖ ^ 2 = (‖J v‖ ^ 2) ^ 2 := by ring
        _ ≤ M w w * M v v := hcs
        _ ≤ ((eigval i)⁻¹ * ‖J v‖ ^ 2) * M v v :=
            mul_le_mul_of_nonneg_right hww (hM.apply_self_nonneg v)
        _ = ‖J v‖ ^ 2 * ((eigval i)⁻¹ * M v v) := by ring
    exact (le_inv_mul_iff₀ (hM.variationalEigval_pos hsymm J hJ hdense hinf i)).mp hstep

/-- Every variational eigenvalue `κ` with nonzero eigenfunction `u` appears in the canonical
sequence `variationalEigval`, and is at least `variationalEigval ... 0`. -/
theorem exists_variationalEigval_eq_of_forall_apply_eq {κ : ℝ} {u : V} (hu : u ≠ 0)
    (heq : ∀ v : V, M u v = κ * ⟪J u, J v⟫_ℝ) :
    (∃ n : ℕ, κ = hM.variationalEigval hsymm J hJ hdense hinf n) ∧
      hM.variationalEigval hsymm J hJ hdense hinf 0 ≤ κ := by
  let b := hM.variationalBasis hsymm J hJ hdense hinf
  let eigval := hM.variationalEigval hsymm J hJ hdense hinf
  have hκpos : 0 < κ := hM.pos_of_forall_apply_eq_smul_inner J hu heq
  have hJu : J u ≠ 0 := hM.apply_ne_zero_of_forall_apply_eq_smul_inner J hu heq
  have hSu : hM.formSolutionOperator J (J u) = κ⁻¹ • J u := by
    have hev := hM.hasEigenvector_formSolutionOperator J hu heq
    have hmem := Module.End.mem_eigenspace_iff.mp hev.1
    rw [ContinuousLinearMap.coe_coe, map_smul, smul_comm κ⁻¹ κ (J u)] at hmem
    exact smul_right_injective X hκpos.ne' hmem
  obtain ⟨n, hn⟩ : ∃ n : ℕ, b.repr (J u) n ≠ 0 := by
    by_contra! hzero
    exact hJu (b.repr.map_eq_zero_iff.mp (by ext n; exact hzero n))
  have hsymS := hM.isSymmetric_formSolutionOperator J hsymm
  have h1 : ⟪b n, hM.formSolutionOperator J (J u)⟫_ℝ = κ⁻¹ * b.repr (J u) n := by
    rw [hSu, inner_smul_right, b.repr_apply_apply]
  have h2 : ⟪b n, hM.formSolutionOperator J (J u)⟫_ℝ = (eigval n)⁻¹ * b.repr (J u) n := by
    rw [← ContinuousLinearMap.coe_coe, ← hsymS (b n) (J u), ContinuousLinearMap.coe_coe,
      hM.formSolutionOperator_variationalBasis hsymm J hJ hdense hinf n, inner_smul_left,
      RCLike.conj_to_real, b.repr_apply_apply]
  have hκeq : κ = eigval n := inv_inj.mp (mul_right_cancel₀ hn (h1.symm.trans h2))
  exact ⟨⟨n, hκeq⟩, hκeq ▸ hM.variationalEigval_monotone hsymm J hJ hdense hinf (Nat.zero_le n)⟩

/-- The lowest canonical variational eigenvalue equals the reciprocal operator norm of the
Lax--Milgram solution operator. -/
theorem variationalEigval_zero_eq_inv_norm :
    hM.variationalEigval hsymm J hJ hdense hinf 0 = ‖hM.formSolutionOperator J‖⁻¹ := by
  have hJ0 : J (hM.variationalEigenvec hsymm J hJ hdense hinf 0) ≠ 0 := by
    rw [map_variationalEigenvec]
    exact (hM.variationalBasis hsymm J hJ hdense hinf).orthonormal.ne_zero 0
  have hJne : J ≠ 0 := fun h0 ↦ hJ0 (by
    simpa using DFunLike.congr_fun h0 (hM.variationalEigenvec hsymm J hJ hdense hinf 0))
  obtain ⟨u, hu, heq⟩ := hM.exists_ne_zero_forall_apply_eq_inv_norm_smul_inner hJ hsymm hJne
  have hle1 := (hM.exists_variationalEigval_eq_of_forall_apply_eq hsymm J hJ hdense hinf hu heq).2
  have hle2 := (hM.isLeast_rayleighQuotient hJ hsymm hJne).2
    ⟨hM.variationalEigenvec hsymm J hJ hdense hinf 0, hJ0, rfl⟩
  rw [hM.variationalEigenvec_apply_eq hsymm J hJ hdense hinf 0, real_inner_self_eq_norm_sq,
    mul_div_assoc, div_self (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hJ0)).ne', mul_one] at hle2
  exact le_antisymm hle1 hle2

/-- The lowest canonical variational eigenvalue is the infimum of the Rayleigh quotient
`M u u / ‖J u‖ ^ 2` over `{u : V | J u ≠ 0}`. -/
theorem variationalEigval_zero_eq_sInf_apply_ne_zero :
    hM.variationalEigval hsymm J hJ hdense hinf 0 =
      sInf ((fun u : V ↦ M u u / ‖J u‖ ^ 2) '' {u : V | J u ≠ 0}) := by
  have hJ0 : J (hM.variationalEigenvec hsymm J hJ hdense hinf 0) ≠ 0 := by
    rw [map_variationalEigenvec]
    exact (hM.variationalBasis hsymm J hJ hdense hinf).orthonormal.ne_zero 0
  have hJne : J ≠ 0 := fun h0 ↦ hJ0 (by
    simpa using DFunLike.congr_fun h0 (hM.variationalEigenvec hsymm J hJ hdense hinf 0))
  have hleast := hM.isLeast_rayleighQuotient hJ hsymm hJne
  have hset : {r : ℝ | ∃ v : V, J v ≠ 0 ∧ M v v / ‖J v‖ ^ 2 = r} =
      (fun u : V ↦ M u u / ‖J u‖ ^ 2) '' {u : V | J u ≠ 0} := by ext r; simp [Set.mem_image]
  rw [hset] at hleast
  rw [hM.variationalEigval_zero_eq_inv_norm hsymm J hJ hdense hinf, hleast.csInf_eq]

/-- **Rayleigh quotient characterization of `λ₀`**: when `J` is injective, the lowest canonical
variational eigenvalue equals `sInf ((fun u : V ↦ M u u / ‖J u‖ ^ 2) '' {u : V | u ≠ 0})`. -/
theorem variationalEigval_zero_eq_sInf (hJinj : Function.Injective J) :
    hM.variationalEigval hsymm J hJ hdense hinf 0 =
      sInf ((fun u : V ↦ M u u / ‖J u‖ ^ 2) '' {u : V | u ≠ 0}) := by
  rw [hM.variationalEigval_zero_eq_sInf_apply_ne_zero hsymm J hJ hdense hinf]
  congr 2; ext u; simp [hJinj.ne_iff' (map_zero J)]

end VariationalSpectrum

section FormComparison

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- **Form monotonicity comparison**: if `M₁ u u ≤ M₂ u u` for all `u : V`, then the `k`-th
variational eigenvalue of `M₁` is at most that of `M₂` for every `k : ℕ`. -/
theorem variationalEigval_le_of_apply_self_le {M₁ M₂ : V →L[ℝ] V →L[ℝ] ℝ}
    (hM₁ : IsCoercive M₁) (hsymm₁ : ∀ u v : V, M₁ u v = M₁ v u)
    (hM₂ : IsCoercive M₂) (hsymm₂ : ∀ u v : V, M₂ u v = M₂ v u)
    (J : V →L[ℝ] X) (hJ : IsCompactOperator J) (hdense : DenseRange J)
    (hinf : ¬ FiniteDimensional ℝ X) (hle : ∀ u : V, M₁ u u ≤ M₂ u u) (k : ℕ) :
    hM₁.variationalEigval hsymm₁ J hJ hdense hinf k ≤
      hM₂.variationalEigval hsymm₂ J hJ hdense hinf k := by
  let b₁ := hM₁.variationalBasis hsymm₁ J hJ hdense hinf
  let e₂ := hM₂.variationalEigenvec hsymm₂ J hJ hdense hinf
  let f : Fin (k + 1) → V := fun j ↦ e₂ j.val
  have hlin : LinearIndependent ℝ f :=
    (hM₂.linearIndependent_variationalEigenvec hsymm₂ J hJ hdense hinf).comp _ Fin.val_injective
  let g : Fin k → V →ₗ[ℝ] ℝ := fun j ↦ (innerSL ℝ (b₁ j.val)).toLinearMap ∘ₗ J.toLinearMap
  obtain ⟨w, hwmem, hwne, hwker⟩ := exists_mem_span_ne_zero_forall_eq_zero f hlin g
  have hJne : J w ≠ 0 := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hwmem
    intro hJ0
    have hsum0 : ∑ j : Fin (k + 1), c j •
        hM₂.variationalBasis hsymm₂ J hJ hdense hinf j.val = 0 := by
      have hj : ∀ j : Fin (k + 1), J (f j) = hM₂.variationalBasis hsymm₂ J hJ hdense hinf j.val :=
        fun j ↦ hM₂.map_variationalEigenvec hsymm₂ J hJ hdense hinf j.val
      rw [← hc, map_sum] at hJ0
      simpa [map_smul, hj] using hJ0
    have hlin₂ : LinearIndependent ℝ
        (fun j : Fin (k + 1) ↦ hM₂.variationalBasis hsymm₂ J hJ hdense hinf j.val) :=
      (hM₂.variationalBasis hsymm₂ J hJ hdense hinf).orthonormal.linearIndependent.comp
        Fin.val Fin.val_injective
    have hc0 := Fintype.linearIndependent_iff.mp hlin₂ c hsum0
    apply hwne; rw [← hc]; simp [hc0]
  have hwIic : w ∈ Submodule.span ℝ (e₂ '' Set.Iic k) :=
    Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨j.val, Nat.le_of_lt_succ j.isLt, rfl⟩) hwmem
  have hlow := hM₁.variationalEigval_mul_sq_le_apply_self hsymm₁ J hJ hdense hinf
    (fun j hj ↦ by simpa [g] using hwker ⟨j, hj⟩)
  have hup := hM₂.apply_self_le_variationalEigval_mul_sq hsymm₂ J hJ hdense hinf hwIic
  exact le_of_mul_le_mul_right (hlow.trans ((hle w).trans hup))
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hJne))

/-- Form monotonicity comparison for the principal variational eigenvalue `k = 0`. -/
theorem variationalEigval_zero_le_of_apply_self_le {M₁ M₂ : V →L[ℝ] V →L[ℝ] ℝ}
    (hM₁ : IsCoercive M₁) (hsymm₁ : ∀ u v : V, M₁ u v = M₁ v u)
    (hM₂ : IsCoercive M₂) (hsymm₂ : ∀ u v : V, M₂ u v = M₂ v u)
    (J : V →L[ℝ] X) (hJ : IsCompactOperator J) (hdense : DenseRange J)
    (hinf : ¬ FiniteDimensional ℝ X) (hle : ∀ u : V, M₁ u u ≤ M₂ u u) :
    hM₁.variationalEigval hsymm₁ J hJ hdense hinf 0 ≤
      hM₂.variationalEigval hsymm₂ J hJ hdense hinf 0 :=
  variationalEigval_le_of_apply_self_le hM₁ hsymm₁ hM₂ hsymm₂ J hJ hdense hinf hle 0

end FormComparison

/-! ### 2. Finite-Dimensional Ritz Discretization and Matrix Pencil Equivalence -/

section CoreRitzHelper

variable {V X : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Equip `V` with the `M`-inner product via `InnerProductSpace.ofCore` and extract the finite
Ritz spectral decomposition on `V_h`. -/
theorem exists_ritzBasis_of_core (M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hsymm : ∀ u v : V, M u v = M v u) (hMpos : ∀ u : V, u ≠ 0 → 0 < M u u)
    (J : V →ₗ[ℝ] X) (hJinj : Function.Injective J) (V_h : Submodule ℝ V)
    [FiniteDimensional ℝ V_h] :
    ∃ (eigval : Fin (Module.finrank ℝ V_h) → ℝ)
      (eigvec : Fin (Module.finrank ℝ V_h) → V_h),
      (∀ k, 0 < eigval k) ∧ Monotone eigval ∧
      (∀ k l, ⟪J (eigvec k : V), J (eigvec l : V)⟫_ℝ = if k = l then 1 else 0) ∧
      (∀ (k : Fin (Module.finrank ℝ V_h)) (v : V_h),
        M (eigvec k : V) (v : V) = eigval k * ⟪J (eigvec k : V), J (v : V)⟫_ℝ) ∧
      (∀ (i : Fin (Module.finrank ℝ V_h)) {w : V},
        w ∈ Submodule.span ℝ ((fun k ↦ (eigvec k : V)) '' Set.Iic i) →
        M w w ≤ eigval i * ‖J w‖ ^ 2) ∧
      (∀ (i : Fin (Module.finrank ℝ V_h)) {w : V},
        w ∈ V_h → (∀ k : Fin (Module.finrank ℝ V_h), k < i → M (eigvec k : V) w = 0) →
        eigval i * ‖J w‖ ^ 2 ≤ M w w) := by
  classical
  let c : InnerProductSpace.Core ℝ V :=
    { inner := fun u v ↦ M u v
      conj_inner_symm := fun u v ↦ by simpa using hsymm v u
      re_inner_nonneg := fun u ↦ by
        rcases eq_or_ne u 0 with rfl | hu
        · simp
        · exact (hMpos u hu).le
      add_left := fun _ _ _ ↦ by simp
      smul_left := fun _ _ _ ↦ by simp
      definite := fun u hu ↦ by by_contra hne; exact (hMpos u hne).ne' hu }
  let : NormedAddCommGroup V := c.toNormedAddCommGroup
  let : InnerProductSpace ℝ V := InnerProductSpace.ofCore c.toCore
  have hMinner : ∀ u v : V_h, ⟪u, v⟫_ℝ = M (u : V) (v : V) := fun _ _ ↦ rfl
  let b0 := stdOrthonormalBasis ℝ V_h
  let T : V_h →ₗ[ℝ] V_h :=
    { toFun := fun u ↦ ∑ k : Fin (Module.finrank ℝ V_h), ⟪J (u : V), J (b0 k : V)⟫_ℝ • b0 k
      map_add' := fun u v ↦ by
        simp only [Submodule.coe_add, map_add, inner_add_left, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r u ↦ by
        simp only [Submodule.coe_smul, map_smul, inner_smul_left, RCLike.conj_to_real, smul_smul,
          Finset.smul_sum, RingHom.id_apply] }
  have hTinner : ∀ u v : V_h, ⟪T u, v⟫_ℝ = ⟪J (u : V), J (v : V)⟫_ℝ := fun u v ↦ by
    calc ⟪T u, v⟫_ℝ = ∑ k, ⟪J (u : V), J (b0 k : V)⟫_ℝ * ⟪b0 k, v⟫_ℝ := by
          simp [T, sum_inner, inner_smul_left]
      _ = ⟪J (u : V), J (∑ k, ⟪b0 k, v⟫_ℝ • (b0 k : V))⟫_ℝ := by
          simp only [map_sum, map_smul, inner_sum, inner_smul_right]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ⟪J (u : V), J (v : V)⟫_ℝ := by
          have hv : (∑ k, ⟪b0 k, v⟫_ℝ • (b0 k : V)) = (v : V) := by
            simpa using congrArg Subtype.val (b0.sum_repr' v)
          rw [hv]
  have hTsymm : T.IsSymmetric := fun u v ↦ by
    rw [hTinner, real_inner_comm (T v) u, hTinner, real_inner_comm]
  let μ := hTsymm.eigenvalues (rfl : Module.finrank ℝ V_h = Module.finrank ℝ V_h)
  let ψ := hTsymm.eigenvectorBasis (rfl : Module.finrank ℝ V_h = Module.finrank ℝ V_h)
  have hTψ : ∀ k, T (ψ k) = μ k • ψ k := fun k ↦ hTsymm.apply_eigenvectorBasis rfl k
  have hμpos : ∀ k, 0 < μ k := fun k ↦ by
    have hψne : (ψ k : V) ≠ 0 := fun h0 ↦ ψ.orthonormal.ne_zero k (Subtype.ext h0)
    have hJne : J (ψ k : V) ≠ 0 := fun h0 ↦ hψne (hJinj (h0.trans (map_zero J).symm))
    have heq : ‖J (ψ k : V)‖ ^ 2 = μ k := by
      rw [← real_inner_self_eq_norm_sq, ← hTinner (ψ k) (ψ k), hTψ k, inner_smul_left,
        orthonormal_iff_ite.mp ψ.orthonormal k k]; simp
    exact heq ▸ sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hJne)
  let eigval : Fin (Module.finrank ℝ V_h) → ℝ := fun k ↦ (μ k)⁻¹
  let eigvec : Fin (Module.finrank ℝ V_h) → V_h := fun k ↦ (Real.sqrt (μ k))⁻¹ • ψ k
  have hJorth : ∀ k l, ⟪J (eigvec k : V), J (eigvec l : V)⟫_ℝ = if k = l then 1 else 0 :=
    fun k l ↦ by
      calc ⟪J (eigvec k : V), J (eigvec l : V)⟫_ℝ
          = (Real.sqrt (μ k))⁻¹ * (Real.sqrt (μ l))⁻¹ * ⟪T (ψ k), ψ l⟫_ℝ := by
            rw [hTinner]; simp [eigvec, inner_smul_left, inner_smul_right]; ring
        _ = (Real.sqrt (μ k))⁻¹ * (Real.sqrt (μ l))⁻¹ * (μ k * ⟪ψ k, ψ l⟫_ℝ) := by
            rw [hTψ k, inner_smul_left, RCLike.conj_to_real]
        _ = if k = l then 1 else 0 := by
            rw [orthonormal_iff_ite.mp ψ.orthonormal k l]
            by_cases hkl : k = l
            · subst hkl
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, mul_assoc,
                ← mul_assoc (Real.sqrt (μ k))⁻¹, ← mul_inv, Real.mul_self_sqrt (hμpos k).le,
                inv_mul_cancel₀ (hμpos k).ne']
            · simp [hkl]
  have heq : ∀ (k : Fin (Module.finrank ℝ V_h)) (v : V_h),
      M (eigvec k : V) (v : V) = eigval k * ⟪J (eigvec k : V), J (v : V)⟫_ℝ := fun k v ↦ by
    calc M (eigvec k : V) (v : V)
        = (Real.sqrt (μ k))⁻¹ * ⟪ψ k, v⟫_ℝ := by rw [← hMinner]; simp [eigvec, inner_smul_left]
      _ = (Real.sqrt (μ k))⁻¹ * (μ k)⁻¹ * ⟪μ k • ψ k, v⟫_ℝ := by
          rw [inner_smul_left, RCLike.conj_to_real]; field_simp [(hμpos k).ne']
      _ = (μ k)⁻¹ * ((Real.sqrt (μ k))⁻¹ * ⟪T (ψ k), v⟫_ℝ) := by rw [← hTψ k]; ring
      _ = eigval k * ⟪J (eigvec k : V), J (v : V)⟫_ℝ := by
          rw [hTinner]; simp [eigvec, eigval, map_smul, inner_smul_left]
  have hMnorm : ∀ w : V_h, M (w : V) (w : V) = ∑ k, ψ.repr w k ^ 2 := fun w ↦ by
    rw [← hMinner, real_inner_self_eq_norm_sq, ← ψ.repr.norm_map, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hJnorm : ∀ w : V_h, ‖J (w : V)‖ ^ 2 = ∑ k, μ k * ψ.repr w k ^ 2 := fun w ↦ by
    rw [← real_inner_self_eq_norm_sq, ← hTinner]
    simpa [RCLike.ofReal_real_eq_id, Real.norm_eq_abs, sq_abs] using
      hTsymm.re_inner_apply_self_eq_sum_eigenvalues_mul_sq rfl w
  refine ⟨eigval, eigvec, fun k ↦ inv_pos.mpr (hμpos k),
    fun i j hij ↦ inv_anti₀ (hμpos j) (hTsymm.eigenvalues_antitone rfl hij), hJorth, heq, ?_, ?_⟩
  · intro i w hw
    have hwVh : w ∈ V_h :=
      Submodule.span_le.mpr (by rintro _ ⟨k, -, rfl⟩; exact (eigvec k).property) hw
    let w' : V_h := ⟨w, hwVh⟩
    have hcoeff : ∀ k : Fin (Module.finrank ℝ V_h), i < k → ψ.repr w' k = 0 := fun k hik ↦ by
      rw [ψ.repr_apply_apply, hMinner]
      suffices hspan : ∀ z ∈ Submodule.span ℝ ((fun k ↦ (eigvec k : V)) '' Set.Iic i),
          M (ψ k : V) z = 0 from hspan w hw
      intro z hz
      induction hz using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, hj, rfl⟩ := hy
        have h0 : ⟪ψ k, ψ j⟫_ℝ = 0 := by
          rw [orthonormal_iff_ite.mp ψ.orthonormal k j]
          simp [(ne_of_lt (lt_of_le_of_lt hj hik)).symm]
        rw [hMinner] at h0
        simp [eigvec, h0]
      | zero => simp
      | add a b _ _ ha hb => simp [ha, hb]
      | smul r a _ ha => simp [ha]
    rw [show M w w = M (w' : V) (w' : V) from rfl, hMnorm w',
      show ‖J w‖ ^ 2 = ‖J (w' : V)‖ ^ 2 from rfl, hJnorm w', Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hki : k ≤ i
    · have h1 : 1 ≤ eigval i * μ k := by
        rw [show eigval i = (μ i)⁻¹ from rfl, ← div_eq_inv_mul, one_le_div (hμpos i)]
        exact hTsymm.eigenvalues_antitone rfl hki
      calc ψ.repr w' k ^ 2 = 1 * ψ.repr w' k ^ 2 := (one_mul _).symm
        _ ≤ (eigval i * μ k) * ψ.repr w' k ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = eigval i * (μ k * ψ.repr w' k ^ 2) := by ring
    · simp [hcoeff k (lt_of_not_ge hki)]
  · intro i w hwVh horth
    let w' : V_h := ⟨w, hwVh⟩
    have hcoeff : ∀ k : Fin (Module.finrank ℝ V_h), k < i → ψ.repr w' k = 0 := fun k hki ↦ by
      rw [ψ.repr_apply_apply, hMinner]
      have hk0 : (Real.sqrt (μ k))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (hμpos k)).ne'
      have h0 := horth k hki
      simp only [eigvec, Submodule.coe_smul, map_smul, LinearMap.smul_apply, smul_eq_mul] at h0
      exact mul_left_cancel₀ hk0 (by simpa using h0)
    rw [show M w w = M (w' : V) (w' : V) from rfl, hMnorm w',
      show ‖J w‖ ^ 2 = ‖J (w' : V)‖ ^ 2 from rfl, hJnorm w', Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hki : k < i
    · simp [hcoeff k hki]
    · have h1 : eigval i * μ k ≤ 1 := by
        rw [show eigval i = (μ i)⁻¹ from rfl, ← div_eq_inv_mul, div_le_one (hμpos i)]
        exact hTsymm.eigenvalues_antitone rfl (le_of_not_gt hki)
      calc eigval i * (μ k * ψ.repr w' k ^ 2) = (eigval i * μ k) * ψ.repr w' k ^ 2 := by ring
        _ ≤ 1 * ψ.repr w' k ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = ψ.repr w' k ^ 2 := one_mul _

end CoreRitzHelper

section RitzDiscretization

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] {M : V →L[ℝ] V →L[ℝ] ℝ}
  (hM : IsCoercive M) (hsymm : ∀ u v : V, M u v = M v u) (J : V →L[ℝ] X)
  (hJinj : Function.Injective J) (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h]

/-- Finite-dimensional Ritz eigenvalues `ritzEigval : Fin (finrank ℝ V_h) → ℝ` sorted in
nondecreasing order. -/
def ritzEigval : Fin (Module.finrank ℝ V_h) → ℝ :=
  Classical.choose (exists_ritzBasis_of_core M.toBilinForm hsymm
    (fun _ hu ↦ hM.apply_self_pos hu) J.toLinearMap hJinj V_h)

theorem ritzEigval_def :
    hM.ritzEigval hsymm J hJinj V_h = Classical.choose (exists_ritzBasis_of_core
      M.toBilinForm hsymm (fun _ hu ↦ hM.apply_self_pos hu) J.toLinearMap hJinj V_h) := rfl

/-- Finite-dimensional `J`-orthonormal Ritz eigenvectors `ritzEigvec : Fin (finrank ℝ V_h) → V_h`.
-/
def ritzEigvec : Fin (Module.finrank ℝ V_h) → V_h :=
  Classical.choose (Classical.choose_spec (exists_ritzBasis_of_core M.toBilinForm hsymm
    (fun _ hu ↦ hM.apply_self_pos hu) J.toLinearMap hJinj V_h))

theorem ritzEigvec_def :
    hM.ritzEigvec hsymm J hJinj V_h = Classical.choose (Classical.choose_spec
      (exists_ritzBasis_of_core M.toBilinForm hsymm (fun _ hu ↦ hM.apply_self_pos hu)
        J.toLinearMap hJinj V_h)) := rfl

private lemma ritz_spec :
    (∀ k, 0 < hM.ritzEigval hsymm J hJinj V_h k) ∧
    Monotone (hM.ritzEigval hsymm J hJinj V_h) ∧
    (∀ k l, ⟪J (hM.ritzEigvec hsymm J hJinj V_h k : V),
        J (hM.ritzEigvec hsymm J hJinj V_h l : V)⟫_ℝ = if k = l then 1 else 0) ∧
    (∀ (k : Fin (Module.finrank ℝ V_h)) (v : V_h),
      M (hM.ritzEigvec hsymm J hJinj V_h k : V) (v : V) =
        hM.ritzEigval hsymm J hJinj V_h k *
          ⟪J (hM.ritzEigvec hsymm J hJinj V_h k : V), J (v : V)⟫_ℝ) ∧
    (∀ (i : Fin (Module.finrank ℝ V_h)) {w : V},
      w ∈ Submodule.span ℝ ((fun k ↦ (hM.ritzEigvec hsymm J hJinj V_h k : V)) '' Set.Iic i) →
      M w w ≤ hM.ritzEigval hsymm J hJinj V_h i * ‖J w‖ ^ 2) ∧
    (∀ (i : Fin (Module.finrank ℝ V_h)) {w : V}, w ∈ V_h →
      (∀ k : Fin (Module.finrank ℝ V_h), k < i →
        M (hM.ritzEigvec hsymm J hJinj V_h k : V) w = 0) →
      hM.ritzEigval hsymm J hJinj V_h i * ‖J w‖ ^ 2 ≤ M w w) :=
  Classical.choose_spec (Classical.choose_spec (exists_ritzBasis_of_core M.toBilinForm hsymm
    (fun _ hu ↦ hM.apply_self_pos hu) J.toLinearMap hJinj V_h))

/-- Every finite-dimensional Ritz eigenvalue is strictly positive. -/
theorem ritzEigval_pos (k : Fin (Module.finrank ℝ V_h)) :
    0 < hM.ritzEigval hsymm J hJinj V_h k :=
  (ritz_spec hM hsymm J hJinj V_h).1 k

/-- When `0 < finrank ℝ V_h`, the lowest Ritz eigenvalue `ritzEigval 0` is strictly positive. -/
theorem ritzEigval_zero_pos (hN : 0 < Module.finrank ℝ V_h) :
    0 < hM.ritzEigval hsymm J hJinj V_h ⟨0, hN⟩ :=
  hM.ritzEigval_pos hsymm J hJinj V_h ⟨0, hN⟩

/-- The finite-dimensional Ritz eigenvalues are sorted in nondecreasing order. -/
theorem ritzEigval_monotone : Monotone (hM.ritzEigval hsymm J hJinj V_h) :=
  (ritz_spec hM hsymm J hJinj V_h).2.1

/-- The Ritz eigenvectors are `J`-orthonormal in `X`. -/
@[simp, grind =]
theorem inner_ritzEigvec (k l : Fin (Module.finrank ℝ V_h)) :
    ⟪J (hM.ritzEigvec hsymm J hJinj V_h k : V),
      J (hM.ritzEigvec hsymm J hJinj V_h l : V)⟫_ℝ = if k = l then 1 else 0 :=
  (ritz_spec hM hsymm J hJinj V_h).2.2.1 k l

/-- Discrete generalized eigenvalue equation satisfied by every Ritz eigenpair on `V_h`. -/
theorem ritzEigvec_apply_eq (k : Fin (Module.finrank ℝ V_h)) (v : V_h) :
    M (hM.ritzEigvec hsymm J hJinj V_h k : V) (v : V) =
      hM.ritzEigval hsymm J hJinj V_h k *
        ⟪J (hM.ritzEigvec hsymm J hJinj V_h k : V), J (v : V)⟫_ℝ :=
  (ritz_spec hM hsymm J hJinj V_h).2.2.2.1 k v

/-- **Ritz span upper bound**: on `span {ritzEigvec k | k ≤ i}`, `M w w ≤ ritzEigval i * ‖J w‖ ^ 2`.
-/
theorem apply_self_le_ritzEigval_mul_sq (i : Fin (Module.finrank ℝ V_h)) {w : V}
    (hw : w ∈ Submodule.span ℝ ((fun k ↦ (hM.ritzEigvec hsymm J hJinj V_h k : V)) '' Set.Iic i)) :
    M w w ≤ hM.ritzEigval hsymm J hJinj V_h i * ‖J w‖ ^ 2 :=
  (ritz_spec hM hsymm J hJinj V_h).2.2.2.2.1 i hw

/-- **Ritz orthogonal-complement lower bound**: for `w ∈ V_h` `M`-orthogonal to the first `i`
Ritz eigenvectors, `ritzEigval i * ‖J w‖ ^ 2 ≤ M w w`. -/
theorem ritzEigval_mul_sq_le_apply_self (i : Fin (Module.finrank ℝ V_h)) {w : V} (hw : w ∈ V_h)
    (horth : ∀ k : Fin (Module.finrank ℝ V_h), k < i →
      M (hM.ritzEigvec hsymm J hJinj V_h k : V) w = 0) :
    hM.ritzEigval hsymm J hJinj V_h i * ‖J w‖ ^ 2 ≤ M w w :=
  (ritz_spec hM hsymm J hJinj V_h).2.2.2.2.2 i hw horth

/-- The ambient coercions of the Ritz eigenvectors are linearly independent in `V`. -/
theorem linearIndependent_ritzEigvec :
    LinearIndependent ℝ (fun k ↦ (hM.ritzEigvec hsymm J hJinj V_h k : V)) :=
  LinearIndependent.of_comp J.toLinearMap
    (orthonormal_iff_ite.mpr (hM.inner_ritzEigvec hsymm J hJinj V_h)).linearIndependent

end RitzDiscretization

/-! #### Matrix Generalized Eigenvalue Equivalence -/

section MatrixPencil

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] {M : V →L[ℝ] V →L[ℝ] ℝ}

/-- Stiffness matrix `G_{ij} = M (φ j) (φ i)` associated with a basis `φ` of `V_h`. -/
def ritzStiffnessMatrix (M : V →L[ℝ] V →L[ℝ] ℝ) {V_h : Submodule ℝ V} {N : ℕ}
    (φ : Module.Basis (Fin N) ℝ V_h) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ M (φ j : V) (φ i : V)

theorem ritzStiffnessMatrix_def (M : V →L[ℝ] V →L[ℝ] ℝ) {V_h : Submodule ℝ V} {N : ℕ}
    (φ : Module.Basis (Fin N) ℝ V_h) :
    ritzStiffnessMatrix M φ = Matrix.of fun i j ↦ M (φ j : V) (φ i : V) := rfl

@[simp, grind =]
theorem ritzStiffnessMatrix_apply (M : V →L[ℝ] V →L[ℝ] ℝ) {V_h : Submodule ℝ V} {N : ℕ}
    (φ : Module.Basis (Fin N) ℝ V_h) (i j : Fin N) :
    ritzStiffnessMatrix M φ i j = M (φ j : V) (φ i : V) := rfl

/-- Mass matrix `L_{ij} = ⟪J (φ j), J (φ i)⟫_X` associated with a basis `φ` of `V_h`. -/
def ritzMassMatrix (J : V →L[ℝ] X) {V_h : Submodule ℝ V} {N : ℕ}
    (φ : Module.Basis (Fin N) ℝ V_h) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ ⟪J (φ j : V), J (φ i : V)⟫_ℝ

theorem ritzMassMatrix_def (J : V →L[ℝ] X) {V_h : Submodule ℝ V} {N : ℕ}
    (φ : Module.Basis (Fin N) ℝ V_h) :
    ritzMassMatrix J φ = Matrix.of fun i j ↦ ⟪J (φ j : V), J (φ i : V)⟫_ℝ := rfl

@[simp, grind =]
theorem ritzMassMatrix_apply (J : V →L[ℝ] X) {V_h : Submodule ℝ V} {N : ℕ}
    (φ : Module.Basis (Fin N) ℝ V_h) (i j : Fin N) :
    ritzMassMatrix J φ i j = ⟪J (φ j : V), J (φ i : V)⟫_ℝ := rfl

/-- The Ritz stiffness matrix `G` is positive definite whenever `M` is symmetric and coercive. -/
theorem posDef_ritzStiffnessMatrix (hM : IsCoercive M) (hsymm : ∀ u v : V, M u v = M v u)
    {V_h : Submodule ℝ V} {N : ℕ} (φ : Module.Basis (Fin N) ℝ V_h) :
    (ritzStiffnessMatrix M φ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.IsHermitian.ext fun _ _ ↦ by simp [hsymm])
    fun x hx ↦ ?_
  let u : V_h := ∑ j, x j • φ j
  have hu : (u : V) ≠ 0 :=
    fun h0 ↦ hx (funext (Fintype.linearIndependent_iff.mp φ.linearIndependent x (Subtype.ext h0)))
  have hquad : star x ⬝ᵥ (ritzStiffnessMatrix M φ *ᵥ x) = M (u : V) (u : V) := by
    rw [show (u : V) = ∑ j, x j • (φ j : V) by simp [u]]
    simp only [star_trivial, dotProduct, Matrix.mulVec, ritzStiffnessMatrix_apply, map_sum,
      map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsymm (φ j : V) (φ i : V)]; ring
  rw [hquad]
  exact hM.apply_self_pos hu

/-- The Ritz mass matrix `L` is positive definite whenever `J` is injective. -/
theorem posDef_ritzMassMatrix (J : V →L[ℝ] X) (hJinj : Function.Injective J)
    {V_h : Submodule ℝ V} {N : ℕ} (φ : Module.Basis (Fin N) ℝ V_h) :
    (ritzMassMatrix J φ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.IsHermitian.ext fun _ _ ↦ by simp [real_inner_comm]) fun x hx ↦ ?_
  let u : V_h := ∑ j, x j • φ j
  have hu : (u : V) ≠ 0 :=
    fun h0 ↦ hx (funext (Fintype.linearIndependent_iff.mp φ.linearIndependent x (Subtype.ext h0)))
  have hJne : J (u : V) ≠ 0 := fun h0 ↦ hu (hJinj (h0.trans (map_zero J).symm))
  have hquad : star x ⬝ᵥ (ritzMassMatrix J φ *ᵥ x) = ‖J (u : V)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, show (u : V) = ∑ j, x j • (φ j : V) by simp [u]]
    simp only [star_trivial, dotProduct, Matrix.mulVec, ritzMassMatrix_apply, map_sum, map_smul,
      inner_sum, sum_inner, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hJne)

/-- Equivalence between the discrete variational generalized eigenvalue problem on `V_h` and the
matrix pencil equation `G *ᵥ x = μ • (L *ᵥ x)`. -/
theorem forall_apply_eq_iff_ritzStiffnessMatrix_mulVec (M : V →L[ℝ] V →L[ℝ] ℝ) (J : V →L[ℝ] X)
    {V_h : Submodule ℝ V} {N : ℕ} (φ : Module.Basis (Fin N) ℝ V_h) (x : Fin N → ℝ) (μ : ℝ) :
    (∀ v_h ∈ V_h, M (∑ j, x j • (φ j : V)) v_h = μ * ⟪J (∑ j, x j • (φ j : V)), J v_h⟫_ℝ) ↔
      ritzStiffnessMatrix M φ *ᵥ x = μ • (ritzMassMatrix J φ *ᵥ x) := by
  have hlhs : ∀ i : Fin N,
      (ritzStiffnessMatrix M φ *ᵥ x) i = M (∑ j, x j • (φ j : V)) (φ i : V) := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, ritzStiffnessMatrix_apply, map_sum, map_smul,
      FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hrhs : ∀ i : Fin N,
      (μ • (ritzMassMatrix J φ *ᵥ x)) i =
        μ * ⟪J (∑ j, x j • (φ j : V)), J (φ i : V)⟫_ℝ := fun i ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, ritzMassMatrix_apply,
      map_sum, map_smul, sum_inner, inner_smul_left, RCLike.conj_to_real]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  constructor
  · intro h; ext i; rw [hlhs i, hrhs i]; exact h (φ i : V) (φ i).property
  · intro hmat v_h hv_h
    let c : Fin N → ℝ := fun i ↦ φ.repr ⟨v_h, hv_h⟩ i
    have hcoeff : v_h = ∑ i, c i • (φ i : V) := by
      have h1 := (congrArg Subtype.val (φ.sum_repr ⟨v_h, hv_h⟩)).symm
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using h1
    calc M (∑ j, x j • (φ j : V)) v_h
        = M (∑ j, x j • (φ j : V)) (∑ i, c i • (φ i : V)) := by rw [hcoeff]
      _ = ∑ i, c i * M (∑ j, x j • (φ j : V)) (φ i : V) := by
          simp only [map_sum, map_smul, smul_eq_mul]
      _ = ∑ i, c i * (μ * ⟪J (∑ j, x j • (φ j : V)), J (φ i : V)⟫_ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi := congrFun hmat i
          rw [hlhs i, hrhs i] at hi
          rw [hi]
      _ = μ * ⟪J (∑ j, x j • (φ j : V)), J v_h⟫_ℝ := by
          conv_rhs => rw [hcoeff]
          simp only [map_sum, map_smul, inner_sum, inner_smul_right, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring

end MatrixPencil

end IsCoercive
