/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Smooth Simple-Eigenvalue Perturbation and Rayleigh–Schrödinger Formulas

This module develops `C^k` (`1 ≤ k`, including `C^2`, `C^∞`, and real-analytic `C^ω`) simple-
eigenvalue and normalized-eigenvector perturbation theory for smooth curves of real symmetric
matrices `A : ℝ → Matrix n n ℝ` acting on `EuclideanSpace ℝ n`:

1. **Simple-eigenpair Implicit Function Theorem (`EigenpairIFT`)**:
   defining the linearized eigenpair-and-normalization Jacobian `Matrix.eigenpairJacobian`,
   proving its invertibility at any simple eigenvalue of a real symmetric matrix `A t₀`
   (`Matrix.IsHermitian.isInvertible_eigenpairJacobian`), and constructing locally unique `C^k`
   branches `(u, lam)` with `u t₀ = hA₀.eigenvectorBasis i`, `lam t₀ = hA₀.eigenvalues i`,
   `(A t).toEuclideanLin (u t) = lam t • u t`, and `‖u t‖ = 1` near `t₀`
   (`Matrix.IsHermitian.exists_contDiffAt_eigenpair`,
   `Matrix.IsHermitian.eventually_eq_eigenpair_of_tendsto`).
2. **First-order Hadamard / Hellmann–Feynman & eigenvector variation (`FirstOrderVariation`)**:
   proving `HasDerivAt lam ⟪e i, A'.toEuclideanLin (e i)⟫_ℝ t₀`
   (`Matrix.IsHermitian.hasDerivAt_eigenvalue`), the orthogonal eigenvector component formula
   `⟪e j, deriv u t₀⟫_ℝ = ⟪e j, A'.toEuclideanLin (e i)⟫_ℝ / (λ_i - λ_j)` for `j ≠ i`
   (`Matrix.IsHermitian.inner_eigenvectorBasis_deriv_of_ne`), and the full eigenvector derivative
   expansion (`Matrix.IsHermitian.deriv_eigenvector_eq_sum`).
3. **Second-order Rayleigh–Schrödinger variation (`SecondOrderVariation`)**:
   proving the second-derivative formula `HasDerivAt (deriv lam) (...) t₀` when `A t₀` and
   `A' t₀` (or `∀ᶠ t in 𝓝 t₀, A t`) are symmetric
   (`Matrix.IsHermitian.hasDerivAt_deriv_eigenvalue`,
   `Matrix.hasDerivAt_deriv_eigenvalue_of_eventually_isHermitian`), together with the combined
   existence-and-derivatives bundle
   `Matrix.IsHermitian.exists_contDiffAt_eigenpair_and_secondDeriv`.
4. **Non-trivial `2 × 2` witness and degenerate counterexamples (`SimpleEigenpairWitnesses`)**:
   explicit computation on `A(t) = ![![4, 2 * t], ![2 * t, 1]]` (`lam 0 = 4`, `lam'(0) = 0`,
   `lam''(0) = 8 / 3`, matching `(5 + √(9 + 16 t²)) / 2`), alongside non-existence of continuous
   branches for `![![0, t], ![t, 0]]` at `e₀ = (1, 0)` and non-differentiability of the ordered
   top eigenvalue `|t|` of `![![t, 0], ![0, -t]]`.

## References

* Piotr Chmielowski, *Notes on Correlation Stress Tests*, arXiv:2503.16200 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace Matrix

/-! ### Private Calculus and Spectral Helpers -/

section PrivateHelpers

private lemma contDiffAt_two_deriv_and_eventually_diff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {t₀ : ℝ} (hf : ContDiffAt ℝ 2 f t₀) :
    ContDiffAt ℝ 1 (deriv f) t₀ ∧ DifferentiableAt ℝ (deriv f) t₀ ∧
      ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ f t := by
  obtain ⟨u, hu_sub, hu_open, hu_mem⟩ := mem_nhds_iff.mp (hf.eventually (by simp))
  have hu_cd : ContDiffOn ℝ 2 f u := hu_open.contDiffOn_iff.mpr fun t ht ↦ hu_sub ht
  have hderiv_cd : ContDiffOn ℝ 1 (deriv f) u := hu_cd.deriv_of_isOpen hu_open (by norm_num)
  have hderiv_at : ContDiffAt ℝ 1 (deriv f) t₀ := hderiv_cd.contDiffAt (hu_open.mem_nhds hu_mem)
  refine ⟨hderiv_at, hderiv_at.differentiableAt one_ne_zero, ?_⟩
  filter_upwards [hu_open.mem_nhds hu_mem] with t ht
  exact (hu_cd.contDiffAt (hu_open.mem_nhds ht)).differentiableAt (by norm_num)

private lemma deriv_eq_of_hasDerivAt_tvs {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul ℝ F] [T2Space F]
    {f : ℝ → F} {f' : F} {t₀ : ℝ} (h : HasDerivAt f f' t₀) :
    deriv f t₀ = f' := by
  change fderiv ℝ f t₀ 1 = f'
  rw [h.hasFDerivAt.fderiv]
  simp

private lemma hasDerivAt_deriv_of_differentiableAt_tvs {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [ContinuousSMul ℝ F]
    {f : ℝ → F} {t₀ : ℝ} (h : DifferentiableAt ℝ f t₀) :
    HasDerivAt f (deriv f t₀) t₀ := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hfd := h.hasFDerivAt
  convert hfd using 1
  apply ContinuousLinearMap.ext_ring
  exact one_smul ℝ (deriv f t₀)

private lemma hasDerivAt_of_entrywise {n : Type*} [Finite n] {A : ℝ → Matrix n n ℝ}
    {A' : Matrix n n ℝ} {t₀ : ℝ} (hA : ∀ r s, HasDerivAt (fun t ↦ A t r s) (A' r s) t₀) :
    HasDerivAt A A' t₀ := by
  have := Fintype.ofFinite n
  open scoped Matrix.Norms.Elementwise in
  exact hasDerivAt_pi.mpr fun r ↦ hasDerivAt_pi.mpr fun s ↦ hA r s

private lemma entrywise_hasDerivAt_of_hasDerivAt {n : Type*} [Finite n] {A : ℝ → Matrix n n ℝ}
    {A' : Matrix n n ℝ} {t₀ : ℝ} (hA : HasDerivAt A A' t₀) (r s : n) :
    HasDerivAt (fun t ↦ A t r s) (A' r s) t₀ := by
  have := Fintype.ofFinite n
  open scoped Matrix.Norms.Elementwise in
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp hA r) s

private lemma differentiableAt_matrix_of_entrywise {n : Type*} [Finite n] {A : ℝ → Matrix n n ℝ}
    {t₀ : ℝ} (hA : ∀ r s, DifferentiableAt ℝ (fun t ↦ A t r s) t₀) :
    HasDerivAt A (Matrix.of fun r s ↦ deriv (fun t ↦ A t r s) t₀) t₀ :=
  hasDerivAt_of_entrywise fun r s ↦ (hA r s).hasDerivAt

private lemma contDiffAt_toEuclideanCLM {n : Type*} [Fintype n] [DecidableEq n]
    {k : WithTop ℕ∞} {A : ℝ → Matrix n n ℝ} {t₀ : ℝ}
    (hA : ∀ r s, ContDiffAt ℝ k (fun t ↦ A t r s) t₀) :
    ContDiffAt ℝ k (fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A t)) t₀ := by
  let toLin : (n → n → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) :=
    { toFun := fun M ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of M)
      map_add' := fun M N ↦ map_add (Matrix.toEuclideanCLM (𝕜 := ℝ)) (Matrix.of M) (Matrix.of N)
      map_smul' := fun c M ↦ map_smul (Matrix.toEuclideanCLM (𝕜 := ℝ)) c (Matrix.of M) }
  have hpi : ContDiffAt ℝ k (fun t r s ↦ A t r s) t₀ :=
    contDiffAt_pi.mpr fun r ↦ contDiffAt_pi.mpr fun s ↦ hA r s
  exact toLin.toContinuousLinearMap.contDiff.contDiffAt.comp t₀ hpi

private lemma hasDerivAt_toEuclideanCLM {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℝ} {A' : Matrix n n ℝ} {t₀ : ℝ} (hA : HasDerivAt A A' t₀) :
    HasDerivAt (fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A t))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A') t₀ := by
  let toLin : (n → n → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) :=
    { toFun := fun M ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of M)
      map_add' := fun M N ↦ map_add (Matrix.toEuclideanCLM (𝕜 := ℝ)) (Matrix.of M) (Matrix.of N)
      map_smul' := fun c M ↦ map_smul (Matrix.toEuclideanCLM (𝕜 := ℝ)) c (Matrix.of M) }
  have hpi : HasDerivAt (fun t r s ↦ A t r s) (fun r s ↦ A' r s) t₀ :=
    hasDerivAt_pi.mpr fun r ↦ hasDerivAt_pi.mpr fun s ↦ entrywise_hasDerivAt_of_hasDerivAt hA r s
  exact toLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t₀ hpi

private lemma hasDerivAt_toEuclideanLin_apply {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℝ} {A' : Matrix n n ℝ}
    {u : ℝ → EuclideanSpace ℝ n} {u' : EuclideanSpace ℝ n} {t₀ : ℝ}
    (hA : HasDerivAt A A' t₀) (hu : HasDerivAt u u' t₀) :
    HasDerivAt (fun t ↦ (A t).toEuclideanLin (u t))
      (A'.toEuclideanLin (u t₀) + (A t₀).toEuclideanLin u') t₀ := by
  let e : EuclideanSpace ℝ n ≃L[ℝ] (n → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (n → ℝ)).toContinuousLinearEquiv
  have hA_coord : ∀ k j : n, HasDerivAt (fun t ↦ A t k j) (A' k j) t₀ :=
    entrywise_hasDerivAt_of_hasDerivAt hA
  have hu_coord : ∀ j : n, HasDerivAt (fun t ↦ u t j) (u' j) t₀ := fun j ↦
    hasDerivAt_pi.mp (e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t₀ hu) j
  have hpi : HasDerivAt (fun t ↦ ((A t).toEuclideanLin (u t)).ofLp)
      (A'.toEuclideanLin (u t₀) + (A t₀).toEuclideanLin u').ofLp t₀ := by
    rw [hasDerivAt_pi]
    intro k
    have hsum : HasDerivAt (fun t ↦ ∑ j : n, A t k j * u t j)
        (∑ j : n, (A' k j * u t₀ j + A t₀ k j * u' j)) t₀ :=
      HasDerivAt.fun_sum fun j _ ↦ (hA_coord k j).mul (hu_coord j)
    convert hsum using 1
    · rfl
    · rw [Finset.sum_add_distrib]
      rfl
  exact e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t₀ hpi

private lemma matrix_contDiffAt_two_helpers {n : Type*} [Finite n]
    {A : ℝ → Matrix n n ℝ} {t₀ : ℝ} (hA : ∀ r s, ContDiffAt ℝ 2 (fun t ↦ A t r s) t₀) :
    HasDerivAt A (deriv A t₀) t₀ ∧
      HasDerivAt (deriv A) (deriv (deriv A) t₀) t₀ ∧
      ∀ᶠ t in 𝓝 t₀, HasDerivAt A (deriv A t) t := by
  have h_diff_coord : ∀ r s, DifferentiableAt ℝ (deriv (fun t ↦ A t r s)) t₀ :=
    fun r s ↦ (contDiffAt_two_deriv_and_eventually_diff (hA r s)).2.1
  have hev_coord : ∀ᶠ t in 𝓝 t₀, ∀ r s, DifferentiableAt ℝ (fun s' ↦ A s' r s) t :=
    Filter.eventually_all.2 fun r ↦ Filter.eventually_all.2 fun s ↦
      (contDiffAt_two_deriv_and_eventually_diff (hA r s)).2.2
  have hev_deriv : ∀ᶠ t in 𝓝 t₀, HasDerivAt A (deriv A t) t := by
    filter_upwards [hev_coord] with t ht
    have hmat := differentiableAt_matrix_of_entrywise ht
    rw [deriv_eq_of_hasDerivAt_tvs hmat]
    exact hmat
  have hev_eq_entry : ∀ r s,
      (fun t ↦ deriv A t r s) =ᶠ[𝓝 t₀] fun t ↦ deriv (fun s' ↦ A s' r s) t := by
    intro r s
    filter_upwards [hev_coord] with t ht
    have hmat := differentiableAt_matrix_of_entrywise ht
    rw [deriv_eq_of_hasDerivAt_tvs hmat]
    rfl
  have hA'_at : HasDerivAt (deriv A) (deriv (deriv A) t₀) t₀ := by
    have hentry : ∀ r s, HasDerivAt (fun t ↦ deriv A t r s)
        (deriv (deriv (fun s' ↦ A s' r s)) t₀) t₀ := fun r s ↦
      (h_diff_coord r s).hasDerivAt.congr_of_eventuallyEq (hev_eq_entry r s)
    have hmat := hasDerivAt_of_entrywise hentry
    rw [deriv_eq_of_hasDerivAt_tvs hmat]
    exact hmat
  exact ⟨hev_deriv.self_of_nhds, hA'_at, hev_deriv⟩

private lemma inner_toEuclideanLin_left_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) (v w : EuclideanSpace ℝ n) :
    ⟪v, M.toEuclideanLin w⟫_ℝ = ⟪M.toEuclideanLin v, w⟫_ℝ :=
  ((isSymmetric_toEuclideanLin_iff.mpr hM) v w).symm

private lemma inner_deriv_eq_zero_of_norm_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : ℝ → E} {u' : E} {t₀ : ℝ}
    (hnorm : ∀ᶠ t in 𝓝 t₀, ‖u t‖ = 1) (hu : HasDerivAt u u' t₀) :
    ⟪u t₀, u'⟫_ℝ = 0 := by
  have hsq : (fun t ↦ ‖u t‖ ^ 2) =ᶠ[𝓝 t₀] fun _ ↦ (1 : ℝ) :=
    hnorm.mono fun t ht ↦ by dsimp only; rw [ht, one_pow]
  have hd : HasDerivAt (fun t ↦ ‖u t‖ ^ 2) (2 * ⟪u t₀, u'⟫_ℝ) t₀ := hu.norm_sq
  have hd0 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 t₀ := hasDerivAt_const t₀ 1
  have h2 := hd.unique (hd0.congr_of_eventuallyEq hsq)
  linarith

end PrivateHelpers

/-! ### Simple-Eigenpair Implicit Function Theorem -/

section EigenpairIFT

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The partial Fréchet derivative with respect to `(u, lam)` of the eigenpair-and-normalization
map `(t, (u, lam)) ↦ (A(t) u - lam • u, (1 / 2) * (⟪u, u⟫_ℝ - 1))` evaluated at `(A₀, u₀, lam₀)`,
acting on `(v, μ) : EuclideanSpace ℝ n × ℝ` by
`(v, μ) ↦ (A₀.toEuclideanLin v - lam₀ • v - μ • u₀, ⟪u₀, v⟫_ℝ)`. -/
def eigenpairJacobian (A₀ : Matrix n n ℝ) (u₀ : EuclideanSpace ℝ n) (lam₀ : ℝ) :
    (EuclideanSpace ℝ n × ℝ) →L[ℝ] (EuclideanSpace ℝ n × ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ (A₀.toEuclideanLin p.1 - lam₀ • p.1 - p.2 • u₀, ⟪u₀, p.1⟫_ℝ)
      map_add' := fun p q ↦ by
        apply Prod.ext
        · simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add, add_smul]
          abel
        · exact inner_add_right u₀ p.1 q.1
      map_smul' := fun c p ↦ by
        apply Prod.ext
        · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_sub,
            smul_smul, smul_eq_mul, mul_comm]
        · exact inner_smul_right u₀ p.1 c }

/-- Definitional expansion of `Matrix.eigenpairJacobian`. -/
theorem eigenpairJacobian_def (A₀ : Matrix n n ℝ) (u₀ : EuclideanSpace ℝ n) (lam₀ : ℝ) :
    ⇑(eigenpairJacobian A₀ u₀ lam₀) =
      fun p ↦ (A₀.toEuclideanLin p.1 - lam₀ • p.1 - p.2 • u₀, ⟪u₀, p.1⟫_ℝ) := by
  ext p
  · simp [eigenpairJacobian]
  · simp [eigenpairJacobian]

/-- Evaluation of `Matrix.eigenpairJacobian` on `(v, μ) : EuclideanSpace ℝ n × ℝ`. -/
@[simp]
theorem eigenpairJacobian_apply (A₀ : Matrix n n ℝ) (u₀ : EuclideanSpace ℝ n) (lam₀ : ℝ)
    (p : EuclideanSpace ℝ n × ℝ) :
    eigenpairJacobian A₀ u₀ lam₀ p =
      (A₀.toEuclideanLin p.1 - lam₀ • p.1 - p.2 • u₀, ⟪u₀, p.1⟫_ℝ) := by
  simp [eigenpairJacobian]

/-- At a simple eigenvalue `hA₀.eigenvalues i` of a real symmetric matrix `A₀`, the partial
Jacobian `Matrix.eigenpairJacobian A₀ (hA₀.eigenvectorBasis i) (hA₀.eigenvalues i)` is
injective. -/
theorem IsHermitian.injective_eigenpairJacobian {A₀ : Matrix n n ℝ} (hA₀ : A₀.IsHermitian)
    (i : n) (hsimple : ∀ j ≠ i, hA₀.eigenvalues j ≠ hA₀.eigenvalues i) :
    Function.Injective
      (eigenpairJacobian A₀ (hA₀.eigenvectorBasis i) (hA₀.eigenvalues i)) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨v, μ⟩ hp
  simp only [eigenpairJacobian_apply, Prod.mk_eq_zero] at hp
  obtain ⟨hv_eq, hv_ortho⟩ := hp
  set e := hA₀.eigenvectorBasis
  set lam₀ := hA₀.eigenvalues i
  have hei_ei : ⟪e i, e i⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow]
  have hμ : μ = 0 := by
    have h0 := congrArg (fun w ↦ ⟪e i, w⟫_ℝ) hv_eq
    simp only [inner_sub_right, inner_smul_right, inner_zero_right] at h0
    have hsym : ⟪e i, A₀.toEuclideanLin v⟫_ℝ = lam₀ * ⟪e i, v⟫_ℝ := by
      rw [inner_toEuclideanLin_left_of_isHermitian hA₀, hA₀.toEuclideanLin_eigenvectorBasis i,
        inner_smul_left]
      rfl
    rw [hsym, hv_ortho, mul_zero, sub_self, zero_sub, hei_ei, mul_one, neg_eq_zero] at h0
    exact h0
  subst hμ
  rw [zero_smul, sub_zero, sub_eq_zero] at hv_eq
  have hcoeff : ∀ j : n, ⟪e j, v⟫_ℝ = 0 := by
    intro j
    by_cases hji : j = i
    · subst hji; exact hv_ortho
    · have hprod : (hA₀.eigenvalues j - lam₀) * ⟪e j, v⟫_ℝ = 0 := by
        have h1 : hA₀.eigenvalues j * ⟪e j, v⟫_ℝ = lam₀ * ⟪e j, v⟫_ℝ := by
          calc hA₀.eigenvalues j * ⟪e j, v⟫_ℝ
              = ⟪(hA₀.eigenvalues j : ℝ) • e j, v⟫_ℝ := by rw [inner_smul_left]; rfl
            _ = ⟪A₀.toEuclideanLin (e j), v⟫_ℝ := by
                simp only [e, hA₀.toEuclideanLin_eigenvectorBasis j,
                  RCLike.ofReal_real_eq_id, id_eq]
            _ = ⟪e j, A₀.toEuclideanLin v⟫_ℝ :=
                (inner_toEuclideanLin_left_of_isHermitian hA₀ _ _).symm
            _ = ⟪e j, lam₀ • v⟫_ℝ := by rw [hv_eq]
            _ = lam₀ * ⟪e j, v⟫_ℝ := inner_smul_right _ _ _
        linarith
      exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr (hsimple j hji))
  have hv0 : v = 0 := by
    rw [← e.sum_repr' v]
    simp [hcoeff]
  exact Prod.ext hv0 rfl

/-- At a simple eigenvalue `hA₀.eigenvalues i` of a real symmetric matrix `A₀`, the partial
Jacobian `Matrix.eigenpairJacobian A₀ (hA₀.eigenvectorBasis i) (hA₀.eigenvalues i)` is
invertible as a continuous linear operator on `EuclideanSpace ℝ n × ℝ`. -/
theorem IsHermitian.isInvertible_eigenpairJacobian {A₀ : Matrix n n ℝ} (hA₀ : A₀.IsHermitian)
    (i : n) (hsimple : ∀ j ≠ i, hA₀.eigenvalues j ≠ hA₀.eigenvalues i) :
    (eigenpairJacobian A₀ (hA₀.eigenvectorBasis i) (hA₀.eigenvalues i)).IsInvertible := by
  let T := eigenpairJacobian A₀ (hA₀.eigenvectorBasis i) (hA₀.eigenvalues i)
  have hinj : Function.Injective T.toLinearMap :=
    hA₀.injective_eigenpairJacobian i hsimple
  have hbij : Function.Bijective T.toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : (EuclideanSpace ℝ n × ℝ) ≃L[ℝ] (EuclideanSpace ℝ n × ℝ) :=
    (LinearEquiv.ofBijective T.toLinearMap hbij).toContinuousLinearEquiv
  have he : (e : (EuclideanSpace ℝ n × ℝ) →L[ℝ] (EuclideanSpace ℝ n × ℝ)) = T := by
    ext p <;> simp [e]
  change T.IsInvertible
  rw [← he]
  exact ContinuousLinearMap.isInvertible_equiv

private lemma implicitEigenpairBranch {k : WithTop ℕ∞} (hk : 1 ≤ k)
    {A : ℝ → Matrix n n ℝ} {t₀ : ℝ} (hA₀ : (A t₀).IsHermitian)
    (hA : ∀ r s, ContDiffAt ℝ k (fun t ↦ A t r s) t₀) {i : n}
    (hsimple : ∀ j ≠ i, hA₀.eigenvalues j ≠ hA₀.eigenvalues i) :
    ∃ ψ : ℝ → EuclideanSpace ℝ n × ℝ,
      ContDiffAt ℝ k ψ t₀ ∧
      ψ t₀ = (hA₀.eigenvectorBasis i, hA₀.eigenvalues i) ∧
      (∀ᶠ t in 𝓝 t₀,
        (A t).toEuclideanLin (ψ t).1 = (ψ t).2 • (ψ t).1 ∧ ‖(ψ t).1‖ = 1) ∧
      (∀ (u' : ℝ → EuclideanSpace ℝ n) (lam' : ℝ → ℝ),
        Tendsto u' (𝓝 t₀) (𝓝 (hA₀.eigenvectorBasis i)) →
        Tendsto lam' (𝓝 t₀) (𝓝 (hA₀.eigenvalues i)) →
        (∀ᶠ t in 𝓝 t₀, (A t).toEuclideanLin (u' t) = lam' t • u' t) →
        (∀ᶠ t in 𝓝 t₀, ‖u' t‖ = 1) →
        ∀ᶠ t in 𝓝 t₀, ψ t = (u' t, lam' t)) := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk
  set e := hA₀.eigenvectorBasis
  set u₀ := e i
  set lam₀ := hA₀.eigenvalues i
  let F : ℝ × (EuclideanSpace ℝ n × ℝ) → (EuclideanSpace ℝ n × ℝ) :=
    fun z ↦ ((A z.1).toEuclideanLin z.2.1 - z.2.2 • z.2.1, (1 / 2 : ℝ) * (⟪z.2.1, z.2.1⟫_ℝ - 1))
  let z₀ : ℝ × (EuclideanSpace ℝ n × ℝ) := (t₀, (u₀, lam₀))
  have hFz₀ : F z₀ = (0, 0) := by
    apply Prod.ext
    · simp only [F, z₀, u₀, lam₀]
      have hei := hA₀.toEuclideanLin_eigenvectorBasis i
      simp only [RCLike.ofReal_real_eq_id, id_eq] at hei
      rw [hei]
      exact sub_self _
    · have hu₀ : ‖u₀‖ = 1 := e.orthonormal.1 i
      simp [F, z₀, hu₀]
  have hACLM_cd : ContDiffAt ℝ k (fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A t)) t₀ :=
    contDiffAt_toEuclideanCLM hA
  have hF_cd : ContDiffAt ℝ k F z₀ := by
    have h1 : ContDiffAt ℝ k (fun z : ℝ × (EuclideanSpace ℝ n × ℝ) ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) (A z.1)) z₀ :=
      ContDiffAt.comp (g := fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A t)) z₀ hACLM_cd
        (contDiffAt_fst (E := ℝ) (F := EuclideanSpace ℝ n × ℝ))
    have h2 : ContDiffAt ℝ k (fun z : ℝ × (EuclideanSpace ℝ n × ℝ) ↦ z.2.1) z₀ :=
      contDiffAt_fst.comp z₀ contDiffAt_snd
    have h3 : ContDiffAt ℝ k (fun z : ℝ × (EuclideanSpace ℝ n × ℝ) ↦ z.2.2) z₀ :=
      contDiffAt_snd.comp z₀ contDiffAt_snd
    have h4 : ContDiffAt ℝ k (fun z : ℝ × (EuclideanSpace ℝ n × ℝ) ↦
        (A z.1).toEuclideanLin z.2.1 - z.2.2 • z.2.1) z₀ := by
      have happly : ContDiffAt ℝ k (fun z : ℝ × (EuclideanSpace ℝ n × ℝ) ↦
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (A z.1)) z.2.1) z₀ := h1.clm_apply h2
      change ContDiffAt ℝ k (fun z : ℝ × (EuclideanSpace ℝ n × ℝ) ↦
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (A z.1)) z.2.1 - z.2.2 • z.2.1) z₀
      exact happly.sub (h3.smul h2)
    have h5 : ContDiffAt ℝ k (fun z : ℝ × (EuclideanSpace ℝ n × ℝ) ↦
        (1 / 2 : ℝ) * (⟪z.2.1, z.2.1⟫_ℝ - 1)) z₀ :=
      contDiffAt_const.mul (((h2.inner ℝ h2).sub contDiffAt_const))
    exact h4.prodMk h5
  have hA_entry_diff : ∀ r s, DifferentiableAt ℝ (fun t ↦ A t r s) t₀ :=
    fun r s ↦ (hA r s).differentiableAt hk0
  have hA_raw := differentiableAt_matrix_of_entrywise hA_entry_diff
  let A' := deriv A t₀
  have hA_da : HasDerivAt A A' t₀ := by
    have h := deriv_eq_of_hasDerivAt_tvs hA_raw
    rwa [← h] at hA_raw
  have hACLM_fd : HasDerivAt (fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A t))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A') t₀ :=
    hasDerivAt_toEuclideanCLM hA_da
  let L₁ : (ℝ × (EuclideanSpace ℝ n × ℝ)) →L[ℝ] (EuclideanSpace ℝ n) :=
    (ContinuousLinearMap.toSpanSingleton ℝ (A'.toEuclideanLin u₀)).comp
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ n × ℝ)) +
    ((A t₀).toEuclideanLin.toContinuousLinearMap - lam₀ • ContinuousLinearMap.id ℝ _).comp
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ n) ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ n × ℝ))) -
    (ContinuousLinearMap.toSpanSingleton ℝ u₀).comp
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ n) ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ n × ℝ)))
  let L₂ : (ℝ × (EuclideanSpace ℝ n × ℝ)) →L[ℝ] ℝ :=
    (innerSL ℝ u₀).comp
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ n) ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ n × ℝ)))
  have hF_fd : HasFDerivAt F (L₁.prod L₂) z₀ := by
    have hf1 := HasFDerivAt.comp (g := fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A t)) z₀
      hACLM_fd.hasFDerivAt (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ n × ℝ)
        (p := z₀))
    have hf2 : HasFDerivAt (fun z : ℝ × (EuclideanSpace ℝ n × ℝ) ↦ z.2.1)
        ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ n) ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ n × ℝ))) z₀ :=
      hasFDerivAt_fst.comp z₀ hasFDerivAt_snd
    have hf3 : HasFDerivAt (fun z : ℝ × (EuclideanSpace ℝ n × ℝ) ↦ z.2.2)
        ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ n) ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ n × ℝ))) z₀ :=
      hasFDerivAt_snd.comp z₀ hasFDerivAt_snd
    have hcomp1 := (hf1.clm_apply hf2).sub (hf3.smul hf2)
    have hnorm : HasFDerivAt (fun z : ℝ × (EuclideanSpace ℝ n × ℝ) ↦ ‖z.2.1‖ ^ 2)
        (2 • (innerSL ℝ u₀).comp
          ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ n) ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ n × ℝ)))) z₀ :=
      hf2.norm_sq
    have hinner : HasFDerivAt (fun z : ℝ × (EuclideanSpace ℝ n × ℝ) ↦ ⟪z.2.1, z.2.1⟫_ℝ)
        (2 • (innerSL ℝ u₀).comp
          ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ n) ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ n × ℝ)))) z₀ := by
      simpa only [real_inner_self_eq_norm_sq] using hnorm
    have hcomp2 := (hinner.sub_const (1 : ℝ)).const_mul (1 / 2 : ℝ)
    convert hcomp1.prodMk hcomp2 using 1
    · funext x
      rfl
    · apply ContinuousLinearMap.ext
      rintro ⟨dt, dv, dlam⟩
      apply Prod.ext
      · simp only [L₁, ContinuousLinearMap.prod_apply, sub_apply, add_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', ContinuousLinearMap.toSpanSingleton_apply,
          LinearMap.coe_toContinuousLinearMap', smul_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.flip_apply, Function.comp_apply, z₀]
        change dt • A'.toEuclideanLin u₀ + ((A t₀).toEuclideanLin dv - lam₀ • dv) -
            dlam • u₀ =
          (A t₀).toEuclideanLin dv + dt • A'.toEuclideanLin u₀ - (lam₀ • dv + dlam • u₀)
        abel
      · simp only [L₂, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', coe_innerSL_apply,
          smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
        ring
  have hfderiv : fderiv ℝ F z₀ = L₁.prod L₂ := hF_fd.fderiv
  have hcomp_inr : fderiv ℝ F z₀ ∘L ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ n × ℝ) =
      eigenpairJacobian (A t₀) u₀ lam₀ := by
    rw [hfderiv]
    apply ContinuousLinearMap.ext
    rintro ⟨dv, dlam⟩
    apply Prod.ext
    · simp [L₁]
    · simp [L₂]
  have hInv : (fderiv ℝ F z₀ ∘L
      ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ n × ℝ)).IsInvertible := by
    rw [hcomp_inr]
    exact hA₀.isInvertible_eigenpairJacobian i hsimple
  let ψ : ℝ → (EuclideanSpace ℝ n × ℝ) := hF_cd.implicitFunction hk0 hInv
  have hψ_cd : ContDiffAt ℝ k ψ t₀ := hF_cd.contDiffAt_implicitFunction hk0 hInv
  have hψ_self : ψ t₀ = (u₀, lam₀) := hF_cd.implicitFunction_apply_self hk0 hInv
  have hψ_ev : ∀ᶠ t in 𝓝 t₀, F (t, ψ t) = F z₀ :=
    hF_cd.eventually_apply_implicitFunction hk0 hInv
  have hψ_iff : ∀ᶠ v in 𝓝 z₀, F v = F z₀ ↔ ψ v.1 = v.2 :=
    hF_cd.eventually_apply_eq_iff_implicitFunction hk0 hInv
  refine ⟨ψ, hψ_cd, hψ_self, ?_, ?_⟩
  · filter_upwards [hψ_ev] with t ht
    rw [hFz₀] at ht
    have h1 : (A t).toEuclideanLin (ψ t).1 - (ψ t).2 • (ψ t).1 = 0 := congrArg Prod.fst ht
    have h2 : (1 / 2 : ℝ) * (⟪(ψ t).1, (ψ t).1⟫_ℝ - 1) = 0 := congrArg Prod.snd ht
    have hsq : ‖(ψ t).1‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      linarith
    have hnorm : ‖(ψ t).1‖ = 1 := by nlinarith [norm_nonneg (ψ t).1]
    exact ⟨sub_eq_zero.mp h1, hnorm⟩
  · intro u' lam' hu' hlam' heig' hnorm'
    have htend : Tendsto (fun t ↦ (t, (u' t, lam' t))) (𝓝 t₀) (𝓝 z₀) := by
      rw [show 𝓝 z₀ = 𝓝 t₀ ×ˢ (𝓝 u₀ ×ˢ 𝓝 lam₀) by simp [z₀, nhds_prod_eq]]
      exact tendsto_id.prodMk (hu'.prodMk hlam')
    have hev_iff := htend.eventually hψ_iff
    filter_upwards [hev_iff, heig', hnorm'] with t ht hte htn
    have hF_eq : F (t, (u' t, lam' t)) = F z₀ := by
      rw [hFz₀]
      apply Prod.ext
      · exact sub_eq_zero.mpr hte
      · simp [F, htn]
    exact ht.mp hF_eq

/-- **Simple-Eigenpair Implicit Function Theorem**: given a `C^k` (`1 ≤ k` in `WithTop ℕ∞`,
including `k = 1`, `k = 2`, `k = ∞`, and real-analytic `k = ω`) curve `A : ℝ → Matrix n n ℝ`
whose matrix `A t₀` is symmetric (`IsHermitian`) with a simple eigenvalue `hA₀.eigenvalues i`,
there exist `C^k` branches `u : ℝ → EuclideanSpace ℝ n` and `lam : ℝ → ℝ` at `t₀` satisfying
`u t₀ = hA₀.eigenvectorBasis i`, `lam t₀ = hA₀.eigenvalues i`, and near `t₀` both
`(A t).toEuclideanLin (u t) = lam t • u t` and `‖u t‖ = 1`. -/
theorem IsHermitian.exists_contDiffAt_eigenpair {k : WithTop ℕ∞} (hk : 1 ≤ k)
    {A : ℝ → Matrix n n ℝ} {t₀ : ℝ} (hA₀ : (A t₀).IsHermitian)
    (hA : ∀ r s, ContDiffAt ℝ k (fun t ↦ A t r s) t₀) {i : n}
    (hsimple : ∀ j ≠ i, hA₀.eigenvalues j ≠ hA₀.eigenvalues i) :
    ∃ (u : ℝ → EuclideanSpace ℝ n) (lam : ℝ → ℝ),
      ContDiffAt ℝ k u t₀ ∧
      ContDiffAt ℝ k lam t₀ ∧
      u t₀ = hA₀.eigenvectorBasis i ∧
      lam t₀ = hA₀.eigenvalues i ∧
      (∀ᶠ t in 𝓝 t₀, (A t).toEuclideanLin (u t) = lam t • u t) ∧
      (∀ᶠ t in 𝓝 t₀, ‖u t‖ = 1) := by
  obtain ⟨ψ, hψ_cd, hψ_self, hψ_ev, -⟩ := implicitEigenpairBranch hk hA₀ hA hsimple
  refine ⟨fun t ↦ (ψ t).1, fun t ↦ (ψ t).2, contDiffAt_fst.comp t₀ hψ_cd,
    contDiffAt_snd.comp t₀ hψ_cd, congrArg Prod.fst hψ_self, congrArg Prod.snd hψ_self,
    hψ_ev.mono fun t ht ↦ ht.1, hψ_ev.mono fun t ht ↦ ht.2⟩

/-- **Local Uniqueness of Simple-Eigenpair Branches**: if `A : ℝ → Matrix n n ℝ` is `C^1` at `t₀`,
`A t₀` is symmetric with a simple eigenvalue `hA₀.eigenvalues i`, and two normalized eigenpair
branches `(u₁, lam₁)` and `(u₂, lam₂)` converge to `(hA₀.eigenvectorBasis i, hA₀.eigenvalues i)`
at `t₀`, then `u₁ =ᶠ[𝓝 t₀] u₂` and `lam₁ =ᶠ[𝓝 t₀] lam₂`. -/
theorem IsHermitian.eventually_eq_eigenpair_of_tendsto {A : ℝ → Matrix n n ℝ} {t₀ : ℝ}
    (hA₀ : (A t₀).IsHermitian) (hA : ∀ r s, ContDiffAt ℝ 1 (fun t ↦ A t r s) t₀) {i : n}
    (hsimple : ∀ j ≠ i, hA₀.eigenvalues j ≠ hA₀.eigenvalues i)
    {u₁ u₂ : ℝ → EuclideanSpace ℝ n} {lam₁ lam₂ : ℝ → ℝ}
    (hu₁ : Tendsto u₁ (𝓝 t₀) (𝓝 (hA₀.eigenvectorBasis i)))
    (hlam₁ : Tendsto lam₁ (𝓝 t₀) (𝓝 (hA₀.eigenvalues i)))
    (heig₁ : ∀ᶠ t in 𝓝 t₀, (A t).toEuclideanLin (u₁ t) = lam₁ t • u₁ t)
    (hnorm₁ : ∀ᶠ t in 𝓝 t₀, ‖u₁ t‖ = 1)
    (hu₂ : Tendsto u₂ (𝓝 t₀) (𝓝 (hA₀.eigenvectorBasis i)))
    (hlam₂ : Tendsto lam₂ (𝓝 t₀) (𝓝 (hA₀.eigenvalues i)))
    (heig₂ : ∀ᶠ t in 𝓝 t₀, (A t).toEuclideanLin (u₂ t) = lam₂ t • u₂ t)
    (hnorm₂ : ∀ᶠ t in 𝓝 t₀, ‖u₂ t‖ = 1) :
    u₁ =ᶠ[𝓝 t₀] u₂ ∧ lam₁ =ᶠ[𝓝 t₀] lam₂ := by
  obtain ⟨ψ, -, -, -, huniq⟩ := implicitEigenpairBranch (le_refl 1) hA₀ hA hsimple
  have h1 := huniq u₁ lam₁ hu₁ hlam₁ heig₁ hnorm₁
  have h2 := huniq u₂ lam₂ hu₂ hlam₂ heig₂ hnorm₂
  refine ⟨?_, ?_⟩
  · filter_upwards [h1, h2] with t ht1 ht2
    exact congrArg Prod.fst (ht1.symm.trans ht2)
  · filter_upwards [h1, h2] with t ht1 ht2
    exact congrArg Prod.snd (ht1.symm.trans ht2)

/-- Continuous-branch specialization of
`Matrix.IsHermitian.eventually_eq_eigenpair_of_tendsto`. -/
theorem IsHermitian.eventually_eq_eigenpair_of_continuousAt {A : ℝ → Matrix n n ℝ} {t₀ : ℝ}
    (hA₀ : (A t₀).IsHermitian) (hA : ∀ r s, ContDiffAt ℝ 1 (fun t ↦ A t r s) t₀) {i : n}
    (hsimple : ∀ j ≠ i, hA₀.eigenvalues j ≠ hA₀.eigenvalues i)
    {u₁ u₂ : ℝ → EuclideanSpace ℝ n} {lam₁ lam₂ : ℝ → ℝ}
    (hu₁ : ContinuousAt u₁ t₀) (hlam₁ : ContinuousAt lam₁ t₀)
    (hu₁₀ : u₁ t₀ = hA₀.eigenvectorBasis i) (hlam₁₀ : lam₁ t₀ = hA₀.eigenvalues i)
    (heig₁ : ∀ᶠ t in 𝓝 t₀, (A t).toEuclideanLin (u₁ t) = lam₁ t • u₁ t)
    (hnorm₁ : ∀ᶠ t in 𝓝 t₀, ‖u₁ t‖ = 1)
    (hu₂ : ContinuousAt u₂ t₀) (hlam₂ : ContinuousAt lam₂ t₀)
    (hu₂₀ : u₂ t₀ = hA₀.eigenvectorBasis i) (hlam₂₀ : lam₂ t₀ = hA₀.eigenvalues i)
    (heig₂ : ∀ᶠ t in 𝓝 t₀, (A t).toEuclideanLin (u₂ t) = lam₂ t • u₂ t)
    (hnorm₂ : ∀ᶠ t in 𝓝 t₀, ‖u₂ t‖ = 1) :
    u₁ =ᶠ[𝓝 t₀] u₂ ∧ lam₁ =ᶠ[𝓝 t₀] lam₂ :=
  hA₀.eventually_eq_eigenpair_of_tendsto hA hsimple
    (hu₁₀ ▸ hu₁.tendsto) (hlam₁₀ ▸ hlam₁.tendsto) heig₁ hnorm₁
    (hu₂₀ ▸ hu₂.tendsto) (hlam₂₀ ▸ hlam₂.tendsto) heig₂ hnorm₂

/-- Existence and local uniqueness of a `C^k` (`1 ≤ k`) normalized simple-eigenpair branch. -/
theorem IsHermitian.exists_contDiffAt_eigenpair_unique {k : WithTop ℕ∞} (hk : 1 ≤ k)
    {A : ℝ → Matrix n n ℝ} {t₀ : ℝ} (hA₀ : (A t₀).IsHermitian)
    (hA : ∀ r s, ContDiffAt ℝ k (fun t ↦ A t r s) t₀) {i : n}
    (hsimple : ∀ j ≠ i, hA₀.eigenvalues j ≠ hA₀.eigenvalues i) :
    ∃ (u : ℝ → EuclideanSpace ℝ n) (lam : ℝ → ℝ),
      ContDiffAt ℝ k u t₀ ∧
      ContDiffAt ℝ k lam t₀ ∧
      u t₀ = hA₀.eigenvectorBasis i ∧
      lam t₀ = hA₀.eigenvalues i ∧
      (∀ᶠ t in 𝓝 t₀, (A t).toEuclideanLin (u t) = lam t • u t) ∧
      (∀ᶠ t in 𝓝 t₀, ‖u t‖ = 1) ∧
      (∀ (u' : ℝ → EuclideanSpace ℝ n) (lam' : ℝ → ℝ),
        Tendsto u' (𝓝 t₀) (𝓝 (hA₀.eigenvectorBasis i)) →
        Tendsto lam' (𝓝 t₀) (𝓝 (hA₀.eigenvalues i)) →
        (∀ᶠ t in 𝓝 t₀, (A t).toEuclideanLin (u' t) = lam' t • u' t) →
        (∀ᶠ t in 𝓝 t₀, ‖u' t‖ = 1) →
        u' =ᶠ[𝓝 t₀] u ∧ lam' =ᶠ[𝓝 t₀] lam) := by
  obtain ⟨u, lam, hu_cd, hlam_cd, hu₀, hlam₀, heig, hnorm⟩ :=
    hA₀.exists_contDiffAt_eigenpair hk hA hsimple
  have hA1 : ∀ r s, ContDiffAt ℝ 1 (fun t ↦ A t r s) t₀ :=
    fun r s ↦ (hA r s).of_le hk
  refine ⟨u, lam, hu_cd, hlam_cd, hu₀, hlam₀, heig, hnorm, ?_⟩
  intro u' lam' hu' hlam' heig' hnorm'
  exact hA₀.eventually_eq_eigenpair_of_tendsto hA1 hsimple hu' hlam' heig' hnorm'
    (hu₀ ▸ hu_cd.continuousAt.tendsto) (hlam₀ ▸ hlam_cd.continuousAt.tendsto) heig hnorm

end EigenpairIFT

/-! ### First-Order Hadamard / Hellmann–Feynman and Eigenvector Variation -/

section FirstOrderVariation

/-- If `A : ℝ → Matrix n n ℝ` has derivative `A'` at `t₀` and `A t` is symmetric near `t₀`, then
`A'` is symmetric. -/
theorem isHermitian_deriv_of_hasDerivAt {n : Type*} [Finite n] {A : ℝ → Matrix n n ℝ}
    {A' : Matrix n n ℝ} {t₀ : ℝ}
    (hHerm : ∀ᶠ t in 𝓝 t₀, (A t).IsHermitian) (hA : HasDerivAt A A' t₀) :
    A'.IsHermitian := by
  rw [isHermitian_iff_isSymm]
  ext r s
  have hsr : (fun t ↦ A t s r) =ᶠ[𝓝 t₀] fun t ↦ A t r s :=
    hHerm.mono fun t ht ↦ by simpa [transpose_apply] using congrFun (congrFun ht.eq r) s
  have h1 := entrywise_hasDerivAt_of_hasDerivAt hA s r
  have h2 := entrywise_hasDerivAt_of_hasDerivAt hA r s
  exact h1.unique (h2.congr_of_eventuallyEq hsr)

/-- If `A : ℝ → Matrix n n ℝ` is symmetric on a neighborhood of `t₀`, then `deriv A t₀` is
symmetric. -/
theorem isHermitian_deriv_of_eventually {n : Type*} [Finite n] {A : ℝ → Matrix n n ℝ} {t₀ : ℝ}
    (hHerm : ∀ᶠ t in 𝓝 t₀, (A t).IsHermitian) :
    (deriv A t₀).IsHermitian := by
  by_cases hdiff : DifferentiableAt ℝ A t₀
  · exact isHermitian_deriv_of_hasDerivAt hHerm (hasDerivAt_deriv_of_differentiableAt_tvs hdiff)
  · rw [deriv_zero_of_not_differentiableAt hdiff]
    exact isHermitian_zero

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Differentiating the real eigenpair equation `(A t).toEuclideanLin (u t) = lam t • u t` at
`t₀` yields `A'.toEuclideanLin (u t₀) + (A t₀).toEuclideanLin u' = lam' • u t₀ + lam t₀ • u'`. -/
theorem IsHermitian.eigenpair_hasDerivAt_eq {A : ℝ → Matrix n n ℝ} {A' : Matrix n n ℝ}
    {lam : ℝ → ℝ} {lam' : ℝ} {u : ℝ → EuclideanSpace ℝ n} {u' : EuclideanSpace ℝ n} {t₀ : ℝ}
    (heig : ∀ᶠ t in 𝓝 t₀, (A t).toEuclideanLin (u t) = lam t • u t)
    (hA : HasDerivAt A A' t₀) (hlam : HasDerivAt lam lam' t₀) (hu : HasDerivAt u u' t₀) :
    A'.toEuclideanLin (u t₀) + (A t₀).toEuclideanLin u' = lam' • u t₀ + lam t₀ • u' := by
  have hrhs : HasDerivAt (fun t ↦ lam t • u t) (lam t₀ • u' + lam' • u t₀) t₀ := hlam.smul hu
  have heq := (hasDerivAt_toEuclideanLin_apply hA hu).unique (hrhs.congr_of_eventuallyEq heig)
  rw [add_comm (lam t₀ • u') (lam' • u t₀)] at heq
  exact heq

/-- **First-Order Hadamard / Hellmann–Feynman Formula (real symmetric form)**: if `A t₀` is
symmetric, `(A t).toEuclideanLin (u t) = lam t • u t` near `t₀`, `A` has derivative `A'` at `t₀`,
`lam` and `u` are differentiable at `t₀`, and `‖u t₀‖ = 1`, then
`HasDerivAt lam ⟪u t₀, A'.toEuclideanLin (u t₀)⟫_ℝ t₀`. -/
theorem IsHermitian.hasDerivAt_eigenvalue {A : ℝ → Matrix n n ℝ} {A' : Matrix n n ℝ}
    {lam : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ n} {t₀ : ℝ}
    (hA₀ : (A t₀).IsHermitian)
    (heig : ∀ᶠ t in 𝓝 t₀, (A t).toEuclideanLin (u t) = lam t • u t)
    (hA : HasDerivAt A A' t₀) (hlam : DifferentiableAt ℝ lam t₀) (hu : DifferentiableAt ℝ u t₀)
    (hnorm : ‖u t₀‖ = 1) :
    HasDerivAt lam ⟪u t₀, A'.toEuclideanLin (u t₀)⟫_ℝ t₀ := by
  have heq := congrArg (fun w ↦ ⟪u t₀, w⟫_ℝ)
    (IsHermitian.eigenpair_hasDerivAt_eq heig hA hlam.hasDerivAt hu.hasDerivAt)
  simp only [inner_add_right, inner_smul_right] at heq
  have hsym : ⟪u t₀, (A t₀).toEuclideanLin (deriv u t₀)⟫_ℝ = lam t₀ * ⟪u t₀, deriv u t₀⟫_ℝ := by
    rw [inner_toEuclideanLin_left_of_isHermitian hA₀, heig.self_of_nhds, inner_smul_left]
    rfl
  have huu : ⟪u t₀, u t₀⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
  rw [hsym, huu, mul_one] at heq
  have hval : deriv lam t₀ = ⟪u t₀, A'.toEuclideanLin (u t₀)⟫_ℝ := by linarith
  rw [← hval]
  exact hlam.hasDerivAt

/-- Equality form of `Matrix.IsHermitian.hasDerivAt_eigenvalue` for `deriv lam t₀`. -/
theorem IsHermitian.deriv_eigenvalue_eq {A : ℝ → Matrix n n ℝ} {A' : Matrix n n ℝ}
    {lam : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ n} {t₀ : ℝ}
    (hA₀ : (A t₀).IsHermitian)
    (heig : ∀ᶠ t in 𝓝 t₀, (A t).toEuclideanLin (u t) = lam t • u t)
    (hA : HasDerivAt A A' t₀) (hlam : DifferentiableAt ℝ lam t₀) (hu : DifferentiableAt ℝ u t₀)
    (hnorm : ‖u t₀‖ = 1) :
    deriv lam t₀ = ⟪u t₀, A'.toEuclideanLin (u t₀)⟫_ℝ :=
  (hA₀.hasDerivAt_eigenvalue heig hA hlam hu hnorm).deriv

/-- **First-Order Orthogonal Eigenvector Derivative Formula**: if `A t₀` is symmetric and `v` is
an eigenvector of `A t₀` with eigenvalue `μ ≠ lam t₀`, then
`⟪v, deriv u t₀⟫_ℝ = ⟪v, A'.toEuclideanLin (u t₀)⟫_ℝ / (lam t₀ - μ)`. -/
theorem IsHermitian.inner_eigenvector_deriv_of_ne_real {A : ℝ → Matrix n n ℝ} {A' : Matrix n n ℝ}
    {lam : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ n} {t₀ : ℝ}
    (hA₀ : (A t₀).IsHermitian)
    (heig : ∀ᶠ t in 𝓝 t₀, (A t).toEuclideanLin (u t) = lam t • u t)
    (hA : HasDerivAt A A' t₀) (hlam : DifferentiableAt ℝ lam t₀) (hu : DifferentiableAt ℝ u t₀)
    {v : EuclideanSpace ℝ n} {μ : ℝ} (hv : (A t₀).toEuclideanLin v = μ • v) (hne : μ ≠ lam t₀) :
    ⟪v, deriv u t₀⟫_ℝ = ⟪v, A'.toEuclideanLin (u t₀)⟫_ℝ / (lam t₀ - μ) := by
  have hsub_ne : lam t₀ - μ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hortho : ⟪v, u t₀⟫_ℝ = 0 := by
    have hmul : (lam t₀ - μ) * ⟪v, u t₀⟫_ℝ = 0 := by
      have h1 : lam t₀ * ⟪v, u t₀⟫_ℝ = μ * ⟪v, u t₀⟫_ℝ := by
        calc lam t₀ * ⟪v, u t₀⟫_ℝ
            = ⟪v, lam t₀ • u t₀⟫_ℝ := (inner_smul_right _ _ _).symm
          _ = ⟪v, (A t₀).toEuclideanLin (u t₀)⟫_ℝ := by rw [heig.self_of_nhds]
          _ = ⟪(A t₀).toEuclideanLin v, u t₀⟫_ℝ :=
              inner_toEuclideanLin_left_of_isHermitian hA₀ _ _
          _ = ⟪μ • v, u t₀⟫_ℝ := by rw [hv]
          _ = μ * ⟪v, u t₀⟫_ℝ := by rw [inner_smul_left]; rfl
      linarith
    exact (mul_eq_zero.mp hmul).resolve_left hsub_ne
  have heq := congrArg (fun w ↦ ⟪v, w⟫_ℝ)
    (IsHermitian.eigenpair_hasDerivAt_eq heig hA hlam.hasDerivAt hu.hasDerivAt)
  simp only [inner_add_right, inner_smul_right, hortho, mul_zero, zero_add] at heq
  have hsym : ⟪v, (A t₀).toEuclideanLin (deriv u t₀)⟫_ℝ = μ * ⟪v, deriv u t₀⟫_ℝ := by
    rw [inner_toEuclideanLin_left_of_isHermitian hA₀, hv, inner_smul_left]
    rfl
  rw [hsym] at heq
  have hmul : ⟪v, deriv u t₀⟫_ℝ * (lam t₀ - μ) = ⟪v, A'.toEuclideanLin (u t₀)⟫_ℝ := by linarith
  exact eq_div_of_mul_eq hsub_ne hmul

/-- **Eigenbasis Projection of the Eigenvector Derivative**: for `j` with
`hA₀.eigenvalues j ≠ hA₀.eigenvalues i`,
`⟪e j, deriv u t₀⟫_ℝ = ⟪e j, A'.toEuclideanLin (e i)⟫_ℝ / (λ_i - λ_j)`. -/
theorem IsHermitian.inner_eigenvectorBasis_deriv_of_ne {A : ℝ → Matrix n n ℝ} {A' : Matrix n n ℝ}
    {lam : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ n} {t₀ : ℝ}
    (hA₀ : (A t₀).IsHermitian)
    (heig : ∀ᶠ t in 𝓝 t₀, (A t).toEuclideanLin (u t) = lam t • u t)
    (hA : HasDerivAt A A' t₀) (hlam : DifferentiableAt ℝ lam t₀) (hu : DifferentiableAt ℝ u t₀)
    {i j : n} (hu₀ : u t₀ = hA₀.eigenvectorBasis i) (hlam₀ : lam t₀ = hA₀.eigenvalues i)
    (hne : hA₀.eigenvalues j ≠ hA₀.eigenvalues i) :
    ⟪hA₀.eigenvectorBasis j, deriv u t₀⟫_ℝ =
      ⟪hA₀.eigenvectorBasis j, A'.toEuclideanLin (hA₀.eigenvectorBasis i)⟫_ℝ /
        (hA₀.eigenvalues i - hA₀.eigenvalues j) := by
  have hvj := hA₀.toEuclideanLin_eigenvectorBasis j
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hvj
  have h := hA₀.inner_eigenvector_deriv_of_ne_real heig hA hlam hu hvj (hlam₀ ▸ hne)
  rwa [hu₀, hlam₀] at h

/-- **First-Order Eigenvector Derivative Expansion**: for a normalized differentiable eigenpair
branch at a simple eigenvalue `hA₀.eigenvalues i`,
`deriv u t₀ = ∑ j ≠ i, (⟪e j, A'.toEuclideanLin (e i)⟫_ℝ / (λ_i - λ_j)) • e j`. -/
theorem IsHermitian.deriv_eigenvector_eq_sum {A : ℝ → Matrix n n ℝ} {A' : Matrix n n ℝ}
    {lam : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ n} {t₀ : ℝ}
    (hA₀ : (A t₀).IsHermitian)
    (heig : ∀ᶠ t in 𝓝 t₀, (A t).toEuclideanLin (u t) = lam t • u t)
    (hnorm : ∀ᶠ t in 𝓝 t₀, ‖u t‖ = 1)
    (hA : HasDerivAt A A' t₀) (hlam : DifferentiableAt ℝ lam t₀) (hu : DifferentiableAt ℝ u t₀)
    {i : n} (hu₀ : u t₀ = hA₀.eigenvectorBasis i) (hlam₀ : lam t₀ = hA₀.eigenvalues i)
    (hsimple : ∀ j ≠ i, hA₀.eigenvalues j ≠ hA₀.eigenvalues i) :
    deriv u t₀ = ∑ j ∈ Finset.univ.erase i,
      (⟪hA₀.eigenvectorBasis j, A'.toEuclideanLin (hA₀.eigenvectorBasis i)⟫_ℝ /
        (hA₀.eigenvalues i - hA₀.eigenvalues j)) • hA₀.eigenvectorBasis j := by
  set e := hA₀.eigenvectorBasis
  have hortho_i : ⟪e i, deriv u t₀⟫_ℝ = 0 := by
    rw [← hu₀]
    exact inner_deriv_eq_zero_of_norm_eq_one hnorm hu.hasDerivAt
  rw [← e.sum_repr' (deriv u t₀), ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    hortho_i, zero_smul, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hA₀.inner_eigenvectorBasis_deriv_of_ne heig hA hlam hu hu₀ hlam₀
    (hsimple j (Finset.ne_of_mem_erase hj))]

end FirstOrderVariation

/-! ### Second-Order Rayleigh–Schrödinger Variation and Combined Bundle -/

section SecondOrderVariation

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma hasDerivAt_second_eigenpair_eq {A A' : ℝ → Matrix n n ℝ} {A'' : Matrix n n ℝ}
    {lam lam' : ℝ → ℝ} {lam'' : ℝ} {u u' : ℝ → EuclideanSpace ℝ n} {u'' : EuclideanSpace ℝ n}
    {t₀ : ℝ}
    (heig : ∀ᶠ t in 𝓝 t₀, (A t).toEuclideanLin (u t) = lam t • u t)
    (hA : ∀ᶠ t in 𝓝 t₀, HasDerivAt A (A' t) t) (hA' : HasDerivAt A' A'' t₀)
    (hlam : ∀ᶠ t in 𝓝 t₀, HasDerivAt lam (lam' t) t) (hlam' : HasDerivAt lam' lam'' t₀)
    (hu : ∀ᶠ t in 𝓝 t₀, HasDerivAt u (u' t) t) (hu' : HasDerivAt u' u'' t₀) :
    A''.toEuclideanLin (u t₀) + (2 : ℝ) • (A' t₀).toEuclideanLin (u' t₀) +
        (A t₀).toEuclideanLin u'' =
      lam'' • u t₀ + (2 : ℝ) • (lam' t₀ • u' t₀) + lam t₀ • u'' := by
  have hev : ∀ᶠ t in 𝓝 t₀,
      (A' t).toEuclideanLin (u t) + (A t).toEuclideanLin (u' t) =
        lam' t • u t + lam t • u' t := by
    filter_upwards [heig.eventually_nhds, hA, hlam, hu] with t ht hAt hlamt hut
    exact IsHermitian.eigenpair_hasDerivAt_eq ht hAt hlamt hut
  have hlhs := (hasDerivAt_toEuclideanLin_apply hA' hu.self_of_nhds).add
    (hasDerivAt_toEuclideanLin_apply hA.self_of_nhds hu')
  have hrhs := ((hlam'.smul hu.self_of_nhds).add
    (hlam.self_of_nhds.smul hu')).congr_of_eventuallyEq hev
  have heq := hlhs.unique hrhs
  rw [two_smul, two_smul]
  abel_nf at heq ⊢
  exact heq

/-- **Second-Order Rayleigh–Schrödinger Formula (`HasDerivAt` / value form)**: for a twice-
differentiable eigenpair `(lam, u)` at a simple eigenvalue `hA₀.eigenvalues i` of a matrix curve
`A` such that both `A t₀` and `A' t₀` are symmetric (`IsHermitian`),
`lam'' = ⟪e i, A''.toEuclideanLin (e i)⟫_ℝ +`
`2 * ∑ j ≠ i, ⟪e j, (A' t₀).toEuclideanLin (e i)⟫_ℝ ^ 2 / (λ_i - λ_j)`. -/
theorem IsHermitian.secondDeriv_eigenvalue_eq {A A' : ℝ → Matrix n n ℝ} {A'' : Matrix n n ℝ}
    {lam lam' : ℝ → ℝ} {lam'' : ℝ} {u u' : ℝ → EuclideanSpace ℝ n} {u'' : EuclideanSpace ℝ n}
    {t₀ : ℝ} (hA₀ : (A t₀).IsHermitian) (hA'Herm : (A' t₀).IsHermitian)
    (heig : ∀ᶠ t in 𝓝 t₀, (A t).toEuclideanLin (u t) = lam t • u t)
    (hA : ∀ᶠ t in 𝓝 t₀, HasDerivAt A (A' t) t) (hA' : HasDerivAt A' A'' t₀)
    (hlam : ∀ᶠ t in 𝓝 t₀, HasDerivAt lam (lam' t) t) (hlam' : HasDerivAt lam' lam'' t₀)
    (hu : ∀ᶠ t in 𝓝 t₀, HasDerivAt u (u' t) t) (hu' : HasDerivAt u' u'' t₀)
    {i : n} (hu₀ : u t₀ = hA₀.eigenvectorBasis i) (hlam₀ : lam t₀ = hA₀.eigenvalues i)
    (hsimple : ∀ j ≠ i, hA₀.eigenvalues j ≠ hA₀.eigenvalues i) :
    lam'' = ⟪hA₀.eigenvectorBasis i, A''.toEuclideanLin (hA₀.eigenvectorBasis i)⟫_ℝ +
      2 * ∑ j ∈ Finset.univ.erase i,
        ⟪hA₀.eigenvectorBasis j, (A' t₀).toEuclideanLin (hA₀.eigenvectorBasis i)⟫_ℝ ^ 2 /
          (hA₀.eigenvalues i - hA₀.eigenvalues j) := by
  set e := hA₀.eigenvectorBasis
  have h2 := congrArg (fun w ↦ ⟪e i, w⟫_ℝ)
    (hasDerivAt_second_eigenpair_eq heig hA hA' hlam hlam' hu hu')
  simp only [inner_add_right, inner_smul_right, hu₀] at h2
  have hei_ei : ⟪e i, e i⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow]
  have hei_Au'' : ⟪e i, (A t₀).toEuclideanLin u''⟫_ℝ = lam t₀ * ⟪e i, u''⟫_ℝ := by
    have hvi := hA₀.toEuclideanLin_eigenvectorBasis i
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hvi
    rw [inner_toEuclideanLin_left_of_isHermitian hA₀, hvi, inner_smul_left, hlam₀]
    rfl
  rw [hei_ei, mul_one, hei_Au''] at h2
  have hnorm₀ : ‖u t₀‖ = 1 := by rw [hu₀]; exact e.orthonormal.1 i
  have hfirst_da := hA₀.hasDerivAt_eigenvalue heig hA.self_of_nhds
    hlam.self_of_nhds.differentiableAt hu.self_of_nhds.differentiableAt hnorm₀
  have hfirst : lam' t₀ = ⟪e i, (A' t₀).toEuclideanLin (e i)⟫_ℝ := by
    rw [← hu₀]
    exact hlam.self_of_nhds.unique hfirst_da
  have hparseval : ⟪e i, (A' t₀).toEuclideanLin (u' t₀)⟫_ℝ =
      lam' t₀ * ⟪e i, u' t₀⟫_ℝ + ∑ j ∈ Finset.univ.erase i,
        ⟪e j, (A' t₀).toEuclideanLin (e i)⟫_ℝ ^ 2 /
          (hA₀.eigenvalues i - hA₀.eigenvalues j) := by
    rw [inner_toEuclideanLin_left_of_isHermitian hA'Herm,
      ← e.sum_inner_mul_inner ((A' t₀).toEuclideanLin (e i)) (u' t₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : ⟪(A' t₀).toEuclideanLin (e i), e i⟫_ℝ * ⟪e i, u' t₀⟫_ℝ =
        lam' t₀ * ⟪e i, u' t₀⟫_ℝ := by
      rw [real_inner_comm, hfirst]
    have hoff : ∑ j ∈ Finset.univ.erase i,
        ⟪(A' t₀).toEuclideanLin (e i), e j⟫_ℝ * ⟪e j, u' t₀⟫_ℝ =
      ∑ j ∈ Finset.univ.erase i,
        ⟪e j, (A' t₀).toEuclideanLin (e i)⟫_ℝ ^ 2 /
          (hA₀.eigenvalues i - hA₀.eigenvalues j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : hA₀.eigenvalues j ≠ hA₀.eigenvalues i :=
        hsimple j (Finset.ne_of_mem_erase hj)
      have hdu := hA₀.inner_eigenvectorBasis_deriv_of_ne heig hA.self_of_nhds
        hlam.self_of_nhds.differentiableAt hu.self_of_nhds.differentiableAt hu₀ hlam₀ hne
      rw [hu.self_of_nhds.deriv] at hdu
      rw [hdu, real_inner_comm ((A' t₀).toEuclideanLin (e i)) (e j), mul_div_assoc', sq]
    rw [hdiag, hoff]
  rw [hparseval] at h2
  linarith

/-- **Second-Order Rayleigh–Schrödinger Derivative Formula (`HasDerivAt (deriv lam)`)**: if
`A t₀` and `A' t₀` are symmetric, `(A t).toEuclideanLin (u t) = lam t • u t` near `t₀`, `A` has
derivative `A'` near `t₀` and `A'` has derivative `A''` at `t₀`, `lam, u` are differentiable near
`t₀` and `deriv lam, deriv u` are differentiable at `t₀`, then
`HasDerivAt (deriv lam)` holds with value
`⟪e i, A''.toEuclideanLin (e i)⟫_ℝ + 2 * ∑ j ≠ i, ⟪e j, (A' t₀).toEuclideanLin (e i)⟫_ℝ ^ 2 /`
`(λ_i - λ_j)`. -/
theorem IsHermitian.hasDerivAt_deriv_eigenvalue {A A' : ℝ → Matrix n n ℝ} {A'' : Matrix n n ℝ}
    {lam : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ n} {t₀ : ℝ}
    (hA₀ : (A t₀).IsHermitian) (hA'Herm : (A' t₀).IsHermitian)
    (heig : ∀ᶠ t in 𝓝 t₀, (A t).toEuclideanLin (u t) = lam t • u t)
    (hA : ∀ᶠ t in 𝓝 t₀, HasDerivAt A (A' t) t) (hA' : HasDerivAt A' A'' t₀)
    (hlam : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ lam t) (hlam' : DifferentiableAt ℝ (deriv lam) t₀)
    (hu : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ u t) (hu' : DifferentiableAt ℝ (deriv u) t₀)
    {i : n} (hu₀ : u t₀ = hA₀.eigenvectorBasis i) (hlam₀ : lam t₀ = hA₀.eigenvalues i)
    (hsimple : ∀ j ≠ i, hA₀.eigenvalues j ≠ hA₀.eigenvalues i) :
    HasDerivAt (deriv lam)
      (⟪hA₀.eigenvectorBasis i, A''.toEuclideanLin (hA₀.eigenvectorBasis i)⟫_ℝ +
        2 * ∑ j ∈ Finset.univ.erase i,
          ⟪hA₀.eigenvectorBasis j, (A' t₀).toEuclideanLin (hA₀.eigenvectorBasis i)⟫_ℝ ^ 2 /
            (hA₀.eigenvalues i - hA₀.eigenvalues j)) t₀ := by
  have heq := hA₀.secondDeriv_eigenvalue_eq hA'Herm heig hA hA'
    (hlam.mono fun _ h ↦ h.hasDerivAt) hlam'.hasDerivAt
    (hu.mono fun _ h ↦ h.hasDerivAt) hu'.hasDerivAt hu₀ hlam₀ hsimple
  rw [← heq]
  exact hlam'.hasDerivAt

/-- `ContDiffAt ℝ 2` version of `Matrix.IsHermitian.hasDerivAt_deriv_eigenvalue` expressed
directly in terms of `deriv A t₀` and `deriv (deriv A) t₀`. -/
theorem IsHermitian.hasDerivAt_deriv_eigenvalue_of_contDiffAt {A : ℝ → Matrix n n ℝ}
    {lam : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ n} {t₀ : ℝ}
    (hA₀ : (A t₀).IsHermitian) (hA'Herm : (deriv A t₀).IsHermitian)
    (hA : ∀ r s, ContDiffAt ℝ 2 (fun t ↦ A t r s) t₀)
    (hlam : ContDiffAt ℝ 2 lam t₀) (hu : ContDiffAt ℝ 2 u t₀)
    (heig : ∀ᶠ t in 𝓝 t₀, (A t).toEuclideanLin (u t) = lam t • u t)
    {i : n} (hu₀ : u t₀ = hA₀.eigenvectorBasis i) (hlam₀ : lam t₀ = hA₀.eigenvalues i)
    (hsimple : ∀ j ≠ i, hA₀.eigenvalues j ≠ hA₀.eigenvalues i) :
    HasDerivAt (deriv lam)
      (⟪hA₀.eigenvectorBasis i,
          (deriv (deriv A) t₀).toEuclideanLin (hA₀.eigenvectorBasis i)⟫_ℝ +
        2 * ∑ j ∈ Finset.univ.erase i,
          ⟪hA₀.eigenvectorBasis j,
              (deriv A t₀).toEuclideanLin (hA₀.eigenvectorBasis i)⟫_ℝ ^ 2 /
            (hA₀.eigenvalues i - hA₀.eigenvalues j)) t₀ := by
  obtain ⟨-, hA'', hA_ev⟩ := matrix_contDiffAt_two_helpers hA
  obtain ⟨-, hlam', hlam_ev⟩ := contDiffAt_two_deriv_and_eventually_diff hlam
  obtain ⟨-, hu', hu_ev⟩ := contDiffAt_two_deriv_and_eventually_diff hu
  exact hA₀.hasDerivAt_deriv_eigenvalue hA'Herm heig hA_ev hA'' hlam_ev hlam' hu_ev hu'
    hu₀ hlam₀ hsimple

/-- Second-order Rayleigh–Schrödinger formula for a curve of symmetric matrices
`∀ᶠ t in 𝓝 t₀, (A t).IsHermitian`. -/
theorem hasDerivAt_deriv_eigenvalue_of_eventually_isHermitian {A : ℝ → Matrix n n ℝ}
    {lam : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ n} {t₀ : ℝ}
    (hHerm : ∀ᶠ t in 𝓝 t₀, (A t).IsHermitian)
    (hA : ∀ r s, ContDiffAt ℝ 2 (fun t ↦ A t r s) t₀)
    (hlam : ContDiffAt ℝ 2 lam t₀) (hu : ContDiffAt ℝ 2 u t₀)
    (heig : ∀ᶠ t in 𝓝 t₀, (A t).toEuclideanLin (u t) = lam t • u t)
    {i : n} (hu₀ : u t₀ = hHerm.self_of_nhds.eigenvectorBasis i)
    (hlam₀ : lam t₀ = hHerm.self_of_nhds.eigenvalues i)
    (hsimple : ∀ j ≠ i, hHerm.self_of_nhds.eigenvalues j ≠ hHerm.self_of_nhds.eigenvalues i) :
    HasDerivAt (deriv lam)
      (⟪hHerm.self_of_nhds.eigenvectorBasis i,
          (deriv (deriv A) t₀).toEuclideanLin (hHerm.self_of_nhds.eigenvectorBasis i)⟫_ℝ +
        2 * ∑ j ∈ Finset.univ.erase i,
          ⟪hHerm.self_of_nhds.eigenvectorBasis j,
              (deriv A t₀).toEuclideanLin (hHerm.self_of_nhds.eigenvectorBasis i)⟫_ℝ ^ 2 /
            (hHerm.self_of_nhds.eigenvalues i - hHerm.self_of_nhds.eigenvalues j)) t₀ :=
  hHerm.self_of_nhds.hasDerivAt_deriv_eigenvalue_of_contDiffAt
    (isHermitian_deriv_of_eventually hHerm) hA hlam hu heig hu₀ hlam₀ hsimple

/-- **Combined Simple-Eigenvalue $C^k$ ($k \ge 2$) Perturbation Bundle**: given
`A : ℝ → Matrix n n ℝ` which is `C^k` (`2 ≤ k`) at `t₀` with `A t₀` and `deriv A t₀` symmetric
and a simple eigenvalue `hA₀.eigenvalues i`, constructs `C^k` normalized eigenpair branches
`(u, lam)` satisfying all local eigenpair properties together with the first-order
Hellmann–Feynman derivative, orthogonal eigenvector derivatives, and second-order
Rayleigh–Schrödinger formula at `t₀`. -/
theorem IsHermitian.exists_contDiffAt_eigenpair_and_secondDeriv_of_le {k : WithTop ℕ∞}
    (hk : 2 ≤ k) {A : ℝ → Matrix n n ℝ} {t₀ : ℝ}
    (hA₀ : (A t₀).IsHermitian) (hA'Herm : (deriv A t₀).IsHermitian)
    (hA : ∀ r s, ContDiffAt ℝ k (fun t ↦ A t r s) t₀) {i : n}
    (hsimple : ∀ j ≠ i, hA₀.eigenvalues j ≠ hA₀.eigenvalues i) :
    ∃ (u : ℝ → EuclideanSpace ℝ n) (lam : ℝ → ℝ),
      ContDiffAt ℝ k u t₀ ∧
      ContDiffAt ℝ k lam t₀ ∧
      u t₀ = hA₀.eigenvectorBasis i ∧
      lam t₀ = hA₀.eigenvalues i ∧
      (∀ᶠ t in 𝓝 t₀, (A t).toEuclideanLin (u t) = lam t • u t) ∧
      (∀ᶠ t in 𝓝 t₀, ‖u t‖ = 1) ∧
      HasDerivAt lam
        ⟪hA₀.eigenvectorBasis i, (deriv A t₀).toEuclideanLin (hA₀.eigenvectorBasis i)⟫_ℝ t₀ ∧
      (∀ j ≠ i, ⟪hA₀.eigenvectorBasis j, deriv u t₀⟫_ℝ =
        ⟪hA₀.eigenvectorBasis j, (deriv A t₀).toEuclideanLin (hA₀.eigenvectorBasis i)⟫_ℝ /
          (hA₀.eigenvalues i - hA₀.eigenvalues j)) ∧
      HasDerivAt (deriv lam)
        (⟪hA₀.eigenvectorBasis i,
            (deriv (deriv A) t₀).toEuclideanLin (hA₀.eigenvectorBasis i)⟫_ℝ +
          2 * ∑ j ∈ Finset.univ.erase i,
            ⟪hA₀.eigenvectorBasis j,
                (deriv A t₀).toEuclideanLin (hA₀.eigenvectorBasis i)⟫_ℝ ^ 2 /
              (hA₀.eigenvalues i - hA₀.eigenvalues j)) t₀ := by
  have hk1 : (1 : WithTop ℕ∞) ≤ k := le_trans (by norm_num) hk
  obtain ⟨u, lam, hu_cd, hlam_cd, hu₀, hlam₀, heig, hnorm⟩ :=
    hA₀.exists_contDiffAt_eigenpair hk1 hA hsimple
  have hA2 : ∀ r s, ContDiffAt ℝ 2 (fun t ↦ A t r s) t₀ :=
    fun r s ↦ (hA r s).of_le hk
  have hu2 : ContDiffAt ℝ 2 u t₀ := hu_cd.of_le hk
  have hlam2 : ContDiffAt ℝ 2 lam t₀ := hlam_cd.of_le hk
  obtain ⟨hA_da, -, -⟩ := matrix_contDiffAt_two_helpers hA2
  have hlam_diff : DifferentiableAt ℝ lam t₀ := hlam2.differentiableAt (by norm_num)
  have hu_diff : DifferentiableAt ℝ u t₀ := hu2.differentiableAt (by norm_num)
  refine ⟨u, lam, hu_cd, hlam_cd, hu₀, hlam₀, heig, hnorm, ?_, ?_, ?_⟩
  · have h1 := hA₀.hasDerivAt_eigenvalue heig hA_da hlam_diff hu_diff hnorm.self_of_nhds
    rwa [hu₀] at h1
  · intro j hj
    exact hA₀.inner_eigenvectorBasis_deriv_of_ne heig hA_da hlam_diff hu_diff hu₀ hlam₀
      (hsimple j hj)
  · exact hA₀.hasDerivAt_deriv_eigenvalue_of_contDiffAt hA'Herm hA2 hlam2 hu2 heig hu₀ hlam₀
      hsimple

/-- **Combined Simple-Eigenvalue $C^2$ Perturbation Bundle**: `k = 2` specialization of
`Matrix.IsHermitian.exists_contDiffAt_eigenpair_and_secondDeriv_of_le`. -/
theorem IsHermitian.exists_contDiffAt_eigenpair_and_secondDeriv {A : ℝ → Matrix n n ℝ} {t₀ : ℝ}
    (hA₀ : (A t₀).IsHermitian) (hA'Herm : (deriv A t₀).IsHermitian)
    (hA : ∀ r s, ContDiffAt ℝ 2 (fun t ↦ A t r s) t₀) {i : n}
    (hsimple : ∀ j ≠ i, hA₀.eigenvalues j ≠ hA₀.eigenvalues i) :
    ∃ (u : ℝ → EuclideanSpace ℝ n) (lam : ℝ → ℝ),
      ContDiffAt ℝ 2 u t₀ ∧
      ContDiffAt ℝ 2 lam t₀ ∧
      u t₀ = hA₀.eigenvectorBasis i ∧
      lam t₀ = hA₀.eigenvalues i ∧
      (∀ᶠ t in 𝓝 t₀, (A t).toEuclideanLin (u t) = lam t • u t) ∧
      (∀ᶠ t in 𝓝 t₀, ‖u t‖ = 1) ∧
      HasDerivAt lam
        ⟪hA₀.eigenvectorBasis i, (deriv A t₀).toEuclideanLin (hA₀.eigenvectorBasis i)⟫_ℝ t₀ ∧
      (∀ j ≠ i, ⟪hA₀.eigenvectorBasis j, deriv u t₀⟫_ℝ =
        ⟪hA₀.eigenvectorBasis j, (deriv A t₀).toEuclideanLin (hA₀.eigenvectorBasis i)⟫_ℝ /
          (hA₀.eigenvalues i - hA₀.eigenvalues j)) ∧
      HasDerivAt (deriv lam)
        (⟪hA₀.eigenvectorBasis i,
            (deriv (deriv A) t₀).toEuclideanLin (hA₀.eigenvectorBasis i)⟫_ℝ +
          2 * ∑ j ∈ Finset.univ.erase i,
            ⟪hA₀.eigenvectorBasis j,
                (deriv A t₀).toEuclideanLin (hA₀.eigenvectorBasis i)⟫_ℝ ^ 2 /
              (hA₀.eigenvalues i - hA₀.eigenvalues j)) t₀ :=
  hA₀.exists_contDiffAt_eigenpair_and_secondDeriv_of_le le_rfl hA'Herm hA hsimple

/-- Convenience form of `Matrix.IsHermitian.exists_contDiffAt_eigenpair_and_secondDeriv` assuming
symmetry on a neighborhood `∀ᶠ t in 𝓝 t₀, (A t).IsHermitian`. -/
theorem exists_contDiffAt_eigenpair_and_secondDeriv_of_eventually {A : ℝ → Matrix n n ℝ} {t₀ : ℝ}
    (hHerm : ∀ᶠ t in 𝓝 t₀, (A t).IsHermitian)
    (hA : ∀ r s, ContDiffAt ℝ 2 (fun t ↦ A t r s) t₀) {i : n}
    (hsimple : ∀ j ≠ i, hHerm.self_of_nhds.eigenvalues j ≠ hHerm.self_of_nhds.eigenvalues i) :
    ∃ (u : ℝ → EuclideanSpace ℝ n) (lam : ℝ → ℝ),
      ContDiffAt ℝ 2 u t₀ ∧
      ContDiffAt ℝ 2 lam t₀ ∧
      u t₀ = hHerm.self_of_nhds.eigenvectorBasis i ∧
      lam t₀ = hHerm.self_of_nhds.eigenvalues i ∧
      (∀ᶠ t in 𝓝 t₀, (A t).toEuclideanLin (u t) = lam t • u t) ∧
      (∀ᶠ t in 𝓝 t₀, ‖u t‖ = 1) ∧
      HasDerivAt lam
        ⟪hHerm.self_of_nhds.eigenvectorBasis i,
            (deriv A t₀).toEuclideanLin (hHerm.self_of_nhds.eigenvectorBasis i)⟫_ℝ t₀ ∧
      (∀ j ≠ i, ⟪hHerm.self_of_nhds.eigenvectorBasis j, deriv u t₀⟫_ℝ =
        ⟪hHerm.self_of_nhds.eigenvectorBasis j,
            (deriv A t₀).toEuclideanLin (hHerm.self_of_nhds.eigenvectorBasis i)⟫_ℝ /
          (hHerm.self_of_nhds.eigenvalues i - hHerm.self_of_nhds.eigenvalues j)) ∧
      HasDerivAt (deriv lam)
        (⟪hHerm.self_of_nhds.eigenvectorBasis i,
            (deriv (deriv A) t₀).toEuclideanLin (hHerm.self_of_nhds.eigenvectorBasis i)⟫_ℝ +
          2 * ∑ j ∈ Finset.univ.erase i,
            ⟪hHerm.self_of_nhds.eigenvectorBasis j,
                (deriv A t₀).toEuclideanLin (hHerm.self_of_nhds.eigenvectorBasis i)⟫_ℝ ^ 2 /
              (hHerm.self_of_nhds.eigenvalues i - hHerm.self_of_nhds.eigenvalues j)) t₀ :=
  hHerm.self_of_nhds.exists_contDiffAt_eigenpair_and_secondDeriv
    (isHermitian_deriv_of_eventually hHerm) hA hsimple

end SecondOrderVariation

/-! ### Non-Trivial `2 × 2` Witness and Degenerate Counterexamples -/

section SimpleEigenpairWitnesses

private def twoByTwoCurve (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(4 : ℝ), 2 * t], ![2 * t, 1]]

private lemma twoByTwoCurve_contDiff (r s : Fin 2) :
    ContDiff ℝ 2 (fun t ↦ twoByTwoCurve t r s) := by
  fin_cases r <;> fin_cases s
  · simpa [twoByTwoCurve] using contDiff_const
  · simpa [twoByTwoCurve] using contDiff_const.mul contDiff_id
  · simpa [twoByTwoCurve] using contDiff_const.mul contDiff_id
  · simpa [twoByTwoCurve] using contDiff_const

private lemma twoByTwoCurve_deriv_zero :
    deriv twoByTwoCurve 0 = Matrix.of ![![(0 : ℝ), 2], ![2, 0]] := by
  have h : HasDerivAt twoByTwoCurve (Matrix.of ![![(0 : ℝ), 2], ![2, 0]]) 0 := by
    refine hasDerivAt_of_entrywise fun r s ↦ ?_
    fin_cases r <;> fin_cases s
    · simpa [twoByTwoCurve] using hasDerivAt_const (0 : ℝ) (4 : ℝ)
    · simpa [twoByTwoCurve] using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
    · simpa [twoByTwoCurve] using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
    · simpa [twoByTwoCurve] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  exact deriv_eq_of_hasDerivAt_tvs h

private lemma twoByTwoCurve_second_deriv_zero :
    deriv (deriv twoByTwoCurve) 0 = 0 := by
  have hev : deriv twoByTwoCurve = fun _ : ℝ ↦ Matrix.of ![![(0 : ℝ), 2], ![2, 0]] := by
    ext t r s
    have h : HasDerivAt twoByTwoCurve (Matrix.of ![![(0 : ℝ), 2], ![2, 0]]) t := by
      refine hasDerivAt_of_entrywise fun a b ↦ ?_
      fin_cases a <;> fin_cases b
      · simpa [twoByTwoCurve] using hasDerivAt_const t (4 : ℝ)
      · simpa [twoByTwoCurve] using (hasDerivAt_id t).const_mul (2 : ℝ)
      · simpa [twoByTwoCurve] using (hasDerivAt_id t).const_mul (2 : ℝ)
      · simpa [twoByTwoCurve] using hasDerivAt_const t (1 : ℝ)
    rw [deriv_eq_of_hasDerivAt_tvs h]
  rw [hev]
  exact deriv_eq_of_hasDerivAt_tvs
    (hasDerivAt_of_entrywise fun _ _ ↦ hasDerivAt_const (0 : ℝ) _)

private lemma twoByTwoCurve_zero_eq_diagonal :
    twoByTwoCurve 0 = Matrix.diagonal ![(4 : ℝ), 1] := by
  ext r s
  fin_cases r <;> fin_cases s <;> simp [twoByTwoCurve]

private lemma finset_univ_card_fin2 :
    ({0, 1} : Finset (Fin (Fintype.card (Fin 2)))) = Finset.univ := by
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  have hne : (0 : Fin (Fintype.card (Fin 2))) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [Fintype.card_fin] at hv
  rw [Finset.card_pair hne, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]

private lemma fin2_eigenvalues₀_eq_max_min {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsHermitian) {a b : ℝ} (hroots : M.charpoly.roots = {a, b}) :
    hM.eigenvalues₀ 0 = max a b ∧ hM.eigenvalues₀ 1 = min a b := by
  have hs := hM.roots_charpoly_eq_eigenvalues₀
  rw [hroots, ← finset_univ_card_fin2] at hs
  have hpair : ({a, b} : Multiset ℝ) = {hM.eigenvalues₀ 0, hM.eigenvalues₀ 1} := by
    simpa [RCLike.ofReal_real_eq_id] using hs
  have hanti : hM.eigenvalues₀ 1 ≤ hM.eigenvalues₀ 0 :=
    hM.eigenvalues₀_antitone (Fin.zero_le 1)
  have ha : a ∈ ({hM.eigenvalues₀ 0, hM.eigenvalues₀ 1} : Multiset ℝ) :=
    hpair ▸ Multiset.mem_cons_self a {b}
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.cons_inj_right,
      Multiset.singleton_inj] at hpair
    subst hpair
    exact ⟨(max_eq_left hanti).symm, (min_eq_right hanti).symm⟩
  · rw [Multiset.pair_comm (hM.eigenvalues₀ 0) (hM.eigenvalues₀ 1), Multiset.insert_eq_cons,
      Multiset.insert_eq_cons, Multiset.cons_inj_right, Multiset.singleton_inj] at hpair
    subst hpair
    exact ⟨(max_eq_right hanti).symm, (min_eq_left hanti).symm⟩

/-- Concrete `2 × 2` witness on `A(t) = ![![4, 2 * t], ![2 * t, 1]]` at `t₀ = 0`: the top simple
eigenvalue `4` (paired with `1`) admits a `C^2` normalized eigenpair branch `(u, lam)` near `0`
satisfying `lam 0 = 4`, `deriv lam 0 = 0`, `deriv (deriv lam) 0 = 8 / 3`, and agreeing locally
with `(5 + √(9 + 16 t²)) / 2`. -/
theorem simpleEigenpair_twoByTwo_witness :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Matrix.of ![![4, 2 * t], ![2 * t, 1]]
    let hA₀ : (A 0).IsHermitian :=
      isHermitian_iff_isSymm.mpr (by ext r s; fin_cases r <;> fin_cases s <;> rfl)
    ∃ (i : Fin 2) (u : ℝ → EuclideanSpace ℝ (Fin 2)) (lam : ℝ → ℝ),
      hA₀.eigenvalues i = 4 ∧
      (∀ j ≠ i, hA₀.eigenvalues j = 1) ∧
      ContDiffAt ℝ 2 u 0 ∧
      ContDiffAt ℝ 2 lam 0 ∧
      u 0 = hA₀.eigenvectorBasis i ∧
      lam 0 = 4 ∧
      (∀ᶠ t in 𝓝 0, (A t).toEuclideanLin (u t) = lam t • u t) ∧
      (∀ᶠ t in 𝓝 0, ‖u t‖ = 1) ∧
      deriv lam 0 = 0 ∧
      deriv (deriv lam) 0 = 8 / 3 ∧
      lam =ᶠ[𝓝 0] fun t ↦ (5 + Real.sqrt (9 + 16 * t ^ 2)) / 2 := by
  intro A hA₀
  have hchar : (A 0).charpoly =
      (Polynomial.X - Polynomial.C (4 : ℝ)) * (Polynomial.X - Polynomial.C (1 : ℝ)) := by
    rw [show A 0 = Matrix.diagonal ![(4 : ℝ), 1] from twoByTwoCurve_zero_eq_diagonal,
      Matrix.charpoly_diagonal, Fin.prod_univ_two]
    rfl
  have hroots : (A 0).charpoly.roots = {(4 : ℝ), 1} := by
    rw [hchar, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero 4) (Polynomial.X_sub_C_ne_zero 1)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  obtain ⟨heig0, heig1⟩ := fin2_eigenvalues₀_eq_max_min hA₀ hroots
  norm_num at heig0 heig1
  let σ : Fin 2 ≃ Fin (Fintype.card (Fin 2)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin 2)).symm
  let i : Fin 2 := σ.symm 0
  have hi : hA₀.eigenvalues i = 4 := by
    change hA₀.eigenvalues₀ (σ (σ.symm 0)) = 4
    simp [heig0]
  have hj : ∀ j ≠ i, hA₀.eigenvalues j = 1 := by
    intro j hji
    have hne : σ j ≠ 0 := by
      intro h0
      exact hji (σ.injective (h0.trans (σ.apply_symm_apply 0).symm))
    have hmem : σ j ∈ ({0, 1} : Finset (Fin (Fintype.card (Fin 2)))) :=
      finset_univ_card_fin2.symm ▸ Finset.mem_univ (σ j)
    have hσj : σ j = 1 :=
      Finset.mem_singleton.mp ((Finset.mem_insert.mp hmem).resolve_left hne)
    change hA₀.eigenvalues₀ (σ j) = 1
    rw [hσj, heig1]
  have hsimple : ∀ j ≠ i, hA₀.eigenvalues j ≠ hA₀.eigenvalues i := fun j hji ↦ by
    rw [hj j hji, hi]; norm_num
  have hA_cd : ∀ r s, ContDiffAt ℝ 2 (fun t ↦ A t r s) 0 := fun r s ↦
    (twoByTwoCurve_contDiff r s).contDiffAt
  obtain ⟨u, lam, hu_cd, hlam_cd, hu₀, hlam₀, heig, hnorm, hd1, -, hd2⟩ :=
    hA₀.exists_contDiffAt_eigenpair_and_secondDeriv (by
      rw [show deriv A 0 = deriv twoByTwoCurve 0 from rfl,
        twoByTwoCurve_deriv_zero, isHermitian_iff_isSymm]
      ext r s
      fin_cases r <;> fin_cases s <;> rfl) hA_cd hsimple
  -- Characterize the eigenvector basis at `t₀ = 0`.
  have hA0_00 : A 0 0 0 = 4 := by simp [A]
  have hA0_01 : A 0 0 1 = 0 := by simp [A]
  have hA0_10 : A 0 1 0 = 0 := by simp [A]
  have hA0_11 : A 0 1 1 = 1 := by simp [A]
  have hei_coord1 : (hA₀.eigenvectorBasis i) 1 = 0 := by
    have hmul := hA₀.toEuclideanLin_eigenvectorBasis i
    simp only [RCLike.ofReal_real_eq_id, id_eq, hi] at hmul
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hmul
    change (A 0 *ᵥ (hA₀.eigenvectorBasis i).ofLp) 1 = 4 * (hA₀.eigenvectorBasis i) 1 at h1
    simp only [mulVec, dotProduct, Fin.sum_univ_two, hA0_10, hA0_11, zero_mul, one_mul,
      zero_add] at h1
    linarith
  have hei_sq0 : (hA₀.eigenvectorBasis i 0) ^ 2 = 1 := by
    have hnorm_i : ‖hA₀.eigenvectorBasis i‖ ^ 2 = 1 := by
      rw [hA₀.eigenvectorBasis.orthonormal.1 i, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hnorm_i
    simp only [Real.norm_eq_abs, sq_abs, hei_coord1, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero] at hnorm_i
    exact hnorm_i
  have hj_vec : ∀ j ≠ i, (hA₀.eigenvectorBasis j) 0 = 0 ∧ (hA₀.eigenvectorBasis j 1) ^ 2 = 1 := by
    intro j hji
    have hmul := hA₀.toEuclideanLin_eigenvectorBasis j
    simp only [RCLike.ofReal_real_eq_id, id_eq, hj j hji, one_smul] at hmul
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hmul
    change (A 0 *ᵥ (hA₀.eigenvectorBasis j).ofLp) 0 = (hA₀.eigenvectorBasis j) 0 at h0
    simp only [mulVec, dotProduct, Fin.sum_univ_two, hA0_00, hA0_01, zero_mul, add_zero] at h0
    have hw0 : (hA₀.eigenvectorBasis j) 0 = 0 := by linarith
    have hnorm_j : ‖hA₀.eigenvectorBasis j‖ ^ 2 = 1 := by
      rw [hA₀.eigenvectorBasis.orthonormal.1 j, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hnorm_j
    simp only [Real.norm_eq_abs, sq_abs, hw0, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add] at hnorm_j
    exact ⟨hw0, hnorm_j⟩
  have hderiv1 : deriv lam 0 = 0 := by
    rw [hd1.deriv, show deriv A 0 = deriv twoByTwoCurve 0 from rfl,
      twoByTwoCurve_deriv_zero, PiLp.inner_apply]
    simp only [Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    have hv0 : ((Matrix.of ![![(0 : ℝ), 2], ![2, 0]]).toEuclideanLin (hA₀.eigenvectorBasis i)) 0 =
        2 * (hA₀.eigenvectorBasis i) 1 := by
      change (Matrix.of ![![(0 : ℝ), 2], ![2, 0]] *ᵥ (hA₀.eigenvectorBasis i).ofLp) 0 = _
      simp [mulVec, dotProduct, Fin.sum_univ_two]
    have hv1 : ((Matrix.of ![![(0 : ℝ), 2], ![2, 0]]).toEuclideanLin (hA₀.eigenvectorBasis i)) 1 =
        2 * (hA₀.eigenvectorBasis i) 0 := by
      change (Matrix.of ![![(0 : ℝ), 2], ![2, 0]] *ᵥ (hA₀.eigenvectorBasis i).ofLp) 1 = _
      simp [mulVec, dotProduct, Fin.sum_univ_two]
    rw [hv0, hv1, hei_coord1]
    ring
  have hderiv2 : deriv (deriv lam) 0 = 8 / 3 := by
    rw [hd2.deriv, show deriv (deriv A) 0 = deriv (deriv twoByTwoCurve) 0 from rfl,
      show deriv A 0 = deriv twoByTwoCurve 0 from rfl,
      twoByTwoCurve_second_deriv_zero, twoByTwoCurve_deriv_zero,
      map_zero, LinearMap.zero_apply, inner_zero_right, zero_add]
    have hcard : (Finset.univ.erase i).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    obtain ⟨j₀, herase⟩ := Finset.card_eq_one.mp hcard
    have hj₀i : j₀ ≠ i := (Finset.mem_erase.mp (herase ▸ Finset.mem_singleton_self j₀)).1
    obtain ⟨hw0, hw1_sq⟩ := hj_vec j₀ hj₀i
    rw [herase, Finset.sum_singleton, hi, hj j₀ hj₀i, PiLp.inner_apply]
    simp only [Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    have hv0 : ((Matrix.of ![![(0 : ℝ), 2], ![2, 0]]).toEuclideanLin (hA₀.eigenvectorBasis i)) 0 =
        2 * (hA₀.eigenvectorBasis i) 1 := by
      change (Matrix.of ![![(0 : ℝ), 2], ![2, 0]] *ᵥ (hA₀.eigenvectorBasis i).ofLp) 0 = _
      simp [mulVec, dotProduct, Fin.sum_univ_two]
    have hv1 : ((Matrix.of ![![(0 : ℝ), 2], ![2, 0]]).toEuclideanLin (hA₀.eigenvectorBasis i)) 1 =
        2 * (hA₀.eigenvectorBasis i) 0 := by
      change (Matrix.of ![![(0 : ℝ), 2], ![2, 0]] *ᵥ (hA₀.eigenvectorBasis i).ofLp) 1 = _
      simp [mulVec, dotProduct, Fin.sum_univ_two]
    rw [hv0, hv1, hei_coord1, hw0]
    have hmul_sq :
        ((2 * (hA₀.eigenvectorBasis i) 0) * (hA₀.eigenvectorBasis j₀) 1) ^ 2 = 4 := by
      calc ((2 * (hA₀.eigenvectorBasis i) 0) * (hA₀.eigenvectorBasis j₀) 1) ^ 2
          = 4 * (hA₀.eigenvectorBasis i 0) ^ 2 * (hA₀.eigenvectorBasis j₀ 1) ^ 2 := by ring
        _ = 4 * 1 * 1 := by rw [hei_sq0, hw1_sq]
        _ = 4 := by norm_num
    rw [mul_zero, zero_add, hmul_sq]
    norm_num
  -- Explicit formula `lam_exp t = (5 + √(9 + 16 t²)) / 2` matches `lam` near `0`.
  let lam_exp : ℝ → ℝ := fun t ↦ (5 + Real.sqrt (9 + 16 * t ^ 2)) / 2
  let s₀ : ℝ := (hA₀.eigenvectorBasis i) 0
  let w_raw : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ WithLp.toLp 2 ![s₀ * (lam_exp t - 1), s₀ * (2 * t)]
  let u_exp : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (‖w_raw t‖⁻¹) • w_raw t
  have hs0_sq : s₀ ^ 2 = 1 := hei_sq0
  have hw_nz : ∀ t : ℝ, w_raw t ≠ 0 := by
    intro t hw
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hw
    have hlt : 0 < lam_exp t - 1 := by
      have hsq : 3 ≤ Real.sqrt (9 + 16 * t ^ 2) := by
        calc (3 : ℝ) = Real.sqrt (3 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt (9 + 16 * t ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])
      dsimp [lam_exp]
      linarith
    dsimp only [w_raw] at h0
    change s₀ * (lam_exp t - 1) = 0 at h0
    rcases mul_eq_zero.mp h0 with h0 | h0
    · nlinarith [hs0_sq]
    · linarith
  have hlam_cont : Continuous lam_exp :=
    (continuous_const.add
      ((continuous_const.add (continuous_const.mul (continuous_pow 2))).sqrt)).div_const 2
  have hw_cont : Continuous w_raw := by
    have hpi : Continuous fun t ↦ ![s₀ * (lam_exp t - 1), s₀ * (2 * t)] :=
      continuous_pi fun k ↦ by
        fin_cases k
        · exact continuous_const.mul (hlam_cont.sub continuous_const)
        · exact continuous_const.mul (continuous_const.mul continuous_id)
    exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp hpi
  have hu_exp_cont : ContinuousAt u_exp 0 :=
    ((hw_cont.norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr (hw_nz 0))).smul hw_cont.continuousAt)
  have hlam_exp_cont : ContinuousAt lam_exp 0 := hlam_cont.continuousAt
  have hlam_exp0 : lam_exp 0 = 4 := by
    have h9 : Real.sqrt (9 + 16 * (0 : ℝ) ^ 2) = 3 := by
      rw [show (9 + 16 * (0 : ℝ) ^ 2) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    dsimp [lam_exp]; rw [h9]; norm_num
  have hu_exp0 : u_exp 0 = hA₀.eigenvectorBasis i := by
    have hw0 : w_raw 0 = (3 : ℝ) • hA₀.eigenvectorBasis i := by
      ext k
      fin_cases k
      · simp [w_raw, hlam_exp0, s₀]; ring
      · simp [w_raw, hei_coord1]
    have hnorm0 : ‖w_raw 0‖ = 3 := by
      rw [hw0, norm_smul, Real.norm_ofNat, hA₀.eigenvectorBasis.orthonormal.1 i, mul_one]
    dsimp only [u_exp]
    rw [hnorm0, hw0, smul_smul]
    norm_num
  have heig_exp : ∀ t : ℝ, (A t).toEuclideanLin (u_exp t) = lam_exp t • u_exp t := by
    intro t
    have hw_eig : (A t).toEuclideanLin (w_raw t) = lam_exp t • w_raw t := by
      have hsq : Real.sqrt (9 + 16 * t ^ 2) ^ 2 = 9 + 16 * t ^ 2 :=
        Real.sq_sqrt (by positivity)
      have hquad : lam_exp t ^ 2 - 5 * lam_exp t + (4 - 4 * t ^ 2) = 0 := by
        dsimp [lam_exp]
        linear_combination (1 / 4 : ℝ) * hsq
      ext k
      change (A t *ᵥ (w_raw t).ofLp) k = (lam_exp t • w_raw t) k
      fin_cases k
      · simp [A, w_raw, mulVec, dotProduct, Fin.sum_univ_two]
        linear_combination -s₀ * hquad
      · simp [A, w_raw, mulVec, dotProduct, Fin.sum_univ_two]
        ring
    simp only [u_exp, map_smul, hw_eig, smul_comm (‖w_raw t‖⁻¹) (lam_exp t)]
  have hnorm_exp : ∀ t : ℝ, ‖u_exp t‖ = 1 := fun t ↦ by
    simp [u_exp, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hw_nz t))]
  have huniq := hA₀.eventually_eq_eigenpair_of_continuousAt
    (fun r s ↦ ((twoByTwoCurve_contDiff r s).of_le (by norm_num)).contDiffAt) hsimple
    hu_cd.continuousAt hlam_cd.continuousAt hu₀ (by rw [hlam₀, hi]) heig hnorm
    hu_exp_cont hlam_exp_cont hu_exp0 (by rw [hlam_exp0, hi])
    (Eventually.of_forall heig_exp) (Eventually.of_forall hnorm_exp)
  exact ⟨i, u, lam, hi, hj, hu_cd, hlam_cd, hu₀, hlam₀ ▸ hi, heig, hnorm, hderiv1, hderiv2,
    huniq.2⟩

/-- **Degenerate Counterexample (Non-existence of Continuous Eigenbranch)**: for
`B(t) = ![![0, t], ![t, 0]]`, `B 0 = 0` is symmetric with repeated eigenvalue `0` (not simple),
and `u₀ = EuclideanSpace.basisFun (Fin 2) ℝ 0` is a unit eigenvector of `B 0`, yet no normalized
eigenpair branch `(u, lam)` near `0` can be continuous at `0` with `u 0 = u₀`. -/
theorem not_exists_continuousAt_eigenpair_of_nonSimple_finTwo :
    let B : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Matrix.of ![![0, t], ![t, 0]]
    let u₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 0
    (B 0).IsHermitian ∧
    (B 0).toEuclideanLin u₀ = (0 : ℝ) • u₀ ∧
    ‖u₀‖ = 1 ∧
    ¬ ∃ (u : ℝ → EuclideanSpace ℝ (Fin 2)) (lam : ℝ → ℝ),
        ContinuousAt u 0 ∧
        u 0 = u₀ ∧
        (∀ᶠ t in 𝓝 0, (B t).toEuclideanLin (u t) = lam t • u t) ∧
        (∀ᶠ t in 𝓝 0, ‖u t‖ = 1) := by
  intro B u₀
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isHermitian_iff_isSymm]
    ext r s; fin_cases r <;> fin_cases s <;> rfl
  · ext k
    change (B 0 *ᵥ u₀.ofLp) k = ((0 : ℝ) • u₀) k
    fin_cases k <;> simp [B, u₀, mulVec, dotProduct]
  · exact (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0
  · rintro ⟨u, lam, hu_cont, hu0, heig, _⟩
    have hev_all : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t = 0 ∨ (u t 0) ^ 2 = (u t 1) ^ 2 := by
      filter_upwards [heig] with t ht
      by_cases ht0 : t = 0
      · exact Or.inl ht0
      · right
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) ht
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) ht
        change (B t *ᵥ (u t).ofLp) 0 = lam t * u t 0 at h0
        change (B t *ᵥ (u t).ofLp) 1 = lam t * u t 1 at h1
        have hB00 : B t 0 0 = 0 := rfl
        have hB01 : B t 0 1 = t := rfl
        have hB10 : B t 1 0 = t := rfl
        have hB11 : B t 1 1 = 0 := rfl
        simp only [mulVec, dotProduct, Fin.sum_univ_two, hB00, hB01, hB10, hB11,
          zero_mul, zero_add, add_zero] at h0 h1
        have hmul : t * (u t 0) ^ 2 = t * (u t 1) ^ 2 := by
          calc t * (u t 0) ^ 2 = (t * u t 0) * u t 0 := by ring
            _ = (lam t * u t 1) * u t 0 := by rw [h1]
            _ = (lam t * u t 0) * u t 1 := by ring
            _ = (t * u t 1) * u t 1 := by rw [h0]
            _ = t * (u t 1) ^ 2 := by ring
        exact mul_left_cancel₀ ht0 hmul
    have hcont_diff : ContinuousAt (fun t ↦ (u t 0) ^ 2 - (u t 1) ^ 2) 0 := by
      have hc0 : ContinuousAt (fun t ↦ u t 0) 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.continuousAt.comp hu_cont
      have hc1 : ContinuousAt (fun t ↦ u t 1) 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.continuousAt.comp hu_cont
      exact (hc0.pow 2).sub (hc1.pow 2)
    have h0_val : (u 0 0) ^ 2 - (u 0 1) ^ 2 = 1 := by
      rw [hu0]
      simp [u₀, EuclideanSpace.basisFun_apply]
    have hpos : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), (u t 0) ^ 2 - (u t 1) ^ 2 ≠ 0 :=
      hcont_diff.tendsto.eventually
        ((isOpen_ne (x := (0 : ℝ))).mem_nhds (by rw [h0_val]; norm_num))
    obtain ⟨S, hSm, hS⟩ := (hev_all.and hpos).exists_mem
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hSm
    have ht_in : r / 2 ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    have hpair := hS (r / 2) (hsub ht_in)
    have hne : r / 2 ≠ 0 := ne_of_gt (half_pos hr)
    rcases hpair.1 with h0 | hsq_eq
    · exact hne h0
    · exact hpair.2 (sub_eq_zero.mpr hsq_eq)

/-- **Degenerate Counterexample (Non-Differentiability of Ordered Eigenvalue)**: for
`C(t) = ![![t, 0], ![0, -t]]`, `C t` is symmetric for every `t` and has repeated eigenvalue `0` at
`t = 0`, and its ordered top eigenvalue `(hC t).eigenvalues₀ 0` equals `|t|`, which is not
differentiable at `0`. -/
theorem nonSimple_ordered_eigenvalue_not_differentiableAt_finTwo :
    let C : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Matrix.of ![![t, 0], ![0, -t]]
    ∃ hC : ∀ t, (C t).IsHermitian,
      (∀ t, (hC t).eigenvalues₀ 0 = |t|) ∧
      ¬ DifferentiableAt ℝ (fun t ↦ (hC t).eigenvalues₀ 0) 0 := by
  intro C
  have hC : ∀ t, (C t).IsHermitian := fun t ↦ by
    rw [isHermitian_iff_isSymm]
    ext r s; fin_cases r <;> fin_cases s <;> rfl
  have heig : ∀ t, (hC t).eigenvalues₀ 0 = |t| := by
    intro t
    have hdiag : C t = Matrix.diagonal ![t, -t] := by
      ext r s; fin_cases r <;> fin_cases s <;> simp [C]
    have hchar : (C t).charpoly =
        (Polynomial.X - Polynomial.C t) * (Polynomial.X - Polynomial.C (-t)) := by
      rw [hdiag, Matrix.charpoly_diagonal, Fin.prod_univ_two]
      rfl
    have hroots : (C t).charpoly.roots = {t, -t} := by
      rw [hchar, Polynomial.roots_mul
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero t) (Polynomial.X_sub_C_ne_zero (-t))),
        Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
      rfl
    have hmax := (fin2_eigenvalues₀_eq_max_min (hC t) hroots).1
    rw [hmax, ← abs_eq_max_neg]
  refine ⟨hC, heig, ?_⟩
  have hfun : (fun t ↦ (hC t).eigenvalues₀ 0) = abs := funext heig
  rw [hfun]
  exact not_differentiableAt_abs_zero

end SimpleEigenpairWitnesses

end Matrix

end
