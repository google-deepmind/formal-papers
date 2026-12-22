/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Statistics.GaussianProcess.SquaredExponential

import PaperLib.Analysis.PositiveDefinite.AnalyticClosure

/-!
# Structural and Analytic Closure Properties of Real Covariance Kernels

This module extends `ProbabilityTheory.IsCovarianceKernel` with finite-tuple positive
semidefiniteness equivalences, rank-one kernels, finite-sum and countable-series closures, and
filter-limit closure:

1. **Finite-Tuple Characterization**: `ProbabilityTheory.isCovarianceKernel_iff_forall_fin`
   equates `IsCovarianceKernel K` with positive semidefiniteness of every indexed Gram matrix
   `(K (x i) (x j))_{i, j : Fin m}`.
2. **Rank-One, Finite-Sum, and Infinite-Series Closures**:
   `ProbabilityTheory.isCovarianceKernel_rankOne`,
   `ProbabilityTheory.isCovarianceKernel_finset_sum`,
   `ProbabilityTheory.isCovarianceKernel_tsum`, and
   `ProbabilityTheory.isCovarianceKernel_tsum_rankOne` for nonnegative-weighted Karhunen–Loève
   expansions `∑' i, λ i * (f i x * f i y)`.
3. **Pointwise Filter-Limit Closure and Counterexamples**:
   `ProbabilityTheory.isCovarianceKernel_of_tendsto` (via
   `PaperLib.ProbabilityTheory.isCovarianceKernel_iff_posSemidef` and
   `Matrix.PosSemidef.of_tendsto`), together with the negated rank-one counterexample
   `ProbabilityTheory.not_isCovarianceKernel_neg_rankOne`.

## Main declarations

* `ProbabilityTheory.isCovarianceKernel_iff_forall_fin`.
* `ProbabilityTheory.isCovarianceKernel_rankOne`,
  `ProbabilityTheory.isCovarianceKernel_finset_sum`,
  `ProbabilityTheory.isCovarianceKernel_of_tendsto`,
  `ProbabilityTheory.isCovarianceKernel_tsum`,
  `ProbabilityTheory.isCovarianceKernel_tsum_rankOne`.
* `ProbabilityTheory.not_isCovarianceKernel_neg_rankOne`.

## References

* Ricardo Carrizo Vergara, *Necessary and sufficient conditions for a family of continuous
  functions to form a Karhunen-Lo\`eve basis*, arXiv:2208.14779 (2022) (source licensed under
  CC0 1.0).
-/

public section
noncomputable section

namespace ProbabilityTheory

open Filter PaperLib.ProbabilityTheory Topology

section Closure

variable {ι T : Type*}

/-- A real kernel `K : T → T → ℝ` is a covariance kernel if and only if for every `m : ℕ` and
every `m`-tuple `x : Fin m → T`, the Gram matrix `(K (x i) (x j))` is positive semidefinite. -/
theorem isCovarianceKernel_iff_forall_fin {K : T → T → ℝ} :
    IsCovarianceKernel K ↔
      ∀ (m : ℕ) (x : Fin m → T), (Matrix.of fun i j ↦ K (x i) (x j)).PosSemidef := by
  refine ⟨fun hK m x ↦ (IsCovarianceKernel.posSemidef hK).submatrix x, fun h I ↦ ?_⟩
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  have hmat : (Matrix.of fun i j : I ↦ K i j) =
      (Matrix.of fun a b : Fin (Fintype.card I) ↦
        K (e.symm a : T) (e.symm b : T)).submatrix e e := by
    ext i j
    simp
  rw [hmat]
  exact (h (Fintype.card I) (fun k ↦ (e.symm k : T))).submatrix e

/-- Every rank-one product kernel `(x, y) ↦ g x * g y` is a covariance kernel. -/
theorem isCovarianceKernel_rankOne (g : T → ℝ) :
    IsCovarianceKernel (fun x y ↦ g x * g y) := by
  simpa only [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
    mul_comm] using isCovarianceKernel_inner g

/-- Every finite sum of covariance kernels is a covariance kernel. -/
theorem isCovarianceKernel_finset_sum (s : Finset ι) {K : ι → T → T → ℝ}
    (hK : ∀ i ∈ s, IsCovarianceKernel (K i)) :
    IsCovarianceKernel (fun x y ↦ ∑ i ∈ s, K i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isCovarianceKernel_zero (T := T)
  | insert a s ha ih =>
    have hsum : (fun x y ↦ ∑ i ∈ insert a s, K i x y) =
        fun x y ↦ K a x y + ∑ i ∈ s, K i x y := by
      ext x y
      exact Finset.sum_insert ha
    rw [hsum]
    exact (hK a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hK i (Finset.mem_insert_of_mem hi))

/-- Pointwise limits along a nontrivial filter of eventually covariance kernels are covariance
kernels. -/
theorem isCovarianceKernel_of_tendsto {l : Filter ι} [l.NeBot] {Kn : ι → T → T → ℝ}
    {K : T → T → ℝ} (hKn : ∀ᶠ n in l, IsCovarianceKernel (Kn n))
    (htend : ∀ x y, Tendsto (fun n ↦ Kn n x y) l (𝓝 (K x y))) :
    IsCovarianceKernel K :=
  isCovarianceKernel_iff_posSemidef.mpr
    (Matrix.PosSemidef.of_tendsto (hKn.mono fun _ h ↦ IsCovarianceKernel.posSemidef h) htend)

/-- Any pointwise-summable series of covariance kernels is a covariance kernel. -/
theorem isCovarianceKernel_tsum {K : ι → T → T → ℝ} (hK : ∀ i, IsCovarianceKernel (K i))
    (hsum : ∀ x y, Summable fun i ↦ K i x y) :
    IsCovarianceKernel (fun x y ↦ ∑' i, K i x y) := by
  refine isCovarianceKernel_of_tendsto (l := atTop)
    (Kn := fun s x y ↦ ∑ i ∈ s, K i x y)
    (Eventually.of_forall fun s ↦ isCovarianceKernel_finset_sum s fun i _ ↦ hK i)
    fun x y ↦ (hsum x y).hasSum

/-- Any pointwise-summable series of nonnegative-weighted rank-one kernels
`(x, y) ↦ ∑' i, lam i * (f i x * f i y)` is a covariance kernel. -/
theorem isCovarianceKernel_tsum_rankOne {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {f : ι → T → ℝ} (hsum : ∀ x y, Summable fun i ↦ lam i * (f i x * f i y)) :
    IsCovarianceKernel (fun x y ↦ ∑' i, lam i * (f i x * f i y)) :=
  isCovarianceKernel_tsum (fun i ↦ (isCovarianceKernel_rankOne (f i)).smul (hlam i)) hsum

end Closure

section Counterexamples

/-- Negative rank-one kernels `(x, y) ↦ -(g x * g y)` fail to be covariance kernels whenever `g`
takes at least one nonzero value. -/
theorem not_isCovarianceKernel_neg_rankOne {T : Type*} {g : T → ℝ} {x₀ : T} (hx₀ : g x₀ ≠ 0) :
    ¬ IsCovarianceKernel (fun x y ↦ -(g x * g y)) := by
  intro hcov
  have hdiag := hcov.diag_nonneg x₀
  have hpos : 0 < g x₀ * g x₀ := mul_self_pos.mpr hx₀
  linarith

end Counterexamples

end ProbabilityTheory
