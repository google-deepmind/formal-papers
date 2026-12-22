/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.Conductance
public import PaperLib.Probability.MarkovProcess.ProductPerturbation

/-!
# Bottleneck Mixing Lower Bounds, Lumpable Projections, and Contractive Vector Variance

This module establishes four discrete-time Markov-chain mixing tools on finite state spaces:

1. **Matrix bottleneck conductance and mixing-time lower bounds** (Levin–Peres–Wilmer):
   ergodic edge flow `ProbabilityTheory.matrixEdgeFlow`, cut conductance ratio
   `ProbabilityTheory.matrixConductanceRatio`, unconditional bridge to `Kernel.edgeFlow`,
   `Kernel.conductanceRatio`, and `Kernel.bottleneckRatio`, the worst-case TV lower bound
   `Matrix.sub_mul_matrixConductanceRatio_le_maxTvDist`, and the mixing-time lower bounds
   `Matrix.div_matrixConductanceRatio_le_mixingTime`,
   `Matrix.inv_four_mul_matrixConductanceRatio_le_mixingTime_quarter`, and
   `Matrix.inv_four_mul_bottleneckRatio_le_mixingTime_quarter`.
2. **Good-starting-states total-variation bound** (Levin–Luczak–Peres):
   `Matrix.maxTvDist_add_le_sup'_add_exit` decomposing $d(t_0 + t)$ by conditioning on whether
   the chain at time $t_0$ lies in a good set $A$ or its complement $A^{\mathrm{c}}$.
3. **Pushforward TV data processing, fiber-symmetry TV equality, and coupling TV bounds**
   (Levin–Luczak–Peres): `ProbabilityTheory.pushforwardVec`, contraction
   `ProbabilityTheory.tvDistVec_pushforwardVec_le`, exact equality for fiber-constant laws
   `ProbabilityTheory.tvDistVec_pushforwardVec_eq_of_fiber_const`, permutation invariance of
   matrix powers `Matrix.pow_apply_eq_of_perm_invariance`, symmetry projection equality
   `Matrix.tvDistVec_pow_eq_pushforward_of_symmetry`, and coupling inequalities
   `ProbabilityTheory.tvDistVec_le_prob_ne_of_coupling` and
   `ProbabilityTheory.tvDistVec_le_measureReal_ne`.
4. **Contractive vector Markov chain variance bound** (Levin–Luczak–Peres):
   vector $\ell^2$-variance `ProbabilityTheory.vecL2Var`, pairwise squared-difference identities
   `ProbabilityTheory.vecVar_eq_half_sum_sq_sub` and
   `ProbabilityTheory.vecL2Var_eq_half_sum_sq_sub`, law of total variance
   `ProbabilityTheory.vecVar_pow_succ_eq_total_var`, and uniform variance growth bound
   `Matrix.sup'_vecL2Var_pow_le`.

## Main declarations

* `ProbabilityTheory.matrixEdgeFlow`, `ProbabilityTheory.matrixConductanceRatio`,
  `ProbabilityTheory.matrixEdgeFlow_eq_kernel_edgeFlow`,
  `ProbabilityTheory.matrixConductanceRatio_eq_kernel_conductanceRatio`.
* `Matrix.sub_mul_matrixConductanceRatio_le_maxTvDist`,
  `Matrix.div_matrixConductanceRatio_le_mixingTime`,
  `Matrix.inv_four_mul_matrixConductanceRatio_le_mixingTime_quarter`,
  `Matrix.inv_four_mul_bottleneckRatio_le_mixingTime_quarter`.
* `Matrix.maxTvDist_add_le_sup'_add_exit`.
* `ProbabilityTheory.pushforwardVec`, `ProbabilityTheory.isProbDist_pushforwardVec`,
  `ProbabilityTheory.tvDistVec_pushforwardVec_le`,
  `ProbabilityTheory.tvDistVec_pushforwardVec_eq_of_fiber_const`,
  `Matrix.pow_apply_eq_of_perm_invariance`, `Matrix.tvDistVec_pow_eq_pushforward_of_symmetry`,
  `ProbabilityTheory.tvDistVec_le_prob_ne_of_coupling`,
  `ProbabilityTheory.tvDistVec_le_measureReal_ne`.
* `ProbabilityTheory.vecL2Var`, `ProbabilityTheory.vecVar_eq_half_sum_sq_sub`,
  `ProbabilityTheory.vecL2Var_eq_half_sum_sq_sub`,
  `ProbabilityTheory.vecVar_pow_succ_eq_total_var`, `Matrix.sup'_vecL2Var_pow_le`.

## References

* Heejune Kim, *Cutoff phenomenon of the Glauber dynamics for the Ising model on complete
  multipartite graphs in the high temperature regime*, arXiv:2102.05279 (2021) (source licensed
  under CC BY 4.0).
-/

public section

open scoped BigOperators Matrix NNReal ENNReal
open Finset MeasureTheory

namespace ProbabilityTheory

/-! ### 1. Matrix ergodic edge flow and conductance ratio -/

section MatrixConductance

variable {S : Type*}

/-- Ergodic edge flow $\sum_{x \in A} \sum_{y \in B} \pi(x)\,P(x, y)$ of a transition matrix `P`
and weight vector `π` from `A` to `B`. -/
@[expose] def matrixEdgeFlow (P : Matrix S S ℝ) (π : S → ℝ) (A B : Finset S) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ B, π x * P x y

/-- Definitional unfolding of `ProbabilityTheory.matrixEdgeFlow`. -/
lemma matrixEdgeFlow_def (P : Matrix S S ℝ) (π : S → ℝ) (A B : Finset S) :
    matrixEdgeFlow P π A B = ∑ x ∈ A, ∑ y ∈ B, π x * P x y := rfl

/-- Nonnegativity of `ProbabilityTheory.matrixEdgeFlow` for nonnegative `P` and `π`. -/
lemma matrixEdgeFlow_nonneg {P : Matrix S S ℝ} {π : S → ℝ} (hP : ∀ x y, 0 ≤ P x y)
    (hπ : ∀ x, 0 ≤ π x) (A B : Finset S) : 0 ≤ matrixEdgeFlow P π A B :=
  Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ mul_nonneg (hπ x) (hP x y)

variable [Fintype S]

/-- Cut conductance ratio $Q_{P,\pi}(A, A^{\mathrm{c}}) / \sum_{x \in A} \pi(x)$ of a finite
subset `A` under transition matrix `P` and weight vector `π`. -/
@[expose] noncomputable def matrixConductanceRatio [DecidableEq S] (P : Matrix S S ℝ) (π : S → ℝ)
    (A : Finset S) : ℝ :=
  matrixEdgeFlow P π A Aᶜ / ∑ x ∈ A, π x

/-- Definitional unfolding of `ProbabilityTheory.matrixConductanceRatio`. -/
lemma matrixConductanceRatio_def [DecidableEq S] (P : Matrix S S ℝ) (π : S → ℝ) (A : Finset S) :
    matrixConductanceRatio P π A = matrixEdgeFlow P π A Aᶜ / ∑ x ∈ A, π x := rfl

/-- Nonnegativity of `ProbabilityTheory.matrixConductanceRatio` for nonnegative `P` and `π`. -/
lemma matrixConductanceRatio_nonneg [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : ∀ x y, 0 ≤ P x y) (hπ : ∀ x, 0 ≤ π x) (A : Finset S) :
    0 ≤ matrixConductanceRatio P π A :=
  div_nonneg (matrixEdgeFlow_nonneg hP hπ A Aᶜ) (Finset.sum_nonneg fun x _ ↦ hπ x)

/-- Real-valued singleton mass of `hπ.toPMF.toMeasure` equals `π x`. -/
private lemma toPMF_toMeasure_real_singleton [MeasurableSpace S] [MeasurableSingletonClass S]
    {π : S → ℝ} (hπ : IsProbDist π) (x : S) : hπ.toPMF.toMeasure.real {x} = π x := by
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
    hπ.toReal_toPMF_apply]

/-- Real-valued measure of a `Finset` under `hπ.toPMF.toMeasure` equals `∑ x ∈ A, π x`. -/
private lemma toPMF_toMeasure_real_finset [MeasurableSpace S] [MeasurableSingletonClass S]
    {π : S → ℝ} (hπ : IsProbDist π) (A : Finset S) :
    hπ.toPMF.toMeasure.real (A : Set S) = ∑ x ∈ A, π x := by
  rw [← MeasureTheory.sum_measureReal_singleton]
  exact Finset.sum_congr rfl fun x _ ↦ toPMF_toMeasure_real_singleton hπ x

/-- Real-valued singleton transition probability of `Matrix.rowStochastic.toKernel M` equals
`(M.val x y : ℝ)`. -/
private lemma toKernel_real_singleton [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (M : Matrix.rowStochastic ℝ≥0 S) (x y : S) :
    (Matrix.rowStochastic.toKernel M x).real {y} = (M.val x y : ℝ) := by
  rw [Measure.real, Matrix.rowStochastic.toKernel_apply_singleton]
  simp

/-- Bridge from `ProbabilityTheory.matrixEdgeFlow` to `ProbabilityTheory.Kernel.edgeFlow` via
`Matrix.rowStochastic.toKernel` and `IsProbDist.toPMF.toMeasure`. -/
theorem matrixEdgeFlow_eq_kernel_edgeFlow [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (M : Matrix.rowStochastic ℝ≥0 S) {π : S → ℝ}
    (hπ : IsProbDist π) (A B : Finset S) :
    matrixEdgeFlow (M.val.map ((↑) : ℝ≥0 → ℝ)) π A B =
      (Matrix.rowStochastic.toKernel M).edgeFlow hπ.toPMF.toMeasure (A : Set S) (B : Set S) := by
  rw [matrixEdgeFlow_def, Kernel.edgeFlow_def]
  have h1 (x : S) :
      ∑ y : S, (A : Set S).indicator
        (fun x ↦ (B : Set S).indicator
          (fun y ↦ hπ.toPMF.toMeasure.real {x} * (Matrix.rowStochastic.toKernel M x).real {y}) y)
        x = if x ∈ A then ∑ y ∈ B, π x * (M.val x y : ℝ) else 0 := by
    by_cases hx : x ∈ A
    · rw [ite_eq_left hx]
      have hterm (y : S) :
          (A : Set S).indicator
            (fun x ↦ (B : Set S).indicator
              (fun y ↦ hπ.toPMF.toMeasure.real {x} *
                (Matrix.rowStochastic.toKernel M x).real {y}) y) x =
            if y ∈ B then π x * (M.val x y : ℝ) else 0 := by
        rw [Set.indicator_of_mem hx]
        by_cases hy : y ∈ B
        · rw [Set.indicator_of_mem hy, ite_eq_left hy, toPMF_toMeasure_real_singleton hπ x,
            toKernel_real_singleton M x y]
        · rw [Set.indicator_of_notMem hy, ite_eq_right hy]
      simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
    · rw [ite_eq_right hx]
      exact Finset.sum_eq_zero fun _ _ ↦ Set.indicator_of_notMem hx _
  simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, Matrix.map_apply]

/-- Bridge from `ProbabilityTheory.matrixConductanceRatio` to
`ProbabilityTheory.Kernel.conductanceRatio` via `Matrix.rowStochastic.toKernel` and
`IsProbDist.toPMF.toMeasure`. -/
theorem matrixConductanceRatio_eq_kernel_conductanceRatio [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (M : Matrix.rowStochastic ℝ≥0 S) {π : S → ℝ}
    (hπ : IsProbDist π) (A : Finset S) :
    matrixConductanceRatio (M.val.map ((↑) : ℝ≥0 → ℝ)) π A =
      (Matrix.rowStochastic.toKernel M).conductanceRatio hπ.toPMF.toMeasure (A : Set S) := by
  rw [matrixConductanceRatio_def, Kernel.conductanceRatio_def,
    ← toPMF_toMeasure_real_finset hπ A, ← Finset.coe_compl A,
    matrixEdgeFlow_eq_kernel_edgeFlow M hπ A Aᶜ]

end MatrixConductance

/-! ### 2. Pushforward distributions, data processing, fiber symmetry, and coupling bounds -/

section PushforwardAndCoupling

/-- Pushforward weight vector `(pushforwardVec φ μ) u = ∑_{φ(x) = u} μ(x)` along `φ : S → T`. -/
@[expose] def pushforwardVec {S T : Type*} [Fintype S] [DecidableEq T] (φ : S → T) (μ : S → ℝ)
    (u : T) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x ↦ φ x = u), μ x

/-- Definitional unfolding of `ProbabilityTheory.pushforwardVec`. -/
lemma pushforwardVec_def {S T : Type*} [Fintype S] [DecidableEq T] (φ : S → T) (μ : S → ℝ) :
    pushforwardVec φ μ = fun u ↦ ∑ x ∈ Finset.univ.filter (fun x ↦ φ x = u), μ x := rfl

/-- Pointwise evaluation of `ProbabilityTheory.pushforwardVec`. -/
@[simp, grind =]
lemma pushforwardVec_apply {S T : Type*} [Fintype S] [DecidableEq T] (φ : S → T) (μ : S → ℝ)
    (u : T) : pushforwardVec φ μ u = ∑ x ∈ Finset.univ.filter (fun x ↦ φ x = u), μ x := rfl

/-- Total mass is preserved by `ProbabilityTheory.pushforwardVec`. -/
lemma sum_pushforwardVec {S T : Type*} [Fintype S] [Fintype T] [DecidableEq T] (φ : S → T)
    (μ : S → ℝ) : ∑ u : T, pushforwardVec φ μ u = ∑ x : S, μ x := by
  simp only [pushforwardVec_apply]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) μ

/-- `ProbabilityTheory.pushforwardVec φ` preserves `ProbabilityTheory.IsProbDist`. -/
theorem isProbDist_pushforwardVec {S T : Type*} [Fintype S] [Fintype T] [DecidableEq T]
    (φ : S → T) {μ : S → ℝ} (hμ : IsProbDist μ) : IsProbDist (pushforwardVec φ μ) :=
  ⟨fun _ ↦ Finset.sum_nonneg fun x _ ↦ hμ.nonneg x,
    (sum_pushforwardVec φ μ).trans hμ.sum_eq_one⟩

/-- **Data processing inequality for finite total-variation distance**: pushing forward along any
map `φ : S → T` does not increase `tvDistVec`. -/
theorem tvDistVec_pushforwardVec_le {S T : Type*} [Fintype S] [Fintype T] [DecidableEq T]
    (φ : S → T) (μ ν : S → ℝ) :
    tvDistVec (pushforwardVec φ μ) (pushforwardVec φ ν) ≤ tvDistVec μ ν := by
  rw [tvDistVec_apply, tvDistVec_apply]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑ u : T, |pushforwardVec φ μ u - pushforwardVec φ ν u|
      = ∑ u : T, |∑ x ∈ Finset.univ.filter (fun x ↦ φ x = u), (μ x - ν x)| :=
          Finset.sum_congr rfl fun u _ ↦ by
            simp only [pushforwardVec_apply, Finset.sum_sub_distrib]
    _ ≤ ∑ u : T, ∑ x ∈ Finset.univ.filter (fun x ↦ φ x = u), |μ x - ν x| :=
          Finset.sum_le_sum fun u _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : S, |μ x - ν x| :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) (fun x ↦ |μ x - ν x|)

/-- **Fiber-constant total-variation projection equality**: if both `μ` and `ν` are constant on
every fiber of `φ : S → T`, then `tvDistVec μ ν = tvDistVec (pushforwardVec φ μ)
(pushforwardVec φ ν)`. -/
theorem tvDistVec_pushforwardVec_eq_of_fiber_const {S T : Type*} [Fintype S] [Fintype T]
    [DecidableEq T] (φ : S → T) {μ ν : S → ℝ}
    (hμ : ∀ x y : S, φ x = φ y → μ x = μ y) (hν : ∀ x y : S, φ x = φ y → ν x = ν y) :
    tvDistVec μ ν = tvDistVec (pushforwardVec φ μ) (pushforwardVec φ ν) := by
  rw [tvDistVec_apply, tvDistVec_apply]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _) (fun x ↦ |μ x - ν x|)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  set F : Finset S := Finset.univ.filter (fun x ↦ φ x = u)
  rcases F.eq_empty_or_nonempty with hE | ⟨x₀, hx₀⟩
  · simp [pushforwardVec_apply, F, hE]
  · have hφ₀ : φ x₀ = u := (Finset.mem_filter.mp hx₀).2
    have hconst (x : S) (hx : x ∈ F) : μ x - ν x = μ x₀ - ν x₀ := by
      have hφx : φ x = φ x₀ := (Finset.mem_filter.mp hx).2.trans hφ₀.symm
      rw [hμ x x₀ hφx, hν x x₀ hφx]
    have hsum1 : ∑ x ∈ F, |μ x - ν x| = (F.card : ℝ) * |μ x₀ - ν x₀| := by
      rw [Finset.sum_congr rfl fun x hx ↦ congrArg abs (hconst x hx), Finset.sum_const,
        nsmul_eq_mul]
    have hsum2 : pushforwardVec φ μ u - pushforwardVec φ ν u = (F.card : ℝ) * (μ x₀ - ν x₀) := by
      rw [pushforwardVec_apply, pushforwardVec_apply, ← Finset.sum_sub_distrib,
        Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    rw [hsum1, hsum2, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) F.card)]

/-- **Finite coupling inequality**: for any nonnegative coupling `W : S × S → ℝ` with marginals
`μ` and `ν`, `tvDistVec μ ν` is bounded above by the disagreement mass
`∑ p : S × S, if p.1 ≠ p.2 then W p else 0`. -/
theorem tvDistVec_le_prob_ne_of_coupling {S : Type*} [Fintype S] [DecidableEq S]
    {μ ν : S → ℝ} {W : S × S → ℝ} (hW : ∀ p, 0 ≤ W p)
    (hmarg₁ : ∀ x : S, ∑ y : S, W (x, y) = μ x) (hmarg₂ : ∀ y : S, ∑ x : S, W (x, y) = ν y) :
    tvDistVec μ ν ≤ ∑ p : S × S, if p.1 ≠ p.2 then W p else 0 := by
  have hsum_eq : ∑ x : S, μ x = ∑ x : S, ν x := by
    simp_rw [← hmarg₁, ← hmarg₂]; exact Finset.sum_comm
  rw [tvDistVec_eq_sup' hsum_eq]
  refine Finset.sup'_le _ _ fun A _ ↦ ?_
  have hdiff (B : Finset S) :
      ∑ x ∈ B, μ x - ∑ x ∈ B, ν x ≤ ∑ p : S × S, if p.1 ≠ p.2 then W p else 0 := by
    have h1 : ∑ x ∈ B, μ x = ∑ x ∈ B, ∑ y ∈ B, W (x, y) + ∑ x ∈ B, ∑ y ∈ Bᶜ, W (x, y) := by
      simp_rw [← hmarg₁, ← Finset.sum_add_distrib, Finset.sum_add_sum_compl B]
    have h2 : ∑ y ∈ B, ν y = ∑ x ∈ B, ∑ y ∈ B, W (x, y) + ∑ x ∈ Bᶜ, ∑ y ∈ B, W (x, y) := by
      simp_rw [← hmarg₂]
      rw [Finset.sum_comm (s := B) (t := Finset.univ)]
      exact (Finset.sum_add_sum_compl B (fun x ↦ ∑ y ∈ B, W (x, y))).symm
    have hnn : 0 ≤ ∑ x ∈ Bᶜ, ∑ y ∈ B, W (x, y) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hW _
    have hsub : ∑ x ∈ B, ∑ y ∈ Bᶜ, W (x, y) ≤ ∑ p : S × S, if p.1 ≠ p.2 then W p else 0 := by
      rw [Fintype.sum_prod_type]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
        fun x _ _ ↦ Finset.sum_nonneg fun y _ ↦ by
          by_cases h : x ≠ y <;> simp [h, hW]).trans' ?_
      refine Finset.sum_le_sum fun x hx ↦ ?_
      have hterm (y : S) (hy : y ∈ Bᶜ) : W (x, y) = if x ≠ y then W (x, y) else 0 := by
        have hne : x ≠ y := fun h ↦ Finset.mem_compl.mp hy (h ▸ hx)
        simp [hne]
      rw [Finset.sum_congr rfl hterm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Bᶜ)
        fun y _ _ ↦ by by_cases h : x ≠ y <;> simp [h, hW]
    linarith
  have hneg : -(∑ x ∈ A, (μ x - ν x)) = ∑ x ∈ Aᶜ, (μ x - ν x) := by
    have htot : ∑ x : S, (μ x - ν x) = 0 := by rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
    linarith [Finset.sum_add_sum_compl A (fun x ↦ μ x - ν x)]
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hAc := hdiff Aᶜ
    simp only [Finset.sum_sub_distrib] at hneg ⊢
    linarith
  · have hA := hdiff A
    rw [Finset.sum_sub_distrib]
    linarith

/-- **Measure-theoretic coupling inequality**: if random variables `X, Y : Ω → S` on a probability
space `(Ω, P)` have laws `μ` and `ν`, then `tvDistVec μ ν ≤ P.real {ω | X ω ≠ Y ω}`. -/
theorem tvDistVec_le_measureReal_ne {Ω S : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {X Y : Ω → S} (hX : Measurable X) (hY : Measurable Y)
    {μ ν : S → ℝ} (hμ : ∀ x : S, μ x = P.real (X ⁻¹' {x}))
    (hν : ∀ x : S, ν x = P.real (Y ⁻¹' {x})) :
    tvDistVec μ ν ≤ P.real {ω | X ω ≠ Y ω} := by
  classical
  let W : S × S → ℝ := fun p ↦ P.real (X ⁻¹' {p.1} ∩ Y ⁻¹' {p.2})
  have hW_nn : ∀ p, 0 ≤ W p := fun _ ↦ measureReal_nonneg
  have hmarg₁ (x : S) : ∑ y : S, W (x, y) = μ x := by
    rw [hμ x]
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset S) : Set S)
        (fun y ↦ X ⁻¹' {x} ∩ Y ⁻¹' {y}) := fun y₁ _ y₂ _ hne ↦
      Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.2.symm.trans h2.2)
    have hmeas : ∀ y ∈ (Finset.univ : Finset S), MeasurableSet (X ⁻¹' {x} ∩ Y ⁻¹' {y}) :=
      fun y _ ↦ (hX (measurableSet_singleton x)).inter (hY (measurableSet_singleton y))
    have hunion : ⋃ y ∈ (Finset.univ : Finset S), (X ⁻¹' {x} ∩ Y ⁻¹' {y}) = X ⁻¹' {x} := by
      ext ω; simp
    rw [← hunion, MeasureTheory.measureReal_biUnion_finset hdisj hmeas]
  have hmarg₂ (y : S) : ∑ x : S, W (x, y) = ν y := by
    rw [hν y]
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset S) : Set S)
        (fun x ↦ X ⁻¹' {x} ∩ Y ⁻¹' {y}) := fun x₁ _ x₂ _ hne ↦
      Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.1.symm.trans h2.1)
    have hmeas : ∀ x ∈ (Finset.univ : Finset S), MeasurableSet (X ⁻¹' {x} ∩ Y ⁻¹' {y}) :=
      fun x _ ↦ (hX (measurableSet_singleton x)).inter (hY (measurableSet_singleton y))
    have hunion : ⋃ x ∈ (Finset.univ : Finset S), (X ⁻¹' {x} ∩ Y ⁻¹' {y}) = Y ⁻¹' {y} := by
      ext ω; simp
    rw [← hunion, MeasureTheory.measureReal_biUnion_finset hdisj hmeas]
  refine (tvDistVec_le_prob_ne_of_coupling hW_nn hmarg₁ hmarg₂).trans_eq ?_
  set D : Finset (S × S) := Finset.univ.filter (fun p : S × S ↦ p.1 ≠ p.2)
  have hsum_D : (∑ p : S × S, if p.1 ≠ p.2 then W p else 0) = ∑ p ∈ D, W p := by
    rw [Finset.sum_filter]
  have hdisj : Set.PairwiseDisjoint (D : Set (S × S))
      (fun p ↦ X ⁻¹' {p.1} ∩ Y ⁻¹' {p.2}) := fun p₁ _ p₂ _ hne ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
  have hmeas : ∀ p ∈ D, MeasurableSet (X ⁻¹' {p.1} ∩ Y ⁻¹' {p.2}) :=
    fun p _ ↦ (hX (measurableSet_singleton p.1)).inter (hY (measurableSet_singleton p.2))
  have hunion : ⋃ p ∈ D, (X ⁻¹' {p.1} ∩ Y ⁻¹' {p.2}) = {ω | X ω ≠ Y ω} := by
    ext ω
    simp only [Set.mem_iUnion, D, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨p, hne, h1, h2⟩ ↦ h1.symm ▸ h2.symm ▸ hne,
      fun hne ↦ ⟨(X ω, Y ω), hne, rfl, rfl⟩⟩
  rw [hsum_D, ← MeasureTheory.measureReal_biUnion_finset hdisj hmeas, hunion]

end PushforwardAndCoupling

/-! ### 3. Vector $\ell^2$-variance and law of total variance -/

section VectorVariance

variable {S : Type*} [Fintype S]

/-- Vector $\ell^2$-variance $\sum_{i = 1}^m \mathrm{Var}_\mu(f_i)$ of a vector observable
`f : S → Fin m → ℝ` under weight vector `μ : S → ℝ`. -/
@[expose] def vecL2Var {m : ℕ} (μ : S → ℝ) (f : S → Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, vecVar μ (fun s ↦ f s i)

/-- Definitional unfolding of `ProbabilityTheory.vecL2Var`. -/
lemma vecL2Var_def {m : ℕ} (μ : S → ℝ) (f : S → Fin m → ℝ) :
    vecL2Var μ f = ∑ i : Fin m, vecVar μ (fun s ↦ f s i) := rfl

/-- Nonnegativity of `ProbabilityTheory.vecL2Var` when `μ` is entrywise nonnegative. -/
lemma vecL2Var_nonneg {m : ℕ} {μ : S → ℝ} (hμ : ∀ x, 0 ≤ μ x) (f : S → Fin m → ℝ) :
    0 ≤ vecL2Var μ f :=
  Finset.sum_nonneg fun i _ ↦ vecVar_nonneg hμ (fun s ↦ f s i)

/-- Pairwise squared-difference formula for `ProbabilityTheory.vecVar`:
$\mathrm{Var}_\mu(g) = \frac{1}{2}\sum_{x, y \in S} \mu(x)\,\mu(y)\,(g(x) - g(y))^2$. -/
theorem vecVar_eq_half_sum_sq_sub {μ : S → ℝ} (hμ : IsProbDist μ) (g : S → ℝ) :
    vecVar μ g = (1 / 2 : ℝ) * ∑ x : S, ∑ y : S, μ x * μ y * (g x - g y) ^ 2 := by
  have hexpand (x y : S) :
      μ x * μ y * (g x - g y) ^ 2 =
        μ x * μ y * g x ^ 2 + μ x * μ y * g y ^ 2 - 2 * (μ x * g x * (μ y * g y)) := by ring
  simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ x : S, ∑ y : S, μ x * μ y * g x ^ 2 = vecExpect μ (fun x ↦ g x ^ 2) := by
    rw [vecExpect_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    calc ∑ y : S, μ x * μ y * g x ^ 2 = (μ x * g x ^ 2) * ∑ y : S, μ y := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = μ x * g x ^ 2 := by rw [hμ.sum_eq_one, mul_one]
  have h2 : ∑ x : S, ∑ y : S, μ x * μ y * g y ^ 2 = vecExpect μ (fun x ↦ g x ^ 2) := by
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring).trans h1
  have h3 : ∑ x : S, ∑ y : S, 2 * (μ x * g x * (μ y * g y)) = 2 * (vecExpect μ g) ^ 2 := by
    simp_rw [← Finset.mul_sum, vecExpect_apply, sq, Finset.sum_mul]
  rw [h1, h2, h3, vecVar_eq_vecExpect_sq_sub hμ]; ring

/-- Pairwise squared-difference formula for `ProbabilityTheory.vecL2Var`:
$\sum_i \mathrm{Var}_\mu(f_i) = \frac{1}{2}\sum_{x, y \in S} \mu(x)\,\mu(y)\sum_i (f_i(x) -
f_i(y))^2$. -/
theorem vecL2Var_eq_half_sum_sq_sub {m : ℕ} {μ : S → ℝ} (hμ : IsProbDist μ)
    (f : S → Fin m → ℝ) :
    vecL2Var μ f =
      (1 / 2 : ℝ) * ∑ x : S, ∑ y : S, μ x * μ y * ∑ i : Fin m, (f x i - f y i) ^ 2 := by
  rw [vecL2Var_def]
  simp_rw [vecVar_eq_half_sum_sq_sub hμ, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum ..).symm

/-- **Law of total variance for Markov powers**: decomposing `vecVar ((P ^ (t + 1)) x) g` by the
first step from `x` yields the conditional variance of the $t$-step expectation plus the expected
$t$-step variance. -/
theorem vecVar_pow_succ_eq_total_var [DecidableEq S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (x : S) (t : ℕ) (g : S → ℝ) :
    vecVar ((P ^ (t + 1)) x) g =
      vecVar (P x) (fun y ↦ vecExpect ((P ^ t) y) g) +
        ∑ y : S, P x y * vecVar ((P ^ t) y) g := by
  have hPt : IsStochasticMatrix (P ^ t) := hP.pow t
  have hP1 : IsStochasticMatrix (P ^ (t + 1)) := hP.pow (t + 1)
  have hx1 : IsProbDist (P x) := ⟨fun y ↦ hP.nonneg x y, hP.row_sum x⟩
  have hxt (y : S) : IsProbDist ((P ^ t) y) := ⟨fun z ↦ hPt.nonneg y z, hPt.row_sum y⟩
  have hxt1 : IsProbDist ((P ^ (t + 1)) x) := ⟨fun z ↦ hP1.nonneg x z, hP1.row_sum x⟩
  have htower (h : S → ℝ) :
      vecExpect ((P ^ (t + 1)) x) h = vecExpect (P x) (fun y ↦ vecExpect ((P ^ t) y) h) := by
    simp only [vecExpect_apply, pow_succ', Matrix.mul_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [vecVar_eq_vecExpect_sq_sub hxt1, vecVar_eq_vecExpect_sq_sub hx1, htower (fun z ↦ g z ^ 2),
    htower g]
  have hsum : ∑ y : S, P x y * vecVar ((P ^ t) y) g =
      vecExpect (P x) (fun y ↦ vecExpect ((P ^ t) y) (fun z ↦ g z ^ 2)) -
        vecExpect (P x) (fun y ↦ (vecExpect ((P ^ t) y) g) ^ 2) := by
    simp_rw [vecVar_eq_vecExpect_sq_sub (hxt _), mul_sub, Finset.sum_sub_distrib, vecExpect_apply]
  linarith

end VectorVariance

end ProbabilityTheory

namespace Matrix
open ProbabilityTheory

/-! ### 4. Bottleneck conductance lower bounds -/

section BottleneckLowerBound

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Probability distribution obtained by conditioning `π` on a subset `A` with positive mass. -/
private noncomputable def condDist (π : S → ℝ) (A : Finset S) (x : S) : ℝ :=
  if x ∈ A then π x / ∑ z ∈ A, π z else 0

private lemma isProbDist_condDist {π : S → ℝ} (hπ : IsProbDist π) {A : Finset S}
    (hA_pos : 0 < ∑ z ∈ A, π z) : IsProbDist (condDist π A) := by
  refine ⟨fun x ↦ ?_, ?_⟩
  · dsimp only [condDist]
    split_ifs
    · exact div_nonneg (hπ.nonneg x) hA_pos.le
    · exact le_rfl
  · simp only [condDist, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div,
      div_self hA_pos.ne']

/-- Step-by-step exit bound from `A`: `∑ x ∈ A, ∑ y ∈ Aᶜ, π x * (P ^ t) x y ≤ t * Q(A, Aᶜ)`. -/
private lemma matrixEdgeFlow_pow_compl_le {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hπ : IsStationaryMeasure P π) (hπ_prob : IsProbDist π)
    (A : Finset S) (t : ℕ) :
    matrixEdgeFlow (P ^ t) π A Aᶜ ≤ (t : ℝ) * matrixEdgeFlow P π A Aᶜ := by
  induction t with
  | zero =>
    have h0 : matrixEdgeFlow (1 : Matrix S S ℝ) π A Aᶜ = 0 := by
      rw [matrixEdgeFlow_def]
      refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦ ?_
      have hne : x ≠ y := fun h ↦ Finset.mem_compl.mp hy (h ▸ hx)
      simp [Matrix.one_apply_ne hne]
    simpa [pow_zero] using h0.le
  | succ t ih =>
    have hPt : IsStochasticMatrix (P ^ t) := hP.pow t
    have hsplit : matrixEdgeFlow (P ^ (t + 1)) π A Aᶜ =
        ∑ z ∈ A, (∑ x ∈ A, π x * (P ^ t) x z) * (∑ y ∈ Aᶜ, P z y) +
          ∑ z ∈ Aᶜ, (∑ x ∈ A, π x * (P ^ t) x z) * (∑ y ∈ Aᶜ, P z y) := by
      rw [matrixEdgeFlow_def, Finset.sum_add_sum_compl A
        (fun z ↦ (∑ x ∈ A, π x * (P ^ t) x z) * (∑ y ∈ Aᶜ, P z y))]
      have hrew : ∑ x ∈ A, ∑ y ∈ Aᶜ, π x * (P ^ (t + 1)) x y =
          ∑ x ∈ A, ∑ y ∈ Aᶜ, ∑ z : S, (π x * (P ^ t) x z) * P z y := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hrew]
      calc ∑ x ∈ A, ∑ y ∈ Aᶜ, ∑ z : S, (π x * (P ^ t) x z) * P z y
          = ∑ x ∈ A, ∑ z : S, ∑ y ∈ Aᶜ, (π x * (P ^ t) x z) * P z y :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ z : S, ∑ x ∈ A, ∑ y ∈ Aᶜ, (π x * (P ^ t) x z) * P z y := Finset.sum_comm
        _ = ∑ z : S, (∑ x ∈ A, π x * (P ^ t) x z) * (∑ y ∈ Aᶜ, P z y) :=
              Finset.sum_congr rfl fun z _ ↦ by
                simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h1 : ∑ z ∈ A, (∑ x ∈ A, π x * (P ^ t) x z) * (∑ y ∈ Aᶜ, P z y) ≤
        matrixEdgeFlow P π A Aᶜ := by
      rw [matrixEdgeFlow_def]
      refine Finset.sum_le_sum fun z _ ↦ ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun y _ ↦ hP.nonneg z y)
      calc ∑ x ∈ A, π x * (P ^ t) x z ≤ ∑ x : S, π x * (P ^ t) x z :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
              fun x _ _ ↦ mul_nonneg (hπ_prob.nonneg x) (hPt.nonneg x z)
        _ = π z := congrFun (hπ.pow t) z
    have h2 : ∑ z ∈ Aᶜ, (∑ x ∈ A, π x * (P ^ t) x z) * (∑ y ∈ Aᶜ, P z y) ≤
        matrixEdgeFlow (P ^ t) π A Aᶜ := by
      rw [matrixEdgeFlow_def, Finset.sum_comm]
      refine Finset.sum_le_sum fun z _ ↦ ?_
      have hrow : ∑ y ∈ Aᶜ, P z y ≤ 1 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Aᶜ)
          fun y _ _ ↦ hP.nonneg z y).trans_eq (hP.row_sum z)
      exact (mul_le_mul_of_nonneg_left hrow
        (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hπ_prob.nonneg x) (hPt.nonneg x z))).trans_eq
        (mul_one _)
    push_cast
    linarith

/-- **Bottleneck conductance worst-case TV lower bound**:
if `0 < ∑ x ∈ A, π x ≤ 1 / 2`, then for every step `t : ℕ`,
`1 / 2 - t * matrixConductanceRatio P π A ≤ P.maxTvDist π t`. -/
theorem sub_mul_matrixConductanceRatio_le_maxTvDist {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hπ : IsStationaryMeasure P π) (hπ_prob : IsProbDist π)
    {A : Finset S} (hA_pos : 0 < ∑ x ∈ A, π x) (hA_half : ∑ x ∈ A, π x ≤ 1 / 2) (t : ℕ) :
    1 / 2 - (t : ℝ) * matrixConductanceRatio P π A ≤ P.maxTvDist π t := by
  let ν := condDist π A
  have hν : IsProbDist ν := isProbDist_condDist hπ_prob hA_pos
  have hνPt : IsProbDist (ν ᵥ* P ^ t) := (hP.pow t).vecMul_isProbDist hν
  have htv_le : tvDistVec (ν ᵥ* P ^ t) π ≤ P.maxTvDist π t :=
    tvDistVec_vecMul_pow_le_maxTvDist P π t hν
  have hevent : ∑ y ∈ A, (ν ᵥ* P ^ t) y - ∑ y ∈ A, π y ≤ tvDistVec (ν ᵥ* P ^ t) π := by
    have habs := abs_sum_sub_le_tvDistVec (hνPt.sum_eq_one.trans hπ_prob.sum_eq_one.symm) A
    rw [Finset.sum_sub_distrib] at habs
    exact (le_abs_self _).trans habs
  have hcompl : ∑ y ∈ Aᶜ, (ν ᵥ* P ^ t) y = matrixEdgeFlow (P ^ t) π A Aᶜ / ∑ z ∈ A, π z := by
    rw [matrixEdgeFlow_def, Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [Matrix.vecMul, dotProduct, ν, condDist, ite_mul, zero_mul, Finset.sum_ite_mem,
      Finset.univ_inter, div_mul_eq_mul_div, ← Finset.sum_div]
  have hcompl_le : ∑ y ∈ Aᶜ, (ν ᵥ* P ^ t) y ≤ (t : ℝ) * matrixConductanceRatio P π A := by
    rw [hcompl, matrixConductanceRatio_def, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (matrixEdgeFlow_pow_compl_le hP hπ hπ_prob A t) hA_pos.le
  have hA_mass : ∑ y ∈ A, (ν ᵥ* P ^ t) y = 1 - ∑ y ∈ Aᶜ, (ν ᵥ* P ^ t) y := by
    linarith [Finset.sum_add_sum_compl A (ν ᵥ* P ^ t), hνPt.sum_eq_one]
  linarith

/-- **Bottleneck conductance mixing-time lower bound**:
for any cut `A` with `0 < ∑ x ∈ A, π x ≤ 1 / 2` and positive conductance ratio, and any
`ε : ℝ` for which `P.maxTvDist π t ≤ ε` is attained,
`(1 / 2 - ε) / matrixConductanceRatio P π A ≤ P.mixingTime π ε`. -/
theorem div_matrixConductanceRatio_le_mixingTime {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hπ : IsStationaryMeasure P π) (hπ_prob : IsProbDist π)
    {A : Finset S} (hA_pos : 0 < ∑ x ∈ A, π x) (hA_half : ∑ x ∈ A, π x ≤ 1 / 2)
    {ε : ℝ} (hΦ_pos : 0 < matrixConductanceRatio P π A)
    (hex : ∃ t : ℕ, P.maxTvDist π t ≤ ε) :
    (1 / 2 - ε) / matrixConductanceRatio P π A ≤ (P.mixingTime π ε : ℝ) := by
  have h1 := sub_mul_matrixConductanceRatio_le_maxTvDist hP hπ hπ_prob hA_pos hA_half
    (P.mixingTime π ε)
  have h2 := maxTvDist_mixingTime_le hex
  rw [div_le_iff₀ hΦ_pos]
  linarith

/-- **Bottleneck conductance quarter-mixing lower bound**: at `ε = 1 / 4`,
`1 / (4 * matrixConductanceRatio P π A) ≤ P.mixingTime π (1 / 4)`. -/
theorem inv_four_mul_matrixConductanceRatio_le_mixingTime_quarter {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hπ : IsStationaryMeasure P π) (hπ_prob : IsProbDist π)
    {A : Finset S} (hA_pos : 0 < ∑ x ∈ A, π x) (hA_half : ∑ x ∈ A, π x ≤ 1 / 2)
    (hΦ_pos : 0 < matrixConductanceRatio P π A) (hex : ∃ t : ℕ, P.maxTvDist π t ≤ 1 / 4) :
    1 / (4 * matrixConductanceRatio P π A) ≤ (P.mixingTime π (1 / 4) : ℝ) := by
  have h := div_matrixConductanceRatio_le_mixingTime hP hπ hπ_prob hA_pos hA_half hΦ_pos hex
  have heq : (1 / 2 - (1 / 4 : ℝ)) / matrixConductanceRatio P π A =
      1 / (4 * matrixConductanceRatio P π A) := by
    have hne := hΦ_pos.ne'
    field_simp [hne]
    norm_num
  linarith

/-- **Kernel bottleneck-ratio mixing-time lower bound**: for a row-stochastic matrix
`M : Matrix.rowStochastic ℝ≥0 S` with induced kernel `κ = Matrix.rowStochastic.toKernel M` and
stationary probability distribution `π` with induced measure `μ = hπ_prob.toPMF.toMeasure`,
if there exists a cut of mass in `(0, 1 / 2]` and `0 < κ.bottleneckRatio μ`, then
`1 / (4 * κ.bottleneckRatio μ) ≤ (M.val.map ((↑) : ℝ≥0 → ℝ)).mixingTime π (1 / 4)`. -/
theorem inv_four_mul_bottleneckRatio_le_mixingTime_quarter [MeasurableSpace S]
    [MeasurableSingletonClass S] (M : Matrix.rowStochastic ℝ≥0 S) {π : S → ℝ}
    (hπ : IsStationaryMeasure (M.val.map ((↑) : ℝ≥0 → ℝ)) π) (hπ_prob : IsProbDist π)
    (hne : {A : Set S | 0 < hπ_prob.toPMF.toMeasure.real A ∧
      hπ_prob.toPMF.toMeasure.real A ≤ 1 / 2}.Nonempty)
    (hΦ_pos : 0 < (Matrix.rowStochastic.toKernel M).bottleneckRatio hπ_prob.toPMF.toMeasure)
    (hex : ∃ t : ℕ, (M.val.map ((↑) : ℝ≥0 → ℝ)).maxTvDist π t ≤ 1 / 4) :
    1 / (4 * (Matrix.rowStochastic.toKernel M).bottleneckRatio hπ_prob.toPMF.toMeasure) ≤
      ((M.val.map ((↑) : ℝ≥0 → ℝ)).mixingTime π (1 / 4) : ℝ) := by
  classical
  have hP : IsStochasticMatrix (M.val.map ((↑) : ℝ≥0 → ℝ)) := by
    refine ⟨fun x y ↦ NNReal.coe_nonneg _, fun x ↦ ?_⟩
    simp only [Matrix.map_apply, ← NNReal.coe_sum,
      Matrix.sum_row_of_mem_rowStochastic M.property x, NNReal.coe_one]
  obtain ⟨Aset, ⟨hA₀, hA₁⟩, hEq⟩ :=
    Kernel.exists_mem_conductanceRatio_eq_bottleneckRatio
      (Matrix.rowStochastic.toKernel M) hπ_prob.toPMF.toMeasure hne
  let A : Finset S := Finset.univ.filter (· ∈ Aset)
  have hAcoe : (A : Set S) = Aset := by ext x; simp [A]
  have hmass : hπ_prob.toPMF.toMeasure.real Aset = ∑ x ∈ A, π x := by
    rw [← hAcoe, ← MeasureTheory.sum_measureReal_singleton]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      hπ_prob.toReal_toPMF_apply]
  have hA_pos : 0 < ∑ x ∈ A, π x := hmass ▸ hA₀
  have hA_half : ∑ x ∈ A, π x ≤ 1 / 2 := hmass ▸ hA₁
  have hratio : matrixConductanceRatio (M.val.map ((↑) : ℝ≥0 → ℝ)) π A =
      (Matrix.rowStochastic.toKernel M).bottleneckRatio hπ_prob.toPMF.toMeasure := by
    rw [matrixConductanceRatio_eq_kernel_conductanceRatio M hπ_prob A, hAcoe, hEq]
  rw [← hratio]
  exact inv_four_mul_matrixConductanceRatio_le_mixingTime_quarter hP hπ hπ_prob hA_pos hA_half
    (hratio.symm ▸ hΦ_pos) hex

end BottleneckLowerBound

/-! ### 5. Good-starting-states TV bound -/

section GoodStartingStates

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Good-starting-states total-variation bound**:
for any nonempty set `A : Finset S` and times `t₀ t : ℕ`,
$$d(t_0 + t) \le \max_{x \in A} d_{\mathrm{TV}}(P^t(x, \cdot), \pi)
  + \max_{x \in S} P^{t_0}(x, A^{\mathrm{c}}).$$ -/
theorem maxTvDist_add_le_sup'_add_exit [Nonempty S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hπ_prob : IsProbDist π)
    {A : Finset S} (hA : A.Nonempty) (t₀ t : ℕ) :
    P.maxTvDist π (t₀ + t) ≤
      A.sup' hA (fun x ↦ tvDistVec ((P ^ t) x) π) +
        Finset.univ.sup' Finset.univ_nonempty (fun x ↦ ∑ y ∈ Aᶜ, (P ^ t₀) x y) := by
  have hPt₀ : IsStochasticMatrix (P ^ t₀) := hP.pow t₀
  have hPt : IsStochasticMatrix (P ^ t) := hP.pow t
  rw [maxTvDist_eq_sup']
  refine Finset.sup'_le _ _ fun x _ ↦ ?_
  have hrow_prob : IsProbDist ((P ^ t₀) x) := ⟨fun y ↦ hPt₀.nonneg x y, hPt₀.row_sum x⟩
  have hrow_eq : (P ^ (t₀ + t)) x = ((P ^ t₀) x) ᵥ* (P ^ t) := by
    ext z; simp [pow_add, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  rw [hrow_eq]
  refine (tvDistVec_vecMul_le_sum (P ^ t) π hrow_prob).trans ?_
  rw [← Finset.sum_add_sum_compl A (fun y ↦ (P ^ t₀) x y * tvDistVec ((P ^ t) y) π)]
  refine add_le_add ?_ ?_
  · set M₁ := A.sup' hA (fun y ↦ tvDistVec ((P ^ t) y) π)
    have hM₁_nn : 0 ≤ M₁ := by
      obtain ⟨a, ha⟩ := hA
      exact (tvDistVec_nonneg _ _).trans (Finset.le_sup' (fun y ↦ tvDistVec ((P ^ t) y) π) ha)
    calc ∑ y ∈ A, (P ^ t₀) x y * tvDistVec ((P ^ t) y) π
        ≤ ∑ y ∈ A, (P ^ t₀) x y * M₁ := Finset.sum_le_sum fun y hy ↦
            mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun z ↦ tvDistVec ((P ^ t) z) π) hy) (hPt₀.nonneg x y)
      _ = (∑ y ∈ A, (P ^ t₀) x y) * M₁ := (Finset.sum_mul ..).symm
      _ ≤ 1 * M₁ := mul_le_mul_of_nonneg_right
            ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
              fun y _ _ ↦ hPt₀.nonneg x y).trans_eq (hPt₀.row_sum x)) hM₁_nn
      _ = M₁ := one_mul M₁
  · have hcompl : ∑ y ∈ Aᶜ, (P ^ t₀) x y * tvDistVec ((P ^ t) y) π ≤ ∑ y ∈ Aᶜ, (P ^ t₀) x y := by
      refine Finset.sum_le_sum fun y _ ↦ ?_
      have hPy : IsProbDist ((P ^ t) y) := ⟨fun z ↦ hPt.nonneg y z, hPt.row_sum y⟩
      exact (mul_le_mul_of_nonneg_left (tvDistVec_le_one hPy hπ_prob)
        (hPt₀.nonneg x y)).trans_eq (mul_one _)
    exact hcompl.trans
      (Finset.le_sup' (fun z ↦ ∑ y ∈ Aᶜ, (P ^ t₀) z y) (Finset.mem_univ x))

end GoodStartingStates

/-! ### 6. Permutation invariance and symmetry projection -/

section SymmetryProjection

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Permutation invariance of matrix powers**: if `g : Equiv.Perm S` leaves `P` invariant, then
`(P ^ t) (g x) (g y) = (P ^ t) x y` for all `t : ℕ` and `x, y : S`. -/
theorem pow_apply_eq_of_perm_invariance {P : Matrix S S ℝ} {g : Equiv.Perm S}
    (hg : ∀ a b : S, P (g a) (g b) = P a b) (t : ℕ) (x y : S) :
    (P ^ t) (g x) (g y) = (P ^ t) x y := by
  induction t generalizing x y with
  | zero =>
    by_cases hxy : x = y
    · subst hxy; simp [pow_zero]
    · have hne : g x ≠ g y := fun h ↦ hxy (g.injective h)
      simp [pow_zero, Matrix.one_apply_ne hxy, Matrix.one_apply_ne hne]
  | succ t ih =>
    simp only [pow_succ, Matrix.mul_apply]
    rw [← Equiv.sum_comp g]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [ih x z, hg z y]

/-- **Symmetry-projection total-variation equality**:
if `π` is constant on the fibers of `φ : S → T`, and for every `x, y : S` with `φ x = φ y` there
exists an automorphism `g : Equiv.Perm S` of `P` fixing `x₀` and sending `x` to `y`, then the
$t$-step total-variation distance from `x₀` equals that of the `φ`-pushed-forward laws. -/
theorem tvDistVec_pow_eq_pushforward_of_symmetry {T : Type*} [Fintype T] [DecidableEq T]
    {P : Matrix S S ℝ} {π : S → ℝ} (φ : S → T) (x₀ : S)
    (hπ_fiber : ∀ x y : S, φ x = φ y → π x = π y)
    (hsym : ∀ x y : S, φ x = φ y →
      ∃ g : Equiv.Perm S, g x₀ = x₀ ∧ g x = y ∧ ∀ a b : S, P (g a) (g b) = P a b)
    (t : ℕ) :
    tvDistVec ((P ^ t) x₀) π =
      tvDistVec (pushforwardVec φ ((P ^ t) x₀)) (pushforwardVec φ π) := by
  refine tvDistVec_pushforwardVec_eq_of_fiber_const φ ?_ hπ_fiber
  intro x y hφ
  obtain ⟨g, hx₀, hxy, hg⟩ := hsym x y hφ
  calc (P ^ t) x₀ x = (P ^ t) (g x₀) (g x) := (pow_apply_eq_of_perm_invariance hg t x₀ x).symm
    _ = (P ^ t) x₀ y := by rw [hx₀, hxy]

end SymmetryProjection

/-! ### 7. Contractive vector Markov chain variance bound -/

section ContractiveVectorVariance

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Cauchy–Schwarz on `Fin m`: `∑ i, a i ^ 2 ≤ (∑ i, |a i|) ^ 2` and
`(∑ i, |a i|) ^ 2 ≤ m * ∑ i, a i ^ 2`. -/
private lemma sq_sum_abs_le_card_mul_sum_sq {m : ℕ} (a : Fin m → ℝ) :
    (∑ i : Fin m, |a i|) ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, a i ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ |a i|)
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sq_abs] using hcs

private lemma sum_sq_le_sq_sum_abs {m : ℕ} (a : Fin m → ℝ) :
    ∑ i : Fin m, a i ^ 2 ≤ (∑ i : Fin m, |a i|) ^ 2 := by
  rw [Finset.sum_congr rfl fun i _ ↦ (sq_abs (a i)).symm]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _

/-- One-step contraction of the conditional variance term inside the law of total variance. -/
private lemma vecL2Var_expect_pow_le {m : ℕ} {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (f : S → Fin m → ℝ) {r : ℝ}
    (hcontract : ∀ t : ℕ, ∀ x y : S,
      ∑ i : Fin m, |vecExpect ((P ^ t) x) (fun s ↦ f s i) -
          vecExpect ((P ^ t) y) (fun s ↦ f s i)| ≤
        r ^ t * ∑ i : Fin m, |f x i - f y i|)
    (x : S) (t : ℕ) :
    vecL2Var (P x) (fun y i ↦ vecExpect ((P ^ t) y) (fun s ↦ f s i)) ≤
      (m : ℝ) * (r ^ 2) ^ t * vecL2Var (P x) f := by
  have hx : IsProbDist (P x) := ⟨fun y ↦ hP.nonneg x y, hP.row_sum x⟩
  rw [vecL2Var_eq_half_sum_sq_sub hx, vecL2Var_eq_half_sum_sq_sub hx]
  have hfac : (m : ℝ) * (r ^ 2) ^ t *
      ((1 / 2 : ℝ) * ∑ y : S, ∑ z : S, P x y * P x z * ∑ i : Fin m, (f y i - f z i) ^ 2) =
      (1 / 2 : ℝ) * ∑ y : S, ∑ z : S,
        P x y * P x z * ((m : ℝ) * (r ^ 2) ^ t * ∑ i : Fin m, (f y i - f z i) ^ 2) := by
    rw [mul_left_comm ((m : ℝ) * (r ^ 2) ^ t) (1 / 2 : ℝ)]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  rw [hfac]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun z _ ↦
    mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hP.nonneg x y) (hP.nonneg x z))) (by norm_num)
  have h1 := sum_sq_le_sq_sum_abs
    (fun i : Fin m ↦ vecExpect ((P ^ t) y) (fun s ↦ f s i) -
      vecExpect ((P ^ t) z) (fun s ↦ f s i))
  have h2 : (∑ i : Fin m, |vecExpect ((P ^ t) y) (fun s ↦ f s i) -
      vecExpect ((P ^ t) z) (fun s ↦ f s i)|) ^ 2 ≤
      (r ^ t * ∑ i : Fin m, |f y i - f z i|) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (hcontract t y z) 2
  have h3 := sq_sum_abs_le_card_mul_sum_sq (fun i : Fin m ↦ f y i - f z i)
  have hrpow : (r ^ t) ^ 2 = (r ^ 2) ^ t := by rw [← pow_mul, ← pow_mul, mul_comm]
  have h4 : (r ^ t * ∑ i : Fin m, |f y i - f z i|) ^ 2 ≤
      (m : ℝ) * (r ^ 2) ^ t * ∑ i : Fin m, (f y i - f z i) ^ 2 := by
    rw [mul_pow, hrpow]
    calc (r ^ 2) ^ t * (∑ i : Fin m, |f y i - f z i|) ^ 2
        ≤ (r ^ 2) ^ t * ((m : ℝ) * ∑ i : Fin m, (f y i - f z i) ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (pow_nonneg (sq_nonneg r) t)
      _ = (m : ℝ) * (r ^ 2) ^ t * ∑ i : Fin m, (f y i - f z i) ^ 2 := by ring
  exact h1.trans (h2.trans h4)

/-- Geometric-sum bound for `r ∈ [0, 1)`: `∑ k ∈ range t, (r ^ 2) ^ k ≤ min t (1 - r ^ 2)⁻¹`. -/
private lemma sum_geom_sq_le_min {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℕ) :
    ∑ k ∈ Finset.range t, (r ^ 2) ^ k ≤ min (t : ℝ) (1 - r ^ 2)⁻¹ := by
  have hr2_nn : 0 ≤ r ^ 2 := sq_nonneg r
  have hr2_lt : r ^ 2 < 1 := by nlinarith
  have h1sub : 0 < 1 - r ^ 2 := sub_pos.mpr hr2_lt
  refine le_min ?_ ?_
  · calc ∑ k ∈ Finset.range t, (r ^ 2) ^ k
        ≤ ∑ _k ∈ Finset.range t, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ pow_le_one₀ hr2_nn hr2_lt.le
      _ = (t : ℝ) := by simp
  · rw [geom_sum_eq hr2_lt.ne]
    have hnum : (r ^ 2) ^ t - 1 ≤ 0 := sub_nonpos.mpr (pow_le_one₀ hr2_nn hr2_lt.le)
    have hrew : ((r ^ 2) ^ t - 1) / (r ^ 2 - 1) = (1 - (r ^ 2) ^ t) / (1 - r ^ 2) := by
      have hne : r ^ 2 - 1 ≠ 0 := (sub_neg.mpr hr2_lt).ne
      have hne' : 1 - r ^ 2 ≠ 0 := h1sub.ne'
      field_simp [hne, hne']; ring
    rw [hrew, div_le_iff₀ h1sub, inv_mul_cancel₀ h1sub.ne']
    linarith [pow_nonneg hr2_nn t, hnum]

/-- **Contractive vector Markov chain variance bound**:
if `f : S → Fin m → ℝ` is $\ell^1$-contractive under `P^t` with rate `r ∈ [0, 1)`, then
$$\max_{x \in S} \sum_{i=1}^m \mathrm{Var}_{P^t(x, \cdot)}(f_i)
  \le m\,\left(\max_{x \in S} \sum_{i=1}^m \mathrm{Var}_{P(x, \cdot)}(f_i)\right)\,
    \min\!\bigl(t,\,(1 - r^2)^{-1}\bigr).$$ -/
theorem sup'_vecL2Var_pow_le [Nonempty S] {m : ℕ} {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (f : S → Fin m → ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hcontract : ∀ t : ℕ, ∀ x y : S,
      ∑ i : Fin m, |vecExpect ((P ^ t) x) (fun s ↦ f s i) -
          vecExpect ((P ^ t) y) (fun s ↦ f s i)| ≤
        r ^ t * ∑ i : Fin m, |f x i - f y i|)
    (t : ℕ) :
    Finset.univ.sup' Finset.univ_nonempty (fun x ↦ vecL2Var ((P ^ t) x) f) ≤
      (m : ℝ) * Finset.univ.sup' Finset.univ_nonempty (fun x ↦ vecL2Var (P x) f) *
        min (t : ℝ) (1 - r ^ 2)⁻¹ := by
  set V₁ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun x ↦ vecL2Var (P x) f)
  have hV₁_nn : 0 ≤ V₁ := by
    obtain ⟨x₀⟩ := ‹Nonempty S›
    exact (vecL2Var_nonneg (fun y ↦ hP.nonneg x₀ y) f).trans
      (Finset.le_sup' (fun x ↦ vecL2Var (P x) f) (Finset.mem_univ x₀))
  have hgeom : ∀ n : ℕ,
      Finset.univ.sup' Finset.univ_nonempty (fun x ↦ vecL2Var ((P ^ n) x) f) ≤
        (m : ℝ) * V₁ * ∑ k ∈ Finset.range n, (r ^ 2) ^ k := by
    intro n
    induction n with
    | zero =>
      refine Finset.sup'_le _ _ fun x _ ↦ ?_
      have h0 : vecL2Var ((1 : Matrix S S ℝ) x) f = 0 := by
        rw [vecL2Var_def]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have h1 : IsProbDist ((1 : Matrix S S ℝ) x) :=
          ⟨fun y ↦ isStochasticMatrix_one.nonneg x y, isStochasticMatrix_one.row_sum x⟩
        rw [vecVar_eq_half_sum_sq_sub h1]
        have hinner : ∑ y : S, ∑ z : S,
            (1 : Matrix S S ℝ) x y * (1 : Matrix S S ℝ) x z * (f y i - f z i) ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun z _ ↦ ?_
          by_cases hy : x = y <;> by_cases hz : x = z
          · subst hy; subst hz; simp
          · simp [Matrix.one_apply_ne hz]
          · simp [Matrix.one_apply_ne hy]
          · simp [Matrix.one_apply_ne hy]
        rw [hinner, mul_zero]
      simp [pow_zero, h0]
    | succ n ih =>
      refine Finset.sup'_le _ _ fun x _ ↦ ?_
      have htv : vecL2Var ((P ^ (n + 1)) x) f =
          vecL2Var (P x) (fun y i ↦ vecExpect ((P ^ n) y) (fun s ↦ f s i)) +
            ∑ y : S, P x y * vecL2Var ((P ^ n) y) f := by
        rw [vecL2Var_def, vecL2Var_def]
        simp_rw [vecVar_pow_succ_eq_total_var hP x n, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum ..).symm
      rw [htv]
      have hfirst : vecL2Var (P x) (fun y i ↦ vecExpect ((P ^ n) y) (fun s ↦ f s i)) ≤
          (m : ℝ) * (r ^ 2) ^ n * V₁ :=
        (vecL2Var_expect_pow_le hP f hcontract x n).trans
          (mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun z ↦ vecL2Var (P z) f) (Finset.mem_univ x))
            (mul_nonneg (Nat.cast_nonneg m) (pow_nonneg (sq_nonneg r) n)))
      set Vn : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun z ↦ vecL2Var ((P ^ n) z) f)
      have hsecond : ∑ y : S, P x y * vecL2Var ((P ^ n) y) f ≤ Vn := calc
        ∑ y : S, P x y * vecL2Var ((P ^ n) y) f ≤ ∑ y : S, P x y * Vn :=
          Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun z ↦ vecL2Var ((P ^ n) z) f) (Finset.mem_univ y))
            (hP.nonneg x y)
        _ = Vn := by rw [← Finset.sum_mul, hP.row_sum x, one_mul]
      rw [Finset.sum_range_succ, mul_add]
      linarith
  exact (hgeom t).trans (mul_le_mul_of_nonneg_left (sum_geom_sq_le_min hr0 hr1 t)
    (mul_nonneg (Nat.cast_nonneg m) hV₁_nn))

end ContractiveVectorVariance

/-! ### 8. Concrete nontrivial witnesses on `Matrix.flipChainFinTwo` -/

section Witnesses

private lemma isProbDist_uniformFinTwo : IsProbDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) :=
  ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩

/-- Concrete witness: the singleton cut `{0}` in `Matrix.flipChainFinTwo` under the uniform
distribution `(1/2, 1/2)` has ergodic edge flow `1 / 8`. -/
lemma matrixEdgeFlow_flipChainFinTwo_singleton_zero :
    matrixEdgeFlow flipChainFinTwo (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) {0} ({0}ᶜ) = 1 / 8 := by
  have hcompl : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  rw [matrixEdgeFlow_def, hcompl]
  norm_num [flipChainFinTwo_apply]

/-- Concrete witness: the singleton cut `{0}` in `Matrix.flipChainFinTwo` under the uniform
distribution `(1/2, 1/2)` has conductance ratio `1 / 4`. -/
lemma matrixConductanceRatio_flipChainFinTwo_singleton_zero :
    matrixConductanceRatio flipChainFinTwo (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) {0} = 1 / 4 := by
  rw [matrixConductanceRatio_def, matrixEdgeFlow_flipChainFinTwo_singleton_zero]
  norm_num

private lemma isPrimitive_flipChainFinTwo : flipChainFinTwo.IsPrimitive := by
  refine ⟨isStochasticMatrix_flipChainFinTwo.nonneg, 1, Nat.one_pos, fun i j ↦ ?_⟩
  rw [pow_one, flipChainFinTwo_apply]
  split_ifs <;> norm_num

/-- Concrete witness: the bottleneck lower bound yields `1 ≤ flipChainFinTwo.mixingTime π (1 / 4)`
for the uniform stationary distribution `π = (1/2, 1/2)`. -/
theorem one_le_mixingTime_quarter_flipChainFinTwo :
    1 ≤ flipChainFinTwo.mixingTime (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (1 / 4) := by
  have hstat : IsStationaryMeasure flipChainFinTwo (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) :=
    isReversibleMeasure_flipChainFinTwo.isStationaryMeasure isStochasticMatrix_flipChainFinTwo
  obtain ⟨t, ht⟩ := isPrimitive_flipChainFinTwo.exists_forall_tvDistVec_vecMul_pow_le
    isStochasticMatrix_flipChainFinTwo hstat isProbDist_uniformFinTwo
    (by norm_num : (0 : ℝ) < 1 / 4)
  have hex : ∃ t : ℕ, flipChainFinTwo.maxTvDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) t ≤ 1 / 4 :=
    ⟨t, maxTvDist_le_of_forall (by norm_num) ht⟩
  have hbound := inv_four_mul_matrixConductanceRatio_le_mixingTime_quarter
    isStochasticMatrix_flipChainFinTwo hstat isProbDist_uniformFinTwo
    (A := {0}) (by norm_num) (by norm_num)
    (by rw [matrixConductanceRatio_flipChainFinTwo_singleton_zero]; norm_num) hex
  rw [matrixConductanceRatio_flipChainFinTwo_singleton_zero] at hbound
  norm_num at hbound
  exact_mod_cast hbound

/-- Concrete witness: the contractive variance bound applies to `flipChainFinTwo` with
coordinate observable `f x 0 = if x = 0 then 0 else 1` and contraction factor `r = 1 / 2`. -/
theorem sup'_vecL2Var_pow_flipChainFinTwo_le (t : ℕ) :
    Finset.univ.sup' Finset.univ_nonempty
        (fun x : Fin 2 ↦ vecL2Var ((flipChainFinTwo ^ t) x)
          (fun s (_ : Fin 1) ↦ if s = 0 then (0 : ℝ) else 1)) ≤
      (3 / 16 : ℝ) * min (t : ℝ) (4 / 3 : ℝ) := by
  let f : Fin 2 → Fin 1 → ℝ := fun s _ ↦ if s = 0 then (0 : ℝ) else 1
  have hpow : ∀ n : ℕ, ∀ x : Fin 2,
      vecExpect ((flipChainFinTwo ^ n) x) (fun s ↦ f s 0) =
        (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ n * (f x 0 - 1 / 2) := by
    intro n
    induction n with
    | zero =>
      intro x
      simp only [pow_zero, vecExpect_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, one_mul, add_sub_cancel]
    | succ n ih =>
      intro x
      have hstep : vecExpect ((flipChainFinTwo ^ (n + 1)) x) (fun s ↦ f s 0) =
          vecExpect (flipChainFinTwo x)
            (fun y ↦ vecExpect ((flipChainFinTwo ^ n) y) (fun s ↦ f s 0)) := by
        simp only [vecExpect_apply, pow_succ', Matrix.mul_apply]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hstep]
      simp_rw [ih]
      fin_cases x <;>
        simp [vecExpect_apply, Fin.sum_univ_two, flipChainFinTwo_apply, f, pow_succ] <;> ring
  have hcontract : ∀ n : ℕ, ∀ x y : Fin 2,
      ∑ i : Fin 1, |vecExpect ((flipChainFinTwo ^ n) x) (fun s ↦ f s i) -
          vecExpect ((flipChainFinTwo ^ n) y) (fun s ↦ f s i)| ≤
        (1 / 2 : ℝ) ^ n * ∑ i : Fin 1, |f x i - f y i| := by
    intro n x y
    simp only [Fin.sum_univ_one, hpow n x, hpow n y]
    rw [show ((1 / 2 : ℝ) + (1 / 2 : ℝ) ^ n * (f x 0 - 1 / 2)) -
        ((1 / 2 : ℝ) + (1 / 2 : ℝ) ^ n * (f y 0 - 1 / 2)) =
        (1 / 2 : ℝ) ^ n * (f x 0 - f y 0) by ring,
      abs_mul, abs_of_nonneg (by positivity)]
  have hV₁ :
      Finset.univ.sup' Finset.univ_nonempty (fun x : Fin 2 ↦ vecL2Var (flipChainFinTwo x) f) =
        3 / 16 := by
    have hval (x : Fin 2) : vecL2Var (flipChainFinTwo x) f = 3 / 16 := by
      fin_cases x <;>
        norm_num [vecL2Var_def, Fin.sum_univ_one, vecVar_apply, vecExpect_apply,
          Fin.sum_univ_two, flipChainFinTwo_apply, f]
    refine le_antisymm (Finset.sup'_le _ _ fun x _ ↦ (hval x).le) ?_
    exact (hval 0).symm.le.trans
      (Finset.le_sup' (fun x : Fin 2 ↦ vecL2Var (flipChainFinTwo x) f) (Finset.mem_univ 0))
  have hmain := sup'_vecL2Var_pow_le isStochasticMatrix_flipChainFinTwo f
    (r := 1 / 2) (by norm_num) (by norm_num) hcontract t
  rw [hV₁] at hmain
  norm_num at hmain ⊢
  exact hmain

end Witnesses

end Matrix
