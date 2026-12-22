/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Data.Matrix.Sinkhorn.Basic

import TauCeti.Analysis.Convex.FenchelRockafellar
import TauCeti.Data.Matrix.Scaling.Support

/-!
# Sparse-Support Finite Entropic Optimal Transport and Partial-Minimization Smoothness

Sparse-support finite entropic optimal transport, normalized softmax duality, and exact
partial-minimization `L`-smoothness preservation on `WithLp 2 (H₁ × H₂)`.

## Main declarations
* `Matrix.sparseTransportPolytope`: nonnegative matrices with marginals `(a, b)` supported on `S`.
* `Matrix.sparseEntropicObj`, `Matrix.sparseGibbsKernel`, `Matrix.sparseEntropicOpt`: objective,
  `γ * Matrix.relEntropy` bridge, strict convexity, unique minimizer.
* `Matrix.sparseEntropicDual`, `Matrix.sparseGibbsCoupling`: normalized softmax dual, Gibbs
  coupling, weak duality, zero-gap iff, gap identity, and `sparseEntropicDual_optimality_tfae`.
* `Matrix.HasStrictSupportFeasible`, `Matrix.exists_isMinOn_sparseEntropicDual_iff`,
  `Matrix.sInf_sparseEntropicObj_eq_neg_sInf_sparseEntropicDual`: Sinkhorn–Brualdi–Menon
  attainment and unconditional strong duality via
  `TauCeti.exists_iInf_add_eq_neg_fenchelConjugate_sub_of_continuousAt`.
* `Matrix.tendsto_sinkhornPlan_iterate_sparseEntropicOpt`: Sinkhorn convergence bridge.
* `TauCeti.convexOn_partialMin`, `TauCeti.HasLipschitzGrad.partialMin_cocoercive`,
  `TauCeti.HasLipschitzGrad.partialMin`, `TauCeti.strict_smoothness_improvement_witness`.
* Non-vacuity and sharpness witnesses on `Fin 2 × Fin 2`.

## References

* Ekaterina Kotliarova, Alexander Gasnikov, Evgenia Gasnikova, Demyan Yarmoshik, *Finding
  equilibrium in two-stage traffic assignment model*, arXiv:2012.04516 (2020) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators RealInnerProductSpace

namespace Matrix

/-! ### Sparse transport polytope -/
section Polytope
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

section PolytopeDefs
variable (S : Finset (ι × κ)) (a : ι → ℝ) (b : κ → ℝ)
/-- Nonnegative matrices with marginals `(a, b)` vanishing outside `S : Finset (ι × κ)`. -/
def sparseTransportPolytope : Set (Matrix ι κ ℝ) :=
  {P | (∀ i j, 0 ≤ P i j) ∧ HasMarginals P a b ∧ ∀ i j, (i, j) ∉ S → P i j = 0}

theorem sparseTransportPolytope_def : sparseTransportPolytope S a b =
    {P | (∀ i j, 0 ≤ P i j) ∧ HasMarginals P a b ∧ ∀ i j, (i, j) ∉ S → P i j = 0} := rfl

theorem mem_sparseTransportPolytope_iff {S : Finset (ι × κ)} {a : ι → ℝ}
    {b : κ → ℝ} {P : Matrix ι κ ℝ} : P ∈ sparseTransportPolytope S a b ↔
      (∀ i j, 0 ≤ P i j) ∧ HasMarginals P a b ∧ ∀ i j, (i, j) ∉ S → P i j = 0 := Iff.rfl

private lemma sparseTransportPolytope_eq_inter :
    sparseTransportPolytope S a b = {P : Matrix ι κ ℝ | (∀ i j, 0 ≤ P i j) ∧ HasMarginals P a b} ∩
      {P : Matrix ι κ ℝ | ∀ i j, (i, j) ∉ S → P i j = 0} := by
  ext P; simp [mem_sparseTransportPolytope_iff, and_assoc]

/-- The sparse transport polytope `sparseTransportPolytope S a b` is convex. -/
theorem convex_sparseTransportPolytope : Convex ℝ (sparseTransportPolytope S a b) := by
  rw [sparseTransportPolytope_eq_inter]
  exact (convex_setOf_nonneg_hasMarginals a b).inter fun _ hP _ hQ _ _ _ _ _ i j hij ↦ by
    simp [hP i j hij, hQ i j hij]

/-- The sparse transport polytope `sparseTransportPolytope S a b` is compact. -/
theorem isCompact_sparseTransportPolytope : IsCompact (sparseTransportPolytope S a b) := by
  rw [sparseTransportPolytope_eq_inter]
  refine (isCompact_setOf_nonneg_hasMarginals a b).inter_right ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_eq (by fun_prop) continuous_const

/-- The sparse transport polytope `sparseTransportPolytope S a b` is closed. -/
theorem isClosed_sparseTransportPolytope : IsClosed (sparseTransportPolytope S a b) :=
  (isCompact_sparseTransportPolytope S a b).isClosed
end PolytopeDefs

/-- Enlarging the support enlarges the sparse transport polytope. -/
theorem sparseTransportPolytope_mono {S T : Finset (ι × κ)} (hST : S ⊆ T) (a : ι → ℝ)
    (b : κ → ℝ) : sparseTransportPolytope S a b ⊆ sparseTransportPolytope T a b :=
  fun _ hP ↦ ⟨hP.1, hP.2.1, fun _ _ h ↦ hP.2.2 _ _ (fun hS ↦ h (hST hS))⟩

/-- Weighted sum over `S` equals the full double sum whenever `P` vanishes outside `S`. -/
theorem sum_eq_sum_sum_of_support {S : Finset (ι × κ)} {P : Matrix ι κ ℝ}
    (hsupp : ∀ i j, (i, j) ∉ S → P i j = 0) (f : ι × κ → ℝ) :
    ∑ p ∈ S, P p.1 p.2 * f p = ∑ i, ∑ j, P i j * f (i, j) := by
  rw [← Fintype.sum_prod_type (fun p : ι × κ ↦ P p.1 p.2 * f p)]
  exact Finset.sum_subset (Finset.subset_univ S) fun p _ hp ↦ by rw [hsupp p.1 p.2 hp, zero_mul]

private lemma sum_sum_mul_add_split (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    ∑ i, ∑ j, P i j * (u i + v j) = (∑ i, (∑ j, P i j) * u i) + ∑ j, (∑ i, P i j) * v j := by
  simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm

private lemma sum_mul_linear_comb {α : Type*} [Fintype α] (w x y : α → ℝ) (c d : ℝ) :
    ∑ i, w i * (c * x i + d * y i) = c * (∑ i, w i * x i) + d * ∑ i, w i * y i := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_mul_const_mul {α : Type*} [Fintype α] (w x : α → ℝ) (t : ℝ) :
    ∑ i, w i * (t * x i) = t * ∑ i, w i * x i := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hasDerivAt_sum_mul_add {α : Type*} [Fintype α] (w x y : α → ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∑ i, w i * (x i + t * y i)) (∑ i, w i * y i) 0 :=
  HasDerivAt.fun_sum fun i _ ↦ by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (y i)).const_add (x i)).const_mul (w i)

section PolytopeMem
variable {S : Finset (ι × κ)} {a : ι → ℝ} {b : κ → ℝ} {P : Matrix ι κ ℝ}
/-- Total mass of a feasible sparse plan over `S` equals the row marginal mass `∑ i, a i`. -/
theorem sum_eq_sum_row_of_mem_sparseTransportPolytope (hP : P ∈ sparseTransportPolytope S a b) :
    ∑ p ∈ S, P p.1 p.2 = ∑ i, a i := by
  have h1 := sum_eq_sum_sum_of_support hP.2.2 (fun _ ↦ (1 : ℝ)); simp only [mul_one] at h1
  rw [h1]; exact Finset.sum_congr rfl fun i _ ↦ ((hasMarginals_def P a b).1 hP.2.1).1 i

/-- Feasibility of `sparseTransportPolytope S a b` implies total mass balance `∑ a = ∑ b`. -/
theorem sum_row_eq_sum_col_of_mem_sparseTransportPolytope (hP : P ∈ sparseTransportPolytope S a b) :
    ∑ i, a i = ∑ j, b j := hP.2.1.sum_eq

/-- A feasible plan with `∑ i, a i = 1` defines a simplex weight vector on `S`. -/
theorem isSimplexWeightOn_of_mem_sparseTransportPolytope (hP : P ∈ sparseTransportPolytope S a b)
    (ha : ∑ i, a i = 1) : S.IsSimplexWeightOn (fun p ↦ P p.1 p.2) :=
  Finset.isSimplexWeightOn_iff.2
    ⟨fun p _ ↦ hP.1 p.1 p.2, (sum_eq_sum_row_of_mem_sparseTransportPolytope hP).trans ha⟩

/-- Pairing a feasible sparse plan with separable potentials `(u, v)` reduces to the marginals. -/
theorem sum_mul_add_of_mem_sparseTransportPolytope (hP : P ∈ sparseTransportPolytope S a b)
    (u : ι → ℝ) (v : κ → ℝ) :
    ∑ p ∈ S, P p.1 p.2 * (u p.1 + v p.2) = ∑ i, a i * u i + ∑ j, b j * v j := by
  rw [sum_eq_sum_sum_of_support hP.2.2 (fun p ↦ u p.1 + v p.2), sum_sum_mul_add_split]
  have hm := (hasMarginals_def P a b).1 hP.2.1; simp_rw [hm.1, hm.2]

private lemma sum_filter_eq_sum_sum (hsupp : ∀ i j, (i, j) ∉ S → P i j = 0)
    (q : ι × κ → Prop) [DecidablePred q] :
    ∑ p ∈ S.filter q, P p.1 p.2 = ∑ i, ∑ j, P i j * (if q (i, j) then (1 : ℝ) else 0) := by
  rw [Finset.sum_filter, show ∑ p ∈ S, (if q p then P p.1 p.2 else 0) =
    ∑ p ∈ S, P p.1 p.2 * (if q p then (1 : ℝ) else 0) from
      Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp, sum_eq_sum_sum_of_support hsupp]

/-- Row sum of a feasible plan restricted to indices in `S` equals `a i`. -/
theorem sum_filter_fst_of_mem_sparseTransportPolytope [DecidableEq ι]
    (hP : P ∈ sparseTransportPolytope S a b) (i : ι) :
    ∑ p ∈ S.filter (fun p ↦ p.1 = i), P p.1 p.2 = a i := by
  rw [sum_filter_eq_sum_sum hP.2.2, show ∑ i', ∑ j, P i' j * (if i' = i then (1 : ℝ) else 0) =
    ∑ i', if i' = i then ∑ j, P i' j else 0 from Finset.sum_congr rfl fun _ _ ↦ by
      split_ifs <;> simp, Finset.sum_ite_eq' Finset.univ i]
  simpa using ((hasMarginals_def P a b).1 hP.2.1).1 i

/-- Column sum of a feasible plan restricted to indices in `S` equals `b j`. -/
theorem sum_filter_snd_of_mem_sparseTransportPolytope [DecidableEq κ]
    (hP : P ∈ sparseTransportPolytope S a b) (j : κ) :
    ∑ p ∈ S.filter (fun p ↦ p.2 = j), P p.1 p.2 = b j := by
  rw [sum_filter_eq_sum_sum hP.2.2, Finset.sum_comm, show ∑ j', ∑ i, P i j' *
    (if j' = j then (1 : ℝ) else 0) = ∑ j', if j' = j then ∑ i, P i j' else 0 from
      Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp, Finset.sum_ite_eq' Finset.univ j]
  simpa using ((hasMarginals_def P a b).1 hP.2.1).2 j
end PolytopeMem
end Polytope

/-! ### Sparse entropic objective, Gibbs kernel bridge, and unique minimizer -/
section ObjectiveBasic
variable {ι κ : Type*}

section ObjDefs
variable (S : Finset (ι × κ)) (γ : ℝ) (C : Matrix ι κ ℝ)
/-- Sparse entropic optimal transport objective on support `S` with temperature `γ` and cost `C`. -/
noncomputable def sparseEntropicObj (P : Matrix ι κ ℝ) : ℝ :=
  ∑ p ∈ S, (C p.1 p.2 * P p.1 p.2 + γ * (P p.1 p.2 * Real.log (P p.1 p.2)))

theorem sparseEntropicObj_def (P : Matrix ι κ ℝ) : sparseEntropicObj S γ C P =
    ∑ p ∈ S, (C p.1 p.2 * P p.1 p.2 + γ * (P p.1 p.2 * Real.log (P p.1 p.2))) := rfl

@[simp, grind =] theorem sparseEntropicObj_zero : sparseEntropicObj S γ C 0 = 0 := by
  simp [sparseEntropicObj_def]

/-- Splits `sparseEntropicObj` into the linear transport cost plus `γ` times negative entropy. -/
theorem sparseEntropicObj_eq_add (P : Matrix ι κ ℝ) : sparseEntropicObj S γ C P =
    (∑ p ∈ S, C p.1 p.2 * P p.1 p.2) + γ * ∑ p ∈ S, P p.1 p.2 * Real.log (P p.1 p.2) := by
  rw [sparseEntropicObj_def, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Continuity of `sparseEntropicObj S γ C` on all real matrices `Matrix ι κ ℝ`. -/
theorem continuous_sparseEntropicObj : Continuous (sparseEntropicObj S γ C) := by
  change Continuous fun P : Matrix ι κ ℝ ↦
    ∑ p ∈ S, (C p.1 p.2 * P p.1 p.2 + γ * (P p.1 p.2 * Real.log (P p.1 p.2)))
  fun_prop

/-- Sparse Gibbs kernel `K i j = exp (-C i j / γ)` on `S` and `0` outside `S`. -/
noncomputable def sparseGibbsKernel : Matrix ι κ ℝ := Matrix.of fun i j ↦ by
  classical exact if (i, j) ∈ S then Real.exp (-C i j / γ) else 0

theorem sparseGibbsKernel_def : sparseGibbsKernel S γ C = Matrix.of
    (fun i j ↦ by classical exact if (i, j) ∈ S then Real.exp (-C i j / γ) else 0) := rfl

theorem sparseGibbsKernel_nonneg (i : ι) (j : κ) : 0 ≤ sparseGibbsKernel S γ C i j := by
  by_cases h : (i, j) ∈ S <;> classical simp [sparseGibbsKernel_def, h, (Real.exp_pos _).le]

theorem sparseGibbsKernel_eq_zero_iff (i : ι) (j : κ) :
    sparseGibbsKernel S γ C i j = 0 ↔ (i, j) ∉ S := by
  by_cases h : (i, j) ∈ S <;> classical simp [sparseGibbsKernel_def, h, (Real.exp_pos _).ne']
end ObjDefs

@[simp, grind =] theorem sparseEntropicObj_empty (γ : ℝ) (C P : Matrix ι κ ℝ) :
    sparseEntropicObj (∅ : Finset (ι × κ)) γ C P = 0 := by simp [sparseEntropicObj_def]

/-- When `∑ p ∈ S, P p.1 p.2 = 1`, `sparseEntropicObj` equals its normalized-entropy form. -/
theorem sparseEntropicObj_eq_normalized_of_sum_eq_one {S : Finset (ι × κ)} {P : Matrix ι κ ℝ}
    (hsum : ∑ p ∈ S, P p.1 p.2 = 1) (γ : ℝ) (C : Matrix ι κ ℝ) :
    sparseEntropicObj S γ C P = (∑ p ∈ S, C p.1 p.2 * P p.1 p.2) +
      γ * ∑ p ∈ S, P p.1 p.2 * Real.log (P p.1 p.2 / ∑ q ∈ S, P q.1 q.2) := by
  rw [hsum]; simp only [div_one]; exact sparseEntropicObj_eq_add S γ C P

@[simp, grind =] theorem sparseGibbsKernel_apply_of_mem {S : Finset (ι × κ)} {i : ι} {j : κ}
    (h : (i, j) ∈ S) (γ : ℝ) (C : Matrix ι κ ℝ) :
    sparseGibbsKernel S γ C i j = Real.exp (-C i j / γ) := by
  classical simp [sparseGibbsKernel_def, h]

@[simp, grind =] theorem sparseGibbsKernel_apply_of_notMem {S : Finset (ι × κ)} {i : ι} {j : κ}
    (h : (i, j) ∉ S) (γ : ℝ) (C : Matrix ι κ ℝ) : sparseGibbsKernel S γ C i j = 0 := by
  classical simp [sparseGibbsKernel_def, h]

theorem sparseGibbsKernel_pos_of_mem {S : Finset (ι × κ)} {i : ι} {j : κ}
    (h : (i, j) ∈ S) (γ : ℝ) (C : Matrix ι κ ℝ) : 0 < sparseGibbsKernel S γ C i j := by
  rw [sparseGibbsKernel_apply_of_mem h]; exact Real.exp_pos _

/-- For `0 ≤ γ`, `sparseEntropicObj S γ C` is convex on matrices nonnegative on `S`. -/
theorem convexOn_sparseEntropicObj (S : Finset (ι × κ)) {γ : ℝ} (hγ : 0 ≤ γ) (C : Matrix ι κ ℝ) :
    ConvexOn ℝ {P : Matrix ι κ ℝ | ∀ p ∈ S, 0 ≤ P p.1 p.2} (sparseEntropicObj S γ C) := by
  refine ⟨fun _ hP _ hQ _ _ hc hd _ p hp ↦
      add_nonneg (mul_nonneg hc (hP p hp)) (mul_nonneg hd (hQ p hp)),
    fun P hP Q hQ c d hc hd hcd ↦ ?_⟩
  simp only [sparseEntropicObj_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hlog := Real.convexOn_mul_log.2 (hP p hp) (hQ p hp) hc hd hcd
  simp only [smul_eq_mul, Matrix.add_apply, Matrix.smul_apply] at hlog ⊢; nlinarith
end ObjectiveBasic

section ObjectiveOpt
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
/-- **Gibbs kernel bridge**: `sparseEntropicObj S γ C P = γ * relEntropy P (sparseGibbsKernel)`. -/
theorem sparseEntropicObj_eq_mul_relEntropy {S : Finset (ι × κ)} {γ : ℝ} (hγ : γ ≠ 0)
    (C : Matrix ι κ ℝ) {P : Matrix ι κ ℝ} (hsupp : ∀ i j, (i, j) ∉ S → P i j = 0) :
    sparseEntropicObj S γ C P = γ * relEntropy P (sparseGibbsKernel S γ C) := by
  rw [relEntropy_def, sparseEntropicObj_def, ← Fintype.sum_prod_type', Finset.mul_sum]
  symm; rw [← Finset.sum_subset (Finset.subset_univ S)]
  · exact Finset.sum_congr rfl fun p hp ↦ by
      rw [sparseGibbsKernel_apply_of_mem hp, Real.log_exp]; field_simp [hγ]; ring
  · intro p _ hp; rw [hsupp p.1 p.2 hp]; simp

/-- For `0 < γ`, `sparseEntropicObj S γ C` is strictly convex on `sparseTransportPolytope S a b`. -/
theorem strictConvexOn_sparseEntropicObj (S : Finset (ι × κ)) {γ : ℝ} (hγ : 0 < γ)
    (a : ι → ℝ) (b : κ → ℝ) (C : Matrix ι κ ℝ) :
    StrictConvexOn ℝ (sparseTransportPolytope S a b) (sparseEntropicObj S γ C) := by
  refine ⟨convex_sparseTransportPolytope S a b, fun P hP Q hQ hPQ c d hc hd hcd ↦ ?_⟩
  have hex : ∃ p ∈ S, P p.1 p.2 ≠ Q p.1 p.2 := by
    by_contra h; push Not at h; apply hPQ; ext i j
    by_cases hij : (i, j) ∈ S
    · exact h (i, j) hij
    · rw [hP.2.2 i j hij, hQ.2.2 i j hij]
  simp only [sparseEntropicObj_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun p _ ↦ ?_) (hex.imp fun p ⟨hp, hne⟩ ↦ ⟨hp, ?_⟩)
  · have hlog := Real.convexOn_mul_log.2 (hP.1 p.1 p.2) (hQ.1 p.1 p.2) hc.le hd.le hcd
    simp only [smul_eq_mul, Matrix.add_apply, Matrix.smul_apply] at hlog ⊢; nlinarith
  · have hlog := Real.strictConvexOn_mul_log.2 (hP.1 p.1 p.2) (hQ.1 p.1 p.2) hne hc hd hcd
    simp only [smul_eq_mul, Matrix.add_apply, Matrix.smul_apply] at hlog ⊢; nlinarith

/-- Unique minimizer of `sparseEntropicObj S γ C` on nonempty `sparseTransportPolytope S a b`. -/
theorem existsUnique_isMinOn_sparseEntropicObj {S : Finset (ι × κ)} {γ : ℝ} (hγ : 0 < γ)
    {a : ι → ℝ} {b : κ → ℝ} (hne : (sparseTransportPolytope S a b).Nonempty) (C : Matrix ι κ ℝ) :
    ∃! P : Matrix ι κ ℝ, P ∈ sparseTransportPolytope S a b ∧
      IsMinOn (sparseEntropicObj S γ C) (sparseTransportPolytope S a b) P := by
  obtain ⟨P, hPmem, hPmin⟩ := (isCompact_sparseTransportPolytope S a b).exists_isMinOn hne
    (continuous_sparseEntropicObj S γ C).continuousOn
  refine ⟨P, ⟨hPmem, hPmin⟩, fun Q ⟨hQmem, hQmin⟩ ↦ ?_⟩; by_contra hnePQ
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  have hmid := (convex_sparseTransportPolytope S a b) hQmem hPmem hh.le hh.le (by norm_num)
  have hlt := (strictConvexOn_sparseEntropicObj S hγ a b C).2 hQmem hPmem hnePQ hh hh (by norm_num)
  have heq := le_antisymm (isMinOn_iff.1 hQmin P hPmem) (isMinOn_iff.1 hPmin Q hQmem)
  simp only [smul_eq_mul] at hlt; linarith [isMinOn_iff.1 hPmin _ hmid]

section OptDef
variable (S : Finset (ι × κ)) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ) (C : Matrix ι κ ℝ)
/-- Unique minimizer of `sparseEntropicObj S γ C` (`0` outside `0 < γ ∧ Nonempty`). -/
noncomputable def sparseEntropicOpt : Matrix ι κ ℝ := by
  classical exact if h : 0 < γ ∧ (sparseTransportPolytope S a b).Nonempty then
    (existsUnique_isMinOn_sparseEntropicObj h.1 h.2 C).exists.choose else 0

theorem sparseEntropicOpt_def : sparseEntropicOpt S γ a b C = (by
    classical exact if h : 0 < γ ∧ (sparseTransportPolytope S a b).Nonempty then
      (existsUnique_isMinOn_sparseEntropicObj h.1 h.2 C).exists.choose else 0) := rfl
end OptDef
@[simp, grind =] theorem sparseEntropicOpt_eq_zero_of_not_pos (S : Finset (ι × κ)) {γ : ℝ}
    (hγ : ¬ 0 < γ) (a : ι → ℝ) (b : κ → ℝ) (C : Matrix ι κ ℝ) :
    sparseEntropicOpt S γ a b C = 0 := by classical simp [sparseEntropicOpt_def, hγ]

@[simp, grind =] theorem sparseEntropicOpt_eq_zero_of_not_nonempty {S : Finset (ι × κ)} {a : ι → ℝ}
    {b : κ → ℝ} (h : ¬ (sparseTransportPolytope S a b).Nonempty) (γ : ℝ) (C : Matrix ι κ ℝ) :
    sparseEntropicOpt S γ a b C = 0 := by classical simp [sparseEntropicOpt_def, h]
section OptProps
variable {S : Finset (ι × κ)} {γ : ℝ} {a : ι → ℝ} {b : κ → ℝ}
/-- For `0 < γ` and nonempty polytope, `sparseEntropicOpt` lies in `sparseTransportPolytope`. -/
theorem sparseEntropicOpt_mem (hγ : 0 < γ) (hne : (sparseTransportPolytope S a b).Nonempty)
    (C : Matrix ι κ ℝ) : sparseEntropicOpt S γ a b C ∈ sparseTransportPolytope S a b := by
  classical simp only [sparseEntropicOpt_def, hγ, hne, and_self, ↓reduceDIte]
  exact (existsUnique_isMinOn_sparseEntropicObj hγ hne C).exists.choose_spec.1

/-- For `0 < γ` and nonempty polytope, `sparseEntropicOpt` minimizes `sparseEntropicObj`. -/
theorem isMinOn_sparseEntropicOpt (hγ : 0 < γ) (hne : (sparseTransportPolytope S a b).Nonempty)
    (C : Matrix ι κ ℝ) : IsMinOn (sparseEntropicObj S γ C) (sparseTransportPolytope S a b)
      (sparseEntropicOpt S γ a b C) := by
  classical simp only [sparseEntropicOpt_def, hγ, hne, and_self, ↓reduceDIte]
  exact (existsUnique_isMinOn_sparseEntropicObj hγ hne C).exists.choose_spec.2

/-- Characterization of `sparseEntropicOpt` among feasible plans by global minimality. -/
theorem eq_sparseEntropicOpt_iff_isMinOn (hγ : 0 < γ)
    (hne : (sparseTransportPolytope S a b).Nonempty) (C : Matrix ι κ ℝ) {P : Matrix ι κ ℝ}
    (hP : P ∈ sparseTransportPolytope S a b) : P = sparseEntropicOpt S γ a b C ↔
      IsMinOn (sparseEntropicObj S γ C) (sparseTransportPolytope S a b) P :=
  ⟨fun h ↦ h ▸ isMinOn_sparseEntropicOpt hγ hne C, fun hmin ↦
    (existsUnique_isMinOn_sparseEntropicObj hγ hne C).unique ⟨hP, hmin⟩
      ⟨sparseEntropicOpt_mem hγ hne C, isMinOn_sparseEntropicOpt hγ hne C⟩⟩
end OptProps
end ObjectiveOpt

/-! ### Normalized softmax dual, Gibbs coupling, weak duality, and TFAE optimality -/
section CouplingBasic
variable {ι κ : Type*} (S : Finset (ι × κ)) (γ : ℝ) (C : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ)
/-- Gibbs coupling induced by dual potentials `(u, v)` via normalized `Finset.softmax` on `S`. -/
noncomputable def sparseGibbsCoupling : Matrix ι κ ℝ := Matrix.of fun i j ↦ by
  classical exact if (i, j) ∈ S then
    S.softmax (fun p ↦ (-C p.1 p.2 + u p.1 + v p.2) / γ) (i, j) else 0

theorem sparseGibbsCoupling_def : sparseGibbsCoupling S γ C u v = Matrix.of (fun i j ↦ by
    classical exact if (i, j) ∈ S then
      S.softmax (fun p ↦ (-C p.1 p.2 + u p.1 + v p.2) / γ) (i, j) else 0) := rfl

theorem sparseGibbsCoupling_nonneg (i : ι) (j : κ) : 0 ≤ sparseGibbsCoupling S γ C u v i j := by
  by_cases h : (i, j) ∈ S <;> classical simp [sparseGibbsCoupling_def, h, S.softmax_nonneg]

/-- Constant shifts `(u + c₁, v + c₂)` leave `sparseGibbsCoupling` unchanged. -/
theorem sparseGibbsCoupling_add_const (c₁ c₂ : ℝ) :
    sparseGibbsCoupling S γ C (fun i ↦ u i + c₁) (fun j ↦ v j + c₂) =
      sparseGibbsCoupling S γ C u v := by
  ext i j; by_cases h : (i, j) ∈ S
  · classical simp only [sparseGibbsCoupling_def, Matrix.of_apply, h, ↓reduceIte]
    rw [show (fun p : ι × κ ↦ (-C p.1 p.2 + (u p.1 + c₁) + (v p.2 + c₂)) / γ) =
      fun p ↦ (-C p.1 p.2 + u p.1 + v p.2) / γ + (c₁ + c₂) / γ by ext p; ring,
      Finset.softmax_add_const]
  · classical simp [sparseGibbsCoupling_def, h]
end CouplingBasic

section CouplingApply
variable {ι κ : Type*} {S : Finset (ι × κ)} (γ : ℝ) (C : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ)
@[simp, grind =] theorem sparseGibbsCoupling_apply_of_mem {i : ι} {j : κ} (h : (i, j) ∈ S) :
    sparseGibbsCoupling S γ C u v i j =
      S.softmax (fun p ↦ (-C p.1 p.2 + u p.1 + v p.2) / γ) (i, j) := by
  classical simp [sparseGibbsCoupling_def, h]

@[simp, grind =] theorem sparseGibbsCoupling_of_notMem {i : ι} {j : κ} (h : (i, j) ∉ S) :
    sparseGibbsCoupling S γ C u v i j = 0 := by classical simp [sparseGibbsCoupling_def, h]

theorem sparseGibbsCoupling_pos_of_mem (hS : S.Nonempty) {i : ι} {j : κ} (h : (i, j) ∈ S) :
    0 < sparseGibbsCoupling S γ C u v i j := by
  rw [sparseGibbsCoupling_apply_of_mem γ C u v h]; exact Finset.softmax_pos hS _ _

/-- For nonempty `S`, entries of `sparseGibbsCoupling` on `S` sum to `1`. -/
theorem sum_sparseGibbsCoupling_eq_one (hS : S.Nonempty) :
    ∑ p ∈ S, sparseGibbsCoupling S γ C u v p.1 p.2 = 1 := by
  rw [Finset.sum_congr rfl fun p hp ↦ sparseGibbsCoupling_apply_of_mem γ C u v hp]
  exact Finset.sum_softmax hS _
end CouplingApply

section Dual
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
section DualDef
variable (S : Finset (ι × κ)) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ) (C : Matrix ι κ ℝ)
  (u : ι → ℝ) (v : κ → ℝ)
/-- Normalized log-sum-exp dual objective for sparse entropic optimal transport. -/
noncomputable def sparseEntropicDual : ℝ :=
  γ * S.logSumExp (fun p ↦ (-C p.1 p.2 + u p.1 + v p.2) / γ) - ∑ i, a i * u i - ∑ j, b j * v j

theorem sparseEntropicDual_def : sparseEntropicDual S γ a b C u v =
    γ * S.logSumExp (fun p ↦ (-C p.1 p.2 + u p.1 + v p.2) / γ) -
      ∑ i, a i * u i - ∑ j, b j * v j := rfl
end DualDef
@[simp, grind =] theorem sparseEntropicDual_empty (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (C : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    sparseEntropicDual (∅ : Finset (ι × κ)) γ a b C u v = -∑ i, a i * u i - ∑ j, b j * v j := by
  simp [sparseEntropicDual_def, Finset.logSumExp_empty]

/-- Constant shifts `(u + c₁, v + c₂)` leave `sparseEntropicDual` invariant when `∑ a = ∑ b = 1`. -/
theorem sparseEntropicDual_add_const {S : Finset (ι × κ)} (hS : S.Nonempty) {γ : ℝ} (hγ : γ ≠ 0)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∑ i, a i = 1) (hb : ∑ j, b j = 1) (C : Matrix ι κ ℝ)
    (u : ι → ℝ) (v : κ → ℝ) (c₁ c₂ : ℝ) :
    sparseEntropicDual S γ a b C (fun i ↦ u i + c₁) (fun j ↦ v j + c₂) =
      sparseEntropicDual S γ a b C u v := by
  rw [sparseEntropicDual_def, sparseEntropicDual_def,
    show (fun p : ι × κ ↦ (-C p.1 p.2 + (u p.1 + c₁) + (v p.2 + c₂)) / γ) =
      fun p ↦ (-C p.1 p.2 + u p.1 + v p.2) / γ + (c₁ + c₂) / γ by ext p; ring,
    Finset.logSumExp_add_const hS]
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ha, hb, one_mul]
  rw [mul_div_cancel₀ _ hγ]; ring

/-- Joint continuity of `sparseEntropicDual` in `(C, u, v)` for nonempty `S`. -/
theorem continuous_sparseEntropicDual_joint {S : Finset (ι × κ)} (hS : S.Nonempty) (γ : ℝ)
    (a : ι → ℝ) (b : κ → ℝ) : Continuous (fun x : Matrix ι κ ℝ × (ι → ℝ) × (κ → ℝ) ↦
      sparseEntropicDual S γ a b x.1 x.2.1 x.2.2) := by
  exact ((((continuous_const (y := γ)).mul ((by fun_prop : Continuous fun
    x : Matrix ι κ ℝ × (ι → ℝ) × (κ → ℝ) ↦ ∑ p ∈ S, Real.exp ((-x.1 p.1 p.2 + x.2.1 p.1 +
      x.2.2 p.2) / γ)).log fun _ ↦ (Finset.sum_exp_pos S hS _).ne')).sub
    (by fun_prop : Continuous fun x : Matrix ι κ ℝ × (ι → ℝ) × (κ → ℝ) ↦
      ∑ i, a i * x.2.1 i)).sub (by fun_prop : Continuous fun x : Matrix ι κ ℝ × (ι → ℝ) × (κ → ℝ) ↦
      ∑ j, b j * x.2.2 j)).congr fun _ ↦ by simp [sparseEntropicDual_def, Finset.logSumExp_def]

/-- Continuity of `sparseEntropicDual` in `(u, v)` for nonempty `S`. -/
theorem continuous_sparseEntropicDual {S : Finset (ι × κ)} (hS : S.Nonempty) (γ : ℝ)
    (a : ι → ℝ) (b : κ → ℝ) (C : Matrix ι κ ℝ) :
    Continuous (Function.uncurry (sparseEntropicDual S γ a b C)) :=
  ((continuous_sparseEntropicDual_joint hS γ a b).comp
    (continuous_const.prodMk continuous_id)).congr fun ⟨_, _⟩ ↦ rfl

/-- Joint convexity of `sparseEntropicDual` in `(C, u, v)` for `S.Nonempty` and `0 ≤ γ`. -/
theorem convexOn_sparseEntropicDual_joint {S : Finset (ι × κ)} (hS : S.Nonempty) {γ : ℝ}
    (hγ : 0 ≤ γ) (a : ι → ℝ) (b : κ → ℝ) :
    ConvexOn ℝ Set.univ (fun x : Matrix ι κ ℝ × (ι → ℝ) × (κ → ℝ) ↦
      sparseEntropicDual S γ a b x.1 x.2.1 x.2.2) := by
  refine ⟨convex_univ, fun x _ y _ t s ht hs hts ↦ ?_⟩
  let fx : ι × κ → ℝ := fun p ↦ (-x.1 p.1 p.2 + x.2.1 p.1 + x.2.2 p.2) / γ
  let fy : ι × κ → ℝ := fun p ↦ (-y.1 p.1 p.2 + y.2.1 p.1 + y.2.2 p.2) / γ
  have hlin : (fun p : ι × κ ↦ (-(t • x + s • y).1 p.1 p.2 +
      (t • x + s • y).2.1 p.1 + (t • x + s • y).2.2 p.2) / γ) = t • fx + s • fy := by
    ext p; simp only [fx, fy, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hlse := (Finset.convexOn_univ_logSumExp hS).2 (Set.mem_univ fx) (Set.mem_univ fy) ht hs hts
  simp only [sparseEntropicDual_def, hlin, smul_eq_mul] at hlse ⊢
  simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [sum_mul_linear_comb a x.2.1 y.2.1 t s, sum_mul_linear_comb b x.2.2 y.2.2 t s]; nlinarith

/-- Convexity of `sparseEntropicDual` in `(u, v)` for `S.Nonempty` and `0 ≤ γ`. -/
theorem convexOn_sparseEntropicDual {S : Finset (ι × κ)} (hS : S.Nonempty) {γ : ℝ}
    (hγ : 0 ≤ γ) (a : ι → ℝ) (b : κ → ℝ) (C : Matrix ι κ ℝ) :
    ConvexOn ℝ Set.univ (Function.uncurry (sparseEntropicDual S γ a b C)) := by
  refine ⟨convex_univ, fun ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ t s ht hs hts ↦ ?_⟩
  have h := (convexOn_sparseEntropicDual_joint hS hγ a b).2
    (Set.mem_univ (C, (u₁, v₁))) (Set.mem_univ (C, (u₂, v₂))) ht hs hts
  rw [show t • (C, (u₁, v₁)) + s • (C, (u₂, v₂)) = (C, (t • u₁ + s • u₂, t • v₁ + s • v₂)) by
    ext <;> simp [show t • C + s • C = C by rw [← add_smul, hts, one_smul]]] at h
  simpa only [Function.uncurry_apply_pair, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using h

section DualTheory
variable {S : Finset (ι × κ)} {γ : ℝ} {a : ι → ℝ} {b : κ → ℝ}
private lemma sparseEntropicObj_add_sparseEntropicDual_eq (hγ : γ ≠ 0) (C : Matrix ι κ ℝ)
    (u : ι → ℝ) (v : κ → ℝ) {P : Matrix ι κ ℝ} (hP : P ∈ sparseTransportPolytope S a b) :
    sparseEntropicObj S γ C P + sparseEntropicDual S γ a b C u v =
      γ * (S.logSumExp (fun p ↦ (-C p.1 p.2 + u p.1 + v p.2) / γ) -
        (∑ p ∈ S, P p.1 p.2 * ((-C p.1 p.2 + u p.1 + v p.2) / γ) -
          ∑ p ∈ S, P p.1 p.2 * Real.log (P p.1 p.2))) := by
  rw [sparseEntropicObj_eq_add, sparseEntropicDual_def, mul_sub, mul_sub,
    show γ * ∑ p ∈ S, P p.1 p.2 * ((-C p.1 p.2 + u p.1 + v p.2) / γ) =
      -(∑ p ∈ S, C p.1 p.2 * P p.1 p.2) + ∑ p ∈ S, P p.1 p.2 * (u p.1 + v p.2) by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hγ]; ring,
    sum_mul_add_of_mem_sparseTransportPolytope hP u v]; ring

/-- **Weak duality**: for `0 < γ`, `∑ i, a i = 1`, and feasible `P`, `-dual ≤ obj`. -/
theorem neg_sparseEntropicDual_le_sparseEntropicObj (hγ : 0 < γ) (ha : ∑ i, a i = 1)
    (C : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) {P : Matrix ι κ ℝ}
    (hP : P ∈ sparseTransportPolytope S a b) :
    -sparseEntropicDual S γ a b C u v ≤ sparseEntropicObj S γ C P := by
  have hnn : 0 ≤ sparseEntropicObj S γ C P + sparseEntropicDual S γ a b C u v := by
    rw [sparseEntropicObj_add_sparseEntropicDual_eq hγ.ne' C u v hP]
    exact mul_nonneg hγ.le (sub_nonneg.2 (Finset.sum_mul_sub_sum_mul_log_le_logSumExp
      (isSimplexWeightOn_of_mem_sparseTransportPolytope hP ha) _))
  linarith

/-- **Primal–dual equality characterization**: zero gap iff `P = sparseGibbsCoupling`. -/
theorem sparseEntropicObj_add_sparseEntropicDual_eq_zero_iff (hγ : 0 < γ) (ha : ∑ i, a i = 1)
    (C : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) {P : Matrix ι κ ℝ}
    (hP : P ∈ sparseTransportPolytope S a b) :
    sparseEntropicObj S γ C P + sparseEntropicDual S γ a b C u v = 0 ↔
      P = sparseGibbsCoupling S γ C u v := by
  rw [sparseEntropicObj_add_sparseEntropicDual_eq hγ.ne' C u v hP, mul_eq_zero,
    or_iff_right hγ.ne', sub_eq_zero, eq_comm, Finset.sum_mul_sub_sum_mul_log_eq_logSumExp_iff
      (isSimplexWeightOn_of_mem_sparseTransportPolytope hP ha)]
  refine ⟨fun h ↦ ?_, fun h p hp ↦ by rw [h, sparseGibbsCoupling_apply_of_mem γ C u v hp]⟩
  ext i j; by_cases hij : (i, j) ∈ S
  · rw [sparseGibbsCoupling_apply_of_mem γ C u v hij]; exact h (i, j) hij
  · rw [hP.2.2 i j hij, sparseGibbsCoupling_of_notMem γ C u v hij]

/-- Explicit dual-gap identity for `sparseGibbsCoupling` at arbitrary `(u, v)`. -/
theorem sparseEntropicObj_add_sparseEntropicDual_gibbs (hS : S.Nonempty) (hγ : γ ≠ 0)
    (a : ι → ℝ) (b : κ → ℝ) (C : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    sparseEntropicObj S γ C (sparseGibbsCoupling S γ C u v) + sparseEntropicDual S γ a b C u v =
      (∑ i, ((∑ j, sparseGibbsCoupling S γ C u v i j) - a i) * u i) +
        ∑ j, ((∑ i, sparseGibbsCoupling S γ C u v i j) - b j) * v j := by
  let f : ι × κ → ℝ := fun p ↦ (-C p.1 p.2 + u p.1 + v p.2) / γ
  let Q := sparseGibbsCoupling S γ C u v
  have hterm : ∀ p ∈ S, C p.1 p.2 * Q p.1 p.2 + γ * (Q p.1 p.2 * Real.log (Q p.1 p.2)) =
      Q p.1 p.2 * (u p.1 + v p.2) - γ * S.logSumExp f * Q p.1 p.2 := fun p hp ↦ by
    simp only [Q, sparseGibbsCoupling_apply_of_mem γ C u v hp]; rw [Finset.log_softmax hS f p]
    dsimp only [f]; field_simp [hγ]; ring
  rw [show sparseEntropicObj S γ C Q = (∑ p ∈ S, Q p.1 p.2 * (u p.1 + v p.2)) - γ * S.logSumExp f
      by rw [sparseEntropicObj_def, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
        ← Finset.mul_sum, sum_sparseGibbsCoupling_eq_one γ C u v hS, mul_one],
    sum_eq_sum_sum_of_support (fun _ _ hij ↦ sparseGibbsCoupling_of_notMem γ C u v hij)
      (fun p ↦ u p.1 + v p.2), sum_sum_mul_add_split, sparseEntropicDual_def]
  simp only [sub_mul, Finset.sum_sub_distrib]; ring

private lemma hasDerivAt_sparseEntropicDual_dir (hS : S.Nonempty) (hγ : γ ≠ 0)
    (a : ι → ℝ) (b : κ → ℝ) (C : Matrix ι κ ℝ) (u d : ι → ℝ) (v e : κ → ℝ) :
    HasDerivAt (fun t : ℝ ↦ sparseEntropicDual S γ a b C (u + t • d) (v + t • e))
      ((∑ i, ((∑ j, sparseGibbsCoupling S γ C u v i j) - a i) * d i) +
        ∑ j, ((∑ i, sparseGibbsCoupling S γ C u v i j) - b j) * e j) 0 := by
  let f0 : ι × κ → ℝ := fun p ↦ (-C p.1 p.2 + u p.1 + v p.2) / γ
  let Z : ℝ → ℝ := fun t ↦
    ∑ p ∈ S, Real.exp ((-C p.1 p.2 + (u p.1 + t * d p.1) + (v p.2 + t * e p.2)) / γ)
  have hZ : HasDerivAt Z (∑ p ∈ S, Real.exp (f0 p) * ((d p.1 + e p.2) / γ)) 0 :=
    HasDerivAt.fun_sum fun p _ ↦ by
      simpa [f0] using (((((hasDerivAt_id (0 : ℝ)).mul_const (d p.1)).const_add (u p.1)).const_add
        (-C p.1 p.2)).add (((hasDerivAt_id (0 : ℝ)).mul_const (e p.2)).const_add (v p.2))
        |>.div_const γ).exp
  have hZ0 : Z 0 = ∑ p ∈ S, Real.exp (f0 p) := by simp [Z, f0]
  have hZ0p : 0 < Z 0 := hZ0 ▸ Finset.sum_exp_pos S hS f0
  have hlog : HasDerivAt (fun t : ℝ ↦ γ * Real.log (Z t))
      (∑ p ∈ S, S.softmax f0 p * (d p.1 + e p.2)) 0 := by
    convert (hZ.log hZ0p.ne').const_mul γ using 1; rw [hZ0, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.softmax_apply]; field_simp [hγ, hZ0p.ne']
  rw [show (fun t : ℝ ↦ sparseEntropicDual S γ a b C (u + t • d) (v + t • e)) = fun t : ℝ ↦
      γ * Real.log (Z t) - (∑ i, a i * (u i + t * d i)) - ∑ j, b j * (v j + t * e j) by
      ext t; simp [sparseEntropicDual_def, Finset.logSumExp_def, Z, Pi.add_apply, Pi.smul_apply]]
  convert (hlog.sub (hasDerivAt_sum_mul_add a u d)).sub (hasDerivAt_sum_mul_add b v e) using 1
  have hpair : ∑ p ∈ S, S.softmax f0 p * (d p.1 + e p.2) =
      (∑ i, (∑ j, sparseGibbsCoupling S γ C u v i j) * d i) +
        ∑ j, (∑ i, sparseGibbsCoupling S γ C u v i j) * e j := by
    rw [Finset.sum_congr rfl fun p hp ↦ by rw [← sparseGibbsCoupling_apply_of_mem γ C u v hp],
      sum_eq_sum_sum_of_support (fun _ _ hij ↦ sparseGibbsCoupling_of_notMem γ C u v hij)
        (fun p ↦ d p.1 + e p.2), sum_sum_mul_add_split]
  rw [hpair]; simp only [sub_mul, Finset.sum_sub_distrib]; ring

/-- First-order Fermat optimality: any dual minimizer `(u, v)` yields a feasible Gibbs coupling. -/
theorem sparseGibbsCoupling_mem_of_isMinOn (hS : S.Nonempty) (hγ : γ ≠ 0) (C : Matrix ι κ ℝ)
    {u : ι → ℝ} {v : κ → ℝ}
    (hmin : IsMinOn (Function.uncurry (sparseEntropicDual S γ a b C)) Set.univ (u, v)) :
    sparseGibbsCoupling S γ C u v ∈ sparseTransportPolytope S a b := by
  classical
  have hstat (d : ι → ℝ) (e : κ → ℝ) :
      (∑ i, ((∑ j, sparseGibbsCoupling S γ C u v i j) - a i) * d i) +
        ∑ j, ((∑ i, sparseGibbsCoupling S γ C u v i j) - b j) * e j = 0 :=
    IsLocalMin.hasDerivAt_eq_zero (Eventually.of_forall fun t ↦ by
      simpa only [zero_smul, add_zero, Function.uncurry_apply_pair] using
        isMinOn_iff.1 hmin (u + t • d, v + t • e) (Set.mem_univ _))
      (hasDerivAt_sparseEntropicDual_dir hS hγ a b C u d v e)
  refine ⟨sparseGibbsCoupling_nonneg S γ C u v, (hasMarginals_def _ _ _).2 ⟨fun i ↦ ?_, fun j ↦ ?_⟩,
    fun _ _ hij ↦ sparseGibbsCoupling_of_notMem γ C u v hij⟩
  · have h := hstat (Pi.single i 1) 0; simp [Pi.single_apply] at h; linarith
  · have h := hstat 0 (Pi.single j 1); simp [Pi.single_apply] at h; linarith

/-- **TFAE dual optimality** (`obj(Q) = -dual(u, v)` alone does not imply feasibility; see
`sparseEntropicObj_eq_neg_dual_not_mem_polytope_fin2`). -/
theorem sparseEntropicDual_optimality_tfae (hS : S.Nonempty) (hγ : 0 < γ) (ha : ∑ i, a i = 1)
    (C : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) : List.TFAE
      [ IsMinOn (Function.uncurry (sparseEntropicDual S γ a b C)) Set.univ (u, v)
      , sparseGibbsCoupling S γ C u v ∈ sparseTransportPolytope S a b
      , HasMarginals (sparseGibbsCoupling S γ C u v) a b
      , ∃ P ∈ sparseTransportPolytope S a b,
          sparseEntropicObj S γ C P = -sparseEntropicDual S γ a b C u v ] := by
  tfae_have 1 → 2 := fun hmin ↦ sparseGibbsCoupling_mem_of_isMinOn hS hγ.ne' C hmin
  tfae_have 2 → 3 := fun hmem ↦ hmem.2.1
  tfae_have 3 → 2 := fun hm ↦ ⟨sparseGibbsCoupling_nonneg S γ C u v, hm, fun _ _ h ↦
    sparseGibbsCoupling_of_notMem γ C u v h⟩
  tfae_have 2 → 4 := fun hmem ↦ ⟨sparseGibbsCoupling S γ C u v, hmem, by
    linarith [(sparseEntropicObj_add_sparseEntropicDual_eq_zero_iff hγ ha C u v hmem).2 rfl]⟩
  tfae_have 4 → 1 := fun ⟨P, hP, heq⟩ ↦ isMinOn_iff.2 fun ⟨u', v'⟩ _ ↦ by
    simp only [Function.uncurry_apply_pair]
    linarith [neg_sparseEntropicDual_le_sparseEntropicObj hγ ha C u' v' hP]
  tfae_finish

/-- Any dual minimizer `(u, v)` recovers the unique primal optimum `sparseEntropicOpt`. -/
theorem sparseGibbsCoupling_eq_sparseEntropicOpt_of_isMinOn (hS : S.Nonempty) (hγ : 0 < γ)
    (ha : ∑ i, a i = 1) (C : Matrix ι κ ℝ) {u : ι → ℝ} {v : κ → ℝ}
    (hmin : IsMinOn (Function.uncurry (sparseEntropicDual S γ a b C)) Set.univ (u, v)) :
    sparseGibbsCoupling S γ C u v = sparseEntropicOpt S γ a b C := by
  have hmem := sparseGibbsCoupling_mem_of_isMinOn hS hγ.ne' C hmin
  rw [eq_sparseEntropicOpt_iff_isMinOn hγ ⟨_, hmem⟩ C hmem]
  exact isMinOn_iff.2 fun Q hQ ↦ by
    have h0 := (sparseEntropicObj_add_sparseEntropicDual_eq_zero_iff hγ ha C u v hmem).2 rfl
    linarith [neg_sparseEntropicDual_le_sparseEntropicObj hγ ha C u v hQ]
end DualTheory
end Dual

/-! ### Sinkhorn–Brualdi–Menon dual attainment and unconditional strong duality -/
section StrongDuality
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
/-- Existence of a feasible plan strictly positive on every index in `S`. -/
def HasStrictSupportFeasible (S : Finset (ι × κ)) (a : ι → ℝ) (b : κ → ℝ) : Prop :=
  ∃ Q ∈ sparseTransportPolytope S a b, ∀ p ∈ S, 0 < Q p.1 p.2

theorem hasStrictSupportFeasible_def (S : Finset (ι × κ)) (a : ι → ℝ) (b : κ → ℝ) :
    HasStrictSupportFeasible S a b =
      (∃ Q ∈ sparseTransportPolytope S a b, ∀ p ∈ S, 0 < Q p.1 p.2) := rfl

theorem hasStrictSupportFeasible_iff {S : Finset (ι × κ)} {a : ι → ℝ}
    {b : κ → ℝ} : HasStrictSupportFeasible S a b ↔
      ∃ Q ∈ sparseTransportPolytope S a b, ∀ p ∈ S, 0 < Q p.1 p.2 := Iff.rfl

/-- **Sinkhorn–Brualdi–Menon attainment**: `sparseEntropicDual` attains a global minimum iff
`HasStrictSupportFeasible S a b`. -/
theorem exists_isMinOn_sparseEntropicDual_iff {S : Finset (ι × κ)} (hS : S.Nonempty)
    {γ : ℝ} (hγ : 0 < γ) {a : ι → ℝ} {b : κ → ℝ} (ha : ∑ i, a i = 1) (C : Matrix ι κ ℝ) :
    (∃ u v, IsMinOn (Function.uncurry (sparseEntropicDual S γ a b C)) Set.univ (u, v)) ↔
      HasStrictSupportFeasible S a b := by
  refine ⟨fun ⟨u, v, hmin⟩ ↦ ⟨sparseGibbsCoupling S γ C u v,
      sparseGibbsCoupling_mem_of_isMinOn hS hγ.ne' C hmin,
      fun p hp ↦ sparseGibbsCoupling_pos_of_mem γ C u v hS hp⟩, fun ⟨Q, hQmem, hQpos⟩ ↦ ?_⟩
  have hQK (i : ι) (j : κ) : Q i j = 0 ↔ sparseGibbsKernel S γ C i j = 0 := by
    rw [sparseGibbsKernel_eq_zero_iff]
    by_cases hij : (i, j) ∈ S <;> simp [hij, hQmem.2.2, fun h ↦ (hQpos (i, j) h).ne']
  obtain ⟨r, s, hr, hs, hra, hsb⟩ :=
    (exists_sinkhorn_scaling_iff (sparseGibbsKernel_nonneg S γ C)).2 ⟨Q, hQmem.1, hQK, hQmem.2.1⟩
  let u : ι → ℝ := fun i ↦ γ * Real.log (r i); let v : κ → ℝ := fun j ↦ γ * Real.log (s j)
  have hexp (p : ι × κ) (hp : p ∈ S) : Real.exp ((-C p.1 p.2 + u p.1 + v p.2) / γ) =
      r p.1 * sparseGibbsKernel S γ C p.1 p.2 * s p.2 := by
    rw [show (-C p.1 p.2 + u p.1 + v p.2) / γ = -C p.1 p.2 / γ + Real.log (r p.1) +
        Real.log (s p.2) by dsimp only [u, v]; field_simp [hγ.ne'], Real.exp_add, Real.exp_add,
      Real.exp_log (hr p.1), Real.exp_log (hs p.2), sparseGibbsKernel_apply_of_mem hp]; ring
  have hZ : ∑ p ∈ S, Real.exp ((-C p.1 p.2 + u p.1 + v p.2) / γ) = 1 := by
    rw [Finset.sum_congr rfl hexp, Finset.sum_subset (Finset.subset_univ S) fun p _ hp ↦ by
      rw [sparseGibbsKernel_apply_of_notMem hp]; ring, Fintype.sum_prod_type]; simp_rw [hra, ha]
  have hGeq (i : ι) (j : κ) : sparseGibbsCoupling S γ C u v i j =
      r i * sparseGibbsKernel S γ C i j * s j := by
    by_cases hij : (i, j) ∈ S
    · rw [sparseGibbsCoupling_apply_of_mem γ C u v hij, Finset.softmax_apply, hZ, div_one]
      exact hexp _ hij
    · rw [sparseGibbsCoupling_of_notMem γ C u v hij, sparseGibbsKernel_apply_of_notMem hij]; ring
  exact ⟨u, v, ((sparseEntropicDual_optimality_tfae hS hγ ha C u v).out 1 3).2
    ((hasMarginals_def _ _ _).2 ⟨fun i ↦ by simp_rw [hGeq i]; exact hra i,
      fun j ↦ by simp_rw [fun i ↦ hGeq i j]; exact hsb j⟩)⟩

private abbrev dualLinObj (a : ι → ℝ) (b : κ → ℝ) (uv : (ι → ℝ) × (κ → ℝ)) : EReal :=
  ((-∑ i, a i * uv.1 i - ∑ j, b j * uv.2 j : ℝ) : EReal)

private lemma dual_linear_conj_zero_and_marginals {a : ι → ℝ} {b : κ → ℝ}
    (ψ : StrongDual ℝ (ι × κ → ℝ)) (A : ((ι → ℝ) × (κ → ℝ)) →L[ℝ] (ι × κ → ℝ))
    (hA : ∀ uv p, A uv p = uv.1 p.1 + uv.2 p.2)
    (hψf : TauCeti.fenchelConjugate (topDualPairing ℝ ((ι → ℝ) × (κ → ℝ))).flip
      (dualLinObj a b) (ψ.comp A) ≠ ⊤) :
    let P : Matrix ι κ ℝ := Matrix.of fun i j ↦ by classical exact -ψ (Pi.single (i, j) 1)
    HasMarginals P a b ∧ (∀ z : ι × κ → ℝ, ψ z = -∑ p : ι × κ, z p * P p.1 p.2) ∧
      TauCeti.fenchelConjugate (topDualPairing ℝ ((ι → ℝ) × (κ → ℝ))).flip
        (dualLinObj a b) (ψ.comp A) = 0 := by
  classical
  intro P
  have hψ_eval (z : ι × κ → ℝ) : ψ z = -∑ p : ι × κ, z p * P p.1 p.2 := by
    conv_lhs => rw [show z = ∑ p : ι × κ, z p • Pi.single p (1 : ℝ) by
      ext q; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]; simp_rw [map_smul, smul_eq_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [P]
  let fc := TauCeti.fenchelConjugate (topDualPairing ℝ ((ι → ℝ) × (κ → ℝ))).flip
    (dualLinObj a b) (ψ.comp A)
  have hfc_top : fc ≠ ⊤ := hψf
  have hnb : fc ≠ ⊥ := TauCeti.fenchelConjugate_ne_bot (f := dualLinObj a b) (x := (0, 0)) _
    (EReal.coe_ne_top _) (ψ.comp A)
  have hzero (uv : (ι → ℝ) × (κ → ℝ)) :
      (ψ.comp A) uv - (-∑ i, a i * uv.1 i - ∑ j, b j * uv.2 j) = 0 := by
    set L := (ψ.comp A) uv - (-∑ i, a i * uv.1 i - ∑ j, b j * uv.2 j)
    by_contra hneL; set t : ℝ := (|fc.toReal| + 1) / L
    have hle : (((ψ.comp A) (t • uv) : ℝ) : EReal) - dualLinObj a b (t • uv) ≤ fc := by
      simpa [LinearMap.flip_apply, topDualPairing_apply] using
        TauCeti.sub_le_fenchelConjugate (topDualPairing ℝ ((ι → ℝ) × (κ → ℝ))).flip
          (dualLinObj a b) (t • uv) (ψ.comp A)
    rw [← EReal.coe_toReal hfc_top hnb] at hle; dsimp only [dualLinObj] at hle
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, map_smul, smul_eq_mul, Prod.smul_fst, Prod.smul_snd]
      at hle
    simp only [Pi.smul_apply, smul_eq_mul] at hle
    rw [sum_mul_const_mul a uv.1 t, sum_mul_const_mul b uv.2 t,
      show t * (ψ.comp A) uv - (-(t * ∑ i, a i * uv.1 i) - t * ∑ j, b j * uv.2 j) = t * L by
        dsimp only [L]; ring, div_mul_cancel₀ _ hneL] at hle
    linarith [le_abs_self fc.toReal]
  have hsplit (u : ι → ℝ) (v : κ → ℝ) :
      (ψ.comp A) (u, v) = -((∑ i, (∑ j, P i j) * u i) + ∑ j, (∑ i, P i j) * v j) := by
    rw [ContinuousLinearMap.comp_apply, hψ_eval, ← sum_sum_mul_add_split,
      ← Fintype.sum_prod_type (fun p : ι × κ ↦ P p.1 p.2 * (u p.1 + v p.2))]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [hA]; ring
  refine ⟨(hasMarginals_def P a b).2 ⟨fun i ↦ ?_, fun j ↦ ?_⟩, hψ_eval, ?_⟩
  · have h := hzero (Pi.single i 1, 0); rw [hsplit] at h; simp [Pi.single_apply] at h; linarith
  · have h := hzero (0, Pi.single j 1); rw [hsplit] at h; simp [Pi.single_apply] at h; linarith
  · rw [TauCeti.fenchelConjugate_apply, iSup_congr fun uv ↦ by
      simp only [LinearMap.flip_apply, topDualPairing_apply, dualLinObj, ← EReal.coe_sub,
        hzero uv]; rfl]
    exact ciSup_const

private lemma dual_logSumExp_support_and_nonneg {S : Finset (ι × κ)} (hS : S.Nonempty)
    {γ : ℝ} (hγ : 0 < γ) (C : Matrix ι κ ℝ) {P : Matrix ι κ ℝ} {M₀ : ℝ}
    (hM : ∀ z : ι × κ → ℝ,
      (∑ p : ι × κ, z p * P p.1 p.2) - γ * S.logSumExp (fun p ↦ (-C p.1 p.2 + z p) / γ) ≤ M₀) :
    (∀ i j, (i, j) ∉ S → P i j = 0) ∧ (∀ i j, 0 ≤ P i j) := by
  classical
  let g0 : ℝ := γ * S.logSumExp (fun p ↦ (-C p.1 p.2 + (0 : ι × κ → ℝ) p) / γ)
  have hsupp (i : ι) (j : κ) (hij : (i, j) ∉ S) : P i j = 0 := by
    by_contra hneP
    let t : ℝ := (|M₀| + |g0| + 1) / P i j; let z : ι × κ → ℝ := t • Pi.single (i, j) 1
    have hgz : γ * S.logSumExp (fun p ↦ (-C p.1 p.2 + z p) / γ) = g0 := by
      dsimp only [g0]; congr 1; rw [Finset.logSumExp_def, Finset.logSumExp_def]; congr 1
      exact Finset.sum_congr rfl fun p hp ↦ by
        simp [z, Pi.single_eq_of_ne (show p ≠ (i, j) from fun h ↦ hij (h ▸ hp))]
    have hb := hM z; rw [hgz, show ∑ p : ι × κ, z p * P p.1 p.2 = t * P i j by
      simp [z, Pi.single_apply], div_mul_cancel₀ _ hneP] at hb
    linarith [le_abs_self M₀, le_abs_self g0]
  refine ⟨hsupp, fun i j ↦ ?_⟩; by_cases hij : (i, j) ∈ S
  · by_contra hlt; push Not at hlt
    let t : ℝ := (|M₀| + |g0| + 1) / (-P i j); let z : ι × κ → ℝ := (-t) • Pi.single (i, j) 1
    have htp : 0 < t := div_pos (by positivity) (neg_pos.2 hlt)
    have hgz : γ * S.logSumExp (fun p ↦ (-C p.1 p.2 + z p) / γ) ≤ g0 :=
      mul_le_mul_of_nonneg_left (Finset.logSumExp_mono hS fun p _ ↦ div_le_div_of_nonneg_right
        (by have : z p ≤ 0 := by by_cases hp : p = (i, j) <;> simp [z, hp, htp.le]
            simp; linarith) hγ.le) hγ.le
    have hsum : ∑ p : ι × κ, z p * P p.1 p.2 = |M₀| + |g0| + 1 := by
      rw [show ∑ p : ι × κ, z p * P p.1 p.2 = (-t) * P i j by simp [z, Pi.single_apply],
        show (-t) * P i j = t * (-P i j) by ring, div_mul_cancel₀ _ (neg_pos.2 hlt).ne']
    linarith [hM z, le_abs_self M₀, le_abs_self g0]
  · rw [hsupp i j hij]

private lemma dual_logSumExp_entropy_le {S : Finset (ι × κ)} {γ : ℝ} (hγ : 0 < γ)
    {C P : Matrix ι κ ℝ} {M₀ : ℝ} (hP_nn : ∀ i j, 0 ≤ P i j)
    (hP_supp : ∀ i j, (i, j) ∉ S → P i j = 0) (hP_sum : ∑ p ∈ S, P p.1 p.2 = 1)
    (hM : ∀ z : ι × κ → ℝ,
      (∑ p : ι × κ, z p * P p.1 p.2) - γ * S.logSumExp (fun p ↦ (-C p.1 p.2 + z p) / γ) ≤ M₀) :
    sparseEntropicObj S γ C P ≤ M₀ := by
  have hbound (ε : ℝ) (hε : 0 < ε) : (∑ p ∈ S, C p.1 p.2 * P p.1 p.2) +
      γ * ((∑ p ∈ S, P p.1 p.2 * Real.log (P p.1 p.2 + ε)) -
        Real.log (1 + (S.card : ℝ) * ε)) ≤ M₀ := by
    let z : ι × κ → ℝ := fun p ↦ C p.1 p.2 + γ * Real.log (P p.1 p.2 + ε)
    have hlogse : S.logSumExp (fun p ↦ (-C p.1 p.2 + z p) / γ) =
        Real.log (1 + (S.card : ℝ) * ε) := by
      rw [Finset.logSumExp_def]; congr 1
      rw [Finset.sum_congr rfl fun p _ ↦ by
        rw [show (-C p.1 p.2 + z p) / γ = Real.log (P p.1 p.2 + ε) by
          dsimp only [z]; field_simp [hγ.ne']; ring, Real.exp_log (by linarith [hP_nn p.1 p.2])],
        Finset.sum_add_distrib, hP_sum, Finset.sum_const, nsmul_eq_mul]
    have hsum_eq : ∑ p : ι × κ, z p * P p.1 p.2 =
        (∑ p ∈ S, C p.1 p.2 * P p.1 p.2) + γ * ∑ p ∈ S, P p.1 p.2 * Real.log (P p.1 p.2 + ε) := by
      rw [← Finset.sum_subset (Finset.subset_univ S) fun p _ hp ↦ by
        rw [hP_supp p.1 p.2 hp, mul_zero], Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [z]; ring
    have hb := hM z; rw [hsum_eq, hlogse] at hb; linarith
  have htend_sum (T : Finset (ι × κ)) :
      Tendsto (fun ε : ℝ ↦ ∑ p ∈ T, P p.1 p.2 * Real.log (P p.1 p.2 + ε)) (𝓝[>] 0)
        (𝓝 (∑ p ∈ T, P p.1 p.2 * Real.log (P p.1 p.2))) := by
    classical induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have hca : ContinuousAt (fun ε : ℝ ↦ P a.1 a.2 * Real.log (P a.1 a.2 + ε)) 0 := by
        by_cases hp0 : P a.1 a.2 = 0
        · simp only [hp0, zero_mul]; exact continuousAt_const
        · exact continuousAt_const.mul ((continuousAt_const.add continuousAt_id).log (by simpa))
      exact (by simpa using hca.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto (fun ε : ℝ ↦ P a.1 a.2 * Real.log (P a.1 a.2 + ε)) (𝓝[>] 0) _).add ih
  have htend_log : Tendsto (fun ε : ℝ ↦ Real.log (1 + (S.card : ℝ) * ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.log_one] using ((by fun_prop : ContinuousAt
      (fun ε : ℝ ↦ 1 + (S.card : ℝ) * ε) 0).log (by norm_num)).tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto (by simpa [sparseEntropicObj_eq_add, sub_zero] using
    tendsto_const_nhds.add (((htend_sum S).sub htend_log).const_mul γ))
    (eventually_nhdsWithin_of_forall hbound)

/-- **Unconditional strong duality** (valid even without `HasStrictSupportFeasible`):
`sInf (obj '' polytope) = -sInf (range dual)`. -/
theorem sInf_sparseEntropicObj_eq_neg_sInf_sparseEntropicDual {S : Finset (ι × κ)}
    (hS : S.Nonempty) {γ : ℝ} (hγ : 0 < γ) {a : ι → ℝ} {b : κ → ℝ} (ha : ∑ i, a i = 1)
    (hne : (sparseTransportPolytope S a b).Nonempty) (C : Matrix ι κ ℝ) :
    sInf (sparseEntropicObj S γ C '' sparseTransportPolytope S a b) =
      -sInf (Set.range fun uv : (ι → ℝ) × (κ → ℝ) ↦ sparseEntropicDual S γ a b C uv.1 uv.2) := by
  classical
  obtain ⟨P₀, hP₀⟩ := hne
  have hdual_bdd : BddBelow (Set.range fun uv : (ι → ℝ) × (κ → ℝ) ↦
      sparseEntropicDual S γ a b C uv.1 uv.2) := ⟨-sparseEntropicObj S γ C P₀, by
    rintro _ ⟨⟨u, v⟩, rfl⟩; linarith [neg_sparseEntropicDual_le_sparseEntropicObj hγ ha C u v hP₀]⟩
  have hprimal_bdd : BddBelow (sparseEntropicObj S γ C '' sparseTransportPolytope S a b) :=
    ⟨-sparseEntropicDual S γ a b C 0 0, fun _ ⟨Q, hQ, h⟩ ↦
      h ▸ neg_sparseEntropicDual_le_sparseEntropicObj hγ ha C 0 0 hQ⟩
  set dInf := sInf (Set.range fun uv : (ι → ℝ) × (κ → ℝ) ↦ sparseEntropicDual S γ a b C uv.1 uv.2)
  have hweak : -dInf ≤ sInf (sparseEntropicObj S γ C '' sparseTransportPolytope S a b) :=
    le_csInf ⟨_, ⟨P₀, hP₀, rfl⟩⟩ fun _ ⟨Q, hQ, hQeq⟩ ↦ by
      subst hQeq
      have : -sparseEntropicObj S γ C Q ≤ dInf := le_csInf ⟨_, ⟨(0, 0), rfl⟩⟩ fun _ ⟨⟨u, v⟩, h⟩ ↦
        by rw [← h]; linarith [neg_sparseEntropicDual_le_sparseEntropicObj hγ ha C u v hQ]
      linarith
  let A : ((ι → ℝ) × (κ → ℝ)) →L[ℝ] (ι × κ → ℝ) := ContinuousLinearMap.mk
    { toFun := fun uv p ↦ uv.1 p.1 + uv.2 p.2
      map_add' := fun _ _ ↦ by ext p; simp; ring
      map_smul' := fun _ _ ↦ by ext p; simp; ring }
    (continuous_pi fun p ↦ ((continuous_apply p.1).comp continuous_fst).add
      ((continuous_apply p.2).comp continuous_snd))
  let gR : (ι × κ → ℝ) → ℝ := fun z ↦ γ * S.logSumExp (fun p ↦ (-C p.1 p.2 + z p) / γ)
  let g : (ι × κ → ℝ) → EReal := fun z ↦ (gR z : EReal)
  have hf_conv : Convex ℝ {p : ((ι → ℝ) × (κ → ℝ)) × ℝ | dualLinObj a b p.1 ≤ p.2} :=
    fun p hp q hq c d _ _ _ ↦ by
      simp only [Set.mem_ofPred_eq, dualLinObj, EReal.coe_le_coe_iff, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp hq ⊢
      rw [sum_mul_linear_comb a p.1.1 q.1.1 c d, sum_mul_linear_comb b p.1.2 q.1.2 c d]; nlinarith
  have hg_conv : Convex ℝ {q : (ι × κ → ℝ) × ℝ | g q.1 ≤ q.2} := fun q₁ hq₁ q₂ hq₂ c d hc hd hcd ↦
    by simp only [Set.mem_ofPred_eq, g, gR, EReal.coe_le_coe_iff, Prod.fst_add, Prod.snd_add,
         Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hq₁ hq₂ ⊢
       let w₁ : ι × κ → ℝ := fun p ↦ (-C p.1 p.2 + q₁.1 p) / γ
       let w₂ : ι × κ → ℝ := fun p ↦ (-C p.1 p.2 + q₂.1 p) / γ
       have hlin : (fun p ↦ (-C p.1 p.2 + (c • q₁.1 + d • q₂.1) p) / γ) = c • w₁ + d • w₂ := by
         ext p; simp only [w₁, w₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
         rw [show c = 1 - d by linarith]; ring
       have hlse := (Finset.convexOn_univ_logSumExp hS).2 (Set.mem_univ w₁) (Set.mem_univ w₂)
         hc hd hcd
       rw [hlin]; simp only [smul_eq_mul] at hlse; nlinarith
  have hgR_cont : Continuous gR := ((continuous_const (y := γ)).mul ((by fun_prop : Continuous fun
    z : ι × κ → ℝ ↦ ∑ p ∈ S, Real.exp ((-C p.1 p.2 + z p) / γ)).log fun _ ↦
      (Finset.sum_exp_pos S hS _).ne')).congr fun _ ↦ by simp [gR, Finset.logSumExp_def]
  have hg_cont : ContinuousAt g (A (0, 0)) := (continuous_coe_real_ereal.comp hgR_cont).continuousAt
  have hA : ∀ uv p, A uv p = uv.1 p.1 + uv.2 p.2 := fun _ _ ↦ rfl
  have hiInf_eq : (⨅ uv : (ι → ℝ) × (κ → ℝ), (dualLinObj a b uv + g (A uv))) = (dInf : EReal) := by
    simp_rw [show ∀ uv : (ι → ℝ) × (κ → ℝ), dualLinObj a b uv + g (A uv) =
        (sparseEntropicDual S γ a b C uv.1 uv.2 : EReal) from fun ⟨u, v⟩ ↦ by
      simp only [dualLinObj, g, gR, ← EReal.coe_add, sparseEntropicDual_def]
      rw [show (fun p : ι × κ ↦ (-C p.1 p.2 + A (u, v) p) / γ) =
        fun p ↦ (-C p.1 p.2 + u p.1 + v p.2) / γ by ext p; rw [hA]; ring]; congr 1; ring]
    have hge : (dInf : EReal) ≤
        ⨅ uv : (ι → ℝ) × (κ → ℝ), (sparseEntropicDual S γ a b C uv.1 uv.2 : EReal) :=
      le_iInf fun uv ↦ EReal.coe_le_coe_iff.2 (csInf_le hdual_bdd ⟨uv, rfl⟩)
    apply le_antisymm _ hge
    set α := ⨅ uv : (ι → ℝ) × (κ → ℝ), (sparseEntropicDual S γ a b C uv.1 uv.2 : EReal)
    have ht : α ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) (iInf_le _ (0, 0))
    have hb : α ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hge
    rw [← EReal.coe_toReal ht hb, EReal.coe_le_coe_iff]
    exact le_csInf ⟨_, ⟨(0, 0), rfl⟩⟩ fun _ ⟨uv, h⟩ ↦
      h ▸ EReal.coe_le_coe_iff.1 ((EReal.coe_toReal ht hb).symm ▸ iInf_le _ uv)
  obtain ⟨u, hgap_u⟩ := TauCeti.exists_iInf_add_eq_neg_fenchelConjugate_sub_of_continuousAt
    hf_conv hg_conv A (EReal.coe_ne_top _) (EReal.coe_ne_top _) hg_cont
  let ψ : StrongDual ℝ (ι × κ → ℝ) := -u
  have hgap : (dInf : EReal) =
      -TauCeti.fenchelConjugate (topDualPairing ℝ ((ι → ℝ) × (κ → ℝ))).flip
          (dualLinObj a b) (ψ.comp A) -
        TauCeti.fenchelConjugate (topDualPairing ℝ (ι × κ → ℝ)).flip g (-ψ) := by
    simpa only [hiInf_eq, ψ, ContinuousLinearMap.neg_comp, neg_neg] using hgap_u
  let M := TauCeti.fenchelConjugate (topDualPairing ℝ (ι × κ → ℝ)).flip g (-ψ)
  have hM_nb : M ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (f := g) (x := 0) _ (EReal.coe_ne_top _) (-ψ)
  have hψf : TauCeti.fenchelConjugate (topDualPairing ℝ ((ι → ℝ) × (κ → ℝ))).flip
      (dualLinObj a b) (ψ.comp A) ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.neg_top, sub_eq_add_neg, EReal.bot_add] at hgap
    exact EReal.coe_ne_bot dInf hgap
  obtain ⟨hmarg, hψ_eval, hfconj_zero⟩ := dual_linear_conj_zero_and_marginals ψ A hA hψf
  let P : Matrix ι κ ℝ := Matrix.of fun i j ↦ -ψ (Pi.single (i, j) 1)
  have hM_eq_neg : (dInf : EReal) = -M := by
    simpa only [hfconj_zero, neg_zero, zero_sub] using hgap
  have hψg : M ≠ ⊤ := fun htop ↦ by simp [htop] at hM_eq_neg
  have hM_coe : (M.toReal : EReal) = M := EReal.coe_toReal hψg hM_nb
  have hM_eq : M.toReal = -dInf := by
    rw [← hM_coe, ← EReal.coe_neg, EReal.coe_eq_coe_iff] at hM_eq_neg; linarith
  have hM_bound (z : ι × κ → ℝ) : (∑ p : ι × κ, z p * P p.1 p.2) - gR z ≤ M.toReal := by
    have hle : (((-ψ) z : ℝ) : EReal) - g z ≤ M := by
      simpa [LinearMap.flip_apply, topDualPairing_apply] using
        TauCeti.sub_le_fenchelConjugate (topDualPairing ℝ (ι × κ → ℝ)).flip g z (-ψ)
    rw [show (-ψ) z = -(ψ z) from rfl, hψ_eval z, neg_neg, ← hM_coe] at hle
    rwa [← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
  obtain ⟨hP_supp, hP_nn⟩ := dual_logSumExp_support_and_nonneg hS hγ C hM_bound
  have hP_mem : P ∈ sparseTransportPolytope S a b := ⟨hP_nn, hmarg, hP_supp⟩
  exact le_antisymm ((csInf_le hprimal_bdd ⟨P, hP_mem, rfl⟩).trans (hM_eq ▸
    dual_logSumExp_entropy_le hγ hP_nn hP_supp
      ((sum_eq_sum_row_of_mem_sparseTransportPolytope hP_mem).trans ha) hM_bound)) hweak
end StrongDuality

/-! ### Sinkhorn iteration convergence bridge -/
section SinkhornBridge
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
/-- **Sinkhorn convergence bridge**: on full support with strictly positive marginals of equal mass,
Sinkhorn plans for `sparseGibbsKernel` converge to `sparseEntropicOpt`. -/
theorem tendsto_sinkhornPlan_iterate_sparseEntropicOpt {γ : ℝ} (hγ : 0 < γ)
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) {b : κ → ℝ} (hb : ∀ j, 0 < b j)
    (hmass : ∑ i, a i = ∑ j, b j) (C : Matrix ι κ ℝ) {u₀ : ι → ℝ} (hu₀ : ∀ i, 0 < u₀ i) :
    let K := sparseGibbsKernel Finset.univ γ C
    Tendsto (fun n ↦ K.sinkhornPlan a b ((K.sinkhornStep a b)^[n] u₀)) atTop
      (𝓝 (sparseEntropicOpt Finset.univ γ a b C)) := by
  intro K
  have hK (i : ι) (j : κ) : 0 < K i j := sparseGibbsKernel_pos_of_mem (Finset.mem_univ (i, j)) γ C
  obtain ⟨u, v, hu, hv, hua, hvb⟩ := exists_sinkhorn_scaling hK ha hb hmass
  let P : Matrix ι κ ℝ := Matrix.of fun i j ↦ u i * K i j * v j
  have hP_scal : IsDiagonalScaling P K u v := (isDiagonalScaling_def P K u v).2 fun _ _ ↦ rfl
  have hP_marg : HasMarginals P a b := hP_scal.hasMarginals a b hua hvb
  have hP_mem : P ∈ sparseTransportPolytope Finset.univ a b :=
    ⟨fun i j ↦ (hP_scal.pos hK hu hv i j).le, hP_marg, fun _ _ h ↦ absurd (Finset.mem_univ _) h⟩
  have hP_min : IsMinOn (sparseEntropicObj Finset.univ γ C)
      (sparseTransportPolytope Finset.univ a b) P := isMinOn_iff.2 fun Q hQ ↦ by
    rw [sparseEntropicObj_eq_mul_relEntropy hγ.ne' C hP_mem.2.2,
      sparseEntropicObj_eq_mul_relEntropy hγ.ne' C hQ.2.2]
    exact mul_le_mul_of_nonneg_left (hP_scal.relEntropy_le hK hu hv hP_marg hQ.1 hQ.2.1) hγ.le
  rw [← (eq_sparseEntropicOpt_iff_isMinOn hγ ⟨P, hP_mem⟩ C hP_mem).2 hP_min]
  exact tendsto_sinkhornPlan_iterate hK ha hP_scal hP_marg hv hu₀
end SinkhornBridge
end Matrix

/-! ### General partial-minimization `L`-smoothness preservation -/
namespace TauCeti
section PartialMinSmoothness
variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
  {L : ℝ} {f : WithLp 2 (H₁ × H₂) → ℝ} {g : WithLp 2 (H₁ × H₂) → WithLp 2 (H₁ × H₂)} {y : H₁ → H₂}
/-- Exact partial minimization preserves convexity on `WithLp 2 (H₁ × H₂)`. -/
theorem convexOn_partialMin (hf : ConvexOn ℝ Set.univ f)
    (hy : ∀ x, IsMinOn (fun w ↦ f (WithLp.toLp 2 (x, w))) Set.univ (y x)) :
    ConvexOn ℝ Set.univ (fun x ↦ f (WithLp.toLp 2 (x, y x))) :=
  ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦
    (isMinOn_iff.1 (hy (a • x₁ + b • x₂)) (a • y x₁ + b • y x₂) (Set.mem_univ _)).trans (by
      have h := hf.2 (Set.mem_univ (WithLp.toLp 2 (x₁, y x₁)))
        (Set.mem_univ (WithLp.toLp 2 (x₂, y x₂))) ha hb hab
      rwa [show a • WithLp.toLp 2 (x₁, y x₁) + b • WithLp.toLp 2 (x₂, y x₂) =
        WithLp.toLp 2 (a • x₁ + b • x₂, a • y x₁ + b • y x₂) from
          WithLp.ofLp_injective 2 (by simp)] at h)⟩

/-- Stationarity of the second gradient block at a partial minimizer on `WithLp 2 (H₁ × H₂)`. -/
theorem HasLipschitzGrad.snd_grad_eq_zero_of_isMinOn (hsmooth : HasLipschitzGrad L f g)
    {x : H₁} {w₀ : H₂} (hmin : IsMinOn (fun w ↦ f (WithLp.toLp 2 (x, w))) Set.univ w₀) :
    (g (WithLp.toLp 2 (x, w₀))).snd = 0 := by
  set g₂ : H₂ := (g (WithLp.toLp 2 (x, w₀))).snd
  have h2 : HasDerivAt (fun t : ℝ ↦ w₀ + t • g₂) g₂ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const g₂).const_add w₀
  have hpath : HasDerivAt (fun t : ℝ ↦ WithLp.toLp 2 (x, w₀ + t • g₂))
      (WithLp.toLp 2 ((0 : H₁), g₂)) 0 :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const (0 : ℝ) x).prodMk h2)
  have hf0 : HasFDerivAt f (innerSL ℝ (g (WithLp.toLp 2 (x, w₀))))
      (WithLp.toLp 2 (x, w₀ + (0 : ℝ) • g₂)) := by
    simpa only [zero_smul, add_zero] using hsmooth.hasFDerivAt (WithLp.toLp 2 (x, w₀))
  have hd : HasDerivAt (fun t : ℝ ↦ f (WithLp.toLp 2 (x, w₀ + t • g₂))) (‖g₂‖ ^ 2) 0 := by
    simpa [Function.comp_def, g₂, WithLp.prod_inner_apply, WithLp.toLp_fst, WithLp.toLp_snd,
      WithLp.ofLp_fst, WithLp.ofLp_snd, real_inner_self_eq_norm_sq] using
      hf0.comp_hasDerivAt 0 hpath
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 (IsLocalMin.hasDerivAt_eq_zero
    (Eventually.of_forall fun t ↦ by simpa using isMinOn_iff.1 hmin (w₀ + t • g₂) (Set.mem_univ _))
    hd))

private lemma partialMin_sandwich (hf : ConvexOn ℝ Set.univ f) (hsmooth : HasLipschitzGrad L f g)
    (hy : ∀ x, IsMinOn (fun w ↦ f (WithLp.toLp 2 (x, w))) Set.univ (y x)) (x x' : H₁) :
    f (WithLp.toLp 2 (x, y x)) + ⟪(WithLp.ofLp (g (WithLp.toLp 2 (x, y x)))).1, x' - x⟫ ≤
        f (WithLp.toLp 2 (x', y x')) ∧
      f (WithLp.toLp 2 (x', y x')) ≤ f (WithLp.toLp 2 (x, y x)) +
        ⟪(WithLp.ofLp (g (WithLp.toLp 2 (x, y x)))).1, x' - x⟫ + L / 2 * ‖x' - x‖ ^ 2 := by
  have hg₂ := hsmooth.snd_grad_eq_zero_of_isMinOn (hy x); refine ⟨?_, ?_⟩
  · have hlow := hf.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt (WithLp.toLp 2 (x, y x)))
      (WithLp.toLp 2 (x', y x'))
    rw [WithLp.prod_inner_apply] at hlow
    simpa only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_fst,
      WithLp.ofLp_snd, hg₂, inner_zero_left, add_zero] using hlow
  · have hupp := hsmooth.apply_le_add_inner_add_div_norm_sq
      (WithLp.toLp 2 (x, y x)) (WithLp.toLp 2 (x', y x))
    rw [show WithLp.toLp 2 (x', y x) - WithLp.toLp 2 (x, y x) =
      WithLp.toLp 2 (x' - x, (0 : H₂)) from WithLp.ofLp_injective 2 (by simp),
      WithLp.prod_inner_apply, WithLp.prod_norm_sq_eq_of_L2] at hupp
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.toLp_fst, WithLp.toLp_snd,
      inner_zero_right, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at hupp
    exact (isMinOn_iff.1 (hy x') (y x) (Set.mem_univ _)).trans hupp

/-- Baillon–Haddad co-coercivity of the reduced gradient under exact partial minimization. -/
theorem HasLipschitzGrad.partialMin_cocoercive (hf : ConvexOn ℝ Set.univ f)
    (hsmooth : HasLipschitzGrad L f g)
    (hy : ∀ x, IsMinOn (fun w ↦ f (WithLp.toLp 2 (x, w))) Set.univ (y x)) (x₁ x₂ : H₁) :
    let g₁ : H₁ → H₁ := fun u ↦ (WithLp.ofLp (g (WithLp.toLp 2 (u, y u)))).1
    ‖g₁ x₁ - g₁ x₂‖ ^ 2 ≤ L * ⟪g₁ x₁ - g₁ x₂, x₁ - x₂⟫ := by
  intro g₁; set φ : H₁ → ℝ := fun u ↦ f (WithLp.toLp 2 (u, y u))
  rcases hsmooth.nonneg.eq_or_lt with hL0 | hLpos
  · have haff (u v : H₁) : φ v = φ u + ⟪g₁ u, v - u⟫ := by
      have hs := partialMin_sandwich hf hsmooth hy u v; rw [← hL0] at hs; linarith
    have hsq : ⟪g₁ x₁ - g₁ x₂, g₁ x₁ - g₁ x₂⟫ = 0 := by
      set h := g₁ x₁ - g₁ x₂
      have h1 := haff x₁ (x₁ + h); have h2 := haff x₂ (x₁ + h); have h3 := haff x₂ x₁
      rw [show (x₁ + h) - x₁ = h by abel] at h1
      rw [show (x₁ + h) - x₂ = (x₁ - x₂) + h by abel, inner_add_right] at h2
      rw [inner_sub_left]; linarith
    rw [real_inner_self_eq_norm_sq] at hsq; rw [hsq, ← hL0, zero_mul]
  · have hstep (u v : H₁) : 1 / (2 * L) * ‖g₁ v - g₁ u‖ ^ 2 ≤ φ v - φ u - ⟪g₁ u, v - u⟫ := by
      let d : H₁ := g₁ v - g₁ u; let w : H₁ := v - (1 / L) • d
      have h1 := (partialMin_sandwich hf hsmooth hy u w).1
      have h2 := (partialMin_sandwich hf hsmooth hy v w).2
      rw [show w - u = (v - u) - (1 / L) • d by dsimp only [w]; abel, inner_sub_right,
        inner_smul_right] at h1
      rw [show w - v = -(1 / L) • d by dsimp only [w]; rw [sub_sub_cancel_left, neg_smul],
        inner_smul_right, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (one_div_pos.2 hLpos), mul_pow] at h2
      have hsub : ⟪g₁ v, d⟫ - ⟪g₁ u, d⟫ = ‖d‖ ^ 2 := by
        rw [← inner_sub_left, real_inner_self_eq_norm_sq]
      have halg : -(1 / L) * ‖d‖ ^ 2 + L / 2 * ((1 / L) ^ 2 * ‖d‖ ^ 2) =
          -(1 / (2 * L)) * ‖d‖ ^ 2 := by field_simp [hLpos.ne']; ring
      linarith [congrArg (fun z ↦ -(1 / L) * z) hsub]
    have hs1 := hstep x₁ x₂; have hs2 := hstep x₂ x₁; rw [norm_sub_rev] at hs1
    have hin : ⟪g₁ x₁, x₂ - x₁⟫ + ⟪g₁ x₂, x₁ - x₂⟫ = -⟪g₁ x₁ - g₁ x₂, x₁ - x₂⟫ := by
      rw [show x₂ - x₁ = -(x₁ - x₂) by abel, inner_neg_right, inner_sub_left]; ring
    have hsum : 1 / L * ‖g₁ x₁ - g₁ x₂‖ ^ 2 ≤ ⟪g₁ x₁ - g₁ x₂, x₁ - x₂⟫ := by
      have : (1 / (2 * L) + 1 / (2 * L)) * ‖g₁ x₁ - g₁ x₂‖ ^ 2 = 1 / L * ‖g₁ x₁ - g₁ x₂‖ ^ 2 := by
        field_simp [hLpos.ne']; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum hLpos.le
    rwa [show L * (1 / L * ‖g₁ x₁ - g₁ x₂‖ ^ 2) = ‖g₁ x₁ - g₁ x₂‖ ^ 2 by field_simp [hLpos.ne']]
      at hmul

/-- **Partial-minimization `L`-smoothness preservation** on `WithLp 2 (H₁ × H₂)`. -/
theorem HasLipschitzGrad.partialMin (hf : ConvexOn ℝ Set.univ f) (hsmooth : HasLipschitzGrad L f g)
    (hy : ∀ x, IsMinOn (fun w ↦ f (WithLp.toLp 2 (x, w))) Set.univ (y x)) :
    HasLipschitzGrad L (fun x ↦ f (WithLp.toLp 2 (x, y x)))
      (fun x ↦ (WithLp.ofLp (g (WithLp.toLp 2 (x, y x)))).1) := by
  set φ : H₁ → ℝ := fun x ↦ f (WithLp.toLp 2 (x, y x))
  set g₁ : H₁ → H₁ := fun x ↦ (WithLp.ofLp (g (WithLp.toLp 2 (x, y x)))).1
  refine (hasLipschitzGrad_iff).2 ⟨hsmooth.nonneg, fun x ↦ ?_, fun x₁ x₂ ↦ ?_⟩
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
    have hbound (h : H₁) : ‖φ (x + h) - φ x - innerSL ℝ (g₁ x) h‖ ≤ L / 2 * ‖h‖ ^ 2 := by
      have hs := partialMin_sandwich hf hsmooth hy x (x + h)
      rw [show (x + h) - x = h by abel] at hs
      rw [Real.norm_eq_abs, abs_of_nonneg (by simp only [innerSL_apply_apply]; linarith [hs.1])]
      simp only [innerSL_apply_apply]; linarith [hs.2]
    rcases hsmooth.nonneg.eq_or_lt with hL0 | hLpos
    · exact Eventually.of_forall fun h ↦ by
        have hb := hbound h; rw [← hL0, zero_div, zero_mul] at hb
        exact hb.trans (mul_nonneg hc.le (norm_nonneg h))
    · filter_upwards [Metric.ball_mem_nhds (0 : H₁) (show (0 : ℝ) < 2 * c / L by positivity)]
        with h hh
      rw [Metric.mem_ball, dist_zero_right] at hh
      have := mul_le_mul_of_nonneg_left hh.le hLpos.le; rw [mul_div_cancel₀ _ hLpos.ne'] at this
      nlinarith [hbound h, norm_nonneg h]
  · have hmul : ‖g₁ x₁ - g₁ x₂‖ ^ 2 ≤ L * (‖g₁ x₁ - g₁ x₂‖ * ‖x₁ - x₂‖) :=
      (hsmooth.partialMin_cocoercive hf hy x₁ x₂).trans
        (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hsmooth.nonneg)
    change ‖g₁ x₁ - g₁ x₂‖ ≤ L * ‖x₁ - x₂‖
    by_cases h0 : ‖g₁ x₁ - g₁ x₂‖ = 0
    · rw [h0]; exact mul_nonneg hsmooth.nonneg (norm_nonneg _)
    · have : 0 < ‖g₁ x₁ - g₁ x₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0); nlinarith

/-- **Strict smoothness improvement witness**: `f(x, y) = (x - y)² + y²` is `6`-smooth with every
valid `L` satisfying `4 < L`, yet `φ(x) = inf_y f(x, y) = x² / 2` is `1`-smooth. -/
theorem strict_smoothness_improvement_witness :
    let f : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ (z.fst - z.snd) ^ 2 + z.snd ^ 2
    let g : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ) :=
      fun z ↦ WithLp.toLp 2 (2 * (z.fst - z.snd), 4 * z.snd - 2 * z.fst)
    let y : ℝ → ℝ := fun x ↦ x / 2
    ConvexOn ℝ Set.univ f ∧ HasLipschitzGrad 6 f g ∧
      (∀ x, IsMinOn (fun w ↦ f (WithLp.toLp 2 (x, w))) Set.univ (y x)) ∧
      (∀ x, f (WithLp.toLp 2 (x, y x)) = x ^ 2 / 2) ∧
      HasLipschitzGrad 1 (fun x ↦ f (WithLp.toLp 2 (x, y x))) id ∧
      (∀ L g', HasLipschitzGrad L f g' → 4 < L) := by
  intro f g y
  have hf_fderiv (z : WithLp 2 (ℝ × ℝ)) : HasFDerivAt f (innerSL ℝ (g z)) z := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : WithLp 2 (ℝ × ℝ))
      (show (0 : ℝ) < c / 3 by positivity)] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    have hbd : ‖f (z + h) - f z - innerSL ℝ (g z) h‖ ≤ 3 * ‖h‖ ^ 2 := by
      rw [show f (z + h) - f z - innerSL ℝ (g z) h = (h.fst - h.snd) ^ 2 + h.snd ^ 2 by
        simp only [f, g, innerSL_apply_apply, WithLp.prod_inner_apply, WithLp.ofLp_fst,
          WithLp.ofLp_snd, WithLp.add_fst, WithLp.add_snd, RCLike.inner_apply, conj_trivial]; ring,
        Real.norm_eq_abs, abs_of_nonneg (by positivity), WithLp.prod_norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (h.fst + h.snd)]
    nlinarith [norm_nonneg h]
  have hf_conv : ConvexOn ℝ Set.univ f := ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ by
    simp only [f, WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd, smul_eq_mul]
    have ha' : a = 1 - b := by linarith
    nlinarith [mul_nonneg ha hb, sq_nonneg ((z₁.fst - z₁.snd) - (z₂.fst - z₂.snd)),
      sq_nonneg (z₁.snd - z₂.snd), show (a * z₁.fst + b * z₂.fst - (a * z₁.snd + b * z₂.snd)) ^ 2 +
        (a * z₁.snd + b * z₂.snd) ^ 2 - (a * ((z₁.fst - z₁.snd) ^ 2 + z₁.snd ^ 2) +
          b * ((z₂.fst - z₂.snd) ^ 2 + z₂.snd ^ 2)) =
        -(a * b * ((z₁.fst - z₁.snd - (z₂.fst - z₂.snd)) ^ 2 + (z₁.snd - z₂.snd) ^ 2)) by
          rw [ha']; ring]⟩
  have hf_lip (z₁ z₂ : WithLp 2 (ℝ × ℝ)) : ‖g z₁ - g z₂‖ ≤ 6 * ‖z₁ - z₂‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp only [g, WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd,
      Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (2 * (z₁.fst - z₂.fst) + 3 * (z₁.snd - z₂.snd)),
      sq_nonneg (z₁.fst - z₂.fst), sq_nonneg (z₁.snd - z₂.snd)]
  refine ⟨hf_conv, (hasLipschitzGrad_iff).2 ⟨by norm_num, hf_fderiv, hf_lip⟩,
    fun x ↦ isMinOn_iff.2 fun w _ ↦ by
      simp only [f, y, WithLp.toLp_fst, WithLp.toLp_snd]; nlinarith [sq_nonneg (w - x / 2)],
    fun x ↦ by simp only [f, y, WithLp.toLp_fst, WithLp.toLp_snd]; ring,
    (by rw [show (fun x : ℝ ↦ f (WithLp.toLp 2 (x, y x))) = fun x : ℝ ↦ ‖x‖ ^ 2 / 2 by
      ext x; simp only [f, y, WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]; ring]
        exact hasLipschitzGrad_half_norm_sq), fun L g' hg' ↦ ?_⟩
  have hg'_eq (z : WithLp 2 (ℝ × ℝ)) : g' z = g z := ext_inner_right ℝ fun v ↦ by
    simpa using congrArg (fun T ↦ T v) ((hg'.hasFDerivAt z).unique (hf_fderiv z))
  have hlip := hg'.lipschitz (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))) 0
  rw [hg'_eq, hg'_eq, show g 0 = 0 from WithLp.ofLp_injective 2 (by simp [g]),
    sub_zero, sub_zero] at hlip
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hlip 2
  rw [mul_pow, show ‖g (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)))‖ ^ 2 = 20 by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp [g]; norm_num,
    show ‖WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))‖ ^ 2 = 1 by rw [WithLp.prod_norm_sq_eq_of_L2]; simp,
    mul_one] at hsq; nlinarith [hg'.nonneg]
end PartialMinSmoothness
end TauCeti

/-! ### Non-vacuity and sharpness witnesses on `Fin 2 × Fin 2` -/
namespace Matrix
section Witnesses
/-- Positive witness on `Fin 2 × Fin 2`: full support, uniform marginals `(1/2, 1/2)`, `C = 0`,
`γ = 1` satisfies `HasStrictSupportFeasible`, has `sparseEntropicOpt = 1/4`, and attains the dual
minimum at `(0, 0)`. -/
theorem hasStrictSupportFeasible_fin2_uniform :
    let a : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 4 : ℝ)
    HasStrictSupportFeasible (Finset.univ : Finset (Fin 2 × Fin 2)) a a ∧
      sparseEntropicOpt Finset.univ 1 a a (0 : Matrix (Fin 2) (Fin 2) ℝ) = P ∧
      IsMinOn (Function.uncurry (sparseEntropicDual Finset.univ 1 a a
        (0 : Matrix (Fin 2) (Fin 2) ℝ))) Set.univ (0, 0) := by
  intro a P
  have hPmem : P ∈ sparseTransportPolytope (Finset.univ : Finset (Fin 2 × Fin 2)) a a :=
    ⟨fun _ _ ↦ by norm_num [P], (hasMarginals_def P a a).2
      ⟨fun _ ↦ by simp [P, a]; norm_num, fun _ ↦ by simp [P, a]; norm_num⟩,
      fun _ _ h ↦ absurd (Finset.mem_univ _) h⟩
  have ha : ∑ i : Fin 2, a i = 1 := by simp [a]
  have hQ0 : sparseGibbsCoupling Finset.univ 1 (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = P := by
    ext i j; rw [sparseGibbsCoupling_apply_of_mem 1 0 0 0 (Finset.mem_univ (i, j)),
      Finset.softmax_apply]; simp [P]
  have hmin : IsMinOn (Function.uncurry (sparseEntropicDual Finset.univ 1 a a
      (0 : Matrix (Fin 2) (Fin 2) ℝ))) Set.univ (0, 0) :=
    ((sparseEntropicDual_optimality_tfae Finset.univ_nonempty one_pos ha 0 0 0).out 1 2).2
      (hQ0.symm ▸ hPmem)
  exact ⟨⟨P, hPmem, fun _ _ ↦ by norm_num [P]⟩, by
    rw [← sparseGibbsCoupling_eq_sparseEntropicOpt_of_isMinOn Finset.univ_nonempty one_pos ha 0
      hmin, hQ0], hmin⟩

/-- Upper-triangular support `{(0, 0), (0, 1), (1, 1)}` with uniform marginals `(1/2, 1/2)` has a
nonempty polytope, yet `¬ HasStrictSupportFeasible`. -/
theorem not_hasStrictSupportFeasible_fin2_upperTri :
    let S : Finset (Fin 2 × Fin 2) := {(0, 0), (0, 1), (1, 1)}
    let a : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    (∀ i, 0 < a i) ∧ (sparseTransportPolytope S a a).Nonempty ∧
      ¬ HasStrictSupportFeasible S a a := by
  intro S a
  refine ⟨fun _ ↦ by norm_num [a], ⟨Matrix.of fun i j ↦ if i = j then (1 / 2 : ℝ) else 0,
      fun i j ↦ by by_cases h : i = j <;> simp [h],
      (hasMarginals_def _ _ _).2
        ⟨fun i ↦ by fin_cases i <;> simp [a], fun j ↦ by fin_cases j <;> simp [a]⟩,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [S] at hij ⊢⟩, ?_⟩
  rintro ⟨Q, hQmem, hQpos⟩
  have hQ10 : Q 1 0 = 0 := hQmem.2.2 1 0 (by decide)
  have hcol0 : Q 0 0 + Q 1 0 = 1 / 2 := by
    simpa [a, Fin.sum_univ_two] using ((hasMarginals_def Q a a).1 hQmem.2.1).2 0
  have hrow0 : Q 0 0 + Q 0 1 = 1 / 2 := by
    simpa [a, Fin.sum_univ_two] using ((hasMarginals_def Q a a).1 hQmem.2.1).1 0
  linarith [hQpos (0, 1) (by decide)]

/-- Sharpness counterexample (Menon–Brualdi): on `{(0,0),(0,1),(1,1)}` with `a = (1/2, 1/2)`, no
dual minimizer exists for any `C` and `γ > 0`, even though strong duality holds unconditionally. -/
theorem not_exists_isMinOn_sparseEntropicDual_fin2_upperTri {γ : ℝ} (hγ : 0 < γ)
    (C : Matrix (Fin 2) (Fin 2) ℝ) :
    let S : Finset (Fin 2 × Fin 2) := {(0, 0), (0, 1), (1, 1)}
    let a : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    (¬ ∃ u v, IsMinOn (Function.uncurry (sparseEntropicDual S γ a a C)) Set.univ (u, v)) ∧
      sInf (sparseEntropicObj S γ C '' sparseTransportPolytope S a a) =
        -sInf (Set.range fun uv : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
          sparseEntropicDual S γ a a C uv.1 uv.2) := by
  intro S a; have hS : S.Nonempty := ⟨(0, 0), by decide⟩
  have ha : ∑ i : Fin 2, a i = 1 := by simp [a]
  obtain ⟨_, hne, hnot⟩ := not_hasStrictSupportFeasible_fin2_upperTri
  exact ⟨by rwa [exists_isMinOn_sparseEntropicDual_iff hS hγ ha C],
    sInf_sparseEntropicObj_eq_neg_sInf_sparseEntropicDual hS hγ ha hne C⟩

/-- Counterexample showing `obj(Q) = -dual(u, v)` alone does *not* imply feasibility of
`Q = sparseGibbsCoupling S γ C u v`: at `(u, v) = (0, 0)` it holds even for `a = (1/4, 3/4)`. -/
theorem sparseEntropicObj_eq_neg_dual_not_mem_polytope_fin2 :
    let a : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 / 4 : ℝ) else 3 / 4
    let b : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    sparseEntropicObj Finset.univ 1 (0 : Matrix (Fin 2) (Fin 2) ℝ)
        (sparseGibbsCoupling Finset.univ 1 0 0 0) =
      -sparseEntropicDual Finset.univ 1 a b 0 0 0 ∧
      sparseGibbsCoupling Finset.univ 1 (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ∉
        sparseTransportPolytope Finset.univ a b := by
  intro a b; refine ⟨?_, fun hmem ↦ ?_⟩
  · have h := sparseEntropicObj_add_sparseEntropicDual_gibbs
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin 2 × Fin 2)).Nonempty)
      one_ne_zero a b 0 0 0
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h; linarith
  · have hrow0 : ∑ j : Fin 2, sparseGibbsCoupling Finset.univ 1
        (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 0 j = a 0 := ((hasMarginals_def _ _ _).1 hmem.2.1).1 0
    have hval (j : Fin 2) : sparseGibbsCoupling Finset.univ 1
        (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 0 j = 1 / 4 := by
      rw [sparseGibbsCoupling_apply_of_mem 1 0 0 0 (Finset.mem_univ (0, j)), Finset.softmax_apply]
      simp
    simp only [Fin.sum_univ_two, hval, a, ↓reduceIte] at hrow0; norm_num at hrow0
end Witnesses
end Matrix
