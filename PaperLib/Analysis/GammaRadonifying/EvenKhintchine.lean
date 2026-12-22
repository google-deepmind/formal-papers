/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.GammaRadonifying.GaussianWick

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Positive

/-!
# Even-Integer Noncommutative Khintchine Inequality

This module proves the sharp even-integer noncommutative Khintchine upper bound
(`TauCeti.nck_even_upper`) with constant `√m` for Schatten classes `S^{2m}(K)` (`m ≥ 1`),
combining the circular complex Gaussian integration-by-parts formula and finite-rank spectral Young
inequalities of `PaperLib.Analysis.GammaRadonifying.GaussianWick` with finite-rank density in
`S^{2m}(K)`.

## Main declarations

* `TauCeti.nck_even_upper`: for every integer `m ≥ 1` and finite family
  `x : ι → SchattenEnd ℂ K (2 * m)`,
  `(𝔼 ‖∑ i, γ_i x_i‖_{2m}^{2m})^{1/(2m)} ≤ √m * max ‖colSquare x‖_{2m} ‖rowSquare x‖_{2m}`.
-/

noncomputable section

open ContinuousLinearMap Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Topology

namespace TauCeti

section EvenNCK

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace K] in
private lemma clm_sum_comp {ι : Type*} (s : Finset ι) (f : ι → K →L[ℂ] K) (g : K →L[ℂ] K) :
    (∑ i ∈ s, f i).comp g = ∑ i ∈ s, (f i).comp g := by ext v; simp

omit [CompleteSpace K] in
private lemma clm_comp_sum {ι : Type*} (s : Finset ι) (g : K →L[ℂ] K) (f : ι → K →L[ℂ] K) :
    g.comp (∑ i ∈ s, f i) = ∑ i ∈ s, g.comp (f i) := by ext v; simp

private lemma finite_range_adjoint_even {T : K →L[ℂ] K}
    (hT : Module.Finite ℂ (LinearMap.range (T : K →ₗ[ℂ] K))) :
    Module.Finite ℂ (LinearMap.range ((adjoint T : K →L[ℂ] K) : K →ₗ[ℂ] K)) :=
  Module.rank_lt_aleph0_iff.1 (((ContinuousLinearMap.rank_adjoint_le_iff T).2
    (le_of_eq (Module.finrank_eq_rank ℂ (LinearMap.range (T : K →ₗ[ℂ] K))).symm)).trans_lt
      Cardinal.natCast_lt_aleph0)

omit [CompleteSpace K] in
private lemma finite_range_finset_sum_even {ι : Type*} (s : Finset ι) (f : ι → K →L[ℂ] K)
    (hf : ∀ i ∈ s, Module.Finite ℂ (LinearMap.range (f i : K →ₗ[ℂ] K))) :
    Module.Finite ℂ (LinearMap.range ((∑ i ∈ s, f i : K →L[ℂ] K) : K →ₗ[ℂ] K)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, show LinearMap.range ((0 : K →L[ℂ] K) : K →ₗ[ℂ] K) = ⊥ by simp]
    infer_instance
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have : FiniteDimensional ℂ (LinearMap.range (f a : K →ₗ[ℂ] K)) := hf a (mem_insert_self a t)
    have : FiniteDimensional ℂ (LinearMap.range ((∑ i ∈ t, f i : K →L[ℂ] K) : K →ₗ[ℂ] K)) :=
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)
    exact Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (f a : K →ₗ[ℂ] K) ⊔
        LinearMap.range ((∑ i ∈ t, f i : K →L[ℂ] K) : K →ₗ[ℂ] K))
      (by rintro _ ⟨v, rfl⟩; exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩)

omit [CompleteSpace K] in
private lemma finite_range_comp_right {S T : K →L[ℂ] K}
    (hT : Module.Finite ℂ (LinearMap.range (T : K →ₗ[ℂ] K))) :
    Module.Finite ℂ (LinearMap.range ((S.comp T : K →L[ℂ] K) : K →ₗ[ℂ] K)) := by
  rw [show LinearMap.range ((S.comp T : K →L[ℂ] K) : K →ₗ[ℂ] K) =
    (LinearMap.range (T : K →ₗ[ℂ] K)).map (S : K →ₗ[ℂ] K) from LinearMap.range_comp _ _]
  exact Module.Finite.map _ _

omit [CompleteSpace K] in
private lemma finite_range_comp_left {S T : K →L[ℂ] K}
    (hS : Module.Finite ℂ (LinearMap.range (S : K →ₗ[ℂ] K))) :
    Module.Finite ℂ (LinearMap.range ((S.comp T : K →L[ℂ] K) : K →ₗ[ℂ] K)) := by
  have : FiniteDimensional ℂ (LinearMap.range (S : K →ₗ[ℂ] K)) := hS
  exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range _ _)

private lemma gauge_schatten_congr_even {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (h : p = q)
    (A : K →L[ℂ] K) :
    (OperatorIdealFamily.schatten ℂ p hp).gauge A =
      (OperatorIdealFamily.schatten ℂ q hq).gauge A := by
  subst h; rfl

private lemma gauge_lt_top_of_isSchatten_even {p : ℝ} {hp : 1 ≤ p} {A : K →L[ℂ] K}
    (hA : IsSchatten p hp A) : (OperatorIdealFamily.schatten ℂ p hp).gauge A < ∞ := by
  rwa [← OperatorIdealFamily.operatorGauge_apply, ← OperatorGauge.mem_finiteSubmodule]

private lemma adjoint_mem_schatten_even {p : ℝ} {hp : 1 ≤ p} {A : K →L[ℂ] K}
    (hA : IsSchatten p hp A) : IsSchatten p hp (adjoint A) := by
  refine OperatorGauge.mem_finiteSubmodule.2 ?_
  rw [OperatorIdealFamily.operatorGauge_apply, gauge_schatten_adjoint]
  exact gauge_lt_top_of_isSchatten_even hA

private lemma toContinuousLinearMap_finset_sum {ι : Type*} {p : ℝ} {hp : 1 ≤ p}
    (s : Finset ι) (f : ι → SchattenEnd ℂ K p hp) :
    (∑ i ∈ s, f i).toContinuousLinearMap = ∑ i ∈ s, (f i).toContinuousLinearMap := by
  let L := OperatorGauge.Carrier.toContinuousLinearMapL
    ((OperatorIdealFamily.schatten ℂ p hp).operatorGauge K K)
  simpa only [L, OperatorGauge.Carrier.toContinuousLinearMapL_apply] using map_sum L f s

omit [CompleteSpace K] in
/-- Expand `(∑ i, α i • A i) ^ n` as a sum over `Fin n → ι` of scalar products times operator
products. -/
private lemma clm_sum_smul_pow {ι : Type*} [Fintype ι] (α : ι → ℂ) (A : ι → (K →L[ℂ] K))
    (n : ℕ) :
    (∑ i : ι, α i • A i) ^ n =
      ∑ f : Fin n → ι, (∏ l : Fin n, α (f l)) •
        (List.ofFn fun l : Fin n ↦ A (f l)).prod := by
  induction n with
  | zero =>
    rw [pow_zero, Fintype.sum_unique]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_smul, List.ofFn_zero, List.prod_nil]
  | succ n ih =>
    rw [pow_succ', ih, Finset.sum_mul]
    have hstep :
        ∑ i : ι, (α i • A i) *
            ∑ f : Fin n → ι, (∏ l : Fin n, α (f l)) •
              (List.ofFn fun l : Fin n ↦ A (f l)).prod =
          ∑ p : ι × (Fin n → ι),
            (α p.1 * ∏ l : Fin n, α (p.2 l)) •
              (A p.1 * (List.ofFn fun l : Fin n ↦ A (p.2 l)).prod) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    rw [hstep]
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) ↦ ι)) _ _ fun p ↦ ?_
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      List.ofFn_succ, List.prod_cons]

/-- Helper for finite-rank even-integer NCK upper bound: for `m ≥ 1` and finite-rank operators
`x : ι → K →L[ℂ] K`,
`𝔼 ‖∑ i, γ_i x_i‖_{2m}^{2m} ≤ m * max(‖colSquare x‖_{2m}, ‖rowSquare x‖_{2m})^2 *
  𝔼 ‖∑ i, γ_i x_i‖_{2m}^{2m - 2}`. -/
private lemma nck_even_moment_step_of_finiteRank {ι : Type*} [Fintype ι]
    (m : ℕ) (hm : 1 ≤ m) {x : ι → K →L[ℂ] K}
    (hx : ∀ i, Module.Finite ℂ (LinearMap.range (x i : K →ₗ[ℂ] K))) :
    let μ := stdGaussian (EuclideanSpace ℝ (ι × Fin 2))
    let hm2 : (1 : ℝ) ≤ (2 * m : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * m)
    let M : ℝ := max
      ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge (colSquare x)).toReal
      ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge (rowSquare x)).toReal
    let S : EuclideanSpace ℝ (ι × Fin 2) → (K →L[ℂ] K) := fun g ↦ ∑ i, circGauss g i • x i
    ∫ g, ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge (S g)).toReal ^ (2 * m) ∂μ ≤
      (m : ℝ) * M ^ 2 *
        ∫ g, ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge (S g)).toReal ^
          (2 * (m - 1)) ∂μ := by
  classical
  intro μ hm2 M S
  have hhm : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hS_fin (g : EuclideanSpace ℝ (ι × Fin 2)) :
      Module.Finite ℂ (LinearMap.range (S g : K →ₗ[ℂ] K)) :=
    finite_range_finset_sum_even Finset.univ (fun i ↦ circGauss g i • x i) fun i _ ↦ by
      have : FiniteDimensional ℂ (LinearMap.range (x i : K →ₗ[ℂ] K)) := hx i
      refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (x i : K →ₗ[ℂ] K)) ?_
      rintro _ ⟨v, rfl⟩
      exact Submodule.smul_mem _ _ ⟨v, rfl⟩
  let A (g : EuclideanSpace ℝ (ι × Fin 2)) : K →L[ℂ] K := (adjoint (S g)).comp (S g)
  let B (g : EuclideanSpace ℝ (ι × Fin 2)) : K →L[ℂ] K := (S g).comp (adjoint (S g))
  have hA_eq (g : EuclideanSpace ℝ (ι × Fin 2)) :
      A g = ∑ p : ι × ι, (conj (circGauss g p.1) * circGauss g p.2) •
        ((adjoint (x p.1)).comp (x p.2)) := by
    simp only [A, S, map_sum, clm_sum_comp, clm_comp_sum, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smulₛₗ, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul]
  have hB_eq (g : EuclideanSpace ℝ (ι × Fin 2)) :
      B g = ∑ p : ι × ι, (circGauss g p.1 * conj (circGauss g p.2)) •
        ((x p.1).comp (adjoint (x p.2))) := by
    simp only [B, S, map_sum, clm_sum_comp, clm_comp_sum, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smulₛₗ, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul]
  have hnorm_pow_eq (g : EuclideanSpace ℝ (ι × Fin 2)) :
      ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge (S g)).toReal ^ (2 * m) =
        ((A g) ^ m).operatorTrace.re := by
    have hA_pos : (A g).IsPositive := isPositive_adjoint_comp_self (S g)
    have hA_fin : Module.Finite ℂ (LinearMap.range (A g : K →ₗ[ℂ] K)) :=
      finite_range_comp_left (finite_range_adjoint_even (hS_fin g))
    obtain ⟨_, _, _, _, _, _, _, hspec⟩ := exists_pos_eigenbasis_of_finite_range hA_pos hA_fin
    have hsm := hspec m hm
    have hAg : ((OperatorIdealFamily.schatten ℂ (m : ℝ) hhm).gauge (A g)).toReal =
        ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge (S g)).toReal ^ 2 := by
      rw [← ENNReal.toReal_pow]
      congr 1
      rw [gauge_schatten_adjoint_comp_self (m : ℝ) hhm]
      exact congrArg (· ^ 2) (gauge_schatten_congr_even (by linarith) hm2 (by push_cast; ring) _)
    rw [hsm.2, ← hsm.1, hAg, ← pow_mul]
  let W (f : Fin m → ι × ι) : K →L[ℂ] K :=
    (List.ofFn fun l : Fin m ↦ (adjoint (x (f l).1)).comp (x (f l).2)).prod
  have hW_tc (f : Fin m → ι × ι) :
      W f ∈ ((OperatorIdealFamily.traceClass ℂ).operatorGauge K K).finiteSubmodule := by
    rw [← OperatorIdealFamily.schatten_one]
    refine mem_schatten_of_finiteRank 1 le_rfl ?_
    obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    subst hk
    have hW_eq : W f = ((adjoint (x (f 0).1)).comp (x (f 0).2)).comp
        (List.ofFn fun l : Fin k ↦ (adjoint (x (f l.succ).1)).comp (x (f l.succ).2)).prod := by
      dsimp only [W]; rw [List.ofFn_succ, List.prod_cons, ContinuousLinearMap.mul_def]
    rw [hW_eq]
    exact finite_range_comp_left (finite_range_comp_left (finite_range_adjoint_even (hx (f 0).1)))
  have hAm_tr (g : EuclideanSpace ℝ (ι × Fin 2)) :
      ((A g) ^ m).operatorTrace =
        ∑ f : Fin m → ι × ι,
          (∏ l : Fin m, (conj (circGauss g (f l).1) * circGauss g (f l).2)) *
            (W f).operatorTrace := by
    rw [hA_eq g, clm_sum_smul_pow, operatorTrace_finset_sum]
    · refine Finset.sum_congr rfl fun f _ ↦ ContinuousLinearMap.operatorTrace_smul _ _
    · intro f _
      exact ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
        (Submodule.smul_mem _ _ (hW_tc f)) _
  have hmono_int (f : Fin m → ι × ι) :
      Integrable (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦
        (∏ l : Fin m, (conj (circGauss g (f l).1) * circGauss g (f l).2)) *
          (W f).operatorTrace) μ := by
    have hs := memLp_finset_prod_complex (Finset.univ : Finset (Fin m))
      (fun l g ↦ circGauss g (f l).2) (fun l _ r hr ↦ memLp_circGauss (f l).2 r hr)
      2 (by simp) (by simp)
    have ht := memLp_finset_prod_complex (Finset.univ : Finset (Fin m))
      (fun l g ↦ conj (circGauss g (f l).1))
      (fun l _ r hr ↦ Complex.conjCLE.toContinuousLinearMap.comp_memLp'
        (memLp_circGauss (f l).1 r hr))
      2 (by simp) (by simp)
    have hmul := ht.integrable_mul hs
    refine (hmul.mul_const (W f).operatorTrace).congr (Eventually.of_forall fun g ↦ ?_)
    simp [Finset.prod_mul_distrib]
  have hterm_tc (r : ℕ) (v : Fin (m - 1 - r) → ι × ι) (j : ι) (u : Fin r → ι × ι) :
      (((List.ofFn fun l : Fin (m - 1 - r) ↦
          (adjoint (x (v l).1)).comp (x (v l).2)).prod).comp
        (((adjoint (x j)).comp
          ((List.ofFn fun l : Fin r ↦
            (x (u l).1).comp (adjoint (x (u l).2))).prod)).comp
          (x j))) ∈
        ((OperatorIdealFamily.traceClass ℂ).operatorGauge K K).finiteSubmodule := by
    rw [← OperatorIdealFamily.schatten_one]
    exact mem_schatten_of_finiteRank 1 le_rfl
      (finite_range_comp_right (finite_range_comp_right (hx j)))
  have htr_int :
      ∫ g, ((A g) ^ m).operatorTrace ∂μ =
        ∑ r ∈ Finset.range m,
          ∫ g, (((A g) ^ (m - 1 - r)).comp
            (∑ j : ι, ((adjoint (x j)).comp ((B g) ^ r)).comp (x j))).operatorTrace ∂μ := by
    simp_rw [hAm_tr]
    rw [integral_finsetSum _ fun f _ ↦ hmono_int f]
    let z0 : Fin m := ⟨0, by omega⟩
    have hibp_f (f : Fin m → ι × ι) :
        ∫ g, (∏ l : Fin m, (conj (circGauss g (f l).1) * circGauss g (f l).2)) *
            (W f).operatorTrace ∂μ =
          ∑ a : Fin m, if (f z0).1 = (f a).2 then
            (∫ g, (∏ l ∈ (Finset.univ : Finset (Fin m)).erase a, circGauss g (f l).2) *
              (∏ l ∈ (Finset.univ : Finset (Fin m)).erase z0, conj (circGauss g (f l).1)) ∂μ) *
              (W f).operatorTrace
          else 0 := by
      rw [integral_mul_const]
      have hrew (g : EuclideanSpace ℝ (ι × Fin 2)) :
          ∏ l : Fin m, (conj (circGauss g (f l).1) * circGauss g (f l).2) =
            conj (circGauss g (f z0).1) *
              ((∏ l : Fin m, circGauss g (f l).2) *
                (∏ l ∈ (Finset.univ : Finset (Fin m)).erase z0, conj (circGauss g (f l).1))) := by
        rw [Finset.prod_mul_distrib,
          ← Finset.mul_prod_erase Finset.univ (fun l ↦ conj (circGauss g (f l).1))
            (Finset.mem_univ z0)]
        ring
      simp_rw [hrew]
      have hibp := integral_conj_circGauss_mul_prod Finset.univ (Finset.univ.erase z0) (f z0).1
        (fun l ↦ (f l).2) (fun l ↦ (f l).1)
      dsimp only at hibp
      rw [hibp, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      split_ifs <;> simp [μ]
    simp_rw [hibp_f]
    rw [Finset.sum_comm]
    let g_idx (r : ℕ) : ℂ :=
      if hr : r < m then
        ∑ f : Fin m → ι × ι, if (f z0).1 = (f ⟨r, hr⟩).2 then
          (∫ g, (∏ l ∈ (Finset.univ : Finset (Fin m)).erase ⟨r, hr⟩, circGauss g (f l).2) *
            (∏ l ∈ (Finset.univ : Finset (Fin m)).erase z0, conj (circGauss g (f l).1)) ∂μ) *
            (W f).operatorTrace
        else 0
      else 0
    have hreindex : (∑ a : Fin m, ∑ f : Fin m → ι × ι, if (f z0).1 = (f a).2 then
          (∫ g, (∏ l ∈ (Finset.univ : Finset (Fin m)).erase a, circGauss g (f l).2) *
            (∏ l ∈ (Finset.univ : Finset (Fin m)).erase z0, conj (circGauss g (f l).1)) ∂μ) *
            (W f).operatorTrace
        else 0) = ∑ r ∈ Finset.range m, g_idx r := by
      rw [← Fin.sum_univ_eq_sum_range g_idx m]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [g_idx, a.isLt]
    rw [hreindex]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_lt : r < m := Finset.mem_range.1 hr
    dsimp only [g_idx]
    rw [dite_eq_left hr_lt]
    let qr (g : EuclideanSpace ℝ (ι × Fin 2)) : K →L[ℂ] K :=
      ((A g) ^ (m - 1 - r)).comp (∑ j : ι, ((adjoint (x j)).comp ((B g) ^ r)).comp (x j))
    have hqr_exp (g : EuclideanSpace ℝ (ι × Fin 2)) :
        (qr g).operatorTrace =
          ∑ f : Fin m → ι × ι, if (f z0).1 = (f ⟨r, hr_lt⟩).2 then
            ((∏ l ∈ (Finset.univ : Finset (Fin m)).erase ⟨r, hr_lt⟩, circGauss g (f l).2) *
              (∏ l ∈ (Finset.univ : Finset (Fin m)).erase z0, conj (circGauss g (f l).1))) *
              (W f).operatorTrace
          else 0 := by
      let M_idx := ι × (Fin r → ι × ι) × (Fin (m - 1 - r) → ι × ι)
      let toF (p : M_idx) : Fin m → ι × ι := fun l ↦
        (if h0 : l.val = 0 then p.1
          else if hle : l.val ≤ r then (p.2.1 ⟨l.val - 1, by omega⟩).2
          else (p.2.2 ⟨l.val - r - 1, by omega⟩).1,
         if hlt : l.val < r then (p.2.1 ⟨l.val, hlt⟩).1
          else if heq : l.val = r then p.1
          else (p.2.2 ⟨l.val - r - 1, by omega⟩).2)
      have hqr_sum :
          (qr g).operatorTrace =
            ∑ p : M_idx,
              ((∏ l : Fin (m - 1 - r),
                  (conj (circGauss g (p.2.2 l).1) * circGauss g (p.2.2 l).2)) *
                (∏ l : Fin r,
                  (circGauss g (p.2.1 l).1 * conj (circGauss g (p.2.1 l).2)))) *
                (((List.ofFn fun l : Fin (m - 1 - r) ↦
                    (adjoint (x (p.2.2 l).1)).comp (x (p.2.2 l).2)).prod).comp
                  (((adjoint (x p.1)).comp
                    ((List.ofFn fun l : Fin r ↦
                      (x (p.2.1 l).1).comp (adjoint (x (p.2.1 l).2))).prod)).comp
                    (x p.1))).operatorTrace := by
        dsimp only [qr]
        rw [hA_eq g, hB_eq g, clm_sum_smul_pow, clm_sum_smul_pow]
        have hcomp_exp :
            (∑ v : Fin (m - 1 - r) → ι × ι,
              (∏ l : Fin (m - 1 - r), (conj (circGauss g (v l).1) * circGauss g (v l).2)) •
                (List.ofFn fun l : Fin (m - 1 - r) ↦
                  (adjoint (x (v l).1)).comp (x (v l).2)).prod).comp
            (∑ j : ι, ((adjoint (x j)).comp
              (∑ u : Fin r → ι × ι,
                (∏ l : Fin r, (circGauss g (u l).1 * conj (circGauss g (u l).2))) •
                  (List.ofFn fun l : Fin r ↦
                    (x (u l).1).comp (adjoint (x (u l).2))).prod)).comp (x j)) =
            ∑ p : M_idx,
              ((∏ l : Fin (m - 1 - r),
                  (conj (circGauss g (p.2.2 l).1) * circGauss g (p.2.2 l).2)) *
                (∏ l : Fin r,
                  (circGauss g (p.2.1 l).1 * conj (circGauss g (p.2.1 l).2)))) •
                (((List.ofFn fun l : Fin (m - 1 - r) ↦
                    (adjoint (x (p.2.2 l).1)).comp (x (p.2.2 l).2)).prod).comp
                  (((adjoint (x p.1)).comp
                    ((List.ofFn fun l : Fin r ↦
                      (x (p.2.1 l).1).comp (adjoint (x (p.2.1 l).2))).prod)).comp
                    (x p.1))) := by
          trans ∑ v : Fin (m - 1 - r) → ι × ι, ∑ j : ι, ∑ u : Fin r → ι × ι,
            ((∏ l : Fin (m - 1 - r), (conj (circGauss g (v l).1) * circGauss g (v l).2)) *
              (∏ l : Fin r, (circGauss g (u l).1 * conj (circGauss g (u l).2)))) •
              (((List.ofFn fun l : Fin (m - 1 - r) ↦
                  (adjoint (x (v l).1)).comp (x (v l).2)).prod).comp
                (((adjoint (x j)).comp
                  ((List.ofFn fun l : Fin r ↦
                    (x (u l).1).comp (adjoint (x (u l).2))).prod)).comp (x j)))
          · rw [clm_sum_comp]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [clm_comp_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [clm_comp_sum, clm_sum_comp, clm_comp_sum]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            ext w; simp only [ContinuousLinearMap.comp_apply, smul_apply,
              map_smul, smul_smul]; congr 1; ring
          · dsimp only [M_idx]
            rw [Fintype.sum_prod_type]
            conv_rhs => arg 2; ext j; rw [Fintype.sum_prod_type]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_comm]
        rw [hcomp_exp, operatorTrace_finset_sum]
        · refine Finset.sum_congr rfl fun p _ ↦ ContinuousLinearMap.operatorTrace_smul _ _
        · intro p _
          exact ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
            (Submodule.smul_mem _ _ (hterm_tc r p.2.2 p.1 p.2.1)) _
      have htr_match (p : M_idx) :
          (((List.ofFn fun l : Fin (m - 1 - r) ↦
              (adjoint (x (p.2.2 l).1)).comp (x (p.2.2 l).2)).prod).comp
            (((adjoint (x p.1)).comp
              ((List.ofFn fun l : Fin r ↦
                (x (p.2.1 l).1).comp (adjoint (x (p.2.1 l).2))).prod)).comp
              (x p.1))).operatorTrace = (W (toF p)).operatorTrace := by
        have hprefix :
            (((adjoint (x p.1)).comp
              ((List.ofFn fun l : Fin r ↦
                (x (p.2.1 l).1).comp (adjoint (x (p.2.1 l).2))).prod)).comp (x p.1)) =
            (List.ofFn fun l : Fin (r + 1) ↦
              (adjoint (x (toF p ⟨l.val, by omega⟩).1)).comp
                (x (toF p ⟨l.val, by omega⟩).2)).prod := by
          have htelescope (k : ℕ) (a : ι) (b : ι) (u : Fin k → ι × ι) :
              ((adjoint (x a)).comp
                ((List.ofFn fun l : Fin k ↦ (x (u l).1).comp (adjoint (x (u l).2))).prod)).comp
                (x b) =
              (List.ofFn fun l : Fin (k + 1) ↦
                (adjoint (x (if h0 : l.val = 0 then a else (u ⟨l.val - 1, by omega⟩).2))).comp
                  (x (if hlt : l.val < k then (u ⟨l.val, hlt⟩).1 else b))).prod := by
            induction k generalizing a with
            | zero => simp [ContinuousLinearMap.one_def, ContinuousLinearMap.mul_def]
            | succ k ih =>
              rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons]
              have hhead :
                  (adjoint (x (if h0 : ((0 : Fin (k + 2)).val) = 0 then a else
                    (u ⟨(0 : Fin (k + 2)).val - 1, by omega⟩).2))).comp
                  (x (if hlt : (0 : Fin (k + 2)).val < k + 1 then
                    (u ⟨(0 : Fin (k + 2)).val, hlt⟩).1 else b)) =
                  (adjoint (x a)).comp (x (u 0).1) := by
                simp only [Fin.val_zero]
                rfl
              have htail :
                  (List.ofFn fun i : Fin (k + 1) ↦
                    (adjoint (x (if h0 : i.succ.val = 0 then a else
                      (u ⟨i.succ.val - 1, by omega⟩).2))).comp
                    (x (if hlt : i.succ.val < k + 1 then (u ⟨i.succ.val, hlt⟩).1 else b))) =
                  (List.ofFn fun l : Fin (k + 1) ↦
                    (adjoint (x (if h0 : l.val = 0 then (u 0).2 else
                      (u (Fin.succ ⟨l.val - 1, by omega⟩)).2))).comp
                    (x (if hlt : l.val < k then (u (Fin.succ ⟨l.val, hlt⟩)).1 else b))) := by
                refine List.ext_getElem (by simp) fun n h1 h2 ↦ ?_
                simp only [List.getElem_ofFn, Fin.val_succ]
                congr 2
                · by_cases hn0 : n = 0
                  · subst hn0; simp
                  · have hn1 : n + 1 ≠ 0 := by omega
                    simp only [dite_eq_right hn0, dite_eq_right hn1]
                    congr 2
                    exact congrArg u (Fin.ext (by dsimp; omega))
                · by_cases hnlt : n < k
                  · have hnlt1 : n + 1 < k + 1 := by omega
                    simp only [dite_eq_left hnlt, dite_eq_left hnlt1]
                    rfl
                  · have hnlt1 : ¬ n + 1 < k + 1 := by omega
                    simp only [dite_eq_right hnlt, dite_eq_right hnlt1]
              rw [hhead, htail, ← ih (u 0).2 (fun l ↦ u l.succ)]
              simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
          rw [htelescope r p.1 p.1 p.2.1]
          congr 1
          refine List.ext_getElem (by simp) fun n h1 h2 ↦ ?_
          simp only [List.getElem_ofFn]
          dsimp only [toF]
          have hl_le : n ≤ r := by simp at h1; omega
          congr 2
          · by_cases h0 : n = 0
            · simp [h0]
            · simp [h0, hl_le]
          · by_cases hlt : n < r
            · simp [hlt]
            · have heq : n = r := by omega
              simp [heq]
        have hW_split :
            W (toF p) =
              ((List.ofFn fun l : Fin (r + 1) ↦
                (adjoint (x (toF p ⟨l.val, by omega⟩).1)).comp
                  (x (toF p ⟨l.val, by omega⟩).2)).prod).comp
              ((List.ofFn fun l : Fin (m - 1 - r) ↦
                (adjoint (x (p.2.2 l).1)).comp (x (p.2.2 l).2)).prod) := by
          dsimp only [W]
          have hlist_split :
              (List.ofFn fun l : Fin m ↦
                (adjoint (x (toF p l).1)).comp (x (toF p l).2)) =
              (List.ofFn fun l : Fin (r + 1) ↦
                (adjoint (x (toF p ⟨l.val, by omega⟩).1)).comp
                  (x (toF p ⟨l.val, by omega⟩).2)) ++
              (List.ofFn fun l : Fin (m - 1 - r) ↦
                (adjoint (x (p.2.2 l).1)).comp (x (p.2.2 l).2)) := by
            refine List.ext_getElem (by simp; omega) fun n h1 h2 ↦ ?_
            simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
            split_ifs with hlt
            · rfl
            · dsimp only [toF]
              have hn0 : n ≠ 0 := by omega
              have hnle : ¬ n ≤ r := by omega
              have hnlt : ¬ n < r := by omega
              have hneq : n ≠ r := by omega
              have hidx : n - r - 1 = n - (r + 1) := by omega
              simp [hn0, hnle, hnlt, hneq, hidx]
          rw [hlist_split, List.prod_append, ContinuousLinearMap.mul_def]
        rw [hW_split, ← hprefix]
        set X : K →L[ℂ] K := (List.ofFn fun l : Fin (m - 1 - r) ↦
          (adjoint (x (p.2.2 l).1)).comp (x (p.2.2 l).2)).prod
        set Y : K →L[ℂ] K := ((adjoint (x p.1)).comp
          ((List.ofFn fun l : Fin r ↦
            (x (p.2.1 l).1).comp (adjoint (x (p.2.1 l).2))).prod)).comp (x p.1)
        by_cases hm1r : m - 1 - r = 0
        · have hX1 : X = 1 := by
            dsimp only [X]
            have : List.ofFn (fun l : Fin (m - 1 - r) ↦
                (adjoint (x (p.2.2 l).1)).comp (x (p.2.2 l).2)) = [] := by
              rw [List.eq_nil_iff_length_eq_zero, List.length_ofFn, hm1r]
            rw [this, List.prod_nil]
          simp [hX1, ContinuousLinearMap.one_def]
        · have hX_fin : Module.Finite ℂ (LinearMap.range (X : K →ₗ[ℂ] K)) := by
            obtain ⟨k, hk⟩ : ∃ k, m - 1 - r = k + 1 := ⟨m - 1 - r - 1, by omega⟩
            have hX_eq : X =
                ((adjoint (x (p.2.2 ⟨0, by omega⟩).1)).comp (x (p.2.2 ⟨0, by omega⟩).2)).comp
                  ((List.ofFn fun l : Fin k ↦
                    (adjoint (x (p.2.2 ⟨l.val + 1, by omega⟩).1)).comp
                      (x (p.2.2 ⟨l.val + 1, by omega⟩).2)).prod) := by
              dsimp only [X]
              have hlist : (List.ofFn fun l : Fin (m - 1 - r) ↦
                  (adjoint (x (p.2.2 l).1)).comp (x (p.2.2 l).2)) =
                  ((adjoint (x (p.2.2 ⟨0, by omega⟩).1)).comp (x (p.2.2 ⟨0, by omega⟩).2)) ::
                  (List.ofFn fun l : Fin k ↦
                    (adjoint (x (p.2.2 ⟨l.val + 1, by omega⟩).1)).comp
                      (x (p.2.2 ⟨l.val + 1, by omega⟩).2)) := by
                refine List.ext_getElem (by simp; omega) fun n h1 h2 ↦ ?_
                cases n with
                | zero => simp
                | succ n => simp
              rw [hlist, List.prod_cons, ContinuousLinearMap.mul_def]
            have hle : LinearMap.range (X : K →ₗ[ℂ] K) ≤
                LinearMap.range (((adjoint (x (p.2.2 ⟨0, by omega⟩).1)).comp
                  (x (p.2.2 ⟨0, by omega⟩).2)).comp
                  ((List.ofFn fun l : Fin k ↦
                    (adjoint (x (p.2.2 ⟨l.val + 1, by omega⟩).1)).comp
                      (x (p.2.2 ⟨l.val + 1, by omega⟩).2)).prod) : K →ₗ[ℂ] K) := by
              rw [← hX_eq]
            have : FiniteDimensional ℂ (LinearMap.range
                (((adjoint (x (p.2.2 ⟨0, by omega⟩).1)).comp
                  (x (p.2.2 ⟨0, by omega⟩).2)).comp
                  ((List.ofFn fun l : Fin k ↦
                    (adjoint (x (p.2.2 ⟨l.val + 1, by omega⟩).1)).comp
                      (x (p.2.2 ⟨l.val + 1, by omega⟩).2)).prod) : K →ₗ[ℂ] K)) :=
              finite_range_comp_left (finite_range_comp_left (finite_range_adjoint_even (hx _)))
            exact Submodule.finiteDimensional_of_le hle
          have hY_fin : Module.Finite ℂ (LinearMap.range (Y : K →ₗ[ℂ] K)) :=
            finite_range_comp_right (hx p.1)
          exact operatorTrace_comp_comm_of_holder one_le_two one_le_two (by norm_num)
            (mem_schatten_of_finiteRank 2 one_le_two hX_fin)
            (mem_schatten_of_finiteRank 2 one_le_two hY_fin)
      have hcoef_match (p : M_idx) :
          (∏ l : Fin (m - 1 - r),
              (conj (circGauss g (p.2.2 l).1) * circGauss g (p.2.2 l).2)) *
            (∏ l : Fin r,
              (circGauss g (p.2.1 l).1 * conj (circGauss g (p.2.1 l).2))) =
            (∏ l ∈ (Finset.univ : Finset (Fin m)).erase ⟨r, hr_lt⟩,
              circGauss g (toF p l).2) *
            (∏ l ∈ (Finset.univ : Finset (Fin m)).erase z0,
              conj (circGauss g (toF p l).1)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        have hpos :
            (∏ l : Fin (m - 1 - r), circGauss g (p.2.2 l).2) *
              (∏ l : Fin r, circGauss g (p.2.1 l).1) =
            ∏ l ∈ (Finset.univ : Finset (Fin m)).erase ⟨r, hr_lt⟩,
              circGauss g (toF p l).2 := by
          let e_pos : Sum (Fin (m - 1 - r)) (Fin r) ≃
              {l : Fin m // l ∈ (Finset.univ : Finset (Fin m)).erase ⟨r, hr_lt⟩} :=
            { toFun := fun s ↦ match s with
                | Sum.inl k => ⟨⟨r + 1 + k.val, by omega⟩, by simp [Fin.ext_iff]; omega⟩
                | Sum.inr k => ⟨⟨k.val, by omega⟩, by simp [Fin.ext_iff]; omega⟩
              invFun := fun ⟨l, hl⟩ ↦
                if hlt : l.val < r then Sum.inr ⟨l.val, hlt⟩
                else Sum.inl ⟨l.val - r - 1, by
                  have hne : l.val ≠ r := fun h ↦
                    (Finset.mem_erase.1 hl).1 (Fin.ext h)
                  omega⟩
              left_inv := fun s ↦ by
                cases s with
                | inl k =>
                  have h1 : ¬ r + 1 + k.val < r := by omega
                  simp only [h1, ↓reduceDIte, Sum.inl.injEq, Fin.ext_iff]
                  omega
                | inr k => simp [k.isLt]
              right_inv := fun ⟨l, hl⟩ ↦ by
                have hne : l.val ≠ r := fun h ↦ (Finset.mem_erase.1 hl).1 (Fin.ext h)
                by_cases hlt : l.val < r
                · simp [hlt]
                · simp only [hlt, ↓reduceDIte, Subtype.mk.injEq, Fin.ext_iff]; omega }
          let f_pos : Sum (Fin (m - 1 - r)) (Fin r) → ℂ := fun s ↦
            Sum.elim (fun l : Fin (m - 1 - r) ↦ circGauss g (p.2.2 l).2)
              (fun l : Fin r ↦ circGauss g (p.2.1 l).1) s
          have hsum_pos :
              (∏ l : Fin (m - 1 - r), circGauss g (p.2.2 l).2) *
                (∏ l : Fin r, circGauss g (p.2.1 l).1) = ∏ s, f_pos s :=
            (Fintype.prod_sum_type f_pos).symm
          rw [hsum_pos, ← Finset.prod_coe_sort ((Finset.univ : Finset (Fin m)).erase ⟨r, hr_lt⟩)]
          refine Fintype.prod_equiv e_pos _ _ fun s ↦ ?_
          cases s with
          | inl k =>
            dsimp only [f_pos, Sum.elim_inl, e_pos, Equiv.coe_fn_mk, toF]
            have h1 : ¬ r + 1 + k.val < r := by omega
            have h2 : r + 1 + k.val ≠ r := by omega
            have h3 : r + 1 + k.val - r - 1 = k.val := by omega
            simp [h1, h2, h3]
          | inr k =>
            dsimp only [f_pos, Sum.elim_inr, e_pos, Equiv.coe_fn_mk, toF]
            simp [k.isLt]
        have hconj :
            (∏ l : Fin (m - 1 - r), conj (circGauss g (p.2.2 l).1)) *
              (∏ l : Fin r, conj (circGauss g (p.2.1 l).2)) =
            ∏ l ∈ (Finset.univ : Finset (Fin m)).erase z0,
              conj (circGauss g (toF p l).1) := by
          let e_conj : Sum (Fin (m - 1 - r)) (Fin r) ≃
              {l : Fin m // l ∈ (Finset.univ : Finset (Fin m)).erase z0} :=
            { toFun := fun s ↦ match s with
                | Sum.inl k => ⟨⟨r + 1 + k.val, by omega⟩, by simp [z0, Fin.ext_iff]⟩
                | Sum.inr k => ⟨⟨k.val + 1, by omega⟩, by simp [z0, Fin.ext_iff]⟩
              invFun := fun ⟨l, hl⟩ ↦
                if hle : l.val ≤ r then Sum.inr ⟨l.val - 1, by
                  have hne : l.val ≠ 0 := fun h ↦ (Finset.mem_erase.1 hl).1 (Fin.ext h)
                  omega⟩
                else Sum.inl ⟨l.val - r - 1, by omega⟩
              left_inv := fun s ↦ by
                cases s with
                | inl k =>
                  have h1 : ¬ r + 1 + k.val ≤ r := by omega
                  simp only [h1, ↓reduceDIte, Sum.inl.injEq, Fin.ext_iff]
                  omega
                | inr k =>
                  have h1 : k.val + 1 ≤ r := by omega
                  simp [h1]
              right_inv := fun ⟨l, hl⟩ ↦ by
                have hne : l.val ≠ 0 := fun h ↦ (Finset.mem_erase.1 hl).1 (Fin.ext h)
                by_cases hle : l.val ≤ r
                · simp only [hle, ↓reduceDIte, Subtype.mk.injEq, Fin.ext_iff]; omega
                · simp only [hle, ↓reduceDIte, Subtype.mk.injEq, Fin.ext_iff]; omega }
          let f_conj : Sum (Fin (m - 1 - r)) (Fin r) → ℂ := fun s ↦
            Sum.elim (fun l : Fin (m - 1 - r) ↦ conj (circGauss g (p.2.2 l).1))
              (fun l : Fin r ↦ conj (circGauss g (p.2.1 l).2)) s
          have hsum_conj :
              (∏ l : Fin (m - 1 - r), conj (circGauss g (p.2.2 l).1)) *
                (∏ l : Fin r, conj (circGauss g (p.2.1 l).2)) = ∏ s, f_conj s :=
            (Fintype.prod_sum_type f_conj).symm
          rw [hsum_conj, ← Finset.prod_coe_sort ((Finset.univ : Finset (Fin m)).erase z0)]
          refine Fintype.prod_equiv e_conj _ _ fun s ↦ ?_
          cases s with
          | inl k =>
            dsimp only [f_conj, Sum.elim_inl, e_conj, Equiv.coe_fn_mk, toF]
            have h2 : ¬ r + 1 + k.val ≤ r := by omega
            have h3 : r + 1 + k.val - r - 1 = k.val := by omega
            simp [h2, h3]
          | inr k =>
            dsimp only [f_conj, Sum.elim_inr, e_conj, Equiv.coe_fn_mk, toF]
            have h2 : k.val + 1 ≤ r := by omega
            simp [h2]
        rw [← hpos, ← hconj]; ring
      let eIdx : M_idx ≃ {f : Fin m → ι × ι // (f z0).1 = (f ⟨r, hr_lt⟩).2} :=
        { toFun := fun p ↦ ⟨toF p, by simp [toF, z0]⟩
          invFun := fun ⟨f, _⟩ ↦
            ((f z0).1,
             fun l : Fin r ↦ ((f ⟨l.val, by omega⟩).2, (f ⟨l.val + 1, by omega⟩).1),
             fun l : Fin (m - 1 - r) ↦ f ⟨r + 1 + l.val, by omega⟩)
          left_inv := fun ⟨j, u, v⟩ ↦ by
            refine Prod.ext (by simp [toF, z0]) (Prod.ext ?_ ?_)
            · ext l
              · simp [toF, l.isLt]
              · have h2 : l.val + 1 ≤ r := by omega
                simp [toF, h2]
            · ext l
              · have h2 : ¬ r + 1 + l.val ≤ r := by omega
                have h3 : r + 1 + l.val - r - 1 = l.val := by omega
                simp [toF, h2, h3]
              · have h1 : ¬ r + 1 + l.val < r := by omega
                have h2 : r + 1 + l.val ≠ r := by omega
                have h3 : r + 1 + l.val - r - 1 = l.val := by omega
                simp [toF, h1, h2, h3]
          right_inv := fun ⟨f, hf⟩ ↦ by
            refine Subtype.ext (funext fun l ↦ Prod.ext ?_ ?_)
            · dsimp only [toF]
              by_cases h0 : l.val = 0
              · rw [dite_eq_left h0]
                have hl : z0 = l := Fin.ext h0.symm
                rw [hl]
              · rw [dite_eq_right h0]
                by_cases hle : l.val ≤ r
                · rw [dite_eq_left hle]
                  have hl : (⟨(⟨l.val - 1, by omega⟩ : Fin r).val + 1, by omega⟩ : Fin m) = l := by
                    apply Fin.ext; dsimp; omega
                  rw [hl]
                · rw [dite_eq_right hle]
                  have hl : (⟨r + 1 + (⟨l.val - r - 1, by omega⟩ : Fin (m - 1 - r)).val,
                      by omega⟩ : Fin m) = l := by
                    apply Fin.ext; dsimp; omega
                  rw [hl]
            · dsimp only [toF]
              by_cases hlt : l.val < r
              · rw [dite_eq_left hlt]
              · rw [dite_eq_right hlt]
                by_cases heq : l.val = r
                · rw [dite_eq_left heq, hf]
                  have hl : (⟨r, hr_lt⟩ : Fin m) = l := Fin.ext heq.symm
                  rw [hl]
                · rw [dite_eq_right heq]
                  have hl : (⟨r + 1 + (⟨l.val - r - 1, by omega⟩ : Fin (m - 1 - r)).val,
                      by omega⟩ : Fin m) = l := by
                    apply Fin.ext; dsimp; omega
                  rw [hl] }
      rw [hqr_sum]
      simp_rw [htr_match, hcoef_match]
      rw [← Finset.sum_filter,
        ← Finset.sum_coe_sort (Finset.univ.filter fun f : Fin m → ι × ι ↦
          (f z0).1 = (f ⟨r, hr_lt⟩).2)]
      let eSub : {f : Fin m → ι × ι // (f z0).1 = (f ⟨r, hr_lt⟩).2} ≃
          {f // f ∈ Finset.univ.filter fun f : Fin m → ι × ι ↦ (f z0).1 = (f ⟨r, hr_lt⟩).2} :=
        { toFun := fun ⟨f, h⟩ ↦ ⟨f, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
          invFun := fun ⟨f, h⟩ ↦ ⟨f, (Finset.mem_filter.1 h).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact Fintype.sum_equiv (eIdx.trans eSub) _ _ fun _ ↦ rfl
    have hint_f (f : Fin m → ι × ι) :
        Integrable (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦
          if (f z0).1 = (f ⟨r, hr_lt⟩).2 then
            ((∏ l ∈ (Finset.univ : Finset (Fin m)).erase ⟨r, hr_lt⟩, circGauss g (f l).2) *
              (∏ l ∈ (Finset.univ : Finset (Fin m)).erase z0, conj (circGauss g (f l).1))) *
              (W f).operatorTrace
          else 0) μ := by
      split_ifs
      · have hs := memLp_finset_prod_complex ((Finset.univ : Finset (Fin m)).erase ⟨r, hr_lt⟩)
          (fun l g ↦ circGauss g (f l).2) (fun l _ q hq ↦ memLp_circGauss (f l).2 q hq)
          2 (by simp) (by simp)
        have ht := memLp_finset_prod_complex ((Finset.univ : Finset (Fin m)).erase z0)
          (fun l g ↦ conj (circGauss g (f l).1))
          (fun l _ q hq ↦ Complex.conjCLE.toContinuousLinearMap.comp_memLp'
            (memLp_circGauss (f l).1 q hq))
          2 (by simp) (by simp)
        exact (hs.integrable_mul ht).mul_const _
      · exact integrable_zero _ _ _
    change _ = ∫ g, (qr g).operatorTrace ∂μ
    simp_rw [hqr_exp]
    rw [integral_finsetSum _ fun f _ ↦ hint_f f]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    split_ifs
    · rw [integral_mul_const]
    · simp
  have hint_Am : Integrable (fun g ↦ ((A g) ^ m).operatorTrace) μ := by
    simp_rw [hAm_tr]; exact integrable_finsetSum _ fun f _ ↦ hmono_int f
  have hS_memLp (k : ℕ) :
      Integrable (fun g ↦ ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge (S g)).toReal ^
        (2 * k)) μ := by
    let xS (i : ι) : SchattenEnd ℂ K (2 * m : ℕ) hm2 :=
      ⟨x i, mem_schatten_of_finiteRank (2 * m : ℕ) hm2 (hx i)⟩
    have hf : MemLp (fun g ↦ ∑ i : ι, circGauss g i • xS i) (2 * k : ℕ) μ :=
      memLp_finsetSum Finset.univ fun i _ ↦
        ((ContinuousLinearMap.id ℂ ℂ).smulRight (xS i)).comp_memLp'
          (memLp_circGauss i (2 * k : ℕ) (ENNReal.natCast_ne_top _))
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have h2k0 : 2 * k ≠ 0 := by omega
      refine (hf.integrable_norm_pow h2k0).congr (Eventually.of_forall fun g ↦ ?_)
      dsimp only
      have hsum_clm : (∑ i : ι, circGauss g i • xS i).toContinuousLinearMap = S g := by
        rw [toContinuousLinearMap_finset_sum]
        exact Finset.sum_congr rfl fun i _ ↦ OperatorGauge.Carrier.toContinuousLinearMap_smul _ _
      rw [SchattenSpace.norm_def, hsum_clm]
  have hint_qr (r : ℕ) :
      Integrable (fun g ↦ (((A g) ^ (m - 1 - r)).comp
        (∑ j : ι, ((adjoint (x j)).comp ((B g) ^ r)).comp (x j))).operatorTrace) μ := by
    have hpt (g : EuclideanSpace ℝ (ι × Fin 2)) :
        (((A g) ^ (m - 1 - r)).comp
          (∑ j : ι, ((adjoint (x j)).comp ((B g) ^ r)).comp (x j))).operatorTrace =
        ∑ v : Fin (m - 1 - r) → ι × ι, ∑ j : ι, ∑ u : Fin r → ι × ι,
          ((∏ l : Fin (m - 1 - r), (conj (circGauss g (v l).1) * circGauss g (v l).2)) *
            (∏ l : Fin r, (circGauss g (u l).1 * conj (circGauss g (u l).2)))) *
            (((List.ofFn fun l : Fin (m - 1 - r) ↦
                (adjoint (x (v l).1)).comp (x (v l).2)).prod).comp
              (((adjoint (x j)).comp
                ((List.ofFn fun l : Fin r ↦
                  (x (u l).1).comp (adjoint (x (u l).2))).prod)).comp (x j))).operatorTrace := by
      rw [hA_eq g, hB_eq g, clm_sum_smul_pow, clm_sum_smul_pow]
      have hcomp_exp :
          (∑ v : Fin (m - 1 - r) → ι × ι,
            (∏ l : Fin (m - 1 - r), (conj (circGauss g (v l).1) * circGauss g (v l).2)) •
              (List.ofFn fun l : Fin (m - 1 - r) ↦
                (adjoint (x (v l).1)).comp (x (v l).2)).prod).comp
          (∑ j : ι, ((adjoint (x j)).comp
            (∑ u : Fin r → ι × ι,
              (∏ l : Fin r, (circGauss g (u l).1 * conj (circGauss g (u l).2))) •
                (List.ofFn fun l : Fin r ↦
                  (x (u l).1).comp (adjoint (x (u l).2))).prod)).comp (x j)) =
          ∑ v : Fin (m - 1 - r) → ι × ι, ∑ j : ι, ∑ u : Fin r → ι × ι,
            ((∏ l : Fin (m - 1 - r), (conj (circGauss g (v l).1) * circGauss g (v l).2)) *
              (∏ l : Fin r, (circGauss g (u l).1 * conj (circGauss g (u l).2)))) •
              (((List.ofFn fun l : Fin (m - 1 - r) ↦
                  (adjoint (x (v l).1)).comp (x (v l).2)).prod).comp
                (((adjoint (x j)).comp
                  ((List.ofFn fun l : Fin r ↦
                    (x (u l).1).comp (adjoint (x (u l).2))).prod)).comp (x j))) := by
        rw [clm_sum_comp]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [clm_comp_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [clm_comp_sum, clm_sum_comp, clm_comp_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        ext w; simp only [ContinuousLinearMap.comp_apply, smul_apply,
          map_smul, smul_smul]; congr 1; ring
      rw [hcomp_exp, operatorTrace_finset_sum]
      · refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [operatorTrace_finset_sum]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [operatorTrace_finset_sum]
          · refine Finset.sum_congr rfl fun u _ ↦ ContinuousLinearMap.operatorTrace_smul _ _
          · intro u _
            exact ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
              (Submodule.smul_mem _ _ (hterm_tc r v j u)) _
        · intro j _
          exact ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
            (Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem _ _ (hterm_tc r v j u)) _
      · intro v _
        exact ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
          (Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun u _ ↦
            Submodule.smul_mem _ _ (hterm_tc r v j u)) _
    simp_rw [hpt]
    refine integrable_finsetSum _ fun v _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun u _ ↦ ?_
    have : ENNReal.HolderTriple 4 4 2 := ⟨by
      have h4 : (4 : ℝ≥0∞) = (4 : ℝ≥0) := rfl
      have h2 : (2 : ℝ≥0∞) = (2 : ℝ≥0) := rfl
      rw [h4, h2, ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num),
        ← ENNReal.coe_add]; congr 1; norm_num⟩
    have hv1 := memLp_finset_prod_complex (Finset.univ : Finset (Fin (m - 1 - r)))
      (fun l g ↦ conj (circGauss g (v l).1))
      (fun l _ q hq ↦ Complex.conjCLE.toContinuousLinearMap.comp_memLp'
        (memLp_circGauss (v l).1 q hq)) 4 (by simp) (by simp)
    have hv2 := memLp_finset_prod_complex (Finset.univ : Finset (Fin (m - 1 - r)))
      (fun l g ↦ circGauss g (v l).2) (fun l _ q hq ↦ memLp_circGauss (v l).2 q hq)
      4 (by simp) (by simp)
    have hu1 := memLp_finset_prod_complex (Finset.univ : Finset (Fin r))
      (fun l g ↦ circGauss g (u l).1) (fun l _ q hq ↦ memLp_circGauss (u l).1 q hq)
      4 (by simp) (by simp)
    have hu2 := memLp_finset_prod_complex (Finset.univ : Finset (Fin r))
      (fun l g ↦ conj (circGauss g (u l).2))
      (fun l _ q hq ↦ Complex.conjCLE.toContinuousLinearMap.comp_memLp'
        (memLp_circGauss (u l).2 q hq)) 4 (by simp) (by simp)
    have hprod_v : MemLp (fun g ↦
        ∏ l : Fin (m - 1 - r), (conj (circGauss g (v l).1) * circGauss g (v l).2)) 2 μ :=
      (hv1.mul hv2).ae_eq (Eventually.of_forall fun g ↦ by simp [Finset.prod_mul_distrib])
    have hprod_u : MemLp (fun g ↦
        ∏ l : Fin r, (circGauss g (u l).1 * conj (circGauss g (u l).2))) 2 μ :=
      (hu1.mul hu2).ae_eq (Eventually.of_forall fun g ↦ by simp [Finset.prod_mul_distrib])
    exact (hprod_v.integrable_mul hprod_u).mul_const _
  have hLHS_re :
      ∫ g, ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge (S g)).toReal ^ (2 * m) ∂μ =
        (∫ g, ((A g) ^ m).operatorTrace ∂μ).re := by
    simp_rw [hnorm_pow_eq]
    simpa only [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hint_Am
  rw [hLHS_re, htr_int, Complex.re_sum]
  calc ∑ r ∈ Finset.range m,
          (∫ g, (((A g) ^ (m - 1 - r)).comp
            (∑ j : ι, ((adjoint (x j)).comp ((B g) ^ r)).comp (x j))).operatorTrace ∂μ).re
      = ∑ r ∈ Finset.range m,
          ∫ g, ((((A g) ^ (m - 1 - r)).comp
            (∑ j : ι, ((adjoint (x j)).comp ((B g) ^ r)).comp (x j))).operatorTrace).re ∂μ := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simpa only [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm (hint_qr r)).symm
    _ ≤ ∑ _r ∈ Finset.range m,
          ∫ g, (((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge (S g)).toReal ^
            (2 * (m - 1)) * M ^ 2) ∂μ := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          refine integral_mono (Complex.reCLM.integrable_comp (hint_qr r))
            ((hS_memLp (m - 1)).mul_const (M ^ 2)) fun g ↦ ?_
          have hstep := re_operatorTrace_pow_middle_le x hx (S g) (hS_fin g) m hm r
            (Finset.mem_range.1 hr)
          dsimp only at hstep
          rwa [show 2 * m - 2 = 2 * (m - 1) by omega] at hstep
    _ = (m : ℝ) * M ^ 2 *
          ∫ g, ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge (S g)).toReal ^
            (2 * (m - 1)) ∂μ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, integral_mul_const]; ring

/-- **Sharp even-integer noncommutative Khintchine upper bound:**
for every integer `m ≥ 1` and every finite family `x : ι → SchattenEnd ℂ K (2 * m)`,
`(𝔼 ‖∑ i, γ_i x_i‖_{2m}^{2m})^{1/(2m)} ≤ √m * max ‖colSquare x‖_{2m} ‖rowSquare x‖_{2m}`. -/
public theorem nck_even_upper {ι : Type*} [Fintype ι] (m : ℕ) (hm : 1 ≤ m)
    (x : ι → SchattenEnd ℂ K (2 * m : ℕ) (by exact_mod_cast (by omega : 1 ≤ 2 * m))) :
    let μ := stdGaussian (EuclideanSpace ℝ (ι × Fin 2))
    let hm2 : (1 : ℝ) ≤ (2 * m : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * m)
    (∫ g, ‖∑ i, circGauss g i • x i‖ ^ (2 * m) ∂μ) ^ (1 / ((2 * m : ℕ) : ℝ)) ≤
      √(m : ℝ) *
        max ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge
              (colSquare fun i ↦ (x i).toContinuousLinearMap)).toReal
            ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge
              (rowSquare fun i ↦ (x i).toContinuousLinearMap)).toReal := by
  classical
  intro μ hm2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m)
  have hfin_bound : ∀ y : ι → SchattenEnd ℂ K (2 * m : ℕ) hm2,
      (∀ i, Module.Finite ℂ (LinearMap.range ((y i).toContinuousLinearMap : K →ₗ[ℂ] K))) →
      (∫ g, ‖∑ i, circGauss g i • y i‖ ^ (2 * m) ∂μ) ^ (1 / ((2 * m : ℕ) : ℝ)) ≤
        √(m : ℝ) *
          max ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge
                (colSquare fun i ↦ (y i).toContinuousLinearMap)).toReal
              ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge
                (rowSquare fun i ↦ (y i).toContinuousLinearMap)).toReal := by
    intro y hy
    set My : ℝ := max
      ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge
        (colSquare fun i ↦ (y i).toContinuousLinearMap)).toReal
      ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge
        (rowSquare fun i ↦ (y i).toContinuousLinearMap)).toReal
    have hMy_nn : 0 ≤ My := le_trans ENNReal.toReal_nonneg (le_max_left _ _)
    have hstep := nck_even_moment_step_of_finiteRank m hm hy
    dsimp only at hstep
    have hnorm_eq (g : EuclideanSpace ℝ (ι × Fin 2)) :
        ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge
          (∑ i, circGauss g i • (y i).toContinuousLinearMap)).toReal =
          ‖∑ i, circGauss g i • y i‖ := by
      have hsum_clm :
          (∑ i, circGauss g i • y i).toContinuousLinearMap =
            ∑ i, circGauss g i • (y i).toContinuousLinearMap := by
        rw [toContinuousLinearMap_finset_sum]
        exact Finset.sum_congr rfl fun i _ ↦ OperatorGauge.Carrier.toContinuousLinearMap_smul _ _
      rw [SchattenSpace.norm_def, hsum_clm]
    simp_rw [hnorm_eq] at hstep
    set E2m : ℝ := ∫ g, ‖∑ i, circGauss g i • y i‖ ^ (2 * m) ∂μ
    have hE2m_nn : 0 ≤ E2m := integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _
    rcases eq_or_lt_of_le hE2m_nn with h0 | hE2m_pos
    · rw [← h0, Real.zero_rpow (one_div_pos.2 h2m_pos).ne']
      exact mul_nonneg (Real.sqrt_nonneg _) hMy_nn
    · rcases eq_or_lt_of_le hm with rfl | hm2_lt
      · have hstep1 : E2m ≤ My ^ 2 := by
          have h1 : E2m ≤ (1 : ℝ) * My ^ 2 * 1 := by
            simpa only [E2m, My, μ, Nat.cast_one, Nat.sub_self, mul_zero, pow_zero,
              integral_const, probReal_univ, one_smul] using hstep
          linarith
        have hroot := Real.rpow_le_rpow hE2m_nn hstep1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have hMy_rpow : (My ^ 2) ^ (1 / (2 : ℝ)) = My := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hMy_nn]
          norm_num
        rw [hMy_rpow] at hroot
        simpa [E2m, My] using hroot
      · have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2_lt
          linarith
        have hq_ge1 : (1 : ℝ) ≤ (m : ℝ) / ((m : ℝ) - 1) := by
          rw [le_div_iff₀ hm1_pos]; linarith
        have hf_int : Integrable (fun g ↦ ‖∑ i, circGauss g i • y i‖ ^ (2 * (m - 1))) μ := by
          have hmem : MemLp (fun g ↦ ∑ i, circGauss g i • y i) (2 * (m - 1) : ℕ) μ :=
            memLp_finsetSum Finset.univ fun i _ ↦
              ((ContinuousLinearMap.id ℂ ℂ).smulRight (y i)).comp_memLp'
                (memLp_circGauss i (2 * (m - 1) : ℕ) (ENNReal.natCast_ne_top _))
          exact hmem.integrable_norm_pow (by omega)
        have hexp_id (g : EuclideanSpace ℝ (ι × Fin 2)) :
            (‖∑ i, circGauss g i • y i‖ ^ (2 * (m - 1))) ^ ((m : ℝ) / ((m : ℝ) - 1)) =
              ‖∑ i, circGauss g i • y i‖ ^ (2 * m) := by
          rw [← Real.rpow_natCast ‖∑ i, circGauss g i • y i‖ (2 * (m - 1)),
            ← Real.rpow_natCast ‖∑ i, circGauss g i • y i‖ (2 * m),
            ← Real.rpow_mul (norm_nonneg _)]
          congr 1
          have hcast : ((2 * (m - 1) : ℕ) : ℝ) = 2 * ((m : ℝ) - 1) := by
            rw [Nat.cast_mul, Nat.cast_sub hm]; push_cast; ring
          rw [hcast, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hm1_pos.ne']
        have hf_pow_int : Integrable
            (fun g ↦ (‖∑ i, circGauss g i • y i‖ ^ (2 * (m - 1))) ^
              ((m : ℝ) / ((m : ℝ) - 1))) μ := by
          have hmem : MemLp (fun g ↦ ∑ i, circGauss g i • y i) (2 * m : ℕ) μ :=
            memLp_finsetSum Finset.univ fun i _ ↦
              ((ContinuousLinearMap.id ℂ ℂ).smulRight (y i)).comp_memLp'
                (memLp_circGauss i (2 * m : ℕ) (ENNReal.natCast_ne_top _))
          exact (hmem.integrable_norm_pow (by omega)).congr
            (Eventually.of_forall fun g ↦ (hexp_id g).symm)
        have hjensen := ConvexOn.map_integral_le (convexOn_rpow hq_ge1)
          (Real.continuous_rpow_const (by positivity)).continuousOn
          isClosed_Ici
          (Eventually.of_forall fun g ↦ show (0 : ℝ) ≤ ‖∑ i, circGauss g i • y i‖ ^ (2 * (m - 1))
            from pow_nonneg (norm_nonneg _) _)
          hf_int hf_pow_int
        have hjensen_rhs :
            ∫ g, (‖∑ i, circGauss g i • y i‖ ^ (2 * (m - 1))) ^ ((m : ℝ) / ((m : ℝ) - 1)) ∂μ =
              E2m :=
          integral_congr_ae (Eventually.of_forall hexp_id)
        rw [hjensen_rhs] at hjensen
        set E2m2 : ℝ := ∫ g, ‖∑ i, circGauss g i • y i‖ ^ (2 * (m - 1)) ∂μ
        have hE2m2_nn : 0 ≤ E2m2 := integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _
        have hE2m2_le : E2m2 ≤ E2m ^ (((m : ℝ) - 1) / (m : ℝ)) := by
          have hr := Real.rpow_le_rpow (Real.rpow_nonneg hE2m2_nn _) hjensen
            (div_nonneg hm1_pos.le hm_pos.le)
          rwa [← Real.rpow_mul hE2m2_nn, div_mul_div_cancel₀ hm1_pos.ne',
            div_self hm_pos.ne', Real.rpow_one] at hr
        have hcomb : E2m ≤ (m : ℝ) * My ^ 2 * E2m ^ (((m : ℝ) - 1) / (m : ℝ)) :=
          hstep.trans (mul_le_mul_of_nonneg_left hE2m2_le (by positivity))
        have hE2m_rpow : E2m ^ (1 / (m : ℝ)) ≤ (m : ℝ) * My ^ 2 := by
          have hpos_rpow : 0 < E2m ^ (((m : ℝ) - 1) / (m : ℝ)) := Real.rpow_pos_of_pos hE2m_pos _
          rw [← mul_le_mul_iff_left₀ hpos_rpow, ← Real.rpow_add hE2m_pos]
          have hexp : 1 / (m : ℝ) + ((m : ℝ) - 1) / (m : ℝ) = 1 := by
            rw [← add_div, add_sub_cancel, div_self hm_pos.ne']
          rwa [hexp, Real.rpow_one]
        have hroot := Real.rpow_le_rpow (Real.rpow_nonneg hE2m_nn _) hE2m_rpow
          (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_mul hE2m_nn, Real.mul_rpow hm_pos.le (sq_nonneg _),
          ← Real.sqrt_eq_rpow, ← Real.rpow_natCast My 2, ← Real.rpow_mul hMy_nn] at hroot
        have hexp1 : 1 / (m : ℝ) * (1 / 2) = 1 / ((2 * m : ℕ) : ℝ) := by
          rw [Nat.cast_mul]; push_cast; ring
        have hexp2 : ((2 : ℕ) : ℝ) * (1 / 2) = 1 := by norm_num
        rwa [hexp1, hexp2, Real.rpow_one] at hroot
  set M : ℝ := max
    ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge
      (colSquare fun i ↦ (x i).toContinuousLinearMap)).toReal
    ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge
      (rowSquare fun i ↦ (x i).toContinuousLinearMap)).toReal
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · have hzero : (∫ g, ‖∑ i : ι, circGauss g i • x i‖ ^ (2 * m) ∂μ) = 0 := by
      simp [zero_pow (by omega : 2 * m ≠ 0)]
    rw [hzero, Real.zero_rpow (one_div_pos.2 h2m_pos).ne']
    have : 0 ≤ √(m : ℝ) * M := mul_nonneg (Real.sqrt_nonneg _)
      (le_trans ENNReal.toReal_nonneg (le_max_left _ _))
    linarith
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  set Bsum : ℝ := ∑ i : ι, ‖x i‖
  have hBsum_nn : 0 ≤ Bsum := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set C_k : ℝ := gaussianKahaneConst m
  have hCk_pos : 0 < C_k := gaussianKahaneConst_pos hm
  have hsqrtm_pos : 0 < √(m : ℝ) := Real.sqrt_pos.2 hm_pos
  set η : ℝ := ε / (2 * √(m : ℝ))
  have hη_pos : 0 < η := div_pos hε (by positivity)
  set δ : ℝ := min 1 (min (ε / (2 * C_k * n)) (η ^ 2 / (2 * Bsum + n + 1)))
  have hδ_pos : 0 < δ := lt_min one_pos (lt_min (div_pos hε (by positivity))
    (div_pos (sq_pos_of_pos hη_pos) (by positivity)))
  choose y hy_fin hy_dist using fun i : ι ↦ SchattenSpace.exists_finiteRank_norm_sub_lt (x i) hδ_pos
  have hLHS_diff :
      (∫ g, ‖∑ i, circGauss g i • x i‖ ^ (2 * m) ∂μ) ^ (1 / ((2 * m : ℕ) : ℝ)) ≤
        (∫ g, ‖∑ i, circGauss g i • y i‖ ^ (2 * m) ∂μ) ^ (1 / ((2 * m : ℕ) : ℝ)) +
          (∫ g, ‖∑ i, circGauss g i • (x i - y i)‖ ^ (2 * m) ∂μ) ^
            (1 / ((2 * m : ℕ) : ℝ)) := by
    let fx (g : EuclideanSpace ℝ (ι × Fin 2)) := ∑ i, circGauss g i • x i
    let fy (g : EuclideanSpace ℝ (ι × Fin 2)) := ∑ i, circGauss g i • y i
    let fd (g : EuclideanSpace ℝ (ι × Fin 2)) := ∑ i, circGauss g i • (x i - y i)
    have hfx_eq : fx = fy + fd := by
      ext g; simp only [fx, fy, fd, Pi.add_apply, ← Finset.sum_add_distrib, ← smul_add,
        add_sub_cancel]
    have hmem_fn (z : ι → SchattenEnd ℂ K (2 * m : ℕ) hm2) :
        MemLp (fun g ↦ ∑ i, circGauss g i • z i) (2 * m : ℕ) μ :=
      memLp_finsetSum Finset.univ fun i _ ↦
        ((ContinuousLinearMap.id ℂ ℂ).smulRight (z i)).comp_memLp'
          (memLp_circGauss i (2 * m : ℕ) (ENNReal.natCast_ne_top _))
    have htri := eLpNorm_add_le (f := fy) (g := fd) (p := (2 * m : ℕ)) (μ := μ)
      (by exact_mod_cast (by omega : 1 ≤ 2 * m))
    have heLp_eq (z : ι → SchattenEnd ℂ K (2 * m : ℕ) hm2) :
        (eLpNorm (fun g ↦ ∑ i, circGauss g i • z i) (2 * m : ℕ) μ).toReal =
          (∫ g, ‖∑ i, circGauss g i • z i‖ ^ (2 * m) ∂μ) ^ (1 / ((2 * m : ℕ) : ℝ)) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast (by omega : 2 * m ≠ 0))
        (ENNReal.natCast_ne_top _) (hmem_fn z).aestronglyMeasurable]
      simp only [ENNReal.toReal_natCast, one_div]
      rw [← ENNReal.toReal_rpow]
      congr 1
      rw [← integral_toReal (by
          refine AEMeasurable.pow_const ?_ _
          exact (hmem_fn z).aestronglyMeasurable.eNorm)
        (Eventually.of_forall fun g ↦ ENNReal.rpow_lt_top_of_nonneg (by positivity) eNorm_ne_top)]
      refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
      dsimp only
      rw [← ENNReal.toReal_rpow, toReal_eNorm, Real.rpow_natCast]
    rw [← heLp_eq x, ← heLp_eq y, ← heLp_eq (fun i ↦ x i - y i),
      ← ENNReal.toReal_add (hmem_fn y).eLpNorm_ne_top (hmem_fn (fun i ↦ x i - y i)).eLpNorm_ne_top]
    refine ENNReal.toReal_mono
      (ENNReal.add_ne_top.2 ⟨(hmem_fn y).eLpNorm_ne_top,
        (hmem_fn (fun i ↦ x i - y i)).eLpNorm_ne_top⟩) ?_
    simpa only [fx, fy, fd, hfx_eq] using htri
  have hdiff_small :
      (∫ g, ‖∑ i, circGauss g i • (x i - y i)‖ ^ (2 * m) ∂μ) ^
        (1 / ((2 * m : ℕ) : ℝ)) ≤ ε / 2 := by
    have hkah := (complexGaussian_kahane_even (fun i ↦ x i - y i) (m := m) hm).2
    have hL2_le : complexGaussianSecondMoment (fun i ↦ x i - y i) ≤ ∑ i : ι, ‖x i - y i‖ := by
      let f_i (i : ι) (g : EuclideanSpace ℝ (ι × Fin 2)) : SchattenEnd ℂ K (2 * m : ℕ) hm2 :=
        circGauss g i • (x i - y i)
      have hf_i_mem (i : ι) : MemLp (f_i i) 2 μ :=
        ((ContinuousLinearMap.id ℂ ℂ).smulRight (x i - y i)).comp_memLp'
          (memLp_circGauss i 2 (by simp))
      have htri := eLpNorm_sum_le (s := Finset.univ) (f := f_i) (p := 2) (μ := μ) one_le_two
      have hsum_eq : (eLpNorm (fun g ↦ ∑ i, f_i i g) 2 μ).toReal =
          complexGaussianSecondMoment (fun i ↦ x i - y i) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          (memLp_finsetSum Finset.univ fun i _ ↦ hf_i_mem i).aestronglyMeasurable]
        simp only [ENNReal.toReal_ofNat]
        rw [← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow]
        have hsq' := complexGaussianSecondMoment_sq (fun i ↦ x i - y i)
        simp_rw [← circGauss_def] at hsq'
        rw [← Real.sqrt_sq (complexGaussianSecondMoment_nonneg _), hsq']
        congr 1
        rw [← integral_toReal (by
            refine AEMeasurable.pow_const ?_ _
            exact (memLp_finsetSum Finset.univ fun i _ ↦ hf_i_mem i).aestronglyMeasurable.eNorm)
          (Eventually.of_forall fun g ↦ ENNReal.rpow_lt_top_of_nonneg (by positivity)
            eNorm_ne_top)]
        refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
        dsimp only
        rw [← ENNReal.toReal_rpow, toReal_eNorm, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
      have hterm_eq (i : ι) : (eLpNorm (f_i i) 2 μ).toReal = ‖x i - y i‖ := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          (hf_i_mem i).aestronglyMeasurable]
        simp only [ENNReal.toReal_ofNat]
        rw [← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow]
        have hint_i : (∫⁻ g, ‖f_i i g‖ₑ ^ (2 : ℝ) ∂μ).toReal = ‖x i - y i‖ ^ 2 := by
          rw [← integral_toReal (by
              refine AEMeasurable.pow_const ?_ _
              exact (hf_i_mem i).aestronglyMeasurable.eNorm)
            (Eventually.of_forall fun g ↦ ENNReal.rpow_lt_top_of_nonneg (by positivity)
              eNorm_ne_top)]
          have hpt (g : EuclideanSpace ℝ (ι × Fin 2)) :
              (‖f_i i g‖ₑ ^ (2 : ℝ)).toReal = ‖circGauss g i‖ ^ 2 * ‖x i - y i‖ ^ 2 := by
            rw [← ENNReal.toReal_rpow, toReal_eNorm, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast, norm_smul, mul_pow]
          simp_rw [hpt]
          rw [integral_mul_const]
          have h1 : ∫ g, ‖circGauss g i‖ ^ 2 ∂μ = 1 := by
            have hc := congrArg Complex.re (integral_conj_circGauss_mul i i)
            simp only [↓reduceIte, Complex.one_re] at hc
            have hint_c : Integrable (fun g ↦ conj (circGauss g i) * circGauss g i) μ :=
              (Complex.conjCLE.toContinuousLinearMap.comp_memLp'
                (memLp_circGauss i 2 (by simp))).integrable_mul (memLp_circGauss i 2 (by simp))
            rw [show (∫ g, conj (circGauss g i) * circGauss g i ∂μ).re =
              ∫ g, (conj (circGauss g i) * circGauss g i).re ∂μ from by
                simpa only [Complex.reCLM_apply] using
                  (Complex.reCLM.integral_comp_comm hint_c).symm] at hc
            refine Eq.trans (integral_congr_ae (Eventually.of_forall fun g ↦ ?_)) hc
            dsimp only
            rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
          rw [h1, one_mul]
        rw [hint_i, Real.sqrt_sq (norm_nonneg _)]
      rw [← hsum_eq]
      have hfin : ∑ i : ι, eLpNorm (f_i i) 2 μ ≠ ∞ :=
        (ENNReal.sum_lt_top.2 fun i _ ↦ (hf_i_mem i).eLpNorm_lt_top).ne
      have hfn_sum : (fun g ↦ ∑ i, f_i i g) = ∑ i, f_i i := by ext g; simp
      calc (eLpNorm (fun g ↦ ∑ i, f_i i g) 2 μ).toReal
          ≤ (∑ i : ι, eLpNorm (f_i i) 2 μ).toReal := by
            rw [hfn_sum]; exact ENNReal.toReal_mono hfin htri
        _ = ∑ i : ι, (eLpNorm (f_i i) 2 μ).toReal :=
            ENNReal.toReal_sum fun i _ ↦ (hf_i_mem i).eLpNorm_ne_top
        _ = ∑ i : ι, ‖x i - y i‖ := Finset.sum_congr rfl fun i _ ↦ hterm_eq i
    have hsum_le : ∑ i : ι, ‖x i - y i‖ ≤ n * δ := by
      calc ∑ i : ι, ‖x i - y i‖ ≤ ∑ _i : ι, δ := Finset.sum_le_sum fun i _ ↦ (hy_dist i).le
        _ = n * δ := by simp [n]
    have hkah' : (∫ g, ‖∑ i, circGauss g i • (x i - y i)‖ ^ (2 * m) ∂μ) ^
        (1 / ((2 * m : ℕ) : ℝ)) ≤ C_k * complexGaussianSecondMoment (fun i ↦ x i - y i) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hkah
    calc (∫ g, ‖∑ i, circGauss g i • (x i - y i)‖ ^ (2 * m) ∂μ) ^ (1 / ((2 * m : ℕ) : ℝ))
        ≤ C_k * complexGaussianSecondMoment (fun i ↦ x i - y i) := hkah'
      _ ≤ C_k * (n * δ) := mul_le_mul_of_nonneg_left (hL2_le.trans hsum_le) hCk_pos.le
      _ ≤ C_k * (n * (ε / (2 * C_k * n))) := by
          gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
      _ = ε / 2 := by field_simp [hCk_pos.ne', hn_pos.ne']
  have hsq_pert (u v : ι → SchattenEnd ℂ K (2 * m : ℕ) hm2)
      (huv : ∀ i, ‖v i - u i‖ < δ) (hsum_u : ∑ i, ‖u i‖ = Bsum) :
      ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge
        (colSquare fun i ↦ (v i).toContinuousLinearMap)).toReal ≤
      ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge
        (colSquare fun i ↦ (u i).toContinuousLinearMap)).toReal + η := by
    have h2m_ge2 : (2 : ℝ) ≤ (2 * m : ℕ) := by exact_mod_cast (by omega : 2 ≤ 2 * m)
    have hm1 : (1 : ℝ) ≤ ((2 * m : ℕ) : ℝ) / 2 := by linarith
    have hholder (U V : SchattenEnd ℂ K (2 * m : ℕ) hm2) :
        ((OperatorIdealFamily.schatten ℂ (((2 * m : ℕ) : ℝ) / 2) hm1).gauge
          ((adjoint U.toContinuousLinearMap).comp V.toContinuousLinearMap)).toReal ≤ ‖U‖ * ‖V‖ := by
      have h := OperatorIdealFamily.gauge_schatten_comp_le (𝕜 := ℂ) hm2 hm2 hm1
        (by field_simp [h2m_pos.ne']; ring)
        (adjoint U.toContinuousLinearMap) V.toContinuousLinearMap
      rw [gauge_schatten_adjoint] at h
      have hU := gauge_lt_top_of_isSchatten_even U.mem_finiteSubmodule
      have hV := gauge_lt_top_of_isSchatten_even V.mem_finiteSubmodule
      rw [SchattenSpace.norm_def, SchattenSpace.norm_def, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top hU.ne hV.ne) h
    have hterm_mem (U V : SchattenEnd ℂ K (2 * m : ℕ) hm2) :
        (OperatorIdealFamily.schatten ℂ (((2 * m : ℕ) : ℝ) / 2) hm1).gauge
          ((adjoint U.toContinuousLinearMap).comp V.toContinuousLinearMap) ≠ ∞ :=
      (gauge_lt_top_of_isSchatten_even
        (OperatorIdealFamily.comp_mem_finiteSubmodule_schatten hm2 hm2 hm1
          (by field_simp [h2m_pos.ne']; ring)
          (adjoint_mem_schatten_even U.mem_finiteSubmodule) V.mem_finiteSubmodule)).ne
    have hsum_mem (z : ι → SchattenEnd ℂ K (2 * m : ℕ) hm2) :
        (OperatorIdealFamily.schatten ℂ (((2 * m : ℕ) : ℝ) / 2) hm1).gauge
          (∑ i, (adjoint (z i).toContinuousLinearMap).comp (z i).toContinuousLinearMap) ≠ ∞ := by
      have hm_sub :
          (∑ i, (adjoint (z i).toContinuousLinearMap).comp (z i).toContinuousLinearMap) ∈
          ((OperatorIdealFamily.schatten ℂ (((2 * m : ℕ) : ℝ) / 2) hm1).operatorGauge
            K K).finiteSubmodule :=
        Submodule.sum_mem _ fun i _ ↦
          OperatorIdealFamily.comp_mem_finiteSubmodule_schatten hm2 hm2 hm1
            (by field_simp [h2m_pos.ne']; ring)
            (adjoint_mem_schatten_even (z i).mem_finiteSubmodule) (z i).mem_finiteSubmodule
      exact (gauge_lt_top_of_isSchatten_even hm_sub).ne
    set Cv := ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge
      (colSquare fun i ↦ (v i).toContinuousLinearMap)).toReal
    set Cu := ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge
      (colSquare fun i ↦ (u i).toContinuousLinearMap)).toReal
    have hCu_nn : 0 ≤ Cu := ENNReal.toReal_nonneg
    have hdiff_sq : Cv ^ 2 ≤ Cu ^ 2 + η ^ 2 := by
      rw [show Cv ^ 2 = ((OperatorIdealFamily.schatten ℂ (((2 * m : ℕ) : ℝ) / 2) hm1).gauge
        (∑ i, (adjoint (v i).toContinuousLinearMap).comp (v i).toContinuousLinearMap)).toReal
        from by rw [← ENNReal.toReal_pow, gauge_schatten_colSquare_sq h2m_ge2]]
      rw [show Cu ^ 2 = ((OperatorIdealFamily.schatten ℂ (((2 * m : ℕ) : ℝ) / 2) hm1).gauge
        (∑ i, (adjoint (u i).toContinuousLinearMap).comp (u i).toContinuousLinearMap)).toReal
        from by rw [← ENNReal.toReal_pow, gauge_schatten_colSquare_sq h2m_ge2]]
      have hsplit : (∑ i, (adjoint (v i).toContinuousLinearMap).comp (v i).toContinuousLinearMap) =
          (∑ i, (adjoint (u i).toContinuousLinearMap).comp (u i).toContinuousLinearMap) +
          ∑ i, ((adjoint (v i - u i).toContinuousLinearMap).comp (v i).toContinuousLinearMap +
            (adjoint (u i).toContinuousLinearMap).comp (v i - u i).toContinuousLinearMap) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ext w; simp [OperatorGauge.Carrier.toContinuousLinearMap_sub, map_sub]
      rw [hsplit]
      have hrem_mem :
          (∑ i, ((adjoint (v i - u i).toContinuousLinearMap).comp (v i).toContinuousLinearMap +
            (adjoint (u i).toContinuousLinearMap).comp (v i - u i).toContinuousLinearMap)) ∈
            ((OperatorIdealFamily.schatten ℂ (((2 * m : ℕ) : ℝ) / 2) hm1).operatorGauge
              K K).finiteSubmodule :=
        Submodule.sum_mem _ fun i _ ↦ Submodule.add_mem _
          (OperatorIdealFamily.comp_mem_finiteSubmodule_schatten hm2 hm2 hm1
            (by field_simp [h2m_pos.ne']; ring)
            (adjoint_mem_schatten_even (v i - u i).mem_finiteSubmodule) (v i).mem_finiteSubmodule)
          (OperatorIdealFamily.comp_mem_finiteSubmodule_schatten hm2 hm2 hm1
            (by field_simp [h2m_pos.ne']; ring)
            (adjoint_mem_schatten_even (u i).mem_finiteSubmodule) (v i - u i).mem_finiteSubmodule)
      set S_u : K →L[ℂ] K :=
        ∑ i, (adjoint (u i).toContinuousLinearMap).comp (u i).toContinuousLinearMap
      set S_rem : K →L[ℂ] K :=
        ∑ i, ((adjoint (v i - u i).toContinuousLinearMap).comp (v i).toContinuousLinearMap +
          (adjoint (u i).toContinuousLinearMap).comp (v i - u i).toContinuousLinearMap)
      have htri1 := (OperatorIdealFamily.schatten ℂ (((2 * m : ℕ) : ℝ) / 2) hm1).gauge_add_le
        S_u S_rem
      have hstep1 :
          ((OperatorIdealFamily.schatten ℂ (((2 * m : ℕ) : ℝ) / 2) hm1).gauge
            (S_u + S_rem)).toReal ≤
          ((OperatorIdealFamily.schatten ℂ (((2 * m : ℕ) : ℝ) / 2) hm1).gauge S_u).toReal +
          ((OperatorIdealFamily.schatten ℂ (((2 * m : ℕ) : ℝ) / 2) hm1).gauge S_rem).toReal := by
        rw [← ENNReal.toReal_add (hsum_mem u) (gauge_lt_top_of_isSchatten_even hrem_mem).ne]
        exact ENNReal.toReal_mono
          (ENNReal.add_ne_top.2 ⟨hsum_mem u, (gauge_lt_top_of_isSchatten_even hrem_mem).ne⟩) htri1
      refine hstep1.trans (add_le_add le_rfl ?_)
      let rem (i : ι) : SchattenEnd ℂ K (((2 * m : ℕ) : ℝ) / 2) hm1 :=
        ⟨(adjoint (v i - u i).toContinuousLinearMap).comp (v i).toContinuousLinearMap +
          (adjoint (u i).toContinuousLinearMap).comp (v i - u i).toContinuousLinearMap,
          Submodule.add_mem _
            (OperatorIdealFamily.comp_mem_finiteSubmodule_schatten hm2 hm2 hm1
              (by field_simp [h2m_pos.ne']; ring)
              (adjoint_mem_schatten_even (v i - u i).mem_finiteSubmodule) (v i).mem_finiteSubmodule)
            (OperatorIdealFamily.comp_mem_finiteSubmodule_schatten hm2 hm2 hm1
              (by field_simp [h2m_pos.ne']; ring)
              (adjoint_mem_schatten_even (u i).mem_finiteSubmodule)
              (v i - u i).mem_finiteSubmodule)⟩
      have hrem_norm : ((OperatorIdealFamily.schatten ℂ (((2 * m : ℕ) : ℝ) / 2) hm1).gauge
          (∑ i, ((adjoint (v i - u i).toContinuousLinearMap).comp (v i).toContinuousLinearMap +
            (adjoint (u i).toContinuousLinearMap).comp
              (v i - u i).toContinuousLinearMap))).toReal = ‖∑ i, rem i‖ := by
        rw [SchattenSpace.norm_def, toContinuousLinearMap_finset_sum]
      rw [hrem_norm]
      calc ‖∑ i, rem i‖ ≤ ∑ i, ‖rem i‖ := norm_sum_le _ _
        _ ≤ ∑ i, (2 * ‖u i‖ + 1) * δ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hrem_i : ‖rem i‖ ≤ ‖v i - u i‖ * ‖v i‖ + ‖u i‖ * ‖v i - u i‖ := by
              rw [SchattenSpace.norm_def]
              have ht := (OperatorIdealFamily.schatten ℂ (((2 * m : ℕ) : ℝ) / 2) hm1).gauge_add_le
                ((adjoint (v i - u i).toContinuousLinearMap).comp (v i).toContinuousLinearMap)
                ((adjoint (u i).toContinuousLinearMap).comp (v i - u i).toContinuousLinearMap)
              have hle := ENNReal.toReal_mono
                (ENNReal.add_ne_top.2
                  ⟨hterm_mem (v i - u i) (v i), hterm_mem (u i) (v i - u i)⟩) ht
              rw [ENNReal.toReal_add (hterm_mem (v i - u i) (v i))
                (hterm_mem (u i) (v i - u i))] at hle
              exact hle.trans (add_le_add (hholder _ _) (hholder _ _))
            have hvi : ‖v i‖ ≤ ‖u i‖ + 1 := by
              have := norm_add_le (v i - u i) (u i); rw [sub_add_cancel] at this
              linarith [(huv i).le.trans (min_le_left _ _)]
            nlinarith [(huv i).le, norm_nonneg (v i - u i), norm_nonneg (u i)]
        _ = (2 * Bsum + n) * δ := by
            rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_u]
            simp [n]
        _ ≤ (2 * Bsum + n + 1) * (η ^ 2 / (2 * Bsum + n + 1)) := by
            refine mul_le_mul (by linarith) ((min_le_right _ _).trans (min_le_right _ _))
              hδ_pos.le (by positivity)
        _ = η ^ 2 := mul_div_cancel₀ _ (by positivity)
    nlinarith [sq_nonneg (Cu + η - Cv), mul_nonneg hCu_nn hη_pos.le]
  have hy_dist' (i : ι) : ‖y i - x i‖ < δ := by rw [norm_sub_rev]; exact hy_dist i
  have hcol_y := hsq_pert x y hy_dist' rfl
  have hrow_y :
      ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge
        (rowSquare fun i ↦ (y i).toContinuousLinearMap)).toReal ≤
      ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge
        (rowSquare fun i ↦ (x i).toContinuousLinearMap)).toReal + η := by
    have hadj_dist (i : ι) : ‖(y i).adjoint - (x i).adjoint‖ < δ := by
      have hsub : (y i).adjoint - (x i).adjoint = (y i - x i).adjoint := by
        ext v; simp [SchattenSpace.toContinuousLinearMap_adjoint,
          OperatorGauge.Carrier.toContinuousLinearMap_sub, map_sub]
      rw [hsub, SchattenSpace.norm_adjoint]
      exact hy_dist' i
    have hsum_adj : ∑ i : ι, ‖(x i).adjoint‖ = Bsum :=
      Finset.sum_congr rfl fun i _ ↦ SchattenSpace.norm_adjoint (x i)
    have h := hsq_pert (fun i ↦ (x i).adjoint) (fun i ↦ (y i).adjoint) hadj_dist hsum_adj
    simp_rw [SchattenSpace.toContinuousLinearMap_adjoint, ← rowSquare_eq_colSquare_adjoint] at h
    exact h
  have hMy_le : max
      ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge
        (colSquare fun i ↦ (y i).toContinuousLinearMap)).toReal
      ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge
        (rowSquare fun i ↦ (y i).toContinuousLinearMap)).toReal ≤ M + η :=
    max_le (hcol_y.trans (add_le_add_left (le_max_left _ _) η))
      (hrow_y.trans (add_le_add_left (le_max_right _ _) η))
  calc (∫ g, ‖∑ i, circGauss g i • x i‖ ^ (2 * m) ∂μ) ^ (1 / ((2 * m : ℕ) : ℝ))
      ≤ (∫ g, ‖∑ i, circGauss g i • y i‖ ^ (2 * m) ∂μ) ^ (1 / ((2 * m : ℕ) : ℝ)) +
          (∫ g, ‖∑ i, circGauss g i • (x i - y i)‖ ^ (2 * m) ∂μ) ^
            (1 / ((2 * m : ℕ) : ℝ)) := hLHS_diff
    _ ≤ √(m : ℝ) * (M + η) + ε / 2 :=
        add_le_add ((hfin_bound y hy_fin).trans
          (mul_le_mul_of_nonneg_left hMy_le hsqrtm_pos.le)) hdiff_small
    _ = √(m : ℝ) * M + ε := by
        dsimp only [η]; field_simp [hsqrtm_pos.ne']; ring

end EvenNCK

end TauCeti
