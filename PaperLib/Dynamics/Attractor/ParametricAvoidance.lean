/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Analysis.Calculus.Sard.LowDimension

/-!
# Parametric Avoidance and Krylov Perturbation Lemmas

This file establishes three finite-dimensional genericity and parametric avoidance tools used
in smooth dynamical systems, attractor reconstruction, and genericity arguments for periodic
orbits:

1. **Krylov--Vandermonde cyclic nonresonant perturbation**
   (`Dynamics.exists_cyclic_nonresonant_add_smul`,
   `Dynamics.exists_cyclic_nonresonant_add_smul_Ioo`,
   `Dynamics.exists_cyclic_nonresonant_add_smul_iterate`):
   for every continuous linear endomorphism `A` of a finite-dimensional real normed space `E` and
   every period bound `N`, there exist a perturbation `C : E →L[ℝ] E` and a covector
   `α : E →L[ℝ] ℝ` such that for all but finitely many `t : ℝ`, `A + t • C` is bijective,
   `(A + t • C) ^ k - id` is bijective for all `1 ≤ k ≤ N`, and `α` is cyclic for `A + t • C`.
2. **Orbit Krylov covector density** (`Dynamics.exists_close_injective_orbit_covectors`):
   given an invertible endomorphism `A : E →L[ℝ] E` (with a cyclic covector whenever
   `p < finrank ℝ E`), arbitrarily small perturbations of any `p`-tuple of covectors
   `β₀ : Fin p → (E →L[ℝ] ℝ)` make all `p` shifted `2 * finrank ℝ E + 1`-step orbit-observation
   maps simultaneously injective.
3. **Submersion null-set avoidance** (`Dynamics.addHaar_badParam_eq_zero_of_surjective`,
   `Dynamics.dense_goodParam_of_surjective`, `Dynamics.dense_goodParam_of_surjective_countable`,
   `Dynamics.dense_goodParam_of_surjective_finset`, together with `Fin m → ℝ` and
   `EuclideanSpace ℝ (Fin m)` specializations):
   when `L z : P →L[ℝ] Y` is surjective for all `z` in a compact subset `K ⊆ U` of a
   finite-dimensional space `Z` with `finrank ℝ Z < finrank ℝ Y`, the set of parameters `a : P`
   for which `g z + L z a = 0` has a solution `z ∈ K` has AddHaar measure zero and hence a dense
   complement, and the same holds for countable and finite families.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976.
* T. Sauer, J. A. Yorke, and M. Casdagli, *Embedology*, J. Stat. Phys. 65 (1991), 579--616.
* F. Takens, *Detecting strange attractors in turbulence*, Lecture Notes in Mathematics 898,
  Springer, 1981, pp. 366--381.

All results are proved under standard Lean axioms.
-/

public section

namespace Dynamics

open scoped Matrix Polynomial

/-! ### Auxiliary Polynomial Coefficient and Matrix Helpers -/

private lemma coeff_prod_top {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (deg : ι → ℕ)
    (hdeg : ∀ i ∈ s, ∀ m, deg i < m → (f i).coeff m = 0) :
    (∀ m, ∑ i ∈ s, deg i < m → (∏ i ∈ s, f i).coeff m = 0) ∧
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, deg i) = ∏ i ∈ s, (f i).coeff (deg i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨fun m hm ↦ ?_, by simp⟩
    simp only [Finset.sum_empty] at hm
    simp [Finset.prod_empty, Polynomial.coeff_one, hm.ne']
  | @insert a s ha ih =>
    have hdeg_s : ∀ i ∈ s, ∀ m, deg i < m → (f i).coeff m = 0 :=
      fun i hi ↦ hdeg i (Finset.mem_insert_of_mem hi)
    have hdeg_a : ∀ m, deg a < m → (f a).coeff m = 0 :=
      hdeg a (Finset.mem_insert_self a s)
    obtain ⟨ih_gt, ih_eq⟩ := ih hdeg_s
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    constructor
    · intro m hm
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.mem_antidiagonal] at hx
      by_cases h1 : deg a < x.1
      · simp [hdeg_a x.1 h1]
      · have h2 : ∑ i ∈ s, deg i < x.2 := by omega
        simp [ih_gt x.2 h2]
    · rw [Polynomial.coeff_mul]
      rw [Finset.sum_eq_single (deg a, ∑ i ∈ s, deg i)]
      · rw [ih_eq]
      · intro x hx hne
        rw [Finset.mem_antidiagonal] at hx
        by_cases h1 : deg a < x.1
        · simp [hdeg_a x.1 h1]
        · by_cases h2 : ∑ i ∈ s, deg i < x.2
          · simp [ih_gt x.2 h2]
          · exfalso
            apply hne
            ext <;> omega
      · intro hnotmem
        exfalso
        apply hnotmem
        rw [Finset.mem_antidiagonal]

private lemma coeff_matrix_pow_affine {d : ℕ} (M_A M_C : Matrix (Fin d) (Fin d) ℝ) :
    let P : Matrix (Fin d) (Fin d) ℝ[X] :=
      M_A.map (Polynomial.C : ℝ →+* ℝ[X]) + (Polynomial.X : ℝ[X]) • M_C.map Polynomial.C
    ∀ k : ℕ, ∀ i j : Fin d,
      (∀ m, k < m → ((P ^ k) i j).coeff m = 0) ∧
      ((P ^ k) i j).coeff k = (M_C ^ k) i j := by
  intro P k
  induction k with
  | zero =>
    intro i j
    simp only [pow_zero]
    constructor
    · intro m hm
      by_cases h : i = j
      · subst h
        simp [Matrix.one_apply_eq, Polynomial.coeff_one, hm.ne']
      · simp [Matrix.one_apply_ne h]
    · by_cases h : i = j
      · subst h
        simp [Matrix.one_apply_eq]
      · simp [Matrix.one_apply_ne h]
  | succ k ih =>
    intro i j
    have hP : ∀ r s : Fin d, (∀ m, 1 < m → (P r s).coeff m = 0) ∧ (P r s).coeff 1 = M_C r s := by
      intro r s
      constructor
      · intro m hm
        have hm0 : m ≠ 0 := by omega
        have hm1 : m ≠ 1 := by omega
        simp [P, Matrix.add_apply, Matrix.smul_apply, Polynomial.coeff_C, hm0,
          Polynomial.coeff_X, hm1]
      · simp [P, Matrix.add_apply, Matrix.smul_apply, Polynomial.coeff_C]
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    constructor
    · intro m hm
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.mem_antidiagonal] at hx
      by_cases h1 : k < x.1
      · simp [(ih i r).1 x.1 h1]
      · have h2 : 1 < x.2 := by omega
        simp [(hP r j).1 x.2 h2]
    · rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Polynomial.coeff_mul, Finset.sum_eq_single (k, 1)]
      · rw [(ih i r).2, (hP r j).2]
      · intro x hx hne
        rw [Finset.mem_antidiagonal] at hx
        by_cases h1 : k < x.1
        · simp [(ih i r).1 x.1 h1]
        · by_cases h2 : 1 < x.2
          · simp [(hP r j).1 x.2 h2]
          · exfalso
            apply hne
            ext <;> omega
      · intro hnotmem
        exfalso
        apply hnotmem
        rw [Finset.mem_antidiagonal]

private lemma clm_pow_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (k : ℕ) (v : E) : (T ^ k) v = T^[k] v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, Function.iterate_succ_apply']

private lemma clm_pow_toLinearMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (k : ℕ) : (T ^ k).toLinearMap = T.toLinearMap ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ]
    ext v
    simp [ih]

private lemma bijective_of_toMatrix_det_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (b : Module.Basis (Fin d) ℝ E) (T : E →L[ℝ] E)
    (hdet : (LinearMap.toMatrix b b T.toLinearMap).det ≠ 0) :
    Function.Bijective T := by
  set M := LinearMap.toMatrix b b T.toLinearMap
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  let S : E →ₗ[ℝ] E := (LinearMap.toMatrix b b).symm M⁻¹
  have hST : ∀ v : E, S (T v) = v := by
    intro v
    have hcomp : S.comp T.toLinearMap = LinearMap.id := by
      apply (LinearMap.toMatrix b b).injective
      rw [LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_id]
      simp [S, M, Matrix.nonsing_inv_mul _ hu]
    exact LinearMap.congr_fun hcomp v
  have hTS : ∀ v : E, T (S v) = v := by
    intro v
    have hcomp : T.toLinearMap.comp S = LinearMap.id := by
      apply (LinearMap.toMatrix b b).injective
      rw [LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_id]
      simp [S, M, Matrix.mul_nonsing_inv _ hu]
    exact LinearMap.congr_fun hcomp v
  exact ⟨Function.LeftInverse.injective hST, Function.RightInverse.surjective hTS⟩

/-! ### Section 1: Krylov--Vandermonde Cyclic Nonresonant Perturbation -/

/-- For any continuous linear endomorphism `A` of a finite-dimensional real normed space `E` and
any period bound `N : ℕ`, there exist a perturbation `C : E →L[ℝ] E` and a covector
`α : E →L[ℝ] ℝ` such that for all but finitely many `t : ℝ`:
- `A + t • C` is bijective,
- `(A + t • C) ^ k - id` is bijective for every `1 ≤ k ≤ N`, and
- the Krylov map `v ↦ (j ↦ α (((A + t • C) ^ j.1) v))` is injective. -/
theorem exists_cyclic_nonresonant_add_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A : E →L[ℝ] E) (N : ℕ) :
    ∃ (C : E →L[ℝ] E) (α : E →L[ℝ] ℝ),
      {t : ℝ | ¬ (Function.Bijective (A + t • C) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ N →
          Function.Bijective ((A + t • C) ^ k - ContinuousLinearMap.id ℝ E)) ∧
        Function.Injective (fun v : E ↦ fun j : Fin (Module.finrank ℝ E) ↦
          α (((A + t • C) ^ j.val) v)))}.Finite := by
  classical
  set d : ℕ := Module.finrank ℝ E
  let b : Module.Basis (Fin d) ℝ E := Module.finBasis ℝ E
  let lam : Fin d → ℝ := fun i ↦ (i.val : ℝ) + 2
  let M_A : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix b b A.toLinearMap
  let M_C : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal lam
  let C : E →L[ℝ] E := ((LinearMap.toMatrix b b).symm M_C).toContinuousLinearMap
  let α : E →L[ℝ] ℝ := ∑ i : Fin d, (b.coord i).toContinuousLinearMap
  refine ⟨C, α, ?_⟩
  let P : Matrix (Fin d) (Fin d) ℝ[X] :=
    M_A.map (Polynomial.C : ℝ →+* ℝ[X]) + (Polynomial.X : ℝ[X]) • M_C.map Polynomial.C
  have hMC_det : M_C.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity
  have hP_eval : ∀ t : ℝ,
      P.map (Polynomial.evalRingHom t) = LinearMap.toMatrix b b (A + t • C).toLinearMap := by
    intro t
    ext i j
    simp [P, M_A, C]
    ring
  have hcoeff_zsmul : ∀ (z : ℤ) (p : ℝ[X]) (m : ℕ), (z • p).coeff m = z • p.coeff m := by
    intro z p m
    rw [zsmul_eq_mul, zsmul_eq_mul, ← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul]
  -- 1. Invertibility of A + t • C
  let p₀ : ℝ[X] := P.det
  have hp₀_ne : p₀ ≠ 0 := by
    intro hzero
    have hcoeff : p₀.coeff d = M_C.det := by
      simp only [p₀, Matrix.det_apply, Polynomial.finsetSum_coeff, Units.smul_def, hcoeff_zsmul]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      congr 1
      have htop := coeff_prod_top (Finset.univ : Finset (Fin d)) (fun i ↦ P (σ i) i)
        (fun _ ↦ 1) (fun i _ m hm ↦ by
          have h1 := (coeff_matrix_pow_affine M_A M_C 1 (σ i) i).1 m hm
          rw [pow_one] at h1
          exact h1)
      have hsum : ∑ _i : Fin d, (1 : ℕ) = d := by simp
      have htop2 := htop.2
      rw [hsum] at htop2
      rw [htop2]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have h2 := (coeff_matrix_pow_affine M_A M_C 1 (σ i) i).2
      rw [pow_one, pow_one] at h2
      exact h2
    rw [hzero, Polynomial.coeff_zero] at hcoeff
    exact hMC_det hcoeff.symm
  -- 2. Nonresonance: invertibility of (A + t • C)^k - id for 1 ≤ k ≤ N
  let q : ℕ → ℝ[X] := fun k ↦ (P ^ k - 1).det
  have hq_ne : ∀ k : ℕ, 1 ≤ k → q k ≠ 0 := by
    intro k hk hzero
    have hentry : ∀ i j : Fin d,
        (∀ m, k < m → ((P ^ k - 1) i j).coeff m = 0) ∧
        ((P ^ k - 1) i j).coeff k = (M_C ^ k) i j := by
      intro i j
      have h1 : ∀ m, 0 < m → ((1 : Matrix (Fin d) (Fin d) ℝ[X]) i j).coeff m = 0 := by
        intro m hm
        by_cases h : i = j
        · subst h; simp [Matrix.one_apply_eq, Polynomial.coeff_one, hm.ne']
        · simp [Matrix.one_apply_ne h]
      constructor
      · intro m hm
        rw [Matrix.sub_apply, Polynomial.coeff_sub,
          (coeff_matrix_pow_affine M_A M_C k i j).1 m hm, h1 m (by omega), sub_zero]
      · rw [Matrix.sub_apply, Polynomial.coeff_sub,
          (coeff_matrix_pow_affine M_A M_C k i j).2, h1 k (by omega), sub_zero]
    have hcoeff : (q k).coeff (d * k) = M_C.det ^ k := by
      rw [← Matrix.det_pow]
      simp only [q, Matrix.det_apply, Polynomial.finsetSum_coeff, Units.smul_def, hcoeff_zsmul]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      congr 1
      have htop := coeff_prod_top (Finset.univ : Finset (Fin d))
        (fun i ↦ (P ^ k - 1) (σ i) i) (fun _ ↦ k) (fun i _ m hm ↦ (hentry (σ i) i).1 m hm)
      have hsum : ∑ _i : Fin d, k = d * k := by simp
      have htop2 := htop.2
      rw [hsum] at htop2
      rw [htop2]
      refine Finset.prod_congr rfl fun i _ ↦ (hentry (σ i) i).2
    rw [hzero, Polynomial.coeff_zero] at hcoeff
    exact pow_ne_zero k hMC_det hcoeff.symm
  -- 3. Cyclicity: Krylov determinant
  let K : Matrix (Fin d) (Fin d) ℝ[X] := fun j i ↦ ∑ r : Fin d, (P ^ j.val) r i
  let p_cyc : ℝ[X] := K.det
  have hp_cyc_ne : p_cyc ≠ 0 := by
    intro hzero
    have hK_entry : ∀ j i : Fin d,
        (∀ m, j.val < m → (K j i).coeff m = 0) ∧
        (K j i).coeff j.val = lam i ^ j.val := by
      intro j i
      constructor
      · intro m hm
        simp only [K, Polynomial.finsetSum_coeff]
        exact Finset.sum_eq_zero fun r _ ↦ (coeff_matrix_pow_affine M_A M_C j.val r i).1 m hm
      · simp only [K, Polynomial.finsetSum_coeff]
        trans ∑ r : Fin d, (M_C ^ j.val) r i
        · exact Finset.sum_congr rfl fun r _ ↦ (coeff_matrix_pow_affine M_A M_C j.val r i).2
        · simp [M_C, Matrix.diagonal_pow, Matrix.diagonal_apply]
    set S : ℕ := ∑ i : Fin d, i.val
    have hcoeff : p_cyc.coeff S = (Matrix.vandermonde lam)ᵀ.det := by
      simp only [p_cyc, Matrix.det_apply, Polynomial.finsetSum_coeff, Units.smul_def, hcoeff_zsmul]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      congr 1
      have htop := coeff_prod_top (Finset.univ : Finset (Fin d))
        (fun i ↦ K (σ i) i) (fun i ↦ (σ i).val) (fun i _ m hm ↦ (hK_entry (σ i) i).1 m hm)
      have hsum : ∑ i : Fin d, (σ i).val = S := Equiv.sum_comp σ (fun i : Fin d ↦ i.val)
      have htop2 := htop.2
      rw [hsum] at htop2
      rw [htop2]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [(hK_entry (σ i) i).2]
      rfl
    rw [Matrix.det_transpose] at hcoeff
    have hvand : (Matrix.vandermonde lam).det ≠ 0 := by
      rw [Matrix.det_vandermonde_ne_zero_iff]
      intro i j hij
      apply Fin.ext
      have : (i.val : ℝ) = (j.val : ℝ) := by linarith
      exact Nat.cast_injective this
    rw [hzero, Polynomial.coeff_zero] at hcoeff
    exact hvand hcoeff.symm
  -- Combine finite root sets
  let bad₀ : Set ℝ := {t | p₀.IsRoot t}
  let bad_cyc : Set ℝ := {t | p_cyc.IsRoot t}
  let bad_res : Set ℝ := ⋃ k ∈ Finset.Icc 1 N, {t | (q k).IsRoot t}
  have hfin : (bad₀ ∪ bad_cyc ∪ bad_res).Finite := by
    refine ((Polynomial.finite_setOfPred_isRoot hp₀_ne).union
      (Polynomial.finite_setOfPred_isRoot hp_cyc_ne)).union ?_
    exact (Finset.finite_toSet _).biUnion fun k hk ↦
      Polynomial.finite_setOfPred_isRoot (hq_ne k (Finset.mem_Icc.mp hk).1)
  refine hfin.subset ?_
  intro t ht
  by_contra hnot
  simp only [bad₀, bad_cyc, bad_res, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq,
    Finset.mem_Icc, not_or, not_exists] at hnot
  obtain ⟨⟨ht₀, ht_cyc⟩, ht_res⟩ := hnot
  apply ht
  refine ⟨?_, ?_, ?_⟩
  · apply bijective_of_toMatrix_det_ne_zero b (A + t • C)
    rw [← hP_eval t]
    change ((Polynomial.evalRingHom t).mapMatrix P).det ≠ 0
    rw [← RingHom.map_det (Polynomial.evalRingHom t) P]
    exact ht₀
  · intro k hk1 hkN
    apply bijective_of_toMatrix_det_ne_zero b ((A + t • C) ^ k - ContinuousLinearMap.id ℝ E)
    have hmat : LinearMap.toMatrix b b ((A + t • C) ^ k - ContinuousLinearMap.id ℝ E).toLinearMap =
        (P ^ k - 1).map (Polynomial.evalRingHom t) := by
      rw [ContinuousLinearMap.toLinearMap_sub, map_sub, clm_pow_toLinearMap,
        ← LinearMap.toMatrix_pow, show (ContinuousLinearMap.id ℝ E).toLinearMap = LinearMap.id
          from rfl, LinearMap.toMatrix_id, ← hP_eval t]
      change ((Polynomial.evalRingHom t).mapMatrix P) ^ k - 1 =
        (Polynomial.evalRingHom t).mapMatrix (P ^ k - 1)
      rw [map_sub, map_pow, map_one]
    rw [hmat]
    change ((Polynomial.evalRingHom t).mapMatrix (P ^ k - 1)).det ≠ 0
    rw [← RingHom.map_det (Polynomial.evalRingHom t) (P ^ k - 1)]
    exact ht_res k ⟨hk1, hkN⟩
  · have hK_eval : ∀ j i : Fin d,
        α (((A + t • C) ^ j.val) (b i)) = (K.map (Polynomial.evalRingHom t)) j i := by
      intro j i
      have hpow : LinearMap.toMatrix b b ((A + t • C) ^ j.val).toLinearMap =
          (P ^ j.val).map (Polynomial.evalRingHom t) := by
        rw [clm_pow_toLinearMap, ← LinearMap.toMatrix_pow, ← hP_eval t]
        change ((Polynomial.evalRingHom t).mapMatrix P) ^ j.val =
          (Polynomial.evalRingHom t).mapMatrix (P ^ j.val)
        rw [map_pow]
      have hbi : ((A + t • C) ^ j.val) (b i) =
          ∑ r : Fin d, ((P ^ j.val).map (Polynomial.evalRingHom t)) r i • b r := by
        conv_lhs => rw [← b.sum_repr (((A + t • C) ^ j.val) (b i))]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← hpow, LinearMap.toMatrix_apply]
        rfl
      rw [hbi, map_sum]
      simp only [map_smul, smul_eq_mul]
      have hαb : ∀ r : Fin d, α (b r) = 1 := by
        intro r
        simp [α, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      simp only [hαb, mul_one]
      rw [Matrix.map_apply]
      simp [K, map_sum]
    set Ke := K.map (Polynomial.evalRingHom t)
    have hKe_det : Ke.det ≠ 0 := by
      change ((Polynomial.evalRingHom t).mapMatrix K).det ≠ 0
      rw [← RingHom.map_det (Polynomial.evalRingHom t) K]
      exact ht_cyc
    have hu : IsUnit Ke.det := isUnit_iff_ne_zero.mpr hKe_det
    intro v₁ v₂ hv
    have hdiff : ∀ j : Fin d, α (((A + t • C) ^ j.val) (v₁ - v₂)) = 0 := by
      intro j
      have hhv : α (((A + t • C) ^ j.val) v₁) = α (((A + t • C) ^ j.val) v₂) := congr_fun hv j
      rw [map_sub, map_sub, hhv, sub_self]
    have hmul : Ke *ᵥ ⇑(b.repr (v₁ - v₂)) = 0 := by
      ext j
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
      have hsum : α (((A + t • C) ^ j.val) (v₁ - v₂)) =
          ∑ i : Fin d, Ke j i * b.repr (v₁ - v₂) i := by
        conv_lhs => rw [← b.sum_repr (v₁ - v₂)]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, map_smul, smul_eq_mul, hK_eval j i, mul_comm]
      rw [← hsum, hdiff j]
    have hrepr0 : ⇑(b.repr (v₁ - v₂)) = 0 := by
      calc ⇑(b.repr (v₁ - v₂)) = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ ⇑(b.repr (v₁ - v₂)) := by simp
        _ = (Ke⁻¹ * Ke) *ᵥ ⇑(b.repr (v₁ - v₂)) := by rw [Matrix.nonsing_inv_mul _ hu]
        _ = Ke⁻¹ *ᵥ (Ke *ᵥ ⇑(b.repr (v₁ - v₂))) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hmul, Matrix.mulVec_zero]
    exact sub_eq_zero.mp (b.repr.injective (by ext i; simpa using congr_fun hrepr0 i))

/-- Arbitrarily small positive perturbation form of `exists_cyclic_nonresonant_add_smul`:
there exist `C : E →L[ℝ] E` and `α : E →L[ℝ] ℝ` such that for every `ε > 0`, there is
`t ∈ Set.Ioo (0 : ℝ) ε` with `A + t • C` bijective, `(A + t • C) ^ k - id` bijective for all
`1 ≤ k ≤ N`, and `α` cyclic for `A + t • C`. -/
theorem exists_cyclic_nonresonant_add_smul_Ioo
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A : E →L[ℝ] E) (N : ℕ) :
    ∃ (C : E →L[ℝ] E) (α : E →L[ℝ] ℝ), ∀ ε : ℝ, 0 < ε →
      ∃ t ∈ Set.Ioo (0 : ℝ) ε,
        Function.Bijective (A + t • C) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ N →
          Function.Bijective ((A + t • C) ^ k - ContinuousLinearMap.id ℝ E)) ∧
        Function.Injective (fun v : E ↦ fun j : Fin (Module.finrank ℝ E) ↦
          α (((A + t • C) ^ j.val) v)) := by
  obtain ⟨C, α, hfin⟩ := exists_cyclic_nonresonant_add_smul A N
  refine ⟨C, α, fun ε hε ↦ ?_⟩
  have hinf : (Set.Ioo (0 : ℝ) ε).Infinite := Set.Ioo_infinite hε
  obtain ⟨t, htIoo, htgood⟩ := (hinf.sdiff hfin).nonempty
  refine ⟨t, htIoo, ?_⟩
  by_contra hbad
  exact htgood hbad

/-- Iterate-form corollary of `exists_cyclic_nonresonant_add_smul`, expressing the powers
`(A + t • C) ^ k` directly as function iterates `(A + t • C)^[k]`. -/
theorem exists_cyclic_nonresonant_add_smul_iterate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A : E →L[ℝ] E) (N : ℕ) :
    ∃ (C : E →L[ℝ] E) (α : E →L[ℝ] ℝ),
      {t : ℝ | ¬ (Function.Bijective (A + t • C) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ N →
          Function.Bijective (fun v : E ↦ (A + t • C)^[k] v - v)) ∧
        Function.Injective (fun v : E ↦ fun j : Fin (Module.finrank ℝ E) ↦
          α ((A + t • C)^[j.val] v)))}.Finite := by
  obtain ⟨C, α, hfin⟩ := exists_cyclic_nonresonant_add_smul A N
  refine ⟨C, α, hfin.subset fun t ht hgood ↦ ht ?_⟩
  refine ⟨hgood.1, fun k hk1 hkN ↦ ?_, ?_⟩
  · convert hgood.2.1 k hk1 hkN using 1
    ext v
    simp [clm_pow_apply]
  · convert hgood.2.2 using 1
    ext v j
    simp [clm_pow_apply]

/-! ### Section 2: Orbit Krylov Covector Density -/

private noncomputable def orbitEval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) {p : ℕ} (hp : 1 ≤ p)
    (β : Fin p → (E →L[ℝ] ℝ)) (j : Fin p) :
    E →ₗ[ℝ] (Fin (2 * Module.finrank ℝ E + 1) → ℝ) where
  toFun v k := β ⟨(j.val + k.val) % p, Nat.mod_lt _ (by omega)⟩ ((A ^ ((j.val + k.val) / p)) v)
  map_add' v w := by ext k; simp
  map_smul' c v := by ext k; simp

private lemma exists_single_injective_orbit_covectors
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A : E →L[ℝ] E) (hA : Function.Bijective A) {p : ℕ} (hp : 1 ≤ p)
    (hcyc : p < Module.finrank ℝ E →
      ∃ α : E →L[ℝ] ℝ, Function.Injective (fun v : E ↦ fun m : Fin (Module.finrank ℝ E) ↦
        α ((A ^ m.val) v)))
    (j : Fin p) :
    ∃ β' : Fin p → (E →L[ℝ] ℝ), Function.Injective (orbitEval A hp β' j) := by
  classical
  set d : ℕ := Module.finrank ℝ E
  let eA : E ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hA.1) (LinearMap.range_eq_top.mpr hA.2)
  have heA_inv : ∀ v : E, eA.symm (A v) = v := fun v ↦ eA.symm_apply_apply v
  by_cases hdp : d ≤ p
  · let b : Module.Basis (Fin d) ℝ E := Module.finBasis ℝ E
    let β' : Fin p → (E →L[ℝ] ℝ) := fun r ↦
      let t := (r.val + p - j.val) % p
      if ht : t < d then
        if j.val + t < p then (b.coord ⟨t, ht⟩).toContinuousLinearMap
        else (b.coord ⟨t, ht⟩).toContinuousLinearMap.comp eA.symm.toContinuousLinearMap
      else 0
    refine ⟨β', ?_⟩
    rw [injective_iff_map_eq_zero]
    intro v hv
    apply b.repr.injective
    ext i
    simp only [map_zero, FunLike.coe_zero, Pi.zero_apply]
    have hi_lt : i.val < 2 * d + 1 := by omega
    have hk0 := congr_fun hv ⟨i.val, hi_lt⟩
    simp only [orbitEval, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hk0
    have hr_t : ((j.val + i.val) % p + p - j.val) % p = i.val := by
      by_cases hlt : j.val + i.val < p
      · have hmod : (j.val + i.val) % p = j.val + i.val := Nat.mod_eq_of_lt hlt
        rw [hmod]
        have : j.val + i.val + p - j.val = i.val + p := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have hge : p ≤ j.val + i.val := by omega
        have hmod : (j.val + i.val) % p = j.val + i.val - p := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have : j.val + i.val - p + p - j.val = i.val := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
    have hβ_eval : β' ⟨(j.val + i.val) % p, Nat.mod_lt _ (by omega)⟩
        ((A ^ ((j.val + i.val) / p)) v) = b.repr v i := by
      simp only [β', hr_t, i.isLt, ↓reduceDIte]
      split_ifs with hlt
      · have hdiv : (j.val + i.val) / p = 0 := Nat.div_eq_of_lt hlt
        simp [hdiv, Module.Basis.coord_apply]
      · have hge : p ≤ j.val + i.val := by omega
        have hdiv : (j.val + i.val) / p = 1 := by
          rw [Nat.div_eq_sub_div (by omega) hge, Nat.div_eq_of_lt (by omega)]
        simp [hdiv, heA_inv, Module.Basis.coord_apply]
    rw [← hβ_eval, hk0]
  · have hp_lt : p < d := by omega
    obtain ⟨α, hα⟩ := hcyc hp_lt
    set s : ℕ := (d + p - 1) / p
    have hs_pos : 0 < s := Nat.div_pos (by omega) (by omega)
    have hps_ge : d ≤ p * s := by
      have hlt : d + p - 1 < s * p + p := Nat.lt_div_mul_add (a := d + p - 1) (b := p) (by omega)
      have hcomm : s * p = p * s := mul_comm s p
      omega
    have hps_le : p * s ≤ d + p - 1 := by
      rw [mul_comm]
      exact Nat.div_mul_le_self (d + p - 1) p
    let β' : Fin p → (E →L[ℝ] ℝ) := fun r ↦
      let t := (r.val + p - j.val) % p
      if j.val + t < p then α.comp (A ^ (t * s))
      else α.comp ((A ^ (t * s)).comp eA.symm.toContinuousLinearMap)
    refine ⟨β', ?_⟩
    rw [injective_iff_map_eq_zero]
    intro v hv
    apply hα
    ext m
    simp only [map_zero]
    have hm_lt : m.val < p * s := lt_of_lt_of_le m.isLt hps_ge
    set t : ℕ := m.val / s
    set q : ℕ := m.val % s
    have ht_lt : t < p := (Nat.div_lt_iff_lt_mul hs_pos).mpr (by linarith)
    have hq_lt : q < s := Nat.mod_lt _ hs_pos
    have hmq : t * s + q = m.val := by
      simpa [t, q, mul_comm] using Nat.div_add_mod m.val s
    set k : ℕ := q * p + t
    have hk_lt : k < 2 * d + 1 := by
      have h1 : q * p + t < s * p := by nlinarith
      have h2 : s * p = p * s := mul_comm s p
      omega
    have hk0 := congr_fun hv ⟨k, hk_lt⟩
    simp only [orbitEval, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hk0
    have hmod_eq : (j.val + k) % p = (j.val + t) % p := by
      have : j.val + k = j.val + t + q * p := by omega
      rw [this, Nat.add_mul_mod_self_right]
    have hr_t : ((j.val + k) % p + p - j.val) % p = t := by
      rw [hmod_eq]
      by_cases hlt : j.val + t < p
      · have hmod : (j.val + t) % p = j.val + t := Nat.mod_eq_of_lt hlt
        rw [hmod]
        have : j.val + t + p - j.val = t + p := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ht_lt]
      · have hge : p ≤ j.val + t := by omega
        have hmod : (j.val + t) % p = j.val + t - p := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have : j.val + t - p + p - j.val = t := by omega
        rw [this, Nat.mod_eq_of_lt ht_lt]
    have hβ_eval : β' ⟨(j.val + k) % p, Nat.mod_lt _ (by omega)⟩
        ((A ^ ((j.val + k) / p)) v) = α ((A ^ m.val) v) := by
      simp only [β', hr_t]
      split_ifs with hlt
      · have hdiv : (j.val + k) / p = q := by
          have : j.val + k = (j.val + t) + p * q := by ring
          rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hlt, zero_add]
        rw [hdiv, ContinuousLinearMap.comp_apply, ← mul_apply_eq_comp, ← pow_add, hmq]
      · have hdiv : (j.val + k) / p = q + 1 := by
          have hqp : q * p = p * q := mul_comm q p
          have hpq : p * (q + 1) = p * q + p := by ring
          have h1 : j.val + k = (j.val + t - p) + p * (q + 1) := by omega
          have h2 : j.val + t - p < p := by omega
          rw [h1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h2, zero_add]
        rw [hdiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, pow_succ', mul_apply_eq_comp, heA_inv,
          ← mul_apply_eq_comp, ← pow_add, hmq]
    rw [← hβ_eval, hk0]

private lemma exists_row_selection_det_ne_zero
    {d m : ℕ} (M : Matrix (Fin m) (Fin d) ℝ)
    (hinj : Function.Injective (fun x : Fin d → ℝ ↦ M *ᵥ x)) :
    ∃ S : Fin d → Fin m, (Matrix.of (fun r c : Fin d ↦ M (S r) c)).det ≠ 0 := by
  classical
  have hspan : Submodule.span ℝ (Set.range (fun k : Fin m ↦ M k)) = ⊤ := by
    by_contra hne
    set W : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ (Set.range (fun k : Fin m ↦ M k))
    have hnt : Nontrivial ((Fin d → ℝ) ⧸ W) := Submodule.Quotient.nontrivial_iff.mpr hne
    obtain ⟨q, hq⟩ := exists_ne (0 : (Fin d → ℝ) ⧸ W)
    let bQ := Module.Basis.ofVectorSpace ℝ ((Fin d → ℝ) ⧸ W)
    have hrepr_ne : bQ.repr q ≠ 0 := fun h0 ↦ hq (bQ.repr.injective (by simpa using h0))
    obtain ⟨idx, hidx⟩ : ∃ idx, bQ.repr q idx ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hrepr_ne (Finsupp.ext hall)
    let ψ : ((Fin d → ℝ) ⧸ W) →ₗ[ℝ] ℝ := bQ.coord idx
    have hψ : ψ q ≠ 0 := hidx
    let φ : (Fin d → ℝ) →ₗ[ℝ] ℝ := ψ.comp W.mkQ
    let x : Fin d → ℝ := fun i ↦ φ (Pi.single i 1)
    have hx_ne : x ≠ 0 := by
      intro hx0
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective W q
      apply hψ
      change φ y = 0
      have hy : y = ∑ i : Fin d, y i • Pi.single i (1 : ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hy, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      have hxi : φ (Pi.single i 1) = 0 := congr_fun hx0 i
      simp [hxi]
    have hMx : M *ᵥ x = 0 := by
      ext k
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
      have hMk_mem : M k ∈ W := Submodule.subset_span ⟨k, rfl⟩
      have hφMk : φ (M k) = 0 := by
        change ψ (W.mkQ (M k)) = 0
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hMk_mem, map_zero]
      have hMk : M k = ∑ i : Fin d, M k i • Pi.single i (1 : ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hMk, map_sum] at hφMk
      simpa [x, map_smul, smul_eq_mul] using hφMk
    exact hx_ne (hinj (by dsimp only; rw [hMx, Matrix.mulVec_zero]))
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent ℝ (Set.range (fun k : Fin m ↦ M k))
  rw [hspan] at hs_span
  have hs_fin : s.Finite := (Set.finite_range _).subset hs_sub
  let _ : Fintype s := hs_fin.fintype
  let bs : Module.Basis s ℝ (Fin d → ℝ) :=
    Module.Basis.mk hs_li (by rw [Subtype.range_coe_subtype]; exact le_of_eq hs_span.symm)
  have hcard : Fintype.card s = d := by
    have h1 := Module.finrank_eq_card_basis bs
    rw [Module.finrank_fin_fun ℝ] at h1
    exact h1.symm
  let e : Fin d ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  have hex : ∀ r : Fin d, ∃ k : Fin m, M k = (e r).val := fun r ↦ hs_sub (e r).property
  choose S hS using hex
  refine ⟨S, ?_⟩
  let A : Matrix (Fin d) (Fin d) ℝ := Matrix.of (fun r c ↦ M (S r) c)
  intro hdet0
  have hA_rows_li : LinearIndependent ℝ (fun r : Fin d ↦ A r) := by
    have hcomp : (fun r : Fin d ↦ A r) = ((↑) : s → (Fin d → ℝ)) ∘ e := by
      ext r c
      exact congr_fun (hS r) c
    rw [hcomp]
    exact hs_li.comp e e.injective
  have hdetT : Aᵀ.det = 0 := by rw [Matrix.det_transpose, hdet0]
  obtain ⟨w, hw_ne, hw_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  have hsum0 : ∑ r : Fin d, w r • A r = 0 := by
    ext c
    have := congr_fun hw_mul c
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply, mul_comm] using this
  have hw0 : ∀ r : Fin d, w r = 0 := fun r ↦
    (Fintype.linearIndependent_iff.mp hA_rows_li) w hsum0 r
  exact hw_ne (funext hw0)

/-- **Orbit Krylov covector density**: given an invertible endomorphism `A : E →L[ℝ] E` of a
finite-dimensional real normed space `E`, an orbit period `p ≥ 1`, and a cyclic covector for `A`
whenever `p < Module.finrank ℝ E`, every `p`-tuple of covectors `β₀ : Fin p → (E →L[ℝ] ℝ)` can
be perturbed by less than any `ε > 0` to a tuple `β` whose shifted `2 * finrank ℝ E + 1`-step
orbit-observation maps are simultaneously injective for all shifts `j : Fin p`. -/
theorem exists_close_injective_orbit_covectors
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A : E →L[ℝ] E) (hA : Function.Bijective A)
    {p : ℕ} (hp : 1 ≤ p)
    (hcyc : p < Module.finrank ℝ E →
      ∃ α : E →L[ℝ] ℝ, Function.Injective (fun v : E ↦ fun m : Fin (Module.finrank ℝ E) ↦
        α ((A ^ m.val) v)))
    (β₀ : Fin p → (E →L[ℝ] ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ β : Fin p → (E →L[ℝ] ℝ),
      (∀ r : Fin p, ‖β r - β₀ r‖ < ε) ∧
      ∀ j : Fin p, Function.Injective (fun v : E ↦ fun k : Fin (2 * Module.finrank ℝ E + 1) ↦
        β ⟨(j.val + k.val) % p, Nat.mod_lt _ (by omega)⟩ ((A ^ ((j.val + k.val) / p)) v)) := by
  classical
  set d : ℕ := Module.finrank ℝ E
  let b : Module.Basis (Fin d) ℝ E := Module.finBasis ℝ E
  -- Step 1: For each shift j, pick a witness β' j and a nonsingular d × d row selection S j.
  have hsingle : ∀ j : Fin p, ∃ β' : Fin p → (E →L[ℝ] ℝ),
      ∃ S : Fin d → Fin (2 * d + 1),
        (Matrix.of (fun r c : Fin d ↦ orbitEval A hp β' j (b c) (S r))).det ≠ 0 := by
    intro j
    obtain ⟨β', hβ'⟩ := exists_single_injective_orbit_covectors A hA hp hcyc j
    let M : Matrix (Fin (2 * d + 1)) (Fin d) ℝ := fun k c ↦ orbitEval A hp β' j (b c) k
    have hM_inj : Function.Injective (fun x : Fin d → ℝ ↦ M *ᵥ x) := by
      intro x₁ x₂ hx
      have hv : orbitEval A hp β' j (∑ c : Fin d, x₁ c • b c) =
          orbitEval A hp β' j (∑ c : Fin d, x₂ c • b c) := by
        ext k
        have hk := congr_fun hx k
        simpa [M, Matrix.mulVec, dotProduct, map_sum, map_smul, Finset.sum_apply, mul_comm] using hk
      have heq := hβ' hv
      ext c
      have := congr_arg (fun v ↦ b.repr v c) heq
      simpa [map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply] using this
    obtain ⟨S, hS⟩ := exists_row_selection_det_ne_zero M hM_inj
    exact ⟨β', S, hS⟩
  choose β' S hS using hsingle
  -- Step 2: Define determinant functions P j β and prove continuity + polynomiality along lines.
  let mat : Fin p → (Fin p → (E →L[ℝ] ℝ)) → Matrix (Fin d) (Fin d) ℝ :=
    fun j β ↦ Matrix.of (fun r c : Fin d ↦ orbitEval A hp β j (b c) (S j r))
  let P : Fin p → (Fin p → (E →L[ℝ] ℝ)) → ℝ := fun j β ↦ (mat j β).det
  have hP_cont : ∀ j : Fin p, Continuous (P j) := by
    intro j
    have hentry : ∀ r c : Fin d, Continuous (fun β : Fin p → (E →L[ℝ] ℝ) ↦ mat j β r c) := by
      intro r c
      have hidx : (j.val + (S j r).val) % p < p := Nat.mod_lt _ (by omega)
      exact (ContinuousLinearMap.apply ℝ ℝ
        ((A ^ ((j.val + (S j r).val) / p)) (b c))).continuous.comp
        (continuous_apply (⟨(j.val + (S j r).val) % p, hidx⟩ : Fin p))
    simp only [P, Matrix.det_apply]
    have hsum_cont : ∀ (t : Finset (Equiv.Perm (Fin d))),
        Continuous (fun β : Fin p → (E →L[ℝ] ℝ) ↦
          ∑ σ ∈ t, Equiv.Perm.sign σ • ∏ i : Fin d, mat j β (σ i) i) := by
      intro t
      induction t using Finset.induction with
      | empty =>
        simp only [Finset.sum_empty]
        exact continuous_const
      | @insert σ t hσ ih =>
        have hprod : ∀ (u : Finset (Fin d)),
            Continuous (fun β : Fin p → (E →L[ℝ] ℝ) ↦ ∏ i ∈ u, mat j β (σ i) i) := by
          intro u
          induction u using Finset.induction with
          | empty =>
            simp only [Finset.prod_empty]
            exact continuous_const
          | @insert i u hi ihu =>
            simp only [Finset.prod_insert hi]
            exact (hentry (σ i) i).mul ihu
        have hterm : Continuous (fun β : Fin p → (E →L[ℝ] ℝ) ↦
            Equiv.Perm.sign σ • ∏ i : Fin d, mat j β (σ i) i) := by
          simp only [Units.smul_def, zsmul_eq_mul]
          exact continuous_const.mul (hprod Finset.univ)
        simp only [Finset.sum_insert hσ]
        exact hterm.add ih
    exact hsum_cont Finset.univ
  have hP_line : ∀ (j : Fin p) (β₁ β₂ : Fin p → (E →L[ℝ] ℝ)),
      ∃ poly : ℝ[X], ∀ t : ℝ, poly.eval t = P j (β₁ + t • (β₂ - β₁)) := by
    intro j β₁ β₂
    let Mpoly : Matrix (Fin d) (Fin d) ℝ[X] :=
      (mat j β₁).map (Polynomial.C : ℝ →+* ℝ[X]) +
        (Polynomial.X : ℝ[X]) • (mat j β₂ - mat j β₁).map Polynomial.C
    refine ⟨Mpoly.det, fun t ↦ ?_⟩
    change Polynomial.evalRingHom t Mpoly.det = (mat j (β₁ + t • (β₂ - β₁))).det
    rw [RingHom.map_det (Polynomial.evalRingHom t) Mpoly]
    congr 1
    ext r c
    simp [Mpoly, mat, orbitEval, RingHom.mapMatrix_apply]
  -- Step 3: Induct on m ≤ p to avoid P 0, ..., P (m - 1) simultaneously.
  have hind : ∀ m : ℕ, m ≤ p → ∀ (γ₀ : Fin p → (E →L[ℝ] ℝ)) (δ : ℝ), 0 < δ →
      ∃ γ : Fin p → (E →L[ℝ] ℝ),
        (∀ r : Fin p, ‖γ r - γ₀ r‖ < δ) ∧
        (∀ j : Fin p, j.val < m → P j γ ≠ 0) := by
    intro m
    induction m with
    | zero =>
      intro _ γ₀ δ hδ
      exact ⟨γ₀, fun r ↦ by simpa using hδ, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm γ₀ δ hδ
      obtain ⟨γ₁, hγ₁_dist, hγ₁_ne⟩ := ih (by omega) γ₀ (δ / 2) (by linarith)
      let j₀ : Fin p := ⟨m, by omega⟩
      let line : ℝ → (Fin p → (E →L[ℝ] ℝ)) := fun t ↦ γ₁ + t • (β' j₀ - γ₁)
      have hline_cont : Continuous line :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hline_zero : line 0 = γ₁ := by simp [line]
      have hline_one : line 1 = β' j₀ := by simp [line]
      -- Find a neighborhood of 0 where all previous P j stay nonzero and norm stays < δ/2.
      have hopen_prev : ∀ j : Fin p, j.val < m →
          ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, |t| < η → P j (line t) ≠ 0 := by
        intro j hj
        have hcont : Continuous (fun t ↦ P j (line t)) := (hP_cont j).comp hline_cont
        have hne0 : P j (line 0) ≠ 0 := by rw [hline_zero]; exact hγ₁_ne j hj
        have hnhds : {t : ℝ | P j (line t) ≠ 0} ∈ nhds (0 : ℝ) :=
          (isOpen_ne.preimage hcont).mem_nhds hne0
        rw [Metric.mem_nhds_iff] at hnhds
        obtain ⟨η, hη, hsub⟩ := hnhds
        exact ⟨η, hη, fun t ht ↦ hsub (by simpa [Real.dist_eq] using ht)⟩
      let Mnorm : ℝ := 1 + ∑ r : Fin p, ‖β' j₀ r - γ₁ r‖
      have hMnorm_pos : 0 < Mnorm := by
        have hnn : 0 ≤ ∑ r : Fin p, ‖β' j₀ r - γ₁ r‖ :=
          Finset.sum_nonneg fun r _ ↦ norm_nonneg _
        linarith
      have hopen_all : ∃ η : ℝ, 0 < η ∧
          (∀ t : ℝ, |t| < η → ∀ r : Fin p, ‖line t r - γ₁ r‖ < δ / 2) ∧
          (∀ t : ℝ, |t| < η → ∀ j : Fin p, j.val < m → P j (line t) ≠ 0) := by
        let Sprev : Finset (Fin p) := Finset.univ.filter (fun j : Fin p ↦ j.val < m)
        have hex_η : ∀ j ∈ Sprev, ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, |t| < η → P j (line t) ≠ 0 :=
          fun j hj ↦ hopen_prev j (Finset.mem_filter.mp hj).2
        choose ηf hηf_pos hηf_ne using hex_η
        let η_vals : Finset ℝ :=
          insert (δ / (2 * Mnorm)) (Sprev.attach.image fun j ↦ ηf j.val j.property)
        have hη_ne : η_vals.Nonempty := Finset.insert_nonempty _ _
        set η := η_vals.min' hη_ne
        have hη_pos : 0 < η := by
          rw [Finset.lt_min'_iff]
          intro x hx
          simp only [η_vals, Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and,
            Subtype.exists] at hx
          rcases hx with rfl | ⟨j, hj, rfl⟩
          · positivity
          · exact hηf_pos j hj
        refine ⟨η, hη_pos, ?_, ?_⟩
        · intro t ht r
          have hη_le : η ≤ δ / (2 * Mnorm) := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
          have hdiff : line t r - γ₁ r = t • (β' j₀ r - γ₁ r) := by
            simp [line]
          rw [hdiff, norm_smul, Real.norm_eq_abs]
          have hle_sum : ‖β' j₀ r - γ₁ r‖ < Mnorm := by
            have h1 : ‖β' j₀ r - γ₁ r‖ ≤ ∑ s : Fin p, ‖β' j₀ s - γ₁ s‖ :=
              Finset.single_le_sum (f := fun s : Fin p ↦ ‖β' j₀ s - γ₁ s‖)
                (fun s _ ↦ norm_nonneg _) (Finset.mem_univ r)
            linarith
          have ht_lt : |t| < δ / (2 * Mnorm) := lt_of_lt_of_le ht hη_le
          calc |t| * ‖β' j₀ r - γ₁ r‖ ≤ |t| * Mnorm :=
                mul_le_mul_of_nonneg_left (le_of_lt hle_sum) (abs_nonneg t)
            _ < (δ / (2 * Mnorm)) * Mnorm :=
                mul_lt_mul_of_pos_right ht_lt hMnorm_pos
            _ = δ / 2 := by field_simp
        · intro t ht j hj
          have hjS : j ∈ Sprev := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
          have hη_le : η ≤ ηf j hjS := Finset.min'_le _ _
            (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨j, hjS⟩, Finset.mem_attach _ _, rfl⟩))
          exact hηf_ne j hjS t (lt_of_lt_of_le ht hη_le)
      obtain ⟨η, hη_pos, hη_norm, hη_prev⟩ := hopen_all
      obtain ⟨poly, hpoly⟩ := hP_line j₀ γ₁ (β' j₀)
      have hpoly_ne : poly ≠ 0 := by
        intro h0
        have h1 : poly.eval 1 = P j₀ (line 1) := hpoly 1
        rw [h0, Polynomial.eval_zero, hline_one] at h1
        exact hS j₀ h1.symm
      have hfin_roots : {t : ℝ | poly.IsRoot t}.Finite :=
        Polynomial.finite_setOfPred_isRoot hpoly_ne
      obtain ⟨t, htIoo, ht_nroot⟩ := ((Set.Ioo_infinite hη_pos).sdiff hfin_roots).nonempty
      have ht_abs : |t| < η := by
        rw [abs_of_pos htIoo.1]
        exact htIoo.2
      refine ⟨line t, ?_, ?_⟩
      · intro r
        calc ‖line t r - γ₀ r‖ = ‖(line t r - γ₁ r) + (γ₁ r - γ₀ r)‖ := by abel_nf
          _ ≤ ‖line t r - γ₁ r‖ + ‖γ₁ r - γ₀ r‖ := norm_add_le _ _
          _ < δ / 2 + δ / 2 := add_lt_add (hη_norm t ht_abs r) (hγ₁_dist r)
          _ = δ := add_halves δ
      · intro j hj
        by_cases hjm : j.val < m
        · exact hη_prev t ht_abs j hjm
        · have hj_eq : j = j₀ := Fin.ext (by change j.val = m; omega)
          rw [hj_eq, ← hpoly t]
          exact ht_nroot
  obtain ⟨β, hβ_dist, hβ_ne⟩ := hind p le_rfl β₀ ε hε
  refine ⟨β, hβ_dist, fun j ↦ ?_⟩
  have hdet : (mat j β).det ≠ 0 := hβ_ne j j.isLt
  have hu : IsUnit (mat j β).det := isUnit_iff_ne_zero.mpr hdet
  intro v₁ v₂ hv
  have hdiff : ∀ k : Fin (2 * d + 1), orbitEval A hp β j (v₁ - v₂) k = 0 := by
    intro k
    rw [map_sub, Pi.sub_apply]
    exact sub_eq_zero.mpr (congr_fun hv k)
  have hmul : (mat j β) *ᵥ ⇑(b.repr (v₁ - v₂)) = 0 := by
    ext r
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hsum : orbitEval A hp β j (v₁ - v₂) (S j r) =
        ∑ c : Fin d, mat j β r c * b.repr (v₁ - v₂) c := by
      conv_lhs => rw [← b.sum_repr (v₁ - v₂)]
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      rfl
    rw [← hsum, hdiff (S j r)]
  have hrepr0 : ⇑(b.repr (v₁ - v₂)) = 0 := by
    calc ⇑(b.repr (v₁ - v₂)) = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ ⇑(b.repr (v₁ - v₂)) := by simp
      _ = ((mat j β)⁻¹ * (mat j β)) *ᵥ ⇑(b.repr (v₁ - v₂)) := by rw [Matrix.nonsing_inv_mul _ hu]
      _ = (mat j β)⁻¹ *ᵥ ((mat j β) *ᵥ ⇑(b.repr (v₁ - v₂))) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  exact sub_eq_zero.mp (b.repr.injective (by ext i; simpa using congr_fun hrepr0 i))

/-! ### Section 3: Euclidean Submersion-Null-Set Avoidance -/

private lemma dense_compl_of_measure_zero
    {P : Type*} [TopologicalSpace P] [MeasurableSpace P]
    (μ : MeasureTheory.Measure P) [μ.IsOpenPosMeasure]
    {s : Set P} (hs : μ s = 0) : Dense sᶜ := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hsub : U ⊆ s := by
    intro x hx
    by_contra hxs
    have : x ∈ U ∩ sᶜ := ⟨hx, hxs⟩
    rw [hemp] at this
    exact this
  have hU0 : μ U = 0 := MeasureTheory.measure_mono_null hsub hs
  exact (hU.measure_ne_zero μ hUne) hU0

/-- **Submersion null-set avoidance lemma**: let `Z`, `P`, and `Y` be finite-dimensional real normed
spaces with `Module.finrank ℝ Z < Module.finrank ℝ Y`, let `μ` be an AddHaar measure on `P`, let
`K ⊆ U` be a compact subset of an open set `U ⊆ Z`, and let `g : Z → Y` and `L : Z → (P →L[ℝ] Y)`
be differentiable on `U`. If `L z` is surjective for every `z ∈ K`, then the set of parameters
`a : P` for which `g z + L z a = 0` has a solution `z ∈ K` has `μ`-measure zero. -/
theorem addHaar_badParam_eq_zero_of_surjective
    {Z P Y : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (μ : MeasureTheory.Measure P) [μ.IsAddHaarMeasure]
    (hdim : Module.finrank ℝ Z < Module.finrank ℝ Y)
    {U K : Set Z} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {g : Z → Y} (hg : DifferentiableOn ℝ g U)
    {L : Z → (P →L[ℝ] Y)} (hL : DifferentiableOn ℝ L U)
    (hsurj : ∀ z ∈ K, Function.Surjective (L z)) :
    μ {a : P | ∃ z ∈ K, g z + L z a = 0} = 0 := by
  -- Local nullness around each z₀ ∈ K
  have hlocal : ∀ z₀ ∈ K, ∃ W : Set Z, IsOpen W ∧ z₀ ∈ W ∧ W ⊆ U ∧
      μ {a : P | ∃ z ∈ W, g z + L z a = 0} = 0 := by
    intro z₀ hz₀
    -- Split P ≃L[ℝ] Y × ker(L z₀) using a linear right inverse of L z₀.
    obtain ⟨sLin, hsLin⟩ :=
      (L z₀).toLinearMap.exists_rightInverse_of_surjective
        (LinearMap.range_eq_top.mpr (hsurj z₀ hz₀))
    let s : Y →L[ℝ] P := sLin.toContinuousLinearMap
    have hLs : (L z₀).comp s = ContinuousLinearMap.id ℝ Y := by
      ext y
      exact LinearMap.congr_fun hsLin y
    have hLs_apply : ∀ y : Y, L z₀ (s y) = y := fun y ↦ DFunLike.congr_fun hLs y
    let Q := LinearMap.ker (L z₀).toLinearMap
    let eLin : (Y × Q) →ₗ[ℝ] P :=
      { toFun := fun p ↦ s p.1 + p.2.val
        map_add' := fun p q ↦ by simp; abel
        map_smul' := fun c p ↦ by simp }
    let eInv : P →ₗ[ℝ] (Y × Q) :=
      { toFun := fun a ↦ (L z₀ a, ⟨a - s (L z₀ a), by
          change (L z₀) (a - s (L z₀ a)) = 0
          rw [map_sub, hLs_apply, sub_self]⟩)
        map_add' := fun a b ↦ by
          ext
          · simp
          · simp; abel
        map_smul' := fun c a ↦ by
          ext
          · simp
          · simp [smul_sub] }
    have he_left : Function.LeftInverse eInv eLin := by
      rintro ⟨y, ⟨q, hq⟩⟩
      ext
      · change L z₀ (s y + q) = y
        rw [map_add, hLs_apply y, show L z₀ q = 0 from hq, add_zero]
      · change s y + q - s (L z₀ (s y + q)) = q
        rw [map_add, hLs_apply y, show L z₀ q = 0 from hq, add_zero]
        abel
    have he_right : Function.RightInverse eInv eLin := by
      intro a
      change s (L z₀ a) + (a - s (L z₀ a)) = a
      abel
    let e : (Y × Q) ≃L[ℝ] P :=
      LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofLinearMap eLin eInv
        (LinearMap.ext he_right) (LinearMap.ext he_left))
    -- Define L₁ z = (L z).comp s : Y →L[ℝ] Y and open neighborhood W where ‖1 - L₁ z‖ < 1.
    let L₁ : Z → (Y →L[ℝ] Y) := fun z ↦ (L z).comp s
    have hL₁_diff : DifferentiableOn ℝ L₁ U := by
      let compR : (P →L[ℝ] Y) →L[ℝ] (Y →L[ℝ] Y) :=
        (ContinuousLinearMap.compL ℝ Y P Y).flip s
      exact compR.differentiable.comp_differentiableOn hL
    have hL₁_cont : ContinuousOn L₁ U := hL₁_diff.continuousOn
    let W : Set Z := U ∩ {z : Z | ‖(1 : Y →L[ℝ] Y) - L₁ z‖ < 1}
    have hW_open : IsOpen W := by
      have hcont_norm : ContinuousOn (fun z ↦ ‖(1 : Y →L[ℝ] Y) - L₁ z‖) U :=
        (continuousOn_const.sub hL₁_cont).norm
      exact hcont_norm.isOpen_inter_preimage hU isOpen_Iio
    have hz₀_W : z₀ ∈ W := by
      refine ⟨hKU hz₀, ?_⟩
      change ‖(1 : Y →L[ℝ] Y) - (L z₀).comp s‖ < 1
      rw [hLs]
      change ‖(1 : Y →L[ℝ] Y) - 1‖ < 1
      simp
    have hW_sub : W ⊆ U := Set.inter_subset_left
    have hW_unit : ∀ z ∈ W, IsUnit (L₁ z) := by
      intro z hz
      have hlt : ‖(1 : Y →L[ℝ] Y) - L₁ z‖ < 1 := hz.2
      have h1 : IsUnit (1 - ((1 : Y →L[ℝ] Y) - L₁ z)) :=
        hasSummableGeomSeries_iff_isUnit.mp inferInstance hlt
      simpa using h1
    -- Define the submersion parametrization Θ : Z × Q → P.
    let Θ : Z × Q → P := fun p ↦
      e (-(Ring.inverse (L₁ p.1) (g p.1 + L p.1 p.2.val)), p.2)
    have hΘ_diff : DifferentiableOn ℝ Θ (W ×ˢ Set.univ) := by
      intro p hp
      have hpW : p.1 ∈ W := hp.1
      have hpU : p.1 ∈ U := hW_sub hpW
      have hdiffAt : DifferentiableAt ℝ Θ p := by
        have hg_at : DifferentiableAt ℝ (fun x : Z × Q ↦ g x.1) p :=
          (hg.differentiableAt (hU.mem_nhds hpU)).comp p differentiableAt_fst
        have hL_at : DifferentiableAt ℝ (fun x : Z × Q ↦ L x.1) p :=
          (hL.differentiableAt (hU.mem_nhds hpU)).comp p differentiableAt_fst
        have hq_at : DifferentiableAt ℝ (fun x : Z × Q ↦ (x.2 : P)) p :=
          Q.subtypeL.differentiableAt.comp p differentiableAt_snd
        have hLq_at : DifferentiableAt ℝ (fun x : Z × Q ↦ L x.1 (x.2 : P)) p :=
          hL_at.clm_apply hq_at
        have hsum_at : DifferentiableAt ℝ (fun x : Z × Q ↦ g x.1 + L x.1 (x.2 : P)) p :=
          hg_at.add hLq_at
        have hL₁_at : DifferentiableAt ℝ (fun x : Z × Q ↦ L₁ x.1) p :=
          (hL₁_diff.differentiableAt (hU.mem_nhds hpU)).comp p differentiableAt_fst
        obtain ⟨u, hu⟩ := hW_unit p.1 hpW
        have hinv_at : DifferentiableAt ℝ Ring.inverse (L₁ p.1) := by
          rw [← hu]
          exact (contDiffAt_ringInverse (𝕜 := ℝ) (n := 1) u).differentiableAt one_ne_zero
        have hinvL₁_at : DifferentiableAt ℝ (fun x : Z × Q ↦ Ring.inverse (L₁ x.1)) p :=
          DifferentiableAt.comp (g := Ring.inverse) p hinv_at hL₁_at
        have hfirst_at : DifferentiableAt ℝ
            (fun x : Z × Q ↦ -(Ring.inverse (L₁ x.1) (g x.1 + L x.1 x.2.val))) p :=
          (hinvL₁_at.clm_apply hsum_at).neg
        exact e.differentiableAt.comp p (hfirst_at.prodMk differentiableAt_snd)
      exact hdiffAt.differentiableWithinAt
    have hsub_img : {a : P | ∃ z ∈ W, g z + L z a = 0} ⊆ Θ '' (W ×ˢ Set.univ) := by
      rintro a ⟨z, hzW, hzero⟩
      rcases ha_pair : e.symm a with ⟨y, q⟩
      have ha_eq : a = e (y, q) := by
        rw [← ha_pair, e.apply_symm_apply]
      have hLz_a : L z a = L₁ z y + L z q.val := by
        rw [ha_eq]
        change L z (s y + q.val) = (L z) (s y) + L z q.val
        rw [map_add]
      have hL₁y : L₁ z y = -(g z + L z q.val) := by
        rw [hLz_a] at hzero
        exact eq_neg_of_add_eq_zero_left (by rw [← hzero]; abel)
      obtain ⟨u, hu⟩ := hW_unit z hzW
      have hy_eq : y = -(Ring.inverse (L₁ z) (g z + L z q.val)) := by
        have hinv_mul : Ring.inverse (L₁ z) * L₁ z = 1 := by
          rw [← hu, Ring.inverse_unit, Units.inv_mul]
        calc y = (1 : Y →L[ℝ] Y) y := rfl
          _ = (Ring.inverse (L₁ z) * L₁ z) y := by rw [hinv_mul]
          _ = Ring.inverse (L₁ z) (L₁ z y) := rfl
          _ = Ring.inverse (L₁ z) (-(g z + L z q.val)) := by rw [hL₁y]
          _ = -(Ring.inverse (L₁ z) (g z + L z q.val)) := map_neg _ _
      refine ⟨(z, q), ⟨hzW, Set.mem_univ _⟩, ?_⟩
      change e (-(Ring.inverse (L₁ z) (g z + L z q.val)), q) = a
      rw [← hy_eq, ← ha_eq]
    have hfinrank_lt : Module.finrank ℝ (Z × Q) < Module.finrank ℝ P := by
      have hP_eq : Module.finrank ℝ P = Module.finrank ℝ (Y × Q) :=
        e.toLinearEquiv.finrank_eq.symm
      rw [hP_eq, Module.finrank_prod, Module.finrank_prod]
      omega
    have himg0 : μ (Θ '' (W ×ˢ Set.univ)) = 0 :=
      DifferentiableOn.addHaar_image_eq_zero_of_finrank_lt_finrank μ hΘ_diff hfinrank_lt
    exact ⟨W, hW_open, hz₀_W, hW_sub, MeasureTheory.measure_mono_null hsub_img himg0⟩
  -- Compactness of K gives a finite cover by null-preimage open sets.
  have hlocal' : ∀ z : K, ∃ W : Set Z, IsOpen W ∧ z.val ∈ W ∧
      μ {a : P | ∃ w ∈ W, g w + L w a = 0} = 0 := fun z ↦ by
    obtain ⟨W, hWo, hWz, _, hWn⟩ := hlocal z.val z.property
    exact ⟨W, hWo, hWz, hWn⟩
  choose W hW_open hW_mem hW_null using hlocal'
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover W hW_open
    (fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hW_mem ⟨z, hz⟩⟩)
  have hcover : {a : P | ∃ z ∈ K, g z + L z a = 0} ⊆
      ⋃ i ∈ s, {a : P | ∃ w ∈ W i, g w + L w a = 0} := by
    rintro a ⟨z, hzK, hzero⟩
    obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.mp (hs hzK)
    exact Set.mem_iUnion₂.mpr ⟨i, hi, z, hzi, hzero⟩
  refine MeasureTheory.measure_mono_null hcover ?_
  exact (MeasureTheory.measure_biUnion_null_iff s.countable_toSet).mpr fun i _ ↦ hW_null i

/-- **Dense parametric avoidance (single constraint)**: under the hypotheses of
`addHaar_badParam_eq_zero_of_surjective`, the set of good parameters `a : P` avoiding
`g z + L z a = 0` for all `z ∈ K` is dense in `P`. -/
theorem dense_goodParam_of_surjective
    {Z P Y : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (hdim : Module.finrank ℝ Z < Module.finrank ℝ Y)
    {U K : Set Z} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {g : Z → Y} (hg : DifferentiableOn ℝ g U)
    {L : Z → (P →L[ℝ] Y)} (hL : DifferentiableOn ℝ L U)
    (hsurj : ∀ z ∈ K, Function.Surjective (L z)) :
    Dense {a : P | ∀ z ∈ K, g z + L z a ≠ 0} := by
  let _ : MeasurableSpace P := borel P
  have : BorelSpace P := ⟨rfl⟩
  have hnull : MeasureTheory.Measure.addHaar {a : P | ∃ z ∈ K, g z + L z a = 0} = 0 :=
    addHaar_badParam_eq_zero_of_surjective MeasureTheory.Measure.addHaar
      hdim hU hK hKU hg hL hsurj
  have hcompl : ({a : P | ∃ z ∈ K, g z + L z a = 0} : Set P)ᶜ =
      {a : P | ∀ z ∈ K, g z + L z a ≠ 0} := by
    ext a
    simp
  rw [← hcompl]
  exact dense_compl_of_measure_zero MeasureTheory.Measure.addHaar hnull

/-- **Dense parametric avoidance (countable family)**: for any countable family of compact
submersion avoidance constraints `(Z i, Y i, U i, K i, g i, L i)` with
`Module.finrank ℝ (Z i) < Module.finrank ℝ (Y i)`, the set of parameters `a : P` simultaneously
avoiding `g i z + L i z a = 0` for all `i` and all `z ∈ K i` is dense in `P`. -/
theorem dense_goodParam_of_surjective_countable
    {ι P : Type*} [Countable ι]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {Z : ι → Type*} [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)]
    [∀ i, FiniteDimensional ℝ (Z i)]
    {Y : ι → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
    [∀ i, FiniteDimensional ℝ (Y i)]
    (hdim : ∀ i : ι, Module.finrank ℝ (Z i) < Module.finrank ℝ (Y i))
    {U K : ∀ i : ι, Set (Z i)}
    (hU : ∀ i : ι, IsOpen (U i)) (hK : ∀ i : ι, IsCompact (K i)) (hKU : ∀ i : ι, K i ⊆ U i)
    {g : ∀ i : ι, Z i → Y i} (hg : ∀ i : ι, DifferentiableOn ℝ (g i) (U i))
    {L : ∀ i : ι, Z i → (P →L[ℝ] Y i)} (hL : ∀ i : ι, DifferentiableOn ℝ (L i) (U i))
    (hsurj : ∀ i : ι, ∀ z ∈ K i, Function.Surjective (L i z)) :
    Dense {a : P | ∀ (i : ι), ∀ z ∈ K i, g i z + L i z a ≠ 0} := by
  let _ : MeasurableSpace P := borel P
  have : BorelSpace P := ⟨rfl⟩
  have hnull : MeasureTheory.Measure.addHaar
      (⋃ i : ι, {a : P | ∃ z ∈ K i, g i z + L i z a = 0}) = 0 :=
    MeasureTheory.measure_iUnion_null fun i ↦
      addHaar_badParam_eq_zero_of_surjective MeasureTheory.Measure.addHaar
        (hdim i) (hU i) (hK i) (hKU i) (hg i) (hL i) (hsurj i)
  have hcompl : (⋃ i : ι, {a : P | ∃ z ∈ K i, g i z + L i z a = 0} : Set P)ᶜ =
      {a : P | ∀ (i : ι), ∀ z ∈ K i, g i z + L i z a ≠ 0} := by
    ext a
    simp
  rw [← hcompl]
  exact dense_compl_of_measure_zero MeasureTheory.Measure.addHaar hnull

/-- **Dense parametric avoidance (finite family)**: for any finite index set `I : Finset ι` of
compact submersion avoidance constraints `(U i, K i, g i, L i)` on fixed finite-dimensional spaces
`Z` and `Y` with `Module.finrank ℝ Z < Module.finrank ℝ Y`, the set of parameters `a : P`
simultaneously avoiding `g i z + L i z a = 0` for all `i ∈ I` and `z ∈ K i` is dense in `P`. -/
theorem dense_goodParam_of_surjective_finset
    {ι Z P Y : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (hdim : Module.finrank ℝ Z < Module.finrank ℝ Y)
    (I : Finset ι)
    {U K : ι → Set Z}
    (hU : ∀ i ∈ I, IsOpen (U i)) (hK : ∀ i ∈ I, IsCompact (K i)) (hKU : ∀ i ∈ I, K i ⊆ U i)
    {g : ι → Z → Y} (hg : ∀ i ∈ I, DifferentiableOn ℝ (g i) (U i))
    {L : ι → Z → (P →L[ℝ] Y)} (hL : ∀ i ∈ I, DifferentiableOn ℝ (L i) (U i))
    (hsurj : ∀ i ∈ I, ∀ z ∈ K i, Function.Surjective (L i z)) :
    Dense {a : P | ∀ i ∈ I, ∀ z ∈ K i, g i z + L i z a ≠ 0} := by
  have hdense := dense_goodParam_of_surjective_countable
    (ι := {i : ι // i ∈ I}) (P := P) (Z := fun _ ↦ Z) (Y := fun _ ↦ Y)
    (fun _ ↦ hdim)
    (U := fun i ↦ U i.val) (K := fun i ↦ K i.val)
    (fun i ↦ hU i.val i.property) (fun i ↦ hK i.val i.property) (fun i ↦ hKU i.val i.property)
    (g := fun i ↦ g i.val) (fun i ↦ hg i.val i.property)
    (L := fun i ↦ L i.val) (fun i ↦ hL i.val i.property)
    (fun i ↦ hsurj i.val i.property)
  convert hdense using 1
  ext a
  simp

/-- Coordinate-space specialization of `dense_goodParam_of_surjective` to `Fin n → ℝ`,
`Fin m → ℝ`, and `Fin k → ℝ` with `n < k`. -/
theorem dense_goodParam_of_surjective_pi
    {n m k : ℕ} (hdim : n < k)
    {U K : Set (Fin n → ℝ)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {g : (Fin n → ℝ) → (Fin k → ℝ)} (hg : DifferentiableOn ℝ g U)
    {L : (Fin n → ℝ) → ((Fin m → ℝ) →L[ℝ] (Fin k → ℝ))} (hL : DifferentiableOn ℝ L U)
    (hsurj : ∀ z ∈ K, Function.Surjective (L z)) :
    Dense {a : Fin m → ℝ | ∀ z ∈ K, g z + L z a ≠ 0} :=
  dense_goodParam_of_surjective
    (by simpa [Module.finrank_fin_fun] using hdim) hU hK hKU hg hL hsurj

/-- Euclidean-space specialization of `dense_goodParam_of_surjective` to
`EuclideanSpace ℝ (Fin n)`, `EuclideanSpace ℝ (Fin m)`, and `EuclideanSpace ℝ (Fin k)`
with `n < k`. -/
theorem dense_goodParam_of_surjective_euclidean
    {n m k : ℕ} (hdim : n < k)
    {U K : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)} (hg : DifferentiableOn ℝ g U)
    {L : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k))}
    (hL : DifferentiableOn ℝ L U)
    (hsurj : ∀ z ∈ K, Function.Surjective (L z)) :
    Dense {a : EuclideanSpace ℝ (Fin m) | ∀ z ∈ K, g z + L z a ≠ 0} :=
  dense_goodParam_of_surjective
    (by simpa [finrank_euclideanSpace_fin] using hdim) hU hK hKU hg hL hsurj

end Dynamics
