/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldL
public import PaperLib.NumberTheory.FunctionField.IdealArith

import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc

/-!
# Prime Number Theorem for Function-Field Hecke Characters

This module proves the explicit Prime Number Theorem for idelic and ideal-theoretic Hecke
characters on global function fields $K/\mathbb{F}_q$:

1. **Weighted place-sum / logarithmic-derivative identity**
   (`heckeWeightedPlaceSum_eq_neg_sum_roots`, `norm_heckeWeightedPlaceSum_le`):
   comparing formal logarithmic derivatives of the Euler product
   $\prod_{v \notin \mathrm{supp}\,\mathfrak{m}(\xi)} (1 - \xi(v) u^{\deg v})^{-1}$ and the
   complete Hecke $L$-polynomial $\Lambda_{\mathrm{poly}}(u, \xi) = \prod_{\alpha} (1 - \alpha u)$
   yields
   $$\sum_{\substack{v \notin \mathrm{supp}\,\mathfrak{m}(\xi) \\ \deg v \mid N}}
     \deg v \cdot \xi(v)^{N / \deg v} = -\sum_{\alpha} \alpha^N,$$
   bounded in norm by $(2g - 2 + \deg \mathfrak{m}(\xi))\, q^{N/2}$ via Weil's Riemann Hypothesis
   (`norm_root_heckeCompleteLRecipPoly_eq_sqrt`).
2. **Small-degree place bounds** (`sum_properDivisors_weightedPlaceCount_le_general`,
   `sum_properDivisors_weightedPlaceCount_le` for ):
   for arbitrary finite $\mathbb{F}_q$ ($q \ge 2$) and sharpened to $(3 + 8g) q^{N/2}$ when
   $q \ge 3$.
3. **Explicit conductor degree and affine prime-ideal bounds**
   (`degree_conductorDivisor_le_log_absNorm_add`,
   `norm_sum_coprimePrimeIdealsOfNormPow_heckeIdealCharOfIdelic_le`,
   `norm_sum_coprimePrimeIdealsOfNormPow_heckeChar_le`,
   `abs_ncard_coprimePrimeIdealsOfNormPow_sub_le`):
   proves parts (i) and (ii) of on any affine Dedekind model $\mathcal{O}$ of
   $K/\mathbb{F}_q$ with $t = \# S_\infty$ infinite places and
   $\omega(\mathfrak{f}) = \mathrm{idealOmega}(\mathfrak{f})$ prime divisors of $\mathfrak{f}$.
4. **Concrete non-vacuity witnesses on $\mathbb{F}_3(X)$**:
   exhibits a genuine non-norm-twist quadratic idelic Hecke character on $\mathbb{F}_3(X)$ modulo
   $(X)$ ramified at $\infty$ satisfying all hypotheses of part (i), and an explicit witness for
   part (ii).

## Main declarations

* `TauCeti.FunctionField.heckeWeightedPlaceSum`,
  `TauCeti.FunctionField.heckeWeightedPlaceSum_eq_neg_sum_roots`,
  `TauCeti.FunctionField.norm_heckeWeightedPlaceSum_le`.
* `TauCeti.FunctionField.sum_properDivisors_weightedPlaceCount_le_general`,
  `TauCeti.FunctionField.sum_properDivisors_weightedPlaceCount_le`,
  `TauCeti.FunctionField.abs_mul_ncard_places_degree_sub_pow_le`.
* `TauCeti.FunctionField.norm_sum_places_degree_heckePlaceValue_le`,
  `TauCeti.FunctionField.coprimePrimeIdealsOfNormPow`,
  `TauCeti.FunctionField.coprimePrimeIdealAsUnit`,
  `TauCeti.FunctionField.degree_conductorDivisor_le_log_absNorm_add`,
  `TauCeti.FunctionField.norm_sum_coprimePrimeIdealsOfNormPow_heckeIdealCharOfIdelic_le`,
  `TauCeti.FunctionField.norm_sum_coprimePrimeIdealsOfNormPow_heckeChar_le`,
  `TauCeti.FunctionField.abs_ncard_coprimePrimeIdealsOfNormPow_sub_le`.
* `TauCeti.FunctionField.exists_nonNormTwist_heckePNT_witness_ratFuncZMod3`,
  `TauCeti.FunctionField.exists_coprimePrimeIdealsOfNormPow_witness_ratFuncZMod3`.
-/

@[expose] public section

open TauCeti AlgebraicGeometry Polynomial IsDedekindDomain
open scoped BigOperators nonZeroDivisors ValuativeRel

namespace TauCeti.FunctionField

/-! ### 1. Logarithmic-derivative / weighted place-sum identity for `heckeCompleteLPoly` -/

section WeightedPlaceSum

variable {Fq K : Type*} [Field Fq] [Finite Fq] [Field K] [Algebra Fq K]

/-- Finite set of places of `K / Fq` of exact degree `d`. -/
noncomputable def placesOfDegreeFinset (hK : IsFunctionField Fq K) (d : ℕ) : Finset (Place Fq K) :=
  (show {P : Place Fq K | P.degree = d}.Finite from
    (Place.finite_setOf_degree_le hK d).subset fun _ hP ↦ hP.le).toFinset

@[simp, grind =] lemma mem_placesOfDegreeFinset_iff (hK : IsFunctionField Fq K) {d : ℕ}
    {P : Place Fq K} : P ∈ placesOfDegreeFinset hK d ↔ P.degree = d := by
  simp [placesOfDegreeFinset]

lemma card_placesOfDegreeFinset (hK : IsFunctionField Fq K) (d : ℕ) :
    (placesOfDegreeFinset hK d).card = {P : Place Fq K | P.degree = d}.ncard := by
  have hfin : {P : Place Fq K | P.degree = d}.Finite :=
    (Place.finite_setOf_degree_le hK d).subset fun _ hP ↦ hP.le
  rw [placesOfDegreeFinset, ← Set.ncard_eq_toFinset_card _ hfin]

/-- Weighted sum of $N / \deg P$-th powers of the Hecke place character over unramified places of
degree dividing $N$:
$S_N(\xi) = \sum_{d \mid N} d \sum_{\deg P = d} \xi(P)^{N / d}$. -/
noncomputable def heckeWeightedPlaceSum (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) (N : ℕ) : ℂ :=
  ∑ d ∈ N.divisors, (d : ℂ) * ∑ P ∈ placesOfDegreeFinset hK d, heckePlaceValue hK ξ P ^ (N / d)

lemma heckeWeightedPlaceSum_def (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) (N : ℕ) :
    heckeWeightedPlaceSum hK ξ N =
      ∑ d ∈ N.divisors, (d : ℂ) *
        ∑ P ∈ placesOfDegreeFinset hK d, heckePlaceValue hK ξ P ^ (N / d) := rfl

@[simp, grind =] lemma heckeWeightedPlaceSum_zero (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) : heckeWeightedPlaceSum hK ξ 0 = 0 := by
  simp [heckeWeightedPlaceSum_def]

/-- Explicit place-indexed form of `heckeWeightedPlaceSum` over unramified places of degree
dividing $N \ge 1$. -/
theorem heckeWeightedPlaceSum_eq_sum_places (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) {N : ℕ} (hN : 1 ≤ N) :
    heckeWeightedPlaceSum hK ξ N =
      ∑ P ∈ (Place.finite_setOf_degree_le hK N).toFinset.filter
          (fun P ↦ localConductorExp hK ξ P = 0 ∧ P.degree ∣ N),
        (P.degree : ℂ) * heckePlaceValue hK ξ P ^ (N / P.degree) := by
  classical
  let P_le := (Place.finite_setOf_degree_le hK N).toFinset
  let T_all := P_le.filter fun P ↦ P.degree ∣ N
  have hdrop : ∑ P ∈ T_all, (P.degree : ℂ) * heckePlaceValue hK ξ P ^ (N / P.degree) =
      ∑ P ∈ P_le.filter (fun P ↦ localConductorExp hK ξ P = 0 ∧ P.degree ∣ N),
        (P.degree : ℂ) * heckePlaceValue hK ξ P ^ (N / P.degree) := by
    refine (Finset.sum_subset (fun P hP ↦ ?_) fun P hP hnot ↦ ?_).symm
    · rw [Finset.mem_filter] at hP ⊢; exact ⟨hP.1, hP.2.2⟩
    · rw [Finset.mem_filter] at hP hnot
      have hq : 0 < N / P.degree :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hP.2) (P.one_le_degree_of_isFunctionField hK)
      rw [heckePlaceValue_of_ramified hK ξ (fun h ↦ hnot ⟨hP.1, h, hP.2⟩), zero_pow hq.ne',
        mul_zero]
  rw [← hdrop, heckeWeightedPlaceSum_def,
    (Finset.sum_fiberwise_of_maps_to (s := T_all) (t := N.divisors) (g := Place.degree)
      (fun P hP ↦ Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hP).2, by omega⟩)
      (fun P ↦ (P.degree : ℂ) * heckePlaceValue hK ξ P ^ (N / P.degree))).symm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_dvd := (Nat.mem_divisors.mp hd).1
  have hset : T_all.filter (fun P ↦ P.degree = d) = placesOfDegreeFinset hK d := by
    ext P; simp only [T_all, P_le, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      mem_placesOfDegreeFinset_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.le.trans (Nat.le_of_dvd (by omega) hd_dvd), h ▸ hd_dvd⟩, h⟩⟩
  rw [hset, Finset.mul_sum]
  exact Finset.sum_congr rfl fun P hP ↦ by rw [(mem_placesOfDegreeFinset_iff hK).mp hP]

private lemma X_mul_derivative_prod_one_sub_hecke {R : Type*} [CommRing R] (S : Multiset R) :
    PowerSeries.X *
        PowerSeries.derivative (S.map fun c ↦ 1 - PowerSeries.C c * PowerSeries.X).prod =
      -(S.map fun c ↦ 1 - PowerSeries.C c * PowerSeries.X).prod *
        (S.map fun c ↦ PowerSeries.mk (fun r ↦ if r = 0 then 0 else c ^ r)).sum := by
  have hsingle (c : R) :
      PowerSeries.X * PowerSeries.derivative (1 - PowerSeries.C c * PowerSeries.X) =
        -(1 - PowerSeries.C c * PowerSeries.X) *
          PowerSeries.mk (fun r ↦ if r = 0 then 0 else c ^ r) := by
    let N : PowerSeries R := PowerSeries.mk fun r ↦ if r = 0 then 0 else c ^ r
    rw [show -(1 - PowerSeries.C c * PowerSeries.X) * N =
      -(N - PowerSeries.C c * (PowerSeries.X * N)) by ring]; ext n
    rcases n with _ | k
    · simp [N]
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, map_sub,
        PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, map_neg, map_sub,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
      rcases k with _ | m <;> simp [N, pow_succ']
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    rw [Derivation.leibniz]; simp only [smul_eq_mul]
    linear_combination (1 - PowerSeries.C a * PowerSeries.X) * ih +
      (s.map fun c ↦ 1 - PowerSeries.C c * PowerSeries.X).prod * hsingle a

omit [Finite Fq] in
private lemma zsmul_ofPoint_nonneg (P : Place Fq K) (m : ℕ) :
    0 ≤ (m : ℤ) • WeilDivisor.ofPoint P := fun Q ↦ by
  change 0 ≤ ((m : ℤ) • WeilDivisor.ofPoint P).coeff Q; rw [WeilDivisor.coeff_zsmul]
  by_cases hQP : Q = P
  · subst hQP; rw [WeilDivisor.coeff_ofPoint_self, mul_one]; exact Nat.cast_nonneg m
  · rw [WeilDivisor.coeff_ofPoint_of_ne hQP, mul_zero]

private lemma heckeLSeriesCoeff_eq_sum_toFinset (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) (r : ℕ) :
    heckeLSeriesCoeff hK ξ r =
      ∑ D ∈ (Divisor.finite_effectiveDivisorsOfDegree hK r).toFinset,
        heckeDivisorValue hK ξ D := by
  have hfin := Divisor.finite_effectiveDivisorsOfDegree hK r
  rw [heckeLSeriesCoeff_def]
  let _ : Finite (Divisor.effectiveDivisorsOfDegree Fq K r) := hfin.to_subtype
  let _ : Fintype (Divisor.effectiveDivisorsOfDegree Fq K r) := Fintype.ofFinite _
  exact Finset.sum_bij (fun D _ ↦ D.val) (fun D _ ↦ hfin.mem_toFinset.mpr D.property)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun D hD ↦ ⟨⟨D, hfin.mem_toFinset.mp hD⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

private lemma sum_filter_heckeDivisorValue_eq (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) (n : ℕ) (P : Place Fq K) (m : ℕ) :
    (∑ D ∈ (Divisor.finite_effectiveDivisorsOfDegree hK n).toFinset.filter
        (fun D ↦ (m : ℤ) ≤ D.coeff P), heckeDivisorValue hK ξ D) =
      if m * P.degree ≤ n then
        heckePlaceValue hK ξ P ^ m * heckeLSeriesCoeff hK ξ (n - m * P.degree)
      else 0 := by
  classical
  have hfin (r : ℕ) := Divisor.finite_effectiveDivisorsOfDegree hK r
  have hpow : heckeDivisorValue hK ξ ((m : ℤ) • WeilDivisor.ofPoint P) =
      heckePlaceValue hK ξ P ^ m := by
    induction m with
    | zero => simp
    | succ k ih =>
      have h1 := zsmul_ofPoint_nonneg P 1; rw [Nat.cast_one, one_zsmul] at h1
      rw [Nat.cast_succ, add_zsmul, one_zsmul,
        heckeDivisorValue_add hK ξ (zsmul_ofPoint_nonneg P k) h1, ih,
        heckeDivisorValue_ofPoint, pow_succ]
  have hsub_nn {D : Divisor Fq K} (hD0 : 0 ≤ D) (hm : (m : ℤ) ≤ D.coeff P) :
      0 ≤ D - (m : ℤ) • WeilDivisor.ofPoint P := fun Q ↦ by
    change 0 ≤ (D - (m : ℤ) • WeilDivisor.ofPoint P).coeff Q
    rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul]
    by_cases hQP : Q = P
    · subst hQP; rw [WeilDivisor.coeff_ofPoint_self, mul_one]; linarith
    · rw [WeilDivisor.coeff_ofPoint_of_ne hQP, mul_zero, sub_zero]
      exact WeilDivisor.coeff_nonneg hD0 Q
  split_ifs with hle
  · rw [heckeLSeriesCoeff_eq_sum_toFinset hK ξ (n - m * P.degree), Finset.mul_sum]
    refine Finset.sum_bij (fun D _ ↦ D - (m : ℤ) • WeilDivisor.ofPoint P)
      (fun D hD ↦ ?_) (fun _ _ _ _ h ↦ sub_left_injective h) (fun D' hD' ↦ ?_) (fun D hD ↦ ?_)
    · rw [Finset.mem_filter] at hD; have hDmem := (hfin n).mem_toFinset.mp hD.1
      rw [Set.Finite.mem_toFinset, Divisor.mem_effectiveDivisorsOfDegree_iff]
      refine ⟨hsub_nn hDmem.1 hD.2, ?_⟩
      rw [map_sub, Divisor.degree_zsmul, Divisor.degree_ofPoint, hDmem.2]
      exact_mod_cast (by omega : (n : ℤ) - (m : ℤ) * (P.degree : ℤ) = ((n - m * P.degree : ℕ) : ℤ))
    · have hD'mem := (hfin (n - m * P.degree)).mem_toFinset.mp hD'
      refine ⟨D' + (m : ℤ) • WeilDivisor.ofPoint P, ?_, add_sub_cancel_right _ _⟩
      rw [Finset.mem_filter, Set.Finite.mem_toFinset, Divisor.mem_effectiveDivisorsOfDegree_iff]
      refine ⟨⟨add_nonneg hD'mem.1 (zsmul_ofPoint_nonneg P m), ?_⟩, ?_⟩
      · rw [map_add, Divisor.degree_zsmul, Divisor.degree_ofPoint, hD'mem.2]; omega
      · rw [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one]
        linarith [WeilDivisor.coeff_nonneg hD'mem.1 P]
    · rw [Finset.mem_filter] at hD; have hDmem := (hfin n).mem_toFinset.mp hD.1
      conv_lhs => rw [← sub_add_cancel D ((m : ℤ) • WeilDivisor.ofPoint P)]
      rw [heckeDivisorValue_add hK ξ (hsub_nn hDmem.1 hD.2) (zsmul_ofPoint_nonneg P m), hpow,
        mul_comm]
  · refine Finset.sum_eq_zero fun D hD ↦ ?_
    rw [Finset.mem_filter] at hD; have hDmem := (hfin n).mem_toFinset.mp hD.1
    have hterm : D.coeff P * (P.degree : ℤ) ≤ (n : ℤ) := by
      rw [← hDmem.2]
      by_cases hPs : P ∈ D.support
      · rw [Divisor.degree_eq_sum_support]
        exact Finset.single_le_sum (f := fun Q ↦ D.coeff Q * (Q.degree : ℤ))
          (fun Q _ ↦ mul_nonneg (WeilDivisor.coeff_nonneg hDmem.1 Q) (Nat.cast_nonneg _)) hPs
      · rw [show D.coeff P = 0 from Finsupp.notMem_support_iff.mp hPs, zero_mul, hDmem.2]
        exact Nat.cast_nonneg n
    exact False.elim (hle (by
      exact_mod_cast (mul_le_mul_of_nonneg_right hD.2 (Nat.cast_nonneg _)).trans hterm))

/-- Divisor-convolution recurrence for the Hecke $L$-series coefficients:
$n \cdot a_n(\xi) = \sum_{k=1}^n S_k(\xi)\, a_{n - k}(\xi)$. -/
theorem mul_heckeLSeriesCoeff_eq_sum (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) (n : ℕ) :
    (n : ℂ) * heckeLSeriesCoeff hK ξ n =
      ∑ k ∈ Finset.Icc 1 n, heckeWeightedPlaceSum hK ξ k * heckeLSeriesCoeff hK ξ (n - k) := by
  classical
  have hfin := Divisor.finite_effectiveDivisorsOfDegree hK n
  let E_n := hfin.toFinset
  let P_le := (Place.finite_setOf_degree_le hK n).toFinset
  have hLHS1 : (n : ℂ) * heckeLSeriesCoeff hK ξ n =
      ∑ D ∈ E_n, ∑ P ∈ D.support,
        ((D.coeff P).toNat : ℂ) * (P.degree : ℂ) * heckeDivisorValue hK ξ D := by
    rw [heckeLSeriesCoeff_eq_sum_toFinset hK ξ n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun D hD ↦ ?_
    have hDmem := hfin.mem_toFinset.mp hD
    have hNat : n = ∑ P ∈ D.support, (D.coeff P).toNat * P.degree := by
      have hN : (n : ℤ) = ((∑ P ∈ D.support, (D.coeff P).toNat * P.degree : ℕ) : ℤ) := by
        rw [← hDmem.2, Divisor.degree_eq_sum_support, Nat.cast_sum]
        exact Finset.sum_congr rfl fun P _ ↦ by
          rw [Nat.cast_mul, Int.toNat_of_nonneg (WeilDivisor.coeff_nonneg hDmem.1 P)]; rfl
      exact_mod_cast hN
    have hdegC : (n : ℂ) = ∑ P ∈ D.support, ((D.coeff P).toNat : ℂ) * (P.degree : ℂ) := by
      rw [hNat]; push_cast; rfl
    rw [hdegC, Finset.sum_mul]
  have hcoeff_le (D : Divisor Fq K) (hD : D ∈ E_n) (P : Place Fq K) :
      D.coeff P * (P.degree : ℤ) ≤ (n : ℤ) := by
    have hDmem := hfin.mem_toFinset.mp hD; rw [← hDmem.2]
    by_cases hPs : P ∈ D.support
    · rw [Divisor.degree_eq_sum_support]
      exact Finset.single_le_sum (f := fun Q ↦ D.coeff Q * (Q.degree : ℤ))
        (fun Q _ ↦ mul_nonneg (WeilDivisor.coeff_nonneg hDmem.1 Q) (Nat.cast_nonneg _)) hPs
    · rw [show D.coeff P = 0 from Finsupp.notMem_support_iff.mp hPs, zero_mul, hDmem.2]
      exact Nat.cast_nonneg n
  have hLHS2 : ∑ D ∈ E_n, ∑ P ∈ D.support,
        ((D.coeff P).toNat : ℂ) * (P.degree : ℂ) * heckeDivisorValue hK ξ D =
      ∑ P ∈ P_le, ∑ m ∈ Finset.Icc 1 n,
        (∑ D ∈ E_n.filter (fun D ↦ (m : ℤ) ≤ D.coeff P), heckeDivisorValue hK ξ D) *
          (P.degree : ℂ) := by
    have hstep1 (D : Divisor Fq K) (hD : D ∈ E_n) :
        ∑ P ∈ D.support, ((D.coeff P).toNat : ℂ) * (P.degree : ℂ) * heckeDivisorValue hK ξ D =
        ∑ P ∈ P_le, ((D.coeff P).toNat : ℂ) * (P.degree : ℂ) * heckeDivisorValue hK ξ D := by
      refine Finset.sum_subset (fun P hP ↦ ?_) fun P _ hnot ↦ by
        rw [show D.coeff P = 0 from Finsupp.notMem_support_iff.mp hnot, Int.toNat_zero]; simp
      have hDmem := hfin.mem_toFinset.mp hD
      have hP1 : 1 ≤ D.coeff P := by
        have := WeilDivisor.coeff_nonneg hDmem.1 P; have := WeilDivisor.mem_support_iff.mp hP; omega
      have : (P.degree : ℤ) ≤ (n : ℤ) := by
        nlinarith [hcoeff_le D hD P, P.one_le_degree_of_isFunctionField hK]
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact_mod_cast this
    rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    have hinner (D : Divisor Fq K) (hD : D ∈ E_n) :
        ((D.coeff P).toNat : ℂ) * (P.degree : ℂ) * heckeDivisorValue hK ξ D =
          ∑ m ∈ Finset.Icc 1 n,
            if (m : ℤ) ≤ D.coeff P then heckeDivisorValue hK ξ D * (P.degree : ℂ) else 0 := by
      have hD0 := WeilDivisor.coeff_nonneg (hfin.mem_toFinset.mp hD).1 P
      have hP1 : (1 : ℤ) ≤ (P.degree : ℤ) := by exact_mod_cast P.one_le_degree_of_isFunctionField hK
      have hle_n : (D.coeff P).toNat ≤ n := by
        have := hcoeff_le D hD P; have : D.coeff P ≤ n := by nlinarith
        omega
      have hfilt : (Finset.Icc 1 n).filter (fun m : ℕ ↦ (m : ℤ) ≤ D.coeff P) =
          Finset.Icc 1 (D.coeff P).toNat := by
        ext m; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, Nat.card_Icc,
        show (D.coeff P).toNat + 1 - 1 = (D.coeff P).toNat by omega, nsmul_eq_mul]; ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [← Finset.sum_filter, ← Finset.sum_mul]
  rw [hLHS1, hLHS2]
  have hLHS3 : ∑ P ∈ P_le, ∑ m ∈ Finset.Icc 1 n,
        (∑ D ∈ E_n.filter (fun D ↦ (m : ℤ) ≤ D.coeff P), heckeDivisorValue hK ξ D) *
          (P.degree : ℂ) =
      ∑ x ∈ (P_le ×ˢ Finset.Icc 1 n).filter (fun x ↦ x.2 * x.1.degree ≤ n),
        (x.1.degree : ℂ) * heckePlaceValue hK ξ x.1 ^ x.2 *
          heckeLSeriesCoeff hK ξ (n - x.2 * x.1.degree) := by
    rw [Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun m _ ↦ by
        rw [sum_filter_heckeDivisorValue_eq hK ξ n P m], ← Finset.sum_product', Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
  rw [hLHS3, ← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 n)
    (g := fun x : Place Fq K × ℕ ↦ x.2 * x.1.degree) (fun x hx ↦ by
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
      exact Finset.mem_Icc.mpr
        ⟨Nat.mul_pos hx.1.2.1 (x.1.one_le_degree_of_isFunctionField hK), hx.2⟩)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_b := Finset.mem_Icc.mp hk
  let T := ((P_le ×ˢ Finset.Icc 1 n).filter fun x ↦ x.2 * x.1.degree ≤ n).filter
    fun x ↦ x.2 * x.1.degree = k
  have hfact : ∑ x ∈ T, (x.1.degree : ℂ) * heckePlaceValue hK ξ x.1 ^ x.2 *
      heckeLSeriesCoeff hK ξ (n - x.2 * x.1.degree) =
      (∑ x ∈ T, (x.1.degree : ℂ) * heckePlaceValue hK ξ x.1 ^ x.2) *
        heckeLSeriesCoeff hK ξ (n - k) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
  rw [hfact]; congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (t := k.divisors) (g := fun x : Place Fq K × ℕ ↦ x.1.degree)
    (fun x hx ↦ Nat.mem_divisors.mpr
      ⟨⟨x.2, by linarith [(Finset.mem_filter.mp hx).2, mul_comm x.2 x.1.degree]⟩, by omega⟩),
    heckeWeightedPlaceSum_def]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_dvd := (Nat.mem_divisors.mp hd).1
  have hd_pos := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun x _ ↦ x.1)
    (fun x hx ↦ (mem_placesOfDegreeFinset_iff hK).mpr (Finset.mem_filter.mp hx).2)
    (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (fun P hP ↦ ?_) (fun x hx ↦ ?_)
  · have h1 := (Finset.mem_filter.mp hx₁).2; have h2 := (Finset.mem_filter.mp hx₂).2
    have hm1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).2
    have hm2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₂).1).2
    rw [h1] at hm1; rw [h2] at hm2
    exact Prod.ext heq (Nat.eq_of_mul_eq_mul_right hd_pos (hm1.trans hm2.symm))
  · have hPd := (mem_placesOfDegreeFinset_iff hK).mp hP
    have hmul : k / d * P.degree = k := by rw [hPd, Nat.div_mul_cancel hd_dvd]
    refine ⟨(P, k / d), ?_, rfl⟩
    simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Set.Finite.mem_toFinset, Set.mem_ofPred_eq, P_le]
    exact ⟨⟨⟨⟨hPd.symm ▸ (Nat.le_of_dvd (by omega) hd_dvd).trans hk_b.2,
      Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) hd_pos,
      (Nat.div_le_self k d).trans hk_b.2⟩, hmul.le.trans hk_b.2⟩, hmul⟩, hPd⟩
  · have hxd := (Finset.mem_filter.mp hx).2
    have hxm := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
    rw [hxd] at hxm ⊢
    rw [show x.2 = k / d from (Nat.div_eq_of_eq_mul_left hd_pos hxm.symm).symm]

/-- **Logarithmic-derivative / weighted place-sum identity**: for every non-norm-twist idelic Hecke
character $\xi$ on a geometric global function field $K/\mathbb{F}_q$ and every $N \ge 1$,
$$S_N(\xi) = -\sum_{\alpha \in \mathrm{roots}(P_{\mathrm{rev}}(\cdot, \xi))} \alpha^N.$$ -/
theorem heckeWeightedPlaceSum_eq_neg_sum_roots (hK : IsFunctionField Fq K)
    (hex : IsIntegrallyClosedIn Fq K) {ξ : FunctionFieldIdeleGroup Fq K →* Circle}
    (hξ : IsIdelicHeckeChar hK ξ) (hnot : ¬ IsNormTwist Fq K ξ) {N : ℕ} (hN : 1 ≤ N) :
    heckeWeightedPlaceSum hK ξ N =
      -(((heckeCompleteLRecipPoly hK ξ).roots.map (· ^ N)).sum) := by
  set S := (heckeCompleteLRecipPoly hK ξ).roots
  let Lser : PowerSeries ℂ := heckeCompleteLSeries hK ξ
  let Wser : PowerSeries ℂ :=
    PowerSeries.mk fun n ↦ if n = 0 then 0 else heckeWeightedPlaceSum hK ξ n
  let Lprod : PowerSeries ℂ := (S.map fun α ↦ 1 - PowerSeries.C α * PowerSeries.X).prod
  have hL_eq : Lser = Lprod := by
    dsimp only [Lser]
    rw [← coe_heckeCompleteLPoly hK hex hξ hnot, heckeCompleteLPoly_eq_prod_roots hK hex hξ hnot]
    have hcoe (T : Multiset ℂ) :
        (((T.map fun α ↦ 1 - Polynomial.C α * Polynomial.X).prod :
            Polynomial ℂ) : PowerSeries ℂ) =
          (T.map fun α ↦ 1 - PowerSeries.C α * PowerSeries.X).prod := by
      induction T using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.coe_mul, ih]
        congr 1; simp [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
    exact hcoe S
  have hL_deriv : PowerSeries.X * PowerSeries.derivative Lser = Lser * Wser := by
    ext n; rcases n with _ | k
    · simp [Wser]
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
        coeff_heckeCompleteLSeries, mul_comm, show ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) from
          (Nat.cast_succ k).symm,
        mul_heckeLSeriesCoeff_eq_sum hK ξ (k + 1), Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ PowerSeries.coeff i Lser * PowerSeries.coeff j Wser) (k + 1),
        Finset.sum_range_succ]
      simp only [Nat.sub_self, Wser, PowerSeries.coeff_mk, ite_true, mul_zero, add_zero]
      refine Finset.sum_bij (fun m _ ↦ k + 1 - m)
        (fun m hm ↦ by rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega)
        (fun _ hm₁ _ hm₂ h ↦ by rw [Finset.mem_Icc] at hm₁ hm₂; omega)
        (fun i hi ↦ ⟨k + 1 - i, Finset.mem_Icc.mpr ⟨by rw [Finset.mem_range] at hi; omega,
          by omega⟩, by rw [Finset.mem_range] at hi; omega⟩) (fun m hm ↦ ?_)
      rw [Finset.mem_Icc] at hm
      rw [show k + 1 - (k + 1 - m) = m by omega, coeff_heckeCompleteLSeries,
        ite_eq_right (by omega), mul_comm]
  let Rser : PowerSeries ℂ :=
    (S.map fun α ↦ PowerSeries.mk fun n ↦ if n = 0 then 0 else α ^ n).sum
  have hLprod_ne : Lprod ≠ 0 := fun h0 ↦ by
    have hc0 : PowerSeries.coeff 0 Lprod = 1 := by
      rw [← hL_eq]; exact (coeff_heckeCompleteLSeries hK ξ 0).trans (heckeLSeriesCoeff_zero hK ξ)
    rw [h0, map_zero] at hc0; exact zero_ne_one hc0
  have hW_eq : Wser = -Rser := mul_left_cancel₀ hLprod_ne (by
    rw [← hL_eq, ← hL_deriv, hL_eq, X_mul_derivative_prod_one_sub_hecke S]; ring)
  have hN0 : N ≠ 0 := by omega
  have hRcoeff (T : Multiset ℂ) :
      PowerSeries.coeff N (T.map fun α ↦ PowerSeries.mk fun n ↦ if n = 0 then 0 else α ^ n).sum =
        (T.map (· ^ N)).sum := by
    induction T using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, map_add, PowerSeries.coeff_mk,
        ite_eq_right hN0, ih]
  simpa only [Wser, Rser, PowerSeries.coeff_mk, ite_eq_right hN0, map_neg, hRcoeff S] using
    congrArg (PowerSeries.coeff N) hW_eq

/-- **Weil RH bound for the weighted Hecke place sum**:
$\|S_N(\xi)\| \le (2g - 2 + \deg \mathfrak{m}(\xi))\, q^{N/2}$. -/
theorem norm_heckeWeightedPlaceSum_le (hK : IsFunctionField Fq K)
    (hex : IsIntegrallyClosedIn Fq K) {ξ : FunctionFieldIdeleGroup Fq K →* Circle}
    (hξ : IsIdelicHeckeChar hK ξ) (hnot : ¬ IsNormTwist Fq K ξ) {N : ℕ} (hN : 1 ≤ N) :
    ‖heckeWeightedPlaceSum hK ξ N‖ ≤
      (2 * (genus Fq K : ℝ) - 2 + (Divisor.degree (conductorDivisor hK ξ) : ℝ)) *
        (Nat.card Fq : ℝ) ^ ((N : ℝ) / 2) := by
  rw [heckeWeightedPlaceSum_eq_neg_sum_roots hK hex hξ hnot hN, norm_neg]
  set S := (heckeCompleteLRecipPoly hK ξ).roots
  have ⟨_, _, hcard⟩ := heckeCompleteLRecipPoly_monic_and_degree hK hex hξ hnot
  have hdeg_cast : (heckeLDegree hK ξ : ℝ) =
      2 * (genus Fq K : ℝ) - 2 + (Divisor.degree (conductorDivisor hK ξ) : ℝ) := by
    have hZ : (heckeLDegree hK ξ : ℤ) =
        2 * (genus Fq K : ℤ) - 2 + Divisor.degree (conductorDivisor hK ξ) :=
      Int.toNat_of_nonneg (two_mul_genus_sub_two_add_degree_conductorDivisor_nonneg hK hex hξ hnot)
    exact_mod_cast hZ
  have hpow_sqrt : (Real.sqrt (Nat.card Fq)) ^ N = (Nat.card Fq : ℝ) ^ ((N : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; ring
  have htri : ‖(S.map (· ^ N)).sum‖ ≤ ((S.map (· ^ N)).map norm).sum := norm_multiset_sum_le _
  have hmap : (S.map (· ^ N)).map norm = S.map fun _ ↦ (Nat.card Fq : ℝ) ^ ((N : ℝ) / 2) := by
    rw [Multiset.map_map]; refine Multiset.map_congr rfl fun α hα ↦ ?_
    simp only [Function.comp_apply, norm_pow,
      norm_root_heckeCompleteLRecipPoly_eq_sqrt hK hex hξ hnot hα, hpow_sqrt]
  rwa [hmap, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, hcard, hdeg_cast] at htri

end WeightedPlaceSum

/-! ### 2. Small-degree place bounds -/

section SmallDegreePlaces

variable {Fq K : Type*} [Field Fq] [Finite Fq] [Field K] [Algebra Fq K]

/-- Single-degree Hasse–Weil upper bound $d B_d \le q^d + 1 + 2g q^{d/2}$. -/
theorem mul_ncard_places_degree_le (hK : IsFunctionField Fq K) (hex : IsIntegrallyClosedIn Fq K)
    {d : ℕ} (hd : 1 ≤ d) :
    (d : ℝ) * ({P : Place Fq K | P.degree = d}.ncard : ℝ) ≤
      (Nat.card Fq : ℝ) ^ d + 1 +
        2 * (genus Fq K : ℝ) * (Nat.card Fq : ℝ) ^ ((d : ℝ) / 2) := by
  have hle_w : d * {P : Place Fq K | P.degree = d}.ncard ≤ weightedPlaceCount Fq K d := by
    rw [weightedPlaceCount_def]
    exact Finset.single_le_sum (f := fun k ↦ k * {P : Place Fq K | P.degree = k}.ncard)
      (fun _ _ ↦ Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩)
  have hcast : (d : ℝ) * ({P : Place Fq K | P.degree = d}.ncard : ℝ) ≤
      (weightedPlaceCount Fq K d : ℝ) := by exact_mod_cast hle_w
  linarith [(abs_le.mp (abs_weightedPlaceCount_sub_le hK hex hd)).2]

private lemma sum_properDivisors_bound_of_constants (hK : IsFunctionField Fq K)
    (hex : IsIntegrallyClosedIn Fq K) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hq_rat : (Nat.card Fq : ℝ) / ((Nat.card Fq : ℝ) - 1) ≤ c₁)
    (hsq_rat : Real.sqrt (Nat.card Fq : ℝ) / (Real.sqrt (Nat.card Fq : ℝ) - 1) ≤ c₂) (N : ℕ) :
    ((∑ d ∈ N.properDivisors, d * {P : Place Fq K | P.degree = d}.ncard : ℕ) : ℝ) ≤
      (c₁ + 1 + 2 * c₂ * (genus Fq K : ℝ)) * (Nat.card Fq : ℝ) ^ ((N : ℝ) / 2) := by
  have hq2 : (2 : ℝ) ≤ (Nat.card Fq : ℝ) := by exact_mod_cast Finite.one_lt_card (α := Fq)
  set q : ℝ := (Nat.card Fq : ℝ); set g : ℝ := (genus Fq K : ℝ)
  have hq0 : 0 ≤ q := by linarith
  have hg0 : 0 ≤ g := Nat.cast_nonneg _
  rcases eq_or_ne N 0 with rfl | hN0
  · simp only [Nat.properDivisors_zero, Finset.sum_empty, Nat.cast_zero, zero_div,
      Real.rpow_zero, mul_one]; positivity
  let M := N / 2
  have hgeom {r : ℝ} (hr : 1 < r) : ∑ d ∈ Finset.Icc 1 M, r ^ d ≤ r / (r - 1) * r ^ M := by
    have hIcc : insert 0 (Finset.Icc 1 M) = Finset.range (M + 1) := by
      ext d; simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_range]; omega
    have hs := Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 M) (f := fun d ↦ r ^ d)
    rw [hIcc, pow_zero] at hs
    rw [show ∑ d ∈ Finset.Icc 1 M, r ^ d = (∑ d ∈ Finset.range (M + 1), r ^ d) - 1 by linarith,
      geom_sum_eq hr.ne', show r / (r - 1) * r ^ M = r ^ (M + 1) / (r - 1) by rw [pow_succ']; ring]
    have hsub : 0 < r - 1 := by linarith
    rw [show (r ^ (M + 1) - 1) / (r - 1) - 1 = (r ^ (M + 1) - 1 - (r - 1)) / (r - 1) by
      field_simp [hsub.ne']]
    exact div_le_div_of_nonneg_right (by linarith) hsub.le
  have hsub : N.properDivisors ⊆ Finset.Icc 1 M := fun d hd ↦ by
    obtain ⟨k, hk1, hN_eq⟩ := (Nat.mem_properDivisors_iff_exists hN0).mp hd
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 ↦ hN0 (by simp [hN_eq, h0]),
      (Nat.le_div_iff_mul_le (by norm_num)).mpr (by rw [hN_eq]; nlinarith)⟩
  have hsum1 : ((∑ d ∈ N.properDivisors, d * {P : Place Fq K | P.degree = d}.ncard : ℕ) : ℝ) ≤
      ∑ d ∈ Finset.Icc 1 M, (q ^ d + 1 + 2 * g * (Real.sqrt q) ^ d) := by
    rw [Nat.cast_sum]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _).trans
      (Finset.sum_le_sum fun d hd ↦ ?_)
    rw [Nat.cast_mul, show (Real.sqrt q) ^ d = q ^ ((d : ℝ) / 2) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq0]; congr 1; ring]
    exact mul_ncard_places_degree_le hK hex (Finset.mem_Icc.mp hd).1
  have hMN : (M : ℝ) ≤ (N : ℝ) / 2 := by
    have : (2 : ℝ) * (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.mul_div_le N 2
    linarith
  have hqM : q ^ M ≤ q ^ ((N : ℝ) / 2) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) hMN
  have hsqM : (Real.sqrt q) ^ M ≤ q ^ ((N : ℝ) / 2) :=
    (pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (by nlinarith [Real.mul_self_sqrt hq0, Real.sqrt_nonneg q]) M).trans hqM
  have hM_le : (M : ℝ) ≤ q ^ ((N : ℝ) / 2) :=
    (show (M : ℝ) ≤ (2 : ℝ) ^ (M : ℝ) by
      rw [Real.rpow_natCast]; exact_mod_cast Nat.lt_two_pow_self.le).trans
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hMN).trans
        (Real.rpow_le_rpow (by norm_num) hq2 (by positivity)))
  have hsplit : ∑ d ∈ Finset.Icc 1 M, (q ^ d + 1 + 2 * g * (Real.sqrt q) ^ d) =
      (∑ d ∈ Finset.Icc 1 M, q ^ d) + (M : ℝ) +
        2 * g * ∑ d ∈ Finset.Icc 1 M, (Real.sqrt q) ^ d := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  have h1 : ∑ d ∈ Finset.Icc 1 M, q ^ d ≤ c₁ * q ^ ((N : ℝ) / 2) :=
    (hgeom (by linarith)).trans (mul_le_mul hq_rat hqM (pow_nonneg hq0 M) hc₁)
  have h2 : ∑ d ∈ Finset.Icc 1 M, (Real.sqrt q) ^ d ≤ c₂ * q ^ ((N : ℝ) / 2) :=
    (hgeom (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith))).trans
      (mul_le_mul hsq_rat hsqM (pow_nonneg (Real.sqrt_nonneg _) M) hc₂)
  linarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * g)]

/-- **General small-degree place bound (valid for every finite field $\mathbb{F}_q$, $q \ge 2$)**:
$\sum_{d \mid N, d < N} d B_d \le (3 + 10g)\, q^{N/2}$. -/
theorem sum_properDivisors_weightedPlaceCount_le_general (hK : IsFunctionField Fq K)
    (hex : IsIntegrallyClosedIn Fq K) (N : ℕ) :
    ((∑ d ∈ N.properDivisors, d * {P : Place Fq K | P.degree = d}.ncard : ℕ) : ℝ) ≤
      (3 + 10 * (genus Fq K : ℝ)) * (Nat.card Fq : ℝ) ^ ((N : ℝ) / 2) := by
  have hq2 : (2 : ℝ) ≤ (Nat.card Fq : ℝ) := by exact_mod_cast Finite.one_lt_card (α := Fq)
  have hsq : (7 / 5 : ℝ) ≤ Real.sqrt (Nat.card Fq : ℝ) :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  linarith [sum_properDivisors_bound_of_constants hK hex (c₁ := 2) (c₂ := 5) (by norm_num)
    (by norm_num) (by rw [div_le_iff₀ (by linarith)]; linarith)
    (by rw [div_le_iff₀ (by linarith)]; linarith) N]

/-- **Small-degree place bound** for $q \ge 3$:
$\sum_{d \mid N, d < N} d B_d \le (3 + 8g)\, q^{N/2}$. -/
theorem sum_properDivisors_weightedPlaceCount_le (hK : IsFunctionField Fq K)
    (hex : IsIntegrallyClosedIn Fq K) (hq3 : 3 ≤ Nat.card Fq) (N : ℕ) :
    ((∑ d ∈ N.properDivisors, d * {P : Place Fq K | P.degree = d}.ncard : ℕ) : ℝ) ≤
      (3 + 8 * (genus Fq K : ℝ)) * (Nat.card Fq : ℝ) ^ ((N : ℝ) / 2) := by
  have hq3R : (3 : ℝ) ≤ (Nat.card Fq : ℝ) := by exact_mod_cast hq3
  have hsq : (3 / 2 : ℝ) ≤ Real.sqrt (Nat.card Fq : ℝ) :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hb := sum_properDivisors_bound_of_constants hK hex (c₁ := 3 / 2) (c₂ := 4) (by norm_num)
    (by norm_num) (by rw [div_le_iff₀ (by linarith)]; linarith)
    (by rw [div_le_iff₀ (by linarith)]; linarith) N
  have hnn : 0 ≤ (Nat.card Fq : ℝ) ^ ((N : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
  linarith

/-- Degree-$N$ place count bound on the full curve ($q \ge 3$):
$|N B_N - q^N| \le (10g + 4)\, q^{N/2}$. -/
theorem abs_mul_ncard_places_degree_sub_pow_le (hK : IsFunctionField Fq K)
    (hex : IsIntegrallyClosedIn Fq K) (hq3 : 3 ≤ Nat.card Fq) {N : ℕ} (hN : 1 ≤ N) :
    |(N : ℝ) * ({P : Place Fq K | P.degree = N}.ncard : ℝ) - (Nat.card Fq : ℝ) ^ N| ≤
      (10 * (genus Fq K : ℝ) + 4) * (Nat.card Fq : ℝ) ^ ((N : ℝ) / 2) := by
  have hq3R : (3 : ℝ) ≤ (Nat.card Fq : ℝ) := by exact_mod_cast hq3
  have hdecomp : weightedPlaceCount Fq K N =
      N * {P : Place Fq K | P.degree = N}.ncard +
        ∑ d ∈ N.properDivisors, d * {P : Place Fq K | P.degree = d}.ncard := by
    rw [weightedPlaceCount_def, ← Nat.insert_self_properDivisors (by omega : N ≠ 0),
      Finset.sum_insert Nat.self_notMem_properDivisors]
  have hdecompR : (weightedPlaceCount Fq K N : ℝ) =
      (N : ℝ) * ({P : Place Fq K | P.degree = N}.ncard : ℝ) +
        ((∑ d ∈ N.properDivisors, d * {P : Place Fq K | P.degree = d}.ncard : ℕ) : ℝ) := by
    exact_mod_cast hdecomp
  have hw := abs_le.mp (abs_weightedPlaceCount_sub_le hK hex hN)
  have hsmall := sum_properDivisors_weightedPlaceCount_le hK hex hq3 N
  have hsmall_nn :
      0 ≤ ((∑ d ∈ N.properDivisors, d * {P : Place Fq K | P.degree = d}.ncard : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  have h1_le : (1 : ℝ) ≤ (Nat.card Fq : ℝ) ^ ((N : ℝ) / 2) := by
    rw [← Real.rpow_zero (Nat.card Fq : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by positivity)
  rw [abs_le]; constructor <;> linarith

end SmallDegreePlaces

/-! ### 3. Prime Number Theorem for function-field Hecke characters -/

section HeckePNT

variable {Fq K : Type*} [Field Fq] [Finite Fq] [Field K] [Algebra Fq K]

/-- Curve-wide degree-$N$ place sum bound for a non-norm-twist idelic Hecke character ($q \ge 3$):
$\|\sum_{\deg P = N} \xi(P)\| \le (10g + 1 + \deg \mathfrak{m}(\xi))\, q^{N/2} / N$. -/
theorem norm_sum_places_degree_heckePlaceValue_le (hK : IsFunctionField Fq K)
    (hex : IsIntegrallyClosedIn Fq K) (hq3 : 3 ≤ Nat.card Fq)
    {ξ : FunctionFieldIdeleGroup Fq K →* Circle} (hξ : IsIdelicHeckeChar hK ξ)
    (hnot : ¬ IsNormTwist Fq K ξ) {N : ℕ} (hN : 1 ≤ N) :
    ‖∑ P ∈ placesOfDegreeFinset hK N, heckePlaceValue hK ξ P‖ ≤
      (10 * (genus Fq K : ℝ) + 1 + (Divisor.degree (conductorDivisor hK ξ) : ℝ)) *
        (Nat.card Fq : ℝ) ^ ((N : ℝ) / 2) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsplit : heckeWeightedPlaceSum hK ξ N =
      (N : ℂ) * (∑ P ∈ placesOfDegreeFinset hK N, heckePlaceValue hK ξ P) +
        ∑ d ∈ N.properDivisors, (d : ℂ) *
          ∑ P ∈ placesOfDegreeFinset hK d, heckePlaceValue hK ξ P ^ (N / d) := by
    rw [heckeWeightedPlaceSum_def, ← Nat.insert_self_properDivisors (by omega : N ≠ 0),
      Finset.sum_insert Nat.self_notMem_properDivisors, Nat.div_self (by omega)]
    simp only [pow_one]
  have htail_step :
      ∑ d ∈ N.properDivisors,
          ‖(d : ℂ) * ∑ P ∈ placesOfDegreeFinset hK d, heckePlaceValue hK ξ P ^ (N / d)‖ ≤
        ((∑ d ∈ N.properDivisors, d * {P : Place Fq K | P.degree = d}.ncard : ℕ) : ℝ) := by
    rw [Nat.cast_sum]; refine Finset.sum_le_sum fun d _ ↦ ?_
    rw [norm_mul, Complex.norm_natCast, Nat.cast_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
    refine (norm_sum_le _ _).trans ?_
    calc ∑ P ∈ placesOfDegreeFinset hK d, ‖heckePlaceValue hK ξ P ^ (N / d)‖
        ≤ ∑ _P ∈ placesOfDegreeFinset hK d, (1 : ℝ) := Finset.sum_le_sum fun P _ ↦ by
          rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_heckePlaceValue_le_one hK ξ P)
      _ = ({P : Place Fq K | P.degree = d}.ncard : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_placesOfDegreeFinset]
  have htail_norm := (norm_sum_le _ _).trans
    (htail_step.trans (sum_properDivisors_weightedPlaceCount_le hK hex hq3 N))
  have hmain : ‖(N : ℂ) * ∑ P ∈ placesOfDegreeFinset hK N, heckePlaceValue hK ξ P‖ ≤
      (10 * (genus Fq K : ℝ) + 1 + (Divisor.degree (conductorDivisor hK ξ) : ℝ)) *
        (Nat.card Fq : ℝ) ^ ((N : ℝ) / 2) := by
    rw [eq_sub_of_add_eq hsplit.symm]
    linarith [norm_sub_le (heckeWeightedPlaceSum hK ξ N)
      (∑ d ∈ N.properDivisors, (d : ℂ) *
        ∑ P ∈ placesOfDegreeFinset hK d, heckePlaceValue hK ξ P ^ (N / d)),
      norm_heckeWeightedPlaceSum_le hK hex hξ hnot hN]
  rw [norm_mul, Complex.norm_natCast] at hmain
  exact (le_div_iff₀' hNpos).mpr hmain

section AffineModel

variable (O : Type*) [CommRing O] [IsDedekindDomain O] [Algebra O K] [Algebra Fq O]
  [IsScalarTower Fq O K] [IsFractionRing O K]

/-- Set of nonzero prime ideals $\mathfrak{p}$ of $\mathcal{O}$ not dividing $\mathfrak{f}$ with
$\mathcal{N}(\mathfrak{p}) = q^N$. -/
def coprimePrimeIdealsOfNormPow (f : Ideal O) (N : ℕ) : Set (HeightOneSpectrum O) :=
  {p : HeightOneSpectrum O | ¬ f ≤ p.asIdeal ∧ Ideal.absNorm p.asIdeal = Nat.card Fq ^ N}

omit [Field Fq] [Finite Fq] [Algebra Fq O] in
lemma coprimePrimeIdealsOfNormPow_def (f : Ideal O) (N : ℕ) :
    coprimePrimeIdealsOfNormPow (Fq := Fq) O f N =
      {p : HeightOneSpectrum O |
        ¬ f ≤ p.asIdeal ∧ Ideal.absNorm p.asIdeal = Nat.card Fq ^ N} := rfl

omit [Field Fq] [Finite Fq] [Algebra Fq O] in
@[simp, grind =] lemma mem_coprimePrimeIdealsOfNormPow_iff {f : Ideal O} {N : ℕ}
    {p : HeightOneSpectrum O} :
    p ∈ coprimePrimeIdealsOfNormPow (Fq := Fq) O f N ↔
      ¬ f ≤ p.asIdeal ∧ Ideal.absNorm p.asIdeal = Nat.card Fq ^ N := Iff.rfl

theorem finite_coprimePrimeIdealsOfNormPow (hK : IsFunctionField Fq K) (f : Ideal O) (N : ℕ) :
    (coprimePrimeIdealsOfNormPow (Fq := Fq) O f N).Finite := by
  have hsub : {P : Place Fq K | P.degree = N} ⊆ {P : Place Fq K | P.degree ≤ N} :=
    fun _ hP ↦ hP.le
  have _ : Finite {P : Place Fq K | P.degree = N} :=
    ((Place.finite_setOf_degree_le hK N).subset hsub).to_subtype
  exact Finite.of_injective
    (fun p : coprimePrimeIdealsOfNormPow (Fq := Fq) O f N ↦
      (⟨Place.ofPrime Fq K p.val, Nat.pow_right_injective Finite.one_lt_card
        ((absNorm_prime_eq_pow_degree O K hK p.val).symm.trans p.property.2)⟩ :
        {P : Place Fq K | P.degree = N}))
    fun _ _ h ↦ Subtype.ext (Place.ofPrime_injective Fq K (congrArg Subtype.val h))

/-- A prime ideal $\mathfrak{p} \nmid \mathfrak{f}$ packaged as an element of
`coprimeFracIdeals O K f`. -/
noncomputable def coprimePrimeIdealAsUnit {f : Ideal O} {p : HeightOneSpectrum O}
    (hfp : ¬ f ≤ p.asIdeal) : coprimeFracIdeals O K f :=
  ⟨Units.mk0 (p.asIdeal : FractionalIdeal O⁰ K) (FractionalIdeal.coeIdeal_ne_zero.mpr p.ne_bot),
    fun q hq ↦ by
      rw [Units.val_mk0, FractionalIdeal.count_maximal_coprime K q (by rintro rfl; exact hfp hq)]⟩

lemma coprimePrimeIdealAsUnit_def {f : Ideal O} {p : HeightOneSpectrum O}
    (hfp : ¬ f ≤ p.asIdeal) :
    (coprimePrimeIdealAsUnit (K := K) O hfp).val =
      Units.mk0 (p.asIdeal : FractionalIdeal O⁰ K)
        (FractionalIdeal.coeIdeal_ne_zero.mpr p.ne_bot) := rfl

private lemma ncard_primes_ge_eq_idealOmega {f : Ideal O} (hf : f ≠ ⊥) :
    {p : HeightOneSpectrum O | f ≤ p.asIdeal}.ncard = idealOmega f := by
  rw [idealOmega_of_ne_bot hf, ← Nat.card_coe_set_eq]
  exact Nat.card_congr
    { toFun := fun p ↦ ⟨p.val.asIdeal, p.val.isPrime, Ideal.dvd_iff_le.mpr p.property⟩
      invFun := fun P ↦ ⟨⟨P.val, P.property.1, fun hbot ↦ hf (by
        have hdvd := P.property.2; rw [hbot, ← Ideal.zero_eq_bot] at hdvd; exact zero_dvd_iff.mp
            hdvd)⟩,
        Ideal.dvd_iff_le.mp P.property.2⟩
      left_inv := fun _ ↦ Subtype.ext (HeightOneSpectrum.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }

/-- Conductor degree bound for an idelic Hecke character whose finite conductor divides a nonzero
ideal $\mathfrak{f} \subseteq \mathcal{O}$:
$\deg \mathfrak{m}(\xi) \le \frac{\log \mathcal{N}(\mathfrak{f})}{\log q} +
\sum_{w \in S_\infty} c_w(\xi)\, d_w$. -/
theorem degree_conductorDivisor_le_log_absNorm_add [Algebra.FiniteType Fq O]
    (hK : IsFunctionField Fq K) {f : Ideal O} (hf : f ≠ ⊥)
    {ξ : FunctionFieldIdeleGroup Fq K →* Circle} (hξ : Continuous ξ)
    (hdvd : finiteConductor hK O ξ ∣ f) :
    (Divisor.degree (conductorDivisor hK ξ) : ℝ) ≤
      Real.log (Ideal.absNorm f : ℝ) / Real.log (Nat.card Fq : ℝ) +
        ∑ w ∈ infinitePlacesFinset Fq K O hK,
          (localConductorExp hK ξ w : ℝ) * (w.degree : ℝ) := by
  classical
  let Sf := (finite_primes_ge O hf).toFinset
  let Sinf := infinitePlacesFinset Fq K O hK
  have hle := Ideal.dvd_iff_le.mp hdvd
  have hunram : ∀ P ∉ Sf.image (Place.ofPrime Fq K) ∪ Sinf, localConductorExp hK ξ P = 0 :=
    fun P hPS ↦ by
      by_cases hinf : P ∈ Sinf
      · exact absurd (Finset.mem_union_right _ hinf) hPS
      · have hnot : P ∉ infinitePlaces Fq K O :=
          fun h ↦ hinf ((mem_infinitePlacesFinset_iff Fq K O hK).mpr h)
        rw [infinitePlaces_eq_compl_range_ofPrime Fq K O, Set.mem_compl_iff, not_not] at hnot
        obtain ⟨p, rfl⟩ := hnot; by_contra hne
        exact hPS (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset
          _).mpr (hle.trans ((finiteConductor_le_prime_iff hK O hξ p).mpr hne)))))
  have hdisj : Disjoint (Sf.image (Place.ofPrime Fq K)) Sinf := by
    rw [Finset.disjoint_left]; rintro _ hp hw; obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hp
    exact ((infinitePlaces_eq_compl_range_ofPrime Fq K O ▸
      (mem_infinitePlacesFinset_iff Fq K O hK).mp hw)) ⟨p, rfl⟩
  have hdeg := degree_conductorDivisor hK hξ hunram
  rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ Place.ofPrime_injective Fq K h)]
    at hdeg
  have hdegR : (Divisor.degree (conductorDivisor hK ξ) : ℝ) =
      (∑ p ∈ Sf, (localConductorExp hK ξ (Place.ofPrime Fq K p) : ℝ) *
          ((Place.ofPrime Fq K p).degree : ℝ)) +
        ∑ w ∈ Sinf, (localConductorExp hK ξ w : ℝ) * (w.degree : ℝ) := by exact_mod_cast hdeg
  rw [hdegR]
  have hq_gt1 : (1 : ℝ) < (Nat.card Fq : ℝ) := by exact_mod_cast Finite.one_lt_card (α := Fq)
  let E := ∑ p ∈ Sf, localConductorExp hK ξ (Place.ofPrime Fq K p) * (Place.ofPrime Fq K p).degree
  have hfin_le : (E : ℝ) ≤ Real.log (Ideal.absNorm f : ℝ) / Real.log (Nat.card Fq : ℝ) := by
    rw [le_div_iff₀ (Real.log_pos hq_gt1), ← Real.log_pow, ← Nat.cast_pow]
    have hprod_dvd : (∏ p ∈ Sf, p.asIdeal ^ localConductorExp hK ξ (Place.ofPrime Fq K p)) ∣ f := by
      refine dvd_trans ?_ hdvd
      rw [finiteConductor_def, finprod_eq_prod_of_mulSupport_subset _ (s := Sf)]
      exact fun p hp ↦ Finset.mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr
        (hle.trans ((finiteConductor_le_prime_iff hK O hξ p).mpr
          fun h0 ↦ hp (by dsimp only; rw [h0, pow_zero]))))
    obtain ⟨J, hJ⟩ := hprod_dvd
    have hJ_pos : 0 < Ideal.absNorm J := by
      have hJ_ne : J ≠ ⊥ := fun h0 ↦ hf (by rw [hJ, h0, Ideal.mul_bot])
      rw [← associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hJ_ne),
        map_multiset_prod]
      refine Multiset.prod_pos fun n hn ↦ ?_
      obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp hn
      have hpr := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
      rw [absNorm_prime_eq_pow_degree O K hK ⟨P, Ideal.isPrime_of_prime hpr, hpr.ne_zero⟩]
      exact pow_pos (Nat.card_pos (α := Fq)) _
    have hpow_norm : Nat.card Fq ^ E =
        Ideal.absNorm (∏ p ∈ Sf, p.asIdeal ^ localConductorExp hK ξ (Place.ofPrime Fq K p)) := by
      rw [map_prod, Finset.prod_congr rfl fun p _ ↦ by
        rw [map_pow, absNorm_prime_eq_pow_degree O K hK p, ← pow_mul, mul_comm],
        ← Finset.prod_pow_eq_pow_sum]
    have hle_norm : Nat.card Fq ^ E ≤ Ideal.absNorm f := by
      rw [hpow_norm, hJ, map_mul]; exact Nat.le_mul_of_pos_right _ hJ_pos
    exact Real.log_le_log (by exact_mod_cast pow_pos (Nat.card_pos (α := Fq)) E)
      (by exact_mod_cast hle_norm)
  have hE_cast : (E : ℝ) = ∑ p ∈ Sf, (localConductorExp hK ξ (Place.ofPrime Fq K p) : ℝ) *
      ((Place.ofPrime Fq K p).degree : ℝ) := by exact_mod_cast (rfl : E = _)
  linarith

private lemma norm_sum_coprimePrimeIdeals_sub_sum_places_le [Algebra.FiniteType Fq O]
    (hK : IsFunctionField Fq K) {f : Ideal O} (hf : f ≠ ⊥)
    (g : Place Fq K → ℂ) (hg : ∀ P, ‖g P‖ ≤ 1) (N : ℕ) :
    ‖(∑ p ∈ (finite_coprimePrimeIdealsOfNormPow (Fq := Fq) O hK f N).toFinset,
        g (Place.ofPrime Fq K p)) - (∑ P ∈ placesOfDegreeFinset hK N, g P)‖ ≤
      ((infinitePlaces Fq K O).ncard : ℝ) + (idealOmega f : ℝ) := by
  classical
  let P_N := placesOfDegreeFinset hK N
  let C_N := (finite_coprimePrimeIdealsOfNormPow (Fq := Fq) O hK f N).toFinset
  have himg_sub : C_N.image (Place.ofPrime Fq K) ⊆ P_N := fun P hP ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hP; rw [mem_placesOfDegreeFinset_iff]
    exact Nat.pow_right_injective Finite.one_lt_card
      ((absNorm_prime_eq_pow_degree O K hK p).symm.trans ((Set.Finite.mem_toFinset _).mp hp).2)
  rw [← Finset.sum_image (f := g) (fun _ _ _ _ h ↦ Place.ofPrime_injective Fq K h),
    show (∑ P ∈ C_N.image (Place.ofPrime Fq K), g P) - ∑ P ∈ P_N, g P =
      -(∑ P ∈ P_N \ C_N.image (Place.ofPrime Fq K), g P) by rw [← Finset.sum_sdiff himg_sub]; ring,
    norm_neg]
  have hnorm_card : ‖∑ P ∈ P_N \ C_N.image (Place.ofPrime Fq K), g P‖ ≤
      ((P_N \ C_N.image (Place.ofPrime Fq K)).card : ℝ) :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun P _ ↦ hg P).trans (by simp))
  refine hnorm_card.trans ?_
  have hsdiff_sub : P_N \ C_N.image (Place.ofPrime Fq K) ⊆
      infinitePlacesFinset Fq K O hK ∪
        (finite_primes_ge O hf).toFinset.image (Place.ofPrime Fq K) := fun P hP ↦ by
    obtain ⟨hPN, hnotC⟩ := Finset.mem_sdiff.mp hP
    have hdeg := (mem_placesOfDegreeFinset_iff hK).mp hPN
    by_cases hinf : P ∈ infinitePlacesFinset Fq K O hK
    · exact Finset.mem_union_left _ hinf
    · have hnotinf : P ∉ infinitePlaces Fq K O :=
        fun h ↦ hinf ((mem_infinitePlacesFinset_iff Fq K O hK).mpr h)
      rw [infinitePlaces_eq_compl_range_ofPrime Fq K O, Set.mem_compl_iff, not_not] at hnotinf
      obtain ⟨p, rfl⟩ := hnotinf
      have hfp : f ≤ p.asIdeal := by_contra fun hnfp ↦ hnotC (Finset.mem_image_of_mem _
        ((Set.Finite.mem_toFinset _).mpr
          ⟨hnfp, (absNorm_prime_eq_pow_degree O K hK p).trans (hdeg ▸ rfl)⟩))
      exact Finset.mem_union_right _
        (Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).mpr hfp))
  have hcard_le : (P_N \ C_N.image (Place.ofPrime Fq K)).card ≤
      (infinitePlaces Fq K O).ncard + idealOmega f :=
    (Finset.card_le_card hsdiff_sub).trans ((Finset.card_union_le _ _).trans
      ((Nat.add_le_add_left Finset.card_image_le _).trans (by
        rw [infinitePlacesFinset_def,
          ← Set.ncard_eq_toFinset_card _ (infinitePlaces_finite Fq K O hK),
          ← Set.ncard_eq_toFinset_card _ (finite_primes_ge O hf),
          ncard_primes_ge_eq_idealOmega O hf])))
  exact_mod_cast hcard_le

/-- **Prime Number Theorem for idelic Hecke characters on an affine model ( (i),
intrinsic conductor form)**:
$\|\sum_{\mathfrak{p} \nmid \mathfrak{f},\,\mathcal{N}(\mathfrak{p}) = q^N}
\chi_{\mathrm{Hecke}}(\mathfrak{p})\| \le
(10g + 1 + \deg \mathfrak{m}(\xi))\, q^{N/2} / N + t + \omega(\mathfrak{f})$. -/
theorem norm_sum_coprimePrimeIdealsOfNormPow_heckeIdealCharOfIdelic_le [Algebra.FiniteType Fq O]
    (hK : IsFunctionField Fq K) (hex : IsIntegrallyClosedIn Fq K) (hq3 : 3 ≤ Nat.card Fq)
    {f : Ideal O} (hf : f ≠ ⊥) {ξ : FunctionFieldIdeleGroup Fq K →* Circle}
    (hξ : IsIdelicHeckeChar hK ξ) (hnot : ¬ IsNormTwist Fq K ξ)
    (hdvd : finiteConductor hK O ξ ∣ f) {N : ℕ} (hN : 1 ≤ N) :
    let hle : f ≤ finiteConductor hK O ξ := Ideal.dvd_iff_le.mp hdvd
    ‖∑ p ∈ (finite_coprimePrimeIdealsOfNormPow (Fq := Fq) O hK f N).toFinset.attach,
        ((heckeIdealCharOfIdelic hK O ξ
          (coprimePrimeIdealAsUnit (K := K) O
            (fun hcp ↦ ((Set.Finite.mem_toFinset _).mp p.property).1
                (hle.trans hcp))) : Circle) : ℂ)‖ ≤
      (10 * (genus Fq K : ℝ) + 1 + (Divisor.degree (conductorDivisor hK ξ) : ℝ)) *
        (Nat.card Fq : ℝ) ^ ((N : ℝ) / 2) / (N : ℝ) +
        ((infinitePlaces Fq K O).ncard : ℝ) + (idealOmega f : ℝ) := by
  intro hle
  let C_N := (finite_coprimePrimeIdealsOfNormPow (Fq := Fq) O hK f N).toFinset
  have hsum_eq : (∑ p ∈ C_N.attach, ((heckeIdealCharOfIdelic hK O ξ
        (coprimePrimeIdealAsUnit (K := K) O
          (fun hcp ↦ ((Set.Finite.mem_toFinset _).mp p.property).1
              (hle.trans hcp))) : Circle) : ℂ)) =
      ∑ p ∈ C_N, heckePlaceValue hK ξ (Place.ofPrime Fq K p) := by
    rw [← Finset.sum_attach C_N (fun p ↦ heckePlaceValue hK ξ (Place.ofPrime Fq K p))]
    exact Finset.sum_congr rfl fun p _ ↦
      (heckePlaceValue_ofPrime_eq_heckeIdealCharOfIdelic hK O hξ.continuous p.val
        (fun hcp ↦ ((Set.Finite.mem_toFinset _).mp p.property).1 (hle.trans hcp))).symm
  rw [hsum_eq]
  have htri := norm_add_le
    ((∑ p ∈ C_N, heckePlaceValue hK ξ (Place.ofPrime Fq K p)) -
      ∑ P ∈ placesOfDegreeFinset hK N, heckePlaceValue hK ξ P)
    (∑ P ∈ placesOfDegreeFinset hK N, heckePlaceValue hK ξ P)
  rw [sub_add_cancel] at htri
  linarith [norm_sum_coprimePrimeIdeals_sub_sum_places_le O hK hf (heckePlaceValue hK ξ)
    (norm_heckePlaceValue_le_one hK ξ) N,
    norm_sum_places_degree_heckePlaceValue_le hK hex hq3 hξ hnot hN]

/-- **Prime Number Theorem for unitary Hecke characters modulo $\mathfrak{f}$
( (i))**:
$\|\sum_{\mathfrak{p} \nmid \mathfrak{f},\,\mathcal{N}(\mathfrak{p}) = q^N} \chi_I(\mathfrak{p})\|
\le (10g + 3 + \log_q \mathcal{N}(\mathfrak{f}) + c_\infty)\, q^{N/2} / N + t +
\omega(\mathfrak{f})$. -/
theorem norm_sum_coprimePrimeIdealsOfNormPow_heckeChar_le [Algebra.FiniteType Fq O]
    (hK : IsFunctionField Fq K) (hex : IsIntegrallyClosedIn Fq K) (hq3 : 3 ≤ Nat.card Fq)
    {f : Ideal O} (hf : f ≠ ⊥) (χ_I : coprimeFracIdeals O K f →* Circle)
    {ξ : FunctionFieldIdeleGroup Fq K →* Circle} (hξ : IsIdelicHeckeChar hK ξ)
    (hnot : ¬ IsNormTwist Fq K ξ) (hdvd : finiteConductor hK O ξ ∣ f)
    (hχ_eq : ∀ I : coprimeFracIdeals O K f,
      heckeIdealCharOfIdelic hK O ξ
        ⟨I.val, fun p hp ↦ I.property p ((Ideal.dvd_iff_le.mp hdvd).trans hp)⟩ = χ_I I)
    {c_inf : ℝ} (hdeg_le : (Divisor.degree (conductorDivisor hK ξ) : ℝ) ≤
      Real.log (Ideal.absNorm f : ℝ) / Real.log (Nat.card Fq : ℝ) + c_inf)
    {N : ℕ} (hN : 1 ≤ N) :
    ‖∑ p ∈ (finite_coprimePrimeIdealsOfNormPow (Fq := Fq) O hK f N).toFinset.attach,
        ((χ_I (coprimePrimeIdealAsUnit (K := K) O
          ((Set.Finite.mem_toFinset _).mp p.property).1) : Circle) : ℂ)‖ ≤
      (10 * (genus Fq K : ℝ) + 3 +
          Real.log (Ideal.absNorm f : ℝ) / Real.log (Nat.card Fq : ℝ) + c_inf) *
        (Nat.card Fq : ℝ) ^ ((N : ℝ) / 2) / (N : ℝ) +
        ((infinitePlaces Fq K O).ncard : ℝ) + (idealOmega f : ℝ) := by
  have hsum_congr :
      (∑ p ∈ (finite_coprimePrimeIdealsOfNormPow (Fq := Fq) O hK f N).toFinset.attach,
        ((χ_I (coprimePrimeIdealAsUnit (K := K) O
          ((Set.Finite.mem_toFinset _).mp p.property).1) : Circle) : ℂ)) =
      ∑ p ∈ (finite_coprimePrimeIdealsOfNormPow (Fq := Fq) O hK f N).toFinset.attach,
        ((heckeIdealCharOfIdelic hK O ξ (coprimePrimeIdealAsUnit (K := K) O
          (fun hcp ↦ ((Set.Finite.mem_toFinset _).mp p.property).1
            ((Ideal.dvd_iff_le.mp hdvd).trans hcp))) : Circle) : ℂ) :=
    Finset.sum_congr rfl fun p _ ↦ by
      rw [← hχ_eq (coprimePrimeIdealAsUnit (K :=
          K) O ((Set.Finite.mem_toFinset _).mp p.property).1)]; rfl
  rw [hsum_congr]
  have hint := norm_sum_coprimePrimeIdealsOfNormPow_heckeIdealCharOfIdelic_le O hK hex hq3 hf hξ
    hnot hdvd hN
  have hdiv : (10 * (genus Fq K : ℝ) + 1 + (Divisor.degree (conductorDivisor hK ξ) : ℝ)) *
      (Nat.card Fq : ℝ) ^ ((N : ℝ) / 2) / (N : ℝ) ≤
      (10 * (genus Fq K : ℝ) + 3 +
          Real.log (Ideal.absNorm f : ℝ) / Real.log (Nat.card Fq : ℝ) + c_inf) *
        (Nat.card Fq : ℝ) ^ ((N : ℝ) / 2) / (N : ℝ) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (Nat.cast_nonneg N)
  linarith

/-- **Prime Number Theorem for prime ideals coprime to $\mathfrak{f}$ ( (ii))**:
$|\#\{\mathfrak{p} \nmid \mathfrak{f}: \mathcal{N}(\mathfrak{p}) = q^N\} - q^N / N| \le
(10g + 4)\, q^{N/2} / N + t + \omega(\mathfrak{f})$. -/
theorem abs_ncard_coprimePrimeIdealsOfNormPow_sub_le [Algebra.FiniteType Fq O]
    (hK : IsFunctionField Fq K) (hex : IsIntegrallyClosedIn Fq K) (hq3 : 3 ≤ Nat.card Fq)
    {f : Ideal O} (hf : f ≠ ⊥) {N : ℕ} (hN : 1 ≤ N) :
    |((coprimePrimeIdealsOfNormPow (Fq := Fq) O f N).ncard : ℝ) -
        (Nat.card Fq : ℝ) ^ N / (N : ℝ)| ≤
      (10 * (genus Fq K : ℝ) + 4) * (Nat.card Fq : ℝ) ^ ((N : ℝ) / 2) / (N : ℝ) +
        ((infinitePlaces Fq K O).ncard : ℝ) + (idealOmega f : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hcurve : |({P : Place Fq K | P.degree = N}.ncard : ℝ) -
      (Nat.card Fq : ℝ) ^ N / (N : ℝ)| ≤
      (10 * (genus Fq K : ℝ) + 4) * (Nat.card Fq : ℝ) ^ ((N : ℝ) / 2) / (N : ℝ) := by
    rw [show ({P : Place Fq K | P.degree = N}.ncard : ℝ) - (Nat.card Fq : ℝ) ^ N / (N : ℝ) =
        ((N : ℝ) * ({P : Place Fq K | P.degree = N}.ncard : ℝ) - (Nat.card Fq : ℝ) ^ N) /
          (N : ℝ) by field_simp [hNpos.ne'], abs_div, abs_of_pos hNpos]
    exact div_le_div_of_nonneg_right (abs_mul_ncard_places_degree_sub_pow_le hK hex hq3 hN)
      hNpos.le
  have hdiff := norm_sum_coprimePrimeIdeals_sub_sum_places_le O hK hf (fun _ ↦ (1 : ℂ))
    (fun _ ↦ by simp) N
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hdiff
  rw [← Set.ncard_eq_toFinset_card _ (finite_coprimePrimeIdealsOfNormPow (Fq := Fq) O hK f N),
    card_placesOfDegreeFinset hK N] at hdiff
  have hdiff_R : |((coprimePrimeIdealsOfNormPow (Fq := Fq) O f N).ncard : ℝ) -
      ({P : Place Fq K | P.degree = N}.ncard : ℝ)| ≤
      ((infinitePlaces Fq K O).ncard : ℝ) + (idealOmega f : ℝ) := by
    rwa [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] at hdiff
  have htri := abs_add_le
    (((coprimePrimeIdealsOfNormPow (Fq := Fq) O f N).ncard : ℝ) -
      ({P : Place Fq K | P.degree = N}.ncard : ℝ))
    (({P : Place Fq K | P.degree = N}.ncard : ℝ) - (Nat.card Fq : ℝ) ^ N / (N : ℝ))
  rw [sub_add_sub_cancel] at htri; linarith

end AffineModel

end HeckePNT

/-! ### 4. Concrete non-vacuity witnesses on $\mathbb{F}_3(X)$ -/

section NonVacuityWitnesses

@[local instance] private lemma fact_prime_three_pnt : Fact (Nat.Prime 3) := ⟨by decide⟩

private lemma idealOmega_and_absNorm_span_X_zmod3 :
    idealOmega (Ideal.span ({Polynomial.X} : Set (ZMod 3)[X])) = 1 ∧
      Ideal.absNorm (Ideal.span ({Polynomial.X} : Set (ZMod 3)[X])) = 3 := by
  have hf_ne : (Ideal.span ({Polynomial.X} : Set (ZMod 3)[X])) ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.mpr Polynomial.X_ne_zero
  have hip : (Ideal.span ({Polynomial.X} : Set (ZMod 3)[X])).IsPrime :=
    (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.irreducible_X.prime
  have hpr : Prime (Ideal.span ({Polynomial.X} : Set (ZMod 3)[X])) :=
    Ideal.prime_of_isPrime hf_ne hip
  refine ⟨by rw [idealOmega_eq_card_normalizedFactors hf_ne,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hpr.irreducible, normalize_eq]
             simp, ?_⟩
  let pX : HeightOneSpectrum (ZMod 3)[X] := ⟨Ideal.span {Polynomial.X}, hip, hf_ne⟩
  have h := absNorm_prime_eq_pow_degree (ZMod 3)[X] (RatFunc (ZMod 3))
    (IsFunctionField.ratFunc (ZMod 3)) pX
  have hdegX : (Place.ofPrime (ZMod 3) (RatFunc (ZMod 3)) pX).degree = 1 := by
    rw [Place.degree_ofPrime_eq_natDegree pX rfl, Polynomial.natDegree_X]
  simpa [pX, hdegX, Nat.card_zmod] using h

private lemma zmod3_unit_cases (u : (ZMod 3)ˣ) : (u : ZMod 3) = 1 ∨ (u : ZMod 3) = 2 := by
  have h0 : (u : ZMod 3) ≠ 0 := u.ne_zero
  generalize (u : ZMod 3) = x at h0 ⊢; fin_cases x
  · exact absurd rfl h0
  · exact Or.inl rfl
  · exact Or.inr rfl

private noncomputable def signCharZMod3 : (ZMod 3)ˣ →* Circle where
  toFun u := if (u : ZMod 3) = 1 then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    rcases zmod3_unit_cases a with ha | ha <;> rcases zmod3_unit_cases b with hb | hb <;>
      simp [Units.val_mul, ha, hb, (by decide : (2 : ZMod 3) * 2 = 1),
        (by decide : (2 : ZMod 3) ≠ 1)]

private lemma exists_unit_of_toPrincipalIdeal_eq_one {O K : Type*} [CommRing O] [IsDomain O]
    [Field K] [Algebra O K] [IsFractionRing O K] {γ : Kˣ} (hγ : toPrincipalIdeal O K γ = 1) :
    ∃ u : Oˣ, Units.map (algebraMap O K).toMonoidHom u = γ := by
  have hspan : FractionalIdeal.spanSingleton O⁰ (γ : K) = FractionalIdeal.spanSingleton O⁰ 1 := by
    simpa [toPrincipalIdeal_eq_iff] using hγ
  obtain ⟨u, hu⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp hspan.symm
  exact ⟨u, Units.ext (by rwa [Units.smul_def, Algebra.smul_def, mul_one] at hu)⟩

private noncomputable def ϖInftyZMod3 : (Place.infty (ZMod 3)).Completionˣ :=
  Units.map (Place.infty (ZMod 3)).completionEmbedding.toMonoidHom
    (Units.mk0 (RatFunc.X : RatFunc (ZMod 3)) RatFunc.X_ne_zero)⁻¹

private lemma ord_ϖInftyZMod3 :
    (Place.infty (ZMod 3)).completionPlace.ord
      (ϖInftyZMod3 : (Place.infty (ZMod 3)).Completion) = 1 := by
  change (Place.infty (ZMod 3)).completionPlace.ord
    ((Place.infty (ZMod 3)).completionEmbedding ((RatFunc.X : RatFunc (ZMod 3))⁻¹)) = 1
  rw [(Place.infty (ZMod 3)).ord_completionEmbedding, Place.ord_infty, RatFunc.intDegree_inv,
    RatFunc.intDegree_X]; omega

private lemma natCard_res_infty_zmod3 :
    let _ := isNonarchimedeanLocalField_completion (IsFunctionField.ratFunc (ZMod 3))
      (Place.infty (ZMod 3))
    Nat.card 𝓀[(Place.infty (ZMod 3)).Completion] = 3 := by
  dsimp only
  let _ := isNonarchimedeanLocalField_completion (IsFunctionField.ratFunc (ZMod 3))
    (Place.infty (ZMod 3))
  rw [natCard_residueField_completion (IsFunctionField.ratFunc (ZMod 3)) (Place.infty (ZMod 3)),
    Place.degree_infty, Nat.card_zmod, pow_one]

private lemma neg_one_ne_one_infty_zmod3 :
    (-1 : (Place.infty (ZMod 3)).Completion) ≠ 1 := fun heq ↦ by
  have h2 : (Place.infty (ZMod 3)).completionEmbedding
      (algebraMap (ZMod 3) (RatFunc (ZMod 3)) 2) =
      (Place.infty (ZMod 3)).completionEmbedding (algebraMap (ZMod 3) (RatFunc (ZMod 3)) 0) := by
    simp only [map_ofNat, map_zero]; linear_combination -heq
  have hZ := (algebraMap (ZMod 3) (RatFunc (ZMod 3))).injective
    ((Place.infty (ZMod 3)).completionEmbedding.injective h2)
  revert hZ; decide

private noncomputable def ωInftyZMod3 :
    let _ := isNonarchimedeanLocalField_completion (IsFunctionField.ratFunc (ZMod 3))
      (Place.infty (ZMod 3))
    rootsOfUnity (Nat.card 𝓀[(Place.infty (ZMod 3)).Completion] - 1)
      (Place.infty (ZMod 3)).Completion →* Circle := by
  classical
  let _ := isNonarchimedeanLocalField_completion (IsFunctionField.ratFunc (ZMod 3))
    (Place.infty (ZMod 3))
  let Pinf := Place.infty (ZMod 3)
  exact
    { toFun := fun ζ ↦ if ((ζ : Pinf.Completionˣ) : Pinf.Completion) = 1 then 1 else -1
      map_one' := by simp
      map_mul' := fun ζ₁ ζ₂ ↦ by
        have hpow (ζ : rootsOfUnity (Nat.card 𝓀[Pinf.Completion] - 1) Pinf.Completion) :
            ((ζ : Pinf.Completionˣ) : Pinf.Completion) = 1 ∨
              ((ζ : Pinf.Completionˣ) : Pinf.Completion) = -1 := by
          have hval : (((ζ : Pinf.Completionˣ) : Pinf.Completion)) ^
              (Nat.card 𝓀[Pinf.Completion] - 1) = 1 :=
            (Units.val_pow_eq_pow_val _ _).symm.trans
              (congrArg Units.val ((mem_rootsOfUnity _ _).mp ζ.property))
          have h3 : Nat.card 𝓀[Pinf.Completion] - 1 = 2 := by rw [natCard_res_infty_zmod3]
          exact sq_eq_one_iff.mp (h3 ▸ hval)
        change (if ((ζ₁ : Pinf.Completionˣ) : Pinf.Completion) *
              ((ζ₂ : Pinf.Completionˣ) : Pinf.Completion) = 1 then (1 : Circle) else -1) =
          (if ((ζ₁ : Pinf.Completionˣ) : Pinf.Completion) = 1 then (1 : Circle) else -1) *
            (if ((ζ₂ : Pinf.Completionˣ) : Pinf.Completion) = 1 then (1 : Circle) else -1)
        rcases hpow ζ₁ with h1 | h1 <;> rcases hpow ζ₂ with h2 | h2 <;>
          simp [h1, h2, ite_eq_right neg_one_ne_one_infty_zmod3] }

private noncomputable def localSignCharInftyZMod3 : (Place.infty (ZMod 3)).Completionˣ →* Circle :=
  let _ := isNonarchimedeanLocalField_completion (IsFunctionField.ratFunc (ZMod 3))
    (Place.infty (ZMod 3))
  localCharOfData (Place.infty (ZMod 3)) ϖInftyZMod3 ord_ϖInftyZMod3 ωInftyZMod3 1 0

private lemma localSignCharInftyZMod3_props :
    Continuous localSignCharInftyZMod3 ∧
      localCharConductorExp (IsFunctionField.ratFunc (ZMod 3)) (Place.infty (ZMod 3))
        localSignCharInftyZMod3 = 1 ∧
      ∀ cU : (ZMod 3)ˣ, localSignCharInftyZMod3
          (Units.map (Place.infty (ZMod 3)).completionEmbedding.toMonoidHom
            (Units.map (algebraMap (ZMod 3) (RatFunc (ZMod 3))).toMonoidHom cU)) =
          signCharZMod3 cU := by
  classical
  let hK := IsFunctionField.ratFunc (ZMod 3); let Pinf := Place.infty (ZMod 3)
  let _ := isNonarchimedeanLocalField_completion hK Pinf
  have hcont : Continuous localSignCharInftyZMod3 :=
    continuous_localCharOfData Pinf ϖInftyZMod3 ord_ϖInftyZMod3 ωInftyZMod3 1 0 le_rfl
      (fun _ _ ↦ rfl)
  have heval_root {ζ : Pinf.Completionˣ}
      (hζ : ζ ∈ rootsOfUnity (Nat.card 𝓀[Pinf.Completion] - 1) Pinf.Completion) :
      localSignCharInftyZMod3 ζ = ωInftyZMod3 ⟨ζ, hζ⟩ := by
    have hord0 : Pinf.completionPlace.ord (ζ : Pinf.Completion) = 0 :=
      (mem_unitFiltration_zero_completion_iff_ord_eq_zero Pinf).mp
        (rootsOfUnity_le_unitFiltration_zero Pinf.Completion
          (by rw [natCard_res_infty_zmod3]; decide) hζ)
    dsimp only [localSignCharInftyZMod3]
    rw [localCharOfData_apply, localSign_rootsOfUnity Pinf ϖInftyZMod3 ord_ϖInftyZMod3 ⟨ζ, hζ⟩,
      localPrincipalUnit_rootsOfUnity Pinf ϖInftyZMod3 ord_ϖInftyZMod3 ⟨ζ, hζ⟩, map_one, hord0]
    simp
  refine ⟨hcont, le_antisymm ?_ ?_, fun cU ↦ ?_⟩
  · rw [localCharConductorExp_le_iff hK Pinf hcont, le_iff_mem_imp_mem]; intro u hu
    have hord0 := (mem_unitFiltration_zero_completion_iff_ord_eq_zero Pinf).mp
      (unitFiltration_antitone (Nat.zero_le 1) hu)
    rw [MonoidHom.mem_ker]; dsimp only [localSignCharInftyZMod3]
    rw [localCharOfData_apply, localSign_unitFiltration_one Pinf ϖInftyZMod3 ord_ϖInftyZMod3
      ⟨u, hu⟩, map_one, hord0]; simp
  · refine Nat.pos_of_ne_zero fun hc0 ↦ ?_
    have hle0 := (localCharConductorExp_le_iff hK Pinf hcont 0).mp hc0.le
    have hneg1 : (-1 : Pinf.Completionˣ) ∈
        rootsOfUnity (Nat.card 𝓀[Pinf.Completion] - 1) Pinf.Completion := by
      rw [mem_rootsOfUnity, natCard_res_infty_zmod3]; simp
    have hker1 : localSignCharInftyZMod3 (-1) = 1 := (le_iff_mem_imp_mem.mp hle0)
      (rootsOfUnity_le_unitFiltration_zero Pinf.Completion
        (by rw [natCard_res_infty_zmod3]; decide) hneg1)
    rw [heval_root hneg1] at hker1
    have hval : ωInftyZMod3 ⟨-1, hneg1⟩ = -1 := by
      change (if (-1 : Pinf.Completion) = 1 then (1 : Circle) else -1) = -1
      rw [ite_eq_right neg_one_ne_one_infty_zmod3]
    have hc := congrArg (fun z : Circle ↦ (z : ℂ)) (hval.symm.trans hker1)
    norm_num [Circle.coe_one] at hc
  · let c_comp : Pinf.Completionˣ := Units.map Pinf.completionEmbedding.toMonoidHom
      (Units.map (algebraMap (ZMod 3) (RatFunc (ZMod 3))).toMonoidHom cU)
    have hc_mem : c_comp ∈ rootsOfUnity (Nat.card 𝓀[Pinf.Completion] - 1) Pinf.Completion := by
      rw [mem_rootsOfUnity, natCard_res_infty_zmod3]
      have hcU2 : (cU : ZMod 3) ^ 2 = 1 := by
        rcases zmod3_unit_cases cU with h | h <;> rw [h] <;> decide
      apply Units.ext; rw [Units.val_pow_eq_pow_val]
      change
        (Pinf.completionEmbedding (algebraMap (ZMod 3) (RatFunc (ZMod 3)) (cU : ZMod 3))) ^ 2 = 1
      rw [← map_pow, ← map_pow, hcU2, map_one, map_one]
    change localSignCharInftyZMod3 c_comp = signCharZMod3 cU
    rw [heval_root hc_mem]
    change (if (c_comp : Pinf.Completion) = 1 then (1 : Circle) else -1) =
      (if (cU : ZMod 3) = 1 then (1 : Circle) else -1)
    have hc1_iff : (c_comp : Pinf.Completion) = 1 ↔ (cU : ZMod 3) = 1 :=
      ⟨fun h1 ↦ (algebraMap (ZMod 3) (RatFunc (ZMod 3))).injective
        (Pinf.completionEmbedding.injective (by simpa [c_comp] using h1)),
       fun h1 ↦ by change Pinf.completionEmbedding (algebraMap _ _ (cU : ZMod 3)) = 1; simp [h1]⟩
    by_cases hc1 : (cU : ZMod 3) = 1 <;> simp [hc1, hc1_iff]

private lemma infinitePlaces_ratFunc_eq (k : Type*) [Field k] :
    infinitePlaces k (RatFunc k) k[X] = {Place.infty k} := by
  ext P; rw [mem_infinitePlaces_iff, Set.mem_singleton_iff]
  exact Place.exists_algebraMap_notMem_integers_iff_eq_infty

private lemma infinitePlacesFinset_ratFunc_eq (k : Type*) [Field k] :
    infinitePlacesFinset k (RatFunc k) k[X] (IsFunctionField.ratFunc k) = {Place.infty k} := by
  ext P; rw [mem_infinitePlacesFinset_iff, infinitePlaces_ratFunc_eq k, Set.mem_singleton_iff,
    Finset.mem_singleton]

/-- Non-vacuity witness for (ii) on $\mathbb{F}_3(X)$ with affine model
$\mathbb{F}_3[X]$ and modulus $\mathfrak{f} = (X)$. -/
theorem exists_coprimePrimeIdealsOfNormPow_witness_ratFuncZMod3 :
    ∃ f : Ideal (ZMod 3)[X],
      f ≠ ⊥ ∧ 3 ≤ Nat.card (ZMod 3) ∧ genus (ZMod 3) (RatFunc (ZMod 3)) = 0 ∧
      (infinitePlaces (ZMod 3) (RatFunc (ZMod 3)) (ZMod 3)[X]).ncard = 1 ∧ idealOmega f = 1 ∧
      ∀ N : ℕ, 1 ≤ N →
        |((coprimePrimeIdealsOfNormPow (Fq := ZMod 3) (ZMod 3)[X] f N).ncard : ℝ) -
            (3 : ℝ) ^ N / (N : ℝ)| ≤ 4 * (3 : ℝ) ^ ((N : ℝ) / 2) / (N : ℝ) + 2 := by
  let f : Ideal (ZMod 3)[X] := Ideal.span {Polynomial.X}
  have hf_ne : f ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr Polynomial.X_ne_zero
  have hinf_card : (infinitePlaces (ZMod 3) (RatFunc (ZMod 3)) (ZMod 3)[X]).ncard = 1 := by
    rw [infinitePlaces_ratFunc_eq (ZMod 3), Set.ncard_singleton]
  refine ⟨f, hf_ne, by rw [Nat.card_zmod], genus_ratFunc (ZMod 3), hinf_card,
    idealOmega_and_absNorm_span_X_zmod3.1, fun N hN ↦ ?_⟩
  have h := abs_ncard_coprimePrimeIdealsOfNormPow_sub_le (ZMod 3)[X]
    (IsFunctionField.ratFunc (ZMod 3)) (isIntegrallyClosedIn_ratFunc (k := ZMod 3))
    (by rw [Nat.card_zmod]) hf_ne hN
  rw [Nat.card_zmod, genus_ratFunc (ZMod 3), hinf_card, idealOmega_and_absNorm_span_X_zmod3.1] at h
  norm_num at h ⊢; linarith

private noncomputable def evalZeroQuotEquivZMod3 :
    ((ZMod 3)[X] ⧸ Ideal.span ({Polynomial.X} : Set (ZMod 3)[X])) ≃+* ZMod 3 :=
  have hker : RingHom.ker (Polynomial.evalRingHom (0 : ZMod 3)) =
      Ideal.span ({Polynomial.X} : Set (ZMod 3)[X]) := by
    ext p; change p.eval 0 = 0 ↔ p ∈ Ideal.span {Polynomial.X}
    rw [Ideal.mem_span_singleton, ← Polynomial.IsRoot.def, ← Polynomial.dvd_iff_isRoot, C_0,
      sub_zero]
  (Ideal.quotEquivOfEq hker.symm).trans
    (RingHom.quotientKerEquivOfSurjective fun c ↦ ⟨Polynomial.C c, Polynomial.eval_C⟩)

private lemma evalZeroQuotEquivZMod3_mk (p : (ZMod 3)[X]) :
    evalZeroQuotEquivZMod3 (Ideal.Quotient.mk _ p) = p.eval 0 := by
  dsimp only [evalZeroQuotEquivZMod3, RingEquiv.trans_apply]
  rw [Ideal.quotEquivOfEq_mk]; exact RingHom.quotientKerEquivOfSurjective_apply_mk _ p

private lemma exists_witness_char_ratFuncZMod3 :
    let hK := IsFunctionField.ratFunc (ZMod 3)
    let f : Ideal (ZMod 3)[X] := Ideal.span {Polynomial.X}
    ∃ (χ_I : coprimeFracIdeals (ZMod 3)[X] (RatFunc (ZMod 3)) f →* Circle)
      (ξ : FunctionFieldIdeleGroup (ZMod 3) (RatFunc (ZMod 3)) →* Circle)
      (hdvd : finiteConductor hK (ZMod 3)[X] ξ ∣ f),
      IsIdelicHeckeChar hK ξ ∧ localConductorExp hK ξ (Place.infty (ZMod 3)) = 1 ∧
      ∀ I : coprimeFracIdeals (ZMod 3)[X] (RatFunc (ZMod 3)) f,
        heckeIdealCharOfIdelic hK (ZMod 3)[X] ξ
          ⟨I.val, fun p hp ↦ I.property p ((Ideal.dvd_iff_le.mp hdvd).trans hp)⟩ = χ_I I := by
  classical
  let hK := IsFunctionField.ratFunc (ZMod 3); let Pinf := Place.infty (ZMod 3)
  let f : Ideal (ZMod 3)[X] := Ideal.span {Polynomial.X}
  have hf_ne : f ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr Polynomial.X_ne_zero
  let χ₀ : ((ZMod 3)[X] ⧸ f)ˣ →* Circle :=
    signCharZMod3.comp (Units.mapEquiv evalZeroQuotEquivZMod3.toMulEquiv).toMonoidHom
  obtain ⟨hχ_Pinf_cont, hc_Pinf_eq, hχ_Pinf_const⟩ := localSignCharInftyZMod3_props
  let χ_inf : ∀ w ∈ infinitePlacesFinset (ZMod 3) (RatFunc (ZMod 3)) (ZMod 3)[X] hK,
      w.Completionˣ →* Circle :=
    fun w hw ↦ (Finset.mem_singleton.mp (infinitePlacesFinset_ratFunc_eq (ZMod 3) ▸ hw)) ▸
      localSignCharInftyZMod3
  have hχ_inf_cont : ∀ w hw, Continuous (χ_inf w hw) := fun w hw ↦ by
    have hw_eq : w = Pinf :=
      Finset.mem_singleton.mp (infinitePlacesFinset_ratFunc_eq (ZMod 3) ▸ hw)
    subst hw_eq
    exact hχ_Pinf_cont
  let infChar : coprimeUnits (ZMod 3)[X] (RatFunc (ZMod 3)) f →* Circle :=
    { toFun := fun α ↦ ∏ w : infinitePlacesFinset (ZMod 3) (RatFunc (ZMod 3)) (ZMod 3)[X] hK,
        χ_inf w.val w.property (Units.map w.val.completionEmbedding.toMonoidHom α.val)
      map_one' := Finset.prod_eq_one fun _ _ ↦ by simp
      map_mul' := fun α β ↦ by
        rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun w _ ↦ by
          change χ_inf w.val w.property (Units.map _ (α.val * β.val)) = _; rw [map_mul, map_mul] }
  let ψ : coprimeUnits (ZMod 3)[X] (RatFunc (ZMod 3)) f →* Circle :=
    extendDirichletChar (ZMod 3)[X] (RatFunc (ZMod 3)) hf_ne χ₀ * infChar
  have hinf_mem : Pinf ∈ infinitePlacesFinset (ZMod 3) (RatFunc (ZMod 3)) (ZMod 3)[X] hK :=
    infinitePlacesFinset_ratFunc_eq (ZMod 3) ▸ Finset.mem_singleton_self Pinf
  have hψ_units : ∀ u : (ZMod 3)[X]ˣ,
      ψ ⟨Units.map (algebraMap (ZMod 3)[X] (RatFunc (ZMod 3))).toMonoidHom u,
        unitsMap_algebraMap_mem_coprimeUnits (ZMod 3)[X] (RatFunc (ZMod 3)) f u⟩ = 1 := fun u ↦ by
    let uK := Units.map (algebraMap (ZMod 3)[X] (RatFunc (ZMod 3))).toMonoidHom u
    have hu_mem := unitsMap_algebraMap_mem_coprimeUnits (ZMod 3)[X] (RatFunc (ZMod 3)) f u
    obtain ⟨c, ⟨cU, rfl⟩, hc_eq⟩ := Polynomial.isUnit_iff.mp u.isUnit
    have hdir : extendDirichletChar (ZMod 3)[X] (RatFunc (ZMod 3)) hf_ne χ₀ ⟨uK, hu_mem⟩ =
        signCharZMod3 cU := by
      have hqu : IsUnit (Ideal.Quotient.mk f (u : (ZMod 3)[X])) :=
        (Ideal.Quotient.mk f).isUnit_map u.isUnit
      rw [extendDirichletChar_eq_of_mulCongrMod (ZMod 3)[X] (RatFunc (ZMod 3)) hf_ne χ₀
        ⟨uK, hu_mem⟩ hqu (mulCongrMod_refl (ZMod 3)[X] (RatFunc (ZMod 3)) f _)]
      change signCharZMod3 ((Units.mapEquiv evalZeroQuotEquivZMod3.toMulEquiv) hqu.unit) = _
      congr 1; apply Units.ext
      change evalZeroQuotEquivZMod3 (Ideal.Quotient.mk f (u : (ZMod 3)[X])) = (cU : ZMod 3)
      rw [evalZeroQuotEquivZMod3_mk, ← hc_eq, Polynomial.eval_C]
    have huniq : Finset.univ = ({⟨Pinf, hinf_mem⟩} :
        Finset (infinitePlacesFinset (ZMod 3) (RatFunc (ZMod 3)) (ZMod 3)[X] hK)) := by
      ext ⟨w, hw⟩; simp [show w = Pinf from
        Finset.mem_singleton.mp (infinitePlacesFinset_ratFunc_eq (ZMod 3) ▸ hw)]
    have huK_eq : uK = Units.map (algebraMap (ZMod 3) (RatFunc (ZMod 3))).toMonoidHom cU := by
      apply Units.ext
      change algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)) (u : (ZMod 3)[X]) =
        algebraMap (ZMod 3) (RatFunc (ZMod 3)) (cU : ZMod 3)
      rw [← hc_eq, IsScalarTower.algebraMap_apply (ZMod 3) (ZMod 3)[X] (RatFunc (ZMod 3))]; rfl
    have hinf_eval : infChar ⟨uK, hu_mem⟩ = signCharZMod3 cU := by
      change ∏ w : infinitePlacesFinset (ZMod 3) (RatFunc (ZMod 3)) (ZMod 3)[X] hK,
        χ_inf w.val w.property (Units.map w.val.completionEmbedding.toMonoidHom uK) = _
      rw [huniq, Finset.prod_singleton, huK_eq]; exact hχ_Pinf_const cU
    change extendDirichletChar (ZMod 3)[X] (RatFunc (ZMod 3)) hf_ne χ₀ ⟨uK, hu_mem⟩ *
      infChar ⟨uK, hu_mem⟩ = 1
    rw [hdir, hinf_eval]
    change (if (cU : ZMod 3) = 1 then (1 : Circle) else -1) *
      (if (cU : ZMod 3) = 1 then (1 : Circle) else -1) = 1
    by_cases hc1 : (cU : ZMod 3) = 1 <;> simp [hc1]
  have hex_gen (I : principalCoprimeFracIdeals (ZMod 3)[X] (RatFunc (ZMod 3)) f) :
      ∃ α : coprimeUnits (ZMod 3)[X] (RatFunc (ZMod 3)) f,
        toPrincipalIdeal (ZMod 3)[X] (RatFunc (ZMod 3)) α.val = I.val := by
    obtain ⟨α, hα_mem, hα_eq⟩ :=
      (mem_principalCoprimeFracIdeals_iff (ZMod 3)[X] (RatFunc (ZMod 3))).mp I.property
    exact ⟨⟨α, hα_mem⟩, hα_eq⟩
  have hψ_well {α β : coprimeUnits (ZMod 3)[X] (RatFunc (ZMod 3)) f}
      (heq : toPrincipalIdeal (ZMod 3)[X] (RatFunc (ZMod 3)) α.val =
        toPrincipalIdeal (ZMod 3)[X] (RatFunc (ZMod 3)) β.val) : ψ α = ψ β := by
    obtain ⟨u, hu⟩ := exists_unit_of_toPrincipalIdeal_eq_one
      (show toPrincipalIdeal (ZMod 3)[X] (RatFunc (ZMod 3)) (α.val * β.val⁻¹) = 1 by
        rw [map_mul, map_inv, heq, mul_inv_cancel])
    have hmap := congrArg ψ (show α * β⁻¹ =
      ⟨Units.map (algebraMap (ZMod 3)[X] (RatFunc (ZMod 3))).toMonoidHom u,
        unitsMap_algebraMap_mem_coprimeUnits (ZMod 3)[X] (RatFunc (ZMod 3)) f u⟩ from
      Subtype.ext hu.symm)
    rw [map_mul, map_inv, hψ_units u] at hmap; exact mul_inv_eq_one.mp hmap
  let χ_P : principalCoprimeFracIdeals (ZMod 3)[X] (RatFunc (ZMod 3)) f →* Circle :=
    { toFun := fun I ↦ ψ (hex_gen I).choose
      map_one' := by
        rw [hψ_well (β := 1) ((hex_gen 1).choose_spec.trans
          (map_one (toPrincipalIdeal (ZMod 3)[X] (RatFunc (ZMod 3)))).symm), map_one]
      map_mul' := fun I J ↦ by
        rw [hψ_well (β := (hex_gen I).choose * (hex_gen J).choose) (by
          rw [(hex_gen (I * J)).choose_spec, Subgroup.coe_mul, Subgroup.coe_mul, map_mul,
            (hex_gen I).choose_spec, (hex_gen J).choose_spec]), map_mul] }
  obtain ⟨χ_I, hχ_I_ext⟩ := exists_extension_coprimeFracIdeals hK (ZMod 3)[X] hf_ne χ_P
  have hcompat (α : coprimeUnits (ZMod 3)[X] (RatFunc (ZMod 3)) f) :
      χ_I ⟨toPrincipalIdeal (ZMod 3)[X] (RatFunc (ZMod 3)) α.val,
          (toPrincipalIdeal_mem_coprimeFracIdeals_iff (ZMod 3)[X] (RatFunc
              (ZMod 3))).mpr α.property⟩ =
        extendDirichletChar (ZMod 3)[X] (RatFunc (ZMod 3)) hf_ne χ₀ α *
          ∏ w : infinitePlacesFinset (ZMod 3) (RatFunc (ZMod 3)) (ZMod 3)[X] hK,
            χ_inf w.val w.property (Units.map w.val.completionEmbedding.toMonoidHom α.val) := by
    have hmemP := (mem_principalCoprimeFracIdeals_iff (ZMod 3)[X] (RatFunc (ZMod 3))).mpr
      ⟨α.val, α.property, rfl⟩
    rw [hχ_I_ext _ hmemP]; exact hψ_well (hex_gen ⟨_, hmemP⟩).choose_spec
  let ξ := idelicHeckeCharOfIdealData hK (ZMod 3)[X] hf_ne χ_I χ₀ χ_inf hcompat
  refine ⟨χ_I, ξ, finiteConductor_dvd_idelicHeckeCharOfIdealData hK (ZMod 3)[X] hf_ne χ_I χ₀ χ_inf
      hχ_inf_cont hcompat,
    isIdelicHeckeChar_idelicHeckeCharOfIdealData hK (ZMod 3)[X] hf_ne χ_I χ₀ χ_inf hχ_inf_cont
      hcompat, ?_, heckeIdealCharOfIdelic_idelicHeckeCharOfIdealData hK (ZMod 3)[X] hf_ne χ_I χ₀
      χ_inf hχ_inf_cont hcompat⟩
  rw [localConductorExp_infinite_idelicHeckeCharOfIdealData hK (ZMod 3)[X] hf_ne χ_I χ₀ χ_inf
    hcompat hinf_mem]
  simpa [χ_inf] using hc_Pinf_eq

/-- Concrete quadratic character $\varepsilon: (\mathbb{F}_3[X] / (X))^\times \to^* \mathbb{T}$
lifted to a genuine non-norm-twist idelic Hecke character on $\mathbb{F}_3(X)$ via
`idelicHeckeCharOfIdealData`, providing a complete active witness for (i). -/
theorem exists_nonNormTwist_heckePNT_witness_ratFuncZMod3 :
    ∃ (f : Ideal (ZMod 3)[X])
      (χ_I : coprimeFracIdeals (ZMod 3)[X] (RatFunc (ZMod 3)) f →* Circle)
      (ξ : FunctionFieldIdeleGroup (ZMod 3) (RatFunc (ZMod 3)) →* Circle),
      f ≠ ⊥ ∧ IsIdelicHeckeChar (IsFunctionField.ratFunc (ZMod 3)) ξ ∧
      ¬ IsNormTwist (ZMod 3) (RatFunc (ZMod 3)) ξ ∧
      finiteConductor (IsFunctionField.ratFunc (ZMod 3)) (ZMod 3)[X] ξ ∣ f ∧
      (Divisor.degree (conductorDivisor (IsFunctionField.ratFunc (ZMod 3)) ξ) : ℝ) ≤
        Real.log (Ideal.absNorm f : ℝ) / Real.log (Nat.card (ZMod 3) : ℝ) + 1 ∧
      ∀ N : ℕ, 1 ≤ N →
        ‖∑ p ∈ (finite_coprimePrimeIdealsOfNormPow (Fq := ZMod 3) (ZMod 3)[X]
              (IsFunctionField.ratFunc (ZMod 3)) f N).toFinset.attach,
            ((χ_I (coprimePrimeIdealAsUnit (K := RatFunc (ZMod 3)) (ZMod 3)[X]
              ((Set.Finite.mem_toFinset _).mp p.property).1) : Circle) : ℂ)‖ ≤
          5 * (3 : ℝ) ^ ((N : ℝ) / 2) / (N : ℝ) + 2 := by
  let hK := IsFunctionField.ratFunc (ZMod 3)
  let f : Ideal (ZMod 3)[X] := Ideal.span {Polynomial.X}
  have hf_ne : f ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr Polynomial.X_ne_zero
  obtain ⟨χ_I, ξ, hdvd, hξ, hc_inf, hχ_eq⟩ := exists_witness_char_ratFuncZMod3
  have hnot : ¬ IsNormTwist (ZMod 3) (RatFunc (ZMod 3)) ξ := by
    rintro ⟨t, hξt⟩
    have h1_cont :
        Continuous ((1 : FunctionFieldIdeleGroup (ZMod 3) (RatFunc (ZMod 3)) →* Circle)) :=
      continuous_const
    have hc0 : localConductorExp hK (normTwistChar (ZMod 3) (RatFunc (ZMod 3)) t)
        (Place.infty (ZMod 3)) = 0 := by
      have h := localConductorExp_mul_normTwist hK h1_cont t (Place.infty (ZMod 3))
      rw [one_mul] at h; rw [h, ← isUnramifiedAt_def, isUnramifiedAt_iff hK h1_cont _]
      dsimp only; rw [le_iff_mem_imp_mem]; intro u _; simp [localComponent_apply]
    exact absurd (hc_inf.symm.trans (hξt ▸ hc0)) (by decide)
  have hdeg_cond : (Divisor.degree (conductorDivisor hK ξ) : ℝ) ≤
      Real.log (Ideal.absNorm f : ℝ) / Real.log (Nat.card (ZMod 3) : ℝ) + 1 := by
    have h1 := degree_conductorDivisor_le_log_absNorm_add (ZMod 3)[X] hK hf_ne hξ.continuous hdvd
    rwa [infinitePlacesFinset_ratFunc_eq (ZMod 3), Finset.sum_singleton,
      Place.degree_infty (ZMod 3), hc_inf, Nat.cast_one, mul_one] at h1
  have hinf_card : (infinitePlaces (ZMod 3) (RatFunc (ZMod 3)) (ZMod 3)[X]).ncard = 1 := by
    rw [infinitePlaces_ratFunc_eq (ZMod 3), Set.ncard_singleton]
  refine ⟨f, χ_I, ξ, hf_ne, hξ, hnot, hdvd, hdeg_cond, fun N hN ↦ ?_⟩
  refine (norm_sum_coprimePrimeIdealsOfNormPow_heckeChar_le (ZMod 3)[X] hK
    (isIntegrallyClosedIn_ratFunc (k := ZMod 3)) (by rw [Nat.card_zmod]) hf_ne χ_I hξ hnot hdvd
    hχ_eq hdeg_cond hN).trans ?_
  rw [idealOmega_and_absNorm_span_X_zmod3.2, Nat.card_zmod, genus_ratFunc (ZMod 3), hinf_card,
    idealOmega_and_absNorm_span_X_zmod3.1]
  have hdiv1 : Real.log (3 : ℝ) / Real.log (3 : ℝ) = 1 :=
    div_self (Real.log_pos (by norm_num)).ne'
  push_cast; rw [hdiv1]; linarith

end NonVacuityWitnesses

end TauCeti.FunctionField
