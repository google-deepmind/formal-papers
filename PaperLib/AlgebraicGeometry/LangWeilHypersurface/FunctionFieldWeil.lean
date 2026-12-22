/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Vandermonde
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.BombieriBound
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ZetaSchmidt
public import TauCeti.FieldTheory.FunctionField.SeparablyGenerated

/-!
# The Hasse--Weil Theorem for Algebraic Function Fields over Finite Fields

This module proves the Hasse--Weil Riemann Hypothesis for an arbitrary algebraic function field
`F / k` of one variable over an exact finite constant field `k` (`q = |k|`, genus `g = genus k F`):

`|N_1(F / k) - (q + 1)| ≤ 2 g √q`.

The proof combines:
1. Complex factorization `L_{F/k}(T) = ∏_{i=1}^{2g} (1 - α_i T)`, the explicit trace formula
   `N_n = q^n + 1 - ∑ α_i^n`, and a Vandermonde power-sum lemma.
2. Bombieri's upper and Galois-covering lower bounds (`BombieriBound.lean`) applied across
   constant extensions of degree `M_0 m`, yielding `‖α_i‖ ≤ √q` for every Frobenius eigenvalue
   `α_i` and hence the Hasse--Weil bound.

## Main declarations

* `TauCeti.exists_frobenius_roots_and_trace_formula`: existence of `2g` complex Frobenius
  eigenvalues satisfying the Weil trace formula.
* `TauCeti.abs_natCard_rationalPlaces_sub_le_two_mul_genus_mul_sqrt`: the Hasse--Weil theorem
  `|(N_1(F/k) : ℝ) - (q + 1)| ≤ 2 g √q`.
-/

public section

open TauCeti.AlgebraicGeometry Polynomial
open scoped BigOperators IntermediateField

namespace TauCeti

/-! ### 4. Complex factorization, Weil trace formula, and Vandermonde lemma -/

section TraceAndVandermonde

private lemma reverse_X_sub_C (a : ℂ) : (X - C a).reverse = 1 - C a * X := by
  have hdeg : (X - C a).natDegree = 1 := Polynomial.natDegree_X_sub_C a
  ext n
  simp only [Polynomial.coeff_reverse, hdeg, Polynomial.coeff_sub, Polynomial.coeff_one,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
  rcases n with _ | _ | n
  · rw [Polynomial.revAt_le (by omega : 0 ≤ 1)]; simp
  · rw [Polynomial.revAt_le (by omega : 1 ≤ 1)]; simp
  · have hgt : 1 < n + 2 := by omega
    rw [Polynomial.revAt_eq_self_of_lt hgt]
    simp

private lemma reverse_prod_X_sub_C {ι : Type*} (s : Finset ι) (α : ι → ℂ) :
    (∏ i ∈ s, (X - C (α i))).reverse = ∏ i ∈ s, (1 - C (α i) * X) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, ← Polynomial.C_1, Polynomial.reverse_C]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.reverse_mul_of_domain,
      reverse_X_sub_C, ih]

/-- Factor the complex `L`-polynomial as `L_{F/k}(T) = ∏_{i : Fin (2g)} (1 - α_i T)` and derive
the explicit trace formula `N_n = q^n + 1 - ∑ α_i^n` for all `n ≥ 1`. -/
theorem exists_frobenius_roots_and_trace_formula
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    ∃ α : Fin (2 * genus k F) → ℂ,
      ∀ n : ℕ, 0 < n →
        ((∑ P ∈ (Place.finite_setOf_degree_le hF n).toFinset.filter (fun P ↦ P.degree ∣ n),
            P.degree : ℕ) : ℂ) =
          (Nat.card k : ℂ) ^ n + 1 - ∑ i : Fin (2 * genus k F), α i ^ n := by
  classical
  have hD₁ := exists_degree_one_divisor hF hex
  set g := genus k F
  set q := Nat.card k
  set L : ℤ[X] := zetaPolynomial k F
  let Lc : ℂ[X] := L.map (Int.castRingHom ℂ)
  have hL0 : Lc.coeff 0 = 1 := by
    rw [Polynomial.coeff_map, coeff_zero_zetaPolynomial hF, map_one]
  have hL_deg : Lc.natDegree = 2 * g := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
      natDegree_zetaPolynomial hF hD₁]
  have hL_lead : Lc.leadingCoeff = (q : ℂ) ^ g := by
    rw [Polynomial.leadingCoeff, hL_deg, Polynomial.coeff_map,
      coeff_two_mul_genus_zetaPolynomial hF hD₁]
    simp [q, g]
  have hL_lead_ne : Lc.leadingCoeff ≠ 0 := by
    rw [hL_lead]; exact pow_ne_zero g (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  -- Factor the monic reverse polynomial `R = Lc.reverse` over `ℂ`.
  set R : ℂ[X] := Lc.reverse
  have hL_trail : Lc.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (by rw [hL0]; exact one_ne_zero))
  have hR_deg : R.natDegree = 2 * g := by
    rw [Polynomial.reverse_natDegree, hL_trail, Nat.sub_zero, hL_deg]
  have hR_monic : R.Monic := by
    rw [Polynomial.Monic, Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff,
      hL_trail, hL0]
  have hR_trail : R.natTrailingDegree = 0 := by
    refine Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr ?_)
    rw [Polynomial.coeff_zero_reverse]
    exact hL_lead_ne
  have hR_rev : R.reverse = Lc := by
    ext n
    rw [Polynomial.coeff_reverse, Polynomial.coeff_reverse, hR_deg, hL_deg, Polynomial.revAt_invol]
  have hR_splits : R.Splits := IsAlgClosed.splits R
  have hR_prod := hR_splits.eq_prod_roots_of_monic hR_monic
  have hR_card : R.roots.card = 2 * g := by
    rw [← hR_deg]; exact (Polynomial.Splits.natDegree_eq_card_roots hR_splits).symm
  let rlist : List ℂ := R.roots.toList
  have hrlist_len : rlist.length = 2 * g := by rw [Multiset.length_toList, hR_card]
  let α : Fin (2 * g) → ℂ := fun i ↦ rlist.get (i.cast hrlist_len.symm)
  have hR_finprod : R = ∏ i : Fin (2 * g), (X - C (α i)) := by
    rw [hR_prod]
    have hcoe : (R.roots.map fun a ↦ X - C a).prod = (rlist.map fun a ↦ X - C a).prod := by
      have h1 : (rlist : Multiset ℂ) = R.roots := Multiset.coe_toList R.roots
      rw [← h1, Multiset.map_coe, Multiset.prod_coe]
    rw [hcoe, ← List.prod_ofFn]
    congr 1
    refine List.ext_get (by simp [hrlist_len]) fun i hi1 hi2 ↦ ?_
    simp [α]
  have hLc_prod : Lc = ∏ i : Fin (2 * g), (1 - C (α i) * X) := by
    rw [← hR_rev, hR_finprod, reverse_prod_X_sub_C]
  -- Apply `eulerOp ℂ` to `(Lc : PowerSeries ℂ)` and to `(1 - X)(1 - q X) Z_N`.
  refine ⟨α, fun n hn ↦ ?_⟩
  let gα : Fin (2 * g) → PowerSeries ℂ := fun i ↦ PowerSeries.mk fun m ↦ α i ^ m
  have hinv_α : ∀ i ∈ (Finset.univ : Finset (Fin (2 * g))),
      (1 - PowerSeries.C (α i) * PowerSeries.X) * gα i = 1 := fun i _ ↦ by
    ext m
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_one]
    rcases m with _ | m
    · simp [gα, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_mk]
    · simp [gα, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, pow_succ']
  have hLc_ps : (Lc : PowerSeries ℂ) =
      ∏ i : Fin (2 * g), (1 - PowerSeries.C (α i) * PowerSeries.X) := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, hLc_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Polynomial.coeToPowerSeries.ringHom_apply]
  have hLc_inv : (Lc : PowerSeries ℂ) * (∏ i : Fin (2 * g), gα i) = 1 := by
    rw [hLc_ps, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one hinv_α
  have hLHS_euler : (PowerSeries.coeff n) (eulerOp ℂ (Lc : PowerSeries ℂ) *
      (∏ i : Fin (2 * g), gα i)) = -∑ i : Fin (2 * g), α i ^ n := by
    rw [hLc_ps, eulerOp_prod_mul_prod_inv Finset.univ _ gα hinv_α, map_sum]
    have hterm : ∀ i : Fin (2 * g),
        (PowerSeries.coeff n) (eulerOp ℂ (1 - PowerSeries.C (α i) * PowerSeries.X) * gα i) =
          -(α i ^ n) := fun i ↦ by
      rw [eulerOp_one_sub_C_mul_X_mul_geom (α i), map_neg, PowerSeries.coeff_mk]
      simp [Nat.ne_of_gt hn]
    simp_rw [hterm, Finset.sum_neg_distrib]
  -- Build the truncated Euler product `Z_n` and its inverse `D_n` in `PowerSeries ℂ`.
  set S := (Place.finite_setOf_degree_le hF n).toFinset
  let Zn : PowerSeries ℂ := ∏ P ∈ S, geomPow ℂ P.degree
  let Dn : PowerSeries ℂ := ∏ P ∈ S, (1 - (PowerSeries.X : PowerSeries ℂ) ^ P.degree)
  let B : PowerSeries ℂ :=
    (1 - PowerSeries.X) * (1 - PowerSeries.C (q : ℂ) * PowerSeries.X) * Zn
  let g1 : PowerSeries ℂ := PowerSeries.mk fun _ ↦ (1 : ℂ)
  let gq : PowerSeries ℂ := PowerSeries.mk fun m ↦ (q : ℂ) ^ m
  let Binv : PowerSeries ℂ := g1 * gq * Dn
  have hinv_D : ∀ P ∈ S,
      (1 - (PowerSeries.X : PowerSeries ℂ) ^ P.degree) * geomPow ℂ P.degree = 1 := fun P _ ↦
    one_sub_X_pow_mul_geomPow ℂ (P.one_le_degree_of_isFunctionField hF)
  have hDZ : Dn * Zn = 1 := by
    dsimp only [Dn, Zn]; rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one hinv_D
  have h1g1 : (1 - (PowerSeries.X : PowerSeries ℂ)) * g1 = 1 := by
    have := hinv_α
    ext m
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
    rcases m with _ | m
    · simp [g1, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_mk]
    · simp [g1, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
  have hqgq : (1 - PowerSeries.C (q : ℂ) * PowerSeries.X) * gq = 1 := by
    ext m
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_one]
    rcases m with _ | m
    · simp [gq, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_mk]
    · simp [gq, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, pow_succ']
  have hB_inv : B * Binv = 1 := by
    calc B * Binv
        = ((1 - PowerSeries.X) * g1) * ((1 - PowerSeries.C (q : ℂ) * PowerSeries.X) * gq) *
            (Dn * Zn) := by dsimp only [B, Binv]; ring
      _ = 1 := by rw [h1g1, hqgq, hDZ, mul_one, mul_one]
  -- Show `(Lc : PowerSeries ℂ)` agrees with `B` through degree `n`.
  have hLc_eq_B : ∀ m ≤ n, (PowerSeries.coeff m) (Lc : PowerSeries ℂ) =
      (PowerSeries.coeff m) B := by
    intro m hm
    have hZ_eq : ∀ j ≤ n,
        (PowerSeries.coeff j) (PowerSeries.map (Int.castRingHom ℂ) (zetaSeries k F)) =
          (PowerSeries.coeff j) Zn := fun j hj ↦ by
      rw [PowerSeries.coeff_map, coeff_zetaSeries_eq_coeff_prod_geomPow hF n hj]
      have hmap_prod :
          PowerSeries.map (Int.castRingHom ℂ) (∏ P ∈ S, geomPow ℤ P.degree) = Zn := by
        rw [map_prod]
        refine Finset.prod_congr rfl fun P _ ↦ ?_
        ext r; rw [PowerSeries.coeff_map, coeff_geomPow, coeff_geomPow]
        split_ifs <;> simp
      rw [← hmap_prod, PowerSeries.coeff_map]
    have hLc_map : (Lc : PowerSeries ℂ) =
        (1 - PowerSeries.X) * (1 - PowerSeries.C (q : ℂ) * PowerSeries.X) *
          PowerSeries.map (Int.castRingHom ℂ) (zetaSeries k F) := by
      have h1 : (Lc : PowerSeries ℂ) =
          PowerSeries.map (Int.castRingHom ℂ) ((L : PowerSeries ℤ)) := by
        ext r; simp [Lc, Polynomial.coeff_coe, PowerSeries.coeff_map]
      rw [h1, coe_zetaPolynomial hF hD₁, clearedZetaSeries_def]
      simp [map_mul, map_sub, PowerSeries.map_X, q]
    rw [hLc_map]
    dsimp only [B]
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hadd : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
    rw [hZ_eq x.2 (by omega)]
  -- Compute `[T^n] (eulerOp B * Binv) = -1 - q^n + ∑_{deg P ∣ n} deg P`.
  have hEuler_Zn : eulerOp ℂ Zn * Dn = - (eulerOp ℂ Dn * Zn) := by
    have h0 : eulerOp ℂ (Dn * Zn) = 0 := by
      rw [hDZ]
      ext m; rw [coeff_eulerOp, PowerSeries.coeff_one, map_zero]
      split_ifs with hm <;> simp [hm]
    rw [eulerOp_mul] at h0
    have h1 : eulerOp ℂ Zn * Dn + eulerOp ℂ Dn * Zn = 0 := by
      calc eulerOp ℂ Zn * Dn + eulerOp ℂ Dn * Zn
          = (eulerOp ℂ Dn * Zn + Dn * eulerOp ℂ Zn) := by ring
        _ = 0 := h0
    exact eq_neg_of_add_eq_zero_left h1
  have hB_euler : eulerOp ℂ B * Binv =
      eulerOp ℂ (1 - PowerSeries.X) * g1 +
      eulerOp ℂ (1 - PowerSeries.C (q : ℂ) * PowerSeries.X) * gq +
      eulerOp ℂ Zn * Dn := by
    dsimp only [B, Binv]
    rw [eulerOp_mul, eulerOp_mul]
    have h1 : (eulerOp ℂ (1 - PowerSeries.X) * (1 - PowerSeries.C (q : ℂ) * PowerSeries.X) +
          (1 - PowerSeries.X) * eulerOp ℂ (1 - PowerSeries.C (q : ℂ) * PowerSeries.X)) *
        Zn * (g1 * gq * Dn) =
        eulerOp ℂ (1 - PowerSeries.X) * g1 +
        eulerOp ℂ (1 - PowerSeries.C (q : ℂ) * PowerSeries.X) * gq := by
      calc _ = eulerOp ℂ (1 - PowerSeries.X) * g1 *
                ((1 - PowerSeries.C (q : ℂ) * PowerSeries.X) * gq) * (Dn * Zn) +
              ((1 - PowerSeries.X) * g1) *
                (eulerOp ℂ (1 - PowerSeries.C (q : ℂ) * PowerSeries.X) * gq) * (Dn * Zn) := by
                ring
        _ = _ := by rw [h1g1, hqgq, hDZ]; ring
    have h2 : (1 - PowerSeries.X) * (1 - PowerSeries.C (q : ℂ) * PowerSeries.X) * eulerOp ℂ Zn *
        (g1 * gq * Dn) = eulerOp ℂ Zn * Dn := by
      calc _ = ((1 - PowerSeries.X) * g1) *
                ((1 - PowerSeries.C (q : ℂ) * PowerSeries.X) * gq) * (eulerOp ℂ Zn * Dn) := by
                ring
        _ = eulerOp ℂ Zn * Dn := by rw [h1g1, hqgq, one_mul, one_mul]
    rw [add_mul, h1, h2]
  have hRHS_euler : (PowerSeries.coeff n) (eulerOp ℂ B * Binv) =
      -1 - (q : ℂ) ^ n +
        ((∑ P ∈ S.filter (fun P ↦ P.degree ∣ n), P.degree : ℕ) : ℂ) := by
    rw [hB_euler, map_add, map_add, hEuler_Zn, map_neg]
    have ht1 : (PowerSeries.coeff n) (eulerOp ℂ (1 - PowerSeries.X) * g1) = -1 := by
      have h := eulerOp_one_sub_C_mul_X_mul_geom (1 : ℂ)
      simp only [map_one, one_mul, one_pow] at h
      change (PowerSeries.coeff n) (eulerOp ℂ (1 - PowerSeries.X) *
        PowerSeries.mk fun _ ↦ (1 : ℂ)) = -1
      rw [h, map_neg, PowerSeries.coeff_mk]
      simp [Nat.ne_of_gt hn]
    have ht2 : (PowerSeries.coeff n)
        (eulerOp ℂ (1 - PowerSeries.C (q : ℂ) * PowerSeries.X) * gq) = -(q : ℂ) ^ n := by
      rw [eulerOp_one_sub_C_mul_X_mul_geom (q : ℂ), map_neg, PowerSeries.coeff_mk]
      simp [Nat.ne_of_gt hn]
    have ht3 : -((PowerSeries.coeff n) (eulerOp ℂ Dn * Zn)) =
        ((∑ P ∈ S.filter (fun P ↦ P.degree ∣ n), P.degree : ℕ) : ℂ) := by
      dsimp only [Dn, Zn]
      rw [eulerOp_prod_mul_prod_inv S _ _ hinv_D, map_sum, ← Finset.sum_neg_distrib,
        Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [eulerOp_one_sub_X_pow_mul_geomPow (P.one_le_degree_of_isFunctionField hF),
        map_neg, neg_neg, PowerSeries.coeff_mk]
      simp [hn]
    rw [ht1, ht2, ht3]
    ring
  have heq := coeff_eulerOp_mul_inv_eq_of_coeff_eq hLc_inv hB_inv hLc_eq_B n le_rfl
  rw [hLHS_euler, hRHS_euler] at heq
  linear_combination -heq

/-- **Vandermonde power-sum lemma**: if `‖∑ i, α i ^ (M * m)‖ ≤ C * R ^ (M * m)` for all
sufficiently large `m`, with `M ≥ 1` and `R > 0`, then `‖α i‖ ≤ R` for every `i`. -/
theorem norm_le_of_power_sum_bound {k : ℕ} (α : Fin k → ℂ) {M : ℕ} (hM : 0 < M)
    {R C : ℝ} (hR : 0 < R) (m₀ : ℕ)
    (hbound : ∀ m : ℕ, m₀ ≤ m → ‖∑ i : Fin k, α i ^ (M * m)‖ ≤ C * R ^ (M * m)) :
    ∀ i : Fin k, ‖α i‖ ≤ R := by
  classical
  set β : Fin k → ℂ := fun i ↦ α i ^ M
  set S : ℝ := R ^ M
  have hS : 0 < S := pow_pos hR M
  have hβ_bound : ∀ m : ℕ, m₀ ≤ m → ‖∑ i : Fin k, β i ^ m‖ ≤ C * S ^ m := fun m hm ↦ by
    have h1 := hbound m hm
    simpa only [β, S, ← pow_mul] using h1
  -- Group equal values of `β`.
  set B : Finset ℂ := Finset.univ.image β
  let mult (b : ℂ) : ℕ := (Finset.univ.filter fun i : Fin k ↦ β i = b).card
  have hmult_pos : ∀ b ∈ B, 0 < mult b := fun b hb ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  have hsum_group : ∀ m : ℕ, ∑ i : Fin k, β i ^ m = ∑ b ∈ B, (mult b : ℂ) * b ^ m := by
    intro m
    rw [← Finset.sum_fiberwise_of_maps_to (g := β) (t := B)
      (fun i _ ↦ Finset.mem_image_of_mem β (Finset.mem_univ i))]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin k ↦ β i = b), β i ^ m = b ^ m :=
      fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  -- Index `B` by `Fin r` and invert the transposed Vandermonde matrix.
  set r := B.card
  let e : Fin r ≃ B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
  let v : Fin r → ℂ := fun l ↦ (e l).val
  have hv_inj : Function.Injective v := fun l₁ l₂ h ↦ e.injective (Subtype.ext h)
  let V : Matrix (Fin r) (Fin r) ℂ := Matrix.vandermonde v
  let VT : Matrix (Fin r) (Fin r) ℂ := V.transpose
  have hdet_ne : VT.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj
  have hVT_inv : VT⁻¹ * VT = 1 := Matrix.nonsing_inv_mul VT (isUnit_iff_ne_zero.mpr hdet_ne)
  -- For every `l : Fin r` and `m ≥ m₀`, extract `(mult (v l)) * (v l)^m` via `VT⁻¹`.
  have hβ_le : ∀ l : Fin r, ‖v l‖ ≤ S := by
    intro l
    by_contra hgt
    have hgt' : S < ‖v l‖ := not_le.mp hgt
    let K : ℝ := (C * ∑ j : Fin r, ‖VT⁻¹ l j‖ * S ^ (j : ℕ)) / (mult (v l) : ℝ)
    have hml_pos : (0 : ℝ) < (mult (v l) : ℝ) := by
      exact_mod_cast hmult_pos (v l) (e l).property
    have hpow_le : ∀ m : ℕ, m₀ ≤ m → (‖v l‖ / S) ^ m ≤ K := by
      intro m hm
      let x : Fin r → ℂ := fun t ↦ (mult (v t) : ℂ) * v t ^ m
      let y : Fin r → ℂ := fun j ↦ ∑ t : Fin r, (mult (v t) : ℂ) * v t ^ (m + j.val)
      have hVTx : VT.mulVec x = y := by
        ext j
        simp only [VT, V, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Matrix.vandermonde_apply, x, y]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [pow_add]; ring
      have hx_eq : x = VT⁻¹.mulVec y := by
        rw [← hVTx, Matrix.mulVec_mulVec, hVT_inv, Matrix.one_mulVec]
      have hxl : x l = ∑ j : Fin r, VT⁻¹ l j * y j := by
        have h := congrFun hx_eq l
        simpa [Matrix.mulVec, dotProduct] using h
      have hy_bound : ∀ j : Fin r, ‖y j‖ ≤ C * S ^ (m + j.val) := fun j ↦ by
        have hy_eq : y j = ∑ i : Fin k, β i ^ (m + j.val) := by
          rw [hsum_group (m + j.val)]
          dsimp only [y]
          rw [← Finset.sum_coe_sort B (fun b ↦ (mult b : ℂ) * b ^ (m + j.val))]
          exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
        rw [hy_eq]
        exact hβ_bound (m + j.val) (by omega)
      have hnorm_xl : (mult (v l) : ℝ) * ‖v l‖ ^ m ≤
          (C * ∑ j : Fin r, ‖VT⁻¹ l j‖ * S ^ (j : ℕ)) * S ^ m := by
        have h1 : ‖x l‖ = (mult (v l) : ℝ) * ‖v l‖ ^ m := by
          simp only [x, norm_mul, norm_pow, Complex.norm_natCast]
        rw [← h1, hxl]
        calc ‖∑ j : Fin r, VT⁻¹ l j * y j‖
            ≤ ∑ j : Fin r, ‖VT⁻¹ l j * y j‖ := norm_sum_le _ _
          _ = ∑ j : Fin r, ‖VT⁻¹ l j‖ * ‖y j‖ := by simp_rw [norm_mul]
          _ ≤ ∑ j : Fin r, ‖VT⁻¹ l j‖ * (C * S ^ (m + j.val)) :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hy_bound j) (norm_nonneg _)
          _ = (C * ∑ j : Fin r, ‖VT⁻¹ l j‖ * S ^ (j : ℕ)) * S ^ m := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [pow_add]; ring
      rw [div_pow, div_le_iff₀ (pow_pos hS m)]
      calc ‖v l‖ ^ m ≤ ((C * ∑ j : Fin r, ‖VT⁻¹ l j‖ * S ^ (j : ℕ)) * S ^ m) /
              (mult (v l) : ℝ) := (le_div_iff₀' hml_pos).mpr (by linarith)
        _ = K * S ^ m := by dsimp only [K]; ring
    -- Contradiction: `‖v l‖ / S > 1` so `(‖v l‖ / S) ^ m` is unbounded!
    have hratio : 1 < ‖v l‖ / S := (one_lt_div hS).mpr hgt'
    set δ : ℝ := ‖v l‖ / S - 1
    have hδ : 0 < δ := sub_pos.mpr hratio
    obtain ⟨m, hm⟩ := exists_nat_gt ((max K 0 + 1) / δ)
    have hpow_gt : max K 0 + 1 < (‖v l‖ / S) ^ m := by
      have hbern : 1 + (m : ℝ) * δ ≤ (1 + δ) ^ m := one_add_mul_le_pow (by linarith) m
      have hmul : max K 0 + 1 < (m : ℝ) * δ := (div_lt_iff₀ hδ).mp hm
      have h1d : 1 + δ = ‖v l‖ / S := by dsimp only [δ]; ring
      rw [h1d] at hbern
      linarith
    have hge : (‖v l‖ / S) ^ (max m m₀) ≤ K := hpow_le (max m m₀) (le_max_right m m₀)
    have hmono : (‖v l‖ / S) ^ m ≤ (‖v l‖ / S) ^ (max m m₀) :=
      pow_le_pow_right₀ hratio.le (le_max_left m m₀)
    have hmax_le : K < max K 0 + 1 := lt_of_le_of_lt (le_max_left K 0) (lt_add_one _)
    linarith
  intro i
  have hi_mem : β i ∈ B := Finset.mem_image_of_mem β (Finset.mem_univ i)
  let l : Fin r := e.symm ⟨β i, hi_mem⟩
  have hvl : v l = β i := congrArg Subtype.val (e.apply_symm_apply ⟨β i, hi_mem⟩)
  have hpow : ‖α i‖ ^ M ≤ R ^ M := by
    rw [← norm_pow]
    change ‖β i‖ ≤ S
    rw [← hvl]
    exact hβ_le l
  by_contra hgt
  have hlt : R ^ M < ‖α i‖ ^ M := pow_lt_pow_left₀ (not_le.mp hgt) hR.le (Nat.ne_of_gt hM)
  linarith

end TraceAndVandermonde

/-! ### 5. Proof of the Hasse--Weil theorem via `BombieriBound` -/

section HasseWeil

private lemma exists_splitting_galois_over_ratFunc
    {k F : Type*} [Field k] [Field F]
    [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra.IsSeparable (RatFunc k) F] :
    ∃ (p : (RatFunc k)[X]) (E : IntermediateField (RatFunc k) (AlgebraicClosure F)),
      p.Separable ∧ Polynomial.IsSplittingField (RatFunc k) E p ∧
      FiniteDimensional (RatFunc k) E ∧ IsGalois (RatFunc k) E ∧
      ∃ φ : F →ₐ[RatFunc k] E, Function.Injective φ := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (RatFunc k) F
  set p := minpoly (RatFunc k) α
  have hp_sep : p.Separable := Algebra.IsSeparable.isSeparable (RatFunc k) α
  let E : IntermediateField (RatFunc k) (AlgebraicClosure F) :=
    IntermediateField.adjoin (RatFunc k) (p.rootSet (AlgebraicClosure F))
  have hsf : Polynomial.IsSplittingField (RatFunc k) E p :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have hfin : FiniteDimensional (RatFunc k) E :=
    Polynomial.IsSplittingField.finiteDimensional E p
  have hnorm : Normal (RatFunc k) E := Normal.of_isSplittingField p
  have hsep : Algebra.IsSeparable (RatFunc k) E :=
    Algebra.isSeparable_of_separable_splitting_field (RatFunc k) E hp_sep
  have hgal : IsGalois (RatFunc k) E := {}
  -- Embed `F` into `E` via `F → AlgebraicClosure F` (image of `α` is a root of `p`).
  let ι : F →ₐ[RatFunc k] AlgebraicClosure F := IsScalarTower.toAlgHom (RatFunc k) F _
  have hα_mem : ι α ∈ E := by
    refine IntermediateField.subset_adjoin _ _ ?_
    rw [Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral α), ?_⟩
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have hrange : ∀ y : F, ι y ∈ E := fun y ↦ by
    let S : IntermediateField (RatFunc k) F :=
      { carrier := {z | ι z ∈ E}
        add_mem' := fun ha hb ↦ by change ι _ ∈ E; rw [map_add]; exact E.add_mem ha hb
        mul_mem' := fun ha hb ↦ by change ι _ ∈ E; rw [map_mul]; exact E.mul_mem ha hb
        inv_mem' := fun _ ha ↦ by change ι _ ∈ E; rw [map_inv₀]; exact E.inv_mem ha
        algebraMap_mem' := fun c ↦ by
          change ι _ ∈ E; rw [AlgHom.commutes]; exact E.algebraMap_mem c }
    have hle : (RatFunc k)⟮α⟯ ≤ S :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hα_mem)
    exact hle (hα.symm ▸ IntermediateField.mem_top)
  let φ : F →ₐ[RatFunc k] E :=
    { toFun := fun y ↦ ⟨ι y, hrange y⟩
      map_one' := Subtype.ext (map_one ι)
      map_mul' := fun a b ↦ Subtype.ext (map_mul ι a b)
      map_zero' := Subtype.ext (map_zero ι)
      map_add' := fun a b ↦ Subtype.ext (map_add ι a b)
      commutes' := fun c ↦ Subtype.ext (ι.commutes c) }
  exact ⟨p, E, hp_sep, hsf, hfin, hgal, φ, fun a b h ↦ ι.injective (congrArg Subtype.val h)⟩

/-- Construct the natural field map `RatFunc k →+* RatFunc k'` induced by `k →+* k'`. -/
private noncomputable def ratFuncMapRingHom
    {k k' : Type*} [Field k] [Field k'] [Algebra k k'] :
    RatFunc k →+* RatFunc k' :=
  IsFractionRing.lift (g := (algebraMap k'[X] (RatFunc k')).comp
    (Polynomial.mapRingHom (algebraMap k k')))
    ((IsFractionRing.injective k'[X] (RatFunc k')).comp
      (Polynomial.map_injective _ (algebraMap k k').injective))

private lemma ratFuncMapRingHom_algebraMap
    {k k' : Type*} [Field k] [Field k'] [Algebra k k'] (p : k[X]) :
    ratFuncMapRingHom (k := k) (k' := k') (algebraMap k[X] (RatFunc k) p) =
      algebraMap k'[X] (RatFunc k') (p.map (algebraMap k k')) :=
  IsFractionRing.lift_algebraMap _ p

private lemma ratFuncMapRingHom_X
    {k k' : Type*} [Field k] [Field k'] [Algebra k k'] :
    ratFuncMapRingHom (k := k) (k' := k') RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, ratFuncMapRingHom_algebraMap, Polynomial.map_X,
    RatFunc.algebraMap_X]

private lemma ratFuncMapRingHom_C
    {k k' : Type*} [Field k] [Field k'] [Algebra k k'] (c : k) :
    ratFuncMapRingHom (k := k) (k' := k') (algebraMap k (RatFunc k) c) =
      algebraMap k' (RatFunc k') (algebraMap k k' c) := by
  rw [IsScalarTower.algebraMap_apply k k[X] (RatFunc k),
    Polynomial.algebraMap_eq, ratFuncMapRingHom_algebraMap, Polynomial.map_C,
    ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply k' k'[X] (RatFunc k')]

/-- Given opaque field types `k ⊆ kE ⊆ k'`, `F ⊆ E`, `F ⊆ F' ⊆ E'`, with `E / k(x)` a separable
splitting field of `p` and `E' = E · k'`, `F' = F · k'` constant extensions with `|k'| = r²`,
establish both the Bombieri upper bound and the Galois-covering lower bound on
`N_n = ∑_{deg P ∣ n} deg P`. -/
private lemma hasse_weil_extension_bounds
    {k kE k' F E E' F' : Type*}
    [Field k] [Finite k] [Field kE] [Finite kE] [Field k'] [Finite k']
    [Field F] [Field E] [Field E'] [Field F']
    [Algebra k F] [Algebra (RatFunc k) F]
    [Algebra k E] [Algebra (RatFunc k) E] [Algebra F E]
    [IsScalarTower k (RatFunc k) E] [IsScalarTower (RatFunc k) F E]
    [FiniteDimensional (RatFunc k) E]
    [Algebra kE E] [Algebra kE k'] [Algebra k k']
    [FiniteDimensional kE k'] [FiniteDimensional k k']
    [Algebra E E'] [Algebra kE E'] [Algebra k' E'] [Algebra k E'] [Algebra F E']
    [IsScalarTower kE E E'] [IsScalarTower kE k' E']
    [IsScalarTower k k' E'] [IsScalarTower k E E'] [IsScalarTower F E E']
    [Algebra F F'] [Algebra k' F'] [Algebra k F'] [Algebra F' E']
    [IsScalarTower k k' F'] [IsScalarTower k F F'] [IsScalarTower F F' E']
    [IsScalarTower k' F' E']
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hE_kE : IsFunctionField kE E) (hex_kE : IsIntegrallyClosedIn kE E)
    {x : F} (hx : Transcendental k x) (hx_X : algebraMap (RatFunc k) F RatFunc.X = x)
    {p : (RatFunc k)[X]} (hp_sep : p.Separable)
    (hsf_E : Polynomial.IsSplittingField (RatFunc k) E p)
    (htop_E' : constantCompositum E k' E' = ⊤) (htop_F' : constantCompositum F k' F' = ⊤)
    {n r : ℕ} (hfinrank_k_k' : Module.finrank k k' = n)
    (hcard_k' : Nat.card k' = Nat.card k ^ n) (hcard_sq : Nat.card k' = r ^ 2)
    (hr_gt_g : (genus k F + 1) ^ 2 < r) (hr_gt_gE : (genus kE E + 1) ^ 2 < r)
    (Q' : Place k' E') (hQ'deg : Q'.degree = 1) :
    let Nn := ∑ P ∈ (Place.finite_setOf_degree_le hF n).toFinset.filter (fun P ↦ P.degree ∣ n),
      P.degree
    let D := Module.finrank (RatFunc k) E
    let gE := genus kE E
    Nn ≤ Nat.card k ^ n + (2 * genus k F + 1) * r ∧
    Nat.card k ^ n + 1 ≤ Nn + D * (2 * gE + 2 * D) + D * ((2 * gE + 1) * r + 1) := by
  classical
  set q := Nat.card k
  set g := genus k F
  set gE := genus kE E
  set D := Module.finrank (RatFunc k) E
  let _ : Algebra.IsSeparable kE k' := Algebra.IsAlgebraic.isSeparable_of_perfectField
  let _ : Algebra.IsSeparable k k' := Algebra.IsAlgebraic.isSeparable_of_perfectField
  let _ : FiniteDimensional E E' :=
    finiteDimensional_of_constantCompositum_eq_top (k := kE) htop_E'
  have hE'_ff : IsFunctionField k' E' := hE_kE.of_constantCompositum_eq_top htop_E'
  have hex_E' : IsIntegrallyClosedIn k' E' :=
    IsIntegrallyClosedIn.of_constantCompositum_eq_top hex_kE htop_E'
  have hg_E' : genus k' E' = gE :=
    genus_eq_genus_of_constantCompositum_eq_top hE_kE hex_kE htop_E'
  have hF'_ff : IsFunctionField k' F' := hF.of_constantCompositum_eq_top htop_F'
  have hex_F' : IsIntegrallyClosedIn k' F' :=
    IsIntegrallyClosedIn.of_constantCompositum_eq_top hex htop_F'
  have hg_F' : genus k' F' = g :=
    genus_eq_genus_of_constantCompositum_eq_top hF hex htop_F'
  have hNn_eq : Nat.card {P' : Place k' F' | P'.degree = 1} =
      ∑ P ∈ (Place.finite_setOf_degree_le hF n).toFinset.filter (fun P ↦ P.degree ∣ n),
        P.degree := by
    simpa only [hfinrank_k_k'] using
      natCard_rationalPlaces_constantCompositum_finite hF hex htop_F'
  -- Upper bound via `natCard_rationalPlaces_le_of_isSquare`.
  have hupper : Nat.card {P' : Place k' F' | P'.degree = 1} ≤ q ^ n + (2 * g + 1) * r := by
    have hb := natCard_rationalPlaces_le_of_isSquare hF'_ff hex_F' hcard_sq (hg_F' ▸ hr_gt_g)
    rwa [hcard_k', hg_F'] at hb
  -- Lower bound via `finrank_mul_card_add_one_le_of_galois` on `RatFunc k' ≤ F' ≤ E'`.
  have hxF' : Transcendental k' (algebraMap F F' x) :=
    ((transcendental_algebraMap_iff (algebraMap F F').injective).mpr hx).extendScalars k'
  let _ : Algebra (RatFunc k') F' := ratFuncAlgebraOfTranscendental hxF'
  have _ : IsScalarTower k' (RatFunc k') F' :=
    isScalarTower_ratFuncAlgebraOfTranscendental hxF'
  let _ : Algebra (RatFunc k') E' :=
    ((algebraMap F' E').comp (algebraMap (RatFunc k') F')).toAlgebra
  have _ : IsScalarTower (RatFunc k') F' E' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower k' (RatFunc k') E' := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap k' E' c = algebraMap F' E' (algebraMap (RatFunc k') F' (algebraMap k' _ c))
    rw [← IsScalarTower.algebraMap_apply k' (RatFunc k') F',
      ← IsScalarTower.algebraMap_apply k' F' E']
  have hmap_comm : ∀ z : RatFunc k,
      algebraMap (RatFunc k') E' (ratFuncMapRingHom z) =
        algebraMap E E' (algebraMap (RatFunc k) E z) := by
    have hpoly : ∀ f : k[X],
        algebraMap (RatFunc k') E' (ratFuncMapRingHom (algebraMap k[X] (RatFunc k) f)) =
          algebraMap E E' (algebraMap (RatFunc k) E (algebraMap k[X] (RatFunc k) f)) := by
      intro f
      rw [ratFuncMapRingHom_algebraMap]
      induction f using Polynomial.induction_on' with
      | add f₁ f₂ ih₁ ih₂ => simp only [Polynomial.map_add, map_add, ih₁, ih₂]
      | monomial j c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_C, Polynomial.map_X]
        simp only [map_mul, map_pow, ← Polynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply k' k'[X] (RatFunc k'),
          ← IsScalarTower.algebraMap_apply k k[X] (RatFunc k), RatFunc.algebraMap_X]
        have hC : algebraMap (RatFunc k') E' (algebraMap k' (RatFunc k') (algebraMap k k' c)) =
            algebraMap E E' (algebraMap (RatFunc k) E (algebraMap k (RatFunc k) c)) := by
          rw [← IsScalarTower.algebraMap_apply k' (RatFunc k') E',
            ← IsScalarTower.algebraMap_apply k k' E',
            ← IsScalarTower.algebraMap_apply k (RatFunc k) E,
            ← IsScalarTower.algebraMap_apply k E E']
        have hX : algebraMap (RatFunc k') E' RatFunc.X =
            algebraMap E E' (algebraMap (RatFunc k) E RatFunc.X) := by
          change algebraMap F' E' (algebraMap (RatFunc k') F' RatFunc.X) = _
          rw [algebraMap_ratFuncAlgebraOfTranscendental_X hxF',
            ← IsScalarTower.algebraMap_apply F F' E',
            IsScalarTower.algebraMap_apply F E E',
            IsScalarTower.algebraMap_apply (RatFunc k) F E, hx_X]
        rw [hC, hX]
    intro z
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := k[X]) z
    simp only [map_div₀, hpoly]
  -- Show `E'` is the splitting field of `p' = p.map ratFuncMapRingHom` over `RatFunc k'`.
  let p' : (RatFunc k')[X] := p.map ratFuncMapRingHom
  have hp'_sep : p'.Separable := hp_sep.map
  have hp'_splits : (p'.map (algebraMap (RatFunc k') E')).Splits := by
    have hcomp : p'.map (algebraMap (RatFunc k') E') =
        (p.map (algebraMap (RatFunc k) E)).map (algebraMap E E') := by
      rw [Polynomial.map_map, Polynomial.map_map]
      congr 1; exact RingHom.ext hmap_comm
    rw [hcomp]
    exact hsf_E.splits.map (algebraMap E E')
  have hE'_adjoin : Algebra.adjoin (RatFunc k') (p'.rootSet E') = ⊤ := by
    rw [eq_top_iff]
    have hE_le : ∀ y : E, algebraMap E E' y ∈ Algebra.adjoin (RatFunc k') (p'.rootSet E') := by
      let sub : Subalgebra (RatFunc k) E :=
        { carrier := {w : E | algebraMap E E' w ∈ Algebra.adjoin (RatFunc k') (p'.rootSet E')}
          mul_mem' := fun ha hb ↦ by
            simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢; exact mul_mem ha hb
          one_mem' := by simp only [Set.mem_ofPred_eq, map_one]; exact one_mem _
          add_mem' := fun ha hb ↦ by
            simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢; exact add_mem ha hb
          zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]; exact zero_mem _
          algebraMap_mem' := fun z ↦ by
            simp only [Set.mem_ofPred_eq, ← hmap_comm z]
            exact Subalgebra.algebraMap_mem _ _ }
      have hsub_top : sub = ⊤ := by
        rw [eq_top_iff, ← hsf_E.adjoin_rootSet]
        refine Algebra.adjoin_le fun w hw ↦ ?_
        change algebraMap E E' w ∈ Algebra.adjoin (RatFunc k') (p'.rootSet E')
        refine Algebra.subset_adjoin ?_
        rw [Polynomial.mem_rootSet] at hw ⊢
        refine ⟨Polynomial.map_ne_zero hw.1, ?_⟩
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        have hcomp : (algebraMap (RatFunc k') E').comp ratFuncMapRingHom =
            (algebraMap E E').comp (algebraMap (RatFunc k) E) := RingHom.ext hmap_comm
        rw [hcomp]
        have h1 : Polynomial.eval₂ ((algebraMap E E').comp (algebraMap (RatFunc k) E))
            (algebraMap E E' w) p = algebraMap E E' (Polynomial.aeval w p) := by
          rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
        rw [h1, hw.2, map_zero]
      intro y
      have hy : y ∈ sub := hsub_top.symm ▸ Algebra.mem_top
      exact hy
    let bk' := Module.finBasis kE k'
    have hspan_E : Submodule.span E (Set.range (algebraMap k' E' ∘ bk')) = ⊤ :=
      span_range_algebraMap_comp_of_constantCompositum_eq_top (k := kE) htop_E' bk'
    intro y _
    have hy : y ∈ Submodule.span E (Set.range (algebraMap k' E' ∘ bk')) :=
      hspan_E.symm ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun z _ ↦
      z ∈ Algebra.adjoin (RatFunc k') (p'.rootSet E')) ?_ (zero_mem _)
      (fun _ _ _ _ ha hb ↦ add_mem ha hb) (fun w z _ hz ↦ ?_) hy
    · rintro _ ⟨j, rfl⟩
      change algebraMap k' E' (bk' j) ∈ Algebra.adjoin (RatFunc k') (p'.rootSet E')
      rw [IsScalarTower.algebraMap_apply k' (RatFunc k') E']
      exact Subalgebra.algebraMap_mem _ _
    · rw [Algebra.smul_def]
      exact mul_mem (hE_le w) hz
  have hsf_E' : Polynomial.IsSplittingField (RatFunc k') E' p' := ⟨hp'_splits, hE'_adjoin⟩
  let _ : FiniteDimensional (RatFunc k') E' :=
    Polynomial.IsSplittingField.finiteDimensional E' p'
  let _ : Normal (RatFunc k') E' := Normal.of_isSplittingField p'
  let _ : Algebra.IsSeparable (RatFunc k') E' :=
    Algebra.isSeparable_of_separable_splitting_field (RatFunc k') E' hp'_sep
  let _ : IsGalois (RatFunc k') E' := {}
  -- Bound `[E' : RatFunc k'] ≤ [E : RatFunc k] = D`.
  have hfinrank_le : Module.finrank (RatFunc k') E' ≤ D := by
    let bE := Module.finBasis (RatFunc k) E
    have hspan :
        Submodule.span (RatFunc k') (Set.range (fun i ↦ algebraMap E E' (bE i))) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      have hE_sub : ∀ w : E, algebraMap E E' w ∈
          Submodule.span (RatFunc k') (Set.range (fun i ↦ algebraMap E E' (bE i))) := fun w ↦ by
        have hw := bE.sum_repr w
        rw [← hw, map_sum]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        rw [Algebra.smul_def, map_mul, ← hmap_comm, ← Algebra.smul_def]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      let bk' := Module.finBasis kE k'
      have hspan_E : Submodule.span E (Set.range (algebraMap k' E' ∘ bk')) = ⊤ :=
        span_range_algebraMap_comp_of_constantCompositum_eq_top (k := kE) htop_E' bk'
      have hy' : y ∈ Submodule.span E (Set.range (algebraMap k' E' ∘ bk')) :=
        hspan_E.symm ▸ Submodule.mem_top
      refine Submodule.span_induction ?_ (Submodule.zero_mem _)
        (fun _ _ _ _ ↦ Submodule.add_mem _) (fun w z _ hz ↦ ?_) hy'
      · rintro _ ⟨j, rfl⟩
        have h1 := hE_sub 1
        rw [map_one] at h1
        have hc : algebraMap k' E' (bk' j) = algebraMap k' (RatFunc k') (bk' j) • (1 : E') := by
          rw [Algebra.smul_def, mul_one, ← IsScalarTower.algebraMap_apply k' (RatFunc k') E']
        change algebraMap k' E' (bk' j) ∈ _
        rw [hc]
        exact Submodule.smul_mem _ _ h1
      · refine Submodule.span_induction ?_ (by simp)
          (fun a b _ _ ha hb ↦ by rw [smul_add]; exact Submodule.add_mem _ ha hb)
          (fun t a _ ha ↦ by
            have hcomm : w • (t • a) = t • (w • a) := by
              rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]; ring
            rw [hcomm]; exact Submodule.smul_mem _ _ ha) hz
        rintro _ ⟨i, rfl⟩
        rw [Algebra.smul_def, ← map_mul]
        exact hE_sub (w * bE i)
    have hcard :=
      finrank_span_le_card (R := RatFunc k') (Set.range (fun i ↦ algebraMap E E' (bE i)))
    rw [hspan, finrank_top] at hcard
    calc Module.finrank (RatFunc k') E'
        ≤ (Set.range (fun i ↦ algebraMap E E' (bE i))).toFinset.card := hcard
      _ = (Finset.univ.image (fun i ↦ algebraMap E E' (bE i))).card := by
          rw [Set.toFinset_range]
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = D := by simp [D]
  have hlower_raw := finrank_mul_card_add_one_le_of_galois (k := k') (F := F') (E := E')
    hex_E' Q' hQ'deg hcard_sq (hg_E' ▸ hr_gt_gE)
  rw [hcard_k', hg_E'] at hlower_raw
  let _ : FiniteDimensional F' E' := Module.Finite.of_restrictScalars_finite (RatFunc k') F' E'
  have hFE_pos : 1 ≤ Module.finrank F' E' := Module.finrank_pos
  have hlower : q ^ n + 1 ≤ Nat.card {P' : Place k' F' | P'.degree = 1} +
      D * (2 * gE + 2 * D) + D * ((2 * gE + 1) * r + 1) := by
    have h1 : Module.finrank F' E' * (q ^ n + 1) ≤
        Module.finrank F' E' * Nat.card {P' : Place k' F' | P'.degree = 1} +
        Module.finrank F' E' * (D * (2 * gE + 2 * D) + D * ((2 * gE + 1) * r + 1)) := by
      have hA : Module.finrank (RatFunc k') E' * (2 * gE + 2 * Module.finrank (RatFunc k') E') ≤
          D * (2 * gE + 2 * D) :=
        Nat.mul_le_mul hfinrank_le (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hfinrank_le) _)
      have hB : (Module.finrank (RatFunc k') E' - Module.finrank F' E') *
            ((2 * gE + 1) * r + 1) ≤ D * ((2 * gE + 1) * r + 1) :=
        Nat.mul_le_mul_right _ (le_trans (Nat.sub_le _ _) hfinrank_le)
      have hC' : D * (2 * gE + 2 * D) + D * ((2 * gE + 1) * r + 1) ≤
          Module.finrank F' E' * (D * (2 * gE + 2 * D) + D * ((2 * gE + 1) * r + 1)) :=
        Nat.le_mul_of_pos_left _ hFE_pos
      omega
    rw [← Nat.mul_add] at h1
    have h2 := Nat.le_of_mul_le_mul_left h1 hFE_pos
    omega
  rw [← hNn_eq]
  exact ⟨hupper, hlower⟩

/-- Construct `F' = F · k'` inside an opaque constant extension `E' = E · k'` and apply
`hasse_weil_extension_bounds`. -/
private lemma hasse_weil_at_E'
    {k kE k' F E E' : Type*}
    [Field k] [Finite k] [Field kE] [Finite kE] [Field k']
    [Field F] [Field E] [Field E']
    [Algebra k F] [Algebra (RatFunc k) F]
    [Algebra k E] [Algebra (RatFunc k) E] [Algebra F E]
    [IsScalarTower k (RatFunc k) E] [IsScalarTower (RatFunc k) F E] [IsScalarTower k F E]
    [FiniteDimensional (RatFunc k) E]
    [Algebra k kE] [Algebra kE E] [IsScalarTower k kE E] [FiniteDimensional k kE]
    [Algebra kE k'] [FiniteDimensional kE k']
    [Algebra E E'] [Algebra kE E'] [Algebra k' E']
    [IsScalarTower kE E E'] [IsScalarTower kE k' E']
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hE_kE : IsFunctionField kE E) (hex_kE : IsIntegrallyClosedIn kE E)
    {x : F} (hx : Transcendental k x) (hx_X : algebraMap (RatFunc k) F RatFunc.X = x)
    {p : (RatFunc k)[X]} (hp_sep : p.Separable)
    (hsf_E : Polynomial.IsSplittingField (RatFunc k) E p)
    (htop_E' : constantCompositum E k' E' = ⊤)
    (Q₀ : Place kE E) {n nE r : ℕ}
    (hfinrank_kE_k' : Module.finrank kE k' = nE)
    (hnE_mul : Module.finrank k kE * nE = n)
    (hd₀_dvd_nE : Q₀.degree ∣ nE) (hn_sq : Nat.card k ^ n = r ^ 2)
    (hr_gt_g : (genus k F + 1) ^ 2 < r) (hr_gt_gE : (genus kE E + 1) ^ 2 < r) :
    let Nn := ∑ P ∈ (Place.finite_setOf_degree_le hF n).toFinset.filter (fun P ↦ P.degree ∣ n),
      P.degree
    let D := Module.finrank (RatFunc k) E
    let gE := genus kE E
    Nn ≤ Nat.card k ^ n + (2 * genus k F + 1) * r ∧
    Nat.card k ^ n + 1 ≤ Nn + D * (2 * gE + 2 * D) + D * ((2 * gE + 1) * r + 1) := by
  classical
  let _ : Algebra k k' := ((algebraMap kE k').comp (algebraMap k kE)).toAlgebra
  have _ : IsScalarTower k kE k' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra k E' := ((algebraMap kE E').comp (algebraMap k kE)).toAlgebra
  have _ : IsScalarTower k kE E' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower k k' E' := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap kE E' (algebraMap k kE c) = algebraMap k' E' (algebraMap kE k' _)
    exact IsScalarTower.algebraMap_apply kE k' E' _
  have _ : IsScalarTower k E E' := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap kE E' (algebraMap k kE c) = algebraMap E E' (algebraMap k E c)
    rw [IsScalarTower.algebraMap_apply k kE E, ← IsScalarTower.algebraMap_apply kE E E']
  let _ : Algebra F E' := ((algebraMap E E').comp (algebraMap F E)).toAlgebra
  have _ : IsScalarTower F E E' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower k F E' := IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k E E', IsScalarTower.algebraMap_apply k F E,
      ← IsScalarTower.algebraMap_apply F E E']
  let _ : FiniteDimensional k k' := Module.Finite.trans kE k'
  let _ : Finite k' := Module.finite_of_finite k
  let _ : Algebra.IsSeparable kE k' := Algebra.IsAlgebraic.isSeparable_of_perfectField
  let _ : FiniteDimensional E E' :=
    finiteDimensional_of_constantCompositum_eq_top (k := kE) htop_E'
  have hfinrank_k_k' : Module.finrank k k' = n := by
    rw [← Module.finrank_mul_finrank k kE k', hfinrank_kE_k', hnE_mul]
  have hcard_k' : Nat.card k' = Nat.card k ^ n := by
    let _ : Fintype k := Fintype.ofFinite k
    let _ : Fintype k' := Fintype.ofFinite k'
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := k), hfinrank_k_k',
      Nat.card_eq_fintype_card]
  have hcard_sq : Nat.card k' = r ^ 2 := hcard_k'.trans hn_sq
  have hd₀_pos : 0 < Q₀.degree := Q₀.one_le_degree_of_isFunctionField hE_kE
  have hncard := ncard_setOf_restrict_eq_of_constantCompositum_finite hE_kE hex_kE htop_E' Q₀
  have hne : ({Q' : Place k' E' | Q'.restrict kE E = Q₀}).Nonempty :=
    Set.nonempty_of_ncard_ne_zero
      (by rw [hncard, hfinrank_kE_k', Nat.gcd_eq_left hd₀_dvd_nE]; omega)
  obtain ⟨Q', hQ'res⟩ := hne
  have hQ'deg : Q'.degree = 1 := by
    rw [degree_of_constantCompositum_finite hE_kE hex_kE htop_E' Q', hQ'res, hfinrank_kE_k',
      Nat.gcd_eq_left hd₀_dvd_nE, Nat.div_self hd₀_pos]
  let F' : IntermediateField F E' := constantCompositum F k' E'
  have hsub_k'_F' : ∀ c : k', algebraMap k' E' c ∈ F' := fun c ↦
    algebraMap_mem_constantCompositum F k' E' c
  let _ : Algebra k' F' :=
    ((algebraMap k' E').codRestrict F'.toSubring hsub_k'_F').toAlgebra
  have _ : IsScalarTower k k' F' := IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext <| by
    change algebraMap k E' c = algebraMap k' E' (algebraMap k k' c)
    exact IsScalarTower.algebraMap_apply k k' E' c
  have _ : IsScalarTower k' F' E' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower k F F' := IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext <| by
    change algebraMap k E' c = algebraMap F E' (algebraMap k F c)
    exact IsScalarTower.algebraMap_apply k F E' c
  have htop_F' : constantCompositum F k' F' = ⊤ := by
    refine eq_top_iff.mpr fun y _ ↦ ?_
    have hle : F' ≤ (constantCompositum F k' F').map F'.val := by
      change constantCompositum F k' E' ≤ _
      rw [constantCompositum_def]
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro _ ⟨c, rfl⟩
      exact ⟨⟨algebraMap k' E' c, hsub_k'_F' c⟩,
        algebraMap_mem_constantCompositum F k' F' c, rfl⟩
    obtain ⟨w, hw, hwy⟩ := hle y.property
    exact Subtype.ext hwy ▸ hw
  exact hasse_weil_extension_bounds (k := k) (kE := kE) (k' := k') (F := F) (E := E) (E' := E')
    (F' := F') hF hex hE_kE hex_kE hx hx_X hp_sep hsf_E htop_E' htop_F' hfinrank_k_k' hcard_k'
    hcard_sq hr_gt_g hr_gt_gE Q' hQ'deg

/-- Given an opaque Galois closure `E / k(x)` of `F / k(x)` with exact constant field `kE`, deduce
the Hasse--Weil inequality for `F / k`. -/
private lemma hasse_weil_of_galois_closure
    {k kE F E : Type*} [Field k] [Finite k] [Field kE] [Finite kE] [Field F] [Field E]
    [Algebra k F] [Algebra (RatFunc k) F]
    [Algebra k E] [Algebra (RatFunc k) E] [Algebra F E]
    [IsScalarTower k (RatFunc k) E] [IsScalarTower (RatFunc k) F E] [IsScalarTower k F E]
    [FiniteDimensional (RatFunc k) E]
    [Algebra k kE] [Algebra kE E] [IsScalarTower k kE E] [FiniteDimensional k kE]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hE_kE : IsFunctionField kE E) (hex_kE : IsIntegrallyClosedIn kE E)
    {x : F} (hx : Transcendental k x) (hx_X : algebraMap (RatFunc k) F RatFunc.X = x)
    {p : (RatFunc k)[X]} (hp_sep : p.Separable)
    (hsf_E : Polynomial.IsSplittingField (RatFunc k) E p) :
    |(Nat.card {P : Place k F | P.degree = 1} : ℝ) - ((Nat.card k : ℝ) + 1)| ≤
      2 * (genus k F : ℝ) * Real.sqrt (Nat.card k : ℝ) := by
  classical
  set q := Nat.card k
  set g := genus k F
  have hq2 : 2 ≤ q := by have := Finite.one_lt_card (α := k); omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  obtain ⟨α, htrace⟩ := exists_frobenius_roots_and_trace_formula hF hex
  obtain ⟨Q₀⟩ := Place.nonempty hE_kE
  obtain ⟨P₀⟩ := Place.nonempty hF
  set dE := Module.finrank k kE
  set d₀ := Q₀.degree
  set dF := P₀.degree
  have hdE_pos : 0 < dE := Module.finrank_pos
  have hd₀_pos : 0 < d₀ := Q₀.one_le_degree_of_isFunctionField hE_kE
  have hdF_pos : 0 < dF := P₀.one_le_degree_of_isFunctionField hF
  set M₀ : ℕ := 2 * dE * d₀ * dF
  have hM₀_pos : 0 < M₀ := by positivity
  set gE := genus kE E
  set D := Module.finrank (RatFunc k) E
  set C_nat : ℕ := max (2 * g + 1) (D * (2 * gE + 2 * D) + D * (2 * gE + 2))
  set m₀ : ℕ := (max g gE + 1) ^ 2 + 1
  have htwo_sided : ∀ m : ℕ, m₀ ≤ m →
      ‖∑ i : Fin (2 * g), α i ^ (M₀ * m)‖ ≤
        (C_nat : ℝ) * (Real.sqrt (q : ℝ)) ^ (M₀ * m) := by
    intro m hm
    set n : ℕ := M₀ * m
    have hm_pos : 0 < m := by omega
    have hn_pos : 0 < n := Nat.mul_pos hM₀_pos hm_pos
    have hdE_dvd_n : dE ∣ n := ⟨2 * d₀ * dF * m, by dsimp only [n, M₀]; ring⟩
    set nE : ℕ := n / dE
    have hnE_pos : 0 < nE := Nat.div_pos (Nat.le_of_dvd hn_pos hdE_dvd_n) hdE_pos
    have hnE_mul : dE * nE = n := Nat.mul_div_cancel' hdE_dvd_n
    have hd₀_dvd_nE : d₀ ∣ nE := by
      have h1 : dE * d₀ ∣ dE * nE := by
        rw [hnE_mul]; exact ⟨2 * dF * m, by dsimp only [n, M₀]; ring⟩
      exact (mul_dvd_mul_iff_left (Nat.ne_of_gt hdE_pos)).mp h1
    set r : ℕ := q ^ (dE * d₀ * dF * m)
    have hn_sq : q ^ n = r ^ 2 := by
      rw [← pow_mul]; congr 1; dsimp only [n, M₀]; ring
    have hr_gt_max : (max g gE + 1) ^ 2 < r := by
      have hexp_ge : m ≤ dE * d₀ * dF * m := Nat.le_mul_of_pos_left m (by positivity)
      calc (max g gE + 1) ^ 2 < m := by omega
        _ ≤ dE * d₀ * dF * m := hexp_ge
        _ < 2 ^ (dE * d₀ * dF * m) := Nat.lt_two_pow_self
        _ ≤ q ^ (dE * d₀ * dF * m) := Nat.pow_le_pow_left hq2 _
    have hr_gt_g : (g + 1) ^ 2 < r :=
      lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.add_le_add_right (le_max_left g gE) 1) 2) hr_gt_max
    have hr_gt_gE : (gE + 1) ^ 2 < r :=
      lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.add_le_add_right (le_max_right g gE) 1) 2) hr_gt_max
    obtain ⟨E', k', hfin_kE_k', _, htop_E', hfinrank_kE_k'⟩ :=
      finiteField_exists_constantCompositum_finrank_eq (k := kE) (F := E) hnE_pos
    let _ : FiniteDimensional kE k' := hfin_kE_k'
    obtain ⟨hupper, hlower⟩ := hasse_weil_at_E' (k := k) (kE := kE) (k' := k') (F := F) (E := E)
      (E' := E') hF hex hE_kE hex_kE hx hx_X hp_sep hsf_E htop_E' Q₀ hfinrank_kE_k' hnE_mul
      hd₀_dvd_nE hn_sq hr_gt_g hr_gt_gE
    set Nn := ∑ P ∈ (Place.finite_setOf_degree_le hF n).toFinset.filter (fun P ↦ P.degree ∣ n),
      P.degree
    have htr : (Nn : ℂ) = (q : ℂ) ^ n + 1 - ∑ i : Fin (2 * g), α i ^ n := htrace n hn_pos
    have hsum_eq : ∑ i : Fin (2 * g), α i ^ n =
        ((((q ^ n + 1 : ℕ) : ℝ) - (Nn : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_natCast,
        Nat.cast_add, Nat.cast_pow, Nat.cast_one]
      linear_combination htr
    rw [hsum_eq, Complex.norm_real, Real.norm_eq_abs]
    have hsqrt_pow : (Real.sqrt (q : ℝ)) ^ n = (r : ℝ) := by
      have hn_even : n = 2 * (dE * d₀ * dF * m) := by dsimp only [n, M₀]; ring
      rw [hn_even, pow_mul, Real.sq_sqrt hq_pos.le]
      simp [r]
    rw [hsqrt_pow]
    have hr1 : 1 ≤ r := by
      have : 1 ≤ (g + 1) ^ 2 := Nat.one_le_pow 2 (g + 1) (by omega)
      omega
    rw [abs_le]
    constructor
    · have h1 : (Nn : ℝ) ≤ (q : ℝ) ^ n + ((2 * g + 1 : ℕ) : ℝ) * (r : ℝ) := by
        exact_mod_cast hupper
      have h2 : ((2 * g + 1 : ℕ) : ℝ) ≤ (C_nat : ℝ) := by exact_mod_cast le_max_left _ _
      push_cast
      nlinarith
    · have h1 : (q : ℝ) ^ n + 1 - (Nn : ℝ) ≤
          ((D * (2 * gE + 2 * D) : ℕ) : ℝ) + ((D * ((2 * gE + 1) * r + 1) : ℕ) : ℝ) := by
        have hcast : ((q ^ n + 1 : ℕ) : ℝ) ≤
            (Nn : ℝ) + ((D * (2 * gE + 2 * D) : ℕ) : ℝ) +
              ((D * ((2 * gE + 1) * r + 1) : ℕ) : ℝ) := by exact_mod_cast hlower
        push_cast at hcast ⊢
        linarith
      have h2 : ((D * (2 * gE + 2 * D) + D * (2 * gE + 2) : ℕ) : ℝ) ≤ (C_nat : ℝ) := by
        exact_mod_cast le_max_right _ _
      have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      have h3 : (D : ℝ) * (2 * (gE : ℝ) + 2 * (D : ℝ)) ≤
          (D : ℝ) * (2 * (gE : ℝ) + 2 * (D : ℝ)) * (r : ℝ) :=
        le_mul_of_one_le_right (by positivity) hr1R
      have h4 : (D : ℝ) ≤ (D : ℝ) * (r : ℝ) :=
        le_mul_of_one_le_right (by positivity) hr1R
      push_cast at h1 h2 ⊢
      nlinarith
  have hnorm_le : ∀ i : Fin (2 * g), ‖α i‖ ≤ Real.sqrt (q : ℝ) :=
    norm_le_of_power_sum_bound α hM₀_pos (Real.sqrt_pos.mpr hq_pos) m₀ htwo_sided
  have htr1 := htrace 1 Nat.one_pos
  have hN1_eq : ∑ P ∈ (Place.finite_setOf_degree_le hF 1).toFinset.filter (fun P ↦ P.degree ∣ 1),
      P.degree = Nat.card {P : Place k F | P.degree = 1} := by
    have hfin : ({P : Place k F | P.degree = 1}).Finite :=
      (Place.finite_setOf_degree_le hF 1).subset fun P hP ↦ le_of_eq hP
    have hset : (Place.finite_setOf_degree_le hF 1).toFinset.filter (fun P ↦ P.degree ∣ 1) =
        hfin.toFinset := by
      ext P
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Nat.dvd_one]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨le_of_eq h, h⟩⟩
    rw [hset, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin, Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun P hP ↦ hfin.mem_toFinset.mp hP
  rw [hN1_eq, pow_one] at htr1
  have hdiff : (((Nat.card {P : Place k F | P.degree = 1} : ℝ) - ((q : ℝ) + 1) : ℝ) : ℂ) =
      -∑ i : Fin (2 * g), α i := by
    push_cast
    have h1 : ∑ i : Fin (2 * g), α i ^ 1 = ∑ i : Fin (2 * g), α i := by simp
    rw [h1] at htr1
    linear_combination htr1
  calc |(Nat.card {P : Place k F | P.degree = 1} : ℝ) - ((q : ℝ) + 1)|
      = ‖(((Nat.card {P : Place k F | P.degree = 1} : ℝ) - ((q : ℝ) + 1) : ℝ) : ℂ)‖ :=
        (Complex.norm_real _).symm
    _ = ‖-∑ i : Fin (2 * g), α i‖ := by rw [hdiff]
    _ = ‖∑ i : Fin (2 * g), α i‖ := norm_neg _
    _ ≤ ∑ i : Fin (2 * g), ‖α i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (2 * g), Real.sqrt (q : ℝ) := Finset.sum_le_sum fun i _ ↦ hnorm_le i
    _ = 2 * (g : ℝ) * Real.sqrt (q : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
          Nat.cast_ofNat]

/-- **The Hasse--Weil theorem (Riemann Hypothesis for curves over finite fields)**
(Bombieri 1974 / Stichtenoth, Theorem 5.2.3): for any algebraic function field `F / k` of one
variable over an exact finite constant field `k` with `q = |k|` and genus `g = genus k F`,

`|(N_1(F / k) : ℝ) - (q + 1)| ≤ 2 g √q`. -/
theorem abs_natCard_rationalPlaces_sub_le_two_mul_genus_mul_sqrt
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    |(Nat.card {P : Place k F | P.degree = 1} : ℝ) - ((Nat.card k : ℝ) + 1)| ≤
      2 * (genus k F : ℝ) * Real.sqrt (Nat.card k : ℝ) := by
  classical
  obtain ⟨x, hx, hsep_x⟩ := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField
  let _ := ratFuncAlgebraOfTranscendental hx
  have _ := isScalarTower_ratFuncAlgebraOfTranscendental hx
  let _ : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
  let _ : FiniteDimensional (RatFunc k) F :=
    finiteDimensional_ratFuncAlgebraOfTranscendental hx
  let _ : Algebra.IsSeparable (RatFunc k) F :=
    isSeparable_ratFuncAlgebraOfTranscendental hx
  obtain ⟨p, E, hp_sep, hsf_E, hfin_E, _, φF, _⟩ :=
    exists_splitting_galois_over_ratFunc (k := k) (F := F)
  let _ : Algebra F E := φF.toRingHom.toAlgebra
  have _ : IsScalarTower (RatFunc k) F E :=
    IsScalarTower.of_algebraMap_eq fun z ↦ (φF.commutes z).symm
  have _ : IsScalarTower k (RatFunc k) E := IsScalarTower.of_algebraMap_eq fun c ↦
    Subtype.ext (IsScalarTower.algebraMap_apply k (RatFunc k) (AlgebraicClosure F) c)
  have _ : IsScalarTower k F E := IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k (RatFunc k) E,
      IsScalarTower.algebraMap_apply k (RatFunc k) F,
      IsScalarTower.algebraMap_apply (RatFunc k) F E]
  have hE_ff : IsFunctionField k E := isFunctionField_iff_functionField.mpr inferInstance
  obtain ⟨kE, hfin_kE, hE_kE, hex_kE⟩ := hE_ff.exists_intermediateField_isIntegrallyClosedIn
  let _ : FiniteDimensional k kE := hfin_kE
  let _ : Finite kE := Module.finite_of_finite k
  exact hasse_weil_of_galois_closure (k := k) (kE := kE) (F := F) (E := E) hF hex hE_kE hex_kE hx
    (algebraMap_ratFuncAlgebraOfTranscendental_X hx) hp_sep hsf_E

end HasseWeil

end TauCeti
