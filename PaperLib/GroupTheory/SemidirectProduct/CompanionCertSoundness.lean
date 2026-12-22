/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import PaperLib.GroupTheory.SemidirectProduct.CompanionCert

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import PaperLib.Algebra.Polynomial.CoeffNorm
import PaperLib.GroupTheory.SemidirectProduct.CertLogBounds
import PaperLib.GroupTheory.SemidirectProduct.CompanionOrderBounds
import PaperLib.GroupTheory.SemidirectProduct.OrderUnitsExistence
import PaperLib.LinearAlgebra.Matrix.CompanionAdjugate
import PaperLib.LinearAlgebra.Matrix.CompanionMatrix

/-!
# Soundness of Companion Certificates

This module proves `certValid_sound`: every valid `CompanionCert` for a list-encoded unimodular
matrix `L = toListList (g : Matrix (Fin n) (Fin n) ℤ)` certifies that `g` admits no integral
cyclic vector.

## References

- G. Levitt and V. Metaftsis, *Rank of mapping tori and companion matrices*,
  Enseign. Math. (2) **58** (2012), no. 1–2, 189–203. DOI: `10.4171/LEM/58-1-9`.
-/

public section

namespace PaperLib.FreeByCyclic

open scoped _root_.Polynomial _root_.Matrix

private lemma eval_conj_poly' (p : Polynomial ℤ) (z : ℂ) :
    Polynomial.eval (star z) (p.map (Int.castRingHom ℂ)) =
      star (Polynomial.eval z (p.map (Int.castRingHom ℂ))) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [Polynomial.map_add, Polynomial.eval_add, star_add, ih₁, ih₂]
  | monomial k a =>
    simp only [Polynomial.map_monomial, Polynomial.eval_monomial, Int.coe_castRingHom,
      star_mul', star_pow, Complex.star_def, map_intCast, mul_comm]

private lemma norm_multiset_prod_complex' (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

section Soundness

private lemma charpoly_eq_of_eval_range {n : ℕ} (A : _root_.Matrix (Fin n) (Fin n) ℤ)
    {f : Polynomial ℤ} (hf_monic : f.Monic) (hf_deg : f.natDegree = n)
    (heval : ∀ k ∈ List.range n,
      signPow n * PaperLib.Matrix.listDet
        (PaperLib.Matrix.listShiftDiag (PaperLib.Matrix.toListList A) (Int.ofNat k)) =
        Polynomial.eval (Int.ofNat k) f) :
    A.charpoly = f := by
  have hchar_monic : A.charpoly.Monic := _root_.Matrix.charpoly_monic A
  have hchar_deg : A.charpoly.natDegree = n := by
    simp [_root_.Matrix.charpoly_natDegree_eq_dim]
  have hagree : ∀ k : ℕ, k < n →
      Polynomial.eval (k : ℤ) A.charpoly = Polynomial.eval (k : ℤ) f := by
    intro k hk
    have h1 := heval k (List.mem_range.mpr hk)
    rw [PaperLib.Matrix.listShiftDiag_toListList, PaperLib.Matrix.listDet_toListList,
      signPow_def, intPow_eq] at h1
    have hdet_eq : (-1 : ℤ) ^ n * (A - (k : ℤ) • 1).det = Polynomial.eval (k : ℤ) A.charpoly := by
      have hev : Polynomial.eval (k : ℤ) A.charpoly =
          ((_root_.Matrix.charmatrix A).map (Polynomial.evalRingHom (k : ℤ))).det := by
        rw [_root_.Matrix.charpoly]
        exact RingHom.map_det (Polynomial.evalRingHom (k : ℤ)) (_root_.Matrix.charmatrix A)
      rw [hev]
      have hmat : ((_root_.Matrix.charmatrix A).map (Polynomial.evalRingHom (k : ℤ))) =
          -(A - (k : ℤ) • (1 : _root_.Matrix (Fin n) (Fin n) ℤ)) := by
        ext i j
        simp only [_root_.Matrix.map_apply, _root_.Matrix.charmatrix_apply,
          Polynomial.coe_evalRingHom, _root_.Matrix.neg_apply, _root_.Matrix.sub_apply,
          _root_.Matrix.smul_apply, _root_.Matrix.one_apply, smul_eq_mul]
        by_cases hij : i = j <;> simp [hij]
      rw [hmat, _root_.Matrix.det_neg, Fintype.card_fin]
    simpa only [Int.ofNat_eq_natCast] using hdet_eq.symm.trans h1
  set d := A.charpoly - f
  by_contra hne
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne
  have hd_deg : d.natDegree < n := by
    refine lt_of_le_of_lt (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_)
      (show n - 1 < n by
        by_cases hn : n = 0
        · subst hn
          have h1 : A.charpoly = 1 :=
            Polynomial.eq_one_of_monic_natDegree_zero hchar_monic hchar_deg
          have h2 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf_monic hf_deg
          exact False.elim (hne (h1.trans h2.symm))
        · omega)
    simp only [d, Polynomial.coeff_sub]
    by_cases hmn : m = n
    · have hc1 : A.charpoly.coeff m = 1 := by
        have h : A.charpoly.coeff A.charpoly.natDegree = 1 := hchar_monic.coeff_natDegree
        rw [hchar_deg] at h
        rwa [hmn]
      have hc2 : f.coeff m = 1 := by
        rw [hmn, ← hf_deg, Polynomial.coeff_natDegree, hf_monic.leadingCoeff]
      rw [hc1, hc2, sub_self]
    · have hgt : n < m := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_self]
  let rs : List ℤ := (List.range n).map Int.ofNat
  have hrs_nd : rs.Nodup :=
    List.Nodup.map (fun _ _ h ↦ Int.ofNat.inj h) List.nodup_range
  have hrs_le : (↑rs : Multiset ℤ) ≤ d.roots := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x ∈ rs
    · rw [Multiset.coe_count, List.count_eq_one_of_mem hrs_nd hx]
      rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
      refine Multiset.count_pos.mpr ?_
      rw [Polynomial.mem_roots hd_ne, Polynomial.IsRoot, Polynomial.eval_sub]
      simp only [Int.ofNat_eq_natCast]
      rw [hagree k (List.mem_range.mp hk), sub_self]
    · rw [Multiset.coe_count, List.count_eq_zero_of_not_mem hx]
      exact Nat.zero_le _
  have hcard1 : n ≤ d.roots.card := by
    have := Multiset.card_le_card hrs_le
    simpa [rs] using this
  have hcard2 : d.roots.card ≤ d.natDegree := Polynomial.card_roots' d
  omega

private lemma monic_prod_of_monic (ps : List (Polynomial ℤ)) (h : ∀ p ∈ ps, p.Monic) :
    ps.prod.Monic ∧ ps.prod.natDegree = (ps.map Polynomial.natDegree).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp : p.Monic := h p (by simp)
    have ⟨hps_m, hps_d⟩ := ih fun q hq ↦ h q (by simp [hq])
    refine ⟨hp.mul hps_m, ?_⟩
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    rw [hp.natDegree_mul hps_m, hps_d]

private lemma prod_dvd_pow_of_le (factors : List FactorCert) (eMax : ℕ)
    (hge : ∀ fc ∈ factors, fc.1.2 ≤ eMax) :
    (factors.map fun fc ↦ (toPoly fc.1.1) ^ fc.1.2).prod ∣
      (factors.map fun fc ↦ toPoly fc.1.1).prod ^ eMax := by
  induction factors with
  | nil => simp
  | cons fc rest ih =>
    simp only [List.map_cons, List.prod_cons, mul_pow]
    exact mul_dvd_mul (pow_dvd_pow _ (hge fc (by simp))) (ih fun x hx ↦ hge x (by simp [hx]))

private lemma prod_dvd_prod_pow (factors : List FactorCert)
    (hpos : ∀ fc ∈ factors, 1 ≤ fc.1.2) :
    (factors.map fun fc ↦ toPoly fc.1.1).prod ∣
      (factors.map fun fc ↦ (toPoly fc.1.1) ^ fc.1.2).prod := by
  induction factors with
  | nil => simp
  | cons fc rest ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_dvd_mul (dvd_pow_self _ (by have := hpos fc (by simp); omega))
      (ih fun x hx ↦ hpos x (by simp [hx]))

private lemma foldl_max_nat_ge (l : List ℕ) (init : ℕ) :
    init ≤ l.foldl max init ∧ ∀ a ∈ l, a ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := ih (max init x)
    refine ⟨(le_max_left _ _).trans h1, ?_⟩
    rintro a (rfl | ha)
    · exact (le_max_right _ _).trans h1
    · exact h2 a ha

private lemma matNormInfL_toListList_ge {n : ℕ}
    (A : _root_.Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    (A i j).natAbs ≤ matNormInfL (PaperLib.Matrix.toListList A) := by
  have haux : ∀ (rows : List (List ℤ)) (init : ℕ),
      init ≤ rows.foldl (fun acc row ↦ max acc (polyNormInfL row)) init ∧
        ∀ row ∈ rows, polyNormInfL row ≤
          rows.foldl (fun acc row ↦ max acc (polyNormInfL row)) init := by
    intro rows
    induction rows with
    | nil => intro init; simp
    | cons r rs ih =>
      intro init
      simp only [List.foldl_cons, List.mem_cons]
      obtain ⟨h1, h2⟩ := ih (max init (polyNormInfL r))
      refine ⟨(le_max_left _ _).trans h1, ?_⟩
      rintro row (rfl | hmem)
      · exact (le_max_right _ _).trans h1
      · exact h2 row hmem
  have hrow_mem : List.ofFn (fun k : Fin n ↦ A i k) ∈ PaperLib.Matrix.toListList A := by
    rw [PaperLib.Matrix.toListList_def]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  have h1 := (haux (PaperLib.Matrix.toListList A) 0).2 _ hrow_mem
  have h2 : (A i j).natAbs ≤ polyNormInfL (List.ofFn (fun k : Fin n ↦ A i k)) := by
    rw [polyNormInfL_eq]
    have hcoeff : (toPoly (List.ofFn (fun k : Fin n ↦ A i k))).coeff j.val = A i j := by
      rw [toPoly_coeff, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp), Option.getD_some, List.getElem_ofFn]
    rw [← hcoeff]
    exact PaperLib.Polynomial.natAbs_coeff_le_polyNormInf _ _
  exact h2.trans h1

private lemma natAbs_matPow_mulVec_le {n : ℕ} (A : _root_.Matrix (Fin n) (Fin n) ℤ)
    (v : Fin n → ℤ) {M_A M_v : ℕ}
    (hA : ∀ i j, (A i j).natAbs ≤ M_A) (hv : ∀ i, (v i).natAbs ≤ M_v) :
    ∀ (k : ℕ) (i : Fin n), ((A ^ k *ᵥ v) i).natAbs ≤ (max 1 (n * M_A)) ^ k * M_v
  | 0, i => by simpa using hv i
  | k + 1, i => by
    rw [pow_succ', ← _root_.Matrix.mulVec_mulVec]
    have hsum : (∑ j : Fin n, A i j * (A ^ k *ᵥ v) j).natAbs ≤
        ∑ j : Fin n, (A i j * (A ^ k *ᵥ v) j).natAbs := by
      zify
      simpa only [Int.natCast_natAbs] using
        (Finset.abs_sum_le_sum_abs (f := fun j : Fin n ↦ A i j * (A ^ k *ᵥ v) j) Finset.univ)
    calc ((A *ᵥ (A ^ k *ᵥ v)) i).natAbs
        = (∑ j : Fin n, A i j * (A ^ k *ᵥ v) j).natAbs := rfl
      _ ≤ ∑ j : Fin n, (A i j).natAbs * ((A ^ k *ᵥ v) j).natAbs := by
          refine hsum.trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun j _ ↦ Int.natAbs_mul _ _
      _ ≤ ∑ _j : Fin n, M_A * ((max 1 (n * M_A)) ^ k * M_v) := by
          refine Finset.sum_le_sum fun j _ ↦
            Nat.mul_le_mul (hA i j) (natAbs_matPow_mulVec_le A v hA hv k j)
      _ = (n * M_A) * ((max 1 (n * M_A)) ^ k * M_v) := by
          simp [Finset.sum_const, mul_assoc]
      _ ≤ (max 1 (n * M_A)) * ((max 1 (n * M_A)) ^ k * M_v) :=
          Nat.mul_le_mul_right _ (le_max_right _ _)
      _ = (max 1 (n * M_A)) ^ (k + 1) * M_v := by rw [pow_succ']; ring

private lemma natAbs_aeval_mulVec_le {n : ℕ} (A : _root_.Matrix (Fin n) (Fin n) ℤ)
    (v : Fin n → ℤ) (q : Polynomial ℤ) {B₁ M_A M_v : ℕ}
    (hq_deg : ∀ k ≥ n, q.coeff k = 0) (hq_norm : PaperLib.Polynomial.polyNormInf q ≤ B₁)
    (hA : ∀ i j, (A i j).natAbs ≤ M_A) (hv : ∀ i, (v i).natAbs ≤ M_v) (i : Fin n) :
    ((Polynomial.aeval A q *ᵥ v) i).natAbs ≤ n * B₁ * (max 1 (n * M_A)) ^ n * M_v := by
  have haeval : Polynomial.aeval A q = ∑ k ∈ Finset.range n, q.coeff k • A ^ k := by
    by_cases hq0 : q = 0
    · subst hq0; simp
    · have hlt : q.natDegree < n := lt_of_not_ge fun hge ↦
        Polynomial.leadingCoeff_ne_zero.mpr hq0 (hq_deg _ hge)
      exact Polynomial.aeval_eq_sum_range' (x := A) hlt
  rw [haeval, _root_.Matrix.sum_mulVec, Finset.sum_apply]
  have hsum : (∑ k ∈ Finset.range n, ((q.coeff k • A ^ k) *ᵥ v) i).natAbs ≤
      ∑ k ∈ Finset.range n, (((q.coeff k • A ^ k) *ᵥ v) i).natAbs := by
    zify
    simpa only [Int.natCast_natAbs] using
      (Finset.abs_sum_le_sum_abs (f := fun k ↦ ((q.coeff k • A ^ k) *ᵥ v) i) (Finset.range n))
  refine hsum.trans ?_
  calc ∑ k ∈ Finset.range n, (((q.coeff k • A ^ k) *ᵥ v) i).natAbs
      = ∑ k ∈ Finset.range n, (q.coeff k).natAbs * ((A ^ k *ᵥ v) i).natAbs := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [_root_.Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Int.natAbs_mul]
    _ ≤ ∑ _k ∈ Finset.range n, B₁ * ((max 1 (n * M_A)) ^ n * M_v) := by
        refine Finset.sum_le_sum fun k hk ↦ Nat.mul_le_mul
          ((PaperLib.Polynomial.natAbs_coeff_le_polyNormInf q k).trans hq_norm)
          ((natAbs_matPow_mulVec_le A v hA hv k i).trans
            (Nat.mul_le_mul_right _
              (Nat.pow_le_pow_right (by omega : 0 < max 1 (n * M_A))
                (Finset.mem_range.mp hk).le)))
    _ = n * B₁ * (max 1 (n * M_A)) ^ n * M_v := by
        simp [Finset.sum_const, mul_assoc]

private lemma exp_one_le_three : Real.exp 1 ≤ 3 := by
  have := Real.exp_one_lt_d9
  linarith

private lemma exp_nat_le_three_pow (k : ℕ) : Real.exp (k : ℝ) ≤ (3 : ℝ) ^ k := by
  rw [← mul_one (k : ℝ), Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_le_three k

private lemma isUnit_aeval_of_bezout {n : ℕ} (A : _root_.Matrix (Fin n) (Fin n) ℤ)
    {u v q : Polynomial ℤ} (h : u * v = 1 + q * A.charpoly) :
    IsUnit (Polynomial.aeval A u) := by
  have huv : Polynomial.aeval A u * Polynomial.aeval A v = 1 := by
    rw [← map_mul, h, map_add, map_one, map_mul,
      _root_.Matrix.aeval_self_charpoly, mul_zero, add_zero]
  have hvu : Polynomial.aeval A v * Polynomial.aeval A u = 1 := by
    rw [← map_mul, mul_comm, h, map_add, map_one, map_mul,
      _root_.Matrix.aeval_self_charpoly, mul_zero, add_zero]
  exact ⟨⟨Polynomial.aeval A u, Polynomial.aeval A v, huv, hvu⟩, rfl⟩

private lemma det_aeval_prod_eq {n : ℕ} (A : _root_.Matrix (Fin n) (Fin n) ℤ)
    {factors : List FactorCert}
    (hfac_m : ∀ fc ∈ factors, (toPoly fc.1.1).Monic)
    (hchar : A.charpoly = (factors.map fun fc ↦ (toPoly fc.1.1) ^ fc.1.2).prod)
    (γ : Polynomial ℤ) :
    (Polynomial.aeval A γ).det =
      (factors.map fun fc ↦
        (Polynomial.aeval
          (PaperLib.Matrix.companion (toPoly fc.1.1).natDegree (toPoly fc.1.1)) γ).det ^
          fc.1.2).prod := by
  apply Int.cast_injective (α := ℂ)
  rw [intCast_det_aeval_eq_prod_roots A γ, hchar]
  have hroots :
      (((factors.map fun fc ↦ (toPoly fc.1.1) ^ fc.1.2).prod).map (Int.castRingHom ℂ)).roots =
        (factors.map fun fc ↦
          fc.1.2 • ((toPoly fc.1.1).map (Int.castRingHom ℂ)).roots).sum := by
    clear A hchar
    induction factors with
    | nil => simp
    | cons fc rest ih =>
      have hfc_m : (toPoly fc.1.1).Monic := hfac_m fc (by simp)
      have hrest_m : (rest.map fun x ↦ (toPoly x.1.1) ^ x.1.2).prod.Monic :=
        (monic_prod_of_monic _ fun p hp ↦ by
          rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
          exact (hfac_m x (by simp [hx])).pow x.1.2).1
      have h1 : (((toPoly fc.1.1) ^ fc.1.2).map (Int.castRingHom ℂ)).Monic :=
        (hfc_m.pow fc.1.2).map _
      have h2 : (((rest.map fun x ↦ (toPoly x.1.1) ^ x.1.2).prod).map (Int.castRingHom ℂ)).Monic :=
        hrest_m.map _
      simp only [List.map_cons, List.prod_cons, Polynomial.map_mul, List.sum_cons]
      rw [Polynomial.roots_mul (h1.mul h2).ne_zero, Polynomial.map_pow, Polynomial.roots_pow,
        ih fun x hx ↦ hfac_m x (by simp [hx])]
  rw [hroots]
  have hprod_sum : ∀ (ls : List (Multiset ℂ)) (g : ℂ → ℂ),
      ((ls.sum).map g).prod = (ls.map fun s ↦ (s.map g).prod).prod := by
    intro ls g
    induction ls with
    | nil => simp
    | cons s rest ih => simp [ih]
  rw [hprod_sum, List.map_map]
  push_cast
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun fc hfc ↦ ?_
  simp only [Function.comp_def, Multiset.map_nsmul, Multiset.prod_nsmul]
  rw [Int.cast_pow, intCast_det_aeval_companionMatrix (hfac_m fc hfc) γ]

private lemma det_aeval_companion_prod_eq {factors : List FactorCert}
    (hfac_m : ∀ fc ∈ factors, (toPoly fc.1.1).Monic) (γ : Polynomial ℤ) :
    (Polynomial.aeval
      (PaperLib.Matrix.companion (factors.map fun fc ↦ toPoly fc.1.1).prod.natDegree
        (factors.map fun fc ↦ toPoly fc.1.1).prod) γ).det =
      (factors.map fun fc ↦
        (Polynomial.aeval
          (PaperLib.Matrix.companion (toPoly fc.1.1).natDegree (toPoly fc.1.1))
          γ).det).prod := by
  have hfRed_m : (factors.map fun fc ↦ toPoly fc.1.1).prod.Monic :=
    (monic_prod_of_monic _ fun p hp ↦ by
      rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
      exact hfac_m x hx).1
  apply Int.cast_injective (α := ℂ)
  rw [intCast_det_aeval_companionMatrix hfRed_m γ]
  have hroots :
      (((factors.map fun fc ↦ toPoly fc.1.1).prod).map (Int.castRingHom ℂ)).roots =
        (factors.map fun fc ↦ ((toPoly fc.1.1).map (Int.castRingHom ℂ)).roots).sum := by
    clear hfRed_m
    induction factors with
    | nil => simp
    | cons fc rest ih =>
      have h1 : ((toPoly fc.1.1).map (Int.castRingHom ℂ)).Monic := (hfac_m fc (by simp)).map _
      have h2 : (((rest.map fun x ↦ toPoly x.1.1).prod).map (Int.castRingHom ℂ)).Monic :=
        ((monic_prod_of_monic _ fun p hp ↦ by
          rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
          exact hfac_m x (by simp [hx])).1).map _
      simp only [List.map_cons, List.prod_cons, Polynomial.map_mul, List.sum_cons]
      rw [Polynomial.roots_mul (h1.mul h2).ne_zero, ih fun x hx ↦ hfac_m x (by simp [hx])]
  rw [hroots]
  have hprod_sum : ∀ (ls : List (Multiset ℂ)) (g : ℂ → ℂ),
      ((ls.sum).map g).prod = (ls.map fun s ↦ (s.map g).prod).prod := by
    intro ls g
    induction ls with
    | nil => simp
    | cons s rest ih => simp [ih]
  rw [hprod_sum, List.map_map]
  push_cast
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun fc hfc ↦ ?_
  exact (intCast_det_aeval_companionMatrix (hfac_m fc hfc) γ).symm

private lemma certValid_place_match
    (factors : List FactorCert)
    (hfac_valid : ∀ fc ∈ factors, FactorCertValid fc)
    (realsF : Fin factors.length → List ℝ)
    (cxF : Fin factors.length → List ℂ)
    (hreF_len : ∀ i, (realsF i).length = factors[i].2.2.1.length)
    (hcxF_len : ∀ i, (cxF i).length = factors[i].2.2.2.length)
    (hreF_dist : ∀ (i : Fin factors.length) (k : ℕ) (hk : k < (realsF i).length),
      ‖((realsF i)[k]'hk : ℂ) - cqVal (cqOfReal (factors[i].2.2.1.getD k (0, 1)))‖ <
        qVal factors[i].2.1)
    (hcxF_dist : ∀ (i : Fin factors.length) (k : ℕ) (hk : k < (cxF i).length),
      ‖(cxF i)[k]'hk - cqVal (factors[i].2.2.2.getD k (cqOfInt 0))‖ < qVal factors[i].2.1)
    (hrootsF_eq : ∀ i,
      ((toPoly factors[i].1.1).map (Int.castRingHom ℂ)).roots =
        ↑((realsF i).map ((↑) : ℝ → ℂ) ++ cxF i ++ (cxF i).map star)) :
    let places := nonOmittedCenters factors
    let nonOmittedRoots := (List.finRange factors.length).flatMap fun i ↦
      ((realsF i).map ((↑) : ℝ → ℂ) ++ cxF i).tail
    nonOmittedRoots.length = places.length ∧
      ∀ (j : Fin places.length) (hj : j.val < nonOmittedRoots.length),
        let pl := places.getD j.val (cqOfInt 0, (1, 1), 2)
        let z := nonOmittedRoots[j.val]'hj
        cqValid pl.1 ∧ qValid pl.2.1 ∧ 0 < qVal pl.2.1 ∧ qVal pl.2.1 ≤ 1 ∧ 1 ≤ pl.2.2 ∧
          ‖z - cqVal pl.1‖ < qVal pl.2.1 ∧ ‖z‖ ≤ (pl.2.2 : ℝ) - 1 := by
  let places := nonOmittedCenters factors
  let factorNonOmittedRoots : Fin factors.length → List ℂ := fun i ↦
    ((realsF i).map ((↑) : ℝ → ℂ) ++ cxF i).tail
  let nonOmittedRoots : List ℂ :=
    (List.finRange factors.length).flatMap factorNonOmittedRoots
  let g2 : Fin factors.length → List (CQPair × QPair × ℕ) := fun i ↦
    (((factors[i]).2.2.1.map cqOfReal ++ (factors[i]).2.2.2).tail).map fun c ↦
      (c, (factors[i]).2.1, 2 + polyNormInfL (factors[i]).1.1)
  have hplaces_flat : places = (List.finRange factors.length).flatMap g2 := by
    have haux : ∀ (l : List FactorCert) (g : FactorCert → List (CQPair × QPair × ℕ)),
        l.flatMap g = (List.finRange l.length).flatMap fun i ↦ g l[i] := by
      intro l g
      conv_lhs => rw [← List.map_getElem_finRange l]
      rw [List.flatMap_map]
      rfl
    simpa only [places, nonOmittedCenters_def, g2, ← List.flatMap_def] using
      haux factors fun fc ↦
        ((fc.2.2.1.map cqOfReal ++ fc.2.2.2).tail).map fun c ↦
          (c, fc.2.1, 2 + polyNormInfL fc.1.1)
  have hblock_len : ∀ i : Fin factors.length,
      (factorNonOmittedRoots i).length = (g2 i).length := by
    intro i
    simp only [factorNonOmittedRoots, g2, List.length_tail, List.length_append, List.length_map,
      hreF_len i, hcxF_len i]
  have hroots_len : nonOmittedRoots.length = places.length := by
    simp only [nonOmittedRoots, hplaces_flat, List.length_flatMap]
    congr 1
    exact List.map_congr_left fun i _ ↦ hblock_len i
  refine ⟨hroots_len, ?_⟩
  have hflat_elem : ∀ {α β : Type} (is : List (Fin factors.length))
      (f1 : Fin factors.length → List α) (f2 : Fin factors.length → List β)
      (hlen : ∀ i ∈ is, (f1 i).length = (f2 i).length)
      (k : ℕ) (hk1 : k < (is.flatMap f1).length) (hk2 : k < (is.flatMap f2).length),
      ∃ (i : Fin factors.length) (m : ℕ) (hm1 : m < (f1 i).length) (hm2 : m < (f2 i).length),
        i ∈ is ∧ (is.flatMap f1)[k]'hk1 = (f1 i)[m]'hm1 ∧
        (is.flatMap f2)[k]'hk2 = (f2 i)[m]'hm2 := by
    intro α β is f1 f2 hlen
    induction is with
    | nil => intro k hk1; simp at hk1
    | cons x xs ih =>
      intro k hk1 hk2
      simp only [List.flatMap_cons] at hk1 hk2 ⊢
      have hxeq : (f1 x).length = (f2 x).length := hlen x (by simp)
      by_cases hk : k < (f1 x).length
      · refine ⟨x, k, hk, by omega, by simp, ?_, ?_⟩
        · exact List.getElem_append_left hk
        · exact List.getElem_append_left (by omega)
      · have hk1' : k - (f1 x).length < (xs.flatMap f1).length := by
          rw [List.length_append] at hk1; omega
        have hk2' : k - (f2 x).length < (xs.flatMap f2).length := by
          rw [List.length_append] at hk2; omega
        obtain ⟨i, m, hm1, hm2, hi, h1, h2⟩ :=
          ih (fun y hy ↦ hlen y (by simp [hy])) (k - (f1 x).length) hk1' (by rwa [hxeq])
        refine ⟨i, m, hm1, hm2, by simp [hi], ?_, ?_⟩
        · rw [List.getElem_append_right (by omega)]; exact h1
        · rw [List.getElem_append_right (by omega)]
          simpa only [← hxeq] using h2
  intro j hj_rt
  have hj_pl : j.val < places.length := j.isLt
  have hget_pl : places.getD j.val (cqOfInt 0, (1, 1), 2) = places[j.val]'hj_pl := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_pl]; rfl
  rw [hget_pl]
  have hj_pl' : j.val < ((List.finRange factors.length).flatMap g2).length := by
    rwa [← hplaces_flat]
  obtain ⟨i, m, hm1, hm2, _, hz_eq, hpl_eq⟩ :=
    hflat_elem (List.finRange factors.length) factorNonOmittedRoots g2
      (fun i _ ↦ hblock_len i) j.val hj_rt hj_pl'
  have hpl_eq' : places[j.val]'hj_pl = (g2 i)[m]'hm2 := by
    simp only [hplaces_flat]
    exact hpl_eq
  rw [hz_eq, hpl_eq']
  have hfc_v := hfac_valid factors[i] (List.getElem_mem i.isLt)
  obtain ⟨hlen_fc, hlast_fc, _, hδv, hδpos_q, hδle1_q, hre_v, hcx_v, _, _, _, _⟩ := hfc_v
  have hmonic_i : (toPoly factors[i].1.1).Monic :=
    (toPoly_monic_of_last (by omega) hlast_fc).1
  have hδpos : 0 < qVal factors[i].2.1 := by
    have := (qLt_iff (qValid_qInt 0) hδv).mp hδpos_q
    simpa [qVal_qInt] using this
  have hδle1 : qVal factors[i].2.1 ≤ 1 := by
    have := (qLe_iff hδv (qValid_qInt 1)).mp hδle1_q
    simpa [qVal_qInt] using this
  let rList : List ℂ := (realsF i).map ((↑) : ℝ → ℂ) ++ cxF i
  let cList : List CQPair := factors[i].2.2.1.map cqOfReal ++ factors[i].2.2.2
  have hm1' : m + 1 < rList.length := by
    have h1 : m < rList.tail.length := hm1
    rw [List.length_tail] at h1
    omega
  have hm2' : m + 1 < cList.length := by
    have h2 : m < (cList.tail.map fun c ↦
        (c, (factors[i]).2.1, 2 + polyNormInfL (factors[i]).1.1)).length := hm2
    rw [List.length_map, List.length_tail] at h2
    omega
  have hz_tail : (factorNonOmittedRoots i)[m]'hm1 = rList[m + 1]'hm1' :=
    List.getElem_tail (l := rList) (i := m) (h := hm1)
  have hpl_tail : (g2 i)[m]'hm2 =
      (cList[m + 1]'hm2', factors[i].2.1, 2 + polyNormInfL factors[i].1.1) := by
    have hm2_t : m < cList.tail.length := by rwa [List.length_map] at hm2
    calc (g2 i)[m]'hm2
        = ((cList.tail)[m]'hm2_t, factors[i].2.1, 2 + polyNormInfL factors[i].1.1) :=
          List.getElem_map _
      _ = (cList[m + 1]'hm2', factors[i].2.1, 2 + polyNormInfL factors[i].1.1) := by
          rw [List.getElem_tail]
  rw [hz_tail, hpl_tail]
  have hroot_mem :
      rList[m + 1]'hm1' ∈ ((toPoly factors[i].1.1).map (Int.castRingHom ℂ)).roots := by
    rw [hrootsF_eq i, Multiset.mem_coe]
    exact List.mem_append_left _ (List.getElem_mem hm1')
  have hroot_eval : Polynomial.eval (rList[m + 1]'hm1')
      ((toPoly factors[i].1.1).map (Int.castRingHom ℂ)) = 0 :=
    (Polynomial.mem_roots (hmonic_i.map _).ne_zero).mp hroot_mem
  have hz_cauchy : ‖rList[m + 1]'hm1'‖ ≤ ((2 + polyNormInfL factors[i].1.1 : ℕ) : ℝ) - 1 := by
    have hcau := PaperLib.Polynomial.cauchy_root_bound hmonic_i hroot_eval
    rw [polyNormInfL_eq]
    push_cast; linarith
  have hc_and_dist : cqValid (cList[m + 1]'hm2') ∧
      ‖rList[m + 1]'hm1' - cqVal (cList[m + 1]'hm2')‖ < qVal factors[i].2.1 := by
    by_cases hlt : m + 1 < (realsF i).length
    · have hlt_c : m + 1 < factors[i].2.2.1.length := by rw [← hreF_len i]; exact hlt
      have hr_el : rList[m + 1]'hm1' = ((realsF i)[m + 1]'hlt : ℂ) := by
        have hlt_m : m + 1 < ((realsF i).map ((↑) : ℝ → ℂ)).length := by simpa using hlt
        calc rList[m + 1]'hm1'
            = ((realsF i).map ((↑) : ℝ → ℂ))[m + 1]'hlt_m := List.getElem_append_left hlt_m
          _ = ((realsF i)[m + 1]'hlt : ℂ) := List.getElem_map _
      have hc_el : cList[m + 1]'hm2' = cqOfReal (factors[i].2.2.1[m + 1]'hlt_c) := by
        have hlt_m : m + 1 < (factors[i].2.2.1.map cqOfReal).length := by simpa using hlt_c
        calc cList[m + 1]'hm2'
            = (factors[i].2.2.1.map cqOfReal)[m + 1]'hlt_m := List.getElem_append_left hlt_m
          _ = cqOfReal (factors[i].2.2.1[m + 1]'hlt_c) := List.getElem_map _
      rw [hr_el, hc_el]
      refine ⟨cqValid_cqOfReal (hre_v _ (List.getElem_mem hlt_c)), ?_⟩
      have hdist := hreF_dist i (m + 1) hlt
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_c] at hdist
    · have hge_c : factors[i].2.2.1.length ≤ m + 1 := by rw [← hreF_len i]; omega
      have hidx_r : m + 1 - (realsF i).length < (cxF i).length := by
        simp only [rList, List.length_append, List.length_map] at hm1'; omega
      have hidx_c : m + 1 - factors[i].2.2.1.length < factors[i].2.2.2.length := by
        simp only [cList, List.length_append, List.length_map] at hm2'; omega
      have hr_el : rList[m + 1]'hm1' = (cxF i)[m + 1 - (realsF i).length]'hidx_r := by
        have hge_m : ((realsF i).map ((↑) : ℝ → ℂ)).length ≤ m + 1 := by
          rw [List.length_map]; omega
        rw [List.getElem_append_right hge_m]
        simp only [List.length_map]
      have hc_el : cList[m + 1]'hm2' =
          factors[i].2.2.2[m + 1 - factors[i].2.2.1.length]'hidx_c := by
        have hge_m : (factors[i].2.2.1.map cqOfReal).length ≤ m + 1 := by
          rw [List.length_map]; exact hge_c
        rw [List.getElem_append_right hge_m]
        simp only [List.length_map]
      rw [hr_el, hc_el]
      refine ⟨(hcx_v _ (List.getElem_mem hidx_c)).1, ?_⟩
      have hdist := hcxF_dist i (m + 1 - (realsF i).length) hidx_r
      have hidx_eq : m + 1 - (realsF i).length = m + 1 - factors[i].2.2.1.length := by
        rw [hreF_len i]
      have hget_c : factors[i].2.2.2.getD (m + 1 - (realsF i).length) (cqOfInt 0) =
          factors[i].2.2.2[m + 1 - factors[i].2.2.1.length]'hidx_c := by
        rw [hidx_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_c]; rfl
      rwa [hget_c] at hdist
  exact ⟨hc_and_dist.1, hδv, hδpos, hδle1, by dsimp only; omega, hc_and_dist.2, hz_cauchy⟩

private lemma certValid_root_bound
    {n M r L_entry : ℕ} (hn_pos : 1 ≤ n) (hM_pos : 1 ≤ M)
    (factors : List FactorCert)
    (hfac_valid : ∀ fc ∈ factors, FactorCertValid fc)
    (hfac_monic : ∀ fc ∈ factors,
      (toPoly fc.1.1).Monic ∧ (toPoly fc.1.1).natDegree = fc.1.1.length - 1 ∧ 1 ≤ fc.1.2)
    (hdeg_sum : (factors.map fun fc ↦ (fc.1.1.length - 1) * fc.1.2).sum = n)
    (realsF : Fin factors.length → List ℝ)
    (cxF : Fin factors.length → List ℂ)
    (hreF_len : ∀ i, (realsF i).length = factors[i].2.2.1.length)
    (hcxF_len : ∀ i, (cxF i).length = factors[i].2.2.2.length)
    (hrootsF_eq : ∀ i,
      ((toPoly factors[i].1.1).map (Int.castRingHom ℂ)).roots =
        ↑((realsF i).map ((↑) : ℝ → ℂ) ++ cxF i ++ (cxF i).map star))
    (γ' : Polynomial ℤ)
    (hDi_bounds : ∀ i : Fin factors.length,
      let Di :=
        (Polynomial.aeval
          (PaperLib.Matrix.companion (toPoly factors[i].1.1).natDegree
            (toPoly factors[i].1.1)) γ').det
      1 ≤ Di.natAbs ∧ Di.natAbs ≤ M)
    (hroots_len : ((List.finRange factors.length).flatMap fun i ↦
      ((realsF i).map ((↑) : ℝ → ℂ) ++ cxF i).tail).length = r)
    (hlog_γ'_nonOmitted : ∀ j : Fin r,
      |Real.log ‖Polynomial.eval
          (((List.finRange factors.length).flatMap fun i ↦
            ((realsF i).map ((↑) : ℝ → ℂ) ++ cxF i).tail)[j.val]'(by omega))
          (γ'.map (Int.castRingHom ℂ))‖| ≤ (r * L_entry : ℝ)) :
    ∀ z : ℂ,
      Polynomial.eval z ((factors.map fun fc ↦ toPoly fc.1.1).prod.map (Int.castRingHom ℂ)) = 0 →
      ‖Polynomial.eval z (γ'.map (Int.castRingHom ℂ))‖ ≤ ((M * 3 ^ (n * r * L_entry) : ℕ) : ℝ) := by
  let factorNonOmittedRoots : Fin factors.length → List ℂ := fun i ↦
    ((realsF i).map ((↑) : ℝ → ℂ) ++ cxF i).tail
  let nonOmittedRoots : List ℂ :=
    (List.finRange factors.length).flatMap factorNonOmittedRoots
  have hroots_len' : nonOmittedRoots.length = r := hroots_len
  set B_root : ℕ := M * 3 ^ (n * r * L_entry)
  have hB_root_pos : 1 ≤ B_root := Nat.mul_pos hM_pos (Nat.one_le_pow _ _ (by omega))
  intro z hz
  rw [Polynomial.map_list_prod, Polynomial.eval_list_prod, List.prod_eq_zero_iff] at hz
  rcases List.mem_map.mp hz with ⟨p_map, hp_mem, hpz⟩
  rcases List.mem_map.mp hp_mem with ⟨p_poly, hp_poly, rfl⟩
  rcases List.mem_map.mp hp_poly with ⟨fc, hfc, rfl⟩
  rcases List.mem_iff_getElem.mp hfc with ⟨idx, hidx, rfl⟩
  let i : Fin factors.length := ⟨idx, hidx⟩
  set pi := toPoly factors[i].1.1
  have hpi_m : pi.Monic := (hfac_monic factors[i] (List.getElem_mem i.isLt)).1
  have hpi_deg_le : pi.natDegree ≤ n := by
    have h1 : (factors[i].1.1.length - 1) * factors[i].1.2 ≤
        (factors.map fun fc ↦ (fc.1.1.length - 1) * fc.1.2).sum :=
      List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _
        (List.mem_map.mpr ⟨factors[i], List.getElem_mem i.isLt, rfl⟩)
    have h2 : factors[i].1.1.length - 1 ≤ (factors[i].1.1.length - 1) * factors[i].1.2 :=
      Nat.le_mul_of_pos_right _ (hfac_monic factors[i] (List.getElem_mem i.isLt)).2.2
    rw [(hfac_monic factors[i] (List.getElem_mem i.isLt)).2.1]
    omega
  have hnonOm_bound : ∀ w ∈ factorNonOmittedRoots i,
      Real.exp (-(r * L_entry : ℝ)) ≤ ‖Polynomial.eval w (γ'.map (Int.castRingHom ℂ))‖ ∧
      ‖Polynomial.eval w (γ'.map (Int.castRingHom ℂ))‖ ≤ Real.exp (r * L_entry : ℝ) := by
    intro w hw
    have hw_mem : w ∈ nonOmittedRoots :=
      List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hw⟩
    rcases List.mem_iff_getElem.mp hw_mem with ⟨j, hj, rfl⟩
    have hlog := hlog_γ'_nonOmitted ⟨j, by omega⟩
    have hw_pos : 0 < ‖Polynomial.eval nonOmittedRoots[j] (γ'.map (Int.castRingHom ℂ))‖ := by
      have hw_pi : Polynomial.eval nonOmittedRoots[j] (pi.map (Int.castRingHom ℂ)) = 0 := by
        refine (Polynomial.mem_roots (hpi_m.map _).ne_zero).mp ?_
        rw [hrootsF_eq i, Multiset.mem_coe]
        exact List.mem_append_left _ (List.mem_of_mem_tail hw)
      have hprod_ne :
          ((Polynomial.aeval
            (PaperLib.Matrix.companion pi.natDegree pi) γ').det : ℂ) ≠ 0 := by
        have hpos := (hDi_bounds i).1
        exact Int.cast_ne_zero.mpr (by intro h0; rw [h0] at hpos; simp at hpos)
      rw [intCast_det_aeval_companionMatrix hpi_m γ'] at hprod_ne
      refine norm_pos_iff.mpr fun h0 ↦ hprod_ne ?_
      refine Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨nonOmittedRoots[j], ?_, h0⟩)
      exact (Polynomial.mem_roots (hpi_m.map _).ne_zero).mpr hw_pi
    have hlo := (abs_le.mp hlog).1
    have hhi := (abs_le.mp hlog).2
    exact ⟨(Real.le_log_iff_exp_le hw_pos).mp hlo, (Real.log_le_iff_le_exp hw_pos).mp hhi⟩
  have hconj_norm : ∀ w : ℂ,
      ‖Polynomial.eval (star w) (γ'.map (Int.castRingHom ℂ))‖ =
        ‖Polynomial.eval w (γ'.map (Int.castRingHom ℂ))‖ := fun w ↦ by
    rw [eval_conj_poly', norm_star]
  set L0 := (realsF i).map ((↑) : ℝ → ℂ) ++ cxF i
  have hL0_ne : L0 ≠ [] := by
    intro hnil
    have hlen0 : L0.length = 0 := by simp [hnil]
    simp only [L0, List.length_append, List.length_map, hreF_len i, hcxF_len i] at hlen0
    have := (hfac_valid factors[i] (List.getElem_mem i.isLt)).2.2.2.2.2.2.2.2.2.1
    omega
  cases hL0_eq : L0 with
  | nil => exact False.elim (hL0_ne hL0_eq)
  | cons z₀ tail0 =>
    have htail0_eq : factorNonOmittedRoots i = tail0 := by
      simp [factorNonOmittedRoots, L0, hL0_eq]
    have hz_mem_all : z ∈ L0 ++ (cxF i).map star := by
      have hmem : z ∈ (pi.map (Int.castRingHom ℂ)).roots :=
        (Polynomial.mem_roots (hpi_m.map _).ne_zero).mpr hpz
      rwa [hrootsF_eq i, Multiset.mem_coe] at hmem
    have hprod_Di :
        ((L0 ++ (cxF i).map star).map fun w ↦
          ‖Polynomial.eval w (γ'.map (Int.castRingHom ℂ))‖).prod ≤ (M : ℝ) := by
      have h1 := congrArg norm (intCast_det_aeval_companionMatrix hpi_m γ')
      rw [Complex.norm_intCast, hrootsF_eq i, norm_multiset_prod_complex', Multiset.map_map] at h1
      have h2 :
          |((Polynomial.aeval (PaperLib.Matrix.companion pi.natDegree pi) γ').det : ℝ)| =
          ((Polynomial.aeval
            (PaperLib.Matrix.companion pi.natDegree pi) γ').det.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have h3 :
          ((Polynomial.aeval
            (PaperLib.Matrix.companion pi.natDegree pi) γ').det.natAbs : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast (hDi_bounds i).2
      simpa [L0, Function.comp_def] using h1.symm.trans_le (by linarith)
    have hbound_nonOm_to_B : Real.exp (r * L_entry : ℝ) ≤ (B_root : ℝ) := by
      have h1 : Real.exp (r * L_entry : ℝ) ≤ (3 : ℝ) ^ (r * L_entry) := by
        simpa [Nat.cast_mul] using exp_nat_le_three_pow (r * L_entry)
      have h2 : (3 : ℝ) ^ (r * L_entry) ≤ (3 : ℝ) ^ (n * r * L_entry) := by
        refine pow_le_pow_right₀ (by norm_num) ?_
        calc r * L_entry = 1 * (r * L_entry) := (one_mul _).symm
          _ ≤ n * (r * L_entry) := Nat.mul_le_mul_right _ hn_pos
          _ = n * r * L_entry := (mul_assoc _ _ _).symm
      have h3 : (3 : ℝ) ^ (n * r * L_entry) ≤ (B_root : ℝ) := by
        have : 3 ^ (n * r * L_entry) ≤ B_root := Nat.le_mul_of_pos_left _ hM_pos
        exact_mod_cast this
      exact h1.trans (h2.trans h3)
    by_cases hz_tail : z ∈ tail0
    · exact (hnonOm_bound z (by rwa [htail0_eq])).2.trans hbound_nonOm_to_B
    · by_cases hz_stail : star z ∈ tail0
      · rw [← hconj_norm z]
        exact (hnonOm_bound (star z) (by rwa [htail0_eq])).2.trans hbound_nonOm_to_B
      · have hz_eq_norm : ‖Polynomial.eval z (γ'.map (Int.castRingHom ℂ))‖ =
            ‖Polynomial.eval z₀ (γ'.map (Int.castRingHom ℂ))‖ := by
          rcases List.mem_append.mp hz_mem_all with hzL0 | hzC
          · rw [hL0_eq, List.mem_cons] at hzL0
            rcases hzL0 with rfl | hmem
            · rfl
            · exact False.elim (hz_tail hmem)
          · rcases List.mem_map.mp hzC with ⟨w, hw, rfl⟩
            have hwL0 : w ∈ L0 := List.mem_append_right _ hw
            rw [hL0_eq, List.mem_cons] at hwL0
            rcases hwL0 with hw_eq | hmem
            · rw [hw_eq]; exact hconj_norm z₀
            · exact False.elim (hz_stail (by simpa using hmem))
        rw [hz_eq_norm]
        have hlower_list : ∀ (ls : List ℂ),
            (∀ w ∈ ls, w ∈ tail0 ∨ star w ∈ tail0) →
            Real.exp (-(ls.length * (r * L_entry) : ℝ)) ≤
              (ls.map fun w ↦ ‖Polynomial.eval w (γ'.map (Int.castRingHom ℂ))‖).prod := by
          intro ls hls
          induction ls with
          | nil => simp
          | cons a as ih =>
            simp only [List.length_cons, List.map_cons, List.prod_cons,
              Nat.cast_add, Nat.cast_one]
            have ha : Real.exp (-(r * L_entry : ℝ)) ≤
                ‖Polynomial.eval a (γ'.map (Int.castRingHom ℂ))‖ := by
              rcases hls a (by simp) with h | h
              · exact (hnonOm_bound a (by rwa [htail0_eq])).1
              · rw [← hconj_norm a]; exact (hnonOm_bound (star a) (by rwa [htail0_eq])).1
            have has := ih fun w hw ↦ hls w (by simp [hw])
            have hexp_eq : Real.exp (-(((as.length : ℝ) + 1) * (r * L_entry : ℝ))) =
                Real.exp (-(r * L_entry : ℝ)) *
                  Real.exp (-((as.length : ℝ) * (r * L_entry : ℝ))) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [hexp_eq]
            exact mul_le_mul ha has (Real.exp_pos _).le (norm_nonneg _)
        have hlen_all : (L0 ++ (cxF i).map star).length ≤ n := by
          have : (L0 ++ (cxF i).map star).length = pi.natDegree := by
            have hcard := congrArg Multiset.card (hrootsF_eq i)
            rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots,
              Polynomial.natDegree_map_eq_of_injective Int.cast_injective] at hcard
            simpa [L0, pi] using hcard.symm
          omega
        cases hre_eq : realsF i with
        | cons r0 rrest =>
          have hcx_in_tail : ∀ w ∈ cxF i, w ∈ tail0 := by
            intro w hw
            have : L0 = (r0 : ℂ) :: (rrest.map ((↑) : ℝ → ℂ) ++ cxF i) := by
              simp [L0, hre_eq]
            rw [hL0_eq] at this
            have htail_eq : tail0 = rrest.map ((↑) : ℝ → ℂ) ++ cxF i := (List.cons.inj this).2
            rw [htail_eq]
            exact List.mem_append_right _ hw
          have hrest_ge : Real.exp (-(((tail0 ++ (cxF i).map star).length : ℝ) *
              (r * L_entry : ℝ))) ≤
              ((tail0 ++ (cxF i).map star).map fun w ↦
                ‖Polynomial.eval w (γ'.map (Int.castRingHom ℂ))‖).prod := by
            refine hlower_list _ fun w hw ↦ ?_
            rcases List.mem_append.mp hw with h1 | h2
            · exact Or.inl h1
            · rcases List.mem_map.mp h2 with ⟨u, hu, rfl⟩
              exact Or.inr (by simpa using hcx_in_tail u hu)
          have hlen_le : (tail0 ++ (cxF i).map star).length ≤ n := by
            have : (L0 ++ (cxF i).map star).length = (tail0 ++ (cxF i).map star).length + 1 := by
              simp [hL0_eq]
            omega
          rw [hL0_eq, List.cons_append, List.map_cons, List.prod_cons] at hprod_Di
          set kLen : ℕ := (tail0 ++ (cxF i).map star).length
          have h1 : ‖Polynomial.eval z₀ (γ'.map (Int.castRingHom ℂ))‖ ≤
              (M : ℝ) * Real.exp ((kLen : ℝ) * (r * L_entry : ℝ)) := by
            have hmul : ‖Polynomial.eval z₀ (γ'.map (Int.castRingHom ℂ))‖ *
                Real.exp (-((kLen : ℝ) * (r * L_entry : ℝ))) ≤ (M : ℝ) :=
              (mul_le_mul_of_nonneg_left hrest_ge (norm_nonneg _)).trans hprod_Di
            have h2 := mul_le_mul_of_nonneg_right hmul
              (Real.exp_pos ((kLen : ℝ) * (r * L_entry : ℝ))).le
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h2
            exact h2
          calc ‖Polynomial.eval z₀ (γ'.map (Int.castRingHom ℂ))‖
              ≤ (M : ℝ) * Real.exp ((kLen : ℝ) * (r * L_entry : ℝ)) := h1
            _ ≤ (M : ℝ) * Real.exp ((n * r * L_entry : ℕ) : ℝ) := by
                refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
                have hk_r : (kLen : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlen_le
                have hrl_nn : (0 : ℝ) ≤ (r : ℝ) * (L_entry : ℝ) := by positivity
                push_cast; nlinarith
            _ ≤ (M : ℝ) * (3 : ℝ) ^ (n * r * L_entry) :=
                mul_le_mul_of_nonneg_left (exp_nat_le_three_pow _) (Nat.cast_nonneg _)
            _ = (B_root : ℝ) := by simp [B_root]
        | nil =>
          have hcx_eq : cxF i = z₀ :: tail0 := by simpa [L0, hre_eq] using hL0_eq
          have hrest_ge : Real.exp (-(((tail0 ++ tail0.map star).length : ℝ) *
              (r * L_entry : ℝ))) ≤
              ((tail0 ++ tail0.map star).map fun w ↦
                ‖Polynomial.eval w (γ'.map (Int.castRingHom ℂ))‖).prod := by
            refine hlower_list _ fun w hw ↦ ?_
            rcases List.mem_append.mp hw with h1 | h2
            · exact Or.inl h1
            · rcases List.mem_map.mp h2 with ⟨u, hu, rfl⟩
              exact Or.inr (by simpa using hu)
          have hlen_le : (tail0 ++ tail0.map star).length ≤ n := by
            have : (L0 ++ (cxF i).map star).length = (tail0 ++ tail0.map star).length + 2 := by
              simp [hL0_eq, hcx_eq]; omega
            omega
          have hprod_split :
              ((L0 ++ (cxF i).map star).map fun w ↦
                ‖Polynomial.eval w (γ'.map (Int.castRingHom ℂ))‖).prod =
              ‖Polynomial.eval z₀ (γ'.map (Int.castRingHom ℂ))‖ ^ 2 *
                ((tail0 ++ tail0.map star).map fun w ↦
                  ‖Polynomial.eval w (γ'.map (Int.castRingHom ℂ))‖).prod := by
            rw [hL0_eq, hcx_eq]
            simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons,
              hconj_norm z₀]
            ring
          rw [hprod_split] at hprod_Di
          set kLen : ℕ := (tail0 ++ tail0.map star).length
          have hsq : ‖Polynomial.eval z₀ (γ'.map (Int.castRingHom ℂ))‖ ^ 2 ≤ (B_root : ℝ) := by
            have hmul : ‖Polynomial.eval z₀ (γ'.map (Int.castRingHom ℂ))‖ ^ 2 *
                Real.exp (-((kLen : ℝ) * (r * L_entry : ℝ))) ≤ (M : ℝ) :=
              (mul_le_mul_of_nonneg_left hrest_ge (sq_nonneg _)).trans hprod_Di
            have h2 := mul_le_mul_of_nonneg_right hmul
              (Real.exp_pos ((kLen : ℝ) * (r * L_entry : ℝ))).le
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h2
            calc ‖Polynomial.eval z₀ (γ'.map (Int.castRingHom ℂ))‖ ^ 2
                ≤ (M : ℝ) * Real.exp ((kLen : ℝ) * (r * L_entry : ℝ)) := h2
              _ ≤ (M : ℝ) * Real.exp ((n * r * L_entry : ℕ) : ℝ) := by
                  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
                  have hk_r : (kLen : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlen_le
                  have hrl_nn : (0 : ℝ) ≤ (r : ℝ) * (L_entry : ℝ) := by positivity
                  push_cast; nlinarith
              _ ≤ (M : ℝ) * (3 : ℝ) ^ (n * r * L_entry) :=
                  mul_le_mul_of_nonneg_left (exp_nat_le_three_pow _) (Nat.cast_nonneg _)
              _ = (B_root : ℝ) := by simp [B_root]
          by_cases h1 : ‖Polynomial.eval z₀ (γ'.map (Int.castRingHom ℂ))‖ ≤ 1
          · exact h1.trans (by exact_mod_cast hB_root_pos)
          · push Not at h1
            nlinarith

private lemma certValid_final_box_contradiction
    {n c_nat eMax M B_root B : ℕ}
    (A : _root_.Matrix (Fin n) (Fin n) ℤ)
    (v₀ : Fin n → ℤ) (v₀_list : List ℤ) (v : Fin n → ℤ)
    (f_L fRed_L a_L b_L : PolyList)
    (γ U : Polynomial ℤ)
    (hc_pos : 1 ≤ c_nat) (heMax_pos : 1 ≤ eMax)
    (hΔ_pos : 1 ≤ (PaperLib.Matrix.krylovMatrix A v₀).det.natAbs)
    (hf_monic : (toPoly f_L).Monic) (hf_deg : (toPoly f_L).natDegree = n)
    (hfRed_monic : (toPoly fRed_L).Monic) (hfRed_deg : 1 ≤ (toPoly fRed_L).natDegree)
    (hchar : A.charpoly = toPoly f_L)
    (hfRed_dvd_f : toPoly fRed_L ∣ toPoly f_L)
    (hf_dvd_pow : toPoly f_L ∣ toPoly fRed_L ^ eMax)
    (hbez_poly : toPoly a_L * toPoly fRed_L + toPoly b_L * Polynomial.derivative (toPoly fRed_L) =
      Polynomial.C (c_nat : ℤ))
    (hU_unit : IsUnit (Polynomial.aeval A U))
    (hv_unit : IsUnit (PaperLib.Matrix.krylovMatrix A v).det)
    (hγ_mul : Polynomial.aeval A γ *ᵥ v₀ = (PaperLib.Matrix.krylovMatrix A v₀).det • v)
    (hdet_fRed_pos :
      1 ≤ (Polynomial.aeval
        (PaperLib.Matrix.companion (toPoly fRed_L).natDegree (toPoly fRed_L))
        (U * γ)).det.natAbs)
    (hdet_fRed_le :
      (Polynomial.aeval
        (PaperLib.Matrix.companion (toPoly fRed_L).natDegree (toPoly fRed_L))
        (U * γ)).det.natAbs ≤ M)
    (hγ'_root_bound : ∀ z : ℂ, Polynomial.eval z ((toPoly fRed_L).map (Int.castRingHom ℂ)) = 0 →
      ‖Polynomial.eval z ((U * γ).map (Int.castRingHom ℂ))‖ ≤ (B_root : ℝ))
    (hv₀_bound : ∀ i : Fin n, (v₀ i).natAbs ≤ polyNormInfL v₀_list)
    (hB_eq : B = n * nilpotentBoundL f_L fRed_L eMax M (lagrangeBoundL fRed_L b_L B_root) *
      (max 1 (n * matNormInfL (PaperLib.Matrix.toListList A))) ^ n * polyNormInfL v₀_list)
    (hbox : ∀ w ∈ PaperLib.Matrix.listBox (-(Int.ofNat B)) (2 * B + 1) n,
      PaperLib.Matrix.listDet (PaperLib.Matrix.listKrylov (PaperLib.Matrix.toListList A) w) ≠ 1 ∧
      PaperLib.Matrix.listDet (PaperLib.Matrix.listKrylov (PaperLib.Matrix.toListList A) w) ≠ -1) :
    False := by
  set f := toPoly f_L
  set fRed := toPoly fRed_L
  set γ' := U * γ
  set Δ := (PaperLib.Matrix.krylovMatrix A v₀).det
  set β : Polynomial ℤ := γ' %ₘ fRed
  have hβ_deg : β.degree < fRed.degree :=
    Polynomial.degree_modByMonic_lt γ' hfRed_monic
  have hβ_root : ∀ z : ℂ, Polynomial.eval z (fRed.map (Int.castRingHom ℂ)) = 0 →
      ‖Polynomial.eval z (β.map (Int.castRingHom ℂ))‖ ≤ (B_root : ℝ) := by
    intro z hz
    have hmod := Polynomial.modByMonic_add_div γ' fRed
    have hev := congrArg (fun P ↦ Polynomial.eval z (P.map (Int.castRingHom ℂ))) hmod
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul,
      hz, zero_mul, add_zero] at hev
    rw [hev]
    exact hγ'_root_bound z hz
  set B₀ : ℕ := lagrangeBoundL fRed_L b_L B_root
  have hβ_norm : PaperLib.Polynomial.polyNormInf β ≤ B₀ :=
    (PaperLib.Polynomial.lagrange_normInf_bound hfRed_monic hfRed_deg hc_pos
      hbez_poly hβ_deg hβ_root).trans (lagrangeBound_le_lagrangeBoundL fRed_L b_L B_root)
  have hdet_β_eq : (Polynomial.aeval (PaperLib.Matrix.companion fRed.natDegree fRed) β).det =
      (Polynomial.aeval (PaperLib.Matrix.companion fRed.natDegree fRed) γ').det := by
    have hmod := Polynomial.modByMonic_add_div γ' fRed
    have hch : Polynomial.aeval (PaperLib.Matrix.companion fRed.natDegree fRed) fRed = 0 := by
      simpa [PaperLib.Matrix.charpoly_companion_natDegree hfRed_monic] using
        _root_.Matrix.aeval_self_charpoly (PaperLib.Matrix.companion fRed.natDegree fRed)
    have hae : Polynomial.aeval (PaperLib.Matrix.companion fRed.natDegree fRed) γ' =
        Polynomial.aeval (PaperLib.Matrix.companion fRed.natDegree fRed) β := by
      conv_lhs => rw [← hmod]
      rw [map_add, map_mul, hch, zero_mul, add_zero]
    rw [hae]
  obtain ⟨w_p, w_inv, w_q, hw_bez, hw_norm⟩ :=
    PaperLib.GroupTheory.SemidirectProduct.nilpotent_unit_reduction hf_monic hfRed_monic
      hfRed_deg heMax_pos hfRed_dvd_f hf_dvd_pow γ' (M := M) (B₀ := B₀)
      (by rw [hdet_β_eq]; exact hdet_fRed_pos)
      (by rw [hdet_β_eq]; exact hdet_fRed_le)
      hβ_norm
  set B₁ : ℕ := nilpotentBoundL f_L fRed_L eMax M B₀
  have hw_norm_L : PaperLib.Polynomial.polyNormInf ((w_p * γ') %ₘ f) ≤ B₁ :=
    hw_norm.trans (nilpotentBound_le_nilpotentBoundL f_L fRed_L eMax M B₀)
  let v_fin : Fin n → ℤ := Polynomial.aeval A (w_p * U) *ᵥ v
  have hv_fin_unit : IsUnit (PaperLib.Matrix.krylovMatrix A v_fin).det := by
    rw [PaperLib.Matrix.det_krylovMatrix_aeval_mulVec]
    have hw_u : IsUnit (Polynomial.aeval A w_p) :=
      isUnit_aeval_of_bezout A (by rw [hchar]; exact hw_bez)
    have hdet_u : IsUnit (Polynomial.aeval A (w_p * U)).det :=
      (_root_.Matrix.isUnit_iff_isUnit_det _).mp (by rw [map_mul]; exact hw_u.mul hU_unit)
    exact hdet_u.mul hv_unit
  set q_fin : Polynomial ℤ := (w_p * γ') %ₘ f
  have hΔ_v_fin : Δ • v_fin = Polynomial.aeval A q_fin *ᵥ v₀ := by
    have hmod := Polynomial.modByMonic_add_div (w_p * γ') f
    have hchA : Polynomial.aeval A f = 0 := by
      rw [← hchar]
      exact _root_.Matrix.aeval_self_charpoly A
    have hae_eq : Polynomial.aeval A (w_p * γ') = Polynomial.aeval A q_fin := by
      conv_lhs => rw [← hmod]
      rw [map_add, map_mul, hchA, zero_mul, add_zero]
    calc Δ • v_fin
        = Polynomial.aeval A (w_p * U) *ᵥ (Δ • v) := by
          rw [_root_.Matrix.mulVec_smul]
      _ = Polynomial.aeval A (w_p * U) *ᵥ (Polynomial.aeval A γ *ᵥ v₀) := by rw [hγ_mul]
      _ = Polynomial.aeval A (w_p * γ') *ᵥ v₀ := by
          rw [_root_.Matrix.mulVec_mulVec, ← map_mul, mul_assoc]
      _ = Polynomial.aeval A q_fin *ᵥ v₀ := by rw [hae_eq]
  have hn_pos : 1 ≤ n := by
    have h1 : fRed.natDegree ≤ f.natDegree :=
      Polynomial.natDegree_le_of_dvd hfRed_dvd_f hf_monic.ne_zero
    omega
  have hq_deg : ∀ k ≥ n, q_fin.coeff k = 0 := fun k hk ↦ by
    by_cases h0 : q_fin = 0
    · simp [h0]
    · have hlt : q_fin.natDegree < n := by
        rw [← hf_deg]
        exact Polynomial.natDegree_modByMonic_lt _ hf_monic
          (by intro hf0; rw [hf0, Polynomial.natDegree_one] at hf_deg; omega)
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hv_fin_box : ∀ i : Fin n, (v_fin i).natAbs ≤ B := by
    intro i
    have hle1 : (v_fin i).natAbs ≤ (Δ * v_fin i).natAbs := by
      rw [Int.natAbs_mul]
      exact Nat.le_mul_of_pos_left _ hΔ_pos
    have heq : Δ * v_fin i = (Polynomial.aeval A q_fin *ᵥ v₀) i := congrFun hΔ_v_fin i
    rw [heq] at hle1
    have hle2 := natAbs_aeval_mulVec_le A v₀ q_fin hq_deg hw_norm_L
      (matNormInfL_toListList_ge A) hv₀_bound i
    rw [hB_eq]
    exact hle1.trans hle2
  have hv_in_box : List.ofFn v_fin ∈ PaperLib.Matrix.listBox (-(Int.ofNat B)) (2 * B + 1) n := by
    rw [PaperLib.Matrix.mem_listBox_iff]
    refine ⟨by simp, fun a ha ↦ ?_⟩
    rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩
    have habs : (v_fin i).natAbs ≤ B := hv_fin_box i
    have h1 : -(B : ℤ) ≤ v_fin i ∧ v_fin i ≤ (B : ℤ) :=
      abs_le.mp (by rw [Int.abs_eq_natAbs]; exact_mod_cast habs)
    simp only [Int.ofNat_eq_natCast]
    omega
  have hcontra := hbox (List.ofFn v_fin) hv_in_box
  rw [PaperLib.Matrix.listDet_listKrylov_toListList] at hcontra
  rcases Int.isUnit_iff.mp hv_fin_unit with h1 | h1
  · exact hcontra.1 h1
  · exact hcontra.2 h1

/-- **Soundness of `CertValid`**: if `L = toListList (g : Matrix (Fin n) (Fin n) ℤ)` and
`CertValid L cert` holds, then `g` admits no integral cyclic vector. -/
theorem certValid_sound {n : ℕ} (g : GL (Fin n) ℤ) {cert : CompanionCert}
    (hcert : CertValid (PaperLib.Matrix.toListList (g : _root_.Matrix (Fin n) (Fin n) ℤ)) cert) :
    ∀ v : Fin n → ℤ,
      ¬ IsUnit (PaperLib.Matrix.krylovMatrix (g : _root_.Matrix (Fin n) (Fin n) ℤ) v).det := by
  set A : _root_.Matrix (Fin n) (Fin n) ℤ := (g : _root_.Matrix (Fin n) (Fin n) ℤ)
  set L : List (List ℤ) := PaperLib.Matrix.toListList A
  have hL_len : L.length = n := PaperLib.Matrix.length_toListList A
  obtain ⟨_hunim, hn_pos_L, hv₀_len_L, hΔ_ne_L, hfac_ne, hfac_valid, hdeg_sum_L, heval_L,
    hc_pos, hbez_L, hunits_len, hunits_eq, hlb_len, hlb_rows, hlog_valid, hic_valid, hbox⟩ := hcert
  have hn_pos : 1 ≤ n := by omega
  set v₀_list := cert.1
  set factors := cert.2.1
  set a_L := cert.2.2.1.1.1
  set b_L := cert.2.2.1.1.2
  set c_nat := cert.2.2.1.2
  set units := cert.2.2.2.1
  set logBounds := cert.2.2.2.2.1
  set ic := cert.2.2.2.2.2.1
  set L_entry := cert.2.2.2.2.2.2
  set f_L := factorProdPoly factors
  set fRed_L := factorRedPoly factors
  set places := nonOmittedCenters factors
  set r := places.length
  set B := computeFinalBoxBound L cert
  have hv₀_len : v₀_list.length = n := by omega
  let v₀ : Fin n → ℤ := fun i ↦ v₀_list.getD i.val 0
  have hv₀_ofFn : List.ofFn v₀ = v₀_list := by
    refine List.ext_getElem (by simp [hv₀_len]) fun k hk₁ hk₂ ↦ ?_
    simp only [List.getElem_ofFn, v₀, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk₂,
      Option.getD_some]
  set Δ : ℤ := (PaperLib.Matrix.krylovMatrix A v₀).det
  have hΔ_eq_L : PaperLib.Matrix.listDet (PaperLib.Matrix.listKrylov L v₀_list) = Δ := by
    rw [← hv₀_ofFn, PaperLib.Matrix.listDet_listKrylov_toListList]
  have hΔ_ne : Δ ≠ 0 := by rwa [← hΔ_eq_L]
  have hΔ_pos : 1 ≤ Δ.natAbs := Int.natAbs_pos.mpr hΔ_ne
  -- Factor polynomial properties
  have hfac_monic : ∀ fc ∈ factors,
      (toPoly fc.1.1).Monic ∧ (toPoly fc.1.1).natDegree = fc.1.1.length - 1 ∧ 1 ≤ fc.1.2 := by
    intro fc hfc
    have hv := hfac_valid fc hfc
    have hvlen : 1 ≤ fc.1.1.length := by have := hv.1; omega
    have hm := toPoly_monic_of_last hvlen hv.2.1
    exact ⟨hm.1, hm.2, hv.2.2.1⟩
  set f : Polynomial ℤ := toPoly f_L
  set fRed : Polynomial ℤ := toPoly fRed_L
  have hf_prod : f = (factors.map fun fc ↦ (toPoly fc.1.1) ^ fc.1.2).prod := by
    simp only [f, f_L, factorProdPoly_def, toPoly_polyProdL, List.map_map]
    congr 1; refine List.map_congr_left fun fc _ ↦ toPoly_polyPowL fc.1.1 fc.1.2
  have hfRed_prod : fRed = (factors.map fun fc ↦ toPoly fc.1.1).prod := by
    simp only [fRed, fRed_L, factorRedPoly_def, toPoly_polyProdL, List.map_map]
    rfl
  have hf_monic_deg : f.Monic ∧ f.natDegree = n := by
    rw [hf_prod]
    obtain ⟨hm, hd⟩ := monic_prod_of_monic _ fun p hp ↦ by
      rcases List.mem_map.mp hp with ⟨fc, hfc, rfl⟩
      exact (hfac_monic fc hfc).1.pow fc.1.2
    refine ⟨hm, ?_⟩
    rw [hd, List.map_map]
    simp only [Function.comp_def]
    have hsum : ((factors.map fun fc ↦ ((toPoly fc.1.1) ^ fc.1.2).natDegree).sum) =
        (factors.map fun fc ↦ (fc.1.1.length - 1) * fc.1.2).sum := by
      congr 1
      refine List.map_congr_left fun fc hfc ↦ ?_
      rw [(hfac_monic fc hfc).1.natDegree_pow, (hfac_monic fc hfc).2.1, mul_comm]
    rw [hsum, hdeg_sum_L, hL_len]
  have hfRed_monic_deg : fRed.Monic ∧ 1 ≤ fRed.natDegree := by
    rw [hfRed_prod]
    obtain ⟨hm, hd⟩ := monic_prod_of_monic _ fun p hp ↦ by
      rcases List.mem_map.mp hp with ⟨fc, hfc, rfl⟩
      exact (hfac_monic fc hfc).1
    refine ⟨hm, ?_⟩
    rw [hd, List.map_map]
    cases hfacs : factors with
    | nil => simp [hfacs] at hfac_ne
    | cons fc0 rest =>
      have hfc0_mem : fc0 ∈ factors := by simp [hfacs]
      have hfc0_v := hfac_valid fc0 hfc0_mem
      have hd0 : 1 ≤ (toPoly fc0.1.1).natDegree := by
        rw [(hfac_monic fc0 hfc0_mem).2.1]; have := hfc0_v.1; omega
      simp only [List.map_cons, List.sum_cons, Function.comp_def]
      omega
  have hchar : A.charpoly = f := by
    refine charpoly_eq_of_eval_range A hf_monic_deg.1 hf_monic_deg.2 fun k hk ↦ ?_
    have h1 := heval_L k (by rwa [hL_len])
    rw [hL_len, polyEvalZ_eq] at h1
    exact h1
  -- Extract roots for every factor
  have hex_roots : ∀ i : Fin factors.length,
      ∃ (reals : List ℝ) (cx : List ℂ),
        reals.length = factors[i].2.2.1.length ∧
        cx.length = factors[i].2.2.2.length ∧
        (∀ k (hk : k < reals.length),
          ‖(reals[k] : ℂ) - cqVal (cqOfReal (factors[i].2.2.1.getD k (0, 1)))‖ <
            qVal factors[i].2.1) ∧
        (∀ k (hk : k < cx.length),
          ‖cx[k] - cqVal (factors[i].2.2.2.getD k (cqOfInt 0))‖ < qVal factors[i].2.1) ∧
        ((toPoly factors[i].1.1).map (Int.castRingHom ℂ)).roots =
          ↑(reals.map ((↑) : ℝ → ℂ) ++ cx ++ cx.map star) := fun i ↦
    factorCert_roots (hfac_valid factors[i] (List.getElem_mem i.isLt))
  choose realsF cxF hreF_len hcxF_len hreF_dist hcxF_dist hrootsF_eq using hex_roots
  -- Assemble the non-omitted exact roots aligned 1-to-1 with `places = nonOmittedCenters factors`
  let factorNonOmittedRoots : Fin factors.length → List ℂ := fun i ↦
    ((realsF i).map ((↑) : ℝ → ℂ) ++ cxF i).tail
  let nonOmittedRoots : List ℂ :=
    (List.finRange factors.length).flatMap factorNonOmittedRoots
  obtain ⟨hroots_len_raw, hplace_match_aux⟩ := certValid_place_match factors hfac_valid
    realsF cxF hreF_len hcxF_len hreF_dist hcxF_dist hrootsF_eq
  have hroots_len : nonOmittedRoots.length = r := hroots_len_raw
  have hplace_match : ∀ j : Fin r,
      let pl := places.getD j.val (cqOfInt 0, (1, 1), 2)
      let z := nonOmittedRoots[j.val]'(by omega)
      cqValid pl.1 ∧ qValid pl.2.1 ∧ 0 < qVal pl.2.1 ∧ qVal pl.2.1 ≤ 1 ∧ 1 ≤ pl.2.2 ∧
        ‖z - cqVal pl.1‖ < qVal pl.2.1 ∧ ‖z‖ ≤ (pl.2.2 : ℝ) - 1 :=
    fun j ↦ hplace_match_aux j (by omega)
  -- Define the r × r real log matrix M_log
  let uPoly : Fin r → Polynomial ℤ := fun i ↦ toPoly (units.getD i.val ([], [], [])).1
  let vPoly : Fin r → Polynomial ℤ := fun i ↦ toPoly (units.getD i.val ([], [], [])).2.1
  let qPoly : Fin r → Polynomial ℤ := fun i ↦ toPoly (units.getD i.val ([], [], [])).2.2
  have huv_eq : ∀ i : Fin r, uPoly i * vPoly i = 1 + qPoly i * f := by
    intro i
    have hi : i.val < units.length := by omega
    have hmem : units[i.val] ∈ units := List.getElem_mem hi
    have hpe := (polyEqL_iff _ _).mp (hunits_eq units[i.val] hmem)
    rw [toPoly_polyMulL, toPoly_polyAddL, toPoly_polyMulL] at hpe
    have hget : units.getD i.val ([], [], []) = units[i.val] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    have h1 : toPoly ([1] : PolyList) = 1 := by simp [toPoly_cons]
    simp only [uPoly, vPoly, qPoly, hget, f, f_L]
    simpa [h1] using hpe
  let M_log : _root_.Matrix (Fin r) (Fin r) ℝ := fun i j ↦
    Real.log ‖Polynomial.eval (nonOmittedRoots[j.val]'(by omega))
      ((uPoly i).map (Int.castRingHom ℂ))‖
  have hM_bounds : ∀ i j : Fin r,
      let defLE : LogEntryCert := (((1, 1), (1, 1)), ((0, 1), (0, 1)), 1)
      let le := (logBounds.getD i.val []).getD j.val defLE
      qValid le.2.1.1 ∧ qValid le.2.1.2 ∧ qVal le.2.1.1 ≤ M_log i j ∧ M_log i j ≤ qVal le.2.1.2 ∧
        |M_log i j| ≤ (L_entry : ℝ) := by
    intro i j
    have hlv := hlog_valid i.val (List.mem_range.mpr i.isLt) j.val (List.mem_range.mpr j.isLt)
    obtain ⟨hc, hδv, hδpos, hδle1, hR, hdist, hzR⟩ := hplace_match j
    have hb := logEntry_bounds hlv hc hδv hδpos hδle1 hR hdist hzR
    exact ⟨hlv.2.2.2.1, hlv.2.2.2.2.1, hb.2.1, hb.2.2.1, hb.2.2.2⟩
  have hM_det_ne : M_log.det ≠ 0 :=
    invCert_det_ne_zero hic_valid fun i j ↦ by
      obtain ⟨h1, h2, h3, h4, _⟩ := hM_bounds i j
      exact ⟨h1, h2, h3, h4⟩
  -- Now assume for contradiction there exists v : Fin n → ℤ with IsUnit (krylovMatrix A v).det
  intro v hv_unit
  -- Step 1: express Δ • v = aeval A γ *ᵥ v₀ with |(aeval A γ).det| = |Δ|^(n-1)
  let wVec : Fin n → ℤ := (PaperLib.Matrix.krylovMatrix A v₀).adjugate *ᵥ v
  let γ : Polynomial ℤ := ∑ k : Fin n, Polynomial.C (wVec k) * Polynomial.X ^ k.val
  have hγ_mul : Polynomial.aeval A γ *ᵥ v₀ = Δ • v := by
    rw [← PaperLib.Matrix.krylovMatrix_mulVec_eq_aeval A v₀ wVec]
    simp only [wVec, _root_.Matrix.mulVec_mulVec, _root_.Matrix.mul_adjugate,
      _root_.Matrix.smul_mulVec, _root_.Matrix.one_mulVec, Δ]
  have hγ_det_abs : (Polynomial.aeval A γ).det.natAbs = Δ.natAbs ^ (n - 1) := by
    have h1 : (PaperLib.Matrix.krylovMatrix A (Δ • v)).det =
        (Polynomial.aeval A γ).det * Δ := by
      rw [← hγ_mul, PaperLib.Matrix.det_krylovMatrix_aeval_mulVec]
    rw [PaperLib.Matrix.krylovMatrix_smul, _root_.Matrix.det_smul, Fintype.card_fin] at h1
    have hv_abs : (PaperLib.Matrix.krylovMatrix A v).det.natAbs = 1 :=
      Int.isUnit_iff_natAbs_eq.mp hv_unit
    have h2 := congrArg Int.natAbs h1
    rw [Int.natAbs_mul, Int.natAbs_pow, hv_abs, mul_one, Int.natAbs_mul] at h2
    have hpow : Δ.natAbs ^ n = Δ.natAbs ^ (n - 1) * Δ.natAbs := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    rw [hpow] at h2
    exact Nat.eq_of_mul_eq_mul_right (by omega) h2.symm
  -- Step 2: solve M_logᵀ *ᵥ c = -(log ‖γ(z_j)‖) and round to integers n_i
  have hγ_nz_root : ∀ z : ℂ, Polynomial.eval z (f.map (Int.castRingHom ℂ)) = 0 →
      Polynomial.eval z (γ.map (Int.castRingHom ℂ)) ≠ 0 := by
    intro z hz hγz
    have hdet0 : ((Polynomial.aeval A γ).det : ℂ) = 0 := by
      rw [intCast_det_aeval_eq_prod_roots A γ, hchar]
      refine Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨z, ?_, hγz⟩)
      exact (Polynomial.mem_roots (hf_monic_deg.1.map _).ne_zero).mpr hz
    have h0 : (Polynomial.aeval A γ).det = 0 :=
      Int.cast_injective (α := ℂ) (by simpa using hdet0)
    have habs0 : (Polynomial.aeval A γ).det.natAbs = 0 := by simp [h0]
    rw [hγ_det_abs] at habs0
    exact (pow_ne_zero (n - 1) (by omega : Δ.natAbs ≠ 0)) habs0
  let rhs : Fin r → ℝ := fun j ↦
    -Real.log ‖Polynomial.eval (nonOmittedRoots[j.val]'(by omega))
      (γ.map (Int.castRingHom ℂ))‖
  let cVec : Fin r → ℝ := (M_logᵀ)⁻¹ *ᵥ rhs
  have hcVec_eq : M_logᵀ *ᵥ cVec = rhs := by
    have hdetT : M_logᵀ.det ≠ 0 := by rwa [_root_.Matrix.det_transpose]
    rw [_root_.Matrix.mulVec_mulVec, _root_.Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetT),
      _root_.Matrix.one_mulVec]
  let nVec : Fin r → ℤ := fun i ↦ ⌊cVec i + (1 / 2 : ℝ)⌋
  have hnVec_close : ∀ i : Fin r, |(nVec i : ℝ) - cVec i| ≤ (1 / 2 : ℝ) := by
    intro i
    have h1 := Int.floor_le (cVec i + 1 / 2)
    have h2 := Int.lt_floor_add_one (cVec i + 1 / 2)
    rw [abs_le]; constructor <;> linarith
  -- Build the unit polynomial U = ∏_i (if 0 ≤ n_i then u_i^|n_i| else v_i^|n_i|)
  let uTerm : Fin r → Polynomial ℤ := fun i ↦
    if 0 ≤ nVec i then (uPoly i) ^ (nVec i).natAbs else (vPoly i) ^ (nVec i).natAbs
  let U : Polynomial ℤ := ∏ i : Fin r, uTerm i
  let γ' : Polynomial ℤ := U * γ
  have hU_unit : IsUnit (Polynomial.aeval A U) := by
    have hterm_unit : ∀ i : Fin r, IsUnit (Polynomial.aeval A (uTerm i)) := by
      intro i
      simp only [uTerm]
      split_ifs
      · rw [map_pow]
        exact (isUnit_aeval_of_bezout A (by rw [hchar]; exact huv_eq i)).pow _
      · rw [map_pow]
        have hvu : vPoly i * uPoly i = 1 + qPoly i * A.charpoly := by
          rw [mul_comm, hchar]; exact huv_eq i
        exact (isUnit_aeval_of_bezout A hvu).pow _
    have hprod_unit : ∀ s : Finset (Fin r), IsUnit (Polynomial.aeval A (∏ i ∈ s, uTerm i)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.prod_cons, map_mul]
        exact (hterm_unit a).mul ih
    exact hprod_unit Finset.univ
  have hU_det_abs : (Polynomial.aeval A U).det.natAbs = 1 := by
    have h1 : IsUnit (Polynomial.aeval A U).det :=
      (_root_.Matrix.isUnit_iff_isUnit_det _).mp hU_unit
    exact Int.isUnit_iff_natAbs_eq.mp h1
  have hγ'_det_abs : (Polynomial.aeval A γ').det.natAbs = Δ.natAbs ^ (n - 1) := by
    rw [map_mul, _root_.Matrix.det_mul, Int.natAbs_mul, hU_det_abs, one_mul, hγ_det_abs]
  -- Evaluate log ‖γ'(z_j)‖ at every non-omitted root z_j
  have hlog_γ'_nonOmitted : ∀ j : Fin r,
      |Real.log ‖Polynomial.eval (nonOmittedRoots[j.val]'(by omega))
        (γ'.map (Int.castRingHom ℂ))‖| ≤ (r * L_entry : ℝ) := by
    intro j
    set z := nonOmittedRoots[j.val]'(by omega)
    have hz_f : Polynomial.eval z (f.map (Int.castRingHom ℂ)) = 0 := by
      have hz_mem : z ∈ nonOmittedRoots := List.getElem_mem _
      rcases List.mem_flatMap.mp hz_mem with ⟨i, _, hzi⟩
      have hzi_r : z ∈ ((toPoly factors[i].1.1).map (Int.castRingHom ℂ)).roots := by
        rw [hrootsF_eq i, Multiset.mem_coe]
        exact List.mem_append_left _ (List.mem_of_mem_tail hzi)
      have hz_pi : Polynomial.eval z ((toPoly factors[i].1.1).map (Int.castRingHom ℂ)) = 0 :=
        (Polynomial.mem_roots
          ((hfac_monic factors[i] (List.getElem_mem i.isLt)).1.map _).ne_zero).mp hzi_r
      have hdvd : toPoly factors[i].1.1 ∣ f := by
        rw [hf_prod]
        have he_i : 1 ≤ factors[i].1.2 := (hfac_monic factors[i] (List.getElem_mem i.isLt)).2.2
        exact dvd_trans (dvd_pow_self _ (by omega))
          (List.dvd_prod (List.mem_map.mpr ⟨factors[i], List.getElem_mem i.isLt, rfl⟩))
      rcases hdvd with ⟨q, hq⟩
      rw [hq, Polynomial.map_mul, Polynomial.eval_mul, hz_pi, zero_mul]
    have huv_z : ∀ i : Fin r,
        Polynomial.eval z ((uPoly i).map (Int.castRingHom ℂ)) *
          Polynomial.eval z ((vPoly i).map (Int.castRingHom ℂ)) = 1 := by
      intro i
      have h := congrArg (fun P ↦ Polynomial.eval z (P.map (Int.castRingHom ℂ))) (huv_eq i)
      simpa [Polynomial.map_mul, Polynomial.map_add, hz_f] using h
    have hu_pos : ∀ i : Fin r, 0 < ‖Polynomial.eval z ((uPoly i).map (Int.castRingHom ℂ))‖ := by
      intro i
      have h := huv_z i
      have hne : Polynomial.eval z ((uPoly i).map (Int.castRingHom ℂ)) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at h; exact zero_ne_one h
      exact norm_pos_iff.mpr hne
    have hv_norm : ∀ i : Fin r,
        ‖Polynomial.eval z ((vPoly i).map (Int.castRingHom ℂ))‖ =
          ‖Polynomial.eval z ((uPoly i).map (Int.castRingHom ℂ))‖⁻¹ := by
      intro i
      have h := congrArg norm (huv_z i)
      rw [norm_mul, norm_one] at h
      exact eq_inv_of_mul_eq_one_right h
    have hterm_log : ∀ i : Fin r,
        0 < ‖Polynomial.eval z ((uTerm i).map (Int.castRingHom ℂ))‖ ∧
        Real.log ‖Polynomial.eval z ((uTerm i).map (Int.castRingHom ℂ))‖ =
          (nVec i : ℝ) * M_log i j := by
      intro i
      simp only [uTerm]
      split_ifs with hnn
      · rw [Polynomial.map_pow, Polynomial.eval_pow, norm_pow]
        refine ⟨pow_pos (hu_pos i) _, ?_⟩
        rw [Real.log_pow]
        have : ((nVec i).natAbs : ℝ) = (nVec i : ℝ) := by
          rw [← Int.cast_natCast (R := ℝ), Int.natAbs_of_nonneg hnn]
        rw [this]
      · rw [Polynomial.map_pow, Polynomial.eval_pow, norm_pow, hv_norm i]
        refine ⟨pow_pos (inv_pos.mpr (hu_pos i)) _, ?_⟩
        rw [Real.log_pow, Real.log_inv]
        have hneg : nVec i < 0 := not_le.mp hnn
        have : ((nVec i).natAbs : ℝ) = -(nVec i : ℝ) := by
          rw [← Int.cast_natCast (R := ℝ), Int.ofNat_natAbs_of_nonpos hneg.le, Int.cast_neg]
        rw [this]; ring
    have hγz_pos : 0 < ‖Polynomial.eval z (γ.map (Int.castRingHom ℂ))‖ :=
      norm_pos_iff.mpr (hγ_nz_root z hz_f)
    have hUz_norm : ‖Polynomial.eval z (U.map (Int.castRingHom ℂ))‖ =
        ∏ i : Fin r, ‖Polynomial.eval z ((uTerm i).map (Int.castRingHom ℂ))‖ := by
      simp only [U, Polynomial.map_prod, Polynomial.eval_prod, norm_prod]
    have hUz_pos : 0 < ‖Polynomial.eval z (U.map (Int.castRingHom ℂ))‖ := by
      rw [hUz_norm]
      exact Finset.prod_pos fun i _ ↦ (hterm_log i).1
    have hlog_γ' : Real.log ‖Polynomial.eval z (γ'.map (Int.castRingHom ℂ))‖ =
        ∑ i : Fin r, ((nVec i : ℝ) - cVec i) * M_log i j := by
      rw [show γ' = U * γ from rfl, Polynomial.map_mul, Polynomial.eval_mul, norm_mul,
        Real.log_mul hUz_pos.ne' hγz_pos.ne', hUz_norm,
        Real.log_prod (fun i _ ↦ (hterm_log i).1.ne')]
      have hsum_c : ∑ i : Fin r, cVec i * M_log i j = rhs j := by
        have h := congrFun hcVec_eq j
        rw [← h]
        simp only [_root_.Matrix.mulVec, dotProduct, _root_.Matrix.transpose_apply]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      calc (∑ i : Fin r, Real.log ‖Polynomial.eval z ((uTerm i).map (Int.castRingHom ℂ))‖) +
            Real.log ‖Polynomial.eval z (γ.map (Int.castRingHom ℂ))‖
          = (∑ i : Fin r, (nVec i : ℝ) * M_log i j) - rhs j := by
            simp only [rhs, sub_neg_eq_add]
            congr 1
            exact Finset.sum_congr rfl fun i _ ↦ (hterm_log i).2
        _ = (∑ i : Fin r, (nVec i : ℝ) * M_log i j) - ∑ i : Fin r, cVec i * M_log i j := by
            rw [hsum_c]
        _ = ∑ i : Fin r, ((nVec i : ℝ) - cVec i) * M_log i j := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hlog_γ']
    calc |∑ i : Fin r, ((nVec i : ℝ) - cVec i) * M_log i j|
        ≤ ∑ i : Fin r, |((nVec i : ℝ) - cVec i) * M_log i j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin r, |(nVec i : ℝ) - cVec i| * |M_log i j| :=
          Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
      _ ≤ ∑ _i : Fin r, (1 : ℝ) * (L_entry : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦
            mul_le_mul ((hnVec_close i).trans (by norm_num)) (hM_bounds i j).2.2.2.2
              (abs_nonneg _) zero_le_one
      _ = (r * L_entry : ℝ) := by simp [Finset.sum_const]
  -- Step 3: Bound ‖γ'(z)‖ ≤ B_root at EVERY root z of fRed, and 1 ≤ |det γ'(C_{fRed})| ≤ M
  set M : ℕ := Δ.natAbs ^ (n - 1)
  set B_root : ℕ := M * 3 ^ (n * r * L_entry)
  have hM_pos : 1 ≤ M := Nat.one_le_pow _ _ hΔ_pos
  have hB_root_pos : 1 ≤ B_root := Nat.mul_pos hM_pos (Nat.one_le_pow _ _ (by omega))
  have hdet_factors :=
    det_aeval_prod_eq A (fun fc hfc ↦ (hfac_monic fc hfc).1) (hchar.trans hf_prod) γ'
  have hdet_fRed := det_aeval_companion_prod_eq (fun fc hfc ↦ (hfac_monic fc hfc).1) γ'
  have hDi_bounds : ∀ i : Fin factors.length,
      let Di :=
        (Polynomial.aeval
          (PaperLib.Matrix.companion (toPoly factors[i].1.1).natDegree
            (toPoly factors[i].1.1)) γ').det
      1 ≤ Di.natAbs ∧ Di.natAbs ≤ M := by
    have hprod_natAbs : ∀ (ls : List ℤ), ls.prod.natAbs = (ls.map Int.natAbs).prod := by
      intro ls; induction ls with | nil => simp | cons a as ih => simp [Int.natAbs_mul, ih]
    have hM_eq : M = (factors.map fun fc ↦
        (Polynomial.aeval
          (PaperLib.Matrix.companion (toPoly fc.1.1).natDegree (toPoly fc.1.1))
          γ').det.natAbs ^ fc.1.2).prod := by
      have h := congrArg Int.natAbs hdet_factors
      rw [hγ'_det_abs, hprod_natAbs, List.map_map] at h
      simpa only [Function.comp_def, Int.natAbs_pow, M] using h
    intro i
    set Di :=
      (Polynomial.aeval
        (PaperLib.Matrix.companion (toPoly factors[i].1.1).natDegree
          (toPoly factors[i].1.1)) γ').det
    have hdvd : Di.natAbs ^ factors[i].1.2 ∣ M := by
      rw [hM_eq]
      exact List.dvd_prod (List.mem_map.mpr ⟨factors[i], List.getElem_mem i.isLt, rfl⟩)
    have hDi_pos : 1 ≤ Di.natAbs := by
      by_contra h0
      have hDi0 : Di.natAbs = 0 := by omega
      have he_pos : 1 ≤ factors[i].1.2 := (hfac_monic factors[i] (List.getElem_mem i.isLt)).2.2
      have hpow0 : Di.natAbs ^ factors[i].1.2 = 0 := by rw [hDi0]; exact zero_pow (by omega)
      rw [hpow0] at hdvd
      have hM0 : M = 0 := zero_dvd_iff.mp hdvd
      omega
    have hDi_le : Di.natAbs ≤ M := by
      have h1 : Di.natAbs ≤ Di.natAbs ^ factors[i].1.2 :=
        Nat.le_self_pow (by have := (hfac_monic factors[i] (List.getElem_mem i.isLt)).2.2; omega) _
      exact h1.trans (Nat.le_of_dvd (by omega) hdvd)
    exact ⟨hDi_pos, hDi_le⟩
  have hdet_fRed_bounds :
      1 ≤ (Polynomial.aeval
        (PaperLib.Matrix.companion fRed.natDegree fRed) γ').det.natAbs ∧
      (Polynomial.aeval
        (PaperLib.Matrix.companion fRed.natDegree fRed) γ').det.natAbs ≤ M := by
    have hprod_natAbs : ∀ (ls : List ℤ), ls.prod.natAbs = (ls.map Int.natAbs).prod := by
      intro ls; induction ls with | nil => simp | cons a as ih => simp [Int.natAbs_mul, ih]
    rw [hfRed_prod, hdet_fRed, hprod_natAbs, List.map_map]
    have hM_eq : M = (factors.map fun fc ↦
        (Polynomial.aeval
          (PaperLib.Matrix.companion (toPoly fc.1.1).natDegree (toPoly fc.1.1))
          γ').det.natAbs ^ fc.1.2).prod := by
      have h := congrArg Int.natAbs hdet_factors
      rw [hγ'_det_abs, hprod_natAbs, List.map_map] at h
      simpa only [Function.comp_def, Int.natAbs_pow, M] using h
    constructor
    · have haux : ∀ (l : List ℕ), (∀ a ∈ l, 1 ≤ a) → 1 ≤ l.prod := by
        intro l hl; induction l with
        | nil => simp
        | cons a as ih => exact Nat.mul_pos (hl a (by simp)) (ih fun b hb ↦ hl b (by simp [hb]))
      refine haux _ fun a ha ↦ ?_
      rcases List.mem_map.mp ha with ⟨fc, hfc, rfl⟩
      rcases List.mem_iff_getElem.mp hfc with ⟨idx, hidx, rfl⟩
      exact (hDi_bounds ⟨idx, hidx⟩).1
    · rw [hM_eq]
      have haux : ∀ (l : List FactorCert), (∀ fc ∈ l, 1 ≤ fc.1.2) →
          (l.map fun fc ↦
            (Polynomial.aeval
              (PaperLib.Matrix.companion (toPoly fc.1.1).natDegree (toPoly fc.1.1))
              γ').det.natAbs).prod ≤
          (l.map fun fc ↦
            (Polynomial.aeval
              (PaperLib.Matrix.companion (toPoly fc.1.1).natDegree (toPoly fc.1.1))
              γ').det.natAbs ^ fc.1.2).prod := by
        intro l hl
        induction l with
        | nil => simp
        | cons fc rest ih =>
          simp only [List.map_cons, List.prod_cons]
          exact Nat.mul_le_mul (Nat.le_self_pow (by have := hl fc (by simp); omega) _)
            (ih fun x hx ↦ hl x (by simp [hx]))
      exact haux factors fun fc hfc ↦ (hfac_monic fc hfc).2.2
  -- Bound ‖γ'(z)‖ ≤ B_root at every root z of fRed
  have hγ'_root_bound : ∀ z : ℂ, Polynomial.eval z (fRed.map (Int.castRingHom ℂ)) = 0 →
      ‖Polynomial.eval z (γ'.map (Int.castRingHom ℂ))‖ ≤ (B_root : ℝ) := by
    intro z hz
    rw [hfRed_prod] at hz
    exact certValid_root_bound hn_pos hM_pos factors hfac_valid hfac_monic
      (by rwa [hL_len] at hdeg_sum_L) realsF cxF hreF_len hcxF_len hrootsF_eq
      γ' hDi_bounds hroots_len hlog_γ'_nonOmitted z hz
  -- Step 4: Lagrange interpolation bound on γ' %ₘ fRed
  have hbez_poly : toPoly a_L * fRed + toPoly b_L * Polynomial.derivative fRed =
      Polynomial.C (c_nat : ℤ) := by
    have h := (polyEqL_iff _ _).mp hbez_L
    rw [toPoly_polyAddL, toPoly_polyMulL, toPoly_polyMulL, toPoly_polyDerivL] at h
    simpa [fRed, fRed_L, toPoly_cons] using h
  set eMax : ℕ := factorMaxExp factors
  have heMax_pos : 1 ≤ eMax := (foldl_max_nat_ge _ 1).1
  have hfRed_dvd_f : fRed ∣ f := by
    rw [hfRed_prod, hf_prod]
    exact prod_dvd_prod_pow factors fun fc hfc ↦ (hfac_monic fc hfc).2.2
  have hf_dvd_pow : f ∣ fRed ^ eMax := by
    rw [hf_prod, hfRed_prod]
    exact prod_dvd_pow_of_le factors eMax fun fc hfc ↦
      (foldl_max_nat_ge _ 1).2 fc.1.2 (List.mem_map.mpr ⟨fc, hfc, rfl⟩)
  have hv₀_bound : ∀ i : Fin n, (v₀ i).natAbs ≤ polyNormInfL v₀_list := by
    intro i
    rw [polyNormInfL_eq]
    have hcoeff : (toPoly v₀_list).coeff i.val = v₀ i := toPoly_coeff v₀_list i.val
    rw [← hcoeff]
    exact PaperLib.Polynomial.natAbs_coeff_le_polyNormInf _ _
  have hB_eq : B = n * nilpotentBoundL f_L fRed_L eMax M (lagrangeBoundL fRed_L b_L B_root) *
      (max 1 (n * matNormInfL (PaperLib.Matrix.toListList A))) ^ n * polyNormInfL v₀_list := by
    simp only [B, computeFinalBoxBound_def, hL_len, hΔ_eq_L, natPow_eq, B_root, M, eMax,
      f_L, fRed_L, r, places, L_entry, b_L, factors, v₀_list, L]
  exact certValid_final_box_contradiction A v₀ v₀_list v f_L fRed_L a_L b_L γ U
    hc_pos heMax_pos hΔ_pos hf_monic_deg.1 hf_monic_deg.2 hfRed_monic_deg.1 hfRed_monic_deg.2
    hchar hfRed_dvd_f hf_dvd_pow hbez_poly hU_unit hv_unit hγ_mul
    hdet_fRed_bounds.1 hdet_fRed_bounds.2 hγ'_root_bound hv₀_bound hB_eq
    (fun w hw ↦ hbox w (by rwa [hL_len]))

end Soundness

end PaperLib.FreeByCyclic
