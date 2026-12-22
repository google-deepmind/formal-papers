module

public import PaperLib.Combinatorics.Analytic.MultivariateLagrangePicard
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.MvPowerSeries.Substitution

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.Tactic

/-!
# Multivariate Lagrange Inversion (Good's Formula)

This module establishes Good's multivariate Lagrange inversion theorem over commutative
$\mathbb{Q}$-algebras via formal residue calculus in the localization away from
$\prod_{i \in \sigma} X_i$ and the Piola divergence identity:
$$[X^n] F(w(X)) = [X^n]\!\left(F(X) \, \det J_\Phi(X) \prod_{i \in \sigma} \Phi_i(X)^{n_i}\right),$$
where $w = \mathrm{multivariateLagrange}\ \Phi$ is the unique implicit solution to
$w_i(X) = X_i \, \Phi_i(w(X))$ ($w_i(0) = 0$) and
$J_\Phi(X) = I_\sigma - (X_i \Phi_i(X)^{-1} \partial_{X_j} \Phi_i(X))_{i,j \in \sigma}$
is Good's Jacobian matrix.

## Main declarations

- `MvPowerSeries.coeff_subst_multivariateLagrange`, `MvPowerSeries.coeff_multivariateLagrange`:
  Good's multivariate Lagrange inversion theorem for general substituted series and coordinate
  series.
- `MvPowerSeries.coeff_multivariateLagrange_finOne_catalan`,
  `MvPowerSeries.coeff_multivariateLagrange_finOne_catalan_three`:
  concrete univariate Catalan coefficient witnesses (plus a private bivariate witness).

## References

* Jochem Hoogendijk, Ivan Kryven, Camillo Schenone, *Gelation and localization in multicomponent
  coagulation with multiplicative kernel through branching processes*, arXiv:2401.12844 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace MvPowerSeries

open Finsupp Finset

/-! ### Localized formal residue calculus -/

section ResidueCalculus

private noncomputable def prodX (σ R : Type*) [Fintype σ] [CommRing R] : MvPowerSeries σ R :=
  ∏ i : σ, X i

private noncomputable def prodXErase (σ R : Type*) [Fintype σ] [DecidableEq σ] [CommRing R]
    (j : σ) : MvPowerSeries σ R :=
  ∏ i ∈ Finset.univ.erase j, X i

private noncomputable def onesFinsupp (σ : Type*) [Fintype σ] : σ →₀ ℕ :=
  ∑ i : σ, single i 1

private lemma prod_X_finset_eq_monomial {σ R : Type*} [CommRing R] (s : Finset σ) :
    (∏ i ∈ s, (X i : MvPowerSeries σ R)) = monomial (∑ i ∈ s, single i 1) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, ih, X_def, monomial_mul_monomial, one_mul, Finset.sum_insert hx]

private lemma prodX_eq_monomial (σ R : Type*) [Fintype σ] [CommRing R] :
    prodX σ R = monomial (onesFinsupp σ) 1 :=
  prod_X_finset_eq_monomial Finset.univ

private lemma prodX_pow_eq_monomial (σ R : Type*) [Fintype σ] [CommRing R] (k : ℕ) :
    prodX σ R ^ k = monomial (k • onesFinsupp σ) 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, prodX_eq_monomial, monomial_mul_monomial, one_mul, succ_nsmul]

private lemma X_mul_prodXErase {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R] (j : σ) :
    X j * prodXErase σ R j = prodX σ R :=
  Finset.mul_prod_erase Finset.univ (fun i ↦ (X i : MvPowerSeries σ R)) (Finset.mem_univ j)

private lemma pderiv_prodX {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R] (j : σ) :
    pderiv j (prodX σ R) = prodXErase σ R j := by
  rw [prodX, pderiv_prod]
  have hterm : ∀ a : σ,
      pderiv j (X a : MvPowerSeries σ R) * ∏ b ∈ Finset.univ.erase a, X b =
      if a = j then prodXErase σ R j else 0 := by
    intro a
    rcases eq_or_ne a j with rfl | haj
    · simp [prodXErase]
    · simp [pderiv_X_of_ne haj, haj]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

private lemma single_le_onesFinsupp {σ : Type*} [Fintype σ] (j : σ) :
    single j 1 ≤ onesFinsupp σ := by
  classical
  rw [onesFinsupp, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  exact le_self_add

private lemma prodXErase_eq_monomial {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (j : σ) :
    prodXErase σ R j = monomial (onesFinsupp σ - single j 1) 1 := by
  rw [prodXErase, prod_X_finset_eq_monomial]
  refine congrArg (fun s ↦ monomial s (1 : R)) ?_
  have h : single j 1 + ∑ x ∈ Finset.univ.erase j, single x 1 = onesFinsupp σ :=
    Finset.add_sum_erase Finset.univ (fun x : σ ↦ single x 1) (Finset.mem_univ j)
  ext a
  have ha : (single j 1 + ∑ x ∈ Finset.univ.erase j, single x 1 : σ →₀ ℕ) a = onesFinsupp σ a :=
    congr_arg (fun f : σ →₀ ℕ ↦ f a) h
  rw [Finsupp.tsub_apply, ← ha, add_apply]
  omega

private lemma prodX_mem_nonZeroDivisors (σ R : Type*) [Fintype σ] [CommRing R] :
    prodX σ R ∈ nonZeroDivisors (MvPowerSeries σ R) :=
  Submonoid.prod_mem (nonZeroDivisors (MvPowerSeries σ R)) fun i _ ↦
    @X_mem_nonZeroDivisors σ R _ i

private lemma algebraMap_loc_injective (σ R : Type*) [Fintype σ] [CommRing R] :
    Function.Injective
      (algebraMap (MvPowerSeries σ R) (Localization.Away (prodX σ R))) :=
  IsLocalization.injective (Localization.Away (prodX σ R))
    (Submonoid.powers_le.mpr (prodX_mem_nonZeroDivisors σ R))

private noncomputable def resNum {σ R : Type*} [Fintype σ] [CommRing R]
    (f : MvPowerSeries σ R) (k : ℕ) : R :=
  if k = 0 then coeff 0 (f * prodX σ R) else coeff ((k - 1) • onesFinsupp σ) f

private lemma resNum_add {σ R : Type*} [Fintype σ] [CommRing R]
    (f g : MvPowerSeries σ R) (k : ℕ) :
    resNum (f + g) k = resNum f k + resNum g k := by
  cases k with
  | zero => simp [resNum, add_mul, map_add]
  | succ k => simp [resNum, map_add]

private lemma resNum_C_mul {σ R : Type*} [Fintype σ] [CommRing R]
    (r : R) (f : MvPowerSeries σ R) (k : ℕ) :
    resNum (C r * f) k = r * resNum f k := by
  cases k with
  | zero => simp [resNum, mul_assoc]
  | succ k => simp [resNum]

private lemma resNum_mul_prodX {σ R : Type*} [Fintype σ] [CommRing R]
    (f : MvPowerSeries σ R) (k : ℕ) :
    resNum (f * prodX σ R) (k + 1) = resNum f k := by
  cases k with
  | zero => simp [resNum]
  | succ k =>
    simp only [resNum, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    rw [prodX_eq_monomial, succ_nsmul, coeff_add_mul_monomial, mul_one]

private lemma resNum_mul_prodX_pow {σ R : Type*} [Fintype σ] [CommRing R]
    (f : MvPowerSeries σ R) (k r : ℕ) :
    resNum (f * prodX σ R ^ r) (k + r) = resNum f k := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, ← mul_assoc, ← add_assoc, resNum_mul_prodX, ih]

private noncomputable def res {σ R : Type*} [Fintype σ] [CommRing R]
    (z : Localization.Away (prodX σ R)) : R :=
  resNum (IsLocalization.Away.sec (prodX σ R) z).1
    (IsLocalization.Away.sec (prodX σ R) z).2

private lemma res_eq_of_mul_pow_eq {σ R : Type*} [Fintype σ] [CommRing R]
    {z : Localization.Away (prodX σ R)} {f : MvPowerSeries σ R} {k : ℕ}
    (h : z * algebraMap (MvPowerSeries σ R) _ (prodX σ R ^ k) =
      algebraMap (MvPowerSeries σ R) _ f) :
    res z = resNum f k := by
  set s := IsLocalization.Away.sec (prodX σ R) z
  have hs : z * algebraMap (MvPowerSeries σ R) _ (prodX σ R ^ s.2) =
      algebraMap (MvPowerSeries σ R) _ s.1 :=
    IsLocalization.Away.sec_spec (prodX σ R) z
  have hinj : s.1 * prodX σ R ^ k = f * prodX σ R ^ s.2 :=
    algebraMap_loc_injective σ R (by rw [map_mul, map_mul, ← hs, ← h]; ring)
  calc
    res z = resNum s.1 s.2 := rfl
    _ = resNum (s.1 * prodX σ R ^ k) (s.2 + k) := (resNum_mul_prodX_pow s.1 s.2 k).symm
    _ = resNum (f * prodX σ R ^ s.2) (k + s.2) := by rw [hinj, add_comm]
    _ = resNum f k := resNum_mul_prodX_pow f k s.2

private lemma res_zero {σ R : Type*} [Fintype σ] [CommRing R] :
    res (0 : Localization.Away (prodX σ R)) = 0 := by
  have h : (0 : Localization.Away (prodX σ R)) *
      algebraMap (MvPowerSeries σ R) _ (prodX σ R ^ 1) =
      algebraMap (MvPowerSeries σ R) _ 0 := by simp
  rw [res_eq_of_mul_pow_eq h]
  simp [resNum]

private lemma res_add {σ R : Type*} [Fintype σ] [CommRing R]
    (u v : Localization.Away (prodX σ R)) :
    res (u + v) = res u + res v := by
  set su := IsLocalization.Away.sec (prodX σ R) u
  set sv := IsLocalization.Away.sec (prodX σ R) v
  have hsu : u * algebraMap (MvPowerSeries σ R) _ (prodX σ R ^ su.2) =
      algebraMap (MvPowerSeries σ R) _ su.1 :=
    IsLocalization.Away.sec_spec (prodX σ R) u
  have hsv : v * algebraMap (MvPowerSeries σ R) _ (prodX σ R ^ sv.2) =
      algebraMap (MvPowerSeries σ R) _ sv.1 :=
    IsLocalization.Away.sec_spec (prodX σ R) v
  have huv : (u + v) * algebraMap (MvPowerSeries σ R) _ (prodX σ R ^ (su.2 + sv.2)) =
      algebraMap (MvPowerSeries σ R) _ (su.1 * prodX σ R ^ sv.2 + sv.1 * prodX σ R ^ su.2) := by
    rw [add_mul, pow_add, map_mul, map_add, map_mul, map_mul, ← hsu, ← hsv]
    ring
  rw [res_eq_of_mul_pow_eq huv, resNum_add, resNum_mul_prodX_pow,
    add_comm su.2 sv.2, resNum_mul_prodX_pow]
  rfl

private lemma res_sub {σ R : Type*} [Fintype σ] [CommRing R]
    (u v : Localization.Away (prodX σ R)) :
    res (u - v) = res u - res v := by
  have h : res ((u - v) + v) = res (u - v) + res v := res_add (u - v) v
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma res_sum {σ ι R : Type*} [Fintype σ] [CommRing R]
    (s : Finset ι) (f : ι → Localization.Away (prodX σ R)) :
    res (∑ i ∈ s, f i) = ∑ i ∈ s, res (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [res_zero]
  | @insert x s hx ih => rw [Finset.sum_insert hx, res_add, ih, Finset.sum_insert hx]

private lemma res_algebraMap_C_mul {σ R : Type*} [Fintype σ] [CommRing R]
    (r : R) (u : Localization.Away (prodX σ R)) :
    res (algebraMap (MvPowerSeries σ R) _ (C r) * u) = r * res u := by
  set su := IsLocalization.Away.sec (prodX σ R) u
  have hsu : u * algebraMap (MvPowerSeries σ R) _ (prodX σ R ^ su.2) =
      algebraMap (MvPowerSeries σ R) _ su.1 :=
    IsLocalization.Away.sec_spec (prodX σ R) u
  have hru : (algebraMap (MvPowerSeries σ R) _ (C r) * u) *
      algebraMap (MvPowerSeries σ R) _ (prodX σ R ^ su.2) =
      algebraMap (MvPowerSeries σ R) _ (C r * su.1) := by
    rw [mul_assoc, hsu, ← map_mul]
  rw [res_eq_of_mul_pow_eq hru, resNum_C_mul]
  rfl

private lemma coeff_eq_res_of_mul_prod_X_pow {σ R : Type*} [Fintype σ] [CommRing R]
    {z : Localization.Away (prodX σ R)} {g : MvPowerSeries σ R} (n : σ →₀ ℕ)
    (hz : z * algebraMap (MvPowerSeries σ R) _ (∏ i : σ, X i ^ (n i + 1)) =
      algebraMap (MvPowerSeries σ R) _ g) :
    coeff n g = res z := by
  let m : σ →₀ ℕ := equivFunOnFinite.symm fun i ↦ n.degree - n i
  have hni_le : ∀ i : σ, n i ≤ n.degree := fun i ↦ by
    by_cases hi : i ∈ n.support
    · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
    · rw [notMem_support_iff.mp hi]; exact Nat.zero_le _
  have hnm : n + m = n.degree • onesFinsupp σ := by
    ext i
    have hones : onesFinsupp σ i = 1 := by simp [onesFinsupp]
    simp [m, hones, Nat.add_sub_of_le (hni_le i)]
  have hprod_X : (∏ i : σ, (X i : MvPowerSeries σ R) ^ (n i + 1)) =
      monomial (n + onesFinsupp σ) 1 := by
    simp_rw [X_pow_eq]
    have hgen : ∀ s : Finset σ,
        (∏ i ∈ s, (monomial (single i (n i + 1)) (1 : R))) =
        monomial (∑ i ∈ s, single i (n i + 1)) 1 := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih =>
        rw [Finset.prod_insert hx, ih, monomial_mul_monomial, one_mul, Finset.sum_insert hx]
    rw [hgen Finset.univ]
    congr 1
    simp_rw [single_add]
    rw [Finset.sum_add_distrib, Finsupp.univ_sum_single]
    rfl
  have hmul_eq : (∏ i : σ, (X i : MvPowerSeries σ R) ^ (n i + 1)) * monomial m 1 =
      prodX σ R ^ (n.degree + 1) := by
    rw [hprod_X, monomial_mul_monomial, one_mul, prodX_pow_eq_monomial]
    congr 1
    rw [succ_nsmul, ← hnm]
    abel_nf
  have hzM : z * algebraMap (MvPowerSeries σ R) _ (prodX σ R ^ (n.degree + 1)) =
      algebraMap (MvPowerSeries σ R) _ (g * monomial m 1) := by
    rw [← hmul_eq, map_mul, ← mul_assoc, hz, ← map_mul]
  rw [res_eq_of_mul_pow_eq hzM]
  simp only [resNum, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel]
  rw [← hnm, coeff_add_mul_monomial, mul_one]

private noncomputable def pderivLoc {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (j : σ) (z : Localization.Away (prodX σ R)) : Localization.Away (prodX σ R) :=
  let s := IsLocalization.Away.sec (prodX σ R) z
  algebraMap (MvPowerSeries σ R) _ (pderiv j s.1 * prodX σ R - s.2 * s.1 * prodXErase σ R j) *
    (IsLocalization.Away.invSelf (prodX σ R)) ^ (s.2 + 1)

private lemma natCast_mul_pow_pred_mul {A : Type*} [CommRing A] (m : ℕ) (x : A) :
    (m : A) * x ^ (m - 1) * x = (m : A) * x ^ m := by
  cases m with
  | zero => simp
  | succ m => simp only [Nat.add_sub_cancel, pow_succ]; ring

private lemma pderiv_mul_prodX_pow {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (j : σ) (f : MvPowerSeries σ R) (k : ℕ) :
    pderiv j (f * prodX σ R ^ k) * prodX σ R =
      pderiv j f * prodX σ R * prodX σ R ^ k +
        k * (f * prodX σ R ^ k) * prodXErase σ R j := by
  rw [pderiv_mul, pderiv_pow, pderiv_prodX]
  calc
    (pderiv j f * prodX σ R ^ k +
        f * (k * prodX σ R ^ (k - 1) * prodXErase σ R j)) * prodX σ R
      = pderiv j f * prodX σ R * prodX σ R ^ k +
        f * ((k * prodX σ R ^ (k - 1) * prodX σ R) * prodXErase σ R j) := by ring
    _ = pderiv j f * prodX σ R * prodX σ R ^ k +
        k * (f * prodX σ R ^ k) * prodXErase σ R j := by
        rw [natCast_mul_pow_pred_mul]; ring

private lemma algebraMap_mul_invSelf_pow_add {σ R : Type*} [Fintype σ] [CommRing R]
    (f : MvPowerSeries σ R) (k r : ℕ) :
    algebraMap (MvPowerSeries σ R) (Localization.Away (prodX σ R)) f *
      IsLocalization.Away.invSelf (prodX σ R) ^ k =
    algebraMap (MvPowerSeries σ R) _ (f * prodX σ R ^ r) *
      IsLocalization.Away.invSelf (prodX σ R) ^ (k + r) := by
  rw [map_mul, map_pow, pow_add]
  calc
    algebraMap (MvPowerSeries σ R) _ f * IsLocalization.Away.invSelf (prodX σ R) ^ k
      = algebraMap (MvPowerSeries σ R) _ f *
          (algebraMap (MvPowerSeries σ R) _ (prodX σ R) *
            IsLocalization.Away.invSelf (prodX σ R)) ^ r *
          IsLocalization.Away.invSelf (prodX σ R) ^ k := by
          rw [IsLocalization.Away.mul_invSelf, one_pow, mul_one]
    _ = _ := by rw [mul_pow]; ring

private lemma pderivLoc_eq_of_mul_pow_eq {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (j : σ) {z : Localization.Away (prodX σ R)} {f : MvPowerSeries σ R} {k : ℕ}
    (h : z * algebraMap (MvPowerSeries σ R) _ (prodX σ R ^ k) =
      algebraMap (MvPowerSeries σ R) _ f) :
    pderivLoc j z =
      algebraMap (MvPowerSeries σ R) _ (pderiv j f * prodX σ R - k * f * prodXErase σ R j) *
        (IsLocalization.Away.invSelf (prodX σ R)) ^ (k + 1) := by
  set s := IsLocalization.Away.sec (prodX σ R) z
  have hs : z * algebraMap (MvPowerSeries σ R) _ (prodX σ R ^ s.2) =
      algebraMap (MvPowerSeries σ R) _ s.1 :=
    IsLocalization.Away.sec_spec (prodX σ R) z
  have hinj : s.1 * prodX σ R ^ k = f * prodX σ R ^ s.2 :=
    algebraMap_loc_injective σ R (by rw [map_mul, map_mul, ← hs, ← h]; ring)
  have hmul_P := congr_arg (· * prodX σ R) (congr_arg (pderiv j) hinj)
  rw [pderiv_mul_prodX_pow, pderiv_mul_prodX_pow] at hmul_P
  have hcross : (pderiv j s.1 * prodX σ R - s.2 * s.1 * prodXErase σ R j) * prodX σ R ^ k =
      (pderiv j f * prodX σ R - k * f * prodXErase σ R j) * prodX σ R ^ s.2 := by
    linear_combination hmul_P - ((k : MvPowerSeries σ R) + s.2) * prodXErase σ R j * hinj
  calc
    pderivLoc j z
      = algebraMap (MvPowerSeries σ R) _
          ((pderiv j s.1 * prodX σ R - s.2 * s.1 * prodXErase σ R j) * prodX σ R ^ k) *
          IsLocalization.Away.invSelf (prodX σ R) ^ (s.2 + 1 + k) :=
          algebraMap_mul_invSelf_pow_add _ (s.2 + 1) k
    _ = algebraMap (MvPowerSeries σ R) _
          ((pderiv j f * prodX σ R - k * f * prodXErase σ R j) * prodX σ R ^ s.2) *
          IsLocalization.Away.invSelf (prodX σ R) ^ (k + 1 + s.2) := by
          rw [hcross, show s.2 + 1 + k = k + 1 + s.2 by omega]
    _ = algebraMap (MvPowerSeries σ R) _ (pderiv j f * prodX σ R - k * f * prodXErase σ R j) *
          IsLocalization.Away.invSelf (prodX σ R) ^ (k + 1) :=
          (algebraMap_mul_invSelf_pow_add _ (k + 1) s.2).symm

private lemma exists_eq_mul_invSelf_pow {σ R : Type*} [Fintype σ] [CommRing R]
    (u : Localization.Away (prodX σ R)) :
    ∃ (f : MvPowerSeries σ R) (k : ℕ),
      u = algebraMap (MvPowerSeries σ R) _ f *
        IsLocalization.Away.invSelf (prodX σ R) ^ k := by
  set s := IsLocalization.Away.sec (prodX σ R) u
  refine ⟨s.1, s.2, ?_⟩
  calc
    u = u * (algebraMap (MvPowerSeries σ R) (Localization.Away (prodX σ R)) (prodX σ R) *
        IsLocalization.Away.invSelf (prodX σ R)) ^ s.2 := by
        rw [IsLocalization.Away.mul_invSelf, one_pow, mul_one]
    _ = (u * algebraMap (MvPowerSeries σ R) _ (prodX σ R ^ s.2)) *
        IsLocalization.Away.invSelf (prodX σ R) ^ s.2 := by
        rw [mul_pow, map_pow]; ring
    _ = algebraMap (MvPowerSeries σ R) _ s.1 *
        IsLocalization.Away.invSelf (prodX σ R) ^ s.2 := by
        rw [IsLocalization.Away.sec_spec]

private lemma pderivLoc_mul_invSelf_pow {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (j : σ) (f : MvPowerSeries σ R) (k : ℕ) :
    pderivLoc j (algebraMap (MvPowerSeries σ R) (Localization.Away (prodX σ R)) f *
      IsLocalization.Away.invSelf (prodX σ R) ^ k) =
      algebraMap (MvPowerSeries σ R) _ (pderiv j f * prodX σ R - k * f * prodXErase σ R j) *
        IsLocalization.Away.invSelf (prodX σ R) ^ (k + 1) := by
  refine pderivLoc_eq_of_mul_pow_eq j ?_
  rw [mul_assoc, map_pow, ← mul_pow, mul_comm (IsLocalization.Away.invSelf (prodX σ R)),
    IsLocalization.Away.mul_invSelf, one_pow, mul_one]

private lemma pderivLoc_algebraMap {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (j : σ) (f : MvPowerSeries σ R) :
    pderivLoc j (algebraMap (MvPowerSeries σ R) (Localization.Away (prodX σ R)) f) =
      algebraMap (MvPowerSeries σ R) _ (pderiv j f) := by
  have h := pderivLoc_mul_invSelf_pow j f 0
  simp only [pow_zero, mul_one, zero_add, pow_one, Nat.cast_zero, zero_mul, sub_zero] at h
  rw [h, map_mul, mul_assoc, IsLocalization.Away.mul_invSelf, mul_one]

private lemma pderivLoc_mul {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (j : σ) (u v : Localization.Away (prodX σ R)) :
    pderivLoc j (u * v) = u * pderivLoc j v + v * pderivLoc j u := by
  obtain ⟨f₁, k₁, rfl⟩ := exists_eq_mul_invSelf_pow u
  obtain ⟨f₂, k₂, rfl⟩ := exists_eq_mul_invSelf_pow v
  have huv : (algebraMap (MvPowerSeries σ R) (Localization.Away (prodX σ R)) f₁ *
        IsLocalization.Away.invSelf (prodX σ R) ^ k₁) *
      (algebraMap (MvPowerSeries σ R) (Localization.Away (prodX σ R)) f₂ *
        IsLocalization.Away.invSelf (prodX σ R) ^ k₂) =
      algebraMap (MvPowerSeries σ R) _ (f₁ * f₂) *
        IsLocalization.Away.invSelf (prodX σ R) ^ (k₁ + k₂) := by
    rw [map_mul, pow_add]; ring
  rw [huv, pderivLoc_mul_invSelf_pow, pderivLoc_mul_invSelf_pow, pderivLoc_mul_invSelf_pow]
  have hnum : pderiv j (f₁ * f₂) * prodX σ R -
      ((k₁ + k₂ : ℕ) : MvPowerSeries σ R) * (f₁ * f₂) * prodXErase σ R j =
      f₁ * (pderiv j f₂ * prodX σ R - k₂ * f₂ * prodXErase σ R j) +
      f₂ * (pderiv j f₁ * prodX σ R - k₁ * f₁ * prodXErase σ R j) := by
    rw [pderiv_mul, Nat.cast_add]; ring
  rw [hnum, map_add, map_mul, map_mul, add_mul]
  ring

private lemma pderivLoc_prod {σ ι R : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq ι]
    [CommRing R] (j : σ) (s : Finset ι) (f : ι → Localization.Away (prodX σ R)) :
    pderivLoc j (∏ a ∈ s, f a) = ∑ a ∈ s, pderivLoc j (f a) * ∏ b ∈ s.erase a, f b := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, ← map_one (algebraMap (MvPowerSeries σ R) _),
      pderivLoc_algebraMap, pderiv_one, map_zero]
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, pderivLoc_mul, add_comm, ih, Finset.sum_insert hx,
      Finset.erase_insert hx, Finset.mul_sum]
    congr 1
    · exact mul_comm _ _
    · refine Finset.sum_congr (M := Localization.Away (prodX σ R)) rfl fun y hy ↦ ?_
      have hyx : y ≠ x := ne_of_mem_of_not_mem hy hx
      rw [Finset.erase_insert_of_ne hyx.symm, Finset.prod_insert (f := f) (by simp [hx])]
      ring

private lemma pderivLoc_pow {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (j : σ) (u : Localization.Away (prodX σ R)) (m : ℕ) :
    pderivLoc j (u ^ m) = (m : Localization.Away (prodX σ R)) * u ^ (m - 1) * pderivLoc j u := by
  induction m with
  | zero =>
    rw [pow_zero, ← map_one (algebraMap (MvPowerSeries σ R) _), pderivLoc_algebraMap, pderiv_one,
      map_zero]
    simp
  | succ m ih =>
    rw [pow_succ, pderivLoc_mul, ih, Nat.add_sub_cancel]
    cases m
    · simp
    · simp [pow_succ]; ring

private lemma pderivLoc_inv_of_mul_eq_one {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (j : σ) {u v : Localization.Away (prodX σ R)} (h : u * v = 1) :
    pderivLoc j v = -v ^ 2 * pderivLoc j u := by
  have h1 : pderivLoc j (u * v) = 0 := by
    rw [h, ← map_one (algebraMap (MvPowerSeries σ R) _), pderivLoc_algebraMap, pderiv_one,
      map_zero]
  rw [pderivLoc_mul] at h1
  calc
    pderivLoc j v = v * (u * pderivLoc j v) := by rw [← mul_assoc, mul_comm v u, h, one_mul]
    _ = v * (-(v * pderivLoc j u)) := by rw [eq_neg_of_add_eq_zero_left h1]
    _ = -v ^ 2 * pderivLoc j u := by ring

private lemma res_pderivLoc {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (j : σ) (z : Localization.Away (prodX σ R)) :
    res (pderivLoc j z) = 0 := by
  obtain ⟨f, k, rfl⟩ := exists_eq_mul_invSelf_pow z
  have hp : (pderivLoc j (algebraMap (MvPowerSeries σ R) (Localization.Away (prodX σ R)) f *
      IsLocalization.Away.invSelf (prodX σ R) ^ k)) *
      algebraMap (MvPowerSeries σ R) _ (prodX σ R ^ (k + 1)) =
      algebraMap (MvPowerSeries σ R) _ (pderiv j f * prodX σ R - k * f * prodXErase σ R j) := by
    rw [pderivLoc_mul_invSelf_pow, mul_assoc, map_pow, ← mul_pow,
      mul_comm (IsLocalization.Away.invSelf (prodX σ R)), IsLocalization.Away.mul_invSelf,
      one_pow, mul_one]
  rw [res_eq_of_mul_pow_eq hp]
  simp only [resNum, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel, map_sub]
  cases k with
  | zero =>
    rw [zero_smul, Nat.cast_zero, zero_mul, zero_mul, map_zero, sub_zero,
      ← X_mul_prodXErase j, ← mul_assoc, mul_comm (pderiv j f) (X j), mul_assoc, coeff_zero_X_mul]
  | succ k =>
    have h1 : coeff ((k + 1) • onesFinsupp σ) (pderiv j f * prodX σ R) =
        coeff (k • onesFinsupp σ + single j 1) f * (k + 1 : R) := by
      rw [succ_nsmul, prodX_eq_monomial, coeff_add_mul_monomial, mul_one, coeff_pderiv]
      have hones : onesFinsupp σ j = 1 := by simp [onesFinsupp]
      simp [hones]
    have h2 : coeff ((k + 1) • onesFinsupp σ) (((k + 1 : ℕ) : MvPowerSeries σ R) * f *
        prodXErase σ R j) =
        (k + 1 : R) * coeff (k • onesFinsupp σ + single j 1) f := by
      rw [Nat.cast_add, Nat.cast_one, ← map_one C, ← map_natCast C, ← map_add,
        mul_assoc, coeff_C_mul]
      congr 1
      have hexp : (k + 1) • onesFinsupp σ =
          (k • onesFinsupp σ + single j 1) + (onesFinsupp σ - single j 1) := by
        rw [succ_nsmul, add_assoc, add_tsub_cancel_of_le (single_le_onesFinsupp j)]
      rw [hexp, prodXErase_eq_monomial, coeff_add_mul_monomial, mul_one]
    rw [h1, h2]
    ring

end ResidueCalculus

/-! ### Good's multivariate Lagrange inversion theorem -/

section LagrangeInversionTheorem

private lemma goodJacobian_mul_lagrangeParam_pderiv {σ R : Type*} [DecidableEq σ]
    [CommRing R] (Φ : σ → MvPowerSeries σ R) (hΦ : ∀ i, IsUnit (constantCoeff (Φ i)))
    (i j : σ) :
    pderiv j (X i * (↑((isUnit_iff_constantCoeff.2 (hΦ i)).unit⁻¹) : MvPowerSeries σ R)) =
      (↑((isUnit_iff_constantCoeff.2 (hΦ i)).unit⁻¹) : MvPowerSeries σ R) *
        goodJacobian Φ hΦ i j := by
  let U : (MvPowerSeries σ R)ˣ := (isUnit_iff_constantCoeff.2 (hΦ i)).unit
  have hU : (U : MvPowerSeries σ R) = Φ i :=
    IsUnit.unit_spec (isUnit_iff_constantCoeff.2 (hΦ i))
  have hinv : pderiv j (↑U⁻¹ : MvPowerSeries σ R) =
      -(↑U⁻¹ : MvPowerSeries σ R) ^ 2 * pderiv j (Φ i) := by
    rw [pderiv_inv, hU]
  rw [pderiv_mul, goodJacobian_apply]
  change pderiv j (X i) * (↑U⁻¹ : MvPowerSeries σ R) +
      X i * pderiv j (↑U⁻¹ : MvPowerSeries σ R) =
    (↑U⁻¹ : MvPowerSeries σ R) * ((if i = j then 1 else 0) -
      X i * (↑U⁻¹ : MvPowerSeries σ R) * pderiv j (Φ i))
  rw [hinv]
  rcases eq_or_ne i j with rfl | hij
  · simp [pderiv_X_self]; ring
  · simp [hij]; ring

private lemma det_wJacobian_mul_det_goodJacobian_subst {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommRing R] (Φ : σ → MvPowerSeries σ R) (hΦ : ∀ i, IsUnit (constantCoeff (Φ i))) :
    let w := multivariateLagrange Φ
    let W : Matrix σ σ (MvPowerSeries σ R) := Matrix.of fun a b ↦ pderiv b (w a)
    let Jw : Matrix σ σ (MvPowerSeries σ R) :=
      Matrix.of fun a b ↦ (goodJacobian Φ hΦ a b).subst w
    Jw.det * W.det = ∏ i : σ, (Φ i).subst w := by
  intro w W Jw
  have hw_subst : HasSubst w := hasSubst_multivariateLagrange Φ
  have hw_eq : ∀ i : σ, w i = X i * (Φ i).subst w := multivariateLagrange_eq_X_mul_subst Φ
  let ΦInv : σ → MvPowerSeries σ R :=
    fun i ↦ ↑((isUnit_iff_constantCoeff.2 (hΦ i)).unit⁻¹)
  have hΦ_mul : ∀ i : σ, Φ i * ΦInv i = 1 := fun i ↦
    (isUnit_iff_constantCoeff.2 (hΦ i)).mul_val_inv
  have hparam : ∀ i : σ, (X i * ΦInv i).subst w = X i := by
    intro i
    rw [subst_mul hw_subst, subst_X hw_subst, hw_eq i,
      mul_assoc, ← subst_mul hw_subst, hΦ_mul i, ← map_one C, subst_C, map_one, mul_one]
  let M : Matrix σ σ (MvPowerSeries σ R) :=
    Matrix.of fun i j ↦ (pderiv j (X i * ΦInv i)).subst w
  have hMW : M * W = 1 := by
    refine Matrix.ext fun i k ↦ ?_
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [M, W, Matrix.of_apply]
    have hp := congr_arg (pderiv k) (hparam i)
    rw [pderiv_subst_of_constantCoeff_zero (constantCoeff_multivariateLagrange Φ)] at hp
    rw [hp]
    rcases eq_or_ne i k with rfl | hik
    · simp [pderiv_X_self]
    · simp [hik]
  have hM_fac : M = Matrix.diagonal (fun i ↦ (ΦInv i).subst w) * Jw := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [M, Jw, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.of_apply]
    rw [goodJacobian_mul_lagrangeParam_pderiv Φ hΦ i j, subst_mul hw_subst]
  have hdet_MW : M.det * W.det = 1 := by rw [← Matrix.det_mul, hMW, Matrix.det_one]
  have hdet_M : M.det = (∏ i : σ, (ΦInv i).subst w) * Jw.det := by
    rw [hM_fac, Matrix.det_mul, Matrix.det_diagonal]
  have hdet_prod : (∏ i : σ, (ΦInv i).subst w) * (Jw.det * W.det) = 1 := by
    rw [← mul_assoc, ← hdet_M, hdet_MW]
  calc
    Jw.det * W.det = 1 * (Jw.det * W.det) := (one_mul _).symm
    _ = (∏ i : σ, (Φ i).subst w * (ΦInv i).subst w) * (Jw.det * W.det) := by
      congr 1
      refine (Finset.prod_eq_one fun i _ ↦ ?_).symm
      rw [← subst_mul hw_subst, hΦ_mul i, ← map_one C, subst_C]
    _ = (∏ i : σ, (Φ i).subst w) * ((∏ i : σ, (ΦInv i).subst w) * (Jw.det * W.det)) := by
      rw [Finset.prod_mul_distrib]; ring
    _ = ∏ i : σ, (Φ i).subst w := by rw [hdet_prod, mul_one]

private lemma ibp_lagrange {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (w : σ → MvPowerSeries σ R) (hw0 : ∀ i, constantCoeff (w i) = 0)
    (wInv : σ → Localization.Away (prodX σ R))
    (hw_mul_wInv : ∀ i, algebraMap (MvPowerSeries σ R) _ (w i) * wInv i = 1)
    (G : MvPowerSeries σ R) (m : σ →₀ ℕ) (i : σ) :
    let ι := algebraMap (MvPowerSeries σ R) (Localization.Away (prodX σ R))
    let W : Matrix σ σ (MvPowerSeries σ R) := Matrix.of fun a b ↦ pderiv b (w a)
    let invProd : (σ →₀ ℕ) → Localization.Away (prodX σ R) :=
      fun n ↦ ∏ a : σ, wInv a ^ (n a + 1)
    (m i + 1 : R) * res (ι (G.subst w) * ι W.det * invProd (m + single i 1)) =
      res (ι ((pderiv i G).subst w) * ι W.det * invProd m) := by
  intro ι W invProd
  have hinvProd_add : invProd (m + single i 1) = wInv i * invProd m := by
    dsimp only [invProd]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun a ↦ wInv a ^ (m a + 1)) (Finset.mem_univ i),
      add_apply, single_eq_same, pow_succ']
    have herase :
        (∏ a ∈ Finset.univ.erase i, wInv a ^ ((m + (single i 1 : σ →₀ ℕ)) a + 1)) =
        ∏ a ∈ Finset.univ.erase i, wInv a ^ (m a + 1) := by
      refine Finset.prod_congr rfl fun a ha ↦ ?_
      rw [add_apply, single_eq_of_ne (Finset.ne_of_mem_erase ha), add_zero]
    rw [herase]; ring
  have hres0 : res (∑ k : σ, pderivLoc k (ι (G.subst w) * ι (W.adjugate k i) * invProd m)) =
      0 := by
    rw [res_sum]
    exact Finset.sum_eq_zero fun k _ ↦ res_pderivLoc k _
  have hadj_contraction : ∀ s : σ,
      (∑ k : σ, ι (W s k) * ι (W.adjugate k i)) = if s = i then ι W.det else 0 := by
    intro s
    have hmul : (∑ k : σ, W s k * W.adjugate k i) = if s = i then W.det else 0 := by
      have hma : (W * W.adjugate) s i = ∑ k : σ, W s k * W.adjugate k i := Matrix.mul_apply
      rw [Matrix.mul_adjugate W, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hma
      rw [← hma]
      split_ifs <;> simp
    calc
      (∑ k : σ, ι (W s k) * ι (W.adjugate k i))
        = ι (∑ k : σ, W s k * W.adjugate k i) := by rw [map_sum]; simp only [map_mul]
      _ = ι (if s = i then W.det else 0) := by rw [hmul]
      _ = if s = i then ι W.det else 0 := by split_ifs <;> simp
  have hexp : (∑ k : σ, pderivLoc k (ι (G.subst w) * ι (W.adjugate k i) * invProd m)) =
      ι ((pderiv i G).subst w) * ι W.det * invProd m -
      ι (C (m i + 1 : R)) * (ι (G.subst w) * ι W.det * invProd (m + single i 1)) := by
    have hterm : ∀ k : σ,
        pderivLoc k (ι (G.subst w) * ι (W.adjugate k i) * invProd m) =
        pderivLoc k (ι (G.subst w)) * ι (W.adjugate k i) * invProd m +
        ι (G.subst w) * pderivLoc k (ι (W.adjugate k i)) * invProd m +
        ι (G.subst w) * ι (W.adjugate k i) * pderivLoc k (invProd m) := fun k ↦ by
      rw [pderivLoc_mul, pderivLoc_mul]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have hsumA : (∑ k : σ, pderivLoc k (ι (G.subst w)) * ι (W.adjugate k i) * invProd m) =
        ι ((pderiv i G).subst w) * ι W.det * invProd m := by
      have hp : ∀ k : σ, pderivLoc k (ι (G.subst w)) =
          ∑ s : σ, ι ((pderiv s G).subst w) * ι (W s k) := fun k ↦ by
        rw [pderivLoc_algebraMap, pderiv_subst_of_constantCoeff_zero hw0, map_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by rw [map_mul]; rfl
      simp_rw [hp, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hcol : ∀ s : σ,
          (∑ k : σ, ι ((pderiv s G).subst w) * ι (W s k) * ι (W.adjugate k i) * invProd m) =
          if s = i then ι ((pderiv i G).subst w) * ι W.det * invProd m else 0 := by
        intro s
        have hfac : (∑ k : σ, ι ((pderiv s G).subst w) * ι (W s k) *
            ι (W.adjugate k i) * invProd m) =
            ι ((pderiv s G).subst w) * invProd m * (∑ k : σ, ι (W s k) * ι (W.adjugate k i)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hfac, hadj_contraction s]
        rcases eq_or_ne s i with rfl | hsi
        · simp; ring
        · simp [hsi]
      simp_rw [hcol]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    have hsumB : (∑ k : σ, ι (G.subst w) * pderivLoc k (ι (W.adjugate k i)) * invProd m) = 0 := by
      have hfac : (∑ k : σ, ι (G.subst w) * pderivLoc k (ι (W.adjugate k i)) * invProd m) =
          ι (G.subst w) * invProd m * ι (∑ k : σ, pderiv k (W.adjugate k i)) := by
        rw [map_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [pderivLoc_algebraMap]; ring
      rw [hfac, sum_pderiv_adjugate_pderiv w i, map_zero, mul_zero]
    have hsumC : (∑ k : σ, ι (G.subst w) * ι (W.adjugate k i) * pderivLoc k (invProd m)) =
        - (ι (C (m i + 1 : R)) * (ι (G.subst w) * ι W.det * invProd (m + single i 1))) := by
      have hp_inv : ∀ k : σ, pderivLoc k (invProd m) =
          - ∑ s : σ, ((m s + 1 : ℕ) : Localization.Away (prodX σ R)) *
            wInv s * invProd m * ι (W s k) := by
        intro k
        dsimp only [invProd]
        rw [pderivLoc_prod, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [pderivLoc_pow, pderivLoc_inv_of_mul_eq_one k (hw_mul_wInv s),
          pderivLoc_algebraMap, Nat.add_sub_cancel]
        have hWsk : pderiv k (w s) = W s k := rfl
        rw [hWsk, ← Finset.mul_prod_erase Finset.univ (fun a ↦ wInv a ^ (m a + 1))
          (Finset.mem_univ s), pow_succ']
        ring
      simp_rw [hp_inv, mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      congr 1
      have hcol : ∀ s : σ,
          (∑ k : σ, ι (G.subst w) * ι (W.adjugate k i) *
            (((m s + 1 : ℕ) : Localization.Away (prodX σ R)) *
              wInv s * invProd m * ι (W s k))) =
          if s = i then
            ι (C (m i + 1 : R)) * (ι (G.subst w) * ι W.det * invProd (m + single i 1))
          else 0 := by
        intro s
        have hfac : (∑ k : σ, ι (G.subst w) * ι (W.adjugate k i) *
            (((m s + 1 : ℕ) : Localization.Away (prodX σ R)) *
              wInv s * invProd m * ι (W s k))) =
            ((m s + 1 : ℕ) : Localization.Away (prodX σ R)) *
              ι (G.subst w) * (wInv s * invProd m) *
              (∑ k : σ, ι (W s k) * ι (W.adjugate k i)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hfac, hadj_contraction s]
        rcases eq_or_ne s i with rfl | hsi
        · simp only [↓reduceIte, hinvProd_add]
          have hcast : ((m s + 1 : ℕ) : Localization.Away (prodX σ R)) =
              ι (C (m s + 1 : R)) := by simp
          rw [hcast]; ring
        · simp [hsi]
      simp_rw [hcol]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [hsumA, hsumB, add_zero, hsumC, ← sub_eq_add_neg]
  rw [hexp, res_sub, res_algebraMap_C_mul] at hres0
  exact (sub_eq_zero.mp hres0).symm

/-- **Good's Multivariate Lagrange Inversion Theorem (General Substitution Form).**
Over any commutative $\mathbb{Q}$-algebra $R$, if $\Phi = (\Phi_i)_{i \in \sigma}$ has unit
constant coefficients and $w = \mathrm{multivariateLagrange}\ \Phi$ is the unique implicit solution
to $w_i = X_i \Phi_i(w)$ with $w_i(0) = 0$, then for every $F \in R\llbracket X \rrbracket$ and
multi-index $n \in \mathbb{N}^\sigma$,
$$[X^n] F(w(X)) =
  [X^n]\!\left(F(X) \, \det J_\Phi(X) \prod_{i \in \sigma} \Phi_i(X)^{n_i}\right).$$ -/
theorem coeff_subst_multivariateLagrange {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    [Algebra ℚ R] (Φ : σ → MvPowerSeries σ R) (hΦ : ∀ i, IsUnit (constantCoeff (Φ i)))
    (F : MvPowerSeries σ R) (n : σ →₀ ℕ) :
    coeff n (F.subst (multivariateLagrange Φ)) =
      coeff n (F * (goodJacobian Φ hΦ).det * ∏ i : σ, Φ i ^ n i) := by
  let A := MvPowerSeries σ R
  let L := Localization.Away (prodX σ R)
  let ι : A →+* L := algebraMap A L
  let w : σ → A := multivariateLagrange Φ
  have hw0 : ∀ i, constantCoeff (w i) = 0 := constantCoeff_multivariateLagrange Φ
  have hw_subst : HasSubst w := hasSubst_multivariateLagrange Φ
  have hw_eq : ∀ i, w i = X i * (Φ i).subst w := multivariateLagrange_eq_X_mul_subst Φ
  let W : Matrix σ σ A := Matrix.of fun a b ↦ pderiv b (w a)
  let Jw : Matrix σ σ A := Matrix.of fun a b ↦ (goodJacobian Φ hΦ a b).subst w
  have hdet_rel : Jw.det * W.det = ∏ i : σ, (Φ i).subst w :=
    det_wJacobian_mul_det_goodJacobian_subst Φ hΦ
  have hJw_det_subst : Jw.det = (goodJacobian Φ hΦ).det.subst w := by
    let f : A →+* A := (substAlgHom hw_subst).toRingHom
    have hf : ∀ x : A, f x = x.subst w := fun x ↦ substAlgHom_apply hw_subst x
    have hmap : Jw = f.mapMatrix (goodJacobian Φ hΦ) := by
      refine Matrix.ext fun i j ↦ ?_
      dsimp only [Jw]
      rw [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, hf]
    rw [hmap, ← RingHom.map_det f (goodJacobian Φ hΦ), hf]
  have hcc_J : constantCoeff (goodJacobian Φ hΦ).det = 1 := by
    have hmap : constantCoeff.mapMatrix (goodJacobian Φ hΦ) = (1 : Matrix σ σ R) := by
      refine Matrix.ext fun i j ↦ ?_
      simp [RingHom.mapMatrix_apply, Matrix.one_apply]
    rw [RingHom.map_det, hmap, Matrix.det_one]
  have hcc_Jw : constantCoeff Jw.det = 1 := by
    rw [hJw_det_subst, constantCoeff_subst_eq_of_zero hw0, hcc_J]
  have hJw_unit : IsUnit Jw.det := isUnit_iff_constantCoeff.2 (hcc_Jw ▸ isUnit_one)
  let E : A := ↑(hJw_unit.unit⁻¹)
  have hJw_E : Jw.det * E = 1 := hJw_unit.mul_val_inv
  have hcc_E : constantCoeff E = 1 := by
    have h1 : constantCoeff Jw.det * constantCoeff E = 1 := by
      rw [← map_mul, hJw_E, map_one]
    rwa [hcc_Jw, one_mul] at h1
  have hdetW_eq : W.det = E * ∏ i : σ, (Φ i).subst w := by
    calc
      W.det = (E * Jw.det) * W.det := by rw [mul_comm E Jw.det, hJw_E, one_mul]
      _ = E * (Jw.det * W.det) := mul_assoc _ _ _
      _ = E * ∏ i : σ, (Φ i).subst w := by rw [hdet_rel]
  have hw_unit : ∀ i : σ, IsUnit (ι (w i)) := by
    intro i
    have hXi : IsUnit (ι (X i)) :=
      IsLocalization.Away.isUnit_of_dvd (prodX σ R) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    have hΦi : IsUnit (ι ((Φ i).subst w)) := by
      refine IsUnit.map ι (isUnit_iff_constantCoeff.2 ?_)
      rw [constantCoeff_subst_eq_of_zero hw0]
      exact hΦ i
    rw [hw_eq i, map_mul]
    exact hXi.mul hΦi
  let wInv : σ → L := fun i ↦ ↑((hw_unit i).unit⁻¹)
  have hw_mul_wInv : ∀ i : σ, ι (w i) * wInv i = 1 := fun i ↦ (hw_unit i).mul_val_inv
  have hprod_w : (∏ a : σ, ι (X a) * ι ((Φ a).subst w) * wInv a) = 1 :=
    Finset.prod_eq_one fun a _ ↦ by rw [← map_mul, ← hw_eq a, hw_mul_wInv a]
  let invProd : (σ →₀ ℕ) → L := fun m ↦ ∏ a : σ, wInv a ^ (m a + 1)
  let Λ : A → (σ →₀ ℕ) → R := fun G m ↦ res (ι (G.subst w) * ι W.det * invProd m)
  have hbase : ∀ G : A, Λ G 0 = coeff 0 G := by
    intro G
    have h1 : (ι (G.subst w) * ι W.det * invProd 0) * ι (prodX σ R ^ 1) =
        ι (G.subst w * E) := by
      have hinv0 : invProd 0 = ∏ a : σ, wInv a := by simp [invProd]
      dsimp only [prodX]
      rw [hinv0, pow_one, hdetW_eq, map_mul, map_mul, map_prod, map_prod]
      calc
        ι (G.subst w) * (ι E * ∏ a : σ, ι ((Φ a).subst w)) *
            (∏ a : σ, wInv a) * (∏ a : σ, ι (X a))
          = ι (G.subst w) * ι E *
              ((∏ a : σ, ι (X a)) * (∏ a : σ, ι ((Φ a).subst w)) * (∏ a : σ, wInv a)) := by
            ring
        _ = ι (G.subst w) * ι E * ∏ a : σ, (ι (X a) * ι ((Φ a).subst w) * wInv a) := by
            rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        _ = ι (G.subst w) * ι E := by rw [hprod_w, mul_one]
    dsimp only [Λ]
    rw [res_eq_of_mul_pow_eq h1]
    simp only [resNum, one_ne_zero, ↓reduceIte, Nat.sub_self, zero_smul,
      coeff_zero_eq_constantCoeff_apply, map_mul]
    rw [constantCoeff_subst_eq_of_zero hw0, hcc_E, mul_one]
  have hmain : ∀ (d : ℕ) (m : σ →₀ ℕ) (G : A), m.degree = d → Λ G m = coeff m G := by
    intro d
    induction d with
    | zero =>
      intro m G hm
      have hm0 : m = 0 := Finsupp.ext fun i ↦ by
        have hi : m i ≤ m.degree := by
          by_cases his : i ∈ m.support
          · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) his
          · rw [notMem_support_iff.mp his]; exact Nat.zero_le _
        have hzero : m.degree = 0 := hm
        have hi0 : m i = 0 := Nat.eq_zero_of_le_zero (hi.trans hzero.le)
        simp [hi0]
      subst hm0
      exact hbase G
    | succ d ih =>
      intro m G hm
      have hm_ne : m ≠ 0 := by rintro rfl; simp at hm
      obtain ⟨i, hi⟩ := ne_iff.mp hm_ne
      have hle : single i 1 ≤ m := fun s ↦ by
        rcases eq_or_ne s i with rfl | hsi
        · rw [single_eq_same]; exact Nat.one_le_iff_ne_zero.mpr hi
        · simp [hsi]
      set m' := m - single i 1
      have hm' : m' + single i 1 = m := tsub_add_cancel_of_le hle
      have hm'_deg : m'.degree = d := by
        have hdeg : m'.degree + 1 = m.degree := by
          conv_rhs => rw [← hm', map_add, degree_single]
        omega
      have hibp_m := ibp_lagrange w hw0 wInv hw_mul_wInv G m' i
      change (m' i + 1 : R) * Λ G (m' + single i 1) = Λ (pderiv i G) m' at hibp_m
      rw [hm'] at hibp_m
      have ih_m' := ih m' (pderiv i G) hm'_deg
      rw [coeff_pderiv, hm'] at ih_m'
      have heq : (m' i + 1 : R) * Λ G m = (m' i + 1 : R) * coeff m G := by
        rw [hibp_m, ih_m', mul_comm]
      have hunit : IsUnit (m' i + 1 : R) := by
        have hq : ((m' i + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        have hmap : algebraMap ℚ R ((m' i + 1 : ℕ) : ℚ) = (m' i + 1 : R) := by simp
        rw [← hmap]
        exact IsUnit.map (algebraMap ℚ R) (Ne.isUnit hq)
      exact hunit.mul_left_cancel heq
  let G : A := F * (goodJacobian Φ hΦ).det * ∏ i : σ, Φ i ^ n i
  have hG_subst : G.subst w = F.subst w * Jw.det * ∏ i : σ, (Φ i).subst w ^ n i := by
    dsimp only [G]
    rw [subst_mul hw_subst, subst_mul hw_subst, ← hJw_det_subst]
    congr 1
    rw [← substAlgHom_apply hw_subst, map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [substAlgHom_apply, subst_pow hw_subst]
  have hz_eq : (ι (G.subst w) * ι W.det * invProd n) *
      ι (∏ i : σ, X i ^ (n i + 1)) = ι (F.subst w) := by
    rw [hG_subst, hdetW_eq]
    have hprod_subst : (∏ i : σ, (Φ i).subst w ^ n i) * (∏ i : σ, (Φ i).subst w) =
        ∏ i : σ, (Φ i).subst w ^ (n i + 1) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ (pow_succ _ _).symm
    calc
      ι (F.subst w * Jw.det * ∏ i : σ, (Φ i).subst w ^ n i) *
          ι (E * ∏ i : σ, (Φ i).subst w) * invProd n * ι (∏ i : σ, X i ^ (n i + 1))
        = ι (F.subst w) * ι (Jw.det * E) *
            (ι ((∏ i : σ, (Φ i).subst w ^ n i) * (∏ i : σ, (Φ i).subst w)) *
              invProd n * ι (∏ i : σ, X i ^ (n i + 1))) := by
          simp only [map_mul]; ring
      _ = ι (F.subst w) * 1 *
            ∏ i : σ, (ι (X i) * ι ((Φ i).subst w) * wInv i) ^ (n i + 1) := by
          rw [hJw_E, map_one, hprod_subst]
          simp only [invProd, map_prod, map_pow, ← Finset.prod_mul_distrib]
          congr 1
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [mul_pow, mul_pow]; ring
      _ = ι (F.subst w) := by
          have hpow1 : (∏ i : σ, (ι (X i) * ι ((Φ i).subst w) * wInv i) ^ (n i + 1)) = 1 :=
            Finset.prod_eq_one fun i _ ↦ by
              rw [← map_mul, ← hw_eq i, hw_mul_wInv i, one_pow]
          rw [hpow1, mul_one, mul_one]
  rw [coeff_eq_res_of_mul_prod_X_pow n hz_eq]
  exact hmain n.degree n G rfl

/-- **Good's Multivariate Lagrange Inversion Theorem (Coordinate Series Form).**
Over any commutative $\mathbb{Q}$-algebra $R$, if $\Phi = (\Phi_i)_{i \in \sigma}$ has unit
constant coefficients and $w = \mathrm{multivariateLagrange}\ \Phi$ satisfies $w_i = X_i \Phi_i(w)$
with $w_i(0) = 0$, then for every $i \in \sigma$ and $n \in \mathbb{N}^\sigma$,
$$[X^n] w_i(X) = [X^n]\!\left(X_i \, \det J_\Phi(X)
  \prod_{j \in \sigma} \Phi_j(X)^{n_j}\right).$$ -/
theorem coeff_multivariateLagrange {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    [Algebra ℚ R] (Φ : σ → MvPowerSeries σ R) (hΦ : ∀ i, IsUnit (constantCoeff (Φ i)))
    (i : σ) (n : σ →₀ ℕ) :
    coeff n (multivariateLagrange Φ i) =
      coeff n (X i * (goodJacobian Φ hΦ).det * ∏ j : σ, Φ j ^ n j) := by
  have h := coeff_subst_multivariateLagrange Φ hΦ (X i) n
  rwa [subst_X (hasSubst_multivariateLagrange Φ) i] at h

end LagrangeInversionTheorem

/-! ### Concrete univariate and bivariate tree witnesses -/

section Witnesses

private lemma coeff_one_add_X_pow {σ R : Type*} [CommRing R] (i : σ) (m k : ℕ) :
    coeff (k • single i 1) ((1 + X i : MvPowerSeries σ R) ^ m) = (m.choose k : R) := by
  rw [add_comm, add_pow]
  simp only [one_pow, mul_one, map_sum, X_pow_eq]
  classical
  have hterm : ∀ x ∈ Finset.range (m + 1),
      coeff (k • single i 1)
        (monomial (single i x) (1 : R) * (m.choose x : MvPowerSeries σ R)) =
      if x = k then (m.choose k : R) else 0 := by
    intro x _
    have hcs : coeff (k • single i 1)
        (monomial (single i x) (1 : R) * (m.choose x : MvPowerSeries σ R)) =
        coeff (k • single i 1) (monomial (single i x) (1 : R)) * (m.choose x : R) := by
      rw [← map_natCast C, coeff_mul_C]
    rw [hcs, Finsupp.smul_single, smul_eq_mul, mul_one, coeff_monomial]
    by_cases hxk : x = k
    · subst hxk; simp
    · have hne : single i x ≠ single i k := fun heq ↦
        hxk (by simpa using congr_arg (fun f : σ →₀ ℕ ↦ f i) heq)
      simp [hxk, hne.symm]
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hk
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (not_lt.mp hk), Nat.cast_zero]

/-- **Univariate Catalan witness ($m = 1$).**
For $\Phi_0(X_0) = (1 + X_0)^2$ over $\mathbb{Q}$, the implicit equation $w_0 = X_0 (1 + w_0)^2$
has $[X_0^{k+1}] w_0 = C_{k+1} = \frac{1}{k+2}\binom{2k+2}{k+1}$ for every $k \in \mathbb{N}$, and
in particular $[X_0^3] w_0 = 5$. -/
theorem coeff_multivariateLagrange_finOne_catalan (k : ℕ) :
    let Φ : Fin 1 → MvPowerSeries (Fin 1) ℚ := fun _ ↦ (1 + X 0) ^ 2
    coeff (single 0 (k + 1)) (multivariateLagrange Φ 0) =
      ((2 * k + 2).choose (k + 1) : ℚ) / (k + 2) := by
  intro Φ
  have hΦ : ∀ i : Fin 1, IsUnit (constantCoeff (Φ i)) := fun i ↦ by
    fin_cases i; simp [Φ]
  rw [coeff_multivariateLagrange Φ hΦ 0 (single 0 (k + 1))]
  let U : (MvPowerSeries (Fin 1) ℚ)ˣ := (isUnit_iff_constantCoeff.2 (hΦ 0)).unit
  have hU : (U : MvPowerSeries (Fin 1) ℚ) = (1 + X 0) ^ 2 :=
    IsUnit.unit_spec (isUnit_iff_constantCoeff.2 (hΦ 0))
  have hUinv : (↑U⁻¹ : MvPowerSeries (Fin 1) ℚ) * (1 + X 0) ^ 2 = 1 := by
    rw [← hU]; exact U.inv_mul
  have hpderiv : pderiv (0 : Fin 1) (Φ 0) = 2 * (1 + X 0) := by
    dsimp only [Φ]
    rw [pderiv_pow, map_add, pderiv_one, pderiv_X_self, zero_add]
    ring
  have hdet : (goodJacobian Φ hΦ).det =
      1 - 2 * X 0 * (↑U⁻¹ : MvPowerSeries (Fin 1) ℚ) * (1 + X 0) := by
    rw [Matrix.det_fin_one, goodJacobian_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    change 1 - X 0 * (↑U⁻¹ : MvPowerSeries (Fin 1) ℚ) * pderiv 0 (Φ 0) = _
    rw [hpderiv]; ring
  have hprod : (∏ j : Fin 1, Φ j ^ (single (0 : Fin 1) (k + 1)) j) =
      (1 + X 0) ^ (2 * k + 2) := by
    rw [Fin.prod_univ_one, single_eq_same]
    dsimp only [Φ]
    rw [← pow_mul]; ring_nf
  have hseries : X (0 : Fin 1) * (goodJacobian Φ hΦ).det *
      (∏ j : Fin 1, Φ j ^ (single (0 : Fin 1) (k + 1)) j) =
      X 0 * (1 + X 0) ^ (2 * k + 2) - 2 * X 0 ^ 2 * (1 + X 0) ^ (2 * k + 1) := by
    rw [hdet, hprod]
    calc
      X 0 * (1 - 2 * X 0 * (↑U⁻¹ : MvPowerSeries (Fin 1) ℚ) * (1 + X 0)) *
          (1 + X 0) ^ (2 * k + 2)
        = X 0 * (1 + X 0) ^ (2 * k + 2) -
          2 * X 0 ^ 2 * ((↑U⁻¹ : MvPowerSeries (Fin 1) ℚ) * (1 + X 0) ^ 2) *
            (1 + X 0) ^ (2 * k + 1) := by ring
      _ = X 0 * (1 + X 0) ^ (2 * k + 2) - 2 * X 0 ^ 2 * (1 + X 0) ^ (2 * k + 1) := by
          rw [hUinv, mul_one]
  rw [hseries, map_sub]
  have h1 : coeff (single (0 : Fin 1) (k + 1))
      (X (0 : Fin 1) * (1 + X 0) ^ (2 * k + 2)) = ((2 * k + 2).choose k : ℚ) := by
    have hexp : single (0 : Fin 1) (k + 1) = k • single 0 1 + single 0 1 :=
      Finsupp.ext fun i ↦ by fin_cases i; simp
    rw [hexp, mul_comm, X_def, coeff_add_mul_monomial, mul_one]
    exact coeff_one_add_X_pow 0 (2 * k + 2) k
  have h2 : coeff (single (0 : Fin 1) (k + 1))
      (2 * X (0 : Fin 1) ^ 2 * (1 + X 0) ^ (2 * k + 1)) =
      if k = 0 then 0 else 2 * ((2 * k + 1).choose (k - 1) : ℚ) := by
    have hmul : (2 : MvPowerSeries (Fin 1) ℚ) * X 0 ^ 2 * (1 + X 0) ^ (2 * k + 1) =
        C 2 * (X 0 ^ 2 * (1 + X 0) ^ (2 * k + 1)) := by
      rw [← map_ofNat C 2]; ring
    rw [hmul, coeff_C_mul]
    cases k with
    | zero =>
      simp only [zero_add, ↓reduceIte]
      rw [X_pow_eq, coeff_monomial_mul]
      have hnle : ¬ single (0 : Fin 1) 2 ≤ single 0 1 := fun h ↦ by
        have h0 := h 0
        simp at h0
      rw [ite_eq_right hnle, mul_zero]
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hexp : single (0 : Fin 1) (m + 1 + 1) = single 0 2 + m • single 0 1 :=
        Finsupp.ext fun i ↦ by fin_cases i; simp; omega
      rw [X_pow_eq, hexp, coeff_add_monomial_mul, one_mul,
        coeff_one_add_X_pow 0 (2 * (m + 1) + 1) m]
  rw [h1, h2]
  cases k with
  | zero => norm_num
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hbin1 : (2 * m + 4) * (2 * m + 3).choose m =
        (m + 1) * (2 * m + 4).choose (m + 1) := by
      simpa only [show 2 * m + 3 + 1 = 2 * m + 4 by ring] using
        Nat.add_one_mul_choose_eq (2 * m + 3) m |>.trans (mul_comm _ _)
    have hbin2 : (2 * m + 4) * (2 * m + 3).choose (m + 1) =
        (m + 2) * (2 * m + 4).choose (m + 2) := by
      simpa only [show 2 * m + 3 + 1 = 2 * m + 4 by ring] using
        Nat.add_one_mul_choose_eq (2 * m + 3) (m + 1) |>.trans (mul_comm _ _)
    have hbin3 : (2 * m + 4).choose (m + 1) =
        (2 * m + 3).choose m + (2 * m + 3).choose (m + 1) :=
      Nat.choose_succ_succ (2 * m + 3) m
    have hz1 : ((2 * m + 4 : ℤ) * ((2 * m + 3).choose m : ℤ)) =
        ((m + 1 : ℤ) * ((2 * m + 4).choose (m + 1) : ℤ)) := by exact_mod_cast hbin1
    have hz2 : ((2 * m + 4 : ℤ) * ((2 * m + 3).choose (m + 1) : ℤ)) =
        ((m + 2 : ℤ) * ((2 * m + 4).choose (m + 2) : ℤ)) := by exact_mod_cast hbin2
    have hz3 : ((2 * m + 4).choose (m + 1) : ℤ) =
        ((2 * m + 3).choose m : ℤ) + ((2 * m + 3).choose (m + 1) : ℤ) := by
      exact_mod_cast hbin3
    have hz_eq1 : (2 * (m : ℤ) + 4) *
        (((2 * m + 4).choose (m + 1) : ℤ) - 2 * ((2 * m + 3).choose m : ℤ)) =
        2 * ((2 * m + 4).choose (m + 1) : ℤ) := by
      linear_combination -2 * hz1
    have hz3' : (2 * (m : ℤ) + 4) * ((2 * m + 4).choose (m + 1) : ℤ) =
        (2 * (m : ℤ) + 4) * ((2 * m + 3).choose m : ℤ) +
          (2 * (m : ℤ) + 4) * ((2 * m + 3).choose (m + 1) : ℤ) := by
      linear_combination (2 * (m : ℤ) + 4) * hz3
    have hz_eq2 : ((m : ℤ) + 2) * ((2 * m + 4).choose (m + 2) : ℤ) =
        ((m : ℤ) + 3) * ((2 * m + 4).choose (m + 1) : ℤ) := by
      linarith [hz1, hz2, hz3']
    have hz_final : (2 * (m : ℤ) + 4) * (((m : ℤ) + 3) *
        (((2 * m + 4).choose (m + 1) : ℤ) - 2 * ((2 * m + 3).choose m : ℤ))) =
        (2 * (m : ℤ) + 4) * ((2 * m + 4).choose (m + 2) : ℤ) := by
      calc
        (2 * (m : ℤ) + 4) * (((m : ℤ) + 3) *
            (((2 * m + 4).choose (m + 1) : ℤ) - 2 * ((2 * m + 3).choose m : ℤ)))
          = ((m : ℤ) + 3) * ((2 * (m : ℤ) + 4) *
              (((2 * m + 4).choose (m + 1) : ℤ) - 2 * ((2 * m + 3).choose m : ℤ))) := by ring
        _ = ((m : ℤ) + 3) * (2 * ((2 * m + 4).choose (m + 1) : ℤ)) := by rw [hz_eq1]
        _ = 2 * (((m : ℤ) + 3) * ((2 * m + 4).choose (m + 1) : ℤ)) := by ring
        _ = 2 * (((m : ℤ) + 2) * ((2 * m + 4).choose (m + 2) : ℤ)) := by rw [hz_eq2]
        _ = (2 * (m : ℤ) + 4) * ((2 * m + 4).choose (m + 2) : ℤ) := by ring
    have hz_cancel : ((m : ℤ) + 3) *
        (((2 * m + 4).choose (m + 1) : ℤ) - 2 * ((2 * m + 3).choose m : ℤ)) =
        ((2 * m + 4).choose (m + 2) : ℤ) :=
      mul_left_cancel₀ (by omega) hz_final
    have hq : ((m : ℚ) + 3) * (((2 * m + 4).choose (m + 1) : ℚ) -
        2 * ((2 * m + 3).choose m : ℚ)) = ((2 * m + 4).choose (m + 2) : ℚ) := by
      exact_mod_cast hz_cancel
    have hm3 : (m : ℚ) + 3 ≠ 0 := by positivity
    rw [show 2 * (m + 1) + 2 = 2 * m + 4 by ring,
      show 2 * (m + 1) + 1 = 2 * m + 3 by ring]
    have hgoal : ((2 * m + 4).choose (m + 1) : ℚ) - 2 * ((2 * m + 3).choose m : ℚ) =
        ((2 * m + 4).choose (m + 2) : ℚ) / ((m : ℚ) + 3) :=
      (eq_div_iff hm3).mpr (by rw [mul_comm]; exact hq)
    simpa [show (m : ℚ) + 1 + 2 = (m : ℚ) + 3 by ring] using hgoal

/-- **Concrete numerical check ($k = 2$, $C_3 = 5$)** for
`coeff_multivariateLagrange_finOne_catalan`. -/
theorem coeff_multivariateLagrange_finOne_catalan_three :
    let Φ : Fin 1 → MvPowerSeries (Fin 1) ℚ := fun _ ↦ (1 + X 0) ^ 2
    coeff (single 0 3) (multivariateLagrange Φ 0) = 5 := by
  intro Φ
  have h := coeff_multivariateLagrange_finOne_catalan 2
  dsimp only at h
  change coeff (single 0 (2 + 1)) (multivariateLagrange Φ 0) = _ at h
  rw [show (3 : ℕ) = 2 + 1 from rfl, h]
  have hc : (6 : ℕ).choose 3 = 20 := by decide
  norm_num [hc]

private lemma coeff_one_add_X1_pow_mul_one_add_X0_pow (m₁ m₀ a b : ℕ) :
    coeff (a • single (0 : Fin 2) 1 + b • single 1 1)
      ((1 + X 1 : MvPowerSeries (Fin 2) ℚ) ^ m₁ * (1 + X 0) ^ m₀) =
    (m₀.choose a : ℚ) * (m₁.choose b : ℚ) := by
  rw [coeff_mul]
  have hsplit : a • single (0 : Fin 2) 1 + b • single 1 1 =
      b • single 1 1 + a • single 0 1 := add_comm _ _
  have hunique : ∀ p ∈ antidiagonal (a • single (0 : Fin 2) 1 + b • single 1 1),
      coeff p.1 ((1 + X 1 : MvPowerSeries (Fin 2) ℚ) ^ m₁) *
        coeff p.2 ((1 + X 0 : MvPowerSeries (Fin 2) ℚ) ^ m₀) ≠ 0 →
      p = (b • single 1 1, a • single 0 1) := by
    rintro ⟨p₁, p₂⟩ hp hne
    have hp12 : p₁ + p₂ = a • single (0 : Fin 2) 1 + b • single 1 1 :=
      Finset.mem_antidiagonal.mp hp
    have hp1_0 : p₁ 0 = 0 := by
      by_contra h0
      have hzero : coeff p₁ ((1 + X 1 : MvPowerSeries (Fin 2) ℚ) ^ m₁) = 0 := by
        rw [add_comm (1 : MvPowerSeries (Fin 2) ℚ), add_pow]
        simp only [one_pow, mul_one, map_sum, X_pow_eq]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hp1_ne : p₁ ≠ single 1 x := fun h ↦ by
          have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
          simp [h0] at this
        rw [← map_natCast C, coeff_mul_C, coeff_monomial]
        split_ifs with h
        · exact absurd h hp1_ne
        · simp
      exact hne (by rw [hzero, zero_mul])
    have hp2_1 : p₂ 1 = 0 := by
      by_contra h1
      have hzero : coeff p₂ ((1 + X 0 : MvPowerSeries (Fin 2) ℚ) ^ m₀) = 0 := by
        rw [add_comm (1 : MvPowerSeries (Fin 2) ℚ), add_pow]
        simp only [one_pow, mul_one, map_sum, X_pow_eq]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hp2_ne : p₂ ≠ single 0 x := fun h ↦ by
          have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
          simp [h1] at this
        rw [← map_natCast C, coeff_mul_C, coeff_monomial]
        split_ifs with h
        · exact absurd h hp2_ne
        · simp
      exact hne (by rw [hzero, mul_zero])
    have hp1_eq : p₁ = b • single 1 1 := by
      ext s
      have hs := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f s) hp12
      fin_cases s
      · simp [hp1_0]
      · simp [hp2_1] at hs; simp [hs]
    have hp2_eq : p₂ = a • single 0 1 := by
      rw [hp1_eq, add_comm] at hp12
      exact add_right_cancel hp12
    exact Prod.ext hp1_eq hp2_eq
  rw [Finset.sum_eq_single (b • single 1 1, a • single 0 1)
    (fun p hp hne ↦ by_contra fun hnz ↦ hne (hunique p hp hnz))
    (fun hnot ↦ absurd (Finset.mem_antidiagonal.mpr hsplit.symm) hnot)]
  rw [coeff_one_add_X_pow 1 m₁ b, coeff_one_add_X_pow 0 m₀ a, mul_comm]

/-- **Bivariate coupled tree witness ($m = 2$).**
For $\Phi_0(X_0, X_1) = 1 + X_1$ and $\Phi_1(X_0, X_1) = (1 + X_0)^2$ over $\mathbb{Q}$, the
coupled system $w_0 = X_0 (1 + w_1)$, $w_1 = X_1 (1 + w_0)^2$ has
$[X_0^3 X_1^2] w_0 = \binom{3}{2}\binom{4}{2} - 2\binom{2}{1}\binom{3}{1} = 6$. -/
private theorem coeff_multivariateLagrange_finTwo_witness :
    let Φ : Fin 2 → MvPowerSeries (Fin 2) ℚ := ![1 + X 1, (1 + X 0) ^ 2]
    coeff (3 • single 0 1 + 2 • single 1 1) (multivariateLagrange Φ 0) = 6 := by
  intro Φ
  have hΦ : ∀ i : Fin 2, IsUnit (constantCoeff (Φ i)) := fun i ↦ by
    fin_cases i <;> simp [Φ]
  let n : Fin 2 →₀ ℕ := 3 • single 0 1 + 2 • single 1 1
  change coeff n (multivariateLagrange Φ 0) = 6
  rw [coeff_multivariateLagrange Φ hΦ 0 n]
  let U₀ : (MvPowerSeries (Fin 2) ℚ)ˣ := (isUnit_iff_constantCoeff.2 (hΦ 0)).unit
  let U₁ : (MvPowerSeries (Fin 2) ℚ)ˣ := (isUnit_iff_constantCoeff.2 (hΦ 1)).unit
  have hU₀ : (U₀ : MvPowerSeries (Fin 2) ℚ) = 1 + X 1 :=
    IsUnit.unit_spec (isUnit_iff_constantCoeff.2 (hΦ 0))
  have hU₁ : (U₁ : MvPowerSeries (Fin 2) ℚ) = (1 + X 0) ^ 2 :=
    IsUnit.unit_spec (isUnit_iff_constantCoeff.2 (hΦ 1))
  have hU₀_inv : (↑U₀⁻¹ : MvPowerSeries (Fin 2) ℚ) * (1 + X 1) = 1 := by
    rw [← hU₀]; exact U₀.inv_mul
  have hU₁_inv : (↑U₁⁻¹ : MvPowerSeries (Fin 2) ℚ) * (1 + X 0) ^ 2 = 1 := by
    rw [← hU₁]; exact U₁.inv_mul
  have hp00 : pderiv (0 : Fin 2) (Φ 0) = 0 := by
    simp [Φ, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  have hp10 : pderiv (1 : Fin 2) (Φ 0) = 1 := by simp [Φ]
  have hp01 : pderiv (0 : Fin 2) (Φ 1) = 2 * (1 + X 0) := by
    simp only [Φ, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [pderiv_pow, map_add, pderiv_one, pderiv_X_self, zero_add]; ring
  have hp11 : pderiv (1 : Fin 2) (Φ 1) = 0 := by
    simp only [Φ, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [pderiv_pow, map_add, pderiv_one, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    simp
  have hdet : (goodJacobian Φ hΦ).det =
      1 - 2 * X 0 * X 1 * (↑U₀⁻¹ : MvPowerSeries (Fin 2) ℚ) *
        (↑U₁⁻¹ : MvPowerSeries (Fin 2) ℚ) * (1 + X 0) := by
    rw [Matrix.det_fin_two]
    simp only [goodJacobian_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq,
      hp00, mul_zero, sub_zero, hp11, hp10, mul_one, hp01]
    dsimp only [U₀, U₁]
    ring
  have hprod : (∏ j : Fin 2, Φ j ^ n j) = (1 + X 1) ^ 3 * (1 + X 0) ^ 4 := by
    have hn0 : n 0 = 3 := by simp [n]
    have hn1 : n 1 = 2 := by simp [n]
    rw [Fin.prod_univ_two, hn0, hn1]
    simp only [Φ, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hseries : X (0 : Fin 2) * (goodJacobian Φ hΦ).det * (∏ j : Fin 2, Φ j ^ n j) =
      X 0 * (1 + X 1) ^ 3 * (1 + X 0) ^ 4 -
      2 * X 0 ^ 2 * X 1 * (1 + X 1) ^ 2 * (1 + X 0) ^ 3 := by
    rw [hdet, hprod]
    calc
      X 0 * (1 - 2 * X 0 * X 1 * (↑U₀⁻¹ : MvPowerSeries (Fin 2) ℚ) *
          (↑U₁⁻¹ : MvPowerSeries (Fin 2) ℚ) * (1 + X 0)) *
          ((1 + X 1) ^ 3 * (1 + X 0) ^ 4)
        = X 0 * (1 + X 1) ^ 3 * (1 + X 0) ^ 4 -
          2 * X 0 ^ 2 * X 1 * ((↑U₀⁻¹ : MvPowerSeries (Fin 2) ℚ) * (1 + X 1)) *
            ((↑U₁⁻¹ : MvPowerSeries (Fin 2) ℚ) * (1 + X 0) ^ 2) *
            (1 + X 1) ^ 2 * (1 + X 0) ^ 3 := by ring
      _ = X 0 * (1 + X 1) ^ 3 * (1 + X 0) ^ 4 -
          2 * X 0 ^ 2 * X 1 * (1 + X 1) ^ 2 * (1 + X 0) ^ 3 := by
          rw [hU₀_inv, hU₁_inv, mul_one, mul_one]
  rw [hseries, map_sub]
  have ht1 : coeff n ((X 0 : MvPowerSeries (Fin 2) ℚ) * (1 + X 1) ^ 3 * (1 + X 0) ^ 4) = 18 := by
    have hexp : n = (2 • single 0 1 + 2 • single 1 1) + single 0 1 := by dsimp only [n]; module
    have hX0 : (X (0 : Fin 2) : MvPowerSeries (Fin 2) ℚ) = monomial (single 0 1) 1 := X_def 0
    conv_lhs => rw [mul_assoc, mul_comm (X 0), hX0]
    rw [hexp, coeff_add_mul_monomial, mul_one, ← hX0,
      coeff_one_add_X1_pow_mul_one_add_X0_pow 3 4 2 2]
    have hc42 : Nat.choose 4 2 = 6 := by decide
    norm_num [hc42]
  have ht2 : coeff n
      ((2 : MvPowerSeries (Fin 2) ℚ) * X 0 ^ 2 * X 1 * (1 + X 1) ^ 2 * (1 + X 0) ^ 3) = 12 := by
    have hexp12 : (single (0 : Fin 2) 2 + single 1 1 : Fin 2 →₀ ℕ) =
        2 • single 0 1 + 1 • single 1 1 :=
      Finsupp.ext fun i ↦ by fin_cases i <;> simp
    have hmon : (X (0 : Fin 2) : MvPowerSeries (Fin 2) ℚ) ^ 2 * X 1 =
        monomial (2 • single 0 1 + 1 • single 1 1) 1 := by
      rw [X_pow_eq, X_def, monomial_mul_monomial, one_mul, hexp12]
    have hmul : (2 : MvPowerSeries (Fin 2) ℚ) * X 0 ^ 2 * X 1 * (1 + X 1) ^ 2 * (1 + X 0) ^ 3 =
        C 2 * (monomial (2 • single 0 1 + 1 • single 1 1) 1 *
          ((1 + X 1) ^ 2 * (1 + X 0) ^ 3)) := by
      rw [← hmon, ← map_ofNat C 2]; ring
    have hexp : n = (2 • single 0 1 + 1 • single 1 1) + (1 • single 0 1 + 1 • single 1 1) := by
      dsimp only [n]; module
    rw [hmul, coeff_C_mul, hexp, coeff_add_monomial_mul, one_mul,
      coeff_one_add_X1_pow_mul_one_add_X0_pow 2 3 1 1]
    norm_num
  rw [ht1, ht2]
  norm_num

end Witnesses

end MvPowerSeries
