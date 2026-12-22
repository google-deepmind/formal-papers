module

public import PaperLib.Combinatorics.Young.CoreHookProduct
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.RingTheory.PowerSeries.Basic

import PaperLib.AlgebraicGeometry.Enumerative.QuantumKTheory.CyclotomicFraction
import PaperLib.Combinatorics.Young.CoreSeries
import PaperLib.NumberTheory.QSeries.QPochhammerSeries
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Macdonald's $\widehat{A}_{t-1}$ Denominator Identity

This module defines the Dyson quadratic weight and zero-sum charge fiber
(`YoungDiagram.dysonWeight`, `YoungDiagram.dysonFiber`, `YoungDiagram.dysonFiberEquivCore`) and
proves Macdonald's affine $\widehat{A}_{t-1}$ denominator identity in
$(\mathbb{C}[\mathbb{Z}^t])\llbracket X \rrbracket$ via alternating symmetry, the
$z_0 \mapsto X z_0$ shift recurrence, and $t$-th root-of-unity specialization against the
$t$-core generating series.

## Main declarations

- `YoungDiagram.dysonWeight`, `YoungDiagram.dysonWeight_def`, `YoungDiagram.dysonWeight_zero`,
  `YoungDiagram.dysonWeight_nonneg`, `YoungDiagram.card_eq_dysonWeight`.
- `YoungDiagram.dysonFiber`, `YoungDiagram.dysonFiber_def`, `YoungDiagram.mem_dysonFiber`,
  `YoungDiagram.dysonFiberEquivCore`, `YoungDiagram.coe_dysonFiberEquivCore_apply`,
  `YoungDiagram.coe_dysonFiberEquivCore_symm_apply`.
- `YoungDiagram.macdonaldProduct`, `YoungDiagram.macdonaldProduct_def`,
  `YoungDiagram.coeff_macdonaldProduct_eq`, `YoungDiagram.macdonaldTheta`,
  `YoungDiagram.macdonaldTheta_def`, `YoungDiagram.coeff_macdonaldTheta`,
  `YoungDiagram.macdonald_aHat_eq`.

## References

* Alexander Berkovich, Aritram Dhar, *Finite analogs of partition bias related to hook length
  two and a variant of Sylvester's map*, arXiv:2503.17571 (2025) (source licensed under CC BY
  4.0).
-/

public section

open scoped BigOperators Finset PowerSeries

namespace YoungDiagram

/-! ### Section 1: Dyson weights and zero-sum fibers -/

/-- The **Dyson quadratic weight** $w_t(d) = \sum_{s = 0}^{t - 1} \bigl(t \cdot d_s (d_s - 1) / 2
+ s d_s\bigr)$ of a tuple $d : \mathrm{Fin}\, t \to \mathbb{Z}$. -/
def dysonWeight (t : ℕ) (d : Fin t → ℤ) : ℤ :=
  ∑ s : Fin t, ((t : ℤ) * (d s * (d s - 1) / 2) + (s.val : ℤ) * d s)

/-- Definitional formula for `YoungDiagram.dysonWeight`. -/
theorem dysonWeight_def (t : ℕ) (d : Fin t → ℤ) :
    dysonWeight t d = ∑ s : Fin t, ((t : ℤ) * (d s * (d s - 1) / 2) + (s.val : ℤ) * d s) := by rfl

/-- The Dyson weight of the zero tuple is `0`. -/
@[simp, grind =]
theorem dysonWeight_zero (t : ℕ) : dysonWeight t 0 = 0 := by simp [dysonWeight_def]

private theorem two_mul_ediv_two_mul_sub_one (x : ℤ) : 2 * (x * (x - 1) / 2) = x * (x - 1) := by
  rcases Int.emod_two_eq_zero_or_one x with h | h
  · obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero h
    rw [show 2 * k * (2 * k - 1) = 2 * (k * (2 * k - 1)) by ring,
      Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
  · obtain ⟨k, hk⟩ : 2 ∣ x - 1 := Int.dvd_of_emod_eq_zero (by omega)
    rw [show x = 2 * k + 1 by omega, show (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k)
      by ring, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]

private theorem dysonWeight_term_nonneg {t : ℕ} (s : Fin t) (x : ℤ) :
    0 ≤ (t : ℤ) * (x * (x - 1) / 2) + (s.val : ℤ) * x := by
  have hs : (0 : ℤ) ≤ s.val ∧ (s.val : ℤ) < t := ⟨Nat.cast_nonneg _, by exact_mod_cast s.isLt⟩
  suffices 0 ≤ 2 * ((t : ℤ) * (x * (x - 1) / 2) + (s.val : ℤ) * x) by omega
  rw [show 2 * ((t : ℤ) * (x * (x - 1) / 2) + (s.val : ℤ) * x) =
      (t : ℤ) * (x * (x - 1)) + 2 * (s.val : ℤ) * x by
    linear_combination (t : ℤ) * two_mul_ediv_two_mul_sub_one x]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have : x * (x - 1) ≥ -2 * x := by nlinarith
    nlinarith
  · simp
  · have : 0 ≤ x * (x - 1) := mul_nonneg (by omega) (by omega)
    nlinarith

/-- Every tuple $d : \mathrm{Fin}\, t \to \mathbb{Z}$ has nonnegative `YoungDiagram.dysonWeight`. -/
theorem dysonWeight_nonneg (t : ℕ) (d : Fin t → ℤ) : 0 ≤ dysonWeight t d :=
  Finset.sum_nonneg fun s _ ↦ dysonWeight_term_nonneg s (d s)

private theorem abs_le_of_dysonWeight_eq {t n : ℕ} {d : Fin t → ℤ} (h : dysonWeight t d = n)
    (s : Fin t) : |d s| ≤ 2 * (n : ℤ) + t := by
  have hle : (t : ℤ) * (d s * (d s - 1) / 2) + (s.val : ℤ) * d s ≤ dysonWeight t d :=
    Finset.single_le_sum (fun u _ ↦ dysonWeight_term_nonneg u (d u)) (Finset.mem_univ s)
  have hs : (0 : ℤ) ≤ s.val ∧ (s.val : ℤ) < t := ⟨Nat.cast_nonneg _, by exact_mod_cast s.isLt⟩
  have h0 := dysonWeight_term_nonneg s (d s)
  have hmul : 2 * ((t : ℤ) * (d s * (d s - 1) / 2) + (s.val : ℤ) * d s) =
      (t : ℤ) * (d s * (d s - 1)) + 2 * (s.val : ℤ) * d s := by
    linear_combination (t : ℤ) * two_mul_ediv_two_mul_sub_one (d s)
  rw [abs_le]; refine ⟨?_, ?_⟩
  · rcases le_or_gt 0 (d s) with hx | hx
    · omega
    · have : d s * (d s - 1) ≥ -2 * d s := by nlinarith
      nlinarith
  · rcases lt_trichotomy (d s) 0 with hx | _ | hx
    · omega
    · omega
    · rcases eq_or_lt_of_le (show 1 ≤ d s by omega) with _ | hx2
      · nlinarith
      · have : d s ≤ d s * (d s - 1) := by nlinarith
        nlinarith

/-- For a $t$-core Young diagram `μ` ($1 \le t$), its cell count equals
`YoungDiagram.dysonWeight` of its zero-sum charge vector. -/
theorem card_eq_dysonWeight {t : ℕ} (ht : 1 ≤ t) {μ : YoungDiagram} (hμ : μ.IsCore t) :
    (μ.card : ℤ) = dysonWeight t (μ.coreZeroSumCharge t ht) :=
  card_eq_sum_coreZeroSumCharge ht hμ

/-- The finite fiber of zero-sum integer $t$-tuples $d : \mathrm{Fin}\, t \to \mathbb{Z}$ with
Dyson weight $w_t(d) = n$. -/
def dysonFiber (t n : ℕ) : Finset (Fin t → ℤ) :=
  (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc (-(2 * (n : ℤ) + t)) (2 * (n : ℤ) + t)).filter
    fun d ↦ ∑ s : Fin t, d s = 0 ∧ dysonWeight t d = n

/-- Definitional formula for `YoungDiagram.dysonFiber`. -/
theorem dysonFiber_def (t n : ℕ) :
    dysonFiber t n =
      (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc (-(2 * (n : ℤ) + t)) (2 * (n : ℤ) + t)).filter
        fun d ↦ ∑ s : Fin t, d s = 0 ∧ dysonWeight t d = n := by rfl

/-- Membership characterization of `YoungDiagram.dysonFiber`. -/
@[simp, grind =]
theorem mem_dysonFiber {t n : ℕ} {d : Fin t → ℤ} :
    d ∈ dysonFiber t n ↔ ∑ s : Fin t, d s = 0 ∧ dysonWeight t d = n := by
  rw [dysonFiber_def, Finset.mem_filter, Fintype.mem_piFinset]
  exact ⟨And.right, fun ⟨hsum, hw⟩ ↦ ⟨fun s ↦ Finset.mem_Icc.mpr
    (abs_le.mp (abs_le_of_dysonWeight_eq hw s)), hsum, hw⟩⟩

/-- Bijection between the zero-sum Dyson fiber `dysonFiber t n` and $t$-core Young diagrams of
size `n`. -/
noncomputable def dysonFiberEquivCore {t : ℕ} (ht : 1 ≤ t) (n : ℕ) :
    {d : Fin t → ℤ // d ∈ dysonFiber t n} ≃
      {μ : {μ : YoungDiagram // μ.IsCore t} // μ.val.card = n} where
  toFun d := ⟨(coreZeroSumEquiv t ht).symm ⟨d.val, (mem_dysonFiber.mp d.property).1⟩, by
    have hc := card_eq_dysonWeight ht
      ((coreZeroSumEquiv t ht).symm ⟨d.val, (mem_dysonFiber.mp d.property).1⟩).property
    rw [coreZeroSumCharge_coreZeroSumEquiv_symm] at hc
    exact_mod_cast hc.trans (mem_dysonFiber.mp d.property).2⟩
  invFun μ := ⟨coreZeroSumEquiv t ht μ.val, mem_dysonFiber.mpr ⟨(coreZeroSumEquiv t ht
      μ.val).property, by
    rw [coe_coreZeroSumEquiv_apply, ← card_eq_dysonWeight ht μ.val.property]; exact_mod_cast
        μ.property⟩⟩
  left_inv d := by
    ext1; change ((coreZeroSumEquiv t ht) ((coreZeroSumEquiv t ht).symm ⟨d.val, _⟩)).val = d.val
    rw [(coreZeroSumEquiv t ht).apply_symm_apply]
  right_inv μ := by ext1; exact (coreZeroSumEquiv t ht).symm_apply_apply μ.val

/-- Forward evaluation of `YoungDiagram.dysonFiberEquivCore`. -/
theorem coe_dysonFiberEquivCore_apply {t : ℕ} (ht : 1 ≤ t) (n : ℕ)
    (d : {d : Fin t → ℤ // d ∈ dysonFiber t n}) :
    (dysonFiberEquivCore ht n d).val =
      (coreZeroSumEquiv t ht).symm ⟨d.val, (mem_dysonFiber.mp d.property).1⟩ := by rfl

/-- Inverse evaluation of `YoungDiagram.dysonFiberEquivCore`. -/
theorem coe_dysonFiberEquivCore_symm_apply {t : ℕ} (ht : 1 ≤ t) (n : ℕ)
    (μ : {μ : {μ : YoungDiagram // μ.IsCore t} // μ.val.card = n}) :
    ((dysonFiberEquivCore ht n).symm μ).val = μ.val.val.coreZeroSumCharge t ht := by
  simp [dysonFiberEquivCore, coe_coreZeroSumEquiv_apply]

/-! ### Section 2: Macdonald's $\widehat{A}_{t-1}$ denominator identity -/

section MacdonaldIdentity
open Finset
open PowerSeries (coeff C X)
open Equiv (Perm swap)

private abbrev LaurentRing (t : ℕ) := AddMonoidAlgebra ℂ (Fin t → ℤ)

private noncomputable def zMon {t : ℕ} (a : Fin t → ℤ) : LaurentRing t :=
  AddMonoidAlgebra.single a (1 : ℂ)

private noncomputable def zVar {t : ℕ} (s : Fin t) : LaurentRing t := zMon (Pi.single s 1)

private noncomputable def zRatio {t : ℕ} (s u : Fin t) : LaurentRing t :=
  zMon (Pi.single s 1 - Pi.single u 1)

private theorem zMon_mul {t : ℕ} (a b : Fin t → ℤ) : zMon a * zMon b = zMon (a + b) := by
  simp [zMon]

private theorem zRatio_mul_zVar {t : ℕ} (s u : Fin t) : zRatio s u * zVar u = zVar s := by
  rw [zRatio, zVar, zVar, zMon_mul]; congr 1; ext v; simp

private noncomputable def vandL (t : ℕ) : LaurentRing t :=
  ∏ s : Fin t, ∏ u ∈ Ioi s, (zVar u - zVar s)

private noncomputable def macFac (t k : ℕ) : (LaurentRing t)⟦X⟧ :=
  (1 - (X : (LaurentRing t)⟦X⟧) ^ k) ^ (t - 1) *
    ∏ s : Fin t, ∏ u ∈ univ.erase s, (1 - C (zRatio s u) * (X : (LaurentRing t)⟦X⟧) ^ k)

private noncomputable def macPProd (t N : ℕ) : (LaurentRing t)⟦X⟧ :=
  C (vandL t) * ∏ k ∈ Icc 1 N, macFac t k

private noncomputable def macProd (t : ℕ) : (LaurentRing t)⟦X⟧ :=
  PowerSeries.mk fun n ↦ coeff n (macPProd t n)

private theorem ps_X_pow_dvd_mul_sub_one {R : Type*} [CommRing R] {m : ℕ} {a b : R⟦X⟧}
    (ha : (X : R⟦X⟧) ^ m ∣ a - 1) (hb : (X : R⟦X⟧) ^ m ∣ b - 1) : (X : R⟦X⟧) ^ m ∣ a * b - 1 := by
  rw [show a * b - 1 = (a - 1) * b + (b - 1) by ring]; exact dvd_add (dvd_mul_of_dvd_left ha b) hb

private theorem ps_X_pow_dvd_prod_sub_one {R : Type*} [CommRing R] {ι : Type*} {m : ℕ}
    (S : Finset ι) (f : ι → R⟦X⟧) (hf : ∀ i ∈ S, (X : R⟦X⟧) ^ m ∣ f i - 1) :
    (X : R⟦X⟧) ^ m ∣ (∏ i ∈ S, f i) - 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]; exact ps_X_pow_dvd_mul_sub_one (hf a (mem_insert_self a s))
      (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private theorem X_pow_dvd_macFac_sub_one (t : ℕ) {n k : ℕ} (hk : n + 1 ≤ k) :
    (X : (LaurentRing t)⟦X⟧) ^ (n + 1) ∣ macFac t k - 1 := by
  have hdvd : ∀ a : LaurentRing t,
      (X : (LaurentRing t)⟦X⟧) ^ (n + 1) ∣ (1 - C a * X ^ k) - 1 := fun a ↦ by
    rw [sub_sub_cancel_left]; exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ hk) _)
  have hpow : ∀ r : ℕ, (X : (LaurentRing t)⟦X⟧) ^ (n + 1) ∣ (1 - X ^ k) ^ r - 1 := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ]; exact ps_X_pow_dvd_mul_sub_one ih (by simpa using hdvd 1)
  exact ps_X_pow_dvd_mul_sub_one (hpow (t - 1)) (ps_X_pow_dvd_prod_sub_one univ _ fun s _ ↦
    ps_X_pow_dvd_prod_sub_one (univ.erase s) _ fun u _ ↦ hdvd (zRatio s u))

private theorem coeff_macProd_eq (t : ℕ) {n N : ℕ} (hN : n ≤ N) :
    coeff n (macProd t) = coeff n (macPProd t N) := by
  rw [macProd, PowerSeries.coeff_mk, macPProd, macPProd, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul]; congr 1; symm
  refine PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (Icc_subset_Icc_right hN)
    fun k hk ↦ X_pow_dvd_macFac_sub_one t ?_
  rw [mem_sdiff, mem_Icc, mem_Icc] at hk; omega

private theorem X_pow_dvd_macProd_sub (t : ℕ) {n N : ℕ} (hN : n ≤ N) :
    (X : (LaurentRing t)⟦X⟧) ^ (n + 1) ∣ macProd t - macPProd t N := by
  rw [PowerSeries.X_pow_dvd_iff]; intro k hk
  rw [map_sub, coeff_macProd_eq t (by omega : k ≤ N), sub_self]

private noncomputable def macCoeff (t n : ℕ) (a : Fin t → ℤ) : ℂ := (coeff n (macProd t)).coeff a

private theorem laurent_sum_coeff {t : ℕ} {ι : Type*} (S : Finset ι)
    (f : ι → LaurentRing t) (a : Fin t → ℤ) : (∑ i ∈ S, f i).coeff a = ∑ i ∈ S, (f i).coeff a := by
  simp

private noncomputable def permEquiv {t : ℕ} (σ : Perm (Fin t)) :
    LaurentRing t ≃ₐ[ℂ] LaurentRing t :=
  AddMonoidAlgebra.domCongr ℂ ℂ
    { toFun := fun a ↦ a ∘ σ.symm, invFun := fun a ↦ a ∘ σ,
      left_inv := fun a ↦ by ext s; simp, right_inv := fun a ↦ by ext s; simp,
      map_add' := fun _ _ ↦ by ext s; rfl }

private theorem permEquiv_zMon {t : ℕ} (σ : Perm (Fin t)) (a : Fin t → ℤ) :
    permEquiv σ (zMon a) = zMon (a ∘ σ.symm) := by simp [permEquiv, zMon]

private theorem permEquiv_coeff {t : ℕ} (σ : Perm (Fin t)) (f : LaurentRing t) (a : Fin t → ℤ) :
    (permEquiv σ f).coeff a = f.coeff (a ∘ σ) := by simp [permEquiv]

private theorem permEquiv_vandL {t : ℕ} (σ : Perm (Fin t)) :
    permEquiv σ (vandL t) = (Perm.sign σ : ℂ) • vandL t := by
  have hz : ∀ s : Fin t, permEquiv σ (zVar s) = zVar (σ s) := fun s ↦ by
    rw [zVar, zVar, permEquiv_zMon]; congr 1; ext u; simp [Pi.single_apply, Equiv.symm_apply_eq]
  have hmap : permEquiv σ (vandL t) = ∏ s : Fin t, ∏ u ∈ Ioi s, (zVar (σ u) - zVar (σ s)) := by
    rw [vandL, map_prod]; refine prod_congr rfl fun s _ ↦ ?_
    rw [map_prod]; exact prod_congr rfl fun u _ ↦ by rw [map_sub, hz u, hz s]
  rw [hmap, vandL]; simpa [Units.smul_def, Algebra.smul_def, zsmul_eq_mul] using
    Perm.prod_Ioi_comp_eq_sign_mul_prod σ (f := fun s u : Fin t ↦ zVar u - zVar s)
      (fun _ _ ↦ by ring)

private theorem map_permEquiv_macFac {t : ℕ} (σ : Perm (Fin t)) (k : ℕ) :
    PowerSeries.map (permEquiv σ).toRingHom (macFac t k) = macFac t k := by
  have hr : ∀ s u : Fin t, permEquiv σ (zRatio s u) = zRatio (σ s) (σ u) := fun s u ↦ by
    rw [zRatio, zRatio, permEquiv_zMon]; congr 1; ext v; simp [Pi.single_apply, Equiv.symm_apply_eq]
  rw [macFac, map_mul, map_pow, map_sub, map_one, map_pow, PowerSeries.map_X, map_prod]
  congr 1; symm; rw [← Equiv.prod_comp σ]; symm; refine prod_congr rfl fun s _ ↦ ?_; rw [map_prod]
  exact prod_bij (fun u _ ↦ σ u)
    (fun u hu ↦ Finset.mem_erase.mpr ⟨σ.injective.ne (Finset.mem_erase.mp hu).1, mem_univ _⟩)
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun v hv ↦ ⟨σ.symm v, Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hv).1 (by rw [← σ.apply_symm_apply v, h]), mem_univ _⟩,
      σ.apply_symm_apply v⟩)
    (fun u _ ↦ by
      rw [map_sub, map_one, map_mul, PowerSeries.map_C, map_pow, PowerSeries.map_X]
      exact congrArg (fun x ↦ 1 - C x * X ^ k) (hr s u))

private theorem macCoeff_comp_perm {t n : ℕ} (σ : Perm (Fin t)) (a : Fin t → ℤ) :
    macCoeff t n (a ∘ σ) = (Perm.sign σ : ℂ) * macCoeff t n a := by
  rw [macCoeff, macCoeff, ← permEquiv_coeff σ, coeff_macProd_eq t le_rfl]
  let c : LaurentRing t := (Perm.sign σ : ℂ) • (1 : LaurentRing t)
  have hmap : PowerSeries.map (permEquiv σ).toRingHom (macPProd t n) = C c * macPProd t n := by
    rw [macPProd, map_mul, PowerSeries.map_C, map_prod,
      prod_congr rfl fun k _ ↦ map_permEquiv_macFac σ k,
      show (permEquiv σ).toRingHom (vandL t) = permEquiv σ (vandL t) from rfl,
      permEquiv_vandL, ← mul_assoc, ← map_mul]
    congr 2; dsimp only [c]; rw [smul_mul_assoc, one_mul]
  have hcoeff := congrArg (coeff n) hmap
  rw [PowerSeries.coeff_map, PowerSeries.coeff_C_mul] at hcoeff
  change ((permEquiv σ).toRingHom (coeff n (macPProd t n))).coeff a = _
  rw [hcoeff]; dsimp only [c]
  rw [smul_mul_assoc, one_mul, AddMonoidAlgebra.coeff_smul, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul]

private theorem macCoeff_eq_zero_of_eq {t n : ℕ} {a : Fin t → ℤ} {s u : Fin t}
    (hsu : s ≠ u) (ha : a s = a u) : macCoeff t n a = 0 := by
  have hcomp : a ∘ swap s u = a := by
    ext v; by_cases hvs : v = s
    · subst hvs; simp [ha]
    · by_cases hvu : v = u
      · subst hvu; simp [ha]
      · simp [Equiv.swap_apply_of_ne_of_ne hvs hvu]
  have h := macCoeff_comp_perm (t := t) (n := n) (swap s u) a
  rw [hcomp, Perm.sign_swap hsu] at h
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at h
  exact (mul_eq_zero.mp (by linear_combination h : (2 : ℂ) * macCoeff t n a = 0)).resolve_left
    two_ne_zero

private abbrev JointLaurent (t : ℕ) := AddMonoidAlgebra ℂ (ℤ × (Fin t → ℤ))

private noncomputable def jMon {t : ℕ} (k : ℤ) (a : Fin t → ℤ) : JointLaurent t :=
  AddMonoidAlgebra.single (k, a) (1 : ℂ)

private noncomputable def jX {t : ℕ} : JointLaurent t := jMon 1 0

private noncomputable def jZ {t : ℕ} (s : Fin t) : JointLaurent t := jMon 0 (Pi.single s 1)

private noncomputable def jRatio {t : ℕ} (s u : Fin t) : JointLaurent t :=
  jMon 0 (Pi.single s 1 - Pi.single u 1)

private theorem jMon_mul {t : ℕ} (k₁ k₂ : ℤ) (a₁ a₂ : Fin t → ℤ) :
    jMon k₁ a₁ * jMon k₂ a₂ = jMon (k₁ + k₂) (a₁ + a₂) := by simp [jMon]

private theorem jX_pow {t : ℕ} (k : ℕ) : (jX (t := t)) ^ k = jMon (k : ℤ) 0 := by
  induction k with | zero => rfl | succ k ih => rw [pow_succ, ih, jX, jMon_mul]; simp

private noncomputable def jShift {t : ℕ} (s0 : Fin t) : JointLaurent t ≃ₐ[ℂ] JointLaurent t :=
  AddMonoidAlgebra.domCongr ℂ ℂ
    { toFun := fun p ↦ (p.1 + p.2 s0, p.2), invFun := fun p ↦ (p.1 - p.2 s0, p.2),
      left_inv := fun p ↦ by ext <;> simp, right_inv := fun p ↦ by ext <;> simp,
      map_add' := fun p q ↦ by ext <;> simp; ring }

private theorem jShift_jMon {t : ℕ} (s0 : Fin t) (k : ℤ) (a : Fin t → ℤ) :
    jShift s0 (jMon k a) = jMon (k + a s0) a := by simp [jShift, jMon]

private theorem jShift_coeff {t : ℕ} (s0 : Fin t) (f : JointLaurent t) (k : ℤ) (a : Fin t → ℤ) :
    (jShift s0 f).coeff (k, a) = f.coeff (k - a s0, a) := by simp [jShift]

private theorem jMon_mul_coeff {t : ℕ} (m : ℤ) (b : Fin t → ℤ) (f : JointLaurent t)
    (k : ℤ) (a : Fin t → ℤ) : (jMon m b * f).coeff (k, a) = f.coeff (k - m, a - b) := by
  rw [jMon, AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
  congr 1; ext <;> simp [sub_eq_add_neg, add_comm]

private noncomputable def toJointHom {t : ℕ} : LaurentRing t →ₐ[ℂ] JointLaurent t :=
  AddMonoidAlgebra.lift ℂ (JointLaurent t) (Fin t → ℤ)
    { toFun := fun a ↦ jMon 0 (Multiplicative.toAdd a), map_one' := rfl,
      map_mul' := fun _ _ ↦ by simp [jMon_mul] }

private theorem toJointHom_zMon {t : ℕ} (a : Fin t → ℤ) : toJointHom (zMon a) = jMon 0 a := by
  rw [zMon, toJointHom, AddMonoidAlgebra.lift_single, one_smul]; rfl

private noncomputable def evalJoint {t : ℕ} : Polynomial (LaurentRing t) →+* JointLaurent t :=
  Polynomial.eval₂RingHom toJointHom.toRingHom jX

private theorem evalJoint_coeff {t : ℕ} (P : Polynomial (LaurentRing t)) (k : ℤ) (a : Fin t → ℤ) :
    (evalJoint P).coeff (k, a) = if 0 ≤ k then (P.coeff k.toNat).coeff a else 0 := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, add_apply, ihp, ihq]; split_ifs <;> simp
  | monomial n c =>
    change (Polynomial.eval₂ toJointHom.toRingHom jX (Polynomial.monomial n c)).coeff (k, a) = _
    rw [Polynomial.eval₂_monomial]
    have hmul : (toJointHom.toRingHom c * jX ^ n).coeff (k, a) =
        if k = (n : ℤ) then c.coeff a else 0 := by
      induction c using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add x y ihx ihy =>
        simp only [map_add, add_mul, AddMonoidAlgebra.coeff_add, add_apply, ihx, ihy]
        split_ifs <;> simp
      | single m r =>
        have hs : toJointHom.toRingHom (AddMonoidAlgebra.single m r) = r • jMon 0 m := by
          change toJointHom (AddMonoidAlgebra.single m r) = _
          rw [toJointHom, AddMonoidAlgebra.lift_single]; rfl
        rw [hs, smul_mul_assoc, jX_pow, jMon_mul, zero_add, add_zero, jMon,
          AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one, AddMonoidAlgebra.coeff_single,
          AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
        by_cases hkn : k = (n : ℤ)
        · subst hkn; by_cases hma : m = a <;> simp [hma]
        · rw [ite_eq_right (fun h ↦ hkn (congrArg Prod.fst h)), ite_eq_right hkn]
    rw [hmul, Polynomial.coeff_monomial, Finsupp.single_apply]; by_cases hk : 0 ≤ k
    · rw [ite_eq_left hk]; by_cases hkn : (n : ℤ) = k
      · rw [ite_eq_left hkn.symm, ite_eq_left (by omega : k.toNat = n)]
      · rw [ite_eq_right (Ne.symm hkn), ite_eq_right (by omega : k.toNat ≠ n)]; simp
    · rw [ite_eq_right hk, ite_eq_right (by omega : k ≠ (n : ℤ))]

private noncomputable def jMacProd (t N : ℕ) : JointLaurent t :=
  (∏ s : Fin t, ∏ u ∈ Ioi s, (jZ u - jZ s)) *
    ∏ k ∈ Icc 1 N, ((1 - jX ^ k) ^ (t - 1) *
      ∏ s : Fin t, ∏ u ∈ univ.erase s, (1 - jRatio s u * jX ^ k))

private theorem coeff_jMacProd (t N : ℕ) (k : ℤ) (a : Fin t → ℤ) :
    (jMacProd t N).coeff (k, a) =
      if 0 ≤ k then (coeff k.toNat (macPProd t N)).coeff a else 0 := by
  let P : Polynomial (LaurentRing t) := Polynomial.C (vandL t) *
    ∏ m ∈ Icc 1 N, ((1 - (Polynomial.X : Polynomial (LaurentRing t)) ^ m) ^ (t - 1) *
      ∏ s : Fin t, ∏ u ∈ univ.erase s,
        (1 - Polynomial.C (zRatio s u) * (Polynomial.X : Polynomial (LaurentRing t)) ^ m))
  have hj : evalJoint P = jMacProd t N := by
    have hX : evalJoint (Polynomial.X : Polynomial (LaurentRing t)) = jX := by simp [evalJoint]
    have hC : ∀ c : LaurentRing t, evalJoint (Polynomial.C c) = toJointHom c :=
      fun c ↦ by simp [evalJoint]
    dsimp only [P, jMacProd, vandL]
    simp only [map_mul, map_prod, map_pow, map_sub, map_one, hC, hX, zVar, zRatio, toJointHom_zMon]
    rfl
  have hcoe : (P : (LaurentRing t)⟦X⟧) = macPProd t N := by
    change Polynomial.coeToPowerSeries.ringHom P = macPProd t N
    simp only [P, macPProd, macFac, map_mul, map_prod, map_pow, map_sub, map_one,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
  rw [← hj, evalJoint_coeff, ← hcoe, Polynomial.coeff_coe]

private theorem j_mul_bound {t : ℕ} (w : (ℤ × (Fin t → ℤ)) →+ ℤ) {c₁ c₂ : ℤ}
    {f g : JointLaurent t} (hf : ∀ p, f.coeff p ≠ 0 → c₁ ≤ w p)
    (hg : ∀ p, g.coeff p ≠ 0 → c₂ ≤ w p) {p : ℤ × (Fin t → ℤ)} (h : (f * g).coeff p ≠ 0) :
    c₁ + c₂ ≤ w p := by
  rw [AddMonoidAlgebra.coeff_mul] at h; simp only [Finsupp.sum] at h
  obtain ⟨p₁, hp₁, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨p₂, hp₂, h2⟩ := exists_ne_zero_of_sum_ne_zero h1
  have hp : p₁ + p₂ = p := by by_contra hne; exact h2 (ite_eq_right hne)
  rw [← hp, map_add]
  exact add_le_add (hf p₁ (Finsupp.mem_support_iff.mp hp₁)) (hg p₂ (Finsupp.mem_support_iff.mp hp₂))

private theorem j_prod_bound {t : ℕ} {ι : Type*} (w : (ℤ × (Fin t → ℤ)) →+ ℤ) (S : Finset ι)
    (f : ι → JointLaurent t) (c : ι → ℤ) (hf : ∀ i ∈ S, ∀ p, (f i).coeff p ≠ 0 → c i ≤ w p) :
    ∀ p, (∏ i ∈ S, f i).coeff p ≠ 0 → ∑ i ∈ S, c i ≤ w p := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro p hp; rw [prod_empty, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] at hp
    have hp0 : p = 0 := by by_contra h0; exact hp (Finsupp.single_eq_of_ne h0)
    subst hp0; simp
  | insert i S hi ih =>
    intro p hp; rw [prod_insert hi] at hp; rw [sum_insert hi]
    exact j_mul_bound w (hf i (mem_insert_self i S)) (ih fun j hj ↦ hf j (mem_insert_of_mem hj)) hp

private theorem j_one_sub_bound {t : ℕ} (w : (ℤ × (Fin t → ℤ)) →+ ℤ) (k : ℤ) (b : Fin t → ℤ)
    (hq : 0 ≤ w (k, b)) {p : ℤ × (Fin t → ℤ)} (h : (1 - jMon k b).coeff p ≠ 0) : 0 ≤ w p := by
  rw [jMon, AddMonoidAlgebra.coeff_sub, sub_apply, AddMonoidAlgebra.one_def,
    AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single] at h
  by_cases hp0 : p = 0
  · subst hp0; simp
  · have hpq : p = (k, b) := by
      by_contra hne; rw [Finsupp.single_eq_of_ne hp0, Finsupp.single_eq_of_ne hne, sub_self] at h
      exact h rfl
    subst hpq; exact hq

private theorem macPProd_weight_le {t N : ℕ} (p₀ : ℤ) (q : Fin t → ℤ)
    (hp₀ : 0 ≤ p₀) (hq : ∀ s u : Fin t, s ≠ u → 0 ≤ p₀ + q s - q u) {n : ℕ} {a : Fin t → ℤ}
    (hne : (coeff n (macPProd t N)).coeff a ≠ 0) :
    ∑ s : Fin t, ∑ u ∈ Ioi s, min (q u) (q s) ≤ p₀ * (n : ℤ) + ∑ s : Fin t, q s * a s := by
  let w : (ℤ × (Fin t → ℤ)) →+ ℤ :=
    { toFun := fun p ↦ p₀ * p.1 + ∑ s : Fin t, q s * p.2 s, map_zero' := by simp,
      map_add' := fun x y ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, sum_add_distrib]; ring }
  have hjne : (jMacProd t N).coeff ((n : ℤ), a) ≠ 0 := by
    rw [coeff_jMacProd, ite_eq_left (Nat.cast_nonneg n), Int.toNat_natCast]; exact hne
  have hvand : ∀ p, (∏ s : Fin t, ∏ u ∈ Ioi s, (jZ u - jZ s)).coeff p ≠ 0 →
      ∑ s : Fin t, ∑ u ∈ Ioi s, min (q u) (q s) ≤ w p := by
    refine j_prod_bound w univ _ (fun s ↦ ∑ u ∈ Ioi s, min (q u) (q s)) fun s _ ↦
      j_prod_bound w (Ioi s) _ (fun u ↦ min (q u) (q s)) fun u _ p hp ↦ ?_
    rw [jZ, jZ, jMon, jMon, AddMonoidAlgebra.coeff_sub, sub_apply,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single] at hp
    by_cases h1 : p = (0, Pi.single u 1)
    · subst h1; simp [w, Pi.single_apply]
    · have h2 : p = (0, Pi.single s 1) := by
        by_contra hne'
        rw [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne hne', sub_self] at hp; exact hp rfl
      subst h2; simp [w, Pi.single_apply]
  have hfac : ∀ k ∈ Icc 1 N, ∀ p,
      ((1 - jX ^ k) ^ (t - 1) *
        ∏ s : Fin t, ∏ u ∈ univ.erase s, (1 - jRatio s u * jX ^ k)).coeff p ≠ 0 → 0 ≤ w p := by
    intro k hk; have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hpow : ∀ m : ℕ, ∀ p, ((1 - jX ^ k) ^ m).coeff p ≠ 0 → 0 ≤ w p := fun m ↦ by
      induction m with
      | zero => simpa using j_prod_bound w (∅ : Finset ℕ) (fun _ ↦ 1) (fun _ ↦ 0) (by simp)
      | succ m ih =>
        intro p hp; rw [pow_succ] at hp
        have hw_k : 0 ≤ w ((k : ℤ), 0) := by
          change 0 ≤ p₀ * (k : ℤ) + ∑ s : Fin t, q s * (0 : ℤ)
          simp only [mul_zero, sum_const_zero, add_zero]
          exact mul_nonneg hp₀ (Nat.cast_nonneg k)
        have h1 : ∀ r, (1 - jX ^ k).coeff r ≠ 0 → 0 ≤ w r := fun r hr ↦ by
          rw [jX_pow] at hr; exact j_one_sub_bound w (k : ℤ) 0 hw_k hr
        simpa using j_mul_bound w ih h1 hp
    have hratios : ∀ p', (∏ s : Fin t, ∏ u ∈ univ.erase s,
        (1 - jRatio s u * jX ^ k)).coeff p' ≠ 0 → 0 ≤ w p' := by
      intro p' hp'; rw [← sum_const_zero (s := (univ : Finset (Fin t)))]
      refine j_prod_bound w univ _ (fun _ ↦ 0) (fun s _ p'' hp'' ↦ ?_) p' hp'
      rw [← sum_const_zero (s := univ.erase s)]
      refine j_prod_bound w (univ.erase s) _ (fun _ ↦ 0) (fun u hu r hr ↦ ?_) p'' hp''
      rw [jRatio, jX_pow, jMon_mul, zero_add, add_zero] at hr
      refine j_one_sub_bound w (k : ℤ) (Pi.single s 1 - Pi.single u 1) ?_ hr
      have hsum : ∑ v : Fin t,
          q v * (Pi.single s (1 : ℤ) - Pi.single u (1 : ℤ) : Fin t → ℤ) v = q s - q u := by
        simp [mul_sub, sum_sub_distrib, Pi.single_apply]
      have hpk : p₀ ≤ p₀ * (k : ℤ) := le_mul_of_one_le_right hp₀ (by omega)
      have hqu := hq s u (Finset.mem_erase.mp hu).1.symm
      change 0 ≤ p₀ * (k : ℤ) +
        ∑ v : Fin t, q v * (Pi.single s (1 : ℤ) - Pi.single u (1 : ℤ) : Fin t → ℤ) v
      rw [hsum]; linarith
    intro p hp; simpa using j_mul_bound w (hpow (t - 1)) hratios hp
  rw [jMacProd] at hjne
  have hres := j_mul_bound w hvand
    (fun p hp ↦ by simpa using j_prod_bound w (Icc 1 N) _ (fun _ ↦ 0) hfac p hp) hjne
  rw [add_zero] at hres; simpa [w] using hres

private theorem sum_card_Ioi (t : ℕ) : ∑ s : Fin t, (Ioi s).card = t.choose 2 := by
  rw [sum_congr rfl fun s _ ↦ Fin.card_Ioi s, Fin.sum_univ_eq_sum_range (fun i ↦ t - 1 - i) t]
  rcases t with _ | t'
  · simp
  · simpa [Nat.choose_two_right, sum_range_id] using sum_range_reflect (fun i : ℕ ↦ i) (t' + 1)

private theorem macCoeff_sum_eq {t n : ℕ} {a : Fin t → ℤ} (h : macCoeff t n a ≠ 0) :
    ∑ s : Fin t, a s = (t.choose 2 : ℤ) := by
  rw [macCoeff, coeff_macProd_eq t le_rfl] at h
  have h1 := macPProd_weight_le 0 (fun _ ↦ 1) le_rfl (fun _ _ _ ↦ by norm_num) h
  have h2 := macPProd_weight_le 0 (fun _ ↦ -1) le_rfl (fun _ _ _ ↦ by norm_num) h
  have hcard : (∑ s : Fin t, ∑ _u ∈ Ioi s, (1 : ℤ)) = (t.choose 2 : ℤ) := by
    simp only [sum_const, nsmul_eq_mul, mul_one, ← Nat.cast_sum, sum_card_Ioi]
  simp only [min_self, zero_mul, zero_add, one_mul, neg_mul, sum_neg_distrib] at h1 h2
  rw [hcard] at h1 h2; linarith

private theorem macPProd_add_nonneg {t N : ℕ} (s0 : Fin t) {n : ℕ} {a : Fin t → ℤ}
    (h : (coeff n (macPProd t N)).coeff a ≠ 0) : 0 ≤ (n : ℤ) + a s0 := by
  have hb := macPProd_weight_le 1 (Pi.single s0 1) (by decide)
    (fun s u _ ↦ by simp only [Pi.single_apply]; split_ifs <;> omega) h
  have hmin : 0 ≤ ∑ s : Fin t, ∑ u ∈ Ioi s,
      min ((Pi.single s0 (1 : ℤ) : Fin t → ℤ) u) ((Pi.single s0 (1 : ℤ) : Fin t → ℤ) s) :=
    sum_nonneg fun s _ ↦ sum_nonneg fun u _ ↦
      le_min (by simp only [Pi.single_apply]; split_ifs <;> omega)
        (by simp only [Pi.single_apply]; split_ifs <;> omega)
  rw [one_mul, show ∑ s : Fin t, (Pi.single s0 (1 : ℤ) : Fin t → ℤ) s * a s = a s0 by
    simp [Pi.single_apply]] at hb; linarith

private theorem macCoeff_add_nonneg {t n : ℕ} {a : Fin t → ℤ} (h : macCoeff t n a ≠ 0)
    (s : Fin t) : 0 ≤ (n : ℤ) + a s := by
  rw [macCoeff, coeff_macProd_eq t le_rfl] at h; exact macPProd_add_nonneg s h

private theorem prod_Icc_shift {R : Type*} [CommRing R] (g : ℕ → R) (M : ℕ) :
    g 1 * ∏ k ∈ Icc 1 M, g (k + 1) = (∏ k ∈ Icc 1 M, g k) * g (M + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show Icc 1 (M + 1) = insert (M + 1) (Icc 1 M) by
      ext k; simp only [mem_Icc, mem_insert]; omega, prod_insert (by simp), prod_insert (by simp)]
    linear_combination g (M + 2) * ih

private theorem jShift_pair_identity {t : ℕ} (s0 u : Fin t) (hu : u ≠ s0) (N : ℕ) :
    jShift s0 ((jZ u - jZ s0) * ∏ k ∈ Icc 1 N,
        ((1 - jRatio s0 u * jX ^ k) * (1 - jRatio u s0 * jX ^ k))) * (1 - jRatio u s0 * jX ^ N) =
      (-(jRatio u s0)) * ((jZ u - jZ s0) * ∏ k ∈ Icc 1 N,
        ((1 - jRatio s0 u * jX ^ k) * (1 - jRatio u s0 * jX ^ k))) *
        (1 - jRatio s0 u * jX ^ (N + 1)) := by
  have h1 : jShift s0 (jZ u - jZ s0) = jZ u * (1 - jRatio s0 u * jX) := by
    rw [map_sub, jZ, jZ, jShift_jMon, jShift_jMon, Pi.single_eq_of_ne hu.symm, Pi.single_eq_same,
      add_zero, zero_add, mul_sub, mul_one, jRatio, jX, jMon_mul, jMon_mul]; congr 1; simp [jMon]
  have h2 : ∀ k : ℕ, jShift s0 (1 - jRatio s0 u * jX ^ k) = 1 - jRatio s0 u * jX ^ (k + 1) := by
    intro k; rw [map_sub, map_one, map_mul, jX_pow, jRatio, jShift_jMon, jShift_jMon, Pi.sub_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne hu.symm, sub_zero, zero_add, Pi.zero_apply, add_zero,
      jX_pow, jMon_mul, jMon_mul]; congr 2; simp [add_comm]
  have h3 : ∀ k : ℕ, 1 ≤ k →
      jShift s0 (1 - jRatio u s0 * jX ^ k) = 1 - jRatio u s0 * jX ^ (k - 1) := fun k hk ↦ by
    rw [map_sub, map_one, map_mul, jX_pow, jRatio, jShift_jMon, jShift_jMon, Pi.sub_apply,
      Pi.single_eq_of_ne hu.symm, Pi.single_eq_same, zero_sub, zero_add, Pi.zero_apply, add_zero,
      jX_pow, jMon_mul, jMon_mul]; congr 2; simp only [zero_add]; omega
  have hA := prod_Icc_shift (fun k ↦ 1 - jRatio s0 u * jX ^ k) N; rw [pow_one] at hA
  have hB := (prod_Icc_shift (fun k ↦ 1 - jRatio u s0 * jX ^ (k - 1)) N).symm
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.add_sub_cancel] at hB
  have hzu : jZ u * (1 - jRatio u s0) = -(jRatio u s0) * (jZ u - jZ s0) := by
    have hprod_eq : jRatio u s0 * jZ s0 = jZ u := by rw [jRatio, jZ, jZ, jMon_mul]; congr 1; simp
    linear_combination -hprod_eq
  rw [prod_mul_distrib, map_mul, map_mul, map_prod, map_prod, h1, prod_congr rfl fun k _ ↦ h2 k,
    prod_congr rfl fun k hk ↦ h3 k (mem_Icc.mp hk).1]
  set A := ∏ k ∈ Icc 1 N, (1 - jRatio s0 u * jX ^ k)
  set B := ∏ k ∈ Icc 1 N, (1 - jRatio u s0 * jX ^ k)
  set A' := ∏ k ∈ Icc 1 N, (1 - jRatio s0 u * jX ^ (k + 1))
  set B' := ∏ k ∈ Icc 1 N, (1 - jRatio u s0 * jX ^ (k - 1))
  calc jZ u * (1 - jRatio s0 u * jX) * (A' * B') * (1 - jRatio u s0 * jX ^ N)
      = jZ u * ((1 - jRatio s0 u * jX) * A') * (B' * (1 - jRatio u s0 * jX ^ N)) := by ring
    _ = jZ u * (A * (1 - jRatio s0 u * jX ^ (N + 1))) * ((1 - jRatio u s0) * B) := by rw [hA, hB]
    _ = (jZ u * (1 - jRatio u s0)) * (A * B) * (1 - jRatio s0 u * jX ^ (N + 1)) := by ring
    _ = -(jRatio u s0) * ((jZ u - jZ s0) * (A * B)) * (1 - jRatio s0 u * jX ^ (N + 1)) := by
        rw [hzu]; ring

private theorem jMacProd_shift_eq {t : ℕ} (ht : 1 ≤ t) (N : ℕ) :
    let s0 : Fin t := ⟨0, ht⟩
    let δ : Fin t → ℤ := fun u ↦ if u = s0 then -((t - 1 : ℕ) : ℤ) else 1
    jShift s0 (jMacProd t N) * (∏ u ∈ univ.erase s0, (1 - jRatio u s0 * jX ^ N)) =
      ((-1 : ℂ) ^ (t - 1) • jMon 0 δ) * jMacProd t N *
        (∏ u ∈ univ.erase s0, (1 - jRatio s0 u * jX ^ (N + 1))) := by
  intro s0 δ
  have hS0 : Ioi s0 = univ.erase s0 := by
    ext u; simp only [mem_Ioi, Finset.mem_erase, mem_univ, and_true, Fin.lt_def, ne_eq,
      Fin.ext_iff, s0]; omega
  set pairPart : JointLaurent t := ∏ u ∈ univ.erase s0,
    ((jZ u - jZ s0) * ∏ k ∈ Icc 1 N, ((1 - jRatio s0 u * jX ^ k) * (1 - jRatio u s0 * jX ^ k)))
  set invPart : JointLaurent t := (∏ s ∈ univ.erase s0, ∏ u ∈ Ioi s, (jZ u - jZ s)) *
    ∏ k ∈ Icc 1 N, ((1 - jX ^ k) ^ (t - 1) *
      ∏ s ∈ univ.erase s0, ∏ u ∈ (univ.erase s).erase s0, (1 - jRatio s u * jX ^ k))
  have hdecomp : jMacProd t N = pairPart * invPart := by
    rw [jMacProd, ← mul_prod_erase univ _ (mem_univ s0), hS0]
    have hfac : ∀ k : ℕ, (1 - jX ^ k) ^ (t - 1) *
        (∏ s : Fin t, ∏ u ∈ univ.erase s, (1 - jRatio s u * jX ^ k)) =
        (∏ u ∈ univ.erase s0, ((1 - jRatio s0 u * jX ^ k) * (1 - jRatio u s0 * jX ^ k))) *
        ((1 - jX ^ k) ^ (t - 1) *
          ∏ s ∈ univ.erase s0, ∏ u ∈ (univ.erase s).erase s0, (1 - jRatio s u * jX ^ k)) := by
      intro k; rw [← mul_prod_erase univ _ (mem_univ s0)]
      have hrest : ∏ s ∈ univ.erase s0, ∏ u ∈ univ.erase s, (1 - jRatio s u * jX ^ k) =
          (∏ u ∈ univ.erase s0, (1 - jRatio u s0 * jX ^ k)) *
          ∏ s ∈ univ.erase s0, ∏ u ∈ (univ.erase s).erase s0, (1 - jRatio s u * jX ^ k) := by
        rw [← prod_mul_distrib]; refine prod_congr rfl fun s hs ↦ (mul_prod_erase _ _
          (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hs).1.symm, mem_univ _⟩)).symm
      rw [hrest, prod_mul_distrib]; ring
    rw [prod_congr rfl fun k _ ↦ hfac k, prod_mul_distrib, prod_comm,
      show pairPart = (∏ u ∈ univ.erase s0, (jZ u - jZ s0)) * ∏ u ∈ univ.erase s0,
        ∏ k ∈ Icc 1 N, ((1 - jRatio s0 u * jX ^ k) * (1 - jRatio u s0 * jX ^ k))
        from prod_mul_distrib]
    dsimp only [invPart]; ring
  have hinv_fix : jShift s0 invPart = invPart := by
    have hZ : ∀ s : Fin t, s ≠ s0 → jShift s0 (jZ s) = jZ s := fun s hs ↦ by
      rw [jZ, jShift_jMon, Pi.single_eq_of_ne hs.symm, add_zero]
    have hX : jShift s0 (jX (t := t)) = jX := by rw [jX, jShift_jMon]; simp
    have hR : ∀ s u : Fin t, s ≠ s0 → u ≠ s0 → jShift s0 (jRatio s u) = jRatio s u :=
      fun s u hs hu ↦ by
        rw [jRatio, jShift_jMon, Pi.sub_apply, Pi.single_eq_of_ne hs.symm,
          Pi.single_eq_of_ne hu.symm, sub_self, add_zero]
    dsimp only [invPart]; rw [map_mul, map_prod, map_prod]; congr 1
    · refine prod_congr rfl fun s hs ↦ ?_; rw [map_prod]; refine prod_congr rfl fun u hu ↦ ?_
      have hune : u ≠ s0 := fun h ↦ by
        subst h; exact absurd (mem_Ioi.mp hu) (by simp [Fin.lt_def, s0])
      rw [map_sub, hZ u hune, hZ s (Finset.mem_erase.mp hs).1]
    · refine prod_congr rfl fun k _ ↦ ?_
      rw [map_mul, map_pow, map_sub, map_one, map_pow, hX, map_prod]; congr 1
      refine prod_congr rfl fun s hs ↦ ?_; rw [map_prod]; refine prod_congr rfl fun u hu ↦ ?_
      rw [map_sub, map_one, map_mul, map_pow,
        hR s u (Finset.mem_erase.mp hs).1 (Finset.mem_erase.mp hu).1, hX]
  have hpair_shift : jShift s0 pairPart * (∏ u ∈ univ.erase s0, (1 - jRatio u s0 * jX ^ N)) =
      (∏ u ∈ univ.erase s0, -(jRatio u s0)) * pairPart *
      (∏ u ∈ univ.erase s0, (1 - jRatio s0 u * jX ^ (N + 1))) := by
    dsimp only [pairPart]; rw [map_prod, ← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun u hu ↦ jShift_pair_identity s0 u (Finset.mem_erase.mp hu).1 N
  have hneg_prod : ∏ u ∈ univ.erase s0, -(jRatio u s0) = (-1 : ℂ) ^ (t - 1) • jMon 0 δ := by
    have hcard : (univ.erase s0).card = t - 1 := by rw [card_erase_of_mem (mem_univ s0), card_fin]
    have hrat_prod : ∏ u ∈ univ.erase s0, jRatio u s0 = jMon 0 δ := by
      rw [show (∏ u ∈ univ.erase s0, jRatio u s0) = AddMonoidAlgebra.single
          (∑ u ∈ univ.erase s0, ((0 : ℤ), Pi.single u (1 : ℤ) - Pi.single s0 1))
          (∏ _u ∈ univ.erase s0, (1 : ℂ)) from AddMonoidAlgebra.prod_single (univ.erase s0) _ _,
        prod_const_one, jMon]; congr 1; ext
      · rw [Prod.fst_sum]; simp
      · rename_i v; simp only [Prod.snd_sum, Finset.sum_apply, Pi.sub_apply, Pi.single_apply, δ]
        rw [sum_sub_distrib]; by_cases hv : v = s0
        · subst hv; simp [sum_const, hcard]
        · have hvmem : v ∈ univ.erase s0 := Finset.mem_erase.mpr ⟨hv, mem_univ _⟩
          rw [sum_eq_single v (fun u _ huv ↦ ite_eq_right huv.symm) (fun h ↦ (h hvmem).elim),
            ite_eq_left rfl, ite_eq_right hv, ite_eq_right hv]; simp
    have hsmul : ∀ m : ℕ, (-1 : JointLaurent t) ^ m * jMon 0 δ = (-1 : ℂ) ^ m • jMon 0 δ := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', pow_succ', mul_assoc, ih, neg_one_mul, neg_one_mul, neg_smul]
    rw [prod_neg, hcard, hrat_prod, hsmul]
  rw [hdecomp, map_mul, hinv_fix]
  calc jShift s0 pairPart * invPart * (∏ u ∈ univ.erase s0, (1 - jRatio u s0 * jX ^ N))
      = (jShift s0 pairPart * ∏ u ∈ univ.erase s0, (1 - jRatio u s0 * jX ^ N)) * invPart := by ring
    _ = ((∏ u ∈ univ.erase s0, -(jRatio u s0)) * pairPart *
          ∏ u ∈ univ.erase s0, (1 - jRatio s0 u * jX ^ (N + 1))) * invPart := by rw [hpair_shift]
    _ = ((-1 : ℂ) ^ (t - 1) • jMon 0 δ) * (pairPart * invPart) *
          ∏ u ∈ univ.erase s0, (1 - jRatio s0 u * jX ^ (N + 1)) := by rw [hneg_prod]; ring

private theorem joint_coeff_mul_prod_one_sub_eq {t : ℕ} {ι : Type*} (S : Finset ι)
    (g : ι → Fin t → ℤ) (M : ℕ) (f : JointLaurent t)
    (hf : ∀ k a, f.coeff (k, a) ≠ 0 → 0 ≤ k) {k : ℤ} (hk : k < M) (a : Fin t → ℤ) :
    (f * ∏ i ∈ S, (1 - jMon 0 (g i) * jX ^ M)).coeff (k, a) = f.coeff (k, a) := by
  classical
  have hstep : ∀ (h : JointLaurent t) (b : Fin t → ℤ),
      (∀ k' a', h.coeff (k', a') ≠ 0 → 0 ≤ k') →
      (∀ k' a', (h * (1 - jMon 0 b * jX ^ M)).coeff (k', a') ≠ 0 → 0 ≤ k') ∧
      (∀ k' < (M : ℤ), ∀ a', (h * (1 - jMon 0 b * jX ^ M)).coeff (k', a') = h.coeff (k', a')) := by
    intro h b hh
    have hsub : ∀ k' a', (h * (1 - jMon 0 b * jX ^ M)).coeff (k', a') =
        h.coeff (k', a') - h.coeff (k' - M, a' - b) := fun k' a' ↦ by
      rw [mul_sub, mul_one, AddMonoidAlgebra.coeff_sub, sub_apply, jX_pow, jMon_mul,
        zero_add, add_zero, mul_comm h, jMon_mul_coeff]
    refine ⟨fun k' a' hne ↦ ?_, fun k' hk' a' ↦ ?_⟩
    · rw [hsub] at hne; by_cases h1 : h.coeff (k', a') ≠ 0
      · exact hh k' a' h1
      · have h1' : h.coeff (k', a') = 0 := by tauto
        rw [h1', zero_sub, neg_ne_zero] at hne; have := hh (k' - M) (a' - b) hne; omega
    · rw [hsub, show h.coeff (k' - M, a' - b) = 0 by
        by_contra hne; have := hh (k' - M) (a' - b) hne; omega, sub_zero]
  suffices ∀ S' : Finset ι,
      (∀ k' a', (f * ∏ i ∈ S', (1 - jMon 0 (g i) * jX ^ M)).coeff (k', a') ≠ 0 → 0 ≤ k') ∧
      (∀ k' < (M : ℤ), ∀ a',
        (f * ∏ i ∈ S', (1 - jMon 0 (g i) * jX ^ M)).coeff (k', a') = f.coeff (k', a')) from
    (this S).2 k hk a
  intro S'; induction S' using Finset.induction_on with
  | empty => exact ⟨fun k' a' h ↦ hf k' a' (by simpa using h), fun _ _ _ ↦ by simp⟩
  | insert i S' hi ih =>
    rw [prod_insert hi, mul_comm (1 - _), ← mul_assoc]
    have hs := hstep (f * ∏ j ∈ S', (1 - jMon 0 (g j) * jX ^ M)) (g i) ih.1
    exact ⟨hs.1, fun k' hk' a' ↦ by rw [hs.2 k' hk' a', ih.2 k' hk' a']⟩

private theorem macCoeff_shift_zero {t : ℕ} (ht : 1 ≤ t) (n : ℕ) (a : Fin t → ℤ) :
    let s0 : Fin t := ⟨0, ht⟩
    let δ : Fin t → ℤ := fun u ↦ if u = s0 then -((t - 1 : ℕ) : ℤ) else 1
    (if 0 ≤ (n : ℤ) - a s0 then macCoeff t ((n : ℤ) - a s0).toNat a else 0) =
      (-1 : ℂ) ^ (t - 1) * macCoeff t n (a - δ) := by
  intro s0 δ; set N : ℕ := max n ((n : ℤ) - a s0).toNat + 1
  have hid := congrArg (fun f : JointLaurent t ↦ f.coeff ((n : ℤ), a)) (jMacProd_shift_eq ht N)
  have hnonneg_P : ∀ k' a', (jMacProd t N).coeff (k', a') ≠ 0 → 0 ≤ k' := fun k' a' hne ↦ by
    rw [coeff_jMacProd] at hne; by_contra hlt; exact hne (ite_eq_right hlt)
  have hnonneg_shift : ∀ k' a', (jShift s0 (jMacProd t N)).coeff (k', a') ≠ 0 → 0 ≤ k' := by
    intro k' a' hne; rw [jShift_coeff, coeff_jMacProd] at hne; by_cases h0 : 0 ≤ k' - a' s0
    · rw [ite_eq_left h0] at hne; have := macPProd_add_nonneg s0 hne; omega
    · exact (hne (ite_eq_right h0)).elim
  have hnonneg_rhs : ∀ k' a',
      (((-1 : ℂ) ^ (t - 1) • jMon 0 δ) * jMacProd t N).coeff (k', a') ≠ 0 → 0 ≤ k' := by
    intro k' a' hne
    rw [smul_mul_assoc, AddMonoidAlgebra.coeff_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      jMon_mul_coeff, sub_zero] at hne
    exact hnonneg_P k' (a' - δ) (right_ne_zero_of_mul hne)
  have hL := joint_coeff_mul_prod_one_sub_eq (univ.erase s0)
    (fun u ↦ Pi.single u 1 - Pi.single s0 1) N (jShift s0 (jMacProd t N)) hnonneg_shift
    (by omega : (n : ℤ) < N) a
  have hR := joint_coeff_mul_prod_one_sub_eq (univ.erase s0)
    (fun u ↦ Pi.single s0 1 - Pi.single u 1) (N + 1)
    (((-1 : ℂ) ^ (t - 1) • jMon 0 δ) * jMacProd t N) hnonneg_rhs
    (by omega : (n : ℤ) < ((N + 1 : ℕ) : ℤ)) a
  change (jShift s0 (jMacProd t N) *
      ∏ u ∈ univ.erase s0, (1 - jMon 0 (Pi.single u 1 - Pi.single s0 1) * jX ^ N)).coeff
        ((n : ℤ), a) =
      (((-1 : ℂ) ^ (t - 1) • jMon 0 δ) * jMacProd t N *
      ∏ u ∈ univ.erase s0,
        (1 - jMon 0 (Pi.single s0 1 - Pi.single u 1) * jX ^ (N + 1))).coeff ((n : ℤ), a) at hid
  rw [hL, hR, jShift_coeff, coeff_jMacProd, smul_mul_assoc, AddMonoidAlgebra.coeff_smul,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, jMon_mul_coeff, sub_zero, coeff_jMacProd,
    ite_eq_left (Nat.cast_nonneg n), Int.toNat_natCast, ← coeff_macProd_eq t (by omega : n ≤ N)]
    at hid
  rw [macCoeff, macCoeff, ← hid]; split_ifs with h0
  · rw [coeff_macProd_eq t (by omega : ((n : ℤ) - a s0).toNat ≤ N)]
  · rfl

private theorem macCoeff_shift_index {t : ℕ} (s : Fin t) (n : ℕ) (a : Fin t → ℤ) :
    let δs : Fin t → ℤ := fun u ↦ if u = s then -((t - 1 : ℕ) : ℤ) else 1
    (if 0 ≤ (n : ℤ) - a s then macCoeff t ((n : ℤ) - a s).toNat a else 0) =
      (-1 : ℂ) ^ (t - 1) * macCoeff t n (a - δs) := by
  intro δs; have ht : 1 ≤ t := Fin.pos s
  let s0 : Fin t := ⟨0, ht⟩; let σ : Perm (Fin t) := swap s0 s
  have h0 := macCoeff_shift_zero ht n (a ∘ σ); dsimp only at h0
  have hδ_comp : ((a - δs) ∘ σ) = a ∘ σ - (fun u ↦ if u = s0 then -((t - 1 : ℕ) : ℤ) else 1) := by
    ext u; simp only [Function.comp_apply, Pi.sub_apply, δs, σ]; by_cases hu : u = s0
    · subst hu; simp
    · have hne : swap s0 s u ≠ s := fun h ↦ hu (by simpa using congrArg (swap s0 s) h)
      rw [ite_eq_right hne, ite_eq_right hu]
  rw [show (a ∘ σ) s0 = a s by simp [σ], ← hδ_comp, macCoeff_comp_perm σ (a - δs)] at h0
  have hsign_ne : (Perm.sign σ : ℂ) ≠ 0 := by
    rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
  by_cases hnonneg : 0 ≤ (n : ℤ) - a s
  · rw [ite_eq_left hnonneg] at h0 ⊢; rw [macCoeff_comp_perm σ a] at h0
    exact mul_left_cancel₀ hsign_ne (by linear_combination h0)
  · rw [ite_eq_right hnonneg] at h0 ⊢
    exact (mul_eq_zero.mp (by linear_combination -h0 :
      (Perm.sign σ : ℂ) * ((-1 : ℂ) ^ (t - 1) * macCoeff t n (a - δs)) = 0)).resolve_left
      hsign_ne |>.symm

private theorem macCoeff_transfer {t : ℕ} (s u : Fin t) (hsu : s ≠ u) (n : ℕ) (a : Fin t → ℤ) :
    let b : Fin t → ℤ := a + (t : ℤ) • Pi.single s 1 - (t : ℤ) • Pi.single u 1
    let m : ℤ := (n : ℤ) + a s - a u + t
    (if 0 ≤ m then macCoeff t m.toNat b else 0) = macCoeff t n a := by
  intro b m; have ht : 1 ≤ t := Fin.pos s
  let δs : Fin t → ℤ := fun v ↦ if v = s then -((t - 1 : ℕ) : ℤ) else 1
  let δu : Fin t → ℤ := fun v ↦ if v = u then -((t - 1 : ℕ) : ℤ) else 1
  have hb_eq : b - δu = a - δs := by
    ext v
    simp only [b, δs, δu, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hvs : v = s
    · subst hvs; rw [ite_eq_left rfl, ite_eq_right hsu, ite_eq_right hsu, ite_eq_left rfl]; omega
    · by_cases hvu : v = u
      · subst hvu; rw [ite_eq_right hvs, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hvs]; omega
      · rw [ite_eq_right hvs, ite_eq_right hvu, ite_eq_right hvu, ite_eq_right hvs]; ring
  have hbs : b u = a u - t := by simp [b, hsu.symm]
  by_cases hns : 0 ≤ (n : ℤ) + a s
  · set n1 : ℕ := ((n : ℤ) + a s).toNat
    have hn1_cast : (n1 : ℤ) = (n : ℤ) + a s := Int.toNat_of_nonneg hns
    have hstep_s := macCoeff_shift_index s n1 a; dsimp only at hstep_s
    rw [show (n1 : ℤ) - a s = n by omega, ite_eq_left (Nat.cast_nonneg n), Int.toNat_natCast]
      at hstep_s
    have hstep_u := macCoeff_shift_index u n1 b; dsimp only at hstep_u
    rw [show (n1 : ℤ) - b u = m by dsimp only [m]; rw [hn1_cast, hbs]; omega, hb_eq] at hstep_u
    rw [hstep_u, ← hstep_s]
  · have hzero : macCoeff t n a = 0 := by by_contra hne; exact hns (macCoeff_add_nonneg hne s)
    rw [hzero]; split_ifs with hm
    · by_contra hne; have hnonneg_b := macCoeff_add_nonneg hne u
      rw [Int.toNat_of_nonneg hm, hbs] at hnonneg_b
      exact hns (by dsimp only [m] at hnonneg_b; omega)
    · rfl

private theorem macCoeff_eq_zero_of_mod_eq {t : ℕ} {s u : Fin t} (hsu : s ≠ u)
    (n : ℕ) (a : Fin t → ℤ) (hmod : a s ≡ a u [ZMOD (t : ℤ)]) : macCoeff t n a = 0 := by
  obtain ⟨k, hk⟩ : (t : ℤ) ∣ a u - a s := Int.modEq_iff_dvd.mp hmod
  suffices ∀ d : ℕ, ∀ (s u : Fin t) (_ : s ≠ u) (n : ℕ) (a : Fin t → ℤ),
      (∃ k : ℤ, a u - a s = (t : ℤ) * k ∧ k.natAbs = d) → macCoeff t n a = 0 from
    this k.natAbs s u hsu n a ⟨k, hk, rfl⟩
  intro d; induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro s u hsu n a ⟨k, hk, hd⟩
    have hpos_step : ∀ (s u : Fin t) (hsu : s ≠ u) (k : ℤ), 0 < k →
        a u - a s = (t : ℤ) * k → k.natAbs = d → macCoeff t n a = 0 := by
      intro s u hsu k hk_pos hk hd; by_cases hk1 : k = 1
      · have hdiff : a u - a s = (t : ℤ) := by rw [hk1] at hk; linarith
        have hb_swap : (a + (t : ℤ) • Pi.single s 1 - (t : ℤ) • Pi.single u 1) = a ∘ swap s u := by
          ext v; by_cases hvs : v = s
          · subst hvs; simp [hsu]; omega
          · by_cases hvu : v = u
            · subst hvu; simp [hvs]; omega
            · simp [hvs, hvu, Equiv.swap_apply_of_ne_of_ne hvs hvu]
        have hswap : macCoeff t n (a ∘ swap s u) = -macCoeff t n a := by
          simpa [Perm.sign_swap hsu] using macCoeff_comp_perm (t := t) (n := n) (swap s u) a
        have htr := macCoeff_transfer s u hsu n a; dsimp only at htr
        rw [ite_eq_left (by omega), show ((n : ℤ) + a s - a u + t).toNat = n by omega, hb_swap,
          hswap] at htr
        exact (mul_eq_zero.mp
          (by linear_combination -htr : (2 : ℂ) * macCoeff t n a = 0)).resolve_left two_ne_zero
      · rw [← macCoeff_transfer s u hsu n a]; split_ifs with hm
        · refine ih (k - 2).natAbs (by omega) s u hsu _ _ ⟨k - 2, ?_, rfl⟩
          simp [hsu, hsu.symm]; linarith
        · rfl
    by_cases hk0 : k = 0
    · exact macCoeff_eq_zero_of_eq hsu (by rw [hk0, mul_zero] at hk; omega)
    · rcases lt_or_gt_of_ne hk0 with hk_neg | hk_pos
      · exact hpos_step u s hsu.symm (-k) (by omega) (by linarith) (by omega)
      · exact hpos_step s u hsu k hk_pos hk hd

private theorem exists_pos_of_sum_zero {t : ℕ} {e : Fin t → ℤ} (he : ∑ s, e s = 0)
    {s₀ : Fin t} (hs₀ : e s₀ ≠ 0) : ∃ u : Fin t, 0 < e u := by
  by_contra h; have hle : ∀ v, e v ≤ 0 := fun v ↦ le_of_not_gt fun hv ↦ h ⟨v, hv⟩
  have : ∑ r, e r < 0 := by
    simpa using sum_lt_sum (fun r _ ↦ hle r) ⟨s₀, mem_univ s₀, lt_of_le_of_ne (hle s₀) hs₀⟩
  omega

private theorem macCoeff_of_zeroSum {t : ℕ} (n : ℕ) (d : Fin t → ℤ) (hsum : ∑ s : Fin t, d s = 0) :
    macCoeff t n (fun s ↦ (s.val : ℤ) + (t : ℤ) * d s) =
      if dysonWeight t d ≤ n then
        macCoeff t ((n : ℤ) - dysonWeight t d).toNat (fun s ↦ (s.val : ℤ)) else 0 := by
  suffices ∀ M : ℕ, ∀ (n : ℕ) (d : Fin t → ℤ),
      ∑ s : Fin t, d s = 0 → ∑ s : Fin t, (d s).natAbs = M →
      macCoeff t n (fun s ↦ (s.val : ℤ) + (t : ℤ) * d s) =
        if dysonWeight t d ≤ n then
          macCoeff t ((n : ℤ) - dysonWeight t d).toNat (fun s ↦ (s.val : ℤ)) else 0 from
    this (∑ s : Fin t, (d s).natAbs) n d hsum rfl
  intro M; induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro n d hsum hM; by_cases hd0 : ∀ s : Fin t, d s = 0
    · have hdeq : d = 0 := funext hd0; subst hdeq; simp [dysonWeight_zero]
    · obtain ⟨s₀, hs₀⟩ : ∃ s, d s ≠ 0 := by
        by_contra h; exact hd0 fun s ↦ by by_contra hs; exact h ⟨s, hs⟩
      obtain ⟨u, hu⟩ := exists_pos_of_sum_zero hsum hs₀
      obtain ⟨s, hs⟩ : ∃ s : Fin t, 0 < (-d) s :=
        exists_pos_of_sum_zero (by simp [sum_neg_distrib, hsum]) (s₀ := s₀) (by simp [hs₀])
      simp only [Pi.neg_apply, Left.neg_pos_iff] at hs
      have hsu : s ≠ u := fun h ↦ by subst h; omega
      let d' : Fin t → ℤ := d + Pi.single s 1 - Pi.single u 1
      have hsum' : ∑ v : Fin t, d' v = 0 := by
        simp [d', sum_sub_distrib, sum_add_distrib, Pi.single_apply, hsum]
      have hM' : ∑ v : Fin t, (d' v).natAbs < M := by
        rw [← hM]; refine sum_lt_sum (fun v _ ↦ ?_) ⟨s, mem_univ s, by simp [d', hsu]; omega⟩
        by_cases hvs : v = s
        · subst hvs; simp [d', hsu]; omega
        · by_cases hvu : v = u
          · subst hvu; simp [d', hvs]; omega
          · simp [d', hvs, hvu]
      have ha_eq : (fun v : Fin t ↦ (v.val : ℤ) + (t : ℤ) * d' v) =
          (fun v : Fin t ↦ (v.val : ℤ) + (t : ℤ) * d v) +
            (t : ℤ) • Pi.single s 1 - (t : ℤ) • Pi.single u 1 := by
        ext v; dsimp only [d']
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]; ring
      have hw_diff : dysonWeight t d' = dysonWeight t d +
          (((s.val : ℤ) + (t : ℤ) * d s) - ((u.val : ℤ) + (t : ℤ) * d u) + t) := by
        have h2w : ∀ e : Fin t → ℤ, 2 * dysonWeight t e =
            ∑ v : Fin t, ((t : ℤ) * (e v * (e v - 1)) + 2 * (v.val : ℤ) * e v) := fun e ↦ by
          rw [dysonWeight_def, mul_sum]; exact sum_congr rfl fun v _ ↦ by
            linear_combination (t : ℤ) * two_mul_ediv_two_mul_sub_one (e v)
        have h2 : 2 * dysonWeight t d' - 2 * dysonWeight t d =
            2 * (((s.val : ℤ) + (t : ℤ) * d s) - ((u.val : ℤ) + (t : ℤ) * d u) + t) := by
          rw [h2w d', h2w d, ← sum_sub_distrib]
          have hterm : ∀ v : Fin t,
              ((t : ℤ) * (d' v * (d' v - 1)) + 2 * (v.val : ℤ) * d' v) -
              ((t : ℤ) * (d v * (d v - 1)) + 2 * (v.val : ℤ) * d v) =
              (if v = s then 2 * ((s.val : ℤ) + (t : ℤ) * d s) else 0) +
              (if v = u then -2 * ((u.val : ℤ) + (t : ℤ) * d u - t) else 0) := fun v ↦ by
            by_cases hvs : v = s
            · subst hvs; simp [d', hsu]; ring
            · by_cases hvu : v = u
              · subst hvu; simp [d', hvs]; ring
              · simp [d', hvs, hvu]
          rw [sum_congr rfl fun v _ ↦ hterm v, sum_add_distrib]
          simp only [sum_ite_eq', mem_univ, ite_true]; ring
        omega
      have htr := macCoeff_transfer s u hsu n (fun v ↦ (v.val : ℤ) + (t : ℤ) * d v)
      dsimp only at htr; rw [← ha_eq] at htr; rw [← htr]
      have hw'_nonneg : 0 ≤ dysonWeight t d' := dysonWeight_nonneg t d'
      set m : ℤ := (n : ℤ) + ((s.val : ℤ) + (t : ℤ) * d s) - ((u.val : ℤ) + (t : ℤ) * d u) + t
      by_cases hm : 0 ≤ m
      · rw [ite_eq_left hm, ih _ hM' m.toNat d' hsum' rfl, Int.toNat_of_nonneg hm,
          show m - dysonWeight t d' = (n : ℤ) - dysonWeight t d by omega]
        by_cases hle : dysonWeight t d ≤ n
        · rw [ite_eq_left (by omega), ite_eq_left hle]
        · rw [ite_eq_right (by omega), ite_eq_right hle]
      · rw [ite_eq_right hm, ite_eq_right (by omega : ¬ dysonWeight t d ≤ n)]

private theorem macCoeff_exists_rep_of_ne_zero {t n : ℕ} {a : Fin t → ℤ}
    (hne : macCoeff t n a ≠ 0) :
    ∃ (d : Fin t → ℤ) (σ : Perm (Fin t)),
      ∑ s : Fin t, d s = 0 ∧ (∀ s : Fin t, a (σ s) = (s.val : ℤ) + (t : ℤ) * d s) ∧
      dysonWeight t d ≤ n := by
  have hsum_a : ∑ s : Fin t, a s = (t.choose 2 : ℤ) := macCoeff_sum_eq hne
  by_cases ht0 : t = 0
  · subst ht0; exact ⟨0, Equiv.refl _, by simp, fun s ↦ Fin.elim0 s, by
      rw [dysonWeight_zero]; exact Nat.cast_nonneg _⟩
  · have ht : 0 < t := Nat.pos_of_ne_zero ht0
    let r : Fin t → Fin t := fun s ↦ ⟨(a s % (t : ℤ)).toNat, by
      have h1 := Int.emod_nonneg (a s) (by omega : (t : ℤ) ≠ 0)
      have h2 := Int.emod_lt_of_pos (a s) (by omega : (0 : ℤ) < t); omega⟩
    have hr_inj : Function.Injective r := by
      intro s u hru; by_contra hsu
      have h1 := Int.emod_nonneg (a s) (by omega : (t : ℤ) ≠ 0)
      have h2 := Int.emod_nonneg (a u) (by omega : (t : ℤ) ≠ 0)
      have hval : (r s).val = (r u).val := congrArg Fin.val hru; dsimp only [r] at hval
      exact hne (macCoeff_eq_zero_of_mod_eq hsu n a (by rw [Int.ModEq]; omega))
    let τ : Perm (Fin t) := Equiv.ofBijective r (Finite.injective_iff_bijective.mp hr_inj)
    let σ : Perm (Fin t) := τ.symm
    let d : Fin t → ℤ := fun s ↦ (a (σ s) - (s.val : ℤ)) / (t : ℤ)
    have hdiv : ∀ s : Fin t, (s.val : ℤ) + (t : ℤ) * d s = a (σ s) := fun s ↦ by
      have hval : (r (σ s)).val = s.val := congrArg Fin.val (τ.apply_symm_apply s)
      dsimp only [r] at hval
      have h1 := Int.emod_nonneg (a (σ s)) (by omega : (t : ℤ) ≠ 0)
      have hlt_s : (s.val : ℤ) < t := by exact_mod_cast s.isLt
      have hdvd : (t : ℤ) ∣ a (σ s) - (s.val : ℤ) := Int.dvd_of_emod_eq_zero (by
        rw [Int.sub_emod, show a (σ s) % (t : ℤ) = (s.val : ℤ) by omega,
          Int.emod_eq_of_lt (Nat.cast_nonneg _) hlt_s, sub_self, Int.zero_emod])
      dsimp only [d]; linarith [Int.mul_ediv_cancel' hdvd]
    have hsum_d : ∑ s : Fin t, d s = 0 := by
      have hsum_id : (∑ s : Fin t, (s.val : ℤ)) = (t.choose 2 : ℤ) := by
        rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) t, sum_range_id,
          Nat.choose_two_right]
      have hmul_sum : (t : ℤ) * ∑ s : Fin t, d s = 0 := by
        rw [mul_sum]
        have : ∑ s : Fin t, ((s.val : ℤ) + (t : ℤ) * d s) = ∑ s : Fin t, a (σ s) :=
          sum_congr rfl fun s _ ↦ hdiv s
        rw [sum_add_distrib, hsum_id, Equiv.sum_comp σ a, hsum_a] at this; linarith
      exact (mul_eq_zero.mp hmul_sum).resolve_left (by omega)
    have hw_le : dysonWeight t d ≤ n := by
      by_contra hgt; have hperm := macCoeff_comp_perm (t := t) (n := n) σ a
      rw [show a ∘ σ = fun s ↦ (s.val : ℤ) + (t : ℤ) * d s from funext fun s ↦ (hdiv s).symm,
        macCoeff_of_zeroSum n d hsum_d, ite_eq_right hgt] at hperm
      have hsign_ne : (Perm.sign σ : ℂ) ≠ 0 := by
        rcases Int.units_eq_one_or (Perm.sign σ) with hs | hs <;> simp [hs]
      exact hne ((mul_eq_zero.mp hperm.symm).resolve_left hsign_ne)
    exact ⟨d, σ, hsum_d, fun s ↦ (hdiv s).symm, hw_le⟩

private noncomputable def macTheta (t : ℕ) : (LaurentRing t)⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ d ∈ dysonFiber t n, ∑ σ : Perm (Fin t),
    (Perm.sign σ : ℂ) • zMon (fun u ↦ ((σ.symm u).val : ℤ) + (t : ℤ) * d (σ.symm u))

private noncomputable def macDiag (t : ℕ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun m ↦ macCoeff t m (fun s ↦ (s.val : ℤ))

private theorem macProd_eq_diag_mul_theta (t : ℕ) :
    macProd t = PowerSeries.map (algebraMap ℂ (LaurentRing t)) (macDiag t) * macTheta t := by
  refine PowerSeries.ext fun n ↦ AddMonoidAlgebra.ext (Finsupp.ext fun a ↦ ?_)
  rw [PowerSeries.coeff_mul, laurent_sum_coeff]; change macCoeff t n a = _
  have htheta_coeff : ∀ k : ℕ, (coeff k (macTheta t)).coeff a =
      ∑ d ∈ dysonFiber t k, ∑ σ : Perm (Fin t),
        if (fun u ↦ ((σ.symm u).val : ℤ) + (t : ℤ) * d (σ.symm u)) = a then
          (Perm.sign σ : ℂ) else 0 := fun k ↦ by
    rw [macTheta, PowerSeries.coeff_mk, laurent_sum_coeff]; refine sum_congr rfl fun d _ ↦ ?_
    rw [laurent_sum_coeff]; refine sum_congr rfl fun σ _ ↦ ?_
    rw [AddMonoidAlgebra.coeff_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, zMon,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : (fun u ↦ ((σ.symm u).val : ℤ) + (t : ℤ) * d (σ.symm u)) = a
    · simp [h]
    · simp [h, Ne.symm h]
  have hrhs_term : ∀ pq : ℕ × ℕ,
      (coeff pq.1 (PowerSeries.map (algebraMap ℂ (LaurentRing t)) (macDiag t)) *
        coeff pq.2 (macTheta t)).coeff a =
      macCoeff t pq.1 (fun s ↦ (s.val : ℤ)) * (coeff pq.2 (macTheta t)).coeff a := fun pq ↦ by
    rw [PowerSeries.coeff_map, macDiag, PowerSeries.coeff_mk, ← Algebra.smul_def,
      AddMonoidAlgebra.coeff_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [sum_congr rfl fun pq _ ↦ hrhs_term pq]
  by_cases h : ∃ (d : Fin t → ℤ) (σ : Perm (Fin t)),
      ∑ s : Fin t, d s = 0 ∧ (∀ s : Fin t, a (σ s) = (s.val : ℤ) + (t : ℤ) * d s) ∧
      dysonWeight t d ≤ n
  · obtain ⟨d₀, σ₀, hsum, ha_eq, hw_le⟩ := h
    have hw0_nonneg : 0 ≤ dysonWeight t d₀ := dysonWeight_nonneg t d₀
    set k₀ : ℕ := (dysonWeight t d₀).toNat
    have hk0_cast : (k₀ : ℤ) = dysonWeight t d₀ := Int.toNat_of_nonneg hw0_nonneg
    have huniq : ∀ (k : ℕ) (d : Fin t → ℤ) (σ : Perm (Fin t)), d ∈ dysonFiber t k →
        (fun u ↦ ((σ.symm u).val : ℤ) + (t : ℤ) * d (σ.symm u)) = a →
        d = d₀ ∧ σ = σ₀ ∧ k = k₀ := by
      intro k d σ hd hfun
      have h1 : ∀ s, a (σ s) = (s.val : ℤ) + (t : ℤ) * d s := fun s ↦ by
        have := congrFun hfun (σ s); simpa using this.symm
      have hσ_eq : σ = σ₀ := Equiv.ext fun s ↦ by
        have h2 : a (σ s) = ((σ₀.symm (σ s)).val : ℤ) + (t : ℤ) * d₀ (σ₀.symm (σ s)) := by
          simpa using ha_eq (σ₀.symm (σ s))
        have hlt1 : (s.val : ℤ) < t := by exact_mod_cast s.isLt
        have hlt2 : ((σ₀.symm (σ s)).val : ℤ) < t := by exact_mod_cast (σ₀.symm (σ s)).isLt
        have hmod : (s.val : ℤ) % t = ((σ₀.symm (σ s)).val : ℤ) % t := by
          have := congrArg (· % (t : ℤ)) ((h1 s).symm.trans h2)
          simpa only [Int.add_mul_emod_self_left] using this
        rw [Int.emod_eq_of_lt (Nat.cast_nonneg _) hlt1,
          Int.emod_eq_of_lt (Nat.cast_nonneg _) hlt2] at hmod
        exact σ₀.symm_apply_eq.mp (Fin.ext (by omega) : s = σ₀.symm (σ s)).symm
      subst hσ_eq
      have hd_eq : d = d₀ := funext fun s ↦ mul_left_cancel₀
        (by have := Fin.pos s; omega : (t : ℤ) ≠ 0) (by linarith [h1 s, ha_eq s])
      subst hd_eq; exact ⟨rfl, rfl, by have := (mem_dysonFiber.mp hd).2; omega⟩
    have htheta_k : ∀ k : ℕ, (coeff k (macTheta t)).coeff a =
        if k = k₀ then (Perm.sign σ₀ : ℂ) else 0 := fun k ↦ by
      rw [htheta_coeff k]; by_cases hk : k = k₀
      · subst hk; rw [ite_eq_left rfl]
        have hd0_mem : d₀ ∈ dysonFiber t k₀ := mem_dysonFiber.mpr ⟨hsum, hk0_cast.symm⟩
        rw [sum_eq_single d₀ (fun d hd hne ↦ sum_eq_zero fun σ _ ↦ ite_eq_right fun hfun ↦
            hne (huniq k₀ d σ hd hfun).1) (fun hm ↦ (hm hd0_mem).elim),
          sum_eq_single σ₀ (fun σ _ hne ↦ ite_eq_right fun hfun ↦
            hne (huniq k₀ d₀ σ hd0_mem hfun).2.1) (fun hm ↦ (hm (mem_univ _)).elim)]
        exact ite_eq_left (funext fun u ↦ by simpa using (ha_eq (σ₀.symm u)).symm)
      · rw [ite_eq_right hk]; exact sum_eq_zero fun d hd ↦ sum_eq_zero fun σ _ ↦
          ite_eq_right fun hfun ↦ hk (huniq k d σ hd hfun).2.2
    rw [sum_eq_single (n - k₀, k₀)]
    · rw [htheta_k k₀, ite_eq_left rfl]
      have hperm := macCoeff_comp_perm (t := t) (n := n) σ₀ a
      rw [show a ∘ σ₀ = fun s ↦ (s.val : ℤ) + (t : ℤ) * d₀ s from funext ha_eq,
        macCoeff_of_zeroSum n d₀ hsum, ite_eq_left hw_le,
        show ((n : ℤ) - dysonWeight t d₀).toNat = n - k₀ by omega] at hperm
      have hsq : (Perm.sign σ₀ : ℂ) * (Perm.sign σ₀ : ℂ) = 1 := by
        rcases Int.units_eq_one_or (Perm.sign σ₀) with hs | hs <;> simp [hs]
      linear_combination (Perm.sign σ₀ : ℂ) * (-hperm) + macCoeff t n a * (-hsq)
    · intro pq hpq hne; rw [htheta_k pq.2]; by_cases hk : pq.2 = k₀
      · exfalso; have := HasAntidiagonal.mem_antidiagonal.mp hpq; exact hne (Prod.ext (by omega) hk)
      · rw [ite_eq_right hk, mul_zero]
    · intro hm; exact (hm (HasAntidiagonal.mem_antidiagonal.mpr (by omega))).elim
  · have hzero : macCoeff t n a = 0 := by
      by_contra hne; exact h (macCoeff_exists_rep_of_ne_zero hne)
    rw [hzero]; symm; refine sum_eq_zero fun pq hpq ↦ ?_
    have h0 : (coeff pq.2 (macTheta t)).coeff a = 0 := by
      rw [htheta_coeff pq.2]
      refine sum_eq_zero fun d hd ↦ sum_eq_zero fun σ _ ↦ ite_eq_right fun hfun ↦ ?_
      have hmem := mem_dysonFiber.mp hd; have hpq_sum := HasAntidiagonal.mem_antidiagonal.mp hpq
      exact h ⟨d, σ, hmem.1,
        fun s ↦ by have := congrFun hfun (σ s); simpa using this.symm, by omega⟩
    rw [h0, mul_zero]

private noncomputable abbrev zeta (t : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (t : ℂ))

private noncomputable def rootHom (t : ℕ) : LaurentRing t →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (Fin t → ℤ)
    { toFun := fun a ↦ ∏ s : Fin t, zeta t ^ ((s.val : ℤ) * Multiplicative.toAdd a s),
      map_one' := by simp,
      map_mul' := fun a b ↦ by
        rw [← prod_mul_distrib]; exact prod_congr rfl fun s _ ↦ by
          rw [toAdd_mul, Pi.add_apply, mul_add, zpow_add₀ (Complex.exp_ne_zero _)] }

private theorem rootHom_zMon {t : ℕ} (a : Fin t → ℤ) :
    rootHom t (zMon a) = ∏ s : Fin t, zeta t ^ ((s.val : ℤ) * a s) := by
  rw [zMon, rootHom, AddMonoidAlgebra.lift_single, one_smul]; rfl

private theorem rootHom_zVar {t : ℕ} (s : Fin t) : rootHom t (zVar s) = zeta t ^ s.val := by
  rw [zVar, rootHom_zMon, prod_eq_single s]
  · simp
  · intro u _ hus; simp [hus]
  · intro h; exact (h (mem_univ _)).elim

private theorem rootHom_zRatio {t : ℕ} (s u : Fin t) :
    rootHom t (zRatio s u) = zeta t ^ ((s.val : ℤ) - (u.val : ℤ)) := by
  have heval := congrArg (rootHom t) (zRatio_mul_zVar s u)
  rw [map_mul, rootHom_zVar, rootHom_zVar] at heval
  apply mul_right_cancel₀ (pow_ne_zero u.val (Complex.exp_ne_zero _))
  rw [heval, ← zpow_natCast (zeta t) u.val, ← zpow_natCast (zeta t) s.val,
    ← zpow_add₀ (Complex.exp_ne_zero _)]
  congr 1; omega

private theorem rootHom_vandL_ne_zero {t : ℕ} (ht : 1 ≤ t) : rootHom t (vandL t) ≠ 0 := by
  have hζ : IsPrimitiveRoot (zeta t) t := Complex.isPrimitiveRoot_exp t (by omega)
  rw [vandL, map_prod]; refine prod_ne_zero_iff.mpr fun s _ ↦ ?_
  rw [map_prod]; refine prod_ne_zero_iff.mpr fun u hu ↦ ?_
  rw [map_sub, rootHom_zVar, rootHom_zVar]
  exact sub_ne_zero.mpr fun h ↦ absurd
    (hζ.injOn_pow (mem_coe.mpr (mem_range.mpr u.isLt)) (mem_coe.mpr (mem_range.mpr s.isLt)) h)
    (Fin.val_ne_of_ne (Fin.ne_of_gt (mem_Ioi.mp hu)))

private theorem map_rootHom_macFac {t : ℕ} (ht : 1 ≤ t) (k : ℕ) :
    PowerSeries.map (rootHom t).toRingHom (macFac t k) * (1 - (X : ℂ⟦X⟧) ^ k) =
      (1 - (X : ℂ⟦X⟧) ^ (t * k)) ^ t := by
  have hζ : IsPrimitiveRoot (zeta t) t := Complex.isPrimitiveRoot_exp t (by omega)
  have hζ_zpow_t : zeta t ^ (t : ℤ) = 1 := by exact_mod_cast hζ.pow_eq_one
  have hps_id : (1 - (X : ℂ⟦X⟧) ^ (t * k)) = (1 - (X : ℂ⟦X⟧) ^ k) *
      ∏ r ∈ Ico 1 t, (1 - C (zeta t ^ r) * (X : ℂ⟦X⟧) ^ k) := by
    have hpoly : (1 - (Polynomial.X : Polynomial ℂ) ^ t) =
        (1 - Polynomial.X) * ∏ r ∈ Ico 1 t, (1 - Polynomial.C (zeta t ^ r) * Polynomial.X) := by
      rw [← PaperLib.IsPrimitiveRoot.geom_sum_X_eq_prod_Ico ht hζ]
      simpa [mul_comm] using (geom_sum_mul_neg (Polynomial.X : Polynomial ℂ) t).symm
    simpa [map_sub, map_one, map_mul, map_pow, map_prod, pow_mul, mul_comm t k] using
      congrArg (Polynomial.eval₂RingHom C ((X : ℂ⟦X⟧) ^ k)) hpoly
  have hinner : ∀ s : Fin t, PowerSeries.map (rootHom t).toRingHom
      (∏ u ∈ univ.erase s, (1 - C (zRatio s u) * (X : (LaurentRing t)⟦X⟧) ^ k)) =
      ∏ r ∈ Ico 1 t, (1 - C (zeta t ^ r) * (X : ℂ⟦X⟧) ^ k) := fun s ↦ by
    rw [map_prod]
    refine prod_bij (fun u _ ↦ if u.val ≤ s.val then s.val - u.val else s.val + t - u.val)
      (fun u hu ↦ by
        have hne : u.val ≠ s.val := Fin.val_ne_of_ne (Finset.mem_erase.mp hu).1
        have := s.isLt; have := u.isLt; rw [mem_Ico]; split_ifs <;> omega)
      (fun u₁ _ u₂ _ heq ↦ Fin.ext
        (by have := s.isLt; have := u₁.isLt; have := u₂.isLt; split_ifs at heq <;> omega))
      (fun r hr ↦ by
        have := (mem_Ico.mp hr).1; have := (mem_Ico.mp hr).2; have := s.isLt
        refine ⟨⟨if s.val < r then s.val + t - r else s.val - r, by split_ifs <;> omega⟩,
          Finset.mem_erase.mpr ⟨fun h ↦ ?_, mem_univ _⟩, ?_⟩
        · have hv := congrArg Fin.val h; dsimp only at hv; split_ifs at hv <;> omega
        · dsimp only; split_ifs <;> omega)
      (fun u _ ↦ by
        rw [map_sub, map_one, map_mul, PowerSeries.map_C, map_pow, PowerSeries.map_X]
        change 1 - C (rootHom t (zRatio s u)) * X ^ k = _
        rw [rootHom_zRatio s u]; congr 2; split_ifs with hle
        · rw [show (s.val : ℤ) - u.val = ((s.val - u.val : ℕ) : ℤ) by omega, zpow_natCast]
        · rw [show (s.val : ℤ) - u.val = ((s.val + t - u.val : ℕ) : ℤ) - t by have := u.isLt; omega,
            zpow_sub₀ (Complex.exp_ne_zero _), hζ_zpow_t, div_one, zpow_natCast])
  rw [macFac, map_mul, map_pow, map_sub, map_one, map_pow, PowerSeries.map_X, map_prod,
    prod_congr rfl fun s _ ↦ hinner s, prod_const, card_univ, Fintype.card_fin, mul_right_comm,
    ← pow_succ, Nat.sub_add_cancel ht, ← mul_pow, ← hps_id]

private theorem pentagonalSeries_eq_qPochhammerInfSeries (R : Type*) [CommRing R] :
    PowerSeries.pentagonalSeries R = PowerSeries.qPochhammerInfSeries (X : R⟦X⟧) 1 := by
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  let _ : TopologicalSpace R⟦X⟧ := PowerSeries.WithPiTopology.instTopologicalSpace R
  have h1 := PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R
  have h2 : HasProd (fun k : ℕ ↦ 1 - (X : R⟦X⟧) ^ (k + 1))
      (PowerSeries.qPochhammerInfSeries (X : R⟦X⟧) 1) := by
    simpa [pow_one, ← pow_succ'] using
      PowerSeries.hasProd_qPochhammerInfSeries (R := R) (X : R⟦X⟧) 1 (by decide)
  ext n; exact tendsto_nhds_unique
    ((PowerSeries.WithPiTopology.continuous_coeff R n).continuousAt.tendsto.comp h1)
    ((PowerSeries.WithPiTopology.continuous_coeff R n).continuousAt.tendsto.comp h2)

private theorem X_pow_dvd_pentagonalSeries_sub_prod {R : Type*} [CommRing R] (n : ℕ) :
    (X : R⟦X⟧) ^ (n + 1) ∣
      PowerSeries.pentagonalSeries R - ∏ k ∈ Icc 1 (n + 1), (1 - (X : R⟦X⟧) ^ k) := by
  have hbij : ∏ k ∈ Icc 1 (n + 1), (1 - (X : R⟦X⟧) ^ k) =
      QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 1) (n + 1) := by
    rw [QAnalogue.qPochhammer_def]; symm
    exact prod_bij (fun i _ ↦ i + 1)
      (fun i hi ↦ mem_Icc.mpr ⟨by omega, by have := mem_range.mp hi; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, mem_range.mpr (by have := mem_Icc.mp hk; omega),
        by have := mem_Icc.mp hk; omega⟩) (fun i _ ↦ by rw [pow_one, ← pow_succ'])
  rw [pentagonalSeries_eq_qPochhammerInfSeries, hbij]
  exact PowerSeries.X_pow_dvd_qPochhammerInfSeries_sub _ 1 (by decide) (Nat.lt_succ_self n)

private theorem map_rootHom_macProd {t : ℕ} (ht : 1 ≤ t) :
    PowerSeries.map (rootHom t).toRingHom (macProd t) =
      C (rootHom t (vandL t)) * PowerSeries.pCorePowerSeries ℂ t := by
  have hmul_pent : PowerSeries.map (rootHom t).toRingHom (macProd t) *
      PowerSeries.pentagonalSeries ℂ =
      C (rootHom t (vandL t)) * (PowerSeries.pentagonalSeriesExpand ℂ t) ^ t := by
    ext n
    have hdvd1 : (X : ℂ⟦X⟧) ^ (n + 1) ∣ PowerSeries.map (rootHom t).toRingHom (macProd t) -
        PowerSeries.map (rootHom t).toRingHom (macPProd t (n + 1)) := by
      rw [← map_sub]; simpa [PowerSeries.map_X] using
        map_dvd (PowerSeries.map (rootHom t).toRingHom) (X_pow_dvd_macProd_sub t (Nat.le_succ n))
    have hdvd2 := X_pow_dvd_pentagonalSeries_sub_prod (R := ℂ) n
    set A1 := PowerSeries.map (rootHom t).toRingHom (macProd t)
    set A2 := PowerSeries.map (rootHom t).toRingHom (macPProd t (n + 1))
    set B1 := PowerSeries.pentagonalSeries ℂ
    set B2 := ∏ k ∈ Icc 1 (n + 1), (1 - (X : ℂ⟦X⟧) ^ k)
    have hdvd_mul : (X : ℂ⟦X⟧) ^ (n + 1) ∣ A1 * B1 - A2 * B2 := by
      rw [show A1 * B1 - A2 * B2 = (A1 - A2) * B1 + A2 * (B1 - B2) by ring]
      exact dvd_add (dvd_mul_of_dvd_left hdvd1 B1) (dvd_mul_of_dvd_right hdvd2 A2)
    have hN_eq : coeff n (A1 * B1) = coeff n (A2 * B2) := by
      have hz := (PowerSeries.X_pow_dvd_iff.mp hdvd_mul) n (Nat.lt_succ_self n)
      rw [map_sub] at hz; exact sub_eq_zero.mp hz
    have hprod_id : A2 * B2 = C (rootHom t (vandL t)) *
        (∏ k ∈ Icc 1 (n + 1), (1 - (X : ℂ⟦X⟧) ^ (t * k))) ^ t := by
      dsimp only [A2, B2]; rw [macPProd, map_mul, PowerSeries.map_C, map_prod, mul_assoc,
        ← prod_mul_distrib, prod_congr rfl fun k _ ↦ map_rootHom_macFac ht k, prod_pow]; rfl
    rw [hN_eq, hprod_id]
    have hexp_dvd : (X : ℂ⟦X⟧) ^ (n + 1) ∣ PowerSeries.pentagonalSeriesExpand ℂ t -
        ∏ k ∈ Icc 1 (n + 1), (1 - (X : ℂ⟦X⟧) ^ (t * k)) := by
      have hm := map_dvd (PowerSeries.expand t (by omega : t ≠ 0)) hdvd2; dsimp only [B1, B2] at hm
      rw [map_sub, ← PowerSeries.pentagonalSeriesExpand_of_ne_zero ℂ (by omega : t ≠ 0), map_prod,
        prod_congr rfl fun k _ ↦ by
          rw [map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]] at hm
      rw [map_pow, PowerSeries.expand_X, ← pow_mul] at hm
      exact dvd_trans (pow_dvd_pow _ (Nat.le_mul_of_pos_left _ ht)) hm
    have hdvd_t := dvd_mul_of_dvd_right (dvd_trans hexp_dvd (sub_dvd_pow_sub_pow _ _ t))
      (C (rootHom t (vandL t)))
    have hz := (PowerSeries.X_pow_dvd_iff.mp hdvd_t) n (Nat.lt_succ_self n)
    rw [mul_sub, map_sub] at hz; exact (sub_eq_zero.mp hz).symm
  rw [← PowerSeries.pCorePowerSeries_mul_pentagonalSeries ℂ t, ← mul_assoc] at hmul_pent
  exact (PowerSeries.isUnit_pentagonalSeries (R := ℂ)).mul_right_cancel hmul_pent

private theorem map_rootHom_macTheta {t : ℕ} (ht : 1 ≤ t) :
    PowerSeries.map (rootHom t).toRingHom (macTheta t) =
      C (rootHom t (vandL t)) * PowerSeries.pCorePowerSeries ℂ t := by
  have hζ : IsPrimitiveRoot (zeta t) t := Complex.isPrimitiveRoot_exp t (by omega)
  have hζ_zpow_t : zeta t ^ (t : ℤ) = 1 := by exact_mod_cast hζ.pow_eq_one
  have hvand_det : ∑ σ : Perm (Fin t),
      (Perm.sign σ : ℂ) * ∏ u : Fin t, zeta t ^ ((u.val : ℤ) * ((σ.symm u).val : ℤ)) =
      rootHom t (vandL t) := by
    have hdet : Matrix.det (Matrix.vandermonde fun u : Fin t ↦ zeta t ^ u.val) =
        rootHom t (vandL t) := by
      rw [Matrix.det_vandermonde, vandL, map_prod]; exact prod_congr rfl fun s _ ↦ by
        rw [map_prod]; exact prod_congr rfl fun u _ ↦ by rw [map_sub, rootHom_zVar, rootHom_zVar]
    rw [← hdet, Matrix.det_apply']; refine sum_congr rfl fun σ _ ↦ ?_
    congr 1; rw [← Equiv.prod_comp σ]; exact prod_congr rfl fun u _ ↦ by
      rw [Matrix.vandermonde_apply, σ.symm_apply_apply, ← pow_mul, ← zpow_natCast, Nat.cast_mul]
  rw [← PowerSeries.powerSeriesMk_numPCorePartitions_eq_pCorePowerSeries ℂ ht]
  ext n; rw [PowerSeries.coeff_map, macTheta, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mk, map_sum]
  have hterm : ∀ d ∈ dysonFiber t n, (rootHom t).toRingHom (∑ σ : Perm (Fin t),
      (Perm.sign σ : ℂ) • zMon (fun u ↦ ((σ.symm u).val : ℤ) + (t : ℤ) * d (σ.symm u))) =
      rootHom t (vandL t) := fun d _ ↦ by
    rw [map_sum, ← hvand_det]; refine sum_congr rfl fun σ _ ↦ ?_
    change rootHom t ((Perm.sign σ : ℂ) •
      zMon (fun u ↦ ((σ.symm u).val : ℤ) + (t : ℤ) * d (σ.symm u))) = _
    rw [map_smul, smul_eq_mul, rootHom_zMon]; congr 1; refine prod_congr rfl fun u _ ↦ ?_
    have h1 : zeta t ^ ((u.val : ℤ) * ((t : ℤ) * d (σ.symm u))) = 1 := by
      rw [show (u.val : ℤ) * ((t : ℤ) * d (σ.symm u)) =
          (t : ℤ) * ((u.val : ℤ) * d (σ.symm u)) by ring,
        zpow_mul, hζ_zpow_t, one_zpow]
    rw [mul_add, zpow_add₀ (Complex.exp_ne_zero _), h1, mul_one]
  rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, mul_comm]; congr 1
  have h1 := Fintype.card_congr ((dysonFiberEquivCore ht n).trans (coreCardEquivPartition t n))
  rw [Fintype.card_coe] at h1
  exact_mod_cast h1.trans (by
    rw [Nat.Partition.numPCorePartitions_def]; exact Fintype.card_subtype _)

private theorem macProd_eq_theta {t : ℕ} (ht : 1 ≤ t) : macProd t = macTheta t := by
  have hdiag : macDiag t = 1 := by
    have hmap := congrArg (PowerSeries.map (rootHom t).toRingHom) (macProd_eq_diag_mul_theta t)
    rw [map_mul, map_rootHom_macProd ht, map_rootHom_macTheta ht] at hmap
    have hmap_diag : PowerSeries.map (rootHom t).toRingHom
        (PowerSeries.map (algebraMap ℂ (LaurentRing t)) (macDiag t)) = macDiag t := by
      ext m; rw [PowerSeries.coeff_map, PowerSeries.coeff_map]; exact AlgHom.commutes (rootHom t) _
    rw [hmap_diag] at hmap
    have hunit : IsUnit (C (rootHom t (vandL t)) * PowerSeries.pCorePowerSeries ℂ t) :=
      ((isUnit_iff_ne_zero.mpr (rootHom_vandL_ne_zero ht)).map C).mul
        (PowerSeries.isUnit_iff_constantCoeff.mpr (by
          rw [PowerSeries.constantCoeff_pCorePowerSeries]; exact isUnit_one))
    exact (hunit.mul_right_cancel (by rw [one_mul]; exact hmap)).symm
  rw [macProd_eq_diag_mul_theta t, hdiag, map_one, one_mul]
end MacdonaldIdentity

/-- Macdonald's affine $\widehat{A}_{t-1}$ infinite product
$\widetilde{P}_t(z; X) = \prod_{0 \le s < u < t} (z_u - z_s) \prod_{k \ge 1} \bigl((1 - X^k)^{t - 1}
\prod_{s \ne u} (1 - z_s z_u^{-1} X^k)\bigr)$ in
$(\mathbb{C}[\mathbb{Z}^t])\llbracket X \rrbracket$. -/
noncomputable def macdonaldProduct (t : ℕ) : (AddMonoidAlgebra ℂ (Fin t → ℤ))⟦X⟧ :=
  macProd t

/-- Definitional formula for `YoungDiagram.macdonaldProduct`. -/
theorem macdonaldProduct_def (t : ℕ) :
    macdonaldProduct t =
      PowerSeries.mk fun n ↦
        PowerSeries.coeff n
          (PowerSeries.C (∏ s : Fin t, ∏ u ∈ Finset.Ioi s,
              (AddMonoidAlgebra.single (Pi.single u (1 : ℤ)) (1 : ℂ) -
                AddMonoidAlgebra.single (Pi.single s (1 : ℤ)) (1 : ℂ))) *
            ∏ k ∈ Finset.Icc 1 n,
              ((1 - (PowerSeries.X : (AddMonoidAlgebra ℂ (Fin t → ℤ))⟦X⟧) ^ k) ^ (t - 1) *
                ∏ s : Fin t, ∏ u ∈ Finset.univ.erase s,
                  (1 - PowerSeries.C (AddMonoidAlgebra.single
                      (Pi.single s (1 : ℤ) - Pi.single u (1 : ℤ)) (1 : ℂ)) *
                    (PowerSeries.X : (AddMonoidAlgebra ℂ (Fin t → ℤ))⟦X⟧) ^ k))) := by
  rfl

/-- Finite-product truncation identity for coefficients of `YoungDiagram.macdonaldProduct`. -/
theorem coeff_macdonaldProduct_eq (t : ℕ) {n N : ℕ} (hN : n ≤ N) :
    PowerSeries.coeff n (macdonaldProduct t) =
      PowerSeries.coeff n
        (PowerSeries.C (∏ s : Fin t, ∏ u ∈ Finset.Ioi s,
            (AddMonoidAlgebra.single (Pi.single u (1 : ℤ)) (1 : ℂ) -
              AddMonoidAlgebra.single (Pi.single s (1 : ℤ)) (1 : ℂ))) *
          ∏ k ∈ Finset.Icc 1 N,
            ((1 - (PowerSeries.X : (AddMonoidAlgebra ℂ (Fin t → ℤ))⟦X⟧) ^ k) ^ (t - 1) *
              ∏ s : Fin t, ∏ u ∈ Finset.univ.erase s,
                (1 - PowerSeries.C (AddMonoidAlgebra.single
                    (Pi.single s (1 : ℤ) - Pi.single u (1 : ℤ)) (1 : ℂ)) *
                  (PowerSeries.X : (AddMonoidAlgebra ℂ (Fin t → ℤ))⟦X⟧) ^ k))) :=
  coeff_macProd_eq t hN

/-- Macdonald's affine $\widehat{A}_{t-1}$ theta series over zero-sum Dyson fibers in
$(\mathbb{C}[\mathbb{Z}^t])\llbracket X \rrbracket$. -/
noncomputable def macdonaldTheta (t : ℕ) : (AddMonoidAlgebra ℂ (Fin t → ℤ))⟦X⟧ :=
  macTheta t

/-- Definitional formula for `YoungDiagram.macdonaldTheta`. -/
theorem macdonaldTheta_def (t : ℕ) :
    macdonaldTheta t =
      PowerSeries.mk fun n ↦ ∑ d ∈ dysonFiber t n, ∑ σ : Equiv.Perm (Fin t),
        (Equiv.Perm.sign σ : ℂ) •
          AddMonoidAlgebra.single
            (fun u ↦ ((σ.symm u).val : ℤ) + (t : ℤ) * d (σ.symm u)) (1 : ℂ) := by
  rfl

/-- Coefficient formula for `YoungDiagram.macdonaldTheta`. -/
theorem coeff_macdonaldTheta (t n : ℕ) :
    PowerSeries.coeff n (macdonaldTheta t) =
      ∑ d ∈ dysonFiber t n, ∑ σ : Equiv.Perm (Fin t),
        (Equiv.Perm.sign σ : ℂ) •
          AddMonoidAlgebra.single
            (fun u ↦ ((σ.symm u).val : ℤ) + (t : ℤ) * d (σ.symm u)) (1 : ℂ) := by
  rw [macdonaldTheta_def, PowerSeries.coeff_mk]

/-- **Macdonald's $\widehat{A}_{t-1}$ denominator identity**: for every integer $t \ge 1$,
`YoungDiagram.macdonaldProduct t = YoungDiagram.macdonaldTheta t` in
$(\mathbb{C}[\mathbb{Z}^t])\llbracket X \rrbracket$. -/
theorem macdonald_aHat_eq {t : ℕ} (ht : 1 ≤ t) : macdonaldProduct t = macdonaldTheta t :=
  macProd_eq_theta ht

end YoungDiagram

end
