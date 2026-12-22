module

public import PaperLib.LinearAlgebra.FiniteBilinearModule.WeilBruhat
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import TauCeti.LinearAlgebra.FiniteBilinearModule.Dyadic.TwoElementary
import TauCeti.LinearAlgebra.FiniteBilinearModule.OddCyclic.Decomposition

/-!
# Congruence Subgroup Descent for Odd-Order and Index-II Weil Representations

Using the Bruhat generator calculus from `WeilBruhat`, this module constructs the explicit finite
congruence representation `modPrimePowWeilRep` of `SL(2, ZMod (p ^ k))` on `A → ℂ` for any
nondegenerate finite quadratic module `A` killed by an odd prime power `p ^ k`, proves compatibility
with `weilRepSL2Z` under congruence reduction, and concludes that `CongruenceSubgroup.Gamma N ≤
ker (weilRepSL2Z ...)` for every nondegenerate odd-order module `A` annihilated by `N`.
In addition, it establishes `Gamma 2 ≤ ker (weilRepSL2Z ...)` for every nondegenerate module `A`
satisfying the index-`II` condition `∀ γ : A, 2 • A.quadratic γ = 0`.

## Main declarations

* `TauCeti.FiniteQuadraticModule.modPrimePowWeilRep`: finite congruence representation
  `SL(2, ZMod (p ^ k)) →* (A → ℂ) →ₗ[ℂ] (A → ℂ)` for an odd prime `p` and `A` killed by `p ^ k`.
* `TauCeti.FiniteQuadraticModule.modPrimePowWeilRep_map`: compatibility of `modPrimePowWeilRep`
  with `weilRepSL2Z` along `Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (p ^ k)))`.
* `TauCeti.FiniteQuadraticModule.weilRepSL2Z_eq_id_of_mem_gamma_of_odd`: for any nondegenerate
  finite quadratic module `A` of odd order killed by `N`, `M ∈ CongruenceSubgroup.Gamma N`
  acts trivially under `weilRepSL2Z`.
* `TauCeti.FiniteQuadraticModule.four_nsmul_gaussSign_eq_zero_of_two_nsmul_quadratic_eq_zero`,
  `TauCeti.FiniteQuadraticModule.weilRepSL2Z_eq_id_of_mem_gamma_two_of_two_nsmul_quadratic_eq_zero`:
  Gauss-sign condition and `Gamma 2`-invariance for nondegenerate modules of index `II`.

## References

* Shaul Zemel, *Integral Bases and Invariant Vectors for Weil Representations*, arXiv:2106.03247
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Complex ModularGroup Matrix.SpecialLinearGroup
open scoped Real TensorProduct MatrixGroups

namespace TauCeti.FiniteQuadraticModule

universe u

private lemma sl_det_eq_one {R : Type*} [CommRing R] (M : SL(2, R)) :
    M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
  have h := M.det_coe
  rw [Matrix.det_fin_two] at h
  exact h

private lemma sl_mul_apply {R : Type*} [CommRing R] (A B : SL(2, R)) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

private lemma sl_neg_apply {R : Type*} [CommRing R] (A : SL(2, R)) (i j : Fin 2) :
    (-A) i j = -(A i j) := rfl

private def slT {R : Type*} [CommRing R] (x : R) : SL(2, R) :=
  ⟨Matrix.of ![![1, x], ![0, 1]], by simp [Matrix.det_fin_two]⟩

@[simp] private lemma slT_apply {R : Type*} [CommRing R] (x : R) (i j : Fin 2) :
    slT x i j = Matrix.of ![![1, x], ![0, 1]] i j := rfl

private def slD {p k : ℕ} (a : (ZMod (p ^ k))ˣ) : SL(2, ZMod (p ^ k)) :=
  ⟨Matrix.of ![![a⁻¹.val, 0], ![0, a.val]], by simp [Matrix.det_fin_two]⟩

@[simp] private lemma slD_apply {p k : ℕ} (a : (ZMod (p ^ k))ˣ) (i j : Fin 2) :
    slD a i j = Matrix.of ![![a⁻¹.val, 0], ![0, a.val]] i j := rfl

private def slS (R : Type*) [CommRing R] : SL(2, R) :=
  ⟨Matrix.of ![![0, -1], ![1, 0]], by simp [Matrix.det_fin_two]⟩

@[simp] private lemma slS_apply (R : Type*) [CommRing R] (i j : Fin 2) :
    slS R i j = Matrix.of ![![0, -1], ![1, 0]] i j := rfl

private lemma slS_eq_map (R : Type*) [CommRing R] :
    slS R = (S : SL(2, ℤ)).map (Int.castRingHom R) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [coe_S]

private lemma slT_one_eq_map (R : Type*) [CommRing R] :
    slT (1 : R) = (T : SL(2, ℤ)).map (Int.castRingHom R) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [coe_T]

private lemma slS_mul_slS (R : Type*) [CommRing R] : slS R * slS R = -1 := by
  ext i j; rw [sl_mul_apply, sl_neg_apply]; fin_cases i <;> fin_cases j <;> simp

private lemma mul_slS_00 {R : Type*} [CommRing R] (M : SL(2, R)) :
    (M * slS R) 0 0 = M 0 1 := by rw [sl_mul_apply]; simp

private lemma mul_slS_10 {R : Type*} [CommRing R] (M : SL(2, R)) :
    (M * slS R) 1 0 = M 1 1 := by rw [sl_mul_apply]; simp

private lemma mul_slS_11 {R : Type*} [CommRing R] (M : SL(2, R)) :
    (M * slS R) 1 1 = -M 1 0 := by rw [sl_mul_apply]; simp

private lemma slS_mul_00 {R : Type*} [CommRing R] (M : SL(2, R)) :
    (slS R * M) 0 0 = -M 1 0 := by rw [sl_mul_apply]; simp

private lemma slS_mul_10 {R : Type*} [CommRing R] (M : SL(2, R)) :
    (slS R * M) 1 0 = M 0 0 := by rw [sl_mul_apply]; simp

private lemma slS_mul_11 {R : Type*} [CommRing R] (M : SL(2, R)) :
    (slS R * M) 1 1 = M 0 1 := by rw [sl_mul_apply]; simp

private lemma slT_mul_00 {R : Type*} [CommRing R] (x : R) (M : SL(2, R)) :
    (slT x * M) 0 0 = M 0 0 + x * M 1 0 := by rw [sl_mul_apply]; simp

private lemma slT_mul_10 {R : Type*} [CommRing R] (x : R) (M : SL(2, R)) :
    (slT x * M) 1 0 = M 1 0 := by rw [sl_mul_apply]; simp

private lemma slT_mul_11 {R : Type*} [CommRing R] (x : R) (M : SL(2, R)) :
    (slT x * M) 1 1 = M 1 1 := by rw [sl_mul_apply]; simp

private lemma mul_slT_00 {R : Type*} [CommRing R] (M : SL(2, R)) (x : R) :
    (M * slT x) 0 0 = M 0 0 := by rw [sl_mul_apply]; simp

private lemma mul_slT_10 {R : Type*} [CommRing R] (M : SL(2, R)) (x : R) :
    (M * slT x) 1 0 = M 1 0 := by rw [sl_mul_apply]; simp

private lemma mul_slT_11 {R : Type*} [CommRing R] (M : SL(2, R)) (x : R) :
    (M * slT x) 1 1 = M 1 0 * x + M 1 1 := by rw [sl_mul_apply]; simp

private lemma slD_mul_00 {p k : ℕ} (a : (ZMod (p ^ k))ˣ) (M : SL(2, ZMod (p ^ k))) :
    (slD a * M) 0 0 = a⁻¹.val * M 0 0 := by rw [sl_mul_apply]; simp

private lemma slD_mul_10 {p k : ℕ} (a : (ZMod (p ^ k))ˣ) (M : SL(2, ZMod (p ^ k))) :
    (slD a * M) 1 0 = a.val * M 1 0 := by rw [sl_mul_apply]; simp

private lemma slD_mul_11 {p k : ℕ} (a : (ZMod (p ^ k))ˣ) (M : SL(2, ZMod (p ^ k))) :
    (slD a * M) 1 1 = a.val * M 1 1 := by rw [sl_mul_apply]; simp

private lemma p_dvd_val_of_not_isUnit {p k : ℕ} (hp : p.Prime) (_hk : 0 < k)
    (z : ZMod (p ^ k)) (hz : ¬ IsUnit z) : p ∣ z.val := by
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  have h1 : ¬ z.val.Coprime (p ^ k) :=
    fun h ↦ hz (by rw [← ZMod.natCast_zmod_val z, ZMod.isUnit_iff_coprime]; exact h)
  have h2 : ¬ z.val.Coprime p := fun h ↦ h1 (h.pow_right k)
  by_contra hndvd
  exact h2 (hp.coprime_iff_not_dvd.mpr hndvd).symm

private lemma not_p_dvd_one_zmod_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    ¬ (p : ZMod (p ^ k)) ∣ (1 : ZMod (p ^ k)) := by
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  rintro ⟨r, hr⟩
  have hmod : (1 : ZMod (p ^ k)) = ((p * r.val : ℕ) : ZMod (p ^ k)) := by
    simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using hr
  have hZ : (p * r.val : ℤ) ≡ (1 : ℤ) [ZMOD (p ^ k : ℕ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simpa using hmod.symm
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hZ.symm
  have hp_int : (p : ℤ) ∣ 1 := by
    have hpk : (p : ℤ) ∣ (p ^ k : ℕ) := by exact_mod_cast dvd_pow_self p hk.ne'
    have h1 : (1 : ℤ) = (p : ℤ) * r.val - (p ^ k : ℕ) * t := by linarith
    rw [h1]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left hpk _)
  exact hp.not_dvd_one (Int.ofNat_dvd.mp hp_int)

private lemma isUnit_add_of_not_isUnit {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    {u v : ZMod (p ^ k)} (hu : IsUnit u) (hv : ¬ IsUnit v) : IsUnit (u + v) := by
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  by_contra huv
  have hp_dvd : ∀ z : ZMod (p ^ k), ¬ IsUnit z → (p : ZMod (p ^ k)) ∣ z := fun z hz ↦ by
    obtain ⟨r, hr⟩ := p_dvd_val_of_not_isUnit hp hk z hz
    exact ⟨r, by rw [← ZMod.natCast_zmod_val z, hr, Nat.cast_mul]⟩
  have hpu : (p : ZMod (p ^ k)) ∣ u := by
    rw [show u = (u + v) - v by ring]
    exact dvd_sub (hp_dvd (u + v) huv) (hp_dvd v hv)
  exact not_p_dvd_one_zmod_pow hp hk (hpu.trans hu.dvd)

private lemma not_isUnit_sl2_one_zero_imp_isUnit_one_one {p k : ℕ} (hp : p.Prime)
    (hk : 0 < k) (M : SL(2, ZMod (p ^ k))) (hc : ¬ IsUnit (M 1 0)) : IsUnit (M 1 1) := by
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  by_contra hd
  have hpc := p_dvd_val_of_not_isUnit hp hk (M 1 0) hc
  have hpd := p_dvd_val_of_not_isUnit hp hk (M 1 1) hd
  have hdet := sl_det_eq_one M
  have hp1 : (p : ZMod (p ^ k)) ∣ (1 : ZMod (p ^ k)) := by
    rw [← hdet]
    have hc' : (p : ZMod (p ^ k)) ∣ M 1 0 := by
      obtain ⟨r, hr⟩ := hpc
      exact ⟨r, by rw [← ZMod.natCast_zmod_val (M 1 0), hr, Nat.cast_mul]⟩
    have hd' : (p : ZMod (p ^ k)) ∣ M 1 1 := by
      obtain ⟨r, hr⟩ := hpd
      exact ⟨r, by rw [← ZMod.natCast_zmod_val (M 1 1), hr, Nat.cast_mul]⟩
    exact dvd_sub (dvd_mul_of_dvd_right hd' _) (dvd_mul_of_dvd_right hc' _)
  exact not_p_dvd_one_zmod_pow hp hk hp1

private noncomputable def modChart1 {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {p k : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hk : 0 < k) (hkill : ∀ x : A, (p ^ k) • x = 0)
    (M : SL(2, ZMod (p ^ k))) (hc : IsUnit (M 1 0)) : (A → ℂ) ≃ₗ[ℂ] (A → ℂ) :=
  let c := hc.unit
  A.weilCongruenceU (M 0 0 * (c⁻¹ : (ZMod (p ^ k))ˣ).val) *
    weilCongruenceD hA hp hp_odd hk hkill c * weilCongruenceW hA *
    A.weilCongruenceU ((c⁻¹ : (ZMod (p ^ k))ˣ).val * M 1 1)

private noncomputable def modFun {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {p k : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hk : 0 < k) (hkill : ∀ x : A, (p ^ k) • x = 0)
    (M : SL(2, ZMod (p ^ k))) : (A → ℂ) ≃ₗ[ℂ] (A → ℂ) :=
  @dite _ (IsUnit (M 1 0)) (Classical.propDecidable _)
    (fun hc ↦ modChart1 hA hp hp_odd hk hkill M hc)
    (fun hc ↦ modChart1 hA hp hp_odd hk hkill (M * slS (ZMod (p ^ k)))
      (by
        rw [mul_slS_10]
        exact not_isUnit_sl2_one_zero_imp_isUnit_one_one hp hk M hc) *
      (weilCongruenceW hA)⁻¹)

private lemma modChart1_neg {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate) {p k : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hk : 0 < k) (hkill : ∀ x : A, (p ^ k) • x = 0)
    (M : SL(2, ZMod (p ^ k))) (hc : IsUnit (M 1 0)) (hnc : IsUnit ((-M) 1 0)) :
    modChart1 hA hp hp_odd hk hkill (-M) hnc =
      modChart1 hA hp hp_odd hk hkill M hc * weilCongruenceD hA hp hp_odd hk hkill (-1) := by
  have hu : hnc.unit = -hc.unit := by
    ext
    change (hnc.unit : ZMod (p ^ k)) = -((hc.unit : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))
    rw [IsUnit.unit_spec, IsUnit.unit_spec]; rfl
  have h00 : (-M) 0 0 * (hnc.unit⁻¹ : (ZMod (p ^ k))ˣ).val =
      M 0 0 * (hc.unit⁻¹ : (ZMod (p ^ k))ˣ).val := by
    rw [hu, sl_neg_apply]; simp
  have h11 : (hnc.unit⁻¹ : (ZMod (p ^ k))ˣ).val * (-M) 1 1 =
      (hc.unit⁻¹ : (ZMod (p ^ k))ˣ).val * M 1 1 := by
    rw [hu, sl_neg_apply]; simp
  change A.weilCongruenceU ((-M) 0 0 * (hnc.unit⁻¹ : (ZMod (p ^ k))ˣ).val) *
      weilCongruenceD hA hp hp_odd hk hkill hnc.unit * weilCongruenceW hA *
      A.weilCongruenceU ((hnc.unit⁻¹ : (ZMod (p ^ k))ˣ).val * (-M) 1 1) =
    A.weilCongruenceU (M 0 0 * (hc.unit⁻¹ : (ZMod (p ^ k))ˣ).val) *
      weilCongruenceD hA hp hp_odd hk hkill hc.unit * weilCongruenceW hA *
      A.weilCongruenceU ((hc.unit⁻¹ : (ZMod (p ^ k))ˣ).val * M 1 1) *
      weilCongruenceD hA hp hp_odd hk hkill (-1)
  rw [h00, h11, hu, show -hc.unit = hc.unit * (-1) by ext; simp,
    weilCongruenceD_mul hA hp hp_odd hk hkill]
  have hcomm1 : weilCongruenceD hA hp hp_odd hk hkill (-1) * weilCongruenceW hA =
      weilCongruenceW hA * weilCongruenceD hA hp hp_odd hk hkill (-1) := by
    simpa using weilCongruenceD_mul_weilCongruenceW hA hp hp_odd hk hkill (-1)
  have hcomm2 : weilCongruenceD hA hp hp_odd hk hkill (-1) *
      A.weilCongruenceU ((hc.unit⁻¹ : (ZMod (p ^ k))ˣ).val * M 1 1) =
      A.weilCongruenceU ((hc.unit⁻¹ : (ZMod (p ^ k))ˣ).val * M 1 1) *
        weilCongruenceD hA hp hp_odd hk hkill (-1) := by
    have h := weilCongruenceD_mul_weilCongruenceU hA hp hp_odd hk hkill (-1)
      ((hc.unit⁻¹ : (ZMod (p ^ k))ˣ).val * M 1 1)
    simpa using h
  calc A.weilCongruenceU (M 0 0 * (hc.unit⁻¹ : (ZMod (p ^ k))ˣ).val) *
        (weilCongruenceD hA hp hp_odd hk hkill hc.unit *
          weilCongruenceD hA hp hp_odd hk hkill (-1)) *
        weilCongruenceW hA * A.weilCongruenceU ((hc.unit⁻¹ : (ZMod (p ^ k))ˣ).val * M 1 1)
      = A.weilCongruenceU (M 0 0 * (hc.unit⁻¹ : (ZMod (p ^ k))ˣ).val) *
          weilCongruenceD hA hp hp_odd hk hkill hc.unit *
          (weilCongruenceD hA hp hp_odd hk hkill (-1) * weilCongruenceW hA) *
          A.weilCongruenceU ((hc.unit⁻¹ : (ZMod (p ^ k))ˣ).val * M 1 1) := by
          simp only [mul_assoc]
    _ = A.weilCongruenceU (M 0 0 * (hc.unit⁻¹ : (ZMod (p ^ k))ˣ).val) *
          weilCongruenceD hA hp hp_odd hk hkill hc.unit * weilCongruenceW hA *
          (weilCongruenceD hA hp hp_odd hk hkill (-1) *
            A.weilCongruenceU ((hc.unit⁻¹ : (ZMod (p ^ k))ˣ).val * M 1 1)) := by
          rw [hcomm1]; simp only [mul_assoc]
    _ = A.weilCongruenceU (M 0 0 * (hc.unit⁻¹ : (ZMod (p ^ k))ˣ).val) *
          weilCongruenceD hA hp hp_odd hk hkill hc.unit * weilCongruenceW hA *
          A.weilCongruenceU ((hc.unit⁻¹ : (ZMod (p ^ k))ˣ).val * M 1 1) *
          weilCongruenceD hA hp hp_odd hk hkill (-1) := by
          rw [hcomm2]; simp only [mul_assoc]

private lemma modChart1_mul_S {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate) {p k : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hk : 0 < k) (hkill : ∀ x : A, (p ^ k) • x = 0)
    (M : SL(2, ZMod (p ^ k))) (hc : IsUnit (M 1 0))
    (hd : IsUnit ((M * slS (ZMod (p ^ k))) 1 0)) :
    modChart1 hA hp hp_odd hk hkill M hc * weilCongruenceW hA =
      modChart1 hA hp hp_odd hk hkill (M * slS (ZMod (p ^ k))) hd := by
  let Sm : SL(2, ZMod (p ^ k)) := slS (ZMod (p ^ k))
  have hc' : (M * Sm) 1 0 = M 1 1 := mul_slS_10 M
  have hd' : (M * Sm) 1 1 = -M 1 0 := mul_slS_11 M
  have ha' : (M * Sm) 0 0 = M 0 1 := mul_slS_00 M
  let c := hc.unit
  let d := hd.unit
  have hc_val : (c : ZMod (p ^ k)) = M 1 0 := rfl
  have hd_val : (d : ZMod (p ^ k)) = M 1 1 := by rw [IsUnit.unit_spec, hc']
  let x : (ZMod (p ^ k))ˣ := c⁻¹ * d
  have hx_val : (x : ZMod (p ^ k)) = (c⁻¹ : (ZMod (p ^ k))ˣ).val * M 1 1 := by simp [x, hd_val]
  have hdet := sl_det_eq_one M
  have hLHS : modChart1 hA hp hp_odd hk hkill M hc * weilCongruenceW hA =
      A.weilCongruenceU (M 0 0 * c⁻¹.val) * weilCongruenceD hA hp hp_odd hk hkill c *
        (weilCongruenceW hA * A.weilCongruenceU x.val * weilCongruenceW hA) := by
    change (A.weilCongruenceU (M 0 0 * c⁻¹.val) * weilCongruenceD hA hp hp_odd hk hkill c *
        weilCongruenceW hA * A.weilCongruenceU (c⁻¹.val * M 1 1)) * weilCongruenceW hA = _
    rw [← hx_val]; simp only [mul_assoc]
  rw [hLHS, weilCongruenceW_mul_weilCongruenceU_mul_weilCongruenceW hA hp hp_odd hk hkill x]
  have hc_inv : c⁻¹.val * c.val = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hd_inv : d⁻¹.val * d.val = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h1 : -x⁻¹.val = -(c.val * d⁻¹.val) := by
    simp only [x, mul_inv_rev, inv_inv, Units.val_mul]; rw [mul_comm]
  have h2 : weilCongruenceD hA hp hp_odd hk hkill c * A.weilCongruenceU (-x⁻¹.val) =
      A.weilCongruenceU (-((c⁻¹ : (ZMod (p ^ k))ˣ).val * d⁻¹.val)) *
        weilCongruenceD hA hp hp_odd hk hkill c := by
    rw [weilCongruenceD_mul_weilCongruenceU hA hp hp_odd hk hkill, h1]
    congr 2
    calc c⁻¹.val ^ 2 * -(c.val * d⁻¹.val)
        = -(c⁻¹.val * (c⁻¹.val * c.val) * d⁻¹.val) := by ring
      _ = -(c⁻¹.val * d⁻¹.val) := by rw [hc_inv, mul_one]
  have h3 : A.weilCongruenceU (M 0 0 * c⁻¹.val) *
      A.weilCongruenceU (-((c⁻¹ : (ZMod (p ^ k))ˣ).val * d⁻¹.val)) =
      A.weilCongruenceU ((M * Sm) 0 0 * d⁻¹.val) := by
    rw [← weilCongruenceU_add hp_odd.pow hkill, ha']; congr 1; apply eq_of_sub_eq_zero
    calc M 0 0 * c⁻¹.val + -(c⁻¹.val * d⁻¹.val) - M 0 1 * d⁻¹.val
        = M 0 0 * c⁻¹.val * (d⁻¹.val * d.val) - c⁻¹.val * d⁻¹.val -
            M 0 1 * d⁻¹.val * (c⁻¹.val * c.val) := by
          rw [hd_inv, hc_inv, mul_one, mul_one]; ring
      _ = c⁻¹.val * d⁻¹.val * (M 0 0 * d.val - M 0 1 * c.val - 1) := by ring
      _ = c⁻¹.val * d⁻¹.val * (M 0 0 * M 1 1 - M 0 1 * M 1 0 - 1) := by rw [hc_val, hd_val]
      _ = 0 := by rw [hdet, sub_self, mul_zero]
  have h4 : weilCongruenceD hA hp hp_odd hk hkill c * weilCongruenceD hA hp hp_odd hk hkill x =
      weilCongruenceD hA hp hp_odd hk hkill d := by
    rw [← weilCongruenceD_mul hA hp hp_odd hk hkill]; congr 1; simp [x]
  have h5 : (d⁻¹ : (ZMod (p ^ k))ˣ).val * (M * Sm) 1 1 = -x⁻¹.val := by
    rw [hd', h1, hc_val]; ring
  dsimp [modChart1]
  calc A.weilCongruenceU (M 0 0 * c⁻¹.val) * weilCongruenceD hA hp hp_odd hk hkill c *
        (A.weilCongruenceU (-x⁻¹.val) * weilCongruenceD hA hp hp_odd hk hkill x *
          weilCongruenceW hA * A.weilCongruenceU (-x⁻¹.val))
      = (A.weilCongruenceU (M 0 0 * c⁻¹.val) *
          (weilCongruenceD hA hp hp_odd hk hkill c * A.weilCongruenceU (-x⁻¹.val))) *
          weilCongruenceD hA hp hp_odd hk hkill x * weilCongruenceW hA *
          A.weilCongruenceU (-x⁻¹.val) := by
        simp only [mul_assoc]
    _ = (A.weilCongruenceU (M 0 0 * c⁻¹.val) *
          A.weilCongruenceU (-((c⁻¹ : (ZMod (p ^ k))ˣ).val * d⁻¹.val))) *
          (weilCongruenceD hA hp hp_odd hk hkill c *
            weilCongruenceD hA hp hp_odd hk hkill x) *
          weilCongruenceW hA * A.weilCongruenceU (-x⁻¹.val) := by
        rw [h2]; simp only [mul_assoc]
    _ = A.weilCongruenceU ((M * Sm) 0 0 * d⁻¹.val) *
          weilCongruenceD hA hp hp_odd hk hkill d *
          weilCongruenceW hA * A.weilCongruenceU (d⁻¹.val * (M * Sm) 1 1) := by
        rw [h3, h4, h5]

private lemma modChart1_congr {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate) {p k : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hk : 0 < k) (hkill : ∀ x : A, (p ^ k) • x = 0)
    {N₁ N₂ : SL(2, ZMod (p ^ k))} (h : N₁ = N₂)
    (h₁ : IsUnit (N₁ 1 0)) (h₂ : IsUnit (N₂ 1 0)) :
    modChart1 hA hp hp_odd hk hkill N₁ h₁ = modChart1 hA hp hp_odd hk hkill N₂ h₂ := by
  subst h; rfl

private lemma modFun_mul_S {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate) {p k : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hk : 0 < k) (hkill : ∀ x : A, (p ^ k) • x = 0)
    (M : SL(2, ZMod (p ^ k))) :
    modFun hA hp hp_odd hk hkill (M * slS (ZMod (p ^ k))) =
      modFun hA hp hp_odd hk hkill M * weilCongruenceW hA := by
  let Sm : SL(2, ZMod (p ^ k)) := slS (ZMod (p ^ k))
  have hSm2 : Sm * Sm = -1 := slS_mul_slS _
  by_cases hc : IsUnit (M 1 0)
  · by_cases hcs : IsUnit ((M * Sm) 1 0)
    · rw [modFun, dite_eq_left hcs, modFun, dite_eq_left hc]
      exact (modChart1_mul_S hA hp hp_odd hk hkill M hc hcs).symm
    · rw [modFun, dite_eq_right hcs, modFun, dite_eq_left hc]
      have hneg : IsUnit (((-M) : SL(2, ZMod (p ^ k))) 1 0) := by
        rw [sl_neg_apply]; exact hc.neg
      have hMS2 : M * Sm * Sm = -M := by rw [mul_assoc, hSm2, mul_neg_one]
      rw [modChart1_congr hA hp hp_odd hk hkill hMS2 _ hneg,
        modChart1_neg hA hp hp_odd hk hkill M hc hneg,
        ← weilCongruenceW_sq_eq_weilCongruenceD_neg_one hA hp hp_odd hk hkill, sq]
      simp [mul_assoc]
  · have hcs : IsUnit ((M * Sm) 1 0) := by
      rw [mul_slS_10]
      exact not_isUnit_sl2_one_zero_imp_isUnit_one_one hp hk M hc
    rw [modFun, dite_eq_left hcs, modFun, dite_eq_right hc]
    simp [mul_assoc]

private lemma modFun_mul_neg_S {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate) {p k : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hk : 0 < k) (hkill : ∀ x : A, (p ^ k) • x = 0)
    (Q : SL(2, ZMod (p ^ k))) :
    modFun hA hp hp_odd hk hkill (Q * -slS (ZMod (p ^ k))) =
      modFun hA hp hp_odd hk hkill Q * (weilCongruenceW hA)⁻¹ := by
  let Sm : SL(2, ZMod (p ^ k)) := slS (ZMod (p ^ k))
  have hSmS : Sm * Sm = -1 := slS_mul_slS _
  have hq := modFun_mul_S hA hp hp_odd hk hkill (Q * (-Sm))
  rw [mul_assoc, neg_mul, hSmS, neg_neg, mul_one] at hq
  exact eq_mul_inv_of_mul_eq hq.symm

private lemma modFun_T_mul {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate) {p k : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hk : 0 < k) (hkill : ∀ x : A, (p ^ k) • x = 0)
    (x : ZMod (p ^ k)) (M : SL(2, ZMod (p ^ k))) :
    modFun hA hp hp_odd hk hkill (slT x * M) =
      A.weilCongruenceU x * modFun hA hp hp_odd hk hkill M := by
  let Tx : SL(2, ZMod (p ^ k)) := slT x
  have h10 : ∀ N : SL(2, ZMod (p ^ k)), (Tx * N) 1 0 = N 1 0 := slT_mul_10 x
  have h11 : ∀ N : SL(2, ZMod (p ^ k)), (Tx * N) 1 1 = N 1 1 := slT_mul_11 x
  have h00 : ∀ N : SL(2, ZMod (p ^ k)), (Tx * N) 0 0 = N 0 0 + x * N 1 0 := slT_mul_00 x
  have hChart (N : SL(2, ZMod (p ^ k))) (hc : IsUnit (N 1 0)) (hc' : IsUnit ((Tx * N) 1 0)) :
      modChart1 hA hp hp_odd hk hkill (Tx * N) hc' =
        A.weilCongruenceU x * modChart1 hA hp hp_odd hk hkill N hc := by
    have hu : hc'.unit = hc.unit := by ext; exact h10 N
    have h11' : (Tx * N) 1 1 = N 1 1 := h11 N
    have h00' : (Tx * N) 0 0 = N 0 0 + x * N 1 0 := h00 N
    change A.weilCongruenceU ((Tx * N) 0 0 * (hc'.unit⁻¹ : (ZMod (p ^ k))ˣ).val) *
        weilCongruenceD hA hp hp_odd hk hkill hc'.unit * weilCongruenceW hA *
        A.weilCongruenceU ((hc'.unit⁻¹ : (ZMod (p ^ k))ˣ).val * (Tx * N) 1 1) =
      A.weilCongruenceU x * (A.weilCongruenceU (N 0 0 * (hc.unit⁻¹ : (ZMod (p ^ k))ˣ).val) *
        weilCongruenceD hA hp hp_odd hk hkill hc.unit * weilCongruenceW hA *
        A.weilCongruenceU ((hc.unit⁻¹ : (ZMod (p ^ k))ˣ).val * N 1 1))
    have hmul_unit : N 1 0 * (hc.unit⁻¹ : (ZMod (p ^ k))ˣ).val = 1 := by
      conv_lhs => arg 1; rw [← hc.unit_spec]
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [hu, h11', h00', add_mul, mul_assoc x (N 1 0), hmul_unit,
      mul_one, add_comm (N 0 0 * _), weilCongruenceU_add hp_odd.pow hkill]
    simp only [mul_assoc]
  by_cases hc : IsUnit (M 1 0)
  · have hc' : IsUnit ((Tx * M) 1 0) := by rwa [h10]
    rw [modFun, dite_eq_left hc', modFun, dite_eq_left hc, hChart M hc hc']
  · have hc' : ¬ IsUnit ((Tx * M) 1 0) := by rwa [h10]
    rw [modFun, dite_eq_right hc', modFun, dite_eq_right hc]
    have hmul : (Tx * M) * slS (ZMod (p ^ k)) = Tx * (M * slS (ZMod (p ^ k))) := mul_assoc _ _ _
    have hMS : IsUnit ((M * slS (ZMod (p ^ k))) 1 0) := by
      rw [mul_slS_10]; exact not_isUnit_sl2_one_zero_imp_isUnit_one_one hp hk M hc
    have hTMS : IsUnit ((Tx * (M * slS (ZMod (p ^ k)))) 1 0) := by rwa [h10]
    rw [modChart1_congr hA hp hp_odd hk hkill hmul _ hTMS, hChart _ hMS hTMS, mul_assoc]

private lemma modFun_D_mul {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate) {p k : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hk : 0 < k) (hkill : ∀ x : A, (p ^ k) • x = 0)
    (a : (ZMod (p ^ k))ˣ) (M : SL(2, ZMod (p ^ k))) :
    modFun hA hp hp_odd hk hkill (slD a * M) =
      weilCongruenceD hA hp hp_odd hk hkill a * modFun hA hp hp_odd hk hkill M := by
  let Da : SL(2, ZMod (p ^ k)) := slD a
  have h10 : ∀ N : SL(2, ZMod (p ^ k)), (Da * N) 1 0 = a.val * N 1 0 := slD_mul_10 a
  have h11 : ∀ N : SL(2, ZMod (p ^ k)), (Da * N) 1 1 = a.val * N 1 1 := slD_mul_11 a
  have h00 : ∀ N : SL(2, ZMod (p ^ k)), (Da * N) 0 0 = a⁻¹.val * N 0 0 := slD_mul_00 a
  have hChart (N : SL(2, ZMod (p ^ k))) (hc : IsUnit (N 1 0)) (hc' : IsUnit ((Da * N) 1 0)) :
      modChart1 hA hp hp_odd hk hkill (Da * N) hc' =
        weilCongruenceD hA hp hp_odd hk hkill a * modChart1 hA hp hp_odd hk hkill N hc := by
    have hu : hc'.unit = a * hc.unit := by ext; simpa using h10 N
    have h11' : (Da * N) 1 1 = a.val * N 1 1 := h11 N
    have h00' : (Da * N) 0 0 = a⁻¹.val * N 0 0 := h00 N
    change A.weilCongruenceU ((Da * N) 0 0 * (hc'.unit⁻¹ : (ZMod (p ^ k))ˣ).val) *
        weilCongruenceD hA hp hp_odd hk hkill hc'.unit * weilCongruenceW hA *
        A.weilCongruenceU ((hc'.unit⁻¹ : (ZMod (p ^ k))ˣ).val * (Da * N) 1 1) =
      weilCongruenceD hA hp hp_odd hk hkill a *
        (A.weilCongruenceU (N 0 0 * (hc.unit⁻¹ : (ZMod (p ^ k))ˣ).val) *
          weilCongruenceD hA hp hp_odd hk hkill hc.unit * weilCongruenceW hA *
          A.weilCongruenceU ((hc.unit⁻¹ : (ZMod (p ^ k))ˣ).val * N 1 1))
    rw [hu, h11', h00', weilCongruenceD_mul hA hp hp_odd hk hkill]
    have h00'' : a⁻¹.val * N 0 0 * ((a * hc.unit)⁻¹ : (ZMod (p ^ k))ˣ).val =
        (a⁻¹ : (ZMod (p ^ k))ˣ).val ^ 2 * (N 0 0 * (hc.unit⁻¹ : (ZMod (p ^ k))ˣ).val) := by
      simp only [mul_inv_rev, Units.val_mul, sq]; ring
    have h11'' : ((a * hc.unit)⁻¹ : (ZMod (p ^ k))ˣ).val * (a.val * N 1 1) =
        (hc.unit⁻¹ : (ZMod (p ^ k))ˣ).val * N 1 1 := by
      simp only [mul_inv_rev, Units.val_mul]
      rw [mul_assoc, ← mul_assoc a⁻¹.val a.val, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, one_mul]
    rw [h00'', h11'']
    have hcomm := weilCongruenceD_mul_weilCongruenceU hA hp hp_odd hk hkill a
      (N 0 0 * (hc.unit⁻¹ : (ZMod (p ^ k))ˣ).val)
    rw [← mul_assoc (A.weilCongruenceU _), ← hcomm, mul_assoc]
    simp only [mul_assoc]
  by_cases hc : IsUnit (M 1 0)
  · have hc' : IsUnit ((Da * M) 1 0) := by rw [h10]; exact a.isUnit.mul hc
    rw [modFun, dite_eq_left hc', modFun, dite_eq_left hc, hChart M hc hc']
  · have hc' : ¬ IsUnit ((Da * M) 1 0) := by
      rw [h10]; intro h; exact hc (a.isUnit.mul_left_iff.mp h)
    rw [modFun, dite_eq_right hc', modFun, dite_eq_right hc]
    have hmul : (Da * M) * slS (ZMod (p ^ k)) = Da * (M * slS (ZMod (p ^ k))) := mul_assoc _ _ _
    have hMS : IsUnit ((M * slS (ZMod (p ^ k))) 1 0) := by
      rw [mul_slS_10]; exact not_isUnit_sl2_one_zero_imp_isUnit_one_one hp hk M hc
    have hDMS : IsUnit ((Da * (M * slS (ZMod (p ^ k)))) 1 0) := by
      rw [h10]; exact a.isUnit.mul hMS
    rw [modChart1_congr hA hp hp_odd hk hkill hmul _ hDMS, hChart _ hMS hDMS, mul_assoc]

private lemma modFun_mul_T_one {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate) {p k : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hk : 0 < k) (hkill : ∀ x : A, (p ^ k) • x = 0)
    (M : SL(2, ZMod (p ^ k))) :
    modFun hA hp hp_odd hk hkill (M * slT 1) =
      modFun hA hp hp_odd hk hkill M * A.weilCongruenceU (1 : ZMod (p ^ k)) := by
  let T1 : SL(2, ZMod (p ^ k)) := slT 1
  let Sm : SL(2, ZMod (p ^ k)) := slS (ZMod (p ^ k))
  have h10 : (M * T1) 1 0 = M 1 0 := mul_slT_10 M 1
  have h00 : (M * T1) 0 0 = M 0 0 := mul_slT_00 M 1
  have h11 : (M * T1) 1 1 = M 1 0 + M 1 1 := by rw [mul_slT_11, mul_one]
  by_cases hc : IsUnit (M 1 0)
  · have hc' : IsUnit ((M * T1) 1 0) := by rwa [h10]
    rw [modFun, dite_eq_left hc', modFun, dite_eq_left hc]
    have hu : hc'.unit = hc.unit := by ext; exact h10
    change A.weilCongruenceU ((M * T1) 0 0 * (hc'.unit⁻¹ : (ZMod (p ^ k))ˣ).val) *
        weilCongruenceD hA hp hp_odd hk hkill hc'.unit * weilCongruenceW hA *
        A.weilCongruenceU ((hc'.unit⁻¹ : (ZMod (p ^ k))ˣ).val * (M * T1) 1 1) =
      A.weilCongruenceU (M 0 0 * (hc.unit⁻¹ : (ZMod (p ^ k))ˣ).val) *
        weilCongruenceD hA hp hp_odd hk hkill hc.unit * weilCongruenceW hA *
        A.weilCongruenceU ((hc.unit⁻¹ : (ZMod (p ^ k))ˣ).val * M 1 1) *
        A.weilCongruenceU (1 : ZMod (p ^ k))
    have hmul_unit : (hc.unit⁻¹ : (ZMod (p ^ k))ˣ).val * M 1 0 = 1 := by
      conv_lhs => arg 2; rw [← hc.unit_spec]
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [hu, h00, h11, mul_add, hmul_unit, add_comm 1, weilCongruenceU_add hp_odd.pow hkill]
    simp only [mul_assoc]
  · have hc' : ¬ IsUnit ((M * T1) 1 0) := by rwa [h10]
    rw [modFun, dite_eq_right hc', modFun, dite_eq_right hc]
    have hd : IsUnit (M 1 1) := not_isUnit_sl2_one_zero_imp_isUnit_one_one hp hk M hc
    have hd' : IsUnit (M 1 0 + M 1 1) := by
      have h := not_isUnit_sl2_one_zero_imp_isUnit_one_one hp hk (M * T1) hc'
      rwa [h11] at h
    have hMS_10 : IsUnit ((M * Sm) 1 0) := by rw [mul_slS_10]; exact hd
    have hMTS_10 : IsUnit ((M * T1 * Sm) 1 0) := by rw [mul_slS_10, h11]; exact hd'
    have hcongr1 : modChart1 hA hp hp_odd hk hkill (M * T1 * Sm)
        (by rw [mul_slS_10]; exact not_isUnit_sl2_one_zero_imp_isUnit_one_one hp hk (M * T1) hc') =
        modChart1 hA hp hp_odd hk hkill (M * T1 * Sm) hMTS_10 := rfl
    have hcongr2 : modChart1 hA hp hp_odd hk hkill (M * Sm)
        (by rw [mul_slS_10]; exact not_isUnit_sl2_one_zero_imp_isUnit_one_one hp hk M hc) =
        modChart1 hA hp hp_odd hk hkill (M * Sm) hMS_10 := rfl
    rw [hcongr1, hcongr2]
    suffices h : modChart1 hA hp hp_odd hk hkill (M * T1 * Sm) hMTS_10 =
        modChart1 hA hp hp_odd hk hkill (M * Sm) hMS_10 * (weilCongruenceW hA)⁻¹ *
          A.weilCongruenceU (1 : ZMod (p ^ k)) * weilCongruenceW hA by
      rw [h]; simp only [mul_assoc, mul_inv_cancel, mul_one]
    have hw_inv : (weilCongruenceW hA)⁻¹ =
        weilCongruenceD hA hp hp_odd hk hkill (-1) * weilCongruenceW hA := by
      have hsq := weilCongruenceW_sq_eq_weilCongruenceD_neg_one hA hp hp_odd hk hkill
      apply mul_right_cancel (b := weilCongruenceW hA)
      rw [inv_mul_cancel]
      symm
      calc weilCongruenceD hA hp hp_odd hk hkill (-1) * weilCongruenceW hA * weilCongruenceW hA
          = weilCongruenceD hA hp hp_odd hk hkill (-1) * (weilCongruenceW hA ^ 2) := by
            rw [sq, mul_assoc]
        _ = weilCongruenceD hA hp hp_odd hk hkill (-1) *
              weilCongruenceD hA hp hp_odd hk hkill (-1) := by rw [hsq]
        _ = weilCongruenceD hA hp hp_odd hk hkill 1 := by
            rw [← weilCongruenceD_mul hA hp hp_odd hk hkill, neg_one_mul, neg_neg]
        _ = 1 := weilCongruenceD_one hA hp hp_odd hk hkill
    have hSinvTS : (weilCongruenceW hA)⁻¹ * A.weilCongruenceU (1 : ZMod (p ^ k)) *
        weilCongruenceW hA =
        A.weilCongruenceU (-1 : ZMod (p ^ k)) * (weilCongruenceW hA)⁻¹ *
          A.weilCongruenceU (-1 : ZMod (p ^ k)) := by
      rw [hw_inv]
      have hcomm := weilCongruenceD_mul_weilCongruenceU hA hp hp_odd hk hkill (-1) (-1)
      rw [inv_neg, inv_one, Units.val_neg, Units.val_one, neg_sq, one_pow, one_mul] at hcomm
      have h1_u : (1 : ZMod (p ^ k)) = (1 : (ZMod (p ^ k))ˣ).val := rfl
      calc weilCongruenceD hA hp hp_odd hk hkill (-1) * weilCongruenceW hA *
            A.weilCongruenceU (1 : ZMod (p ^ k)) * weilCongruenceW hA
          = weilCongruenceD hA hp hp_odd hk hkill (-1) *
              (weilCongruenceW hA * A.weilCongruenceU (1 : (ZMod (p ^ k))ˣ).val *
                weilCongruenceW hA) := by
            simp only [mul_assoc, h1_u]
        _ = weilCongruenceD hA hp hp_odd hk hkill (-1) *
              (A.weilCongruenceU (-1 : ZMod (p ^ k)) *
                weilCongruenceD hA hp hp_odd hk hkill 1 *
                weilCongruenceW hA * A.weilCongruenceU (-1 : ZMod (p ^ k))) := by
            rw [weilCongruenceW_mul_weilCongruenceU_mul_weilCongruenceW hA hp hp_odd hk hkill 1]
            simp
        _ = (weilCongruenceD hA hp hp_odd hk hkill (-1) *
              A.weilCongruenceU (-1 : ZMod (p ^ k))) *
              weilCongruenceW hA * A.weilCongruenceU (-1 : ZMod (p ^ k)) := by
            rw [weilCongruenceD_one hA hp hp_odd hk hkill, mul_one]; simp only [mul_assoc]
        _ = A.weilCongruenceU (-1 : ZMod (p ^ k)) *
              (weilCongruenceD hA hp hp_odd hk hkill (-1) * weilCongruenceW hA) *
              A.weilCongruenceU (-1 : ZMod (p ^ k)) := by
            rw [hcomm]; simp only [mul_assoc]
    rw [mul_assoc _ (weilCongruenceW hA)⁻¹ _, mul_assoc _ ((weilCongruenceW hA)⁻¹ * _) _, hSinvTS]
    let d := hMS_10.unit
    let d' := hMTS_10.unit
    have hd_val : d.val = M 1 1 := by rw [IsUnit.unit_spec, mul_slS_10]
    have hd'_val : d'.val = M 1 0 + M 1 1 := by rw [IsUnit.unit_spec, mul_slS_10, h11]
    let y : (ZMod (p ^ k))ˣ := -(d⁻¹ * d')
    have hy_val : y.val = -((d⁻¹ : (ZMod (p ^ k))ˣ).val * M 1 0 + 1) := by
      simp only [y, Units.val_neg, Units.val_mul, hd'_val, mul_add]
      rw [show (d⁻¹ : (ZMod (p ^ k))ˣ).val * M 1 1 = 1 from by
        rw [← hd_val, ← Units.val_mul, inv_mul_cancel, Units.val_one]]
    have hMS_00 : (M * Sm) 0 0 = M 0 1 := mul_slS_00 M
    have hMS_11 : (M * Sm) 1 1 = -M 1 0 := mul_slS_11 M
    have hMTS_00 : (M * T1 * Sm) 0 0 = M 0 0 + M 0 1 := by
      rw [mul_slS_00, sl_mul_apply]; simp [T1]
    have hMTS_11 : (M * T1 * Sm) 1 1 = -M 1 0 := by
      rw [mul_slS_11, h10]
    have hdet := sl_det_eq_one M
    have hwyw : weilCongruenceW hA * A.weilCongruenceU y.val * (weilCongruenceW hA)⁻¹ =
        A.weilCongruenceU (-y⁻¹.val) * weilCongruenceD hA hp hp_odd hk hkill (-y) *
          weilCongruenceW hA * A.weilCongruenceU (-y⁻¹.val) := by
      rw [hw_inv]
      have hcomm1 : weilCongruenceD hA hp hp_odd hk hkill (-1) * weilCongruenceW hA =
          weilCongruenceW hA * weilCongruenceD hA hp hp_odd hk hkill (-1) := by
        simpa using weilCongruenceD_mul_weilCongruenceW hA hp hp_odd hk hkill (-1)
      have hcomm2' : A.weilCongruenceU (-y⁻¹.val) * weilCongruenceD hA hp hp_odd hk hkill (-1) =
          weilCongruenceD hA hp hp_odd hk hkill (-1) * A.weilCongruenceU (-y⁻¹.val) := by
        simpa using (weilCongruenceD_mul_weilCongruenceU hA hp hp_odd hk hkill (-1) (-y⁻¹.val)).symm
      have hDneg : weilCongruenceD hA hp hp_odd hk hkill y *
          weilCongruenceD hA hp hp_odd hk hkill (-1) =
          weilCongruenceD hA hp hp_odd hk hkill (-y) := by
        rw [← weilCongruenceD_mul hA hp hp_odd hk hkill]; simp
      calc weilCongruenceW hA * A.weilCongruenceU y.val *
            (weilCongruenceD hA hp hp_odd hk hkill (-1) * weilCongruenceW hA)
          = (weilCongruenceW hA * A.weilCongruenceU y.val * weilCongruenceW hA) *
              weilCongruenceD hA hp hp_odd hk hkill (-1) := by
            rw [hcomm1]; simp only [mul_assoc]
        _ = (A.weilCongruenceU (-y⁻¹.val) * weilCongruenceD hA hp hp_odd hk hkill y *
              weilCongruenceW hA * A.weilCongruenceU (-y⁻¹.val)) *
              weilCongruenceD hA hp hp_odd hk hkill (-1) := by
            rw [weilCongruenceW_mul_weilCongruenceU_mul_weilCongruenceW hA hp hp_odd hk hkill y]
        _ = A.weilCongruenceU (-y⁻¹.val) * weilCongruenceD hA hp hp_odd hk hkill y *
              (weilCongruenceW hA * weilCongruenceD hA hp hp_odd hk hkill (-1)) *
              A.weilCongruenceU (-y⁻¹.val) := by
            simp only [mul_assoc] at hcomm2' ⊢
            rw [hcomm2', ← mul_assoc (weilCongruenceW hA)
              (weilCongruenceD hA hp hp_odd hk hkill (-1)) _]
        _ = A.weilCongruenceU (-y⁻¹.val) * (weilCongruenceD hA hp hp_odd hk hkill y *
              weilCongruenceD hA hp hp_odd hk hkill (-1)) *
              weilCongruenceW hA * A.weilCongruenceU (-y⁻¹.val) := by
            rw [← hcomm1]; simp only [mul_assoc]
        _ = A.weilCongruenceU (-y⁻¹.val) * weilCongruenceD hA hp hp_odd hk hkill (-y) *
              weilCongruenceW hA * A.weilCongruenceU (-y⁻¹.val) := by
            rw [hDneg]
    change A.weilCongruenceU ((M * T1 * Sm) 0 0 * d'⁻¹.val) *
        weilCongruenceD hA hp hp_odd hk hkill d' * weilCongruenceW hA *
        A.weilCongruenceU (d'⁻¹.val * (M * T1 * Sm) 1 1) =
      A.weilCongruenceU ((M * Sm) 0 0 * d⁻¹.val) *
        weilCongruenceD hA hp hp_odd hk hkill d * weilCongruenceW hA *
        A.weilCongruenceU (d⁻¹.val * (M * Sm) 1 1) *
        (A.weilCongruenceU (-1 : ZMod (p ^ k)) * (weilCongruenceW hA)⁻¹ *
          A.weilCongruenceU (-1 : ZMod (p ^ k)))
    rw [hMS_00, hMS_11, hMTS_00, hMTS_11]
    have hmerge1 : A.weilCongruenceU (d⁻¹.val * -M 1 0) *
        A.weilCongruenceU (-1 : ZMod (p ^ k)) = A.weilCongruenceU y.val := by
      rw [← weilCongruenceU_add hp_odd.pow hkill, hy_val]; ring_nf
    symm
    calc A.weilCongruenceU (M 0 1 * d⁻¹.val) * weilCongruenceD hA hp hp_odd hk hkill d *
          weilCongruenceW hA * A.weilCongruenceU (d⁻¹.val * -M 1 0) *
          (A.weilCongruenceU (-1 : ZMod (p ^ k)) * (weilCongruenceW hA)⁻¹ *
            A.weilCongruenceU (-1 : ZMod (p ^ k)))
        = A.weilCongruenceU (M 0 1 * d⁻¹.val) * weilCongruenceD hA hp hp_odd hk hkill d *
            (weilCongruenceW hA * (A.weilCongruenceU (d⁻¹.val * -M 1 0) *
              A.weilCongruenceU (-1 : ZMod (p ^ k))) * (weilCongruenceW hA)⁻¹) *
            A.weilCongruenceU (-1 : ZMod (p ^ k)) := by
          simp only [mul_assoc]
      _ = A.weilCongruenceU (M 0 1 * d⁻¹.val) * weilCongruenceD hA hp hp_odd hk hkill d *
            (A.weilCongruenceU (-y⁻¹.val) * weilCongruenceD hA hp hp_odd hk hkill (-y) *
              weilCongruenceW hA * A.weilCongruenceU (-y⁻¹.val)) *
            A.weilCongruenceU (-1 : ZMod (p ^ k)) := by
          rw [hmerge1, hwyw]
      _ = A.weilCongruenceU (M 0 1 * d⁻¹.val) *
            (weilCongruenceD hA hp hp_odd hk hkill d * A.weilCongruenceU (-y⁻¹.val)) *
            weilCongruenceD hA hp hp_odd hk hkill (-y) * weilCongruenceW hA *
            (A.weilCongruenceU (-y⁻¹.val) * A.weilCongruenceU (-1 : ZMod (p ^ k))) := by
          simp only [mul_assoc]
      _ = A.weilCongruenceU (M 0 1 * d⁻¹.val + d⁻¹.val ^ 2 * -y⁻¹.val) *
            weilCongruenceD hA hp hp_odd hk hkill (d * (-y)) * weilCongruenceW hA *
            A.weilCongruenceU (-y⁻¹.val + -1) := by
          rw [weilCongruenceD_mul_weilCongruenceU hA hp hp_odd hk hkill,
            ← mul_assoc (A.weilCongruenceU _),
            ← weilCongruenceU_add hp_odd.pow hkill, ← weilCongruenceU_add hp_odd.pow hkill,
            mul_assoc (A.weilCongruenceU _), ← weilCongruenceD_mul hA hp hp_odd hk hkill]
      _ = A.weilCongruenceU ((M 0 0 + M 0 1) * d'⁻¹.val) *
            weilCongruenceD hA hp hp_odd hk hkill d' *
            weilCongruenceW hA * A.weilCongruenceU (d'⁻¹.val * -M 1 0) := by
          have hd_inv : d⁻¹.val * d.val = 1 := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
          have hd'_inv : d'⁻¹.val * d'.val = 1 := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
          have hyinv : y⁻¹.val = -(d.val * d'⁻¹.val) := by
            simp only [y, inv_neg, mul_inv_rev, inv_inv, Units.val_neg, Units.val_mul]
            rw [mul_comm]
          have harg1 : M 0 1 * d⁻¹.val + d⁻¹.val ^ 2 * -y⁻¹.val = (M 0 0 + M 0 1) * d'⁻¹.val := by
            rw [hyinv]; apply eq_of_sub_eq_zero
            have hsq_term : d⁻¹.val ^ 2 * -(-(d.val * d'⁻¹.val)) = d⁻¹.val * d'⁻¹.val := by
              rw [neg_neg, sq, mul_assoc, ← mul_assoc d⁻¹.val d.val, hd_inv, one_mul]
            rw [hsq_term]
            calc M 0 1 * d⁻¹.val + d⁻¹.val * d'⁻¹.val - (M 0 0 + M 0 1) * d'⁻¹.val
                = M 0 1 * d⁻¹.val * (d'⁻¹.val * d'.val) + d⁻¹.val * d'⁻¹.val -
                    (M 0 0 + M 0 1) * (d⁻¹.val * d.val) * d'⁻¹.val := by
                  rw [hd'_inv, hd_inv, mul_one, mul_one]
              _ = d⁻¹.val * d'⁻¹.val * (M 0 1 * d'.val + 1 - (M 0 0 + M 0 1) * d.val) := by ring
              _ = d⁻¹.val * d'⁻¹.val * (1 - (M 0 0 * M 1 1 - M 0 1 * M 1 0)) := by
                  rw [hd_val, hd'_val]; ring
              _ = 0 := by rw [hdet, sub_self, mul_zero]
          have harg2 : d * (-y) = d' := by simp [y]
          have harg3 : -y⁻¹.val + -1 = d'⁻¹.val * -M 1 0 := by
            rw [hyinv]; apply eq_of_sub_eq_zero
            calc -(-(d.val * d'⁻¹.val)) + -1 - d'⁻¹.val * -M 1 0
                = d.val * d'⁻¹.val - d'⁻¹.val * d'.val - d'⁻¹.val * -M 1 0 := by rw [hd'_inv]; ring
              _ = d'⁻¹.val * (d.val - d'.val + M 1 0) := by ring
              _ = 0 := by rw [hd_val, hd'_val]; ring
          rw [harg1, harg2, harg3]

private lemma modFun_S_mul {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate) {p k : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hk : 0 < k) (hkill : ∀ x : A, (p ^ k) • x = 0)
    (M : SL(2, ZMod (p ^ k))) :
    modFun hA hp hp_odd hk hkill (slS (ZMod (p ^ k)) * M) =
      weilCongruenceW hA * modFun hA hp hp_odd hk hkill M := by
  let Sm : SL(2, ZMod (p ^ k)) := slS (ZMod (p ^ k))
  have hSmS : Sm * Sm = -1 := slS_mul_slS _
  have hcore (N : SL(2, ZMod (p ^ k))) (hc : IsUnit (N 1 0)) (ha : IsUnit (N 0 0)) :
      modChart1 hA hp hp_odd hk hkill (Sm * N) (by rw [slS_mul_10]; exact ha) =
        weilCongruenceW hA * modChart1 hA hp hp_odd hk hkill N hc := by
    let c := hc.unit
    let a := ha.unit
    let x : (ZMod (p ^ k))ˣ := a * c⁻¹
    have hc_val : (c : ZMod (p ^ k)) = N 1 0 := rfl
    have ha_val : (a : ZMod (p ^ k)) = N 0 0 := rfl
    have hx : x.val = N 0 0 * c⁻¹.val := by simp [x, ha_val]
    have hdet := sl_det_eq_one N
    have hSM00 : (Sm * N) 0 0 = -N 1 0 := slS_mul_00 N
    have hSM10 : (Sm * N) 1 0 = N 0 0 := slS_mul_10 N
    have hSM11 : (Sm * N) 1 1 = N 0 1 := slS_mul_11 N
    have hu : (by rw [slS_mul_10]; exact ha : IsUnit ((Sm * N) 1 0)).unit = a := by
      ext; exact hSM10
    change A.weilCongruenceU ((Sm * N) 0 0 * ((by rw [slS_mul_10]; exact ha :
        IsUnit ((Sm * N) 1 0)).unit⁻¹ : (ZMod (p ^ k))ˣ).val) *
        weilCongruenceD hA hp hp_odd hk hkill (by rw [slS_mul_10]; exact ha :
          IsUnit ((Sm * N) 1 0)).unit * weilCongruenceW hA *
        A.weilCongruenceU (((by rw [slS_mul_10]; exact ha :
          IsUnit ((Sm * N) 1 0)).unit⁻¹ : (ZMod (p ^ k))ˣ).val * (Sm * N) 1 1) =
      weilCongruenceW hA * (A.weilCongruenceU (N 0 0 * c⁻¹.val) *
        weilCongruenceD hA hp hp_odd hk hkill c * weilCongruenceW hA *
        A.weilCongruenceU (c⁻¹.val * N 1 1))
    rw [hu, hSM00, hSM11, ← hx]
    have hdc : weilCongruenceD hA hp hp_odd hk hkill c * weilCongruenceW hA =
        weilCongruenceW hA * weilCongruenceD hA hp hp_odd hk hkill c⁻¹ :=
      weilCongruenceD_mul_weilCongruenceW hA hp hp_odd hk hkill c
    have hLHS :
        weilCongruenceW hA * (A.weilCongruenceU x.val *
          weilCongruenceD hA hp hp_odd hk hkill c * weilCongruenceW hA *
          A.weilCongruenceU (c⁻¹.val * N 1 1)) =
        (weilCongruenceW hA * A.weilCongruenceU x.val * weilCongruenceW hA) *
          weilCongruenceD hA hp hp_odd hk hkill c⁻¹ * A.weilCongruenceU (c⁻¹.val * N 1 1) := by
      calc weilCongruenceW hA * (A.weilCongruenceU x.val *
            weilCongruenceD hA hp hp_odd hk hkill c * weilCongruenceW hA *
            A.weilCongruenceU (c⁻¹.val * N 1 1))
          = weilCongruenceW hA * A.weilCongruenceU x.val *
              (weilCongruenceD hA hp hp_odd hk hkill c * weilCongruenceW hA) *
              A.weilCongruenceU (c⁻¹.val * N 1 1) := by simp only [mul_assoc]
        _ = (weilCongruenceW hA * A.weilCongruenceU x.val * weilCongruenceW hA) *
              weilCongruenceD hA hp hp_odd hk hkill c⁻¹ * A.weilCongruenceU (c⁻¹.val * N 1 1) := by
            rw [hdc]; simp only [mul_assoc]
    rw [hLHS, weilCongruenceW_mul_weilCongruenceU_mul_weilCongruenceW hA hp hp_odd hk hkill x]
    have hc_inv : c.val * c⁻¹.val = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hc_inv' : c⁻¹.val * c.val = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have ha_inv' : a⁻¹.val * a.val = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have h1 : -x⁻¹.val = -N 1 0 * a⁻¹.val := by
      simp only [x, mul_inv_rev, inv_inv, Units.val_mul, hc_val, neg_mul]
    have hdx : weilCongruenceD hA hp hp_odd hk hkill x * weilCongruenceW hA *
        A.weilCongruenceU (-x⁻¹.val) * weilCongruenceD hA hp hp_odd hk hkill c⁻¹ =
        weilCongruenceD hA hp hp_odd hk hkill a * weilCongruenceW hA *
          A.weilCongruenceU (-((c⁻¹ : (ZMod (p ^ k))ˣ).val * a⁻¹.val)) := by
      have hDc : A.weilCongruenceU (-x⁻¹.val) * weilCongruenceD hA hp hp_odd hk hkill c⁻¹ =
          weilCongruenceD hA hp hp_odd hk hkill c⁻¹ *
            A.weilCongruenceU (-((c⁻¹ : (ZMod (p ^ k))ˣ).val * a⁻¹.val)) := by
        have h' := weilCongruenceD_mul_weilCongruenceU hA hp hp_odd hk hkill c⁻¹
          (-((c⁻¹ : (ZMod (p ^ k))ˣ).val * a⁻¹.val))
        have harg : ((c⁻¹)⁻¹ : (ZMod (p ^ k))ˣ).val ^ 2 *
            -((c⁻¹ : (ZMod (p ^ k))ˣ).val * a⁻¹.val) = -x⁻¹.val := by
          rw [inv_inv, sq, mul_neg, mul_assoc c.val c.val, ← mul_assoc c.val c⁻¹.val, hc_inv,
            one_mul, h1, hc_val, neg_mul]
        rw [harg] at h'
        exact h'.symm
      have hwc : weilCongruenceW hA * weilCongruenceD hA hp hp_odd hk hkill c⁻¹ =
          weilCongruenceD hA hp hp_odd hk hkill c * weilCongruenceW hA :=
        (weilCongruenceD_mul_weilCongruenceW hA hp hp_odd hk hkill c).symm
      have hDac : weilCongruenceD hA hp hp_odd hk hkill x *
          weilCongruenceD hA hp hp_odd hk hkill c =
          weilCongruenceD hA hp hp_odd hk hkill a := by
        rw [← weilCongruenceD_mul hA hp hp_odd hk hkill]; congr 1; simp [x]
      calc weilCongruenceD hA hp hp_odd hk hkill x * weilCongruenceW hA *
            A.weilCongruenceU (-x⁻¹.val) * weilCongruenceD hA hp hp_odd hk hkill c⁻¹
          = weilCongruenceD hA hp hp_odd hk hkill x * weilCongruenceW hA *
              (A.weilCongruenceU (-x⁻¹.val) * weilCongruenceD hA hp hp_odd hk hkill c⁻¹) := by
            simp only [mul_assoc]
        _ = weilCongruenceD hA hp hp_odd hk hkill x *
              (weilCongruenceW hA * weilCongruenceD hA hp hp_odd hk hkill c⁻¹) *
              A.weilCongruenceU (-((c⁻¹ : (ZMod (p ^ k))ˣ).val * a⁻¹.val)) := by
            rw [hDc]; simp only [mul_assoc]
        _ = (weilCongruenceD hA hp hp_odd hk hkill x *
              weilCongruenceD hA hp hp_odd hk hkill c) * weilCongruenceW hA *
              A.weilCongruenceU (-((c⁻¹ : (ZMod (p ^ k))ˣ).val * a⁻¹.val)) := by
            rw [hwc]; simp only [mul_assoc]
        _ = weilCongruenceD hA hp hp_odd hk hkill a * weilCongruenceW hA *
              A.weilCongruenceU (-((c⁻¹ : (ZMod (p ^ k))ˣ).val * a⁻¹.val)) := by rw [hDac]
    have htail : -((c⁻¹ : (ZMod (p ^ k))ˣ).val * a⁻¹.val) + c⁻¹.val * N 1 1 = a⁻¹.val * N 0 1 := by
      apply eq_of_sub_eq_zero
      calc -(c⁻¹.val * a⁻¹.val) + c⁻¹.val * N 1 1 - a⁻¹.val * N 0 1
          = -(c⁻¹.val * a⁻¹.val) + c⁻¹.val * (a⁻¹.val * a.val) * N 1 1 -
              (c⁻¹.val * c.val) * a⁻¹.val * N 0 1 := by rw [ha_inv', hc_inv', mul_one, one_mul]
        _ = c⁻¹.val * a⁻¹.val * (a.val * N 1 1 - N 0 1 * c.val - 1) := by ring
        _ = c⁻¹.val * a⁻¹.val * (N 0 0 * N 1 1 - N 0 1 * N 1 0 - 1) := by rw [ha_val, hc_val]
        _ = 0 := by rw [hdet, sub_self, mul_zero]
    rw [← h1]
    symm
    calc A.weilCongruenceU (-x⁻¹.val) * (weilCongruenceD hA hp hp_odd hk hkill x *
          weilCongruenceW hA * A.weilCongruenceU (-x⁻¹.val)) *
          weilCongruenceD hA hp hp_odd hk hkill c⁻¹ * A.weilCongruenceU (c⁻¹.val * N 1 1)
        = A.weilCongruenceU (-x⁻¹.val) *
            (weilCongruenceD hA hp hp_odd hk hkill x * weilCongruenceW hA *
              A.weilCongruenceU (-x⁻¹.val) * weilCongruenceD hA hp hp_odd hk hkill c⁻¹) *
            A.weilCongruenceU (c⁻¹.val * N 1 1) := by simp only [mul_assoc]
      _ = A.weilCongruenceU (-x⁻¹.val) * weilCongruenceD hA hp hp_odd hk hkill a *
            weilCongruenceW hA *
            (A.weilCongruenceU (-((c⁻¹ : (ZMod (p ^ k))ˣ).val * a⁻¹.val)) *
              A.weilCongruenceU (c⁻¹.val * N 1 1)) := by
          rw [hdx]; simp only [mul_assoc]
      _ = A.weilCongruenceU (-x⁻¹.val) * weilCongruenceD hA hp hp_odd hk hkill a *
            weilCongruenceW hA * A.weilCongruenceU (a⁻¹.val * N 0 1) := by
          rw [← weilCongruenceU_add hp_odd.pow hkill, htail]
  have hunit_case (N : SL(2, ZMod (p ^ k))) (hc : IsUnit (N 1 0)) :
      modFun hA hp hp_odd hk hkill (Sm * N) =
        weilCongruenceW hA * modFun hA hp hp_odd hk hkill N := by
    by_cases ha : IsUnit (N 0 0)
    · rw [modFun, dite_eq_left (by rw [slS_mul_10]; exact ha), modFun, dite_eq_left hc]
      exact hcore N hc ha
    · have hb : IsUnit (N 0 1) := by
        have h := not_isUnit_sl2_one_zero_imp_isUnit_one_one hp hk (Sm * N)
          (by rw [slS_mul_10]; exact ha)
        rwa [slS_mul_11] at h
      let T1 : SL(2, ZMod (p ^ k)) := slT 1
      let Tm : SL(2, ZMod (p ^ k)) := slT (-1)
      have hT1m : T1 * Tm = 1 := by
        ext i j; rw [sl_mul_apply]; fin_cases i <;> fin_cases j <;> simp [T1, Tm]
      by_cases hd : IsUnit (N 1 1)
      · let P := N * Sm
        have hPc : IsUnit (P 1 0) := by rw [mul_slS_10]; exact hd
        have hPa : IsUnit (P 0 0) := by rw [mul_slS_00]; exact hb
        have hN : N = P * (-Sm) := by
          rw [mul_neg, show P * Sm = N * (Sm * Sm) from mul_assoc N Sm Sm, hSmS, mul_neg_one,
            neg_neg]
        have h1 : modFun hA hp hp_odd hk hkill (Sm * P) =
            weilCongruenceW hA * modFun hA hp hp_odd hk hkill P := by
          rw [modFun, dite_eq_left (by rw [slS_mul_10]; exact hPa), modFun, dite_eq_left hPc]
          exact hcore P hPc hPa
        have hSmN : Sm * N = (Sm * P) * (-Sm) := by
          conv_rhs => rw [mul_assoc, ← hN]
        rw [hSmN, modFun_mul_neg_S hA hp hp_odd hk hkill, h1, mul_assoc,
          ← modFun_mul_neg_S hA hp hp_odd hk hkill P, ← hN]
      · have hd1 : IsUnit (N 1 0 + N 1 1) := isUnit_add_of_not_isUnit hp hk hc hd
        have ha1 : IsUnit (N 0 0 + N 0 1) := by
          rw [add_comm]; exact isUnit_add_of_not_isUnit hp hk hb ha
        let P := N * T1 * Sm
        have hPc : IsUnit (P 1 0) := by
          change IsUnit (((N * T1) * Sm) 1 0)
          rw [mul_slS_10, mul_slT_11, mul_one]; exact hd1
        have hPa : IsUnit (P 0 0) := by
          change IsUnit (((N * T1) * Sm) 0 0)
          rw [mul_slS_00, sl_mul_apply]; simpa [T1] using ha1
        have h1 : modFun hA hp hp_odd hk hkill (Sm * P) =
            weilCongruenceW hA * modFun hA hp hp_odd hk hkill P := by
          rw [modFun, dite_eq_left (by rw [slS_mul_10]; exact hPa), modFun, dite_eq_left hPc]
          exact hcore P hPc hPa
        have hNT : N * T1 = P * (-Sm) := by
          rw [mul_neg, show P * Sm = (N * T1) * (Sm * Sm) from mul_assoc (N * T1) Sm Sm,
            hSmS, mul_neg_one, neg_neg]
        have hT_inv : ∀ Q : SL(2, ZMod (p ^ k)),
            modFun hA hp hp_odd hk hkill (Q * Tm) =
              modFun hA hp hp_odd hk hkill Q * (A.weilCongruenceU (1 : ZMod (p ^ k)))⁻¹ :=
          fun Q ↦ by
            have hq := modFun_mul_T_one hA hp hp_odd hk hkill (Q * Tm)
            have hTmT1 : Tm * T1 = 1 := by
              ext i j; rw [sl_mul_apply]; fin_cases i <;> fin_cases j <;> simp [T1, Tm]
            rw [mul_assoc, hTmT1, mul_one] at hq
            exact eq_mul_inv_of_mul_eq hq.symm
        have hN : N = P * (-Sm) * Tm := by rw [← hNT, mul_assoc, hT1m, mul_one]
        have hSmN : Sm * N = (Sm * P) * (-Sm) * Tm := by rw [hN]; simp only [mul_assoc]
        calc modFun hA hp hp_odd hk hkill (Sm * N)
            = modFun hA hp hp_odd hk hkill (((Sm * P) * (-Sm)) * Tm) := by rw [hSmN]
          _ = modFun hA hp hp_odd hk hkill ((Sm * P) * (-Sm)) *
                (A.weilCongruenceU (1 : ZMod (p ^ k)))⁻¹ := hT_inv _
          _ = ((weilCongruenceW hA * modFun hA hp hp_odd hk hkill P) * (weilCongruenceW hA)⁻¹) *
                (A.weilCongruenceU (1 : ZMod (p ^ k)))⁻¹ := by
              rw [modFun_mul_neg_S hA hp hp_odd hk hkill, h1]
          _ = weilCongruenceW hA * ((modFun hA hp hp_odd hk hkill P * (weilCongruenceW hA)⁻¹) *
                (A.weilCongruenceU (1 : ZMod (p ^ k)))⁻¹) := by simp only [mul_assoc]
          _ = weilCongruenceW hA * modFun hA hp hp_odd hk hkill N := by
              rw [← modFun_mul_neg_S hA hp hp_odd hk hkill P, ← hT_inv (P * (-Sm)), ← hN]
  by_cases hc : IsUnit (M 1 0)
  · exact hunit_case M hc
  · have hMS : IsUnit ((M * Sm) 1 0) := by
      rw [mul_slS_10]; exact not_isUnit_sl2_one_zero_imp_isUnit_one_one hp hk M hc
    have hM : M = (M * Sm) * (-Sm) := by
      rw [mul_neg, mul_assoc, hSmS, mul_neg_one, neg_neg]
    calc modFun hA hp hp_odd hk hkill (Sm * M)
        = modFun hA hp hp_odd hk hkill ((Sm * (M * Sm)) * (-Sm)) := by
          congr 1; (conv_lhs => rw [hM]); simp only [mul_assoc]
      _ = modFun hA hp hp_odd hk hkill (Sm * (M * Sm)) * (weilCongruenceW hA)⁻¹ :=
          modFun_mul_neg_S hA hp hp_odd hk hkill _
      _ = (weilCongruenceW hA * modFun hA hp hp_odd hk hkill (M * Sm)) *
            (weilCongruenceW hA)⁻¹ := by
          rw [hunit_case (M * Sm) hMS]
      _ = weilCongruenceW hA * (modFun hA hp hp_odd hk hkill (M * Sm) *
            (weilCongruenceW hA)⁻¹) := by
          simp only [mul_assoc]
      _ = weilCongruenceW hA * modFun hA hp hp_odd hk hkill M := by
          rw [← modFun_mul_neg_S hA hp hp_odd hk hkill (M * Sm), ← hM]

private lemma modFun_one {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate) {p k : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hk : 0 < k) (hkill : ∀ x : A, (p ^ k) • x = 0) :
    modFun hA hp hp_odd hk hkill 1 = 1 := by
  have : Fact (1 < p ^ k) := ⟨one_lt_pow₀ hp.one_lt hk.ne'⟩
  have h10 : ¬ IsUnit ((1 : SL(2, ZMod (p ^ k))) 1 0) := by simp
  rw [modFun, dite_eq_right h10]
  have hS10 : IsUnit ((slS (ZMod (p ^ k))) 1 0) := by simp
  have hcongr : modChart1 hA hp hp_odd hk hkill ((1 : SL(2, ZMod (p ^ k))) * slS (ZMod (p ^ k)))
      (by rw [mul_slS_10]; exact not_isUnit_sl2_one_zero_imp_isUnit_one_one hp hk 1 h10) =
      modChart1 hA hp hp_odd hk hkill (slS (ZMod (p ^ k))) hS10 :=
    modChart1_congr hA hp hp_odd hk hkill (one_mul _) _ hS10
  rw [hcongr]
  change A.weilCongruenceU ((slS (ZMod (p ^ k))) 0 0 * (hS10.unit⁻¹ : (ZMod (p ^ k))ˣ).val) *
      weilCongruenceD hA hp hp_odd hk hkill hS10.unit * weilCongruenceW hA *
      A.weilCongruenceU ((hS10.unit⁻¹ : (ZMod (p ^ k))ˣ).val * (slS (ZMod (p ^ k))) 1 1) *
      (weilCongruenceW hA)⁻¹ = 1
  have hs00 : (slS (ZMod (p ^ k))) 0 0 = 0 := by simp
  have hs11 : (slS (ZMod (p ^ k))) 1 1 = 0 := by simp
  have hsu : hS10.unit = 1 := by
    ext; change (hS10.unit : ZMod (p ^ k)) = 1; rw [IsUnit.unit_spec]; simp
  rw [hsu, hs00, hs11, zero_mul, mul_zero, weilCongruenceU_zero,
    weilCongruenceD_one hA hp hp_odd hk hkill]
  simp

private lemma modFun_mul {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate) {p k : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hk : 0 < k) (hkill : ∀ x : A, (p ^ k) • x = 0)
    (M₁ M₂ : SL(2, ZMod (p ^ k))) :
    modFun hA hp hp_odd hk hkill (M₁ * M₂) =
      modFun hA hp hp_odd hk hkill M₁ * modFun hA hp hp_odd hk hkill M₂ := by
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  have h1lt : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk.ne'
  have : Nontrivial (ZMod (p ^ k)) := ZMod.nontrivial_iff.mpr h1lt.ne'
  let Sm : SL(2, ZMod (p ^ k)) := slS (ZMod (p ^ k))
  have hSmS : Sm * Sm = -1 := slS_mul_slS _
  have hchart_decomp (N : SL(2, ZMod (p ^ k))) (hc : IsUnit (N 1 0)) :
      N = slT (N 0 0 * hc.unit⁻¹.val) * slD hc.unit * Sm * slT (hc.unit⁻¹.val * N 1 1) := by
    have hdet := sl_det_eq_one N
    have hc_eq : hc.unit.val = N 1 0 := rfl
    have hc_inv : hc.unit.val * hc.unit⁻¹.val = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hc_inv' : hc.unit⁻¹.val * hc.unit.val = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    let M1 : SL(2, ZMod (p ^ k)) := slT (N 0 0 * hc.unit⁻¹.val) * slD hc.unit
    let M2 : SL(2, ZMod (p ^ k)) := M1 * Sm
    have hM1_00 : M1 0 0 = hc.unit⁻¹.val := by
      rw [sl_mul_apply]; simp
    have hM1_01 : M1 0 1 = N 0 0 := by
      rw [sl_mul_apply]; simp only [Fin.isValue, slT_apply, slD_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add, mul_assoc, hc_inv', mul_one]
    have hM1_10 : M1 1 0 = 0 := by
      rw [sl_mul_apply]; simp
    have hM1_11 : M1 1 1 = hc.unit.val := by
      rw [sl_mul_apply]; simp
    have hM2_00 : M2 0 0 = N 0 0 := by
      rw [sl_mul_apply, hM1_01]; simp [Sm]
    have hM2_01 : M2 0 1 = -hc.unit⁻¹.val := by
      rw [sl_mul_apply, hM1_00]; simp [Sm]
    have hM2_10 : M2 1 0 = hc.unit.val := by
      rw [sl_mul_apply, hM1_11]; simp [Sm]
    have hM2_11 : M2 1 1 = 0 := by
      rw [sl_mul_apply, hM1_10]; simp [Sm]
    change N = M2 * slT (hc.unit⁻¹.val * N 1 1)
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · change N 0 0 = (M2 * slT (hc.unit⁻¹.val * N 1 1)) 0 0
      rw [sl_mul_apply, hM2_00, hM2_01]
      simp only [Fin.isValue, slT_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, mul_zero, add_zero]
    · change N 0 1 = (M2 * slT (hc.unit⁻¹.val * N 1 1)) 0 1
      rw [sl_mul_apply, hM2_00, hM2_01]
      simp only [Fin.isValue, slT_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one]
      apply eq_of_sub_eq_zero
      calc N 0 1 - (N 0 0 * (hc.unit⁻¹.val * N 1 1) + -hc.unit⁻¹.val)
          = N 0 1 * (hc.unit⁻¹.val * hc.unit.val) -
              N 0 0 * (hc.unit⁻¹.val * N 1 1) + hc.unit⁻¹.val := by
            rw [hc_inv', mul_one]; ring
        _ = hc.unit⁻¹.val * (1 - (N 0 0 * N 1 1 - N 0 1 * N 1 0)) := by rw [hc_eq]; ring
        _ = 0 := by rw [hdet, sub_self, mul_zero]
    · change N 1 0 = (M2 * slT (hc.unit⁻¹.val * N 1 1)) 1 0
      rw [sl_mul_apply, hM2_10, hM2_11]
      simp only [Fin.isValue, slT_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, mul_zero, add_zero, hc_eq]
    · change N 1 1 = (M2 * slT (hc.unit⁻¹.val * N 1 1)) 1 1
      rw [sl_mul_apply, hM2_10, hM2_11]
      simp only [Fin.isValue, slT_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, zero_mul, add_zero]
      rw [← mul_assoc, hc_inv, one_mul]
  have hunit1 (N₁ N₂ : SL(2, ZMod (p ^ k))) (hc : IsUnit (N₁ 1 0)) :
      modFun hA hp hp_odd hk hkill (N₁ * N₂) =
        modFun hA hp hp_odd hk hkill N₁ * modFun hA hp hp_odd hk hkill N₂ := by
    conv_lhs => rw [hchart_decomp N₁ hc]
    simp only [mul_assoc]
    rw [modFun_T_mul hA hp hp_odd hk hkill, modFun_D_mul hA hp hp_odd hk hkill,
      modFun_S_mul hA hp hp_odd hk hkill, modFun_T_mul hA hp hp_odd hk hkill]
    have hmod : modFun hA hp hp_odd hk hkill N₁ = modChart1 hA hp hp_odd hk hkill N₁ hc := by
      rw [modFun, dite_eq_left hc]
    rw [hmod]
    dsimp [modChart1]
    simp only [mul_assoc]
  by_cases hc : IsUnit (M₁ 1 0)
  · exact hunit1 M₁ M₂ hc
  · have hMS : IsUnit ((M₁ * Sm) 1 0) := by
      rw [mul_slS_10]; exact not_isUnit_sl2_one_zero_imp_isUnit_one_one hp hk M₁ hc
    have hM : M₁ = (M₁ * Sm) * (-Sm) := by
      rw [mul_neg, mul_assoc, hSmS, mul_neg_one, neg_neg]
    have hnegS_mul : modFun hA hp hp_odd hk hkill ((-Sm) * M₂) =
        (weilCongruenceW hA)⁻¹ * modFun hA hp hp_odd hk hkill M₂ := by
      have hq := modFun_S_mul hA hp hp_odd hk hkill ((-Sm) * M₂)
      rw [← mul_assoc, mul_neg, hSmS, neg_neg, one_mul] at hq
      exact eq_inv_mul_of_mul_eq hq.symm
    calc modFun hA hp hp_odd hk hkill (M₁ * M₂)
        = modFun hA hp hp_odd hk hkill ((M₁ * Sm) * ((-Sm) * M₂)) := by
          congr 1; conv_lhs => rw [hM]
          simp only [mul_assoc]
      _ = modFun hA hp hp_odd hk hkill (M₁ * Sm) *
            modFun hA hp hp_odd hk hkill ((-Sm) * M₂) :=
          hunit1 (M₁ * Sm) ((-Sm) * M₂) hMS
      _ = (modFun hA hp hp_odd hk hkill (M₁ * Sm) * (weilCongruenceW hA)⁻¹) *
            modFun hA hp hp_odd hk hkill M₂ := by
          rw [hnegS_mul]; simp only [mul_assoc]
      _ = modFun hA hp hp_odd hk hkill M₁ * modFun hA hp hp_odd hk hkill M₂ := by
          rw [← modFun_mul_neg_S hA hp hp_odd hk hkill (M₁ * Sm), ← hM]

private lemma weilRepSL2Z_eq_id_of_subsingleton {A : FiniteQuadraticModule.{u}}
    [Subsingleton A] (hA : A.IsNondegenerate) (heven : 4 • A.gaussSign = 0)
    (M : SL(2, ℤ)) : weilRepSL2Z hA heven M = LinearMap.id := by
  suffices h : weilRepSL2Z hA heven = 1 from DFunLike.congr_fun h M
  refine MonoidHom.eq_of_eqOn_dense SpecialLinearGroup.SL2Z_generators ?_
  rintro _ (rfl | rfl)
  · rw [weilRepSL2Z_S]
    have hcard1 : Nat.card A = 1 := Nat.card_unique
    have hgs : A.gaussSum = 1 := by
      cases nonempty_fintype A
      rw [gaussSum_eq_sum, Fintype.sum_subsingleton _ 0]; simp
    have hsgn0 : A.gaussSign = 0 :=
      A.gaussSign_eq_of_gaussSum_eq (k := 0) (by rw [hgs, hcard1]; simp)
    apply LinearMap.ext; intro f; ext x
    have hx : x = 0 := Subsingleton.elim x 0
    subst hx
    cases nonempty_fintype A
    rw [hsgn0, map_zero, neg_zero, AddChar.map_zero_eq_one, one_smul, A.weilS_def,
      LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, weilFourier_apply_eq_sum,
      Fintype.sum_subsingleton _ 0, hcard1]
    simp
  · rw [weilRepSL2Z_T]
    apply LinearMap.ext; intro f; ext x
    have hx : x = 0 := Subsingleton.elim x 0
    subst hx
    simp [A.weilT_apply]

/-- Finite congruence representation of `SL(2, ZMod (p ^ k))` on `A → ℂ` for an odd prime `p`
and a nondegenerate finite quadratic module `A` killed by `p ^ k`. -/
noncomputable def modPrimePowWeilRep {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {p k : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hkill : ∀ x : A, (p ^ k) • x = 0) :
    Representation ℂ (SL(2, ZMod (p ^ k))) (A → ℂ) :=
  if hk : k = 0 then 1
  else
    { toFun := fun M ↦ (modFun hA hp hp_odd (Nat.pos_of_ne_zero hk) hkill M).toLinearMap
      map_one' := by
        rw [modFun_one hA hp hp_odd (Nat.pos_of_ne_zero hk) hkill]; rfl
      map_mul' := fun M₁ M₂ ↦ by
        rw [modFun_mul hA hp hp_odd (Nat.pos_of_ne_zero hk) hkill]; rfl }

/-- Compatibility of `modPrimePowWeilRep` with `weilRepSL2Z` under congruence reduction
`SL(2, ℤ) →* SL(2, ZMod (p ^ k))`. -/
theorem modPrimePowWeilRep_map {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {p k : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hkill : ∀ x : A, (p ^ k) • x = 0)
    (M : SL(2, ℤ)) :
    modPrimePowWeilRep hA hp hp_odd hkill (M.map (Int.castRingHom (ZMod (p ^ k)))) =
      weilRepSL2Z hA (four_nsmul_gaussSign_eq_zero_of_odd hA (odd_of_pow_kill hp_odd hkill)) M := by
  by_cases hk0 : k = 0
  · subst hk0
    have hsub : Subsingleton A := (subsingleton_iff_forall_eq 0).mpr fun x ↦ by
      simpa using hkill x
    rw [weilRepSL2Z_eq_id_of_subsingleton]
    simp [modPrimePowWeilRep]; rfl
  · have hk : 0 < k := Nat.pos_of_ne_zero hk0
    let ρ₁ : Representation ℂ SL(2, ℤ) (A → ℂ) :=
      (modPrimePowWeilRep hA hp hp_odd hkill).comp
        (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (p ^ k))))
    let ρ₂ := weilRepSL2Z hA
      (four_nsmul_gaussSign_eq_zero_of_odd hA (odd_of_pow_kill hp_odd hkill))
    suffices h : ρ₁ = ρ₂ from DFunLike.congr_fun h M
    refine MonoidHom.eq_of_eqOn_dense SpecialLinearGroup.SL2Z_generators ?_
    rintro _ (rfl | rfl)
    · have hS_eq : ρ₁ S = (modFun hA hp hp_odd hk hkill
          ((S : SL(2, ℤ)).map (Int.castRingHom _))).toLinearMap := by
        simp [ρ₁, modPrimePowWeilRep, hk0]
      rw [hS_eq]
      change (modFun hA hp hp_odd hk hkill
        ((S : SL(2, ℤ)).map (Int.castRingHom _))).toLinearMap = weilRepSL2Z hA _ S
      have hS10 : IsUnit ((slS (ZMod (p ^ k))) 1 0) := by simp
      have hmodS : modFun hA hp hp_odd hk hkill (slS (ZMod (p ^ k))) =
          modChart1 hA hp hp_odd hk hkill (slS (ZMod (p ^ k))) hS10 := by
        rw [modFun, dite_eq_left hS10]
      rw [← slS_eq_map, weilRepSL2Z_S, hmodS]
      change (A.weilCongruenceU ((slS (ZMod (p ^ k))) 0 0 * (hS10.unit⁻¹ : (ZMod (p ^ k))ˣ).val) *
          weilCongruenceD hA hp hp_odd hk hkill hS10.unit * weilCongruenceW hA *
          A.weilCongruenceU ((hS10.unit⁻¹ : (ZMod (p ^ k))ˣ).val *
            (slS (ZMod (p ^ k))) 1 1)).toLinearMap =
        expCircle (-ZMod.toRatAddCircle 8 A.gaussSign) • A.weilS
      have hs00 : (slS (ZMod (p ^ k))) 0 0 = 0 := by simp
      have hs11 : (slS (ZMod (p ^ k))) 1 1 = 0 := by simp
      have hsu : hS10.unit = 1 := by
        ext; change (hS10.unit : ZMod (p ^ k)) = 1; rw [IsUnit.unit_spec]; simp
      rw [hsu, hs00, hs11, zero_mul, mul_zero, weilCongruenceU_zero,
        weilCongruenceD_one hA hp hp_odd hk hkill, one_mul, one_mul, mul_one]
      have hwS : (weilCongruenceW hA).toLinearMap = weilRep hA mpS := by
        rw [weilCongruenceW_def, weilRep_apply_eq]
      rw [hwS, weilRep_mpS]
    · have hT_eq : ρ₁ T = (modFun hA hp hp_odd hk hkill
          ((T : SL(2, ℤ)).map (Int.castRingHom _))).toLinearMap := by
        simp [ρ₁, modPrimePowWeilRep, hk0]
      rw [hT_eq]
      change (modFun hA hp hp_odd hk hkill
        ((T : SL(2, ℤ)).map (Int.castRingHom _))).toLinearMap = weilRepSL2Z hA _ T
      rw [← slT_one_eq_map, weilRepSL2Z_T]
      have : Fact (1 < p ^ k) := ⟨one_lt_pow₀ hp.one_lt hk.ne'⟩
      have hT10 : ¬ IsUnit ((slT (1 : ZMod (p ^ k))) 1 0) := by simp
      have hmodT : modFun hA hp hp_odd hk hkill (slT (1 : ZMod (p ^ k))) =
          modChart1 hA hp hp_odd hk hkill
            (slT (1 : ZMod (p ^ k)) * slS (ZMod (p ^ k)))
            (by rw [mul_slS_10]
                exact not_isUnit_sl2_one_zero_imp_isUnit_one_one hp hk _ hT10) *
            (weilCongruenceW hA)⁻¹ := by
        rw [modFun, dite_eq_right hT10]
      rw [hmodT]
      have hTS10 : IsUnit ((slT (1 : ZMod (p ^ k)) * slS (ZMod (p ^ k))) 1 0) := by
        rw [mul_slS_10]; simp
      have hcongr : modChart1 hA hp hp_odd hk hkill
          (slT (1 : ZMod (p ^ k)) * slS (ZMod (p ^ k)))
          (by rw [mul_slS_10]
              exact not_isUnit_sl2_one_zero_imp_isUnit_one_one hp hk _ hT10) =
          modChart1 hA hp hp_odd hk hkill
            (slT (1 : ZMod (p ^ k)) * slS (ZMod (p ^ k))) hTS10 := rfl
      rw [hcongr]
      have hTS_00 : (slT (1 : ZMod (p ^ k)) * slS (ZMod (p ^ k))) 0 0 = 1 := by
        rw [mul_slS_00]; simp
      have hTS_10 : (slT (1 : ZMod (p ^ k)) * slS (ZMod (p ^ k))) 1 0 = 1 := by
        rw [mul_slS_10]; simp
      have hTS_11 : (slT (1 : ZMod (p ^ k)) * slS (ZMod (p ^ k))) 1 1 = 0 := by
        rw [mul_slS_11]; simp
      have htsu : hTS10.unit = 1 := by
        ext; change (hTS10.unit : ZMod (p ^ k)) = 1; rw [IsUnit.unit_spec]; exact hTS_10
      change (A.weilCongruenceU ((slT (1 : ZMod (p ^ k)) * slS (ZMod (p ^ k))) 0 0 *
            (hTS10.unit⁻¹ : (ZMod (p ^ k))ˣ).val) *
          weilCongruenceD hA hp hp_odd hk hkill hTS10.unit * weilCongruenceW hA *
          A.weilCongruenceU ((hTS10.unit⁻¹ : (ZMod (p ^ k))ˣ).val *
            (slT (1 : ZMod (p ^ k)) * slS (ZMod (p ^ k))) 1 1) *
          (weilCongruenceW hA)⁻¹).toLinearMap = A.weilT
      rw [htsu, hTS_00, hTS_11, inv_one, Units.val_one, mul_one, mul_zero, weilCongruenceU_zero,
        weilCongruenceD_one hA hp hp_odd hk hkill, mul_one, mul_one,
        weilCongruenceU_one A (one_lt_pow₀ hp.one_lt hk.ne'), mul_assoc, mul_inv_cancel, mul_one]
      exact A.weilTEquiv_toLinearMap

private lemma odd_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ s, Odd (f i)) : Odd (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- For any nondegenerate finite quadratic module `A` of odd order annihilated by `N`,
the congruence subgroup `CongruenceSubgroup.Gamma N` lies in `ker (weilRepSL2Z hA heven)`. -/
theorem weilRepSL2Z_eq_id_of_mem_gamma_of_odd {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) (hodd : Odd (Nat.card A)) (N : ℕ)
    (hkill : ∀ x : A, N • x = 0) {M : SL(2, ℤ)} (hM : M ∈ CongruenceSubgroup.Gamma N) :
    weilRepSL2Z hA (four_nsmul_gaussSign_eq_zero_of_odd hA hodd) M = LinearMap.id := by
  obtain ⟨α, m, hm, θ, hmθ, ⟨eP⟩⟩ := exists_isometry_pi_oddCyclic A hA hodd
  let P := pi fun i : Fin α ↦ oddCyclic (m i) (hm i) (θ i)
  have hPnd : P.IsNondegenerate := eP.isNondegenerate_iff.mpr hA
  have hPodd : Odd (Nat.card P) := by rwa [Nat.card_congr eP.toLinearEquiv.toEquiv]
  have hPkill : ∀ x : P, N • x = 0 := fun x ↦ eP.injective (by rw [map_nsmul, map_zero, hkill])
  suffices hPid :
      weilRepSL2Z hPnd (four_nsmul_gaussSign_eq_zero_of_odd hPnd hPodd) M = LinearMap.id by
    obtain ⟨ξ, rfl⟩ := toSL2Z_surjective M
    have hcomm := weilRep_comp_isometryLinearEquiv hPnd eP ξ
    rw [← weilRepSL2Z_toSL2Z hPnd (four_nsmul_gaussSign_eq_zero_of_odd hPnd hPodd) ξ, hPid,
      LinearMap.comp_id] at hcomm
    rw [weilRepSL2Z_toSL2Z]
    ext f y
    have h1 := DFunLike.congr_fun hcomm ((isometryLinearEquiv eP).symm f)
    simpa [LinearMap.comp_apply] using congrFun h1 y
  clear eP hA hodd hkill A
  induction α with
  | zero =>
    have h0 : Subsingleton (pi fun i : Fin 0 ↦ oddCyclic (m i) (hm i) (θ i)) := inferInstance
    exact weilRepSL2Z_eq_id_of_subsingleton hPnd _ M
  | succ n ih =>
    let F : Fin (n + 1) → FiniteQuadraticModule := fun i ↦ oddCyclic (m i) (hm i) (θ i)
    let P1 := pi fun i : Fin n ↦ F i.castSucc
    let P2 := F (Fin.last n)
    have hFnd : ∀ i, (F i).IsNondegenerate := fun i ↦ by
      rw [isNondegenerate_oddCyclic_iff]; exact (hmθ i).2
    have hP1nd : P1.IsNondegenerate := (isNondegenerate_pi_iff _).mpr fun i ↦ hFnd i.castSucc
    have hP2nd : P2.IsNondegenerate := hFnd (Fin.last n)
    have hP1odd : Odd (Nat.card P1) := by
      rw [Nat.card_pi]; exact odd_finset_prod _ _ fun i _ ↦ by rw [natCard_oddCyclic]; exact hm _
    have hP2odd : Odd (Nat.card P2) := by rw [natCard_oddCyclic]; exact hm _
    let eSplit : Isometry (P1.prod P2) (pi F) :=
      { toLinearEquiv :=
          { toFun := fun ⟨u, v⟩ ↦ Fin.snoc (α := fun i ↦ (F i : Type)) u v
            map_add' := fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ ↦ by
              ext i; refine Fin.lastCases (by simp) (fun j ↦ by simp; rfl) i
            map_smul' := fun r ⟨u, v⟩ ↦ by
              ext i; refine Fin.lastCases (by simp) (fun j ↦ by simp; rfl) i
            invFun := fun w ↦ (fun i ↦ w i.castSucc, w (Fin.last n))
            left_inv := fun ⟨u, v⟩ ↦
              Prod.ext (funext fun i ↦ by simp) (by simp)
            right_inv := fun w ↦ by
              change Fin.snoc (α := fun i ↦ (F i : Type)) (fun i ↦ w i.castSucc)
                (w (Fin.last n)) = w
              ext i; refine Fin.lastCases (by simp) (fun j ↦ by simp) i }
        map_app' := fun ⟨u, v⟩ ↦ by
          change (pi F).quadratic (Fin.snoc (α := fun i ↦ (F i : Type)) u v) =
            P1.quadratic u + P2.quadratic v
          rw [pi_quadratic, pi_quadratic, Fin.sum_univ_castSucc]
          simp [P2] }
    have hP1kill : ∀ x : P1, N • x = 0 := fun u ↦ by
      have h : eSplit (N • (u, (0 : P2))) = 0 := by
        have hns : eSplit (N • (u, (0 : P2))) = N • eSplit (u, (0 : P2)) := by
          simpa using map_nsmul eSplit.toLinearEquiv.toAddMonoidHom N (u, (0 : P2))
        rw [hns]; exact hPkill (eSplit (u, 0))
      exact congrArg Prod.fst (eSplit.injective (h.trans (map_zero _).symm))
    have hP2kill : ∀ x : P2, N • x = 0 := fun v ↦ by
      have h : eSplit (N • ((0 : P1), v)) = 0 := by
        have hns : eSplit (N • ((0 : P1), v)) = N • eSplit ((0 : P1), v) := by
          simpa using map_nsmul eSplit.toLinearEquiv.toAddMonoidHom N ((0 : P1), v)
        rw [hns]; exact hPkill (eSplit (0, v))
      exact congrArg Prod.snd (eSplit.injective (h.trans (map_zero _).symm))
    have h1 : weilRepSL2Z hP1nd (four_nsmul_gaussSign_eq_zero_of_odd hP1nd hP1odd) M =
        LinearMap.id :=
      ih (fun i ↦ m i.castSucc) (fun i ↦ hm i.castSucc) (fun i ↦ θ i.castSucc)
        (fun i ↦ hmθ i.castSucc) hP1nd hP1odd hP1kill
    have h2 : weilRepSL2Z hP2nd (four_nsmul_gaussSign_eq_zero_of_odd hP2nd hP2odd) M =
        LinearMap.id := by
      obtain ⟨q, k, hq, hk_pos, hqk⟩ := (isPrimePow_nat_iff _).mp (hmθ (Fin.last n)).1
      have hq_odd : Odd q := by
        have h := hm (Fin.last n)
        rw [← hqk] at h
        by_contra hev
        have h2q : 2 ∣ q := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hev)
        exact (Nat.not_even_iff_odd.mpr h)
          (even_iff_two_dvd.mpr (dvd_trans h2q (dvd_pow_self q hk_pos.ne')))
      have hkill2 : ∀ x : P2, (q ^ k) • x = 0 := fun x ↦ by
        rw [hqk, ← natCard_oddCyclic (m (Fin.last n)) (hm (Fin.last n)) (θ (Fin.last n))]
        exact card_nsmul_eq_zero'
      have hdvd : q ^ k ∣ N := by
        rw [hqk]
        have h := hP2kill (1 : ZMod (m (Fin.last n)))
        change N • (1 : ZMod (m (Fin.last n))) = 0 at h
        rw [nsmul_eq_mul, mul_one] at h
        exact (ZMod.natCast_eq_zero_iff N (m (Fin.last n))).mp h
      have hMg : M ∈ CongruenceSubgroup.Gamma (q ^ k) := by
        rw [CongruenceSubgroup.Gamma_mem'] at hM ⊢
        have hmap : M.map (Int.castRingHom (ZMod (q ^ k))) =
            (M.map (Int.castRingHom (ZMod N))).map (ZMod.castHom hdvd (ZMod (q ^ k))) := by
          ext i j; simp
        rw [hmap, hM, map_one]
      have heq := modPrimePowWeilRep_map hP2nd hq hq_odd hkill2 M
      rw [CongruenceSubgroup.Gamma_mem'.mp hMg, map_one] at heq
      exact heq.symm
    obtain ⟨ξ, rfl⟩ := toSL2Z_surjective M
    have hprod := weilRep_prod_intertwine hP1nd hP2nd ξ
    rw [← weilRepSL2Z_toSL2Z hP1nd (four_nsmul_gaussSign_eq_zero_of_odd hP1nd hP1odd) ξ,
      ← weilRepSL2Z_toSL2Z hP2nd (four_nsmul_gaussSign_eq_zero_of_odd hP2nd hP2odd) ξ,
      h1, h2, TensorProduct.map_id, LinearMap.comp_id] at hprod
    have hcomp := weilRep_comp_isometryLinearEquiv
      ((P1.isNondegenerate_prod P2).mpr ⟨hP1nd, hP2nd⟩) eSplit ξ
    rw [weilRepSL2Z_toSL2Z]
    ext f y
    have hprod' := DFunLike.congr_fun hprod
      ((prodTensorEquiv P1 P2).symm ((isometryLinearEquiv eSplit).symm f))
    have hprod'' : weilRep ((P1.isNondegenerate_prod P2).mpr ⟨hP1nd, hP2nd⟩) ξ
        ((isometryLinearEquiv eSplit).symm f) = (isometryLinearEquiv eSplit).symm f := by
      simpa using hprod'
    have hcomp' := DFunLike.congr_fun hcomp ((isometryLinearEquiv eSplit).symm f)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, hprod'', LinearEquiv.apply_symm_apply] at hcomp'
    exact congrFun hcomp' y

/-- Any nondegenerate finite quadratic module of index `II` (`2 • q = 0`) satisfies
`4 • A.gaussSign = 0`, allowing `weilRep` to descend to `SL(2, ℤ)`. -/
theorem four_nsmul_gaussSign_eq_zero_of_two_nsmul_quadratic_eq_zero
    {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    (hII : ∀ γ : A, 2 • A.quadratic γ = 0) :
    4 • A.gaussSign = 0 := by
  obtain ⟨k, hk⟩ := exists_gaussSign_eq_four_mul_of_quadratic_add_self_eq_zero hA
    fun x ↦ (two_nsmul _).symm.trans (hII x)
  rw [hk, nsmul_eq_mul, ← mul_assoc, show ((4 : ℕ) : ZMod 8) * 4 = 0 by decide, zero_mul]

/-- For any nondegenerate finite quadratic module `A` of index `II` (`∀ γ, 2 • A.quadratic γ = 0`),
the congruence subgroup `CongruenceSubgroup.Gamma 2` acts trivially under `weilRepSL2Z`. -/
theorem weilRepSL2Z_eq_id_of_mem_gamma_two_of_two_nsmul_quadratic_eq_zero
    {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    (hII : ∀ γ : A, 2 • A.quadratic γ = 0) {M : SL(2, ℤ)}
    (hM : M ∈ CongruenceSubgroup.Gamma 2) :
    weilRepSL2Z hA (four_nsmul_gaussSign_eq_zero_of_two_nsmul_quadratic_eq_zero hA hII) M =
      LinearMap.id := by
  have hadd : ∀ x : A, A.quadratic x + A.quadratic x = 0 :=
    fun x ↦ (two_nsmul _).symm.trans (hII x)
  let heven := four_nsmul_gaussSign_eq_zero_of_two_nsmul_quadratic_eq_zero hA hII
  let ρ := weilRepSL2Z hA heven
  have hT2 : ρ (T ^ 2) = LinearMap.id := by
    rw [map_pow, show ρ T = A.weilT from weilRepSL2Z_T hA heven]
    ext f γ
    rw [sq, mul_apply_eq_comp, A.weilT_apply, A.weilT_apply, ← mul_assoc,
      ← AddChar.map_add_eq_mul, ← two_nsmul, hII γ, AddChar.map_zero_eq_one, one_mul,
      LinearMap.id_apply]
  have hneg : ρ (-1 : SL(2, ℤ)) = LinearMap.id := by
    obtain ⟨k, hk⟩ := exists_gaussSign_eq_four_mul_of_quadratic_add_self_eq_zero hA hadd
    have h2sgn : 2 • A.gaussSign = 0 := by
      rw [hk, nsmul_eq_mul, ← mul_assoc, show ((2 : ℕ) : ZMod 8) * 4 = 0 by decide, zero_mul]
    rw [show ρ (-1 : SL(2, ℤ)) = _ from weilRepSL2Z_neg_one hA heven]
    rw [← map_nsmul, h2sgn, map_zero, neg_zero, AddChar.map_zero_eq_one, one_smul]
    ext f γ
    rw [A.chargeConj_apply, LinearMap.id_apply]
    have hnegγ : -γ = γ :=
      neg_eq_iff_add_eq_zero.mpr <|
        (two_nsmul γ).symm.trans (two_nsmul_eq_zero_of_quadratic_add_self_eq_zero hA hadd γ)
    rw [hnegγ]
  have hL2 : ρ lowerShearTwo = LinearMap.id := by
    have hprod : lowerShearTwo * (S * T ^ 2 * S⁻¹) = 1 := by
      rw [lowerShearTwo_eq_S_mul_T_zpow_mul_S_inv,
        show (T ^ 2 : SL(2, ℤ)) = T ^ (2 : ℤ) from (zpow_natCast T 2).symm]
      group
    have hST2S : ρ (S * T ^ 2 * S⁻¹) = LinearMap.id := by
      rw [map_mul, map_mul, hT2, ← Module.End.one_eq_id, mul_one, ← map_mul, mul_inv_cancel,
        map_one, Module.End.one_eq_id]
    calc ρ lowerShearTwo
        = ρ lowerShearTwo * LinearMap.id := (LinearMap.comp_id _).symm
      _ = ρ lowerShearTwo * ρ (S * T ^ 2 * S⁻¹) := by rw [hST2S]
      _ = ρ (lowerShearTwo * (S * T ^ 2 * S⁻¹)) := (map_mul ρ _ _).symm
      _ = LinearMap.id := by rw [hprod, map_one]; rfl
  have hle : CongruenceSubgroup.Gamma 2 ≤ ρ.ker := by
    rw [gammaTwo_eq_closure_generators, Subgroup.closure_le]
    rintro _ (rfl | rfl | rfl)
    · exact hT2
    · exact hL2
    · exact hneg
  exact hle hM

end TauCeti.FiniteQuadraticModule
