/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.OreExtension.PseudoDiffCalculus
public import PaperLib.RingTheory.Derivation.Polynomial

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Derivation.Basic

/-!
# Korteweg-de Vries Hierarchy, Lax Pairs, Zero-Curvature Equations, and Jet Conservation Laws

This module develops the formal pseudo-differential Lax construction of the Korteweg-de Vries
(KdV) hierarchy over any commutative `ℚ`-algebra equipped with a derivation, together with its
universal differential-polynomial jet realization and conserved currents:

1. **Abstract KdV hierarchy (`kdvLaxPairOp`, `kdvRoot`, `kdvLaxB`, `kdvLaxBOp`, `kdvPotential`,
   `kdvHierarchyFlow`)**: Given `D : Derivation R A A` and `u : A`, defines the Schrödinger Lax
   operator `L = D^2 + u`, its formal square root `P = sqrtSecondOrder D u`, the pure-differential
   fractional-power parts `B_n = 4^n (P^{2n+1})_+`, potentials `w_n = 2 * 4^n Res(P^{2n+1})`,
   and flows `F_{2n+1} = D w_n`, proving `[B_n, L] = F_{2n+1}`, the Lenard-Magri recursion
   `F_{2n+3} = (D^2 + 4u) F_{2n+1} + 2 (Du) w_n`, the zero-curvature relation
   `T_m(B_n) - T_n(B_m) = [B_m, B_n]`, and commutativity `[T_m, T_n] u = 0`.
2. **Differential-polynomial antiderivative uniqueness & fifth-root residue**: Establishes
   `eq_zero_of_differentialDeriv_eq_zero_of_constantCoeff` on `MvPolynomial (ι × ℕ) R` and derives
   the exact identity `32 • residue (P^5) = -10 • ((1/2) (Du)^2 - u^3) + D (D^3 u + 10 u Du)`.
3. **Universal jet realization & Wilson-Adler conservation laws (`kdvJetFlow`, `kdvJetDensity`,
   `kdvJetTimeDeriv`, `kdvJetFlux`)**: Proves `kdvJetTimeDeriv n kdvJetDensity = D₀ (kdvJetFlux n)`
   for every `n : ℕ` via Adler's residue antiderivative (`residueLieAntideriv`), derives the
   explicit operator formula `D₀ (J_{2n+1}) = u_x D₀(F_{2n+1}) - 3 u^2 F_{2n+1}`, proves full
   commutativity `[kdvJetTimeDeriv m, kdvJetTimeDeriv n] = 0`, and computes `F_1, F_3, F_5` and
   `J_1, J_3, J_5`.

## Main declarations

* `IntegrablePDE.toRatDerivation`: promotes an `R`-derivation on a `ℚ`-algebra to a `ℚ`-derivation.
* `IntegrablePDE.kdvLaxPairOp`, `IntegrablePDE.kdvRoot`, `IntegrablePDE.kdvLaxB`,
  `IntegrablePDE.kdvLaxBOp`, `IntegrablePDE.kdvPotential`, `IntegrablePDE.kdvHierarchyFlow`:
  abstract KdV Lax operator, fractional powers, potentials, and hierarchy flows.
* `IntegrablePDE.lie_kdvLaxBOp_kdvLaxPairOp`, `IntegrablePDE.kdvHierarchyFlow_recursion`,
  `IntegrablePDE.kdv_zero_curvature`, `IntegrablePDE.kdv_flows_commute_at_u`: Lax equation,
  Lenard recursion, zero-curvature equation, and flow commutativity.
* `IntegrablePDE.eq_zero_of_differentialDeriv_eq_zero_of_constantCoeff`,
  `IntegrablePDE.residue_kdvRoot_pow_five`: uniqueness of constant-free jet antiderivatives and
  fifth-root residue formula.
* `IntegrablePDE.kdvJetFlow`, `IntegrablePDE.kdvJetPotential`, `IntegrablePDE.kdvJetDensity`,
  `IntegrablePDE.kdvJetTimeDeriv`, `IntegrablePDE.kdvJetFlux`,
  `IntegrablePDE.isJetConservationLaw_kdvJetFlux`, `IntegrablePDE.differentialDeriv_kdvJetFlux_eq`,
  `IntegrablePDE.lie_kdvJetTimeDeriv_eq_zero`, `IntegrablePDE.differentialAeval_kdvJetFlow`:
  universal jet KdV hierarchy, all-`n` conserved currents, commutativity, and specialization.

## References

* Matteo Casati, Danda Zhang, *Multidimensional Integrable Deformations of Integrable PDEs*,
  arXiv:2305.08449 (2023) (source licensed under CC0 1.0).
-/

public section

namespace IntegrablePDE

open PseudoDifferential PseudoDiffOp

section

/-- Any `R`-derivation on a commutative `ℚ`-algebra commutes with `ℚ`-scalar multiplication. -/
theorem deriv_rat_smul {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Algebra ℚ A]
    (D : Derivation R A A) (q : ℚ) (a : A) : D (q • a) = q • D a := by
  have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hq : (q.den : ℚ) * q = (q.num : ℚ) := by
    conv_lhs =>
      rhs
      rw [← Rat.num_div_den q]
    exact mul_div_cancel₀ _ hd
  have h1 : (q.den : ℕ) • D (q • a) = (q.den : ℕ) • (q • D a) := by
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      smul_smul, hq, Int.cast_smul_eq_zsmul ℚ, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]
  have h2 := congrArg (fun x : A ↦ (q.den : ℚ)⁻¹ • x) h1
  rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_smul,
    inv_mul_cancel₀ hd, one_smul, one_smul] at h2
  exact h2

/-- Promotes an `R`-derivation `D` on a commutative `ℚ`-algebra `A` to a `ℚ`-derivation with
the same underlying map. -/
@[expose] noncomputable def toRatDerivation {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra ℚ A] (D : Derivation R A A) : Derivation ℚ A A where
  toFun := D
  map_add' := D.map_add
  map_smul' q a := deriv_rat_smul D q a
  leibniz' := D.leibniz
  map_one_eq_zero' := D.map_one_eq_zero

/-- Definitional application of `toRatDerivation`. -/
@[simp]
theorem toRatDerivation_apply {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Algebra ℚ A]
    (D : Derivation R A A) (a : A) :
    toRatDerivation D a = D a :=
  rfl

private theorem iterate_deriv_zero {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) : ∀ k : ℕ, (D : A → A)^[k] (0 : A) = 0
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply', iterate_deriv_zero D k, map_zero]

private theorem iterate_deriv_one {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) {k : ℕ} (hk : 0 < k) :
    (D : A → A)^[k] (1 : A) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  clear hk
  rw [Function.iterate_succ_apply, D.map_one_eq_zero]
  exact iterate_deriv_zero D m

private theorem iterate_deriv_congr {A : Type*} (f g : A → A) (hfg : ∀ a, f a = g a) :
    ∀ k a, f^[k] a = g^[k] a
  | 0, _ => rfl
  | k + 1, a => by rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hfg,
      iterate_deriv_congr f g hfg k a]

private noncomputable def pseudoDiffOpCast {R S A : Type*} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R A] [Algebra S A] {D : Derivation R A A} {E : Derivation S A A}
    (hDE : ∀ a : A, D a = E a) :
    PseudoDiffOp D ≃+* PseudoDiffOp E where
  toFun P := ⟨P.toLaurent⟩
  invFun Q := ⟨Q.toLaurent⟩
  left_inv P := by cases P; rfl
  right_inv Q := by cases Q; rfl
  map_mul' P Q := by
    apply PseudoDiffOp.ext
    intro r
    have hD : ∀ m, P.upperBound < m → P.coeff m = 0 := fun _ hm ↦ coeff_eq_zero_of_upperBound_lt hm
    have hQ : ∀ n, Q.upperBound < n → Q.coeff n = 0 := fun _ hn ↦ coeff_eq_zero_of_upperBound_lt hn
    have hD' : ∀ m, (⟨P.toLaurent⟩ : PseudoDiffOp E).upperBound < m →
        (⟨P.toLaurent⟩ : PseudoDiffOp E).coeff m = 0 := fun _ hm ↦ coeff_eq_zero_of_upperBound_lt hm
    have hQ' : ∀ n, (⟨Q.toLaurent⟩ : PseudoDiffOp E).upperBound < n →
        (⟨Q.toLaurent⟩ : PseudoDiffOp E).coeff n = 0 := fun _ hn ↦ coeff_eq_zero_of_upperBound_lt hn
    change ((⟨(P * Q).toLaurent⟩ : PseudoDiffOp E)).coeff r =
      ((⟨P.toLaurent⟩ : PseudoDiffOp E) * (⟨Q.toLaurent⟩ : PseudoDiffOp E)).coeff r
    have hc : ∀ (X : PseudoDiffOp D) (k : ℤ),
        (⟨X.toLaurent⟩ : PseudoDiffOp E).coeff k = X.coeff k := fun _ _ ↦ rfl
    have hub : ∀ X : PseudoDiffOp D, (⟨X.toLaurent⟩ : PseudoDiffOp E).upperBound = X.upperBound :=
      fun _ ↦ rfl
    rw [hc (P * Q) r, coeff_mul_eq_sum hD hQ r, coeff_mul_eq_sum hD' hQ' r, hub P, hub Q]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hc P m, hc Q n, iterate_deriv_congr D E hDE]
  map_add' P Q := by
    apply PseudoDiffOp.ext
    intro r
    change (P + Q).coeff r = P.coeff r + Q.coeff r
    exact coeff_add P Q r

private theorem pseudoDiffOpCast_coeff {R S A : Type*} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R A] [Algebra S A] {D : Derivation R A A} {E : Derivation S A A}
    (hDE : ∀ a : A, D a = E a) (P : PseudoDiffOp D) (r : ℤ) :
    (pseudoDiffOpCast hDE P).coeff r = P.coeff r :=
  rfl

private theorem pseudoDiffOpCast_C {R S A : Type*} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R A] [Algebra S A] {D : Derivation R A A} {E : Derivation S A A}
    (hDE : ∀ a : A, D a = E a) (a : A) :
    pseudoDiffOpCast hDE (C (D := D) a) = C (D := E) a := by
  ext r; rw [pseudoDiffOpCast_coeff, coeff_C, coeff_C]

private theorem pseudoDiffOpCast_dPow {R S A : Type*} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R A] [Algebra S A] {D : Derivation R A A} {E : Derivation S A A}
    (hDE : ∀ a : A, D a = E a) (k : ℤ) :
    pseudoDiffOpCast hDE (dPow (D := D) k) = dPow (D := E) k := by
  ext r; rw [pseudoDiffOpCast_coeff, coeff_dPow, coeff_dPow]

private theorem pseudoDiffOpCast_sqrtSecondOrder {R S A : Type*} [CommRing R] [CommRing S]
    [CommRing A] [Algebra R A] [Algebra S A] [Algebra ℚ A]
    {D : Derivation R A A} {E : Derivation S A A} (hDE : ∀ a : A, D a = E a) (u : A) :
    pseudoDiffOpCast hDE (sqrtSecondOrder D u) = sqrtSecondOrder E u := by
  refine sqrtSecondOrder_unique ?_ ?_ ?_
  · rw [pseudoDiffOpCast_coeff, coeff_sqrtSecondOrder_one]
  · intro m hm; rw [pseudoDiffOpCast_coeff, coeff_sqrtSecondOrder_gt_one D u hm]
  · rw [← map_pow, sqrtSecondOrder_sq, map_add, pseudoDiffOpCast_dPow, pseudoDiffOpCast_C]

private theorem residue_toRatDerivation_pow {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Algebra ℚ A] (D : Derivation R A A) (u : A) (k : ℕ) :
    residue (sqrtSecondOrder (toRatDerivation D) u ^ k) =
      residue (sqrtSecondOrder D u ^ k) := by
  have hcast :=
    pseudoDiffOpCast_sqrtSecondOrder (R := ℚ) (S := R) (D := toRatDerivation D) (E := D)
      (fun _ ↦ rfl) u
  have hpow :
      (pseudoDiffOpCast (R := ℚ) (S := R) (D := toRatDerivation D) (E := D) fun _ ↦ rfl)
        (sqrtSecondOrder (toRatDerivation D) u ^ k) =
      sqrtSecondOrder D u ^ k :=
    (map_pow (pseudoDiffOpCast (R := ℚ) (S := R) (D := toRatDerivation D) (E := D) fun _ ↦ rfl)
      _ k).trans (congrArg (· ^ k) hcast)
  have hcoeff :=
    pseudoDiffOpCast_coeff (R := ℚ) (S := R) (D := toRatDerivation D) (E := D) (fun _ ↦ rfl)
      (sqrtSecondOrder (toRatDerivation D) u ^ k) (-1)
  rw [residue_def, residue_def, ← hcoeff, hpow]

end

section

section

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The second-order Schrödinger Lax operator $L = D^2 + u \in \mathcal{P}(D)$. -/
@[expose] noncomputable def kdvLaxPairOp (D : Derivation R A A) (u : A) : PseudoDiffOp D :=
  dPow 2 + C u

/-- Definitional unfolding of `kdvLaxPairOp`. -/
theorem kdvLaxPairOp_def (D : Derivation R A A) (u : A) :
    kdvLaxPairOp D u = dPow 2 + C u :=
  rfl

private theorem coeff_mul_dPow {D : Derivation R A A} (P : PseudoDiffOp D) (k r : ℤ) :
    (P * dPow k).coeff r = P.coeff (r - k) := by
  have hP : ∀ m, P.upperBound < m → P.coeff m = 0 := fun _ hm ↦ coeff_eq_zero_of_upperBound_lt hm
  have hk : ∀ n, k < n → (dPow (D := D) k).coeff n = 0 := fun n hn ↦ by
    rw [coeff_dPow, ite_eq_right (by omega)]
  rw [coeff_mul_eq_sum hP hk r]
  by_cases hle : r - k ≤ P.upperBound
  · rw [Finset.sum_eq_single (r - k)]
    · rw [sub_sub_cancel, Finset.Icc_self, Finset.sum_singleton, coeff_dPow, ite_eq_left rfl]
      have h0 : (r - k + k - r).toNat = 0 := by omega
      rw [h0, Ring.choose_zero_right, one_smul, Function.iterate_zero_apply, mul_one]
    · intro m hm hne
      have hm_gt : r - k < m := by
        rw [Finset.mem_Icc] at hm
        omega
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      rw [Finset.mem_Icc] at hn
      by_cases hnk : n = k
      · subst hnk
        have hpos : 0 < (m + n - r).toNat := by omega
        rw [coeff_dPow, ite_eq_left rfl, iterate_deriv_one D hpos, mul_zero, smul_zero]
      · rw [coeff_dPow, ite_eq_right hnk, iterate_deriv_zero D, mul_zero, smul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_Icc.mpr ⟨le_rfl, hle⟩))
  · have hlt : P.upperBound < r - k := by omega
    rw [coeff_eq_zero_of_upperBound_lt hlt, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

private theorem coeff_dPow_two_mul {D : Derivation R A A} (P : PseudoDiffOp D) (r : ℤ) :
    (dPow (D := D) 2 * P).coeff r =
      P.coeff (r - 2) + (2 : ℤ) • D (P.coeff (r - 1)) + D (D (P.coeff r)) := by
  have h2 : ∀ m, (2 : ℤ) < m → (dPow (D := D) 2).coeff m = 0 := fun m hm ↦ by
    rw [coeff_dPow, ite_eq_right (by omega)]
  have hP : ∀ n, max P.upperBound r < n → P.coeff n = 0 := fun _ hn ↦
    coeff_eq_zero_of_upperBound_lt (lt_of_le_of_lt (le_max_left _ _) hn)
  rw [coeff_mul_eq_sum h2 hP r]
  have hmem2 : (2 : ℤ) ∈ Finset.Icc (r - max P.upperBound r) 2 := by
    rw [Finset.mem_Icc]
    omega
  rw [Finset.sum_eq_single (2 : ℤ)
    (fun m _ hm ↦ Finset.sum_eq_zero fun _ _ ↦ by
      rw [coeff_dPow, ite_eq_right hm, zero_mul, smul_zero])
    (fun h ↦ False.elim (h hmem2))]
  have hIcc : Finset.Icc (r - 2) (max P.upperBound r) =
      insert (r - 2) (insert (r - 1) (insert r (Finset.Icc (r + 1) (max P.upperBound r)))) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc]
  have hr2 : r - 2 ∉ insert (r - 1) (insert r (Finset.Icc (r + 1) (max P.upperBound r))) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hr1 : r - 1 ∉ insert r (Finset.Icc (r + 1) (max P.upperBound r)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hr0 : r ∉ Finset.Icc (r + 1) (max P.upperBound r) := by
    simp only [Finset.mem_Icc]
    omega
  rw [Finset.sum_insert hr2, Finset.sum_insert hr1, Finset.sum_insert hr0]
  have hrest :
      (∑ n ∈ Finset.Icc (r + 1) (max P.upperBound r),
        Ring.choose (2 : ℤ) (2 + n - r).toNat •
          ((dPow (D := D) 2).coeff 2 * (D : A → A)^[(2 + n - r).toNat] (P.coeff n))) = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    have hgt : 2 < ((2 : ℕ) + n - r).toNat := by omega
    have hch : Ring.choose (2 : ℤ) (2 + n - r).toNat = 0 := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, Ring.choose_natCast,
        Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero]
    rw [hch, zero_smul]
  rw [hrest, add_zero, coeff_dPow, ite_eq_left rfl, one_mul, one_mul, one_mul]
  have hs0 : (2 + (r - 2) - r).toNat = 0 := by omega
  have hs1 : (2 + (r - 1) - r).toNat = 1 := by omega
  have hs2 : (2 + r - r).toNat = 2 := by omega
  rw [hs0, hs1, hs2, Ring.choose_zero_right, one_smul, Function.iterate_zero_apply]
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, Ring.choose_natCast, Ring.choose_natCast]
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply, ← add_assoc]

private theorem coeff_lie_dPow_two {D : Derivation R A A} (P : PseudoDiffOp D) (r : ℤ) :
    ⁅dPow (D := D) 2, P⁆.coeff r =
      (2 : ℤ) • D (P.coeff (r - 1)) + D (D (P.coeff r)) := by
  rw [Ring.lie_def, coeff_sub, coeff_dPow_two_mul, coeff_mul_dPow]
  abel

private theorem coeff_negPartOp_mul_C_zero {D : Derivation R A A} (Rop : PseudoDiffOp D)
    (hR : ∀ m, 0 ≤ m → Rop.coeff m = 0) (u : A) :
    (Rop * C u).coeff 0 = 0 := by
  have hR' : ∀ m, (-1 : ℤ) < m → Rop.coeff m = 0 := fun m hm ↦ hR m (by omega)
  have hu : ∀ n, (0 : ℤ) < n → (C (D := D) u).coeff n = 0 := fun n hn ↦ by
    rw [coeff_C, ite_eq_right (by omega)]
  rw [coeff_mul_eq_sum hR' hu 0, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

private theorem coeff_negPartOp_mul_C_neg_one {D : Derivation R A A} (Rop : PseudoDiffOp D)
    (hR : ∀ m, 0 ≤ m → Rop.coeff m = 0) (u : A) :
    (Rop * C u).coeff (-1) = Rop.coeff (-1) * u := by
  have hR' : ∀ m, (-1 : ℤ) < m → Rop.coeff m = 0 := fun m hm ↦ hR m (by omega)
  have hu : ∀ n, (0 : ℤ) < n → (C (D := D) u).coeff n = 0 := fun n hn ↦ by
    rw [coeff_C, ite_eq_right (by omega)]
  rw [coeff_mul_eq_sum hR' hu (-1)]
  norm_num [coeff_C]

private theorem coeff_negPartOp_mul_C_neg_two {D : Derivation R A A} (Rop : PseudoDiffOp D)
    (hR : ∀ m, 0 ≤ m → Rop.coeff m = 0) (u : A) :
    (Rop * C u).coeff (-2) = Rop.coeff (-2) * u - Rop.coeff (-1) * D u := by
  have hR' : ∀ m, (-1 : ℤ) < m → Rop.coeff m = 0 := fun m hm ↦ hR m (by omega)
  have hu : ∀ n, (0 : ℤ) < n → (C (D := D) u).coeff n = 0 := fun n hn ↦ by
    rw [coeff_C, ite_eq_right (by omega)]
  rw [coeff_mul_eq_sum hR' hu (-2)]
  have hIcc : Finset.Icc (-2 : ℤ) (-1) = {-2, -1} := by decide
  have hs : (-2 : ℤ) ∉ ({-1} : Finset ℤ) := by decide
  rw [show (-2 : ℤ) - 0 = -2 from rfl, hIcc, Finset.sum_insert hs, Finset.sum_singleton]
  have hIcc1 : Finset.Icc (0 : ℤ) 0 = {0} := by decide
  have hIcc2 : Finset.Icc (-1 : ℤ) 0 = {-1, 0} := by decide
  have hs1 : (-1 : ℤ) ∉ ({0} : Finset ℤ) := by decide
  rw [show (-2 : ℤ) - (-2) = 0 from rfl, show (-2 : ℤ) - (-1) = -1 from rfl,
    hIcc1, hIcc2, Finset.sum_singleton, Finset.sum_insert hs1, Finset.sum_singleton]
  norm_num [coeff_C, Function.iterate_succ_apply', Function.iterate_zero_apply]
  abel

private theorem pseudo_add_lie {D : Derivation R A A} (P Q S : PseudoDiffOp D) :
    ⁅P + Q, S⁆ = ⁅P, S⁆ + ⁅Q, S⁆ := by
  simp only [Ring.lie_def, add_mul, mul_add]
  abel

private theorem pseudo_lie_add {D : Derivation R A A} (P Q S : PseudoDiffOp D) :
    ⁅P, Q + S⁆ = ⁅P, Q⁆ + ⁅P, S⁆ := by
  simp only [Ring.lie_def, add_mul, mul_add]
  abel

private theorem pseudo_sub_lie {D : Derivation R A A} (P Q S : PseudoDiffOp D) :
    ⁅P - Q, S⁆ = ⁅P, S⁆ - ⁅Q, S⁆ := by
  simp only [Ring.lie_def, sub_mul, mul_sub]
  abel

private theorem pseudo_lie_skew {D : Derivation R A A} (P Q : PseudoDiffOp D) :
    -⁅P, Q⁆ = ⁅Q, P⁆ := by
  simp only [Ring.lie_def]
  abel

end

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Algebra ℚ A]

/-- The canonical formal square root $P = (D^2 + u)^{1/2} \in \mathcal{P}(D)$. -/
@[expose] noncomputable def kdvRoot (D : Derivation R A A) (u : A) : PseudoDiffOp D :=
  sqrtSecondOrder D u

/-- Definitional unfolding of `kdvRoot`. -/
theorem kdvRoot_def (D : Derivation R A A) (u : A) :
    kdvRoot D u = sqrtSecondOrder D u :=
  rfl

/-- The $n$-th pure-differential KdV Lax operator $B_n = 4^n (P^{2n+1})_+$ in the Ore ring
$\mathrm{Ore}(A; \mathrm{id}, D)$. -/
@[expose] noncomputable def kdvLaxB (D : Derivation R A A) (u : A) (n : ℕ) :
    TauCeti.OreExtension (AlgHom.id R A) D.toSigmaDerivation :=
  (4 ^ n : ℕ) • posPart (kdvRoot D u ^ (2 * n + 1))

/-- Definitional unfolding of `kdvLaxB`. -/
theorem kdvLaxB_def (D : Derivation R A A) (u : A) (n : ℕ) :
    kdvLaxB D u n = (4 ^ n : ℕ) • posPart (kdvRoot D u ^ (2 * n + 1)) :=
  rfl

/-- The $n$-th pure-differential KdV Lax operator $B_n$ embedded into $\mathcal{P}(D)$. -/
@[expose] noncomputable def kdvLaxBOp (D : Derivation R A A) (u : A) (n : ℕ) : PseudoDiffOp D :=
  toPseudoDiffOp (kdvLaxB D u n)

/-- Definitional unfolding of `kdvLaxBOp`. -/
theorem kdvLaxBOp_def (D : Derivation R A A) (u : A) (n : ℕ) :
    kdvLaxBOp D u n = toPseudoDiffOp (kdvLaxB D u n) :=
  rfl

/-- The $n$-th KdV potential $w_n = 2 \cdot 4^n\,\mathrm{Res}(P^{2n+1}) \in A$ satisfying
$F_{2n+1} = D(w_n)$. -/
@[expose] noncomputable def kdvPotential (D : Derivation R A A) (u : A) (n : ℕ) : A :=
  (2 * 4 ^ n : ℕ) • residue (kdvRoot D u ^ (2 * n + 1))

/-- Definitional unfolding of `kdvPotential`. -/
theorem kdvPotential_def (D : Derivation R A A) (u : A) (n : ℕ) :
    kdvPotential D u n = (2 * 4 ^ n : ℕ) • residue (kdvRoot D u ^ (2 * n + 1)) :=
  rfl

/-- The $n$-th abstract KdV hierarchy flow $F_{2n+1}(u) = D(w_n) \in A$. -/
@[expose] noncomputable def kdvHierarchyFlow (D : Derivation R A A) (u : A) (n : ℕ) : A :=
  D (kdvPotential D u n)

/-- Definitional unfolding of `kdvHierarchyFlow`. -/
theorem kdvHierarchyFlow_def (D : Derivation R A A) (u : A) (n : ℕ) :
    kdvHierarchyFlow D u n = D (kdvPotential D u n) :=
  rfl

@[simp]
theorem kdvRoot_sq (D : Derivation R A A) (u : A) :
    kdvRoot D u ^ 2 = kdvLaxPairOp D u :=
  sqrtSecondOrder_sq D u

private theorem kdvLaxBOp_add_negPart {D : Derivation R A A} (u : A) (n : ℕ) :
    kdvLaxBOp D u n + (4 ^ n : ℕ) • negPartOp (kdvRoot D u ^ (2 * n + 1)) =
      (4 ^ n : ℕ) • kdvRoot D u ^ (2 * n + 1) := by
  rw [kdvLaxBOp_def, kdvLaxB_def, map_nsmul, ← posPartOp_def, ← nsmul_add, posPartOp_add_negPartOp]

private theorem lie_kdv_Q_LaxPairOp (D : Derivation R A A) (u : A) (n : ℕ) :
    ⁅(4 ^ n : ℕ) • kdvRoot D u ^ (2 * n + 1), kdvLaxPairOp D u⁆ = 0 := by
  rw [← kdvRoot_sq D u, Ring.lie_def, smul_mul_assoc, mul_smul_comm]
  have hcomm : kdvRoot D u ^ (2 * n + 1) * kdvRoot D u ^ 2 =
      kdvRoot D u ^ 2 * kdvRoot D u ^ (2 * n + 1) := by
    rw [← pow_add, ← pow_add, add_comm]
  rw [hcomm, sub_self]

private theorem lie_kdvLaxBOp_eq_lie_laxPair_negPart (D : Derivation R A A) (u : A) (n : ℕ) :
    ⁅kdvLaxBOp D u n, kdvLaxPairOp D u⁆ =
      ⁅kdvLaxPairOp D u, (4 ^ n : ℕ) • negPartOp (kdvRoot D u ^ (2 * n + 1))⁆ := by
  have h0 : ⁅kdvLaxBOp D u n + (4 ^ n : ℕ) • negPartOp (kdvRoot D u ^ (2 * n + 1)),
      kdvLaxPairOp D u⁆ = 0 := by
    rw [kdvLaxBOp_add_negPart]
    exact lie_kdv_Q_LaxPairOp D u n
  rw [pseudo_add_lie, add_eq_zero_iff_eq_neg, pseudo_lie_skew] at h0
  exact h0

private theorem coeff_lie_kdvLaxBOp_neg (D : Derivation R A A) (u : A) (n : ℕ) {r : ℤ}
    (hr : r < 0) :
    ⁅kdvLaxBOp D u n, kdvLaxPairOp D u⁆.coeff r = 0 := by
  have hL : kdvLaxPairOp D u =
      toPseudoDiffOp (TauCeti.OreExtension.X ^ 2 + TauCeti.OreExtension.C u) := by
    rw [kdvLaxPairOp_def, map_add, map_pow, toPseudoDiffOp_X, toPseudoDiffOp_C, d_pow_natCast]
    rfl
  rw [kdvLaxBOp_def, hL, Ring.lie_def, ← map_mul, ← map_mul, ← map_sub]
  exact coeff_toPseudoDiffOp_of_neg _ hr

/-- **Lax commutator equation for the KdV hierarchy**:
`⁅kdvLaxBOp D u n, kdvLaxPairOp D u⁆ = C (kdvHierarchyFlow D u n)`. -/
theorem lie_kdvLaxBOp_kdvLaxPairOp (D : Derivation R A A) (u : A) (n : ℕ) :
    ⁅kdvLaxBOp D u n, kdvLaxPairOp D u⁆ = C (kdvHierarchyFlow D u n) := by
  let Rop : PseudoDiffOp D := (4 ^ n : ℕ) • negPartOp (kdvRoot D u ^ (2 * n + 1))
  have hR_nonneg : ∀ m, 0 ≤ m → Rop.coeff m = 0 := fun m hm ↦ by
    change ((4 ^ n : ℕ) • negPartOp (kdvRoot D u ^ (2 * n + 1))).coeff m = 0
    rw [coeff_smul, coeff_negPartOp_of_nonneg _ hm, smul_zero]
  have hR_top : ∀ m, (-1 : ℤ) < m → Rop.coeff m = 0 := fun m hm ↦ hR_nonneg m (by omega)
  have hL_top : ∀ m, (2 : ℤ) < m → (kdvLaxPairOp D u).coeff m = 0 := fun m hm ↦ by
    rw [kdvLaxPairOp_def, coeff_add, coeff_dPow, coeff_C, ite_eq_right (by omega),
      ite_eq_right (by omega), add_zero]
  ext r
  rw [coeff_C]
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [ite_eq_right (by omega)]
    exact coeff_lie_kdvLaxBOp_neg D u n hr
  · rw [ite_eq_left rfl, lie_kdvLaxBOp_eq_lie_laxPair_negPart]
    change ⁅kdvLaxPairOp D u, Rop⁆.coeff 0 = kdvHierarchyFlow D u n
    rw [kdvLaxPairOp_def, pseudo_add_lie, coeff_add, coeff_lie_dPow_two, hR_nonneg 0 le_rfl,
      map_zero, map_zero, add_zero, Ring.lie_def, coeff_sub, coeff_C_mul, hR_nonneg 0 le_rfl,
      mul_zero, coeff_negPartOp_mul_C_zero Rop hR_nonneg, sub_zero, add_zero]
    change (2 : ℤ) • D ((4 ^ n : ℕ) • (negPartOp (kdvRoot D u ^ (2 * n + 1))).coeff (-1)) =
      kdvHierarchyFlow D u n
    rw [coeff_negPartOp, ite_eq_left (by omega), ← residue_def, map_nsmul,
      kdvHierarchyFlow_def, kdvPotential_def, map_nsmul, zsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul,
      Int.cast_ofNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  · rw [ite_eq_right (by omega), lie_kdvLaxBOp_eq_lie_laxPair_negPart]
    exact coeff_lie_ge_top_eq_zero hL_top hR_top (by omega)

/-- **Lenard–Magri recursion for the KdV hierarchy**:
`F_{2n+3} = D^2 (F_{2n+1}) + 4 u F_{2n+1} + 2 (D u) w_n`. -/
theorem kdvHierarchyFlow_recursion (D : Derivation R A A) (u : A) (n : ℕ) :
    kdvHierarchyFlow D u (n + 1) =
      (D : A → A)^[2] (kdvHierarchyFlow D u n) + 4 * u * kdvHierarchyFlow D u n +
        2 * D u * kdvPotential D u n := by
  let Rop : PseudoDiffOp D := (4 ^ n : ℕ) • negPartOp (kdvRoot D u ^ (2 * n + 1))
  have hR_nonneg : ∀ m, 0 ≤ m → Rop.coeff m = 0 := fun m hm ↦ by
    change ((4 ^ n : ℕ) • negPartOp (kdvRoot D u ^ (2 * n + 1))).coeff m = 0
    rw [coeff_smul, coeff_negPartOp_of_nonneg _ hm, smul_zero]
  have hr1_eq : (2 : ℕ) • Rop.coeff (-1) = kdvPotential D u n := by
    change (2 : ℕ) • ((4 ^ n : ℕ) • (negPartOp (kdvRoot D u ^ (2 * n + 1))).coeff (-1)) =
      (2 * 4 ^ n : ℕ) • residue (kdvRoot D u ^ (2 * n + 1))
    rw [coeff_negPartOp, ite_eq_left (by omega), ← residue_def, ← smul_assoc, smul_eq_mul]
  have hF_eq : (2 : ℕ) • D (Rop.coeff (-1)) = kdvHierarchyFlow D u n := by
    rw [← map_nsmul, hr1_eq, kdvHierarchyFlow_def]
  have hcoeff1 : ⁅kdvLaxPairOp D u, Rop⁆.coeff (-1) = 0 := by
    rw [← lie_kdvLaxBOp_eq_lie_laxPair_negPart]
    exact coeff_lie_kdvLaxBOp_neg D u n (by omega)
  have hcoeff2 : ⁅kdvLaxPairOp D u, Rop⁆.coeff (-2) = 0 := by
    rw [← lie_kdvLaxBOp_eq_lie_laxPair_negPart]
    exact coeff_lie_kdvLaxBOp_neg D u n (by omega)
  rw [kdvLaxPairOp_def, pseudo_add_lie, coeff_add, coeff_lie_dPow_two, Ring.lie_def, coeff_sub,
    coeff_C_mul, coeff_negPartOp_mul_C_neg_one Rop hR_nonneg, mul_comm u, sub_self,
    add_zero] at hcoeff1
  rw [kdvLaxPairOp_def, pseudo_add_lie, coeff_add, coeff_lie_dPow_two, Ring.lie_def, coeff_sub,
    coeff_C_mul, coeff_negPartOp_mul_C_neg_two Rop hR_nonneg] at hcoeff2
  have hrel1 : (2 : ℤ) • D (Rop.coeff (-2)) = -D (D (Rop.coeff (-1))) := by
    have hc1 := hcoeff1
    rw [show (-1 : ℤ) - 1 = -2 from rfl] at hc1
    linear_combination hc1
  have hrel2 : (2 : ℤ) • D (Rop.coeff (-3)) =
      -D (D (Rop.coeff (-2))) - Rop.coeff (-1) * D u := by
    rw [show (-2 : ℤ) - 1 = -3 from rfl] at hcoeff2
    linear_combination hcoeff2
  have hQ_next : (4 ^ (n + 1) : ℕ) • kdvRoot D u ^ (2 * (n + 1) + 1) =
      (4 : ℕ) • (kdvLaxPairOp D u * kdvLaxBOp D u n + kdvLaxPairOp D u * Rop) := by
    have hpow : kdvRoot D u ^ (2 * (n + 1) + 1) =
        kdvLaxPairOp D u * kdvRoot D u ^ (2 * n + 1) := by
      rw [show 2 * (n + 1) + 1 = 2 + (2 * n + 1) by omega, pow_add, kdvRoot_sq]
    have h4 : (4 ^ (n + 1) : ℕ) • (kdvLaxPairOp D u * kdvRoot D u ^ (2 * n + 1)) =
        (4 : ℕ) • (kdvLaxPairOp D u * ((4 ^ n : ℕ) • kdvRoot D u ^ (2 * n + 1))) := by
      rw [show 4 ^ (n + 1) = 4 ^ n * 4 from by ring, mul_nsmul, mul_smul_comm]
    rw [hpow, h4, ← kdvLaxBOp_add_negPart, mul_add]
  have hpot : kdvPotential D u (n + 1) = (8 : ℕ) • (Rop.coeff (-3) + u * Rop.coeff (-1)) := by
    have hres_eq := congrArg (fun X : PseudoDiffOp D ↦ X.coeff (-1)) hQ_next
    rw [coeff_smul, coeff_smul, coeff_add] at hres_eq
    have hLB : (kdvLaxPairOp D u * kdvLaxBOp D u n).coeff (-1) = 0 := by
      rw [kdvLaxPairOp_def, kdvLaxBOp_def]
      have hLB_mem : (dPow (D := D) 2 + C u) * toPseudoDiffOp (kdvLaxB D u n) =
          toPseudoDiffOp ((TauCeti.OreExtension.X ^ 2 + TauCeti.OreExtension.C u) *
            kdvLaxB D u n) := by
        rw [map_mul, map_add, map_pow, toPseudoDiffOp_X, toPseudoDiffOp_C, d_pow_natCast]
        rfl
      rw [hLB_mem]
      exact coeff_toPseudoDiffOp_of_neg _ (by omega)
    rw [hLB, zero_add] at hres_eq
    have hLR : (kdvLaxPairOp D u * Rop).coeff (-1) = Rop.coeff (-3) + u * Rop.coeff (-1) := by
      rw [kdvLaxPairOp_def, add_mul, coeff_add, coeff_dPow_two_mul, coeff_C_mul,
        show (-1 : ℤ) - 2 = -3 by rfl]
      have hzero : (2 : ℤ) • D (Rop.coeff (-1 - 1)) + D (D (Rop.coeff (-1))) = 0 := by
        rw [show (-1 : ℤ) - 1 = -2 by rfl]
        exact hcoeff1
      linear_combination hzero
    rw [hLR] at hres_eq
    have h2 := congrArg (fun a : A ↦ (2 : ℕ) • a) hres_eq
    rw [← mul_nsmul, mul_comm (4 ^ (n + 1)) 2, ← mul_nsmul, mul_comm 4 2] at h2
    rw [kdvPotential_def, residue_def, h2]
    rfl
  rw [nsmul_eq_mul, Nat.cast_ofNat] at hr1_eq hF_eq
  have hD_rel1 : (2 : A) * D (D (Rop.coeff (-2))) = -((D : A → A)^[2] (D (Rop.coeff (-1)))) := by
    have h := congrArg D hrel1
    rw [map_zsmul, map_neg, zsmul_eq_mul, Int.cast_ofNat] at h
    exact h
  have h2_smul (x : A) : (2 : A) * x = (2 : ℕ) • x := by rw [nsmul_eq_mul, Nat.cast_ofNat]
  have hD2_F : (2 : A) * (D : A → A)^[2] (D (Rop.coeff (-1))) =
      (D : A → A)^[2] (kdvHierarchyFlow D u n) := by
    rw [← hF_eq, h2_smul, h2_smul]
    change (2 : ℕ) • D (D (D (Rop.coeff (-1)))) = D (D ((2 : ℕ) • D (Rop.coeff (-1))))
    rw [map_nsmul, map_nsmul]
  rw [zsmul_eq_mul, Int.cast_ofNat] at hrel2
  rw [kdvHierarchyFlow_def, hpot, map_nsmul, map_add, D.leibniz, nsmul_eq_mul, Nat.cast_ofNat]
  linear_combination 4 * hrel2 - 2 * hD_rel1 + hD2_F + 4 * u * hF_eq + 2 * D u * hr1_eq

@[simp]
theorem kdvLaxB_zero (D : Derivation R A A) (u : A) :
    kdvLaxB D u 0 = TauCeti.OreExtension.X := by
  apply toPseudoDiffOp_injective (D := D)
  rw [kdvLaxB_def, pow_zero, one_smul, pow_one, ← posPartOp_def, toPseudoDiffOp_X]
  ext r
  rw [coeff_posPartOp, coeff_d]
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [ite_eq_left le_rfl, ite_eq_right (by omega), kdvRoot_def, coeff_sqrtSecondOrder_zero]
  · rw [ite_eq_left (by omega)]
    rcases lt_trichotomy r 1 with hr1 | rfl | hr1
    · omega
    · rw [ite_eq_left rfl, kdvRoot_def, coeff_sqrtSecondOrder_one]
    · rw [ite_eq_right (by omega), kdvRoot_def, coeff_sqrtSecondOrder_gt_one D u hr1]

@[simp]
theorem kdvLaxBOp_zero (D : Derivation R A A) (u : A) :
    kdvLaxBOp D u 0 = d := by
  rw [kdvLaxBOp_def, kdvLaxB_zero, toPseudoDiffOp_X]

@[simp]
theorem kdvPotential_zero (D : Derivation R A A) (u : A) :
    kdvPotential D u 0 = u := by
  rw [kdvPotential_def, pow_zero, mul_one, pow_one, residue_def, kdvRoot_def,
    coeff_sqrtSecondOrder_neg_one, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  norm_num

@[simp]
theorem kdvHierarchyFlow_zero (D : Derivation R A A) (u : A) :
    kdvHierarchyFlow D u 0 = D u := by
  rw [kdvHierarchyFlow_def, kdvPotential_zero]

private theorem coeff_kdvRoot_cube (D : Derivation R A A) (u : A) :
    (kdvRoot D u ^ 3).coeff 3 = 1 ∧
      (kdvRoot D u ^ 3).coeff 2 = 0 ∧
      (kdvRoot D u ^ 3).coeff 1 = (3 / 2 : ℚ) • u ∧
      (kdvRoot D u ^ 3).coeff 0 = (3 / 4 : ℚ) • D u ∧
      (kdvRoot D u ^ 3).coeff (-1) = (1 / 8 : ℚ) • ((D : A → A)^[2] u + 3 * u ^ 2) := by
  have h3 : kdvRoot D u ^ 3 = kdvRoot D u * dPow 2 + kdvRoot D u * C u := by
    rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one, kdvRoot_sq, kdvLaxPairOp_def, mul_add]
  have hP_top : ∀ m, (1 : ℤ) < m → (kdvRoot D u).coeff m = 0 := fun _ hm ↦
    coeff_sqrtSecondOrder_gt_one D u hm
  have hu_top : ∀ n, (0 : ℤ) < n → (C (D := D) u).coeff n = 0 := fun n hn ↦ by
    rw [coeff_C, ite_eq_right (by omega)]
  have hPu : ∀ r : ℤ, (kdvRoot D u * C u).coeff r =
      ∑ m ∈ Finset.Icc r 1, Ring.choose m (m - r).toNat •
        ((kdvRoot D u).coeff m * (D : A → A)^[(m - r).toNat] u) := fun r ↦ by
    rw [coeff_mul_eq_sum hP_top hu_top r, sub_zero]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.sum_eq_single (0 : ℤ)]
    · rw [add_zero, coeff_C, ite_eq_left rfl]
    · intro n _ hn
      rw [coeff_C, ite_eq_right hn, iterate_deriv_zero D, mul_zero, smul_zero]
    · intro h0
      exact False.elim (h0 (Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp hm).1], le_rfl⟩))
  have hc3 : (kdvRoot D u * C u).coeff 3 = 0 := by
    rw [hPu, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  have hc2 : (kdvRoot D u * C u).coeff 2 = 0 := by
    rw [hPu, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  have hc1 : (kdvRoot D u * C u).coeff 1 = u := by
    rw [hPu, Finset.Icc_self, Finset.sum_singleton, sub_self, Int.toNat_zero,
      Ring.choose_zero_right, one_smul, Function.iterate_zero_apply, kdvRoot_def,
      coeff_sqrtSecondOrder_one, one_mul]
  have hc0 : (kdvRoot D u * C u).coeff 0 = D u := by
    have hIcc0 : Finset.Icc (0 : ℤ) 1 = {0, 1} := by decide
    have hs0 : (0 : ℤ) ∉ ({1} : Finset ℤ) := by decide
    rw [hPu, hIcc0, Finset.sum_insert hs0, Finset.sum_singleton]
    norm_num [kdvRoot_def, coeff_sqrtSecondOrder_zero, coeff_sqrtSecondOrder_one,
      Function.iterate_succ_apply', Function.iterate_zero_apply]
  have hcm1 : (kdvRoot D u * C u).coeff (-1) = (1 / 2 : ℚ) • u ^ 2 := by
    have hIcc1 : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
    have hs1 : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ) := by decide
    have hs0 : (0 : ℤ) ∉ ({1} : Finset ℤ) := by decide
    rw [hPu, hIcc1, Finset.sum_insert hs1, Finset.sum_insert hs0, Finset.sum_singleton]
    have hch12 : Ring.choose (1 : ℤ) 2 = 0 := by
      rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, Ring.choose_natCast]
      norm_num
    norm_num [kdvRoot_def, coeff_sqrtSecondOrder_neg_one, coeff_sqrtSecondOrder_zero,
      coeff_sqrtSecondOrder_one, hch12, sq, smul_mul_assoc]
  rw [h3]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [coeff_add, coeff_mul_dPow, hc3, add_zero, kdvRoot_def, show (3 : ℤ) - 2 = 1 from rfl,
      coeff_sqrtSecondOrder_one]
  · rw [coeff_add, coeff_mul_dPow, hc2, add_zero, kdvRoot_def, show (2 : ℤ) - 2 = 0 from rfl,
      coeff_sqrtSecondOrder_zero]
  · rw [coeff_add, coeff_mul_dPow, hc1, kdvRoot_def, show (1 : ℤ) - 2 = -1 from rfl,
      coeff_sqrtSecondOrder_neg_one]
    calc
      (1 / 2 : ℚ) • u + u = (1 / 2 : ℚ) • u + (1 : ℚ) • u := by rw [one_smul]
      _ = ((1 / 2 : ℚ) + 1) • u := (add_smul _ _ _).symm
      _ = (3 / 2 : ℚ) • u := by norm_num
  · rw [coeff_add, coeff_mul_dPow, hc0, kdvRoot_def, show (0 : ℤ) - 2 = -2 from rfl,
      coeff_sqrtSecondOrder_neg_two]
    calc
      -(1 / 4 : ℚ) • D u + D u = -(1 / 4 : ℚ) • D u + (1 : ℚ) • D u := by rw [one_smul]
      _ = (-(1 / 4 : ℚ) + 1) • D u := (add_smul _ _ _).symm
      _ = (3 / 4 : ℚ) • D u := by norm_num
  · rw [coeff_add, coeff_mul_dPow, hcm1, kdvRoot_def, show (-1 : ℤ) - 2 = -3 from rfl,
      coeff_sqrtSecondOrder_neg_three,
      show (1 / 2 : ℚ) • u ^ 2 = (1 / 8 : ℚ) • (4 * u ^ 2) by
        rw [← show ((4 : ℕ) : A) = 4 from rfl, ← nsmul_eq_mul 4, ← Nat.cast_smul_eq_nsmul ℚ,
          smul_smul]
        norm_num,
      ← smul_add, Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_zero_apply]
    congr 1
    ring

/-- Explicit third-order KdV Lax operator
$B_1 = 4 D^3 + 6 u D + 3 (D u)$. -/
theorem kdvLaxB_one (D : Derivation R A A) (u : A) :
    kdvLaxB D u 1 =
      (4 : ℕ) • TauCeti.OreExtension.X ^ 3 +
        TauCeti.OreExtension.C (6 * u) * TauCeti.OreExtension.X +
        TauCeti.OreExtension.C (3 * D u) := by
  apply toPseudoDiffOp_injective (D := D)
  rw [kdvLaxB_def, pow_one, map_nsmul, ← posPartOp_def]
  rw [map_add toPseudoDiffOp, map_add toPseudoDiffOp, map_nsmul toPseudoDiffOp,
    map_pow toPseudoDiffOp, map_mul toPseudoDiffOp, toPseudoDiffOp_X, toPseudoDiffOp_C,
    toPseudoDiffOp_C, d_pow_natCast]
  have hk := coeff_kdvRoot_cube D u
  have hP_top : ∀ m, (3 : ℤ) < m → (kdvRoot D u ^ 3).coeff m = 0 := fun m hm ↦ by
    have hP1 : ∀ a, (1 : ℤ) < a → (kdvRoot D u).coeff a = 0 := fun _ ha ↦
      coeff_sqrtSecondOrder_gt_one D u ha
    have hP2 : ∀ a, (2 : ℤ) < a → (kdvRoot D u ^ 2).coeff a = 0 := fun a ha ↦ by
      rw [sq]
      exact coeff_mul_eq_zero_of_lt hP1 hP1 (by omega)
    rw [pow_succ]
    exact coeff_mul_eq_zero_of_lt hP2 hP1 (by omega)
  ext r
  simp only [coeff_add, coeff_smul, coeff_posPartOp, coeff_C_mul, coeff_C, coeff_dPow]
  rcases eq_or_ne r 3 with rfl | hr3
  · simp [hk.1]
  · rcases eq_or_ne r 2 with rfl | hr2
    · simp [hk.2.1]
    · rcases eq_or_ne r 1 with rfl | hr1
      · suffices (4 : ℕ) • ((3 / 2 : ℚ) • u) = 6 * u by simpa [hk.2.2.1] using this
        rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
          show ((4 : ℕ) : ℚ) * (3 / 2 : ℚ) = (6 : ℕ) by norm_num,
          Nat.cast_smul_eq_nsmul ℚ, nsmul_eq_mul, Nat.cast_ofNat]
      · rcases eq_or_ne r 0 with rfl | hr0
        · suffices (4 : ℕ) • ((3 / 4 : ℚ) • D u) = 3 * D u by simpa [hk.2.2.2.1] using this
          rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
            show ((4 : ℕ) : ℚ) * (3 / 4 : ℚ) = (3 : ℕ) by norm_num,
            Nat.cast_smul_eq_nsmul ℚ, nsmul_eq_mul, Nat.cast_ofNat]
        · rcases lt_or_ge r 0 with hr_neg | hr_nonneg
          · simp [ite_eq_right (by omega : ¬0 ≤ r), ite_eq_right (by omega : r ≠ 3),
              ite_eq_right hr1, ite_eq_right hr0]
          · simp [hP_top r (by omega), ite_eq_right (by omega : r ≠ 3),
              ite_eq_right hr1, ite_eq_right hr0]

/-- Explicit potential $w_1 = D^2 u + 3 u^2$. -/
@[simp]
theorem kdvPotential_one (D : Derivation R A A) (u : A) :
    kdvPotential D u 1 = (D : A → A)^[2] u + 3 * u ^ 2 := by
  rw [kdvPotential_def, pow_one, residue_def, (coeff_kdvRoot_cube D u).2.2.2.2,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  norm_num

/-- Explicit third-order KdV flow $F_3 = D^3 u + 6 u D u$. -/
@[simp]
theorem kdvHierarchyFlow_one (D : Derivation R A A) (u : A) :
    kdvHierarchyFlow D u 1 = (D : A → A)^[3] u + 6 * u * D u := by
  rw [kdvHierarchyFlow_def, kdvPotential_one, map_add,
    show D ((D : A → A)^[2] u) = (D : A → A)^[3] u from rfl,
    show (3 : A) * u ^ 2 = (3 : ℕ) • u ^ 2 from (nsmul_eq_mul 3 _).symm,
    map_nsmul, sq, D.leibniz, smul_eq_mul]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Explicit fifth-order KdV flow
$F_5 = D^5 u + 10 u D^3 u + 20 (D u)(D^2 u) + 30 u^2 D u$. -/
@[simp]
theorem kdvHierarchyFlow_two (D : Derivation R A A) (u : A) :
    kdvHierarchyFlow D u 2 =
      (D : A → A)^[5] u + 10 * u * (D : A → A)^[3] u +
        20 * D u * (D : A → A)^[2] u + 30 * u ^ 2 * D u := by
  rw [kdvHierarchyFlow_recursion D u 1, kdvHierarchyFlow_one, kdvPotential_one]
  have h5 : (D : A → A)^[2] ((D : A → A)^[3] u) = (D : A → A)^[5] u := by
    rw [← Function.iterate_add_apply]
  have h2_mul : (D : A → A)^[2] (6 * u * D u) =
      6 * ((D : A → A)^[2] u * D u + 2 * (D u * (D : A → A)^[2] u) +
        u * (D : A → A)^[3] u) := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [show 6 * u * D u = (6 : ℕ) • (u * D u) by rw [nsmul_eq_mul, Nat.cast_ofNat, mul_assoc]]
    rw [map_nsmul, map_nsmul, D.leibniz, map_add, smul_eq_mul, smul_eq_mul, D.leibniz, D.leibniz]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    rw [show D (D u) = (D : A → A)^[2] u from rfl,
      show D ((D : A → A)^[2] u) = (D : A → A)^[3] u from rfl]
    ring
  rw [show (D : A → A)^[2] ((D : A → A)^[3] u + 6 * u * D u) =
    (D : A → A)^[2] ((D : A → A)^[3] u) + (D : A → A)^[2] (6 * u * D u) by
      change D (D ((D : A → A)^[3] u + 6 * u * D u)) = _
      rw [map_add, map_add]; rfl,
    h5, h2_mul]
  ring

section

omit [Algebra ℚ A] in
/-- Compatibility of `kdvLaxPairOp` with differential algebra homomorphisms. -/
theorem mapAlgHom_kdvLaxPairOp {B : Type*} [CommRing B] [Algebra R B]
    {D : Derivation R A A} {E : Derivation R B B} (f : A →ₐ[R] B)
    (hf : ∀ a : A, f (D a) = E (f a)) (u : A) :
    mapAlgHom f hf (kdvLaxPairOp D u) = kdvLaxPairOp E (f u) := by
  rw [kdvLaxPairOp_def, map_add, mapAlgHom_dPow, mapAlgHom_C, kdvLaxPairOp_def]

/-- Compatibility of `kdvLaxB` with differential algebra homomorphisms. -/
theorem mapAlgHom_kdvLaxB {B : Type*} [CommRing B] [Algebra R B] [Algebra ℚ B]
    {D : Derivation R A A} {E : Derivation R B B} (f : A →ₐ[R] B)
    (hf : ∀ a : A, f (D a) = E (f a)) (u : A) (n : ℕ) :
    TauCeti.OreExtension.mapAlgHom f (fun _ ↦ rfl) hf (kdvLaxB D u n) =
      kdvLaxB E (f u) n := by
  apply toPseudoDiffOp_injective (D := E)
  rw [← mapAlgHom_toPseudoDiffOp f hf, kdvLaxB_def, map_nsmul, ← posPartOp_def, map_nsmul,
    mapAlgHom_posPartOp, map_pow, kdvRoot_def, mapAlgHom_sqrtSecondOrder, kdvLaxB_def,
    map_nsmul, ← posPartOp_def, kdvRoot_def]

/-- Compatibility of `kdvLaxBOp` with differential algebra homomorphisms. -/
theorem mapAlgHom_kdvLaxBOp {B : Type*} [CommRing B] [Algebra R B] [Algebra ℚ B]
    {D : Derivation R A A} {E : Derivation R B B} (f : A →ₐ[R] B)
    (hf : ∀ a : A, f (D a) = E (f a)) (u : A) (n : ℕ) :
    mapAlgHom f hf (kdvLaxBOp D u n) = kdvLaxBOp E (f u) n := by
  rw [kdvLaxBOp_def, kdvLaxB_def, map_nsmul, ← posPartOp_def, map_nsmul, mapAlgHom_posPartOp,
    map_pow, kdvRoot_def, mapAlgHom_sqrtSecondOrder, kdvLaxBOp_def, kdvLaxB_def, map_nsmul,
    ← posPartOp_def, kdvRoot_def]

/-- Compatibility of `kdvPotential` with differential algebra homomorphisms. -/
theorem mapAlgHom_kdvPotential {B : Type*} [CommRing B] [Algebra R B] [Algebra ℚ B]
    {D : Derivation R A A} {E : Derivation R B B} (f : A →ₐ[R] B)
    (hf : ∀ a : A, f (D a) = E (f a)) (u : A) (n : ℕ) :
    f (kdvPotential D u n) = kdvPotential E (f u) n := by
  rw [kdvPotential_def, map_nsmul, ← residue_mapAlgHom f hf, map_pow, kdvRoot_def,
    mapAlgHom_sqrtSecondOrder, kdvPotential_def, kdvRoot_def]

/-- Compatibility of `kdvHierarchyFlow` with differential algebra homomorphisms. -/
theorem mapAlgHom_kdvHierarchyFlow {B : Type*} [CommRing B] [Algebra R B] [Algebra ℚ B]
    {D : Derivation R A A} {E : Derivation R B B} (f : A →ₐ[R] B)
    (hf : ∀ a : A, f (D a) = E (f a)) (u : A) (n : ℕ) :
    f (kdvHierarchyFlow D u n) = kdvHierarchyFlow E (f u) n := by
  rw [kdvHierarchyFlow_def, hf, mapAlgHom_kdvPotential f hf u n, kdvHierarchyFlow_def]

/-- **Zero-curvature equation for the KdV hierarchy**: whenever `T_m, T_n : Derivation R A A`
commute with `D` and evolve `u` along `kdvHierarchyFlow D u m` and `kdvHierarchyFlow D u n`,
`mapDeriv T_m (kdvLaxBOp D u n) - mapDeriv T_n (kdvLaxBOp D u m) =
  ⁅kdvLaxBOp D u m, kdvLaxBOp D u n⁆`. -/
theorem kdv_zero_curvature {D T_m T_n : Derivation R A A} {u : A} (m n : ℕ)
    (hm : ⁅D, T_m⁆ = 0) (hn : ⁅D, T_n⁆ = 0)
    (hum : T_m u = kdvHierarchyFlow D u m) (hun : T_n u = kdvHierarchyFlow D u n) :
    mapDeriv T_m (kdvLaxBOp D u n) - mapDeriv T_n (kdvLaxBOp D u m) =
      ⁅kdvLaxBOp D u m, kdvLaxBOp D u n⁆ := by
  let P := kdvRoot D u
  let Bm := kdvLaxBOp D u m
  let Bn := kdvLaxBOp D u n
  let Rm : PseudoDiffOp D := (4 ^ m : ℕ) • negPartOp (P ^ (2 * m + 1))
  let Rn : PseudoDiffOp D := (4 ^ n : ℕ) • negPartOp (P ^ (2 * n + 1))
  let Qm : PseudoDiffOp D := (4 ^ m : ℕ) • P ^ (2 * m + 1)
  let Qn : PseudoDiffOp D := (4 ^ n : ℕ) • P ^ (2 * n + 1)
  have hTP_m : mapDeriv T_m P = ⁅Bm, P⁆ := by
    refine mapDeriv_sqrtSecondOrder_eq_lie hm u ?_
    rw [← kdvLaxPairOp_def, lie_kdvLaxBOp_kdvLaxPairOp, ← hum]
  have hTP_n : mapDeriv T_n P = ⁅Bn, P⁆ := by
    refine mapDeriv_sqrtSecondOrder_eq_lie hn u ?_
    rw [← kdvLaxPairOp_def, lie_kdvLaxBOp_kdvLaxPairOp, ← hun]
  have hpow_lie : ∀ (B : PseudoDiffOp D) (T : Derivation R A A), ⁅D, T⁆ = 0 →
      mapDeriv T P = ⁅B, P⁆ → ∀ k : ℕ, mapDeriv T (P ^ k) = ⁅B, P ^ k⁆ := by
    intro B T hDT hTP k
    induction k with
    | zero =>
      rw [pow_zero]
      have h1 : mapDeriv T (1 : PseudoDiffOp D) = 0 := by
        rw [← map_one C, mapDeriv_C, Derivation.map_one_eq_zero, map_zero]
      rw [h1, Ring.lie_def, mul_one, one_mul, sub_self]
    | succ k ih =>
      rw [pow_succ', mapDeriv_mul hDT, hTP, ih, Ring.lie_def, Ring.lie_def, Ring.lie_def]
      simp only [sub_mul, mul_sub, mul_assoc]
      abel
  have hTQn_m : mapDeriv T_m Qn = ⁅Bm, Qn⁆ := by
    change mapDeriv T_m ((4 ^ n : ℕ) • P ^ (2 * n + 1)) = ⁅Bm, (4 ^ n : ℕ) • P ^ (2 * n + 1)⁆
    rw [map_nsmul, hpow_lie Bm T_m hm hTP_m, Ring.lie_def, Ring.lie_def, mul_smul_comm,
      smul_mul_assoc, ← smul_sub]
  have hTQm_n : mapDeriv T_n Qm = ⁅Bn, Qm⁆ := by
    change mapDeriv T_n ((4 ^ m : ℕ) • P ^ (2 * m + 1)) = ⁅Bn, (4 ^ m : ℕ) • P ^ (2 * m + 1)⁆
    rw [map_nsmul, hpow_lie Bn T_n hn hTP_n, Ring.lie_def, Ring.lie_def, mul_smul_comm,
      smul_mul_assoc, ← smul_sub]
  have hpos_m : mapDeriv T_m Bn = ⁅Bm, Bn⁆ + posPartOp ⁅Bm, Rn⁆ := by
    have h1 := congrArg posPartOp hTQn_m
    rw [← mapDeriv_posPartOp, show posPartOp Qn = Bn by
      dsimp only [Qn, Bn]
      rw [kdvLaxBOp_def, kdvLaxB_def, map_nsmul, posPartOp_def, ← map_nsmul],
      show Qn = Bn + Rn from (kdvLaxBOp_add_negPart u n).symm, pseudo_lie_add, map_add,
      show posPartOp ⁅Bm, Bn⁆ = ⁅Bm, Bn⁆ by
        dsimp only [Bm, Bn]
        rw [kdvLaxBOp_def, kdvLaxBOp_def, Ring.lie_def, ← map_mul, ← map_mul, ← map_sub,
          posPartOp_toPseudoDiffOp]]
      at h1
    exact h1
  have hpos_n : mapDeriv T_n Bm = ⁅Bn, Bm⁆ + posPartOp ⁅Bn, Rm⁆ := by
    have h1 := congrArg posPartOp hTQm_n
    rw [← mapDeriv_posPartOp, show posPartOp Qm = Bm by
      dsimp only [Qm, Bm]
      rw [kdvLaxBOp_def, kdvLaxB_def, map_nsmul, posPartOp_def, ← map_nsmul],
      show Qm = Bm + Rm from (kdvLaxBOp_add_negPart u m).symm, pseudo_lie_add, map_add,
      show posPartOp ⁅Bn, Bm⁆ = ⁅Bn, Bm⁆ by
        dsimp only [Bm, Bn]
        rw [kdvLaxBOp_def, kdvLaxBOp_def, Ring.lie_def, ← map_mul, ← map_mul, ← map_sub,
          posPartOp_toPseudoDiffOp]]
      at h1
    exact h1
  have hQQ : ⁅Qm, Qn⁆ = 0 := by
    have hcomm : P ^ (2 * m + 1) * P ^ (2 * n + 1) = P ^ (2 * n + 1) * P ^ (2 * m + 1) := by
      rw [← pow_add, ← pow_add, add_comm]
    dsimp only [Qm, Qn]
    rw [Ring.lie_def, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (4 ^ n), hcomm, sub_self]
  have hRR : posPartOp ⁅Rm, Rn⁆ = 0 := by
    have hRm : ∀ r, (-1 : ℤ) < r → Rm.coeff r = 0 := fun r hr ↦ by
      dsimp only [Rm]; rw [coeff_smul, coeff_negPartOp_upperBound _ hr, smul_zero]
    have hRn : ∀ r, (-1 : ℤ) < r → Rn.coeff r = 0 := fun r hr ↦ by
      dsimp only [Rn]; rw [coeff_smul, coeff_negPartOp_upperBound _ hr, smul_zero]
    ext r
    rw [coeff_posPartOp, coeff_zero]
    split_ifs with hr
    · exact coeff_lie_ge_top_eq_zero hRm hRn (by omega)
    · rfl
  have hsplit : ⁅Qm, Qn⁆ = ⁅Bm, Bn⁆ + ⁅Bm, Rn⁆ - ⁅Bn, Rm⁆ + ⁅Rm, Rn⁆ := by
    rw [show Qm = Bm + Rm from (kdvLaxBOp_add_negPart u m).symm,
      show Qn = Bn + Rn from (kdvLaxBOp_add_negPart u n).symm, pseudo_add_lie, pseudo_lie_add,
      pseudo_lie_add, ← pseudo_lie_skew Rm Bn]
    abel
  have hpos_diff : posPartOp ⁅Bm, Rn⁆ - posPartOp ⁅Bn, Rm⁆ = -⁅Bm, Bn⁆ := by
    have h0 := congrArg posPartOp (hQQ.symm.trans hsplit)
    rw [map_zero, map_add, map_sub, map_add, hRR, add_zero,
      show posPartOp ⁅Bm, Bn⁆ = ⁅Bm, Bn⁆ by
        dsimp only [Bm, Bn]
        rw [kdvLaxBOp_def, kdvLaxBOp_def, Ring.lie_def, ← map_mul, ← map_mul, ← map_sub,
          posPartOp_toPseudoDiffOp], add_sub_assoc]
      at h0
    exact eq_neg_of_add_eq_zero_right h0.symm
  rw [hpos_m, hpos_n, ← pseudo_lie_skew Bm Bn]
  change (⁅Bm, Bn⁆ + posPartOp ⁅Bm, Rn⁆) - (-⁅Bm, Bn⁆ + posPartOp ⁅Bn, Rm⁆) = ⁅Bm, Bn⁆
  rw [sub_eq_add_neg, neg_add, neg_neg]
  calc
    ⁅Bm, Bn⁆ + posPartOp ⁅Bm, Rn⁆ + (⁅Bm, Bn⁆ + -posPartOp ⁅Bn, Rm⁆)
      = ⁅Bm, Bn⁆ + ⁅Bm, Bn⁆ + (posPartOp ⁅Bm, Rn⁆ - posPartOp ⁅Bn, Rm⁆) := by abel
    _ = ⁅Bm, Bn⁆ + ⁅Bm, Bn⁆ + -⁅Bm, Bn⁆ := by rw [hpos_diff]
    _ = ⁅Bm, Bn⁆ := by abel

/-- **Commutativity of the abstract KdV hierarchy flows on `u`**: whenever
`T_m, T_n : Derivation R A A` commute with `D` and satisfy `T_m u = F_{2m+1}`, `T_n u = F_{2n+1}`,
we have `[T_m, T_n] u = 0`. -/
theorem kdv_flows_commute_at_u {D T_m T_n : Derivation R A A} {u : A} (m n : ℕ)
    (hm : ⁅D, T_m⁆ = 0) (hn : ⁅D, T_n⁆ = 0)
    (hum : T_m u = kdvHierarchyFlow D u m) (hun : T_n u = kdvHierarchyFlow D u n) :
    ⁅T_m, T_n⁆ u = 0 := by
  let L := kdvLaxPairOp D u
  let Bm := kdvLaxBOp D u m
  let Bn := kdvLaxBOp D u n
  have hLm : mapDeriv T_m L = ⁅Bm, L⁆ := by
    dsimp only [L, Bm]
    rw [kdvLaxPairOp_def, map_add, mapDeriv_dPow, mapDeriv_C, zero_add, hum,
      ← kdvLaxPairOp_def, lie_kdvLaxBOp_kdvLaxPairOp]
  have hLn : mapDeriv T_n L = ⁅Bn, L⁆ := by
    dsimp only [L, Bn]
    rw [kdvLaxPairOp_def, map_add, mapDeriv_dPow, mapDeriv_C, zero_add, hun,
      ← kdvLaxPairOp_def, lie_kdvLaxBOp_kdvLaxPairOp]
  have hmn := congrArg (mapDeriv T_m) hLn
  have hnm := congrArg (mapDeriv T_n) hLm
  rw [mapDeriv_lie hm, hLm] at hmn
  rw [mapDeriv_lie hn, hLn] at hnm
  have hdiff : mapDeriv T_m (mapDeriv T_n L) - mapDeriv T_n (mapDeriv T_m L) = 0 := by
    rw [hmn, hnm]
    have hjac : ⁅Bn, ⁅Bm, L⁆⁆ - ⁅Bm, ⁅Bn, L⁆⁆ = -⁅⁅Bm, Bn⁆, L⁆ := by
      simp only [Ring.lie_def, sub_mul, mul_sub, mul_assoc]
      abel
    have hzc := kdv_zero_curvature m n hm hn hum hun
    change mapDeriv T_m Bn - mapDeriv T_n Bm = ⁅Bm, Bn⁆ at hzc
    have h1 : ⁅mapDeriv T_m Bn - mapDeriv T_n Bm, L⁆ = ⁅⁅Bm, Bn⁆, L⁆ := by rw [hzc]
    rw [pseudo_sub_lie] at h1
    calc
      (⁅mapDeriv T_m Bn, L⁆ + ⁅Bn, ⁅Bm, L⁆⁆) - (⁅mapDeriv T_n Bm, L⁆ + ⁅Bm, ⁅Bn, L⁆⁆)
        = (⁅mapDeriv T_m Bn, L⁆ - ⁅mapDeriv T_n Bm, L⁆) +
            (⁅Bn, ⁅Bm, L⁆⁆ - ⁅Bm, ⁅Bn, L⁆⁆) := by abel
      _ = ⁅⁅Bm, Bn⁆, L⁆ + -⁅⁅Bm, Bn⁆, L⁆ := by rw [h1, hjac]
      _ = 0 := add_neg_cancel _
  have hc0 := congrArg (fun X : PseudoDiffOp D ↦ X.coeff 0) hdiff
  rw [coeff_sub, coeff_zero] at hc0
  have hL_coeff0 : ∀ T : Derivation R A A, (mapDeriv T L).coeff 0 = T u := fun T ↦ by
    dsimp only [L]
    rw [kdvLaxPairOp_def, map_add, mapDeriv_dPow, mapDeriv_C, zero_add, coeff_C, ite_eq_left rfl]
  rw [coeff_mapDeriv, hL_coeff0 T_n, coeff_mapDeriv, hL_coeff0 T_m] at hc0
  exact hc0

end

end

section

/-- **Constant-free jet antiderivative uniqueness**: if `g : MvPolynomial (ι × ℕ) R` over a
characteristic-zero cancellative commutative semiring `R` satisfies
`MvPolynomial.differentialDeriv R ι g = 0` and `MvPolynomial.constantCoeff g = 0`, then `g = 0`. -/
theorem eq_zero_of_differentialDeriv_eq_zero_of_constantCoeff {R ι : Type*}
    [CommSemiring R] [IsCancelMulZero R] [CharZero R]
    {g : MvPolynomial (ι × ℕ) R}
    (hgD : MvPolynomial.differentialDeriv R ι g = 0)
    (hg0 : MvPolynomial.constantCoeff g = 0) :
    g = 0 := by
  classical
  let T : Finset (ι × ℕ) := g.vars.filter fun p ↦ MvPolynomial.pderiv p g ≠ 0
  have hpderiv_zero : ∀ p : ι × ℕ, MvPolynomial.pderiv p g = 0 := by
    by_contra hnot
    push Not at hnot
    have hT : T.Nonempty := by
      obtain ⟨p, hp⟩ := hnot
      refine ⟨p, Finset.mem_filter.mpr ⟨?_, hp⟩⟩
      by_contra hnotin
      exact hp (MvPolynomial.pderiv_eq_zero_of_notMem_vars hnotin)
    obtain ⟨p₀, hp₀T, hp₀max⟩ := Finset.exists_max_image T Prod.snd hT
    have hp₀_ne : MvPolynomial.pderiv p₀ g ≠ 0 := (Finset.mem_filter.mp hp₀T).2
    have hsucc_zero : MvPolynomial.pderiv (p₀.1, p₀.2 + 1) g = 0 := by
      by_contra hne
      have hmem : (p₀.1, p₀.2 + 1) ∈ T := Finset.mem_filter.mpr
        ⟨by by_contra hnotin; exact hne (MvPolynomial.pderiv_eq_zero_of_notMem_vars hnotin), hne⟩
      have hle := hp₀max (p₀.1, p₀.2 + 1) hmem
      omega
    have hcalc := congrArg (MvPolynomial.pderiv (p₀.1, p₀.2 + 1)) hgD
    rw [map_zero, MvPolynomial.differentialDeriv_eq_sum_vars_pderiv, map_sum] at hcalc
    have hsum :
        (∑ q ∈ g.vars, MvPolynomial.pderiv (p₀.1, p₀.2 + 1)
          (MvPolynomial.X (q.1, q.2 + 1) * MvPolynomial.pderiv q g)) =
        MvPolynomial.pderiv p₀ g := by
      rw [Finset.sum_eq_single p₀]
      · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.pderiv_X_self, mul_one,
          MvPolynomial.pderiv_comm, hsucc_zero, map_zero, mul_zero, zero_add]
      · intro q _ hqp
        have hne : (q.1, q.2 + 1) ≠ (p₀.1, p₀.2 + 1) := fun h ↦ by
          apply hqp
          cases p₀
          cases q
          simp_all
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.pderiv_X_of_ne hne,
          mul_zero, add_zero, MvPolynomial.pderiv_comm, hsucc_zero, map_zero, mul_zero]
      · intro hnot_in
        exact False.elim (hnot_in (Finset.mem_filter.mp hp₀T).1)
    rw [hsum] at hcalc
    exact hp₀_ne hcalc
  ext m
  rw [AddMonoidAlgebra.coeff_zero, zero_apply]
  by_cases hm : m = 0
  · subst hm
    rwa [MvPolynomial.constantCoeff_eq] at hg0
  · obtain ⟨p, hp⟩ : ∃ p, m p ≠ 0 := by
      by_contra h
      push Not at h
      exact hm (Finsupp.ext h)
    let m' : (ι × ℕ) →₀ ℕ := m - Finsupp.single p 1
    have hm' : m' + Finsupp.single p 1 = m := by
      ext q
      simp only [m', add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hq
      · subst hq; omega
      · simp
    have hcoeff := congrArg (fun f : MvPolynomial (ι × ℕ) R ↦ f.coeff m') (hpderiv_zero p)
    rw [MvPolynomial.coeff_pderiv, hm', AddMonoidAlgebra.coeff_zero, zero_apply] at hcoeff
    have hne : ((m' p : R) + 1) ≠ 0 := by
      rw [← Nat.cast_succ]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    exact mul_right_cancel₀ hne (hcoeff.trans (zero_mul _).symm)

end

section

open MvPolynomial

/-- The canonical universal jet derivation `∂_x` on `MvPolynomial (Unit × ℕ) ℚ`. -/
private noncomputable abbrev jetDx :
    Derivation ℚ (MvPolynomial (Unit × ℕ) ℚ) (MvPolynomial (Unit × ℕ) ℚ) :=
  MvPolynomial.differentialDeriv ℚ Unit

/-- Universal KdV hierarchy flow `F_{2n+1} ∈ MvPolynomial (Unit × ℕ) ℚ`. -/
@[expose] noncomputable def kdvJetFlow (n : ℕ) : MvPolynomial (Unit × ℕ) ℚ :=
  kdvHierarchyFlow (MvPolynomial.differentialDeriv ℚ Unit) (X ((), 0)) n

/-- Definitional unfolding of `kdvJetFlow`. -/
theorem kdvJetFlow_def (n : ℕ) :
    kdvJetFlow n = kdvHierarchyFlow (MvPolynomial.differentialDeriv ℚ Unit) (X ((), 0)) n :=
  rfl

/-- Universal KdV hierarchy potential `w_n ∈ MvPolynomial (Unit × ℕ) ℚ` satisfying
`F_{2n+1} = ∂_x w_n`. -/
@[expose] noncomputable def kdvJetPotential (n : ℕ) : MvPolynomial (Unit × ℕ) ℚ :=
  kdvPotential (MvPolynomial.differentialDeriv ℚ Unit) (X ((), 0)) n

/-- Definitional unfolding of `kdvJetPotential`. -/
theorem kdvJetPotential_def (n : ℕ) :
    kdvJetPotential n = kdvPotential (MvPolynomial.differentialDeriv ℚ Unit) (X ((), 0)) n :=
  rfl

/-- Universal KdV conserved density `ρ = (1/2) u_x^2 - u^3 ∈ MvPolynomial (Unit × ℕ) ℚ`. -/
@[expose] noncomputable def kdvJetDensity : MvPolynomial (Unit × ℕ) ℚ :=
  (1 / 2 : ℚ) • X ((), 1) ^ 2 - X ((), 0) ^ 3

/-- Definitional unfolding of `kdvJetDensity`. -/
theorem kdvJetDensity_def :
    kdvJetDensity = (1 / 2 : ℚ) • X ((), 1) ^ 2 - X ((), 0) ^ 3 :=
  rfl

/-- Total evolutionary time derivation `∂_{t_{2n+1}}` along the `n`-th KdV hierarchy flow
`kdvJetFlow n` on `MvPolynomial (Unit × ℕ) ℚ`. -/
@[expose] noncomputable def kdvJetTimeDeriv (n : ℕ) :
    Derivation ℚ (MvPolynomial (Unit × ℕ) ℚ) (MvPolynomial (Unit × ℕ) ℚ) :=
  MvPolynomial.mkDerivation ℚ
    fun p : Unit × ℕ ↦ (⇑(MvPolynomial.differentialDeriv ℚ Unit))^[p.2] (kdvJetFlow n)

/-- Definitional unfolding of `kdvJetTimeDeriv`. -/
theorem kdvJetTimeDeriv_def (n : ℕ) :
    kdvJetTimeDeriv n =
      MvPolynomial.mkDerivation ℚ
        fun p : Unit × ℕ ↦ (⇑(MvPolynomial.differentialDeriv ℚ Unit))^[p.2] (kdvJetFlow n) :=
  rfl

/-- Action of `kdvJetTimeDeriv n` on jet generators `X ((), m)`. -/
@[simp]
theorem kdvJetTimeDeriv_X (n : ℕ) (p : Unit × ℕ) :
    kdvJetTimeDeriv n (X p) = (⇑(MvPolynomial.differentialDeriv ℚ Unit))^[p.2] (kdvJetFlow n) :=
  mkDerivation_X ℚ _ p

private theorem jetDx_kdvJetTimeDeriv_comm (n : ℕ) (P : MvPolynomial (Unit × ℕ) ℚ) :
    jetDx (kdvJetTimeDeriv n P) = kdvJetTimeDeriv n (jetDx P) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    rw [C_eq_algebraMap, Derivation.map_algebraMap, Derivation.map_algebraMap, map_zero, map_zero]
  | add P₁ P₂ ih₁ ih₂ =>
    rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
  | mul_X P p ih =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, differentialDeriv_X, kdvJetTimeDeriv_X,
      Function.iterate_succ_apply', ih]
    ring

/-- The universal spatial jet derivation commutes with every KdV hierarchy time derivation:
`[∂_x, ∂_{t_{2n+1}}] = 0`. -/
@[simp]
theorem lie_differentialDeriv_kdvJetTimeDeriv (n : ℕ) :
    ⁅MvPolynomial.differentialDeriv ℚ Unit, kdvJetTimeDeriv n⁆ = 0 := by
  apply Derivation.ext
  intro P
  change jetDx (kdvJetTimeDeriv n P) - kdvJetTimeDeriv n (jetDx P) = 0
  rw [jetDx_kdvJetTimeDeriv_comm, sub_self]

/-- The constant coefficient of `kdvJetFlow n` vanishes for all `n`. -/
@[simp]
theorem constantCoeff_kdvJetFlow (n : ℕ) :
    constantCoeff (kdvJetFlow n) = 0 := by
  rw [kdvJetFlow_def, kdvHierarchyFlow_def]
  exact constantCoeff_differentialDeriv _

/-- The constant coefficient of `kdvJetTimeDeriv n P` vanishes for every polynomial `P`. -/
@[simp]
theorem constantCoeff_kdvJetTimeDeriv (n : ℕ) (P : MvPolynomial (Unit × ℕ) ℚ) :
    constantCoeff (kdvJetTimeDeriv n P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [C_eq_algebraMap, Derivation.map_algebraMap, map_zero]
  | add P₁ P₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, add_zero]
  | mul_X P p ih =>
    have hcc : constantCoeff ((⇑jetDx)^[p.2] (kdvJetFlow n)) = 0 := by
      cases p.2 with
      | zero => exact constantCoeff_kdvJetFlow n
      | succ k => rw [Function.iterate_succ_apply']; exact constantCoeff_differentialDeriv _
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, ih, mul_zero,
      add_zero, kdvJetTimeDeriv_X, hcc, mul_zero]

private noncomputable def constantCoeffAlgHom :
    MvPolynomial (Unit × ℕ) ℚ →ₐ[ℚ] ℚ where
  toRingHom := constantCoeff
  commutes' r := by simp

private theorem constantCoeffAlgHom_jetDx (P : MvPolynomial (Unit × ℕ) ℚ) :
    constantCoeffAlgHom (jetDx P) = (0 : Derivation ℚ ℚ ℚ) (constantCoeffAlgHom P) := by
  change constantCoeff (jetDx P) = 0
  exact constantCoeff_differentialDeriv P

/-- **Fifth-root residue identity**:
`32 • residue (kdvRoot D u ^ 5) = -10 • ((1/2) • D u ^ 2 - u ^ 3) + D (D^3 u + 10 u D u)`. -/
theorem residue_kdvRoot_pow_five {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra ℚ A] (D : Derivation R A A) (u : A) :
    (32 : ℚ) • residue (kdvRoot D u ^ 5) =
      -(10 : ℚ) • ((1 / 2 : ℚ) • D u ^ 2 - u ^ 3) +
        D ((D : A → A)^[3] u + 10 * u * D u) := by
  let u₀ : MvPolynomial (Unit × ℕ) ℚ := X ((), 0)
  let rhs₀ : MvPolynomial (Unit × ℕ) ℚ :=
    -(10 : ℚ) • ((1 / 2 : ℚ) • jetDx u₀ ^ 2 - u₀ ^ 3) +
      jetDx ((⇑jetDx)^[3] u₀ + 10 * u₀ * jetDx u₀)
  have hdiff₀ : jetDx ((32 : ℚ) • residue (kdvRoot jetDx u₀ ^ 5) - rhs₀) = 0 := by
    rw [map_sub, show (32 : ℚ) • residue (kdvRoot jetDx u₀ ^ 5) = kdvPotential jetDx u₀ 2 by
      rw [kdvPotential_def]; norm_num [← Nat.cast_smul_eq_nsmul ℚ],
      ← kdvHierarchyFlow_def, kdvHierarchyFlow_two]
    have hrhs : jetDx rhs₀ =
        (⇑jetDx)^[5] u₀ + 10 * u₀ * (⇑jetDx)^[3] u₀ +
          20 * jetDx u₀ * (⇑jetDx)^[2] u₀ + 30 * u₀ ^ 2 * jetDx u₀ := by
      dsimp only [rhs₀, u₀]
      simp only [map_add, map_sub, Derivation.map_smul, smul_sub, neg_smul, differentialDeriv_X,
        Function.iterate_succ_apply', Function.iterate_zero_apply, pow_succ, pow_zero, one_mul,
        Derivation.leibniz, smul_eq_mul, Derivation.map_ofNat, mul_zero, add_zero, zero_add,
        smul_smul]
      norm_num
      simp only [smul_eq_C_mul, map_ofNat]
      ring
    rw [hrhs, sub_self]
  have hcc₀ : constantCoeff ((32 : ℚ) • residue (kdvRoot jetDx u₀ ^ 5) - rhs₀) = 0 := by
    rw [map_sub, constantCoeff_smul]
    have hres_cc : constantCoeff (residue (kdvRoot jetDx u₀ ^ 5)) = 0 := by
      change constantCoeffAlgHom (residue (kdvRoot jetDx u₀ ^ 5)) = 0
      rw [← residue_mapAlgHom constantCoeffAlgHom constantCoeffAlgHom_jetDx, map_pow, kdvRoot_def,
        mapAlgHom_sqrtSecondOrder]
      have hu₀_cc : constantCoeffAlgHom u₀ = 0 := by simp [u₀, constantCoeffAlgHom]
      rw [hu₀_cc, sqrtSecondOrder_zero_eq_d, d_pow_natCast, residue_dPow, ite_eq_right (by decide)]
    have hrhs_cc : constantCoeff rhs₀ = 0 := by
      dsimp only [rhs₀, u₀]
      rw [map_add, constantCoeff_differentialDeriv, add_zero, constantCoeff_smul, map_sub,
        constantCoeff_smul, map_pow, map_pow, constantCoeff_differentialDeriv, constantCoeff_X]
      simp
    rw [hres_cc, hrhs_cc, smul_zero, sub_zero]
  have hid₀ : (32 : ℚ) • residue (kdvRoot jetDx u₀ ^ 5) = rhs₀ :=
    sub_eq_zero.mp (eq_zero_of_differentialDeriv_eq_zero_of_constantCoeff hdiff₀ hcc₀)
  let Dq : Derivation ℚ A A := toRatDerivation D
  let φ : MvPolynomial (Unit × ℕ) ℚ →ₐ[ℚ] A := differentialAeval Dq fun _ : Unit ↦ u
  have hφ := congrArg φ hid₀
  have hresφ : φ (residue (kdvRoot jetDx u₀ ^ 5)) = residue (kdvRoot D u ^ 5) := by
    rw [← residue_mapAlgHom φ (differentialAeval_differentialDeriv Dq (fun _ ↦ u)), map_pow,
      kdvRoot_def, mapAlgHom_sqrtSecondOrder, show φ u₀ = u by simp [u₀, φ], kdvRoot_def,
      residue_toRatDerivation_pow]
  rw [map_smul, hresφ] at hφ
  have hDq : ∀ a, Dq a = D a := fun _ ↦ rfl
  have hDq_iter : ∀ k a, (⇑Dq)^[k] a = (⇑D)^[k] a := iterate_deriv_congr Dq D fun _ ↦ rfl
  have hrhsφ : φ rhs₀ =
      -(10 : ℚ) • ((1 / 2 : ℚ) • D u ^ 2 - u ^ 3) + D ((D : A → A)^[3] u + 10 * u * D u) := by
    dsimp only [rhs₀, u₀]
    rw [map_add, map_smul, map_sub, map_smul, map_pow, map_pow,
      differentialAeval_differentialDeriv, differentialAeval_differentialDeriv,
      differentialAeval_X, Function.iterate_zero_apply]
    simp only [map_add, map_mul, map_ofNat, differentialAeval_iterate_differentialDeriv,
      differentialAeval_differentialDeriv, differentialAeval_X, Function.iterate_zero_apply,
      hDq, hDq_iter]
  rw [hrhsφ] at hφ
  exact hφ

/-- Explicit all-`n` polynomial conserved current `J_{2n+1} ∈ MvPolynomial (Unit × ℕ) ℚ`
constructed via Adler's residue Lie antiderivative on `P^5` so that
`∂_{t_{2n+1}} ρ = ∂_x J_{2n+1}` and `constantCoeff J_{2n+1} = 0`. -/
@[expose] noncomputable def kdvJetFlux (n : ℕ) : MvPolynomial (Unit × ℕ) ℚ :=
  (1 / 10 : ℚ) • kdvJetTimeDeriv n (X ((), 3) + 10 * X ((), 0) * X ((), 1)) -
    (16 / 5 : ℚ) • residueLieAntideriv (MvPolynomial.differentialDeriv ℚ Unit)
      (kdvLaxBOp (MvPolynomial.differentialDeriv ℚ Unit) (X ((), 0)) n)
      (kdvRoot (MvPolynomial.differentialDeriv ℚ Unit) (X ((), 0)) ^ 5)

/-- Definitional unfolding of `kdvJetFlux`. -/
theorem kdvJetFlux_def (n : ℕ) :
    kdvJetFlux n =
      (1 / 10 : ℚ) • kdvJetTimeDeriv n (X ((), 3) + 10 * X ((), 0) * X ((), 1)) -
        (16 / 5 : ℚ) • residueLieAntideriv (MvPolynomial.differentialDeriv ℚ Unit)
          (kdvLaxBOp (MvPolynomial.differentialDeriv ℚ Unit) (X ((), 0)) n)
          (kdvRoot (MvPolynomial.differentialDeriv ℚ Unit) (X ((), 0)) ^ 5) :=
  rfl

/-- Every polynomial conserved flux `kdvJetFlux n` has zero constant coefficient. -/
@[simp]
theorem constantCoeff_kdvJetFlux (n : ℕ) :
    constantCoeff (kdvJetFlux n) = 0 := by
  rw [kdvJetFlux_def, map_sub, constantCoeff_smul, constantCoeff_smul,
    constantCoeff_kdvJetTimeDeriv, smul_zero, zero_sub, neg_eq_zero, smul_eq_zero]
  right
  change constantCoeffAlgHom (residueLieAntideriv jetDx (kdvLaxBOp jetDx (X ((), 0)) n)
    (kdvRoot jetDx (X ((), 0)) ^ 5)) = 0
  rw [residueLieAntideriv_mapAlgHom constantCoeffAlgHom constantCoeffAlgHom_jetDx, map_pow,
    kdvRoot_def, mapAlgHom_sqrtSecondOrder]
  have hX0 : constantCoeffAlgHom (X ((), 0) : MvPolynomial (Unit × ℕ) ℚ) = 0 := by
    simp [constantCoeffAlgHom]
  rw [hX0, sqrtSecondOrder_zero_eq_d, d_pow_natCast,
    show dPow (D := (0 : Derivation ℚ ℚ ℚ)) (5 : ℕ) =
      toPseudoDiffOp (TauCeti.OreExtension.X ^ 5) by rw [map_pow, toPseudoDiffOp_X, d_pow_natCast],
    kdvLaxBOp_def, mapAlgHom_toPseudoDiffOp constantCoeffAlgHom constantCoeffAlgHom_jetDx,
    residueLieAntideriv_def, residueAntiderivHalf_toPseudoDiffOp_right,
    residueAntiderivHalf_toPseudoDiffOp_right, sub_self]

/-- **All-`n` KdV jet conservation law**: for every `n : ℕ`,
`kdvJetTimeDeriv n kdvJetDensity = MvPolynomial.differentialDeriv ℚ Unit (kdvJetFlux n)`. -/
theorem isJetConservationLaw_kdvJetFlux (n : ℕ) :
    kdvJetTimeDeriv n kdvJetDensity = MvPolynomial.differentialDeriv ℚ Unit (kdvJetFlux n) := by
  have hres5 := residue_kdvRoot_pow_five jetDx (X ((), 0))
  have hrw : kdvJetDensity = (1 / 2 : ℚ) • jetDx (X ((), 0)) ^ 2 - X ((), 0) ^ 3 := by
    rw [kdvJetDensity_def, differentialDeriv_X]
  rw [← hrw, show (jetDx : Derivation ℚ _ _)^[3] (X ((), 0)) = X ((), 3) by
    simp only [iterate_differentialDeriv_X, Nat.zero_add],
    show jetDx (X ((), 0)) = X ((), 1) from differentialDeriv_X _ _ _] at hres5
  have hT5 := congrArg (kdvJetTimeDeriv n) hres5
  have hT_res :
      kdvJetTimeDeriv n (residue (kdvRoot jetDx (X ((), 0)) ^ 5)) =
        jetDx (residueLieAntideriv jetDx (kdvLaxBOp jetDx (X ((), 0)) n)
          (kdvRoot jetDx (X ((), 0)) ^ 5)) := by
    rw [← residue_mapDeriv, apply_residueLieAntideriv]
    congr 1
    have hDT := lie_differentialDeriv_kdvJetTimeDeriv n
    have hTP : mapDeriv (kdvJetTimeDeriv n) (kdvRoot jetDx (X ((), 0))) =
        ⁅kdvLaxBOp jetDx (X ((), 0)) n, kdvRoot jetDx (X ((), 0))⁆ := by
      refine mapDeriv_sqrtSecondOrder_eq_lie hDT (X ((), 0)) ?_
      rw [← kdvLaxPairOp_def, lie_kdvLaxBOp_kdvLaxPairOp, ← kdvJetFlow_def, kdvJetTimeDeriv_X]
      rfl
    have hpow : ∀ k : ℕ, mapDeriv (kdvJetTimeDeriv n) (kdvRoot jetDx (X ((), 0)) ^ k) =
        ⁅kdvLaxBOp jetDx (X ((), 0)) n, kdvRoot jetDx (X ((), 0)) ^ k⁆ := fun k ↦ by
      induction k with
      | zero =>
        rw [pow_zero]
        have h1 : mapDeriv (kdvJetTimeDeriv n) (1 : PseudoDiffOp jetDx) = 0 := by
          rw [← map_one PseudoDifferential.C, mapDeriv_C, Derivation.map_one_eq_zero, map_zero]
        rw [h1, Ring.lie_def, mul_one, one_mul, sub_self]
      | succ k ih =>
        rw [pow_succ', mapDeriv_mul hDT, hTP, ih, Ring.lie_def, Ring.lie_def, Ring.lie_def]
        simp only [sub_mul, mul_sub, mul_assoc]
        abel
    exact hpow 5
  have hcomm : kdvJetTimeDeriv n (jetDx (X ((), 3) + 10 * X ((), 0) * X ((), 1))) =
      jetDx (kdvJetTimeDeriv n (X ((), 3) + 10 * X ((), 0) * X ((), 1))) :=
    (jetDx_kdvJetTimeDeriv_comm n _).symm
  rw [map_add, Derivation.map_smul, Derivation.map_smul, neg_smul, hT_res, hcomm] at hT5
  have h10 : (10 : ℚ) • kdvJetTimeDeriv n kdvJetDensity =
      jetDx (kdvJetTimeDeriv n (X ((), 3) + 10 * X ((), 0) * X ((), 1)) -
        (32 : ℚ) • residueLieAntideriv jetDx (kdvLaxBOp jetDx (X ((), 0)) n)
          (kdvRoot jetDx (X ((), 0)) ^ 5)) := by
    rw [map_sub, Derivation.map_smul, hT5]
    abel
  have hfin := congrArg (fun x : MvPolynomial (Unit × ℕ) ℚ ↦ (1 / 10 : ℚ) • x) h10
  rw [smul_smul, show (1 / 10 : ℚ) * 10 = 1 by norm_num, one_smul, ← deriv_rat_smul] at hfin
  rw [hfin, kdvJetFlux_def]
  congr 1
  rw [smul_sub, smul_smul, show (1 / 10 : ℚ) * 32 = 16 / 5 by norm_num]

/-- **Equation (27) operator identity for `kdvJetFlux n`**:
`∂_x J_{2n+1} = u_x ∂_x F_{2n+1} - 3 u^2 F_{2n+1}`. -/
theorem differentialDeriv_kdvJetFlux_eq (n : ℕ) :
    MvPolynomial.differentialDeriv ℚ Unit (kdvJetFlux n) =
      X ((), 1) * MvPolynomial.differentialDeriv ℚ Unit (kdvJetFlow n) -
        3 * X ((), 0) ^ 2 * kdvJetFlow n := by
  rw [← isJetConservationLaw_kdvJetFlux n, kdvJetDensity_def]
  simp only [map_sub, Derivation.map_smul, pow_succ, pow_zero, one_mul, Derivation.leibniz,
    smul_eq_mul, kdvJetTimeDeriv_X, Function.iterate_one, Function.iterate_zero_apply]
  rw [← two_smul ℚ (X ((), 1) * MvPolynomial.differentialDeriv ℚ Unit (kdvJetFlow n)),
    smul_smul, show (1 / 2 : ℚ) * 2 = 1 by norm_num, one_smul]
  ring

/-- **Full commutativity of KdV jet time derivations**:
`⁅kdvJetTimeDeriv m, kdvJetTimeDeriv n⁆ = 0` for all `m, n : ℕ`. -/
theorem lie_kdvJetTimeDeriv_eq_zero (m n : ℕ) :
    ⁅kdvJetTimeDeriv m, kdvJetTimeDeriv n⁆ = 0 := by
  have hu : ⁅kdvJetTimeDeriv m, kdvJetTimeDeriv n⁆ (X ((), 0)) = 0 :=
    kdv_flows_commute_at_u m n
      (lie_differentialDeriv_kdvJetTimeDeriv m)
      (lie_differentialDeriv_kdvJetTimeDeriv n)
      (by rw [kdvJetTimeDeriv_X, Function.iterate_zero_apply, kdvJetFlow_def])
      (by rw [kdvJetTimeDeriv_X, Function.iterate_zero_apply, kdvJetFlow_def])
  have hcomm : ∀ (k : ℕ) (p : MvPolynomial (Unit × ℕ) ℚ),
      ⁅kdvJetTimeDeriv m, kdvJetTimeDeriv n⁆ ((⇑jetDx)^[k] p) =
        (⇑jetDx)^[k] (⁅kdvJetTimeDeriv m, kdvJetTimeDeriv n⁆ p) := fun k p ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      change kdvJetTimeDeriv m (kdvJetTimeDeriv n (jetDx ((⇑jetDx)^[k] p))) -
          kdvJetTimeDeriv n (kdvJetTimeDeriv m (jetDx ((⇑jetDx)^[k] p))) =
        jetDx (kdvJetTimeDeriv m (kdvJetTimeDeriv n ((⇑jetDx)^[k] p)) -
          kdvJetTimeDeriv n (kdvJetTimeDeriv m ((⇑jetDx)^[k] p)))
      rw [← jetDx_kdvJetTimeDeriv_comm n, ← jetDx_kdvJetTimeDeriv_comm m,
        ← jetDx_kdvJetTimeDeriv_comm m, ← jetDx_kdvJetTimeDeriv_comm n, map_sub]
  refine Derivation.ext fun P ↦ ?_
  rw [zero_apply]
  induction P using MvPolynomial.induction_on with
  | C r => rw [C_eq_algebraMap, Derivation.map_algebraMap]
  | add P₁ P₂ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
  | mul_X P p ih =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih, mul_zero, add_zero]
    have hp : X p = (⇑jetDx)^[p.2] (X ((), 0)) := by
      rw [iterate_differentialDeriv_X, Nat.zero_add]
    rw [hp, hcomm, hu, iterate_deriv_zero jetDx, mul_zero]

/-- Explicit polynomial formula `F_1 = u_x`. -/
@[simp]
theorem kdvJetFlow_zero : kdvJetFlow 0 = X ((), 1) := by
  rw [kdvJetFlow_def, kdvHierarchyFlow_zero, differentialDeriv_X]

/-- Explicit polynomial formula `F_3 = u_{xxx} + 6 u u_x`. -/
@[simp]
theorem kdvJetFlow_one : kdvJetFlow 1 = X ((), 3) + 6 * X ((), 0) * X ((), 1) := by
  rw [kdvJetFlow_def, kdvHierarchyFlow_one]
  simp only [iterate_differentialDeriv_X, Nat.zero_add, differentialDeriv_X]

/-- Explicit polynomial formula `F_5 = u_{xxxxx} + 10 u u_{xxx} + 20 u_x u_{xx} + 30 u^2 u_x`. -/
@[simp]
theorem kdvJetFlow_two :
    kdvJetFlow 2 =
      X ((), 5) + 10 * X ((), 0) * X ((), 3) + 20 * X ((), 1) * X ((), 2) +
        30 * X ((), 0) ^ 2 * X ((), 1) := by
  rw [kdvJetFlow_def, kdvHierarchyFlow_two]
  simp only [iterate_differentialDeriv_X, Nat.zero_add, differentialDeriv_X]

private theorem eq_zero_of_two_smul_eq_zero {M : Type*} [AddCommMonoid M] [Module ℚ M]
    {x : M} (h : (2 : ℚ) • x = 0) : x = 0 := by
  have h1 := congrArg (fun m : M ↦ (1 / 2 : ℚ) • m) h
  rwa [smul_smul, show (1 / 2 : ℚ) * 2 = 1 by norm_num, one_smul, smul_zero] at h1

/-- Explicit polynomial conserved flux `J_1 = (1/2) u_x^2 - u^3`. -/
@[simp]
theorem kdvJetFlux_zero : kdvJetFlux 0 = kdvJetDensity := by
  refine sub_eq_zero.mp (eq_zero_of_differentialDeriv_eq_zero_of_constantCoeff ?_ ?_)
  · refine eq_zero_of_two_smul_eq_zero ?_
    rw [map_sub, differentialDeriv_kdvJetFlux_eq 0, kdvJetFlow_zero, kdvJetDensity_def]
    simp only [map_sub, Derivation.map_smul, pow_succ, pow_zero, one_mul, Derivation.leibniz,
      smul_eq_mul, differentialDeriv_X, smul_sub, smul_smul]
    norm_num
    simp only [smul_eq_C_mul, map_ofNat]
    ring
  · rw [map_sub, constantCoeff_kdvJetFlux, kdvJetDensity_def, map_sub, constantCoeff_smul,
      map_pow, map_pow, constantCoeff_X, constantCoeff_X]
    norm_num

/-- Explicit polynomial conserved flux
`J_3 = u_x u_{xxx} - (1/2) u_{xx}^2 - 3 u^2 u_{xx} + 6 u u_x^2 - (9/2) u^4`. -/
@[simp]
theorem kdvJetFlux_one :
    kdvJetFlux 1 =
      X ((), 1) * X ((), 3) - (1 / 2 : ℚ) • X ((), 2) ^ 2 - 3 * X ((), 0) ^ 2 * X ((), 2) +
        6 * X ((), 0) * X ((), 1) ^ 2 - (9 / 2 : ℚ) • X ((), 0) ^ 4 := by
  refine sub_eq_zero.mp (eq_zero_of_differentialDeriv_eq_zero_of_constantCoeff ?_ ?_)
  · refine eq_zero_of_two_smul_eq_zero ?_
    rw [map_sub, differentialDeriv_kdvJetFlux_eq 1, kdvJetFlow_one]
    simp only [map_sub, map_add, Derivation.map_smul, pow_succ, pow_zero, one_mul,
      Derivation.leibniz, Derivation.map_ofNat, mul_zero, zero_add, differentialDeriv_X,
      smul_eq_mul, smul_sub, smul_add, smul_smul]
    norm_num
    simp only [smul_eq_C_mul, map_ofNat]
    ring
  · rw [map_sub, constantCoeff_kdvJetFlux, zero_sub, neg_eq_zero]
    simp only [map_sub, map_add, constantCoeff_smul, map_mul, map_pow, map_ofNat, constantCoeff_X]
    norm_num

/-- Explicit polynomial conserved flux `J_5` satisfying `∂_{t_5} ρ = ∂_x J_5`. -/
@[simp]
theorem kdvJetFlux_two :
    kdvJetFlux 2 =
      -18 * X ((), 0) ^ 5 - 30 * X ((), 0) ^ 3 * X ((), 2) + 30 * X ((), 0) ^ 2 * X ((), 1) ^ 2 +
        14 * X ((), 1) ^ 2 * X ((), 2) - 8 * X ((), 0) * X ((), 2) ^ 2 +
        16 * X ((), 0) * X ((), 1) * X ((), 3) + (1 / 2 : ℚ) • X ((), 3) ^ 2 -
        3 * X ((), 0) ^ 2 * X ((), 4) - X ((), 2) * X ((), 4) + X ((), 1) * X ((), 5) := by
  refine sub_eq_zero.mp (eq_zero_of_differentialDeriv_eq_zero_of_constantCoeff ?_ ?_)
  · refine eq_zero_of_two_smul_eq_zero ?_
    rw [map_sub, differentialDeriv_kdvJetFlux_eq 2, kdvJetFlow_two]
    simp only [map_sub, map_add, map_neg, Derivation.map_smul, pow_succ, pow_zero, one_mul,
      Derivation.leibniz, Derivation.map_ofNat, mul_zero, zero_add, differentialDeriv_X,
      smul_eq_mul, smul_sub, smul_add, smul_smul]
    norm_num
    simp only [smul_eq_C_mul, map_ofNat]
    ring
  · rw [map_sub, constantCoeff_kdvJetFlux, zero_sub, neg_eq_zero]
    simp only [map_sub, map_add, map_neg, constantCoeff_smul, map_mul, map_pow, map_ofNat,
      constantCoeff_X]
    norm_num

/-- Universal differential evaluation sends `kdvJetPotential n` to `kdvPotential D u n`. -/
theorem differentialAeval_kdvJetPotential {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra ℚ A] (D : Derivation R A A) (u : A) (n : ℕ) :
    MvPolynomial.differentialAeval (toRatDerivation D) (fun _ : Unit ↦ u) (kdvJetPotential n) =
      kdvPotential D u n := by
  let Dq := toRatDerivation D
  let φ := MvPolynomial.differentialAeval Dq (fun _ : Unit ↦ u)
  rw [kdvJetPotential_def, mapAlgHom_kdvPotential φ (differentialAeval_differentialDeriv Dq _),
    differentialAeval_X, Function.iterate_zero_apply, kdvPotential_def, kdvPotential_def,
    kdvRoot_def, kdvRoot_def, residue_toRatDerivation_pow]

/-- Universal differential evaluation sends `kdvJetFlow n` to `kdvHierarchyFlow D u n`. -/
theorem differentialAeval_kdvJetFlow {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra ℚ A] (D : Derivation R A A) (u : A) (n : ℕ) :
    MvPolynomial.differentialAeval (toRatDerivation D) (fun _ : Unit ↦ u) (kdvJetFlow n) =
      kdvHierarchyFlow D u n := by
  rw [kdvJetFlow_def, kdvHierarchyFlow_def, differentialAeval_differentialDeriv,
    toRatDerivation_apply, ← kdvJetPotential_def, differentialAeval_kdvJetPotential,
    kdvHierarchyFlow_def]

end

end IntegrablePDE
