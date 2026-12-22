module

public import PaperLib.Combinatorics.SymmetricFunction.MultivariateMonic.Classical
public import TauCeti.RepresentationTheory.Symmetric.ClassSize
public import TauCeti.RepresentationTheory.Symmetric.Specht.Character

import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.JacobiTrudi

/-!
# Bottom-Shape Character and Dimension Formulas and Witnesses

This module evaluates the bottom-shape ($\nu = \emptyset$) Hermite and Laguerre transition
determinants and coefficients for any partition $\mu \vdash m$:
- `MvPolynomial.hermiteTransDet_bot_of_even`: for $|\mu| = 2k$,
  $D_{\mu, \emptyset}^{(H)}(r) = \chi^\mu(2^k) / k!$;
- `MvPolynomial.hermiteTransDet_bot_of_odd`: for odd $|\mu|$, $D_{\mu, \emptyset}^{(H)}(r) = 0$;
- `MvPolynomial.laguerreTransDet_bot`: for $\mu \vdash m$,
  $D_{\mu, \emptyset}^{(L)}(r) = \dim V_\mu / m!$.

It also establishes the non-vacuity and concrete specialization witnesses
`MvPolynomial.multivariateClassical_witness_two_one` and
`MvPolynomial.multivariateHermite_witness_ones_two`.

## Main declarations

- `Nat.Partition.replicateTwo`, `Nat.Partition.replicateTwo_parts`,
  `Nat.Partition.zPart_replicateTwo`
- `MvPolynomial.hermiteTransDet_bot_of_even`, `MvPolynomial.hermiteTransDet_bot_of_odd`,
  `MvPolynomial.hermitePsiCoeff_bot_of_even`, `MvPolynomial.hermitePsiCoeff_bot_of_odd`
- `MvPolynomial.laguerreTransDet_bot`, `MvPolynomial.laguerrePsiCoeff_bot`
- `MvPolynomial.multivariateClassical_witness_two_one`,
  `MvPolynomial.multivariateHermite_witness_ones_two`

## References

* Bhargavi Jonnadula, Jonathan P. Keating, Francesco Mezzadri, *On the moments of characteristic
  polynomials*, arXiv:2106.11743 (2021) (source licensed under CC BY 4.0).
-/

open Finset MvPolynomial TauCeti

public section

namespace Nat.Partition

/-- The partition $(2^k)$ of $2k$, consisting of $k$ parts equal to $2$. -/
def replicateTwo (k : ℕ) : (2 * k).Partition where
  parts := Multiset.replicate k 2
  parts_pos := fun h ↦ by simp only [Multiset.mem_replicate] at h; rw [h.2]; norm_num
  parts_sum := by simp [mul_comm]

@[simp]
theorem replicateTwo_parts (k : ℕ) :
    (replicateTwo k).parts = Multiset.replicate k 2 := (rfl)

/-- Cycle centralizer order $z_{(2^k)} = 2^k k!$. -/
theorem zPart_replicateTwo (k : ℕ) :
    zPart (replicateTwo k) = 2 ^ k * Nat.factorial k := by
  cases k with
  | zero => simp [zPart_def, replicateTwo]
  | succ m =>
    rw [zPart_def, replicateTwo_parts, Multiset.toFinset_replicate,
      ite_eq_right (Nat.succ_ne_zero m), prod_singleton, partMultiplicity_eq_count,
      replicateTwo_parts, Multiset.count_replicate_self]

end Nat.Partition

namespace MvPolynomial

section BottomShapeAndWitnesses

private noncomputable def evalSymE (v : ℕ → ℚ) : SymmetricFunction ℚ →ₐ[ℚ] ℚ :=
  (MvPolynomial.aeval fun r ↦ v (r + 1)).comp (SymmetricFunction.esymmAlgEquiv ℚ).symm.toAlgHom

private lemma evalSymE_stableEsymm (v : ℕ → ℚ) (m : ℕ) :
    evalSymE v (DirectSum.of _ m (stableEsymm ℚ m)) = if m = 0 then 1 else v m := by
  cases m with
  | zero =>
    rw [ite_eq_left rfl, stableEsymm_zero]
    change evalSymE v 1 = 1
    exact map_one _
  | succ r =>
    rw [ite_eq_right (Nat.succ_ne_zero r)]
    simp [evalSymE, SymmetricFunction.esymmAlgEquiv_symm_of_stableEsymm]

private lemma sum_range_stableHsymm_mul_esymm (m : ℕ) :
    ∑ r ∈ range (m + 1),
        DirectSum.of _ r (stableHsymm ℚ r) *
          ((-1 : SymmetricFunction ℚ) ^ (m - r) *
            DirectSum.of _ (m - r) (stableEsymm ℚ (m - r))) =
      if m = 0 then 1 else 0 := by
  refine SymmetricFunction.ext_specialization fun d ↦ ?_
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, SymmetricFunction.specialization_of,
    coe_stableSymmetricProj_stableHsymm, coe_stableSymmetricProj_stableEsymm]
  split_ifs with hm
  · subst hm; simp
  · rw [map_zero]
    simpa [hm] using sum_range_hsymm_mul_neg_one_pow_mul_esymm (σ := Fin d) ℚ m

private lemma mul_stableEsymm_eq_sum (k : ℕ) :
    (k : ℚ) • DirectSum.of _ k (stableEsymm ℚ k) =
      (-1 : ℚ) ^ (k + 1) •
        ∑ a ∈ (Finset.antidiagonal k).filter (fun a ↦ a.1 < k),
          ((-1 : ℚ) ^ a.1 • DirectSum.of _ a.1 (stableEsymm ℚ a.1)) *
            (if ha2 : a.2 ≠ 0 then
              DirectSum.of (fun n ↦ ↥(stableSymmetricSubmodule ℚ n)) a.2 (stablePsum ℚ ha2)
             else 0) := by
  refine SymmetricFunction.ext_specialization fun d ↦ ?_
  simp only [map_smul, map_sum, map_mul, SymmetricFunction.specialization_of,
    coe_stableSymmetricProj_stableEsymm]
  have hnewton := MvPolynomial.mul_esymm_eq_sum (Fin d) ℚ k
  have hrw : (∑ a ∈ (Finset.antidiagonal k).filter (fun a ↦ a.1 < k),
      ((-1 : ℚ) ^ a.1 • esymm (Fin d) ℚ a.1) *
        (SymmetricFunction.specialization ℚ d)
          (if ha2 : a.2 ≠ 0 then
            DirectSum.of (fun n ↦ ↥(stableSymmetricSubmodule ℚ n)) a.2 (stablePsum ℚ ha2)
           else 0)) =
      ∑ a ∈ (Finset.antidiagonal k).filter (fun a ↦ a.1 < k),
        (-1 : MvPolynomial (Fin d) ℚ) ^ a.1 * esymm (Fin d) ℚ a.1 * psum (Fin d) ℚ a.2 := by
    refine sum_congr rfl fun a ha ↦ ?_
    have ha' := Finset.mem_antidiagonal.mp (mem_filter.mp ha).1
    have ha1 := (mem_filter.mp ha).2
    have ha2 : a.2 ≠ 0 := by omega
    rw [dite_eq_left ha2, SymmetricFunction.specialization_of, coe_stableSymmetricProj_stablePsum,
      Algebra.smul_def, MvPolynomial.algebraMap_eq, map_pow, map_neg, map_one]
  rw [hrw]
  rw [show (k : ℚ) • esymm (Fin d) ℚ k = (k : MvPolynomial (Fin d) ℚ) * esymm (Fin d) ℚ k by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]; simp,
    show (-1 : ℚ) ^ (k + 1) • _ = (-1 : MvPolynomial (Fin d) ℚ) ^ (k + 1) * _ by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_pow, map_neg, map_one]]
  exact hnewton

private lemma schur_eq_det_stableHsymm {m : ℕ} (μ : m.Partition) {r : ℕ}
    (hr : (YoungDiagram.ofPartition μ).colLen 0 ≤ r) :
    DirectSum.of _ m (stableSchur ℚ μ) =
      (Matrix.of fun j k : Fin r ↦
        if 0 ≤ ((YoungDiagram.ofPartition μ).rowLen j : ℤ) - j + k then
          DirectSum.of (fun n ↦ ↥(stableSymmetricSubmodule ℚ n))
            (((YoungDiagram.ofPartition μ).rowLen j : ℤ) - j + k).toNat
            (stableHsymm ℚ (((YoungDiagram.ofPartition μ).rowLen j : ℤ) - j + k).toNat)
        else 0).det := by
  refine SymmetricFunction.ext_specialization fun d ↦ ?_
  rw [SymmetricFunction.specialization_of, coe_stableSymmetricProj_stableSchur,
    schurPoly_eq_det_hsymmInt μ ((YoungDiagram.colLen_zero_ofPartition μ).symm.trans_le hr),
    AlgHom.map_det]
  congr 1; ext j k; simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  split_ifs with h
  · rw [SymmetricFunction.specialization_of, coe_stableSymmetricProj_stableHsymm,
      ← hsymmInt_natCast, Int.toNat_of_nonneg h]
  · rw [map_zero, hsymmInt_of_neg (not_le.mp h)]

private lemma factorial_smul_stableSchur_eq_sum_perm {m : ℕ} (μ : m.Partition) :
    (Nat.factorial m : ℚ) • DirectSum.of _ m (stableSchur ℚ μ) =
      ∑ π : Equiv.Perm (Fin m), (spechtChar μ π : ℚ) •
        (π.partition.parts.map fun c ↦
          if hc : c ≠ 0 then DirectSum.of _ c (stablePsum ℚ hc) else 1).prod := by
  refine SymmetricFunction.ext_specialization fun d ↦ ?_
  simp only [map_smul, map_sum, SymmetricFunction.specialization_of,
    coe_stableSymmetricProj_stableSchur]
  have hfc := sum_spechtChar_smul_psumPart (σ := Fin d) (R := ℚ) μ
  have hrw : (∑ π : Equiv.Perm (Fin m), (spechtChar μ π : ℚ) •
      (SymmetricFunction.specialization ℚ d)
        (π.partition.parts.map fun c ↦
          if hc : c ≠ 0 then DirectSum.of _ c (stablePsum ℚ hc) else 1).prod) =
      ∑ π : Equiv.Perm (Fin m), spechtChar μ π • psumPart (Fin d) ℚ π.partition := by
    refine sum_congr rfl fun π _ ↦ ?_
    rw [zsmul_eq_mul, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_intCast]; congr 1
    rw [psumPart, map_multiset_prod, Multiset.map_map]
    congr 1; refine Multiset.map_congr rfl fun c hc ↦ ?_
    have hc0 : c ≠ 0 := (π.partition.parts_pos hc).ne'
    simp [hc0, SymmetricFunction.specialization_of, coe_stableSymmetricProj_stablePsum]
  rw [hrw]
  simpa [← Nat.cast_smul_eq_nsmul ℚ] using hfc.symm

private lemma evalSymE_hermite_hsymm (m : ℕ) :
    evalSymE (fun r ↦ if Even r then (-1 : ℚ) ^ (r / 2) / (Nat.factorial (r / 2) : ℚ) else 0)
        (DirectSum.of _ m (stableHsymm ℚ m)) =
      if Even m then ((Nat.factorial (m / 2) : ℚ))⁻¹ else 0 := by
  let v : ℕ → ℚ := fun r ↦ if Even r then (-1 : ℚ) ^ (r / 2) / (Nat.factorial (r / 2) : ℚ) else 0
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      rw [stableHsymm_zero]; change evalSymE v 1 = _
      simp [map_one]
    | succ k =>
      have hconv := congrArg (evalSymE v) (sum_range_stableHsymm_mul_esymm (k + 1))
      have hlast : ((-1 : SymmetricFunction ℚ) ^ (k + 1 - (k + 1)) *
          DirectSum.of (fun i ↦ ↥(stableSymmetricSubmodule ℚ i)) (k + 1 - (k + 1))
            (stableEsymm ℚ (k + 1 - (k + 1)))) = 1 :=
        SymmetricFunction.ext_specialization fun d ↦ by simp
      rw [ite_eq_right (Nat.succ_ne_zero k), map_zero, map_sum, sum_range_succ, map_mul, hlast,
        map_one, mul_one] at hconv
      simp only [map_mul, map_pow, map_neg, map_one] at hconv
      have hpref : (∑ x ∈ range (k + 1),
          evalSymE v (DirectSum.of _ x (stableHsymm ℚ x)) *
            ((-1 : ℚ) ^ (k + 1 - x) *
              evalSymE v (DirectSum.of _ (k + 1 - x) (stableEsymm ℚ (k + 1 - x))))) =
          ∑ x ∈ range (k + 1),
            (if Even x then ((Nat.factorial (x / 2) : ℚ))⁻¹ else 0) *
              ((-1 : ℚ) ^ (k + 1 - x) *
                (if Even (k + 1 - x) then
                  (-1 : ℚ) ^ ((k + 1 - x) / 2) / (Nat.factorial ((k + 1 - x) / 2) : ℚ)
                 else 0)) := by
        refine sum_congr rfl fun x hx ↦ ?_
        have hxk := mem_range.mp hx
        have hne0 : k + 1 - x ≠ 0 := by omega
        rw [ih x hxk, evalSymE_stableEsymm v (k + 1 - x), ite_eq_right hne0]
      rw [hpref] at hconv
      by_cases hev : Even (k + 1)
      · obtain ⟨d, hd⟩ := hev
        have hd_pos : 0 < d := by omega
        have hsum_bin :
            (∑ x ∈ range (k + 1),
              (if Even x then ((Nat.factorial (x / 2) : ℚ))⁻¹ else 0) *
                ((-1 : ℚ) ^ (k + 1 - x) *
                  (if Even (k + 1 - x) then
                    (-1 : ℚ) ^ ((k + 1 - x) / 2) / (Nat.factorial ((k + 1 - x) / 2) : ℚ)
                   else 0))) =
              -((Nat.factorial d : ℚ))⁻¹ := by
          have hadd : (∑ x ∈ range (k + 2),
              (if Even x then ((Nat.factorial (x / 2) : ℚ))⁻¹ else 0) *
                ((-1 : ℚ) ^ (k + 1 - x) *
                  (if Even (k + 1 - x) then
                    (-1 : ℚ) ^ ((k + 1 - x) / 2) / (Nat.factorial ((k + 1 - x) / 2) : ℚ)
                   else 0))) = 0 := by
            rw [← sum_filter_of_ne (p := fun x ↦ Even x) fun x _ hne ↦ by
              by_contra hnot; apply hne; simp [ite_eq_right hnot]]
            have hbij :
                (∑ x ∈ (range (k + 2)).filter Even,
                  (if Even x then ((Nat.factorial (x / 2) : ℚ))⁻¹ else 0) *
                    ((-1 : ℚ) ^ (k + 1 - x) *
                      (if Even (k + 1 - x) then
                        (-1 : ℚ) ^ ((k + 1 - x) / 2) / (Nat.factorial ((k + 1 - x) / 2) : ℚ)
                       else 0))) =
                  (Nat.factorial d : ℚ)⁻¹ *
                    ∑ a ∈ range (d + 1), (1 : ℚ) ^ a * (-1 : ℚ) ^ (d - a) * (d.choose a : ℚ) := by
              rw [Finset.mul_sum]
              refine sum_bij (fun x _ ↦ x / 2) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ h ↦ ?_)
                (fun a ha ↦ ?_) (fun x hx ↦ ?_)
              · simp only [mem_filter, mem_range] at hx ⊢; omega
              · simp only [mem_filter, mem_range] at hx₁ hx₂
                obtain ⟨a₁, _⟩ := hx₁.2; obtain ⟨a₂, _⟩ := hx₂.2; omega
              · have ha' := mem_range.mp ha
                exact ⟨2 * a, mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨a, by omega⟩⟩, by omega⟩
              · simp only [mem_filter, mem_range] at hx; obtain ⟨a, ha⟩ := hx.2
                have hx_ev : Even x := ⟨a, ha⟩
                have hkx_ev : Even (k + 1 - x) := ⟨d - a, by omega⟩
                have ha_eq : x / 2 = a := by omega
                have hka_eq : (k + 1 - x) / 2 = d - a := by omega
                have hsign : (-1 : ℚ) ^ (k + 1 - x) = 1 := by
                  rw [show k + 1 - x = 2 * (d - a) by omega, pow_mul]; norm_num
                have hbc : (Nat.factorial d : ℚ) =
                    (d.choose a : ℚ) * (Nat.factorial a : ℚ) * (Nat.factorial (d - a) : ℚ) := by
                  exact_mod_cast (Nat.choose_mul_factorial_mul_factorial (show a ≤ d by omega)).symm
                have hch_ne : (d.choose a : ℚ) ≠ 0 :=
                  Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
                rw [ite_eq_left hx_ev, ite_eq_left hkx_ev, ha_eq, hka_eq, hsign, hbc]
                field_simp [hch_ne, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]; simp
            have hbin := add_pow (1 : ℚ) (-1 : ℚ) d
            simp only [add_neg_cancel, zero_pow hd_pos.ne'] at hbin
            rw [hbij, ← hbin, mul_zero]
          rw [sum_range_succ] at hadd
          have hev_k1 : Even (k + 1) := ⟨d, hd⟩
          have hlast_term :
              (if Even (k + 1) then ((Nat.factorial ((k + 1) / 2) : ℚ))⁻¹ else 0) *
                ((-1 : ℚ) ^ (k + 1 - (k + 1)) *
                  (if Even (k + 1 - (k + 1)) then
                    (-1 : ℚ) ^ ((k + 1 - (k + 1)) / 2) /
                      (Nat.factorial ((k + 1 - (k + 1)) / 2) : ℚ)
                   else 0)) = ((Nat.factorial d : ℚ))⁻¹ := by
            simp [hev_k1, show (k + 1) / 2 = d by omega]
          rw [hlast_term] at hadd
          linarith
        rw [hsum_bin] at hconv
        rw [ite_eq_left ⟨d, hd⟩, show (k + 1) / 2 = d by omega]; linarith
      · have hzero : (∑ x ∈ range (k + 1),
            (if Even x then ((Nat.factorial (x / 2) : ℚ))⁻¹ else 0) *
              ((-1 : ℚ) ^ (k + 1 - x) *
                (if Even (k + 1 - x) then
                  (-1 : ℚ) ^ ((k + 1 - x) / 2) / (Nat.factorial ((k + 1 - x) / 2) : ℚ)
                 else 0))) = 0 := by
          refine sum_eq_zero fun x hx ↦ ?_
          by_cases hx_ev : Even x <;> by_cases hkx_ev : Even (k + 1 - x)
          · exfalso; apply hev; obtain ⟨a, _⟩ := hx_ev; obtain ⟨b, _⟩ := hkx_ev
            have := mem_range.mp hx; exact ⟨a + b, by omega⟩
          · simp [ite_eq_right hkx_ev]
          · simp [ite_eq_right hx_ev]
          · simp [ite_eq_right hx_ev]
        rw [hzero, zero_add] at hconv; rw [ite_eq_right hev, hconv]

private lemma evalSymE_hermite_psum {m : ℕ} (hm : m ≠ 0) :
    evalSymE (fun r ↦ if Even r then (-1 : ℚ) ^ (r / 2) / (Nat.factorial (r / 2) : ℚ) else 0)
        (DirectSum.of _ m (stablePsum ℚ hm)) =
      if m = 2 then 2 else 0 := by
  let v : ℕ → ℚ := fun r ↦ if Even r then (-1 : ℚ) ^ (r / 2) / (Nat.factorial (r / 2) : ℚ) else 0
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hmul := congrArg (evalSymE v) (mul_stableEsymm_eq_sum m)
    simp only [map_smul, map_sum, map_mul, smul_eq_mul] at hmul
    rw [evalSymE_stableEsymm v m, ite_eq_right hm] at hmul
    rcases eq_or_ne m 1 with rfl | hm1
    · have hflt : (Finset.antidiagonal 1).filter (fun a ↦ a.1 < 1) = {(0, 1)} := by decide
      rw [hflt, sum_singleton] at hmul
      dsimp only at hmul
      rw [evalSymE_stableEsymm v 0, ite_eq_left rfl, dite_eq_left one_ne_zero] at hmul
      norm_num [v] at hmul; exact hmul.symm
    · rcases eq_or_ne m 2 with rfl | hm2
      · have hflt : (Finset.antidiagonal 2).filter (fun a ↦ a.1 < 2) = {(0, 2), (1, 1)} := by decide
        rw [hflt, sum_pair (by decide)] at hmul
        have h1 : evalSymE v (DirectSum.of _ 1 (stablePsum ℚ one_ne_zero)) = 0 := by
          simpa using ih 1 (by omega) one_ne_zero
        dsimp only at hmul
        rw [evalSymE_stableEsymm v 0, evalSymE_stableEsymm v 1, ite_eq_left rfl,
          ite_eq_right one_ne_zero, dite_eq_left (by norm_num : (2 : ℕ) ≠ 0),
          dite_eq_left one_ne_zero, h1] at hmul
        norm_num [v] at hmul ⊢; linarith
      · have hm3 : 3 ≤ m := by omega
        rw [ite_eq_right hm2]
        have hsum_split :
            (∑ a ∈ (Finset.antidiagonal m).filter (fun a ↦ a.1 < m),
              ((-1 : ℚ) ^ a.1 * evalSymE v (DirectSum.of _ a.1 (stableEsymm ℚ a.1))) *
                evalSymE v (if ha2 : a.2 ≠ 0 then
                  DirectSum.of (fun n ↦ ↥(stableSymmetricSubmodule ℚ n)) a.2 (stablePsum ℚ ha2)
                 else 0)) =
              evalSymE v (DirectSum.of _ m (stablePsum ℚ hm)) +
                (-1 : ℚ) ^ (m - 2) * v (m - 2) * 2 := by
          have hmem0 : (0, m) ∈ (Finset.antidiagonal m).filter (fun a ↦ a.1 < m) := by
            simp [mem_filter, Finset.mem_antidiagonal, show 0 < m by omega]
          have hmem2 : (m - 2, 2) ∈ (Finset.antidiagonal m).filter (fun a ↦ a.1 < m) := by
            simp [mem_filter, Finset.mem_antidiagonal]; omega
          have hne20 : (m - 2, 2) ≠ (0, m) := by
            intro h; have := congrArg Prod.fst h; simp at this; omega
          rw [← Finset.add_sum_erase _ _ hmem0,
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne20, hmem2⟩)]
          have hother : (∑ x ∈ (((Finset.antidiagonal m).filter
                (fun a ↦ a.1 < m)).erase (0, m)).erase (m - 2, 2),
              ((-1 : ℚ) ^ x.1 * evalSymE v (DirectSum.of _ x.1 (stableEsymm ℚ x.1))) *
                evalSymE v (if hx2 : x.2 ≠ 0 then
                  DirectSum.of (fun n ↦ ↥(stableSymmetricSubmodule ℚ n)) x.2 (stablePsum ℚ hx2)
                 else 0)) = 0 := by
            refine sum_eq_zero fun x hx ↦ ?_
            simp only [Finset.mem_erase, mem_filter, Finset.mem_antidiagonal] at hx
            have hx2 : x.2 ≠ 0 := by omega
            have hx2_lt : x.2 < m := by
              have : x.1 ≠ 0 := by intro h; apply hx.2.1; ext <;> omega
              omega
            have hx2_ne2 : x.2 ≠ 2 := by intro h; apply hx.1; ext <;> omega
            rw [dite_eq_left hx2, ih x.2 hx2_lt hx2, ite_eq_right hx2_ne2, mul_zero]
          rw [hother, add_zero, dite_eq_left hm, dite_eq_left (by norm_num : (2 : ℕ) ≠ 0),
            ih 2 (by omega) (by norm_num), ite_eq_left rfl, evalSymE_stableEsymm v 0,
            ite_eq_left rfl, evalSymE_stableEsymm v (m - 2), ite_eq_right (by omega)]
          norm_num
        rw [hsum_split] at hmul
        by_cases hev : Even m
        · obtain ⟨k, hk⟩ := hev
          have hk2 : 2 ≤ k := by omega
          have hev2 : Even (m - 2) := ⟨k - 1, by omega⟩
          have hv1 : v m = (-1 : ℚ) ^ k / (Nat.factorial k : ℚ) := by
            simp [v, show Even m from ⟨k, hk⟩, show m / 2 = k by omega]
          have hv2 : v (m - 2) = (-1 : ℚ) ^ (k - 1) / (Nat.factorial (k - 1) : ℚ) := by
            simp [v, hev2, show (m - 2) / 2 = k - 1 by omega]
          rw [hv1, hv2] at hmul
          have hsign1 : (-1 : ℚ) ^ (m + 1) = -1 := by rw [hk, ← two_mul, pow_add, pow_mul]; norm_num
          have hsign2 : (-1 : ℚ) ^ (m - 2) = 1 := by
            rw [show m - 2 = 2 * (k - 1) by omega, pow_mul]; norm_num
          obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          have hpow_neg1 : (-1 : ℚ) ^ (k' + 1 - 1) = -((-1 : ℚ) ^ (k' + 1)) := by
            simp [pow_succ]
          rw [hsign1, hsign2, one_mul, hpow_neg1] at hmul
          have hfac : (m : ℚ) * ((-1 : ℚ) ^ (k' + 1) / (Nat.factorial (k' + 1) : ℚ)) =
              2 * ((-1 : ℚ) ^ (k' + 1) / (Nat.factorial (k' + 1 - 1) : ℚ)) := by
            rw [hk, ← two_mul, Nat.add_sub_cancel, Nat.factorial_succ]
            push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
          rw [hfac, neg_div] at hmul; linarith [hmul]
        · have hv1 : v m = 0 := by simp [v, ite_eq_right hev]
          have hodd2 : ¬ Even (m - 2) := fun ⟨a, ha⟩ ↦ hev ⟨a + 1, by omega⟩
          have hv2 : v (m - 2) = 0 := by simp [v, ite_eq_right hodd2]
          rw [hv1, hv2] at hmul
          have hsign1 : (-1 : ℚ) ^ (m + 1) = 1 := by
            obtain ⟨a, ha⟩ := Nat.not_even_iff_odd.mp hev
            rw [ha, show 2 * a + 1 + 1 = 2 * (a + 1) by omega, pow_mul]; norm_num
          rw [hsign1] at hmul; linarith

private lemma evalSymE_laguerre_hsymm (m : ℕ) :
    evalSymE (fun r ↦ (Nat.factorial r : ℚ)⁻¹) (DirectSum.of _ m (stableHsymm ℚ m)) =
      (Nat.factorial m : ℚ)⁻¹ := by
  let v : ℕ → ℚ := fun r ↦ (Nat.factorial r : ℚ)⁻¹
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      rw [stableHsymm_zero]; change evalSymE v 1 = _; simp [map_one]
    | succ k =>
      have hconv := congrArg (evalSymE v) (sum_range_stableHsymm_mul_esymm (k + 1))
      have hlast : ((-1 : SymmetricFunction ℚ) ^ (k + 1 - (k + 1)) *
          DirectSum.of (fun i ↦ ↥(stableSymmetricSubmodule ℚ i)) (k + 1 - (k + 1))
            (stableEsymm ℚ (k + 1 - (k + 1)))) = 1 :=
        SymmetricFunction.ext_specialization fun d ↦ by simp
      rw [ite_eq_right (Nat.succ_ne_zero k), map_zero, map_sum, sum_range_succ, map_mul, hlast,
        map_one, mul_one] at hconv
      simp only [map_mul, map_pow, map_neg, map_one] at hconv
      have hpref : (∑ x ∈ range (k + 1),
          evalSymE v (DirectSum.of _ x (stableHsymm ℚ x)) *
            ((-1 : ℚ) ^ (k + 1 - x) *
              evalSymE v (DirectSum.of _ (k + 1 - x) (stableEsymm ℚ (k + 1 - x))))) =
          ∑ x ∈ range (k + 1),
            (Nat.factorial x : ℚ)⁻¹ *
              ((-1 : ℚ) ^ (k + 1 - x) * (Nat.factorial (k + 1 - x) : ℚ)⁻¹) := by
        refine sum_congr rfl fun x hx ↦ ?_
        have hxk := mem_range.mp hx
        have hne0 : k + 1 - x ≠ 0 := by omega
        rw [ih x hxk, evalSymE_stableEsymm v (k + 1 - x), ite_eq_right hne0]
      rw [hpref] at hconv
      have hadd : (∑ x ∈ range (k + 2),
          (Nat.factorial x : ℚ)⁻¹ *
            ((-1 : ℚ) ^ (k + 1 - x) * (Nat.factorial (k + 1 - x) : ℚ)⁻¹)) = 0 := by
        have hbij : (∑ x ∈ range (k + 2),
            (Nat.factorial x : ℚ)⁻¹ *
              ((-1 : ℚ) ^ (k + 1 - x) * (Nat.factorial (k + 1 - x) : ℚ)⁻¹)) =
            (Nat.factorial (k + 1) : ℚ)⁻¹ *
              ∑ x ∈ range (k + 2),
                (1 : ℚ) ^ x * (-1 : ℚ) ^ (k + 1 - x) * ((k + 1).choose x : ℚ) := by
          rw [Finset.mul_sum]; refine sum_congr rfl fun x hx ↦ ?_
          have hxk := Nat.lt_succ_iff.mp (mem_range.mp hx)
          have hbc : (Nat.factorial (k + 1) : ℚ) =
              ((k + 1).choose x : ℚ) * (Nat.factorial x : ℚ) * (Nat.factorial (k + 1 - x) : ℚ) := by
            exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hxk).symm
          have hch_ne : ((k + 1).choose x : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.choose_pos hxk).ne'
          rw [hbc]; field_simp [hch_ne, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]; simp
        have hbin := add_pow (1 : ℚ) (-1 : ℚ) (k + 1)
        simp only [add_neg_cancel, zero_pow (Nat.succ_ne_zero k)] at hbin
        rw [hbij, ← hbin, mul_zero]
      rw [sum_range_succ] at hadd
      simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one,
        mul_one] at hadd
      linarith

private lemma evalSymE_laguerre_psum {m : ℕ} (hm : m ≠ 0) :
    evalSymE (fun r ↦ (Nat.factorial r : ℚ)⁻¹) (DirectSum.of _ m (stablePsum ℚ hm)) =
      if m = 1 then 1 else 0 := by
  let v : ℕ → ℚ := fun r ↦ (Nat.factorial r : ℚ)⁻¹
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hmul := congrArg (evalSymE v) (mul_stableEsymm_eq_sum m)
    simp only [map_smul, map_sum, map_mul, smul_eq_mul] at hmul
    rw [evalSymE_stableEsymm v m, ite_eq_right hm] at hmul
    rcases eq_or_ne m 1 with rfl | hm1
    · have hflt : (Finset.antidiagonal 1).filter (fun a ↦ a.1 < 1) = {(0, 1)} := by decide
      rw [hflt, sum_singleton] at hmul
      dsimp only at hmul
      rw [evalSymE_stableEsymm v 0, ite_eq_left rfl, dite_eq_left one_ne_zero] at hmul
      norm_num [v] at hmul; rw [ite_eq_left rfl]; exact hmul.symm
    · have hm2 : 2 ≤ m := by omega
      rw [ite_eq_right hm1]
      have hsum_split :
          (∑ a ∈ (Finset.antidiagonal m).filter (fun a ↦ a.1 < m),
            ((-1 : ℚ) ^ a.1 * evalSymE v (DirectSum.of _ a.1 (stableEsymm ℚ a.1))) *
              evalSymE v (if ha2 : a.2 ≠ 0 then
                DirectSum.of (fun n ↦ ↥(stableSymmetricSubmodule ℚ n)) a.2 (stablePsum ℚ ha2)
               else 0)) =
            evalSymE v (DirectSum.of _ m (stablePsum ℚ hm)) +
              (-1 : ℚ) ^ (m - 1) * (Nat.factorial (m - 1) : ℚ)⁻¹ := by
        have hmem0 : (0, m) ∈ (Finset.antidiagonal m).filter (fun a ↦ a.1 < m) := by
          simp [mem_filter, Finset.mem_antidiagonal, show 0 < m by omega]
        have hmem1 : (m - 1, 1) ∈ (Finset.antidiagonal m).filter (fun a ↦ a.1 < m) := by
          simp [mem_filter, Finset.mem_antidiagonal]; omega
        have hne10 : (m - 1, 1) ≠ (0, m) := by
          intro h; have := congrArg Prod.fst h; simp at this; omega
        rw [← Finset.add_sum_erase _ _ hmem0,
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne10, hmem1⟩)]
        have hother : (∑ x ∈ (((Finset.antidiagonal m).filter
              (fun a ↦ a.1 < m)).erase (0, m)).erase (m - 1, 1),
            ((-1 : ℚ) ^ x.1 * evalSymE v (DirectSum.of _ x.1 (stableEsymm ℚ x.1))) *
              evalSymE v (if hx2 : x.2 ≠ 0 then
                DirectSum.of (fun n ↦ ↥(stableSymmetricSubmodule ℚ n)) x.2 (stablePsum ℚ hx2)
               else 0)) = 0 := by
          refine sum_eq_zero fun x hx ↦ ?_
          simp only [Finset.mem_erase, mem_filter, Finset.mem_antidiagonal] at hx
          have hx2 : x.2 ≠ 0 := by omega
          have hx2_lt : x.2 < m := by
            have : x.1 ≠ 0 := by intro h; apply hx.2.1; ext <;> omega
            omega
          have hx2_ne1 : x.2 ≠ 1 := by intro h; apply hx.1; ext <;> omega
          rw [dite_eq_left hx2, ih x.2 hx2_lt hx2, ite_eq_right hx2_ne1, mul_zero]
        rw [hother, add_zero, dite_eq_left hm, dite_eq_left one_ne_zero,
          ih 1 (by omega) one_ne_zero, ite_eq_left rfl, evalSymE_stableEsymm v 0, ite_eq_left rfl,
          evalSymE_stableEsymm v (m - 1), ite_eq_right (by omega)]
        norm_num [v]
      rw [hsum_split] at hmul
      have hsign : (-1 : ℚ) ^ (m + 1) * (-1 : ℚ) ^ (m - 1) = 1 := by
        rw [← pow_add, show m + 1 + (m - 1) = 2 * m by omega, pow_mul]; norm_num
      have hfac : (m : ℚ) * (Nat.factorial m : ℚ)⁻¹ = (Nat.factorial (m - 1) : ℚ)⁻¹ := by
        rw [← Nat.mul_factorial_pred hm]; push_cast
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _), Nat.cast_ne_zero.mpr hm]
      have h1 : (-1 : ℚ) ^ (m + 1) * (evalSymE v (DirectSum.of _ m (stablePsum ℚ hm)) +
          (-1 : ℚ) ^ (m - 1) * (Nat.factorial (m - 1) : ℚ)⁻¹) =
          (-1 : ℚ) ^ (m + 1) * evalSymE v (DirectSum.of _ m (stablePsum ℚ hm)) +
            (Nat.factorial (m - 1) : ℚ)⁻¹ := by
        rw [mul_add, ← mul_assoc, hsign, one_mul]
      rw [h1] at hmul
      have h2 : (-1 : ℚ) ^ (m + 1) * evalSymE v (DirectSum.of _ m (stablePsum ℚ hm)) = 0 := by
        linarith [hmul, hfac]
      exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ (by norm_num))

/-- **Hermite bottom-shape transition determinant**: for `|\lambda| = 2k` (`r ≥ λ'_0`),
`hermiteTransDet (ofPartition λ) ⊥ r = χ^λ(2^k) / k!`. -/
theorem hermiteTransDet_bot_of_even {k : ℕ} (μ : (2 * k).Partition) {r : ℕ}
    (hr : (YoungDiagram.ofPartition μ).colLen 0 ≤ r) :
    hermiteTransDet (YoungDiagram.ofPartition μ) ⊥ r =
      (spechtCharValue μ (Nat.Partition.replicateTwo k) : ℚ) / (Nat.factorial k : ℚ) := by
  let v : ℕ → ℚ := fun m ↦ if Even m then (-1 : ℚ) ^ (m / 2) / (Nat.factorial (m / 2) : ℚ) else 0
  have hL : evalSymE v (DirectSum.of _ (2 * k) (stableSchur ℚ μ)) =
      hermiteTransDet (YoungDiagram.ofPartition μ) ⊥ r := by
    rw [schur_eq_det_stableHsymm μ hr, (evalSymE v).map_det, hermiteTransDet_def]
    congr 1; ext j k'
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, YoungDiagram.rowLen_bot,
      Nat.cast_zero, sub_zero]
    by_cases h1 : 0 ≤ ((YoungDiagram.ofPartition μ).rowLen j : ℤ) - j + k'
    · rw [ite_eq_left h1, evalSymE_hermite_hsymm]
      by_cases hev : Even (((YoungDiagram.ofPartition μ).rowLen j : ℤ) - j + k').toNat
      · rw [ite_eq_left hev, ite_eq_left ⟨by omega, hev⟩]
      · rw [ite_eq_right hev, ite_eq_right (not_and.mpr fun _ h2 ↦ hev h2)]
    · rw [ite_eq_right h1, map_zero, ite_eq_right (fun h ↦ h1 (by omega))]
  have hR := congrArg (evalSymE v) (factorial_smul_stableSchur_eq_sum_perm μ)
  rw [map_smul, map_sum, hL] at hR
  have hsum :
      (∑ π : Equiv.Perm (Fin (2 * k)), (evalSymE v) ((spechtChar μ π : ℚ) •
          (π.partition.parts.map fun c ↦
            if hc : c ≠ 0 then
              DirectSum.of (fun n ↦ ↥(stableSymmetricSubmodule ℚ n)) c (stablePsum ℚ hc)
            else 1).prod)) =
        ((Nat.factorial (2 * k) / zPart (Nat.Partition.replicateTwo k) : ℕ) : ℚ) *
          (spechtCharValue μ (Nat.Partition.replicateTwo k) : ℚ) * (2 : ℚ) ^ k := by
    have hterm (π : Equiv.Perm (Fin (2 * k))) :
        (evalSymE v) ((spechtChar μ π : ℚ) •
          (π.partition.parts.map fun c ↦
            if hc : c ≠ 0 then
              DirectSum.of (fun n ↦ ↥(stableSymmetricSubmodule ℚ n)) c (stablePsum ℚ hc)
            else 1).prod) =
          if π.partition.parts = (Nat.Partition.replicateTwo k).parts then
            (spechtCharValue μ (Nat.Partition.replicateTwo k) : ℚ) * (2 : ℚ) ^ k
          else 0 := by
      rw [map_smul, map_multiset_prod, smul_eq_mul]
      by_cases hpart : π.partition.parts = (Nat.Partition.replicateTwo k).parts
      · rw [ite_eq_left hpart]
        have hχ : spechtChar μ π = spechtCharValue μ (Nat.Partition.replicateTwo k) := by
          have hmk : ConjClasses.mk π = partitionEquivConjClasses (2 * k)
              (Nat.Partition.replicateTwo k) := by
            rw [← (partitionEquivConjClasses (2 * k)).apply_symm_apply (ConjClasses.mk π)]
            congr 1; ext; rw [parts_partitionEquivConjClasses_symm_mk, hpart]
          exact (spechtCharValue_eq_spechtChar μ _ hmk).symm
        rw [hχ]; congr 1
        have hprod : Multiset.map (⇑(evalSymE v)) (Multiset.map (fun c ↦
            if hc : c ≠ 0 then
              DirectSum.of (fun n ↦ ↥(stableSymmetricSubmodule ℚ n)) c (stablePsum ℚ hc)
            else 1) π.partition.parts) = Multiset.replicate k (2 : ℚ) := by
          rw [hpart, Nat.Partition.replicateTwo_parts, Multiset.map_replicate,
            Multiset.map_replicate, dite_eq_left (by norm_num : (2 : ℕ) ≠ 0),
            evalSymE_hermite_psum (by norm_num)]
          simp
        rw [hprod, Multiset.prod_replicate]
      · rw [ite_eq_right hpart]
        have hex : ∃ c ∈ π.partition.parts, c ≠ 2 := by
          by_contra hall; push Not at hall; apply hpart
          rw [Nat.Partition.replicateTwo_parts]
          have hsum := π.partition.parts_sum
          have heq := Multiset.eq_replicate_card.mpr hall
          have hcard_fin : Fintype.card (Fin (2 * k)) = 2 * k := Fintype.card_fin (2 * k)
          have hsum_rep : π.partition.parts.sum = π.partition.parts.card * 2 := by
            have := congrArg Multiset.sum heq
            simpa [Multiset.sum_replicate, smul_eq_mul] using this
          have hcard : π.partition.parts.card = k := by linarith [hsum, hsum_rep, hcard_fin]
          rwa [hcard] at heq
        obtain ⟨c, hc_mem, hc2⟩ := hex
        have hc0 : c ≠ 0 := (π.partition.parts_pos hc_mem).ne'
        have hzero_mem : (0 : ℚ) ∈ Multiset.map (⇑(evalSymE v)) (Multiset.map (fun x ↦
            if hx : x ≠ 0 then
              DirectSum.of (fun n ↦ ↥(stableSymmetricSubmodule ℚ n)) x (stablePsum ℚ hx)
            else 1) π.partition.parts) := by
          refine Multiset.mem_map.mpr ⟨_, Multiset.mem_map.mpr ⟨c, hc_mem, rfl⟩, ?_⟩
          rw [dite_eq_left hc0, evalSymE_hermite_psum hc0, ite_eq_right hc2]
        rw [Multiset.prod_eq_zero hzero_mem, mul_zero]
    simp_rw [hterm]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hcard : ((univ : Finset (Equiv.Perm (Fin (2 * k)))).filter
        (fun π ↦ π.partition.parts = (Nat.Partition.replicateTwo k).parts)).card =
        Nat.factorial (2 * k) / zPart (Nat.Partition.replicateTwo k) := by
      rw [← card_partition_parts_div_zPart_fin (2 * k) (Nat.Partition.replicateTwo k),
        Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hcard, mul_assoc]
  rw [hsum, smul_eq_mul, Nat.Partition.zPart_replicateTwo] at hR
  have hfac_ne : (Nat.factorial (2 * k) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfk_ne : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2k_ne : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
  have hdvd : (2 ^ k * Nat.factorial k) ∣ Nat.factorial (2 * k) := by
    rw [← Nat.Partition.zPart_replicateTwo k]; exact zPart_dvd_factorial _
  have hdiv : ((Nat.factorial (2 * k) / (2 ^ k * Nat.factorial k) : ℕ) : ℚ) =
      (Nat.factorial (2 * k) : ℚ) / ((2 : ℚ) ^ k * (Nat.factorial k : ℚ)) := by
    rw [Nat.cast_div hdvd (by positivity)]; push_cast; rfl
  rw [hdiv] at hR
  field_simp [hfac_ne, hfk_ne, h2k_ne] at hR
  exact eq_div_of_mul_eq hfk_ne hR

/-- For odd `μ.card`, `hermiteTransDet μ ⊥ r = 0` for all `r ≥ μ.colLen 0`. -/
theorem hermiteTransDet_bot_of_odd {μ : YoungDiagram} {r : ℕ} (hμ : μ.colLen 0 ≤ r)
    (hodd : Odd μ.card) : hermiteTransDet μ ⊥ r = 0 := by
  have hbot_card : (⊥ : YoungDiagram).card = 0 := by simp [YoungDiagram.card]
  exact hermiteTransDet_eq_zero_of_odd_sub bot_le hμ (by simpa [hbot_card] using hodd)

/-- Hermite bottom-shape Schur-to-Hermite coefficient for `|\lambda| = 2k`. -/
theorem hermitePsiCoeff_bot_of_even {K : Type*} [Field K] [CharZero K] (N : K) {k : ℕ}
    (μ : (2 * k).Partition) {n : ℕ} (hn : (YoungDiagram.ofPartition μ).colLen 0 ≤ n) :
    hermitePsiCoeff N n (YoungDiagram.ofPartition μ) ⊥ =
      (2 * N) ^ (-(k : ℤ)) * ((YoungDiagram.ofPartition μ).shiftedContentProd n : K) *
        ((spechtCharValue μ (Nat.Partition.replicateTwo k) : K) / (Nat.factorial k : K)) := by
  have hbot_card : (⊥ : YoungDiagram).card = 0 := by simp [YoungDiagram.card]
  have hev : Even ((YoungDiagram.ofPartition μ).card - (⊥ : YoungDiagram).card) := by
    rw [hbot_card, Nat.sub_zero, YoungDiagram.card_ofPartition]; exact ⟨k, by omega⟩
  rw [hermitePsiCoeff_def, ite_eq_left hev, hbot_card, Nat.sub_zero,
    YoungDiagram.card_ofPartition, show (2 * k) / 2 = k by omega,
    YoungDiagram.shiftedContentProd_bot, Int.cast_one, div_one,
    hermiteTransDet_bot_of_even μ hn]
  push_cast; ring

/-- Hermite bottom-shape Schur-to-Hermite coefficient vanishes for odd `μ.card`. -/
theorem hermitePsiCoeff_bot_of_odd {K : Type*} [Field K] (N : K) (n : ℕ)
    {μ : YoungDiagram} (hodd : Odd μ.card) : hermitePsiCoeff N n μ ⊥ = 0 := by
  have hbot_card : (⊥ : YoungDiagram).card = 0 := by simp [YoungDiagram.card]
  have hne : ¬ Even (μ.card - (⊥ : YoungDiagram).card) := by
    simpa [hbot_card, Nat.not_even_iff_odd] using hodd
  rw [hermitePsiCoeff_def, ite_eq_right hne]

/-- **Laguerre bottom-shape transition determinant**: for `μ ⊢ m` and `r ≥ μ'_0`,
`laguerreTransDet (ofPartition μ) ⊥ r = dim V_μ / m!`. -/
theorem laguerreTransDet_bot {m : ℕ} (μ : m.Partition) {r : ℕ}
    (hr : (YoungDiagram.ofPartition μ).colLen 0 ≤ r) :
    laguerreTransDet (YoungDiagram.ofPartition μ) ⊥ r =
      (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℚ) / (Nat.factorial m : ℚ) := by
  let v : ℕ → ℚ := fun r ↦ (Nat.factorial r : ℚ)⁻¹
  have hL : evalSymE v (DirectSum.of _ m (stableSchur ℚ μ)) =
      laguerreTransDet (YoungDiagram.ofPartition μ) ⊥ r := by
    rw [schur_eq_det_stableHsymm μ hr, (evalSymE v).map_det, laguerreTransDet_def]
    congr 1; ext j k'
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, YoungDiagram.rowLen_bot,
      Nat.cast_zero, sub_zero]
    by_cases h1 : 0 ≤ ((YoungDiagram.ofPartition μ).rowLen j : ℤ) - j + k'
    · rw [ite_eq_left h1, evalSymE_laguerre_hsymm, ite_eq_left (by omega)]
    · rw [ite_eq_right h1, map_zero, ite_eq_right (by omega)]
  have hR := congrArg (evalSymE v) (factorial_smul_stableSchur_eq_sum_perm μ)
  rw [map_smul, map_sum, hL] at hR
  have hsum :
      (∑ π : Equiv.Perm (Fin m), (evalSymE v) ((spechtChar μ π : ℚ) •
          (π.partition.parts.map fun c ↦
            if hc : c ≠ 0 then
              DirectSum.of (fun n ↦ ↥(stableSymmetricSubmodule ℚ n)) c (stablePsum ℚ hc)
            else 1).prod)) =
        (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℚ) := by
    have hterm (π : Equiv.Perm (Fin m)) :
        (evalSymE v) ((spechtChar μ π : ℚ) •
          (π.partition.parts.map fun c ↦
            if hc : c ≠ 0 then
              DirectSum.of (fun n ↦ ↥(stableSymmetricSubmodule ℚ n)) c (stablePsum ℚ hc)
            else 1).prod) =
          if π = 1 then (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℚ) else 0 := by
      rw [map_smul, map_multiset_prod, smul_eq_mul]
      by_cases h1 : π = 1
      · subst h1
        have hparts : (1 : Equiv.Perm (Fin m)).partition.parts = Multiset.replicate m 1 := by
          simp [Equiv.Perm.parts_partition]
        rw [ite_eq_left rfl, spechtChar_one, hparts, Multiset.map_replicate,
          Multiset.map_replicate, dite_eq_left one_ne_zero, evalSymE_laguerre_psum one_ne_zero,
          ite_eq_left rfl, Multiset.prod_replicate, one_pow, mul_one]; simp
      · rw [ite_eq_right h1]
        have hex : ∃ c ∈ π.partition.parts, c ≠ 1 := by
          by_contra hall; push Not at hall; apply h1
          have hcyc : π.cycleType = 0 := by
            rw [Multiset.eq_zero_iff_forall_notMem]
            intro c hc
            have hc2 := Equiv.Perm.two_le_of_mem_cycleType hc
            have hmem : c ∈ π.partition.parts := by
              rw [Equiv.Perm.parts_partition]; exact Multiset.mem_add.mpr (Or.inl hc)
            exact absurd (hall c hmem) (by omega)
          exact Equiv.Perm.cycleType_eq_zero.mp hcyc
        obtain ⟨c, hc_mem, hc1⟩ := hex
        have hc0 : c ≠ 0 := (π.partition.parts_pos hc_mem).ne'
        have hzero_mem : (0 : ℚ) ∈ Multiset.map (⇑(evalSymE v)) (Multiset.map (fun x ↦
            if hx : x ≠ 0 then
              DirectSum.of (fun n ↦ ↥(stableSymmetricSubmodule ℚ n)) x (stablePsum ℚ hx)
            else 1) π.partition.parts) := by
          refine Multiset.mem_map.mpr ⟨_, Multiset.mem_map.mpr ⟨c, hc_mem, rfl⟩, ?_⟩
          rw [dite_eq_left hc0, evalSymE_laguerre_psum hc0, ite_eq_right hc1]
        rw [Multiset.prod_eq_zero hzero_mem, mul_zero]
    simp_rw [hterm]; simp
  rw [hsum, smul_eq_mul] at hR
  exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) (by linarith)

/-- Laguerre bottom-shape Schur-to-Laguerre coefficient for `μ ⊢ m`. -/
theorem laguerrePsiCoeff_bot (N γ : ℝ) {m : ℕ} (μ : m.Partition) {n : ℕ}
    (hn : (YoungDiagram.ofPartition μ).colLen 0 ≤ n) :
    laguerrePsiCoeff N γ n (YoungDiagram.ofPartition μ) ⊥ =
      (2 * N) ^ (-(m : ℤ)) *
        ((YoungDiagram.ofPartition μ).shiftedGammaProd n γ /
          (⊥ : YoungDiagram).shiftedGammaProd n γ) *
        ((YoungDiagram.ofPartition μ).shiftedContentProd n : ℝ) *
        ((Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℝ) / (Nat.factorial m : ℝ)) := by
  have hbot_card : (⊥ : YoungDiagram).card = 0 := by simp [YoungDiagram.card]
  have hcardμ : (YoungDiagram.ofPartition μ).card = m := YoungDiagram.card_ofPartition μ
  rw [laguerrePsiCoeff_def, hbot_card, Nat.sub_zero,
    show (2 * N) ^ (-((YoungDiagram.ofPartition μ).card : ℤ)) = (2 * N) ^ (-(m : ℤ)) by rw [hcardμ],
    laguerreTransDet_bot μ hn, mul_div_mul_comm, YoungDiagram.shiftedGammaProd_zero_div_bot hn,
    Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  ring

/-- Non-vacuity witness on shape `(2, 1)`: non-zero `multivariateHermite`, `multivariateLaguerre`,
and `multivariateJacobi` polynomials over `2` variables. -/
theorem multivariateClassical_witness_two_one :
    let μ : YoungDiagram :=
      YoungDiagram.ofPartition (⟨({2, 1} : Multiset ℕ), by decide, by decide⟩ : Nat.Partition 3)
    multivariateHermite (1 : ℚ) 2 μ ≠ 0 ∧
      multivariateLaguerre (1 : ℚ) (0 : ℚ) 2 μ ≠ 0 ∧
      multivariateJacobi (0 : ℝ) (0 : ℝ) 2 μ ≠ 0 := by
  intro μ
  have hμ : μ.colLen 0 ≤ 2 := by
    rw [YoungDiagram.colLen_zero_ofPartition]; decide
  have h1 := coeff_rowLenWeight_multivariateMonicPoly (Polynomial.monicScaledHermite (1 : ℚ))
    (Polynomial.monic_monicScaledHermite 1) (Polynomial.natDegree_monicScaledHermite 1) hμ
  have h2 := coeff_rowLenWeight_multivariateMonicPoly
    (Polynomial.monicScaledLaguerre (1 : ℚ) (0 : ℚ))
    (Polynomial.monic_monicScaledLaguerre one_ne_zero 0)
    (Polynomial.natDegree_monicScaledLaguerre one_ne_zero 0) hμ
  have h3 := coeff_rowLenWeight_multivariateMonicPoly (Polynomial.monicUnitJacobi (0 : ℝ) (0 : ℝ))
    (Polynomial.monic_monicUnitJacobi (γ₁ := (0 : ℝ)) (γ₂ := (0 : ℝ)) (by norm_num) (by norm_num))
    (Polynomial.natDegree_monicUnitJacobi (γ₁ := (0 : ℝ)) (γ₂ := (0 : ℝ))
      (by norm_num) (by norm_num)) hμ
  refine ⟨fun h ↦ by rw [← multivariateHermite_def, h] at h1; simp at h1,
    fun h ↦ by rw [← multivariateLaguerre_def, h] at h2; simp at h2,
    fun h ↦ by rw [← multivariateJacobi_def, h] at h3; simp at h3⟩

/-- Concrete witness for the elementary symmetric Hermite expansion at `r = 2, n = 2`:
`esymm (Fin 2) ℚ 2` expands into `multivariateHermite` on subdiagrams of `(1^2)`. -/
theorem multivariateHermite_witness_ones_two :
    MvPolynomial.esymm (Fin 2) ℚ 2 =
      ∑ ν ∈ (YoungDiagram.ofPartition (Nat.Partition.ones 2)).subdiagrams,
        hermitePsiCoeff (1 : ℚ) 2 (YoungDiagram.ofPartition (Nat.Partition.ones 2)) ν •
          multivariateHermite (1 : ℚ) 2 ν :=
  esymm_eq_sum_multivariateHermite_ones one_ne_zero (le_refl 2)

end BottomShapeAndWitnesses

end MvPolynomial
