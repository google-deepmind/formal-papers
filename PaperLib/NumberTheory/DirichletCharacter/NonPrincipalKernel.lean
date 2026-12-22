/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum

import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.MulChar.Lemmas

/-!
# Non-Principal Dirichlet Character Exponential Kernel

This module defines and evaluates the normalized non-principal Dirichlet character exponential
kernel modulo `L`,
$$K(L, N_0, k) := \frac{1}{\varphi(L)} \sum_{\substack{\psi \bmod L \\ \psi \neq 1}} \psi(N_0)
  \sum_{u \in (\mathbb{Z}/L\mathbb{Z})^\times} \overline{\psi(u)}\,e_L(k u),$$
where $e_L(x) = e^{2\pi i x / L}$ is the standard additive character on `ZMod L`. Under standard
Lean axioms (in namespace `PaperLib.DirichletCharacter`), we establish its degenerate vanishing for
`L = 0, 1, 2` and non-coprime shifts `(L, N_0)`, its closed-form evaluation in terms of a complex
exponential and Ramanujan's integer sum `ZMod.intRamanujanSum`, the uniform norm bound `≤ 2`, and
periodicity modulo `L` in `k`.

## Main definitions

* `PaperLib.DirichletCharacter.nonPrincipalExpKernel`: normalized sum over non-principal Dirichlet
  characters modulo `L` weighted against `ZMod.stdAddChar` at shift `k`.

## Main results

* `PaperLib.DirichletCharacter.nonPrincipalExpKernel_zero_left`,
  `PaperLib.DirichletCharacter.nonPrincipalExpKernel_one_left`,
  `PaperLib.DirichletCharacter.nonPrincipalExpKernel_two_left`: vanishing at moduli `L = 0, 1, 2`.
* `PaperLib.DirichletCharacter.nonPrincipalExpKernel_eq_zero_of_not_coprime`: vanishing whenever
  `¬ Nat.Coprime L N₀`.
* `PaperLib.DirichletCharacter.nonPrincipalExpKernel_eq_exp_sub_ramanujanSum`: closed-form
  identity `K(L, N₀, k) = exp(2π i k N₀ / L) - c_L^ℤ(k) / φ(L)` for `L ≥ 1` and `Coprime L N₀`.
* `PaperLib.DirichletCharacter.norm_nonPrincipalExpKernel_le`: uniform bound `‖K(L, N₀, k)‖ ≤ 2`.
* `PaperLib.DirichletCharacter.nonPrincipalExpKernel_add_mul_left`: periodicity in `k` modulo `L`.

## References

* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*,
  Cambridge University Press, 2007, ISBN 978-0-521-84903-6.
* H. Davenport, *Multiplicative Number Theory*, 2nd ed., Springer, 1980,
  DOI 10.1007/978-1-4757-5927-3.
* Peng Gao, *Sharp lower bounds for moments of $\zeta'(\rho)$*, arXiv:2106.03057 (2021) (source
  licensed under CC BY 4.0).

## Tags

Dirichlet character, Ramanujan sum, exponential sum, character orthogonality
-/

public section

namespace PaperLib

namespace DirichletCharacter

open Finset

/-- Normalized non-principal Dirichlet character exponential kernel modulo `L`:
`(φ(L))⁻¹ * ∑_{ψ ≠ 1} ψ(N₀) ∑_{u ∈ (ℤ/Lℤ)ˣ} conj(ψ(u)) * e_L(k u)` for `L ≥ 1`, and `0` when
`L = 0`. -/
noncomputable def nonPrincipalExpKernel (L N₀ k : ℕ) : ℂ :=
  if hL : L = 0 then 0
  else
    let _ : NeZero L := ⟨hL⟩
    let _ : DecidableEq (_root_.DirichletCharacter ℂ L) := Classical.decEq _
    (L.totient : ℂ)⁻¹ *
      ∑ ψ ∈ Finset.univ.erase (1 : _root_.DirichletCharacter ℂ L),
        ψ (N₀ : ZMod L) *
          ∑ u : (ZMod L)ˣ, star (ψ (u : ZMod L)) * ZMod.stdAddChar ((k : ZMod L) * (u : ZMod L))

/-- At modulus `L = 0`, `nonPrincipalExpKernel 0 N₀ k` evaluates to `0`. -/
@[simp]
theorem nonPrincipalExpKernel_zero_left (N₀ k : ℕ) : nonPrincipalExpKernel 0 N₀ k = 0 := by
  simp [nonPrincipalExpKernel]

private lemma nonPrincipalExpKernel_eq_zero_of_totient_eq_one {L : ℕ} (hL : L ≠ 0)
    (hphi : L.totient = 1) (N₀ k : ℕ) : nonPrincipalExpKernel L N₀ k = 0 := by
  let _ : NeZero L := ⟨hL⟩
  let _ : DecidableEq (_root_.DirichletCharacter ℂ L) := Classical.decEq _
  have hsubU : Subsingleton (ZMod L)ˣ := by
    rw [← Fintype.card_le_one_iff_subsingleton, ZMod.card_units_eq_totient, hphi]
  have hsubX : ∀ ψ : _root_.DirichletCharacter ℂ L, ψ = 1 := fun ψ ↦ by
    refine MulChar.ext fun u ↦ ?_
    have hu : u = 1 := Subsingleton.elim u 1
    subst hu
    simp
  dsimp only [nonPrincipalExpKernel]
  split_ifs with hzero
  · exact absurd hzero hL
  · rw [Finset.sum_eq_zero, mul_zero]
    intro ψ hψ
    exact absurd (hsubX ψ) (Finset.mem_erase.mp hψ).1

/-- At modulus `L = 1`, `nonPrincipalExpKernel 1 N₀ k` vanishes identically. -/
@[simp]
theorem nonPrincipalExpKernel_one_left (N₀ k : ℕ) : nonPrincipalExpKernel 1 N₀ k = 0 :=
  nonPrincipalExpKernel_eq_zero_of_totient_eq_one one_ne_zero Nat.totient_one N₀ k

/-- At modulus `L = 2`, `nonPrincipalExpKernel 2 N₀ k` vanishes identically since `φ(2) = 1`. -/
@[simp]
theorem nonPrincipalExpKernel_two_left (N₀ k : ℕ) : nonPrincipalExpKernel 2 N₀ k = 0 :=
  nonPrincipalExpKernel_eq_zero_of_totient_eq_one (by decide) Nat.totient_two N₀ k

/-- Whenever `N₀` is not coprime to `L`, `nonPrincipalExpKernel L N₀ k` vanishes. -/
theorem nonPrincipalExpKernel_eq_zero_of_not_coprime {L N₀ k : ℕ} (h : ¬ Nat.Coprime L N₀) :
    nonPrincipalExpKernel L N₀ k = 0 := by
  rcases eq_or_ne L 0 with rfl | hL
  · exact nonPrincipalExpKernel_zero_left N₀ k
  · let _ : NeZero L := ⟨hL⟩
    have hnu : ¬ IsUnit (N₀ : ZMod L) := by
      rw [ZMod.isUnit_iff_coprime]
      exact fun hc ↦ h hc.symm
    dsimp only [nonPrincipalExpKernel]
    split_ifs with hzero
    · exact absurd hzero hL
    · rw [Finset.sum_eq_zero, mul_zero]
      intro ψ _
      rw [MulChar.map_nonunit _ hnu, zero_mul]

/-- **Closed-form evaluation of the non-principal Dirichlet kernel**: for `L ≥ 1` and
`Nat.Coprime L N₀`, `nonPrincipalExpKernel L N₀ k` equals
`exp(2π i k N₀ / L) - intRamanujanSum L k / φ(L)`. -/
theorem nonPrincipalExpKernel_eq_exp_sub_ramanujanSum {L N₀ k : ℕ} (hL : 1 ≤ L)
    (hcop : Nat.Coprime L N₀) :
    nonPrincipalExpKernel L N₀ k =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k * N₀ : ℕ) : ℂ) / (L : ℂ)) -
        (ZMod.intRamanujanSum L (k : ℤ) : ℂ) / (L.totient : ℂ) := by
  have hL0 : L ≠ 0 := by omega
  let _ : NeZero L := ⟨hL0⟩
  let _ : DecidableEq (_root_.DirichletCharacter ℂ L) := Classical.decEq _
  have hphi0 : (L.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hL).ne'
  set u₀ : (ZMod L)ˣ := ZMod.unitOfCoprime N₀ hcop.symm
  have hu₀ : (u₀ : ZMod L) = (N₀ : ZMod L) := ZMod.coe_unitOfCoprime N₀ hcop.symm
  have hdef :
      nonPrincipalExpKernel L N₀ k =
        (L.totient : ℂ)⁻¹ *
          ∑ ψ ∈ Finset.univ.erase (1 : _root_.DirichletCharacter ℂ L),
            ψ (N₀ : ZMod L) *
              ∑ u : (ZMod L)ˣ,
                star (ψ (u : ZMod L)) * ZMod.stdAddChar ((k : ZMod L) * (u : ZMod L)) := by
    dsimp only [nonPrincipalExpKernel]
    split_ifs with hzero
    · exact absurd hzero hL0
    · rfl
  have hsplit :
      ∑ ψ ∈ Finset.univ.erase (1 : _root_.DirichletCharacter ℂ L),
          ψ (N₀ : ZMod L) *
            ∑ u : (ZMod L)ˣ,
              star (ψ (u : ZMod L)) * ZMod.stdAddChar ((k : ZMod L) * (u : ZMod L)) =
        (∑ ψ : _root_.DirichletCharacter ℂ L,
            ψ (N₀ : ZMod L) *
              ∑ u : (ZMod L)ˣ,
                star (ψ (u : ZMod L)) * ZMod.stdAddChar ((k : ZMod L) * (u : ZMod L))) -
          ((1 : _root_.DirichletCharacter ℂ L) (N₀ : ZMod L) *
            ∑ u : (ZMod L)ˣ,
              star ((1 : _root_.DirichletCharacter ℂ L) (u : ZMod L)) *
                ZMod.stdAddChar ((k : ZMod L) * (u : ZMod L))) := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact Finset.add_sum_erase Finset.univ
      (fun ψ : _root_.DirichletCharacter ℂ L ↦
        ψ (N₀ : ZMod L) *
          ∑ u : (ZMod L)ˣ,
            star (ψ (u : ZMod L)) * ZMod.stdAddChar ((k : ZMod L) * (u : ZMod L)))
      (Finset.mem_univ (1 : _root_.DirichletCharacter ℂ L))
  have hone :
      ((1 : _root_.DirichletCharacter ℂ L) (N₀ : ZMod L) *
          ∑ u : (ZMod L)ˣ,
            star ((1 : _root_.DirichletCharacter ℂ L) (u : ZMod L)) *
              ZMod.stdAddChar ((k : ZMod L) * (u : ZMod L))) =
        (ZMod.intRamanujanSum L (k : ℤ) : ℂ) := by
    rw [← hu₀, MulChar.one_apply u₀.isUnit, one_mul]
    have hsum : ∑ u : (ZMod L)ˣ,
          star ((1 : _root_.DirichletCharacter ℂ L) (u : ZMod L)) *
            ZMod.stdAddChar ((k : ZMod L) * (u : ZMod L)) =
        ∑ u : (ZMod L)ˣ, ZMod.stdAddChar ((k : ZMod L) * (u : ZMod L)) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [MulChar.one_apply u.isUnit, star_one, one_mul]
    rw [hsum, ← ZMod.ramanujanSum_eq_sum_units, ZMod.ramanujanSum_natCast_eq_intRamanujanSum]
  have hfull :
      (∑ ψ : _root_.DirichletCharacter ℂ L,
          ψ (N₀ : ZMod L) *
            ∑ u : (ZMod L)ˣ,
              star (ψ (u : ZMod L)) * ZMod.stdAddChar ((k : ZMod L) * (u : ZMod L))) =
        (L.totient : ℂ) * ZMod.stdAddChar (((k * N₀ : ℕ) : ZMod L)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinter :
        ∑ u : (ZMod L)ˣ,
            ∑ ψ : _root_.DirichletCharacter ℂ L,
              ψ (N₀ : ZMod L) * (star (ψ (u : ZMod L)) *
                ZMod.stdAddChar ((k : ZMod L) * (u : ZMod L))) =
          ∑ u : (ZMod L)ˣ,
            (if u = u₀ then (L.totient : ℂ) else 0) *
              ZMod.stdAddChar ((k : ZMod L) * (u : ZMod L)) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hfactor :
          (∑ ψ : _root_.DirichletCharacter ℂ L,
              ψ (N₀ : ZMod L) * (star (ψ (u : ZMod L)) *
                ZMod.stdAddChar ((k : ZMod L) * (u : ZMod L)))) =
            (∑ ψ : _root_.DirichletCharacter ℂ L,
                ψ (u : ZMod L)⁻¹ * ψ (N₀ : ZMod L)) *
              ZMod.stdAddChar ((k : ZMod L) * (u : ZMod L)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ψ _ ↦ ?_
        have hmul : ψ (u : ZMod L) * ψ (u : ZMod L)⁻¹ = 1 := by
          rw [← map_mul, mul_comm,
            (ZMod.inv_mul_eq_one_of_isUnit u.isUnit (u : ZMod L)).mpr rfl, map_one]
        rw [MulChar.star_apply', MulChar.inv_apply_eq_inv', inv_eq_of_mul_eq_one_right hmul]
        ring
      rw [hfactor, _root_.DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit (N₀ : ZMod L),
        ← hu₀]
      congr 1
      by_cases huv : u = u₀
      · subst huv
        simp
      · have hne : (u : ZMod L) ≠ (u₀ : ZMod L) := mt Units.ext huv
        simp [huv, hne]
    rw [hinter, Finset.sum_eq_single u₀]
    · simp [hu₀, ← Nat.cast_mul]
    · intro u _ hu
      simp [hu]
    · exact fun h ↦ absurd (Finset.mem_univ u₀) h
  have hexp :
      ZMod.stdAddChar (((k * N₀ : ℕ) : ZMod L)) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k * N₀ : ℕ) : ℂ) / (L : ℂ)) := by
    simpa using ZMod.stdAddChar_coe (N := L) ((k * N₀ : ℕ) : ℤ)
  rw [hdef, hsplit, hone, hfull, hexp, mul_sub, inv_mul_cancel_left₀ hphi0, ← div_eq_inv_mul]

/-- **Uniform triangle bound**: for `L ≥ 1` and `Nat.Coprime L N₀`,
`‖nonPrincipalExpKernel L N₀ k‖ ≤ 2`. -/
theorem norm_nonPrincipalExpKernel_le {L N₀ k : ℕ} (hL : 1 ≤ L) (hcop : Nat.Coprime L N₀) :
    ‖nonPrincipalExpKernel L N₀ k‖ ≤ 2 := by
  have hL0 : L ≠ 0 := by omega
  let _ : NeZero L := ⟨hL0⟩
  have hphi_pos : (0 : ℝ) < (L.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hL)
  rw [nonPrincipalExpKernel_eq_exp_sub_ramanujanSum hL hcop]
  refine (norm_sub_le _ _).trans ?_
  have hexp_norm :
      ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k * N₀ : ℕ) : ℂ) / (L : ℂ))‖ = 1 := by
    have harg :
        2 * (Real.pi : ℂ) * Complex.I * ((k * N₀ : ℕ) : ℂ) / (L : ℂ) =
          (((2 * Real.pi * ((k * N₀ : ℕ) : ℝ) / (L : ℝ) : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hram_norm : ‖(ZMod.intRamanujanSum L (k : ℤ) : ℂ) / (L.totient : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_natCast, div_le_one hphi_pos]
    have hram_eq : (ZMod.intRamanujanSum L (k : ℤ) : ℂ) = ZMod.ramanujanSum L (k : ZMod L) :=
      (ZMod.ramanujanSum_natCast_eq_intRamanujanSum L k).symm
    rw [hram_eq, ZMod.ramanujanSum_eq_sum_units]
    refine (norm_sum_le _ _).trans_eq ?_
    have hunit : ∀ u : (ZMod L)ˣ, ‖ZMod.stdAddChar ((k : ZMod L) * (u : ZMod L))‖ = 1 := fun u ↦ by
      rw [ZMod.stdAddChar_apply, Circle.norm_coe]
    simp_rw [hunit]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul, mul_one]
  linarith

/-- **Periodicity in the shift parameter**: for `L ≥ 1` and `Nat.Coprime L N₀`,
`nonPrincipalExpKernel L N₀ (k + m * L) = nonPrincipalExpKernel L N₀ k`. -/
theorem nonPrincipalExpKernel_add_mul_left {L N₀ k : ℕ} (hL : 1 ≤ L) (hcop : Nat.Coprime L N₀)
    (m : ℕ) :
    nonPrincipalExpKernel L N₀ (k + m * L) = nonPrincipalExpKernel L N₀ k := by
  have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [nonPrincipalExpKernel_eq_exp_sub_ramanujanSum hL hcop,
    nonPrincipalExpKernel_eq_exp_sub_ramanujanSum hL hcop]
  have hexp :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((k + m * L) * N₀ : ℕ) : ℂ) / (L : ℂ)) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k * N₀ : ℕ) : ℂ) / (L : ℂ)) := by
    have harg :
        2 * (Real.pi : ℂ) * Complex.I * (((k + m * L) * N₀ : ℕ) : ℂ) / (L : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * ((k * N₀ : ℕ) : ℂ) / (L : ℂ) +
            ((m * N₀ : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      calc
        2 * (Real.pi : ℂ) * Complex.I * (((k + m * L) * N₀ : ℕ) : ℂ) / (L : ℂ)
            = (2 * (Real.pi : ℂ) * Complex.I * ((k * N₀ : ℕ) : ℂ) +
                ((m * N₀ : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (L : ℂ)) / (L : ℂ) := by
          congr 1
          push_cast
          ring
        _ = 2 * (Real.pi : ℂ) * Complex.I * ((k * N₀ : ℕ) : ℂ) / (L : ℂ) +
              ((m * N₀ : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (L : ℂ) / (L : ℂ) :=
          add_div _ _ _
        _ = 2 * (Real.pi : ℂ) * Complex.I * ((k * N₀ : ℕ) : ℂ) / (L : ℂ) +
              ((m * N₀ : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          rw [mul_div_cancel_right₀ _ hL_ne]
    rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have hram : ZMod.intRamanujanSum L ((k + m * L : ℕ) : ℤ) = ZMod.intRamanujanSum L (k : ℤ) := by
    push_cast
    exact ZMod.intRamanujanSum_add_mul_right L (k : ℤ) (m : ℤ)
  rw [hexp, hram]

/-- Non-triviality witness: at `L = 3`, `N₀ = 1`, `k = 1`, `nonPrincipalExpKernel 3 1 1 ≠ 0`. -/
example : nonPrincipalExpKernel 3 1 1 ≠ 0 := by
  rw [nonPrincipalExpKernel_eq_exp_sub_ramanujanSum (by decide) (by decide)]
  intro hzero
  have him := congrArg Complex.im hzero
  have hreal :
      ((ZMod.intRamanujanSum 3 ((1 : ℕ) : ℤ) : ℂ) / ((3 : ℕ).totient : ℂ)).im = 0 := by
    have hcast :
        ((ZMod.intRamanujanSum 3 ((1 : ℕ) : ℤ) : ℂ) / ((3 : ℕ).totient : ℂ)) =
          (((ZMod.intRamanujanSum 3 ((1 : ℕ) : ℤ) : ℝ) / ((3 : ℕ).totient : ℝ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.ofReal_im]
  have hexp_im :
      (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 * 1 : ℕ) : ℂ) / ((3 : ℕ) : ℂ))).im =
        Real.sin (2 * Real.pi / 3) := by
    have harg :
        2 * (Real.pi : ℂ) * Complex.I * ((1 * 1 : ℕ) : ℂ) / ((3 : ℕ) : ℂ) =
          (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [harg, Complex.exp_ofReal_mul_I_im]
  rw [Complex.sub_im, hexp_im, hreal, sub_zero, Complex.zero_im] at him
  have hpos : 0 < Real.sin (2 * Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  linarith

end DirichletCharacter

end PaperLib
