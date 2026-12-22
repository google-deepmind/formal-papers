/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Hyperbolic.ComplexHyperbolic.Spheres
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.GroupTheory.Index

import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Picard Modular Groups, Cusp Stabilizers, Largest Isometric Spheres, and Norm-Descent Generation

This module formalizes the imaginary quadratic ring $\mathcal{O}_d = \mathbb{Z}[\xi_d] \subset
\mathbb{C}$ and its identification with the ring of integers of $\mathbb{Q}(i\sqrt{d})$ for
squarefree $d > 0$, norm-squared integrality and complete unit-group classifications (covering
$\mathcal{O}_1^\times = \{\pm 1, \pm i\}$,
$\mathcal{O}_3^\times = \{\pm 1, \pm \xi_3, \pm \xi_3^2\}$, and
$\mathcal{O}_d^\times = \{\pm 1\}$ for $d \ge 2, d \ne 3$), the Picard modular group
$\Gamma_d = \mathrm{PU}(2, 1; \mathcal{O}_d)$, the exact sequence of its cusp stabilizer
$(\Gamma_d)_\infty$ (including the index-$2$ characterization for $d \equiv 2 \pmod 4$ and
surjectivity onto $\mathrm{Isom}(\mathcal{O}_d)$ for $d \equiv 3 \pmod 4$), the classification of
largest isometric spheres of radius $\sqrt{2}$, and the norm-descent cusp-reduction generation
criterion.

## Main definitions

- `PaperLib.ComplexHyperbolic.quadGen`, `PaperLib.ComplexHyperbolic.quadIntSubring`: canonical
  generator and imaginary quadratic subring $\mathcal{O}_d \subset \mathbb{C}$.
- `PaperLib.ComplexHyperbolic.U21O`, `PaperLib.ComplexHyperbolic.PicardModularGroup`,
  `PaperLib.ComplexHyperbolic.picardStabInf`, `PaperLib.ComplexHyperbolic.IsomQuadInt`,
  `PaperLib.ComplexHyperbolic.picardStabInfToIsomHeis`, `PaperLib.ComplexHyperbolic.picardPiStar`,
  `PaperLib.ComplexHyperbolic.kerPicardPiStarMulEquiv`: integral unitary group, Picard modular
  group, cusp stabilizer, lattice Euclidean isometries, and exact-sequence homomorphisms.

## Main results

- `PaperLib.ComplexHyperbolic.mem_quadIntSubring_iff_mem_adjoin_and_isIntegral`,
  `PaperLib.ComplexHyperbolic.exists_nat_eq_norm_sq_of_mem_quadIntSubring`,
  `PaperLib.ComplexHyperbolic.isUnit_quadIntSubring_iff_norm_eq_one`,
  `PaperLib.ComplexHyperbolic.isUnit_quadIntSubring_one_iff`,
  `PaperLib.ComplexHyperbolic.isUnit_quadIntSubring_three_iff`,
  `PaperLib.ComplexHyperbolic.isUnit_quadIntSubring_iff_of_two_le_of_ne_three`: algebraic-integer
  identification, norm-squared integrality, and complete unit-group classifications for
  $\mathcal{O}_d$.
- `PaperLib.ComplexHyperbolic.picardStabInf_le_isomHeisenberg`,
  `PaperLib.ComplexHyperbolic.mem_ker_picardPiStar_iff`,
  `PaperLib.ComplexHyperbolic.relIndex_range_picardPiStar_of_mod_four_eq_two`,
  `PaperLib.ComplexHyperbolic.range_picardPiStar_of_mod_four_eq_three`: exact sequence and image
  index of the cusp stabilizer $(\Gamma_d)_\infty$.
- `PaperLib.ComplexHyperbolic.isometricRadius_le_sqrt_two_of_mem_U21O`,
  `PaperLib.ComplexHyperbolic.exists_picardStabInf_smul_isometricSphere_I0_iff`: classification of
  largest isometric spheres of radius $\sqrt{2}$.
- `PaperLib.ComplexHyperbolic.picardModularGroup_eq_closure_of_spinal_cover`: norm-descent
  cusp-reduction generation criterion for $\mathrm{PU}(2, 1; \mathcal{O}_d)$.

## References

- E. Falbel and J. R. Parker (2006), "The geometry of the Eisenstein–Picard modular group",
  *Duke Math. J.* 131(2), 249–289, DOI `10.1215/s0012-7094-06-13123-x`.
- E. Falbel, G. Francsics, and J. R. Parker (2010), "The geometry of the Gauss–Picard modular
  group", *Math. Ann.* 349(2), 459–508, DOI `10.1007/s00208-010-0515-5`.
* Tiehong Zhao, *Generators for the Euclidean Picard Modular Groups*, arXiv:1006.3331 (2010)
  (source licensed under CC-PDDC).

## Tags

Picard modular group, imaginary quadratic ring, cusp stabilizer, isometric sphere, norm descent
-/

public section

open scoped ComplexConjugate LinearAlgebra.Projectivization Matrix Pointwise

namespace PaperLib.ComplexHyperbolic

private lemma norm_sq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-! ### 1. Imaginary Quadratic Subring `quadIntSubring d` -/

section QuadIntSubring

/-- Canonical generator $\xi_d \in \mathbb{C}$ of the imaginary quadratic subring $\mathcal{O}_d$:
$(1 + i\sqrt{d})/2$ when $d \equiv 3 \pmod 4$, and $i\sqrt{d}$ otherwise. -/
@[expose] noncomputable def quadGen (d : ℕ) : ℂ :=
  if d % 4 = 3 then (1 + Complex.I * ((Real.sqrt d : ℝ) : ℂ)) / 2
  else Complex.I * ((Real.sqrt d : ℝ) : ℂ)

theorem quadGen_def (d : ℕ) :
    quadGen d = if d % 4 = 3 then (1 + Complex.I * ((Real.sqrt d : ℝ) : ℂ)) / 2
      else Complex.I * ((Real.sqrt d : ℝ) : ℂ) := rfl

/-- Formula for `quadGen d` when $d \equiv 3 \pmod 4$. -/
theorem quadGen_of_mod_four_eq_three {d : ℕ} (hd : d % 4 = 3) :
    quadGen d = (1 + Complex.I * ((Real.sqrt d : ℝ) : ℂ)) / 2 := by rw [quadGen_def, ite_eq_left hd]

/-- Formula for `quadGen d` when $d \not\equiv 3 \pmod 4$. -/
theorem quadGen_of_mod_four_ne_three {d : ℕ} (hd : d % 4 ≠ 3) :
    quadGen d = Complex.I * ((Real.sqrt d : ℝ) : ℂ) := by rw [quadGen_def, ite_eq_right hd]

private lemma i_mul_sqrt_sq (d : ℕ) :
    (Complex.I * ((Real.sqrt d : ℝ) : ℂ)) ^ 2 = -((d : ℤ) : ℂ) := by
  have hsq : (((Real.sqrt d : ℝ) : ℂ)) ^ 2 = ((d : ℤ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; push_cast; rfl
  calc (Complex.I * ((Real.sqrt d : ℝ) : ℂ)) ^ 2
      = Complex.I ^ 2 * (((Real.sqrt d : ℝ) : ℂ)) ^ 2 := by ring
    _ = -((d : ℤ) : ℂ) := by rw [Complex.I_sq, hsq]; ring

private lemma quadGen_sq_of_mod_four_eq_three {d : ℕ} (hd : d % 4 = 3) :
    ∃ k : ℤ, (4 : ℤ) * k = (d : ℤ) + 1 ∧ quadGen d ^ 2 = quadGen d - (k : ℂ) := by
  obtain ⟨k₀, hk₀⟩ : 4 ∣ d + 1 := by omega
  refine ⟨(k₀ : ℤ), by exact_mod_cast hk₀.symm, ?_⟩
  have hkd : ((k₀ : ℤ) : ℂ) = (((d : ℤ) : ℂ) + 1) / 4 := by
    have h4 : (4 : ℂ) * ((k₀ : ℤ) : ℂ) = ((d : ℤ) : ℂ) + 1 := by exact_mod_cast hk₀.symm
    linear_combination h4 / 4
  rw [quadGen_of_mod_four_eq_three hd, hkd]
  set θ : ℂ := Complex.I * ((Real.sqrt d : ℝ) : ℂ)
  calc ((1 + θ) / 2) ^ 2 = (1 + 2 * θ + θ ^ 2) / 4 := by ring
    _ = (1 + θ) / 2 - (((d : ℤ) : ℂ) + 1) / 4 := by rw [i_mul_sqrt_sq d]; ring

/-- The imaginary quadratic subring $\mathcal{O}_d = \mathbb{Z}[\xi_d] \subset \mathbb{C}$, equal
to the ring of algebraic integers of $\mathbb{Q}(i\sqrt{d})$ whenever $d > 0$ is squarefree. -/
@[expose] noncomputable def quadIntSubring (d : ℕ) : Subring ℂ where
  carrier := { z : ℂ | ∃ a b : ℤ, z = (a : ℂ) + (b : ℂ) * quadGen d }
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    by_cases hd : d % 4 = 3
    · obtain ⟨k, _, hsq⟩ := quadGen_sq_of_mod_four_eq_three hd
      exact ⟨a₁ * a₂ - b₁ * b₂ * k, a₁ * b₂ + b₁ * a₂ + b₁ * b₂, by
        push_cast; linear_combination (b₁ : ℂ) * (b₂ : ℂ) * hsq⟩
    · have hsq : quadGen d ^ 2 = -((d : ℤ) : ℂ) := by
        rw [quadGen_of_mod_four_ne_three hd]; exact i_mul_sqrt_sq d
      exact ⟨a₁ * a₂ - b₁ * b₂ * (d : ℤ), a₁ * b₂ + b₁ * a₂, by
        push_cast; linear_combination (b₁ : ℂ) * (b₂ : ℂ) * hsq⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩; exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by rintro _ ⟨a, b, rfl⟩; exact ⟨-a, -b, by push_cast; ring⟩

theorem quadIntSubring_def (d : ℕ) :
    (quadIntSubring d : Set ℂ) = { z : ℂ | ∃ a b : ℤ, z = (a : ℂ) + (b : ℂ) * quadGen d } := rfl

@[grind =] theorem mem_quadIntSubring_iff {d : ℕ} {z : ℂ} :
    z ∈ quadIntSubring d ↔ ∃ a b : ℤ, z = (a : ℂ) + (b : ℂ) * quadGen d := Iff.rfl

/-- The generator `quadGen d` belongs to `quadIntSubring d`. -/
theorem quadGen_mem_quadIntSubring (d : ℕ) : quadGen d ∈ quadIntSubring d := ⟨0, 1, by simp⟩

/-- Complex conjugation preserves `quadIntSubring d`. -/
theorem star_mem_quadIntSubring {d : ℕ} {z : ℂ} (hz : z ∈ quadIntSubring d) :
    star z ∈ quadIntSubring d := by
  rcases hz with ⟨a, b, rfl⟩
  have hstar_theta : star (Complex.I * ((Real.sqrt d : ℝ) : ℂ)) =
      -(Complex.I * ((Real.sqrt d : ℝ) : ℂ)) := by simp
  by_cases hd : d % 4 = 3
  · have hstar_gen : star (quadGen d) = 1 - quadGen d := by
      rw [quadGen_of_mod_four_eq_three hd, star_div₀, star_add, star_one, hstar_theta,
        show star (2 : ℂ) = 2 by simp]; ring
    exact ⟨a + b, -b, by
      rw [star_add, star_mul, star_intCast, star_intCast, hstar_gen]; push_cast; ring⟩
  · have hstar_gen : star (quadGen d) = -quadGen d := by
      rw [quadGen_of_mod_four_ne_three hd, hstar_theta]
    exact ⟨a, -b, by
      rw [star_add, star_mul, star_intCast, star_intCast, hstar_gen]; push_cast; ring⟩

private noncomputable def quadRatSubfield (d : ℕ) (hd : 0 < d) : Subfield ℂ where
  carrier :=
    { z : ℂ | ∃ q₁ q₂ : ℚ, z = (q₁ : ℂ) + (q₂ : ℂ) * (Complex.I * ((Real.sqrt d : ℝ) : ℂ)) }
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    exact ⟨a₁ * a₂ - (d : ℚ) * b₁ * b₂, a₁ * b₂ + b₁ * a₂, by
      push_cast; linear_combination (b₁ : ℂ) * (b₂ : ℂ) * i_mul_sqrt_sq d⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩; exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by rintro _ ⟨a, b, rfl⟩; exact ⟨-a, -b, by push_cast; ring⟩
  inv_mem' := by
    rintro _ ⟨q₁, q₂, rfl⟩
    by_cases h0 : q₁ = 0 ∧ q₂ = 0
    · rcases h0 with ⟨rfl, rfl⟩; exact ⟨0, 0, by simp⟩
    · set s : ℚ := q₁ ^ 2 + (d : ℚ) * q₂ ^ 2
      have hs_pos : 0 < s := by
        rcases not_and_or.mp h0 with h1 | h2
        · linarith [sq_pos_of_ne_zero h1, mul_nonneg (Nat.cast_nonneg (α := ℚ) d) (sq_nonneg q₂)]
        · linarith [sq_nonneg q₁, mul_pos (Nat.cast_pos (α := ℚ).mpr hd) (sq_pos_of_ne_zero h2)]
      have hsC : (s : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hs_pos.ne'
      set θ : ℂ := Complex.I * ((Real.sqrt d : ℝ) : ℂ)
      have hmul :
          ((q₁ : ℂ) + (q₂ : ℂ) * θ) * (((q₁ / s : ℚ) : ℂ) + ((-q₂ / s : ℚ) : ℂ) * θ) = 1 := by
        have hs_eq : (q₁ : ℂ) ^ 2 + ((d : ℤ) : ℂ) * (q₂ : ℂ) ^ 2 = (s : ℂ) := by
          dsimp [s]; push_cast; ring
        push_cast
        calc ((q₁ : ℂ) + (q₂ : ℂ) * θ) * ((q₁ : ℂ) / (s : ℂ) + -(q₂ : ℂ) / (s : ℂ) * θ)
            = ((q₁ : ℂ) ^ 2 - (q₂ : ℂ) ^ 2 * θ ^ 2) / (s : ℂ) := by ring
          _ = ((q₁ : ℂ) ^ 2 + ((d : ℤ) : ℂ) * (q₂ : ℂ) ^ 2) / (s : ℂ) := by
            rw [i_mul_sqrt_sq d]; ring
          _ = 1 := by rw [hs_eq, div_self hsC]
      exact ⟨q₁ / s, -q₂ / s, inv_eq_of_mul_eq_one_right hmul⟩

private lemma isIntegral_quadGen (d : ℕ) : IsIntegral ℤ (quadGen d) := by
  by_cases hd : d % 4 = 3
  · obtain ⟨k, _, hsq⟩ := quadGen_sq_of_mod_four_eq_three hd
    refine ⟨Polynomial.X ^ 2 - Polynomial.X + Polynomial.C k, by monicity!, ?_⟩
    rw [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, eq_intCast]; linear_combination hsq
  · have hsq : quadGen d ^ 2 = -((d : ℤ) : ℂ) := by
      rw [quadGen_of_mod_four_ne_three hd]; exact i_mul_sqrt_sq d
    refine ⟨Polynomial.X ^ 2 + Polynomial.C (d : ℤ), by monicity!, ?_⟩
    rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C, eq_intCast]; linear_combination hsq

private lemma rat_isInt_of_isIntegral_complex {q : ℚ} (hq : IsIntegral ℤ (q : ℂ)) :
    ∃ n : ℤ, (n : ℚ) = q :=
  IsIntegrallyClosed.isIntegral_iff.mp <|
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ ℂ)
      (FaithfulSMul.algebraMap_injective ℚ ℂ)).mp hq

private lemma den_eq_one_of_squarefree_mul_sq_isInt {d : ℕ} (hsf : Squarefree d) {B : ℚ} {m : ℤ}
    (h : (d : ℚ) * B ^ 2 = (m : ℚ)) : B.den = 1 := by
  have hnumden : (B.num : ℚ) = B * (B.den : ℚ) :=
    (div_eq_iff (Nat.cast_ne_zero.mpr B.den_ne_zero)).mp (Rat.num_div_den B)
  have key : (d : ℚ) * (B.num : ℚ) ^ 2 = (m : ℚ) * (B.den : ℚ) ^ 2 := by
    rw [show (B.num : ℚ) ^ 2 = B ^ 2 * (B.den : ℚ) ^ 2 by rw [hnumden]; ring, ← mul_assoc, h]
  have keyZ : (d : ℤ) * B.num ^ 2 = m * (B.den : ℤ) ^ 2 := by exact_mod_cast key
  have hcop : IsCoprime B.num (B.den : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using B.reduced)
  have hdvddZ : ((B.den : ℤ)) ^ 2 ∣ (d : ℤ) :=
    hcop.symm.pow.dvd_of_dvd_mul_right ⟨m, by rw [keyZ]; ring⟩
  have hdvdd : B.den * B.den ∣ d := by
    have hpow : (((B.den * B.den : ℕ) : ℤ)) = (B.den : ℤ) ^ 2 := by push_cast; ring
    exact Int.ofNat_dvd.mp (hpow ▸ hdvddZ)
  exact Nat.isUnit_iff.mp (hsf B.den hdvdd)

private lemma two_dvd_sub_of_sq_add_three_mul_sq {d : ℕ} (hd3 : d % 4 = 3) {A B N : ℤ}
    (h : A ^ 2 + (d : ℤ) * B ^ 2 = 4 * N) : 2 ∣ A - B := by
  have key : ∀ x y : ZMod 4, x ^ 2 + (3 : ZMod 4) * y ^ 2 = 0 → x - y = 0 ∨ x - y = 2 := by decide
  have hdZ : (d : ZMod 4) = 3 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ((d : ℤ) - 3) 4).mpr (by omega)
    push_cast at h0; exact sub_eq_zero.mp h0
  have heq0 : (A : ZMod 4) ^ 2 + (3 : ZMod 4) * (B : ZMod 4) ^ 2 = 0 := by
    have hc : ((A ^ 2 + (d : ℤ) * B ^ 2 : ℤ) : ZMod 4) = ((4 * N : ℤ) : ZMod 4) := by rw [h]
    push_cast at hc; rw [← hdZ, hc, (by decide : (4 : ZMod 4) = 0)]; ring
  rcases key _ _ heq0 with h0 | h2
  · have h0' : ((A - B : ℤ) : ZMod 4) = 0 := by push_cast; exact h0
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (A - B) 4).mp h0'; omega
  · have h0' : ((A - B - 2 : ℤ) : ZMod 4) = 0 := by push_cast; rw [h2]; ring
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (A - B - 2) 4).mp h0'; omega

private lemma two_dvd_of_sq_add_mul_sq {d : ℕ} (hd : d % 4 = 1 ∨ d % 4 = 2) {A B N : ℤ}
    (h : A ^ 2 + (d : ℤ) * B ^ 2 = 4 * N) : 2 ∣ A ∧ 2 ∣ B := by
  have key : ∀ x y w : ZMod 4, (w = 1 ∨ w = 2) → x ^ 2 + w * y ^ 2 = 0 →
      (x = 0 ∨ x = 2) ∧ (y = 0 ∨ y = 2) := by decide
  have hw : (d : ZMod 4) = 1 ∨ (d : ZMod 4) = 2 := by
    rcases hd with h1 | h2
    · left; have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ((d : ℤ) - 1) 4).mpr (by omega)
      push_cast at h0; exact sub_eq_zero.mp h0
    · right; have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ((d : ℤ) - 2) 4).mpr (by omega)
      push_cast at h0; exact sub_eq_zero.mp h0
  have heq0 : (A : ZMod 4) ^ 2 + (d : ZMod 4) * (B : ZMod 4) ^ 2 = 0 := by
    have hc : ((A ^ 2 + (d : ℤ) * B ^ 2 : ℤ) : ZMod 4) = ((4 * N : ℤ) : ZMod 4) := by rw [h]
    push_cast at hc; rw [hc, (by decide : (4 : ZMod 4) = 0)]; ring
  obtain ⟨hA, hB⟩ := key _ _ _ hw heq0
  refine ⟨?_, ?_⟩
  · rcases hA with h0 | h2
    · have := (ZMod.intCast_zmod_eq_zero_iff_dvd A 4).mp h0; omega
    · have h0' : ((A - 2 : ℤ) : ZMod 4) = 0 := by push_cast; rw [h2]; ring
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (A - 2) 4).mp h0'; omega
  · rcases hB with h0 | h2
    · have := (ZMod.intCast_zmod_eq_zero_iff_dvd B 4).mp h0; omega
    · have h0' : ((B - 2 : ℤ) : ZMod 4) = 0 := by push_cast; rw [h2]; ring
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (B - 2) 4).mp h0'; omega

/-- **Algebraic-integer identification for squarefree $d > 0$**: `quadIntSubring d` coincides with
the set of elements of $\mathbb{Q}(i\sqrt{d})$ that are integral over $\mathbb{Z}$. -/
theorem mem_quadIntSubring_iff_mem_adjoin_and_isIntegral {d : ℕ} (hd : 0 < d)
    (hsf : Squarefree d) {z : ℂ} :
    z ∈ quadIntSubring d ↔
      z ∈ IntermediateField.adjoin ℚ {Complex.I * ((Real.sqrt d : ℝ) : ℂ)} ∧ IsIntegral ℤ z := by
  set θ : ℂ := Complex.I * ((Real.sqrt d : ℝ) : ℂ)
  constructor
  · rintro ⟨a, b, rfl⟩
    have hθ_mem : θ ∈ IntermediateField.adjoin ℚ {θ} := IntermediateField.mem_adjoin_simple_self ℚ θ
    have hgen_mem : quadGen d ∈ IntermediateField.adjoin ℚ {θ} := by
      by_cases hd3 : d % 4 = 3
      · rw [quadGen_of_mod_four_eq_three hd3]
        exact div_mem (add_mem (one_mem _) hθ_mem) (ofNat_mem _ 2)
      · rw [quadGen_of_mod_four_ne_three hd3]; exact hθ_mem
    have hintZ : ∀ n : ℤ, IsIntegral ℤ (n : ℂ) := fun n ↦
      ⟨Polynomial.X - Polynomial.C n, Polynomial.monic_X_sub_C n, by simp⟩
    exact ⟨add_mem (intCast_mem _ a) (mul_mem (intCast_mem _ b) hgen_mem),
      (hintZ a).add ((hintZ b).mul (isIntegral_quadGen d))⟩
  · rintro ⟨hzK, hzInt⟩
    let F : IntermediateField ℚ ℂ :=
      { (quadRatSubfield d hd) with algebraMap_mem' := fun q ↦ ⟨q, 0, by simp⟩ }
    have hadj_le : IntermediateField.adjoin ℚ {θ} ≤ F := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]; exact ⟨0, 1, by simp [θ]⟩
    obtain ⟨q₁, q₂, rfl⟩ : ∃ q₁ q₂ : ℚ, z = (q₁ : ℂ) + (q₂ : ℂ) * θ := hadj_le hzK
    have hconjInt : IsIntegral ℤ ((q₁ : ℂ) - (q₂ : ℂ) * θ) := by
      let φ : ℂ →ₐ[ℤ] ℂ := { starRingEnd ℂ with commutes' := fun n ↦ by simp }
      have h1 := IsIntegral.map φ hzInt
      have hθs : (starRingEnd ℂ) θ = -θ := by simp [θ]
      have hconj_eq : φ ((q₁ : ℂ) + (q₂ : ℂ) * θ) = (q₁ : ℂ) - (q₂ : ℂ) * θ := by
        change (starRingEnd ℂ) ((q₁ : ℂ) + (q₂ : ℂ) * θ) = _
        simp [map_add, map_mul, hθs, sub_eq_add_neg]
      rwa [hconj_eq] at h1
    have htrInt : IsIntegral ℤ (((2 * q₁ : ℚ) : ℂ)) :=
      (show ((q₁ : ℂ) + (q₂ : ℂ) * θ) + ((q₁ : ℂ) - (q₂ : ℂ) * θ) = ((2 * q₁ : ℚ) : ℂ) by
        push_cast; ring) ▸ hzInt.add hconjInt
    have hnmInt : IsIntegral ℤ (((q₁ ^ 2 + (d : ℚ) * q₂ ^ 2 : ℚ) : ℂ)) := by
      have heq : ((q₁ : ℂ) + (q₂ : ℂ) * θ) * ((q₁ : ℂ) - (q₂ : ℂ) * θ) =
          ((q₁ ^ 2 + (d : ℚ) * q₂ ^ 2 : ℚ) : ℂ) := by
        push_cast
        calc ((q₁ : ℂ) + (q₂ : ℂ) * θ) * ((q₁ : ℂ) - (q₂ : ℂ) * θ)
            = (q₁ : ℂ) ^ 2 - (q₂ : ℂ) ^ 2 * θ ^ 2 := by ring
          _ = (q₁ : ℂ) ^ 2 + (d : ℂ) * (q₂ : ℂ) ^ 2 := by rw [i_mul_sqrt_sq d]; push_cast; ring
      exact heq ▸ hzInt.mul hconjInt
    obtain ⟨A, hA⟩ := rat_isInt_of_isIntegral_complex htrInt
    obtain ⟨N, hN⟩ := rat_isInt_of_isIntegral_complex hnmInt
    have h2q2 : (d : ℚ) * (2 * q₂) ^ 2 = ((4 * N - A ^ 2 : ℤ) : ℚ) := by
      push_cast; rw [hA, hN]; ring
    have hden : (2 * q₂).den = 1 := den_eq_one_of_squarefree_mul_sq_isInt hsf h2q2
    obtain ⟨B, hB⟩ : ∃ B : ℤ, (B : ℚ) = 2 * q₂ :=
      ⟨(2 * q₂).num, by rw [← Rat.num_div_den (2 * q₂), hden]; simp⟩
    have hABN : A ^ 2 + (d : ℤ) * B ^ 2 = 4 * N := by
      exact_mod_cast (by push_cast; rw [hA, hB, hN]; ring :
        ((A ^ 2 + (d : ℤ) * B ^ 2 : ℤ) : ℚ) = ((4 * N : ℤ) : ℚ))
    have hnot4 : ¬ (4 ∣ d) := fun ⟨m, hm⟩ ↦ by
      have hu := Nat.isUnit_iff.mp (hsf 2 ⟨m, by omega⟩); omega
    have hq1_eq : (q₁ : ℂ) = (A : ℂ) / 2 := by
      rw [show (q₁ : ℚ) = (A : ℚ) / 2 by linarith]; push_cast; rfl
    have hq2_eq : (q₂ : ℂ) = (B : ℂ) / 2 := by
      rw [show (q₂ : ℚ) = (B : ℚ) / 2 by linarith]; push_cast; rfl
    by_cases hd3 : d % 4 = 3
    · obtain ⟨a, ha⟩ := two_dvd_sub_of_sq_add_three_mul_sq hd3 hABN
      have hA_eq : (A : ℂ) = (B : ℂ) + 2 * (a : ℂ) := by
        exact_mod_cast (show A = B + 2 * a by omega)
      exact ⟨a, B, by rw [quadGen_of_mod_four_eq_three hd3, hq1_eq, hq2_eq, hA_eq]; ring⟩
    · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := two_dvd_of_sq_add_mul_sq (by omega) hABN
      have hAC : (A : ℂ) = 2 * (a : ℂ) := by exact_mod_cast ha
      have hBC : (B : ℂ) = 2 * (b : ℂ) := by exact_mod_cast hb
      exact ⟨a, b, by rw [quadGen_of_mod_four_ne_three hd3, hq1_eq, hq2_eq, hAC, hBC]; ring⟩

private lemma quadGen_re_im_of_mod_four_eq_three {d : ℕ} (hd : d % 4 = 3) :
    (quadGen d).re = 1 / 2 ∧ (quadGen d).im = Real.sqrt d / 2 := by
  rw [quadGen_of_mod_four_eq_three hd, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    Complex.div_ofReal_re, Complex.div_ofReal_im]; simp

private lemma quadGen_re_im_of_mod_four_ne_three {d : ℕ} (hd : d % 4 ≠ 3) :
    (quadGen d).re = 0 ∧ (quadGen d).im = Real.sqrt d := by
  rw [quadGen_of_mod_four_ne_three hd]; simp

private lemma norm_sq_quadInt_of_mod_four_eq_three {d : ℕ} (hd : d % 4 = 3) (a b : ℤ) :
    4 * ‖(a : ℂ) + (b : ℂ) * quadGen d‖ ^ 2 =
      ((2 * a + b) ^ 2 + (d : ℤ) * b ^ 2 : ℤ) := by
  obtain ⟨hre, him⟩ := quadGen_re_im_of_mod_four_eq_three hd
  rw [norm_sq_re_im]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, hre, him, zero_mul, sub_zero, add_zero]
  push_cast; linear_combination (b : ℝ) ^ 2 * Real.sq_sqrt (Nat.cast_nonneg d)

private lemma norm_sq_quadInt_of_mod_four_ne_three {d : ℕ} (hd : d % 4 ≠ 3) (a b : ℤ) :
    ‖(a : ℂ) + (b : ℂ) * quadGen d‖ ^ 2 = (a ^ 2 + (d : ℤ) * b ^ 2 : ℤ) := by
  obtain ⟨hre, him⟩ := quadGen_re_im_of_mod_four_ne_three hd
  rw [norm_sq_re_im]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, hre, him, mul_zero, zero_mul, sub_zero, add_zero]
  push_cast; linear_combination (b : ℝ) ^ 2 * Real.sq_sqrt (Nat.cast_nonneg d)

/-- Every element of `quadIntSubring d` has natural-number squared Euclidean norm. -/
theorem exists_nat_eq_norm_sq_of_mem_quadIntSubring {d : ℕ} {z : ℂ} (hz : z ∈ quadIntSubring d) :
    ∃ n : ℕ, ‖z‖ ^ 2 = (n : ℝ) := by
  rcases hz with ⟨a, b, rfl⟩
  have hInt : ∃ m : ℤ, ‖(a : ℂ) + (b : ℂ) * quadGen d‖ ^ 2 = (m : ℝ) := by
    by_cases hd : d % 4 = 3
    · obtain ⟨k, hk, _⟩ := quadGen_sq_of_mod_four_eq_three hd
      refine ⟨a ^ 2 + a * b + k * b ^ 2, ?_⟩
      have h4 := norm_sq_quadInt_of_mod_four_eq_three hd a b
      have h4R : (4 : ℝ) * ((a ^ 2 + a * b + k * b ^ 2 : ℤ) : ℝ) =
          (((2 * a + b) ^ 2 + (d : ℤ) * b ^ 2 : ℤ) : ℝ) := by
        exact_mod_cast (by linear_combination b ^ 2 * hk :
          4 * (a ^ 2 + a * b + k * b ^ 2) = (2 * a + b) ^ 2 + (d : ℤ) * b ^ 2)
      linarith
    · exact ⟨a ^ 2 + (d : ℤ) * b ^ 2, norm_sq_quadInt_of_mod_four_ne_three hd a b⟩
  obtain ⟨m, hm⟩ := hInt
  have hm0 : 0 ≤ m := by exact_mod_cast (hm ▸ sq_nonneg _ : (0 : ℝ) ≤ (m : ℝ))
  exact ⟨m.toNat, hm.trans (by exact_mod_cast (Int.toNat_of_nonneg hm0).symm)⟩

/-- Every nonzero element of `quadIntSubring d` satisfies $1 \le \|z\|^2$. -/
theorem one_le_norm_sq_of_mem_quadIntSubring {d : ℕ} {z : ℂ} (hz : z ∈ quadIntSubring d)
    (hne : z ≠ 0) : 1 ≤ ‖z‖ ^ 2 := by
  obtain ⟨n, hn⟩ := exists_nat_eq_norm_sq_of_mem_quadIntSubring hz
  have hn0 : 0 < n := Nat.cast_pos.mp (hn ▸ sq_pos_of_pos (norm_pos_iff.mpr hne))
  rw [hn]; exact_mod_cast (by omega : 1 ≤ n)

/-- Every nonzero element of `quadIntSubring d` satisfies $1 \le \|z\|$. -/
theorem one_le_norm_of_mem_quadIntSubring {d : ℕ} {z : ℂ} (hz : z ∈ quadIntSubring d)
    (hne : z ≠ 0) : 1 ≤ ‖z‖ := by
  nlinarith [one_le_norm_sq_of_mem_quadIntSubring hz hne, norm_nonneg z]

/-- An element of `quadIntSubring d` is a ring unit if and only if its complex modulus is $1$. -/
theorem isUnit_quadIntSubring_iff_norm_eq_one {d : ℕ} (x : quadIntSubring d) :
    IsUnit x ↔ ‖(x : ℂ)‖ = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    let v : quadIntSubring d := ↑u⁻¹
    have hmul : ((u : quadIntSubring d) : ℂ) * (v : ℂ) = 1 := by exact_mod_cast u.mul_inv
    have hnm : ‖((u : quadIntSubring d) : ℂ)‖ * ‖(v : ℂ)‖ = 1 := by
      simpa [norm_mul] using congrArg norm hmul
    nlinarith [one_le_norm_of_mem_quadIntSubring (u : quadIntSubring d).property
      (fun h ↦ by simp [h] at hmul),
      one_le_norm_of_mem_quadIntSubring v.property (fun h ↦ by simp [h] at hmul)]
  · intro hn
    let y : quadIntSubring d := ⟨star (x : ℂ), star_mem_quadIntSubring x.property⟩
    have hxy : x * y = 1 := Subtype.ext <| by
      change (x : ℂ) * star (x : ℂ) = 1
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn, one_pow,
        Complex.ofReal_one]
    exact ⟨⟨x, y, hxy, mul_comm x y ▸ hxy⟩, rfl⟩

/-- For $d \ge 2$ with $d \ne 3$ (i.e., $d = 2$ or $d \ge 4$), the only elements of
`quadIntSubring d` of unit modulus are $\pm 1$. -/
theorem eq_one_or_neg_one_of_mem_quadIntSubring_of_norm_eq_one {d : ℕ} (hd2 : 2 ≤ d)
    (hd3 : d ≠ 3) {z : ℂ} (hz : z ∈ quadIntSubring d) (hn : ‖z‖ = 1) :
    z = 1 ∨ z = -1 := by
  rcases hz with ⟨a, b, rfl⟩
  have hn2 : ‖(a : ℂ) + (b : ℂ) * quadGen d‖ ^ 2 = 1 := by rw [hn, one_pow]
  by_cases hmod : d % 4 = 3
  · have hd7 : (7 : ℤ) ≤ (d : ℤ) := by omega
    have h4R := norm_sq_quadInt_of_mod_four_eq_three hmod a b
    rw [hn2, mul_one] at h4R
    have h4Z : (2 * a + b) ^ 2 + (d : ℤ) * b ^ 2 = 4 := by exact_mod_cast h4R.symm
    have hb0 : b = 0 := by
      by_contra hb_ne
      have hbsq : 1 ≤ b ^ 2 := by have := sq_pos_of_ne_zero hb_ne; omega
      nlinarith [sq_nonneg (2 * a + b)]
    subst hb0; rcases sq_eq_one_iff.mp (by nlinarith : a ^ 2 = 1) with rfl | rfl <;> simp
  · have hd2Z : (2 : ℤ) ≤ (d : ℤ) := by omega
    have hR := norm_sq_quadInt_of_mod_four_ne_three hmod a b
    rw [hn2] at hR
    have hZ : a ^ 2 + (d : ℤ) * b ^ 2 = 1 := by exact_mod_cast hR.symm
    have hb0 : b = 0 := by
      by_contra hb_ne
      have hbsq : 1 ≤ b ^ 2 := by have := sq_pos_of_ne_zero hb_ne; omega
      nlinarith [sq_nonneg a, hd2Z]
    subst hb0; rcases sq_eq_one_iff.mp (by linarith : a ^ 2 = 1) with rfl | rfl <;> simp

/-- Classification of units in $\mathcal{O}_1 = \mathbb{Z}[i]$: an element of `quadIntSubring 1`
is a unit if and only if its complex value is $\pm 1$ or $\pm i$. -/
theorem isUnit_quadIntSubring_one_iff (x : quadIntSubring 1) :
    IsUnit x ↔
      (x : ℂ) = 1 ∨ (x : ℂ) = -1 ∨ (x : ℂ) = Complex.I ∨ (x : ℂ) = -Complex.I := by
  rw [isUnit_quadIntSubring_iff_norm_eq_one]
  refine ⟨fun hn ↦ ?_, ?_⟩
  · obtain ⟨a, b, hx⟩ := x.property
    have hgen : quadGen 1 = Complex.I := by
      rw [quadGen_of_mod_four_ne_three (by decide)]; simp
    have hn2 : ‖(a : ℂ) + (b : ℂ) * quadGen 1‖ ^ 2 = 1 := by rw [← hx, hn, one_pow]
    have hR := norm_sq_quadInt_of_mod_four_ne_three (d := 1) (by decide) a b
    rw [hn2] at hR
    have hZ : a ^ 2 + b ^ 2 = 1 := by
      exact_mod_cast (by simpa using hR.symm : ((a ^ 2 + b ^ 2 : ℤ) : ℝ) = 1)
    by_cases hb0 : b = 0
    · subst hb0
      rcases sq_eq_one_iff.mp (by linarith : a ^ 2 = 1) with rfl | rfl
      · exact Or.inl (by simp [hx])
      · exact Or.inr (Or.inl (by simp [hx]))
    · have hbsq : 1 ≤ b ^ 2 := by have := sq_pos_of_ne_zero hb0; omega
      have ha0 : a = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg a] : a ^ 2 = 0)
      subst ha0
      rcases sq_eq_one_iff.mp (by linarith : b ^ 2 = 1) with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl (by simp [hx, hgen])))
      · exact Or.inr (Or.inr (Or.inr (by simp [hx, hgen])))
  · rintro (h | h | h | h) <;> simp [h]

/-- Classification of units in $\mathcal{O}_3 = \mathbb{Z}[\omega_3]$: an element of
`quadIntSubring 3` is a unit if and only if its complex value is one of the six sixth roots of
unity $\pm 1, \pm \xi_3, \pm \xi_3^2$. -/
theorem isUnit_quadIntSubring_three_iff (x : quadIntSubring 3) :
    IsUnit x ↔
      (x : ℂ) = 1 ∨ (x : ℂ) = -1 ∨ (x : ℂ) = quadGen 3 ∨ (x : ℂ) = -quadGen 3 ∨
        (x : ℂ) = quadGen 3 ^ 2 ∨ (x : ℂ) = -(quadGen 3 ^ 2) := by
  rw [isUnit_quadIntSubring_iff_norm_eq_one]
  have hsq_gen : quadGen 3 ^ 2 = quadGen 3 - 1 := by
    obtain ⟨k, hk, hsq⟩ := quadGen_sq_of_mod_four_eq_three (d := 3) (by decide)
    have hk1 : k = 1 := by omega
    simpa [hk1] using hsq
  have hnorm_gen : ‖quadGen 3‖ = 1 := by
    have h4 := norm_sq_quadInt_of_mod_four_eq_three (d := 3) (by decide) 0 1
    have h1 : ‖quadGen 3‖ ^ 2 = 1 := by
      have h4' : 4 * ‖quadGen 3‖ ^ 2 = 4 := by simpa using h4
      linarith
    nlinarith [norm_nonneg (quadGen 3)]
  refine ⟨fun hn ↦ ?_, ?_⟩
  · obtain ⟨a, b, hx⟩ := x.property
    have hn2 : ‖(a : ℂ) + (b : ℂ) * quadGen 3‖ ^ 2 = 1 := by rw [← hx, hn, one_pow]
    have h4R := norm_sq_quadInt_of_mod_four_eq_three (d := 3) (by decide) a b
    rw [hn2, mul_one] at h4R
    have h4Z : (2 * a + b) ^ 2 + 3 * b ^ 2 = 4 := by exact_mod_cast h4R.symm
    by_cases hb0 : b = 0
    · subst hb0
      rcases sq_eq_one_iff.mp (by nlinarith : a ^ 2 = 1) with rfl | rfl
      · exact Or.inl (by simp [hx])
      · exact Or.inr (Or.inl (by simp [hx]))
    · have hbsq1 : 1 ≤ b ^ 2 := by have := sq_pos_of_ne_zero hb0; omega
      have hbsq : b ^ 2 = 1 := by nlinarith [sq_nonneg (2 * a + b)]
      rcases sq_eq_one_iff.mp hbsq with rfl | rfl
      · rcases sq_eq_one_iff.mp (by linarith : (2 * a + 1) ^ 2 = 1) with ha | ha
        · have ha0 : a = 0 := by omega
          subst ha0; exact Or.inr (Or.inr (Or.inl (by simp [hx])))
        · have ham1 : a = -1 := by omega
          subst ham1
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hx, hsq_gen]; push_cast; ring)))))
      · rcases sq_eq_one_iff.mp (by linarith : (2 * a + -1) ^ 2 = 1) with ha | ha
        · have ha1 : a = 1 := by omega
          subst ha1
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [hx, hsq_gen]; push_cast; ring)))))
        · have ha0 : a = 0 := by omega
          subst ha0; exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [hx]))))
  · rintro (h | h | h | h | h | h) <;> simp [h, hnorm_gen]

/-- For $d \ge 2$ with $d \ne 3$ (i.e., $d = 2$ or $d \ge 4$), an element of `quadIntSubring d`
is a unit if and only if its complex value is $\pm 1$. -/
theorem isUnit_quadIntSubring_iff_of_two_le_of_ne_three {d : ℕ} (hd2 : 2 ≤ d) (hd3 : d ≠ 3)
    (x : quadIntSubring d) :
    IsUnit x ↔ (x : ℂ) = 1 ∨ (x : ℂ) = -1 := by
  rw [isUnit_quadIntSubring_iff_norm_eq_one]
  exact ⟨eq_one_or_neg_one_of_mem_quadIntSubring_of_norm_eq_one hd2 hd3 x.property,
    by rintro (h | h) <;> simp [h]⟩

end QuadIntSubring

/-! ### 2. Picard Modular Group `PicardModularGroup d` and Cusp Stabilizer `picardStabInf d` -/

section PicardModularGroup

private lemma I0_entry (i j : Fin 3) :
    U21.mat I0 i j = if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1
      else if i = 1 ∧ j = 1 then -1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Subgroup $\mathrm{U}(2, 1; \mathcal{O}_d) \le \mathrm{U}(2, 1)$ consisting of unitary matrices
whose entries lie in `quadIntSubring d`. -/
@[expose] noncomputable def U21O (d : ℕ) : Subgroup U21 where
  carrier := { M : U21 | ∀ i j : Fin 3, U21.mat M i j ∈ quadIntSubring d }
  one_mem' i j := by rw [U21.mat_one, Matrix.one_apply]; split_ifs <;> simp [one_mem, zero_mem]
  mul_mem' {A B} hA hB i j := by
    rw [U21.mat_mul, Matrix.mul_apply, Fin.sum_univ_three]
    exact add_mem (add_mem (mul_mem (hA i 0) (hB 0 j)) (mul_mem (hA i 1) (hB 1 j)))
      (mul_mem (hA i 2) (hB 2 j))
  inv_mem' {A} hA i j := by
    rw [U21.inv_val_eq]
    fin_cases i <;> fin_cases j <;>
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, J21_apply]
        using star_mem_quadIntSubring (hA _ _)

theorem U21O_def (d : ℕ) :
    (U21O d : Set U21) = { M : U21 | ∀ i j : Fin 3, U21.mat M i j ∈ quadIntSubring d } := rfl

@[grind =] theorem mem_U21O_iff {d : ℕ} {M : U21} :
    M ∈ U21O d ↔ ∀ i j : Fin 3, U21.mat M i j ∈ quadIntSubring d := Iff.rfl

/-- The standard inversion `I0` belongs to `U21O d` for every $d$. -/
theorem I0_mem_U21O (d : ℕ) : I0 ∈ U21O d := fun i j ↦ by
  rw [I0_entry]; fin_cases i <;> fin_cases j <;> simp [one_mem, zero_mem]

/-- The Picard modular group $\Gamma_d = \mathrm{PU}(2, 1; \mathcal{O}_d) \le \mathrm{PU}(2, 1)$,
defined as the image of `U21O d` under `PU21.mk`. -/
@[expose] noncomputable def PicardModularGroup (d : ℕ) : Subgroup PU21 := (U21O d).map PU21.mk

theorem PicardModularGroup_def (d : ℕ) : PicardModularGroup d = (U21O d).map PU21.mk := rfl

@[grind =] theorem mem_picardModularGroup_iff {d : ℕ} {G : PU21} :
    G ∈ PicardModularGroup d ↔ ∃ M ∈ U21O d, PU21.mk M = G := Subgroup.mem_map

/-- The projective inversion `PU21.mk I0` belongs to `PicardModularGroup d`. -/
theorem mk_I0_mem_picardModularGroup (d : ℕ) : PU21.mk I0 ∈ PicardModularGroup d :=
  ⟨I0, I0_mem_U21O d, rfl⟩

/-- Stabilizer $(\Gamma_d)_\infty = \{ G \in \Gamma_d \mid G \cdot q_\infty = q_\infty \}$ of the
cusp $q_\infty$ in `PicardModularGroup d`. -/
@[expose] noncomputable def picardStabInf (d : ℕ) : Subgroup PU21 where
  carrier := { G : PU21 | G ∈ PicardModularGroup d ∧ G • qInf = qInf }
  one_mem' := ⟨one_mem _, one_smul _ _⟩
  mul_mem' {A B} hA hB := ⟨mul_mem hA.1 hB.1, by rw [mul_smul, hB.2, hA.2]⟩
  inv_mem' {A} hA := ⟨inv_mem hA.1, by simpa [inv_smul_smul] using (congrArg (A⁻¹ • ·) hA.2).symm⟩

theorem picardStabInf_def (d : ℕ) :
    (picardStabInf d : Set PU21) = { G : PU21 | G ∈ PicardModularGroup d ∧ G • qInf = qInf } := rfl

@[simp, grind =] theorem mem_picardStabInf_iff {d : ℕ} {G : PU21} :
    G ∈ picardStabInf d ↔ G ∈ PicardModularGroup d ∧ G • qInf = qInf := Iff.rfl

private lemma scalar_mem_U21O_of_coe_mem {d : ℕ} {u : Circle}
    (hu : (u : ℂ) ∈ quadIntSubring d) : U21.scalar u ∈ U21O d := fun i j ↦ by
  rw [U21.scalar_apply]; split_ifs; exacts [hu, zero_mem _]

private lemma exists_isomHeisMat_mem_U21O_of_mem_picardStabInf {d : ℕ} {G : PU21}
    (hG : G ∈ picardStabInf d) :
    ∃ (u : Circle) (h : Heisenberg), isomHeisMat u h ∈ U21O d ∧ PU21.mk (isomHeisMat u h) = G := by
  rcases hG with ⟨⟨M, hMO, rfl⟩, hfix⟩
  have hmk : Projectivization.mk ℂ (U21.mat M *ᵥ qInfVec) (U21.mulVec_ne_zero M qInfVec_ne_zero) =
      Projectivization.mk ℂ qInfVec qInfVec_ne_zero := by
    simpa [qInf_def] using congrArg Subtype.val hfix
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hmk
  have hM10 : U21.mat M 1 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, qInfVec_def] using (congrFun hc 1).symm
  have hM20 : U21.mat M 2 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, qInfVec_def] using (congrFun hc 2).symm
  have hunit02 : (starRingEnd ℂ) (U21.mat M 0 0) * U21.mat M 2 2 = 1 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, J21_apply,
      hM10, hM20] using congrFun (congrFun (U21.conjTranspose_mul_J21_mul M) 0) 2
  let x₀ : quadIntSubring d := ⟨star (U21.mat M 0 0), star_mem_quadIntSubring (hMO 0 0)⟩
  let y₀ : quadIntSubring d := ⟨U21.mat M 2 2, hMO 2 2⟩
  have hxy : x₀ * y₀ = 1 := Subtype.ext hunit02
  have hnorm00 : ‖star (U21.mat M 0 0)‖ = 1 :=
    (isUnit_quadIntSubring_iff_norm_eq_one x₀).mp ⟨⟨x₀, y₀, hxy, mul_comm x₀ y₀ ▸ hxy⟩, rfl⟩
  let phase : Circle := ⟨star (U21.mat M 0 0), mem_sphere_zero_iff_norm.mpr hnorm00⟩
  let K : U21 := M * U21.scalar phase
  have hKO : K ∈ U21O d :=
    mul_mem hMO (scalar_mem_U21O_of_coe_mem (star_mem_quadIntSubring (hMO 0 0)))
  have hMK : PU21.mk K = PU21.mk M := (PU21.mk_eq_mk_iff.mpr ⟨phase, rfl⟩).symm
  have hK00 : U21.mat K 0 0 = 1 := by
    rw [U21.mat_mul, U21.scalar_def, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply,
      smul_eq_mul]
    change star (U21.mat M 0 0) * U21.mat M 0 0 = 1
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      show ‖U21.mat M 0 0‖ = 1 by simpa using hnorm00, one_pow, Complex.ofReal_one]
  have hK10 : U21.mat K 1 0 = 0 := by simp [K, U21.mat_mul, U21.scalar_def, hM10]
  have hK20 : U21.mat K 2 0 = 0 := by simp [K, U21.mat_mul, U21.scalar_def, hM20]
  have hKunit := U21.conjTranspose_mul_J21_mul K
  have hK21 : U21.mat K 2 1 = 0 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, J21_apply,
      hK00, hK10, hK20] using congrFun (congrFun hKunit 0) 1
  have hK22 : U21.mat K 2 2 = 1 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, J21_apply,
      hK00, hK10, hK20] using congrFun (congrFun hKunit 0) 2
  have hK11_norm : ‖U21.mat K 1 1‖ = 1 := by
    have h : (starRingEnd ℂ) (U21.mat K 1 1) * U21.mat K 1 1 = 1 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, J21_apply, hK21]
        using congrFun (congrFun hKunit 1) 1
    have hre := congrArg Complex.re h
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re, Complex.one_re]
      at hre
    nlinarith [norm_nonneg (U21.mat K 1 1)]
  let u : Circle := ⟨U21.mat K 1 1, mem_sphere_zero_iff_norm.mpr hK11_norm⟩
  let ζ : ℂ := U21.mat K 1 2
  let t : ℝ := 2 * (U21.mat K 0 2).im
  have hK01 : U21.mat K 0 1 = -(u : ℂ) * star ζ := by
    have h : (starRingEnd ℂ) (U21.mat K 1 1) * U21.mat K 1 2 + (starRingEnd ℂ) (U21.mat K 0 1) =
        0 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, J21_apply, hK21,
        hK22] using congrFun (congrFun hKunit 1) 2
    have hstar := congrArg (starRingEnd ℂ) h
    simp only [map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, map_zero] at hstar
    change (U21.mat K 1 1) * star ζ + U21.mat K 0 1 = 0 at hstar; linear_combination hstar
  have hK02_re : (U21.mat K 0 2).re = -(‖ζ‖ ^ 2) / 2 := by
    have h : U21.mat K 0 2 + (starRingEnd ℂ) ζ * ζ + (starRingEnd ℂ) (U21.mat K 0 2) = 0 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, J21_apply, hK22, ζ]
        using congrFun (congrFun hKunit 2) 2
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at hre
    have hnorm : ((starRingEnd ℂ) ζ * ζ).re = ‖ζ‖ ^ 2 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hnorm] at hre; linarith
  have hK02 : U21.mat K 0 2 = (-((‖ζ‖ ^ 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) / 2 := by
    apply Complex.ext
    · rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
      simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, hK02_re]; ring
    · rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im]
      simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, t]; ring
  have hKeq : isomHeisMat u ⟨ζ, t⟩ = K := by
    apply Subtype.ext; apply Units.ext
    change U21.mat (isomHeisMat u ⟨ζ, t⟩) = U21.mat K
    rw [isomHeisMat_mat]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [hK00, hK01, hK02, hK10, hK20, hK21, hK22, u, ζ]
  exact ⟨u, ⟨ζ, t⟩, hKeq ▸ hKO, hKeq ▸ hMK⟩

/-- Every element of `picardStabInf d` lies in `IsomHeisenberg` (there are no nontrivial parabolic
dilations in $\Gamma_d$). -/
theorem picardStabInf_le_isomHeisenberg (d : ℕ) : picardStabInf d ≤ IsomHeisenberg := fun _ hG ↦ by
  obtain ⟨u, h, _, heq⟩ := exists_isomHeisMat_mem_U21O_of_mem_picardStabInf hG
  exact ⟨u, h, heq.symm⟩

/-- For `(u, h)`, the projective Heisenberg isometry `PU21.mk (isomHeisMat u h)` belongs to
`picardStabInf d` if and only if its canonical matrix `isomHeisMat u h` belongs to `U21O d`. -/
theorem mem_picardStabInf_isomHeisMat_iff {d : ℕ} {u : Circle} {h : Heisenberg} :
    PU21.mk (isomHeisMat u h) ∈ picardStabInf d ↔ isomHeisMat u h ∈ U21O d := by
  refine ⟨fun hmem ↦ ?_, fun hO ↦ ⟨⟨isomHeisMat u h, hO, rfl⟩,
    by simpa using IsomHeisenberg_smul_qInf (IsomHeisenberg.mk u h)⟩⟩
  obtain ⟨u', h', hO, heq⟩ := exists_isomHeisMat_mem_U21O_of_mem_picardStabInf hmem
  obtain ⟨rfl, rfl⟩ := mk_isomHeisMat_inj heq; exact hO

/-- Canonical matrix lift integrality for `S : IsomHeisenberg` lying in `picardStabInf d`. -/
theorem isomHeisMat_mem_U21O_of_mem_picardStabInf {d : ℕ} {S : IsomHeisenberg}
    (hS : (S : PU21) ∈ picardStabInf d) :
    isomHeisMat (IsomHeisenberg.rotParam S) (IsomHeisenberg.transParam S) ∈ U21O d := by
  rw [IsomHeisenberg.coe_eq_mk S] at hS
  exact mem_picardStabInf_isomHeisMat_iff.mp hS

private lemma isomHeisMat_mem_U21O_iff {d : ℕ} {u : Circle} {h : Heisenberg} :
    isomHeisMat u h ∈ U21O d ↔
      (u : ℂ) ∈ quadIntSubring d ∧
        h.zeta ∈ quadIntSubring d ∧
        (-((‖h.zeta‖ ^ 2 : ℝ) : ℂ) + Complex.I * (h.t : ℂ)) / 2 ∈ quadIntSubring d := by
  refine ⟨fun hO ↦ ?_, fun ⟨hu, hz, h02⟩ i j ↦ ?_⟩
  · have h11 := hO 1 1; have h12 := hO 1 2; have h02 := hO 0 2
    rw [isomHeisMat_mat] at h11 h12 h02; exact ⟨h11, h12, h02⟩
  · rw [isomHeisMat_mat]; fin_cases i <;> fin_cases j
    · exact one_mem _
    · exact mul_mem (neg_mem hu) (star_mem_quadIntSubring hz)
    · exact h02
    · exact zero_mem _
    · exact hu
    · exact hz
    · exact zero_mem _
    · exact zero_mem _
    · exact one_mem _

end PicardModularGroup

/-! ### 3. Lattice Euclidean Isometries `IsomQuadInt d` and Exact Sequence of `picardStabInf d` -/

section CuspExactSequence

/-- Subgroup $\mathrm{Isom}(\mathcal{O}_d) \le \mathrm{Isom}^+(\mathbb{C})$ of Euclidean isometries
whose rotation and translation entries belong to `quadIntSubring d`. -/
@[expose] noncomputable def IsomQuadInt (d : ℕ) : Subgroup IsomC where
  carrier := { A : IsomC | A.val.val 0 0 ∈ quadIntSubring d ∧ A.val.val 0 1 ∈ quadIntSubring d }
  one_mem' := ⟨one_mem _, zero_mem _⟩
  mul_mem' {A B} hA hB := ⟨by
    change (A.val.val * B.val.val) 0 0 ∈ quadIntSubring d
    simp [Matrix.mul_apply, Fin.sum_univ_two, B.property.1, mul_mem hA.1 hB.1],
    by
    change (A.val.val * B.val.val) 0 1 ∈ quadIntSubring d
    simp [Matrix.mul_apply, Fin.sum_univ_two, B.property.2.1, add_mem (mul_mem hA.1 hB.2) hA.2]⟩
  inv_mem' {A} hA := by
    let B : IsomC := A⁻¹
    have hmul : A.val.val * B.val.val = 1 := congrArg Units.val (mul_inv_cancel A.val)
    have h00_mul : A.val.val 0 0 * B.val.val 0 0 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, B.property.1] using congrFun (congrFun hmul 0) 0
    have hinv00_eq : B.val.val 0 0 = star (A.val.val 0 0) := by
      have hconj : A.val.val 0 0 * star (A.val.val 0 0) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, A.property.2.2, one_pow,
          Complex.ofReal_one]
      exact mul_left_cancel₀ (fun h ↦ by simp [h] at h00_mul) (h00_mul.trans hconj.symm)
    have h01_mul : A.val.val 0 0 * B.val.val 0 1 + A.val.val 0 1 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, B.property.2.1] using congrFun (congrFun hmul 0) 1
    have hinv01_eq : B.val.val 0 1 = -star (A.val.val 0 0) * A.val.val 0 1 := by
      have h1 := congrArg (star (A.val.val 0 0) * ·) h01_mul
      have hconj' : star (A.val.val 0 0) * A.val.val 0 0 = 1 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, A.property.2.2,
          one_pow, Complex.ofReal_one]
      simp only [mul_add, ← mul_assoc, hconj', one_mul, mul_zero] at h1; linear_combination h1
    exact ⟨hinv00_eq ▸ star_mem_quadIntSubring hA.1,
      hinv01_eq ▸ mul_mem (neg_mem (star_mem_quadIntSubring hA.1)) hA.2⟩

theorem IsomQuadInt_def (d : ℕ) :
    (IsomQuadInt d : Set IsomC) =
      { A : IsomC | A.val.val 0 0 ∈ quadIntSubring d ∧ A.val.val 0 1 ∈ quadIntSubring d } := rfl

@[simp, grind =] theorem mem_IsomQuadInt_iff {d : ℕ} {A : IsomC} :
    A ∈ IsomQuadInt d ↔ A.val.val 0 0 ∈ quadIntSubring d ∧ A.val.val 0 1 ∈ quadIntSubring d :=
        Iff.rfl

/-- Inclusion homomorphism `picardStabInf d →* IsomHeisenberg` induced by
`picardStabInf_le_isomHeisenberg`. -/
@[expose] noncomputable def picardStabInfToIsomHeis (d : ℕ) : picardStabInf d →* IsomHeisenberg :=
  Subgroup.inclusion (picardStabInf_le_isomHeisenberg d)

theorem picardStabInfToIsomHeis_def (d : ℕ) :
    picardStabInfToIsomHeis d = Subgroup.inclusion (picardStabInf_le_isomHeisenberg d) := rfl

@[simp, grind =] theorem coe_picardStabInfToIsomHeis (d : ℕ) (G : picardStabInf d) :
    ((picardStabInfToIsomHeis d G : IsomHeisenberg) : PU21) = (G : PU21) := rfl

/-- Restricted horizontal projection $\Pi_* : (\Gamma_d)_\infty \to \mathrm{Isom}^+(\mathbb{C})$. -/
@[expose] noncomputable def picardPiStar (d : ℕ) : picardStabInf d →* IsomC :=
  piStar.comp (picardStabInfToIsomHeis d)

theorem picardPiStar_def (d : ℕ) : picardPiStar d = piStar.comp (picardStabInfToIsomHeis d) := rfl

@[simp, grind =] theorem picardPiStar_apply (d : ℕ) (G : picardStabInf d) :
    picardPiStar d G = piStar (picardStabInfToIsomHeis d G) := rfl

/-- The image of `picardPiStar d` is contained in `IsomQuadInt d`. -/
theorem picardPiStar_range_le_isomQuadInt (d : ℕ) :
    (picardPiStar d).range ≤ IsomQuadInt d := by
  rintro A ⟨G, rfl⟩
  let S : IsomHeisenberg := picardStabInfToIsomHeis d G
  obtain ⟨hu, hz, _⟩ := isomHeisMat_mem_U21O_iff.mp
    (isomHeisMat_mem_U21O_of_mem_picardStabInf (S := S) G.property)
  have hpi : picardPiStar d G =
      IsomC.mk (IsomHeisenberg.rotParam S) (IsomHeisenberg.transParam S).zeta := by
    rw [picardPiStar_apply]; change piStar S = _
    conv_lhs => rw [← IsomHeisenberg.mk_rotParam_transParam S]
    exact piStar_mk _ _
  rw [hpi, mem_IsomQuadInt_iff, IsomC.mk_apply_zero_zero, IsomC.mk_apply_zero_one]; exact ⟨hu, hz⟩

private lemma vertical_half_mem_quadIntSubring_iff {d : ℕ} {t : ℝ} :
    (Complex.I * (t : ℂ)) / 2 ∈ quadIntSubring d ↔ ∃ k : ℤ, t = (k : ℝ) * (2 * Real.sqrt d) := by
  constructor
  · rintro ⟨a, b, hab⟩
    have hre := congrArg Complex.re hab; have him := congrArg Complex.im hab
    have hlre : ((Complex.I * (t : ℂ)) / 2).re = 0 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]; simp
    have hlim : ((Complex.I * (t : ℂ)) / 2).im = t / 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im]; simp
    by_cases hd3 : d % 4 = 3
    · obtain ⟨gre, gim⟩ := quadGen_re_im_of_mod_four_eq_three hd3
      simp only [hlre, hlim, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.intCast_re, Complex.intCast_im, gre, gim, zero_mul, sub_zero, add_zero] at hre him
      have hbZ : 2 * a + b = 0 := by
        exact_mod_cast (by push_cast; linarith : ((2 * a + b : ℤ) : ℝ) = 0)
      have hbR : (b : ℝ) = 2 * ((-a : ℤ) : ℝ) := by exact_mod_cast (by omega : b = 2 * (-a))
      exact ⟨-a, by rw [hbR] at him; linarith⟩
    · obtain ⟨gre, gim⟩ := quadGen_re_im_of_mod_four_ne_three hd3
      simp only [hlre, hlim, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.intCast_re, Complex.intCast_im, gre, gim, mul_zero, zero_mul, sub_zero,
        add_zero] at hre him
      exact ⟨b, by linarith⟩
  · rintro ⟨k, rfl⟩
    by_cases hd3 : d % 4 = 3
    · exact ⟨-k, 2 * k, by rw [quadGen_of_mod_four_eq_three hd3]; push_cast; ring⟩
    · exact ⟨0, k, by rw [quadGen_of_mod_four_ne_three hd3]; push_cast; ring⟩

/-- Kernel characterization of `picardPiStar d`: elements of the kernel are precisely vertical
translations by integer multiples of $2\sqrt{d}$. -/
theorem mem_ker_picardPiStar_iff {d : ℕ} (G : picardStabInf d) :
    G ∈ (picardPiStar d).ker ↔
      ∃ k : ℤ, (G : PU21) = PU21.mk (heisenbergTrans ⟨0, (k : ℝ) * (2 * Real.sqrt d)⟩) := by
  rw [MonoidHom.mem_ker, picardPiStar_apply, ← MonoidHom.mem_ker, mem_ker_piStar_iff]
  refine ⟨?_, fun ⟨k, hk⟩ ↦ ⟨(k : ℝ) * (2 * Real.sqrt d), hk⟩⟩
  rintro ⟨t, ht⟩
  have hmem : PU21.mk (isomHeisMat 1 ⟨0, t⟩) ∈ picardStabInf d := by
    have heq : PU21.mk (isomHeisMat 1 ⟨0, t⟩) = (G : PU21) := by
      rw [isomHeisMat_def, map_one, mul_one, ← ht]; rfl
    exact heq ▸ G.property
  obtain ⟨_, _, h02⟩ := isomHeisMat_mem_U21O_iff.mp (mem_picardStabInf_isomHeisMat_iff.mp hmem)
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Complex.ofReal_zero, neg_zero, zero_add] at h02
  obtain ⟨k, rfl⟩ := vertical_half_mem_quadIntSubring_iff.mp h02
  exact ⟨k, ht⟩

/-- Canonical group isomorphism `Multiplicative ℤ ≃* (picardPiStar d).ker` sending
$k \in \mathbb{Z}$ to the vertical Heisenberg translation by $2 k \sqrt{d}$. -/
@[expose] noncomputable def kerPicardPiStarMulEquiv {d : ℕ} (hd : 0 < d) :
    Multiplicative ℤ ≃* (picardPiStar d).ker := by
  have mkO : ∀ k : ℤ, isomHeisMat 1 ⟨0, (k : ℝ) * (2 * Real.sqrt d)⟩ ∈ U21O d := fun k ↦ by
    intro i j; rw [isomHeisMat_mat]; fin_cases i <;> fin_cases j
    · exact one_mem _
    · simp [zero_mem]
    · simp only [Matrix.of_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, Complex.ofReal_zero, neg_zero, zero_add]
      by_cases hd3 : d % 4 = 3
      · exact ⟨-k, 2 * k, by rw [quadGen_of_mod_four_eq_three hd3]; push_cast; ring⟩
      · exact ⟨0, k, by rw [quadGen_of_mod_four_ne_three hd3]; push_cast; ring⟩
    · exact zero_mem _
    · exact one_mem _
    · exact zero_mem _
    · exact zero_mem _
    · exact zero_mem _
    · exact one_mem _
  let mkElem : ℤ → (picardPiStar d).ker := fun k ↦
    let t : ℝ := (k : ℝ) * (2 * Real.sqrt d)
    let G : picardStabInf d := ⟨PU21.mk (isomHeisMat 1 ⟨0, t⟩),
      mem_picardStabInf_isomHeisMat_iff.mpr (mkO k)⟩
    ⟨G, (mem_ker_picardPiStar_iff G).mpr ⟨k, by
      change PU21.mk (isomHeisMat 1 ⟨0, t⟩) = PU21.mk (heisenbergTrans ⟨0, t⟩)
      rw [isomHeisMat_def, map_one, mul_one]⟩⟩
  let hom : Multiplicative ℤ →* (picardPiStar d).ker :=
    { toFun := fun x ↦ mkElem (Multiplicative.toAdd x)
      map_one' := by
        apply Subtype.ext; apply Subtype.ext
        change PU21.mk (isomHeisMat 1 ⟨0, ((0 : ℤ) : ℝ) * (2 * Real.sqrt d)⟩) = 1
        rw [Int.cast_zero, zero_mul, isomHeisMat_def, map_one, mul_one]
        exact map_one PU21.mk ▸ congrArg PU21.mk (map_one heisenbergTrans)
      map_mul' := fun x y ↦ by
        apply Subtype.ext; apply Subtype.ext
        let a : ℤ := Multiplicative.toAdd x
        let b : ℤ := Multiplicative.toAdd y
        change PU21.mk (isomHeisMat 1 ⟨0, ((a + b : ℤ) : ℝ) * (2 * Real.sqrt d)⟩) =
          PU21.mk (isomHeisMat 1 ⟨0, (a : ℝ) * (2 * Real.sqrt d)⟩) *
            PU21.mk (isomHeisMat 1 ⟨0, (b : ℝ) * (2 * Real.sqrt d)⟩)
        rw [← map_mul, isomHeisMat_mul, mul_one]
        congr 2; apply Heisenberg.ext <;> simp [Heisenberg.t_mul, add_mul] }
  refine MulEquiv.ofBijective hom ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
  · have hsqrt_ne : 2 * Real.sqrt d ≠ 0 :=
      mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).ne'
    have hPU :
        PU21.mk (isomHeisMat 1 ⟨0, ((Multiplicative.toAdd x : ℤ) : ℝ) * (2 * Real.sqrt d)⟩) =
          PU21.mk (isomHeisMat 1 ⟨0, ((Multiplicative.toAdd y : ℤ) : ℝ) * (2 * Real.sqrt d)⟩) :=
      congrArg (fun z : (picardPiStar d).ker ↦ ((z : picardStabInf d) : PU21)) hxy
    have ht := congrArg Heisenberg.t (mk_isomHeisMat_inj hPU).2
    dsimp only at ht
    exact Multiplicative.toAdd.injective (Int.cast_injective (mul_right_cancel₀ hsqrt_ne ht))
  · obtain ⟨k, hk⟩ := (mem_ker_picardPiStar_iff z.val).mp z.property
    refine ⟨Multiplicative.ofAdd k, ?_⟩
    apply Subtype.ext; apply Subtype.ext
    change PU21.mk (isomHeisMat 1 ⟨0, (k : ℝ) * (2 * Real.sqrt d)⟩) = (z.val : PU21)
    rw [hk, isomHeisMat_def, map_one, mul_one]

@[simp, grind =] theorem coe_kerPicardPiStarMulEquiv_apply {d : ℕ} (hd : 0 < d)
    (x : Multiplicative ℤ) :
    (((kerPicardPiStarMulEquiv hd x : (picardPiStar d).ker) : picardStabInf d) : PU21) =
      PU21.mk (heisenbergTrans ⟨0, ((Multiplicative.toAdd x : ℤ) : ℝ) * (2 * Real.sqrt d)⟩) := by
  change PU21.mk (isomHeisMat 1 ⟨0, ((Multiplicative.toAdd x : ℤ) : ℝ) * (2 * Real.sqrt d)⟩) = _
  rw [isomHeisMat_def, map_one, mul_one]

private lemma quadInt_rep_unique_of_mod_four_ne_three {d : ℕ} (hd0 : 0 < d) (hd3 : d % 4 ≠ 3)
    {a₁ b₁ a₂ b₂ : ℤ}
    (h : (a₁ : ℂ) + (b₁ : ℂ) * quadGen d = (a₂ : ℂ) + (b₂ : ℂ) * quadGen d) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  obtain ⟨gre, gim⟩ := quadGen_re_im_of_mod_four_ne_three hd3
  have hre := congrArg Complex.re h; have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, gre, gim, mul_zero, zero_mul, sub_zero, add_zero, zero_add] at hre him
  have hsqrt_ne : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd0)).ne'
  exact ⟨Int.cast_injective hre, Int.cast_injective (mul_right_cancel₀ hsqrt_ne him)⟩

/-- Image characterization of `picardPiStar d` when $d \equiv 2 \pmod 4$: $\Delta_d$ consists of
elements of `IsomQuadInt d` whose translation entry $m + n \xi_d$ has $m$ even. -/
theorem mem_range_picardPiStar_iff_of_mod_four_eq_two {d : ℕ} (hd2 : d % 4 = 2)
    {A : IsomC} :
    A ∈ (picardPiStar d).range ↔
      A ∈ IsomQuadInt d ∧
        ∃ m n : ℤ, Even m ∧ A.val.val 0 1 = (m : ℂ) + (n : ℂ) * quadGen d := by
  have hd3 : d % 4 ≠ 3 := by omega
  constructor
  · intro hA
    have hAQ : A ∈ IsomQuadInt d := picardPiStar_range_le_isomQuadInt d hA
    rcases hA with ⟨G, rfl⟩
    let S : IsomHeisenberg := picardStabInfToIsomHeis d G
    obtain ⟨_, hz, h02⟩ := isomHeisMat_mem_U21O_iff.mp
      (isomHeisMat_mem_U21O_of_mem_picardStabInf (S := S) G.property)
    have hzeta_eq : (picardPiStar d G).val.val 0 1 = (IsomHeisenberg.transParam S).zeta := by
      rw [picardPiStar_apply]; change (piStar S).val.val 0 1 = _
      conv_lhs => rw [← IsomHeisenberg.mk_rotParam_transParam S]
      rw [piStar_mk, IsomC.mk_apply_zero_one]
    obtain ⟨m, n, hmn⟩ := hz; obtain ⟨a, b, hab⟩ := h02
    have hre := congrArg Complex.re hab
    obtain ⟨gre, _⟩ := quadGen_re_im_of_mod_four_ne_three hd3
    have hlre :
        ((-((‖(IsomHeisenberg.transParam S).zeta‖ ^ 2 : ℝ) : ℂ) +
            Complex.I * ((IsomHeisenberg.transParam S).t : ℂ)) / 2).re =
          -‖(IsomHeisenberg.transParam S).zeta‖ ^ 2 / 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
      simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, zero_mul]; ring
    have hrre : ((a : ℂ) + (b : ℂ) * quadGen d).re = (a : ℝ) := by
      simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, gre,
        mul_zero, zero_mul, sub_zero, add_zero]
    have hnorm_mn :
        ‖(IsomHeisenberg.transParam S).zeta‖ ^ 2 = ((m ^ 2 + (d : ℤ) * n ^ 2 : ℤ) : ℝ) := by
      rw [hmn]; exact norm_sq_quadInt_of_mod_four_ne_three hd3 m n
    rw [hlre, hrre, hnorm_mn] at hre
    have hZ : m ^ 2 + (d : ℤ) * n ^ 2 = -2 * a := by
      have hR : ((m ^ 2 + (d : ℤ) * n ^ 2 : ℤ) : ℝ) = ((-2 * a : ℤ) : ℝ) := by
        have h1 : (((m ^ 2 + (d : ℤ) * n ^ 2 : ℤ) : ℝ)) = -(2 * (a : ℝ)) := by linarith
        rw [h1]; push_cast; ring
      exact_mod_cast hR
    obtain ⟨q, hq⟩ : 2 ∣ d := by omega
    have hdZ_even : (d : ℤ) = 2 * (q : ℤ) := by exact_mod_cast hq
    have hm2_even : m * m = 2 * (-a - (q : ℤ) * n ^ 2) := by
      rw [hdZ_even] at hZ; linear_combination hZ
    have hm_even : Even m := Int.even_iff.mpr <| by
      by_contra hodd
      have hm1 : m % 2 = 1 := by omega
      have hsq1 : (m * m) % 2 = 1 := by rw [Int.mul_emod, hm1]; norm_num
      omega
    exact ⟨hAQ, m, n, hm_even, hzeta_eq.trans hmn⟩
  · rintro ⟨hAQ, m, n, ⟨k, rfl⟩, h01⟩
    let u : Circle := ⟨A.val.val 0 0, mem_sphere_zero_iff_norm.mpr A.property.2.2⟩
    let ζ : ℂ := A.val.val 0 1
    obtain ⟨q, hq⟩ : 2 ∣ d := by omega
    have hnorm_zeta : ‖ζ‖ ^ 2 = ((2 * (2 * k ^ 2 + (q : ℤ) * n ^ 2) : ℤ) : ℝ) := by
      change ‖A.val.val 0 1‖ ^ 2 = _
      rw [h01, norm_sq_quadInt_of_mod_four_ne_three hd3 (k + k) n]
      have hdq : (d : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hq
      push_cast; rw [hdq]; ring
    have hO : isomHeisMat u ⟨ζ, 0⟩ ∈ U21O d :=
      isomHeisMat_mem_U21O_iff.mpr ⟨hAQ.1, hAQ.2, -(2 * k ^ 2 + (q : ℤ) * n ^ 2), 0, by
        rw [hnorm_zeta]; simp only [Complex.ofReal_zero, mul_zero, add_zero]; push_cast; ring⟩
    let G : picardStabInf d := ⟨PU21.mk (isomHeisMat u ⟨ζ, 0⟩),
      mem_picardStabInf_isomHeisMat_iff.mpr hO⟩
    refine ⟨G, ?_⟩
    have hS : picardStabInfToIsomHeis d G = IsomHeisenberg.mk u ⟨ζ, 0⟩ := Subtype.ext rfl
    rw [picardPiStar_apply, hS, piStar_mk]
    apply Subtype.ext; apply Units.ext; ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · exact A.property.1.symm
    · exact A.property.2.1.symm

/-- When $d \equiv 2 \pmod 4$, `(picardPiStar d).range` has index $2$ in `IsomQuadInt d`. -/
theorem relIndex_range_picardPiStar_of_mod_four_eq_two {d : ℕ} (hd2 : d % 4 = 2) :
    ((picardPiStar d).range).relIndex (IsomQuadInt d) = 2 := by
  have hd0 : 0 < d := by omega
  have hd3 : d % 4 ≠ 3 := by omega
  have hd_ne3 : d ≠ 3 := by omega
  rw [Subgroup.relIndex_eq_two_iff]
  let a0 : IsomC := IsomC.mk 1 1
  have ha0K : a0 ∈ IsomQuadInt d := ⟨one_mem _, one_mem _⟩
  refine ⟨a0, ha0K, fun b hbK ↦ ?_⟩
  obtain ⟨m, n, hmn⟩ : ∃ m n : ℤ, b.val.val 0 1 = (m : ℂ) + (n : ℂ) * quadGen d := hbK.2
  have hu_pm : b.val.val 0 0 = 1 ∨ b.val.val 0 0 = -1 :=
    eq_one_or_neg_one_of_mem_quadIntSubring_of_norm_eq_one (by omega) hd_ne3 hbK.1 b.property.2.2
  have hba0_01 : (b * a0).val.val 0 1 = b.val.val 0 0 + b.val.val 0 1 := by
    change (b.val.val * a0.val.val) 0 1 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two, show a0.val.val 1 1 = 1 from rfl,
      show a0.val.val 0 1 = 1 from rfl]
  have hb_mem_iff : b ∈ (picardPiStar d).range ↔ Even m := by
    rw [mem_range_picardPiStar_iff_of_mod_four_eq_two hd2]
    refine ⟨fun ⟨_, m', n', hm', h01'⟩ ↦ ?_, fun hm ↦ ⟨hbK, m, n, hm, hmn⟩⟩
    obtain ⟨rfl, _⟩ := quadInt_rep_unique_of_mod_four_ne_three hd0 hd3 (hmn.symm.trans h01')
    exact hm'
  let m₁ : ℤ := if b.val.val 0 0 = 1 then m + 1 else m - 1
  have hba0_rep : (b * a0).val.val 0 1 = (m₁ : ℂ) + (n : ℂ) * quadGen d := by
    rw [hba0_01, hmn]
    rcases hu_pm with h1 | hm1
    · rw [h1, show m₁ = m + 1 from ite_eq_left h1]; push_cast; ring
    · have hne1 : b.val.val 0 0 ≠ 1 := by rw [hm1]; norm_num
      rw [hm1, show m₁ = m - 1 from ite_eq_right hne1]; push_cast; ring
  have hba0_mem_iff : b * a0 ∈ (picardPiStar d).range ↔ Even m₁ := by
    rw [mem_range_picardPiStar_iff_of_mod_four_eq_two hd2]
    refine ⟨fun ⟨_, m', n', hm', h01'⟩ ↦ ?_,
      fun hm₁ ↦ ⟨mul_mem hbK ha0K, m₁, n, hm₁, hba0_rep⟩⟩
    obtain ⟨rfl, _⟩ := quadInt_rep_unique_of_mod_four_ne_three hd0 hd3 (hba0_rep.symm.trans h01')
    exact hm'
  have hm_xor : Xor (Even m₁) (Even m) := by
    have hm1_diff : m₁ = m + 1 ∨ m₁ = m - 1 := by
      dsimp [m₁]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    by_cases hm : Even m
    · refine Or.inr ⟨hm, ?_⟩
      obtain ⟨k, rfl⟩ := hm
      rcases hm1_diff with h1 | h2 <;> [rw [h1]; rw [h2]] <;> (rintro ⟨l, hl⟩; omega)
    · refine Or.inl ⟨?_, hm⟩
      rw [Int.even_iff] at hm
      rcases hm1_diff with h1 | h2 <;> [rw [h1, Int.even_iff]; rw [h2, Int.even_iff]] <;> omega
  simpa [Xor, hb_mem_iff, hba0_mem_iff] using hm_xor

/-- Surjectivity of `picardPiStar d` onto `IsomQuadInt d` when $d \equiv 3 \pmod 4$. -/
theorem range_picardPiStar_of_mod_four_eq_three {d : ℕ} (hd3 : d % 4 = 3) :
    (picardPiStar d).range = IsomQuadInt d := by
  refine le_antisymm (picardPiStar_range_le_isomQuadInt d) fun A hAQ ↦ ?_
  let u : Circle := ⟨A.val.val 0 0, mem_sphere_zero_iff_norm.mpr A.property.2.2⟩
  let ζ : ℂ := A.val.val 0 1
  obtain ⟨n, hn⟩ := exists_nat_eq_norm_sq_of_mem_quadIntSubring hAQ.2
  let t : ℝ := (n : ℝ) * Real.sqrt d
  have hO : isomHeisMat u ⟨ζ, t⟩ ∈ U21O d :=
    isomHeisMat_mem_U21O_iff.mpr ⟨hAQ.1, hAQ.2, -(n : ℤ), (n : ℤ), by
      rw [quadGen_of_mod_four_eq_three hd3, hn]; dsimp [t]; push_cast; ring⟩
  let G : picardStabInf d := ⟨PU21.mk (isomHeisMat u ⟨ζ, t⟩),
    mem_picardStabInf_isomHeisMat_iff.mpr hO⟩
  refine ⟨G, ?_⟩
  have hS : picardStabInfToIsomHeis d G = IsomHeisenberg.mk u ⟨ζ, t⟩ := Subtype.ext rfl
  rw [picardPiStar_apply, hS, piStar_mk]
  apply Subtype.ext; apply Units.ext; ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · exact A.property.1.symm
  · exact A.property.2.1.symm

end CuspExactSequence

/-! ### 4. Largest Isometric Spheres (`isometricRadius M = √2`) -/

section LargestIsometricSpheres

/-- Every $M \in \mathrm{U}(2, 1; \mathcal{O}_d)$ with $M_{2,0} \ne 0$ has isometric sphere radius
at most $\sqrt{2}$. -/
theorem isometricRadius_le_sqrt_two_of_mem_U21O {d : ℕ} {M : U21} (hM : M ∈ U21O d)
    (h20 : U21.mat M 2 0 ≠ 0) : isometricRadius M ≤ Real.sqrt 2 := by
  rw [isometricRadius_def]
  exact Real.sqrt_le_sqrt
    (div_le_self (by norm_num) (one_le_norm_of_mem_quadIntSubring (hM 2 0) h20))

/-- **Characterization of largest isometric spheres**: for $G \in \Gamma_d$ not fixing $q_\infty$,
$G$ admits a representative in $\mathrm{U}(2, 1; \mathcal{O}_d)$ of maximal isometric radius
$\sqrt{2}$ if and only if $\mathcal{B}_G = T(\mathcal{B}_0)$ for some $T \in (\Gamma_d)_\infty$. -/
theorem exists_picardStabInf_smul_isometricSphere_I0_iff {d : ℕ} {G : PU21}
    (hG : G ∈ PicardModularGroup d) (hne : G • qInf ≠ qInf) :
    (∃ M ∈ U21O d, PU21.mk M = G ∧ isometricRadius M = Real.sqrt 2) ↔
      ∃ T ∈ picardStabInf d, isometricSphere G = T • isometricSphere (PU21.mk I0) := by
  constructor
  · rintro ⟨M, hMO, rfl, hrad⟩
    have h20 : U21.mat M 2 0 ≠ 0 := (PU21_mk_smul_qInf_ne_iff M).mp hne
    have hnorm20 : ‖U21.mat M 2 0‖ = 1 := by
      have hsq := congrArg (· ^ 2) hrad
      rw [isometricRadius_def, Real.sq_sqrt (div_nonneg (by norm_num) (norm_nonneg _)),
        Real.sq_sqrt (by norm_num)] at hsq
      have hpos : 0 < ‖U21.mat M 2 0‖ := norm_pos_iff.mpr h20
      field_simp [hpos.ne'] at hsq; linarith
    let phase : Circle := ⟨star (U21.mat M 2 0),
      mem_sphere_zero_iff_norm.mpr (by simpa using hnorm20)⟩
    let M' : U21 := M * U21.scalar phase
    have hM'O : M' ∈ U21O d :=
      mul_mem hMO (scalar_mem_U21O_of_coe_mem (star_mem_quadIntSubring (hMO 2 0)))
    have hMM' : PU21.mk M' = PU21.mk M := (PU21.mk_eq_mk_iff.mpr ⟨phase, rfl⟩).symm
    have hM'20 : U21.mat M' 2 0 = 1 := by
      rw [U21.mat_mul, U21.scalar_def, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply,
        smul_eq_mul]
      change star (U21.mat M 2 0) * U21.mat M 2 0 = 1
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm20,
        one_pow, Complex.ofReal_one]
    let h₀ : Heisenberg := ⟨star (U21.mat M' 2 1), 2 * (star (U21.mat M' 2 2)).im⟩
    have hMinv_vec : U21.mat (M'⁻¹) *ᵥ qInfVec =
        ![star (U21.mat M' 2 2), star (U21.mat M' 2 1), 1] := by
      ext i; rw [U21.inv_val_eq]; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_three, J21_apply, qInfVec_def, hM'20]
    have hnull : 2 * (star (U21.mat M' 2 2)).re + ‖star (U21.mat M' 2 1)‖ ^ 2 = 0 := by
      have hq : hermQuad (U21.mat (M'⁻¹) *ᵥ qInfVec) = 0 := by
        rw [U21.hermQuad_mulVec, hermQuad_qInfVec]
      rw [hMinv_vec, hermQuad_eq] at hq; simpa using hq
    have h02_eq : (-((‖h₀.zeta‖ ^ 2 : ℝ) : ℂ) + Complex.I * (h₀.t : ℂ)) / 2 =
        star (U21.mat M' 2 2) := by
      apply Complex.ext
      · rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
        simp only [h₀, Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, Complex.ofReal_im]; linarith
      · rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im]
        simp only [h₀, Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_re]; ring
    have hKO : isomHeisMat 1 h₀ ∈ U21O d :=
      isomHeisMat_mem_U21O_iff.mpr ⟨one_mem _, star_mem_quadIntSubring (hM'O 2 1),
        h02_eq ▸ star_mem_quadIntSubring (hM'O 2 2)⟩
    let S : IsomHeisenberg := IsomHeisenberg.mk 1 h₀
    refine ⟨(S : PU21), mem_picardStabInf_isomHeisMat_iff.mpr hKO, ?_⟩
    rw [smul_isometricSphere_I0 S]
    have hN : PU21.mk (I0 * (isomHeisMat 1 h₀)⁻¹) = PU21.mk I0 * (S : PU21)⁻¹ := by
      simp [S, map_mul, map_inv]
    have hvec_eq : U21.mat ((I0 * (isomHeisMat 1 h₀)⁻¹)⁻¹) *ᵥ qInfVec =
        U21.mat (M'⁻¹) *ᵥ qInfVec := by
      rw [mul_inv_rev, inv_inv, U21.mat_mul, ← Matrix.mulVec_mulVec]
      have hI0inv : U21.mat (I0⁻¹) *ᵥ qInfVec = qZeroVec := by
        rw [show I0⁻¹ = I0 from inv_eq_of_mul_eq_one_right I0_sq]
        ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, I0_entry i 0, I0_entry i 1,
          I0_entry i 2]
        fin_cases i <;> simp [qInfVec_def, qZeroVec_def]
      rw [hI0inv, hMinv_vec, isomHeisMat_mat]
      ext i; fin_cases i
      · change _ = star (U21.mat M' 2 2)
        have hlhs : (Matrix.of (fun a b : Fin 3 ↦ match a, b with
            | 0, 0 => 1 | 0, 1 => -(1 : Circle) * star h₀.zeta
            | 0, 2 => (-((‖h₀.zeta‖ ^ 2 : ℝ) : ℂ) + Complex.I * (h₀.t : ℂ)) / 2
            | 1, 0 => 0 | 1, 1 => (1 : Circle) | 1, 2 => h₀.zeta
            | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1) *ᵥ qZeroVec) 0 =
            (-((‖h₀.zeta‖ ^ 2 : ℝ) : ℂ) + Complex.I * (h₀.t : ℂ)) / 2 := by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, qZeroVec_def]
        exact hlhs.trans h02_eq
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, qZeroVec_def, h₀]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, qZeroVec_def]
    ext p
    rw [mem_isometricSphere_iff_of_mk hMM' p.val.rep_ne_zero (Projectivization.mk_rep p.val),
      mem_isometricSphere_iff_of_mk hN p.val.rep_ne_zero (Projectivization.mk_rep p.val), hvec_eq]
  · rintro ⟨T, hT, hsph⟩
    let S : IsomHeisenberg := ⟨T, picardStabInf_le_isomHeisenberg d hT⟩
    have hsph' : isometricSphere G = isometricSphere (PU21.mk I0 * (S : PU21)⁻¹) :=
      hsph.trans (smul_isometricSphere_I0 S)
    obtain ⟨M, hMO, rfl⟩ := hG
    have hM20 : U21.mat M 2 0 ≠ 0 := (PU21_mk_smul_qInf_ne_iff M).mp hne
    let K : U21 := isomHeisMat (IsomHeisenberg.rotParam S) (IsomHeisenberg.transParam S)
    let N : U21 := I0 * K⁻¹
    have hN_mk : PU21.mk N = PU21.mk I0 * (S : PU21)⁻¹ := by
      change PU21.mk (I0 * K⁻¹) = PU21.mk I0 * (S : PU21)⁻¹
      rw [IsomHeisenberg.coe_eq_mk S, ← map_inv, ← map_mul]
    have hN20 : U21.mat N 2 0 = 1 := by
      change (U21.mat I0 * U21.mat K⁻¹) 2 0 = 1
      rw [Matrix.mul_apply, Fin.sum_univ_three, I0_entry 2 0, I0_entry 2 1, I0_entry 2 2,
        isomHeisMat_inv, isomHeisMat_mat]; simp
    have hN_rad : isometricRadius N = Real.sqrt 2 := by
      rw [isometricRadius_def, hN20, norm_one, div_one]
    have hrad_eq := isometricRadius_eq_of_isometricSphere_eq rfl hN_mk hM20
      (by rw [hN20]; exact one_ne_zero) hsph'
    exact ⟨M, hMO, rfl, hrad_eq.trans hN_rad⟩

end LargestIsometricSpheres

/-! ### 5. Cusp-Reduction / Norm-Descent Generation Criterion -/

section NormDescentGeneration

/-- **Cusp-reduction / norm-descent generation theorem**: if `S_inf` generates `picardStabInf d`,
`F ⊆ PicardModularGroup d`, every Heisenberg point can be translated into `fundDom` by an element
of `picardStabInf d`, and `fundDom` is covered by the open spinal interiors of `F`, then
`S_inf ∪ F` generates the full Picard modular group `PicardModularGroup d`. -/
theorem picardModularGroup_eq_closure_of_spinal_cover {d : ℕ} {S_inf F : Set PU21}
    {fundDom : Set Heisenberg}
    (hS_gen : Subgroup.closure S_inf = picardStabInf d)
    (hF_sub : F ⊆ PicardModularGroup d)
    (hDom : ∀ p : Heisenberg, ∃ S : IsomHeisenberg,
      (S : PU21) ∈ picardStabInf d ∧ S • p ∈ fundDom)
    (hCov : fundDom ⊆ ⋃ h ∈ F, openSpinalInterior h) :
    Subgroup.closure (S_inf ∪ F) = PicardModularGroup d := by
  let H : Subgroup PU21 := Subgroup.closure (S_inf ∪ F)
  have hStab_le_P : picardStabInf d ≤ PicardModularGroup d := fun _ hG ↦ hG.1
  have hH_le : H ≤ PicardModularGroup d := by
    rw [Subgroup.closure_le, Set.union_subset_iff]
    exact ⟨by rw [← Subgroup.closure_le, hS_gen]; exact hStab_le_P, hF_sub⟩
  have hStab_le_H : picardStabInf d ≤ H :=
    hS_gen ▸ Subgroup.closure_mono Set.subset_union_left
  have hF_le_H : F ⊆ H := Set.subset_union_right.trans Subgroup.subset_closure
  refine le_antisymm hH_le ?_
  suffices hmain : ∀ (n : ℕ) (M : U21), M ∈ U21O d → ‖U21.mat M 2 0‖ ^ 2 = (n : ℝ) →
      PU21.mk M ∈ H by
    rintro G ⟨M, hMO, rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_eq_norm_sq_of_mem_quadIntSubring (hMO 2 0)
    exact hmain n M hMO hn
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M hMO hn
    by_cases hn0 : n = 0
    · subst hn0
      have h20 : U21.mat M 2 0 = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (by simpa using hn))
      exact hStab_le_H ⟨⟨M, hMO, rfl⟩, (PU21_mk_smul_qInf_eq_iff M).mpr h20⟩
    · have h20 : U21.mat M 2 0 ≠ 0 := fun h0 ↦
        hn0 (Nat.cast_eq_zero.mp (by rw [h0, norm_zero, sq, mul_zero] at hn; exact hn.symm))
      set v : Fin 3 → ℂ := U21.mat M *ᵥ qInfVec
      have hv2 : v 2 = U21.mat M 2 0 := by
        simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three, qInfVec_def]
      have hqv : hermQuad v = 0 := by rw [U21.hermQuad_mulVec, hermQuad_qInfVec]
      obtain ⟨p, hp, _⟩ := exists_horoLift_of_null hqv (hv2 ▸ h20)
      rw [hv2] at hp
      obtain ⟨S, hS_stab, hp'⟩ := hDom p
      let K : U21 := isomHeisMat (IsomHeisenberg.rotParam S) (IsomHeisenberg.transParam S)
      have hKO : K ∈ U21O d := isomHeisMat_mem_U21O_of_mem_picardStabInf hS_stab
      have hS_mk : PU21.mk K = (S : PU21) := (IsomHeisenberg.coe_eq_mk S).symm
      have hKM_vec : U21.mat (K * M) *ᵥ qInfVec =
          U21.mat M 2 0 • horoLift (S • p).zeta (S • p).t 0 := by
        rw [U21.mat_mul, ← Matrix.mulVec_mulVec]; change U21.mat K *ᵥ v = _
        rw [hp, Matrix.mulVec_smul]; congr 1
        have hsmul_eq : IsomHeisenberg.transParam S *
            ⟨(IsomHeisenberg.rotParam S : ℂ) * p.zeta, p.t⟩ = S • p := rfl
        rw [← hsmul_eq]
        exact isomHeisMat_horoLift (IsomHeisenberg.rotParam S)
          (IsomHeisenberg.transParam S) p.zeta p.t 0
      obtain ⟨h, hhF, hp'_int⟩ := Set.mem_iUnion₂.mp (hCov hp')
      obtain ⟨L, hLO, hL_mk⟩ := hF_sub hhF
      let M' : U21 := L * (K * M)
      have hM'O : M' ∈ U21O d := mul_mem hLO (mul_mem hKO hMO)
      have hM'20_eq : U21.mat M' 2 0 =
          U21.mat M 2 0 * hermForm (horoLift (S • p).zeta (S • p).t 0)
            (U21.mat (L⁻¹) *ᵥ qInfVec) := by
        have hcol : U21.mat M' 2 0 = hermForm (U21.mat M' *ᵥ qInfVec) qInfVec := by
          rw [hermForm_apply]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, qInfVec_def]
        rw [hcol, show U21.mat M' *ᵥ qInfVec = U21.mat L *ᵥ (U21.mat (K * M) *ᵥ qInfVec) by
          rw [U21.mat_mul, Matrix.mulVec_mulVec], U21.hermForm_mulVec_left, hKM_vec,
          hermForm_smul_left]
      have hlt_one : ‖hermForm (horoLift (S • p).zeta (S • p).t 0)
          (U21.mat (L⁻¹) *ᵥ qInfVec)‖ < 1 :=
        (mem_openSpinalInterior_iff_of_mk hL_mk).mp hp'_int
      obtain ⟨n', hn'⟩ := exists_nat_eq_norm_sq_of_mem_quadIntSubring (hM'O 2 0)
      have hn'_lt : n' < n := by
        have hpos : 0 < ‖U21.mat M 2 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h20)
        have hsq_lt1 : ‖hermForm (horoLift (S • p).zeta (S • p).t 0)
            (U21.mat (L⁻¹) *ᵥ qInfVec)‖ ^ 2 < 1 := by
          nlinarith [norm_nonneg (hermForm (horoLift (S • p).zeta (S • p).t 0)
            (U21.mat (L⁻¹) *ᵥ qInfVec))]
        exact Nat.cast_lt.mp (by rw [← hn', ← hn, hM'20_eq, norm_mul, mul_pow]; nlinarith :
          (n' : ℝ) < (n : ℝ))
      have hM'_in_H : PU21.mk M' ∈ H := ih n' hn'_lt M' hM'O hn'
      have hprod_eq : PU21.mk M' = (h * (S : PU21)) * PU21.mk M := by
        change PU21.mk (L * (K * M)) = _; rw [map_mul, map_mul, hL_mk, hS_mk, mul_assoc]
      have hinv_mul : ((h * (S : PU21))⁻¹) * PU21.mk M' = PU21.mk M := by
        rw [hprod_eq, inv_mul_cancel_left]
      exact hinv_mul ▸ mul_mem (inv_mem (mul_mem (hF_le_H hhF) (hStab_le_H hS_stab))) hM'_in_H

end NormDescentGeneration

end PaperLib.ComplexHyperbolic
