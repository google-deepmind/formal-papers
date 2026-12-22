module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Field.GeomSum

/-!
# Alternate-Point Cotangent Quadrature and Birkhoff–Rott Flat-Interface Spectrum

Trigonometric root-of-unity cotangent identities and spectral diagonalization of the
alternate-point periodic Birkhoff–Rott quadrature operator on a flat vortex sheet, following
Shelley (1992), *J. Fluid Mech.* 244, 493–526.

## Main declarations

- `Quadrature.cotangentOddRootSum`, `Quadrature.cotangentOddRootSum_neg`,
  `Quadrature.cotangentOddRootSum_zero`, `Quadrature.cotangentOddRootSum_eq`,
  `Quadrature.cotangentOddRootSum_neg_nat`, `Quadrature.cotangentOddRootSum_self`:
  exact evaluation of the discrete cotangent sum over odd-half-angle roots of unity.
- `Quadrature.birkhoffRottAltQuadPeriod`, `Quadrature.birkhoffRottAltQuad`:
  periodic alternate-point Birkhoff–Rott quadrature operator on `ZMod N` with spatial period `L`
  and unit period `L = 1`.
- `Quadrature.centeredSecondDiffPeriodic`, `Quadrature.centeredFirstDiffPeriodic`:
  second-order periodic centered finite-difference operators on `ZMod N`.
- `Quadrature.birkhoffRottAltQuadPeriod_flat_cos_mode`,
  `Quadrature.birkhoffRottAltQuadPeriod_flat_sin_mode`:
  exact discrete dispersion relation of the alternate-point Birkhoff–Rott operator applied to the
  centered-difference vortex-sheet strength of a sinusoidal standing perturbation on a flat
  periodic interface.

## References

- M. J. Shelley, *A study of singularity formation in vortex-sheet motion by a spectrally accurate
  vortex method*, J. Fluid Mech. **244** (1992), 493–526.

All theorems in this module are proved under standard Lean axioms.
* Laurent Duchemin, Jens Eggers, *MARS : a Method for the Adaptive Removal of Stiffness in
  PDEs*, arXiv:2207.10646 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Quadrature

open Finset

/-! ### Cotangent sums at odd-half-angle roots of unity -/

/-- Discrete Fourier–cotangent sum over the odd-half-angle grid
$\theta_r = (2r + 1)\pi / (2M)$ for $r \in \{0, \dots, M - 1\}$:
$$S_M(k) = \sum_{r = 0}^{M - 1} \exp\!\left(\frac{-i k (2r + 1)\pi}{M}\right)
  \cot\!\left(\frac{(2r + 1)\pi}{2M}\right).$$ -/
@[expose] noncomputable def cotangentOddRootSum (M : ℕ) (k : ℤ) : ℂ :=
  ∑ r : Fin M,
    Complex.exp (-Complex.I * (k : ℂ) * ((2 * (r : ℕ) + 1 : ℕ) : ℂ) *
      (Real.pi : ℂ) / (M : ℂ)) *
    Complex.cot (((2 * (r : ℕ) + 1 : ℕ) : ℂ) * (Real.pi : ℂ) / (2 * (M : ℂ)))

/-- Unapplied definitional equation for `Quadrature.cotangentOddRootSum`. -/
theorem cotangentOddRootSum_def :
    cotangentOddRootSum = fun (M : ℕ) (k : ℤ) ↦
      ∑ r : Fin M,
        Complex.exp (-Complex.I * (k : ℂ) * ((2 * (r : ℕ) + 1 : ℕ) : ℂ) *
          (Real.pi : ℂ) / (M : ℂ)) *
        Complex.cot (((2 * (r : ℕ) + 1 : ℕ) : ℂ) * (Real.pi : ℂ) / (2 * (M : ℂ))) := rfl

/-- Applied definitional equation for `Quadrature.cotangentOddRootSum`. -/
@[simp] theorem cotangentOddRootSum_apply (M : ℕ) (k : ℤ) :
    cotangentOddRootSum M k =
      ∑ r : Fin M,
        Complex.exp (-Complex.I * (k : ℂ) * ((2 * (r : ℕ) + 1 : ℕ) : ℂ) *
          (Real.pi : ℂ) / (M : ℂ)) *
        Complex.cot (((2 * (r : ℕ) + 1 : ℕ) : ℂ) * (Real.pi : ℂ) / (2 * (M : ℂ))) := rfl

private noncomputable def oddRootSq (M : ℕ) (r : Fin M) : ℂ :=
  Complex.exp (Complex.I * ((2 * (r : ℕ) + 1 : ℕ) : ℂ) * (Real.pi : ℂ) / (M : ℂ))

private lemma exp_nat_mul_pi_mul_I (n : ℕ) :
    Complex.exp ((n : ℂ) * (Real.pi : ℂ) * Complex.I) = (-1 : ℂ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    have h : ((n : ℂ) + 1) * (Real.pi : ℂ) * Complex.I =
        (n : ℂ) * (Real.pi : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I := by ring
    rw [h, Complex.exp_add, ih, Complex.exp_pi_mul_I, pow_succ]

private lemma oddRootSq_ne_zero (M : ℕ) (r : Fin M) : oddRootSq M r ≠ 0 :=
  Complex.exp_ne_zero _

private lemma oddRootSq_pow_self {M : ℕ} (hM : 1 ≤ M) (r : Fin M) :
    oddRootSq M r ^ M = -1 := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [oddRootSq, ← Complex.exp_natCast_mul]
  have harg : (M : ℂ) * (Complex.I * ((2 * (r : ℕ) + 1 : ℕ) : ℂ) * (Real.pi : ℂ) / (M : ℂ)) =
      ((2 * (r : ℕ) + 1 : ℕ) : ℂ) * (Real.pi : ℂ) * Complex.I := by
    field_simp [hM0]
  rw [harg, exp_nat_mul_pi_mul_I]
  exact Odd.neg_one_pow ⟨r, rfl⟩

private lemma oddRootSq_ne_one {M : ℕ} (hM : 1 ≤ M) (r : Fin M) :
    oddRootSq M r ≠ 1 := by
  intro h
  have hp := oddRootSq_pow_self hM r
  rw [h, one_pow] at hp
  norm_num at hp

private lemma oddRootSq_rev {M : ℕ} (hM : 1 ≤ M) (r : Fin M) :
    oddRootSq M (Fin.rev r) = (oddRootSq M r)⁻¹ := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : (2 * (Fin.rev r : ℕ) + 1) + (2 * (r : ℕ) + 1) = 2 * M := by
    have hr : (r : ℕ) < M := r.isLt
    simp only [Fin.val_rev]; omega
  apply eq_inv_of_mul_eq_one_left
  rw [oddRootSq, oddRootSq, ← Complex.exp_add]
  have hsumC : ((2 * (Fin.rev r : ℕ) + 1 : ℕ) : ℂ) + ((2 * (r : ℕ) + 1 : ℕ) : ℂ) =
      (2 : ℂ) * (M : ℂ) := by exact_mod_cast hsum
  have harg : Complex.I * ((2 * (Fin.rev r : ℕ) + 1 : ℕ) : ℂ) * (Real.pi : ℂ) / (M : ℂ) +
      Complex.I * ((2 * (r : ℕ) + 1 : ℕ) : ℂ) * (Real.pi : ℂ) / (M : ℂ) =
      (2 : ℂ) * (Real.pi : ℂ) * Complex.I := by
    calc
      Complex.I * ((2 * (Fin.rev r : ℕ) + 1 : ℕ) : ℂ) * (Real.pi : ℂ) / (M : ℂ) +
          Complex.I * ((2 * (r : ℕ) + 1 : ℕ) : ℂ) * (Real.pi : ℂ) / (M : ℂ)
        = Complex.I * (((2 * (Fin.rev r : ℕ) + 1 : ℕ) : ℂ) +
            ((2 * (r : ℕ) + 1 : ℕ) : ℂ)) * (Real.pi : ℂ) / (M : ℂ) := by ring
      _ = Complex.I * ((2 : ℂ) * (M : ℂ)) * (Real.pi : ℂ) / (M : ℂ) := by rw [hsumC]
      _ = (2 : ℂ) * (Real.pi : ℂ) * Complex.I := by field_simp [hM0]
  rw [harg]
  exact Complex.exp_two_pi_mul_I

private lemma cot_odd_half_angle {M : ℕ} (hM : 1 ≤ M) (r : Fin M) :
    Complex.cot (((2 * (r : ℕ) + 1 : ℕ) : ℂ) * (Real.pi : ℂ) / (2 * (M : ℂ))) =
      Complex.I * ((oddRootSq M r + 1) / (oddRootSq M r - 1)) := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set θ : ℂ := ((2 * (r : ℕ) + 1 : ℕ) : ℂ) * (Real.pi : ℂ) / (2 * (M : ℂ))
  set u : ℂ := Complex.exp (θ * Complex.I)
  have hu0 : u ≠ 0 := Complex.exp_ne_zero _
  have hu2 : u ^ 2 = oddRootSq M r := by
    rw [sq, ← Complex.exp_add, oddRootSq]
    congr 1; dsimp [θ]; field_simp [hM0]; ring
  have hum : Complex.exp (-θ * Complex.I) = u⁻¹ := by rw [neg_mul, Complex.exp_neg]
  have hw1 : oddRootSq M r - 1 ≠ 0 := sub_ne_zero.mpr (oddRootSq_ne_one hM r)
  rw [Complex.cot, Complex.cos, Complex.sin, hum, ← hu2]
  change (u + u⁻¹) / 2 / ((u⁻¹ - u) * Complex.I / 2) = Complex.I * ((u ^ 2 + 1) / (u ^ 2 - 1))
  have h1u : 1 - u ^ 2 = -(u ^ 2 - 1) := by ring
  field_simp [hu0, hw1]
  rw [h1u, div_neg, Complex.I_sq]
  ring

private lemma cotangentOddRootSum_summand_eq {M : ℕ} (hM : 1 ≤ M) (k : ℤ) (r : Fin M) :
    Complex.exp (-Complex.I * (k : ℂ) * ((2 * (r : ℕ) + 1 : ℕ) : ℂ) *
        (Real.pi : ℂ) / (M : ℂ)) *
      Complex.cot (((2 * (r : ℕ) + 1 : ℕ) : ℂ) * (Real.pi : ℂ) / (2 * (M : ℂ))) =
    oddRootSq M r ^ (-k) * (Complex.I * ((oddRootSq M r + 1) / (oddRootSq M r - 1))) := by
  rw [cot_odd_half_angle hM r]
  congr 1
  rw [oddRootSq, ← Complex.exp_intCast_mul]
  congr 1; push_cast; ring

/-- Odd reflection symmetry $S_M(-k) = -S_M(k)$ via index reversal $r \mapsto M - 1 - r$. -/
theorem cotangentOddRootSum_neg (M : ℕ) (k : ℤ) :
    cotangentOddRootSum M (-k) = -cotangentOddRootSum M k := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have h0 : ∀ n : ℤ, cotangentOddRootSum 0 n = 0 := fun n ↦ by
      rw [cotangentOddRootSum_apply]
      exact Finset.sum_eq_zero (M := ℂ) (fun r _ ↦ Fin.elim0 r)
    rw [h0 (-k), h0 k, neg_zero]
  · simp only [cotangentOddRootSum_apply, cotangentOddRootSum_summand_eq hM]
    rw [← Finset.sum_neg_distrib]
    refine (Equiv.sum_comp Fin.revPerm (fun r : Fin M ↦
        oddRootSq M r ^ (-(-k)) *
          (Complex.I * ((oddRootSq M r + 1) / (oddRootSq M r - 1))))).symm.trans
      (Finset.sum_congr rfl (fun r _ ↦ ?_))
    have hrev : oddRootSq M (Fin.revPerm r) = (oddRootSq M r)⁻¹ := oddRootSq_rev hM r
    have hw0 : oddRootSq M r ≠ 0 := oddRootSq_ne_zero M r
    have hw1 : oddRootSq M r - 1 ≠ 0 := sub_ne_zero.mpr (oddRootSq_ne_one hM r)
    have hinv1 : (oddRootSq M r)⁻¹ - 1 ≠ 0 := by
      intro h
      have h' : (oddRootSq M r)⁻¹ = 1 := sub_eq_zero.mp h
      exact hw1 (sub_eq_zero.mpr (inv_inj.mp (h'.trans inv_one.symm)))
    rw [hrev, neg_neg, inv_zpow', zpow_neg]
    have h1w : 1 - oddRootSq M r = -(oddRootSq M r - 1) := by ring
    field_simp [hw0, hw1, hinv1]
    rw [h1w, div_neg]
    field_simp [hw1]; ring

/-- At frequency $k = 0$, the odd-half-angle cotangent sum vanishes: $S_M(0) = 0$. -/
theorem cotangentOddRootSum_zero (M : ℕ) : cotangentOddRootSum M 0 = 0 := by
  have h := cotangentOddRootSum_neg M 0
  rw [neg_zero] at h
  have h2 : cotangentOddRootSum M 0 + cotangentOddRootSum M 0 = 0 := by
    calc
      cotangentOddRootSum M 0 + cotangentOddRootSum M 0
        = cotangentOddRootSum M 0 + -cotangentOddRootSum M 0 := by conv_lhs => rhs; rw [h]
      _ = 0 := add_neg_cancel _
  exact add_self_eq_zero.mp h2

private lemma sum_oddRootSq_zpow_eq_zero {M m : ℕ} (hm0 : 1 ≤ m) (hmM : m < M) :
    ∑ r : Fin M, oddRootSq M r ^ (m : ℤ) = 0 := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM0R : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set w₀ : ℂ := Complex.exp (Complex.I * (Real.pi : ℂ) / (M : ℂ))
  set ζ : ℂ := Complex.exp (2 * Complex.I * (Real.pi : ℂ) / (M : ℂ))
  have hr_eq : ∀ r : Fin M, oddRootSq M r ^ (m : ℤ) = w₀ ^ m * (ζ ^ m) ^ (r : ℕ) := by
    intro r
    rw [zpow_natCast, oddRootSq]
    dsimp [w₀, ζ]
    simp only [← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1; push_cast; field_simp [hM0]; ring
  simp_rw [hr_eq, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
  have hζm_ne_one : ζ ^ m ≠ 1 := by
    intro heq
    have hre := congrArg Complex.re heq
    rw [← Complex.exp_natCast_mul] at hre
    have harg : (m : ℂ) * (2 * Complex.I * (Real.pi : ℂ) / (M : ℂ)) =
        ((2 * Real.pi * (m : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re, Complex.one_re, Real.cos_eq_one_iff] at hre
    rcases hre with ⟨n, hn⟩
    have h2pi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hrat : (m : ℝ) / (M : ℝ) = (n : ℝ) := by
      apply mul_left_cancel₀ h2pi
      calc
        2 * Real.pi * ((m : ℝ) / (M : ℝ)) = 2 * Real.pi * (m : ℝ) / (M : ℝ) := by ring
        _ = (n : ℝ) * (2 * Real.pi) := hn.symm
        _ = 2 * Real.pi * (n : ℝ) := by ring
    have hmn : (m : ℝ) = (n : ℝ) * (M : ℝ) := (div_eq_iff hM0R).mp hrat
    have hmnZ : (m : ℤ) = n * (M : ℤ) := by exact_mod_cast hmn
    have hmZ0 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm0
    have hmZM : (m : ℤ) < (M : ℤ) := by exact_mod_cast hmM
    have hn_pos : 0 < n := by
      by_contra hle; push Not at hle
      have : n * (M : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (by omega)
      omega
    have : (M : ℤ) ≤ n * (M : ℤ) := by nlinarith
    omega
  rw [geom_sum_eq hζm_ne_one M, ← pow_mul, mul_comm m M, pow_mul]
  have hζM : ζ ^ M = 1 := by
    rw [← Complex.exp_natCast_mul]
    have harg : (M : ℂ) * (2 * Complex.I * (Real.pi : ℂ) / (M : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I := by field_simp [hM0]
    rw [harg, Complex.exp_two_pi_mul_I]
  rw [hζM, one_pow, sub_self, zero_div, mul_zero]

private lemma sum_oddRootSq_neg_zpow_eq_zero {M m : ℕ} (hm0 : 1 ≤ m) (hmM : m < M) :
    ∑ r : Fin M, oddRootSq M r ^ (-(m : ℤ)) = 0 := by
  have hM : 1 ≤ M := by omega
  have hrev_sum : ∑ r : Fin M, oddRootSq M r ^ (-(m : ℤ)) =
      ∑ r : Fin M, oddRootSq M (Fin.revPerm r) ^ (-(m : ℤ)) :=
    (Equiv.sum_comp Fin.revPerm (fun r : Fin M ↦ oddRootSq M r ^ (-(m : ℤ)))).symm
  rw [hrev_sum]
  have hterm : ∀ r : Fin M, oddRootSq M (Fin.revPerm r) ^ (-(m : ℤ)) =
      oddRootSq M r ^ (m : ℤ) := by
    intro r
    have hrev : oddRootSq M (Fin.revPerm r) = (oddRootSq M r)⁻¹ := oddRootSq_rev hM r
    rw [hrev, zpow_neg, inv_zpow, inv_inv]
  simp_rw [hterm]
  exact sum_oddRootSq_zpow_eq_zero hm0 hmM

private lemma cotangentOddRootSum_step {M : ℕ} (hM : 1 ≤ M) (k : ℤ) :
    cotangentOddRootSum M k - cotangentOddRootSum M (k - 1) =
      -Complex.I * ∑ r : Fin M, (oddRootSq M r ^ (-(k - 1)) + oddRootSq M r ^ (-k)) := by
  simp only [cotangentOddRootSum_apply, cotangentOddRootSum_summand_eq hM]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r _ ↦ ?_)
  have hw0 : oddRootSq M r ≠ 0 := oddRootSq_ne_zero M r
  have hw1 : oddRootSq M r - 1 ≠ 0 := sub_ne_zero.mpr (oddRootSq_ne_one hM r)
  have h1w : 1 - oddRootSq M r = -(oddRootSq M r - 1) := by ring
  have hpow : oddRootSq M r ^ (-(k - 1)) = oddRootSq M r ^ (-k) * oddRootSq M r := by
    have heq : -(k - 1) = -k + 1 := by ring
    rw [heq, zpow_add₀ hw0, zpow_one]
  rw [hpow]
  calc
    oddRootSq M r ^ (-k) * (Complex.I * ((oddRootSq M r + 1) / (oddRootSq M r - 1))) -
        oddRootSq M r ^ (-k) * oddRootSq M r *
          (Complex.I * ((oddRootSq M r + 1) / (oddRootSq M r - 1)))
      = Complex.I * oddRootSq M r ^ (-k) * (1 - oddRootSq M r) *
          ((oddRootSq M r + 1) / (oddRootSq M r - 1)) := by ring
    _ = -Complex.I * oddRootSq M r ^ (-k) * (oddRootSq M r - 1) *
          ((oddRootSq M r + 1) / (oddRootSq M r - 1)) := by rw [h1w]; ring
    _ = -Complex.I * (oddRootSq M r ^ (-k) * oddRootSq M r + oddRootSq M r ^ (-k)) := by
        field_simp [hw1]

/-- For $1 \le k < M$, the odd-half-angle cotangent sum is constant: $S_M(k) = -i M$. -/
theorem cotangentOddRootSum_eq {M k : ℕ} (hk0 : 1 ≤ k) (hkM : k < M) :
    cotangentOddRootSum M k = -Complex.I * (M : ℂ) := by
  have hM : 1 ≤ M := by omega
  induction k, hk0 using Nat.le_induction with
  | base =>
    have hstep := cotangentOddRootSum_step hM 1
    simp only [sub_self, neg_zero, zpow_zero] at hstep
    have hsum1 : ∑ r : Fin M, oddRootSq M r ^ (-1 : ℤ) = 0 :=
      sum_oddRootSq_neg_zpow_eq_zero (m := 1) le_rfl hkM
    rw [cotangentOddRootSum_zero, sub_zero, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hsum1, add_zero] at hstep
    exact hstep
  | succ n hn ih =>
    have hnM : n < M := by omega
    have hstep := cotangentOddRootSum_step hM ((n + 1 : ℕ) : ℤ)
    have hsub : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
    rw [hsub, ih hnM, Finset.sum_add_distrib,
      sum_oddRootSq_neg_zpow_eq_zero hn hnM,
      sum_oddRootSq_neg_zpow_eq_zero (by omega) hkM] at hstep
    simp only [add_zero, mul_zero, sub_eq_zero] at hstep
    exact hstep

/-- For $1 \le k < M$, $S_M(-k) = i M$. -/
theorem cotangentOddRootSum_neg_nat {M k : ℕ} (hk0 : 1 ≤ k) (hkM : k < M) :
    cotangentOddRootSum M (-(k : ℤ)) = Complex.I * (M : ℂ) := by
  rw [cotangentOddRootSum_neg, cotangentOddRootSum_eq hk0 hkM]
  ring

/-- At the Nyquist wavenumber $k = M \ge 1$, the odd-half-angle cotangent sum vanishes:
$S_M(M) = 0$. -/
theorem cotangentOddRootSum_self {M : ℕ} (hM : 1 ≤ M) :
    cotangentOddRootSum M M = 0 := by
  have hstep := cotangentOddRootSum_step hM (M : ℤ)
  have hwM : ∀ r : Fin M, oddRootSq M r ^ (-(M : ℤ)) = -1 := by
    intro r
    rw [zpow_neg, zpow_natCast, oddRootSq_pow_self hM r, inv_neg, inv_one]
  simp_rw [Finset.sum_add_distrib, hwM] at hstep
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg_one] at hstep
  by_cases hM1 : M = 1
  · subst hM1
    simp only [Nat.cast_one, sub_self, neg_zero, zpow_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, add_neg_cancel, mul_zero,
      cotangentOddRootSum_zero, sub_zero] at hstep
    exact hstep
  · have hMsub : 1 ≤ M - 1 := by omega
    have hMsub_lt : M - 1 < M := by omega
    have hcast : ((M : ℤ) - 1) = ((M - 1 : ℕ) : ℤ) := by omega
    rw [hcast, cotangentOddRootSum_eq hMsub hMsub_lt,
      sum_oddRootSq_neg_zpow_eq_zero hMsub hMsub_lt, zero_add] at hstep
    linear_combination hstep

/-! ### Periodic alternate-point Birkhoff–Rott quadrature -/

/-- Periodic alternate-point Birkhoff–Rott quadrature velocity on `ZMod N` with spatial period `L`:
$$u_j = -\frac{2\pi i}{N L} \sum_{\substack{l \in \mathbb{Z}/N\mathbb{Z} \\ j + l \text{ odd}}}
  \gamma_l \cot\!\left(\frac{\pi}{L}(z_j - z_l)\right).$$ -/
@[expose] noncomputable def birkhoffRottAltQuadPeriod (N : ℕ) [NeZero N] (L : ℝ)
    (gamma : ZMod N → ℝ) (z : ZMod N → ℂ) (j : ZMod N) : ℂ :=
  -(2 * (Real.pi : ℂ) * Complex.I / ((N : ℂ) * (L : ℂ))) *
    ∑ l : ZMod N with Odd (j.val + l.val),
      (gamma l : ℂ) * Complex.cot (((Real.pi : ℂ) / (L : ℂ)) * (z j - z l))

/-- Unapplied definitional equation for `Quadrature.birkhoffRottAltQuadPeriod`. -/
theorem birkhoffRottAltQuadPeriod_def :
    birkhoffRottAltQuadPeriod =
      fun (N : ℕ) [NeZero N] (L : ℝ) (gamma : ZMod N → ℝ) (z : ZMod N → ℂ) (j : ZMod N) ↦
        -(2 * (Real.pi : ℂ) * Complex.I / ((N : ℂ) * (L : ℂ))) *
          ∑ l : ZMod N with Odd (j.val + l.val),
            (gamma l : ℂ) * Complex.cot (((Real.pi : ℂ) / (L : ℂ)) * (z j - z l)) := rfl

/-- Applied definitional equation for `Quadrature.birkhoffRottAltQuadPeriod`. -/
@[simp] theorem birkhoffRottAltQuadPeriod_apply (N : ℕ) [NeZero N] (L : ℝ)
    (gamma : ZMod N → ℝ) (z : ZMod N → ℂ) (j : ZMod N) :
    birkhoffRottAltQuadPeriod N L gamma z j =
      -(2 * (Real.pi : ℂ) * Complex.I / ((N : ℂ) * (L : ℂ))) *
        ∑ l : ZMod N with Odd (j.val + l.val),
          (gamma l : ℂ) * Complex.cot (((Real.pi : ℂ) / (L : ℂ)) * (z j - z l)) := rfl

/-- Unit-period (`L = 1`) alternate-point Birkhoff–Rott quadrature velocity on `ZMod N`. -/
@[expose] noncomputable def birkhoffRottAltQuad (N : ℕ) [NeZero N]
    (gamma : ZMod N → ℝ) (z : ZMod N → ℂ) (j : ZMod N) : ℂ :=
  birkhoffRottAltQuadPeriod N 1 gamma z j

/-- Unapplied definitional equation for `Quadrature.birkhoffRottAltQuad`. -/
theorem birkhoffRottAltQuad_def :
    birkhoffRottAltQuad =
      fun (N : ℕ) [NeZero N] (gamma : ZMod N → ℝ) (z : ZMod N → ℂ) (j : ZMod N) ↦
        birkhoffRottAltQuadPeriod N 1 gamma z j := rfl

/-- Applied definitional equation for `Quadrature.birkhoffRottAltQuad`. -/
@[simp] theorem birkhoffRottAltQuad_apply (N : ℕ) [NeZero N]
    (gamma : ZMod N → ℝ) (z : ZMod N → ℂ) (j : ZMod N) :
    birkhoffRottAltQuad N gamma z j = birkhoffRottAltQuadPeriod N 1 gamma z j := rfl

/-! ### Periodic centered finite differences and flat-interface dispersion -/

/-- Second-order periodic centered second finite difference on `ZMod N` with grid spacing `h`:
$(y_{j + 1} - 2 y_j + y_{j - 1}) / h^2$. -/
@[expose] noncomputable def centeredSecondDiffPeriodic {N : ℕ}
    (h : ℝ) (y : ZMod N → ℂ) (j : ZMod N) : ℂ :=
  (y (j + 1) - 2 * y j + y (j - 1)) / (h : ℂ) ^ 2

/-- Unapplied definitional equation for `Quadrature.centeredSecondDiffPeriodic`. -/
theorem centeredSecondDiffPeriodic_def :
    @centeredSecondDiffPeriodic =
      fun (_ : ℕ) (h : ℝ) (y : ZMod _ → ℂ) (j : ZMod _) ↦
        (y (j + 1) - 2 * y j + y (j - 1)) / (h : ℂ) ^ 2 := rfl

/-- Applied definitional equation for `Quadrature.centeredSecondDiffPeriodic`. -/
@[simp] theorem centeredSecondDiffPeriodic_apply {N : ℕ}
    (h : ℝ) (y : ZMod N → ℂ) (j : ZMod N) :
    centeredSecondDiffPeriodic h y j = (y (j + 1) - 2 * y j + y (j - 1)) / (h : ℂ) ^ 2 := rfl

/-- Second-order periodic centered first finite difference on `ZMod N` with grid spacing `h`:
$(y_{j + 1} - y_{j - 1}) / (2 h)$. -/
@[expose] noncomputable def centeredFirstDiffPeriodic {N : ℕ}
    (h : ℝ) (y : ZMod N → ℂ) (j : ZMod N) : ℂ :=
  (y (j + 1) - y (j - 1)) / (2 * (h : ℂ))

/-- Unapplied definitional equation for `Quadrature.centeredFirstDiffPeriodic`. -/
theorem centeredFirstDiffPeriodic_def :
    @centeredFirstDiffPeriodic =
      fun (_ : ℕ) (h : ℝ) (y : ZMod _ → ℂ) (j : ZMod _) ↦
        (y (j + 1) - y (j - 1)) / (2 * (h : ℂ)) := rfl

/-- Applied definitional equation for `Quadrature.centeredFirstDiffPeriodic`. -/
@[simp] theorem centeredFirstDiffPeriodic_apply {N : ℕ}
    (h : ℝ) (y : ZMod N → ℂ) (j : ZMod N) :
    centeredFirstDiffPeriodic h y j = (y (j + 1) - y (j - 1)) / (2 * (h : ℂ)) := rfl

private noncomputable def unitMode (N : ℕ) (m : ℤ) (i : ZMod N) : ℂ :=
  Complex.exp (Complex.I * (m : ℂ) * (i.val : ℂ) * ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ))

private lemma exp_int_mul_two_pi_mul_I (n : ℤ) :
    Complex.exp ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 := by
  rw [Complex.exp_intCast_mul, Complex.exp_two_pi_mul_I, one_zpow]

private lemma unitMode_add_nat {N : ℕ} [NeZero N] (m : ℤ) (i : ZMod N) (d : ℕ) :
    unitMode N m (i + (d : ZMod N)) =
      Complex.exp (Complex.I * (m : ℂ) * (d : ℂ) * ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ)) *
        unitMode N m i := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hval : (i + (d : ZMod N)).val = (i.val + d) % N := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  let q : ℕ := (i.val + d) / N
  have hdiv : i.val + d = (i + (d : ZMod N)).val + q * N := by rw [hval, Nat.mod_add_div']
  have hdivC : (i.val : ℂ) + (d : ℂ) =
      ((i + (d : ZMod N)).val : ℂ) + (q : ℂ) * (N : ℂ) := by exact_mod_cast hdiv
  rw [unitMode, unitMode, ← Complex.exp_add]
  have harg : Complex.I * (m : ℂ) * (d : ℂ) * ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) +
      Complex.I * (m : ℂ) * (i.val : ℂ) * ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) =
      Complex.I * (m : ℂ) * ((i + (d : ZMod N)).val : ℂ) * ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) +
      ((m * (q : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    have h1 : Complex.I * (m : ℂ) * (d : ℂ) * ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) +
        Complex.I * (m : ℂ) * (i.val : ℂ) * ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) =
        Complex.I * (m : ℂ) * ((i.val : ℂ) + (d : ℂ)) * ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) := by
      ring
    rw [h1, hdivC]; push_cast; field_simp [hN0]
  rw [harg, Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]

private lemma unitMode_add_one {N : ℕ} [NeZero N] (m : ℤ) (i : ZMod N) :
    unitMode N m (i + 1) =
      Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ)) *
        unitMode N m i := by
  simpa using unitMode_add_nat m i 1

private lemma unitMode_sub_one {N : ℕ} [NeZero N] (m : ℤ) (i : ZMod N) :
    unitMode N m (i - 1) =
      Complex.exp (-Complex.I * (m : ℂ) * ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ)) *
        unitMode N m i := by
  have hi : (i - 1) + 1 = i := sub_add_cancel i 1
  have h := unitMode_add_one m (i - 1)
  rw [hi] at h
  apply mul_left_cancel₀ (Complex.exp_ne_zero _)
  rw [← h, ← mul_assoc, ← Complex.exp_add]
  have hzero : Complex.I * (m : ℂ) * ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) +
      -Complex.I * (m : ℂ) * ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) = 0 := by ring
  rw [hzero, Complex.exp_zero, one_mul]

private lemma centeredSecondDiffPeriodic_unitMode {N : ℕ} [NeZero N] (h : ℝ) (m : ℤ) (i : ZMod N) :
    centeredSecondDiffPeriodic h (unitMode N m) i =
      ((-2 * (1 - Real.cos ((m : ℝ) * (2 * Real.pi / (N : ℝ)))) / h ^ 2 : ℝ) : ℂ) *
        unitMode N m i := by
  rw [centeredSecondDiffPeriodic_apply, unitMode_add_one, unitMode_sub_one]
  set θ : ℝ := (m : ℝ) * (2 * Real.pi / (N : ℝ))
  have hcos : Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-Complex.I * (θ : ℂ)) =
      2 * (Real.cos θ : ℂ) := by
    simp only [Complex.ofReal_cos, Complex.cos]
    have h1 : (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) := mul_comm _ _
    have h2 : -(θ : ℂ) * Complex.I = -Complex.I * (θ : ℂ) := by ring
    rw [h1, h2]; ring
  have harg1 : Complex.I * (m : ℂ) * ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) = Complex.I * (θ : ℂ) := by
    dsimp [θ]; push_cast; ring
  have harg2 : -Complex.I * (m : ℂ) * ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) = -Complex.I * (θ : ℂ) := by
    dsimp [θ]; push_cast; ring
  rw [harg1, harg2]
  calc
    (Complex.exp (Complex.I * (θ : ℂ)) * unitMode N m i - 2 * unitMode N m i +
        Complex.exp (-Complex.I * (θ : ℂ)) * unitMode N m i) / (h : ℂ) ^ 2
      = ((Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-Complex.I * (θ : ℂ)) - 2) /
          (h : ℂ) ^ 2) * unitMode N m i := by ring
    _ = ((-2 * (1 - Real.cos θ) / h ^ 2 : ℝ) : ℂ) * unitMode N m i := by
        rw [hcos]; push_cast; ring

private lemma centeredFirstDiffPeriodic_unitMode {N : ℕ} [NeZero N] (h : ℝ) (m : ℤ) (i : ZMod N) :
    centeredFirstDiffPeriodic h (unitMode N m) i =
      Complex.I * (((2 * Real.sin ((m : ℝ) * (2 * Real.pi / (N : ℝ))) / (2 * h) : ℝ) : ℂ)) *
        unitMode N m i := by
  rw [centeredFirstDiffPeriodic_apply, unitMode_add_one, unitMode_sub_one]
  set θ : ℝ := (m : ℝ) * (2 * Real.pi / (N : ℝ))
  have hsin : Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-Complex.I * (θ : ℂ)) =
      2 * Complex.I * (Real.sin θ : ℂ) := by
    simp only [Complex.ofReal_sin, Complex.sin]
    have h1 : (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) := mul_comm _ _
    have h2 : -(θ : ℂ) * Complex.I = -Complex.I * (θ : ℂ) := by ring
    rw [h1, h2, mul_div_assoc', ← mul_assoc]
    field_simp
    rw [Complex.I_sq]; ring
  have harg1 : Complex.I * (m : ℂ) * ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) = Complex.I * (θ : ℂ) := by
    dsimp [θ]; push_cast; ring
  have harg2 : -Complex.I * (m : ℂ) * ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) = -Complex.I * (θ : ℂ) := by
    dsimp [θ]; push_cast; ring
  rw [harg1, harg2]
  calc
    (Complex.exp (Complex.I * (θ : ℂ)) * unitMode N m i -
        Complex.exp (-Complex.I * (θ : ℂ)) * unitMode N m i) / (2 * (h : ℂ))
      = ((Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-Complex.I * (θ : ℂ))) /
          (2 * (h : ℂ))) * unitMode N m i := by ring
    _ = Complex.I * (((2 * Real.sin θ / (2 * h) : ℝ) : ℂ)) * unitMode N m i := by
        rw [hsin]; push_cast; ring

private lemma cot_add_nat_mul_pi (z : ℂ) (q : ℕ) :
    Complex.cot (z + (q : ℕ) * (Real.pi : ℂ)) = Complex.cot z := by
  have hpow_inv : ((-1 : ℂ) ^ q)⁻¹ = (-1 : ℂ) ^ q := by rw [← inv_pow, inv_neg, inv_one]
  have h1 : (z + (q : ℕ) * (Real.pi : ℂ)) * Complex.I =
      z * Complex.I + (q : ℂ) * (Real.pi : ℂ) * Complex.I := by ring
  have h2 : -(z + (q : ℕ) * (Real.pi : ℂ)) * Complex.I =
      -z * Complex.I + -((q : ℂ) * (Real.pi : ℂ) * Complex.I) := by ring
  have hcos : Complex.cos (z + (q : ℕ) * (Real.pi : ℂ)) = (-1 : ℂ) ^ q * Complex.cos z := by
    rw [Complex.cos, Complex.cos, h1, h2, Complex.exp_add, Complex.exp_add, Complex.exp_neg,
      exp_nat_mul_pi_mul_I, hpow_inv]; ring
  have hsin : Complex.sin (z + (q : ℕ) * (Real.pi : ℂ)) = (-1 : ℂ) ^ q * Complex.sin z := by
    rw [Complex.sin, Complex.sin, h1, h2, Complex.exp_add, Complex.exp_add, Complex.exp_neg,
      exp_nat_mul_pi_mul_I, hpow_inv]; ring
  rw [Complex.cot, Complex.cot, hcos, hsin, mul_div_mul_left _ _ (pow_ne_zero q (by norm_num))]

private lemma odd_parity_bijection {M : ℕ} (hM : 1 ≤ M) (j : ZMod (2 * M))
    (f : ZMod (2 * M) → ℂ) :
    have _ : NeZero (2 * M) := ⟨by omega⟩
    (∑ l : ZMod (2 * M) with Odd (j.val + l.val), f l) =
      ∑ r : Fin M, f (j + ((2 * (r : ℕ) + 1 : ℕ) : ZMod (2 * M))) := by
  intro _
  symm
  refine Finset.sum_nbij'
    (fun r : Fin M ↦ j + ((2 * (r : ℕ) + 1 : ℕ) : ZMod (2 * M)))
    (fun l : ZMod (2 * M) ↦ ⟨(l - j).val / 2, Nat.div_lt_of_lt_mul (ZMod.val_lt (l - j))⟩)
    (fun r _ ↦ ?_)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun r _ ↦ ?_)
    (fun l hl ↦ ?_)
    (fun _ _ ↦ rfl)
  · rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hr_lt : 2 * (r : ℕ) + 1 < 2 * M := by omega
    have hval : (j + ((2 * (r : ℕ) + 1 : ℕ) : ZMod (2 * M))).val =
        (j.val + (2 * (r : ℕ) + 1)) % (2 * M) := by
      rw [ZMod.val_add, ZMod.val_natCast_of_lt hr_lt]
    rw [Nat.odd_iff, hval, Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 M), ← Nat.add_mod]
    omega
  · apply Fin.ext
    have hr_lt : 2 * (r : ℕ) + 1 < 2 * M := by omega
    dsimp only
    rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hr_lt]
    omega
  · rw [Finset.mem_filter] at hl
    have hodd_jl : Odd (j.val + l.val) := hl.2
    have hval_eq : (j.val + (l - j).val) % (2 * M) = l.val := by
      rw [← ZMod.val_add, add_sub_cancel]
    have hmod2 : (j.val + (l - j).val) % 2 = l.val % 2 := by
      rw [← hval_eq, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 M)]
    have hodd_diff : Odd (l - j).val := by rw [Nat.odd_iff] at hodd_jl ⊢; omega
    have hrecon : 2 * ((l - j).val / 2) + 1 = (l - j).val := by
      rw [Nat.odd_iff] at hodd_diff; omega
    dsimp only
    rw [hrecon, ZMod.natCast_zmod_val, add_sub_cancel]

private lemma sum_unitMode_odd_cot {M : ℕ} (hM : 1 ≤ M) {L : ℝ} (hL : 0 < L)
    (m : ℤ) (j : ZMod (2 * M)) :
    have _ : NeZero (2 * M) := ⟨by omega⟩
    let N : ℕ := 2 * M
    let ds : ℝ := L / (N : ℝ)
    let z₀ : ZMod N → ℂ := fun i ↦ (((i.val : ℝ) * ds : ℝ) : ℂ)
    (∑ l : ZMod N with Odd (j.val + l.val),
        unitMode N m l * Complex.cot (((Real.pi : ℂ) / (L : ℂ)) * (z₀ j - z₀ l))) =
      -unitMode N m j * cotangentOddRootSum M (-m) := by
  intro _ N ds z₀
  rw [odd_parity_bijection hM j, cotangentOddRootSum_apply, neg_mul, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun r _ ↦ ?_)
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL0 : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hr_lt : 2 * (r : ℕ) + 1 < N := by dsimp [N]; omega
  have hmode : unitMode N m (j + ((2 * (r : ℕ) + 1 : ℕ) : ZMod N)) =
      unitMode N m j *
        Complex.exp (-Complex.I * ((-m : ℤ) : ℂ) * ((2 * (r : ℕ) + 1 : ℕ) : ℂ) *
          (Real.pi : ℂ) / (M : ℂ)) := by
    rw [unitMode_add_nat, mul_comm]
    congr 2; dsimp [N]; push_cast; field_simp [hM0]
  set l : ZMod N := j + ((2 * (r : ℕ) + 1 : ℕ) : ZMod N)
  have hl_val : l.val = (j.val + (2 * (r : ℕ) + 1)) % N := by
    dsimp [l]; rw [ZMod.val_add, ZMod.val_natCast_of_lt hr_lt]
  let q : ℕ := (j.val + (2 * (r : ℕ) + 1)) / N
  have hdiv : j.val + (2 * (r : ℕ) + 1) = l.val + q * N := by rw [hl_val, Nat.mod_add_div']
  have hcot_arg : ((Real.pi : ℂ) / (L : ℂ)) * (z₀ j - z₀ l) =
      -(((2 * (r : ℕ) + 1 : ℕ) : ℂ) * (Real.pi : ℂ) / (2 * (M : ℂ))) +
        (q : ℕ) * (Real.pi : ℂ) := by
    dsimp [z₀, ds]
    have hdivC : (j.val : ℂ) + ((2 * (r : ℕ) + 1 : ℕ) : ℂ) =
        (l.val : ℂ) + (q : ℂ) * (N : ℂ) := by exact_mod_cast hdiv
    have hsubC : (j.val : ℂ) - (l.val : ℂ) =
        -((2 * (r : ℕ) + 1 : ℕ) : ℂ) + (q : ℂ) * (N : ℂ) := by linear_combination hdivC
    have hN2M : (N : ℂ) = 2 * (M : ℂ) := by dsimp [N]; push_cast; ring
    have hsub_prod : (((j.val : ℝ) * (L / (N : ℝ)) : ℝ) : ℂ) -
        (((l.val : ℝ) * (L / (N : ℝ)) : ℝ) : ℂ) =
        ((j.val : ℂ) - (l.val : ℂ)) * ((L : ℂ) / (N : ℂ)) := by push_cast; ring
    rw [hsub_prod, hsubC, hN2M]
    field_simp [hL0, hM0]
  have hcot : Complex.cot (((Real.pi : ℂ) / (L : ℂ)) * (z₀ j - z₀ l)) =
      -Complex.cot (((2 * (r : ℕ) + 1 : ℕ) : ℂ) * (Real.pi : ℂ) / (2 * (M : ℂ))) := by
    rw [hcot_arg, cot_add_nat_mul_pi, Complex.cot, Complex.cos_neg, Complex.sin_neg, div_neg,
      ← Complex.cot]
  rw [hmode, hcot]; ring

private lemma birkhoffRottAltQuadPeriod_flat_mode_aux
    {M : ℕ} (hM : 1 ≤ M) {L : ℝ} (hL : 0 < L) (S : ℝ) {k : ℕ} (hk : k ≤ M)
    {s : ℤ} (hs : s = 1 ∨ s = -1) (j : ZMod (2 * M)) :
    have _ : NeZero (2 * M) := ⟨by omega⟩
    let N : ℕ := 2 * M
    let dAlpha : ℝ := 2 * Real.pi / (N : ℝ)
    let ds : ℝ := L / (N : ℝ)
    let m : ℤ := s * (k : ℤ)
    let kappaC : ZMod N → ℂ := centeredSecondDiffPeriodic ds (unitMode N m)
    let gammaC : ZMod N → ℂ := fun i ↦ (S : ℂ) * centeredFirstDiffPeriodic dAlpha kappaC i
    let z₀ : ZMod N → ℂ := fun i ↦ (((i.val : ℝ) * ds : ℝ) : ℂ)
    (-(2 * (Real.pi : ℂ) * Complex.I / ((N : ℂ) * (L : ℂ))) *
        ∑ l : ZMod N with Odd (j.val + l.val),
          gammaC l * Complex.cot (((Real.pi : ℂ) / (L : ℂ)) * (z₀ j - z₀ l))) =
      Complex.I *
        (((S * (N : ℝ) ^ 3 / L ^ 3) *
          (1 - Real.cos ((k : ℝ) * dAlpha)) * Real.sin ((k : ℝ) * dAlpha) : ℝ) : ℂ) *
        unitMode N m j := by
  intro _ N dAlpha ds m kappaC gammaC z₀
  have hgamma_eval : ∀ i : ZMod N,
      gammaC i =
        ((S : ℂ) * Complex.I *
          (((2 * Real.sin ((m : ℝ) * dAlpha) / (2 * dAlpha) : ℝ) : ℂ)) *
          (((-2 * (1 - Real.cos ((m : ℝ) * dAlpha)) / ds ^ 2 : ℝ) : ℂ))) *
        unitMode N m i := by
    intro i
    dsimp only [gammaC, kappaC]
    rw [centeredFirstDiffPeriodic_apply]
    simp_rw [centeredSecondDiffPeriodic_unitMode]
    have hlin :
        (((-2 * (1 - Real.cos ((m : ℝ) * dAlpha)) / ds ^ 2 : ℝ) : ℂ) * unitMode N m (i + 1) -
          ((-2 * (1 - Real.cos ((m : ℝ) * dAlpha)) / ds ^ 2 : ℝ) : ℂ) * unitMode N m (i - 1)) /
          (2 * (dAlpha : ℂ)) =
        (((-2 * (1 - Real.cos ((m : ℝ) * dAlpha)) / ds ^ 2 : ℝ) : ℂ)) *
          centeredFirstDiffPeriodic dAlpha (unitMode N m) i := by
      rw [centeredFirstDiffPeriodic_apply]; ring
    rw [hlin, centeredFirstDiffPeriodic_unitMode]; ring
  simp_rw [hgamma_eval]
  have hpull :
      (∑ l : ZMod N with Odd (j.val + l.val),
        (((S : ℂ) * Complex.I *
          (((2 * Real.sin ((m : ℝ) * dAlpha) / (2 * dAlpha) : ℝ) : ℂ)) *
          (((-2 * (1 - Real.cos ((m : ℝ) * dAlpha)) / ds ^ 2 : ℝ) : ℂ))) *
          unitMode N m l) *
          Complex.cot (((Real.pi : ℂ) / (L : ℂ)) * (z₀ j - z₀ l))) =
      ((S : ℂ) * Complex.I *
        (((2 * Real.sin ((m : ℝ) * dAlpha) / (2 * dAlpha) : ℝ) : ℂ)) *
        (((-2 * (1 - Real.cos ((m : ℝ) * dAlpha)) / ds ^ 2 : ℝ) : ℂ))) *
      ∑ l : ZMod N with Odd (j.val + l.val),
        unitMode N m l * Complex.cot (((Real.pi : ℂ) / (L : ℂ)) * (z₀ j - z₀ l)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ ↦ by ring)
  rw [hpull, sum_unitMode_odd_cot hM hL m j]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have hm0 : m = 0 := by dsimp [m]; simp
    simp [hm0]
  · by_cases hkM : k = M
    · have hargM : (k : ℝ) * dAlpha = Real.pi := by
        rw [hkM]
        dsimp [dAlpha, N]
        have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp [hM0]
      have harg_m : (m : ℝ) * dAlpha = (s : ℝ) * Real.pi := by
        dsimp [m]; push_cast; rw [mul_assoc, hargM]
      have hsin_m : Real.sin ((m : ℝ) * dAlpha) = 0 := by
        rw [harg_m]
        rcases hs with rfl | rfl <;> simp [Real.sin_pi]
      simp [hargM, hsin_m, Real.sin_pi]
    · have hk_lt : k < M := lt_of_le_of_ne hk hkM
      have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hL0 : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
      have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hN2M : (N : ℂ) = 2 * (M : ℂ) := by dsimp [N]; push_cast; ring
      set c : ℝ := Real.cos ((k : ℝ) * dAlpha)
      set sn : ℝ := Real.sin ((k : ℝ) * dAlpha)
      rcases hs with rfl | rfl
      · have hm_eq : m = (k : ℤ) := one_mul _
        rw [hm_eq, cotangentOddRootSum_neg_nat hk0 hk_lt]
        have hc_eq : Real.cos (((k : ℤ) : ℝ) * dAlpha) = c := rfl
        have hsn_eq : Real.sin (((k : ℤ) : ℝ) * dAlpha) = sn := rfl
        rw [hc_eq, hsn_eq]
        dsimp [dAlpha, ds]; push_cast; rw [hN2M]; field_simp [hL0, hM0, hpi0]
        rw [Complex.I_sq]; ring
      · have hm_eq : m = -(k : ℤ) := by dsimp [m]; ring
        rw [hm_eq, neg_neg, cotangentOddRootSum_eq hk0 hk_lt]
        have hcos_neg : Real.cos (((-(k : ℤ) : ℤ) : ℝ) * dAlpha) = c := by
          have : (((-(k : ℤ) : ℤ) : ℝ) * dAlpha) = -((k : ℝ) * dAlpha) := by push_cast; ring
          rw [this, Real.cos_neg]
        have hsin_neg : Real.sin (((-(k : ℤ) : ℤ) : ℝ) * dAlpha) = -sn := by
          have : (((-(k : ℤ) : ℤ) : ℝ) * dAlpha) = -((k : ℝ) * dAlpha) := by push_cast; ring
          rw [this, Real.sin_neg]
        rw [hcos_neg, hsin_neg]
        dsimp [dAlpha, ds]; push_cast; rw [hN2M]; field_simp [hL0, hM0, hpi0]
        rw [Complex.I_sq]; ring

/-- Exact flat-interface spectral action of the alternate-point Birkhoff–Rott operator on a
cosine standing mode $y_i = \cos(k i \Delta\alpha)$ ($0 \le k \le M$, $N = 2M$). -/
theorem birkhoffRottAltQuadPeriod_flat_cos_mode
    {M : ℕ} (hM : 1 ≤ M) {L : ℝ} (hL : 0 < L) (S : ℝ) {k : ℕ} (hk : k ≤ M)
    (j : ZMod (2 * M)) :
    have _ : NeZero (2 * M) := ⟨by omega⟩
    let N : ℕ := 2 * M
    let dAlpha : ℝ := 2 * Real.pi / (N : ℝ)
    let ds : ℝ := L / (N : ℝ)
    let y : ZMod N → ℝ := fun i ↦ Real.cos ((k : ℝ) * (i.val : ℝ) * dAlpha)
    let kappa : ZMod N → ℝ := fun i ↦ (y (i + 1) - 2 * y i + y (i - 1)) / ds ^ 2
    let gamma : ZMod N → ℝ := fun i ↦ S * ((kappa (i + 1) - kappa (i - 1)) / (2 * dAlpha))
    let z₀ : ZMod N → ℂ := fun i ↦ (((i.val : ℝ) * ds : ℝ) : ℂ)
    birkhoffRottAltQuadPeriod N L gamma z₀ j =
      Complex.I *
        (((S * (N : ℝ) ^ 3 / L ^ 3) *
          (1 - Real.cos ((k : ℝ) * dAlpha)) * Real.sin ((k : ℝ) * dAlpha) : ℝ) : ℂ) *
        (y j : ℂ) := by
  intro _ N dAlpha ds y kappa gamma z₀
  have hyC : ∀ i : ZMod N, (y i : ℂ) = (unitMode N k i + unitMode N (-k) i) / 2 := by
    intro i
    dsimp only [y, unitMode, dAlpha, N]
    simp only [Complex.ofReal_cos, Complex.cos]
    congr 1; push_cast; congr 1 <;> ring
  have hkappaC : ∀ i : ZMod N,
      (kappa i : ℂ) =
        (centeredSecondDiffPeriodic ds (unitMode N k) i +
          centeredSecondDiffPeriodic ds (unitMode N (-k)) i) / 2 := by
    intro i
    dsimp only [kappa]
    rw [centeredSecondDiffPeriodic_apply, centeredSecondDiffPeriodic_apply]
    push_cast; rw [hyC (i + 1), hyC i, hyC (i - 1)]; ring
  have hgammaC : ∀ i : ZMod N,
      (gamma i : ℂ) =
        ((S : ℂ) * centeredFirstDiffPeriodic dAlpha
            (centeredSecondDiffPeriodic ds (unitMode N k)) i +
          (S : ℂ) * centeredFirstDiffPeriodic dAlpha
            (centeredSecondDiffPeriodic ds (unitMode N (-k))) i) / 2 := by
    intro i
    dsimp only [gamma]
    rw [centeredFirstDiffPeriodic_apply, centeredFirstDiffPeriodic_apply]
    push_cast; rw [hkappaC (i + 1), hkappaC (i - 1)]; ring
  have hhalf : ∀ g : ZMod N → ℂ,
      (∑ l : ZMod N with Odd (j.val + l.val),
        g l * (2 : ℂ)⁻¹ * Complex.cot ((Real.pi : ℂ) * (L : ℂ)⁻¹ * (z₀ j - z₀ l))) =
      (∑ l : ZMod N with Odd (j.val + l.val),
        g l * Complex.cot ((Real.pi : ℂ) * (L : ℂ)⁻¹ * (z₀ j - z₀ l))) * (2 : ℂ)⁻¹ := by
    intro g
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun l _ ↦ by ring)
  rw [birkhoffRottAltQuadPeriod_apply]
  simp only [hgammaC, div_eq_mul_inv, add_mul, Finset.sum_add_distrib]
  rw [hhalf, hhalf]
  have hpos := birkhoffRottAltQuadPeriod_flat_mode_aux hM hL S hk (Or.inl rfl) j
  have hneg := birkhoffRottAltQuadPeriod_flat_mode_aux hM hL S hk (Or.inr rfl) j
  simp only [one_mul, neg_one_mul] at hpos hneg
  dsimp only [N, dAlpha, ds, z₀] at *
  calc
    -(2 * (Real.pi : ℂ) * Complex.I * (((2 * M : ℕ) : ℂ) * (L : ℂ))⁻¹) *
        ((∑ l : ZMod (2 * M) with Odd (j.val + l.val),
            (S : ℂ) * centeredFirstDiffPeriodic (2 * Real.pi / ((2 * M : ℕ) : ℝ))
              (centeredSecondDiffPeriodic (L / ((2 * M : ℕ) : ℝ)) (unitMode (2 * M) k)) l *
              Complex.cot ((Real.pi : ℂ) * (L : ℂ)⁻¹ *
                (((j.val : ℝ) * (L / ((2 * M : ℕ) : ℝ)) : ℝ) -
                  ((l.val : ℝ) * (L / ((2 * M : ℕ) : ℝ)) : ℝ)))) * (2 : ℂ)⁻¹ +
          (∑ l : ZMod (2 * M) with Odd (j.val + l.val),
            (S : ℂ) * centeredFirstDiffPeriodic (2 * Real.pi / ((2 * M : ℕ) : ℝ))
              (centeredSecondDiffPeriodic (L / ((2 * M : ℕ) : ℝ)) (unitMode (2 * M) (-k))) l *
              Complex.cot ((Real.pi : ℂ) * (L : ℂ)⁻¹ *
                (((j.val : ℝ) * (L / ((2 * M : ℕ) : ℝ)) : ℝ) -
                  ((l.val : ℝ) * (L / ((2 * M : ℕ) : ℝ)) : ℝ)))) * (2 : ℂ)⁻¹)
      = ((-(2 * (Real.pi : ℂ) * Complex.I / (((2 * M : ℕ) : ℂ) * (L : ℂ))) *
            ∑ l : ZMod (2 * M) with Odd (j.val + l.val),
              (S : ℂ) * centeredFirstDiffPeriodic (2 * Real.pi / ((2 * M : ℕ) : ℝ))
                (centeredSecondDiffPeriodic (L / ((2 * M : ℕ) : ℝ)) (unitMode (2 * M) k)) l *
                Complex.cot (((Real.pi : ℂ) / (L : ℂ)) *
                  (((j.val : ℝ) * (L / ((2 * M : ℕ) : ℝ)) : ℝ) -
                    ((l.val : ℝ) * (L / ((2 * M : ℕ) : ℝ)) : ℝ)))) +
          (-(2 * (Real.pi : ℂ) * Complex.I / (((2 * M : ℕ) : ℂ) * (L : ℂ))) *
            ∑ l : ZMod (2 * M) with Odd (j.val + l.val),
              (S : ℂ) * centeredFirstDiffPeriodic (2 * Real.pi / ((2 * M : ℕ) : ℝ))
                (centeredSecondDiffPeriodic (L / ((2 * M : ℕ) : ℝ)) (unitMode (2 * M) (-k))) l *
                Complex.cot (((Real.pi : ℂ) / (L : ℂ)) *
                  (((j.val : ℝ) * (L / ((2 * M : ℕ) : ℝ)) : ℝ) -
                    ((l.val : ℝ) * (L / ((2 * M : ℕ) : ℝ)) : ℝ))))) / 2 := by ring
    _ = (Complex.I *
          (((S * ((2 * M : ℕ) : ℝ) ^ 3 / L ^ 3) *
            (1 - Real.cos ((k : ℝ) * (2 * Real.pi / ((2 * M : ℕ) : ℝ)))) *
            Real.sin ((k : ℝ) * (2 * Real.pi / ((2 * M : ℕ) : ℝ))) : ℝ) : ℂ) *
          unitMode (2 * M) k j +
        Complex.I *
          (((S * ((2 * M : ℕ) : ℝ) ^ 3 / L ^ 3) *
            (1 - Real.cos ((k : ℝ) * (2 * Real.pi / ((2 * M : ℕ) : ℝ)))) *
            Real.sin ((k : ℝ) * (2 * Real.pi / ((2 * M : ℕ) : ℝ))) : ℝ) : ℂ) *
          unitMode (2 * M) (-k) j) / 2 := by rw [hpos, hneg]
    _ = Complex.I *
          (((S * ((2 * M : ℕ) : ℝ) ^ 3 / L ^ 3) *
            (1 - Real.cos ((k : ℝ) * (2 * Real.pi / ((2 * M : ℕ) : ℝ)))) *
            Real.sin ((k : ℝ) * (2 * Real.pi / ((2 * M : ℕ) : ℝ))) : ℝ) : ℂ) *
          (y j : ℂ) := by rw [hyC j]; ring

/-- Exact flat-interface spectral action of the alternate-point Birkhoff–Rott operator on a
sine standing mode $y_i = \sin(k i \Delta\alpha)$ ($0 \le k \le M$, $N = 2M$). -/
theorem birkhoffRottAltQuadPeriod_flat_sin_mode
    {M : ℕ} (hM : 1 ≤ M) {L : ℝ} (hL : 0 < L) (S : ℝ) {k : ℕ} (hk : k ≤ M)
    (j : ZMod (2 * M)) :
    have _ : NeZero (2 * M) := ⟨by omega⟩
    let N : ℕ := 2 * M
    let dAlpha : ℝ := 2 * Real.pi / (N : ℝ)
    let ds : ℝ := L / (N : ℝ)
    let y : ZMod N → ℝ := fun i ↦ Real.sin ((k : ℝ) * (i.val : ℝ) * dAlpha)
    let kappa : ZMod N → ℝ := fun i ↦ (y (i + 1) - 2 * y i + y (i - 1)) / ds ^ 2
    let gamma : ZMod N → ℝ := fun i ↦ S * ((kappa (i + 1) - kappa (i - 1)) / (2 * dAlpha))
    let z₀ : ZMod N → ℂ := fun i ↦ (((i.val : ℝ) * ds : ℝ) : ℂ)
    birkhoffRottAltQuadPeriod N L gamma z₀ j =
      Complex.I *
        (((S * (N : ℝ) ^ 3 / L ^ 3) *
          (1 - Real.cos ((k : ℝ) * dAlpha)) * Real.sin ((k : ℝ) * dAlpha) : ℝ) : ℂ) *
        (y j : ℂ) := by
  intro _ N dAlpha ds y kappa gamma z₀
  have hyC : ∀ i : ZMod N,
      (y i : ℂ) = (unitMode N (-k) i - unitMode N k i) * Complex.I / 2 := by
    intro i
    dsimp only [y, unitMode, dAlpha, N]
    simp only [Complex.ofReal_sin, Complex.sin]
    congr 2; push_cast; congr 1 <;> ring
  have hkappaC : ∀ i : ZMod N,
      (kappa i : ℂ) =
        (centeredSecondDiffPeriodic ds (unitMode N (-k)) i -
          centeredSecondDiffPeriodic ds (unitMode N k) i) * Complex.I / 2 := by
    intro i
    dsimp only [kappa]
    rw [centeredSecondDiffPeriodic_apply, centeredSecondDiffPeriodic_apply]
    push_cast; rw [hyC (i + 1), hyC i, hyC (i - 1)]; ring
  have hgammaC : ∀ i : ZMod N,
      (gamma i : ℂ) =
        ((S : ℂ) * centeredFirstDiffPeriodic dAlpha
            (centeredSecondDiffPeriodic ds (unitMode N (-k))) i -
          (S : ℂ) * centeredFirstDiffPeriodic dAlpha
            (centeredSecondDiffPeriodic ds (unitMode N k)) i) * Complex.I / 2 := by
    intro i
    dsimp only [gamma]
    rw [centeredFirstDiffPeriodic_apply, centeredFirstDiffPeriodic_apply]
    push_cast; rw [hkappaC (i + 1), hkappaC (i - 1)]; ring
  have hhalf : ∀ g : ZMod N → ℂ,
      (∑ l : ZMod N with Odd (j.val + l.val),
        g l * Complex.I * (2 : ℂ)⁻¹ * Complex.cot ((Real.pi : ℂ) * (L : ℂ)⁻¹ * (z₀ j - z₀ l))) =
      ((∑ l : ZMod N with Odd (j.val + l.val),
        g l * Complex.cot ((Real.pi : ℂ) * (L : ℂ)⁻¹ * (z₀ j -
          z₀ l))) * Complex.I) * (2 : ℂ)⁻¹ := by
    intro g
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun l _ ↦ by ring)
  rw [birkhoffRottAltQuadPeriod_apply]
  simp only [hgammaC, div_eq_mul_inv, sub_mul, Finset.sum_sub_distrib]
  rw [hhalf, hhalf]
  have hpos := birkhoffRottAltQuadPeriod_flat_mode_aux hM hL S hk (Or.inl rfl) j
  have hneg := birkhoffRottAltQuadPeriod_flat_mode_aux hM hL S hk (Or.inr rfl) j
  simp only [one_mul, neg_one_mul] at hpos hneg
  dsimp only [N, dAlpha, ds, z₀] at *
  calc
    -(2 * (Real.pi : ℂ) * Complex.I * (((2 * M : ℕ) : ℂ) * (L : ℂ))⁻¹) *
        ((∑ l : ZMod (2 * M) with Odd (j.val + l.val),
            (S : ℂ) * centeredFirstDiffPeriodic (2 * Real.pi / ((2 * M : ℕ) : ℝ))
              (centeredSecondDiffPeriodic (L / ((2 * M : ℕ) : ℝ)) (unitMode (2 * M) (-k))) l *
              Complex.cot ((Real.pi : ℂ) * (L : ℂ)⁻¹ *
                (((j.val : ℝ) * (L / ((2 * M : ℕ) : ℝ)) : ℝ) -
                  ((l.val : ℝ) * (L / ((2 * M : ℕ) : ℝ)) : ℝ)))) * Complex.I * (2 : ℂ)⁻¹ -
          (∑ l : ZMod (2 * M) with Odd (j.val + l.val),
            (S : ℂ) * centeredFirstDiffPeriodic (2 * Real.pi / ((2 * M : ℕ) : ℝ))
              (centeredSecondDiffPeriodic (L / ((2 * M : ℕ) : ℝ)) (unitMode (2 * M) k)) l *
              Complex.cot ((Real.pi : ℂ) * (L : ℂ)⁻¹ *
                (((j.val : ℝ) * (L / ((2 * M : ℕ) : ℝ)) : ℝ) -
                  ((l.val : ℝ) * (L / ((2 * M : ℕ) : ℝ)) : ℝ)))) * Complex.I * (2 : ℂ)⁻¹)
      = (((-(2 * (Real.pi : ℂ) * Complex.I / (((2 * M : ℕ) : ℂ) * (L : ℂ))) *
            ∑ l : ZMod (2 * M) with Odd (j.val + l.val),
              (S : ℂ) * centeredFirstDiffPeriodic (2 * Real.pi / ((2 * M : ℕ) : ℝ))
                (centeredSecondDiffPeriodic (L / ((2 * M : ℕ) : ℝ)) (unitMode (2 * M) (-k))) l *
                Complex.cot (((Real.pi : ℂ) / (L : ℂ)) *
                  (((j.val : ℝ) * (L / ((2 * M : ℕ) : ℝ)) : ℝ) -
                    ((l.val : ℝ) * (L / ((2 * M : ℕ) : ℝ)) : ℝ)))) -
          (-(2 * (Real.pi : ℂ) * Complex.I / (((2 * M : ℕ) : ℂ) * (L : ℂ))) *
            ∑ l : ZMod (2 * M) with Odd (j.val + l.val),
              (S : ℂ) * centeredFirstDiffPeriodic (2 * Real.pi / ((2 * M : ℕ) : ℝ))
                (centeredSecondDiffPeriodic (L / ((2 * M : ℕ) : ℝ)) (unitMode (2 * M) k)) l *
                Complex.cot (((Real.pi : ℂ) / (L : ℂ)) *
                  (((j.val : ℝ) * (L / ((2 * M : ℕ) : ℝ)) : ℝ) -
                    ((l.val : ℝ) * (L / ((2 * M : ℕ) : ℝ)) : ℝ))))) * Complex.I) / 2 := by
        ring
    _ = ((Complex.I *
          (((S * ((2 * M : ℕ) : ℝ) ^ 3 / L ^ 3) *
            (1 - Real.cos ((k : ℝ) * (2 * Real.pi / ((2 * M : ℕ) : ℝ)))) *
            Real.sin ((k : ℝ) * (2 * Real.pi / ((2 * M : ℕ) : ℝ))) : ℝ) : ℂ) *
          unitMode (2 * M) (-k) j -
        Complex.I *
          (((S * ((2 * M : ℕ) : ℝ) ^ 3 / L ^ 3) *
            (1 - Real.cos ((k : ℝ) * (2 * Real.pi / ((2 * M : ℕ) : ℝ)))) *
            Real.sin ((k : ℝ) * (2 * Real.pi / ((2 * M : ℕ) : ℝ))) : ℝ) : ℂ) *
          unitMode (2 * M) k j) * Complex.I) / 2 := by rw [hneg, hpos]
    _ = Complex.I *
          (((S * ((2 * M : ℕ) : ℝ) ^ 3 / L ^ 3) *
            (1 - Real.cos ((k : ℝ) * (2 * Real.pi / ((2 * M : ℕ) : ℝ)))) *
            Real.sin ((k : ℝ) * (2 * Real.pi / ((2 * M : ℕ) : ℝ))) : ℝ) : ℂ) *
          (y j : ℂ) := by rw [hyC j]; ring

end Quadrature
