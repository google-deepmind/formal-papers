module

public import PaperLib.Data.Nat.Popcount
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact

/-!
# Binary Digit Helpers, Roots-of-Unity Lebesgue Constants, and Fiber Factorization

Reusable infrastructure for binary digit sums, 2-adic valuations, binary carry transitions on
`Finset.equivBitIndices`, Lagrange interpolation at $j$-th roots of unity on the complex closed unit
disk, maximum-modulus reduction of disk Lebesgue constants to the unit circle, and $M$-th root fiber
factorizations of Lagrange basis polynomials and disk Lebesgue constants.

## Main declarations

* `Leja.binaryTrailingZeros`, `Leja.equivBitIndices_succ`: 2-adic valuation $\sigma_0(n)$ (with
  witness `Leja.binaryTrailingZeros_six`) and binary carry step on `Finset.equivBitIndices`,
  alongside `Nat.popcount` and `Finset.equivBitIndices` from `PaperLib.Data.Nat.Popcount`.
* `Leja.rootOfUnity`, `Leja.exists_rootOfUnity_of_pow_eq_one`, `Leja.rootsOfUnityBasis`,
  `Leja.diskLebesgueFunction`, `Leja.diskLebesgueConstant`, `Leja.rootsOfUnityLebesgueConstant`:
  roots-of-unity Lagrange basis, maximum-modulus reduction `Leja.diskLebesgueConstant_le_of_sphere`,
  and bounds `Leja.rootsOfUnityLebesgueConstant_one`, `Leja.rootsOfUnityLebesgueConstant_two_le`,
  `Leja.rootsOfUnityLebesgueConstant_le_self`, `Leja.rootsOfUnityLebesgueConstant_two_pow_le_log`.
* `Leja.eval_lagrange_basis_preimage_pow`, `Leja.diskLebesgueFunction_preimage_pow_le`,
  `Leja.diskLebesgueConstant_preimage_pow_le`, `Leja.rootsOfUnityLebesgueConstant_mul_le`,
  `Leja.rootsOfUnityLebesgueConstant_two_pow_le_half_sqrt_two`: $M$-th root fiber factorization.
-/

public section

open scoped Polynomial

namespace Leja

/-! ### 1. Binary valuation and carry-step helpers -/

/-- The 2-adic valuation $\sigma_0(n)$, i.e. the largest $\sigma$ such that $2^\sigma \mid n$
(totalized to `0` at `n = 0`). -/
def binaryTrailingZeros (n : ℕ) : ℕ := n.factorization 2

/-- Definitional unfolding of `Leja.binaryTrailingZeros`. -/
theorem binaryTrailingZeros_def (n : ℕ) : binaryTrailingZeros n = n.factorization 2 := by rfl

@[simp, grind =]
theorem binaryTrailingZeros_zero : binaryTrailingZeros 0 = 0 := by simp [binaryTrailingZeros_def]

@[simp, grind =]
theorem binaryTrailingZeros_one : binaryTrailingZeros 1 = 0 := by simp [binaryTrailingZeros_def]

@[simp, grind =]
theorem binaryTrailingZeros_two_pow (k : ℕ) : binaryTrailingZeros (2 ^ k) = k := by
  rw [binaryTrailingZeros_def, Nat.Prime.factorization_pow Nat.prime_two]; simp

/-- `2 ^ binaryTrailingZeros n` divides `n`. -/
theorem two_pow_binaryTrailingZeros_dvd (n : ℕ) : 2 ^ binaryTrailingZeros n ∣ n :=
  Nat.ordProj_dvd n 2

/-- For `n ≠ 0`, dividing `n` by `2 ^ binaryTrailingZeros n` yields an odd natural number. -/
theorem odd_div_two_pow_binaryTrailingZeros {n : ℕ} (hn : n ≠ 0) :
    Odd (n / 2 ^ binaryTrailingZeros n) := by
  rw [binaryTrailingZeros_def]
  have hnot : ¬ 2 ∣ n / 2 ^ n.factorization 2 := by
    rintro ⟨q, hq⟩
    have hmul : 2 ^ (n.factorization 2 + 1) ∣ n := ⟨q, by
      have := (Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)).symm
      rw [hq] at this; rw [pow_succ]; linarith⟩
    have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn).mp hmul; omega
  exact Nat.odd_iff.mpr (by omega)

/-- Multiplying a nonzero natural number by `2` increases `binaryTrailingZeros` by `1`. -/
theorem binaryTrailingZeros_mul_two {n : ℕ} (hn : n ≠ 0) :
    binaryTrailingZeros (2 * n) = binaryTrailingZeros n + 1 := by
  rw [binaryTrailingZeros_def, binaryTrailingZeros_def, Nat.factorization_mul (by decide) hn,
    add_apply, Nat.Prime.factorization_self Nat.prime_two, add_comm]

/-- Odd natural numbers have `0` trailing binary zeros. -/
theorem binaryTrailingZeros_of_odd {n : ℕ} (hn : Odd n) : binaryTrailingZeros n = 0 := by
  rcases hn with ⟨k, rfl⟩; exact Nat.factorization_eq_zero_of_not_dvd (by omega)

/-- Every positive natural number `n < 2 ^ k` has strictly fewer than `k` trailing binary zeros. -/
theorem binaryTrailingZeros_lt_of_lt_two_pow {n k : ℕ} (hn : 0 < n) (hlt : n < 2 ^ k) :
    binaryTrailingZeros n < k :=
  (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (lt_of_le_of_lt (Nat.le_of_dvd hn (two_pow_binaryTrailingZeros_dvd n)) hlt)

/-- Concrete witness: `6 = 2^1 * 3` has `1` trailing binary zero. -/
theorem binaryTrailingZeros_six : binaryTrailingZeros 6 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 by decide, binaryTrailingZeros_mul_two (by decide),
    binaryTrailingZeros_of_odd (show Odd 3 from ⟨1, rfl⟩)]

/-- Adding `1` to `n` clears bits `0, ..., s - 1` and sets bit `s`, where
`s = binaryTrailingZeros (n + 1)`. -/
theorem equivBitIndices_succ (n : ℕ) :
    let s := binaryTrailingZeros (n + 1)
    (∀ k < s, k ∈ Finset.equivBitIndices n) ∧ s ∉ Finset.equivBitIndices n ∧
      Finset.equivBitIndices (n + 1) =
        insert s ((Finset.equivBitIndices n).filter fun k ↦ s < k) := by
  have h2mul : ∀ m, Finset.equivBitIndices (2 * m) =
      (Finset.equivBitIndices m).image (· + 1) := fun m ↦ by
    ext k; simp [Finset.equivBitIndices_apply, List.mem_toFinset]
  have h2mul1 : ∀ m, Finset.equivBitIndices (2 * m + 1) =
      insert 0 ((Finset.equivBitIndices m).image (· + 1)) := fun m ↦ by
    ext k; simp [Finset.equivBitIndices_apply, List.mem_toFinset]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
    · have hs : binaryTrailingZeros (n + 1) = 0 := binaryTrailingZeros_of_odd ⟨n / 2, by omega⟩
      refine ⟨fun k hk ↦ by omega,
        by simp [hs, Finset.equivBitIndices_apply, Nat.testBit_zero, hmod], ?_⟩
      rw [hs, show n + 1 = 2 * (n / 2) + 1 by omega, h2mul1]
      conv_rhs => rw [show n = 2 * (n / 2) by omega, h2mul]
      congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_image]
      exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨⟨j, hj, h⟩, h ▸ Nat.succ_pos j⟩, fun h ↦ h.1⟩
    · set m := n / 2
      have hm : n = 2 * m + 1 := by omega
      have htz : binaryTrailingZeros (n + 1) = binaryTrailingZeros (m + 1) + 1 := by
        rw [show n + 1 = 2 * (m + 1) by omega, binaryTrailingZeros_mul_two (Nat.succ_ne_zero _)]
      obtain ⟨hlow, hnot, hins⟩ := ih m (by omega)
      dsimp only at hlow hnot hins ⊢; rw [htz]
      refine ⟨fun k hk ↦ ?_, ?_, ?_⟩
      · rw [hm, h2mul1]
        rcases k with _ | k
        · exact Finset.mem_insert_self 0 _
        · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hlow k (by omega)))
      · rw [hm, h2mul1]; simp only [Finset.mem_insert, Nat.succ_ne_zero, false_or, Finset.mem_image]
        rintro ⟨j, hj, hjeq⟩; exact hnot (Nat.succ.inj hjeq ▸ hj)
      · rw [show n + 1 = 2 * (m + 1) by omega, h2mul, hins, Finset.image_insert]
        congr 1; ext k; rw [hm, h2mul1]
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_insert]
        refine ⟨fun ⟨j, ⟨hj, hjs⟩, h⟩ ↦ ⟨Or.inr ⟨j, hj, h⟩, h ▸ Nat.succ_lt_succ hjs⟩, ?_⟩
        rintro ⟨rfl | ⟨j, hj, rfl⟩, hgt⟩ <;> [omega; exact ⟨j, ⟨hj, by omega⟩, rfl⟩]

/-! ### 2. Roots of unity Lagrange basis and disk Lebesgue constants -/

/-- The `h`-th `j`-th root of unity $\zeta_{h, j} = e^{2\pi i h / j}$. -/
noncomputable def rootOfUnity (j : ℕ) (h : Fin j) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) / (j : ℂ))

/-- Definitional formula for `Leja.rootOfUnity`. -/
theorem rootOfUnity_def (j : ℕ) (h : Fin j) :
    rootOfUnity j h = Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) / (j : ℂ)) := by rfl

@[simp, grind =]
theorem norm_rootOfUnity (j : ℕ) (h : Fin j) : ‖rootOfUnity j h‖ = 1 := by
  rw [rootOfUnity_def,
    show 2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) / (j : ℂ) =
      ↑(2 * Real.pi * (h : ℝ) / (j : ℝ)) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

theorem rootOfUnity_ne_zero (j : ℕ) (h : Fin j) : rootOfUnity j h ≠ 0 := Complex.exp_ne_zero _

@[simp, grind =]
theorem rootOfUnity_pow (j : ℕ) (h : Fin j) : rootOfUnity j h ^ j = 1 := by
  have hj0 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos h).ne'
  rw [rootOfUnity_def, ← Complex.exp_natCast_mul,
    show (j : ℂ) * (2 * Real.pi * Complex.I * (h : ℂ) / (j : ℂ)) =
      (h : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hj0],
    Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow]

theorem rootOfUnity_injective (j : ℕ) : Function.Injective (rootOfUnity j) := by
  intro h k hhk
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos h).ne'
  rw [rootOfUnity_def, rootOfUnity_def, Complex.exp_eq_exp_iff_exists_int] at hhk
  rcases hhk with ⟨m, hm⟩
  have hreal : 2 * Real.pi * (h : ℝ) / (j : ℝ) =
      2 * Real.pi * (k : ℝ) / (j : ℝ) + (m : ℝ) * (2 * Real.pi) := by
    apply Complex.ofReal_injective; apply mul_right_cancel₀ Complex.I_ne_zero
    push_cast; linear_combination hm
  have hdiff : (h : ℝ) - (k : ℝ) = (m : ℝ) * (j : ℝ) := by
    field_simp [hj0, Real.pi_ne_zero] at hreal; linarith
  have h1 : -(j : ℝ) < (h : ℝ) - (k : ℝ) := by exact_mod_cast (by omega : -(j : ℤ) < (h : ℤ) - k)
  have h2 : (h : ℝ) - (k : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : (h : ℤ) - k < j)
  have hm0 : m = 0 := by
    have : (-1 : ℤ) < m := by exact_mod_cast (by nlinarith : (-1 : ℝ) < m)
    have : m < 1 := by exact_mod_cast (by nlinarith : (m : ℝ) < 1)
    omega
  rw [hm0, Int.cast_zero, zero_mul] at hdiff
  exact Fin.ext (Nat.cast_injective (by linarith : ((h : ℕ) : ℝ) = ((k : ℕ) : ℝ)))

private lemma exists_angle_unit_circle {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 2 * Real.pi ∧ z = Complex.exp (θ * Complex.I) := by
  set θ₀ : ℝ := z.arg
  refine ⟨if 0 ≤ θ₀ then θ₀ else θ₀ + 2 * Real.pi,
    by split_ifs <;> linarith [Complex.neg_pi_lt_arg z],
    by split_ifs with h <;> [linarith [Complex.arg_le_pi z, Real.pi_pos]; linarith], ?_⟩
  have hz_arg : z = Complex.exp (θ₀ * Complex.I) := by
    have h1 := Complex.norm_mul_exp_arg_mul_I z; rw [hz, Complex.ofReal_one, one_mul] at h1
    exact h1.symm
  split_ifs
  · exact hz_arg
  · rw [hz_arg, show ((θ₀ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
      (θ₀ : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Every solution of $w^M = 1$ ($M \ge 1$) in $\mathbb{C}$ is `rootOfUnity M h` for some
`h : Fin M`. -/
theorem exists_rootOfUnity_of_pow_eq_one {M : ℕ} (hM : 1 ≤ M) {w : ℂ} (hw : w ^ M = 1) :
    ∃ h : Fin M, w = rootOfUnity M h := by
  have hnorm : ‖w‖ = 1 := by
    have h1 : ‖w‖ ^ M = 1 := by rw [← norm_pow, hw, norm_one]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [(pow_le_pow_of_le_one (norm_nonneg w) hlt.le hM).trans_lt (by simpa using hlt)]
    · linarith [one_lt_pow₀ hgt (by omega : M ≠ 0)]
  obtain ⟨φ, hφ0, hφ2, hw_exp⟩ := exists_angle_unit_circle hnorm
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (by rw [Complex.exp_natCast_mul, ← hw_exp, hw])
  have hm_real : (M : ℝ) * φ = (m : ℝ) * (2 * Real.pi) := by
    apply Complex.ofReal_injective; apply mul_right_cancel₀ Complex.I_ne_zero
    push_cast; linear_combination hm
  have hm_nn : 0 ≤ m := by
    have : (0 : ℝ) ≤ (m : ℝ) * (2 * Real.pi) := by rw [← hm_real]; positivity
    exact_mod_cast (by nlinarith [Real.pi_pos] : (0 : ℝ) ≤ m)
  have hm_lt : m < (M : ℤ) := by
    have : (m : ℝ) * (2 * Real.pi) < (M : ℝ) * (2 * Real.pi) := by
      rw [← hm_real]; exact mul_lt_mul_of_pos_left hφ2 (Nat.cast_pos.mpr (by omega))
    exact_mod_cast (by nlinarith [Real.pi_pos] : (m : ℝ) < M)
  refine ⟨⟨m.toNat, by omega⟩, ?_⟩
  have hcast : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm_nn
  have hφ_eq : φ = 2 * Real.pi * ((m.toNat : ℕ) : ℝ) / (M : ℝ) := by
    rw [hcast]; field_simp [Nat.cast_ne_zero.mpr (by omega : M ≠ 0)]; linarith
  rw [hw_exp, hφ_eq, rootOfUnity_def]; congr 1; push_cast; ring

/-- The Lagrange fundamental polynomial $u_{h, j}(z) = j^{-1} \sum_{t = 0}^{j - 1} (z / \zeta_h)^t$
associated with the `h`-th `j`-th root of unity. -/
noncomputable def rootsOfUnityBasis (j : ℕ) (h : Fin j) : ℂ[X] :=
  (j : ℂ)⁻¹ • ∑ t ∈ Finset.range j, ((rootOfUnity j h)⁻¹ • Polynomial.X) ^ t

/-- Definitional formula for `Leja.rootsOfUnityBasis`. -/
theorem rootsOfUnityBasis_def (j : ℕ) (h : Fin j) :
    rootsOfUnityBasis j h =
      (j : ℂ)⁻¹ • ∑ t ∈ Finset.range j, ((rootOfUnity j h)⁻¹ • Polynomial.X) ^ t := by rfl

/-- Pointwise evaluation of `Leja.rootsOfUnityBasis`. -/
theorem rootsOfUnityBasis_eval (j : ℕ) (h : Fin j) (z : ℂ) :
    (rootsOfUnityBasis j h).eval z =
      (j : ℂ)⁻¹ * ∑ t ∈ Finset.range j, (z / rootOfUnity j h) ^ t := by
  simp only [rootsOfUnityBasis_def, Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_finsetSum,
    Polynomial.eval_pow, Polynomial.eval_X, div_eq_inv_mul]

/-- Kronecker delta evaluation of `Leja.rootsOfUnityBasis` at the `j`-th roots of unity. -/
theorem rootsOfUnityBasis_eval_rootOfUnity (j : ℕ) (h k : Fin j) :
    (rootsOfUnityBasis j h).eval (rootOfUnity j k) = if h = k then 1 else 0 := by
  have hj0 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos h).ne'
  rw [rootsOfUnityBasis_eval]
  split_ifs with heq
  · subst heq; simp [div_self (rootOfUnity_ne_zero j h), inv_mul_cancel₀ hj0]
  · set q : ℂ := rootOfUnity j k / rootOfUnity j h
    have hq1 : q ≠ 1 := fun h1 ↦
      heq (rootOfUnity_injective j ((div_eq_one_iff_eq (rootOfUnity_ne_zero j h)).mp h1)).symm
    have hmul := geom_sum_mul q j
    rw [div_pow, rootOfUnity_pow, rootOfUnity_pow, div_one, sub_self] at hmul
    rw [(mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hq1), mul_zero]

/-- Degree bound: `(rootsOfUnityBasis j h).natDegree < j` for every `h : Fin j`. -/
theorem rootsOfUnityBasis_natDegree_lt {j : ℕ} (h : Fin j) :
    (rootsOfUnityBasis j h).natDegree < j := by
  rw [rootsOfUnityBasis_def]
  refine lt_of_le_of_lt (Polynomial.natDegree_smul_le _ _) ?_
  refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := j - 1) fun t ht ↦ ?_)
    (Nat.sub_lt (Fin.pos h) zero_lt_one)
  rw [Finset.mem_range] at ht
  have h1 : ((rootOfUnity j h)⁻¹ • (Polynomial.X : ℂ[X])).natDegree ≤ 1 :=
    (Polynomial.natDegree_smul_le _ _).trans (by simp)
  exact Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left t h1).trans (by omega))

/-- Identification of `Leja.rootsOfUnityBasis` with `Lagrange.basis Finset.univ (rootOfUnity j)`. -/
theorem rootsOfUnityBasis_eq_lagrange_basis (j : ℕ) (h : Fin j) :
    rootsOfUnityBasis j h = Lagrange.basis Finset.univ (rootOfUnity j) h := by
  have hdeg1 : (rootsOfUnityBasis j h).degree < (Finset.univ : Finset (Fin j)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
      (rootsOfUnityBasis_natDegree_lt h))
  have hdeg2 : (Lagrange.basis Finset.univ (rootOfUnity j) h).degree <
      (Finset.univ : Finset (Fin j)).card := by
    rw [Lagrange.degree_basis (rootOfUnity_injective j).injOn (Finset.mem_univ h),
      Finset.card_univ, Fintype.card_fin]
    exact WithBot.coe_lt_coe.mpr (Nat.sub_lt (Fin.pos h) zero_lt_one)
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ
    (rootOfUnity_injective j).injOn hdeg1 hdeg2 fun k _ ↦ ?_
  rw [rootsOfUnityBasis_eval_rootOfUnity]
  split_ifs with heq
  · subst heq
    exact (Lagrange.eval_basis_self (rootOfUnity_injective j).injOn (Finset.mem_univ h)).symm
  · exact (Lagrange.eval_basis_of_ne heq (Finset.mem_univ k)).symm

/-- Unit-disk bound: every root-of-unity Lagrange basis polynomial has modulus at most `1` on
`‖z‖ ≤ 1`. -/
theorem norm_rootsOfUnityBasis_eval_le_one (j : ℕ) (h : Fin j) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(rootsOfUnityBasis j h).eval z‖ ≤ 1 := by
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (Fin.pos h)
  rw [rootsOfUnityBasis_eval, norm_mul, norm_inv, Complex.norm_natCast]
  calc (j : ℝ)⁻¹ * ‖∑ t ∈ Finset.range j, (z / rootOfUnity j h) ^ t‖
      ≤ (j : ℝ)⁻¹ * ∑ t ∈ Finset.range j, ‖(z / rootOfUnity j h) ^ t‖ := by
        gcongr; exact norm_sum_le _ _
    _ ≤ (j : ℝ)⁻¹ * ∑ _t ∈ Finset.range j, (1 : ℝ) := by
        gcongr with t _; rw [norm_pow, norm_div, norm_rootOfUnity, div_one]
        exact pow_le_one₀ (norm_nonneg z) hz
    _ = 1 := by simp [inv_mul_cancel₀ hj_pos.ne']

/-- The complex unit-disk Lebesgue function $\Lambda_Z(z) = \sum_{w \in Z} |\ell_w(z)|$ of a
finite nodal set `Z : Finset ℂ`. -/
noncomputable def diskLebesgueFunction (Z : Finset ℂ) (z : ℂ) : ℝ :=
  ∑ w ∈ Z, ‖(Lagrange.basis Z id w).eval z‖

/-- Definitional formula for `Leja.diskLebesgueFunction`. -/
theorem diskLebesgueFunction_def (Z : Finset ℂ) (z : ℂ) :
    diskLebesgueFunction Z z = ∑ w ∈ Z, ‖(Lagrange.basis Z id w).eval z‖ := by rfl

@[simp, grind =]
theorem diskLebesgueFunction_empty (z : ℂ) : diskLebesgueFunction ∅ z = 0 := by
  simp [diskLebesgueFunction_def]

theorem diskLebesgueFunction_nonneg (Z : Finset ℂ) (z : ℂ) : 0 ≤ diskLebesgueFunction Z z :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

theorem continuous_diskLebesgueFunction (Z : Finset ℂ) : Continuous (diskLebesgueFunction Z) := by
  classical
  have hgen : ∀ S : Finset ℂ,
      Continuous (fun z : ℂ ↦ ∑ w ∈ S, ‖(Lagrange.basis Z id w).eval z‖) := fun S ↦
    Finset.induction_on S continuous_const fun w s hws ih ↦ by
      simp_rw [Finset.sum_insert hws]; exact (Lagrange.basis Z id w).continuous.norm.add ih
  exact hgen Z

/-- The complex unit-disk Lebesgue constant
$\Lambda_Z = \sup_{\|z\| \le 1} \Lambda_Z(z)$ of a finite nodal set `Z : Finset ℂ`. -/
noncomputable def diskLebesgueConstant (Z : Finset ℂ) : ℝ :=
  sSup (diskLebesgueFunction Z '' Metric.closedBall (0 : ℂ) 1)

/-- Definitional formula for `Leja.diskLebesgueConstant`. -/
theorem diskLebesgueConstant_def (Z : Finset ℂ) :
    diskLebesgueConstant Z = sSup (diskLebesgueFunction Z '' Metric.closedBall (0 : ℂ) 1) := by rfl

private lemma bddAbove_image_diskLebesgueFunction (Z : Finset ℂ) :
    BddAbove (diskLebesgueFunction Z '' Metric.closedBall (0 : ℂ) 1) :=
  ((isCompact_closedBall (0 : ℂ) 1).image (continuous_diskLebesgueFunction Z)).bddAbove

/-- On the closed unit disk `‖z‖ ≤ 1`, `diskLebesgueFunction Z z ≤ diskLebesgueConstant Z`. -/
theorem diskLebesgueFunction_le_diskLebesgueConstant (Z : Finset ℂ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    diskLebesgueFunction Z z ≤ diskLebesgueConstant Z :=
  le_csSup (bddAbove_image_diskLebesgueFunction Z)
    ⟨z, by simpa [Metric.mem_closedBall, dist_zero_right] using hz, rfl⟩

theorem diskLebesgueConstant_nonneg (Z : Finset ℂ) : 0 ≤ diskLebesgueConstant Z :=
  (diskLebesgueFunction_nonneg Z 0).trans (diskLebesgueFunction_le_diskLebesgueConstant Z (by simp))

/-- **Maximum modulus reduction for `diskLebesgueConstant`**: any upper bound `B` holding on the
unit circle `‖z‖ = 1` holds on the entire closed unit disk. -/
theorem diskLebesgueConstant_le_of_sphere (Z : Finset ℂ) {B : ℝ}
    (hB : ∀ z : ℂ, ‖z‖ = 1 → diskLebesgueFunction Z z ≤ B) :
    diskLebesgueConstant Z ≤ B := by
  rw [diskLebesgueConstant_def]
  refine csSup_le ⟨_, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩ ?_
  rintro _ ⟨z₀, hz₀, rfl⟩
  let c : ℂ → ℂ := fun w ↦
    let v := (Lagrange.basis Z id w).eval z₀
    if v = 0 then 1 else starRingEnd ℂ v / (‖v‖ : ℂ)
  have hc_norm : ∀ w, ‖c w‖ = 1 := fun w ↦ by
    dsimp only [c]; split_ifs with hv
    · simp
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hv)]
  have hc_mul : ∀ w, c w * (Lagrange.basis Z id w).eval z₀ =
      (‖(Lagrange.basis Z id w).eval z₀‖ : ℂ) := fun w ↦ by
    dsimp only [c]; set v := (Lagrange.basis Z id w).eval z₀
    split_ifs with hv
    · simp [hv]
    · rw [div_mul_eq_mul_div, Complex.conj_mul', sq,
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv))]
  let P : ℂ[X] := ∑ w ∈ Z, Polynomial.C (c w) * Lagrange.basis Z id w
  have hP_eval : P.eval z₀ = (diskLebesgueFunction Z z₀ : ℂ) := by
    rw [Polynomial.eval_finsetSum, diskLebesgueFunction_def]; push_cast
    exact Finset.sum_congr rfl fun w _ ↦ by rw [Polynomial.eval_mul, Polynomial.eval_C, hc_mul w]
  rw [show diskLebesgueFunction Z z₀ = ‖P.eval z₀‖ by
    rw [hP_eval, Complex.norm_real, Real.norm_of_nonneg (diskLebesgueFunction_nonneg Z z₀)]]
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    P.differentiable.diffContOnCl (fun z hz ↦ ?_) (by rwa [closure_ball (0 : ℂ) one_ne_zero])
  rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hz
  calc ‖P.eval z‖ = ‖∑ w ∈ Z, c w * (Lagrange.basis Z id w).eval z‖ := by
        simp [P, Polynomial.eval_finsetSum]
    _ ≤ ∑ w ∈ Z, ‖c w * (Lagrange.basis Z id w).eval z‖ := norm_sum_le _ _
    _ = diskLebesgueFunction Z z := by
        rw [diskLebesgueFunction_def]
        exact Finset.sum_congr rfl fun w _ ↦ by rw [norm_mul, hc_norm w, one_mul]
    _ ≤ B := hB z hz

private lemma diskLebesgueFunction_image_rootOfUnity (j : ℕ) (z : ℂ) :
    diskLebesgueFunction ((Finset.univ : Finset (Fin j)).image (rootOfUnity j)) z =
      ∑ h : Fin j, ‖(rootsOfUnityBasis j h).eval z‖ := by
  rw [diskLebesgueFunction_def,
    Finset.sum_image (fun a _ b _ hab ↦ rootOfUnity_injective j hab)]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  congr 2; rw [rootsOfUnityBasis_eq_lagrange_basis]
  have hcard : ((Finset.univ : Finset (Fin j)).image (rootOfUnity j)).card = j := by
    rw [Finset.card_image_of_injective _ (rootOfUnity_injective j), Finset.card_univ,
      Fintype.card_fin]
  have hlt : ((j - 1 : ℕ) : WithBot ℕ) < j :=
    WithBot.coe_lt_coe.mpr (Nat.sub_lt (Fin.pos h) one_pos)
  refine (Polynomial.eq_of_degrees_lt_of_eval_index_eq _ Function.injective_id.injOn
    (by rw [hcard, Lagrange.degree_basis (rootOfUnity_injective j).injOn (Finset.mem_univ h),
          Finset.card_univ, Fintype.card_fin]; exact hlt)
    (by rw [Lagrange.degree_basis Function.injective_id.injOn
          (Finset.mem_image_of_mem _ (Finset.mem_univ h)), hcard]; exact hlt)
    fun w hw ↦ ?_).symm
  rcases Finset.mem_image.mp hw with ⟨k, _, rfl⟩
  change (Lagrange.basis Finset.univ (rootOfUnity j) h).eval (rootOfUnity j k) =
    (Lagrange.basis _ id (rootOfUnity j h)).eval (id (rootOfUnity j k))
  by_cases hhk : h = k
  · subst hhk
    rw [Lagrange.eval_basis_self (rootOfUnity_injective j).injOn (Finset.mem_univ h),
      Lagrange.eval_basis_self Function.injective_id.injOn
        (Finset.mem_image_of_mem _ (Finset.mem_univ h))]
  · rw [Lagrange.eval_basis_of_ne hhk (Finset.mem_univ k),
      Lagrange.eval_basis_of_ne (fun heq ↦ hhk (rootOfUnity_injective j heq))
        (Finset.mem_image_of_mem _ (Finset.mem_univ k))]

/-- The Lebesgue constant $U_j$ for Lagrange interpolation at the `j`-th roots of unity on the
closed unit disk. -/
noncomputable def rootsOfUnityLebesgueConstant (j : ℕ) : ℝ :=
  sSup ((fun z : ℂ ↦ ∑ h : Fin j, ‖(rootsOfUnityBasis j h).eval z‖) ''
    Metric.closedBall (0 : ℂ) 1)

/-- Definitional formula for `Leja.rootsOfUnityLebesgueConstant`. -/
theorem rootsOfUnityLebesgueConstant_def (j : ℕ) :
    rootsOfUnityLebesgueConstant j =
      sSup ((fun z : ℂ ↦ ∑ h : Fin j, ‖(rootsOfUnityBasis j h).eval z‖) ''
        Metric.closedBall (0 : ℂ) 1) := by rfl

/-- `rootsOfUnityLebesgueConstant j` equals `diskLebesgueConstant` of the `j`-th roots of unity
finset. -/
theorem rootsOfUnityLebesgueConstant_eq_diskLebesgueConstant (j : ℕ) :
    rootsOfUnityLebesgueConstant j =
      diskLebesgueConstant ((Finset.univ : Finset (Fin j)).image (rootOfUnity j)) := by
  rw [rootsOfUnityLebesgueConstant_def, diskLebesgueConstant_def]
  congr 2; funext z; exact (diskLebesgueFunction_image_rootOfUnity j z).symm

/-- Trivial upper bound $U_j \le j$ for every $j \in \mathbb{N}$. -/
theorem rootsOfUnityLebesgueConstant_le_self (j : ℕ) :
    rootsOfUnityLebesgueConstant j ≤ j := by
  rw [rootsOfUnityLebesgueConstant_def]
  refine csSup_le ⟨_, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  have hz' : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  calc ∑ h : Fin j, ‖(rootsOfUnityBasis j h).eval z‖
      ≤ ∑ _h : Fin j, (1 : ℝ) :=
        Finset.sum_le_sum fun h _ ↦ norm_rootsOfUnityBasis_eval_le_one j h hz'
    _ = j := by simp

/-- Positive witness: $U_1 = 1$. -/
@[simp, grind =]
theorem rootsOfUnityLebesgueConstant_one : rootsOfUnityLebesgueConstant 1 = 1 := by
  have hval : ∀ z : ℂ, ∑ h : Fin 1, ‖(rootsOfUnityBasis 1 h).eval z‖ = 1 := fun z ↦ by
    simp [rootsOfUnityBasis_eval]
  rw [rootsOfUnityLebesgueConstant_def,
    show ((fun z : ℂ ↦ ∑ h : Fin 1, ‖(rootsOfUnityBasis 1 h).eval z‖) ''
        Metric.closedBall (0 : ℂ) 1) = {1} by
      ext y; simp only [Set.mem_image, hval, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm,
        fun hy ↦ ⟨0, Metric.mem_closedBall_self zero_le_one, hy.symm⟩⟩,
    csSup_singleton]

/-- Sharp quadratic bound $U_2 \le \sqrt{2}$ via the parallelogram identity on `‖z‖ = 1`. -/
theorem rootsOfUnityLebesgueConstant_two_le :
    rootsOfUnityLebesgueConstant 2 ≤ Real.sqrt 2 := by
  rw [rootsOfUnityLebesgueConstant_eq_diskLebesgueConstant 2]
  refine diskLebesgueConstant_le_of_sphere _ fun z hz ↦ ?_
  rw [diskLebesgueFunction_image_rootOfUnity, Fin.sum_univ_two]
  have hζ0 : rootOfUnity 2 0 = 1 := by simp [rootOfUnity_def]
  have hζ1 : rootOfUnity 2 1 = -1 := by
    rw [rootOfUnity_def, show 2 * (Real.pi : ℂ) * Complex.I * ((1 : Fin 2) : ℂ) / ((2 : ℕ) : ℂ) =
      (Real.pi : ℂ) * Complex.I by rw [show ((1 : Fin 2) : ℂ) = 1 by simp]; push_cast; ring,
      Complex.exp_pi_mul_I]
  rw [show (rootsOfUnityBasis 2 0).eval z = (1 + z) / 2 by
      simp [rootsOfUnityBasis_eval, Finset.sum_range_succ, hζ0]; ring,
    show (rootsOfUnityBasis 2 1).eval z = (1 - z) / 2 by
      simp [rootsOfUnityBasis_eval, Finset.sum_range_succ, hζ1]; ring]
  have hpar : ‖(1 + z) / 2‖ ^ 2 + ‖(1 - z) / 2‖ ^ 2 = 1 := by
    have hzsq : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := Complex.normSq_eq_norm_sq z
      rw [Complex.normSq_apply, hz] at this; nlinarith
    have hns : Complex.normSq (1 + z) + Complex.normSq (1 - z) = 4 := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im]; nlinarith
    rw [norm_div, norm_div, Complex.norm_ofNat, div_pow, div_pow, Complex.sq_norm, Complex.sq_norm]
    linarith
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (‖(1 + z) / 2‖ - ‖(1 - z) / 2‖)])

private lemma sum_inv_Icc_two_pow_le (r : ℕ) :
    ∑ h ∈ Finset.Icc (1 : ℕ) (2 ^ r), (1 : ℝ) / (h : ℝ) ≤ (r : ℝ) + 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsplit : Finset.Icc (1 : ℕ) (2 ^ (r + 1)) =
        Finset.Icc (1 : ℕ) (2 ^ r) ∪ Finset.Ioc (2 ^ r : ℕ) (2 ^ (r + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      have := Nat.one_le_two_pow (n := r)
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_succ r)
      omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ r)) (Finset.Ioc (2 ^ r : ℕ) (2 ^ (r + 1))) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail : ∑ h ∈ Finset.Ioc (2 ^ r : ℕ) (2 ^ (r + 1)), (1 : ℝ) / (h : ℝ) ≤ 1 := by
      calc ∑ h ∈ Finset.Ioc (2 ^ r : ℕ) (2 ^ (r + 1)), (1 : ℝ) / (h : ℝ)
          ≤ ∑ _h ∈ Finset.Ioc (2 ^ r : ℕ) (2 ^ (r + 1)), (1 : ℝ) / ((2 ^ r : ℕ) : ℝ) :=
            Finset.sum_le_sum fun h hh ↦ by
              rw [Finset.mem_Ioc] at hh; have : (0 : ℝ) < (2 ^ r : ℕ) := by positivity
              gcongr; exact_mod_cast hh.1.le
        _ = 1 := by
            simp only [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul,
              show 2 ^ (r + 1) - 2 ^ r = 2 ^ r by rw [pow_succ]; omega]
            field_simp [(by positivity : ((2 ^ r : ℕ) : ℝ) ≠ 0)]
    push_cast; linarith

private lemma norm_sub_exp_I_eq_two_abs_sin (θ φ : ℝ) :
    ‖Complex.exp (θ * Complex.I) - Complex.exp (φ * Complex.I)‖ =
      2 * |Real.sin ((θ - φ) / 2)| := by
  have hfac : Complex.exp (θ * Complex.I) - Complex.exp (φ * Complex.I) =
      Complex.exp (((θ + φ) / 2 : ℝ) * Complex.I) *
        (Complex.exp (((θ - φ) / 2 : ℝ) * Complex.I) -
          Complex.exp (-(((θ - φ) / 2 : ℝ) * Complex.I))) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]; congr 2 <;> push_cast <;> ring
  have hsin : Complex.exp (((θ - φ) / 2 : ℝ) * Complex.I) -
      Complex.exp (-(((θ - φ) / 2 : ℝ) * Complex.I)) =
      2 * Complex.I * (Real.sin ((θ - φ) / 2) : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin,
      show -(((θ - φ) / 2 : ℝ) : ℂ) * Complex.I = -((((θ - φ) / 2 : ℝ) : ℂ) * Complex.I) by ring]
    field_simp [Complex.I_ne_zero]
    linear_combination (Complex.exp ((((θ - φ) / 2 : ℝ) : ℂ) * Complex.I) -
      Complex.exp (-((((θ - φ) / 2 : ℝ) : ℂ) * Complex.I))) * Complex.I_sq
  rw [hfac, hsin, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

private lemma rootsOfUnityBasis_eval_norm_le_div {j : ℕ} (h : Fin j) {z : ℂ}
    (hz : ‖z‖ = 1) (hne : z ≠ rootOfUnity j h) :
    ‖(rootsOfUnityBasis j h).eval z‖ ≤ 2 / ((j : ℝ) * ‖z - rootOfUnity j h‖) := by
  set ζ := rootOfUnity j h
  have hζ0 : ζ ≠ 0 := rootOfUnity_ne_zero j h
  have hsum : ∑ t ∈ Finset.range j, (z / ζ) ^ t = ((z / ζ) ^ j - 1) / (z / ζ - 1) :=
    (eq_div_iff (sub_ne_zero.mpr fun h1 ↦ hne ((div_eq_one_iff_eq hζ0).mp h1))).mpr
      (geom_sum_mul (z / ζ) j)
  rw [rootsOfUnityBasis_eval, hsum, div_pow, rootOfUnity_pow, div_one, norm_mul, norm_inv,
    Complex.norm_natCast, norm_div, show ‖z / ζ - 1‖ = ‖z - ζ‖ by
      rw [show z / ζ - 1 = (z - ζ) / ζ by field_simp [hζ0], norm_div, norm_rootOfUnity, div_one]]
  have hnum : ‖z ^ j - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [norm_pow, hz, one_pow, norm_one]; norm_num)
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (Fin.pos h)
  have hdz_pos : 0 < ‖z - ζ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  calc (j : ℝ)⁻¹ * (‖z ^ j - 1‖ / ‖z - ζ‖)
      ≤ (j : ℝ)⁻¹ * (2 / ‖z - ζ‖) := by gcongr
    _ = 2 / ((j : ℝ) * ‖z - ζ‖) := by field_simp [hj_pos.ne', hdz_pos.ne']

private lemma rootOfUnity_mod_exp {M : ℕ} (hM : 0 < M) (n : ℕ) (m : ℤ) :
    rootOfUnity M ⟨n % M, Nat.mod_lt n hM⟩ =
      Complex.exp (((2 * Real.pi * (n : ℝ) / (M : ℝ) + (m : ℝ) * (2 * Real.pi)) : ℝ) *
        Complex.I) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  set q : ℕ := n / M
  have hdiv : (n : ℝ) = ((n % M : ℕ) : ℝ) + (q : ℝ) * (M : ℝ) := by
    have h' : ((M * q + n % M : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.div_add_mod n M
    push_cast at h'; linarith
  have harg : (2 * Real.pi * (n : ℝ) / (M : ℝ) + (m : ℝ) * (2 * Real.pi) : ℝ) =
      2 * Real.pi * ((n % M : ℕ) : ℝ) / (M : ℝ) + (((q : ℤ) + m : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hdiv]; push_cast; field_simp [hM0]; ring
  rw [rootOfUnity_def, harg]; push_cast
  rw [add_mul, Complex.exp_add,
    show (((q : ℂ) + (m : ℂ)) * (2 * Real.pi) * Complex.I) =
      (((q : ℤ) + m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_intCast_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
  congr 1; ring

private lemma rootsOfUnityBasis_eval_norm_le_inv_of_angle {M m : ℕ} {h : Fin M} {z : ℂ}
    {θ φ : ℝ} (hM : 0 < M) (hm : 0 < m) (hz : ‖z‖ = 1)
    (hz_exp : z = Complex.exp (θ * Complex.I))
    (hζ_exp : rootOfUnity M h = Complex.exp (φ * Complex.I))
    (hlo : Real.pi * (m : ℝ) / (M : ℝ) ≤ |(θ - φ) / 2|)
    (hhi : |(θ - φ) / 2| ≤ Real.pi / 2) :
    ‖(rootsOfUnityBasis M h).eval z‖ ≤ 1 / (m : ℝ) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have habs_sin : |Real.sin ((θ - φ) / 2)| = Real.sin |(θ - φ) / 2| := by
    rcases le_total 0 ((θ - φ) / 2) with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0
        (by linarith [abs_of_nonneg h0, Real.pi_pos]))]
    · rw [abs_of_nonpos h0, Real.sin_neg, abs_of_nonpos (by
        rw [← neg_nonneg, ← Real.sin_neg]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h0)
          (by linarith [abs_of_nonpos h0, Real.pi_pos]))]
  have hdist : 2 * (m : ℝ) / (M : ℝ) ≤ ‖z - rootOfUnity M h‖ := by
    rw [hz_exp, hζ_exp, norm_sub_exp_I_eq_two_abs_sin, habs_sin]
    have hsin := Real.mul_le_sin (abs_nonneg _) hhi
    have h1 : 2 * (m : ℝ) / (M : ℝ) = 2 / Real.pi * (Real.pi * (m : ℝ) / (M : ℝ)) := by
      field_simp [Real.pi_ne_zero, hM_pos.ne']
    have h2 : 2 / Real.pi * (Real.pi * (m : ℝ) / (M : ℝ)) ≤ 2 / Real.pi * |(θ - φ) / 2| := by
      gcongr
    have h3 : 0 ≤ 2 / Real.pi * |(θ - φ) / 2| := by positivity
    linarith
  have hne : z ≠ rootOfUnity M h := fun heq ↦ by
    rw [heq, sub_self, norm_zero] at hdist; linarith [show (0 : ℝ) < 2 * m / M by positivity]
  calc ‖(rootsOfUnityBasis M h).eval z‖
      ≤ 2 / ((M : ℝ) * ‖z - rootOfUnity M h‖) := rootsOfUnityBasis_eval_norm_le_div h hz hne
    _ ≤ 2 / ((M : ℝ) * (2 * (m : ℝ) / (M : ℝ))) := by gcongr
    _ = 1 / (m : ℝ) := by field_simp [hM_pos.ne', hm_pos.ne']

private lemma sum_inv_image_le_Icc {S : Finset ℕ} {f : ℕ → ℕ} {N : ℕ}
    (hinj : Set.InjOn f S) (hsub : ∀ d ∈ S, f d ∈ Finset.Icc 1 N) :
    ∑ d ∈ S, (1 : ℝ) / ((f d : ℕ) : ℝ) ≤ ∑ h ∈ Finset.Icc (1 : ℕ) N, (1 : ℝ) / (h : ℝ) := by
  rw [← Finset.sum_image (f := fun h : ℕ ↦ (1 : ℝ) / (h : ℝ)) (by simpa [Set.InjOn] using hinj)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun h hh ↦ ?_) (fun _ _ _ ↦ by positivity)
  rcases Finset.mem_image.mp hh with ⟨d, hd, rfl⟩; exact hsub d hd

private def finShiftEquiv {M : ℕ} (hM : 0 < M) {k₀ : ℕ} (hk₀ : k₀ < M) : Fin M ≃ Fin M where
  toFun d := ⟨(k₀ + d.val) % M, Nat.mod_lt _ hM⟩
  invFun h := ⟨(h.val + M - k₀) % M, Nat.mod_lt _ hM⟩
  left_inv d := by
    ext; change ((k₀ + d.val) % M + M - k₀) % M = d.val; have hd := d.isLt
    have h1 : (k₀ + d.val) % M = if k₀ + d.val < M then k₀ + d.val else k₀ + d.val - M := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
    rw [h1]; split_ifs
    · rw [show k₀ + d.val + M - k₀ = d.val + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hd]
    · rw [show k₀ + d.val - M + M - k₀ = d.val by omega, Nat.mod_eq_of_lt hd]
  right_inv h := by
    ext; change (k₀ + (h.val + M - k₀) % M) % M = h.val; have hh := h.isLt
    have h1 : (h.val + M - k₀) % M = if k₀ ≤ h.val then h.val - k₀ else h.val + M - k₀ := by
      split_ifs with hle
      · rw [show h.val + M - k₀ = (h.val - k₀) + M by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      · exact Nat.mod_eq_of_lt (by omega)
    rw [h1]; split_ifs
    · rw [show k₀ + (h.val - k₀) = h.val by omega, Nat.mod_eq_of_lt hh]
    · rw [show k₀ + (h.val + M - k₀) = h.val + M by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hh]

/-- Logarithmic upper bound $U_{2^r} \le 4(r + 1)$ for the Lebesgue constant at the $2^r$-th
roots of unity. -/
theorem rootsOfUnityLebesgueConstant_two_pow_le_log (r : ℕ) :
    rootsOfUnityLebesgueConstant (2 ^ r) ≤ 4 * ((r : ℝ) + 1) := by
  set M := 2 ^ r
  have hM_pos : 0 < M := Nat.two_pow_pos r
  rcases eq_or_ne r 0 with rfl | hr0
  · simp [M]
  have hM_real : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  rw [rootsOfUnityLebesgueConstant_eq_diskLebesgueConstant M]
  refine diskLebesgueConstant_le_of_sphere _ fun z hz ↦ ?_
  rw [diskLebesgueFunction_image_rootOfUnity]
  obtain ⟨θ, hθ0, hθ2, hz_exp⟩ := exists_angle_unit_circle hz
  set α : ℝ := θ * (M : ℝ) / (2 * Real.pi)
  have hα0 : 0 ≤ α := by positivity
  set k₀ : ℕ := Nat.floor α
  have hk₀ : k₀ < M := (Nat.floor_lt hα0).mpr (by
    dsimp only [α]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]; nlinarith)
  have hθ_lb : 2 * Real.pi * (k₀ : ℝ) / (M : ℝ) ≤ θ := by
    have h := Nat.floor_le hα0; dsimp only [k₀, α] at h ⊢
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)] at h
    rw [div_le_iff₀ hM_real]; nlinarith
  have hθ_ub : θ < 2 * Real.pi * ((k₀ : ℝ) + 1) / (M : ℝ) := by
    have h := Nat.lt_floor_add_one α; dsimp only [k₀, α] at h ⊢
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)] at h
    rw [lt_div_iff₀ hM_real]; nlinarith
  let e : Fin M ≃ Fin M := finShiftEquiv hM_pos hk₀
  rw [← Equiv.sum_comp e]
  set half := 2 ^ (r - 1)
  have hM_eq : M = 2 * half := by
    conv_lhs => rw [show M = 2 ^ r from rfl, (Nat.sub_add_cancel (Nat.pos_of_ne_zero hr0)).symm,
      pow_succ']
  let g : ℕ → ℝ := fun d ↦
    if d = 0 ∨ d = 1 then 1
    else if d ≤ half then (1 : ℝ) / ((d - 1 : ℕ) : ℝ)
    else (1 : ℝ) / ((M - d : ℕ) : ℝ)
  have hterm : ∀ d : Fin M, ‖(rootsOfUnityBasis M (e d)).eval z‖ ≤ g d.val := fun d ↦ by
    dsimp only [g]; split_ifs with h01 hle
    · exact norm_rootsOfUnityBasis_eval_le_one M (e d) hz.le
    · set φ : ℝ := 2 * Real.pi * ((k₀ + d.val : ℕ) : ℝ) / (M : ℝ)
      have hcast : ((k₀ + d.val : ℕ) : ℝ) = (k₀ : ℝ) + (d.val : ℝ) := by push_cast; ring
      have hδ_lo : Real.pi * ((d.val - 1 : ℕ) : ℝ) / (M : ℝ) ≤ (φ - θ) / 2 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d.val), Nat.cast_one]; dsimp only [φ]; rw [hcast]
        linarith [show (2 * Real.pi * ((k₀ : ℝ) + (d.val : ℝ)) / (M : ℝ) -
          2 * Real.pi * ((k₀ : ℝ) + 1) / (M : ℝ)) / 2 =
            Real.pi * ((d.val : ℝ) - 1) / (M : ℝ) by ring]
      have hδ_hi : (φ - θ) / 2 ≤ Real.pi / 2 := by
        dsimp only [φ]; rw [hcast]
        have : (2 : ℝ) * (d.val : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 2 * d.val ≤ M)
        have : 2 * Real.pi * (d.val : ℝ) / (M : ℝ) ≤ Real.pi := by
          rw [div_le_iff₀ hM_real]; nlinarith [Real.pi_pos]
        linarith [show 2 * Real.pi * ((k₀ : ℝ) + (d.val : ℝ)) / (M : ℝ) -
          2 * Real.pi * (k₀ : ℝ) / (M : ℝ) = 2 * Real.pi * (d.val : ℝ) / (M : ℝ) by ring]
      have habs : |(θ - φ) / 2| = (φ - θ) / 2 := by
        rw [show (θ - φ) / 2 = -((φ - θ) / 2) by ring, abs_neg,
          abs_of_nonneg (le_trans (by positivity) hδ_lo)]
      exact rootsOfUnityBasis_eval_norm_le_inv_of_angle (φ := φ) hM_pos (by omega) hz hz_exp
        (by change rootOfUnity M ⟨(k₀ + d.val) % M, _⟩ = _
            simpa [φ] using rootOfUnity_mod_exp hM_pos (k₀ + d.val) 0)
        (by rw [habs]; exact hδ_lo) (by rw [habs]; exact hδ_hi)
    · set φ : ℝ := 2 * Real.pi * ((k₀ + d.val : ℕ) : ℝ) / (M : ℝ) - 2 * Real.pi
      have hcast : ((k₀ + d.val : ℕ) : ℝ) = (k₀ : ℝ) + (d.val : ℝ) := by push_cast; ring
      have hδ_lo : Real.pi * ((M - d.val : ℕ) : ℝ) / (M : ℝ) ≤ (θ - φ) / 2 := by
        rw [Nat.cast_sub (by omega : d.val ≤ M)]; dsimp only [φ]; rw [hcast]
        linarith [show (2 * Real.pi * (k₀ : ℝ) / (M : ℝ) -
          (2 * Real.pi * ((k₀ : ℝ) + (d.val : ℝ)) / (M : ℝ) - 2 * Real.pi)) / 2 =
          Real.pi * ((M : ℝ) - (d.val : ℝ)) / (M : ℝ) by field_simp [hM_real.ne']; ring]
      have hδ_hi : (θ - φ) / 2 ≤ Real.pi / 2 := by
        dsimp only [φ]; rw [hcast]
        have hd_ge : (M : ℝ) / 2 + 1 ≤ (d.val : ℝ) := by
          have h1 : (2 : ℝ) * ((half + 1 : ℕ) : ℝ) ≤ 2 * (d.val : ℝ) := by
            exact_mod_cast (by omega : 2 * (half + 1) ≤ 2 * d.val)
          have hMeqR : (M : ℝ) = 2 * (half : ℝ) := by exact_mod_cast hM_eq
          push_cast at h1; linarith
        have : 2 * Real.pi * ((M : ℝ) + 1 - (d.val : ℝ)) / (M : ℝ) ≤ Real.pi := by
          rw [div_le_iff₀ hM_real]; nlinarith [Real.pi_pos]
        linarith [show 2 * Real.pi * ((k₀ : ℝ) + 1) / (M : ℝ) -
          (2 * Real.pi * ((k₀ : ℝ) + (d.val : ℝ)) / (M : ℝ) - 2 * Real.pi) =
          2 * Real.pi * ((M : ℝ) + 1 - (d.val : ℝ)) / (M : ℝ) by field_simp [hM_real.ne']; ring]
      have habs : |(θ - φ) / 2| = (θ - φ) / 2 := abs_of_nonneg (le_trans (by positivity) hδ_lo)
      exact rootsOfUnityBasis_eval_norm_le_inv_of_angle (φ := φ) hM_pos (by omega) hz hz_exp
        (by change rootOfUnity M ⟨(k₀ + d.val) % M, _⟩ = _
            simpa [φ, sub_eq_add_neg] using rootOfUnity_mod_exp hM_pos (k₀ + d.val) (-1))
        (by rw [habs]; exact hδ_lo) (by rw [habs]; exact hδ_hi)
  calc ∑ d : Fin M, ‖(rootsOfUnityBasis M (e d)).eval z‖
      ≤ ∑ d : Fin M, g d.val := Finset.sum_le_sum fun d _ ↦ hterm d
    _ = ∑ d ∈ Finset.range M, g d := Fin.sum_univ_eq_sum_range g M
    _ ≤ 2 + 2 * ∑ h ∈ Finset.Icc (1 : ℕ) half, (1 : ℝ) / (h : ℝ) := by
        have hpart : Finset.range M = {0, 1} ∪ (Finset.Icc 2 half ∪ Finset.Ioo half M) := by
          ext d; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, Finset.mem_Icc, Finset.mem_Ioo]; omega
        have hdisj1 : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 half ∪ Finset.Ioo half M) :=
          Finset.disjoint_left.mpr fun d h1 h2 ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1
            simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioo] at h2; omega
        have hdisj2 : Disjoint (Finset.Icc 2 half) (Finset.Ioo half M) :=
          Finset.disjoint_left.mpr fun d h1 h2 ↦ by
            rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioo] at h2; omega
        rw [hpart, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
        have hs01 : ∑ d ∈ ({0, 1} : Finset ℕ), g d = 2 := by
          rw [Finset.sum_pair (by decide)]; simp [g]; norm_num
        have hs_mid : ∑ d ∈ Finset.Icc 2 half, g d ≤
            ∑ h ∈ Finset.Icc (1 : ℕ) half, (1 : ℝ) / (h : ℝ) := by
          rw [show ∑ d ∈ Finset.Icc 2 half, g d =
              ∑ d ∈ Finset.Icc 2 half, (1 : ℝ) / ((d - 1 : ℕ) : ℝ) from
            Finset.sum_congr rfl fun d hd ↦ by
              rw [Finset.mem_Icc] at hd; dsimp only [g]
              rw [ite_eq_right (by omega), ite_eq_left (by omega)]]
          exact sum_inv_image_le_Icc (f := fun d ↦ d - 1) (fun a ha b hb hab ↦ by
            rw [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at hab; omega)
            (fun d hd ↦ by rw [Finset.mem_Icc] at hd ⊢; omega)
        have hs_hi : ∑ d ∈ Finset.Ioo half M, g d ≤
            ∑ h ∈ Finset.Icc (1 : ℕ) half, (1 : ℝ) / (h : ℝ) := by
          rw [show ∑ d ∈ Finset.Ioo half M, g d =
              ∑ d ∈ Finset.Ioo half M, (1 : ℝ) / ((M - d : ℕ) : ℝ) from
            Finset.sum_congr rfl fun d hd ↦ by
              rw [Finset.mem_Ioo] at hd; dsimp only [g]
              rw [ite_eq_right (by omega), ite_eq_right (by omega)]]
          exact sum_inv_image_le_Icc (f := fun d ↦ M - d) (fun a ha b hb hab ↦ by
            rw [Finset.mem_coe, Finset.mem_Ioo] at ha hb; dsimp only at hab; omega)
            (fun d hd ↦ by rw [Finset.mem_Ioo] at hd; rw [Finset.mem_Icc]; omega)
        linarith
    _ ≤ 2 + 2 * (((r - 1 : ℕ) : ℝ) + 1) := by linarith [sum_inv_Icc_two_pow_le (r - 1)]
    _ ≤ 4 * ((r : ℝ) + 1) := by
        have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
          rw [Nat.cast_sub (Nat.pos_of_ne_zero hr0), Nat.cast_one]
        have hr_ge : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr0
        linarith

/-! ### 3. Complex $M$-th root fiber factorization -/

private lemma preimage_pow_fiber {M : ℕ} (hM : 1 ≤ M) {W Z : Finset ℂ}
    (hZ : ∀ z : ℂ, z ∈ Z ↔ z ^ M ∈ W) {w : ℂ} (hw : w ∈ W) (hw_norm : ‖w‖ = 1) :
    ∃ v₀ : ℂ, ‖v₀‖ = 1 ∧ v₀ ^ M = w ∧
      Finset.image (fun h : Fin M ↦ v₀ * rootOfUnity M h) Finset.univ =
        Z.filter fun v ↦ v ^ M = w := by
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (hw_norm.symm ▸ one_ne_zero)
  set v₀ : ℂ := Complex.exp ((w.arg / (M : ℝ) : ℝ) * Complex.I)
  have hv₀_pow : v₀ ^ M = w := by
    have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← Complex.exp_natCast_mul,
      show (M : ℂ) * (((w.arg / (M : ℝ) : ℝ) : ℂ) * Complex.I) = (w.arg : ℂ) * Complex.I by
        push_cast; field_simp [hM0],
      ← one_mul (Complex.exp _), ← Complex.ofReal_one, ← hw_norm,
      Complex.norm_mul_exp_arg_mul_I w]
  refine ⟨v₀, Complex.norm_exp_ofReal_mul_I _, hv₀_pow, ?_⟩
  ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, hZ]
  refine ⟨fun ⟨h, hv⟩ ↦ ?_, fun ⟨_, hvpow⟩ ↦ ?_⟩
  · subst hv
    have hpow : (v₀ * rootOfUnity M h) ^ M = w := by
      rw [mul_pow, hv₀_pow, rootOfUnity_pow, mul_one]
    exact ⟨hpow ▸ hw, hpow⟩
  · obtain ⟨h, hh⟩ := exists_rootOfUnity_of_pow_eq_one hM
      (show (v / v₀) ^ M = 1 by rw [div_pow, hvpow, hv₀_pow, div_self hw0])
    exact ⟨h, by rw [← hh, mul_div_cancel₀ _ (Complex.exp_ne_zero _)]⟩

/-- Exact Lagrange basis factorization for an $M$-th power preimage nodal set
$Z = \{z \in \mathbb{C} : z^M \in W\}$ with $W$ on the unit circle. -/
theorem eval_lagrange_basis_preimage_pow {M : ℕ} (hM : 1 ≤ M) {W Z : Finset ℂ}
    (hW : ∀ w ∈ W, ‖w‖ = 1) (hZ : ∀ z : ℂ, z ∈ Z ↔ z ^ M ∈ W)
    {u : ℂ} (hu : u ∈ Z) (z : ℂ) :
    (Lagrange.basis Z id u).eval z =
      (Lagrange.basis W id (u ^ M)).eval (z ^ M) *
        ((M : ℂ)⁻¹ * ∑ t ∈ Finset.range M, (z / u) ^ t) := by
  have huW : u ^ M ∈ W := (hZ u).mp hu
  have hu0 : u ≠ 0 := fun h0 ↦ by
    have h1 := hW (u ^ M) huW; rw [h0, zero_pow (by omega), norm_zero] at h1; exact zero_ne_one h1
  let Q : ℂ[X] := (Lagrange.basis W id (u ^ M)).comp (Polynomial.X ^ M) *
    ((M : ℂ)⁻¹ • ∑ t ∈ Finset.range M, (u⁻¹ • Polynomial.X) ^ t)
  have hQ_eval : ∀ x : ℂ, Q.eval x =
      (Lagrange.basis W id (u ^ M)).eval (x ^ M) *
        ((M : ℂ)⁻¹ * ∑ t ∈ Finset.range M, (x / u) ^ t) := fun x ↦ by
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_finsetSum,
      div_eq_inv_mul]
  rw [← hQ_eval z]; congr 1
  have hZ_card : Z.card = M * W.card := by
    rw [Finset.card_eq_sum_card_fiberwise (fun v hv ↦ (hZ v).mp hv)]
    calc ∑ w ∈ W, (Z.filter fun v ↦ v ^ M = w).card
        = ∑ _w ∈ W, M := Finset.sum_congr rfl fun w hw ↦ by
          obtain ⟨v₀, hv₀_norm, _, hbij⟩ := preimage_pow_fiber hM hZ hw (hW w hw)
          have hv₀_ne : v₀ ≠ 0 := norm_ne_zero_iff.mp (hv₀_norm.symm ▸ one_ne_zero)
          rw [← hbij, Finset.card_image_of_injective _ (fun a b hab ↦
            rootOfUnity_injective M (mul_left_cancel₀ hv₀_ne hab)),
            Finset.card_univ, Fintype.card_fin]
      _ = M * W.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hdegQ : Q.degree < Z.card := by
    have hdeg1 : ((Lagrange.basis W id (u ^ M)).comp (Polynomial.X ^ M)).degree ≤
        ((M * (W.card - 1) : ℕ) : WithBot ℕ) := by
      have hcomp := Polynomial.natDegree_comp_le (p := Lagrange.basis W id (u ^ M))
        (q := (Polynomial.X : ℂ[X]) ^ M)
      rw [Lagrange.natDegree_basis Function.injective_id.injOn huW,
        Polynomial.natDegree_X_pow] at hcomp
      exact Polynomial.degree_le_natDegree.trans
        (WithBot.coe_le_coe.mpr (by simpa [mul_comm] using hcomp))
    have hdeg2 : ((M : ℂ)⁻¹ • ∑ t ∈ Finset.range M, (u⁻¹ • (Polynomial.X : ℂ[X])) ^ t).degree ≤
        ((M - 1 : ℕ) : WithBot ℕ) := by
      refine Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr
        ((Polynomial.natDegree_smul_le _ _).trans
          (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := M - 1) fun t ht ↦ ?_)))
      rw [Finset.mem_range] at ht
      have h1 : (u⁻¹ • (Polynomial.X : ℂ[X])).natDegree ≤ 1 :=
        (Polynomial.natDegree_smul_le _ _).trans (by simp)
      exact Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left t h1).trans (by omega))
    have hW_pos : 1 ≤ W.card := Finset.card_pos.mpr ⟨u ^ M, huW⟩
    have hsum_deg : M * (W.card - 1) + (M - 1) < Z.card := by
      rw [hZ_card]; zify [hW_pos, hM]; nlinarith
    exact (Polynomial.degree_mul_le _ _).trans_lt
      ((add_le_add hdeg1 hdeg2).trans_lt (by exact_mod_cast hsum_deg))
  have hdegB : (Lagrange.basis Z id u).degree < Z.card := by
    rw [Lagrange.degree_basis Function.injective_id.injOn hu]
    exact WithBot.coe_lt_coe.mpr (Nat.sub_lt (Finset.card_pos.mpr ⟨u, hu⟩) one_pos)
  refine (Polynomial.eq_of_degrees_lt_of_eval_index_eq Z Function.injective_id.injOn
    hdegQ hdegB fun v hv ↦ ?_).symm
  rw [hQ_eval]
  by_cases huv : u = v
  · subst huv
    rw [Lagrange.eval_basis_self Function.injective_id.injOn hu]
    change (Lagrange.basis W id (u ^ M)).eval (id (u ^ M)) *
      ((M : ℂ)⁻¹ * ∑ t ∈ Finset.range M, (u / u) ^ t) = 1
    rw [Lagrange.eval_basis_self Function.injective_id.injOn huW, one_mul, div_self hu0]
    simp [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega : M ≠ 0) : (M : ℂ) ≠ 0)]
  · rw [Lagrange.eval_basis_of_ne huv hv]
    change (Lagrange.basis W id (u ^ M)).eval (id (v ^ M)) *
      ((M : ℂ)⁻¹ * ∑ t ∈ Finset.range M, (v / u) ^ t) = 0
    by_cases hpow : v ^ M = u ^ M
    · have hq1 : v / u ≠ 1 := fun h1 ↦ huv ((div_eq_one_iff_eq hu0).mp h1).symm
      have hmul := geom_sum_mul (v / u) M
      rw [div_pow, hpow, div_self (pow_ne_zero M hu0), sub_self] at hmul
      rw [(mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hq1), mul_zero, mul_zero]
    · rw [Lagrange.eval_basis_of_ne (Ne.symm hpow) ((hZ v).mp hv), zero_mul]

/-- Pointwise Lebesgue-function submultiplicativity under $M$-th power preimages. -/
theorem diskLebesgueFunction_preimage_pow_le {M : ℕ} (hM : 1 ≤ M) {W Z : Finset ℂ}
    (hW : ∀ w ∈ W, ‖w‖ = 1) (hZ : ∀ z : ℂ, z ∈ Z ↔ z ^ M ∈ W)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    diskLebesgueFunction Z z ≤ rootsOfUnityLebesgueConstant M * diskLebesgueFunction W (z ^ M) := by
  rw [diskLebesgueFunction_def, diskLebesgueFunction_def, Finset.mul_sum,
    ← Finset.sum_fiberwise_of_maps_to (g := fun u : ℂ ↦ u ^ M) (fun u hu ↦ (hZ u).mp hu)]
  refine Finset.sum_le_sum fun w hw ↦ ?_
  obtain ⟨v₀, hv₀_norm, _, hbij⟩ := preimage_pow_fiber hM hZ hw (hW w hw)
  have hv₀_ne : v₀ ≠ 0 := norm_ne_zero_iff.mp (hv₀_norm.symm ▸ one_ne_zero)
  have hfiber : ∑ u ∈ Z.filter (fun v ↦ v ^ M = w), ‖(Lagrange.basis Z id u).eval z‖ =
      (∑ h : Fin M, ‖(rootsOfUnityBasis M h).eval (z / v₀)‖) *
        ‖(Lagrange.basis W id w).eval (z ^ M)‖ := by
    rw [Finset.sum_mul, ← hbij,
      Finset.sum_image (fun a _ b _ hab ↦ rootOfUnity_injective M (mul_left_cancel₀ hv₀_ne hab))]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    have hmem : v₀ * rootOfUnity M h ∈ Z.filter (fun v ↦ v ^ M = w) :=
      hbij ▸ Finset.mem_image_of_mem _ (Finset.mem_univ h)
    have hsum_eq : ∑ t ∈ Finset.range M, (z / (v₀ * rootOfUnity M h)) ^ t =
        ∑ t ∈ Finset.range M, (z / v₀ / rootOfUnity M h) ^ t :=
      Finset.sum_congr rfl fun t _ ↦ by rw [div_div]
    rw [eval_lagrange_basis_preimage_pow hM hW hZ (Finset.mem_filter.mp hmem).1 z,
      (Finset.mem_filter.mp hmem).2, norm_mul, mul_comm, rootsOfUnityBasis_eval, hsum_eq]
  rw [hfiber]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [rootsOfUnityLebesgueConstant_eq_diskLebesgueConstant,
    ← diskLebesgueFunction_image_rootOfUnity M (z / v₀)]
  exact diskLebesgueFunction_le_diskLebesgueConstant _
    (by rw [norm_div, hv₀_norm, div_one]; exact hz)

/-- Disk Lebesgue-constant submultiplicativity $\Lambda_Z \le U_M \cdot \Lambda_W$ under $M$-th
power preimages $Z = \{z : z^M \in W\}$. -/
theorem diskLebesgueConstant_preimage_pow_le {M : ℕ} (hM : 1 ≤ M) {W Z : Finset ℂ}
    (hW : ∀ w ∈ W, ‖w‖ = 1) (hZ : ∀ z : ℂ, z ∈ Z ↔ z ^ M ∈ W) :
    diskLebesgueConstant Z ≤ rootsOfUnityLebesgueConstant M * diskLebesgueConstant W := by
  refine diskLebesgueConstant_le_of_sphere Z fun z hz ↦
    (diskLebesgueFunction_preimage_pow_le hM hW hZ hz.le).trans ?_
  gcongr
  · rw [rootsOfUnityLebesgueConstant_eq_diskLebesgueConstant]; exact diskLebesgueConstant_nonneg _
  · exact diskLebesgueFunction_le_diskLebesgueConstant W (by rw [norm_pow, hz, one_pow])

/-- Submultiplicativity of the roots-of-unity Lebesgue constants: $U_{M N} \le U_M U_N$. -/
theorem rootsOfUnityLebesgueConstant_mul_le {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    rootsOfUnityLebesgueConstant (M * N) ≤
      rootsOfUnityLebesgueConstant M * rootsOfUnityLebesgueConstant N := by
  rw [rootsOfUnityLebesgueConstant_eq_diskLebesgueConstant (M * N),
    rootsOfUnityLebesgueConstant_eq_diskLebesgueConstant N]
  refine diskLebesgueConstant_preimage_pow_le hM
    (fun w hw ↦ by rcases Finset.mem_image.mp hw with ⟨k, _, rfl⟩; exact norm_rootOfUnity N k)
    fun z ↦ ?_
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨⟨j.val % N, Nat.mod_lt _ (by omega)⟩, ?_⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  · subst hj
    have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [rootOfUnity_mod_exp (by omega) j.val 0, rootOfUnity_def, ← Complex.exp_natCast_mul]
    congr 1; push_cast; field_simp [hM0, hN0]; ring
  · obtain ⟨j, hj⟩ := exists_rootOfUnity_of_pow_eq_one (Nat.mul_pos hM hN)
      (by rw [pow_mul, ← hk, rootOfUnity_pow])
    exact ⟨j, hj.symm⟩

/-- Bound $U_{2^d} \le \frac{\sqrt{2}}{2} \cdot 2^d$ for all $d \ge 1$. -/
theorem rootsOfUnityLebesgueConstant_two_pow_le_half_sqrt_two {d : ℕ} (hd : 1 ≤ d) :
    rootsOfUnityLebesgueConstant (2 ^ d) ≤ (Real.sqrt 2 / 2) * (2 ^ d : ℝ) := by
  have hd_eq : 2 ^ d = 2 * 2 ^ (d - 1) := by
    conv_lhs => rw [(Nat.sub_add_cancel hd).symm, pow_succ']
  rw [show (2 ^ d : ℝ) = 2 * (2 ^ (d - 1) : ℝ) by exact_mod_cast hd_eq]
  conv_lhs => rw [hd_eq]
  calc rootsOfUnityLebesgueConstant (2 * 2 ^ (d - 1))
      ≤ rootsOfUnityLebesgueConstant 2 * rootsOfUnityLebesgueConstant (2 ^ (d - 1)) :=
        rootsOfUnityLebesgueConstant_mul_le (by decide) Nat.one_le_two_pow
    _ ≤ Real.sqrt 2 * (2 ^ (d - 1) : ℕ) := by
        gcongr
        · rw [rootsOfUnityLebesgueConstant_eq_diskLebesgueConstant]
          exact diskLebesgueConstant_nonneg _
        · exact rootsOfUnityLebesgueConstant_two_le
        · exact rootsOfUnityLebesgueConstant_le_self _
    _ = (Real.sqrt 2 / 2) * (2 * (2 ^ (d - 1) : ℝ)) := by push_cast; ring

end Leja

end
