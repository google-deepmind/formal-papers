/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Real.Pi.Bounds
import PaperLib.Analysis.Approximation.Jackson.Direct
import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis

/-!
# Chebyshev Coefficient Bounds and Chebyshev–Jackson Approximation

Power-basis coefficient bounds for Chebyshev polynomials of the first kind `Polynomial.Chebyshev.T`
and explicit uniform polynomial approximation of Lipschitz functions on `[-1, 1]` and `[-B, B]`
(`B > 0`) via periodic Jackson means on `AddCircle (2 * π)` with controlled power-basis
coefficients, proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.Analysis.Approximation.ChebyshevJackson.coeff_T_zero_mem`,
  `PaperLib.Analysis.Approximation.ChebyshevJackson.abs_coeff_T_zero_le_one`:
  constant-term values `{-1, 0, 1}` over any commutative ring and unit bound over `ℝ` for `T ℝ k`.
* `PaperLib.Analysis.Approximation.ChebyshevJackson.abs_coeff_T_le`,
  `PaperLib.Analysis.Approximation.ChebyshevJackson.abs_coeff_T_le_three_pow`:
  exponential power-basis coefficient bounds `|(T ℝ k).coeff j| ≤ (1 + √2) ^ k ≤ 3 ^ k`.
* `PaperLib.Analysis.Approximation.ChebyshevJackson.exists_chebyshevJackson_poly_unit`:
  Chebyshev–Jackson uniform polynomial approximation of arbitrary degree `≤ m` (`m ≥ 1`) for
  `L`-Lipschitz functions on `[-1, 1]`, with uniform error `≤ 16 * L / m` and power-basis
  coefficients bounded by `3 * (|g 0| + L) * 3 ^ m`.
* `PaperLib.Analysis.Approximation.ChebyshevJackson.exists_chebyshevJackson_poly_of_lipschitzOn`,
  `PaperLib.Analysis.Approximation.ChebyshevJackson.exists_chebyshevJackson_poly`:
  rescaled Chebyshev–Jackson approximation on `[-B, B]` (`B > 0`) for `L`-Lipschitz functions at
  arbitrary degree `m ≥ 1` (and for any target accuracy `ε > 0`), with uniform error
  `≤ 16 * L * B / m` (resp. `≤ ε`) and power-basis coefficient bound
  `|P.coeff j| ≤ 3 * (|f 0| + L * B) * 3 ^ m * (B⁻¹) ^ j`.

## References

* Peter Borwein and Tamás Erdélyi, *Polynomials and Polynomial Inequalities*, Graduate Texts in
  Mathematics 161, Springer, 1995, doi:10.1007/978-1-4612-0793-1.
* Ronald A. DeVore and George G. Lorentz, *Constructive Approximation*, Grundlehren der
  mathematischen Wissenschaften 303, Springer, 1993, doi:10.1007/978-3-662-02888-9.
* R. Bojanic and M. Vuilleumier, *On the rate of convergence of Fourier-Legendre series of
  functions of bounded variation*, J. Approx. Theory **31** (1981), 67–79,
  doi:10.1016/0021-9045(81)90031-9.
* Yvon Maday and Alfio Quarteroni, *Legendre and Chebyshev spectral approximations of Burgers'
  equation*, Numer. Math. **37** (1981), 321–332, doi:10.1007/bf01400311.
* Arash A. Amini, Luciano Vinas, *Wasserstein Concentration of Empirical Measures for Dependent
  Data via the Method of Moments*, arXiv:2601.07228 (2026) (source licensed under CC BY 4.0).

## Tags

Chebyshev polynomials, Jackson approximation, Lipschitz functions, polynomial approximation
-/

public section

noncomputable section

open MeasureTheory Metric Polynomial.Chebyshev Real Set
open scoped Polynomial Finset NNReal

namespace PaperLib.Analysis.Approximation.ChebyshevJackson

/-! ### 1. Chebyshev Power-Basis Coefficient Bounds -/

/-- The constant term `(T R k).coeff 0` of the `k`-th Chebyshev polynomial of the first kind over
any commutative ring `R` lies in `{-1, 0, 1}` for every `k : ℕ`. -/
theorem coeff_T_zero_mem {R : Type*} [CommRing R] (k : ℕ) :
    (T R k).coeff 0 ∈ ({-1, 0, 1} : Set R) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih1 _ =>
    have hrec : T R (n + 2 : ℕ) = 2 * Polynomial.X * T R (n + 1 : ℕ) - T R (n : ℕ) := by
      have h := T_add_two R (n : ℕ)
      norm_cast at h ⊢
    have hcoeff : (T R (n + 2 : ℕ)).coeff 0 = -(T R (n : ℕ)).coeff 0 := by
      rw [hrec, Polynomial.coeff_sub,
        show (2 : R[X]) * Polynomial.X * T R (n + 1 : ℕ) =
          (2 * T R (n + 1 : ℕ)) * Polynomial.X by ring,
        Polynomial.coeff_mul_X_zero, zero_sub]
    rw [hcoeff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ih1 ⊢
    rcases ih1 with h | h | h <;> simp [h]

/-- The constant term of `T ℝ k` has absolute value at most `1` for every `k : ℕ`. -/
theorem abs_coeff_T_zero_le_one (k : ℕ) : |(T ℝ k).coeff 0| ≤ 1 := by
  have hmem := coeff_T_zero_mem (R := ℝ) k
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h | h <;> simp [h]

/-- Every power-basis coefficient of `T ℝ k` satisfies `|(T ℝ k).coeff j| ≤ (1 + √2) ^ k`. -/
theorem abs_coeff_T_le (k j : ℕ) : |(T ℝ k).coeff j| ≤ (1 + Real.sqrt 2) ^ k := by
  set c : ℝ := 1 + Real.sqrt 2
  have hc_one : 1 ≤ c := by linarith [Real.sqrt_nonneg 2]
  have hc_nonneg : 0 ≤ c := zero_le_one.trans hc_one
  induction k using Nat.twoStepInduction generalizing j with
  | zero =>
    rw [show ((0 : ℕ) : ℤ) = 0 from rfl, T_zero]
    rcases j with _ | j
    · simp
    · simp [Polynomial.coeff_one]
  | one =>
    rw [show ((1 : ℕ) : ℤ) = 1 from rfl, T_one]
    rcases j with _ | _ | j
    · simpa using hc_nonneg
    · simpa using hc_one
    · simp [Polynomial.coeff_X, hc_nonneg]
  | more n ih1 ih2 =>
    rcases j with _ | j
    · exact (abs_coeff_T_zero_le_one (n + 2)).trans (one_le_pow₀ hc_one)
    · have hrec : T ℝ (n + 2 : ℕ) = 2 * Polynomial.X * T ℝ (n + 1 : ℕ) - T ℝ (n : ℕ) := by
        have h := T_add_two ℝ (n : ℕ)
        norm_cast at h ⊢
      have hcoeff : (T ℝ (n + 2 : ℕ)).coeff (j + 1) =
          2 * (T ℝ (n + 1 : ℕ)).coeff j - (T ℝ (n : ℕ)).coeff (j + 1) := by
        rw [hrec, Polynomial.coeff_sub, ← Polynomial.C_ofNat, mul_assoc,
          Polynomial.coeff_C_mul, mul_comm Polynomial.X _, Polynomial.coeff_mul_X]
      have hc_sq : 2 * c + 1 = c ^ 2 := by
        dsimp only [c]
        have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
        linear_combination -hsq
      calc
        |(T ℝ (n + 2 : ℕ)).coeff (j + 1)|
            = |2 * (T ℝ (n + 1 : ℕ)).coeff j - (T ℝ (n : ℕ)).coeff (j + 1)| := by
              rw [hcoeff]
        _ ≤ |2 * (T ℝ (n + 1 : ℕ)).coeff j| + |(T ℝ (n : ℕ)).coeff (j + 1)| :=
              abs_sub _ _
        _ = 2 * |(T ℝ (n + 1 : ℕ)).coeff j| + |(T ℝ (n : ℕ)).coeff (j + 1)| := by
              rw [abs_mul, abs_of_pos two_pos]
        _ ≤ 2 * c ^ (n + 1) + c ^ n :=
              add_le_add (mul_le_mul_of_nonneg_left (ih2 j) two_pos.le) (ih1 (j + 1))
        _ = c ^ n * (2 * c + 1) := by ring
        _ = c ^ (n + 2) := by rw [hc_sq]; ring

/-- Coarse power-basis coefficient bound `|(T ℝ k).coeff j| ≤ 3 ^ k` for all `k, j : ℕ`. -/
theorem abs_coeff_T_le_three_pow (k j : ℕ) : |(T ℝ k).coeff j| ≤ (3 : ℝ) ^ k := by
  have hs2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  exact (abs_coeff_T_le k j).trans
    (pow_le_pow_left₀ (by positivity) (by linarith) k)

/-! ### 2. Chebyshev–Jackson Approximation on `[-1, 1]` -/

private lemma sum_Icc_eq_sum_range (m : ℕ) (f : ℤ → ℝ) :
    ∑ k ∈ Finset.Icc (-(m : ℤ)) m, f k =
      ∑ r ∈ Finset.range (m + 1), if r = 0 then f 0 else f r + f (-r) := by
  induction m with
  | zero => simp
  | succ n ih =>
    have hset : Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ) =
        insert ((n + 1 : ℕ) : ℤ)
          (insert (-((n + 1 : ℕ) : ℤ)) (Finset.Icc (-(n : ℤ)) n)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hn1 : ((n + 1 : ℕ) : ℤ) ∉
        insert (-((n + 1 : ℕ) : ℤ)) (Finset.Icc (-(n : ℤ)) n) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hn2 : -((n + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(n : ℤ)) n := by
      simp only [Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert hn1, Finset.sum_insert hn2, ih,
      Finset.sum_range_succ (fun r : ℕ ↦ if r = 0 then f 0 else f r + f (-r)) (n + 1),
      ite_eq_right (Nat.succ_ne_zero n)]
    push_cast
    ring

private lemma fourier_two_pi_add_neg (k : ℤ) (θ : ℝ) :
    AddCircle.fourier (T := 2 * π) k (θ : AddCircle (2 * π)) +
        AddCircle.fourier (T := 2 * π) k ((-θ : ℝ) : AddCircle (2 * π)) =
      ((2 * Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) := by
  rw [AddCircle.fourier_coe_apply, AddCircle.fourier_coe_apply]
  have h1 : 2 * (π : ℂ) * Complex.I * (k : ℤ) * (θ : ℝ) / ((2 * π : ℝ) : ℂ) =
      (k : ℂ) * (θ : ℂ) * Complex.I := by
    push_cast
    field_simp [Real.pi_ne_zero]
  have h2 : 2 * (π : ℂ) * Complex.I * (k : ℤ) * ((-θ : ℝ) : ℂ) / ((2 * π : ℝ) : ℂ) =
      -((k : ℂ) * (θ : ℂ) * Complex.I) := by
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [h1, h2]
  push_cast [Complex.cos]
  rw [neg_mul]
  ring

private lemma geom_sum_three_le (m : ℕ) :
    ∑ r ∈ Finset.range (m + 1), (3 : ℝ) ^ r ≤ (3 / 2 : ℝ) * (3 : ℝ) ^ m := by
  have hgeom : ∀ n : ℕ, 2 * ∑ r ∈ Finset.range (n + 1), (3 : ℝ) ^ r = (3 : ℝ) ^ (n + 1) - 1 := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have h := hgeom m
  rw [pow_succ'] at h
  linarith

section UnitInterval

private local instance instFactTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

private lemma liftCos_properties {L : ℝ} (hL : 0 ≤ L) {g : ℝ → ℝ}
    (hg_lip : LipschitzOnWith L.toNNReal g (Set.Icc (-1) 1)) :
    ∃ G_lift : C(AddCircle (2 * π), ℂ),
      (∀ θ : ℝ, G_lift (θ : AddCircle (2 * π)) = (g (Real.cos θ) : ℂ)) ∧
      (∀ u v : AddCircle (2 * π), ‖G_lift u - G_lift v‖ ≤ L * dist u v) ∧
      ‖G_lift‖ ≤ |g 0| + L ∧
      (∀ u : AddCircle (2 * π), G_lift (-u) = G_lift u) := by
  let G : ℝ → ℂ := fun θ ↦ (g (Real.cos θ) : ℂ)
  have hG_per : Function.Periodic G (2 * π) := fun θ ↦ by
    simp [G, Real.cos_add_two_pi]
  have hG_cont : Continuous G :=
    Complex.continuous_ofReal.comp
      (hg_lip.continuousOn.comp_continuous Real.continuous_cos fun θ ↦
        ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)
  let G_lift : C(AddCircle (2 * π), ℂ) := AddCircle.liftPeriodic G hG_per hG_cont
  have hG_lip : ∀ θ₁ θ₂ : ℝ, ‖G θ₁ - G θ₂‖ ≤ L * |θ₁ - θ₂| := fun θ₁ θ₂ ↦ by
    have hc1 : Real.cos θ₁ ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨Real.neg_one_le_cos θ₁, Real.cos_le_one θ₁⟩
    have hc2 : Real.cos θ₂ ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨Real.neg_one_le_cos θ₂, Real.cos_le_one θ₂⟩
    have hd1 := hg_lip.dist_le_mul (Real.cos θ₁) hc1 (Real.cos θ₂) hc2
    have hd2 := Real.lipschitzWith_cos.dist_le_mul θ₁ θ₂
    rw [Real.coe_toNNReal L hL, Real.dist_eq, Real.dist_eq] at hd1
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hd2
    have hnorm : ‖G θ₁ - G θ₂‖ = |g (Real.cos θ₁) - g (Real.cos θ₂)| := by
      dsimp only [G]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    exact hd1.trans (mul_le_mul_of_nonneg_left hd2 hL)
  refine ⟨G_lift, fun θ ↦ AddCircle.liftPeriodic_coe G hG_per hG_cont θ, ?_, ?_, ?_⟩
  · intro u v
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk'_surjective _ v
    change ‖G_lift u - G_lift (θ : AddCircle (2 * π))‖ ≤ L * dist u (θ : AddCircle (2 * π))
    obtain ⟨w, hw_coe, hw_norm⟩ :=
      AddCircle.exists_coe_eq_and_abs_eq_norm (u - (θ : AddCircle (2 * π)))
    have hu_eq : u = ((θ + w : ℝ) : AddCircle (2 * π)) := by
      rw [AddCircle.coe_add, hw_coe, add_sub_cancel]
    rw [hu_eq, AddCircle.liftPeriodic_coe, AddCircle.liftPeriodic_coe]
    refine (hG_lip (θ + w) θ).trans_eq ?_
    rw [add_sub_cancel_left, hw_norm, dist_eq_norm, AddCircle.coe_add, add_sub_cancel_left, hw_coe]
  · rw [ContinuousMap.norm_le _ (by positivity)]
    intro u
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
    change ‖G_lift (θ : AddCircle (2 * π))‖ ≤ |g 0| + L
    rw [AddCircle.liftPeriodic_coe]
    have hc : Real.cos θ ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
    have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hd := hg_lip.dist_le_mul (Real.cos θ) hc 0 h0
    rw [Real.coe_toNNReal L hL, Real.dist_eq, Real.dist_eq, sub_zero] at hd
    have hnorm : ‖G θ‖ = |g (Real.cos θ)| := by
      dsimp only [G]
      rw [Complex.norm_real, Real.norm_eq_abs]
    have hcos_le : L * |Real.cos θ| ≤ L := by
      simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) hL
    rw [hnorm]
    calc
      |g (Real.cos θ)| = |(g (Real.cos θ) - g 0) + g 0| := by ring_nf
      _ ≤ |g (Real.cos θ) - g 0| + |g 0| := abs_add_le _ _
      _ ≤ L * |Real.cos θ| + |g 0| := add_le_add_left hd _
      _ ≤ L + |g 0| := add_le_add_left hcos_le _
      _ = |g 0| + L := add_comm _ _
  · intro u
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
    change G_lift (-(θ : AddCircle (2 * π))) = G_lift (θ : AddCircle (2 * π))
    rw [← AddCircle.coe_neg, AddCircle.liftPeriodic_coe, AddCircle.liftPeriodic_coe]
    simp [G]

private lemma circleJacksonMean_even_err_le {L : ℝ} (hL : 0 ≤ L) {m : ℕ}
    (hm : 1 ≤ m) (G_lift : C(AddCircle (2 * π), ℂ))
    (hG_lip : ∀ u v : AddCircle (2 * π), ‖G_lift u - G_lift v‖ ≤ L * dist u v)
    (hG_neg : ∀ u : AddCircle (2 * π), G_lift (-u) = G_lift u) :
    let N := m / 2 + 1
    let Q := AddCircle.circleJacksonMean N G_lift
    Q ∈ AddCircle.trigPolySubspace (2 * π) m ∧
      ‖G_lift - Q‖ ≤ 16 * L / (m : ℝ) ∧
      (∀ u : AddCircle (2 * π), Q (-u) = Q u) := by
  let N : ℕ := m / 2 + 1
  have hN_one : 1 ≤ N := Nat.le_add_left 1 _
  have hdeg_le : 2 * N - 2 ≤ m := by omega
  let Q : C(AddCircle (2 * π), ℂ) := AddCircle.circleJacksonMean N G_lift
  refine ⟨?_, ?_, ?_⟩
  · exact AddCircle.trigPolySubspace_mono hdeg_le
      (AddCircle.circleJacksonMean_mem_trigPolySubspace (T := 2 * π) hN_one G_lift)
  · let δ : ℝ := π / (N : ℝ)
    have hδ : 0 < δ := by positivity
    have hmod : AddCircle.supModulus G_lift δ ≤ L * δ := by
      simpa only [Real.rpow_one] using
        AddCircle.supModulus_le_of_norm_sub_le_mul_dist_rpow zero_le_one hL
          (fun x y ↦ by simpa only [Real.rpow_one] using hG_lip x y) hδ.le
    have hj := AddCircle.norm_sub_circleJacksonMean_le (T := 2 * π) hN_one hδ G_lift
    have hN_ne : (N : ℝ) ≠ 0 := by positivity
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hconst : 1 + (2 * π) / (Real.sqrt 2 * (N : ℝ) * δ) = 1 + Real.sqrt 2 := by
      dsimp only [δ]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
      field_simp [Real.pi_ne_zero, hN_ne, hs2_ne]
      linear_combination -hsq
    have hs2_lt : Real.sqrt 2 < 3 / 2 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hpi_lt : π < 3.15 := Real.pi_lt_d2
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hm_le : (m : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * N)
    have hdiv_N : L / (N : ℝ) ≤ 2 * L / (m : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hm_pos]
      nlinarith
    calc
      ‖G_lift - Q‖
          ≤ (1 + (2 * π) / (Real.sqrt 2 * (N : ℝ) * δ)) * AddCircle.supModulus G_lift δ := hj
      _ = (1 + Real.sqrt 2) * AddCircle.supModulus G_lift δ := by rw [hconst]
      _ ≤ (1 + Real.sqrt 2) * (L * δ) :=
            mul_le_mul_of_nonneg_left hmod (by positivity)
      _ = (1 + Real.sqrt 2) * π * (L / (N : ℝ)) := by dsimp only [δ]; ring
      _ ≤ (1 + 3 / 2) * 3.15 * (2 * L / (m : ℝ)) := by gcongr
      _ = ((1 + 3 / 2) * 3.15 * 2) * (L / (m : ℝ)) := by ring
      _ ≤ 16 * (L / (m : ℝ)) :=
            mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg hL hm_pos.le)
      _ = 16 * L / (m : ℝ) := by ring
  · intro u
    rw [AddCircle.circleJacksonMean_apply, AddCircle.circleJacksonMean_apply,
      ← integral_neg_eq_self]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [AddCircle.circleJacksonKernel_neg]
    congr 1
    rw [← hG_neg (u - y)]
    congr 1
    abel

private lemma even_trigPoly_re_eq_cos_sum {M : ℝ} (hM : 0 ≤ M) {m : ℕ}
    {Q : C(AddCircle (2 * π), ℂ)} (hQ_mem : Q ∈ AddCircle.trigPolySubspace (2 * π) m)
    (hQ_norm : ‖Q‖ ≤ M) (hQ_neg : ∀ u : AddCircle (2 * π), Q (-u) = Q u) :
    ∃ a : ℕ → ℝ, (∀ r : ℕ, |a r| ≤ 2 * M) ∧
      ∀ θ : ℝ, (Q (θ : AddCircle (2 * π))).re =
        ∑ r ∈ Finset.range (m + 1), a r * Real.cos ((r : ℝ) * θ) := by
  let α : ℤ → ℂ := fun r ↦ AddCircle.fourierCoeff (⇑Q) r
  have hα_norm : ∀ r : ℤ, ‖α r‖ ≤ M := fun r ↦ by
    dsimp only [α, fourierCoeff]
    refine (norm_integral_le_of_norm_le (integrable_const M)
      (Filter.Eventually.of_forall fun u ↦ ?_)).trans_eq (by simp)
    rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]
    exact (Q.norm_coe_le_norm u).trans hQ_norm
  let a : ℕ → ℝ := fun r ↦ if r = 0 then (α 0).re else (α r).re + (α (-r)).re
  refine ⟨a, fun r ↦ ?_, fun θ ↦ ?_⟩
  · dsimp only [a]
    split_ifs with hr
    · exact (Complex.abs_re_le_norm (α 0)).trans ((hα_norm 0).trans (by linarith))
    · refine (abs_add_le _ _).trans ?_
      have h1 := (Complex.abs_re_le_norm (α r)).trans (hα_norm r)
      have h2 := (Complex.abs_re_le_norm (α (-r))).trans (hα_norm (-r))
      linarith
  · let B := AddCircle.trigPolyBasis (T := 2 * π) m
    have hexp (φ : ℝ) :
        Q (φ : AddCircle (2 * π)) =
          ∑ r ∈ Finset.Icc (-(m : ℤ)) m,
            α r * AddCircle.fourier (T := 2 * π) r (φ : AddCircle (2 * π)) := by
      have h := congrArg
        (fun f : AddCircle.trigPolySubspace (2 * π) m ↦
          (f : C(AddCircle (2 * π), ℂ)) (φ : AddCircle (2 * π)))
        (B.sum_repr ⟨Q, hQ_mem⟩).symm
      rw [Submodule.coe_sum, FunLike.coe_sum, Finset.sum_apply] at h
      refine h.trans ?_
      have hterm :
          (∑ r : Finset.Icc (-(m : ℤ)) m,
            ((B.repr ⟨Q, hQ_mem⟩ r • B r : AddCircle.trigPolySubspace (2 * π) m) :
              C(AddCircle (2 * π), ℂ)) (φ : AddCircle (2 * π))) =
          ∑ r : Finset.Icc (-(m : ℤ)) m,
            α r.val * AddCircle.fourier (T := 2 * π) r.val (φ : AddCircle (2 * π)) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Submodule.coe_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          AddCircle.coe_trigPolyBasis, AddCircle.trigPolyBasis_repr_apply]
      exact hterm.trans (Finset.sum_coe_sort (Finset.Icc (-(m : ℤ)) m)
        fun r ↦ α r * AddCircle.fourier (T := 2 * π) r (φ : AddCircle (2 * π)))
    have h2Q : (2 : ℂ) * Q (θ : AddCircle (2 * π)) =
        ∑ r ∈ Finset.Icc (-(m : ℤ)) m, α r * ((2 * Real.cos ((r : ℝ) * θ) : ℝ) : ℂ) := by
      have hsym : Q ((-θ : ℝ) : AddCircle (2 * π)) = Q (θ : AddCircle (2 * π)) := by
        rw [AddCircle.coe_neg]; exact hQ_neg _
      calc
        (2 : ℂ) * Q (θ : AddCircle (2 * π))
            = Q (θ : AddCircle (2 * π)) + Q ((-θ : ℝ) : AddCircle (2 * π)) := by
              rw [hsym]; ring
        _ = ∑ r ∈ Finset.Icc (-(m : ℤ)) m,
              α r * (AddCircle.fourier (T := 2 * π) r (θ : AddCircle (2 * π)) +
                AddCircle.fourier (T := 2 * π) r ((-θ : ℝ) : AddCircle (2 * π))) := by
              rw [hexp θ, hexp (-θ), ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun r _ ↦ by ring
        _ = ∑ r ∈ Finset.Icc (-(m : ℤ)) m, α r * ((2 * Real.cos ((r : ℝ) * θ) : ℝ) : ℂ) := by
              refine Finset.sum_congr rfl fun r _ ↦ by rw [fourier_two_pi_add_neg]
    have h2Q_re : 2 * (Q (θ : AddCircle (2 * π))).re =
        2 * ∑ r ∈ Finset.Icc (-(m : ℤ)) m, (α r).re * Real.cos ((r : ℝ) * θ) := by
      have h := congrArg Complex.re h2Q
      rw [show ((2 : ℂ) * Q (θ : AddCircle (2 * π))).re = 2 * (Q (θ : AddCircle (2 * π))).re by
        simp, Complex.re_sum] at h
      refine h.trans ((Finset.sum_congr rfl fun r _ ↦ ?_).trans (Finset.mul_sum _ _ _).symm)
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      ring
    have hQ_icc : (Q (θ : AddCircle (2 * π))).re =
        ∑ r ∈ Finset.Icc (-(m : ℤ)) m, (α r).re * Real.cos ((r : ℝ) * θ) :=
      mul_left_cancel₀ two_ne_zero h2Q_re
    rw [hQ_icc, sum_Icc_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [a]
    split_ifs with hr
    · subst hr; simp
    · rw [Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg]
      ring

/-- **Chebyshev–Jackson Approximation on `[-1, 1]`**: every `L`-Lipschitz function `g : ℝ → ℝ`
on `[-1, 1]` (`0 ≤ L`) and every degree bound `m ≥ 1` admit a polynomial `P : ℝ[X]` of degree
`≤ m` satisfying `|g x - P.eval x| ≤ 16 * L / m` on `[-1, 1]` and
`|P.coeff j| ≤ 3 * (|g 0| + L) * 3 ^ m` for all `j : ℕ`. -/
theorem exists_chebyshevJackson_poly_unit {L : ℝ} (hL : 0 ≤ L) {m : ℕ} (hm : 1 ≤ m)
    {g : ℝ → ℝ} (hg_lip : LipschitzOnWith L.toNNReal g (Set.Icc (-1) 1)) :
    ∃ P : ℝ[X], P.natDegree ≤ m ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |g x - P.eval x| ≤ 16 * L / (m : ℝ)) ∧
      (∀ j : ℕ, |P.coeff j| ≤ 3 * (|g 0| + L) * (3 : ℝ) ^ m) := by
  -- Step 1: Lift `θ ↦ g (cos θ)` to an even `L`-Lipschitz map on `AddCircle (2 * π)`.
  obtain ⟨G_lift, hG_coe, hG_lift_lip, hG_lift_norm, hG_lift_neg⟩ :=
    liftCos_properties hL hg_lip
  -- Step 2: Form the order-`(m / 2 + 1)` periodic Jackson mean `Q` and bound `‖G_lift - Q‖`.
  let Q : C(AddCircle (2 * π), ℂ) := AddCircle.circleJacksonMean (m / 2 + 1) G_lift
  obtain ⟨hQ_mem, hQ_err, hQ_neg⟩ :=
    circleJacksonMean_even_err_le hL hm G_lift hG_lift_lip hG_lift_neg
  have hQ_norm : ‖Q‖ ≤ |g 0| + L :=
    (AddCircle.norm_circleJacksonMean_le _ G_lift).trans hG_lift_norm
  -- Step 3: Expand `Re Q` as a cosine series with coefficients `|a r| ≤ 2 * (|g 0| + L)`.
  obtain ⟨a, ha_norm, hQ_cos⟩ :=
    even_trigPoly_re_eq_cos_sum (by positivity) hQ_mem hQ_norm hQ_neg
  -- Step 4: Convert the cosine polynomial into a Chebyshev expansion `P` and verify all bounds.
  let P : ℝ[X] := ∑ r ∈ Finset.range (m + 1), Polynomial.C (a r) * T ℝ r
  have hdeg : P.natDegree ≤ m := by
    refine Polynomial.natDegree_sum_le_of_forall_le (Finset.range (m + 1)) _ fun r hr ↦ ?_
    have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_le_of_degree_le (degree_T_le r)).trans hr_le)
  refine ⟨P, hdeg, ?_, ?_⟩
  · intro x hx
    set θ : ℝ := Real.arccos x
    have hx_eval : P.eval x = (Q (θ : AddCircle (2 * π))).re := by
      dsimp only [P]
      rw [← Polynomial.coe_evalRingHom, map_sum, hQ_cos θ]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        eval_T_eq_cos_arccos r hx]
    have hg_eval : g x = (G_lift (θ : AddCircle (2 * π))).re := by
      rw [hG_coe θ]
      dsimp only [θ]
      rw [Real.cos_arccos hx.1 hx.2, Complex.ofReal_re]
    rw [hx_eval, hg_eval, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (((G_lift - Q).norm_coe_le_norm _).trans hQ_err)
  · intro j
    have hcoeff_eq : P.coeff j = ∑ r ∈ Finset.range (m + 1), a r * (T ℝ r).coeff j := by
      dsimp only [P]
      rw [← Polynomial.lcoeff_apply, map_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
    rw [hcoeff_eq]
    calc
      |∑ r ∈ Finset.range (m + 1), a r * (T ℝ r).coeff j|
          ≤ ∑ r ∈ Finset.range (m + 1), |a r * (T ℝ r).coeff j| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r ∈ Finset.range (m + 1), |a r| * |(T ℝ r).coeff j| := by
            refine Finset.sum_congr rfl fun r _ ↦ abs_mul _ _
      _ ≤ ∑ r ∈ Finset.range (m + 1), (2 * (|g 0| + L)) * (3 : ℝ) ^ r := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            exact mul_le_mul (ha_norm r) (abs_coeff_T_le_three_pow r j) (abs_nonneg _)
              (by positivity)
      _ = (2 * (|g 0| + L)) * ∑ r ∈ Finset.range (m + 1), (3 : ℝ) ^ r :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * (|g 0| + L)) * ((3 / 2 : ℝ) * (3 : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_left (geom_sum_three_le m) (by positivity)
      _ = 3 * (|g 0| + L) * (3 : ℝ) ^ m := by ring

end UnitInterval

/-! ### 3. Rescaled Chebyshev–Jackson Approximation on `[-B, B]` -/

private lemma coeff_comp_C_mul_X (p : ℝ[X]) (c : ℝ) (j : ℕ) :
    (p.comp (Polynomial.C c * Polynomial.X)).coeff j = p.coeff j * c ^ j := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
  have hcomp : (∑ i ∈ Finset.range (p.natDegree + 1),
      Polynomial.C (p.coeff i) * Polynomial.X ^ i).comp (Polynomial.C c * Polynomial.X) =
      ∑ i ∈ Finset.range (p.natDegree + 1),
        Polynomial.C (p.coeff i * c ^ i) * Polynomial.X ^ i := by
    simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul]
  rw [hcomp, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite,
    mul_one, mul_zero]
  by_cases hj : j ∈ Finset.range (p.natDegree + 1)
  · simp [hj]
  · simp [hj, Polynomial.coeff_eq_zero_of_natDegree_lt (not_lt.mp (Finset.mem_range.not.mp hj))]

/-- **Rescaled Chebyshev–Jackson Approximation on `[-B, B]`**: for every `B > 0`, `L ≥ 0`,
`m ≥ 1`, and `L`-Lipschitz function `f : ℝ → ℝ` on `[-B, B]`, there exists `P : ℝ[X]` of degree
`≤ m` satisfying `|f x - P.eval x| ≤ 16 * L * B / m` on `[-B, B]` and
`|P.coeff j| ≤ 3 * (|f 0| + L * B) * 3 ^ m * (B⁻¹) ^ j` for all `j : ℕ`. -/
theorem exists_chebyshevJackson_poly_of_lipschitzOn {B L : ℝ} (hB : 0 < B) (hL : 0 ≤ L)
    {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ} (hf_lip : LipschitzOnWith L.toNNReal f (Set.Icc (-B) B)) :
    ∃ P : ℝ[X], P.natDegree ≤ m ∧
      (∀ x ∈ Set.Icc (-B) B, |f x - P.eval x| ≤ 16 * L * B / (m : ℝ)) ∧
      (∀ j : ℕ, |P.coeff j| ≤ 3 * (|f 0| + L * B) * (3 : ℝ) ^ m * (B⁻¹) ^ j) := by
  -- Step 1: Rescale `f` to `g(y) = f(B * y)` on `[-1, 1]` and apply the unit-interval bound.
  let g : ℝ → ℝ := fun y ↦ f (B * y)
  have hg_lip : LipschitzOnWith (L * B).toNNReal g (Set.Icc (-1) 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro y₁ hy₁ y₂ hy₂
    have hBy1 : B * y₁ ∈ Set.Icc (-B) B := ⟨by nlinarith [hy₁.1], by nlinarith [hy₁.2]⟩
    have hBy2 : B * y₂ ∈ Set.Icc (-B) B := ⟨by nlinarith [hy₂.1], by nlinarith [hy₂.2]⟩
    have hd := hf_lip.dist_le_mul (B * y₁) hBy1 (B * y₂) hBy2
    rw [Real.coe_toNNReal L hL, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_pos hB] at hd
    rw [Real.coe_toNNReal (L * B) (mul_nonneg hL hB.le), Real.dist_eq, Real.dist_eq]
    exact hd.trans_eq (by ring)
  obtain ⟨P₀, hdeg₀, herr₀, hcoeff₀⟩ :=
    exists_chebyshevJackson_poly_unit (mul_nonneg hL hB.le) hm hg_lip
  -- Step 2: Compose `P₀` with `B⁻¹ * X` and transfer the degree and uniform error bounds.
  let P : ℝ[X] := P₀.comp (Polynomial.C B⁻¹ * Polynomial.X)
  have hdeg : P.natDegree ≤ m := by
    have hlin : (Polynomial.C B⁻¹ * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    exact Polynomial.natDegree_comp_le.trans
      ((Nat.mul_le_mul_left _ hlin).trans (by simpa using hdeg₀))
  refine ⟨P, hdeg, ?_, ?_⟩
  · intro x hx
    set y : ℝ := B⁻¹ * x
    have hy : y ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [Set.mem_Icc] at hx ⊢
      refine ⟨?_, ?_⟩
      · dsimp only [y]
        rw [mul_comm B⁻¹ x, le_mul_inv_iff₀ hB]
        linarith [hx.1]
      · dsimp only [y]
        rw [mul_comm B⁻¹ x, mul_inv_le_iff₀ hB]
        linarith [hx.2]
    have hBy : B * y = x := by
      dsimp only [y]
      rw [← mul_assoc, mul_inv_cancel₀ hB.ne', one_mul]
    have hP_eval : P.eval x = P₀.eval y := by
      dsimp only [P]
      rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [hP_eval, ← hBy]
    exact (herr₀ y hy).trans_eq (by ring)
  -- Step 3: Bound coefficients `|P.coeff j| = |P₀.coeff j| * (B⁻¹) ^ j`.
  · intro j
    dsimp only [P]
    rw [coeff_comp_C_mul_X, abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hB)]
    have h0 : g 0 = f 0 := by simp [g]
    rw [h0] at hcoeff₀
    exact mul_le_mul_of_nonneg_right (hcoeff₀ j) (by positivity)

/-- **Quantitative Chebyshev–Jackson Approximation on `[-B, B]`**: for every `B > 0`, `L ≥ 0`,
target accuracy `ε > 0`, and `L`-Lipschitz function `f : ℝ → ℝ` on `[-B, B]`, there exist a degree
`m ≥ 1` and a polynomial `P : ℝ[X]` of degree `≤ m` satisfying `|f x - P.eval x| ≤ ε` on
`[-B, B]` and `|P.coeff j| ≤ 3 * (|f 0| + L * B) * 3 ^ m * (B⁻¹) ^ j` for all `j : ℕ`. -/
theorem exists_chebyshevJackson_poly {B L ε : ℝ} (hB : 0 < B) (hL : 0 ≤ L) (hε : 0 < ε)
    {f : ℝ → ℝ} (hf_lip : LipschitzOnWith L.toNNReal f (Set.Icc (-B) B)) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ P : ℝ[X], P.natDegree ≤ m ∧
      (∀ x ∈ Set.Icc (-B) B, |f x - P.eval x| ≤ ε) ∧
      (∀ j : ℕ, |P.coeff j| ≤ 3 * (|f 0| + L * B) * (3 : ℝ) ^ m * (B⁻¹) ^ j) := by
  let m : ℕ := max 1 (Nat.ceil (16 * L * B / ε))
  have hm : 1 ≤ m := le_max_left 1 _
  obtain ⟨P, hdeg, herr, hcoeff⟩ :=
    exists_chebyshevJackson_poly_of_lipschitzOn hB hL hm hf_lip
  refine ⟨m, hm, P, hdeg, fun x hx ↦ (herr x hx).trans ?_, hcoeff⟩
  have hm_ge : 16 * L * B / ε ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (16 * L * B / ε)))
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_le_iff₀ hm_pos]
  rw [div_le_iff₀ hε] at hm_ge
  linarith

end PaperLib.Analysis.Approximation.ChebyshevJackson
