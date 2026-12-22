module

public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Homogeneous Binary Forms and Rudin–Shapiro Functional Equation Rigidity

This module establishes the algebraic rigidity of the homogeneous Rudin–Shapiro functional
equation for finite Laurent polynomials taking values in complex homogeneous binary forms:

1. **Homogeneous degree-`d` binary forms**: defines `Polynomial.evalHomog` together with its
   linearity API, proves coefficient uniqueness (`Polynomial.evalHomog_eq_zero_iff`), linear
   independence of the shifted basis `(x + y) ^ (d - r) * (x - y) ^ r`
   (`Polynomial.eq_zero_of_sum_add_sub_pow_eq_zero`), and Laurent coefficient extraction on
   `ℂ \ {0}` (`Polynomial.eq_zero_of_sum_zpow_eq_zero`).
2. **Homogeneous functional equation rigidity and sharpness**: proves under standard Lean axioms
   that for `1 ≤ d` and `‖μ‖ = 1`, any finite Laurent polynomial satisfying the homogeneous
   Rudin–Shapiro functional equation vanishes identically
   (`Polynomial.eq_zero_of_homogFunctionalEq`), while at `d = 0` a nonzero constant solution
   exists (`Polynomial.exists_nonzero_homogFunctionalEq_zero`).

## Main declarations

- `Polynomial.evalHomog`, `Polynomial.evalHomog_def`, `Polynomial.evalHomog_zero`,
  `Polynomial.evalHomog_add`, `Polynomial.evalHomog_sub`, `Polynomial.evalHomog_smul`.
- `Polynomial.evalHomog_eq_zero_iff`, `Polynomial.eq_zero_of_sum_add_sub_pow_eq_zero`,
  `Polynomial.eq_zero_of_sum_zpow_eq_zero`.
- `Polynomial.eq_zero_of_homogFunctionalEq`, `Polynomial.exists_nonzero_homogFunctionalEq_zero`.

## References

* Tamás Erdélyi, *Improved results on the oscillation of the modulus of the Rudin-Shapiro
  polynomials on the unit circle*, arXiv:1802.02906 (2018) (source licensed under CC0 1.0).
-/

public section

namespace Polynomial

/-- Evaluates the homogeneous bivariate polynomial of degree `d` with coefficient vector
`v : Fin (d + 1) → ℂ` at `(x, y) : ℂ × ℂ`, namely
`∑ r : Fin (d + 1), v r * x ^ (d - r.1) * y ^ r.1`. -/
def evalHomog (d : ℕ) (v : Fin (d + 1) → ℂ) (x y : ℂ) : ℂ :=
  ∑ r : Fin (d + 1), v r * x ^ (d - r.val) * y ^ r.val

/-- Definitional expansion of `Polynomial.evalHomog`. -/
theorem evalHomog_def (d : ℕ) (v : Fin (d + 1) → ℂ) (x y : ℂ) :
    evalHomog d v x y = ∑ r : Fin (d + 1), v r * x ^ (d - r.val) * y ^ r.val := by rfl

@[simp, grind =]
theorem evalHomog_zero (d : ℕ) (x y : ℂ) : evalHomog d 0 x y = 0 := by
  simp [evalHomog_def]

@[simp, grind =]
theorem evalHomog_add (d : ℕ) (v w : Fin (d + 1) → ℂ) (x y : ℂ) :
    evalHomog d (v + w) x y = evalHomog d v x y + evalHomog d w x y := by
  simp only [evalHomog_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

@[simp, grind =]
theorem evalHomog_sub (d : ℕ) (v w : Fin (d + 1) → ℂ) (x y : ℂ) :
    evalHomog d (v - w) x y = evalHomog d v x y - evalHomog d w x y := by
  simp only [evalHomog_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

@[simp, grind =]
theorem evalHomog_smul (d : ℕ) (c : ℂ) (v : Fin (d + 1) → ℂ) (x y : ℂ) :
    evalHomog d (c • v) x y = c * evalHomog d v x y := by
  simp only [evalHomog_def, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private lemma evalHomog_scale (d : ℕ) (v : Fin (d + 1) → ℂ) (c x y : ℂ) :
    evalHomog d v (c * x) (c * y) = c ^ d * evalHomog d v x y := by
  rw [evalHomog_def, evalHomog_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [mul_pow, mul_pow, show c ^ d = c ^ (d - r.val) * c ^ r.val by
    rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp r.isLt)]]; ring

private lemma neg_one_zpow_shift {ζ : ℂ} (hζ : ζ ≠ 0) (n : ℕ) (k : ℤ) :
    (-1 : ℂ) ^ n * ζ ^ (2 * (n : ℤ)) * (ζ ^ k * ((-ζ⁻¹) ^ n)) = ζ ^ (k + (n : ℤ)) := by
  rw [neg_eq_neg_one_mul ζ⁻¹, mul_pow, inv_pow, ← zpow_natCast ζ, ← zpow_neg]
  calc (-1 : ℂ) ^ n * ζ ^ (2 * (n : ℤ)) * (ζ ^ k * ((-1 : ℂ) ^ n * ζ ^ (-(n : ℤ))))
      = ((-1 : ℂ) * (-1 : ℂ)) ^ n * (ζ ^ (2 * (n : ℤ)) * ζ ^ k * ζ ^ (-(n : ℤ))) := by
        rw [mul_pow]; ring
    _ = ζ ^ (k + (n : ℤ)) := by
        rw [← zpow_add₀ hζ, ← zpow_add₀ hζ]; norm_num; congr 1; omega

/-- A homogeneous degree-`d` polynomial over `ℂ` vanishes identically if and only if its
coefficient vector is zero. -/
theorem evalHomog_eq_zero_iff {d : ℕ} {v : Fin (d + 1) → ℂ} :
    (∀ x y : ℂ, evalHomog d v x y = 0) ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h x y ↦ by rw [h, evalHomog_zero]⟩
  let p : ℂ[X] := ∑ r : Fin (d + 1), C (v r) * X ^ r.val
  have hp : p = 0 := Polynomial.funext fun y ↦ by
    have hy := h 1 y; simp only [evalHomog_def, one_pow, mul_one] at hy
    simpa [p, eval_finsetSum] using hy
  ext r
  have hc : p.coeff r.val = 0 := by rw [hp, coeff_zero]
  simp only [p, finsetSum_coeff, coeff_C_mul_X_pow] at hc
  rw [Finset.sum_eq_single r (fun j _ hj ↦ by simp [Fin.ext_iff.not.mp hj.symm])
    (fun hr ↦ (hr (Finset.mem_univ r)).elim)] at hc
  simpa using hc

/-- Linear independence of the basis `(x + y) ^ (d - r) * (x - y) ^ r` (`0 ≤ r ≤ d`) over `ℂ`. -/
theorem eq_zero_of_sum_add_sub_pow_eq_zero {d : ℕ} {c : Fin (d + 1) → ℂ}
    (h : ∀ x y : ℂ, ∑ r : Fin (d + 1), c r * (x + y) ^ (d - r.val) * (x - y) ^ r.val = 0) :
    c = 0 := by
  refine evalHomog_eq_zero_iff.mp fun u v ↦ ?_
  have huv := h ((u + v) / 2) ((u - v) / 2)
  rw [show (u + v) / 2 + (u - v) / 2 = u by ring,
    show (u + v) / 2 - (u - v) / 2 = v by ring] at huv
  simpa [evalHomog_def] using huv

/-- A finite complex Laurent polynomial vanishing at every nonzero complex number has all
coefficients equal to zero. -/
theorem eq_zero_of_sum_zpow_eq_zero {s : Finset ℤ} {g : ℤ → ℂ}
    (h : ∀ ζ : ℂ, ζ ≠ 0 → ∑ k ∈ s, g k * ζ ^ k = 0) :
    ∀ k ∈ s, g k = 0 := by
  classical
  by_cases hs : s.Nonempty
  · let M : ℕ := (-(s.min' hs)).toNat
    have hM : ∀ k ∈ s, 0 ≤ k + (M : ℤ) := fun k hk ↦ by
      have := Finset.min'_le s k hk; omega
    let p : ℂ[X] := ∑ k ∈ s, C (g k) * X ^ (k + (M : ℤ)).toNat
    have hXp : X * p = 0 := Polynomial.funext fun ζ ↦ by
      by_cases hζ : ζ = 0
      · simp [hζ]
      · simp only [eval_mul, eval_X, eval_zero]
        have heval : p.eval ζ = (∑ k ∈ s, g k * ζ ^ k) * ζ ^ M := by
          rw [Finset.sum_mul]
          simp only [p, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [mul_assoc, ← zpow_natCast ζ _, Int.toNat_of_nonneg (hM k hk), zpow_add₀ hζ,
            zpow_natCast]
        rw [heval, h ζ hζ, zero_mul, mul_zero]
    have hp : p = 0 := (mul_eq_zero.mp hXp).resolve_left X_ne_zero
    intro k₀ hk₀
    have hc : p.coeff (k₀ + (M : ℤ)).toNat = 0 := by rw [hp, coeff_zero]
    simp only [p, finsetSum_coeff, coeff_C_mul_X_pow] at hc
    rw [Finset.sum_eq_single k₀ (fun k hk hne ↦ by
      have := Int.toNat_of_nonneg (hM k₀ hk₀); have := Int.toNat_of_nonneg (hM k hk)
      simp [show (k₀ + (M : ℤ)).toNat ≠ (k + (M : ℤ)).toNat by omega])
      (fun hn ↦ (hn hk₀).elim)] at hc
    simpa using hc
  · intro k hk; exact (hs ⟨k, hk⟩).elim

private lemma eq_C_mul_of_monic_mul_eq {P Q D : ℂ[X]} {n : ℕ} {μ : ℂ}
    (hμ : μ ≠ 0) (hD : D.Monic) (hDdeg : D.natDegree = n)
    (hPdeg : P.natDegree ≤ n) (heq : C μ * P = D * Q) :
    Q = C (μ * P.coeff n) ∧ P = C (P.coeff n) * D := by
  have hQdeg : Q.natDegree = 0 := by
    by_cases hQ : Q = 0
    · simp [hQ]
    · have := Polynomial.natDegree_mul hD.ne_zero hQ
      have := natDegree_C_mul_le μ P; have := congrArg natDegree heq; omega
  have hQC : Q = C (Q.coeff 0) := eq_C_of_natDegree_eq_zero hQdeg
  have hcoeff : μ * P.coeff n = Q.coeff 0 := by
    have hc := congrArg (fun q : ℂ[X] ↦ q.coeff n) heq
    rw [hQC, coeff_C_mul, coeff_mul_C] at hc
    have hDn : D.coeff n = 1 := by rw [← hDdeg]; exact hD.coeff_natDegree
    simpa [hDn] using hc
  have hQeq : Q = C (μ * P.coeff n) := by rw [hQC, ← hcoeff]
  refine ⟨hQeq, mul_left_cancel₀ (C_ne_zero.mpr hμ) ?_⟩
  rw [heq, hQeq, map_mul]; ring

private lemma two_mul_eq_of_norm_sqrt_two_inv_pow {d m : ℕ} {μ : ℂ} (hμ : ‖μ‖ = 1)
    (h : ‖μ‖ = ‖((√2 : ℂ)⁻¹ ^ d)‖ * (2 : ℝ) ^ m) : 2 * m = d := by
  have hsqrt_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  rw [hμ, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le] at h
  have hpow : (√2) ^ d = (2 : ℝ) ^ m := by
    have hmul : (√2) ^ d * ((√2)⁻¹ ^ d * (2 : ℝ) ^ m) = (√2) ^ d * 1 := by rw [← h]
    rw [mul_one, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hsqrt_pos.ne', one_pow,
      one_mul] at hmul
    exact hmul.symm
  have hsq : ((2 : ℕ) : ℝ) ^ d = ((2 : ℕ) : ℝ) ^ (2 * m) := by
    have h1 : ((√2) ^ d) ^ 2 = (2 : ℝ) ^ d := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
    calc ((2 : ℕ) : ℝ) ^ d = ((√2) ^ d) ^ 2 := by rw [h1]; norm_num
      _ = ((2 : ℝ) ^ m) ^ 2 := by rw [hpow]
      _ = ((2 : ℕ) : ℝ) ^ (2 * m) := by rw [← pow_mul, mul_comm]; norm_num
  exact (Nat.pow_right_injective (by norm_num : 1 < 2) (by exact_mod_cast hsq)).symm

private lemma homogFunctionalEq_laurent_coeff {d : ℕ} {μ : ℂ} {t : Finset ℤ}
    {f : ℤ → Fin (d + 1) → ℂ}
    (hfe : ∀ (ζ : ℂ), ζ ≠ 0 → ∀ (x y : ℂ),
      μ * ∑ ℓ ∈ t, ζ ^ (2 * ℓ) * evalHomog d (f ℓ) x y =
        ∑ ℓ ∈ t, ζ ^ ℓ * evalHomog d (f ℓ)
          ((x + y) / (√2 : ℂ)) (ζ * ((x - y) / (√2 : ℂ))))
    (k₀ : ℤ) (x y : ℂ) :
    (∑ ℓ ∈ t, if 2 * ℓ = k₀ then μ * evalHomog d (f ℓ) x y else 0) =
      (√2 : ℂ)⁻¹ ^ d * ∑ r : Fin (d + 1),
        (if k₀ - (r.val : ℤ) ∈ t then f (k₀ - (r.val : ℤ)) r else 0) *
          (x + y) ^ (d - r.val) * (x - y) ^ r.val := by
  classical
  let b : Fin (d + 1) → ℂ := fun r ↦ (x + y) ^ (d - r.val) * (x - y) ^ r.val
  let L : ℤ → ℂ := fun k ↦ ∑ ℓ ∈ t, if 2 * ℓ = k then μ * evalHomog d (f ℓ) x y else 0
  let R : ℤ → ℂ := fun k ↦ (√2 : ℂ)⁻¹ ^ d * ∑ r : Fin (d + 1),
    (if k - (r.val : ℤ) ∈ t then f (k - (r.val : ℤ)) r else 0) * b r
  let U : Finset ℤ := insert k₀ ((t.image (fun ℓ ↦ 2 * ℓ)) ∪
    (t.biUnion fun ℓ ↦ Finset.univ.image fun r : Fin (d + 1) ↦ ℓ + (r.val : ℤ)))
  have hsum : ∀ ζ : ℂ, ζ ≠ 0 → ∑ k ∈ U, (L k - R k) * ζ ^ k = 0 := fun ζ hζ ↦ by
    have hU_L : ∑ k ∈ U, L k * ζ ^ k = μ * ∑ ℓ ∈ t, ζ ^ (2 * ℓ) * evalHomog d (f ℓ) x y := by
      simp only [L, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      rw [Finset.sum_eq_single (2 * ℓ) (fun _ _ hk ↦ by simp [hk.symm]) (fun hn ↦ (hn
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hℓ)))).elim)]
      simp only [↓reduceIte]; ring
    have hU_R : ∑ k ∈ U, R k * ζ ^ k =
        ∑ ℓ ∈ t, ζ ^ ℓ * evalHomog d (f ℓ) ((x + y) / (√2 : ℂ)) (ζ * ((x - y) / (√2 : ℂ))) := by
      have h1 : ∑ k ∈ U, R k * ζ ^ k = (√2 : ℂ)⁻¹ ^ d * ∑ r : Fin (d + 1),
          ∑ ℓ ∈ t, f ℓ r * b r * ζ ^ (ℓ + (r.val : ℤ)) := by
        rw [show ∑ k ∈ U, R k * ζ ^ k = (√2 : ℂ)⁻¹ ^ d * ∑ r : Fin (d + 1), ∑ k ∈ U,
            (if k - (r.val : ℤ) ∈ t then f (k - (r.val : ℤ)) r else 0) * b r * ζ ^ k by
          simp only [R, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
        congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [show ∑ k ∈ U, (if k - (r.val : ℤ) ∈ t then f (k - (r.val : ℤ)) r else 0) * b r * ζ ^ k =
            ∑ k ∈ U.filter (fun k ↦ k - (r.val : ℤ) ∈ t), f (k - (r.val : ℤ)) r * b r * ζ ^ k by
          rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring]
        symm
        refine Finset.sum_nbij' (fun ℓ ↦ ℓ + (r.val : ℤ)) (fun k ↦ k - (r.val : ℤ))
          (fun ℓ hℓ ↦ Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨ℓ, hℓ, Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩)),
            by simpa using hℓ⟩)
          (fun k hk ↦ (Finset.mem_filter.mp hk).2)
          (fun _ _ ↦ by ring) (fun _ _ ↦ by ring) (fun _ _ ↦ by simp)
      rw [h1, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [show (x + y) / (√2 : ℂ) = (√2 : ℂ)⁻¹ * (x + y) by ring,
        show ζ * ((x - y) / (√2 : ℂ)) = (√2 : ℂ)⁻¹ * (ζ * (x - y)) by ring,
        evalHomog_scale, mul_left_comm, evalHomog_def, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [zpow_add₀ hζ, zpow_natCast, mul_pow]; simp only [b]; ring
    simp only [sub_mul, Finset.sum_sub_distrib, hU_L, hU_R, hfe ζ hζ x y, sub_self]
  simpa only [L, R, b, mul_assoc] using
    sub_eq_zero.mp (eq_zero_of_sum_zpow_eq_zero hsum k₀ (Finset.mem_insert_self k₀ _))

private lemma homogFunctionalEq_min_spec {d : ℕ} (hd : 1 ≤ d) {μ : ℂ} (hμ : ‖μ‖ = 1)
    {t : Finset ℤ} (ht : t.Nonempty) {f : ℤ → Fin (d + 1) → ℂ} (hf_ne : ∀ ℓ ∈ t, f ℓ ≠ 0)
    (hfe : ∀ (ζ : ℂ), ζ ≠ 0 → ∀ (x y : ℂ),
      μ * ∑ ℓ ∈ t, ζ ^ (2 * ℓ) * evalHomog d (f ℓ) x y =
        ∑ ℓ ∈ t, ζ ^ ℓ * evalHomog d (f ℓ)
          ((x + y) / (√2 : ℂ)) (ζ * ((x - y) / (√2 : ℂ)))) :
    2 * t.min' ht = (d : ℤ) ∧
      evalHomog d (f (t.min' ht)) 1 1 ≠ 0 ∧ evalHomog d (f (t.min' ht)) (-1) 1 = 0 := by
  classical
  have hμ_ne : μ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hμ; norm_num at hμ
  have hsqrt_ne : (√2 : ℂ)⁻¹ ^ d ≠ 0 := pow_ne_zero d (inv_ne_zero (by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'))
  let p : ℤ := t.min' ht
  have hp_mem : p ∈ t := Finset.min'_mem t ht
  have hp_ne : f p ≠ 0 := hf_ne p hp_mem
  have hp_le : ∀ ℓ ∈ t, p ≤ ℓ := fun ℓ hℓ ↦ Finset.min'_le t ℓ hℓ
  have hLR := homogFunctionalEq_laurent_coeff hfe
  have hL_min : ∀ x y : ℂ,
      (∑ ℓ ∈ t, if 2 * ℓ = 2 * p then μ * evalHomog d (f ℓ) x y else 0) =
        μ * evalHomog d (f p) x y := fun x y ↦ by
    rw [Finset.sum_eq_single p (fun ℓ _ hne ↦ by simp [show 2 * ℓ ≠ 2 * p by omega])
      (fun hn ↦ (hn hp_mem).elim)]; simp
  have hfp_lt : ∀ r : Fin (d + 1), (r.val : ℤ) < p → f p r = 0 := fun r hr ↦ by
    have hsum0 : ∀ x y : ℂ, ∑ j : Fin (d + 1),
        (if p + (r.val : ℤ) - (j.val : ℤ) ∈ t then f (p + (r.val : ℤ) - (j.val : ℤ)) j else 0) *
          (x + y) ^ (d - j.val) * (x - y) ^ j.val = 0 := fun x y ↦ by
      have hL0 : (∑ ℓ ∈ t, if 2 * ℓ = p + (r.val : ℤ) then μ * evalHomog d (f ℓ) x y else 0) = 0 :=
        Finset.sum_eq_zero fun ℓ hℓ ↦ by
          have := hp_le ℓ hℓ; simp [show 2 * ℓ ≠ p + r.val by omega]
      exact (mul_eq_zero.mp ((hLR (p + (r.val : ℤ)) x y).symm.trans hL0)).resolve_left hsqrt_ne
    simpa [hp_mem] using congrFun (eq_zero_of_sum_add_sub_pow_eq_zero hsum0) r
  have hp_nonneg : 0 ≤ p := by
    by_contra hpneg; push Not at hpneg
    refine hp_ne (evalHomog_eq_zero_iff.mp fun x y ↦ ?_)
    have hR0 : (√2 : ℂ)⁻¹ ^ d * ∑ r : Fin (d + 1),
        (if 2 * p - (r.val : ℤ) ∈ t then f (2 * p - (r.val : ℤ)) r else 0) *
          (x + y) ^ (d - r.val) * (x - y) ^ r.val = 0 := by
      rw [Finset.sum_eq_zero (fun r _ ↦ by
        simp [show 2 * p - (r.val : ℤ) ∉ t from fun hm ↦ by have := hp_le _ hm; omega]), mul_zero]
    exact (mul_eq_zero.mp
      ((hL_min x y).symm.trans ((hLR (2 * p) x y).trans hR0))).resolve_left hμ_ne
  have hp_le_d : p ≤ (d : ℤ) := by
    by_contra hgt; push Not at hgt
    refine hp_ne ?_; ext r; exact hfp_lt r (by omega)
  let pNat : ℕ := p.toNat
  have hpNat_cast : (pNat : ℤ) = p := Int.toNat_of_nonneg hp_nonneg
  have hpNat_le : pNat ≤ d := by omega
  let rp : Fin (d + 1) := ⟨pNat, Nat.lt_succ_of_le hpNat_le⟩
  let c : Fin (d + 1) → ℂ :=
    fun r ↦ if 2 * p - (r.val : ℤ) ∈ t then f (2 * p - (r.val : ℤ)) r else 0
  let Pp : ℂ[X] := ∑ r : Fin (d + 1), if pNat ≤ r.val then C (f p r) * X ^ (d - r.val) else 0
  let Qp : ℂ[X] := C ((√2 : ℂ)⁻¹ ^ d) * ∑ r : Fin (d + 1),
    if r.val ≤ pNat then C (c r) * (X + 1) ^ (pNat - r.val) * (X - 1) ^ r.val else 0
  have hPp_eval : ∀ x : ℂ, Pp.eval x = evalHomog d (f p) x 1 := fun x ↦ by
    simp only [Pp, evalHomog_def, eval_finsetSum, one_pow, mul_one]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs with hr
    · simp
    · rw [eval_zero, hfp_lt r (by omega), zero_mul]
  have hPp_deg : Pp.natDegree ≤ d - pNat :=
    (natDegree_sum_le Finset.univ _).trans (Finset.sup_le fun r _ ↦ by
      dsimp only [Function.comp_apply]; split_ifs with hr
      · exact (natDegree_C_mul_X_pow_le (f p r) (d - r.val)).trans (by omega)
      · simp)
  have hPp_coeff : ∀ r : Fin (d + 1), pNat ≤ r.val → Pp.coeff (d - r.val) = f p r := fun r hr ↦ by
    simp only [Pp, finsetSum_coeff]
    rw [Finset.sum_eq_single r (fun j _ hne ↦ by
      split_ifs with hj
      · rw [coeff_C_mul_X_pow]; have := Nat.lt_succ_iff.mp r.isLt; have := Nat.lt_succ_iff.mp j.isLt
        simp [show d - r.val ≠ d - j.val from fun heq ↦ hne (Fin.ext (by omega))]
      · simp) (fun hr' ↦ (hr' (Finset.mem_univ r)).elim)]
    simp [hr]
  have hQp_eq : C μ * Pp = (X + 1) ^ (d - pNat) * Qp := Polynomial.funext fun x ↦ by
    rw [eval_mul, eval_C, hPp_eval, ← hL_min, hLR (2 * p) x 1]
    simp only [Qp, eval_mul, eval_pow, eval_add, eval_X, eval_one, eval_C, eval_finsetSum]
    rw [mul_left_comm]; congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hr : r.val ≤ pNat
    · simp only [hr, ↓reduceIte, c, eval_mul, eval_C, eval_pow, eval_add, eval_sub, eval_X,
        eval_one]
      rw [show (x + 1) ^ (d - r.val) = (x + 1) ^ (d - pNat) * (x + 1) ^ (pNat - r.val) by
        rw [← pow_add]; congr 1; omega]; ring
    · simp only [hr, ↓reduceIte, eval_zero, mul_zero]
      simp [show 2 * p - (r.val : ℤ) ∉ t from fun hm ↦ by have := hp_le _ hm; omega]
  obtain ⟨hQp_C, hPp_C⟩ := eq_C_mul_of_monic_mul_eq hμ_ne
    (by simpa [map_one] using (monic_X_add_C (1 : ℂ)).pow (d - pNat))
    (by rw [← map_one C, natDegree_pow_X_add_C]) hPp_deg hQp_eq
  rw [hPp_coeff rp le_rfl] at hQp_C hPp_C
  have hcp_ne : f p rp ≠ 0 := fun hc0 ↦ hp_ne <| by
    ext r
    by_cases hr : pNat ≤ r.val
    · rw [← hPp_coeff r hr, hPp_C, hc0, map_zero, zero_mul, coeff_zero]; rfl
    · exact hfp_lt r (by omega)
  have hQp_neg_one : μ * f p rp = (√2 : ℂ)⁻¹ ^ d * f p rp * (-2 : ℂ) ^ pNat := by
    rw [← eval_C (a := μ * f p rp) (x := (-1 : ℂ)), ← hQp_C]
    simp only [Qp, eval_mul, eval_C, eval_finsetSum]; rw [mul_assoc]; congr 1
    rw [Finset.sum_eq_single rp (fun r _ hne ↦ by
      by_cases hr : r.val ≤ pNat
      · simp only [hr, ↓reduceIte, eval_mul, eval_C, eval_pow, eval_add, eval_sub, eval_X,
          eval_one, neg_add_cancel, zero_pow (show pNat - r.val ≠ 0 from fun h0 ↦ hne
            (Fin.ext (by simp [rp]; omega))), mul_zero, zero_mul]
      · simp only [hr, ↓reduceIte, eval_zero]) (fun hrp ↦ (hrp (Finset.mem_univ rp)).elim)]
    simp [rp, c, show 2 * p - (rp.val : ℤ) = p by simp [rp]; omega, hp_mem]; norm_num
  have h2p_eq_d : 2 * pNat = d := by
    have hμ_eq : μ = (√2 : ℂ)⁻¹ ^ d * (-2 : ℂ) ^ pNat :=
      mul_right_cancel₀ hcp_ne (by linear_combination hQp_neg_one)
    apply two_mul_eq_of_norm_sqrt_two_inv_pow hμ
    rw [hμ_eq, norm_mul, norm_pow (-2 : ℂ), norm_neg, Complex.norm_ofNat]
  refine ⟨by omega, ?_, ?_⟩
  · rw [← hPp_eval 1, hPp_C]
    simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one]
    exact mul_ne_zero hcp_ne (pow_ne_zero _ (by norm_num))
  · rw [← hPp_eval (-1), hPp_C]
    simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one, neg_add_cancel,
      zero_pow (show d - pNat ≠ 0 by omega), mul_zero]

private def reflectHomogVec (d : ℕ) (v : Fin (d + 1) → ℂ) : Fin (d + 1) → ℂ :=
  fun r ↦ (-1 : ℂ) ^ (d - r.val) * v r.rev

private lemma evalHomog_reflectHomogVec (d : ℕ) (v : Fin (d + 1) → ℂ) (x y : ℂ) :
    evalHomog d (reflectHomogVec d v) x y = evalHomog d v y (-x) := by
  rw [evalHomog_def, evalHomog_def]
  refine (Equiv.sum_comp Fin.revPerm _).symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  have hj : j.val ≤ d := Nat.lt_succ_iff.mp j.isLt
  simp only [Fin.revPerm_apply, reflectHomogVec, Fin.rev_rev,
    show (Fin.rev j).val = d - j.val by simp [Fin.val_rev], Nat.sub_sub_self hj]
  rw [neg_eq_neg_one_mul x, mul_pow]; ring

/-- Homogeneous functional equation rigidity: if `1 ≤ d` and `‖μ‖ = 1`, then any finite Laurent
polynomial `∑ ℓ ∈ s, ζ ^ ℓ * evalHomog d (f ℓ) x y` satisfying the Rudin–Shapiro homogeneous
functional equation vanishes identically (`f ℓ = 0` for all `ℓ ∈ s`). -/
theorem eq_zero_of_homogFunctionalEq {d : ℕ} (hd : 1 ≤ d) {μ : ℂ} (hμ : ‖μ‖ = 1)
    {s : Finset ℤ} {f : ℤ → Fin (d + 1) → ℂ}
    (hfe : ∀ (ζ : ℂ), ζ ≠ 0 → ∀ (x y : ℂ),
      μ * ∑ ℓ ∈ s, ζ ^ (2 * ℓ) * evalHomog d (f ℓ) x y =
        ∑ ℓ ∈ s, ζ ^ ℓ * evalHomog d (f ℓ)
          ((x + y) / (√2 : ℂ)) (ζ * ((x - y) / (√2 : ℂ)))) :
    ∀ ℓ ∈ s, f ℓ = 0 := by
  classical
  by_contra hnot; push Not at hnot
  let t : Finset ℤ := s.filter (fun ℓ ↦ f ℓ ≠ 0)
  have ht : t.Nonempty := let ⟨ℓ, hℓs, hℓne⟩ := hnot; ⟨ℓ, Finset.mem_filter.mpr ⟨hℓs, hℓne⟩⟩
  have hfe_t : ∀ (ζ : ℂ), ζ ≠ 0 → ∀ (x y : ℂ),
      μ * ∑ ℓ ∈ t, ζ ^ (2 * ℓ) * evalHomog d (f ℓ) x y =
        ∑ ℓ ∈ t, ζ ^ ℓ * evalHomog d (f ℓ)
          ((x + y) / (√2 : ℂ)) (ζ * ((x - y) / (√2 : ℂ))) := fun ζ hζ x y ↦ by
    have hkill : ∀ ℓ ∈ s, ℓ ∉ t → f ℓ = 0 := fun ℓ hℓs hℓt ↦ by
      by_contra hne; exact hℓt (Finset.mem_filter.mpr ⟨hℓs, hne⟩)
    rw [Finset.sum_subset (Finset.filter_subset _ s) (fun ℓ hℓs hℓt ↦ by simp [hkill ℓ hℓs hℓt]),
      Finset.sum_subset (Finset.filter_subset _ s) (fun ℓ hℓs hℓt ↦ by simp [hkill ℓ hℓs hℓt])]
    exact hfe ζ hζ x y
  obtain ⟨h2p, hfp_one_one, _⟩ :=
    homogFunctionalEq_min_spec hd hμ ht (fun ℓ hℓ ↦ (Finset.mem_filter.mp hℓ).2) hfe_t
  let t' : Finset ℤ := t.image (fun ℓ ↦ (d : ℤ) - ℓ)
  have ht' : t'.Nonempty := ht.image _
  let g : ℤ → Fin (d + 1) → ℂ := fun m ↦ reflectHomogVec d (f ((d : ℤ) - m))
  let μ' : ℂ := (-1 : ℂ) ^ d * μ
  have hg_ne : ∀ m ∈ t', g m ≠ 0 := fun m hm h0 ↦ by
    rcases Finset.mem_image.mp hm with ⟨ℓ, hℓt, rfl⟩
    exact (Finset.mem_filter.mp hℓt).2 (evalHomog_eq_zero_iff.mp fun u w ↦ by
      simpa [g, evalHomog_reflectHomogVec] using congrArg (fun v ↦ evalHomog d v (-w) u) h0)
  have hfe_g : ∀ (ζ : ℂ), ζ ≠ 0 → ∀ (x y : ℂ),
      μ' * ∑ m ∈ t', ζ ^ (2 * m) * evalHomog d (g m) x y =
        ∑ m ∈ t', ζ ^ m * evalHomog d (g m)
          ((x + y) / (√2 : ℂ)) (ζ * ((x - y) / (√2 : ℂ))) := fun ζ hζ x y ↦ by
    let u₀ : ℂ := (x + y) / (√2 : ℂ); let v₀ : ℂ := ζ * ((x - y) / (√2 : ℂ))
    have hbase := congrArg (fun z : ℂ ↦ (-1 : ℂ) ^ d * ζ ^ (2 * (d : ℤ)) * z)
      (hfe_t ζ⁻¹ (inv_ne_zero hζ) y (-x))
    have hLHS : (-1 : ℂ) ^ d * ζ ^ (2 * (d : ℤ)) *
          (μ * ∑ ℓ ∈ t, (ζ⁻¹) ^ (2 * ℓ) * evalHomog d (f ℓ) y (-x)) =
        μ' * ∑ m ∈ t', ζ ^ (2 * m) * evalHomog d (g m) x y := by
      rw [Finset.sum_image (fun _ _ _ _ heq ↦ by omega)]
      simp only [g, sub_sub_cancel, evalHomog_reflectHomogVec]
      rw [show (-1 : ℂ) ^ d * ζ ^ (2 * (d : ℤ)) * (μ * ∑ ℓ ∈ t, (ζ⁻¹) ^ (2 * ℓ) *
            evalHomog d (f ℓ) y (-x)) = μ' * (ζ ^ (2 * (d : ℤ)) *
            ∑ ℓ ∈ t, (ζ⁻¹) ^ (2 * ℓ) * evalHomog d (f ℓ) y (-x)) by simp only [μ']; ring,
        Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [inv_zpow, ← zpow_neg, ← mul_assoc, ← zpow_add₀ hζ]; congr 2; ring
    have hRHS : (-1 : ℂ) ^ d * ζ ^ (2 * (d : ℤ)) *
          (∑ ℓ ∈ t, (ζ⁻¹) ^ ℓ * evalHomog d (f ℓ)
            ((y + -x) / (√2 : ℂ)) (ζ⁻¹ * ((y - -x) / (√2 : ℂ)))) =
        ∑ m ∈ t', ζ ^ m * evalHomog d (g m) u₀ v₀ := by
      rw [Finset.sum_image (fun _ _ _ _ heq ↦ by omega), Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      simp only [g, sub_sub_cancel, evalHomog_reflectHomogVec]
      have h1 : (y + -x) / (√2 : ℂ) = (-ζ⁻¹) * v₀ := by
        simp only [v₀]; field_simp [hζ]; ring
      have h2 : ζ⁻¹ * ((y - -x) / (√2 : ℂ)) = (-ζ⁻¹) * (-u₀) := by
        simp only [u₀]; field_simp [hζ]; ring
      rw [h1, h2, evalHomog_scale, inv_zpow, ← zpow_neg]
      have hc := neg_one_zpow_shift hζ d (-ℓ)
      rw [show -ℓ + (d : ℤ) = (d : ℤ) - ℓ by omega] at hc
      linear_combination evalHomog d (f ℓ) v₀ (-u₀) * hc
    rw [hLHS, hRHS] at hbase; exact hbase
  obtain ⟨h2p', _, hg_neg_one_one⟩ :=
    homogFunctionalEq_min_spec hd (by simp [μ', hμ]) ht' hg_ne hfe_g
  have hmin_t' : t'.min' ht' = (d : ℤ) - t.max' ht := le_antisymm
    (Finset.min'_le t' _ (Finset.mem_image_of_mem _ (Finset.max'_mem t ht)))
    (Finset.le_min' t' _ _ fun m hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨ℓ, hℓt, rfl⟩; have := Finset.le_max' t ℓ hℓt; omega)
  rw [hmin_t'] at h2p' hg_neg_one_one
  have hfq_one_one : evalHomog d (f (t.max' ht)) 1 1 = 0 := by
    simpa [g, evalHomog_reflectHomogVec] using hg_neg_one_one
  rw [show t.min' ht = t.max' ht by omega] at hfp_one_one
  exact hfp_one_one hfq_one_one

/-- Sharpness witness for `Polynomial.eq_zero_of_homogFunctionalEq`: when `d = 0`, the constant
nonzero Laurent polynomial `f 0 = 1` satisfies the homogeneous functional equation with `μ = 1`. -/
theorem exists_nonzero_homogFunctionalEq_zero :
    ∃ (μ : ℂ) (s : Finset ℤ) (f : ℤ → Fin 1 → ℂ),
      ‖μ‖ = 1 ∧
      (∀ (ζ : ℂ), ζ ≠ 0 → ∀ (x y : ℂ),
        μ * ∑ ℓ ∈ s, ζ ^ (2 * ℓ) * evalHomog 0 (f ℓ) x y =
          ∑ ℓ ∈ s, ζ ^ ℓ * evalHomog 0 (f ℓ)
            ((x + y) / (√2 : ℂ)) (ζ * ((x - y) / (√2 : ℂ)))) ∧
      ∃ ℓ ∈ s, f ℓ ≠ 0 := by
  refine ⟨1, {0}, fun _ _ ↦ 1, by simp, fun _ _ _ _ ↦ by simp [evalHomog_def], 0, by simp, ?_⟩
  intro h; have h0 := congrFun h 0; simp at h0

end Polynomial
