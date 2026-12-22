module

public import PaperLib.NumericalAnalysis.Quadrature.NewtonCotesWeights

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Nodal Error Polynomials and Steffensen Error Kernel for Even-Order Newton–Cotes Rules

Nodal error polynomial and Steffensen error kernel for closed Newton–Cotes quadrature of order
`Q ≥ 1`, together with strict positivity of the kernel on `(0, Q)` for all even `Q ≥ 2`:

1. **Nodal error polynomial `Quadrature.newtonCotesNodePoly`**:
   $\omega_Q(X) = \prod_{i = 0}^Q (X - i)$ with degree $Q + 1$, integer roots $0, \dots, Q$,
   factorization $\omega_Q(X) = (X - k) P_{Q, k}(X)$, and reflection anti-symmetry
   $\omega_Q(Q - t) = (-1)^{Q + 1} \omega_Q(t)$.
2. **Steffensen error kernel `Quadrature.newtonCotesErrorKernel`**:
   $G_Q(y) = \int_0^y \omega_Q(t)\,dt$ with reflection symmetry $G_Q(Q - y) = G_Q(y)$ for even $Q$,
   endpoint vanishing $G_Q(Q) = 0$, strict positivity $G_Q(y) > 0$ on $(0, Q)$ for all even
   $Q \ge 2$ via adjacent-factor pairing $\omega_Q(t) + \omega_Q(t + 1) = (2t + 1 - Q)
   \prod_{r=0}^{Q-1}(t - r)$, positive kernel integral $\int_0^Q G_Q(y)\,dy > 0$, and closed-form
   $Q = 2$ integral $\int_0^2 G_2(y)\,dy = 4 / 15$.

## Main declarations

* `Quadrature.newtonCotesNodePoly`, `Quadrature.newtonCotesNodePoly_def`,
  `Quadrature.newtonCotesNodePoly_eval`, `Quadrature.monic_newtonCotesNodePoly`,
  `Quadrature.natDegree_newtonCotesNodePoly`, `Quadrature.newtonCotesNodePoly_eval_node`,
  `Quadrature.newtonCotesNodePoly_eval_eq_zero_iff`,
  `Quadrature.newtonCotesNodePoly_eq_sub_mul_newtonCotesPoly_poly`,
  `Quadrature.newtonCotesNodePoly_eq_sub_mul_newtonCotesPoly`,
  `Quadrature.newtonCotesNodePoly_eval_sub`, `Quadrature.newtonCotesNodePoly_two_eval`.
* `Quadrature.newtonCotesErrorKernel`, `Quadrature.newtonCotesErrorKernel_def`,
  `Quadrature.newtonCotesErrorKernel_apply`, `Quadrature.newtonCotesErrorKernel_zero`,
  `Quadrature.hasDerivAt_newtonCotesErrorKernel`, `Quadrature.continuous_newtonCotesErrorKernel`,
  `Quadrature.newtonCotesErrorKernel_symm`, `Quadrature.newtonCotesErrorKernel_end`,
  `Quadrature.newtonCotesErrorKernel_two_eq`, `Quadrature.integral_newtonCotesErrorKernel_two`,
  `Quadrature.newtonCotesErrorKernel_pos`, `Quadrature.integral_newtonCotesErrorKernel_pos`.

## References

* A. H. Nzokem, *Enhanced Fractional Fourier Transform (FRFT) scheme based on closed
  Newton-Cotes rules*, arXiv:2311.16379 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial

namespace Quadrature

/-! ### 1. Nodal Error Polynomial and Steffensen Kernel -/

/-- The degree-`(Q + 1)` nodal product polynomial `∏_{i=0}^Q (X - i)` over `ℝ`. -/
noncomputable def newtonCotesNodePoly (Q : ℕ) : ℝ[X] :=
  ∏ i ∈ Finset.range (Q + 1), (Polynomial.X - Polynomial.C (i : ℝ))

/-- Definitional unfolding of `Quadrature.newtonCotesNodePoly`. -/
theorem newtonCotesNodePoly_def (Q : ℕ) :
    newtonCotesNodePoly Q =
      ∏ i ∈ Finset.range (Q + 1), (Polynomial.X - Polynomial.C (i : ℝ)) := by
  rfl

/-- Pointwise evaluation formula for `newtonCotesNodePoly Q`. -/
@[simp, grind =]
theorem newtonCotesNodePoly_eval (Q : ℕ) (t : ℝ) :
    (newtonCotesNodePoly Q).eval t = ∏ i ∈ Finset.range (Q + 1), (t - (i : ℝ)) := by
  simp [newtonCotesNodePoly, Polynomial.eval_prod]

/-- `newtonCotesNodePoly Q` is monic for every `Q : ℕ`. -/
theorem monic_newtonCotesNodePoly (Q : ℕ) : (newtonCotesNodePoly Q).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (i : ℝ)

/-- The natural degree of `newtonCotesNodePoly Q` is `Q + 1`. -/
theorem natDegree_newtonCotesNodePoly (Q : ℕ) : (newtonCotesNodePoly Q).natDegree = Q + 1 := by
  have hdeg := Polynomial.natDegree_prod_of_monic (Finset.range (Q + 1))
    (fun i : ℕ ↦ Polynomial.X - Polynomial.C (i : ℝ))
    (fun i _ ↦ Polynomial.monic_X_sub_C (i : ℝ))
  have hsum : ∑ i ∈ Finset.range (Q + 1),
      (Polynomial.X - Polynomial.C (i : ℝ)).natDegree =
      ∑ _i ∈ Finset.range (Q + 1), 1 :=
    Finset.sum_congr rfl fun i _ ↦ Polynomial.natDegree_X_sub_C (i : ℝ)
  rw [newtonCotesNodePoly_def, hdeg, hsum, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_range]

/-- `newtonCotesNodePoly Q` vanishes at every integer node `i ≤ Q`. -/
theorem newtonCotesNodePoly_eval_node {Q i : ℕ} (hi : i ≤ Q) :
    (newtonCotesNodePoly Q).eval (i : ℝ) = 0 := by
  rw [newtonCotesNodePoly_eval]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) (sub_self _)

/-- Roots of `newtonCotesNodePoly Q` in `ℝ` are precisely the integer nodes `k ≤ Q`. -/
theorem newtonCotesNodePoly_eval_eq_zero_iff {Q : ℕ} {t : ℝ} :
    (newtonCotesNodePoly Q).eval t = 0 ↔ ∃ k ≤ Q, t = (k : ℝ) := by
  rw [newtonCotesNodePoly_eval, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨k, hk, hsub⟩
    exact ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), sub_eq_zero.mp hsub⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), sub_self _⟩

/-- Polynomial factorization `newtonCotesNodePoly Q = (X - k) * newtonCotesPoly Q k` for `k ≤ Q`. -/
theorem newtonCotesNodePoly_eq_sub_mul_newtonCotesPoly_poly {Q k : ℕ} (hk : k ≤ Q) :
    newtonCotesNodePoly Q =
      (Polynomial.X - Polynomial.C (k : ℝ)) * newtonCotesPoly Q k := by
  rw [newtonCotesNodePoly_def, newtonCotesPoly_def,
    ← Finset.mul_prod_erase (Finset.range (Q + 1))
      (fun i ↦ Polynomial.X - Polynomial.C (i : ℝ))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))]

/-- Pointwise factorization
`(newtonCotesNodePoly Q).eval t = (t - j) * (newtonCotesPoly Q j).eval t` for `j ≤ Q`. -/
theorem newtonCotesNodePoly_eq_sub_mul_newtonCotesPoly {Q j : ℕ} (hj : j ≤ Q) (t : ℝ) :
    (newtonCotesNodePoly Q).eval t = (t - (j : ℝ)) * (newtonCotesPoly Q j).eval t := by
  simpa [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using
    congrArg (fun p : ℝ[X] ↦ p.eval t) (newtonCotesNodePoly_eq_sub_mul_newtonCotesPoly_poly hj)

/-- Reflection identity `(newtonCotesNodePoly Q).eval (Q - t) =
(-1) ^ (Q + 1) * (newtonCotesNodePoly Q).eval t`. -/
theorem newtonCotesNodePoly_eval_sub (Q : ℕ) (t : ℝ) :
    (newtonCotesNodePoly Q).eval ((Q : ℝ) - t) =
      (-1 : ℝ) ^ (Q + 1) * (newtonCotesNodePoly Q).eval t := by
  rw [newtonCotesNodePoly_eval, newtonCotesNodePoly_eval]
  have hbij : ∏ i ∈ Finset.range (Q + 1), ((Q : ℝ) - t - (i : ℝ)) =
      ∏ k ∈ Finset.range (Q + 1), (-(t - (k : ℝ))) := by
    refine Finset.prod_bij (fun i _ ↦ Q - i) ?_ ?_ ?_ ?_
    · intro i hi
      have hiQ : i ≤ Q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact Finset.mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ h
      have hi₁Q : i₁ ≤ Q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₁)
      have hi₂Q : i₂ ≤ Q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₂)
      omega
    · intro k hk
      have hkQ : k ≤ Q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact ⟨Q - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi
      have hiQ : i ≤ Q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Nat.cast_sub hiQ]
      ring
  rw [hbij, Finset.prod_neg, Finset.card_range]

/-- Explicit expansion of `(newtonCotesNodePoly 2).eval y`. -/
theorem newtonCotesNodePoly_two_eval (y : ℝ) :
    (newtonCotesNodePoly 2).eval y = y * (y - 1) * (y - 2) := by
  rw [newtonCotesNodePoly_eval, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num

/-- Steffensen's error kernel `G_Q(y) = ∫_{0}^{y} ∏_{i=0}^{Q} (t - i) dt` for closed
Newton–Cotes quadrature of order `Q`. -/
noncomputable def newtonCotesErrorKernel (Q : ℕ) (y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..y, (newtonCotesNodePoly Q).eval t

/-- Definitional unfolding of `Quadrature.newtonCotesErrorKernel`. -/
theorem newtonCotesErrorKernel_def (Q : ℕ) :
    newtonCotesErrorKernel Q = fun y ↦ ∫ t in (0 : ℝ)..y, (newtonCotesNodePoly Q).eval t := by
  rfl

/-- Pointwise evaluation formula for `Quadrature.newtonCotesErrorKernel`. -/
@[grind =]
theorem newtonCotesErrorKernel_apply (Q : ℕ) (y : ℝ) :
    newtonCotesErrorKernel Q y = ∫ t in (0 : ℝ)..y, (newtonCotesNodePoly Q).eval t := by
  rfl

/-- `newtonCotesErrorKernel Q 0 = 0`. -/
@[simp]
theorem newtonCotesErrorKernel_zero (Q : ℕ) : newtonCotesErrorKernel Q 0 = 0 := by
  simp [newtonCotesErrorKernel_apply]

private lemma poly_eval_cont (p : ℝ[X]) : Continuous (fun t : ℝ ↦ p.eval t) := by
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
    (p.contDiff_aeval (𝕜 := ℝ) 0).continuous

/-- Derivative of `newtonCotesErrorKernel Q` everywhere on `ℝ`. -/
theorem hasDerivAt_newtonCotesErrorKernel (Q : ℕ) (y : ℝ) :
    HasDerivAt (newtonCotesErrorKernel Q) ((newtonCotesNodePoly Q).eval y) y := by
  have hc : Continuous (fun t : ℝ ↦ (newtonCotesNodePoly Q).eval t) := poly_eval_cont _
  rw [newtonCotesErrorKernel_def]
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 y)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

/-- `newtonCotesErrorKernel Q` is continuous on `ℝ`. -/
theorem continuous_newtonCotesErrorKernel (Q : ℕ) : Continuous (newtonCotesErrorKernel Q) :=
  continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_newtonCotesErrorKernel Q y).continuousAt

/-- Reflection symmetry of `newtonCotesErrorKernel Q` for even `Q`: `G_Q(Q - y) = G_Q(y)`. -/
theorem newtonCotesErrorKernel_symm {Q : ℕ} (hQ : Even Q) (y : ℝ) :
    newtonCotesErrorKernel Q ((Q : ℝ) - y) = newtonCotesErrorKernel Q y := by
  have hodd : (-1 : ℝ) ^ (Q + 1) = -1 := by
    rcases hQ with ⟨m, rfl⟩
    rw [show m + m + 1 = 2 * m + 1 by omega, pow_add, pow_mul]
    norm_num
  let H : ℝ → ℝ := fun t ↦ newtonCotesErrorKernel Q ((Q : ℝ) - t) - newtonCotesErrorKernel Q t
  have hderiv : ∀ t : ℝ, HasDerivAt H 0 t := fun t ↦ by
    have hl : HasDerivAt (fun s : ℝ ↦ newtonCotesErrorKernel Q ((Q : ℝ) - s))
        (-((newtonCotesNodePoly Q).eval ((Q : ℝ) - t))) t := by
      have hc := (hasDerivAt_newtonCotesErrorKernel Q ((Q : ℝ) - t)).comp t
        ((hasDerivAt_id' t).const_sub (Q : ℝ))
      exact hc.congr_deriv (by ring)
    have hcomb := hl.sub (hasDerivAt_newtonCotesErrorKernel Q t)
    refine hcomb.congr_deriv ?_
    rw [newtonCotesNodePoly_eval_sub, hodd]
    ring
  have hconst : H y = H ((Q : ℝ) / 2) :=
    is_const_of_deriv_eq_zero (fun t ↦ (hderiv t).differentiableAt) (fun t ↦ (hderiv t).deriv)
      y ((Q : ℝ) / 2)
  have hmid : H ((Q : ℝ) / 2) = 0 := by
    simp only [H, show (Q : ℝ) - (Q : ℝ) / 2 = (Q : ℝ) / 2 by ring, sub_self]
  exact sub_eq_zero.mp (hconst.trans hmid)

/-- For even `Q`, `newtonCotesErrorKernel Q Q = 0`. -/
theorem newtonCotesErrorKernel_end {Q : ℕ} (hQ : Even Q) : newtonCotesErrorKernel Q Q = 0 := by
  have h := newtonCotesErrorKernel_symm hQ 0
  rwa [sub_zero, newtonCotesErrorKernel_zero] at h

/-- Explicit closed form of the error kernel for `Q = 2`:
`newtonCotesErrorKernel 2 y = (1 / 4) * y ^ 2 * (y - 2) ^ 2`. -/
theorem newtonCotesErrorKernel_two_eq (y : ℝ) :
    newtonCotesErrorKernel 2 y = (1 / 4 : ℝ) * y ^ 2 * (y - 2) ^ 2 := by
  let F : ℝ → ℝ := fun t ↦ (1 / 4 : ℝ) * t ^ 2 * (t - 2) ^ 2
  have hderiv : ∀ t : ℝ, HasDerivAt F ((newtonCotesNodePoly 2).eval t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) * s ^ 2) ((1 / 2 : ℝ) * t) t := by
      convert ((hasDerivAt_pow 2 t).const_mul (1 / 4 : ℝ)) using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ ↦ (s - 2) ^ 2) (2 * (t - 2)) t := by
      convert ((hasDerivAt_id' t).sub_const 2).pow 2 using 1
      ring
    convert h1.mul h2 using 1
    rw [newtonCotesNodePoly_two_eval]
    ring
  rw [newtonCotesErrorKernel_apply,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      ((poly_eval_cont _).intervalIntegrable 0 y)]
  simp [F]

/-- Exact integral of the `Q = 2` error kernel on `[0, 2]`: `4 / 15`. -/
theorem integral_newtonCotesErrorKernel_two :
    ∫ y in (0 : ℝ)..2, newtonCotesErrorKernel 2 y = 4 / 15 := by
  simp_rw [newtonCotesErrorKernel_two_eq]
  let G : ℝ → ℝ := fun y ↦ y ^ 5 / 20 - y ^ 4 / 4 + y ^ 3 / 3
  have hderiv : ∀ y : ℝ, HasDerivAt G ((1 / 4 : ℝ) * y ^ 2 * (y - 2) ^ 2) y := fun y ↦ by
    convert (((hasDerivAt_pow 5 y).div_const 20).sub ((hasDerivAt_pow 4 y).div_const 4)).add
      ((hasDerivAt_pow 3 y).div_const 3) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hderiv y)
    ((by fun_prop : Continuous fun y : ℝ ↦ _).intervalIntegrable 0 2)]
  norm_num [G]

/-! ### 2. Strict Positivity of `newtonCotesErrorKernel` for Even `Q ≥ 2` -/

private lemma prod_Ico_neg_sign {a b : ℕ} {t : ℝ}
    (ht : ∀ i ∈ Finset.Ico a b, t < (i : ℝ)) :
    ∏ i ∈ Finset.Ico a b, (t - (i : ℝ)) =
      (-1 : ℝ) ^ (b - a) * ∏ i ∈ Finset.Ico a b, ((i : ℝ) - t) ∧
      0 < ∏ i ∈ Finset.Ico a b, ((i : ℝ) - t) := by
  have hneg : ∏ i ∈ Finset.Ico a b, (t - (i : ℝ)) =
      ∏ i ∈ Finset.Ico a b, (-((i : ℝ) - t)) :=
    Finset.prod_congr rfl fun i _ ↦ by ring
  rw [hneg, Finset.prod_neg, Nat.card_Ico]
  exact ⟨rfl, Finset.prod_pos fun i hi ↦ sub_pos.mpr (ht i hi)⟩

private lemma nodePoly_pos_on_even_strip {m k : ℕ} (hk : 2 * k < 2 * m) {t : ℝ}
    (ht0 : (2 * k : ℝ) < t) (ht1 : t < (2 * k + 1 : ℝ)) :
    0 < (newtonCotesNodePoly (2 * m)).eval t := by
  rw [newtonCotesNodePoly_eval]
  have hsplit : Finset.range (2 * m + 1) =
      Finset.range (2 * k + 1) ∪ Finset.Ico (2 * k + 1) (2 * m + 1) := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  rw [hsplit, Finset.prod_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
  have hL : 0 < ∏ i ∈ Finset.range (2 * k + 1), (t - (i : ℝ)) := by
    refine Finset.prod_pos fun i hi ↦ ?_
    have hi_le : i ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hi_r : (i : ℝ) ≤ (2 * k : ℝ) := by exact_mod_cast hi_le
    linarith
  have hR := prod_Ico_neg_sign (a := 2 * k + 1) (b := 2 * m + 1) (t := t) fun i hi ↦ by
    have hi_ge : 2 * k + 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have hi_r : (2 * k + 1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi_ge
    linarith
  have hev : (-1 : ℝ) ^ (2 * m + 1 - (2 * k + 1)) = 1 := by
    rw [show 2 * m + 1 - (2 * k + 1) = 2 * (m - k) by omega, pow_mul]
    norm_num
  rw [hR.1, hev, one_mul]
  exact mul_pos hL hR.2

private lemma nodePoly_neg_on_odd_strip {m k : ℕ} (hk : 2 * k + 2 ≤ 2 * m) {t : ℝ}
    (ht0 : (2 * k + 1 : ℝ) < t) (ht1 : t < (2 * k + 2 : ℝ)) :
    (newtonCotesNodePoly (2 * m)).eval t < 0 := by
  rw [newtonCotesNodePoly_eval]
  have hsplit : Finset.range (2 * m + 1) =
      Finset.range (2 * k + 2) ∪ Finset.Ico (2 * k + 2) (2 * m + 1) := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  rw [hsplit, Finset.prod_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
  have hL : 0 < ∏ i ∈ Finset.range (2 * k + 2), (t - (i : ℝ)) := by
    refine Finset.prod_pos fun i hi ↦ ?_
    have hi_le : i ≤ 2 * k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hi_r : (i : ℝ) ≤ (2 * k + 1 : ℝ) := by exact_mod_cast hi_le
    linarith
  have hR := prod_Ico_neg_sign (a := 2 * k + 2) (b := 2 * m + 1) (t := t) fun i hi ↦ by
    have hi_ge : 2 * k + 2 ≤ i := (Finset.mem_Ico.mp hi).1
    have hi_r : (2 * k + 2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi_ge
    linarith
  have hodd : (-1 : ℝ) ^ (2 * m + 1 - (2 * k + 2)) = -1 := by
    rw [show 2 * m + 1 - (2 * k + 2) = 2 * (m - k - 1) + 1 by omega, pow_add, pow_mul]
    norm_num
  rw [hR.1, hodd, neg_one_mul]
  nlinarith [hL, hR.2]

private lemma nodePoly_add_one_eq (Q : ℕ) (t : ℝ) :
    (newtonCotesNodePoly Q).eval t + (newtonCotesNodePoly Q).eval (t + 1) =
      (2 * t + 1 - (Q : ℝ)) * ∏ r ∈ Finset.range Q, (t - (r : ℝ)) := by
  have h1 : (newtonCotesNodePoly Q).eval t =
      (∏ r ∈ Finset.range Q, (t - (r : ℝ))) * (t - (Q : ℝ)) := by
    rw [newtonCotesNodePoly_eval, Finset.prod_range_succ]
  have h2 : (newtonCotesNodePoly Q).eval (t + 1) =
      (t + 1) * ∏ r ∈ Finset.range Q, (t - (r : ℝ)) := by
    rw [newtonCotesNodePoly_eval, Finset.prod_range_succ']
    simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
    have hterm : ∏ k ∈ Finset.range Q, (t + 1 - ((k : ℝ) + 1)) =
        ∏ r ∈ Finset.range Q, (t - (r : ℝ)) :=
      Finset.prod_congr rfl fun r _ ↦ by ring
    rw [hterm, mul_comm]
  rw [h1, h2]
  ring

private lemma nodePoly_pair_pos {m k : ℕ} (hk : 2 * k + 2 ≤ m) {t : ℝ}
    (ht0 : (2 * k : ℝ) < t) (ht1 : t < (2 * k + 1 : ℝ)) :
    0 < (newtonCotesNodePoly (2 * m)).eval t + (newtonCotesNodePoly (2 * m)).eval (t + 1) := by
  rw [nodePoly_add_one_eq]
  have hsplit : Finset.range (2 * m) =
      Finset.range (2 * k + 1) ∪ Finset.Ico (2 * k + 1) (2 * m) := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  rw [hsplit, Finset.prod_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
  have hL : 0 < ∏ i ∈ Finset.range (2 * k + 1), (t - (i : ℝ)) := by
    refine Finset.prod_pos fun i hi ↦ ?_
    have hi_le : i ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hi_r : (i : ℝ) ≤ (2 * k : ℝ) := by exact_mod_cast hi_le
    linarith
  have hR := prod_Ico_neg_sign (a := 2 * k + 1) (b := 2 * m) (t := t) fun i hi ↦ by
    have hi_ge : 2 * k + 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have hi_r : (2 * k + 1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi_ge
    linarith
  have hodd : (-1 : ℝ) ^ (2 * m - (2 * k + 1)) = -1 := by
    rw [show 2 * m - (2 * k + 1) = 2 * (m - k - 1) + 1 by omega, pow_add, pow_mul]
    norm_num
  have hlin : 2 * t + 1 - ((2 * m : ℕ) : ℝ) < 0 := by
    have hkr : (2 * k + 2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk
    push_cast
    linarith
  rw [hR.1, hodd, neg_one_mul]
  exact mul_pos_of_neg_of_neg hlin (by nlinarith [hL, hR.2])

private lemma integral_nodePoly_pos_of_lt {m k : ℕ} (hk : 2 * k < m) {a b : ℝ}
    (ha : (2 * k : ℝ) ≤ a) (hb : b ≤ (2 * k + 1 : ℝ)) (hab : a < b) :
    0 < ∫ t in a..b, (newtonCotesNodePoly (2 * m)).eval t := by
  have hc : Continuous (fun t : ℝ ↦ (newtonCotesNodePoly (2 * m)).eval t) := poly_eval_cont _
  refine intervalIntegral.integral_pos hab hc.continuousOn (fun t ht ↦ ?_)
    ⟨(a + b) / 2, ⟨by linarith, by linarith⟩,
      nodePoly_pos_on_even_strip (m := m) (k := k) (by omega) (by linarith) (by linarith)⟩
  rcases eq_or_lt_of_le ht.2 with htb | htb
  · rw [htb]
    rcases eq_or_lt_of_le hb with h2k1 | h2k1
    · rw [h2k1]
      have heq : (2 * k : ℝ) + 1 = ((2 * k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [heq]
      exact (newtonCotesNodePoly_eval_node (Q := 2 * m) (i := 2 * k + 1) (by omega)).ge
    · exact (nodePoly_pos_on_even_strip (m := m) (k := k) (by omega)
        (by linarith [ht.1]) (by linarith)).le
  · exact (nodePoly_pos_on_even_strip (m := m) (k := k) (by omega)
      (by linarith [ht.1]) (by linarith)).le

private lemma kernel_strip_pair_pos {m k : ℕ} (hk : 2 * k + 2 ≤ m)
    (hbase : 0 ≤ newtonCotesErrorKernel (2 * m) (2 * k)) :
    ∀ y : ℝ, (2 * k : ℝ) < y → y ≤ (2 * k + 2 : ℝ) →
      0 < newtonCotesErrorKernel (2 * m) y := by
  have hc : Continuous (fun t : ℝ ↦ (newtonCotesNodePoly (2 * m)).eval t) := poly_eval_cont _
  have hstep : ∀ u : ℝ, newtonCotesErrorKernel (2 * m) u =
      newtonCotesErrorKernel (2 * m) (2 * k) +
        ∫ t in (2 * k : ℝ)..u, (newtonCotesNodePoly (2 * m)).eval t := fun u ↦ by
    rw [newtonCotesErrorKernel_apply, newtonCotesErrorKernel_apply,
      intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 (2 * k)) (hc.intervalIntegrable (2 * k) u)]
  have hpair_pos : 0 < ∫ t in (2 * k : ℝ)..(2 * k + 2),
      (newtonCotesNodePoly (2 * m)).eval t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (2 * k) (2 * k + 1))
      (hc.intervalIntegrable (2 * k + 1) (2 * k + 2))]
    have hc1 : Continuous (fun t : ℝ ↦ (newtonCotesNodePoly (2 * m)).eval (t + 1)) :=
      hc.comp (continuous_id.add continuous_const)
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun t ↦ (newtonCotesNodePoly (2 * m)).eval t) (a := (2 * k : ℝ)) (b := 2 * k + 1) 1
    simp only [show (2 * k : ℝ) + 1 + 1 = 2 * k + 2 by ring] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_add (hc.intervalIntegrable _ _)
      (hc1.intervalIntegrable _ _)]
    refine intervalIntegral.integral_pos (by linarith) (hc.add hc1).continuousOn
      (fun t ht ↦ ?_) ⟨(2 * k : ℝ) + 1 / 2, ⟨by linarith, by linarith⟩,
        nodePoly_pair_pos hk (by linarith) (by linarith)⟩
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · rw [show (2 * k : ℝ) + 1 = ((2 * k + 1 : ℕ) : ℝ) by push_cast; ring,
        show ((2 * k + 1 : ℕ) : ℝ) + 1 = ((2 * k + 2 : ℕ) : ℝ) by push_cast; ring,
        newtonCotesNodePoly_eval_node (Q := 2 * m) (i := 2 * k + 1) (by omega),
        newtonCotesNodePoly_eval_node (Q := 2 * m) (i := 2 * k + 2) (by omega), add_zero]
    · exact (nodePoly_pair_pos hk ht.1 ht1).le
  intro y hy0 hy2
  rw [hstep y]
  rcases le_or_gt y (2 * k + 1 : ℝ) with hy1 | hy1
  · linarith [integral_nodePoly_pos_of_lt (m := m) (k := k) (by omega) le_rfl hy1 hy0]
  · have hsub : ∫ t in (2 * k : ℝ)..(2 * k + 2), (newtonCotesNodePoly (2 * m)).eval t =
        (∫ t in (2 * k : ℝ)..y, (newtonCotesNodePoly (2 * m)).eval t) +
          ∫ t in y..(2 * k + 2), (newtonCotesNodePoly (2 * m)).eval t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (2 * k) y) (hc.intervalIntegrable y (2 * k + 2))).symm
    have htail : ∫ t in y..(2 * k + 2), (newtonCotesNodePoly (2 * m)).eval t ≤ 0 := by
      have hneg_pos : 0 ≤ ∫ t in y..(2 * k + 2), -((newtonCotesNodePoly (2 * m)).eval t) := by
        refine intervalIntegral.integral_nonneg hy2 fun t ht ↦ neg_nonneg.mpr ?_
        rcases eq_or_lt_of_le ht.1 with hty | hty
        · rw [← hty]
          rcases eq_or_lt_of_le hy2 with hy_eq2 | hy_lt2
          · rw [hy_eq2]
            have heq2 : (2 * k : ℝ) + 2 = ((2 * k + 2 : ℕ) : ℝ) := by push_cast; ring
            rw [heq2]
            exact (newtonCotesNodePoly_eval_node (Q := 2 * m) (i := 2 * k + 2) (by omega)).le
          · exact (nodePoly_neg_on_odd_strip (m := m) (k := k) (by omega) hy1 hy_lt2).le
        · rcases eq_or_lt_of_le ht.2 with ht2 | ht2
          · rw [ht2]
            have heq2 : (2 * k : ℝ) + 2 = ((2 * k + 2 : ℕ) : ℝ) := by push_cast; ring
            rw [heq2]
            exact (newtonCotesNodePoly_eval_node (Q := 2 * m) (i := 2 * k + 2) (by omega)).le
          · exact (nodePoly_neg_on_odd_strip (m := m) (k := k) (by omega) (by linarith) ht2).le
      rw [intervalIntegral.integral_neg] at hneg_pos
      linarith
    linarith

private lemma kernel_pos_half_aux {m : ℕ} (hm : 1 ≤ m) :
    ∀ k : ℕ, 2 * k ≤ m →
      0 ≤ newtonCotesErrorKernel (2 * m) (2 * k) ∧
        ∀ y : ℝ, (0 : ℝ) < y → y ≤ (min (2 * k : ℝ) m) → 0 < newtonCotesErrorKernel (2 * m) y
  | 0, _ => ⟨by simp, fun y hy0 hy1 ↦ by
      simp only [Nat.cast_zero, mul_zero] at hy1
      exfalso
      linarith [min_le_left (0 : ℝ) m]⟩
  | k + 1, hk => by
    obtain ⟨hbase, hprev⟩ := kernel_pos_half_aux hm k (by omega)
    have hstrip := kernel_strip_pair_pos (m := m) (k := k) (by omega) hbase
    have heq2 : (2 * (k + 1 : ℕ) : ℝ) = (2 * k : ℝ) + 2 := by push_cast; ring
    have htop : 0 < newtonCotesErrorKernel (2 * m) (2 * (k + 1 : ℕ)) := by
      rw [heq2]
      exact hstrip ((2 * k : ℝ) + 2) (by linarith) le_rfl
    refine ⟨htop.le, fun y hy0 hym ↦ ?_⟩
    have hy_le : y ≤ (2 * k : ℝ) + 2 := (hym.trans (min_le_left _ _)).trans_eq heq2
    rcases le_or_gt y (2 * k : ℝ) with hyk | hyk
    · have hk_m : (2 * k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 * k ≤ m)
      exact hprev y hy0 (le_min hyk (hyk.trans hk_m))
    · exact hstrip y hyk hy_le

/-- **Positivity of Steffensen's error kernel**: for every even `Q ≥ 2` and `y ∈ (0, Q)`,
`0 < newtonCotesErrorKernel Q y`. -/
theorem newtonCotesErrorKernel_pos {Q : ℕ} (hQ : Even Q) (hQ2 : 2 ≤ Q)
    {y : ℝ} (hy0 : 0 < y) (hyQ : y < Q) : 0 < newtonCotesErrorKernel Q y := by
  rcases hQ with ⟨m, rfl⟩
  have hm : 1 ≤ m := by omega
  have hQeq : (m + m : ℕ) = 2 * m := by omega
  rw [hQeq] at hyQ ⊢
  suffices hhalf : ∀ z : ℝ, 0 < z → z ≤ (m : ℝ) → 0 < newtonCotesErrorKernel (2 * m) z by
    rcases le_or_gt y (m : ℝ) with hym | hym
    · exact hhalf y hy0 hym
    · have hsymm := newtonCotesErrorKernel_symm (Q := 2 * m) ⟨m, by omega⟩ ((2 * m : ℕ) - y)
      rw [sub_sub_cancel] at hsymm
      rw [hsymm]
      refine hhalf ((2 * m : ℕ) - y) (by linarith) ?_
      push_cast
      linarith
  intro z hz0 hzm
  let k : ℕ := m / 2
  have hk2 : 2 * k ≤ m := Nat.mul_div_le m 2
  obtain ⟨hbase, hprev⟩ := kernel_pos_half_aux hm k hk2
  rcases le_or_gt z (2 * k : ℝ) with hzk | hzk
  · exact hprev z hz0 (le_min hzk (by norm_cast))
  · rcases Nat.lt_or_eq_of_le hk2 with _ | heq
    · have hm_eq : m = 2 * k + 1 := by omega
      have hstrip := integral_nodePoly_pos_of_lt (m := m) (k := k) (by omega)
        (a := 2 * k) (b := z) le_rfl (by rw [hm_eq] at hzm; push_cast at hzm; linarith) hzk
      have hc : Continuous (fun t : ℝ ↦ (newtonCotesNodePoly (2 * m)).eval t) := poly_eval_cont _
      rw [newtonCotesErrorKernel_apply,
        ← intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable 0 (2 * k)) (hc.intervalIntegrable (2 * k) z)]
      rw [newtonCotesErrorKernel_apply] at hbase
      linarith
    · exfalso
      have hmr : (m : ℝ) = (2 * k : ℝ) := by exact_mod_cast heq.symm
      linarith

/-- For every even `Q ≥ 2`, `0 < ∫ y in 0..Q, newtonCotesErrorKernel Q y`. -/
theorem integral_newtonCotesErrorKernel_pos {Q : ℕ} (hQ : Even Q) (hQ2 : 2 ≤ Q) :
    0 < ∫ y in (0 : ℝ)..Q, newtonCotesErrorKernel Q y := by
  have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  refine intervalIntegral.integral_pos hQr (continuous_newtonCotesErrorKernel Q).continuousOn
    (fun y hy ↦ ?_) ⟨(Q : ℝ) / 2, ⟨by linarith, by linarith⟩,
      newtonCotesErrorKernel_pos hQ hQ2 (by linarith) (by linarith)⟩
  rcases eq_or_lt_of_le hy.2 with rfl | hyQ
  · rw [newtonCotesErrorKernel_end hQ]
  · exact (newtonCotesErrorKernel_pos hQ hQ2 hy.1 hyQ).le

end Quadrature

end
