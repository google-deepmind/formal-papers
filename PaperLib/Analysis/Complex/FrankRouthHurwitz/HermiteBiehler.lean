/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Complex.FrankRouthHurwitz.Basic
public import PaperLib.Analysis.Interlacing.Wagner
import Mathlib.Topology.Algebra.Order.Polynomial

/-!
# Rotated Complex Hermite–Biehler Theorem

Rotated decomposition `P(i X) = rotRealPart P - i rotImagPartNeg P` of a complex polynomial
`P : ℂ[X]` into real polynomials, algebraic recovery and real-polynomial parity identities,
upper-half-plane ratio bounds, Wronskian positivity, and the complex Hermite–Biehler theorem.

## Main declarations

* `Polynomial.rotRealPart`, `Polynomial.rotImagPartNeg`: real and negated imaginary parts of
  `P(i X)`, with coefficient, algebraic, evaluation, recovery, and real-parity APIs.
* `Polynomial.comp_I_mul_X_eq_rot`, `Polynomial.eq_comp_neg_I_mul_X_of_rot`,
  `Polynomial.eq_rot_of_comp_I_mul_X`: exact decomposition and uniqueness identities for
  `P(i X) = F(X) - i G(X)`.
* `Polynomial.IsComplexHurwitzStable.im_div_rot_neg`,
  `Polynomial.IsComplexHurwitzStable.splits_rotRealPart`,
  `Polynomial.IsComplexHurwitzStable.splits_rotImagPartNeg`,
  `Polynomial.IsComplexHurwitzStable.isCoprime_rotRealPart_rotImagPartNeg`,
  `Polynomial.IsComplexHurwitzStable.wronskian_rot_eval_pos`: forward Hermite–Biehler
  consequences.
* `Polynomial.isComplexHurwitzStable_of_splits_im_div_nonpos`,
  `Polynomial.isComplexHurwitzStable_of_splits_wronskian_rot_pos`,
  `Polynomial.isComplexHurwitzStable_iff_wronskian_rot_pos`,
  `Polynomial.isComplexHurwitzStable_iff_hermiteBiehler`: general-degree and Wronskian forms of
  the complex Hermite–Biehler theorem.

## References

* Anthony Hastir, Riccardo Muolo, *A generalized Routh-Hurwitz criterion for the stability
  analysis of polynomials with complex coefficients: application to the PI-control of vibrating
  structures*, arXiv:2307.02823 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Polynomial

section RotatedDecomposition

/-- Real part `F ∈ ℝ[X]` of the rotated polynomial `P(i X) = F(X) - i G(X)`. -/
noncomputable def rotRealPart (P : ℂ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (P.natDegree + 1), C ((P.coeff k * Complex.I ^ k).re) * X ^ k

/-- Negated imaginary part `G ∈ ℝ[X]` of the rotated polynomial `P(i X) = F(X) - i G(X)`. -/
noncomputable def rotImagPartNeg (P : ℂ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (P.natDegree + 1), C (-(P.coeff k * Complex.I ^ k).im) * X ^ k

/-- Definitional unfolding of `Polynomial.rotRealPart`. -/
theorem rotRealPart_def (P : ℂ[X]) :
    rotRealPart P =
      ∑ k ∈ Finset.range (P.natDegree + 1), C ((P.coeff k * Complex.I ^ k).re) * X ^ k := rfl

/-- Definitional unfolding of `Polynomial.rotImagPartNeg`. -/
theorem rotImagPartNeg_def (P : ℂ[X]) :
    rotImagPartNeg P =
      ∑ k ∈ Finset.range (P.natDegree + 1), C (-(P.coeff k * Complex.I ^ k).im) * X ^ k := rfl

private lemma finset_sum_C_mul_X_pow_coeff (n : ℕ) (c : ℕ → ℝ) (k : ℕ) :
    (∑ j ∈ Finset.range (n + 1), C (c j) * X ^ j).coeff k = if k ≤ n then c k else 0 := by
  rw [finsetSum_coeff]; simp only [coeff_C_mul_X_pow]; split_ifs with hk
  · rw [Finset.sum_eq_single k (fun j _ hj ↦ ite_eq_right hj.symm)
      (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot), ite_eq_left rfl]
  · exact Finset.sum_eq_zero fun j hj ↦ ite_eq_right (by have := Finset.mem_range.mp hj; omega)

@[simp, grind =] theorem coeff_rotRealPart (P : ℂ[X]) (k : ℕ) :
    (rotRealPart P).coeff k = (P.coeff k * Complex.I ^ k).re := by
  rw [rotRealPart_def, finset_sum_C_mul_X_pow_coeff]; split_ifs with hk
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hk), zero_mul, Complex.zero_re]

@[simp, grind =] theorem coeff_rotImagPartNeg (P : ℂ[X]) (k : ℕ) :
    (rotImagPartNeg P).coeff k = -(P.coeff k * Complex.I ^ k).im := by
  rw [rotImagPartNeg_def, finset_sum_C_mul_X_pow_coeff]; split_ifs with hk
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hk), zero_mul, Complex.zero_im, neg_zero]

/-- Degree bound `(rotRealPart P).natDegree ≤ P.natDegree`. -/
theorem natDegree_rotRealPart_le (P : ℂ[X]) : (rotRealPart P).natDegree ≤ P.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_rotRealPart, coeff_eq_zero_of_natDegree_lt hk, zero_mul, Complex.zero_re]

/-- Degree bound `(rotImagPartNeg P).natDegree ≤ P.natDegree`. -/
theorem natDegree_rotImagPartNeg_le (P : ℂ[X]) : (rotImagPartNeg P).natDegree ≤ P.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_rotImagPartNeg, coeff_eq_zero_of_natDegree_lt hk, zero_mul, Complex.zero_im, neg_zero]

@[simp] theorem rotRealPart_zero : rotRealPart 0 = 0 := by ext k; simp

@[simp] theorem rotImagPartNeg_zero : rotImagPartNeg 0 = 0 := by ext k; simp

@[simp] theorem rotRealPart_add (P Q : ℂ[X]) :
    rotRealPart (P + Q) = rotRealPart P + rotRealPart Q := by ext k; simp [add_mul]

@[simp] theorem rotImagPartNeg_add (P Q : ℂ[X]) :
    rotImagPartNeg (P + Q) = rotImagPartNeg P + rotImagPartNeg Q := by ext k; simp [add_mul]; ring

@[simp] theorem rotRealPart_neg (P : ℂ[X]) : rotRealPart (-P) = -rotRealPart P := by ext k; simp

@[simp] theorem rotImagPartNeg_neg (P : ℂ[X]) :
    rotImagPartNeg (-P) = -rotImagPartNeg P := by ext k; simp

@[simp] theorem rotRealPart_sub (P Q : ℂ[X]) :
    rotRealPart (P - Q) = rotRealPart P - rotRealPart Q := by
  rw [sub_eq_add_neg, rotRealPart_add, rotRealPart_neg, sub_eq_add_neg]

@[simp] theorem rotImagPartNeg_sub (P Q : ℂ[X]) :
    rotImagPartNeg (P - Q) = rotImagPartNeg P - rotImagPartNeg Q := by
  rw [sub_eq_add_neg, rotImagPartNeg_add, rotImagPartNeg_neg, sub_eq_add_neg]

/-- Real scalar multiplication commutes with `Polynomial.rotRealPart`. -/
theorem rotRealPart_smul_real (c : ℝ) (P : ℂ[X]) :
    rotRealPart (C (c : ℂ) * P) = C c * rotRealPart P := by ext k; simp [mul_assoc]

/-- Real scalar multiplication commutes with `Polynomial.rotImagPartNeg`. -/
theorem rotImagPartNeg_smul_real (c : ℝ) (P : ℂ[X]) :
    rotImagPartNeg (C (c : ℂ) * P) = C c * rotImagPartNeg P := by ext k; simp [mul_assoc]; ring

/-- Complex polynomial identity `P(i X) = F(X) - i G(X)`. -/
theorem comp_I_mul_X_eq_rot (P : ℂ[X]) :
    P.comp (C Complex.I * X) =
      (rotRealPart P).map (algebraMap ℝ ℂ) -
        C Complex.I * (rotImagPartNeg P).map (algebraMap ℝ ℂ) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [add_comp, hP, hQ, rotRealPart_add, rotImagPartNeg_add, Polynomial.map_add, mul_add]
    ring
  | monomial k c =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp, mul_pow, ← C_pow, ← mul_assoc,
      ← C_mul]; ext j
    simp only [coeff_sub, coeff_C_mul, coeff_X_pow, coeff_map, coeff_rotRealPart,
      coeff_rotImagPartNeg, Complex.coe_algebraMap]
    split_ifs with hjk
    · subst hjk; apply Complex.ext <;> simp
    · simp

private lemma aeval_ofReal_eq (q : ℝ[X]) (x : ℝ) : aeval (x : ℂ) q = ((q.eval x : ℝ) : ℂ) := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr => simp [hp, hr]
  | monomial k a => simp

@[simp] theorem eval_rotRealPart_ofReal (P : ℂ[X]) (x : ℝ) :
    (rotRealPart P).eval x = (P.eval (Complex.I * (x : ℂ))).re := by
  have h := congrArg (fun Q : ℂ[X] ↦ Q.eval (x : ℂ)) (comp_I_mul_X_eq_rot P)
  simp only [eval_comp, eval_sub, eval_mul, eval_C, eval_X, ← eval₂_eq_eval_map, ← aeval_def,
    aeval_ofReal_eq] at h; simpa using (congrArg Complex.re h).symm

@[simp] theorem eval_rotImagPartNeg_ofReal (P : ℂ[X]) (x : ℝ) :
    (rotImagPartNeg P).eval x = -(P.eval (Complex.I * (x : ℂ))).im := by
  have h := congrArg (fun Q : ℂ[X] ↦ Q.eval (x : ℂ)) (comp_I_mul_X_eq_rot P)
  simp only [eval_comp, eval_sub, eval_mul, eval_C, eval_X, ← eval₂_eq_eval_map, ← aeval_def,
    aeval_ofReal_eq] at h; have him := congrArg Complex.im h; simp at him; linarith

/-- Recovering `P` from `rotRealPart P` and `rotImagPartNeg P` via `X ↦ -i X`. -/
theorem eq_comp_neg_I_mul_X_of_rot (P : ℂ[X]) :
    P = ((rotRealPart P).map (algebraMap ℝ ℂ) -
      C Complex.I * (rotImagPartNeg P).map (algebraMap ℝ ℂ)).comp (-C Complex.I * X) := by
  rw [← comp_I_mul_X_eq_rot P, comp_assoc]
  have hid : (C Complex.I * X : ℂ[X]).comp (-C Complex.I * X) = X := by
    rw [mul_comp, C_comp, X_comp]
    calc C Complex.I * (-C Complex.I * X) = -(C Complex.I * C Complex.I) * X := by ring
      _ = X := by rw [← C_mul, Complex.I_mul_I, map_neg, map_one]; ring
  rw [hid, comp_X]

/-- Uniqueness of the rotated Hermite–Biehler decomposition `P(i X) = F(X) - i G(X)`. -/
theorem eq_rot_of_comp_I_mul_X {P : ℂ[X]} {F G : ℝ[X]}
    (h : P.comp (C Complex.I * X) =
      F.map (algebraMap ℝ ℂ) - C Complex.I * G.map (algebraMap ℝ ℂ)) :
    F = rotRealPart P ∧ G = rotImagPartNeg P := by
  have h' := h.symm.trans (comp_I_mul_X_eq_rot P)
  exact ⟨by ext k; simpa using congrArg (fun Q : ℂ[X] ↦ (Q.coeff k).re) h',
    by ext k; simpa using congrArg (fun Q : ℂ[X] ↦ -(Q.coeff k).im) h'⟩

/-- Even-degree coefficient of `rotRealPart` for a real polynomial mapped into `ℂ[X]`. -/
theorem coeff_rotRealPart_map_real_even (p : ℝ[X]) (m : ℕ) :
    (rotRealPart (p.map (algebraMap ℝ ℂ))).coeff (2 * m) = (-1) ^ m * p.coeff (2 * m) := by
  rw [coeff_rotRealPart, coeff_map, show Complex.I ^ (2 * m) = (((-1 : ℝ) ^ m : ℝ) : ℂ) by
    rw [pow_mul, Complex.I_sq]; norm_cast, Complex.coe_algebraMap, ← Complex.ofReal_mul,
    Complex.ofReal_re, mul_comm]

/-- Odd-degree coefficients of `rotRealPart` vanish for a real polynomial mapped into `ℂ[X]`. -/
theorem coeff_rotRealPart_map_real_odd (p : ℝ[X]) (m : ℕ) :
    (rotRealPart (p.map (algebraMap ℝ ℂ))).coeff (2 * m + 1) = 0 := by
  rw [coeff_rotRealPart, coeff_map, show Complex.I ^ (2 * m + 1) = (((-1 : ℝ) ^ m : ℝ) : ℂ) *
    Complex.I by rw [pow_succ, pow_mul, Complex.I_sq]; norm_cast, Complex.coe_algebraMap,
    ← mul_assoc, ← Complex.ofReal_mul]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

/-- Even-degree coefficients of `rotImagPartNeg` vanish for a real polynomial in `ℂ[X]`. -/
theorem coeff_rotImagPartNeg_map_real_even (p : ℝ[X]) (m : ℕ) :
    (rotImagPartNeg (p.map (algebraMap ℝ ℂ))).coeff (2 * m) = 0 := by
  rw [coeff_rotImagPartNeg, coeff_map, show Complex.I ^ (2 * m) = (((-1 : ℝ) ^ m : ℝ) : ℂ) by
    rw [pow_mul, Complex.I_sq]; norm_cast, Complex.coe_algebraMap, ← Complex.ofReal_mul,
    Complex.ofReal_im, neg_zero]

/-- Odd-degree coefficient of `rotImagPartNeg` for a real polynomial mapped into `ℂ[X]`. -/
theorem coeff_rotImagPartNeg_map_real_odd (p : ℝ[X]) (m : ℕ) :
    (rotImagPartNeg (p.map (algebraMap ℝ ℂ))).coeff (2 * m + 1) =
      -((-1) ^ m * p.coeff (2 * m + 1)) := by
  rw [coeff_rotImagPartNeg, coeff_map, show Complex.I ^ (2 * m + 1) = (((-1 : ℝ) ^ m : ℝ) : ℂ) *
    Complex.I by rw [pow_succ, pow_mul, Complex.I_sq]; norm_cast, Complex.coe_algebraMap,
    ← mul_assoc, ← Complex.ofReal_mul]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

end RotatedDecomposition

section HermiteBiehler

private lemma aeval_complex_conj_eq (p : ℝ[X]) (z : ℂ) :
    aeval (star z) p = star (aeval z p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, star_add]
  | monomial k a => simp

private lemma aeval_complex_ne_zero_of_splits {p : ℝ[X]} (hp0 : p ≠ 0) (hp : p.Splits)
    {z : ℂ} (hz : 0 < z.im) : aeval z p ≠ 0 := by
  rw [hp.eq_prod_roots, map_mul, map_multiset_prod, aeval_C]
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp0))
    (Multiset.prod_ne_zero fun h0 ↦ ?_)
  rcases Multiset.mem_map.mp h0 with ⟨_, hq, hq0⟩; rcases Multiset.mem_map.mp hq with ⟨_, _, rfl⟩
  simp only [map_sub, aeval_X, aeval_C] at hq0; have := congrArg Complex.im hq0; simp at this
  linarith

private lemma norm_multiset_prod_eq (s : Multiset ℂ) : ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [ih]

private lemma prod_map_le_prod_map {s : Multiset ℂ} {f g : ℂ → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) (hle : ∀ x ∈ s, f x ≤ g x) : (s.map f).prod ≤ (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
    exact mul_le_mul (hle a (Multiset.mem_cons_self a t)) (ih (fun x hx ↦ hf x
      (Multiset.mem_cons_of_mem hx)) (fun x hx ↦ hle x (Multiset.mem_cons_of_mem hx)))
      (Multiset.prod_nonneg fun y hy ↦ by
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy; exact hf x (Multiset.mem_cons_of_mem hx))
      ((hf a (Multiset.mem_cons_self a t)).trans (hle a (Multiset.mem_cons_self a t)))

private lemma norm_sub_lt_norm_sub_star {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    ‖z - w‖ < ‖z - star w‖ := by
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  have hdiff : Complex.normSq (z - star w) - Complex.normSq (z - w) = 4 * z.im * w.im := by
    simp [Complex.normSq_apply]; ring
  nlinarith [mul_pos hz hw]

private lemma norm_comp_I_mul_X_lt_conj {P : ℂ[X]}
    (hP : P.IsComplexHurwitzStable) (hdeg : 0 < P.natDegree) {z : ℂ} (hz : 0 < z.im) :
    ‖(P.comp (C Complex.I * X)).eval z‖ <
      ‖((rotRealPart P).map (algebraMap ℝ ℂ) +
        C Complex.I * (rotImagPartNeg P).map (algebraMap ℝ ℂ)).eval z‖ := by
  set H : ℂ[X] := P.comp (C Complex.I * X)
  set H_star : ℂ[X] :=
    (rotRealPart P).map (algebraMap ℝ ℂ) + C Complex.I * (rotImagPartNeg P).map (algebraMap ℝ ℂ)
  have hstar_eval : H_star.eval z = star (H.eval (star z)) := by
    change H_star.eval z = star ((P.comp (C Complex.I * X)).eval (star z))
    rw [comp_I_mul_X_eq_rot P]
    simp only [H_star, eval_add, eval_sub, eval_mul, eval_C, ← eval₂_eq_eval_map, ← aeval_def]
    rw [star_sub, star_mul, aeval_complex_conj_eq, aeval_complex_conj_eq, star_star, star_star,
      Complex.star_def, Complex.conj_I]; ring
  have hH0 : H ≠ 0 := fun h0 ↦ hP.ne_zero (by
    rw [eq_comp_neg_I_mul_X_of_rot P, ← comp_I_mul_X_eq_rot P,
      show P.comp (C Complex.I * X) = 0 from h0, zero_comp])
  have hHdeg : H.natDegree = P.natDegree := by
    rw [show H = P.comp (C Complex.I * X) from rfl, natDegree_comp,
      natDegree_C_mul Complex.I_ne_zero, natDegree_X, mul_one]
  have hHroots : ∀ w ∈ H.roots, 0 < w.im := fun w hw ↦
    (isComplexHurwitzStable_iff_comp_I_mul_X.mp hP).2 w ((mem_roots hH0).mp hw)
  have hnorm_eq : ∀ u : ℂ, ‖H.eval u‖ = ‖H.leadingCoeff‖ * (H.roots.map fun w ↦ ‖u - w‖).prod :=
    fun u ↦ by
      conv_lhs => rw [(IsAlgClosed.splits H).eq_prod_roots]
      rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, norm_mul, norm_multiset_prod_eq,
        Multiset.map_map]; congr 2; exact Multiset.map_congr rfl fun w _ ↦ by simp
  have hnorm_Hstar : ‖H_star.eval z‖ =
      ‖H.leadingCoeff‖ * (H.roots.map fun w ↦ ‖z - star w‖).prod := by
    rw [hstar_eval, norm_star, hnorm_eq (star z)]
    congr 2; exact Multiset.map_congr rfl fun w _ ↦ by rw [← norm_star (star z - w)]; simp
  rw [hnorm_eq z, hnorm_Hstar]
  refine mul_lt_mul_of_pos_left ?_ (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hH0))
  obtain ⟨a, ha_mem⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp
    (by rw [(IsAlgClosed.splits H).natDegree_eq_card_roots.symm, hHdeg]; exact hdeg))
  set t := H.roots.erase a; have hat : a ::ₘ t = H.roots := Multiset.cons_erase ha_mem
  rw [← hat, Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
  have ht_pos : 0 < (t.map fun w ↦ ‖z - star w‖).prod := Multiset.prod_pos fun x hx ↦ by
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hx
    exact lt_of_le_of_lt (norm_nonneg _)
      (norm_sub_lt_norm_sub_star hz (hHroots w (hat ▸ Multiset.mem_cons_of_mem hw)))
  have ht_le : (t.map fun w ↦ ‖z - w‖).prod ≤ (t.map fun w ↦ ‖z - star w‖).prod :=
    prod_map_le_prod_map (fun _ _ ↦ norm_nonneg _) fun w hw ↦
      (norm_sub_lt_norm_sub_star hz (hHroots w (hat ▸ Multiset.mem_cons_of_mem hw))).le
  calc ‖z - a‖ * (t.map fun w ↦ ‖z - w‖).prod
      ≤ ‖z - a‖ * (t.map fun w ↦ ‖z - star w‖).prod :=
        mul_le_mul_of_nonneg_left ht_le (norm_nonneg _)
    _ < ‖z - star a‖ * (t.map fun w ↦ ‖z - star w‖).prod :=
        mul_lt_mul_of_pos_right (norm_sub_lt_norm_sub_star hz (hHroots a ha_mem)) ht_pos

/-- Nonvanishing of `rotRealPart P` on the open upper half-plane `{z : ℂ | 0 < z.im}`. -/
theorem IsComplexHurwitzStable.aeval_rotRealPart_ne_zero {P : ℂ[X]}
    (hP : P.IsComplexHurwitzStable) (hdeg : 0 < P.natDegree) {z : ℂ} (hz : 0 < z.im) :
    aeval z (rotRealPart P) ≠ 0 := fun h0 ↦ by
  have hlt := norm_comp_I_mul_X_lt_conj hP hdeg hz; rw [comp_I_mul_X_eq_rot P] at hlt
  simp only [eval_sub, eval_add, eval_mul, eval_C, ← eval₂_eq_eval_map, ← aeval_def, h0, zero_sub,
    zero_add, norm_neg] at hlt; exact lt_irrefl _ hlt

/-- Nonvanishing of `rotImagPartNeg P` on the open upper half-plane `{z : ℂ | 0 < z.im}`. -/
theorem IsComplexHurwitzStable.aeval_rotImagPartNeg_ne_zero {P : ℂ[X]}
    (hP : P.IsComplexHurwitzStable) (hdeg : 0 < P.natDegree) {z : ℂ} (hz : 0 < z.im) :
    aeval z (rotImagPartNeg P) ≠ 0 := fun h0 ↦ by
  have hlt := norm_comp_I_mul_X_lt_conj hP hdeg hz; rw [comp_I_mul_X_eq_rot P] at hlt
  simp only [eval_sub, eval_add, eval_mul, eval_C, ← eval₂_eq_eval_map, ← aeval_def, h0, mul_zero,
    sub_zero, add_zero] at hlt; exact lt_irrefl _ hlt

/-- Strict upper-half-plane ratio bound: `Im(G(z) / F(z)) < 0` for `0 < z.im`. -/
theorem IsComplexHurwitzStable.im_div_rot_neg {P : ℂ[X]}
    (hP : P.IsComplexHurwitzStable) (hdeg : 0 < P.natDegree) {z : ℂ} (hz : 0 < z.im) :
    (aeval z (rotImagPartNeg P) / aeval z (rotRealPart P)).im < 0 := by
  have hF := hP.aeval_rotRealPart_ne_zero hdeg hz
  have hlt := norm_comp_I_mul_X_lt_conj hP hdeg hz; rw [comp_I_mul_X_eq_rot P] at hlt
  simp only [eval_sub, eval_add, eval_mul, eval_C, ← eval₂_eq_eval_map, ← aeval_def] at hlt
  set Fz : ℂ := aeval z (rotRealPart P); set Gz : ℂ := aeval z (rotImagPartNeg P); set u := Gz / Fz
  rw [show Gz = Fz * u by simp [u, mul_div_cancel₀ _ hF],
    show Fz - Complex.I * (Fz * u) = Fz * (1 - Complex.I * u) by ring,
    show Fz + Complex.I * (Fz * u) = Fz * (1 + Complex.I * u) by ring, norm_mul, norm_mul] at hlt
  have hlt' := lt_of_mul_lt_mul_left hlt (norm_nonneg Fz)
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm] at hlt'
  have hdiff : Complex.normSq (1 + Complex.I * u) - Complex.normSq (1 - Complex.I * u) =
      -4 * u.im := by simp [Complex.normSq_apply]; ring
  linarith

/-- Forward Hermite–Biehler splitting for `rotRealPart P`. -/
theorem IsComplexHurwitzStable.splits_rotRealPart {P : ℂ[X]} (hP : P.IsComplexHurwitzStable) :
    (rotRealPart P).Splits := by
  rcases Nat.eq_zero_or_pos P.natDegree with h0 | hdeg
  · exact Splits.of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (h0 ▸ natDegree_rotRealPart_le P))
  · exact splits_of_aeval_complex_ne_zero (fun hz ↦ by
      have := hP.aeval_rotRealPart_ne_zero hdeg (z := Complex.I) (by simp); simp [hz] at this)
      fun z hz ↦ hP.aeval_rotRealPart_ne_zero hdeg hz

/-- Forward Hermite–Biehler splitting for `rotImagPartNeg P`. -/
theorem IsComplexHurwitzStable.splits_rotImagPartNeg {P : ℂ[X]} (hP : P.IsComplexHurwitzStable) :
    (rotImagPartNeg P).Splits := by
  rcases Nat.eq_zero_or_pos P.natDegree with h0 | hdeg
  · exact Splits.of_natDegree_eq_zero
      (Nat.eq_zero_of_le_zero (h0 ▸ natDegree_rotImagPartNeg_le P))
  · exact splits_of_aeval_complex_ne_zero (fun hz ↦ by
      have := hP.aeval_rotImagPartNeg_ne_zero hdeg (z := Complex.I) (by simp); simp [hz] at this)
      fun z hz ↦ hP.aeval_rotImagPartNeg_ne_zero hdeg hz

/-- Forward Hermite–Biehler coprimality of `rotRealPart P` and `rotImagPartNeg P`. -/
theorem IsComplexHurwitzStable.isCoprime_rotRealPart_rotImagPartNeg {P : ℂ[X]}
    (hP : P.IsComplexHurwitzStable) : IsCoprime (rotRealPart P) (rotImagPartNeg P) := by
  classical
  set F := rotRealPart P; set G := rotImagPartNeg P; let d := EuclideanDomain.gcd F G
  have hFG0 : F ≠ 0 ∨ G ≠ 0 := by
    by_contra hboth; push Not at hboth
    exact hP.ne_zero (by rw [eq_comp_neg_I_mul_X_of_rot P, show rotRealPart P = 0 from hboth.1,
      show rotImagPartNeg P = 0 from hboth.2]; simp)
  have hd0 : d ≠ 0 := fun h ↦
    hFG0.elim (· (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_left F G)))
      (· (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_right F G)))
  have hd_dvd_H : d.map (algebraMap ℝ ℂ) ∣ P.comp (C Complex.I * X) := by
    rw [comp_I_mul_X_eq_rot P]
    exact dvd_sub (map_dvd _ (EuclideanDomain.gcd_dvd_left F G))
      (dvd_mul_of_dvd_right (map_dvd _ (EuclideanDomain.gcd_dvd_right F G)) _)
  have hd_deg : d.natDegree = 0 := by
    by_contra hpos
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_root (d.map (algebraMap ℝ ℂ)) (by
      rw [degree_map_eq_of_injective Complex.ofReal_injective d, degree_eq_natDegree hd0]
      exact_mod_cast hpos)
    have hwa : aeval w d = 0 := by rwa [aeval_def, eval₂_eq_eval_map]
    have hw_star : (d.map (algebraMap ℝ ℂ)).eval (star w) = 0 := by
      rw [← eval₂_eq_eval_map, ← aeval_def, aeval_complex_conj_eq, hwa, star_zero]
    rcases hd_dvd_H with ⟨Q, hQ⟩
    have him1 := (isComplexHurwitzStable_iff_comp_I_mul_X.mp hP).2 w
      (by rw [hQ, eval_mul, hw, zero_mul])
    have him2 := (isComplexHurwitzStable_iff_comp_I_mul_X.mp hP).2 (star w)
      (by rw [hQ, eval_mul, hw_star, zero_mul]); simp at him2; linarith
  exact EuclideanDomain.gcd_isUnit_iff.mp (isUnit_iff_degree_eq_zero.mpr
    (by rw [degree_eq_natDegree hd0, hd_deg]; rfl))

private lemma sum_inv_sub_im_pos (s : Multiset ℂ) (hs : s ≠ 0) (him : ∀ w ∈ s, 0 < w.im)
    (x : ℝ) : 0 < (s.map fun w ↦ ((x : ℂ) - w)⁻¹).sum.im := by
  induction s using Multiset.induction_on with
  | empty => exact (hs rfl).elim
  | cons w t ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Complex.add_im]
    have hw_pos : 0 < (((x : ℂ) - w)⁻¹).im := by
      have hwim := him w (Multiset.mem_cons_self w t)
      rw [Complex.inv_im, Complex.sub_im, Complex.ofReal_im, zero_sub, neg_neg]
      exact div_pos hwim (Complex.normSq_pos.mpr
        (sub_ne_zero.mpr fun hxw ↦ by have := congrArg Complex.im hxw; simp at this; linarith))
    by_cases ht : t = 0
    · subst ht; simpa using hw_pos
    · exact add_pos hw_pos (ih ht fun u hu ↦ him u (Multiset.mem_cons_of_mem hu))

/-- Forward Hermite–Biehler Wronskian positivity on `ℝ`. -/
theorem IsComplexHurwitzStable.wronskian_rot_eval_pos {P : ℂ[X]}
    (hP : P.IsComplexHurwitzStable) (hdeg : 0 < P.natDegree) (x : ℝ) :
    0 < (interlacingWronskian (rotRealPart P) (rotImagPartNeg P)).eval x := by
  set F := rotRealPart P; set G := rotImagPartNeg P; set H : ℂ[X] := P.comp (C Complex.I * X)
  have hH_deriv : H.derivative =
      F.derivative.map (algebraMap ℝ ℂ) - C Complex.I * G.derivative.map (algebraMap ℝ ℂ) := by
    change (P.comp (C Complex.I * X)).derivative = _
    rw [comp_I_mul_X_eq_rot P, derivative_sub, derivative_C_mul, derivative_map, derivative_map]
  have hHx : H.eval (x : ℂ) ≠ 0 := fun hx ↦ by
    have := (isComplexHurwitzStable_iff_comp_I_mul_X.mp hP).2 (x : ℂ) hx; simp at this
  have hratio_im : 0 < (H.derivative.eval (x : ℂ) / H.eval (x : ℂ)).im := by
    rw [eval_derivative_div_eval_eq_sum_roots hHx]
    have hH0 : H ≠ 0 := fun h0 ↦ hHx (by simp [h0])
    have hHdeg : H.natDegree = P.natDegree := by
      rw [show H = P.comp (C Complex.I * X) from rfl, natDegree_comp,
        natDegree_C_mul Complex.I_ne_zero, natDegree_X, mul_one]
    exact sum_inv_sub_im_pos H.roots (Multiset.card_pos.mp
      (by rw [(IsAlgClosed.splits H).natDegree_eq_card_roots.symm, hHdeg]; exact hdeg))
      (fun w hw ↦ (isComplexHurwitzStable_iff_comp_I_mul_X.mp hP).2 w ((mem_roots hH0).mp hw)) x
  have hwr_eq : (H.derivative.eval (x : ℂ) / H.eval (x : ℂ)).im =
      (interlacingWronskian F G).eval x / Complex.normSq (H.eval (x : ℂ)) := by
    have hHval : H.eval (x : ℂ) = ((F.eval x : ℝ) : ℂ) - Complex.I * ((G.eval x : ℝ) : ℂ) := by
      change (P.comp (C Complex.I * X)).eval (x : ℂ) = _; rw [comp_I_mul_X_eq_rot P]
      simp only [eval_sub, eval_mul, eval_C, ← eval₂_eq_eval_map, ← aeval_def, aeval_ofReal_eq]
      rfl
    have hHdval : H.derivative.eval (x : ℂ) =
        ((F.derivative.eval x : ℝ) : ℂ) - Complex.I * ((G.derivative.eval x : ℝ) : ℂ) := by
      rw [hH_deriv]
      simp only [eval_sub, eval_mul, eval_C, ← eval₂_eq_eval_map, ← aeval_def, aeval_ofReal_eq]
    have hns : (Complex.normSq (H.eval (x : ℂ)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hHx).ne'
    have hconj_mul : H.derivative.eval (x : ℂ) / H.eval (x : ℂ) =
        (H.derivative.eval (x : ℂ) * star (H.eval (x : ℂ))) /
          (Complex.normSq (H.eval (x : ℂ)) : ℂ) := by
      rw [div_eq_div_iff hHx hns, mul_assoc, Complex.star_def, mul_comm (starRingEnd ℂ _),
        Complex.mul_conj', Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hconj_mul, Complex.div_ofReal_im, hHdval, hHval]
    simp [eval_interlacingWronskian]; ring
  rw [hwr_eq] at hratio_im
  exact (div_pos_iff_of_pos_right (Complex.normSq_pos.mpr hHx)).mp hratio_im

private lemma coeff_mul_add_natDegree {R : Type*} [CommRing R] (p q : R[X]) :
    (p * q).coeff (p.natDegree + q.natDegree) = p.leadingCoeff * q.leadingCoeff := by
  rw [coeff_mul, Finset.sum_eq_single (p.natDegree, q.natDegree)]
  · rfl
  · intro x hx hne; rw [Finset.mem_antidiagonal] at hx
    rcases lt_or_gt_of_ne (show x.1 ≠ p.natDegree from fun h1 ↦ hne (Prod.ext h1 (by omega))) with
      h1 | h1
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < x.2), mul_zero]
    · rw [coeff_eq_zero_of_natDegree_lt h1, zero_mul]
  · intro hnot; simp at hnot

private lemma leadingCoeff_wronskian_of_natDegree_eq_succ {A B : ℝ[X]}
    (hdeg : A.natDegree = B.natDegree + 1) :
    (interlacingWronskian A B).coeff (2 * B.natDegree) = A.leadingCoeff * B.leadingCoeff ∧
      (interlacingWronskian A B).natDegree ≤ 2 * B.natDegree := by
  have hAd : A.derivative.natDegree = B.natDegree := by
    rw [natDegree_derivative, hdeg, Nat.add_sub_cancel]
  refine ⟨?_, (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (by rw [hAd]; omega))
    (by by_cases hm : B.natDegree = 0
        · rw [eq_C_of_natDegree_eq_zero hm, derivative_C, mul_zero, natDegree_zero]; omega
        · exact natDegree_mul_le.trans (by rw [natDegree_derivative, hdeg]; omega)))⟩
  rw [interlacingWronskian_def, coeff_sub]
  have hAl : A.coeff A.natDegree = A.leadingCoeff := rfl
  have hBl : B.coeff B.natDegree = B.leadingCoeff := rfl
  have hAdl : A.derivative.coeff A.derivative.natDegree = A.derivative.leadingCoeff := rfl
  have hBdl : B.derivative.coeff B.derivative.natDegree = B.derivative.leadingCoeff := rfl
  have hc1 : (A.derivative * B).coeff (2 * B.natDegree) =
      ((B.natDegree + 1 : ℕ) : ℝ) * A.leadingCoeff * B.leadingCoeff := by
    rw [show 2 * B.natDegree = A.derivative.natDegree + B.natDegree by rw [hAd]; omega,
      coeff_mul_add_natDegree, ← hAdl, hAd, coeff_derivative, ← hdeg, hAl, hdeg]; push_cast; ring
  have hc2 : (A * B.derivative).coeff (2 * B.natDegree) =
      (B.natDegree : ℝ) * A.leadingCoeff * B.leadingCoeff := by
    by_cases hm : B.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hm, derivative_C, mul_zero, coeff_zero]; simp
    · have hBd : B.derivative.natDegree = B.natDegree - 1 := by rw [natDegree_derivative]
      rw [show 2 * B.natDegree = A.natDegree + B.derivative.natDegree by rw [hBd, hdeg]; omega,
        coeff_mul_add_natDegree, ← hBdl, hBd, coeff_derivative,
        Nat.sub_add_cancel (Nat.pos_of_ne_zero hm), hBl, ← Nat.cast_add_one,
        Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)]; ring
  rw [hc1, hc2]; push_cast; ring

private lemma exists_eval_neg_of_coeff_neg_of_natDegree_le {P : ℝ[X]} {d : ℕ}
    (hc : P.coeff d < 0) (hle : P.natDegree ≤ d) : ∃ x : ℝ, P.eval x < 0 := by
  have hdeg : P.natDegree = d := le_antisymm hle (le_natDegree_of_ne_zero hc.ne)
  have hlead : 0 < (-P).leadingCoeff := by
    rw [leadingCoeff_neg, leadingCoeff, hdeg]; exact neg_pos.mpr hc
  by_cases hd0 : (-P).natDegree = 0
  · have hP0 : P.natDegree = 0 := by rwa [natDegree_neg] at hd0
    exact ⟨0, by rw [eq_C_of_natDegree_eq_zero hP0, eval_C]; rwa [← hdeg, hP0] at hc⟩
  · obtain ⟨x, hx⟩ := ((tendsto_atTop_of_leadingCoeff_nonneg (P := -P)
      (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd0)) hlead.le).eventually
      (Filter.eventually_gt_atTop (0 : ℝ))).exists
    exact ⟨x, by simpa using hx⟩

private lemma nodup_roots_of_wronskian_ne_zero {A B : ℝ[X]} (hA0 : A ≠ 0)
    (hw : ∀ x : ℝ, (interlacingWronskian A B).eval x ≠ 0) : A.roots.Nodup := by
  rw [Multiset.nodup_iff_count_le_one]; intro r; by_contra hgt; push Not at hgt
  have hmul : 2 ≤ A.rootMultiplicity r := by rw [← count_roots A]; omega
  have h0 : A.eval r = 0 := (rootMultiplicity_pos hA0).mp (by omega)
  have h1 : A.derivative.eval r = 0 := by
    rcases (le_rootMultiplicity_iff hA0).mp hmul with ⟨q, hq⟩
    have hqd := congrArg derivative hq
    simp only [derivative_mul, derivative_pow, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
      derivative_sub, derivative_X, derivative_C, sub_zero, mul_one] at hqd; rw [hqd]; simp
  exact hw r (by simp [eval_interlacingWronskian, h0, h1])

private lemma choose_strictAnti_mid_roots {A B : ℝ[X]} (hnd : A.roots.Nodup)
    (hmul : ∀ (k : ℕ) (hk : k + 1 < A.sortedRootsDesc.length),
      B.eval A.sortedRootsDesc[k] * B.eval A.sortedRootsDesc[k + 1] < 0) :
    ∃ r : Fin (A.sortedRootsDesc.length - 1) → ℝ, StrictAnti r ∧ (∀ i, B.eval (r i) = 0) ∧
      ∀ i, A.sortedRootsDesc[i.val + 1] < r i ∧ r i < A.sortedRootsDesc[i.val] := by
  have hmid : ∀ i : Fin (A.sortedRootsDesc.length - 1), ∃ r,
      A.sortedRootsDesc[i.val + 1] < r ∧ r < A.sortedRootsDesc[i.val] ∧ B.eval r = 0 := fun i ↦ by
    have hlt :=
      sortedRootsDesc_strictAnti_of_nodup hnd (by omega) (by omega) (Nat.lt_succ_self i.val)
    have hneg := hmul i.val (by omega)
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hneg.ne) with hu | hu
    · obtain ⟨r, ⟨h1, h2⟩, hr⟩ := intermediate_value_Ioo' hlt.le B.continuous.continuousOn
        ⟨hu, by nlinarith⟩; exact ⟨r, h1, h2, hr⟩
    · obtain ⟨r, ⟨h1, h2⟩, hr⟩ := intermediate_value_Ioo hlt.le B.continuous.continuousOn
        ⟨by nlinarith, hu⟩; exact ⟨r, h1, h2, hr⟩
  choose r hgt hlt hzero using hmid
  exact ⟨r, fun i j hij ↦ lt_trans (hlt j) (lt_of_le_of_lt
    (sortedRootsDesc_antitone (by omega) (by omega) (by omega)) (hgt i)),
    hzero, fun i ↦ ⟨hgt i, hlt i⟩⟩

private lemma sign_mul_isPosLeadRealRooted {p : ℝ[X]} (hp0 : p ≠ 0) (hp : p.Splits) :
    let s := if 0 < p.leadingCoeff then (1 : ℝ) else -1
    (C s * p).IsPosLeadRealRooted := by
  refine ⟨hp.C_mul _, ?_⟩
  rw [leadingCoeff_mul, leadingCoeff_C]; split_ifs with h
  · simpa using h
  · nlinarith [lt_of_le_of_ne (le_of_not_gt h) (leadingCoeff_ne_zero.mpr hp0)]

private lemma natDegree_le_succ_of_splits_of_wronskian_ne_zero {A B : ℝ[X]}
    (hA : A.Splits) (hB0 : B ≠ 0) (hw : ∀ x : ℝ, (interlacingWronskian A B).eval x ≠ 0) :
    A.natDegree ≤ B.natDegree + 1 := by
  by_cases hA1 : A.natDegree ≤ 1; · omega
  have hA0 : A ≠ 0 := by rintro rfl; simp at hA1
  let sA : ℝ := if 0 < A.leadingCoeff then 1 else -1
  have hsA : sA ≠ 0 := by dsimp [sA]; split_ifs <;> norm_num
  let A₀ := C sA * A; have hA₀_pos : A₀.IsPosLeadRealRooted := sign_mul_isPosLeadRealRooted hA0 hA
  have hw₀ : ∀ x : ℝ, (interlacingWronskian A₀ B).eval x ≠ 0 := fun x ↦ by
    rw [show interlacingWronskian A₀ B = C sA * interlacingWronskian A B by
      simp only [A₀, interlacingWronskian_def, derivative_mul, derivative_C, zero_mul, zero_add]
      ring, eval_mul, eval_C]; exact mul_ne_zero hsA (hw x)
  have hnd := nodup_roots_of_wronskian_ne_zero hA₀_pos.ne_zero hw₀
  have hlen := length_sortedRootsDesc_of_splits hA₀_pos.splits
  have hA₀_deg : A₀.natDegree = A.natDegree := natDegree_C_mul hsA
  have hsign_or : (∀ x : ℝ, 0 < (interlacingWronskian A₀ B).eval x) ∨
      (∀ x : ℝ, (interlacingWronskian A₀ B).eval x < 0) := by
    have hivt : ∀ {a b : ℝ}, (interlacingWronskian A₀ B).eval a < 0 →
        0 < (interlacingWronskian A₀ B).eval b → False := fun {a b} ha hb ↦ by
      rcases le_total a b with hab | hba
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc hab
          (interlacingWronskian A₀ B).continuous.continuousOn ⟨ha.le, hb.le⟩
        exact hw₀ c hc
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' hba
          (interlacingWronskian A₀ B).continuous.continuousOn ⟨ha.le, hb.le⟩
        exact hw₀ c hc
    rcases lt_or_gt_of_ne (hw₀ 0) with hneg | hpos
    · right; intro x; by_contra hge; push Not at hge
      exact (lt_or_gt_of_ne (hw₀ x)).elim (fun hx ↦ by linarith) (hivt hneg)
    · left; intro x; by_contra hle; push Not at hle
      exact (lt_or_gt_of_ne (hw₀ x)).elim (fun hx ↦ hivt hx hpos) (fun hx ↦ by linarith)
  have hB_sign : ∀ (k : ℕ) (hk : k + 1 < A₀.sortedRootsDesc.length),
      B.eval A₀.sortedRootsDesc[k] * B.eval A₀.sortedRootsDesc[k + 1] < 0 := fun k hk ↦ by
    have hk0 : k < A₀.sortedRootsDesc.length := by omega
    have hr0 : A₀.eval A₀.sortedRootsDesc[k] = 0 :=
      (mem_roots hA₀_pos.ne_zero).mp (mem_sortedRootsDesc.mp (List.getElem_mem hk0))
    have hr1 : A₀.eval A₀.sortedRootsDesc[k + 1] = 0 :=
      (mem_roots hA₀_pos.ne_zero).mp (mem_sortedRootsDesc.mp (List.getElem_mem hk))
    have hpow : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (k + 1) = -1 := by
      rw [pow_succ, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
    have hd_neg : A₀.derivative.eval A₀.sortedRootsDesc[k] *
        A₀.derivative.eval A₀.sortedRootsDesc[k + 1] < 0 := by
      have := mul_pos (eval_derivative_sortedRootsDesc_sign_pos hA₀_pos hnd hk0)
        (eval_derivative_sortedRootsDesc_sign_pos hA₀_pos hnd hk); nlinarith
    have hw_pos : 0 < (interlacingWronskian A₀ B).eval A₀.sortedRootsDesc[k] *
        (interlacingWronskian A₀ B).eval A₀.sortedRootsDesc[k + 1] :=
      hsign_or.elim (fun hp ↦ mul_pos (hp _) (hp _)) (fun hn ↦ mul_pos_of_neg_of_neg (hn _) (hn _))
    simp only [eval_interlacingWronskian, hr0, hr1, zero_mul, sub_zero] at hw_pos; nlinarith
  obtain ⟨r, hanti, hzero, _⟩ := choose_strictAnti_mid_roots hnd hB_sign
  have hsub : Finset.univ.image r ⊆ B.roots.toFinset := fun x hx ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((mem_roots hB0).mpr (hzero i))
  have hcard : A₀.sortedRootsDesc.length - 1 ≤ B.roots.card := by
    calc A₀.sortedRootsDesc.length - 1 = (Finset.univ.image r).card := by
          rw [Finset.card_image_of_injective _ hanti.injective, Finset.card_univ, Fintype.card_fin]
      _ ≤ B.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ B.roots.card := Multiset.toFinset_card_le _
  have hBcard := card_roots' B; omega

private lemma im_div_nonpos_of_posLead_wronskian {F₀ G₀ : ℝ[X]}
    (hF₀ : F₀.IsPosLeadRealRooted) (hG₀ : G₀.IsPosLeadRealRooted) (hnd : F₀.roots.Nodup)
    (hdeg_le : G₀.natDegree ≤ F₀.natDegree + 1) (hdeg_ge : F₀.natDegree ≤ G₀.natDegree + 1)
    (hw : ∀ x : ℝ, 0 < (interlacingWronskian F₀ G₀).eval x) {w : ℂ} (hwi : 0 < w.im) :
    (aeval w G₀ / aeval w F₀).im ≤ 0 := by
  have hnot : G₀.natDegree ≠ F₀.natDegree + 1 := fun hGF ↦ by
    obtain ⟨hc, hle⟩ := leadingCoeff_wronskian_of_natDegree_eq_succ hGF
    have hanti : interlacingWronskian F₀ G₀ = -interlacingWronskian G₀ F₀ := by
      simp [interlacingWronskian_def]; ring
    obtain ⟨x, hx⟩ := exists_eval_neg_of_coeff_neg_of_natDegree_le
      (P := interlacingWronskian F₀ G₀)
      (by rw [hanti, coeff_neg, hc]; nlinarith [mul_pos hG₀.leadingCoeff_pos hF₀.leadingCoeff_pos])
      (by rw [hanti, natDegree_neg]; exact hle)
    linarith [hw x]
  have hint := (brandenInterlaces_of_interlacingWronskian_eval_nonneg hF₀ hnd hG₀.leadingCoeff_pos
    (by omega) fun x ↦ (hw x).le).2
  exact im_div_nonpos_of_brandenInterlaces hG₀ hF₀ hint hwi

private lemma im_div_nonpos_of_splits_of_wronskian_pos {F G : ℝ[X]}
    (hF : F.Splits) (hG : G.Splits) (hw : ∀ x : ℝ, 0 < (interlacingWronskian F G).eval x)
    {w : ℂ} (hwi : 0 < w.im) : (aeval w G / aeval w F).im ≤ 0 := by
  have hF0 : F ≠ 0 := by rintro rfl; have := hw 0; simp [interlacingWronskian_def] at this
  have hG0 : G ≠ 0 := by rintro rfl; have := hw 0; simp [interlacingWronskian_def] at this
  let sF : ℝ := if 0 < F.leadingCoeff then 1 else -1
  let sG : ℝ := if 0 < G.leadingCoeff then 1 else -1
  let F₀ : ℝ[X] := C sF * F; let G₀ : ℝ[X] := C sG * G
  have hsF_ne : sF ≠ 0 := by dsimp [sF]; split_ifs <;> norm_num
  have hsG_ne : sG ≠ 0 := by dsimp [sG]; split_ifs <;> norm_num
  have hF₀_pos : F₀.IsPosLeadRealRooted := sign_mul_isPosLeadRealRooted hF0 hF
  have hG₀_pos : G₀.IsPosLeadRealRooted := sign_mul_isPosLeadRealRooted hG0 hG
  have hwr_eq : interlacingWronskian F₀ G₀ = C (sF * sG) * interlacingWronskian F G := by
    simp only [F₀, G₀, interlacingWronskian_def, derivative_mul, derivative_C, zero_mul, zero_add]
    rw [C_mul]; ring
  have hndF₀ : F₀.roots.Nodup := nodup_roots_of_wronskian_ne_zero hF₀_pos.ne_zero fun x ↦ by
    rw [hwr_eq, eval_mul, eval_C]; exact mul_ne_zero (mul_ne_zero hsF_ne hsG_ne) (hw x).ne'
  have hndG₀ : G₀.roots.Nodup := nodup_roots_of_wronskian_ne_zero hG₀_pos.ne_zero fun x ↦ by
    rw [show interlacingWronskian G₀ F₀ = -interlacingWronskian F₀ G₀ by
      simp [interlacingWronskian_def]; ring, eval_neg, hwr_eq, eval_mul, eval_C]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hsF_ne hsG_ne) (hw x).ne')
  have hdeg1 := natDegree_le_succ_of_splits_of_wronskian_ne_zero hF hG0 fun x ↦ (hw x).ne'
  have hdeg2 := natDegree_le_succ_of_splits_of_wronskian_ne_zero hG hF0 fun x ↦ by
    rw [show interlacingWronskian G F = -interlacingWronskian F G by
      simp [interlacingWronskian_def]; ring, eval_neg]
    exact neg_ne_zero.mpr (hw x).ne'
  have hdegF₀ : F₀.natDegree = F.natDegree := natDegree_C_mul hsF_ne
  have hdegG₀ : G₀.natDegree = G.natDegree := natDegree_C_mul hsG_ne
  have hs_cases : (sF * sG = 1) ∨ (sF * sG = -1) := by
    dsimp [sF, sG]; split_ifs <;> [left; right; right; left] <;> ring
  have hFne : aeval w F ≠ 0 := aeval_complex_ne_zero_of_splits hF0 hF hwi
  have hF₀ne' : (sF : ℂ) * aeval w F ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hsF_ne) hFne
  have hdiv_rel : aeval w G / aeval w F = ((sF * sG : ℝ) : ℂ) * (aeval w G₀ / aeval w F₀) := by
    have hsGcc : (sG : ℂ) * (sG : ℂ) = 1 := by
      exact_mod_cast (by dsimp [sG]; split_ifs <;> norm_num : sG * sG = 1)
    simp only [F₀, G₀, map_mul, aeval_C, Complex.coe_algebraMap, Complex.ofReal_mul]
    rw [mul_div_assoc', div_eq_div_iff hFne hF₀ne']
    calc aeval w G * ((sF : ℂ) * aeval w F)
        = ((sF : ℂ) * ((sG : ℂ) * (sG : ℂ))) * (aeval w G * aeval w F) := by
          rw [hsGcc, mul_one]; ring
      _ = (sF : ℂ) * (sG : ℂ) * ((sG : ℂ) * aeval w G) * aeval w F := by ring
  rcases hs_cases with hs1 | hs_neg
  · have hpos := im_div_nonpos_of_posLead_wronskian hF₀_pos hG₀_pos hndF₀ (by omega) (by omega)
      (fun x ↦ by rw [hwr_eq, hs1, C_1, one_mul]; exact hw x) hwi
    rw [hdiv_rel, hs1]; simpa using hpos
  · have hwr_G₀F₀ : interlacingWronskian G₀ F₀ = interlacingWronskian F G := by
      rw [show interlacingWronskian G₀ F₀ = -interlacingWronskian F₀ G₀ by
        simp [interlacingWronskian_def]; ring, hwr_eq, hs_neg, map_neg, map_one, neg_mul, one_mul,
        neg_neg]
    have hpos := im_div_nonpos_of_posLead_wronskian hG₀_pos hF₀_pos hndG₀ (by omega) (by omega)
      (fun x ↦ by rw [hwr_G₀F₀]; exact hw x) hwi
    have hinv_nn : 0 ≤ (aeval w G₀ / aeval w F₀).im := by
      rw [show aeval w G₀ / aeval w F₀ = (aeval w F₀ / aeval w G₀)⁻¹ by rw [inv_div],
        Complex.inv_im]
      exact div_nonneg (neg_nonneg.mpr hpos) (Complex.normSq_nonneg _)
    rw [hdiv_rel, hs_neg]; simpa using hinv_nn

private lemma im_pos_of_sub_I_mul_eq_zero {F G : ℝ[X]} (hF : F.Splits) (hF0 : F ≠ 0)
    (him_nonpos : ∀ z : ℂ, 0 < z.im → (aeval z G / aeval z F).im ≤ 0)
    (hno_common : ∀ x : ℝ, F.eval x = 0 → G.eval x = 0 → False)
    {w : ℂ} (hw : aeval w F - Complex.I * aeval w G = 0) : 0 < w.im := by
  rcases lt_trichotomy w.im 0 with him_neg | him_zero | him_pos
  · have hwi : 0 < (star w).im := by simp [him_neg]
    have hw_conj : Complex.I * aeval (star w) G + aeval (star w) F = 0 := by
      have hstar := congrArg star hw
      simp only [map_sub, map_mul, map_zero, Complex.star_def, Complex.conj_I] at hstar
      simp only [← Complex.star_def] at hstar
      rw [aeval_complex_conj_eq, aeval_complex_conj_eq]; linear_combination hstar
    have hFne : aeval (star w) F ≠ 0 := aeval_complex_ne_zero_of_splits hF0 hF hwi
    have hratio : aeval (star w) G / aeval (star w) F = Complex.I := by
      rw [div_eq_iff hFne]
      have h1 : Complex.I * aeval (star w) G = -aeval (star w) F :=
        eq_neg_of_add_eq_zero_left hw_conj
      calc aeval (star w) G = -(Complex.I * (Complex.I * aeval (star w) G)) := by
            rw [← mul_assoc, Complex.I_mul_I]; ring
        _ = -(Complex.I * (-aeval (star w) F)) := by rw [h1]
        _ = Complex.I * aeval (star w) F := by ring
    have him := him_nonpos (star w) hwi; rw [hratio, Complex.I_im] at him; linarith
  · exfalso; have hzx : (w.re : ℂ) = w := Complex.ext rfl (by simp [him_zero])
    rw [← hzx, aeval_ofReal_eq, aeval_ofReal_eq] at hw
    have hre := congrArg Complex.re hw; have him := congrArg Complex.im hw
    simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re, Complex.sub_im, Complex.mul_im,
      one_mul, Complex.zero_im] at hre him
    exact hno_common w.re hre (by linarith)
  · exact him_pos

/-- General complex Hermite–Biehler sufficiency from an upper-half-plane ratio bound
`Im(G(z) / F(z)) ≤ 0` and coprimality for `P(i X) = F(X) - i G(X)`. -/
theorem isComplexHurwitzStable_of_splits_im_div_nonpos {P : ℂ[X]} {F G : ℝ[X]}
    (hrot : P.comp (C Complex.I * X) =
      F.map (algebraMap ℝ ℂ) - C Complex.I * G.map (algebraMap ℝ ℂ))
    (hF : F.Splits) (hF0 : F ≠ 0) (hcop : IsCoprime F G)
    (him : ∀ z : ℂ, 0 < z.im → (aeval z G / aeval z F).im ≤ 0) :
    P.IsComplexHurwitzStable := by
  have hP0 : P ≠ 0 := fun h0 ↦ by
    rw [h0, zero_comp] at hrot
    have hF0' : F = 0 := by
      ext k; have hc := congrArg (fun Q : ℂ[X] ↦ (Q.coeff k).re) hrot.symm
      simpa [Complex.coe_algebraMap] using hc
    exact hF0 hF0'
  rw [isComplexHurwitzStable_iff_comp_I_mul_X]
  refine ⟨hP0, fun w hw ↦ im_pos_of_sub_I_mul_eq_zero hF hF0 him (fun x hxF hxG ↦ by
      rcases hcop with ⟨u, v, huv⟩
      have hev := congrArg (fun q : ℝ[X] ↦ q.eval x) huv; simp [hxF, hxG] at hev) ?_⟩
  rw [hrot] at hw
  simpa only [eval_sub, eval_mul, eval_C, ← eval₂_eq_eval_map, ← aeval_def] using hw

/-- Converse Hermite–Biehler theorem via splitting and strict Wronskian positivity on `ℝ`. -/
theorem isComplexHurwitzStable_of_splits_wronskian_rot_pos {P : ℂ[X]}
    (hF : (rotRealPart P).Splits) (hG : (rotImagPartNeg P).Splits)
    (hw : ∀ x : ℝ, 0 < (interlacingWronskian (rotRealPart P) (rotImagPartNeg P)).eval x) :
    P.IsComplexHurwitzStable := by
  set F := rotRealPart P; set G := rotImagPartNeg P
  have hF0 : F ≠ 0 := fun h0 ↦ by
    have := hw 0; rw [h0] at this; simp [interlacingWronskian_def] at this
  have hcop : IsCoprime F G := by
    classical
    let d := EuclideanDomain.gcd F G
    have hd0 : d ≠ 0 := fun h ↦ hF0 (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_left F G))
    by_cases hddeg : d.natDegree = 0
    · exact EuclideanDomain.gcd_isUnit_iff.mp (isUnit_iff_degree_eq_zero.mpr
        (by rw [degree_eq_natDegree hd0, hddeg]; rfl))
    · exfalso; obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (d.map (algebraMap ℝ ℂ)) (by
        rw [degree_map_eq_of_injective Complex.ofReal_injective d, degree_eq_natDegree hd0]
        exact_mod_cast hddeg)
      have hz' : aeval z d = 0 := by rwa [aeval_def, eval₂_eq_eval_map]
      have hFd : aeval z F = 0 := by
        obtain ⟨Q, hQ⟩ := EuclideanDomain.gcd_dvd_left F G
        rw [show F = d * Q from hQ, map_mul, hz', zero_mul]
      have hGd : aeval z G = 0 := by
        obtain ⟨Q, hQ⟩ := EuclideanDomain.gcd_dvd_right F G
        rw [show G = d * Q from hQ, map_mul, hz', zero_mul]
      have hzim : z.im = 0 := by
        by_contra him0; rcases lt_or_gt_of_ne him0 with hlt | hgt
        · have hstar : 0 < (star z).im := by simp [hlt]
          exact aeval_complex_ne_zero_of_splits hF0 hF hstar
            (by rw [aeval_complex_conj_eq, hFd, star_zero])
        · exact aeval_complex_ne_zero_of_splits hF0 hF hgt hFd
      have hzx : (z.re : ℂ) = z := Complex.ext rfl (by simp [hzim])
      have hFx : F.eval z.re = 0 := by
        have := hFd; rw [← hzx, aeval_ofReal_eq] at this; exact_mod_cast this
      have hGx : G.eval z.re = 0 := by
        have := hGd; rw [← hzx, aeval_ofReal_eq] at this; exact_mod_cast this
      have := hw z.re; simp [eval_interlacingWronskian, hFx, hGx] at this
  exact isComplexHurwitzStable_of_splits_im_div_nonpos (comp_I_mul_X_eq_rot P) hF hF0 hcop
    fun w hwi ↦ im_div_nonpos_of_splits_of_wronskian_pos hF hG hw hwi

/-- **Complex Hermite–Biehler Theorem** (positive-degree Wronskian form). -/
theorem isComplexHurwitzStable_iff_wronskian_rot_pos {P : ℂ[X]} (hdeg : 0 < P.natDegree) :
    P.IsComplexHurwitzStable ↔
      (rotRealPart P).Splits ∧ (rotImagPartNeg P).Splits ∧
        ∀ x : ℝ, 0 < (interlacingWronskian (rotRealPart P) (rotImagPartNeg P)).eval x :=
  ⟨fun hP ↦ ⟨hP.splits_rotRealPart, hP.splits_rotImagPartNeg,
      fun x ↦ hP.wronskian_rot_eval_pos hdeg x⟩,
    fun ⟨hF, hG, hw⟩ ↦ isComplexHurwitzStable_of_splits_wronskian_rot_pos hF hG hw⟩

/-- **Complex Hermite–Biehler Theorem** (general degree). -/
theorem isComplexHurwitzStable_iff_hermiteBiehler (P : ℂ[X]) :
    P.IsComplexHurwitzStable ↔
      (rotRealPart P).Splits ∧ (rotImagPartNeg P).Splits ∧
        IsCoprime (rotRealPart P) (rotImagPartNeg P) ∧
        (0 < P.natDegree →
          ∀ x : ℝ, 0 < (interlacingWronskian (rotRealPart P) (rotImagPartNeg P)).eval x) := by
  refine ⟨fun hP ↦ ⟨hP.splits_rotRealPart, hP.splits_rotImagPartNeg,
      hP.isCoprime_rotRealPart_rotImagPartNeg, fun hdeg x ↦ hP.wronskian_rot_eval_pos hdeg x⟩,
    fun ⟨hF, hG, hcop, hw⟩ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos P.natDegree with h0 | hdeg
  · have hP0 : P ≠ 0 := fun hP ↦ by
      rw [hP, rotRealPart_zero, rotImagPartNeg_zero, isCoprime_zero_left] at hcop
      exact not_isUnit_zero hcop
    rw [eq_C_of_natDegree_eq_zero h0] at hP0 ⊢; exact isComplexHurwitzStable_C (C_ne_zero.mp hP0)
  · exact isComplexHurwitzStable_of_splits_wronskian_rot_pos hF hG (hw hdeg)

end HermiteBiehler

end Polynomial
