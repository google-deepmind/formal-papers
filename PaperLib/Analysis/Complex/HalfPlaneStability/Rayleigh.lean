module

public import PaperLib.Analysis.Complex.HalfPlaneStability.Preservers

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Borcea--Brändén Rayleigh Inequality for Real-Coefficient Stable Polynomials

This module establishes the Borcea--Brändén Rayleigh negative-dependence inequality for real
multivariate polynomials with upper-half-plane stable complexifications:

1. **Two-variable multi-affine coefficient form**:
   `MvPolynomial.IsHalfPlaneStable.rayleigh_finTwo_coeff`.
2. **Global multivariate pointwise form**: `MvPolynomial.IsHalfPlaneStable.rayleigh_eval_le`, valid
   for every real polynomial `f : MvPolynomial ι ℝ` with half-plane stable complexification and
   coordinate degrees at most `1` in two distinct coordinates `i ≠ j`, evaluated at any `x : ι → ℝ`.

## Main declarations

* Rayleigh inequality: `IsHalfPlaneStable.rayleigh_finTwo_coeff`,
  `IsHalfPlaneStable.rayleigh_eval_le`.
* Witnesses and sharpness counterexamples: `rayleigh_strict_witness_finTwo`,
  `not_isHalfPlaneStable_rayleigh_witness_finTwo`.
-/

@[expose] public section

namespace MvPolynomial

/-! ### Borcea--Brändén Rayleigh Inequality -/

section Rayleigh

variable {ι : Type*}

/-- **Two-variable multi-affine Rayleigh coefficient inequality.**
If `a₀₀ + a₁₀ X₀ + a₀₁ X₁ + a₁₁ X₀ X₁ ∈ ℂ[X₀, X₁]` with real coefficients is half-plane stable,
then `a₀₀ * a₁₁ ≤ a₁₀ * a₀₁`. -/
theorem IsHalfPlaneStable.rayleigh_finTwo_coeff {a₀₀ a₁₀ a₀₁ a₁₁ : ℝ}
    (hg : (C (a₀₀ : ℂ) + C (a₁₀ : ℂ) * X (0 : Fin 2) +
      C (a₀₁ : ℂ) * X (1 : Fin 2) +
      C (a₁₁ : ℂ) * X (0 : Fin 2) * X (1 : Fin 2)).IsHalfPlaneStable) :
    a₀₀ * a₁₁ ≤ a₁₀ * a₀₁ := by
  by_contra hlt
  push Not at hlt
  set Δ : ℝ := a₀₀ * a₁₁ - a₁₀ * a₀₁
  have hΔ_pos : 0 < Δ := sub_pos.mpr hlt
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  by_cases ha11 : a₁₁ = 0
  · have hprod_neg : a₁₀ * a₀₁ < 0 := by
      dsimp [Δ] at hΔ_pos; rw [ha11, mul_zero, zero_sub] at hΔ_pos; linarith
    have ha10_ne : a₁₀ ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hprod_neg; exact lt_irrefl 0 hprod_neg
    have hratio_pos : 0 < -(a₀₁ / a₁₀) := neg_pos.mpr (div_neg_iff.mpr
      (by rcases mul_neg_iff.mp hprod_neg with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact .inr ⟨h2, h1⟩
          · exact .inl ⟨h2, h1⟩))
    let z : Fin 2 → ℂ := fun k ↦
      if k = 0 then ((-(a₀₀ / a₁₀) : ℝ) : ℂ) + ((-(a₀₁ / a₁₀) : ℝ) : ℂ) * Complex.I
      else Complex.I
    have hz : ∀ k : Fin 2, 0 < (z k).im := fun k ↦ by fin_cases k <;> simp [z, hratio_pos]
    refine hg.eval_ne_zero hz ?_
    simp only [ha11, Complex.ofReal_zero, map_zero, zero_mul, add_zero, map_add, map_mul,
      eval_C, eval_X, z, ↓reduceIte, h10]
    push_cast
    have ha10_c : (a₁₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha10_ne
    field_simp [ha10_c]; ring
  · set s : ℝ := Real.sqrt Δ / |a₁₁|
    have hs_pos : 0 < s := div_pos (Real.sqrt_pos.mpr hΔ_pos) (abs_pos.mpr ha11)
    have hs_sq : a₁₁ ^ 2 * s ^ 2 = Δ := by
      dsimp [s]
      rw [div_pow, Real.sq_sqrt hΔ_pos.le, sq_abs]
      exact mul_div_cancel₀ Δ (pow_ne_zero 2 ha11)
    let z : Fin 2 → ℂ := fun k ↦
      if k = 0 then -((a₀₁ / a₁₁ : ℝ) : ℂ) + (s : ℂ) * Complex.I
      else -((a₁₀ / a₁₁ : ℝ) : ℂ) + (s : ℂ) * Complex.I
    have hz : ∀ k : Fin 2, 0 < (z k).im := fun k ↦ by fin_cases k <;> simp [z, hs_pos]
    refine hg.eval_ne_zero hz ?_
    simp only [map_add, map_mul, eval_C, eval_X, z, ↓reduceIte, h10]
    have ha11_c : (a₁₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha11
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have key_c : (a₀₀ : ℂ) * a₁₁ - a₁₀ * a₀₁ - (a₁₁ : ℂ) ^ 2 * (s : ℂ) ^ 2 = 0 := by
      exact_mod_cast (show a₀₀ * a₁₁ - a₁₀ * a₀₁ - a₁₁ ^ 2 * s ^ 2 = 0 by linarith [hs_sq])
    have halg : (a₀₀ : ℂ) + (a₁₀ : ℂ) * (-((a₀₁ / a₁₁ : ℝ) : ℂ) + (s : ℂ) * Complex.I) +
        (a₀₁ : ℂ) * (-((a₁₀ / a₁₁ : ℝ) : ℂ) + (s : ℂ) * Complex.I) +
        (a₁₁ : ℂ) * (-((a₀₁ / a₁₁ : ℝ) : ℂ) + (s : ℂ) * Complex.I) *
          (-((a₁₀ / a₁₁ : ℝ) : ℂ) + (s : ℂ) * Complex.I) =
        ((a₀₀ : ℂ) * a₁₁ - a₁₀ * a₀₁ + (a₁₁ : ℂ) ^ 2 * (s : ℂ) ^ 2 * (Complex.I * Complex.I)) /
          (a₁₁ : ℂ) := by
      push_cast; field_simp [ha11_c]; ring
    rw [halg, hI2, show (a₀₀ : ℂ) * a₁₁ - a₁₀ * a₀₁ + (a₁₁ : ℂ) ^ 2 * (s : ℂ) ^ 2 * (-1) =
      (a₀₀ : ℂ) * a₁₁ - a₁₀ * a₀₁ - (a₁₁ : ℂ) ^ 2 * (s : ℂ) ^ 2 by ring, key_c, zero_div]

private lemma finTwo_multiAffine_expand {R : Type*} [CommRing R] (q : MvPolynomial (Fin 2) R)
    (hd0 : q.degreeOf 0 ≤ 1) (hd1 : q.degreeOf 1 ≤ 1) :
    q = C (eval 0 q) + C (eval 0 (pderiv 0 q)) * X 0 +
      C (eval 0 (pderiv 1 q)) * X 1 +
      C (eval 0 (pderiv 0 (pderiv 1 q))) * X 0 * X 1 := by
  let e₁₀ : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let e₀₁ : Fin 2 →₀ ℕ := Finsupp.single 1 1
  let e₁₁ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hev0 : ∀ P : MvPolynomial (Fin 2) R, eval 0 P = P.coeff 0 := fun P ↦ by rw [eval_zero]; rfl
  rw [hev0, hev0, hev0, hev0]
  have hc10 : (pderiv 0 q).coeff 0 = q.coeff e₁₀ := by simp [coeff_pderiv, e₁₀]
  have hc01 : (pderiv 1 q).coeff 0 = q.coeff e₀₁ := by simp [coeff_pderiv, e₀₁]
  have hc11 : (pderiv 0 (pderiv 1 q)).coeff 0 = q.coeff e₁₁ := by
    simp [coeff_pderiv, e₁₁, add_comm]
  rw [hc10, hc01, hc11]
  have hrhs : C (q.coeff 0) + C (q.coeff e₁₀) * X 0 + C (q.coeff e₀₁) * X 1 +
      C (q.coeff e₁₁) * X 0 * X 1 =
      monomial 0 (q.coeff 0) + monomial e₁₀ (q.coeff e₁₀) +
        monomial e₀₁ (q.coeff e₀₁) + monomial e₁₁ (q.coeff e₁₁) := by
    rw [C_apply, C_apply, C_apply, C_apply, X, X, monomial_mul_monomial, monomial_mul_monomial,
      monomial_mul_monomial, monomial_mul_monomial]
    simp [e₁₀, e₀₁, e₁₁]
  rw [hrhs]
  ext m
  have hadd3 : (monomial 0 (q.coeff 0) + monomial e₁₀ (q.coeff e₁₀) +
      monomial e₀₁ (q.coeff e₀₁) + monomial e₁₁ (q.coeff e₁₁)).coeff m =
      (monomial 0 (q.coeff 0)).coeff m + (monomial e₁₀ (q.coeff e₁₀)).coeff m +
        (monomial e₀₁ (q.coeff e₀₁)).coeff m + (monomial e₁₁ (q.coeff e₁₁)).coeff m := rfl
  rw [hadd3, coeff_monomial, coeff_monomial, coeff_monomial, coeff_monomial]
  by_cases hm : m ∈ q.support
  · have hm0 : m 0 ≤ 1 := (monomial_le_degreeOf 0 hm).trans hd0
    have hm1 : m 1 ≤ 1 := (monomial_le_degreeOf 1 hm).trans hd1
    interval_cases h0 : m 0 <;> interval_cases h1 : m 1
    · have hm_eq : m = 0 := by ext k; fin_cases k <;> simp [h0, h1]
      subst hm_eq
      have hne1 : (0 : Fin 2 →₀ ℕ) ≠ e₁₀ := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp [e₁₀] at this
      have hne2 : (0 : Fin 2 →₀ ℕ) ≠ e₀₁ := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp [e₀₁] at this
      have hne3 : (0 : Fin 2 →₀ ℕ) ≠ e₁₁ := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp [e₁₁] at this
      simp [hne1, hne2, hne3]
    · have hm_eq : m = e₀₁ := by ext k; fin_cases k <;> simp [e₀₁, h0, h1]
      subst hm_eq
      have hne0 : e₀₁ ≠ 0 := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp [e₀₁] at this
      have hne1 : e₀₁ ≠ e₁₀ := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp [e₀₁, e₁₀] at this
      have hne3 : e₀₁ ≠ e₁₁ := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp [e₀₁, e₁₁] at this
      simp [hne0, hne1, hne3]
    · have hm_eq : m = e₁₀ := by ext k; fin_cases k <;> simp [e₁₀, h0, h1]
      subst hm_eq
      have hne0 : e₁₀ ≠ 0 := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp [e₁₀] at this
      have hne2 : e₁₀ ≠ e₀₁ := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp [e₁₀, e₀₁] at this
      have hne3 : e₁₀ ≠ e₁₁ := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp [e₁₀, e₁₁] at this
      simp [hne0, hne2, hne3]
    · have hm_eq : m = e₁₁ := by ext k; fin_cases k <;> simp [e₁₁, h0, h1]
      subst hm_eq
      have hne0 : e₁₁ ≠ 0 := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp [e₁₁] at this
      have hne1 : e₁₁ ≠ e₁₀ := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp [e₁₁, e₁₀] at this
      have hne2 : e₁₁ ≠ e₀₁ := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp [e₁₁, e₀₁] at this
      simp [hne0, hne1, hne2]
  · rw [notMem_support_iff.mp hm]
    symm
    have h0 : ∀ v : Fin 2 →₀ ℕ, (if m = v then q.coeff v else 0) = 0 := fun v ↦ by
      split_ifs with hv
      · subst hv; exact notMem_support_iff.mp hm
      · rfl
    simp [h0]

private lemma eval_aeval_shift_complex {σ : Type*} (Q : MvPolynomial σ ℂ) (a z : σ → ℂ) :
    eval z (aeval (fun u : σ ↦ X u + C (a u)) Q) = eval (fun u ↦ z u + a u) Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p₁ p₂ h1 h2 => rw [map_add, map_add, h1, h2, map_add]
  | mul_X p u h =>
    rw [map_mul, aeval_X, map_mul, h, map_add, eval_X, eval_C, map_mul, eval_X]

/-- **Borcea--Brändén Rayleigh inequality.**
If `f : MvPolynomial ι ℝ` has half-plane stable complexification and coordinate degrees at most `1`
in two distinct coordinates `i ≠ j`, then on all of `ℝ^ι`:
`eval x f * eval x (pderiv i (pderiv j f)) ≤ eval x (pderiv i f) * eval x (pderiv j f)`. -/
theorem IsHalfPlaneStable.rayleigh_eval_le {f : MvPolynomial ι ℝ}
    (hf : (f.map (algebraMap ℝ ℂ)).IsHalfPlaneStable) {i j : ι} (hij : i ≠ j)
    (hdi : f.degreeOf i ≤ 1) (hdj : f.degreeOf j ≤ 1) (x : ι → ℝ) :
    eval x f * eval x (pderiv i (pderiv j f)) ≤
      eval x (pderiv i f) * eval x (pderiv j f) := by
  classical
  let φ : ι → MvPolynomial (Fin 2) ℝ := fun k ↦
    if k = i then C (x i) + X 0 else if k = j then C (x j) + X 1 else C (x k)
  let q : MvPolynomial (Fin 2) ℝ := aeval φ f
  have hderiv0 : ∀ P : MvPolynomial ι ℝ, pderiv (0 : Fin 2) (aeval φ P) = aeval φ (pderiv i P) := by
    intro P
    rw [pderiv_aeval_of_vars_subset φ 0 subset_rfl]
    have hcongr : ∀ k ∈ P.vars, aeval φ (pderiv k P) * pderiv (0 : Fin 2) (φ k) =
        if k = i then aeval φ (pderiv i P) else 0 := fun k _ ↦ by
      by_cases hki : k = i
      · subst hki; simp [φ]
      · by_cases hkj : k = j
        · subst hkj; simp [φ, hki, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        · simp [φ, hki, hkj]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
    split_ifs with hi
    · rfl
    · rw [pderiv_eq_zero_of_notMem_vars hi, map_zero]
  have hderiv1 : ∀ P : MvPolynomial ι ℝ, pderiv (1 : Fin 2) (aeval φ P) = aeval φ (pderiv j P) := by
    intro P
    rw [pderiv_aeval_of_vars_subset φ 1 subset_rfl]
    have hcongr : ∀ k ∈ P.vars, aeval φ (pderiv k P) * pderiv (1 : Fin 2) (φ k) =
        if k = j then aeval φ (pderiv j P) else 0 := fun k _ ↦ by
      by_cases hkj : k = j
      · subst hkj; simp [φ, hij.symm]
      · by_cases hki : k = i
        · subst hki; simp [φ, hkj, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        · simp [φ, hki, hkj]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
    split_ifs with hj
    · rfl
    · rw [pderiv_eq_zero_of_notMem_vars hj, map_zero]
  have hev0 : ∀ P : MvPolynomial ι ℝ, eval 0 (aeval φ P) = eval x P := fun P ↦ by
    have h := comp_aeval_apply φ (aeval (0 : Fin 2 → ℝ)) P
    simp only [aeval_eq_eval] at h
    have hfun : (fun k : ι ↦ eval (0 : Fin 2 → ℝ) (φ k)) = x := by
      ext k
      by_cases hki : k = i
      · subst hki; simp [φ]
      · by_cases hkj : k = j
        · subst hkj; simp [φ, hki]
        · simp [φ, hki, hkj]
    rw [h, hfun]
  have hq0 : eval 0 q = eval x f := hev0 f
  have hq_i : eval 0 (pderiv 0 q) = eval x (pderiv i f) := by dsimp [q]; rw [hderiv0, hev0]
  have hq_j : eval 0 (pderiv 1 q) = eval x (pderiv j f) := by dsimp [q]; rw [hderiv1, hev0]
  have hq_ij : eval 0 (pderiv 0 (pderiv 1 q)) = eval x (pderiv i (pderiv j f)) := by
    dsimp [q]; rw [hderiv1, hderiv0, hev0]
  have hq_deg : ∀ (a : Fin 2) (u₀ : ι),
      (∀ k, (φ k).degreeOf a ≤ if k = u₀ then 1 else 0) → f.degreeOf u₀ ≤ 1 →
      q.degreeOf a ≤ 1 := fun a u₀ hφa hdu₀ ↦ by
    have hsum : q = ∑ m ∈ f.support, aeval φ (monomial m (f.coeff m)) := by
      dsimp [q]; conv_lhs => rw [← f.support_sum_monomial_coeff, map_sum]
    rw [hsum, degreeOf_eq_sup]
    refine Finset.sup_le fun u hu ↦ ?_
    obtain ⟨m, hm, hum⟩ := Finset.mem_biUnion.mp (support_sum hu)
    refine (monomial_le_degreeOf a hum).trans ?_
    rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
    refine (degreeOf_C_mul_le _ _ _).trans ?_
    have hmu₀ : m u₀ ≤ 1 := (monomial_le_degreeOf u₀ hm).trans hdu₀
    have hprod_deg : ∀ T : Finset ι,
        (∏ k ∈ T, φ k ^ m k).degreeOf a ≤ ∑ k ∈ T, if k = u₀ then m u₀ else 0 := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert k T hk ih =>
        rw [Finset.prod_insert hk, Finset.sum_insert hk]
        refine (degreeOf_mul_le a _ _).trans (Nat.add_le_add ?_ ih)
        refine (degreeOf_pow_le a (φ k) (m k)).trans ?_
        have h1 := Nat.mul_le_mul_left (m k) (hφa k)
        by_cases hku : k = u₀
        · subst hku; simpa using h1
        · simpa [hku] using h1
    refine (hprod_deg m.support).trans ?_
    rw [Finset.sum_ite_eq']; split_ifs <;> [exact hmu₀; exact Nat.zero_le 1]
  have hq_d0 : q.degreeOf 0 ≤ 1 := hq_deg 0 i (fun k ↦ by
    by_cases hki : k = i
    · subst hki; simp only [φ, ↓reduceIte]
      exact (degreeOf_add_le 0 _ _).trans (max_le (by simp) (by rw [degreeOf_X_self]))
    · rw [ite_eq_right hki]
      by_cases hkj : k = j
      · subst hkj; simp only [φ, hki, ↓reduceIte]
        exact (degreeOf_add_le 0 _ _).trans
          (max_le (by simp) (by rw [degreeOf_X_of_ne (by decide)]))
      · simp [φ, hki, hkj]) hdi
  have hq_d1 : q.degreeOf 1 ≤ 1 := hq_deg 1 j (fun k ↦ by
    by_cases hkj : k = j
    · subst hkj; simp only [φ, hij.symm, ↓reduceIte]
      exact (degreeOf_add_le 1 _ _).trans (max_le (by simp) (by rw [degreeOf_X_self]))
    · rw [ite_eq_right hkj]
      by_cases hki : k = i
      · subst hki; simp only [φ, ↓reduceIte]
        exact (degreeOf_add_le 1 _ _).trans
          (max_le (by simp) (by rw [degreeOf_X_of_ne (by decide)]))
      · simp [φ, hki, hkj]) hdj
  by_cases hq_zero : q = 0
  · have h1 : eval 0 q = 0 := by rw [hq_zero, map_zero]
    have h2 : eval 0 (pderiv 0 q) = 0 := by rw [hq_zero, map_zero, map_zero]
    rw [← hq0, ← hq_i, h1, h2, zero_mul, zero_mul]
  · set F_C : MvPolynomial ι ℂ := f.map (algebraMap ℝ ℂ)
    let G_C : MvPolynomial ι ℂ := aeval (fun k : ι ↦ X k + C (x k : ℂ)) F_C
    have hG_stab : G_C.IsHalfPlaneStable :=
      isHalfPlaneStable_iff_forall.mpr fun z hz ↦ by
        change eval z (aeval (fun k : ι ↦ X k + C (x k : ℂ)) F_C) ≠ 0
        rw [eval_aeval_shift_complex]
        exact hf.eval_ne_zero fun k ↦ by simpa using hz k
    let φ_C : ι → MvPolynomial (Fin 2) ℂ := fun k ↦ (φ k).map (algebraMap ℝ ℂ)
    have hq_map_eq : q.map (algebraMap ℝ ℂ) = aeval φ_C F_C :=
      map_aeval_eq_aeval_map_map _ φ f
    let ψ : Fin 2 → MvPolynomial (Fin 3) ℂ := fun m ↦ if m = 0 then X 0 else X 1
    let ρ : ι → Fin 3 := fun k ↦ if k = i then 0 else if k = j then 1 else 2
    have hren_stab : (MvPolynomial.rename ρ G_C).IsHalfPlaneStable := hG_stab.rename ρ
    have hspec_eq : MvPolynomial.coordSpecialize (2 : Fin 3) 0 (MvPolynomial.rename ρ G_C) =
        aeval ψ (aeval φ_C F_C) := by
      dsimp [G_C]
      induction F_C using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ h1 h2 => rw [map_add, map_add, map_add, h1, h2, map_add, map_add]
      | mul_X p k hp =>
        rw [map_mul, map_mul, map_mul, hp, map_mul, map_mul, aeval_X, aeval_X]
        congr 1
        have hc : MvPolynomial.coordSpecialize (2 : Fin 3) 0 (C (x k : ℂ)) = C (x k : ℂ) := by
          simp
        rw [map_add, rename_X, rename_C, map_add, hc]
        by_cases hki : k = i
        · subst hki
          simp [ρ, φ_C, φ, ψ, add_comm, coordSpecialize_X_of_ne (by decide : (0 : Fin 3) ≠ 2) 0]
        · by_cases hkj : k = j
          · subst hkj
            simp [ρ, φ_C, φ, ψ, hki, add_comm,
              coordSpecialize_X_of_ne (by decide : (1 : Fin 3) ≠ 2) 0]
          · simp [ρ, φ_C, φ, hki, hkj, coordSpecialize_X_self]
    have hψ_inj : Function.Injective (aeval (R := ℂ) ψ) := by
      intro P₁ P₂ h
      let π : Fin 3 → MvPolynomial (Fin 2) ℂ := fun t ↦
        match t with | 0 => X 0 | 1 => X 1 | 2 => 0
      have hleft : ∀ P : MvPolynomial (Fin 2) ℂ, aeval π (aeval ψ P) = P := fun P ↦ by
        induction P using MvPolynomial.induction_on with
        | C c => simp
        | add a b ha hb => rw [map_add, map_add, ha, hb]
        | mul_X a m ha =>
          rw [map_mul, map_mul, ha, aeval_X]
          fin_cases m <;> simp [ψ, π]
      have := congrArg (aeval π) h
      rwa [hleft, hleft] at this
    rcases hren_stab.coordSpecialize_eq_zero_or_isHalfPlaneStable (2 : Fin 3) (w := 0) (by simp)
      with h0 | hstab_spec
    · exfalso
      rw [hspec_eq, ← hq_map_eq] at h0
      have hq_C_zero : q.map (algebraMap ℝ ℂ) = 0 := hψ_inj (by simpa using h0)
      apply hq_zero; ext m
      have hc := congrArg (fun P : MvPolynomial (Fin 2) ℂ ↦ P.coeff m) hq_C_zero
      exact Complex.ofReal_eq_zero.mp (by simpa [coeff_map] using hc)
    · rw [hspec_eq, ← hq_map_eq] at hstab_spec
      have hG₂_stab : (q.map (algebraMap ℝ ℂ)).IsHalfPlaneStable :=
        isHalfPlaneStable_iff_forall.mpr fun z hz ↦ by
          let z₃ : Fin 3 → ℂ := fun t ↦ match t with | 0 => z 0 | 1 => z 1 | 2 => Complex.I
          have hz₃ : ∀ t : Fin 3, 0 < (z₃ t).im := fun t ↦ by
            fin_cases t <;> [exact hz 0; exact hz 1; simp [z₃]]
          have hev_z₃ : eval z₃ (aeval ψ (q.map (algebraMap ℝ ℂ))) =
              eval z (q.map (algebraMap ℝ ℂ)) := by
            have hb := comp_aeval_apply ψ (aeval z₃) (q.map (algebraMap ℝ ℂ))
            simp only [aeval_eq_eval] at hb
            have hfun : (fun m : Fin 2 ↦ eval z₃ (ψ m)) = z := by
              ext m; fin_cases m <;> simp [ψ, z₃]
            rw [hb, hfun]
          rw [← hev_z₃]; exact hstab_spec.eval_ne_zero hz₃
      have hq_exp := finTwo_multiAffine_expand q hq_d0 hq_d1
      rw [hq0, hq_i, hq_j, hq_ij] at hq_exp
      have hmap_exp : q.map (algebraMap ℝ ℂ) =
          C (eval x f : ℂ) + C (eval x (pderiv i f) : ℂ) * X 0 +
            C (eval x (pderiv j f) : ℂ) * X 1 +
            C (eval x (pderiv i (pderiv j f)) : ℂ) * X 0 * X 1 := by
        conv_lhs => rw [hq_exp]
        simp [map_add, map_mul]
      rw [hmap_exp] at hG₂_stab
      exact hG₂_stab.rayleigh_finTwo_coeff

end Rayleigh

/-! ### Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- **Strict Rayleigh inequality witness:** `f = X 0 + X 1 ∈ ℝ[X₀, X₁]` has half-plane stable
complexification and satisfies the strict Rayleigh inequality `0 < 1` at `0`. -/
theorem rayleigh_strict_witness_finTwo :
    let f : MvPolynomial (Fin 2) ℝ := X 0 + X 1
    (f.map (algebraMap ℝ ℂ)).IsHalfPlaneStable ∧
      eval 0 f * eval 0 (pderiv (0 : Fin 2) (pderiv (1 : Fin 2) f)) <
        eval 0 (pderiv (0 : Fin 2) f) * eval 0 (pderiv (1 : Fin 2) f) := by
  refine ⟨by simpa using isHalfPlaneStable_X_add_X_finTwo, ?_⟩
  have hp1 : pderiv (1 : Fin 2) (X 0 + X 1 : MvPolynomial (Fin 2) ℝ) = 1 := by
    rw [map_add, pderiv_X_of_ne (by decide), pderiv_X_self, zero_add]
  have hp0 : pderiv (0 : Fin 2) (X 0 + X 1 : MvPolynomial (Fin 2) ℝ) = 1 := by
    rw [map_add, pderiv_X_self, pderiv_X_of_ne (by decide), add_zero]
  rw [hp1, hp0]; simp

/-- **Rayleigh instability certificate:** `f = 1 + X 0 * X 1 ∈ ℝ[X₀, X₁]` is multi-affine with
nonnegative coefficients, yet violates the Rayleigh inequality at `0` (`0 < 1`), certifying via
`IsHalfPlaneStable.rayleigh_eval_le` that its complexification is not half-plane stable. -/
theorem not_isHalfPlaneStable_rayleigh_witness_finTwo :
    let f : MvPolynomial (Fin 2) ℝ := 1 + X 0 * X 1
    eval 0 (pderiv (0 : Fin 2) f) * eval 0 (pderiv (1 : Fin 2) f) <
        eval 0 f * eval 0 (pderiv (0 : Fin 2) (pderiv (1 : Fin 2) f)) ∧
      ¬ (f.map (algebraMap ℝ ℂ)).IsHalfPlaneStable := by
  set f : MvPolynomial (Fin 2) ℝ := 1 + X 0 * X 1
  have hp0 : pderiv (0 : Fin 2) f = X 1 := by
    dsimp [f]
    rw [map_add, pderiv_one, zero_add, pderiv_mul, pderiv_X_self,
      pderiv_X_of_ne (by decide), mul_zero, add_zero, one_mul]
  have hp1 : pderiv (1 : Fin 2) f = X 0 := by
    dsimp [f]
    rw [map_add, pderiv_one, zero_add, pderiv_mul, pderiv_X_of_ne (by decide),
      pderiv_X_self, zero_mul, zero_add, mul_one]
  have hstrict : eval 0 (pderiv (0 : Fin 2) f) * eval 0 (pderiv (1 : Fin 2) f) <
      eval 0 f * eval 0 (pderiv (0 : Fin 2) (pderiv (1 : Fin 2) f)) := by
    rw [hp0, hp1, pderiv_X_self]; simp [f]
  refine ⟨hstrict, fun hstab ↦ ?_⟩
  have hd0 : f.degreeOf 0 ≤ 1 := by
    dsimp [f]
    refine (degreeOf_add_le 0 _ _).trans (max_le (by simp) ?_)
    exact (degreeOf_mul_le 0 _ _).trans (by rw [degreeOf_X_self, degreeOf_X_of_ne (by decide)])
  have hd1 : f.degreeOf 1 ≤ 1 := by
    dsimp [f]
    refine (degreeOf_add_le 1 _ _).trans (max_le (by simp) ?_)
    exact (degreeOf_mul_le 1 _ _).trans (by rw [degreeOf_X_of_ne (by decide), degreeOf_X_self])
  linarith [hstab.rayleigh_eval_le (by decide : (0 : Fin 2) ≠ 1) hd0 hd1 0]

end Witnesses

end MvPolynomial
