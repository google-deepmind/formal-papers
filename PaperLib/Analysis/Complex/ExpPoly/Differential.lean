module

public import PaperLib.Analysis.Complex.ExpPoly.NormalForm
public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Complex Exponential Polynomials: Differential, Scaling, and Algebraic Stability

This module establishes the stability of canonical normalized representations, exact exponential
orders, frequency sets, and multipliers under differentiation, iterated differentiation,
nonzero linear rescalings `z ↦ f (a * z)`, and ring operations, and proves the
non-representability of higher exponential primitives including the complex error function.

## Main declarations

* `Complex.expPolyCanonRepr_const_mul_apply`, `Complex.expPolyCanonRepr_add`,
  `Complex.expPolyCanonRepr_neg`, `Complex.expPolyCanonRepr_sub`,
  `Complex.expPolyCanonRepr_deriv_apply`, `Complex.expPolyCanonRepr_comp_mul_zero_apply`:
  algebraic, differential, and scaling laws for `Complex.expPolyCanonRepr`.
* `Complex.exactExpOrder_const_mul`, `Complex.exactExpOrder_comp_mul_zero`,
  `Complex.exactExpOrder_deriv_eq`, `Complex.exactExpOrder_iterate_deriv_eq`: invariance of
  exact exponential order.
* `Complex.expFreqSet_deriv`, `Complex.expMultiplier_deriv_zero`,
  `Complex.expMultiplier_deriv_of_mem`, `Complex.expMultiplier_deriv_ne_zero`,
  `Complex.conjExpFreqSet_deriv_eq_iff`, `Complex.zero_mem_conjExpFreqSet_and_notMem_deriv`:
  derivative stability of frequency sets and multipliers.
* `Complex.expFreqSet_const_mul`, `Complex.expMultiplier_const_mul`,
  `Complex.conjExpFreqSet_const_mul`, `Complex.expFreqSet_comp_mul_zero`,
  `Complex.expMultiplier_comp_mul_zero`, `Complex.expFreqSet_add_subset`,
  `Complex.expFreqSet_mul_subset`: scaling and algebraic frequency/multiplier rules.
* `Complex.not_isExpPoly_of_hasDerivAt_cexp_poly`,
  `Complex.not_isExpPoly_of_deriv_eq_erf_integrand`: non-representability of higher exponential
  primitives and the complex error function.

## References

* Janne Heittokangas, Katsuya Ishizaki, Kazuya Tohge, Zhi-Tao Wen, *Dual exponential polynomials
  and a problem of Ozawa*, arXiv:2101.12473 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Function Polynomial Set

namespace Complex

/-! ### Canonical Representation under Algebraic, Differential, and Scaling Operations -/

/-- Pointwise linearity of `Complex.expPolyCanonRepr` under constant scalar multiplication. -/
theorem expPolyCanonRepr_const_mul_apply (f : ℂ → ℂ) (c : ℂ) (Q : ℂ[X]) :
    expPolyCanonRepr (fun z ↦ c * f z) Q = Polynomial.C c * expPolyCanonRepr f Q := by
  classical
  rcases eq_or_ne c 0 with rfl | hc
  · have h0 : (fun z : ℂ ↦ (0 : ℂ) * f z) = 0 := funext fun _ ↦ zero_mul _
    rw [h0]
    simp
  · by_cases hf : IsExpPoly f
    · let R : ℂ[X] →₀ ℂ[X] :=
        Finsupp.mapRange (Polynomial.C c * ·) (mul_zero _) (expPolyCanonRepr f)
      have hR_supp : R.support = (expPolyCanonRepr f).support := by
        ext T
        simp [R, hc]
      have hR_eq : expPolyCanonRepr (fun z ↦ c * f z) = R := by
        refine expPolyCanonRepr_eq_of_sum_eq (fun T hT ↦ ?_) (fun z ↦ ?_)
        · rw [hR_supp] at hT
          exact eval_zero_of_mem_support_expPolyCanonRepr hT
        · rw [hR_supp, ← sum_expPolyCanonRepr hf z, Finset.mul_sum]
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          simp [R, mul_assoc]
      rw [hR_eq]
      simp [R]
    · have hcf : ¬ IsExpPoly (fun z ↦ c * f z) := fun h ↦ hf <| by
        have heq : f = fun z ↦ c⁻¹ * (c * f z) := funext fun z ↦ by field_simp [hc]
        rw [heq]
        exact h.const_mul c⁻¹
      simp [hf, hcf]

/-- Canonical representation of a sum of exponential polynomials. -/
theorem expPolyCanonRepr_add {f g : ℂ → ℂ} (hf : IsExpPoly f) (hg : IsExpPoly g) :
    expPolyCanonRepr (fun z ↦ f z + g z) = expPolyCanonRepr f + expPolyCanonRepr g := by
  classical
  let R : ℂ[X] →₀ ℂ[X] := expPolyCanonRepr f + expPolyCanonRepr g
  refine expPolyCanonRepr_eq_of_sum_eq (fun Q hQ ↦ ?_) (fun z ↦ ?_)
  · rcases Finset.mem_union.mp (Finsupp.support_add hQ) with h1 | h2
    · exact eval_zero_of_mem_support_expPolyCanonRepr h1
    · exact eval_zero_of_mem_support_expPolyCanonRepr h2
  · change _ = R.sum fun Q A ↦ A.eval z * Complex.exp (Q.eval z)
    rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_mul])]
    exact congrArg₂ (· + ·) (sum_expPolyCanonRepr hf z).symm (sum_expPolyCanonRepr hg z).symm

/-- Canonical representation of the negation of an exponential polynomial. -/
theorem expPolyCanonRepr_neg (f : ℂ → ℂ) :
    expPolyCanonRepr (fun z ↦ -f z) = -expPolyCanonRepr f := by
  refine Finsupp.ext fun Q ↦ ?_
  simpa using expPolyCanonRepr_const_mul_apply f (-1) Q

/-- Canonical representation of a difference of exponential polynomials. -/
theorem expPolyCanonRepr_sub {f g : ℂ → ℂ} (hf : IsExpPoly f) (hg : IsExpPoly g) :
    expPolyCanonRepr (fun z ↦ f z - g z) = expPolyCanonRepr f - expPolyCanonRepr g := by
  simp_rw [sub_eq_add_neg]
  rw [expPolyCanonRepr_add hf hg.neg, expPolyCanonRepr_neg g]

private lemma poly_derivative_add_mul_ne_zero {A Q : ℂ[X]} (hA : A ≠ 0) (hQ0 : Q.eval 0 = 0)
    (hQ : Q ≠ 0) : A.derivative + A * Q.derivative ≠ 0 := by
  have hQ_deg : 1 ≤ Q.natDegree := by
    by_contra! h0
    have hd0 : Q.natDegree = 0 := by omega
    exact hQ (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd0,
      Polynomial.coeff_zero_eq_eval_zero, hQ0, map_zero])
  have hQd_ne : Q.derivative ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p : ℂ[X] ↦ p.coeff (Q.natDegree - 1)) h0
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hcoeff
    have hlc : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
    have hnat : ((Q.natDegree - 1 : ℕ) : ℂ) + 1 ≠ 0 := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel hQ_deg]
      exact Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.sub_add_cancel hQ_deg] at hcoeff
    exact mul_ne_zero hlc hnat hcoeff
  intro heq
  have hdeg_mul : A.natDegree ≤ (A * Q.derivative).natDegree := by
    rw [Polynomial.natDegree_mul hA hQd_ne]
    omega
  rcases eq_or_ne A.natDegree 0 with hA0 | hA_pos
  · have hAd : A.derivative = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hA0, Polynomial.derivative_C]
    rw [hAd, zero_add] at heq
    exact mul_ne_zero hA hQd_ne heq
  · have hlt : A.derivative.natDegree < (A * Q.derivative).natDegree :=
      (Polynomial.natDegree_derivative_lt hA_pos).trans_le hdeg_mul
    have hdeg := Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt
    rw [heq, Polynomial.natDegree_zero] at hdeg
    omega

/-- Pointwise canonical representation of the derivative of an exponential polynomial. -/
theorem expPolyCanonRepr_deriv_apply {f : ℂ → ℂ} (hf : IsExpPoly f) (Q : ℂ[X]) :
    expPolyCanonRepr (deriv f) Q =
      (expPolyCanonRepr f Q).derivative + expPolyCanonRepr f Q * Q.derivative := by
  classical
  let R := expPolyCanonRepr f
  let R' : ℂ[X] →₀ ℂ[X] := ∑ T ∈ R.support,
    Finsupp.single T ((R T).derivative + R T * T.derivative)
  have hR'_apply : ∀ T : ℂ[X], R' T = (R T).derivative + R T * T.derivative := fun T ↦ by
    simp only [R', sum_apply, Finsupp.single_apply]
    by_cases hT : T ∈ R.support
    · rw [Finset.sum_eq_single T (fun U _ hUT ↦ ite_eq_right hUT.symm)
        (fun hnot ↦ absurd hT hnot), ite_eq_left rfl]
    · have hR0 : R T = 0 := Finsupp.notMem_support_iff.mp hT
      rw [Finset.sum_eq_zero (fun U hU ↦ by simp [show T ≠ U from fun h ↦ hT (h.symm ▸ hU)]), hR0]
      simp
  have hR'_supp : R'.support ⊆ R.support := by
    intro T hT
    have hsupp := Finsupp.support_finsetSum (f := fun U ↦ Finsupp.single U
      ((R U).derivative + R U * U.derivative)) (s := R.support) hT
    obtain ⟨U, hUR, hTU⟩ := Finset.mem_biUnion.mp hsupp
    rwa [Finset.mem_singleton.mp (Finsupp.support_single_subset hTU)]
  have hR'_eq : expPolyCanonRepr (deriv f) = R' := by
    refine expPolyCanonRepr_eq_of_sum_eq (fun T hT ↦
      eval_zero_of_mem_support_expPolyCanonRepr (hR'_supp hT)) (fun z ↦ ?_)
    have hderiv_sum : deriv f z = ∑ T ∈ R.support,
        ((R T).derivative + R T * T.derivative).eval z * Complex.exp (T.eval z) := by
      have hhas : HasDerivAt (fun w ↦ ∑ T ∈ R.support, (R T).eval w * Complex.exp (T.eval w))
          (∑ T ∈ R.support,
            ((R T).derivative + R T * T.derivative).eval z * Complex.exp (T.eval z)) z := by
        refine HasDerivAt.fun_sum fun T _ ↦ ?_
        convert (R T).hasDerivAt z |>.mul (T.hasDerivAt z).cexp using 1
        simp only [Polynomial.eval_add, Polynomial.eval_mul]
        ring
      have hfun : (fun w ↦ ∑ T ∈ R.support, (R T).eval w * Complex.exp (T.eval w)) = f :=
        funext (sum_expPolyCanonRepr hf)
      rw [hfun] at hhas
      exact hhas.deriv
    have hsum_R' : ∑ T ∈ R.support,
        ((R T).derivative + R T * T.derivative).eval z * Complex.exp (T.eval z) =
        ∑ T ∈ R.support, (R' T).eval z * Complex.exp (T.eval z) :=
      Finset.sum_congr rfl fun T _ ↦ by rw [hR'_apply T]
    rw [hderiv_sum, hsum_R']
    refine (Finset.sum_subset hR'_supp fun T _ hTnot ↦ ?_).symm
    have h0 : R' T = 0 := Finsupp.notMem_support_iff.mp hTnot
    rw [h0, Polynomial.eval_zero, zero_mul]
  rw [hR'_eq, hR'_apply]

/-- A nonzero exponent polynomial `Q ≠ 0` lies in the canonical support of `deriv f` if and only
if it lies in the canonical support of `f`. -/
theorem mem_support_expPolyCanonRepr_deriv_iff {f : ℂ → ℂ} (hf : IsExpPoly f) {Q : ℂ[X]}
    (hQ : Q ≠ 0) :
    Q ∈ (expPolyCanonRepr (deriv f)).support ↔ Q ∈ (expPolyCanonRepr f).support := by
  simp only [Finsupp.mem_support_iff, ne_eq, expPolyCanonRepr_deriv_apply hf Q]
  constructor
  · intro hne h0
    apply hne
    simp [h0]
  · intro hA
    exact poly_derivative_add_mul_ne_zero hA (eval_zero_of_mem_support_expPolyCanonRepr
      (Finsupp.mem_support_iff.mpr hA)) hQ

private lemma coeff_comp_C_mul_X (P : ℂ[X]) (a : ℂ) (n : ℕ) :
    (P.comp (Polynomial.C a * Polynomial.X)).coeff n = P.coeff n * a ^ n := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.add_comp, hp, hq, add_mul]
  | monomial k c =>
    simp only [Polynomial.monomial_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc,
      ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
    by_cases h : k = n
    · subst h; simp
    · simp [Ne.symm h]

private lemma comp_C_mul_X_cancel {a : ℂ} (ha : a ≠ 0) (P : ℂ[X]) :
    (P.comp (Polynomial.C a * Polynomial.X)).comp (Polynomial.C a⁻¹ * Polynomial.X) = P := by
  rw [Polynomial.comp_assoc]
  have hid : (Polynomial.C a * Polynomial.X).comp (Polynomial.C a⁻¹ * Polynomial.X) =
      Polynomial.X := by
    simp [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc,
      ← Polynomial.C_mul, ha]
  rw [hid, Polynomial.comp_X]

private lemma comp_C_mul_X_injective {a : ℂ} (ha : a ≠ 0) :
    Function.Injective fun P : ℂ[X] ↦ P.comp (Polynomial.C a * Polynomial.X) := by
  intro P Q h
  have := congrArg (fun R : ℂ[X] ↦ R.comp (Polynomial.C a⁻¹ * Polynomial.X)) h
  simpa [comp_C_mul_X_cancel ha] using this

private lemma natDegree_comp_C_mul_X {a : ℂ} (ha : a ≠ 0) (P : ℂ[X]) :
    (P.comp (Polynomial.C a * Polynomial.X)).natDegree = P.natDegree := by
  refine le_antisymm ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [coeff_comp_C_mul_X, Polynomial.coeff_eq_zero_of_natDegree_lt hn, zero_mul]
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    have h0 := Polynomial.coeff_eq_zero_of_natDegree_lt hn
    rw [coeff_comp_C_mul_X, mul_eq_zero] at h0
    exact h0.resolve_right (pow_ne_zero n ha)

/-- Canonical representation under nonzero linear rescaling `z ↦ f (a * z)`. -/
theorem expPolyCanonRepr_comp_mul_zero_apply (f : ℂ → ℂ) {a : ℂ} (ha : a ≠ 0) (Q : ℂ[X]) :
    expPolyCanonRepr (fun z ↦ f (a * z)) (Q.comp (Polynomial.C a * Polynomial.X)) =
      (expPolyCanonRepr f Q).comp (Polynomial.C a * Polynomial.X) := by
  classical
  by_cases hf : IsExpPoly f
  · let R := expPolyCanonRepr f
    let σ : ℂ[X] → ℂ[X] := fun P ↦ P.comp (Polynomial.C a * Polynomial.X)
    let R' : ℂ[X] →₀ ℂ[X] := ∑ T ∈ R.support, Finsupp.single (σ T) (σ (R T))
    have hR'_apply : ∀ T : ℂ[X], R' (σ T) = σ (R T) := fun T ↦ by
      simp only [R', sum_apply, Finsupp.single_apply]
      by_cases hT : T ∈ R.support
      · rw [Finset.sum_eq_single T
          (fun U _ hUT ↦ ite_eq_right (fun h ↦ hUT (comp_C_mul_X_injective ha h.symm)))
          (fun hnot ↦ absurd hT hnot), ite_eq_left rfl]
      · have hR0 : R T = 0 := Finsupp.notMem_support_iff.mp hT
        rw [Finset.sum_eq_zero (fun U hU ↦ by
          simp [show σ T ≠ σ U from fun h ↦ hT ((comp_C_mul_X_injective ha h).symm ▸ hU)]), hR0]
        dsimp only [σ]
        rw [Polynomial.zero_comp]
    have hR'_supp : R'.support = R.support.image σ := by
      ext U
      rw [Finsupp.mem_support_iff, Finset.mem_image]
      constructor
      · intro hU
        have hsupp := Finsupp.support_finsetSum (f := fun T ↦ Finsupp.single (σ T) (σ (R T)))
          (s := R.support) (Finsupp.mem_support_iff.mpr hU)
        obtain ⟨T, hTR, hTU⟩ := Finset.mem_biUnion.mp hsupp
        exact ⟨T, hTR, (Finset.mem_singleton.mp (Finsupp.support_single_subset hTU)).symm⟩
      · rintro ⟨T, hTR, rfl⟩
        rw [hR'_apply T]
        intro h0
        have hRT0 : R T = 0 := by
          have := congrArg (fun P : ℂ[X] ↦ P.comp (Polynomial.C a⁻¹ * Polynomial.X)) h0
          simpa [σ, comp_C_mul_X_cancel ha] using this
        exact (Finsupp.mem_support_iff.mp hTR) hRT0
    have hR'_eq : expPolyCanonRepr (fun z ↦ f (a * z)) = R' := by
      refine expPolyCanonRepr_eq_of_sum_eq (fun U hU ↦ ?_) (fun z ↦ ?_)
      · rw [hR'_supp] at hU
        obtain ⟨T, hTR, rfl⟩ := Finset.mem_image.mp hU
        simpa [σ] using eval_zero_of_mem_support_expPolyCanonRepr hTR
      · rw [hR'_supp, Finset.sum_image (fun T₁ _ T₂ _ h ↦ comp_C_mul_X_injective ha h),
          ← sum_expPolyCanonRepr hf (a * z)]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        rw [hR'_apply T]
        simp only [σ, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        rfl
    rw [hR'_eq]
    exact hR'_apply Q
  · have hfa : ¬ IsExpPoly (fun z ↦ f (a * z)) := fun h ↦ hf <| by
      have heq : f = fun z ↦ (fun w ↦ f (a * w)) (a⁻¹ * z + 0) :=
        funext fun z ↦ by simp [mul_inv_cancel_left₀ ha]
      rw [heq]
      exact h.comp_affine a⁻¹ 0
    simp [hf, hfa]

private lemma support_expPolyCanonRepr_comp_mul_zero (f : ℂ → ℂ) {a : ℂ} (ha : a ≠ 0) :
    (expPolyCanonRepr (fun z ↦ f (a * z))).support =
      (expPolyCanonRepr f).support.image fun P ↦ P.comp (Polynomial.C a * Polynomial.X) := by
  classical
  ext U
  rw [Finset.mem_image, Finsupp.mem_support_iff]
  constructor
  · intro hU
    have hsub : U = (U.comp (Polynomial.C a⁻¹ * Polynomial.X)).comp
        (Polynomial.C a * Polynomial.X) := by
      rw [Polynomial.comp_assoc]
      have hid : (Polynomial.C a⁻¹ * Polynomial.X).comp (Polynomial.C a * Polynomial.X) =
          Polynomial.X := by
        simp [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc,
          ← Polynomial.C_mul, ha]
      rw [hid, Polynomial.comp_X]
    refine ⟨U.comp (Polynomial.C a⁻¹ * Polynomial.X), ?_, hsub.symm⟩
    rw [Finsupp.mem_support_iff]
    intro h0
    apply hU
    rw [hsub, expPolyCanonRepr_comp_mul_zero_apply f ha, h0, Polynomial.zero_comp]
  · rintro ⟨Q, hQ, rfl⟩
    rw [expPolyCanonRepr_comp_mul_zero_apply f ha]
    intro h0
    have hQ0 : expPolyCanonRepr f Q = 0 := by
      have := congrArg (fun P : ℂ[X] ↦ P.comp (Polynomial.C a⁻¹ * Polynomial.X)) h0
      simpa [comp_C_mul_X_cancel ha] using this
    exact (Finsupp.mem_support_iff.mp hQ) hQ0

/-! ### Exact Order Invariance and Derivative Stability -/

/-- Exact exponential order is invariant under multiplication by a nonzero constant. -/
theorem exactExpOrder_const_mul (f : ℂ → ℂ) {c : ℂ} (hc : c ≠ 0) :
    exactExpOrder (fun z ↦ c * f z) = exactExpOrder f := by
  have hsupp : (expPolyCanonRepr (fun z ↦ c * f z)).support = (expPolyCanonRepr f).support := by
    ext Q
    simp [Finsupp.mem_support_iff, expPolyCanonRepr_const_mul_apply, hc]
  rw [exactExpOrder_def, exactExpOrder_def, hsupp]

/-- Exact exponential order is invariant under nonzero linear rescaling `z ↦ f (a * z)`. -/
theorem exactExpOrder_comp_mul_zero (f : ℂ → ℂ) {a : ℂ} (ha : a ≠ 0) :
    exactExpOrder (fun z ↦ f (a * z)) = exactExpOrder f := by
  classical
  rw [exactExpOrder_def, exactExpOrder_def, support_expPolyCanonRepr_comp_mul_zero f ha,
    Finset.sup_image]
  exact Finset.sup_congr rfl fun Q _ ↦ natDegree_comp_C_mul_X ha Q

/-- Differentiation preserves the exact exponential order of every exponential polynomial. -/
theorem exactExpOrder_deriv_eq {f : ℂ → ℂ} (hf : IsExpPoly f) :
    exactExpOrder (deriv f) = exactExpOrder f := by
  refine le_antisymm ?_ ?_
  · exact exactExpOrder_le_of_isExpPolyOfOrderLe (isExpPolyOfOrderLe_exactExpOrder hf).deriv
  · rw [exactExpOrder_def, Finset.sup_le_iff]
    intro Q hQ
    rcases eq_or_ne Q 0 with rfl | hQ0
    · simp
    · exact Finset.le_sup ((mem_support_expPolyCanonRepr_deriv_iff hf hQ0).mpr hQ)

/-- Iterated differentiation preserves the exact exponential order of an exponential polynomial. -/
theorem exactExpOrder_iterate_deriv_eq {f : ℂ → ℂ} (hf : IsExpPoly f) (k : ℕ) :
    exactExpOrder (deriv^[k] f) = exactExpOrder f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk : IsExpPoly (deriv^[k] f) := by
      have heq : deriv^[k] f = iteratedDeriv k f := iteratedDeriv_eq_iterate.symm
      rw [heq]
      exact hf.iteratedDeriv k
    rw [Function.iterate_succ_apply', exactExpOrder_deriv_eq hk, ih]

private lemma isExpPolyOfOrderLe_deriv_add_mul {q : ℕ} {F : ℂ → ℂ}
    (hF : IsExpPolyOfOrderLe (q - 1) F) (w : ℂ) :
    IsExpPolyOfOrderLe (q - 1)
      (fun z ↦ deriv F z + (q : ℂ) * w * z ^ (q - 1) * F z) := by
  refine hF.deriv.add ?_
  have hpoly : IsExpPolyOfOrderLe (q - 1) (fun z ↦ (q : ℂ) * w * z ^ (q - 1)) :=
    (isExpPolyOfOrderLe_polynomial_eval (q - 1)
      (Polynomial.C ((q : ℂ) * w) * Polynomial.X ^ (q - 1))).congr
      fun z ↦ by simp [mul_assoc]
  exact hpoly.mul hF

private lemma deriv_mul_cexp_add_ne_zero {q : ℕ} (hq : 1 ≤ q) {F : ℂ → ℂ}
    (hF : IsExpPolyOfOrderLe (q - 1) F) (hF_ne : F ≠ 0) {w : ℂ} (hw : w ≠ 0) :
    (fun z ↦ deriv F z + (q : ℂ) * w * z ^ (q - 1) * F z) ≠ 0 := by
  intro h0
  let g : ℂ → ℂ := fun z ↦ F z * Complex.exp (w * z ^ q)
  have hg_deriv : ∀ z : ℂ, HasDerivAt g 0 z := fun z ↦ by
    have hdF : HasDerivAt F (deriv F z) z := hF.differentiable.differentiableAt.hasDerivAt
    have hdexp : HasDerivAt (fun x ↦ Complex.exp (w * x ^ q))
        (((q : ℂ) * w * z ^ (q - 1)) * Complex.exp (w * z ^ q)) z := by
      have hp := (hasDerivAt_pow q z).const_mul w
      have hmul : w * ((q : ℂ) * z ^ (q - 1)) = (q : ℂ) * w * z ^ (q - 1) := by ring
      rw [hmul] at hp
      simpa [mul_comm] using hp.cexp
    have hmul := hdF.mul hdexp
    have hval : deriv F z * Complex.exp (w * z ^ q) +
        F z * ((q : ℂ) * w * z ^ (q - 1) * Complex.exp (w * z ^ q)) = 0 := by
      calc deriv F z * Complex.exp (w * z ^ q) +
              F z * ((q : ℂ) * w * z ^ (q - 1) * Complex.exp (w * z ^ q))
          = (deriv F z + (q : ℂ) * w * z ^ (q - 1) * F z) * Complex.exp (w * z ^ q) := by ring
        _ = 0 * Complex.exp (w * z ^ q) := by rw [congr_fun h0 z]; rfl
        _ = 0 := zero_mul _
    rwa [hval] at hmul
  have hg_const : ∀ z : ℂ, g z = g 0 := fun z ↦
    is_const_of_deriv_eq_zero (fun x ↦ (hg_deriv x).differentiableAt)
      (fun x ↦ (hg_deriv x).deriv) z 0
  have hzero := eq_zero_of_add_sum_mul_cexp_eq_zero hq (W := {w}) (F := fun _ ↦ F)
    (by simp [hw.symm]) (isExpPolyOfOrderLe_polynomial_eval (q - 1) (Polynomial.C (-g 0)))
    (fun _ _ ↦ hF)
    (fun z ↦ by
      rw [Finset.sum_singleton]
      simp [g, hg_const z])
  exact hF_ne (hzero.2 w (Finset.mem_singleton_self w))

private lemma deriv_expPoly_decomposition {q : ℕ} (hq : 1 ≤ q) {f : ℂ → ℂ}
    (hf : IsExpPolyOfOrderLe q f) :
    expFreqSet q (deriv f) = expFreqSet q f ∧
      expMultiplier q (deriv f) 0 = deriv (expMultiplier q f 0) ∧
      ∀ w ∈ expFreqSet q f, expMultiplier q (deriv f) w =
        fun z ↦ deriv (expMultiplier q f w) z +
          (q : ℂ) * w * z ^ (q - 1) * expMultiplier q f w z := by
  let F₀ := expMultiplier q f 0
  let F := expMultiplier q f
  let W := expFreqSet q f
  let G₀ := deriv F₀
  let G : ℂ → ℂ → ℂ := fun w z ↦ deriv (F w) z + (q : ℂ) * w * z ^ (q - 1) * F w z
  have hF₀_ep : IsExpPolyOfOrderLe (q - 1) F₀ := isExpPolyOfOrderLe_expMultiplier hq hf 0
  have hF_ep : ∀ w ∈ W, IsExpPolyOfOrderLe (q - 1) (F w) :=
    fun w _ ↦ isExpPolyOfOrderLe_expMultiplier hq hf w
  have hG₀_ep : IsExpPolyOfOrderLe (q - 1) G₀ := hF₀_ep.deriv
  have hG_ep : ∀ w ∈ W, IsExpPolyOfOrderLe (q - 1) (G w) :=
    fun w hw ↦ isExpPolyOfOrderLe_deriv_add_mul (hF_ep w hw) w
  have hG_ne : ∀ w ∈ W, G w ≠ 0 := fun w hw ↦ by
    have hmem := (mem_expFreqSet_iff hq).mp hw
    exact deriv_mul_cexp_add_ne_zero hq (hF_ep w hw) hmem.2 hmem.1
  have hderiv_eq : ∀ z : ℂ,
      deriv f z = G₀ z + ∑ w ∈ W, G w z * Complex.exp (w * z ^ q) := fun z ↦ by
    have hsum_fn : F₀ + (fun x ↦ ∑ w ∈ W, F w x * Complex.exp (w * x ^ q)) = f :=
      funext (sum_expMultiplier_mul_cexp q hf.isExpPoly)
    have hd0 : HasDerivAt F₀ (G₀ z) z := hF₀_ep.differentiable.differentiableAt.hasDerivAt
    have hdw : HasDerivAt (fun x ↦ ∑ w ∈ W, F w x * Complex.exp (w * x ^ q))
        (∑ w ∈ W, G w z * Complex.exp (w * z ^ q)) z := by
      refine HasDerivAt.fun_sum fun w hw ↦ ?_
      have hdF : HasDerivAt (F w) (deriv (F w) z) z :=
        (hF_ep w hw).differentiable.differentiableAt.hasDerivAt
      have hdexp : HasDerivAt (fun x ↦ Complex.exp (w * x ^ q))
          (((q : ℂ) * w * z ^ (q - 1)) * Complex.exp (w * z ^ q)) z := by
        have hp := (hasDerivAt_pow q z).const_mul w
        have hmul : w * ((q : ℂ) * z ^ (q - 1)) = (q : ℂ) * w * z ^ (q - 1) := by ring
        rw [hmul] at hp
        simpa [mul_comm] using hp.cexp
      convert hdF.mul hdexp using 1
      dsimp only [G]
      ring
    have htot := hd0.add hdw
    rw [hsum_fn] at htot
    exact htot.deriv
  rcases eq_zero_and_expFreqSet_eq_of_sum_eq hq (zero_notMem_expFreqSet q f) hG₀_ep hG_ep hG_ne
    hderiv_eq with ⟨_, hW_eq, h0_eq, hGw_eq, _⟩
  exact ⟨hW_eq, h0_eq, hGw_eq⟩

/-- Derivative stability of `expFreqSet`: for `1 ≤ q` and `f ∈ Exp_q`,
`expFreqSet q (deriv f) = expFreqSet q f`. -/
theorem expFreqSet_deriv {q : ℕ} (hq : 1 ≤ q) {f : ℂ → ℂ} (hf : IsExpPolyOfOrderLe q f) :
    expFreqSet q (deriv f) = expFreqSet q f :=
  (deriv_expPoly_decomposition hq hf).1

/-- Iterated derivative stability of `expFreqSet`: for `1 ≤ q` and `f ∈ Exp_q`,
`expFreqSet q (deriv^[k] f) = expFreqSet q f`. -/
theorem expFreqSet_iterate_deriv {q : ℕ} (hq : 1 ≤ q) {f : ℂ → ℂ} (hf : IsExpPolyOfOrderLe q f)
    (k : ℕ) : expFreqSet q (deriv^[k] f) = expFreqSet q f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk : IsExpPolyOfOrderLe q (deriv^[k] f) := by
      have heq : deriv^[k] f = iteratedDeriv k f := iteratedDeriv_eq_iterate.symm
      rw [heq]
      exact hf.iteratedDeriv k
    rw [Function.iterate_succ_apply', expFreqSet_deriv hq hk, ih]

/-- Derivative stability of the degree-`0` multiplier: for `1 ≤ q` and `f ∈ Exp_q`,
`expMultiplier q (deriv f) 0 = deriv (expMultiplier q f 0)`. -/
theorem expMultiplier_deriv_zero {q : ℕ} (hq : 1 ≤ q) {f : ℂ → ℂ} (hf : IsExpPolyOfOrderLe q f) :
    expMultiplier q (deriv f) 0 = deriv (expMultiplier q f 0) :=
  (deriv_expPoly_decomposition hq hf).2.1

/-- Iterated derivative stability of the degree-`0` multiplier. -/
theorem expMultiplier_iterate_deriv_zero {q : ℕ} (hq : 1 ≤ q) {f : ℂ → ℂ}
    (hf : IsExpPolyOfOrderLe q f) (k : ℕ) :
    expMultiplier q (deriv^[k] f) 0 = deriv^[k] (expMultiplier q f 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk : IsExpPolyOfOrderLe q (deriv^[k] f) := by
      have heq : deriv^[k] f = iteratedDeriv k f := iteratedDeriv_eq_iterate.symm
      rw [heq]
      exact hf.iteratedDeriv k
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      expMultiplier_deriv_zero hq hk, ih]

/-- Derivative stability of nonzero-frequency multipliers: for `1 ≤ q`, `f ∈ Exp_q`, and
`w ∈ expFreqSet q f`, `expMultiplier q (deriv f) w z = deriv (expMultiplier q f w) z +
q * w * z ^ (q - 1) * expMultiplier q f w z`. -/
theorem expMultiplier_deriv_of_mem {q : ℕ} (hq : 1 ≤ q) {f : ℂ → ℂ} (hf : IsExpPolyOfOrderLe q f)
    {w : ℂ} (hw : w ∈ expFreqSet q f) :
    expMultiplier q (deriv f) w =
      fun z ↦ deriv (expMultiplier q f w) z + (q : ℂ) * w * z ^ (q - 1) * expMultiplier q f w z :=
  (deriv_expPoly_decomposition hq hf).2.2 w hw

/-- Every nonzero-frequency multiplier of `deriv f` remains nonzero when `w ∈ expFreqSet q f`. -/
theorem expMultiplier_deriv_ne_zero {q : ℕ} (hq : 1 ≤ q) {f : ℂ → ℂ} (hf : IsExpPolyOfOrderLe q f)
    {w : ℂ} (hw : w ∈ expFreqSet q f) : expMultiplier q (deriv f) w ≠ 0 := by
  rw [← expFreqSet_deriv hq hf] at hw
  exact ((mem_expFreqSet_iff hq).mp hw).2

/-- Characterization of when differentiation preserves `conjExpFreqSet q f`. -/
theorem conjExpFreqSet_deriv_eq_iff {q : ℕ} (hq : 1 ≤ q) {f : ℂ → ℂ}
    (hf : IsExpPolyOfOrderLe q f) :
    conjExpFreqSet q (deriv f) = conjExpFreqSet q f ↔
      expMultiplier q f 0 = 0 ∨ deriv (expMultiplier q f 0) ≠ 0 := by
  have hfreq : (expFreqSet q (deriv f)).image star = (expFreqSet q f).image star := by
    rw [expFreqSet_deriv hq hf]
  rw [conjExpFreqSet_def, conjExpFreqSet_def, expMultiplier_deriv_zero hq hf, hfreq]
  have h0_not : (0 : ℂ) ∉ (expFreqSet q f).image star := by
    simp [Finset.mem_image]
  by_cases hF0 : expMultiplier q f 0 = 0
  · have hFd0 : deriv (expMultiplier q f 0) = 0 := by simp [hF0]
    simp [hF0]
  · by_cases hFd0 : deriv (expMultiplier q f 0) = 0
    · simp only [hF0, ↓reduceIte, hFd0, ne_eq, not_true_eq_false, or_self, iff_false]
      intro heq
      have h0 : (0 : ℂ) ∈ insert 0 ((expFreqSet q f).image star) := Finset.mem_insert_self 0 _
      rw [← heq] at h0
      exact h0_not h0
    · simp [hF0, hFd0]

/-- Nonzero-constant degree-`0` multiplier separation: if `expMultiplier q f 0 = fun _ ↦ c`
with `c ≠ 0`, then `0 ∈ conjExpFreqSet q f ∧ 0 ∉ conjExpFreqSet q (deriv f)`. -/
theorem zero_mem_conjExpFreqSet_and_notMem_deriv {q : ℕ} (hq : 1 ≤ q) {f : ℂ → ℂ}
    (hf : IsExpPolyOfOrderLe q f) {c : ℂ} (hc : c ≠ 0) (h0 : expMultiplier q f 0 = fun _ ↦ c) :
    (0 : ℂ) ∈ conjExpFreqSet q f ∧ (0 : ℂ) ∉ conjExpFreqSet q (deriv f) := by
  rw [zero_mem_conjExpFreqSet_iff, zero_mem_conjExpFreqSet_iff, expMultiplier_deriv_zero hq hf, h0]
  refine ⟨fun h ↦ hc (congr_fun h 0), fun h ↦ h ?_⟩
  ext z
  simp

/-! ### Scaling and Algebraic Operations on Frequency Sets and Multipliers -/

/-- Multiplying by a nonzero constant preserves `expFreqSet`. -/
theorem expFreqSet_const_mul (q : ℕ) (f : ℂ → ℂ) {c : ℂ} (hc : c ≠ 0) :
    expFreqSet q (fun z ↦ c * f z) = expFreqSet q f := by
  have hsupp : (expPolyCanonRepr (fun z ↦ c * f z)).support = (expPolyCanonRepr f).support := by
    ext Q
    simp [Finsupp.mem_support_iff, expPolyCanonRepr_const_mul_apply, hc]
  rw [expFreqSet_def, expFreqSet_def, hsupp]

/-- `expMultiplier` is linear under scalar multiplication. -/
theorem expMultiplier_const_mul (q : ℕ) (f : ℂ → ℂ) (c w z : ℂ) :
    expMultiplier q (fun x ↦ c * f x) w z = c * expMultiplier q f w z := by
  rcases eq_or_ne c 0 with rfl | hc
  · have h0 : (fun x : ℂ ↦ (0 : ℂ) * f x) = 0 := funext fun _ ↦ zero_mul _
    rw [h0]
    simp
  · have hsupp : (expPolyCanonRepr (fun x ↦ c * f x)).support = (expPolyCanonRepr f).support := by
      ext Q
      simp [Finsupp.mem_support_iff, expPolyCanonRepr_const_mul_apply, hc]
    rw [expMultiplier_def, expMultiplier_def, hsupp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    rw [expPolyCanonRepr_const_mul_apply, Polynomial.eval_mul, Polynomial.eval_C, mul_assoc]

/-- Multiplying by a nonzero constant preserves `conjExpFreqSet`. -/
theorem conjExpFreqSet_const_mul (q : ℕ) (f : ℂ → ℂ) {c : ℂ} (hc : c ≠ 0) :
    conjExpFreqSet q (fun z ↦ c * f z) = conjExpFreqSet q f := by
  have h0 : expMultiplier q (fun z ↦ c * f z) 0 = 0 ↔ expMultiplier q f 0 = 0 := by
    constructor
    · intro h
      ext z
      have hz := congr_fun h z
      rw [expMultiplier_const_mul] at hz
      exact (mul_eq_zero.mp hz).resolve_left hc
    · intro h
      ext z
      rw [expMultiplier_const_mul, h, Pi.zero_apply, mul_zero]
  classical
  rw [conjExpFreqSet_def, conjExpFreqSet_def, expFreqSet_const_mul q f hc]
  by_cases hf0 : expMultiplier q f 0 = 0
  · have hcf0 : expMultiplier q (fun z ↦ c * f z) 0 = 0 := h0.mpr hf0
    rw [ite_eq_left hcf0, ite_eq_left hf0]
  · have hcf0 : expMultiplier q (fun z ↦ c * f z) 0 ≠ 0 := fun h ↦ hf0 (h0.mp h)
    rw [ite_eq_right hcf0, ite_eq_right hf0]

/-- Frequency transformation under nonzero linear rescaling `z ↦ f (a * z)`. -/
theorem expFreqSet_comp_mul_zero (q : ℕ) (f : ℂ → ℂ) {a : ℂ} (ha : a ≠ 0) :
    expFreqSet q (fun z ↦ f (a * z)) = (expFreqSet q f).image (a ^ q * ·) := by
  classical
  let σ : ℂ[X] → ℂ[X] := fun P ↦ P.comp (Polynomial.C a * Polynomial.X)
  ext w
  simp only [expFreqSet_def, Finset.mem_erase, Finset.mem_image,
    support_expPolyCanonRepr_comp_mul_zero f ha]
  constructor
  · rintro ⟨hw0, U, ⟨Q, hQ, rfl⟩, rfl⟩
    have hcoeff : (σ Q).coeff q = a ^ q * Q.coeff q := by
      dsimp only [σ]
      rw [coeff_comp_C_mul_X, mul_comm]
    rw [hcoeff] at hw0 ⊢
    refine ⟨Q.coeff q, ⟨fun hQ0 ↦ hw0 (by simp [hQ0]), ⟨Q, hQ, rfl⟩⟩, rfl⟩
  · rintro ⟨u, ⟨hu0, Q, hQ, rfl⟩, rfl⟩
    refine ⟨mul_ne_zero (pow_ne_zero q ha) hu0, σ Q, ⟨Q, hQ, rfl⟩, ?_⟩
    dsimp only [σ]
    rw [coeff_comp_C_mul_X, mul_comm]

/-- Multiplier transformation under nonzero linear rescaling `z ↦ f (a * z)`. -/
theorem expMultiplier_comp_mul_zero (q : ℕ) (f : ℂ → ℂ) {a : ℂ} (ha : a ≠ 0) (w z : ℂ) :
    expMultiplier q (fun x ↦ f (a * x)) (a ^ q * w) z = expMultiplier q f w (a * z) := by
  classical
  let σ : ℂ[X] → ℂ[X] := fun P ↦ P.comp (Polynomial.C a * Polynomial.X)
  have hfilt : (expPolyCanonRepr (fun x ↦ f (a * x))).support.filter
      (fun U ↦ U.coeff q = a ^ q * w) =
      ((expPolyCanonRepr f).support.filter (fun Q ↦ Q.coeff q = w)).image σ := by
    ext U
    simp only [Finset.mem_filter, Finset.mem_image, support_expPolyCanonRepr_comp_mul_zero f ha]
    constructor
    · rintro ⟨⟨Q, hQ, rfl⟩, hcoeff⟩
      have hcoeff' : a ^ q * Q.coeff q = a ^ q * w := by
        rwa [coeff_comp_C_mul_X, mul_comm] at hcoeff
      exact ⟨Q, ⟨hQ, mul_left_cancel₀ (pow_ne_zero q ha) hcoeff'⟩, rfl⟩
    · rintro ⟨Q, ⟨hQ, hQw⟩, rfl⟩
      refine ⟨⟨Q, hQ, rfl⟩, ?_⟩
      rw [coeff_comp_C_mul_X, hQw, mul_comm]
  rw [expMultiplier_def, expMultiplier_def, hfilt,
    Finset.sum_image (fun Q₁ _ Q₂ _ h ↦ comp_C_mul_X_injective ha h)]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  rw [expPolyCanonRepr_comp_mul_zero_apply f ha]
  simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_sub, Polynomial.eval_pow]
  congr 2
  ring

/-- `expMultiplier` is additive on exponential polynomials. -/
theorem expMultiplier_add (q : ℕ) {f g : ℂ → ℂ} (hf : IsExpPoly f) (hg : IsExpPoly g)
    (w z : ℂ) :
    expMultiplier q (fun x ↦ f x + g x) w z =
      expMultiplier q f w z + expMultiplier q g w z := by
  classical
  let R := expPolyCanonRepr f
  let S := expPolyCanonRepr g
  let U : Finset ℂ[X] := (R.support ∪ S.support).filter (fun Q ↦ Q.coeff q = w)
  have hsum_eq : ∀ (T : ℂ[X] →₀ ℂ[X]), T.support ⊆ R.support ∪ S.support →
      ∑ Q ∈ T.support.filter (fun Q ↦ Q.coeff q = w),
        (T Q).eval z * Complex.exp ((Q - Polynomial.C w * Polynomial.X ^ q).eval z) =
      ∑ Q ∈ U, (T Q).eval z * Complex.exp ((Q - Polynomial.C w * Polynomial.X ^ q).eval z) := by
    intro T hT
    refine Finset.sum_subset (Finset.filter_subset_filter _ hT) fun Q hQ hnot ↦ ?_
    have hTQ : Q ∉ T.support := fun hmem ↦
      hnot (Finset.mem_filter.mpr ⟨hmem, (Finset.mem_filter.mp hQ).2⟩)
    simp [Finsupp.notMem_support_iff.mp hTQ]
  have hsupp_add : (expPolyCanonRepr (fun x ↦ f x + g x)).support ⊆ R.support ∪ S.support := by
    rw [expPolyCanonRepr_add hf hg]
    exact Finsupp.support_add
  rw [expMultiplier_def, expMultiplier_def, expMultiplier_def,
    hsum_eq _ hsupp_add, hsum_eq R Finset.subset_union_left, hsum_eq S Finset.subset_union_right,
    expPolyCanonRepr_add hf hg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  simp [R, S, add_mul]

/-- `expMultiplier` respects negation. -/
theorem expMultiplier_neg (q : ℕ) (f : ℂ → ℂ) (w z : ℂ) :
    expMultiplier q (fun x ↦ -f x) w z = -expMultiplier q f w z := by
  simpa using expMultiplier_const_mul q f (-1) w z

/-- `expMultiplier` respects subtraction on exponential polynomials. -/
theorem expMultiplier_sub (q : ℕ) {f g : ℂ → ℂ} (hf : IsExpPoly f) (hg : IsExpPoly g)
    (w z : ℂ) :
    expMultiplier q (fun x ↦ f x - g x) w z =
      expMultiplier q f w z - expMultiplier q g w z := by
  simp_rw [sub_eq_add_neg]
  rw [expMultiplier_add q hf hg.neg, expMultiplier_neg q g]

/-- Frequency set inclusion under addition. -/
theorem expFreqSet_add_subset (q : ℕ) {f g : ℂ → ℂ} (hf : IsExpPoly f) (hg : IsExpPoly g) :
    expFreqSet q (fun z ↦ f z + g z) ⊆ expFreqSet q f ∪ expFreqSet q g := by
  intro w hw
  have hne : w ≠ 0 := Finset.ne_of_mem_erase hw
  obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hw)
  rw [expPolyCanonRepr_add hf hg] at hQ
  rcases Finset.mem_union.mp (Finsupp.support_add hQ) with h1 | h2
  · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem _ h1⟩)
  · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem _ h2⟩)

/-- Negation preserves `expFreqSet`. -/
theorem expFreqSet_neg (q : ℕ) (f : ℂ → ℂ) :
    expFreqSet q (fun z ↦ -f z) = expFreqSet q f := by
  simpa using expFreqSet_const_mul q f (c := -1) (by norm_num)

/-- Frequency set inclusion under subtraction. -/
theorem expFreqSet_sub_subset (q : ℕ) {f g : ℂ → ℂ} (hf : IsExpPoly f) (hg : IsExpPoly g) :
    expFreqSet q (fun z ↦ f z - g z) ⊆ expFreqSet q f ∪ expFreqSet q g := by
  simp_rw [sub_eq_add_neg]
  refine (expFreqSet_add_subset q hf hg.neg).trans ?_
  rw [expFreqSet_neg]

/-- General product frequency inclusion: if `f, g ∈ Exp_q` (`1 ≤ q`) are represented by
multiplier sums over `U` and `V`, every `w ∈ expFreqSet q (f * g)` equals `u + v` for some
`u ∈ U` and `v ∈ V`. -/
theorem expFreqSet_mul_subset_of_sum_eq {q : ℕ} (hq : 1 ≤ q) {f g : ℂ → ℂ}
    (hf : IsExpPolyOfOrderLe q f) (hg : IsExpPolyOfOrderLe q g) {U V : Finset ℂ}
    (hf_sum : ∀ z : ℂ, ∑ u ∈ U, expMultiplier q f u z * Complex.exp (u * z ^ q) = f z)
    (hg_sum : ∀ z : ℂ, ∑ v ∈ V, expMultiplier q g v z * Complex.exp (v * z ^ q) = g z) :
    ∀ w ∈ expFreqSet q (fun z ↦ f z * g z), ∃ u ∈ U, ∃ v ∈ V, w = u + v := by
  classical
  let S : Finset ℂ := (U ×ˢ V).image fun p ↦ p.1 + p.2
  let H : ℂ → ℂ → ℂ := fun w z ↦
    ∑ p ∈ (U ×ˢ V).filter (fun p ↦ p.1 + p.2 = w),
      expMultiplier q f p.1 z * expMultiplier q g p.2 z
  have hH_ep : ∀ w : ℂ, IsExpPolyOfOrderLe (q - 1) (H w) := fun w ↦
    IsExpPolyOfOrderLe.sum fun p _ ↦
      (isExpPolyOfOrderLe_expMultiplier hq hf p.1).mul
        (isExpPolyOfOrderLe_expMultiplier hq hg p.2)
  have hprod_eq : ∀ z : ℂ,
      H 0 z + ∑ w ∈ S.erase 0, H w z * Complex.exp (w * z ^ q) = f z * g z := fun z ↦ by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := U ×ˢ V) (t := S) (g := fun p : ℂ × ℂ ↦ p.1 + p.2)
      (fun p hp ↦ Finset.mem_image_of_mem _ hp)
      (fun p ↦ (expMultiplier q f p.1 z * expMultiplier q g p.2 z) *
        Complex.exp ((p.1 + p.2) * z ^ q))
    have hmul_sum : ∑ p ∈ U ×ˢ V, (expMultiplier q f p.1 z * expMultiplier q g p.2 z) *
        Complex.exp ((p.1 + p.2) * z ^ q) = f z * g z := by
      rw [← hf_sum z, ← hg_sum z, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [add_mul, Complex.exp_add]; ring
    rw [hmul_sum] at hfib
    have hterm : ∀ w : ℂ, H w z * Complex.exp (w * z ^ q) =
        ∑ p ∈ (U ×ˢ V).filter (fun p ↦ p.1 + p.2 = w),
          (expMultiplier q f p.1 z * expMultiplier q g p.2 z) *
            Complex.exp ((p.1 + p.2) * z ^ q) := fun w ↦ by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [(Finset.mem_filter.mp hp).2]
    rw [← hfib]
    by_cases h0 : (0 : ℂ) ∈ S
    · rw [← Finset.add_sum_erase S _ h0]
      have hterm0 : H 0 z = ∑ p ∈ (U ×ˢ V).filter (fun p ↦ p.1 + p.2 = 0),
          (expMultiplier q f p.1 z * expMultiplier q g p.2 z) *
            Complex.exp ((p.1 + p.2) * z ^ q) := by
        simpa using hterm 0
      exact congrArg₂ (· + ·) hterm0 (Finset.sum_congr rfl fun w _ ↦ hterm w)
    · have hfilt0 : (U ×ˢ V).filter (fun p ↦ p.1 + p.2 = 0) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        exact h0 (Finset.mem_image.mpr
          ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩)
      have hH0 : H 0 z = 0 := by simp [H, hfilt0]
      rw [hH0, zero_add, Finset.erase_eq_of_notMem h0]
      exact Finset.sum_congr rfl fun w _ ↦ hterm w
  have hfg_ep : IsExpPolyOfOrderLe q (fun z ↦ f z * g z) := hf.mul hg
  let Wall := S.erase 0 ∪ expFreqSet q (fun z ↦ f z * g z)
  have hWall0 : (0 : ℂ) ∉ Wall := fun h ↦ by
    rcases Finset.mem_union.mp h with h1 | h2
    · exact Finset.notMem_erase 0 S h1
    · exact zero_notMem_expFreqSet q _ h2
  let D : ℂ → ℂ → ℂ := fun w ↦
    (if w ∈ S.erase 0 then H w else 0) - expMultiplier q (fun z ↦ f z * g z) w
  have hD_ep : ∀ w ∈ Wall, IsExpPolyOfOrderLe (q - 1) (D w) := fun w _ ↦ by
    dsimp only [D]
    split_ifs
    · exact (hH_ep w).sub (isExpPolyOfOrderLe_expMultiplier hq hfg_ep w)
    · exact (zero_sub (expMultiplier q (fun z ↦ f z * g z) w)).symm ▸
        (isExpPolyOfOrderLe_expMultiplier hq hfg_ep w).neg
  have hD_sum : ∀ z : ℂ, (H 0 z - expMultiplier q (fun x ↦ f x * g x) 0 z) +
      ∑ w ∈ Wall, D w z * Complex.exp (w * z ^ q) = 0 := fun z ↦ by
    have h1 : ∑ w ∈ Wall, (if w ∈ S.erase 0 then H w z else 0) * Complex.exp (w * z ^ q) =
        ∑ w ∈ S.erase 0, H w z * Complex.exp (w * z ^ q) := by
      rw [← Finset.sum_subset Finset.subset_union_left (fun w _ hnot ↦ by simp [hnot])]
      exact Finset.sum_congr rfl fun w hw ↦ by simp [hw]
    have h2 : ∑ w ∈ Wall, expMultiplier q (fun x ↦ f x * g x) w z * Complex.exp (w * z ^ q) =
        ∑ w ∈ expFreqSet q (fun x ↦ f x * g x),
          expMultiplier q (fun x ↦ f x * g x) w z * Complex.exp (w * z ^ q) :=
      (Finset.sum_subset Finset.subset_union_right fun w hwW hnot ↦ by
        have hw0 : w ≠ 0 := fun h0 ↦ hWall0 (h0 ▸ hwW)
        have hM0 : expMultiplier q (fun x ↦ f x * g x) w = 0 := by
          by_contra hne; exact hnot ((mem_expFreqSet_iff hq).mpr ⟨hw0, hne⟩)
        simp [hM0]).symm
    calc (H 0 z - expMultiplier q (fun x ↦ f x * g x) 0 z) +
            ∑ w ∈ Wall, D w z * Complex.exp (w * z ^ q)
        = (H 0 z + ∑ w ∈ Wall,
              (if w ∈ S.erase 0 then H w z else 0) * Complex.exp (w * z ^ q)) -
            (expMultiplier q (fun x ↦ f x * g x) 0 z +
              ∑ w ∈ Wall, expMultiplier q (fun x ↦ f x * g x) w z * Complex.exp (w * z ^ q)) := by
          simp_rw [D, Pi.sub_apply, ite_apply, Pi.zero_apply, sub_mul, Finset.sum_sub_distrib]; ring
      _ = (H 0 z + ∑ w ∈ S.erase 0, H w z * Complex.exp (w * z ^ q)) -
            (expMultiplier q (fun x ↦ f x * g x) 0 z +
              ∑ w ∈ expFreqSet q (fun x ↦ f x * g x),
                expMultiplier q (fun x ↦ f x * g x) w z * Complex.exp (w * z ^ q)) := by
          rw [h1, h2]
      _ = 0 := by rw [hprod_eq z, sum_expMultiplier_mul_cexp q hfg_ep.isExpPoly z, sub_self]
  have hzero := eq_zero_of_add_sum_mul_cexp_eq_zero hq hWall0
    ((hH_ep 0).sub (isExpPolyOfOrderLe_expMultiplier hq hfg_ep 0)) hD_ep hD_sum
  intro w hw
  have hM_ne := ((mem_expFreqSet_iff hq).mp hw).2
  have hwS : w ∈ S := by
    by_contra hnot
    have hnot_er : w ∉ S.erase 0 := fun h ↦ hnot (Finset.mem_of_mem_erase h)
    have hDw := hzero.2 w (Finset.mem_union_right _ hw)
    dsimp only [D] at hDw
    rw [ite_eq_right hnot_er, zero_sub, neg_eq_zero] at hDw
    exact hM_ne hDw
  obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hwS
  rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
  exact ⟨u, hu, v, hv, rfl⟩

/-- Product frequency inclusion: for `1 ≤ q` and `f, g ∈ Exp_q`, every `w ∈ expFreqSet q (f * g)`
is a sum `u + v` with `u ∈ insert 0 (expFreqSet q f)` and `v ∈ insert 0 (expFreqSet q g)`. -/
theorem expFreqSet_mul_subset {q : ℕ} (hq : 1 ≤ q) {f g : ℂ → ℂ}
    (hf : IsExpPolyOfOrderLe q f) (hg : IsExpPolyOfOrderLe q g) :
    ∀ w ∈ expFreqSet q (fun z ↦ f z * g z),
      ∃ u ∈ insert 0 (expFreqSet q f), ∃ v ∈ insert 0 (expFreqSet q g), w = u + v :=
  expFreqSet_mul_subset_of_sum_eq hq hf hg
    (fun z ↦ by
      rw [Finset.sum_insert (zero_notMem_expFreqSet q f)]
      simpa using sum_expMultiplier_mul_cexp q hf.isExpPoly z)
    (fun z ↦ by
      rw [Finset.sum_insert (zero_notMem_expFreqSet q g)]
      simpa using sum_expMultiplier_mul_cexp q hg.isExpPoly z)

/-- Product frequency inclusion when both degree-`0` multipliers vanish: every
`w ∈ expFreqSet q (f * g)` is a sum `u + v` with `u ∈ expFreqSet q f` and
`v ∈ expFreqSet q g`. -/
theorem expFreqSet_mul_subset_of_expMultiplier_zero_eq_zero {q : ℕ} (hq : 1 ≤ q) {f g : ℂ → ℂ}
    (hf : IsExpPolyOfOrderLe q f) (hg : IsExpPolyOfOrderLe q g)
    (hf0 : expMultiplier q f 0 = 0) (hg0 : expMultiplier q g 0 = 0) :
    ∀ w ∈ expFreqSet q (fun z ↦ f z * g z),
      ∃ u ∈ expFreqSet q f, ∃ v ∈ expFreqSet q g, w = u + v :=
  expFreqSet_mul_subset_of_sum_eq hq hf hg
    (fun z ↦ by simpa [hf0] using sum_expMultiplier_mul_cexp q hf.isExpPoly z)
    (fun z ↦ by simpa [hg0] using sum_expMultiplier_mul_cexp q hg.isExpPoly z)

/-! ### Non-Representability of Higher Primitives and Error Function -/

/-- No complex exponential polynomial `E` can satisfy `deriv E z = c * Complex.exp (Q.eval z)`
with `c ≠ 0` and `2 ≤ Q.natDegree`. -/
theorem not_isExpPoly_of_hasDerivAt_cexp_poly {E : ℂ → ℂ} {c : ℂ} {Q : ℂ[X]}
    (hc : c ≠ 0) (hQ : 2 ≤ Q.natDegree) (hE : deriv E = fun z ↦ c * Complex.exp (Q.eval z)) :
    ¬ IsExpPoly E := by
  intro hEp
  let d : ℕ := Q.natDegree
  have hd2 : 2 ≤ d := hQ
  have hd1 : 1 ≤ d := by omega
  let c' : ℂ := c * Complex.exp (Q.eval 0)
  have hc' : c' ≠ 0 := mul_ne_zero hc (Complex.exp_ne_zero _)
  let Q₀ : ℂ[X] := Q - Polynomial.C (Q.eval 0)
  have hQ₀_0 : Q₀.eval 0 = 0 := by simp [Q₀]
  have hQ₀_deg : Q₀.natDegree = d := by
    dsimp only [Q₀, d]
    exact Polynomial.natDegree_sub_C
  have hderiv_repr : expPolyCanonRepr (deriv E) = Finsupp.single Q₀ (Polynomial.C c') := by
    refine expPolyCanonRepr_eq_of_sum_eq (fun T hT ↦ ?_) (fun z ↦ ?_)
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hT)]
      exact hQ₀_0
    · rw [Finsupp.support_single _ (Polynomial.C_ne_zero.mpr hc'), Finset.sum_singleton,
        Finsupp.single_eq_same, Polynomial.eval_C, hE]
      simp [c', Q₀, mul_assoc, ← Complex.exp_add]
  have hord_d : exactExpOrder (deriv E) = d := by
    rw [exactExpOrder_def, hderiv_repr,
      Finsupp.support_single _ (Polynomial.C_ne_zero.mpr hc'), Finset.sup_singleton,
      hQ₀_deg]
  have hord_E : exactExpOrder E = d := by
    rw [← exactExpOrder_deriv_eq hEp, hord_d]
  have hE_ep : IsExpPolyOfOrderLe d E := hord_E ▸ isExpPolyOfOrderLe_exactExpOrder hEp
  let w : ℂ := Q.coeff d
  have hw_ne : w ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
    intro h0; simp [h0] at hQ)
  have hQ₀_coeff : Q₀.coeff d = w := by
    dsimp only [Q₀, w]
    rw [Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right (by omega), sub_zero]
  let Q₁ : ℂ[X] := Q₀ - Polynomial.C w * Polynomial.X ^ d
  have hQ₁_0 : Q₁.eval 0 = 0 := by
    simp [Q₁, hQ₀_0, show d ≠ 0 by omega]
  have hQ₁_deg : Q₁.natDegree ≤ d - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    dsimp only [Q₁]
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow]
    have hnd : d ≤ n := by omega
    rcases eq_or_lt_of_le hnd with rfl | hgt
    · simp [hQ₀_coeff]
    · have h0 : Q₀.coeff n = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (hQ₀_deg.symm ▸ hgt)
      simp [h0, hgt.ne']
  have hderiv_decomp : ∀ z : ℂ, deriv E z =
      (fun x ↦ c' * Complex.exp (Q₁.eval x)) z * Complex.exp (w * z ^ d) := fun z ↦ by
    rw [hE]
    simp only [c', Q₁, Q₀, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  have hc'exp_ep : IsExpPolyOfOrderLe (d - 1) (fun x ↦ c' * Complex.exp (Q₁.eval x)) :=
    ((isExpPolyOfOrderLe_polynomial_eval (d - 1) (Polynomial.C c')).mul
      (isExpPolyOfOrderLe_cexp_eval hQ₁_deg)).congr fun x ↦ by simp
  have hc'exp_ne : (fun x ↦ c' * Complex.exp (Q₁.eval x)) ≠ 0 := fun h0 ↦
    hc' (by simpa using congr_fun h0 0)
  have huniq := eq_zero_and_expFreqSet_eq_of_sum_eq hd1 (f := deriv E) (W := {w})
    (F := fun _ x ↦ c' * Complex.exp (Q₁.eval x)) (by simp [hw_ne.symm])
    (isExpPolyOfOrderLe_zero_fun (d - 1))
    (fun _ _ ↦ hc'exp_ep)
    (fun _ _ ↦ hc'exp_ne)
    (fun z ↦ by rw [Finset.sum_singleton, Pi.zero_apply, zero_add]; exact hderiv_decomp z)
  have hw_mem : w ∈ expFreqSet d E := by
    rw [← expFreqSet_deriv hd1 hE_ep, huniq.2.1]
    exact Finset.mem_singleton_self w
  let F := expMultiplier d E w
  have hF_ep : IsExpPolyOfOrderLe (d - 1) F := isExpPolyOfOrderLe_expMultiplier hd1 hE_ep w
  have hF_eq : ∀ z : ℂ, deriv F z + (d : ℂ) * w * z ^ (d - 1) * F z =
      c' * Complex.exp (Q₁.eval z) := fun z ↦ by
    have h1 := congr_fun (expMultiplier_deriv_of_mem hd1 hE_ep hw_mem) z
    have h2 := congr_fun (huniq.2.2.2.1 w (Finset.mem_singleton_self w)) z
    exact h1.symm.trans h2
  let R := expPolyCanonRepr F
  let S : Finset ℂ[X] := insert Q₁ R.support
  have hS0 : ∀ T ∈ S, T.eval 0 = 0 := fun T hT ↦ by
    rcases Finset.mem_insert.mp hT with rfl | hTR
    · exact hQ₁_0
    · exact eval_zero_of_mem_support_expPolyCanonRepr hTR
  let M : ℂ[X] := Q₁.derivative + Polynomial.C ((d : ℂ) * w) * Polynomial.X ^ (d - 1)
  let P : ℂ[X] → ℂ[X] := fun T ↦
    (R T).derivative + R T * T.derivative +
      Polynomial.C ((d : ℂ) * w) * Polynomial.X ^ (d - 1) * R T -
      if T = Q₁ then Polynomial.C c' else 0
  have hsumP : ∀ z : ℂ, ∑ T ∈ S, (P T).eval z * Complex.exp (T.eval z) = 0 := fun z ↦ by
    have hF_sum : (fun x ↦ ∑ T ∈ R.support, (R T).eval x * Complex.exp (T.eval x)) = F :=
      funext (sum_expPolyCanonRepr hF_ep.isExpPoly)
    have hderivF : deriv F z = ∑ T ∈ R.support,
        ((R T).derivative + R T * T.derivative).eval z * Complex.exp (T.eval z) := by
      have hhas : HasDerivAt (fun x ↦ ∑ T ∈ R.support, (R T).eval x * Complex.exp (T.eval x))
          (∑ T ∈ R.support,
            ((R T).derivative + R T * T.derivative).eval z * Complex.exp (T.eval z)) z := by
        refine HasDerivAt.fun_sum fun T _ ↦ ?_
        convert (R T).hasDerivAt z |>.mul (T.hasDerivAt z).cexp using 1
        simp only [Polynomial.eval_add, Polynomial.eval_mul]
        ring
      rw [hF_sum] at hhas
      exact hhas.deriv
    have h1 : ∑ T ∈ S, ((R T).derivative + R T * T.derivative +
        Polynomial.C ((d : ℂ) * w) * Polynomial.X ^ (d - 1) * R T).eval z *
          Complex.exp (T.eval z) = deriv F z + (d : ℂ) * w * z ^ (d - 1) * F z := by
      have hsub : ∑ T ∈ S, ((R T).derivative + R T * T.derivative +
          Polynomial.C ((d : ℂ) * w) * Polynomial.X ^ (d - 1) * R T).eval z *
            Complex.exp (T.eval z) =
          ∑ T ∈ R.support, ((R T).derivative + R T * T.derivative +
          Polynomial.C ((d : ℂ) * w) * Polynomial.X ^ (d - 1) * R T).eval z *
            Complex.exp (T.eval z) :=
        (Finset.sum_subset (Finset.subset_insert _ _) fun T _ hnot ↦ by
          have h0 : R T = 0 := Finsupp.notMem_support_iff.mp hnot
          rw [h0]
          simp).symm
      have hsplit : ∀ T : ℂ[X], ((R T).derivative + R T * T.derivative +
          Polynomial.C ((d : ℂ) * w) * Polynomial.X ^ (d - 1) * R T).eval z *
            Complex.exp (T.eval z) =
          ((R T).derivative + R T * T.derivative).eval z * Complex.exp (T.eval z) +
            (d : ℂ) * w * z ^ (d - 1) * ((R T).eval z * Complex.exp (T.eval z)) := fun T ↦ by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        ring
      rw [hsub]
      simp_rw [hsplit, Finset.sum_add_distrib, ← hderivF, ← Finset.mul_sum]
      congr 1
      exact congrArg _ (sum_expPolyCanonRepr hF_ep.isExpPoly z)
    have h2 : ∑ T ∈ S, (if T = Q₁ then Polynomial.C c' else 0).eval z * Complex.exp (T.eval z) =
        c' * Complex.exp (Q₁.eval z) := by
      rw [Finset.sum_eq_single Q₁ (fun T _ hTQ ↦ by simp [hTQ])
        (fun hnot ↦ absurd (Finset.mem_insert_self Q₁ _) hnot)]
      simp
    simp_rw [P, Polynomial.eval_sub, sub_mul, Finset.sum_sub_distrib, h1, h2, hF_eq z, sub_self]
  have hPQ₁ : P Q₁ = 0 :=
    eq_zero_of_sum_eval_mul_cexp_eq_zero hS0 hsumP Q₁ (Finset.mem_insert_self Q₁ _)
  have hR_eq : (R Q₁).derivative + R Q₁ * M = Polynomial.C c' := by
    dsimp only [P, M] at hPQ₁
    rw [ite_eq_left rfl, sub_eq_zero] at hPQ₁
    linear_combination hPQ₁
  have hRQ₁_ne : R Q₁ ≠ 0 := fun h0 ↦ by
    rw [h0] at hR_eq
    simp only [Polynomial.derivative_zero, zero_mul, add_zero] at hR_eq
    exact Polynomial.C_ne_zero.mpr hc' hR_eq.symm
  have hdw_ne : (d : ℂ) * w ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hw_ne
  have hQ₁d_lt : Q₁.derivative.natDegree <
      (Polynomial.C ((d : ℂ) * w) * Polynomial.X ^ (d - 1)).natDegree := by
    rw [Polynomial.natDegree_C_mul_X_pow (d - 1) ((d : ℂ) * w) hdw_ne]
    rcases eq_or_ne Q₁.natDegree 0 with h0 | hpos
    · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C,
        Polynomial.natDegree_zero]
      omega
    · exact (Polynomial.natDegree_derivative_lt hpos).trans_le (by omega)
  have hM_deg : M.natDegree = d - 1 := by
    dsimp only [M]
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hQ₁d_lt,
      Polynomial.natDegree_C_mul_X_pow (d - 1) ((d : ℂ) * w) hdw_ne]
  have hM_ne : M ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hM_deg; omega
  have hRM_deg : (R Q₁ * M).natDegree = (R Q₁).natDegree + (d - 1) := by
    rw [Polynomial.natDegree_mul hRQ₁_ne hM_ne, hM_deg]
  have hR_lt : (R Q₁).derivative.natDegree < (R Q₁ * M).natDegree := by
    rw [hRM_deg]
    rcases eq_or_ne (R Q₁).natDegree 0 with h0 | hpos
    · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C,
        Polynomial.natDegree_zero]
      omega
    · exact (Polynomial.natDegree_derivative_lt hpos).trans_le (by omega)
  have hL_deg : ((R Q₁).derivative + R Q₁ * M).natDegree = (R Q₁).natDegree + (d - 1) := by
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hR_lt, hRM_deg]
  rw [hR_eq, Polynomial.natDegree_C] at hL_deg
  omega

/-- No entire primitive of the complex error-function integrand
`z ↦ (2 / Real.sqrt Real.pi : ℂ) * Complex.exp (-z ^ 2)` is a complex exponential polynomial. -/
theorem not_isExpPoly_of_deriv_eq_erf_integrand {E : ℂ → ℂ}
    (hE : deriv E = fun z ↦ ((2 / Real.sqrt Real.pi : ℝ) : ℂ) * Complex.exp (-z ^ 2)) :
    ¬ IsExpPoly E := by
  have hc : ((2 / Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.mpr (div_ne_zero two_ne_zero (Real.sqrt_ne_zero'.mpr Real.pi_pos))
  have hQ : (2 : ℕ) ≤ (-Polynomial.X ^ 2 : ℂ[X]).natDegree := by
    rw [Polynomial.natDegree_neg, Polynomial.natDegree_X_pow]
  refine not_isExpPoly_of_hasDerivAt_cexp_poly hc hQ ?_
  simpa using hE

end Complex
