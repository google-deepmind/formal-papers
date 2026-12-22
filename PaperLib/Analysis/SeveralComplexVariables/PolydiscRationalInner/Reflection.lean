module

public import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
public import PaperLib.Analysis.SeveralComplexVariables.Reinhardt
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.Defs

import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.MvPolynomial.Division

/-!
# Anti-Conjugate and Reflection Polynomials on $\mathbb{C}^d$

This module develops the algebraic and boundary-evaluation properties of the anti-conjugate and
reflection operations on multivariate complex polynomials `MvPolynomial σ ℂ`:

1. **Anti-conjugate polynomial**: `MvPolynomial.antiConjugate p` ($p_*(z) = \overline{p(\bar{z})}$),
   bundled with `@[simp]` evaluation, support, degree, coefficient, involution, and divisibility
   lemmas.
2. **Multi-degree reflection**: `MvPolynomial.reflectWith N p` and the canonical reflection
   `MvPolynomial.reflection p` ($\tilde{p}(z) = z^{\deg p} \overline{p(1/\bar{z})}$), including
   multiplicativity, unit-polytorus modulus preservation, non-divisibility by coordinate monomials
   `X i`, involutivity when `∀ i, ¬ X i ∣ p`, and canonical monomial-factor stripping.

## Main declarations

* `MvPolynomial.antiConjugate`, `MvPolynomial.antiConjugate_antiConjugate`,
  `MvPolynomial.eval_antiConjugate`, `MvPolynomial.dvd_antiConjugate_iff`.
* `MvPolynomial.reflectWith`, `MvPolynomial.reflection`, `MvPolynomial.eval_reflectWith`,
  `MvPolynomial.eval_reflectWith_polytorus`, `MvPolynomial.norm_eval_reflectWith_polytorus`,
  `MvPolynomial.degreeOf_reflectWith_le`, `MvPolynomial.reflectWith_add`,
  `MvPolynomial.reflectWith_neg`, `MvPolynomial.reflectWith_sub`, `MvPolynomial.reflectWith_C_mul`,
  `MvPolynomial.reflectWith_smul`, `MvPolynomial.reflectWith_reflectWith`,
  `MvPolynomial.eval_reflection_eq_sum`, `MvPolynomial.eval_reflection_of_ne_zero`,
  `MvPolynomial.eval_reflection_polytorus`, `MvPolynomial.norm_eval_reflection_polytorus`,
  `MvPolynomial.reflectWith_eq_prod_mul_reflection`, `MvPolynomial.reflectWith_mul`,
  `MvPolynomial.reflection_mul`, `MvPolynomial.reflection_pow`, `MvPolynomial.coeff_reflection`,
  `MvPolynomial.reflection_eq_zero_iff`, `MvPolynomial.not_X_dvd_reflection`,
  `MvPolynomial.degreeOf_reflection_le`, `MvPolynomial.degreeOf_reflection_eq`,
  `MvPolynomial.reflection_reflection`, `MvPolynomial.exists_monomial_mul_not_X_dvd`.

## References

* Alan Sola, *A note on polydegree $(n,1)$ rational inner functions, slice matrices, and
  singularities*, arXiv:2207.08961 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace MvPolynomial

/-! ### Anti-conjugate polynomials -/

section AntiConjugate

variable {σ : Type*}

/-- The *anti-conjugate* $p_*(z) = \overline{p(\bar{z})}$ of `p : MvPolynomial σ ℂ`. -/
noncomputable def antiConjugate (p : MvPolynomial σ ℂ) : MvPolynomial σ ℂ :=
  MvPolynomial.map (starRingEnd ℂ) p

theorem antiConjugate_def (p : MvPolynomial σ ℂ) :
    p.antiConjugate = MvPolynomial.map (starRingEnd ℂ) p := rfl

private lemma starRingEnd_comp_starRingEnd :
    (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := by ext z; simp

@[simp] theorem antiConjugate_zero : (0 : MvPolynomial σ ℂ).antiConjugate = 0 := by
  simp [antiConjugate]

@[simp] theorem antiConjugate_one : (1 : MvPolynomial σ ℂ).antiConjugate = 1 := by
  simp [antiConjugate]

@[simp] theorem antiConjugate_C (a : ℂ) :
    (C a : MvPolynomial σ ℂ).antiConjugate = C (star a) := by simp [antiConjugate]

@[simp] theorem antiConjugate_X (i : σ) : (X i : MvPolynomial σ ℂ).antiConjugate = X i := by
  simp [antiConjugate]

@[simp] theorem antiConjugate_add (p q : MvPolynomial σ ℂ) :
    (p + q).antiConjugate = p.antiConjugate + q.antiConjugate := by simp [antiConjugate]

@[simp] theorem antiConjugate_mul (p q : MvPolynomial σ ℂ) :
    (p * q).antiConjugate = p.antiConjugate * q.antiConjugate := by simp [antiConjugate]

@[simp] theorem antiConjugate_pow (p : MvPolynomial σ ℂ) (n : ℕ) :
    (p ^ n).antiConjugate = p.antiConjugate ^ n := by simp [antiConjugate]

@[simp] theorem antiConjugate_antiConjugate (p : MvPolynomial σ ℂ) :
    p.antiConjugate.antiConjugate = p := by
  rw [antiConjugate_def, antiConjugate_def, MvPolynomial.map_map,
    starRingEnd_comp_starRingEnd, map_id]

@[simp] theorem coeff_antiConjugate (p : MvPolynomial σ ℂ) (m : σ →₀ ℕ) :
    p.antiConjugate.coeff m = star (p.coeff m) := by simp [antiConjugate, coeff_map]

@[simp] theorem support_antiConjugate (p : MvPolynomial σ ℂ) :
    p.antiConjugate.support = p.support := by
  simp [antiConjugate, support_map_of_injective _ (starRingEnd ℂ).injective]

@[simp] theorem degreeOf_antiConjugate (i : σ) (p : MvPolynomial σ ℂ) :
    p.antiConjugate.degreeOf i = p.degreeOf i := by
  simp [degreeOf, antiConjugate, degrees_map_of_injective _ (starRingEnd ℂ).injective]

@[simp] theorem eval_antiConjugate (z : σ → ℂ) (p : MvPolynomial σ ℂ) :
    eval z p.antiConjugate = star (eval (fun i ↦ star (z i)) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem dvd_antiConjugate_iff {p q : MvPolynomial σ ℂ} :
    p.antiConjugate ∣ q.antiConjugate ↔ p ∣ q := by
  constructor
  · rintro ⟨r, hr⟩
    have h := congrArg antiConjugate hr
    simp only [antiConjugate_mul, antiConjugate_antiConjugate] at h
    exact ⟨r.antiConjugate, h⟩
  · rintro ⟨r, rfl⟩; exact ⟨r.antiConjugate, by simp⟩

end AntiConjugate

/-! ### Reflection polynomials -/

section Reflection

variable {σ : Type*} [Fintype σ]

/-- The reflection of `p : MvPolynomial σ ℂ` with respect to multi-degree `N : σ → ℕ`. -/
noncomputable def reflectWith (N : σ → ℕ) (p : MvPolynomial σ ℂ) : MvPolynomial σ ℂ :=
  ∑ m ∈ p.support,
    monomial (Finsupp.equivFunOnFinite.symm fun i ↦ N i - m i) (starRingEnd ℂ (p.coeff m))

theorem reflectWith_def (N : σ → ℕ) (p : MvPolynomial σ ℂ) :
    p.reflectWith N = ∑ m ∈ p.support,
      monomial (Finsupp.equivFunOnFinite.symm fun i ↦ N i - m i) (starRingEnd ℂ (p.coeff m)) :=
  rfl

/-- The canonical *reflection polynomial* $\tilde{p}(z) = z^{\deg p} \overline{p(1/\bar{z})}$. -/
noncomputable def reflection (p : MvPolynomial σ ℂ) : MvPolynomial σ ℂ :=
  p.reflectWith (fun i ↦ p.degreeOf i)

theorem reflection_def (p : MvPolynomial σ ℂ) :
    p.reflection = p.reflectWith (fun i ↦ p.degreeOf i) := rfl

@[simp] theorem reflectWith_zero (N : σ → ℕ) : (0 : MvPolynomial σ ℂ).reflectWith N = 0 := by
  simp [reflectWith]

@[simp] theorem reflection_zero : (0 : MvPolynomial σ ℂ).reflection = 0 := by simp [reflection]

theorem reflectWith_C (N : σ → ℕ) (a : ℂ) :
    (C a : MvPolynomial σ ℂ).reflectWith N =
      monomial (Finsupp.equivFunOnFinite.symm N) (star a) := by
  by_cases ha : a = 0 <;> simp [reflectWith, support_C, ha]

@[simp] theorem reflection_C (a : ℂ) : (C a : MvPolynomial σ ℂ).reflection = C (star a) := by
  rw [reflection_def, reflectWith_C]
  have h0 : (Finsupp.equivFunOnFinite.symm fun i : σ ↦
      (C a : MvPolynomial σ ℂ).degreeOf i) = 0 := by ext i; simp [Finsupp.equivFunOnFinite]
  rw [h0, monomial_zero']

@[simp] theorem reflection_one : (1 : MvPolynomial σ ℂ).reflection = 1 := by
  simpa using reflection_C (σ := σ) 1

theorem eval_reflectWith {N : σ → ℕ} {p : MvPolynomial σ ℂ}
    (hN : ∀ i, p.degreeOf i ≤ N i) {z : σ → ℂ} (hz : ∀ i, z i ≠ 0) :
    eval z (p.reflectWith N) = (∏ i, z i ^ N i) * star (eval (fun i ↦ (star (z i))⁻¹) p) := by
  classical
  rw [reflectWith_def, map_sum]
  conv_rhs => rw [p.as_sum]; rw [map_sum, star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  simp only [eval_monomial, starRingEnd_apply, star_mul']
  have hfm : (Finsupp.equivFunOnFinite.symm fun i ↦ N i - m i).prod (fun i e ↦ z i ^ e) =
      ∏ i, z i ^ (N i - m i) := Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _
  have hmprod : (m.prod fun i e ↦ (star (z i))⁻¹ ^ e) = ∏ i, (star (z i))⁻¹ ^ m i :=
    Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _
  have hpow : (∏ i, z i ^ (N i - m i)) = (∏ i, z i ^ N i) * ∏ i, (z i)⁻¹ ^ m i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_neg,
      ← zpow_add₀ (hz i), Nat.cast_sub ((monomial_le_degreeOf i hm).trans (hN i)), sub_eq_add_neg]
  have hstar : ∀ i : σ, star ((star (z i))⁻¹ ^ m i) = (z i)⁻¹ ^ m i := fun i ↦ by
    rw [star_pow, star_inv₀, star_star]
  rw [hfm, hmprod, star_prod, Finset.prod_congr rfl fun i _ ↦ hstar i, hpow]
  ring

theorem eval_reflectWith_polytorus {N : σ → ℕ} {p : MvPolynomial σ ℂ}
    (hN : ∀ i, p.degreeOf i ≤ N i) {u : σ → ℂ} (hu : u ∈ Complex.polytorus σ) :
    eval u (p.reflectWith N) = (∏ i, u i ^ N i) * star (eval u p) := by
  have hu' := Complex.mem_polytorus_iff.mp hu
  have hne : ∀ i, u i ≠ 0 := fun i ↦ norm_ne_zero_iff.mp (by rw [hu' i]; exact one_ne_zero)
  have hinv : (fun i ↦ (star (u i))⁻¹) = u := funext fun i ↦ (eq_inv_of_mul_eq_one_left (by
    rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu' i]; simp)).symm
  rw [eval_reflectWith hN hne, hinv]

theorem norm_eval_reflectWith_polytorus {N : σ → ℕ} {p : MvPolynomial σ ℂ}
    (hN : ∀ i, p.degreeOf i ≤ N i) {u : σ → ℂ} (hu : u ∈ Complex.polytorus σ) :
    ‖eval u (p.reflectWith N)‖ = ‖eval u p‖ := by
  rw [eval_reflectWith_polytorus hN hu, norm_mul, norm_prod, norm_star,
    Finset.prod_eq_one fun i _ ↦ by rw [norm_pow, Complex.mem_polytorus_iff.mp hu i, one_pow],
    one_mul]

/-- Expansion of `eval z p.reflection` as a sum over `p.support`. -/
theorem eval_reflection_eq_sum (p : MvPolynomial σ ℂ) (z : σ → ℂ) :
    eval z p.reflection = ∑ m ∈ p.support,
      star (p.coeff m) * ∏ i, z i ^ (p.degreeOf i - m i) := by
  classical
  rw [reflection_def, reflectWith_def, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [eval_monomial, starRingEnd_apply]; congr 1
  exact Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _

theorem eval_reflection_of_ne_zero (p : MvPolynomial σ ℂ) {z : σ → ℂ} (hz : ∀ i, z i ≠ 0) :
    eval z p.reflection = (∏ i, z i ^ p.degreeOf i) * star (eval (fun i ↦ (star (z i))⁻¹) p) :=
  eval_reflectWith (fun _ ↦ le_rfl) hz

theorem eval_reflection_polytorus (p : MvPolynomial σ ℂ) {u : σ → ℂ}
    (hu : u ∈ Complex.polytorus σ) :
    eval u p.reflection = (∏ i, u i ^ p.degreeOf i) * star (eval u p) :=
  eval_reflectWith_polytorus (fun _ ↦ le_rfl) hu

theorem norm_eval_reflection_polytorus (p : MvPolynomial σ ℂ) {u : σ → ℂ}
    (hu : u ∈ Complex.polytorus σ) : ‖eval u p.reflection‖ = ‖eval u p‖ :=
  norm_eval_reflectWith_polytorus (fun _ ↦ le_rfl) hu

omit [Fintype σ] in
private lemma isOpen_all_ne_zero [Finite σ] : IsOpen {z : σ → ℂ | ∀ i, z i ≠ 0} := by
  have heq :
      {z : σ → ℂ | ∀ i, z i ≠ 0} = ⋂ i : σ, (fun z : σ → ℂ ↦ z i) ⁻¹' {y : ℂ | y ≠ 0} := by
    ext z; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_ne.preimage (continuous_apply i)

theorem reflectWith_eq_prod_mul_reflection {N : σ → ℕ} {p : MvPolynomial σ ℂ}
    (hN : ∀ i, p.degreeOf i ≤ N i) :
    p.reflectWith N = (∏ i : σ, X i ^ (N i - p.degreeOf i)) * p.reflection := by
  classical
  refine eq_of_eval_eq_on_nonempty_open isOpen_all_ne_zero ⟨fun _ ↦ 1, fun _ ↦ one_ne_zero⟩
    fun z hz ↦ ?_
  rw [map_mul, map_prod, eval_reflectWith hN hz, eval_reflection_of_ne_zero p hz]
  simp only [map_pow, eval_X]
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ by rw [← pow_add, Nat.sub_add_cancel (hN i)]

theorem reflectWith_mul {M N : σ → ℕ} {p q : MvPolynomial σ ℂ}
    (hM : ∀ i, p.degreeOf i ≤ M i) (hN : ∀ i, q.degreeOf i ≤ N i) :
    (p * q).reflectWith (M + N) = p.reflectWith M * q.reflectWith N := by
  have hMN : ∀ i, (p * q).degreeOf i ≤ (M + N) i :=
    fun i ↦ (degreeOf_mul_le i p q).trans (add_le_add (hM i) (hN i))
  refine eq_of_eval_eq_on_nonempty_open isOpen_all_ne_zero ⟨fun _ ↦ 1, fun _ ↦ one_ne_zero⟩
    fun z hz ↦ ?_
  rw [map_mul, eval_reflectWith hMN hz, eval_reflectWith hM hz, eval_reflectWith hN hz,
    map_mul, star_mul']
  rw [show (∏ i : σ, z i ^ (M + N) i) = (∏ i : σ, z i ^ M i) * ∏ i : σ, z i ^ N i by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ ↦ pow_add _ _ _]
  ring

theorem degreeOf_reflectWith_le (N : σ → ℕ) (p : MvPolynomial σ ℂ) (i : σ) :
    (p.reflectWith N).degreeOf i ≤ N i := by
  classical
  refine degreeOf_le_iff.mpr fun e he ↦ ?_
  by_contra hlt
  have hz : (p.reflectWith N).coeff e = 0 := by
    rw [reflectWith_def, coeff_sum]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [coeff_monomial, ite_eq_right_iff]
    intro hme; exfalso; apply hlt
    have hi : e i = N i - m i := congrArg (fun f : σ →₀ ℕ ↦ f i) hme
    rw [hi]; exact Nat.sub_le _ _
  exact mem_support_iff.mp he hz

theorem reflectWith_add {N : σ → ℕ} {p q : MvPolynomial σ ℂ}
    (hp : ∀ i, p.degreeOf i ≤ N i) (hq : ∀ i, q.degreeOf i ≤ N i) :
    (p + q).reflectWith N = p.reflectWith N + q.reflectWith N := by
  have hpq : ∀ i, (p + q).degreeOf i ≤ N i :=
    fun i ↦ (degreeOf_add_le i p q).trans (max_le (hp i) (hq i))
  refine eq_of_eval_eq_on_nonempty_open isOpen_all_ne_zero ⟨fun _ ↦ 1, fun _ ↦ one_ne_zero⟩
    fun z hz ↦ ?_
  rw [map_add, eval_reflectWith hpq hz, eval_reflectWith hp hz, eval_reflectWith hq hz,
    map_add, star_add, mul_add]

theorem reflectWith_neg (N : σ → ℕ) (p : MvPolynomial σ ℂ) :
    (-p).reflectWith N = -(p.reflectWith N) := by
  classical
  rw [reflectWith_def, reflectWith_def, support_neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_neg, neg_apply, map_neg]
  exact map_neg (monomial (Finsupp.equivFunOnFinite.symm fun i ↦ N i - m i)) _

theorem reflectWith_sub {N : σ → ℕ} {p q : MvPolynomial σ ℂ}
    (hp : ∀ i, p.degreeOf i ≤ N i) (hq : ∀ i, q.degreeOf i ≤ N i) :
    (p - q).reflectWith N = p.reflectWith N - q.reflectWith N := by
  rw [sub_eq_add_neg, reflectWith_add hp (fun i ↦ (degreeOf_neg i q).symm ▸ hq i),
    reflectWith_neg, ← sub_eq_add_neg]

theorem reflectWith_C_mul {N : σ → ℕ} (a : ℂ) {p : MvPolynomial σ ℂ}
    (hp : ∀ i, p.degreeOf i ≤ N i) :
    (C a * p).reflectWith N = C (star a) * p.reflectWith N := by
  have h := reflectWith_mul (M := 0) (N := N) (p := C a) (q := p) (fun _ ↦ by simp) hp
  rw [zero_add, reflectWith_C] at h
  have h0 : (monomial (Finsupp.equivFunOnFinite.symm (0 : σ → ℕ)) (star a) : MvPolynomial σ ℂ) =
      C (star a) := by
    have hs : Finsupp.equivFunOnFinite.symm (0 : σ → ℕ) = 0 := by ext i; rfl
    rw [hs, monomial_zero']
  rwa [h0] at h

theorem reflectWith_smul {N : σ → ℕ} (a : ℂ) {p : MvPolynomial σ ℂ}
    (hp : ∀ i, p.degreeOf i ≤ N i) :
    (a • p).reflectWith N = star a • p.reflectWith N := by
  rw [smul_eq_C_mul, smul_eq_C_mul, reflectWith_C_mul a hp]

theorem reflectWith_reflectWith {N : σ → ℕ} {p : MvPolynomial σ ℂ}
    (hp : ∀ i, p.degreeOf i ≤ N i) :
    (p.reflectWith N).reflectWith N = p := by
  refine eq_of_eval_eq_on_nonempty_open isOpen_all_ne_zero ⟨fun _ ↦ 1, fun _ ↦ one_ne_zero⟩
    fun z hz ↦ ?_
  have hw : ∀ i, (star (z i))⁻¹ ≠ 0 := fun i ↦ inv_ne_zero (star_ne_zero.mpr (hz i))
  have hrefl_le : ∀ i, (p.reflectWith N).degreeOf i ≤ N i := degreeOf_reflectWith_le N p
  rw [eval_reflectWith hrefl_le hz, eval_reflectWith hp hw]
  have hinv_back : (fun i ↦ (star ((star (z i))⁻¹))⁻¹) = z := funext fun i ↦ by
    rw [star_inv₀, star_star, inv_inv]
  rw [hinv_back, star_mul', star_star, star_prod]
  have hstar_inv : ∀ i : σ, star (((star (z i))⁻¹) ^ N i) = (z i)⁻¹ ^ N i := fun i ↦ by
    rw [star_pow, star_inv₀, star_star]
  rw [Finset.prod_congr rfl fun i _ ↦ hstar_inv i, ← mul_assoc, ← Finset.prod_mul_distrib]
  have hone : (∏ i : σ, z i ^ N i * (z i)⁻¹ ^ N i) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by rw [← mul_pow, mul_inv_cancel₀ (hz i), one_pow]
  rw [hone, one_mul]

@[simp] theorem reflection_mul (p q : MvPolynomial σ ℂ) :
    (p * q).reflection = p.reflection * q.reflection := by
  by_cases hp : p = 0; · simp [hp]
  by_cases hq : q = 0; · simp [hq]
  rw [reflection_def, show (fun i ↦ (p * q).degreeOf i) =
      (fun i ↦ p.degreeOf i) + fun i ↦ q.degreeOf i from funext fun _ ↦ degreeOf_mul_eq hp hq]
  exact reflectWith_mul (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)

@[simp] theorem reflection_pow (p : MvPolynomial σ ℂ) (n : ℕ) :
    (p ^ n).reflection = p.reflection ^ n := by
  induction n with | zero => simp | succ n ih => rw [pow_succ, reflection_mul, ih, pow_succ]

@[simp] theorem reflection_monomial (s : σ →₀ ℕ) (a : ℂ) :
    (monomial s a : MvPolynomial σ ℂ).reflection = C (star a) := by
  classical
  by_cases ha : a = 0
  · simp [ha]
  · rw [reflection_def, reflectWith_def, support_monomial]
    simp only [ha, ↓reduceIte, Finset.sum_singleton, coeff_monomial]
    have hsub : (Finsupp.equivFunOnFinite.symm fun i ↦ (monomial s a).degreeOf i - s i) = 0 := by
      ext i; simp [Finsupp.equivFunOnFinite, degreeOf_monomial_eq s i ha]
    rw [hsub, monomial_zero', starRingEnd_apply]

@[simp] theorem reflection_X (i : σ) : (X i : MvPolynomial σ ℂ).reflection = 1 := by
  simpa [← X_pow_eq_monomial] using reflection_monomial (Finsupp.single i 1) (1 : ℂ)

theorem reflection_X_pow (i : σ) (k : ℕ) :
    (X i ^ k : MvPolynomial σ ℂ).reflection = 1 := by simp

theorem reflection_C_mul (a : ℂ) (p : MvPolynomial σ ℂ) :
    (C a * p).reflection = C (star a) * p.reflection := by rw [reflection_mul, reflection_C]

@[simp] theorem reflection_smul (a : ℂ) (p : MvPolynomial σ ℂ) :
    (a • p).reflection = star a • p.reflection := by
  rw [smul_eq_C_mul, smul_eq_C_mul, reflection_C_mul]

theorem coeff_reflection (p : MvPolynomial σ ℂ) (e : σ →₀ ℕ) :
    p.reflection.coeff e =
      if ∀ i, e i ≤ p.degreeOf i then
        star (p.coeff (Finsupp.equivFunOnFinite.symm fun i ↦ p.degreeOf i - e i))
      else 0 := by
  classical
  rw [reflection_def, reflectWith_def, coeff_sum]; simp_rw [coeff_monomial, starRingEnd_apply]
  split_ifs with he
  · let m₀ : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ p.degreeOf i - e i
    have hm₀_eq : ∀ m ∈ p.support,
        (e = Finsupp.equivFunOnFinite.symm fun i ↦ p.degreeOf i - m i) ↔ m = m₀ := by
      intro m hm; constructor
      · intro h; ext i
        have hi : e i = p.degreeOf i - m i := congrArg (fun f : σ →₀ ℕ ↦ f i) h
        have hm_le := monomial_le_degreeOf i hm
        change m i = p.degreeOf i - e i; omega
      · rintro rfl; ext i
        have := he i
        change e i = p.degreeOf i - (p.degreeOf i - e i); omega
    by_cases hm₀_mem : m₀ ∈ p.support
    · rw [Finset.sum_eq_single m₀]
      · rw [ite_eq_left ((hm₀_eq m₀ hm₀_mem).mpr rfl)]
      · intro m hm hmm₀; simp [(hm₀_eq m hm).not.mpr hmm₀]
      · intro h; exact (h hm₀_mem).elim
    · rw [notMem_support_iff.mp hm₀_mem, star_zero]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [ite_eq_right_iff]; intro h; exfalso; exact hm₀_mem (((hm₀_eq m hm).mp h) ▸ hm)
  · refine Finset.sum_eq_zero fun m _ ↦ ?_
    simp only [ite_eq_right_iff]; intro h; exfalso; apply he; intro i
    have hi : e i = p.degreeOf i - m i := congrArg (fun f : σ →₀ ℕ ↦ f i) h
    rw [hi]; exact Nat.sub_le _ _

@[simp] theorem reflection_eq_zero_iff (p : MvPolynomial σ ℂ) : p.reflection = 0 ↔ p = 0 := by
  constructor
  · intro h; by_contra hp; obtain ⟨m, hm⟩ := support_nonempty.mpr hp
    let e : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ p.degreeOf i - m i
    have he_le : ∀ i, e i ≤ p.degreeOf i := fun _ ↦ Nat.sub_le _ _
    have hcoeff := congrArg (fun q : MvPolynomial σ ℂ ↦ q.coeff e) h
    rw [coeff_reflection] at hcoeff
    split_ifs at hcoeff
    have hm_eq : (Finsupp.equivFunOnFinite.symm fun i ↦ p.degreeOf i - e i) = m := by
      ext i; have := monomial_le_degreeOf i hm
      change p.degreeOf i - (p.degreeOf i - m i) = m i; omega
    rw [hm_eq] at hcoeff
    have hzero : (0 : MvPolynomial σ ℂ).coeff e = 0 := by simp
    rw [hzero, star_eq_zero] at hcoeff
    exact mem_support_iff.mp hm hcoeff
  · rintro rfl; exact reflection_zero

theorem reflection_ne_zero {p : MvPolynomial σ ℂ} (hp : p ≠ 0) : p.reflection ≠ 0 :=
  mt (reflection_eq_zero_iff p).mp hp

theorem not_X_dvd_reflection {p : MvPolynomial σ ℂ} (hp : p ≠ 0) (i : σ) :
    ¬ X i ∣ p.reflection := by
  classical
  obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup p.support (support_nonempty.mpr hp)
    (fun s : σ →₀ ℕ ↦ s i)
  have hdeg : p.degreeOf i = m i := by rw [degreeOf_eq_sup, ← hsup]
  let e : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ p.degreeOf j - m j
  have hei : e i = 0 := by change p.degreeOf i - m i = 0; omega
  have he_le : ∀ j, e j ≤ p.degreeOf j := fun _ ↦ Nat.sub_le _ _
  have hm_eq : (Finsupp.equivFunOnFinite.symm fun j ↦ p.degreeOf j - e j) = m := by
    ext j; have := monomial_le_degreeOf j hm
    change p.degreeOf j - (p.degreeOf j - m j) = m j; omega
  have hcoeff : p.reflection.coeff e ≠ 0 := by
    rw [coeff_reflection]
    split_ifs
    rw [hm_eq]
    exact star_ne_zero.mpr (mem_support_iff.mp hm)
  intro hdvd; exact MvPolynomial.X_dvd_iff.mp hdvd e (mem_support_iff.mpr hcoeff) hei

theorem degreeOf_reflection_le (i : σ) (p : MvPolynomial σ ℂ) :
    p.reflection.degreeOf i ≤ p.degreeOf i := by
  refine degreeOf_le_iff.mpr fun e he ↦ ?_
  rw [mem_support_iff, coeff_reflection] at he
  by_contra hlt
  have hnot : ¬ ∀ j, e j ≤ p.degreeOf j := fun h ↦ hlt (h i)
  simp [hnot] at he

theorem degreeOf_reflection_eq {p : MvPolynomial σ ℂ} {i : σ} (hi : ¬ X i ∣ p) :
    p.reflection.degreeOf i = p.degreeOf i := by
  have hne : ∃ m ∈ p.support, m i = 0 := by
    by_contra h; push Not at h; exact hi (MvPolynomial.X_dvd_iff.mpr h)
  obtain ⟨m, hm, hmi⟩ := hne
  let e : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ p.degreeOf j - m j
  have hei : e i = p.degreeOf i := by change p.degreeOf i - m i = p.degreeOf i; omega
  have he_le : ∀ j, e j ≤ p.degreeOf j := fun _ ↦ Nat.sub_le _ _
  have hm_eq : (Finsupp.equivFunOnFinite.symm fun j ↦ p.degreeOf j - e j) = m := by
    ext j; have := monomial_le_degreeOf j hm
    change p.degreeOf j - (p.degreeOf j - m j) = m j; omega
  have he_supp : e ∈ p.reflection.support := by
    rw [mem_support_iff, coeff_reflection]
    split_ifs
    rw [hm_eq]
    exact star_ne_zero.mpr (mem_support_iff.mp hm)
  exact le_antisymm (degreeOf_reflection_le i p) (hei ▸ monomial_le_degreeOf i he_supp)

theorem reflection_reflection {p : MvPolynomial σ ℂ} (hp : ∀ i, ¬ X i ∣ p) :
    p.reflection.reflection = p := by
  ext m
  by_cases hle : ∀ i, m i ≤ p.degreeOf i
  · have hdeg : ∀ i, p.reflection.degreeOf i = p.degreeOf i := fun i ↦ degreeOf_reflection_eq (hp i)
    have hle' : ∀ i, m i ≤ p.reflection.degreeOf i := fun i ↦ (hdeg i).symm ▸ hle i
    rw [coeff_reflection]
    split_ifs
    · simp_rw [hdeg]
      rw [coeff_reflection]
      split_ifs with h2
      · rw [star_star]; congr 1; ext i; have := hle i
        change p.degreeOf i - (p.degreeOf i - m i) = m i; omega
      · exfalso; apply h2; intro i; exact Nat.sub_le _ _
  · have hm_not : m ∉ p.support := fun hm ↦ hle (fun i ↦ monomial_le_degreeOf i hm)
    rw [notMem_support_iff.mp hm_not, coeff_reflection]
    have hnot : ¬ ∀ i, m i ≤ p.reflection.degreeOf i :=
      fun h ↦ hle fun i ↦ (h i).trans (degreeOf_reflection_le i p)
    simp [hnot]

theorem exists_monomial_mul_not_X_dvd {p : MvPolynomial σ ℂ} (hp : p ≠ 0) :
    ∃ (α : σ → ℕ) (p₀ : MvPolynomial σ ℂ),
      p = (∏ i, X i ^ α i) * p₀ ∧ p₀ ≠ 0 ∧ (∀ i, ¬ X i ∣ p₀) ∧
        p.reflection = p₀.reflection ∧ p.reflection.reflection = p₀ := by
  obtain ⟨k, p₀, hp_eq', hnot_dvd⟩ := exists_eq_monomial_mul_and_forall_not_X_dvd hp
  have hprod_eq : (monomial k (1 : ℂ) : MvPolynomial σ ℂ) = ∏ i, X i ^ k i := by
    rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
  have hp_eq : p = (∏ i, X i ^ k i) * p₀ := hprod_eq ▸ hp_eq'
  have hp₀_ne : p₀ ≠ 0 := fun h0 ↦ hp (by rw [hp_eq, h0, mul_zero])
  have hrefl_eq : p.reflection = p₀.reflection := by
    rw [hp_eq', reflection_mul, reflection_monomial, star_one, map_one, one_mul]
  exact ⟨fun i ↦ k i, p₀, hp_eq, hp₀_ne, hnot_dvd, hrefl_eq,
    hrefl_eq ▸ reflection_reflection hnot_dvd⟩

end Reflection

end MvPolynomial
