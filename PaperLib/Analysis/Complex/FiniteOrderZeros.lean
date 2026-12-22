module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.Complex.FiniteOrder

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.BorelCaratheodory
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.GrowthOrder.Logarithmic
import TauCeti.Analysis.Complex.Liouville
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Growth

/-!
# Finite-Zero Hadamard Factorization and Finite-Order Growth of `1 / Γ`

This module establishes the finite-zero case of Hadamard's factorization theorem for entire and
finitely meromorphic functions of finite order, together with the order-one growth of the entire
reciprocal Euler Gamma function `z ↦ (Complex.Gamma z)⁻¹`.

For any entire function `H : ℂ → ℂ`, Borel–Carathéodory (`Differentiable.isBigO_of_cexp_isBigO`)
combined with the polynomial Liouville theorem
(`Differentiable.exists_eq_polynomial_eval_of_isLittleO_pow`) shows that `exp ∘ H` has order at
most `A` if and only if `H` is a polynomial of degree at most `⌊A⌋₊`. Pulling back through a
global holomorphic logarithm on `ℂ` classifies all zero-free entire functions of order at most `A`
(and hence of finite order). Iterated division by linear factors via `dslope` factors out any
finite zero set of a nonzero entire function as a monic polynomial times a zero-free entire
function, yielding the finite-zero Hadamard factorization `f z = P.eval z * exp (Q.eval z)` and its
corollary for meromorphic functions with finitely many poles and zeros.

## Main declarations

* `Complex.orderLE_cexp_polynomial_eval`, `Complex.isFiniteOrder_cexp_polynomial_eval`:
  `z ↦ Complex.exp (Q.eval z)` has order at most `Q.natDegree` and hence finite order.
* `Complex.exists_eq_polynomial_eval_of_orderLE_cexp`,
  `Complex.orderLE_cexp_comp_iff_polynomial`, `Complex.isFiniteOrder_cexp_comp_iff`:
  classification of entire exponents `H` for which `exp ∘ H` has order at most `A` or finite order.
* `Complex.exists_eq_cexp_polynomial_of_orderLE_forall_ne_zero`,
  `Complex.exists_eq_cexp_polynomial_of_isFiniteOrder_forall_ne_zero`:
  classification of zero-free entire functions of order at most `A` or finite order.
* `Differentiable.exists_monic_polynomial_mul_of_finite_zeros`:
  factoring out the finite zero set of a nonzero entire function as a monic polynomial times a
  zero-free entire function.
* `Complex.exists_eq_polynomial_mul_cexp_of_orderLE_finite_zeros`,
  `Complex.exists_eq_polynomial_mul_cexp_of_isFiniteOrder_finite_zeros`,
  `Complex.exists_eq_rat_mul_cexp_of_isFiniteOrder_finite_zeros`:
  finite-zero Hadamard factorization for entire and finitely meromorphic functions of finite order.
* `Complex.orderLE_inv_Gamma`, `Complex.isFiniteOrder_inv_Gamma`:
  the reciprocal Gamma function has order at most `1` and finite order.
* `Complex.orderLE_cexp_sq`, `Complex.not_orderLE_cexp_sq_one`, `Complex.isFiniteOrder_cexp_sq`,
  `Complex.not_exists_polynomial_mul_cexp_cexp_cexp`, `Complex.orderLE_csin`,
  `Complex.isFiniteOrder_csin`, `Complex.infinite_zeros_csin`,
  `Complex.not_exists_polynomial_mul_cexp_csin`, `Complex.infinite_zeros_inv_Gamma`:
  positive and negative witnesses demonstrating sharpness of the order and finite-zero hypotheses.

## References

* Sebastian Eterović, Adele Padgett, *Some equations involving the gamma function*,
  arXiv:2310.01658 (2023) (source licensed under CC BY 4.0).
-/

public section

open Complex Filter Bornology Topology Asymptotics TauCeti

/-! ### Polynomial exponentials and zero-free entire functions of finite order -/

namespace Complex

/-- For every complex polynomial `Q`, the exponential `z ↦ exp (Q.eval z)` has order at most
`Q.natDegree`. -/
private theorem orderLE_cexp_polynomial_eval (Q : Polynomial ℂ) :
    OrderLE (fun z ↦ Complex.exp (Q.eval z)) Q.natDegree := by
  rw [orderLE_def]
  intro A' hA'
  obtain ⟨C, hC, hQ⟩ := Q.isBigO_cobounded_pow_natDegree.exists_pos
  have hbound : (fun z ↦ Complex.exp (Q.eval z)) =O[cobounded ℂ]
      fun z ↦ Real.exp (C * ‖z‖ ^ (Q.natDegree : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hQ.bound] with z hz
    simp only [Complex.norm_exp, Real.norm_eq_abs, Real.abs_exp, one_mul, Real.exp_le_exp,
      Real.rpow_natCast]
    calc
      (Q.eval z).re ≤ ‖Q.eval z‖ := Complex.re_le_norm _
      _ ≤ C * ‖z ^ Q.natDegree‖ := hz
      _ = C * ‖z‖ ^ Q.natDegree := by rw [norm_pow]
  exact hbound.trans (isBigO_exp_mul_norm_rpow C hA')

/-- For every complex polynomial `Q`, the exponential `z ↦ exp (Q.eval z)` has finite order. -/
private theorem isFiniteOrder_cexp_polynomial_eval (Q : Polynomial ℂ) :
    IsFiniteOrder (fun z ↦ Complex.exp (Q.eval z)) :=
  (orderLE_cexp_polynomial_eval Q).isFiniteOrder

/-- If `H` is entire and `z ↦ exp (H z)` has order at most `A`, then `H` is a polynomial of degree
at most `⌊A⌋₊`. -/
theorem exists_eq_polynomial_eval_of_orderLE_cexp {H : ℂ → ℂ} {A : ℝ}
    (h : OrderLE (fun z ↦ Complex.exp (H z)) A) (hH : Differentiable ℂ H) :
    ∃ Q : Polynomial ℂ, Q.natDegree ≤ ⌊A⌋₊ ∧ H = Q.eval := by
  set n : ℕ := ⌊A⌋₊
  set p : ℝ := (max A 0 + ((n + 1 : ℕ) : ℝ)) / 2
  have hmax_lt : max A 0 < ((n + 1 : ℕ) : ℝ) := by
    apply max_lt
    · by_cases hA : 0 ≤ A
      · simpa [n] using Nat.lt_floor_add_one A
      · push Not at hA
        exact hA.trans (by positivity)
    · positivity
  have hAp : A < p := by
    have hle : A ≤ max A 0 := le_max_left A 0
    dsimp only [p]
    linarith
  have hp0 : 0 ≤ p := by
    have hle : 0 ≤ max A 0 := le_max_right A 0
    dsimp only [p]
    linarith
  have hpn : p < ((n + 1 : ℕ) : ℝ) := by
    dsimp only [p]
    linarith
  have hO : H =O[cobounded ℂ] fun z ↦ ‖z‖ ^ p :=
    hH.isBigO_of_cexp_isBigO hp0 (h.isBigO hAp)
  have hr_real : (fun r : ℝ ↦ r ^ p) =o[atTop] fun r ↦ r ^ (n + 1) := by
    have hgf : ∀ᶠ r : ℝ in atTop, r ^ (n + 1) = 0 → r ^ p = 0 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr hz
      exact False.elim ((pow_ne_zero (n + 1) hr.ne') hz)
    refine (isLittleO_iff_tendsto' hgf).mpr ?_
    refine (tendsto_rpow_neg_atTop (sub_pos.mpr hpn)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [← Real.rpow_natCast, ← Real.rpow_sub hr]
    congr 1
    ring
  have hr : (fun z : ℂ ↦ ‖z‖ ^ p) =o[cobounded ℂ] fun z ↦ ‖z‖ ^ (n + 1) :=
    (hr_real.comp_tendsto tendsto_norm_cobounded_atTop).congr (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hnorm : (fun z : ℂ ↦ ‖z‖ ^ (n + 1)) =O[cobounded ℂ] fun z ↦ z ^ (n + 1) :=
    isBigO_of_le _ fun z ↦ by simp [norm_pow]
  exact hH.exists_eq_polynomial_eval_of_isLittleO_pow (hO.trans_isLittleO (hr.trans_isBigO hnorm))

/-- For an entire function `H` and any `A : ℝ`, `z ↦ exp (H z)` has order at most `A` if and only
if `H` is a polynomial of degree at most `⌊A⌋₊`. -/
theorem orderLE_cexp_comp_iff_polynomial {H : ℂ → ℂ} (hH : Differentiable ℂ H) {A : ℝ} :
    OrderLE (fun z ↦ Complex.exp (H z)) A ↔
      ∃ Q : Polynomial ℂ, Q.natDegree ≤ ⌊A⌋₊ ∧ H = Q.eval := by
  constructor
  · intro h
    exact exists_eq_polynomial_eval_of_orderLE_cexp h hH
  · rintro ⟨Q, hQ, rfl⟩
    by_cases hA : 0 ≤ A
    · have hdeg : (Q.natDegree : ℝ) ≤ A :=
        (Nat.cast_le.mpr hQ).trans (Nat.floor_le hA)
      exact (orderLE_cexp_polynomial_eval Q).mono hdeg
    · push Not at hA
      have hfloor : ⌊A⌋₊ = 0 := Nat.floor_of_nonpos hA.le
      have hdeg0 : Q.natDegree = 0 := Nat.le_zero.mp (hfloor ▸ hQ)
      have hconst : (fun z ↦ Complex.exp (Q.eval z)) = fun _ ↦ Complex.exp (Q.coeff 0) := by
        ext z
        conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
        simp
      rw [hconst]
      exact orderLE_const _ A

/-- For an entire function `H`, `z ↦ exp (H z)` has finite order if and only if `H` is a
polynomial. -/
theorem isFiniteOrder_cexp_comp_iff {H : ℂ → ℂ} (hH : Differentiable ℂ H) :
    IsFiniteOrder (fun z ↦ Complex.exp (H z)) ↔ ∃ Q : Polynomial ℂ, H = Q.eval := by
  constructor
  · intro h
    obtain ⟨A, hA⟩ := isFiniteOrder_def.mp h
    obtain ⟨Q, -, rfl⟩ := exists_eq_polynomial_eval_of_orderLE_cexp hA hH
    exact ⟨Q, rfl⟩
  · rintro ⟨Q, rfl⟩
    exact isFiniteOrder_cexp_polynomial_eval Q

/-- Every zero-free entire function of order at most `A` is the exponential of a polynomial of
degree at most `⌊A⌋₊`. -/
theorem exists_eq_cexp_polynomial_of_orderLE_forall_ne_zero {f : ℂ → ℂ} {A : ℝ}
    (h : OrderLE f A) (hf : Differentiable ℂ f) (hf0 : ∀ z, f z ≠ 0) :
    ∃ Q : Polynomial ℂ, Q.natDegree ≤ ⌊A⌋₊ ∧ ∀ z, f z = Complex.exp (Q.eval z) := by
  obtain ⟨H, hH, heq⟩ := exists_differentiableOn_eqOn_exp_comp
    (convex_univ.isSimplyConnected Set.univ_nonempty) isOpen_univ hf.differentiableOn
    (by simpa only [Set.mem_image, Set.mem_univ, true_and, not_exists] using hf0)
  have he : (fun z ↦ Complex.exp (H z)) = f := funext fun z ↦ heq (Set.mem_univ z)
  obtain ⟨Q, hQ, hHQ⟩ := exists_eq_polynomial_eval_of_orderLE_cexp
    (he.symm ▸ h : OrderLE (fun z ↦ Complex.exp (H z)) A) (differentiableOn_univ.mp hH)
  exact ⟨Q, hQ, fun z ↦ (heq (Set.mem_univ z)).symm.trans (congrArg Complex.exp (congrFun hHQ z))⟩

/-- Every zero-free entire function of finite order is the exponential of a polynomial. -/
theorem exists_eq_cexp_polynomial_of_isFiniteOrder_forall_ne_zero {f : ℂ → ℂ}
    (h : IsFiniteOrder f) (hf : Differentiable ℂ f) (hf0 : ∀ z, f z ≠ 0) :
    ∃ Q : Polynomial ℂ, ∀ z, f z = Complex.exp (Q.eval z) := by
  obtain ⟨A, hA⟩ := isFiniteOrder_def.mp h
  obtain ⟨Q, -, hQ⟩ := exists_eq_cexp_polynomial_of_orderLE_forall_ne_zero hA hf hf0
  exact ⟨Q, hQ⟩

end Complex

/-! ### Factoring out finite zero sets of entire functions -/

namespace Differentiable

private theorem analyticOrderAt_ne_top_of_exists_ne_zero {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hne : ∃ z, f z ≠ 0) (a : ℂ) :
    analyticOrderAt f a ≠ ⊤ := by
  obtain ⟨z₀, hz₀⟩ := hne
  have han : AnalyticOnNhd ℂ f Set.univ := fun z _ ↦ hf.analyticAt z
  have hz₀_ne : analyticOrderAt f z₀ ≠ ⊤ := by
    rw [(hf.analyticAt z₀).analyticOrderAt_eq_zero.mpr hz₀]
    simp
  exact han.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ z₀) (Set.mem_univ a) hz₀_ne

private theorem exists_monic_polynomial_mul_of_sum_order {n : ℕ} {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hne : ∃ z, f z ≠ 0) (hfin : {z : ℂ | f z = 0}.Finite)
    (hsum : ∑ a ∈ hfin.toFinset, analyticOrderNatAt f a = n) :
    ∃ (P : Polynomial ℂ) (g : ℂ → ℂ),
      P.Monic ∧ Differentiable ℂ g ∧ (∀ z, g z ≠ 0) ∧ ∀ z, f z = P.eval z * g z := by
  induction n generalizing f with
  | zero =>
    refine ⟨1, f, Polynomial.monic_one, hf, fun z hz ↦ ?_, fun z ↦ by simp⟩
    have hz_mem : z ∈ hfin.toFinset := hfin.mem_toFinset.mpr hz
    have hord_zero : analyticOrderNatAt f z = 0 :=
      Finset.sum_eq_zero_iff.mp hsum z hz_mem
    have hne_top : analyticOrderAt f z ≠ ⊤ := hf.analyticOrderAt_ne_top_of_exists_ne_zero hne z
    have hord_enat : analyticOrderAt f z = 0 := by
      rw [← Nat.cast_analyticOrderNatAt hne_top, hord_zero, Nat.cast_zero]
    exact ((hf.analyticAt z).analyticOrderAt_eq_zero.mp hord_enat) hz
  | succ n ih =>
    have hS_ne : hfin.toFinset.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [h] at hsum
    obtain ⟨a, ha_mem⟩ := hS_ne
    have ha : f a = 0 := hfin.mem_toFinset.mp ha_mem
    let f₁ : ℂ → ℂ := dslope f a
    have hf₁ : Differentiable ℂ f₁ :=
      differentiableOn_univ.mp ((differentiableOn_dslope Filter.univ_mem).mpr hf.differentiableOn)
    have hfac : ∀ z, f z = (z - a) * f₁ z := fun z ↦ by
      have h := sub_smul_dslope f a z
      rw [ha, sub_zero, smul_eq_mul] at h
      exact h.symm
    have hne₁ : ∃ z, f₁ z ≠ 0 := by
      obtain ⟨z, hz⟩ := hne
      refine ⟨z, fun hz₁ ↦ hz ?_⟩
      rw [hfac z, hz₁, mul_zero]
    have hsub : {z : ℂ | f₁ z = 0} ⊆ {z : ℂ | f z = 0} := fun z hz ↦ by
      change f z = 0
      rw [hfac z, hz, mul_zero]
    have hfin₁ : {z : ℂ | f₁ z = 0}.Finite := hfin.subset hsub
    have hfun_eq : f = (fun z ↦ z - a) * f₁ := funext hfac
    have hord_mul : ∀ z, analyticOrderNatAt f z =
        analyticOrderNatAt (fun w ↦ w - a) z + analyticOrderNatAt f₁ z := fun z ↦ by
      rw [hfun_eq]
      exact analyticOrderNatAt_mul
        ((differentiable_id.sub (differentiable_const a)).analyticAt z) (hf₁.analyticAt z)
        (by
          have hlin : Differentiable ℂ (fun w : ℂ ↦ w - a) :=
            differentiable_id.sub (differentiable_const a)
          exact hlin.analyticOrderAt_ne_top_of_exists_ne_zero ⟨a + 1, by ring_nf; norm_num⟩ z)
        (hf₁.analyticOrderAt_ne_top_of_exists_ne_zero hne₁ z)
    have hlin_a : analyticOrderNatAt (fun w : ℂ ↦ w - a) a = 1 := by
      have h1 : analyticOrderAt (fun w : ℂ ↦ w - a) a = 1 := by
        have h := (analyticAt_id.sub analyticAt_const).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
          (sub_self a) (by simp)
        exact h
      simp [analyticOrderNatAt, h1]
    have hlin_ne : ∀ z, z ≠ a → analyticOrderNatAt (fun w : ℂ ↦ w - a) z = 0 := fun z hz ↦ by
      have h0 : analyticOrderAt (fun w : ℂ ↦ w - a) z = 0 :=
        (analyticAt_id.sub analyticAt_const).analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hz)
      simp [analyticOrderNatAt, h0]
    have hsum_eq : ∑ z ∈ hfin₁.toFinset, analyticOrderNatAt f₁ z =
        ∑ z ∈ hfin.toFinset, analyticOrderNatAt f₁ z := by
      refine Finset.sum_subset (fun z hz ↦ hfin.mem_toFinset.mpr (hsub (hfin₁.mem_toFinset.mp hz)))
        fun z _ hz_not ↦ ?_
      have hfz : f₁ z ≠ 0 := by simpa [Set.Finite.mem_toFinset] using hz_not
      have h0 : analyticOrderAt f₁ z = 0 := (hf₁.analyticAt z).analyticOrderAt_eq_zero.mpr hfz
      simp [analyticOrderNatAt, h0]
    have hsum₁ : ∑ z ∈ hfin₁.toFinset, analyticOrderNatAt f₁ z = n := by
      have hsplit : ∑ z ∈ hfin.toFinset, analyticOrderNatAt f z =
          1 + ∑ z ∈ hfin.toFinset, analyticOrderNatAt f₁ z := by
        calc
          ∑ z ∈ hfin.toFinset, analyticOrderNatAt f z
              = ∑ z ∈ hfin.toFinset,
                  (analyticOrderNatAt (fun w : ℂ ↦ w - a) z + analyticOrderNatAt f₁ z) :=
                Finset.sum_congr rfl fun z _ ↦ hord_mul z
          _ = (∑ z ∈ hfin.toFinset, analyticOrderNatAt (fun w : ℂ ↦ w - a) z) +
                ∑ z ∈ hfin.toFinset, analyticOrderNatAt f₁ z := Finset.sum_add_distrib
          _ = 1 + ∑ z ∈ hfin.toFinset, analyticOrderNatAt f₁ z := by
                congr 1
                rw [Finset.sum_eq_single a (fun z _ hza ↦ hlin_ne z hza)
                  (fun h ↦ False.elim (h ha_mem)), hlin_a]
      omega
    obtain ⟨P₁, g, hP₁_monic, hg, hg0, hfg₁⟩ := ih hf₁ hne₁ hfin₁ hsum₁
    refine ⟨(Polynomial.X - Polynomial.C a) * P₁, g, (Polynomial.monic_X_sub_C a).mul hP₁_monic,
      hg, hg0, fun z ↦ ?_⟩
    rw [hfac z, hfg₁ z, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, mul_assoc]

/-- Every nonzero entire function with finitely many zeros factors as a monic polynomial times a
zero-free entire function. -/
theorem exists_monic_polynomial_mul_of_finite_zeros {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hne : ∃ z, f z ≠ 0) (hfin : {z : ℂ | f z = 0}.Finite) :
    ∃ (P : Polynomial ℂ) (g : ℂ → ℂ),
      P.Monic ∧ Differentiable ℂ g ∧ (∀ z, g z ≠ 0) ∧ ∀ z, f z = P.eval z * g z :=
  hf.exists_monic_polynomial_mul_of_sum_order hne hfin rfl

end Differentiable

/-! ### Finite-zero Hadamard factorization -/

namespace Complex

private theorem orderLE_of_polynomial_mul {p : Polynomial ℂ} {f : ℂ → ℂ} {A : ℝ}
    (hp : p ≠ 0) (h : OrderLE (fun z ↦ p.eval z * f z) A) : OrderLE f A := by
  have hpoly := Polynomial.isBigO_cobounded_of_degree_le
    (P := (1 : Polynomial ℂ)) (Q := p) (by simpa using Polynomial.zero_le_degree_iff.mpr hp)
  have hmul : f =O[cobounded ℂ] fun z ↦ p.eval z * f z := by
    simpa using hpoly.mul (isBigO_refl f (cobounded ℂ))
  exact hmul.orderLE h

/-- **Finite-zero Hadamard factorization (fixed order).** Every nonzero entire function of order at
most `A` with finitely many zeros has the form `f z = P.eval z * exp (Q.eval z)` with `P ≠ 0` and
`Q.natDegree ≤ ⌊A⌋₊`. -/
theorem exists_eq_polynomial_mul_cexp_of_orderLE_finite_zeros {f : ℂ → ℂ} {A : ℝ}
    (h : OrderLE f A) (hf : Differentiable ℂ f) (hne : ∃ z, f z ≠ 0)
    (hfin : {z : ℂ | f z = 0}.Finite) :
    ∃ P Q : Polynomial ℂ, P ≠ 0 ∧ Q.natDegree ≤ ⌊A⌋₊ ∧
      ∀ z, f z = P.eval z * Complex.exp (Q.eval z) := by
  obtain ⟨P, g, hP_monic, hg, hg0, hfg⟩ :=
    hf.exists_monic_polynomial_mul_of_finite_zeros hne hfin
  have hfg_eq : (fun z ↦ P.eval z * g z) = f := (funext hfg).symm
  have hord_g : OrderLE g A := orderLE_of_polynomial_mul hP_monic.ne_zero (hfg_eq.symm ▸ h)
  obtain ⟨Q, hQ_deg, hQg⟩ := exists_eq_cexp_polynomial_of_orderLE_forall_ne_zero hord_g hg hg0
  exact ⟨P, Q, hP_monic.ne_zero, hQ_deg, fun z ↦ (hfg z).trans (by rw [hQg z])⟩

/-- **Finite-zero Hadamard factorization (finite order).** Every nonzero entire function of finite
order with finitely many zeros has the form `f z = P.eval z * exp (Q.eval z)` for polynomials
`P, Q : Polynomial ℂ` with `P ≠ 0`. -/
theorem exists_eq_polynomial_mul_cexp_of_isFiniteOrder_finite_zeros {f : ℂ → ℂ}
    (h : IsFiniteOrder f) (hf : Differentiable ℂ f) (hne : ∃ z, f z ≠ 0)
    (hfin : {z : ℂ | f z = 0}.Finite) :
    ∃ P Q : Polynomial ℂ, P ≠ 0 ∧ ∀ z, f z = P.eval z * Complex.exp (Q.eval z) := by
  obtain ⟨A, hA⟩ := isFiniteOrder_def.mp h
  obtain ⟨P, Q, hP, -, hPQ⟩ := exists_eq_polynomial_mul_cexp_of_orderLE_finite_zeros hA hf hne hfin
  exact ⟨P, Q, hP, hPQ⟩

/-- **Finite-zero Hadamard factorization for finitely meromorphic functions.** If `h ≠ 0` is a
polynomial clearing the poles of `f` so that `h * f` is a nonzero entire function of finite order
and `f` has only finitely many zeros outside the roots of `h`, then away from the roots of `h`,
`f z = (P.eval z / h.eval z) * exp (Q.eval z)` for polynomials `P, Q` with `P ≠ 0`. -/
theorem exists_eq_rat_mul_cexp_of_isFiniteOrder_finite_zeros {f : ℂ → ℂ} {h : Polynomial ℂ}
    (hh : h ≠ 0) (hf : Differentiable ℂ fun z ↦ h.eval z * f z)
    (hord : IsFiniteOrder fun z ↦ h.eval z * f z) (hne : ∃ z, h.eval z * f z ≠ 0)
    (hfin : {z : ℂ | h.eval z ≠ 0 ∧ f z = 0}.Finite) :
    ∃ P Q : Polynomial ℂ, P ≠ 0 ∧
      ∀ z, h.eval z ≠ 0 → f z = (P.eval z / h.eval z) * Complex.exp (Q.eval z) := by
  have hroots : {z : ℂ | h.eval z = 0}.Finite := by
    refine (h.roots.toFinset.finite_toSet).subset fun z hz ↦ ?_
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hh).mpr hz)
  have hfin_prod : {z : ℂ | h.eval z * f z = 0}.Finite := by
    refine (hroots.union hfin).subset fun z hz ↦ ?_
    rcases mul_eq_zero.mp hz with hh0 | hf0
    · exact Or.inl hh0
    · by_cases hh0 : h.eval z = 0
      · exact Or.inl hh0
      · exact Or.inr ⟨hh0, hf0⟩
  obtain ⟨P, Q, hP, hPQ⟩ :=
    exists_eq_polynomial_mul_cexp_of_isFiniteOrder_finite_zeros hord hf hne hfin_prod
  refine ⟨P, Q, hP, fun z hz ↦ ?_⟩
  have heq := hPQ z
  rw [div_mul_eq_mul_div, eq_div_iff hz, mul_comm]
  exact heq

/-! ### Finite order of the reciprocal Gamma function -/

/-- The entire reciprocal Gamma function `z ↦ (Complex.Gamma z)⁻¹` has order at most `1`. -/
theorem orderLE_inv_Gamma : OrderLE (fun z ↦ (Complex.Gamma z)⁻¹) 1 :=
  orderLE_one_of_norm_le_exp_mul_log Complex.norm_inv_Gamma_le_exp_mul_log

/-- The entire reciprocal Gamma function `z ↦ (Complex.Gamma z)⁻¹` has finite order. -/
theorem isFiniteOrder_inv_Gamma : IsFiniteOrder fun z ↦ (Complex.Gamma z)⁻¹ :=
  orderLE_inv_Gamma.isFiniteOrder

/-! ### Positive and negative sharpness witnesses -/

/-- `z ↦ exp (z ^ 2)` has order at most `2`. -/
theorem orderLE_cexp_sq : OrderLE (fun z : ℂ ↦ Complex.exp (z ^ 2)) 2 :=
  (orderLE_cexp_pow_iff (by norm_num : (2 : ℕ) ≠ 0)).mpr le_rfl

/-- `z ↦ exp (z ^ 2)` does not have order at most `1`. -/
theorem not_orderLE_cexp_sq_one : ¬ OrderLE (fun z : ℂ ↦ Complex.exp (z ^ 2)) 1 := by
  rw [orderLE_cexp_pow_iff (by norm_num : (2 : ℕ) ≠ 0)]
  norm_num

/-- `z ↦ exp (z ^ 2)` has finite order. -/
theorem isFiniteOrder_cexp_sq : IsFiniteOrder fun z : ℂ ↦ Complex.exp (z ^ 2) :=
  orderLE_cexp_sq.isFiniteOrder

/-- Sharpness of the finite-order hypothesis: `z ↦ exp (exp z)` is a zero-free entire function
that does not admit a factorization `P(z) * exp (Q(z))`. -/
theorem not_exists_polynomial_mul_cexp_cexp_cexp :
    ¬ ∃ P Q : Polynomial ℂ, P ≠ 0 ∧ ∀ z, Complex.exp (Complex.exp z) =
        P.eval z * Complex.exp (Q.eval z) := by
  rintro ⟨P, Q, -, hPQ⟩
  have hord : IsFiniteOrder fun z ↦ Complex.exp (Complex.exp z) := by
    have heq : (fun z ↦ Complex.exp (Complex.exp z)) =
        fun z ↦ P.eval z * Complex.exp (Q.eval z) := funext hPQ
    rw [heq]
    exact P.isFiniteOrder_eval.mul (isFiniteOrder_cexp_polynomial_eval Q)
  exact not_isFiniteOrder_cexp_cexp hord

/-- `Complex.sin` has order at most `1`. -/
theorem orderLE_csin : OrderLE Complex.sin 1 := by
  have hsin : Complex.sin = fun z ↦
      (Complex.I / 2) * (Complex.exp (-Complex.I * z) + (-Complex.exp (Complex.I * z))) := by
    ext z
    rw [Complex.sin]
    ring_nf
  rw [hsin]
  exact ((orderLE_cexp_mul (-Complex.I)).add (orderLE_cexp_mul Complex.I).neg).const_mul _

/-- `Complex.sin` has finite order. -/
theorem isFiniteOrder_csin : IsFiniteOrder Complex.sin :=
  orderLE_csin.isFiniteOrder

/-- `Complex.sin` has infinitely many complex zeros (`n * π` for `n : ℕ`). -/
theorem infinite_zeros_csin : {z : ℂ | Complex.sin z = 0}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (n : ℂ) * Real.pi) ?_ ?_
  · intro m n hmn
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact Nat.cast_injective (mul_right_cancel₀ hpi hmn)
  · intro n
    exact Complex.sin_nat_mul_pi n

/-- Sharpness of the finite-zero hypothesis: `Complex.sin` is a nonzero entire function of order
at most `1` that does not admit a factorization `P(z) * exp (Q(z))` with `P ≠ 0`. -/
theorem not_exists_polynomial_mul_cexp_csin :
    ¬ ∃ P Q : Polynomial ℂ, P ≠ 0 ∧ ∀ z, Complex.sin z = P.eval z * Complex.exp (Q.eval z) := by
  rintro ⟨P, Q, hP, hPQ⟩
  have hsub : {z : ℂ | Complex.sin z = 0} ⊆ {z : ℂ | P.eval z = 0} := fun z hz ↦ by
    have h0 : P.eval z * Complex.exp (Q.eval z) = 0 := by rwa [← hPQ z]
    exact (mul_eq_zero.mp h0).resolve_right (Complex.exp_ne_zero _)
  have hfin : {z : ℂ | P.eval z = 0}.Finite :=
    (P.roots.toFinset.finite_toSet).subset fun z hz ↦
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr hz)
  exact infinite_zeros_csin (hfin.subset hsub)

/-- The reciprocal Gamma function `z ↦ (Complex.Gamma z)⁻¹` has infinitely many zeros
(`-n` for `n : ℕ`). -/
theorem infinite_zeros_inv_Gamma : {z : ℂ | (Complex.Gamma z)⁻¹ = 0}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ -(n : ℂ)) ?_ ?_
  · intro m n hmn
    exact Nat.cast_injective (neg_inj.mp hmn)
  · intro n
    simp [Complex.Gamma_neg_nat_eq_zero]

end Complex
