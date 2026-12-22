module

public import PaperLib.Algebra.ContinuedFractions.QuadraticPeriodic
public import PaperLib.NumberTheory.SmoothNumbers.Basic

import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Pell
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Smooth Rational Approximations to Quadratic Irrationals

This module proves Heath-Brown's theorem on rational approximations with smooth denominators to
real quadratic irrationals (D. R. Heath-Brown, "Bounds for the cubic Weyl sum",
*J. Math. Sciences*, 171 (2010), 813-823, Theorem 3), unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

Given any real quadratic irrational `α` (`Real.IsQuadraticIrrational α`) and any smoothness
exponent `ε > 0`, there exist constants `c > 0` and `C > 0` such that for every integer `Q ≥ 1`
there is a reduced rational `a / q` with `c * Q ≤ q ≤ Q`, `|α - a / q| ≤ C / (q * Q)`, and
every prime divisor `p ∣ q` satisfying `p ≤ q ^ ε` (equivalently `q ∈ Nat.smoothNumbers
(⌊q ^ ε⌋₊ + 1)`).

The proof represents `α = (P + √D) / Q₀`, chooses a nontrivial Pell unit `u ∈ ℤ√D` with real
embedding `uℝ > 2`, factors `(u^k).im / u.im` into cyclotomic norms `z_e = ū^φ(e) Φ_e(u^2) ∈ ℤ`
whose prime factors are bounded by `(uℝ + uℝ⁻¹)^φ(e)`, and restricts `k` to multiples of a
smooth multiplier `M` for which every divisor `e ∣ k` satisfies `φ(e) ≤ δ * k`.

## Main declarations

- `Real.IsQuadraticIrrational.exists_smooth_rat_approx`: Heath-Brown's theorem on `Q^ε`-smooth
  good rational approximations to any quadratic irrational `α` across all scales `Q ≥ 1`.
- `Real.exists_smooth_rat_approx_sqrt_two`: concrete instantiation for `√2` witnessing
  non-vacuity on an explicit quadratic irrational.
-/

public section

open scoped Polynomial

namespace Real

/-! ### Cyclotomic Palindromic Symmetry and Pell Unit Factorization -/

private lemma reverse_X_pow_sub_one (n : ℕ) :
    ((Polynomial.X ^ n - 1 : ℤ[X])).reverse = -(Polynomial.X ^ n - 1) := by
  have hrev : ((Polynomial.X ^ n : ℤ[X])).reverse = 1 := by
    rw [show (Polynomial.X ^ n : ℤ[X]) = Polynomial.C 1 * Polynomial.X ^ n by simp,
      Polynomial.reverse_mul_X_pow, Polynomial.reverse_C, map_one]
  rw [sub_eq_add_neg, ← Polynomial.C_1, ← map_neg, Polynomial.reverse_add_C, hrev,
    Polynomial.natDegree_X_pow, map_neg, map_one]
  ring

private noncomputable def polyReverseMonoidHom : ℤ[X] →* ℤ[X] where
  toFun := Polynomial.reverse
  map_one' := Polynomial.reverse_C 1
  map_mul' := Polynomial.reverse_mul_of_domain

private lemma reverse_prod_int {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) :
    (∏ i ∈ s, f i).reverse = ∏ i ∈ s, (f i).reverse :=
  map_prod polyReverseMonoidHom f s

private lemma cyclotomic_reverse_eq_self {e : ℕ} (he : 2 ≤ e) :
    (Polynomial.cyclotomic e ℤ).reverse = Polynomial.cyclotomic e ℤ := by
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    have he0 : 0 < e := by omega
    have hprod := Polynomial.prod_cyclotomic_eq_X_pow_sub_one he0 ℤ
    rw [← Nat.cons_self_properDivisors he0.ne', Finset.prod_cons] at hprod
    have h1mem : 1 ∈ e.properDivisors :=
      Nat.one_mem_properDivisors_iff_one_lt.mpr (by omega)
    rw [← Finset.mul_prod_erase _ _ h1mem, Polynomial.cyclotomic_one] at hprod
    have hrev1 : (Polynomial.X - 1 : ℤ[X]).reverse = -(Polynomial.X - 1) := by
      simpa only [pow_one] using reverse_X_pow_sub_one 1
    have hrev := congr_arg Polynomial.reverse hprod
    rw [Polynomial.reverse_mul_of_domain, Polynomial.reverse_mul_of_domain,
      reverse_prod_int, reverse_X_pow_sub_one e, hrev1] at hrev
    have hih :
        ∏ x ∈ e.properDivisors.erase 1, (Polynomial.cyclotomic x ℤ).reverse =
          ∏ x ∈ e.properDivisors.erase 1, Polynomial.cyclotomic x ℤ := by
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hx_ne : x ≠ 1 := (Finset.mem_erase.mp hx).1
      have hx_mem := Nat.mem_properDivisors.mp (Finset.mem_erase.mp hx).2
      have hx_pos : 0 < x := Nat.pos_of_dvd_of_pos hx_mem.1 he0
      exact ih x hx_mem.2 (by omega)
    rw [hih] at hrev
    set P : ℤ[X] :=
      (Polynomial.X - 1) * ∏ x ∈ e.properDivisors.erase 1, Polynomial.cyclotomic x ℤ
    have heq : (Polynomial.cyclotomic e ℤ).reverse * P = Polynomial.cyclotomic e ℤ * P :=
      neg_injective <| calc
        -((Polynomial.cyclotomic e ℤ).reverse * P)
            = (Polynomial.cyclotomic e ℤ).reverse * (-(Polynomial.X - 1) *
                ∏ x ∈ e.properDivisors.erase 1, Polynomial.cyclotomic x ℤ) := by dsimp [P]; ring
        _ = -(Polynomial.X ^ e - 1) := hrev
        _ = -(Polynomial.cyclotomic e ℤ * P) := by rw [← hprod]
    have hne : P ≠ 0 := mul_ne_zero (Polynomial.X_sub_C_ne_zero 1)
      (Finset.prod_ne_zero_iff.mpr fun x _ ↦ Polynomial.cyclotomic_ne_zero x ℤ)
    exact mul_right_cancel₀ hne heq

private noncomputable def cyclotomicSymm {d : ℤ} (u : ℤ√d) (e : ℕ) : ℤ√d :=
  (star u) ^ e.totient *
    Polynomial.eval₂ (Int.castRingHom (ℤ√d)) (u ^ 2) (Polynomial.cyclotomic e ℤ)

private def zsqrtdStarRingHom (d : ℤ) : ℤ√d →+* ℤ√d where
  toFun := star
  map_one' := star_one _
  map_mul' x y := by rw [star_mul, mul_comm]
  map_zero' := star_zero _
  map_add' := star_add

private lemma star_cyclotomicSymm {d : ℤ} {u : ℤ√d} (hu : u * star u = 1) {e : ℕ}
    (he : 2 ≤ e) : star (cyclotomicSymm u e) = cyclotomicSymm u e := by
  have hu2 : u ^ 2 * (star u) ^ 2 = 1 := by
    calc u ^ 2 * (star u) ^ 2 = (u * star u) ^ 2 := by ring
      _ = 1 := by rw [hu, one_pow]
  have hsu2 : (star u) ^ 2 * u ^ 2 = 1 := by rw [mul_comm]; exact hu2
  let invU2 : Invertible (u ^ 2) := ⟨(star u) ^ 2, hsu2, hu2⟩
  have hrev_eval :
      Polynomial.eval₂ (Int.castRingHom (ℤ√d)) ((star u) ^ 2) (Polynomial.cyclotomic e ℤ) *
          (u ^ 2) ^ e.totient =
        Polynomial.eval₂ (Int.castRingHom (ℤ√d)) (u ^ 2) (Polynomial.cyclotomic e ℤ) := by
    have hdeg : (Polynomial.cyclotomic e ℤ).natDegree = e.totient :=
      Polynomial.natDegree_cyclotomic e ℤ
    have hev := Polynomial.eval₂_reverse_mul_pow (Int.castRingHom (ℤ√d)) (u ^ 2)
      (Polynomial.cyclotomic e ℤ)
    have hinv : ⅟(u ^ 2) = (star u) ^ 2 := rfl
    rwa [cyclotomic_reverse_eq_self he, hdeg, hinv] at hev
  have hstar_eval :
      star (Polynomial.eval₂ (Int.castRingHom (ℤ√d)) (u ^ 2) (Polynomial.cyclotomic e ℤ)) =
        Polynomial.eval₂ (Int.castRingHom (ℤ√d)) ((star u) ^ 2)
          (Polynomial.cyclotomic e ℤ) := by
    change zsqrtdStarRingHom d
        (Polynomial.eval₂ (Int.castRingHom (ℤ√d)) (u ^ 2) (Polynomial.cyclotomic e ℤ)) = _
    rw [Polynomial.hom_eval₂]
    have hcomp : (zsqrtdStarRingHom d).comp (Int.castRingHom (ℤ√d)) = Int.castRingHom (ℤ√d) :=
      Subsingleton.elim _ _
    have hs : zsqrtdStarRingHom d (u ^ 2) = (star u) ^ 2 := by
      change star (u ^ 2) = (star u) ^ 2
      simp [star_pow]
    rw [hcomp, hs]
  calc star (cyclotomicSymm u e)
      = Polynomial.eval₂ (Int.castRingHom (ℤ√d)) ((star u) ^ 2) (Polynomial.cyclotomic e ℤ) *
          u ^ e.totient := by
          simp only [cyclotomicSymm, star_mul, hstar_eval, star_pow, star_star]
    _ = Polynomial.eval₂ (Int.castRingHom (ℤ√d)) ((star u) ^ 2) (Polynomial.cyclotomic e ℤ) *
          u ^ e.totient * (u * star u) ^ e.totient := by rw [hu, one_pow, mul_one]
    _ = (Polynomial.eval₂ (Int.castRingHom (ℤ√d)) ((star u) ^ 2) (Polynomial.cyclotomic e ℤ) *
          (u ^ 2) ^ e.totient) * (star u) ^ e.totient := by
          rw [mul_pow, sq u, mul_pow]; ring
    _ = cyclotomicSymm u e := by rw [hrev_eval, mul_comm]; rfl

private lemma cyclotomicSymm_eq_intCast {d : ℤ} {u : ℤ√d} (hu : u * star u = 1) {e : ℕ}
    (he : 2 ≤ e) : cyclotomicSymm u e = (((cyclotomicSymm u e).re : ℤ) : ℤ√d) := by
  have him : (cyclotomicSymm u e).im = 0 := by
    have h := congr_arg Zsqrtd.im (star_cyclotomicSymm hu he)
    simp only [Zsqrtd.im_star] at h
    omega
  ext
  · simp
  · simp [him]

private lemma im_pow_eq_im_mul_prod_cyclotomicSymm {d : ℤ} {u : ℤ√d} (hu : u * star u = 1)
    {k : ℕ} (hk : 0 < k) :
    (u ^ k).im = u.im * ∏ e ∈ k.divisors.erase 1, (cyclotomicSymm u e).re := by
  have hprod_poly := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hk ℤ
  have h1mem : 1 ∈ k.divisors := Nat.one_mem_divisors.mpr hk.ne'
  rw [← Finset.mul_prod_erase _ _ h1mem, Polynomial.cyclotomic_one] at hprod_poly
  let ev := Polynomial.eval₂RingHom (Int.castRingHom (ℤ√d)) (u ^ 2)
  have heval :
      (u ^ 2 - 1) *
          ∏ e ∈ k.divisors.erase 1,
            Polynomial.eval₂ (Int.castRingHom (ℤ√d)) (u ^ 2) (Polynomial.cyclotomic e ℤ) =
        (u ^ 2) ^ k - 1 := by
    have h := congr_arg ev hprod_poly
    simpa only [ev, map_mul, map_sub, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
      map_one, map_prod] using h
  have htot : 1 + ∑ e ∈ k.divisors.erase 1, e.totient = k := by
    have hsum := Nat.sum_totient k
    rw [← Finset.add_sum_erase _ _ h1mem, Nat.totient_one] at hsum
    exact hsum
  have hstar_pow :
      (star u) ^ k = star u * ∏ e ∈ k.divisors.erase 1, (star u) ^ e.totient := by
    nth_rw 1 [← htot]
    rw [pow_add, pow_one, Finset.prod_pow_eq_pow_sum]
  have hfac :
      u ^ k - (star u) ^ k = (u - star u) * ∏ e ∈ k.divisors.erase 1, cyclotomicSymm u e := by
    calc
      u ^ k - (star u) ^ k
          = (star u) ^ k * ((u ^ 2) ^ k - 1) := by
            have hus : (star u * u) ^ k = 1 := by rw [mul_comm, hu, one_pow]
            calc
              u ^ k - (star u) ^ k
                  = (star u * u) ^ k * u ^ k - (star u) ^ k := by rw [hus, one_mul]
              _ = (star u) ^ k * ((u ^ 2) ^ k - 1) := by ring
      _ = (star u * ∏ e ∈ k.divisors.erase 1, (star u) ^ e.totient) *
            ((u ^ 2 - 1) * ∏ e ∈ k.divisors.erase 1,
              Polynomial.eval₂ (Int.castRingHom (ℤ√d)) (u ^ 2) (Polynomial.cyclotomic e ℤ)) := by
            rw [hstar_pow, heval]
      _ = (star u * (u ^ 2 - 1)) *
            ∏ e ∈ k.divisors.erase 1,
              ((star u) ^ e.totient *
                Polynomial.eval₂ (Int.castRingHom (ℤ√d)) (u ^ 2)
                  (Polynomial.cyclotomic e ℤ)) := by
            rw [Finset.prod_mul_distrib]; ring
      _ = (u - star u) * ∏ e ∈ k.divisors.erase 1, cyclotomicSymm u e := by
            have hlin : star u * (u ^ 2 - 1) = u - star u := by
              calc
                star u * (u ^ 2 - 1) = (star u * u) * u - star u := by ring
                _ = u - star u := by rw [mul_comm (star u) u, hu, one_mul]
            rw [hlin]; rfl
  have hprod_int :
      (∏ e ∈ k.divisors.erase 1, cyclotomicSymm u e) =
        ((∏ e ∈ k.divisors.erase 1, (cyclotomicSymm u e).re : ℤ) : ℤ√d) := by
    have hcongr :
        (∏ e ∈ k.divisors.erase 1, cyclotomicSymm u e) =
          ∏ e ∈ k.divisors.erase 1, (((cyclotomicSymm u e).re : ℤ) : ℤ√d) := by
      refine Finset.prod_congr rfl fun e he ↦ ?_
      have he_ne : e ≠ 1 := (Finset.mem_erase.mp he).1
      have he_pos : 0 < e := Nat.pos_of_mem_divisors (Finset.mem_erase.mp he).2
      exact cyclotomicSymm_eq_intCast hu (by omega)
    rw [hcongr, ← Int.cast_prod]
  rw [hprod_int] at hfac
  have him := congr_arg Zsqrtd.im hfac
  have hstar_im : ((star u) ^ k).im = -(u ^ k).im := by
    rw [← star_pow, Zsqrtd.im_star]
  simp only [Zsqrtd.im_sub, hstar_im, Zsqrtd.im_mul, Zsqrtd.im_star, Zsqrtd.re_intCast,
    Zsqrtd.im_intCast, mul_zero, zero_add] at him
  linarith

/-! ### Complex Roots-of-Unity Bound for Cyclotomic Factors -/

private lemma abs_cyclotomicSymm_re_le {d : ℤ} (hd : 0 < d) {u : ℤ√d} (hu : u * star u = 1)
    (hu_pos : 0 < (u.re : ℝ) + (u.im : ℝ) * √(d : ℝ)) {e : ℕ} (he : 2 ≤ e) :
    |((cyclotomicSymm u e).re : ℝ)| ≤
      (((u.re : ℝ) + (u.im : ℝ) * √(d : ℝ)) + ((u.re : ℝ) + (u.im : ℝ) * √(d : ℝ))⁻¹) ^
        e.totient := by
  let uℝ : ℝ := (u.re : ℝ) + (u.im : ℝ) * √(d : ℝ)
  have huℝ_pos : 0 < uℝ := hu_pos
  have huℝ_ne : (uℝ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr huℝ_pos.ne'
  have hsqrt_sq : (√(d : ℝ) : ℂ) * (√(d : ℝ) : ℂ) = (d : ℂ) := by
    norm_cast
    exact Real.mul_self_sqrt (by exact_mod_cast hd.le)
  let φℂ : ℤ√d →+* ℂ := Zsqrtd.lift ⟨(√(d : ℝ) : ℂ), hsqrt_sq⟩
  have hφ_u : φℂ u = (uℝ : ℂ) := by
    simp only [φℂ, Zsqrtd.lift_apply_apply, uℝ]
    push_cast
    ring
  have hφ_su : φℂ (star u) = ((uℝ⁻¹ : ℝ) : ℂ) := by
    have hmul : φℂ u * φℂ (star u) = 1 := by
      rw [← map_mul, hu, map_one]
    rw [hφ_u] at hmul
    have heq := eq_inv_of_mul_eq_one_right hmul
    push_cast [heq]
    rfl
  have hφ_z : φℂ (cyclotomicSymm u e) = (((cyclotomicSymm u e).re : ℝ) : ℂ) := by
    conv_lhs => rw [cyclotomicSymm_eq_intCast hu he]
    simp only [map_intCast]
    push_cast
    rfl
  have hφ_eval :
      φℂ (Polynomial.eval₂ (Int.castRingHom (ℤ√d)) (u ^ 2) (Polynomial.cyclotomic e ℤ)) =
        Polynomial.eval ((uℝ : ℂ) ^ 2) (Polynomial.cyclotomic e ℂ) := by
    rw [Polynomial.hom_eval₂]
    have hcomp : φℂ.comp (Int.castRingHom (ℤ√d)) = Int.castRingHom ℂ :=
      Subsingleton.elim _ _
    rw [hcomp, ← Polynomial.eval_map, Polynomial.map_cyclotomic_int, map_pow, hφ_u]
  have he_ne : e ≠ 0 := by omega
  have he_pos : 0 < e := by omega
  have hprim := Complex.isPrimitiveRoot_exp e he_ne
  have hcyc :
      Polynomial.cyclotomic e ℂ = ∏ μ ∈ primitiveRoots e ℂ, (Polynomial.X - Polynomial.C μ) :=
    Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hprim
  have hprod_eval :
      φℂ (cyclotomicSymm u e) =
        ∏ μ ∈ primitiveRoots e ℂ, ((uℝ : ℂ) - ((uℝ⁻¹ : ℝ) : ℂ) * μ) := by
    calc
      φℂ (cyclotomicSymm u e)
          = (φℂ (star u)) ^ e.totient *
              φℂ (Polynomial.eval₂ (Int.castRingHom (ℤ√d)) (u ^ 2)
                (Polynomial.cyclotomic e ℤ)) := by
            simp only [cyclotomicSymm, map_mul, map_pow]
      _ = ((uℝ⁻¹ : ℝ) : ℂ) ^ e.totient *
            ∏ μ ∈ primitiveRoots e ℂ, ((uℝ : ℂ) ^ 2 - μ) := by
            rw [hφ_su, hφ_eval, hcyc, Polynomial.eval_prod]
            simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      _ = (∏ _μ ∈ primitiveRoots e ℂ, ((uℝ⁻¹ : ℝ) : ℂ)) *
            ∏ μ ∈ primitiveRoots e ℂ, ((uℝ : ℂ) ^ 2 - μ) := by
            rw [Finset.prod_const, Complex.card_primitiveRoots]
      _ = ∏ μ ∈ primitiveRoots e ℂ, (((uℝ⁻¹ : ℝ) : ℂ) * ((uℝ : ℂ) ^ 2 - μ)) := by
            rw [Finset.prod_mul_distrib]
      _ = ∏ μ ∈ primitiveRoots e ℂ, ((uℝ : ℂ) - ((uℝ⁻¹ : ℝ) : ℂ) * μ) := by
            refine Finset.prod_congr rfl fun μ _ ↦ ?_
            push_cast
            field_simp [huℝ_ne]
  have hnorm_eq :
      |((cyclotomicSymm u e).re : ℝ)| = ‖φℂ (cyclotomicSymm u e)‖ := by
    rw [hφ_z, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, hprod_eval, norm_prod]
  calc
    ∏ μ ∈ primitiveRoots e ℂ, ‖(uℝ : ℂ) - ((uℝ⁻¹ : ℝ) : ℂ) * μ‖
        ≤ ∏ _μ ∈ primitiveRoots e ℂ, (uℝ + uℝ⁻¹) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun μ hμ ↦ ?_
          have hμ_prim : IsPrimitiveRoot μ e := (mem_primitiveRoots he_pos).mp hμ
          have hμ_norm : ‖μ‖ = 1 := hμ_prim.norm'_eq_one he_ne
          calc
            ‖(uℝ : ℂ) - ((uℝ⁻¹ : ℝ) : ℂ) * μ‖
                ≤ ‖(uℝ : ℂ)‖ + ‖((uℝ⁻¹ : ℝ) : ℂ) * μ‖ := norm_sub_le _ _
            _ = ‖(uℝ : ℂ)‖ + ‖((uℝ⁻¹ : ℝ) : ℂ)‖ * ‖μ‖ := by rw [norm_mul]
            _ = uℝ + uℝ⁻¹ := by
                  rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg huℝ_pos.le,
                    Real.norm_of_nonneg (inv_nonneg.mpr huℝ_pos.le), hμ_norm, mul_one]
    _ = (uℝ + uℝ⁻¹) ^ e.totient := by
          rw [Finset.prod_const, Complex.card_primitiveRoots]

/-! ### Euler Totient Divisor Bound via Prime Reciprocal Divergence -/

private lemma one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : 1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have ha : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hs
    have hih := ih hs
    rw [Finset.sum_insert has, Finset.prod_insert has]
    nlinarith

private lemma exists_primesLE_sum_inv_gt (B : ℝ) :
    ∃ z : ℕ, B < ∑ p ∈ Nat.primesLE z, (p : ℝ)⁻¹ := by
  by_contra! hB
  have hsum_le :
      ∀ u : Finset ℕ,
        ∑ n ∈ u, Set.indicator {p : ℕ | p.Prime} (fun n : ℕ ↦ (1 : ℝ) / n) n ≤ B := by
    intro u
    let z : ℕ := u.sup id
    have hsub : u.filter Nat.Prime ⊆ Nat.primesLE z := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Nat.mem_primesLE]
      exact ⟨Finset.le_sup (f := id) hp.1, hp.2⟩
    have h1 :
        ∑ n ∈ u, Set.indicator {p : ℕ | p.Prime} (fun n : ℕ ↦ (1 : ℝ) / n) n =
          ∑ p ∈ u.filter Nat.Prime, (p : ℝ)⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      by_cases hn : n.Prime
      · simp [Set.indicator_of_mem, hn, one_div]
      · simp [Set.indicator_of_notMem, hn]
    rw [h1]
    calc
      ∑ p ∈ u.filter Nat.Prime, (p : ℝ)⁻¹
          ≤ ∑ p ∈ Nat.primesLE z, (p : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ ≤ B := hB z
  have hsummable :
      Summable (Set.indicator {p : ℕ | p.Prime} (fun n : ℕ ↦ (1 : ℝ) / n)) :=
    summable_of_sum_le
      (fun n ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) n) hsum_le
  exact not_summable_one_div_on_primes hsummable

private lemma exists_primesLE_prod_one_sub_inv_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ z : ℕ, ∏ p ∈ Nat.primesLE z, (1 - (p : ℝ)⁻¹) < δ := by
  obtain ⟨z, hz⟩ := exists_primesLE_sum_inv_gt (1 / δ)
  refine ⟨z, ?_⟩
  have hprod_pos : 0 < ∏ p ∈ Nat.primesLE z, (1 + (p : ℝ)⁻¹) := by
    refine Finset.prod_pos fun p _ ↦ by positivity
  have hprod_ge : 1 / δ < ∏ p ∈ Nat.primesLE z, (1 + (p : ℝ)⁻¹) := by
    have h1 := one_add_sum_le_prod_one_add (Nat.primesLE z) (fun p ↦ (p : ℝ)⁻¹)
      fun _ _ ↦ by positivity
    linarith
  have hle_inv :
      ∏ p ∈ Nat.primesLE z, (1 - (p : ℝ)⁻¹) ≤
        (∏ p ∈ Nat.primesLE z, (1 + (p : ℝ)⁻¹))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_le_prod₀
      (fun p hp ↦ sub_nonneg.mpr (inv_le_one_of_one_le₀
        (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)))
      (fun p hp ↦ ?_)
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos
    rw [← one_div (1 + (p : ℝ)⁻¹), le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (p : ℝ)⁻¹]
  have hinv_lt : (∏ p ∈ Nat.primesLE z, (1 + (p : ℝ)⁻¹))⁻¹ < δ := by
    rw [inv_lt_iff_one_lt_mul₀ hprod_pos]
    have h := mul_lt_mul_of_pos_right hprod_ge hδ
    rw [one_div_mul_cancel hδ.ne'] at h
    linarith
  exact lt_of_le_of_lt hle_inv hinv_lt

private lemma exists_smooth_multiplier_totient_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ t : ℕ, 1 ≤ t → ∀ e : ℕ, e ∣ M * t →
      (e.totient : ℝ) ≤ δ * ((M * t : ℕ) : ℝ) := by
  obtain ⟨z, hz⟩ := exists_primesLE_prod_one_sub_inv_lt hδ
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (1 / δ) (one_lt_two : (1 : ℝ) < 2)
  let M : ℕ := (∏ p ∈ Nat.primesLE z, p) ^ a
  have hM_pos : 1 ≤ M := by
    refine Nat.one_le_pow a _ (Finset.prod_pos fun p hp ↦ ?_)
    exact (Nat.prime_of_mem_primesLE hp).pos
  refine ⟨M, hM_pos, fun t ht e hek ↦ ?_⟩
  let k : ℕ := M * t
  have hk_pos : 0 < k := mul_pos hM_pos ht
  have he_le_k : e ≤ k := Nat.le_of_dvd hk_pos hek
  by_cases hcase : (e : ℝ) ≤ δ * (k : ℝ)
  · exact (Nat.cast_le.mpr (Nat.totient_le e)).trans hcase
  · have hcase_lt : δ * (k : ℝ) < (e : ℝ) := lt_of_not_ge hcase
    let m : ℕ := k / e
    have hem : e * m = k := Nat.mul_div_cancel' hek
    have he_pos : 0 < e := Nat.pos_of_dvd_of_pos hek hk_pos
    have hm_pos : 0 < m := by
      rw [← mul_pos_iff_of_pos_left he_pos, hem]
      exact hk_pos
    have hm_lt_pow : m < 2 ^ a := by
      have hm_lt_inv : (m : ℝ) < 1 / δ := by
        rw [lt_div_iff₀ hδ]
        have hem_r : (e : ℝ) * (m : ℝ) = (k : ℝ) := by exact_mod_cast hem
        have he_r : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he_pos
        nlinarith only [hcase_lt, hem_r, he_r, hδ]
      exact_mod_cast hm_lt_inv.trans ha
    have hsub : Nat.primesLE z ⊆ e.primeFactors := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
      rw [Nat.mem_primeFactors]
      refine ⟨hp_prime, ?_, he_pos.ne'⟩
      by_contra hnot
      have hcop : (p ^ a).Coprime e := (hp_prime.coprime_iff_not_dvd.mpr hnot).pow_left a
      have hpa_dvd_M : p ^ a ∣ M := by
        rw [show M = ∏ q ∈ Nat.primesLE z, q ^ a from
          (Finset.prod_pow (Nat.primesLE z) a id).symm]
        exact Finset.dvd_prod_of_mem _ hp
      have hpa_dvd_em : p ^ a ∣ e * m := by
        rw [hem]
        exact hpa_dvd_M.trans (dvd_mul_right M t)
      have hpa_dvd_m : p ^ a ∣ m := hcop.dvd_of_dvd_mul_left hpa_dvd_em
      have hpa_le_m : p ^ a ≤ m := Nat.le_of_dvd hm_pos hpa_dvd_m
      have h2a_le_pa : 2 ^ a ≤ p ^ a := Nat.pow_le_pow_left hp_prime.two_le a
      omega
    have htot_eq :
        (e.totient : ℝ) = (e : ℝ) * ∏ p ∈ e.primeFactors, (1 - (p : ℝ)⁻¹) := by
      have hq := congr_arg ((↑) : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors e)
      simpa using hq
    rw [htot_eq, ← Finset.prod_sdiff hsub]
    have hrest_le : ∏ p ∈ e.primeFactors \ Nat.primesLE z, (1 - (p : ℝ)⁻¹) ≤ 1 :=
      Finset.prod_le_one₀
        (fun p hp ↦ sub_nonneg.mpr (inv_le_one_of_one_le₀ (by
          exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hp)).one_le)))
        (fun p _ ↦ sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg p)))
    have hprod_nonneg : 0 ≤ ∏ p ∈ Nat.primesLE z, (1 - (p : ℝ)⁻¹) :=
      Finset.prod_nonneg fun p hp ↦ sub_nonneg.mpr (inv_le_one_of_one_le₀
        (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le))
    have he_real_le : (e : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr he_le_k
    calc
      (e : ℝ) *
          ((∏ p ∈ e.primeFactors \ Nat.primesLE z, (1 - (p : ℝ)⁻¹)) *
            ∏ p ∈ Nat.primesLE z, (1 - (p : ℝ)⁻¹))
          ≤ (e : ℝ) * (1 * ∏ p ∈ Nat.primesLE z, (1 - (p : ℝ)⁻¹)) := by
            gcongr
      _ ≤ (k : ℝ) * δ := by
            rw [one_mul]
            exact mul_le_mul he_real_le hz.le hprod_nonneg (by positivity)
      _ = δ * (k : ℝ) := mul_comm _ _

/-! ### Pell Sequence Growth and Coprimality Helpers -/

private lemma pell_y_pos_of_pos {d : ℤ} (u : Pell.Solution₁ d) (hx : 1 < u.x) (hy : 0 < u.y)
    {t : ℕ} (ht : 1 ≤ t) : 0 < (u ^ t).y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  exact Pell.Solution₁.y_pow_succ_pos (zero_lt_one.trans hx) hy m

private lemma pell_y_ge_id {d : ℤ} (u : Pell.Solution₁ d) (hx : 1 < u.x) (hy : 0 < u.y)
    (t : ℕ) : (t : ℤ) ≤ (u ^ t).y := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Pell.Solution₁.y_mul]
    have hxn : 0 < (u ^ n).x := Pell.Solution₁.x_pow_pos (zero_lt_one.trans hx) n
    have h1 : 1 ≤ (u ^ n).x * u.y := mul_pos hxn hy
    have h2 : (u ^ n).y ≤ (u ^ n).y * u.x := by
      rcases eq_or_lt_of_le (by omega : 0 ≤ (u ^ n).y) with h0 | hpos
      · rw [← h0, zero_mul]
      · exact le_mul_of_one_le_right hpos.le (by omega)
    push_cast
    omega

private lemma pell_y_ge_base {d : ℤ} (u : Pell.Solution₁ d) (hx : 1 < u.x) (hy : 0 < u.y)
    {t : ℕ} (ht : 1 ≤ t) : u.y ≤ (u ^ t).y := by
  induction t with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [pow_succ, Pell.Solution₁.y_mul]
      have hxn : 0 < (u ^ n).x := Pell.Solution₁.x_pow_pos (zero_lt_one.trans hx) n
      have hyn : 0 ≤ (u ^ n).y := (pell_y_pos_of_pos u hx hy hn).le
      have h1 : 0 ≤ (u ^ n).x * u.y := mul_nonneg hxn.le hy.le
      have h2 : (u ^ n).y ≤ (u ^ n).y * u.x := le_mul_of_one_le_right hyn (by omega)
      have ihn := ih hn
      omega

private lemma pell_y_succ_le {d : ℤ} (u : Pell.Solution₁ d) (hx : 1 < u.x) (hy : 0 < u.y)
    {t : ℕ} (ht : 1 ≤ t) : (u ^ (t + 1)).y ≤ 2 * u.x * (u ^ t).y := by
  rw [pow_succ, Pell.Solution₁.y_mul]
  have hxn : 0 < (u ^ t).x := Pell.Solution₁.x_pow_pos (zero_lt_one.trans hx) t
  have hyn : 0 < (u ^ t).y := pell_y_pos_of_pos u hx hy ht
  have hy_le : u.y ≤ (u ^ t).y := pell_y_ge_base u hx hy ht
  have hsq : ((u ^ t).x * u.y) ^ 2 ≤ ((u ^ t).y * u.x) ^ 2 := by
    have h1 : (u ^ t).x ^ 2 = 1 + d * (u ^ t).y ^ 2 := (u ^ t).prop_x
    have h2 : d * u.y ^ 2 = u.x ^ 2 - 1 := u.prop_y
    have hy2 : u.y ^ 2 ≤ (u ^ t).y ^ 2 := sq_le_sq' (by linarith) hy_le
    calc
      ((u ^ t).x * u.y) ^ 2
          = (1 + d * (u ^ t).y ^ 2) * u.y ^ 2 := by rw [mul_pow, h1]
      _ = u.y ^ 2 + (u ^ t).y ^ 2 * (d * u.y ^ 2) := by ring
      _ = u.y ^ 2 + (u ^ t).y ^ 2 * (u.x ^ 2 - 1) := by rw [h2]
      _ ≤ (u ^ t).y ^ 2 + (u ^ t).y ^ 2 * (u.x ^ 2 - 1) := by linarith
      _ = ((u ^ t).y * u.x) ^ 2 := by ring
  have hmul_le : (u ^ t).x * u.y ≤ (u ^ t).y * u.x := by
    have := sq_le_sq.mp hsq
    rwa [abs_of_pos (mul_pos hxn hy), abs_of_pos (mul_pos hyn (zero_lt_one.trans hx))] at this
  linarith

private lemma pell_x_gt_one_of_pow {d : ℤ} (hd : 0 < d) (u : Pell.Solution₁ d)
    (hx : 1 < u.x) (hy : 0 < u.y) {M : ℕ} (hM : 1 ≤ M) : 1 < (u ^ M).x := by
  have hx_pos := Pell.Solution₁.x_pow_pos (zero_lt_one.trans hx) M
  have hy_pos := pell_y_pos_of_pos u hx hy hM
  nlinarith only [hx_pos, (u ^ M).prop_x, sq_pos_of_pos hy_pos, hd]

private lemma pell_y_real_lower_bound {d : ℤ} (hd : 0 < d) (u : Pell.Solution₁ d)
    (hx : 1 < u.x) (hy : 0 < u.y) {k : ℕ} (hk : 1 ≤ k) :
    let uℝ : ℝ := (u.x : ℝ) + (u.y : ℝ) * √(d : ℝ)
    uℝ ^ k / (4 * √(d : ℝ)) ≤ ((u ^ k).y : ℝ) := by
  intro uℝ
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hsqrt_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hsqrt_ge : 1 ≤ √(d : ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : (1 : ℤ) ^ 2 ≤ d))
  have huℝ_gt : 2 < uℝ := by
    have hx_r : (1 : ℝ) < u.x := by exact_mod_cast hx
    have hy_r : (1 : ℝ) ≤ u.y := by exact_mod_cast (by omega : (1 : ℤ) ≤ u.y)
    nlinarith only [hx_r, hy_r, hsqrt_ge]
  have huℝ_pos : 0 < uℝ := by linarith only [huℝ_gt]
  let φℝ : ℤ√d →+* ℝ :=
    Zsqrtd.lift ⟨√(d : ℝ), Real.mul_self_sqrt hd_pos.le⟩
  have hφ_u : φℝ (u : ℤ√d) = uℝ := by
    simp only [φℝ, Zsqrtd.lift_apply_apply, uℝ]
    rfl
  have hu_star : (u : ℤ√d) * star (u : ℤ√d) = 1 :=
    Unitary.mem_iff_self_mul_star.mp u.property
  have hφ_su : φℝ (star (u : ℤ√d)) = uℝ⁻¹ := by
    have h1 : φℝ (u : ℤ√d) * φℝ (star (u : ℤ√d)) = 1 := by
      rw [← map_mul, hu_star, map_one]
    rw [hφ_u] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hpow_coe : ((u ^ k : Pell.Solution₁ d) : ℤ√d) = (u : ℤ√d) ^ k :=
    SubmonoidClass.coe_pow u k
  have hφ_uk :
      ((u ^ k).x : ℝ) + ((u ^ k).y : ℝ) * √(d : ℝ) = uℝ ^ k := by
    have h1 : φℝ ((u ^ k : Pell.Solution₁ d) : ℤ√d) = uℝ ^ k := by
      rw [hpow_coe, map_pow, hφ_u]
    change (((u ^ k : Pell.Solution₁ d) : ℤ√d).re : ℝ) +
        (((u ^ k : Pell.Solution₁ d) : ℤ√d).im : ℝ) * √(d : ℝ) = uℝ ^ k
    simpa only [φℝ, Zsqrtd.lift_apply_apply] using h1
  have hφ_suk :
      ((u ^ k).x : ℝ) - ((u ^ k).y : ℝ) * √(d : ℝ) = uℝ⁻¹ ^ k := by
    have h1 : φℝ (star ((u ^ k : Pell.Solution₁ d) : ℤ√d)) = uℝ⁻¹ ^ k := by
      rw [hpow_coe, star_pow, map_pow, hφ_su]
    change (((u ^ k : Pell.Solution₁ d) : ℤ√d).re : ℝ) -
        (((u ^ k : Pell.Solution₁ d) : ℤ√d).im : ℝ) * √(d : ℝ) = uℝ⁻¹ ^ k
    simpa only [φℝ, Zsqrtd.lift_apply_apply, Zsqrtd.re_star, Zsqrtd.im_star,
      Int.cast_neg, neg_mul, ← sub_eq_add_neg] using h1
  have h2y : 2 * ((u ^ k).y : ℝ) * √(d : ℝ) = uℝ ^ k - uℝ⁻¹ ^ k := by linarith
  have hpow_ge2 : 2 ≤ uℝ ^ k := by
    calc (2 : ℝ) ≤ uℝ := huℝ_gt.le
      _ = uℝ ^ 1 := (pow_one uℝ).symm
      _ ≤ uℝ ^ k := pow_le_pow_right₀ (by linarith) (by omega)
  have hinv_le : uℝ⁻¹ ^ k ≤ 1 / 2 := by
    have hinv_half : uℝ⁻¹ ≤ 1 / 2 := by
      rw [one_div, inv_le_inv₀ huℝ_pos (by positivity)]
      exact huℝ_gt.le
    calc
      uℝ⁻¹ ^ k ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (inv_nonneg.mpr huℝ_pos.le) hinv_half k
      _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by positivity) (by norm_num) hk
      _ = 1 / 2 := pow_one _
  have hdiff_ge : uℝ ^ k / 2 ≤ uℝ ^ k - uℝ⁻¹ ^ k := by linarith
  rw [← h2y] at hdiff_ge
  rw [div_le_iff₀ (by positivity)]
  linarith

private lemma prime_dvd_finset_prod {ι : Type*} {p : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℕ) (h : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at h
    exact absurd h hp.not_dvd_one
  | @insert a s has ih =>
    rw [Finset.prod_insert has] at h
    rcases hp.dvd_mul.mp h with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨i, hi, hpi⟩ := ih hps
      exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

private lemma int_cast_natAbs_of_nonneg {x : ℤ} (hx : 0 ≤ x) :
    (x.natAbs : ℝ) = (x : ℝ) := by
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg hx]

private lemma abs_int_cast_eq_natAbs (x : ℤ) : |(x : ℝ)| = (x.natAbs : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private lemma int_sign_sq_of_ne_zero {x : ℤ} (hx : x ≠ 0) : x.sign ^ 2 = 1 := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · simp [Int.sign_eq_neg_one_of_neg hneg]
  · exact absurd rfl hx
  · simp [Int.sign_eq_one_of_pos hpos]

private lemma pell_reduced_rat_approx {P Q₀ D : ℤ} (hQ₀ : Q₀ ≠ 0) (hD : 0 < D)
    {u₀ : Pell.Solution₁ D} (hu₀_x : 1 < u₀.x) (hu₀_y : 0 < u₀.y) {k : ℕ} (hk : 1 ≤ k) :
    let xk : ℤ := (u₀ ^ k).x
    let yk : ℤ := (u₀ ^ k).y
    let q' : ℕ := Q₀.natAbs * yk.natAbs
    let a' : ℤ := Q₀.sign * (P * yk + xk)
    let g : ℕ := Nat.gcd a'.natAbs q'
    let q : ℕ := q' / g
    let a : ℤ := a' / (g : ℤ)
    1 ≤ q ∧ yk.natAbs ≤ q ∧ q ≤ q' ∧ 1 ≤ g ∧ g ≤ Q₀.natAbs ∧ g * q = q' ∧
      Nat.Coprime a.natAbs q ∧
      |((P : ℝ) + √(D : ℝ)) / (Q₀ : ℝ) - (a : ℝ) / (q : ℝ)| ≤
        (Q₀.natAbs : ℝ) / ((q : ℝ) * (q : ℝ)) := by
  intro xk yk q' a' g q a
  have hxk_pos : 0 < xk := Pell.Solution₁.x_pow_pos (zero_lt_one.trans hu₀_x) k
  have hyk_pos : 0 < yk := pell_y_pos_of_pos u₀ hu₀_x hu₀_y hk
  have hpell_k : xk ^ 2 - D * yk ^ 2 = 1 := (u₀ ^ k).prop
  have hQ₀_nat : 1 ≤ Q₀.natAbs := Int.natAbs_pos.mpr hQ₀
  have hq'_pos : 0 < q' := Nat.mul_pos hQ₀_nat (Int.natAbs_pos.mpr hyk_pos.ne')
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hq'_pos
  have hq_mul : g * q = q' := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have ha_mul : (g : ℤ) * a = a' := by
    refine Int.mul_ediv_cancel' ?_
    exact Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have ha_natAbs : a.natAbs = a'.natAbs / g := by
    have h1 : g * a.natAbs = a'.natAbs := by
      rw [← Int.natAbs_natCast g, ← Int.natAbs_mul, ha_mul]
    exact Nat.eq_div_of_mul_eq_right hg_pos.ne' h1
  have hcop_aq : Nat.Coprime a.natAbs q := by
    rw [ha_natAbs]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  have hcop_xy : Nat.Coprime xk.natAbs yk.natAbs := by
    refine Nat.coprime_of_dvd' fun p _ hpx hpy ↦ ?_
    have hp1 : (p : ℤ) ∣ xk := Int.natCast_dvd.mpr hpx
    have hp2 : (p : ℤ) ∣ yk := Int.natCast_dvd.mpr hpy
    have hp_one : (p : ℤ) ∣ 1 := by
      rw [← hpell_k]
      exact dvd_sub (dvd_pow hp1 two_ne_zero)
        (dvd_mul_of_dvd_right (dvd_pow hp2 two_ne_zero) D)
    exact Int.natCast_dvd.mp hp_one
  have hcop_gy : Nat.Coprime g yk.natAbs := by
    refine Nat.coprime_of_dvd' fun p _ hpg hpy ↦ ?_
    have hpa : p ∣ a'.natAbs := hpg.trans (Nat.gcd_dvd_left _ _)
    have hsign_abs : Q₀.sign.natAbs = 1 := by
      simp [Int.natAbs_sign, hQ₀]
    have hp_sum : p ∣ (P * yk + xk).natAbs := by
      rwa [show a'.natAbs = (P * yk + xk).natAbs by
        dsimp only [a']; rw [Int.natAbs_mul, hsign_abs, one_mul]] at hpa
    have hpx : p ∣ xk.natAbs := by
      have h1 : (p : ℤ) ∣ P * yk + xk := Int.natCast_dvd.mpr hp_sum
      have h2 : (p : ℤ) ∣ P * yk := dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hpy) P
      have h3 : (p : ℤ) ∣ xk := by simpa using dvd_sub h1 h2
      exact Int.natCast_dvd.mp h3
    have hdiv1 : p ∣ 1 := hcop_xy.gcd_eq_one ▸ Nat.dvd_gcd hpx hpy
    exact hdiv1
  have hg_dvd_Q₀ : g ∣ Q₀.natAbs :=
    hcop_gy.dvd_of_dvd_mul_right (Nat.gcd_dvd_right a'.natAbs q')
  have hg_le_Q₀ : g ≤ Q₀.natAbs := Nat.le_of_dvd hQ₀_nat hg_dvd_Q₀
  have hyk_le_q : yk.natAbs ≤ q := by
    have hq_eq : q = (Q₀.natAbs / g) * yk.natAbs := by
      dsimp only [q, q']
      rw [mul_comm Q₀.natAbs yk.natAbs, Nat.mul_div_assoc _ hg_dvd_Q₀, mul_comm]
    have hQ₀g_pos : 1 ≤ Q₀.natAbs / g := Nat.div_pos hg_le_Q₀ hg_pos
    rw [hq_eq]
    exact Nat.le_mul_of_pos_left _ hQ₀g_pos
  have hq_pos : 1 ≤ q := le_trans (Int.natAbs_pos.mpr hyk_pos.ne') hyk_le_q
  have hq_le_q' : q ≤ q' := Nat.div_le_self q' g
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
  have hsqrt_ge : 1 ≤ √(D : ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : (1 : ℤ) ^ 2 ≤ D))
  have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  have hyk_ne : (yk : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hyk_pos.ne'
  have hQ₀_ne : (Q₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hQ₀
  have hQ₀_nat_ne : (Q₀.natAbs : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha_eq : (a : ℝ) / (q : ℝ) = (a' : ℝ) / (q' : ℝ) := by
    rw [show (a' : ℝ) = (g : ℝ) * (a : ℝ) by exact_mod_cast ha_mul.symm,
      show (q' : ℝ) = (g : ℝ) * (q : ℝ) by exact_mod_cast hq_mul.symm,
      mul_div_mul_left _ _ hg_ne]
  have ha'_eq :
      (a' : ℝ) / (q' : ℝ) = ((P : ℝ) * (yk : ℝ) + (xk : ℝ)) / ((Q₀ : ℝ) * (yk : ℝ)) := by
    have hsign_sq : (Q₀.sign : ℝ) ^ 2 = 1 := by exact_mod_cast int_sign_sq_of_ne_zero hQ₀
    have hsign_natAbs : (Q₀.sign : ℝ) * (Q₀.natAbs : ℝ) = (Q₀ : ℝ) := by
      have h1 : (Q₀.sign * (Q₀.natAbs : ℤ) : ℤ) = Q₀ := Int.sign_mul_natAbs Q₀
      have h2 := congr_arg ((↑) : ℤ → ℝ) h1
      simpa only [Int.cast_mul, Int.cast_natCast] using h2
    have hyk_cast : (yk.natAbs : ℝ) = (yk : ℝ) := int_cast_natAbs_of_nonneg hyk_pos.le
    dsimp only [a', q']
    push_cast
    rw [hyk_cast]
    have hsign_ne : (Q₀.sign : ℝ) ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero] at hsign_sq
      linarith
    calc
      (Q₀.sign : ℝ) * ((P : ℝ) * (yk : ℝ) + (xk : ℝ)) / ((Q₀.natAbs : ℝ) * (yk : ℝ))
          = ((Q₀.sign : ℝ) ^ 2 * ((P : ℝ) * (yk : ℝ) + (xk : ℝ))) /
              (((Q₀.sign : ℝ) * (Q₀.natAbs : ℝ)) * (yk : ℝ)) := by
                field_simp [hsign_ne, hQ₀_nat_ne, hyk_ne]
      _ = ((P : ℝ) * (yk : ℝ) + (xk : ℝ)) / ((Q₀ : ℝ) * (yk : ℝ)) := by
            rw [hsign_sq, one_mul, hsign_natAbs]
  have hdiff :
      ((P : ℝ) + √(D : ℝ)) / (Q₀ : ℝ) - (a : ℝ) / (q : ℝ) =
        ((yk : ℝ) * √(D : ℝ) - (xk : ℝ)) / ((Q₀ : ℝ) * (yk : ℝ)) := by
    rw [ha_eq, ha'_eq]
    field_simp [hQ₀_ne, hyk_ne]
    ring
  have habs_diff :
      |((P : ℝ) + √(D : ℝ)) / (Q₀ : ℝ) - (a : ℝ) / (q : ℝ)| =
        |(xk : ℝ) - (yk : ℝ) * √(D : ℝ)| / (q' : ℝ) := by
    rw [hdiff, abs_div, abs_sub_comm, abs_mul, abs_int_cast_eq_natAbs Q₀,
      abs_int_cast_eq_natAbs yk]
    dsimp only [q']
    push_cast
    rfl
  have hprod_conj :
      ((xk : ℝ) - (yk : ℝ) * √(D : ℝ)) * ((xk : ℝ) + (yk : ℝ) * √(D : ℝ)) = 1 := by
    have hp : (xk : ℝ) ^ 2 - (D : ℝ) * (yk : ℝ) ^ 2 = 1 := by exact_mod_cast hpell_k
    calc
      ((xk : ℝ) - (yk : ℝ) * √(D : ℝ)) * ((xk : ℝ) + (yk : ℝ) * √(D : ℝ))
          = (xk : ℝ) ^ 2 - (yk : ℝ) ^ 2 * √(D : ℝ) ^ 2 := by ring
      _ = (xk : ℝ) ^ 2 - (D : ℝ) * (yk : ℝ) ^ 2 := by rw [Real.sq_sqrt hD_pos.le]; ring
      _ = 1 := hp
  have hsum_pos : 0 < (xk : ℝ) + (yk : ℝ) * √(D : ℝ) := by
    have hxk_r : (0 : ℝ) < xk := by exact_mod_cast hxk_pos
    have hyk_r : (0 : ℝ) < yk := by exact_mod_cast hyk_pos
    nlinarith only [hxk_r, hyk_r, hsqrt_ge]
  have hconj_eq :
      |(xk : ℝ) - (yk : ℝ) * √(D : ℝ)| = 1 / ((xk : ℝ) + (yk : ℝ) * √(D : ℝ)) := by
    rw [eq_one_div_of_mul_eq_one_left hprod_conj, abs_of_pos (one_div_pos.mpr hsum_pos)]
  have hyk_le_sum : (yk : ℝ) ≤ (xk : ℝ) + (yk : ℝ) * √(D : ℝ) := by
    have hxk_r : (0 : ℝ) < xk := by exact_mod_cast hxk_pos
    have hyk_r : (0 : ℝ) < yk := by exact_mod_cast hyk_pos
    nlinarith only [hxk_r, hyk_r, hsqrt_ge]
  have hq_real_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hyk_r_pos : (0 : ℝ) < yk := by exact_mod_cast hyk_pos
  have hq_le_q'_real : (q : ℝ) ≤ (q' : ℝ) := Nat.cast_le.mpr hq_le_q'
  have hinv_yk : 1 / (yk : ℝ) ≤ (Q₀.natAbs : ℝ) / (q : ℝ) := by
    rw [div_le_div_iff₀ hyk_r_pos hq_real_pos, one_mul]
    calc (q : ℝ) ≤ (q' : ℝ) := hq_le_q'_real
      _ = (Q₀.natAbs : ℝ) * (yk : ℝ) := by
            dsimp only [q']; push_cast; rw [int_cast_natAbs_of_nonneg hyk_pos.le]
  have herr :
      |((P : ℝ) + √(D : ℝ)) / (Q₀ : ℝ) - (a : ℝ) / (q : ℝ)| ≤
        (Q₀.natAbs : ℝ) / ((q : ℝ) * (q : ℝ)) := by
    calc
      |((P : ℝ) + √(D : ℝ)) / (Q₀ : ℝ) - (a : ℝ) / (q : ℝ)|
          = (1 / ((xk : ℝ) + (yk : ℝ) * √(D : ℝ))) / (q' : ℝ) := by
            rw [habs_diff, hconj_eq]
      _ ≤ (1 / (yk : ℝ)) / (q : ℝ) := by gcongr
      _ ≤ ((Q₀.natAbs : ℝ) / (q : ℝ)) / (q : ℝ) := by gcongr
      _ = (Q₀.natAbs : ℝ) / ((q : ℝ) * (q : ℝ)) := by ring
  exact ⟨hq_pos, hyk_le_q, hq_le_q', hg_pos, hg_le_Q₀, hq_mul, hcop_aq, herr⟩

private lemma pell_approx_smooth_primes {Q₀ D : ℤ} (hQ₀ : Q₀ ≠ 0) (hD : 0 < D)
    {u₀ : Pell.Solution₁ D} (hu₀_x : 1 < u₀.x) (hu₀_y : 0 < u₀.y)
    {ε δ : ℝ} (hε : 0 < ε) (hδ_le : 2 * δ < ε)
    {M t k₀ k₁ N₁ N₂ q : ℕ} (hM_pos : 1 ≤ M) (ht_pos : 1 ≤ t)
    (hk₀_le : k₀ ≤ t) (hk₁_le : k₁ ≤ t)
    (hM_tot : ∀ e : ℕ, e ∣ M * t → (e.totient : ℝ) ≤ δ * ((M * t : ℕ) : ℝ))
    (hN₁ : (4 * √(D : ℝ)) ^ ε < ((u₀.x : ℝ) + (u₀.y : ℝ) * √(D : ℝ)) ^ N₁)
    (hk₀ : (N₁ : ℝ) ≤ (ε - 2 * δ) * (k₀ : ℝ))
    (hN₂ :
      ((max Q₀.natAbs u₀.y.natAbs : ℕ) : ℝ) * (4 * √(D : ℝ)) ^ ε <
        ((u₀.x : ℝ) + (u₀.y : ℝ) * √(D : ℝ)) ^ N₂)
    (hk₁ : (N₂ : ℝ) ≤ ε * (k₁ : ℝ))
    (hq_dvd : q ∣ Q₀.natAbs * (u₀ ^ (M * t)).y.natAbs)
    (hyk_le_q : (u₀ ^ (M * t)).y.natAbs ≤ q) :
    ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) ≤ (q : ℝ) ^ ε := by
  classical
  intro p hp hpdvd
  let k : ℕ := M * t
  have hk_pos : 1 ≤ k := Nat.mul_pos hM_pos ht_pos
  let u : ℤ√D := (u₀ : ℤ√D)
  have hu_star : u * star u = 1 := Unitary.mem_iff_self_mul_star.mp u₀.property
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
  have hsqrt_pos : 0 < √(D : ℝ) := Real.sqrt_pos.mpr hD_pos
  have hsqrt_ge : 1 ≤ √(D : ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : (1 : ℤ) ^ 2 ≤ D))
  let uℝ : ℝ := (u₀.x : ℝ) + (u₀.y : ℝ) * √(D : ℝ)
  have huℝ_gt : 2 < uℝ := by
    have hx_r : (1 : ℝ) < u₀.x := by exact_mod_cast hu₀_x
    have hy_r : (1 : ℝ) ≤ u₀.y := by exact_mod_cast (by omega : (1 : ℤ) ≤ u₀.y)
    nlinarith only [hx_r, hy_r, hsqrt_ge]
  have huℝ_pos : 0 < uℝ := by linarith only [huℝ_gt]
  have huℝ_gt1 : 1 < uℝ := by linarith only [huℝ_gt]
  let yk : ℤ := (u₀ ^ k).y
  have hyk_pos : 0 < yk := pell_y_pos_of_pos u₀ hu₀_x hu₀_y hk_pos
  have hyk_fac : yk = u.im * ∏ e ∈ k.divisors.erase 1, (cyclotomicSymm u e).re := by
    have hu_coe : (u₀ : ℤ√D) ^ k = ((u₀ ^ k : Pell.Solution₁ D) : ℤ√D) :=
      (SubmonoidClass.coe_pow u₀ k).symm
    have him := im_pow_eq_im_mul_prod_cyclotomicSymm hu_star hk_pos
    dsimp only [yk, Pell.Solution₁.y, u] at *
    rwa [hu_coe] at him
  have hyk_nat_fac :
      yk.natAbs =
        u.im.natAbs * ∏ e ∈ k.divisors.erase 1, (cyclotomicSymm u e).re.natAbs := by
    rw [hyk_fac, Int.natAbs_mul, Int.natAbs_prod]
  have hpdvd_q' : p ∣ Q₀.natAbs * yk.natAbs := hpdvd.trans hq_dvd
  have hpdvd_all :
      p ∣ Q₀.natAbs *
        (u.im.natAbs * ∏ e ∈ k.divisors.erase 1, (cyclotomicSymm u e).re.natAbs) := by
    rwa [← hyk_nat_fac]
  have hk_ge_k₀ : k₀ ≤ k := hk₀_le.trans (Nat.le_mul_of_pos_left t hM_pos)
  have hk_ge_k₁ : k₁ ≤ k := hk₁_le.trans (Nat.le_mul_of_pos_left t hM_pos)
  have hyk_real_lb : uℝ ^ k / (4 * √(D : ℝ)) ≤ (q : ℝ) := by
    have hyk_le_q_real : (yk : ℝ) ≤ (q : ℝ) := by
      rw [← int_cast_natAbs_of_nonneg hyk_pos.le]; exact Nat.cast_le.mpr hyk_le_q
    exact (pell_y_real_lower_bound hD u₀ hu₀_x hu₀_y hk_pos).trans hyk_le_q_real
  have hq_rpow_lb : uℝ ^ ((k : ℝ) * ε) / (4 * √(D : ℝ)) ^ ε ≤ (q : ℝ) ^ ε := by
    have hbase_pos : 0 ≤ uℝ ^ k / (4 * √(D : ℝ)) := by positivity
    calc
      uℝ ^ ((k : ℝ) * ε) / (4 * √(D : ℝ)) ^ ε
          = (uℝ ^ (k : ℝ)) ^ ε / (4 * √(D : ℝ)) ^ ε := by rw [← Real.rpow_mul huℝ_pos.le]
      _ = (uℝ ^ k) ^ ε / (4 * √(D : ℝ)) ^ ε := by rw [Real.rpow_natCast]
      _ = (uℝ ^ k / (4 * √(D : ℝ))) ^ ε := by
            rw [Real.div_rpow (pow_nonneg huℝ_pos.le k) (by positivity)]
      _ ≤ (q : ℝ) ^ ε := Real.rpow_le_rpow hbase_pos hyk_real_lb hε.le
  let B₀ : ℕ := max Q₀.natAbs u₀.y.natAbs
  have hB₀_le_q : (B₀ : ℝ) ≤ (q : ℝ) ^ ε := by
    have hN₂_le : (N₂ : ℝ) ≤ ε * (k : ℝ) := by
      have hk_r : (k₁ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_ge_k₁
      nlinarith only [hk₁, hk_r, hε]
    have hB₀_le : (B₀ : ℝ) * (4 * √(D : ℝ)) ^ ε ≤ uℝ ^ ((k : ℝ) * ε) := by
      calc (B₀ : ℝ) * (4 * √(D : ℝ)) ^ ε ≤ uℝ ^ N₂ := hN₂.le
        _ = uℝ ^ (N₂ : ℝ) := (Real.rpow_natCast uℝ N₂).symm
        _ ≤ uℝ ^ (ε * (k : ℝ)) := Real.rpow_le_rpow_of_exponent_le huℝ_gt1.le hN₂_le
        _ = uℝ ^ ((k : ℝ) * ε) := by rw [mul_comm]
    exact ((le_div_iff₀ (by positivity)).mpr hB₀_le).trans hq_rpow_lb
  have hQ₀_nat : 1 ≤ Q₀.natAbs := Int.natAbs_pos.mpr hQ₀
  rcases hp.dvd_mul.mp hpdvd_all with hpQ | hprest
  · exact (Nat.cast_le.mpr ((Nat.le_of_dvd hQ₀_nat hpQ).trans (le_max_left _ _))).trans hB₀_le_q
  · rcases hp.dvd_mul.mp hprest with hpu | hpprod
    · exact (Nat.cast_le.mpr ((Nat.le_of_dvd (Int.natAbs_pos.mpr hu₀_y.ne') hpu).trans
        (le_max_right _ _))).trans hB₀_le_q
    · obtain ⟨e, he_mem, hpe⟩ := prime_dvd_finset_prod hp _ _ hpprod
      have he_ne_one : e ≠ 1 := (Finset.mem_erase.mp he_mem).left
      have he_dvd_k : e ∣ k := Nat.dvd_of_mem_divisors (Finset.mem_erase.mp he_mem).right
      have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd_k hk_pos
      have he2 : 2 ≤ e := by omega
      have hze_ne : (cyclotomicSymm u e).re ≠ 0 := fun h0 ↦ by
        rw [Finset.prod_eq_zero he_mem h0, mul_zero] at hyk_fac; omega
      have hp_le_ze : (p : ℝ) ≤ |((cyclotomicSymm u e).re : ℝ)| := by
        rw [abs_int_cast_eq_natAbs]
        exact Nat.cast_le.mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr hze_ne) hpe)
      have hze_bound := abs_cyclotomicSymm_re_le hD hu_star huℝ_pos he2
      have hsum_lt_sq : uℝ + uℝ⁻¹ ≤ uℝ ^ 2 := by
        have hinv : uℝ⁻¹ < 1 / 2 := by
          rw [one_div, inv_lt_inv₀ huℝ_pos zero_lt_two]; exact huℝ_gt
        nlinarith only [hinv, huℝ_gt]
      have htot_le : (e.totient : ℝ) ≤ δ * (k : ℝ) := hM_tot e he_dvd_k
      have hp_le_rpow : (p : ℝ) ≤ uℝ ^ (2 * δ * (k : ℝ)) := by
        calc
          (p : ℝ) ≤ |((cyclotomicSymm u e).re : ℝ)| := hp_le_ze
          _ ≤ (uℝ + uℝ⁻¹) ^ e.totient := hze_bound
          _ ≤ (uℝ ^ 2) ^ e.totient := by gcongr
          _ = uℝ ^ (2 * e.totient) := (pow_mul uℝ 2 e.totient).symm
          _ = uℝ ^ ((2 * e.totient : ℕ) : ℝ) := (Real.rpow_natCast uℝ _).symm
          _ ≤ uℝ ^ (2 * δ * (k : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le huℝ_gt1.le (by push_cast; linarith only [htot_le])
      have hN₁_le : (N₁ : ℝ) ≤ (ε - 2 * δ) * (k : ℝ) := by
        have hk_r : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_ge_k₀
        nlinarith only [hk₀, hk_r, hδ_le]
      have hpow_cmp :
          uℝ ^ (2 * δ * (k : ℝ)) * (4 * √(D : ℝ)) ^ ε ≤ uℝ ^ ((k : ℝ) * ε) := by
        have h4_le : (4 * √(D : ℝ)) ^ ε ≤ uℝ ^ ((ε - 2 * δ) * (k : ℝ)) :=
          calc (4 * √(D : ℝ)) ^ ε ≤ uℝ ^ N₁ := hN₁.le
            _ = uℝ ^ (N₁ : ℝ) := (Real.rpow_natCast uℝ N₁).symm
            _ ≤ uℝ ^ ((ε - 2 * δ) * (k : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le huℝ_gt1.le hN₁_le
        calc uℝ ^ (2 * δ * (k : ℝ)) * (4 * √(D : ℝ)) ^ ε
            ≤ uℝ ^ (2 * δ * (k : ℝ)) * uℝ ^ ((ε - 2 * δ) * (k : ℝ)) := by gcongr
          _ = uℝ ^ (2 * δ * (k : ℝ) + (ε - 2 * δ) * (k : ℝ)) := (Real.rpow_add huℝ_pos _ _).symm
          _ = uℝ ^ ((k : ℝ) * ε) := by congr 1; ring
      exact hp_le_rpow.trans (((le_div_iff₀ (by positivity)).mpr hpow_cmp).trans hq_rpow_lb)

private lemma pell_approx_large_Q_candidate {P Q₀ D : ℤ} (hQ₀ : Q₀ ≠ 0) (hD : 0 < D)
    {u₀ : Pell.Solution₁ D} (hu₀_x : 1 < u₀.x) (hu₀_y : 0 < u₀.y)
    {M t₀ : ℕ} (hM_pos : 1 ≤ M) (ht₀_pos : 1 ≤ t₀)
    {c C : ℝ} (hc_pos : 0 < c)
    (hc_le : c ≤ 1 / (2 * ((u₀ ^ M).x : ℝ) * (Q₀.natAbs : ℝ)))
    (hC_ge : (Q₀.natAbs : ℝ) / c ≤ C)
    {Q : ℕ} (hQ_ge : Q₀.natAbs * ((u₀ ^ M) ^ t₀).y.natAbs ≤ Q) :
    ∃ (t : ℕ) (a : ℤ) (q : ℕ), t₀ ≤ t ∧ 1 ≤ q ∧ q ≤ Q ∧ Nat.Coprime a.natAbs q ∧
      c * (Q : ℝ) ≤ (q : ℝ) ∧
      |((P : ℝ) + √(D : ℝ)) / (Q₀ : ℝ) - (a : ℝ) / (q : ℝ)| ≤ C / ((q : ℝ) * (Q : ℝ)) ∧
      q ∣ Q₀.natAbs * (u₀ ^ (M * t)).y.natAbs ∧ (u₀ ^ (M * t)).y.natAbs ≤ q := by
  let uM : Pell.Solution₁ D := u₀ ^ M
  have huM_y : 0 < uM.y := pell_y_pos_of_pos u₀ hu₀_x hu₀_y hM_pos
  have huM_x : 1 < uM.x := pell_x_gt_one_of_pow hD u₀ hu₀_x hu₀_y hM_pos
  have hQ₀_nat : 1 ≤ Q₀.natAbs := Int.natAbs_pos.mpr hQ₀
  have hut₀_y_pos : 0 < (uM ^ t₀).y := pell_y_pos_of_pos uM huM_x huM_y ht₀_pos
  have hQ_pos : 1 ≤ Q :=
    Nat.le_trans (Nat.mul_pos hQ₀_nat (Int.natAbs_pos.mpr hut₀_y_pos.ne')) hQ_ge
  let S : Finset ℕ :=
    (Finset.Icc t₀ Q).filter fun t ↦ Q₀.natAbs * (uM ^ t).y.natAbs ≤ Q
  have ht₀_mem : t₀ ∈ S := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    have ht₀_le_y : t₀ ≤ (uM ^ t₀).y.natAbs := by
      have := pell_y_ge_id uM huM_x huM_y t₀
      omega
    have ht₀_le_Q : t₀ ≤ Q :=
      ht₀_le_y.trans ((Nat.le_mul_of_pos_left _ hQ₀_nat).trans hQ_ge)
    exact ⟨⟨le_rfl, ht₀_le_Q⟩, hQ_ge⟩
  have hS_ne : S.Nonempty := ⟨t₀, ht₀_mem⟩
  let t : ℕ := S.max' hS_ne
  have ht_mem : t ∈ S := Finset.max'_mem S hS_ne
  have ht_bounds : t₀ ≤ t ∧ t ≤ Q := Finset.mem_Icc.mp (Finset.mem_filter.mp ht_mem).1
  have ht_le_Q : Q₀.natAbs * (uM ^ t).y.natAbs ≤ Q := (Finset.mem_filter.mp ht_mem).2
  have ht1_gt_Q : Q < Q₀.natAbs * (uM ^ (t + 1)).y.natAbs := by
    by_contra! hle
    have ht1_not_mem : t + 1 ∉ S := fun hm ↦
      not_le_of_gt (Nat.lt_succ_self t) (Finset.le_max' S (t + 1) hm)
    apply ht1_not_mem
    rw [Finset.mem_filter, Finset.mem_Icc]
    have ht1_le_y : t + 1 ≤ (uM ^ (t + 1)).y.natAbs := by
      have := pell_y_ge_id uM huM_x huM_y (t + 1)
      omega
    have ht1_le_Q : t + 1 ≤ Q := ht1_le_y.trans ((Nat.le_mul_of_pos_left _ hQ₀_nat).trans hle)
    exact ⟨⟨by omega, ht1_le_Q⟩, hle⟩
  let k : ℕ := M * t
  have hk_pos : 1 ≤ k := Nat.mul_pos hM_pos (by omega)
  have huk_eq : u₀ ^ k = uM ^ t := by
    dsimp only [k, uM]
    rw [pow_mul]
  let xk : ℤ := (u₀ ^ k).x
  let yk : ℤ := (u₀ ^ k).y
  have hyk_natAbs : yk.natAbs = (uM ^ t).y.natAbs := by
    dsimp only [yk]
    rw [huk_eq]
  let q' : ℕ := Q₀.natAbs * yk.natAbs
  let a' : ℤ := Q₀.sign * (P * yk + xk)
  let g : ℕ := Nat.gcd a'.natAbs q'
  let q : ℕ := q' / g
  let a : ℤ := a' / (g : ℤ)
  obtain ⟨hq_pos, hyk_le_q, hq_le_q', hg_pos, hg_le_Q₀, hq_mul, hcop_aq, herr_q2⟩ :=
    pell_reduced_rat_approx (P := P) hQ₀ hD hu₀_x hu₀_y hk_pos
  have hq'_le_Q : q' ≤ Q := by
    dsimp only [q']
    rwa [hyk_natAbs]
  have hq_le_Q : q ≤ Q := hq_le_q'.trans hq'_le_Q
  have hc_Q_le_q : c * (Q : ℝ) ≤ (q : ℝ) := by
    have hy_succ : (uM ^ (t + 1)).y ≤ 2 * uM.x * (uM ^ t).y :=
      pell_y_succ_le uM huM_x huM_y (by omega)
    have hy_succ_nat : (uM ^ (t + 1)).y.natAbs ≤ 2 * uM.x.natAbs * (uM ^ t).y.natAbs := by
      have h1 : 0 ≤ (uM ^ (t + 1)).y := (pell_y_pos_of_pos uM huM_x huM_y (by omega)).le
      have h2 : 0 ≤ uM.x := (zero_lt_one.trans huM_x).le
      have h3 : 0 ≤ (uM ^ t).y := (pell_y_pos_of_pos uM huM_x huM_y (by omega)).le
      zify
      rw [abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg h3]
      exact hy_succ
    have hQ_lt_q' : Q < 2 * uM.x.natAbs * q' := by
      calc
        Q < Q₀.natAbs * (uM ^ (t + 1)).y.natAbs := ht1_gt_Q
        _ ≤ Q₀.natAbs * (2 * uM.x.natAbs * (uM ^ t).y.natAbs) := by gcongr
        _ = 2 * uM.x.natAbs * (Q₀.natAbs * yk.natAbs) := by rw [← hyk_natAbs]; ring
    have hQ_real : (Q : ℝ) ≤ 2 * (uM.x : ℝ) * (Q₀.natAbs : ℝ) * (q : ℝ) := by
      have hQ_nat : Q ≤ 2 * uM.x.natAbs * Q₀.natAbs * q := by
        calc Q ≤ 2 * uM.x.natAbs * q' := hQ_lt_q'.le
          _ = 2 * uM.x.natAbs * (g * q) := by rw [hq_mul]
          _ ≤ 2 * uM.x.natAbs * (Q₀.natAbs * q) := by gcongr
          _ = 2 * uM.x.natAbs * Q₀.natAbs * q := by ring
      rw [← int_cast_natAbs_of_nonneg (zero_lt_one.trans huM_x).le]
      exact_mod_cast hQ_nat
    have hc_le' : c * (2 * (uM.x : ℝ) * (Q₀.natAbs : ℝ)) ≤ 1 :=
      (le_div_iff₀ (by
        have h1 : (0 : ℝ) < uM.x := by exact_mod_cast (by omega : (0 : ℤ) < uM.x)
        have h2 : (0 : ℝ) < Q₀.natAbs := by exact_mod_cast (by omega : 0 < Q₀.natAbs)
        positivity)).mp hc_le
    calc c * (Q : ℝ) ≤ c * (2 * (uM.x : ℝ) * (Q₀.natAbs : ℝ) * (q : ℝ)) := by gcongr
      _ = (c * (2 * (uM.x : ℝ) * (Q₀.natAbs : ℝ))) * (q : ℝ) := by ring
      _ ≤ 1 * (q : ℝ) := by gcongr
      _ = (q : ℝ) := one_mul _
  have herr :
      |((P : ℝ) + √(D : ℝ)) / (Q₀ : ℝ) - (a : ℝ) / (q : ℝ)| ≤ C / ((q : ℝ) * (Q : ℝ)) := by
    have hq_real_pos : (0 : ℝ) < q := by
      exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hq_pos)
    have hQ_real_pos : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
    calc
      |((P : ℝ) + √(D : ℝ)) / (Q₀ : ℝ) - (a : ℝ) / (q : ℝ)|
          ≤ (Q₀.natAbs : ℝ) / ((q : ℝ) * (q : ℝ)) := herr_q2
      _ ≤ (Q₀.natAbs : ℝ) / ((q : ℝ) * (c * (Q : ℝ))) := by gcongr
      _ = ((Q₀.natAbs : ℝ) / c) / ((q : ℝ) * (Q : ℝ)) := by ring
      _ ≤ C / ((q : ℝ) * (Q : ℝ)) := by gcongr
  have hq_dvd : q ∣ Q₀.natAbs * (u₀ ^ (M * t)).y.natAbs :=
    ⟨g, hq_mul.symm.trans (mul_comm g q)⟩
  exact ⟨t, a, q, ht_bounds.1, hq_pos, hq_le_Q, hcop_aq, hc_Q_le_q, herr, hq_dvd, hyk_le_q⟩

/-! ### Heath-Brown's Smooth Rational Approximation Theorem -/

/-- **Heath-Brown's theorem on smooth rational approximations to quadratic irrationals**:
for every real quadratic irrational `α` and every `ε > 0`, there exist constants `c > 0` and
`C > 0` such that for every integer `Q ≥ 1` there is a reduced fraction `a / q` with `1 ≤ q ≤ Q`,
`c * Q ≤ q`, `|α - a / q| ≤ C / (q * Q)`, every prime divisor `p ∣ q` satisfying `p ≤ q ^ ε`,
and `q ∈ Nat.smoothNumbers (⌊q ^ ε⌋₊ + 1)`. -/
theorem IsQuadraticIrrational.exists_smooth_rat_approx {α : ℝ} (hα : IsQuadraticIrrational α)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ Q : ℕ, 1 ≤ Q →
      ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ q ≤ Q ∧ Nat.Coprime a.natAbs q ∧
        c * (Q : ℝ) ≤ (q : ℝ) ∧ |α - (a : ℝ) / (q : ℝ)| ≤ C / ((q : ℝ) * (Q : ℝ)) ∧
        (∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) ≤ (q : ℝ) ^ ε) ∧
        q ∈ Nat.smoothNumbers (⌊(q : ℝ) ^ ε⌋₊ + 1) := by
  classical
  obtain ⟨P, Q₀, D, hQ₀, hD, hD_nsq, -, hα_eq⟩ := hα.exists_sqrt_form
  obtain ⟨u₀, hu₀_x, hu₀_y⟩ := Pell.Solution₁.exists_pos_of_not_isSquare hD hD_nsq
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
  have hsqrt_ge : 1 ≤ √(D : ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : (1 : ℤ) ^ 2 ≤ D))
  let uℝ : ℝ := (u₀.x : ℝ) + (u₀.y : ℝ) * √(D : ℝ)
  have huℝ_gt : 2 < uℝ := by
    have hx_r : (1 : ℝ) < u₀.x := by exact_mod_cast hu₀_x
    have hy_r : (1 : ℝ) ≤ u₀.y := by exact_mod_cast (by omega : (1 : ℤ) ≤ u₀.y)
    nlinarith only [hx_r, hy_r, hsqrt_ge]
  have huℝ_gt1 : 1 < uℝ := by linarith only [huℝ_gt]
  let δ : ℝ := min (ε / 10) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le : δ ≤ ε / 10 := min_le_left _ _
  have hgap_pos : 0 < ε - 2 * δ := by linarith only [hε, hδ_le]
  obtain ⟨M, hM_pos, hM_tot⟩ := exists_smooth_multiplier_totient_le hδ_pos
  let uM : Pell.Solution₁ D := u₀ ^ M
  have huM_y : 0 < uM.y := pell_y_pos_of_pos u₀ hu₀_x hu₀_y hM_pos
  have huM_x : 1 < uM.x := pell_x_gt_one_of_pow hD u₀ hu₀_x hu₀_y hM_pos
  obtain ⟨N₁, hN₁⟩ := pow_unbounded_of_one_lt ((4 * √(D : ℝ)) ^ ε) huℝ_gt1
  obtain ⟨k₀, hk₀_gt⟩ := exists_nat_gt ((N₁ : ℝ) / (ε - 2 * δ))
  have hk₀ : (N₁ : ℝ) ≤ (ε - 2 * δ) * (k₀ : ℝ) := by
    linarith only [((div_lt_iff₀ hgap_pos).mp hk₀_gt).le]
  let B₀ : ℕ := max Q₀.natAbs u₀.y.natAbs
  obtain ⟨N₂, hN₂⟩ := pow_unbounded_of_one_lt ((B₀ : ℝ) * (4 * √(D : ℝ)) ^ ε) huℝ_gt1
  obtain ⟨k₁, hk₁_gt⟩ := exists_nat_gt ((N₂ : ℝ) / ε)
  have hk₁ : (N₂ : ℝ) ≤ ε * (k₁ : ℝ) := by linarith only [((div_lt_iff₀ hε).mp hk₁_gt).le]
  let t₀ : ℕ := max k₀ k₁ + 1
  have ht₀_pos : 1 ≤ t₀ := by omega
  let Q₁ : ℕ := Q₀.natAbs * (uM ^ t₀).y.natAbs
  have hQ₀_nat : 1 ≤ Q₀.natAbs := Int.natAbs_pos.mpr hQ₀
  have hut₀_y_pos : 0 < (uM ^ t₀).y := pell_y_pos_of_pos uM huM_x huM_y ht₀_pos
  have hQ₁_pos : 1 ≤ Q₁ := Nat.mul_pos hQ₀_nat (Int.natAbs_pos.mpr hut₀_y_pos.ne')
  have hQ₁_real : (0 : ℝ) < Q₁ := by exact_mod_cast (by omega : 0 < Q₁)
  let c_large : ℝ := 1 / (2 * (uM.x : ℝ) * (Q₀.natAbs : ℝ))
  have hc_large_pos : 0 < c_large := div_pos one_pos (by
    have h1 : (0 : ℝ) < uM.x := by exact_mod_cast (by omega : (0 : ℤ) < uM.x)
    have h2 : (0 : ℝ) < Q₀.natAbs := by exact_mod_cast (by omega : 0 < Q₀.natAbs)
    positivity)
  let c : ℝ := min c_large (1 / (Q₁ : ℝ))
  have hc_pos : 0 < c := lt_min hc_large_pos (by positivity)
  let C : ℝ := max ((Q₀.natAbs : ℝ) / c) (Q₁ : ℝ)
  have hC_pos : 0 < C := lt_of_lt_of_le hQ₁_real (le_max_right _ _)
  refine ⟨c, C, hc_pos, hC_pos, fun Q hQ ↦ ?_⟩
  by_cases hQ_small : Q < Q₁
  · refine ⟨⌊α⌋, 1, le_refl 1, hQ, Nat.coprime_one_right _, ?_, ?_, ?_, ?_⟩
    · calc c * (Q : ℝ) ≤ (1 / (Q₁ : ℝ)) * (Q₁ : ℝ) :=
            mul_le_mul (min_le_right _ _) (by exact_mod_cast hQ_small.le)
              (Nat.cast_nonneg Q) (by positivity)
        _ = ((1 : ℕ) : ℝ) := by rw [one_div_mul_cancel hQ₁_real.ne', Nat.cast_one]
    · have hfract : |α - (⌊α⌋ : ℝ) / ((1 : ℕ) : ℝ)| = Int.fract α := by
        rw [Nat.cast_one, div_one, ← Int.fract, abs_of_nonneg (Int.fract_nonneg α)]
      have h1 : (1 : ℝ) ≤ C / (((1 : ℕ) : ℝ) * (Q : ℝ)) := by
        rw [Nat.cast_one, one_mul, le_div_iff₀ (by exact_mod_cast (by omega : 0 < Q)), one_mul]
        exact (Nat.cast_le.mpr hQ_small.le).trans (le_max_right ((Q₀.natAbs : ℝ) / c) (Q₁ : ℝ))
      exact (hfract ▸ Int.fract_lt_one α).le.trans h1
    · intro p hp hpdvd
      exact absurd hpdvd hp.not_dvd_one
    · rw [Nat.mem_smoothNumbers_succ_iff]
      exact ⟨Nat.zero_lt_one, fun p hp hpdvd ↦ absurd hpdvd hp.not_dvd_one⟩
  · have hQ_ge : Q₁ ≤ Q := Nat.le_of_not_lt hQ_small
    obtain ⟨t, a, q, ht_ge, hq_pos, hq_le_Q, hcop_aq, hc_Q_le_q, herr_raw, hq_dvd, hyk_le_q⟩ :=
      pell_approx_large_Q_candidate (P := P) hQ₀ hD hu₀_x hu₀_y hM_pos ht₀_pos hc_pos
        (min_le_left _ _) (le_max_left _ _) hQ_ge
    have herr : |α - (a : ℝ) / (q : ℝ)| ≤ C / ((q : ℝ) * (Q : ℝ)) := by rwa [hα_eq]
    have hsmooth_primes : ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) ≤ (q : ℝ) ^ ε :=
      pell_approx_smooth_primes hQ₀ hD hu₀_x hu₀_y hε (by linarith) hM_pos (by omega)
        (by omega) (by omega) (hM_tot t (by omega)) hN₁ hk₀ hN₂ hk₁ hq_dvd hyk_le_q
    have hsmooth_mem : q ∈ Nat.smoothNumbers (⌊(q : ℝ) ^ ε⌋₊ + 1) := by
      rw [Nat.mem_smoothNumbers_succ_iff]
      refine ⟨hq_pos, fun p hp hpdvd ↦ ?_⟩
      exact Nat.le_floor (hsmooth_primes p hp hpdvd)
    exact ⟨a, q, hq_pos, hq_le_Q, hcop_aq, hc_Q_le_q, herr, hsmooth_primes, hsmooth_mem⟩

/-- Concrete instantiation of Heath-Brown's smooth rational approximation theorem at `α = √2`,
witnessing non-vacuity of `Real.IsQuadraticIrrational.exists_smooth_rat_approx`. -/
theorem exists_smooth_rat_approx_sqrt_two {ε : ℝ} (hε : 0 < ε) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ Q : ℕ, 1 ≤ Q →
      ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ q ≤ Q ∧ Nat.Coprime a.natAbs q ∧
        c * (Q : ℝ) ≤ (q : ℝ) ∧ |√2 - (a : ℝ) / (q : ℝ)| ≤ C / ((q : ℝ) * (Q : ℝ)) ∧
        (∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) ≤ (q : ℝ) ^ ε) ∧
        q ∈ Nat.smoothNumbers (⌊(q : ℝ) ^ ε⌋₊ + 1) :=
  isQuadraticIrrational_sqrt_two.exists_smooth_rat_approx hε

end Real
