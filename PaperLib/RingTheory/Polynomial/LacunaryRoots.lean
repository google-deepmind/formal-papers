module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Distinct Roots of Lacunary Polynomials with Vanishing Low Coefficients

This module proves the Domokos–Miklósi distinct-root lower bound for univariate polynomials over
fields whose coefficients in degrees `1, ..., m` vanish, along with concrete positive and
sharpness witnesses over `ℚ` and `ZMod 3`.

If $f \in F[X]$ has nonzero constant term $f(0) \neq 0$, nonzero formal derivative $f' \neq 0$,
and vanishing coefficients $c_1 = \dots = c_m = 0$, then $X^m \mid f'$ in $F[X]$ so $f' = X^m h$
with $\deg h \le \deg f - 1 - m$. Over any field extension $K / F$ in which $f$ splits, the factor
$\prod_{a \in S} (X - a)^{\mathrm{mult}_a(f) - 1}$ (where $S$ is the set of distinct roots of
$f$ in $K$) is coprime to $X^m$ (since $0 \notin S$) and divides $f'$, hence divides $h$,
yielding $\lvert S \rvert \ge m + 1$.

## Main declarations

* `Polynomial.X_pow_dvd_derivative_of_vanishing_low_coeffs`: vanishing of coefficients in degrees
  `1, ..., m` implies `X ^ m ∣ f.derivative`.
* `Polynomial.card_roots_toFinset_ge_of_vanishing_low_coeffs_of_splits`: single-field version over
  `K` when `f : K[X]` splits.
* `Polynomial.card_roots_toFinset_ge_of_vanishing_low_coeffs`: arbitrary extension `K / F` in which
  `f.map (algebraMap F K)` splits gives `m + 1 ≤ (f.map (algebraMap F K)).roots.toFinset.card`.
* `Polynomial.ncard_rootSet_ge_of_vanishing_low_coeffs`,
  `Polynomial.ncard_rootSet_algebraicClosure_ge_of_vanishing_low_coeffs`,
  `Polynomial.card_setOf_isRoot_ge_of_vanishing_low_coeffs`,
  `Polynomial.card_setOf_aeval_eq_zero_ge_of_vanishing_low_coeffs`: `[DecidableEq]`-free
  `Set.ncard` corollaries using `f.rootSet`, `IsRoot`, and `aeval`.
* `Polynomial.three_le_ncard_rootSet_X_pow_three_sub_one_rat`: positive witness on
  `X ^ 3 - 1 : ℚ[X]` with `m = 2`.
* `Polynomial.vanishing_low_coeffs_sharpness_zmod_three`,
  `Polynomial.ncard_rootSet_X_pow_three_sub_one_zmod_three`: sharpness counterexamples on
  `X ^ 3 - 1 : (ZMod 3)[X]` showing that `derivative f ≠ 0` cannot be dropped.

## References

* Mátyás Domokos, Botond Miklósi, *Symmetric polynomials over finite fields*, arXiv:2211.08124
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Polynomial

section VanishingLowCoeffs

/-- If the coefficients of `f` in degrees `1, ..., m` vanish, then `X ^ m` divides
`f.derivative`. -/
theorem X_pow_dvd_derivative_of_vanishing_low_coeffs {R : Type*} [Semiring R]
    {f : R[X]} {m : ℕ} (hvanish : ∀ i, 1 ≤ i → i ≤ m → f.coeff i = 0) :
    X ^ m ∣ f.derivative := by
  rw [X_pow_dvd_iff]
  intro d hd
  rw [coeff_derivative, hvanish (d + 1) (by omega) (by omega), zero_mul]

/-- If `f : K[X]` splits over a field `K` and satisfies `f.derivative ≠ 0`, `f.coeff 0 ≠ 0`, and
`f.coeff i = 0` for all `1 ≤ i ≤ m`, then `f` has at least `m + 1` distinct roots in `K`. -/
theorem card_roots_toFinset_ge_of_vanishing_low_coeffs_of_splits
    {K : Type*} [Field K] [DecidableEq K] {f : K[X]} {m : ℕ}
    (hderiv : f.derivative ≠ 0) (hc0 : f.coeff 0 ≠ 0)
    (hvanish : ∀ i, 1 ≤ i → i ≤ m → f.coeff i = 0) (hsplit : f.Splits) :
    m + 1 ≤ f.roots.toFinset.card := by
  obtain ⟨h, hh⟩ := X_pow_dvd_derivative_of_vanishing_low_coeffs hvanish
  have hh_ne : h ≠ 0 := right_ne_zero_of_mul (hh ▸ hderiv)
  have hf_natDeg_ne : f.natDegree ≠ 0 := fun h0 ↦
    hderiv (by rw [eq_C_of_natDegree_eq_zero h0, derivative_C])
  have hdeg_bound : m + 1 + h.natDegree ≤ f.natDegree := by
    have hderiv_deg : f.derivative.natDegree = m + h.natDegree := by
      rw [hh, (monic_X_pow m).natDegree_mul' hh_ne, natDegree_X_pow]
    have hle := natDegree_derivative_le f
    omega
  set S : Finset K := f.roots.toFinset
  let P : K[X] := ∏ a ∈ S, (X - C a) ^ (f.rootMultiplicity a - 1)
  have hzero_not_mem : (0 : K) ∉ S := fun h0 ↦ by
    have hroot : f.IsRoot 0 := isRoot_of_mem_roots (Multiset.mem_toFinset.mp h0)
    rw [IsRoot, ← coeff_zero_eq_eval_zero] at hroot
    exact hc0 hroot
  have hP_dvd_deriv : P ∣ f.derivative := by
    refine Finset.prod_dvd_of_coprime (fun a _ b _ hab ↦ ?_) fun a _ ↦ ?_
    · exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit).pow
    · exact pow_sub_one_dvd_derivative_of_pow_dvd (f.pow_rootMultiplicity_dvd a)
  have hP_coprime_X_pow : IsCoprime P (X ^ m) := by
    refine IsCoprime.prod_left fun a ha ↦ ?_
    have ha0 : a ≠ 0 := fun h0 ↦ hzero_not_mem (h0 ▸ ha)
    have hcop : IsCoprime (X - C a) X := by
      simpa using isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr ha0).isUnit
    exact hcop.pow
  have hP_dvd_h : P ∣ h :=
    hP_coprime_X_pow.dvd_of_dvd_mul_left (hh ▸ hP_dvd_deriv)
  have hP_deg_le : P.natDegree ≤ h.natDegree :=
    natDegree_le_of_dvd hP_dvd_h hh_ne
  have hP_deg_eq : P.natDegree = ∑ a ∈ S, (f.rootMultiplicity a - 1) := by
    have hmonic : ∀ a ∈ S, ((X - C a) ^ (f.rootMultiplicity a - 1)).Monic :=
      fun a _ ↦ (monic_X_sub_C a).pow _
    rw [natDegree_prod_of_monic _ _ hmonic]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have hroots_sum : f.roots.card = P.natDegree + S.card := by
    rw [← Multiset.toFinset_sum_count_eq f.roots, hP_deg_eq, Finset.card_eq_sum_ones,
      ← Finset.sum_add_distrib]
    change ∑ a ∈ S, f.roots.count a = ∑ a ∈ S, (f.rootMultiplicity a - 1 + 1)
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hpos : 1 ≤ f.roots.count a :=
      Nat.succ_le_of_lt (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp ha))
    rw [count_roots] at hpos ⊢
    rw [Nat.sub_add_cancel hpos]
  have hf_deg_eq : f.natDegree = P.natDegree + S.card :=
    hsplit.natDegree_eq_card_roots.trans hroots_sum
  omega

/-- **Domokos–Miklósi distinct-root bound for lacunary polynomials:** if `f : F[X]` has
`f.derivative ≠ 0`, `f.coeff 0 ≠ 0`, `f.coeff i = 0` for all `1 ≤ i ≤ m`, and
`f.map (algebraMap F K)` splits over a field extension `K / F`, then `f.map (algebraMap F K)` has
at least `m + 1` distinct roots in `K`. -/
theorem card_roots_toFinset_ge_of_vanishing_low_coeffs
    {F K : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq K]
    {f : F[X]} {m : ℕ}
    (hderiv : f.derivative ≠ 0) (hc0 : f.coeff 0 ≠ 0)
    (hvanish : ∀ i, 1 ≤ i → i ≤ m → f.coeff i = 0)
    (hsplit : (f.map (algebraMap F K)).Splits) :
    m + 1 ≤ (f.map (algebraMap F K)).roots.toFinset.card := by
  have hinj : Function.Injective (algebraMap F K) := RingHom.injective (algebraMap F K)
  refine card_roots_toFinset_ge_of_vanishing_low_coeffs_of_splits ?_ ?_ ?_ hsplit
  · rw [derivative_map]
    exact (Polynomial.map_ne_zero_iff hinj).mpr hderiv
  · rw [coeff_map]
    exact _root_.map_ne_zero (algebraMap F K) |>.mpr hc0
  · intro i hi1 him
    rw [coeff_map, hvanish i hi1 him, map_zero]

/-- `[DecidableEq]`-free `Set.ncard` form of
`Polynomial.card_roots_toFinset_ge_of_vanishing_low_coeffs` for `f.rootSet K`. -/
theorem ncard_rootSet_ge_of_vanishing_low_coeffs
    {F K : Type*} [Field F] [Field K] [Algebra F K]
    {f : F[X]} {m : ℕ}
    (hderiv : f.derivative ≠ 0) (hc0 : f.coeff 0 ≠ 0)
    (hvanish : ∀ i, 1 ≤ i → i ≤ m → f.coeff i = 0)
    (hsplit : (f.map (algebraMap F K)).Splits) :
    m + 1 ≤ (f.rootSet K).ncard := by
  classical
  rw [rootSet_def, aroots_def, Set.ncard_coe_finset]
  exact card_roots_toFinset_ge_of_vanishing_low_coeffs hderiv hc0 hvanish hsplit

/-- `[DecidableEq]`-free `Set.ncard` specialization of
`Polynomial.ncard_rootSet_ge_of_vanishing_low_coeffs` to `AlgebraicClosure F`. -/
theorem ncard_rootSet_algebraicClosure_ge_of_vanishing_low_coeffs
    {F : Type*} [Field F]
    {f : F[X]} {m : ℕ}
    (hderiv : f.derivative ≠ 0) (hc0 : f.coeff 0 ≠ 0)
    (hvanish : ∀ i, 1 ≤ i → i ≤ m → f.coeff i = 0) :
    m + 1 ≤ (f.rootSet (AlgebraicClosure F)).ncard :=
  ncard_rootSet_ge_of_vanishing_low_coeffs hderiv hc0 hvanish (IsAlgClosed.splits _)

/-- `[DecidableEq]`-free `Set.ncard` bound on `{a : K | (f.map (algebraMap F K)).IsRoot a}`
under the hypotheses of `Polynomial.card_roots_toFinset_ge_of_vanishing_low_coeffs`. -/
theorem card_setOf_isRoot_ge_of_vanishing_low_coeffs
    {F K : Type*} [Field F] [Field K] [Algebra F K]
    {f : F[X]} {m : ℕ}
    (hderiv : f.derivative ≠ 0) (hc0 : f.coeff 0 ≠ 0)
    (hvanish : ∀ i, 1 ≤ i → i ≤ m → f.coeff i = 0)
    (hsplit : (f.map (algebraMap F K)).Splits) :
    m + 1 ≤ ({a : K | (f.map (algebraMap F K)).IsRoot a}).ncard := by
  have hf_ne : f ≠ 0 := fun h0 ↦ hderiv (by rw [h0, derivative_zero])
  have hset : f.rootSet K = {a : K | (f.map (algebraMap F K)).IsRoot a} := by
    ext a
    rw [mem_rootSet_of_ne hf_ne]
    change aeval a f = 0 ↔ (f.map (algebraMap F K)).IsRoot a
    rw [IsRoot.def, eval_map_algebraMap]
  rw [← hset]
  exact ncard_rootSet_ge_of_vanishing_low_coeffs hderiv hc0 hvanish hsplit

/-- `[DecidableEq]`-free `Set.ncard` bound on `{a : AlgebraicClosure F | aeval a f = 0}` under
vanishing low-degree coefficients. -/
theorem card_setOf_aeval_eq_zero_ge_of_vanishing_low_coeffs
    {F : Type*} [Field F]
    {f : F[X]} {m : ℕ}
    (hderiv : f.derivative ≠ 0) (hc0 : f.coeff 0 ≠ 0)
    (hvanish : ∀ i, 1 ≤ i → i ≤ m → f.coeff i = 0) :
    m + 1 ≤ ({a : AlgebraicClosure F | aeval a f = 0}).ncard := by
  have hf_ne : f ≠ 0 := fun h0 ↦ hderiv (by rw [h0, derivative_zero])
  have hset : f.rootSet (AlgebraicClosure F) = {a : AlgebraicClosure F | aeval a f = 0} := by
    ext a
    rw [mem_rootSet_of_ne hf_ne]
    rfl
  rw [← hset]
  exact ncard_rootSet_algebraicClosure_ge_of_vanishing_low_coeffs hderiv hc0 hvanish

end VanishingLowCoeffs

section Witnesses

/-- Positive witness over `ℚ`: `X ^ 3 - 1 : ℚ[X]` has nonzero derivative, nonzero constant term,
and vanishing coefficients in degrees `1` and `2`, so it has at least `3` distinct roots in
`AlgebraicClosure ℚ`. -/
theorem three_le_ncard_rootSet_X_pow_three_sub_one_rat :
    3 ≤ ((X ^ 3 - 1 : ℚ[X]).rootSet (AlgebraicClosure ℚ)).ncard := by
  have hderiv : (X ^ 3 - 1 : ℚ[X]).derivative ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : ℚ[X] ↦ p.coeff 2) h0
    simp only [derivative_sub, derivative_X_pow, derivative_one, sub_zero,
      coeff_zero] at hc
    norm_num at hc
  have hc0 : (X ^ 3 - 1 : ℚ[X]).coeff 0 ≠ 0 := by simp
  have hvanish : ∀ i, 1 ≤ i → i ≤ 2 → (X ^ 3 - 1 : ℚ[X]).coeff i = 0 := by
    intro i hi1 hi2
    rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl <;> simp [coeff_one]
  exact ncard_rootSet_algebraicClosure_ge_of_vanishing_low_coeffs hderiv hc0 hvanish

/-- Sharpness counterexample over `ZMod 3`: `X ^ 3 - 1 : (ZMod 3)[X]` has nonzero constant term
and vanishing coefficients in degrees `1` and `2`, yet its formal derivative vanishes and it has
only `1` distinct root in `AlgebraicClosure (ZMod 3)`. -/
theorem vanishing_low_coeffs_sharpness_zmod_three :
    (X ^ 3 - 1 : (ZMod 3)[X]).coeff 0 ≠ 0 ∧
      (∀ i, 1 ≤ i → i ≤ 2 → (X ^ 3 - 1 : (ZMod 3)[X]).coeff i = 0) ∧
      (X ^ 3 - 1 : (ZMod 3)[X]).derivative = 0 ∧
      ((X ^ 3 - 1 : (ZMod 3)[X]).rootSet (AlgebraicClosure (ZMod 3))).ncard = 1 := by
  have hc0 : (X ^ 3 - 1 : (ZMod 3)[X]).coeff 0 ≠ 0 := by simp
  have hvanish : ∀ i, 1 ≤ i → i ≤ 2 → (X ^ 3 - 1 : (ZMod 3)[X]).coeff i = 0 := by
    intro i hi1 hi2
    rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl <;> simp [coeff_one]
  have h3 : (3 : (ZMod 3)[X]) = 0 := by
    change ((3 : ℕ) : (ZMod 3)[X]) = 0
    rw [← map_natCast C, show ((3 : ℕ) : ZMod 3) = 0 by decide, map_zero]
  have hderiv : (X ^ 3 - 1 : (ZMod 3)[X]).derivative = 0 := by
    rw [derivative_sub, derivative_X_pow, derivative_one, sub_zero]
    change (3 : (ZMod 3)[X]) * X ^ 2 = 0
    rw [h3, zero_mul]
  have hfac : (X ^ 3 - 1 : (ZMod 3)[X]) = (X - 1) ^ 3 := by
    calc
      (X ^ 3 - 1 : (ZMod 3)[X]) = (X - 1) ^ 3 + 3 * X ^ 2 - 3 * X := by ring
      _ = (X - 1) ^ 3 := by rw [h3, zero_mul, zero_mul, add_zero, sub_zero]
  have hcard :
      ((X ^ 3 - 1 : (ZMod 3)[X]).rootSet (AlgebraicClosure (ZMod 3))).ncard = 1 := by
    classical
    rw [rootSet_def, aroots_def, Set.ncard_coe_finset, hfac, Polynomial.map_pow,
      Polynomial.map_sub, map_X, Polynomial.map_one, ← C_1, roots_pow, roots_X_sub_C,
      Multiset.toFinset_nsmul _ _ (by decide), Multiset.toFinset_singleton, Finset.card_singleton]
  exact ⟨hc0, hvanish, hderiv, hcard⟩

/-- `[DecidableEq]`-free `Set.ncard` form of the `ZMod 3` sharpness witness:
`X ^ 3 - 1 : (ZMod 3)[X]` has only `1` distinct root in `AlgebraicClosure (ZMod 3)`. -/
theorem ncard_rootSet_X_pow_three_sub_one_zmod_three :
    ((X ^ 3 - 1 : (ZMod 3)[X]).rootSet (AlgebraicClosure (ZMod 3))).ncard = 1 :=
  vanishing_low_coeffs_sharpness_zmod_three.2.2.2

end Witnesses

end Polynomial
