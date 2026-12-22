module

public import PaperLib.Analysis.Polynomial.Norm
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Shifted Roots of Unity, Lagrange Basis Identities, and Newman's Unit-Circle Dual Norm

This module develops the algebraic and analytic theory of Lagrange interpolation on shifted
$n$-th roots of unity
$\Omega_{n,\varepsilon} = \{\omega \in \mathbb{C} : \omega^n = \varepsilon\}$
and Newman's unit-circle $L^2$ identity for the Lagrange basis:

1. **Shifted $n$-th roots of unity (`Complex.shiftedRootsOfUnity`)**: cardinality $n$, nodal
   product factorization
   $\prod_{\omega \in \Omega_{n,\varepsilon}} (X - \omega) = X^n - \varepsilon$,
   nonvanishing for $\varepsilon \neq 0$, and unit-circle membership when $\|\varepsilon\| = 1$.
2. **Orthogonality relations**: exact evaluation of
   $\sum_{\omega \in \Omega_{n,\varepsilon}} \omega^m$ for arbitrary integers $m \in \mathbb{Z}$
   and natural numbers $m \in \mathbb{N}$, together with specializations to $\varepsilon = 1$ and
   $\varepsilon = -1$.
3. **Derivative and Lagrange basis identities**: first- and second-order root-product formulas,
   $(X - \omega) L_{\Omega,\omega}(X) = \frac{\omega}{n\varepsilon}(X^n - \varepsilon)$, and
   partial-fraction identities for
   $\sum_{\omega \in \Omega_{n,\varepsilon}} \omega / (z - \omega)^2$.
4. **Newman's unit-circle $L^2$ identity**:
   $\sum_{\omega \in \Omega_{n,\varepsilon}} |L_{\Omega,\omega}(z)|^2 = 1$ whenever
   $\|\varepsilon\| = 1$ and $\|z\| = 1$, together with a counterexample on $\{1, i\}$ showing
   failure for general subsets of roots of unity.
5. **Dual point-evaluation functionals on $\mathbb{C}[X]^{< d}$**: characterization of linear
   functionals $\ell : \mathbb{C}[X]^{< d} \to \mathbb{C}$ representable by point evaluations on
   $\Omega_{n,\varepsilon}$ and exact computation of their dual unit-circle norm
   $\sup_{\|f\|_{\mathbb{T}} \le 1} |\ell(f)| = \sum_{\omega \in \Omega_{n,\varepsilon}} |u_\omega|$
   for $d \ge 2n - 1$ and $\|\varepsilon\| = 1$, with sharp extremal attainment.

## Main declarations

- `Complex.shiftedRootsOfUnity`, `Complex.shiftedRootsOfUnity_def`,
  `Complex.shiftedRootsOfUnity_zero_left`, `Complex.mem_shiftedRootsOfUnity`,
  `Complex.ne_zero_of_mem_shiftedRootsOfUnity`, `Complex.norm_eq_one_of_mem_shiftedRootsOfUnity`,
  `Complex.card_shiftedRootsOfUnity`, `Complex.prod_X_sub_C_shiftedRootsOfUnity`.
- `Complex.sum_zpow_shiftedRootsOfUnity`, `Complex.sum_pow_shiftedRootsOfUnity`,
  `Complex.sum_zpow_shiftedRootsOfUnity_one`, `Complex.sum_pow_shiftedRootsOfUnity_one`,
  `Complex.sum_zpow_shiftedRootsOfUnity_neg_one`, `Complex.sum_pow_shiftedRootsOfUnity_neg_one`.
- `Complex.prod_sub_erase_shiftedRootsOfUnity_eq_mul_pow`,
  `Complex.prod_sub_erase_shiftedRootsOfUnity`, `Complex.sum_prod_sub_erase_shiftedRootsOfUnity`,
  `Lagrange.basis_shiftedRootsOfUnity_mul`, `Complex.sum_shiftedRootsOfUnity_mul_prod_erase_sq`,
  `Complex.sum_div_sq_shiftedRootsOfUnity`.
- `Complex.sum_norm_sq_eval_lagrange_basis_shiftedRootsOfUnity`,
  `Complex.sum_norm_sq_eval_lagrange_basis_pair_one_I`.
- `Polynomial.linearMap_eq_sum_eval_iff`,
  `Polynomial.exists_linearMap_eq_sum_eval_shiftedRootsOfUnity_iff`,
  `Polynomial.norm_linearMap_le_sum_norm_of_eq_sum_eval`,
  `Polynomial.exists_circleSupNorm_eq_one_norm_linearMap_eq_sum_norm`,
  `Polynomial.sSup_norm_linearMap_eq_sum_norm`.

## References

* Marc Technau, *Shapiro's problem on polynomials with large partial sums of coefficients*,
  arXiv:2603.24405 (2026) (source licensed under CC BY 4.0).
-/

noncomputable section

open scoped Polynomial Real

namespace Complex

/-! ### Shifted Roots of Unity -/

section ShiftedRootsOfUnity

open Polynomial

/-- The finite set of complex $n$-th roots of $\varepsilon$, defined as the support of the roots
of $X^n - \varepsilon \in \mathbb{C}[X]$ for $n \ge 1$ and $\emptyset$ for $n = 0$. -/
@[expose] public def shiftedRootsOfUnity (n : ℕ) (ε : ℂ) : Finset ℂ :=
  if n = 0 then ∅ else (X ^ n - C ε : ℂ[X]).roots.toFinset

/-- Definitional unfolding of `Complex.shiftedRootsOfUnity`. -/
public theorem shiftedRootsOfUnity_def (n : ℕ) (ε : ℂ) :
    shiftedRootsOfUnity n ε =
      if n = 0 then ∅ else (X ^ n - C ε : ℂ[X]).roots.toFinset := rfl

/-- At degree `0`, `shiftedRootsOfUnity 0 ε` is the empty finset. -/
@[simp, grind =]
public theorem shiftedRootsOfUnity_zero_left (ε : ℂ) : shiftedRootsOfUnity 0 ε = ∅ := by
  simp [shiftedRootsOfUnity_def]

/-- Membership characterization for `shiftedRootsOfUnity n ε` when `n ≠ 0`:
`ω ∈ shiftedRootsOfUnity n ε ↔ ω ^ n = ε`. -/
@[simp, grind =]
public theorem mem_shiftedRootsOfUnity {n : ℕ} (hn : n ≠ 0) {ε ω : ℂ} :
    ω ∈ shiftedRootsOfUnity n ε ↔ ω ^ n = ε := by
  have hne : (X ^ n - C ε : ℂ[X]) ≠ 0 := X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hn) ε
  simp [shiftedRootsOfUnity_def, hn, mem_roots hne, sub_eq_zero]

/-- If $\varepsilon \neq 0$, then every root in `shiftedRootsOfUnity n ε` is nonzero. -/
public theorem ne_zero_of_mem_shiftedRootsOfUnity {n : ℕ} {ε ω : ℂ} (hε : ε ≠ 0)
    (hω : ω ∈ shiftedRootsOfUnity n ε) : ω ≠ 0 := by
  by_cases hn : n = 0
  · subst hn; simp at hω
  · rw [mem_shiftedRootsOfUnity hn] at hω
    rintro rfl
    exact hε (by simpa [hn] using hω.symm)

/-- If $\|\varepsilon\| = 1$, then every root in `shiftedRootsOfUnity n ε` lies on the unit
circle. -/
public theorem norm_eq_one_of_mem_shiftedRootsOfUnity {n : ℕ} {ε ω : ℂ} (hε : ‖ε‖ = 1)
    (hω : ω ∈ shiftedRootsOfUnity n ε) : ‖ω‖ = 1 := by
  by_cases hn : n = 0
  · subst hn; simp at hω
  · rw [mem_shiftedRootsOfUnity hn] at hω
    have hnorm : ‖ω‖ ^ n = 1 := by rw [← norm_pow, hω, hε]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (pow_lt_one₀ (norm_nonneg ω) hlt hn) hnorm
    · exact ne_of_gt (one_lt_pow₀ hgt hn) hnorm

private lemma separable_X_pow_sub_C {n : ℕ} (hn : n ≠ 0) {ε : ℂ} (hε : ε ≠ 0) :
    (X ^ n - C ε : ℂ[X]).Separable := by
  rw [Polynomial.Separable]
  have hderiv : derivative (X ^ n - C ε : ℂ[X]) = C (n : ℂ) * X ^ (n - 1) := by
    simp [derivative_X_pow]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hx : (X : ℂ[X]) * X ^ (n - 1) = X ^ n := by
    obtain _ | m := n
    · contradiction
    · simp [pow_succ']
  rw [hderiv]
  refine ⟨(-C ε⁻¹ : ℂ[X]), C ε⁻¹ * C (n : ℂ)⁻¹ * X, ?_⟩
  calc
    (-C ε⁻¹ : ℂ[X]) * (X ^ n - C ε) +
        C ε⁻¹ * C (n : ℂ)⁻¹ * X * (C (n : ℂ) * X ^ (n - 1))
      = -C ε⁻¹ * X ^ n + C ε⁻¹ * C ε +
          C ε⁻¹ * (C (n : ℂ)⁻¹ * C (n : ℂ)) * (X * X ^ (n - 1)) := by ring
    _ = -C ε⁻¹ * X ^ n + C (ε⁻¹ * ε) + C ε⁻¹ * C ((n : ℂ)⁻¹ * n) * X ^ n := by
        rw [← C_mul, ← C_mul, hx]
    _ = 1 := by simp [hε, hn0]

/-- For $n \ge 1$ and $\varepsilon \neq 0$, `shiftedRootsOfUnity n ε` has cardinality $n$. -/
@[simp, grind =]
public theorem card_shiftedRootsOfUnity {n : ℕ} (hn : 1 ≤ n) {ε : ℂ} (hε : ε ≠ 0) :
    (shiftedRootsOfUnity n ε).card = n := by
  have hn0 : n ≠ 0 := by omega
  have hsep := separable_X_pow_sub_C hn0 hε
  have hnodup : (X ^ n - C ε : ℂ[X]).roots.Nodup := nodup_roots hsep
  have hcard : (X ^ n - C ε : ℂ[X]).roots.card = (X ^ n - C ε : ℂ[X]).natDegree :=
    (IsAlgClosed.splits (X ^ n - C ε : ℂ[X])).natDegree_eq_card_roots.symm
  rw [shiftedRootsOfUnity_def]
  simp only [hn0, ↓reduceIte, Multiset.toFinset_card_of_nodup hnodup, hcard, natDegree_X_pow_sub_C]

/-- For $n \ge 1$ and $\varepsilon \neq 0$, the nodal polynomial over `shiftedRootsOfUnity n ε`
equals $X^n - \varepsilon$. -/
public theorem prod_X_sub_C_shiftedRootsOfUnity {n : ℕ} (hn : 1 ≤ n) {ε : ℂ} (hε : ε ≠ 0) :
    ∏ ω ∈ shiftedRootsOfUnity n ε, (X - C ω) = X ^ n - C ε := by
  have hn0 : n ≠ 0 := by omega
  have hmonic : (X ^ n - C ε : ℂ[X]).Monic := monic_X_pow_sub_C ε hn0
  have hsep := separable_X_pow_sub_C hn0 hε
  have hcard : (X ^ n - C ε : ℂ[X]).roots.card = (X ^ n - C ε : ℂ[X]).natDegree :=
    (IsAlgClosed.splits (X ^ n - C ε : ℂ[X])).natDegree_eq_card_roots.symm
  have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic hcard
  have hval : (shiftedRootsOfUnity n ε).val = (X ^ n - C ε : ℂ[X]).roots := by
    simp [shiftedRootsOfUnity_def, hn0, Multiset.dedup_eq_self.mpr (nodup_roots hsep)]
  rw [Finset.prod_eq_multiset_prod, hval]
  exact hprod

end ShiftedRootsOfUnity

/-! ### Orthogonality Relations -/

section Orthogonality

/-- **Orthogonality relation for shifted $n$-th roots of unity** (integer exponents): for
$n \ge 1$, $\varepsilon \neq 0$, and any $m \in \mathbb{Z}$,
$\sum_{\omega^n = \varepsilon} \omega^m$ equals $n \varepsilon^{m/n}$ when $n \mid m$ and $0$
otherwise. -/
public theorem sum_zpow_shiftedRootsOfUnity {n : ℕ} (hn : 1 ≤ n) {ε : ℂ} (hε : ε ≠ 0) (m : ℤ) :
    ∑ ω ∈ shiftedRootsOfUnity n ε, ω ^ m =
      if (n : ℤ) ∣ m then (n : ℂ) * ε ^ (m / (n : ℤ)) else 0 := by
  have hn0 : n ≠ 0 := by omega
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    have hterm : ∀ ω ∈ shiftedRootsOfUnity n ε, ω ^ ((n : ℤ) * k) = ε ^ k := fun ω hω ↦ by
      have hpow : ω ^ n = ε := (mem_shiftedRootsOfUnity hn0).mp hω
      rw [zpow_mul, zpow_natCast, hpow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_shiftedRootsOfUnity hn hε,
      nsmul_eq_mul, Int.mul_ediv_cancel_left k (Int.natCast_ne_zero.mpr hn0)]
  · let ζ : ℂ := Complex.exp (((2 * π / n : ℝ) : ℂ) * Complex.I)
    have hζ_pow : ζ ^ n = 1 := by
      rw [← exp_natCast_mul, show (n : ℂ) * (((2 * π / n : ℝ) : ℂ) * Complex.I) =
        2 * π * Complex.I by push_cast; field_simp [Nat.cast_ne_zero.mpr hn0],
        Complex.exp_two_pi_mul_I]
    have hζ_ne1 : ζ ^ m ≠ 1 := by
      rw [← exp_intCast_mul, Ne, Complex.exp_eq_one_iff]
      rintro ⟨k, hk⟩
      have hreal : (m : ℝ) * (2 * π / n) = (k : ℝ) * (2 * π) := by
        simpa [mul_assoc] using congrArg Complex.im hk
      have hm_real : (m : ℝ) = (n : ℝ) * (k : ℝ) := by
        field_simp [Nat.cast_ne_zero.mpr hn0, Real.pi_ne_zero] at hreal
        linarith
      have hm_int : m = (n : ℤ) * k := by exact_mod_cast hm_real
      exact hdvd ⟨k, hm_int⟩
    have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
    have hbij : ∑ ω ∈ shiftedRootsOfUnity n ε, (ζ * ω) ^ m =
        ∑ ω ∈ shiftedRootsOfUnity n ε, ω ^ m := by
      refine Finset.sum_bij (fun ω _ ↦ ζ * ω) (fun ω hω ↦ ?_) (fun ω₁ _ ω₂ _ h ↦ ?_)
        (fun ω hω ↦ ?_) (fun _ _ ↦ rfl)
      · rw [mem_shiftedRootsOfUnity hn0] at hω ⊢
        rw [mul_pow, hζ_pow, one_mul, hω]
      · exact mul_left_cancel₀ hζ0 h
      · refine ⟨ζ⁻¹ * ω, ?_, by simp [hζ0]⟩
        rw [mem_shiftedRootsOfUnity hn0] at hω ⊢
        rw [mul_pow, inv_pow, hζ_pow, inv_one, one_mul, hω]
    have hmul : ζ ^ m * ∑ ω ∈ shiftedRootsOfUnity n ε, ω ^ m =
        ∑ ω ∈ shiftedRootsOfUnity n ε, (ζ * ω) ^ m := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ ↦ (mul_zpow ζ ω m).symm
    have hsum : ∑ ω ∈ shiftedRootsOfUnity n ε, ω ^ m =
        ζ ^ m * ∑ ω ∈ shiftedRootsOfUnity n ε, ω ^ m :=
      hbij.symm.trans hmul.symm
    have hzero : (1 - ζ ^ m) * ∑ ω ∈ shiftedRootsOfUnity n ε, ω ^ m = 0 := by
      calc
        (1 - ζ ^ m) * ∑ ω ∈ shiftedRootsOfUnity n ε, ω ^ m
          = (∑ ω ∈ shiftedRootsOfUnity n ε, ω ^ m) -
              ζ ^ m * ∑ ω ∈ shiftedRootsOfUnity n ε, ω ^ m := by ring
        _ = 0 := sub_eq_zero.mpr hsum
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (Ne.symm hζ_ne1))

/-- **Orthogonality relation for shifted $n$-th roots of unity** (natural-number exponents). -/
public theorem sum_pow_shiftedRootsOfUnity {n : ℕ} (hn : 1 ≤ n) {ε : ℂ} (hε : ε ≠ 0) (m : ℕ) :
    ∑ ω ∈ shiftedRootsOfUnity n ε, ω ^ m =
      if n ∣ m then (n : ℂ) * ε ^ (m / n) else 0 := by
  have h := sum_zpow_shiftedRootsOfUnity hn hε (m : ℤ)
  simp only [zpow_natCast] at h
  rw [h]
  by_cases hdvd : n ∣ m
  · have hdvdZ : (n : ℤ) ∣ (m : ℤ) := Int.ofNat_dvd.mpr hdvd
    simp only [hdvdZ, ↓reduceIte, hdvd]
    rw [show (m : ℤ) / (n : ℤ) = ((m / n : ℕ) : ℤ) from (Int.natCast_ediv m n).symm,
      zpow_natCast]
  · have hdvdZ : ¬ (n : ℤ) ∣ (m : ℤ) := fun h1 ↦ hdvd (Int.ofNat_dvd.mp h1)
    simp [hdvd, hdvdZ]

/-- Standard orthogonality relation on the $n$-th roots of unity ($\varepsilon = 1$, integer
exponents). -/
public theorem sum_zpow_shiftedRootsOfUnity_one {n : ℕ} (hn : 1 ≤ n) (m : ℤ) :
    ∑ ω ∈ shiftedRootsOfUnity n 1, ω ^ m = if (n : ℤ) ∣ m then (n : ℂ) else 0 := by
  simpa using sum_zpow_shiftedRootsOfUnity hn one_ne_zero m

/-- Standard orthogonality relation on the $n$-th roots of unity ($\varepsilon = 1$, natural
exponents). -/
public theorem sum_pow_shiftedRootsOfUnity_one {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ∑ ω ∈ shiftedRootsOfUnity n 1, ω ^ m = if n ∣ m then (n : ℂ) else 0 := by
  simpa using sum_pow_shiftedRootsOfUnity hn one_ne_zero m

/-- Orthogonality relation on the negative $n$-th roots of unity ($\varepsilon = -1$, integer
exponents). -/
public theorem sum_zpow_shiftedRootsOfUnity_neg_one {n : ℕ} (hn : 1 ≤ n) (m : ℤ) :
    ∑ ω ∈ shiftedRootsOfUnity n (-1), ω ^ m =
      if (n : ℤ) ∣ m then (n : ℂ) * (-1 : ℂ) ^ (m / (n : ℤ)) else 0 :=
  sum_zpow_shiftedRootsOfUnity hn (neg_ne_zero.mpr one_ne_zero) m

/-- Orthogonality relation on the negative $n$-th roots of unity ($\varepsilon = -1$, natural
exponents). -/
public theorem sum_pow_shiftedRootsOfUnity_neg_one {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ∑ ω ∈ shiftedRootsOfUnity n (-1), ω ^ m =
      if n ∣ m then (n : ℂ) * (-1 : ℂ) ^ (m / n) else 0 :=
  sum_pow_shiftedRootsOfUnity hn (neg_ne_zero.mpr one_ne_zero) m

end Orthogonality

/-! ### Derivative and Lagrange Basis Identities -/

section DerivativeLagrange

open Polynomial

private lemma nodal_shiftedRootsOfUnity {n : ℕ} (hn : 1 ≤ n) {ε : ℂ} (hε : ε ≠ 0) :
    Lagrange.nodal (shiftedRootsOfUnity n ε) id = X ^ n - C ε :=
  prod_X_sub_C_shiftedRootsOfUnity hn hε

/-- First-order root-product identity in monomial form:
$\prod_{\varpi \neq \omega} (\omega - \varpi) = n \omega^{n - 1}$. -/
public theorem prod_sub_erase_shiftedRootsOfUnity_eq_mul_pow {n : ℕ} (hn : 1 ≤ n) {ε ω : ℂ}
    (hε : ε ≠ 0) (hω : ω ∈ shiftedRootsOfUnity n ε) :
    ∏ ϖ ∈ (shiftedRootsOfUnity n ε).erase ω, (ω - ϖ) = (n : ℂ) * ω ^ (n - 1) := by
  have heval := Lagrange.eval_nodal_derivative_eval_node_eq (v := id) hω
  simp only [Lagrange.eval_nodal, id_eq] at heval
  rw [← heval, nodal_shiftedRootsOfUnity hn hε]
  simp [derivative_X_pow]

/-- First-order root-product identity in shifted-root form:
$\prod_{\varpi \neq \omega} (\omega - \varpi) = n \varepsilon / \omega$. -/
public theorem prod_sub_erase_shiftedRootsOfUnity {n : ℕ} (hn : 1 ≤ n) {ε ω : ℂ} (hε : ε ≠ 0)
    (hω : ω ∈ shiftedRootsOfUnity n ε) :
    ∏ ϖ ∈ (shiftedRootsOfUnity n ε).erase ω, (ω - ϖ) = (n : ℂ) * ε / ω := by
  have hn0 : n ≠ 0 := by omega
  have hω0 : ω ≠ 0 := ne_zero_of_mem_shiftedRootsOfUnity hε hω
  have hpow : ω ^ n = ε := (mem_shiftedRootsOfUnity hn0).mp hω
  rw [prod_sub_erase_shiftedRootsOfUnity_eq_mul_pow hn hε hω, eq_div_iff hω0, mul_assoc,
    ← pow_succ, Nat.sub_add_cancel hn, hpow]

/-- Second-order root-product sum identity:
$2 \sum_{\xi \neq \omega} \prod_{\varpi \neq \omega, \xi} (\omega - \varpi) =
n(n - 1)\varepsilon / \omega^2$. -/
public theorem sum_prod_sub_erase_shiftedRootsOfUnity {n : ℕ} (hn : 1 ≤ n) {ε ω : ℂ} (hε : ε ≠ 0)
    (hω : ω ∈ shiftedRootsOfUnity n ε) :
    2 * ∑ ξ ∈ (shiftedRootsOfUnity n ε).erase ω,
      ∏ ϖ ∈ ((shiftedRootsOfUnity n ε).erase ω).erase ξ, (ω - ϖ) =
      (n : ℂ) * ((n : ℂ) - 1) * ε / ω ^ 2 := by
  classical
  have hn0 : n ≠ 0 := by omega
  have hω0 : ω ≠ 0 := ne_zero_of_mem_shiftedRootsOfUnity hε hω
  let Ω := shiftedRootsOfUnity n ε
  have hd2_nodal : (derivative (derivative (Lagrange.nodal Ω id))).eval ω =
      2 * ∑ ξ ∈ Ω.erase ω, ∏ ϖ ∈ (Ω.erase ω).erase ξ, (ω - ϖ) := by
    rw [Lagrange.derivative_nodal, derivative_sum, eval_finsetSum]
    simp_rw [Lagrange.derivative_nodal, eval_finsetSum, Lagrange.eval_nodal, id_eq]
    rw [← Finset.add_sum_erase _ _ hω]
    have hother : ∑ ξ ∈ Ω.erase ω, ∑ η ∈ Ω.erase ξ,
        ∏ ϖ ∈ (Ω.erase ξ).erase η, (ω - ϖ) =
        ∑ ξ ∈ Ω.erase ω, ∏ ϖ ∈ (Ω.erase ω).erase ξ, (ω - ϖ) := by
      refine Finset.sum_congr rfl fun ξ hξ ↦ ?_
      have hω_in : ω ∈ Ω.erase ξ := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hξ).1.symm, hω⟩
      have hrest : ∑ η ∈ (Ω.erase ξ).erase ω, ∏ ϖ ∈ (Ω.erase ξ).erase η, (ω - ϖ) = 0 :=
        Finset.sum_eq_zero fun η hη ↦ by
          have hω_mem : ω ∈ (Ω.erase ξ).erase η :=
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hη).1.symm, hω_in⟩
          exact Finset.prod_eq_zero hω_mem (sub_self ω)
      rw [← Finset.add_sum_erase _ _ hω_in, hrest, add_zero, Finset.erase_right_comm]
    rw [hother, two_mul]
  rw [← hd2_nodal, nodal_shiftedRootsOfUnity hn hε]
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · simp
  · have hd2_pow : (derivative (derivative (X ^ n - C ε : ℂ[X]))).eval ω =
        (n : ℂ) * ((n : ℂ) - 1) * ω ^ (n - 2) := by
      rw [derivative_sub, derivative_X_pow, derivative_C, sub_zero, derivative_C_mul,
        derivative_X_pow]
      simp only [eval_mul, eval_C, eval_pow, eval_X, Nat.cast_pred hn,
        show n - 1 - 1 = n - 2 by omega]
      ring
    rw [hd2_pow, eq_div_iff (pow_ne_zero 2 hω0), mul_assoc, ← pow_add,
      show n - 2 + 2 = n by omega, (mem_shiftedRootsOfUnity hn0).mp hω]

end DerivativeLagrange

end Complex

namespace Lagrange

open Polynomial

/-- Explicit rational factorization of the Lagrange basis polynomial on
`Complex.shiftedRootsOfUnity`:
$(X - \omega) L_{\Omega,\omega}(X) = \frac{\omega}{n\varepsilon}(X^n - \varepsilon)$. -/
public theorem basis_shiftedRootsOfUnity_mul {n : ℕ} (hn : 1 ≤ n) {ε ω : ℂ} (hε : ε ≠ 0)
    (hω : ω ∈ Complex.shiftedRootsOfUnity n ε) :
    (X - C ω) * Lagrange.basis (Complex.shiftedRootsOfUnity n ε) id ω =
      C (ω / ((n : ℂ) * ε)) * (X ^ n - C ε) := by
  have hprod : ∏ ϖ ∈ (Complex.shiftedRootsOfUnity n ε).erase ω, (ω - ϖ) = (n : ℂ) * ε / ω :=
    Complex.prod_sub_erase_shiftedRootsOfUnity hn hε hω
  have hbasis : Lagrange.basis (Complex.shiftedRootsOfUnity n ε) id ω =
      C (ω / ((n : ℂ) * ε)) * ∏ ϖ ∈ (Complex.shiftedRootsOfUnity n ε).erase ω, (X - C ϖ) := by
    simp only [Lagrange.basis, Lagrange.basisDivisor, id_eq, Finset.prod_mul_distrib, ← map_prod]
    rw [Finset.prod_inv_distrib, hprod, inv_div]
  rw [hbasis, mul_left_comm, Finset.mul_prod_erase (Complex.shiftedRootsOfUnity n ε)
    (fun ϖ ↦ X - C ϖ) hω, Complex.prod_X_sub_C_shiftedRootsOfUnity hn hε]

end Lagrange

namespace Complex

open Polynomial

section PartialFraction

private lemma isCoprime_X_sub_C_of_ne {a b : ℂ} (hab : a ≠ b) :
    IsCoprime (X - C a : ℂ[X]) (X - C b) := by
  refine ⟨C (b - a)⁻¹, -C (b - a)⁻¹, ?_⟩
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  calc
    C (b - a)⁻¹ * (X - C a) + -C (b - a)⁻¹ * (X - C b)
      = C (b - a)⁻¹ * C (b - a) := by rw [C_sub]; ring
    _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hba, C_1]

private lemma dvd_sq_of_eval_eq_zero_of_derivative_eval_eq_zero {p : ℂ[X]} {a : ℂ}
    (hp : p.eval a = 0) (hdp : (derivative p).eval a = 0) : (X - C a) ^ 2 ∣ p := by
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hp
  have hder : derivative p = q + (X - C a) * derivative q := by
    rw [hq, derivative_mul, derivative_X_sub_C, one_mul]
  have hqa : q.eval a = 0 := by
    have := congrArg (eval a) hder
    simp [hdp] at this
    exact this.symm
  obtain ⟨r, hr⟩ := dvd_iff_isRoot.mpr hqa
  exact ⟨r, by rw [hq, hr]; ring⟩

/-- Partial-fraction polynomial identity on `shiftedRootsOfUnity n ε`:
$\sum_{\omega^n = \varepsilon} \omega \prod_{\varpi \neq \omega} (X - \varpi)^2 =
n^2 \varepsilon X^{n - 1}$. -/
public theorem sum_shiftedRootsOfUnity_mul_prod_erase_sq {n : ℕ} (hn : 1 ≤ n)
    {ε : ℂ} (hε : ε ≠ 0) :
    ∑ ω ∈ shiftedRootsOfUnity n ε,
      C ω * (∏ ϖ ∈ (shiftedRootsOfUnity n ε).erase ω, (X - C ϖ) ^ 2) =
      C ((n : ℂ) ^ 2 * ε) * X ^ (n - 1) := by
  classical
  have hn0 : n ≠ 0 := by omega
  let Ω := shiftedRootsOfUnity n ε
  let P : ℂ[X] := ∑ ω ∈ Ω, C ω * (∏ ϖ ∈ Ω.erase ω, (X - C ϖ) ^ 2)
  let Q : ℂ[X] := C ((n : ℂ) ^ 2 * ε) * X ^ (n - 1)
  have hP_eval : ∀ ω₀ ∈ Ω, P.eval ω₀ = Q.eval ω₀ := fun ω₀ hω₀ ↦ by
    have hω₀0 : ω₀ ≠ 0 := ne_zero_of_mem_shiftedRootsOfUnity hε hω₀
    have hpow : ω₀ ^ n = ε := (mem_shiftedRootsOfUnity hn0).mp hω₀
    rw [show P.eval ω₀ = ∑ ω ∈ Ω, ω * ∏ ϖ ∈ Ω.erase ω, (ω₀ - ϖ) ^ 2 by
      simp [P, eval_finsetSum, eval_prod]]
    have hrest : ∑ ω ∈ Ω.erase ω₀, ω * ∏ ϖ ∈ Ω.erase ω, (ω₀ - ϖ) ^ 2 = 0 :=
      Finset.sum_eq_zero fun ω hω ↦ by
        have hmem : ω₀ ∈ Ω.erase ω := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hω).1.symm, hω₀⟩
        rw [Finset.prod_eq_zero hmem (by simp), mul_zero]
    rw [← Finset.add_sum_erase _ _ hω₀, hrest, add_zero]
    have hprod : ∏ ϖ ∈ Ω.erase ω₀, (ω₀ - ϖ) ^ 2 = ((n : ℂ) * ε / ω₀) ^ 2 := by
      rw [Finset.prod_pow, prod_sub_erase_shiftedRootsOfUnity hn hε hω₀]
    have hmul : ω₀ * ω₀ ^ (n - 1) = ε := by
      rw [← pow_succ', Nat.sub_add_cancel hn, hpow]
    rw [hprod]
    calc
      ω₀ * ((n : ℂ) * ε / ω₀) ^ 2 = (n : ℂ) ^ 2 * ε * (ε / ω₀) := by field_simp [hω₀0]
      _ = (n : ℂ) ^ 2 * ε * ω₀ ^ (n - 1) := by rw [← hmul, mul_div_cancel_left₀ _ hω₀0]
      _ = Q.eval ω₀ := by simp only [Q, eval_mul, eval_C, eval_pow, eval_X]
  have hdP_eval : ∀ ω₀ ∈ Ω, (derivative P).eval ω₀ = (derivative Q).eval ω₀ := fun ω₀ hω₀ ↦ by
    have hω₀0 : ω₀ ≠ 0 := ne_zero_of_mem_shiftedRootsOfUnity hε hω₀
    have hpow : ω₀ ^ n = ε := (mem_shiftedRootsOfUnity hn0).mp hω₀
    have hd_term : ∀ ω ∈ Ω, derivative (C ω * ∏ ϖ ∈ Ω.erase ω, (X - C ϖ) ^ 2) =
        C ω * (2 * (∏ ϖ ∈ Ω.erase ω, (X - C ϖ)) *
          ∑ ξ ∈ Ω.erase ω, ∏ ϖ ∈ (Ω.erase ω).erase ξ, (X - C ϖ)) := fun ω _ ↦ by
      have hsq : ∏ ϖ ∈ Ω.erase ω, (X - C ϖ) ^ 2 = (∏ ϖ ∈ Ω.erase ω, (X - C ϖ)) ^ 2 := by
        rw [Finset.prod_pow]
      have hd_nodal : derivative (∏ ϖ ∈ Ω.erase ω, (X - C ϖ)) =
          ∑ ξ ∈ Ω.erase ω, ∏ ϖ ∈ (Ω.erase ω).erase ξ, (X - C ϖ) := by
        simpa [Lagrange.nodal] using Lagrange.derivative_nodal (s := Ω.erase ω) (v := id)
      rw [derivative_C_mul, hsq, derivative_pow, Nat.cast_ofNat, pow_one, hd_nodal, map_ofNat,
        mul_assoc]
    have hrest : ∑ ω ∈ Ω.erase ω₀, eval ω₀ (C ω * ((2 * ∏ ϖ ∈ Ω.erase ω, (X - C ϖ)) *
        ∑ ξ ∈ Ω.erase ω, ∏ ϖ ∈ (Ω.erase ω).erase ξ, (X - C ϖ))) = 0 :=
      Finset.sum_eq_zero fun ω hω ↦ by
        have hmem : ω₀ ∈ Ω.erase ω := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hω).1.symm, hω₀⟩
        simp only [eval_mul, eval_C, eval_ofNat, eval_prod, eval_sub, eval_X]
        rw [Finset.prod_eq_zero hmem (sub_self ω₀), mul_zero, zero_mul, mul_zero]
    rw [show derivative P = ∑ ω ∈ Ω, derivative (C ω * ∏ ϖ ∈ Ω.erase ω, (X - C ϖ) ^ 2) from
      derivative_sum, Finset.sum_congr rfl hd_term, eval_finsetSum,
      ← Finset.add_sum_erase _ _ hω₀, hrest, add_zero]
    simp only [eval_mul, eval_C, eval_ofNat, eval_prod, eval_sub, eval_X, eval_finsetSum]
    have h1 := prod_sub_erase_shiftedRootsOfUnity hn hε hω₀
    have h2 := sum_prod_sub_erase_shiftedRootsOfUnity hn hε hω₀
    have hmain : ω₀ * (2 * (∏ ϖ ∈ Ω.erase ω₀, (ω₀ - ϖ)) *
        ∑ ξ ∈ Ω.erase ω₀, ∏ ϖ ∈ (Ω.erase ω₀).erase ξ, (ω₀ - ϖ)) =
        (n : ℂ) ^ 2 * ((n : ℂ) - 1) * ε ^ 2 / ω₀ ^ 2 := by
      calc
        ω₀ * (2 * (∏ ϖ ∈ Ω.erase ω₀, (ω₀ - ϖ)) *
            ∑ ξ ∈ Ω.erase ω₀, ∏ ϖ ∈ (Ω.erase ω₀).erase ξ, (ω₀ - ϖ))
          = ω₀ * ((∏ ϖ ∈ Ω.erase ω₀, (ω₀ - ϖ)) *
              (2 * ∑ ξ ∈ Ω.erase ω₀, ∏ ϖ ∈ (Ω.erase ω₀).erase ξ, (ω₀ - ϖ))) := by ring
        _ = ω₀ * (((n : ℂ) * ε / ω₀) * ((n : ℂ) * ((n : ℂ) - 1) * ε / ω₀ ^ 2)) := by
          rw [h1, h2]
        _ = (n : ℂ) ^ 2 * ((n : ℂ) - 1) * ε ^ 2 / ω₀ ^ 2 := by field_simp [hω₀0]
    rw [hmain]
    rcases Nat.eq_or_lt_of_le hn with rfl | hn2
    · simp [Q]
    · have hmul : ω₀ ^ 2 * ω₀ ^ (n - 2) = ε := by
        rw [← pow_add, show 2 + (n - 2) = n by omega, hpow]
      have hdQ : (derivative Q).eval ω₀ =
          (n : ℂ) ^ 2 * ((n : ℂ) - 1) * ε * ω₀ ^ (n - 2) := by
        simp only [Q, derivative_C_mul, derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X,
          Nat.cast_pred hn, show n - 1 - 1 = n - 2 by omega]
        ring
      rw [hdQ, div_eq_iff (pow_ne_zero 2 hω₀0)]
      calc
        (n : ℂ) ^ 2 * ((n : ℂ) - 1) * ε ^ 2
          = (n : ℂ) ^ 2 * ((n : ℂ) - 1) * ε * (ω₀ ^ 2 * ω₀ ^ (n - 2)) := by rw [hmul]; ring
        _ = ((n : ℂ) ^ 2 * ((n : ℂ) - 1) * ε * ω₀ ^ (n - 2)) * ω₀ ^ 2 := by ring
  have hdvd : (∏ ω ∈ Ω, (X - C ω) ^ 2) ∣ P - Q := by
    refine Finset.prod_dvd_of_coprime ?_ fun ω hω ↦ ?_
    · intro a _ b _ hab
      exact (isCoprime_X_sub_C_of_ne hab).pow
    · exact dvd_sq_of_eval_eq_zero_of_derivative_eval_eq_zero
        (by simp [hP_eval ω hω]) (by simp [hdP_eval ω hω])
  by_contra hne
  have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg_le : (∏ ω ∈ Ω, (X - C ω) ^ 2).natDegree ≤ (P - Q).natDegree :=
    natDegree_le_of_dvd hdvd hsub_ne
  have hdeg_prod : (∏ ω ∈ Ω, (X - C ω) ^ 2).natDegree = 2 * n := by
    rw [Finset.prod_pow, natDegree_pow, prod_X_sub_C_shiftedRootsOfUnity hn hε,
      natDegree_X_pow_sub_C, mul_comm]
  have hdeg_P : P.natDegree ≤ 2 * n - 2 := by
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun ω hω ↦ ?_)
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [Finset.prod_pow, natDegree_pow]
    have hprod_deg : (∏ ϖ ∈ Ω.erase ω, (X - C ϖ)).natDegree ≤ n - 1 := by
      calc
        (∏ ϖ ∈ Ω.erase ω, (X - C ϖ)).natDegree
          ≤ ∑ _ϖ ∈ Ω.erase ω, (X - C _ϖ).natDegree := natDegree_prod_le _ _
        _ = (Ω.erase ω).card := by simp
        _ = n - 1 := by rw [Finset.card_erase_of_mem hω, card_shiftedRootsOfUnity hn hε]
    omega
  have hdeg_Q : Q.natDegree ≤ 2 * n - 2 := by
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_X_pow]
    omega
  have hdeg_sub : (P - Q).natDegree ≤ 2 * n - 2 :=
    (natDegree_sub_le P Q).trans (max_le hdeg_P hdeg_Q)
  omega

/-- Partial-fraction evaluation identity on `shiftedRootsOfUnity n ε`: for $n \ge 1$,
$\varepsilon \neq 0$, and $z^n \neq \varepsilon$,
$\sum_{\omega^n = \varepsilon} \frac{\omega}{(z - \omega)^2} =
\frac{n^2 \varepsilon z^{n - 1}}{(z^n - \varepsilon)^2}$. -/
public theorem sum_div_sq_shiftedRootsOfUnity {n : ℕ} (hn : 1 ≤ n) {ε z : ℂ} (hε : ε ≠ 0)
    (hz : z ^ n ≠ ε) :
    ∑ ω ∈ shiftedRootsOfUnity n ε, ω / (z - ω) ^ 2 =
      (n : ℂ) ^ 2 * ε * z ^ (n - 1) / (z ^ n - ε) ^ 2 := by
  have hn0 : n ≠ 0 := by omega
  let Ω := shiftedRootsOfUnity n ε
  have hprod_eval : ∏ ϖ ∈ Ω, (z - ϖ) ^ 2 = (z ^ n - ε) ^ 2 := by
    rw [Finset.prod_pow]
    have h := congrArg (eval z) (prod_X_sub_C_shiftedRootsOfUnity hn hε)
    simp only [eval_prod, eval_sub, eval_X, eval_C, eval_pow] at h
    rw [h]
  have hden : (z ^ n - ε) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hz)
  have heval := congrArg (eval z) (sum_shiftedRootsOfUnity_mul_prod_erase_sq hn hε)
  simp only [eval_finsetSum, eval_mul, eval_C, eval_prod, eval_pow, eval_sub, eval_X] at heval
  rw [eq_div_iff hden, Finset.sum_mul]
  calc
    ∑ ω ∈ Ω, ω / (z - ω) ^ 2 * (z ^ n - ε) ^ 2
      = ∑ ω ∈ Ω, ω * ∏ ϖ ∈ Ω.erase ω, (z - ϖ) ^ 2 := by
        refine Finset.sum_congr rfl fun ω hω ↦ ?_
        have hzw : z - ω ≠ 0 := sub_ne_zero.mpr fun h ↦ hz (h ▸ (mem_shiftedRootsOfUnity hn0).mp hω)
        rw [← hprod_eval, ← Finset.mul_prod_erase Ω (fun ϖ ↦ (z - ϖ) ^ 2) hω]
        field_simp [pow_ne_zero 2 hzw]
    _ = (n : ℂ) ^ 2 * ε * z ^ (n - 1) := heval

end PartialFraction

/-! ### Newman's Unit-Circle $L^2$ Lagrange Identity -/

section NewmanIdentity

/-- **Newman's unit-circle $L^2$ Lagrange identity**: for $n \ge 1$, $\|\varepsilon\| = 1$, and
$\|z\| = 1$, the Lagrange basis polynomials for `shiftedRootsOfUnity n ε` satisfy
$\sum_{\omega \in \Omega_{n,\varepsilon}} |L_{\Omega,\omega}(z)|^2 = 1$. -/
theorem sum_norm_sq_eval_lagrange_basis_shiftedRootsOfUnity {n : ℕ} (hn : 1 ≤ n) {ε z : ℂ}
    (hε : ‖ε‖ = 1) (hz : ‖z‖ = 1) :
    ∑ ω ∈ shiftedRootsOfUnity n ε,
      ‖(Lagrange.basis (shiftedRootsOfUnity n ε) id ω).eval z‖ ^ 2 = 1 := by
  have hn0 : n ≠ 0 := by omega
  have hε0 : ε ≠ 0 := norm_ne_zero_iff.mp (by simp [hε])
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by simp [hz])
  let Ω := shiftedRootsOfUnity n ε
  by_cases hz_mem : z ∈ Ω
  · have hrest : ∑ ω ∈ Ω.erase z, ‖(Lagrange.basis Ω id ω).eval z‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun ω hω ↦ by
        have hev : (Lagrange.basis Ω id ω).eval z = 0 := by
          simpa using Lagrange.eval_basis_of_ne (v := id) (Finset.mem_erase.mp hω).1 hz_mem
        rw [hev, norm_zero, zero_pow two_ne_zero]
    rw [← Finset.add_sum_erase _ _ hz_mem, hrest, add_zero]
    have heval_z : (Lagrange.basis Ω id z).eval z = 1 := by
      simpa using Lagrange.eval_basis_self Function.injective_id.injOn hz_mem
    rw [heval_z, norm_one, one_pow]
  · have hzn : z ^ n ≠ ε := fun h ↦ hz_mem ((mem_shiftedRootsOfUnity hn0).mpr h)
    have hconj_z : starRingEnd ℂ z = z⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [Complex.conj_mul', hz, Complex.ofReal_one, one_pow]
    have hconj_ε : starRingEnd ℂ ε = ε⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [Complex.conj_mul', hε, Complex.ofReal_one, one_pow]
    have hterm : ∀ ω ∈ Ω, ((‖(Lagrange.basis Ω id ω).eval z‖ ^ 2 : ℝ) : ℂ) =
        ((z ^ n - ε) ^ 2 / ((n : ℂ) ^ 2 * ε * z ^ (n - 1))) * (ω / (z - ω) ^ 2) := by
      intro ω hω
      have hω0 : ω ≠ 0 := ne_zero_of_mem_shiftedRootsOfUnity hε0 hω
      have hω_norm : ‖ω‖ = 1 := norm_eq_one_of_mem_shiftedRootsOfUnity hε hω
      have hconj_ω : starRingEnd ℂ ω = ω⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [Complex.conj_mul', hω_norm, Complex.ofReal_one, one_pow]
      have hzw : z - ω ≠ 0 := sub_ne_zero.mpr fun h ↦ hz_mem (h ▸ hω)
      have hL_mul := congrArg (Polynomial.eval z) (Lagrange.basis_shiftedRootsOfUnity_mul hn hε0 hω)
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_pow] at hL_mul
      have hL : (Lagrange.basis Ω id ω).eval z = (ω / ((n : ℂ) * ε)) * (z ^ n - ε) / (z - ω) :=
        eq_div_of_mul_eq hzw (by rw [mul_comm, hL_mul])
      have hn_conj : starRingEnd ℂ (n : ℂ) = (n : ℂ) := by simp
      have hz_pow_mul : z * z ^ (n - 1) = z ^ n := by
        rw [← pow_succ', Nat.sub_add_cancel hn]
      rw [Complex.ofReal_pow, ← Complex.mul_conj', mul_comm, hL]
      simp only [map_div₀, map_mul, map_sub, map_pow, hn_conj, hconj_ω, hconj_ε, hconj_z]
      have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      have hpow_zn : z ^ n ≠ 0 := pow_ne_zero _ hz0
      have hsub_ne : ω - z ≠ 0 := sub_ne_zero.mpr fun h ↦ hz_mem (h.symm ▸ hω)
      have h1 : (z⁻¹) ^ n - ε⁻¹ = (ε - z ^ n) / (z ^ n * ε) := by
        rw [inv_pow]
        field_simp [hpow_zn, hε0]
      have h2 : z⁻¹ - ω⁻¹ = (ω - z) / (z * ω) := by
        field_simp [hz0, hω0]
      rw [h1, h2]
      field_simp [hω0, hε0, hz0, hn_c, hzw, hsub_ne, hpow_zn]
      rw [← hz_pow_mul]
      ring
    have hsum_c : ((∑ ω ∈ Ω, ‖(Lagrange.basis Ω id ω).eval z‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_sum, Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        sum_div_sq_shiftedRootsOfUnity hn hε0 hzn]
      have hnum : (n : ℂ) ^ 2 * ε * z ^ (n - 1) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hn0)) hε0)
          (pow_ne_zero _ hz0)
      have hden : (z ^ n - ε) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hzn)
      field_simp [hnum, hden]
    exact Complex.ofReal_inj.mp hsum_c

/-- **Sharpness counterexample** showing that Newman's unit-circle $L^2$ identity fails on general
subsets of roots of unity: on $\{1, i\}$ at $z = -1$, the sum of squared Lagrange basis norms
equals $3 \neq 1$. -/
theorem sum_norm_sq_eval_lagrange_basis_pair_one_I :
    ∑ ω ∈ ({1, Complex.I} : Finset ℂ),
      ‖(Lagrange.basis ({1, Complex.I} : Finset ℂ) id ω).eval (-1)‖ ^ 2 = 3 ∧
    ∑ ω ∈ ({1, Complex.I} : Finset ℂ),
      ‖(Lagrange.basis ({1, Complex.I} : Finset ℂ) id ω).eval (-1)‖ ^ 2 ≠ 1 := by
  have h1i : (1 : ℂ) ≠ Complex.I := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have h1 : ‖(Lagrange.basis ({1, Complex.I} : Finset ℂ) id 1).eval (-1)‖ ^ 2 = 1 := by
    rw [Lagrange.basis_pair_left h1i, Lagrange.basisDivisor, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, id_eq, id_eq]
    have hnum : ‖(-1 - Complex.I : ℂ)‖ ^ 2 = 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      norm_num
    have hden : ‖(1 - Complex.I : ℂ)‖ ^ 2 = 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      norm_num
    rw [norm_mul, norm_inv, mul_pow, inv_pow, hnum, hden]
    norm_num
  have h2 : ‖(Lagrange.basis ({1, Complex.I} : Finset ℂ) id Complex.I).eval (-1)‖ ^ 2 = 2 := by
    rw [Lagrange.basis_pair_right h1i, Lagrange.basisDivisor, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, id_eq, id_eq]
    have hnum : ‖(-1 - 1 : ℂ)‖ ^ 2 = 4 := by norm_num
    have hden : ‖(Complex.I - 1 : ℂ)‖ ^ 2 = 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      norm_num
    rw [norm_mul, norm_inv, mul_pow, inv_pow, hnum, hden]
    norm_num
  have hsum : ∑ ω ∈ ({1, Complex.I} : Finset ℂ),
      ‖(Lagrange.basis ({1, Complex.I} : Finset ℂ) id ω).eval (-1)‖ ^ 2 = 3 := by
    rw [Finset.sum_pair h1i, h1, h2]
    norm_num
  exact ⟨hsum, by rw [hsum]; norm_num⟩

end NewmanIdentity

end Complex

namespace Polynomial

/-! ### Point-Evaluation Decomposition and Dual Functional Norm -/

section DualFunctionalNorm

private lemma mem_degreeLT_X_pow {d k : ℕ} (hk : k < d) : (X ^ k : ℂ[X]) ∈ degreeLT ℂ d :=
  mem_degreeLT.mpr ((degree_X_pow_le k).trans_lt (Nat.cast_lt.mpr hk))

private lemma degreeLT_eq_sum_fin {d : ℕ} (f : degreeLT ℂ d) :
    f = ∑ k : Fin d, (f : ℂ[X]).coeff (k : ℕ) •
      (⟨X ^ (k : ℕ), mem_degreeLT_X_pow k.isLt⟩ : degreeLT ℂ d) := by
  apply Subtype.ext
  push_cast
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (f : ℂ[X]).coeff k • X ^ k) d]
  ext m
  rw [finsetSum_coeff]
  by_cases hm : m < d
  · rw [Finset.sum_eq_single m (fun k _ hkm ↦ by simp [coeff_X_pow, hkm.symm])
      (fun h ↦ absurd (Finset.mem_range.mpr hm) h)]
    simp [smul_eq_C_mul]
  · have hm_ge : d ≤ m := le_of_not_gt hm
    have hf_deg : (f : ℂ[X]).degree < m :=
      (mem_degreeLT.mp f.property).trans_le (Nat.cast_le.mpr hm_ge)
    rw [coeff_eq_zero_of_degree_lt hf_deg, Finset.sum_eq_zero]
    intro k hk
    have hkm : k ≠ m := ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hk) hm_ge)
    simp [coeff_X_pow, hkm.symm]

/-- A linear functional $\ell : \mathbb{C}[X]^{< d} \to \mathbb{C}$ agrees with a weighted sum of
point evaluations $\sum_{\omega \in s} u_\omega f(\omega)$ if and only if the weights solve the
moment equations $\sum_{\omega \in s} u_\omega \omega^k = \ell(X^k)$ for all $k < d$. -/
theorem linearMap_eq_sum_eval_iff (s : Finset ℂ) (d : ℕ) (ℓ : degreeLT ℂ d →ₗ[ℂ] ℂ)
    (u : ℂ → ℂ) :
    (∀ f : degreeLT ℂ d, ℓ f = ∑ ω ∈ s, u ω * (f : ℂ[X]).eval ω) ↔
      ∀ k : ℕ, ∀ hk : k < d,
        ∑ ω ∈ s, u ω * ω ^ k =
          ℓ ⟨X ^ k, mem_degreeLT.mpr ((degree_X_pow_le k).trans_lt (Nat.cast_lt.mpr hk))⟩ := by
  refine ⟨fun h k hk ↦ ?_, fun h f ↦ ?_⟩
  · simpa using (h ⟨X ^ k, mem_degreeLT_X_pow hk⟩).symm
  · conv_lhs => rw [degreeLT_eq_sum_fin f]
    rw [map_sum]
    simp_rw [map_smul, smul_eq_mul, ← h _ (Fin.isLt _), Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    simp_rw [mul_left_comm ((f : ℂ[X]).coeff _) (u ω)]
    rw [← Finset.mul_sum]
    congr 1
    conv_rhs => rw [degreeLT_eq_sum_fin f]
    push_cast
    simp [eval_finsetSum, eval_smul, smul_eq_mul]

/-- Existential criterion for point-evaluation decomposition on `Complex.shiftedRootsOfUnity`:
a linear functional $\ell : \mathbb{C}[X]^{< d} \to \mathbb{C}$ is a linear combination of point
evaluations on `Complex.shiftedRootsOfUnity n ε` if and only if the moment system
$\sum_{\omega \in \Omega_{n,\varepsilon}} u_\omega \omega^k = \ell(X^k)$ ($0 \le k < d$) admits a
solution. -/
theorem exists_linearMap_eq_sum_eval_shiftedRootsOfUnity_iff (n : ℕ) (ε : ℂ) (d : ℕ)
    (ℓ : degreeLT ℂ d →ₗ[ℂ] ℂ) :
    (∃ u : ℂ → ℂ, ∀ f : degreeLT ℂ d,
        ℓ f = ∑ ω ∈ Complex.shiftedRootsOfUnity n ε, u ω * (f : ℂ[X]).eval ω) ↔
      ∃ u : ℂ → ℂ, ∀ k : ℕ, ∀ hk : k < d,
        ∑ ω ∈ Complex.shiftedRootsOfUnity n ε, u ω * ω ^ k =
          ℓ ⟨X ^ k, mem_degreeLT.mpr ((degree_X_pow_le k).trans_lt (Nat.cast_lt.mpr hk))⟩ :=
  exists_congr fun u ↦ linearMap_eq_sum_eval_iff (Complex.shiftedRootsOfUnity n ε) d ℓ u

/-- **Dual functional upper bound**: if $\|\varepsilon\| = 1$ and $\ell : \mathbb{C}[X]^{< d} \to
\mathbb{C}$ is represented as
$\ell(f) = \sum_{\omega \in \Omega_{n,\varepsilon}} u_\omega f(\omega)$,
then $\|\ell(f)\| \le \sum_{\omega \in \Omega_{n,\varepsilon}} \|u_\omega\|$ for every
$f \in \mathbb{C}[X]^{< d}$ with $\|f\|_{\mathbb{T}} \le 1$. -/
theorem norm_linearMap_le_sum_norm_of_eq_sum_eval {n : ℕ} {ε : ℂ} (hε : ‖ε‖ = 1) {d : ℕ}
    {ℓ : degreeLT ℂ d →ₗ[ℂ] ℂ} {u : ℂ → ℂ}
    (hℓ : ∀ f : degreeLT ℂ d,
      ℓ f = ∑ ω ∈ Complex.shiftedRootsOfUnity n ε, u ω * (f : ℂ[X]).eval ω)
    {f : degreeLT ℂ d} (hf : (f : ℂ[X]).circleSupNorm ≤ 1) :
    ‖ℓ f‖ ≤ ∑ ω ∈ Complex.shiftedRootsOfUnity n ε, ‖u ω‖ := by
  rw [hℓ f]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ω hω ↦ ?_)
  rw [norm_mul]
  have hω_norm : ‖ω‖ = 1 := Complex.norm_eq_one_of_mem_shiftedRootsOfUnity hε hω
  have hev : ‖(f : ℂ[X]).eval ω‖ ≤ 1 :=
    ((f : ℂ[X]).norm_eval_le_circleSupNorm_of_norm_eq_one hω_norm).trans hf
  exact mul_le_of_le_one_right (norm_nonneg _) hev

/-- **Sharp attainment for dual point-evaluation functionals**: if $n \ge 1$, $\|\varepsilon\| = 1$,
$d \ge 2n - 1$, and $\ell : \mathbb{C}[X]^{< d} \to \mathbb{C}$ satisfies
$\ell(f) = \sum_{\omega \in \Omega_{n,\varepsilon}} u_\omega f(\omega)$, then there exists
$f \in \mathbb{C}[X]^{< d}$ with $\|f\|_{\mathbb{T}} = 1$, $\deg f \le 2n - 2$, and
$\|\ell(f)\| = \sum_{\omega \in \Omega_{n,\varepsilon}} \|u_\omega\|$. -/
theorem exists_circleSupNorm_eq_one_norm_linearMap_eq_sum_norm {n : ℕ} (hn : 1 ≤ n) {ε : ℂ}
    (hε : ‖ε‖ = 1) {d : ℕ} (hd : 2 * n - 1 ≤ d) {ℓ : degreeLT ℂ d →ₗ[ℂ] ℂ} {u : ℂ → ℂ}
    (hℓ : ∀ f : degreeLT ℂ d,
      ℓ f = ∑ ω ∈ Complex.shiftedRootsOfUnity n ε, u ω * (f : ℂ[X]).eval ω) :
    ∃ f : degreeLT ℂ d, (f : ℂ[X]).circleSupNorm = 1 ∧ (f : ℂ[X]).natDegree ≤ 2 * n - 2 ∧
      ‖ℓ f‖ = ∑ ω ∈ Complex.shiftedRootsOfUnity n ε, ‖u ω‖ := by
  let Ω := Complex.shiftedRootsOfUnity n ε
  have hε0 : ε ≠ 0 := norm_ne_zero_iff.mp (by simp [hε])
  by_cases hzero : ∀ ω ∈ Ω, u ω = 0
  · have h1_mem : (1 : ℂ[X]) ∈ degreeLT ℂ d := by
      rw [mem_degreeLT, degree_one]
      exact_mod_cast (by omega : 0 < d)
    refine ⟨⟨1, h1_mem⟩, circleSupNorm_one, by simp, ?_⟩
    rw [hℓ ⟨1, h1_mem⟩]
    simp only [eval_one, mul_one]
    have hsum1 : ∑ ω ∈ Ω, u ω = 0 := Finset.sum_eq_zero fun ω hω ↦ hzero ω hω
    have hsum2 : ∑ ω ∈ Ω, ‖u ω‖ = 0 := Finset.sum_eq_zero fun ω hω ↦ by simp [hzero ω hω]
    rw [hsum1, norm_zero, hsum2]
  · push Not at hzero
    obtain ⟨ω₀, hω₀_mem, hω₀_ne⟩ := hzero
    let S := Ω.filter (fun ω ↦ u ω ≠ 0)
    let c : ℂ → ℂ := fun ω ↦ starRingEnd ℂ (u ω) / (‖u ω‖ : ℂ)
    let f₀ : ℂ[X] := ∑ ω ∈ S, c ω • (Lagrange.basis Ω id ω) ^ 2
    have hf₀_natDeg : f₀.natDegree ≤ 2 * n - 2 := by
      refine (natDegree_sum_le _ _).trans (Finset.sup_le fun ω hω ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [smul_eq_C_mul]
      refine (natDegree_C_mul_le _ _).trans ?_
      rw [natDegree_pow, Lagrange.natDegree_basis Function.injective_id.injOn
        (Finset.mem_filter.mp hω).1, Complex.card_shiftedRootsOfUnity hn hε0]
      omega
    have hf₀_mem : f₀ ∈ degreeLT ℂ d := by
      rw [mem_degreeLT]
      exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (by omega : f₀.natDegree < d))
    have hc_norm : ∀ ω ∈ S, ‖c ω‖ = 1 := fun ω hω ↦ by
      have hu : u ω ≠ 0 := (Finset.mem_filter.mp hω).2
      have hnu : 0 < ‖u ω‖ := norm_pos_iff.mpr hu
      rw [norm_div, Complex.norm_conj, Complex.norm_of_nonneg hnu.le, div_self hnu.ne']
    have hf₀_eval_mem : ∀ ω ∈ Ω, f₀.eval ω = if u ω ≠ 0 then c ω else 0 := fun ω hω ↦ by
      simp only [f₀, eval_finsetSum, eval_smul, eval_pow, smul_eq_mul]
      by_cases hu : u ω = 0
      · simp only [ne_eq, hu, not_true_eq_false, ↓reduceIte]
        refine Finset.sum_eq_zero fun ϖ hϖ ↦ ?_
        have hne : ϖ ≠ ω := by
          intro h
          subst h
          exact (Finset.mem_filter.mp hϖ).2 hu
        have hev : (Lagrange.basis Ω id ϖ).eval ω = 0 := by
          simpa using Lagrange.eval_basis_of_ne (v := id) hne hω
        rw [hev, zero_pow two_ne_zero, mul_zero]
      · simp only [ne_eq, hu, not_false_eq_true, ↓reduceIte]
        have hωS : ω ∈ S := Finset.mem_filter.mpr ⟨hω, hu⟩
        have hrest : ∑ ϖ ∈ S.erase ω, c ϖ * ((Lagrange.basis Ω id ϖ).eval ω) ^ 2 = 0 :=
          Finset.sum_eq_zero fun ϖ hϖ ↦ by
            have hev : (Lagrange.basis Ω id ϖ).eval ω = 0 := by
              simpa using Lagrange.eval_basis_of_ne (v := id) (Finset.mem_erase.mp hϖ).1 hω
            rw [hev, zero_pow two_ne_zero, mul_zero]
        rw [← Finset.add_sum_erase _ _ hωS, hrest, add_zero]
        have heval_ω : (Lagrange.basis Ω id ω).eval ω = 1 := by
          simpa using Lagrange.eval_basis_self Function.injective_id.injOn hω
        rw [heval_ω, one_pow, mul_one]
    have hf₀_sup : f₀.circleSupNorm = 1 := by
      refine le_antisymm (circleSupNorm_le_iff.mpr fun z hz ↦ ?_) ?_
      · simp only [f₀, eval_finsetSum, eval_smul, eval_pow, smul_eq_mul]
        calc
          ‖∑ ω ∈ S, c ω * ((Lagrange.basis Ω id ω).eval z) ^ 2‖
            ≤ ∑ ω ∈ S, ‖c ω * ((Lagrange.basis Ω id ω).eval z) ^ 2‖ := norm_sum_le _ _
          _ = ∑ ω ∈ S, ‖(Lagrange.basis Ω id ω).eval z‖ ^ 2 := by
              refine Finset.sum_congr rfl fun ω hω ↦ ?_
              rw [norm_mul, norm_pow, hc_norm ω hω, one_mul]
          _ ≤ ∑ ω ∈ Ω, ‖(Lagrange.basis Ω id ω).eval z‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
                sq_nonneg _
          _ = 1 := Complex.sum_norm_sq_eval_lagrange_basis_shiftedRootsOfUnity hn hε hz
      · have hω₀_norm : ‖ω₀‖ = 1 := Complex.norm_eq_one_of_mem_shiftedRootsOfUnity hε hω₀_mem
        have hle := f₀.norm_eval_le_circleSupNorm_of_norm_eq_one hω₀_norm
        rw [hf₀_eval_mem ω₀ hω₀_mem] at hle
        simp only [ne_eq, hω₀_ne, not_false_eq_true, ↓reduceIte,
          hc_norm ω₀ (Finset.mem_filter.mpr ⟨hω₀_mem, hω₀_ne⟩)] at hle
        exact hle
    have hℓ_val : ℓ ⟨f₀, hf₀_mem⟩ = ((∑ ω ∈ Ω, ‖u ω‖ : ℝ) : ℂ) := by
      rw [hℓ ⟨f₀, hf₀_mem⟩, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun ω hω ↦ ?_
      rw [hf₀_eval_mem ω hω]
      split_ifs with hu
      · have hnu : (‖u ω‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hu).ne'
        dsimp only [c]
        rw [mul_div_assoc', Complex.mul_conj', div_eq_iff hnu]
        ring
      · push Not at hu
        simp [hu]
    refine ⟨⟨f₀, hf₀_mem⟩, hf₀_sup, hf₀_natDeg, ?_⟩
    rw [hℓ_val, Complex.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]

/-- **Dual unit-circle norm of a point-evaluation functional**: for $n \ge 1$,
$\|\varepsilon\| = 1$, $d \ge 2n - 1$, and $\ell : \mathbb{C}[X]^{< d} \to \mathbb{C}$ satisfying
$\ell(f) = \sum_{\omega \in \Omega_{n,\varepsilon}} u_\omega f(\omega)$,
$\sup\{\|\ell(f)\| : f \in \mathbb{C}[X]^{< d},\, \|f\|_{\mathbb{T}} \le 1\} =
\sum_{\omega \in \Omega_{n,\varepsilon}} \|u_\omega\|$. -/
theorem sSup_norm_linearMap_eq_sum_norm {n : ℕ} (hn : 1 ≤ n) {ε : ℂ} (hε : ‖ε‖ = 1) {d : ℕ}
    (hd : 2 * n - 1 ≤ d) {ℓ : degreeLT ℂ d →ₗ[ℂ] ℂ} {u : ℂ → ℂ}
    (hℓ : ∀ f : degreeLT ℂ d,
      ℓ f = ∑ ω ∈ Complex.shiftedRootsOfUnity n ε, u ω * (f : ℂ[X]).eval ω) :
    sSup {r : ℝ | ∃ f : degreeLT ℂ d, (f : ℂ[X]).circleSupNorm ≤ 1 ∧ ‖ℓ f‖ = r} =
      ∑ ω ∈ Complex.shiftedRootsOfUnity n ε, ‖u ω‖ := by
  obtain ⟨f, hf_sup, _, hf_eq⟩ :=
    exists_circleSupNorm_eq_one_norm_linearMap_eq_sum_norm hn hε hd hℓ
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨‖ℓ f‖, f, hf_sup.le, rfl⟩ ?_
    rintro _ ⟨g, hg, rfl⟩
    exact norm_linearMap_le_sum_norm_of_eq_sum_eval hε hℓ hg
  · refine le_csSup ⟨∑ ω ∈ Complex.shiftedRootsOfUnity n ε, ‖u ω‖, ?_⟩ ⟨f, hf_sup.le, hf_eq⟩
    rintro _ ⟨g, hg, rfl⟩
    exact norm_linearMap_le_sum_norm_of_eq_sum_eval hε hℓ hg

end DualFunctionalNorm

end Polynomial

end
