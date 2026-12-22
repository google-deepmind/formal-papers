module

public import PaperLib.KnotTheory.JonesPolynomial.Basic
public import TauCeti.KnotTheory.Burau.Normalization
public import TauCeti.KnotTheory.Markov.Conway

import TauCeti.KnotTheory.Markov.Alexander
import TauCeti.KnotTheory.Markov.Skein

/-!
# Exponent Parity and Root-of-Unity Evaluations of the Braid Jones Polynomial

This module establishes the component-parity sign law, Laurent exponent parity, odd-component
compression into integral powers of $t = T^2$, nonvanishing, component-count recovery, and special
evaluations at roots of unity ($T = \pm 1$, $T^2 = -1$, and primitive third and sixth roots of
unity) for the closed-braid Jones polynomial `TauCeti.MarkovBraid.jonesPolynomial`.

## Main declarations

- `TauCeti.halfExponentCompress`: Laurent coefficient-halving map sending $P \in R[T; T^{-1}]$ to
  the Laurent polynomial with $k$-th coefficient $[T^{2k}] P$, together with
  `TauCeti.halfExponentCompress_def`, `TauCeti.coeff_halfExponentCompress`,
  `TauCeti.halfExponentCompress_eval₂_sq`, `TauCeti.eval₂_C_genericUnit_sq_injective`,
  `TauCeti.eval₂_sq_halfExponentCompress_of_coeff_two_mul_add_one_eq_zero`, and
  `TauCeti.exists_eval₂_sq_iff_coeff_two_mul_add_one_eq_zero`.
- `TauCeti.MarkovBraid.neg_one_pow_componentCount_sigma_mul_sub_one`,
  `TauCeti.MarkovBraid.even_componentCount_sigma_mul_iff`,
  `TauCeti.MarkovBraid.odd_componentCount_sigma_mul_iff`,
  `TauCeti.MarkovBraid.neg_one_pow_componentCount_strandIncl_sub_one`: parity flip of the closure
  component count under single crossing insertion or strand inclusion.
- `TauCeti.MarkovBraid.rescale_neg_one_jonesPolynomial`,
  `TauCeti.MarkovBraid.eval₂_neg_jonesPolynomial`,
  `TauCeti.MarkovBraid.coeff_jonesPolynomial_eq_zero_of_not_even_iff`: sign-substitution law
  $V(\beta)(-T) = (-1)^{c(\beta) - 1} V(\beta)(T)$ and vanishing of Laurent coefficients of opposite
  parity to $c(\beta) - 1$.
- `TauCeti.MarkovBraid.rescale_neg_one_jonesPolynomial_of_odd`,
  `TauCeti.MarkovBraid.coeff_jonesPolynomial_two_mul_add_one_of_odd`,
  `TauCeti.MarkovBraid.eval₂_sq_halfExponentCompress_of_odd`,
  `TauCeti.MarkovBraid.existsUnique_eval₂_sq_eq_jonesPolynomial_of_odd`,
  `TauCeti.MarkovBraid.IsKnot.rescale_neg_one_jonesPolynomial`,
  `TauCeti.MarkovBraid.IsKnot.coeff_jonesPolynomial_two_mul_add_one`,
  `TauCeti.MarkovBraid.IsKnot.eval₂_sq_halfExponentCompress`,
  `TauCeti.MarkovBraid.IsKnot.existsUnique_eval₂_sq_eq_jonesPolynomial`,
  `TauCeti.MarkovBraid.rescale_neg_one_jonesPolynomial_of_even`,
  `TauCeti.MarkovBraid.coeff_jonesPolynomial_two_mul_of_even`: odd-component and knot compression
  into $t = T^2$, and even-component anti-invariance under $T \mapsto -T$.
- `TauCeti.MarkovBraid.eval₂_one_jonesPolynomial`,
  `TauCeti.MarkovBraid.eval₂_neg_one_jonesPolynomial`,
  `TauCeti.MarkovBraid.sum_coeff_jonesPolynomial`,
  `TauCeti.MarkovBraid.jonesPolynomial_ne_zero`,
  `TauCeti.MarkovBraid.componentCount_eq_of_jonesPolynomial_eq`,
  `TauCeti.MarkovBraid.odd_componentCount_iff_exists_eval₂_sq`: evaluations at $T = \pm 1$,
  universal nonvanishing $V(\beta) \neq 0$, determination of $c(\beta)$ from $V(\beta)$, and the
  equivalence between odd component count and $T^2$-compression.
- `TauCeti.MarkovBraid.eval₂_jonesPolynomial_eq_eval₂_conwayPolynomial`,
  `TauCeti.MarkovBraid.eval₂_jonesPolynomial_eq_normalizedBurauAlexander`,
  `TauCeti.MarkovBraid.eval₂_jonesPolynomial_of_sq_add_add_one_eq_zero`,
  `TauCeti.MarkovBraid.eval₂_jonesPolynomial_of_sq_sub_add_one_eq_zero`: specializations at
  $T^2 = -1$ (recovering the Conway and normalized Burau Alexander invariants) and at roots of
  $T^2 \pm T + 1 = 0$.

## Source correspondence

-
  `TauCeti.halfExponentCompress`, `TauCeti.MarkovBraid.rescale_neg_one_jonesPolynomial`,
  `TauCeti.MarkovBraid.eval₂_one_jonesPolynomial`,
  `TauCeti.MarkovBraid.eval₂_neg_one_jonesPolynomial`,
  `TauCeti.MarkovBraid.eval₂_jonesPolynomial_eq_eval₂_conwayPolynomial`,
  `TauCeti.MarkovBraid.eval₂_jonesPolynomial_of_sq_add_add_one_eq_zero`,
  `TauCeti.MarkovBraid.eval₂_jonesPolynomial_of_sq_sub_add_one_eq_zero`.
-
  `TauCeti.halfExponentCompress`, `TauCeti.halfExponentCompress_def`,
  `TauCeti.coeff_halfExponentCompress`, `TauCeti.halfExponentCompress_eval₂_sq`,
  `TauCeti.eval₂_C_genericUnit_sq_injective`,
  `TauCeti.eval₂_sq_halfExponentCompress_of_coeff_two_mul_add_one_eq_zero`,
  `TauCeti.exists_eval₂_sq_iff_coeff_two_mul_add_one_eq_zero`,
  `TauCeti.MarkovBraid.neg_one_pow_componentCount_sigma_mul_sub_one`,
  `TauCeti.MarkovBraid.even_componentCount_sigma_mul_iff`,
  `TauCeti.MarkovBraid.odd_componentCount_sigma_mul_iff`,
  `TauCeti.MarkovBraid.neg_one_pow_componentCount_strandIncl_sub_one`,
  `TauCeti.MarkovBraid.rescale_neg_one_jonesPolynomial`,
  `TauCeti.MarkovBraid.eval₂_neg_jonesPolynomial`,
  `TauCeti.MarkovBraid.coeff_jonesPolynomial_eq_zero_of_not_even_iff`,
  `TauCeti.MarkovBraid.rescale_neg_one_jonesPolynomial_of_odd`,
  `TauCeti.MarkovBraid.coeff_jonesPolynomial_two_mul_add_one_of_odd`,
  `TauCeti.MarkovBraid.eval₂_sq_halfExponentCompress_of_odd`,
  `TauCeti.MarkovBraid.existsUnique_eval₂_sq_eq_jonesPolynomial_of_odd`,
  `TauCeti.MarkovBraid.IsKnot.rescale_neg_one_jonesPolynomial`,
  `TauCeti.MarkovBraid.IsKnot.coeff_jonesPolynomial_two_mul_add_one`,
  `TauCeti.MarkovBraid.IsKnot.eval₂_sq_halfExponentCompress`,
  `TauCeti.MarkovBraid.IsKnot.existsUnique_eval₂_sq_eq_jonesPolynomial`,
  `TauCeti.MarkovBraid.rescale_neg_one_jonesPolynomial_of_even`,
  `TauCeti.MarkovBraid.coeff_jonesPolynomial_two_mul_of_even`,
  `TauCeti.MarkovBraid.odd_componentCount_iff_rescale_neg_one`,
  `TauCeti.MarkovBraid.even_componentCount_iff_rescale_neg_one`,
  `TauCeti.MarkovBraid.odd_componentCount_iff_exists_eval₂_sq`.
-
  `TauCeti.MarkovBraid.eval₂_one_jonesPolynomial`,
  `TauCeti.MarkovBraid.eval₂_neg_one_jonesPolynomial`,
  `TauCeti.MarkovBraid.sum_coeff_jonesPolynomial`,
  `TauCeti.MarkovBraid.IsKnot.eval₂_one_jonesPolynomial`,
  `TauCeti.MarkovBraid.IsKnot.eval₂_neg_one_jonesPolynomial`,
  `TauCeti.MarkovBraid.IsKnot.sum_coeff_jonesPolynomial`,
  `TauCeti.MarkovBraid.jonesPolynomial_ne_zero`,
  `TauCeti.MarkovBraid.componentCount_eq_of_jonesPolynomial_eq`,
  `TauCeti.MarkovBraid.isKnot_iff_eval₂_neg_one_jonesPolynomial`,
  `TauCeti.MarkovBraid.isKnot_iff_eval₂_one_jonesPolynomial`,
  `TauCeti.MarkovBraid.eval₂_jonesPolynomial_eq_eval₂_conwayPolynomial`,
  `TauCeti.MarkovBraid.eval₂_jonesPolynomial_eq_normalizedBurauAlexander`,
  `TauCeti.MarkovBraid.eval₂_jonesPolynomial_of_sq_add_add_one_eq_zero`,
  `TauCeti.MarkovBraid.eval₂_jonesPolynomial_of_sq_sub_add_one_eq_zero`,
  `TauCeti.MarkovBraid.IsKnot.eval₂_jonesPolynomial_of_sq_sub_add_one_eq_zero`,
  `TauCeti.MarkovBraid.isKnot_sigma_pow_three`,
  `TauCeti.MarkovBraid.halfExponentCompress_jonesPolynomial_sigma_pow_three`.
-/

public section

open scoped LaurentPolynomial Polynomial

namespace TauCeti

section HalfExponentCompress

open LaurentPolynomial

section Semiring

variable {R : Type*} [Semiring R]

/-- The Laurent coefficient-halving map sending $P \in R[T; T^{-1}]$ to the Laurent polynomial whose
coefficient at $T^k$ is the coefficient of $T^{2k}$ in $P$, discarding odd-exponent terms. -/
noncomputable def halfExponentCompress (P : R[T;T⁻¹]) : R[T;T⁻¹] :=
  AddMonoidAlgebra.comapDomain (2 * ·) (mul_right_injective₀ (two_ne_zero : (2 : ℤ) ≠ 0)) P

/-- Defining equation for `TauCeti.halfExponentCompress` via `AddMonoidAlgebra.comapDomain`. -/
theorem halfExponentCompress_def (P : R[T;T⁻¹]) :
    halfExponentCompress P =
      AddMonoidAlgebra.comapDomain (2 * ·)
        (mul_right_injective₀ (two_ne_zero : (2 : ℤ) ≠ 0)) P :=
  (rfl)

/-- The `k`-th coefficient of `halfExponentCompress P` equals the `2 * k`-th coefficient of `P`. -/
@[simp, grind =]
theorem coeff_halfExponentCompress (P : R[T;T⁻¹]) (k : ℤ) :
    (halfExponentCompress P).coeff k = P.coeff (2 * k) := by
  rw [halfExponentCompress_def, AddMonoidAlgebra.coeff_comapDomain, Finsupp.comapDomain_apply]

@[simp]
theorem halfExponentCompress_zero : halfExponentCompress (0 : R[T;T⁻¹]) = 0 := by
  ext k
  simp

@[simp]
theorem halfExponentCompress_add (P Q : R[T;T⁻¹]) :
    halfExponentCompress (P + Q) = halfExponentCompress P + halfExponentCompress Q := by
  ext k
  simp

@[simp]
theorem halfExponentCompress_one : halfExponentCompress (1 : R[T;T⁻¹]) = 1 := by
  ext k
  rw [coeff_halfExponentCompress, ← T_zero, T_apply, T_apply]
  simp [eq_comm]

@[simp]
theorem halfExponentCompress_C (r : R) : halfExponentCompress (C r : R[T;T⁻¹]) = C r := by
  ext k
  simp [C_apply]

@[simp]
theorem halfExponentCompress_smul (r : R) (P : R[T;T⁻¹]) :
    halfExponentCompress (r • P) = r • halfExponentCompress P := by
  ext k
  simp

@[simp]
theorem halfExponentCompress_C_mul (r : R) (P : R[T;T⁻¹]) :
    halfExponentCompress (C r * P) = C r * halfExponentCompress P := by
  rw [← smul_eq_C_mul, halfExponentCompress_smul, smul_eq_C_mul]

@[simp]
theorem halfExponentCompress_T_two_mul (k : ℤ) :
    halfExponentCompress (T (2 * k) : R[T;T⁻¹]) = T k := by
  ext m
  simp [T_apply]

@[simp]
theorem halfExponentCompress_T_two_mul_add_one (k : ℤ) :
    halfExponentCompress (T (2 * k + 1) : R[T;T⁻¹]) = 0 := by
  ext m
  rw [coeff_halfExponentCompress, T_apply, AddMonoidAlgebra.coeff_zero, FunLike.coe_zero,
    Pi.zero_apply]
  split_ifs with h
  · omega
  · rfl

end Semiring

section Ring

variable {R : Type*} [Ring R]

@[simp]
theorem halfExponentCompress_neg (P : R[T;T⁻¹]) :
    halfExponentCompress (-P) = -halfExponentCompress P := by
  ext k
  simp

@[simp]
theorem halfExponentCompress_sub (P Q : R[T;T⁻¹]) :
    halfExponentCompress (P - Q) = halfExponentCompress P - halfExponentCompress Q := by
  rw [sub_eq_add_neg, halfExponentCompress_add, halfExponentCompress_neg, ← sub_eq_add_neg]

end Ring

section CommSemiring

variable {R : Type*} [CommSemiring R]

private theorem eval₂_sq_T (k : ℤ) :
    eval₂ C (genericUnit R ^ 2) (T k) = T (2 * k) := by
  have hk : ((genericUnit R ^ 2) ^ k : R[T;T⁻¹]ˣ) = genericUnit R ^ (2 * k) := by
    rw [← zpow_natCast, ← zpow_mul]
    rfl
  rw [eval₂_T, hk, genericUnit_zpow_val]

/-- Evaluating $W \in R[T; T^{-1}]$ at $T \mapsto T^2$ places the $k$-th coefficient of $W$ in
degree $2k$. -/
@[simp]
theorem coeff_eval₂_sq_two_mul (W : R[T;T⁻¹]) (k : ℤ) :
    (eval₂ C (genericUnit R ^ 2) W).coeff (2 * k) = W.coeff k := by
  induction W using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T n a =>
    rw [RingHom.map_mul, eval₂_C, eval₂_sq_T, ← single_eq_C_mul_T, ← single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      Finsupp.single_apply]
    simp

/-- Evaluating any $W \in R[T; T^{-1}]$ at $T \mapsto T^2$ produces zero in every odd degree
$2k + 1$. -/
@[simp]
theorem coeff_eval₂_sq_two_mul_add_one (W : R[T;T⁻¹]) (k : ℤ) :
    (eval₂ C (genericUnit R ^ 2) W).coeff (2 * k + 1) = 0 := by
  induction W using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T n a =>
    rw [RingHom.map_mul, eval₂_C, eval₂_sq_T, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    split_ifs with h
    · omega
    · rfl

/-- Compressing halves of exponents is a left inverse to substituting $T \mapsto T^2$. -/
@[simp]
theorem halfExponentCompress_eval₂_sq (W : R[T;T⁻¹]) :
    halfExponentCompress (eval₂ C (genericUnit R ^ 2) W) = W := by
  ext k
  rw [coeff_halfExponentCompress, coeff_eval₂_sq_two_mul]

/-- The substitution $T \mapsto T^2$ on $R[T; T^{-1}]$ is injective over any commutative semiring
$R$. -/
theorem eval₂_C_genericUnit_sq_injective :
    Function.Injective (eval₂ (C : R →+* R[T;T⁻¹]) (genericUnit R ^ 2)) :=
  Function.LeftInverse.injective halfExponentCompress_eval₂_sq

/-- If every odd-exponent coefficient of $P \in R[T; T^{-1}]$ vanishes, then evaluating
`halfExponentCompress P` at $T \mapsto T^2$ recovers $P$. -/
theorem eval₂_sq_halfExponentCompress_of_coeff_two_mul_add_one_eq_zero {P : R[T;T⁻¹]}
    (hodd : ∀ k : ℤ, P.coeff (2 * k + 1) = 0) :
    eval₂ C (genericUnit R ^ 2) (halfExponentCompress P) = P := by
  ext d
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' d
  · rw [coeff_eval₂_sq_two_mul, coeff_halfExponentCompress]
  · rw [coeff_eval₂_sq_two_mul_add_one, hodd]

/-- A Laurent polynomial $P \in R[T; T^{-1}]$ lies in the image of $T \mapsto T^2$ if and only if
all of its odd-degree coefficients vanish. -/
theorem exists_eval₂_sq_iff_coeff_two_mul_add_one_eq_zero (P : R[T;T⁻¹]) :
    (∃ W : R[T;T⁻¹], eval₂ C (genericUnit R ^ 2) W = P) ↔
      ∀ k : ℤ, P.coeff (2 * k + 1) = 0 :=
  ⟨fun ⟨W, hW⟩ k ↦ hW ▸ coeff_eval₂_sq_two_mul_add_one W k,
    fun hodd ↦ ⟨halfExponentCompress P,
      eval₂_sq_halfExponentCompress_of_coeff_two_mul_add_one_eq_zero hodd⟩⟩

end CommSemiring

end HalfExponentCompress

namespace MarkovBraid

open BraidGroup LaurentPolynomial

/-! ### Component-count parity under crossing changes and strand inclusion -/

private theorem neg_one_pow_componentCount_sigma_mul_sub_one_int {n : ℕ} (c : BraidGroup (n + 1))
    (i : Fin n) :
    (-1 : ℤ) ^ (componentCount ⟨n, sigma (n := n + 1) i * c⟩ - 1) =
      -((-1 : ℤ) ^ (componentCount ⟨n, c⟩ - 1)) := by
  set σ : Equiv.Perm (Fin (n + 1)) := permHom (n + 1) c
  set τ : Equiv.Perm (Fin (n + 1)) := transposition (n := n + 1) i
  have hc₁ : componentCount ⟨n, c⟩ = orbitCount σ := componentCount_eq_orbitCount ⟨n, c⟩
  have hc₂ : componentCount ⟨n, sigma (n := n + 1) i * c⟩ = orbitCount (τ * σ) := by
    rw [componentCount_eq_orbitCount]
    simp [σ, τ]
  have hpos₁ : 1 ≤ orbitCount σ := hc₁ ▸ componentCount_pos ⟨n, c⟩
  have hpos₂ : 1 ≤ orbitCount (τ * σ) :=
    hc₂ ▸ componentCount_pos ⟨n, sigma (n := n + 1) i * c⟩
  have hle₁ : orbitCount σ ≤ n + 1 := by
    simpa using σ.orbitCount_le_card
  have hle₂ : orbitCount (τ * σ) ≤ n + 1 := by
    simpa using (τ * σ).orbitCount_le_card
  have hsignτ : Equiv.Perm.sign τ = -1 := by
    rw [show τ = Equiv.swap (strand (n := n + 1) i) (strandSucc (n := n + 1) i) from
      transposition_eq_swap (n := n + 1) i,
      Equiv.Perm.sign_swap (strand_ne_strandSucc (n := n + 1) i)]
  have hsign : ((-1 : ℤˣ) ^ (n + 1 - orbitCount (τ * σ)) : ℤˣ) =
      -((-1 : ℤˣ) ^ (n + 1 - orbitCount σ)) := by
    have hs₁ := σ.sign_eq_neg_one_pow_card_sub_orbitCount
    have hs₂ := (τ * σ).sign_eq_neg_one_pow_card_sub_orbitCount
    simp only [Fintype.card_fin] at hs₁ hs₂
    rw [← hs₁, ← hs₂, map_mul, hsignτ, neg_one_mul]
  have hval : (-1 : ℤ) ^ (n + 1 - orbitCount (τ * σ)) =
      -((-1 : ℤ) ^ (n + 1 - orbitCount σ)) := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] using
      congrArg Units.val hsign
  have hflip {m : ℕ} (hm₁ : 1 ≤ m) (hm₂ : m ≤ n + 1) :
      (-1 : ℤ) ^ (n + 1 - m) * (-1 : ℤ) ^ n = (-1 : ℤ) ^ (m - 1) := by
    rw [← pow_add, show n + 1 - m + n = m - 1 + 2 * (n + 1 - m) by omega, pow_add, pow_mul]
    norm_num
  rw [hc₁, hc₂, ← hflip hpos₁ hle₁, ← hflip hpos₂ hle₂, hval, neg_mul]

/-- Multiplying a braid on the left by an elementary generator $\sigma_i$ flips the sign
$(-1)^{c(\beta) - 1}$ in any ring $R$. -/
theorem neg_one_pow_componentCount_sigma_mul_sub_one {R : Type*} [Ring R] {n : ℕ}
    (c : BraidGroup (n + 1)) (i : Fin n) :
    (-1 : R) ^ (componentCount ⟨n, sigma (n := n + 1) i * c⟩ - 1) =
      -((-1 : R) ^ (componentCount ⟨n, c⟩ - 1)) := by
  simpa only [map_pow, map_neg, map_one] using
    congrArg (Int.castRingHom R) (neg_one_pow_componentCount_sigma_mul_sub_one_int c i)

/-- Multiplying a braid on the left by $\sigma_i$ switches the parity of its closure component
count: the new closure has an even number of components if and only if the original closure has an
odd number of components. -/
theorem even_componentCount_sigma_mul_iff {n : ℕ} (c : BraidGroup (n + 1)) (i : Fin n) :
    Even (componentCount ⟨n, sigma (n := n + 1) i * c⟩) ↔ Odd (componentCount ⟨n, c⟩) := by
  have h := neg_one_pow_componentCount_sigma_mul_sub_one_int c i
  have hpos₁ : 1 ≤ componentCount ⟨n, c⟩ := componentCount_pos ⟨n, c⟩
  have hpos₂ : 1 ≤ componentCount ⟨n, sigma (n := n + 1) i * c⟩ :=
    componentCount_pos ⟨n, sigma (n := n + 1) i * c⟩
  constructor
  · rintro ⟨k, hk⟩
    by_contra hnot
    obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hnot
    have hk' : componentCount ⟨n, sigma (n := n + 1) i * c⟩ - 1 = 2 * (k - 1) + 1 := by omega
    have hm' : componentCount ⟨n, c⟩ - 1 = 2 * (m - 1) + 1 := by omega
    rw [hk', hm', Odd.neg_one_pow ⟨k - 1, rfl⟩, Odd.neg_one_pow ⟨m - 1, rfl⟩] at h
    omega
  · rintro ⟨m, hm⟩
    by_contra hnot
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hnot
    have hk' : componentCount ⟨n, sigma (n := n + 1) i * c⟩ - 1 = 2 * k := by omega
    have hm' : componentCount ⟨n, c⟩ - 1 = 2 * m := by omega
    rw [hk', hm', Even.neg_one_pow ⟨k, by omega⟩, Even.neg_one_pow ⟨m, by omega⟩] at h
    omega

/-- Multiplying a braid on the left by $\sigma_i$ yields an odd number of closure components if and
only if the original closure has an even number of components. -/
theorem odd_componentCount_sigma_mul_iff {n : ℕ} (c : BraidGroup (n + 1)) (i : Fin n) :
    Odd (componentCount ⟨n, sigma (n := n + 1) i * c⟩) ↔ Even (componentCount ⟨n, c⟩) := by
  rw [← Nat.not_even_iff_odd, even_componentCount_sigma_mul_iff, Nat.not_odd_iff_even]

/-- Adjoining an uncrossed top strand flips the sign $(-1)^{c(\beta) - 1}$ in any ring $R$. -/
theorem neg_one_pow_componentCount_strandIncl_sub_one {R : Type*} [Ring R] {n : ℕ}
    (b : BraidGroup (n + 1)) :
    (-1 : R) ^ (componentCount ⟨n + 1, strandIncl b⟩ - 1) =
      -((-1 : R) ^ (componentCount ⟨n, b⟩ - 1)) := by
  have hpos : 1 ≤ componentCount ⟨n, b⟩ := componentCount_pos ⟨n, b⟩
  rw [componentCount_strandIncl, show componentCount ⟨n, b⟩ + 1 - 1 =
    (componentCount ⟨n, b⟩ - 1) + 1 by omega, pow_succ, mul_neg_one]

/-! ### Sign-substitution law and Laurent exponent parity -/

/-- Sign-substitution law for the closed-braid Jones polynomial: substituting $T \mapsto -T$ via
`LaurentPolynomial.rescale ℤ (-1)` multiplies `β.jonesPolynomial` by $(-1)^{c(\beta) - 1}$. -/
@[simp]
theorem rescale_neg_one_jonesPolynomial (β : MarkovBraid) :
    LaurentPolynomial.rescale ℤ (-1 : ℤˣ) β.jonesPolynomial =
      (-1 : ℤ[T;T⁻¹]) ^ (β.componentCount - 1) * β.jonesPolynomial := by
  let x : ℤ[T;T⁻¹]ˣ := (isUnit_T (-2)).unit
  have hx : (x : ℤ[T;T⁻¹]) = T (-2) := IsUnit.unit_spec _
  have hxinv : ((x⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T 2 :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hx, ← T_add]; simp)
  have hT_neg_two : LaurentPolynomial.rescale ℤ (-1 : ℤˣ) (T (-2)) = T (-2) := by simp
  have hT_two : LaurentPolynomial.rescale ℤ (-1 : ℤˣ) (T 2) = T 2 := by simp
  have hT_one : LaurentPolynomial.rescale ℤ (-1 : ℤˣ) (T 1) = -T 1 := by simp
  have hT_neg_one : LaurentPolynomial.rescale ℤ (-1 : ℤˣ) (T (-1)) = -T (-1) := by simp
  refine congrFun (eq_of_skein (R := ℤ[T;T⁻¹]) (M := ℤ[T;T⁻¹]) x (-(T 1 - T (-1))) (T 1 + T (-1))
    (F := fun γ ↦ LaurentPolynomial.rescale ℤ (-1 : ℤˣ) γ.jonesPolynomial)
    (G := fun γ ↦ (-1 : ℤ[T;T⁻¹]) ^ (γ.componentCount - 1) * γ.jonesPolynomial)
    (fun _ _ h ↦ by rw [h.jonesPolynomial_eq])
    (fun _ _ h ↦ by rw [h.componentCount_eq, h.jonesPolynomial_eq])
    (fun n c i ↦ ?_) (fun n c i ↦ ?_) (fun n b ↦ ?_) (fun n b ↦ ?_) ?_) β
  · have hs := congrArg (LaurentPolynomial.rescale ℤ (-1 : ℤˣ)) (jonesPolynomial_skein 1 c i)
    simp only [one_mul, map_sub, map_mul, hT_neg_two, hT_two, hT_one, hT_neg_one] at hs
    simp only [smul_eq_mul, hx, hxinv]
    linear_combination hs
  · have hs := jonesPolynomial_skein 1 c i
    have hcc : componentCount ⟨n, (sigma (n := n + 1) i)⁻¹ * c⟩ =
        componentCount ⟨n, sigma (n := n + 1) i * c⟩ := by
      simpa only [one_mul] using componentCount_mul_sigma_inv_mul 1 c i
    simp only [one_mul] at hs
    simp only [smul_eq_mul, hx, hxinv, hcc]
    have hpar : (-1 : ℤ[T;T⁻¹]) ^ (componentCount ⟨n, sigma (n := n + 1) i * c⟩ - 1) =
        -((-1 : ℤ[T;T⁻¹]) ^ (componentCount ⟨n, c⟩ - 1)) :=
      neg_one_pow_componentCount_sigma_mul_sub_one c i
    calc
      T (-2) * ((-1 : ℤ[T;T⁻¹]) ^ (componentCount ⟨n, sigma (n := n + 1) i * c⟩ - 1) *
            jonesPolynomial ⟨n, sigma (n := n + 1) i * c⟩) -
          T 2 * ((-1 : ℤ[T;T⁻¹]) ^ (componentCount ⟨n, sigma (n := n + 1) i * c⟩ - 1) *
            jonesPolynomial ⟨n, (sigma (n := n + 1) i)⁻¹ * c⟩)
        = (-1 : ℤ[T;T⁻¹]) ^ (componentCount ⟨n, sigma (n := n + 1) i * c⟩ - 1) *
            (T (-2) * jonesPolynomial ⟨n, sigma (n := n + 1) i * c⟩ -
              T 2 * jonesPolynomial ⟨n, (sigma (n := n + 1) i)⁻¹ * c⟩) := by ring
      _ = -(T 1 - T (-1)) * ((-1 : ℤ[T;T⁻¹]) ^ (componentCount ⟨n, c⟩ - 1) *
            jonesPolynomial ⟨n, c⟩) := by
          rw [hs, hpar]
          ring
  · rw [jonesPolynomial_strandIncl, map_mul, map_neg, map_add, hT_one, hT_neg_one, smul_eq_mul]
    ring
  · rw [jonesPolynomial_strandIncl, neg_one_pow_componentCount_strandIncl_sub_one, smul_eq_mul]
    ring
  · simp

private theorem eval₂_neg_eq_eval₂_rescale_neg_one {R : Type*} [CommRing R] (u : Rˣ)
    (P : ℤ[T;T⁻¹]) :
    eval₂ (Int.castRingHom R) (-u) P =
      eval₂ (Int.castRingHom R) u (LaurentPolynomial.rescale ℤ (-1 : ℤˣ) P) := by
  have halg : (laurentEval (R := ℤ) u).comp (LaurentPolynomial.rescale ℤ (-1 : ℤˣ)) =
      laurentEval (R := ℤ) (-u) :=
    laurentEval_unique (-u) _ (by simp)
  have happ := AlgHom.congr_fun halg.symm P
  have hcast : algebraMap ℤ R = Int.castRingHom R := Subsingleton.elim _ _
  rwa [AlgHom.comp_apply, laurentEval_eq_eval₂, laurentEval_eq_eval₂, hcast] at happ

/-- Evaluating `β.jonesPolynomial` at the negated unit `-u` over any commutative ring $R$
multiplies the evaluation at `u` by $(-1)^{c(\beta) - 1}$. -/
theorem eval₂_neg_jonesPolynomial {R : Type*} [CommRing R] (β : MarkovBraid) (u : Rˣ) :
    eval₂ (Int.castRingHom R) (-u) β.jonesPolynomial =
      (-1 : R) ^ (β.componentCount - 1) * eval₂ (Int.castRingHom R) u β.jonesPolynomial := by
  rw [eval₂_neg_eq_eval₂_rescale_neg_one, rescale_neg_one_jonesPolynomial, map_mul, map_pow,
    map_neg, map_one]

private theorem coeff_rescale_neg_one (P : ℤ[T;T⁻¹]) (d : ℤ) :
    (LaurentPolynomial.rescale ℤ (-1 : ℤˣ) P).coeff d =
      (if Even d then (1 : ℤ) else -1) * P.coeff d := by
  rw [LaurentPolynomial.coeff_rescale]
  congr 1
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' d
  · have hpow : ((-1 : ℤˣ) ^ (2 * k) : ℤˣ) = 1 := by
      rw [zpow_mul, show (-1 : ℤˣ) ^ (2 : ℤ) = 1 by decide, one_zpow]
    simp [hpow]
  · have hpow : ((-1 : ℤˣ) ^ (2 * k + 1) : ℤˣ) = -1 := by
      rw [zpow_add, zpow_mul, show (-1 : ℤˣ) ^ (2 : ℤ) = 1 by decide, one_zpow, one_mul, zpow_one]
    have hnot : ¬ Even (2 * k + 1 : ℤ) := Int.not_even_iff_odd.mpr ⟨k, rfl⟩
    simp [hpow, hnot]

/-- Exponent-parity vanishing law: every Laurent coefficient $[T^d] V(\beta)$ whose exponent parity
differs from that of $c(\beta) - 1$ vanishes. -/
theorem coeff_jonesPolynomial_eq_zero_of_not_even_iff {β : MarkovBraid} {d : ℤ}
    (hd : ¬ (Even d ↔ Even (β.componentCount - 1))) :
    β.jonesPolynomial.coeff d = 0 := by
  have h := congrArg (fun P : ℤ[T;T⁻¹] ↦ P.coeff d) (rescale_neg_one_jonesPolynomial β)
  have hrhs : ((-1 : ℤ[T;T⁻¹]) ^ (β.componentCount - 1) * β.jonesPolynomial).coeff d =
      (-1 : ℤ) ^ (β.componentCount - 1) * β.jonesPolynomial.coeff d := by
    have hcast : (-1 : ℤ[T;T⁻¹]) ^ (β.componentCount - 1) =
        C ((-1 : ℤ) ^ (β.componentCount - 1)) := by
      rw [map_pow, map_neg, map_one]
    rw [hcast, ← smul_eq_C_mul, AddMonoidAlgebra.coeff_smul, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul]
  rw [coeff_rescale_neg_one, hrhs] at h
  by_cases he : Even (β.componentCount - 1)
  · have hde : ¬ Even d := fun h' ↦ hd ⟨fun _ ↦ he, fun _ ↦ h'⟩
    simp only [hde, ↓reduceIte, he.neg_one_pow] at h
    omega
  · have hde : Even d := by
      by_contra h'
      exact hd ⟨fun hd' ↦ False.elim (h' hd'), fun hc' ↦ False.elim (he hc')⟩
    have hodd : Odd (β.componentCount - 1) := Nat.not_even_iff_odd.mp he
    simp only [hde, ↓reduceIte, hodd.neg_one_pow] at h
    omega

/-- When `β` has an odd number of closure components, its Jones polynomial is invariant under
$T \mapsto -T$. -/
theorem rescale_neg_one_jonesPolynomial_of_odd {β : MarkovBraid} (hβ : Odd β.componentCount) :
    LaurentPolynomial.rescale ℤ (-1 : ℤˣ) β.jonesPolynomial = β.jonesPolynomial := by
  obtain ⟨m, hm⟩ := hβ
  have heven : Even (β.componentCount - 1) := ⟨m, by omega⟩
  rw [rescale_neg_one_jonesPolynomial, heven.neg_one_pow, one_mul]

/-- When `β` has an odd number of closure components, every odd-exponent Laurent coefficient
$[T^{2k+1}] V(\beta)$ vanishes. -/
theorem coeff_jonesPolynomial_two_mul_add_one_of_odd {β : MarkovBraid}
    (hβ : Odd β.componentCount) (k : ℤ) :
    β.jonesPolynomial.coeff (2 * k + 1) = 0 := by
  obtain ⟨m, hm⟩ := hβ
  have heven : Even (β.componentCount - 1) := ⟨m, by omega⟩
  have hnot : ¬ Even (2 * k + 1 : ℤ) := Int.not_even_iff_odd.mpr ⟨k, rfl⟩
  exact coeff_jonesPolynomial_eq_zero_of_not_even_iff (by simp [heven, hnot])

/-- When `β` has an odd number of closure components, `β.jonesPolynomial` is obtained by
evaluating `halfExponentCompress β.jonesPolynomial` at $T \mapsto T^2$. -/
theorem eval₂_sq_halfExponentCompress_of_odd {β : MarkovBraid} (hβ : Odd β.componentCount) :
    eval₂ C (genericUnit ℤ ^ 2) (halfExponentCompress β.jonesPolynomial) = β.jonesPolynomial :=
  eval₂_sq_halfExponentCompress_of_coeff_two_mul_add_one_eq_zero
    (coeff_jonesPolynomial_two_mul_add_one_of_odd hβ)

/-- When `β` has an odd number of closure components, there exists a unique Laurent polynomial
$W \in \mathbb{Z}[T; T^{-1}]$ whose evaluation at $T \mapsto T^2$ equals `β.jonesPolynomial`. -/
theorem existsUnique_eval₂_sq_eq_jonesPolynomial_of_odd {β : MarkovBraid}
    (hβ : Odd β.componentCount) :
    ∃! W : ℤ[T;T⁻¹], eval₂ C (genericUnit ℤ ^ 2) W = β.jonesPolynomial :=
  ⟨halfExponentCompress β.jonesPolynomial, eval₂_sq_halfExponentCompress_of_odd hβ,
    fun W hW ↦ by rw [← hW, halfExponentCompress_eval₂_sq]⟩

/-- For any Markov braid presenting a knot ($c(\beta) = 1$), `β.jonesPolynomial` is invariant under
$T \mapsto -T$. -/
theorem IsKnot.rescale_neg_one_jonesPolynomial {β : MarkovBraid} (hβ : β.IsKnot) :
    LaurentPolynomial.rescale ℤ (-1 : ℤˣ) β.jonesPolynomial = β.jonesPolynomial :=
  rescale_neg_one_jonesPolynomial_of_odd ((isKnot_iff β).mp hβ ▸ odd_one)

/-- For any Markov braid presenting a knot, every odd-exponent coefficient $[T^{2k+1}] V(\beta)$
vanishes. -/
theorem IsKnot.coeff_jonesPolynomial_two_mul_add_one {β : MarkovBraid} (hβ : β.IsKnot) (k : ℤ) :
    β.jonesPolynomial.coeff (2 * k + 1) = 0 :=
  coeff_jonesPolynomial_two_mul_add_one_of_odd ((isKnot_iff β).mp hβ ▸ odd_one) k

/-- For any Markov braid presenting a knot, `β.jonesPolynomial` equals `halfExponentCompress
β.jonesPolynomial` evaluated at $T \mapsto T^2$. -/
theorem IsKnot.eval₂_sq_halfExponentCompress {β : MarkovBraid} (hβ : β.IsKnot) :
    eval₂ C (genericUnit ℤ ^ 2) (halfExponentCompress β.jonesPolynomial) = β.jonesPolynomial :=
  eval₂_sq_halfExponentCompress_of_odd ((isKnot_iff β).mp hβ ▸ odd_one)

/-- For any Markov braid presenting a knot, there exists a unique Laurent polynomial in $t = T^2$
representing `β.jonesPolynomial`. -/
theorem IsKnot.existsUnique_eval₂_sq_eq_jonesPolynomial {β : MarkovBraid} (hβ : β.IsKnot) :
    ∃! W : ℤ[T;T⁻¹], eval₂ C (genericUnit ℤ ^ 2) W = β.jonesPolynomial :=
  existsUnique_eval₂_sq_eq_jonesPolynomial_of_odd ((isKnot_iff β).mp hβ ▸ odd_one)

/-- When `β` has an even number of closure components, substituting $T \mapsto -T$ negates
`β.jonesPolynomial`. -/
theorem rescale_neg_one_jonesPolynomial_of_even {β : MarkovBraid} (hβ : Even β.componentCount) :
    LaurentPolynomial.rescale ℤ (-1 : ℤˣ) β.jonesPolynomial = -β.jonesPolynomial := by
  have hpos : 1 ≤ β.componentCount := componentCount_pos β
  obtain ⟨m, hm⟩ := hβ
  have hodd : Odd (β.componentCount - 1) := ⟨m - 1, by omega⟩
  rw [rescale_neg_one_jonesPolynomial, hodd.neg_one_pow, neg_one_mul]

/-- When `β` has an even number of closure components, every even-exponent Laurent coefficient
$[T^{2k}] V(\beta)$ vanishes. -/
theorem coeff_jonesPolynomial_two_mul_of_even {β : MarkovBraid} (hβ : Even β.componentCount)
    (k : ℤ) :
    β.jonesPolynomial.coeff (2 * k) = 0 := by
  have hpos : 1 ≤ β.componentCount := componentCount_pos β
  obtain ⟨m, hm⟩ := hβ
  have hnot : ¬ Even (β.componentCount - 1) := Nat.not_even_iff_odd.mpr ⟨m - 1, by omega⟩
  have heven : Even (2 * k : ℤ) := ⟨k, by ring⟩
  exact coeff_jonesPolynomial_eq_zero_of_not_even_iff (by simp [hnot, heven])

/-! ### Root-of-unity evaluations, nonvanishing, and component-count recovery -/

/-- Evaluating `β.jonesPolynomial` at $T = 1$ over any commutative ring $R$ yields
$(-2)^{c(\beta) - 1}$. -/
@[simp]
theorem eval₂_one_jonesPolynomial {R : Type*} [CommRing R] (β : MarkovBraid) :
    eval₂ (Int.castRingHom R) 1 β.jonesPolynomial = (-2 : R) ^ (β.componentCount - 1) := by
  refine congrFun (eq_of_skein (R := R) (M := R) 1 0 (-2)
    (F := fun γ ↦ eval₂ (Int.castRingHom R) 1 γ.jonesPolynomial)
    (G := fun γ ↦ (-2 : R) ^ (γ.componentCount - 1))
    (fun _ _ h ↦ by rw [h.jonesPolynomial_eq])
    (fun _ _ h ↦ by rw [h.componentCount_eq])
    (fun n c i ↦ ?_) (fun n c i ↦ ?_) (fun n b ↦ ?_) (fun n b ↦ ?_) (by simp)) β
  · have hs := congrArg (eval₂ (Int.castRingHom R) (1 : Rˣ)) (jonesPolynomial_skein 1 c i)
    simp only [one_mul, map_sub, map_mul, eval₂_T, one_zpow, Units.val_one, sub_self,
      zero_mul] at hs
    simpa only [Units.val_one, inv_one, one_smul, zero_smul] using hs
  · have hcc : componentCount ⟨n, (sigma (n := n + 1) i)⁻¹ * c⟩ =
        componentCount ⟨n, sigma (n := n + 1) i * c⟩ := by
      simpa only [one_mul] using componentCount_mul_sigma_inv_mul 1 c i
    simp [hcc]
  · rw [jonesPolynomial_strandIncl, map_mul, map_neg, map_add, eval₂_T, eval₂_T, one_zpow,
      one_zpow, Units.val_one, smul_eq_mul]
    ring
  · have hpos : 1 ≤ componentCount ⟨n, b⟩ := componentCount_pos ⟨n, b⟩
    rw [componentCount_strandIncl, show componentCount ⟨n, b⟩ + 1 - 1 =
      (componentCount ⟨n, b⟩ - 1) + 1 by omega, pow_succ', smul_eq_mul]

/-- Evaluating `β.jonesPolynomial` at $T = -1$ over any commutative ring $R$ yields
$2^{c(\beta) - 1}$. -/
@[simp]
theorem eval₂_neg_one_jonesPolynomial {R : Type*} [CommRing R] (β : MarkovBraid) :
    eval₂ (Int.castRingHom R) (-1) β.jonesPolynomial = (2 : R) ^ (β.componentCount - 1) := by
  rw [β.eval₂_neg_jonesPolynomial 1, β.eval₂_one_jonesPolynomial, ← mul_pow]
  congr 1
  ring

/-- Over $\mathbb{Z}$, the sum of all Laurent coefficients of `β.jonesPolynomial` equals
$(-2)^{c(\beta) - 1}$. -/
theorem sum_coeff_jonesPolynomial (β : MarkovBraid) :
    β.jonesPolynomial.coeff.sum (fun _ c ↦ c) = (-2 : ℤ) ^ (β.componentCount - 1) := by
  have heval := eval₂_one_jonesPolynomial (R := ℤ) β
  have hcast : Int.castRingHom ℤ = algebraMap ℤ ℤ := Subsingleton.elim _ _
  rw [hcast, eval₂_eq_smeval, smeval_eq_sum] at heval
  simpa only [one_zpow, Units.val_one, smul_eq_mul, mul_one] using heval

/-- For any Markov braid presenting a knot, `β.jonesPolynomial` evaluates to $1$ at $T = 1$. -/
theorem IsKnot.eval₂_one_jonesPolynomial {R : Type*} [CommRing R] {β : MarkovBraid}
    (hβ : β.IsKnot) :
    eval₂ (Int.castRingHom R) 1 β.jonesPolynomial = 1 := by
  rw [MarkovBraid.eval₂_one_jonesPolynomial, (isKnot_iff β).mp hβ, Nat.sub_self, pow_zero]

/-- For any Markov braid presenting a knot, `β.jonesPolynomial` evaluates to $1$ at $T = -1$. -/
theorem IsKnot.eval₂_neg_one_jonesPolynomial {R : Type*} [CommRing R] {β : MarkovBraid}
    (hβ : β.IsKnot) :
    eval₂ (Int.castRingHom R) (-1) β.jonesPolynomial = 1 := by
  rw [MarkovBraid.eval₂_neg_one_jonesPolynomial, (isKnot_iff β).mp hβ, Nat.sub_self, pow_zero]

/-- For any Markov braid presenting a knot, the Laurent coefficients of `β.jonesPolynomial` sum to
$1$. -/
theorem IsKnot.sum_coeff_jonesPolynomial {β : MarkovBraid} (hβ : β.IsKnot) :
    β.jonesPolynomial.coeff.sum (fun _ c ↦ c) = 1 := by
  rw [MarkovBraid.sum_coeff_jonesPolynomial, (isKnot_iff β).mp hβ, Nat.sub_self, pow_zero]

/-- The closed-braid Jones polynomial never vanishes. -/
@[simp]
theorem jonesPolynomial_ne_zero (β : MarkovBraid) : β.jonesPolynomial ≠ 0 := by
  intro h
  have heval := eval₂_neg_one_jonesPolynomial (R := ℤ) β
  rw [h, map_zero] at heval
  exact (ne_of_gt (by positivity : (0 : ℤ) < (2 : ℤ) ^ (β.componentCount - 1))) heval.symm

/-- Two Markov braids with the same Jones polynomial have the same closure component count. -/
theorem componentCount_eq_of_jonesPolynomial_eq {β γ : MarkovBraid}
    (h : β.jonesPolynomial = γ.jonesPolynomial) :
    β.componentCount = γ.componentCount := by
  have heval := congrArg (eval₂ (Int.castRingHom ℤ) (-1 : ℤˣ)) h
  rw [eval₂_neg_one_jonesPolynomial, eval₂_neg_one_jonesPolynomial] at heval
  have hnat : (2 : ℕ) ^ (β.componentCount - 1) = (2 : ℕ) ^ (γ.componentCount - 1) := by
    exact_mod_cast heval
  have hsub := Nat.pow_right_injective (by decide : 2 ≤ 2) hnat
  have hβ := componentCount_pos β
  have hγ := componentCount_pos γ
  omega

/-- A Markov braid presents a knot if and only if `β.jonesPolynomial` evaluates to $1$ at
$T = -1$ over $\mathbb{Z}$. -/
theorem isKnot_iff_eval₂_neg_one_jonesPolynomial (β : MarkovBraid) :
    β.IsKnot ↔ eval₂ (Int.castRingHom ℤ) (-1) β.jonesPolynomial = 1 := by
  refine ⟨fun h ↦ h.eval₂_neg_one_jonesPolynomial, fun h ↦ ?_⟩
  rw [eval₂_neg_one_jonesPolynomial] at h
  have hnat : (2 : ℕ) ^ (β.componentCount - 1) = (2 : ℕ) ^ 0 := by
    exact_mod_cast h
  have hsub := Nat.pow_right_injective (by decide : 2 ≤ 2) hnat
  have hpos := componentCount_pos β
  rw [isKnot_iff]
  omega

/-- A Markov braid presents a knot if and only if `β.jonesPolynomial` evaluates to $1$ at $T = 1$
over $\mathbb{Z}$. -/
theorem isKnot_iff_eval₂_one_jonesPolynomial (β : MarkovBraid) :
    β.IsKnot ↔ eval₂ (Int.castRingHom ℤ) 1 β.jonesPolynomial = 1 := by
  refine ⟨fun h ↦ h.eval₂_one_jonesPolynomial, fun h ↦ ?_⟩
  rw [eval₂_one_jonesPolynomial] at h
  have habs := congrArg Int.natAbs h
  rw [Int.natAbs_pow] at habs
  have hsub := Nat.pow_right_injective (by decide : 2 ≤ (-2 : ℤ).natAbs)
    (habs.trans (pow_zero _).symm)
  have hpos := componentCount_pos β
  rw [isKnot_iff]
  omega

/-- The Jones polynomial of `β` is fixed by $T \mapsto -T$ if and only if `β` has an odd number of
closure components. -/
theorem odd_componentCount_iff_rescale_neg_one (β : MarkovBraid) :
    Odd β.componentCount ↔
      LaurentPolynomial.rescale ℤ (-1 : ℤˣ) β.jonesPolynomial = β.jonesPolynomial := by
  refine ⟨rescale_neg_one_jonesPolynomial_of_odd, fun h ↦ ?_⟩
  by_contra hnot
  have heven : Even β.componentCount := Nat.not_odd_iff_even.mp hnot
  rw [rescale_neg_one_jonesPolynomial_of_even heven] at h
  apply jonesPolynomial_ne_zero β
  ext d
  have hd := congrArg (fun P : ℤ[T;T⁻¹] ↦ P.coeff d) h
  simp only [AddMonoidAlgebra.coeff_neg, FunLike.coe_neg, Pi.neg_apply,
    AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply] at hd ⊢
  omega

/-- The Jones polynomial of `β` is negated by $T \mapsto -T$ if and only if `β` has an even number
of closure components. -/
theorem even_componentCount_iff_rescale_neg_one (β : MarkovBraid) :
    Even β.componentCount ↔
      LaurentPolynomial.rescale ℤ (-1 : ℤˣ) β.jonesPolynomial = -β.jonesPolynomial := by
  refine ⟨rescale_neg_one_jonesPolynomial_of_even, fun h ↦ ?_⟩
  by_contra hnot
  have hodd : Odd β.componentCount := Nat.not_even_iff_odd.mp hnot
  rw [rescale_neg_one_jonesPolynomial_of_odd hodd] at h
  apply jonesPolynomial_ne_zero β
  ext d
  have hd := congrArg (fun P : ℤ[T;T⁻¹] ↦ P.coeff d) h
  simp only [AddMonoidAlgebra.coeff_neg, FunLike.coe_neg, Pi.neg_apply,
    AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply] at hd ⊢
  omega

/-- A Markov braid `β` has an odd number of closure components if and only if `β.jonesPolynomial`
lies in the image of $T \mapsto T^2$ on $\mathbb{Z}[T; T^{-1}]$. -/
theorem odd_componentCount_iff_exists_eval₂_sq (β : MarkovBraid) :
    Odd β.componentCount ↔
      ∃ W : ℤ[T;T⁻¹], eval₂ C (genericUnit ℤ ^ 2) W = β.jonesPolynomial := by
  refine ⟨fun h ↦ ⟨halfExponentCompress β.jonesPolynomial, eval₂_sq_halfExponentCompress_of_odd h⟩,
    fun ⟨W, hW⟩ ↦ ?_⟩
  by_contra hnot
  have heven : Even β.componentCount := Nat.not_odd_iff_even.mp hnot
  apply jonesPolynomial_ne_zero β
  ext d
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' d
  · simp [coeff_jonesPolynomial_two_mul_of_even heven k]
  · simp [← hW]

/-- Determinant evaluation ($t = -1$, $T^2 = -1$): over any commutative ring $R$ and unit
$u \in R^\times$ satisfying $u^2 = -1$, evaluating `β.jonesPolynomial` at $T = u$ agrees with
evaluating `β.conwayPolynomial` at $X = u^{-1} - u$. -/
theorem eval₂_jonesPolynomial_eq_eval₂_conwayPolynomial {R : Type*} [CommRing R]
    (β : MarkovBraid) {u : Rˣ} (hu : (u : R) ^ 2 = -1) :
    eval₂ (Int.castRingHom R) u β.jonesPolynomial =
      Polynomial.eval₂ (Int.castRingHom R) (((u⁻¹ : Rˣ) : R) - u) β.conwayPolynomial := by
  have hmul : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := u.mul_inv
  have hu_inv : ((u⁻¹ : Rˣ) : R) = -(u : R) := by
    linear_combination ((u⁻¹ : Rˣ) : R) * hu - (u : R) * hmul
  have hu_pos_two : ((u ^ (2 : ℤ) : Rˣ) : R) = -1 := by
    rw [zpow_two, Units.val_mul, ← sq, hu]
  have hu_neg_two : ((u ^ (-2 : ℤ) : Rˣ) : R) = -1 := by
    rw [show (-2 : ℤ) = -(2 : ℤ) by rfl, zpow_neg, zpow_two, mul_inv_rev, Units.val_mul, hu_inv,
      neg_mul_neg, ← sq, hu]
  refine congrFun (eq_of_skein (R := R) (M := R) 1 (((u⁻¹ : Rˣ) : R) - u) 0
    (F := fun γ ↦ eval₂ (Int.castRingHom R) u γ.jonesPolynomial)
    (G := fun γ ↦ Polynomial.eval₂ (Int.castRingHom R) (((u⁻¹ : Rˣ) : R) - u) γ.conwayPolynomial)
    (fun _ _ h ↦ by rw [h.jonesPolynomial_eq])
    (fun _ _ h ↦ by rw [h.conwayPolynomial_eq])
    (fun n c i ↦ ?_) (fun n c i ↦ ?_) (fun n b ↦ ?_) (fun n b ↦ by simp) (by simp)) β
  · have hs := congrArg (eval₂ (Int.castRingHom R) u) (jonesPolynomial_skein 1 c i)
    simp only [one_mul, map_sub, map_mul, eval₂_T, hu_neg_two, hu_pos_two, zpow_one,
      zpow_neg_one] at hs
    simp only [Units.val_one, inv_one, smul_eq_mul]
    linear_combination -hs
  · have hs := congrArg (Polynomial.eval₂ (Int.castRingHom R) (((u⁻¹ : Rˣ) : R) - u))
      (conwayPolynomial_skein 1 c i)
    simp only [one_mul, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X] at hs
    simpa using hs
  · rw [jonesPolynomial_strandIncl, map_mul, map_neg, map_add, eval₂_T, eval₂_T, zpow_one,
      zpow_neg_one, hu_inv, add_neg_cancel, neg_zero, zero_mul, zero_smul]

/-- Over any commutative ring $R$ and unit $u \in R^\times$ satisfying $u^2 = -1$, evaluating
`β.jonesPolynomial` at $T = u$ recovers the normalized Burau Alexander invariant
`β.normalizedBurauAlexander u`. -/
theorem eval₂_jonesPolynomial_eq_normalizedBurauAlexander {R : Type*} [CommRing R]
    (β : MarkovBraid) {u : Rˣ} (hu : (u : R) ^ 2 = -1) :
    eval₂ (Int.castRingHom R) u β.jonesPolynomial = β.normalizedBurauAlexander u := by
  rw [β.eval₂_jonesPolynomial_eq_eval₂_conwayPolynomial hu,
    β.normalizedBurauAlexander_eq_eval₂_conwayPolynomial u]

/-- Primitive cube-root evaluation: over any commutative ring $R$ and unit $u \in R^\times$
satisfying $u^2 + u + 1 = 0$, `β.jonesPolynomial` evaluates at $T = u$ to $1$. -/
theorem eval₂_jonesPolynomial_of_sq_add_add_one_eq_zero {R : Type*} [CommRing R]
    (β : MarkovBraid) {u : Rˣ} (hu : (u : R) ^ 2 + u + 1 = 0) :
    eval₂ (Int.castRingHom R) u β.jonesPolynomial = 1 := by
  have hmul : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := u.mul_inv
  have hu_inv : ((u⁻¹ : Rˣ) : R) = (u : R) ^ 2 := by
    linear_combination -((u⁻¹ : Rˣ) : R) * ((u : R) - 1) * hu + (u : R) ^ 2 * hmul
  let x : Rˣ := u ^ (-2 : ℤ)
  have hxinv_eq : x⁻¹ = u ^ (2 : ℤ) := by
    simp [x]
  have hx : (x : R) = (u : R) := by
    change ((u ^ (-2 : ℤ) : Rˣ) : R) = (u : R)
    rw [show (-2 : ℤ) = -(2 : ℤ) by rfl, zpow_neg, zpow_two, mul_inv_rev, Units.val_mul, hu_inv]
    linear_combination ((u : R) - 1) * (u : R) * hu
  have hxinv : ((x⁻¹ : Rˣ) : R) = ((u⁻¹ : Rˣ) : R) := by
    rw [hxinv_eq, zpow_two, Units.val_mul, ← sq, hu_inv]
  refine congrFun (eq_of_skein (R := R) (M := R) x ((u : R) - ((u⁻¹ : Rˣ) : R)) 1
    (F := fun γ ↦ eval₂ (Int.castRingHom R) u γ.jonesPolynomial)
    (G := fun _ ↦ (1 : R))
    (fun _ _ h ↦ by rw [h.jonesPolynomial_eq])
    (fun _ _ _ ↦ rfl)
    (fun n c i ↦ ?_) (fun _ _ _ ↦ ?_) (fun n b ↦ ?_) (fun _ _ ↦ by simp) (by simp)) β
  · have hs := congrArg (eval₂ (Int.castRingHom R) u) (jonesPolynomial_skein 1 c i)
    simp only [one_mul, map_sub, map_mul, eval₂_T, zpow_one, zpow_neg_one] at hs
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, hxinv_eq]
    exact hs
  · rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_one, mul_one, hx, hxinv]
  · rw [jonesPolynomial_strandIncl, map_mul, map_neg, map_add, eval₂_T, eval₂_T, zpow_one,
      zpow_neg_one, one_smul]
    have hloop : -((u : R) + ((u⁻¹ : Rˣ) : R)) = 1 := by
      rw [hu_inv]
      linear_combination -hu
    rw [hloop, one_mul]

/-- Primitive sixth-root evaluation: over any commutative ring $R$ and unit $u \in R^\times$
satisfying $u^2 - u + 1 = 0$, `β.jonesPolynomial` evaluates at $T = u$ to $(-1)^{c(\beta) - 1}$. -/
theorem eval₂_jonesPolynomial_of_sq_sub_add_one_eq_zero {R : Type*} [CommRing R]
    (β : MarkovBraid) {u : Rˣ} (hu : (u : R) ^ 2 - u + 1 = 0) :
    eval₂ (Int.castRingHom R) u β.jonesPolynomial = (-1 : R) ^ (β.componentCount - 1) := by
  have hv : ((-u : Rˣ) : R) ^ 2 + (-u : Rˣ) + 1 = 0 := by
    rw [Units.val_neg]
    linear_combination hu
  rw [← neg_neg u, β.eval₂_neg_jonesPolynomial (-u),
    β.eval₂_jonesPolynomial_of_sq_add_add_one_eq_zero hv, mul_one]

/-- For any Markov braid presenting a knot and any unit $u \in R^\times$ satisfying
$u^2 - u + 1 = 0$, `β.jonesPolynomial` evaluates at $T = u$ to $1$. -/
theorem IsKnot.eval₂_jonesPolynomial_of_sq_sub_add_one_eq_zero {R : Type*} [CommRing R]
    {β : MarkovBraid} (hβ : β.IsKnot) {u : Rˣ} (hu : (u : R) ^ 2 - u + 1 = 0) :
    eval₂ (Int.castRingHom R) u β.jonesPolynomial = 1 := by
  rw [β.eval₂_jonesPolynomial_of_sq_sub_add_one_eq_zero hu, (isKnot_iff β).mp hβ, Nat.sub_self,
    pow_zero]

/-! ### Classical closed-braid specializations -/

/-- The right-handed trefoil braid `(1, σ₀³)` presents a knot. -/
theorem isKnot_sigma_pow_three : (⟨1, sigma 0 ^ 3⟩ : MarkovBraid).IsKnot := by
  rw [isKnot_iff_eval₂_neg_one_jonesPolynomial, jonesPolynomial_sigma_pow_three]
  simp

/-- Compressing the exponents of the right-handed trefoil Jones polynomial into $t = T^2$ yields
$t + t^3 - t^4$. -/
theorem halfExponentCompress_jonesPolynomial_sigma_pow_three :
    halfExponentCompress (jonesPolynomial ⟨1, sigma 0 ^ 3⟩) = T 1 + T 3 - T 4 := by
  rw [jonesPolynomial_sigma_pow_three, halfExponentCompress_sub, halfExponentCompress_add]
  have h2 : (2 : ℤ) = 2 * 1 := rfl
  have h6 : (6 : ℤ) = 2 * 3 := rfl
  have h8 : (8 : ℤ) = 2 * 4 := rfl
  rw [h2, h6, h8, halfExponentCompress_T_two_mul, halfExponentCompress_T_two_mul,
    halfExponentCompress_T_two_mul]

end MarkovBraid

end TauCeti
