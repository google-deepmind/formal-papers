module

public import TauCeti.RingTheory.PowerSeries.ChernCharacter

import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# Chern Polynomials, Pontryagin Classes, Chern Character, and Girard–Newton Identities

This module develops the symmetric-polynomial calculus of formal Chern and Pontryagin splitting
roots, power-sum and rational Chern characters, dual bundle sign involutions and weight-$n$ Chern
monomials, and the Girard–Newton and sphere factorial identities.

## Main declarations

- `totalChernPoly`, `chernClass`, `firstChernClass`, `topChernClass`, `HasTrivialFirstChern`:
  total Chern polynomial, Chern classes, trace and top classes, and trivial-first-Chern predicate.
- `tensorRoots`, `chernCharPow`, `chernChar`, `chernChar_tensorRoots`: pairwise-sum tensor roots,
  power-sum and rational Chern character components, and Cauchy multiplicativity.
- `totalPontryaginPoly`, `pontryaginClass`, `pontryaginClass_eq_chernClass_sq`,
  `chernClass_sumElim_neg_even`, `chernClass_sumElim_neg_odd`: total Pontryagin polynomial,
  Pontryagin classes, squared-root Chern reduction, and complexified paired-root identities.
- `signedChernVal`, `dualChernSeq`, `chernMonomial`, `topChernPartition`, `unitChernPartition`,
  `weightNormPartition`: dual bundle Chern signs, Chern monomials, and weight-$n$ partitions.
- `sum_chernClass_mul_chernCharPow_eq`, `chernClass_eq_factorial_mul_chernChar_of_vanishing`,
  `pontryaginClass_sumElim_of_vanishing`,
  `pontryaginClass_eq_factorial_mul_chernChar_of_vanishing`: Girard–Newton recurrence and sphere
  factorial formulas.

## References

* Samir Canning, Dragos Oprea, Rahul Pandharipande, *Tautological and non-tautological cycles on
  the moduli space of abelian varieties*, arXiv:2408.08718 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace AlgebraicTopology

open Polynomial

section TensorRoots

variable {ι κ R : Type*} [Add R]

/-- Pairwise-sum tensor product root family $(x \otimes y)_{(i, j)} = x_i + y_j$. -/
def tensorRoots (x : ι → R) (y : κ → R) : ι × κ → R := fun p ↦ x p.1 + y p.2

/-- Definitional expansion of `tensorRoots`. -/
lemma tensorRoots_def (x : ι → R) (y : κ → R) : tensorRoots x y = fun p ↦ x p.1 + y p.2 := rfl

/-- Evaluation of `tensorRoots x y` at a pair $(i, j) \in \iota \times \kappa$. -/
@[simp, grind =] lemma tensorRoots_apply (x : ι → R) (y : κ → R) (p : ι × κ) :
    tensorRoots x y p = x p.1 + y p.2 := rfl

end TensorRoots

section SemiringDefs

variable {ι κ R S : Type*} [Fintype ι] [Fintype κ] [CommSemiring R] [CommSemiring S]

/-- The total Chern polynomial $c_t(x) = \prod_{i \in \iota} (1 + x_i t) \in R[t]$. -/
noncomputable def totalChernPoly (x : ι → R) : Polynomial R := ∏ i : ι, (1 + C (x i) * X)

/-- Definitional expansion of `totalChernPoly`. -/
lemma totalChernPoly_def (x : ι → R) : totalChernPoly x = ∏ i : ι, (1 + C (x i) * X) := rfl

/-- The $k$-th Chern class $c_k(x) = \mathrm{coeff}(c_t(x), k) \in R$. -/
noncomputable def chernClass (x : ι → R) (k : ℕ) : R := (totalChernPoly x).coeff k

/-- Definitional expansion of `chernClass`. -/
lemma chernClass_def (x : ι → R) (k : ℕ) : chernClass x k = (totalChernPoly x).coeff k := rfl

/-- The first Chern class (trace of formal Chern roots) $\sum_{i \in \iota} x_i \in R$. -/
def firstChernClass (x : ι → R) : R := ∑ i : ι, x i

/-- Definitional expansion of `firstChernClass`. -/
lemma firstChernClass_def (x : ι → R) : firstChernClass x = ∑ i : ι, x i := rfl

/-- The top Chern class $\prod_{i \in \iota} x_i \in R$. -/
def topChernClass (x : ι → R) : R := ∏ i : ι, x i

/-- Definitional expansion of `topChernClass`. -/
lemma topChernClass_def (x : ι → R) : topChernClass x = ∏ i : ι, x i := rfl

/-- Typeclass predicate asserting that $x : \iota \to R$ has vanishing first Chern class. -/
class HasTrivialFirstChern (x : ι → R) : Prop where
  /-- Vanishing of the first Chern class `firstChernClass x = 0`. -/
  firstChernClass_eq_zero : firstChernClass x = 0

/-- Characterization of `HasTrivialFirstChern x` as `firstChernClass x = 0`. -/
@[simp, grind =] lemma hasTrivialFirstChern_iff (x : ι → R) :
    HasTrivialFirstChern x ↔ firstChernClass x = 0 :=
  ⟨fun h ↦ h.firstChernClass_eq_zero, fun h ↦ ⟨h⟩⟩

/-- The $k$-th power-sum Chern character component $\sum_{i \in \iota} x_i^k \in R$. -/
def chernCharPow (x : ι → R) (k : ℕ) : R := ∑ i : ι, x i ^ k

/-- Definitional expansion of `chernCharPow`. -/
lemma chernCharPow_def (x : ι → R) (k : ℕ) : chernCharPow x k = ∑ i : ι, x i ^ k := rfl

/-- Degree-$0$ power-sum Chern character equals the rank $|\iota|$. -/
@[simp, grind =] theorem chernCharPow_zero (x : ι → R) :
    chernCharPow x 0 = (Fintype.card ι : R) := by simp [chernCharPow_def]

/-- Degree-$1$ power-sum Chern character equals the first Chern class. -/
@[simp, grind =] theorem chernCharPow_one (x : ι → R) :
    chernCharPow x 1 = firstChernClass x := by simp [chernCharPow_def, firstChernClass_def]

/-- The total Pontryagin polynomial $p_t(x) = \prod_{i \in \iota} (1 + x_i^2 t^2) \in R[t]$. -/
noncomputable def totalPontryaginPoly (x : ι → R) : Polynomial R :=
  ∏ i : ι, (1 + C (x i ^ 2) * X ^ 2)

/-- Definitional expansion of `totalPontryaginPoly`. -/
lemma totalPontryaginPoly_def (x : ι → R) :
    totalPontryaginPoly x = ∏ i : ι, (1 + C (x i ^ 2) * X ^ 2) := rfl

/-- The $k$-th Pontryagin class $p_k(x) = \mathrm{coeff}(p_t(x), 2k) \in R$. -/
noncomputable def pontryaginClass (x : ι → R) (k : ℕ) : R := (totalPontryaginPoly x).coeff (2 * k)

/-- Definitional expansion of `pontryaginClass`. -/
lemma pontryaginClass_def (x : ι → R) (k : ℕ) :
    pontryaginClass x k = (totalPontryaginPoly x).coeff (2 * k) := rfl

/-- Reciprocal Vieta subset-product formula $c_k(x) = \sum_{|T|=k} \prod_{i \in T} x_i$. -/
theorem chernClass_eq_sum_powersetCard (x : ι → R) (k : ℕ) :
    chernClass x k = ∑ t ∈ Finset.univ.powersetCard k, ∏ i ∈ t, x i := by
  classical
  rw [chernClass_def, totalChernPoly_def, Finset.prod_one_add, finsetSum_coeff,
    Finset.powersetCard_eq_filter]
  simp only [Finset.prod_mul_distrib, ← map_prod C, Finset.prod_const, coeff_C_mul_X_pow]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  exact Finset.sum_congr (by ext t; simp [eq_comm]) fun _ _ ↦ rfl

/-- Degree-$0$ normalization $c_0(x) = 1$. -/
@[simp, grind =] theorem chernClass_zero (x : ι → R) : chernClass x 0 = 1 := by
  simp [chernClass_eq_sum_powersetCard]

/-- Degree-$1$ trace formula $c_1(x) = \mathrm{firstChernClass}(x)$. -/
@[simp, grind =] theorem chernClass_one (x : ι → R) : chernClass x 1 = firstChernClass x := by
  simp [chernClass_eq_sum_powersetCard, Finset.powersetCard_one, firstChernClass_def]

/-- Explicit summation form $c_1(x) = \sum_{i \in \iota} x_i$. -/
theorem chernClass_one_eq_sum (x : ι → R) : chernClass x 1 = ∑ i : ι, x i := chernClass_one x

/-- Top-degree determinant formula $c_{|\iota|}(x) = \mathrm{topChernClass}(x)$. -/
@[simp, grind =] theorem chernClass_card (x : ι → R) :
    chernClass x (Fintype.card ι) = topChernClass x := by
  rw [chernClass_eq_sum_powersetCard, ← Finset.card_univ, Finset.powersetCard_self,
    Finset.sum_singleton, topChernClass_def]

/-- Vanishing of Chern classes above rank: $c_k(x) = 0$ whenever $|\iota| < k$. -/
theorem chernClass_eq_zero_of_card_lt (x : ι → R) {k : ℕ} (hk : Fintype.card ι < k) :
    chernClass x k = 0 := by
  rw [chernClass_eq_sum_powersetCard,
    Finset.powersetCard_eq_empty.mpr (by simpa using hk), Finset.sum_empty]

/-- Over a one-element index type $\iota$, $c_t(x) = 1 + x_{\mathrm{default}} t$. -/
theorem totalChernPoly_of_unique [Unique ι] (x : ι → R) :
    totalChernPoly x = 1 + C (x default) * X := by rw [totalChernPoly_def, Fintype.prod_unique]

/-- Over $\mathrm{Fin}\,1$, $c_t(x) = 1 + x_0 t$. -/
theorem totalChernPoly_fin_one (x : Fin 1 → R) : totalChernPoly x = 1 + C (x 0) * X :=
  totalChernPoly_of_unique x

/-- On the identically zero root family $0 : \iota \to R$, $c_t(0) = 1$. -/
@[simp, grind =] theorem totalChernPoly_zero : totalChernPoly (0 : ι → R) = 1 := by
  simp [totalChernPoly_def]

/-- Every positive-degree Chern class of the zero root family vanishes. -/
theorem chernClass_zero_roots_of_pos {k : ℕ} (hk : 0 < k) : chernClass (0 : ι → R) k = 0 := by
  simp [chernClass_def, coeff_one, hk.ne']

/-- The first Chern class of the identically zero root family vanishes. -/
@[simp, grind =] theorem firstChernClass_zero : firstChernClass (0 : ι → R) = 0 := by
  simp [firstChernClass_def]

/-- The zero root family has trivial first Chern class. -/
instance instHasTrivialFirstChernZero : HasTrivialFirstChern (0 : ι → R) := ⟨firstChernClass_zero⟩

/-- On the identically zero root family $0 : \iota \to R$, $p_t(0) = 1$. -/
@[simp, grind =] theorem totalPontryaginPoly_zero : totalPontryaginPoly (0 : ι → R) = 1 := by
  simp [totalPontryaginPoly_def]

/-- Every positive-degree Pontryagin class of the zero root family vanishes. -/
theorem pontryaginClass_zero_roots_of_pos {k : ℕ} (hk : 0 < k) :
    pontryaginClass (0 : ι → R) k = 0 := by
  simp [pontryaginClass_def, coeff_one, show 2 * k ≠ 0 by omega]

/-- Whitney product formula for total Chern polynomials: $c_t(x \oplus y) = c_t(x) \, c_t(y)$. -/
@[simp, grind =] theorem totalChernPoly_sumElim (x : ι → R) (y : κ → R) :
    totalChernPoly (Sum.elim x y) = totalChernPoly x * totalChernPoly y := by
  simp [totalChernPoly_def, Fintype.prod_sum_type]

/-- Whitney sum Cauchy convolution formula $c_k(x \oplus y) = \sum_{a + b = k} c_a(x) \, c_b(y)$. -/
theorem chernClass_sumElim (x : ι → R) (y : κ → R) (k : ℕ) : chernClass (Sum.elim x y) k =
      ∑ p ∈ Finset.antidiagonal k, chernClass x p.1 * chernClass y p.2 := by
  rw [chernClass_def, totalChernPoly_sumElim, coeff_mul]; rfl

/-- Additivity of the first Chern class under disjoint sums:
$c_1(x \oplus y) = c_1(x) + c_1(y)$. -/
@[simp, grind =] theorem firstChernClass_sumElim (x : ι → R) (y : κ → R) :
    firstChernClass (Sum.elim x y) = firstChernClass x + firstChernClass y := by
  simp [firstChernClass_def, Fintype.sum_sum_type]

/-- Multiplicativity of the top Chern class under disjoint sums:
$c_{\mathrm{top}}(x \oplus y) = c_{\mathrm{top}}(x) \, c_{\mathrm{top}}(y)$. -/
@[simp, grind =] theorem topChernClass_sumElim (x : ι → R) (y : κ → R) :
    topChernClass (Sum.elim x y) = topChernClass x * topChernClass y := by
  simp [topChernClass_def, Fintype.prod_sum_type]

/-- Additivity of `chernCharPow` under disjoint sums of root families. -/
@[simp, grind =] theorem chernCharPow_sumElim (x : ι → R) (y : κ → R) (k : ℕ) :
    chernCharPow (Sum.elim x y) k = chernCharPow x k + chernCharPow y k := by
  simp [chernCharPow_def, Fintype.sum_sum_type]

/-- Whitney product formula for total Pontryagin polynomials: $p_t(x \oplus y) = p_t(x) p_t(y)$. -/
@[simp, grind =] theorem totalPontryaginPoly_sumElim (x : ι → R) (y : κ → R) :
    totalPontryaginPoly (Sum.elim x y) = totalPontryaginPoly x * totalPontryaginPoly y := by
  simp [totalPontryaginPoly_def, Fintype.prod_sum_type]

/-- Right stabilization invariance of `totalChernPoly` under adjoining zero roots. -/
theorem totalChernPoly_sumElim_zero_right (x : ι → R) :
    totalChernPoly (Sum.elim x (0 : κ → R)) = totalChernPoly x := by
  rw [totalChernPoly_sumElim, totalChernPoly_zero, mul_one]

/-- Left stabilization invariance of `totalChernPoly` under adjoining zero roots. -/
theorem totalChernPoly_sumElim_zero_left (x : ι → R) :
    totalChernPoly (Sum.elim (0 : κ → R) x) = totalChernPoly x := by
  rw [totalChernPoly_sumElim, totalChernPoly_zero, one_mul]

/-- Right stabilization invariance of `chernClass` under adjoining zero roots. -/
@[simp, grind =] theorem chernClass_sumElim_zero_right (x : ι → R) (k : ℕ) :
    chernClass (Sum.elim x (0 : κ → R)) k = chernClass x k := by
  rw [chernClass_def, totalChernPoly_sumElim_zero_right, ← chernClass_def]

/-- Left stabilization invariance of `chernClass` under adjoining zero roots. -/
@[simp, grind =] theorem chernClass_sumElim_zero_left (x : ι → R) (k : ℕ) :
    chernClass (Sum.elim (0 : κ → R) x) k = chernClass x k := by
  rw [chernClass_def, totalChernPoly_sumElim_zero_left, ← chernClass_def]

/-- Right stabilization invariance of `totalPontryaginPoly` under adjoining zero roots. -/
theorem totalPontryaginPoly_sumElim_zero_right (x : ι → R) :
    totalPontryaginPoly (Sum.elim x (0 : κ → R)) = totalPontryaginPoly x := by
  rw [totalPontryaginPoly_sumElim, totalPontryaginPoly_zero, mul_one]

/-- Left stabilization invariance of `totalPontryaginPoly` under adjoining zero roots. -/
theorem totalPontryaginPoly_sumElim_zero_left (x : ι → R) :
    totalPontryaginPoly (Sum.elim (0 : κ → R) x) = totalPontryaginPoly x := by
  rw [totalPontryaginPoly_sumElim, totalPontryaginPoly_zero, one_mul]

/-- Right stabilization invariance of `pontryaginClass` under adjoining zero roots. -/
@[simp, grind =] theorem pontryaginClass_sumElim_zero_right (x : ι → R) (k : ℕ) :
    pontryaginClass (Sum.elim x (0 : κ → R)) k = pontryaginClass x k := by
  rw [pontryaginClass_def, totalPontryaginPoly_sumElim_zero_right, ← pontryaginClass_def]

/-- Left stabilization invariance of `pontryaginClass` under adjoining zero roots. -/
@[simp, grind =] theorem pontryaginClass_sumElim_zero_left (x : ι → R) (k : ℕ) :
    pontryaginClass (Sum.elim (0 : κ → R) x) k = pontryaginClass x k := by
  rw [pontryaginClass_def, totalPontryaginPoly_sumElim_zero_left, ← pontryaginClass_def]

/-- Bijection invariance of `totalChernPoly`. -/
@[simp, grind =] theorem totalChernPoly_comp_equiv (e : ι ≃ κ) (x : κ → R) :
    totalChernPoly (x ∘ e) = totalChernPoly x :=
  Fintype.prod_equiv e (fun i ↦ 1 + C (x (e i)) * X) (fun j ↦ 1 + C (x j) * X) fun _ ↦ rfl

/-- Bijection invariance of `chernClass`. -/
@[simp, grind =] theorem chernClass_comp_equiv (e : ι ≃ κ) (x : κ → R) (k : ℕ) :
    chernClass (x ∘ e) k = chernClass x k := by
  rw [chernClass_def, totalChernPoly_comp_equiv, ← chernClass_def]

/-- Bijection invariance of `firstChernClass`. -/
@[simp, grind =] theorem firstChernClass_comp_equiv (e : ι ≃ κ) (x : κ → R) :
    firstChernClass (x ∘ e) = firstChernClass x :=
  Fintype.sum_equiv e (fun i ↦ x (e i)) x fun _ ↦ rfl

/-- Bijection invariance of `topChernClass`. -/
@[simp, grind =] theorem topChernClass_comp_equiv (e : ι ≃ κ) (x : κ → R) :
    topChernClass (x ∘ e) = topChernClass x :=
  Fintype.prod_equiv e (fun i ↦ x (e i)) x fun _ ↦ rfl

/-- Bijection invariance of `chernCharPow`. -/
@[simp, grind =] theorem chernCharPow_comp_equiv (e : ι ≃ κ) (x : κ → R) (k : ℕ) :
    chernCharPow (x ∘ e) k = chernCharPow x k :=
  Fintype.sum_equiv e (fun i ↦ x (e i) ^ k) (fun j ↦ x j ^ k) fun _ ↦ rfl

/-- Bijection invariance of `totalPontryaginPoly`. -/
@[simp, grind =] theorem totalPontryaginPoly_comp_equiv (e : ι ≃ κ) (x : κ → R) :
    totalPontryaginPoly (x ∘ e) = totalPontryaginPoly x :=
  Fintype.prod_equiv e (fun i ↦ 1 + C (x (e i) ^ 2) * X ^ 2)
    (fun j ↦ 1 + C (x j ^ 2) * X ^ 2) fun _ ↦ rfl

/-- Bijection invariance of `pontryaginClass`. -/
@[simp, grind =] theorem pontryaginClass_comp_equiv (e : ι ≃ κ) (x : κ → R) (k : ℕ) :
    pontryaginClass (x ∘ e) k = pontryaginClass x k := by
  rw [pontryaginClass_def, totalPontryaginPoly_comp_equiv, ← pontryaginClass_def]

/-- Ring-homomorphism functoriality of `totalChernPoly`. -/
theorem map_totalChernPoly (f : R →+* S) (x : ι → R) :
    (totalChernPoly x).map f = totalChernPoly (f ∘ x) := by
  simp [totalChernPoly_def, Polynomial.map_prod]

/-- Ring-homomorphism functoriality of `chernClass`. -/
theorem map_chernClass (f : R →+* S) (x : ι → R) (k : ℕ) :
    f (chernClass x k) = chernClass (f ∘ x) k := by
  rw [chernClass_def, chernClass_def, ← coeff_map, map_totalChernPoly]

/-- Ring-homomorphism functoriality of `firstChernClass`. -/
theorem map_firstChernClass (f : R →+* S) (x : ι → R) :
    f (firstChernClass x) = firstChernClass (f ∘ x) := by simp [firstChernClass_def]

/-- Ring-homomorphism functoriality of `topChernClass`. -/
theorem map_topChernClass (f : R →+* S) (x : ι → R) :
    f (topChernClass x) = topChernClass (f ∘ x) := by simp [topChernClass_def]

/-- Ring-homomorphism functoriality of `chernCharPow`. -/
theorem map_chernCharPow (f : R →+* S) (x : ι → R) (k : ℕ) :
    f (chernCharPow x k) = chernCharPow (f ∘ x) k := by simp [chernCharPow_def]

/-- Ring-homomorphism functoriality of `totalPontryaginPoly`. -/
theorem map_totalPontryaginPoly (f : R →+* S) (x : ι → R) :
    (totalPontryaginPoly x).map f = totalPontryaginPoly (f ∘ x) := by
  simp [totalPontryaginPoly_def, Polynomial.map_prod]

/-- Ring-homomorphism functoriality of `pontryaginClass`. -/
theorem map_pontryaginClass (f : R →+* S) (x : ι → R) (k : ℕ) :
    f (pontryaginClass x k) = pontryaginClass (f ∘ x) k := by
  rw [pontryaginClass_def, pontryaginClass_def, ← coeff_map, map_totalPontryaginPoly]

/-- Vieta–Chern theorem: `chernClass x k` equals `MvPolynomial.aeval x` of `MvPolynomial.esymm`. -/
theorem chernClass_eq_aeval_esymm {R₀ : Type*} [CommSemiring R₀] [Algebra R₀ R] (x : ι → R)
    (k : ℕ) : chernClass x k = MvPolynomial.aeval x (MvPolynomial.esymm ι R₀ k) := by
  rw [chernClass_eq_sum_powersetCard, MvPolynomial.esymm, map_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by simp [map_prod]

/-- Direct evaluation form of the Vieta–Chern theorem over $R$. -/
theorem chernClass_eq_eval_esymm (x : ι → R) (k : ℕ) :
    chernClass x k = MvPolynomial.eval x (MvPolynomial.esymm ι R k) :=
  chernClass_eq_aeval_esymm x k

/-- On the universal variables `MvPolynomial.X`, `chernClass` recovers `MvPolynomial.esymm`. -/
@[simp, grind =] theorem chernClass_X_eq_esymm (k : ℕ) :
    chernClass (MvPolynomial.X : ι → MvPolynomial ι R) k = MvPolynomial.esymm ι R k := by
  rw [chernClass_eq_aeval_esymm (R₀ := R), MvPolynomial.aeval_X_left, AlgHom.id_apply]

/-- Vieta power-sum bridge identifying `chernCharPow` with `MvPolynomial.psum`. -/
theorem chernCharPow_eq_aeval_psum {R₀ : Type*} [CommSemiring R₀] [Algebra R₀ R] (x : ι → R)
    (k : ℕ) : chernCharPow x k = MvPolynomial.aeval x (MvPolynomial.psum ι R₀ k) := by
  rw [chernCharPow_def, MvPolynomial.psum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Direct evaluation form of the power-sum symmetric polynomial bridge over $R$. -/
theorem chernCharPow_eq_eval_psum (x : ι → R) (k : ℕ) :
    chernCharPow x k = MvPolynomial.eval x (MvPolynomial.psum ι R k) :=
  chernCharPow_eq_aeval_psum x k

/-- On the universal variables `MvPolynomial.X`, `chernCharPow` recovers `MvPolynomial.psum`. -/
@[simp, grind =] theorem chernCharPow_X_eq_psum (k : ℕ) :
    chernCharPow (MvPolynomial.X : ι → MvPolynomial ι R) k = MvPolynomial.psum ι R k := by
  rw [chernCharPow_eq_aeval_psum (R₀ := R), MvPolynomial.aeval_X_left, AlgHom.id_apply]

/-- First Chern class of a tensor-product root family:
$c_1(x \otimes y) = |\kappa| \, c_1(x) + |\iota| \, c_1(y)$. -/
@[simp, grind =] theorem firstChernClass_tensorRoots (x : ι → R) (y : κ → R) :
    firstChernClass (tensorRoots x y) =
      (Fintype.card κ : R) * firstChernClass x + (Fintype.card ι : R) * firstChernClass y := by
  simp only [firstChernClass_def, tensorRoots_apply, Fintype.sum_prod_type,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]

/-- Binomial convolution of power-sum Chern character components on tensor-product roots. -/
theorem chernCharPow_tensorRoots (x : ι → R) (y : κ → R) (k : ℕ) :
    chernCharPow (tensorRoots x y) k =
      ∑ m ∈ Finset.range (k + 1),
        (k.choose m : R) * chernCharPow x m * chernCharPow y (k - m) := by
  simp only [chernCharPow_def, tensorRoots_apply, Fintype.sum_prod_type]
  have hexp (i : ι) : ∑ j : κ, (x i + y j) ^ k =
      ∑ m ∈ Finset.range (k + 1), x i ^ m * (∑ j : κ, y j ^ (k - m)) * (k.choose m : R) := by
    calc ∑ j : κ, (x i + y j) ^ k
      _ = ∑ j : κ, ∑ m ∈ Finset.range (k + 1), x i ^ m * y j ^ (k - m) * (k.choose m : R) :=
          Finset.sum_congr rfl fun j _ ↦ add_pow (x i) (y j) k
      _ = ∑ m ∈ Finset.range (k + 1), ∑ j : κ, x i ^ m * y j ^ (k - m) * (k.choose m : R) :=
          Finset.sum_comm
      _ = ∑ m ∈ Finset.range (k + 1), x i ^ m * (∑ j : κ, y j ^ (k - m)) * (k.choose m : R) :=
          Finset.sum_congr rfl fun m _ ↦ by rw [← Finset.sum_mul, ← Finset.mul_sum]
  simp only [hexp]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul]; ring

private lemma prod_one_add_C_mul_X_sq_eq_expand (y : ι → R) :
    (∏ i : ι, (1 + C (y i) * X ^ 2)) = expand R 2 (totalChernPoly y) := by
  simp [totalChernPoly_def, map_prod]

/-- Pontryagin-to-squared-Chern reduction: $p_k(x) = c_k(x^2)$. -/
theorem pontryaginClass_eq_chernClass_sq (x : ι → R) (k : ℕ) :
    pontryaginClass x k = chernClass (fun i ↦ x i ^ 2) k := by
  rw [pontryaginClass_def, totalPontryaginPoly_def, prod_one_add_C_mul_X_sq_eq_expand,
    coeff_expand_mul' zero_lt_two, ← chernClass_def]

/-- Elementary symmetric polynomial expression $p_k(x) = e_k(x^2)$ over any base semiring $R_0$. -/
theorem pontryaginClass_eq_aeval_esymm_sq {R₀ : Type*} [CommSemiring R₀] [Algebra R₀ R]
    (x : ι → R) (k : ℕ) :
    pontryaginClass x k = MvPolynomial.aeval (fun i ↦ x i ^ 2) (MvPolynomial.esymm ι R₀ k) := by
  rw [pontryaginClass_eq_chernClass_sq, chernClass_eq_aeval_esymm (R₀ := R₀)]

/-- Degree-$0$ normalization $p_0(x) = 1$. -/
@[simp, grind =] theorem pontryaginClass_zero (x : ι → R) : pontryaginClass x 0 = 1 := by
  rw [pontryaginClass_eq_chernClass_sq, chernClass_zero]

/-- Degree-$1$ formula $p_1(x) = \sum_{i \in \iota} x_i^2$. -/
@[simp, grind =] theorem pontryaginClass_one (x : ι → R) :
    pontryaginClass x 1 = ∑ i : ι, x i ^ 2 := by
  rw [pontryaginClass_eq_chernClass_sq, chernClass_one, firstChernClass_def]

/-- Identification $p_1(x) = \mathrm{ch}_2^{\mathrm{pow}}(x)$. -/
theorem pontryaginClass_one_eq_chernCharPow_two (x : ι → R) :
    pontryaginClass x 1 = chernCharPow x 2 := pontryaginClass_one x

/-- Whitney sum Cauchy convolution formula $p_k(x \oplus y) = \sum_{a + b = k} p_a(x) \, p_b(y)$. -/
theorem pontryaginClass_sumElim (x : ι → R) (y : κ → R) (k : ℕ) : pontryaginClass (Sum.elim x y) k =
      ∑ p ∈ Finset.antidiagonal k, pontryaginClass x p.1 * pontryaginClass y p.2 := by
  have hsq : (fun s : ι ⊕ κ ↦ Sum.elim x y s ^ 2) =
      Sum.elim (fun i ↦ x i ^ 2) (fun j ↦ y j ^ 2) := by ext s; cases s <;> rfl
  simp_rw [pontryaginClass_eq_chernClass_sq, hsq, chernClass_sumElim]

/-- Whitney additivity of $p_k$ ($k \ge 1$) when intermediate Pontryagin classes of $x$ vanish. -/
theorem pontryaginClass_sumElim_of_vanishing {k : ℕ} (hk : 1 ≤ k) (x : ι → R) (y : κ → R)
    (hx : ∀ j : ℕ, 1 ≤ j → j < k → pontryaginClass x j = 0) :
    pontryaginClass (Sum.elim x y) k = pontryaginClass x k + pontryaginClass y k := by
  rw [pontryaginClass_sumElim, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ pontryaginClass x a * pontryaginClass y b), Finset.sum_range_succ]
  have hfirst : ∑ a ∈ Finset.range k, pontryaginClass x a * pontryaginClass y (k - a) =
      pontryaginClass y k := by
    rw [Finset.sum_eq_single 0]
    · simp
    · exact fun a ha ha0 ↦ by rw [hx a (Nat.pos_of_ne_zero ha0) (Finset.mem_range.mp ha), zero_mul]
    · exact fun h0 ↦ (h0 (Finset.mem_range.mpr hk)).elim
  rw [hfirst, Nat.sub_self, pontryaginClass_zero, mul_one, add_comm]

/-- `HasTrivialFirstChern` is closed under disjoint sums of root families. -/
theorem HasTrivialFirstChern.sumElim {x : ι → R} {y : κ → R}
    (hx : HasTrivialFirstChern x) (hy : HasTrivialFirstChern y) :
    HasTrivialFirstChern (Sum.elim x y) :=
  ⟨by rw [firstChernClass_sumElim, hx.firstChernClass_eq_zero, hy.firstChernClass_eq_zero,
    add_zero]⟩

/-- Instance closure of `HasTrivialFirstChern` under `Sum.elim`. -/
instance instHasTrivialFirstChernSumElim (x : ι → R) (y : κ → R)
    [hx : HasTrivialFirstChern x] [hy : HasTrivialFirstChern y] :
    HasTrivialFirstChern (Sum.elim x y) := hx.sumElim hy

/-- `HasTrivialFirstChern` is invariant under bijective reindexing $e : \iota \simeq \kappa$. -/
theorem hasTrivialFirstChern_comp_equiv_iff (e : ι ≃ κ) (x : κ → R) :
    HasTrivialFirstChern (x ∘ e) ↔ HasTrivialFirstChern x := by simp

/-- Instance closure of `HasTrivialFirstChern` under bijective reindexing. -/
instance instHasTrivialFirstChernCompEquiv (e : ι ≃ κ) (x : κ → R)
    [hx : HasTrivialFirstChern x] : HasTrivialFirstChern (x ∘ e) :=
  (hasTrivialFirstChern_comp_equiv_iff e x).mpr hx

end SemiringDefs

section RationalChernChar

variable {ι κ R S : Type*} [Fintype ι] [Fintype κ] [CommSemiring R] [Algebra ℚ R]
  [CommSemiring S] [Algebra ℚ S]

/-- The degree-$n$ rational Chern character component $\mathrm{ch}_n(x) = \frac{1}{n!} \sum_i x_i^n$
over a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def chernChar (x : ι → R) (n : ℕ) : R :=
  ((n.factorial : ℚ)⁻¹ : ℚ) • chernCharPow x n

/-- Definitional expansion of `chernChar`. -/
lemma chernChar_def (x : ι → R) (n : ℕ) :
    chernChar x n = ((n.factorial : ℚ)⁻¹ : ℚ) • chernCharPow x n := rfl

/-- Degree-$0$ rational Chern character equals the rank $|\iota|$. -/
@[simp, grind =] theorem chernChar_zero (x : ι → R) : chernChar x 0 = (Fintype.card ι : R) := by
  simp [chernChar_def]

/-- Degree-$1$ rational Chern character equals the first Chern class. -/
@[simp, grind =] theorem chernChar_one (x : ι → R) : chernChar x 1 = firstChernClass x := by
  simp [chernChar_def]

/-- Multiplying `chernChar x n` by $n!$ recovers `chernCharPow x n`. -/
theorem factorial_mul_chernChar (x : ι → R) (n : ℕ) :
    (n.factorial : R) * chernChar x n = chernCharPow x n := by
  rw [chernChar_def, Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]

/-- Bijection invariance of `chernChar`. -/
@[simp, grind =] theorem chernChar_comp_equiv (e : ι ≃ κ) (x : κ → R) (n : ℕ) :
    chernChar (x ∘ e) n = chernChar x n := by simp [chernChar_def]

/-- Functoriality of `chernChar` under $\mathbb{Q}$-algebra homomorphisms. -/
theorem algHom_chernChar (f : R →ₐ[ℚ] S) (x : ι → R) (n : ℕ) :
    f (chernChar x n) = chernChar (f ∘ x) n := by simp [chernChar_def, chernCharPow_def]

/-- Additivity of the rational Chern character under disjoint sums of root families. -/
@[simp, grind =] theorem chernChar_sumElim (x : ι → R) (y : κ → R) (n : ℕ) :
    chernChar (Sum.elim x y) n = chernChar x n + chernChar y n := by
  rw [chernChar_def, chernCharPow_sumElim, smul_add, ← chernChar_def, ← chernChar_def]

/-- Cauchy multiplicativity $\mathrm{ch}_n(x \otimes y) = \sum_{a+b=n} \mathrm{ch}_a(x)
\mathrm{ch}_b(y)$ of the rational Chern character. -/
theorem chernChar_tensorRoots (x : ι → R) (y : κ → R) (n : ℕ) : chernChar (tensorRoots x y) n =
      ∑ p ∈ Finset.antidiagonal n, chernChar x p.1 * chernChar y p.2 := by
  rw [chernChar_def, chernCharPow_tensorRoots, Algebra.smul_def, Finset.mul_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ chernChar x a * chernChar y b)]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hle : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hfac : (n.factorial : ℚ)⁻¹ * (n.choose m : ℚ) =
      (m.factorial : ℚ)⁻¹ * ((n - m).factorial : ℚ)⁻¹ := by
    have hchoose : (n.choose m : ℚ) * (m.factorial : ℚ) * ((n - m).factorial : ℚ) =
        (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
    have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hnm0 : ((n - m).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - m))
    have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hm0, hnm0, hn0]; linarith
  have hmap := congrArg (algebraMap ℚ R) hfac
  simp only [map_mul, map_natCast] at hmap
  rw [chernChar_def, chernChar_def, Algebra.smul_def, Algebra.smul_def]
  calc algebraMap ℚ R (n.factorial : ℚ)⁻¹ *
        ((n.choose m : R) * chernCharPow x m * chernCharPow y (n - m))
    _ = (algebraMap ℚ R (n.factorial : ℚ)⁻¹ * (n.choose m : R)) *
          chernCharPow x m * chernCharPow y (n - m) := by ring
    _ = (algebraMap ℚ R (m.factorial : ℚ)⁻¹ * algebraMap ℚ R ((n - m).factorial : ℚ)⁻¹) *
          chernCharPow x m * chernCharPow y (n - m) := by rw [hmap]
    _ = (algebraMap ℚ R (m.factorial : ℚ)⁻¹ * chernCharPow x m) *
          (algebraMap ℚ R ((n - m).factorial : ℚ)⁻¹ * chernCharPow y (n - m)) := by ring

/-- Bridge to `TauCeti.chernCharacterPolynomial`: evaluating the universal $n$-variable rational
Chern character polynomial at $(c_1(x), \dots, c_n(x))$ yields `chernChar x k`. -/
theorem aeval_chernClass_chernCharacterPolynomial {n : ℕ} (hn : Fintype.card ι = n)
    (x : ι → R) (k : ℕ) :
    MvPolynomial.aeval (fun j : Fin n ↦ chernClass x (j.val + 1))
      (TauCeti.chernCharacterPolynomial n k) = chernChar x k := by
  have heq : (fun j : Fin n ↦ chernClass x (j.val + 1)) =
      fun j : Fin n ↦ (Finset.univ.val.map x).esymm (j.val + 1) := by
    ext j; rw [Finset.esymm_map_val, chernClass_eq_sum_powersetCard]
  rw [heq, Multiset.aeval_esymm_chernCharacterPolynomial _ (by simp [hn]),
    chernChar_def, Algebra.smul_def, chernCharPow_def]
  simp [Multiset.map_map, Finset.sum_map_val]

end RationalChernChar

section WeightPartitions

/-- Top Chern partition $\lambda_{\mathrm{top}}^{(n)} : \mathrm{Fin}\,n \to \mathbb{N}$ assigning
$n$ to $0$ and $0$ to $j > 0$. -/
def topChernPartition (n : ℕ) (j : Fin n) : ℕ := if j.val = 0 then n else 0

/-- Evaluation of `topChernPartition n` at coordinate $j \in \mathrm{Fin}\,n$. -/
@[simp, grind =] lemma topChernPartition_apply (n : ℕ) (j : Fin n) :
    topChernPartition n j = if j.val = 0 then n else 0 := rfl

/-- Total weight $\sum_{j \in \mathrm{Fin}\,n} \lambda_{\mathrm{top}}^{(n)}(j) = n$. -/
@[grind =]
theorem sum_topChernPartition (n : ℕ) : ∑ j : Fin n, topChernPartition n j = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact Finset.sum_eq_single (⟨0, hn⟩ : Fin n)
      (fun j _ hj ↦ by simp [mt Fin.ext hj]) (by simp)

/-- Unit Chern partition $\mathbf{1}_n : \mathrm{Fin}\,n \to \mathbb{N}$ equal to $1$ everywhere. -/
def unitChernPartition (n : ℕ) : Fin n → ℕ := fun _ ↦ 1

/-- Definitional expansion of `unitChernPartition`. -/
lemma unitChernPartition_def (n : ℕ) : unitChernPartition n = fun _ ↦ 1 := rfl

/-- Evaluation of `unitChernPartition n` at any coordinate $j \in \mathrm{Fin}\,n$. -/
@[simp, grind =] lemma unitChernPartition_apply (n : ℕ) (j : Fin n) :
    unitChernPartition n j = 1 := rfl

/-- Total weight $\sum_{j \in \mathrm{Fin}\,n} \mathbf{1}_n(j) = n$. -/
@[grind =] theorem sum_unitChernPartition (n : ℕ) :
    ∑ j : Fin n, unitChernPartition n j = n := by simp

/-- Weight-$n$ partition normalization $\pi_n(\mu) : \mathrm{Fin}\,n \to \mathbb{N}$. -/
def weightNormPartition (n : ℕ) (μ : Fin n → ℕ) : Fin n → ℕ :=
  if ∑ j : Fin n, μ j = n then μ else topChernPartition n

/-- Definitional expansion of `weightNormPartition`. -/
lemma weightNormPartition_def (n : ℕ) (μ : Fin n → ℕ) :
    weightNormPartition n μ = if ∑ j : Fin n, μ j = n then μ else topChernPartition n := rfl

/-- `weightNormPartition n` acts as the identity on tuples of total weight $n$. -/
theorem weightNormPartition_of_sum_eq {n : ℕ} {μ : Fin n → ℕ} (h : ∑ j : Fin n, μ j = n) :
    weightNormPartition n μ = μ := by simp [weightNormPartition_def, h]

/-- Total weight $\sum_{j \in \mathrm{Fin}\,n} \pi_n(\mu)(j) = n$ for all $\mu$. -/
@[simp, grind =] theorem sum_weightNormPartition (n : ℕ) (μ : Fin n → ℕ) :
    ∑ j : Fin n, weightNormPartition n μ j = n := by
  rw [weightNormPartition_def]; split_ifs with h
  · exact h
  · exact sum_topChernPartition n

/-- `weightNormPartition n` fixes `topChernPartition n`. -/
@[simp, grind =] theorem weightNormPartition_topChernPartition (n : ℕ) :
    weightNormPartition n (topChernPartition n) = topChernPartition n :=
  weightNormPartition_of_sum_eq (sum_topChernPartition n)

/-- `weightNormPartition n` fixes `unitChernPartition n`. -/
@[simp, grind =] theorem weightNormPartition_unitChernPartition (n : ℕ) :
    weightNormPartition n (unitChernPartition n) = unitChernPartition n :=
  weightNormPartition_of_sum_eq (sum_unitChernPartition n)

end WeightPartitions

section CommRingDualAndComplexification

variable {ι I R : Type*} [Fintype ι] [Fintype I] [CommRing R]

private lemma neg_one_pow_mul_self (m : ℕ) : (-1 : R) ^ m * (-1 : R) ^ m = 1 := by
  rw [← pow_add, ← two_mul, Even.neg_one_pow ⟨m, two_mul m⟩]

private lemma neg_one_pow_two_mul_sub_one {k : ℕ} (hk : 1 ≤ k) : (-1 : R) ^ (2 * k - 1) = -1 := by
  rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega, Odd.neg_one_pow ⟨k - 1, rfl⟩]

/-- Signed Chern value $s_n(v) = (-1)^n v \in R$. -/
def signedChernVal (n : ℕ) (v : R) : R := (-1 : R) ^ n * v

/-- Definitional expansion of `signedChernVal`. -/
lemma signedChernVal_def (n : ℕ) (v : R) : signedChernVal n v = (-1 : R) ^ n * v := rfl

/-- Degree-$0$ evaluation $s_0(v) = v$. -/
@[simp, grind =] theorem signedChernVal_zero_left (v : R) : signedChernVal 0 v = v := by
  simp [signedChernVal_def]

/-- Signed Chern value of $0$ vanishes: $s_n(0) = 0$. -/
@[simp, grind =] theorem signedChernVal_zero_right (n : ℕ) : signedChernVal n (0 : R) = 0 := by
  simp [signedChernVal_def]

/-- Involution $s_n(s_n(v)) = v$. -/
@[simp, grind =] theorem signedChernVal_signedChernVal (n : ℕ) (v : R) :
    signedChernVal n (signedChernVal n v) = v := by
  rw [signedChernVal_def, signedChernVal_def, ← mul_assoc, neg_one_pow_mul_self, one_mul]

/-- Vanishing equivalence $s_n(v) = 0 \iff v = 0$. -/
@[simp, grind =] theorem signedChernVal_eq_zero_iff (n : ℕ) (v : R) :
    signedChernVal n v = 0 ↔ v = 0 where
  mp h := by rw [← signedChernVal_signedChernVal n v, h, signedChernVal_zero_right]
  mpr h := by rw [h, signedChernVal_zero_right]

/-- Dual bundle Chern sequence $c^*_i = (-1)^i c_i$. -/
def dualChernSeq (c : ℕ → R) (i : ℕ) : R := signedChernVal i (c i)

/-- Definitional expansion of `dualChernSeq`. -/
lemma dualChernSeq_def (c : ℕ → R) (i : ℕ) : dualChernSeq c i = signedChernVal i (c i) := rfl

/-- Evaluation of `dualChernSeq c` at index $i$: $c^*_i = (-1)^i c_i$. -/
@[grind =] lemma dualChernSeq_apply (c : ℕ → R) (i : ℕ) :
    dualChernSeq c i = (-1 : R) ^ i * c i := rfl

/-- Degree-$0$ evaluation of a dual Chern sequence: $c^*_0 = c_0$. -/
@[simp, grind =] theorem dualChernSeq_zero (c : ℕ → R) : dualChernSeq c 0 = c 0 :=
  signedChernVal_zero_left (c 0)

/-- Involution $(c^*)^* = c$ for dual Chern sequences. -/
@[simp, grind =] theorem dualChernSeq_dualChernSeq (c : ℕ → R) :
    dualChernSeq (dualChernSeq c) = c := by ext i; exact signedChernVal_signedChernVal i (c i)

/-- Finite-index Chern monomial $c_\lambda = \prod_{a \in I} c_{\lambda(a)} \in R$. -/
def chernMonomial (c : ℕ → R) (lam : I → ℕ) : R := ∏ a : I, c (lam a)

/-- Definitional expansion of `chernMonomial`. -/
lemma chernMonomial_def (c : ℕ → R) (lam : I → ℕ) : chernMonomial c lam = ∏ a : I, c (lam a) := rfl

/-- Sign transformation $c^*_\lambda = (-1)^{\sum_{a \in I} \lambda(a)} c_\lambda$ under duality. -/
theorem chernMonomial_dualChernSeq (c : ℕ → R) (lam : I → ℕ) : chernMonomial (dualChernSeq c) lam =
      (-1 : R) ^ (∑ a : I, lam a) * chernMonomial c lam := by
  simp only [chernMonomial_def, dualChernSeq_apply, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]

/-- For a weight-$n$ degree map $\sum_{a \in I} \lambda(a) = n$, $c^*_\lambda = s_n(c_\lambda)$. -/
theorem chernMonomial_dualChernSeq_of_sum_eq {n : ℕ} (c : ℕ → R) (lam : I → ℕ)
    (hlam : ∑ a : I, lam a = n) :
    chernMonomial (dualChernSeq c) lam = signedChernVal n (chernMonomial c lam) := by
  rw [chernMonomial_dualChernSeq, hlam, signedChernVal_def]

/-- Evaluating `chernMonomial` at `unitChernPartition n` yields $c_1^n$. -/
@[simp, grind =] theorem chernMonomial_unitChernPartition (c : ℕ → R) (n : ℕ) :
    chernMonomial c (unitChernPartition n) = c 1 ^ n := by simp [chernMonomial_def]

/-- Evaluating `chernMonomial` at `topChernPartition n` yields $c_n$ whenever $c_0 = 1$. -/
@[simp, grind =] theorem chernMonomial_topChernPartition {c : ℕ → R} (hc0 : c 0 = 1) (n : ℕ) :
    chernMonomial c (topChernPartition n) = c n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [chernMonomial_def, hc0]
  · rw [chernMonomial_def]
    exact Finset.prod_eq_single (⟨0, hn⟩ : Fin n)
      (fun j _ hj ↦ by simp [mt Fin.ext hj, hc0]) (by simp)

/-- Dual bundle Chern sign formula $c_k(-x) = (-1)^k c_k(x)$. -/
theorem chernClass_neg (x : ι → R) (k : ℕ) : chernClass (-x) k = (-1 : R) ^ k * chernClass x k := by
  rw [chernClass_eq_sum_powersetCard, chernClass_eq_sum_powersetCard, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  calc ∏ i ∈ t, (-x) i
    _ = ∏ i ∈ t, ((-1 : R) * x i) := Finset.prod_congr rfl fun i _ ↦ by simp
    _ = (-1 : R) ^ k * ∏ i ∈ t, x i := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp ht).2]

/-- `chernClass (-x)` agrees pointwise with `dualChernSeq (chernClass x)`. -/
theorem chernClass_neg_eq_dualChernSeq (x : ι → R) (k : ℕ) :
    chernClass (-x) k = dualChernSeq (chernClass x) k := chernClass_neg x k

/-- Negating formal roots negates the first Chern class: $c_1(-x) = -c_1(x)$. -/
@[simp, grind =] theorem firstChernClass_neg (x : ι → R) :
    firstChernClass (-x) = -firstChernClass x := by
  simp [firstChernClass_def, Finset.sum_neg_distrib]

/-- Sign transformation of `topChernClass` under root negation. -/
theorem topChernClass_neg (x : ι → R) :
    topChernClass (-x) = (-1 : R) ^ Fintype.card ι * topChernClass x := by
  rw [← chernClass_card, ← chernClass_card, chernClass_neg]

/-- Sign transformation $\mathrm{ch}_k^{\mathrm{pow}}(-x) = (-1)^k \mathrm{ch}_k^{\mathrm{pow}}(x)$
under root negation. -/
theorem chernCharPow_neg (x : ι → R) (k : ℕ) :
    chernCharPow (-x) k = (-1 : R) ^ k * chernCharPow x k := by
  simp only [chernCharPow_def, Pi.neg_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [neg_eq_neg_one_mul, mul_pow]

/-- Sign transformation $\mathrm{ch}_n(-x) = (-1)^n \mathrm{ch}_n(x)$ under root negation. -/
theorem chernChar_neg [Algebra ℚ R] (x : ι → R) (n : ℕ) :
    chernChar (-x) n = (-1 : R) ^ n * chernChar x n := by
  rw [chernChar_def, chernCharPow_neg, Algebra.smul_def, chernChar_def, Algebra.smul_def]; ring

/-- Complexified Chern polynomial $c_t(x \oplus (-x)) = \prod_{i \in \iota} (1 - x_i^2 t^2)$. -/
theorem totalChernPoly_sumElim_neg (x : ι → R) :
    totalChernPoly (Sum.elim x (-x)) = ∏ i : ι, (1 - C (x i ^ 2) * X ^ 2) := by
  rw [totalChernPoly_sumElim, totalChernPoly_def, totalChernPoly_def, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [Pi.neg_apply, map_neg, map_pow]; ring

private lemma totalChernPoly_sumElim_neg_eq_expand (x : ι → R) :
    totalChernPoly (Sum.elim x (-x)) = expand R 2 (totalChernPoly (-(fun i ↦ x i ^ 2))) := by
  rw [totalChernPoly_sumElim_neg, ← prod_one_add_C_mul_X_sq_eq_expand]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [Pi.neg_apply, map_neg, neg_mul, sub_eq_add_neg]

/-- Even-degree complexification identity $c_{2k}(x \oplus (-x)) = (-1)^k p_k(x)$. -/
theorem chernClass_sumElim_neg_even (x : ι → R) (k : ℕ) :
    chernClass (Sum.elim x (-x)) (2 * k) = (-1 : R) ^ k * pontryaginClass x k := by
  rw [chernClass_def, totalChernPoly_sumElim_neg_eq_expand, coeff_expand_mul' zero_lt_two,
    ← chernClass_def, chernClass_neg, pontryaginClass_eq_chernClass_sq]

/-- Odd-degree complexification vanishing $c_{2k+1}(x \oplus (-x)) = 0$. -/
@[simp, grind =] theorem chernClass_sumElim_neg_odd (x : ι → R) (k : ℕ) :
    chernClass (Sum.elim x (-x)) (2 * k + 1) = 0 := by
  rw [chernClass_def, totalChernPoly_sumElim_neg_eq_expand, coeff_expand zero_lt_two]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

/-- `HasTrivialFirstChern` is closed under root negation. -/
theorem HasTrivialFirstChern.neg {x : ι → R} (hx : HasTrivialFirstChern x) :
    HasTrivialFirstChern (-x) :=
  ⟨by rw [firstChernClass_neg, hx.firstChernClass_eq_zero, neg_zero]⟩

/-- Instance closure of `HasTrivialFirstChern` under root negation. -/
instance instHasTrivialFirstChernNeg (x : ι → R) [hx : HasTrivialFirstChern x] :
    HasTrivialFirstChern (-x) := hx.neg

/-- Every complexified paired root family $x \oplus (-x)$ has trivial first Chern class. -/
theorem hasTrivialFirstChern_sumElim_neg (x : ι → R) : HasTrivialFirstChern (Sum.elim x (-x)) :=
  ⟨by rw [firstChernClass_sumElim, firstChernClass_neg, add_neg_cancel]⟩

/-- Instance witnessing `HasTrivialFirstChern` for complexified paired roots $x \oplus (-x)$. -/
instance instHasTrivialFirstChernSumElimNeg (x : ι → R) :
    HasTrivialFirstChern (Sum.elim x (-x)) := hasTrivialFirstChern_sumElim_neg x

/-- Positive concrete witness: $(1, -1) : \mathrm{Fin}\,2 \to \mathbb{Z}$ has trivial first Chern
class. -/
theorem hasTrivialFirstChern_int_pair : HasTrivialFirstChern (![1, -1] : Fin 2 → ℤ) :=
  ⟨by simp [firstChernClass_def, Fin.sum_univ_two]⟩

/-- Instance witnessing `HasTrivialFirstChern` on $(1, -1) : \mathrm{Fin}\,2 \to \mathbb{Z}$. -/
instance instHasTrivialFirstChernIntPair : HasTrivialFirstChern (![1, -1] : Fin 2 → ℤ) :=
  hasTrivialFirstChern_int_pair

/-- Quadratic power-sum $\mathrm{ch}_2^{\mathrm{pow}}(1, -1) = 2$ on $\mathrm{Fin}\,2 \to
\mathbb{Z}$. -/
theorem chernCharPow_two_int_pair : chernCharPow (![1, -1] : Fin 2 → ℤ) 2 = 2 := by
  simp [chernCharPow_def, Fin.sum_univ_two]

/-- Non-vacuity witness in $\mathrm{Fin}\,2 \to \mathbb{Z}$ with trivial first Chern class and
nonzero quadratic power-sum Chern character. -/
theorem exists_hasTrivialFirstChern_int :
    ∃ x : Fin 2 → ℤ, HasTrivialFirstChern x ∧ chernCharPow x 2 ≠ 0 :=
  ⟨![1, -1], hasTrivialFirstChern_int_pair, by rw [chernCharPow_two_int_pair]; norm_num⟩

/-- Negative concrete witness: $(1, 1) : \mathrm{Fin}\,2 \to \mathbb{Z}$ fails
`HasTrivialFirstChern`. -/
theorem not_hasTrivialFirstChern_int_ones : ¬ HasTrivialFirstChern (![1, 1] : Fin 2 → ℤ) := by
  rw [hasTrivialFirstChern_iff, firstChernClass_def, Fin.sum_univ_two]; norm_num

/-- Non-tautology witness in $\mathrm{Fin}\,2 \to \mathbb{Z}$ failing `HasTrivialFirstChern`. -/
theorem exists_not_hasTrivialFirstChern_int : ∃ x : Fin 2 → ℤ, ¬ HasTrivialFirstChern x :=
  ⟨![1, 1], not_hasTrivialFirstChern_int_ones⟩

end CommRingDualAndComplexification

section OrderedSignedChernBounds

variable {I₁ I₂ R : Type*} [Fintype I₁] [Fintype I₂] [CommRing R] [PartialOrder R]

/-- Equivalence between dual Chern monomial inequalities and signed Chern value inequalities for
weight-$n$ degree maps $\lambda_1, \lambda_2$. -/
theorem signedChernVal_chernMonomial_le_iff_dualChernSeq_le {n : ℕ} (c : ℕ → R)
    (lam₁ : I₁ → ℕ) (lam₂ : I₂ → ℕ)
    (hlam₁ : ∑ a : I₁, lam₁ a = n) (hlam₂ : ∑ b : I₂, lam₂ b = n) :
    signedChernVal n (chernMonomial c lam₁) ≤ signedChernVal n (chernMonomial c lam₂) ↔
      chernMonomial (dualChernSeq c) lam₁ ≤ chernMonomial (dualChernSeq c) lam₂ := by
  rw [chernMonomial_dualChernSeq_of_sum_eq c lam₁ hlam₁,
    chernMonomial_dualChernSeq_of_sum_eq c lam₂ hlam₂]

/-- Comparison transfer from $c^*_{\lambda_1} \le c^*_{\lambda_2}$ to
$s_n(c_{\lambda_1}) \le s_n(c_{\lambda_2})$ for weight-$n$ degree maps. -/
theorem signedChernVal_chernMonomial_le_of_dualChernSeq_le {n : ℕ} (c : ℕ → R)
    (lam₁ : I₁ → ℕ) (lam₂ : I₂ → ℕ)
    (hlam₁ : ∑ a : I₁, lam₁ a = n) (hlam₂ : ∑ b : I₂, lam₂ b = n)
    (hle : chernMonomial (dualChernSeq c) lam₁ ≤ chernMonomial (dualChernSeq c) lam₂) :
    signedChernVal n (chernMonomial c lam₁) ≤ signedChernVal n (chernMonomial c lam₂) :=
  (signedChernVal_chernMonomial_le_iff_dualChernSeq_le c lam₁ lam₂ hlam₁ hlam₂).mpr hle

/-- Vanishing propagation: if $0 \le s_n(u) \le s_n(w)$ and $w = 0$, then $u = 0$. -/
theorem eq_zero_of_signedChernVal_le_of_eq_zero {n : ℕ} {u w : R}
    (hnonneg : 0 ≤ signedChernVal n u) (hle : signedChernVal n u ≤ signedChernVal n w)
    (hw : w = 0) : u = 0 := by
  have hw0 : signedChernVal n w = 0 := by rw [hw, signedChernVal_zero_right]
  exact (signedChernVal_eq_zero_iff n u).mp (le_antisymm (hw0 ▸ hle) hnonneg)

/-- Strict positivity propagation: if $0 \le s_n(e) \le s_n(u)$ and $e \ne 0$, then $0 < s_n(u)$. -/
theorem signedChernVal_pos_of_ne_zero_of_le {n : ℕ} {e u : R}
    (hnonneg : 0 ≤ signedChernVal n e) (hle : signedChernVal n e ≤ signedChernVal n u)
    (he : e ≠ 0) : 0 < signedChernVal n u :=
  lt_of_lt_of_le (lt_of_le_of_ne hnonneg (Ne.symm (mt (signedChernVal_eq_zero_iff n e).mp he))) hle

end OrderedSignedChernBounds

section GirardNewtonAndSphereFactorials

variable {ι R : Type*} [Fintype ι] [CommRing R]

/-- Girard–Newton power-sum identity for formal Chern roots ($n \in \mathbb{N}$):
$\sum_{j=0}^{n-1} (-1)^{n-1-j} c_j(x) \, \mathrm{ch}_{n-j}^{\mathrm{pow}}(x) = n \, c_n(x)$. -/
theorem sum_chernClass_mul_chernCharPow_eq (x : ι → R) (n : ℕ) :
    ∑ j ∈ Finset.range n, (-1 : R) ^ (n - 1 - j) * chernClass x j * chernCharPow x (n - j) =
      (n : R) * chernClass x n := by
  have hev := congrArg (MvPolynomial.eval x) (MvPolynomial.mul_esymm_eq_sum ι R n)
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
    ← chernClass_eq_eval_esymm, ← chernCharPow_eq_eval_psum] at hev
  rw [hev, Finset.mul_sum]
  refine Finset.sum_nbij (fun j ↦ (j, n - j)) ?_ ?_ ?_ fun j hj ↦ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by omega), hj⟩
  · exact fun i _ j _ hij ↦ congrArg Prod.fst hij
  · intro a ha
    rcases Finset.mem_filter.mp ha with ⟨had, hlt⟩
    rw [Finset.mem_antidiagonal] at had
    exact ⟨a.1, Finset.mem_range.mpr hlt, Prod.ext rfl (by dsimp; omega)⟩
  · rw [Finset.mem_range] at hj
    have hsign : (-1 : R) ^ (n + 1) * (-1 : R) ^ j = (-1 : R) ^ (n - 1 - j) := by
      rw [← pow_add, show n + 1 + j = (n - 1 - j) + 2 * (j + 1) by omega, pow_add,
        Even.neg_one_pow ⟨j + 1, two_mul (j + 1)⟩, mul_one]
    calc (-1 : R) ^ (n - 1 - j) * chernClass x j * chernCharPow x (n - j)
      _ = ((-1 : R) ^ (n + 1) * (-1 : R) ^ j) * chernClass x j * chernCharPow x (n - j) := by
          rw [hsign]
      _ = (-1 : R) ^ (n + 1) * ((-1 : R) ^ j * chernClass x j * chernCharPow x (n - j)) := by ring

/-- Quadratic Newton–Chern identity $c_1(x)^2 = \mathrm{ch}_2^{\mathrm{pow}}(x) + 2 \, c_2(x)$. -/
theorem firstChernClass_sq_eq_chernCharPow_two_add_two_mul_chernClass_two (x : ι → R) :
    firstChernClass x ^ 2 = chernCharPow x 2 + 2 * chernClass x 2 := by
  have h := sum_chernClass_mul_chernCharPow_eq x 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  norm_num [chernClass_zero, chernClass_one, chernCharPow_one] at h
  linear_combination h

/-- Under `HasTrivialFirstChern x`, $\mathrm{ch}_2^{\mathrm{pow}}(x) + 2 \, c_2(x) = 0$. -/
theorem HasTrivialFirstChern.chernCharPow_two_add_two_mul_chernClass_two_eq_zero {x : ι → R}
    (hx : HasTrivialFirstChern x) : chernCharPow x 2 + 2 * chernClass x 2 = 0 := by
  rw [← firstChernClass_sq_eq_chernCharPow_two_add_two_mul_chernClass_two,
    hx.firstChernClass_eq_zero, sq, zero_mul]

/-- Sphere power-sum formula when $c_j(x) = 0$ for all $1 \le j < n$ ($n \ge 1$). -/
theorem chernCharPow_eq_signed_mul_chernClass_of_vanishing {n : ℕ} (hn : 1 ≤ n) (x : ι → R)
    (hvan : ∀ j : ℕ, 1 ≤ j → j < n → chernClass x j = 0) :
    chernCharPow x n = (-1 : R) ^ (n - 1) * (n : R) * chernClass x n := by
  have hsum := sum_chernClass_mul_chernCharPow_eq x n
  rw [Finset.sum_eq_single 0] at hsum
  · simp only [Nat.sub_zero, chernClass_zero, mul_one] at hsum
    calc chernCharPow x n
      _ = (-1 : R) ^ (n - 1) * ((-1 : R) ^ (n - 1) * chernCharPow x n) := by
          rw [← mul_assoc, neg_one_pow_mul_self, one_mul]
      _ = (-1 : R) ^ (n - 1) * (n : R) * chernClass x n := by rw [hsum, mul_assoc]
  · exact fun j hj hj0 ↦ by
      rw [hvan j (Nat.pos_of_ne_zero hj0) (Finset.mem_range.mp hj), mul_zero, zero_mul]
  · exact fun h0 ↦ (h0 (Finset.mem_range.mpr hn)).elim

/-- Sphere $(n - 1)!$ Chern factorial formula over a commutative $\mathbb{Q}$-algebra $R$. -/
theorem chernClass_eq_factorial_mul_chernChar_of_vanishing [Algebra ℚ R] {n : ℕ} (hn : 1 ≤ n)
    (x : ι → R) (hvan : ∀ j : ℕ, 1 ≤ j → j < n → chernClass x j = 0) :
    chernClass x n = (-1 : R) ^ (n - 1) * ((n - 1).factorial : R) * chernChar x n := by
  have hps := chernCharPow_eq_signed_mul_chernClass_of_vanishing hn x hvan
  rw [← factorial_mul_chernChar x n, ← Nat.mul_factorial_pred (by omega), Nat.cast_mul] at hps
  have hinv : algebraMap ℚ R (n : ℚ)⁻¹ * (n : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), map_one]
  calc chernClass x n
    _ = ((-1 : R) ^ (n - 1) * (-1 : R) ^ (n - 1)) *
          (algebraMap ℚ R (n : ℚ)⁻¹ * (n : R)) * chernClass x n := by
        rw [neg_one_pow_mul_self, hinv, one_mul, one_mul]
    _ = (-1 : R) ^ (n - 1) * algebraMap ℚ R (n : ℚ)⁻¹ *
          ((-1 : R) ^ (n - 1) * (n : R) * chernClass x n) := by ring
    _ = (-1 : R) ^ (n - 1) * algebraMap ℚ R (n : ℚ)⁻¹ *
          ((n : R) * ((n - 1).factorial : R) * chernChar x n) := by rw [← hps]
    _ = (-1 : R) ^ (n - 1) * (algebraMap ℚ R (n : ℚ)⁻¹ * (n : R)) *
          ((n - 1).factorial : R) * chernChar x n := by ring
    _ = (-1 : R) ^ (n - 1) * ((n - 1).factorial : R) * chernChar x n := by rw [hinv, mul_one]

private lemma chernClass_sumElim_neg_eq_zero_of_pontryagin_vanishing {k : ℕ} {x : ι → R}
    (hvan : ∀ j : ℕ, 1 ≤ j → j < k → pontryaginClass x j = 0)
    (m : ℕ) (hm1 : 1 ≤ m) (hmk : m < 2 * k) :
    chernClass (Sum.elim x (-x)) m = 0 := by
  rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
  · rw [chernClass_sumElim_neg_even, hvan j (by omega) (by omega), mul_zero]
  · exact chernClass_sumElim_neg_odd x j

private lemma neg_one_pow_mul_neg_one_eq_pred {k : ℕ} (hk : 1 ≤ k) :
    (-1 : R) ^ k * (-1 : R) = (-1 : R) ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; simp [pow_succ]

/-- Sphere complexified power-sum formula when $p_j(x) = 0$ for all $1 \le j < k$ ($k \ge 1$). -/
theorem chernCharPow_two_mul_sumElim_neg_of_vanishing {k : ℕ} (hk : 1 ≤ k) (x : ι → R)
    (hvan : ∀ j : ℕ, 1 ≤ j → j < k → pontryaginClass x j = 0) :
    chernCharPow (Sum.elim x (-x)) (2 * k) =
      (-1 : R) ^ (k - 1) * ((2 * k : ℕ) : R) * pontryaginClass x k := by
  have hps := chernCharPow_eq_signed_mul_chernClass_of_vanishing (by omega : 1 ≤ 2 * k)
    (Sum.elim x (-x)) (chernClass_sumElim_neg_eq_zero_of_pontryagin_vanishing hvan)
  rw [chernClass_sumElim_neg_even, neg_one_pow_two_mul_sub_one hk] at hps
  calc chernCharPow (Sum.elim x (-x)) (2 * k)
    _ = -1 * ((2 * k : ℕ) : R) * ((-1 : R) ^ k * pontryaginClass x k) := hps
    _ = ((-1 : R) ^ k * (-1 : R)) * ((2 * k : ℕ) : R) * pontryaginClass x k := by ring
    _ = (-1 : R) ^ (k - 1) * ((2 * k : ℕ) : R) * pontryaginClass x k := by
        rw [neg_one_pow_mul_neg_one_eq_pred hk]

/-- Sphere $(2k - 1)!$ Pontryagin factorial formula over a commutative $\mathbb{Q}$-algebra $R$. -/
theorem pontryaginClass_eq_factorial_mul_chernChar_of_vanishing [Algebra ℚ R] {k : ℕ} (hk : 1 ≤ k)
    (x : ι → R) (hvan : ∀ j : ℕ, 1 ≤ j → j < k → pontryaginClass x j = 0) :
    pontryaginClass x k =
      (-1 : R) ^ (k - 1) * ((2 * k - 1).factorial : R) *
        chernChar (Sum.elim x (-x)) (2 * k) := by
  have hc := chernClass_eq_factorial_mul_chernChar_of_vanishing (by omega : 1 ≤ 2 * k)
    (Sum.elim x (-x)) (chernClass_sumElim_neg_eq_zero_of_pontryagin_vanishing hvan)
  rw [chernClass_sumElim_neg_even, neg_one_pow_two_mul_sub_one hk] at hc
  calc pontryaginClass x k
    _ = (-1 : R) ^ k * ((-1 : R) ^ k * pontryaginClass x k) := by
        rw [← mul_assoc, neg_one_pow_mul_self, one_mul]
    _ = (-1 : R) ^ k * (-1 * ((2 * k - 1).factorial : R) *
          chernChar (Sum.elim x (-x)) (2 * k)) := by rw [hc]
    _ = ((-1 : R) ^ k * (-1 : R)) * ((2 * k - 1).factorial : R) *
          chernChar (Sum.elim x (-x)) (2 * k) := by ring
    _ = (-1 : R) ^ (k - 1) * ((2 * k - 1).factorial : R) *
          chernChar (Sum.elim x (-x)) (2 * k) := by rw [neg_one_pow_mul_neg_one_eq_pred hk]

end GirardNewtonAndSphereFactorials

end AlgebraicTopology
