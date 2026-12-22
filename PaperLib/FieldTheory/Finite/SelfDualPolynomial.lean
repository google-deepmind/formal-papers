module

public import PaperLib.FieldTheory.Finite.CyclotomicPermutation
public import PaperLib.FieldTheory.Finite.QuadraticInvolution

import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.FieldTheory.Finite.RootsOfUnity

/-!
# Involutive Conjugate-Reciprocal and Self-Dual Polynomials over Quadratic Finite Fields

This module develops the theory of conjugate-reciprocal polynomials $f \mapsto \tilde{f}$,
$\sigma$-self-dual polynomials over fields equipped with an involutive automorphism $\sigma$,
exact enumeration of monic $\sigma$-self-dual polynomials over quadratic finite fields
$|E| = q^2$, and Zieve's permutation criterion for $X^r h(X^{q - 1})$ with self-dual $h$:

1. **Conjugate-reciprocal and $\sigma$-self-dual polynomials (`Polynomial.mapReverse`,
   `Polynomial.IsConjSelfDual`)**: for a ring endomorphism $\sigma : R \to R$ and $f \in R[X]$,
   `f.mapReverse σ := (f.map σ).reverse` reverses the $\sigma$-conjugated coefficients of $f$.
   Over a field $E$, `mapReverse` is multiplicative, satisfies
   `(f.mapReverse σ).eval x = x ^ f.natDegree * (f.map σ).eval x⁻¹` for $x \neq 0$ (and
   `x ^ f.natDegree * σ (f.eval x)` on the norm-one locus $x \, \sigma(x) = 1$), preserves degree
   and is involutive whenever $f(0) \neq 0$ and $\sigma$ is involutive. A polynomial $f \in E[X]$
   is $\sigma$-self-dual (`Polynomial.IsConjSelfDual σ f`) if `f.mapReverse σ = C c * f` for some
   $c \neq 0$; any nonzero $\sigma$-self-dual polynomial has $f(0) \neq 0$ and $c \, \sigma(c) = 1$,
   and every product $\prod_{y \in Y} (X - y)$ with $y \, \sigma(y) = 1$ is $\sigma$-self-dual.
2. **Exact enumeration over $\mathbb{F}_{q^2}$ (`FiniteField.monicConjSelfDualSet`,
   `FiniteField.natCard_monicConjSelfDualSet`, `FiniteField.natCard_monicConjSelfDualSet_dvd`)**:
   when $|E| = q^2$ and $\sigma(a) = a^q$, the set of monic $\sigma$-self-dual polynomials of
   degree $t$ has cardinality $1$ for $t = 0$ and $(q + 1) q^{t - 1}$ for $t \ge 1$ (using
   multiplicative Hilbert's Theorem 90 at the middle coefficient when $t$ is even), and the subset
   divisible by $\prod_{y \in Y} (X - y)$ ($Y \subseteq \mu_{q + 1}(E)$) has cardinality
   $|\mathcal{M}_{t - |Y|}|$ for $|Y| \le t$ and $0$ for $|Y| > t$.
3. **Zieve's self-dual permutation criterion and binomial specialization**: for $|E| = q^2$,
   $r > 0$, and nonzero $\sigma$-self-dual $h \in E[X]$ coprime to $X^{q + 1} - 1$, the polynomial
   $X^r h(X^{q - 1})$ permutes $E$ if and only if $\gcd(r, q - 1) = 1$ and
   $\gcd(r - \deg h, q + 1) = 1$. Specializing to $h(X) = 1 + a X^l$ with $a^{q + 1} = 1$ and
   $l > 0$ shows that $X^r (1 + a X^{l (q - 1)})$ permutes $E$ if and only if $\gcd(r, q - 1) = 1$,
   $\gcd(r - l, q + 1) = 1$, and $(-a)^{(q + 1) / \gcd(q + 1, l)} \neq 1$.

## Main declarations

- `Polynomial.mapReverse`, `Polynomial.mapReverse_def`, `Polynomial.mapReverse_zero`,
  `Polynomial.mapReverse_C`, `Polynomial.natDegree_mapReverse_le`, `Polynomial.coeff_mapReverse`,
  `Polynomial.mapReverse_mul`, `Polynomial.natDegree_mapReverse_of_coeff_zero_ne_zero`,
  `Polynomial.mapReverse_mapReverse_of_coeff_zero_ne_zero`, `Polynomial.mapReverse_C_mul`,
  `Polynomial.eval_mapReverse_of_ne_zero`, `Polynomial.eval_mapReverse_of_mul_map_eq_one`:
  conjugate-reciprocal polynomial and its degree, coefficient, multiplicative, and evaluation laws.
- `Polynomial.IsConjSelfDual`, `Polynomial.isConjSelfDual_iff`,
  `Polynomial.IsConjSelfDual.coeff_zero_ne_zero`, `Polynomial.IsConjSelfDual.norm_unit_eq_one`,
  `Polynomial.IsConjSelfDual.mul`, `Polynomial.mapReverse_X_sub_C_of_mul_map_eq_one`,
  `Polynomial.isConjSelfDual_X_sub_C`, `Polynomial.isConjSelfDual_prod_X_sub_C`:
  $\sigma$-self-dual polynomials, norm-one multiplier condition, multiplicative closure, and
  root-of-unity linear products.
- `FiniteField.monicConjSelfDualSet`, `FiniteField.natCard_monicConjSelfDualSet`,
  `FiniteField.natCard_monicConjSelfDualSet_dvd`: enumeration of monic $\sigma$-self-dual
  polynomials and divisibility-restricted subsets over $|E| = q^2$.
- `FiniteField.isPermutation_X_pow_mul_comp_X_pow_sub_one_of_isConjSelfDual_iff`,
  `FiniteField.isPermutation_X_pow_mul_one_add_C_mul_X_pow_sub_one_iff`: Zieve's self-dual
  permutation criterion and binomial specialization.

## References

* Xiang-dong Hou, Vincenzo Pallozzi Lavorante, *A General Construction of Permutation
  Polynomials of $\Bbb F_{q^2}$*, arXiv:2204.01545 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Polynomial

/-! ### 1. Conjugate-Reciprocal and Self-Dual Polynomials -/

namespace Polynomial

section Semiring

variable {R : Type*} [Semiring R]

/-- The $\sigma$-reciprocal (or conjugate-reverse) of a polynomial $f \in R[X]$ with respect to a
ring endomorphism $\sigma : R \to R$, defined by `(f.map σ).reverse`. -/
noncomputable def mapReverse (σ : R →+* R) (f : R[X]) : R[X] :=
  (f.map σ).reverse

/-- Definitional unfolding of `Polynomial.mapReverse`. -/
theorem mapReverse_def (σ : R →+* R) (f : R[X]) : f.mapReverse σ = (f.map σ).reverse := rfl

/-- The $\sigma$-reciprocal of `0` is `0`. -/
@[simp, grind =]
theorem mapReverse_zero (σ : R →+* R) : (0 : R[X]).mapReverse σ = 0 := by simp [mapReverse]

/-- The $\sigma$-reciprocal of a constant polynomial `C a` is `C (σ a)`. -/
@[simp, grind =]
theorem mapReverse_C (σ : R →+* R) (a : R) : (C a).mapReverse σ = C (σ a) := by simp [mapReverse]

/-- The degree of `f.mapReverse σ` never exceeds `f.natDegree`. -/
theorem natDegree_mapReverse_le (σ : R →+* R) (f : R[X]) :
    (f.mapReverse σ).natDegree ≤ f.natDegree :=
  (f.map σ).reverse_natDegree_le.trans natDegree_map_le

end Semiring

section Field

variable {E : Type*} [Field E]

/-- Evaluating `f.mapReverse σ` at `0` over a field $E$ yields `σ f.leadingCoeff`. -/
@[simp]
theorem eval_zero_mapReverse (σ : E →+* E) (f : E[X]) :
    (f.mapReverse σ).eval 0 = σ f.leadingCoeff := by
  rw [mapReverse, eval_zero_reverse, leadingCoeff, coeff_map,
    natDegree_map_eq_of_injective σ.injective]
  rfl

/-- Coefficient formula for `f.mapReverse σ` over a field: for `i ≤ f.natDegree`, the `i`-th
coefficient is `σ (f.coeff (f.natDegree - i))`, and `0` for `i > f.natDegree`. -/
theorem coeff_mapReverse (σ : E →+* E) (f : E[X]) (i : ℕ) :
    (f.mapReverse σ).coeff i = if i ≤ f.natDegree then σ (f.coeff (f.natDegree - i)) else 0 := by
  rw [mapReverse, coeff_reverse, natDegree_map_eq_of_injective σ.injective]
  by_cases hi : i ≤ f.natDegree
  · simp only [hi, ↓reduceIte, revAt_le hi, coeff_map]
  · have hgt : f.natDegree < i := Nat.not_le.mp hi
    have hrev : revAt f.natDegree i = i := ite_eq_right hi
    simp only [hi, ↓reduceIte, hrev, coeff_map, map_eq_zero_iff σ σ.injective]
    exact coeff_eq_zero_of_natDegree_lt hgt

/-- Over a field $E$, `mapReverse σ` is multiplicative: `(f * g).mapReverse σ =
f.mapReverse σ * g.mapReverse σ`. -/
theorem mapReverse_mul (σ : E →+* E) (f g : E[X]) :
    (f * g).mapReverse σ = f.mapReverse σ * g.mapReverse σ := by
  simp [mapReverse, Polynomial.map_mul, reverse_mul_of_domain]

/-- If `f.coeff 0 ≠ 0` over a field $E$, then `f.mapReverse σ` has the same `natDegree` as `f`. -/
theorem natDegree_mapReverse_of_coeff_zero_ne_zero (σ : E →+* E) {f : E[X]}
    (hf0 : f.coeff 0 ≠ 0) :
    (f.mapReverse σ).natDegree = f.natDegree := by
  refine le_antisymm (natDegree_mapReverse_le σ f) (le_natDegree_of_ne_zero ?_)
  rw [coeff_mapReverse, ite_eq_left le_rfl, Nat.sub_self]
  exact (map_ne_zero_iff σ σ.injective).mpr hf0

/-- When $\sigma$ is involutive and `f.coeff 0 ≠ 0`, applying `mapReverse σ` twice recovers `f`. -/
theorem mapReverse_mapReverse_of_coeff_zero_ne_zero {σ : E →+* E} (hσ : Function.Involutive σ)
    {f : E[X]} (hf0 : f.coeff 0 ≠ 0) :
    (f.mapReverse σ).mapReverse σ = f := by
  ext i
  rw [coeff_mapReverse, natDegree_mapReverse_of_coeff_zero_ne_zero σ hf0]
  by_cases hi : i ≤ f.natDegree
  · simp only [hi, ↓reduceIte, coeff_mapReverse, Nat.sub_le, Nat.sub_sub_self hi, hσ _]
  · simp only [hi, ↓reduceIte]
    exact (coeff_eq_zero_of_natDegree_lt (Nat.not_le.mp hi)).symm

/-- Scaling by a nonzero constant `c` commutes with `mapReverse σ` via `(C c * f).mapReverse σ =
C (σ c) * f.mapReverse σ`. -/
theorem mapReverse_C_mul (σ : E →+* E) {c : E} (hc : c ≠ 0) (f : E[X]) :
    (C c * f).mapReverse σ = C (σ c) * f.mapReverse σ := by
  by_cases hf : f = 0
  · simp [hf]
  · have hlc : (C (σ c)).leadingCoeff * (f.map σ).leadingCoeff ≠ 0 := by
      rw [leadingCoeff_C]
      exact mul_ne_zero ((map_ne_zero_iff σ σ.injective).mpr hc)
        (leadingCoeff_ne_zero.mpr ((Polynomial.map_ne_zero_iff σ.injective).mpr hf))
    rw [mapReverse, Polynomial.map_mul, map_C, reverse_mul hlc, reverse_C, mapReverse]

/-- At a nonzero point `x : E`, `(f.mapReverse σ).eval x = x ^ f.natDegree * (f.map σ).eval x⁻¹`.
-/
theorem eval_mapReverse_of_ne_zero (σ : E →+* E) (f : E[X]) {x : E} (hx : x ≠ 0) :
    (f.mapReverse σ).eval x = x ^ f.natDegree * (f.map σ).eval x⁻¹ := by
  rw [mapReverse, eval_reverse_of_ne_zero (f.map σ) hx, natDegree_map_eq_of_injective σ.injective]

/-- On the $\sigma$-unit locus $x \, \sigma(x) = 1$, `(f.mapReverse σ).eval x =
x ^ f.natDegree * σ (f.eval x)`. -/
theorem eval_mapReverse_of_mul_map_eq_one (σ : E →+* E) (f : E[X]) {x : E} (hx : x * σ x = 1) :
    (f.mapReverse σ).eval x = x ^ f.natDegree * σ (f.eval x) := by
  rw [eval_mapReverse_of_ne_zero σ f (left_ne_zero_of_mul_eq_one hx),
    inv_eq_of_mul_eq_one_right hx, eval_map, eval₂_hom]

/-- A polynomial $f \in E[X]$ over a field $E$ is *$\sigma$-self-dual* if there exists a nonzero
multiplier $c \in E^\times$ such that `f.mapReverse σ = C c * f`. -/
def IsConjSelfDual (σ : E →+* E) (f : E[X]) : Prop :=
  ∃ c : E, c ≠ 0 ∧ f.mapReverse σ = C c * f

/-- Equivalence characterization of `Polynomial.IsConjSelfDual`. -/
theorem isConjSelfDual_iff {σ : E →+* E} {f : E[X]} :
    f.IsConjSelfDual σ ↔ ∃ c : E, c ≠ 0 ∧ f.mapReverse σ = C c * f :=
  Iff.rfl

/-- Every nonzero $\sigma$-self-dual polynomial has nonzero constant term `f.coeff 0 ≠ 0`. -/
theorem IsConjSelfDual.coeff_zero_ne_zero {σ : E →+* E} {f : E[X]}
    (hsd : f.IsConjSelfDual σ) (hf0 : f ≠ 0) :
    f.coeff 0 ≠ 0 := by
  obtain ⟨c, hc, heq⟩ := hsd
  have hcf0 : C c * f ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc) hf0
  have hdeg : (f.mapReverse σ).natDegree = f.natDegree := by rw [heq, natDegree_C_mul hc]
  have htop : (f.mapReverse σ).coeff f.natDegree ≠ 0 := by
    rw [← hdeg, ← leadingCoeff]
    exact leadingCoeff_ne_zero.mpr (heq ▸ hcf0)
  rw [coeff_mapReverse, ite_eq_left le_rfl, Nat.sub_self] at htop
  exact fun h0 ↦ htop (by rw [h0, map_zero])

/-- If $\sigma$ is involutive and $f \neq 0$ satisfies `f.mapReverse σ = C c * f` with $c \neq 0$,
then $c \, \sigma(c) = 1$. -/
theorem IsConjSelfDual.norm_unit_eq_one {σ : E →+* E} (hσ : Function.Involutive σ)
    {f : E[X]} (hf0 : f ≠ 0) {c : E} (hc : c ≠ 0) (heq : f.mapReverse σ = C c * f) :
    c * σ c = 1 := by
  have hsd : f.IsConjSelfDual σ := ⟨c, hc, heq⟩
  have hfc0 : f.coeff 0 ≠ 0 := hsd.coeff_zero_ne_zero hf0
  have hinv : C (σ c * c) * f = (1 : E[X]) * f := by
    calc
      C (σ c * c) * f = C (σ c) * (C c * f) := by rw [C_mul, mul_assoc]
      _ = C (σ c) * f.mapReverse σ := by rw [heq]
      _ = (C c * f).mapReverse σ := (mapReverse_C_mul σ hc f).symm
      _ = (f.mapReverse σ).mapReverse σ := by rw [heq]
      _ = f := mapReverse_mapReverse_of_coeff_zero_ne_zero hσ hfc0
      _ = (1 : E[X]) * f := (one_mul f).symm
  rw [mul_comm]
  exact C_injective (by simpa using mul_right_cancel₀ hf0 hinv)

/-- For $x$ with $x \, \sigma(x) = 1$ and $f(x) \neq 0$, if `f.mapReverse σ = C c * f`, then
`σ (f.eval x) / f.eval x = c * (x ^ f.natDegree)⁻¹`. -/
theorem IsConjSelfDual.map_eval_div_eval_of_mul_map_eq_one {σ : E →+* E} {f : E[X]} {c : E}
    (heq : f.mapReverse σ = C c * f) {x : E} (hx : x * σ x = 1) (hfx : f.eval x ≠ 0) :
    σ (f.eval x) / f.eval x = c * (x ^ f.natDegree)⁻¹ := by
  have hx0 : x ≠ 0 := left_ne_zero_of_mul_eq_one hx
  have hev := congrArg (eval x) heq
  rw [eval_mapReverse_of_mul_map_eq_one σ f hx, eval_mul, eval_C] at hev
  rw [div_eq_iff hfx]
  calc
    σ (f.eval x) = (x ^ f.natDegree)⁻¹ * (x ^ f.natDegree * σ (f.eval x)) := by
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero f.natDegree hx0), one_mul]
    _ = (x ^ f.natDegree)⁻¹ * (c * f.eval x) := by rw [hev]
    _ = c * (x ^ f.natDegree)⁻¹ * f.eval x := by ring

/-- The product of two $\sigma$-self-dual polynomials is $\sigma$-self-dual. -/
theorem IsConjSelfDual.mul {σ : E →+* E} {f g : E[X]}
    (hf : f.IsConjSelfDual σ) (hg : g.IsConjSelfDual σ) :
    (f * g).IsConjSelfDual σ := by
  obtain ⟨cf, hcf, hfeq⟩ := hf
  obtain ⟨cg, hcg, hgeq⟩ := hg
  refine ⟨cf * cg, mul_ne_zero hcf hcg, ?_⟩
  rw [mapReverse_mul, hfeq, hgeq, C_mul]
  ring

/-- For $y \in E$ with $y \, \sigma(y) = 1$, `(X - C y).mapReverse σ = C (-σ y) * (X - C y)`. -/
theorem mapReverse_X_sub_C_of_mul_map_eq_one {σ : E →+* E} {y : E} (hy : y * σ y = 1) :
    (X - C y).mapReverse σ = C (-σ y) * (X - C y) := by
  have hrev : (X - C y).mapReverse σ = 1 - C (σ y) * X := by
    simpa [mapReverse] using reverse_X_pow_sub_C 1 (σ y)
  have hC1 : C (-1 : E) = -1 := by rw [C_neg, C_1]
  rw [hrev, mul_sub, ← C_mul, neg_mul, mul_comm (σ y) y, hy, hC1, C_neg]
  ring

/-- For every $y \in E$ with $y \, \sigma(y) = 1$, the linear polynomial `X - C y` is
$\sigma$-self-dual. -/
theorem isConjSelfDual_X_sub_C {σ : E →+* E} {y : E} (hy : y * σ y = 1) :
    (X - C y).IsConjSelfDual σ :=
  ⟨-σ y, neg_ne_zero.mpr ((map_ne_zero_iff σ σ.injective).mpr (left_ne_zero_of_mul_eq_one hy)),
    mapReverse_X_sub_C_of_mul_map_eq_one hy⟩

/-- For any finite subset $Y \subseteq E$ with $y \, \sigma(y) = 1$ for all $y \in Y$, the monic
product $\prod_{y \in Y} (X - y)$ is $\sigma$-self-dual. -/
theorem isConjSelfDual_prod_X_sub_C {σ : E →+* E} (Y : Finset E) (hY : ∀ y ∈ Y, y * σ y = 1) :
    (∏ y ∈ Y, (X - C y)).IsConjSelfDual σ := by
  classical
  induction Y using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact ⟨1, one_ne_zero, by rw [← C_1, mapReverse_C, map_one, C_1, mul_one]⟩
  | insert y s hy ih =>
    rw [Finset.prod_insert hy]
    exact (isConjSelfDual_X_sub_C (hY y (Finset.mem_insert_self y s))).mul
      (ih fun z hz ↦ hY z (Finset.mem_insert_of_mem hz))

end Field

end Polynomial

/-! ### 2. Enumeration of Monic Self-Dual Polynomials over Quadratic Finite Fields -/

namespace FiniteField

section SelfDualCount

/-- The set of monic $\sigma$-self-dual polynomials of degree $t$ in $E[X]$. -/
def monicConjSelfDualSet (E : Type*) [Field E] (σ : E →+* E) (t : ℕ) : Set E[X] :=
  {f : E[X] | f.Monic ∧ f.natDegree = t ∧ f.IsConjSelfDual σ}

/-- Definitional unfolding of `FiniteField.monicConjSelfDualSet`. -/
theorem monicConjSelfDualSet_def (E : Type*) [Field E] (σ : E →+* E) (t : ℕ) :
    monicConjSelfDualSet E σ t = {f : E[X] | f.Monic ∧ f.natDegree = t ∧ f.IsConjSelfDual σ} :=
  rfl

/-- Membership characterization for `FiniteField.monicConjSelfDualSet`. -/
@[simp, grind =]
theorem mem_monicConjSelfDualSet_iff {E : Type*} [Field E] {σ : E →+* E} {t : ℕ} {f : E[X]} :
    f ∈ monicConjSelfDualSet E σ t ↔ f.Monic ∧ f.natDegree = t ∧ f.IsConjSelfDual σ :=
  Iff.rfl

private lemma isQuadraticInvolution_of_apply_eq_pow {E : Type*} [Field E] [Finite E] {q : ℕ}
    (hq : Nat.card E = q ^ 2) {σ : E →+* E} (hσ : ∀ a : E, σ a = a ^ q) :
    IsQuadraticInvolution σ where
  involutive a := by
    let _ : Fintype E := Fintype.ofFinite E
    rw [hσ, hσ, ← pow_mul, ← sq, ← hq, Nat.card_eq_fintype_card, FiniteField.pow_card]
  ne_id heq := by
    classical
    let _ : Fintype E := Fintype.ofFinite E
    have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hq
    let g : E[X] := X ^ q - X
    have hg0 : g ≠ 0 := Polynomial.X_pow_sub_X_ne_zero (by omega)
    have hgdeg : g.natDegree = q := Polynomial.natDegree_X_pow_sub_X (by omega)
    have hcard_le : Fintype.card E ≤ g.natDegree := by
      have hsub : (Finset.univ : Finset E) ⊆ g.roots.toFinset := by
        intro x _
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hg0, Polynomial.IsRoot.def]
        have hx := DFunLike.congr_fun heq x
        rw [hσ, RingHom.id_apply] at hx
        simp [g, hx]
      calc
        Fintype.card E = (Finset.univ : Finset E).card := rfl
        _ ≤ g.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ g.roots.card := Multiset.toFinset_card_le _
        _ ≤ g.natDegree := Polynomial.card_roots' g
    rw [hgdeg, ← Nat.card_eq_fintype_card, hq] at hcard_le
    nlinarith

private lemma natCard_eqLocusField_of_natCard_eq_sq {E : Type*} [Field E] [Finite E] {q : ℕ}
    (hq : Nat.card E = q ^ 2) {σ : E →+* E} [IsQuadraticInvolution σ] :
    Nat.card (σ.eqLocusField (RingHom.id E)) = q := by
  have hsq : Nat.card (σ.eqLocusField (RingHom.id E)) ^ 2 = q ^ 2 :=
    (IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq (σ := σ)).symm.trans hq
  exact Nat.pow_left_inj (by decide) |>.mp hsq

private noncomputable def polyOfLowerCoeffs {E : Type*} [Semiring E] (t : ℕ) (a : Fin t → E) :
    E[X] :=
  X ^ t + ∑ i : Fin t, monomial i.val (a i)

private lemma natDegree_sum_monomial_lt {E : Type*} [Semiring E] (t : ℕ) (a : Fin t → E) :
    (∑ i : Fin t, monomial i.val (a i)).degree < (t : WithBot ℕ) := by
  by_cases ht : t = 0
  · subst ht
    simp
  · refine (Polynomial.degree_sum_le Finset.univ
        (fun i : Fin t ↦ monomial i.val (a i))).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe t)).mpr fun i _ ↦ ?_
    exact (Polynomial.degree_monomial_le i.val (a i)).trans_lt (WithBot.coe_lt_coe.mpr i.isLt)

private lemma monic_polyOfLowerCoeffs {E : Type*} [Semiring E] [Nontrivial E]
    (t : ℕ) (a : Fin t → E) :
    (polyOfLowerCoeffs t a).Monic := by
  rw [polyOfLowerCoeffs]
  exact (monic_X_pow t).add_of_left
    (by simpa only [degree_X_pow] using natDegree_sum_monomial_lt t a)

private lemma natDegree_polyOfLowerCoeffs {E : Type*} [Semiring E] [Nontrivial E]
    (t : ℕ) (a : Fin t → E) :
    (polyOfLowerCoeffs t a).natDegree = t := by
  apply natDegree_eq_of_degree_eq_some
  rw [polyOfLowerCoeffs, degree_add_eq_left_of_degree_lt]
  · simp
  · simpa only [degree_X_pow] using natDegree_sum_monomial_lt t a

private lemma coeff_finset_sum {E ι : Type*} [Semiring E] (s : Finset ι) (f : ι → E[X]) (j : ℕ) :
    (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j :=
  finsetSum_coeff s f j

private lemma coeff_polyOfLowerCoeffs {E : Type*} [Semiring E] (t : ℕ) (a : Fin t → E) (j : ℕ) :
    (polyOfLowerCoeffs t a).coeff j =
      if hj : j < t then a ⟨j, hj⟩ else if j = t then 1 else 0 := by
  rw [polyOfLowerCoeffs, coeff_add, coeff_X_pow, coeff_finset_sum]
  simp_rw [coeff_monomial_apply]
  by_cases hj : j < t
  · rw [dite_eq_left hj, ite_eq_right (Nat.ne_of_lt hj), zero_add,
      Finset.sum_eq_single ⟨j, hj⟩ (fun i _ hne ↦ ite_eq_right (fun h ↦ hne (Fin.ext h.symm)))
        (fun hmem ↦ (hmem (Finset.mem_univ _)).elim),
      ite_eq_left rfl]
  · rw [dite_eq_right hj, Finset.sum_eq_zero (fun i _ ↦ ite_eq_right (by omega)), add_zero]

private lemma eq_polyOfLowerCoeffs_of_monic {E : Type*} [Semiring E]
    {t : ℕ} {f : E[X]} (hm : f.Monic) (hd : f.natDegree = t) :
    f = polyOfLowerCoeffs t (fun i : Fin t ↦ f.coeff i.val) := by
  ext j
  rw [coeff_polyOfLowerCoeffs]
  split_ifs with hj1 hj2
  · rfl
  · subst hj2
    rw [← hd, ← leadingCoeff, hm.leadingCoeff]
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

private lemma isConjSelfDual_polyOfLowerCoeffs_iff {E : Type*} [Field E] [Finite E] {q : ℕ}
    (hq : Nat.card E = q ^ 2) {σ : E →+* E} (hσ : ∀ a : E, σ a = a ^ q)
    {t : ℕ} (ht : 0 < t) (a : Fin t → E) :
    (polyOfLowerCoeffs t a).IsConjSelfDual σ ↔
      a ⟨0, ht⟩ ^ (q + 1) = 1 ∧
        ∀ i : Fin t, (hi1 : 1 ≤ i.val) →
          a ⟨t - i.val, Nat.sub_lt ht (Nat.lt_of_lt_of_le Nat.zero_lt_one hi1)⟩ =
            a ⟨0, ht⟩ * (a i) ^ q := by
  have hσ_qi : IsQuadraticInvolution σ := isQuadraticInvolution_of_apply_eq_pow hq hσ
  have hσ_invol : Function.Involutive σ := hσ_qi.involutive
  clear hq hσ_qi
  set f := polyOfLowerCoeffs t a
  have hf_deg : f.natDegree = t := natDegree_polyOfLowerCoeffs t a
  have hf_coeff (j : ℕ) : f.coeff j =
      if hj : j < t then a ⟨j, hj⟩ else if j = t then 1 else 0 :=
    coeff_polyOfLowerCoeffs t a j
  refine ⟨fun ⟨c, _, heq⟩ ↦ ?_, fun ⟨ha0, hsym⟩ ↦ ?_⟩
  · have hc0 := congrArg (fun p : E[X] ↦ p.coeff 0) heq
    rw [coeff_mapReverse, hf_deg, ite_eq_left (Nat.zero_le t), Nat.sub_zero, hf_coeff t,
      dite_eq_right (lt_irrefl t), ite_eq_left rfl, map_one, coeff_C_mul,
      hf_coeff 0, dite_eq_left ht] at hc0
    have hct := congrArg (fun p : E[X] ↦ p.coeff t) heq
    rw [coeff_mapReverse, hf_deg, ite_eq_left le_rfl, Nat.sub_self, hf_coeff 0,
      dite_eq_left ht, hσ, coeff_C_mul, hf_coeff t,
      dite_eq_right (lt_irrefl t), ite_eq_left rfl, mul_one] at hct
    have ha0_pow : a ⟨0, ht⟩ ^ (q + 1) = 1 := by rw [pow_succ, hct, ← hc0]
    refine ⟨ha0_pow, fun i hi1 ↦ ?_⟩
    have hci := congrArg (fun p : E[X] ↦ p.coeff i.val) heq
    rw [coeff_mapReverse, hf_deg, ite_eq_left (Nat.le_of_lt i.isLt), hf_coeff (t - i.val),
      dite_eq_left (Nat.sub_lt ht (Nat.lt_of_lt_of_le Nat.zero_lt_one hi1)), coeff_C_mul,
      hf_coeff i.val, dite_eq_left i.isLt, ← hct, ← hσ] at hci
    have hmap := congrArg σ hci
    rw [hσ_invol _, map_mul, hσ_invol _, hσ (a i)] at hmap
    exact hmap
  · have ha0_ne : a ⟨0, ht⟩ ≠ 0 :=
      fun h0 ↦ by rw [h0, zero_pow (Nat.succ_ne_zero q)] at ha0; exact zero_ne_one ha0
    refine ⟨a ⟨0, ht⟩ ^ q, pow_ne_zero q ha0_ne, ?_⟩
    ext j
    rw [coeff_mapReverse, hf_deg, coeff_C_mul]
    by_cases hj : j ≤ t
    · rw [ite_eq_left hj, hf_coeff (t - j), hf_coeff j]
      rcases eq_or_ne j 0 with rfl | hj0
      · rw [Nat.sub_zero, dite_eq_right (lt_irrefl t), ite_eq_left rfl,
          dite_eq_left ht, map_one, ← pow_succ, ha0]
      · rcases eq_or_ne j t with hjt | hjt
        · rw [hjt, Nat.sub_self, dite_eq_left ht,
            dite_eq_right (lt_irrefl t), ite_eq_left rfl, hσ, mul_one]
        · have hj_lt : j < t := Nat.lt_of_le_of_ne hj hjt
          have htj_lt : t - j < t := Nat.sub_lt ht (Nat.pos_of_ne_zero hj0)
          rw [dite_eq_left htj_lt, dite_eq_left hj_lt]
          have hrel := hsym ⟨j, hj_lt⟩ (Nat.pos_of_ne_zero hj0)
          have hmap := congrArg σ hrel
          rw [hσ _, map_mul, hσ _, ← hσ (a ⟨j, hj_lt⟩), hσ_invol _] at hmap
          rw [hσ]
          exact hmap
    · have hgt : t < j := Nat.not_le.mp hj
      rw [ite_eq_right hj, hf_coeff j, dite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt hgt)),
        ite_eq_right (Nat.ne_of_gt hgt), mul_zero]

/-- Over a finite field $E$ of cardinality $|E| = q^2$ with $q$-power Frobenius $\sigma(a) = a^q$,
the set of monic $\sigma$-self-dual polynomials of degree $t$ in $E[X]$ has cardinality $1$ if
$t = 0$, and $(q + 1) q^{t - 1}$ if $t \ge 1$. -/
theorem natCard_monicConjSelfDualSet {E : Type*} [Field E] [Finite E] {q : ℕ}
    (hq : Nat.card E = q ^ 2) {σ : E →+* E} (hσ : ∀ a : E, σ a = a ^ q) (t : ℕ) :
    Nat.card (monicConjSelfDualSet E σ t) = if t = 0 then 1 else (q + 1) * q ^ (t - 1) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [ite_eq_left rfl]
    have hequiv : monicConjSelfDualSet E σ 0 ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ ⟨1, monic_one, natDegree_one,
          ⟨1, one_ne_zero, by rw [← C_1, mapReverse_C, map_one, C_1, mul_one]⟩⟩
        left_inv := fun x ↦ by
          obtain ⟨f, hf_monic, hf_deg, _⟩ := x
          apply Subtype.ext
          change (1 : E[X]) = f
          rw [eq_C_of_natDegree_eq_zero hf_deg]
          have hc0 : f.coeff 0 = 1 := by rw [← hf_deg, ← leadingCoeff, hf_monic.leadingCoeff]
          rw [hc0, C_1]
        right_inv := fun () ↦ rfl }
    rw [Nat.card_congr hequiv, Nat.card_unique]
  · rw [ite_eq_right ht0]
    have ht : 0 < t := Nat.pos_of_ne_zero ht0
    have hσ_qi : IsQuadraticInvolution σ := isQuadraticInvolution_of_apply_eq_pow hq hσ
    have hσ_invol : Function.Involutive σ := hσ_qi.involutive
    have hqq (y : E) : y ^ (q * q) = y := by rw [pow_mul, ← hσ, ← hσ, hσ_invol y]
    have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hq
    have hcard_mu : Nat.card {x : E // x ^ (q + 1) = 1} = q + 1 :=
      natCard_pow_eq_one_of_dvd (add_one_dvd_natCard_sub_one_of_natCard_eq_sq hq)
    have hcard_fix : Nat.card (σ.eqLocusField (RingHom.id E)) = q :=
      natCard_eqLocusField_of_natCard_eq_sq hq (σ := σ)
    let Coeffs := {a : Fin t → E // a ⟨0, ht⟩ ^ (q + 1) = 1 ∧
      ∀ i : Fin t, (hi1 : 1 ≤ i.val) →
        a ⟨t - i.val, Nat.sub_lt ht (Nat.lt_of_lt_of_le Nat.zero_lt_one hi1)⟩ =
          a ⟨0, ht⟩ * (a i) ^ q}
    have hpoly_equiv : monicConjSelfDualSet E σ t ≃ Coeffs :=
      { toFun := fun ⟨f, hf_monic, hf_deg, hf_sd⟩ ↦
          ⟨fun i : Fin t ↦ f.coeff i.val,
            (isConjSelfDual_polyOfLowerCoeffs_iff hq hσ ht _).mp
              ((eq_polyOfLowerCoeffs_of_monic hf_monic hf_deg) ▸ hf_sd)⟩
        invFun := fun ⟨a, ha⟩ ↦
          ⟨polyOfLowerCoeffs t a, monic_polyOfLowerCoeffs t a, natDegree_polyOfLowerCoeffs t a,
            (isConjSelfDual_polyOfLowerCoeffs_iff hq hσ ht a).mpr ha⟩
        left_inv := fun ⟨f, hf_monic, hf_deg, _⟩ ↦
          Subtype.ext (eq_polyOfLowerCoeffs_of_monic hf_monic hf_deg).symm
        right_inv := fun ⟨a, _⟩ ↦
          Subtype.ext (funext fun i ↦ by
            dsimp only
            rw [coeff_polyOfLowerCoeffs, dite_eq_left i.isLt]) }
    rw [Nat.card_congr hpoly_equiv]
    have hilbert : ∀ a₀ : E, a₀ ^ (q + 1) = 1 → ∃ v : E, v ≠ 0 ∧ a₀ * v ^ q = v :=
      fun a₀ ha₀ ↦ by
        have hnorm : σ.relNorm hσ_invol a₀ = 1 := by
          ext
          rw [RingHom.coe_relNorm_apply, OneMemClass.coe_one, hσ, mul_comm, ← pow_succ]
          exact ha₀
        obtain ⟨u, hu⟩ := (IsQuadraticInvolution.relNorm_eq_one_iff (σ := σ) a₀).mp hnorm
        rw [hcard_fix] at hu
        refine ⟨(u : E)⁻¹, inv_ne_zero u.ne_zero, ?_⟩
        have huq : (u : E) ^ q = a₀ * (u : E) := by
          calc
            (u : E) ^ q = (u : E) ^ (q - 1 + 1) := by congr 1; omega
            _ = (u : E) ^ (q - 1) * (u : E) := pow_succ (u : E) (q - 1)
            _ = a₀ * (u : E) := by rw [hu]
        have ha₀_ne : a₀ ≠ 0 :=
          fun h0 ↦ by rw [h0, zero_pow (Nat.succ_ne_zero q)] at ha₀; exact zero_ne_one ha₀
        rw [inv_pow, huq, mul_inv, ← mul_assoc, mul_inv_cancel₀ ha₀_ne, one_mul]
    rcases Nat.even_or_odd t with ⟨m, htm⟩ | ⟨m, htm⟩
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      subst htm
      let witness : {x : E // x ^ (q + 1) = 1} → E :=
          fun x ↦ Classical.choose (hilbert x.val x.property)
      have hwit_ne (x : {x : E // x ^ (q + 1) = 1}) : witness x ≠ 0 :=
        (Classical.choose_spec (hilbert x.val x.property)).1
      have hwit_eq (x : {x : E // x ^ (q + 1) = 1}) : x.val * (witness x) ^ q = witness x :=
        (Classical.choose_spec (hilbert x.val x.property)).2
      let Target := {x : E // x ^ (q + 1) = 1} × (Fin k → E) × σ.eqLocusField (RingHom.id E)
      have hev_even : Coeffs ≃ Target :=
        { toFun := fun ⟨a, ha0, hsym⟩ ↦
            ⟨⟨a ⟨0, ht⟩, ha0⟩,
              fun j : Fin k ↦ a ⟨j.val + 1, by omega⟩,
              ⟨(witness ⟨a ⟨0, ht⟩, ha0⟩)⁻¹ * a ⟨k + 1, by omega⟩, by
                rw [RingHom.mem_eqLocusField, RingHom.id_apply, map_mul, map_inv₀, hσ, hσ]
                have hmid := hsym ⟨k + 1, by omega⟩ (by dsimp only; omega)
                have hidx : (⟨k + 1 + (k + 1) - (k + 1), by omega⟩ : Fin (k + 1 + (k + 1))) =
                    ⟨k + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [hidx] at hmid
                have hv := hwit_eq ⟨a ⟨0, ht⟩, ha0⟩
                have ha0_ne : a ⟨0, ht⟩ ≠ 0 :=
                  fun h0 ↦ by rw [h0, zero_pow (Nat.succ_ne_zero q)] at ha0; exact zero_ne_one ha0
                calc
                  ((witness ⟨a ⟨0, ht⟩, ha0⟩) ^ q)⁻¹ * (a ⟨k + 1, by omega⟩) ^ q
                    = (a ⟨0, ht⟩ * (witness ⟨a ⟨0, ht⟩, ha0⟩) ^ q)⁻¹ *
                        (a ⟨0, ht⟩ * (a ⟨k + 1, by omega⟩) ^ q) := by
                        rw [mul_inv, mul_comm (a ⟨0, ht⟩)⁻¹ _, mul_assoc,
                          inv_mul_cancel_left₀ ha0_ne]
                  _ = (witness ⟨a ⟨0, ht⟩, ha0⟩)⁻¹ * a ⟨k + 1, by omega⟩ := by rw [hv, ← hmid]⟩⟩
          invFun := fun ⟨x, b, z⟩ ↦
            ⟨fun i : Fin (k + 1 + (k + 1)) ↦
              if h0 : i.val = 0 then x.val
              else if hk : i.val ≤ k then b ⟨i.val - 1, by omega⟩
              else if hmid : i.val = k + 1 then witness x * (z : E)
              else x.val * (b ⟨2 * k + 1 - i.val, by omega⟩) ^ q,
              by
                refine ⟨by simpa using x.property, fun ⟨i, hi_lt⟩ hi1 ↦ ?_⟩
                dsimp only at hi1
                simp only [Nat.ne_of_gt hi1, ↓reduceDIte]
                by_cases hk : i ≤ k
                · have hti1 : k + 1 + (k + 1) - i ≠ 0 := by omega
                  have hti2 : ¬ (k + 1 + (k + 1) - i ≤ k) := by omega
                  have hti3 : k + 1 + (k + 1) - i ≠ k + 1 := by omega
                  rw [dite_eq_left hk, dite_eq_right hti1, dite_eq_right hti2, dite_eq_right hti3]
                  congr 3
                  exact Fin.ext (by dsimp only; omega)
                · by_cases hmid : i = k + 1
                  · have hti1 : k + 1 + (k + 1) - i ≠ 0 := by omega
                    have hti2 : ¬ (k + 1 + (k + 1) - i ≤ k) := by omega
                    have hti3 : k + 1 + (k + 1) - i = k + 1 := by omega
                    rw [dite_eq_right hk, dite_eq_left hmid, dite_eq_right hti1,
                      dite_eq_right hti2, dite_eq_left hti3, mul_pow, ← hσ (z : E), z.property,
                      RingHom.id_apply, ← mul_assoc, hwit_eq x]
                  · have hti1 : k + 1 + (k + 1) - i ≠ 0 := by omega
                    have hti2 : k + 1 + (k + 1) - i ≤ k := by omega
                    rw [dite_eq_right hk, dite_eq_right hmid, dite_eq_right hti1,
                      dite_eq_left hti2]
                    have hidx : (⟨k + 1 + (k + 1) - i - 1, by omega⟩ : Fin k) =
                        ⟨2 * k + 1 - i, by omega⟩ := Fin.ext (by dsimp only; omega)
                    rw [hidx, mul_pow, ← pow_mul, hqq, ← mul_assoc, mul_comm (x.val : E) _,
                      ← pow_succ, x.property, one_mul]⟩
          left_inv := fun ⟨a, ha0, hsym⟩ ↦ by
            apply Subtype.ext
            funext ⟨i, hi_lt⟩
            dsimp only
            split_ifs with h0 hk hmid
            · exact congrArg a (Fin.ext h0.symm)
            · exact congrArg a (Fin.ext (by dsimp only; omega))
            · rw [mul_inv_cancel_left₀ (hwit_ne ⟨a ⟨0, ht⟩, ha0⟩)]
              exact congrArg a (Fin.ext hmid.symm)
            · exact (hsym ⟨2 * k + 1 - i + 1, by omega⟩ (by dsimp only; omega)).symm.trans
                (congrArg a (Fin.ext (by dsimp only; omega)))
          right_inv := fun ⟨⟨x, hx⟩, b, z⟩ ↦ by
            ext
            · simp
            · simp
            · simp [inv_mul_cancel_left₀ (hwit_ne ⟨x, hx⟩)] }
      rw [Nat.card_congr hev_even, Nat.card_prod, Nat.card_prod, hcard_mu, hcard_fix,
        Nat.card_fun, Nat.card_fin, hq]
      have hexp : (q ^ 2) ^ k * q = q ^ (k + 1 + (k + 1) - 1) := by
        rw [← pow_mul, ← pow_succ]
        congr 1
        omega
      rw [hexp]
    · subst htm
      let Target := {x : E // x ^ (q + 1) = 1} × (Fin m → E)
      have hev_odd : Coeffs ≃ Target :=
        { toFun := fun ⟨a, ha0, _⟩ ↦
            ⟨⟨a ⟨0, ht⟩, ha0⟩, fun j : Fin m ↦ a ⟨j.val + 1, by omega⟩⟩
          invFun := fun ⟨x, b⟩ ↦
            ⟨fun i : Fin (2 * m + 1) ↦
              if h0 : i.val = 0 then x.val
              else if hm : i.val ≤ m then b ⟨i.val - 1, by omega⟩
              else x.val * (b ⟨2 * m - i.val, by omega⟩) ^ q,
              by
                refine ⟨by simpa using x.property, fun ⟨i, hi_lt⟩ hi1 ↦ ?_⟩
                dsimp only at hi1
                simp only [Nat.ne_of_gt hi1, ↓reduceDIte]
                by_cases hm : i ≤ m
                · have hti1 : 2 * m + 1 - i ≠ 0 := by omega
                  have hti2 : ¬ (2 * m + 1 - i ≤ m) := by omega
                  rw [dite_eq_left hm, dite_eq_right hti1, dite_eq_right hti2]
                  congr 3
                  exact Fin.ext (by dsimp only; omega)
                · have hti1 : 2 * m + 1 - i ≠ 0 := by omega
                  have hti2 : 2 * m + 1 - i ≤ m := by omega
                  rw [dite_eq_right hm, dite_eq_right hti1, dite_eq_left hti2]
                  have hidx : (⟨2 * m + 1 - i - 1, by omega⟩ : Fin m) =
                      ⟨2 * m - i, by omega⟩ := Fin.ext (by dsimp only; omega)
                  rw [hidx, mul_pow, ← pow_mul, hqq, ← mul_assoc, mul_comm (x.val : E) _,
                    ← pow_succ, x.property, one_mul]⟩
          left_inv := fun ⟨a, ha0, hsym⟩ ↦ by
            apply Subtype.ext
            funext ⟨i, hi_lt⟩
            dsimp only
            split_ifs with h0 hm
            · exact congrArg a (Fin.ext h0.symm)
            · exact congrArg a (Fin.ext (by dsimp only; omega))
            · exact (hsym ⟨2 * m - i + 1, by omega⟩ (by dsimp only; omega)).symm.trans
                (congrArg a (Fin.ext (by dsimp only; omega)))
          right_inv := fun ⟨⟨x, hx⟩, b⟩ ↦ by
            ext
            · simp
            · simp }
      rw [Nat.card_congr hev_odd, Nat.card_prod, hcard_mu, Nat.card_fun, Nat.card_fin, hq,
        ← pow_mul]
      congr 1

/-- Over a finite field $E$ of cardinality $|E| = q^2$ with $\sigma(a) = a^q$, for any finite subset
$Y \subseteq \mu_{q + 1}(E)$, the number of monic $\sigma$-self-dual polynomials of degree $t$
divisible by $\prod_{y \in Y} (X - y)$ equals $|\mathcal{M}_{t - |Y|}|$ if $|Y| \le t$, and $0$ if
$|Y| > t$. -/
theorem natCard_monicConjSelfDualSet_dvd {E : Type*} [Field E] {q : ℕ}
    (_hq : Nat.card E = q ^ 2) {σ : E →+* E} (hσ : ∀ a : E, σ a = a ^ q) (t : ℕ)
    {Y : Finset E} (hY : ∀ y ∈ Y, y ^ (q + 1) = 1) :
    Nat.card {f : E[X] // f ∈ monicConjSelfDualSet E σ t ∧ (∏ y ∈ Y, (X - C y)) ∣ f} =
      if #Y ≤ t then Nat.card (monicConjSelfDualSet E σ (t - #Y)) else 0 := by
  let P : E[X] := ∏ y ∈ Y, (X - C y)
  have hP_monic : P.Monic := monic_prod_of_monic _ _ fun y _ ↦ monic_X_sub_C y
  have hP_deg : P.natDegree = #Y := by
    rw [natDegree_prod_of_monic _ _ fun y _ ↦ monic_X_sub_C y]
    simp
  have hP_sd : P.IsConjSelfDual σ :=
    Polynomial.isConjSelfDual_prod_X_sub_C Y fun y hy ↦ by
      rw [hσ, mul_comm, ← pow_succ]
      exact hY y hy
  by_cases hle : #Y ≤ t
  · rw [ite_eq_left hle]
    rcases hP_sd with ⟨cP, hcP, hPrev⟩
    have hCP_ne : C cP * P ≠ 0 := mul_ne_zero (C_ne_zero.mpr hcP) hP_monic.ne_zero
    have hequiv : monicConjSelfDualSet E σ (t - #Y) ≃
        {f : E[X] // f ∈ monicConjSelfDualSet E σ t ∧ P ∣ f} :=
      { toFun := fun ⟨Q, hQ_monic, hQ_deg, hQ_sd⟩ ↦
          ⟨P * Q,
            ⟨hP_monic.mul hQ_monic,
              by rw [natDegree_mul hP_monic.ne_zero hQ_monic.ne_zero, hP_deg, hQ_deg]; omega,
              Polynomial.IsConjSelfDual.mul ⟨cP, hcP, hPrev⟩ hQ_sd⟩,
            dvd_mul_right P Q⟩
        invFun := fun ⟨f, ⟨hf_monic, hf_deg, hf_sd⟩, hdvd⟩ ↦ by
          classical
          let Q : E[X] := Classical.choose hdvd
          have hfQ : f = P * Q := Classical.choose_spec hdvd
          have hQ_ne0 : Q ≠ 0 := fun h0 ↦ hf_monic.ne_zero (by rw [hfQ, h0, mul_zero])
          have hQ_monic : Q.Monic := by
            have hl := hf_monic.leadingCoeff
            rw [hfQ, leadingCoeff_mul, hP_monic.leadingCoeff, one_mul] at hl
            exact hl
          have hQ_deg : Q.natDegree = t - #Y := by
            rw [hfQ, natDegree_mul hP_monic.ne_zero hQ_ne0, hP_deg] at hf_deg
            omega
          have hQ_sd : Q.IsConjSelfDual σ := by
            obtain ⟨c, hc, hfrev⟩ := hf_sd
            refine ⟨c * cP⁻¹, mul_ne_zero hc (inv_ne_zero hcP), ?_⟩
            apply mul_left_cancel₀ hCP_ne
            calc
              (C cP * P) * Q.mapReverse σ
                = P.mapReverse σ * Q.mapReverse σ := by rw [hPrev]
              _ = (P * Q).mapReverse σ := (mapReverse_mul σ P Q).symm
              _ = f.mapReverse σ := by rw [← hfQ]
              _ = C c * (P * Q) := by rw [hfrev, hfQ]
              _ = (C cP * P) * (C (c * cP⁻¹) * Q) := by
                  have hc_eq : c = cP * (c * cP⁻¹) := by
                    rw [mul_comm cP _, mul_assoc, inv_mul_cancel₀ hcP, mul_one]
                  calc
                    C c * (P * Q) = C (cP * (c * cP⁻¹)) * (P * Q) := by rw [← hc_eq]
                    _ = (C cP * C (c * cP⁻¹)) * (P * Q) := by rw [C_mul]
                    _ = C cP * P * (C (c * cP⁻¹) * Q) := by ring
          exact ⟨Q, hQ_monic, hQ_deg, hQ_sd⟩
        left_inv := fun ⟨Q, _, _, _⟩ ↦ by
          apply Subtype.ext
          exact mul_left_cancel₀ hP_monic.ne_zero (Classical.choose_spec (dvd_mul_right P Q)).symm
        right_inv := fun ⟨f, _, hdvd⟩ ↦
          Subtype.ext (Classical.choose_spec hdvd).symm }
    exact Nat.card_congr hequiv.symm
  · rw [ite_eq_right hle]
    have hempty : IsEmpty {f : E[X] // f ∈ monicConjSelfDualSet E σ t ∧ P ∣ f} :=
      ⟨fun ⟨f, ⟨hf_monic, hf_deg, _⟩, hdvd⟩ ↦ by
        have hdeg_le : P.natDegree ≤ f.natDegree := natDegree_le_of_dvd hdvd hf_monic.ne_zero
        omega⟩
    exact Nat.card_of_isEmpty

end SelfDualCount

/-! ### 3. Zieve's Self-Dual Permutation Criterion and Binomial Specialization -/

section ZieveSelfDual

private lemma bijOn_of_mapsTo_of_injOn_of_finite {α : Type*} [Finite α] {s : Set α} {f : α → α}
    (hmaps : Set.MapsTo f s s) (hinj : Set.InjOn f s) :
    Set.BijOn f s s := by
  let g : s → s := fun x ↦ ⟨f x.val, hmaps x.property⟩
  have hg_inj : Function.Injective g := fun x₁ x₂ hgx ↦
    Subtype.ext (hinj x₁.property x₂.property (congrArg Subtype.val hgx))
  have hg_bij : Function.Bijective g := Finite.injective_iff_bijective.mp hg_inj
  refine ⟨hmaps, hinj, fun y hy ↦ ?_⟩
  obtain ⟨⟨x, hx⟩, hxy⟩ := hg_bij.2 ⟨y, hy⟩
  exact ⟨x, hx, congrArg Subtype.val hxy⟩

private lemma injOn_zpow_pow_eq_one_iff_gcd_eq_one {F : Type*} [Field F] [Finite F] {s : ℕ}
    (hs : s ∣ Nat.card F - 1) (n : ℤ) :
    Set.InjOn (fun u : F ↦ u ^ n) {u : F | u ^ s = 1} ↔ Int.gcd n s = 1 := by
  have hs_pos : 0 < s := pos_of_dvd_natCard_sub_one hs
  refine ⟨fun hinj ↦ ?_, fun hcop u₁ hu₁ u₂ hu₂ hpow ↦ ?_⟩
  · obtain ⟨ζ, hζ⟩ := TauCeti.exists_isPrimitiveRoot_of_dvd_natCard_sub_one hs
    set g := Int.gcd n s
    have hg_pos : 0 < g := Int.gcd_pos_of_ne_zero_right n (by omega)
    have hg_dvd_s : g ∣ s := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right n s)
    let u : F := ζ ^ (s / g)
    have hu_mem : u ∈ {x : F | x ^ s = 1} := by
      dsimp only [u]
      rw [Set.mem_ofPred_eq, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have hu_n : u ^ n = (1 : F) ^ n := by
      rcases Int.gcd_dvd_left n s with ⟨q, hq⟩
      dsimp only [u]
      rw [hq, zpow_mul, zpow_natCast, ← pow_mul, Nat.div_mul_cancel hg_dvd_s, hζ.pow_eq_one,
        one_zpow, one_zpow]
    have hu1 : ζ ^ (s / g) = 1 := hinj hu_mem (by simp) hu_n
    have hs_dvd_div : s ∣ s / g := hζ.dvd_of_pow_eq_one (s / g) hu1
    have hsg_pos : 0 < s / g := Nat.div_pos (Nat.le_of_dvd hs_pos hg_dvd_s) hg_pos
    have hle : s ≤ s / g := Nat.le_of_dvd hsg_pos hs_dvd_div
    have hmul_eq : s / g * g = s := Nat.div_mul_cancel hg_dvd_s
    by_contra hg_ne1
    have hlt : s / g * 1 < s / g * g := Nat.mul_lt_mul_of_pos_left (by omega) hsg_pos
    omega
  · dsimp only at hpow
    have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ zero_notMem_pow_eq_one hs (h0 ▸ hu₁)
    have hu₂_ne : u₂ ≠ 0 := fun h0 ↦ zero_notMem_pow_eq_one hs (h0 ▸ hu₂)
    let w : Fˣ := Units.mk0 u₁ hu₁_ne * (Units.mk0 u₂ hu₂_ne)⁻¹
    have hw_n : w ^ n = 1 := by
      apply Units.ext
      rw [Units.val_zpow_eq_zpow_val, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0,
        Units.val_mk0, mul_zpow, inv_zpow, hpow, mul_inv_cancel₀ (zpow_ne_zero n hu₂_ne),
        Units.val_one]
    have hw_s : w ^ (s : ℤ) = 1 := by
      rw [zpow_natCast]
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0,
        Units.val_mk0, mul_pow, inv_pow, hu₁, hu₂, inv_one, mul_one, Units.val_one]
    have hbez := Int.gcd_eq_gcd_ab n s
    rw [hcop, Nat.cast_one] at hbez
    have hw1 : w = 1 := by
      calc
        w = w ^ (1 : ℤ) := (zpow_one w).symm
        _ = w ^ (n * Int.gcdA n s + (s : ℤ) * Int.gcdB n s) := by rw [← hbez]
        _ = (w ^ n) ^ Int.gcdA n s * (w ^ (s : ℤ)) ^ Int.gcdB n s := by
          rw [zpow_add, zpow_mul, zpow_mul]
        _ = 1 := by rw [hw_n, hw_s, one_zpow, one_zpow, mul_one]
    have hval : u₁ * u₂⁻¹ = 1 := by simpa [w] using congrArg Units.val hw1
    exact mul_inv_eq_one₀ hu₂_ne |>.mp hval

/-- **Zieve's self-dual permutation criterion**: over a finite field $E$ of cardinality $|E| = q^2$
with $\sigma(a) = a^q$, for $r > 0$ and a nonzero $\sigma$-self-dual polynomial $h \in E[X]$
coprime to $X^{q + 1} - 1$, the polynomial $X^r h(X^{q - 1})$ permutes $E$ if and only if
$\gcd(r, q - 1) = 1$ and $\gcd(r - \deg h, q + 1) = 1$. -/
theorem isPermutation_X_pow_mul_comp_X_pow_sub_one_of_isConjSelfDual_iff
    {E : Type*} [Field E] [Finite E] {q : ℕ} (hq : Nat.card E = q ^ 2)
    {σ : E →+* E} (hσ : ∀ a : E, σ a = a ^ q) {r : ℕ} (hr : 0 < r)
    {h : E[X]} (hh0 : h ≠ 0) (hsd : h.IsConjSelfDual σ)
    (hcop : IsCoprime h (X ^ (q + 1) - 1)) :
    (X ^ r * h.comp (X ^ (q - 1))).IsPermutation ↔
      Nat.Coprime r (q - 1) ∧ Int.gcd ((r : ℤ) - (h.natDegree : ℤ)) (q + 1) = 1 := by
  let _ : IsQuadraticInvolution σ := isQuadraticInvolution_of_apply_eq_pow hq hσ
  have hσ_invol : Function.Involutive σ := IsQuadraticInvolution.involutive (σ := σ)
  have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hq
  have hdvd : q + 1 ∣ Nat.card E - 1 := add_one_dvd_natCard_sub_one_of_natCard_eq_sq hq
  obtain ⟨c, hc, hrev⟩ := hsd
  have hc_norm : c * σ c = 1 :=
    Polynomial.IsConjSelfDual.norm_unit_eq_one hσ_invol hh0 hc hrev
  have hc_pow : c ^ (q + 1) = 1 := by
    rw [pow_succ, mul_comm, ← hσ]
    exact hc_norm
  have hh_ne : ∀ x : E, x ^ (q + 1) = 1 → h.eval x ≠ 0 :=
    (isCoprime_X_pow_sub_one_iff hdvd).mp hcop
  rw [isPermutation_X_pow_mul_comp_X_pow_sub_one_iff hq hr h]
  refine and_congr_right fun _ ↦ ?_
  set S : Set E := {x : E | x ^ (q + 1) = 1}
  set n : ℤ := (r : ℤ) - (h.natDegree : ℤ)
  have hformula : ∀ x ∈ S, x ^ r * (h.eval x) ^ (q - 1) = c * x ^ n := by
    intro x hx
    have hx0 : x ≠ 0 := fun h0 ↦ zero_notMem_pow_eq_one hdvd (h0 ▸ hx)
    have hx_norm : x * σ x = 1 := by
      rw [hσ, mul_comm, ← pow_succ]
      exact hx
    have hev := congrArg (eval x) hrev
    rw [eval_mapReverse_of_mul_map_eq_one σ h hx_norm, hσ, eval_mul, eval_C] at hev
    have hden_ne : x ^ h.natDegree * h.eval x ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hx0) (hh_ne x hx)
    have hx_pow : x ^ r = x ^ n * x ^ h.natDegree := by
      rw [← zpow_natCast x r, ← zpow_natCast x h.natDegree, ← zpow_add₀ hx0, sub_add_cancel]
    apply mul_right_cancel₀ hden_ne
    calc
      (x ^ r * (h.eval x) ^ (q - 1)) * (x ^ h.natDegree * h.eval x)
        = x ^ r * (x ^ h.natDegree * ((h.eval x) ^ (q - 1) * h.eval x)) := by ring
      _ = x ^ r * (x ^ h.natDegree * (h.eval x) ^ q) := by
          rw [← pow_succ, show q - 1 + 1 = q by omega]
      _ = x ^ r * (c * h.eval x) := by rw [hev]
      _ = (x ^ n * x ^ h.natDegree) * (c * h.eval x) := by rw [hx_pow]
      _ = (c * x ^ n) * (x ^ h.natDegree * h.eval x) := by ring
  have hbij_congr :
      Set.BijOn (fun x : E ↦ x ^ r * (h.eval x) ^ (q - 1)) S S ↔
        Set.BijOn (fun x : E ↦ c * x ^ n) S S := by
    refine ⟨fun hb ↦ ⟨fun x hx ↦ ?_, fun x₁ hx₁ x₂ hx₂ heq ↦ ?_, fun y hy ↦ ?_⟩,
      fun hb ↦ ⟨fun x hx ↦ ?_, fun x₁ hx₁ x₂ hx₂ heq ↦ ?_, fun y hy ↦ ?_⟩⟩
    · have hm := hb.mapsTo hx
      dsimp only at hm ⊢
      rwa [← hformula x hx]
    · apply hb.injOn hx₁ hx₂
      dsimp only at heq ⊢
      rw [hformula x₁ hx₁, hformula x₂ hx₂, heq]
    · obtain ⟨x, hx, hxy⟩ := hb.surjOn hy
      refine ⟨x, hx, ?_⟩
      dsimp only at hxy ⊢
      rw [← hformula x hx, hxy]
    · have hm := hb.mapsTo hx
      dsimp only at hm ⊢
      rwa [hformula x hx]
    · apply hb.injOn hx₁ hx₂
      dsimp only at heq ⊢
      rw [← hformula x₁ hx₁, ← hformula x₂ hx₂, heq]
    · obtain ⟨x, hx, hxy⟩ := hb.surjOn hy
      refine ⟨x, hx, ?_⟩
      dsimp only at hxy ⊢
      rw [hformula x hx, hxy]
  rw [hbij_congr]
  have hgcd_cast : (Int.gcd n (q + 1) = 1) ↔ (Int.gcd n ↑(q + 1) = 1) := by
    rw [Nat.cast_add, Nat.cast_one]
  rw [hgcd_cast, ← injOn_zpow_pow_eq_one_iff_gcd_eq_one hdvd n]
  have hmaps_zpow : Set.MapsTo (fun x : E ↦ x ^ n) S S := fun x hx ↦ by
    rw [Set.mem_ofPred_eq, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hx,
      one_zpow]
  refine ⟨fun hbij x₁ hx₁ x₂ hx₂ hpow ↦ hbij.injOn hx₁ hx₂
      (by dsimp only at hpow; rw [hpow]),
    fun hinj ↦ ?_⟩
  have hbij_zpow : Set.BijOn (fun x : E ↦ x ^ n) S S :=
    bijOn_of_mapsTo_of_injOn_of_finite hmaps_zpow hinj
  have hbij_mul : Set.BijOn (fun y : E ↦ c * y) S S :=
    ⟨fun y hy ↦ by rw [Set.mem_ofPred_eq, mul_pow, hc_pow, hy, one_mul],
      fun _ _ _ _ heq ↦ mul_left_cancel₀ hc heq,
      fun y hy ↦ ⟨c⁻¹ * y,
        by rw [Set.mem_ofPred_eq, mul_pow, inv_pow, hc_pow, inv_one, one_mul, hy],
        mul_inv_cancel_left₀ hc y⟩⟩
  exact hbij_mul.comp hbij_zpow

private lemma exists_ringHom_apply_eq_pow_of_natCard_eq_sq {E : Type*} [Field E] [Finite E] {q : ℕ}
    (hq : Nat.card E = q ^ 2) :
    ∃ σ : E →+* E, ∀ a : E, σ a = a ^ q := by
  let _ : Fintype E := Fintype.ofFinite E
  let p := ringChar E
  have hp : p.Prime := CharP.char_is_prime E p
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, _, hcard⟩ := FiniteField.card E p
  have hpm : p ^ (m : ℕ) = q ^ 2 := by rw [← hcard, ← Nat.card_eq_fintype_card, hq]
  have hm_even : (m : ℕ) = 2 * q.factorization p := by
    have hfac := congrArg (fun k : ℕ ↦ k.factorization p) hpm
    simp only [Nat.Prime.factorization_pow hp, Finsupp.single_eq_same, Nat.factorization_pow,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hfac
    exact hfac
  set n := q.factorization p
  have hqn : q = p ^ n := by
    have hsq : q ^ 2 = (p ^ n) ^ 2 := by rw [← hpm, hm_even, mul_comm, pow_mul]
    exact Nat.pow_left_inj (by decide) |>.mp hsq
  refine ⟨iterateFrobenius E p n, fun a ↦ ?_⟩
  rw [iterateFrobenius_def, hqn]

private lemma isCoprime_one_add_C_mul_X_pow_iff {E : Type*} [Field E] [Finite E] {q : ℕ}
    (hq : Nat.card E = q ^ 2) {l : ℕ} (hl : 0 < l) {a : E} (ha : a ^ (q + 1) = 1) :
    IsCoprime (1 + C a * X ^ l) (X ^ (q + 1) - 1) ↔
      (-a) ^ ((q + 1) / Nat.gcd (q + 1) l) ≠ 1 := by
  have hdvd : q + 1 ∣ Nat.card E - 1 := add_one_dvd_natCard_sub_one_of_natCard_eq_sq hq
  have ha0 : a ≠ 0 :=
    fun h0 ↦ by rw [h0, zero_pow (Nat.succ_ne_zero q)] at ha; exact zero_ne_one ha
  rw [isCoprime_X_pow_sub_one_iff hdvd]
  set g := Nat.gcd (q + 1) l
  set d := (q + 1) / g
  have hg_dvd_q1 : g ∣ q + 1 := Nat.gcd_dvd_left (q + 1) l
  have hg_dvd_l : g ∣ l := Nat.gcd_dvd_right (q + 1) l
  have hgd : g * d = q + 1 := Nat.mul_div_cancel' hg_dvd_q1
  refine ⟨fun hne hpow1 ↦ ?_, fun hpow_ne x hx heval ↦ ?_⟩
  · obtain ⟨ζ, hζ⟩ := TauCeti.exists_isPrimitiveRoot_of_dvd_natCard_sub_one hdvd
    have hζ_ne : ζ ≠ 0 := hζ.ne_zero (Nat.succ_ne_zero q)
    have hnega_q1 : (-a) ^ (q + 1) = 1 := by
      by_cases hchar2 : ringChar E = 2
      · have : CharP E 2 := ringChar.of_eq hchar2
        have hneg1 : (-1 : E) = 1 := CharTwo.neg_eq 1
        rw [neg_eq_neg_one_mul, hneg1, one_mul, ha]
      · let _ : Fintype E := Fintype.ofFinite E
        set p := ringChar E
        have hp : p.Prime := CharP.char_is_prime E p
        obtain ⟨m, _, hcard⟩ := FiniteField.card E p
        have hpm : p ^ (m : ℕ) = q ^ 2 := by rw [← hcard, ← Nat.card_eq_fintype_card, hq]
        have hp_odd : Odd p := hp.odd_of_ne_two hchar2
        have hq_odd : Odd q := by
          by_contra hq_even
          rw [Nat.not_odd_iff_even] at hq_even
          have h2_dvd_pm : 2 ∣ p ^ (m : ℕ) :=
            hpm ▸ dvd_trans (Even.two_dvd hq_even) (dvd_pow_self q (by decide : 2 ≠ 0))
          exact Nat.not_even_iff_odd.mpr hp_odd
            (even_iff_two_dvd.mpr (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2_dvd_pm))
        rw [neg_eq_neg_one_mul, mul_pow, hq_odd.add_one.neg_one_pow, one_mul, ha]
    have hinv_q1 : ((-a)⁻¹) ^ (q + 1) = 1 := by rw [inv_pow, hnega_q1, inv_one]
    have hinv_d : ((-a)⁻¹) ^ d = 1 := by rw [inv_pow, hpow1, inv_one]
    have hmem_union : (-a)⁻¹ ∈ ⋃ k : ZMod (q + 1), cosetOfUnity (q + 1) (q + 1) ζ k := by
      rw [iUnion_cosetOfUnity (dvd_refl (q + 1)) hζ]
      exact hinv_q1
    rw [Set.mem_iUnion] at hmem_union
    obtain ⟨k, hk_mem⟩ := hmem_union
    rw [mem_cosetOfUnity_iff, Nat.div_self (Nat.succ_pos q), pow_one] at hk_mem
    have hq1_dvd : q + 1 ∣ k.val * d :=
      hζ.dvd_of_pow_eq_one (k.val * d) (by rw [pow_mul, ← hk_mem.2, hinv_d])
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right (q + 1) hl
    have hg_dvd_k : g ∣ k.val := by
      have hgd_dvd : g * d ∣ k.val * d := hgd.symm ▸ hq1_dvd
      rcases hgd_dvd with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos q) hg_dvd_q1) hg_pos
      exact Nat.mul_left_cancel hd_pos (by linarith : d * k.val = d * (g * t))
    rcases hg_dvd_k with ⟨s, hs⟩
    let b : ℤ := Int.gcdB (q + 1) l
    let u : ℕ := (b % (q + 1 : ℤ)).toNat
    have hu_cast : (u : ℤ) = b % (q + 1 : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg b (by omega))
    have hbez : (g : ℤ) = (q + 1 : ℤ) * Int.gcdA (q + 1) l + (l : ℤ) * b := by
      have h0 := Int.gcd_eq_gcd_ab (q + 1 : ℤ) (l : ℤ)
      rw [← Nat.cast_succ q, Int.gcd_natCast_natCast] at h0
      exact h0
    have hdiv_mod : b % (q + 1 : ℤ) + (q + 1 : ℤ) * (b / (q + 1 : ℤ)) = b :=
      Int.emod_add_mul_ediv b (q + 1 : ℤ)
    let w : ℤ := -Int.gcdA (q + 1) l - (l : ℤ) * (b / (q + 1 : ℤ))
    have hw_eq : (q + 1 : ℤ) * w =
        -(q + 1 : ℤ) * Int.gcdA (q + 1) l - (l : ℤ) * ((q + 1 : ℤ) * (b / (q + 1 : ℤ))) := by
      dsimp only [w]
      ring
    have hlu_z : ((l * u : ℕ) : ℤ) = (g : ℤ) + (q + 1 : ℤ) * w := by
      rw [Nat.cast_mul, hu_cast]
      dsimp only [g] at hbez
      calc
        (l : ℤ) * (b % (q + 1 : ℤ))
          = (l : ℤ) * b - (l : ℤ) * ((q + 1 : ℤ) * (b / (q + 1 : ℤ))) := by
              linear_combination (l : ℤ) * hdiv_mod
        _ = (g : ℤ) + (q + 1 : ℤ) * w := by
              linear_combination -hbez - hw_eq
    have hpow_lu : ζ ^ (l * u) = ζ ^ g := by
      rw [← zpow_natCast ζ (l * u), hlu_z, zpow_add₀ hζ_ne, zpow_mul, zpow_natCast,
        ← Nat.cast_succ q, zpow_natCast, hζ.pow_eq_one, one_zpow, mul_one]
    let x : E := ζ ^ (s * u)
    have hx_q1 : x ^ (q + 1) = 1 := by
      dsimp only [x]
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have hxl : x ^ l = (-a)⁻¹ := by
      dsimp only [x]
      rw [← pow_mul, show s * u * l = (l * u) * s by ring, pow_mul, hpow_lu, ← pow_mul,
        ← hs, ← hk_mem.2]
    apply hne x hx_q1
    simp only [eval_add, eval_one, eval_mul, eval_C, eval_pow, eval_X, hxl]
    rw [← neg_inv, mul_neg, mul_inv_cancel₀ ha0, add_neg_cancel]
  · apply hpow_ne
    simp only [eval_add, eval_one, eval_mul, eval_C, eval_pow, eval_X] at heval
    have hxl : x ^ l = (-a)⁻¹ := by
      apply mul_left_cancel₀ ha0
      rw [← neg_inv, mul_neg, mul_inv_cancel₀ ha0]
      exact eq_neg_of_add_eq_zero_right heval
    rcases hg_dvd_l with ⟨m, hm⟩
    have hinv_d : ((-a)⁻¹) ^ d = 1 := by
      rw [← hxl, hm, ← pow_mul, show g * m * d = (q + 1) * m by rw [← hgd]; ring, pow_mul, hx,
        one_pow]
    rw [inv_pow, inv_eq_one] at hinv_d
    exact hinv_d

/-- **Zieve's self-dual binomial permutation criterion**: over a finite field $E$ of cardinality
$|E| = q^2$, for positive integers $r, l \ge 1$ and $a \in \mu_{q + 1}(E)$, the binomial
$X^r (1 + a X^{l (q - 1)})$ permutes $E$ if and only if $\gcd(r, q - 1) = 1$,
$\gcd(r - l, q + 1) = 1$, and $(-a)^{(q + 1) / \gcd(q + 1, l)} \neq 1$. -/
theorem isPermutation_X_pow_mul_one_add_C_mul_X_pow_sub_one_iff
    {E : Type*} [Field E] [Finite E] {q : ℕ} (hq : Nat.card E = q ^ 2)
    {r l : ℕ} (hr : 0 < r) (hl : 0 < l) {a : E} (ha : a ^ (q + 1) = 1) :
    (X ^ r * (1 + C a * X ^ (l * (q - 1)))).IsPermutation ↔
      Nat.Coprime r (q - 1) ∧ Int.gcd ((r : ℤ) - (l : ℤ)) (q + 1) = 1 ∧
        (-a) ^ ((q + 1) / Nat.gcd (q + 1) l) ≠ 1 := by
  obtain ⟨σ, hσ⟩ := exists_ringHom_apply_eq_pow_of_natCard_eq_sq hq
  have ha0 : a ≠ 0 :=
    fun h0 ↦ by rw [h0, zero_pow (Nat.succ_ne_zero q)] at ha; exact zero_ne_one ha
  have haq_ne : a ^ q ≠ 0 := pow_ne_zero q ha0
  let h : E[X] := 1 + C a * X ^ l
  have hcomp : X ^ r * (1 + C a * X ^ (l * (q - 1))) = X ^ r * h.comp (X ^ (q - 1)) := by
    dsimp only [h]
    rw [add_comp, one_comp, mul_comp, C_comp, X_pow_comp, ← pow_mul, mul_comm (q - 1) l]
  have hh_deg : h.natDegree = l := by
    have hlt : (1 : E[X]).natDegree < (C a * X ^ l).natDegree := by
      rw [natDegree_one, natDegree_C_mul_X_pow l a ha0]
      exact hl
    dsimp only [h]
    rw [natDegree_add_eq_right_of_natDegree_lt hlt, natDegree_C_mul_X_pow l a ha0]
  have hh0 : h ≠ 0 := by
    intro h0
    have hl0 := congrArg natDegree h0
    rw [hh_deg, natDegree_zero] at hl0
    omega
  have hsd : h.IsConjSelfDual σ := by
    refine ⟨a ^ q, haq_ne, ?_⟩
    have hmap : h.map σ = C 1 + C (a ^ q) * X ^ l := by
      dsimp only [h]
      rw [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, map_C, Polynomial.map_pow,
        map_X, hσ a, C_1]
    have hdeg_term : (C (a ^ q) * X ^ l).natDegree = l := natDegree_C_mul_X_pow l (a ^ q) haq_ne
    have hrev_term : (C (a ^ q) * X ^ l).reverse = C (a ^ q) := by
      rw [mul_comm, reverse_X_pow_mul, reverse_C]
    rw [mapReverse, hmap, reverse_C_add, hdeg_term, hrev_term, C_1, one_mul]
    calc
      X ^ l + C (a ^ q) = C (a ^ q) + C (a ^ (q + 1)) * X ^ l := by
        rw [ha, C_1, one_mul, add_comm]
      _ = C (a ^ q) + C (a ^ q * a) * X ^ l := by rw [pow_succ]
      _ = C (a ^ q) * (1 + C a * X ^ l) := by rw [mul_add, mul_one, ← mul_assoc, ← C_mul]
  rw [hcomp]
  refine ⟨fun hperm ↦ ?_, fun ⟨hcop_r, hcop_l, hpow_ne⟩ ↦ ?_⟩
  · have hpow_ne : (-a) ^ ((q + 1) / Nat.gcd (q + 1) l) ≠ 1 := by
      intro hpow1
      have hnot_cop : ¬ IsCoprime h (X ^ (q + 1) - 1) :=
        fun hcop ↦ (isCoprime_one_add_C_mul_X_pow_iff hq hl ha).mp hcop hpow1
      rw [isCoprime_X_pow_sub_one_iff (add_one_dvd_natCard_sub_one_of_natCard_eq_sq hq)] at hnot_cop
      push Not at hnot_cop
      obtain ⟨x, hx, hhx0⟩ := hnot_cop
      have hbij := ((isPermutation_X_pow_mul_comp_X_pow_sub_one_iff hq hr h).mp hperm).2
      have hmem := hbij.mapsTo hx
      rw [Set.mem_ofPred_eq, hhx0] at hmem
      have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hq
      rw [zero_pow (by omega), mul_zero, zero_pow (Nat.succ_ne_zero q)] at hmem
      exact zero_ne_one hmem
    have hcop_h : IsCoprime h (X ^ (q + 1) - 1) :=
      (isCoprime_one_add_C_mul_X_pow_iff hq hl ha).mpr hpow_ne
    have hcrit :=
      (isPermutation_X_pow_mul_comp_X_pow_sub_one_of_isConjSelfDual_iff
        hq hσ hr hh0 hsd hcop_h).mp hperm
    rw [hh_deg] at hcrit
    exact ⟨hcrit.1, hcrit.2, hpow_ne⟩
  · have hcop_h : IsCoprime h (X ^ (q + 1) - 1) :=
      (isCoprime_one_add_C_mul_X_pow_iff hq hl ha).mpr hpow_ne
    refine (isPermutation_X_pow_mul_comp_X_pow_sub_one_of_isConjSelfDual_iff
      hq hσ hr hh0 hsd hcop_h).mpr ⟨hcop_r, ?_⟩
    rwa [hh_deg]

end ZieveSelfDual

end FiniteField
