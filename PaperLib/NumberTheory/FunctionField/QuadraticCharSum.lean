module

public import PaperLib.FieldTheory.Finite.IrreducibleCount
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.CurveRiemannHypothesis
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.CurveZetaEuler
import PaperLib.NumberTheory.FunctionField.QuadraticField
import PaperLib.NumberTheory.FunctionField.ZetaSeries
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.FieldTheory.Finite.Card
import TauCeti.FieldTheory.Finite.EulerCriterion
import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Genus.Basic
import TauCeti.FieldTheory.FunctionField.Place.Extension.Independence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Kummer
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot

/-!
# Quadratic Character Sums over Polynomial Rings and Hyperelliptic Trace Formulas

Over a finite field $F$ of odd cardinality $q = |F|$, this module lifts the quadratic residue
symbol in $F[X]$ to an integer-valued Dirichlet character $\chi_D(f) \in \{-1, 0, 1\}$, connects
its prime-power sums to the Hasse--Weil $L$-polynomial of the hyperelliptic function field
$K = F(X, \sqrt{D})$, and proves explicit Weil bounds for sums of $\chi_P(A)$ over monic
irreducible polynomials $P$ of degree $n$ together with sharp bounds for square arguments.

## Main declarations

* `Polynomial.quadChar`: integer-valued quadratic character $\chi_D(f) = (f / D)_2$.
* `Polynomial.quadChar_intCast_eq`, `Polynomial.quadChar_mul_right`,
  `Polynomial.quadChar_mul_left`, `Polynomial.quadChar_quadratic_reciprocity`,
  `Polynomial.quadChar_twist_eq_symm`: algebraic API, Euler's criterion, and reciprocity.
* `Polynomial.quadInftySign`: sign $\lambda_\infty(D) \in \{-1, 0, 1\}$ at the place at infinity.
* `Polynomial.exists_quadReciprocalRoots_of_squarefree`: hyperelliptic $L$-polynomial, functional
  equation, Weil Riemann hypothesis ($|\alpha| = \sqrt{q}$), and character trace formula.
* `Polynomial.exists_monic_squarefree_mul_sq`: monic squarefree-times-square factorization.
* `Polynomial.abs_sum_quadChar_le_of_squarefree`,
  `Polynomial.abs_sum_quadChar_le_of_not_isSquare`: Weil bounds for quadratic character sums.
* `Polynomial.sum_quadChar_sq_eq_card_sub_dvd`, `Polynomial.card_monicIrreduciblesFinset_dvd_le`,
  `Polynomial.sum_quadChar_sq_bounds`: exact formula and sharp bounds for square arguments.

## References

* Ahammad Mostafa Hossain, *Extreme Values of Quadratic Dirichlet $L$-functions over Monic
  Irreducible Polynomials in $\mathbb{F}_q[t]$*, arXiv:2609.18452 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators IntermediateField

namespace Polynomial

/-! ### 1. Integer-Valued Quadratic Dirichlet Character -/

section QuadCharHelpers

variable {F : Type*} [Field F]

private lemma ringChar_ne_two_of_two_ne_zero (h2 : (2 : F) ≠ 0) : ringChar F ≠ 2 := fun hc ↦
  h2 (by simpa using show ((2 : ℕ) : F) = 0 by rw [← hc, CharP.cast_eq_zero])

private lemma one_ne_neg_one_of_two_ne_zero (h2 : (2 : F) ≠ 0) : (1 : F) ≠ -1 := fun h ↦
  h2 (by linear_combination h)

private lemma int_eq_of_cast_eq_of_mem_vals (h2 : (2 : F) ≠ 0) {a b : ℤ}
    (ha : a = 0 ∨ a = 1 ∨ a = -1) (hb : b = 0 ∨ b = 1 ∨ b = -1)
    (hcast : (a : F) = (b : F)) : a = b := by
  have h1ne : (1 : F) ≠ -1 := one_ne_neg_one_of_two_ne_zero h2
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · rfl
  · simp at hcast
  · simp at hcast
  · simp at hcast
  · rfl
  · exact absurd (by simpa using hcast) h1ne
  · simp at hcast
  · exact absurd (by simpa using hcast.symm) h1ne
  · rfl

private lemma mul_mem_vals {a b : ℤ} (ha : a = 0 ∨ a = 1 ∨ a = -1)
    (hb : b = 0 ∨ b = 1 ∨ b = -1) : a * b = 0 ∨ a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp

private lemma neg_one_pow_mem_vals (k : ℕ) :
    (-1 : ℤ) ^ k = 0 ∨ (-1 : ℤ) ^ k = 1 ∨ (-1 : ℤ) ^ k = -1 := by
  rcases Nat.even_or_odd k with hk | hk
  · exact Or.inr (Or.inl hk.neg_one_pow)
  · exact Or.inr (Or.inr hk.neg_one_pow)

end QuadCharHelpers

section QuadChar

variable {F : Type*} [Field F]

/-- The integer-valued quadratic Dirichlet character $\chi_D(f) = \left(\frac{f}{D}\right)_2 \in
\{-1, 0, 1\}$ in $F[X]$, lifting the resultant power $\mathrm{Res}(D, f)^{(|F| - 1)/2}$ to
$\mathbb{Z}$. -/
noncomputable def quadChar (D f : F[X]) : ℤ := by
  classical
  exact if D.resultant f ^ ((Nat.card F - 1) / 2) = 0 then 0
    else if D.resultant f ^ ((Nat.card F - 1) / 2) = 1 then 1 else -1

/-- Definitional unfolding of `Polynomial.quadChar`. -/
theorem quadChar_def [DecidableEq F] (D f : F[X]) :
    quadChar D f =
      if D.resultant f ^ ((Nat.card F - 1) / 2) = 0 then 0
      else if D.resultant f ^ ((Nat.card F - 1) / 2) = 1 then 1 else -1 := by
  have hdec : ‹DecidableEq F› = Classical.typeDecidableEq F := Subsingleton.elim _ _
  subst hdec; rfl

private lemma quadChar_mem_vals (D f : F[X]) :
    quadChar D f = 0 ∨ quadChar D f = 1 ∨ quadChar D f = -1 := by
  classical rw [quadChar_def]; split_ifs <;> simp

/-- For all $D, f \in F[X]$, $|\chi_D(f)| \le 1$. -/
theorem quadChar_abs_le_one (D f : F[X]) : |quadChar D f| ≤ 1 := by
  rcases quadChar_mem_vals D f with h | h | h <;> simp [h]

/-- Modulo $1$, $\chi_1(f) = 1$ for every $f \in F[X]$. -/
@[simp]
theorem quadChar_one_left (f : F[X]) : quadChar (1 : F[X]) f = 1 := by
  classical rw [quadChar_def]; simp

variable [Finite F]

private lemma odd_natCard_of_two_ne_zero (h2 : (2 : F) ≠ 0) : Odd (Nat.card F) := by
  let _ := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  exact Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two (ringChar_ne_two_of_two_ne_zero h2))

private lemma two_dvd_natCard_sub_one (h2 : (2 : F) ≠ 0) : 2 ∣ Nat.card F - 1 := by
  obtain ⟨k, hk⟩ := odd_natCard_of_two_ne_zero h2
  omega

private lemma natCard_sub_one_div_two_pos (h2 : (2 : F) ≠ 0) : 0 < (Nat.card F - 1) / 2 := by
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  obtain ⟨k, hk⟩ := odd_natCard_of_two_ne_zero h2
  omega

/-- Casting `Polynomial.quadChar D f` into $F$ recovers $\mathrm{Res}(D, f)^{(|F| - 1)/2}$
whenever $(2 : F) \ne 0$ and $D$ is monic. -/
theorem quadChar_intCast_eq (h2 : (2 : F) ≠ 0) {D : F[X]} (_hD : D.Monic) (f : F[X]) :
    (quadChar D f : F) = D.resultant f ^ ((Nat.card F - 1) / 2) := by
  classical
  have hd : 2 ∣ Nat.card F - 1 := two_dvd_natCard_sub_one h2
  have hpos : 0 < (Nat.card F - 1) / 2 := natCard_sub_one_div_two_pos h2
  rw [quadChar_def]
  split_ifs with h0 h1
  · simp [h0]
  · simp [h1]
  · have hr : D.resultant f ≠ 0 := fun hr0 ↦ h0 (by rw [hr0, zero_pow hpos.ne'])
    have hsq : (D.resultant f ^ ((Nat.card F - 1) / 2)) ^ 2 = 1 := by
      let _ := Fintype.ofFinite F
      rw [← pow_mul, Nat.div_mul_cancel hd, Nat.card_eq_fintype_card]
      exact FiniteField.pow_card_sub_one_eq_one _ hr
    rcases sq_eq_one_iff.mp hsq with h1' | hm1
    · exact absurd h1' h1
    · simp [hm1]

/-- Vanishing criterion: for $(2 : F) \ne 0$ and monic $D \in F[X]$, $\chi_D(f) = 0$ if and only
if $f$ and $D$ are not coprime. -/
theorem quadChar_eq_zero_iff (h2 : (2 : F) ≠ 0) {D : F[X]} (hD : D.Monic) (f : F[X]) :
    quadChar D f = 0 ↔ ¬ IsCoprime f D := by
  have hpos : 0 < (Nat.card F - 1) / 2 := natCard_sub_one_div_two_pos h2
  have hres0 : D.resultant f ^ ((Nat.card F - 1) / 2) = 0 ↔ ¬ IsCoprime f D := by
    rw [pow_eq_zero_iff hpos.ne', ← not_ne_iff, ← isUnit_iff_ne_zero,
      isUnit_resultant_iff_isCoprime hD, isCoprime_comm]
  rw [← hres0, ← quadChar_intCast_eq h2 hD f]
  exact ⟨fun h ↦ by simp [h], fun h ↦
    int_eq_of_cast_eq_of_mem_vals h2 (quadChar_mem_vals D f) (Or.inl rfl) (by simpa using h)⟩

/-- Non-vanishing criterion: for $(2 : F) \ne 0$ and monic $D \in F[X]$, $\chi_D(f) \ne 0$ if and
only if $f$ and $D$ are coprime. -/
theorem quadChar_ne_zero_iff (h2 : (2 : F) ≠ 0) {D : F[X]} (hD : D.Monic) (f : F[X]) :
    quadChar D f ≠ 0 ↔ IsCoprime f D := by
  rw [Ne, quadChar_eq_zero_iff h2 hD, not_not]

/-- When $f$ and monic $D$ are coprime in odd characteristic, $\chi_D(f)^2 = 1$. -/
theorem quadChar_sq_eq_one_of_isCoprime (h2 : (2 : F) ≠ 0) {D : F[X]} (hD : D.Monic) {f : F[X]}
    (hcop : IsCoprime f D) : quadChar D f ^ 2 = 1 := by
  have hne : quadChar D f ≠ 0 := (quadChar_ne_zero_iff h2 hD f).mpr hcop
  rcases quadChar_mem_vals D f with h | h | h
  · exact absurd h hne
  · simp [h]
  · simp [h]

/-- On $f = 1$, $\chi_D(1) = 1$ for every monic $D \in F[X]$ when $(2 : F) \ne 0$. -/
@[simp]
theorem quadChar_one_right (h2 : (2 : F) ≠ 0) {D : F[X]} (hD : D.Monic) : quadChar D 1 = 1 := by
  refine int_eq_of_cast_eq_of_mem_vals h2 (quadChar_mem_vals D 1) (Or.inr (Or.inl rfl)) ?_
  rw [quadChar_intCast_eq h2 hD 1, ← C_1, resultant_C_right]
  simp

/-- On $f = 0$, $\chi_D(0) = 0$ for every monic nonconstant $D \in F[X]$ when $(2 : F) \ne 0$. -/
theorem quadChar_zero_right (h2 : (2 : F) ≠ 0) {D : F[X]} (hD : D.Monic) (hdeg : 0 < D.natDegree) :
    quadChar D 0 = 0 := by
  rw [quadChar_eq_zero_iff h2 hD 0, isCoprime_zero_left]
  exact not_isUnit_of_natDegree_pos D hdeg

/-- Multiplicativity of `Polynomial.quadChar` in the numerator:
$\chi_D(f_1 f_2) = \chi_D(f_1) \chi_D(f_2)$ for monic $D$. -/
theorem quadChar_mul_right (h2 : (2 : F) ≠ 0) {D : F[X]} (hD : D.Monic) (f₁ f₂ : F[X]) :
    quadChar D (f₁ * f₂) = quadChar D f₁ * quadChar D f₂ := by
  refine int_eq_of_cast_eq_of_mem_vals h2 (quadChar_mem_vals D (f₁ * f₂))
    (mul_mem_vals (quadChar_mem_vals D f₁) (quadChar_mem_vals D f₂)) ?_
  rw [Int.cast_mul, quadChar_intCast_eq h2 hD, quadChar_intCast_eq h2 hD,
    quadChar_intCast_eq h2 hD, ← mul_pow, ← AdjoinRoot.norm_mk_eq_resultant hD,
    ← AdjoinRoot.norm_mk_eq_resultant hD, ← AdjoinRoot.norm_mk_eq_resultant hD,
    map_mul, map_mul]

/-- Multiplicativity of `Polynomial.quadChar` in the monic modulus:
$\chi_{D_1 D_2}(f) = \chi_{D_1}(f) \chi_{D_2}(f)$. -/
theorem quadChar_mul_left (h2 : (2 : F) ≠ 0) {D₁ D₂ : F[X]} (hD₁ : D₁.Monic) (hD₂ : D₂.Monic)
    (f : F[X]) : quadChar (D₁ * D₂) f = quadChar D₁ f * quadChar D₂ f := by
  refine int_eq_of_cast_eq_of_mem_vals h2 (quadChar_mem_vals (D₁ * D₂) f)
    (mul_mem_vals (quadChar_mem_vals D₁ f) (quadChar_mem_vals D₂ f)) ?_
  have hres : (D₁ * D₂).resultant f = D₁.resultant f * D₂.resultant f := by
    rw [show (D₁ * D₂).resultant f =
      (D₁ * D₂).resultant f (D₁.natDegree + D₂.natDegree) f.natDegree by
        rw [hD₁.natDegree_mul hD₂]]
    exact resultant_mul_left D₁ D₂ f f.natDegree le_rfl
  rw [Int.cast_mul, quadChar_intCast_eq h2 (hD₁.mul hD₂), quadChar_intCast_eq h2 hD₁,
    quadChar_intCast_eq h2 hD₂, ← mul_pow, hres]

/-- Power law in the numerator: $\chi_D(f^n) = \chi_D(f)^n$ for monic $D$. -/
theorem quadChar_pow_right (h2 : (2 : F) ≠ 0) {D : F[X]} (hD : D.Monic) (f : F[X]) (n : ℕ) :
    quadChar D (f ^ n) = quadChar D f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, quadChar_one_right h2 hD]
  | succ m ihm => rw [pow_succ, quadChar_mul_right h2 hD, ihm, pow_succ]

/-- Power law in the monic modulus: $\chi_{D^n}(f) = \chi_D(f)^n$. -/
theorem quadChar_pow_left (h2 : (2 : F) ≠ 0) {D : F[X]} (hD : D.Monic) (f : F[X]) (n : ℕ) :
    quadChar (D ^ n) f = quadChar D f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, quadChar_one_left]
  | succ m ihm => rw [pow_succ, quadChar_mul_left h2 (hD.pow m) hD, ihm, pow_succ]

/-- Congruence invariance: if $D$ is monic and $D \mid (f_1 - f_2)$, then
$\chi_D(f_1) = \chi_D(f_2)$. -/
theorem quadChar_congr_of_dvd_sub (h2 : (2 : F) ≠ 0) {D : F[X]} (hD : D.Monic) {f₁ f₂ : F[X]}
    (hcong : D ∣ f₁ - f₂) : quadChar D f₁ = quadChar D f₂ := by
  refine int_eq_of_cast_eq_of_mem_vals h2 (quadChar_mem_vals D f₁) (quadChar_mem_vals D f₂) ?_
  have hmk : AdjoinRoot.mk D f₁ = AdjoinRoot.mk D f₂ :=
    sub_eq_zero.mp (by rw [← map_sub]; exact AdjoinRoot.mk_eq_zero.mpr hcong)
  rw [quadChar_intCast_eq h2 hD, quadChar_intCast_eq h2 hD,
    ← AdjoinRoot.norm_mk_eq_resultant hD, ← AdjoinRoot.norm_mk_eq_resultant hD, hmk]

/-- Evaluation on nonzero constant polynomials: for $c \in F^\times$ and monic $D \in F[X]$,
$\chi_D(C(c)) = (1 \text{ if } \mathrm{IsSquare}(c) \text{ else } -1)^{\deg D}$. -/
theorem quadChar_C_right (h2 : (2 : F) ≠ 0) {D : F[X]} (hD : D.Monic) {c : F} (hc : c ≠ 0)
    [Decidable (IsSquare c)] :
    quadChar D (C c) = (if IsSquare c then (1 : ℤ) else -1) ^ D.natDegree := by
  have hd : 2 ∣ Nat.card F - 1 := two_dvd_natCard_sub_one h2
  have hval : (if IsSquare c then (1 : ℤ) else -1) ^ D.natDegree = 0 ∨
      (if IsSquare c then (1 : ℤ) else -1) ^ D.natDegree = 1 ∨
      (if IsSquare c then (1 : ℤ) else -1) ^ D.natDegree = -1 := by
    split_ifs
    · exact Or.inr (Or.inl (one_pow _))
    · exact neg_one_pow_mem_vals D.natDegree
  have hres : D.resultant (C c) = c ^ D.natDegree := by rw [resultant_C_right]; simp
  refine int_eq_of_cast_eq_of_mem_vals h2 (quadChar_mem_vals D (C c)) hval ?_
  rw [quadChar_intCast_eq h2 hD, hres, ← pow_mul, mul_comm D.natDegree, pow_mul, Int.cast_pow]
  congr 1
  have hpow2 : (c ^ ((Nat.card F - 1) / 2)) ^ 2 = 1 := by
    let _ := Fintype.ofFinite F
    rw [← pow_mul, Nat.div_mul_cancel hd, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card_sub_one_eq_one c hc
  have heuler : IsSquare c ↔ c ^ ((Nat.card F - 1) / 2) = 1 := by
    rw [← TauCeti.FiniteField.exists_pow_eq_iff_pow_card_sub_one_div_eq_one hd hc]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, by simpa only [sq] using hu.symm⟩,
      fun ⟨u, hu⟩ ↦ ⟨u, by simpa only [sq] using hu.symm⟩⟩
  split_ifs with hsq
  · rw [Int.cast_one]
    exact heuler.mp hsq
  · rw [Int.cast_neg, Int.cast_one]
    exact (sq_eq_one_iff.mp hpow2).resolve_left (mt heuler.mpr hsq)

/-- Evaluation at the constant $-1$: $\chi_D(C(-1)) = (-1)^{\frac{|F| - 1}{2} \deg D}$ for monic
$D \in F[X]$ when $(2 : F) \ne 0$. -/
theorem quadChar_C_neg_one_right (h2 : (2 : F) ≠ 0) {D : F[X]} (hD : D.Monic) :
    quadChar D (C (-1 : F)) = (-1 : ℤ) ^ (((Nat.card F - 1) / 2) * D.natDegree) := by
  have hres : D.resultant (C (-1 : F)) = (-1 : F) ^ D.natDegree := by
    rw [resultant_C_right]; simp
  refine int_eq_of_cast_eq_of_mem_vals h2 (quadChar_mem_vals D (C (-1 : F)))
    (neg_one_pow_mem_vals _) ?_
  rw [quadChar_intCast_eq h2 hD, hres, ← pow_mul, mul_comm D.natDegree]
  simp

/-- Vanishing criterion modulo a monic irreducible $P$: $\chi_P(f) = 0 \iff P \mid f$. -/
theorem quadChar_prime_eq_zero_iff (h2 : (2 : F) ≠ 0) {P : F[X]} (hPm : P.Monic)
    (hPi : Irreducible P) (f : F[X]) : quadChar P f = 0 ↔ P ∣ f := by
  rw [quadChar_eq_zero_iff h2 hPm, isCoprime_comm, hPi.coprime_iff_not_dvd, not_not]

/-- Euler's criterion for `Polynomial.quadChar` modulo a monic irreducible $P$:
$\chi_P(f) = 1 \iff P \nmid f \wedge \exists g,\, P \mid (g^2 - f)$. -/
theorem quadChar_prime_eq_one_iff (h2 : (2 : F) ≠ 0) {P : F[X]} (hPm : P.Monic)
    (hPi : Irreducible P) (f : F[X]) :
    quadChar P f = 1 ↔ ¬ P ∣ f ∧ ∃ g : F[X], P ∣ g ^ 2 - f := by
  have _ : Fact (Irreducible P) := ⟨hPi⟩
  let L := AdjoinRoot P
  have _ : FiniteDimensional F L := (AdjoinRoot.powerBasis hPm.ne_zero).finite
  have _ : Finite L := Module.finite_of_finite F
  set x : L := AdjoinRoot.mk P f
  have hoddF : Odd (Nat.card F) := odd_natCard_of_two_ne_zero h2
  have h2L : (2 : L) ≠ 0 := fun h ↦
    h2 ((algebraMap F L).injective (by rw [map_ofNat, map_zero, h]))
  have hoddL : Odd (Nat.card L) := odd_natCard_of_two_ne_zero h2L
  have hdL : 2 ∣ Nat.card L - 1 := two_dvd_natCard_sub_one h2L
  have hdiv_eq : (Nat.card L - 1) / (Nat.card F - 1) * ((Nat.card F - 1) / 2) =
      (Nat.card L - 1) / 2 := by
    have hFdiv : (Nat.card F - 1) / 2 = Nat.card F / 2 := by obtain ⟨k, hk⟩ := hoddF; omega
    have hLdiv : (Nat.card L - 1) / 2 = Nat.card L / 2 := by obtain ⟨k, hk⟩ := hoddL; omega
    rw [hFdiv, hLdiv]
    exact (TauCeti.FiniteField.card_div_two_eq_mul_card_div_two hoddF).symm
  have hmap_res : algebraMap F L (P.resultant f ^ ((Nat.card F - 1) / 2)) =
      x ^ ((Nat.card L - 1) / 2) := by
    rw [map_pow, ← AdjoinRoot.norm_mk_eq_resultant hPm,
      FiniteField.algebraMap_norm_eq_pow, ← pow_mul, hdiv_eq]
  have hsq_iff : (∃ y : L, y ^ 2 = x) ↔ ∃ g : F[X], P ∣ g ^ 2 - f := by
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective y
      refine ⟨g, AdjoinRoot.mk_eq_zero.mp ?_⟩
      rw [map_sub, map_pow, hy, sub_self]
    · rintro ⟨g, hg⟩
      refine ⟨AdjoinRoot.mk P g, sub_eq_zero.mp ?_⟩
      rw [← map_pow, ← map_sub]
      exact AdjoinRoot.mk_eq_zero.mpr hg
  constructor
  · intro h1
    have hndvd : ¬ P ∣ f := fun hdvd ↦ by
      rw [(quadChar_prime_eq_zero_iff h2 hPm hPi f).mpr hdvd] at h1; omega
    have hx0 : x ≠ 0 := mt AdjoinRoot.mk_eq_zero.mp hndvd
    refine ⟨hndvd, hsq_iff.mp ?_⟩
    rw [TauCeti.FiniteField.exists_pow_eq_iff_pow_card_sub_one_div_eq_one hdL hx0, ← hmap_res,
      ← quadChar_intCast_eq h2 hPm f, h1, Int.cast_one, map_one]
  · rintro ⟨hndvd, hg⟩
    have hx0 : x ≠ 0 := mt AdjoinRoot.mk_eq_zero.mp hndvd
    refine int_eq_of_cast_eq_of_mem_vals h2 (quadChar_mem_vals P f) (Or.inr (Or.inl rfl)) ?_
    rw [quadChar_intCast_eq h2 hPm f, Int.cast_one]
    apply (algebraMap F L).injective
    rw [hmap_res, map_one]
    exact (TauCeti.FiniteField.exists_pow_eq_iff_pow_card_sub_one_div_eq_one hdL hx0).mp
      (hsq_iff.mpr hg)

/-- Evaluation of $\chi_P(A^2)$ modulo a monic irreducible $P$: equals $0$ if $P \mid A$ and $1$
otherwise. -/
theorem quadChar_prime_sq_right (h2 : (2 : F) ≠ 0) {P : F[X]} (hPm : P.Monic)
    (hPi : Irreducible P) (A : F[X]) [Decidable (P ∣ A)] :
    quadChar P (A ^ 2) = if P ∣ A then 0 else 1 := by
  rw [quadChar_pow_right h2 hPm]
  split_ifs with hdvd
  · rw [(quadChar_prime_eq_zero_iff h2 hPm hPi A).mpr hdvd, zero_pow two_ne_zero]
  · exact quadChar_sq_eq_one_of_isCoprime h2 hPm
      (isCoprime_comm.mp (hPi.coprime_iff_not_dvd.mpr hdvd))

/-- **Dedekind--Artin Quadratic Reciprocity Law** for the integer-valued character
`Polynomial.quadChar`: for monic $A, B \in F[X]$ with $(2 : F) \ne 0$,
$\chi_B(A) = (-1)^{\frac{|F| - 1}{2} \deg(A) \deg(B)} \chi_A(B)$. -/
theorem quadChar_quadratic_reciprocity (h2 : (2 : F) ≠ 0) {A B : F[X]} (hA : A.Monic)
    (hB : B.Monic) :
    quadChar B A =
      (-1 : ℤ) ^ (((Nat.card F - 1) / 2) * A.natDegree * B.natDegree) * quadChar A B := by
  refine int_eq_of_cast_eq_of_mem_vals h2 (quadChar_mem_vals B A)
    (mul_mem_vals (neg_one_pow_mem_vals _) (quadChar_mem_vals A B)) ?_
  rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, quadChar_intCast_eq h2 hB,
    quadChar_intCast_eq h2 hA, resultant_comm, mul_pow, ← pow_mul]
  congr 1; congr 1; ring

/-- **Twisted symmetry law**: for any monic $P, Q \in F[X]$ with $(2 : F) \ne 0$,
$\chi_Q((-1)^{\deg P} P) = \chi_P(Q)$. -/
theorem quadChar_twist_eq_symm (h2 : (2 : F) ≠ 0) {P Q : F[X]} (hP : P.Monic) (hQ : Q.Monic) :
    quadChar Q (C ((-1 : F) ^ P.natDegree) * P) = quadChar P Q := by
  rw [quadChar_mul_right h2 hQ, C_pow, quadChar_pow_right h2 hQ, quadChar_C_neg_one_right h2 hQ,
    quadChar_quadratic_reciprocity h2 hP hQ, ← mul_assoc, ← pow_mul, ← pow_add]
  have hexp : ((Nat.card F - 1) / 2) * Q.natDegree * P.natDegree +
      ((Nat.card F - 1) / 2) * P.natDegree * Q.natDegree =
      2 * (((Nat.card F - 1) / 2) * P.natDegree * Q.natDegree) := by ring
  rw [hexp, pow_mul, neg_one_sq, one_pow, one_mul]

end QuadChar

/-! ### 2. Hyperelliptic Trace Formula and Weil Reciprocal Roots -/

section HyperellipticTrace

/-- The sign at infinity $\lambda_\infty(D) \in \{-1, 0, 1\}$ recording the splitting of the place
at infinity in $y^2 = D$: $0$ when $\deg D$ is odd (ramified), $1$ when $\deg D$ is even and
$\mathrm{lc}(D)$ is a square (split), and $-1$ when $\deg D$ is even and $\mathrm{lc}(D)$ is not
a square (inert). -/
noncomputable def quadInftySign {F : Type*} [Field F] (D : F[X]) : ℤ := by
  classical
  exact if Odd D.natDegree then 0 else if IsSquare D.leadingCoeff then 1 else -1

/-- Definitional unfolding of `Polynomial.quadInftySign`. -/
theorem quadInftySign_def {F : Type*} [Field F] (D : F[X]) [Decidable (IsSquare D.leadingCoeff)] :
    quadInftySign D =
      if Odd D.natDegree then 0 else if IsSquare D.leadingCoeff then 1 else -1 := by
  classical simp only [quadInftySign]; split_ifs <;> rfl

/-- When $\deg D$ is odd, $\lambda_\infty(D) = 0$. -/
@[simp]
theorem quadInftySign_of_odd {F : Type*} [Field F] {D : F[X]} (hodd : Odd D.natDegree) :
    quadInftySign D = 0 := by classical simp [quadInftySign, hodd]

/-- When $\deg D$ is even and $\mathrm{lc}(D)$ is a square, $\lambda_\infty(D) = 1$. -/
theorem quadInftySign_of_even_isSquare {F : Type*} [Field F] {D : F[X]} (heven : Even D.natDegree)
    (hsq : IsSquare D.leadingCoeff) : quadInftySign D = 1 := by
  classical simp [quadInftySign, Nat.not_odd_iff_even.mpr heven, hsq]

/-- When $\deg D$ is even and $\mathrm{lc}(D)$ is not a square, $\lambda_\infty(D) = -1$. -/
theorem quadInftySign_of_even_not_isSquare {F : Type*} [Field F] {D : F[X]}
    (heven : Even D.natDegree) (hnsq : ¬ IsSquare D.leadingCoeff) : quadInftySign D = -1 := by
  classical simp [quadInftySign, Nat.not_odd_iff_even.mpr heven, hnsq]

/-- For every polynomial $D \in F[X]$, $|\lambda_\infty(D)| \le 1$. -/
theorem quadInftySign_abs_le_one {F : Type*} [Field F] (D : F[X]) : |quadInftySign D| ≤ 1 := by
  classical rw [quadInftySign_def]; split_ifs <;> norm_num

private lemma irreducible_X_sq_sub_C_of_not_isSquare {L : Type*} [Field L] {c : L}
    (hc : ¬ IsSquare c) : Irreducible (X ^ 2 - C c : L[X]) := by
  have hdeg : (X ^ 2 - C c : L[X]).natDegree = 2 := natDegree_X_pow_sub_C c
  have hne : (X ^ 2 - C c : L[X]) ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega
  refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega, fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := fun h ↦ hne (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h ↦ hne (by rw [hab, h, mul_zero])
  have hsum : a.natDegree + b.natDegree = 2 := by rw [← natDegree_mul ha0 hb0, ← hab, hdeg]
  by_cases ha : a.natDegree = 0
  · exact Or.inl (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree ha0, ha]; rfl))
  by_cases hb : b.natDegree = 0
  · exact Or.inr (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hb0, hb]; rfl))
  exfalso
  have ha1 : a.natDegree = 1 := by omega
  have hlc : a.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr ha0
  have ha_eq : a = C a.leadingCoeff * X + C (a.coeff 0) := by
    simpa only [← ha1, coeff_natDegree] using eq_X_add_C_of_natDegree_le_one ha1.le
  set r : L := -a.coeff 0 / a.leadingCoeff
  have hroot : eval r a = 0 := by rw [ha_eq]; simp [r]; field_simp [hlc]; ring
  have hroot' : eval r (X ^ 2 - C c) = 0 := by rw [hab, eval_mul, hroot, zero_mul]
  simp only [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hroot'
  exact hc ⟨r, by simpa only [sq] using hroot'.symm⟩

private lemma not_isSquare_ratFunc_of_squarefree {F : Type*} [Field F] {D : F[X]}
    (hD : Squarefree D) (hdeg : 0 < D.natDegree) :
    ¬ IsSquare (algebraMap F[X] (RatFunc F) D) := by
  rintro ⟨r, hr⟩
  obtain ⟨q, hq, hqD⟩ := WfDvdMonoid.exists_irreducible_factor
    (not_isUnit_of_natDegree_pos D hdeg) hD.ne_zero
  have hord := congrArg (TauCeti.Place.adicOfIrreducible hq).ord hr
  rw [TauCeti.Place.ord_adicOfIrreducible_algebraMap_of_squarefree hq hD] at hord
  simp only [hqD, ↓reduceIte] at hord
  rcases eq_or_ne r 0 with rfl | hr0
  · simp at hord
  · rw [TauCeti.Place.ord_mul _ hr0 hr0] at hord; omega

private lemma fiber_sum_infty_sq_eq {F K : Type*} [Field F] [Field K] [Algebra F K]
    [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K] [FiniteDimensional (RatFunc F) K]
    (h2 : (2 : F) ≠ 0) {D : F[X]} (hD : Squarefree D) (hdeg : 0 < D.natDegree)
    {y : K} (hgen : (RatFunc F)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc F) K (algebraMap F[X] (RatFunc F) D))
    {n : ℕ} (hn : 0 < n) :
    let hfin := TauCeti.Place.finite_setOf_restrict_eq (k' := F) (F' := K) F (RatFunc F)
      (TauCeti.Place.infty F)
    ((∑ Q ∈ hfin.toFinset, if Q.degree ∣ n then Q.degree else 0 : ℕ) : ℂ) =
      1 + (quadInftySign D : ℂ) ^ n := by
  classical
  have _ : Algebra.IsIntegral (RatFunc F) K := Algebra.IsIntegral.of_finite _ _
  intro hfin
  rcases Nat.even_or_odd D.natDegree with heven | hodd
  · by_cases hsq : IsSquare D.leadingCoeff
    · obtain ⟨Q₁, Q₂, hne, hd₁, hd₂, hset⟩ :=
        TauCeti.Place.exists_two_restrict_eq_infty_of_real_sq_eq h2 hD hdeg heven hsq hgen hy
      have hfs : hfin.toFinset = {Q₁, Q₂} := by
        ext Q; simp only [Set.Finite.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
        exact Set.ext_iff.mp hset Q
      rw [hfs, Finset.sum_pair hne, hd₁, hd₂, quadInftySign_of_even_isSquare heven hsq]
      simp; norm_num
    · obtain ⟨Q₀, hQ₀res, hQ₀deg, hQ₀uniq⟩ :=
        TauCeti.Place.existsUnique_restrict_eq_infty_of_inert_sq_eq h2 hD hdeg heven hsq hgen hy
      have hfs : hfin.toFinset = {Q₀} := by
        ext Q; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
        exact ⟨fun hQ ↦ hQ₀uniq Q hQ, fun h ↦ h ▸ hQ₀res⟩
      rw [hfs, Finset.sum_singleton, hQ₀deg, quadInftySign_of_even_not_isSquare heven hsq]
      simp only [Int.cast_neg, Int.cast_one]
      by_cases h2n : 2 ∣ n
      · simp only [h2n, ↓reduceIte, (even_iff_two_dvd.mpr h2n).neg_one_pow]; norm_num
      · simp only [h2n, ↓reduceIte,
          (Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp h2n)).neg_one_pow]; norm_num
  · obtain ⟨Q₀, hQ₀res, hQ₀deg, hQ₀uniq⟩ :=
      TauCeti.Place.existsUnique_restrict_eq_infty_of_ramified_sq_eq hodd hgen hy
    have hfs : hfin.toFinset = {Q₀} := by
      ext Q; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
      exact ⟨fun hQ ↦ hQ₀uniq Q hQ, fun h ↦ h ▸ hQ₀res⟩
    rw [hfs, Finset.sum_singleton, hQ₀deg, quadInftySign_of_odd hodd]; simp [hn.ne']

private lemma residue_adicOfIrreducible_eq {F : Type*} [Field F] {P : F[X]} (hPi : Irreducible P)
    (D : F[X])
    (hD_int : algebraMap F[X] (RatFunc F) D ∈ (TauCeti.Place.adicOfIrreducible hPi).integers) :
    IsLocalRing.residue (TauCeti.Place.adicOfIrreducible hPi).integers
        ⟨algebraMap F[X] (RatFunc F) D, hD_int⟩ =
      TauCeti.Place.adicOfIrreducibleResidueFieldEquiv hPi
        (Ideal.Quotient.mk (Ideal.span {P}) D) := by
  rw [TauCeti.Place.adicOfIrreducibleResidueFieldEquiv_mk]
  have aux : ∀ (w : TauCeti.Place F (RatFunc F))
      (hw : w = TauCeti.Place.ofPrime F (RatFunc F)
        (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hPi))
      (hm : algebraMap F[X] (RatFunc F) D ∈ w.integers),
      IsLocalRing.residue w.integers ⟨algebraMap F[X] (RatFunc F) D, hm⟩ =
        AlgEquiv.cast (R := F) hw.symm
          (algebraMap F[X]
            (TauCeti.Place.ofPrime F (RatFunc F)
              (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hPi)).ResidueField D) := by
    rintro w rfl hm
    rw [TauCeti.Place.algebraMap_residueField]
    rfl
  exact aux _ (TauCeti.Place.adicOfIrreducible_def hPi) hD_int

private lemma fiber_sum_finite_sq_eq {F K : Type*} [Field F] [Finite F] [Field K]
    [Algebra F K] [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K]
    [FiniteDimensional (RatFunc F) K] [Algebra.IsSeparable (RatFunc F) K]
    (h2 : (2 : F) ≠ 0) {D : F[X]} (hD : Squarefree D) (hdeg : 0 < D.natDegree)
    {y : K} (hgen : (RatFunc F)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc F) K (algebraMap F[X] (RatFunc F) D))
    {P : F[X]} (hPm : P.Monic) (hPi : Irreducible P) {n : ℕ} (hn : 0 < n) (hdn : P.natDegree ∣ n) :
    let v := TauCeti.Place.adicOfIrreducible hPi
    let hfin := TauCeti.Place.finite_setOf_restrict_eq (k' := F) (F' := K) F (RatFunc F) v
    ((∑ Q ∈ hfin.toFinset, if Q.degree ∣ n then Q.degree else 0 : ℕ) : ℂ) =
      (P.natDegree : ℂ) * (1 + (quadChar P D : ℂ) ^ (n / P.natDegree)) := by
  classical
  intro v hfin
  have hK : TauCeti.IsFunctionField F K := TauCeti.isFunctionField_of_sq_eq h2 hD hdeg hgen hy
  have hrank : Module.finrank (RatFunc F) K = 2 :=
    TauCeti.finrank_ratFunc_eq_two_of_sq_eq hD hdeg hgen hy
  have hPpos : 0 < P.natDegree := hPi.natDegree_pos
  have hdiv_pos : 0 < n / P.natDegree := Nat.div_pos (Nat.le_of_dvd hn hdn) hPpos
  have hmin_y : minpoly (RatFunc F) y = X ^ 2 - C (algebraMap F[X] (RatFunc F) D) := by
    have hmin_deg : (minpoly (RatFunc F) y).natDegree = 2 := by
      rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite (RatFunc F) y), hgen,
        IntermediateField.finrank_top', hrank]
    exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (IsIntegral.of_finite _ y))
      (monic_X_pow_sub_C _ two_ne_zero) (minpoly.dvd (RatFunc F) y (by simp [hy]))
      (by rw [natDegree_X_pow_sub_C, hmin_deg])).symm
  by_cases hPD : P ∣ D
  · rw [(quadChar_prime_eq_zero_iff h2 hPm hPi D).mpr hPD, Int.cast_zero, zero_pow hdiv_pos.ne',
      add_zero, mul_one]
    obtain ⟨Q₀, hQ₀res⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional
      (TauCeti.IsFunctionField.ratFunc F) hK v
    replace hQ₀res : Q₀.restrict F (RatFunc F) = v := hQ₀res
    have hram : 1 < TauCeti.Place.ramificationIdx (RatFunc F) Q₀ := by
      rw [TauCeti.Place.one_lt_ramificationIdx_iff_of_sq_eq h2 hD hgen hy Q₀]
      exact Or.inr ⟨P, hPi, hPD, hQ₀res⟩
    have hle := TauCeti.Place.sum_ramificationIdx_mul_relativeDegree_le_finrank F (RatFunc F) v
      {Q₀} (by simpa using hQ₀res)
    rw [Finset.sum_singleton, hrank] at hle
    have hrel_pos := TauCeti.Place.one_le_relativeDegree F (RatFunc F) Q₀
    have he2 : TauCeti.Place.ramificationIdx (RatFunc F) Q₀ = 2 := by nlinarith
    have htot : Q₀.IsTotallyRamified (RatFunc F) :=
      (TauCeti.Place.isTotallyRamified_iff (RatFunc F)).mpr (by rw [he2, hrank])
    have hQ₀deg : Q₀.degree = P.natDegree := by
      rw [TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree F (RatFunc F) Q₀, hQ₀res,
        TauCeti.Place.relativeDegree_eq_one_of_isTotallyRamified F (RatFunc F) htot, mul_one,
        TauCeti.Place.degree_adicOfIrreducible]
    have hfs : hfin.toFinset = {Q₀} := by
      ext Q; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
      exact ⟨fun hQ ↦ TauCeti.Place.eq_of_isTotallyRamified F (RatFunc F) htot
        (hQ.trans hQ₀res.symm), fun h ↦ h ▸ hQ₀res⟩
    rw [hfs, Finset.sum_singleton, hQ₀deg]; simp [hdn]
  · have hD_int : algebraMap F[X] (RatFunc F) D ∈ v.integers := by
      dsimp only [v]; rw [TauCeti.Place.adicOfIrreducible_def]
      exact TauCeti.Place.algebraMap_mem_integers_ofPrime F (RatFunc F) _ D
    let u : v.integers := ⟨algebraMap F[X] (RatFunc F) D, hD_int⟩
    let φ : v.integers[X] := X ^ 2 - C u
    have hφ_min : φ.map (algebraMap v.integers (RatFunc F)) = minpoly (RatFunc F) y := by
      rw [hmin_y]; simp [φ, u, ValuationSubring.algebraMap_apply]
    let eP := TauCeti.Place.adicOfIrreducibleResidueFieldEquiv hPi
    have hres_u : IsLocalRing.residue v.integers u = eP (Ideal.Quotient.mk (Ideal.span {P}) D) :=
      residue_adicOfIrreducible_eq hPi D hD_int
    have hmax : (Ideal.span {P}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hPi
    let _ : Field (F[X] ⧸ Ideal.span {P}) := Ideal.Quotient.field (Ideal.span {P})
    have hD_ne : Ideal.Quotient.mk (Ideal.span {P}) D ≠ 0 := by
      rwa [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have hchi_ne : quadChar P D ≠ 0 := mt (quadChar_prime_eq_zero_iff h2 hPm hPi D).mp hPD
    rcases quadChar_mem_vals P D with h0 | h1 | hm1
    · exact absurd h0 hchi_ne
    · rw [h1, Int.cast_one, one_pow]
      obtain ⟨-, g, hg⟩ := (quadChar_prime_eq_one_iff h2 hPm hPi D).mp h1
      have hg_sq : (Ideal.Quotient.mk (Ideal.span {P}) g) ^ 2 =
          Ideal.Quotient.mk (Ideal.span {P}) D := by
        have hq := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hg)
        rwa [map_sub, map_pow, sub_eq_zero] at hq
      set r : v.ResidueField := eP (Ideal.Quotient.mk (Ideal.span {P}) g)
      have hr_sq : r ^ 2 = IsLocalRing.residue v.integers u := by rw [hres_u, ← map_pow, hg_sq]
      have hr_ne0 : r ≠ 0 := fun hr0 ↦ hD_ne (eP.injective (by
        rw [map_zero, ← hres_u, ← hr_sq, hr0, zero_pow two_ne_zero]))
      have h2res : (2 : v.ResidueField) ≠ 0 := fun h ↦
        h2 ((algebraMap F v.ResidueField).injective (by rw [map_ofNat, map_zero, h]))
      have hr_ne : r ≠ -r := fun h ↦
        (mul_eq_zero.mp (show (2 : v.ResidueField) * r = 0 by linear_combination h)).elim h2res
          hr_ne0
      let γ : Bool → v.ResidueField[X] := fun b ↦ if b then X - C r else X - C (-r)
      have hinj : Function.Injective γ := fun b₁ b₂ h ↦ by
        cases b₁ <;> cases b₂
        · rfl
        · exact False.elim (hr_ne (by simpa [γ] using congrArg (fun p ↦ p.coeff 0) h))
        · exact False.elim (hr_ne (by simpa [γ] using (congrArg (fun p ↦ p.coeff 0) h).symm))
        · rfl
      have hprod : ∏ b : Bool, γ b = φ.map (IsLocalRing.residue v.integers) := by
        rw [Fintype.prod_bool]
        simp only [γ, φ, ite_true, Bool.false_eq_true, ite_false, Polynomial.map_sub,
          Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, ← hr_sq, map_neg, map_pow]; ring
      obtain ⟨e, he⟩ := TauCeti.Place.exists_equiv_restrict_eq_of_prod_eq_map_residue (k' := F)
        (TauCeti.IsFunctionField.ratFunc F) v hgen hφ_min
        (fun b ↦ by cases b <;> exact monic_X_sub_C _)
        (fun b ↦ by cases b <;> exact irreducible_X_sub_C _) hinj hprod
      have hne : (e true).val ≠ (e false).val :=
        fun h ↦ Bool.noConfusion (e.injective (Subtype.ext h))
      have hdeg_b : ∀ b : Bool, (e b).val.degree = P.natDegree := fun b ↦ by
        rw [TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree F (RatFunc F),
          (e b).property, TauCeti.Place.degree_adicOfIrreducible, he b]
        cases b <;> simp [γ]
      have hfs : hfin.toFinset = {(e true).val, (e false).val} := by
        ext Q
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨fun hQ ↦ ?_, fun h ↦
          h.elim (fun h ↦ h ▸ (e true).property) (fun h ↦ h ▸ (e false).property)⟩
        have hmem := e.apply_symm_apply ⟨Q, hQ⟩
        cases hb : e.symm ⟨Q, hQ⟩ <;> [right; left] <;>
          · rw [hb] at hmem; exact (congrArg Subtype.val hmem).symm
      rw [hfs, Finset.sum_pair hne, hdeg_b true, hdeg_b false]
      simp only [hdn, ↓reduceIte]; push_cast; ring
    · rw [hm1, Int.cast_neg, Int.cast_one]
      have hnsq : ¬ IsSquare (IsLocalRing.residue v.integers u) := by
        rintro ⟨s, hs⟩
        obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (eP.symm s)
        have hgsq : P ∣ g ^ 2 - D := by
          rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow,
            sub_eq_zero]
          apply eP.injective
          rw [← hres_u, hs, map_pow, hg, eP.apply_symm_apply, sq]
        have h1 := (quadChar_prime_eq_one_iff h2 hPm hPi D).mpr ⟨hPD, g, hgsq⟩
        omega
      let c := IsLocalRing.residue v.integers u
      let γ : Unit → v.ResidueField[X] := fun _ ↦ X ^ 2 - C c
      have hprod : ∏ i : Unit, γ i = φ.map (IsLocalRing.residue v.integers) := by
        simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.prod_singleton, γ, φ, c,
          Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
      obtain ⟨e, he⟩ := TauCeti.Place.exists_equiv_restrict_eq_of_prod_eq_map_residue (k' := F)
        (TauCeti.IsFunctionField.ratFunc F) v hgen hφ_min
        (fun _ ↦ monic_X_pow_sub_C c two_ne_zero)
        (fun _ ↦ irreducible_X_sq_sub_C_of_not_isSquare hnsq) (fun _ _ _ ↦ rfl) hprod
      have hdeg0 : (e ()).val.degree = P.natDegree * 2 := by
        rw [TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree F (RatFunc F),
          (e ()).property, TauCeti.Place.degree_adicOfIrreducible, he ()]; simp
      have hfs : hfin.toFinset = {(e ()).val} := by
        ext Q; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
        refine ⟨fun hQ ↦ ?_, fun h ↦ h ▸ (e ()).property⟩
        have hmem := e.apply_symm_apply ⟨Q, hQ⟩
        rw [show e.symm ⟨Q, hQ⟩ = () from rfl] at hmem; exact (congrArg Subtype.val hmem).symm
      rw [hfs, Finset.sum_singleton, hdeg0]
      have hdvd_iff : P.natDegree * 2 ∣ n ↔ 2 ∣ n / P.natDegree := by
        obtain ⟨k, rfl⟩ := hdn
        rw [Nat.mul_div_cancel_left k hPpos, mul_dvd_mul_iff_left hPpos.ne']
      by_cases h2k : 2 ∣ n / P.natDegree
      · simp only [hdvd_iff.mpr h2k, ↓reduceIte, (even_iff_two_dvd.mpr h2k).neg_one_pow]
        push_cast; ring
      · simp only [mt hdvd_iff.mp h2k, ↓reduceIte,
          (Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp h2k)).neg_one_pow]; ring

private lemma placeDegreeDivSum_sq_eq {F K : Type*} [Field F] [Finite F] [Field K]
    [Algebra F K] [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K]
    [FiniteDimensional (RatFunc F) K] [Algebra.IsSeparable (RatFunc F) K]
    (h2 : (2 : F) ≠ 0) {D : F[X]} (hD : Squarefree D) (hdeg : 0 < D.natDegree)
    {y : K} (hgen : (RatFunc F)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc F) K (algebraMap F[X] (RatFunc F) D))
    {n : ℕ} (hn : 0 < n) :
    (TauCeti.placeDegreeDivSum F K n : ℂ) =
      (Nat.card F : ℂ) ^ n + 1 + (quadInftySign D : ℂ) ^ n +
        ∑ d ∈ n.divisors, (d : ℂ) *
          ∑ P ∈ monicIrreduciblesFinset F d, ((quadChar P D : ℂ) ^ (n / d)) := by
  classical
  have hK : TauCeti.IsFunctionField F K := TauCeti.isFunctionField_of_sq_eq h2 hD hdeg hgen hy
  have hfinK : {Q : TauCeti.Place F K | Q.degree ∣ n}.Finite :=
    (TauCeti.Place.finite_setOf_degree_le hK n).subset fun _ hQ ↦ Nat.le_of_dvd hn hQ
  have hfinBase : {v : TauCeti.Place F (RatFunc F) | v.degree ∣ n}.Finite :=
    (TauCeti.Place.finite_setOf_degree_le (TauCeti.IsFunctionField.ratFunc F) n).subset
      fun _ hv ↦ Nat.le_of_dvd hn hv
  let fPlace (v : TauCeti.Place F (RatFunc F)) : ℕ :=
    ∑ Q ∈ (TauCeti.Place.finite_setOf_restrict_eq (k' := F) (F' := K) F (RatFunc F) v).toFinset,
      if Q.degree ∣ n then Q.degree else 0
  have hsum_fib : TauCeti.placeDegreeDivSum F K n = ∑ v ∈ hfinBase.toFinset, fPlace v := by
    have hsupp_sub :
        (Function.support fun Q : TauCeti.Place F K ↦ if Q.degree ∣ n then Q.degree else 0) ⊆
          hfinK.toFinset := fun Q hQ ↦ by
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hQ
      exact hfinK.mem_toFinset.mpr hQ.1
    have hmaps : ∀ Q ∈ hfinK.toFinset, Q.restrict F (RatFunc F) ∈ hfinBase.toFinset :=
      fun Q hQ ↦ hfinBase.mem_toFinset.mpr <| dvd_trans
        ⟨_, TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree F (RatFunc F) Q⟩
        (hfinK.mem_toFinset.mp hQ)
    rw [TauCeti.placeDegreeDivSum_def, finsum_eq_sum_of_support_subset _ hsupp_sub,
      ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_subset (fun Q hQ ↦ ?_)
      (fun Q hQ hQnot ↦ ?_)
    · simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hQ ⊢; exact hQ.2
    · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter] at hQ hQnot
      simp [show ¬ Q.degree ∣ n from fun hd ↦ hQnot ⟨hd, hQ⟩]
  have hinf_mem : TauCeti.Place.infty F ∈ hfinBase.toFinset :=
    hfinBase.mem_toFinset.mpr (show (TauCeti.Place.infty F).degree ∣ n by
      rw [TauCeti.Place.degree_infty]; exact one_dvd n)
  have herase_eq : hfinBase.toFinset.erase (TauCeti.Place.infty F) =
      n.divisors.biUnion fun d ↦ (monicIrreduciblesFinset F d).attach.image fun P ↦
        TauCeti.Place.adicOfIrreducible (mem_monicIrreduciblesFinset.mp P.property).2.1 := by
    ext v
    simp only [Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_biUnion,
      Nat.mem_divisors, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨hne, hvdvd⟩
      rcases TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible v with rfl | ⟨q, hqi, rfl⟩
      · exact absurd rfl hne
      · let P : F[X] := q * C q.leadingCoeff⁻¹
        have hPm : P.Monic := monic_mul_leadingCoeff_inv hqi.ne_zero
        have hassoc : Associated q P := associated_mul_unit_right q _
          (isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hqi.ne_zero)).isUnit)
        have hPi : Irreducible P := hassoc.irreducible hqi
        have hveq : TauCeti.Place.adicOfIrreducible hPi = TauCeti.Place.adicOfIrreducible hqi :=
          (TauCeti.Place.adicOfIrreducible_eq_adicOfIrreducible_iff hPi hqi).mpr hassoc.symm
        exact ⟨P.natDegree, ⟨by rwa [← TauCeti.Place.degree_adicOfIrreducible hPi, hveq], hn.ne'⟩,
          P, mem_monicIrreduciblesFinset.mpr ⟨hPm, hPi, rfl⟩, hveq⟩
    · rintro ⟨d, ⟨hdn, _⟩, P, hPmem, rfl⟩
      obtain ⟨_, hPi, hPdeg⟩ := mem_monicIrreduciblesFinset.mp hPmem
      exact ⟨TauCeti.Place.adicOfIrreducible_ne_infty hPi, by
        rw [TauCeti.Place.degree_adicOfIrreducible, hPdeg]; exact hdn⟩
  have hbase_split : ∑ v ∈ hfinBase.toFinset, fPlace v = fPlace (TauCeti.Place.infty F) +
      ∑ d ∈ n.divisors, ∑ P ∈ (monicIrreduciblesFinset F d).attach,
        fPlace (TauCeti.Place.adicOfIrreducible
          (mem_monicIrreduciblesFinset.mp P.property).2.1) := by
    rw [← Finset.add_sum_erase _ _ hinf_mem, herase_eq, Finset.sum_biUnion]
    · refine congrArg (fPlace (TauCeti.Place.infty F) + ·) (Finset.sum_congr rfl fun d _ ↦ ?_)
      rw [Finset.sum_image]
      intro P₁ _ P₂ _ heq
      obtain ⟨hPm₁, hPi₁, _⟩ := mem_monicIrreduciblesFinset.mp P₁.property
      obtain ⟨hPm₂, hPi₂, _⟩ := mem_monicIrreduciblesFinset.mp P₂.property
      exact Subtype.ext (eq_of_monic_of_associated hPm₁ hPm₂
        ((TauCeti.Place.adicOfIrreducible_eq_adicOfIrreducible_iff hPi₁ hPi₂).mp heq))
    · intro d₁ _ d₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      obtain ⟨P₁, -, rfl⟩ := Finset.mem_image.mp hv₁
      obtain ⟨P₂, -, heq⟩ := Finset.mem_image.mp hv₂
      have h1 := congrArg TauCeti.Place.degree heq
      rw [TauCeti.Place.degree_adicOfIrreducible, TauCeti.Place.degree_adicOfIrreducible,
        (mem_monicIrreduciblesFinset.mp P₁.property).2.2,
        (mem_monicIrreduciblesFinset.mp P₂.property).2.2] at h1
      exact hne h1.symm
  have hcast : (TauCeti.placeDegreeDivSum F K n : ℂ) = (fPlace (TauCeti.Place.infty F) : ℂ) +
      ∑ d ∈ n.divisors, ∑ P ∈ (monicIrreduciblesFinset F d).attach,
        (fPlace (TauCeti.Place.adicOfIrreducible
          (mem_monicIrreduciblesFinset.mp P.property).2.1) : ℂ) := by
    rw [hsum_fib, hbase_split]; push_cast; rfl
  rw [hcast, fiber_sum_infty_sq_eq h2 hD hdeg hgen hy hn]
  have hfin_terms :
      ∑ d ∈ n.divisors, ∑ P ∈ (monicIrreduciblesFinset F d).attach,
        (fPlace (TauCeti.Place.adicOfIrreducible
          (mem_monicIrreduciblesFinset.mp P.property).2.1) : ℂ) =
      ∑ d ∈ n.divisors, (d : ℂ) * (monicIrreducibleCount F d : ℂ) +
        ∑ d ∈ n.divisors, (d : ℂ) *
          ∑ P ∈ monicIrreduciblesFinset F d, (quadChar P D : ℂ) ^ (n / d) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hinner :
        ∑ P ∈ (monicIrreduciblesFinset F d).attach,
          (fPlace (TauCeti.Place.adicOfIrreducible
            (mem_monicIrreduciblesFinset.mp P.property).2.1) : ℂ) =
        ∑ P ∈ monicIrreduciblesFinset F d, ((d : ℂ) * (1 + (quadChar P D : ℂ) ^ (n / d))) := by
      rw [← Finset.sum_attach (monicIrreduciblesFinset F d)
        (fun P ↦ (d : ℂ) * (1 + (quadChar P D : ℂ) ^ (n / d)))]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      obtain ⟨hPm, hPi, hPdeg⟩ := mem_monicIrreduciblesFinset.mp P.property
      simpa only [hPdeg] using
        fiber_sum_finite_sq_eq h2 hD hdeg hgen hy hPm hPi hn (hPdeg.symm ▸ hdn)
    rw [hinner, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_monicIrreduciblesFinset, mul_add]
  rw [hfin_terms]
  have hcount : ∑ d ∈ n.divisors, (d : ℂ) * (monicIrreducibleCount F d : ℂ) =
      (Nat.card F : ℂ) ^ n := by exact_mod_cast sum_divisors_mul_monicIrreducibleCount F hn
  rw [hcount]; ring

/-- **Hyperelliptic $L$-polynomial, Weil Riemann Hypothesis, and Character Trace Formula**:
for any finite field $F$ with $(2 : F) \ne 0$ and any squarefree nonconstant polynomial
$D \in F[X]$, there exist $L \in \mathbb{Z}[T]$ and a multiset $\mathcal{R}$ of complex reciprocal
roots with $L(0) = 1$, $\deg L = \deg D - 1$ (odd $\deg D$) or $\deg D - 2$ (even $\deg D$),
functional equation $L(t) = q^{\deg(L)/2} t^{\deg L} L(1 / (q t))$, $|\mathcal{R}| = \deg L$,
$|\alpha| = \sqrt{q}$ for every $\alpha \in \mathcal{R}$,
$L(T) = \prod_{\alpha \in \mathcal{R}} (1 - \alpha T)$, and for every $n \ge 1$,
$$\sum_{d \mid n} d \sum_{\substack{P \text{ monic irred.} \\ \deg P = d}} \chi_P(D)^{n/d}
  + \lambda_\infty(D)^n = -\sum_{\alpha \in \mathcal{R}} \alpha^n.$$ -/
theorem exists_quadReciprocalRoots_of_squarefree {F : Type*} [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) {D : F[X]} (hD : Squarefree D) (hdeg : 0 < D.natDegree) :
    ∃ (L : ℤ[X]) (R : Multiset ℂ),
      L.coeff 0 = 1 ∧
      L.natDegree = (if Odd D.natDegree then D.natDegree - 1 else D.natDegree - 2) ∧
      (∀ t : ℂ, t ≠ 0 → Polynomial.aeval t L =
        (Nat.card F : ℂ) ^ (L.natDegree / 2) * t ^ L.natDegree *
          Polynomial.aeval (1 / ((Nat.card F : ℂ) * t)) L) ∧
      R.card = L.natDegree ∧
      (∀ α ∈ R, ‖α‖ = Real.sqrt (Nat.card F)) ∧
      L.map (Int.castRingHom ℂ) = (R.map fun α ↦ 1 - Polynomial.C α * Polynomial.X).prod ∧
      ∀ n : ℕ, 0 < n →
        (∑ d ∈ n.divisors, (d : ℂ) *
          ∑ P ∈ monicIrreduciblesFinset F d, ((quadChar P D : ℂ) ^ (n / d))) +
          (quadInftySign D : ℂ) ^ n = -(R.map (· ^ n)).sum := by
  let f : (RatFunc F)[X] := X ^ 2 - C (algebraMap F[X] (RatFunc F) D)
  have hf_irr : Irreducible f :=
    irreducible_X_sq_sub_C_of_not_isSquare (not_isSquare_ratFunc_of_squarefree hD hdeg)
  have : Fact (Irreducible f) := ⟨hf_irr⟩
  let K := AdjoinRoot f
  let y : K := AdjoinRoot.root f
  have hy : y ^ 2 = algebraMap (RatFunc F) K (algebraMap F[X] (RatFunc F) D) := by
    have hev := AdjoinRoot.eval₂_root f
    simp only [f, eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at hev
    exact hev
  have hgen : (RatFunc F)⟮y⟯ = ⊤ := eq_top_iff.mpr fun z _ ↦
    Algebra.adjoin_le (R := RatFunc F) (S := ((RatFunc F)⟮y⟯).toSubalgebra)
      (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self _ _))
      (AdjoinRoot.adjoinRoot_eq_top (f := f) ▸ Algebra.mem_top)
  obtain ⟨hfd, hsep⟩ := TauCeti.finiteDimensional_and_isSeparable_of_sq_eq h2 hD hdeg hgen hy
  have _ : FiniteDimensional (RatFunc F) K := hfd
  have _ : Algebra.IsSeparable (RatFunc F) K := hsep
  have hK : TauCeti.IsFunctionField F K := TauCeti.isFunctionField_of_sq_eq h2 hD hdeg hgen hy
  have hex : IsIntegrallyClosedIn F K :=
    TauCeti.isIntegrallyClosedIn_of_sq_eq h2 hD hdeg hgen hy
  have hD₁ := TauCeti.exists_divisor_degree_eq_one hK hex
  obtain ⟨R, hRcard, hRne, hRprod, htrace⟩ :=
    TauCeti.exists_reciprocalRoots_and_trace_formula hK hex
  let L : ℤ[X] := TauCeti.zetaPolynomial F K
  have hLdeg2g : L.natDegree = 2 * TauCeti.genus F K := TauCeti.natDegree_zetaPolynomial hK hD₁
  have h2g : 2 * TauCeti.genus F K =
      if Odd D.natDegree then D.natDegree - 1 else D.natDegree - 2 := by
    split_ifs with hodd
    · have := TauCeti.two_mul_genus_add_one_eq_of_odd_sq_eq h2 hD hodd hgen hy; omega
    · have := TauCeti.two_mul_genus_add_two_eq_of_even_sq_eq h2 hD hdeg
        (Nat.not_odd_iff_even.mp hodd) hgen hy; omega
  refine ⟨L, R, TauCeti.coeff_zero_zetaPolynomial hK, hLdeg2g.trans h2g, ?_,
    hRcard.trans hLdeg2g.symm, fun α hα ↦
      TauCeti.norm_eq_sqrt_of_mem_reciprocalRoots hK hex hRprod hα (hRne α hα),
    hRprod, fun n hn ↦ ?_⟩
  · intro t ht
    rw [hLdeg2g, Nat.mul_div_cancel_left _ two_pos]
    exact TauCeti.aeval_zetaPolynomial_functional_equation hK hD₁ (E := ℂ) ht
  · linear_combination (placeDegreeDivSum_sq_eq h2 hD hdeg hgen hy hn).symm.trans (htrace n hn)

end HyperellipticTrace

/-! ### 3. Squarefree Factorization and Weil Character Sum Bounds -/

section WeilBound

/-- Monic squarefree-times-square factorization over any field $K$: every monic polynomial
$A \in K[X]$ factors as $A = D \cdot B^2$ with $D, B$ monic and $D$ squarefree. -/
theorem exists_monic_squarefree_mul_sq {K : Type*} [Field K] {A : K[X]} (hA : A.Monic) :
    ∃ D B : K[X], D.Monic ∧ B.Monic ∧ Squarefree D ∧ A = D * B ^ 2 := by
  classical
  have hprod : (UniqueFactorizationMonoid.normalizedFactors A).prod = A := by
    have h := leadingCoeff_mul_prod_normalizedFactors A
    rwa [hA.leadingCoeff, C_1, one_mul] at h
  have hmem : ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors A, P.Monic ∧ Irreducible P :=
    fun P hP ↦ let h := (Polynomial.mem_normalizedFactors_iff hA.ne_zero).mp hP; ⟨h.2.1, h.1⟩
  rw [← hprod]
  refine Multiset.induction_on (UniqueFactorizationMonoid.normalizedFactors A)
    (fun _ ↦ ⟨1, 1, monic_one, monic_one, squarefree_one, by simp⟩) (fun P s ih hs ↦ ?_) hmem
  have hP := hs P (Multiset.mem_cons_self P s)
  obtain ⟨D, B, hDm, hBm, hDsq, hs_eq⟩ := ih (fun Q hQ ↦ hs Q (Multiset.mem_cons_of_mem hQ))
  rw [Multiset.prod_cons, hs_eq]
  by_cases hPD : P ∣ D
  · obtain ⟨D', hD'⟩ := hPD
    exact ⟨D', P * B, hP.1.of_mul_monic_left (hD' ▸ hDm), hP.1.mul hBm,
      (hD' ▸ hDsq).of_mul_right, by rw [hD']; ring⟩
  · exact ⟨P * D, B, hP.1.mul hDm, hBm,
      squarefree_mul_iff.mpr ⟨(hP.2.coprime_iff_not_dvd.mpr hPD).isRelPrime,
        hP.2.squarefree, hDsq⟩, by ring⟩

private lemma sum_Icc_pow_le_two_mul_pow {q m : ℕ} (hq : 2 ≤ q) :
    ∑ k ∈ Finset.Icc 1 m, q ^ k ≤ 2 * q ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by ext x; simp; omega
    rw [hins, Finset.sum_insert (by simp)]
    have hqpow : 2 * q ^ m ≤ q ^ (m + 1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hq
    omega

/-- **Divisor-count bound**: for any nonzero $A \in F[X]$ and $n \in \mathbb{N}$, the number of
monic irreducible polynomials of degree $n$ dividing $A$ satisfies
$|\{P \in \mathcal{P}_n : P \mid A\}| \cdot n \le \deg A$. -/
theorem card_monicIrreduciblesFinset_dvd_le {F : Type*} [Field F] [Finite F]
    {A : F[X]} (hA : A ≠ 0) {n : ℕ} [DecidablePred (· ∣ A)] :
    ((monicIrreduciblesFinset F n).filter (· ∣ A)).card * n ≤ A.natDegree := by
  set S := (monicIrreduciblesFinset F n).filter (· ∣ A)
  have hmon : ∀ P ∈ S, P.Monic := fun P hP ↦
    (mem_monicIrreduciblesFinset.mp (Finset.mem_filter.mp hP).1).1
  have hpair : (S : Set F[X]).Pairwise IsCoprime := fun P hP Q hQ hne ↦ by
    obtain ⟨hPm, hPi, _⟩ := mem_monicIrreduciblesFinset.mp (Finset.mem_filter.mp hP).1
    obtain ⟨hQm, hQi, _⟩ := mem_monicIrreduciblesFinset.mp (Finset.mem_filter.mp hQ).1
    exact hPi.coprime_iff_not_dvd.mpr fun hdvd ↦
      hne (eq_of_monic_of_associated hPm hQm (hPi.associated_of_dvd hQi hdvd))
  have hdvd : (∏ P ∈ S, P) ∣ A :=
    Finset.prod_dvd_of_coprime hpair fun P hP ↦ (Finset.mem_filter.mp hP).2
  have hdeg : (∏ P ∈ S, P).natDegree = S.card * n := by
    rw [natDegree_prod_of_monic S (fun P ↦ P) hmon, Finset.sum_congr rfl fun P hP ↦
      (mem_monicIrreduciblesFinset.mp (Finset.mem_filter.mp hP).1).2.2,
      Finset.sum_const, smul_eq_mul]
  rw [← hdeg]
  exact natDegree_le_of_dvd hdvd hA

/-- **Weil character sum bound (squarefree case)**: for a finite field $F$ with $(2 : F) \ne 0$,
any squarefree nonconstant $D \in F[X]$, and $n \ge 1$,
$$\left|\sum_{\substack{P \text{ monic irred.} \\ \deg P = n}} \chi_P(D)\right|
  \le \frac{(\deg D + 1)\,|F|^{n/2}}{n}.$$ -/
theorem abs_sum_quadChar_le_of_squarefree {F : Type*} [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) {D : F[X]} (hD : Squarefree D) (hdeg : 0 < D.natDegree)
    {n : ℕ} (hn : 1 ≤ n) :
    |∑ P ∈ monicIrreduciblesFinset F n, (quadChar P D : ℝ)| ≤
      ((D.natDegree : ℝ) + 1) * (Nat.card F : ℝ) ^ ((n : ℝ) / 2) / n := by
  set q : ℕ := Nat.card F
  have hq2 : 2 ≤ q := Finite.one_lt_card
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pow : (Real.sqrt q) ^ n = (q : ℝ) ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg q)]
    congr 1; ring
  have hq_half_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ ((n : ℝ) / 2) :=
    Real.one_le_rpow hq_ge1 (by positivity)
  obtain ⟨L, R, -, hLdeg, -, hRcard, hRnorm, -, htrace⟩ :=
    exists_quadReciprocalRoots_of_squarefree h2 hD hdeg
  have htr := htrace n (by omega)
  rw [← Nat.cons_self_properDivisors (by omega : n ≠ 0), Finset.sum_cons,
    Nat.div_self (by omega : 0 < n)] at htr
  simp only [pow_one] at htr
  have hmain_eq :
      (n : ℂ) * (∑ P ∈ monicIrreduciblesFinset F n, (quadChar P D : ℂ)) =
        -(R.map (· ^ n)).sum - (quadInftySign D : ℂ) ^ n -
          ∑ d ∈ n.properDivisors, (d : ℂ) *
            ∑ P ∈ monicIrreduciblesFinset F d, (quadChar P D : ℂ) ^ (n / d) := by
    linear_combination htr
  have hlhs_norm :
      ‖(n : ℂ) * (∑ P ∈ monicIrreduciblesFinset F n, (quadChar P D : ℂ))‖ =
        (n : ℝ) * |∑ P ∈ monicIrreduciblesFinset F n, (quadChar P D : ℝ)| := by
    rw [norm_mul, Complex.norm_natCast]
    congr 1
    have hsum_cast : (∑ P ∈ monicIrreduciblesFinset F n, (quadChar P D : ℂ)) =
        ((∑ P ∈ monicIrreduciblesFinset F n, (quadChar P D : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hsum_cast, Complex.norm_real, Real.norm_eq_abs]
  have hR_bound : ‖(R.map (· ^ n)).sum‖ ≤ (R.card : ℝ) * (q : ℝ) ^ ((n : ℝ) / 2) := by
    calc ‖(R.map (· ^ n)).sum‖
        ≤ ((R.map (· ^ n)).map norm).sum := norm_multiset_sum_le _
      _ = (R.map fun _ ↦ (q : ℝ) ^ ((n : ℝ) / 2)).sum := by
          rw [Multiset.map_map]; congr 1
          refine Multiset.map_congr rfl fun α hα ↦ ?_
          simp only [Function.comp_apply, norm_pow]; rw [hRnorm α hα]; exact hsqrt_pow
      _ = (R.card : ℝ) * (q : ℝ) ^ ((n : ℝ) / 2) := by
          rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
  have hR_inf_bound :
      ‖-(R.map (· ^ n)).sum - (quadInftySign D : ℂ) ^ n‖ ≤
        ((D.natDegree : ℝ) - 1) * (q : ℝ) ^ ((n : ℝ) / 2) := by
    have htri : ‖-(R.map (· ^ n)).sum - (quadInftySign D : ℂ) ^ n‖ ≤
        ‖(R.map (· ^ n)).sum‖ + ‖(quadInftySign D : ℂ) ^ n‖ :=
      (norm_sub_le _ _).trans (by rw [norm_neg])
    have hinf_le : ‖(quadInftySign D : ℂ) ^ n‖ ≤ 1 := by
      rw [norm_pow, Complex.norm_intCast]
      exact pow_le_one₀ (abs_nonneg _) (by exact_mod_cast quadInftySign_abs_le_one D)
    by_cases hodd : Odd D.natDegree
    · have hcard : (R.card : ℝ) = (D.natDegree : ℝ) - 1 := by
        rw [hRcard, hLdeg]; simp only [hodd, ↓reduceIte]
        rw [Nat.cast_sub (by omega : 1 ≤ D.natDegree), Nat.cast_one]
      have hinf0 : (quadInftySign D : ℂ) ^ n = 0 := by
        rw [quadInftySign_of_odd hodd, Int.cast_zero, zero_pow (by omega)]
      rw [hinf0, sub_zero, norm_neg, ← hcard]; exact hR_bound
    · have hdeg2 : 2 ≤ D.natDegree := by
        obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hodd; omega
      have hcard : (R.card : ℝ) = (D.natDegree : ℝ) - 2 := by
        rw [hRcard, hLdeg]; simp only [hodd, ↓reduceIte]
        rw [Nat.cast_sub hdeg2, Nat.cast_ofNat]
      have h1 : ‖(R.map (· ^ n)).sum‖ ≤ ((D.natDegree : ℝ) - 2) * (q : ℝ) ^ ((n : ℝ) / 2) :=
        hcard ▸ hR_bound
      linarith
  have hprop_bound :
      ‖∑ d ∈ n.properDivisors, (d : ℂ) *
          ∑ P ∈ monicIrreduciblesFinset F d, (quadChar P D : ℂ) ^ (n / d)‖ ≤
        2 * (q : ℝ) ^ ((n : ℝ) / 2) := by
    have hsub : n.properDivisors ⊆ Finset.Icc 1 (n / 2) := fun d hd ↦ by
      rw [Nat.mem_properDivisors] at hd; rw [Finset.mem_Icc]
      refine ⟨Nat.pos_of_dvd_of_pos hd.1 (by omega), ?_⟩
      obtain ⟨k, hk⟩ := hd.1
      have hk2 : 2 ≤ k := by rcases k with _ | _ | k <;> omega
      exact (Nat.le_div_iff_mul_le two_pos).mpr (by nlinarith)
    have hnat_sum :
        ∑ d ∈ n.properDivisors, d * monicIrreducibleCount F d ≤ 2 * q ^ (n / 2) :=
      (Finset.sum_le_sum fun d hd ↦ mul_monicIrreducibleCount_le_natCard_pow F
        (Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp hd).1 (by omega))).trans
        ((Finset.sum_le_sum_of_subset hsub).trans (sum_Icc_pow_le_two_mul_pow hq2))
    have hpow_le : (q : ℝ) ^ (n / 2) ≤ (q : ℝ) ^ ((n : ℝ) / 2) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hq_ge1 ?_
      have hdiv2R : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 2
      linarith
    calc ‖∑ d ∈ n.properDivisors, (d : ℂ) *
            ∑ P ∈ monicIrreduciblesFinset F d, (quadChar P D : ℂ) ^ (n / d)‖
        ≤ ∑ d ∈ n.properDivisors, ‖(d : ℂ) *
            ∑ P ∈ monicIrreduciblesFinset F d, (quadChar P D : ℂ) ^ (n / d)‖ := norm_sum_le _ _
      _ ≤ ∑ d ∈ n.properDivisors, ((d * monicIrreducibleCount F d : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun d _ ↦ ?_
          rw [norm_mul, Complex.norm_natCast, Nat.cast_mul]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
          calc ‖∑ P ∈ monicIrreduciblesFinset F d, (quadChar P D : ℂ) ^ (n / d)‖
              ≤ ∑ P ∈ monicIrreduciblesFinset F d, ‖(quadChar P D : ℂ) ^ (n / d)‖ :=
                norm_sum_le _ _
            _ ≤ ∑ _P ∈ monicIrreduciblesFinset F d, (1 : ℝ) := Finset.sum_le_sum fun P _ ↦ by
                rw [norm_pow, Complex.norm_intCast]
                exact pow_le_one₀ (abs_nonneg _) (by exact_mod_cast quadChar_abs_le_one P D)
            _ = (monicIrreducibleCount F d : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_monicIrreduciblesFinset]
      _ ≤ 2 * (q : ℝ) ^ (n / 2) := by rw [← Nat.cast_sum]; exact_mod_cast hnat_sum
      _ ≤ 2 * (q : ℝ) ^ ((n : ℝ) / 2) := by linarith
  have hcombined :
      (n : ℝ) * |∑ P ∈ monicIrreduciblesFinset F n, (quadChar P D : ℝ)| ≤
        ((D.natDegree : ℝ) + 1) * (q : ℝ) ^ ((n : ℝ) / 2) := by
    rw [← hlhs_norm, hmain_eq]
    have htri := norm_sub_le (-(R.map (· ^ n)).sum - (quadInftySign D : ℂ) ^ n)
      (∑ d ∈ n.properDivisors, (d : ℂ) *
        ∑ P ∈ monicIrreduciblesFinset F d, (quadChar P D : ℂ) ^ (n / d))
    linarith
  exact (le_div_iff₀ hn_pos).mpr (by linarith)

/-- **Weil character sum bound (general non-square monic case)**: for a finite field $F$ with
$(2 : F) \ne 0$, any monic non-square $A \in F[X]$, and $n \ge 1$,
$$\left|\sum_{\substack{P \text{ monic irred.} \\ \deg P = n}} \chi_P(A)\right|
  \le \frac{2\,(\deg A)\,|F|^{n/2}}{n}.$$ -/
theorem abs_sum_quadChar_le_of_not_isSquare {F : Type*} [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) {A : F[X]} (hA : A.Monic) (hnsq : ¬ IsSquare A)
    {n : ℕ} (hn : 1 ≤ n) :
    |∑ P ∈ monicIrreduciblesFinset F n, (quadChar P A : ℝ)| ≤
      2 * (A.natDegree : ℝ) * (Nat.card F : ℝ) ^ ((n : ℝ) / 2) / n := by
  classical
  obtain ⟨D, B, hDm, hBm, hDsq, hADB⟩ := exists_monic_squarefree_mul_sq hA
  have hDpos : 0 < D.natDegree := by
    by_contra h0
    have hD1 : D = 1 := eq_one_of_monic_natDegree_zero hDm (by omega)
    exact hnsq ⟨B, by rw [hADB, hD1, one_mul, sq]⟩
  have hdeg_eq : A.natDegree = D.natDegree + 2 * B.natDegree := by
    rw [hADB, hDm.natDegree_mul (hBm.pow 2), natDegree_pow]
  have hdiff :
      |∑ P ∈ monicIrreduciblesFinset F n, (quadChar P A : ℝ) -
          ∑ P ∈ monicIrreduciblesFinset F n, (quadChar P D : ℝ)| ≤
        ((monicIrreduciblesFinset F n).filter (· ∣ B)).card := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ P ∈ monicIrreduciblesFinset F n, ((quadChar P A : ℝ) - (quadChar P D : ℝ))|
        ≤ ∑ P ∈ monicIrreduciblesFinset F n, |(quadChar P A : ℝ) - (quadChar P D : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ P ∈ monicIrreduciblesFinset F n, (if P ∣ B then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun P hP ↦ by
            obtain ⟨hPm, hPi, _⟩ := mem_monicIrreduciblesFinset.mp hP
            rw [hADB, quadChar_mul_right h2 hPm, quadChar_prime_sq_right h2 hPm hPi B]
            split_ifs
            · simp only [mul_zero, Int.cast_zero, zero_sub, abs_neg]
              exact_mod_cast quadChar_abs_le_one P D
            · simp
      _ = (((monicIrreduciblesFinset F n).filter (· ∣ B)).card : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_const_zero,
            add_zero]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hBcard :
      (((monicIrreduciblesFinset F n).filter (· ∣ B)).card : ℝ) ≤ (B.natDegree : ℝ) / n := by
    rw [le_div_iff₀ hn_pos]; exact_mod_cast card_monicIrreduciblesFinset_dvd_le hBm.ne_zero (n := n)
  have hDbound := abs_sum_quadChar_le_of_squarefree h2 hDsq hDpos hn
  have htri : |∑ P ∈ monicIrreduciblesFinset F n, (quadChar P A : ℝ)| ≤
      |∑ P ∈ monicIrreduciblesFinset F n, (quadChar P D : ℝ)| +
        |∑ P ∈ monicIrreduciblesFinset F n, (quadChar P A : ℝ) -
          ∑ P ∈ monicIrreduciblesFinset F n, (quadChar P D : ℝ)| := by
    simpa [add_sub_cancel] using abs_add_le
      (∑ P ∈ monicIrreduciblesFinset F n, (quadChar P D : ℝ))
      (∑ P ∈ monicIrreduciblesFinset F n, (quadChar P A : ℝ) -
        ∑ P ∈ monicIrreduciblesFinset F n, (quadChar P D : ℝ))
  have hq_ge1 : (1 : ℝ) ≤ (Nat.card F : ℝ) ^ ((n : ℝ) / 2) :=
    Real.one_le_rpow (by exact_mod_cast (Finite.one_lt_card (α := F)).le) (by positivity)
  have hdeg_le : (D.natDegree : ℝ) + 1 + (B.natDegree : ℝ) ≤ 2 * (A.natDegree : ℝ) := by
    exact_mod_cast (by omega : D.natDegree + 1 + B.natDegree ≤ 2 * A.natDegree)
  have hnum_le :
      ((D.natDegree : ℝ) + 1) * (Nat.card F : ℝ) ^ ((n : ℝ) / 2) + (B.natDegree : ℝ) ≤
        2 * (A.natDegree : ℝ) * (Nat.card F : ℝ) ^ ((n : ℝ) / 2) := by
    have hB_le := le_mul_of_one_le_right (Nat.cast_nonneg B.natDegree) hq_ge1
    have hmul := mul_le_mul_of_nonneg_right hdeg_le (le_trans zero_le_one hq_ge1)
    linarith
  calc |∑ P ∈ monicIrreduciblesFinset F n, (quadChar P A : ℝ)|
      ≤ ((D.natDegree : ℝ) + 1) * (Nat.card F : ℝ) ^ ((n : ℝ) / 2) / n +
          (B.natDegree : ℝ) / n := by linarith
    _ = (((D.natDegree : ℝ) + 1) * (Nat.card F : ℝ) ^ ((n : ℝ) / 2) + (B.natDegree : ℝ)) / n := by
        rw [add_div]
    _ ≤ 2 * (A.natDegree : ℝ) * (Nat.card F : ℝ) ^ ((n : ℝ) / 2) / n :=
        div_le_div_of_nonneg_right hnum_le hn_pos.le

end WeilBound

/-! ### 4. Sharp Square Character Sum -/

section SquareSum

variable {F : Type*} [Field F] [Finite F]

/-- Exact evaluation of $\sum_{\deg P = n} \chi_P(A^2)$ as the count of degree-$n$ monic
irreducibles minus those dividing $A$. -/
theorem sum_quadChar_sq_eq_card_sub_dvd (h2 : (2 : F) ≠ 0) (A : F[X]) [DecidablePred (· ∣ A)]
    (n : ℕ) :
    ∑ P ∈ monicIrreduciblesFinset F n, quadChar P (A ^ 2) =
      (monicIrreducibleCount F n : ℤ) - ((monicIrreduciblesFinset F n).filter (· ∣ A)).card := by
  have hterm : ∀ P ∈ monicIrreduciblesFinset F n,
      quadChar P (A ^ 2) = (1 : ℤ) - if P ∣ A then 1 else 0 := fun P hP ↦ by
    obtain ⟨hPm, hPi, _⟩ := mem_monicIrreduciblesFinset.mp hP
    rw [quadChar_prime_sq_right h2 hPm hPi A]; split_ifs <;> norm_num
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_monicIrreduciblesFinset, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.sum_const_zero, add_zero]

/-- **Sharp two-sided bounds for square character sums**: for any nonzero $A \in F[X]$ and
$n \ge 1$ when $(2 : F) \ne 0$,
$$\pi_F(n) - \frac{\deg A}{n} \le
  \sum_{\substack{P \text{ monic irred.} \\ \deg P = n}} \chi_P(A^2) \le \pi_F(n).$$ -/
theorem sum_quadChar_sq_bounds (h2 : (2 : F) ≠ 0) {A : F[X]} (hA : A ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    (monicIrreducibleCount F n : ℝ) - (A.natDegree : ℝ) / n ≤
      ∑ P ∈ monicIrreduciblesFinset F n, (quadChar P (A ^ 2) : ℝ) ∧
    ∑ P ∈ monicIrreduciblesFinset F n, (quadChar P (A ^ 2) : ℝ) ≤
      monicIrreducibleCount F n := by
  classical
  have hsum : ∑ P ∈ monicIrreduciblesFinset F n, (quadChar P (A ^ 2) : ℝ) =
      (monicIrreducibleCount F n : ℝ) -
        (((monicIrreduciblesFinset F n).filter (· ∣ A)).card : ℝ) := by
    exact_mod_cast sum_quadChar_sq_eq_card_sub_dvd h2 A n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard_le :
      (((monicIrreduciblesFinset F n).filter (· ∣ A)).card : ℝ) ≤ (A.natDegree : ℝ) / n := by
    rw [le_div_iff₀ hn_pos]
    exact_mod_cast card_monicIrreduciblesFinset_dvd_le hA (n := n)
  rw [hsum]
  exact ⟨by linarith,
    by linarith [Nat.cast_nonneg (α := ℝ) ((monicIrreduciblesFinset F n).filter (· ∣ A)).card]⟩

end SquareSum

/-! ### 5. Concrete Finite-Field Witnesses over $\mathbb{F}_3[X]$ -/

section Witnesses

/-- Local primality witness `Fact (Nat.Prime 3)` for finite-field witnesses over $\mathbb{F}_3$. -/
local instance instQuadCharFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Over $\mathbb{F}_3[X]$, $\chi_X(X - 1) = -1$. -/
theorem quadChar_zmod_three_X_X_sub_one : quadChar (X : (ZMod 3)[X]) (X - 1) = -1 := by
  have hres : (X : (ZMod 3)[X]).resultant (X - 1) = -1 := by
    rw [← AdjoinRoot.norm_mk_eq_resultant monic_X,
      AdjoinRoot.norm_mk_eq_prod_eval (ι := Unit) (r := fun _ ↦ (0 : ZMod 3)) (by simp)]
    simp
  rw [quadChar_def, hres, Nat.card_zmod]; decide

/-- Over $\mathbb{F}_3[X]$, $\chi_{X - 1}(X) = 1$. -/
theorem quadChar_zmod_three_X_sub_one_X : quadChar (X - 1 : (ZMod 3)[X]) X = 1 := by
  have hres : (X - 1 : (ZMod 3)[X]).resultant X = 1 := by
    rw [show (X - 1 : (ZMod 3)[X]) = X - C 1 by simp,
      ← AdjoinRoot.norm_mk_eq_resultant (monic_X_sub_C (1 : ZMod 3)),
      AdjoinRoot.norm_mk_eq_prod_eval (ι := Unit) (r := fun _ ↦ (1 : ZMod 3)) (by simp)]
    simp
  rw [quadChar_def, hres, Nat.card_zmod]; decide

/-- Over $\mathbb{F}_3[X]$, $\chi_X(X) = 0$. -/
theorem quadChar_zmod_three_X_X : quadChar (X : (ZMod 3)[X]) X = 0 := by
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  exact (quadChar_prime_eq_zero_iff h2 monic_X irreducible_X X).mpr dvd_rfl

/-- Concrete witnesses for all three regimes of `Polynomial.quadInftySign` over $\mathbb{F}_3[X]$:
ramified ($X$), real split ($X^2 + 1$), and inert ($2 X^2 + 1$). -/
theorem quadInftySign_zmod_three_witness :
    quadInftySign (X : (ZMod 3)[X]) = 0 ∧
      quadInftySign (X ^ 2 + 1 : (ZMod 3)[X]) = 1 ∧
      quadInftySign (C (2 : ZMod 3) * X ^ 2 + 1) = -1 := by
  refine ⟨quadInftySign_of_odd (by simp), ?_, ?_⟩
  · have hdeg : (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    have hlc : (X ^ 2 + 1 : (ZMod 3)[X]).leadingCoeff = 1 := by
      rw [leadingCoeff, hdeg]; compute_degree!
    exact quadInftySign_of_even_isSquare (by rw [hdeg]; exact even_two)
      (by rw [hlc]; exact IsSquare.one)
  · have hdeg : (C (2 : ZMod 3) * X ^ 2 + 1).natDegree = 2 := by compute_degree!
    have hlc : (C (2 : ZMod 3) * X ^ 2 + 1).leadingCoeff = (2 : ZMod 3) := by
      rw [leadingCoeff, hdeg]; compute_degree!
    have hnsq : ¬ IsSquare (2 : ZMod 3) := by decide
    exact quadInftySign_of_even_not_isSquare (by rw [hdeg]; exact even_two)
      (by rw [hlc]; exact hnsq)

end Witnesses

end Polynomial
