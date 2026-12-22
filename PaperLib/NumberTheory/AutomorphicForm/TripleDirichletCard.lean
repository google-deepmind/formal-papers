module

public import PaperLib.NumberTheory.AutomorphicForm.CubicSchur
public import PaperLib.NumberTheory.LFunctions.Product
public import PaperLib.NumberTheory.LSeries.Uncompleted
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization

import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.Tactic.NormNum.Prime
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Basic
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Growth
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Zeros
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Values

/-!
# The Level-$1600$ Triple Quadratic Witness

Under standard Lean axioms, analytic and arithmetic building blocks for the triple product of
positive fundamental-discriminant quadratic Dirichlet characters modulo $5$, $8$, and $40$,
realizing an explicit degree-$3$ self-dual level-$1600$ $L$-function record with unit determinant,
Ramanujan Satake parameters, cubic Schur Euler coefficients, and prime-power logarithmic
derivative:

1. **Positive fundamental-discriminant characters $\chi_5, \chi_8, \chi_{40}$**:
   `AutomorphicForm.quadChar5`, `AutomorphicForm.quadChar8`, and `AutomorphicForm.quadChar40`
   realize the primitive even quadratic characters for $D = 5, 8, 40$, satisfying
   $\chi_5(q)\chi_8(q)\chi_{40}(q) = 1$ at every prime $q \nmid 1600$.
2. **Triple quadratic Satake parameters and level-$1600$ direct-product card**:
   `AutomorphicForm.tripleQuadSatake` and `AutomorphicForm.tripleQuadCard` package
   $L(s, \chi_5) L(s, \chi_8) L(s, \chi_{40})$ with conductor $1600$, gamma shifts $\{0, 0, 0\}$,
   `polarOrder = 0`, all analytic card predicates, cubic Schur coefficients, and $-\frac{L'}{L}$.

## Main declarations

- `AutomorphicForm.quadChar5`, `AutomorphicForm.quadChar8`, `AutomorphicForm.quadChar40`,
  `AutomorphicForm.quadChar_mul_eq_one_of_prime`
- `AutomorphicForm.tripleQuadSatake`, `AutomorphicForm.tripleQuadSatake_prod_eq_one`,
  `AutomorphicForm.tripleQuadSatake_inv_multiset_eq_star`,
  `AutomorphicForm.norm_tripleQuadSatake_eq_one`
- `AutomorphicForm.tripleQuadCard`, `AutomorphicForm.tripleQuadCard_coeff_eq`,
  `AutomorphicForm.tripleQuadCard_lSeriesHasSum_neg_logDeriv`

## References

* Qingfeng Sun, Hui Wang, *A $\mathrm{GL}_3$ level analog of Selberg's result for $S(t)$*,
  arXiv:2610.23201 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex ComplexConjugate Filter Finset Topology
open PaperLib.LSeries TauCeti.LFunctions TauCeti.Multiquadratic

namespace AutomorphicForm

/-! ### 1. Positive Fundamental-Discriminant Characters $\chi_5, \chi_8, \chi_{40}$ -/

/-- The integer $5$ is a fundamental discriminant. -/
theorem isFundamentalDiscr_five : Int.IsFundamentalDiscr 5 :=
  (isPrimeDiscriminant_iff.mpr (Or.inr ⟨5, Nat.prime_five, Nat.odd_iff.mpr rfl,
    (oddPrimeDiscriminant_of_mod_four_eq_one (by norm_num)).symm⟩)).isFundamentalDiscr

/-- The integer $8$ is a fundamental discriminant. -/
theorem isFundamentalDiscr_eight : Int.IsFundamentalDiscr 8 :=
  isPrimeDiscriminant_eight.isFundamentalDiscr

/-- The integer $40 = 8 \cdot 5$ is a fundamental discriminant. -/
theorem isFundamentalDiscr_forty : Int.IsFundamentalDiscr 40 :=
  isPrimeDiscriminant_eight.isFundamentalDiscr.mul isFundamentalDiscr_five
    (by decide : IsCoprime (8 : ℤ) 5)

/-- Primitive even quadratic Dirichlet character modulo $5$ attached to discriminant $5$. -/
noncomputable def quadChar5 : DirichletCharacter ℂ 5 :=
  fundamentalDiscriminantCharCast ℂ 5 isFundamentalDiscr_five

/-- Defining formula for `AutomorphicForm.quadChar5`. -/
lemma quadChar5_def : quadChar5 = fundamentalDiscriminantCharCast ℂ 5 isFundamentalDiscr_five := rfl

/-- Primitive even quadratic Dirichlet character modulo $8$ attached to discriminant $8$. -/
noncomputable def quadChar8 : DirichletCharacter ℂ 8 :=
  fundamentalDiscriminantCharCast ℂ 8 isFundamentalDiscr_eight

/-- Defining formula for `AutomorphicForm.quadChar8`. -/
lemma quadChar8_def : quadChar8 = fundamentalDiscriminantCharCast ℂ 8 isFundamentalDiscr_eight :=
  rfl

/-- Primitive even quadratic Dirichlet character modulo $40$ attached to discriminant $40$. -/
noncomputable def quadChar40 : DirichletCharacter ℂ 40 :=
  fundamentalDiscriminantCharCast ℂ 40 isFundamentalDiscr_forty

/-- Defining formula for `AutomorphicForm.quadChar40`. -/
lemma quadChar40_def :
    quadChar40 = fundamentalDiscriminantCharCast ℂ 40 isFundamentalDiscr_forty := rfl

/-- `AutomorphicForm.quadChar5` is primitive of conductor $5$. -/
theorem isPrimitive_quadChar5 : quadChar5.IsPrimitive :=
  isPrimitive_fundamentalDiscriminantCharCast isFundamentalDiscr_five

/-- `AutomorphicForm.quadChar8` is primitive of conductor $8$. -/
theorem isPrimitive_quadChar8 : quadChar8.IsPrimitive :=
  isPrimitive_fundamentalDiscriminantCharCast isFundamentalDiscr_eight

/-- `AutomorphicForm.quadChar40` is primitive of conductor $40$. -/
theorem isPrimitive_quadChar40 : quadChar40.IsPrimitive :=
  isPrimitive_fundamentalDiscriminantCharCast isFundamentalDiscr_forty

/-- `AutomorphicForm.quadChar5` is nonprincipal. -/
theorem quadChar5_ne_one : quadChar5 ≠ 1 := by
  rw [quadChar5_def, Ne, fundamentalDiscriminantCharCast_eq_one_iff]; norm_num

/-- `AutomorphicForm.quadChar8` is nonprincipal. -/
theorem quadChar8_ne_one : quadChar8 ≠ 1 := by
  rw [quadChar8_def, Ne, fundamentalDiscriminantCharCast_eq_one_iff]; norm_num

/-- `AutomorphicForm.quadChar40` is nonprincipal. -/
theorem quadChar40_ne_one : quadChar40 ≠ 1 := by
  rw [quadChar40_def, Ne, fundamentalDiscriminantCharCast_eq_one_iff]; norm_num

/-- `AutomorphicForm.quadChar5` is quadratic. -/
theorem isQuadratic_quadChar5 : quadChar5.IsQuadratic :=
  fundamentalDiscriminantCharCast_isQuadratic isFundamentalDiscr_five

/-- `AutomorphicForm.quadChar8` is quadratic. -/
theorem isQuadratic_quadChar8 : quadChar8.IsQuadratic :=
  fundamentalDiscriminantCharCast_isQuadratic isFundamentalDiscr_eight

/-- `AutomorphicForm.quadChar40` is quadratic. -/
theorem isQuadratic_quadChar40 : quadChar40.IsQuadratic :=
  fundamentalDiscriminantCharCast_isQuadratic isFundamentalDiscr_forty

private lemma even_of_pos_discr {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hpos : 0 < D) :
    (fundamentalDiscriminantCharCast ℂ D hD).Even := by
  change fundamentalDiscriminantCharCast ℂ D hD (-1) = 1
  rw [fundamentalDiscriminantCharCast_apply, fundamentalDiscriminantChar_neg_one,
    Int.sign_eq_one_of_pos hpos, Int.cast_one]

/-- `AutomorphicForm.quadChar5` is even ($\chi_5(-1) = 1$). -/
theorem even_quadChar5 : quadChar5.Even := even_of_pos_discr isFundamentalDiscr_five (by norm_num)

/-- `AutomorphicForm.quadChar8` is even ($\chi_8(-1) = 1$). -/
theorem even_quadChar8 : quadChar8.Even := even_of_pos_discr isFundamentalDiscr_eight (by norm_num)

/-- `AutomorphicForm.quadChar40` is even ($\chi_{40}(-1) = 1$). -/
theorem even_quadChar40 : quadChar40.Even :=
  even_of_pos_discr isFundamentalDiscr_forty (by norm_num)

private lemma star_apply_of_isQuadratic {M : ℕ} {χ : DirichletCharacter ℂ M}
    (hquad : χ.IsQuadratic) (x : ZMod M) : star (χ x) = χ x := by
  rcases hquad x with h | h | h <;> simp [h]

/-- `AutomorphicForm.quadChar5` takes real (conjugation-invariant) values. -/
@[simp] theorem star_quadChar5 (x : ZMod 5) : star (quadChar5 x) = quadChar5 x :=
  star_apply_of_isQuadratic isQuadratic_quadChar5 x

/-- `AutomorphicForm.quadChar8` takes real (conjugation-invariant) values. -/
@[simp] theorem star_quadChar8 (x : ZMod 8) : star (quadChar8 x) = quadChar8 x :=
  star_apply_of_isQuadratic isQuadratic_quadChar8 x

/-- `AutomorphicForm.quadChar40` takes real (conjugation-invariant) values. -/
@[simp] theorem star_quadChar40 (x : ZMod 40) : star (quadChar40 x) = quadChar40 x :=
  star_apply_of_isQuadratic isQuadratic_quadChar40 x

private lemma discrChar_natCast {D : ℤ} (hD : Int.IsFundamentalDiscr D) (n : ℕ) :
    fundamentalDiscriminantCharCast ℂ D hD n = (TauCeti.kroneckerSym D n : ℂ) := by
  rw [show ((n : ℕ) : ZMod D.natAbs) = ((n : ℤ) : ZMod D.natAbs) by simp,
    fundamentalDiscriminantCharCast_apply, fundamentalDiscriminantChar_intCast]

/-- Pointwise evaluation of `quadChar40` as `quadChar5 n * quadChar8 n` for $n \in \mathbb{N}$. -/
theorem quadChar40_natCast_eq_mul (n : ℕ) :
    quadChar40 (n : ZMod 40) = quadChar5 (n : ZMod 5) * quadChar8 (n : ZMod 8) := by
  rw [quadChar40_def, quadChar5_def, quadChar8_def, discrChar_natCast, discrChar_natCast,
    discrChar_natCast, show (40 : ℤ) = 5 * 8 by norm_num,
    TauCeti.kroneckerSym_mul_left (by norm_num) (by norm_num), Int.cast_mul]

private lemma norm_and_inv_of_kronecker {D : ℤ} (hD : Int.IsFundamentalDiscr D) {q : ℕ}
    (hcop : D.gcd q = 1) : ‖fundamentalDiscriminantCharCast ℂ D hD q‖ = 1 ∧
      (fundamentalDiscriminantCharCast ℂ D hD q)⁻¹ = fundamentalDiscriminantCharCast ℂ D hD q := by
  rw [discrChar_natCast]
  rcases TauCeti.kroneckerSym_trichotomy D q with h0 | h1 | h1
  · exact absurd hcop (TauCeti.kroneckerSym_eq_zero_iff.mp h0)
  · simp [h1]
  · simp [h1]

private lemma prime_not_dvd_1600_iff {q : ℕ} (hq : q.Prime) : ¬ q ∣ 1600 ↔ q ≠ 2 ∧ q ≠ 5 := by
  refine ⟨fun hnd ↦ ⟨fun h2 ↦ hnd (h2 ▸ by norm_num), fun h5 ↦ hnd (h5 ▸ by norm_num)⟩, ?_⟩
  rintro ⟨h2, h5⟩ hdvd
  rcases hq.dvd_mul.mp (show q ∣ 2 ^ 6 * 5 ^ 2 by simpa using hdvd) with hd2 | hd5
  · exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd2))
  · exact h5 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_five).mp (hq.dvd_of_dvd_pow hd5))

private lemma gcd_five_eq_one_of_prime {q : ℕ} (hq : q.Prime) (hq5 : q ≠ 5) : (5 : ℤ).gcd q = 1 :=
  (Int.gcd_eq_natAbs_gcd_natAbs 5 q).trans <| by
    simpa using (Nat.coprime_primes Nat.prime_five hq).mpr hq5.symm

private lemma gcd_eight_eq_one_of_prime {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) : (8 : ℤ).gcd q = 1 :=
  (Int.gcd_eq_natAbs_gcd_natAbs 8 q).trans <| by
    simpa only [Int.natAbs_natCast, show (8 : ℤ).natAbs = 2 ^ 3 from rfl] using
      ((Nat.coprime_primes Nat.prime_two hq).mpr hq2.symm).pow_left 3

private lemma gcd_forty_eq_one_of_prime {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) :
    (40 : ℤ).gcd q = 1 := by
  rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast]
  exact Nat.Coprime.mul_left (gcd_eight_eq_one_of_prime hq hq2) (gcd_five_eq_one_of_prime hq hq5)

/-- At every prime $q$ with $q \neq 2$ and $q \neq 5$ (equivalently $q \nmid 1600$), the triple
product $\chi_5(q) \chi_8(q) \chi_{40}(q)$ equals $1$. -/
theorem quadChar_mul_eq_one_of_prime {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) :
    quadChar5 q * quadChar8 q * quadChar40 q = 1 := by
  rw [quadChar5_def, quadChar8_def, quadChar40_def, discrChar_natCast, discrChar_natCast,
    discrChar_natCast]
  norm_cast
  rw [← TauCeti.kroneckerSym_mul_left (by norm_num) (by norm_num),
    ← TauCeti.kroneckerSym_mul_left (by norm_num) (by norm_num),
    show (5 * 8 * 40 : ℤ) = 40 ^ 2 by norm_num]
  exact TauCeti.kroneckerSym_sq_one (gcd_forty_eq_one_of_prime hq hq2 hq5)

/-- Ramified vanishing of $\chi_8, \chi_{40}$ at $2$ and of $\chi_5, \chi_{40}$ at $5$. -/
theorem quadChar_ramified_vanishing :
    quadChar8 (2 : ℕ) = 0 ∧ quadChar40 (2 : ℕ) = 0 ∧
      quadChar5 (5 : ℕ) = 0 ∧ quadChar40 (5 : ℕ) = 0 := by
  have h82 : quadChar8 (2 : ℕ) = 0 := by
    rw [quadChar8_def, discrChar_natCast]
    exact_mod_cast TauCeti.kroneckerSym_eq_zero_iff.mpr (by decide)
  have h55 : quadChar5 (5 : ℕ) = 0 := by
    rw [quadChar5_def, discrChar_natCast]
    exact_mod_cast TauCeti.kroneckerSym_eq_zero_iff.mpr (by decide)
  exact ⟨h82, by rw [quadChar40_natCast_eq_mul 2, h82, mul_zero],
    h55, by rw [quadChar40_natCast_eq_mul 5, h55, zero_mul]⟩

/-! ### 2. Triple Quadratic Satake Parameters and Unramified Properties -/

/-- Local Satake parameter triple $\alpha_q \in \mathbb{C}^3$ of the triple quadratic packet:
`![quadChar5 2, 0, 0]` at $q = 2$, `![quadChar8 5, 0, 0]` at $q = 5$, and
`![quadChar5 q, quadChar8 q, quadChar40 q]` elsewhere. -/
noncomputable def tripleQuadSatake (q : ℕ) : Fin 3 → ℂ :=
  if q = 2 then ![quadChar5 (2 : ℕ), 0, 0]
  else if q = 5 then ![quadChar8 (5 : ℕ), 0, 0]
  else ![quadChar5 q, quadChar8 q, quadChar40 q]

/-- Unfolding formula for `AutomorphicForm.tripleQuadSatake`. -/
lemma tripleQuadSatake_def (q : ℕ) :
    tripleQuadSatake q =
      if q = 2 then ![quadChar5 (2 : ℕ), 0, 0]
      else if q = 5 then ![quadChar8 (5 : ℕ), 0, 0]
      else ![quadChar5 q, quadChar8 q, quadChar40 q] := rfl

/-- At every $q \in \mathbb{N}$, the multiset of `tripleQuadSatake q` equals
`{quadChar5 q, quadChar8 q, quadChar40 q}` (ramified primes $2$ and $5$ included). -/
theorem multiset_tripleQuadSatake_eq (q : ℕ) :
    Multiset.ofList [tripleQuadSatake q 0, tripleQuadSatake q 1, tripleQuadSatake q 2] =
      Multiset.ofList [quadChar5 q, quadChar8 q, quadChar40 q] := by
  obtain ⟨h82, h402, h55, h405⟩ := quadChar_ramified_vanishing
  by_cases h2 : q = 2
  · subst h2; rw [tripleQuadSatake_def, ite_eq_left rfl, h82, h402]; rfl
  · by_cases h5 : q = 5
    · subst h5; rw [tripleQuadSatake_def, ite_eq_right h2, ite_eq_left rfl, h55, h405]
      exact Multiset.coe_eq_coe.mpr (List.Perm.swap (0 : ℂ) (quadChar8 (5 : ℕ)) [0])
    · simp [tripleQuadSatake_def, h2, h5]

/-- At any prime $q \nmid 1600$, the product of the three Satake parameters equals $1$. -/
theorem tripleQuadSatake_prod_eq_one {q : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ 1600) :
    tripleQuadSatake q 0 * tripleQuadSatake q 1 * tripleQuadSatake q 2 = 1 := by
  obtain ⟨h2, h5⟩ := (prime_not_dvd_1600_iff hq).mp hnd
  simp only [tripleQuadSatake_def, h2, h5, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  exact quadChar_mul_eq_one_of_prime hq h2 h5

/-- At any prime $q \nmid 1600$, each Satake parameter has unit complex norm. -/
theorem norm_tripleQuadSatake_eq_one {q : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ 1600) (j : Fin 3) :
    ‖tripleQuadSatake q j‖ = 1 := by
  obtain ⟨h2, h5⟩ := (prime_not_dvd_1600_iff hq).mp hnd
  simp only [tripleQuadSatake_def, h2, h5, ↓reduceIte]
  fin_cases j
  · exact (norm_and_inv_of_kronecker isFundamentalDiscr_five (gcd_five_eq_one_of_prime hq h5)).1
  · exact (norm_and_inv_of_kronecker isFundamentalDiscr_eight (gcd_eight_eq_one_of_prime hq h2)).1
  · exact (norm_and_inv_of_kronecker isFundamentalDiscr_forty
      (gcd_forty_eq_one_of_prime hq h2 h5)).1

/-- At any prime $q \nmid 1600$, the inverse Satake multiset over `Finset.univ.val` equals the
conjugate Satake multiset. -/
theorem tripleQuadSatake_inv_multiset_eq_star {q : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ 1600) :
    (Finset.univ : Finset (Fin 3)).val.map (fun j ↦ (tripleQuadSatake q j)⁻¹) =
      (Finset.univ : Finset (Fin 3)).val.map (fun j ↦ star (tripleQuadSatake q j)) := by
  obtain ⟨h2, h5⟩ := (prime_not_dvd_1600_iff hq).mp hnd
  refine Multiset.map_congr rfl fun j _ ↦ ?_
  simp only [tripleQuadSatake_def, h2, h5, ↓reduceIte]
  fin_cases j
  · change (quadChar5 q)⁻¹ = star (quadChar5 q); rw [star_quadChar5]
    exact (norm_and_inv_of_kronecker isFundamentalDiscr_five (gcd_five_eq_one_of_prime hq h5)).2
  · change (quadChar8 q)⁻¹ = star (quadChar8 q); rw [star_quadChar8]
    exact (norm_and_inv_of_kronecker isFundamentalDiscr_eight (gcd_eight_eq_one_of_prime hq h2)).2
  · change (quadChar40 q)⁻¹ = star (quadChar40 q); rw [star_quadChar40]
    exact (norm_and_inv_of_kronecker isFundamentalDiscr_forty
      (gcd_forty_eq_one_of_prime hq h2 h5)).2

/-- List-form multiset self-duality of `tripleQuadSatake q` at primes $q \nmid 1600$. -/
theorem tripleQuadSatake_inv_list_multiset_eq_star {q : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ 1600) :
    Multiset.ofList [(tripleQuadSatake q 0)⁻¹, (tripleQuadSatake q 1)⁻¹,
      (tripleQuadSatake q 2)⁻¹] =
      Multiset.ofList [star (tripleQuadSatake q 0), star (tripleQuadSatake q 1),
        star (tripleQuadSatake q 2)] := by
  have huniv : (Finset.univ : Finset (Fin 3)).val = Multiset.ofList [0, 1, 2] := rfl
  simpa only [huniv, Multiset.map_coe, List.map_cons, List.map_nil] using
    tripleQuadSatake_inv_multiset_eq_star hq hnd

/-! ### 3. Direct-Product Analytic Card `tripleQuadCard` of Conductor $1600$ -/

/-- The degree-$3$, level-$1600$ direct-product analytic $L$-function record
$L(s, \chi_5) L(s, \chi_8) L(s, \chi_{40})$. -/
noncomputable def tripleQuadCard : AnalyticLFunctionData :=
  dirichletData quadChar5 isPrimitive_quadChar5 *
    dirichletData quadChar8 isPrimitive_quadChar8 *
    dirichletData quadChar40 isPrimitive_quadChar40

/-- Unfolding formula for `AutomorphicForm.tripleQuadCard`. -/
lemma tripleQuadCard_def :
    tripleQuadCard =
      dirichletData quadChar5 isPrimitive_quadChar5 *
        dirichletData quadChar8 isPrimitive_quadChar8 *
        dirichletData quadChar40 isPrimitive_quadChar40 := rfl

/-- The conductor of `tripleQuadCard` is $5 \cdot 8 \cdot 40 = 1600$. -/
@[simp] theorem tripleQuadCard_conductor : (tripleQuadCard.conductor : ℕ) = 1600 := by
  simp [tripleQuadCard_def]

/-- The real archimedean shift multiset of `tripleQuadCard` is `{0, 0, 0}`. -/
@[simp] theorem tripleQuadCard_gammaR : tripleQuadCard.gammaR = {0, 0, 0} := by
  simp only [tripleQuadCard_def, AnalyticLFunctionData.mul_gammaR, dirichletData_gammaR,
    even_quadChar5, even_quadChar8, even_quadChar40, ↓reduceIte]; rfl

/-- The complex archimedean shift multiset of `tripleQuadCard` is `0` (empty). -/
@[simp] theorem tripleQuadCard_gammaC : tripleQuadCard.gammaC = 0 := by simp [tripleQuadCard_def]

/-- The degree of `tripleQuadCard` is $3$. -/
@[simp] theorem tripleQuadCard_degree : tripleQuadCard.degree = 3 := by
  simp [AnalyticLFunctionData.degree_def]

/-- `tripleQuadCard` is entire (`polarOrder = 0`). -/
@[simp] theorem tripleQuadCard_polarOrder : tripleQuadCard.polarOrder = 0 := by
  simp [tripleQuadCard_def]

/-- `tripleQuadCard` is self-dual (`tripleQuadCard.dual = tripleQuadCard`). -/
@[simp] theorem tripleQuadCard_dual : tripleQuadCard.dual = tripleQuadCard := by
  rw [tripleQuadCard_def, AnalyticLFunctionData.dual_mul, AnalyticLFunctionData.dual_mul,
    dirichletData_dual, dirichletData_dual, dirichletData_dual,
    dirichletData_inv_of_inv_eq quadChar5 isPrimitive_quadChar5 isQuadratic_quadChar5.inv,
    dirichletData_inv_of_inv_eq quadChar8 isPrimitive_quadChar8 isQuadratic_quadChar8.inv,
    dirichletData_inv_of_inv_eq quadChar40 isPrimitive_quadChar40 isQuadratic_quadChar40.inv]

/-- `tripleQuadCard` satisfies average absolute coefficient growth. -/
theorem tripleQuadCard_hasAverageCoefficientGrowth :
    tripleQuadCard.HasAverageCoefficientGrowth :=
  ((dirichletData_hasAverageCoefficientGrowth quadChar5 isPrimitive_quadChar5).mul
    (dirichletData_hasAverageCoefficientGrowth quadChar8 isPrimitive_quadChar8)).mul
    (dirichletData_hasAverageCoefficientGrowth quadChar40 isPrimitive_quadChar40)

/-- `tripleQuadCard` satisfies `HasDirichletAgreement` on $\mathrm{Re}(s) > 1$. -/
theorem tripleQuadCard_hasDirichletAgreement : tripleQuadCard.HasDirichletAgreement :=
  ((dirichletData_hasDirichletAgreement quadChar5 isPrimitive_quadChar5).mul
    (dirichletData_hasDirichletAgreement quadChar8 isPrimitive_quadChar8)
    (dirichletData_hasAverageCoefficientGrowth quadChar5 isPrimitive_quadChar5)
    (dirichletData_hasAverageCoefficientGrowth quadChar8 isPrimitive_quadChar8)).mul
    (dirichletData_hasDirichletAgreement quadChar40 isPrimitive_quadChar40)
    ((dirichletData_hasAverageCoefficientGrowth quadChar5 isPrimitive_quadChar5).mul
      (dirichletData_hasAverageCoefficientGrowth quadChar8 isPrimitive_quadChar8))
    (dirichletData_hasAverageCoefficientGrowth quadChar40 isPrimitive_quadChar40)

private lemma hm_quadCard58 :
    (dirichletData quadChar5 isPrimitive_quadChar5 *
      dirichletData quadChar8 isPrimitive_quadChar8).HasMeromorphicContinuation :=
  (dirichletData_hasMeromorphicContinuation quadChar5
    isPrimitive_quadChar5).mul_of_polarOrder_support_eq
    (dirichletData_hasMeromorphicContinuation quadChar8 isPrimitive_quadChar8) (by simp)

/-- `tripleQuadCard` satisfies `HasMeromorphicContinuation` (entire completion with no poles). -/
theorem tripleQuadCard_hasMeromorphicContinuation : tripleQuadCard.HasMeromorphicContinuation :=
  hm_quadCard58.mul_of_polarOrder_support_eq
    (dirichletData_hasMeromorphicContinuation quadChar40 isPrimitive_quadChar40) (by simp)

/-- `tripleQuadCard` satisfies the global functional equation `HasFunctionalEquation`. -/
theorem tripleQuadCard_hasFunctionalEquation : tripleQuadCard.HasFunctionalEquation :=
  ((dirichletData_hasFunctionalEquation quadChar5 isPrimitive_quadChar5).mul
    (dirichletData_hasFunctionalEquation quadChar8 isPrimitive_quadChar8)).mul
    (dirichletData_hasFunctionalEquation quadChar40 isPrimitive_quadChar40)

/-- `tripleQuadCard` has finite order (`IsFiniteOrder`). -/
theorem tripleQuadCard_isFiniteOrder : tripleQuadCard.IsFiniteOrder :=
  ((dirichletData_isFiniteOrder quadChar5 isPrimitive_quadChar5).mul
    (dirichletData_hasMeromorphicContinuation quadChar5 isPrimitive_quadChar5)
    (dirichletData_hasMeromorphicContinuation quadChar8 isPrimitive_quadChar8)
    (dirichletData_isFiniteOrder quadChar8 isPrimitive_quadChar8)).mul hm_quadCard58
    (dirichletData_hasMeromorphicContinuation quadChar40 isPrimitive_quadChar40)
    (dirichletData_isFiniteOrder quadChar40 isPrimitive_quadChar40)

/-- Nonvanishing of the completed triple quadratic $L$-function on $\mathrm{Re}(s) \ge 1$. -/
theorem tripleQuadCard_completed_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    tripleQuadCard.completed s ≠ 0 := by
  rw [tripleQuadCard_def, AnalyticLFunctionData.mul_completed_apply,
    AnalyticLFunctionData.mul_completed_apply]
  have hne {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) (h1 : χ ≠ 1) :
      (dirichletData χ hχ).completed s ≠ 0 := by
    rw [← congrFun (dirichletData_entireCompletion_of_ne_one χ hχ h1) s]
    exact dirichletData_entireCompletion_ne_zero_of_one_le_re χ hχ hs
  exact mul_ne_zero
    (mul_ne_zero (hne quadChar5 isPrimitive_quadChar5 quadChar5_ne_one)
      (hne quadChar8 isPrimitive_quadChar8 quadChar8_ne_one))
    (hne quadChar40 isPrimitive_quadChar40 quadChar40_ne_one)

/-! ### 4. Exact Cubic Schur Coefficients and Prime-Power Logarithmic Derivative -/

private lemma sum_completeSatakePoly_mul_pow_eq_cubicSchurEval {R : Type*} [CommSemiring R]
    (l : ℕ) (α β γ : R) :
    ∑ j ∈ Finset.range (l + 1), completeSatakePoly j α β * γ ^ (l - j) =
      cubicSchurEval 0 l α β γ := by
  let xℤ : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 0
  let yℤ : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 1
  let zℤ : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 2
  have hvan_ne : vandermonde3 xℤ yℤ zℤ ≠ 0 := fun h ↦ by
    have h0 := congrArg (MvPolynomial.eval ![(3 : ℤ), 2, 1]) h
    simp [vandermonde3_def, xℤ, yℤ, zℤ] at h0
  have hℤ : ∑ j ∈ Finset.range (l + 1), completeSatakePoly j xℤ yℤ * zℤ ^ (l - j) =
      cubicSchurEval 0 l xℤ yℤ zℤ := by
    refine mul_right_cancel₀ hvan_ne ?_
    rw [cubicSchurEval_mul_vandermonde3, Nat.zero_add, vandermonde3_def]
    calc (∑ j ∈ Finset.range (l + 1), completeSatakePoly j xℤ yℤ * zℤ ^ (l - j)) *
          ((xℤ - yℤ) * (xℤ - zℤ) * (yℤ - zℤ))
      _ = (∑ j ∈ Finset.range (l + 1), xℤ ^ (j + 1) * zℤ ^ (l - j) * ((xℤ - zℤ) * (yℤ - zℤ))) -
            (∑ j ∈ Finset.range (l + 1),
              yℤ ^ (j + 1) * zℤ ^ (l - j) * ((xℤ - zℤ) * (yℤ - zℤ))) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show completeSatakePoly j xℤ yℤ * zℤ ^ (l - j) * ((xℤ - yℤ) * (xℤ - zℤ) * (yℤ - zℤ)) =
            ((xℤ - yℤ) * completeSatakePoly j xℤ yℤ) * zℤ ^ (l - j) * ((xℤ - zℤ) * (yℤ - zℤ))
            by ring, sub_mul_completeSatakePoly]; ring
      _ = xℤ * ((xℤ - zℤ) * completeSatakePoly l xℤ zℤ) * (yℤ - zℤ) -
            yℤ * ((yℤ - zℤ) * completeSatakePoly l yℤ zℤ) * (xℤ - zℤ) := by
          congr 1 <;>
          · rw [completeSatakePoly_def, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']; ring
      _ = alternant3 (l + 2) (0 + 1) 0 xℤ yℤ zℤ := by
          rw [sub_mul_completeSatakePoly, sub_mul_completeSatakePoly, alternant3_expand]
          simp only [Nat.zero_add, pow_one, pow_zero, mul_one]; ring
  have hℕ : ∑ j ∈ Finset.range (l + 1),
      completeSatakePoly j (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℕ) (MvPolynomial.X 1) *
        (MvPolynomial.X 2) ^ (l - j) =
      cubicSchurEval 0 l (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) :=
    MvPolynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective <| by
      simpa only [map_sum, map_mul, map_pow, completeSatakePoly_def, MvPolynomial.map_X,
        map_cubicSchurEval] using hℤ
  simpa only [map_sum, map_mul, map_pow, completeSatakePoly_def, MvPolynomial.eval₂Hom_X',
    map_cubicSchurEval, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] using
    congrArg (MvPolynomial.eval₂Hom (Nat.castRingHom R) ![α, β, γ]) hℕ

private lemma conv_dirichlet_prime_pow {M₁ M₂ : ℕ}
    (χ₁ : DirichletCharacter ℂ M₁) (χ₂ : DirichletCharacter ℂ M₂) {q : ℕ} (hq : q.Prime) (l : ℕ) :
    (toArithmeticFunction (χ₁ ·) * toArithmeticFunction (χ₂ ·)) (q ^ l) =
      completeSatakePoly l (χ₁ q) (χ₂ q) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b ↦
    toArithmeticFunction (χ₁ ·) a * toArithmeticFunction (χ₂ ·) b),
    Nat.sum_divisors_prime_pow hq, completeSatakePoly_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hq.pos,
    ← χ₁.apply_eq_toArithmeticFunction_apply (pow_ne_zero _ hq.ne_zero),
    ← χ₂.apply_eq_toArithmeticFunction_apply (pow_ne_zero _ hq.ne_zero)]
  simp [Nat.cast_pow]

/-- Exact cubic Schur factorization of the Dirichlet coefficients of `tripleQuadCard`:
`tripleQuadCard.coeff 0 = 0` and at $n \neq 0$ the product over $q \mid n$ of
`cubicSchurEval 0 (n.factorization q) (tripleQuadSatake q 0) ...`. -/
theorem tripleQuadCard_coeff_eq (n : ℕ) :
    tripleQuadCard.coeff n =
      if n = 0 then 0
      else ∏ q ∈ n.primeFactors,
        cubicSchurEval 0 (n.factorization q)
          (tripleQuadSatake q 0) (tripleQuadSatake q 1) (tripleQuadSatake q 2) := by
  let f₅ : ArithmeticFunction ℂ := toArithmeticFunction (quadChar5 ·)
  let f₈ : ArithmeticFunction ℂ := toArithmeticFunction (quadChar8 ·)
  let f₄₀ : ArithmeticFunction ℂ := toArithmeticFunction (quadChar40 ·)
  rw [show tripleQuadCard.coeff = ⇑(f₅ * f₈ * f₄₀) by
    simp only [tripleQuadCard_def, AnalyticLFunctionData.mul_coeff,
      funext (dirichletData_coeff quadChar5 isPrimitive_quadChar5),
      funext (dirichletData_coeff quadChar8 isPrimitive_quadChar8),
      funext (dirichletData_coeff quadChar40 isPrimitive_quadChar40), f₅, f₈, f₄₀,
      LSeries.convolution, ArithmeticFunction.toArithmeticFunction_eq_self]]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ite_eq_right hn]
    have hmult : (f₅ * f₈ * f₄₀).IsMultiplicative :=
      (quadChar5.isMultiplicative_toArithmeticFunction.mul
        quadChar8.isMultiplicative_toArithmeticFunction).mul
        quadChar40.isMultiplicative_toArithmeticFunction
    rw [hmult.multiplicative_factorization (f₅ * f₈ * f₄₀) hn, Finsupp.prod,
      Nat.support_factorization]
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    set l := n.factorization q
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b ↦ (f₅ * f₈) a * f₄₀ b),
      Nat.sum_divisors_prime_pow hqp, cubicSchurEval_eq_of_multiset_eq 0 l
        (multiset_tripleQuadSatake_eq q), ← sum_completeSatakePoly_mul_pow_eq_cubicSchurEval]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [conv_dirichlet_prime_pow quadChar5 quadChar8 hqp j,
      Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hqp.pos]
    change completeSatakePoly j (quadChar5 q) (quadChar8 q) *
        toArithmeticFunction (quadChar40 ·) (q ^ (l - j)) = _
    rw [← quadChar40.apply_eq_toArithmeticFunction_apply (pow_ne_zero _ hqp.ne_zero),
      Nat.cast_pow, map_pow]

/-- On $\mathrm{Re}(s) > 1$, the uncompleted $L$-function of `tripleQuadCard` factors as
$L(s, \chi_5) L(s, \chi_8) L(s, \chi_{40})$. -/
theorem tripleQuadCard_lFunction_eq_mul_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    lFunction tripleQuadCard s =
      quadChar5.LFunction s * quadChar8.LFunction s * quadChar40.LFunction s := by
  have hre0 : 0 < s.re := lt_trans zero_lt_one hs
  have hγ : tripleQuadCard.gammaFactor s ≠ 0 := by
    rw [tripleQuadCard_def, AnalyticLFunctionData.gammaFactor_mul,
      AnalyticLFunctionData.gammaFactor_mul, dirichletData_gammaFactor, dirichletData_gammaFactor,
      dirichletData_gammaFactor]
    exact mul_ne_zero (mul_ne_zero (quadChar5.gammaFactor_ne_zero_of_re_pos hre0)
      (quadChar8.gammaFactor_ne_zero_of_re_pos hre0))
      (quadChar40.gammaFactor_ne_zero_of_re_pos hre0)
  rw [PaperLib.LSeries.HasDirichletAgreement.lFunction_eq_LSeries
    tripleQuadCard_hasDirichletAgreement tripleQuadCard_hasMeromorphicContinuation hs (by simp) hγ]
  have hs5 := (dirichletData_hasAverageCoefficientGrowth _ isPrimitive_quadChar5).LSeriesSummable hs
  have hs8 := (dirichletData_hasAverageCoefficientGrowth _ isPrimitive_quadChar8).LSeriesSummable hs
  have hs40 :=
    (dirichletData_hasAverageCoefficientGrowth _ isPrimitive_quadChar40).LSeriesSummable hs
  rw [tripleQuadCard_def, AnalyticLFunctionData.mul_coeff, AnalyticLFunctionData.mul_coeff,
    LSeries_convolution' (hs5.convolution hs8) hs40, LSeries_convolution' hs5 hs8,
    quadChar5.LFunction_eq_LSeries hs, quadChar8.LFunction_eq_LSeries hs,
    quadChar40.LFunction_eq_LSeries hs,
    LSeries_congr (fun hn ↦ dirichletData_coeff_of_ne_zero _ _ hn) s,
    LSeries_congr (fun hn ↦ dirichletData_coeff_of_ne_zero _ _ hn) s,
    LSeries_congr (fun hn ↦ dirichletData_coeff_of_ne_zero _ _ hn) s]

private lemma cubicPowerSum_eq_of_multiset_eq (k : ℕ) {α₁ β₁ γ₁ α₂ β₂ γ₂ : ℂ}
    (h : Multiset.ofList [α₁, β₁, γ₁] = Multiset.ofList [α₂, β₂, γ₂]) :
    cubicPowerSum k α₁ β₁ γ₁ = cubicPowerSum k α₂ β₂ γ₂ := by
  simpa only [Multiset.map_coe, List.map_cons, List.map_nil, Multiset.sum_coe, List.sum_cons,
    List.sum_nil, add_zero, cubicPowerSum_def, add_assoc] using
    congrArg (fun m : Multiset ℂ ↦ (m.map (· ^ k)).sum) h

/-- On $\mathrm{Re}(s) > 1$, $-\frac{L'}{L}(s, \text{tripleQuadCard})$ is represented by the
prime-power $L$-series weighted by $\Lambda(n)\,p_k(\alpha_{q, 0}, \alpha_{q, 1}, \alpha_{q, 2})$
at $n = q^k$. -/
theorem tripleQuadCard_lSeriesHasSum_neg_logDeriv {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum
      (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℂ) *
        (if IsPrimePow n then
          cubicPowerSum (n.factorization n.minFac)
            (tripleQuadSatake n.minFac 0) (tripleQuadSatake n.minFac 1)
            (tripleQuadSatake n.minFac 2)
        else 0))
      s (-logDeriv (lFunction tripleQuadCard) s) := by
  let L₅ : ℂ → ℂ := quadChar5.LFunction
  let L₈ : ℂ → ℂ := quadChar8.LFunction
  let L₄₀ : ℂ → ℂ := quadChar40.LFunction
  have hev : lFunction tripleQuadCard =ᶠ[𝓝 s] (L₅ * L₈ * L₄₀) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with z hz
    exact tripleQuadCard_lFunction_eq_mul_of_one_lt_re hz
  have hne5 := DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (.inl quadChar5_ne_one) hs.le
  have hne8 := DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (.inl quadChar8_ne_one) hs.le
  have hne40 := DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (.inl quadChar40_ne_one) hs.le
  have hlog : -logDeriv (lFunction tripleQuadCard) s =
      (-logDeriv L₅ s) + (-logDeriv L₈ s) + (-logDeriv L₄₀ s) := by
    have hd5 := DirichletCharacter.differentiable_LFunction quadChar5_ne_one s
    have hd8 := DirichletCharacter.differentiable_LFunction quadChar8_ne_one s
    have hd40 := DirichletCharacter.differentiable_LFunction quadChar40_ne_one s
    rw [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds, ← logDeriv_apply,
      logDeriv_mul s (show (L₅ * L₈) s ≠ 0 from mul_ne_zero hne5 hne8) hne40 (hd5.mul hd8) hd40,
      logDeriv_mul s hne5 hne8 hd5 hd8]; ring
  have hsum {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
      LSeriesHasSum (fun n ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s
        (-logDeriv χ.LFunction s) := by
    rw [χ.logDeriv_LFunction_eq_neg_LSeries hs, neg_neg]
    exact (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs).LSeriesHasSum
  rw [hlog, LSeriesHasSum_congr s _ fun {n} _ ↦ ?_]
  · exact ((hsum quadChar5).add (hsum quadChar8)).add (hsum quadChar40)
  · simp only [Pi.add_apply]
    by_cases hpp : IsPrimePow n
    · rw [ite_eq_left hpp, cubicPowerSum_eq_of_multiset_eq _ (multiset_tripleQuadSatake_eq _),
        cubicPowerSum_def]
      have hpow : n.minFac ^ n.factorization n.minFac = n := hpp.minFac_pow_factorization_eq
      have hcp {M : ℕ} (χ : DirichletCharacter ℂ M) :
          χ n = χ n.minFac ^ n.factorization n.minFac := by
        conv_lhs => rw [← hpow]; rw [Nat.cast_pow, map_pow]
      rw [hcp quadChar5, hcp quadChar8, hcp quadChar40]; ring
    · simp [hpp, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]

end AutomorphicForm
