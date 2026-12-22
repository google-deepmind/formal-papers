module

public import PaperLib.Dynamics.Complex.BlaschkeProduct
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Polynomial.Wronskian

import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Finite Blaschke Products: Polynomial Representation and Critical Locus

This module develops the polynomial numerator and denominator representation, preimage
polynomials, Wronskian and logarithmic derivative identities, critical point finiteness
($\le 2 \#A - 2$), angular positivity, unit-disc interior localization, and circle-reflection
symmetry for finite Blaschke products
$B_{u, A}(z) = u \prod_{a \in A} (z - a) / (1 - \overline{a} z)$.

## Main declarations

- `Complex.blaschkeNumer`, `Complex.blaschkeDenom`, `Complex.blaschkePreimagePoly`,
  `Complex.blaschkeLogDerivSum`, `Complex.blaschkePoleFreeDisc`,
  `Complex.blaschkeCriticalPoints`, `Complex.blaschkeCriticalValues`: polynomial numerator and
  denominator, preimage polynomial $\Pi_{u, A, w}$, logarithmic derivative sum $\Lambda_A$,
  pole-free disc, critical points, and critical values.
- `Complex.isCoprime_blaschkeNumer_blaschkeDenom`, `Complex.natDegree_blaschkePreimagePoly`,
  `Complex.blaschkeProduct_eq_iff_eval_blaschkePreimagePoly_eq_zero`,
  `Complex.hasDerivAt_blaschkeProduct`, `Complex.deriv_blaschkeProduct_eq_mul_logDerivSum`:
  coprimality, preimage degree and root localization, Wronskian derivative, and logarithmic
  derivative identity.
- `Complex.finite_blaschkeCriticalPoints`, `Complex.ncard_blaschkeCriticalPoints_le`,
  `Complex.finite_blaschkeCriticalValues`, `Complex.re_mul_deriv_div_blaschkeProduct_pos`,
  `Complex.mem_ball_of_mem_blaschkeCriticalPoints_inter_poleFreeDisc`,
  `Complex.inv_conj_mem_blaschkeCriticalPoints_iff`: finiteness ($\le 2 \#A - 2$), angular
  positivity, unit-disc interior localization, and circle-reflection symmetry of critical points.

## References

* Tamas Dozsa, Ferenc Schipp, *A generalization of the root function*, arXiv:2108.02042 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric Polynomial Set
open scoped ComplexConjugate Topology

namespace Complex

private lemma mul_conj_ofReal_sq (z : ℂ) :
    z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) :=
  (Complex.mul_conj' z).trans (Complex.ofReal_pow ‖z‖ 2).symm

private lemma conj_mul_ofReal_sq (z : ℂ) :
    starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, mul_conj_ofReal_sq]

/-! ### Polynomial representation, preimage polynomials, and logarithmic derivatives -/

section PolynomialRepresentation

/-- The polynomial numerator $P_{u, A}(X) := u \prod_{a \in A} (X - a)$ of a finite Blaschke
product. -/
noncomputable def blaschkeNumer (u : Circle) (A : Multiset ℂ) : ℂ[X] :=
  C (u : ℂ) * (A.map fun a ↦ X - C a).prod

/-- Definitional unfolding of `Complex.blaschkeNumer`. -/
theorem blaschkeNumer_def (u : Circle) (A : Multiset ℂ) :
    blaschkeNumer u A = C (u : ℂ) * (A.map fun a ↦ X - C a).prod := rfl

/-- The empty Blaschke numerator is the constant polynomial $C(u)$. -/
@[simp]
theorem blaschkeNumer_zero (u : Circle) :
    blaschkeNumer u 0 = C (u : ℂ) := by
  simp [blaschkeNumer]

/-- Inserting a zero $a$ multiplies `Complex.blaschkeNumer u A` by $X - C(a)$. -/
@[simp]
theorem blaschkeNumer_cons (u : Circle) (a : ℂ) (A : Multiset ℂ) :
    blaschkeNumer u (a ::ₘ A) = (X - C a) * blaschkeNumer u A := by
  simp only [blaschkeNumer, Multiset.map_cons, Multiset.prod_cons]
  ring

/-- Evaluating `Complex.blaschkeNumer u A` at $z \in \mathbb{C}$. -/
@[simp]
theorem eval_blaschkeNumer (u : Circle) (A : Multiset ℂ) (z : ℂ) :
    (blaschkeNumer u A).eval z = (u : ℂ) * (A.map fun a ↦ z - a).prod := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [blaschkeNumer_cons, eval_mul, eval_sub, eval_X, eval_C, ih, Multiset.map_cons,
      Multiset.prod_cons]
    ring

/-- The Blaschke numerator polynomial is always nonzero. -/
theorem blaschkeNumer_ne_zero (u : Circle) (A : Multiset ℂ) :
    blaschkeNumer u A ≠ 0 := by
  induction A using Multiset.induction_on with
  | empty => simp [Circle.coe_ne_zero]
  | cons a s ih =>
    rw [blaschkeNumer_cons]
    exact mul_ne_zero (X_sub_C_ne_zero a) ih

/-- The Blaschke numerator $P_{u, A}$ has degree $\lvert A \rvert$. -/
theorem natDegree_blaschkeNumer (u : Circle) (A : Multiset ℂ) :
    (blaschkeNumer u A).natDegree = A.card := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [blaschkeNumer_cons, natDegree_mul (X_sub_C_ne_zero a) (blaschkeNumer_ne_zero u s),
      natDegree_X_sub_C, ih, Multiset.card_cons, Nat.add_comm]

/-- The leading coefficient of `Complex.blaschkeNumer u A` is $(u : \mathbb{C})$. -/
theorem leadingCoeff_blaschkeNumer (u : Circle) (A : Multiset ℂ) :
    (blaschkeNumer u A).leadingCoeff = (u : ℂ) := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [blaschkeNumer_cons, leadingCoeff_mul, leadingCoeff_X_sub_C, ih, one_mul]

/-- The polynomial denominator $Q_A(X) := \prod_{a \in A} (1 - \overline{a} X)$ of a finite
Blaschke product. -/
noncomputable def blaschkeDenom (A : Multiset ℂ) : ℂ[X] :=
  (A.map fun a ↦ 1 - C (starRingEnd ℂ a) * X).prod

/-- Definitional unfolding of `Complex.blaschkeDenom`. -/
theorem blaschkeDenom_def (A : Multiset ℂ) :
    blaschkeDenom A = (A.map fun a ↦ 1 - C (starRingEnd ℂ a) * X).prod := rfl

/-- The empty Blaschke denominator is $1$. -/
@[simp]
theorem blaschkeDenom_zero : blaschkeDenom 0 = 1 := by
  simp [blaschkeDenom]

/-- Inserting a parameter $a$ multiplies `Complex.blaschkeDenom A` by $1 - C(\overline{a}) X$. -/
@[simp]
theorem blaschkeDenom_cons (a : ℂ) (A : Multiset ℂ) :
    blaschkeDenom (a ::ₘ A) = (1 - C (starRingEnd ℂ a) * X) * blaschkeDenom A := by
  simp [blaschkeDenom]

/-- Evaluating `Complex.blaschkeDenom A` at $z \in \mathbb{C}$. -/
@[simp]
theorem eval_blaschkeDenom (A : Multiset ℂ) (z : ℂ) :
    (blaschkeDenom A).eval z = (A.map fun a ↦ 1 - starRingEnd ℂ a * z).prod := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

/-- Evaluating `Complex.blaschkeDenom A` at $0$ always yields $1$. -/
theorem eval_blaschkeDenom_zero (A : Multiset ℂ) :
    (blaschkeDenom A).eval 0 = 1 := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

/-- `Complex.blaschkeDenom A` is always a nonzero polynomial. -/
theorem blaschkeDenom_ne_zero (A : Multiset ℂ) :
    blaschkeDenom A ≠ 0 := by
  intro h
  have h0 := congr_arg (fun p : ℂ[X] ↦ p.eval 0) h
  simp at h0

/-- Nonvanishing of `Complex.blaschkeDenom A` at $z$ is equivalent to $\overline{a} z \ne 1$ for
all $a \in A$. -/
theorem eval_blaschkeDenom_ne_zero_iff {A : Multiset ℂ} {z : ℂ} :
    (blaschkeDenom A).eval z ≠ 0 ↔ ∀ a ∈ A, starRingEnd ℂ a * z ≠ 1 := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [eval_blaschkeDenom, Multiset.map_cons, Multiset.prod_cons, ne_eq, mul_eq_zero,
      not_or, sub_eq_zero, Multiset.mem_cons, forall_eq_or_imp]
    simp only [ne_eq] at ih
    rw [← eval_blaschkeDenom, ih]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨Ne.symm h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨Ne.symm h1, h2⟩⟩

/-- The degree of `Complex.blaschkeDenom A` is at most $\lvert A \rvert$. -/
theorem natDegree_blaschkeDenom_le (A : Multiset ℂ) :
    (blaschkeDenom A).natDegree ≤ A.card := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [blaschkeDenom_cons, Multiset.card_cons]
    have hdeg : (1 - C (starRingEnd ℂ a) * X).natDegree ≤ 1 := by
      compute_degree!
    exact natDegree_mul_le.trans (by omega)

/-- The coefficient of $X^{\lvert A \rvert}$ in `Complex.blaschkeDenom A` is
$\prod_{a \in A} (-\overline{a})$. -/
theorem coeff_blaschkeDenom_card (A : Multiset ℂ) :
    (blaschkeDenom A).coeff A.card = (A.map fun a ↦ -starRingEnd ℂ a).prod := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [blaschkeDenom_cons, Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons,
      sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul]
    have h1 : (blaschkeDenom s).coeff (s.card + 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_blaschkeDenom_le s) (by omega))
    rw [h1, zero_sub, ih]
    ring

/-- The preimage polynomial $\Pi_{u, A, w}(X) := P_{u, A}(X) - w Q_A(X)$ solving
$B_{u, A}(z) = w$. -/
noncomputable def blaschkePreimagePoly (u : Circle) (A : Multiset ℂ) (w : ℂ) : ℂ[X] :=
  blaschkeNumer u A - C w * blaschkeDenom A

/-- Definitional unfolding of `Complex.blaschkePreimagePoly`. -/
theorem blaschkePreimagePoly_def (u : Circle) (A : Multiset ℂ) (w : ℂ) :
    blaschkePreimagePoly u A w = blaschkeNumer u A - C w * blaschkeDenom A := rfl

/-- Evaluating `Complex.blaschkePreimagePoly u A w` at $z \in \mathbb{C}$. -/
@[simp]
theorem eval_blaschkePreimagePoly (u : Circle) (A : Multiset ℂ) (w z : ℂ) :
    (blaschkePreimagePoly u A w).eval z =
      (blaschkeNumer u A).eval z - w * (blaschkeDenom A).eval z := by
  simp [blaschkePreimagePoly]

/-- The logarithmic derivative sum
$\Lambda_A(z) := \sum_{a \in A} \bigl((z - a)^{-1} +
\overline{a}(1 - \overline{a} z)^{-1}\bigr)$. -/
noncomputable def blaschkeLogDerivSum (A : Multiset ℂ) (z : ℂ) : ℂ :=
  (A.map fun a ↦ (z - a)⁻¹ + starRingEnd ℂ a / (1 - starRingEnd ℂ a * z)).sum

/-- Definitional unfolding of `Complex.blaschkeLogDerivSum`. -/
theorem blaschkeLogDerivSum_def (A : Multiset ℂ) (z : ℂ) :
    blaschkeLogDerivSum A z =
      (A.map fun a ↦ (z - a)⁻¹ + starRingEnd ℂ a / (1 - starRingEnd ℂ a * z)).sum := rfl

/-- The empty logarithmic derivative sum vanishes. -/
@[simp]
theorem blaschkeLogDerivSum_zero (z : ℂ) :
    blaschkeLogDerivSum 0 z = 0 := by
  simp [blaschkeLogDerivSum]

/-- Cons expansion of `Complex.blaschkeLogDerivSum`. -/
@[simp]
theorem blaschkeLogDerivSum_cons (a : ℂ) (A : Multiset ℂ) (z : ℂ) :
    blaschkeLogDerivSum (a ::ₘ A) z =
      ((z - a)⁻¹ + starRingEnd ℂ a / (1 - starRingEnd ℂ a * z)) + blaschkeLogDerivSum A z := by
  simp [blaschkeLogDerivSum]

/-- The pole-free disc
$\{z \in \mathbb{C} \mid \forall a \in A,\; \lVert a \rVert \lVert z \rVert < 1\}$. -/
def blaschkePoleFreeDisc (A : Multiset ℂ) : Set ℂ :=
  {z : ℂ | ∀ a ∈ A, ‖a‖ * ‖z‖ < 1}

/-- Definitional unfolding of `Complex.blaschkePoleFreeDisc`. -/
theorem blaschkePoleFreeDisc_def (A : Multiset ℂ) :
    blaschkePoleFreeDisc A = {z : ℂ | ∀ a ∈ A, ‖a‖ * ‖z‖ < 1} := rfl

/-- Membership characterization for `Complex.blaschkePoleFreeDisc`. -/
@[simp]
theorem mem_blaschkePoleFreeDisc {A : Multiset ℂ} {z : ℂ} :
    z ∈ blaschkePoleFreeDisc A ↔ ∀ a ∈ A, ‖a‖ * ‖z‖ < 1 := Iff.rfl

/-- For unit-disc Blaschke zeros, $\overline{B}(0, 1)$ lies inside
`Complex.blaschkePoleFreeDisc A`. -/
theorem closedBall_subset_blaschkePoleFreeDisc {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) :
    closedBall (0 : ℂ) 1 ⊆ blaschkePoleFreeDisc A := by
  intro z hz a ha
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  calc ‖a‖ * ‖z‖ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hz1 (norm_nonneg a)
    _ = ‖a‖ := mul_one _
    _ < 1 := hA a ha

/-- Every point of `Complex.blaschkePoleFreeDisc A` avoids the poles of
`Complex.blaschkeProduct u A`. -/
theorem blaschkePoleFreeDisc_subset_setOf_conj_mul_ne_one (A : Multiset ℂ) :
    blaschkePoleFreeDisc A ⊆ {z : ℂ | ∀ a ∈ A, starRingEnd ℂ a * z ≠ 1} := by
  intro z hz a ha hmul
  have hlt : ‖starRingEnd ℂ a * z‖ < 1 := by
    rw [norm_mul, RingHomIsometric.norm_map]
    exact hz a ha
  rw [hmul, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- The set of critical points of `Complex.blaschkeProduct u A` away from its poles. -/
noncomputable def blaschkeCriticalPoints (u : Circle) (A : Multiset ℂ) : Set ℂ :=
  {b : ℂ | (∀ a ∈ A, starRingEnd ℂ a * b ≠ 1) ∧ deriv (blaschkeProduct u A) b = 0}

/-- Definitional unfolding of `Complex.blaschkeCriticalPoints`. -/
theorem blaschkeCriticalPoints_def (u : Circle) (A : Multiset ℂ) :
    blaschkeCriticalPoints u A =
      {b : ℂ | (∀ a ∈ A, starRingEnd ℂ a * b ≠ 1) ∧ deriv (blaschkeProduct u A) b = 0} := rfl

/-- Membership characterization for `Complex.blaschkeCriticalPoints`. -/
@[simp]
theorem mem_blaschkeCriticalPoints {u : Circle} {A : Multiset ℂ} {b : ℂ} :
    b ∈ blaschkeCriticalPoints u A ↔
      (∀ a ∈ A, starRingEnd ℂ a * b ≠ 1) ∧ deriv (blaschkeProduct u A) b = 0 := Iff.rfl

/-- The set of critical values $B_{u, A}(\mathcal{C}_{u, A})$ of
`Complex.blaschkeProduct u A`. -/
noncomputable def blaschkeCriticalValues (u : Circle) (A : Multiset ℂ) : Set ℂ :=
  blaschkeProduct u A '' blaschkeCriticalPoints u A

/-- Definitional unfolding of `Complex.blaschkeCriticalValues`. -/
theorem blaschkeCriticalValues_def (u : Circle) (A : Multiset ℂ) :
    blaschkeCriticalValues u A = blaschkeProduct u A '' blaschkeCriticalPoints u A := rfl

/-- Membership characterization for `Complex.blaschkeCriticalValues`. -/
@[simp]
theorem mem_blaschkeCriticalValues {u : Circle} {A : Multiset ℂ} {w : ℂ} :
    w ∈ blaschkeCriticalValues u A ↔
      ∃ b ∈ blaschkeCriticalPoints u A, blaschkeProduct u A b = w := Iff.rfl

/-- Ratio representation $B_{u, A}(z) = P_{u, A}(z) / Q_A(z)$ across all $z \in \mathbb{C}$. -/
theorem blaschkeProduct_eq_eval_div_eval (u : Circle) (A : Multiset ℂ) (z : ℂ) :
    blaschkeProduct u A z = (blaschkeNumer u A).eval z / (blaschkeDenom A).eval z := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [blaschkeProduct_cons, blaschkeFactor_def, ih, eval_blaschkeNumer, eval_blaschkeDenom,
      eval_blaschkeNumer, eval_blaschkeDenom, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_cons, Multiset.prod_cons, div_mul_div_comm]
    ring

/-- For unit-disc Blaschke zeros $A$, the numerator `Complex.blaschkeNumer u A` and denominator
`Complex.blaschkeDenom A` are coprime in $\mathbb{C}[X]$. -/
theorem isCoprime_blaschkeNumer_blaschkeDenom (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) :
    IsCoprime (blaschkeNumer u A) (blaschkeDenom A) := by
  have hlin_coprime : ∀ a : ℂ, ‖a‖ < 1 → ∀ D : Multiset ℂ, IsUnitDiscBlaschkeZeros D →
      IsCoprime (X - C a) (blaschkeDenom D) := by
    intro a ha D hD
    induction D using Multiset.induction_on with
    | empty =>
      rw [blaschkeDenom_zero]
      exact isCoprime_one_right
    | cons b t iht =>
      rw [isUnitDiscBlaschkeZeros_cons] at hD
      rw [blaschkeDenom_cons]
      have hne : 1 - starRingEnd ℂ b * a ≠ 0 :=
        one_sub_conj_mul_ne_zero_of_isUnitDiscBlaschkeZeros
          (isUnitDiscBlaschkeZeros_singleton.mpr hD.1) (Multiset.mem_singleton_self b)
          (mem_closedBall_zero_iff.mpr ha.le)
      refine IsCoprime.mul_right ?_ (iht hD.2)
      refine ⟨C ((1 - starRingEnd ℂ b * a)⁻¹ * starRingEnd ℂ b),
        C ((1 - starRingEnd ℂ b * a)⁻¹), ?_⟩
      have hid : C (starRingEnd ℂ b) * (X - C a) + (1 - C (starRingEnd ℂ b) * X) =
          C (1 - starRingEnd ℂ b * a) := by
        simp only [map_sub, map_one, map_mul]
        ring
      calc C ((1 - starRingEnd ℂ b * a)⁻¹ * starRingEnd ℂ b) * (X - C a) +
            C ((1 - starRingEnd ℂ b * a)⁻¹) * (1 - C (starRingEnd ℂ b) * X)
          = C ((1 - starRingEnd ℂ b * a)⁻¹) *
              (C (starRingEnd ℂ b) * (X - C a) + (1 - C (starRingEnd ℂ b) * X)) := by
            simp only [map_mul]
            ring
        _ = C ((1 - starRingEnd ℂ b * a)⁻¹) * C (1 - starRingEnd ℂ b * a) := by rw [hid]
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hne, map_one]
  have hgen : ∀ B : Multiset ℂ, IsUnitDiscBlaschkeZeros B →
      IsCoprime (B.map fun a ↦ X - C a).prod (blaschkeDenom A) := by
    intro B hB
    induction B using Multiset.induction_on with
    | empty =>
      simp only [Multiset.map_zero, Multiset.prod_zero]
      exact isCoprime_one_left
    | cons a s ih =>
      rw [isUnitDiscBlaschkeZeros_cons] at hB
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact IsCoprime.mul_left (hlin_coprime a hB.1 A hA) (ih hB.2)
  obtain ⟨r, s, hrs⟩ := hgen A hA
  refine ⟨C ((u : ℂ)⁻¹) * r, s, ?_⟩
  rw [blaschkeNumer_def]
  calc (C ((u : ℂ)⁻¹) * r) * (C (u : ℂ) * (A.map fun a ↦ X - C a).prod) + s * blaschkeDenom A
      = (C ((u : ℂ)⁻¹) * C (u : ℂ)) * (r * (A.map fun a ↦ X - C a).prod) + s * blaschkeDenom A := by
        ring
    _ = 1 * (r * (A.map fun a ↦ X - C a).prod) + s * blaschkeDenom A := by
        rw [← map_mul, inv_mul_cancel₀ (Circle.coe_ne_zero u), map_one]
    _ = 1 := by rw [one_mul, hrs]

/-- The $\lvert A \rvert$-th coefficient of `Complex.blaschkePreimagePoly u A w` is
$u - w \prod_{a \in A} (-\overline{a})$. -/
theorem coeff_blaschkePreimagePoly_card (u : Circle) (A : Multiset ℂ) (w : ℂ) :
    (blaschkePreimagePoly u A w).coeff A.card =
      (u : ℂ) - w * (A.map fun a ↦ -starRingEnd ℂ a).prod := by
  rw [blaschkePreimagePoly_def, coeff_sub, coeff_C_mul, coeff_blaschkeDenom_card,
    ← natDegree_blaschkeNumer u A, coeff_natDegree, leadingCoeff_blaschkeNumer]

private lemma norm_prod_neg_conj_lt_one {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) :
    ‖(A.map fun a ↦ -starRingEnd ℂ a).prod‖ < 1 := by
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [isUnitDiscBlaschkeZeros_cons] at hA
  have hle : ∀ t : Multiset ℂ, IsUnitDiscBlaschkeZeros t →
      ‖(t.map fun b ↦ -starRingEnd ℂ b).prod‖ ≤ 1 := by
    intro t ht
    induction t using Multiset.induction_on with
    | empty => simp
    | cons b r ih =>
      rw [isUnitDiscBlaschkeZeros_cons] at ht
      simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul, norm_neg,
        RingHomIsometric.norm_map]
      nlinarith [ht.1, norm_nonneg b, ih ht.2,
        norm_nonneg (r.map fun c ↦ -starRingEnd ℂ c).prod]
  simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul, norm_neg,
    RingHomIsometric.norm_map]
  nlinarith [hA.1, norm_nonneg a, hle s hA.2,
    norm_nonneg (s.map fun b ↦ -starRingEnd ℂ b).prod]

/-- For nonempty unit-disc Blaschke zeros $A$ and $\lVert w \rVert \le 1$, the preimage polynomial
`Complex.blaschkePreimagePoly u A w` is nonzero of degree $\lvert A \rvert$. -/
theorem natDegree_blaschkePreimagePoly (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (blaschkePreimagePoly u A w).natDegree = A.card := by
  have hle : (blaschkePreimagePoly u A w).natDegree ≤ A.card := by
    rw [blaschkePreimagePoly_def]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (natDegree_blaschkeNumer u A).le ?_)
    exact (Polynomial.natDegree_C_mul_le w (blaschkeDenom A)).trans (natDegree_blaschkeDenom_le A)
  have hcoeff_ne : (blaschkePreimagePoly u A w).coeff A.card ≠ 0 := by
    rw [coeff_blaschkePreimagePoly_card, sub_ne_zero]
    intro heq
    have hnorm : ‖(u : ℂ)‖ = ‖w * (A.map fun a ↦ -starRingEnd ℂ a).prod‖ :=
      congr_arg norm heq
    rw [Circle.norm_coe, norm_mul] at hnorm
    have hlt : ‖w‖ * ‖(A.map fun a ↦ -starRingEnd ℂ a).prod‖ < 1 := by
      calc ‖w‖ * ‖(A.map fun a ↦ -starRingEnd ℂ a).prod‖
          ≤ 1 * ‖(A.map fun a ↦ -starRingEnd ℂ a).prod‖ :=
            mul_le_mul_of_nonneg_right hw (norm_nonneg _)
        _ = ‖(A.map fun a ↦ -starRingEnd ℂ a).prod‖ := one_mul _
        _ < 1 := norm_prod_neg_conj_lt_one hA hne
    linarith
  exact le_antisymm hle (le_natDegree_of_ne_zero hcoeff_ne)

/-- Away from the poles of $B_{u, A}$, $B_{u, A}(z) = w$ if and only if
`Complex.blaschkePreimagePoly u A w` vanishes at $z$. -/
theorem blaschkeProduct_eq_iff_eval_blaschkePreimagePoly_eq_zero (u : Circle) (A : Multiset ℂ)
    (w z : ℂ) (hden : ∀ a ∈ A, starRingEnd ℂ a * z ≠ 1) :
    blaschkeProduct u A z = w ↔ (blaschkePreimagePoly u A w).eval z = 0 := by
  have hQ : (blaschkeDenom A).eval z ≠ 0 := eval_blaschkeDenom_ne_zero_iff.mpr hden
  rw [blaschkeProduct_eq_eval_div_eval, div_eq_iff hQ, eval_blaschkePreimagePoly, sub_eq_zero]

/-- Every complex root of `Complex.blaschkePreimagePoly u A w` for $\lVert w \rVert \le 1$ lies in
the closed unit disc $\overline{B}(0, 1)$. -/
theorem norm_le_one_of_mem_roots_blaschkePreimagePoly (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {w : ℂ} (hw : ‖w‖ ≤ 1) {z : ℂ}
    (hz : z ∈ (blaschkePreimagePoly u A w).roots) :
    ‖z‖ ≤ 1 := by
  have heval : (blaschkePreimagePoly u A w).eval z = 0 := (mem_roots'.mp hz).2
  have hden : ∀ a ∈ A, starRingEnd ℂ a * z ≠ 1 := by
    intro a ha hmul
    have hQz : (blaschkeDenom A).eval z = 0 := by
      by_contra hneQ
      exact eval_blaschkeDenom_ne_zero_iff.mp hneQ a ha hmul
    have hPz : (blaschkeNumer u A).eval z = 0 := by
      rw [eval_blaschkePreimagePoly, hQz, mul_zero, sub_zero] at heval
      exact heval
    obtain ⟨r, s, hrs⟩ := isCoprime_blaschkeNumer_blaschkeDenom u hA
    have h1 := congr_arg (fun p : ℂ[X] ↦ p.eval z) hrs
    simp [hPz, hQz] at h1
  have hBz : blaschkeProduct u A z = w :=
    (blaschkeProduct_eq_iff_eval_blaschkePreimagePoly_eq_zero u A w z hden).mpr heval
  by_contra hgt
  push Not at hgt
  have h1 := one_lt_norm_blaschkeProduct u hA hne hgt hden
  rw [hBz] at h1
  linarith

/-- When $\lVert w \rVert < 1$, every complex root of `Complex.blaschkePreimagePoly u A w` lies in
the open unit disc $B(0, 1)$. -/
theorem norm_lt_one_of_mem_roots_blaschkePreimagePoly (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {w : ℂ} (hw : ‖w‖ < 1) {z : ℂ}
    (hz : z ∈ (blaschkePreimagePoly u A w).roots) :
    ‖z‖ < 1 := by
  have hle := norm_le_one_of_mem_roots_blaschkePreimagePoly u hA hne hw.le hz
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have heval : (blaschkePreimagePoly u A w).eval z = 0 := (mem_roots'.mp hz).2
  have hden : ∀ a ∈ A, starRingEnd ℂ a * z ≠ 1 :=
    closedBall_subset_setOf_conj_mul_ne_one hA (mem_closedBall_zero_iff.mpr hle)
  have hBz : blaschkeProduct u A z = w :=
    (blaschkeProduct_eq_iff_eval_blaschkePreimagePoly_eq_zero u A w z hden).mpr heval
  have h1 := norm_blaschkeProduct_eq_one u hA (mem_sphere_zero_iff_norm.mpr heq)
  rw [hBz] at h1
  linarith

/-- When $\lVert w \rVert = 1$, every complex root of `Complex.blaschkePreimagePoly u A w` lies on
the unit circle $S^1$. -/
theorem norm_eq_one_of_mem_roots_blaschkePreimagePoly (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {w : ℂ} (hw : ‖w‖ = 1) {z : ℂ}
    (hz : z ∈ (blaschkePreimagePoly u A w).roots) :
    ‖z‖ = 1 := by
  have hle := norm_le_one_of_mem_roots_blaschkePreimagePoly u hA hne hw.le hz
  refine le_antisymm hle (le_of_not_gt fun hlt ↦ ?_)
  have heval : (blaschkePreimagePoly u A w).eval z = 0 := (mem_roots'.mp hz).2
  have hden : ∀ a ∈ A, starRingEnd ℂ a * z ≠ 1 :=
    closedBall_subset_setOf_conj_mul_ne_one hA (mem_closedBall_zero_iff.mpr hle)
  have hBz : blaschkeProduct u A z = w :=
    (blaschkeProduct_eq_iff_eval_blaschkePreimagePoly_eq_zero u A w z hden).mpr heval
  have h1 := norm_blaschkeProduct_lt_one u hA hne (mem_ball_zero_iff.mpr hlt)
  rw [hBz, hw] at h1
  exact lt_irrefl 1 h1

/-- Quotient-rule / Wronskian derivative of `Complex.blaschkeProduct u A` away from its poles. -/
theorem hasDerivAt_blaschkeProduct (u : Circle) (A : Multiset ℂ) {z : ℂ}
    (hden : ∀ a ∈ A, starRingEnd ℂ a * z ≠ 1) :
    HasDerivAt (blaschkeProduct u A)
      (((blaschkeDenom A).eval z * (blaschkeNumer u A).derivative.eval z -
        (blaschkeNumer u A).eval z * (blaschkeDenom A).derivative.eval z) /
        (blaschkeDenom A).eval z ^ 2) z := by
  have hQ : (blaschkeDenom A).eval z ≠ 0 := eval_blaschkeDenom_ne_zero_iff.mpr hden
  have hdiv := Polynomial.hasDerivAt_eval_div_eval (P := blaschkeNumer u A) hQ
  have hcongr : (fun x ↦ (blaschkeNumer u A).eval x / (blaschkeDenom A).eval x) =
      blaschkeProduct u A := funext fun x ↦ (blaschkeProduct_eq_eval_div_eval u A x).symm
  rw [hcongr, Polynomial.wronskian, eval_sub, eval_mul, eval_mul,
    mul_comm ((blaschkeDenom A).derivative.eval z)] at hdiv
  exact hdiv

/-- Value of `deriv (Complex.blaschkeProduct u A)` via the polynomial Wronskian. -/
theorem deriv_blaschkeProduct_eq_wronskian (u : Circle) (A : Multiset ℂ) {z : ℂ}
    (hden : ∀ a ∈ A, starRingEnd ℂ a * z ≠ 1) :
    deriv (blaschkeProduct u A) z =
      ((blaschkeDenom A).eval z * (blaschkeNumer u A).derivative.eval z -
        (blaschkeNumer u A).eval z * (blaschkeDenom A).derivative.eval z) /
        (blaschkeDenom A).eval z ^ 2 :=
  (hasDerivAt_blaschkeProduct u A hden).deriv

private lemma hasDerivAt_blaschkeFactor (a : ℂ) {z : ℂ} (hden : starRingEnd ℂ a * z ≠ 1) :
    HasDerivAt (blaschkeFactor a) ((1 - (‖a‖ : ℂ) ^ 2) / (1 - starRingEnd ℂ a * z) ^ 2) z := by
  have h1 : 1 - starRingEnd ℂ a * z ≠ 0 := sub_ne_zero.mpr (Ne.symm hden)
  have hd_num : HasDerivAt (fun x : ℂ ↦ x - a) 1 z := (hasDerivAt_id z).sub_const a
  have hd_den : HasDerivAt (fun x : ℂ ↦ 1 - starRingEnd ℂ a * x) (-starRingEnd ℂ a) z := by
    simpa using ((hasDerivAt_id z).const_mul (starRingEnd ℂ a)).const_sub (1 : ℂ)
  have hdiv := hd_num.div hd_den h1
  have hfn : blaschkeFactor a = (fun x ↦ x - a) / (fun x ↦ 1 - starRingEnd ℂ a * x) :=
    funext (blaschkeFactor_def a)
  rw [hfn]
  convert hdiv using 1
  have hnum : 1 * (1 - starRingEnd ℂ a * z) - (z - a) * -starRingEnd ℂ a =
      1 - starRingEnd ℂ a * a := by ring
  rw [hnum, conj_mul_ofReal_sq, Complex.ofReal_pow]

/-- Logarithmic derivative formula $B_{u, A}'(z) = B_{u, A}(z) \Lambda_A(z)$ away from the zeros
and poles of $B_{u, A}$. -/
theorem deriv_blaschkeProduct_eq_mul_logDerivSum (u : Circle) (A : Multiset ℂ) {z : ℂ}
    (hden : ∀ a ∈ A, starRingEnd ℂ a * z ≠ 1) (hzero : ∀ a ∈ A, z ≠ a) :
    deriv (blaschkeProduct u A) z = blaschkeProduct u A z * blaschkeLogDerivSum A z := by
  have hmain : HasDerivAt (blaschkeProduct u A)
      (blaschkeProduct u A z * blaschkeLogDerivSum A z) z := by
    induction A using Multiset.induction_on with
    | empty =>
      have heq : blaschkeProduct u 0 = fun _ : ℂ ↦ (u : ℂ) := funext (blaschkeProduct_zero u)
      rw [heq, blaschkeLogDerivSum_zero, mul_zero]
      exact hasDerivAt_const z (u : ℂ)
    | cons a s ih =>
      have ha_den : starRingEnd ℂ a * z ≠ 1 := hden a (Multiset.mem_cons_self a s)
      have hs_den : ∀ b ∈ s, starRingEnd ℂ b * z ≠ 1 := fun b hb ↦
        hden b (Multiset.mem_cons_of_mem hb)
      have ha_ne : z ≠ a := hzero a (Multiset.mem_cons_self a s)
      have hs_ne : ∀ b ∈ s, z ≠ b := fun b hb ↦ hzero b (Multiset.mem_cons_of_mem hb)
      have h1 : 1 - starRingEnd ℂ a * z ≠ 0 := sub_ne_zero.mpr (Ne.symm ha_den)
      have h1' : 1 - z * starRingEnd ℂ a ≠ 0 := by simpa [mul_comm] using h1
      have hza : z - a ≠ 0 := sub_ne_zero.mpr ha_ne
      have hd_fac := hasDerivAt_blaschkeFactor a ha_den
      have hd_rest := ih hs_den hs_ne
      have hmul := hd_fac.mul hd_rest
      have hcongr : (blaschkeFactor a * blaschkeProduct u s) = blaschkeProduct u (a ::ₘ s) :=
        funext fun x ↦ (blaschkeProduct_cons u a s x).symm
      rw [hcongr] at hmul
      convert hmul using 1
      rw [blaschkeProduct_cons, blaschkeLogDerivSum_cons, blaschkeFactor_def,
        ← Complex.ofReal_pow, ← conj_mul_ofReal_sq a]
      field_simp [h1, h1', hza]
      ring
  exact hmain.deriv

/-- When $w \notin \mathcal{K}_{u, A}$ with $\lVert w \rVert \le 1$, all roots of
`Complex.blaschkePreimagePoly u A w` are simple (`Nodup`). -/
theorem nodup_roots_blaschkePreimagePoly (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {w : ℂ} (hw : ‖w‖ ≤ 1)
    (hwcrit : w ∉ blaschkeCriticalValues u A) :
    (blaschkePreimagePoly u A w).roots.Nodup := by
  refine Polynomial.nodup_roots_of_forall_derivative_eval_ne_zero fun z hz hderiv ↦ ?_
  have hle := norm_le_one_of_mem_roots_blaschkePreimagePoly u hA hne hw hz
  have hden : ∀ a ∈ A, starRingEnd ℂ a * z ≠ 1 :=
    closedBall_subset_setOf_conj_mul_ne_one hA (mem_closedBall_zero_iff.mpr hle)
  have heval : (blaschkePreimagePoly u A w).eval z = 0 := (mem_roots'.mp hz).2
  have hBz : blaschkeProduct u A z = w :=
    (blaschkeProduct_eq_iff_eval_blaschkePreimagePoly_eq_zero u A w z hden).mpr heval
  have hPeq : (blaschkeNumer u A).eval z = w * (blaschkeDenom A).eval z := by
    rw [eval_blaschkePreimagePoly, sub_eq_zero] at heval
    exact heval
  have hPi' : (blaschkePreimagePoly u A w).derivative.eval z =
      (blaschkeNumer u A).derivative.eval z - w * (blaschkeDenom A).derivative.eval z := by
    simp [blaschkePreimagePoly]
  rw [hPi', sub_eq_zero] at hderiv
  have hB' : deriv (blaschkeProduct u A) z = 0 := by
    rw [deriv_blaschkeProduct_eq_wronskian u A hden, hPeq, hderiv]
    ring
  exact hwcrit ⟨z, ⟨hden, hB'⟩, hBz⟩

/-- Over $\mathbb{C}$, `Complex.blaschkePreimagePoly u A w` has $\lvert A \rvert$ roots counted
with multiplicity whenever $\lVert w \rVert \le 1$. -/
theorem card_roots_blaschkePreimagePoly (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (blaschkePreimagePoly u A w).roots.card = A.card := by
  rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_blaschkePreimagePoly u hA hne hw]

/-- For every non-critical value $w \in \overline{B}(0, 1) \setminus \mathcal{K}_{u, A}$,
$B_{u, A}$ has exact fiber cardinality $\lvert A \rvert$ in $\overline{B}(0, 1)$. -/
theorem card_preimage_blaschkeProduct_eq (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {w : ℂ} (hw : ‖w‖ ≤ 1)
    (hwcrit : w ∉ blaschkeCriticalValues u A) :
    {z ∈ closedBall (0 : ℂ) 1 | blaschkeProduct u A z = w}.ncard = A.card := by
  have hpoly_ne : blaschkePreimagePoly u A w ≠ 0 := by
    intro h0
    have hdeg := natDegree_blaschkePreimagePoly u hA hne hw
    rw [h0, natDegree_zero] at hdeg
    exact hne (Multiset.card_eq_zero.mp hdeg.symm)
  have hset : {z ∈ closedBall (0 : ℂ) 1 | blaschkeProduct u A z = w} =
      ↑(blaschkePreimagePoly u A w).roots.toFinset := by
    ext z
    simp only [mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hpoly_ne, IsRoot]
    constructor
    · rintro ⟨hz, hBz⟩
      have hden := closedBall_subset_setOf_conj_mul_ne_one hA hz
      exact (blaschkeProduct_eq_iff_eval_blaschkePreimagePoly_eq_zero u A w z hden).mp hBz
    · intro heval
      have hz_mem : z ∈ (blaschkePreimagePoly u A w).roots :=
        (mem_roots hpoly_ne).mpr heval
      have hle := norm_le_one_of_mem_roots_blaschkePreimagePoly u hA hne hw hz_mem
      have hz_ball : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr hle
      have hden := closedBall_subset_setOf_conj_mul_ne_one hA hz_ball
      exact ⟨hz_ball,
        (blaschkeProduct_eq_iff_eval_blaschkePreimagePoly_eq_zero u A w z hden).mpr heval⟩
  rw [hset, ncard_coe_finset,
    Multiset.toFinset_card_of_nodup (nodup_roots_blaschkePreimagePoly u hA hne hw hwcrit),
    card_roots_blaschkePreimagePoly u hA hne hw]

end PolynomialRepresentation

/-! ### Critical locus localization, angular positivity, and reflection symmetry -/

section CriticalLocusLocalization

private lemma coeff_derivative_blaschkeNumer (u : Circle) (A : Multiset ℂ) (hne : A ≠ 0) :
    (blaschkeNumer u A).derivative.coeff (A.card - 1) = (A.card : ℂ) * (u : ℂ) := by
  have hcard : 1 ≤ A.card := Nat.one_le_iff_ne_zero.mpr (mt Multiset.card_eq_zero.mp hne)
  rw [coeff_derivative, Nat.sub_add_cancel hcard, ← natDegree_blaschkeNumer u A, coeff_natDegree,
    leadingCoeff_blaschkeNumer]
  have hcast : ((A.card - 1 : ℕ) : ℂ) + 1 = (A.card : ℂ) := by
    rw [Nat.cast_sub hcard]
    ring
  set n : ℕ := (blaschkeNumer u A).natDegree
  set w : ℂ := (u : ℂ)
  change w * (((n - 1 : ℕ) : ℂ) + 1) = (n : ℂ) * w
  have hn : n = A.card := natDegree_blaschkeNumer u A
  rw [hn, hcast]
  ring

private lemma coeff_derivative_blaschkeDenom (A : Multiset ℂ) (hne : A ≠ 0) :
    (blaschkeDenom A).derivative.coeff (A.card - 1) =
      (A.card : ℂ) * (A.map fun a ↦ -starRingEnd ℂ a).prod := by
  have hcard : 1 ≤ A.card := Nat.one_le_iff_ne_zero.mpr (mt Multiset.card_eq_zero.mp hne)
  rw [coeff_derivative, Nat.sub_add_cancel hcard, coeff_blaschkeDenom_card]
  have hcast : ((A.card - 1 : ℕ) : ℂ) + 1 = (A.card : ℂ) := by
    rw [Nat.cast_sub hcard]
    ring
  rw [hcast, mul_comm]

private lemma exists_norm_le_lt_one_of_isUnitDiscBlaschkeZeros {B : Multiset ℂ}
    (hB : IsUnitDiscBlaschkeZeros B) :
    ∃ m : ℝ, (∀ b ∈ B, ‖b‖ ≤ m) ∧ m < 1 := by
  induction B using Multiset.induction_on with
  | empty => exact ⟨0, by simp, zero_lt_one⟩
  | cons b s ih =>
    rw [isUnitDiscBlaschkeZeros_cons] at hB
    obtain ⟨m₀, hm₀_ge, hm₀_lt⟩ := ih hB.2
    refine ⟨max ‖b‖ m₀, ?_, max_lt hB.1 hm₀_lt⟩
    intro c hc
    rcases Multiset.mem_cons.mp hc with rfl | hcs
    · exact le_max_left _ _
    · exact (hm₀_ge c hcs).trans (le_max_right _ _)

private lemma wronskian_blaschke_ne_zero (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) :
    Polynomial.wronskian (blaschkeDenom A) (blaschkeNumer u A) ≠ 0 := by
  intro hW
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
  have ha_ball : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hA a ha)
  have hconst : ∀ z ∈ ball (0 : ℂ) 1, blaschkeProduct u A a = blaschkeProduct u A z := by
    intro z hz
    refine (convex_ball (0 : ℂ) 1).is_const_of_fderivWithin_eq_zero
      (differentiableOn_blaschkeProduct_ball u hA) (fun w hw ↦ ?_) ha_ball hz
    rw [fderivWithin_of_isOpen isOpen_ball hw]
    ext
    rw [fderiv_eq_smul_deriv,
      deriv_blaschkeProduct_eq_wronskian u A
        (closedBall_subset_setOf_conj_mul_ne_one hA (ball_subset_closedBall hw))]
    have hWz := congr_arg (fun p : ℂ[X] ↦ p.eval w) hW
    simp only [Polynomial.wronskian, eval_sub, eval_mul, eval_zero] at hWz
    rw [mul_comm ((blaschkeDenom A).derivative.eval w)] at hWz
    rw [hWz, zero_div, smul_zero, zero_apply]
  have hBa : blaschkeProduct u A a = 0 := (blaschkeProduct_eq_zero_iff u hA ha_ball).mpr ha
  obtain ⟨m, hm_ge, hm_lt⟩ := exists_norm_le_lt_one_of_isUnitDiscBlaschkeZeros hA
  have hm_nonneg : 0 ≤ m := le_trans (norm_nonneg a) (hm_ge a ha)
  set r₁ : ℝ := (1 + m) / 2
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
  have hr₁_lt : r₁ < 1 := by dsimp [r₁]; linarith
  set z₁ : ℂ := (r₁ : ℂ)
  have hz₁_ball : z₁ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr₁_pos.le]
    exact hr₁_lt
  have hBz₁ : blaschkeProduct u A z₁ = 0 := (hconst z₁ hz₁_ball).symm.trans hBa
  have hz₁_mem : z₁ ∈ A := (blaschkeProduct_eq_zero_iff u hA hz₁_ball).mp hBz₁
  have hle_m := hm_ge z₁ hz₁_mem
  rw [Complex.norm_real, Real.norm_of_nonneg hr₁_pos.le] at hle_m
  dsimp [r₁] at hle_m
  linarith

private lemma natDegree_wronskian_blaschke_le (u : Circle) {A : Multiset ℂ} (hne : A ≠ 0) :
    (Polynomial.wronskian (blaschkeDenom A) (blaschkeNumer u A)).natDegree ≤ 2 * A.card - 2 := by
  have hcard : 1 ≤ A.card := Nat.one_le_iff_ne_zero.mpr (mt Multiset.card_eq_zero.mp hne)
  have hP_deg : (blaschkeNumer u A).natDegree ≤ A.card := (natDegree_blaschkeNumer u A).le
  have hQ_deg : (blaschkeDenom A).natDegree ≤ A.card := natDegree_blaschkeDenom_le A
  have hP'_deg : (blaschkeNumer u A).derivative.natDegree ≤ A.card - 1 :=
    (Polynomial.natDegree_derivative_le _).trans (Nat.sub_le_sub_right hP_deg 1)
  have hQ'_deg : (blaschkeDenom A).derivative.natDegree ≤ A.card - 1 :=
    (Polynomial.natDegree_derivative_le _).trans (Nat.sub_le_sub_right hQ_deg 1)
  have hQP'_deg : ((blaschkeDenom A) * (blaschkeNumer u A).derivative).natDegree ≤
      2 * A.card - 1 :=
    natDegree_mul_le.trans (by omega)
  have hPQ'_deg : ((blaschkeDenom A).derivative * (blaschkeNumer u A)).natDegree ≤
      2 * A.card - 1 :=
    natDegree_mul_le.trans (by omega)
  set W := Polynomial.wronskian (blaschkeDenom A) (blaschkeNumer u A)
  have hW_deg : W.natDegree ≤ 2 * A.card - 1 := by
    dsimp only [W]
    rw [Polynomial.wronskian]
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le hQP'_deg hPQ'_deg)
  have htop_zero : W.coeff (2 * A.card - 1) = 0 := by
    have hcoeff_top : ∀ (n : ℕ) (F G : ℂ[X]), 1 ≤ n → F.natDegree ≤ n → G.natDegree ≤ n - 1 →
        (F * G).coeff (2 * n - 1) = F.coeff n * G.coeff (n - 1) := by
      intro n F G hn hF hG
      rw [coeff_mul]
      refine Finset.sum_eq_single (n, n - 1) ?_ ?_
      · intro ij hij hne_ij
        rw [Finset.mem_antidiagonal] at hij
        by_cases hi : n < ij.1
        · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hF hi), zero_mul]
        · have hi' : ij.1 ≤ n := not_lt.mp hi
          have hsum_eq : ij.1 + ij.2 = 2 * n - 1 := hij
          have hne_pair : ¬(ij.1 = n ∧ ij.2 = n - 1) := fun h ↦ hne_ij (Prod.ext h.1 h.2)
          have hj : n - 1 < ij.2 := by omega
          rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hG hj), mul_zero]
      · intro hnot
        exfalso
        apply hnot
        rw [Finset.mem_antidiagonal]
        omega
    dsimp only [W]
    rw [Polynomial.wronskian, coeff_sub,
      hcoeff_top A.card (blaschkeDenom A) (blaschkeNumer u A).derivative hcard hQ_deg hP'_deg,
      mul_comm (blaschkeDenom A).derivative (blaschkeNumer u A),
      hcoeff_top A.card (blaschkeNumer u A) (blaschkeDenom A).derivative hcard hP_deg hQ'_deg,
      coeff_blaschkeDenom_card, coeff_derivative_blaschkeNumer u A hne,
      coeff_derivative_blaschkeDenom A hne,
      ← natDegree_blaschkeNumer u A, coeff_natDegree, leadingCoeff_blaschkeNumer]
    ring
  by_cases hW0 : W = 0
  · simp [hW0]
  · by_contra hgt
    push Not at hgt
    have heq : W.natDegree = 2 * A.card - 1 := by omega
    have hne_lead : W.coeff W.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hW0
    exact hne_lead (heq ▸ htop_zero)

/-- Finiteness of the critical point set $\mathcal{C}_{u, A}$ for any nonempty multiset $A$ of
unit-disc Blaschke zeros. -/
theorem finite_blaschkeCriticalPoints (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) :
    (blaschkeCriticalPoints u A).Finite := by
  set W := Polynomial.wronskian (blaschkeDenom A) (blaschkeNumer u A)
  have hW0 : W ≠ 0 := wronskian_blaschke_ne_zero u hA hne
  refine (W.roots.toFinset.finite_toSet).subset fun b hb ↦ ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hW0, IsRoot]
  obtain ⟨hden, hderiv⟩ := hb
  rw [deriv_blaschkeProduct_eq_wronskian u A hden, div_eq_zero_iff] at hderiv
  have hQ : (blaschkeDenom A).eval b ≠ 0 := eval_blaschkeDenom_ne_zero_iff.mpr hden
  rcases hderiv with hW_eval | hQ2
  · dsimp only [W]
    rw [Polynomial.wronskian, eval_sub, eval_mul, eval_mul,
      mul_comm ((blaschkeDenom A).derivative.eval b)]
    exact hW_eval
  · exact absurd (sq_eq_zero_iff.mp hQ2) hQ

/-- Cardinality bound $\lvert \mathcal{C}_{u, A} \rvert \le 2 \lvert A \rvert - 2$ for the
critical points of a finite Blaschke product of degree $\lvert A \rvert \ge 1$. -/
theorem ncard_blaschkeCriticalPoints_le (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) :
    (blaschkeCriticalPoints u A).ncard ≤ 2 * A.card - 2 := by
  set W := Polynomial.wronskian (blaschkeDenom A) (blaschkeNumer u A)
  have hW0 : W ≠ 0 := wronskian_blaschke_ne_zero u hA hne
  have hsub : blaschkeCriticalPoints u A ⊆ ↑W.roots.toFinset := by
    intro b hb
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hW0, IsRoot]
    obtain ⟨hden, hderiv⟩ := hb
    rw [deriv_blaschkeProduct_eq_wronskian u A hden, div_eq_zero_iff] at hderiv
    have hQ : (blaschkeDenom A).eval b ≠ 0 := eval_blaschkeDenom_ne_zero_iff.mpr hden
    rcases hderiv with hW_eval | hQ2
    · dsimp only [W]
      rw [Polynomial.wronskian, eval_sub, eval_mul, eval_mul,
        mul_comm ((blaschkeDenom A).derivative.eval b)]
      exact hW_eval
    · exact absurd (sq_eq_zero_iff.mp hQ2) hQ
  calc (blaschkeCriticalPoints u A).ncard
      ≤ (W.roots.toFinset : Set ℂ).ncard := ncard_le_ncard hsub W.roots.toFinset.finite_toSet
    _ = W.roots.toFinset.card := ncard_coe_finset _
    _ ≤ W.roots.card := Multiset.toFinset_card_le _
    _ ≤ W.natDegree := Polynomial.card_roots' W
    _ ≤ 2 * A.card - 2 := natDegree_wronskian_blaschke_le u hne

/-- Finiteness of the critical value set $\mathcal{K}_{u, A}$ for nonempty unit-disc Blaschke
zeros $A$. -/
theorem finite_blaschkeCriticalValues (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) :
    (blaschkeCriticalValues u A).Finite :=
  (finite_blaschkeCriticalPoints u hA hne).image _

/-- Angular positivity for a single Blaschke factor:
$\mathrm{Re}\bigl(z b_a'(z) / b_a(z)\bigr) > 0$ whenever $\lVert a \rVert < \lVert z \rVert$ and
$\lVert a \rVert \lVert z \rVert < 1$. -/
theorem re_mul_deriv_div_blaschkeFactor_pos {a z : ℂ}
    (ha : ‖a‖ < ‖z‖) (hz : ‖a‖ * ‖z‖ < 1) :
    0 < (z * deriv (blaschkeFactor a) z / blaschkeFactor a z).re := by
  have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt (norm_nonneg a) ha
  have ha1 : ‖a‖ < 1 := by
    have hsq : ‖a‖ * ‖a‖ < 1 := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left ha.le (norm_nonneg a)) hz
    nlinarith [norm_nonneg a]
  have hden : starRingEnd ℂ a * z ≠ 1 := by
    intro hmul
    have hlt : ‖starRingEnd ℂ a * z‖ < 1 := by
      rw [norm_mul, RingHomIsometric.norm_map]
      exact hz
    rw [hmul, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have h1 : 1 - starRingEnd ℂ a * z ≠ 0 := sub_ne_zero.mpr (Ne.symm hden)
  have hza : z - a ≠ 0 := by
    intro h0
    rw [sub_eq_zero.mp h0] at ha
    exact lt_irrefl _ ha
  rw [(hasDerivAt_blaschkeFactor a hden).deriv, blaschkeFactor_def]
  set d : ℂ := (z - a) * (1 - starRingEnd ℂ a * z)
  have hd_ne : d ≠ 0 := mul_ne_zero hza h1
  have hquot : z * ((1 - (‖a‖ : ℂ) ^ 2) / (1 - starRingEnd ℂ a * z) ^ 2) /
      ((z - a) / (1 - starRingEnd ℂ a * z)) =
      ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * (z * starRingEnd ℂ d) / ((‖d‖ ^ 2 : ℝ) : ℂ) := by
    have h1' : 1 - z * starRingEnd ℂ a ≠ 0 := by simpa [mul_comm] using h1
    have h1c : 1 - a * starRingEnd ℂ z ≠ 0 := by
      have hmap : starRingEnd ℂ (1 - starRingEnd ℂ a * z) ≠ 0 :=
        (map_ne_zero (starRingEnd ℂ)).mpr h1
      simpa using hmap
    have hzac : starRingEnd ℂ z - starRingEnd ℂ a ≠ 0 := by
      have hmap : starRingEnd ℂ (z - a) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hza
      simpa using hmap
    rw [← mul_conj_ofReal_sq d, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
    dsimp only [d]
    simp only [map_mul, map_sub, map_one, starRingEnd_self_apply]
    field_simp [h1, h1', hza, h1c, hzac]
  rw [hquot, Complex.div_ofReal_re, Complex.re_ofReal_mul]
  refine div_pos (mul_pos (by nlinarith [norm_nonneg a]) ?_)
    (sq_pos_of_pos (norm_pos_iff.mpr hd_ne))
  have hre : (z * starRingEnd ℂ d).re =
      ‖z‖ ^ 2 * (1 + ‖a‖ ^ 2) - (1 + ‖z‖ ^ 2) * (starRingEnd ℂ a * z).re := by
    dsimp only [d]
    simp only [map_mul, map_sub, map_one, starRingEnd_self_apply]
    have hexpand : z * ((starRingEnd ℂ z - starRingEnd ℂ a) * (1 - a * starRingEnd ℂ z)) =
        (z * starRingEnd ℂ z) * (1 + a * starRingEnd ℂ a) -
          starRingEnd ℂ a * z - (z * starRingEnd ℂ z) * (a * starRingEnd ℂ z) := by
      ring
    rw [hexpand, mul_conj_ofReal_sq z, mul_conj_ofReal_sq a]
    have hconj_re : (a * starRingEnd ℂ z).re = (starRingEnd ℂ a * z).re := by
      have hc : starRingEnd ℂ (starRingEnd ℂ a * z) = a * starRingEnd ℂ z := by
        simp [mul_comm]
      rw [← hc, Complex.conj_re]
    have hmul_re : (((‖z‖ ^ 2 : ℝ) : ℂ) * (a * starRingEnd ℂ z)).re =
        ‖z‖ ^ 2 * (a * starRingEnd ℂ z).re := Complex.re_ofReal_mul _ _
    have hzz_re : (((‖z‖ ^ 2 : ℝ) : ℂ) * (1 + ((‖a‖ ^ 2 : ℝ) : ℂ))).re =
        ‖z‖ ^ 2 * (1 + ‖a‖ ^ 2) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.ofReal_re]
    simp only [Complex.sub_re, hzz_re, hmul_re, hconj_re]
    ring
  rw [hre]
  have hcs : (starRingEnd ℂ a * z).re ≤ ‖a‖ * ‖z‖ := by
    calc (starRingEnd ℂ a * z).re ≤ ‖starRingEnd ℂ a * z‖ := Complex.re_le_norm _
      _ = ‖a‖ * ‖z‖ := by rw [norm_mul, RingHomIsometric.norm_map]
  have hsub1 : 0 < ‖z‖ - ‖a‖ := sub_pos.mpr ha
  have hsub2 : 0 < 1 - ‖a‖ * ‖z‖ := sub_pos.mpr hz
  have hbound : ‖z‖ * (‖z‖ - ‖a‖) * (1 - ‖a‖ * ‖z‖) ≤
      ‖z‖ ^ 2 * (1 + ‖a‖ ^ 2) - (1 + ‖z‖ ^ 2) * (starRingEnd ℂ a * z).re := by
    nlinarith [sq_nonneg ‖z‖]
  exact lt_of_lt_of_le (mul_pos (mul_pos hz_pos hsub1) hsub2) hbound

private lemma blaschkeProduct_ne_zero_of_avoid_poles_zeros (u : Circle) {A : Multiset ℂ} {z : ℂ}
    (hden : ∀ a ∈ A, starRingEnd ℂ a * z ≠ 1) (hzero : ∀ a ∈ A, z ≠ a) :
    blaschkeProduct u A z ≠ 0 := by
  rw [blaschkeProduct_def, mul_ne_zero_iff]
  refine ⟨Circle.coe_ne_zero u, ?_⟩
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, mul_ne_zero_iff]
    refine ⟨?_, ih (fun b hb ↦ hden b (Multiset.mem_cons_of_mem hb))
      (fun b hb ↦ hzero b (Multiset.mem_cons_of_mem hb))⟩
    rw [blaschkeFactor_def, div_ne_zero_iff]
    exact ⟨sub_ne_zero.mpr (hzero a (Multiset.mem_cons_self a s)),
      sub_ne_zero.mpr (Ne.symm (hden a (Multiset.mem_cons_self a s)))⟩

/-- Angular positivity for a finite Blaschke product:
$\mathrm{Re}\bigl(z B_{u, A}'(z) / B_{u, A}(z)\bigr) > 0$ at every
$z \in \mathbb{D}^{\mathrm{pole}}_A$ satisfying $\lVert z \rVert > \lVert a \rVert$ for all
$a \in A$. -/
theorem re_mul_deriv_div_blaschkeProduct_pos (u : Circle) {A : Multiset ℂ} (hne : A ≠ 0)
    {z : ℂ} (hz_pole : z ∈ blaschkePoleFreeDisc A) (hz_gt : ∀ a ∈ A, ‖a‖ < ‖z‖) :
    0 < (z * deriv (blaschkeProduct u A) z / blaschkeProduct u A z).re := by
  have hden : ∀ a ∈ A, starRingEnd ℂ a * z ≠ 1 :=
    blaschkePoleFreeDisc_subset_setOf_conj_mul_ne_one A hz_pole
  have hzero : ∀ a ∈ A, z ≠ a := by
    intro a ha hza
    rw [hza] at hz_gt
    exact lt_irrefl _ (hz_gt a ha)
  have hB_ne : blaschkeProduct u A z ≠ 0 :=
    blaschkeProduct_ne_zero_of_avoid_poles_zeros u hden hzero
  rw [deriv_blaschkeProduct_eq_mul_logDerivSum u A hden hzero,
    mul_left_comm, mul_div_cancel_left₀ _ hB_ne]
  have hterm : ∀ a : ℂ, starRingEnd ℂ a * z ≠ 1 → z ≠ a →
      z * ((z - a)⁻¹ + starRingEnd ℂ a / (1 - starRingEnd ℂ a * z)) =
        z * deriv (blaschkeFactor a) z / blaschkeFactor a z := by
    intro a ha_den ha_ne
    have h1 : 1 - starRingEnd ℂ a * z ≠ 0 := sub_ne_zero.mpr (Ne.symm ha_den)
    have h1' : 1 - z * starRingEnd ℂ a ≠ 0 := by simpa [mul_comm] using h1
    have hza : z - a ≠ 0 := sub_ne_zero.mpr ha_ne
    rw [(hasDerivAt_blaschkeFactor a ha_den).deriv, blaschkeFactor_def,
      ← Complex.ofReal_pow, ← conj_mul_ofReal_sq a]
    field_simp [h1, h1', hza]
    ring
  obtain ⟨a₀, ha₀⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem ha₀
  have hsum_pos : ∀ t : Multiset ℂ,
      (∀ a ∈ t, ‖a‖ < ‖z‖) → (∀ a ∈ t, ‖a‖ * ‖z‖ < 1) →
      (∀ a ∈ t, starRingEnd ℂ a * z ≠ 1) → (∀ a ∈ t, z ≠ a) →
      0 ≤ (z * blaschkeLogDerivSum t z).re := by
    intro t ht_gt ht_pole ht_den ht_ne
    induction t using Multiset.induction_on with
    | empty => simp
    | cons a r ih =>
      rw [blaschkeLogDerivSum_cons, mul_add, Complex.add_re,
        hterm a (ht_den a (Multiset.mem_cons_self a r)) (ht_ne a (Multiset.mem_cons_self a r))]
      exact add_nonneg
        (re_mul_deriv_div_blaschkeFactor_pos (ht_gt a (Multiset.mem_cons_self a r))
          (ht_pole a (Multiset.mem_cons_self a r))).le
        (ih (fun b hb ↦ ht_gt b (Multiset.mem_cons_of_mem hb))
          (fun b hb ↦ ht_pole b (Multiset.mem_cons_of_mem hb))
          (fun b hb ↦ ht_den b (Multiset.mem_cons_of_mem hb))
          (fun b hb ↦ ht_ne b (Multiset.mem_cons_of_mem hb)))
  rw [blaschkeLogDerivSum_cons, mul_add, Complex.add_re,
    hterm a₀ (hden a₀ (Multiset.mem_cons_self a₀ s)) (hzero a₀ (Multiset.mem_cons_self a₀ s))]
  exact add_pos_of_pos_of_nonneg
    (re_mul_deriv_div_blaschkeFactor_pos (hz_gt a₀ (Multiset.mem_cons_self a₀ s))
      (hz_pole a₀ (Multiset.mem_cons_self a₀ s)))
    (hsum_pos s (fun b hb ↦ hz_gt b (Multiset.mem_cons_of_mem hb))
      (fun b hb ↦ hz_pole b (Multiset.mem_cons_of_mem hb))
      (fun b hb ↦ hden b (Multiset.mem_cons_of_mem hb))
      (fun b hb ↦ hzero b (Multiset.mem_cons_of_mem hb)))

/-- Nonvanishing of $B_{u, A}'(z)$ on $\{z \in \mathbb{D}^{\mathrm{pole}}_A \mid \forall a \in A,\;
\lVert a \rVert < \lVert z \rVert\}$. -/
theorem deriv_blaschkeProduct_ne_zero_of_norm_gt (u : Circle) {A : Multiset ℂ} (hne : A ≠ 0)
    {z : ℂ} (hz_pole : z ∈ blaschkePoleFreeDisc A) (hz_gt : ∀ a ∈ A, ‖a‖ < ‖z‖) :
    deriv (blaschkeProduct u A) z ≠ 0 := by
  intro hderiv
  have hpos := re_mul_deriv_div_blaschkeProduct_pos u hne hz_pole hz_gt
  rw [hderiv, mul_zero, zero_div, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Interior localization: every critical point of $B_{u, A}$ inside the pole-free disc
$\mathbb{D}^{\mathrm{pole}}_A$ lies in the open unit disc $B(0, 1)$. -/
theorem mem_ball_of_mem_blaschkeCriticalPoints_inter_poleFreeDisc (u : Circle)
    {A : Multiset ℂ} (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {b : ℂ}
    (hb : b ∈ blaschkeCriticalPoints u A ∩ blaschkePoleFreeDisc A) :
    b ∈ ball (0 : ℂ) 1 := by
  by_contra hnot
  rw [mem_ball_zero_iff, not_lt] at hnot
  have hgt : ∀ a ∈ A, ‖a‖ < ‖b‖ := fun a ha ↦ lt_of_lt_of_le (hA a ha) hnot
  exact deriv_blaschkeProduct_ne_zero_of_norm_gt u hne hb.2 hgt hb.1.2

/-- A nonconstant finite Blaschke product with unit-disc zeros has nonvanishing derivative at
every point of the unit circle $S^1$. -/
theorem deriv_blaschkeProduct_ne_zero_of_mem_sphere (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    deriv (blaschkeProduct u A) z ≠ 0 := by
  have hz_pole : z ∈ blaschkePoleFreeDisc A :=
    closedBall_subset_blaschkePoleFreeDisc hA (sphere_subset_closedBall hz)
  have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  exact deriv_blaschkeProduct_ne_zero_of_norm_gt u hne hz_pole
    (fun a ha ↦ hz1 ▸ hA a ha)

/-- Critical values inside $\overline{B}(0, 1)$ arise exclusively from critical points inside the
open unit disc $B(0, 1)$. -/
theorem blaschkeCriticalValues_inter_closedBall_eq (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) :
    blaschkeCriticalValues u A ∩ closedBall (0 : ℂ) 1 =
      blaschkeProduct u A '' (blaschkeCriticalPoints u A ∩ ball (0 : ℂ) 1) := by
  ext w
  simp only [mem_inter_iff, mem_blaschkeCriticalValues, mem_image, mem_closedBall_zero_iff,
    mem_ball_zero_iff]
  constructor
  · rintro ⟨⟨b, hb_crit, rfl⟩, hw_le⟩
    refine ⟨b, ⟨hb_crit, ?_⟩, rfl⟩
    by_contra hnot
    push Not at hnot
    rcases eq_or_lt_of_le hnot with hb1 | hb_gt
    · exact deriv_blaschkeProduct_ne_zero_of_mem_sphere u hA hne
        (mem_sphere_zero_iff_norm.mpr hb1.symm) hb_crit.2
    · have h1 := one_lt_norm_blaschkeProduct u hA hne hb_gt hb_crit.1
      linarith
  · rintro ⟨b, ⟨hb_crit, hb_lt⟩, rfl⟩
    refine ⟨⟨b, hb_crit, rfl⟩, ?_⟩
    exact (norm_blaschkeProduct_lt_one u hA hne (mem_ball_zero_iff.mpr hb_lt)).le

/-- Circle-reflection symmetry of critical points: away from poles and $0$,
$1 / \overline{b} \in \mathcal{C}_{u, A}$ if and only if $b \in \mathcal{C}_{u, A}$. -/
theorem inv_conj_mem_blaschkeCriticalPoints_iff (u : Circle) (A : Multiset ℂ) {b : ℂ}
    (hb0 : b ≠ 0) (hb_den : ∀ a ∈ A, starRingEnd ℂ a * b ≠ 1)
    (hinv_den : ∀ a ∈ A, starRingEnd ℂ a * (starRingEnd ℂ b)⁻¹ ≠ 1) :
    (starRingEnd ℂ b)⁻¹ ∈ blaschkeCriticalPoints u A ↔ b ∈ blaschkeCriticalPoints u A := by
  have hcb0 : starRingEnd ℂ b ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hb0
  have hb_zero : ∀ a ∈ A, b ≠ a := by
    intro a ha hba
    subst hba
    exact hinv_den b ha (mul_inv_cancel₀ hcb0)
  have hinv_zero : ∀ a ∈ A, (starRingEnd ℂ b)⁻¹ ≠ a := by
    intro a ha hinva
    have hconj : starRingEnd ℂ a = b⁻¹ := by
      have hc := congr_arg (starRingEnd ℂ) hinva
      simpa using hc.symm
    exact hb_den a ha (by rw [hconj, inv_mul_cancel₀ hb0])
  have hlog_gen : ∀ B : Multiset ℂ,
      (∀ a ∈ B, starRingEnd ℂ a * b ≠ 1) →
      (∀ a ∈ B, starRingEnd ℂ a * (starRingEnd ℂ b)⁻¹ ≠ 1) →
      (∀ a ∈ B, b ≠ a) → (∀ a ∈ B, (starRingEnd ℂ b)⁻¹ ≠ a) →
      blaschkeLogDerivSum B (starRingEnd ℂ b)⁻¹ =
        (starRingEnd ℂ b) ^ 2 * starRingEnd ℂ (blaschkeLogDerivSum B b) := by
    intro B hB_den hB_inv_den hB_zero hB_inv_zero
    induction B using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [blaschkeLogDerivSum_cons, blaschkeLogDerivSum_cons, map_add, mul_add,
        ih (fun c hc ↦ hB_den c (Multiset.mem_cons_of_mem hc))
          (fun c hc ↦ hB_inv_den c (Multiset.mem_cons_of_mem hc))
          (fun c hc ↦ hB_zero c (Multiset.mem_cons_of_mem hc))
          (fun c hc ↦ hB_inv_zero c (Multiset.mem_cons_of_mem hc))]
      congr 1
      have h1 : 1 - starRingEnd ℂ a * b ≠ 0 :=
        sub_ne_zero.mpr (Ne.symm (hB_den a (Multiset.mem_cons_self a s)))
      have h2 : 1 - starRingEnd ℂ a * (starRingEnd ℂ b)⁻¹ ≠ 0 :=
        sub_ne_zero.mpr (Ne.symm (hB_inv_den a (Multiset.mem_cons_self a s)))
      have h3 : b - a ≠ 0 := sub_ne_zero.mpr (hB_zero a (Multiset.mem_cons_self a s))
      have h4 : (starRingEnd ℂ b)⁻¹ - a ≠ 0 :=
        sub_ne_zero.mpr (hB_inv_zero a (Multiset.mem_cons_self a s))
      have h1c : starRingEnd ℂ b - starRingEnd ℂ a ≠ 0 := by
        have hc : starRingEnd ℂ (b - a) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr h3
        simpa using hc
      have h2c : 1 - a * starRingEnd ℂ b ≠ 0 := by
        have hc : starRingEnd ℂ (1 - starRingEnd ℂ a * b) ≠ 0 :=
          (map_ne_zero (starRingEnd ℂ)).mpr h1
        simpa using hc
      have h2c' : 1 - starRingEnd ℂ b * a ≠ 0 := by simpa [mul_comm] using h2c
      simp only [map_add, map_inv₀, map_div₀, map_sub, map_one, map_mul, starRingEnd_self_apply]
      field_simp [hcb0, h4, h2, h1c, h2c, h2c']
      ring
  have hB_b : blaschkeProduct u A b ≠ 0 :=
    blaschkeProduct_ne_zero_of_avoid_poles_zeros u hb_den hb_zero
  have hB_inv : blaschkeProduct u A (starRingEnd ℂ b)⁻¹ ≠ 0 :=
    blaschkeProduct_ne_zero_of_avoid_poles_zeros u hinv_den hinv_zero
  have hlog := hlog_gen A hb_den hinv_den hb_zero hinv_zero
  simp only [mem_blaschkeCriticalPoints]
  rw [deriv_blaschkeProduct_eq_mul_logDerivSum u A hinv_den hinv_zero,
    deriv_blaschkeProduct_eq_mul_logDerivSum u A hb_den hb_zero,
    mul_eq_zero, or_iff_right hB_inv, mul_eq_zero, or_iff_right hB_b, hlog,
    mul_eq_zero, or_iff_right (pow_ne_zero 2 hcb0), map_eq_zero]
  exact ⟨fun h ↦ ⟨hb_den, h.2⟩, fun h ↦ ⟨hinv_den, h.2⟩⟩

end CriticalLocusLocalization

/-! ### Non-vacuity and base-case witnesses -/

section Witnesses

/-- Base-case witness ($A = \{0\}$): `Complex.blaschkeNumer 1 {0} = X`, `blaschkeDenom {0} = 1`,
and `blaschkeCriticalPoints 1 {0} = ∅`. -/
theorem witness_singleton_zero :
    blaschkeNumer 1 ({(0 : ℂ)} : Multiset ℂ) = X ∧
      blaschkeDenom ({(0 : ℂ)} : Multiset ℂ) = 1 ∧
      blaschkeCriticalPoints 1 ({(0 : ℂ)} : Multiset ℂ) = ∅ := by
  refine ⟨?_, ?_, ?_⟩
  · simp [blaschkeNumer]
  · simp [blaschkeDenom]
  · ext b
    simp only [mem_blaschkeCriticalPoints, Multiset.mem_singleton, forall_eq, map_zero, zero_mul,
      mem_empty_iff_false, iff_false, not_and]
    intro _
    have hfun : blaschkeProduct 1 ({(0 : ℂ)} : Multiset ℂ) = id := by
      ext z
      simp [blaschkeProduct_singleton]
    rw [hfun]
    simp

/-- Degree-$2$ symmetric witness ($A = \{1/2, -1/2\}$): $0$ is a critical point of
$B_{1, \{1/2, -1/2\}}(z) = (z^2 - 1/4) / (1 - z^2/4)$ inside $B(0, 1)$, and the critical point
count bound $2 \lvert A \rvert - 2 = 2$ holds. -/
theorem witness_pair_half_neg_half :
    let A : Multiset ℂ := {(1 / 2 : ℂ), (-1 / 2 : ℂ)}
    IsUnitDiscBlaschkeZeros A ∧
      (0 : ℂ) ∈ blaschkeCriticalPoints 1 A ∩ ball (0 : ℂ) 1 ∧
      (blaschkeCriticalPoints 1 A).ncard ≤ 2 := by
  intro A
  have hA : IsUnitDiscBlaschkeZeros A := by
    have hA_eq : A = (1 / 2 : ℂ) ::ₘ {(-1 / 2 : ℂ)} := rfl
    rw [hA_eq, isUnitDiscBlaschkeZeros_cons, isUnitDiscBlaschkeZeros_singleton]
    norm_num
  have hne : A ≠ 0 := by simp [A]
  have hcard : A.card = 2 := by simp [A]
  refine ⟨hA, ⟨⟨?_, ?_⟩, mem_ball_self zero_lt_one⟩, ?_⟩
  · intro a _
    simp
  · have hden : ∀ a ∈ A, starRingEnd ℂ a * (0 : ℂ) ≠ 1 := fun _ _ ↦ by simp
    rw [deriv_blaschkeProduct_eq_wronskian 1 A hden]
    have hP : blaschkeNumer 1 A = (X - C (1 / 2 : ℂ)) * (X - C (-1 / 2 : ℂ)) := by
      simp [A, blaschkeNumer]
    have hQ : blaschkeDenom A =
        (1 - C (starRingEnd ℂ (1 / 2 : ℂ)) * X) * (1 - C (starRingEnd ℂ (-1 / 2 : ℂ)) * X) := by
      simp [A, blaschkeDenom]
    rw [hP, hQ]
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      mul_one, derivative_one, zero_sub, eval_sub, eval_mul, eval_add, eval_X,
      eval_C, eval_one, eval_neg, eval_zero, mul_zero, zero_add]
    norm_num
  · calc (blaschkeCriticalPoints 1 A).ncard
        ≤ 2 * A.card - 2 := ncard_blaschkeCriticalPoints_le 1 hA hne
      _ = 2 := by rw [hcard]

end Witnesses

end Complex

end
