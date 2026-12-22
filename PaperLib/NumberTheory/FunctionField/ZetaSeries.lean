module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.CurveX3SubX
public import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
public import TauCeti.FieldTheory.FunctionField.Divisor.ConstantField

import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Genus

/-!
# Effective Divisor Enumeration, the Hasse--Weil Zeta Series, and the Functional Equation

This module develops effective divisor enumeration via complete linear systems, the formal
Hasse--Weil zeta series $Z_{F/k}(T) \in \mathbb{Z}\llbracket T \rrbracket$, the cleared zeta series
$P_{F/k}(T) = (1 - T)(1 - q T) Z_{F/k}(T)$, shell Riemann--Roch duality across degrees
$0 \le n \le 2g - 2$, rationality and the $L$-polynomial $L_{F/k}(T) \in \mathbb{Z}[T]$ of exact
degree $2g$, the $q$-palindromic functional equation $L_{F/k}(t) = q^g t^{2g} L_{F/k}(1 / (q t))$,
and the class number evaluation $L_{F/k}(1) = h_F$ for an algebraic function field of one variable
$F / k$ over an exact finite constant field $k$ ($q = |k|$).

## Main declarations

* `TauCeti.Divisor.effectiveDivisorsOfDegree`, `TauCeti.Divisor.effectiveDivisorCount`,
  `TauCeti.Divisor.classDim`, `TauCeti.Divisor.classCompleteLinearSystem`,
  `TauCeti.zetaSeries`, `TauCeti.clearedZetaSeries`, `TauCeti.zetaPolynomial`.
* `TauCeti.Divisor.projectivizationEquivCompleteLinearSystem`,
  `TauCeti.Divisor.card_sub_one_mul_card_completeLinearSystem`,
  `TauCeti.Divisor.degreeZeroEquivDegreeFiber`,
  `TauCeti.Divisor.card_sub_one_mul_effectiveDivisorCount_eq_finsum`,
  `TauCeti.Divisor.card_sub_one_mul_effectiveDivisorCount_of_two_mul_genus_sub_one_le`.
* `TauCeti.Divisor.effectiveDivisorCount_ratFunc`, `TauCeti.clearedZetaSeries_ratFunc`,
  `TauCeti.zetaPolynomial_ratFunc`, `TauCeti.Divisor.canonicalInvolutionEquiv`,
  `TauCeti.Divisor.pow_mul_card_sub_one_mul_effectiveDivisorCount_sub`,
  `TauCeti.Divisor.pow_mul_effectiveDivisorCount_sub`.
* `TauCeti.coeff_clearedZetaSeries_eq_zero_of_gt`, `TauCeti.coe_zetaPolynomial`,
  `TauCeti.pow_mul_coeff_zetaPolynomial_sub`, `TauCeti.natDegree_zetaPolynomial`,
  `TauCeti.aeval_zetaPolynomial_functional_equation`, `TauCeti.eval_one_zetaPolynomial`.

## References

* Santiago Arango-Piñeros, Juan Diego Rojas, *Global Field Totients*, arXiv:2005.04521 (2020)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Polynomial
open scoped BigOperators LinearAlgebra.Projectivization

namespace TauCeti

open AlgebraicGeometry

/-! ### Effective strata, formal Hasse--Weil zeta series, and $L$-polynomial -/

section ExplicitCarrierDefs

variable (k F : Type*) [Field k] [Field F] [Algebra k F]

namespace Divisor

/-- Stratum $\mathrm{Eff}_n(F/k) = \{D \in \mathrm{Div}(F) \mid D \ge 0 \wedge \deg(D) = n\}$. -/
def effectiveDivisorsOfDegree (n : ℕ) : Set (Divisor k F) := {D | 0 ≤ D ∧ degree D = (n : ℤ)}

/-- Definitional unfolding of `Divisor.effectiveDivisorsOfDegree`. -/
lemma effectiveDivisorsOfDegree_def (n : ℕ) :
    effectiveDivisorsOfDegree k F n = {D | 0 ≤ D ∧ degree D = (n : ℤ)} := rfl

/-- Cardinality $A_n(F/k) = |\mathrm{Eff}_n(F/k)|$ (`finite_effectiveDivisorsOfDegree`). -/
noncomputable def effectiveDivisorCount (n : ℕ) : ℕ := Nat.card ↥(effectiveDivisorsOfDegree k F n)

/-- Definitional unfolding of `Divisor.effectiveDivisorCount`. -/
lemma effectiveDivisorCount_def (n : ℕ) :
    effectiveDivisorCount k F n = Nat.card ↥(effectiveDivisorsOfDegree k F n) := rfl

end Divisor

/-- Formal Hasse--Weil zeta series $Z_{F/k}(T) = \sum_{n=0}^\infty A_n(F/k) T^n$. -/
noncomputable def zetaSeries : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ (Divisor.effectiveDivisorCount k F n : ℤ)

/-- Definitional unfolding of `zetaSeries`. -/
lemma zetaSeries_def : zetaSeries k F =
    PowerSeries.mk fun n ↦ (Divisor.effectiveDivisorCount k F n : ℤ) := rfl

/-- The $n$-th coefficient of `zetaSeries k F` is `(Divisor.effectiveDivisorCount k F n : ℤ)`. -/
@[simp, grind =] lemma coeff_zetaSeries (n : ℕ) :
    (PowerSeries.coeff n) (zetaSeries k F) = (Divisor.effectiveDivisorCount k F n : ℤ) :=
  PowerSeries.coeff_mk n _

/-- The constant term of `zetaSeries k F` is `(Divisor.effectiveDivisorCount k F 0 : ℤ)`. -/
@[simp, grind =] lemma constantCoeff_zetaSeries :
    PowerSeries.constantCoeff (zetaSeries k F) = (Divisor.effectiveDivisorCount k F 0 : ℤ) :=
  PowerSeries.constantCoeff_mk

/-- Cleared zeta series $P_{F/k}(T) = (1 - T)(1 - q T) Z_{F/k}(T)$ ($q = |k|$). -/
noncomputable def clearedZetaSeries : PowerSeries ℤ :=
  (1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card k : ℤ) * PowerSeries.X) * zetaSeries k F

/-- Definitional unfolding of `clearedZetaSeries`. -/
lemma clearedZetaSeries_def : clearedZetaSeries k F =
    (1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card k : ℤ) * PowerSeries.X) * zetaSeries k F :=
  rfl

private lemma clearedZetaSeries_eq_linear_comb : clearedZetaSeries k F = zetaSeries k F -
    PowerSeries.C ((Nat.card k : ℤ) + 1) * (PowerSeries.X * zetaSeries k F) +
    PowerSeries.C (Nat.card k : ℤ) * (PowerSeries.X * (PowerSeries.X * zetaSeries k F)) := by
  rw [clearedZetaSeries_def, map_add, map_one]; ring

/-- Constant-term formula $[T^0] P_{F/k}(T) = A_0(F/k)$. -/
@[simp] theorem coeff_clearedZetaSeries_zero :
    (PowerSeries.coeff 0) (clearedZetaSeries k F) = (Divisor.effectiveDivisorCount k F 0 : ℤ) := by
  rw [clearedZetaSeries_eq_linear_comb, map_add, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_X_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_zetaSeries]; ring

/-- Linear coefficient formula $[T^1] P_{F/k}(T) = A_1(F/k) - (q + 1) A_0(F/k)$. -/
theorem coeff_clearedZetaSeries_one : (PowerSeries.coeff 1) (clearedZetaSeries k F) =
    (Divisor.effectiveDivisorCount k F 1 : ℤ) -
      ((Nat.card k : ℤ) + 1) * (Divisor.effectiveDivisorCount k F 0 : ℤ) := by
  rw [clearedZetaSeries_eq_linear_comb, map_add, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul, coeff_zetaSeries,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_zetaSeries]; ring

/-- Second-difference formula $[T^{n+2}] P_{F/k}(T) = A_{n+2} - (q + 1) A_{n+1} + q A_n$. -/
theorem coeff_clearedZetaSeries_add_two (n : ℕ) :
    (PowerSeries.coeff (n + 2)) (clearedZetaSeries k F) =
      (Divisor.effectiveDivisorCount k F (n + 2) : ℤ) -
        ((Nat.card k : ℤ) + 1) * (Divisor.effectiveDivisorCount k F (n + 1) : ℤ) +
        (Nat.card k : ℤ) * (Divisor.effectiveDivisorCount k F n : ℤ) := by
  rw [clearedZetaSeries_eq_linear_comb, map_add, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, show n + 2 = (n + 1) + 1 from rfl, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, coeff_zetaSeries, coeff_zetaSeries,
    coeff_zetaSeries]

/-- Hasse--Weil $L$-polynomial $L_{F/k}(T) = \sum_{i=0}^{2g} ([T^i] P_{F/k}(T)) T^i$. -/
noncomputable def zetaPolynomial : ℤ[X] :=
  ∑ i ∈ Finset.range (2 * genus k F + 1),
    Polynomial.monomial i ((PowerSeries.coeff i) (clearedZetaSeries k F))

/-- Definitional unfolding of `zetaPolynomial`. -/
lemma zetaPolynomial_def : zetaPolynomial k F =
    ∑ i ∈ Finset.range (2 * genus k F + 1),
      Polynomial.monomial i ((PowerSeries.coeff i) (clearedZetaSeries k F)) := rfl

/-- Coefficient formula for `zetaPolynomial`: matches `clearedZetaSeries` up to `2 * genus k F`,
and vanishes above. -/
@[simp, grind =] theorem coeff_zetaPolynomial (i : ℕ) : (zetaPolynomial k F).coeff i =
    if i ≤ 2 * genus k F then (PowerSeries.coeff i) (clearedZetaSeries k F) else 0 := by
  rw [zetaPolynomial_def, finsetSum_coeff]
  simp only [coeff_monomial_apply, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

/-- Below degree $2g$, $[T^i] L_{F/k}(T)$ agrees with $[T^i] P_{F/k}(T)$. -/
theorem coeff_zetaPolynomial_of_le {i : ℕ} (hi : i ≤ 2 * genus k F) :
    (zetaPolynomial k F).coeff i = (PowerSeries.coeff i) (clearedZetaSeries k F) := by simp [hi]

/-- Above degree $2g$, $[T^i] L_{F/k}(T) = 0$. -/
theorem coeff_zetaPolynomial_of_gt {i : ℕ} (hi : 2 * genus k F < i) :
    (zetaPolynomial k F).coeff i = 0 := by simp [not_le.mpr hi]

/-- Natural degree bound $\deg(L_{F/k}) \le 2g$. -/
theorem natDegree_zetaPolynomial_le : (zetaPolynomial k F).natDegree ≤ 2 * genus k F :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hi ↦ coeff_zetaPolynomial_of_gt k F hi

end ExplicitCarrierDefs

/-! ### Principal divisor triviality, linear systems, class partition, and shell duality -/

section ImplicitCarrierLemmas

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

namespace Divisor

/-- Over exact $k$, $\mathrm{div}(u) = 0$ iff $u \in \mathrm{im}(k^\times \to F^\times)$. -/
theorem principal_eq_zero_iff_mem_range_algebraMap_units (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (u : Fˣ) :
    principal hF u = 0 ↔ u ∈ Set.range (Units.map (algebraMap k F).toMonoidHom) := by
  rw [principal_eq_zero_iff hF hex u]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨Units.mk0 c ?_, Units.ext hc⟩, fun ⟨c, hc⟩ ↦ ⟨c, congr_arg Units.val hc⟩⟩
  rintro rfl; exact Units.ne_zero u (by simpa using hc.symm)

/-- Membership in `effectiveDivisorsOfDegree k F n`: effective divisors of degree `n`. -/
@[simp, grind =] lemma mem_effectiveDivisorsOfDegree_iff {n : ℕ} {D : Divisor k F} :
    D ∈ effectiveDivisorsOfDegree k F n ↔ 0 ≤ D ∧ degree D = (n : ℤ) := Iff.rfl

/-- Over a finite constant field $k$, `effectiveDivisorsOfDegree k F n` is finite. -/
theorem finite_effectiveDivisorsOfDegree (hF : IsFunctionField k F) [Finite k] (n : ℕ) :
    (effectiveDivisorsOfDegree k F n).Finite :=
  (finite_setOf_nonneg_degree_le hF n).subset fun _ hD ↦ ⟨hD.1, hD.2.le⟩

/-- Class-level Riemann--Roch dimension $\ell(c)$ of $c \in \mathrm{Cl}(F)$. -/
noncomputable def classDim (hF : IsFunctionField k F)
    (c : (Place.orderSystem hF).ClassGroup) : ℕ :=
  Quotient.liftOn' c Divisor.dim fun _ _ hAB ↦
    Divisor.dim_eq_of_linearlyEquivalent hF (((Place.orderSystem hF).divisorClass_eq_iff).mp <| by
      rw [(Place.orderSystem hF).divisorClass_eq_mk', (Place.orderSystem hF).divisorClass_eq_mk']
      exact Quotient.sound' hAB)

/-- Evaluating `classDim` on a divisor class `[D]` recovers `Divisor.dim D`. -/
@[simp, grind =] theorem classDim_divisorClass (hF : IsFunctionField k F) (D : Divisor k F) :
    classDim hF ((Place.orderSystem hF).divisorClass D) = Divisor.dim D := by
  rw [(Place.orderSystem hF).divisorClass_eq_mk']; rfl

/-- Effective set $\mathrm{Eff}(c) = \{E \in \mathrm{Div}(F) \mid E \ge 0 \wedge [E] = c\}$. -/
def classCompleteLinearSystem (hF : IsFunctionField k F)
    (c : (Place.orderSystem hF).ClassGroup) : Set (Divisor k F) :=
  {E | 0 ≤ E ∧ (Place.orderSystem hF).divisorClass E = c}

/-- Definitional unfolding of `Divisor.classCompleteLinearSystem`. -/
lemma classCompleteLinearSystem_def (hF : IsFunctionField k F)
    (c : (Place.orderSystem hF).ClassGroup) :
    classCompleteLinearSystem hF c = {E | 0 ≤ E ∧ (Place.orderSystem hF).divisorClass E = c} := rfl

/-- Membership in `classCompleteLinearSystem hF c`: effective divisors representing `c`. -/
@[simp, grind =] lemma mem_classCompleteLinearSystem_iff (hF : IsFunctionField k F)
    {c : (Place.orderSystem hF).ClassGroup} {E : Divisor k F} :
    E ∈ classCompleteLinearSystem hF c ↔ 0 ≤ E ∧ (Place.orderSystem hF).divisorClass E = c :=
  Iff.rfl

/-- On a divisor class `[D]`, `classCompleteLinearSystem` equals `completeLinearSystem D`. -/
@[simp] theorem classCompleteLinearSystem_divisorClass (hF : IsFunctionField k F)
    (D : Divisor k F) :
    classCompleteLinearSystem hF ((Place.orderSystem hF).divisorClass D) =
      (Place.orderSystem hF).completeLinearSystem D := by
  ext E
  rw [mem_classCompleteLinearSystem_iff,
    (Place.orderSystem hF).mem_completeLinearSystem_iff_divisorClass, eq_comm]

end Divisor

/-- Negative-degree vanishing: $\deg(D) < 0 \implies L(D) = \{0\}$ and $\ell(D) = 0$. -/
theorem riemannRochSpace_eq_bot_and_dim_eq_zero_of_degree_neg (hF : IsFunctionField k F)
    {D : Divisor k F} (hD : Divisor.degree D < 0) :
    riemannRochSpace D = ⊥ ∧ Divisor.dim D = 0 :=
  ⟨riemannRochSpace_eq_bot_of_degree_neg hF hD, Divisor.dim_eq_zero_of_degree_neg hF hD⟩

namespace Divisor

/-- Over exact $k$, $[z] \mapsto \mathrm{div}(z) + D$ gives $\mathbb{P}_k(L(D)) \simeq |D|$. -/
noncomputable def projectivizationEquivCompleteLinearSystem
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (D : Divisor k F) :
    ℙ k ↥(riemannRochSpace D) ≃ ↥((Place.orderSystem hF).completeLinearSystem D) :=
  Equiv.ofBijective
    (Projectivization.lift
      (fun v : {x : ↥(riemannRochSpace D) // x ≠ 0} ↦
        (⟨principal hF (Units.mk0 (v.val : F) (Subtype.coe_injective.ne v.property)) + D,
          ((Place.orderSystem hF).mem_completeLinearSystem).mpr
            ⟨(mem_riemannRochSpace_units_iff hF).mp v.val.property, (linearlyEquivalent_iff hF).mpr
              ⟨(Units.mk0 (v.val : F) (Subtype.coe_injective.ne v.property))⁻¹,
                by rw [principal_inv]; abel⟩⟩⟩ :
            ↥((Place.orderSystem hF).completeLinearSystem D)))
      fun ⟨v, hv⟩ ⟨w, hw⟩ t hvw ↦ by
        have ht : t ≠ 0 := by rintro rfl; exact hv (by simpa using hvw)
        have htc : algebraMap k F t ≠ 0 := map_ne_zero_of_mem_nonZeroDivisors _
          (algebraMap k F).injective (mem_nonZeroDivisors_of_ne_zero ht)
        have hu : Units.mk0 (v : F) (Subtype.coe_injective.ne hv) =
            Units.mk0 (algebraMap k F t) htc * Units.mk0 (w : F) (Subtype.coe_injective.ne hw) := by
          ext; simpa [Algebra.smul_def] using congr_arg Subtype.val hvw
        exact Subtype.ext (by
          dsimp only; rw [hu, principal_mul, (principal_eq_zero_iff hF hex _).mpr ⟨t, rfl⟩,
            zero_add]))
    ⟨fun p q hpq ↦ by
      induction p using Projectivization.ind with | h v hv =>
      induction q using Projectivization.ind with | h w hw =>
      have h := congr_arg Subtype.val hpq; simp only [Projectivization.lift_mk] at h
      obtain ⟨c, hc⟩ := exists_units_algebraMap_mul_of_principal_eq hF hex (add_right_cancel h)
      exact (Projectivization.mk_eq_mk_iff _ _ _ _ _).mpr
        ⟨c, Subtype.ext (by simpa [Units.smul_def, Algebra.smul_def] using hc.symm)⟩,
    fun ⟨E, hEmem⟩ ↦ by
      obtain ⟨hE0, hlin⟩ := ((Place.orderSystem hF).mem_completeLinearSystem).mp hEmem
      obtain ⟨z, hz⟩ := (linearlyEquivalent_iff hF).mp hlin.symm
      have hzD : principal hF z + D = E := by rw [hz]; abel
      have hzmem : (z : F) ∈ riemannRochSpace D :=
        (mem_riemannRochSpace_units_iff hF).mpr (hzD.symm ▸ hE0)
      refine ⟨Projectivization.mk k ⟨(z : F), hzmem⟩
        (fun h0 ↦ Units.ne_zero z (congr_arg Subtype.val h0)), Subtype.ext ?_⟩
      simp only [Projectivization.lift_mk]
      simpa [show Units.mk0 (z : F) (Units.ne_zero z) = z from Units.ext rfl] using hzD⟩

/-- Evaluation of `projectivizationEquivCompleteLinearSystem` on a projective class `[v]`. -/
@[simp] theorem coe_projectivizationEquivCompleteLinearSystem_mk (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (D : Divisor k F) (v : ↥(riemannRochSpace D)) (hv : v ≠ 0) :
    ((projectivizationEquivCompleteLinearSystem hF hex D
        (Projectivization.mk k v hv) : ↥((Place.orderSystem hF).completeLinearSystem D)) :
        Divisor k F) =
      principal hF (Units.mk0 (v : F) (Subtype.coe_injective.ne hv)) + D := by
  change ((Projectivization.lift _ _ (Projectivization.mk k v hv) :
    ↥((Place.orderSystem hF).completeLinearSystem D)) : Divisor k F) = _
  rw [Projectivization.lift_mk]

/-- Over an exact finite constant field $k$, the complete linear system $|D|$ is finite. -/
theorem finite_completeLinearSystem (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Finite k] (D : Divisor k F) :
    ((Place.orderSystem hF).completeLinearSystem D).Finite := by
  have : FiniteDimensional k ↥(riemannRochSpace D) := finiteDimensional_riemannRochSpace hF D
  have : Finite ↥(riemannRochSpace D) := Module.finite_of_finite k
  have : Finite ↥((Place.orderSystem hF).completeLinearSystem D) :=
    Finite.of_equiv _ (projectivizationEquivCompleteLinearSystem hF hex D)
  exact Set.toFinite _

/-- **Projective Riemann--Roch fiber formula**: $(q - 1) ||D|| = q^{\ell(D)} - 1$ (valid for
`Nat.card` over any constant field $k$, in particular when $k$ is finite of cardinality $q$). -/
theorem card_sub_one_mul_card_completeLinearSystem (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (D : Divisor k F) :
    (Nat.card k - 1) * Nat.card ↥((Place.orderSystem hF).completeLinearSystem D) =
      Nat.card k ^ dim D - 1 := by
  have : FiniteDimensional k ↥(riemannRochSpace D) := finiteDimensional_riemannRochSpace hF D
  let e : ↥(riemannRochSpace D) ≃ₗ[k] (Fin (dim D) → k) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [dim_def])
  rw [← Nat.card_congr (projectivizationEquivCompleteLinearSystem hF hex D), mul_comm,
    ← Projectivization.card k ↥(riemannRochSpace D), Nat.card_congr e.toEquiv, Nat.card_fun,
    Nat.card_fin]

/-- Integer-cast form of $(q - 1) ||D|| = q^{\ell(D)} - 1$. -/
theorem intCast_card_sub_one_mul_card_completeLinearSystem (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) [Finite k] (D : Divisor k F) :
    ((Nat.card k : ℤ) - 1) * (Nat.card ↥((Place.orderSystem hF).completeLinearSystem D) : ℤ) =
      (Nat.card k : ℤ) ^ dim D - 1 := by
  have hq : 1 ≤ Nat.card k := Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'
  have hint := congr_arg (Nat.cast : ℕ → ℤ) (card_sub_one_mul_card_completeLinearSystem hF hex D)
  rwa [Nat.cast_mul, Int.natCast_sub hq, Int.natCast_sub (Nat.one_le_pow _ _ hq), Nat.cast_pow,
    Nat.cast_one] at hint

/-- Over exact finite $k$, $\mathrm{Eff}(c)$ is finite for every $c \in \mathrm{Cl}(F)$. -/
theorem finite_classCompleteLinearSystem (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) [Finite k] (c : (Place.orderSystem hF).ClassGroup) :
    (classCompleteLinearSystem hF c).Finite := by
  obtain ⟨D, rfl⟩ := (Place.orderSystem hF).divisorClass_surjective c
  rw [classCompleteLinearSystem_divisorClass]; exact finite_completeLinearSystem hF hex D

/-- Class-level projective Riemann--Roch formula $(q - 1) |\mathrm{Eff}(c)| = q^{\ell(c)} - 1$. -/
theorem card_sub_one_mul_card_classCompleteLinearSystem (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (c : (Place.orderSystem hF).ClassGroup) :
    (Nat.card k - 1) * Nat.card ↥(classCompleteLinearSystem hF c) =
      Nat.card k ^ classDim hF c - 1 := by
  obtain ⟨D, rfl⟩ := (Place.orderSystem hF).divisorClass_surjective c
  rw [classCompleteLinearSystem_divisorClass, classDim_divisorClass]
  exact card_sub_one_mul_card_completeLinearSystem hF hex D

/-- Integer-cast form of $(q - 1) |\mathrm{Eff}(c)| = q^{\ell(c)} - 1$. -/
theorem intCast_card_sub_one_mul_card_classCompleteLinearSystem (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) [Finite k] (c : (Place.orderSystem hF).ClassGroup) :
    ((Nat.card k : ℤ) - 1) * (Nat.card ↥(classCompleteLinearSystem hF c) : ℤ) =
      (Nat.card k : ℤ) ^ classDim hF c - 1 := by
  obtain ⟨D, rfl⟩ := (Place.orderSystem hF).divisorClass_surjective c
  rw [classCompleteLinearSystem_divisorClass, classDim_divisorClass]
  exact intCast_card_sub_one_mul_card_completeLinearSystem hF hex D

/-- Unique effective divisor of degree $0$: $\mathrm{Eff}_0(F/k) = \{0\}$. -/
theorem effectiveDivisorsOfDegree_zero (hF : IsFunctionField k F) :
    effectiveDivisorsOfDegree k F 0 = {0} := by
  ext D; rw [mem_effectiveDivisorsOfDegree_iff, Set.mem_singleton_iff, Nat.cast_zero]
  exact ⟨fun ⟨hD, hdeg⟩ ↦ (degree_eq_zero_iff hF hD).mp hdeg,
    by rintro rfl; exact ⟨le_rfl, degree_zero⟩⟩

/-- Every algebraic function field $F / k$ satisfies $A_0(F/k) = 1$. -/
@[simp] theorem effectiveDivisorCount_zero (hF : IsFunctionField k F) :
    effectiveDivisorCount k F 0 = 1 := by
  rw [effectiveDivisorCount_def, effectiveDivisorsOfDegree_zero hF]; simp

/-- Coset bijection $c_0 \mapsto c_0 + m [D_1]$ from $\mathrm{Cl}^0(F)$ onto $\mathrm{Cl}^m(F)$. -/
noncomputable def degreeZeroEquivDegreeFiber (hF : IsFunctionField k F)
    {D₁ : Divisor k F} (hD₁ : degree D₁ = 1) (m : ℤ) :
    ↥(degreeClass hF).ker ≃ {c : (Place.orderSystem hF).ClassGroup // degreeClass hF c = m} where
  toFun c₀ := ⟨c₀.val + m • (Place.orderSystem hF).divisorClass D₁, by
    rw [map_add, AddMonoidHom.mem_ker.mp c₀.property, zero_add, map_zsmul, degreeClass_divisorClass,
      hD₁,
      smul_eq_mul, mul_one]⟩
  invFun c := ⟨c.val - m • (Place.orderSystem hF).divisorClass D₁, by
    rw [AddMonoidHom.mem_ker, map_sub, c.property, map_zsmul, degreeClass_divisorClass, hD₁,
      smul_eq_mul, mul_one, sub_self]⟩
  left_inv c₀ := Subtype.ext (add_sub_cancel_right _ _)
  right_inv c := Subtype.ext (sub_add_cancel _ _)

/-- Underlying divisor class of `degreeZeroEquivDegreeFiber hF hD₁ m c₀`. -/
@[simp] theorem coe_degreeZeroEquivDegreeFiber_apply (hF : IsFunctionField k F)
    {D₁ : Divisor k F} (hD₁ : degree D₁ = 1) (m : ℤ) (c₀ : ↥(degreeClass hF).ker) :
    (degreeZeroEquivDegreeFiber hF hD₁ m c₀ : (Place.orderSystem hF).ClassGroup) =
      c₀.val + m • (Place.orderSystem hF).divisorClass D₁ := rfl

/-- Underlying divisor class of `(degreeZeroEquivDegreeFiber hF hD₁ m).symm c`. -/
@[simp] theorem coe_degreeZeroEquivDegreeFiber_symm_apply (hF : IsFunctionField k F)
    {D₁ : Divisor k F} (hD₁ : degree D₁ = 1) (m : ℤ)
    (c : {c : (Place.orderSystem hF).ClassGroup // degreeClass hF c = m}) :
    ((degreeZeroEquivDegreeFiber hF hD₁ m).symm c : (Place.orderSystem hF).ClassGroup) =
      c.val - m • (Place.orderSystem hF).divisorClass D₁ := rfl

/-- Over a finite constant field $k$, $\{c \in \mathrm{Cl}(F) \mid \deg(c) = m\}$ is finite. -/
theorem finite_degreeClass_eq (hF : IsFunctionField k F) [Finite k] (m : ℤ) :
    Finite {c : (Place.orderSystem hF).ClassGroup // degreeClass hF c = m} :=
  (finite_preimage_degreeClass_singleton hF (finite_ker_degreeClass hF) m).to_subtype

/-- When $F / k$ has a degree-$1$ divisor, $|\mathrm{Cl}^m(F)| = h_F$ for all $m \in \mathbb{Z}$. -/
theorem card_degreeClass_eq (hF : IsFunctionField k F)
    (hD₁ : ∃ D₁ : Divisor k F, degree D₁ = 1) (m : ℤ) :
    Nat.card {c : (Place.orderSystem hF).ClassGroup // degreeClass hF c = m} = classNumber hF := by
  obtain ⟨D₁, h1⟩ := hD₁
  rw [classNumber_def, ← Nat.card_congr (degreeZeroEquivDegreeFiber hF h1 m)]

/-- Class partition $(q - 1) A_n(F/k) = \sum_{\deg(c) = n} (q^{\ell(c)} - 1)$. -/
theorem card_sub_one_mul_effectiveDivisorCount_eq_finsum (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) [Finite k] (n : ℕ) :
    (Nat.card k - 1) * effectiveDivisorCount k F n =
      ∑ᶠ c : {c : (Place.orderSystem hF).ClassGroup // degreeClass hF c = (n : ℤ)},
        (Nat.card k ^ classDim hF c.val - 1) := by
  classical
  have _ := finite_degreeClass_eq hF (n : ℤ)
  let _ := Fintype.ofFinite {c : (Place.orderSystem hF).ClassGroup // degreeClass hF c = (n : ℤ)}
  let _ : Fintype ↥(effectiveDivisorsOfDegree k F n) :=
    (finite_effectiveDivisorsOfDegree hF n).fintype
  let f : ↥(effectiveDivisorsOfDegree k F n) →
      {c : (Place.orderSystem hF).ClassGroup // degreeClass hF c = (n : ℤ)} :=
    fun D ↦ ⟨(Place.orderSystem hF).divisorClass D.val, by rw [degreeClass_divisorClass,
      D.property.2]⟩
  have hpart : effectiveDivisorCount k F n =
      ∑ c : {c : (Place.orderSystem hF).ClassGroup // degreeClass hF c = (n : ℤ)},
        Nat.card ↥(classCompleteLinearSystem hF c.val) := by
    rw [effectiveDivisorCount_def, ← Fintype.card_eq_nat_card,
      Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Fintype.card_eq_nat_card]
    exact Nat.card_congr
      { toFun := fun D ↦ ⟨D.val.val, D.val.property.1, congr_arg Subtype.val D.property⟩
        invFun := fun E ↦ ⟨⟨E.val, E.property.1, by rw [← degreeClass_divisorClass hF E.val,
          E.property.2, c.property]⟩,
          Subtype.ext E.property.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hpart, Finset.mul_sum, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun c _ ↦ card_sub_one_mul_card_classCompleteLinearSystem hF hex c.val

private lemma intCast_card_sub_one_mul_effectiveDivisorCount_eq_finsum (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) [Finite k] (n : ℕ) :
    ((Nat.card k : ℤ) - 1) * (effectiveDivisorCount k F n : ℤ) =
      ∑ᶠ c : {c : (Place.orderSystem hF).ClassGroup // degreeClass hF c = (n : ℤ)},
        ((Nat.card k : ℤ) ^ classDim hF c.val - 1) := by
  have hq : 1 ≤ Nat.card k := Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'
  have _ := finite_degreeClass_eq hF (n : ℤ)
  let _ := Fintype.ofFinite {c : (Place.orderSystem hF).ClassGroup // degreeClass hF c = (n : ℤ)}
  have hnat := card_sub_one_mul_effectiveDivisorCount_eq_finsum hF hex n
  rw [finsum_eq_sum_of_fintype] at hnat ⊢
  have hint := congr_arg (Nat.cast : ℕ → ℤ) hnat
  rw [Nat.cast_mul, Int.natCast_sub hq, Nat.cast_one, Nat.cast_sum] at hint
  exact hint.trans (Finset.sum_congr rfl fun c _ ↦ by
    rw [Int.natCast_sub (Nat.one_le_pow _ _ hq), Nat.cast_pow, Nat.cast_one])

/-- Guard: $2g - 1 \le n$ implies $g \le n + 1$ and non-truncated integer cast of $n + 1 - g$. -/
theorem genus_le_add_one_of_two_mul_genus_sub_one_le {n : ℕ}
    (hn : 2 * (genus k F : ℤ) - 1 ≤ (n : ℤ)) :
    genus k F ≤ n + 1 ∧ ((n + 1 - genus k F : ℕ) : ℤ) = (n : ℤ) + 1 - (genus k F : ℤ) := by omega

/-- **High-degree closed form**: $(q - 1) A_n(F/k) = h_F (q^{n + 1 - g} - 1)$ for $2g - 1 \le n$. -/
theorem card_sub_one_mul_effectiveDivisorCount_of_two_mul_genus_sub_one_le
    (hF : IsFunctionField k F) [Finite k] (hD₁ : ∃ D₁ : Divisor k F, degree D₁ = 1) {n : ℕ}
    (hn : 2 * (genus k F : ℤ) - 1 ≤ (n : ℤ)) :
    (Nat.card k - 1) * effectiveDivisorCount k F n =
      classNumber hF * (Nat.card k ^ (n + 1 - genus k F) - 1) := by
  have hex : IsIntegrallyClosedIn k F := isIntegrallyClosedIn_of_exists_divisor_degree_eq_one hD₁
  have _ := finite_degreeClass_eq hF (n : ℤ)
  let _ := Fintype.ofFinite {c : (Place.orderSystem hF).ClassGroup // degreeClass hF c = (n : ℤ)}
  rw [card_sub_one_mul_effectiveDivisorCount_eq_finsum hF hex n, finsum_eq_sum_of_fintype]
  have hdim (c : {c : (Place.orderSystem hF).ClassGroup // degreeClass hF c = (n : ℤ)}) :
      classDim hF c.val = n + 1 - genus k F := by
    obtain ⟨D, hD⟩ := (Place.orderSystem hF).divisorClass_surjective c.val
    have hdegD : degree D = (n : ℤ) := by rw [← degreeClass_divisorClass hF D, hD, c.property]
    have hRR := dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
      (hdegD.symm ▸ hn)
    rw [← hD, classDim_divisorClass]; omega
  simp_rw [hdim, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card,
    card_degreeClass_eq hF hD₁ (n : ℤ), smul_eq_mul]

/-- Integer-cast form of $(q - 1) A_n(F/k) = h_F (q^{n + 1 - g} - 1)$ for $2g - 1 \le n$. -/
theorem intCast_card_sub_one_mul_effectiveDivisorCount_of_two_mul_genus_sub_one_le
    (hF : IsFunctionField k F) [Finite k] (hD₁ : ∃ D₁ : Divisor k F, degree D₁ = 1) {n : ℕ}
    (hn : 2 * (genus k F : ℤ) - 1 ≤ (n : ℤ)) :
    ((Nat.card k : ℤ) - 1) * (effectiveDivisorCount k F n : ℤ) =
      (classNumber hF : ℤ) * ((Nat.card k : ℤ) ^ (n + 1 - genus k F) - 1) := by
  have hq : 1 ≤ Nat.card k := Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'
  have hint := congr_arg (Nat.cast : ℕ → ℤ)
    (card_sub_one_mul_effectiveDivisorCount_of_two_mul_genus_sub_one_le hF hD₁ hn)
  rwa [Nat.cast_mul, Nat.cast_mul, Int.natCast_sub hq, Int.natCast_sub (Nat.one_le_pow _ _ hq),
    Nat.cast_pow, Nat.cast_one] at hint

/-- Involution $c \mapsto [W] - c$ giving $\mathrm{Cl}^n(F) \simeq \mathrm{Cl}^{2g - 2 - n}(F)$. -/
noncomputable def canonicalInvolutionEquiv (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 1 ≤ genus k F) {n : ℕ} (hn : n ≤ 2 * genus k F - 2) :
    {c : (Place.orderSystem hF).ClassGroup // degreeClass hF c = (n : ℤ)} ≃
      {c : (Place.orderSystem hF).ClassGroup //
        degreeClass hF c = ((2 * genus k F - 2 - n : ℕ) : ℤ)} where
  toFun c := ⟨canonicalClass hF hex - c.val, by
    rw [map_sub, degreeClass_canonicalClass hF hex, c.property]; omega⟩
  invFun c := ⟨canonicalClass hF hex - c.val, by
    rw [map_sub, degreeClass_canonicalClass hF hex, c.property]; omega⟩
  left_inv c := Subtype.ext (sub_sub_self _ _)
  right_inv c := Subtype.ext (sub_sub_self _ _)

/-- Underlying divisor class of `canonicalInvolutionEquiv hF hex hg hn c`. -/
@[simp] theorem coe_canonicalInvolutionEquiv_apply (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 1 ≤ genus k F) {n : ℕ} (hn : n ≤ 2 * genus k F - 2)
    (c : {c : (Place.orderSystem hF).ClassGroup // degreeClass hF c = (n : ℤ)}) :
    (canonicalInvolutionEquiv hF hex hg hn c : (Place.orderSystem hF).ClassGroup) =
      canonicalClass hF hex - c.val := rfl

/-- Underlying divisor class of `(canonicalInvolutionEquiv hF hex hg hn).symm c`. -/
@[simp] theorem coe_canonicalInvolutionEquiv_symm_apply (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 1 ≤ genus k F) {n : ℕ} (hn : n ≤ 2 * genus k F - 2)
    (c : {c : (Place.orderSystem hF).ClassGroup //
      degreeClass hF c = ((2 * genus k F - 2 - n : ℕ) : ℤ)}) :
    ((canonicalInvolutionEquiv hF hex hg hn).symm c : (Place.orderSystem hF).ClassGroup) =
      canonicalClass hF hex - c.val := rfl

/-- **Division-free shell Riemann--Roch duality ($g \ge 1$)**: for $n \le 2g - 2$,
$q^{g - 1} (q - 1) A_n(F/k) - q^n (q - 1) A_{2g - 2 - n}(F/k) = h_F (q^n - q^{g - 1})$. -/
theorem pow_mul_card_sub_one_mul_effectiveDivisorCount_sub (hF : IsFunctionField k F) [Finite k]
    (hD₁ : ∃ D₁ : Divisor k F, degree D₁ = 1) (hg : 1 ≤ genus k F) {n : ℕ}
    (hn : n ≤ 2 * genus k F - 2) :
    (Nat.card k : ℤ) ^ (genus k F - 1) * ((Nat.card k : ℤ) - 1) *
        (effectiveDivisorCount k F n : ℤ) -
      (Nat.card k : ℤ) ^ n * ((Nat.card k : ℤ) - 1) *
        (effectiveDivisorCount k F (2 * genus k F - 2 - n) : ℤ) =
      (classNumber hF : ℤ) * ((Nat.card k : ℤ) ^ n - (Nat.card k : ℤ) ^ (genus k F - 1)) := by
  have hex := isIntegrallyClosedIn_of_exists_divisor_degree_eq_one hD₁
  have _ := finite_degreeClass_eq hF (n : ℤ)
  have _ := finite_degreeClass_eq hF ((2 * genus k F - 2 - n : ℕ) : ℤ)
  let _ := Fintype.ofFinite {c : (Place.orderSystem hF).ClassGroup // degreeClass hF c = (n : ℤ)}
  let _ := Fintype.ofFinite {c : (Place.orderSystem hF).ClassGroup //
    degreeClass hF c = ((2 * genus k F - 2 - n : ℕ) : ℤ)}
  rw [mul_assoc ((Nat.card k : ℤ) ^ (genus k F - 1)), mul_assoc ((Nat.card k : ℤ) ^ n),
    intCast_card_sub_one_mul_effectiveDivisorCount_eq_finsum hF hex n,
    intCast_card_sub_one_mul_effectiveDivisorCount_eq_finsum hF hex (2 * genus k F - 2 - n),
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Equiv.sum_comp (canonicalInvolutionEquiv hF hex hg hn), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  obtain ⟨W, hWclass⟩ := (Place.orderSystem hF).divisorClass_surjective (canonicalClass hF hex)
  have hW := isRiemannRochDivisor_of_divisorClass_eq_canonicalClass hF hex hWclass
  have hterm (c : {c : (Place.orderSystem hF).ClassGroup // degreeClass hF c = (n : ℤ)}) :
      (Nat.card k : ℤ) ^ (genus k F - 1) * ((Nat.card k : ℤ) ^ classDim hF c.val - 1) -
        (Nat.card k : ℤ) ^ n *
          ((Nat.card k : ℤ) ^ classDim hF (canonicalInvolutionEquiv hF hex hg hn c).val - 1) =
        (Nat.card k : ℤ) ^ n - (Nat.card k : ℤ) ^ (genus k F - 1) := by
    obtain ⟨D, hD⟩ := (Place.orderSystem hF).divisorClass_surjective c.val
    have hdegD : degree D = (n : ℤ) := by rw [← degreeClass_divisorClass hF D, hD, c.property]
    have hinv : (canonicalInvolutionEquiv hF hex hg hn c).val =
        (Place.orderSystem hF).divisorClass (W - D) := by
      rw [coe_canonicalInvolutionEquiv_apply, map_sub, hWclass, hD]
    have hRR := isRiemannRochDivisor_iff.mp hW D
    have hpow_eq : (Nat.card k : ℤ) ^ (genus k F - 1) * (Nat.card k : ℤ) ^ classDim hF c.val =
        (Nat.card k : ℤ) ^ n *
          (Nat.card k : ℤ) ^ classDim hF (canonicalInvolutionEquiv hF hex hg hn c).val := by
      rw [← pow_add, ← pow_add, ← hD, classDim_divisorClass, hinv, classDim_divisorClass]
      exact congr_arg _ (by omega)
    linarith
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card,
    card_degreeClass_eq hF hD₁ (n : ℤ), nsmul_eq_mul]

/-- **Cancelled shell Riemann--Roch duality ($g \ge 1$)**: for $n \le 2g - 2$,
$q^{g - 1} A_n(F/k) - q^n A_{2g - 2 - n}(F/k) = h_F (q^n - q^{g - 1}) / (q - 1)$. -/
theorem pow_mul_effectiveDivisorCount_sub (hF : IsFunctionField k F) [Finite k]
    (hD₁ : ∃ D₁ : Divisor k F, degree D₁ = 1) (hg : 1 ≤ genus k F) {n : ℕ}
    (hn : n ≤ 2 * genus k F - 2) :
    (Nat.card k : ℤ) ^ (genus k F - 1) * (effectiveDivisorCount k F n : ℤ) -
      (Nat.card k : ℤ) ^ n * (effectiveDivisorCount k F (2 * genus k F - 2 - n) : ℤ) =
      (classNumber hF : ℤ) *
        (((Nat.card k : ℤ) ^ n - (Nat.card k : ℤ) ^ (genus k F - 1)) /
          ((Nat.card k : ℤ) - 1)) := by
  have hq : (1 : ℤ) < (Nat.card k : ℤ) := by exact_mod_cast Finite.one_lt_card (α := k)
  have hdvd : ((Nat.card k : ℤ) - 1) ∣
      ((Nat.card k : ℤ) ^ n - (Nat.card k : ℤ) ^ (genus k F - 1)) := by
    have h1 : ((Nat.card k : ℤ) - 1) ∣ ((Nat.card k : ℤ) ^ n - 1) := by
      simpa using sub_dvd_pow_sub_pow (Nat.card k : ℤ) (1 : ℤ) n
    have h2 : ((Nat.card k : ℤ) - 1) ∣ ((Nat.card k : ℤ) ^ (genus k F - 1) - 1) := by
      simpa using sub_dvd_pow_sub_pow (Nat.card k : ℤ) (1 : ℤ) (genus k F - 1)
    convert dvd_sub h1 h2 using 1; ring
  refine mul_left_cancel₀ (by omega : (Nat.card k : ℤ) - 1 ≠ 0) ?_
  have hid := pow_mul_card_sub_one_mul_effectiveDivisorCount_sub hF hD₁ hg hn
  have hdiv := Int.mul_ediv_cancel' hdvd
  linear_combination hid - (classNumber hF : ℤ) * hdiv

end Divisor

private noncomputable def extCount (n : ℤ) : ℤ :=
  if 0 ≤ n then (Divisor.effectiveDivisorCount k F n.toNat : ℤ) else 0

private lemma extCount_natCast (n : ℕ) :
    extCount (k := k) (F := F) (n : ℤ) = (Divisor.effectiveDivisorCount k F n : ℤ) := by
  simp [extCount]

private lemma extCount_of_neg {n : ℤ} (hn : n < 0) : extCount (k := k) (F := F) n = 0 := by
  simp [extCount, not_le.mpr hn]

private noncomputable def extCleared (m : ℤ) : ℤ :=
  extCount (k := k) (F := F) m - ((Nat.card k : ℤ) + 1) * extCount (k := k) (F := F) (m - 1) +
    (Nat.card k : ℤ) * extCount (k := k) (F := F) (m - 2)

private lemma extCleared_of_neg {m : ℤ} (hm : m < 0) : extCleared (k := k) (F := F) m = 0 := by
  rw [extCleared, extCount_of_neg hm, extCount_of_neg (by omega), extCount_of_neg (by omega)]; ring

private lemma extCleared_natCast (m : ℕ) :
    extCleared (k := k) (F := F) (m : ℤ) = (PowerSeries.coeff m) (clearedZetaSeries k F) := by
  rcases m with _ | _ | n
  · rw [coeff_clearedZetaSeries_zero, extCleared, extCount_natCast, extCount_of_neg (by omega),
      extCount_of_neg (by omega)]; ring
  · rw [coeff_clearedZetaSeries_one, extCleared, extCount_natCast,
      show ((1 : ℕ) : ℤ) - 1 = (0 : ℕ) by omega, extCount_natCast, extCount_of_neg (by omega)]; ring
  · rw [coeff_clearedZetaSeries_add_two, extCleared, extCount_natCast,
      show ((n + 2 : ℕ) : ℤ) - 1 = ((n + 1 : ℕ) : ℤ) by omega, extCount_natCast,
      show ((n + 2 : ℕ) : ℤ) - 2 = (n : ℤ) by omega, extCount_natCast]

private lemma universal_shell_relation_rat_of_neg (hF : IsFunctionField k F) [Finite k]
    (hD₁ : ∃ D₁ : Divisor k F, Divisor.degree D₁ = 1) {n : ℤ} {m : ℕ}
    (hnneg : n < 0) (hm : 2 * (genus k F : ℤ) - 2 - n = (m : ℤ))
    (hhigh : 2 * (genus k F : ℤ) - 1 ≤ (m : ℤ)) :
    ((Nat.card k : ℚ) - 1) * (extCount (k := k) (F := F) n : ℚ) =
      (Nat.card k : ℚ) ^ (n + 1 - (genus k F : ℤ)) *
        (((Nat.card k : ℚ) - 1) *
          (extCount (k := k) (F := F) (2 * (genus k F : ℤ) - 2 - n) : ℚ)) +
        (Divisor.classNumber hF : ℚ) * ((Nat.card k : ℚ) ^ (n + 1 - (genus k F : ℤ)) - 1) := by
  have hq0 : (Nat.card k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [extCount_of_neg hnneg, hm, extCount_natCast]; push_cast
  have hid := congr_arg (Int.cast : ℤ → ℚ)
    (Divisor.intCast_card_sub_one_mul_effectiveDivisorCount_of_two_mul_genus_sub_one_le
      hF hD₁ hhigh)
  push_cast at hid; rw [hid]
  have hmul_zpow : (Nat.card k : ℚ) ^ (n + 1 - (genus k F : ℤ)) *
      (Nat.card k : ℚ) ^ (m + 1 - genus k F) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hq0,
      show (n + 1 - (genus k F : ℤ)) + ((m + 1 - genus k F : ℕ) : ℤ) = 0 by omega, zpow_zero]
  linear_combination -(Divisor.classNumber hF : ℚ) * hmul_zpow

private lemma universal_shell_relation_rat (hF : IsFunctionField k F) [Finite k]
    (hD₁ : ∃ D₁ : Divisor k F, Divisor.degree D₁ = 1) (n : ℤ) :
    ((Nat.card k : ℚ) - 1) * (extCount (k := k) (F := F) n : ℚ) =
      (Nat.card k : ℚ) ^ (n + 1 - (genus k F : ℤ)) *
        (((Nat.card k : ℚ) - 1) *
          (extCount (k := k) (F := F) (2 * (genus k F : ℤ) - 2 - n) : ℚ)) +
        (Divisor.classNumber hF : ℚ) * ((Nat.card k : ℚ) ^ (n + 1 - (genus k F : ℤ)) - 1) := by
  have hq0 : (Nat.card k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rcases le_or_gt 0 n with hn0 | hnneg
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨n.toNat, (Int.toNat_of_nonneg hn0).symm⟩
    rcases le_or_gt (2 * (genus k F : ℤ) - 1) (m : ℤ) with hhigh | hlow
    · rw [extCount_of_neg (by omega : 2 * (genus k F : ℤ) - 2 - (m : ℤ) < 0), extCount_natCast]
      have hid := congr_arg (Int.cast : ℤ → ℚ)
        (Divisor.intCast_card_sub_one_mul_effectiveDivisorCount_of_two_mul_genus_sub_one_le
          hF hD₁ hhigh)
      push_cast at hid
      rw [← zpow_natCast, show ((m + 1 - genus k F : ℕ) : ℤ) = (m : ℤ) + 1 - (genus k F : ℤ)
        by omega] at hid; simpa using hid
    · have hg : 1 ≤ genus k F := by omega
      have hmle : m ≤ 2 * genus k F - 2 := by omega
      rw [show 2 * (genus k F : ℤ) - 2 - (m : ℤ) = ((2 * genus k F - 2 - m : ℕ) : ℤ) by omega,
        extCount_natCast, extCount_natCast]
      have hid := congr_arg (Int.cast : ℤ → ℚ)
        (Divisor.pow_mul_card_sub_one_mul_effectiveDivisorCount_sub hF hD₁ hg hmle)
      push_cast at hid
      have hzpow : (Nat.card k : ℚ) ^ ((m : ℤ) + 1 - (genus k F : ℤ)) *
          (Nat.card k : ℚ) ^ (genus k F - 1) = (Nat.card k : ℚ) ^ m := by
        rw [← zpow_natCast (Nat.card k : ℚ) (genus k F - 1), ← zpow_add₀ hq0,
          show (m : ℤ) + 1 - (genus k F : ℤ) + ((genus k F - 1 : ℕ) : ℤ) = (m : ℤ) by omega,
          zpow_natCast]
      refine mul_right_cancel₀ (pow_ne_zero (genus k F - 1) hq0) ?_
      linear_combination hid -
        ((Nat.card k : ℚ) - 1) * ↑↑(Divisor.effectiveDivisorCount k F (2 * genus k F - 2 - m)) *
          hzpow - (Divisor.classNumber hF : ℚ) * hzpow
  · rcases Nat.eq_zero_or_pos (genus k F) with hg0 | hgpos
    · rcases eq_or_ne n (-1) with rfl | hne1
      · rw [extCount_of_neg hnneg, hg0,
          extCount_of_neg (by omega : 2 * ((0 : ℕ) : ℤ) - 2 - (-1 : ℤ) < 0)]; simp
      · exact universal_shell_relation_rat_of_neg hF hD₁ hnneg (m := (-2 - n).toNat)
          (by rw [hg0]; omega) (by rw [hg0]; omega)
    · exact universal_shell_relation_rat_of_neg hF hD₁ hnneg
        (m := (2 * (genus k F : ℤ) - 2 - n).toNat) (by omega) (by omega)

private lemma extCleared_eq_zpow_mul_rat (hF : IsFunctionField k F) [Finite k]
    (hD₁ : ∃ D₁ : Divisor k F, Divisor.degree D₁ = 1) (m : ℤ) :
    (extCleared (k := k) (F := F) m : ℚ) = (Nat.card k : ℚ) ^ (m - (genus k F : ℤ)) *
      (extCleared (k := k) (F := F) (2 * (genus k F : ℤ) - m) : ℚ) := by
  have hq : (1 : ℚ) < (Nat.card k : ℚ) := by exact_mod_cast Finite.one_lt_card (α := k)
  have hq0 : (Nat.card k : ℚ) ≠ 0 := by linarith
  refine mul_left_cancel₀ (by linarith : (Nat.card k : ℚ) - 1 ≠ 0) ?_
  have h0 := universal_shell_relation_rat hF hD₁ m
  have h1 := universal_shell_relation_rat hF hD₁ (m - 1)
  have h2 := universal_shell_relation_rat hF hD₁ (m - 2)
  rw [show m + 1 - (genus k F : ℤ) = 1 + (m - (genus k F : ℤ)) by ring, zpow_add₀ hq0, zpow_one,
    show 2 * (genus k F : ℤ) - 2 - m = (2 * (genus k F : ℤ) - m) - 2 by ring] at h0
  rw [show m - 1 + 1 - (genus k F : ℤ) = m - (genus k F : ℤ) by ring,
    show 2 * (genus k F : ℤ) - 2 - (m - 1) = (2 * (genus k F : ℤ) - m) - 1 by ring] at h1
  rw [show 2 * (genus k F : ℤ) - 2 - (m - 2) = 2 * (genus k F : ℤ) - m by ring] at h2
  have hp2 : (Nat.card k : ℚ) * (Nat.card k : ℚ) ^ (m - 2 + 1 - (genus k F : ℤ)) =
      (Nat.card k : ℚ) ^ (m - (genus k F : ℤ)) := by
    rw [← zpow_one_add₀ hq0]; exact congr_arg _ (by ring)
  simp only [extCleared]; push_cast
  linear_combination h0 - ((Nat.card k : ℚ) + 1) * h1 + (Nat.card k : ℚ) * h2 +
    (((Nat.card k : ℚ) - 1) * (extCount (k := k) (F := F) (2 * (genus k F : ℤ) - m) : ℚ) +
      (Divisor.classNumber hF : ℚ)) * hp2

/-- **Vanishing of higher cleared-zeta coefficients**: $[T^m] P_{F/k}(T) = 0$ for all $m > 2g$. -/
theorem coeff_clearedZetaSeries_eq_zero_of_gt (hF : IsFunctionField k F) [Finite k]
    (hD₁ : ∃ D₁ : Divisor k F, Divisor.degree D₁ = 1) {m : ℕ} (hm : 2 * genus k F < m) :
    (PowerSeries.coeff m) (clearedZetaSeries k F) = 0 := by
  have hrat := extCleared_eq_zpow_mul_rat hF hD₁ (m : ℤ)
  rw [extCleared_natCast, extCleared_of_neg (by omega : 2 * (genus k F : ℤ) - (m : ℤ) < 0),
    Int.cast_zero, mul_zero] at hrat
  exact_mod_cast hrat

/-- **Rationality**: $(L_{F/k}(T) : \mathbb{Z}\llbracket T \rrbracket) = P_{F/k}(T)$. -/
@[simp] theorem coe_zetaPolynomial (hF : IsFunctionField k F) [Finite k]
    (hD₁ : ∃ D₁ : Divisor k F, Divisor.degree D₁ = 1) :
    ((zetaPolynomial k F : ℤ[X]) : PowerSeries ℤ) = clearedZetaSeries k F := by
  ext m; rw [Polynomial.coeff_coe, coeff_zetaPolynomial]; split_ifs with hm
  · rfl
  · exact (coeff_clearedZetaSeries_eq_zero_of_gt hF hD₁ (Nat.lt_of_not_ge hm)).symm

/-- Uniqueness of $L \in \mathbb{Z}[T]$ mapping to $P_{F/k}(T)$. -/
theorem eq_zetaPolynomial_of_coe_eq_clearedZetaSeries (hF : IsFunctionField k F) [Finite k]
    (hD₁ : ∃ D₁ : Divisor k F, Divisor.degree D₁ = 1) {L : ℤ[X]}
    (hL : (L : PowerSeries ℤ) = clearedZetaSeries k F) : L = zetaPolynomial k F :=
  Polynomial.coe_injective ℤ (hL.trans (coe_zetaPolynomial hF hD₁).symm)

/-- Existence and uniqueness of $L \in \mathbb{Z}[T]$ of degree $\le 2g$ mapping to $P_{F/k}(T)$. -/
theorem existsUnique_coe_eq_clearedZetaSeries (hF : IsFunctionField k F) [Finite k]
    (hD₁ : ∃ D₁ : Divisor k F, Divisor.degree D₁ = 1) :
    ∃! L : ℤ[X], L.natDegree ≤ 2 * genus k F ∧ (L : PowerSeries ℤ) = clearedZetaSeries k F :=
  ⟨zetaPolynomial k F, ⟨natDegree_zetaPolynomial_le k F, coe_zetaPolynomial hF hD₁⟩,
    fun _ ⟨_, hL⟩ ↦ eq_zetaPolynomial_of_coe_eq_clearedZetaSeries hF hD₁ hL⟩

/-- Constant coefficient $[T^0] L_{F/k}(T) = 1$. -/
theorem coeff_zero_zetaPolynomial (hF : IsFunctionField k F) :
    (zetaPolynomial k F).coeff 0 = 1 := by
  rw [coeff_zetaPolynomial_of_le k F (Nat.zero_le _), coeff_clearedZetaSeries_zero,
    Divisor.effectiveDivisorCount_zero hF, Nat.cast_one]

/-- Evaluation at zero $L_{F/k}(0) = 1$. -/
@[simp] theorem eval_zero_zetaPolynomial (hF : IsFunctionField k F) :
    (zetaPolynomial k F).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_zero_zetaPolynomial hF]

/-- Linear coefficient $[T^1] L_{F/k}(T) = A_1(F/k) - (q + 1)$ for all genera $g \ge 0$. -/
theorem coeff_one_zetaPolynomial (hF : IsFunctionField k F) [Finite k]
    (hD₁ : ∃ D₁ : Divisor k F, Divisor.degree D₁ = 1) :
    (zetaPolynomial k F).coeff 1 =
      (Divisor.effectiveDivisorCount k F 1 : ℤ) - ((Nat.card k : ℤ) + 1) := by
  have h1 : (PowerSeries.coeff 1) (clearedZetaSeries k F) =
      (Divisor.effectiveDivisorCount k F 1 : ℤ) - ((Nat.card k : ℤ) + 1) := by
    rw [coeff_clearedZetaSeries_one, Divisor.effectiveDivisorCount_zero hF, Nat.cast_one, mul_one]
  rwa [← coe_zetaPolynomial hF hD₁, Polynomial.coeff_coe] at h1

/-- **$q$-palindromic symmetry**: $q^i L_{F/k, 2g - i} = q^g L_{F/k, i}$ for $0 \le i \le 2g$. -/
theorem pow_mul_coeff_zetaPolynomial_sub (hF : IsFunctionField k F) [Finite k]
    (hD₁ : ∃ D₁ : Divisor k F, Divisor.degree D₁ = 1) {i : ℕ} (hi : i ≤ 2 * genus k F) :
    (Nat.card k : ℤ) ^ i * (zetaPolynomial k F).coeff (2 * genus k F - i) =
      (Nat.card k : ℤ) ^ genus k F * (zetaPolynomial k F).coeff i := by
  have hq0 : (Nat.card k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hrat := extCleared_eq_zpow_mul_rat hF hD₁ (i : ℤ)
  rw [extCleared_natCast, show 2 * (genus k F : ℤ) - (i : ℤ) = ((2 * genus k F - i : ℕ) : ℤ)
      by omega, extCleared_natCast,
    ← coeff_zetaPolynomial_of_le k F hi, ← coeff_zetaPolynomial_of_le k F (Nat.sub_le _ _)] at hrat
  have hmul := congr_arg ((Nat.card k : ℚ) ^ (genus k F : ℤ) * ·) hrat
  rw [← mul_assoc, ← zpow_add₀ hq0, add_sub_cancel, zpow_natCast, zpow_natCast] at hmul
  exact_mod_cast hmul.symm

/-- Reflected symmetry: $q^{2g - i} L_{F/k, i} = q^g L_{F/k, 2g - i}$ ($0 \le i \le 2g$). -/
theorem pow_sub_mul_coeff_zetaPolynomial (hF : IsFunctionField k F) [Finite k]
    (hD₁ : ∃ D₁ : Divisor k F, Divisor.degree D₁ = 1) {i : ℕ} (hi : i ≤ 2 * genus k F) :
    (Nat.card k : ℤ) ^ (2 * genus k F - i) * (zetaPolynomial k F).coeff i =
      (Nat.card k : ℤ) ^ genus k F * (zetaPolynomial k F).coeff (2 * genus k F - i) := by
  simpa only [Nat.sub_sub_self hi] using
    pow_mul_coeff_zetaPolynomial_sub hF hD₁ (Nat.sub_le (2 * genus k F) i)

/-- Polynomial identity $\sum_{i=0}^{2g} L_{F/k, 2g - i} q^i T^i = q^g L_{F/k}(T)$. -/
theorem sum_coeff_sub_mul_pow_eq_pow_mul_zetaPolynomial (hF : IsFunctionField k F) [Finite k]
    (hD₁ : ∃ D₁ : Divisor k F, Divisor.degree D₁ = 1) :
    ∑ i ∈ Finset.range (2 * genus k F + 1),
        Polynomial.monomial i
          ((Nat.card k : ℤ) ^ i * (zetaPolynomial k F).coeff (2 * genus k F - i)) =
      Polynomial.C ((Nat.card k : ℤ) ^ genus k F) * zetaPolynomial k F := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_)
  rw [finsetSum_coeff, coeff_C_mul]
  simp only [coeff_monomial_apply, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
  split_ifs with hi
  · exact pow_mul_coeff_zetaPolynomial_sub hF hD₁ hi
  · rw [coeff_zetaPolynomial_of_gt k F (Nat.lt_of_not_ge hi), mul_zero]

/-- Top coefficient $[T^{2g}] L_{F/k}(T) = q^g$. -/
theorem coeff_two_mul_genus_zetaPolynomial (hF : IsFunctionField k F) [Finite k]
    (hD₁ : ∃ D₁ : Divisor k F, Divisor.degree D₁ = 1) :
    (zetaPolynomial k F).coeff (2 * genus k F) = (Nat.card k : ℤ) ^ genus k F := by
  simpa [coeff_zero_zetaPolynomial hF] using
    pow_mul_coeff_zetaPolynomial_sub hF hD₁ (Nat.zero_le (2 * genus k F))

/-- Nonvanishing $L_{F/k}(T) \neq 0$ for any algebraic function field $F / k$. -/
theorem zetaPolynomial_ne_zero (hF : IsFunctionField k F) : zetaPolynomial k F ≠ 0 := by
  intro h0; have hc := coeff_zero_zetaPolynomial hF; rw [h0, coeff_zero] at hc; exact zero_ne_one hc

/-- **Exact degree of the $L$-polynomial**: $\deg(L_{F/k}) = 2g$. -/
@[simp] theorem natDegree_zetaPolynomial (hF : IsFunctionField k F) [Finite k]
    (hD₁ : ∃ D₁ : Divisor k F, Divisor.degree D₁ = 1) :
    (zetaPolynomial k F).natDegree = 2 * genus k F := by
  refine le_antisymm (natDegree_zetaPolynomial_le k F) (le_natDegree_of_ne_zero ?_)
  rw [coeff_two_mul_genus_zetaPolynomial hF hD₁]
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

/-- **Characteristic-zero functional equation**: over any field $E$ of characteristic zero and any
$t \in E^\times$, $L_{F/k}(t) = q^g t^{2g} L_{F/k}(1 / (q t))$. -/
theorem aeval_zetaPolynomial_functional_equation (hF : IsFunctionField k F) [Finite k]
    (hD₁ : ∃ D₁ : Divisor k F, Divisor.degree D₁ = 1) {E : Type*} [Field E] [CharZero E]
    {t : E} (ht : t ≠ 0) :
    Polynomial.aeval t (zetaPolynomial k F) = (Nat.card k : E) ^ genus k F * t ^ (2 * genus k F) *
      Polynomial.aeval (1 / ((Nat.card k : E) * t)) (zetaPolynomial k F) := by
  have hq0 : (Nat.card k : E) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hdeg : (zetaPolynomial k F).natDegree < 2 * genus k F + 1 :=
    Nat.lt_succ_of_le (natDegree_zetaPolynomial_le k F)
  rw [aeval_def, aeval_def, eval₂_eq_sum_range' (f := algebraMap ℤ E) hdeg,
    eval₂_eq_sum_range' (f := algebraMap ℤ E) hdeg]
  have hrefl := Finset.sum_range_reflect
    (fun j ↦ (algebraMap ℤ E ((zetaPolynomial k F).coeff j)) *
      (1 / ((Nat.card k : E) * t)) ^ j) (2 * genus k F + 1)
  simp only [Nat.add_sub_cancel] at hrefl
  rw [← hrefl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ 2 * genus k F := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpal := congr_arg (algebraMap ℤ E) (pow_mul_coeff_zetaPolynomial_sub hF hD₁ hle)
  simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at hpal ⊢
  have hinv : ((Nat.card k : E) * t * (1 / ((Nat.card k : E) * t))) ^ (2 * genus k F - i) = 1 := by
    rw [mul_one_div_cancel (mul_ne_zero hq0 ht), one_pow]
  rw [mul_pow, mul_pow] at hinv
  have hq2g : (Nat.card k : E) ^ genus k F * (Nat.card k : E) ^ genus k F =
      (Nat.card k : E) ^ i * (Nat.card k : E) ^ (2 * genus k F - i) := by
    rw [← pow_add, ← pow_add, ← two_mul, Nat.add_sub_of_le hle]
  have ht2g : t ^ (2 * genus k F) = t ^ i * t ^ (2 * genus k F - i) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  refine mul_left_cancel₀ (pow_ne_zero (genus k F) hq0) ?_
  rw [← mul_assoc, ← hpal, ht2g]
  linear_combination -((zetaPolynomial k F).coeff (2 * genus k F - i) : E) * t ^ i *
    ((Nat.card k : E) ^ i * hinv +
      t ^ (2 * genus k F - i) * (1 / ((Nat.card k : E) * t)) ^ (2 * genus k F - i) * hq2g)

/-- **Class number formula at $T = 1$**: $L_{F/k}(1) = h_F = |\mathrm{Cl}^0(F)|$. -/
@[simp] theorem eval_one_zetaPolynomial (hF : IsFunctionField k F) [Finite k]
    (hD₁ : ∃ D₁ : Divisor k F, Divisor.degree D₁ = 1) :
    (zetaPolynomial k F).eval 1 = (Divisor.classNumber hF : ℤ) := by
  let S : PowerSeries ℤ := (1 - PowerSeries.C (Nat.card k : ℤ) * PowerSeries.X) * zetaSeries k F
  have hP : clearedZetaSeries k F = (1 - PowerSeries.X) * S := by
    rw [clearedZetaSeries_def, mul_assoc]
  have hS0 : (PowerSeries.coeff 0) S = 1 := by
    dsimp only [S]; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_zetaSeries, Divisor.effectiveDivisorCount_zero hF, Nat.cast_one,
      mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero]
  have hS_succ (m : ℕ) : (PowerSeries.coeff (m + 1)) S =
      (Divisor.effectiveDivisorCount k F (m + 1) : ℤ) -
        (Nat.card k : ℤ) * (Divisor.effectiveDivisorCount k F m : ℤ) := by
    dsimp only [S]; rw [sub_mul, one_mul, map_sub, coeff_zetaSeries, mul_assoc,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, coeff_zetaSeries]
  have hsum_tel (N : ℕ) : ∑ i ∈ Finset.range (N + 1),
      (PowerSeries.coeff i) (clearedZetaSeries k F) = (PowerSeries.coeff N) S := by
    induction N with
    | zero =>
      rw [Finset.range_one, Finset.sum_singleton, hP, sub_mul, one_mul, map_sub,
        PowerSeries.coeff_zero_X_mul, sub_zero]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, hP, sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul]
      ring
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_zetaPolynomial_le k F)),
    Finset.sum_congr rfl fun i hi ↦ by
      rw [one_pow, mul_one,
        coeff_zetaPolynomial_of_le k F (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))],
    hsum_tel]
  have hq : (1 : ℤ) < (Nat.card k : ℤ) := by exact_mod_cast Finite.one_lt_card (α := k)
  rcases Nat.eq_zero_or_pos (genus k F) with hg0 | hgpos
  · rw [hg0, mul_zero, hS0]
    have hA0 := Divisor.intCast_card_sub_one_mul_effectiveDivisorCount_of_two_mul_genus_sub_one_le
      hF hD₁ (n := 0) (by rw [hg0]; omega)
    rw [hg0, Divisor.effectiveDivisorCount_zero hF, Nat.cast_one, mul_one] at hA0
    simp only [zero_add, tsub_zero, pow_one] at hA0
    exact mul_right_cancel₀ (by omega : (Nat.card k : ℤ) - 1 ≠ 0) (by linarith)
  · rw [show 2 * genus k F = (2 * genus k F - 1) + 1 by omega, hS_succ]
    have hA1 := Divisor.intCast_card_sub_one_mul_effectiveDivisorCount_of_two_mul_genus_sub_one_le
      hF hD₁ (n := 2 * genus k F - 1 + 1) (by omega)
    have hA0 := Divisor.intCast_card_sub_one_mul_effectiveDivisorCount_of_two_mul_genus_sub_one_le
      hF hD₁ (n := 2 * genus k F - 1) (by omega)
    rw [show (2 * genus k F - 1 + 1) + 1 - genus k F = genus k F + 1 by omega, pow_succ'] at hA1
    rw [show (2 * genus k F - 1) + 1 - genus k F = genus k F by omega] at hA0
    exact mul_left_cancel₀ (by omega : (Nat.card k : ℤ) - 1 ≠ 0)
      (by linear_combination hA1 - (Nat.card k : ℤ) * hA0)

end ImplicitCarrierLemmas

/-! ### Rational function field evaluations and concrete non-vacuity witnesses -/

section RatFuncZeta

variable (k : Type*) [Field k] [Finite k]

namespace Divisor

/-- Over any finite field $k$ ($q = |k|$), $(q - 1) A_n(k(X)/k) = q^{n + 1} - 1$ for every $n$. -/
theorem card_sub_one_mul_effectiveDivisorCount_ratFunc (n : ℕ) :
    (Nat.card k - 1) * effectiveDivisorCount k (RatFunc k) n = Nat.card k ^ (n + 1) - 1 := by
  have hD₁ : ∃ D₁ : Divisor k (RatFunc k), degree D₁ = 1 :=
    ⟨WeilDivisor.ofPoint (Place.infty k), by rw [degree_ofPoint, Place.degree_infty, Nat.cast_one]⟩
  simpa [genus_ratFunc, classNumber_ratFunc] using
    card_sub_one_mul_effectiveDivisorCount_of_two_mul_genus_sub_one_le
      (IsFunctionField.ratFunc k) hD₁ (by rw [genus_ratFunc]; omega)

/-- Over any finite field $k$ ($q = |k|$), $A_n(k(X)/k) = \sum_{j=0}^n q^j$. -/
theorem effectiveDivisorCount_ratFunc (n : ℕ) :
    effectiveDivisorCount k (RatFunc k) n = ∑ j ∈ Finset.range (n + 1), Nat.card k ^ j := by
  have hq : 1 < Nat.card k := Finite.one_lt_card
  refine Nat.mul_left_cancel (Nat.sub_pos_of_lt hq) ?_
  rw [card_sub_one_mul_effectiveDivisorCount_ratFunc]
  zify [hq.le, Nat.one_le_pow (n + 1) (Nat.card k) (by omega)]; rw [mul_comm, geom_sum_mul]

end Divisor

/-- Over any finite field $k$ ($q = |k|$), $(1 - T)(1 - q T) Z_{k(X)/k}(T) = 1$. -/
@[simp] theorem clearedZetaSeries_ratFunc : clearedZetaSeries k (RatFunc k) = 1 := by
  have hdiff (m : ℕ) :
      (Divisor.effectiveDivisorCount k (RatFunc k) (m + 1) : ℤ) -
        (Nat.card k : ℤ) * (Divisor.effectiveDivisorCount k (RatFunc k) m : ℤ) = 1 := by
    rw [Divisor.effectiveDivisorCount_ratFunc, Divisor.effectiveDivisorCount_ratFunc,
      Finset.sum_range_succ']; push_cast
    rw [Finset.mul_sum,
      Finset.sum_congr rfl fun x _ ↦ (pow_succ' (Nat.card k : ℤ) x).symm, pow_zero]; ring
  ext m; rcases m with _ | _ | n
  · rw [coeff_clearedZetaSeries_zero,
      Divisor.effectiveDivisorCount_zero (IsFunctionField.ratFunc k)]; simp
  · rw [show 0 + 1 = 1 from rfl, coeff_clearedZetaSeries_one,
      Divisor.effectiveDivisorCount_zero (IsFunctionField.ratFunc k), PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (by omega), Nat.cast_one, mul_one]
    have h0 := hdiff 0
    rw [zero_add, Divisor.effectiveDivisorCount_zero (IsFunctionField.ratFunc k),
      Nat.cast_one, mul_one] at h0; linarith
  · rw [coeff_clearedZetaSeries_add_two, PowerSeries.coeff_one, ite_eq_right_iff.mpr (by omega)]
    linarith [hdiff (n + 1), hdiff n]

/-- The $L$-polynomial of $k(X) / k$ over a finite field $k$ is $1$. -/
@[simp] theorem zetaPolynomial_ratFunc : zetaPolynomial k (RatFunc k) = 1 := by
  have hD₁ : ∃ D₁ : Divisor k (RatFunc k), Divisor.degree D₁ = 1 :=
    ⟨WeilDivisor.ofPoint (Place.infty k),
      by rw [Divisor.degree_ofPoint, Place.degree_infty, Nat.cast_one]⟩
  exact (eq_zetaPolynomial_of_coe_eq_clearedZetaSeries (IsFunctionField.ratFunc k) hD₁
    (by rw [Polynomial.coe_one, clearedZetaSeries_ratFunc])).symm

end RatFuncZeta

section ConcreteWitnesses

/-- Concrete evaluation on $\mathbb{F}_2(X)$: $A_2(\mathbb{F}_2(X)/\mathbb{F}_2) = 7$. -/
theorem Divisor.effectiveDivisorCount_zmod_two_ratFunc_two :
    Divisor.effectiveDivisorCount (ZMod 2) (RatFunc (ZMod 2)) 2 = 7 := by
  rw [Divisor.effectiveDivisorCount_ratFunc, Nat.card_zmod]; decide

/-- Witness ($g = 1$): on $y^2 = x^3 - x$ over $\mathbb{F}_3$, $\deg(L) = 2$ and $[T^2] L = 3$. -/
theorem natDegree_zetaPolynomial_curveX3SubX_zmod_three :
    (zetaPolynomial (ZMod 3) (CurveX3SubX.curve (ZMod 3)).toAffine.FunctionField).natDegree = 2 ∧
      (zetaPolynomial (ZMod 3)
        (CurveX3SubX.curve (ZMod 3)).toAffine.FunctionField).coeff 2 = 3 := by
  have : NeZero (2 : ZMod 3) := ⟨by decide⟩
  have : WeierstrassCurve.IsElliptic (CurveX3SubX.curve (ZMod 3)).toAffine :=
    inferInstanceAs (WeierstrassCurve.IsElliptic (CurveX3SubX.curve (ZMod 3)))
  have hEll := (CurveX3SubX.curve (ZMod 3)).toAffine.isEllipticFunctionField
  have hF := (CurveX3SubX.curve (ZMod 3)).toAffine.isFunctionField
  have hg := (CurveX3SubX.curve (ZMod 3)).toAffine.genus_functionField
  refine ⟨by rw [natDegree_zetaPolynomial hF hEll.exists_divisor_degree_eq_one, hg], ?_⟩
  have hc := coeff_two_mul_genus_zetaPolynomial hF hEll.exists_divisor_degree_eq_one
  rw [hg, Nat.card_zmod] at hc; simpa using hc

end ConcreteWitnesses

end TauCeti
