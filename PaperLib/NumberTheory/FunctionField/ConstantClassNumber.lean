/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.FunctionFieldZeta
public import PaperLib.NumberTheory.FunctionField.ZetaSeries
public import Mathlib.Data.Nat.Factorization.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Finrank

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.CurveRiemannHypothesis
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.CurveZetaEuler
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Torsion
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.Ideal.Maximal
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Genus
import TauCeti.FieldTheory.FunctionField.Differential.RatFunc.Basic

/-!
# Class Numbers and Primary Torsion in Constant-Field Extensions of Function Fields

For an algebraic function field $F / k$ of one variable over a finite exact constant field $k$
and a finite constant-field extension $F' = F \cdot k'$ of degree $r = [k' : k]$, this module
establishes the class-number product formula, congruence modulo prime-power degrees, and uniform
boundedness of prime-to-$p$ primary torsion in the degree-zero divisor class group:

* **Primary torsion cardinality**: `FunctionField.qPrimaryTorsionCard G q` counts the
  $q$-primary torsion elements of `G`, agreeing with $q^{v_q(|G|)}$ when $q$ is prime and $G$
  is finite.
* **Base-change $L$-polynomial and class number product**: $L_{F'/k'}(T) = \prod_{\alpha \in R}
  (1 - \alpha^r T)$ and $h_{F'} = \prod_{\alpha \in R} (1 - \alpha^r)$, where $R$ is the
  multiset of reciprocal roots of $L_{F/k}(T)$.
* **Mod-$p$ congruence (Rosen)**: for $r = p^n$ ($p$ prime), $h_{F'} \equiv h_F^{p^n} \pmod{p}$,
  so $p \nmid h_F$ implies $p \nmid h_{F'}$ and trivial $p$-primary torsion in
  $\mathrm{Cl}^0(F')$.
* **Bounded $q$-primary torsion (Leitzel--Rosen)**: for distinct primes $p \neq q$, there exists a
  uniform bound $B \in \mathbb{N}$ such that $v_q(h_{F'}) \le B$ and the $q$-primary torsion of
  $\mathrm{Cl}^0(F')$ has size $\le q^B$ across all degree-$p^n$ constant extensions.

## Main declarations

* `FunctionField.qPrimaryTorsionCard`, `FunctionField.qPrimaryTorsionCard_def`,
  `FunctionField.qPrimaryTorsionCard_eq_pow_factorization`,
  `FunctionField.qPrimaryTorsionCard_eq_one_iff`,
  `FunctionField.qPrimaryTorsionCard_le_of_factorization_le`.
* `FunctionField.map_formalZetaSeries_eq_map_zetaSeries`,
  `FunctionField.expand_zetaPolynomial_constantCompositum_eq_prod`,
  `FunctionField.map_zetaPolynomial_constantCompositum_eq_prod`,
  `FunctionField.classNumber_constantCompositum_eq_prod`.
* `FunctionField.classNumber_mod_prime_constantCompositum_pow`,
  `FunctionField.qPrimaryTorsionCard_constantCompositum_eq_one_of_not_dvd`.
* `FunctionField.exists_bound_qPrimaryTorsionCard_constantCompositum_pow`.
* Concrete witnesses: `FunctionField.qPrimaryTorsionCard_ratFunc_zmod_two_constantExtension`,
  `FunctionField.exists_constantExtension_curveX3SubX_zmod_three_bounds`.

## References

* Anwesh Ray, *Diophantine equations of the form $Y^n=f(X)$ over function fields*,
  arXiv:2207.03080 (2022) (source licensed under CC BY 4.0).
-/

public section

universe u v u' v'

open Polynomial
open scoped BigOperators

namespace FunctionField

open TauCeti

/-! ### 1. The `q`-primary torsion cardinality of a finite abelian group -/

section PrimaryTorsion

/-- The cardinality of the `q`-primary torsion subset `{x : G | ∃ m : ℕ, (q ^ m) • x = 0}`
of an additive commutative group `G`. -/
noncomputable def qPrimaryTorsionCard (G : Type*) [AddCommGroup G] (q : ℕ) : ℕ :=
  Nat.card {x : G | ∃ m : ℕ, (q ^ m) • x = 0}

/-- Definitional unfolding of `qPrimaryTorsionCard`. -/
lemma qPrimaryTorsionCard_def (G : Type*) [AddCommGroup G] (q : ℕ) :
    qPrimaryTorsionCard G q = Nat.card {x : G | ∃ m : ℕ, (q ^ m) • x = 0} := by
  rfl

/-- For a finite additive abelian group `G` and a prime `q`, the `q`-primary torsion cardinality
equals `q ^ (Nat.card G).factorization q`. -/
theorem qPrimaryTorsionCard_eq_pow_factorization (G : Type*) [AddCommGroup G] [Finite G]
    {q : ℕ} (hq : q.Prime) :
    qPrimaryTorsionCard G q = q ^ (Nat.card G).factorization q := by
  have _ : Fact q.Prime := ⟨hq⟩
  let P : Sylow q (Multiplicative G) := Nonempty.some inferInstance
  have hset : {x : Multiplicative G | x ∈ P} =
      {x : Multiplicative G | ∃ m : ℕ, x ^ (q ^ m) = 1} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun hx ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
    · obtain ⟨m, hm⟩ := isPGroup_iff_pow_pow_eq_one.mp P.isPGroup ⟨x, hx⟩
      exact ⟨m, by simpa using congrArg Subtype.val hm⟩
    · exact (CommGroup.primaryComponent.isPGroup (G := Multiplicative G)
        (p := q)).le_sylow_of_normal P (CommGroup.mem_primaryComponent.mpr ⟨m, hm⟩)
  have heq : Nat.card {x : G | ∃ m : ℕ, (q ^ m) • x = 0} = Nat.card P :=
    Nat.card_congr
      { toFun := fun ⟨x, hx⟩ ↦ ⟨Multiplicative.ofAdd x, hset.ge hx⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨Multiplicative.toAdd y, hset.le hy⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [qPrimaryTorsionCard_def, heq, Sylow.card_eq_multiplicity P]
  congr 2

/-- For a finite additive abelian group `G` and a prime `q`, the `q`-primary torsion
cardinality is `1` if and only if `q` does not divide `Nat.card G`. -/
theorem qPrimaryTorsionCard_eq_one_iff (G : Type*) [AddCommGroup G] [Finite G]
    {q : ℕ} (hq : q.Prime) :
    qPrimaryTorsionCard G q = 1 ↔ ¬ q ∣ Nat.card G := by
  rw [qPrimaryTorsionCard_eq_pow_factorization G hq]
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hq1 : 1 < q := hq.one_lt
  rw [Nat.pow_eq_one, Nat.factorization_eq_zero_iff]
  simp [hq, hpos.ne', hq1.ne']

/-- If `(Nat.card G).factorization q ≤ B`, then `qPrimaryTorsionCard G q ≤ q ^ B`. -/
theorem qPrimaryTorsionCard_le_of_factorization_le (G : Type*) [AddCommGroup G] [Finite G]
    {q B : ℕ} (hq : q.Prime) (hB : (Nat.card G).factorization q ≤ B) :
    qPrimaryTorsionCard G q ≤ q ^ B := by
  rw [qPrimaryTorsionCard_eq_pow_factorization G hq]
  exact Nat.pow_le_pow_right hq.pos hB

end PrimaryTorsion

/-! ### 2. Constant-extension zeta polynomial and class number product formula -/

section ConstantExtensionProduct

/-- The complex image of `TauCeti.formalZetaSeries` agrees with that of `TauCeti.zetaSeries`. -/
theorem map_formalZetaSeries_eq_map_zetaSeries {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) :
    PowerSeries.map (algebraMap ℚ ℂ) (formalZetaSeries hF) =
      PowerSeries.map (Int.castRingHom ℂ) (zetaSeries k F) := by
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, coeff_formalZetaSeries, coeff_zetaSeries,
    effectiveDivisorCount_def, Divisor.effectiveDivisorCount_def, ← Nat.card_coe_set_eq]
  simp [Divisor.effectiveDivisorsOfDegree_def]

private lemma prod_one_sub_C_mul_const_X_roots_unity {r : ℕ} (hr : 0 < r) (α : ℂ) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / r)
    ∏ j : Fin r, (1 - Polynomial.C (α * ω ^ (j : ℕ)) * Polynomial.X) =
      1 - Polynomial.C (α ^ r) * Polynomial.X ^ r := by
  intro ω
  have h0 : ∏ j : Fin r, (1 - Polynomial.C (ω ^ (j : ℕ)) * Polynomial.X) =
      1 - Polynomial.X ^ r := by
    simpa using prod_one_sub_mul_pow_poly (r := r) (d := 1) hr one_pos
  have h := congrArg (fun p : ℂ[X] ↦ p.comp (Polynomial.C α * Polynomial.X)) h0
  simp only [Polynomial.prod_comp, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.X_comp, Polynomial.pow_comp] at h
  rw [mul_pow, ← map_pow] at h
  rw [← h]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← mul_assoc, ← Polynomial.C_mul, mul_comm (ω ^ (j : ℕ)) α]

private lemma rescale_C (a c : ℂ) :
    PowerSeries.rescale a (PowerSeries.C c) = PowerSeries.C c := by
  ext n; cases n <;> simp [PowerSeries.coeff_rescale]

private lemma prod_fin_multiset_comm {A : Type*} [CommMonoid A] {α : Type*}
    (r : ℕ) (f : α → Fin r → A) (M : Multiset α) :
    ∏ j : Fin r, (M.map fun x ↦ f x j).prod = (M.map fun x ↦ ∏ j : Fin r, f x j).prod := by
  induction M using Multiset.induction_on with
  | empty => simp
  | @cons a M ih => simp [Finset.prod_mul_distrib, ih]

private lemma coe_map_zetaPolynomial_complex {k F : Type*} [Field k] [Finite k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F)
    (hD₁ : ∃ D₁ : Divisor k F, Divisor.degree D₁ = 1) :
    (((TauCeti.zetaPolynomial k F).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
      (1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card k : ℂ) * PowerSeries.X) *
        PowerSeries.map (Int.castRingHom ℂ) (TauCeti.zetaSeries k F) := by
  have h := congrArg (PowerSeries.map (Int.castRingHom ℂ)) (TauCeti.coe_zetaPolynomial hF hD₁)
  rw [TauCeti.clearedZetaSeries_def, map_mul, map_mul, map_sub, map_one, PowerSeries.map_X,
    map_sub, map_one, map_mul, PowerSeries.map_C, PowerSeries.map_X] at h
  have hmap : PowerSeries.map (Int.castRingHom ℂ)
      ((TauCeti.zetaPolynomial k F : ℤ[X]) : PowerSeries ℤ) =
      (((TauCeti.zetaPolynomial k F).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) := by
    ext m; simp
  rw [hmap] at h
  simpa using h

/-- Base-change identity for the $L$-polynomial in `ℂ⟦X⟧`: if
$L_{F/k}(T) = \prod_{\alpha \in R} (1 - \alpha T)$ over $\mathbb{C}$, then in a degree-$r$
constant field extension $F' = F \cdot k'$, we have
$L_{F'/k'}(X^r) = \prod_{\alpha \in R} (1 - \alpha^r X^r)$ in $\mathbb{C}\llbracket X \rrbracket$.
-/
theorem expand_zetaPolynomial_constantCompositum_eq_prod {k F k' F' : Type*}
    [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Field k'] [Field F'] [Algebra k k'] [Algebra k F'] [Algebra k' F'] [Algebra F F']
    [IsScalarTower k k' F'] [IsScalarTower k F F']
    [FiniteDimensional k k'] [FiniteDimensional F F']
    (hcomp : constantCompositum F k' F' = ⊤)
    {R : Multiset ℂ}
    (hR : (TauCeti.zetaPolynomial k F).map (Int.castRingHom ℂ) =
      (R.map fun α ↦ 1 - Polynomial.C α * Polynomial.X).prod) :
    PowerSeries.expand (Module.finrank k k') (Module.finrank_pos (R := k) (M := k')).ne'
        (((TauCeti.zetaPolynomial k' F').map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
      (((R.map fun α ↦ 1 - Polynomial.C (α ^ Module.finrank k k') *
        Polynomial.X ^ Module.finrank k k').prod : ℂ[X]) : PowerSeries ℂ) := by
  have _ : Finite k' := Module.finite_of_finite k
  have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top hcomp
  have hex' : IsIntegrallyClosedIn k' F' :=
    IsIntegrallyClosedIn.of_constantCompositum_eq_top hex hcomp
  have hD₁ := exists_divisor_degree_eq_one hF hex
  have hD₁' := exists_divisor_degree_eq_one hF' hex'
  set r := Module.finrank k k'
  have hr : 0 < r := Module.finrank_pos
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / r)
  have hcard_k' : Nat.card k' = Nat.card k ^ r := Module.natCard_eq_pow_finrank
  have hL' := coe_map_zetaPolynomial_complex hF' hD₁'
  rw [hcard_k', Nat.cast_pow] at hL'
  have hL := coe_map_zetaPolynomial_complex hF hD₁
  have hexp_zeta : PowerSeries.expand r hr.ne'
      (PowerSeries.map (Int.castRingHom ℂ) (TauCeti.zetaSeries k' F')) =
      ∏ j : Fin r, PowerSeries.rescale (ω ^ (j : ℕ))
        (PowerSeries.map (Int.castRingHom ℂ) (TauCeti.zetaSeries k F)) := by
    rw [← map_formalZetaSeries_eq_map_zetaSeries hF', ← map_formalZetaSeries_eq_map_zetaSeries hF]
    exact expand_zetaSeries_eq_prod_rescale hF hex hcomp
  have hcoe_prod : ∀ α : ℂ,
      (1 - PowerSeries.C (α ^ r) * (PowerSeries.X : PowerSeries ℂ) ^ r) =
        ∏ j : Fin r, (1 - PowerSeries.C (α * ω ^ (j : ℕ)) * PowerSeries.X) := fun α ↦ by
    have hp := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℂ))
      (prod_one_sub_C_mul_const_X_roots_unity hr α)
    simp only [map_prod, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
      Polynomial.coe_X] at hp
    exact hp.symm
  have hprod1 := hcoe_prod 1
  rw [one_pow, map_one, one_mul] at hprod1
  have hLHS : PowerSeries.expand r hr.ne'
      (((TauCeti.zetaPolynomial k' F').map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
      ∏ j : Fin r, PowerSeries.rescale (ω ^ (j : ℕ))
        (((TauCeti.zetaPolynomial k F).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) := by
    rw [hL', map_mul, map_mul, map_sub, map_one, PowerSeries.expand_X, map_sub, map_one,
      map_mul, PowerSeries.expand_C, PowerSeries.expand_X, hexp_zeta, hprod1,
      hcoe_prod (Nat.card k : ℂ), ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hL]; simp only [map_mul, map_sub, map_one, PowerSeries.rescale_X, rescale_C]; ring
  rw [hLHS, hR]
  have hres : ∀ j : Fin r,
      PowerSeries.rescale (ω ^ (j : ℕ))
        (((R.map fun α ↦ 1 - C α * X).prod : ℂ[X]) : PowerSeries ℂ) =
      (R.map fun α ↦
        (1 - PowerSeries.C (α * ω ^ (j : ℕ)) * PowerSeries.X : PowerSeries ℂ)).prod := by
    intro j
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_multiset_prod, Multiset.map_map,
      map_multiset_prod, Multiset.map_map]
    congr 1; refine Multiset.map_congr rfl fun α _ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, map_sub, map_one, map_mul,
      rescale_C, PowerSeries.rescale_X, ← mul_assoc, ← map_mul]
  simp_rw [hres, prod_fin_multiset_comm]
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_multiset_prod, Multiset.map_map]
  congr 1; refine Multiset.map_congr rfl fun α _ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
  exact (hcoe_prod α).symm

/-- Base-change factorization of the $L$-polynomial: if
$L_{F/k}(T) = \prod_{\alpha \in R} (1 - \alpha T)$ over $\mathbb{C}$, then in a degree-$r$
constant field extension $F' = F \cdot k'$,
$L_{F'/k'}(T) = \prod_{\alpha \in R} (1 - \alpha^r T)$. -/
theorem map_zetaPolynomial_constantCompositum_eq_prod {k F k' F' : Type*}
    [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Field k'] [Field F'] [Algebra k k'] [Algebra k F'] [Algebra k' F'] [Algebra F F']
    [IsScalarTower k k' F'] [IsScalarTower k F F']
    [FiniteDimensional k k'] [FiniteDimensional F F']
    (hcomp : constantCompositum F k' F' = ⊤)
    {R : Multiset ℂ}
    (hR : (TauCeti.zetaPolynomial k F).map (Int.castRingHom ℂ) =
      (R.map fun α ↦ 1 - Polynomial.C α * Polynomial.X).prod) :
    (TauCeti.zetaPolynomial k' F').map (Int.castRingHom ℂ) =
      (R.map fun α ↦ 1 - Polynomial.C (α ^ Module.finrank k k') * Polynomial.X).prod := by
  set r := Module.finrank k k'
  have hr : 0 < r := Module.finrank_pos
  have hexp := expand_zetaPolynomial_constantCompositum_eq_prod hF hex hcomp hR
  have hexp_rhs : PowerSeries.expand r hr.ne'
      (((R.map fun α ↦ 1 - C (α ^ r) * X).prod : ℂ[X]) : PowerSeries ℂ) =
      (((R.map fun α ↦ 1 - C (α ^ r) * X ^ r).prod : ℂ[X]) : PowerSeries ℂ) := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, ← Polynomial.coeToPowerSeries.ringHom_apply,
      map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map, map_multiset_prod,
      Multiset.map_map]
    congr 1; refine Multiset.map_congr rfl fun α _ ↦ ?_
    simp [Polynomial.coeToPowerSeries.ringHom_apply, PowerSeries.expand_C, PowerSeries.expand_X]
  refine Polynomial.coe_injective ℂ ?_
  ext m
  have := congrArg (PowerSeries.coeff (r * m)) (hexp.trans hexp_rhs.symm)
  rwa [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul] at this

/-- **Constant-extension class number formula**: if
$L_{F/k}(T) = \prod_{\alpha \in R} (1 - \alpha T)$ over $\mathbb{C}$, then in a finite
constant-field extension $F' = F \cdot k'$ of degree $r = [k' : k]$,
$$h_{F'} = \prod_{\alpha \in R} (1 - \alpha^r).$$ -/
theorem classNumber_constantCompositum_eq_prod {k F k' F' : Type*}
    [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Field k'] [Field F'] [Algebra k k'] [Algebra k F'] [Algebra k' F'] [Algebra F F']
    [IsScalarTower k k' F'] [IsScalarTower k F F']
    [FiniteDimensional k k'] [FiniteDimensional F F']
    (hcomp : constantCompositum F k' F' = ⊤)
    {R : Multiset ℂ}
    (hR : (TauCeti.zetaPolynomial k F).map (Int.castRingHom ℂ) =
      (R.map fun α ↦ 1 - Polynomial.C α * Polynomial.X).prod) :
    (Divisor.classNumber (hF.of_constantCompositum_eq_top hcomp) : ℂ) =
      (R.map fun α ↦ 1 - α ^ Module.finrank k k').prod := by
  have _ : Finite k' := Module.finite_of_finite k
  have hF' := hF.of_constantCompositum_eq_top hcomp
  have hD₁' := exists_divisor_degree_eq_one hF'
    (IsIntegrallyClosedIn.of_constantCompositum_eq_top hex hcomp)
  have hev := congrArg (Polynomial.eval 1)
    (map_zetaPolynomial_constantCompositum_eq_prod hF hex hcomp hR)
  rw [Polynomial.eval_map, Polynomial.eval₂_at_one, eq_intCast,
    TauCeti.eval_one_zetaPolynomial hF' hD₁'] at hev
  simpa [Polynomial.eval_multiset_prod] using hev

end ConstantExtensionProduct

/-! ### 3. Congruence modulo `p` and `p`-primary torsion triviality -/

section RosenModPrime

private lemma pow_card_mul_eval_inv {P : ℂ[X]} {d : ℕ} (hd : P.natDegree = d)
    {z : ℂ} (hz : z ≠ 0) :
    z ^ d * P.reverse.eval z⁻¹ = P.eval z := by
  rw [Polynomial.eval_eq_sum_range' (n := d + 1) (Nat.lt_succ_of_le (by
      rw [← hd]; exact Polynomial.reverse_natDegree_le P)),
    Polynomial.eval_eq_sum_range' (n := d + 1) (Nat.lt_succ_of_le hd.le)]
  have hrefl := Finset.sum_range_reflect (fun j ↦ P.coeff j * z ^ j) (d + 1)
  simp only [Nat.add_sub_cancel] at hrefl
  rw [← hrefl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Polynomial.coeff_reverse, hd, Polynomial.revAt_le hjd]
  have hpow : z ^ d * (z⁻¹) ^ j = z ^ (d - j) := by
    rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hz), ← pow_add, Nat.sub_add_cancel hjd]
  rw [mul_left_comm (z ^ d), hpow, mul_comm]

private lemma pow_card_mul_multiset_prod {A : Type*} [CommRing A]
    (z : A) (f : A → A) (M : Multiset A) :
    z ^ M.card * (M.map f).prod = (M.map fun x ↦ z * f x).prod := by
  induction M using Multiset.induction_on with
  | empty => simp
  | @cons a M ih =>
    simp only [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
    calc (z * z ^ M.card) * (f a * (M.map f).prod)
        = (z * f a) * (z ^ M.card * (M.map f).prod) := by ring
      _ = (z * f a) * (M.map fun x ↦ z * f x).prod := by rw [ih]

private lemma exists_roots_in_ringOfIntegers {k : Type u} {F : Type v}
    [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    ∃ (K : Type) (hK : Field K) (_ : @NumberField K hK) (ι : K →+* ℂ)
      (R : Multiset (NumberField.RingOfIntegers K)),
      (TauCeti.zetaPolynomial k F).map (Int.castRingHom ℂ) =
        ((R.map fun α : NumberField.RingOfIntegers K ↦ ι (α : K)).map
          fun β ↦ 1 - Polynomial.C β * Polynomial.X).prod ∧
      (∀ α ∈ R, ‖ι (α : K)‖ = Real.sqrt (Nat.card k)) := by
  classical
  have hD₁ := exists_divisor_degree_eq_one hF hex
  set L : ℤ[X] := TauCeti.zetaPolynomial k F
  set P : ℤ[X] := L.reverse
  set g : ℕ := genus k F
  have hL0 : L.coeff 0 = 1 := TauCeti.coeff_zero_zetaPolynomial hF
  have hL_deg : L.natDegree = 2 * g := TauCeti.natDegree_zetaPolynomial hF hD₁
  have hL_trail : L.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (by rw [hL0]; exact one_ne_zero))
  have hP_monic : P.Monic := by
    rw [Polynomial.Monic, Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff,
      hL_trail, hL0]
  have hP_deg : P.natDegree = 2 * g := by
    rw [Polynomial.reverse_natDegree, hL_trail, Nat.sub_zero, hL_deg]
  have hP0 : P.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_reverse, Polynomial.leadingCoeff, hL_deg,
      TauCeti.coeff_two_mul_genus_zetaPolynomial hF hD₁]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr Finite.card_pos.ne')
  let Pℚ : ℚ[X] := P.map (Int.castRingHom ℚ)
  have hPℚ_monic : Pℚ.Monic := hP_monic.map (Int.castRingHom ℚ)
  have hPℚ_deg : Pℚ.natDegree = 2 * g := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hP_deg]
  let K : Type := Polynomial.SplittingField Pℚ
  have hNF : NumberField K := {}
  let ι : K →ₐ[ℚ] ℂ := Polynomial.SplittingField.lift Pℚ (IsAlgClosed.splits _)
  let R_K : Multiset K := (Pℚ.map (algebraMap ℚ K)).roots
  have hsplits_K : (Pℚ.map (algebraMap ℚ K)).Splits := Polynomial.SplittingField.splits Pℚ
  have hR_K_card : R_K.card = 2 * g := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsplits_K,
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ K).injective, hPℚ_deg]
  have hP_K_prod : P.map (Int.castRingHom K) = (R_K.map fun α ↦ X - C α).prod := by
    rw [show P.map (Int.castRingHom K) = Pℚ.map (algebraMap ℚ K) by rw [Polynomial.map_map]; rfl]
    have heq := hsplits_K.eq_prod_roots
    rwa [(hPℚ_monic.map _).leadingCoeff, map_one, one_mul] at heq
  have hInt : ∀ α ∈ R_K, IsIntegral ℤ α := fun α hα ↦ ⟨P, hP_monic, by
    rw [← Polynomial.eval_map]; change (P.map (Int.castRingHom K)).eval α = 0
    rw [hP_K_prod, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff]
    exact Multiset.mem_map.mpr ⟨X - C α, Multiset.mem_map_of_mem _ hα, by simp⟩⟩
  let liftInt (x : K) : NumberField.RingOfIntegers K :=
    if hx : IsIntegral ℤ x then ⟨x, hx⟩ else 0
  let R : Multiset (NumberField.RingOfIntegers K) := R_K.map liftInt
  have hR_coe : R.map (fun α : NumberField.RingOfIntegers K ↦ (α : K)) = R_K := by
    rw [Multiset.map_map]; conv_rhs => rw [← Multiset.map_id R_K]
    exact Multiset.map_congr rfl fun α hα ↦ by simp [liftInt, hInt α hα]; rfl
  let Rℂ : Multiset ℂ := R.map (fun α : NumberField.RingOfIntegers K ↦ ι (α : K))
  have hRℂ_eq : Rℂ = R_K.map ι := by rw [← hR_coe, Multiset.map_map]; rfl
  have hRℂ_card : Rℂ.card = 2 * g := by simp [Rℂ, hRℂ_eq, hR_K_card]
  have hPℂ_prod : P.map (Int.castRingHom ℂ) = (Rℂ.map fun β ↦ X - C β).prod := by
    have hmap : P.map (Int.castRingHom ℂ) = (P.map (Int.castRingHom K)).map ι.toRingHom := by
      rw [Polynomial.map_map]; congr 1; ext x; simp
    rw [hmap, hP_K_prod, Polynomial.map_multiset_prod, Multiset.map_map, hRℂ_eq, Multiset.map_map]
    congr 1; exact Multiset.map_congr rfl fun α _ ↦ by simp
  have hRℂ_ne : ∀ β ∈ Rℂ, β ≠ 0 := by
    rintro β hβ rfl
    have h0 : (P.map (Int.castRingHom ℂ)).eval 0 = 0 := by
      rw [hPℂ_prod, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff]
      exact Multiset.mem_map.mpr ⟨X - C 0, Multiset.mem_map_of_mem _ hβ, by simp⟩
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h0
    exact hP0 (Int.cast_eq_zero.mp h0)
  have hLℂ_eq : L.map (Int.castRingHom ℂ) = (Rℂ.map fun β ↦ 1 - C β * X).prod := by
    apply Polynomial.funext; intro z
    rcases eq_or_ne z 0 with rfl | hz
    · rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, hL0, eq_intCast,
        Int.cast_one, Polynomial.eval_multiset_prod]
      have h1 : (Rℂ.map fun β ↦ 1 - C β * X).map (Polynomial.eval 0) =
          Multiset.replicate Rℂ.card (1 : ℂ) := by
        rw [Multiset.map_map, ← Multiset.map_const']
        exact Multiset.map_congr rfl fun β _ ↦ by simp
      rw [h1, Multiset.prod_replicate, one_pow]
    · set Lℂ : ℂ[X] := L.map (Int.castRingHom ℂ)
      have hLℂ_deg : Lℂ.natDegree = 2 * g := by
        rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hL_deg]
      have hPℂ_rev : P.map (Int.castRingHom ℂ) = Lℂ.reverse := by
        ext n; rw [Polynomial.coeff_map, Polynomial.coeff_reverse, Polynomial.coeff_reverse,
          hL_deg, hLℂ_deg, Polynomial.coeff_map]
      have hev := pow_card_mul_eval_inv hLℂ_deg hz
      rw [← hPℂ_rev, hPℂ_prod, ← hRℂ_card] at hev
      simp only [Polynomial.eval_multiset_prod, Multiset.map_map] at hev ⊢
      rw [pow_card_mul_multiset_prod] at hev; rw [← hev]; congr 1
      refine Multiset.map_congr rfl fun α _ ↦ ?_
      simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_one, Polynomial.eval_mul]
      rw [mul_sub, mul_inv_cancel₀ hz]; ring
  refine ⟨K, inferInstance, hNF, ι.toRingHom, R, hLℂ_eq, fun α hα ↦ ?_⟩
  have hmem : ι (α : K) ∈ Rℂ := Multiset.mem_map_of_mem _ hα
  exact TauCeti.norm_eq_sqrt_of_mem_reciprocalRoots hF hex hLℂ_eq hmem (hRℂ_ne _ hmem)

private lemma classNumber_coe_ringOfIntegers_eq_prod {k : Type u} {F : Type v}
    {k' : Type u'} {F' : Type v'}
    [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Field k'] [Field F'] [Algebra k k'] [Algebra k F'] [Algebra k' F'] [Algebra F F']
    [IsScalarTower k k' F'] [IsScalarTower k F F']
    [FiniteDimensional k k'] [FiniteDimensional F F']
    (hcomp : constantCompositum F k' F' = ⊤)
    {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ)
    {R : Multiset (NumberField.RingOfIntegers K)}
    (hL : (TauCeti.zetaPolynomial k F).map (Int.castRingHom ℂ) =
      ((R.map fun α : NumberField.RingOfIntegers K ↦ ι (α : K)).map
        fun β ↦ 1 - Polynomial.C β * Polynomial.X).prod) :
    ((Divisor.classNumber (hF.of_constantCompositum_eq_top hcomp) : ℤ) :
      NumberField.RingOfIntegers K) =
      (R.map fun α ↦ 1 - α ^ Module.finrank k k').prod := by
  have hprod := classNumber_constantCompositum_eq_prod hF hex hcomp hL
  have hmap : (((R.map fun α ↦ 1 - α ^ Module.finrank k k').prod :
      NumberField.RingOfIntegers K) : K) =
      (R.map fun α : NumberField.RingOfIntegers K ↦
        (1 - (α : K) ^ Module.finrank k k')).prod := by
    change algebraMap (NumberField.RingOfIntegers K) K _ = _
    rw [map_multiset_prod, Multiset.map_map]; congr 1
  have hmapℂ : ι (((R.map fun α ↦ 1 - α ^ Module.finrank k k').prod :
      NumberField.RingOfIntegers K) : K) =
      ((R.map fun α : NumberField.RingOfIntegers K ↦ ι (α : K)).map
        fun β ↦ 1 - β ^ Module.finrank k k').prod := by
    rw [hmap, map_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1; exact Multiset.map_congr rfl fun α _ ↦ by simp
  have hlhs : ι ((((Divisor.classNumber (hF.of_constantCompositum_eq_top hcomp) : ℤ) :
      NumberField.RingOfIntegers K) : K)) =
      (Divisor.classNumber (hF.of_constantCompositum_eq_top hcomp) : ℂ) := by simp
  exact NumberField.RingOfIntegers.coe_injective
    (ι.injective (hlhs.trans (hprod.trans hmapℂ.symm)))

private lemma quotient_mk_one_sub_pow_prime_pow {A : Type*} [CommRing A]
    {p : ℕ} (hp : p.Prime) (a : A) :
    ∀ n : ℕ, Ideal.Quotient.mk (Ideal.span {(p : A)}) ((1 - a) ^ (p ^ n)) =
      Ideal.Quotient.mk (Ideal.span {(p : A)}) (1 - a ^ (p ^ n)) := by
  let π : A →+* A ⧸ Ideal.span {(p : A)} := Ideal.Quotient.mk (Ideal.span {(p : A)})
  have hp0 : π (p : A) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hstep : ∀ x : A, π ((1 - x) ^ p) = π (1 - x ^ p) := by
    intro x
    have hbin : ((-x) + 1) ^ p = (-x) ^ p + 1 +
        (p : A) * ∑ k ∈ Finset.Ioo 0 p, ((p.choose k / p : ℕ) : A) * (-x) ^ k := by
      rw [add_pow, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos p)),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
          ⟨hp.ne_zero, Finset.mem_range.mpr (Nat.lt_succ_self p)⟩)]
      simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one,
        Nat.choose_self, Nat.sub_self]
      rw [show ((Finset.range (p + 1)).erase 0).erase p = Finset.Ioo 0 p by
        ext k; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ioo]; omega,
        Finset.mul_sum]
      have hsum : ∑ k ∈ Finset.Ioo 0 p, (-x) ^ k * (p.choose k : A) =
          ∑ k ∈ Finset.Ioo 0 p, (p : A) * (((p.choose k / p : ℕ) : A) * (-x) ^ k) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hdvd := Nat.Prime.dvd_choose_self hp (Finset.mem_Ioo.mp hk).1.ne'
          (Finset.mem_Ioo.mp hk).2
        rw [show (p.choose k : A) = (p : A) * ((p.choose k / p : ℕ) : A) by
          rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]]; ring
      rw [hsum]; ring
    have hpow_neg : π ((-x) ^ p) = π (-x ^ p) := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · rw [neg_sq]
        exact sub_eq_zero.mp (by
          rw [← map_sub, show x ^ 2 - (-x ^ 2) = ((2 : ℕ) : A) * x ^ 2 by push_cast; ring,
            map_mul, hp0, zero_mul])
      · rw [neg_pow, (Nat.odd_iff.mpr hodd).neg_one_pow, neg_one_mul]
    rw [sub_eq_neg_add, hbin, map_add, map_add, map_mul, hp0, zero_mul, add_zero, hpow_neg,
      ← map_add, add_comm, ← sub_eq_add_neg]
  intro n; induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_mul, map_pow, ih, ← map_pow, hstep, ← pow_mul]

/-- **Rosen's mod-`p` class number congruence**: for an algebraic function field `F / k` over a
finite exact constant field `k` and a finite constant-field extension `F' = F \cdot k'` of
prime-power degree `[k' : k] = p ^ n`, one has
`(p : ℤ) ∣ (Divisor.classNumber hF' : ℤ) - (Divisor.classNumber hF : ℤ) ^ (p ^ n)`. -/
theorem classNumber_mod_prime_constantCompositum_pow {k F k' F' : Type*}
    [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Field k'] [Field F'] [Algebra k k'] [Algebra k F'] [Algebra k' F'] [Algebra F F']
    [IsScalarTower k k' F'] [IsScalarTower k F F']
    [FiniteDimensional k k'] [FiniteDimensional F F']
    (hcomp : constantCompositum F k' F' = ⊤)
    {p n : ℕ} (hp : p.Prime) (hr : Module.finrank k k' = p ^ n) :
    (p : ℤ) ∣ (Divisor.classNumber (hF.of_constantCompositum_eq_top hcomp) : ℤ) -
      (Divisor.classNumber hF : ℤ) ^ (p ^ n) := by
  obtain ⟨K, _, _, ι, R, hL, _⟩ := exists_roots_in_ringOfIntegers hF hex
  have hF'_coe := classNumber_coe_ringOfIntegers_eq_prod hF hex hcomp ι hL
  rw [hr] at hF'_coe
  have hF_prod : (Divisor.classNumber hF : ℂ) =
      ((R.map fun α : NumberField.RingOfIntegers K ↦ ι (α : K)).map fun β ↦ 1 - β).prod := by
    have hev := congrArg (Polynomial.eval 1) hL
    rw [Polynomial.eval_map, Polynomial.eval₂_at_one, eq_intCast,
      TauCeti.eval_one_zetaPolynomial hF (exists_divisor_degree_eq_one hF hex)] at hev
    simpa [Polynomial.eval_multiset_prod] using hev
  have hF_coe : ((Divisor.classNumber hF : ℤ) : NumberField.RingOfIntegers K) =
      (R.map fun α ↦ 1 - α).prod := by
    have hmap : ι (((R.map fun α ↦ 1 - α).prod : NumberField.RingOfIntegers K) : K) =
        ((R.map fun α : NumberField.RingOfIntegers K ↦ ι (α : K)).map fun β ↦ 1 - β).prod := by
      change ι (algebraMap (NumberField.RingOfIntegers K) K _) = _
      rw [map_multiset_prod, Multiset.map_map, map_multiset_prod, Multiset.map_map,
        Multiset.map_map]
      congr 1; exact Multiset.map_congr rfl fun α _ ↦ by simp
    have hlhs : ι (((Divisor.classNumber hF : ℤ) : NumberField.RingOfIntegers K) : K) =
        (Divisor.classNumber hF : ℂ) := by simp
    exact NumberField.RingOfIntegers.coe_injective
      (ι.injective (hlhs.trans (hF_prod.trans hmap.symm)))
  let π : NumberField.RingOfIntegers K →+*
      NumberField.RingOfIntegers K ⧸ Ideal.span {(p : NumberField.RingOfIntegers K)} :=
    Ideal.Quotient.mk _
  have hprod_pow : ∀ M : Multiset (NumberField.RingOfIntegers K),
      π (M.map fun α ↦ 1 - α ^ (p ^ n)).prod = π ((M.map fun α ↦ 1 - α).prod ^ (p ^ n)) := by
    intro M; induction M using Multiset.induction_on with
    | empty => simp
    | @cons α M ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, mul_pow]
      rw [ih, quotient_mk_one_sub_pow_prime_pow hp α n]
  have hmod : π ((Divisor.classNumber (hF.of_constantCompositum_eq_top hcomp) : ℤ) :
      NumberField.RingOfIntegers K) =
      π (((Divisor.classNumber hF : ℤ) : NumberField.RingOfIntegers K) ^ (p ^ n)) := by
    rw [hF'_coe, hF_coe]; exact hprod_pow R
  have hmem : (((Divisor.classNumber (hF.of_constantCompositum_eq_top hcomp) : ℤ) -
      (Divisor.classNumber hF : ℤ) ^ (p ^ n) : ℤ) : NumberField.RingOfIntegers K) ∈
      Ideal.span {(p : NumberField.RingOfIntegers K)} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]; change π _ = 0
    rw [Int.cast_sub, Int.cast_pow, map_sub, hmod, map_pow, sub_self]
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hmem
  have hy_K : ∃ m : ℤ, algebraMap ℤ ℚ m =
      (((Divisor.classNumber (hF.of_constantCompositum_eq_top hcomp) : ℤ) -
        (Divisor.classNumber hF : ℤ) ^ (p ^ n) : ℤ) : ℚ) / p := by
    rw [← IsIntegrallyClosed.isIntegral_iff]
    have hK_eq : algebraMap ℚ K
        ((((Divisor.classNumber (hF.of_constantCompositum_eq_top hcomp) : ℤ) -
          (Divisor.classNumber hF : ℤ) ^ (p ^ n) : ℤ) : ℚ) / p) = (y : K) := by
      have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      rw [map_div₀, map_natCast, div_eq_iff hp0]
      simpa [mul_comm] using congrArg (algebraMap (NumberField.RingOfIntegers K) K) hy
    have hint : IsIntegral ℤ (y : K) := NumberField.RingOfIntegers.isIntegral_coe y
    rw [← hK_eq] at hint; exact isIntegral_algebraMap_iff.mp hint
  obtain ⟨m, hm⟩ := hy_K
  refine ⟨m, ?_⟩
  have hq : (((Divisor.classNumber (hF.of_constantCompositum_eq_top hcomp) : ℤ) -
      (Divisor.classNumber hF : ℤ) ^ (p ^ n) : ℤ) : ℚ) = ((p : ℤ) * m : ℚ) := by
    change (m : ℚ) = _ at hm
    rw [eq_div_iff (Nat.cast_ne_zero.mpr hp.ne_zero)] at hm
    simpa [mul_comm] using hm.symm
  exact_mod_cast hq

/-- If `p` is prime and `p ∤ h_F`, then for every constant-field extension `F' = F \cdot k'`
of degree `p ^ n`, `p ∤ h_{F'}` and the `p`-primary torsion subgroup of `Cl^0(F')` is trivial. -/
theorem qPrimaryTorsionCard_constantCompositum_eq_one_of_not_dvd {k F k' F' : Type*}
    [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Field k'] [Field F'] [Algebra k k'] [Algebra k F'] [Algebra k' F'] [Algebra F F']
    [IsScalarTower k k' F'] [IsScalarTower k F F']
    [FiniteDimensional k k'] [FiniteDimensional F F']
    (hcomp : constantCompositum F k' F' = ⊤)
    {p n : ℕ} (hp : p.Prime) (hr : Module.finrank k k' = p ^ n)
    (hndvd : ¬ p ∣ Divisor.classNumber hF) :
    ¬ p ∣ Divisor.classNumber (hF.of_constantCompositum_eq_top hcomp) ∧
      qPrimaryTorsionCard ↥(Divisor.degreeClass (hF.of_constantCompositum_eq_top hcomp)).ker p =
        1 := by
  have hF' := hF.of_constantCompositum_eq_top hcomp
  have hmod := classNumber_mod_prime_constantCompositum_pow hF hex hcomp hp hr
  have hndvd' : ¬ p ∣ Divisor.classNumber hF' := by
    intro hdvd
    have hdvd_pow : (p : ℤ) ∣ (Divisor.classNumber hF : ℤ) ^ (p ^ n) := by
      simpa using dvd_sub (Int.natCast_dvd_natCast.mpr hdvd) hmod
    exact hndvd (hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp hdvd_pow))
  refine ⟨hndvd', ?_⟩
  have _ : Finite k' := Module.finite_of_finite k
  have _ : Finite ↥(Divisor.degreeClass hF').ker := Divisor.finite_ker_degreeClass hF'
  rw [qPrimaryTorsionCard_eq_one_iff _ hp, ← Divisor.classNumber_def hF']; exact hndvd'

end RosenModPrime

/-! ### 4. Uniform bound on prime-to-`p` primary torsion across `p^n`-extensions -/

section LeitzelRosenBoundedTorsion

private lemma one_add_pow_sub_one_factor {A : Type*} [CommRing A] (p : ℕ) (hp : 1 ≤ p) (x : A) :
    (1 + x) ^ p - 1 = x * ((p : A) + x *
      ∑ j ∈ Finset.Ico 2 (p + 1), (p.choose j : A) * x ^ (j - 2)) := by
  have h0 : 0 ∈ Finset.range (p + 1) := by simp
  have h1 : 1 ∈ (Finset.range (p + 1)).erase 0 := by simp; omega
  rw [add_comm 1 x, add_pow, ← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1,
    show ((Finset.range (p + 1)).erase 0).erase 1 = Finset.Ico 2 (p + 1) by
      ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega]
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, pow_one,
    Nat.choose_one_right]
  have hsum : ∑ j ∈ Finset.Ico 2 (p + 1), x ^ j * (p.choose j : A) =
      x * (x * ∑ j ∈ Finset.Ico 2 (p + 1), (p.choose j : A) * x ^ (j - 2)) := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
    have hpow : x * (x * x ^ (j - 2)) = x ^ j := by
      rw [← mul_assoc, ← pow_two, ← pow_add, show 2 + (j - 2) = j by omega]
    calc x ^ j * (p.choose j : A) = (p.choose j : A) * x ^ j := mul_comm _ _
      _ = (p.choose j : A) * (x * (x * x ^ (j - 2))) := by rw [hpow]
      _ = x * (x * ((p.choose j : A) * x ^ (j - 2))) := by ring
  rw [hsum]; ring

private lemma exists_heightOneSpectrum_above_prime {K : Type} [Field K] [NumberField K]
    {q : ℕ} (hq : q.Prime) :
    ∃ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
      (q : NumberField.RingOfIntegers K) ∈ v.asIdeal := by
  let I : Ideal (NumberField.RingOfIntegers K) := Ideal.span {(q : NumberField.RingOfIntegers K)}
  have hI_ne : I ≠ ⊤ := by
    intro htop; obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_top.mp htop
    have hint : IsIntegral ℤ ((1 : ℚ) / q) := by
      have hu_K : algebraMap ℚ K ((1 : ℚ) / q) =
          algebraMap (NumberField.RingOfIntegers K) K
            ((u⁻¹ : (NumberField.RingOfIntegers K)ˣ) : NumberField.RingOfIntegers K) := by
        rw [map_div₀, map_one, map_natCast, div_eq_iff (Nat.cast_ne_zero.mpr hq.ne_zero)]
        have hu_eq : algebraMap (NumberField.RingOfIntegers K) K
            (u : NumberField.RingOfIntegers K) = (q : K) := by
          simpa using congrArg (algebraMap (NumberField.RingOfIntegers K) K) hu
        rw [← hu_eq]; simp
      have hi := NumberField.RingOfIntegers.isIntegral_coe
        ((u⁻¹ : (NumberField.RingOfIntegers K)ˣ) : NumberField.RingOfIntegers K)
      change IsIntegral ℤ (algebraMap (NumberField.RingOfIntegers K) K _) at hi
      rw [← hu_K] at hi; exact isIntegral_algebraMap_iff.mp hi
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    change (m : ℚ) = 1 / q at hm
    rw [eq_div_iff (Nat.cast_ne_zero.mpr hq.ne_zero)] at hm
    have hmul : m * (q : ℤ) = 1 := by exact_mod_cast hm
    exact hq.not_dvd_one (Int.natCast_dvd_natCast.mp ⟨m, mul_comm m q ▸ hmul.symm⟩)
  obtain ⟨𝔪, hmax, hle⟩ := Ideal.exists_le_maximal I hI_ne
  have hne_bot : 𝔪 ≠ ⊥ := by
    intro hbot; rw [hbot] at hmax
    refine NumberField.RingOfIntegers.not_isField K ⟨exists_pair_ne _, mul_comm, fun {x} hx ↦ ?_⟩
    have hlt : (⊥ : Ideal (NumberField.RingOfIntegers K)) < Ideal.span {x} :=
      bot_lt_iff_ne_bot.mpr (mt Ideal.span_singleton_eq_bot.mp hx)
    have h1 : (1 : NumberField.RingOfIntegers K) ∈ Ideal.span {x} := by
      rw [(Ideal.isMaximal_def.mp hmax).2 (Ideal.span {x}) hlt]; exact Submodule.mem_top
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp h1; exact ⟨y, mul_comm y x ▸ hy.symm⟩
  exact ⟨⟨𝔪, hmax.isPrime, hne_bot⟩, hle (Ideal.subset_span (Set.mem_singleton _))⟩

private lemma intValuation_one_sub_pow_prime_pow_lower_bound {K : Type} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))
    {p : ℕ} (hp : p.Prime) (hp_not : (p : NumberField.RingOfIntegers K) ∉ v.asIdeal)
    {α : NumberField.RingOfIntegers K} (hne : ∀ m : ℕ, 1 ≤ m → α ^ m ≠ 1) :
    ∃ B : ℕ, ∀ n : ℕ,
      WithZero.exp (-(B : ℤ)) ≤ v.intValuation (1 - α ^ (p ^ n)) := by
  by_cases hmem : ∃ n₀ : ℕ, 1 - α ^ (p ^ n₀) ∈ v.asIdeal
  · obtain ⟨n₀, hn₀⟩ := hmem
    have hval_const : ∀ m : ℕ,
        v.intValuation (α ^ (p ^ (n₀ + m)) - 1) = v.intValuation (α ^ (p ^ n₀) - 1) ∧
          α ^ (p ^ (n₀ + m)) - 1 ∈ v.asIdeal := by
      intro m; induction m with
      | zero => exact ⟨rfl, by rw [← neg_sub]; exact v.asIdeal.neg_mem hn₀⟩
      | succ m ih =>
        set x : NumberField.RingOfIntegers K := α ^ (p ^ (n₀ + m)) - 1
        have hstep : α ^ (p ^ (n₀ + (m + 1))) - 1 = (1 + x) ^ p - 1 := by
          rw [← add_assoc, pow_succ, pow_mul, show 1 + x = α ^ (p ^ (n₀ + m)) by simp [x]]
        rw [hstep, one_add_pow_sub_one_factor p hp.one_le x]
        set S : NumberField.RingOfIntegers K :=
          ∑ j ∈ Finset.Ico 2 (p + 1), (p.choose j : NumberField.RingOfIntegers K) * x ^ (j - 2)
        have hv1 : v.intValuation ((p : NumberField.RingOfIntegers K) + x * S) = 1 :=
          v.intValuation_eq_one_iff.mpr fun hadd ↦
            hp_not (by simpa using v.asIdeal.sub_mem hadd (v.asIdeal.mul_mem_right S ih.2))
        exact ⟨by rw [map_mul, hv1, mul_one]; exact ih.1, v.asIdeal.mul_mem_right _ ih.2⟩
    have hval_ne : ∀ n : ℕ, v.intValuation (1 - α ^ (p ^ n)) ≠ 0 := fun n ↦
      v.intValuation_ne_zero _ (sub_ne_zero.mpr (hne (p ^ n) (Nat.one_le_pow n p hp.pos)).symm)
    have hex_exp : ∀ n : ℕ,
        ∃ e : ℕ, v.intValuation (1 - α ^ (p ^ n)) = WithZero.exp (-(e : ℤ)) := by
      intro n; obtain ⟨z, hz⟩ := WithZero.ne_zero_iff_exists.mp (hval_ne n)
      have hnonpos : Multiplicative.toAdd z ≤ 0 :=
        Multiplicative.toAdd_le.mpr (WithZero.coe_le_coe.mp (hz ▸ v.intValuation_le_one _))
      refine ⟨(-Multiplicative.toAdd z).toNat, ?_⟩
      rw [← hz]; congr 1; apply Multiplicative.toAdd.injective
      change Multiplicative.toAdd z = -((-Multiplicative.toAdd z).toNat : ℤ)
      rw [Int.toNat_of_nonneg (neg_nonneg.mpr hnonpos), neg_neg]
    choose e he using hex_exp
    let B := Finset.sup (Finset.range (n₀ + 1)) e
    refine ⟨B, fun n ↦ ?_⟩
    rcases le_or_gt n n₀ with hle | hgt
    · rw [he n, WithZero.exp_le_exp]
      have he_le : e n ≤ B := Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      omega
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = n₀ + m := ⟨n - n₀, by omega⟩
      have hneg : v.intValuation (1 - α ^ (p ^ (n₀ + m))) =
          v.intValuation (α ^ (p ^ (n₀ + m)) - 1) := by
        rw [← neg_sub (α ^ (p ^ (n₀ + m))) 1, Valuation.map_neg]
      have hneg0 : v.intValuation (1 - α ^ (p ^ n₀)) =
          v.intValuation (α ^ (p ^ n₀) - 1) := by
        rw [← neg_sub (α ^ (p ^ n₀)) 1, Valuation.map_neg]
      rw [hneg, (hval_const m).1, ← hneg0, he n₀, WithZero.exp_le_exp]
      have he_le : e n₀ ≤ B := Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self n₀))
      omega
  · push Not at hmem
    exact ⟨0, fun n ↦ by
      rw [Nat.cast_zero, neg_zero, WithZero.exp_zero, v.intValuation_eq_one_iff.mpr (hmem n)]⟩

private lemma multiset_prod_intValuation_lower_bound {R : Type*} [CommRing R] [IsDedekindDomain R]
    (v : IsDedekindDomain.HeightOneSpectrum R) {p : ℕ} (M : Multiset R)
    (hM : ∀ α ∈ M, ∃ B : ℕ, ∀ n : ℕ, WithZero.exp (-(B : ℤ)) ≤ v.intValuation (1 - α ^ (p ^ n))) :
    ∃ B : ℕ, ∀ n : ℕ,
      WithZero.exp (-(B : ℤ)) ≤ (M.map fun α ↦ v.intValuation (1 - α ^ (p ^ n))).prod := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨0, fun _ ↦ by simp⟩
  | @cons a M ih =>
    obtain ⟨b, hb⟩ := hM a (Multiset.mem_cons_self a M)
    obtain ⟨B, hB⟩ := ih fun x hx ↦ hM x (Multiset.mem_cons_of_mem hx)
    refine ⟨b + B, fun n ↦ ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons, Nat.cast_add, neg_add, WithZero.exp_add]
    exact mul_le_mul' (hb n) (hB n)

/-- **Leitzel--Rosen bounded primary torsion theorem**: for an algebraic function field `F / k`
over a finite exact constant field `k` and distinct primes `p ≠ q`, there exists a uniform bound
`B : ℕ` such that for every finite constant-field extension `F' = F \cdot k'` of degree
`[k' : k] = p ^ n`, one has `v_q(h_{F'}) ≤ B` and `qPrimaryTorsionCard (Cl^0(F')) q ≤ q ^ B`. -/
theorem exists_bound_qPrimaryTorsionCard_constantCompositum_pow
    {k : Type u} {F : Type v} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ∃ B : ℕ, ∀ (n : ℕ) (k' : Type u') (F' : Type v')
      [Field k'] [Field F'] [Algebra k k'] [Algebra k F'] [Algebra k' F'] [Algebra F F']
      [IsScalarTower k k' F'] [IsScalarTower k F F']
      [FiniteDimensional k k'] [FiniteDimensional F F']
      (hcomp : constantCompositum F k' F' = ⊤),
      Module.finrank k k' = p ^ n →
      (Divisor.classNumber (hF.of_constantCompositum_eq_top hcomp)).factorization q ≤ B ∧
        qPrimaryTorsionCard ↥(Divisor.degreeClass (hF.of_constantCompositum_eq_top hcomp)).ker q ≤
          q ^ B := by
  obtain ⟨K, _, _, ι, R, hL, hnorm⟩ := exists_roots_in_ringOfIntegers hF hex
  obtain ⟨v, hvq⟩ := exists_heightOneSpectrum_above_prime (K := K) hq
  have hvp_not : (p : NumberField.RingOfIntegers K) ∉ v.asIdeal := by
    intro hvp
    have hab := Nat.gcd_eq_gcd_ab p q
    rw [(Nat.coprime_primes hp hq).mpr hpq, Nat.cast_one] at hab
    have h1 : (1 : NumberField.RingOfIntegers K) ∈ v.asIdeal := by
      rw [show (1 : NumberField.RingOfIntegers K) = (p : NumberField.RingOfIntegers K) *
        (p.gcdA q : NumberField.RingOfIntegers K) +
          (q : NumberField.RingOfIntegers K) * (p.gcdB q : NumberField.RingOfIntegers K) by
        exact_mod_cast hab]
      exact v.asIdeal.add_mem (v.asIdeal.mul_mem_right _ hvp) (v.asIdeal.mul_mem_right _ hvq)
    exact v.asIdeal.ne_top_iff_one.mp v.isMaximal.ne_top h1
  have hα_ne : ∀ α ∈ R, ∀ m : ℕ, 1 ≤ m → α ^ m ≠ 1 := by
    intro α hα m hm heq
    have hk1 : (1 : ℝ) < (Nat.card k : ℝ) := by exact_mod_cast Finite.one_lt_card (α := k)
    have hq_gt : (1 : ℝ) < Real.sqrt (Nat.card k) :=
      (Real.lt_sqrt zero_le_one).mpr (by simpa using hk1)
    have hnorm_pow : 1 < ‖ι ((α ^ m : NumberField.RingOfIntegers K) : K)‖ := by
      change 1 < ‖ι ((α : K) ^ m)‖; rw [map_pow, norm_pow, hnorm α hα]
      exact one_lt_pow₀ hq_gt (by omega)
    have h1 : (ι ((α ^ m : NumberField.RingOfIntegers K) : K)) = 1 := by rw [heq]; simp
    rw [h1, norm_one] at hnorm_pow; exact lt_irrefl (1 : ℝ) hnorm_pow
  obtain ⟨B, hB⟩ := multiset_prod_intValuation_lower_bound v (p := p) R fun α hα ↦
    intValuation_one_sub_pow_prime_pow_lower_bound v hp hvp_not (hα_ne α hα)
  refine ⟨B, fun n k' F' _ _ _ _ _ _ _ _ _ _ hcomp hr ↦ ?_⟩
  have hF' := hF.of_constantCompositum_eq_top hcomp
  have _ : Finite k' := Module.finite_of_finite k
  have hcoe := classNumber_coe_ringOfIntegers_eq_prod hF hex hcomp ι hL
  rw [hr] at hcoe
  have hval_ge : WithZero.exp (-(B : ℤ)) ≤
      v.intValuation ((Divisor.classNumber hF' : ℤ) : NumberField.RingOfIntegers K) := by
    rw [hcoe, map_multiset_prod, Multiset.map_map]; exact hB n
  set m := (Divisor.classNumber hF').factorization q
  obtain ⟨c, hc⟩ := Nat.ordProj_dvd (Divisor.classNumber hF') q
  have hq_val : v.intValuation (q : NumberField.RingOfIntegers K) ≤
      WithZero.exp (-(1 : ℕ) : ℤ) :=
    (v.intValuation_le_pow_iff_mem (q : NumberField.RingOfIntegers K) 1).mpr (by simpa using hvq)
  have hval_le : v.intValuation ((Divisor.classNumber hF' : ℤ) : NumberField.RingOfIntegers K) ≤
      WithZero.exp (-(m : ℤ)) := by
    have hcast : ((Divisor.classNumber hF' : ℤ) : NumberField.RingOfIntegers K) =
        (q : NumberField.RingOfIntegers K) ^ m * (c : NumberField.RingOfIntegers K) := by
      exact_mod_cast hc
    rw [hcast, map_mul, map_pow]
    calc v.intValuation (q : NumberField.RingOfIntegers K) ^ m *
            v.intValuation (c : NumberField.RingOfIntegers K)
        ≤ v.intValuation (q : NumberField.RingOfIntegers K) ^ m * 1 :=
          mul_le_mul_of_nonneg_left (v.intValuation_le_one _) zero_le
      _ = v.intValuation (q : NumberField.RingOfIntegers K) ^ m := mul_one _
      _ ≤ (WithZero.exp (-(1 : ℕ) : ℤ)) ^ m := pow_le_pow_left₀ zero_le hq_val m
      _ = WithZero.exp (-(m : ℤ)) := by rw [← WithZero.exp_nsmul]; simp
  have hm_le : m ≤ B := by
    have hle := hval_ge.trans hval_le; rw [WithZero.exp_le_exp] at hle; omega
  have _ : Finite ↥(Divisor.degreeClass hF').ker := Divisor.finite_ker_degreeClass hF'
  refine ⟨hm_le, qPrimaryTorsionCard_le_of_factorization_le _ hq ?_⟩
  rw [← Divisor.classNumber_def hF']; exact hm_le

end LeitzelRosenBoundedTorsion

/-! ### 5. Non-vacuity and concrete function-field witnesses -/

section ConcreteWitnesses

/-- Genus-$0$ witness: for every prime `p` and exponent `n`, `𝔽₂(X)` admits a degree-`p ^ n`
constant extension `F' / k'` satisfying `p ∤ h_{F'}` and trivial `p`-primary torsion in
`Cl^0(F')`. -/
theorem qPrimaryTorsionCard_ratFunc_zmod_two_constantExtension
    {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ∃ (F' : IntermediateField (RatFunc (ZMod 2)) (AlgebraicClosure (RatFunc (ZMod 2))))
      (k' : IntermediateField (ZMod 2) F'),
      FiniteDimensional (ZMod 2) k' ∧ FiniteDimensional (RatFunc (ZMod 2)) F' ∧
        constantCompositum (RatFunc (ZMod 2)) k' F' = ⊤ ∧
        Module.finrank (ZMod 2) k' = p ^ n ∧
        ∀ [FiniteDimensional (ZMod 2) k'] [FiniteDimensional (RatFunc (ZMod 2)) F']
          (hcomp : constantCompositum (RatFunc (ZMod 2)) k' F' = ⊤),
          ¬ p ∣ Divisor.classNumber
              ((IsFunctionField.ratFunc (ZMod 2)).of_constantCompositum_eq_top hcomp) ∧
          qPrimaryTorsionCard
            ↥(Divisor.degreeClass ((IsFunctionField.ratFunc (ZMod 2)).of_constantCompositum_eq_top
              hcomp)).ker p = 1 := by
  have hr : 0 < p ^ n := pow_pos hp.pos n
  obtain ⟨F', k', hfd_k', _, _, hfin, _, hcomp⟩ :=
    exists_constantExtension_finrank_eq (k := ZMod 2) (RatFunc (ZMod 2)) (p ^ n) hr
  have hfd_F' : FiniteDimensional (RatFunc (ZMod 2)) F' :=
    finiteDimensional_of_constantCompositum_eq_top (k := ZMod 2) hcomp
  refine ⟨F', k', hfd_k', hfd_F', hcomp, hfin, fun hc ↦ ?_⟩
  have hndvd : ¬ p ∣ Divisor.classNumber (IsFunctionField.ratFunc (ZMod 2)) := by
    rw [Divisor.classNumber_ratFunc (ZMod 2)]
    exact hp.not_dvd_one
  exact qPrimaryTorsionCard_constantCompositum_eq_one_of_not_dvd
    (IsFunctionField.ratFunc (ZMod 2)) isIntegrallyClosedIn_ratFunc hc hp hfin hndvd

private lemma exists_constantExtension_bounds_of_functionField {k : Type u} {F : Type v}
    [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ∃ B : ℕ, ∀ n : ℕ,
      ∃ (F' : IntermediateField F (AlgebraicClosure F)) (k' : IntermediateField k F'),
        FiniteDimensional k k' ∧ FiniteDimensional F F' ∧
          constantCompositum F k' F' = ⊤ ∧ Module.finrank k k' = p ^ n ∧
          ∀ [FiniteDimensional k k'] [FiniteDimensional F F']
            (hcomp : constantCompositum F k' F' = ⊤),
            (Divisor.classNumber (hF.of_constantCompositum_eq_top hcomp)).factorization q ≤ B ∧
            qPrimaryTorsionCard
              ↥(Divisor.degreeClass (hF.of_constantCompositum_eq_top hcomp)).ker q ≤ q ^ B := by
  obtain ⟨B, hB⟩ := exists_bound_qPrimaryTorsionCard_constantCompositum_pow hF hex hp hq hpq
  refine ⟨B, fun n ↦ ?_⟩
  obtain ⟨F', k', hfd_k', _, _, hfin, _, hcomp⟩ :=
    exists_constantExtension_finrank_eq (k := k) F (p ^ n) (pow_pos hp.pos n)
  have hfd_F' : FiniteDimensional F F' :=
    finiteDimensional_of_constantCompositum_eq_top (k := k) hcomp
  exact ⟨F', k', hfd_k', hfd_F', hcomp, hfin, fun hc ↦ hB n ↥k' ↥F' hc hfin⟩

/-- Genus-$1$ witness: on the elliptic function field of `y^2 = x^3 - x` over `𝔽₃`, for any
distinct primes `p ≠ q`, there exists a uniform bound `B` for the `q`-primary torsion cardinality
of `Cl^0(F')` across all constant extensions `F'` of degree `p ^ n` (realized concretely inside
`AlgebraicClosure F`). -/
theorem exists_constantExtension_curveX3SubX_zmod_three_bounds
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    let F := (CurveX3SubX.curve (ZMod 3)).toAffine.FunctionField
    let hF : IsFunctionField (ZMod 3) F :=
      WeierstrassCurve.Affine.isFunctionField (CurveX3SubX.curve (ZMod 3)).toAffine
    ∃ B : ℕ, ∀ n : ℕ,
      ∃ (F' : IntermediateField F (AlgebraicClosure F)) (k' : IntermediateField (ZMod 3) F'),
        FiniteDimensional (ZMod 3) k' ∧ FiniteDimensional F F' ∧
          constantCompositum F k' F' = ⊤ ∧
          Module.finrank (ZMod 3) k' = p ^ n ∧
          ∀ [FiniteDimensional (ZMod 3) k'] [FiniteDimensional F F']
            (hcomp : constantCompositum F k' F' = ⊤),
            (Divisor.classNumber (hF.of_constantCompositum_eq_top hcomp)).factorization q ≤ B ∧
            qPrimaryTorsionCard
              ↥(Divisor.degreeClass (hF.of_constantCompositum_eq_top hcomp)).ker q ≤ q ^ B := by
  intro F hF
  have _ : NeZero (2 : ZMod 3) := ⟨by decide⟩
  have _ : WeierstrassCurve.IsElliptic (CurveX3SubX.curve (ZMod 3)).toAffine :=
    inferInstanceAs (WeierstrassCurve.IsElliptic (CurveX3SubX.curve (ZMod 3)))
  exact exists_constantExtension_bounds_of_functionField hF
    (CurveX3SubX.curve (ZMod 3)).toAffine.isIntegrallyClosedIn_functionField hp hq hpq

end ConcreteWitnesses

end FunctionField
