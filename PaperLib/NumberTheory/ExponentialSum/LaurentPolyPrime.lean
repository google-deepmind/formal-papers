module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.ZMod.Units

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ArtinSchreierWeil
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc

/-!
# Multivariate Laurent Polynomial Exponential Sums, Bombieri--Weil Prime Bounds, and CRT

This module develops multivariate integer Laurent polynomials on Mathlib's canonical additive
monoid algebra `AddMonoidAlgebra ℤ (Fin m → ℤ)`, their evaluations on tuples of ring units,
pole-order / width invariants, the monomial leading-coefficient condition (Condition `(H)`),
exponential sums $K(f, q)$ and twisted sums $K(a f, q)$ over $(\mathbb{Z}/q\mathbb{Z})^{\times m}$,
the unconditional Bombieri--Weil prime bound via `RatFunc (ZMod p)` and
`TauCeti.norm_sum_stdAddChar_placeTraceEval_le`, and twisted Chinese Remainder Theorem
multiplicativity with its homogeneous degree-$\pm 1$ untwisted corollary and quadratic
counterexample.

## Main declarations

* `AddMonoidAlgebra.evalUnits`: canonical evaluation of `f : AddMonoidAlgebra ℤ (Fin m → ℤ)` at a
  unit tuple `x : Fin m → Rˣ`, with `@[simp]` algebra/functoriality lemmas (`evalUnits_zero`,
  `evalUnits_one`, `evalUnits_single`, `evalUnits_add`, `evalUnits_mul`, `evalUnits_neg`,
  `evalUnits_smul`, `evalUnits_map`).
* `AddMonoidAlgebra.posPoleOrder`, `AddMonoidAlgebra.negPoleOrder`,
  `AddMonoidAlgebra.laurentWidth`, `AddMonoidAlgebra.laurentMaxDegree`,
  `AddMonoidAlgebra.SatisfiesConditionH`: coordinatewise pole orders, Laurent width, total
  degree-width bound, and Condition `(H)` (existence of a coordinate whose top-degree coefficient is
  a nonzero monomial in the remaining variables), together with positive and negative witnesses.
* `ExponentialSum.laurentExpSum`, `ExponentialSum.laurentTwistedExpSum`,
  `ExponentialSum.norm_laurentTwistedExpSum_le_card_units`: exponential sums over
  $(\mathbb{Z}/q\mathbb{Z})^{\times m}$, relation to `ZMod.stdAddChar`, and the trivial
  unit-cardinality bound.
* `ExponentialSum.norm_laurentExpSum_oneVar_prime_le`,
  `ExponentialSum.exists_pos_norm_laurentTwistedExpSum_prime_le`,
  `ExponentialSum.exists_pos_norm_laurentExpSum_prime_le`: unconditional univariate and
  multivariate Bombieri--Weil prime bounds proved directly from
  `TauCeti.norm_sum_stdAddChar_placeTraceEval_le` on `RatFunc (ZMod p)`.
* `ExponentialSum.laurentTwistedExpSum_mul_of_coprime`,
  `ExponentialSum.laurentTwistedExpSum_mul_of_homogeneous_deg_one`,
  `ExponentialSum.laurentTwistedExpSum_mul_of_homogeneous_deg_neg_one`,
  `ExponentialSum.laurentExpSum_sq_six_ne_mul`: general twisted CRT multiplicativity, untwisted
  multiplicativity for homogeneous Laurent polynomials of degree $\pm 1$, and the $X^2$
  counterexample $K(X^2, 6) \neq K(X^2, 2) K(X^2, 3)$.
-/

@[expose] public section

open Finset

/-! ### 1. Multivariate integer Laurent polynomials, evaluation, invariants, and Condition (H) -/

namespace AddMonoidAlgebra

section EvalUnits

variable {R S : Type*} [CommRing R] [CommRing S] {m : ℕ}

/-- Evaluates a multivariate integer Laurent polynomial `f : AddMonoidAlgebra ℤ (Fin m → ℤ)` at a
tuple of ring units `x : Fin m → Rˣ` via $f(x) = \sum_{e} c_e \prod_{i} x_i^{e_i}$. -/
noncomputable def evalUnits (f : AddMonoidAlgebra ℤ (Fin m → ℤ)) (x : Fin m → Rˣ) : R :=
  f.coeff.sum fun e c ↦ (c : R) * ∏ i : Fin m, ((x i ^ e i : Rˣ) : R)

/-- Definitional expansion of `AddMonoidAlgebra.evalUnits`. -/
theorem evalUnits_def (f : AddMonoidAlgebra ℤ (Fin m → ℤ)) (x : Fin m → Rˣ) :
    f.evalUnits x = f.coeff.sum fun e c ↦ (c : R) * ∏ i : Fin m, ((x i ^ e i : Rˣ) : R) :=
  rfl

@[simp, grind =]
theorem evalUnits_zero (x : Fin m → Rˣ) :
    (0 : AddMonoidAlgebra ℤ (Fin m → ℤ)).evalUnits x = 0 := by
  simp [evalUnits_def]

@[simp, grind =]
theorem evalUnits_single (e : Fin m → ℤ) (c : ℤ) (x : Fin m → Rˣ) :
    (single e c).evalUnits x = (c : R) * ∏ i : Fin m, ((x i ^ e i : Rˣ) : R) := by
  rw [evalUnits_def, coeff_single, Finsupp.sum_single_index (by simp)]

@[simp, grind =]
theorem evalUnits_one (x : Fin m → Rˣ) :
    (1 : AddMonoidAlgebra ℤ (Fin m → ℤ)).evalUnits x = 1 := by
  rw [one_def, evalUnits_single]; simp

@[simp, grind =]
theorem evalUnits_add (f g : AddMonoidAlgebra ℤ (Fin m → ℤ)) (x : Fin m → Rˣ) :
    (f + g).evalUnits x = f.evalUnits x + g.evalUnits x := by
  rw [evalUnits_def, evalUnits_def, evalUnits_def, coeff_add]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [Int.cast_add, add_mul])

@[simp, grind =]
theorem evalUnits_neg (f : AddMonoidAlgebra ℤ (Fin m → ℤ)) (x : Fin m → Rˣ) :
    (-f).evalUnits x = -f.evalUnits x := by
  have h := evalUnits_add f (-f) x
  rw [add_neg_cancel, evalUnits_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

@[simp, grind =]
theorem evalUnits_sub (f g : AddMonoidAlgebra ℤ (Fin m → ℤ)) (x : Fin m → Rˣ) :
    (f - g).evalUnits x = f.evalUnits x - g.evalUnits x := by
  rw [sub_eq_add_neg, evalUnits_add, evalUnits_neg, ← sub_eq_add_neg]

theorem evalUnits_smul (a : ℤ) (f : AddMonoidAlgebra ℤ (Fin m → ℤ)) (x : Fin m → Rˣ) :
    (a • f).evalUnits x = (a : R) * f.evalUnits x := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => rw [smul_add, evalUnits_add, evalUnits_add, h₁, h₂, mul_add]
  | single e c => rw [smul_single, evalUnits_single, evalUnits_single, smul_eq_mul, Int.cast_mul,
      mul_assoc]

@[simp, grind =]
theorem evalUnits_mul (f g : AddMonoidAlgebra ℤ (Fin m → ℤ)) (x : Fin m → Rˣ) :
    (f * g).evalUnits x = f.evalUnits x * g.evalUnits x := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp [add_mul, h₁, h₂]
  | single e₁ c₁ =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => simp [mul_add, h₁, h₂]
    | single e₂ c₂ =>
      simp only [single_mul_single, evalUnits_single, Int.cast_mul, Pi.add_apply, zpow_add,
        Units.val_mul, Finset.prod_mul_distrib]
      ring

/-- Evaluating a Laurent polynomial commutes with any ring homomorphism `φ : R →+* S`. -/
@[simp, grind =]
theorem evalUnits_map (φ : R →+* S) (f : AddMonoidAlgebra ℤ (Fin m → ℤ)) (x : Fin m → Rˣ) :
    φ (f.evalUnits x) = f.evalUnits (fun i ↦ Units.map φ.toMonoidHom (x i)) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp [h₁, h₂]
  | single e c =>
    simp only [evalUnits_single, map_mul, map_intCast, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change ((Units.map φ.toMonoidHom (x i ^ e i) : Sˣ) : S) = _
    rw [map_zpow]

/-- Scaling every unit coordinate by `u : Rˣ` multiplies a homogeneous Laurent polynomial of degree
`d : ℤ` by `u ^ d`. -/
theorem evalUnits_mul_const {d : ℤ} {f : AddMonoidAlgebra ℤ (Fin m → ℤ)}
    (hdeg : ∀ e ∈ f.coeff.support, ∑ i : Fin m, e i = d) (u : Rˣ) (x : Fin m → Rˣ) :
    f.evalUnits (fun i ↦ u * x i) = ((u ^ d : Rˣ) : R) * f.evalUnits x := by
  rw [evalUnits_def, evalUnits_def, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hprod : (∏ i : Fin m, (((u * x i) ^ e i : Rˣ) : R)) =
      ((u ^ d : Rˣ) : R) * ∏ i : Fin m, ((x i ^ e i : Rˣ) : R) := by
    have hmul : ∀ i : Fin m, (((u * x i) ^ e i : Rˣ) : R) =
        ((u ^ e i : Rˣ) : R) * ((x i ^ e i : Rˣ) : R) := fun i ↦ by rw [mul_zpow, Units.val_mul]
    simp_rw [hmul, Finset.prod_mul_distrib]
    congr 1
    have hcoe : (∏ i : Fin m, ((u ^ e i : Rˣ) : R)) = (((∏ i : Fin m, u ^ e i) : Rˣ) : R) :=
      (map_prod (Units.coeHom R) (fun i ↦ u ^ e i) Finset.univ).symm
    have hpow : (∏ i : Fin m, u ^ e i) = u ^ (∑ i : Fin m, e i) := by
      classical
      induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]
    rw [hcoe, hpow, hdeg e he]
  rw [hprod]; ring

end EvalUnits

section PoleOrdersAndConditionH

variable {m : ℕ}

/-- The positive pole order $\nu_\infty(f, i) = \max(\{0\} \cup \{e_i \mid e \in
\mathrm{supp}(f)\})$ of a multivariate Laurent polynomial `f` in coordinate `i`. -/
noncomputable def posPoleOrder (f : AddMonoidAlgebra ℤ (Fin m → ℤ)) (i : Fin m) : ℕ :=
  f.coeff.support.sup fun e ↦ (e i).toNat

/-- Definitional equality for `AddMonoidAlgebra.posPoleOrder`. -/
theorem posPoleOrder_def (f : AddMonoidAlgebra ℤ (Fin m → ℤ)) (i : Fin m) :
    f.posPoleOrder i = f.coeff.support.sup fun e ↦ (e i).toNat := rfl

/-- The negative pole order $\nu_0(f, i) = \max(\{0\} \cup \{-e_i \mid e \in
\mathrm{supp}(f)\})$ of a multivariate Laurent polynomial `f` in coordinate `i`. -/
noncomputable def negPoleOrder (f : AddMonoidAlgebra ℤ (Fin m → ℤ)) (i : Fin m) : ℕ :=
  f.coeff.support.sup fun e ↦ (-e i).toNat

/-- Definitional equality for `AddMonoidAlgebra.negPoleOrder`. -/
theorem negPoleOrder_def (f : AddMonoidAlgebra ℤ (Fin m → ℤ)) (i : Fin m) :
    f.negPoleOrder i = f.coeff.support.sup fun e ↦ (-e i).toNat := rfl

/-- The Laurent width $\nu_0(f, i) + \nu_\infty(f, i)$ of `f` in coordinate `i`. -/
noncomputable def laurentWidth (f : AddMonoidAlgebra ℤ (Fin m → ℤ)) (i : Fin m) : ℕ :=
  f.negPoleOrder i + f.posPoleOrder i

/-- Definitional equality for `AddMonoidAlgebra.laurentWidth`. -/
theorem laurentWidth_def (f : AddMonoidAlgebra ℤ (Fin m → ℤ)) (i : Fin m) :
    f.laurentWidth i = f.negPoleOrder i + f.posPoleOrder i := rfl

/-- The total Laurent width $\sum_i (\nu_0(f, i) + \nu_\infty(f, i))$ of `f`. -/
noncomputable def laurentMaxDegree (f : AddMonoidAlgebra ℤ (Fin m → ℤ)) : ℕ :=
  ∑ i : Fin m, f.laurentWidth i

/-- Definitional equality for `AddMonoidAlgebra.laurentMaxDegree`. -/
theorem laurentMaxDegree_def (f : AddMonoidAlgebra ℤ (Fin m → ℤ)) :
    f.laurentMaxDegree = ∑ i : Fin m, f.laurentWidth i := rfl

@[simp, grind =]
theorem posPoleOrder_zero (i : Fin m) :
    (0 : AddMonoidAlgebra ℤ (Fin m → ℤ)).posPoleOrder i = 0 := by simp [posPoleOrder_def]

@[simp, grind =]
theorem negPoleOrder_zero (i : Fin m) :
    (0 : AddMonoidAlgebra ℤ (Fin m → ℤ)).negPoleOrder i = 0 := by simp [negPoleOrder_def]

@[simp, grind =]
theorem laurentWidth_zero (i : Fin m) :
    (0 : AddMonoidAlgebra ℤ (Fin m → ℤ)).laurentWidth i = 0 := by simp [laurentWidth_def]

@[simp, grind =]
theorem laurentMaxDegree_zero :
    (0 : AddMonoidAlgebra ℤ (Fin m → ℤ)).laurentMaxDegree = 0 := by simp [laurentMaxDegree_def]

/-- Every exponent in the support of `f` is bounded above by `f.posPoleOrder i`
in coordinate `i`. -/
theorem le_posPoleOrder_of_mem_support {f : AddMonoidAlgebra ℤ (Fin m → ℤ)} {e : Fin m → ℤ}
    (he : e ∈ f.coeff.support) (i : Fin m) : e i ≤ (f.posPoleOrder i : ℤ) := by
  have hle : (e i).toNat ≤ f.posPoleOrder i :=
    Finset.le_sup (f := fun e' : Fin m → ℤ ↦ (e' i).toNat) he
  omega

/-- Every exponent in the support of `f` is bounded below by `-f.negPoleOrder i`
in coordinate `i`. -/
theorem neg_negPoleOrder_le_of_mem_support {f : AddMonoidAlgebra ℤ (Fin m → ℤ)} {e : Fin m → ℤ}
    (he : e ∈ f.coeff.support) (i : Fin m) : -(f.negPoleOrder i : ℤ) ≤ e i := by
  have hle : (-e i).toNat ≤ f.negPoleOrder i :=
    Finset.le_sup (f := fun e' : Fin m → ℤ ↦ (-e' i).toNat) he
  omega

/-- **Condition `(H)`** for a multivariate integer Laurent polynomial
$f \in \mathbb{Z}[x_1^{\pm 1}, \dots, x_m^{\pm 1}]$: there exists a coordinate $i$ and a unique
exponent vector $e_0 \in \mathrm{supp}(f)$ achieving the maximum $x_i$-degree (with
$e_{0,i} \neq 0$), so that the top-degree term of $f$ in $x_i$ is a single nonzero monomial in the
remaining variables. -/
def SatisfiesConditionH (f : AddMonoidAlgebra ℤ (Fin m → ℤ)) : Prop :=
  ∃ (i : Fin m) (e₀ : Fin m → ℤ),
    e₀ ∈ f.coeff.support ∧ e₀ i ≠ 0 ∧
      (∀ e ∈ f.coeff.support, e i ≤ e₀ i) ∧
      (∀ e ∈ f.coeff.support, e i = e₀ i → e = e₀)

/-- Definitional equivalence for `AddMonoidAlgebra.SatisfiesConditionH`. -/
@[simp, grind =]
theorem satisfiesConditionH_iff (f : AddMonoidAlgebra ℤ (Fin m → ℤ)) :
    f.SatisfiesConditionH ↔
      ∃ (i : Fin m) (e₀ : Fin m → ℤ),
        e₀ ∈ f.coeff.support ∧ e₀ i ≠ 0 ∧
          (∀ e ∈ f.coeff.support, e i ≤ e₀ i) ∧
          (∀ e ∈ f.coeff.support, e i = e₀ i → e = e₀) :=
  Iff.rfl

/-- Non-vacuity witness: the univariate monomial $X_0$ satisfies Condition `(H)`. -/
theorem satisfiesConditionH_single_one :
    (single (fun _ : Fin 1 ↦ (1 : ℤ)) (1 : ℤ)).SatisfiesConditionH := by
  refine ⟨0, fun _ ↦ 1, by simp, one_ne_zero, ?_, fun e he _ ↦ by simpa using he⟩
  intro e he
  have h : e = fun _ ↦ 1 := by simpa using he
  simp [h]

/-- Non-tautology witness: the constant Laurent polynomial $1$ fails Condition `(H)`. -/
theorem not_satisfiesConditionH_one :
    ¬ (1 : AddMonoidAlgebra ℤ (Fin 1 → ℤ)).SatisfiesConditionH := by
  rintro ⟨i, e₀, he₀, hne, -, -⟩
  rw [one_def] at he₀
  have h0 : e₀ = 0 := by simpa using he₀
  exact hne (by simp [h0])

/-- Non-tautology witness in two variables: $(1 + x_0)(1 + x_1)$ fails Condition `(H)` in every
coordinate because the top-degree coefficient is a binomial in both variables. -/
theorem not_satisfiesConditionH_prod_one_add :
    ¬ (single ![1, 1] (1 : ℤ) + single ![1, 0] 1 + single ![0, 1] 1 +
        single ![0, 0] 1 : AddMonoidAlgebra ℤ (Fin 2 → ℤ)).SatisfiesConditionH := by
  set f : AddMonoidAlgebra ℤ (Fin 2 → ℤ) :=
    single ![1, 1] 1 + single ![1, 0] 1 + single ![0, 1] 1 + single ![0, 0] 1
  have h11 : (![1, 1] : Fin 2 → ℤ) ∈ f.coeff.support := by rw [Finsupp.mem_support_iff]; simp [f]
  have h10 : (![1, 0] : Fin 2 → ℤ) ∈ f.coeff.support := by rw [Finsupp.mem_support_iff]; simp [f]
  have h01 : (![0, 1] : Fin 2 → ℤ) ∈ f.coeff.support := by rw [Finsupp.mem_support_iff]; simp [f]
  rintro ⟨i, e₀, he₀, -, hmax, huniq⟩
  have hle1 : e₀ i ≤ 1 := by
    have hmem : e₀ ∈ ({![1, 1], ![1, 0], ![0, 1], ![0, 0]} : Finset (Fin 2 → ℤ)) := by
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [Finsupp.mem_support_iff] at he₀
      exact he₀ (by simp [f, Ne.symm hnot.1, Ne.symm hnot.2.1, Ne.symm hnot.2.2.1,
        Ne.symm hnot.2.2.2])
    fin_cases i <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem <;>
      rcases hmem with rfl | rfl | rfl | rfl <;> decide
  fin_cases i
  · have heq : e₀ 0 = 1 := le_antisymm hle1 (hmax ![1, 1] h11)
    have h1 : (![1, 1] : Fin 2 → ℤ) = e₀ := huniq ![1, 1] h11 (by simp [heq])
    have h2 : (![1, 0] : Fin 2 → ℤ) = e₀ := huniq ![1, 0] h10 (by simp [heq])
    simpa using congrFun (h1.trans h2.symm) 1
  · have heq : e₀ 1 = 1 := le_antisymm hle1 (hmax ![1, 1] h11)
    have h1 : (![1, 1] : Fin 2 → ℤ) = e₀ := huniq ![1, 1] h11 (by simp [heq])
    have h2 : (![0, 1] : Fin 2 → ℤ) = e₀ := huniq ![0, 1] h01 (by simp [heq])
    simpa using congrFun (h1.trans h2.symm) 0

end PoleOrdersAndConditionH

end AddMonoidAlgebra

/-! ### 2. Exponential sums over $(\mathbb{Z}/q\mathbb{Z})^{\times m}$ -/

namespace ExponentialSum

section Defs

variable {m : ℕ}

/-- The twisted exponential sum
$$K(a f, q) = \sum_{x \in (\mathbb{Z}/q\mathbb{Z})^{\times m}} e_q\bigl(a f(x)\bigr)$$
associated to a multivariate integer Laurent polynomial `f`, integer twist `a`, and modulus
`q` (using `ZMod.stdAddChar`, so $e_q(y) = \exp(2\pi i y / q)$). -/
noncomputable def laurentTwistedExpSum (f : AddMonoidAlgebra ℤ (Fin m → ℤ)) (a : ℤ) (q : ℕ)
    [NeZero q] : ℂ :=
  ∑ x : Fin m → (ZMod q)ˣ, (ZMod.stdAddChar ((a : ZMod q) * f.evalUnits x) : ℂ)

/-- Definitional equality for `ExponentialSum.laurentTwistedExpSum`. -/
theorem laurentTwistedExpSum_def (f : AddMonoidAlgebra ℤ (Fin m → ℤ)) (a : ℤ) (q : ℕ)
    [NeZero q] :
    laurentTwistedExpSum f a q =
      ∑ x : Fin m → (ZMod q)ˣ, (ZMod.stdAddChar ((a : ZMod q) * f.evalUnits x) : ℂ) := rfl

/-- The untwisted exponential sum
$$K(f, q) = \sum_{x \in (\mathbb{Z}/q\mathbb{Z})^{\times m}} e_q\bigl(f(x)\bigr).$$ -/
noncomputable def laurentExpSum (f : AddMonoidAlgebra ℤ (Fin m → ℤ)) (q : ℕ) [NeZero q] : ℂ :=
  laurentTwistedExpSum f 1 q

/-- Definitional equality for `ExponentialSum.laurentExpSum`. -/
theorem laurentExpSum_def (f : AddMonoidAlgebra ℤ (Fin m → ℤ)) (q : ℕ) [NeZero q] :
    laurentExpSum f q = laurentTwistedExpSum f 1 q := rfl

@[simp, grind =]
theorem laurentTwistedExpSum_one (f : AddMonoidAlgebra ℤ (Fin m → ℤ)) (q : ℕ) [NeZero q] :
    laurentTwistedExpSum f 1 q = laurentExpSum f q := rfl

/-- Explicit exponential-formula form of `ExponentialSum.laurentExpSum`. -/
theorem laurentExpSum_eq_sum_exp (f : AddMonoidAlgebra ℤ (Fin m → ℤ)) (q : ℕ) [NeZero q] :
    laurentExpSum f q =
      ∑ x : Fin m → (ZMod q)ˣ,
        Complex.exp (2 * Real.pi * Complex.I * ((f.evalUnits x).val : ℂ) / (q : ℂ)) := by
  rw [laurentExpSum_def, laurentTwistedExpSum_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Int.cast_one, one_mul, ZMod.stdAddChar_apply, ZMod.toCircle_apply]

/-- Explicit `ZMod.stdAddChar` form of `ExponentialSum.laurentExpSum`. -/
theorem laurentExpSum_eq_sum_stdAddChar (f : AddMonoidAlgebra ℤ (Fin m → ℤ)) (q : ℕ) [NeZero q] :
    laurentExpSum f q =
      ∑ x : Fin m → (ZMod q)ˣ, (ZMod.stdAddChar (f.evalUnits x) : ℂ) := by
  rw [laurentExpSum_def, laurentTwistedExpSum_def]; simp

/-- Scaling `f` by `a : ℤ` converts `laurentExpSum (a • f) q` into `laurentTwistedExpSum f a q`. -/
theorem laurentExpSum_smul (a : ℤ) (f : AddMonoidAlgebra ℤ (Fin m → ℤ)) (q : ℕ) [NeZero q] :
    laurentExpSum (a • f) q = laurentTwistedExpSum f a q := by
  rw [laurentExpSum_eq_sum_stdAddChar, laurentTwistedExpSum_def]
  simp only [AddMonoidAlgebra.evalUnits_smul]

/-- Trivial triangle-inequality bound: `‖K(a f, q)‖ ≤ |((ZMod q)ˣ)|^m`. -/
theorem norm_laurentTwistedExpSum_le_card_units (f : AddMonoidAlgebra ℤ (Fin m → ℤ)) (a : ℤ)
    (q : ℕ) [NeZero q] :
    ‖laurentTwistedExpSum f a q‖ ≤ (Fintype.card (ZMod q)ˣ : ℝ) ^ m := by
  rw [laurentTwistedExpSum_def]
  calc
    ‖∑ x : Fin m → (ZMod q)ˣ, (ZMod.stdAddChar ((a : ZMod q) * f.evalUnits x) : ℂ)‖
      ≤ ∑ x : Fin m → (ZMod q)ˣ, ‖(ZMod.stdAddChar ((a : ZMod q) * f.evalUnits x) : ℂ)‖ :=
        norm_sum_le _ _
    _ = ∑ _x : Fin m → (ZMod q)ˣ, (1 : ℝ) := Finset.sum_congr rfl fun _ _ ↦ Circle.norm_coe _
    _ = (Fintype.card (ZMod q)ˣ : ℝ) ^ m := by
        simp [Fintype.card_fin]

/-- Trivial bound in terms of $q^m$: `‖K(a f, q)‖ ≤ q ^ m`. -/
theorem norm_laurentTwistedExpSum_le_pow (f : AddMonoidAlgebra ℤ (Fin m → ℤ)) (a : ℤ)
    (q : ℕ) [NeZero q] :
    ‖laurentTwistedExpSum f a q‖ ≤ (q : ℝ) ^ m := by
  refine (norm_laurentTwistedExpSum_le_card_units f a q).trans ?_
  gcongr
  have hle : Fintype.card (ZMod q)ˣ ≤ Fintype.card (ZMod q) :=
    Fintype.card_le_of_injective Units.val Units.val_injective
  rw [ZMod.card] at hle
  exact_mod_cast hle

end Defs

/-! ### 3. Unconditional Bombieri--Weil prime bound via `RatFunc (ZMod p)` -/

section BombieriWeilPrime

/-- Embeds a univariate Laurent polynomial over a field `k` into `RatFunc k` by sending
`single e c ↦ C c * X ^ e`. -/
private noncomputable def laurentToRatFunc {k : Type*} [Field k]
    (g : AddMonoidAlgebra k ℤ) : RatFunc k :=
  g.coeff.sum fun e c ↦ algebraMap k (RatFunc k) c * (RatFunc.X : RatFunc k) ^ e

/-- For `u ∈ kˣ`, the place `X - u` is distinct from the place `X = 0`. -/
private lemma adicOfIrreducible_X_sub_C_ne_X {k : Type*} [Field k] (u : kˣ) :
    TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C (u : k)) ≠
      TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X (R := k)) := by
  intro heq
  have hassoc : Associated (Polynomial.X - Polynomial.C (u : k)) (Polynomial.X : Polynomial k) :=
    (TauCeti.Place.adicOfIrreducible_eq_adicOfIrreducible_iff _ _).mp heq
  have hpoly : Polynomial.X - Polynomial.C (u : k) = (Polynomial.X : Polynomial k) :=
    Polynomial.eq_of_monic_of_associated (Polynomial.monic_X_sub_C (u : k)) Polynomial.monic_X
      hassoc
  have heval := congrArg (Polynomial.eval 0) hpoly
  simp at heval

/-- The order of `c * X ^ e` at the place at infinity is `-e` when `c ≠ 0`. -/
private lemma ord_infty_term {k : Type*} [Field k] {c : k} (hc : c ≠ 0) (e : ℤ) :
    (TauCeti.Place.infty k).ord (algebraMap k (RatFunc k) c * (RatFunc.X : RatFunc k) ^ e) =
      -e := by
  rw [(TauCeti.Place.infty k).ord_mul ((map_ne_zero _).mpr hc) (zpow_ne_zero e RatFunc.X_ne_zero),
    TauCeti.Place.ord_algebraMap, zero_add, TauCeti.Place.ord_zpow, TauCeti.Place.ord_infty,
    RatFunc.intDegree_X]
  ring

/-- The order of `c * X ^ e` at the place `X = 0` is `e` when `c ≠ 0`. -/
private lemma ord_zero_term {k : Type*} [Field k] {c : k} (hc : c ≠ 0) (e : ℤ) :
    (TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X (R := k))).ord
        (algebraMap k (RatFunc k) c * (RatFunc.X : RatFunc k) ^ e) = e := by
  rw [(TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X (R := k))).ord_mul
      ((map_ne_zero _).mpr hc) (zpow_ne_zero e RatFunc.X_ne_zero),
    TauCeti.Place.ord_algebraMap, zero_add, TauCeti.Place.ord_zpow,
    TauCeti.Place.ord_adicOfIrreducible_X_self, mul_one]

/-- Every univariate Laurent polynomial over `k` is regular away from `0` and `∞`. -/
private lemma laurentToRatFunc_mem_integers_of_ne {k : Type*} [Field k]
    (g : AddMonoidAlgebra k ℤ) {P : TauCeti.Place k (RatFunc k)}
    (hP0 : P ≠ TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X (R := k)))
    (hPinf : P ≠ TauCeti.Place.infty k) :
    laurentToRatFunc g ∈ P.integers := by
  rw [laurentToRatFunc, Finsupp.sum]
  refine P.integers.sum_mem fun e _ ↦ mul_mem (P.algebraMap_mem_integers _) ?_
  change (RatFunc.X : RatFunc k) ^ e ∈ P.integers
  rw [P.mem_integers_iff_ord_nonneg, P.ord_zpow, TauCeti.Place.ord_X_eq_zero_of_ne hP0 hPinf,
    mul_zero]

/-- At any nonzero rational place `X = u` (`u ∈ kˣ`), the residue of `laurentToRatFunc g` is the
Laurent evaluation `∑ e, g_e * u ^ e`. -/
private lemma residue_laurentToRatFunc_adicOfIrreducible {k : Type*} [Field k]
    (g : AddMonoidAlgebra k ℤ) (u : kˣ) :
    have hmem : laurentToRatFunc g ∈
        (TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C (u : k))).integers :=
      laurentToRatFunc_mem_integers_of_ne g (adicOfIrreducible_X_sub_C_ne_X u)
        (TauCeti.Place.adicOfIrreducible_ne_infty _)
    IsLocalRing.residue
        (TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C (u : k))).integers
        ⟨laurentToRatFunc g, hmem⟩ =
      algebraMap k
        (TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C (u : k))).ResidueField
        (g.coeff.sum fun e c ↦ c * ((u ^ e : kˣ) : k)) := by
  intro hmem
  set P := TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C (u : k))
  have hX_mem : (RatFunc.X : RatFunc k) ∈ P.integers :=
    TauCeti.Place.X_mem_integers_adicOfIrreducible _
  have hX_ord : P.ord (RatFunc.X : RatFunc k) = 0 :=
    TauCeti.Place.ord_X_eq_zero_of_ne (adicOfIrreducible_X_sub_C_ne_X u)
      (TauCeti.Place.adicOfIrreducible_ne_infty _)
  have hX_inv_mem : (RatFunc.X : RatFunc k)⁻¹ ∈ P.integers := by
    rw [P.mem_integers_iff_ord_nonneg, P.ord_inv, hX_ord, neg_zero]
  let xUnit : P.integersˣ :=
    ⟨⟨RatFunc.X, hX_mem⟩, ⟨(RatFunc.X : RatFunc k)⁻¹, hX_inv_mem⟩,
      Subtype.ext (mul_inv_cancel₀ RatFunc.X_ne_zero),
      Subtype.ext (inv_mul_cancel₀ RatFunc.X_ne_zero)⟩
  have hxUnit_zpow : ∀ e : ℤ, ((xUnit ^ e : P.integersˣ) : RatFunc k) =
      (RatFunc.X : RatFunc k) ^ e := fun e ↦ by
    let ι : P.integersˣ →* (RatFunc k)ˣ := Units.map P.integers.subtype.toMonoidHom
    have hι : ι xUnit = Units.mk0 RatFunc.X RatFunc.X_ne_zero := Units.ext rfl
    have hz : ((ι (xUnit ^ e) : (RatFunc k)ˣ) : RatFunc k) =
        (((Units.mk0 RatFunc.X RatFunc.X_ne_zero) ^ e : (RatFunc k)ˣ) : RatFunc k) := by
      rw [map_zpow, hι]
    rw [Units.val_zpow_eq_zpow_val] at hz
    exact hz
  have hres_zpow : ∀ e : ℤ,
      IsLocalRing.residue P.integers ((xUnit ^ e : P.integersˣ) : P.integers) =
        algebraMap k P.ResidueField ((u ^ e : kˣ) : k) := fun e ↦ by
    let φ : P.integersˣ →* P.ResidueFieldˣ :=
      Units.map (IsLocalRing.residue P.integers).toMonoidHom
    let ψ : kˣ →* P.ResidueFieldˣ :=
      Units.map (algebraMap k P.ResidueField).toMonoidHom
    have hφψ : φ xUnit = ψ u :=
      Units.ext (TauCeti.Place.residue_X_adicOfIrreducible_X_sub_C (u : k))
    have hz : (φ (xUnit ^ e) : P.ResidueField) = (ψ (u ^ e) : P.ResidueField) := by
      rw [map_zpow, map_zpow, hφψ]
    exact hz
  have hsub : (⟨laurentToRatFunc g, hmem⟩ : P.integers) =
      ∑ e ∈ g.coeff.support,
        algebraMap k P.integers (g.coeff e) * ((xUnit ^ e : P.integersˣ) : P.integers) := by
    apply Subtype.ext
    change laurentToRatFunc g = P.integers.subtype _
    rw [laurentToRatFunc, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [map_mul]
    exact congrArg₂ (· * ·) rfl (hxUnit_zpow e).symm
  change IsLocalRing.residue P.integers ⟨laurentToRatFunc g, hmem⟩ =
    algebraMap k P.ResidueField (g.coeff.sum fun e c ↦ c * ((u ^ e : kˣ) : k))
  rw [hsub, map_sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [map_mul, map_mul, hres_zpow e,
    IsScalarTower.algebraMap_apply k P.integers P.ResidueField (g.coeff e),
    IsLocalRing.ResidueField.algebraMap_eq]

/-- Exact order at `∞` of `laurentToRatFunc g` when `d` is the maximum exponent in
`g.coeff.support`. -/
private lemma ord_infty_laurentToRatFunc {k : Type*} [Field k] (g : AddMonoidAlgebra k ℤ)
    {d : ℤ} (hd : d ∈ g.coeff.support) (hmax : ∀ e ∈ g.coeff.support, e ≤ d) :
    (TauCeti.Place.infty k).ord (laurentToRatFunc g) = -d := by
  rw [laurentToRatFunc, Finsupp.sum]
  have hord := (TauCeti.Place.infty k).ord_sum_eq_of_forall_lt
    (f := fun e ↦ algebraMap k (RatFunc k) (g.coeff e) * (RatFunc.X : RatFunc k) ^ e) hd
    (mul_ne_zero ((map_ne_zero _).mpr (Finsupp.mem_support_iff.mp hd))
      (zpow_ne_zero d RatFunc.X_ne_zero))
    (fun e he hne ↦ by
      rw [ord_infty_term (Finsupp.mem_support_iff.mp hd) d,
        ord_infty_term (Finsupp.mem_support_iff.mp he) e]
      have hle := hmax e he; omega)
  rwa [ord_infty_term (Finsupp.mem_support_iff.mp hd) d] at hord

/-- Exact order at `X = 0` of `laurentToRatFunc g` when `d` is the minimum exponent in
`g.coeff.support`. -/
private lemma ord_zero_laurentToRatFunc {k : Type*} [Field k] (g : AddMonoidAlgebra k ℤ)
    {d : ℤ} (hd : d ∈ g.coeff.support) (hmin : ∀ e ∈ g.coeff.support, d ≤ e) :
    (TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X (R := k))).ord
      (laurentToRatFunc g) = d := by
  rw [laurentToRatFunc, Finsupp.sum]
  let P₀ := TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X (R := k))
  have hord := P₀.ord_sum_eq_of_forall_lt
    (f := fun e ↦ algebraMap k (RatFunc k) (g.coeff e) * (RatFunc.X : RatFunc k) ^ e) hd
    (mul_ne_zero ((map_ne_zero _).mpr (Finsupp.mem_support_iff.mp hd))
      (zpow_ne_zero d RatFunc.X_ne_zero))
    (fun e he hne ↦ by
      rw [ord_zero_term (Finsupp.mem_support_iff.mp hd) d,
        ord_zero_term (Finsupp.mem_support_iff.mp he) e]
      have hle := hmin e he; omega)
  rwa [ord_zero_term (Finsupp.mem_support_iff.mp hd) d] at hord

/-- **Unconditional Bombieri--Weil prime bound for univariate Laurent polynomials over
$\mathbb{F}_p$**: for a prime $p$ and $g \in \mathbb{F}_p[T, T^{-1}]$ with pole orders
$\nu_0, \nu_\infty \ge 0$ (not both zero) such that $p \nmid \nu_0$ (when $\nu_0 > 0$) and
$p \nmid \nu_\infty$ (when $\nu_\infty > 0$),
$$
  \left\| \sum_{u \in \mathbb{F}_p^\times} e_p\bigl(g(u)\bigr) \right\|
    \le (\nu_0 + \nu_\infty) \sqrt{p}.
$$ -/
theorem norm_laurentExpSum_oneVar_prime_le {p : ℕ} [Fact p.Prime] (g : AddMonoidAlgebra (ZMod p) ℤ)
    (ν₀ νinf : ℕ) (hne : 0 < ν₀ ∨ 0 < νinf)
    (hmin : ∀ e ∈ g.coeff.support, -(ν₀ : ℤ) ≤ e)
    (hmax : ∀ e ∈ g.coeff.support, e ≤ (νinf : ℤ))
    (h0_mem : 0 < ν₀ → (-(ν₀ : ℤ)) ∈ g.coeff.support)
    (hinf_mem : 0 < νinf → (νinf : ℤ) ∈ g.coeff.support)
    (h0_ndvd : 0 < ν₀ → ¬ p ∣ ν₀)
    (hinf_ndvd : 0 < νinf → ¬ p ∣ νinf) :
    ‖∑ u : (ZMod p)ˣ,
        (ZMod.stdAddChar (g.coeff.sum fun e c ↦ c * ((u ^ e : (ZMod p)ˣ) : ZMod p)) : ℂ)‖ ≤
      ((ν₀ + νinf : ℕ) : ℝ) * Real.sqrt p := by
  classical
  let P₀ : TauCeti.Place (ZMod p) (RatFunc (ZMod p)) :=
    TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X (R := ZMod p))
  let Pinf : TauCeti.Place (ZMod p) (RatFunc (ZMod p)) := TauCeti.Place.infty (ZMod p)
  have hP0_ne_inf : P₀ ≠ Pinf := TauCeti.Place.adicOfIrreducible_ne_infty _
  have hP0_deg : P₀.degree = 1 := by simp [P₀]
  have hPinf_deg : Pinf.degree = 1 := TauCeti.Place.degree_infty (ZMod p)
  set x : RatFunc (ZMod p) := laurentToRatFunc g
  let S : Finset (TauCeti.Place (ZMod p) (RatFunc (ZMod p))) :=
    (if 0 < ν₀ then {P₀} else ∅) ∪ (if 0 < νinf then {Pinf} else ∅)
  let m : TauCeti.Place (ZMod p) (RatFunc (ZMod p)) → ℕ :=
    fun P ↦ if P = P₀ then ν₀ else if P = Pinf then νinf else 0
  have hS_ne : S.Nonempty := by
    rcases hne with h0 | hinf
    · exact ⟨P₀, Finset.mem_union_left _ (by simp [h0])⟩
    · exact ⟨Pinf, Finset.mem_union_right _ (by simp [hinf])⟩
  have hmem_S : ∀ P, P ∈ S ↔ (0 < ν₀ ∧ P = P₀) ∨ (0 < νinf ∧ P = Pinf) := fun P ↦ by
    simp only [S, Finset.mem_union]; split_ifs <;> simp_all
  have hord : ∀ P ∈ S, P.ord x = -(m P : ℤ) := fun P hP ↦ by
    rcases (hmem_S P).mp hP with ⟨h0, rfl⟩ | ⟨hinf, rfl⟩
    · simp only [m, ↓reduceIte]; exact ord_zero_laurentToRatFunc g (h0_mem h0) hmin
    · simp only [m, hP0_ne_inf.symm, ↓reduceIte]
      exact ord_infty_laurentToRatFunc g (hinf_mem hinf) hmax
  have hprime : ∀ P ∈ S, ¬ p ∣ m P := fun P hP ↦ by
    rcases (hmem_S P).mp hP with ⟨h0, rfl⟩ | ⟨hinf, rfl⟩
    · simp only [m, ↓reduceIte]; exact h0_ndvd h0
    · simp only [m, hP0_ne_inf.symm, ↓reduceIte]; exact hinf_ndvd hinf
  have hreg : ∀ P : TauCeti.Place (ZMod p) (RatFunc (ZMod p)), P ∉ S → x ∈ P.integers := by
    intro P hPS
    by_cases h1 : P = P₀
    · subst h1
      have hν0 : ν₀ = 0 := by
        by_contra hpos
        exact hPS ((hmem_S P₀).mpr (Or.inl ⟨Nat.pos_of_ne_zero hpos, rfl⟩))
      dsimp only [x]; rw [laurentToRatFunc, Finsupp.sum]
      refine P₀.integers.sum_mem fun e he ↦ mul_mem (P₀.algebraMap_mem_integers _) ?_
      change (RatFunc.X : RatFunc (ZMod p)) ^ e ∈ P₀.integers
      rw [P₀.mem_integers_iff_ord_nonneg, P₀.ord_zpow, TauCeti.Place.ord_adicOfIrreducible_X_self,
        mul_one]
      have hge := hmin e he; rw [hν0, Nat.cast_zero, neg_zero] at hge; exact hge
    · by_cases h2 : P = Pinf
      · subst h2
        have hνi : νinf = 0 := by
          by_contra hpos
          exact hPS ((hmem_S Pinf).mpr (Or.inr ⟨Nat.pos_of_ne_zero hpos, rfl⟩))
        dsimp only [x]; rw [laurentToRatFunc, Finsupp.sum]
        refine Pinf.integers.sum_mem fun e he ↦ mul_mem (Pinf.algebraMap_mem_integers _) ?_
        change (RatFunc.X : RatFunc (ZMod p)) ^ e ∈ Pinf.integers
        rw [Pinf.mem_integers_iff_ord_nonneg, Pinf.ord_zpow, TauCeti.Place.ord_infty,
          RatFunc.intDegree_X]
        have hle := hmax e he; rw [hνi, Nat.cast_zero] at hle; omega
      · exact laurentToRatFunc_mem_integers_of_ne g h1 h2
  have hK : TauCeti.IsFunctionField (ZMod p) (RatFunc (ZMod p)) :=
    TauCeti.IsFunctionField.ratFunc (ZMod p)
  have hbw := TauCeti.norm_sum_stdAddChar_placeTraceEval_le hK TauCeti.isIntegrallyClosedIn_ratFunc
    S m hS_ne hord hprime hreg
  rw [TauCeti.genus_ratFunc, Nat.cast_zero] at hbw
  let U_all : Finset (TauCeti.Place (ZMod p) (RatFunc (ZMod p))) :=
    (TauCeti.finite_setOf_degree_eq_one hK).toFinset.filter (· ∉ S)
  let U_units : Finset (TauCeti.Place (ZMod p) (RatFunc (ZMod p))) :=
    Finset.univ.image fun u : (ZMod p)ˣ ↦
      TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C (u : ZMod p))
  have hU_units_sub : U_units ⊆ U_all := by
    intro P hP
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hP
    rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨by simp, fun hmem ↦ ?_⟩
    rcases (hmem_S _).mp hmem with ⟨-, hEq⟩ | ⟨-, hEq⟩
    · exact adicOfIrreducible_X_sub_C_ne_X u hEq
    · exact TauCeti.Place.adicOfIrreducible_ne_infty _ hEq
  have hsum_units : ∑ P ∈ U_units, (ZMod.stdAddChar (TauCeti.placeTraceEval P x) : ℂ) =
      ∑ u : (ZMod p)ˣ,
        (ZMod.stdAddChar (g.coeff.sum fun e c ↦ c * ((u ^ e : (ZMod p)ˣ) : ZMod p)) : ℂ) := by
    rw [Finset.sum_image (fun u₁ _ u₂ _ hEq ↦
      Units.ext (TauCeti.Place.adicOfIrreducible_X_sub_C_injective hEq))]
    refine Finset.sum_congr rfl fun u _ ↦ congrArg (fun z ↦ (ZMod.stdAddChar z : ℂ)) ?_
    have hmem : x ∈ (TauCeti.Place.adicOfIrreducible
        (Polynomial.irreducible_X_sub_C (u : ZMod p))).integers :=
      hreg _ (Finset.mem_filter.mp (hU_units_sub (Finset.mem_image_of_mem _ (Finset.mem_univ u)))).2
    exact TauCeti.placeTraceEval_eq_of_degree_eq_one (by simp) hmem _
      (residue_laurentToRatFunc_adicOfIrreducible g u)
  have hdiff_sub : U_all \ U_units ⊆ {P₀, Pinf} := by
    intro P hP
    rw [Finset.mem_sdiff] at hP
    have hdeg1 : P.degree = 1 := by
      have := (Finset.mem_filter.mp hP.1).1
      rwa [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at this
    rcases TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C hdeg1 with rfl | ⟨a, rfl⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · by_cases ha : a = 0
      · subst ha; refine Finset.mem_insert.mpr (Or.inl ?_); simp [P₀, Polynomial.C_0, sub_zero]
      · exact (hP.2 (Finset.mem_image.mpr ⟨Units.mk0 a ha, Finset.mem_univ _, rfl⟩)).elim
  have htri : ‖∑ P ∈ U_units, (ZMod.stdAddChar (TauCeti.placeTraceEval P x) : ℂ)‖ ≤
      ‖∑ P ∈ U_all, (ZMod.stdAddChar (TauCeti.placeTraceEval P x) : ℂ)‖ +
        ((U_all \ U_units).card : ℝ) := by
    have hsub_eq : ∑ P ∈ U_units, (ZMod.stdAddChar (TauCeti.placeTraceEval P x) : ℂ) =
        (∑ P ∈ U_all, (ZMod.stdAddChar (TauCeti.placeTraceEval P x) : ℂ)) -
          ∑ P ∈ U_all \ U_units, (ZMod.stdAddChar (TauCeti.placeTraceEval P x) : ℂ) := by
      rw [← Finset.sum_sdiff hU_units_sub, add_sub_cancel_left]
    rw [hsub_eq]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    calc
      ‖∑ P ∈ U_all \ U_units, (ZMod.stdAddChar (TauCeti.placeTraceEval P x) : ℂ)‖
        ≤ ∑ P ∈ U_all \ U_units, ‖(ZMod.stdAddChar (TauCeti.placeTraceEval P x) : ℂ)‖ :=
          norm_sum_le _ _
      _ = ((U_all \ U_units).card : ℝ) := by simp
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt p := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
    simpa using Real.sqrt_le_sqrt hp1
  rw [← hsum_units]
  by_cases h0 : 0 < ν₀
  · by_cases hinf : 0 < νinf
    · have hS_eq : S = {P₀, Pinf} := by
        ext P; simp only [hmem_S, h0, hinf, true_and, Finset.mem_insert, Finset.mem_singleton]
      have hdiff_emp : U_all \ U_units = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun P hP ↦
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hP).1).2 (hS_eq ▸ hdiff_sub hP)
      have hcond : (2 * (0 : ℤ) - 2 + ∑ P ∈ S, ((m P : ℤ) + 1) * (P.degree : ℤ)) =
          ((ν₀ + νinf : ℕ) : ℤ) := by
        rw [hS_eq, Finset.sum_pair hP0_ne_inf]
        simp only [m, ↓reduceIte, hP0_ne_inf.symm, hP0_deg, hPinf_deg, Nat.cast_one, mul_one,
          Nat.cast_add]
        ring
      refine htri.trans ?_
      rw [hdiff_emp, Finset.card_empty, Nat.cast_zero, add_zero]
      exact hbw.trans (by rw [hcond]; simp)
    · have hνi : νinf = 0 := Nat.eq_zero_of_not_pos hinf
      have hS_eq : S = {P₀} := by
        ext P; simp only [hmem_S, h0, hinf, true_and, false_and, or_false, Finset.mem_singleton]
      have hdiff_le : (U_all \ U_units).card ≤ 1 := by
        refine (Finset.card_le_card (t := {Pinf}) fun P hP ↦ ?_).trans (by simp)
        have hnotS : P ∉ S := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hP).1).2
        rcases Finset.mem_insert.mp (hdiff_sub hP) with rfl | hmem
        · exact (hnotS (by rw [hS_eq]; exact Finset.mem_singleton_self P₀)).elim
        · exact hmem
      have hcond : (2 * (0 : ℤ) - 2 + ∑ P ∈ S, ((m P : ℤ) + 1) * (P.degree : ℤ)) =
          (ν₀ : ℤ) - 1 := by
        rw [hS_eq, Finset.sum_singleton]; simp only [m, ↓reduceIte, hP0_deg, Nat.cast_one, mul_one]
        ring
      rw [hcond] at hbw
      have h1 : ((U_all \ U_units).card : ℝ) ≤ 1 := by exact_mod_cast hdiff_le
      have h2 : ‖∑ P ∈ U_all, (ZMod.stdAddChar (TauCeti.placeTraceEval P x) : ℂ)‖ ≤
          ((ν₀ : ℝ) - 1) * Real.sqrt p := by simpa [U_all] using hbw
      rw [hνi, add_zero]
      linarith
  · have hinf : 0 < νinf := hne.resolve_left h0
    have hν0 : ν₀ = 0 := Nat.eq_zero_of_not_pos h0
    have hS_eq : S = {Pinf} := by
      ext P; simp only [hmem_S, h0, hinf, true_and, false_and, false_or, Finset.mem_singleton]
    have hdiff_le : (U_all \ U_units).card ≤ 1 := by
      refine (Finset.card_le_card (t := {P₀}) fun P hP ↦ ?_).trans (by simp)
      have hnotS : P ∉ S := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hP).1).2
      rcases Finset.mem_insert.mp (hdiff_sub hP) with rfl | hmem
      · exact Finset.mem_singleton_self P₀
      · exact (hnotS (by rw [hS_eq]; exact hmem)).elim
    have hcond : (2 * (0 : ℤ) - 2 + ∑ P ∈ S, ((m P : ℤ) + 1) * (P.degree : ℤ)) =
        (νinf : ℤ) - 1 := by
      rw [hS_eq, Finset.sum_singleton]
      simp only [m, hP0_ne_inf.symm, ↓reduceIte, hPinf_deg, Nat.cast_one, mul_one]; ring
    rw [hcond] at hbw
    have h1 : ((U_all \ U_units).card : ℝ) ≤ 1 := by exact_mod_cast hdiff_le
    have h2 : ‖∑ P ∈ U_all, (ZMod.stdAddChar (TauCeti.placeTraceEval P x) : ℂ)‖ ≤
        ((νinf : ℝ) - 1) * Real.sqrt p := by simpa [U_all] using hbw
    rw [hν0, zero_add]
    linarith

/-- Fiber specialization of a multivariate integer Laurent polynomial `f` at coordinate `i` and
fixed unit tuple `y` on the remaining coordinates, as a univariate Laurent polynomial over `R`. -/
private noncomputable def fiberLaurent {R : Type*} [CommRing R] {m : ℕ}
    (f : AddMonoidAlgebra ℤ (Fin m → ℤ)) (a : ℤ) (i : Fin m) (y : Fin m → Rˣ) :
    AddMonoidAlgebra R ℤ :=
  ∑ e ∈ f.coeff.support,
    AddMonoidAlgebra.single (e i)
      ((a : R) * (f.coeff e : R) * ∏ j ∈ Finset.univ.erase i, ((y j ^ e j : Rˣ) : R))

private lemma fiberLaurent_eval {R : Type*} [CommRing R] {m : ℕ}
    (f : AddMonoidAlgebra ℤ (Fin m → ℤ)) (a : ℤ) (i : Fin m) (y : Fin m → Rˣ) (u : Rˣ) :
    ((fiberLaurent f a i y).coeff.sum fun d c ↦ c * ((u ^ d : Rˣ) : R)) =
      (a : R) * f.evalUnits (Function.update y i u) := by
  classical
  have hsum_fn : ∀ (s : Finset (Fin m → ℤ)) (g : (Fin m → ℤ) → AddMonoidAlgebra R ℤ),
      ((∑ e ∈ s, g e).coeff.sum fun d c ↦ c * ((u ^ d : Rˣ) : R)) =
        ∑ e ∈ s, ((g e).coeff.sum fun d c ↦ c * ((u ^ d : Rˣ) : R)) := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert e t he ih =>
      rw [Finset.sum_insert he, Finset.sum_insert he, AddMonoidAlgebra.coeff_add,
        Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _), ih]
  rw [fiberLaurent, hsum_fn, AddMonoidAlgebra.evalUnits_def, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_mul _)]
  have hprod : (∏ j : Fin m, (((Function.update y i u j) ^ e j : Rˣ) : R)) =
      ((u ^ e i : Rˣ) : R) * ∏ j ∈ Finset.univ.erase i, ((y j ^ e j : Rˣ) : R) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    exact congrArg _ (Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  rw [hprod]; ring

private lemma coeff_fiberLaurent {R : Type*} [CommRing R] {m : ℕ}
    (f : AddMonoidAlgebra ℤ (Fin m → ℤ)) (a : ℤ) (i : Fin m) (y : Fin m → Rˣ) (d : ℤ) :
    (fiberLaurent f a i y).coeff d =
      ∑ e ∈ f.coeff.support with e i = d,
        (a : R) * (f.coeff e : R) * ∏ j ∈ Finset.univ.erase i, ((y j ^ e j : Rˣ) : R) := by
  classical
  rw [fiberLaurent, AddMonoidAlgebra.coeff_sum, sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

/-- For a prime `p > max (f.laurentWidth i) |f.coeff e₀|` with `p ∤ a`, every fiber along `i`
satisfies the univariate Bombieri--Weil bound `≤ f.laurentWidth i * √p`. -/
private lemma norm_fiber_sum_le_of_conditionH {m : ℕ} {f : AddMonoidAlgebra ℤ (Fin m → ℤ)}
    {i : Fin m} {e₀ : Fin m → ℤ}
    (he₀ : e₀ ∈ f.coeff.support) (he₀_ne : e₀ i ≠ 0)
    (huniq : ∀ e ∈ f.coeff.support, e i = e₀ i → e = e₀)
    {p : ℕ} [Fact p.Prime] (hp_gt : max (f.laurentWidth i) (f.coeff e₀).natAbs < p)
    {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) (y : Fin m → (ZMod p)ˣ) :
    ‖∑ u : (ZMod p)ˣ,
        (ZMod.stdAddChar ((a : ZMod p) * f.evalUnits (Function.update y i u)) : ℂ)‖ ≤
      (f.laurentWidth i : ℝ) * Real.sqrt p := by
  classical
  set g : AddMonoidAlgebra (ZMod p) ℤ := fiberLaurent f a i y
  have heval : ∑ u : (ZMod p)ˣ,
        (ZMod.stdAddChar ((a : ZMod p) * f.evalUnits (Function.update y i u)) : ℂ) =
      ∑ u : (ZMod p)ˣ,
        (ZMod.stdAddChar (g.coeff.sum fun d c ↦ c * ((u ^ d : (ZMod p)ˣ) : ZMod p)) : ℂ) :=
    Finset.sum_congr rfl fun u _ ↦ by rw [fiberLaurent_eval]
  rw [heval]
  have ha_mod : (a : ZMod p) ≠ 0 := by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hc0_ne : f.coeff e₀ ≠ 0 := Finsupp.mem_support_iff.mp he₀
  have hc0_mod : (f.coeff e₀ : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro hdvd
    have hle : p ≤ (f.coeff e₀).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hc0_ne) (Int.natCast_dvd.mp hdvd)
    have : (f.coeff e₀).natAbs < p := lt_of_le_of_lt (le_max_right _ _) hp_gt
    omega
  have hg_e0 : g.coeff (e₀ i) ≠ 0 := by
    rw [coeff_fiberLaurent]
    have hfilt : f.coeff.support.filter (fun e ↦ e i = e₀ i) = {e₀} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨he, hEq⟩ ↦ huniq e he hEq, fun hEq ↦ by subst hEq; exact ⟨he₀, rfl⟩⟩
    rw [hfilt, Finset.sum_singleton]
    exact mul_ne_zero (mul_ne_zero ha_mod hc0_mod)
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (y j ^ e₀ j).ne_zero)
  have hg_supp_ne : g.coeff.support.Nonempty := ⟨e₀ i, Finsupp.mem_support_iff.mpr hg_e0⟩
  have hg_supp_sub : ∀ d ∈ g.coeff.support,
      -(f.negPoleOrder i : ℤ) ≤ d ∧ d ≤ (f.posPoleOrder i : ℤ) := by
    intro d hd
    have hcoeff_ne : g.coeff d ≠ 0 := Finsupp.mem_support_iff.mp hd
    rw [coeff_fiberLaurent] at hcoeff_ne
    obtain ⟨e, he, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff_ne
    obtain ⟨he_supp, hed⟩ := Finset.mem_filter.mp he
    rw [← hed]
    exact ⟨AddMonoidAlgebra.neg_negPoleOrder_le_of_mem_support he_supp i,
      AddMonoidAlgebra.le_posPoleOrder_of_mem_support he_supp i⟩
  set dmin : ℤ := g.coeff.support.min' hg_supp_ne
  set dmax : ℤ := g.coeff.support.max' hg_supp_ne
  set ν₀ : ℕ := (-dmin).toNat
  set νinf : ℕ := dmax.toNat
  have hν₀_le : ν₀ ≤ f.negPoleOrder i := by
    have := (hg_supp_sub dmin (Finset.min'_mem _ _)).1; omega
  have hνinf_le : νinf ≤ f.posPoleOrder i := by
    have := (hg_supp_sub dmax (Finset.max'_mem _ _)).2; omega
  have hwidth_le : ν₀ + νinf ≤ f.laurentWidth i := by
    rw [AddMonoidAlgebra.laurentWidth_def]; exact add_le_add hν₀_le hνinf_le
  have hne : 0 < ν₀ ∨ 0 < νinf := by
    have hle1 : dmin ≤ e₀ i := Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr hg_e0)
    have hle2 : e₀ i ≤ dmax := Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hg_e0)
    rcases lt_or_gt_of_ne he₀_ne with hneg | hpos
    · left; omega
    · right; omega
  have hp_w : f.laurentWidth i < p := lt_of_le_of_lt (le_max_left _ _) hp_gt
  have hbw := norm_laurentExpSum_oneVar_prime_le g ν₀ νinf hne
    (fun d hd ↦ by have := Finset.min'_le _ _ hd; omega)
    (fun d hd ↦ by have := Finset.le_max' _ _ hd; omega)
    (fun hpos ↦ by
      have heq : -(ν₀ : ℤ) = dmin := by omega
      rw [heq]; exact Finset.min'_mem _ _)
    (fun hpos ↦ by
      have heq : (νinf : ℤ) = dmax := by omega
      rw [heq]; exact Finset.max'_mem _ _)
    (fun hpos ↦ Nat.not_dvd_of_pos_of_lt hpos (lt_of_le_of_lt (by omega) hp_w))
    (fun hpos ↦ Nat.not_dvd_of_pos_of_lt hpos (lt_of_le_of_lt (by omega) hp_w))
  refine hbw.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg p))
  exact_mod_cast hwidth_le

/-- **Unconditional Bombieri--Weil prime bound for multivariate Laurent polynomials satisfying
Condition `(H)`**: for any $f \in \mathbb{Z}[x_1^{\pm 1}, \dots, x_m^{\pm 1}]$ satisfying Condition
`(H)`, there exists a constant $C_1 > 0$ depending only on $f$ such that for every prime $p$ and
every integer $a$ with $p \nmid a$,
$$
  \|K(a f, p)\| \le C_1 \, p^{m - 1/2}.
$$ -/
theorem exists_pos_norm_laurentTwistedExpSum_prime_le {m : ℕ}
    {f : AddMonoidAlgebra ℤ (Fin m → ℤ)} (hf : f.SatisfiesConditionH) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (p : ℕ) [Fact p.Prime] (a : ℤ), ¬ (p : ℤ) ∣ a →
      ‖laurentTwistedExpSum f a p‖ ≤ C₁ * (p : ℝ) ^ ((m : ℝ) - 1 / 2) := by
  classical
  obtain ⟨i, e₀, he₀, he₀_ne, -, huniq⟩ := hf
  set B : ℕ := max (f.laurentWidth i) (f.coeff e₀).natAbs
  set C₁ : ℝ := ((B + 1 : ℕ) : ℝ)
  refine ⟨C₁, by positivity, ?_⟩
  intro p _ a ha
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hm_pos : 0 < m := Fin.pos i
  have hrpow_eq : (p : ℝ) ^ ((m : ℝ) - 1 / 2) = (p : ℝ) ^ (m - 1) * Real.sqrt p := by
    have h1 : ((m : ℝ) - 1 / 2) = ((m - 1 : ℕ) : ℝ) + (1 / 2 : ℝ) := by
      rw [Nat.cast_sub hm_pos, Nat.cast_one]; ring
    rw [h1, Real.rpow_add hp_pos, Real.rpow_natCast, Real.sqrt_eq_rpow]
  rw [hrpow_eq]
  by_cases hbig : B < p
  · let eFin : (Fin m → (ZMod p)ˣ) ≃ (ZMod p)ˣ × ({j : Fin m // j ≠ i} → (ZMod p)ˣ) :=
      { toFun := fun x ↦ (x i, fun j ↦ x j.val)
        invFun := fun p' j ↦ if h : j = i then p'.1 else p'.2 ⟨j, h⟩
        left_inv := fun x ↦ by ext j; by_cases h : j = i <;> simp [h]
        right_inv := fun ⟨u, y⟩ ↦ by
          refine Prod.ext (by simp) ?_
          funext j
          simp [j.property] }
    have hsum_eq : laurentTwistedExpSum f a p =
        ∑ y : {j : Fin m // j ≠ i} → (ZMod p)ˣ,
          ∑ u : (ZMod p)ˣ,
            (ZMod.stdAddChar ((a : ZMod p) *
              f.evalUnits (Function.update
                (fun j ↦ if h : j = i then 1 else y ⟨j, h⟩) i u)) : ℂ) := by
      rw [laurentTwistedExpSum_def,
        Fintype.sum_equiv eFin _ (fun p' ↦ (ZMod.stdAddChar
          ((a : ZMod p) * f.evalUnits (eFin.symm p')) : ℂ)) (fun x ↦ by simp),
        Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
      congr 3; ext j; by_cases h : j = i
      · subst h; simp [eFin]
      · simp [eFin, h]
    rw [hsum_eq]
    have hcard_other : Fintype.card ({j : Fin m // j ≠ i} → (ZMod p)ˣ) ≤ p ^ (m - 1) := by
      have hcard_sub : Fintype.card {j : Fin m // j ≠ i} = m - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin]
        have hcard_eq : Fintype.card {j : Fin m // j = i} = 1 :=
          Fintype.card_unique
        omega
      rw [Fintype.card_fun, hcard_sub]
      have hcard_u : Fintype.card (ZMod p)ˣ ≤ p := by
        simpa [ZMod.card] using Fintype.card_le_of_injective (Units.val : (ZMod p)ˣ → ZMod p)
          Units.val_injective
      exact Nat.pow_le_pow_left hcard_u (m - 1)
    calc
      ‖∑ y : {j : Fin m // j ≠ i} → (ZMod p)ˣ, _‖
        ≤ ∑ y : {j : Fin m // j ≠ i} → (ZMod p)ˣ,
            ‖∑ u : (ZMod p)ˣ,
              (ZMod.stdAddChar ((a : ZMod p) *
                f.evalUnits (Function.update
                  (fun j ↦ if h : j = i then 1 else y ⟨j, h⟩) i u)) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _y : {j : Fin m // j ≠ i} → (ZMod p)ˣ, (f.laurentWidth i : ℝ) * Real.sqrt p :=
          Finset.sum_le_sum fun y _ ↦ norm_fiber_sum_le_of_conditionH he₀ he₀_ne huniq hbig ha _
      _ = (Fintype.card ({j : Fin m // j ≠ i} → (ZMod p)ˣ) : ℝ) *
            ((f.laurentWidth i : ℝ) * Real.sqrt p) := by simp
      _ ≤ (p : ℝ) ^ (m - 1) * (C₁ * Real.sqrt p) := by
          refine mul_le_mul (by exact_mod_cast hcard_other)
            (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg p)) (by positivity) (by positivity)
          have hle : f.laurentWidth i ≤ B + 1 := (le_max_left _ _).trans (Nat.le_succ B)
          dsimp only [C₁]; exact_mod_cast hle
      _ = C₁ * ((p : ℝ) ^ (m - 1) * Real.sqrt p) := by ring
  · have hp_le_B : p ≤ B := not_lt.mp hbig
    have hsqrt_le : Real.sqrt p ≤ C₁ := by
      have h1 : (p : ℝ) ≤ C₁ := by dsimp only [C₁]; exact_mod_cast hp_le_B.trans (Nat.le_succ B)
      have h2 : (1 : ℝ) ≤ C₁ := by dsimp only [C₁]; exact_mod_cast Nat.succ_pos B
      exact (Real.sqrt_le_sqrt (by nlinarith : (p : ℝ) ≤ C₁ ^ 2)).trans
        (Real.sqrt_sq (by positivity)).le
    have hpow_split : (p : ℝ) ^ m = Real.sqrt p * ((p : ℝ) ^ (m - 1) * Real.sqrt p) := by
      have hpm : (p : ℝ) ^ m = (p : ℝ) ^ (m - 1) * (p : ℝ) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ]
      rw [hpm, ← mul_assoc, mul_comm (Real.sqrt p), mul_assoc, Real.mul_self_sqrt hp_pos.le]
    calc
      ‖laurentTwistedExpSum f a p‖ ≤ (p : ℝ) ^ m := norm_laurentTwistedExpSum_le_pow f a p
      _ = Real.sqrt p * ((p : ℝ) ^ (m - 1) * Real.sqrt p) := hpow_split
      _ ≤ C₁ * ((p : ℝ) ^ (m - 1) * Real.sqrt p) :=
          mul_le_mul_of_nonneg_right hsqrt_le (by positivity)

/-- Untwisted specialization of `exists_pos_norm_laurentTwistedExpSum_prime_le`. -/
theorem exists_pos_norm_laurentExpSum_prime_le {m : ℕ}
    {f : AddMonoidAlgebra ℤ (Fin m → ℤ)} (hf : f.SatisfiesConditionH) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (p : ℕ) [Fact p.Prime],
      ‖laurentExpSum f p‖ ≤ C₁ * (p : ℝ) ^ ((m : ℝ) - 1 / 2) := by
  obtain ⟨C₁, hC₁, hbound⟩ := exists_pos_norm_laurentTwistedExpSum_prime_le hf
  refine ⟨C₁, hC₁, fun p _ ↦ hbound p 1 fun hdvd ↦
    (Fact.out : p.Prime).ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hdvd))⟩

end BombieriWeilPrime

/-! ### 4. Twisted CRT multiplicativity, homogeneous degree-$\pm 1$ corollary, and counterexample -/

section CRTMultiplicativity

/-- Additive-character splitting under the Chinese Remainder Theorem: when $\gcd(q_1, q_2) = 1$,
$q_2^* q_2 \equiv 1 \pmod{q_1}$, and $q_1^* q_1 \equiv 1 \pmod{q_2}$,
$e_{q_1 q_2}(x) = e_{q_1}(q_2^* x) e_{q_2}(q_1^* x)$. -/
private lemma stdAddChar_mul_eq_mul_of_coprime {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (hcop : q₁.Coprime q₂) {q₂s q₁s : ℤ}
    (hq₂ : (q₂s : ZMod q₁) * (q₂ : ZMod q₁) = 1)
    (hq₁ : (q₁s : ZMod q₂) * (q₁ : ZMod q₂) = 1)
    (x : ZMod (q₁ * q₂)) :
    (ZMod.stdAddChar x : ℂ) =
      (ZMod.stdAddChar ((q₂s : ZMod q₁) * ZMod.cast x) : ℂ) *
        (ZMod.stdAddChar ((q₁s : ZMod q₂) * ZMod.cast x) : ℂ) := by
  set n : ℤ := (x.val : ℤ)
  have hx_cast : (n : ZMod (q₁ * q₂)) = x := by simp [n]
  have hx1 : (ZMod.cast x : ZMod q₁) = (n : ZMod q₁) := by
    rw [← hx_cast, ZMod.cast_intCast (dvd_mul_right q₁ q₂)]
  have hx2 : (ZMod.cast x : ZMod q₂) = (n : ZMod q₂) := by
    rw [← hx_cast, ZMod.cast_intCast (dvd_mul_left q₂ q₁)]
  have hbez : ((q₂s * q₂ + q₁s * q₁ : ℤ) : ZMod (q₁ * q₂)) = 1 := by
    apply (ZMod.chineseRemainder hcop).injective
    rw [map_one]
    ext
    · change (ZMod.cast ((q₂s * q₂ + q₁s * q₁ : ℤ) : ZMod (q₁ * q₂)) : ZMod q₁ × ZMod q₂).1 = 1
      rw [Prod.fst_zmod_cast, ZMod.cast_intCast (dvd_mul_right q₁ q₂)]
      simp [hq₂]
    · change (ZMod.cast ((q₂s * q₂ + q₁s * q₁ : ℤ) : ZMod (q₁ * q₂)) : ZMod q₁ × ZMod q₂).2 = 1
      rw [Prod.snd_zmod_cast, ZMod.cast_intCast (dvd_mul_left q₂ q₁)]
      simp [hq₁]
  obtain ⟨k, hk⟩ : ((q₁ * q₂ : ℕ) : ℤ) ∣ (q₂s * q₂ + q₁s * q₁ - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one, hbez, sub_self]
  rw [hx1, hx2, ← hx_cast, ← Int.cast_mul, ← Int.cast_mul,
    ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ← Complex.exp_add]
  have hq₁_ne : (q₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q₁)
  have hq₂_ne : (q₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q₂)
  have hdiff :
      2 * Real.pi * Complex.I * ((q₂s * n : ℤ) : ℂ) / (q₁ : ℂ) +
        2 * Real.pi * Complex.I * ((q₁s * n : ℤ) : ℂ) / (q₂ : ℂ) =
      2 * Real.pi * Complex.I * (n : ℂ) / ((q₁ * q₂ : ℕ) : ℂ) +
        ((k * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hkC : (q₂s : ℂ) * (q₂ : ℂ) + (q₁s : ℂ) * (q₁ : ℂ) =
        1 + (q₁ : ℂ) * (q₂ : ℂ) * (k : ℂ) := by
      have hk' := congrArg (Int.cast : ℤ → ℂ) hk
      push_cast at hk'
      linear_combination hk'
    push_cast
    have hsum : (2 * Real.pi * Complex.I * ((q₂s : ℂ) * (n : ℂ))) / (q₁ : ℂ) +
        (2 * Real.pi * Complex.I * ((q₁s : ℂ) * (n : ℂ))) / (q₂ : ℂ) =
        (2 * Real.pi * Complex.I * (n : ℂ) * ((q₂s : ℂ) * (q₂ : ℂ) + (q₁s : ℂ) * (q₁ : ℂ))) /
          ((q₁ : ℂ) * (q₂ : ℂ)) := by
      field_simp
    rw [hsum, hkC]
    field_simp
  rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **Twisted Chinese Remainder Theorem multiplicativity**: for any multivariate integer Laurent
polynomial $f$, integer twist $a$, and coprime positive moduli $q_1, q_2$ with
$q_2^* q_2 \equiv 1 \pmod{q_1}$ and $q_1^* q_1 \equiv 1 \pmod{q_2}$,
$$
  K(a f, q_1 q_2) = K(a q_2^* f, q_1) \cdot K(a q_1^* f, q_2).
$$ -/
theorem laurentTwistedExpSum_mul_of_coprime {m : ℕ} (f : AddMonoidAlgebra ℤ (Fin m → ℤ)) (a : ℤ)
    {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (hcop : q₁.Coprime q₂) {q₂s q₁s : ℤ}
    (hq₂ : (q₂s : ZMod q₁) * (q₂ : ZMod q₁) = 1)
    (hq₁ : (q₁s : ZMod q₂) * (q₁ : ZMod q₂) = 1) :
    laurentTwistedExpSum f a (q₁ * q₂) =
      laurentTwistedExpSum f (a * q₂s) q₁ * laurentTwistedExpSum f (a * q₁s) q₂ := by
  let eRing : ZMod (q₁ * q₂) ≃+* ZMod q₁ × ZMod q₂ := ZMod.chineseRemainder hcop
  let eUnit : (ZMod (q₁ * q₂))ˣ ≃* (ZMod q₁)ˣ × (ZMod q₂)ˣ :=
    (Units.mapEquiv eRing.toMulEquiv).trans MulEquiv.prodUnits
  let eFun : (Fin m → (ZMod (q₁ * q₂))ˣ) ≃ (Fin m → (ZMod q₁)ˣ) × (Fin m → (ZMod q₂)ˣ) :=
    (Equiv.piCongrRight fun _ ↦ eUnit.toEquiv).trans (Equiv.arrowProdEquivProdArrow _ _ _)
  have hproj₁ : ∀ x : Fin m → (ZMod (q₁ * q₂))ˣ,
      (ZMod.cast (f.evalUnits x) : ZMod q₁) = f.evalUnits (eFun x).1 := fun x ↦ by
    have hfun : (fun i ↦ Units.map (ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁)).toMonoidHom
        (x i)) = (eFun x).1 := by
      funext i; apply Units.ext
      change (ZMod.cast (x i : ZMod (q₁ * q₂)) : ZMod q₁) =
        (ZMod.cast (x i : ZMod (q₁ * q₂)) : ZMod q₁ × ZMod q₂).1
      rw [Prod.fst_zmod_cast]
    rw [← hfun, ← AddMonoidAlgebra.evalUnits_map]; rfl
  have hproj₂ : ∀ x : Fin m → (ZMod (q₁ * q₂))ˣ,
      (ZMod.cast (f.evalUnits x) : ZMod q₂) = f.evalUnits (eFun x).2 := fun x ↦ by
    have hfun : (fun i ↦ Units.map (ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂)).toMonoidHom
        (x i)) = (eFun x).2 := by
      funext i; apply Units.ext
      change (ZMod.cast (x i : ZMod (q₁ * q₂)) : ZMod q₂) =
        (ZMod.cast (x i : ZMod (q₁ * q₂)) : ZMod q₁ × ZMod q₂).2
      rw [Prod.snd_zmod_cast]
    rw [← hfun, ← AddMonoidAlgebra.evalUnits_map]; rfl
  rw [laurentTwistedExpSum_def, laurentTwistedExpSum_def, laurentTwistedExpSum_def,
    Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv eFun _ _ fun x ↦ ?_
  rw [stdAddChar_mul_eq_mul_of_coprime hcop hq₂ hq₁ ((a : ZMod (q₁ * q₂)) * f.evalUnits x)]
  have hc1 : (ZMod.cast ((a : ZMod (q₁ * q₂)) * f.evalUnits x) : ZMod q₁) =
      (a : ZMod q₁) * f.evalUnits (eFun x).1 := by
    change ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) ((a : ZMod (q₁ * q₂)) * f.evalUnits x) = _
    rw [map_mul, map_intCast]; exact congrArg ((a : ZMod q₁) * ·) (hproj₁ x)
  have hc2 : (ZMod.cast ((a : ZMod (q₁ * q₂)) * f.evalUnits x) : ZMod q₂) =
      (a : ZMod q₂) * f.evalUnits (eFun x).2 := by
    change ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) ((a : ZMod (q₁ * q₂)) * f.evalUnits x) = _
    rw [map_mul, map_intCast]; exact congrArg ((a : ZMod q₂) * ·) (hproj₂ x)
  rw [hc1, hc2, Int.cast_mul, Int.cast_mul]
  congr 2 <;> ring

/-- Helper: if `f` is homogeneous of degree `±1`, twisting by a unit inverse `s ≡ u⁻¹ (mod q)`
leaves `laurentTwistedExpSum f` unchanged. -/
private lemma laurentTwistedExpSum_mul_of_homogeneous_unit_deg {m : ℕ}
    {f : AddMonoidAlgebra ℤ (Fin m → ℤ)} {d : ℤ} (hd : d = 1 ∨ d = -1)
    (hdeg : ∀ e ∈ f.coeff.support, ∑ i : Fin m, e i = d)
    (a : ℤ) {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (hcop : q₁.Coprime q₂) :
    laurentTwistedExpSum f a (q₁ * q₂) =
      laurentTwistedExpSum f a q₁ * laurentTwistedExpSum f a q₂ := by
  let u₂ : (ZMod q₁)ˣ := ZMod.unitOfCoprime q₂ hcop.symm
  let u₁ : (ZMod q₂)ˣ := ZMod.unitOfCoprime q₁ hcop
  set q₂s : ℤ := (((u₂⁻¹ : (ZMod q₁)ˣ) : ZMod q₁).val : ℤ)
  set q₁s : ℤ := (((u₁⁻¹ : (ZMod q₂)ˣ) : ZMod q₂).val : ℤ)
  have hq₂ : (q₂s : ZMod q₁) * (q₂ : ZMod q₁) = 1 := by
    simp only [q₂s, Int.cast_natCast, ZMod.natCast_zmod_val]; exact Units.inv_mul u₂
  have hq₁ : (q₁s : ZMod q₂) * (q₁ : ZMod q₂) = 1 := by
    simp only [q₁s, Int.cast_natCast, ZMod.natCast_zmod_val]; exact Units.inv_mul u₁
  rw [laurentTwistedExpSum_mul_of_coprime f a hcop hq₂ hq₁]
  have hscale : ∀ (q : ℕ) [NeZero q] (u : (ZMod q)ˣ) (s : ℤ),
      (s : ZMod q) = ((u⁻¹ : (ZMod q)ˣ) : ZMod q) →
      laurentTwistedExpSum f (a * s) q = laurentTwistedExpSum f a q := by
    intro q _ u s hs
    let v : (ZMod q)ˣ := if d = 1 then u⁻¹ else u
    have hvd : (v ^ d : (ZMod q)ˣ) = u⁻¹ := by
      rcases hd with rfl | rfl <;> simp [v]
    rw [laurentTwistedExpSum_def, laurentTwistedExpSum_def]
    refine Fintype.sum_equiv (Equiv.piCongrRight fun _ ↦ Equiv.mulLeft v) _ _ fun x ↦ ?_
    congr 1
    change ((a * s : ℤ) : ZMod q) * f.evalUnits x = (a : ZMod q) * f.evalUnits (fun i ↦ v * x i)
    rw [AddMonoidAlgebra.evalUnits_mul_const hdeg v x, hvd, Int.cast_mul, hs]; ring
  rw [hscale q₁ u₂ q₂s (by simp [q₂s]), hscale q₂ u₁ q₁s (by simp [q₁s])]

/-- **Untwisted CRT multiplicativity for homogeneous degree-$1$ Laurent polynomials**. -/
theorem laurentTwistedExpSum_mul_of_homogeneous_deg_one {m : ℕ}
    {f : AddMonoidAlgebra ℤ (Fin m → ℤ)}
    (hdeg : ∀ e ∈ f.coeff.support, ∑ i : Fin m, e i = 1)
    (a : ℤ) {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (hcop : q₁.Coprime q₂) :
    laurentTwistedExpSum f a (q₁ * q₂) =
      laurentTwistedExpSum f a q₁ * laurentTwistedExpSum f a q₂ :=
  laurentTwistedExpSum_mul_of_homogeneous_unit_deg (Or.inl rfl) hdeg a hcop

/-- **Untwisted CRT multiplicativity for homogeneous degree-$(-1)$ Laurent polynomials**. -/
theorem laurentTwistedExpSum_mul_of_homogeneous_deg_neg_one {m : ℕ}
    {f : AddMonoidAlgebra ℤ (Fin m → ℤ)}
    (hdeg : ∀ e ∈ f.coeff.support, ∑ i : Fin m, e i = -1)
    (a : ℤ) {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (hcop : q₁.Coprime q₂) :
    laurentTwistedExpSum f a (q₁ * q₂) =
      laurentTwistedExpSum f a q₁ * laurentTwistedExpSum f a q₂ :=
  laurentTwistedExpSum_mul_of_homogeneous_unit_deg (Or.inr rfl) hdeg a hcop

/-- **Counterexample to untwisted CRT multiplicativity**: for $m = 1$ and $f(x) = x^2$,
$K(X^2, 2) = -1$ and $K(X^2, 3) = 2 e^{2\pi i / 3}$, whereas $K(X^2, 6) = 2 e^{2\pi i / 6} \neq
K(X^2, 2) K(X^2, 3)$. -/
theorem laurentExpSum_sq_six_ne_mul :
    let f : AddMonoidAlgebra ℤ (Fin 1 → ℤ) := AddMonoidAlgebra.single (fun _ ↦ 2) 1
    laurentExpSum f 6 ≠ laurentExpSum f 2 * laurentExpSum f 3 := by
  intro f
  have hsq : ∀ (q : ℕ) [NeZero q], (∀ u : (ZMod q)ˣ, (u : ZMod q) * (u : ZMod q) = 1) →
      laurentExpSum f q = (Fintype.card (ZMod q)ˣ : ℂ) * (ZMod.stdAddChar (1 : ZMod q) : ℂ) := by
    intro q _ hq
    rw [laurentExpSum_eq_sum_stdAddChar]
    have h1 : ∀ x : Fin 1 → (ZMod q)ˣ, f.evalUnits x = 1 := fun x ↦ by
      simp only [f, AddMonoidAlgebra.evalUnits_single, Int.cast_one, one_mul, Fin.prod_univ_one,
        zpow_two, Units.val_mul]
      exact hq (x 0)
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_one,
      nsmul_eq_mul]
  have h2 : laurentExpSum f 2 = -1 := by
    rw [hsq 2 (by decide), (by decide : Fintype.card (ZMod 2)ˣ = 1), Nat.cast_one, one_mul,
      show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) from rfl, ZMod.stdAddChar_coe]
    have harg : 2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / (2 : ℕ) = Real.pi * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_pi_mul_I]
  have h3 : laurentExpSum f 3 = 2 * (ZMod.stdAddChar (1 : ZMod 3) : ℂ) := by
    rw [hsq 3 (by decide), (by decide : Fintype.card (ZMod 3)ˣ = 2), Nat.cast_ofNat]
  have h6 : laurentExpSum f 6 = 2 * (ZMod.stdAddChar (1 : ZMod 6) : ℂ) := by
    rw [hsq 6 (by decide), (by decide : Fintype.card (ZMod 6)ˣ = 2), Nat.cast_ofNat]
  rw [h6, h2, h3]
  intro heq
  have hchar : (ZMod.stdAddChar (1 : ZMod 6) : ℂ) = -(ZMod.stdAddChar (1 : ZMod 3) : ℂ) := by
    linear_combination heq / 2
  rw [show (1 : ZMod 6) = ((1 : ℤ) : ZMod 6) from rfl,
    show (1 : ZMod 3) = ((1 : ℤ) : ZMod 3) from rfl,
    ZMod.stdAddChar_coe, ZMod.stdAddChar_coe] at hchar
  have him := congrArg Complex.im hchar
  have harg6 : 2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / (6 : ℕ) =
      ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have harg3 : 2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / (3 : ℕ) =
      ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg6, harg3, Complex.exp_ofReal_mul_I_im, Complex.neg_im,
    Complex.exp_ofReal_mul_I_im] at him
  have hsin2 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  rw [Real.sin_pi_div_three, hsin2] at him
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

end CRTMultiplicativity

end ExponentialSum
