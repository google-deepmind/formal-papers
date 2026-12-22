module

public import PaperLib.RingTheory.LaurentSeries.NilssonRing
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import TauCeti.RingTheory.Derivation.Wronskian.Basic
public import TauCeti.RingTheory.Derivation.Wronskian.Rescale

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.HahnSeries.Valuation
import TauCeti.RingTheory.HahnSeries.EmbDomain

/-!
# Nilsson-Class Formal Exponential Differential Ring

This module builds the formal Nilsson-exponential differential ring over `NilssonRing` (from
`PaperLib.RingTheory.LaurentSeries.NilssonRing`):

1. **Irregular exponential polynomials and `NilssonExpRing`**:
   - `IrregPoly := {q : ℚ // q < 0} →₀ ℂ` with Euler derivative `irregPolyEulerDeriv`,
     `NilssonExpRing := AddMonoidAlgebra NilssonRing IrregPoly`, canonical embeddings
     `nilssonToExp`, `laurentToExp`, `ratHahnToExp`, exponential basis `expFactor`, shifted operator
     `shiftedEulerOp`, and derivation `eulerDerivExp`.
2. **Homogeneous Wronskian non-vanishing, ultrametric valuation bounds, residue-valuation identity,
   and ramification**:
   - `wronskian_eulerDerivExp_homog`, `wronskian_eulerDerivExp_homog_ne_zero`,
     `wronskian_smul_derivation`, `nilssonValReal_shiftedEulerOp_ge`,
     `nilssonValReal_shiftedEulerOp_iterate_ge`, `nilssonValReal_shiftedWronskian_ge`, and
     `coeff_zero_eq_of_eulerDerivExp_single_eq_mul`;
   - ramification automorphisms `ramifyLexComplex`, `ramifyComplexHahn`, `ramifyNilsson`,
     `ramifyIrregPoly`, and `ramifyNilssonExp` intertwining `eulerDerivExp` and
     `LaurentSeries.ramifiedEmbedding` / `LaurentSeries.expand`.

All results are proved under standard Lean axioms.

## Main declarations

* `HahnSeries.IrregPoly`, `HahnSeries.irregPolyEulerDeriv`, `HahnSeries.NilssonExpRing`,
  `HahnSeries.nilssonToExp`, `HahnSeries.laurentToExp`, `HahnSeries.ratHahnToExp`,
  `HahnSeries.expFactor`, `HahnSeries.shiftedEulerOp`, `HahnSeries.eulerDerivExp`
* `HahnSeries.wronskian_eulerDerivExp_homog`, `HahnSeries.wronskian_eulerDerivExp_homog_ne_zero`,
  `HahnSeries.wronskian_smul_derivation`, `HahnSeries.nilssonValReal_shiftedWronskian_ge`,
  `HahnSeries.coeff_zero_eq_of_eulerDerivExp_single_eq_mul`
* `HahnSeries.ramifyLexComplex`, `HahnSeries.ramifyComplexHahn`, `HahnSeries.ramifyNilsson`,
  `HahnSeries.ramifyIrregPoly`, `HahnSeries.ramifyNilssonExp`,
  `HahnSeries.ramifyNilssonExp_eulerDerivExp`, `HahnSeries.ramifyNilssonExp_laurentToExp`,
  `HahnSeries.ramifyNilssonExp_laurentToExp_expand`
-/

public section

namespace PaperLib.HahnSeries

open _root_.HahnSeries

/-! ### 1. Irregular exponential polynomials `IrregPoly` and `NilssonExpRing` -/

/-- Additive group of irregular exponential parts `∑_{q < 0} c_q t^q` (finite complex linear
combinations of strictly negative rational powers of `t`). -/
abbrev IrregPoly := {q : ℚ // q < 0} →₀ ℂ

/-- Euler derivative `Q ↦ t Q'(t) = ∑_{q < 0} q c_q t^q` as an additive homomorphism
`IrregPoly →+ HahnSeries ℚ ℂ`. -/
noncomputable def irregPolyEulerDeriv : IrregPoly →+ HahnSeries ℚ ℂ where
  toFun Q := Q.sum fun q c ↦ single q.val ((q.val : ℂ) * c)
  map_zero' := Finsupp.sum_zero_index
  map_add' Q₁ Q₂ := by
    refine Finsupp.sum_add_index' (fun q ↦ by simp) (fun q c₁ c₂ ↦ ?_)
    rw [mul_add, single_add]

@[simp] theorem coeff_irregPolyEulerDeriv (Q : IrregPoly) (q : ℚ) :
    (irregPolyEulerDeriv Q).coeff q =
      if hq : q < 0 then (q : ℂ) * Q ⟨q, hq⟩ else 0 := by
  change (Q.sum fun x c ↦ single x.val ((x.val : ℂ) * c)).coeff q = _
  rw [Finsupp.sum, ← coeff.addMonoidHom_apply, map_sum]
  simp only [coeff.addMonoidHom_apply]
  split_ifs with hq
  · by_cases hmem : ⟨q, hq⟩ ∈ Q.support
    · rw [Finset.sum_eq_single ⟨q, hq⟩]
      · simp
      · intro x _ hne
        have hval : x.val ≠ q := fun h ↦ hne (Subtype.ext h)
        exact coeff_single_of_ne (Ne.symm hval)
      · intro hnot; exact (hnot hmem).elim
    · have hzero : Q ⟨q, hq⟩ = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [hzero, mul_zero]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hval : x.val ≠ q := fun h ↦ hmem (by convert hx using 1; exact Subtype.ext h.symm)
      exact coeff_single_of_ne (Ne.symm hval)
  · refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hval : x.val ≠ q := fun h ↦ hq (h ▸ x.property)
    exact coeff_single_of_ne (Ne.symm hval)

theorem coeff_zero_irregPolyEulerDeriv (Q : IrregPoly) :
    (irregPolyEulerDeriv Q).coeff 0 = 0 := by
  simp

theorem irregPolyEulerDeriv_ne_zero {Q : IrregPoly} (hQ : Q ≠ 0) :
    irregPolyEulerDeriv Q ≠ 0 := by
  obtain ⟨q, hq⟩ := Finsupp.ne_iff.mp hQ
  intro h0
  have hc := congrArg (fun f : HahnSeries ℚ ℂ ↦ f.coeff q.val) h0
  simp only [coeff_irregPolyEulerDeriv, q.property, ↓reduceDIte, coeff_zero] at hc
  have hq_ne : (q.val : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr (ne_of_lt q.property)
  exact mul_ne_zero hq_ne hq hc

theorem order_irregPolyEulerDeriv_lt_zero {Q : IrregPoly} (hQ : Q ≠ 0) :
    (irregPolyEulerDeriv Q).order < 0 := by
  obtain ⟨q, hq⟩ := Finsupp.ne_iff.mp hQ
  have hc : (irregPolyEulerDeriv Q).coeff q.val ≠ 0 := by
    simp only [coeff_irregPolyEulerDeriv, q.property, ↓reduceDIte]
    exact mul_ne_zero (Rat.cast_ne_zero.mpr (ne_of_lt q.property)) hq
  have htop := orderTop_le_of_coeff_ne_zero hc
  rw [← order_eq_orderTop_of_ne_zero (irregPolyEulerDeriv_ne_zero hQ), WithTop.coe_le_coe] at htop
  exact htop.trans_lt q.property

/-- Formal Nilsson-exponential differential ring `NilssonRing[IrregPoly]`, whose homogeneous
basis elements `AddMonoidAlgebra.single Q P` represent `P(t, log t) * exp(Q(t))`. -/
abbrev NilssonExpRing := AddMonoidAlgebra NilssonRing IrregPoly

/-- Canonical `ℂ`-algebra embedding `NilssonRing →ₐ[ℂ] NilssonExpRing` (`P ↦ P * exp(0)`). -/
noncomputable def nilssonToExp : NilssonRing →ₐ[ℂ] NilssonExpRing :=
  AddMonoidAlgebra.singleZeroAlgHom

@[simp] theorem nilssonToExp_apply (P : NilssonRing) :
    nilssonToExp P = AddMonoidAlgebra.single (0 : IrregPoly) P := by rfl

theorem nilssonToExp_injective : Function.Injective nilssonToExp :=
  AddMonoidAlgebra.single_right_injective

/-- Canonical `ℂ`-algebra embedding `LaurentSeries ℂ →ₐ[ℂ] NilssonExpRing`. -/
noncomputable def laurentToExp : LaurentSeries ℂ →ₐ[ℂ] NilssonExpRing :=
  nilssonToExp.comp laurentToNilsson

@[simp] theorem laurentToExp_apply (f : LaurentSeries ℂ) :
    laurentToExp f = AddMonoidAlgebra.single (0 : IrregPoly) (laurentToNilsson f) := by rfl

theorem laurentToExp_injective : Function.Injective laurentToExp :=
  nilssonToExp_injective.comp laurentToNilsson_injective

/-- Canonical `ℂ`-algebra embedding `HahnSeries ℚ ℂ →ₐ[ℂ] NilssonExpRing`. -/
noncomputable def ratHahnToExp : HahnSeries ℚ ℂ →ₐ[ℂ] NilssonExpRing where
  toFun f := nilssonToExp (Polynomial.C (ratHahnToComplexHahn f))
  map_one' := by simp [← AddMonoidAlgebra.one_def]
  map_mul' f g := by simp
  map_zero' := by simp
  map_add' f g := by simp
  commutes' c := by
    change nilssonToExp (Polynomial.C (ratHahnToComplexHahn (algebraMap ℂ (HahnSeries ℚ ℂ) c))) =
      algebraMap ℂ NilssonExpRing c
    rw [AlgHom.commutes]
    exact nilssonToExp.commutes c

@[simp] theorem ratHahnToExp_apply (f : HahnSeries ℚ ℂ) :
    ratHahnToExp f = nilssonToExp (Polynomial.C (ratHahnToComplexHahn f)) := by rfl

theorem ratHahnToExp_injective : Function.Injective ratHahnToExp :=
  nilssonToExp_injective.comp (Polynomial.C_injective.comp ratHahnToComplexHahn_injective)

/-- Exponential basis element `exp(Q)` in `NilssonExpRing`. -/
noncomputable def expFactor (Q : IrregPoly) : NilssonExpRing :=
  AddMonoidAlgebra.single Q 1

@[simp] theorem expFactor_zero : expFactor 0 = 1 := by
  rw [expFactor, ← AddMonoidAlgebra.one_def]

@[simp] theorem expFactor_mul_expFactor (Q₁ Q₂ : IrregPoly) :
    expFactor Q₁ * expFactor Q₂ = expFactor (Q₁ + Q₂) := by
  simp [expFactor, AddMonoidAlgebra.single_mul_single]

theorem nilssonToExp_mul_expFactor (P : NilssonRing) (Q : IrregPoly) :
    nilssonToExp P * expFactor Q = AddMonoidAlgebra.single Q P := by
  rw [nilssonToExp_apply, expFactor, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

/-- Shifted Euler operator `P ↦ eulerDerivNilsson P + (t Q') * P` governing the action of
`eulerDerivExp` on the homogeneous component of exponential weight `Q`. -/
noncomputable def shiftedEulerOp (Q : IrregPoly) (P : NilssonRing) : NilssonRing :=
  eulerDerivNilsson P + Polynomial.C (ratHahnToComplexHahn (irregPolyEulerDeriv Q)) * P

theorem shiftedEulerOp_def (Q : IrregPoly) (P : NilssonRing) :
    shiftedEulerOp Q P =
      eulerDerivNilsson P + Polynomial.C (ratHahnToComplexHahn (irregPolyEulerDeriv Q)) * P := by
  rfl

@[simp] theorem shiftedEulerOp_zero_weight (P : NilssonRing) :
    shiftedEulerOp 0 P = eulerDerivNilsson P := by
  simp [shiftedEulerOp]

@[simp] theorem shiftedEulerOp_zero (Q : IrregPoly) :
    shiftedEulerOp Q 0 = 0 := by
  simp [shiftedEulerOp]

theorem shiftedEulerOp_add (Q : IrregPoly) (P₁ P₂ : NilssonRing) :
    shiftedEulerOp Q (P₁ + P₂) = shiftedEulerOp Q P₁ + shiftedEulerOp Q P₂ := by
  simp only [shiftedEulerOp, map_add, mul_add]
  ring

theorem shiftedEulerOp_smul (Q : IrregPoly) (c : ℂ) (P : NilssonRing) :
    shiftedEulerOp Q (c • P) = c • shiftedEulerOp Q P := by
  simp only [shiftedEulerOp, Derivation.map_smul, smul_add, Algebra.mul_smul_comm]

private lemma shiftedEulerOp_mul (Q₁ Q₂ : IrregPoly) (P₁ P₂ : NilssonRing) :
    shiftedEulerOp (Q₁ + Q₂) (P₁ * P₂) =
      P₁ * shiftedEulerOp Q₂ P₂ + P₂ * shiftedEulerOp Q₁ P₁ := by
  simp only [shiftedEulerOp, Derivation.leibniz, smul_eq_mul, map_add]
  ring

private noncomputable def eulerDerivExpFun (x : NilssonExpRing) : NilssonExpRing :=
  x.coeff.sum fun Q P ↦ AddMonoidAlgebra.single Q (shiftedEulerOp Q P)

private lemma eulerDerivExpFun_zero : eulerDerivExpFun 0 = 0 := by
  simp [eulerDerivExpFun]

private lemma eulerDerivExpFun_add (x y : NilssonExpRing) :
    eulerDerivExpFun (x + y) = eulerDerivExpFun x + eulerDerivExpFun y := by
  simp only [eulerDerivExpFun, AddMonoidAlgebra.coeff_add]
  refine Finsupp.sum_add_index' (fun Q ↦ by simp) (fun Q P₁ P₂ ↦ ?_)
  rw [shiftedEulerOp_add, AddMonoidAlgebra.single_add]

private lemma eulerDerivExpFun_single (Q : IrregPoly) (P : NilssonRing) :
    eulerDerivExpFun (AddMonoidAlgebra.single Q P) =
      AddMonoidAlgebra.single Q (shiftedEulerOp Q P) := by
  simp [eulerDerivExpFun]

/-- Euler derivation on `NilssonExpRing` sending `P * exp(Q)` to
`(eulerDerivNilsson P + (t Q') * P) * exp(Q)`. -/
noncomputable def eulerDerivExp : Derivation ℂ NilssonExpRing NilssonExpRing where
  toFun := eulerDerivExpFun
  map_add' := eulerDerivExpFun_add
  map_smul' c x := by
    simp only [RingHom.id_apply, eulerDerivExpFun, AddMonoidAlgebra.coeff_smul]
    rw [Finsupp.sum_smul_index' (fun Q ↦ by simp)]
    simp only [Finsupp.sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    rw [shiftedEulerOp_smul, AddMonoidAlgebra.smul_single]
  map_one_eq_zero' := by
    change eulerDerivExpFun 1 = 0
    rw [AddMonoidAlgebra.one_def, eulerDerivExpFun_single]
    simp [shiftedEulerOp]
  leibniz' x y := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp [eulerDerivExpFun_zero]
    | add x₁ x₂ hx₁ hx₂ =>
      simp only [add_mul, eulerDerivExpFun_add, hx₁, hx₂]
      ring
    | single Q₁ P₁ =>
      induction y using AddMonoidAlgebra.induction_linear with
      | zero => simp [eulerDerivExpFun_zero]
      | add y₁ y₂ hy₁ hy₂ =>
        simp only [mul_add, eulerDerivExpFun_add, hy₁, hy₂]
        ring
      | single Q₂ P₂ =>
        rw [AddMonoidAlgebra.single_mul_single, eulerDerivExpFun_single, eulerDerivExpFun_single,
          eulerDerivExpFun_single, AddMonoidAlgebra.single_mul_single,
          AddMonoidAlgebra.single_mul_single, add_comm Q₂ Q₁, ← AddMonoidAlgebra.single_add,
          shiftedEulerOp_mul]

@[simp] theorem eulerDerivExp_single (Q : IrregPoly) (P : NilssonRing) :
    eulerDerivExp (AddMonoidAlgebra.single Q P) =
      AddMonoidAlgebra.single Q (shiftedEulerOp Q P) :=
  eulerDerivExpFun_single Q P

@[simp] theorem eulerDerivExp_iterate_single (k : ℕ) (Q : IrregPoly) (P : NilssonRing) :
    (eulerDerivExp : NilssonExpRing → NilssonExpRing)^[k] (AddMonoidAlgebra.single Q P) =
      AddMonoidAlgebra.single Q ((shiftedEulerOp Q)^[k] P) := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, eulerDerivExp_single, ih]

theorem eulerDerivExp_nilssonToExp (P : NilssonRing) :
    eulerDerivExp (nilssonToExp P) = nilssonToExp (eulerDerivNilsson P) := by
  simp [nilssonToExp_apply]

/-- On embedded Laurent series, `eulerDerivExp` agrees with `t d/dt`. -/
theorem eulerDerivExp_laurentToExp (f : LaurentSeries ℂ) :
    eulerDerivExp (laurentToExp f) =
      laurentToExp (single (1 : ℤ) (1 : ℂ) * LaurentSeries.derivative ℂ f) := by
  rw [laurentToExp, AlgHom.comp_apply, eulerDerivExp_nilssonToExp,
    eulerDerivNilsson_laurentToNilsson, AlgHom.comp_apply]

/-- Exponential basis elements satisfy the differential equation `D(exp(Q)) = (t Q') * exp(Q)`. -/
@[simp] theorem eulerDerivExp_expFactor (Q : IrregPoly) :
    eulerDerivExp (expFactor Q) =
      nilssonToExp (Polynomial.C (ratHahnToComplexHahn (irregPolyEulerDeriv Q))) *
        expFactor Q := by
  rw [nilssonToExp_mul_expFactor, expFactor, eulerDerivExp_single, shiftedEulerOp,
    eulerDerivNilsson.map_one_eq_zero, zero_add, mul_one]

/-- A homogeneous element `P * exp(Q)` lies in the kernel of `eulerDerivExp` iff `P = 0` or `Q = 0`
and `P` is a complex constant. -/
theorem eulerDerivExp_single_eq_zero_iff {Q : IrregPoly} {P : NilssonRing} :
    eulerDerivExp (AddMonoidAlgebra.single Q P) = 0 ↔
      P = 0 ∨ (Q = 0 ∧ ∃ c : ℂ, Polynomial.C (C c : ComplexHahn) = P) := by
  rw [eulerDerivExp_single, AddMonoidAlgebra.single_eq_zero]
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hP : P = 0
    · exact Or.inl hP
    · right
      have heq : eulerDerivNilsson P =
          Polynomial.C (ratHahnToComplexHahn (-irregPolyEulerDeriv Q)) * P := by
        rw [map_neg, map_neg, neg_mul]
        exact eq_neg_of_add_eq_zero_left h
      have hneg := (coeff_zero_eq_of_eulerDerivNilsson_eq_mul hP heq).1
      have hQ0 : Q = 0 := by
        ext q
        have hq := hneg q.val q.property
        simp only [coeff_neg, coeff_irregPolyEulerDeriv, q.property, ↓reduceDIte, neg_eq_zero] at hq
        exact (mul_eq_zero.mp hq).resolve_left (Rat.cast_ne_zero.mpr (ne_of_lt q.property))
      subst hQ0
      rw [shiftedEulerOp_zero_weight] at h
      exact ⟨rfl, eulerDerivNilsson_eq_zero_iff.mp h⟩
  · rintro (rfl | ⟨rfl, c, rfl⟩)
    · exact shiftedEulerOp_zero Q
    · rw [shiftedEulerOp_zero_weight, eulerDerivNilsson_C, eulerDerivHahn_C, Polynomial.C_0]

/-! ### 2. Homogeneous Wronskian, valuation bounds, residue identity, and ramification -/

private lemma prod_single_addMonoidAlgebra {ι : Type*} (s : Finset ι)
    (a : ι → IrregPoly) (r : ι → NilssonRing) :
    ∏ i ∈ s, AddMonoidAlgebra.single (a i) (r i) =
      AddMonoidAlgebra.single (∑ i ∈ s, a i) (∏ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.one_def]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi, ih,
      AddMonoidAlgebra.single_mul_single]

/-- The Wronskian of homogeneous elements `g j * exp(Q j)` in `NilssonExpRing` is homogeneous of
weight `∑ j, Q j` with polynomial factor given by the shifted-operator determinant. -/
theorem wronskian_eulerDerivExp_homog {n : ℕ} (Q : Fin n → IrregPoly) (g : Fin n → NilssonRing) :
    eulerDerivExp.wronskian (fun j ↦ AddMonoidAlgebra.single (Q j) (g j)) =
      AddMonoidAlgebra.single (∑ j, Q j)
        (Matrix.det (Matrix.of fun i j : Fin n ↦ (shiftedEulerOp (Q j))^[i.val] (g j))) := by
  rw [Derivation.wronskian_def, Matrix.det_apply, Matrix.det_apply]
  have hsingle_sum : ∀ (s : Finset (Equiv.Perm (Fin n))) (f : Equiv.Perm (Fin n) → NilssonRing),
      AddMonoidAlgebra.single (∑ j, Q j) (∑ σ ∈ s, f σ) =
        ∑ σ ∈ s, AddMonoidAlgebra.single (∑ j, Q j) (f σ) := by
    intro s f
    exact map_sum (AddMonoidAlgebra.lsingle (R := ℂ) (∑ j, Q j)) f s
  rw [hsingle_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Matrix.of_apply, eulerDerivExp_iterate_single]
  rw [prod_single_addMonoidAlgebra]
  have hsign : ∀ (u : ℤˣ) (a : IrregPoly) (r : NilssonRing),
      u • AddMonoidAlgebra.single a r = AddMonoidAlgebra.single a (u • r) := by
    intro u a r
    rw [Units.smul_def, Units.smul_def, AddMonoidAlgebra.smul_single]
  rw [hsign]

/-- Single-step ultrametric lower bound for `nilssonValReal` under `shiftedEulerOp`. -/
theorem nilssonValReal_shiftedEulerOp_ge {Q : IrregPoly} {P : NilssonRing} {s : ℝ}
    (hs0 : s ≤ 0) (hs : Q ≠ 0 → s ≤ ((irregPolyEulerDeriv Q).order : ℝ))
    (hSP : shiftedEulerOp Q P ≠ 0) :
    nilssonValReal P + s ≤ nilssonValReal (shiftedEulerOp Q P) := by
  have hP : P ≠ 0 := fun h0 ↦ hSP (by rw [h0, shiftedEulerOp_zero])
  by_cases hQ : Q = 0
  · subst hQ
    rw [shiftedEulerOp_zero_weight] at hSP ⊢
    exact (add_le_of_nonpos_right hs0).trans (nilssonValReal_eulerDeriv_ge hSP)
  · set R : NilssonRing := Polynomial.C (ratHahnToComplexHahn (irregPolyEulerDeriv Q))
    have hrat_ne : ratHahnToComplexHahn (irregPolyEulerDeriv Q) ≠ 0 :=
      fun h0 ↦ irregPolyEulerDeriv_ne_zero hQ (ratHahnToComplexHahn_injective (by simpa using h0))
    have hR_ne : R ≠ 0 := Polynomial.C_ne_zero.mpr hrat_ne
    have hR_val : s ≤ nilssonValReal R := by
      rw [nilssonValReal_C hrat_ne, order_ratHahnToComplexHahn, fst_ratToLexComplex]
      exact hs hQ
    have hRP_val : nilssonValReal P + s ≤ nilssonValReal (R * P) := by
      rw [nilssonValReal_mul hR_ne hP, add_comm (nilssonValReal R)]
      exact add_le_add le_rfl hR_val
    rw [shiftedEulerOp_def] at hSP ⊢
    by_cases hDP : eulerDerivNilsson P = 0
    · rw [hDP, zero_add]
      exact hRP_val
    · have hDP_val : nilssonValReal P + s ≤ nilssonValReal (eulerDerivNilsson P) :=
        (add_le_of_nonpos_right hs0).trans (nilssonValReal_eulerDeriv_ge hDP)
      exact (le_min hDP_val hRP_val).trans (nilssonValReal_add_ge_min hSP)

/-- Iterated ultrametric lower bound for `nilssonValReal` under `(shiftedEulerOp Q)^[k]`. -/
theorem nilssonValReal_shiftedEulerOp_iterate_ge {Q : IrregPoly} {P : NilssonRing} {s : ℝ}
    (hs0 : s ≤ 0) (hs : Q ≠ 0 → s ≤ ((irregPolyEulerDeriv Q).order : ℝ))
    (k : ℕ) (hk : (shiftedEulerOp Q)^[k] P ≠ 0) :
    nilssonValReal P + (k : ℝ) * s ≤ nilssonValReal ((shiftedEulerOp Q)^[k] P) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at hk ⊢
    have hprev : (shiftedEulerOp Q)^[k] P ≠ 0 := fun h0 ↦ hk (by rw [h0, shiftedEulerOp_zero])
    have hstep := nilssonValReal_shiftedEulerOp_ge hs0 hs hk
    have hih := ih hprev
    have hcast : ((k + 1 : ℕ) : ℝ) * s = (k : ℝ) * s + s := by push_cast; ring
    rw [hcast, ← add_assoc]
    exact (add_le_add hih le_rfl).trans hstep

/-- **Ultrametric Determinant Valuation Bound**: if the shifted-operator Wronskian determinant of
Nilsson polynomials `g j` with exponential weights `Q j` is nonzero, and `s ≤ 0` bounds from below
the rational orders of all nonzero `irregPolyEulerDeriv (Q j)`, then its real valuation is at least
`∑ j, nilssonValReal (g j) + (n.choose 2) * s`. -/
theorem nilssonValReal_shiftedWronskian_ge {n : ℕ} (Q : Fin n → IrregPoly)
    (g : Fin n → NilssonRing) {s : ℝ}
    (hs0 : s ≤ 0)
    (hs : ∀ j : Fin n, Q j ≠ 0 → s ≤ ((irregPolyEulerDeriv (Q j)).order : ℝ))
    (hdet : Matrix.det
      (Matrix.of fun i j : Fin n ↦ (shiftedEulerOp (Q j))^[i.val] (g j)) ≠ 0) :
    (∑ j : Fin n, nilssonValReal (g j)) + ((n.choose 2 : ℕ) : ℝ) * s ≤
      nilssonValReal (Matrix.det
        (Matrix.of fun i j : Fin n ↦ (shiftedEulerOp (Q j))^[i.val] (g j))) := by
  rw [Matrix.det_apply] at hdet ⊢
  refine nilssonValReal_sum_ge Finset.univ _ _ hdet fun σ _ hσ ↦ ?_
  simp only [Matrix.of_apply] at hσ ⊢
  have hprod_ne : ∏ j : Fin n, (shiftedEulerOp (Q j))^[(σ j).val] (g j) ≠ 0 :=
    fun h0 ↦ hσ (by rw [h0, smul_zero])
  have hfac_ne : ∀ j : Fin n, (shiftedEulerOp (Q j))^[(σ j).val] (g j) ≠ 0 := fun j ↦
    Finset.prod_ne_zero_iff.mp hprod_ne j (Finset.mem_univ j)
  rw [nilssonValReal_units_smul, nilssonValReal_prod Finset.univ _ fun j _ ↦ hfac_ne j]
  have hperm : ∑ j : Fin n, (σ j).val = n.choose 2 := by
    rw [Equiv.sum_comp σ (fun i : Fin n ↦ i.val), Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k),
      Finset.sum_range_id, Nat.choose_two_right]
  have hsum_eq : (∑ j : Fin n, nilssonValReal (g j)) + ((n.choose 2 : ℕ) : ℝ) * s =
      ∑ j : Fin n, (nilssonValReal (g j) + ((σ j).val : ℝ) * s) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Nat.cast_sum, hperm]
  rw [hsum_eq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact nilssonValReal_shiftedEulerOp_iterate_ge hs0 (hs j) (σ j).val (hfac_ne j)

private noncomputable def fracShiftedOp (Q : IrregPoly) (x : RatFunc ComplexHahn) :
    RatFunc ComplexHahn :=
  fracNilssonEulerDeriv x +
    algebraMap NilssonRing (RatFunc ComplexHahn)
      (Polynomial.C (ratHahnToComplexHahn (irregPolyEulerDeriv Q))) * x

private lemma fracShiftedOp_algebraMap (Q : IrregPoly) (P : NilssonRing) :
    fracShiftedOp Q (algebraMap NilssonRing (RatFunc ComplexHahn) P) =
      algebraMap NilssonRing (RatFunc ComplexHahn) (shiftedEulerOp Q P) := by
  simp [fracShiftedOp, shiftedEulerOp]

private lemma fracShiftedOp_iterate_algebraMap (k : ℕ) (Q : IrregPoly) (P : NilssonRing) :
    (fracShiftedOp Q)^[k] (algebraMap NilssonRing (RatFunc ComplexHahn) P) =
      algebraMap NilssonRing (RatFunc ComplexHahn) ((shiftedEulerOp Q)^[k] P) := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, fracShiftedOp_algebraMap, ih]

private lemma fracShiftedOp_add (Q : IrregPoly) (x y : RatFunc ComplexHahn) :
    fracShiftedOp Q (x + y) = fracShiftedOp Q x + fracShiftedOp Q y := by
  simp only [fracShiftedOp, map_add, mul_add]
  ring

private lemma fracShiftedOp_sum {ι : Type*} (Q : IrregPoly) (s : Finset ι)
    (f : ι → RatFunc ComplexHahn) :
    fracShiftedOp Q (∑ i ∈ s, f i) = ∑ i ∈ s, fracShiftedOp Q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fracShiftedOp]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, fracShiftedOp_add, ih]

private lemma fracShiftedOp_mul_shift (Q₀ Q : IrregPoly) (c x : RatFunc ComplexHahn) :
    fracShiftedOp Q₀ (c * x) =
      fracShiftedOp (Q₀ - Q) c * x + c * fracShiftedOp Q x := by
  simp only [fracShiftedOp, Derivation.leibniz, smul_eq_mul, map_sub]
  ring

private lemma fracShiftedOp_eq_zero_imp {Q : IrregPoly} {c : RatFunc ComplexHahn} (hc : c ≠ 0)
    (h0 : fracShiftedOp Q c = 0) :
    Q = 0 ∧ ∃ z : ℂ, algebraMap ℂ (RatFunc ComplexHahn) z = c := by
  set p := c.num
  set d := c.denom
  have hp : p ≠ 0 := RatFunc.num_ne_zero hc
  have hd : d ≠ 0 := RatFunc.denom_ne_zero c
  have hmul : algebraMap NilssonRing (RatFunc ComplexHahn) p =
      c * algebraMap NilssonRing (RatFunc ComplexHahn) d :=
    (div_eq_iff (RatFunc.algebraMap_ne_zero hd)).mp (RatFunc.num_div_denom c)
  set Rpoly : NilssonRing := Polynomial.C (ratHahnToComplexHahn (irregPolyEulerDeriv Q))
  have hDc : fracNilssonEulerDeriv c =
      -(algebraMap NilssonRing (RatFunc ComplexHahn) Rpoly * c) :=
    eq_neg_of_add_eq_zero_left h0
  have hder := congrArg fracNilssonEulerDeriv hmul
  rw [fracNilssonEulerDeriv_algebraMap, Derivation.leibniz, hDc, smul_eq_mul, smul_eq_mul,
    fracNilssonEulerDeriv_algebraMap] at hder
  have hmul2 : algebraMap NilssonRing (RatFunc ComplexHahn) (Rpoly * (p * d)) =
      algebraMap NilssonRing (RatFunc ComplexHahn)
        (p * eulerDerivNilsson d - eulerDerivNilsson p * d) := by
    simp only [map_sub, map_mul]
    rw [hder, hmul]
    ring
  have hpoly : Rpoly * (p * d) = p * eulerDerivNilsson d - eulerDerivNilsson p * d :=
    RatFunc.algebraMap_injective ComplexHahn hmul2
  have hQ0 : Q = 0 := by
    by_contra hQ
    have hr_ne : irregPolyEulerDeriv Q ≠ 0 := irregPolyEulerDeriv_ne_zero hQ
    have hrat_ne : ratHahnToComplexHahn (irregPolyEulerDeriv Q) ≠ 0 :=
      fun h ↦ hr_ne (ratHahnToComplexHahn_injective (by simpa using h))
    have hR_ne : Rpoly ≠ 0 := Polynomial.C_ne_zero.mpr hrat_ne
    have hpd : p * d ≠ 0 := mul_ne_zero hp hd
    have hlhs_ord : nilssonLexOrder (Rpoly * (p * d)) <
        nilssonLexOrder p + nilssonLexOrder d := by
      rw [nilssonLexOrder_mul hR_ne hpd, nilssonLexOrder_mul hp hd, nilssonLexOrder_C hrat_ne,
        order_ratHahnToComplexHahn]
      have hlt_lex : ratToLexComplex (irregPolyEulerDeriv Q).order < 0 := by
        rw [show (0 : LexComplex) = ratToLexComplex 0 from (map_zero ratToLexComplex).symm]
        exact ((OrderHomClass.mono ratToLexComplex).strictMono_of_injective
          ratToLexComplex_injective) (order_irregPolyEulerDeriv_lt_zero hQ)
      simpa [add_assoc] using add_lt_add_of_lt_of_le hlt_lex
        (le_refl (nilssonLexOrder p + nilssonLexOrder d))
    have hrhs_ne : p * eulerDerivNilsson d - eulerDerivNilsson p * d ≠ 0 := by
      rw [← hpoly]; exact mul_ne_zero hR_ne hpd
    have hrhs_ge : nilssonLexOrder p + nilssonLexOrder d ≤
        nilssonLexOrder (p * eulerDerivNilsson d - eulerDerivNilsson p * d) := by
      rw [sub_eq_add_neg] at hrhs_ne ⊢
      by_cases h1 : p * eulerDerivNilsson d = 0
      · rw [h1, zero_add] at hrhs_ne ⊢
        have hDp : eulerDerivNilsson p ≠ 0 := fun h ↦ hrhs_ne (by simp [h])
        rw [nilssonLexOrder_neg, nilssonLexOrder_mul hDp hd]
        exact add_le_add (nilssonLexOrder_eulerDeriv_ge hDp) le_rfl
      · by_cases h2 : -(eulerDerivNilsson p * d) = 0
        · rw [h2, add_zero]
          have hDd : eulerDerivNilsson d ≠ 0 := fun h ↦ h1 (by simp [h])
          rw [nilssonLexOrder_mul hp hDd]
          exact add_le_add le_rfl (nilssonLexOrder_eulerDeriv_ge hDd)
        · have hDd : eulerDerivNilsson d ≠ 0 := fun h ↦ h1 (by simp [h])
          have hDp : eulerDerivNilsson p ≠ 0 := fun h ↦ h2 (by simp [h])
          refine le_trans (le_min ?_ ?_) (nilssonLexOrder_add_ge_min hrhs_ne)
          · rw [nilssonLexOrder_mul hp hDd]
            exact add_le_add le_rfl (nilssonLexOrder_eulerDeriv_ge hDd)
          · rw [nilssonLexOrder_neg, nilssonLexOrder_mul hDp hd]
            exact add_le_add (nilssonLexOrder_eulerDeriv_ge hDp) le_rfl
    exact not_lt_of_ge hrhs_ge (hpoly ▸ hlhs_ord)
  refine ⟨hQ0, ?_⟩
  subst hQ0
  have hDc0 : fracNilssonEulerDeriv c = 0 := by
    simpa [fracShiftedOp] using h0
  exact fracNilssonEulerDeriv_eq_zero_iff.mp hDc0

/-- **Homogeneous Wronskian Non-Vanishing**: if homogeneous elements
`AddMonoidAlgebra.single (Q j) (g j)` (`j : Fin n`) in `NilssonExpRing` are `ℂ`-linearly
independent, then the polynomial Wronskian determinant of `(shiftedEulerOp (Q j))^[i] (g j)` is
nonzero. -/
theorem wronskian_eulerDerivExp_homog_ne_zero {n : ℕ} (Q : Fin n → IrregPoly)
    (g : Fin n → NilssonRing)
    (hli : LinearIndependent ℂ (fun j : Fin n ↦ AddMonoidAlgebra.single (Q j) (g j))) :
    Matrix.det (Matrix.of fun i j : Fin n ↦ (shiftedEulerOp (Q j))^[i.val] (g j)) ≠ 0 := by
  let ι := algebraMap NilssonRing (RatFunc ComplexHahn)
  suffices hdet : ∀ (m : ℕ) (Q : Fin m → IrregPoly) (g : Fin m → NilssonRing),
      LinearIndependent ℂ (fun j : Fin m ↦ AddMonoidAlgebra.single (Q j) (g j)) →
      Matrix.det (Matrix.of fun i j : Fin m ↦ (fracShiftedOp (Q j))^[i.val] (ι (g j))) ≠ 0 by
    intro h0
    apply hdet n Q g hli
    have hmap : (Matrix.of fun i j : Fin n ↦ (fracShiftedOp (Q j))^[i.val] (ι (g j))) =
        ι.mapMatrix (Matrix.of fun i j : Fin n ↦ (shiftedEulerOp (Q j))^[i.val] (g j)) := by
      ext i j
      exact fracShiftedOp_iterate_algebraMap i.val (Q j) (g j)
    rw [hmap, ← RingHom.map_det ι, h0, map_zero]
  intro m
  induction m with
  | zero =>
    intro Q g _
    simp
  | succ m ih =>
    intro Q g hli hdet0
    set M : Matrix (Fin (m + 1)) (Fin (m + 1)) (RatFunc ComplexHahn) :=
      Matrix.of fun i j ↦ (fracShiftedOp (Q j))^[i.val] (ι (g j))
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hv_exists : ∃ j₀ : Fin (m + 1), v j₀ ≠ 0 := Function.ne_iff.mp hv_ne
    obtain ⟨j₀, hj₀⟩ := hv_exists
    let Q' : Fin m → IrregPoly := Q ∘ j₀.succAbove
    let g' : Fin m → NilssonRing := g ∘ j₀.succAbove
    have hli' : LinearIndependent ℂ (fun k : Fin m ↦ AddMonoidAlgebra.single (Q' k) (g' k)) :=
      hli.comp j₀.succAbove (Fin.succAbove_right_injective)
    have hdet' : Matrix.det
        (Matrix.of fun i k : Fin m ↦ (fracShiftedOp (Q' k))^[i.val] (ι (g' k))) ≠ 0 :=
      ih Q' g' hli'
    let c : Fin m → RatFunc ComplexHahn := fun k ↦ -(v j₀)⁻¹ * v (j₀.succAbove k)
    have hrel : ∀ i : Fin (m + 1),
        (fracShiftedOp (Q j₀))^[i.val] (ι (g j₀)) =
          ∑ k : Fin m, c k * (fracShiftedOp (Q' k))^[i.val] (ι (g' k)) := by
      intro i
      have hrow : ∑ j : Fin (m + 1), M i j * v j = 0 := congrFun hv_mul i
      rw [Fin.sum_univ_succAbove _ j₀] at hrow
      have hsol : M i j₀ * v j₀ = -∑ k : Fin m, M i (j₀.succAbove k) * v (j₀.succAbove k) :=
        eq_neg_of_add_eq_zero_left hrow
      have hdiv := congrArg (fun x ↦ x * (v j₀)⁻¹) hsol
      rw [mul_assoc, mul_inv_cancel₀ hj₀, mul_one, neg_mul, Finset.sum_mul,
        ← Finset.sum_neg_distrib] at hdiv
      change M i j₀ = _
      rw [hdiv]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [c, M, Matrix.of_apply, Q', g', Function.comp_apply]
      ring
    set M' : Matrix (Fin m) (Fin m) (RatFunc ComplexHahn) :=
      Matrix.of fun i k ↦ (fracShiftedOp (Q' k))^[i.val] (ι (g' k))
    let w : Fin m → RatFunc ComplexHahn := fun k ↦ fracShiftedOp (Q j₀ - Q' k) (c k)
    have hMw : Matrix.mulVec M' w = 0 := by
      ext i
      have h1 := congrArg (fracShiftedOp (Q j₀)) (hrel i.castSucc)
      simp only [Fin.val_castSucc] at h1
      have hlhs : fracShiftedOp (Q j₀) ((fracShiftedOp (Q j₀))^[i.val] (ι (g j₀))) =
          ∑ k : Fin m, c k * (fracShiftedOp (Q' k))^[i.val + 1] (ι (g' k)) := by
        rw [← Function.iterate_succ_apply' (fracShiftedOp (Q j₀)) i.val]
        exact hrel i.succ
      rw [hlhs, fracShiftedOp_sum] at h1
      have h2 : ∑ k : Fin m,
            fracShiftedOp (Q j₀) (c k * (fracShiftedOp (Q' k))^[i.val] (ι (g' k))) =
          ∑ k : Fin m, w k * (fracShiftedOp (Q' k))^[i.val] (ι (g' k)) +
            ∑ k : Fin m, c k * (fracShiftedOp (Q' k))^[i.val + 1] (ι (g' k)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [fracShiftedOp_mul_shift, Function.iterate_succ_apply' (fracShiftedOp (Q' k)) i.val]
      rw [h2] at h1
      have hzero : ∑ k : Fin m, w k * (fracShiftedOp (Q' k))^[i.val] (ι (g' k)) = 0 := by
        have := congrArg (fun x ↦ x - ∑ k : Fin m, c k * (fracShiftedOp (Q' k))^[i.val + 1]
          (ι (g' k))) h1
        simpa using this.symm
      change ∑ k : Fin m, M' i k * w k = 0
      simpa [M', Matrix.of_apply, mul_comm] using hzero
    have hw0 : w = 0 := by
      by_contra hne
      exact hdet' (Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hne, hMw⟩)
    have hcoeff_const : ∀ k : Fin m,
        ∃ z : ℂ, algebraMap ℂ (RatFunc ComplexHahn) z = c k ∧ (z ≠ 0 → Q' k = Q j₀) := by
      intro k
      by_cases hck : c k = 0
      · exact ⟨0, by simp [hck], fun h ↦ (h rfl).elim⟩
      · obtain ⟨hsub, z, hz⟩ := fracShiftedOp_eq_zero_imp hck (congrFun hw0 k)
        exact ⟨z, hz, fun _ ↦ (sub_eq_zero.mp hsub).symm⟩
    choose z hz_eq hz_Q using hcoeff_const
    have hg_eq : g j₀ = ∑ k : Fin m, z k • g' k := by
      apply RatFunc.algebraMap_injective ComplexHahn
      have h0 := hrel 0
      simp only [Fin.val_zero, Function.iterate_zero, id_eq] at h0
      rw [map_sum]
      refine h0.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [← hz_eq k, Algebra.smul_def, map_mul,
        IsScalarTower.algebraMap_apply ℂ NilssonRing (RatFunc ComplexHahn) (z k)]
    have hexp_eq : AddMonoidAlgebra.single (Q j₀) (g j₀) =
        ∑ k : Fin m, z k • AddMonoidAlgebra.single (Q' k) (g' k) := by
      rw [hg_eq]
      change (AddMonoidAlgebra.lsingle (R := ℂ) (Q j₀)) (∑ k : Fin m, z k • g' k) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change AddMonoidAlgebra.single (Q j₀) (z k • g' k) = _
      rw [AddMonoidAlgebra.smul_single]
      by_cases hzk : z k = 0
      · simp [hzk]
      · rw [hz_Q k hzk]
    let coeffs : Fin (m + 1) → ℂ := j₀.insertNth (1 : ℂ) (fun k ↦ -z k)
    have hsum_zero : ∑ j : Fin (m + 1), coeffs j • AddMonoidAlgebra.single (Q j) (g j) = 0 := by
      rw [Fin.sum_univ_succAbove _ j₀]
      simp only [coeffs, Fin.insertNth_apply_same, one_smul, Fin.insertNth_apply_succAbove,
        neg_smul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
      exact sub_eq_zero.mpr hexp_eq
    have hzero_j₀ : coeffs j₀ = 0 := Fintype.linearIndependent_iff.mp hli coeffs hsum_zero j₀
    simp [coeffs] at hzero_j₀

/-- Rescaling a derivation `D` by a ring element `u` multiplies the `n × n` Wronskian by
`u ^ (n.choose 2)`. -/
theorem wronskian_smul_derivation {C R : Type*} [CommSemiring C] [CommRing R] [Algebra C R]
    (D : Derivation C R R) (u : R) {n : ℕ} (f : Fin n → R) :
    (u • D).wronskian f = u ^ (n.choose 2) * D.wronskian f := by
  rw [Nat.choose_two_right]
  exact D.wronskian_smul u f

/-- **Homogeneous Residue-Valuation Identity on `NilssonExpRing`**: if a nonzero homogeneous
element `H * exp(Q)` satisfies `eulerDerivExp (H * exp(Q)) = r * (H * exp(Q))` for a Laurent
series `r : LaurentSeries ℂ`, then the constant term `r.coeff 0` equals
`ofLexComplex (nilssonLexOrder H)`. -/
theorem coeff_zero_eq_of_eulerDerivExp_single_eq_mul {H : NilssonRing} (hH : H ≠ 0)
    (Q : IrregPoly) {r : LaurentSeries ℂ}
    (heq : eulerDerivExp (AddMonoidAlgebra.single Q H) =
      laurentToExp r * AddMonoidAlgebra.single Q H) :
    r.coeff 0 = ofLexComplex (nilssonLexOrder H) := by
  rw [eulerDerivExp_single, laurentToExp_apply, AddMonoidAlgebra.single_mul_single, zero_add] at heq
  have hpoly : shiftedEulerOp Q H = laurentToNilsson r * H :=
    AddMonoidAlgebra.single_right_injective heq
  have heq' : eulerDerivNilsson H =
      Polynomial.C (ratHahnToComplexHahn
        (LaurentSeries.ramifiedEmbedding ℂ 1 r - irregPolyEulerDeriv Q)) * H := by
    rw [map_sub, map_sub, ratHahnToComplexHahn_ramifiedEmbedding_one, sub_mul]
    rw [shiftedEulerOp, laurentToNilsson_apply] at hpoly
    exact eq_sub_of_add_eq hpoly
  have hres := (coeff_zero_eq_of_eulerDerivNilsson_eq_mul hH heq').2
  rw [coeff_sub, coeff_zero_irregPolyEulerDeriv, sub_zero] at hres
  have h0 : (LaurentSeries.ramifiedEmbedding ℂ 1 r).coeff 0 = r.coeff 0 := by
    simpa using LaurentSeries.coeff_ramifiedEmbedding_intCast_div 1 r 0
  rwa [h0] at hres

/-- Real-part consequence of `coeff_zero_eq_of_eulerDerivExp_single_eq_mul`. -/
theorem re_coeff_zero_eq_of_eulerDerivExp_single_eq_mul {H : NilssonRing} (hH : H ≠ 0)
    (Q : IrregPoly) {r : LaurentSeries ℂ}
    (heq : eulerDerivExp (AddMonoidAlgebra.single Q H) =
      laurentToExp r * AddMonoidAlgebra.single Q H) :
    (r.coeff 0).re = nilssonValReal H := by
  rw [coeff_zero_eq_of_eulerDerivExp_single_eq_mul hH Q heq, ofLexComplex_apply_re,
    nilssonValReal_def]

/-! #### Ramification automorphism `ramifyNilssonExp` -/

/-- Order-preserving additive automorphism of `LexComplex` scaling both coordinates by `(q : ℝ)⁻¹`.
-/
noncomputable def ramifyLexComplex (q : ℕ+) : LexComplex ≃+o LexComplex where
  toFun p := ⟨(q : ℝ)⁻¹ * p.fst, (q : ℝ)⁻¹ * p.snd⟩
  invFun p := ⟨(q : ℝ) * p.fst, (q : ℝ) * p.snd⟩
  left_inv p := by
    have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.ne_zero
    ext <;> simp [hq]
  right_inv p := by
    have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.ne_zero
    ext <;> simp [hq]
  map_add' p₁ p₂ := by ext <;> simp [mul_add]
  map_le_map_iff' {p₁ p₂} := by
    have hq : (0 : ℝ) < (q : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr q.pos)
    simp only [LexAddPair.le_iff]
    constructor
    · rintro (hlt | ⟨heq, hle⟩)
      · exact Or.inl (lt_of_mul_lt_mul_left hlt (le_of_lt hq))
      · exact Or.inr ⟨mul_left_cancel₀ (ne_of_gt hq) heq, le_of_mul_le_mul_left hle hq⟩
    · rintro (hlt | ⟨heq, hle⟩)
      · exact Or.inl (mul_lt_mul_of_pos_left hlt hq)
      · exact Or.inr ⟨by rw [heq], mul_le_mul_of_nonneg_left hle (le_of_lt hq)⟩

@[simp] theorem fst_ramifyLexComplex (q : ℕ+) (p : LexComplex) :
    (ramifyLexComplex q p).fst = (q : ℝ)⁻¹ * p.fst := by rfl

@[simp] theorem snd_ramifyLexComplex (q : ℕ+) (p : LexComplex) :
    (ramifyLexComplex q p).snd = (q : ℝ)⁻¹ * p.snd := by rfl

@[simp] theorem ofLexComplex_ramifyLexComplex (q : ℕ+) (p : LexComplex) :
    ofLexComplex (ramifyLexComplex q p) = (q : ℂ)⁻¹ * ofLexComplex p := by
  apply Complex.ext
  · simp [Complex.mul_re]
  · simp [Complex.mul_im]

private noncomputable def embDomainOfIso (e : LexComplex ≃+o LexComplex) :
    ComplexHahn →ₐ[ℂ] ComplexHahn where
  toFun := embDomain e.toOrderIso.toOrderEmbedding
  map_one' := embDomain_one _ (map_zero e)
  map_mul' := embDomain_mul _ (map_add e)
  map_zero' := embDomain_zero
  map_add' := embDomain_add _
  commutes' c := by
    change embDomain e.toOrderIso.toOrderEmbedding (C c) = C c
    rw [C_apply, embDomain_single]
    change single (e 0) c = single 0 c
    rw [map_zero]

/-- Ramification `ℂ`-algebra automorphism of `ComplexHahn` sending `t^α ↦ t^{α / q}`. -/
noncomputable def ramifyComplexHahn (q : ℕ+) : ComplexHahn ≃ₐ[ℂ] ComplexHahn :=
  AlgEquiv.ofAlgHom
    (embDomainOfIso (ramifyLexComplex q))
    (embDomainOfIso (ramifyLexComplex q).symm)
    (by
      ext f α
      change (embDomain (ramifyLexComplex q).toOrderIso.toOrderEmbedding
        (embDomain (ramifyLexComplex q).symm.toOrderIso.toOrderEmbedding f)).coeff α = f.coeff α
      rw [embDomain_embDomain]
      have htrans : (ramifyLexComplex q).symm.toOrderIso.toOrderEmbedding.trans
          (ramifyLexComplex q).toOrderIso.toOrderEmbedding =
            RelEmbedding.refl (· ≤ · : LexComplex → LexComplex → Prop) :=
        RelEmbedding.ext fun p ↦ (ramifyLexComplex q).apply_symm_apply p
      rw [htrans]
      exact embDomain_coeff (f := RelEmbedding.refl (· ≤ · : LexComplex → LexComplex → Prop)))
    (by
      ext f α
      change (embDomain (ramifyLexComplex q).symm.toOrderIso.toOrderEmbedding
        (embDomain (ramifyLexComplex q).toOrderIso.toOrderEmbedding f)).coeff α = f.coeff α
      rw [embDomain_embDomain]
      have htrans : (ramifyLexComplex q).toOrderIso.toOrderEmbedding.trans
          (ramifyLexComplex q).symm.toOrderIso.toOrderEmbedding =
            RelEmbedding.refl (· ≤ · : LexComplex → LexComplex → Prop) :=
        RelEmbedding.ext fun p ↦ (ramifyLexComplex q).symm_apply_apply p
      rw [htrans]
      exact embDomain_coeff (f := RelEmbedding.refl (· ≤ · : LexComplex → LexComplex → Prop)))

theorem coeff_ramifyComplexHahn (q : ℕ+) (f : ComplexHahn) (α : LexComplex) :
    (ramifyComplexHahn q f).coeff (ramifyLexComplex q α) = f.coeff α := by
  change (embDomain (ramifyLexComplex q).toOrderIso.toOrderEmbedding f).coeff
    ((ramifyLexComplex q).toOrderIso.toOrderEmbedding α) = _
  exact embDomain_coeff (f := (ramifyLexComplex q).toOrderIso.toOrderEmbedding)

@[simp] theorem coeff_ramifyComplexHahn_apply (q : ℕ+) (f : ComplexHahn) (α : LexComplex) :
    (ramifyComplexHahn q f).coeff α = f.coeff ((ramifyLexComplex q).symm α) := by
  have h := coeff_ramifyComplexHahn q f ((ramifyLexComplex q).symm α)
  simpa using h

theorem order_ramifyComplexHahn (q : ℕ+) (f : ComplexHahn) :
    (ramifyComplexHahn q f).order = ramifyLexComplex q f.order := by
  by_cases hf : f = 0
  · subst hf; simp
  · have hne : ramifyComplexHahn q f ≠ 0 :=
      fun h0 ↦ hf ((ramifyComplexHahn q).injective (by simpa using h0))
    have htop : (ramifyComplexHahn q f).orderTop = f.orderTop.map (ramifyLexComplex q) := by
      change (embDomain (ramifyLexComplex q).toOrderIso.toOrderEmbedding f).orderTop = _
      exact orderTop_embDomain
    rw [← order_eq_orderTop_of_ne_zero hne, ← order_eq_orderTop_of_ne_zero hf,
      WithTop.map_coe] at htop
    exact WithTop.coe_injective htop

theorem ramifyComplexHahn_eulerDerivHahn (q : ℕ+) (f : ComplexHahn) :
    eulerDerivHahn (ramifyComplexHahn q f) =
      (q : ℂ)⁻¹ • ramifyComplexHahn q (eulerDerivHahn f) := by
  ext α
  rw [coeff_eulerDerivHahn, coeff_smul, coeff_ramifyComplexHahn_apply,
    coeff_ramifyComplexHahn_apply, coeff_eulerDerivHahn, smul_eq_mul]
  have hα : ofLexComplex α = (q : ℂ)⁻¹ * ofLexComplex ((ramifyLexComplex q).symm α) := by
    simpa using ofLexComplex_ramifyLexComplex q ((ramifyLexComplex q).symm α)
  rw [hα, mul_assoc]

theorem ramifyComplexHahn_laurentToComplexHahn (q : ℕ+) (f : LaurentSeries ℂ) :
    ramifyComplexHahn q (laurentToComplexHahn f) =
      ratHahnToComplexHahn (LaurentSeries.ramifiedEmbedding ℂ q f) := by
  ext α
  rw [coeff_ramifyComplexHahn_apply]
  by_cases hα : α ∈ Set.range ratToLexComplex
  · rcases hα with ⟨r, rfl⟩
    rw [coeff_ratHahnToComplexHahn_ratToLexComplex]
    by_cases hdvd : r.den ∣ (q : ℕ)
    · set k : ℤ := r.num * ((q : ℕ) / r.den : ℕ)
      have hrk : r = (k : ℚ) / q := by
        have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.ne_zero
        have hden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
        have hmul : (r.den : ℚ) * ((q : ℕ) / r.den : ℕ) = (q : ℚ) := by
          exact_mod_cast Nat.mul_div_cancel' hdvd
        rw [eq_div_iff hq0, ← Rat.num_div_den r, div_mul_eq_mul_div, ← hmul]
        simp only [k, Int.cast_mul, Int.cast_natCast]
        field_simp [hden0]
      have hsymm : (ramifyLexComplex q).symm (ratToLexComplex r) = intToLexComplex k := by
        apply (ramifyLexComplex q).toEquiv.injective
        change ramifyLexComplex q ((ramifyLexComplex q).symm (ratToLexComplex r)) =
          ramifyLexComplex q (intToLexComplex k)
        rw [(ramifyLexComplex q).apply_symm_apply]
        ext
        · simp only [fst_ramifyLexComplex, fst_intToLexComplex, fst_ratToLexComplex, hrk]
          push_cast
          ring
        · simp
      rw [hsymm, coeff_laurentToComplexHahn_intToLexComplex, hrk,
        LaurentSeries.coeff_ramifiedEmbedding_intCast_div]
    · rw [LaurentSeries.coeff_ramifiedEmbedding_of_not_den_dvd q f hdvd]
      refine coeff_laurentToComplexHahn_of_notMem_range f ?_
      rintro ⟨k, hk⟩
      have hkr : ratToLexComplex r = ramifyLexComplex q (intToLexComplex k) := by
        simpa using congrArg (ramifyLexComplex q) hk.symm
      have hr_eq : (r : ℝ) = (q : ℝ)⁻¹ * (k : ℝ) := by
        simpa using congrArg LexAddPair.fst hkr
      have hr_q : r = (k : ℚ) / q := by
        apply Rat.cast_injective (α := ℝ)
        push_cast
        rw [hr_eq, div_eq_inv_mul]
      have hden_dvd : r.den ∣ (q : ℕ) := by
        rw [hr_q]
        have hdiv_eq : (k : ℚ) / (q : ℕ) = Rat.divInt k q := by
          rw [Rat.divInt_eq_div]; simp
        rw [hdiv_eq]
        exact Int.ofNat_dvd.mp (Rat.den_dvd k q)
      exact hdvd hden_dvd
  · rw [coeff_ratHahnToComplexHahn_of_notMem_range _ hα]
    refine coeff_laurentToComplexHahn_of_notMem_range f ?_
    rintro ⟨k, hk⟩
    apply hα
    refine ⟨(k : ℚ) / q, ?_⟩
    have hkr := congrArg (ramifyLexComplex q) hk
    rw [(ramifyLexComplex q).apply_symm_apply] at hkr
    rw [← hkr]
    ext
    · simp only [fst_ratToLexComplex, fst_ramifyLexComplex, fst_intToLexComplex]
      push_cast
      ring
    · simp

private lemma smul_nilsson_eq_C_mul (z : ℂ) (P : NilssonRing) :
    z • P = Polynomial.C (C z) * P := by
  rw [Algebra.smul_def]
  rfl

private noncomputable def scalePolyX (c : ℂ) (hc : c ≠ 0) : NilssonRing ≃ₐ[ℂ] NilssonRing :=
  AlgEquiv.ofAlgHom
    ((Polynomial.aeval (c • Polynomial.X : NilssonRing)).restrictScalars ℂ)
    ((Polynomial.aeval (c⁻¹ • Polynomial.X : NilssonRing)).restrictScalars ℂ)
    (by
      have hX : Polynomial.aeval (c • Polynomial.X : NilssonRing)
          (c⁻¹ • Polynomial.X : NilssonRing) = Polynomial.X := by
        rw [smul_nilsson_eq_C_mul, smul_nilsson_eq_C_mul, map_mul, Polynomial.aeval_C,
          Polynomial.aeval_X, ← mul_assoc, Polynomial.algebraMap_eq, ← Polynomial.C_mul,
          ← map_mul (C : ℂ →+* ComplexHahn), inv_mul_cancel₀ hc, map_one, Polynomial.C_1, one_mul]
      apply AlgHom.ext
      intro P
      induction P using Polynomial.induction_on' with
      | add p q hp hq =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, map_add] at hp hq ⊢
        rw [hp, hq]
      | monomial n a =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, AlgHom.restrictScalars_apply,
          Polynomial.aeval_monomial, map_mul, map_pow, Polynomial.aeval_C, Polynomial.algebraMap_eq,
          hX, Polynomial.C_mul_X_pow_eq_monomial])
    (by
      have hX : Polynomial.aeval (c⁻¹ • Polynomial.X : NilssonRing)
          (c • Polynomial.X : NilssonRing) = Polynomial.X := by
        rw [smul_nilsson_eq_C_mul, smul_nilsson_eq_C_mul, map_mul, Polynomial.aeval_C,
          Polynomial.aeval_X, ← mul_assoc, Polynomial.algebraMap_eq, ← Polynomial.C_mul,
          ← map_mul (C : ℂ →+* ComplexHahn), mul_inv_cancel₀ hc, map_one, Polynomial.C_1, one_mul]
      apply AlgHom.ext
      intro P
      induction P using Polynomial.induction_on' with
      | add p q hp hq =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, map_add] at hp hq ⊢
        rw [hp, hq]
      | monomial n a =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, AlgHom.restrictScalars_apply,
          Polynomial.aeval_monomial, map_mul, map_pow, Polynomial.aeval_C, Polynomial.algebraMap_eq,
          hX, Polynomial.C_mul_X_pow_eq_monomial])

/-- Ramification `ℂ`-algebra automorphism of `NilssonRing` sending `t^α ↦ t^{α / q}` and
`L ↦ q⁻¹ L`. -/
noncomputable def ramifyNilsson (q : ℕ+) : NilssonRing ≃ₐ[ℂ] NilssonRing :=
  (Polynomial.mapAlgEquiv (ramifyComplexHahn q)).trans
    (scalePolyX (q : ℂ)⁻¹ (inv_ne_zero (Nat.cast_ne_zero.mpr q.ne_zero)))

@[simp] theorem coeff_ramifyNilsson (q : ℕ+) (P : NilssonRing) (k : ℕ) :
    (ramifyNilsson q P).coeff k = (q : ℂ)⁻¹ ^ k • ramifyComplexHahn q (P.coeff k) := by
  induction P using Polynomial.induction_on' with
  | add p r hp hr =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, map_add, smul_add, hp, hr]
  | monomial n a =>
    change ((Polynomial.aeval ((q : ℂ)⁻¹ • Polynomial.X : NilssonRing))
      ((Polynomial.monomial n a).map (ramifyComplexHahn q).toRingHom)).coeff k = _
    rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.algebraMap_eq,
      smul_pow, Algebra.mul_smul_comm, Polynomial.C_mul_X_pow_eq_monomial,
      AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases h : n = k
    · subst h; simp
    · simp [h]

@[simp] theorem ramifyNilsson_C (q : ℕ+) (f : ComplexHahn) :
    ramifyNilsson q (Polynomial.C f) = Polynomial.C (ramifyComplexHahn q f) := by
  ext k
  rw [coeff_ramifyNilsson]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [Polynomial.coeff_C, hk]

theorem ramifyNilsson_eulerDerivNilsson (q : ℕ+) (P : NilssonRing) :
    eulerDerivNilsson (ramifyNilsson q P) =
      (q : ℂ)⁻¹ • ramifyNilsson q (eulerDerivNilsson P) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  rw [coeff_eulerDerivNilsson, AddMonoidAlgebra.coeff_smul_apply, coeff_ramifyNilsson,
    coeff_ramifyNilsson, coeff_ramifyNilsson, coeff_eulerDerivNilsson,
    map_add (ramifyComplexHahn q), map_smul (ramifyComplexHahn q),
    Derivation.map_smul, ramifyComplexHahn_eulerDerivHahn, smul_add, smul_add]
  congr 1
  · rw [smul_comm]
  · rw [pow_succ', smul_smul, smul_smul, smul_smul]
    congr 1
    ring

/-- `ramifyNilsson q` scales `nilssonValReal` by `(q : ℝ)⁻¹`. -/
theorem nilssonValReal_ramifyNilsson (q : ℕ+) (P : NilssonRing) :
    nilssonValReal (ramifyNilsson q P) = (q : ℝ)⁻¹ * nilssonValReal P := by
  by_cases hP : P = 0
  · subst hP; simp
  · have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.ne_zero
    have hsupp : (ramifyNilsson q P).support = P.support := by
      ext k
      simp only [Polynomial.mem_support_iff, coeff_ramifyNilsson, ne_eq, smul_eq_zero,
        pow_eq_zero_iff', inv_eq_zero, hq0, false_and, false_or, map_eq_zero]
    have hne : P.support.Nonempty := Polynomial.support_nonempty.mpr hP
    have hne' : (ramifyNilsson q P).support.Nonempty := by rwa [hsupp]
    have hord : nilssonLexOrder (ramifyNilsson q P) = ramifyLexComplex q (nilssonLexOrder P) := by
      rw [nilssonLexOrder_eq_min' hne', nilssonLexOrder_eq_min' hne]
      have himg : ((ramifyNilsson q P).support.image fun k ↦ ((ramifyNilsson q P).coeff k).order) =
          (P.support.image fun k ↦ (P.coeff k).order).image (ramifyLexComplex q) := by
        ext α
        simp only [Finset.mem_image, hsupp]
        constructor
        · rintro ⟨k, hk, rfl⟩
          refine ⟨(P.coeff k).order, ⟨k, hk, rfl⟩, ?_⟩
          rw [coeff_ramifyNilsson, ← C_mul_eq_smul,
            order_mul (C_ne_zero (pow_ne_zero k (inv_ne_zero hq0)))
              (fun h0 ↦ (Polynomial.mem_support_iff.mp hk)
                ((ramifyComplexHahn q).injective (by simpa using h0))),
            order_C, zero_add, order_ramifyComplexHahn]
        · rintro ⟨β, ⟨k, hk, rfl⟩, rfl⟩
          refine ⟨k, hk, ?_⟩
          rw [coeff_ramifyNilsson, ← C_mul_eq_smul,
            order_mul (C_ne_zero (pow_ne_zero k (inv_ne_zero hq0)))
              (fun h0 ↦ (Polynomial.mem_support_iff.mp hk)
                ((ramifyComplexHahn q).injective (by simpa using h0))),
            order_C, zero_add, order_ramifyComplexHahn]
      have hmin := (Monotone.map_finset_min' (OrderHomClass.mono (ramifyLexComplex q))
        (hne.image (fun k ↦ (P.coeff k).order))).symm
      convert hmin using 1
      simp only [himg]
    rw [nilssonValReal_def, hord, fst_ramifyLexComplex, nilssonValReal_def]

private def ramifyNegRat (q : ℕ+) : {r : ℚ // r < 0} ≃ {r : ℚ // r < 0} where
  toFun r := ⟨r.val / q, div_neg_of_neg_of_pos r.property (Nat.cast_pos.mpr q.pos)⟩
  invFun r := ⟨r.val * q, mul_neg_of_neg_of_pos r.property (Nat.cast_pos.mpr q.pos)⟩
  left_inv r := Subtype.ext (div_mul_cancel₀ r.val (Nat.cast_ne_zero.mpr q.ne_zero))
  right_inv r := Subtype.ext (mul_div_cancel_right₀ r.val (Nat.cast_ne_zero.mpr q.ne_zero))

/-- Additive automorphism of `IrregPoly` scaling negative rational exponents by `(q : ℚ)⁻¹`. -/
noncomputable def ramifyIrregPoly (q : ℕ+) : IrregPoly ≃+ IrregPoly :=
  Finsupp.domCongr (ramifyNegRat q)

private lemma ramifyComplexHahn_irregPolyEulerDeriv (q : ℕ+) (Q : IrregPoly) :
    ratHahnToComplexHahn (irregPolyEulerDeriv (ramifyIrregPoly q Q)) =
      (q : ℂ)⁻¹ • ramifyComplexHahn q (ratHahnToComplexHahn (irregPolyEulerDeriv Q)) := by
  ext α
  rw [coeff_smul, coeff_ramifyComplexHahn_apply, smul_eq_mul]
  by_cases hα : α ∈ Set.range ratToLexComplex
  · rcases hα with ⟨r, rfl⟩
    have hsymm : (ramifyLexComplex q).symm (ratToLexComplex r) = ratToLexComplex (r * q) := by
      apply (ramifyLexComplex q).toEquiv.injective
      change ramifyLexComplex q ((ramifyLexComplex q).symm (ratToLexComplex r)) =
        ramifyLexComplex q (ratToLexComplex (r * q))
      rw [(ramifyLexComplex q).apply_symm_apply]
      ext
      · simp only [fst_ramifyLexComplex, fst_ratToLexComplex]
        push_cast
        have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.ne_zero
        field_simp [hq]
      · simp
    rw [hsymm, coeff_ratHahnToComplexHahn_ratToLexComplex,
      coeff_ratHahnToComplexHahn_ratToLexComplex, coeff_irregPolyEulerDeriv,
      coeff_irregPolyEulerDeriv]
    have hq_pos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr q.pos
    have hiff : r * q < 0 ↔ r < 0 :=
      ⟨fun h ↦ neg_of_mul_neg_left h (le_of_lt hq_pos),
       fun h ↦ mul_neg_of_neg_of_pos h hq_pos⟩
    by_cases hr : r < 0
    · have hrq : r * q < 0 := hiff.mpr hr
      simp only [hr, hrq, ↓reduceDIte]
      have hdom : (ramifyIrregPoly q Q) ⟨r, hr⟩ = Q ⟨r * q, hrq⟩ :=
        Finsupp.equivMapDomain_apply (ramifyNegRat q) Q ⟨r, hr⟩
      rw [hdom]
      push_cast
      have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.ne_zero
      field_simp [hq]
    · have hrq : ¬ r * q < 0 := fun h ↦ hr (hiff.mp h)
      simp [hr, hrq]
  · rw [coeff_ratHahnToComplexHahn_of_notMem_range _ hα]
    have hnot : (ramifyLexComplex q).symm α ∉ Set.range ratToLexComplex := by
      rintro ⟨r, hr⟩
      apply hα
      refine ⟨r / q, ?_⟩
      have h1 := congrArg (ramifyLexComplex q) hr
      rw [(ramifyLexComplex q).apply_symm_apply] at h1
      rw [← h1]
      ext
      · simp only [fst_ratToLexComplex, fst_ramifyLexComplex]
        push_cast
        ring
      · simp
    rw [coeff_ratHahnToComplexHahn_of_notMem_range _ hnot, mul_zero]

/-- Ramification `ℂ`-algebra automorphism `NilssonExpRing ≃ₐ[ℂ] NilssonExpRing` scaling
`LexComplex` exponents by `(q : ℝ)⁻¹`, `L` by `(q : ℂ)⁻¹`, and `IrregPoly` exponents by
`(q : ℚ)⁻¹`. -/
noncomputable def ramifyNilssonExp (q : ℕ+) : NilssonExpRing ≃ₐ[ℂ] NilssonExpRing :=
  (AddMonoidAlgebra.mapAlgEquiv ℂ IrregPoly (ramifyNilsson q)).trans
    (AddMonoidAlgebra.domCongr ℂ NilssonRing (ramifyIrregPoly q))

/-- `ramifyNilssonExp q` preserves homogeneity of elements `P * exp(Q)`. -/
@[simp] theorem ramifyNilssonExp_single (q : ℕ+) (Q : IrregPoly) (P : NilssonRing) :
    ramifyNilssonExp q (AddMonoidAlgebra.single Q P) =
      AddMonoidAlgebra.single (ramifyIrregPoly q Q) (ramifyNilsson q P) := by
  simp [ramifyNilssonExp, AddMonoidAlgebra.mapAlgEquiv, AddMonoidAlgebra.domCongr]

private lemma polynomial_C_smul_complex (c : ℂ) (f : ComplexHahn) :
    Polynomial.C (c • f) = c • Polynomial.C f := by
  ext k
  rw [AddMonoidAlgebra.coeff_smul_apply]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [Polynomial.coeff_C, hk]

/-- `ramifyNilssonExp q` intertwines `eulerDerivExp` with scaling by `(q : ℂ)⁻¹`. -/
theorem ramifyNilssonExp_eulerDerivExp (q : ℕ+) (x : NilssonExpRing) :
    eulerDerivExp (ramifyNilssonExp q x) =
      (q : ℂ)⁻¹ • ramifyNilssonExp q (eulerDerivExp x) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero =>
    have h0 : ramifyNilssonExp q 0 = 0 := map_zero (ramifyNilssonExp q).toRingEquiv
    rw [h0, map_zero, h0, smul_zero]
  | add x y hx hy => simp [hx, hy, smul_add]
  | single Q P =>
    rw [ramifyNilssonExp_single, eulerDerivExp_single, eulerDerivExp_single,
      ramifyNilssonExp_single, AddMonoidAlgebra.smul_single]
    congr 1
    rw [shiftedEulerOp, shiftedEulerOp, map_add, map_mul, ramifyNilsson_C,
      ramifyNilsson_eulerDerivNilsson, ramifyComplexHahn_irregPolyEulerDeriv,
      polynomial_C_smul_complex, Algebra.smul_mul_assoc, smul_add]

/-- On embedded Laurent series, `ramifyNilssonExp q` agrees with `LaurentSeries.ramifiedEmbedding`.
-/
theorem ramifyNilssonExp_laurentToExp (q : ℕ+) (f : LaurentSeries ℂ) :
    ramifyNilssonExp q (laurentToExp f) =
      ratHahnToExp (LaurentSeries.ramifiedEmbedding ℂ q f) := by
  rw [laurentToExp_apply, ramifyNilssonExp_single, map_zero, laurentToNilsson_apply,
    ramifyNilsson_C, ramifyComplexHahn_laurentToComplexHahn, ratHahnToExp_apply, nilssonToExp_apply]

/-- `ramifyNilssonExp q` is left-inverse to `LaurentSeries.expand ℂ q` on embedded Laurent series.
-/
theorem ramifyNilssonExp_laurentToExp_expand (q : ℕ+) (f : LaurentSeries ℂ) :
    ramifyNilssonExp q (laurentToExp (LaurentSeries.expand ℂ q f)) = laurentToExp f := by
  rw [ramifyNilssonExp_laurentToExp]
  have hexp : LaurentSeries.ramifiedEmbedding ℂ q (LaurentSeries.expand ℂ q f) =
      LaurentSeries.ramifiedEmbedding ℂ 1 f := by
    simpa using LaurentSeries.ramifiedEmbedding_expand (R := ℂ) 1 q f
  rw [hexp, ratHahnToExp_apply, ratHahnToComplexHahn_ramifiedEmbedding_one,
    laurentToExp_apply, laurentToNilsson_apply, nilssonToExp_apply]

/-- The inverse `(ramifyNilssonExp q).symm` sends `LaurentSeries.ramifiedEmbedding ℂ q f` back to
`laurentToExp f`. -/
theorem ramifyNilssonExp_symm_ramifiedEmbedding (q : ℕ+) (f : LaurentSeries ℂ) :
    (ramifyNilssonExp q).symm (ratHahnToExp (LaurentSeries.ramifiedEmbedding ℂ q f)) =
      laurentToExp f := by
  apply (ramifyNilssonExp q).injective
  rw [AlgEquiv.apply_symm_apply, ramifyNilssonExp_laurentToExp]

end PaperLib.HahnSeries
