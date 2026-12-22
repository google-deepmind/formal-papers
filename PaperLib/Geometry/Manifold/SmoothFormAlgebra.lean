/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.DifferentialGraded.Commutative
public import TauCeti.Geometry.Manifold.DeRham.DegreeZero
public import TauCeti.LinearAlgebra.Graded.ExtendByZero
public import TauCeti.RingTheory.GradedAlgebra.DirectSum

import TauCeti.Algebra.Ring.NegOnePow
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc

/-!
# Commutative Differential Graded Algebra of Smooth Differential Forms

This module constructs the canonical commutative differential graded `ℝ`-algebra (CDGA) structure
on the direct sum `Manifold.SmoothFormAlgebra I M := ⨁ k : ℕ, SmoothForm I M ℝ k` of real-valued
smooth differential forms on any `C²` manifold with corners `M` modeled on `I`:

1. **Constant zero-forms and graded `ℝ`-algebra structure**: defines constant smooth `0`-forms
   `Manifold.SmoothFormAlgebra.constSmoothForm I M r` and equips `SmoothForm I M ℝ` with its
   `GradedMonoid.GMonoid`, `DirectSum.GRing`, and `DirectSum.GAlgebra ℝ` instances via the wedge
   product `SmoothForm.wedge` and constant `0`-form unit, together with homogeneous product and
   Koszul graded-commutativity formulas.
2. **Total exterior derivative**: lifts the degreewise exterior derivatives `mextDerivₗ I k` to a
   single `ℝ`-linear endomorphism `Manifold.SmoothFormAlgebra.extDeriv I M` of degree `+1`
   satisfying `extDeriv I M ∘ₗ extDeriv I M = 0`, vanishing on scalar `0`-forms, and satisfying
   the graded Leibniz rule on homogeneous differential forms.
3. **`ℤ`-grading and CDGA structure**: extends the `ℕ`-summand decomposition by zero in negative
   degrees (`Manifold.SmoothFormAlgebra.intGrading I M`) and establishes both
   `TauCeti.IsDGAlgebra` and `TauCeti.IsCommDGAlgebra` under standard Lean axioms, together with
   nontriviality on nonempty manifolds and nonvanishing of `extDeriv 𝓘(ℝ, ℝ) ℝ` on `ℝ`.

## Main definitions

* `Manifold.SmoothFormAlgebra`: direct-sum carrier `⨁ k : ℕ, SmoothForm I M ℝ k` of smooth
  differential forms.
* `Manifold.SmoothFormAlgebra.constSmoothForm`: constant smooth `0`-form taking a scalar value
  everywhere on `M`.
* `Manifold.SmoothFormAlgebra.gMul`, `Manifold.SmoothFormAlgebra.gOne`,
  `Manifold.SmoothFormAlgebra.gMonoid`, `Manifold.SmoothFormAlgebra.gRing`,
  `Manifold.SmoothFormAlgebra.gAlgebra`: graded `ℝ`-algebra instances via the wedge product.
* `Manifold.SmoothFormAlgebra.extDeriv`: total exterior derivative `Ω•(M) →ₗ[ℝ] Ω•(M)`.
* `Manifold.SmoothFormAlgebra.intGrading`, `Manifold.SmoothFormAlgebra.instIntGradedAlgebra`:
  `ℤ`-grading extending the `ℕ`-summand decomposition by zero in negative degrees.

## Main results

* `Manifold.SmoothFormAlgebra.of_mul_of`, `Manifold.SmoothFormAlgebra.of_mul_of_comm`:
  homogeneous wedge product and Koszul graded commutativity.
* `Manifold.SmoothFormAlgebra.extDeriv_lof`, `Manifold.SmoothFormAlgebra.extDeriv_of`,
  `Manifold.SmoothFormAlgebra.extDeriv_extDeriv_apply`,
  `Manifold.SmoothFormAlgebra.extDeriv_comp_self`,
  `Manifold.SmoothFormAlgebra.extDeriv_algebraMap`, `Manifold.SmoothFormAlgebra.extDeriv_one`,
  `Manifold.SmoothFormAlgebra.extDeriv_of_mul_of`: evaluation, `d ∘ₗ d = 0`, vanishing on
  scalars, and graded Leibniz rule for the total exterior derivative.
* `Manifold.SmoothFormAlgebra.instIsGradedCommutativeIntGrading`,
  `Manifold.SmoothFormAlgebra.isDGAlgebra`, `Manifold.SmoothFormAlgebra.isCommDGAlgebra`:
  commutative differential graded `ℝ`-algebra structure on `Manifold.SmoothFormAlgebra I M`.
* `Manifold.SmoothFormAlgebra.instNontrivial`, `Manifold.SmoothFormAlgebra.nontrivial_real`,
  `Manifold.SmoothFormAlgebra.extDeriv_real_ne_zero`: nontriviality and nonvanishing on `ℝ`.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in
  Mathematics 82, Springer, 1982, Chapter I.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 14.
* Kentaro Mikami, Tadayoshi Mizutani, Hajime Sato, *Poisson-like cohomologies associated with
  some Lie superalgebras*, arXiv:2306.17409 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open TauCeti
open scoped ContDiff DirectSum Manifold

namespace Manifold

section SmoothFormAlgebra

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]

variable (I M) in
/-- The graded algebra of smooth real-valued differential forms `⨁ k : ℕ, SmoothForm I M ℝ k`
on a manifold with corners `M`. -/
abbrev SmoothFormAlgebra := ⨁ k : ℕ, SmoothForm I M ℝ k

namespace SmoothFormAlgebra

/-! ### 1. Constant zero-forms and graded `ℝ`-algebra structure -/

variable (I M) in
/-- Constant smooth `0`-form on `M` taking the value `r : ℝ` everywhere. -/
def constSmoothForm (r : ℝ) : SmoothForm I M ℝ 0 :=
  ((closedFormsZeroEquiv I M).symm (LocallyConstant.const M r)).val

/-- Unapplied definition of `constSmoothForm` via `closedFormsZeroEquiv`. -/
theorem constSmoothForm_def (r : ℝ) :
    constSmoothForm I M r = ((closedFormsZeroEquiv I M).symm (LocallyConstant.const M r)).val := by
  rfl

@[simp, grind =]
theorem constSmoothForm_apply (r : ℝ) (x : M) (v : Fin 0 → TangentSpace I x) :
    (constSmoothForm I M r).val x v = r := by
  rw [constSmoothForm, coe_closedFormsZeroEquiv_symm_apply]
  exact RoughForm.ofFunction_apply (fun _ ↦ r) x v

@[simp]
theorem constSmoothForm_zero : constSmoothForm I M 0 = 0 := by
  ext x v; simp

@[simp]
theorem constSmoothForm_add (r s : ℝ) :
    constSmoothForm I M (r + s) = constSmoothForm I M r + constSmoothForm I M s := by
  ext x v; simp

@[simp]
theorem constSmoothForm_neg (r : ℝ) :
    constSmoothForm I M (-r) = -constSmoothForm I M r := by
  ext x v; simp

@[simp]
theorem constSmoothForm_sub (r s : ℝ) :
    constSmoothForm I M (r - s) = constSmoothForm I M r - constSmoothForm I M s := by
  ext x v; simp

/-- Every constant smooth `0`-form is closed. -/
theorem constSmoothForm_mem_closedForms (r : ℝ) :
    constSmoothForm I M r ∈ closedForms I M 0 :=
  ((closedFormsZeroEquiv I M).symm (LocallyConstant.const M r)).property

@[simp]
theorem mextDerivₗ_constSmoothForm (r : ℝ) :
    mextDerivₗ I (F := ℝ) 0 (constSmoothForm I M r) = 0 :=
  (mem_closedForms_iff_mextDerivₗ_eq_zero I (constSmoothForm I M r)).mp
    (constSmoothForm_mem_closedForms r)

/-- Graded multiplication on smooth differential forms given by the wedge product. -/
scoped instance gMul : GradedMonoid.GMul (SmoothForm I M ℝ) where
  mul a b := SmoothForm.wedge a b

/-- Graded multiplicative identity on smooth differential forms given by the constant `0`-form
taking the value `1`. -/
scoped instance gOne : GradedMonoid.GOne (SmoothForm I M ℝ) where
  one := constSmoothForm I M 1

@[scoped simp]
theorem gMul_mul {k l : ℕ} (a : SmoothForm I M ℝ k) (b : SmoothForm I M ℝ l) :
    GradedMonoid.GMul.mul a b = SmoothForm.wedge a b := rfl

@[scoped simp]
theorem gOne_one :
    (GradedMonoid.GOne.one : SmoothForm I M ℝ 0) = constSmoothForm I M 1 := rfl

private theorem sigma_eq_of_apply {a b : ℕ} (h : a = b)
    (φ : SmoothForm I M ℝ a) (ψ : SmoothForm I M ℝ b)
    (hφ : ∀ x (v : Fin a → TangentSpace I x),
      φ.val x v = ψ.val x (v ∘ Fin.cast h.symm)) :
    (GradedMonoid.mk a φ : GradedMonoid (SmoothForm I M ℝ)) = GradedMonoid.mk b ψ := by
  subst b
  exact congrArg (GradedMonoid.mk a) (Subtype.ext <| funext fun x ↦ by ext v; simpa using hφ x v)

private theorem gradedMonoid_mk_cast {a b : ℕ} (h : a = b) (η : SmoothForm I M ℝ a) :
    (GradedMonoid.mk b (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) h η) :
      GradedMonoid (SmoothForm I M ℝ)) = GradedMonoid.mk a η := by
  subst b
  rfl

/-- Graded monoid structure on smooth differential forms under the wedge product. -/
scoped instance gMonoid : GradedMonoid.GMonoid (SmoothForm I M ℝ) where
  one_mul a := by
    change GradedMonoid.mk (0 + a.1) (SmoothForm.wedge (constSmoothForm I M 1) a.2) =
      GradedMonoid.mk a.1 a.2
    refine sigma_eq_of_apply (Nat.zero_add a.1) _ _ fun x v ↦ ?_
    rw [SmoothForm.wedge_comm (constSmoothForm I M 1) a.2 x v]
    simp [SmoothForm.wedge_apply_zero_right]
  mul_one a := by
    change GradedMonoid.mk (a.1 + 0) (SmoothForm.wedge a.2 (constSmoothForm I M 1)) =
      GradedMonoid.mk a.1 a.2
    refine sigma_eq_of_apply (Nat.add_zero a.1) _ _ fun x v ↦ ?_
    simp [SmoothForm.wedge_apply_zero_right]
  mul_assoc a b c := by
    change GradedMonoid.mk (a.1 + b.1 + c.1)
      (SmoothForm.wedge (SmoothForm.wedge a.2 b.2) c.2) =
      GradedMonoid.mk (a.1 + (b.1 + c.1))
        (SmoothForm.wedge a.2 (SmoothForm.wedge b.2 c.2))
    exact sigma_eq_of_apply (Nat.add_assoc a.1 b.1 c.1) _ _
      (SmoothForm.wedge_assoc_apply a.2 b.2 c.2)

/-- Graded ring structure on smooth differential forms. -/
scoped instance gRing : DirectSum.GRing (SmoothForm I M ℝ) where
  toGMonoid := gMonoid
  mul_zero a := by
    change SmoothForm.wedge a 0 = 0
    simp
  zero_mul b := by
    change SmoothForm.wedge 0 b = 0
    simp
  mul_add a b c := map_add (SmoothForm.wedge a) b c
  add_mul a b c := LinearMap.map_add₂ SmoothForm.wedge a b c
  natCast n := constSmoothForm I M n
  natCast_zero := by simp
  natCast_succ n := by simp [constSmoothForm_add, gOne_one]
  intCast n := constSmoothForm I M n
  intCast_ofNat _ := rfl
  intCast_negSucc_ofNat n := by simp [Int.cast_negSucc]

/-- Graded `ℝ`-algebra structure on smooth differential forms with scalars acting as constant
`0`-forms. -/
scoped instance gAlgebra : DirectSum.GAlgebra ℝ (SmoothForm I M ℝ) where
  toFun :=
    { toFun := constSmoothForm I M
      map_zero' := constSmoothForm_zero
      map_add' := constSmoothForm_add }
  map_one := rfl
  map_mul r s := by
    refine congrArg (GradedMonoid.mk 0) ?_
    ext x v
    change (constSmoothForm I M (r * s)).val x v =
      (SmoothForm.wedge (constSmoothForm I M r) (constSmoothForm I M s)).val x v
    rw [SmoothForm.wedge_apply_zero_right, constSmoothForm_apply, constSmoothForm_apply,
      constSmoothForm_apply]
  commutes r a := by
    change GradedMonoid.mk (0 + a.1) (SmoothForm.wedge (constSmoothForm I M r) a.2) =
      GradedMonoid.mk (a.1 + 0) (SmoothForm.wedge a.2 (constSmoothForm I M r))
    refine sigma_eq_of_apply (Nat.zero_add a.1) _ _ fun x v ↦ ?_
    rw [SmoothForm.wedge_comm (constSmoothForm I M r) a.2 x v]
    simp [SmoothForm.wedge_apply_zero_right]
  smul_def r a := by
    change GradedMonoid.mk a.1 (r • a.2) =
      GradedMonoid.mk (0 + a.1) (SmoothForm.wedge (constSmoothForm I M r) a.2)
    refine sigma_eq_of_apply (Nat.zero_add a.1).symm _ _ fun x v ↦ ?_
    change r * (a.2.val x v) =
      (SmoothForm.wedge (constSmoothForm I M r) a.2).val x (v ∘ Fin.cast (Nat.zero_add a.1))
    rw [SmoothForm.wedge_comm (constSmoothForm I M r) a.2 x (v ∘ Fin.cast (Nat.zero_add a.1)),
      SmoothForm.wedge_apply_zero_right, constSmoothForm_apply]
    simp only [zero_mul, pow_zero, one_smul, mul_comm r]
    congr 2

@[scoped simp]
theorem gAlgebra_toFun (r : ℝ) :
    DirectSum.GAlgebra.toFun (A := SmoothForm I M ℝ) r = constSmoothForm I M r :=
  rfl

/-- Multiplication of homogeneous generators in `SmoothFormAlgebra I M` is the wedge product. -/
theorem of_mul_of {k l : ℕ} (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ l) :
    DirectSum.of (SmoothForm I M ℝ) k φ * DirectSum.of (SmoothForm I M ℝ) l ψ =
      DirectSum.of (SmoothForm I M ℝ) (k + l) (SmoothForm.wedge φ ψ) := by
  rw [DirectSum.of_mul_of, gMul_mul]

/-- Homogeneous differential forms in `SmoothFormAlgebra I M` satisfy Koszul graded
commutativity `φ ∧ ψ = (-1)^(k * l) • (ψ ∧ φ)`. -/
theorem of_mul_of_comm {k l : ℕ} (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ l) :
    DirectSum.of (SmoothForm I M ℝ) k φ * DirectSum.of (SmoothForm I M ℝ) l ψ =
      (-1 : ℝ) ^ (k * l) •
        (DirectSum.of (SmoothForm I M ℝ) l ψ * DirectSum.of (SmoothForm I M ℝ) k φ) := by
  rw [of_mul_of, of_mul_of, ← DirectSum.of_smul]
  exact DirectSum.of_eq_of_gradedMonoid_eq <|
    sigma_eq_of_apply (Nat.add_comm k l) _ _ fun x v ↦ by
      have hc := SmoothForm.wedge_comm φ ψ x v
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_apply]
      exact hc

/-! ### 2. Total exterior derivative -/

variable (I M) in
/-- Total exterior derivative on `SmoothFormAlgebra I M`, mapping `SmoothForm I M ℝ k` into
`SmoothForm I M ℝ (k + 1)`. -/
def extDeriv : SmoothFormAlgebra I M →ₗ[ℝ] SmoothFormAlgebra I M :=
  DirectSum.toModule ℝ ℕ (SmoothFormAlgebra I M) fun k ↦
    (DirectSum.lof ℝ ℕ (SmoothForm I M ℝ) (k + 1)) ∘ₗ (mextDerivₗ I (F := ℝ) k)

/-- Unapplied definition of `extDeriv` via `DirectSum.toModule`. -/
theorem extDeriv_def :
    extDeriv I M = DirectSum.toModule ℝ ℕ (SmoothFormAlgebra I M) fun k ↦
      (DirectSum.lof ℝ ℕ (SmoothForm I M ℝ) (k + 1)) ∘ₗ (mextDerivₗ I (F := ℝ) k) := by
  rfl

@[simp, grind =]
theorem extDeriv_lof (k : ℕ) (φ : SmoothForm I M ℝ k) :
    extDeriv I M (DirectSum.lof ℝ ℕ (SmoothForm I M ℝ) k φ) =
      DirectSum.lof ℝ ℕ (SmoothForm I M ℝ) (k + 1) (mextDerivₗ I (F := ℝ) k φ) := by
  simp [extDeriv]

@[simp, grind =]
theorem extDeriv_of (k : ℕ) (φ : SmoothForm I M ℝ k) :
    extDeriv I M (DirectSum.of (SmoothForm I M ℝ) k φ) =
      DirectSum.of (SmoothForm I M ℝ) (k + 1) (mextDerivₗ I (F := ℝ) k φ) := by
  rw [← DirectSum.lof_eq_of ℝ ℕ (SmoothForm I M ℝ) k φ, extDeriv_lof, DirectSum.lof_eq_of]

/-- Applying `extDeriv I M` twice to any element of `SmoothFormAlgebra I M` yields `0`. -/
@[simp]
theorem extDeriv_extDeriv_apply (x : SmoothFormAlgebra I M) :
    extDeriv I M (extDeriv I M x) = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of k φ =>
    rw [extDeriv_of, extDeriv_of]
    have h2 : mextDerivₗ I (F := ℝ) (k + 1) (mextDerivₗ I (F := ℝ) k φ) = 0 :=
      LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I (F := ℝ) k) φ
    rw [h2, map_zero]
  | add u v hu hv => simp only [map_add, hu, hv, add_zero]

variable (I M) in
/-- The total exterior derivative squares to zero as an `ℝ`-linear map: `d ∘ₗ d = 0`. -/
@[simp]
theorem extDeriv_comp_self : extDeriv I M ∘ₗ extDeriv I M = 0 :=
  LinearMap.ext extDeriv_extDeriv_apply

/-- The total exterior derivative vanishes on scalar `0`-forms `algebraMap ℝ _ r`. -/
@[simp]
theorem extDeriv_algebraMap (r : ℝ) :
    extDeriv I M (algebraMap ℝ (SmoothFormAlgebra I M) r) = 0 := by
  rw [DirectSum.algebraMap_apply, gAlgebra_toFun, extDeriv_of, mextDerivₗ_constSmoothForm,
    map_zero]

/-- The total exterior derivative vanishes on the multiplicative identity `1`. -/
@[simp]
theorem extDeriv_one : extDeriv I M 1 = 0 := by
  rw [← map_one (algebraMap ℝ (SmoothFormAlgebra I M)), extDeriv_algebraMap]

/-- Graded Leibniz rule for `extDeriv I M` on homogeneous differential forms. -/
theorem extDeriv_of_mul_of {k l : ℕ} (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ l) :
    extDeriv I M (DirectSum.of (SmoothForm I M ℝ) k φ * DirectSum.of (SmoothForm I M ℝ) l ψ) =
      extDeriv I M (DirectSum.of (SmoothForm I M ℝ) k φ) * DirectSum.of (SmoothForm I M ℝ) l ψ +
        (-1 : ℝ) ^ k •
          (DirectSum.of (SmoothForm I M ℝ) k φ *
            extDeriv I M (DirectSum.of (SmoothForm I M ℝ) l ψ)) := by
  rw [of_mul_of, extDeriv_of, extDeriv_of, extDeriv_of, of_mul_of, of_mul_of,
    SmoothForm.mextDerivₗ_wedge φ ψ, map_add, DirectSum.of_smul]
  congr 1
  exact DirectSum.of_eq_of_gradedMonoid_eq (gradedMonoid_mk_cast _ _)

/-! ### 3. `ℤ`-grading and CDGA structure -/

variable (I M) in
/-- The `ℤ`-grading of `SmoothFormAlgebra I M` obtained by extending the natural-number form
summands by zero in negative degrees. -/
@[expose] def intGrading : ℤ → Submodule ℝ (SmoothFormAlgebra I M) :=
  TauCeti.Graded.extendByZero (DirectSum.summand ℝ (SmoothForm I M ℝ))

/-- Unapplied definition of `intGrading` via `TauCeti.Graded.extendByZero`. -/
theorem intGrading_def :
    intGrading I M = TauCeti.Graded.extendByZero (DirectSum.summand ℝ (SmoothForm I M ℝ)) :=
  rfl

/-- `ℤ`-graded `ℝ`-algebra instance on `SmoothFormAlgebra I M`. -/
@[instance_reducible]
scoped instance instIntGradedAlgebra : GradedAlgebra (intGrading I M) :=
  TauCeti.Graded.gradedAlgebraExtendByZero (DirectSum.summand ℝ (SmoothForm I M ℝ))

@[simp]
theorem intGrading_natCast (k : ℕ) :
    intGrading I M k = DirectSum.summand ℝ (SmoothForm I M ℝ) k :=
  TauCeti.Graded.extendByZero_natCast _ k

/-- Negative-degree components of `intGrading I M` are trivial. -/
theorem intGrading_of_neg {p : ℤ} (hp : p < 0) : intGrading I M p = ⊥ :=
  TauCeti.Graded.extendByZero_of_neg _ hp

/-- Every homogeneous `k`-form embeds into degree `(k : ℤ)` of `intGrading I M`. -/
theorem of_mem_intGrading (k : ℕ) (φ : SmoothForm I M ℝ k) :
    DirectSum.of (SmoothForm I M ℝ) k φ ∈ intGrading I M k := by
  rw [intGrading_natCast]
  exact DirectSum.of_mem_summand (R := ℝ) k φ

/-- Every `DirectSum.lof` `k`-form embeds into degree `(k : ℤ)` of `intGrading I M`. -/
theorem lof_mem_intGrading (k : ℕ) (φ : SmoothForm I M ℝ k) :
    DirectSum.lof ℝ ℕ (SmoothForm I M ℝ) k φ ∈ intGrading I M k := by
  rw [DirectSum.lof_eq_of]
  exact of_mem_intGrading k φ

private lemma int_negOnePow_natCast_eq (k : ℕ) :
    (((k : ℤ).negOnePow : ℤ) : ℝ) = (-1 : ℝ) ^ k := by
  rw [Int.negOnePow_def, zpow_natCast]
  push_cast
  rfl

/-- `intGrading I M` equips `SmoothFormAlgebra I M` with a Koszul graded-commutative ring
structure. -/
scoped instance instIsGradedCommutativeIntGrading :
    TauCeti.IsGradedCommutative (intGrading I M) where
  mul_comm_koszul {p q a b} ha hb := by
    rcases lt_or_ge p 0 with hp | hp
    · rw [intGrading_of_neg hp, Submodule.mem_bot] at ha
      subst ha
      simp
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hp
      rcases lt_or_ge q 0 with hq | hq
      · rw [intGrading_of_neg hq, Submodule.mem_bot] at hb
        subst hb
        simp
      · obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le hq
        rw [intGrading_natCast, DirectSum.mem_summand] at ha hb
        obtain ⟨φ, rfl⟩ := ha
        obtain ⟨ψ, rfl⟩ := hb
        rw [of_mul_of_comm, Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, ← Nat.cast_mul,
          int_negOnePow_natCast_eq]

variable (I M) in
/-- `SmoothFormAlgebra I M` equipped with `intGrading I M` and `extDeriv I M` is a differential
graded `ℝ`-algebra. -/
theorem isDGAlgebra : TauCeti.IsDGAlgebra (intGrading I M) (extDeriv I M) where
  map_mem {p x} hx := by
    rcases lt_or_ge p 0 with hp | hp
    · rw [intGrading_of_neg hp, Submodule.mem_bot] at hx
      subst hx
      simp
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hp
      rw [intGrading_natCast, DirectSum.mem_summand] at hx
      obtain ⟨φ, rfl⟩ := hx
      rw [extDeriv_of, ← Nat.cast_succ]
      exact of_mem_intGrading (k + 1) (mextDerivₗ I (F := ℝ) k φ)
  sq_zero := extDeriv_extDeriv_apply
  leibniz {p x} hx y := by
    rcases lt_or_ge p 0 with hp | hp
    · rw [intGrading_of_neg hp, Submodule.mem_bot] at hx
      subst hx
      simp
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hp
      clear hp
      rw [intGrading_natCast, DirectSum.mem_summand] at hx
      obtain ⟨φ, rfl⟩ := hx
      induction y using DirectSum.induction_on with
      | zero => simp
      | of l ψ =>
        rw [extDeriv_of_mul_of, Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ,
          int_negOnePow_natCast_eq]
      | add u v hu hv =>
        rw [mul_add, map_add, hu, hv, map_add]
        rw [mul_add, mul_add, smul_add, add_add_add_comm]

variable (I M) in
/-- `SmoothFormAlgebra I M` with `intGrading I M` and `extDeriv I M` is a commutative differential
graded `ℝ`-algebra. -/
theorem isCommDGAlgebra : TauCeti.IsCommDGAlgebra (intGrading I M) (extDeriv I M) :=
  (isDGAlgebra I M).isCommDGAlgebra

/-! ### 4. Nontriviality and nonvanishing on `ℝ` -/

/-- On any nonempty `C²` manifold with corners `M`, `SmoothFormAlgebra I M` is nontrivial. -/
scoped instance instNontrivial [Nonempty M] : Nontrivial (SmoothFormAlgebra I M) := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
  have h0 : (1 : SmoothFormAlgebra I M) 0 = (0 : SmoothFormAlgebra I M) 0 :=
    congrArg (fun x : SmoothFormAlgebra I M ↦ x 0) h
  rw [DirectSum.one_def, DirectSum.of_eq_same, gOne_one, DirectSum.zero_apply] at h0
  have hx := congrArg (fun φ : SmoothForm I M ℝ 0 ↦ φ.val x₀ 0) h0
  simp at hx

/-- The algebra of smooth differential forms on `ℝ` is nontrivial. -/
theorem nontrivial_real : Nontrivial (SmoothFormAlgebra 𝓘(ℝ, ℝ) ℝ) :=
  inferInstance

/-- The total exterior derivative `extDeriv 𝓘(ℝ, ℝ) ℝ` on `ℝ` is nonzero. -/
theorem extDeriv_real_ne_zero : extDeriv 𝓘(ℝ, ℝ) ℝ ≠ 0 := by
  intro h0
  let φ : SmoothForm 𝓘(ℝ, ℝ) ℝ ℝ 0 :=
    ⟨RoughForm.ofFunction 𝓘(ℝ, ℝ) id,
      (isSmoothForm_ofFunction_iff.mpr contMDiff_id).mem_smoothBundleForms⟩
  have hd0 : extDeriv 𝓘(ℝ, ℝ) ℝ (DirectSum.of (SmoothForm 𝓘(ℝ, ℝ) ℝ ℝ) 0 φ) = 0 := by
    rw [h0, LinearMap.zero_apply]
  rw [extDeriv_of] at hd0
  have hm0 : mextDerivₗ 𝓘(ℝ, ℝ) (F := ℝ) 0 φ = 0 := by
    have h1 := congrArg (fun x : SmoothFormAlgebra 𝓘(ℝ, ℝ) ℝ ↦ x 1) hd0
    simpa only [DirectSum.of_eq_same, DirectSum.zero_apply] using h1
  have hclosed : φ ∈ closedForms 𝓘(ℝ, ℝ) ℝ 0 :=
    (mem_closedForms_iff_mextDerivₗ_eq_zero 𝓘(ℝ, ℝ) φ).mpr hm0
  have hloc : IsLocallyConstant (fun x : ℝ ↦ φ.val x 0) :=
    (mem_closedForms_zero_iff 𝓘(ℝ, ℝ) φ).mp hclosed
  have hid : (fun x : ℝ ↦ φ.val x 0) = id := by
    ext x
    exact RoughForm.ofFunction_apply id x 0
  rw [hid] at hloc
  have h01 : (id (0 : ℝ)) = id (1 : ℝ) := hloc.apply_eq_of_preconnectedSpace 0 1
  exact zero_ne_one h01

end SmoothFormAlgebra

end SmoothFormAlgebra

end Manifold
