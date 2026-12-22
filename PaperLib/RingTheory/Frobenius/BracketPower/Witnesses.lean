module

public import PaperLib.RingTheory.Frobenius.BracketPower.TightClosure

import Mathlib.Algebra.CharP.Subring
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion

/-!
# Separation Witnesses for Frobenius Closure and Tight Closure

This module constructs `[Nontrivial]` separation witnesses for the chain `I ≤ I^F ≤ I^*` in prime
characteristic:

- On the plane cusp subalgebra `(ZMod p)[X^2, X^3] ⊆ (ZMod p)[X]` for every prime `p`, `X^3` lies in
  the Frobenius closure of `(X^2)` but not in `(X^2)`, yielding `I < I^F`.
- On the Fermat cubic domain `(ZMod 7)[X_0, X_1, X_2] / (X_0^3 + X_1^3 - X_2^3)`, `X_2^2` lies in
  the tight closure of `J = (X_0, X_1)` but not in its Frobenius closure, yielding `J^F < J^*`.

## Main declarations

- `Ring.planeCuspSubalgebra`, `Ring.planeCuspSq`, `Ring.planeCuspCube`,
  `Ring.instNontrivialPlaneCuspSubalgebra`, `Ring.planeCuspCube_notMem_span_sq`,
  `Ring.planeCuspCube_mem_frobeniusClosure_span_sq`, `Ring.planeCuspIdeal_lt_frobeniusClosure`,
  `Ring.not_isFrobeniusClosed_planeCuspIdeal`.
- `Ring.fermatCubicSevenPoly`, `Ring.FermatCubicSeven`, `Ring.fermatCubicSevenVar`,
  `Ring.fermatCubicSevenIdeal`, `Ring.fermatCubicSevenZSq`, `Ring.isDomain_fermatCubicSeven`,
  `Ring.nontrivial_fermatCubicSeven`, `Ring.fermatCubicSevenZSq_mem_tightClosure`,
  `Ring.fermatCubicSevenZSq_notMem_frobeniusClosure`,
  `Ring.fermatCubicSeven_frobeniusClosure_lt_tightClosure`,
  `Ring.not_isTightlyClosed_fermatCubicSevenIdeal`.
-/

@[expose] public section

/-! ### 1. Plane cusp witness (`I < I^F`) -/

namespace Ring

section PlaneCusp

open Polynomial

/-- The plane cusp subalgebra `(ZMod p)[X^2, X^3] ⊆ (ZMod p)[X]` over `ZMod p`. -/
noncomputable def planeCuspSubalgebra (p : ℕ) : Subalgebra (ZMod p) (ZMod p)[X] :=
  Algebra.adjoin (ZMod p) {(X : (ZMod p)[X]) ^ 2, X ^ 3}

/-- Definitional formula for `Ring.planeCuspSubalgebra`. -/
theorem planeCuspSubalgebra_def (p : ℕ) :
    planeCuspSubalgebra p = Algebra.adjoin (ZMod p) {(X : (ZMod p)[X]) ^ 2, X ^ 3} := rfl

/-- The generator `t^2 = X^2` inside `Ring.planeCuspSubalgebra p`. -/
noncomputable def planeCuspSq (p : ℕ) : planeCuspSubalgebra p :=
  ⟨X ^ 2, Algebra.subset_adjoin (by simp)⟩

/-- Coercion formula for `Ring.planeCuspSq`. -/
@[simp] theorem planeCuspSq_def (p : ℕ) : (planeCuspSq p : (ZMod p)[X]) = X ^ 2 := rfl

/-- The element `t^3 = X^3` inside `Ring.planeCuspSubalgebra p`. -/
noncomputable def planeCuspCube (p : ℕ) : planeCuspSubalgebra p :=
  ⟨X ^ 3, Algebra.subset_adjoin (by simp)⟩

/-- Coercion formula for `Ring.planeCuspCube`. -/
@[simp] theorem planeCuspCube_def (p : ℕ) : (planeCuspCube p : (ZMod p)[X]) = X ^ 3 := rfl

/-- `Ring.planeCuspSubalgebra p` inherits characteristic `p` from `(ZMod p)[X]`. -/
scoped instance instCharPPlaneCuspSubalgebra (p : ℕ) : CharP (planeCuspSubalgebra p) p :=
  SubsemiringClass.charP_iff.mpr inferInstance

/-- For prime `p`, `Ring.planeCuspSubalgebra p` has exponential characteristic `p`. -/
scoped instance instExpCharPlaneCuspSubalgebra (p : ℕ) [Fact p.Prime] :
    ExpChar (planeCuspSubalgebra p) p := ExpChar.prime (Fact.out : p.Prime)

/-- For every prime `p`, `Ring.planeCuspSubalgebra p` is nontrivial. -/
scoped instance instNontrivialPlaneCuspSubalgebra (p : ℕ) [Fact p.Prime] :
    Nontrivial (planeCuspSubalgebra p) :=
  ⟨⟨0, 1, fun h ↦
    zero_ne_one (congrArg Subtype.val h : ((0 : planeCuspSubalgebra p) : (ZMod p)[X]) = 1)⟩⟩

private lemma coeff_one_eq_zero_of_mem_planeCusp {p : ℕ} {f : (ZMod p)[X]}
    (hf : f ∈ planeCuspSubalgebra p) : f.coeff 1 = 0 := by
  rw [planeCuspSubalgebra_def] at hf
  induction hf using Algebra.adjoin_induction with
  | mem g hg => rcases hg with rfl | rfl <;> simp [coeff_X_pow]
  | algebraMap c => simp [Polynomial.algebraMap_eq]
  | add _ _ _ _ ih₁ ih₂ => rw [coeff_add, ih₁, ih₂, add_zero]
  | mul _ _ _ _ ih₁ ih₂ =>
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero]
    simp [ih₁, ih₂]

private lemma pow_X_mem_planeCusp (p : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    (X : (ZMod p)[X]) ^ m ∈ planeCuspSubalgebra p := by
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℕ, m = 2 * a + 3 * b :=
    if hpar : m % 2 = 0 then ⟨m / 2, 0, by omega⟩ else ⟨(m - 3) / 2, 1, by omega⟩
  rw [pow_add, pow_mul, pow_mul]
  exact (planeCuspSubalgebra p).mul_mem
    ((planeCuspSubalgebra p).pow_mem (Algebra.subset_adjoin (by simp)) a)
    ((planeCuspSubalgebra p).pow_mem (Algebra.subset_adjoin (by simp)) b)

/-- On `(ZMod p)[X^2, X^3]`, `X^3` does not belong to `Ideal.span {X^2}`. -/
theorem planeCuspCube_notMem_span_sq (p : ℕ) [Fact p.Prime] :
    planeCuspCube p ∉ Ideal.span {planeCuspSq p} := by
  rw [Ideal.mem_span_singleton]
  rintro ⟨g, hg⟩
  have hval : (X : (ZMod p)[X]) ^ 3 = X ^ 2 * (g : (ZMod p)[X]) := by
    have hcoe := congrArg Subtype.val hg
    rw [MulMemClass.coe_mul] at hcoe; exact hcoe
  have hc3 := congrArg (fun q : (ZMod p)[X] ↦ q.coeff 3) hval
  have h3_lhs : ((X : (ZMod p)[X]) ^ 3).coeff 3 = 1 := by simp [coeff_X_pow]
  have h3_rhs : (X ^ 2 * (g : (ZMod p)[X])).coeff 3 = (g : (ZMod p)[X]).coeff 1 := by
    simpa [mul_comm] using coeff_mul_X_pow (g : (ZMod p)[X]) 2 1
  rw [h3_lhs, h3_rhs, coeff_one_eq_zero_of_mem_planeCusp g.property] at hc3
  exact one_ne_zero hc3

/-- On `(ZMod p)[X^2, X^3]` for prime `p`, `X^3 ∈ (Ideal.span {X^2}).frobeniusClosure p`. -/
theorem planeCuspCube_mem_frobeniusClosure_span_sq (p : ℕ) [Fact p.Prime] :
    planeCuspCube p ∈ (Ideal.span {planeCuspSq p}).frobeniusClosure p := by
  rw [Ideal.mem_frobeniusClosure_iff]
  refine ⟨1, ?_⟩
  rw [pow_one, Ideal.frobeniusBracketPow_span_singleton, pow_one, Ideal.mem_span_singleton]
  refine ⟨⟨X ^ p, pow_X_mem_planeCusp p (Fact.out : p.Prime).two_le⟩, Subtype.ext ?_⟩
  change (X ^ 3 : (ZMod p)[X]) ^ p = (X ^ 2 : (ZMod p)[X]) ^ p * X ^ p; ring

/-- **Strict inclusion `I < I^F` on the plane cusp**: for every prime `p`,
`Ideal.span {X^2} < (Ideal.span {X^2}).frobeniusClosure p` in `(ZMod p)[X^2, X^3]`. -/
theorem planeCuspIdeal_lt_frobeniusClosure (p : ℕ) [Fact p.Prime] :
    Ideal.span {planeCuspSq p} < (Ideal.span {planeCuspSq p}).frobeniusClosure p :=
  lt_of_le_not_ge ((Ideal.span {planeCuspSq p}).le_frobeniusClosure p) fun hle ↦
    planeCuspCube_notMem_span_sq p (hle (planeCuspCube_mem_frobeniusClosure_span_sq p))

/-- `Ideal.span {X^2}` in `(ZMod p)[X^2, X^3]` is not Frobenius closed. -/
theorem not_isFrobeniusClosed_planeCuspIdeal (p : ℕ) [Fact p.Prime] :
    ¬ (Ideal.span {planeCuspSq p}).IsFrobeniusClosed p :=
  (planeCuspIdeal_lt_frobeniusClosure p).ne'

end PlaneCusp

/-! ### 2. Fermat cubic witness (`J^F < J^*`) -/

section FermatCubicSeven

open MvPolynomial

private instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The defining polynomial `X_0^3 + X_1^3 - X_2^3` of the Fermat cubic over `ZMod 7`. -/
noncomputable def fermatCubicSevenPoly : MvPolynomial (Fin 3) (ZMod 7) :=
  X 0 ^ 3 + X 1 ^ 3 - X 2 ^ 3

/-- Definitional formula for `Ring.fermatCubicSevenPoly`. -/
theorem fermatCubicSevenPoly_def :
    fermatCubicSevenPoly = (X 0 ^ 3 + X 1 ^ 3 - X 2 ^ 3 : MvPolynomial (Fin 3) (ZMod 7)) := rfl

/-- Coordinate ring `S = (ZMod 7)[X_0, X_1, X_2] / (X_0^3 + X_1^3 - X_2^3)` of the Fermat cubic. -/
abbrev FermatCubicSeven : Type := MvPolynomial (Fin 3) (ZMod 7) ⧸ Ideal.span {fermatCubicSevenPoly}

/-- Residue class of the `i`-th variable in `Ring.FermatCubicSeven`. -/
noncomputable def fermatCubicSevenVar (i : Fin 3) : FermatCubicSeven :=
  Ideal.Quotient.mk (Ideal.span {fermatCubicSevenPoly}) (X i)

/-- Definitional formula for `Ring.fermatCubicSevenVar`. -/
theorem fermatCubicSevenVar_def (i : Fin 3) :
    fermatCubicSevenVar i = Ideal.Quotient.mk (Ideal.span {fermatCubicSevenPoly}) (X i) := rfl

/-- Parameter ideal `J = (X_0, X_1)` in `Ring.FermatCubicSeven`. -/
noncomputable def fermatCubicSevenIdeal : Ideal FermatCubicSeven :=
  Ideal.span {fermatCubicSevenVar 0, fermatCubicSevenVar 1}

/-- Definitional formula for `Ring.fermatCubicSevenIdeal`. -/
theorem fermatCubicSevenIdeal_def :
    fermatCubicSevenIdeal = Ideal.span {fermatCubicSevenVar 0, fermatCubicSevenVar 1} := rfl

/-- Witness element `w = Z^2 = (X_2)^2` in `Ring.FermatCubicSeven`. -/
noncomputable def fermatCubicSevenZSq : FermatCubicSeven := fermatCubicSevenVar 2 ^ 2

/-- Definitional formula for `Ring.fermatCubicSevenZSq`. -/
theorem fermatCubicSevenZSq_def : fermatCubicSevenZSq = fermatCubicSevenVar 2 ^ 2 := rfl

private abbrev Base7 := MvPolynomial (Fin 2) (ZMod 7)

private noncomputable def fermatCubicAdjoinPoly : Polynomial Base7 :=
  Polynomial.X ^ 3 - Polynomial.C (X 0 ^ 3 + X 1 ^ 3)

private lemma monic_fermatCubicAdjoinPoly : fermatCubicAdjoinPoly.Monic :=
  Polynomial.monic_X_pow_sub_C _ (by decide)

private lemma degree_fermatCubicAdjoinPoly : fermatCubicAdjoinPoly.degree = 3 :=
  Polynomial.degree_X_pow_sub_C (by decide) _

private noncomputable def shiftEquivSeven : Base7 ≃+* Base7 :=
  (AlgEquiv.ofAlgHom (aeval ![X 0 - X 1, X 1]) (aeval ![X 0 + X 1, X 1])
    (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)).toRingEquiv

private lemma shiftEquivSeven_sum_cubes :
    shiftEquivSeven (X 0 ^ 3 + X 1 ^ 3) = X 0 * (X 0 ^ 2 - 3 * X 0 * X 1 + 3 * X 1 ^ 2) := by
  change aeval ![X 0 - X 1, X 1] (X 0 ^ 3 + X 1 ^ 3 : Base7) = _
  simp only [map_add, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma irreducible_fermatCubicAdjoinPoly : Irreducible fermatCubicAdjoinPoly := by
  let ψ : Polynomial Base7 ≃+* Polynomial Base7 := Polynomial.mapEquiv shiftEquivSeven
  suffices Irreducible (ψ fermatCubicAdjoinPoly) from
    (MulEquiv.irreducible_iff ψ.toMulEquiv).mp this
  let c₀ : Base7 := X 0 * (X 0 ^ 2 - 3 * X 0 * X 1 + 3 * X 1 ^ 2)
  let g : Polynomial Base7 := Polynomial.X ^ 3 - Polynomial.C c₀
  have hψ : ψ fermatCubicAdjoinPoly = g := by
    change Polynomial.map shiftEquivSeven.toRingHom fermatCubicAdjoinPoly = g
    rw [fermatCubicAdjoinPoly, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C]
    exact congrArg (fun t ↦ Polynomial.X ^ 3 - Polynomial.C t) shiftEquivSeven_sum_cubes
  rw [hψ]
  let P : Ideal Base7 := Ideal.span {X (0 : Fin 2)}
  have hP : P.IsPrime := by
    have h1 : ({X (0 : Fin 2)} : Set Base7) = X '' ({0} : Set (Fin 2)) := by simp
    change (Ideal.span ({X (0 : Fin 2)} : Set Base7)).IsPrime
    exact h1 ▸ MvPolynomial.span_X_image_isPrime _
  have hg_monic : g.Monic := Polynomial.monic_X_pow_sub_C c₀ (by decide)
  have hg_deg : g.degree = 3 := Polynomial.degree_X_pow_sub_C (by decide) c₀
  refine Polynomial.irreducible_of_eisenstein_criterion hP ?_ ?_ ?_ ?_ hg_monic.isPrimitive
  · rw [hg_monic.leadingCoeff]; exact fun h1 ↦ hP.ne_top ((Ideal.eq_top_iff_one P).mpr h1)
  · intro n hn
    rw [hg_deg] at hn
    have hn3 : n < 3 := WithBot.coe_lt_coe.mp hn
    interval_cases n
    · change (Polynomial.X ^ 3 - Polynomial.C c₀).coeff 0 ∈ P
      simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, OfNat.zero_ne_ofNat, ↓reduceIte,
        Polynomial.coeff_C_zero, zero_sub, neg_mem_iff]
      exact Ideal.mul_mem_right _ P (Ideal.subset_span rfl)
    · change (Polynomial.X ^ 3 - Polynomial.C c₀).coeff 1 ∈ P; simp [Polynomial.coeff_X_pow]
    · change (Polynomial.X ^ 3 - Polynomial.C c₀).coeff 2 ∈ P; simp [Polynomial.coeff_X_pow]
  · rw [hg_deg]; decide
  · change (Polynomial.X ^ 3 - Polynomial.C c₀).coeff 0 ∉ P ^ 2
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, OfNat.zero_ne_ofNat, ↓reduceIte,
      Polynomial.coeff_C_zero, zero_sub, neg_mem_iff, P, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    rintro ⟨q, hq⟩
    have hq' : X 0 ^ 2 - 3 * X 0 * X 1 + 3 * X 1 ^ 2 = X 0 * q :=
      mul_left_cancel₀ (MvPolynomial.X_ne_zero (0 : Fin 2)) (by linear_combination hq)
    have hev' := congrArg (eval ![(0 : ZMod 7), 1]) hq'
    simp only [map_mul, map_sub, map_add, map_pow, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_ofNat, zero_mul] at hev'
    exact absurd hev' (by decide)

private noncomputable def fermatCubicToAdjoin :
    MvPolynomial (Fin 3) (ZMod 7) →+* AdjoinRoot fermatCubicAdjoinPoly :=
  eval₂Hom ((AdjoinRoot.of _).comp MvPolynomial.C)
    ![AdjoinRoot.of _ (X 0), AdjoinRoot.of _ (X 1), AdjoinRoot.root _]

private noncomputable def fermatCubicEquivAdjoinRoot :
    FermatCubicSeven ≃+* AdjoinRoot fermatCubicAdjoinPoly := by
  let I : Ideal (MvPolynomial (Fin 3) (ZMod 7)) := Ideal.span {fermatCubicSevenPoly}
  have hker : I ≤ RingHom.ker fermatCubicToAdjoin := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, fermatCubicSevenPoly_def]
    simp only [fermatCubicToAdjoin, eval₂Hom_X', map_sub, map_add, map_pow,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hroot : Polynomial.eval₂ (AdjoinRoot.of _) (AdjoinRoot.root _)
        (Polynomial.X ^ 3 - Polynomial.C (X 0 ^ 3 + X 1 ^ 3 : Base7)) = 0 :=
      AdjoinRoot.eval₂_root fermatCubicAdjoinPoly
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      sub_eq_zero, map_add, map_pow, map_pow] at hroot
    exact sub_eq_zero.mpr hroot.symm
  let invBase : Base7 →+* FermatCubicSeven :=
    (Ideal.Quotient.mk I).comp (rename (Fin.castSucc : Fin 2 → Fin 3)).toRingHom
  have hinv : Polynomial.eval₂ invBase (Ideal.Quotient.mk I (X 2)) fermatCubicAdjoinPoly = 0 := by
    change Polynomial.eval₂ invBase (Ideal.Quotient.mk I (X 2))
        (Polynomial.X ^ 3 - Polynomial.C _) = 0
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    simp only [invBase, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add,
      map_pow, rename_X]
    rw [Fin.castSucc_zero, Fin.castSucc_one, ← map_pow, ← map_pow, ← map_pow, ← map_add, ← map_sub,
      show (X 2 ^ 3 - (X 0 ^ 3 + X 1 ^ 3) : MvPolynomial (Fin 3) (ZMod 7)) = -fermatCubicSevenPoly
        by rw [fermatCubicSevenPoly_def]; ring]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (neg_mem (Ideal.subset_span rfl))
  let fwd := Ideal.Quotient.lift I fermatCubicToAdjoin hker
  let bwd := AdjoinRoot.lift invBase (Ideal.Quotient.mk I (X 2)) hinv
  refine RingEquiv.ofRingHom fwd bwd ?_ ?_
  · refine AdjoinRoot.ringHom_ext (MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun i ↦ ?_)) ?_
    · change fwd (bwd (AdjoinRoot.of _ (C c))) = _; rw [AdjoinRoot.lift_of]
      change fermatCubicToAdjoin (rename Fin.castSucc (C c)) = _; simp [fermatCubicToAdjoin]
    · change fwd (bwd (AdjoinRoot.of _ (X i))) = _; rw [AdjoinRoot.lift_of]
      change fermatCubicToAdjoin (rename Fin.castSucc (X i)) = _
      fin_cases i <;> simp [fermatCubicToAdjoin]
    · change fwd (bwd (AdjoinRoot.root _)) = _; rw [AdjoinRoot.lift_root]
      change fermatCubicToAdjoin (X 2) = _; simp [fermatCubicToAdjoin]
  · refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun i ↦ ?_))
    · change bwd (fermatCubicToAdjoin (C c)) = Ideal.Quotient.mk I (C c)
      simp [fermatCubicToAdjoin, bwd, invBase]
    · change bwd (fermatCubicToAdjoin (X i)) = Ideal.Quotient.mk I (X i)
      fin_cases i <;> simp [fermatCubicToAdjoin, bwd, invBase]

private lemma fermatCubicEquivAdjoinRoot_var_zero :
    fermatCubicEquivAdjoinRoot (fermatCubicSevenVar 0) = AdjoinRoot.of _ (X 0) := by
  change fermatCubicToAdjoin (X 0) = _; simp [fermatCubicToAdjoin]

private lemma fermatCubicEquivAdjoinRoot_var_one :
    fermatCubicEquivAdjoinRoot (fermatCubicSevenVar 1) = AdjoinRoot.of _ (X 1) := by
  change fermatCubicToAdjoin (X 1) = _; simp [fermatCubicToAdjoin]

private lemma fermatCubicEquivAdjoinRoot_var_two :
    fermatCubicEquivAdjoinRoot (fermatCubicSevenVar 2) = AdjoinRoot.root _ := by
  change fermatCubicToAdjoin (X 2) = _; simp [fermatCubicToAdjoin]

/-- `Ring.FermatCubicSeven` is an integral domain. -/
scoped instance isDomain_fermatCubicSeven : IsDomain FermatCubicSeven := by
  have hp : Prime fermatCubicAdjoinPoly :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp irreducible_fermatCubicAdjoinPoly
  have : IsDomain (AdjoinRoot fermatCubicAdjoinPoly) := AdjoinRoot.isDomain_of_prime hp
  exact fermatCubicEquivAdjoinRoot.toMulEquiv.isDomain _

/-- `Ring.FermatCubicSeven` is nontrivial. -/
theorem nontrivial_fermatCubicSeven : Nontrivial FermatCubicSeven := inferInstance

/-- `Ring.FermatCubicSeven` has characteristic `7`. -/
scoped instance instCharPFermatCubicSeven : CharP FermatCubicSeven 7 :=
  (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 7)).mpr
    (by rw [← map_natCast (Ideal.Quotient.mk _), CharP.cast_eq_zero, map_zero])

/-- `Ring.FermatCubicSeven` has exponential characteristic `7`. -/
scoped instance instExpCharFermatCubicSeven : ExpChar FermatCubicSeven 7 :=
  ExpChar.prime (by decide : Nat.Prime 7)

private lemma fermatCubicSeven_cube_eq :
    fermatCubicSevenVar 2 ^ 3 = fermatCubicSevenVar 0 ^ 3 + fermatCubicSevenVar 1 ^ 3 := by
  simp only [fermatCubicSevenVar_def, ← map_pow, ← map_add]
  exact (Ideal.Quotient.eq.mpr (Ideal.subset_span rfl)).symm

private lemma dvd_seven_pow_sub_one (e : ℕ) : 3 ∣ 7 ^ e - 1 := by
  induction e with
  | zero => decide
  | succ e ih =>
    rcases ih with ⟨k, hk⟩; have := Nat.one_le_pow e 7 (by decide); exact ⟨7 * k + 2, by omega⟩

private def mExpSeven (e : ℕ) : ℕ := (2 * 7 ^ e + 1) / 3

private lemma three_mul_mExpSeven_add_one (e : ℕ) : 3 * mExpSeven e + 1 = 2 * 7 ^ e + 2 := by
  rcases dvd_seven_pow_sub_one e with ⟨k, hk⟩; have := Nat.one_le_pow e 7 (by decide)
  rw [mExpSeven]; omega

/-- On `Ring.FermatCubicSeven`, `Z^2` belongs to the tight closure of `J = (X_0, X_1)`. -/
theorem fermatCubicSevenZSq_mem_tightClosure :
    fermatCubicSevenZSq ∈ fermatCubicSevenIdeal.tightClosure 7 := by
  rw [Ideal.mem_tightClosure_iff]
  refine ⟨fermatCubicSevenZSq, ?_, 0, fun e _ ↦ ?_⟩
  · rw [mem_minimalPrimeCompl_iff_ne_zero]
    intro hz0
    rw [fermatCubicSevenZSq_def, sq_eq_zero_iff] at hz0
    have hroot0 : AdjoinRoot.root fermatCubicAdjoinPoly = 0 := by
      rw [← fermatCubicEquivAdjoinRoot_var_two, hz0, map_zero]
    have hm := congrArg (fun q ↦ (AdjoinRoot.modByMonicHom monic_fermatCubicAdjoinPoly q).coeff 1)
      hroot0
    have h1_lhs : (AdjoinRoot.modByMonicHom monic_fermatCubicAdjoinPoly
        (AdjoinRoot.root fermatCubicAdjoinPoly)).coeff 1 = 1 := by
      change (AdjoinRoot.modByMonicHom monic_fermatCubicAdjoinPoly
        (AdjoinRoot.mk fermatCubicAdjoinPoly Polynomial.X)).coeff 1 = 1
      rw [AdjoinRoot.modByMonicHom_mk,
        (Polynomial.modByMonic_eq_self_iff monic_fermatCubicAdjoinPoly).mpr]
      · simp
      · rw [degree_fermatCubicAdjoinPoly, Polynomial.degree_X]; decide
    rw [map_zero, Polynomial.coeff_zero] at hm
    exact one_ne_zero (h1_lhs.symm.trans hm)
  · have hexp : fermatCubicSevenZSq * fermatCubicSevenZSq ^ 7 ^ e =
        fermatCubicSevenVar 2 *
          (fermatCubicSevenVar 0 ^ 3 + fermatCubicSevenVar 1 ^ 3) ^ mExpSeven e := by
      rw [fermatCubicSevenZSq_def, ← pow_mul, ← pow_add, add_comm 2 (2 * 7 ^ e),
        ← three_mul_mExpSeven_add_one e, pow_add, pow_one, mul_comm _ (fermatCubicSevenVar 2),
        pow_mul, fermatCubicSeven_cube_eq]
    have hbr : fermatCubicSevenIdeal.frobeniusBracketPow 7 e =
        Ideal.span {fermatCubicSevenVar 0 ^ 7 ^ e, fermatCubicSevenVar 1 ^ 7 ^ e} := by
      rw [fermatCubicSevenIdeal_def, Ideal.frobeniusBracketPow_span, Set.image_pair]
    rw [hexp, hbr, add_pow, Finset.mul_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hdom : 7 ^ e ≤ 3 * i ∨ 7 ^ e ≤ 3 * (mExpSeven e - i) := by
      have hm := three_mul_mExpSeven_add_one e; omega
    rcases hdom with hi | hi
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hi
      have h0pow : (fermatCubicSevenVar 0 ^ 3) ^ i =
          fermatCubicSevenVar 0 ^ 7 ^ e * fermatCubicSevenVar 0 ^ k := by
        rw [← pow_mul, hk, pow_add]
      have hterm : fermatCubicSevenVar 2 *
          ((fermatCubicSevenVar 0 ^ 3) ^ i * (fermatCubicSevenVar 1 ^ 3) ^ (mExpSeven e - i) *
            ↑((mExpSeven e).choose i)) =
          (fermatCubicSevenVar 2 * fermatCubicSevenVar 0 ^ k *
            (fermatCubicSevenVar 1 ^ 3) ^ (mExpSeven e - i) * ↑((mExpSeven e).choose i)) *
            fermatCubicSevenVar 0 ^ 7 ^ e := by rw [h0pow]; ring
      rw [hterm]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hi
      have h1pow : (fermatCubicSevenVar 1 ^ 3) ^ (mExpSeven e - i) =
          fermatCubicSevenVar 1 ^ 7 ^ e * fermatCubicSevenVar 1 ^ k := by
        rw [← pow_mul, hk, pow_add]
      have hterm : fermatCubicSevenVar 2 *
          ((fermatCubicSevenVar 0 ^ 3) ^ i * (fermatCubicSevenVar 1 ^ 3) ^ (mExpSeven e - i) *
            ↑((mExpSeven e).choose i)) =
          (fermatCubicSevenVar 2 * (fermatCubicSevenVar 0 ^ 3) ^ i * fermatCubicSevenVar 1 ^ k *
            ↑((mExpSeven e).choose i)) * fermatCubicSevenVar 1 ^ 7 ^ e := by rw [h1pow]; ring
      rw [hterm]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))

private def qExpSeven (e : ℕ) : ℕ := 2 * (7 ^ e - 1) / 3

private lemma qExpSeven_succ (e : ℕ) : qExpSeven (e + 1) = 7 * qExpSeven e + 4 := by
  rcases dvd_seven_pow_sub_one e with ⟨k, hk⟩; have := Nat.one_le_pow e 7 (by decide)
  rw [qExpSeven, qExpSeven, pow_succ]; omega

private lemma three_mul_qExpSeven_add_two (e : ℕ) : 3 * qExpSeven e + 2 = 2 * 7 ^ e := by
  induction e with | zero => rfl | succ e ih => rw [qExpSeven_succ, pow_succ]; omega

private lemma coeff_X_cube_add_one_pow_qExpSeven (e : ℕ) :
    ((Polynomial.X ^ 3 + 1 : Polynomial (ZMod 7)) ^ qExpSeven e).coeff (7 ^ e - 1) =
      (-1 : ZMod 7) ^ e := by
  induction e with
  | zero => simp [qExpSeven]
  | succ e ih =>
    let P : Polynomial (ZMod 7) := (Polynomial.X ^ 3 + 1) ^ qExpSeven e
    let Q : Polynomial (ZMod 7) := (Polynomial.X ^ 3 + 1) ^ 4
    have hfrob : frobenius (ZMod 7) 7 = RingHom.id (ZMod 7) := by ext x; simp
    have hpow : (Polynomial.X ^ 3 + 1 : Polynomial (ZMod 7)) ^ qExpSeven (e + 1) =
        Polynomial.expand (ZMod 7) 7 P * Q := by
      rw [qExpSeven_succ, pow_add, pow_mul', ← Polynomial.map_frobenius_expand 7 P, hfrob,
        Polynomial.map_id]
    have hidx : 7 ^ (e + 1) - 1 = 7 * (7 ^ e - 1) + 6 := by
      have h1 : 1 ≤ 7 ^ e := Nat.one_le_pow e 7 (by decide)
      rw [pow_succ]; omega
    have hQeq : Q = Polynomial.X ^ 12 + Polynomial.C 4 * Polynomial.X ^ 9 +
        Polynomial.C 6 * Polynomial.X ^ 6 + Polynomial.C 4 * Polynomial.X ^ 3 + 1 := by
      dsimp [Q]; simp only [Polynomial.C_ofNat]; ring
    rw [hpow, hidx, Polynomial.coeff_mul]
    have hsingle : ∑ x ∈ Finset.antidiagonal (7 * (7 ^ e - 1) + 6),
        (Polynomial.expand (ZMod 7) 7 P).coeff x.1 * Q.coeff x.2 =
        (Polynomial.expand (ZMod 7) 7 P).coeff (7 * (7 ^ e - 1)) * Q.coeff 6 := by
      refine Finset.sum_eq_single (7 * (7 ^ e - 1), 6) ?_ ?_
      · intro x hx hne
        rw [Finset.mem_antidiagonal] at hx
        by_cases hdvd : 7 ∣ x.1
        · rcases hdvd with ⟨k, hk⟩
          by_cases hx2 : x.2 ≤ 12
          · exfalso; exact hne (Prod.ext (by omega) (by omega))
          · have hdegQ : Q.natDegree ≤ 12 := by rw [hQeq]; compute_degree!
            rw [Q.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
        · rw [Polynomial.coeff_expand (by decide : 0 < 7),
            ite_eq_right_iff.mpr fun h ↦ (hdvd h).elim, zero_mul]
      · exact fun hnot ↦ (hnot (Finset.mem_antidiagonal.mpr rfl)).elim
    rw [hsingle, Polynomial.coeff_expand_mul' (by decide : 0 < 7), ih]
    have hQ6 : Q.coeff 6 = (-1 : ZMod 7) := by
      rw [hQeq]
      simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
        Polynomial.coeff_one]
      decide
    rw [hQ6, pow_succ]

private lemma sum_cubes_pow_qExpSeven_notMem_span_pow (e : ℕ) :
    ((X 0 ^ 3 + X 1 ^ 3 : Base7) ^ qExpSeven e) ∉
      Ideal.span ({X 0 ^ 7 ^ e, X 1 ^ 7 ^ e} : Set Base7) := by
  intro hmem
  let H : Base7 := (X 0 ^ 3 + X 1 ^ 3) ^ qExpSeven e
  have hspan : ({X 0 ^ 7 ^ e, X 1 ^ 7 ^ e} : Set Base7) =
      (fun s ↦ monomial s (1 : ZMod 7)) ''
        ({Finsupp.single 0 (7 ^ e), Finsupp.single 1 (7 ^ e)} : Set (Fin 2 →₀ ℕ)) := by
    ext f; simp [X_pow_eq_monomial]
  rw [hspan, MvPolynomial.mem_ideal_span_monomial_image] at hmem
  have hhom : H.IsHomogeneous (3 * qExpSeven e) := by
    have hbase : (X 0 ^ 3 + X 1 ^ 3 : Base7).IsHomogeneous 3 :=
      (isHomogeneous_X_pow (R := ZMod 7) (0 : Fin 2) 3).add
        (isHomogeneous_X_pow (R := ZMod 7) (1 : Fin 2) 3)
    simpa only [mul_comm 3 (qExpSeven e)] using hbase.pow (qExpSeven e)
  let φ : Base7 →ₐ[ZMod 7] Polynomial (ZMod 7) := aeval ![Polynomial.X, 1]
  have hφ : φ H = (Polynomial.X ^ 3 + 1 : Polynomial (ZMod 7)) ^ qExpSeven e := by simp [φ, H]
  have hcoeff0 : (φ H).coeff (7 ^ e - 1) = 0 := by
    conv_lhs => rw [H.as_sum]
    rw [map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hd_deg : d 0 + d 1 = 3 * qExpSeven e := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
        hhom (mem_support_iff.mp hd)
    have hd0_ne : d 0 ≠ 7 ^ e - 1 := by
      have h3q := three_mul_qExpSeven_add_two e
      have h1 : 1 ≤ 7 ^ e := Nat.one_le_pow e 7 (by decide)
      rcases hmem d hd with ⟨s, hs, hsd⟩
      rcases Set.mem_insert_iff.mp hs with rfl | hs1
      · have hle : 7 ^ e ≤ d 0 := by simpa using hsd 0
        omega
      · rw [Set.mem_singleton_iff] at hs1; subst hs1
        have hle : 7 ^ e ≤ d 1 := by simpa using hsd 1
        omega
    have hmon : φ (monomial d (H.coeff d)) = Polynomial.C (H.coeff d) * Polynomial.X ^ d 0 := by
      simp [φ, aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, Polynomial.algebraMap_eq]
    rw [hmon, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr fun h ↦ (hd0_ne h.symm).elim, mul_zero]
  have hcoeff_ne : (φ H).coeff (7 ^ e - 1) ≠ 0 := by
    rw [hφ, coeff_X_cube_add_one_pow_qExpSeven]; exact pow_ne_zero e (by decide)
  exact hcoeff_ne hcoeff0

private lemma modByMonicHom_root_pow_coeff_two (e : ℕ) :
    (AdjoinRoot.modByMonicHom monic_fermatCubicAdjoinPoly
      (AdjoinRoot.root fermatCubicAdjoinPoly ^ (2 * 7 ^ e))).coeff 2 =
      (X 0 ^ 3 + X 1 ^ 3 : Base7) ^ qExpSeven e := by
  have hroot3 : AdjoinRoot.root fermatCubicAdjoinPoly ^ 3 =
      AdjoinRoot.of fermatCubicAdjoinPoly (X 0 ^ 3 + X 1 ^ 3) := by
    have hr : Polynomial.eval₂ (AdjoinRoot.of fermatCubicAdjoinPoly)
        (AdjoinRoot.root fermatCubicAdjoinPoly)
        (Polynomial.X ^ 3 - Polynomial.C (X 0 ^ 3 + X 1 ^ 3 : Base7)) = 0 :=
      AdjoinRoot.eval₂_root fermatCubicAdjoinPoly
    rwa [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      sub_eq_zero] at hr
  let b : Base7 := (X 0 ^ 3 + X 1 ^ 3) ^ qExpSeven e
  have hpow : AdjoinRoot.root fermatCubicAdjoinPoly ^ (2 * 7 ^ e) =
      AdjoinRoot.mk fermatCubicAdjoinPoly (Polynomial.C b * Polynomial.X ^ 2) := by
    rw [← three_mul_qExpSeven_add_two e, pow_add, pow_mul, hroot3, ← map_pow]; rfl
  rw [hpow, AdjoinRoot.modByMonicHom_mk,
    (Polynomial.modByMonic_eq_self_iff monic_fermatCubicAdjoinPoly).mpr]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
  · rw [degree_fermatCubicAdjoinPoly]
    calc (Polynomial.C b * Polynomial.X ^ 2).degree
        ≤ (Polynomial.C b).degree + (Polynomial.X ^ 2 : Polynomial Base7).degree :=
          Polynomial.degree_mul_le _ _
      _ ≤ 0 + 2 := by
        gcongr; · exact Polynomial.degree_C_le
        · exact (Polynomial.degree_X_pow 2).le
      _ < 3 := by decide

/-- On `Ring.FermatCubicSeven`, `Z^2 ∉ fermatCubicSevenIdeal.frobeniusClosure 7`. -/
theorem fermatCubicSevenZSq_notMem_frobeniusClosure :
    fermatCubicSevenZSq ∉ fermatCubicSevenIdeal.frobeniusClosure 7 := by
  rw [Ideal.mem_frobeniusClosure_iff]
  rintro ⟨e, he⟩
  have hbr : fermatCubicSevenIdeal.frobeniusBracketPow 7 e =
      Ideal.span {fermatCubicSevenVar 0 ^ 7 ^ e, fermatCubicSevenVar 1 ^ 7 ^ e} := by
    rw [fermatCubicSevenIdeal_def, Ideal.frobeniusBracketPow_span, Set.image_pair]
  rw [hbr] at he
  let L : AdjoinRoot fermatCubicAdjoinPoly →ₗ[Base7] Base7 :=
    (Polynomial.lcoeff Base7 2).comp (AdjoinRoot.modByMonicHom monic_fermatCubicAdjoinPoly)
  have hmap_mem : fermatCubicEquivAdjoinRoot (fermatCubicSevenZSq ^ 7 ^ e) ∈
      Ideal.span {AdjoinRoot.of fermatCubicAdjoinPoly (X 0 ^ 7 ^ e),
        AdjoinRoot.of fermatCubicAdjoinPoly (X 1 ^ 7 ^ e)} := by
    have himg : Ideal.map fermatCubicEquivAdjoinRoot.toRingHom
        (Ideal.span {fermatCubicSevenVar 0 ^ 7 ^ e, fermatCubicSevenVar 1 ^ 7 ^ e}) =
        Ideal.span {AdjoinRoot.of fermatCubicAdjoinPoly (X 0 ^ 7 ^ e),
          AdjoinRoot.of fermatCubicAdjoinPoly (X 1 ^ 7 ^ e)} := by
      rw [Ideal.map_span, Set.image_pair]
      simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_pow,
        fermatCubicEquivAdjoinRoot_var_zero, fermatCubicEquivAdjoinRoot_var_one]
    exact himg ▸ Ideal.mem_map_of_mem _ he
  have hLz_mem : L (fermatCubicEquivAdjoinRoot (fermatCubicSevenZSq ^ 7 ^ e)) ∈
      Ideal.span ({X 0 ^ 7 ^ e, X 1 ^ 7 ^ e} : Set Base7) := by
    rw [Ideal.mem_span_pair] at hmap_mem ⊢
    rcases hmap_mem with ⟨u, v, huv⟩
    refine ⟨L u, L v, ?_⟩
    rw [← huv, map_add]
    have hu : u * AdjoinRoot.of fermatCubicAdjoinPoly (X 0 ^ 7 ^ e) =
        (X 0 ^ 7 ^ e : Base7) • u := by rw [Algebra.smul_def, mul_comm]; rfl
    have hv : v * AdjoinRoot.of fermatCubicAdjoinPoly (X 1 ^ 7 ^ e) =
        (X 1 ^ 7 ^ e : Base7) • v := by rw [Algebra.smul_def, mul_comm]; rfl
    rw [hu, hv, LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul, smul_eq_mul]; ring
  have hLz_eq : L (fermatCubicEquivAdjoinRoot (fermatCubicSevenZSq ^ 7 ^ e)) =
      (X 0 ^ 3 + X 1 ^ 3 : Base7) ^ qExpSeven e := by
    have hr_eq : fermatCubicEquivAdjoinRoot (fermatCubicSevenZSq ^ 7 ^ e) =
        AdjoinRoot.root fermatCubicAdjoinPoly ^ (2 * 7 ^ e) := by
      rw [fermatCubicSevenZSq_def, ← pow_mul, map_pow, fermatCubicEquivAdjoinRoot_var_two]
    exact hr_eq ▸ modByMonicHom_root_pow_coeff_two e
  exact sum_cubes_pow_qExpSeven_notMem_span_pow e (hLz_eq ▸ hLz_mem)

/-- **Strict inclusion `J^F < J^*` on the Fermat cubic at `p = 7`**: in `Ring.FermatCubicSeven`,
`fermatCubicSevenIdeal.frobeniusClosure 7 < fermatCubicSevenIdeal.tightClosure 7`. -/
theorem fermatCubicSeven_frobeniusClosure_lt_tightClosure :
    fermatCubicSevenIdeal.frobeniusClosure 7 < fermatCubicSevenIdeal.tightClosure 7 :=
  lt_of_le_not_ge (fermatCubicSevenIdeal.frobeniusClosure_le_tightClosure 7) fun hle ↦
    fermatCubicSevenZSq_notMem_frobeniusClosure (hle fermatCubicSevenZSq_mem_tightClosure)

/-- The parameter ideal `J = (X_0, X_1)` in `Ring.FermatCubicSeven` is not tightly closed. -/
theorem not_isTightlyClosed_fermatCubicSevenIdeal :
    ¬ fermatCubicSevenIdeal.IsTightlyClosed 7 := fun htc ↦
  fermatCubicSevenZSq_notMem_frobeniusClosure
    (fermatCubicSevenIdeal.le_frobeniusClosure 7 (htc ▸ fermatCubicSevenZSq_mem_tightClosure))

end FermatCubicSeven

end Ring
