/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import TauCeti.NumberTheory.BinaryQuadraticForm.PrimitiveReduced
public import TauCeti.NumberTheory.HurwitzClassNumber
import Mathlib.NumberTheory.NumberField.QuadraticField.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Antitranspose
import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.ClassNumber
import TauCeti.NumberTheory.Divisors
import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.ClassNumber
import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.CosetSum
import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.Hyperbolic
import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.Parabolic
import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.Trace
import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.UpperTriangular.Basic
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Character
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Values
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Character
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant
import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.OrderOfConductor
import TauCeti.NumberTheory.QuadraticOrder.Embedding
import TauCeti.NumberTheory.QuadraticOrder.NormOne

/-!
# Kronecker–Hurwitz Class Number Identities for Schoof's Theorem

This file establishes the arithmetic class-number identities needed for Schoof's finite-field
elliptic curve counting theorems (Schoof 1987, Theorems 4.6 and 4.9):

1. The weight-`0` **Kronecker–Hurwitz relation**: for every `n ≥ 1`,
   `∑_{t² ≤ 4 n} H(4 n - t²) = 2 σ₁(n) - ∑_{a d = n} min(a, d)`,
   derived by evaluating Popa–Zagier's explicit trace formula element on degree-`0` binary forms.
2. **Conductor relations** for the primitive Hurwitz weight `primHurwitz D` via Cox's class number
   formula for quadratic orders (`card_pic_intAddMulOrder_mul_index_eq`), yielding
   `H(p⁴ M) - p H(p² M) = H(p² M) - p H(M)` and `H(p² N) = p H(N)` at non-divisible traces.
3. Exact evaluation of `2 pʳ - ordHurwitzSum p r` for every prime `p` and exponent `r ≥ 1`:
   * for odd `r`: `2` if `p ≤ 3`, and `H(4 p)` if `p ≥ 5`;
   * for even `r ≥ 2`: `2` if `p ≤ 3`, and
     `(p - 1) / 6 + (2 / 3) (1 - (-3 / p)) + (1 / 2) (1 - (-4 / p))` if `p ≥ 5`.
-/

open scoped ArithmeticFunction.sigma MatrixGroups NumberField RightActions

namespace TauCeti

open Finset Matrix Polynomial

/-! ### 1. Kronecker–Hurwitz Relation via Popa–Zagier at Weight `0` -/

section KroneckerHurwitz

open TraceFormulaMatrixModule

private def flipFixedDet {n : ℤ} (A : TraceFormulaMatrix n) : TraceFormulaMatrix n :=
  ⟨A.val.antitranspose, by rw [Matrix.det_antitranspose, A.property]⟩

private def flipMat {n : ℤ} : TraceFormulaMatrixModule n → TraceFormulaMatrixModule n :=
  Quotient.lift (fun A ↦ mk (flipFixedDet A)) fun A B h ↦ by
    rcases h with rfl | rfl
    · rfl
    · refine (congrArg mk (Subtype.ext ?_ : flipFixedDet (-B) = -flipFixedDet B)).trans
        (mk_neg _)
      rw [TraceFormulaMatrix.val_neg]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [flipFixedDet]

private lemma flipMat_mk {n : ℤ} (A : TraceFormulaMatrix n) :
    flipMat (mk A) = mk (flipFixedDet A) :=
  lift_mk _ _ A

private lemma flipMat_flipMat {n : ℤ} (x : TraceFormulaMatrixModule n) :
    flipMat (flipMat x) = x := by
  induction x using TraceFormulaMatrixModule.induction with | h A =>
  rw [flipMat_mk, flipMat_mk]
  exact congrArg mk (Subtype.ext A.val.antitranspose_antitranspose)

private lemma flipMat_smul {n : ℤ} (g : SL(2, ℤ)) (x : TraceFormulaMatrixModule n) :
    flipMat (g • x) =
      flipMat x <• (Matrix.SpecialLinearGroup.antitranspose g : PSL(2, ℤ)) := by
  induction x using TraceFormulaMatrixModule.induction with | h A =>
  rw [smul_mk, flipMat_mk, flipMat_mk, op_smul_mk]
  refine congrArg mk (Subtype.ext ?_)
  rw [val_traceFormulaMatrixRight, inv_inv]
  simp [flipFixedDet, FixedDetMatrices.smul_coe, Matrix.antitranspose_mul]

private lemma flipMat_op_smul {n : ℤ} (x : TraceFormulaMatrixModule n) (γ : PSL(2, ℤ)) :
    ∃ g : SL(2, ℤ), flipMat (x <• γ) = g • flipMat x := by
  induction γ using QuotientGroup.induction_on with | H g =>
  refine ⟨Matrix.SpecialLinearGroup.antitranspose g, ?_⟩
  have h := flipMat_smul (Matrix.SpecialLinearGroup.antitranspose g) (flipMat x)
  rw [flipMat_flipMat, Matrix.SpecialLinearGroup.antitranspose_antitranspose] at h
  exact (congrArg flipMat h).symm.trans (flipMat_flipMat _)

private noncomputable def leftCosetEquivRightCoset (n : ℤ) :
    MulAction.orbitRel.Quotient SL(2, ℤ) (TraceFormulaMatrixModule n) ≃
      MulAction.orbitRel.Quotient PSL(2, ℤ)ᵐᵒᵖ (TraceFormulaMatrixModule n) where
  toFun := Quotient.lift
    (fun x ↦ Quotient.mk (MulAction.orbitRel PSL(2, ℤ)ᵐᵒᵖ _) (flipMat x)) fun x y h ↦ by
      obtain ⟨g, rfl⟩ := h
      exact Quotient.sound
        ⟨MulOpposite.op (Matrix.SpecialLinearGroup.antitranspose g : PSL(2, ℤ)),
          (flipMat_smul g y).symm⟩
  invFun := Quotient.lift
    (fun x ↦ Quotient.mk (MulAction.orbitRel SL(2, ℤ) _) (flipMat x)) fun x y h ↦ by
      obtain ⟨⟨γ⟩, rfl⟩ := h
      obtain ⟨g, hg⟩ := flipMat_op_smul y γ
      exact Quotient.sound ⟨g, hg.symm⟩
  left_inv q := Quotient.inductionOn q fun x ↦ by
    change Quotient.mk _ (flipMat (flipMat x)) = Quotient.mk _ x; rw [flipMat_flipMat]
  right_inv q := Quotient.inductionOn q fun x ↦ by
    change Quotient.mk _ (flipMat (flipMat x)) = Quotient.mk _ x; rw [flipMat_flipMat]

private lemma card_rightCoset_eq_sigma {n : ℕ} (_hn : 0 < n) :
    Nat.card (MulAction.orbitRel.Quotient PSL(2, ℤ)ᵐᵒᵖ (TraceFormulaMatrixModule (n : ℤ)))
      = ArithmeticFunction.sigma 1 n := by
  rw [← Nat.card_congr (leftCosetEquivRightCoset (n : ℤ)), card_orbitRel_quotient,
    Int.natAbs_natCast]

private lemma trace_periodAction_zero_popaZagierElement {n : ℕ} (hn : 0 < n) :
    LinearMap.trace ℚ (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ 0)
      (periodAction Even.zero (popaZagierElement ℚ (n : ℤ))) =
        -(ArithmeticFunction.sigma 1 n : ℚ) := by
  classical
  have hnZ : (n : ℤ) ≠ 0 := by omega
  have hsig_pos : 0 < ArithmeticFunction.sigma 1 n := by
    rw [ArithmeticFunction.sigma_apply]
    exact Finset.sum_pos (fun d hd ↦ by simpa using Nat.pos_of_mem_divisors hd)
      ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩
  have hfin : Finite (MulAction.orbitRel.Quotient PSL(2, ℤ)ᵐᵒᵖ
      (TraceFormulaMatrixModule (n : ℤ))) :=
    Nat.finite_of_card_ne_zero (by rw [card_rightCoset_eq_sigma hn]; exact hsig_pos.ne')
  let hft : Fintype (MulAction.orbitRel.Quotient PSL(2, ℤ)ᵐᵒᵖ
      (TraceFormulaMatrixModule (n : ℤ))) := Fintype.ofFinite _
  let qR : TraceFormulaMatrixModule (n : ℤ) →
      MulAction.orbitRel.Quotient PSL(2, ℤ)ᵐᵒᵖ (TraceFormulaMatrixModule (n : ℤ)) :=
    Quotient.mk (MulAction.orbitRel PSL(2, ℤ)ᵐᵒᵖ _)
  let s : Finset (TraceFormulaMatrix (n : ℤ)) :=
    (FixedDetMatrices.finite_setOf_abs_le (m := Fin 2) (n : ℤ) (2 * (n : ℤ))).toFinset
  have hs (A : TraceFormulaMatrix (n : ℤ)) (hA : (PopaZagier.weight A.val : ℚ) ≠ 0) :
      A ∈ s := by simpa [s] using abs_le_of_intCast_ne_zero (fun _ ↦ id) A hA
  have htr : LinearMap.trace ℚ (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ 0)
      (periodAction Even.zero (popaZagierElement ℚ (n : ℤ))) =
        (popaZagierElement ℚ (n : ℤ)).coeff.sum (fun _ c ↦ c) := by
    rw [popaZagierElement_eq_inv_smul_ofWeight, ofWeight_eq_sum hnZ _ _ _ s hs,
      map_smul, map_smul, smul_eq_mul, trace_periodAction_sum_eq_dickson_eval]
    have hd0 : ∀ a t : ℚ, Polynomial.eval t (Polynomial.dickson 2 a 0) = 1 := fun a t ↦ by
      rw [Polynomial.dickson_zero]; norm_num
    have hsum1 : ∑ A ∈ s, (PopaZagier.weight A.val : ℚ) *
        Polynomial.eval (A.val.trace : ℚ) (Polynomial.dickson 2 ((n : ℤ) : ℚ) 0) =
        ∑ A ∈ s, (PopaZagier.weight A.val : ℚ) :=
      Finset.sum_congr rfl fun A _ ↦ by rw [hd0, mul_one]
    rw [hsum1, MonoidAlgebra.coeff_smul, Finsupp.sum_smul_index (fun _ ↦ rfl),
      ← Finsupp.mul_sum]; congr 1
    have hcoeff_sum : ∀ t : Finset (TraceFormulaMatrix (n : ℤ)),
        (∑ A ∈ t, MonoidAlgebra.single (mk A) (PopaZagier.weight A.val : ℚ)).coeff.sum
          (fun _ c ↦ c) = ∑ A ∈ t, (PopaZagier.weight A.val : ℚ) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | @insert A t hA ih =>
        rw [Finset.sum_insert hA, Finset.sum_insert hA, MonoidAlgebra.coeff_add,
          Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), ih,
          MonoidAlgebra.coeff_single, Finsupp.sum_single_index rfl]
    exact (hcoeff_sum s).symm
  have hmd := Finsupp.sum_mapDomain_index (f := qR) (s := (popaZagierElement ℚ (n : ℤ)).coeff)
    (h := fun _ c ↦ c) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  rw [htr, ← hmd]
  have hsum : ((popaZagierElement ℚ (n : ℤ)).coeff.mapDomain qR).sum (fun _ c ↦ c) =
      ∑ K ∈ @Finset.univ _ hft, (popaZagierElement ℚ (n : ℤ)).coeff.mapDomain qR K := by
    rw [@Finsupp.sum_fintype _ _ _ _ _ hft _ _ (fun _ ↦ rfl)]
  rw [hsum]
  have hval (K) : (popaZagierElement ℚ (n : ℤ)).coeff.mapDomain qR K = -1 := by
    refine Quotient.inductionOn K fun x ↦ ?_
    exact mapDomain_orbitRel_mk_coeff_popaZagierElement (by norm_num) (by omega) x
  rw [Finset.sum_congr rfl fun K _ ↦ hval K, Finset.sum_const, @Finset.card_univ _ hft,
    ← @Nat.card_eq_fintype_card _ hft, card_rightCoset_eq_sigma hn, nsmul_eq_mul, mul_neg_one]

private noncomputable def fibreWt (t n : ℤ) : ℚ :=
  ∑ᶠ A : traceDetFiber (Fin 2) t n, (PopaZagier.weight A.val : ℚ)

private lemma fibreWt_cast (t n : ℤ) :
    fibreWt t n = (∑ᶠ A : traceDetFiber (Fin 2) t n, PopaZagier.weight A.val : ℤ) :=
  (map_finsum (Int.castAddHom ℚ) (PopaZagier.finite_support_weight_traceDetFiber t n)).symm

private lemma fibreWt_pair_of_sq_le (n : ℕ) (hn : 0 < n) (t : ℤ) (hD : t ^ 2 ≤ 4 * n) :
    fibreWt t n + fibreWt (-t) n = -24 * hurwitzClassNumber (4 * n - t ^ 2).toNat := by
  rcases hD.lt_or_eq with hD | hD
  · have : NeZero (4 * (n : ℤ) - t ^ 2).toNat := ⟨by omega⟩
    have heq : t ^ 2 - 4 * (n : ℤ) = -((4 * (n : ℤ) - t ^ 2).toNat : ℤ) := by omega
    rw [fibreWt, fibreWt,
      PopaZagier.finsum_weight_traceDetFiber_eq_neg_twelve_mul_hurwitzClassNumber heq,
      PopaZagier.finsum_weight_traceDetFiber_eq_neg_twelve_mul_hurwitzClassNumber (t := -t)
        (by nlinarith)]
    ring
  · have ht : t ≠ 0 := by rintro rfl; omega
    have hzero : 4 * (n : ℤ) - t ^ 2 = 0 := by omega
    rw [fibreWt_cast, fibreWt_cast,
      PopaZagier.finsum_weight_traceDetFiber_of_discrim_eq_zero (by omega),
      PopaZagier.finsum_weight_traceDetFiber_of_discrim_eq_zero (by nlinarith), hzero]
    by_cases htpos : 0 < t
    · simp only [htpos, ite_true, Int.toNat_zero, hurwitzClassNumber_zero,
        ite_eq_right (by omega : ¬0 < -t)]
      norm_num
    · simp only [htpos, ite_false, Int.toNat_zero, hurwitzClassNumber_zero,
        ite_eq_left (by omega : 0 < -t)]
      norm_num

private lemma fibreWt_pair_of_factorPair (n : ℕ) (hn : 0 < n) (p : ℕ × ℕ)
    (hp : p ∈ n.divisorsAntidiagonal) (hlt : p.1 < p.2) :
    fibreWt ((p.1 : ℤ) + p.2) n + fibreWt (-((p.1 : ℤ) + p.2)) n =
      12 * ((p.2 : ℚ) - p.1) := by
  have hnp : (0 : ℤ) < n := by exact_mod_cast hn
  have ha := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hp)
  have hmul : (p.1 : ℤ) * p.2 = n := by exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hp).1
  have hspos : (0 : ℤ) < (p.1 : ℤ) + p.2 := by omega
  have hdisc : ((p.1 : ℤ) + p.2) ^ 2 - 4 * n = ((p.2 : ℤ) - p.1) ^ 2 := by nlinarith
  rw [fibreWt_cast, fibreWt_cast,
    PopaZagier.finsum_weight_traceDetFiber_of_discrim_eq_sq hnp (by omega) hdisc,
    PopaZagier.finsum_weight_traceDetFiber_of_discrim_eq_sq hnp (by omega)
      (u := (p.2 : ℤ) - p.1) (t := -((p.1 : ℤ) + p.2)) (by nlinarith)]
  simp [hspos]

private lemma fibreWt_pair (n : ℕ) (hn : 0 < n) (t : ℤ) :
    fibreWt t n + fibreWt (-t) n =
      -24 * (if t ^ 2 ≤ 4 * n then hurwitzClassNumber (4 * n - t ^ 2).toNat else 0) +
      12 * ∑ p ∈ n.divisorsAntidiagonal with p.1 < p.2,
        if t = (p.1 : ℤ) + p.2 ∨ -t = (p.1 : ℤ) + p.2 then (p.2 : ℚ) - p.1 else 0 := by
  classical
  set s := n.divisorsAntidiagonal.filter (fun p ↦ p.1 < p.2)
  by_cases hD : t ^ 2 ≤ 4 * n
  · have hz : ∑ p ∈ s, (if t = (p.1 : ℤ) + p.2 ∨ -t = (p.1 : ℤ) + p.2 then
        (p.2 : ℚ) - p.1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      obtain ⟨hpmem, hlt⟩ := Finset.mem_filter.mp hp
      have hmul : (p.1 : ℤ) * p.2 = n := by
        exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hpmem).1
      refine ite_eq_right fun ht ↦ ?_
      have hdiff : (0 : ℤ) < (p.2 : ℤ) - p.1 := by omega
      rcases ht with ht | ht <;> nlinarith [sq_pos_of_pos hdiff]
    rw [hz, ite_eq_left hD, mul_zero, add_zero]
    exact fibreWt_pair_of_sq_le n hn t hD
  · rw [ite_eq_right hD, mul_zero, zero_add]
    by_cases hex : ∃ p ∈ s, t = (p.1 : ℤ) + p.2 ∨ -t = (p.1 : ℤ) + p.2
    · obtain ⟨p, hp, ht⟩ := hex
      rw [Finset.sum_eq_single p]
      · rw [ite_eq_left ht]
        obtain ⟨hpmem, hlt⟩ := Finset.mem_filter.mp hp
        have heval := fibreWt_pair_of_factorPair n hn p hpmem hlt
        rcases ht with ht | ht
        · simpa only [ht] using heval
        · have ht' : t = -((p.1 : ℤ) + p.2) := by omega
          simpa only [ht', neg_neg, add_comm] using heval
      · intro q hq hqp
        refine ite_eq_right fun hqt ↦
          hqp (Nat.injOn_add_divisorsAntidiagonal_filter_lt n hq hp ?_)
        dsimp only
        rcases ht with ht | ht <;> rcases hqt with hqt | hqt <;> omega
      · exact fun h ↦ (h hp).elim
    · have hsum : ∑ p ∈ s,
          (if t = (p.1 : ℤ) + p.2 ∨ -t = (p.1 : ℤ) + p.2 then (p.2 : ℚ) - p.1 else 0) = 0 :=
        Finset.sum_eq_zero fun p hp ↦ ite_eq_right fun ht ↦ hex ⟨p, hp, ht⟩
      rw [hsum, mul_zero]
      have hnsq : ¬IsSquare (t ^ 2 - 4 * (n : ℤ)) := by
        intro hsquare
        obtain ⟨p, hp, hlt, ht⟩ :=
          (Int.isSquare_sq_sub_four_mul_iff_exists_mem_divisorsAntidiagonal n hn t
            (by omega)).mp hsquare
        refine hex ⟨p, Finset.mem_filter.mpr ⟨hp, hlt⟩, ?_⟩
        rcases le_or_gt 0 t with ht0 | ht0
        · left; simpa only [abs_of_nonneg ht0] using ht
        · right; simpa only [abs_of_neg ht0] using ht
      rw [fibreWt_cast, fibreWt_cast,
        PopaZagier.finsum_weight_traceDetFiber_eq_zero_of_not_isSquare (by omega) hnsq,
        PopaZagier.finsum_weight_traceDetFiber_eq_zero_of_not_isSquare (by nlinarith)
          (by simpa using hnsq)]
      norm_num

/-- **Kronecker–Hurwitz class-number relation**: for every `n ≥ 1`,
`∑_{t² ≤ 4 n} H(4 n - t²) = 2 σ₁(n) - ∑_{a d = n} min(a, d)`,
with Zagier's convention `H(0) = -1/12`. -/
public theorem kronecker_hurwitz (n : ℕ) (hn : 0 < n) :
    ∑ t ∈ (Finset.Icc (-4 * (n : ℤ)) (4 * n)).filter (fun t ↦ t ^ 2 ≤ 4 * (n : ℤ)),
        hurwitzClassNumber (4 * (n : ℤ) - t ^ 2).toNat =
      2 * (ArithmeticFunction.sigma 1 n : ℚ) -
        ∑ p ∈ n.divisorsAntidiagonal, ((min p.1 p.2 : ℕ) : ℚ) := by
  classical
  have hnZ : (n : ℤ) ≠ 0 := by omega
  let I := Finset.Icc (-4 * (n : ℤ)) (4 * n)
  let s := n.divisorsAntidiagonal.filter (fun p ↦ p.1 < p.2)
  have hneg : ∑ t ∈ I, fibreWt (-t) n = ∑ t ∈ I, fibreWt t n := by
    refine Finset.sum_bij (fun t _ ↦ -t) (fun t ht ↦ ?_) (fun t _ u _ h ↦ by omega)
      (fun t ht ↦ ⟨-t, ?_, neg_neg t⟩) (fun _ _ ↦ rfl)
    · simp only [I, Finset.mem_Icc] at ht ⊢; omega
    · simp only [I, Finset.mem_Icc] at ht ⊢; omega
  have hsym := Finset.sum_congr rfl fun t (_ : t ∈ I) ↦ fibreWt_pair n hn t
  simp only [Finset.sum_add_distrib, hneg, ← Finset.mul_sum] at hsym
  have hswap : (∑ t ∈ I, ∑ p ∈ s,
      if t = (p.1 : ℤ) + p.2 ∨ -t = (p.1 : ℤ) + p.2 then (p.2 : ℚ) - p.1 else 0) =
      2 * ∑ p ∈ s, ((p.2 : ℚ) - p.1) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hpmem, hlt⟩ := Finset.mem_filter.mp hp
    have ha := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hpmem)
    have ha_le := Nat.divisor_le (Nat.fst_mem_divisors_of_mem_antidiagonal hpmem)
    have hd_le := Nat.divisor_le (Nat.snd_mem_divisors_of_mem_antidiagonal hpmem)
    have hmem : (p.1 : ℤ) + p.2 ∈ I := by simp only [I, Finset.mem_Icc]; omega
    have hmem' : -((p.1 : ℤ) + p.2) ∈ I := by simp only [I, Finset.mem_Icc]; omega
    have hind (t : ℤ) :
        (if t = (p.1 : ℤ) + p.2 ∨ -t = (p.1 : ℤ) + p.2 then (p.2 : ℚ) - p.1 else 0) =
          (if t = (p.1 : ℤ) + p.2 then (p.2 : ℚ) - p.1 else 0) +
          (if t = -((p.1 : ℤ) + p.2) then (p.2 : ℚ) - p.1 else 0) := by
      split_ifs <;> first | omega | ring
    rw [Finset.sum_congr rfl (fun t _ ↦ hind t), Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', hmem, hmem', ite_true]
    ring
  have hclass : (∑ t ∈ I, if t ^ 2 ≤ 4 * (n : ℤ) then
      hurwitzClassNumber (4 * (n : ℤ) - t ^ 2).toNat else 0) =
      ∑ t ∈ I.filter (fun t ↦ t ^ 2 ≤ 4 * (n : ℤ)),
        hurwitzClassNumber (4 * (n : ℤ) - t ^ 2).toNat := by
    rw [Finset.sum_filter]
  have hsplit := Nat.sum_divisorsAntidiagonal_filter_sub n (fun d ↦ (d : ℚ))
  have hsigma : (∑ d ∈ n.divisors, (d : ℚ)) = (ArithmeticFunction.sigma 1 n : ℚ) := by
    simp [ArithmeticFunction.sigma_apply]
  have htrace := trace_periodAction_popaZagierElement_eq_sum_trace_fibres (K := ℚ) hnZ 0 Even.zero
  rw [trace_periodAction_zero_popaZagierElement hn] at htrace
  have hd0 : ∀ a t : ℚ, Polynomial.eval t (Polynomial.dickson 2 a 0) = 1 := fun a t ↦ by
    rw [Polynomial.dickson_zero]; norm_num
  simp_rw [hd0, mul_one] at htrace
  have htrace' :
      (12 : ℚ)⁻¹ * ∑ t ∈ I, fibreWt t n = -(ArithmeticFunction.sigma 1 n : ℚ) := by
    rw [htrace]; congr 1
    exact Finset.sum_congr rfl fun t _ ↦ fibreWt_cast t n
  dsimp only [s] at hswap
  rw [hswap, hclass] at hsym
  linarith

end KroneckerHurwitz

/-! ### 2. Primitive Hurwitz Weight and Conductor Formulas -/

section ConductorFormula

open GlobalNumberFields NumberFieldOrder BinaryQuadraticForm Multiquadratic

/-- Weighted count of primitive reduced positive definite binary quadratic forms of discriminant
`-D`: equals `2 h(-D) / w(-D)`. -/
public def primHurwitz (D : ℕ) : ℚ :=
  ∑ f ∈ primitiveReducedForms D, reducedFormWeight f

/-- `primHurwitz D = 2 * #(primitiveReducedForms D) / w(D)`. -/
public theorem primHurwitz_eq_two_mul_div (D : ℕ) :
    primHurwitz D =
      2 * #(primitiveReducedForms D) / (if D = 3 then 6 else if D = 4 then 4 else 2 : ℚ) :=
  sum_reducedFormWeight_primitiveReducedForms D

/-- For `D ≠ 0`, the Hurwitz class number decomposes into primitive Hurwitz weights over square
divisors of `D`. -/
public theorem hurwitzClassNumber_eq_sum_primHurwitz {D : ℕ} (hD : D ≠ 0) :
    hurwitzClassNumber D = ∑ g ∈ D.divisors with g ^ 2 ∣ D, primHurwitz (D / g ^ 2) := by
  rw [hurwitzClassNumber_of_ne_zero hD, sum_reducedForms_eq_sum_sum_primitiveReducedForms hD]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  have hg0 : (g : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors
    (Finset.mem_filter.mp hg).1).ne'
  simp only [primHurwitz, reducedFormWeight_smul hg0]

/-- `primHurwitz D = 0` whenever `D ≡ 1, 2 (mod 4)`. -/
public theorem primHurwitz_eq_zero_of_mod_four {D : ℕ} (hmod : D % 4 = 1 ∨ D % 4 = 2) :
    primHurwitz D = 0 := by
  have hempty : primitiveReducedForms D = ∅ :=
    Finset.subset_empty.mp ((primitiveReducedForms_subset_reducedForms D).trans
      (by rw [reducedForms_eq_empty_of_mod_four_eq_one_or_two hmod]))
  simp [primHurwitz, hempty]

/-- Every valid negative discriminant `-D` (`D ≥ 1`, `D ≡ 0, 3 (mod 4)`) has strictly positive
primitive Hurwitz weight `primHurwitz D > 0`. -/
public theorem primHurwitz_pos {D : ℕ} (hD : D ≠ 0) (hmod : D % 4 = 0 ∨ D % 4 = 3) :
    0 < primHurwitz D := by
  have : NeZero D := ⟨hD⟩
  have hmodZ : (-D : ℤ) % 4 = 0 ∨ (-D : ℤ) % 4 = 1 := by omega
  have hnsq : Fact (¬ IsSquare (-D : ℤ)) :=
    ⟨fun ⟨x, hx⟩ ↦ by
      linarith [mul_self_nonneg x, Nat.cast_pos (α := ℤ).mpr (Nat.pos_of_ne_zero hD)]⟩
  rw [primHurwitz_eq_two_mul_div, ← nat_card_pic D hmodZ]
  have hpic : (0 : ℚ) < (Nat.card (Pic (QuadraticOrder.numberFieldOrder (-D) hmodZ)) : ℚ) := by
    exact_mod_cast Nat.card_pos (α := Pic (QuadraticOrder.numberFieldOrder (-D) hmodZ))
  have hw : (0 : ℚ) < (if D = 3 then 6 else if D = 4 then 4 else 2 : ℚ) := by
    split_ifs <;> norm_num
  positivity

private lemma isFundamentalDiscr_discr {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) : Int.IsFundamentalDiscr (NumberField.discr K) :=
  letI : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  NumberField.QuadraticField.isFundamentalDiscr_discr K

private lemma card_units_intAddMulOrder_eq {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) {f : ℕ} [NeZero f] {N : ℕ}
    (hN : (f : ℤ) ^ 2 * NumberField.discr K = -(N : ℤ)) :
    Nat.card (intAddMulOrder K f).toRingOfIntegersˣ =
      if N = 3 then 6 else if N = 4 then 4 else 2 := by
  have hN0 : N ≠ 0 := by
    rintro rfl
    simp [NeZero.ne f, NumberField.discr_ne_zero K] at hN
  have hmod : (-(N : ℤ)) % 4 = 0 ∨ (-(N : ℤ)) % 4 = 1 := by
    rw [← hN, Int.mul_emod, Int.sq_emod_four]
    rcases (isFundamentalDiscr_discr hK).emod_four_eq_zero_or_one with h | h <;>
      rcases Int.emod_two_eq_zero_or_one (f : ℤ) with h' | h' <;> simp [h, h']
  have hnsq : Fact (¬ IsSquare (-(N : ℤ))) :=
    ⟨fun ⟨x, hx⟩ ↦ by
      linarith [mul_self_nonneg x, Nat.cast_pos (α := ℤ).mpr (Nat.pos_of_ne_zero hN0)]⟩
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  obtain ⟨δ, hδ⟩ := NumberField.QuadraticField.exists_sq_eq_discr K
  have hfδ : ((f : K) * δ) ^ 2 = ((-(N : ℤ) : ℤ) : K) := by
    rw [mul_pow, hδ, ← hN]; push_cast; ring
  have heq := QuadraticOrder.numberFieldOrderOfSqrt_eq_intAddMulOrder hK hmod hN.symm _ hfδ
  have e₁ : QuadraticOrder.toSubalgebra (-(N : ℤ)) hmod ≃+*
      (intAddMulOrder K f).toSubalgebra :=
    ((QuadraticOrder.equivNumberFieldOrderOfSqrt (-(N : ℤ)) hmod _ hfδ hK).trans
      (Subalgebra.equivOfEq _ _ (congrArg NumberFieldOrder.toSubalgebra heq))).toRingEquiv
  have e₂ : (intAddMulOrder K f).toRingOfIntegers ≃+* (intAddMulOrder K f).toSubalgebra :=
    (intAddMulOrder K f).toRingOfIntegersEquiv
  have eU := Units.mapEquiv (e₁.trans e₂.symm).toMulEquiv
  rw [← Nat.card_congr eU.toEquiv, QuadraticOrder.card_units_of_neg (-(N : ℤ)) hmod (by omega)]
  have h3 : (-(N : ℤ) = -3) ↔ N = 3 := by omega
  have h4 : (-(N : ℤ) = -4) ↔ N = 4 := by omega
  simp only [h3, h4]

private lemma card_units_ringOfIntegers_mul_primHurwitz {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) {f : ℕ} [NeZero f] {N : ℕ}
    (hN : (f : ℤ) ^ 2 * NumberField.discr K = -(N : ℤ)) :
    (Nat.card (𝓞 K)ˣ : ℚ) * primHurwitz N =
      2 * (Nat.card (ClassGroup (𝓞 K)) : ℚ) *
        ∏ q ∈ f.primeFactors,
          ((q : ℚ) ^ (f.factorization q - 1) *
            ((q : ℚ) - (fundamentalDiscriminantChar (NumberField.discr K)
              (isFundamentalDiscr_discr hK) q : ℚ))) := by
  have hN0 : N ≠ 0 := by
    rintro rfl
    simp [NeZero.ne f, NumberField.discr_ne_zero K] at hN
  let ι : (intAddMulOrder K f).toRingOfIntegers →* 𝓞 K :=
    (intAddMulOrder K f).toRingOfIntegers.val
  have hinj : Function.Injective (Units.map ι) := fun u v huv ↦ Units.ext <| Subtype.ext <| by
    simpa [ι] using congrArg (fun w : (𝓞 K)ˣ ↦ (w : 𝓞 K)) huv
  have hrange : Nat.card (Units.map ι).range = Nat.card (intAddMulOrder K f).toRingOfIntegersˣ :=
    Nat.card_congr (Equiv.ofInjective _ hinj).symm
  have hlag : Nat.card (intAddMulOrder K f).toRingOfIntegersˣ * (Units.map ι).range.index =
      Nat.card (𝓞 K)ˣ := by
    rw [← hrange, Subgroup.card_mul_index]
  have hwQ : (Nat.card (intAddMulOrder K f).toRingOfIntegersˣ : ℚ) =
      (if N = 3 then 6 else if N = 4 then 4 else 2 : ℚ) := by
    rw [card_units_intAddMulOrder_eq hK hN]; split_ifs <;> norm_num
  have hwpos : (0 : ℚ) < (Nat.card (intAddMulOrder K f).toRingOfIntegersˣ : ℚ) := by
    rw [hwQ]; split_ifs <;> norm_num
  have hpic := card_pic_intAddMulOrder_eq_card_primitiveReducedForms hK hN
  have hcox := congrArg (Int.cast : ℤ → ℚ) (card_pic_intAddMulOrder_mul_index_eq hK f)
  push_cast at hcox
  rw [primHurwitz_eq_two_mul_div, ← hwQ, ← hpic]
  have hlagQ : (Nat.card (𝓞 K)ˣ : ℚ) =
      (Nat.card (intAddMulOrder K f).toRingOfIntegersˣ : ℚ) *
        ((Units.map ι).range.index : ℚ) := by exact_mod_cast hlag.symm
  rw [hlagQ]
  have hwne : (Nat.card (intAddMulOrder K f).toRingOfIntegersˣ : ℚ) ≠ 0 := hwpos.ne'
  field_simp [hwne]
  linear_combination hcox

private lemma prod_primeFactors_mul_prime {f p : ℕ} (hf : f ≠ 0) (hp : p.Prime)
    (χ : ℕ → ℚ) :
    ∏ q ∈ (p * f).primeFactors,
        ((q : ℚ) ^ ((p * f).factorization q - 1) * ((q : ℚ) - χ q)) =
      (if p ∣ f then (p : ℚ) else (p : ℚ) - χ p) *
        ∏ q ∈ f.primeFactors, ((q : ℚ) ^ (f.factorization q - 1) * ((q : ℚ) - χ q)) := by
  have hfac : ∀ q, (p * f).factorization q = (if q = p then 1 else 0) + f.factorization q := by
    intro q
    rw [Nat.factorization_mul hp.ne_zero hf, add_apply, hp.factorization,
      Finsupp.single_apply]
  by_cases hpf : p ∣ f
  · have hpf_mem : p ∈ f.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpf, hf⟩
    have hset : (p * f).primeFactors = f.primeFactors := by
      rw [Nat.primeFactors_mul hp.ne_zero hf, hp.primeFactors]
      ext q; simp only [Finset.mem_union, Finset.mem_singleton]
      exact ⟨fun h ↦ h.elim (fun hq ↦ hq ▸ hpf_mem) id, Or.inr⟩
    simp only [hpf, ↓reduceIte]
    rw [hset, ← Finset.mul_prod_erase _ _ hpf_mem, ← Finset.mul_prod_erase _ _ hpf_mem]
    have hvp : 1 ≤ f.factorization p := hp.factorization_pos_of_dvd hf hpf
    have hself : (p : ℚ) ^ ((p * f).factorization p - 1) * ((p : ℚ) - χ p) =
        (p : ℚ) * ((p : ℚ) ^ (f.factorization p - 1) * ((p : ℚ) - χ p)) := by
      rw [hfac p, ite_eq_left rfl,
        show 1 + f.factorization p - 1 = (f.factorization p - 1) + 1 by omega, pow_succ]; ring
    rw [hself, mul_assoc]
    congr 1; congr 1
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
    rw [hfac q, ite_eq_right hqp, zero_add]
  · have hpf_nmem : p ∉ f.primeFactors := fun h ↦ hpf (Nat.mem_primeFactors.mp h).2.1
    have hset : (p * f).primeFactors = insert p f.primeFactors := by
      rw [Nat.primeFactors_mul hp.ne_zero hf, hp.primeFactors]
      ext q; simp
    simp only [hpf, ↓reduceIte]
    rw [hset, Finset.prod_insert hpf_nmem]
    have hvp0 : f.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpf
    rw [hfac p, ite_eq_left rfl, hvp0, add_zero, Nat.sub_self, pow_zero, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    have hqp : q ≠ p := fun h ↦ hpf_nmem (h ▸ hq)
    rw [hfac q, ite_eq_right hqp, zero_add]

private lemma primHurwitz_mul_prime_sq_of_order {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) {f D p : ℕ} [NeZero f] (hp : p.Prime)
    (hD : (f : ℤ) ^ 2 * NumberField.discr K = -(D : ℤ)) :
    primHurwitz (p ^ 2 * D) =
      (if p ∣ f then (p : ℚ)
       else (p : ℚ) - (fundamentalDiscriminantChar (NumberField.discr K)
         (isFundamentalDiscr_discr hK) p : ℚ)) * primHurwitz D := by
  have : NeZero (p * f) := ⟨mul_ne_zero hp.ne_zero (NeZero.ne f)⟩
  have hD2 : ((p * f : ℕ) : ℤ) ^ 2 * NumberField.discr K = -((p ^ 2 * D : ℕ) : ℤ) := by
    push_cast; linear_combination (p : ℤ) ^ 2 * hD
  have h1 := card_units_ringOfIntegers_mul_primHurwitz hK hD
  have h2 := card_units_ringOfIntegers_mul_primHurwitz hK hD2
  have hU : (Nat.card (𝓞 K)ˣ : ℚ) ≠ 0 := by
    have hD0 : D ≠ 0 := by rintro rfl; simp [NeZero.ne f, NumberField.discr_ne_zero K] at hD
    have hUpos : 0 < Nat.card (𝓞 K)ˣ := by
      have : Finite (𝓞 K)ˣ := by
        have hlt : NumberField.discr K < 0 := by
          have hf2 : (0 : ℤ) < (f : ℤ) ^ 2 :=
            pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne f)) 2
          have hDp : (0 : ℤ) < (D : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hD0
          nlinarith
        have hdiscr_pos : 0 < (-NumberField.discr K).toNat := by omega
        have hdiscr_eq : NumberField.discr K = -((-NumberField.discr K).toNat : ℤ) := by omega
        have h1' : ((1 : ℕ) : ℤ) ^ 2 * NumberField.discr K =
            -((-NumberField.discr K).toNat : ℤ) := by simpa using hdiscr_eq
        have hcard1 := card_units_intAddMulOrder_eq hK (f := 1) h1'
        have e1 : (intAddMulOrder K 1).toRingOfIntegers ≃+* 𝓞 K :=
          { toFun := Subtype.val
            invFun := fun x ↦ ⟨x, by
              rw [mem_toRingOfIntegers_intAddMulOrder]; exact ⟨0, x, by simp⟩⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_mul' := fun _ _ ↦ rfl
            map_add' := fun _ _ ↦ rfl }
        have hcard : Nat.card (𝓞 K)ˣ =
            if (-NumberField.discr K).toNat = 3 then 6
            else if (-NumberField.discr K).toNat = 4 then 4 else 2 := by
          rw [← Nat.card_congr (Units.mapEquiv e1.toMulEquiv).toEquiv, hcard1]
        exact Nat.finite_of_card_ne_zero (by rw [hcard]; split_ifs <;> decide)
      exact Nat.card_pos
    exact_mod_cast hUpos.ne'
  rw [prod_primeFactors_mul_prime (NeZero.ne f) hp] at h2
  refine mul_left_cancel₀ hU ?_
  let χp : ℚ := (fundamentalDiscriminantChar (NumberField.discr K)
    (isFundamentalDiscr_discr hK) p : ℚ)
  calc
    (Nat.card (𝓞 K)ˣ : ℚ) * primHurwitz (p ^ 2 * D)
      = (if p ∣ f then (p : ℚ) else (p : ℚ) - χp) *
          ((Nat.card (𝓞 K)ˣ : ℚ) * primHurwitz D) := by rw [h2, h1]; ring
    _ = (Nat.card (𝓞 K)ˣ : ℚ) *
          ((if p ∣ f then (p : ℚ) else (p : ℚ) - χp) * primHurwitz D) := by ring

private lemma exists_quadratic_order_of_discrim {D : ℕ} (hD : D ≠ 0)
    (hmod : D % 4 = 0 ∨ D % 4 = 3) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Module.finrank ℚ K = 2)
      (f : ℕ) (_ : NeZero f), (f : ℤ) ^ 2 * NumberField.discr K = -(D : ℤ) := by
  have hmodZ : (-(D : ℤ)) % 4 = 0 ∨ (-(D : ℤ)) % 4 = 1 := by omega
  have hnsq : Fact (¬ IsSquare (-(D : ℤ))) :=
    ⟨fun ⟨x, hx⟩ ↦ by
      linarith [mul_self_nonneg x, Nat.cast_pos (α := ℤ).mpr (Nat.pos_of_ne_zero hD)]⟩
  let K := QuadraticAlgebra ℚ ((-(D : ℤ) : ℤ) : ℚ) 0
  have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ _
  let O := QuadraticOrder.numberFieldOrder (-(D : ℤ)) hmodZ
  have hdisc := O.discr_eq_index_sq_mul
  rw [QuadraticOrder.numberFieldOrder_discr] at hdisc
  have hind : O.index ≠ 0 := by
    intro h0; rw [h0, Nat.cast_zero, zero_pow two_ne_zero, zero_mul] at hdisc; omega
  exact ⟨K, inferInstance, inferInstance, hK, O.index, ⟨hind⟩, hdisc.symm⟩

/-- For any `D ≥ 1` with `D ≡ 0, 3 (mod 4)` and any prime `p`,
`primHurwitz (p⁴ D) = p * primHurwitz (p² D)`. -/
private lemma primHurwitz_mul_prime_pow_four {D p : ℕ} (hD : D ≠ 0)
    (hmod : D % 4 = 0 ∨ D % 4 = 3) (hp : p.Prime) :
    primHurwitz (p ^ 4 * D) = (p : ℚ) * primHurwitz (p ^ 2 * D) := by
  obtain ⟨K, _, _, hK, f, _, hDf⟩ := exists_quadratic_order_of_discrim hD hmod
  have : NeZero (p * f) := ⟨mul_ne_zero hp.ne_zero (NeZero.ne f)⟩
  have hD2 : ((p * f : ℕ) : ℤ) ^ 2 * NumberField.discr K = -((p ^ 2 * D : ℕ) : ℤ) := by
    push_cast; linear_combination (p : ℤ) ^ 2 * hDf
  have h := primHurwitz_mul_prime_sq_of_order hK (f := p * f) hp hD2
  rw [ite_eq_left (dvd_mul_right p f), show p ^ 2 * (p ^ 2 * D) = p ^ 4 * D by ring] at h
  exact h

/-- For any `D ≥ 1` with `D ≡ 0, 3 (mod 4)` and `p ∣ D` with `p² ∤ D`,
`primHurwitz (p² D) = p * primHurwitz D`. -/
private lemma primHurwitz_mul_prime_sq_of_ramified {D p : ℕ} (hD : D ≠ 0)
    (hmod : D % 4 = 0 ∨ D % 4 = 3) (hp : p.Prime) (hpD : p ∣ D) (hp2 : ¬ p ^ 2 ∣ D) :
    primHurwitz (p ^ 2 * D) = (p : ℚ) * primHurwitz D := by
  obtain ⟨K, _, _, hK, f, _, hDf⟩ := exists_quadratic_order_of_discrim hD hmod
  have hpf : ¬ p ∣ f := fun ⟨k, hk⟩ ↦ hp2 <| by
    have hd : (p : ℤ) ^ 2 ∣ (D : ℤ) := ⟨-(k : ℤ) ^ 2 * NumberField.discr K, by
      rw [hk, Nat.cast_mul, mul_pow] at hDf; linarith⟩
    exact_mod_cast hd
  have hpd : (p : ℤ) ∣ NumberField.discr K := by
    have h1 : (p : ℤ) ∣ (f : ℤ) ^ 2 * NumberField.discr K := by
      rw [hDf]; exact dvd_neg.mpr (by exact_mod_cast hpD)
    have hcop : IsCoprime (p : ℤ) ((f : ℤ) ^ 2) :=
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpf).pow_right 2 |>.isCoprime
    exact hcop.dvd_of_dvd_mul_left h1
  have hχ : fundamentalDiscriminantChar (NumberField.discr K) (isFundamentalDiscr_discr hK) p =
      0 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · have h2 : ((2 : ℕ) : ZMod (NumberField.discr K).natAbs) = 2 := by simp
      rw [h2, fundamentalDiscriminantChar_two, ZMod.χ₈_int_eq_if_mod_eight]
      have : NumberField.discr K % 2 = 0 := Int.emod_eq_zero_of_dvd hpd
      split_ifs; omega
    · have hcast : ((p : ℕ) : ZMod (NumberField.discr K).natAbs) =
          (((p : ℕ) : ℤ) : ZMod _) := by simp
      rw [hcast, fundamentalDiscriminantChar_natCast_eq_jacobiSym _ (Nat.odd_iff.mpr hodd),
        jacobiSym.eq_zero_iff]
      refine ⟨hp.ne_zero, fun hcop ↦ ?_⟩
      have h1 : IsCoprime (NumberField.discr K) (p : ℤ) :=
        Int.isCoprime_iff_gcd_eq_one.mpr hcop
      have hu := h1.isUnit_of_dvd' hpd dvd_rfl
      exact hp.ne_one (by simpa using Int.isUnit_iff_natAbs_eq.mp hu)
  have h := primHurwitz_mul_prime_sq_of_order hK hp hDf
  rw [ite_eq_right hpf, hχ, Int.cast_zero, sub_zero] at h
  exact h

/-- When `-D` is a nonzero square modulo `p` (for odd `p`) or `-D ≡ 1 (mod 8)` (for `p = 2`),
`primHurwitz (p² D) = (p - 1) * primHurwitz D`. -/
private lemma primHurwitz_mul_prime_sq_of_split {D p : ℕ} (hD : D ≠ 0)
    (hmod : D % 4 = 0 ∨ D % 4 = 3) (hp : p.Prime)
    (hsplit : (p = 2 ∧ D % 8 = 7) ∨
      (p ≠ 2 ∧ ∃ s : ℤ, ¬ (p : ℤ) ∣ s ∧ (p : ℤ) ∣ (D : ℤ) + s ^ 2)) :
    primHurwitz (p ^ 2 * D) = ((p : ℚ) - 1) * primHurwitz D := by
  obtain ⟨K, _, _, hK, f, _, hDf⟩ := exists_quadratic_order_of_discrim hD hmod
  have h_not_dvd_D : ¬ p ∣ D := by
    rcases hsplit with ⟨rfl, h8⟩ | ⟨_, s, hs, hdvd⟩
    · omega
    · intro hpD
      have hps2 : (p : ℤ) ∣ s ^ 2 := by
        have hD' : (p : ℤ) ∣ (D : ℤ) := by exact_mod_cast hpD
        exact (dvd_add_right hD').mp hdvd
      exact hs ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hps2)
  have hpf : ¬ p ∣ f := fun ⟨k, hk⟩ ↦ h_not_dvd_D <| by
    have hd : (p : ℤ) ∣ (D : ℤ) := ⟨-(p : ℤ) * (k : ℤ) ^ 2 * NumberField.discr K, by
      rw [hk, Nat.cast_mul, mul_pow] at hDf; linarith⟩
    exact_mod_cast hd
  have hχ : fundamentalDiscriminantChar (NumberField.discr K) (isFundamentalDiscr_discr hK) p =
      1 := by
    rcases hsplit with ⟨rfl, h8⟩ | ⟨hp2, s, hs, hdvd⟩
    · have h2 : ((2 : ℕ) : ZMod (NumberField.discr K).natAbs) = 2 := by simp
      rw [h2, fundamentalDiscriminantChar_two_eq_one_iff]
      have hfodd : (f : ℤ) % 2 = 1 := by omega
      have hfsq : (f : ℤ) ^ 2 % 8 = 1 := by
        obtain ⟨k, hk⟩ : ∃ k : ℤ, (f : ℤ) = 2 * k + 1 := ⟨(f : ℤ) / 2, by omega⟩
        have h4 : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
        have hev : Even (k * (k + 1)) := by
          rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · exact ⟨m * (m + m + 1), by ring⟩
          · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
        obtain ⟨m, hm⟩ := hev
        rw [hk, h4, hm]; omega
      have hmod8 : ((f : ℤ) ^ 2 * NumberField.discr K) % 8 = 1 := by rw [hDf]; omega
      rw [Int.mul_emod, hfsq, one_mul, Int.emod_emod] at hmod8
      exact hmod8
    · have : Fact p.Prime := ⟨hp⟩
      have hcast : ((p : ℕ) : ZMod (NumberField.discr K).natAbs) =
          (((p : ℕ) : ℤ) : ZMod _) := by simp
      rw [hcast, fundamentalDiscriminantChar_natCast_eq_legendreSym _ hp2]
      have hcon : (s : ZMod p) ^ 2 =
          ((f : ZMod p) ^ 2) * ((NumberField.discr K : ℤ) : ZMod p) := by
        have hDfZ := congrArg (Int.cast : ℤ → ZMod p) hDf
        have hz : (((D : ℤ) + s ^ 2 : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
        push_cast at hDfZ hz
        linear_combination hz - hDfZ
      have hf0 : (f : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]; exact hpf
      have hs0 : (s : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hs
      have hsq : IsSquare ((NumberField.discr K : ℤ) : ZMod p) := by
        refine ⟨(s : ZMod p) * (f : ZMod p)⁻¹, ?_⟩
        have hinv : (f : ZMod p) * (f : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hf0
        have h1 : ((NumberField.discr K : ℤ) : ZMod p) * (f : ZMod p) ^ 2 =
            (s : ZMod p) ^ 2 := by simpa [mul_comm] using hcon.symm
        calc
          ((NumberField.discr K : ℤ) : ZMod p)
            = ((NumberField.discr K : ℤ) : ZMod p) *
                ((f : ZMod p) ^ 2) * ((f : ZMod p)⁻¹) ^ 2 := by
                rw [mul_assoc, ← mul_pow, hinv, one_pow, mul_one]
          _ = (s : ZMod p) ^ 2 * ((f : ZMod p)⁻¹) ^ 2 := by rw [h1]
          _ = ((s : ZMod p) * (f : ZMod p)⁻¹) * ((s : ZMod p) * (f : ZMod p)⁻¹) := by ring
      have hd0 : ((NumberField.discr K : ℤ) : ZMod p) ≠ 0 := by
        intro hz
        rw [hz, mul_zero] at hcon
        exact hs0 (sq_eq_zero_iff.mp hcon)
      exact (legendreSym.eq_one_iff p hd0).mpr hsq
  have h := primHurwitz_mul_prime_sq_of_order hK hp hDf
  rw [ite_eq_right hpf, hχ, Int.cast_one] at h
  exact h

/-- `primHurwitz (4 p²) = (p - jacobiSym (-4) p) / 2` for every odd prime `p`. -/
private lemma primHurwitz_four_mul_prime_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    primHurwitz (p ^ 2 * 4) = ((p : ℚ) - (jacobiSym (-4) p : ℚ)) / 2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨K, _, _, hK, f, _, hDf⟩ := exists_quadratic_order_of_discrim (D := 4) (by decide)
    (Or.inl rfl)
  have hf1 : f = 1 := by
    have hd := (isFundamentalDiscr_discr hK).emod_four_eq_zero_or_one
    have hfpos : 1 ≤ f := Nat.pos_of_ne_zero (NeZero.ne f)
    have hDf' : (f : ℤ) ^ 2 * NumberField.discr K = -4 := by simpa using hDf
    have hneg : NumberField.discr K ≤ -1 := by
      have hf2 : (0 : ℤ) < (f : ℤ) ^ 2 := by positivity
      by_contra h; push Not at h
      have : 0 ≤ (f : ℤ) ^ 2 * NumberField.discr K := by nlinarith
      omega
    have hle : (f : ℤ) ^ 2 ≤ 4 := by nlinarith
    have hf2 : f ≤ 2 := by nlinarith
    interval_cases f
    · rfl
    · norm_num at hDf'; omega
  have hdisc : NumberField.discr K = -4 := by rw [hf1] at hDf; norm_num at hDf; linarith
  have h := primHurwitz_mul_prime_sq_of_order hK hp hDf
  rw [hf1, ite_eq_right hp.not_dvd_one] at h
  have hprim4 : primHurwitz 4 = 1 / 2 := by
    rw [primHurwitz_eq_two_mul_div]; decide +kernel
  have hχ : fundamentalDiscriminantChar (NumberField.discr K) (isFundamentalDiscr_discr hK) p =
      jacobiSym (-4) p := by
    have hcast : ((p : ℕ) : ZMod (NumberField.discr K).natAbs) =
        (((p : ℕ) : ℤ) : ZMod _) := by simp
    rw [hcast, fundamentalDiscriminantChar_natCast_eq_legendreSym _ hp2,
      ← jacobiSym.legendreSym.to_jacobiSym, hdisc]
  rw [hχ, hprim4] at h
  linarith

/-- `primHurwitz (3 p²) = (p - jacobiSym (-3) p) / 3` for every odd prime `p`. -/
private lemma primHurwitz_three_mul_prime_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    primHurwitz (p ^ 2 * 3) = ((p : ℚ) - (jacobiSym (-3) p : ℚ)) / 3 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨K, _, _, hK, f, _, hDf⟩ := exists_quadratic_order_of_discrim (D := 3) (by decide)
    (Or.inr rfl)
  have hf1 : f = 1 := by
    have hfpos : 1 ≤ f := Nat.pos_of_ne_zero (NeZero.ne f)
    have hDf' : (f : ℤ) ^ 2 * NumberField.discr K = -3 := by simpa using hDf
    have hneg : NumberField.discr K ≤ -1 := by
      have hf2 : (0 : ℤ) < (f : ℤ) ^ 2 := by positivity
      by_contra h; push Not at h
      have : 0 ≤ (f : ℤ) ^ 2 * NumberField.discr K := by nlinarith
      omega
    have hle : (f : ℤ) ^ 2 ≤ 3 := by nlinarith
    nlinarith
  have hdisc : NumberField.discr K = -3 := by rw [hf1] at hDf; norm_num at hDf; linarith
  have h := primHurwitz_mul_prime_sq_of_order hK hp hDf
  rw [hf1, ite_eq_right hp.not_dvd_one] at h
  have hprim3 : primHurwitz 3 = 1 / 3 := by
    rw [primHurwitz_eq_two_mul_div]; decide +kernel
  have hχ : fundamentalDiscriminantChar (NumberField.discr K) (isFundamentalDiscr_discr hK) p =
      jacobiSym (-3) p := by
    have hcast : ((p : ℕ) : ZMod (NumberField.discr K).natAbs) =
        (((p : ℕ) : ℤ) : ZMod _) := by simp
    rw [hcast, fundamentalDiscriminantChar_natCast_eq_legendreSym _ hp2,
      ← jacobiSym.legendreSym.to_jacobiSym, hdisc]
  rw [hχ, hprim3] at h
  linarith

private lemma hurwitzClassNumber_mul_prime_sq_sub {N p : ℕ} (hN : N ≠ 0) (hp : p.Prime) :
    hurwitzClassNumber (p ^ 2 * N) - hurwitzClassNumber N =
      ∑ d ∈ N.divisors with d ^ 2 ∣ N ∧ ¬ p ∣ d, primHurwitz (p ^ 2 * (N / d ^ 2)) := by
  have hp2N : p ^ 2 * N ≠ 0 := mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hN
  rw [hurwitzClassNumber_eq_sum_primHurwitz hp2N, hurwitzClassNumber_eq_sum_primHurwitz hN]
  set S := (p ^ 2 * N).divisors.filter (fun g ↦ g ^ 2 ∣ p ^ 2 * N)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun g ↦ p ∣ g)]
  have hpart1 : ∑ g ∈ S.filter (fun g ↦ p ∣ g), primHurwitz (p ^ 2 * N / g ^ 2) =
      ∑ d ∈ N.divisors with d ^ 2 ∣ N, primHurwitz (N / d ^ 2) := by
    refine Finset.sum_bij (fun g _ ↦ g / p) (fun g hg ↦ ?_)
      (fun g₁ hg₁ g₂ hg₂ heq ↦ ?_)
      (fun d hd ↦ ⟨p * d, ?_, Nat.mul_div_right d hp.pos⟩) (fun g hg ↦ ?_)
    · obtain ⟨⟨hg_div, hg2⟩, hpg⟩ := by simpa [S] using hg
      obtain ⟨d, rfl⟩ := hpg
      rw [Nat.mul_div_right d hp.pos]
      have hd2 : d ^ 2 ∣ N := (mul_dvd_mul_iff_left (pow_ne_zero 2 hp.ne_zero)).mp
        (by simpa [mul_pow] using hg2)
      exact Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨(dvd_pow_self d two_ne_zero).trans hd2, hN⟩, hd2⟩
    · have h1 := (Finset.mem_filter.mp hg₁).2
      have h2 := (Finset.mem_filter.mp hg₂).2
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
    · obtain ⟨hd_div, hd2⟩ := Finset.mem_filter.mp hd
      have hpd2 : (p * d) ^ 2 ∣ p ^ 2 * N := by rw [mul_pow]; exact mul_dvd_mul_left (p ^ 2) hd2
      have hpd_div : p * d ∣ p ^ 2 * N := (dvd_pow_self (p * d) two_ne_zero).trans hpd2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hpd_div, hp2N⟩, hpd2⟩, dvd_mul_right p d⟩
    · have hpg := (Finset.mem_filter.mp hg).2
      obtain ⟨d, rfl⟩ := hpg
      rw [Nat.mul_div_right d hp.pos, mul_pow, Nat.mul_div_mul_left _ _ (pow_pos hp.pos 2)]
  have hpart2 : ∑ g ∈ S.filter (fun g ↦ ¬ p ∣ g), primHurwitz (p ^ 2 * N / g ^ 2) =
      ∑ d ∈ N.divisors with d ^ 2 ∣ N ∧ ¬ p ∣ d, primHurwitz (p ^ 2 * (N / d ^ 2)) := by
    have hset : S.filter (fun g ↦ ¬ p ∣ g) =
        N.divisors.filter (fun d ↦ d ^ 2 ∣ N ∧ ¬ p ∣ d) := by
      ext d
      simp only [S, Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨⟨_, _⟩, hd2⟩, hndvd⟩
        have hcop : Nat.Coprime (d ^ 2) (p ^ 2) :=
          ((Nat.Prime.coprime_iff_not_dvd hp).mpr hndvd).symm.pow 2 2
        have hd2N : d ^ 2 ∣ N := hcop.dvd_of_dvd_mul_left hd2
        exact ⟨⟨(dvd_pow_self d two_ne_zero).trans hd2N, hN⟩, hd2N, hndvd⟩
      · rintro ⟨⟨_, _⟩, hd2N, hndvd⟩
        have hd2 : d ^ 2 ∣ p ^ 2 * N := dvd_mul_of_dvd_right hd2N (p ^ 2)
        exact ⟨⟨⟨(dvd_pow_self d two_ne_zero).trans hd2, hp2N⟩, hd2⟩, hndvd⟩
    rw [hset]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Nat.mul_div_assoc _ (Finset.mem_filter.mp hd).2.1]
  rw [hpart1, hpart2, add_sub_cancel_left]

/-- **Telescoping Hurwitz identity**: for every `M : ℕ` (`M = 0` or `M ≡ 0, 3 (mod 4)`) and
prime `p`, `H(p⁴ M) - p H(p² M) = H(p² M) - p H(M)`. -/
private lemma hurwitzClassNumber_pow_four_sub {M p : ℕ}
    (hM : M = 0 ∨ M % 4 = 0 ∨ M % 4 = 3) (hp : p.Prime) :
    hurwitzClassNumber (p ^ 4 * M) - (p : ℚ) * hurwitzClassNumber (p ^ 2 * M) =
      hurwitzClassNumber (p ^ 2 * M) - (p : ℚ) * hurwitzClassNumber M := by
  rcases hM with rfl | hmod
  · simp
  · by_cases hMz : M = 0
    · subst hMz; simp
    have hM2 : p ^ 2 * M ≠ 0 := mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hMz
    have h1 := hurwitzClassNumber_mul_prime_sq_sub hM2 hp
    rw [show p ^ 2 * (p ^ 2 * M) = p ^ 4 * M by ring] at h1
    have h2 := hurwitzClassNumber_mul_prime_sq_sub hMz hp
    have hset : (p ^ 2 * M).divisors.filter (fun d ↦ d ^ 2 ∣ p ^ 2 * M ∧ ¬ p ∣ d) =
        M.divisors.filter (fun d ↦ d ^ 2 ∣ M ∧ ¬ p ∣ d) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨_, _⟩, hd2, hndvd⟩
        have hcop : Nat.Coprime (d ^ 2) (p ^ 2) :=
          ((Nat.Prime.coprime_iff_not_dvd hp).mpr hndvd).symm.pow 2 2
        have hd2M : d ^ 2 ∣ M := hcop.dvd_of_dvd_mul_left hd2
        exact ⟨⟨(dvd_pow_self d two_ne_zero).trans hd2M, hMz⟩, hd2M, hndvd⟩
      · rintro ⟨⟨_, _⟩, hd2M, hndvd⟩
        have hd2 : d ^ 2 ∣ p ^ 2 * M := dvd_mul_of_dvd_right hd2M (p ^ 2)
        exact ⟨⟨(dvd_pow_self d two_ne_zero).trans hd2, hM2⟩, hd2, hndvd⟩
    rw [hset] at h1
    have hterm : ∑ d ∈ M.divisors with d ^ 2 ∣ M ∧ ¬ p ∣ d,
        primHurwitz (p ^ 2 * (p ^ 2 * M / d ^ 2)) =
        (p : ℚ) * ∑ d ∈ M.divisors with d ^ 2 ∣ M ∧ ¬ p ∣ d,
          primHurwitz (p ^ 2 * (M / d ^ 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      obtain ⟨hd_div, hd2, hndvd⟩ := Finset.mem_filter.mp hd
      rw [Nat.mul_div_assoc _ hd2, show p ^ 2 * (p ^ 2 * (M / d ^ 2)) = p ^ 4 * (M / d ^ 2) by ring]
      set D := M / d ^ 2
      have hD0 : D ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hMz) hd2)
        (Nat.pos_of_dvd_of_pos hd2 (Nat.pos_of_ne_zero hMz))).ne'
      by_cases hDmod : D % 4 = 0 ∨ D % 4 = 3
      · exact primHurwitz_mul_prime_pow_four hD0 hDmod hp
      · have hD12 : D % 4 = 1 ∨ D % 4 = 2 := by omega
        have hp_odd : p % 2 = 1 := by
          rcases hp.eq_two_or_odd with rfl | hodd
          · have hdodd : d % 2 = 1 := by omega
            have hd2m : d ^ 2 % 4 = 1 := by
              obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k + 1 := ⟨d / 2, by omega⟩
              have : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
              omega
            have hMeq : M = d ^ 2 * D := (Nat.mul_div_cancel' hd2).symm
            have : M % 4 = D % 4 := by rw [hMeq, Nat.mul_mod, hd2m, one_mul, Nat.mod_mod]
            omega
          · exact hodd
        have hp2m : p ^ 2 % 4 = 1 := by
          obtain ⟨k, rfl⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by omega⟩
          have : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
          omega
        have hp4m : p ^ 4 % 4 = 1 := by
          rw [show p ^ 4 = p ^ 2 * p ^ 2 by ring, Nat.mul_mod, hp2m]
        have h12a : (p ^ 4 * D) % 4 = 1 ∨ (p ^ 4 * D) % 4 = 2 := by
          rw [Nat.mul_mod, hp4m, one_mul, Nat.mod_mod]; exact hD12
        have h12b : (p ^ 2 * D) % 4 = 1 ∨ (p ^ 2 * D) % 4 = 2 := by
          rw [Nat.mul_mod, hp2m, one_mul, Nat.mod_mod]; exact hD12
        rw [primHurwitz_eq_zero_of_mod_four h12a, primHurwitz_eq_zero_of_mod_four h12b, mul_zero]
    linear_combination h1 + hterm - (p : ℚ) * h2

/-- At a trace `p ∤ s` with `r ≥ 3`, `H(p² (4 p^{r-2} - s²)) = p H(4 p^{r-2} - s²)`. -/
private lemma hurwitzClassNumber_mul_prime_sq_of_trace {p r : ℕ} (hp : p.Prime) (hr : 3 ≤ r)
    {s : ℤ} (hs_lt : s ^ 2 ≤ 4 * ((p ^ (r - 2) : ℕ) : ℤ)) (hps : ¬ (p : ℤ) ∣ s) :
    hurwitzClassNumber (p ^ 2 * (4 * ((p ^ (r - 2) : ℕ) : ℤ) - s ^ 2).toNat) =
      (p : ℚ) * hurwitzClassNumber (4 * ((p ^ (r - 2) : ℕ) : ℤ) - s ^ 2).toNat := by
  set N := (4 * ((p ^ (r - 2) : ℕ) : ℤ) - s ^ 2).toNat
  have hpr : (p : ℤ) ∣ ((p ^ (r - 2) : ℕ) : ℤ) := by
    rw [Nat.cast_pow]; exact dvd_pow_self (p : ℤ) (by omega)
  have hN_pos : 0 < 4 * ((p ^ (r - 2) : ℕ) : ℤ) - s ^ 2 := by
    rcases hs_lt.lt_or_eq with h | h
    · omega
    · exfalso
      have hs2 : (p : ℤ) ∣ s ^ 2 := by
        rw [h]; exact dvd_mul_of_dvd_right hpr 4
      exact hps ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hs2)
  have hN0 : N ≠ 0 := by omega
  have hNZ : (N : ℤ) = 4 * ((p ^ (r - 2) : ℕ) : ℤ) - s ^ 2 := by omega
  have hpN : ¬ p ∣ N := by
    intro h
    have h' : (p : ℤ) ∣ (N : ℤ) := by exact_mod_cast h
    have hs2 : (p : ℤ) ∣ s ^ 2 := by
      have : s ^ 2 = 4 * ((p ^ (r - 2) : ℕ) : ℤ) - (N : ℤ) := by omega
      rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hpr 4) h'
    exact hps ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hs2)
  have hsub := hurwitzClassNumber_mul_prime_sq_sub hN0 hp
  have hset : N.divisors.filter (fun d ↦ d ^ 2 ∣ N ∧ ¬ p ∣ d) =
      N.divisors.filter (fun d ↦ d ^ 2 ∣ N) := by
    ext d; simp only [Finset.mem_filter, and_congr_right_iff]
    intro hd_div
    exact ⟨fun h ↦ h.1, fun hd2 ↦
      ⟨hd2, fun hpd ↦ hpN (hpd.trans (Nat.mem_divisors.mp hd_div).1)⟩⟩
  rw [hset] at hsub
  have hsum : ∑ d ∈ N.divisors with d ^ 2 ∣ N, primHurwitz (p ^ 2 * (N / d ^ 2)) =
      ((p : ℚ) - 1) * hurwitzClassNumber N := by
    rw [hurwitzClassNumber_eq_sum_primHurwitz hN0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd2 := (Finset.mem_filter.mp hd).2
    set D := N / d ^ 2
    have hD0 : D ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hd2)
      (Nat.pos_of_dvd_of_pos hd2 (Nat.pos_of_ne_zero hN0))).ne'
    have hNd2 : N = d ^ 2 * D := (Nat.mul_div_cancel' hd2).symm
    by_cases hDmod : D % 4 = 0 ∨ D % 4 = 3
    · refine primHurwitz_mul_prime_sq_of_split hD0 hDmod hp ?_
      rcases hp.eq_two_or_odd with rfl | hodd
      · left; refine ⟨rfl, ?_⟩
        have h8 : 8 ∣ 4 * 2 ^ (r - 2) := by
          obtain ⟨k, hk⟩ : ∃ k, r - 2 = k + 1 := ⟨r - 3, by omega⟩
          rw [hk, pow_succ]; exact ⟨2 ^ k, by ring⟩
        have hsodd : s % 2 = 1 := by omega
        have hs8 : s ^ 2 % 8 = 1 := by
          obtain ⟨k, rfl⟩ : ∃ k : ℤ, s = 2 * k + 1 := ⟨s / 2, by omega⟩
          rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · have : (2 * (m + m) + 1) ^ 2 = 8 * (2 * m ^ 2 + m) + 1 := by ring
            omega
          · have : (2 * (2 * m + 1) + 1) ^ 2 = 8 * (2 * m ^ 2 + 3 * m + 1) + 1 := by ring
            omega
        have hN8 : N % 8 = 7 := by
          have : (4 * ((2 ^ (r - 2) : ℕ) : ℤ)) % 8 = 0 := by
            obtain ⟨m, hm⟩ := h8
            have : (4 * ((2 ^ (r - 2) : ℕ) : ℤ)) = 8 * (m : ℤ) := by exact_mod_cast hm
            omega
          omega
        have hdodd : d % 2 = 1 := by
          by_contra hev
          have h2d : 2 ∣ d := by omega
          exact hpN (h2d.trans (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1)
        have hd8 : d ^ 2 % 8 = 1 := by
          obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k + 1 := ⟨d / 2, by omega⟩
          rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · have : (2 * (m + m) + 1) ^ 2 = 8 * (2 * m ^ 2 + m) + 1 := by ring
            omega
          · have : (2 * (2 * m + 1) + 1) ^ 2 = 8 * (2 * m ^ 2 + 3 * m + 1) + 1 := by ring
            omega
        have : N % 8 = D % 8 := by rw [hNd2, Nat.mul_mod, hd8, one_mul, Nat.mod_mod]
        omega
      · right; refine ⟨by omega, ?_⟩
        have hpd : ¬ p ∣ d := fun h ↦ hpN (h.trans (Nat.mem_divisors.mp
          (Finset.mem_filter.mp hd).1).1)
        obtain ⟨u, hu⟩ : ∃ u : ℤ, (p : ℤ) ∣ (d : ℤ) * u - 1 := by
          have hcop : IsCoprime (d : ℤ) (p : ℤ) :=
            ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd).symm.isCoprime
          obtain ⟨u, v, huv⟩ := hcop
          exact ⟨u, ⟨-v, by linarith⟩⟩
        refine ⟨u * s, ?_, ?_⟩
        · intro hpus
          rcases (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hpus with hpu | hps'
          · have h1 : (p : ℤ) ∣ 1 := by
              have : (1 : ℤ) = (d : ℤ) * u - ((d : ℤ) * u - 1) := by ring
              rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hpu _) hu
            exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp h1)
          · exact hps hps'
        · have hNdZ : (d : ℤ) ^ 2 * (D : ℤ) = 4 * ((p ^ (r - 2) : ℕ) : ℤ) - s ^ 2 := by
            rw [← hNZ]; exact_mod_cast hNd2.symm
          have hdu2 : (p : ℤ) ∣ (d : ℤ) ^ 2 * u ^ 2 - 1 := by
            have : (d : ℤ) ^ 2 * u ^ 2 - 1 = ((d : ℤ) * u - 1) * ((d : ℤ) * u + 1) := by ring
            rw [this]; exact dvd_mul_of_dvd_left hu _
          have hmul : (p : ℤ) ∣ (d : ℤ) ^ 2 * ((D : ℤ) + (u * s) ^ 2) := by
            have : (d : ℤ) ^ 2 * ((D : ℤ) + (u * s) ^ 2) =
                4 * ((p ^ (r - 2) : ℕ) : ℤ) + s ^ 2 * ((d : ℤ) ^ 2 * u ^ 2 - 1) := by
              linear_combination hNdZ
            rw [this]
            exact dvd_add (dvd_mul_of_dvd_right hpr 4) (dvd_mul_of_dvd_right hdu2 _)
          have hcop : IsCoprime (p : ℤ) ((d : ℤ) ^ 2) :=
            ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd).pow_right 2 |>.isCoprime
          exact hcop.dvd_of_dvd_mul_left hmul
    · have hD12 : D % 4 = 1 ∨ D % 4 = 2 := by omega
      have hp_odd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with rfl | hodd
        · have hdodd : d % 2 = 1 := by
            by_contra hev
            exact hpN ((by omega : 2 ∣ d).trans (Nat.mem_divisors.mp
              (Finset.mem_filter.mp hd).1).1)
          have hd4 : d ^ 2 % 4 = 1 := by
            obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k + 1 := ⟨d / 2, by omega⟩
            have : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
            omega
          have hN4 : N % 4 = 0 ∨ N % 4 = 3 := by
            have hs4 : s ^ 2 % 4 = 0 ∨ s ^ 2 % 4 = 1 := by
              rcases Int.even_or_odd s with ⟨m, rfl⟩ | ⟨m, rfl⟩
              · left; have : (m + m) ^ 2 = 4 * m ^ 2 := by ring
                omega
              · right; have : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
                omega
            omega
          have : N % 4 = D % 4 := by rw [hNd2, Nat.mul_mod, hd4, one_mul, Nat.mod_mod]
          omega
        · exact hodd
      have hp2m : p ^ 2 % 4 = 1 := by
        obtain ⟨k, rfl⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by omega⟩
        have : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
        omega
      have h12 : (p ^ 2 * D) % 4 = 1 ∨ (p ^ 2 * D) % 4 = 2 := by
        rw [Nat.mul_mod, hp2m, one_mul, Nat.mod_mod]; exact hD12
      rw [primHurwitz_eq_zero_of_mod_four h12, primHurwitz_eq_zero_of_mod_four hD12, mul_zero]
  linarith

end ConductorFormula

/-! ### 3. Exact Formula for `2 pʳ - ordHurwitzSum p r` -/

section OrdHurwitzSum

/-- Sum of `hurwitzClassNumber (4 pʳ - t²)` over ordinary traces `t² < 4 pʳ`, `p ∤ t`. -/
public def ordHurwitzSum (p r : ℕ) : ℚ :=
  ∑ t ∈ (Finset.Icc (-4 * ((p ^ r : ℕ) : ℤ)) (4 * (p ^ r : ℕ))).filter
      (fun t ↦ t ^ 2 < 4 * ((p ^ r : ℕ) : ℤ) ∧ ¬ (p : ℤ) ∣ t),
    hurwitzClassNumber (4 * ((p ^ r : ℕ) : ℤ) - t ^ 2).toNat

/-- Definitional expansion of `ordHurwitzSum`. -/
public theorem ordHurwitzSum_def (p r : ℕ) :
    ordHurwitzSum p r =
      ∑ t ∈ (Finset.Icc (-4 * ((p ^ r : ℕ) : ℤ)) (4 * (p ^ r : ℕ))).filter
          (fun t ↦ t ^ 2 < 4 * ((p ^ r : ℕ) : ℤ) ∧ ¬ (p : ℤ) ∣ t),
        hurwitzClassNumber (4 * ((p ^ r : ℕ) : ℤ) - t ^ 2).toNat := by rfl

private def fullHurwitzSum (q : ℕ) : ℚ :=
  ∑ t ∈ (Finset.Icc (-4 * (q : ℤ)) (4 * (q : ℤ))).filter
      (fun t ↦ t ^ 2 ≤ 4 * (q : ℤ)),
    hurwitzClassNumber (4 * (q : ℤ) - t ^ 2).toNat

private lemma sum_min_divisorsAntidiagonal_prime_pow {p r : ℕ} (hp : p.Prime) :
    (∑ x ∈ (p ^ r).divisorsAntidiagonal, ((min x.1 x.2 : ℕ) : ℚ)) =
      ∑ k ∈ Finset.range (r + 1), ((p ^ min k (r - k) : ℕ) : ℚ) := by
  refine Finset.sum_bij (fun x _ ↦ x.1.factorization p) (fun x hx ↦ ?_)
    (fun x hx y hy heq ↦ ?_) (fun k hk ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    obtain ⟨k, hkr, hx1⟩ := (Nat.dvd_prime_pow hp).mp ⟨x.2, hprod.symm⟩
    rw [hx1, hp.factorization_pow, Finsupp.single_eq_same]
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hkr)
  · obtain ⟨hpx, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    obtain ⟨hpy, _⟩ := Nat.mem_divisorsAntidiagonal.mp hy
    obtain ⟨kx, _, hkx⟩ := (Nat.dvd_prime_pow hp).mp ⟨x.2, hpx.symm⟩
    obtain ⟨ky, _, hky⟩ := (Nat.dvd_prime_pow hp).mp ⟨y.2, hpy.symm⟩
    rw [hkx, hky, hp.factorization_pow, hp.factorization_pow,
      Finsupp.single_eq_same, Finsupp.single_eq_same] at heq
    have hx1 : x.1 = y.1 := by rw [hkx, hky, heq]
    have hx1_ne : x.1 ≠ 0 := by rw [hkx]; exact pow_ne_zero _ hp.ne_zero
    have hx2 : x.2 = y.2 := mul_left_cancel₀ hx1_ne (by rw [hpx, ← hpy, hx1])
    exact Prod.ext hx1 hx2
  · have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine ⟨(p ^ k, p ^ (r - k)), Nat.mem_divisorsAntidiagonal.mpr
      ⟨by rw [← pow_add, Nat.add_sub_of_le hkr], pow_ne_zero r hp.ne_zero⟩, ?_⟩
    rw [hp.factorization_pow, Finsupp.single_eq_same]
  · obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    obtain ⟨k, hkr, hx1⟩ := (Nat.dvd_prime_pow hp).mp ⟨x.2, hprod.symm⟩
    have hx2 : x.2 = p ^ (r - k) := mul_left_cancel₀ (pow_ne_zero k hp.ne_zero)
      (by rw [← pow_add, Nat.add_sub_of_le hkr, ← hprod, hx1])
    rw [hx1, hx2, hp.factorization_pow, Finsupp.single_eq_same]
    rcases le_total k (r - k) with h | h
    · rw [min_eq_left h, min_eq_left (Nat.pow_le_pow_right hp.pos h)]
    · rw [min_eq_right h, min_eq_right (Nat.pow_le_pow_right hp.pos h)]

private lemma fullHurwitzSum_prime_pow_recurrence {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r) :
    fullHurwitzSum (p ^ r) =
      2 * ((p ^ r : ℕ) : ℚ) + (p : ℚ) * fullHurwitzSum (p ^ (r - 2)) := by
  have h1 := kronecker_hurwitz (p ^ r) (pow_pos hp.pos r)
  have h2 := kronecker_hurwitz (p ^ (r - 2)) (pow_pos hp.pos (r - 2))
  change fullHurwitzSum (p ^ r) = _ at h1
  change fullHurwitzSum (p ^ (r - 2)) = _ at h2
  rw [h1, h2, sum_min_divisorsAntidiagonal_prime_pow hp,
    sum_min_divisorsAntidiagonal_prime_pow hp]
  have hsig : ∀ m : ℕ, (ArithmeticFunction.sigma 1 (p ^ m) : ℚ) =
      ∑ k ∈ Finset.range (m + 1), ((p ^ k : ℕ) : ℚ) := fun m ↦ by
    rw [ArithmeticFunction.sigma_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
    simp
  rw [hsig r, hsig (r - 2)]
  have hσ_rec : (∑ k ∈ Finset.range (r + 1), ((p ^ k : ℕ) : ℚ)) -
      (p : ℚ) * (∑ k ∈ Finset.range (r - 2 + 1), ((p ^ k : ℕ) : ℚ)) =
      1 + ((p ^ r : ℕ) : ℚ) := by
    rw [Finset.mul_sum, show r + 1 = (r - 2 + 1) + 2 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ']
    have hshift : ∑ k ∈ Finset.range (r - 2 + 1), ((p ^ (k + 1) : ℕ) : ℚ) =
        ∑ k ∈ Finset.range (r - 2 + 1), (p : ℚ) * ((p ^ k : ℕ) : ℚ) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ', Nat.cast_mul]
    rw [hshift, show r - 2 + 1 + 1 = r by omega, pow_zero, Nat.cast_one]
    ring
  have hmin_rec : (∑ k ∈ Finset.range (r + 1), ((p ^ min k (r - k) : ℕ) : ℚ)) -
      (p : ℚ) * ∑ k ∈ Finset.range (r - 2 + 1),
        ((p ^ min k (r - 2 - k) : ℕ) : ℚ) = 2 := by
    rw [Finset.mul_sum, show r + 1 = (r - 2 + 1) + 2 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ']
    have hfirst : min 0 (r - 0) = 0 := by omega
    have hlast : min (r - 2 + 1 + 1) (r - (r - 2 + 1 + 1)) = 0 := by omega
    have hmid : ∑ k ∈ Finset.range (r - 2 + 1), ((p ^ min (k + 1) (r - (k + 1)) : ℕ) : ℚ) =
        ∑ k ∈ Finset.range (r - 2 + 1), (p : ℚ) * ((p ^ min k (r - 2 - k) : ℕ) : ℚ) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k < r - 2 + 1 := Finset.mem_range.mp hk
      have hm : min (k + 1) (r - (k + 1)) = min k (r - 2 - k) + 1 := by omega
      rw [hm, pow_succ', Nat.cast_mul]
    rw [hfirst, hlast, hmid, pow_zero, Nat.cast_one]
    ring
  linarith

private lemma two_mul_pow_sub_ordHurwitzSum_eq_sum_diff {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r) :
    2 * ((p ^ r : ℕ) : ℚ) - ordHurwitzSum p r =
      ∑ s ∈ (Finset.Icc (-4 * ((p ^ (r - 2) : ℕ) : ℤ)) (4 * (p ^ (r - 2) : ℕ))).filter
          (fun s ↦ s ^ 2 ≤ 4 * ((p ^ (r - 2) : ℕ) : ℤ)),
        (hurwitzClassNumber (p ^ 2 * (4 * ((p ^ (r - 2) : ℕ) : ℤ) - s ^ 2).toNat) -
          (p : ℚ) * hurwitzClassNumber (4 * ((p ^ (r - 2) : ℕ) : ℤ) - s ^ 2).toNat) := by
  have hrec := fullHurwitzSum_prime_pow_recurrence hp hr
  set I := Finset.Icc (-4 * ((p ^ r : ℕ) : ℤ)) (4 * (p ^ r : ℕ))
  set S := I.filter (fun t ↦ t ^ 2 ≤ 4 * ((p ^ r : ℕ) : ℤ))
  have hsplit : fullHurwitzSum (p ^ r) = ordHurwitzSum p r +
      ∑ t ∈ S.filter (fun t ↦ (p : ℤ) ∣ t),
        hurwitzClassNumber (4 * ((p ^ r : ℕ) : ℤ) - t ^ 2).toNat := by
    change ∑ t ∈ S, _ = _
    rw [← Finset.sum_filter_add_sum_filter_not S (fun t ↦ ¬ (p : ℤ) ∣ t)]
    congr 1
    · unfold ordHurwitzSum
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext t
      simp only [S, I, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨fun ⟨⟨hI, hle⟩, hnd⟩ ↦
          ⟨hI, lt_of_le_of_ne hle fun heq ↦ hnd ?_, hnd⟩,
        fun ⟨hI, hlt, hnd⟩ ↦ ⟨⟨hI, hlt.le⟩, hnd⟩⟩
      have hpr : (p : ℤ) ∣ ((p ^ r : ℕ) : ℤ) := by
        rw [Nat.cast_pow]; exact dvd_pow_self _ (by omega)
      exact (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (heq ▸ dvd_mul_of_dvd_right hpr 4)
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext t; simp
  have hdiv : ∑ t ∈ S.filter (fun t ↦ (p : ℤ) ∣ t),
      hurwitzClassNumber (4 * ((p ^ r : ℕ) : ℤ) - t ^ 2).toNat =
      ∑ s ∈ (Finset.Icc (-4 * ((p ^ (r - 2) : ℕ) : ℤ)) (4 * (p ^ (r - 2) : ℕ))).filter
          (fun s ↦ s ^ 2 ≤ 4 * ((p ^ (r - 2) : ℕ) : ℤ)),
        hurwitzClassNumber (p ^ 2 * (4 * ((p ^ (r - 2) : ℕ) : ℤ) - s ^ 2).toNat) := by
    have hpr2 : (p ^ r : ℕ) = p ^ 2 * p ^ (r - 2) := by
      rw [← pow_add, show 2 + (r - 2) = r by omega]
    have hppos : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have hp2pos : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
    refine Finset.sum_bij (fun t _ ↦ t / (p : ℤ)) (fun t ht ↦ ?_)
      (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_) (fun s hs ↦ ⟨(p : ℤ) * s, ?_, by
        rw [Int.mul_ediv_cancel_left _ hppos.ne']⟩) (fun t ht ↦ ?_)
    · obtain ⟨⟨_, hle⟩, ⟨s, rfl⟩⟩ := by simpa [S, I] using ht
      rw [Int.mul_ediv_cancel_left _ hppos.ne']
      rw [← Nat.cast_pow, hpr2, Nat.cast_mul, Nat.cast_pow, mul_pow] at hle
      have hsle : s ^ 2 ≤ 4 * ((p ^ (r - 2) : ℕ) : ℤ) := by nlinarith
      have hq : 1 ≤ ((p ^ (r - 2) : ℕ) : ℤ) := by
        exact_mod_cast Nat.one_le_pow (r - 2) p hp.pos
      have hsabs : -4 * ((p ^ (r - 2) : ℕ) : ℤ) ≤ s ∧
          s ≤ 4 * ((p ^ (r - 2) : ℕ) : ℤ) := ⟨by nlinarith, by nlinarith⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hsabs, hsle⟩
    · have h1 := (Finset.mem_filter.mp ht₁).2
      have h2 := (Finset.mem_filter.mp ht₂).2
      rw [← Int.mul_ediv_cancel' h1, ← Int.mul_ediv_cancel' h2, heq]
    · obtain ⟨_, hsle⟩ := Finset.mem_filter.mp hs
      have htle : ((p : ℤ) * s) ^ 2 ≤ 4 * ((p ^ r : ℕ) : ℤ) := by
        rw [hpr2, Nat.cast_mul, Nat.cast_pow, mul_pow]; nlinarith
      have hq : 1 ≤ ((p ^ r : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow r p hp.pos
      have htabs : -4 * ((p ^ r : ℕ) : ℤ) ≤ (p : ℤ) * s ∧
          (p : ℤ) * s ≤ 4 * ((p ^ r : ℕ) : ℤ) := ⟨by nlinarith, by nlinarith⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr htabs, htle⟩,
        dvd_mul_right _ _⟩
    · obtain ⟨_, ⟨s, rfl⟩⟩ := by simpa [S] using ht
      rw [Int.mul_ediv_cancel_left _ hppos.ne']
      congr 1
      have hsub : 4 * ((p ^ r : ℕ) : ℤ) - ((p : ℤ) * s) ^ 2 =
          ((p ^ 2 : ℕ) : ℤ) * (4 * ((p ^ (r - 2) : ℕ) : ℤ) - s ^ 2) := by
        rw [hpr2, Nat.cast_mul, Nat.cast_pow]; ring
      rw [hsub, Int.toNat_mul (by positivity) (by
        have hle := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
        rw [hpr2, Nat.cast_mul, Nat.cast_pow, mul_pow] at hle; nlinarith), Int.toNat_natCast]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  change _ = _ - (p : ℚ) * fullHurwitzSum (p ^ (r - 2))
  linarith

/-- Telescoping step (`r ≥ 4`):
`2 pʳ - ordHurwitzSum p r = 2 p^{r-2} - ordHurwitzSum p (r-2)`. -/
private lemma two_mul_pow_sub_ordHurwitzSum_step {p r : ℕ} (hp : p.Prime) (hr : 4 ≤ r) :
    2 * ((p ^ r : ℕ) : ℚ) - ordHurwitzSum p r =
      2 * ((p ^ (r - 2) : ℕ) : ℚ) - ordHurwitzSum p (r - 2) := by
  rw [two_mul_pow_sub_ordHurwitzSum_eq_sum_diff hp (by omega),
    two_mul_pow_sub_ordHurwitzSum_eq_sum_diff hp (by omega)]
  set T := (Finset.Icc (-4 * ((p ^ (r - 2) : ℕ) : ℤ)) (4 * (p ^ (r - 2) : ℕ))).filter
      (fun s ↦ s ^ 2 ≤ 4 * ((p ^ (r - 2) : ℕ) : ℤ))
  rw [← Finset.sum_filter_add_sum_filter_not T (fun s ↦ (p : ℤ) ∣ s)]
  have hzero : ∑ s ∈ T.filter (fun s ↦ ¬ (p : ℤ) ∣ s),
      (hurwitzClassNumber (p ^ 2 * (4 * ((p ^ (r - 2) : ℕ) : ℤ) - s ^ 2).toNat) -
        (p : ℚ) * hurwitzClassNumber (4 * ((p ^ (r - 2) : ℕ) : ℤ) - s ^ 2).toNat) = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    obtain ⟨hsT, hndvd⟩ := Finset.mem_filter.mp hs
    have hsle := (Finset.mem_filter.mp hsT).2
    rw [hurwitzClassNumber_mul_prime_sq_of_trace hp (by omega) hsle hndvd, sub_self]
  rw [hzero, add_zero]
  have hppos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hpr4 : (p ^ (r - 2) : ℕ) = p ^ 2 * p ^ (r - 4) := by
    rw [← pow_add, show 2 + (r - 4) = r - 2 by omega]
  have hr22 : r - 2 - 2 = r - 4 := by omega
  rw [hr22]
  refine Finset.sum_bij (fun s _ ↦ s / (p : ℤ)) (fun s hs ↦ ?_)
    (fun s₁ hs₁ s₂ hs₂ heq ↦ ?_) (fun u hu ↦ ⟨(p : ℤ) * u, ?_, by
      rw [Int.mul_ediv_cancel_left _ hppos.ne']⟩) (fun s hs ↦ ?_)
  · obtain ⟨⟨_, hle⟩, ⟨u, rfl⟩⟩ := by simpa [T] using hs
    rw [Int.mul_ediv_cancel_left _ hppos.ne']
    rw [← Nat.cast_pow, hpr4, Nat.cast_mul, Nat.cast_pow, mul_pow] at hle
    have hule : u ^ 2 ≤ 4 * ((p ^ (r - 4) : ℕ) : ℤ) := by nlinarith
    have hq : 1 ≤ ((p ^ (r - 4) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow (r - 4) p hp.pos
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩, hule⟩
  · have h1 := (Finset.mem_filter.mp hs₁).2
    have h2 := (Finset.mem_filter.mp hs₂).2
    rw [← Int.mul_ediv_cancel' h1, ← Int.mul_ediv_cancel' h2, heq]
  · obtain ⟨_, hule⟩ := Finset.mem_filter.mp hu
    have hsle : ((p : ℤ) * u) ^ 2 ≤ 4 * ((p ^ (r - 2) : ℕ) : ℤ) := by
      rw [hpr4, Nat.cast_mul, Nat.cast_pow, mul_pow]; nlinarith
    have hq : 1 ≤ ((p ^ (r - 2) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow (r - 2) p hp.pos
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩, hsle⟩, dvd_mul_right _ _⟩
  · obtain ⟨⟨_, hle⟩, ⟨u, rfl⟩⟩ := by simpa [T] using hs
    rw [Int.mul_ediv_cancel_left _ hppos.ne']
    rw [← Nat.cast_pow, hpr4, Nat.cast_mul, Nat.cast_pow, mul_pow] at hle
    have hule : u ^ 2 ≤ 4 * ((p ^ (r - 4) : ℕ) : ℤ) := by nlinarith
    set M := (4 * ((p ^ (r - 4) : ℕ) : ℤ) - u ^ 2).toNat
    have hsub : (4 * ((p ^ (r - 2) : ℕ) : ℤ) - ((p : ℤ) * u) ^ 2).toNat = p ^ 2 * M := by
      have heq : 4 * ((p ^ (r - 2) : ℕ) : ℤ) - ((p : ℤ) * u) ^ 2 =
          ((p ^ 2 : ℕ) : ℤ) * (4 * ((p ^ (r - 4) : ℕ) : ℤ) - u ^ 2) := by
        rw [hpr4, Nat.cast_mul, Nat.cast_pow]; ring
      rw [heq, Int.toNat_mul (by positivity) (by omega), Int.toNat_natCast]
    rw [hsub, show p ^ 2 * (p ^ 2 * M) = p ^ 4 * M by ring]
    have hMmod : M = 0 ∨ M % 4 = 0 ∨ M % 4 = 3 := by
      right
      have hu4 : u ^ 2 % 4 = 0 ∨ u ^ 2 % 4 = 1 := by
        rcases Int.even_or_odd u with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · left; have : (m + m) ^ 2 = 4 * m ^ 2 := by ring
          omega
        · right; have : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
          omega
      omega
    exact hurwitzClassNumber_pow_four_sub hMmod hp

private lemma two_mul_pow_sub_ordHurwitzSum_one {p : ℕ} (hp : p.Prime) :
    2 * ((p ^ 1 : ℕ) : ℚ) - ordHurwitzSum p 1 =
      if p ≤ 3 then 2 else hurwitzClassNumber (4 * p) := by
  by_cases hp3 : p ≤ 3
  · simp only [hp3, ↓reduceIte]
    have hp23 : p = 2 ∨ p = 3 := by
      have := hp.two_le; omega
    rcases hp23 with rfl | rfl <;> (unfold ordHurwitzSum; decide +kernel)
  · simp only [hp3, ↓reduceIte]
    have hp5 : 5 ≤ p := by
      rcases hp.eq_two_or_odd with rfl | hodd <;> omega
    have hkh := kronecker_hurwitz p hp.pos
    have hsig : ArithmeticFunction.sigma 1 p = p + 1 := by
      rw [ArithmeticFunction.sigma_apply, hp.divisors,
        Finset.sum_pair hp.one_lt.ne, pow_one, pow_one, add_comm]
    have hmin : (∑ x ∈ p.divisorsAntidiagonal, ((min x.1 x.2 : ℕ) : ℚ)) = 2 := by
      rw [show p = p ^ 1 by simp, sum_min_divisorsAntidiagonal_prime_pow hp]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num
    have hfull : fullHurwitzSum p = 2 * (p : ℚ) := by
      unfold fullHurwitzSum; rw [hkh, hsig, hmin]; push_cast; ring
    set I := Finset.Icc (-4 * (p : ℤ)) (4 * (p : ℤ))
    set S := I.filter (fun t ↦ t ^ 2 ≤ 4 * (p : ℤ))
    have hsplit : fullHurwitzSum p = ordHurwitzSum p 1 +
        ∑ t ∈ S.filter (fun t ↦ (p : ℤ) ∣ t),
          hurwitzClassNumber (4 * (p : ℤ) - t ^ 2).toNat := by
      change ∑ t ∈ S, _ = _
      rw [← Finset.sum_filter_add_sum_filter_not S (fun t ↦ ¬ (p : ℤ) ∣ t)]
      congr 1
      · unfold ordHurwitzSum
        refine Finset.sum_congr ?_ fun _ _ ↦ by simp only [pow_one]
        ext t
        simp only [S, I, pow_one, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨fun ⟨⟨hI, hle⟩, hnd⟩ ↦
            ⟨hI, lt_of_le_of_ne hle fun heq ↦ hnd ?_, hnd⟩,
          fun ⟨hI, hlt, hnd⟩ ↦ ⟨⟨hI, hlt.le⟩, hnd⟩⟩
        exact (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (heq ▸ dvd_mul_left _ 4)
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext t; simp
    have honly : S.filter (fun t ↦ (p : ℤ) ∣ t) = {0} := by
      ext t
      simp only [S, I, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hle⟩, ⟨k, rfl⟩⟩
        have hk0 : k = 0 := by
          by_contra hk
          have hk1 : 1 ≤ k ^ 2 := by nlinarith [sq_abs k, Int.one_le_abs hk]
          have : (p : ℤ) * k ^ 2 ≤ 4 :=
            le_of_mul_le_mul_left (by nlinarith) (by omega : (0 : ℤ) < p)
          nlinarith
        simp [hk0]
      · rintro rfl; exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, dvd_zero _⟩
    rw [honly, Finset.sum_singleton] at hsplit
    have h4p : (4 * (p : ℤ) - 0 ^ 2).toNat = 4 * p := by omega
    rw [h4p] at hsplit
    simp only [pow_one]
    linarith

private lemma two_mul_pow_sub_ordHurwitzSum_three {p : ℕ} (hp : p.Prime) :
    2 * ((p ^ 3 : ℕ) : ℚ) - ordHurwitzSum p 3 =
      if p ≤ 3 then 2 else hurwitzClassNumber (4 * p) := by
  by_cases hp3 : p ≤ 3
  · simp only [hp3, ↓reduceIte]
    have hp23 : p = 2 ∨ p = 3 := by have := hp.two_le; omega
    rcases hp23 with rfl | rfl <;> (unfold ordHurwitzSum; decide +kernel)
  · simp only [hp3, ↓reduceIte]
    rw [two_mul_pow_sub_ordHurwitzSum_eq_sum_diff hp (r := 3) (by decide)]
    have hp5 : 5 ≤ p := by
      rcases hp.eq_two_or_odd with rfl | hodd <;> omega
    set T := (Finset.Icc (-4 * ((p ^ 1 : ℕ) : ℤ)) (4 * (p ^ 1 : ℕ))).filter
        (fun s ↦ s ^ 2 ≤ 4 * ((p ^ 1 : ℕ) : ℤ))
    rw [← Finset.sum_filter_add_sum_filter_not T (fun s ↦ (p : ℤ) ∣ s)]
    have hzero : ∑ s ∈ T.filter (fun s ↦ ¬ (p : ℤ) ∣ s),
        (hurwitzClassNumber (p ^ 2 * (4 * ((p ^ 1 : ℕ) : ℤ) - s ^ 2).toNat) -
          (p : ℚ) * hurwitzClassNumber (4 * ((p ^ 1 : ℕ) : ℤ) - s ^ 2).toNat) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      obtain ⟨hsT, hndvd⟩ := Finset.mem_filter.mp hs
      have hsle := (Finset.mem_filter.mp hsT).2
      rw [hurwitzClassNumber_mul_prime_sq_of_trace hp (r := 3) (by decide) hsle hndvd, sub_self]
    rw [hzero, add_zero]
    have honly : T.filter (fun s ↦ (p : ℤ) ∣ s) = {0} := by
      ext s
      simp only [T, pow_one, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hle⟩, ⟨k, rfl⟩⟩
        have hk0 : k = 0 := by
          by_contra hk
          have hk1 : 1 ≤ k ^ 2 := by nlinarith [sq_abs k, Int.one_le_abs hk]
          have : (p : ℤ) * k ^ 2 ≤ 4 :=
            le_of_mul_le_mul_left (by nlinarith) (by omega : (0 : ℤ) < p)
          nlinarith
        simp [hk0]
      · rintro rfl; exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, dvd_zero _⟩
    rw [honly, Finset.sum_singleton]
    have h4p : (4 * ((p ^ 1 : ℕ) : ℤ) - 0 ^ 2).toNat = 4 * p := by simp; omega
    rw [h4p]
    have hsub := hurwitzClassNumber_mul_prime_sq_sub (N := 4 * p) (by omega) hp
    have hset : (4 * p).divisors.filter (fun d ↦ d ^ 2 ∣ 4 * p ∧ ¬ p ∣ d) =
        (4 * p).divisors.filter (fun d ↦ d ^ 2 ∣ 4 * p) := by
      ext d; simp only [Finset.mem_filter, and_congr_right_iff]
      refine fun _ ↦ ⟨fun h ↦ h.1, fun hd2 ↦ ⟨hd2, fun hpd ↦ ?_⟩⟩
      have hp2 : p ^ 2 ∣ 4 * p := (pow_dvd_pow_of_dvd hpd 2).trans hd2
      have : p ∣ 4 := (mul_dvd_mul_iff_right hp.ne_zero).mp (by simpa [sq, mul_comm] using hp2)
      have := Nat.le_of_dvd (by decide) this; omega
    rw [hset] at hsub
    have hsum : ∑ d ∈ (4 * p).divisors with d ^ 2 ∣ 4 * p,
        primHurwitz (p ^ 2 * (4 * p / d ^ 2)) = (p : ℚ) * hurwitzClassNumber (4 * p) := by
      rw [hurwitzClassNumber_eq_sum_primHurwitz (by omega), Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd2 := (Finset.mem_filter.mp hd).2
      have hds : d = 1 ∨ d = 2 := by
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
        have hcop : Nat.Coprime d p := (Nat.Prime.coprime_iff_not_dvd hp).mpr (fun hpd ↦ by
          have hp2 : p ^ 2 ∣ 4 * p := (pow_dvd_pow_of_dvd hpd 2).trans hd2
          have : p ∣ 4 :=
            (mul_dvd_mul_iff_right hp.ne_zero).mp (by simpa [sq, mul_comm] using hp2)
          have := Nat.le_of_dvd (by decide) this; omega) |>.symm
        have hd2_4 : d ^ 2 ∣ 4 := (hcop.pow_left 2).dvd_of_dvd_mul_right hd2
        have hle : d ^ 2 ≤ 4 := Nat.le_of_dvd (by decide) hd2_4
        have hdle : d ≤ 2 := by nlinarith
        interval_cases d <;> simp_all
      rcases hds with rfl | rfl
      · simp only [one_pow, Nat.div_one]
        exact primHurwitz_mul_prime_sq_of_ramified (by omega) (Or.inl (by omega)) hp
          (dvd_mul_left p 4) fun hp2 ↦ by
            have : p ∣ 4 :=
              (mul_dvd_mul_iff_right hp.ne_zero).mp (by simpa [sq, mul_comm] using hp2)
            have := Nat.le_of_dvd (by decide) this; omega
      · rw [show 4 * p / 2 ^ 2 = p by omega]
        by_cases hp4 : p % 4 = 3
        · exact primHurwitz_mul_prime_sq_of_ramified hp.ne_zero (Or.inr hp4) hp dvd_rfl
            fun hp2 ↦ by
              have : p * p ≤ p := Nat.le_of_dvd hp.pos (by simpa [sq] using hp2)
              nlinarith
        · have hp41 : p % 4 = 1 := by
            have := hp.eq_two_or_odd; omega
          have hp3m : (p ^ 2 * p) % 4 = 1 := by
            have : p ^ 2 % 4 = 1 := by rw [sq, Nat.mul_mod, hp41]
            rw [Nat.mul_mod, this, hp41]
          rw [primHurwitz_eq_zero_of_mod_four (Or.inl hp3m),
            primHurwitz_eq_zero_of_mod_four (Or.inl hp41), mul_zero]
    linarith

private lemma two_mul_pow_sub_ordHurwitzSum_two {p : ℕ} (hp : p.Prime) :
    2 * ((p ^ 2 : ℕ) : ℚ) - ordHurwitzSum p 2 =
      if 5 ≤ p then
        ((p : ℚ) - 1) / 6 + (2 / 3) * (1 - (jacobiSym (-3) p : ℚ)) +
          (1 / 2) * (1 - (jacobiSym (-4) p : ℚ))
      else 2 := by
  by_cases hp5 : 5 ≤ p
  · simp only [hp5, ↓reduceIte]
    rw [two_mul_pow_sub_ordHurwitzSum_eq_sum_diff hp (r := 2) le_rfl]
    have hp2 : p ≠ 2 := by omega
    have hset : (Finset.Icc (-4 * ((p ^ 0 : ℕ) : ℤ)) (4 * (p ^ 0 : ℕ))).filter
        (fun s ↦ s ^ 2 ≤ 4 * ((p ^ 0 : ℕ) : ℤ)) = {-2, -1, 0, 1, 2} := by
      ext s; simp only [pow_zero, Nat.cast_one, mul_one, Finset.mem_filter, Finset.mem_Icc,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro ⟨_, hs⟩; have : -2 ≤ s ∧ s ≤ 2 := ⟨by nlinarith, by nlinarith⟩; omega
      · rintro (rfl | rfl | rfl | rfl | rfl) <;> decide
    rw [Nat.sub_self, hset]
    have hsum5 (f : ℤ → ℚ) : ∑ x ∈ ({-2, -1, 0, 1, 2} : Finset ℤ), f x =
        f (-2) + f (-1) + f 0 + f 1 + f 2 := by
      simp [Finset.sum_insert, add_assoc]
    rw [hsum5]
    simp only [pow_zero, Nat.cast_one, mul_one]
    have h0 : (4 - (0 : ℤ) ^ 2).toNat = 4 := by decide
    have h1 : (4 - (1 : ℤ) ^ 2).toNat = 3 := by decide
    have hm1 : (4 - (-1 : ℤ) ^ 2).toNat = 3 := by decide
    have h2 : (4 - (2 : ℤ) ^ 2).toNat = 0 := by decide
    have hm2 : (4 - (-2 : ℤ) ^ 2).toNat = 0 := by decide
    rw [h0, h1, hm1, h2, hm2, mul_zero, hurwitzClassNumber_zero, hurwitzClassNumber_three,
      hurwitzClassNumber_four]
    have hH4p : hurwitzClassNumber (p ^ 2 * 4) =
        1 / 2 + ((p : ℚ) - (jacobiSym (-4) p : ℚ)) / 2 := by
      have hsub := hurwitzClassNumber_mul_prime_sq_sub (N := 4) (by decide) hp
      have hds : (4 : ℕ).divisors.filter (fun d ↦ d ^ 2 ∣ 4 ∧ ¬ p ∣ d) = {1, 2} := by
        ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hd4, _⟩, hd2, _⟩
          have : d ≤ 4 := Nat.le_of_dvd (by decide) hd4; interval_cases d <;> simp_all
        · rintro (rfl | rfl)
          · exact ⟨⟨by decide, by decide⟩, by decide, hp.not_dvd_one⟩
          · exact ⟨⟨by decide, by decide⟩, by decide,
              fun h ↦ by have := Nat.le_of_dvd (by decide) h; omega⟩
      rw [hds, Finset.sum_pair (by decide), one_pow, Nat.div_one, show 4 / 2 ^ 2 = 1 by decide,
        mul_one, primHurwitz_four_mul_prime_sq hp hp2, hurwitzClassNumber_four] at hsub
      have hp2m : p ^ 2 % 4 = 1 := by
        have hodd := hp.eq_two_or_odd; obtain ⟨k, rfl⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by omega⟩
        have : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
        omega
      rw [primHurwitz_eq_zero_of_mod_four (Or.inl hp2m), add_zero] at hsub; linarith
    have hH3p : hurwitzClassNumber (p ^ 2 * 3) =
        1 / 3 + ((p : ℚ) - (jacobiSym (-3) p : ℚ)) / 3 := by
      have hsub := hurwitzClassNumber_mul_prime_sq_sub (N := 3) (by decide) hp
      have hds : (3 : ℕ).divisors.filter (fun d ↦ d ^ 2 ∣ 3 ∧ ¬ p ∣ d) = {1} := by
        ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
        refine ⟨fun ⟨⟨hd3, _⟩, hd2, _⟩ ↦ by
            have : d ≤ 3 := Nat.le_of_dvd (by decide) hd3; interval_cases d <;> simp_all,
          fun h ↦ h ▸ ⟨⟨by decide, by decide⟩, by decide, hp.not_dvd_one⟩⟩
      rw [hds, Finset.sum_singleton, one_pow, Nat.div_one,
        primHurwitz_three_mul_prime_sq hp hp2, hurwitzClassNumber_three] at hsub; linarith
    rw [hH4p, hH3p]; ring
  · simp only [hp5, ↓reduceIte]
    have hp23 : p = 2 ∨ p = 3 := by
      have := hp.two_le; rcases hp.eq_two_or_odd with rfl | hodd <;> omega
    rcases hp23 with rfl | rfl <;> (unfold ordHurwitzSum; decide +kernel)

/-- **Exact value of `2 pʳ - ordHurwitzSum p r` for odd `r`**:
equals `2` for `p ∈ {2, 3}`, and `H(4 p)` for `p ≥ 5`. -/
public theorem two_mul_pow_sub_ordHurwitzSum_eq_of_odd {p r : ℕ} (hp : p.Prime) (hr : Odd r) :
    2 * ((p ^ r : ℕ) : ℚ) - ordHurwitzSum p r =
      if p ≤ 3 then 2 else hurwitzClassNumber (4 * p) := by
  obtain ⟨k, rfl⟩ := hr
  induction k with
  | zero => simpa using two_mul_pow_sub_ordHurwitzSum_one hp
  | succ k ih =>
    rcases k with _ | k
    · simpa using two_mul_pow_sub_ordHurwitzSum_three hp
    · rw [two_mul_pow_sub_ordHurwitzSum_step hp (by omega),
        show 2 * (k + 1 + 1) + 1 - 2 = 2 * (k + 1) + 1 by omega]; exact ih

/-- **Exact value of `2 pʳ - ordHurwitzSum p r` for even `r ≥ 2`**:
equals `2` for `p ∈ {2, 3}`, and
`(p - 1) / 6 + (2 / 3) (1 - (-3 / p)) + (1 / 2) (1 - (-4 / p))` for `p ≥ 5`. -/
public theorem two_mul_pow_sub_ordHurwitzSum_eq_of_even {p r : ℕ} (hp : p.Prime)
    (hr : Even r) (hr0 : 0 < r) :
    2 * ((p ^ r : ℕ) : ℚ) - ordHurwitzSum p r =
      if 5 ≤ p then
        ((p : ℚ) - 1) / 6 + (2 / 3) * (1 - (jacobiSym (-3) p : ℚ)) +
          (1 / 2) * (1 - (jacobiSym (-4) p : ℚ))
      else 2 := by
  obtain ⟨k, rfl⟩ := hr; rcases k with _ | k
  · omega
  · induction k with
    | zero => simpa using two_mul_pow_sub_ordHurwitzSum_two hp
    | succ k ih =>
      rw [two_mul_pow_sub_ordHurwitzSum_step hp (by omega),
        show (k + 1 + 1) + (k + 1 + 1) - 2 = (k + 1) + (k + 1) by omega]; exact ih (by omega)
end OrdHurwitzSum
end TauCeti
