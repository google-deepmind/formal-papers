module

public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
public import Mathlib.Algebra.Polynomial.Module.AEval

import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Module.PID
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Primary Rational Canonical Form and Endomorphism Centralizers

This module develops the quotient-polynomial intertwining theory of Frobenius companion matrices,
the existence and uniqueness up to permutation of primary Frobenius decompositions (primary rational
canonical forms) of linear endomorphisms over fields, and the resulting descriptions of
multiplicative orders, fixed-point subspaces, and endomorphism and automorphism centralizers.

## Main declarations

- `PaperLib.Polynomial.quotientSpanEquivFin`, `PaperLib.Polynomial.mulXLinearMap`,
  `PaperLib.Polynomial.quotientSpanXUnit`, `PaperLib.Polynomial.mulXLinearEquiv`: coordinate basis
  on `R[X] ⧸ Ideal.span {P}`, companion intertwining, and invertible `X`-multiplication API.
- `PaperLib.Polynomial.ker_mulXLinearMap_pow_sub_id_eq_bot_of_ne`,
  `PaperLib.Polynomial.ker_mulXLinearMap_X_sub_one_pow_sub_id`: fixed-point dichotomy on primary
  quotients.
- `PaperLib.Module.End.IsPrimaryFrobeniusDecomp`,
  `PaperLib.Module.End.exists_isPrimaryFrobeniusDecomp`,
  `PaperLib.Module.End.IsPrimaryFrobeniusDecomp.multiset_eq`,
  `PaperLib.Module.End.primaryFrobeniusBlocks`: primary Frobenius decompositions, existence, and
  uniqueness up to permutation.
- `PaperLib.Module.End.centralizerAlgEquivAEval`,
  `PaperLib.Module.End.commute_iff_exists_hom_matrix`,
  `PaperLib.Polynomial.quotientLinearEquivMulEquivUnits`,
  `PaperLib.Module.End.IsPrimaryFrobeniusDecomp.endCentralizerAlgEquiv`,
  `PaperLib.Module.End.IsPrimaryFrobeniusDecomp.autCentralizerMulEquiv`: centralizer
  characterizations and multiplicity-free product decompositions.
-/

public section

open Polynomial
open scoped DirectSum

/-! ### Companion matrix intertwining with quotient polynomial multiplication -/

namespace PaperLib.Polynomial

section CommRing

variable {R : Type*} [CommRing R]

/-- Canonical `R`-linear section `R[X] ⧸ Ideal.span {P} →ₗ[R] R[X]` taking each residue class to
its unique remainder modulo the monic polynomial `P`. -/
@[expose] noncomputable def quotientModByMonicLinearMap {P : R[X]} (hP : P.Monic) :
    (R[X] ⧸ Ideal.span {P}) →ₗ[R] R[X] :=
  (Submodule.liftQ ((Ideal.span {P}).restrictScalars R) (modByMonicHom P) fun _ hf ↦
    (mem_ker_modByMonic hP).mpr (Ideal.mem_span_singleton.mp hf)).comp
    (Submodule.Quotient.restrictScalarsEquiv R (Ideal.span {P} : Ideal R[X])).symm.toLinearMap

/-- Explicit `R`-linear equivalence `(R[X] ⧸ Ideal.span {P}) ≃ₗ[R] (Fin P.natDegree → R)` for monic
`P : R[X]`, sending `X ^ j.1` to `Pi.single j 1`. -/
@[expose] noncomputable def quotientSpanEquivFin {P : R[X]} (hP : P.Monic) :
    (R[X] ⧸ Ideal.span {P}) ≃ₗ[R] (Fin P.natDegree → R) where
  toFun x i := (quotientModByMonicLinearMap hP x).coeff i.val
  invFun v := Ideal.Quotient.mk (Ideal.span {P}) (∑ i : Fin P.natDegree, C (v i) * X ^ i.val)
  map_add' x y := _root_.funext fun i ↦ by rw [map_add, coeff_add, Pi.add_apply]
  map_smul' r x := _root_.funext fun i ↦ by
    rw [map_smul, AddMonoidAlgebra.coeff_smul_apply, Pi.smul_apply]; rfl
  left_inv x := by
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective x; nontriviality R
    have hdeg : (Q %ₘ P).degree < (P.natDegree : WithBot ℕ) :=
      (degree_eq_natDegree hP.ne_zero) ▸ degree_modByMonic_lt Q hP
    have hsum : (∑ i : Fin P.natDegree, C ((Q %ₘ P).coeff i.val) * X ^ i.val) = Q %ₘ P := by
      ext m; rw [Matrix.coeff_sum_fin_C_mul_X_pow]; split_ifs with hm
      · rfl
      · exact (coeff_eq_zero_of_degree_lt
          (lt_of_lt_of_le hdeg (WithBot.coe_le_coe.mpr (Nat.not_lt.mp hm)))).symm
    change Ideal.Quotient.mk (Ideal.span {P})
      (∑ i : Fin P.natDegree, C ((Q %ₘ P).coeff i.val) * X ^ i.val) = _
    rw [hsum, Ideal.Quotient.eq]
    exact Ideal.mem_span_singleton.mpr ⟨-(Q /ₘ P), by linear_combination modByMonic_add_div Q P⟩
  right_inv v := _root_.funext fun i ↦ by
    nontriviality R
    change ((∑ j : Fin P.natDegree, C (v j) * X ^ j.val) %ₘ P).coeff i.val = v i
    have hdeg : (∑ j : Fin P.natDegree, C (v j) * X ^ j.val).degree < P.degree :=
      (degree_eq_natDegree hP.ne_zero) ▸ degree_sum_fin_lt v
    rw [(modByMonic_eq_self_iff hP).mpr hdeg, Matrix.coeff_sum_fin_C_mul_X_pow, dite_eq_left i.isLt]

@[simp, grind =] lemma quotientSpanEquivFin_mk_apply {P : R[X]} (hP : P.Monic) (Q : R[X])
    (i : Fin P.natDegree) :
    quotientSpanEquivFin hP (Ideal.Quotient.mk (Ideal.span {P}) Q) i = (Q %ₘ P).coeff i.val := rfl

@[simp, grind =] lemma quotientSpanEquivFin_symm_apply {P : R[X]} (hP : P.Monic)
    (v : Fin P.natDegree → R) : (quotientSpanEquivFin hP).symm v =
      Ideal.Quotient.mk (Ideal.span {P}) (∑ i : Fin P.natDegree, C (v i) * X ^ i.val) := rfl

/-- `(quotientSpanEquivFin hP).symm` sends `Pi.single j 1` to the residue class of `X ^ j.1`. -/
theorem quotientSpanEquivFin_symm_single_one {P : R[X]} (hP : P.Monic)
    (j : Fin P.natDegree) : (quotientSpanEquivFin hP).symm (Pi.single j 1) =
      Ideal.Quotient.mk (Ideal.span {P}) (X ^ j.val) := by
  rw [quotientSpanEquivFin_symm_apply, Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, map_one, one_mul]
  · intro k _ hkj; rw [Pi.single_eq_of_ne hkj, map_zero, zero_mul]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- `quotientSpanEquivFin hP` maps `X ^ j.1` (`j : Fin P.natDegree`) to `Pi.single j 1`. -/
theorem quotientSpanEquivFin_mk_X_pow {P : R[X]} (hP : P.Monic) (j : Fin P.natDegree) :
    quotientSpanEquivFin hP (Ideal.Quotient.mk (Ideal.span {P}) (X ^ j.val)) = Pi.single j 1 := by
  rw [← quotientSpanEquivFin_symm_single_one hP j, LinearEquiv.apply_symm_apply]

/-- Multiplication by `X` as an `R`-linear endomorphism of `R[X] ⧸ Ideal.span {P}`. -/
@[expose] noncomputable def mulXLinearMap (P : R[X]) : Module.End R (R[X] ⧸ Ideal.span {P}) :=
  Algebra.lsmul R R (R[X] ⧸ Ideal.span {P}) (X : R[X])

@[simp, grind =] lemma mulXLinearMap_apply (P : R[X]) (x : R[X] ⧸ Ideal.span {P}) :
    mulXLinearMap P x = (X : R[X]) • x := rfl

lemma mulXLinearMap_mk (P Q : R[X]) :
    mulXLinearMap P (Ideal.Quotient.mk (Ideal.span {P}) Q) =
      Ideal.Quotient.mk (Ideal.span {P}) (X * Q) := rfl

lemma mulXLinearMap_pow_apply (P : R[X]) (n : ℕ) (x : R[X] ⧸ Ideal.span {P}) :
    (mulXLinearMap P ^ n) x = (X ^ n : R[X]) • x := by rw [mulXLinearMap, ← map_pow]; rfl

@[simp] lemma aeval_mulXLinearMap_apply (P Q : R[X]) (x : R[X] ⧸ Ideal.span {P}) :
    aeval (mulXLinearMap P) Q x = Q • x := by
  have hhom : aeval (mulXLinearMap P) = Algebra.lsmul R R (R[X] ⧸ Ideal.span {P}) :=
    algHom_ext (aeval_X (mulXLinearMap P))
  rw [hhom]; rfl

/-- Conjugating `mulXLinearMap P` by `quotientSpanEquivFin hP` yields the companion matrix. -/
@[simp] theorem conj_quotientSpanEquivFin_mulXLinearMap {P : R[X]} (hP : P.Monic) :
    (quotientSpanEquivFin hP).conj (mulXLinearMap P) =
      Matrix.mulVecLin (Matrix.companion P.natDegree P) := by
  apply LinearMap.toMatrixAlgEquiv'.injective
  rw [show Matrix.mulVecLin (Matrix.companion P.natDegree P) =
    Matrix.toLinAlgEquiv' (Matrix.companion P.natDegree P) from rfl,
    LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv']
  ext i j; nontriviality R
  rw [LinearMap.toMatrixAlgEquiv'_apply, LinearEquiv.conj_apply_apply,
    quotientSpanEquivFin_symm_single_one, mulXLinearMap_mk, ← pow_succ']
  by_cases hj : j.val + 1 < P.natDegree
  · change quotientSpanEquivFin hP
        (Ideal.Quotient.mk (Ideal.span {P}) (X ^ (⟨j.val + 1, hj⟩ : Fin P.natDegree).val)) i = _
    rw [quotientSpanEquivFin_mk_X_pow, Matrix.companion_apply, ite_eq_left hj, Pi.single_apply]
    simp only [Fin.ext_iff]
  · have hj_eq : j.val + 1 = P.natDegree := by have := j.isLt; omega
    have hP_sum : X ^ P.natDegree = P + ∑ k : Fin P.natDegree, C (-P.coeff k.val) * X ^ k.val := by
      ext m; rw [coeff_add, Matrix.coeff_sum_fin_C_mul_X_pow, coeff_X_pow]
      rcases lt_trichotomy m P.natDegree with hm | heq | hm
      · rw [ite_eq_right hm.ne, dite_eq_left hm, add_neg_cancel]
      · rw [heq, ite_eq_left rfl, dite_eq_right (Nat.lt_irrefl P.natDegree), add_zero,
          coeff_natDegree, hP.leadingCoeff]
      · rw [ite_eq_right hm.ne', dite_eq_right (Nat.not_lt.mpr hm.le), add_zero]
        exact (coeff_eq_zero_of_natDegree_lt hm).symm
    rw [hj_eq, hP_sum, map_add,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self P), zero_add,
      ← quotientSpanEquivFin_symm_apply hP (fun k ↦ -P.coeff k.val), LinearEquiv.apply_symm_apply,
      Matrix.companion_apply, ite_eq_right hj]

/-- Scalar multiplication by `X` on `R[X] ⧸ Ideal.span {P}` intertwines with `Matrix.companion`. -/
theorem quotientSpanEquivFin_X_smul {P : R[X]} (hP : P.Monic) (x : R[X] ⧸ Ideal.span {P}) :
    quotientSpanEquivFin hP ((X : R[X]) • x) =
      Matrix.mulVecLin (Matrix.companion P.natDegree P) (quotientSpanEquivFin hP x) := by
  rw [← conj_quotientSpanEquivFin_mulXLinearMap hP, LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_apply_apply, mulXLinearMap_apply]

/-- The residue class of `X` in `R[X] ⧸ Ideal.span {P}` is a unit iff `IsUnit (P.coeff 0)`. -/
theorem isUnit_quotient_mk_X_iff (P : R[X]) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {P}) X) ↔ IsUnit (P.coeff 0) := by
  constructor
  · rintro ⟨u, hu⟩; obtain ⟨Q, hQ⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : R[X] ⧸ Ideal.span {P})
    have hmul : Ideal.Quotient.mk (Ideal.span {P}) (X * Q) = 1 := by
      rw [map_mul, ← hu, hQ, Units.mul_inv]
    obtain ⟨S, hS⟩ := Ideal.mem_span_singleton.mp
      (Ideal.Quotient.eq.mp (hmul.trans (map_one _).symm))
    have hc0 := congrArg (fun f : R[X] ↦ f.coeff 0) hS
    rw [coeff_sub, mul_coeff_zero, coeff_X_zero, zero_mul, AddMonoidAlgebra.coeff_one_zero,
      zero_sub, mul_coeff_zero] at hc0
    exact isUnit_iff_exists_inv.mpr ⟨-S.coeff 0, by linear_combination hc0⟩
  · intro h0; let u : Rˣ := h0.unit
    have hC : C (P.coeff 0) * C (↑u⁻¹ : R) = 1 := by
      rw [← h0.unit_spec, ← map_mul, Units.mul_inv, map_one]
    have hmk : Ideal.Quotient.mk (Ideal.span {P}) X *
        Ideal.Quotient.mk (Ideal.span {P}) (-C (↑u⁻¹ : R) * P.divX) = 1 := by
      rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {P})), Ideal.Quotient.eq]
      refine Ideal.mem_span_singleton.mpr ⟨-C (↑u⁻¹ : R), ?_⟩
      calc X * (-C (↑u⁻¹ : R) * P.divX) - 1
          = -C (↑u⁻¹ : R) * (X * P.divX + C (P.coeff 0)) +
              (C (P.coeff 0) * C (↑u⁻¹ : R) - 1) := by ring
        _ = P * -C (↑u⁻¹ : R) := by rw [X_mul_divX_add, hC, sub_self, add_zero, mul_comm]
    exact isUnit_iff_exists_inv.mpr ⟨_, hmk⟩

/-- Residue class of `X` as a unit in `(R[X] ⧸ Ideal.span {P})ˣ` when `IsUnit (P.coeff 0)`. -/
@[expose] noncomputable def quotientSpanXUnit {P : R[X]} (h0 : IsUnit (P.coeff 0)) :
    (R[X] ⧸ Ideal.span {P})ˣ := ((isUnit_quotient_mk_X_iff P).mpr h0).unit

@[simp, grind =] lemma val_quotientSpanXUnit {P : R[X]} (h0 : IsUnit (P.coeff 0)) :
    (quotientSpanXUnit h0 : R[X] ⧸ Ideal.span {P}) = Ideal.Quotient.mk (Ideal.span {P}) X :=
  IsUnit.unit_spec _

/-- `X`-multiplication as an `R`-linear automorphism of `R[X] ⧸ Ideal.span {P}`. -/
@[expose] noncomputable def mulXLinearEquiv {P : R[X]} (h0 : IsUnit (P.coeff 0)) :
    (R[X] ⧸ Ideal.span {P}) ≃ₗ[R] (R[X] ⧸ Ideal.span {P}) :=
  LinearMap.GeneralLinearGroup.generalLinearEquiv R (R[X] ⧸ Ideal.span {P})
    (Units.map (Algebra.lsmul R R (R[X] ⧸ Ideal.span {P})).toMonoidHom (quotientSpanXUnit h0))

@[simp, grind =] lemma mulXLinearEquiv_apply {P : R[X]} (h0 : IsUnit (P.coeff 0))
    (x : R[X] ⧸ Ideal.span {P}) : mulXLinearEquiv h0 x = (X : R[X]) • x := by
  obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective x
  change (quotientSpanXUnit h0 : R[X] ⧸ Ideal.span {P}) • Ideal.Quotient.mk (Ideal.span {P}) Q = _
  rw [smul_eq_mul, val_quotientSpanXUnit]; rfl

@[simp] lemma toLinearMap_mulXLinearEquiv {P : R[X]} (h0 : IsUnit (P.coeff 0)) :
    (mulXLinearEquiv h0).toLinearMap = mulXLinearMap P := LinearMap.ext (mulXLinearEquiv_apply h0)

@[simp] lemma mulXLinearEquiv_symm_apply {P : R[X]} (h0 : IsUnit (P.coeff 0))
    (x : R[X] ⧸ Ideal.span {P}) :
    (mulXLinearEquiv h0).symm x = (↑(quotientSpanXUnit h0)⁻¹ : R[X] ⧸ Ideal.span {P}) * x := rfl

lemma mulXLinearEquiv_pow_apply {P : R[X]} (h0 : IsUnit (P.coeff 0)) (n : ℕ)
    (x : R[X] ⧸ Ideal.span {P}) : (mulXLinearEquiv h0 ^ n) x = (X ^ n : R[X]) • x := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_smul]; rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, mulXLinearEquiv_apply, smul_smul, ← pow_succ']

/-- `orderOf (mulXLinearEquiv h0)` equals `orderOf (quotientSpanXUnit h0)`. -/
theorem orderOf_mulXLinearEquiv_eq_orderOf_quotientSpanXUnit {P : R[X]}
    (h0 : IsUnit (P.coeff 0)) : orderOf (mulXLinearEquiv h0) = orderOf (quotientSpanXUnit h0) := by
  refine orderOf_eq_orderOf_iff.mpr fun n ↦ ?_
  have h1 : ∀ x : R[X] ⧸ Ideal.span {P},
      (X ^ n : R[X]) • x = (quotientSpanXUnit h0 ^ n : (R[X] ⧸ Ideal.span {P})ˣ) * x := fun x ↦ by
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Units.val_pow_eq_pow_val, val_quotientSpanXUnit, ← map_pow]; rfl
  refine ⟨fun hn ↦ Units.ext ?_, fun hn ↦ LinearEquiv.ext fun x ↦ ?_⟩
  · have hev := LinearEquiv.congr_fun hn 1; rwa [mulXLinearEquiv_pow_apply, h1, mul_one] at hev
  · rw [mulXLinearEquiv_pow_apply, h1, hn, Units.val_one, one_mul]; rfl

/-- `orderOf (mulXLinearEquiv h0)` equals `orderOf (Ideal.Quotient.mk (Ideal.span {P}) X)`. -/
theorem orderOf_mulXLinearEquiv_eq_orderOf_mk_X {P : R[X]} (h0 : IsUnit (P.coeff 0)) :
    orderOf (mulXLinearEquiv h0) = orderOf (Ideal.Quotient.mk (Ideal.span {P}) X) := by
  rw [orderOf_mulXLinearEquiv_eq_orderOf_quotientSpanXUnit, ← orderOf_units, val_quotientSpanXUnit]

/-- `orderOf (mulXLinearEquiv h0)` equals `orderOf (Matrix.companion P.natDegree P)`. -/
theorem orderOf_mulXLinearEquiv_eq_orderOf_companion {P : R[X]} (hP : P.Monic)
    (h0 : IsUnit (P.coeff 0)) :
    orderOf (mulXLinearEquiv h0) = orderOf (Matrix.companion P.natDegree P) := by
  refine orderOf_eq_orderOf_iff.mpr fun n ↦ ?_
  have hp : (quotientSpanEquivFin hP).conjRingEquiv (mulXLinearMap P ^ n) =
      Matrix.toLinAlgEquiv' (Matrix.companion P.natDegree P ^ n) := by
    rw [map_pow, map_pow]; congr 1; exact conj_quotientSpanEquivFin_mulXLinearMap hP
  have heq : mulXLinearEquiv h0 ^ n = 1 ↔ mulXLinearMap P ^ n = 1 :=
    ⟨fun hn ↦ LinearMap.ext fun x ↦ by
      simpa [mulXLinearMap_pow_apply, mulXLinearEquiv_pow_apply] using LinearEquiv.congr_fun hn x,
    fun hn ↦ LinearEquiv.ext fun x ↦ by
      simpa [mulXLinearEquiv_pow_apply, mulXLinearMap_pow_apply] using LinearMap.congr_fun hn x⟩
  rw [heq, ← map_eq_one_iff (quotientSpanEquivFin hP).conjRingEquiv
    (quotientSpanEquivFin hP).conjRingEquiv.injective, hp,
    map_eq_one_iff Matrix.toLinAlgEquiv' Matrix.toLinAlgEquiv'.injective]

/-- `orderOf (mulXLinearEquiv h0)` equals `orderOf (Matrix.companionGL d P h0)`. -/
theorem orderOf_mulXLinearEquiv_eq_orderOf_companionGL {d : ℕ} {P : R[X]} (hP : P.Monic)
    (hd : P.natDegree = d + 1) (h0 : IsUnit (P.coeff 0)) :
    orderOf (mulXLinearEquiv h0) = orderOf (Matrix.companionGL d P h0) := by
  rw [orderOf_mulXLinearEquiv_eq_orderOf_companion hP h0, hd, ← orderOf_units,
    Matrix.coe_companionGL]

end CommRing

/-! ### Fixed-point subspace of `X`-multiplication on primary polynomial quotients -/

section Field

variable {K : Type*} [Field K]

/-- Over a field `K`, `P.coeff 0` is a unit if and only if `P.eval 0 ≠ 0`. -/
theorem isUnit_coeff_zero_iff_eval_zero_ne_zero (P : K[X]) :
    IsUnit (P.coeff 0) ↔ P.eval 0 ≠ 0 := by rw [isUnit_iff_ne_zero, coeff_zero_eq_eval_zero]

/-- Powers of distinct monic irreducible polynomials over a field are coprime. -/
theorem isCoprime_pow_of_monic_irreducible_ne {P Q : K[X]} (hPm : P.Monic) (hPi : Irreducible P)
    (hQm : Q.Monic) (hQi : Irreducible Q) (hPQ : P ≠ Q) (a b : ℕ) : IsCoprime (P ^ a) (Q ^ b) :=
  ((Irreducible.coprime_iff_not_dvd hPi).mpr fun hdvd ↦ hPQ (eq_of_monic_of_associated hPm hQm
    (associated_of_dvd_dvd hdvd (Irreducible.dvd_symm hPi hQi hdvd)))).pow

lemma mem_ker_mulXLinearMap_sub_id_iff {f : K[X]} {x : K[X] ⧸ Ideal.span {f}} :
    x ∈ LinearMap.ker (mulXLinearMap f - LinearMap.id) ↔ (X : K[X]) • x = x := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, mulXLinearMap_apply, sub_eq_zero]

/-- For monic irreducible `P ≠ X - 1`, `mulXLinearMap (P ^ e) - id` has trivial kernel. -/
theorem ker_mulXLinearMap_pow_sub_id_eq_bot_of_ne {P : K[X]} {e : ℕ} (hPm : P.Monic)
    (hPi : Irreducible P) (hP1 : P ≠ X - 1) :
    LinearMap.ker (mulXLinearMap (P ^ e) - LinearMap.id) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx; obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [mem_ker_mulXLinearMap_sub_id_iff] at hx
  have hcop : IsCoprime (X - 1 : K[X]) (P ^ e) := by
    simpa only [pow_one] using isCoprime_pow_of_monic_irreducible_ne
      (by simpa only [map_one] using monic_X_sub_C (1 : K))
      (by simpa only [map_one] using irreducible_X_sub_C (1 : K)) hPm hPi hP1.symm 1 e
  have hsub : Ideal.Quotient.mk (Ideal.span {P ^ e}) ((X - 1) * Q) = 0 := by
    rw [sub_mul, one_mul, map_sub, sub_eq_zero]; exact hx
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hsub ⊢
  exact hcop.symm.dvd_of_dvd_mul_left hsub

/-- For monic irreducible `P ≠ X - 1`, `LinearMap.ker (mulXLinearMap (P ^ e) - id)` has dim `0`. -/
@[simp] theorem finrank_ker_mulXLinearMap_pow_sub_id_of_ne {P : K[X]} {e : ℕ} (hPm : P.Monic)
    (hPi : Irreducible P) (hP1 : P ≠ X - 1) :
    Module.finrank K (LinearMap.ker (mulXLinearMap (P ^ e) - LinearMap.id)) = 0 := by
  rw [ker_mulXLinearMap_pow_sub_id_eq_bot_of_ne hPm hPi hP1, finrank_bot]

/-- For monic irreducible `P ≠ X - 1`, `LinearMap.ker (mulXLinearMap (P ^ e) - id)` has card `1`. -/
theorem natCard_ker_mulXLinearMap_pow_sub_id_of_ne {P : K[X]} {e : ℕ} (hPm : P.Monic)
    (hPi : Irreducible P) (hP1 : P ≠ X - 1) :
    Nat.card (LinearMap.ker (mulXLinearMap (P ^ e) - LinearMap.id)) = 1 := by
  rw [ker_mulXLinearMap_pow_sub_id_eq_bot_of_ne hPm hPi hP1]; exact Nat.card_unique

private lemma mk_X_sub_one_pow_pred_ne_zero {e : ℕ} (he : 0 < e) :
    (Ideal.Quotient.mk (Ideal.span {(X - 1 : K[X]) ^ e}) ((X - 1) ^ (e - 1))) ≠ 0 := fun h0 ↦ by
  have hmon : (X - 1 : K[X]).Monic := by simpa only [map_one] using monic_X_sub_C (1 : K)
  have hdeg1 : (X - 1 : K[X]).natDegree = 1 := by
    simpa only [map_one] using natDegree_X_sub_C (1 : K)
  have hle := natDegree_le_of_dvd
    (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0))
    ((hmon.pow (e - 1)).ne_zero)
  rw [natDegree_pow, natDegree_pow, hdeg1, mul_one, mul_one] at hle; omega

/-- For `0 < e`, `ker (mulXLinearMap ((X - 1) ^ e) - id)` is the `K`-line of `(X - 1) ^ (e - 1)`. -/
theorem ker_mulXLinearMap_X_sub_one_pow_sub_id {e : ℕ} (he : 0 < e) :
    LinearMap.ker (mulXLinearMap ((X - 1 : K[X]) ^ e) - LinearMap.id) =
      Submodule.span K
        {Ideal.Quotient.mk (Ideal.span {(X - 1 : K[X]) ^ e}) ((X - 1) ^ (e - 1))} := by
  ext x; rw [mem_ker_mulXLinearMap_sub_id_iff, Submodule.mem_span_singleton]
  obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hpow : (X - 1 : K[X]) ^ e = (X - 1) * (X - 1) ^ (e - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel he]
  have hne1 : (X - 1 : K[X]) ≠ 0 := by simpa only [map_one] using X_sub_C_ne_zero (1 : K)
  constructor
  · intro hx
    have hsub : Ideal.Quotient.mk (Ideal.span {(X - 1 : K[X]) ^ e}) ((X - 1) * Q) = 0 := by
      rw [sub_mul, one_mul, map_sub, sub_eq_zero]; exact hx
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hpow,
      mul_dvd_mul_iff_left hne1] at hsub
    obtain ⟨S, rfl⟩ := hsub
    obtain ⟨T, hT⟩ : (X - 1 : K[X]) ∣ S - C (S.eval 1) := by
      rw [← C_1, dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, sub_self]
    refine ⟨S.eval 1, ?_⟩
    have hd : (X - 1) ^ (e - 1) * S =
        C (S.eval 1) * (X - 1 : K[X]) ^ (e - 1) + (X - 1 : K[X]) ^ e * T := by
      rw [hpow]; linear_combination (X - 1 : K[X]) ^ (e - 1) * hT
    rw [hd, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨T, rfl⟩),
      add_zero, ← smul_eq_C_mul]; rfl
  · rintro ⟨c, hc⟩; rw [← hc, smul_comm]; congr 1
    change Ideal.Quotient.mk (Ideal.span {(X - 1 : K[X]) ^ e}) (X * (X - 1) ^ (e - 1)) = _
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]; exact ⟨1, by rw [mul_one, hpow]; ring⟩

/-- For `0 < e`, `LinearMap.ker (mulXLinearMap ((X - 1) ^ e) - LinearMap.id)` has dim `1`. -/
@[simp] theorem finrank_ker_mulXLinearMap_X_sub_one_pow_sub_id {e : ℕ} (he : 0 < e) :
    Module.finrank K (LinearMap.ker (mulXLinearMap ((X - 1 : K[X]) ^ e) - LinearMap.id)) = 1 := by
  rw [ker_mulXLinearMap_X_sub_one_pow_sub_id he,
    finrank_span_singleton (mk_X_sub_one_pow_pred_ne_zero he)]

/-- For `0 < e`, `LinearMap.ker (mulXLinearMap ((X - 1) ^ e) - LinearMap.id)` has cardinality
`Nat.card K`. -/
theorem natCard_ker_mulXLinearMap_X_sub_one_pow_sub_id {e : ℕ} (he : 0 < e) :
    Nat.card (LinearMap.ker (mulXLinearMap ((X - 1 : K[X]) ^ e) - LinearMap.id)) = Nat.card K := by
  rw [ker_mulXLinearMap_X_sub_one_pow_sub_id he]
  exact (Nat.card_congr
    (LinearEquiv.toSpanNonzeroSingleton K _ _ (mk_X_sub_one_pow_pred_ne_zero he)).toEquiv).symm

end Field

end PaperLib.Polynomial

/-! ### Primary rational canonical form decomposition and uniqueness -/

namespace PaperLib.Module.End

section PrimaryFrobeniusDecomp

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A tuple `(P i, e i)` (`i : Fin s`) is a *primary Frobenius decomposition* of `φ` if each `P i`
is monic irreducible, `0 < e i`, and
`Module.AEval K V φ ≃ₗ[K[X]] ∀ i, K[X] ⧸ Ideal.span {P i ^ e i}`. -/
@[expose] def IsPrimaryFrobeniusDecomp (φ : _root_.Module.End K V) {s : ℕ} (P : Fin s → K[X])
    (e : Fin s → ℕ) : Prop :=
  (∀ i, (P i).Monic) ∧ (∀ i, Irreducible (P i)) ∧ (∀ i, 0 < e i) ∧
    Nonempty (_root_.Module.AEval K V φ ≃ₗ[K[X]] ∀ i : Fin s, K[X] ⧸ Ideal.span {P i ^ e i})

section DecompAPI

variable {φ : _root_.Module.End K V} {s : ℕ} {P : Fin s → K[X]} {e : Fin s → ℕ}

@[grind =] lemma isPrimaryFrobeniusDecomp_iff : IsPrimaryFrobeniusDecomp φ P e ↔
    (∀ i, (P i).Monic) ∧ (∀ i, Irreducible (P i)) ∧ (∀ i, 0 < e i) ∧
      Nonempty (_root_.Module.AEval K V φ ≃ₗ[K[X]]
        ∀ i : Fin s, K[X] ⧸ Ideal.span {P i ^ e i}) := Iff.rfl

lemma IsPrimaryFrobeniusDecomp.monic (h : IsPrimaryFrobeniusDecomp φ P e) (i : Fin s) :
    (P i).Monic := h.1 i

lemma IsPrimaryFrobeniusDecomp.irreducible (h : IsPrimaryFrobeniusDecomp φ P e) (i : Fin s) :
    Irreducible (P i) := h.2.1 i

lemma IsPrimaryFrobeniusDecomp.pos (h : IsPrimaryFrobeniusDecomp φ P e) (i : Fin s) :
    0 < e i := h.2.2.1 i

/-- Chosen `K[X]`-linear equivalence from `Module.AEval K V φ` to the primary quotient product. -/
@[expose] noncomputable def IsPrimaryFrobeniusDecomp.equiv (h : IsPrimaryFrobeniusDecomp φ P e) :
    _root_.Module.AEval K V φ ≃ₗ[K[X]] ∀ i : Fin s, K[X] ⧸ Ideal.span {P i ^ e i} := h.2.2.2.some

/-- Induced `K`-linear equivalence intertwining `φ` with coordinatewise `X`-multiplication. -/
noncomputable def IsPrimaryFrobeniusDecomp.linearEquivPi (h : IsPrimaryFrobeniusDecomp φ P e) :
    V ≃ₗ[K] ∀ i : Fin s, K[X] ⧸ Ideal.span {P i ^ e i} :=
  (_root_.Module.AEval.of K V φ).trans (h.equiv.restrictScalars K)

lemma IsPrimaryFrobeniusDecomp.linearEquivPi_apply_endo (h : IsPrimaryFrobeniusDecomp φ P e)
    (v : V) (i : Fin s) :
    h.linearEquivPi (φ v) i = Polynomial.mulXLinearMap (P i ^ e i) (h.linearEquivPi v i) := by
  have hx : _root_.Module.AEval.of K V φ (φ v) = (X : K[X]) • _root_.Module.AEval.of K V φ v :=
    (_root_.Module.AEval.X_smul_of φ v).symm
  change h.equiv (_root_.Module.AEval.of K V φ (φ v)) i =
    (X : K[X]) • h.equiv (_root_.Module.AEval.of K V φ v) i
  rw [hx, map_smul, Pi.smul_apply]

lemma IsPrimaryFrobeniusDecomp.linearEquivPi_aeval (h : IsPrimaryFrobeniusDecomp φ P e)
    (Q : K[X]) (v : V) (i : Fin s) : h.linearEquivPi (aeval φ Q v) i =
      aeval (Polynomial.mulXLinearMap (P i ^ e i)) Q (h.linearEquivPi v i) := by
  rw [Polynomial.aeval_mulXLinearMap_apply]
  have hq : _root_.Module.AEval.of K V φ (aeval φ Q v) = Q • _root_.Module.AEval.of K V φ v :=
    _root_.Module.AEval.of_aeval_smul φ Q v
  change h.equiv (_root_.Module.AEval.of K V φ (aeval φ Q v)) i =
    Q • h.equiv (_root_.Module.AEval.of K V φ v) i
  rw [hq, map_smul, Pi.smul_apply]

lemma IsPrimaryFrobeniusDecomp.finiteDimensional (h : IsPrimaryFrobeniusDecomp φ P e) :
    FiniteDimensional K V := by
  have : ∀ i : Fin s, FiniteDimensional K (K[X] ⧸ Ideal.span {P i ^ e i}) := fun i ↦
    ((h.monic i).pow (e i)).finite_quotient
  exact h.linearEquivPi.symm.finiteDimensional

/-- Reindexing a primary Frobenius decomposition along a permutation `σ : Fin s₁ ≃ Fin s`. -/
theorem IsPrimaryFrobeniusDecomp.reindex {s₁ : ℕ} (h : IsPrimaryFrobeniusDecomp φ P e)
    (σ : Fin s₁ ≃ Fin s) : IsPrimaryFrobeniusDecomp φ (P ∘ σ) (e ∘ σ) :=
  ⟨fun i ↦ h.monic (σ i), fun i ↦ h.irreducible (σ i), fun i ↦ h.pos (σ i),
    ⟨h.equiv.trans (LinearEquiv.piCongrLeft K[X] (fun j ↦ K[X] ⧸ Ideal.span {P j ^ e j}) σ).symm⟩⟩

end DecompAPI

/-- Primary Frobenius decompositions transfer across intertwining `K`-linear equivalences. -/
theorem isPrimaryFrobeniusDecomp_of_linearEquiv {W : Type*} [AddCommGroup W] [Module K W]
    {φ₁ : _root_.Module.End K V} {φ₂ : _root_.Module.End K W} (E : V ≃ₗ[K] W)
    (hE : ∀ v, E (φ₁ v) = φ₂ (E v)) {s : ℕ} (P : Fin s → K[X]) (e : Fin s → ℕ) :
    IsPrimaryFrobeniusDecomp φ₁ P e ↔ IsPrimaryFrobeniusDecomp φ₂ P e := by
  let eAE : _root_.Module.AEval K V φ₁ ≃ₗ[K[X]] _root_.Module.AEval K W φ₂ :=
    LinearEquiv.ofAEval φ₁ (E.trans (_root_.Module.AEval.of K W φ₂)) fun v ↦ by
      change _root_.Module.AEval.of K W φ₂ (E (φ₁ v)) =
        (X : K[X]) • _root_.Module.AEval.of K W φ₂ (E v)
      rw [hE v, _root_.Module.AEval.X_smul_of]; rfl
  exact ⟨fun ⟨hm, hi, hp, ⟨e₁⟩⟩ ↦ ⟨hm, hi, hp, ⟨eAE.symm.trans e₁⟩⟩,
    fun ⟨hm, hi, hp, ⟨e₂⟩⟩ ↦ ⟨hm, hi, hp, ⟨eAE.trans e₂⟩⟩⟩

/-- Primary Frobenius decompositions are invariant under `K`-linear conjugation `E.conj φ`. -/
theorem isPrimaryFrobeniusDecomp_conj_iff {W : Type*} [AddCommGroup W] [Module K W] (E : V ≃ₗ[K] W)
    (φ : _root_.Module.End K V) {s : ℕ} (P : Fin s → K[X]) (e : Fin s → ℕ) :
    IsPrimaryFrobeniusDecomp (E.conj φ) P e ↔ IsPrimaryFrobeniusDecomp φ P e :=
  (isPrimaryFrobeniusDecomp_of_linearEquiv E
    (fun v ↦ by rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]) P e).symm

/-- `X`-multiplication on `K[X] ⧸ Ideal.span {P ^ e}` has primary Frobenius block `(![P], ![e])`. -/
theorem isPrimaryFrobeniusDecomp_mulXLinearMap {P : K[X]} {e : ℕ} (hPm : P.Monic)
    (hPi : Irreducible P) (he : 0 < e) :
    IsPrimaryFrobeniusDecomp (Polynomial.mulXLinearMap (P ^ e)) ![P] ![e] := by
  let e1 : (K[X] ⧸ Ideal.span {P ^ e}) ≃ₗ[K[X]]
      ∀ i : Fin 1, K[X] ⧸ Ideal.span {(![P] i) ^ (![e] i)} :=
    { toFun := fun x i ↦ Fin.cases x (fun j ↦ Fin.elim0 j) i, invFun := fun f ↦ f 0
      map_add' := fun _ _ ↦ funext fun i ↦ by fin_cases i; rfl
      map_smul' := fun _ _ ↦ funext fun i ↦ by fin_cases i; rfl
      left_inv := fun _ ↦ rfl, right_inv := fun f ↦ funext fun i ↦ by fin_cases i; rfl }
  exact ⟨fun i ↦ by fin_cases i; exact hPm, fun i ↦ by fin_cases i; exact hPi,
    fun i ↦ by fin_cases i; exact he,
    ⟨(LinearEquiv.ofAEval (Polynomial.mulXLinearMap (P ^ e))
        (LinearEquiv.refl K _) fun _ ↦ rfl).trans
      e1⟩⟩

/-- The companion matrix endomorphism of `P ^ e` has primary Frobenius block `(![P], ![e])`. -/
theorem isPrimaryFrobeniusDecomp_companion {P : K[X]} {e : ℕ} (hPm : P.Monic)
    (hPi : Irreducible P) (he : 0 < e) :
    IsPrimaryFrobeniusDecomp (Matrix.mulVecLin (Matrix.companion ((P ^ e).natDegree) (P ^ e)))
      ![P] ![e] := by
  rw [← Polynomial.conj_quotientSpanEquivFin_mulXLinearMap (hPm.pow e),
    isPrimaryFrobeniusDecomp_conj_iff]
  exact isPrimaryFrobeniusDecomp_mulXLinearMap hPm hPi he

/-- Every linear endomorphism of a finite-dimensional `K`-space admits a primary Frobenius
decomposition. -/
theorem exists_isPrimaryFrobeniusDecomp [FiniteDimensional K V] (φ : _root_.Module.End K V) :
    ∃ (s : ℕ) (P : Fin s → K[X]) (e : Fin s → ℕ), IsPrimaryFrobeniusDecomp φ P e := by
  have htor : _root_.Module.IsTorsion K[X] (_root_.Module.AEval K V φ) := fun x ↦
    ⟨⟨LinearMap.charpoly φ, mem_nonZeroDivisors_of_ne_zero (LinearMap.charpoly_monic φ).ne_zero⟩,
      (_root_.Module.AEval.of K V φ).symm.injective (by simp [LinearMap.aeval_self_charpoly])⟩
  obtain ⟨ι, hfin, p, hp, exp, ⟨eDS⟩⟩ := _root_.Module.equiv_directSum_of_isTorsion (R := K[X]) htor
  let q : ι → K[X] := fun i ↦ p i * C (p i).leadingCoeff⁻¹
  have hu : ∀ i, IsUnit (C (p i).leadingCoeff⁻¹) := fun i ↦
    isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr (hp i).ne_zero)).isUnit
  have hspan : ∀ i, Ideal.span ({p i ^ exp i} : Set K[X]) = Ideal.span {q i ^ exp i} := fun i ↦
    Ideal.span_singleton_eq_span_singleton.mpr
      ⟨((hu i).pow (exp i)).unit, by simp only [IsUnit.unit_spec, q, mul_pow]⟩
  let ιPos := {i : ι // 0 < exp i}
  let eFin : Fin (Fintype.card ιPos) ≃ ιPos := (Fintype.equivFin ιPos).symm
  let P : Fin (Fintype.card ιPos) → K[X] := fun j ↦ q (eFin j).val
  let e : Fin (Fintype.card ιPos) → ℕ := fun j ↦ exp (eFin j).val
  have hsymm : ∀ (i : ι) (hi : 0 < exp i), Ideal.span ({p i ^ exp i} : Set K[X]) =
      Ideal.span {P (eFin.symm ⟨i, hi⟩) ^ e (eFin.symm ⟨i, hi⟩)} := fun i hi ↦ by
    dsimp only [P, e]; rw [eFin.apply_symm_apply, hspan i]
  let e1 : (⨁ i : ι, K[X] ⧸ Ideal.span {p i ^ exp i}) ≃ₗ[K[X]]
      ∀ j : Fin (Fintype.card ιPos), K[X] ⧸ Ideal.span {P j ^ e j} :=
    (DFinsupp.linearEquivFunOnFintype (R := K[X])).trans
      { toFun := fun f j ↦ Submodule.quotEquivOfEq _ _ (hspan (eFin j).val) (f (eFin j).val)
        invFun := fun g i ↦ if hi : 0 < exp i then
          (Submodule.quotEquivOfEq _ _ (hsymm i hi)).symm (g (eFin.symm ⟨i, hi⟩)) else 0
        map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
        map_smul' := fun _ _ ↦ funext fun _ ↦ by
          simp only [RingHom.id_apply, Pi.smul_apply, map_smul]
        left_inv := fun f ↦ funext fun i ↦ by
          by_cases hi : 0 < exp i
          · dsimp only; rw [dite_eq_left hi]
            have hc : ∀ (x : ιPos) (_ : x = ⟨i, hi⟩)
                (h1 : Ideal.span ({p i ^ exp i} : Set K[X]) = Ideal.span {q x.val ^ exp x.val}),
                (Submodule.quotEquivOfEq _ _ h1).symm
                  (Submodule.quotEquivOfEq _ _ (hspan x.val) (f x.val)) = f i := by
              rintro ⟨i', hi'⟩ ⟨rfl⟩ h1; simp
            exact hc (eFin (eFin.symm ⟨i, hi⟩)) (eFin.apply_symm_apply ⟨i, hi⟩) (hsymm i hi)
          · simp only [hi, ↓reduceDIte]
            have htop : Ideal.span ({p i ^ exp i} : Set K[X]) = ⊤ := by
              rw [Nat.eq_zero_of_not_pos hi, pow_zero, Ideal.span_singleton_one]
            obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (f i); rw [← hg]
            exact (Ideal.Quotient.eq_zero_iff_mem.mpr (htop ▸ Submodule.mem_top)).symm
        right_inv := fun g ↦ funext fun j ↦ by
          dsimp only; rw [dite_eq_left (eFin j).property]
          have hc : ∀ (k : Fin (Fintype.card ιPos)) (_ : k = j)
              (h1 : Ideal.span ({p (eFin j).val ^ exp (eFin j).val} : Set K[X]) =
                Ideal.span {P k ^ e k}),
              Submodule.quotEquivOfEq _ _ (hspan (eFin j).val)
                ((Submodule.quotEquivOfEq _ _ h1).symm (g k)) = g j := by
            rintro k rfl h1; simp [P, e]
          exact hc (eFin.symm ⟨(eFin j).val, (eFin j).property⟩) (eFin.symm_apply_apply j) _ }
  exact ⟨Fintype.card ιPos, P, e, fun j ↦ monic_mul_leadingCoeff_inv (hp (eFin j).val).ne_zero,
    fun j ↦ (associated_mul_unit_right _ _ (hu (eFin j).val)).irreducible_iff.mp (hp (eFin j).val),
    fun j ↦ (eFin j).property, ⟨eDS.trans e1⟩⟩

private lemma finrank_ker_aeval_mulX_pow_self {P : K[X]} (hPm : P.Monic) (e k : ℕ) :
    _root_.Module.finrank K (LinearMap.ker (aeval (Polynomial.mulXLinearMap (P ^ e)) (P ^ k))) =
      min k e * P.natDegree := by
  have : FiniteDimensional K (K[X] ⧸ Ideal.span {P ^ e}) := (hPm.pow e).finite_quotient
  rcases le_or_gt e k with hek | hke
  · rw [min_eq_right hek]
    have htop : LinearMap.ker (aeval (Polynomial.mulXLinearMap (P ^ e)) (P ^ k)) = ⊤ := by
      rw [eq_top_iff]; intro x _; obtain ⟨S, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [LinearMap.mem_ker, Polynomial.aeval_mulXLinearMap_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton.mpr (dvd_mul_of_dvd_left (pow_dvd_pow P hek) S))
    rw [htop, finrank_top, finrank_quotient_span_eq_natDegree, natDegree_pow]
  · rw [min_eq_left hke.le]
    have hle : Ideal.span ({P ^ e} : Set K[X]) ≤ Ideal.span {P ^ (e - k)} :=
      Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow P (Nat.sub_le e k))
    let π := (Ideal.Quotient.factorₐ K hle).toLinearMap
    have hker : LinearMap.ker π =
        LinearMap.ker (aeval (Polynomial.mulXLinearMap (P ^ e)) (P ^ k)) := by
      ext x; obtain ⟨S, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [LinearMap.mem_ker, LinearMap.mem_ker, Polynomial.aeval_mulXLinearMap_apply]
      change Ideal.Quotient.mk (Ideal.span {P ^ (e - k)}) S = 0 ↔
        Ideal.Quotient.mk (Ideal.span {P ^ e}) (P ^ k * S) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem,
        Ideal.mem_span_singleton, Ideal.mem_span_singleton,
        show P ^ e = P ^ k * P ^ (e - k) by rw [← pow_add, Nat.add_sub_of_le hke.le],
        mul_dvd_mul_iff_left (pow_ne_zero k hPm.ne_zero)]
    have hrn := LinearMap.finrank_range_add_finrank_ker π
    rw [LinearMap.range_eq_top.mpr (Ideal.Quotient.factor_surjective hle), finrank_top, hker,
      finrank_quotient_span_eq_natDegree, finrank_quotient_span_eq_natDegree, natDegree_pow,
      natDegree_pow] at hrn
    have : e * P.natDegree = (e - k) * P.natDegree + k * P.natDegree := by
      rw [← add_mul, Nat.sub_add_cancel hke.le]
    omega

private lemma finrank_ker_aeval_mulX_pow_of_ne {P Q : K[X]} (hPm : P.Monic) (hPi : Irreducible P)
    (hQm : Q.Monic) (hQi : Irreducible Q) (hPQ : P ≠ Q) (e k : ℕ) :
    _root_.Module.finrank K
      (LinearMap.ker (aeval (Polynomial.mulXLinearMap (P ^ e)) (Q ^ k))) = 0 := by
  have hbot : LinearMap.ker (aeval (Polynomial.mulXLinearMap (P ^ e)) (Q ^ k)) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx; obtain ⟨S, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [LinearMap.mem_ker, Polynomial.aeval_mulXLinearMap_apply] at hx
    change Ideal.Quotient.mk (Ideal.span {P ^ e}) (Q ^ k * S) = 0 at hx
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx ⊢
    exact (Polynomial.isCoprime_pow_of_monic_irreducible_ne hQm hQi hPm hPi
      (Ne.symm hPQ) k e).symm.dvd_of_dvd_mul_left hx
  rw [hbot, finrank_bot]

private def kerIntertwineEquivPi {ι : Type*} {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module K (M i)] (E : V ≃ₗ[K] ∀ i, M i) (T : _root_.Module.End K V)
    (S : ∀ i, _root_.Module.End K (M i)) (hinter : ∀ v i, E (T v) i = S i (E v i)) :
    LinearMap.ker T ≃ₗ[K] ∀ i, LinearMap.ker (S i) where
  toFun v i := ⟨E v.val i, by
    rw [LinearMap.mem_ker, ← hinter v.val i, LinearMap.mem_ker.mp v.property, map_zero,
        Pi.zero_apply]⟩
  invFun w := ⟨E.symm fun i ↦ (w i).val, by
    rw [LinearMap.mem_ker]; apply E.injective; ext i
    rw [map_zero, Pi.zero_apply, hinter, E.apply_symm_apply, LinearMap.mem_ker.mp (w i).property]⟩
  map_add' _ _ := funext fun _ ↦ Subtype.ext (by simp)
  map_smul' _ _ := funext fun _ ↦ Subtype.ext (by simp)
  left_inv v := Subtype.ext (E.symm_apply_apply v.val)
  right_inv w := funext fun i ↦ Subtype.ext (congrFun (E.apply_symm_apply _) i)

/-- Any two primary Frobenius decompositions of `φ` yield the same multiset of `(P i, e i)`
pairs. -/
theorem IsPrimaryFrobeniusDecomp.multiset_eq {φ : _root_.Module.End K V} {s₁ s₂ : ℕ}
    {P₁ : Fin s₁ → K[X]} {e₁ : Fin s₁ → ℕ} {P₂ : Fin s₂ → K[X]} {e₂ : Fin s₂ → ℕ}
    (h₁ : IsPrimaryFrobeniusDecomp φ P₁ e₁) (h₂ : IsPrimaryFrobeniusDecomp φ P₂ e₂) :
    Multiset.ofList (List.ofFn fun i ↦ (P₁ i, e₁ i)) =
      Multiset.ofList (List.ofFn fun j ↦ (P₂ j, e₂ j)) := by
  classical
  have hker : ∀ {s : ℕ} {P : Fin s → K[X]} {e : Fin s → ℕ} (h : IsPrimaryFrobeniusDecomp φ P e)
      {Q : K[X]} (hQm : Q.Monic) (hQi : Irreducible Q) (k : ℕ),
      _root_.Module.finrank K (LinearMap.ker (aeval φ (Q ^ k))) =
        ∑ i : Fin s, if P i = Q then min k (e i) * Q.natDegree else 0 := by
    intro s P e h Q hQm hQi k
    have : ∀ i : Fin s, FiniteDimensional K
        (LinearMap.ker (aeval (Polynomial.mulXLinearMap (P i ^ e i)) (Q ^ k))) := fun i ↦ by
      have := ((h.monic i).pow (e i)).finite_quotient; infer_instance
    rw [(kerIntertwineEquivPi h.linearEquivPi (aeval φ (Q ^ k))
      (fun i ↦ aeval (Polynomial.mulXLinearMap (P i ^ e i)) (Q ^ k))
      (h.linearEquivPi_aeval (Q ^ k))).finrank_eq, _root_.Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hPQ : P i = Q
    · rw [ite_eq_left hPQ, hPQ, finrank_ker_aeval_mulX_pow_self hQm (e i) k]
    · rw [ite_eq_right hPQ, finrank_ker_aeval_mulX_pow_of_ne (h.monic i) (h.irreducible i)
        hQm hQi hPQ (e i) k]
  have htail : ∀ {s : ℕ} {P : Fin s → K[X]} {e : Fin s → ℕ} (h : IsPrimaryFrobeniusDecomp φ P e)
      {Q : K[X]} (hQm : Q.Monic) (hQi : Irreducible Q) (k : ℕ),
      (Finset.univ.filter fun i : Fin s ↦ P i = Q ∧ k < e i).card =
        (_root_.Module.finrank K (LinearMap.ker (aeval φ (Q ^ (k + 1)))) -
          _root_.Module.finrank K (LinearMap.ker (aeval φ (Q ^ k)))) / Q.natDegree := by
    intro s P e h Q hQm hQi k; rw [hker h hQm hQi (k + 1), hker h hQm hQi k]
    have hsum : (∑ i : Fin s, if P i = Q then min (k + 1) (e i) * Q.natDegree else 0) =
        (∑ i : Fin s, if P i = Q then min k (e i) * Q.natDegree else 0) +
          (Finset.univ.filter fun i : Fin s ↦ P i = Q ∧ k < e i).card * Q.natDegree := by
      rw [Finset.card_eq_sum_ones, Finset.sum_mul, one_mul, Finset.sum_filter,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hPQ : P i = Q
      · by_cases hlt : k < e i
        · simp only [hPQ, hlt, and_self, ↓reduceIte, min_eq_left (by omega : k + 1 ≤ e i),
            min_eq_left hlt.le, add_mul, one_mul]
        · simp only [hPQ, hlt, and_false, ↓reduceIte, min_eq_right (by omega : e i ≤ k + 1),
            min_eq_right (Nat.not_lt.mp hlt), add_zero]
      · simp only [hPQ, false_and, ↓reduceIte, add_zero]
    rw [hsum, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hQi.natDegree_pos]
  ext ⟨Q, m⟩; by_cases hgood : Q.Monic ∧ Irreducible Q ∧ 0 < m
  · rcases hgood with ⟨hQm, hQi, hm_pos⟩
    have hc : ∀ {s : ℕ} {P : Fin s → K[X]} {e : Fin s → ℕ} (_ : IsPrimaryFrobeniusDecomp φ P e),
        (Multiset.ofList (List.ofFn fun i ↦ (P i, e i))).count (Q, m) =
          (Finset.univ.filter fun i : Fin s ↦ P i = Q ∧ m - 1 < e i).card -
            (Finset.univ.filter fun i : Fin s ↦ P i = Q ∧ m < e i).card := fun {s P e} _ ↦ by
      rw [Multiset.coe_count, List.count_ofFn]; simp only [Prod.mk.injEq]
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin s ↦ P i = Q ∧ e i = m)
          (Finset.univ.filter fun i : Fin s ↦ P i = Q ∧ m < e i) :=
        Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega
      have hunion : (Finset.univ.filter fun i : Fin s ↦ P i = Q ∧ m - 1 < e i) =
          (Finset.univ.filter fun i : Fin s ↦ P i = Q ∧ e i = m) ∪
            (Finset.univ.filter fun i : Fin s ↦ P i = Q ∧ m < e i) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        exact ⟨fun ⟨hpq, hlt⟩ ↦ by have := Nat.eq_or_lt_of_le (Nat.le_of_pred_lt hlt); tauto,
          fun h ↦ h.elim (fun ⟨hpq, heq⟩ ↦ ⟨hpq, by omega⟩) (fun ⟨hpq, hlt⟩ ↦ ⟨hpq, by omega⟩)⟩
      rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.add_sub_cancel]
    rw [hc h₁, hc h₂, htail h₁ hQm hQi (m - 1), htail h₂ hQm hQi (m - 1),
      htail h₁ hQm hQi m, htail h₂ hQm hQi m]
  · have h0 : ∀ {s : ℕ} {P : Fin s → K[X]} {e : Fin s → ℕ} (h : IsPrimaryFrobeniusDecomp φ P e),
        (Multiset.ofList (List.ofFn fun i ↦ (P i, e i))).count (Q, m) = 0 := fun h ↦ by
      rw [Multiset.coe_count, List.count_ofFn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro i _ hi; rcases Prod.mk.inj hi with ⟨rfl, rfl⟩
      exact hgood ⟨h.monic i, h.irreducible i, h.pos i⟩
    rw [h0 h₁, h0 h₂]

/-- Any two primary Frobenius decompositions of `φ` differ by a bijection of their index types. -/
theorem IsPrimaryFrobeniusDecomp.exists_perm_equiv {φ : _root_.Module.End K V} {s₁ s₂ : ℕ}
    {P₁ : Fin s₁ → K[X]} {e₁ : Fin s₁ → ℕ} {P₂ : Fin s₂ → K[X]} {e₂ : Fin s₂ → ℕ}
    (h₁ : IsPrimaryFrobeniusDecomp φ P₁ e₁) (h₂ : IsPrimaryFrobeniusDecomp φ P₂ e₂) :
    ∃ σ : Fin s₁ ≃ Fin s₂, (∀ i, P₂ (σ i) = P₁ i) ∧ (∀ i, e₂ (σ i) = e₁ i) := by
  classical
  have hm := h₁.multiset_eq h₂
  have hfib : ∀ x : K[X] × ℕ,
      {i : Fin s₁ // (P₁ i, e₁ i) = x} ≃ {j : Fin s₂ // (P₂ j, e₂ j) = x} := fun x ↦ by
    apply Fintype.equivOfCardEq; have hc := congrArg (Multiset.count x) hm
    rw [Multiset.coe_count, Multiset.coe_count, List.count_ofFn, List.count_ofFn] at hc
    simpa only [Fintype.card_subtype, eq_comm] using hc
  exact ⟨Equiv.ofFiberEquiv hfib, fun i ↦ (Prod.mk.inj (Equiv.ofFiberEquiv_map hfib i)).1,
    fun i ↦ (Prod.mk.inj (Equiv.ofFiberEquiv_map hfib i)).2⟩

/-- Canonical multiset of primary Frobenius blocks `(P i, e i)` of `φ : Module.End K V`. -/
@[expose] noncomputable def primaryFrobeniusBlocks [FiniteDimensional K V]
    (φ : _root_.Module.End K V) : Multiset (K[X] × ℕ) :=
  Multiset.ofList (List.ofFn fun i : Fin (exists_isPrimaryFrobeniusDecomp φ).choose ↦
    ((exists_isPrimaryFrobeniusDecomp φ).choose_spec.choose i,
      (exists_isPrimaryFrobeniusDecomp φ).choose_spec.choose_spec.choose i))

/-- `primaryFrobeniusBlocks` is invariant under `K`-linear conjugation `E.conj φ`. -/
theorem primaryFrobeniusBlocks_conj {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K V] [FiniteDimensional K W] (E : V ≃ₗ[K] W) (φ : _root_.Module.End K V) :
    primaryFrobeniusBlocks (E.conj φ) = primaryFrobeniusBlocks φ := by
  obtain ⟨s, P, e, h⟩ := exists_isPrimaryFrobeniusDecomp φ
  have h1 : primaryFrobeniusBlocks φ = Multiset.ofList (List.ofFn fun i ↦ (P i, e i)) :=
    (exists_isPrimaryFrobeniusDecomp φ).choose_spec.choose_spec.choose_spec.multiset_eq h
  have h2 : primaryFrobeniusBlocks (E.conj φ) = Multiset.ofList (List.ofFn fun i ↦ (P i, e i)) :=
    (exists_isPrimaryFrobeniusDecomp (E.conj φ)).choose_spec.choose_spec.choose_spec.multiset_eq
      ((isPrimaryFrobeniusDecomp_conj_iff E φ P e).mpr h)
  rw [h1, h2]

section Consequences

variable {φ : _root_.Module.End K V} {s : ℕ} {P : Fin s → K[X]} {e : Fin s → ℕ}

/-- Every primary Frobenius decomposition `(P, e)` of `φ` realizes `primaryFrobeniusBlocks φ`. -/
theorem IsPrimaryFrobeniusDecomp.primaryFrobeniusBlocks_eq [FiniteDimensional K V]
    (h : IsPrimaryFrobeniusDecomp φ P e) :
    primaryFrobeniusBlocks φ = Multiset.ofList (List.ofFn fun i ↦ (P i, e i)) :=
  (exists_isPrimaryFrobeniusDecomp φ).choose_spec.choose_spec.choose_spec.multiset_eq h

/-- Dimension formula: `Module.finrank K V = ∑ i, e i * (P i).natDegree`. -/
theorem IsPrimaryFrobeniusDecomp.finrank_eq (h : IsPrimaryFrobeniusDecomp φ P e) :
    _root_.Module.finrank K V = ∑ i : Fin s, e i * (P i).natDegree := by
  have : ∀ i : Fin s, FiniteDimensional K (K[X] ⧸ Ideal.span {P i ^ e i}) := fun i ↦
    ((h.monic i).pow (e i)).finite_quotient
  rw [h.linearEquivPi.finrank_eq, _root_.Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [finrank_quotient_span_eq_natDegree, natDegree_pow]

/-- `Module.finrank K (LinearMap.ker (φ - LinearMap.id))` equals the count of `P i = X - 1`. -/
theorem IsPrimaryFrobeniusDecomp.finrank_ker_sub_id (h : IsPrimaryFrobeniusDecomp φ P e) :
    _root_.Module.finrank K (LinearMap.ker (φ - LinearMap.id)) =
      Nat.card {i : Fin s // P i = X - 1} := by
  classical
  have : ∀ i : Fin s, FiniteDimensional K
      (LinearMap.ker (Polynomial.mulXLinearMap (P i ^ e i) - LinearMap.id)) := fun i ↦ by
    have := ((h.monic i).pow (e i)).finite_quotient; infer_instance
  let subId : ∀ i : Fin s, _root_.Module.End K (K[X] ⧸ Ideal.span {P i ^ e i}) := fun i ↦
    Polynomial.mulXLinearMap (P i ^ e i) - LinearMap.id
  have hinter : ∀ v i, h.linearEquivPi ((φ - (LinearMap.id : _root_.Module.End K V)) v) i =
      subId i (h.linearEquivPi v i) := fun v i ↦ by
    rw [LinearMap.sub_apply, map_sub, Pi.sub_apply, h.linearEquivPi_apply_endo,
      LinearMap.sub_apply, LinearMap.id_apply, LinearMap.id_apply]
  rw [(kerIntertwineEquivPi h.linearEquivPi (φ - LinearMap.id) subId hinter).finrank_eq,
    _root_.Module.finrank_pi_fintype, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hP1 : P i = X - 1
  · rw [ite_eq_left hP1]
    have hdim : ∀ Q : K[X], Q = X - 1 → _root_.Module.finrank K
        (LinearMap.ker (Polynomial.mulXLinearMap (Q ^ e i) - LinearMap.id)) = 1 := by
      rintro _ rfl; exact Polynomial.finrank_ker_mulXLinearMap_X_sub_one_pow_sub_id (h.pos i)
    exact hdim (P i) hP1
  · rw [ite_eq_right hP1]
    exact Polynomial.finrank_ker_mulXLinearMap_pow_sub_id_of_ne (h.monic i) (h.irreducible i) hP1

/-- Filter-cardinality form of `finrank_ker_sub_id` when `[DecidableEq K]`. -/
theorem IsPrimaryFrobeniusDecomp.finrank_ker_sub_id_eq_card_filter [DecidableEq K]
    (h : IsPrimaryFrobeniusDecomp φ P e) :
    _root_.Module.finrank K (LinearMap.ker (φ - LinearMap.id)) =
      (Finset.univ.filter fun i : Fin s ↦ P i = X - 1).card := by
  rw [h.finrank_ker_sub_id, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- For `α : V ≃ₗ[K] V` with primary Frobenius decomposition `(P, e)`, `(P i).eval 0 ≠ 0`. -/
theorem IsPrimaryFrobeniusDecomp.eval_zero_ne_zero (α : V ≃ₗ[K] V)
    (h : IsPrimaryFrobeniusDecomp α.toLinearMap P e) (i : Fin s) : (P i).eval 0 ≠ 0 := by
  intro hev0
  have hdvd : (X : K[X]) ∣ P i := by
    simpa only [map_zero, sub_zero] using (dvd_iff_isRoot (p := P i) (a := (0 : K))).mpr hev0
  have hPiX : P i = X := (eq_of_monic_of_associated monic_X (h.monic i)
    (associated_of_dvd_dvd hdvd (Irreducible.dvd_symm irreducible_X (h.irreducible i) hdvd))).symm
  let y : K[X] ⧸ Ideal.span {P i ^ e i} := Ideal.Quotient.mk _ (X ^ (e i - 1))
  have hy_ne : y ≠ 0 := fun hy0 ↦ by
    have hle := natDegree_le_of_dvd
      (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hy0))
      (pow_ne_zero _ X_ne_zero)
    rw [hPiX, natDegree_pow, natDegree_pow, natDegree_X, mul_one, mul_one] at hle
    have := h.pos i; omega
  let v : V := h.linearEquivPi.symm (Pi.single i y)
  have hαv : α v = 0 := h.linearEquivPi.injective <| funext fun j ↦ by
    rw [map_zero, Pi.zero_apply]; change h.linearEquivPi (α.toLinearMap v) j = 0
    rw [h.linearEquivPi_apply_endo, h.linearEquivPi.apply_symm_apply]
    by_cases hji : j = i
    · subst hji; rw [Pi.single_eq_same, Polynomial.mulXLinearMap_mk, ← pow_succ',
        Nat.sub_add_cancel (h.pos j), ← hPiX]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    · rw [Pi.single_eq_of_ne hji, map_zero]
  exact hy_ne (by simpa [v] using congrFun (congrArg h.linearEquivPi
    (α.injective (hαv.trans α.map_zero.symm))) i)

/-- For `α : V ≃ₗ[K] V`, `(P i ^ e i).coeff 0` is a unit for every primary block `i`. -/
theorem IsPrimaryFrobeniusDecomp.isUnit_pow_coeff_zero (α : V ≃ₗ[K] V)
    (h : IsPrimaryFrobeniusDecomp α.toLinearMap P e) (i : Fin s) :
    IsUnit ((P i ^ e i).coeff 0) := by
  rw [Polynomial.isUnit_coeff_zero_iff_eval_zero_ne_zero, eval_pow]
  exact pow_ne_zero (e i) (h.eval_zero_ne_zero α i)

/-- `orderOf α` equals the LCM of the multiplicative orders on its primary Frobenius blocks. -/
theorem IsPrimaryFrobeniusDecomp.orderOf_eq_lcm_mulXLinearEquiv (α : V ≃ₗ[K] V)
    (h : IsPrimaryFrobeniusDecomp α.toLinearMap P e) :
    orderOf α = Finset.univ.lcm fun i : Fin s ↦
      orderOf (Polynomial.mulXLinearEquiv (h.isUnit_pow_coeff_zero α i)) := by
  have hpow : ∀ (n : ℕ) (v : V) (i : Fin s), h.linearEquivPi ((α ^ n) v) i =
      (Polynomial.mulXLinearEquiv (h.isUnit_pow_coeff_zero α i) ^ n) (h.linearEquivPi v i) := by
    intro n; induction n with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro v i; rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
      change h.linearEquivPi (α.toLinearMap ((α ^ k) v)) i = _
      rw [h.linearEquivPi_apply_endo, ih v i]; rfl
  apply Nat.dvd_antisymm
  · rw [orderOf_dvd_iff_pow_eq_one]; apply LinearEquiv.ext; intro v
    apply h.linearEquivPi.injective; ext i; rw [hpow]
    have hdvd : orderOf (Polynomial.mulXLinearEquiv (h.isUnit_pow_coeff_zero α i)) ∣
        Finset.univ.lcm fun j : Fin s ↦
          orderOf (Polynomial.mulXLinearEquiv (h.isUnit_pow_coeff_zero α j)) :=
      Finset.dvd_lcm (Finset.mem_univ i)
    rw [orderOf_dvd_iff_pow_eq_one.mp hdvd]; rfl
  · refine Finset.lcm_dvd fun i _ ↦ orderOf_dvd_iff_pow_eq_one.mpr <| LinearEquiv.ext fun x ↦ ?_
    let v : V := h.linearEquivPi.symm (Pi.single i x)
    have hv := hpow (orderOf α) v i; rw [pow_orderOf_eq_one] at hv
    have hvi : h.linearEquivPi v i = x := by
      change h.linearEquivPi (h.linearEquivPi.symm (Pi.single i x)) i = x
      rw [h.linearEquivPi.apply_symm_apply, Pi.single_eq_same]
    change _ = x; rw [← hvi, ← hv]; rfl

/-- Companion-matrix form of `orderOf_eq_lcm_mulXLinearEquiv`. -/
theorem IsPrimaryFrobeniusDecomp.orderOf_eq_lcm_companion (α : V ≃ₗ[K] V)
    (h : IsPrimaryFrobeniusDecomp α.toLinearMap P e) :
    orderOf α = Finset.univ.lcm fun i : Fin s ↦
      orderOf (Matrix.companion ((P i ^ e i).natDegree) (P i ^ e i)) := by
  rw [h.orderOf_eq_lcm_mulXLinearEquiv α]
  exact Finset.lcm_congr rfl fun i _ ↦ Polynomial.orderOf_mulXLinearEquiv_eq_orderOf_companion
    ((h.monic i).pow (e i)) (h.isUnit_pow_coeff_zero α i)

/-- `{v : V // α v = v}` has cardinality `Nat.card K ^ Nat.card {i // P i = X - 1}`. -/
theorem IsPrimaryFrobeniusDecomp.natCard_fixedPoints (α : V ≃ₗ[K] V)
    (h : IsPrimaryFrobeniusDecomp α.toLinearMap P e) :
    Nat.card {v : V // α v = v} = Nat.card K ^ Nat.card {i : Fin s // P i = X - 1} := by
  have := h.finiteDimensional
  have hker : Nat.card (LinearMap.ker (α.toLinearMap - LinearMap.id)) =
      Nat.card K ^ Nat.card {i : Fin s // P i = X - 1} := by
    rw [_root_.Module.natCard_eq_pow_finrank (K := K), h.finrank_ker_sub_id]
  rw [← hker]
  exact Nat.card_congr
    { toFun := fun v ↦ ⟨v.val, by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]; exact
            v.property⟩
      invFun := fun v ↦ ⟨v.val, sub_eq_zero.mp (LinearMap.mem_ker.mp v.property)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

end Consequences

end PrimaryFrobeniusDecomp

end PaperLib.Module.End

/-! ### Endomorphism and automorphism centralizers via primary decomposition -/

namespace PaperLib.Ideal.Quotient

/-- Any `R`-linear map between quotients by coprime principal ideals vanishes. -/
theorem subsingleton_linearMap_span_of_isCoprime {R : Type*} [CommRing R] {f g : R}
    (h : IsCoprime f g) : Subsingleton ((R ⧸ Ideal.span {f}) →ₗ[R] (R ⧸ Ideal.span {g})) := by
  refine ⟨fun φ₁ φ₂ ↦ LinearMap.ext fun x ↦ ?_⟩
  obtain ⟨u, v, huv⟩ := h; obtain ⟨r, rfl⟩ := _root_.Ideal.Quotient.mk_surjective x
  have hzero : ∀ φ : (R ⧸ Ideal.span {f}) →ₗ[R] (R ⧸ Ideal.span {g}),
      φ (_root_.Ideal.Quotient.mk (Ideal.span {f}) r) = 0 := fun φ ↦ by
    have hf0 : f • _root_.Ideal.Quotient.mk (Ideal.span {f}) r = 0 :=
      _root_.Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨r, rfl⟩)
    obtain ⟨t, ht⟩ :=
      _root_.Ideal.Quotient.mk_surjective (φ (_root_.Ideal.Quotient.mk (Ideal.span {f}) r))
    have hg0 : g • φ (_root_.Ideal.Quotient.mk (Ideal.span {f}) r) = 0 :=
      ht ▸ _root_.Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨t, rfl⟩)
    calc φ (_root_.Ideal.Quotient.mk (Ideal.span {f}) r)
        = (u * f + v * g) • φ (_root_.Ideal.Quotient.mk (Ideal.span {f}) r) := by
          rw [huv, one_smul]
      _ = u • φ (f • _root_.Ideal.Quotient.mk (Ideal.span {f}) r) +
            v • (g • φ (_root_.Ideal.Quotient.mk (Ideal.span {f}) r)) := by
          rw [add_smul, mul_smul, mul_smul, map_smul]
      _ = 0 := by rw [hf0, map_zero, smul_zero, hg0, smul_zero, add_zero]
  rw [hzero φ₁, hzero φ₂]

end PaperLib.Ideal.Quotient

namespace PaperLib.Polynomial

section CentralizerQuotients

variable {S : Type*} [CommRing S]

/-- `S`-algebra isomorphism
`Module.End S[X] (S[X] ⧸ Ideal.span {f}) ≃ₐ[S] S[X] ⧸ Ideal.span {f}`. -/
@[expose] noncomputable def quotientEndAlgEquiv (f : S[X]) :
    _root_.Module.End S[X] (S[X] ⧸ Ideal.span {f}) ≃ₐ[S] (S[X] ⧸ Ideal.span {f}) :=
  have eScal : _root_.Module.End (S[X] ⧸ Ideal.span {f}) (S[X] ⧸ Ideal.span {f}) ≃ₐ[S]
      _root_.Module.End S[X] (S[X] ⧸ Ideal.span {f}) :=
    { toFun := fun Φ ↦ Φ.restrictScalars S[X]
      invFun := fun Φ ↦
        { __ := Φ, map_smul' := fun a x ↦ by
            obtain ⟨T, rfl⟩ := _root_.Ideal.Quotient.mk_surjective a; exact Φ.map_smul T x }
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  eScal.symm.trans ((AlgEquiv.moduleEndSelf (R := S) (A := S[X] ⧸ Ideal.span {f})).symm.trans
    (AlgEquiv.toOpposite S (S[X] ⧸ Ideal.span {f})).symm)

@[simp] lemma quotientEndAlgEquiv_apply (f : S[X])
    (Φ : _root_.Module.End S[X] (S[X] ⧸ Ideal.span {f})) : quotientEndAlgEquiv f Φ = Φ 1 := rfl

@[simp] lemma quotientEndAlgEquiv_symm_apply (f : S[X])
    (a x : S[X] ⧸ Ideal.span {f}) : (quotientEndAlgEquiv f).symm a x = x * a := rfl

/-- Multiplicative isomorphism
`((S[X] ⧸ Ideal.span {f}) ≃ₗ[S[X]] _) ≃* (S[X] ⧸ Ideal.span {f})ˣ`. -/
@[expose] noncomputable def quotientLinearEquivMulEquivUnits (f : S[X]) :
    ((S[X] ⧸ Ideal.span {f}) ≃ₗ[S[X]] (S[X] ⧸ Ideal.span {f})) ≃* (S[X] ⧸ Ideal.span {f})ˣ :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv S[X] (S[X] ⧸ Ideal.span {f})).symm.trans
    (Units.mapEquiv (quotientEndAlgEquiv f).toMulEquiv)

@[simp] lemma val_quotientLinearEquivMulEquivUnits_apply (f : S[X])
    (E : (S[X] ⧸ Ideal.span {f}) ≃ₗ[S[X]] (S[X] ⧸ Ideal.span {f})) :
    (quotientLinearEquivMulEquivUnits f E : S[X] ⧸ Ideal.span {f}) = E 1 := rfl

@[simp] lemma quotientLinearEquivMulEquivUnits_symm_apply (f : S[X])
    (u : (S[X] ⧸ Ideal.span {f})ˣ) (x : S[X] ⧸ Ideal.span {f}) :
    (quotientLinearEquivMulEquivUnits f).symm u x = x * (u : S[X] ⧸ Ideal.span {f}) := rfl

/-- For distinct monic irreducibles `P ≠ Q`, `Hom_{K[X]}(K[X]/(P^a), K[X]/(Q^b))` is
subsingleton. -/
theorem subsingleton_linearMap_quotient_span_pow_of_ne {K : Type*} [Field K] {P Q : K[X]}
    (hPm : P.Monic) (hPi : Irreducible P) (hQm : Q.Monic) (hQi : Irreducible Q) (hPQ : P ≠ Q)
    (a b : ℕ) :
    Subsingleton ((K[X] ⧸ Ideal.span {P ^ a}) →ₗ[K[X]] (K[X] ⧸ Ideal.span {Q ^ b})) :=
  PaperLib.Ideal.Quotient.subsingleton_linearMap_span_of_isCoprime
    (isCoprime_pow_of_monic_irreducible_ne hPm hPi hQm hQi hPQ a b)

/-- Every `K[X]`-linear map from `K[X] ⧸ Ideal.span {P ^ a}` to `K[X] ⧸ Ideal.span {Q ^ b}` is
`0`. -/
theorem linearMap_quotient_span_pow_eq_zero_of_ne {K : Type*} [Field K] {P Q : K[X]}
    (hPm : P.Monic) (hPi : Irreducible P) (hQm : Q.Monic) (hQi : Irreducible Q) (hPQ : P ≠ Q)
    {a b : ℕ} (f : (K[X] ⧸ Ideal.span {P ^ a}) →ₗ[K[X]] (K[X] ⧸ Ideal.span {Q ^ b})) : f = 0 :=
  (subsingleton_linearMap_quotient_span_pow_of_ne hPm hPi hQm hQi hPQ a b).elim f 0

end CentralizerQuotients

end PaperLib.Polynomial

namespace PaperLib.Module.End

section CentralizerCommSemiring

variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]

/-- Membership in `Subalgebra.centralizer R {φ}` is equivalent to `Commute ψ φ`. -/
@[simp] theorem mem_centralizer_singleton_iff {φ ψ : _root_.Module.End R V} :
    ψ ∈ Subalgebra.centralizer R ({φ} : Set (_root_.Module.End R V)) ↔ Commute ψ φ := by
  rw [Subalgebra.mem_centralizer_iff, Commute, SemiconjBy]
  exact ⟨fun h ↦ (h φ (Set.mem_singleton φ)).symm,
    fun h g hg ↦ by rw [Set.mem_singleton_iff.mp hg]; exact h.symm⟩

/-- `R`-algebra isomorphism `Subalgebra.centralizer R {φ} ≃ₐ[R] Module.End R[X] (AEval R V φ)`. -/
@[expose] noncomputable def centralizerAlgEquivAEval (φ : _root_.Module.End R V) :
    Subalgebra.centralizer R ({φ} : Set (_root_.Module.End R V)) ≃ₐ[R]
      _root_.Module.End R[X] (_root_.Module.AEval R V φ) where
  toFun ψ := LinearMap.ofAEval φ ((_root_.Module.AEval.of R V φ).toLinearMap.comp ψ.val) fun v ↦ by
    have hc := congrArg (fun f : _root_.Module.End R V ↦ f v) (ψ.property φ (Set.mem_singleton φ))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]; rw
        [_root_.Module.AEval.X_smul_of]
    exact congrArg (_root_.Module.AEval.of R V φ) hc.symm
  invFun Ψ := ⟨(_root_.Module.AEval.of R V φ).symm.toLinearMap.comp
      ((Ψ.restrictScalars R).comp (_root_.Module.AEval.of R V φ).toLinearMap), fun g hg ↦ by
      rw [Set.mem_singleton_iff.mp hg]; ext v
      simp only [mul_apply_eq_comp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearMap.restrictScalars_apply]
      have hX := Ψ.map_smul (X : R[X]) (_root_.Module.AEval.of R V φ v)
      rw [_root_.Module.AEval.X_smul_of] at hX
      exact (_root_.Module.AEval.of_symm_X_smul φ _).symm.trans
        (congrArg (_root_.Module.AEval.of R V φ).symm hX.symm)⟩
  left_inv _ := Subtype.ext <| LinearMap.ext fun _ ↦ rfl
  right_inv _ := LinearMap.ext fun _ ↦ rfl
  map_mul' _ _ := LinearMap.ext fun _ ↦ rfl
  map_add' _ _ := LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ rfl

@[simp] lemma centralizerAlgEquivAEval_apply_of (φ : _root_.Module.End R V)
    (ψ : Subalgebra.centralizer R ({φ} : Set (_root_.Module.End R V))) (v : V) :
    centralizerAlgEquivAEval φ ψ (_root_.Module.AEval.of R V φ v) =
      _root_.Module.AEval.of R V φ (ψ.val v) := rfl

/-- Bijection `{ψ : Module.End R V // Commute ψ φ} ≃ Module.End R[X] (Module.AEval R V φ)`. -/
@[expose] noncomputable def centralizerSubtypeEquivAEval (φ : _root_.Module.End R V) :
    {ψ : _root_.Module.End R V // Commute ψ φ} ≃
      _root_.Module.End R[X] (_root_.Module.AEval R V φ) where
  toFun ψ := centralizerAlgEquivAEval φ ⟨ψ.val, mem_centralizer_singleton_iff.mpr ψ.property⟩
  invFun Ψ := ⟨((centralizerAlgEquivAEval φ).symm Ψ).val,
    mem_centralizer_singleton_iff.mp ((centralizerAlgEquivAEval φ).symm Ψ).property⟩
  left_inv _ := rfl
  right_inv Ψ := (centralizerAlgEquivAEval φ).apply_symm_apply Ψ

@[simp] lemma centralizerSubtypeEquivAEval_apply_of (φ : _root_.Module.End R V)
    (ψ : {ψ : _root_.Module.End R V // Commute ψ φ}) (v : V) :
    centralizerSubtypeEquivAEval φ ψ (_root_.Module.AEval.of R V φ v) =
      _root_.Module.AEval.of R V φ (ψ.val v) := rfl

/-- Multiplicative isomorphism between `Subgroup.centralizer {α}` and `R[X]`-automorphisms of
`Module.AEval R V α.toLinearMap`. -/
noncomputable def autCentralizerMulEquivAEval (α : V ≃ₗ[R] V) :
    Subgroup.centralizer ({α} : Set (V ≃ₗ[R] V)) ≃*
      (_root_.Module.AEval R V α.toLinearMap ≃ₗ[R[X]] _root_.Module.AEval R V α.toLinearMap) where
  toFun β := LinearEquiv.ofAEval α.toLinearMap
    (β.val.trans (_root_.Module.AEval.of R V α.toLinearMap)) fun v ↦ by
      have hc := LinearEquiv.congr_fun (β.property α (Set.mem_singleton α)) v
      simp only [LinearEquiv.trans_apply]; rw [_root_.Module.AEval.X_smul_of]
      exact congrArg (_root_.Module.AEval.of R V α.toLinearMap) hc.symm
  invFun E := ⟨(_root_.Module.AEval.of R V α.toLinearMap).trans
      ((E.restrictScalars R).trans (_root_.Module.AEval.of R V α.toLinearMap).symm), fun g hg ↦ by
      rw [Set.mem_singleton_iff.mp hg]; apply LinearEquiv.ext; intro v
      simp only [mul_apply_eq_comp, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply]
      have hX := E.map_smul (X : R[X]) (_root_.Module.AEval.of R V α.toLinearMap v)
      change E ((X : R[X]) • _root_.Module.AEval.of R V α.toLinearMap v) = _ at hX
      rw [_root_.Module.AEval.X_smul_of] at hX
      exact (_root_.Module.AEval.of_symm_X_smul α.toLinearMap _).symm.trans
        (congrArg (_root_.Module.AEval.of R V α.toLinearMap).symm hX.symm)⟩
  left_inv _ := Subtype.ext <| LinearEquiv.ext fun _ ↦ rfl
  right_inv _ := LinearEquiv.ext fun _ ↦ rfl
  map_mul' _ _ := LinearEquiv.ext fun _ ↦ rfl

@[simp] lemma autCentralizerMulEquivAEval_apply_of (α : V ≃ₗ[R] V)
    (β : Subgroup.centralizer ({α} : Set (V ≃ₗ[R] V))) (v : V) :
    autCentralizerMulEquivAEval α β (_root_.Module.AEval.of R V α.toLinearMap v) =
      _root_.Module.AEval.of R V α.toLinearMap (β.val v) := by rfl

section PiMatrix

variable {s : ℕ} {U : Fin s → Type*} [∀ i, AddCommMonoid (U i)] [∀ i, Module R (U i)]
  [∀ i, Module R[X] (U i)] [∀ i, IsScalarTower R R[X] (U i)]

/-- `R`-linear isomorphism between `Module.End R[X] (∀ i, U i)` and `(s × s)`-matrices of maps
`U j →ₗ[R[X]] U i`. -/
@[expose] noncomputable def endPiLinearEquivMatrix :
    _root_.Module.End R[X] (∀ i : Fin s, U i) ≃ₗ[R] (∀ i j : Fin s, U j →ₗ[R[X]] U i) where
  toFun Ψ i j := (LinearMap.proj i).comp (Ψ.comp (LinearMap.single R[X] U j))
  invFun π := LinearMap.pi fun i ↦ LinearMap.lsum R[X] U R (π i)
  left_inv Ψ := LinearMap.pi_ext fun j u ↦ funext fun i ↦ by
    rw [LinearMap.pi_apply, LinearMap.lsum_apply, LinearMap.sum_apply, Finset.sum_eq_single j]
    · simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.coe_single,
        Pi.single_eq_same]
    · intro k _ hkj; simp only [LinearMap.comp_apply, LinearMap.proj_apply,
        Pi.single_eq_of_ne hkj, map_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  right_inv π := funext fun i ↦ funext fun j ↦ LinearMap.ext fun u ↦ by
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.coe_single, LinearMap.pi_apply,
      LinearMap.lsum_apply, LinearMap.sum_apply]
    rw [Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same]
    · intro k _ hkj; simp only [Pi.single_eq_of_ne hkj, map_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma endPiLinearEquivMatrix_apply (Ψ : _root_.Module.End R[X] (∀ i : Fin s, U i))
    (i j : Fin s) (u : U j) : endPiLinearEquivMatrix (R := R) Ψ i j u = Ψ (Pi.single j u) i := rfl

@[simp] lemma endPiLinearEquivMatrix_symm_apply (π : ∀ i j : Fin s, U j →ₗ[R[X]] U i)
    (u : ∀ i : Fin s, U i) (i : Fin s) :
    (endPiLinearEquivMatrix (R := R)).symm π u i = ∑ j : Fin s, π i j (u j) := by
  simp [endPiLinearEquivMatrix, LinearMap.lsum_apply]

/-- Matrix-of-homomorphisms characterization of `Commute ψ φ` along
`e : Module.AEval R V φ ≃ₗ[R[X]] ∀ i : Fin s, U i`. -/
theorem commute_iff_exists_hom_matrix {φ ψ : _root_.Module.End R V}
    (e : _root_.Module.AEval R V φ ≃ₗ[R[X]] ∀ i : Fin s, U i) :
    Commute ψ φ ↔ ∃ π : ∀ i j : Fin s, U j →ₗ[R[X]] U i, ∀ (v : V) (i : Fin s),
      e (_root_.Module.AEval.of R V φ (ψ v)) i =
        ∑ j : Fin s, π i j (e (_root_.Module.AEval.of R V φ v) j) := by
  constructor
  · intro hcomm
    let Ψ : _root_.Module.End R[X] (∀ i : Fin s, U i) :=
      e.conj (centralizerSubtypeEquivAEval φ ⟨ψ, hcomm⟩)
    refine ⟨endPiLinearEquivMatrix (R := R) Ψ, fun v i ↦ ?_⟩
    rw [← endPiLinearEquivMatrix_symm_apply (R := R), LinearEquiv.symm_apply_apply]
    simp [Ψ, LinearEquiv.conj_apply_apply]
  · rintro ⟨π, hπ⟩
    let Ψ : _root_.Module.End R[X] (∀ i : Fin s, U i) := (endPiLinearEquivMatrix (R := R)).symm π
    let ψ' := (centralizerSubtypeEquivAEval φ).symm (e.symm.conj Ψ)
    have heq : ψ = ψ'.val := LinearMap.ext fun v ↦ by
      apply (_root_.Module.AEval.of R V φ).injective; apply e.injective; ext i; rw [hπ v i]
      have hψ' : _root_.Module.AEval.of R V φ (ψ'.val v) =
          e.symm (Ψ (e (_root_.Module.AEval.of R V φ v))) :=
        (_root_.Module.AEval.of R V φ).apply_symm_apply _
      rw [hψ', e.apply_symm_apply, endPiLinearEquivMatrix_symm_apply]
    rw [heq]; exact ψ'.property

/-- When off-diagonal `U j →ₗ[R[X]] U i` (`i ≠ j`) are subsingletons,
`Module.End R[X] (∀ i, U i) ≃ₐ[R] ∀ i, Module.End R[X] (U i)`. -/
noncomputable def endPiAlgEquivOfSubsingleton
    (h0 : ∀ i j : Fin s, i ≠ j → Subsingleton (U j →ₗ[R[X]] U i)) :
    _root_.Module.End R[X] (∀ i : Fin s, U i) ≃ₐ[R]
      ∀ i : Fin s, _root_.Module.End R[X] (U i) where
  toFun Ψ i := endPiLinearEquivMatrix (R := R) Ψ i i
  invFun := LinearMap.piMap
  left_inv Ψ := LinearMap.pi_ext fun j u ↦ funext fun i ↦ by
    rw [LinearMap.coe_piMap, Pi.map_apply]
    by_cases hij : i = j
    · subst hij; rw [Pi.single_eq_same, endPiLinearEquivMatrix_apply]
    · rw [Pi.single_eq_of_ne hij, map_zero]
      exact congrArg (fun f : U j →ₗ[R[X]] U i ↦ f u)
        ((h0 i j hij).elim 0 (endPiLinearEquivMatrix (R := R) Ψ i j))
  right_inv d := funext fun i ↦ LinearMap.ext fun u ↦ by
    change LinearMap.piMap d (Pi.single i u) i = d i u
    rw [LinearMap.coe_piMap, Pi.map_apply, Pi.single_eq_same]
  map_mul' Ψ₁ Ψ₂ := funext fun i ↦ LinearMap.ext fun u ↦ by
    have hsingle : Ψ₂ (Pi.single i u) = Pi.single i (Ψ₂ (Pi.single i u) i) := by
      ext k; by_cases hki : k = i
      · subst hki; rw [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hki]
        exact congrArg (fun f : U i →ₗ[R[X]] U k ↦ f u)
          ((h0 k i hki).elim (endPiLinearEquivMatrix (R := R) Ψ₂ k i) 0)
    exact congrArg (fun x ↦ Ψ₁ x i) hsingle
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma endPiAlgEquivOfSubsingleton_apply
    (h0 : ∀ i j : Fin s, i ≠ j → Subsingleton (U j →ₗ[R[X]] U i))
    (Ψ : _root_.Module.End R[X] (∀ i : Fin s, U i)) (i : Fin s) (u : U i) :
    endPiAlgEquivOfSubsingleton (R := R) h0 Ψ i u = Ψ (Pi.single i u) i := by rfl

@[simp] lemma endPiAlgEquivOfSubsingleton_symm_apply
    (h0 : ∀ i j : Fin s, i ≠ j → Subsingleton (U j →ₗ[R[X]] U i))
    (d : ∀ i : Fin s, _root_.Module.End R[X] (U i)) (u : ∀ i : Fin s, U i) (i : Fin s) :
    (endPiAlgEquivOfSubsingleton (R := R) h0).symm d u i = d i (u i) := by rfl

end PiMatrix

end CentralizerCommSemiring

section DiagonalCentralizer

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- When `P : Fin s → K[X]` is injective, `Subalgebra.centralizer K {φ}` is `K`-algebra
isomorphic to `∀ i : Fin s, K[X] ⧸ Ideal.span {P i ^ e i}`. -/
noncomputable def IsPrimaryFrobeniusDecomp.endCentralizerAlgEquiv {φ : _root_.Module.End K V}
    {s : ℕ} {P : Fin s → K[X]} {e : Fin s → ℕ} (h : IsPrimaryFrobeniusDecomp φ P e)
    (hP_inj : Function.Injective P) :
    Subalgebra.centralizer K ({φ} : Set (_root_.Module.End K V)) ≃ₐ[K]
      ∀ i : Fin s, K[X] ⧸ Ideal.span {P i ^ e i} := by
  have hoff : ∀ i j : Fin s, i ≠ j →
      Subsingleton ((K[X] ⧸ Ideal.span {P j ^ e j}) →ₗ[K[X]] (K[X] ⧸ Ideal.span {P i ^ e i})) :=
    fun i j hij ↦ Polynomial.subsingleton_linearMap_quotient_span_pow_of_ne
      (h.monic j) (h.irreducible j) (h.monic i) (h.irreducible i) (hP_inj.ne hij.symm) (e j) (e i)
  exact (centralizerAlgEquivAEval φ).trans <| (h.equiv.conjAlgEquiv K).trans <|
    (endPiAlgEquivOfSubsingleton (R := K) hoff).trans
      (AlgEquiv.piCongrRight fun i ↦ Polynomial.quotientEndAlgEquiv (P i ^ e i))

@[simp] lemma IsPrimaryFrobeniusDecomp.endCentralizerAlgEquiv_apply {φ : _root_.Module.End K V}
    {s : ℕ} {P : Fin s → K[X]} {e : Fin s → ℕ} (h : IsPrimaryFrobeniusDecomp φ P e)
    (hP_inj : Function.Injective P)
    (ψ : Subalgebra.centralizer K ({φ} : Set (_root_.Module.End K V))) (i : Fin s) :
    h.endCentralizerAlgEquiv hP_inj ψ i =
      h.linearEquivPi (ψ.val (h.linearEquivPi.symm (Pi.single i 1))) i := by
  change (h.equiv.conj (centralizerAlgEquivAEval φ ψ)) (Pi.single i 1) i = _
  rw [LinearEquiv.conj_apply_apply]
  have hv : h.equiv.symm (Pi.single i 1) =
      _root_.Module.AEval.of K V φ (h.linearEquivPi.symm (Pi.single i 1)) := by
    simp [IsPrimaryFrobeniusDecomp.linearEquivPi]
  rw [hv, centralizerAlgEquivAEval_apply_of]
  rfl

/-- When `P : Fin s → K[X]` is injective, `Subgroup.centralizer {α}` in `V ≃ₗ[K] V` is
multiplicatively isomorphic to `∀ i : Fin s, (K[X] ⧸ Ideal.span {P i ^ e i})ˣ`. -/
noncomputable def IsPrimaryFrobeniusDecomp.autCentralizerMulEquiv (α : V ≃ₗ[K] V) {s : ℕ}
    {P : Fin s → K[X]} {e : Fin s → ℕ} (h : IsPrimaryFrobeniusDecomp α.toLinearMap P e)
    (hP_inj : Function.Injective P) :
    Subgroup.centralizer ({α} : Set (V ≃ₗ[K] V)) ≃*
      ∀ i : Fin s, (K[X] ⧸ Ideal.span {P i ^ e i})ˣ :=
  (autCentralizerMulEquivAEval α).trans <|
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K[X]
      (_root_.Module.AEval K V α.toLinearMap)).symm.trans <|
      (Units.mapEquiv
        (((centralizerAlgEquivAEval α.toLinearMap).symm.trans
          (h.endCentralizerAlgEquiv hP_inj)).toMulEquiv)).trans
        MulEquiv.piUnits

@[simp] lemma IsPrimaryFrobeniusDecomp.autCentralizerMulEquiv_apply (α : V ≃ₗ[K] V) {s : ℕ}
    {P : Fin s → K[X]} {e : Fin s → ℕ} (h : IsPrimaryFrobeniusDecomp α.toLinearMap P e)
    (hP_inj : Function.Injective P) (β : Subgroup.centralizer ({α} : Set (V ≃ₗ[K] V)))
    (i : Fin s) :
    (h.autCentralizerMulEquiv α hP_inj β i : K[X] ⧸ Ideal.span {P i ^ e i}) =
      h.linearEquivPi (β.val (h.linearEquivPi.symm (Pi.single i 1))) i := by
  change h.endCentralizerAlgEquiv hP_inj
    ((centralizerAlgEquivAEval α.toLinearMap).symm
      (autCentralizerMulEquivAEval α β).toLinearMap) i = _
  rw [h.endCentralizerAlgEquiv_apply hP_inj]
  rfl

end DiagonalCentralizer

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Concrete reflection involution `(x, y) ↦ (x, -y)` on the nontrivial plane `ℚ × ℚ`. -/
def prodSignAut : (ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ) where
  toFun p := (p.1, -p.2)
  invFun p := (p.1, -p.2)
  map_add' p q := Prod.ext rfl (neg_add p.2 q.2)
  map_smul' r p := Prod.ext rfl (smul_neg r p.2).symm
  left_inv p := Prod.ext rfl (neg_neg p.2)
  right_inv p := Prod.ext rfl (neg_neg p.2)

@[simp] lemma prodSignAut_apply (p : ℚ × ℚ) : prodSignAut p = (p.1, -p.2) := by rfl

private noncomputable def signPoly (i : Fin 2) : ℚ[X] := if i = 0 then X - 1 else X + 1

/-- Active positive witness on `ℚ × ℚ`: `prodSignAut` has distinct primary blocks `(X - 1, 1)` and
`(X + 1, 1)`, order `2`, fixed-point dimension `1`, and diagonal unit-group centralizer. -/
theorem isPrimaryFrobeniusDecomp_prodSignAut :
    ∃ (P : Fin 2 → ℚ[X]) (e : Fin 2 → ℕ),
      P 0 = X - 1 ∧ P 1 = X + 1 ∧ Function.Injective P ∧
        IsPrimaryFrobeniusDecomp prodSignAut.toLinearMap P e ∧ orderOf prodSignAut = 2 ∧
        _root_.Module.finrank ℚ (LinearMap.ker (prodSignAut.toLinearMap - LinearMap.id)) = 1 ∧
        Nonempty (Subgroup.centralizer ({prodSignAut} : Set ((ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ))) ≃*
          ∀ i : Fin 2, (ℚ[X] ⧸ Ideal.span {P i ^ e i})ˣ) := by
  have h0eq : Ideal.span ({(X - 1 : ℚ[X]) ^ 1} : Set ℚ[X]) = Ideal.span {X - C 1} := by simp
  have h1eq : Ideal.span ({(X + 1 : ℚ[X]) ^ 1} : Set ℚ[X]) = Ideal.span {X - C (-1)} := by
    simp [sub_neg_eq_add]
  let q0 : (ℚ[X] ⧸ Ideal.span {(X - 1 : ℚ[X]) ^ 1}) ≃ₗ[ℚ] ℚ :=
    ((Submodule.quotEquivOfEq _ _ h0eq).restrictScalars ℚ).trans
      (quotientSpanXSubCAlgEquiv (1 : ℚ)).toLinearEquiv
  let q1 : (ℚ[X] ⧸ Ideal.span {(X + 1 : ℚ[X]) ^ 1}) ≃ₗ[ℚ] ℚ :=
    ((Submodule.quotEquivOfEq _ _ h1eq).restrictScalars ℚ).trans
      (quotientSpanXSubCAlgEquiv (-1 : ℚ)).toLinearEquiv
  have hprim : IsPrimaryFrobeniusDecomp prodSignAut.toLinearMap signPoly (fun _ ↦ 1) := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun _ ↦ zero_lt_one, ⟨?_⟩⟩
    · fin_cases i
      · change (X - 1 : ℚ[X]).Monic; simpa only [map_one] using monic_X_sub_C (1 : ℚ)
      · change (X + 1 : ℚ[X]).Monic
        simpa only [map_neg, map_one, sub_neg_eq_add] using monic_X_sub_C (-1 : ℚ)
    · fin_cases i
      · change Irreducible (X - 1 : ℚ[X]); simpa only [map_one] using irreducible_X_sub_C (1 : ℚ)
      · change Irreducible (X + 1 : ℚ[X])
        simpa only [map_neg, map_one, sub_neg_eq_add] using irreducible_X_sub_C (-1 : ℚ)
    · refine LinearEquiv.ofAEval prodSignAut.toLinearMap
        { toFun := fun p i ↦ match i with | ⟨0, _⟩ => q0.symm p.1 | ⟨1, _⟩ => q1.symm p.2
          invFun := fun f ↦ (q0 (f 0), q1 (f 1))
          map_add' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> exact map_add _ _ _
          map_smul' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> exact map_smul _ _ _
          left_inv := fun p ↦ Prod.ext (q0.apply_symm_apply p.1) (q1.apply_symm_apply p.2)
          right_inv := fun f ↦ funext fun i ↦ by
            fin_cases i; exacts [q0.symm_apply_apply (f 0), q1.symm_apply_apply (f 1)] } fun p ↦ ?_
      ext i; fin_cases i
      · apply q0.injective; change q0 (q0.symm p.1) = q0 ((X : ℚ[X]) • q0.symm p.1)
        rw [q0.apply_symm_apply]; change p.1 = eval 1 (X * C p.1); simp
      · apply q1.injective; change q1 (q1.symm (-p.2)) = q1 ((X : ℚ[X]) • q1.symm p.2)
        rw [q1.apply_symm_apply]; change -p.2 = eval (-1) (X * C p.2); simp
  have hne : (X - 1 : ℚ[X]) ≠ X + 1 := fun h ↦ by
    have hev := congrArg (eval (0 : ℚ)) h; norm_num at hev
  have hinj : Function.Injective signPoly := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij hne | exact absurd hij hne.symm
  have hord : orderOf prodSignAut = 2 := orderOf_eq_prime
    (LinearEquiv.ext fun p ↦ Prod.ext rfl (neg_neg p.2))
    (fun h1 ↦ by
      have h2 := congrArg Prod.snd (LinearEquiv.congr_fun h1 (0, 1))
      change (-1 : ℚ) = 1 at h2; norm_num at h2)
  have hfix : _root_.Module.finrank ℚ
      (LinearMap.ker (prodSignAut.toLinearMap - LinearMap.id)) = 1 := by
    rw [hprim.finrank_ker_sub_id_eq_card_filter]
    have hf : (Finset.univ.filter fun i : Fin 2 ↦ signPoly i = X - 1) = {0} := by
      ext i; fin_cases i <;> simp [signPoly, hne.symm]
    rw [hf, Finset.card_singleton]
  exact ⟨signPoly, fun _ ↦ 1, rfl, rfl, hinj, hprim, hord, hfix,
    ⟨hprim.autCentralizerMulEquiv prodSignAut hinj⟩⟩

/-- Negative separation witness on `ℚ × ℚ`: `0` does *not* admit primary block `(X, 2)`. -/
theorem not_isPrimaryFrobeniusDecomp_zero_ratProd_sq :
    ¬ IsPrimaryFrobeniusDecomp (0 : _root_.Module.End ℚ (ℚ × ℚ))
      (fun _ : Fin 1 ↦ (X : ℚ[X])) (fun _ : Fin 1 ↦ 2) := fun h ↦ by
  let v : ℚ × ℚ := h.linearEquivPi.symm (fun _ ↦ 1)
  have hv := h.linearEquivPi_apply_endo v 0
  rw [LinearMap.zero_apply, map_zero, Pi.zero_apply, h.linearEquivPi.apply_symm_apply] at hv
  change (0 : ℚ[X] ⧸ Ideal.span {(X : ℚ[X]) ^ 2}) =
    _root_.Ideal.Quotient.mk (Ideal.span {(X : ℚ[X]) ^ 2}) (X * 1) at hv
  have hdvd : (X : ℚ[X]) ^ 2 ∣ X := by
    have := Ideal.mem_span_singleton.mp (_root_.Ideal.Quotient.eq_zero_iff_mem.mp hv.symm)
    rwa [mul_one] at this
  have hle := natDegree_le_of_dvd hdvd (X_ne_zero (R := ℚ))
  rw [natDegree_pow, natDegree_X] at hle; omega

end Witnesses

end PaperLib.Module.End

end
