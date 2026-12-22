module

public import PaperLib.RingTheory.Jacobian.Smoothness
public import PaperLib.RingTheory.Jacobian.VerticalJacobian
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.RingTheory.Derivation.Localization

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Rank
import TauCeti.RingTheory.Derivation.TrivSqZeroExt

/-!
# Algebraic Thom–Sard Transversality, Derivation Extension, and Matrix Rank-Drop Strata

This module establishes the weak algebraic transversality (algebraic Thom–Sard) theorem in
characteristic zero together with its supporting derivation extension lemma and the smoothness and
codimension computation for matrix rank-drop strata.

First, for a field `K` of characteristic zero and a field extension `L / F / K` finitely generated
over `F` (`IntermediateField.adjoin F s = ⊤` with `s.Finite`), every `K`-derivation
`D : Derivation K F F` extends to a `K`-derivation `D' : Derivation K L L`. The proof proceeds
by induction on adjoining a single generator `α` using `TauCeti.derivationToTrivSqZeroExtEquivLift`
and `Derivation.extendOfIsLocalization`: in the transcendental case the polynomial extension with
`D(X) = 0` extends to the fraction field via `Derivation.extendOfIsLocalization`, while in the
algebraic case separability in characteristic zero yields `q'(α) ≠ 0` for `q = minpoly E α`,
allowing a lift along `AdjoinRoot q ≃ₐ[E] E(α)`.

Second, over an algebraically closed field `K` of characteristic zero, given a polynomial system
`Φ : ν → MvPolynomial (σ ⊕ τ) K` and open-locus polynomial `g : MvPolynomial (σ ⊕ τ) K` such that
`Φ` is Jacobian-smooth on `D(g) ∩ V(Φ)`, there exists a nonzero base polynomial
`h : MvPolynomial τ K` such that for every base parameter `a : τ → K` with `eval a h ≠ 0`, every
fiber point `x : σ → K` in `D(g(·, a)) ∩ V(Φ(·, a))` has full-row-rank vertical Jacobian
`(PaperLib.MvPolynomial.verticalJacobian Φ x a).rank = Fintype.card ν`. Immediate corollaries
yield generic fiber emptiness for overdetermined systems (`Fintype.card σ < Fintype.card ν`),
simultaneous transversality for finitely many systems, and parametric Fubini Zariski-open
projection.

Third, for generic `a × b` matrices with a fixed `ρ × ρ` pivot submatrix `(r_emb, c_emb)` whose
minor `d_piv` is nonvanishing, the `(a - ρ) * (b - ρ)` bordered `(ρ + 1) × (ρ + 1)` minors cut out
the rank-`ρ` (equivalently rank-`≤ ρ`) stratum with Jacobian matrix equal to `d_piv(M) • I` in the
complementary entries, hence `IsJacobianSmoothAt` of codimension `(a - ρ) * (b - ρ)`.

Finally, we record a positive witness for `Φ(X, A) = X ^ 2 - A` in characteristic zero and a sharp
characteristic-`2` counterexample over `AlgebraicClosure (ZMod 2)` demonstrating that `[CharZero K]`
cannot be dropped.

## Main declarations

- `Derivation.extendLocalization`: extends a `K`-derivation across a localization (delegating to
  `Derivation.extendOfIsLocalization`).
- `Derivation.extend_of_adjoin_finite_eq_top`: characteristic-zero extension of
  `D : Derivation K F F` to `D' : Derivation K L L` for any finitely generated extension `L / F`.
- `MvPolynomial.verticalCriticalIdeal`, `MvPolynomial.exists_ne_zero_verticalJacobian_rank_eq`,
  `MvPolynomial.exists_ne_zero_isJacobianSmoothAt_aeval`,
  `MvPolynomial.exists_ne_zero_verticalJacobian_rank_eq_one`: **Weak Algebraic Transversality
  (Algebraic Thom–Sard Theorem)** on `D(g)` and `g = 1`.
- `MvPolynomial.exists_ne_zero_not_common_zero_of_card_lt`: generic emptiness for overdetermined
  systems (`Fintype.card σ < Fintype.card ν`).
- `MvPolynomial.exists_ne_zero_forall_verticalJacobian_rank_eq`: finite-family simultaneous
  transversality.
- `MvPolynomial.exists_ne_zero_aeval_ne_zero`: parametric Fubini Zariski-open projection.
- `Matrix.genericMatrix`, `Matrix.pivotMinorPoly`, `Matrix.borderedMinorPoly`,
  `Matrix.rank_eq_iff_eval_borderedMinorPoly_eq_zero`,
  `Matrix.rank_le_iff_eval_borderedMinorPoly_eq_zero`, `Matrix.pderiv_borderedMinorPoly_compl`,
  `Matrix.isJacobianSmoothAt_borderedMinorPoly`, `Matrix.thomBoardman_rankDrop_codim`: matrix
  rank-drop strata smoothness and codimension.
- `MvPolynomial.doubleCoverWitness`, `MvPolynomial.doubleCoverWitness_isJacobianSmoothAt`,
  `MvPolynomial.doubleCoverWitness_verticalJacobian_rank_eq`,
  `MvPolynomial.doubleCoverWitness_charTwo_counterexample`: characteristic-zero positive witness
  and characteristic-`2` sharpness counterexample.
-/

@[expose] public section

open MvPolynomial Matrix PaperLib.MvPolynomial
open scoped IntermediateField Polynomial IntermediateField.algebraAdjoinAdjoin

section DerivationExtension

namespace Derivation

/-- Extend a `K`-derivation `D : Derivation K A B` across a localization `IsLocalization M S`
when every `m ∈ M` maps to a unit in `B`. -/
noncomputable def extendLocalization {K A S B : Type*} [CommRing K] [CommRing A] [CommRing S]
    [CommRing B] [Algebra K A] [Algebra K S] [Algebra K B] [Algebra A S] [Algebra A B]
    [Algebra S B] [IsScalarTower K A S] [IsScalarTower K A B]
    [IsScalarTower A S B] (M : Submonoid A) [IsLocalization M S]
    (_hM : ∀ y : M, IsUnit (algebraMap A B y)) (D : Derivation K A B) : Derivation K S B :=
  D.extendOfIsLocalization M

@[simp] theorem extendLocalization_algebraMap {K A S B : Type*} [CommRing K] [CommRing A]
    [CommRing S] [CommRing B] [Algebra K A] [Algebra K S] [Algebra K B] [Algebra A S] [Algebra A B]
    [Algebra S B] [IsScalarTower K A S] [IsScalarTower K A B]
    [IsScalarTower A S B] (M : Submonoid A) [IsLocalization M S]
    (hM : ∀ y : M, IsUnit (algebraMap A B y)) (D : Derivation K A B) (a : A) :
    extendLocalization M hM D (algebraMap A S a) = D a :=
  D.extendOfIsLocalization_algebraMap M a

private theorem exists_extend_adjoin_simple {K E L : Type*} [Field K] [CharZero K] [Field E]
    [Field L] [Algebra K E] [Algebra K L] [Algebra E L] [IsScalarTower K E L]
    (D : Derivation K E E) (α : L) :
    ∃ D' : Derivation K E⟮α⟯ E⟮α⟯,
      ∀ x : E, D' (algebraMap E E⟮α⟯ x) = algebraMap E E⟮α⟯ (D x) := by
  let D_E : Derivation K E E⟮α⟯ := (Algebra.linearMap E E⟮α⟯).compDer D
  let g_E : E →ₐ[K] TrivSqZeroExt E⟮α⟯ E⟮α⟯ :=
    (TauCeti.derivationToTrivSqZeroExtEquivLift K E E⟮α⟯ D_E : E →ₐ[K] TrivSqZeroExt E⟮α⟯ E⟮α⟯)
  let α_gen : E⟮α⟯ := IntermediateField.AdjoinSimple.gen E α
  have hfst_g : ∀ c : E, (g_E c).fst = algebraMap E E⟮α⟯ c := fun c ↦
    TauCeti.derivationToTrivSqZeroExtEquivLift_apply_fst D_E c
  have hsnd_g : ∀ c : E, (g_E c).snd = algebraMap E E⟮α⟯ (D c) := fun c ↦
    TauCeti.derivationToTrivSqZeroExtEquivLift_apply_snd D_E c
  have hfst_eval : ∀ (β : E⟮α⟯) (p : E[X]),
      (Polynomial.eval₂AlgHom g_E (TrivSqZeroExt.inl α_gen + TrivSqZeroExt.inr β)
        (fun _ ↦ Commute.all _ _) p).fst = Polynomial.aeval α_gen p := by
    intro β p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, TrivSqZeroExt.fst_add, hp, hq, map_add]
    | monomial n c =>
      rw [Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_monomial, TrivSqZeroExt.fst_mul,
        TrivSqZeroExt.fst_pow, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
        add_zero, Polynomial.aeval_monomial]
      exact congrArg (· * α_gen ^ n) (hfst_g c)
  have hsnd_eval : ∀ (β : E⟮α⟯) (p : E[X]),
      (Polynomial.eval₂AlgHom g_E (TrivSqZeroExt.inl α_gen + TrivSqZeroExt.inr β)
        (fun _ ↦ Commute.all _ _) p).snd =
        Polynomial.aeval α_gen (p.sum fun n c ↦ Polynomial.monomial n (D c)) +
          Polynomial.aeval α_gen p.derivative * β := by
    intro β p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, TrivSqZeroExt.snd_add, hp, hq, Polynomial.derivative_add, map_add, add_mul,
        Polynomial.sum_add_index _ _ _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [map_add]),
        map_add]
      ring
    | monomial n c =>
      rw [Polynomial.sum_monomial_index _ _ (by simp)]
      have hpow : ∀ k : ℕ,
          (TrivSqZeroExt.inl α_gen + TrivSqZeroExt.inr β) ^ k =
            TrivSqZeroExt.inl (α_gen ^ k) +
              TrivSqZeroExt.inr ((k : E⟮α⟯) * α_gen ^ (k - 1) * β) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, ih]
          apply TrivSqZeroExt.ext
          · simp [pow_succ]
          · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
              TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
              TrivSqZeroExt.snd_inr, zero_add, smul_eq_mul, op_smul_eq_mul]
            cases k with
            | zero => simp
            | succ k => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]; ring
      rw [Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_monomial, hpow, TrivSqZeroExt.snd_mul,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
        TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        smul_eq_mul, op_smul_eq_mul, Polynomial.aeval_monomial, Polynomial.derivative_monomial,
        Polynomial.aeval_monomial]
      change (g_E c).fst * ((n : E⟮α⟯) * α_gen ^ (n - 1) * β) + (g_E c).snd * α_gen ^ n =
        algebraMap E E⟮α⟯ (D c) * α_gen ^ n +
          algebraMap E E⟮α⟯ (c * (n : E)) * α_gen ^ (n - 1) * β
      rw [hfst_g c, hsnd_g c, map_mul]
      have hn : algebraMap E E⟮α⟯ (n : E) = (n : E⟮α⟯) := _root_.map_natCast (algebraMap E E⟮α⟯) n
      rw [hn]
      ring
  by_cases halg : IsIntegral E α
  · let q : E[X] := minpoly E α
    have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
    have hq_sep : q.Separable := (minpoly.irreducible halg).separable
    have hq_gen : Polynomial.aeval α_gen q = 0 := IntermediateField.aeval_gen_minpoly E α
    have hq_deriv_ne : Polynomial.aeval α_gen q.derivative ≠ 0 :=
      hq_sep.aeval_derivative_ne_zero hq_gen
    let β : E⟮α⟯ := -(Polynomial.aeval α_gen (q.sum fun n c ↦ Polynomial.monomial n (D c))) /
      Polynomial.aeval α_gen q.derivative
    let ψ_poly : E[X] →ₐ[K] TrivSqZeroExt E⟮α⟯ E⟮α⟯ :=
      Polynomial.eval₂AlgHom g_E (TrivSqZeroExt.inl α_gen + TrivSqZeroExt.inr β)
        (fun _ ↦ Commute.all _ _)
    have hψ_q : ψ_poly q = 0 := by
      apply TrivSqZeroExt.ext
      · rw [hfst_eval, hq_gen, TrivSqZeroExt.fst_zero]
      · rw [hsnd_eval, TrivSqZeroExt.snd_zero]; dsimp only [β]; field_simp [hq_deriv_ne]; ring
    let ψ_adjoin : AdjoinRoot q →ₐ[K] TrivSqZeroExt E⟮α⟯ E⟮α⟯ :=
      Ideal.Quotient.liftₐ (Ideal.span {q}) ψ_poly fun f hf ↦ by
        rcases Ideal.mem_span_singleton.mp hf with ⟨r, rfl⟩; rw [map_mul, hψ_q, zero_mul]
    let e : AdjoinRoot q ≃ₐ[E] E⟮α⟯ := IntermediateField.adjoinRootEquivAdjoin E halg
    let φ : E⟮α⟯ →ₐ[K] TrivSqZeroExt E⟮α⟯ E⟮α⟯ :=
      ψ_adjoin.comp (e.symm.toAlgHom.restrictScalars K)
    have hφ_fst : ∀ z : E⟮α⟯, (φ z).fst = z := by
      intro z
      obtain ⟨r, rfl⟩ := e.surjective z
      obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective r
      have hcomp : φ (e (AdjoinRoot.mk q p)) = ψ_poly p := by
        change ψ_adjoin (e.symm (e (AdjoinRoot.mk q p))) = ψ_poly p
        rw [e.symm_apply_apply]; rfl
      have he : ∀ f : E[X], e (AdjoinRoot.mk q f) = Polynomial.aeval α_gen f := by
        intro f
        induction f using Polynomial.induction_on' with
        | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, map_add, hp₁, hp₂]
        | monomial n c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
            AdjoinRoot.mk_C, AdjoinRoot.mk_X, map_mul, map_pow,
            Polynomial.aeval_C, Polynomial.aeval_X]
          have hC : e (AdjoinRoot.of q c) = algebraMap E E⟮α⟯ c := e.commutes c
          rw [hC, IntermediateField.adjoinRootEquivAdjoin_apply_root]
      rw [hcomp, he p]; exact hfst_eval β p
    refine ⟨(TauCeti.derivationToTrivSqZeroExtEquivLift K E⟮α⟯ E⟮α⟯).symm
      ⟨φ, AlgHom.ext hφ_fst⟩, fun x ↦ ?_⟩
    have hmap : e.symm (algebraMap E E⟮α⟯ x) = AdjoinRoot.of q x := by
      rw [AlgEquiv.symm_apply_eq]; exact (e.commutes x).symm
    have hval : φ (algebraMap E E⟮α⟯ x) = ψ_poly (Polynomial.C x) := by
      change ψ_adjoin (e.symm (algebraMap E E⟮α⟯ x)) = ψ_poly (Polynomial.C x)
      rw [hmap]; rfl
    rw [TauCeti.derivationToTrivSqZeroExtEquivLift_symm_apply, hval,
      Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_C]
    exact hsnd_g x
  · have htrans : Transcendental E α := fun h ↦ halg h.isIntegral
    let ψ_poly : E[X] →ₐ[K] TrivSqZeroExt E⟮α⟯ E⟮α⟯ :=
      Polynomial.eval₂AlgHom g_E (TrivSqZeroExt.inl α_gen) (fun _ ↦ Commute.all _ _)
    let A := Algebra.adjoin E ({α} : Set L)
    let α_A : A := ⟨α, Algebra.self_mem_adjoin_singleton E α⟩
    let e_poly : E[X] ≃ₐ[E] A :=
      AlgEquiv.ofBijective
        (Polynomial.aeval (R := E) α_A)
        ⟨fun p q hpq ↦ by
            have h1 : (Polynomial.aeval (R := E) α_A p : L) = Polynomial.aeval α p :=
              (Polynomial.aeval_algHom_apply A.val α_A p).symm
            have h2 : (Polynomial.aeval (R := E) α_A q : L) = Polynomial.aeval α q :=
              (Polynomial.aeval_algHom_apply A.val α_A q).symm
            exact (transcendental_iff_injective.mp htrans)
              (h1.symm.trans ((congr_arg Subtype.val hpq).trans h2)),
          fun ⟨y, hy⟩ ↦ by
            have hy' : y ∈ (Polynomial.aeval (R := E) α).range := by
              rwa [← Algebra.adjoin_singleton_eq_range_aeval]
            rcases hy' with ⟨p, rfl⟩
            have h1 : (Polynomial.aeval (R := E) α_A p : L) = Polynomial.aeval α p :=
              (Polynomial.aeval_algHom_apply A.val α_A p).symm
            exact ⟨p, Subtype.ext h1⟩⟩
    let ψ_A : A →ₐ[K] TrivSqZeroExt E⟮α⟯ E⟮α⟯ :=
      ψ_poly.comp (e_poly.symm.toAlgHom.restrictScalars K)
    have hψ_A_fst : ∀ a : A, (ψ_A a).fst = algebraMap A E⟮α⟯ a := by
      intro a
      obtain ⟨p, rfl⟩ := e_poly.surjective a
      have h1 : (ψ_poly p).fst = Polynomial.aeval α_gen p := by
        have h0 := hfst_eval 0 p
        rwa [TrivSqZeroExt.inr_zero, add_zero] at h0
      have hcomp : ψ_A (e_poly p) = ψ_poly p := by
        change ψ_poly (e_poly.symm (e_poly p)) = ψ_poly p; rw [e_poly.symm_apply_apply]
      rw [hcomp, h1]; apply Subtype.ext
      have hL1 := (Polynomial.aeval_algHom_apply E⟮α⟯.val α_gen p).symm
      have hL2 := (Polynomial.aeval_algHom_apply A.val α_A p).symm
      exact hL1.trans hL2.symm
    refine ⟨((TauCeti.derivationToTrivSqZeroExtEquivLift K A E⟮α⟯).symm
      ⟨ψ_A, AlgHom.ext hψ_A_fst⟩).extendOfIsLocalization (nonZeroDivisors A), fun x ↦ ?_⟩
    have hx : algebraMap E E⟮α⟯ x = algebraMap A E⟮α⟯ (algebraMap E A x) := rfl
    rw [hx, Derivation.extendOfIsLocalization_algebraMap]
    have hC : e_poly.symm (algebraMap E A x) = Polynomial.C x := by
      rw [AlgEquiv.symm_apply_eq]; exact (e_poly.commutes x).symm
    have hval : ψ_A (algebraMap E A x) = ψ_poly (Polynomial.C x) := by
      change ψ_poly (e_poly.symm (algebraMap E A x)) = ψ_poly (Polynomial.C x); rw [hC]
    rw [TauCeti.derivationToTrivSqZeroExtEquivLift_symm_apply, hval,
      Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_C]
    exact hsnd_g x

private def transportDerivation {K F E₁ E₂ : Type*} [CommRing K] [CommRing F] [CommRing E₁]
    [CommRing E₂] [Algebra K F] [Algebra K E₁] [Algebra K E₂] [Algebra F E₁] [Algebra F E₂]
    [IsScalarTower K F E₁] [IsScalarTower K F E₂] (e : E₁ ≃ₐ[F] E₂) (D : Derivation K E₁ E₁) :
    Derivation K E₂ E₂ where
  toFun z := e (D (e.symm z))
  map_add' x y := by simp
  map_smul' r x := by
    have h1 : e.symm (r • x) = r • e.symm x := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply K F E₂,
        e.symm.commutes, ← IsScalarTower.algebraMap_apply K F E₁]
    have h2 : e (r • D (e.symm x)) = r • e (D (e.symm x)) := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply K F E₁,
        e.commutes, ← IsScalarTower.algebraMap_apply K F E₂]
    rw [h1, D.map_smul, h2, RingHom.id_apply]
  map_one_eq_zero' := by simp
  leibniz' x y := by simp [D.leibniz, smul_eq_mul]

/-- **Characteristic-zero Derivation Extension Lemma**: Let `K` be a field of characteristic `0`,
and let `F / K` and `L / F` be field extensions such that `L` is generated over `F` by a finite set
`s` (`IntermediateField.adjoin F s = ⊤`). Then every `K`-derivation `D : Derivation K F F` extends
to a `K`-derivation `D' : Derivation K L L`. -/
theorem extend_of_adjoin_finite_eq_top {K F L : Type*} [Field K] [CharZero K] [Field F] [Field L]
    [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
    (D : Derivation K F F) {s : Set L} (hs : s.Finite)
    (hgen : IntermediateField.adjoin F s = ⊤) :
    ∃ D' : Derivation K L L, ∀ x : F, D' (algebraMap F L x) = algebraMap F L (D x) := by
  classical
  have key : ∀ t : Finset L,
      ∃ D_t : Derivation K (IntermediateField.adjoin F (t : Set L))
        (IntermediateField.adjoin F (t : Set L)),
        ∀ x : F, D_t (algebraMap F _ x) = algebraMap F _ (D x) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      have hempty : IntermediateField.adjoin F ((∅ : Finset L) : Set L) = ⊥ := by
        simp [IntermediateField.adjoin_empty]
      let e0 : F ≃ₐ[F] IntermediateField.adjoin F ((∅ : Finset L) : Set L) :=
        ((IntermediateField.equivOfEq hempty).trans (IntermediateField.botEquiv F L)).symm
      refine ⟨transportDerivation e0 D, fun x ↦ ?_⟩
      change e0 (D (e0.symm (algebraMap F _ x))) = algebraMap F _ (D x)
      rw [AlgEquiv.commutes, Algebra.algebraMap_self, RingHom.id_apply]
      simpa using e0.commutes (D x)
    | @insert a t ha ih =>
      obtain ⟨D_t, hD_t⟩ := ih
      let E := IntermediateField.adjoin F (t : Set L)
      have : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have : IsScalarTower K F E⟮a⟯ :=
        IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext (IsScalarTower.algebraMap_apply K F L c)
      obtain ⟨D_ext, hD_ext⟩ := exists_extend_adjoin_simple (K := K) (E := E) (L := L) D_t a
      have heq : (E⟮a⟯.restrictScalars F) =
          IntermediateField.adjoin F ((insert a t : Finset L) : Set L) := by
        rw [Finset.coe_insert, Set.insert_eq, Set.union_comm,
          ← IntermediateField.adjoin_adjoin_left]
      have hmem_iff : ∀ z : L, z ∈ E⟮a⟯ ↔
          z ∈ IntermediateField.adjoin F ((insert a t : Finset L) : Set L) := fun z ↦ by
        rw [← heq]; rfl
      let e : E⟮a⟯ ≃ₐ[F] IntermediateField.adjoin F ((insert a t : Finset L) : Set L) :=
        { toFun := fun z ↦ ⟨z.val, (hmem_iff z.val).mp z.property⟩
          invFun := fun z ↦ ⟨z.val, (hmem_iff z.val).mpr z.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      refine ⟨transportDerivation e D_ext, fun x ↦ ?_⟩
      change e (D_ext (e.symm (algebraMap F _ x))) = algebraMap F _ (D x)
      have h1 : e.symm (algebraMap F _ x) = algebraMap E E⟮a⟯ (algebraMap F E x) := rfl
      rw [h1, hD_ext, hD_t]; rfl
  obtain ⟨D_top, hD_top⟩ := key hs.toFinset
  have htop : IntermediateField.adjoin F (hs.toFinset : Set L) = ⊤ := by
    simpa [Set.Finite.coe_toFinset] using hgen
  let e_top : IntermediateField.adjoin F (hs.toFinset : Set L) ≃ₐ[F] L :=
    (IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv
  refine ⟨transportDerivation e_top D_top, fun x ↦ ?_⟩
  change e_top (D_top (e_top.symm (algebraMap F L x))) = algebraMap F L (D x)
  have h1 : e_top.symm (algebraMap F L x) = algebraMap F _ x := by
    rw [AlgEquiv.symm_apply_eq, AlgEquiv.commutes]
  rw [h1, hD_top, AlgEquiv.commutes]

end Derivation

end DerivationExtension

section AlgebraicThomSard

namespace MvPolynomial

private theorem derivation_eval_mvPoly {K σ τ B : Type*} [CommRing K] [Fintype σ] [Fintype τ]
    [CommRing B] [Algebra K B] (φ : MvPolynomial (σ ⊕ τ) K →ₐ[K] B) (D : Derivation K B B)
    (p : MvPolynomial (σ ⊕ τ) K) :
    D (φ p) =
      ∑ j : σ, φ (pderiv (Sum.inl j) p) * D (φ (X (Sum.inl j))) +
        ∑ k : τ, φ (pderiv (Sum.inr k) p) * D (φ (X (Sum.inr k))) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]; abel
  | mul_X p u ih =>
    simp only [map_mul, D.leibniz, ih, Derivation.leibniz, pderiv_X, smul_eq_mul, map_add,
      add_mul, Finset.sum_add_distrib]
    have hl : ∀ v : σ ⊕ τ,
        ∑ j : σ, φ (X v) * (φ (pderiv (Sum.inl j) p) * D (φ (X (Sum.inl j)))) =
          ∑ j : σ, φ (X v) * φ (pderiv (Sum.inl j) p) * D (φ (X (Sum.inl j))) := fun v ↦
      Finset.sum_congr rfl fun j _ ↦ by ring
    have hr : ∀ v : σ ⊕ τ,
        ∑ k : τ, φ (X v) * (φ (pderiv (Sum.inr k) p) * D (φ (X (Sum.inr k)))) =
          ∑ k : τ, φ (X v) * φ (pderiv (Sum.inr k) p) * D (φ (X (Sum.inr k))) := fun v ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
    cases u with
    | inl j₀ =>
      have h1 : ∑ j : σ, φ p * φ ((Pi.single (Sum.inl j) (1 : MvPolynomial (σ ⊕ τ) K) :
          (σ ⊕ τ) → MvPolynomial (σ ⊕ τ) K) (Sum.inl j₀)) * D (φ (X (Sum.inl j))) =
          φ p * D (φ (X (Sum.inl j₀))) := by
        rw [Finset.sum_eq_single j₀]
        · simp
        · intro j _ hj
          have hne : (Sum.inl j₀ : σ ⊕ τ) ≠ Sum.inl j := by simp [hj.symm]
          simp [Pi.single_eq_of_ne hne]
        · intro h; exact (h (Finset.mem_univ j₀)).elim
      have h2 : ∑ k : τ, φ p * φ ((Pi.single (Sum.inr k) (1 : MvPolynomial (σ ⊕ τ) K) :
          (σ ⊕ τ) → MvPolynomial (σ ⊕ τ) K) (Sum.inl j₀)) * D (φ (X (Sum.inr k))) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp
      rw [h1, h2, zero_add, mul_add, Finset.mul_sum, Finset.mul_sum, hl, hr]; ring
    | inr k₀ =>
      have h1 : ∑ j : σ, φ p * φ ((Pi.single (Sum.inl j) (1 : MvPolynomial (σ ⊕ τ) K) :
          (σ ⊕ τ) → MvPolynomial (σ ⊕ τ) K) (Sum.inr k₀)) * D (φ (X (Sum.inl j))) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp
      have h2 : ∑ k : τ, φ p * φ ((Pi.single (Sum.inr k) (1 : MvPolynomial (σ ⊕ τ) K) :
          (σ ⊕ τ) → MvPolynomial (σ ⊕ τ) K) (Sum.inr k₀)) * D (φ (X (Sum.inr k))) =
          φ p * D (φ (X (Sum.inr k₀))) := by
        rw [Finset.sum_eq_single k₀]
        · simp
        · intro k _ hk
          have hne : (Sum.inr k₀ : σ ⊕ τ) ≠ Sum.inr k := by simp [hk.symm]
          simp [Pi.single_eq_of_ne hne]
        · intro h; exact (h (Finset.mem_univ k₀)).elim
      rw [h1, h2, zero_add, mul_add, Finset.mul_sum, Finset.mul_sum, hl, hr]; ring

section MainThomSard

/-- The vertical critical ideal `I_bad` of a polynomial family `Φ : ν → MvPolynomial (σ ⊕ τ) K`,
generated by `Φ` together with all full-size `|ν| × |ν|` vertical Jacobian minors. -/
noncomputable def verticalCriticalIdeal {K σ τ ν : Type*} [CommRing K] [Fintype ν]
    (Φ : ν → MvPolynomial (σ ⊕ τ) K) : Ideal (MvPolynomial (σ ⊕ τ) K) :=
  let _ := Classical.decEq ν
  Ideal.span (Set.range Φ) ⊔
    Ideal.span (Set.range fun γ : ν → σ ↦
      (Matrix.of fun i j : ν ↦ pderiv (Sum.inl (γ j)) (Φ i)).det)

theorem verticalCriticalIdeal_def {K σ τ ν : Type*} [CommRing K] [Fintype ν]
    (Φ : ν → MvPolynomial (σ ⊕ τ) K) :
    verticalCriticalIdeal Φ =
      let _ := Classical.decEq ν
      Ideal.span (Set.range Φ) ⊔
        Ideal.span (Set.range fun γ : ν → σ ↦
          (Matrix.of fun i j : ν ↦ pderiv (Sum.inl (γ j)) (Φ i)).det) := rfl

private lemma mem_zeroLocus_verticalCriticalIdeal_iff {K σ τ ν : Type*} [Field K]
    [Finite σ] [Fintype ν] (Φ : ν → MvPolynomial (σ ⊕ τ) K) (x : σ → K) (a : τ → K) :
    Sum.elim x a ∈ zeroLocus K (verticalCriticalIdeal Φ) ↔
      (∀ i, eval (Sum.elim x a) (Φ i) = 0) ∧
        (verticalJacobian Φ x a).rank < Fintype.card ν := by
  classical
  have hle_iff : (verticalJacobian Φ x a).rank < Fintype.card ν ↔
      ∀ γ : ν → σ, (Matrix.of fun i j : ν ↦
        eval (Sum.elim x a) (pderiv (Sum.inl (γ j)) (Φ i))).det = 0 := by
    rw [lt_iff_not_ge, Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    push Not
    refine ⟨fun h γ ↦ ?_, fun h r c ↦ ?_⟩
    · by_cases hinj : Function.Injective γ
      · let e := Fintype.equivFin ν
        have hsub := h e.symm.toEmbedding (e.symm.toEmbedding.trans ⟨γ, hinj⟩)
        have hmat : ((verticalJacobian Φ x a).submatrix e.symm.toEmbedding
            (e.symm.toEmbedding.trans ⟨γ, hinj⟩)) =
            (Matrix.of fun i j : ν ↦
              eval (Sum.elim x a) (pderiv (Sum.inl (γ j)) (Φ i))).submatrix e.symm e.symm := rfl
        rw [hmat, Matrix.det_submatrix_equiv_self] at hsub; exact hsub
      · rw [Function.Injective] at hinj; push Not at hinj
        rcases hinj with ⟨j₁, j₂, hγ, hne⟩
        exact Matrix.det_zero_of_column_eq hne (fun i ↦ by simp [hγ])
    · have hre : Function.Bijective r :=
        (Fintype.bijective_iff_injective_and_card r).mpr ⟨r.injective, by simp⟩
      let er : Fin (Fintype.card ν) ≃ ν := Equiv.ofBijective r hre
      have hmat : ((verticalJacobian Φ x a).submatrix r c) =
          (Matrix.of fun i j : ν ↦
            eval (Sum.elim x a) (pderiv (Sum.inl (c (er.symm j))) (Φ i))).submatrix er er := by
        ext i j; simp [er]
      rw [hmat, Matrix.det_submatrix_equiv_self]; exact h (c ∘ er.symm)
  rw [verticalCriticalIdeal_def, mem_zeroLocus_iff]
  simp only [aeval_eq_eval]
  constructor
  · intro h
    refine ⟨fun i ↦ h (Φ i) (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)),
      hle_iff.mpr fun γ ↦ ?_⟩
    simpa [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map] using
      h _ (Ideal.mem_sup_right (Ideal.subset_span ⟨γ, rfl⟩))
  · rintro ⟨hΦ, hrank⟩ p hp
    rw [hle_iff] at hrank
    have hle : verticalCriticalIdeal Φ ≤ vanishingIdeal K {Sum.elim x a} := by
      rw [verticalCriticalIdeal_def]
      refine sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
      · rintro _ ⟨i, rfl⟩
        exact (mem_vanishingIdeal_singleton_iff (Sum.elim x a) (Φ i)).mpr (by simpa using hΦ i)
      · rintro _ ⟨γ, rfl⟩
        exact (mem_vanishingIdeal_singleton_iff (Sum.elim x a) _).mpr
          (by simpa [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map] using hrank γ)
    simpa [mem_vanishingIdeal_singleton_iff, aeval_eq_eval] using hle hp

variable {K σ τ ν : Type*} [Field K] [IsAlgClosed K] [CharZero K] [Finite τ] [Fintype ν]

private lemma comap_rename_inr_ne_bot_of_minimalPrime [Finite σ]
    (Φ : ν → MvPolynomial (σ ⊕ τ) K)
    (g : MvPolynomial (σ ⊕ τ) K)
    (hsmooth : ∀ (x : σ → K) (a : τ → K), eval (Sum.elim x a) g ≠ 0 →
      (∀ i, eval (Sum.elim x a) (Φ i) = 0) → IsJacobianSmoothAt Φ (Sum.elim x a))
    {P : Ideal (MvPolynomial (σ ⊕ τ) K)} [P.IsPrime]
    (hI : verticalCriticalIdeal Φ ≤ P) (hg : g ∉ P) :
    P.comap (rename Sum.inr : MvPolynomial τ K →ₐ[K] MvPolynomial (σ ⊕ τ) K).toRingHom ≠ ⊥ := by
  classical
  let _ := Fintype.ofFinite σ
  let _ := Fintype.ofFinite τ
  intro hbot
  let R := MvPolynomial (σ ⊕ τ) K
  let A := MvPolynomial τ K
  let Q := R ⧸ P
  let L := FractionRing Q
  let F := FractionRing A
  let rinr : A →+* R := (rename Sum.inr : A →ₐ[K] R).toRingHom
  have hinj_A : Function.Injective ((Ideal.Quotient.mk P).comp rinr) := by
    intro a b hab
    rw [← sub_eq_zero]
    have hmem : a - b ∈ P.comap rinr := by
      rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub]
      exact sub_eq_zero.mpr hab
    exact Ideal.mem_bot.mp (hbot ▸ hmem)
  let ι_AQ : A →+* Q := (Ideal.Quotient.mk P).comp rinr
  let ι_FL : F →+* L := IsFractionRing.map (A := A) (K := F) (B := Q) (L := L) hinj_A
  have hι_map : ∀ a : A, ι_FL (algebraMap A F a) = algebraMap Q L (ι_AQ a) := fun a ↦
    IsLocalization.map_eq _ a
  let _ : Algebra F L := ι_FL.toAlgebra
  have : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap Q L (Ideal.Quotient.mk P (C c)) = ι_FL (algebraMap A F (C c))
    rw [hι_map]
    change algebraMap Q L (Ideal.Quotient.mk P (C c)) =
      algebraMap Q L (Ideal.Quotient.mk P (rename Sum.inr (C c)))
    simp
  let genSet : Set L := Set.range fun j : σ ↦ algebraMap Q L (Ideal.Quotient.mk P (X (Sum.inl j)))
  have hgen_top : IntermediateField.adjoin F genSet = ⊤ := by
    rw [eq_top_iff]; intro z _
    obtain ⟨q₁, q₂, _, rfl⟩ := IsFractionRing.div_surjective (A := Q) z
    have hmem_Q : ∀ q : Q, algebraMap Q L q ∈ IntermediateField.adjoin F genSet := by
      intro q; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
      induction p using MvPolynomial.induction_on with
      | C c =>
        have hc : algebraMap Q L (Ideal.Quotient.mk P (C c)) =
            algebraMap F L (algebraMap K F c) := by
          rw [← IsScalarTower.algebraMap_apply K F L]; rfl
        rw [hc]; exact IntermediateField.algebraMap_mem _ _
      | add p₁ p₂ h₁ h₂ => rw [map_add, map_add]; exact add_mem h₁ h₂
      | mul_X p u hp =>
        rw [map_mul, map_mul]; refine mul_mem hp ?_
        cases u with
        | inl j => exact IntermediateField.subset_adjoin F genSet ⟨j, rfl⟩
        | inr k =>
          have hk : algebraMap Q L (Ideal.Quotient.mk P (X (Sum.inr k))) =
              algebraMap F L (algebraMap A F (X k)) := by
            change algebraMap Q L (Ideal.Quotient.mk P (X (Sum.inr k))) =
              ι_FL (algebraMap A F (X k))
            rw [hι_map]
            change algebraMap Q L (Ideal.Quotient.mk P (X (Sum.inr k))) =
              algebraMap Q L (Ideal.Quotient.mk P (rename Sum.inr (X k)))
            simp
          rw [hk]; exact IntermediateField.algebraMap_mem _ _
    exact div_mem (hmem_Q q₁) (hmem_Q q₂)
  have hexD : ∀ k : τ, ∃ D_k : Derivation K L L,
      ∀ a : A, D_k (algebraMap F L (algebraMap A F a)) =
        algebraMap F L (algebraMap A F (pderiv k a)) := fun k ↦ by
    let D_F : Derivation K F F :=
      ((Algebra.linearMap A F).compDer (pderiv k)).extendOfIsLocalization (nonZeroDivisors A)
    obtain ⟨D_L, hD_L⟩ :=
      Derivation.extend_of_adjoin_finite_eq_top D_F (Set.finite_range _) hgen_top
    exact ⟨D_L, fun a ↦ by
      rw [hD_L, Derivation.extendOfIsLocalization_algebraMap]; rfl⟩
  choose D_L hD_L using hexD
  let φ_L : R →ₐ[K] L := (IsScalarTower.toAlgHom K Q L).comp (Ideal.Quotient.mkₐ K P)
  have hD_inr : ∀ k k' : τ, D_L k (φ_L (X (Sum.inr k'))) = if k' = k then 1 else 0 := by
    intro k k'
    have hX : φ_L (X (Sum.inr k')) = algebraMap F L (algebraMap A F (X k')) := by
      change algebraMap Q L (Ideal.Quotient.mk P (X (Sum.inr k'))) = ι_FL (algebraMap A F (X k'))
      rw [hι_map]
      change algebraMap Q L (Ideal.Quotient.mk P (X (Sum.inr k'))) =
        algebraMap Q L (Ideal.Quotient.mk P (rename Sum.inr (X k')))
      simp
    rw [hX, hD_L k (X k'), pderiv_X, Pi.single_apply]; split_ifs <;> simp
  have hcol_rel : ∀ (i : ν) (k : τ),
      φ_L (pderiv (Sum.inr k) (Φ i)) =
        - ∑ j : σ, φ_L (pderiv (Sum.inl j) (Φ i)) * D_L k (φ_L (X (Sum.inl j))) := by
    intro i k
    have hΦ0 : φ_L (Φ i) = 0 := by
      change algebraMap Q L (Ideal.Quotient.mk P (Φ i)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hI (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))),
        map_zero]
    have h0 := derivation_eval_mvPoly φ_L (D_L k) (Φ i)
    rw [hΦ0, map_zero] at h0
    have hsum_inr : ∑ k' : τ, φ_L (pderiv (Sum.inr k') (Φ i)) * D_L k (φ_L (X (Sum.inr k'))) =
        φ_L (pderiv (Sum.inr k) (Φ i)) := by
      rw [Finset.sum_eq_single k]
      · simp [hD_inr]
      · intro k' _ hk'; simp [hD_inr, hk']
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    rw [hsum_inr] at h0; exact eq_neg_of_add_eq_zero_right h0.symm
  have hex_frac : ∀ (k : τ) (j : σ), ∃ (num den : R), den ∉ P ∧
      φ_L den * D_L k (φ_L (X (Sum.inl j))) = φ_L num := by
    intro k j
    obtain ⟨n, d, hd, hnd⟩ := IsFractionRing.div_surjective (A := Q) (D_L k (φ_L (X (Sum.inl j))))
    obtain ⟨num, rfl⟩ := Ideal.Quotient.mk_surjective n
    obtain ⟨den, rfl⟩ := Ideal.Quotient.mk_surjective d
    refine ⟨num, den, fun hmem ↦
      (mem_nonZeroDivisors_iff_ne_zero.mp hd) (Ideal.Quotient.eq_zero_iff_mem.mpr hmem), ?_⟩
    have hd0 : algebraMap Q L (Ideal.Quotient.mk P den) ≠ 0 := by
      rw [map_ne_zero_iff _ (IsFractionRing.injective Q L)]
      exact mem_nonZeroDivisors_iff_ne_zero.mp hd
    change algebraMap Q L (Ideal.Quotient.mk P den) * D_L k (φ_L (X (Sum.inl j))) =
      algebraMap Q L (Ideal.Quotient.mk P num)
    rw [← hnd, mul_div_cancel₀ _ hd0]
  choose num den hden_notMem hden_eq using hex_frac
  let s : R := ∏ p : τ × σ, den p.1 p.2
  have hs_notMem : s ∉ P := fun hsP ↦ by
    obtain ⟨p, -, hp⟩ := ‹P.IsPrime›.prod_mem_iff.mp hsP; exact hden_notMem p.1 p.2 hp
  have hgs_notMem : g * s ∉ vanishingIdeal K (zeroLocus K P) := by
    rw [IsPrime.vanishingIdeal_zeroLocus P]; exact ‹P.IsPrime›.mul_notMem hg hs_notMem
  rw [mem_vanishingIdeal_iff] at hgs_notMem; push Not at hgs_notMem
  obtain ⟨z, hzP, hzgs⟩ := hgs_notMem
  let x : σ → K := z ∘ Sum.inl
  let a : τ → K := z ∘ Sum.inr
  have hz_eq : z = Sum.elim x a := by ext u; cases u <;> rfl
  rw [hz_eq] at hzP hzgs
  simp only [aeval_eq_eval, map_mul, mul_ne_zero_iff] at hzgs
  rcases hzgs with ⟨hg_ne, hs_ne⟩
  have hden_ne : ∀ k j, eval (Sum.elim x a) (den k j) ≠ 0 := fun k j h0 ↦
    hs_ne (by simp only [s, map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ (k, j)) h0)
  obtain ⟨hΦ_zero, hvrank_lt⟩ :=
    (mem_zeroLocus_verticalCriticalIdeal_iff Φ x a).mp (zeroLocus_anti_mono hI hzP)
  have hcol_at : ∀ (i : ν) (k : τ),
      eval (Sum.elim x a) (pderiv (Sum.inr k) (Φ i)) =
        - ∑ j : σ, eval (Sum.elim x a) (pderiv (Sum.inl j) (Φ i)) *
            (eval (Sum.elim x a) (num k j) / eval (Sum.elim x a) (den k j)) := by
    intro i k
    let s_k : R := ∏ j : σ, den k j
    have hs_split : ∀ j : σ, s_k = (∏ j' ∈ Finset.univ.erase j, den k j') * den k j := fun j ↦
      (Finset.prod_erase_mul Finset.univ (fun j' ↦ den k j') (Finset.mem_univ j)).symm
    have hpoly_mem : s_k * pderiv (Sum.inr k) (Φ i) +
        ∑ j : σ, (∏ j' ∈ Finset.univ.erase j, den k j') * num k j *
          pderiv (Sum.inl j) (Φ i) ∈ P := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      apply IsFractionRing.injective Q L; rw [map_zero]
      change φ_L (s_k * pderiv (Sum.inr k) (Φ i) +
        ∑ j : σ, (∏ j' ∈ Finset.univ.erase j, den k j') * num k j * pderiv (Sum.inl j) (Φ i)) = 0
      rw [map_add, map_mul, hcol_rel i k, map_sum]
      have hterm : ∀ j : σ,
          φ_L ((∏ j' ∈ Finset.univ.erase j, den k j') * num k j * pderiv (Sum.inl j) (Φ i)) =
            φ_L s_k * (φ_L (pderiv (Sum.inl j) (Φ i)) * D_L k (φ_L (X (Sum.inl j)))) := fun j ↦ by
        rw [map_mul, map_mul, ← hden_eq k j, hs_split j, map_mul]; ring
      simp_rw [hterm]; rw [← Finset.mul_sum, mul_neg, neg_add_cancel]
    have heval0 : eval (Sum.elim x a) (s_k * pderiv (Sum.inr k) (Φ i) +
        ∑ j : σ, (∏ j' ∈ Finset.univ.erase j, den k j') * num k j *
          pderiv (Sum.inl j) (Φ i)) = 0 := by simpa [aeval_eq_eval] using hzP _ hpoly_mem
    have hsk_ne : eval (Sum.elim x a) s_k ≠ 0 := by
      simp only [s_k, map_prod]; exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hden_ne k j
    have hterm_ev : ∀ j : σ,
        eval (Sum.elim x a) ((∏ j' ∈ Finset.univ.erase j, den k j') * num k j *
          pderiv (Sum.inl j) (Φ i)) =
          eval (Sum.elim x a) s_k * (eval (Sum.elim x a) (pderiv (Sum.inl j) (Φ i)) *
            (eval (Sum.elim x a) (num k j) / eval (Sum.elim x a) (den k j))) := fun j ↦ by
      rw [hs_split j]; simp only [map_mul]; have hd := hden_ne k j; field_simp [hd]
    simp only [map_add, map_mul, map_sum, hterm_ev, ← Finset.mul_sum] at heval0
    exact eq_neg_of_add_eq_zero_left
      (mul_left_cancel₀ hsk_ne (by rw [mul_add, mul_zero]; exact heval0))
  have hrange_le : Submodule.span K (Set.range (TauCeti.jacobiMatrixAt Φ (Sum.elim x a)).col) ≤
      Submodule.span K (Set.range (verticalJacobian Φ x a).col) := by
    rw [Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    cases u with
    | inl j =>
      exact Submodule.subset_span ⟨j, by ext i; simp [TauCeti.jacobiMatrixAt_apply]⟩
    | inr k =>
      have hcol_eq : (TauCeti.jacobiMatrixAt Φ (Sum.elim x a)).col (Sum.inr k) =
          ∑ j : σ, (-(eval (Sum.elim x a) (num k j) / eval (Sum.elim x a) (den k j))) •
            (verticalJacobian Φ x a).col j := by
        ext i
        simp only [Matrix.col_apply, TauCeti.jacobiMatrixAt_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, verticalJacobian_apply, hcol_at i k, neg_mul,
          Finset.sum_neg_distrib, mul_comm]
      rw [hcol_eq]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hrank_le : (TauCeti.jacobiMatrixAt Φ (Sum.elim x a)).rank ≤
      (verticalJacobian Φ x a).rank := by
    rw [← Matrix.finrank_span_range_col, ← Matrix.finrank_span_range_col]
    exact Submodule.finrank_mono hrange_le
  have hfull : (TauCeti.jacobiMatrixAt Φ (Sum.elim x a)).rank = Fintype.card ν :=
    (hsmooth x a hg_ne hΦ_zero).2
  omega

/-- **Weak Algebraic Transversality (Algebraic Thom–Sard Theorem)**:
Over an algebraically closed field `K` of characteristic `0`, let `Φ : ν → MvPolynomial (σ ⊕ τ) K`
and `g : MvPolynomial (σ ⊕ τ) K` be such that `Φ` is Jacobian-smooth at every common zero `(x, a)`
in the open locus `D(g)`. Then there exists a nonzero base polynomial `h : MvPolynomial τ K` such
that for every base parameter `a : τ → K` with `eval a h ≠ 0` and every `x : σ → K` with
`eval (Sum.elim x a) g ≠ 0` and `∀ i, eval (Sum.elim x a) (Φ i) = 0`, the vertical Jacobian has
full row rank `(verticalJacobian Φ x a).rank = Fintype.card ν`. -/
theorem exists_ne_zero_verticalJacobian_rank_eq [Finite σ] (Φ : ν → MvPolynomial (σ ⊕ τ) K)
    (g : MvPolynomial (σ ⊕ τ) K)
    (hsmooth : ∀ (x : σ → K) (a : τ → K), eval (Sum.elim x a) g ≠ 0 →
      (∀ i, eval (Sum.elim x a) (Φ i) = 0) → IsJacobianSmoothAt Φ (Sum.elim x a)) :
    ∃ h : MvPolynomial τ K, h ≠ 0 ∧
      ∀ (a : τ → K), eval a h ≠ 0 →
        ∀ (x : σ → K), eval (Sum.elim x a) g ≠ 0 →
          (∀ i, eval (Sum.elim x a) (Φ i) = 0) →
            (verticalJacobian Φ x a).rank = Fintype.card ν := by
  classical
  let I := verticalCriticalIdeal Φ
  have hfin : I.minimalPrimes.Finite := I.finite_minimalPrimes_of_isNoetherianRing
  let S_min : Finset (Ideal (MvPolynomial (σ ⊕ τ) K)) := hfin.toFinset.filter fun P ↦ g ∉ P
  have hex_hP : ∀ P ∈ S_min, ∃ hP : MvPolynomial τ K, hP ≠ 0 ∧ rename Sum.inr hP ∈ P := by
    intro P hP
    have hP_min : P ∈ I.minimalPrimes := (hfin.mem_toFinset).mp (Finset.mem_filter.mp hP).1
    have hgP : g ∉ P := (Finset.mem_filter.mp hP).2
    have : P.IsPrime := hP_min.1.1
    obtain ⟨hP, hhP_mem, hhP_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (comap_rename_inr_ne_bot_of_minimalPrime Φ g hsmooth hP_min.1.2 hgP)
    exact ⟨hP, hhP_ne, hhP_mem⟩
  choose hP hhP_ne hhP_mem using hex_hP
  let h : MvPolynomial τ K := ∏ P ∈ S_min.attach, hP P.val P.property
  refine ⟨h, Finset.prod_ne_zero_iff.mpr fun P _ ↦ hhP_ne P.val P.property, fun a ha x hxg hΦ ↦ ?_⟩
  refine le_antisymm (verticalJacobian Φ x a).rank_le_card_height (not_lt.mp fun hlt ↦ ?_)
  have hcrit : Sum.elim x a ∈ zeroLocus K I :=
    (mem_zeroLocus_verticalCriticalIdeal_iff Φ x a).mpr ⟨hΦ, hlt⟩
  let m_xa : Ideal (MvPolynomial (σ ⊕ τ) K) := vanishingIdeal K {Sum.elim x a}
  have hI_le : I ≤ m_xa :=
    le_zeroLocus_iff_le_vanishingIdeal.mp (Set.singleton_subset_iff.mpr hcrit)
  obtain ⟨P, hP_min, hP_le⟩ := Ideal.exists_minimalPrimes_le hI_le
  have hg_not_P : g ∉ P := fun hgP ↦
    hxg (by simpa [m_xa, mem_vanishingIdeal_singleton_iff, aeval_eq_eval] using hP_le hgP)
  have hP_S : P ∈ S_min := Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hP_min, hg_not_P⟩
  have hhP_eval : eval a (hP P hP_S) = 0 := by
    have hmem : rename Sum.inr (hP P hP_S) ∈ m_xa := hP_le (hhP_mem P hP_S)
    rw [mem_vanishingIdeal_singleton_iff, aeval_eq_eval, eval_rename] at hmem
    simpa [Function.comp_def] using hmem
  apply ha; simp only [h, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_attach S_min ⟨P, hP_S⟩) hhP_eval

/-- Equivalent formulation of `MvPolynomial.exists_ne_zero_verticalJacobian_rank_eq` in terms of
`MvPolynomial.IsJacobianSmoothAt` of the base-specialized polynomial system
`fun i ↦ aeval (Sum.elim X (C ∘ a)) (Φ i)`. -/
theorem exists_ne_zero_isJacobianSmoothAt_aeval [Finite σ] (Φ : ν → MvPolynomial (σ ⊕ τ) K)
    (g : MvPolynomial (σ ⊕ τ) K)
    (hsmooth : ∀ (x : σ → K) (a : τ → K), eval (Sum.elim x a) g ≠ 0 →
      (∀ i, eval (Sum.elim x a) (Φ i) = 0) → IsJacobianSmoothAt Φ (Sum.elim x a)) :
    ∃ h : MvPolynomial τ K, h ≠ 0 ∧
      ∀ (a : τ → K), eval a h ≠ 0 →
        ∀ (x : σ → K), eval (Sum.elim x a) g ≠ 0 →
          (∀ i, eval (Sum.elim x a) (Φ i) = 0) →
            IsJacobianSmoothAt (fun i ↦ aeval (Sum.elim X (C ∘ a)) (Φ i)) x := by
  obtain ⟨h, hh, H⟩ := exists_ne_zero_verticalJacobian_rank_eq Φ g hsmooth
  refine ⟨h, hh, fun a ha x hxg hΦ ↦ ?_⟩
  have hjac : TauCeti.jacobiMatrixAt (fun i ↦ aeval (Sum.elim X (C ∘ a)) (Φ i)) x =
      verticalJacobian Φ x a := by
    ext i j
    rw [TauCeti.jacobiMatrixAt_apply, verticalJacobian_apply_eq_eval_pderiv_aeval]
  rw [isJacobianSmoothAt_iff, TauCeti.mem_affineZeroLocus, hjac]
  exact ⟨fun i ↦ by rw [eval_aeval_sumElim_X_C]; exact hΦ i, H a ha x hxg hΦ⟩

/-- Global (`g = 1`) specialization of `MvPolynomial.exists_ne_zero_verticalJacobian_rank_eq`. -/
theorem exists_ne_zero_verticalJacobian_rank_eq_one [Finite σ] (Φ : ν → MvPolynomial (σ ⊕ τ) K)
    (hsmooth : ∀ (x : σ → K) (a : τ → K),
      (∀ i, eval (Sum.elim x a) (Φ i) = 0) → IsJacobianSmoothAt Φ (Sum.elim x a)) :
    ∃ h : MvPolynomial τ K, h ≠ 0 ∧
      ∀ (a : τ → K), eval a h ≠ 0 →
        ∀ (x : σ → K), (∀ i, eval (Sum.elim x a) (Φ i) = 0) →
          (verticalJacobian Φ x a).rank = Fintype.card ν := by
  obtain ⟨h, hh, H⟩ := exists_ne_zero_verticalJacobian_rank_eq Φ 1
    (fun x a _ hΦ ↦ hsmooth x a hΦ)
  exact ⟨h, hh, fun a ha x hΦ ↦ H a ha x (by simp) hΦ⟩

/-- **Overdetermined Generic Emptiness Corollary**: If `Fintype.card σ < Fintype.card ν` and `Φ` is
Jacobian-smooth on `D(g) ∩ V(Φ)`, then for generic base parameters `a` (`eval a h ≠ 0`) the fiber
`D(g(·, a)) ∩ V(Φ(·, a))` is empty. -/
theorem exists_ne_zero_not_common_zero_of_card_lt [Fintype σ] (Φ : ν → MvPolynomial (σ ⊕ τ) K)
    (g : MvPolynomial (σ ⊕ τ) K) (hcard : Fintype.card σ < Fintype.card ν)
    (hsmooth : ∀ (x : σ → K) (a : τ → K), eval (Sum.elim x a) g ≠ 0 →
      (∀ i, eval (Sum.elim x a) (Φ i) = 0) → IsJacobianSmoothAt Φ (Sum.elim x a)) :
    ∃ h : MvPolynomial τ K, h ≠ 0 ∧
      ∀ (a : τ → K), eval a h ≠ 0 →
        ∀ (x : σ → K), eval (Sum.elim x a) g ≠ 0 →
          ¬ (∀ i, eval (Sum.elim x a) (Φ i) = 0) := by
  obtain ⟨h, hh, H⟩ := exists_ne_zero_verticalJacobian_rank_eq Φ g hsmooth
  refine ⟨h, hh, fun a ha x hxg hΦ ↦ ?_⟩
  have hrank := H a ha x hxg hΦ
  have hle : (verticalJacobian Φ x a).rank ≤ Fintype.card σ :=
    (verticalJacobian Φ x a).rank_le_card_width
  omega

/-- **Finite-System Simultaneous Transversality Corollary**: Given finitely many smooth parametric
systems `(Φ α, g α)` indexed by `α : ι`, a single nonzero base polynomial `h : MvPolynomial τ K`
simultaneously certifies vertical smoothness for all `α`. -/
theorem exists_ne_zero_forall_verticalJacobian_rank_eq [Finite σ] {ι : Type*} [Finite ι]
    {ν_fam : ι → Type*} [∀ α, Fintype (ν_fam α)]
    (Φ : ∀ α, ν_fam α → MvPolynomial (σ ⊕ τ) K) (g : ι → MvPolynomial (σ ⊕ τ) K)
    (hsmooth : ∀ α (x : σ → K) (a : τ → K), eval (Sum.elim x a) (g α) ≠ 0 →
      (∀ i, eval (Sum.elim x a) (Φ α i) = 0) → IsJacobianSmoothAt (Φ α) (Sum.elim x a)) :
    ∃ h : MvPolynomial τ K, h ≠ 0 ∧
      ∀ (a : τ → K), eval a h ≠ 0 →
        ∀ α (x : σ → K), eval (Sum.elim x a) (g α) ≠ 0 →
          (∀ i, eval (Sum.elim x a) (Φ α i) = 0) →
            (verticalJacobian (Φ α) x a).rank = Fintype.card (ν_fam α) := by
  classical
  cases nonempty_fintype ι
  choose hα hhα Hα using fun α : ι ↦
    exists_ne_zero_verticalJacobian_rank_eq (Φ α) (g α) (hsmooth α)
  refine ⟨∏ α : ι, hα α, Finset.prod_ne_zero_iff.mpr fun α _ ↦ hhα α, fun a ha α x hxg hΦ ↦ ?_⟩
  exact Hα α a (fun h0 ↦ ha (by rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ α) h0))
    x hxg hΦ

end MainThomSard

section ParametricFubini

/-- **Parametric Fubini Zariski-Open Projection**: Given a nonzero polynomial
`h : MvPolynomial (τ₁ ⊕ τ₂) R` over any commutative ring `R`, there exists a nonzero coefficient
polynomial `h₁ : MvPolynomial τ₁ R` such that for every `a₁ : τ₁ → R` with `eval a₁ h₁ ≠ 0`,
the specialized polynomial `aeval (Sum.elim (C ∘ a₁) X) h : MvPolynomial τ₂ R` is nonzero. -/
theorem exists_ne_zero_aeval_ne_zero {R τ₁ τ₂ : Type*} [CommRing R]
    {h : MvPolynomial (τ₁ ⊕ τ₂) R} (hh : h ≠ 0) :
    ∃ h₁ : MvPolynomial τ₁ R, h₁ ≠ 0 ∧
      ∀ a₁ : τ₁ → R, eval a₁ h₁ ≠ 0 →
        aeval (Sum.elim (C ∘ a₁) X) h ≠ (0 : MvPolynomial τ₂ R) := by
  let e := (sumAlgEquiv R τ₂ τ₁).symm.trans (renameEquiv R (Equiv.sumComm τ₂ τ₁))
  let q : MvPolynomial τ₂ (MvPolynomial τ₁ R) := e.symm h
  have hq : q ≠ 0 := fun h0 ↦ hh (by simpa [q] using congr_arg e h0)
  obtain ⟨m, hm⟩ : ∃ m : τ₂ →₀ ℕ, q.coeff m ≠ 0 := by
    by_contra! hall; exact hq (MvPolynomial.ext _ _ fun m ↦ by simp [hall m])
  refine ⟨q.coeff m, hm, fun a₁ ha₁ hzero ↦ ha₁ ?_⟩
  have hmap : aeval (Sum.elim (C ∘ a₁) X) h = MvPolynomial.map (eval a₁) q := by
    have hcomp : aeval (Sum.elim (C ∘ a₁) X) =
        (MvPolynomial.mapAlgHom (aeval a₁)).comp e.symm.toAlgHom := by
      ext u
      cases u with
      | inl t₁ =>
        have : e.symm (X (Sum.inl t₁)) = C (X t₁) := by
          rw [AlgEquiv.symm_apply_eq]; simp [e, sumAlgEquiv_symm_C_X]
        simp [this]
      | inr t₂ =>
        have : e.symm (X (Sum.inr t₂)) = X t₂ := by
          rw [AlgEquiv.symm_apply_eq]; simp [e, sumAlgEquiv_symm_X]
        simp [this]
    simpa [aeval_eq_eval] using DFunLike.congr_fun hcomp h
  have hcoeff := congr_arg (fun p : MvPolynomial τ₂ R ↦ p.coeff m) hmap
  simp only [hzero, coeff_map] at hcoeff
  simpa using hcoeff.symm

end ParametricFubini

end MvPolynomial

end AlgebraicThomSard

section MatrixRankDropStrata

namespace Matrix

variable {K : Type*} [Field K] {a b ρ : ℕ}

/-- The generic `a × b` matrix of coordinate variables in `MvPolynomial (Fin a × Fin b) R`. -/
noncomputable def genericMatrix (R : Type*) [CommSemiring R] (a b : ℕ) :
    Matrix (Fin a) (Fin b) (MvPolynomial (Fin a × Fin b) R) :=
  Matrix.of fun i j ↦ X (i, j)

@[simp] theorem genericMatrix_apply (R : Type*) [CommSemiring R] (a b : ℕ) (i : Fin a) (j : Fin b) :
    genericMatrix R a b i j = X (i, j) := rfl

/-- The `ρ × ρ` pivot minor polynomial `(genericMatrix R a b).submatrix r_emb c_emb |>.det`. -/
noncomputable def pivotMinorPoly (R : Type*) [CommRing R] (r_emb : Fin ρ ↪ Fin a)
    (c_emb : Fin ρ ↪ Fin b) : MvPolynomial (Fin a × Fin b) R :=
  ((genericMatrix R a b).submatrix r_emb c_emb).det

theorem pivotMinorPoly_def (R : Type*) [CommRing R] (r_emb : Fin ρ ↪ Fin a)
    (c_emb : Fin ρ ↪ Fin b) :
    pivotMinorPoly R r_emb c_emb = ((genericMatrix R a b).submatrix r_emb c_emb).det := rfl

@[simp] theorem eval_pivotMinorPoly {R : Type*} [CommRing R] (r_emb : Fin ρ ↪ Fin a)
    (c_emb : Fin ρ ↪ Fin b) (M : Matrix (Fin a) (Fin b) R) :
    eval (Function.uncurry M) (pivotMinorPoly R r_emb c_emb) = (M.submatrix r_emb c_emb).det := by
  rw [pivotMinorPoly_def, RingHom.map_det]; congr 1; ext i j; simp [Function.uncurry]

/-- Complementary row indices outside `Set.range r_emb`. -/
abbrev ComplRow (r_emb : Fin ρ ↪ Fin a) : Type := {i : Fin a // i ∉ Set.range r_emb}

/-- Complementary column indices outside `Set.range c_emb`. -/
abbrev ComplCol (c_emb : Fin ρ ↪ Fin b) : Type := {j : Fin b // j ∉ Set.range c_emb}

/-- Cardinality of complementary rows: `Fintype.card (ComplRow r_emb) = a - ρ`. -/
theorem card_complRow (r_emb : Fin ρ ↪ Fin a) : Fintype.card (ComplRow r_emb) = a - ρ := by
  classical
  have h2 : Finset.univ.filter (fun i : Fin a ↦ i ∉ Set.range r_emb) =
      Finset.univ \ Finset.univ.image r_emb := by ext i; simp [Set.mem_range]
  rw [Fintype.card_subtype, h2, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
    Fintype.card_fin, Finset.card_image_of_injective _ r_emb.injective, Finset.card_univ,
    Fintype.card_fin]

/-- Cardinality of complementary columns: `Fintype.card (ComplCol c_emb) = b - ρ`. -/
theorem card_complCol (c_emb : Fin ρ ↪ Fin b) : Fintype.card (ComplCol c_emb) = b - ρ := by
  classical
  have h2 : Finset.univ.filter (fun j : Fin b ↦ j ∉ Set.range c_emb) =
      Finset.univ \ Finset.univ.image c_emb := by ext j; simp [Set.mem_range]
  rw [Fintype.card_subtype, h2, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
    Fintype.card_fin, Finset.card_image_of_injective _ c_emb.injective, Finset.card_univ,
    Fintype.card_fin]

/-- Total number of bordered-minor equations: `(a - ρ) * (b - ρ)`. -/
theorem card_complRow_prod_complCol (r_emb : Fin ρ ↪ Fin a) (c_emb : Fin ρ ↪ Fin b) :
    Fintype.card (ComplRow r_emb × ComplCol c_emb) = (a - ρ) * (b - ρ) := by
  rw [Fintype.card_prod, card_complRow, card_complCol]

/-- The `(ρ + 1) × (ρ + 1)` bordered-minor polynomial attached to a pivot submatrix
`(r_emb, c_emb)` and a complementary row-column pair `(i, j)`. -/
noncomputable def borderedMinorPoly (R : Type*) [CommRing R] (r_emb : Fin ρ ↪ Fin a)
    (c_emb : Fin ρ ↪ Fin b) (p : ComplRow r_emb × ComplCol c_emb) :
    MvPolynomial (Fin a × Fin b) R :=
  ((genericMatrix R a b).submatrix (Sum.elim r_emb (fun _ : Unit ↦ p.1.val))
    (Sum.elim c_emb (fun _ : Unit ↦ p.2.val))).det

theorem borderedMinorPoly_def (R : Type*) [CommRing R] (r_emb : Fin ρ ↪ Fin a)
    (c_emb : Fin ρ ↪ Fin b) (p : ComplRow r_emb × ComplCol c_emb) :
    borderedMinorPoly R r_emb c_emb p =
      ((genericMatrix R a b).submatrix (Sum.elim r_emb (fun _ : Unit ↦ p.1.val))
        (Sum.elim c_emb (fun _ : Unit ↦ p.2.val))).det := rfl

@[simp] theorem eval_borderedMinorPoly {R : Type*} [CommRing R] (r_emb : Fin ρ ↪ Fin a)
    (c_emb : Fin ρ ↪ Fin b) (p : ComplRow r_emb × ComplCol c_emb) (M : Matrix (Fin a) (Fin b) R) :
    eval (Function.uncurry M) (borderedMinorPoly R r_emb c_emb p) =
      (M.submatrix (Sum.elim r_emb (fun _ : Unit ↦ p.1.val))
        (Sum.elim c_emb (fun _ : Unit ↦ p.2.val))).det := by
  rw [borderedMinorPoly_def, RingHom.map_det]; congr 1
  ext u v; cases u <;> cases v <;> simp [Function.uncurry]

/-- **Bordered-Minor Rank-Drop Criterion**: At any matrix `M : Matrix (Fin a) (Fin b) K` whose
`ρ × ρ` pivot submatrix `(r_emb, c_emb)` is nonsingular, `M.rank = ρ` holds if and only if all
`(a - ρ) * (b - ρ)` bordered-minor polynomials vanish at `M`. -/
theorem rank_eq_iff_eval_borderedMinorPoly_eq_zero (r_emb : Fin ρ ↪ Fin a) (c_emb : Fin ρ ↪ Fin b)
    (M : Matrix (Fin a) (Fin b) K)
    (hpiv : eval (Function.uncurry M) (pivotMinorPoly K r_emb c_emb) ≠ 0) :
    M.rank = ρ ↔ ∀ p : ComplRow r_emb × ComplCol c_emb,
      eval (Function.uncurry M) (borderedMinorPoly K r_emb c_emb p) = 0 := by
  classical
  rw [eval_pivotMinorPoly] at hpiv
  let A : Matrix (Fin ρ) (Fin ρ) K := M.submatrix r_emb c_emb
  have hA_det : A.det ≠ 0 := hpiv
  let _ : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hA_det)
  let eR : Fin ρ ⊕ ComplRow r_emb ≃ Fin a :=
    Equiv.ofBijective (Sum.elim r_emb Subtype.val) ⟨by
      rintro (i₁ | ⟨i₁, hi₁⟩) (i₂ | ⟨i₂, hi₂⟩) h
      · exact congrArg Sum.inl (r_emb.injective h)
      · exact (hi₂ ⟨i₁, h⟩).elim
      · exact (hi₁ ⟨i₂, h.symm⟩).elim
      · exact congrArg Sum.inr (Subtype.ext h),
      fun i ↦ by
        by_cases h : i ∈ Set.range r_emb
        · obtain ⟨k, rfl⟩ := h; exact ⟨Sum.inl k, rfl⟩
        · exact ⟨Sum.inr ⟨i, h⟩, rfl⟩⟩
  let eC : Fin ρ ⊕ ComplCol c_emb ≃ Fin b :=
    Equiv.ofBijective (Sum.elim c_emb Subtype.val) ⟨by
      rintro (j₁ | ⟨j₁, hj₁⟩) (j₂ | ⟨j₂, hj₂⟩) h
      · exact congrArg Sum.inl (c_emb.injective h)
      · exact (hj₂ ⟨j₁, h⟩).elim
      · exact (hj₁ ⟨j₂, h.symm⟩).elim
      · exact congrArg Sum.inr (Subtype.ext h),
      fun j ↦ by
        by_cases h : j ∈ Set.range c_emb
        · obtain ⟨k, rfl⟩ := h; exact ⟨Sum.inl k, rfl⟩
        · exact ⟨Sum.inr ⟨j, h⟩, rfl⟩⟩
  let B : Matrix (Fin ρ) (ComplCol c_emb) K := M.submatrix r_emb Subtype.val
  let C : Matrix (ComplRow r_emb) (Fin ρ) K := M.submatrix Subtype.val c_emb
  let D : Matrix (ComplRow r_emb) (ComplCol c_emb) K := M.submatrix Subtype.val Subtype.val
  have hblock : M.submatrix eR eC = Matrix.fromBlocks A B C D := by
    ext u v; cases u <;> cases v <;> rfl
  let S : Matrix (ComplRow r_emb) (ComplCol c_emb) K := D - C * ⅟A * B
  have hS_entry : ∀ (i : ComplRow r_emb) (j : ComplCol c_emb),
      eval (Function.uncurry M) (borderedMinorPoly K r_emb c_emb (i, j)) = A.det * S i j := by
    intro i j; rw [eval_borderedMinorPoly]
    have hsub : M.submatrix (Sum.elim r_emb (fun _ : Unit ↦ i.val))
        (Sum.elim c_emb (fun _ : Unit ↦ j.val)) =
        Matrix.fromBlocks A (Matrix.of fun k _ ↦ B k j) (Matrix.of fun _ l ↦ C i l)
          (Matrix.of fun _ _ ↦ D i j) := by ext u v; cases u <;> cases v <;> rfl
    rw [hsub, Matrix.det_fromBlocks₁₁]; congr 1
    rw [Matrix.det_unique]; simp only [S, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply]
  have hrank_eq : M.rank = ρ + S.rank := by
    rw [← Matrix.rank_submatrix M eR eC, hblock,
      Matrix.rank_fromBlocks_eq_add_rank_sub A (G := ⅟A)
        (by rw [mul_invOf_self, Matrix.one_mul])
        (by rw [Matrix.mul_assoc, invOf_mul_self, Matrix.mul_one]),
      Matrix.rank_of_det_ne_zero hA_det, Fintype.card_fin]
  have hiff_S : M.rank = ρ ↔ S = 0 := by
    rw [hrank_eq, Nat.add_eq_left, Matrix.rank_eq_zero_iff]
  rw [hiff_S, ← Matrix.ext_iff]
  simp only [hS_entry, mul_eq_zero, hA_det, false_or, Prod.forall, Matrix.zero_apply]

/-- Equivalent `M.rank ≤ ρ` version of `Matrix.rank_eq_iff_eval_borderedMinorPoly_eq_zero`. -/
theorem rank_le_iff_eval_borderedMinorPoly_eq_zero (r_emb : Fin ρ ↪ Fin a) (c_emb : Fin ρ ↪ Fin b)
    (M : Matrix (Fin a) (Fin b) K)
    (hpiv : eval (Function.uncurry M) (pivotMinorPoly K r_emb c_emb) ≠ 0) :
    M.rank ≤ ρ ↔ ∀ p : ComplRow r_emb × ComplCol c_emb,
      eval (Function.uncurry M) (borderedMinorPoly K r_emb c_emb p) = 0 := by
  have hge : ρ ≤ M.rank := by
    rw [eval_pivotMinorPoly] at hpiv
    calc ρ = (M.submatrix r_emb c_emb).rank := by
            rw [Matrix.rank_of_det_ne_zero hpiv, Fintype.card_fin]
      _ ≤ M.rank := Matrix.rank_submatrix_le M r_emb c_emb
  rw [← rank_eq_iff_eval_borderedMinorPoly_eq_zero r_emb c_emb M hpiv]; omega

/-- Partial derivative of a bordered minor polynomial with respect to a complementary matrix entry
`(i', j')`: equals `pivotMinorPoly` if `(i', j') = (i, j)` and `0` otherwise. -/
theorem pderiv_borderedMinorPoly_compl {R : Type*} [CommRing R] (r_emb : Fin ρ ↪ Fin a)
    (c_emb : Fin ρ ↪ Fin b) (p q : ComplRow r_emb × ComplCol c_emb) :
    pderiv (q.1.val, q.2.val) (borderedMinorPoly R r_emb c_emb p) =
      if p = q then pivotMinorPoly R r_emb c_emb else 0 := by
  classical
  let M_p : Matrix (Fin ρ ⊕ Unit) (Fin ρ ⊕ Unit) (MvPolynomial (Fin a × Fin b) R) :=
    (genericMatrix R a b).submatrix (Sum.elim r_emb (fun _ : Unit ↦ p.1.val))
      (Sum.elim c_emb (fun _ : Unit ↦ p.2.val))
  rw [borderedMinorPoly_def]
  change pderiv (q.1.val, q.2.val) M_p.det = if p = q then pivotMinorPoly R r_emb c_emb else 0
  rw [Matrix.det_apply, map_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin ρ ⊕ Unit),
      pderiv (q.1.val, q.2.val) (Equiv.Perm.sign σ • ∏ u, M_p (σ u) u) =
        if p = q ∧ σ (Sum.inr ()) = Sum.inr () then
          Equiv.Perm.sign σ • ∏ k : Fin ρ, M_p (σ (Sum.inl k)) (Sum.inl k)
        else 0 := by
    intro σ
    rw [Units.smul_def, Units.smul_def, map_zsmul]
    have hprod : ∏ u : Fin ρ ⊕ Unit, M_p (σ u) u =
        (∏ k : Fin ρ, M_p (σ (Sum.inl k)) (Sum.inl k)) * M_p (σ (Sum.inr ())) (Sum.inr ()) := by
      rw [Fintype.prod_sum_type]; congr 1
      exact Fintype.prod_unique (fun u : Unit ↦ M_p (σ (Sum.inr u)) (Sum.inr u))
    rw [hprod, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hleft0 : pderiv (q.1.val, q.2.val) (∏ k : Fin ρ, M_p (σ (Sum.inl k)) (Sum.inl k)) = 0 := by
      have hfactor : ∀ k : Fin ρ, pderiv (q.1.val, q.2.val) (M_p (σ (Sum.inl k)) (Sum.inl k)) =
          0 := by
        intro k
        change pderiv (q.1.val, q.2.val)
          (X (Sum.elim r_emb (fun _ : Unit ↦ p.1.val) (σ (Sum.inl k)), c_emb k)) = 0
        exact pderiv_X_of_ne (fun h ↦ q.2.property ⟨k, congrArg Prod.snd h⟩)
      clear hprod
      induction (Finset.univ : Finset (Fin ρ)) using Finset.induction_on with
      | empty => simp
      | @insert k s hks ih => rw [Finset.prod_insert hks, Derivation.leibniz, hfactor k, ih]; simp
    rw [hleft0, mul_zero, add_zero]
    have hright : pderiv (q.1.val, q.2.val) (M_p (σ (Sum.inr ())) (Sum.inr ())) =
        if p = q ∧ σ (Sum.inr ()) = Sum.inr () then 1 else 0 := by
      change pderiv (q.1.val, q.2.val)
        (X (Sum.elim r_emb (fun _ : Unit ↦ p.1.val) (σ (Sum.inr ())), p.2.val)) = _
      rw [pderiv_X, Pi.single_apply]
      have hiff : ((q.1.val, q.2.val) =
          (Sum.elim r_emb (fun _ : Unit ↦ p.1.val) (σ (Sum.inr ())), p.2.val)) ↔
          p = q ∧ σ (Sum.inr ()) = Sum.inr () := by
        constructor
        · intro h
          cases hσ : σ (Sum.inr ()) with
          | inl k => exact (q.1.property ⟨k, by simpa [hσ] using (congrArg Prod.fst h).symm⟩).elim
          | inr u =>
            refine ⟨Prod.ext (Subtype.ext (by simpa [hσ] using (congrArg Prod.fst h).symm))
              (Subtype.ext (congrArg Prod.snd h).symm), by simp⟩
        · rintro ⟨rfl, hσ⟩; rw [hσ]; rfl
      by_cases hcond : p = q ∧ σ (Sum.inr ()) = Sum.inr ()
      · simp [hcond, hiff.mpr hcond]
      · have hne : ¬ ((Sum.elim r_emb (fun _ : Unit ↦ p.1.val) (σ (Sum.inr ())), p.2.val) =
            (q.1.val, q.2.val)) := fun heq ↦ hcond (hiff.mp heq.symm)
        rw [ite_eq_right_iff.mpr fun heq ↦ (hne heq).elim,
          ite_eq_right_iff.mpr fun hc ↦ (hcond hc).elim]
    rw [hright]; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ]
  by_cases hpq : p = q
  · subst hpq; simp only [true_and]; rw [pivotMinorPoly_def, Matrix.det_apply]
    let emb : Equiv.Perm (Fin ρ) ↪ Equiv.Perm (Fin ρ ⊕ Unit) :=
      ⟨fun τ ↦ Equiv.Perm.sumCongr τ 1, fun τ₁ τ₂ h ↦ Equiv.ext fun k ↦ by
        simpa using Equiv.congr_fun h (Sum.inl k)⟩
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun σ : Equiv.Perm (Fin ρ ⊕ Unit) ↦
        σ (Sum.inr ()) = Sum.inr ()) = Finset.univ.map emb := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hfix
        have h_inl : ∀ k : Fin ρ, ∃ k' : Fin ρ, σ (Sum.inl k) = Sum.inl k' := fun k ↦ by
          cases h : σ (Sum.inl k) with
          | inl k' => exact ⟨k', rfl⟩
          | inr u =>
            have : u = () := rfl; subst this
            have := σ.injective (h.trans hfix.symm); simp at this
        have h_inl_symm : ∀ k : Fin ρ, ∃ k' : Fin ρ, σ.symm (Sum.inl k) = Sum.inl k' := fun k ↦ by
          cases h : σ.symm (Sum.inl k) with
          | inl k' => exact ⟨k', rfl⟩
          | inr u =>
            have : u = () := rfl; subst this
            have h2 := congr_arg σ h; rw [σ.apply_symm_apply, hfix] at h2; simp at h2
        choose f hf using h_inl
        choose g hg using h_inl_symm
        let τ : Equiv.Perm (Fin ρ) :=
          { toFun := f, invFun := g
            left_inv := fun k ↦ by
              have h2 := hg (f k)
              rw [← hf k, σ.symm_apply_apply] at h2
              exact Sum.inl.inj h2.symm
            right_inv := fun k ↦ by
              have h2 := hf (g k)
              rw [← hg k, σ.apply_symm_apply] at h2
              exact Sum.inl.inj h2.symm }
        refine ⟨τ, ?_⟩; ext u; cases u with
        | inl k => exact (hf k).symm
        | inr u => exact hfix.symm
      · rintro ⟨τ, rfl⟩; rfl
    rw [hfilt, Finset.sum_map]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    change Equiv.Perm.sign (Equiv.Perm.sumCongr τ 1) •
        ∏ k : Fin ρ, M_p (Equiv.Perm.sumCongr τ 1 (Sum.inl k)) (Sum.inl k) = _
    rw [Equiv.Perm.sign_sumCongr, map_one, mul_one]; rfl
  · simp only [hpq, false_and, ↓reduceIte, Finset.sum_const_zero]

/-- **Matrix Rank-Drop Stratum Smoothness**: At every matrix `M : Matrix (Fin a) (Fin b) K` of
rank `ρ` with nonvanishing `ρ × ρ` pivot minor `(M.submatrix r_emb c_emb).det ≠ 0`, the system
`borderedMinorPoly K r_emb c_emb` of `(a - ρ) * (b - ρ)` bordered-minor equations is
Jacobian-smooth (`MvPolynomial.IsJacobianSmoothAt`) of full row rank `(a - ρ) * (b - ρ)`. -/
theorem isJacobianSmoothAt_borderedMinorPoly (r_emb : Fin ρ ↪ Fin a) (c_emb : Fin ρ ↪ Fin b)
    (M : Matrix (Fin a) (Fin b) K)
    (hpiv : eval (Function.uncurry M) (pivotMinorPoly K r_emb c_emb) ≠ 0)
    (hrank : M.rank = ρ) :
    IsJacobianSmoothAt (borderedMinorPoly K r_emb c_emb) (Function.uncurry M) := by
  classical
  rw [isJacobianSmoothAt_iff, TauCeti.mem_affineZeroLocus]
  refine ⟨(rank_eq_iff_eval_borderedMinorPoly_eq_zero r_emb c_emb M hpiv).mp hrank, ?_⟩
  let J := TauCeti.jacobiMatrixAt (borderedMinorPoly K r_emb c_emb) (Function.uncurry M)
  refine le_antisymm J.rank_le_card_height ?_
  let colEmb : ComplRow r_emb × ComplCol c_emb ↪ Fin a × Fin b :=
    ⟨fun q ↦ (q.1.val, q.2.val), fun _ _ h ↦
      Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))⟩
  have hsub : J.submatrix id colEmb =
      eval (Function.uncurry M) (pivotMinorPoly K r_emb c_emb) • (1 : Matrix _ _ K) := by
    ext p q
    rw [Matrix.submatrix_apply, id_eq, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hJ : J p (colEmb q) =
        eval (Function.uncurry M) (pderiv (q.1.val, q.2.val) (borderedMinorPoly K r_emb c_emb p)) :=
      TauCeti.jacobiMatrixAt_apply (borderedMinorPoly K r_emb c_emb) (Function.uncurry M) p
        (colEmb q)
    rw [hJ, pderiv_borderedMinorPoly_compl]
    split_ifs <;> simp
  have hdet_ne : (J.submatrix id colEmb).det ≠ 0 := by
    rw [hsub, Matrix.det_smul, Matrix.det_one, mul_one]; exact pow_ne_zero _ hpiv
  exact (Matrix.rank_of_det_ne_zero hdet_ne).symm.trans_le (Matrix.rank_submatrix_le J id colEmb)

/-- **Thom–Boardman Rank-Drop Codimension Identity**: For `i ≤ j ≤ n - p` with
`a = n - p - i + 1`, `b = n - p`, and `ρ = n - p - j`, the number of bordered-minor equations
`(a - ρ) * (b - ρ)` equals `(j - i + 1) * j`. -/
theorem thomBoardman_rankDrop_codim {n p i j : ℕ} (hij : i ≤ j) (hj : j ≤ n - p) :
    ((n - p - i + 1) - (n - p - j)) * ((n - p) - (n - p - j)) = (j - i + 1) * j := by
  have h1 : (n - p - i + 1) - (n - p - j) = j - i + 1 := by omega
  have h2 : (n - p) - (n - p - j) = j := by omega
  rw [h1, h2]

end Matrix

end MatrixRankDropStrata

section Witnesses

namespace MvPolynomial

/-- The double-cover family `Φ(X, A) = X^2 - A` in `MvPolynomial (Unit ⊕ Unit) R`. -/
noncomputable def doubleCoverWitness (R : Type*) [CommRing R] :
    Unit → MvPolynomial (Unit ⊕ Unit) R :=
  fun _ ↦ X (Sum.inl ()) ^ 2 - X (Sum.inr ())

theorem doubleCoverWitness_def (R : Type*) [CommRing R] :
    doubleCoverWitness R = fun _ ↦ X (Sum.inl ()) ^ 2 - X (Sum.inr ()) := rfl

/-- Over any field `K`, the double-cover family `Φ(X, A) = X^2 - A` is Jacobian-smooth at every
common zero `(x, a)` because `∂Φ/∂A = -1 ≠ 0`. -/
theorem doubleCoverWitness_isJacobianSmoothAt {K : Type*} [Field K]
    (x a : Unit → K) (hzero : ∀ i, eval (Sum.elim x a) (doubleCoverWitness K i) = 0) :
    IsJacobianSmoothAt (doubleCoverWitness K) (Sum.elim x a) := by
  rw [isJacobianSmoothAt_iff_mulVec_surjective, TauCeti.mem_affineZeroLocus,
    TauCeti.mulVec_surjective_jacobiMatrixAt_iff_exists_eval_pderiv_ne_zero]
  refine ⟨hzero, Sum.inr (), ?_⟩
  have hne : (Sum.inl () : Unit ⊕ Unit) ≠ Sum.inr () := by decide
  simp [doubleCoverWitness_def, pderiv_X_of_ne hne]

/-- **Positive Witness (Characteristic Zero)**: Over any field `K` of characteristic `0`, the
vertical Jacobian of `Φ(X, A) = X^2 - A` has full row rank `1` at every common zero `(x, a)`
with `a () ≠ 0` (witnessed by `h = X ()`). -/
theorem doubleCoverWitness_verticalJacobian_rank_eq {K : Type*} [Field K] [CharZero K]
    (x a : Unit → K) (ha : eval a (X () : MvPolynomial Unit K) ≠ 0)
    (hzero : ∀ i, eval (Sum.elim x a) (doubleCoverWitness K i) = 0) :
    (verticalJacobian (doubleCoverWitness K) x a).rank = 1 := by
  have hx_sq : x () ^ 2 = a () := sub_eq_zero.mp (by simpa [doubleCoverWitness_def] using hzero ())
  have hx_ne : x () ≠ 0 := fun h0 ↦ by
    simp only [eval_X] at ha; rw [h0, zero_pow two_ne_zero] at hx_sq; exact ha hx_sq.symm
  have h1 : (verticalJacobian (doubleCoverWitness K) x a).det = 2 * x () := by
    rw [Matrix.det_unique]
    have hne : (Sum.inr () : Unit ⊕ Unit) ≠ Sum.inl () := by decide
    simp [verticalJacobian_apply, doubleCoverWitness_def, pderiv_X_of_ne hne]
  have hr := Matrix.rank_of_det_ne_zero (h1.symm ▸ mul_ne_zero two_ne_zero hx_ne)
  simpa only [Fintype.card_unique] using hr

/-- **Characteristic-`2` Sharpness Counterexample**: Over `K = AlgebraicClosure (ZMod 2)`,
`Φ(X, A) = X^2 - A` is globally Jacobian-smooth at every common zero, yet for EVERY nonzero
`h : MvPolynomial Unit K` there exist `a, x : Unit → K` with `eval a h ≠ 0`, `Φ(x, a) = 0`, and
`(verticalJacobian Φ x a).rank = 0 ≠ 1`, proving `[CharZero K]` is indispensable. -/
theorem doubleCoverWitness_charTwo_counterexample :
    let K := AlgebraicClosure (ZMod 2)
    (∀ (x a : Unit → K), (∀ i, eval (Sum.elim x a) (doubleCoverWitness K i) = 0) →
      IsJacobianSmoothAt (doubleCoverWitness K) (Sum.elim x a)) ∧
    ∀ h : MvPolynomial Unit K, h ≠ 0 →
      ∃ (a x : Unit → K), eval a h ≠ 0 ∧
        (∀ i, eval (Sum.elim x a) (doubleCoverWitness K i) = 0) ∧
        (verticalJacobian (doubleCoverWitness K) x a).rank = 0 := by
  intro K
  refine ⟨fun x a hzero ↦ doubleCoverWitness_isJacobianSmoothAt x a hzero, fun h hh ↦ ?_⟩
  obtain ⟨a, ha⟩ : ∃ a : Unit → K, eval a h ≠ 0 := by
    by_contra! hall; exact hh (MvPolynomial.funext fun a ↦ by simpa using hall a)
  let p : K[X] := Polynomial.X ^ 2 - Polynomial.C (a ())
  have hp_deg : p.degree ≠ 0 := by
    have hdeg : p.degree = 2 := by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt]
      · simp
      · exact Polynomial.degree_C_le.trans_lt (by simp)
    rw [hdeg]; decide
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hp_deg
  have hr_sq : r ^ 2 = a () := sub_eq_zero.mp (by simpa [p] using hr)
  refine ⟨a, fun _ ↦ r, ha, fun _ ↦ by simp [doubleCoverWitness_def, hr_sq], ?_⟩
  have hchar2 : (2 : K) = 0 := by
    have h2 : ((2 : ℕ) : K) = 0 := by
      rw [← map_natCast (algebraMap (ZMod 2) K)]
      change algebraMap (ZMod 2) K (2 : ZMod 2) = 0
      have : (2 : ZMod 2) = 0 := by decide
      rw [this, map_zero]
    exact_mod_cast h2
  have hmat0 : verticalJacobian (doubleCoverWitness K) (fun _ ↦ r) a = 0 := by
    ext i j
    have hne : (Sum.inr () : Unit ⊕ Unit) ≠ Sum.inl () := by decide
    simp [verticalJacobian_apply, doubleCoverWitness_def, pderiv_X_of_ne hne, hchar2]
  rw [hmat0, Matrix.rank_zero]

end MvPolynomial

end Witnesses
