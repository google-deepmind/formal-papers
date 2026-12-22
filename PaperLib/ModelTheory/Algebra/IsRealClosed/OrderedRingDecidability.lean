/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Algebra.IsRealClosed.Defs
public import PaperLib.ModelTheory.Decidability.EffectiveSyntax
public import Mathlib.Basic.Real.Basic

import PaperLib.FieldTheory.IsRealClosed.Polynomial
import PaperLib.FieldTheory.IsRealClosed.RealClosure
import PaperLib.ModelTheory.Classification.Basic
import PaperLib.ModelTheory.Decidability.EffectiveProof
import PaperLib.ModelTheory.LinearOrder.EffectiveQE
import PaperLib.ModelTheory.Saturation.GeneratedSubstructure
import TauCeti.ModelTheory.Complexity
import Mathlib.Algebra.Algebra.Subalgebra.Order
import Mathlib.Algebra.Order.Field.Subfield
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Computability.Primrec.List
import TauCeti.Algebra.Polynomial.RealClosed.Map
import TauCeti.Algebra.Polynomial.RealClosed.Quadratic
import TauCeti.FieldTheory.RealClosure.AlgebraicClosed
import TauCeti.FieldTheory.RealClosure.Hom
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.RingLanguage

/-!
# Self-Contained Completeness and Tarski Decidability for Ordered-Ring `RCF`

This module establishes completeness, Tarski transfer, and Tarski's decidability theorem for the
first-order theory `FirstOrder.Language.Theory.RCF` of real closed ordered fields in the computable
ordered-ring language `FirstOrder.Language.ring.sum FirstOrder.Language.order` under standard Lean
axioms, together with explicit ordered-ring syntax constructors and decidability of first-order
truth along any computably encoded sentence family.

## Main declarations

- `FirstOrder.OrderedRing.orderedRingVarTerm`, `FirstOrder.OrderedRing.orderedRingZeroTerm`,
  `FirstOrder.OrderedRing.orderedRingOneTerm`, `FirstOrder.OrderedRing.orderedRingNegTerm`,
  `FirstOrder.OrderedRing.orderedRingAddTerm`, `FirstOrder.OrderedRing.orderedRingMulTerm`,
  `FirstOrder.OrderedRing.orderedRingPowTerm`, `FirstOrder.OrderedRing.orderedRingIntTerm`,
  `FirstOrder.OrderedRing.orderedRingLeFormula`: ordered-ring term and atomic-inequality
  constructors with realization lemmas and variable Gödel encoding.
- `FirstOrder.OrderedRing.isComplete_rcfTheory`,
  `FirstOrder.OrderedRing.elementarilyEquivalent_real_of_rcf`: completeness of `Theory.RCF` and
  Tarski transfer to `(ℝ, +, *, -, 0, 1, ≤)` via algebraic quantifier elimination.
- `FirstOrder.OrderedRing.isDecidable_rcfTheory`: Tarski's decidability theorem
  (`Theory.RCF.IsDecidable`).
- `FirstOrder.OrderedRing.computablePred_realize_code_rcf`,
  `FirstOrder.OrderedRing.computablePred_realize_code_real_rcf`,
  `FirstOrder.OrderedRing.computablePred_realize_of_encode`,
  `FirstOrder.OrderedRing.computablePred_realize_real_of_encode`: computability of the Gödel-code
  set of true ordered-ring sentences and decision procedures along computably encoded families.
- `FirstOrder.OrderedRing.existsSqEqTwoOrderSentence`,
  `FirstOrder.OrderedRing.real_realize_existsSqEqTwoOrderSentence`,
  `FirstOrder.OrderedRing.consequenceCodes_rcf_existsSqEqTwoOrderSentence`,
  `FirstOrder.OrderedRing.existsSqAddOneEqZeroOrderSentence`,
  `FirstOrder.OrderedRing.not_real_realize_existsSqAddOneEqZeroOrderSentence`,
  `FirstOrder.OrderedRing.not_consequenceCodes_rcf_existsSqAddOneEqZeroOrderSentence`: positive and
  negative separating sentence witnesses over `ℝ` and `Theory.RCF`.

## References

* Ruiwen Dong, *Termination of linear loops under commutative updates*, arXiv:2302.01003 (2023)
  (source licensed under CC BY 4.0).
-/

public section

universe u v w w₁ w₂

open Polynomial Set
open scoped Polynomial

namespace FirstOrder

namespace OrderedRing

open Language Structure BoundedFormula FirstOrder.Ring

/-! ### 1. Quantifier Elimination, Model Completeness, and Completeness of `Theory.RCF` -/

private noncomputable def rcfMvToPoly {k : ℕ} {E : Type*} [CommRing E] (a : Fin k → E) :
    MvPolynomial (Fin k ⊕ Fin 1) ℤ →+* E[X] :=
  (MvPolynomial.aeval (R := ℤ)
    (Sum.elim (fun i : Fin k ↦ Polynomial.C (a i)) (fun _ : Fin 1 ↦ Polynomial.X))).toRingHom

private lemma eval_rcfMvToPoly {k : ℕ} {E R : Type*} [CommRing E] [CommRing R]
    (ι : E →+* R) (a : Fin k → E) (P : MvPolynomial (Fin k ⊕ Fin 1) ℤ) (y : R) :
    ((rcfMvToPoly a P).map ι).eval y = MvPolynomial.aeval (Sum.elim (ι ∘ a) ![y]) P := by
  rw [Polynomial.eval_map, ← Polynomial.coe_eval₂RingHom]
  have hcomp : (Polynomial.eval₂RingHom ι y).comp (rcfMvToPoly a) =
      (MvPolynomial.aeval (R := ℤ) (Sum.elim (ι ∘ a) ![y])).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro _; simp [rcfMvToPoly]
    · rintro (_ | j)
      · simp [rcfMvToPoly]
      · rw [Subsingleton.elim j 0]; simp [rcfMvToPoly]
  exact RingHom.congr_fun hcomp P

private lemma map_rcfMvToPoly {k : ℕ} {E₁ E₂ : Type*} [CommRing E₁] [CommRing E₂]
    (f : E₁ →+* E₂) (a : Fin k → E₁) (P : MvPolynomial (Fin k ⊕ Fin 1) ℤ) :
    (rcfMvToPoly a P).map f = rcfMvToPoly (f ∘ a) P := by
  rw [← Polynomial.coe_mapRingHom]
  have hcomp : (Polynomial.mapRingHom f).comp (rcfMvToPoly a) = rcfMvToPoly (f ∘ a) := by
    apply MvPolynomial.ringHom_ext
    · intro _; simp [rcfMvToPoly]
    · rintro (_ | _) <;> simp [rcfMvToPoly]
  exact RingHom.congr_fun hcomp P

private lemma rcf_sign_eval_eq_of_roots_cut {E R : Type*}
    [Field E] [LinearOrder E] [IsStrictOrderedRing E] [IsRealClosed E]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    (ι : E →+* R) (hι : StrictMono ι) {p : E[X]} (hp0 : p ≠ 0) {y₀ : E} {y₁ : R}
    (hcut : ∀ r ∈ p.roots, SignType.sign (y₀ - r) = SignType.sign (y₁ - ι r)) :
    SignType.sign (p.eval y₀) = SignType.sign ((p.map ι).eval y₁) := by
  obtain ⟨Q, hQ, hp_eq⟩ := Polynomial.exists_prod_linear_mul_quadratics_of_isRealClosed hp0
  have hQ_pos_E : 0 < Q.prod.eval y₀ := by
    rw [eval_multiset_prod]
    refine Multiset.prod_pos fun v hv ↦ ?_
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hv
    exact (TauCeti.irreducible_quadratic_eval_pos_iff_leadingCoeff_pos (hQ q hq).2.1
      (hQ q hq).2.2 y₀).mpr (by rw [(hQ q hq).1.leadingCoeff]; exact zero_lt_one)
  have hQ_pos_R : 0 < (Q.prod.map ι).eval y₁ := by
    rw [Polynomial.map_multiset_prod, eval_multiset_prod]
    refine Multiset.prod_pos fun v hv ↦ ?_
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hv
    rcases Multiset.mem_map.mp hq with ⟨q₀, hq₀, rfl⟩
    have hqm : (q₀.map ι).Monic := (hQ q₀ hq₀).1.map ι
    have hqd : (q₀.map ι).natDegree = 2 := by
      rw [(hQ q₀ hq₀).1.natDegree_map, (hQ q₀ hq₀).2.2]
    have hqi : Irreducible (q₀.map ι) := Polynomial.irreducible_iff_of_isRealClosed.mpr
      (.inr ⟨hqd, fun z ↦ (hQ q₀ hq₀).2.1.not_isRoot_map_of_natDegree_ne_one
        (by rw [(hQ q₀ hq₀).2.2]; decide) ι z⟩)
    exact (TauCeti.irreducible_quadratic_eval_pos_iff_leadingCoeff_pos hqi hqd y₁).mpr
      (by rw [hqm.leadingCoeff]; exact zero_lt_one)
  have hlin_sign :
      SignType.sign ((p.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod.eval y₀) =
      SignType.sign (((p.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod.map ι).eval y₁) := by
    rw [Polynomial.map_multiset_prod, eval_multiset_prod, eval_multiset_prod]
    change signHom _ = signHom _
    rw [map_multiset_prod, map_multiset_prod]
    congr 1
    simp only [Multiset.map_map, Function.comp_apply, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Multiset.map_congr rfl hcut
  conv_lhs => rw [hp_eq]
  conv_rhs => rw [hp_eq]
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
    sign_mul, sign_pos hQ_pos_E, sign_pos hQ_pos_R, mul_one, hι.sign_comp, hlin_sign]

private lemma rcf_exists_same_cut_finset {E R : Type*}
    [Field E] [LinearOrder E] [IsStrictOrderedRing E]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (ι : E →+* R) (hι : StrictMono ι) (Z : Finset E) {y₁ : R} (hy₁ : ∀ r ∈ Z, y₁ ≠ ι r) :
    ∃ y₀ : E, ∀ r ∈ Z, SignType.sign (y₀ - r) = SignType.sign (y₁ - ι r) := by
  classical
  have hsign_of_lt {a b : E} {c d : R} :
      ((a < b ∧ c < d) ∨ (b < a ∧ d < c)) → SignType.sign (a - b) = SignType.sign (c - d) := by
    rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · rw [sign_neg (sub_neg.mpr h₁), sign_neg (sub_neg.mpr h₂)]
    · rw [sign_pos (sub_pos.mpr h₁), sign_pos (sub_pos.mpr h₂)]
  let Zlt : Finset E := Z.filter fun r ↦ ι r < y₁
  let Zgt : Finset E := Z.filter fun r ↦ y₁ < ι r
  have hsplit : ∀ r ∈ Z, r ∈ Zlt ∨ r ∈ Zgt := fun r hr ↦ by
    rcases (hy₁ r hr).symm.lt_or_gt with hlt | hgt
    · exact .inl (Finset.mem_filter.mpr ⟨hr, hlt⟩)
    · exact .inr (Finset.mem_filter.mpr ⟨hr, hgt⟩)
  rcases Zlt.eq_empty_or_nonempty with hlt_e | hlt_ne
  · rcases Zgt.eq_empty_or_nonempty with hgt_e | hgt_ne
    · refine ⟨0, fun r hr ↦ ?_⟩
      rcases hsplit r hr with h | h <;> simp [hlt_e, hgt_e] at h
    · refine ⟨Zgt.min' hgt_ne - 1, fun r hr ↦ hsign_of_lt (.inl ⟨?_, ?_⟩)⟩
      · linarith [Zgt.min'_le r ((hsplit r hr).resolve_left (by simp [hlt_e]))]
      · exact (Finset.mem_filter.mp ((hsplit r hr).resolve_left (by simp [hlt_e]))).2
  · rcases Zgt.eq_empty_or_nonempty with hgt_e | hgt_ne
    · refine ⟨Zlt.max' hlt_ne + 1, fun r hr ↦ hsign_of_lt (.inr ⟨?_, ?_⟩)⟩
      · linarith [Zlt.le_max' r ((hsplit r hr).resolve_right (by simp [hgt_e]))]
      · exact (Finset.mem_filter.mp ((hsplit r hr).resolve_right (by simp [hgt_e]))).2
    · let r₁ : E := Zlt.max' hlt_ne
      let r₂ : E := Zgt.min' hgt_ne
      have hr₁_lt_y₁ : ι r₁ < y₁ := (Finset.mem_filter.mp (Zlt.max'_mem hlt_ne)).2
      have hy₁_lt_r₂ : y₁ < ι r₂ := (Finset.mem_filter.mp (Zgt.min'_mem hgt_ne)).2
      have hr₁₂ : r₁ < r₂ := hι.lt_iff_lt.mp (hr₁_lt_y₁.trans hy₁_lt_r₂)
      refine ⟨(r₁ + r₂) / 2, fun r hr ↦ ?_⟩
      rcases hsplit r hr with h | h
      · exact hsign_of_lt (.inr ⟨by linarith [Zlt.le_max' r h], (Finset.mem_filter.mp h).2⟩)
      · exact hsign_of_lt (.inl ⟨by linarith [Zgt.min'_le r h], (Finset.mem_filter.mp h).2⟩)

private lemma rcf_exists_pos_denom_of_mem_subfield_closure {k : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] (a : Fin k → R) {x : R}
    (hx : x ∈ Subfield.closure (range a)) :
    ∃ P Q : MvPolynomial (Fin k) ℤ,
      0 < MvPolynomial.aeval a Q ∧ MvPolynomial.aeval a P / MvPolynomial.aeval a Q = x := by
  have hsub : ∀ y : R, y ∈ Subring.closure (range a) ↔
      ∃ P : MvPolynomial (Fin k) ℤ, MvPolynomial.aeval a P = y := fun y ↦ by
    have h := SetLike.ext_iff.mp (MvPolynomial.aeval_range (R := ℤ) a) y
    rw [Algebra.adjoin_int] at h
    exact h.symm
  obtain ⟨u, hu, v, hv, rfl⟩ := Subfield.mem_closure_iff.mp hx
  obtain ⟨P, rfl⟩ := (hsub u).mp hu
  obtain ⟨Q, rfl⟩ := (hsub v).mp hv
  by_cases hQ0 : MvPolynomial.aeval a Q = 0
  · exact ⟨0, 1, by simp, by simp [hQ0]⟩
  · refine ⟨P * Q, Q * Q, ?_, ?_⟩
    · simpa only [map_mul] using mul_self_pos.mpr hQ0
    · simp only [map_mul]; exact mul_div_mul_right _ _ hQ0

private lemma rcf_aeval_mem_subfield_closure {k : ℕ} {R : Type*} [Field R]
    (a : Fin k → R) (P : MvPolynomial (Fin k) ℤ) :
    MvPolynomial.aeval a P ∈ Subfield.closure (range a) := by
  induction P using MvPolynomial.induction_on with
  | C _ => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X]
    exact mul_mem hp (Subfield.subset_closure (mem_range_self i))

private noncomputable def rcfSubfieldClosureMap {k : ℕ} {R₁ : Type w₁} {R₂ : Type w₂}
    [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁] [Field R₂]
    (a₁ : Fin k → R₁) (a₂ : Fin k → R₂) (x : Subfield.closure (range a₁)) :
    Subfield.closure (range a₂) :=
  let h := rcf_exists_pos_denom_of_mem_subfield_closure a₁ x.property
  ⟨MvPolynomial.aeval a₂ h.choose / MvPolynomial.aeval a₂ h.choose_spec.choose,
    div_mem (rcf_aeval_mem_subfield_closure a₂ _) (rcf_aeval_mem_subfield_closure a₂ _)⟩

private lemma rcfSubfieldClosureMap_spec {k : ℕ} {R₁ : Type w₁} {R₂ : Type w₂}
    [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁]
    [Field R₂] [LinearOrder R₂]
    {a₁ : Fin k → R₁} {a₂ : Fin k → R₂}
    (hsign : ∀ P : MvPolynomial (Fin k) ℤ,
      SignType.sign (MvPolynomial.aeval a₁ P) = SignType.sign (MvPolynomial.aeval a₂ P))
    (x : Subfield.closure (range a₁)) {P Q : MvPolynomial (Fin k) ℤ}
    (hQ : 0 < MvPolynomial.aeval a₁ Q)
    (hx : MvPolynomial.aeval a₁ P / MvPolynomial.aeval a₁ Q = x.val) :
    (rcfSubfieldClosureMap a₁ a₂ x : R₂) = MvPolynomial.aeval a₂ P / MvPolynomial.aeval a₂ Q := by
  have hpos {S : MvPolynomial (Fin k) ℤ} (hS : 0 < MvPolynomial.aeval a₁ S) :
      0 < MvPolynomial.aeval a₂ S :=
    sign_eq_one_iff.mp ((hsign S).symm.trans (sign_eq_one_iff.mpr hS))
  let h := rcf_exists_pos_denom_of_mem_subfield_closure a₁ x.property
  have hQ₀ : 0 < MvPolynomial.aeval a₁ h.choose_spec.choose := h.choose_spec.choose_spec.1
  have heq₁ := (div_eq_div_iff hQ₀.ne' hQ.ne').mp (h.choose_spec.choose_spec.2.trans hx.symm)
  change MvPolynomial.aeval a₂ h.choose / MvPolynomial.aeval a₂ h.choose_spec.choose = _
  rw [div_eq_div_iff (hpos hQ₀).ne' (hpos hQ).ne']
  have hsub0 : MvPolynomial.aeval a₁ (h.choose * Q - P * h.choose_spec.choose) = 0 := by
    simpa [sub_eq_zero] using heq₁
  have hsub2 : MvPolynomial.aeval a₂ (h.choose * Q - P * h.choose_spec.choose) = 0 :=
    sign_eq_zero_iff.mp ((hsign _).symm.trans (sign_eq_zero_iff.mpr hsub0))
  simpa [sub_eq_zero] using hsub2

private noncomputable def rcfSubfieldClosureOrderIso {k : ℕ} {R₁ : Type w₁} {R₂ : Type w₂}
    [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁]
    [Field R₂] [LinearOrder R₂] [IsStrictOrderedRing R₂]
    (a₁ : Fin k → R₁) (a₂ : Fin k → R₂)
    (hsign : ∀ P : MvPolynomial (Fin k) ℤ,
      SignType.sign (MvPolynomial.aeval a₁ P) = SignType.sign (MvPolynomial.aeval a₂ P)) :
    {e : Subfield.closure (range a₁) ≃+*o Subfield.closure (range a₂) //
      ∀ i : Fin k, (e ⟨a₁ i, Subfield.subset_closure (mem_range_self i)⟩ : R₂) = a₂ i} := by
  have hpos_iff (Q : MvPolynomial (Fin k) ℤ) :
      0 < MvPolynomial.aeval a₁ Q ↔ 0 < MvPolynomial.aeval a₂ Q := by
    rw [← sign_eq_one_iff, hsign Q, sign_eq_one_iff]
  have hle_iff (P Q : MvPolynomial (Fin k) ℤ) :
      MvPolynomial.aeval a₁ P ≤ MvPolynomial.aeval a₁ Q ↔
        MvPolynomial.aeval a₂ P ≤ MvPolynomial.aeval a₂ Q := by
    rw [← sub_nonneg, ← sign_nonneg_iff, ← map_sub, hsign (Q - P), map_sub,
      sign_nonneg_iff, sub_nonneg]
  have hsymm : ∀ P, SignType.sign (MvPolynomial.aeval a₂ P) =
      SignType.sign (MvPolynomial.aeval a₁ P) := fun P ↦ (hsign P).symm
  refine ⟨{
    toFun := rcfSubfieldClosureMap a₁ a₂
    invFun := rcfSubfieldClosureMap a₂ a₁
    left_inv := fun x ↦ by
      obtain ⟨P, Q, hQ, hPQ⟩ := rcf_exists_pos_denom_of_mem_subfield_closure a₁ x.property
      exact Subtype.ext ((rcfSubfieldClosureMap_spec hsymm _ ((hpos_iff Q).mp hQ)
        (rcfSubfieldClosureMap_spec hsign x hQ hPQ).symm).trans hPQ)
    right_inv := fun y ↦ by
      obtain ⟨P, Q, hQ, hPQ⟩ := rcf_exists_pos_denom_of_mem_subfield_closure a₂ y.property
      exact Subtype.ext ((rcfSubfieldClosureMap_spec hsign _ ((hpos_iff Q).mpr hQ)
        (rcfSubfieldClosureMap_spec hsymm y hQ hPQ).symm).trans hPQ)
    map_mul' := fun x y ↦ by
      obtain ⟨Px, Qx, hQx, hPx⟩ := rcf_exists_pos_denom_of_mem_subfield_closure a₁ x.property
      obtain ⟨Py, Qy, hQy, hPy⟩ := rcf_exists_pos_denom_of_mem_subfield_closure a₁ y.property
      have hQxy : 0 < MvPolynomial.aeval a₁ (Qx * Qy) := by
        simpa only [map_mul] using mul_pos hQx hQy
      have hxy : MvPolynomial.aeval a₁ (Px * Py) / MvPolynomial.aeval a₁ (Qx * Qy) =
          (x * y).val := by
        change _ = x.val * y.val; rw [map_mul, map_mul, ← div_mul_div_comm, hPx, hPy]
      apply Subtype.ext
      change (rcfSubfieldClosureMap a₁ a₂ (x * y) : R₂) = _ * _
      rw [rcfSubfieldClosureMap_spec hsign (x * y) hQxy hxy,
        rcfSubfieldClosureMap_spec hsign x hQx hPx,
        rcfSubfieldClosureMap_spec hsign y hQy hPy, map_mul, map_mul, div_mul_div_comm]
    map_add' := fun x y ↦ by
      obtain ⟨Px, Qx, hQx, hPx⟩ := rcf_exists_pos_denom_of_mem_subfield_closure a₁ x.property
      obtain ⟨Py, Qy, hQy, hPy⟩ := rcf_exists_pos_denom_of_mem_subfield_closure a₁ y.property
      have hQxy : 0 < MvPolynomial.aeval a₁ (Qx * Qy) := by
        simpa only [map_mul] using mul_pos hQx hQy
      have hxy : MvPolynomial.aeval a₁ (Px * Qy + Qx * Py) /
          MvPolynomial.aeval a₁ (Qx * Qy) = (x + y).val := by
        change _ = x.val + y.val; rw [← hPx, ← hPy, div_add_div _ _ hQx.ne' hQy.ne']; simp
      apply Subtype.ext
      change (rcfSubfieldClosureMap a₁ a₂ (x + y) : R₂) = _ + _
      rw [rcfSubfieldClosureMap_spec hsign (x + y) hQxy hxy,
        rcfSubfieldClosureMap_spec hsign x hQx hPx,
        rcfSubfieldClosureMap_spec hsign y hQy hPy,
        div_add_div _ _ ((hpos_iff Qx).mp hQx).ne' ((hpos_iff Qy).mp hQy).ne']; simp
    map_le_map_iff' := fun {x y} ↦ by
      obtain ⟨Px, Qx, hQx, hPx⟩ := rcf_exists_pos_denom_of_mem_subfield_closure a₁ x.property
      obtain ⟨Py, Qy, hQy, hPy⟩ := rcf_exists_pos_denom_of_mem_subfield_closure a₁ y.property
      change (rcfSubfieldClosureMap a₁ a₂ x : R₂) ≤ (rcfSubfieldClosureMap a₁ a₂ y : R₂) ↔
        x.val ≤ y.val
      rw [rcfSubfieldClosureMap_spec hsign x hQx hPx, rcfSubfieldClosureMap_spec hsign y hQy hPy,
        ← hPx, ← hPy, div_le_div_iff₀ ((hpos_iff Qx).mp hQx) ((hpos_iff Qy).mp hQy),
        div_le_div_iff₀ hQx hQy]
      simpa only [map_mul] using (hle_iff (Px * Qy) (Py * Qx)).symm },
    fun i ↦ by
      have h1 : 0 < MvPolynomial.aeval (R := ℤ) a₁ (1 : MvPolynomial (Fin k) ℤ) := by simp
      have hi : MvPolynomial.aeval (R := ℤ) a₁ (MvPolynomial.X i) /
          MvPolynomial.aeval (R := ℤ) a₁ 1 = a₁ i := by simp
      simpa using rcfSubfieldClosureMap_spec hsign
        ⟨a₁ i, Subfield.subset_closure (mem_range_self i)⟩ h1 hi⟩

private lemma rcf_exists_realize_of_qf_equiv {k : ℕ} {R₁ R₂ : Type u}
    [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁] [IsRealClosed R₁]
    [CompatibleRing R₁] [Language.order.Structure R₁]
    [(Language.ring.sum Language.order).OrderedStructure R₁]
    [Field R₂] [LinearOrder R₂] [IsStrictOrderedRing R₂] [IsRealClosed R₂]
    [CompatibleRing R₂] [Language.order.Structure R₂]
    [(Language.ring.sum Language.order).OrderedStructure R₂]
    {a₁ : Fin k → R₁} {a₂ : Fin k → R₂}
    (hqf : (Language.ring.sum Language.order).QFEquivalentOnTuples a₁ a₂)
    {ψ : (Language.ring.sum Language.order).BoundedFormula (Fin k) 1} (hψ : ψ.IsQF)
    {y₁ : R₁} (hy₁ : ψ.Realize a₁ ![y₁]) :
    ∃ y₂ : R₂, ψ.Realize a₂ ![y₂] := by
  classical
  have hsign_base : ∀ P : MvPolynomial (Fin k) ℤ,
      SignType.sign (MvPolynomial.aeval a₁ P) = SignType.sign (MvPolynomial.aeval a₂ P) := by
    intro P
    obtain ⟨t, ht⟩ := Term.toMvPolynomial_surjective (L := Language.order) P
    let s := SignType.sign (MvPolynomial.aeval a₁ P)
    have h₁ : ((t.relabel (Sum.inl : Fin k → Fin k ⊕ Fin 0)).signFormula s).Realize a₁ default := by
      rw [Term.realize_signFormula, Term.realize_relabel, Sum.elim_comp_inl,
        Term.realize_eq_aeval_toMvPolynomial, ht]
    have h₂ := (qfEquivalentOnTuples_iff.mp hqf _ (Term.isQF_signFormula _ s)).mp h₁
    rw [Formula.Realize, Term.realize_signFormula, Term.realize_relabel, Sum.elim_comp_inl,
      Term.realize_eq_aeval_toMvPolynomial, ht] at h₂
    exact h₂.symm
  obtain ⟨eF, heF_a⟩ := rcfSubfieldClosureOrderIso a₁ a₂ hsign_base
  let F₁ := Subfield.closure (range a₁)
  let F₂ := Subfield.closure (range a₂)
  let E₁ := algebraicClosure F₁ R₁
  let E₂ := algebraicClosure F₂ R₂
  have _ : IsStrictOrderedRing E₁ := E₁.toSubalgebra.toIsStrictOrderedRing
  have _ : IsStrictOrderedRing E₂ := E₂.toSubalgebra.toIsStrictOrderedRing
  have _ : IsRealClosure F₁ E₁ :=
    algebraicClosure.isRealClosure fun x hx ↦ IsSquare.of_nonneg (R := R₁) hx
  have _ : IsRealClosure F₂ E₂ :=
    algebraicClosure.isRealClosure fun x hx ↦ IsSquare.of_nonneg (R := R₂) hx
  let f₁₂_base : F₁ →+* E₂ := (algebraMap F₂ E₂).comp eF.toRingEquiv.toRingHom
  let f₂₁_base : F₂ →+* E₁ := (algebraMap F₁ E₁).comp eF.symm.toRingEquiv.toRingHom
  have hf₁₂_sq : ∀ x : F₁, 0 ≤ x → IsSquare (f₁₂_base x) := fun _ hx ↦
    IsRealClosure.isSquare_algebraMap_of_nonneg (by simpa using (map_le_map_iff eF).mpr hx)
  have hf₂₁_sq : ∀ x : F₂, 0 ≤ x → IsSquare (f₂₁_base x) := fun _ hx ↦
    IsRealClosure.isSquare_algebraMap_of_nonneg (by simpa using (map_le_map_iff eF.symm).mpr hx)
  let g₁₂ : E₁ →+* E₂ := IsRealClosure.liftRingHom (R := E₁) f₁₂_base hf₁₂_sq
  let g₂₁ : E₂ →+* E₁ := IsRealClosure.liftRingHom (R := E₂) f₂₁_base hf₂₁_sq
  have hg_id₁ : g₂₁.comp g₁₂ = RingHom.id E₁ :=
    IsRealClosed.ringHom_ext_of_isAlgebraic_of_linearOrder (K := F₁)
      (by ext x; simp [g₁₂, g₂₁, f₁₂_base, f₂₁_base])
  have hg_id₂ : g₁₂.comp g₂₁ = RingHom.id E₂ :=
    IsRealClosed.ringHom_ext_of_isAlgebraic_of_linearOrder (K := F₂)
      (by ext x; simp [g₁₂, g₂₁, f₁₂_base, f₂₁_base])
  let eE : E₁ ≃+*o E₂ := (RingEquiv.ofRingHom g₁₂ g₂₁ hg_id₂ hg_id₁).toOrderRingIsoOfIsRealClosed
  let aE₁ : Fin k → E₁ := fun i ↦
    algebraMap F₁ E₁ ⟨a₁ i, Subfield.subset_closure (mem_range_self i)⟩
  let aE₂ : Fin k → E₂ := fun i ↦
    algebraMap F₂ E₂ ⟨a₂ i, Subfield.subset_closure (mem_range_self i)⟩
  have heE_a : g₁₂ ∘ aE₁ = aE₂ := funext fun i ↦ by
    dsimp only [Function.comp_apply, aE₁, aE₂, g₁₂]
    rw [IsRealClosure.liftRingHom_algebraMap]
    exact congrArg (algebraMap F₂ E₂) (Subtype.ext (heF_a i))
  let ι₁ : E₁ →+* R₁ := algebraMap E₁ R₁
  let ι₂ : E₂ →+* R₂ := algebraMap E₂ R₂
  have hι₁_mono : StrictMono ι₁ := fun _ _ h ↦ h
  have hι₂_mono : StrictMono ι₂ := fun _ _ h ↦ h
  have hg₁₂_mono : StrictMono g₁₂ := eE.toOrderIso.strictMono
  obtain ⟨m, p, Φ, hsign_ψ⟩ := hψ.exists_realize_iff_sign.{u}
  have hy₁_Φ : Φ (fun j ↦ SignType.sign (MvPolynomial.aeval (Sum.elim a₁ ![y₁]) (p j))) :=
    (hsign_ψ R₁ a₁ ![y₁]).mp hy₁
  let q : Fin m → E₁[X] := fun j ↦ rcfMvToPoly aE₁ (p j)
  have hq_eval₁ (j : Fin m) :
      ((q j).map ι₁).eval y₁ = MvPolynomial.aeval (Sum.elim a₁ ![y₁]) (p j) :=
    eval_rcfMvToPoly ι₁ aE₁ (p j) y₁
  have hex_y₀ : ∃ y₀ : E₁, ∀ j : Fin m,
      SignType.sign ((q j).eval y₀) = SignType.sign (((q j).map ι₁).eval y₁) := by
    by_cases hroot : ∃ j : Fin m, q j ≠ 0 ∧ ((q j).map ι₁).eval y₁ = 0
    · obtain ⟨j₀, hqj₀, hy₁_root⟩ := hroot
      have halg_E₁ : IsAlgebraic E₁ y₁ :=
        ⟨q j₀, hqj₀, by rwa [Polynomial.eval_map_algebraMap] at hy₁_root⟩
      have hy₁_mem_ac : y₁ ∈ algebraicClosure E₁ R₁ := mem_algebraicClosure_iff.mpr halg_E₁
      rw [IsRealClosed.algebraicClosure_eq_bot (F := E₁) (E := R₁),
        IntermediateField.mem_bot] at hy₁_mem_ac
      obtain ⟨y₀, rfl⟩ := hy₁_mem_ac
      refine ⟨y₀, fun j ↦ ?_⟩
      change SignType.sign ((q j).eval y₀) = SignType.sign (((q j).map ι₁).eval (ι₁ y₀))
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hι₁_mono.sign_comp]
    · push Not at hroot
      let Z : Finset E₁ := Finset.univ.biUnion fun j : Fin m ↦
        if q j = 0 then ∅ else (q j).roots.toFinset
      have hy₁_not_Z : ∀ r ∈ Z, y₁ ≠ ι₁ r := by
        intro r hr heq
        rcases Finset.mem_biUnion.mp hr with ⟨j, _, hrj⟩
        by_cases hqj : q j = 0
        · simp [hqj] at hrj
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hqj] at hrj
          have hr_eval : (q j).eval r = 0 :=
            (Polynomial.mem_roots hqj).mp (Multiset.mem_toFinset.mp hrj)
          refine hroot j hqj ?_
          rw [heq, Polynomial.eval_map, Polynomial.eval₂_at_apply, hr_eval, map_zero]
      obtain ⟨y₀, hy₀_cut⟩ := rcf_exists_same_cut_finset ι₁ hι₁_mono Z hy₁_not_Z
      refine ⟨y₀, fun j ↦ ?_⟩
      by_cases hqj : q j = 0
      · simp [hqj]
      · refine rcf_sign_eval_eq_of_roots_cut ι₁ hι₁_mono hqj fun r hr ↦ hy₀_cut r ?_
        exact Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_univ j,
            by rw [ite_eq_right_iff.mpr fun h ↦ absurd h hqj, Multiset.mem_toFinset]; exact hr⟩
  obtain ⟨y₀, hy₀_sign⟩ := hex_y₀
  refine ⟨ι₂ (g₁₂ y₀), (hsign_ψ R₂ a₂ ![ι₂ (g₁₂ y₀)]).mpr ?_⟩
  have hvec : (fun j ↦ SignType.sign (MvPolynomial.aeval (Sum.elim a₂ ![ι₂ (g₁₂ y₀)]) (p j))) =
      (fun j ↦ SignType.sign (MvPolynomial.aeval (Sum.elim a₁ ![y₁]) (p j))) := by
    ext j
    have hev₂ : MvPolynomial.aeval (Sum.elim a₂ ![ι₂ (g₁₂ y₀)]) (p j) =
        ι₂ (g₁₂ ((q j).eval y₀)) := by
      have h1 : MvPolynomial.aeval (Sum.elim (ι₂ ∘ aE₂) ![ι₂ (g₁₂ y₀)]) (p j) =
          (((rcfMvToPoly aE₂ (p j)).map ι₂).eval (ι₂ (g₁₂ y₀))) :=
        (eval_rcfMvToPoly ι₂ aE₂ (p j) (ι₂ (g₁₂ y₀))).symm
      change MvPolynomial.aeval (Sum.elim (ι₂ ∘ aE₂) ![ι₂ (g₁₂ y₀)]) (p j) = _
      rw [h1, ← heE_a, ← map_rcfMvToPoly g₁₂ aE₁ (p j), Polynomial.map_map,
        Polynomial.eval_map, ← RingHom.comp_apply, Polynomial.eval₂_at_apply]; rfl
    rw [hev₂, hι₂_mono.sign_comp, hg₁₂_mono.sign_comp, hy₀_sign j, hq_eval₁ j]
  rwa [hvec]

private lemma rcf_with_model_pair (M₁ M₂ : Theory.RCF.ModelType.{0, 0, 0}) {Q : Prop}
    (H : ∀ (R₁ R₂ : Type) [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁] [IsRealClosed R₁]
      [CompatibleRing R₁] [Language.order.Structure R₁]
      [(Language.ring.sum Language.order).OrderedStructure R₁]
      [Field R₂] [LinearOrder R₂] [IsStrictOrderedRing R₂] [IsRealClosed R₂]
      [CompatibleRing R₂] [Language.order.Structure R₂]
      [(Language.ring.sum Language.order).OrderedStructure R₂],
      (M₁ ≃[Language.ring.sum Language.order] R₁) →
      (M₂ ≃[Language.ring.sum Language.order] R₂) → Q) : Q := by
  let _ : Language.ring.Structure M₁ := ringStructureOfOrderedRingStructure M₁
  let _ : Language.order.Structure M₁ := orderStructureOfOrderedRingStructure M₁
  let _ : Field M₁ := fieldOfModelOrderedField M₁
  let _ : LinearOrder M₁ := linearOrderOfModelOrderedField M₁
  let _ : CompatibleRing M₁ := compatibleRingOfModelOrderedField M₁
  have _ : IsStrictOrderedRing M₁ := isStrictOrderedRing_of_model_orderedField M₁
  have _ : IsRealClosed M₁ := isRealClosed_of_model_RCF M₁
  let _ : Language.ring.Structure M₂ := ringStructureOfOrderedRingStructure M₂
  let _ : Language.order.Structure M₂ := orderStructureOfOrderedRingStructure M₂
  let _ : Field M₂ := fieldOfModelOrderedField M₂
  let _ : LinearOrder M₂ := linearOrderOfModelOrderedField M₂
  let _ : CompatibleRing M₂ := compatibleRingOfModelOrderedField M₂
  have _ : IsStrictOrderedRing M₂ := isStrictOrderedRing_of_model_orderedField M₂
  have _ : IsRealClosed M₂ := isRealClosed_of_model_RCF M₂
  have hsum₁ := sum_eq_reduct_structures M₁ (inst := M₁.struc)
  have hsum₂ := sum_eq_reduct_structures M₂ (inst := M₂.struc)
  have hord₁ : @Language.OrderedStructure (Language.ring.sum Language.order) M₁ _ _
      (@Language.sumStructure Language.ring Language.order M₁ _ _) :=
    hsum₁ ▸ orderedStructure_of_model_orderedField M₁
  have hord₂ : @Language.OrderedStructure (Language.ring.sum Language.order) M₂ _ _
      (@Language.sumStructure Language.ring Language.order M₂ _ _) :=
    hsum₂ ▸ orderedStructure_of_model_orderedField M₂
  let e₁ : @Language.Equiv (Language.ring.sum Language.order) M₁ M₁ M₁.struc
      (@Language.sumStructure Language.ring Language.order M₁ _ _) :=
    hsum₁ ▸ Language.Equiv.refl _ _
  let e₂ : @Language.Equiv (Language.ring.sum Language.order) M₂ M₂ M₂.struc
      (@Language.sumStructure Language.ring Language.order M₂ _ _) :=
    hsum₂ ▸ Language.Equiv.refl _ _
  exact @H M₁ M₂ _ _ _ _ _ _ hord₁ _ _ _ _ _ _ hord₂ e₁ e₂

private lemma rcf_onTheory_models_iff_typesWith_eq {L : Language.{u, v}} {T : L.Theory}
    {α : Type w} (σ δ : L[[α]].Sentence) :
    ((L.lhomWithConstants α).onTheory T ⊨ᵇ σ.iff δ) ↔ T.typesWith σ = T.typesWith δ := by
  have hiff : ((L.lhomWithConstants α).onTheory T ⊨ᵇ σ.iff δ) ↔
      ((L.lhomWithConstants α).onTheory T ⊨ᵇ σ.imp δ) ∧
      ((L.lhomWithConstants α).onTheory T ⊨ᵇ δ.imp σ) := by
    simp only [Theory.models_sentence_iff, Sentence.realize_iff, Sentence.realize_imp,
      iff_iff_implies_and_implies, forall_and]
  rw [hiff, ← Theory.CompleteType.setOfPred_mem_eq_univ_iff,
    ← Theory.CompleteType.setOfPred_mem_eq_univ_iff]
  simp only [mem_ofPred_eq, Theory.CompleteType.mem_imp_iff, Set.ext_iff, mem_univ, iff_true,
    Theory.CompleteType.mem_typesWith_iff]
  exact ⟨fun ⟨h₁, h₂⟩ p ↦ ⟨h₁ p, h₂ p⟩, fun h ↦ ⟨fun p ↦ (h p).mp, fun p ↦ (h p).mpr⟩⟩

private lemma rcf_exists_mem_iff_of_completeType_sep {L : Language.{u, v}} {T : L.Theory}
    {α : Type w} {Δ : Set L[[α]].Sentence}
    (htop : (⊤ : L[[α]].Sentence) ∈ Δ) (hbot : (⊥ : L[[α]].Sentence) ∈ Δ)
    (hinf : ∀ a ∈ Δ, ∀ b ∈ Δ, a ⊓ b ∈ Δ) (hsup : ∀ a ∈ Δ, ∀ b ∈ Δ, a ⊔ b ∈ Δ)
    (σ : L[[α]].Sentence) :
    (∃ δ ∈ Δ, (L.lhomWithConstants α).onTheory T ⊨ᵇ σ.iff δ) ↔
      ∀ p q : T.CompleteType α, (∀ δ ∈ Δ, δ ∈ p → δ ∈ q) → σ ∈ p → σ ∈ q := by
  refine ⟨fun ⟨δ, hδΔ, hmod⟩ p q hpq hσp ↦ ?_, fun hsep ↦ ?_⟩
  · have heq := (rcf_onTheory_models_iff_typesWith_eq σ δ).mp hmod
    exact Set.ext_iff.mp heq q |>.mpr (hpq δ hδΔ (Set.ext_iff.mp heq p |>.mp hσp))
  · classical
    have hlistInf_mem (l : List L[[α]].Sentence) (hl : ∀ ξ ∈ l, ξ ∈ Δ) : listInf l ∈ Δ := by
      induction l with
      | nil => exact htop
      | cons a _ ih => exact hinf a (hl a List.mem_cons_self) _ (ih fun x hx ↦ hl x (.tail _ hx))
    have hlistSup_mem (l : List L[[α]].Sentence) (hl : ∀ ξ ∈ l, ξ ∈ Δ) : listSup l ∈ Δ := by
      induction l with
      | nil => exact hbot
      | cons a _ ih => exact hsup a (hl a List.mem_cons_self) _ (ih fun x hx ↦ hl x (.tail _ hx))
    have htypesWith_listInf (l : List L[[α]].Sentence) :
        T.typesWith (listInf l) = ⋂ ξ ∈ l, T.typesWith ξ := by
      induction l with
      | nil => simp [Theory.CompleteType.typesWith_top]
      | cons _ _ ih => simp [Theory.CompleteType.typesWith_inf, ih]
    have htypesWith_listSup (l : List L[[α]].Sentence) :
        T.typesWith (listSup l) = ⋃ ξ ∈ l, T.typesWith ξ := by
      rw [listSup_def]; exact Theory.CompleteType.typesWith_foldr_sup l
    let U : Set (T.CompleteType α) := T.typesWith σ
    let V : Set (T.CompleteType α) := T.typesWith (∼σ)
    have hV_cpt : IsCompact V := (_root_.CompleteType.isClosed_typesWith (∼σ)).isCompact
    have hU_cpt : IsCompact U := (_root_.CompleteType.isClosed_typesWith σ).isCompact
    have hp_eta : ∀ p ∈ U, ∃ η ∈ Δ, p ∈ T.typesWith η ∧ T.typesWith η ⊆ U := by
      intro p hp
      have hq_ex : ∀ q : V, ∃ δ ∈ Δ, δ ∈ p ∧ δ ∉ q.val := fun q ↦ by
        by_contra! hall; exact (q.val.not_mem_iff σ).mp q.property (hsep p q.val hall hp)
      choose δq hδq_Δ hδq_p hδq_notq using hq_ex
      have hcovV : V ⊆ ⋃ q : V, T.typesWith (∼(δq q)) := fun q hq ↦
        mem_iUnion.mpr ⟨⟨q, hq⟩, (q.not_mem_iff (δq ⟨q, hq⟩)).mpr (hδq_notq ⟨q, hq⟩)⟩
      obtain ⟨sV, hsV⟩ := hV_cpt.elim_finite_subcover (fun q : V ↦ T.typesWith (∼(δq q)))
        (fun q ↦ _root_.CompleteType.isOpen_typesWith (∼(δq q))) hcovV
      refine ⟨listInf (sV.toList.map δq), hlistInf_mem _ ?_, ?_, ?_⟩
      · intro ξ hξ; rcases List.mem_map.mp hξ with ⟨q, _, rfl⟩; exact hδq_Δ q
      · rw [htypesWith_listInf]; refine mem_iInter₂.mpr fun ξ hξ ↦ ?_
        rcases List.mem_map.mp hξ with ⟨q, _, rfl⟩; exact hδq_p q
      · intro r hr; by_contra hrU
        rcases mem_iUnion₂.mp (hsV ((r.not_mem_iff σ).mpr hrU)) with ⟨q, hqsV, hr_not⟩
        rw [htypesWith_listInf] at hr
        exact (r.not_mem_iff (δq q)).mp hr_not
          (mem_iInter₂.mp hr (δq q) (List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hqsV, rfl⟩))
    choose ηp hηp_Δ hηp_mem hηp_sub using fun p : U ↦ hp_eta p.val p.property
    obtain ⟨sU, hsU⟩ := hU_cpt.elim_finite_subcover (fun p : U ↦ T.typesWith (ηp p))
      (fun p ↦ _root_.CompleteType.isOpen_typesWith (ηp p))
      (fun p hp ↦ mem_iUnion.mpr ⟨⟨p, hp⟩, hηp_mem ⟨p, hp⟩⟩)
    refine ⟨listSup (sU.toList.map ηp), hlistSup_mem _ ?_,
      (rcf_onTheory_models_iff_typesWith_eq σ _).mpr (Subset.antisymm ?_ ?_)⟩
    · intro ξ hξ; rcases List.mem_map.mp hξ with ⟨p, _, rfl⟩; exact hηp_Δ p
    · refine hsU.trans fun r hr ↦ ?_
      rw [htypesWith_listSup]; rcases mem_iUnion₂.mp hr with ⟨p, hpsU, hrp⟩
      exact mem_iUnion₂.mpr ⟨ηp p, List.mem_map.mpr ⟨p, Finset.mem_toList.mpr hpsU, rfl⟩, hrp⟩
    · rw [htypesWith_listSup]; intro r hr
      rcases mem_iUnion₂.mp hr with ⟨_, hξ, hrξ⟩
      rcases List.mem_map.mp hξ with ⟨p, _, rfl⟩; exact hηp_sub p hrξ

private lemma rcf_qfEquivalentOnTuples_of_isQF_imp {L : Language.{u, v}} {T : L.Theory}
    {α : Type w} {M₁ : Type w₁} {M₂ : Type w₂}
    [L.Structure M₁] [L.Structure M₂] [Nonempty M₁] [Nonempty M₂] [M₁ ⊨ T] [M₂ ⊨ T]
    {a₁ : α → M₁} {a₂ : α → M₂}
    (hpq : ∀ δ : L[[α]].Sentence, δ.IsQF → δ ∈ T.typeOf a₁ → δ ∈ T.typeOf a₂) :
    L.QFEquivalentOnTuples a₁ a₂ := by
  rw [qfEquivalentOnTuples_iff]; intro θ hθ
  let δθ : L[[α]].Sentence := Formula.equivSentence θ
  have hδθ_qf : δθ.IsQF := hθ.mapTermRel.mapTermRel
  have h₁ : δθ ∈ T.typeOf a₁ ↔ θ.Realize a₁ := Theory.CompleteType.formula_mem_typeOf
  have h₂ : δθ ∈ T.typeOf a₂ ↔ θ.Realize a₂ := Theory.CompleteType.formula_mem_typeOf
  refine ⟨fun ha₁ ↦ h₂.mp (hpq δθ hδθ_qf (h₁.mpr ha₁)), fun ha₂ ↦ ?_⟩
  by_contra hna₁
  exact ((T.typeOf a₂).not_mem_iff δθ).mp
    (hpq (∼δθ) hδθ_qf.not (((T.typeOf a₁).not_mem_iff δθ).mpr (mt h₁.mp hna₁)))
    (h₂.mpr ha₂)

private def rcfUnshiftFormula {L : Language.{u, v}} {α : Type*} {n : ℕ}
    (ψ : L.Formula (α ⊕ Fin n)) : L.BoundedFormula α n :=
  (BoundedFormula.relabel id ψ).castLE (Nat.add_zero n).le

private lemma rcf_realize_unshiftFormula {L : Language.{u, v}} {M : Type*} [L.Structure M]
    {α : Type*} {n : ℕ} (ψ : L.Formula (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    (rcfUnshiftFormula ψ).Realize v xs ↔ ψ.Realize (Sum.elim v xs) := by
  rw [rcfUnshiftFormula, BoundedFormula.realize_castLE_of_eq (Nat.add_zero n),
    BoundedFormula.realize_relabel, Formula.Realize]
  have hv : (Sum.elim v ((xs ∘ Fin.cast (Nat.add_zero n)) ∘ Fin.castAdd 0) ∘ id) =
      Sum.elim v xs := by ext (a | i) <;> simp [Fin.castAdd]
  rw [hv, Subsingleton.elim ((xs ∘ Fin.cast (Nat.add_zero n)) ∘ Fin.natAdd n) default]

private lemma rcf_exists_isQF_ex_fin_one {k : ℕ}
    {ψ : (Language.ring.sum Language.order).BoundedFormula (Fin k) 1} (hψ : ψ.IsQF) :
    ∃ χ : (Language.ring.sum Language.order).Formula (Fin k),
      χ.IsQF ∧ (ψ.ex ⇔[Theory.RCF] χ) := by
  let L_or := Language.ring.sum Language.order
  let σ : L_or[[Fin k]].Sentence := Formula.equivSentence ψ.ex
  let Δ_QF : Set L_or[[Fin k]].Sentence := {δ | δ.IsQF}
  have hex : ∃ δ ∈ Δ_QF, (L_or.lhomWithConstants (Fin k)).onTheory Theory.RCF ⊨ᵇ σ.iff δ := by
    rw [rcf_exists_mem_iff_of_completeType_sep (Δ := Δ_QF) IsQF.top isQF_bot
      (fun _ ha _ hb ↦ ha.inf hb) (fun _ ha _ hb ↦ ha.sup hb)]
    intro p q hpq hσp
    obtain ⟨M₁, a₁, rfl⟩ := Theory.exists_modelType_is_realized_in (T := Theory.RCF) p
    obtain ⟨M₂, a₂, rfl⟩ := Theory.exists_modelType_is_realized_in (T := Theory.RCF) q
    have hqf_eq : L_or.QFEquivalentOnTuples a₁ a₂ :=
      rcf_qfEquivalentOnTuples_of_isQF_imp hpq
    have hex₁ : Formula.Realize ψ.ex a₁ := Theory.CompleteType.formula_mem_typeOf.mp hσp
    rw [Formula.Realize, BoundedFormula.realize_ex] at hex₁
    obtain ⟨y₁, hy₁⟩ := hex₁
    rw [show Fin.snoc (default : Fin 0 → M₁) y₁ = ![y₁] from
      funext fun i ↦ by fin_cases i; rfl] at hy₁
    refine rcf_with_model_pair M₁ M₂ fun R₁ R₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e₁ e₂ ↦ ?_
    have hqf_R : L_or.QFEquivalentOnTuples (e₁ ∘ a₁) (e₂ ∘ a₂) :=
      (QFEquivalentOnTuples.of_embedding e₁.toEmbedding a₁).trans
        (hqf_eq.trans (QFEquivalentOnTuples.of_embedding e₂.toEmbedding a₂).symm)
    have hy₁_R : ψ.Realize (e₁ ∘ a₁) ![e₁ y₁] := by
      have h := (StrongHomClass.realize_boundedFormula e₁ ψ).mpr hy₁
      rwa [show e₁ ∘ (![y₁] : Fin 1 → M₁) = ![e₁ y₁] from
        funext fun i ↦ by fin_cases i; rfl] at h
    obtain ⟨y₂, hy₂_R⟩ := rcf_exists_realize_of_qf_equiv hqf_R hψ hy₁_R
    have hy₂ : ψ.Realize a₂ ![e₂.symm y₂] := by
      refine (StrongHomClass.realize_boundedFormula e₂ ψ).mp ?_
      rwa [show e₂ ∘ (![e₂.symm y₂] : Fin 1 → M₂) = ![y₂] from
        funext fun i ↦ by fin_cases i; simp]
    refine Theory.CompleteType.formula_mem_typeOf.mpr ?_
    rw [Formula.Realize, BoundedFormula.realize_ex]
    refine ⟨e₂.symm y₂, ?_⟩
    rwa [show Fin.snoc (default : Fin 0 → M₂) (e₂.symm y₂) = ![e₂.symm y₂] from
      funext fun i ↦ by fin_cases i; rfl]
  obtain ⟨δ, hδ_qf, hmod⟩ := hex
  refine ⟨Formula.equivSentence.symm δ, hδ_qf.mapTermRel.mapTermRel, ?_⟩
  rw [Theory.iff_iff_typesWith_eq, _root_.Equiv.apply_symm_apply]
  exact (rcf_onTheory_models_iff_typesWith_eq σ δ).mp hmod

private lemma rcf_shiftBoundToFree_qf {L : Language.{u, v}} {α : Type w} {n : ℕ}
    {ψ : L.BoundedFormula α (n + 1)} (hψ : ψ.IsQF) :
    ∃ ψ₁ : L.BoundedFormula (α ⊕ Fin n) 1, ψ₁.IsQF ∧
      ∀ {M : Type w₁} [L.Structure M] (v : α → M) (xs : Fin n → M) (y : M),
        ψ.Realize v (Fin.snoc xs y) ↔ ψ₁.Realize (Sum.elim v xs) ![y] := by
  let gk : α ⊕ Fin (n + 1) → (α ⊕ Fin n) ⊕ Fin 1 :=
    Sum.elim (fun a ↦ Sum.inl (Sum.inl a))
      (Fin.lastCases (Sum.inr 0) (fun i ↦ Sum.inl (Sum.inr i)))
  have hval : ∀ {M : Type w₁} (v : α → M) (xs : Fin n → M) (y : M),
      Sum.elim (Sum.elim v xs) ![y] ∘ gk = Sum.elim v (Fin.snoc xs y) := fun v xs y ↦ by
    ext (a | i)
    · rfl
    · exact Fin.lastCases (by simp [gk]) (fun _ ↦ by simp [gk]) i
  induction hψ with
  | falsum => exact ⟨⊥, isQF_bot, fun _ _ _ ↦ Iff.rfl⟩
  | of_isAtomic hA =>
    cases hA with
    | equal t₁ t₂ =>
      exact ⟨(t₁.relabel gk).bdEqual (t₂.relabel gk), (IsAtomic.equal _ _).isQF,
        fun v xs y ↦ by simp only [realize_bdEqual, Term.realize_relabel, hval]⟩
    | rel R ts =>
      exact ⟨R.boundedFormula (fun i ↦ (ts i).relabel gk), (IsAtomic.rel _ _).isQF,
        fun v xs y ↦ by simp only [realize_rel, Term.realize_relabel, hval]⟩
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨η₁, hη₁, hr₁⟩ := ih₁
    obtain ⟨η₂, hη₂, hr₂⟩ := ih₂
    exact ⟨η₁.imp η₂, hη₁.imp hη₂, fun v xs y ↦ by
      simp only [realize_imp, hr₁ v xs y, hr₂ v xs y]⟩

private lemma rcf_hasQE : Theory.RCF.HasQuantifierElimination := by
  rw [Theory.hasQuantifierElimination_iff_ex_isQF]
  intro α n ψ hψ
  classical
  obtain ⟨ψ₁, hψ₁_qf, hψ₁_real⟩ := rcf_shiftBoundToFree_qf.{0, 0, 0, 0} hψ
  let s : Finset (α ⊕ Fin n) := ψ₁.freeVarFinset
  let e : ↥s ≃ Fin s.card := s.equivFin
  obtain ⟨χ₀, hχ₀_qf, hχ₀_iff⟩ := rcf_exists_isQF_ex_fin_one (hψ₁_qf.restrictFreeVar e)
  let g : Fin s.card → α ⊕ Fin n := fun i ↦ (e.symm i).val
  let χ₁ : (Language.ring.sum Language.order).Formula (α ⊕ Fin n) := χ₀.mapFreeVar g
  refine ⟨rcfUnshiftFormula χ₁, ((hχ₀_qf.mapFreeVar g).relabel id).castLE, fun M v xs ↦ ?_⟩
  rw [BoundedFormula.realize_iff, BoundedFormula.realize_ex, rcf_realize_unshiftFormula]
  have hχ_real : χ₁.Realize (Sum.elim v xs) ↔ χ₀.Realize (Sum.elim v xs ∘ g) :=
    BoundedFormula.realize_mapFreeVar g χ₀ (Sum.elim v xs) default
  have hχ₀_M : (ψ₁.restrictFreeVar e).ex.Realize (Sum.elim v xs ∘ g) default ↔
      χ₀.Realize (Sum.elim v xs ∘ g) :=
    hχ₀_iff.realize_bd_iff (M := M) (v := Sum.elim v xs ∘ g) (xs := default)
  rw [hχ_real, ← hχ₀_M, BoundedFormula.realize_ex]
  refine exists_congr fun y ↦ ?_
  rw [show Fin.snoc (default : Fin 0 → M) y = ![y] from funext fun i ↦ by fin_cases i; rfl,
    hψ₁_real v xs y]
  exact (BoundedFormula.realize_restrictFreeVar (Sum.elim v xs) (fun a ↦ by simp [g])).symm

private def rcfOrderedRingEmb {E : Type*} {R : Type*}
    [Field E] [LinearOrder E] [CompatibleRing E]
    [Language.order.Structure E] [(Language.ring.sum Language.order).OrderedStructure E]
    [Field R] [LinearOrder R] [CompatibleRing R]
    [Language.order.Structure R] [(Language.ring.sum Language.order).OrderedStructure R]
    (f : E →+* R) (hf : StrictMono f) : E ↪[Language.ring.sum Language.order] R where
  toFun := f
  inj' := f.injective
  map_fun' {_} fn x := by
    rcases fn with fn | fn
    · rw [LHom.funMap_sumInl, LHom.funMap_sumInl]; cases fn <;> simp
    · exact isEmptyElim fn
  map_rel' {_} rl x := by
    rcases rl with rl | rl
    · exact isEmptyElim rl
    · cases rl
      change RelMap (leSymb : (Language.ring.sum Language.order).Relations 2) (f ∘ x) ↔
        RelMap (leSymb : (Language.ring.sum Language.order).Relations 2) x
      simp [hf.le_iff_le]

private lemma rcf_elementarilyEquivalent_pair
    (R₁ : Type w₁) (R₂ : Type w₂)
    [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁] [IsRealClosed R₁]
    [CompatibleRing R₁] [Language.order.Structure R₁]
    [(Language.ring.sum Language.order).OrderedStructure R₁]
    [Field R₂] [LinearOrder R₂] [IsStrictOrderedRing R₂] [IsRealClosed R₂]
    [CompatibleRing R₂] [Language.order.Structure R₂]
    [(Language.ring.sum Language.order).OrderedStructure R₂] :
    R₁ ≅[Language.ring.sum Language.order] R₂ := by
  let E₁ := algebraicClosure ℚ R₁
  let E₂ := algebraicClosure ℚ R₂
  have _ : IsStrictOrderedRing E₁ := E₁.toSubalgebra.toIsStrictOrderedRing
  have _ : IsStrictOrderedRing E₂ := E₂.toSubalgebra.toIsStrictOrderedRing
  let _ : CompatibleRing E₁ := compatibleRingOfRing E₁
  let _ : CompatibleRing E₂ := compatibleRingOfRing E₂
  let _ : Language.order.Structure E₁ := Language.orderStructure E₁
  let _ : Language.order.Structure E₂ := Language.orderStructure E₂
  let e_iso : E₁ ≃[Language.ring.sum Language.order] E₂ :=
    (orderedRingIsoEquiv E₁ E₂).symm (IsRealClosure.orderRingIso ℚ E₁ E₂)
  let emb₁ := rcfOrderedRingEmb (algebraMap E₁ R₁) fun _ _ h ↦ h
  let emb₂ := rcfOrderedRingEmb (algebraMap E₂ R₂) fun _ _ h ↦ h
  let elem₁ : E₁ ↪ₑ[Language.ring.sum Language.order] R₁ :=
    rcf_hasQE.elementaryEmbeddingOfEmbedding emb₁
  let elem₂ : E₂ ↪ₑ[Language.ring.sum Language.order] R₂ :=
    rcf_hasQE.elementaryEmbeddingOfEmbedding emb₂
  exact elem₁.elementarilyEquivalent.symm.trans
    (e_iso.toElementaryEmbedding.elementarilyEquivalent.trans elem₂.elementarilyEquivalent)

/-- **Completeness of `Theory.RCF`**: the first-order theory of real closed ordered fields is
complete in `Language.ring.sum Language.order`. -/
theorem isComplete_rcfTheory : Theory.RCF.IsComplete := by
  have hsat : Theory.RCF.IsSatisfiable := by
    let _ := compatibleRingOfRing ℝ
    let _ := Language.orderStructure ℝ
    exact Theory.Model.isSatisfiable ℝ
  rw [Theory.IsComplete.isComplete_iff_models_elementarily_equivalent]
  exact ⟨hsat, fun M₁ M₂ ↦
    rcf_with_model_pair M₁ M₂ fun R₁ R₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e₁ e₂ ↦
    e₁.toElementaryEmbedding.elementarilyEquivalent.trans
      ((rcf_elementarilyEquivalent_pair R₁ R₂).trans
        e₂.symm.toElementaryEmbedding.elementarilyEquivalent)⟩

/-- **Tarski's Transfer Principle**: every real closed ordered field `R` is elementarily equivalent
to `(ℝ, +, *, -, 0, 1, ≤)` in `Language.ring.sum Language.order`. -/
theorem elementarilyEquivalent_real_of_rcf (R : Type w)
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    [CompatibleRing R] [Language.order.Structure R]
    [(Language.ring.sum Language.order).OrderedStructure R] :
    let _ := compatibleRingOfRing ℝ
    let _ := Language.orderStructure ℝ
    R ≅[Language.ring.sum Language.order] ℝ := by
  intro _ _
  exact rcf_elementarilyEquivalent_pair R ℝ

/-! ### 3. Effective Ordered-Ring Syntax Constructors -/

/-- Bound variable `&i` as a term in `(Language.ring.sum Language.order).Term (Empty ⊕ Fin k)`. -/
def orderedRingVarTerm {k : ℕ} (i : Fin k) :
    (Language.ring.sum Language.order).Term (Empty ⊕ Fin k) :=
  Term.var (Sum.inr i)

private abbrev orderedRingInlLHom : Language.ring →ᴸ Language.ring.sum Language.order :=
  LHom.sumInl

private abbrev orderedRingInrLHom : Language.order →ᴸ Language.ring.sum Language.order :=
  LHom.sumInr

/-- Constant `0` as a term in `(Language.ring.sum Language.order).Term (Empty ⊕ Fin k)`. -/
def orderedRingZeroTerm {k : ℕ} :
    (Language.ring.sum Language.order).Term (Empty ⊕ Fin k) :=
  Term.func (orderedRingInlLHom.onFunction FirstOrder.Ring.zeroFunc) ![]

/-- Constant `1` as a term in `(Language.ring.sum Language.order).Term (Empty ⊕ Fin k)`. -/
def orderedRingOneTerm {k : ℕ} :
    (Language.ring.sum Language.order).Term (Empty ⊕ Fin k) :=
  Term.func (orderedRingInlLHom.onFunction FirstOrder.Ring.oneFunc) ![]

/-- Unary negation as a term constructor in `Language.ring.sum Language.order`. -/
def orderedRingNegTerm {k : ℕ}
    (t : (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)) :
    (Language.ring.sum Language.order).Term (Empty ⊕ Fin k) :=
  Term.func (orderedRingInlLHom.onFunction FirstOrder.Ring.negFunc) ![t]

/-- Binary addition as a term constructor in `Language.ring.sum Language.order`. -/
def orderedRingAddTerm {k : ℕ}
    (t₁ t₂ : (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)) :
    (Language.ring.sum Language.order).Term (Empty ⊕ Fin k) :=
  Term.func (orderedRingInlLHom.onFunction FirstOrder.Ring.addFunc) ![t₁, t₂]

/-- Binary multiplication as a term constructor in `Language.ring.sum Language.order`. -/
def orderedRingMulTerm {k : ℕ}
    (t₁ t₂ : (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)) :
    (Language.ring.sum Language.order).Term (Empty ⊕ Fin k) :=
  Term.func (orderedRingInlLHom.onFunction FirstOrder.Ring.mulFunc) ![t₁, t₂]

/-- Natural-number power `t ^ d` as an ordered-ring term. -/
def orderedRingPowTerm {k : ℕ}
    (t : (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)) :
    ℕ → (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)
  | 0 => orderedRingOneTerm
  | d + 1 => orderedRingMulTerm (orderedRingPowTerm t d) t

private def orderedRingNatTerm {k : ℕ} :
    ℕ → (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)
  | 0 => orderedRingZeroTerm
  | n + 1 => orderedRingAddTerm (orderedRingNatTerm n) orderedRingOneTerm

/-- Canonical numeral term representing an integer `z : ℤ` in
`(Language.ring.sum Language.order).Term (Empty ⊕ Fin k)`. -/
def orderedRingIntTerm {k : ℕ} (z : ℤ) :
    (Language.ring.sum Language.order).Term (Empty ⊕ Fin k) :=
  match z with
  | Int.ofNat n => orderedRingNatTerm n
  | Int.negSucc n => orderedRingNegTerm (orderedRingNatTerm (n + 1))

/-- Atomic inequality `t₁ ≤ t₂` as a bounded formula in `Language.ring.sum Language.order`. -/
def orderedRingLeFormula {k : ℕ}
    (t₁ t₂ : (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)) :
    (Language.ring.sum Language.order).BoundedFormula Empty k :=
  BoundedFormula.rel
    (orderedRingInrLHom.onRelation (leSymb : Language.order.Relations 2)) ![t₁, t₂]

section RealizeOrderedRingSyntax

variable {R : Type*} [CommRing R] [CompatibleRing R] [Language.order.Structure R]
  {k : ℕ} (xs : Fin k → R)

/-- Evaluating `orderedRingVarTerm i` extracts coordinate `xs i`. -/
@[simp]
theorem realize_orderedRingVarTerm (i : Fin k) :
    (orderedRingVarTerm i).realize (Sum.elim Empty.elim xs) = xs i := by
  simp [orderedRingVarTerm]

/-- Evaluating `orderedRingZeroTerm` gives `0`. -/
@[simp]
theorem realize_orderedRingZeroTerm :
    (orderedRingZeroTerm (k := k)).realize (Sum.elim Empty.elim xs) = (0 : R) := by
  rw [orderedRingZeroTerm, Term.realize_func]
  dsimp only [orderedRingInlLHom]
  have hvec :
      (fun i : Fin 0 ↦
        Term.realize (Sum.elim Empty.elim xs)
          ((![] : Fin 0 → (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)) i)) =
        ![] :=
    funext fun i ↦ i.elim0
  rw [hvec, LHom.map_onFunction]
  exact CompatibleRing.funMap_zero _

/-- Evaluating `orderedRingOneTerm` gives `1`. -/
@[simp]
theorem realize_orderedRingOneTerm :
    (orderedRingOneTerm (k := k)).realize (Sum.elim Empty.elim xs) = (1 : R) := by
  rw [orderedRingOneTerm, Term.realize_func]
  dsimp only [orderedRingInlLHom]
  have hvec :
      (fun i : Fin 0 ↦
        Term.realize (Sum.elim Empty.elim xs)
          ((![] : Fin 0 → (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)) i)) =
        ![] :=
    funext fun i ↦ i.elim0
  rw [hvec, LHom.map_onFunction]
  exact CompatibleRing.funMap_one _

/-- Evaluating `orderedRingNegTerm` negates the realized subterm. -/
@[simp]
theorem realize_orderedRingNegTerm
    (t : (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)) :
    (orderedRingNegTerm t).realize (Sum.elim Empty.elim xs) =
      -(t.realize (Sum.elim Empty.elim xs)) := by
  rw [orderedRingNegTerm, Term.realize_func]
  dsimp only [orderedRingInlLHom]
  have hvec : (fun i : Fin 1 ↦ Term.realize (Sum.elim Empty.elim xs) (![t] i)) =
      ![Term.realize (Sum.elim Empty.elim xs) t] := by
    ext i; fin_cases i; rfl
  rw [hvec, LHom.map_onFunction]
  exact CompatibleRing.funMap_neg _

/-- Evaluating `orderedRingAddTerm` adds the realized subterms. -/
@[simp]
theorem realize_orderedRingAddTerm
    (t₁ t₂ : (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)) :
    (orderedRingAddTerm t₁ t₂).realize (Sum.elim Empty.elim xs) =
      t₁.realize (Sum.elim Empty.elim xs) + t₂.realize (Sum.elim Empty.elim xs) := by
  rw [orderedRingAddTerm, Term.realize_func]
  dsimp only [orderedRingInlLHom]
  have hvec : (fun i : Fin 2 ↦ Term.realize (Sum.elim Empty.elim xs) (![t₁, t₂] i)) =
      ![Term.realize (Sum.elim Empty.elim xs) t₁,
        Term.realize (Sum.elim Empty.elim xs) t₂] := by
    ext i; fin_cases i <;> rfl
  rw [hvec, LHom.map_onFunction]
  exact CompatibleRing.funMap_add _

/-- Evaluating `orderedRingMulTerm` multiplies the realized subterms. -/
@[simp]
theorem realize_orderedRingMulTerm
    (t₁ t₂ : (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)) :
    (orderedRingMulTerm t₁ t₂).realize (Sum.elim Empty.elim xs) =
      t₁.realize (Sum.elim Empty.elim xs) * t₂.realize (Sum.elim Empty.elim xs) := by
  rw [orderedRingMulTerm, Term.realize_func]
  dsimp only [orderedRingInlLHom]
  have hvec : (fun i : Fin 2 ↦ Term.realize (Sum.elim Empty.elim xs) (![t₁, t₂] i)) =
      ![Term.realize (Sum.elim Empty.elim xs) t₁,
        Term.realize (Sum.elim Empty.elim xs) t₂] := by
    ext i; fin_cases i <;> rfl
  rw [hvec, LHom.map_onFunction]
  exact CompatibleRing.funMap_mul _

/-- Evaluating `orderedRingPowTerm t d` raises the realized subterm to the `d`-th power. -/
@[simp]
theorem realize_orderedRingPowTerm
    (t : (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)) (d : ℕ) :
    (orderedRingPowTerm t d).realize (Sum.elim Empty.elim xs) =
      (t.realize (Sum.elim Empty.elim xs)) ^ d := by
  induction d with
  | zero => simp [orderedRingPowTerm]
  | succ d ih => simp [orderedRingPowTerm, pow_succ, ih]

private lemma realize_orderedRingNatTerm (n : ℕ) :
    (orderedRingNatTerm (k := k) n).realize (Sum.elim Empty.elim xs) = (n : R) := by
  induction n with
  | zero => simp [orderedRingNatTerm]
  | succ n ih => simp [orderedRingNatTerm, ih]

/-- Evaluating `orderedRingIntTerm z` yields `(z : R)`. -/
@[simp]
theorem realize_orderedRingIntTerm (z : ℤ) :
    (orderedRingIntTerm (k := k) z).realize (Sum.elim Empty.elim xs) = (z : R) := by
  cases z with
  | ofNat n => simp [orderedRingIntTerm, realize_orderedRingNatTerm]
  | negSucc n => simp [orderedRingIntTerm, realize_orderedRingNatTerm, Int.cast_negSucc]

end RealizeOrderedRingSyntax

/-- Evaluating `orderedRingLeFormula t₁ t₂` in an ordered structure yields `≤` on realized
subterms. -/
@[simp]
theorem realize_orderedRingLeFormula {R : Type*} [CommRing R] [LE R] [CompatibleRing R]
    [Language.order.Structure R] [(Language.ring.sum Language.order).OrderedStructure R]
    {k : ℕ} (xs : Fin k → R)
    (t₁ t₂ : (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)) :
    (orderedRingLeFormula t₁ t₂).Realize Empty.elim xs ↔
      t₁.realize (Sum.elim Empty.elim xs) ≤ t₂.realize (Sum.elim Empty.elim xs) := by
  rw [orderedRingLeFormula]
  dsimp only [BoundedFormula.Realize]
  have hvec : (fun i : Fin 2 ↦ Term.realize (Sum.elim Empty.elim xs) (![t₁, t₂] i)) =
      ![Term.realize (Sum.elim Empty.elim xs) t₁,
        Term.realize (Sum.elim Empty.elim xs) t₂] := by
    ext i; fin_cases i <;> rfl
  rw [hvec, show orderedRingInrLHom.onRelation (leSymb : Language.order.Relations 2) =
    (leSymb : (Language.ring.sum Language.order).Relations 2) from rfl]
  exact relMap_leSymb (L := Language.ring.sum Language.order) (M := R) _

/-! ### 4. Primitive Recursive Gödel Coding and Effective `RCF` Axiomatization -/

private def orderedRingVarCode (j : ℕ) : ℕ := varCode (2 * j + 1)

private def orderedRingZeroCode : ℕ :=
  funcCode 0
    (ComputableLanguage.encodeFunc (orderedRingInlLHom.onFunction FirstOrder.Ring.zeroFunc))
    (Encodable.encode ([] : List ℕ))

private def orderedRingOneCode : ℕ :=
  funcCode 0
    (ComputableLanguage.encodeFunc (orderedRingInlLHom.onFunction FirstOrder.Ring.oneFunc))
    (Encodable.encode ([] : List ℕ))

private def orderedRingAddCode (c₁ c₂ : ℕ) : ℕ :=
  funcCode 2
    (ComputableLanguage.encodeFunc (orderedRingInlLHom.onFunction FirstOrder.Ring.addFunc))
    (Encodable.encode [c₁, c₂])

private def orderedRingMulCode (c₁ c₂ : ℕ) : ℕ :=
  funcCode 2
    (ComputableLanguage.encodeFunc (orderedRingInlLHom.onFunction FirstOrder.Ring.mulFunc))
    (Encodable.encode [c₁, c₂])

private def orderedRingPowCode (c : ℕ) : ℕ → ℕ
  | 0 => orderedRingOneCode
  | d + 1 => orderedRingMulCode (orderedRingPowCode c d) c

/-- `encodeTerm (orderedRingVarTerm i)` equals `varCode (2 * i.val + 1)`. -/
theorem encodeTerm_orderedRingVarTerm_eq {k : ℕ} (i : Fin k) :
    encodeTerm (orderedRingVarTerm i) = varCode (2 * i.val + 1) := by
  rw [orderedRingVarTerm, encodeTerm_var]
  simp [Encodable.encode, Encodable.encodeSum, Encodable.encodeSubtype]

/-- Primitive recursiveness of `j ↦ varCode (2 * j + 1)`. -/
theorem primrec_encode_orderedRingVar :
    Primrec fun j : ℕ ↦ varCode (2 * j + 1) :=
  primrec_varCode.comp Primrec.nat_double_succ

private lemma encodeTerm_orderedRingZeroTerm {k : ℕ} :
    encodeTerm (orderedRingZeroTerm (k := k)) = orderedRingZeroCode := by
  rw [orderedRingZeroTerm, encodeTerm_func, List.ofFn_zero, orderedRingZeroCode]

private lemma encodeTerm_orderedRingOneTerm {k : ℕ} :
    encodeTerm (orderedRingOneTerm (k := k)) = orderedRingOneCode := by
  rw [orderedRingOneTerm, encodeTerm_func, List.ofFn_zero, orderedRingOneCode]

private lemma encodeTerm_orderedRingAddTerm {k : ℕ}
    (t₁ t₂ : (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)) :
    encodeTerm (orderedRingAddTerm t₁ t₂) =
      orderedRingAddCode (encodeTerm t₁) (encodeTerm t₂) := by
  rw [orderedRingAddTerm, encodeTerm_func, orderedRingAddCode]
  simp

private lemma encodeTerm_orderedRingMulTerm {k : ℕ}
    (t₁ t₂ : (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)) :
    encodeTerm (orderedRingMulTerm t₁ t₂) =
      orderedRingMulCode (encodeTerm t₁) (encodeTerm t₂) := by
  rw [orderedRingMulTerm, encodeTerm_func, orderedRingMulCode]
  simp

private lemma encodeTerm_orderedRingPowTerm {k : ℕ}
    (t : (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)) (d : ℕ) :
    encodeTerm (orderedRingPowTerm t d) = orderedRingPowCode (encodeTerm t) d := by
  induction d with
  | zero => exact encodeTerm_orderedRingOneTerm
  | succ d ih => simp [orderedRingPowTerm, orderedRingPowCode, encodeTerm_orderedRingMulTerm, ih]

private lemma primrec₂_orderedRingFuncBinary (f : (Language.ring.sum Language.order).Functions 2) :
    Primrec₂ fun c₁ c₂ : ℕ ↦
      funcCode 2 (ComputableLanguage.encodeFunc f) (Encodable.encode [c₁, c₂]) :=
  (primrec_funcCode.comp
    ((Primrec.const (2, ComputableLanguage.encodeFunc f)).pair
      (Primrec.encode.comp
        (Primrec.list_cons.comp Primrec.fst
          (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))))).to₂

private lemma primrec₂_orderedRingAddCode : Primrec₂ orderedRingAddCode :=
  primrec₂_orderedRingFuncBinary (orderedRingInlLHom.onFunction FirstOrder.Ring.addFunc)

private lemma primrec₂_orderedRingMulCode : Primrec₂ orderedRingMulCode :=
  primrec₂_orderedRingFuncBinary (orderedRingInlLHom.onFunction FirstOrder.Ring.mulFunc)

private lemma primrec₂_orderedRingPowCode : Primrec₂ orderedRingPowCode := by
  have hrec : Primrec₂ fun (c d : ℕ) ↦
      d.rec (motive := fun _ ↦ ℕ) orderedRingOneCode (fun _ ih ↦ orderedRingMulCode ih c) :=
    Primrec.nat_rec (Primrec.const orderedRingOneCode)
      (primrec₂_orderedRingMulCode.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂
  refine hrec.of_eq fun c d ↦ ?_
  induction d with
  | zero => rfl
  | succ d ih => simp [orderedRingPowCode, ← ih]

private def orderedRingFinSumTerm {k : ℕ} :
    ∀ n : ℕ, (Fin n → (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)) →
      (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)
  | 0, _ => orderedRingZeroTerm
  | n + 1, f =>
    orderedRingAddTerm (orderedRingFinSumTerm n (fun i ↦ f i.castSucc)) (f (Fin.last n))

private def effGenericMonicPolyTerm (n : ℕ) :
    (Language.ring.sum Language.order).Term (Empty ⊕ Fin (n + 1)) :=
  orderedRingAddTerm (orderedRingPowTerm (orderedRingVarTerm (Fin.last n)) n)
    (orderedRingFinSumTerm n fun i : Fin n ↦
      orderedRingMulTerm (orderedRingVarTerm i.castSucc)
        (orderedRingPowTerm (orderedRingVarTerm (Fin.last n)) i.val))

private def effOddMonicPolyHasRoot (k : ℕ) :
    (Language.ring.sum Language.order).Sentence :=
  (∃' (effGenericMonicPolyTerm (2 * k + 1) =' orderedRingZeroTerm)).alls

private noncomputable def effRCF : (Language.ring.sum Language.order).Theory :=
  Theory.orderedField ∪ {nonnegIsSquareSentence} ∪ Set.range effOddMonicPolyHasRoot

private lemma realize_orderedRingFinSumTerm {R : Type*} [CommRing R] [CompatibleRing R]
    [Language.order.Structure R] {k : ℕ} (xs : Fin k → R) (n : ℕ)
    (f : Fin n → (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)) :
    (orderedRingFinSumTerm n f).realize (Sum.elim Empty.elim xs) =
      ∑ i : Fin n, (f i).realize (Sum.elim Empty.elim xs) := by
  induction n with
  | zero => simp [orderedRingFinSumTerm]
  | succ n ih => rw [orderedRingFinSumTerm, Fin.sum_univ_castSucc]; simp [ih]

private lemma realize_effGenericMonicPolyTerm {R : Type*} [CommRing R]
    [CompatibleRing R] [Language.order.Structure R]
    (n : ℕ) (v : Fin (n + 1) → R) :
    (effGenericMonicPolyTerm n).realize (Sum.elim Empty.elim v) =
      (termOfFreeCommRing (FirstOrder.Field.genericMonicPoly n)).realize v := by
  rw [realize_termOfFreeCommRing]
  simp [effGenericMonicPolyTerm, FirstOrder.Field.genericMonicPoly, realize_orderedRingFinSumTerm]

private lemma rcf_realize_alls_congr {L : Language} {M : Type*} [L.Structure M] :
    ∀ {n : ℕ} {φ ψ : L.BoundedFormula Empty n},
      (∀ xs : Fin n → M, φ.Realize Empty.elim xs ↔ ψ.Realize Empty.elim xs) →
      (M ⊨ φ.alls ↔ M ⊨ ψ.alls)
  | 0, φ, ψ, h => by
    simpa [BoundedFormula.alls, Sentence.Realize, Formula.Realize,
      Subsingleton.elim (default : Empty → M) Empty.elim] using h default
  | n + 1, φ, ψ, h =>
    rcf_realize_alls_congr (φ := φ.all) (ψ := ψ.all) fun xs ↦ by
      simp only [BoundedFormula.realize_all]
      exact forall_congr' fun a ↦ h (Fin.snoc xs a)

private lemma rcf_onBoundedFormula_alls {L₁ L₂ : Language} (g : L₁ →ᴸ L₂) :
    ∀ {n : ℕ} (φ : L₁.BoundedFormula Empty n),
      g.onBoundedFormula φ.alls = (g.onBoundedFormula φ).alls
  | 0, _ => rfl
  | _ + 1, φ => rcf_onBoundedFormula_alls g φ.all

private lemma realize_effOddMonicPolyHasRoot_iff {R : Type*} [Field R]
    [CompatibleRing R] [Language.order.Structure R] (k : ℕ) :
    R ⊨ effOddMonicPolyHasRoot k ↔ R ⊨ oddMonicPolyHasRoot k := by
  have hon :
      (LHom.sumInl : Language.ring →ᴸ Language.ring.sum Language.order).onSentence
        (FirstOrder.Field.genericMonicPolyHasRoot (2 * k + 1)) =
      ((LHom.sumInl : Language.ring →ᴸ Language.ring.sum Language.order).onBoundedFormula
        (∃' ((termOfFreeCommRing (FirstOrder.Field.genericMonicPoly (2 * k + 1))).relabel
          Sum.inr =' 0))).alls :=
    rcf_onBoundedFormula_alls LHom.sumInl _
  rw [effOddMonicPolyHasRoot, oddMonicPolyHasRoot_def, hon]
  refine rcf_realize_alls_congr fun xs ↦ ?_
  rw [LHom.realize_onBoundedFormula]
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual, Term.realize_relabel,
    realize_orderedRingZeroTerm, realize_zero]
  refine exists_congr fun x ↦ ?_
  have hsub : Sum.elim Empty.elim (Fin.snoc xs x) ∘ Sum.inr = Fin.snoc xs x := rfl
  rw [hsub, realize_effGenericMonicPolyTerm]

private lemma model_effRCF_iff_model_RCF
    (M : Type*) [inst : (Language.ring.sum Language.order).Structure M] :
    M ⊨ effRCF ↔ M ⊨ Theory.RCF := by
  rw [effRCF, Theory.RCF_def, Theory.model_union_iff, Theory.model_union_iff,
    Theory.model_union_iff, Theory.model_union_iff]
  refine and_congr_right fun ⟨hof, _⟩ ↦ ?_
  let rS := ringStructureOfOrderedRingStructure M
  let oS := orderStructureOfOrderedRingStructure M
  let _ : Field M := fieldOfModelOrderedField M
  let _ : CompatibleRing M := compatibleRingOfModelOrderedField M
  have hsum : inst = @Language.sumStructure Language.ring Language.order M rS oS :=
    sum_eq_reduct_structures M (inst := inst)
  rw [hsum]
  simp only [Theory.model_iff, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
  exact forall_congr' fun k ↦ realize_effOddMonicPolyHasRoot_iff k

private lemma models_effRCF_iff_models_RCF
    (σ : (Language.ring.sum Language.order).Sentence) :
    effRCF ⊨ᵇ σ ↔ Theory.RCF ⊨ᵇ σ := by
  rw [Theory.models_sentence_iff, Theory.models_sentence_iff]
  refine ⟨fun h M ↦ ?_, fun h M ↦ ?_⟩
  · have _ : M ⊨ effRCF := (model_effRCF_iff_model_RCF M).mpr M.is_model
    exact h (Theory.ModelType.of effRCF M)
  · have _ : M ⊨ Theory.RCF := (model_effRCF_iff_model_RCF M).mp M.is_model
    exact h (Theory.ModelType.of Theory.RCF M)

private def rcfPolySumCode (xC : ℕ) : ℕ → ℕ
  | 0 => orderedRingZeroCode
  | m + 1 =>
    orderedRingAddCode (rcfPolySumCode xC m)
      (orderedRingMulCode (orderedRingVarCode m) (orderedRingPowCode xC m))

private def rcfIterAllCode : ℕ → ℕ → ℕ
  | 0, c => c
  | m + 1, c => rcfIterAllCode m (allCode c)

private lemma primrec₂_rcfPolySumCode : Primrec₂ rcfPolySumCode := by
  have hrec : Primrec₂ fun (xC m : ℕ) ↦
      m.rec (motive := fun _ ↦ ℕ) orderedRingZeroCode
        (fun i ih ↦ orderedRingAddCode ih
          (orderedRingMulCode (orderedRingVarCode i) (orderedRingPowCode xC i))) :=
    Primrec.nat_rec (Primrec.const orderedRingZeroCode)
      (primrec₂_orderedRingAddCode.comp (Primrec.snd.comp Primrec.snd)
        (primrec₂_orderedRingMulCode.comp
          (primrec_encode_orderedRingVar.comp (Primrec.fst.comp Primrec.snd))
          (primrec₂_orderedRingPowCode.comp Primrec.fst (Primrec.fst.comp Primrec.snd)))).to₂
  refine hrec.of_eq fun xC m ↦ ?_
  induction m with
  | zero => rfl
  | succ m ih => simp [rcfPolySumCode, ← ih]

private lemma primrec₂_rcfIterAllCode : Primrec₂ rcfIterAllCode := by
  have haux : ∀ m c, rcfIterAllCode m c = allCode^[m] c := by
    intro m
    induction m with
    | zero => intro c; rfl
    | succ m ih =>
      intro c
      rw [rcfIterAllCode, ih, Function.iterate_succ_apply]
  have hiter : Primrec₂ fun (m c : ℕ) ↦ allCode^[m] c :=
    (Primrec.nat_iterate Primrec.fst Primrec.snd
      (primrec_allCode.comp Primrec.snd).to₂).to₂
  exact hiter.of_eq fun m c ↦ (haux m c).symm

private lemma encodeTerm_orderedRingFinSum (n : ℕ) :
    ∀ m (hm : m ≤ n),
      encodeTerm
        (orderedRingFinSumTerm (k := n + 1) m fun i : Fin m ↦
          orderedRingMulTerm (orderedRingVarTerm ⟨i.val, by omega⟩)
            (orderedRingPowTerm (orderedRingVarTerm (Fin.last n)) i.val)) =
        rcfPolySumCode (orderedRingVarCode n) m
  | 0, _ => encodeTerm_orderedRingZeroTerm
  | m + 1, hm => by
    rw [orderedRingFinSumTerm, encodeTerm_orderedRingAddTerm]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [encodeTerm_orderedRingFinSum n m (by omega), encodeTerm_orderedRingMulTerm,
      encodeTerm_orderedRingVarTerm_eq, encodeTerm_orderedRingPowTerm,
      encodeTerm_orderedRingVarTerm_eq]
    rfl

private lemma rcf_encodeBoundedFormula_alls {L : Language.{0, 0}} [ComputableLanguage L] :
    ∀ {n : ℕ} (φ : L.BoundedFormula Empty n),
      encodeBoundedFormula φ.alls = rcfIterAllCode n (encodeBoundedFormula φ)
  | 0, _ => rfl
  | n + 1, φ => by
    rw [BoundedFormula.alls, rcf_encodeBoundedFormula_alls φ.all, encodeBoundedFormula_all,
      rcfIterAllCode]

private lemma primrec_encode_effOddMonicPolyHasRoot :
    Primrec fun k : ℕ ↦ encodeSentence (effOddMonicPolyHasRoot k) := by
  let nFn : ℕ → ℕ := fun k ↦ 2 * k + 1
  have hnFn : Primrec nFn := Primrec.nat_double_succ
  let xCode : ℕ → ℕ := fun k ↦ orderedRingVarCode (nFn k)
  have hxCode : Primrec xCode := primrec_encode_orderedRingVar.comp hnFn
  let polyCode : ℕ → ℕ := fun k ↦
    orderedRingAddCode (orderedRingPowCode (xCode k) (nFn k)) (rcfPolySumCode (xCode k) (nFn k))
  have hpolyCode : Primrec polyCode :=
    primrec₂_orderedRingAddCode.comp (primrec₂_orderedRingPowCode.comp hxCode hnFn)
      (primrec₂_rcfPolySumCode.comp hxCode hnFn)
  let sentCode : ℕ → ℕ := fun k ↦
    rcfIterAllCode (nFn k) (exCode (equalCode (polyCode k) orderedRingZeroCode))
  have hsentCode : Primrec sentCode :=
    primrec₂_rcfIterAllCode.comp hnFn
      (primrec_exCode.comp
        (primrec₂_equalCode.comp hpolyCode (Primrec.const orderedRingZeroCode)))
  refine hsentCode.of_eq fun k ↦ ?_
  dsimp only [sentCode, polyCode, xCode, nFn]
  rw [effOddMonicPolyHasRoot, encodeSentence_def, encodeFormula_def,
    rcf_encodeBoundedFormula_alls, encodeBoundedFormula_ex, encodeBoundedFormula_bdEqual,
    encodeTerm_orderedRingZeroTerm, effGenericMonicPolyTerm, encodeTerm_orderedRingAddTerm,
    encodeTerm_orderedRingPowTerm, encodeTerm_orderedRingVarTerm_eq]
  congr 4
  exact (encodeTerm_orderedRingFinSum (2 * k + 1) (2 * k + 1) le_rfl).symm

private lemma rcf_finite_orderedField : Theory.orderedField.Finite := by
  classical
  have hfield : Theory.field.Finite := by
    let l : List FirstOrder.Field.FieldAxiom :=
      [.addAssoc, .zeroAdd, .negAddCancel, .mulAssoc, .mulComm, .oneMul, .existsInv,
        .leftDistrib, .existsPairNE]
    refine ((l.map FirstOrder.Field.FieldAxiom.toSentence).toFinset.finite_toSet).subset ?_
    rintro _ ⟨ax, rfl⟩
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map]
    exact ⟨ax, by cases ax <;> simp [l], rfl⟩
  have hlin : Language.order.linearOrderTheory.Finite :=
    Set.Finite.insert _ (Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _)))
  rw [Theory.orderedField_def]
  exact ((hfield.image _).union (hlin.image _)).union
    (Set.Finite.insert _ (Set.finite_singleton _))

private lemma isRE_effRCF : effRCF.IsRE := by
  rw [effRCF]
  exact (Theory.IsRE.of_finite
    (rcf_finite_orderedField.union (Set.finite_singleton _))).union
    (Theory.IsRE.of_computable_range primrec_encode_effOddMonicPolyHasRoot.to_comp)

/-! ### 5. Tarski's Decidability Theorem and Effective Truth Predicates -/

/-- **Tarski's decidability theorem for `Theory.RCF`**: the first-order theory of real closed
ordered fields is decidable (`Theory.RCF.IsDecidable`). -/
theorem isDecidable_rcfTheory : Theory.RCF.IsDecidable := by
  have hcomp_eff : effRCF.IsComplete :=
    (Theory.isComplete_congr models_effRCF_iff_models_RCF).mpr isComplete_rcfTheory
  have hdec_eff : effRCF.IsDecidable :=
    Theory.isDecidable_of_isComplete_of_isRE hcomp_eff isRE_effRCF
  rw [Theory.isDecidable_iff] at hdec_eff ⊢
  refine hdec_eff.of_eq fun c ↦ ?_
  simp only [Theory.consequenceCodes_iff]
  exact exists_congr fun σ ↦ and_congr_left fun _ ↦ models_effRCF_iff_models_RCF σ

private lemma rcf_real_realize_iff_models
    (σ : (Language.ring.sum Language.order).Sentence) :
    let _ := compatibleRingOfRing ℝ
    let _ := Language.orderStructure ℝ
    ℝ ⊨ σ ↔ Theory.RCF ⊨ᵇ σ := by
  intro _ _
  constructor
  · intro hR
    by_contra hnot
    have hnot' : Theory.RCF ⊨ᵇ σ.not :=
      (isComplete_rcfTheory.models_not_iff σ).mpr hnot
    have hR_not : ℝ ⊨ σ.not := by
      rw [Theory.models_sentence_iff] at hnot'
      exact hnot' (Theory.ModelType.of Theory.RCF ℝ)
    exact (Sentence.realize_not ℝ).mp hR_not hR
  · intro hmod
    rw [Theory.models_sentence_iff] at hmod
    exact hmod (Theory.ModelType.of Theory.RCF ℝ)

private lemma rcf_realize_iff_models (R : Type w)
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    [CompatibleRing R] [Language.order.Structure R]
    [(Language.ring.sum Language.order).OrderedStructure R]
    (σ : (Language.ring.sum Language.order).Sentence) :
    R ⊨ σ ↔ Theory.RCF ⊨ᵇ σ := by
  let _ := compatibleRingOfRing ℝ
  let _ := Language.orderStructure ℝ
  have hee := elementarilyEquivalent_real_of_rcf R
  rw [elementarilyEquivalent_iff] at hee
  exact (hee σ).trans (rcf_real_realize_iff_models σ)

/-- **Tarski's decidability theorem for real closed ordered fields**: for any real closed ordered
field `R`, the set of Gödel codes of first-order sentences in
`Language.ring.sum Language.order` true in `R` is computable. -/
theorem computablePred_realize_code_rcf (R : Type w)
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    [CompatibleRing R] [Language.order.Structure R]
    [(Language.ring.sum Language.order).OrderedStructure R] :
    ComputablePred fun c : ℕ ↦
      ∃ σ : (Language.ring.sum Language.order).Sentence, R ⊨ σ ∧ encodeSentence σ = c := by
  refine isDecidable_rcfTheory.of_eq fun c ↦ ?_
  simp only [Theory.consequenceCodes_iff]
  exact exists_congr fun σ ↦ and_congr_left fun _ ↦ (rcf_realize_iff_models R σ).symm

/-- **Tarski's decidability theorem for `(ℝ, +, *, -, 0, 1, ≤)`**: the set of Gödel codes of
first-order ordered-ring sentences true in `ℝ` is computable. -/
theorem computablePred_realize_code_real_rcf :
    let _ := compatibleRingOfRing ℝ
    let _ := Language.orderStructure ℝ
    ComputablePred fun c : ℕ ↦
      ∃ σ : (Language.ring.sum Language.order).Sentence, ℝ ⊨ σ ∧ encodeSentence σ = c := by
  intro _ _
  exact computablePred_realize_code_rcf ℝ

/-- Along any computably encoded family `f : α → (Language.ring.sum Language.order).Sentence`,
satisfaction `R ⊨ f a` in a real closed ordered field `R` is decidable (`ComputablePred`). -/
theorem computablePred_realize_of_encode {α : Type*} [Primcodable α] (R : Type w)
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    [CompatibleRing R] [Language.order.Structure R]
    [(Language.ring.sum Language.order).OrderedStructure R]
    {f : α → (Language.ring.sum Language.order).Sentence}
    (hf : Computable fun a ↦ encodeSentence (f a)) :
    ComputablePred fun a ↦ R ⊨ f a := by
  have hdec : ComputablePred Theory.RCF.consequenceCodes := isDecidable_rcfTheory
  obtain ⟨g, hg_comp, hg_eq⟩ := ComputablePred.computable_iff.mp hdec
  refine (ComputablePred.computable_iff.mpr
    ⟨fun a ↦ g (encodeSentence (f a)), hg_comp.comp hf, rfl⟩).of_eq fun a ↦ ?_
  have ha : Theory.RCF.consequenceCodes (encodeSentence (f a)) ↔
      (g (encodeSentence (f a)) : Prop) := by
    simp only [hg_eq]
  rw [← ha, Theory.consequenceCodes_encodeSentence_iff, rcf_realize_iff_models R (f a)]

/-- Along any computably encoded family `f : α → (Language.ring.sum Language.order).Sentence`,
first-order truth `ℝ ⊨ f a` in `(ℝ, +, *, -, 0, 1, ≤)` is decidable (`ComputablePred`). -/
theorem computablePred_realize_real_of_encode {α : Type*} [Primcodable α]
    {f : α → (Language.ring.sum Language.order).Sentence}
    (hf : Computable fun a ↦ encodeSentence (f a)) :
    let _ := compatibleRingOfRing ℝ
    let _ := Language.orderStructure ℝ
    ComputablePred fun a ↦ ℝ ⊨ f a := by
  intro _ _
  exact computablePred_realize_of_encode ℝ hf

/-! ### 6. Positive and Negative Separating Sentence Witnesses -/

private lemma rcf_sum_elim_snoc_finZero {α : Type*} (v : Empty → α) (w : Fin 0 → α) (x : α) :
    Sum.elim v (Fin.snoc w x) = Sum.elim Empty.elim ![x] := by
  ext y
  rcases y with e | i
  · exact e.elim
  · fin_cases i; rfl

/-- The ordered-ring sentence `∃ x, x * x = 1 + 1`. -/
def existsSqEqTwoOrderSentence : (Language.ring.sum Language.order).Sentence :=
  ∃' (orderedRingMulTerm (orderedRingVarTerm 0) (orderedRingVarTerm 0) ='
    orderedRingAddTerm orderedRingOneTerm orderedRingOneTerm)

/-- Definitional formula for `existsSqEqTwoOrderSentence`. -/
theorem existsSqEqTwoOrderSentence_def :
    existsSqEqTwoOrderSentence =
      ∃' (orderedRingMulTerm (orderedRingVarTerm 0) (orderedRingVarTerm 0) ='
        orderedRingAddTerm orderedRingOneTerm orderedRingOneTerm) := by
  rfl

/-- `ℝ` satisfies `∃ x, x * x = 1 + 1` (witnessed by `√2`). -/
theorem real_realize_existsSqEqTwoOrderSentence :
    let _ := compatibleRingOfRing ℝ
    let _ := Language.orderStructure ℝ
    ℝ ⊨ existsSqEqTwoOrderSentence := by
  intro _ _
  rw [existsSqEqTwoOrderSentence_def]
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_bdEqual]
  refine ⟨Real.sqrt 2, ?_⟩
  rw [rcf_sum_elim_snoc_finZero]
  simp only [realize_orderedRingMulTerm, realize_orderedRingVarTerm, realize_orderedRingAddTerm,
    realize_orderedRingOneTerm, Matrix.cons_val_zero]
  nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- The Gödel code of `existsSqEqTwoOrderSentence` belongs to `Theory.RCF.consequenceCodes`. -/
theorem consequenceCodes_rcf_existsSqEqTwoOrderSentence :
    Theory.RCF.consequenceCodes (encodeSentence existsSqEqTwoOrderSentence) := by
  let _ := compatibleRingOfRing ℝ
  let _ := Language.orderStructure ℝ
  rw [Theory.consequenceCodes_encodeSentence_iff]
  exact (rcf_real_realize_iff_models existsSqEqTwoOrderSentence).mp
    real_realize_existsSqEqTwoOrderSentence

/-- The ordered-ring sentence `∃ x, x * x + 1 = 0`. -/
def existsSqAddOneEqZeroOrderSentence : (Language.ring.sum Language.order).Sentence :=
  ∃' (orderedRingAddTerm
    (orderedRingMulTerm (orderedRingVarTerm 0) (orderedRingVarTerm 0))
    orderedRingOneTerm =' orderedRingZeroTerm)

/-- Definitional formula for `existsSqAddOneEqZeroOrderSentence`. -/
theorem existsSqAddOneEqZeroOrderSentence_def :
    existsSqAddOneEqZeroOrderSentence =
      ∃' (orderedRingAddTerm
        (orderedRingMulTerm (orderedRingVarTerm 0) (orderedRingVarTerm 0))
        orderedRingOneTerm =' orderedRingZeroTerm) := by
  rfl

/-- `ℝ` refutes `∃ x, x * x + 1 = 0`. -/
theorem not_real_realize_existsSqAddOneEqZeroOrderSentence :
    let _ := compatibleRingOfRing ℝ
    let _ := Language.orderStructure ℝ
    ¬ ℝ ⊨ existsSqAddOneEqZeroOrderSentence := by
  intro _ _
  rw [existsSqAddOneEqZeroOrderSentence_def]
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_bdEqual]
  rintro ⟨x, hx⟩
  rw [rcf_sum_elim_snoc_finZero] at hx
  simp only [realize_orderedRingAddTerm, realize_orderedRingMulTerm, realize_orderedRingVarTerm,
    realize_orderedRingOneTerm, realize_orderedRingZeroTerm, Matrix.cons_val_zero] at hx
  nlinarith

/-- The Gödel code of `existsSqAddOneEqZeroOrderSentence` does not belong to
`Theory.RCF.consequenceCodes`. -/
theorem not_consequenceCodes_rcf_existsSqAddOneEqZeroOrderSentence :
    ¬ Theory.RCF.consequenceCodes (encodeSentence existsSqAddOneEqZeroOrderSentence) := by
  let _ := compatibleRingOfRing ℝ
  let _ := Language.orderStructure ℝ
  rw [Theory.consequenceCodes_encodeSentence_iff]
  exact (rcf_real_realize_iff_models existsSqAddOneEqZeroOrderSentence).not.mp
    not_real_realize_existsSqAddOneEqZeroOrderSentence

end OrderedRing

end FirstOrder
