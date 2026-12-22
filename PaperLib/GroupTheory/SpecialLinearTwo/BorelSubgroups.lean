/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.SpecialLinearTwo.CharTwoSubgroups
public import PaperLib.GroupTheory.SpecialLinearTwo.Subgroups
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Projective
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

import PaperLib.GroupTheory.SpecialLinearTwo.Burnside
import PaperLib.GroupTheory.SpecialLinearTwo.ParabolicSubfield
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.IndexNormal
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.Algebra.CharP.Two

/-!
# Borel Subgroup Structure, `PGL(2, k)` Order, and Uniform `p`-Elements in `PSL(2, k)`

This module establishes the characteristic-uniform Borel and `p`-element foundations for
`PSL(2, k)` and `PGL(2, k)` over finite fields `k` of arbitrary prime characteristic `p`
(both `p = 2` and odd `p`):

1. **Order and field-homomorphism injectivity for `PGL(2, k)`**:
   `Nat.card PGL(2, k) = Nat.card k * (Nat.card k ^ 2 - 1)` for finite fields `k`, and
   `Matrix.ProjGenLinGroup.map (n := Fin 2) f` is injective for any field homomorphism `f`.
2. **Borel subgroup structure of `PSL(2, k)`**: the point stabilizer
   `K = MulAction.stabilizer PSL(2, k) ∞` has order `p ^ s * (p ^ s - 1) / d`
   (`d = Nat.gcd 2 (p - 1)`), with a normal elementary abelian Sylow `p`-subgroup `Q` of exponent
   `p` and cyclic quotient `K ⧸ Q` of order `(p ^ s - 1) / d`.
3. **Uniform prime-characteristic `p`-element geometry**: over a finite field `k` of prime
   characteristic `p`, every nontrivial element `g ∈ PSL(2, k)` with `g ^ p = 1` fixes a unique
   point of `OnePoint k` (and is a nonzero upper translation if it fixes `∞`), every `p`-subgroup
   conjugates into `upperUnipotent k`, and over `AlgebraicClosure k` a nontrivial element of
   `PSL(2, k)` fixes `1` point if `g ^ p = 1` and `2` points otherwise.

## Main declarations

* `Matrix.ProjGenLinGroup.natCard_fin_two`, `Matrix.ProjGenLinGroup.map_injective_of_field`.
* `Matrix.ProjectiveSpecialLinearGroup.borel_structure`.
* `Matrix.ProjectiveSpecialLinearGroup.exists_upperRightHom_of_pow_char_eq_one`,
  `Matrix.ProjectiveSpecialLinearGroup.existsUnique_fixedPoint_of_pow_char_eq_one`,
  `Matrix.ProjectiveSpecialLinearGroup.exists_conj_le_upperUnipotent_of_isPGroup_anyChar`,
  `Matrix.ProjectiveSpecialLinearGroup.natCard_fixedBy_algClosure_of_charP`.

## References

* Barbara Maenhaut, Jeremy Mitchell, Anna Puskas, *An Infinite Family of Connected
  1-Factorisations of Complete 3-Uniform Hypergraphs*, arXiv:2307.13196 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open scoped MatrixGroups
open OnePoint

private noncomputable def mulEquivRangeOfInjective {A B : Type*} [Group A] [Group B]
    (f : A →* B) (hf : Function.Injective f) : A ≃* f.range :=
  MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩

/-! ### 1. Cardinality and field-homomorphism injectivity for `PGL(2, k)` -/

namespace Matrix.ProjGenLinGroup

section OrderAndInjectivity

/-- Exact order of `PGL(2, k)` over any finite field `k`:
`Nat.card PGL(2, k) = Nat.card k * (Nat.card k ^ 2 - 1)`. -/
theorem natCard_fin_two (k : Type*) [Field k] [Finite k] :
    Nat.card PGL(2, k) = Nat.card k * (Nat.card k ^ 2 - 1) := by
  have hsc_inj : Function.Injective (Matrix.GeneralLinearGroup.scalar (Fin 2) (R := k)) := by
    intro u v huv
    apply Units.ext
    have h00 := congrArg (fun M : GL (Fin 2) k ↦ (M : Matrix (Fin 2) (Fin 2) k) 0 0) huv
    simpa [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply] using h00
  have hcent_card : Nat.card (Subgroup.center (GL (Fin 2) k)) = Nat.card kˣ := by
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
    exact (Nat.card_congr
      (mulEquivRangeOfInjective (Matrix.GeneralLinearGroup.scalar (Fin 2) (R := k))
        hsc_inj).toEquiv).symm
  have hlag := Subgroup.card_mul_index (Subgroup.center (GL (Fin 2) k))
  rw [hcent_card, Subgroup.index_eq_card] at hlag
  change Nat.card kˣ * Nat.card PGL(2, k) = Nat.card (GL (Fin 2) k) at hlag
  have hgl := Matrix.card_SL_mul_card_units (n := Fin 2) (R := k)
  rw [mul_comm] at hlag
  have hcard_eq : Nat.card PGL(2, k) = Nat.card SL(2, k) :=
    Nat.eq_of_mul_eq_mul_right Nat.card_pos (hlag.trans hgl.symm)
  exact hcard_eq.trans (Matrix.SpecialLinearGroup.natCard_fin_two k)

/-- For any ring homomorphism `f : F₁ →+* F₂` between fields, the induced homomorphism
`Matrix.ProjGenLinGroup.map (n := Fin 2) f : PGL(2, F₁) →* PGL(2, F₂)` is injective. -/
theorem map_injective_of_field {F₁ F₂ : Type*} [Field F₁] [Field F₂] (f : F₁ →+* F₂) :
    Function.Injective (Matrix.ProjGenLinGroup.map (n := Fin 2) f) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  rw [Matrix.ProjGenLinGroup.map_mk, Matrix.ProjGenLinGroup.mk_eq_one,
    Matrix.GeneralLinearGroup.center_eq_range_scalar, MonoidHom.mem_range] at hg
  obtain ⟨u, hu⟩ := hg
  have hentry : ∀ i j : Fin 2, f ((A : Matrix (Fin 2) (Fin 2) F₁) i j) =
      if i = j then (u : F₂) else 0 := fun i j ↦ by
    have h := congrArg (fun M : GL (Fin 2) F₂ ↦ (M : Matrix (Fin 2) (Fin 2) F₂) i j) hu.symm
    simpa [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      Matrix.GeneralLinearGroup.map_apply, Matrix.diagonal_apply] using h
  have h00_ne : (A : Matrix (Fin 2) (Fin 2) F₁) 0 0 ≠ 0 := fun h0 ↦ by
    have h := hentry 0 0
    simp only [h0, map_zero, ↓reduceIte] at h
    exact u.ne_zero h.symm
  let v : F₁ˣ := Units.mk0 ((A : Matrix (Fin 2) (Fin 2) F₁) 0 0) h00_ne
  rw [Matrix.ProjGenLinGroup.mk_eq_one, Matrix.GeneralLinearGroup.center_eq_range_scalar,
    MonoidHom.mem_range]
  refine ⟨v, Units.ext ?_⟩
  ext i j
  apply f.injective
  have hv0 : f (v : F₁) = (u : F₂) := by simpa [v] using hentry 0 0
  rw [hentry i j, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply]
  split_ifs with hij
  · exact hv0
  · exact map_zero f

end OrderAndInjectivity

end Matrix.ProjGenLinGroup

/-! ### 2. Borel subgroup structure and uniform `p`-element geometry in `PSL(2, k)` -/

namespace Matrix.ProjectiveSpecialLinearGroup

section BorelAndPElements

private lemma nat_gcd_two_pred_prime {p : ℕ} [hp : Fact p.Prime] :
    (p = 2 ∧ Nat.gcd 2 (p - 1) = 1) ∨ (p ≠ 2 ∧ 3 ≤ p ∧ Odd p ∧ Nat.gcd 2 (p - 1) = 2) := by
  rcases eq_or_ne p 2 with rfl | hp2
  · exact Or.inl ⟨rfl, by decide⟩
  · have hodd : Odd p := Nat.odd_iff.mpr (hp.out.eq_two_or_odd.resolve_left hp2)
    have ⟨r, hr⟩ := hodd
    have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
    exact Or.inr ⟨hp2, hp3, hodd, Nat.gcd_eq_left ⟨r, by omega⟩⟩

private noncomputable def borelDiagSqHom (k : Type*) [Field k] [DecidableEq k] :
    MulAction.stabilizer PSL(2, k) (∞ : OnePoint k) →* kˣ where
  toFun g :=
    Quotient.liftOn' g.val
      (fun M : SL(2, k) ↦ if h : (M : Matrix (Fin 2) (Fin 2) k) 0 0 = 0 then 1
        else Units.mk0 ((M : Matrix (Fin 2) (Fin 2) k) 0 0 ^ 2) (pow_ne_zero 2 h))
      fun M₁ M₂ hEq ↦ by
        rcases mk_eq_mk_iff.mp (QuotientGroup.eq.mpr (QuotientGroup.leftRel_apply.mp hEq))
          with rfl | rfl
        · rfl
        · simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, neg_eq_zero, even_two,
            Even.neg_pow]
  map_one' := by
    change (if h : ((1 : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) 0 0 = 0 then 1
      else Units.mk0 _ (pow_ne_zero 2 h)) = 1
    simp
  map_mul' g₁ g₂ := by
    obtain ⟨M₁, hM₁⟩ := QuotientGroup.mk_surjective g₁.val
    obtain ⟨M₂, hM₂⟩ := QuotientGroup.mk_surjective g₂.val
    have hc₁ : (M₁ : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 :=
      (mk_smul_infty_eq_infty_iff M₁).mp (hM₁.symm ▸ g₁.property)
    have hc₂ : (M₂ : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 :=
      (mk_smul_infty_eq_infty_iff M₂).mp (hM₂.symm ▸ g₂.property)
    have ha₁ : (M₁ : Matrix (Fin 2) (Fin 2) k) 0 0 ≠ 0 := by
      have hd := M₁.det_coe; rw [Matrix.det_fin_two, hc₁, mul_zero, sub_zero] at hd
      exact left_ne_zero_of_mul_eq_one hd
    have ha₂ : (M₂ : Matrix (Fin 2) (Fin 2) k) 0 0 ≠ 0 := by
      have hd := M₂.det_coe; rw [Matrix.det_fin_two, hc₂, mul_zero, sub_zero] at hd
      exact left_ne_zero_of_mul_eq_one hd
    have hmul_eq : g₁.val * g₂.val = ((M₁ * M₂ : SL(2, k)) : PSL(2, k)) := by
      rw [QuotientGroup.mk_mul, hM₁, hM₂]
    have ha₁₂ : ((M₁ * M₂ : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) 0 0 =
        (M₁ : Matrix (Fin 2) (Fin 2) k) 0 0 * (M₂ : Matrix (Fin 2) (Fin 2) k) 0 0 := by
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hc₂]
    have ha₁₂_ne : ((M₁ * M₂ : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) 0 0 ≠ 0 :=
      ha₁₂ ▸ mul_ne_zero ha₁ ha₂
    change Quotient.liftOn' (g₁.val * g₂.val) _ _ =
      Quotient.liftOn' g₁.val _ _ * Quotient.liftOn' g₂.val _ _
    rw [hmul_eq, ← hM₁, ← hM₂]
    simp only [Quotient.liftOn'_mk'', ha₁₂_ne, ha₁, ha₂, ↓reduceDIte]
    apply Units.ext; simp [ha₁₂, mul_pow]

private lemma mem_ker_borelDiagSqHom_iff {k : Type*} [Field k] [DecidableEq k]
    {g : MulAction.stabilizer PSL(2, k) (∞ : OnePoint k)} :
    g ∈ (borelDiagSqHom k).ker ↔ ∃ x : k, g.val = upperRightHom x := by
  rw [MonoidHom.mem_ker]
  obtain ⟨M, hM⟩ := QuotientGroup.mk_surjective g.val
  have hc : (M : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 :=
    (mk_smul_infty_eq_infty_iff M).mp (hM.symm ▸ g.property)
  have hdet : (M : Matrix (Fin 2) (Fin 2) k) 0 0 * (M : Matrix (Fin 2) (Fin 2) k) 1 1 = 1 := by
    have hd := M.det_coe; rwa [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hd
  have ha : (M : Matrix (Fin 2) (Fin 2) k) 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  constructor
  · intro hg
    change Quotient.liftOn' g.val _ _ = 1 at hg
    rw [← hM, Quotient.liftOn'_mk''] at hg
    simp only [ha, ↓reduceDIte] at hg
    have hsq : (M : Matrix (Fin 2) (Fin 2) k) 0 0 ^ 2 = 1 := congrArg Units.val hg
    have hd : (M : Matrix (Fin 2) (Fin 2) k) 0 0 = (M : Matrix (Fin 2) (Fin 2) k) 1 1 := by
      rcases sq_eq_one_iff.mp hsq with h1 | hneg
      · rw [h1] at hdet ⊢; simpa using hdet.symm
      · rw [hneg] at hdet ⊢; linear_combination hdet
    exact ⟨_, hM.symm.trans (mk_eq_upperRightHom M hc hd)⟩
  · rintro ⟨x, hx⟩
    rw [upperRightHom_apply] at hx
    have hMx := hM.trans hx
    change Quotient.liftOn' g.val _ _ = 1
    rw [← hM, hMx, Quotient.liftOn'_mk'']
    simp [Matrix.SpecialLinearGroup.transvection_coe]

/-- **Borel subgroup structure of `PSL(2, k)`.** Over any finite field `k` of cardinality `p ^ s`
and prime characteristic `p`, the point stabilizer `K = MulAction.stabilizer PSL(2, k) ∞` has order
`p ^ s * (p ^ s - 1) / d` (`d = Nat.gcd 2 (p - 1)`) and admits a normal elementary abelian Sylow
`p`-subgroup `Q` of exponent `p` with cyclic quotient `K ⧸ Q` of order `(p ^ s - 1) / d`. -/
theorem borel_structure {k : Type*} [Field k] [Finite k] [DecidableEq k]
    (p s : ℕ) [hp : Fact p.Prime] [CharP k p] (hcard : Nat.card k = p ^ s) :
    let K := MulAction.stabilizer PSL(2, k) (∞ : OnePoint k)
    let d := Nat.gcd 2 (p - 1)
    ∃ Q : Sylow p K,
      Nat.card K = p ^ s * (p ^ s - 1) / d ∧
      (Q : Subgroup K).Normal ∧
      IsMulCommutative Q ∧
      (∀ x : Q, x ^ p = 1) ∧
      (∀ [(Q : Subgroup K).Normal], IsCyclic (K ⧸ (Q : Subgroup K))) ∧
      Nat.card (K ⧸ (Q : Subgroup K)) = (p ^ s - 1) / d := by
  intro K d
  classical
  let _ : Fintype k := Fintype.ofFinite k
  have hk_gt1 : 1 < Nat.card k := Finite.one_lt_card
  have hs_pos : 0 < s := by
    by_contra hs0
    have hs_eq : s = 0 := by omega
    rw [hs_eq, pow_zero] at hcard; omega
  have hps_ge2 : 2 ≤ p ^ s := by omega
  have hps_pos : 0 < p ^ s := by omega
  have hd_dvd : d ∣ p ^ s - 1 := by
    rcases nat_gcd_two_pred_prime (p := p) with ⟨_, hd1⟩ | ⟨_, _, hodd, hd2⟩
    · rw [show d = 1 from hd1]; exact one_dvd _
    · rw [show d = 2 from hd2]
      obtain ⟨u, hu⟩ := Odd.pow hodd (n := s)
      exact ⟨u, by omega⟩
  have hmul_div : p ^ s * (p ^ s - 1) / d = p ^ s * ((p ^ s - 1) / d) :=
    Nat.mul_div_assoc (p ^ s) hd_dvd
  have hK_card : Nat.card K = p ^ s * (p ^ s - 1) / d := by
    have horb_univ : MulAction.orbit PSL(2, k) (∞ : OnePoint k) = Set.univ :=
      MulAction.orbit_eq_univ PSL(2, k) (∞ : OnePoint k)
    have horb_card : Nat.card (MulAction.orbit PSL(2, k) (∞ : OnePoint k)) = p ^ s + 1 := by
      rw [horb_univ, Nat.card_coe_set_eq, Set.ncard_univ,
        show Nat.card (OnePoint k) = Nat.card (Option k) from rfl,
        Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card, hcard]
    have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group PSL(2, k) (∞ : OnePoint k)
    rw [← Nat.card_eq_fintype_card (α := MulAction.orbit PSL(2, k) (∞ : OnePoint k)),
      ← Nat.card_eq_fintype_card (α := K), ← Nat.card_eq_fintype_card (α := PSL(2, k)),
      horb_card] at hos
    have hsq_fac : (p ^ s) ^ 2 - 1 = (p ^ s + 1) * (p ^ s - 1) := by
      have h1 : 1 ≤ (p ^ s) ^ 2 := Nat.one_le_pow 2 (p ^ s) hps_pos
      zify [h1, (by omega : 1 ≤ p ^ s)]; ring
    rcases nat_gcd_two_pred_prime (p := p) with ⟨rfl, hd1⟩ | ⟨hp2, hp3, hodd, hd2⟩
    · have hpsl : Nat.card PSL(2, k) = 2 ^ s * ((2 ^ s) ^ 2 - 1) := by
        rw [natCard_fin_two_of_charTwo k, hcard]
      rw [hpsl, hsq_fac] at hos
      have hprod : (2 ^ s + 1) * Nat.card K = (2 ^ s + 1) * (2 ^ s * (2 ^ s - 1)) := by
        calc (2 ^ s + 1) * Nat.card K = 2 ^ s * ((2 ^ s + 1) * (2 ^ s - 1)) := hos
          _ = (2 ^ s + 1) * (2 ^ s * (2 ^ s - 1)) := by ring
      rw [show d = 1 from hd1, Nat.div_one]
      exact Nat.eq_of_mul_eq_mul_left (by omega) hprod
    · have _ : NeZero (2 : k) := ⟨fun h2 ↦ by
        have hdvd := (CharP.cast_eq_zero_iff k p 2).mp (by simpa using h2)
        have hle := Nat.le_of_dvd zero_lt_two hdvd
        omega⟩
      have hpsl : Nat.card PSL(2, k) = p ^ s * ((p ^ s) ^ 2 - 1) / 2 := by
        rw [natCard_fin_two_of_two_ne_zero k, hcard]
      rw [hpsl, hsq_fac] at hos
      obtain ⟨r, hr⟩ := hd_dvd
      have hd2' : d = 2 := hd2
      rw [hd2'] at hr
      have hdiv2 : p ^ s * ((p ^ s + 1) * (p ^ s - 1)) / 2 = (p ^ s + 1) * (p ^ s * r) := by
        rw [hr]
        have hrew : p ^ s * ((p ^ s + 1) * (2 * r)) = ((p ^ s + 1) * (p ^ s * r)) * 2 := by ring
        rw [hrew, Nat.mul_div_cancel _ zero_lt_two]
      rw [hdiv2] at hos
      have hK_eq : Nat.card K = p ^ s * r := Nat.eq_of_mul_eq_mul_left (by omega) hos
      rw [hK_eq, hd2', hr]
      have hrew : p ^ s * (2 * r) = (p ^ s * r) * 2 := by ring
      rw [hrew, Nat.mul_div_cancel _ zero_lt_two]
  let β := borelDiagSqHom k
  let U : Subgroup K := β.ker
  have hU_card : Nat.card U = p ^ s := by
    let e : k ≃ U := Equiv.ofBijective
      (fun x : k ↦ ⟨⟨upperRightHom x, upperRightHom_smul_infty x⟩,
        mem_ker_borelDiagSqHom_iff.mpr ⟨x, rfl⟩⟩)
      ⟨fun x y h ↦ upperRightHom_injective (congrArg (fun z : U ↦ z.val.val) h),
       fun ⟨g, hg⟩ ↦ by
        obtain ⟨x, hx⟩ := mem_ker_borelDiagSqHom_iff.mp hg
        exact ⟨x, Subtype.ext (Subtype.ext hx.symm)⟩⟩
    exact (Nat.card_congr e).symm.trans hcard
  have hquot_pos : 0 < (p ^ s - 1) / d := by
    obtain ⟨r, hr⟩ := hd_dvd
    have hd_pos : 0 < d := by
      rcases nat_gcd_two_pred_prime (p := p) with ⟨_, hd1⟩ | ⟨_, _, _, hd2⟩ <;> omega
    have hr_pos : 0 < r := by
      by_contra hr0; have : r = 0 := by omega
      rw [this, mul_zero] at hr; omega
    rw [hr, Nat.mul_div_cancel_left _ hd_pos]; exact hr_pos
  have hnot_dvd : ¬ p ∣ (p ^ s - 1) / d := by
    intro hpdvd
    have hp_sub : p ∣ p ^ s - 1 := dvd_trans hpdvd (Nat.div_dvd_of_dvd hd_dvd)
    have hp_pow : p ∣ p ^ s := dvd_pow_self p hs_pos.ne'
    have hp_1 : p ∣ 1 := by
      have h1 : p ^ s - (p ^ s - 1) = 1 := Nat.sub_sub_self (by omega)
      rw [← h1]; exact Nat.dvd_sub hp_pow hp_sub
    exact hp.out.not_dvd_one hp_1
  have hfact : (Nat.card K).factorization p = s := by
    rw [hK_card, hmul_div,
      Nat.factorization_mul (pow_ne_zero s hp.out.ne_zero) hquot_pos.ne',
      add_apply, hp.out.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hnot_dvd, add_zero]
  let Q : Sylow p K := Sylow.ofCard U (by rw [hU_card, hfact])
  have hQ_eq : (Q : Subgroup K) = U := rfl
  have hQ_comm : IsMulCommutative Q := by
    refine ⟨⟨fun a b ↦ ?_⟩⟩
    obtain ⟨x, hx⟩ := mem_ker_borelDiagSqHom_iff.mp a.property
    obtain ⟨y, hy⟩ := mem_ker_borelDiagSqHom_iff.mp b.property
    apply Subtype.ext; apply Subtype.ext
    change a.val.val * b.val.val = b.val.val * a.val.val
    rw [hx, hy, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, add_comm]
  have hQ_exp : ∀ x : Q, x ^ p = 1 := fun x ↦ by
    obtain ⟨c, hc⟩ := mem_ker_borelDiagSqHom_iff.mp x.property
    apply Subtype.ext; apply Subtype.ext
    change x.val.val ^ p = 1
    rw [hc, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, CharP.cast_eq_zero k p, zero_mul,
      AddChar.map_zero_eq_one]
  have hquot_cyc : ∀ [(Q : Subgroup K).Normal], IsCyclic (K ⧸ (Q : Subgroup K)) := by
    intro _
    have hquot_equiv : (K ⧸ (Q : Subgroup K)) ≃* β.range :=
      QuotientGroup.quotientKerEquivRange β
    have _ : Finite β.range := Finite.of_equiv _ hquot_equiv.toEquiv
    exact hquot_equiv.isCyclic.mpr inferInstance
  have hquot_card : Nat.card (K ⧸ (Q : Subgroup K)) = (p ^ s - 1) / d := by
    have hm := Subgroup.card_mul_index (Q : Subgroup K)
    rw [hQ_eq, hU_card, Subgroup.index_eq_card, hK_card, hmul_div] at hm
    exact Nat.eq_of_mul_eq_mul_left hps_pos hm
  exact ⟨Q, hK_card, β.normal_ker, hQ_comm, hQ_exp, hquot_cyc, hquot_card⟩

/-- Over any field `k` of prime characteristic `p`, every nontrivial element `g ∈ PSL(2, k)`
satisfying `g ^ p = 1` and fixing `∞ : OnePoint k` is a nonzero upper translation
`upperRightHom c` (`c ≠ 0`). -/
theorem exists_upperRightHom_of_pow_char_eq_one {k : Type*} [Field k] [DecidableEq k]
    (p : ℕ) [hp : Fact p.Prime] [CharP k p] {g : PSL(2, k)} (hg1 : g ≠ 1) (hgp : g ^ p = 1)
    (hinf : g • (∞ : OnePoint k) = ∞) :
    ∃ c : k, c ≠ 0 ∧ g = upperRightHom c := by
  rcases nat_gcd_two_pred_prime (p := p) with ⟨rfl, _⟩ | ⟨_, hp3, _, _⟩
  · exact exists_eq_upperRightHom_of_sq_eq_one_smul_infty hg1 hgp hinf
  · have _ : NeZero (2 : k) := ⟨fun h2 ↦ by
      have hdvd := (CharP.cast_eq_zero_iff k p 2).mp (by simpa using h2)
      have hle := Nat.le_of_dvd zero_lt_two hdvd; omega⟩
    have hpar : IsParabolic g :=
      isParabolic_of_pow_char_pow_eq_one p hg1 (n := 1) (by simpa using hgp)
    exact (isParabolic_iff_exists_eq_upperRightHom hinf).mp hpar

/-- Over any finite field `k` of prime characteristic `p`, every nontrivial element `g ∈ PSL(2, k)`
satisfying `g ^ p = 1` fixes a unique point of `OnePoint k`. -/
theorem existsUnique_fixedPoint_of_pow_char_eq_one {k : Type*} [Field k] [Finite k]
    [DecidableEq k] (p : ℕ) [hp : Fact p.Prime] [CharP k p] {g : PSL(2, k)}
    (hg1 : g ≠ 1) (hgp : g ^ p = 1) :
    ∃! x : OnePoint k, g • x = x := by
  rcases nat_gcd_two_pred_prime (p := p) with ⟨rfl, _⟩ | ⟨_, hp3, _, _⟩
  · exact existsUnique_smul_eq_self_of_sq_eq_one_charTwo hg1 hgp
  · have _ : NeZero (2 : k) := ⟨fun h2 ↦ by
      have hdvd := (CharP.cast_eq_zero_iff k p 2).mp (by simpa using h2)
      have hle := Nat.le_of_dvd zero_lt_two hdvd; omega⟩
    have hpar : IsParabolic g :=
      isParabolic_of_pow_char_pow_eq_one p hg1 (n := 1) (by simpa using hgp)
    exact ⟨parabolicFixedPoint g, hpar.smul_parabolicFixedPoint,
      fun y hy ↦ hpar.smul_eq_self_iff.mp hy⟩

/-- Over any finite field `k` of prime characteristic `p` (both `p = 2` and odd `p`), every
`p`-subgroup `P ≤ PSL(2, k)` is conjugate in `PSL(2, k)` into `upperUnipotent k`. -/
theorem exists_conj_le_upperUnipotent_of_isPGroup_anyChar {k : Type*} [Field k] [Finite k]
    (p : ℕ) [hp : Fact p.Prime] [CharP k p] {P : Subgroup PSL(2, k)} (hP : IsPGroup p P) :
    ∃ σ : PSL(2, k), P.map (MulAut.conj σ⁻¹).toMonoidHom ≤ upperUnipotent k := by
  rcases nat_gcd_two_pred_prime (p := p) with ⟨rfl, _⟩ | ⟨_, hp3, _, _⟩
  · exact exists_conj_le_upperUnipotent_of_isPGroup_charTwo hP
  · have _ : NeZero (2 : k) := ⟨fun h2 ↦ by
      have hdvd := (CharP.cast_eq_zero_iff k p 2).mp (by simpa using h2)
      have hle := Nat.le_of_dvd zero_lt_two hdvd; omega⟩
    exact exists_conj_le_upperUnipotent_of_isPGroup p hP

/-- Over a field `k` of prime characteristic `p` (both `p = 2` and odd `p`), any nontrivial element
`g ∈ PSL(2, k)` fixes `1` point of `OnePoint (AlgebraicClosure k)` if `g ^ p = 1`, and `2` points
if `g ^ p ≠ 1`. -/
theorem natCard_fixedBy_algClosure_of_charP {k : Type*} [Field k]
    [DecidableEq (AlgebraicClosure k)] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    {g : PSL(2, k)} (hg1 : g ≠ 1) :
    let ιPSL := TauCeti.SpecialLinear.projectiveMap 2 (algebraMap k (AlgebraicClosure k))
    (g ^ p = 1 → Nat.card (MulAction.fixedBy (OnePoint (AlgebraicClosure k)) (ιPSL g)) = 1) ∧
    (g ^ p ≠ 1 → Nat.card (MulAction.fixedBy (OnePoint (AlgebraicClosure k)) (ιPSL g)) = 2) := by
  intro ιPSL
  let L := AlgebraicClosure k
  have hι_inj : Function.Injective ιPSL :=
    Matrix.SpecialLinearGroup.projectiveMap_injective_of_field (algebraMap k L)
  have hι_ne1 : ιPSL g ≠ 1 := fun h ↦ hg1 (hι_inj (h.trans (map_one ιPSL).symm))
  have _ : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  rcases nat_gcd_two_pred_prime (p := p) with ⟨rfl, _⟩ | ⟨_, hp3, _, _⟩
  · have hpair := natCard_fixedBy_charTwo_algClosed (K := L) hι_ne1
    refine ⟨fun hg2 ↦ hpair.1 ?_, fun hg2 ↦ hpair.2 ?_⟩
    · rw [← map_pow, hg2, map_one]
    · intro h2; exact hg2 (hι_inj (by rw [map_pow, map_one]; exact h2))
  · have _ : NeZero (2 : L) := ⟨fun h2 ↦ by
      have hdvd := (CharP.cast_eq_zero_iff L p 2).mp (by simpa using h2)
      have hle := Nat.le_of_dvd zero_lt_two hdvd; omega⟩
    have hpar_iff : IsParabolic (ιPSL g) ↔ g ^ p = 1 := by
      refine ⟨fun hpar ↦ hι_inj ?_, fun hgp ↦ ?_⟩
      · rw [map_pow, map_one]
        exact Matrix.SpecialLinearGroup.orderOf_parabolic_eq_char p hpar
      · exact isParabolic_of_pow_char_pow_eq_one p hι_ne1 (n := 1)
          (by rw [pow_one, ← map_pow, hgp, map_one])
    have hpair := Matrix.SpecialLinearGroup.natCard_fixedBy_eq_one_or_two_algClosed (K := L) hι_ne1
    exact ⟨fun hgp ↦ hpair.1 (hpar_iff.mpr hgp), fun hgp ↦ hpair.2 (mt hpar_iff.mp hgp)⟩

end BorelAndPElements

end Matrix.ProjectiveSpecialLinearGroup

end
