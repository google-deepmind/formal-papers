/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.IsPerfect
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Card
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Maximal Dihedral Sylow $2$-Subgroups of $\mathrm{PGL}_2(\mathbb{F}_7)$

This module establishes unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) that the projective general linear group $\mathrm{PGL}_2(\mathbb{F}_7)$
(`PGL(2, ZMod 7)`) of order $336$ is non-solvable, yet every Sylow $2$-subgroup
$S \in \mathrm{Syl}_2(\mathrm{PGL}_2(\mathbb{F}_7))$ is isomorphic to the dihedral group $D_{16}$
(`DihedralGroup 8`) of even order $16$ and is a nilpotent maximal subgroup of
$\mathrm{PGL}_2(\mathbb{F}_7)$. This witnesses the sharpness of the odd-order hypothesis in
Thompson's odd nilpotent maximal subgroup solvability theorem.

## Main results

- `PaperLib.Matrix.ProjGenLinGroup.natCard_fin_two_zmod_seven`:
  $|\mathrm{PGL}_2(\mathbb{F}_7)| = 336$.
- `PaperLib.Matrix.ProjGenLinGroup.not_isSolvable_fin_two_zmod_seven`:
  $\mathrm{PGL}_2(\mathbb{F}_7)$ is not solvable.
- `PaperLib.Matrix.ProjGenLinGroup.nonempty_mulEquiv_dihedralGroup_eight_of_sylow_two`:
  every Sylow $2$-subgroup $S \in \mathrm{Syl}_2(\mathrm{PGL}_2(\mathbb{F}_7))$ is isomorphic to
  `DihedralGroup 8` ($D_{16}$).
- `PaperLib.Matrix.ProjGenLinGroup.natCard_sylow_two_fin_two_zmod_seven`,
  `PaperLib.Matrix.ProjGenLinGroup.even_natCard_sylow_two_fin_two_zmod_seven`:
  every Sylow $2$-subgroup of $\mathrm{PGL}_2(\mathbb{F}_7)$ has even cardinality $16$.
- `PaperLib.Matrix.ProjGenLinGroup.isNilpotent_sylow_two_fin_two_zmod_seven`:
  every Sylow $2$-subgroup of $\mathrm{PGL}_2(\mathbb{F}_7)$ is nilpotent.
- `PaperLib.Matrix.ProjGenLinGroup.isCoatom_sylow_two_fin_two_zmod_seven`:
  every Sylow $2$-subgroup of $\mathrm{PGL}_2(\mathbb{F}_7)$ is a maximal subgroup (`IsCoatom`).
- `PaperLib.Matrix.ProjGenLinGroup.not_isSolvable_and_forall_sylow_two_isCoatom_fin_two_zmod_seven`:
  combined sharpness witness for Thompson's odd nilpotent maximal subgroup solvability theorem on
  `PGL(2, ZMod 7)`.

## References

- D. Gorenstein, *Finite Groups*, AMS Chelsea Publishing **301**, American Mathematical Society,
  2007 (originally 1968), `ISBN 978-0-8218-4342-0`.
- B. Huppert, *Endliche Gruppen I*, Grundlehren der mathematischen Wissenschaften **134**,
  Springer, 1967, `doi:10.1007/978-3-642-64981-3`.
- J. J. Rotman, *An Introduction to the Theory of Groups*, 4th ed., Graduate Texts in Mathematics
  **148**, Springer, 1995, `doi:10.1007/978-1-4612-4176-8`.
* Jiangtao Shi, Fanjie Xu, Na Li, *On an extension of Shlyk's theorem*, arXiv:2506.02885 (2025)
  (source licensed under CC BY 4.0).

## Tags

projective general linear group, Sylow subgroup, dihedral group, maximal subgroup, Thompson theorem
-/

public section

open Matrix.ProjGenLinGroup
open scoped MatrixGroups Pointwise

namespace PaperLib.Matrix.ProjGenLinGroup

/-! ### 1. Order and non-solvability of $\mathrm{PGL}_2(\mathbb{F}_7)$ -/

private lemma natCard_psl_fin_two_zmod_seven : Nat.card PSL(2, ZMod 7) = 168 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hSL : Nat.card SL(2, ZMod 7) = 336 := by
    rw [_root_.Matrix.card_SL_field, ZMod.card 7, Fin.prod_univ_two]
    decide
  have hne : (-1 : SL(2, ZMod 7)) ≠ 1 := by
    intro h
    have h00 :=
      congrArg (fun g : SL(2, ZMod 7) ↦ (g : _root_.Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 0) h
    revert h00
    decide
  have hZ : Nat.card (Subgroup.center SL(2, ZMod 7)) = 2 :=
    _root_.Matrix.SpecialLinearGroup.card_center_eq_two hne
  have hmul :
      Nat.card PSL(2, ZMod 7) * Nat.card (Subgroup.center SL(2, ZMod 7)) =
        Nat.card SL(2, ZMod 7) :=
    (Subgroup.center SL(2, ZMod 7)).index_mul_card
  rw [hZ, hSL] at hmul
  omega

private lemma isSimpleGroup_psl_fin_two_zmod_seven : IsSimpleGroup PSL(2, ZMod 7) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact _root_.Matrix.ProjectiveSpecialLinearGroup.rank_two_simple
    (by rw [Nat.card_zmod]; decide)

/-- The projective general linear group $\mathrm{PGL}_2(\mathbb{F}_7)$ has order $336$. -/
theorem natCard_fin_two_zmod_seven : Nat.card PGL(2, ZMod 7) = 336 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [TauCeti.natCard_PGL_fin_two (ZMod 7), ZMod.card 7]
  decide

/-- The projective general linear group $\mathrm{PGL}_2(\mathbb{F}_7)$ is not solvable. -/
theorem not_isSolvable_fin_two_zmod_seven : ¬ Group.IsSolvable PGL(2, ZMod 7) := by
  have h2a : (2 : ZMod 7) ≠ 0 := by decide
  have h2b : (2 : ZMod 7) ^ 2 ≠ 1 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  intro hSolv
  have : Group.IsSolvable PSL(2, ZMod 7) :=
    Group.isSolvable_of_isSolvable_injective
      (_root_.Matrix.ProjectiveSpecialLinearGroup.toPGL_injective (n := Fin 2) (R := ZMod 7))
  have : Group.IsPerfect PSL(2, ZMod 7) :=
    ⟨SL2Simple.PSL_commutator_eq_top ⟨(2 : ZMod 7), h2a, h2b⟩⟩
  exact Group.IsPerfect.not_isSolvable PSL(2, ZMod 7) inferInstance

/-! ### 2. Explicit dihedral $D_{16}$ Sylow $2$-subgroup inside $\mathrm{PGL}_2(\mathbb{F}_7)$ -/

private def matR0 : _root_.Matrix (Fin 2) (Fin 2) (ZMod 7) :=
  _root_.Matrix.of ![![1, 3], ![1, 1]]

private def matR0Inv : _root_.Matrix (Fin 2) (Fin 2) (ZMod 7) :=
  _root_.Matrix.of ![![3, 5], ![4, 3]]

private def matS0 : _root_.Matrix (Fin 2) (Fin 2) (ZMod 7) :=
  _root_.Matrix.of ![![1, 0], ![0, 6]]

private lemma mat2_mul_eq {A B C : _root_.Matrix (Fin 2) (Fin 2) (ZMod 7)}
    (h00 : A 0 0 * B 0 0 + A 0 1 * B 1 0 = C 0 0)
    (h01 : A 0 0 * B 0 1 + A 0 1 * B 1 1 = C 0 1)
    (h10 : A 1 0 * B 0 0 + A 1 1 * B 1 0 = C 1 0)
    (h11 : A 1 0 * B 0 1 + A 1 1 * B 1 1 = C 1 1) : A * B = C := by
  ext i j
  rw [_root_.Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> assumption

private def glR0 : GL (Fin 2) (ZMod 7) where
  val := matR0
  inv := matR0Inv
  val_inv := by refine mat2_mul_eq ?_ ?_ ?_ ?_ <;> decide
  inv_val := by refine mat2_mul_eq ?_ ?_ ?_ ?_ <;> decide

private def glS0 : GL (Fin 2) (ZMod 7) where
  val := matS0
  inv := matS0
  val_inv := by refine mat2_mul_eq ?_ ?_ ?_ ?_ <;> decide
  inv_val := by refine mat2_mul_eq ?_ ?_ ?_ ?_ <;> decide

private def unitFive : (ZMod 7)ˣ :=
  ⟨5, 3, by decide, by decide⟩

private def pglR : PGL(2, ZMod 7) :=
  mk glR0

private def pglS : PGL(2, ZMod 7) :=
  mk glS0

private lemma glR0_sq_val :
    ((glR0 ^ 2 : GL (Fin 2) (ZMod 7)) : _root_.Matrix (Fin 2) (Fin 2) (ZMod 7)) =
      _root_.Matrix.of ![![4, 6], ![2, 4]] := by
  rw [sq, _root_.Matrix.GeneralLinearGroup.coe_mul]
  refine mat2_mul_eq ?_ ?_ ?_ ?_ <;> decide

private lemma glR0_pow_four_val :
    ((glR0 ^ 4 : GL (Fin 2) (ZMod 7)) : _root_.Matrix (Fin 2) (Fin 2) (ZMod 7)) =
      _root_.Matrix.of ![![0, 6], ![2, 0]] := by
  rw [show glR0 ^ 4 = glR0 ^ 2 * glR0 ^ 2 by group,
    _root_.Matrix.GeneralLinearGroup.coe_mul, glR0_sq_val]
  refine mat2_mul_eq ?_ ?_ ?_ ?_ <;> decide

private lemma glR0_pow_eight_eq_scalar :
    glR0 ^ 8 = _root_.Matrix.GeneralLinearGroup.scalar (Fin 2) unitFive := by
  apply Units.ext
  rw [show glR0 ^ 8 = glR0 ^ 4 * glR0 ^ 4 by group,
    _root_.Matrix.GeneralLinearGroup.coe_mul, glR0_pow_four_val,
    _root_.Matrix.GeneralLinearGroup.coe_scalar]
  refine mat2_mul_eq ?_ ?_ ?_ ?_ <;> (rw [_root_.Matrix.scalar_apply]; decide)

private lemma pglR_pow_eight : pglR ^ 8 = 1 := by
  rw [pglR, ← map_pow, glR0_pow_eight_eq_scalar, mk_scalar]

private lemma pglR_pow_four_ne_one : pglR ^ 4 ≠ 1 := by
  intro h
  rw [pglR, ← map_pow, mk_eq_one,
    _root_.Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar] at h
  rcases h with ⟨a, ha⟩
  have h01 := congrFun (congrFun ha 0) 1
  rw [glR0_pow_four_val] at h01
  simp only [_root_.Matrix.scalar_apply,
    _root_.Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
    _root_.Matrix.of_apply, _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one,
    _root_.Matrix.cons_val_fin_one] at h01
  exact (by decide : (0 : ZMod 7) ≠ 6) h01

private lemma orderOf_pglR : orderOf pglR = 8 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime_pow (n := 2) (p := 2) pglR_pow_four_ne_one pglR_pow_eight

private lemma glS0_mul_self : glS0 * glS0 = 1 :=
  Units.ext glS0.val_inv

private lemma pglS_mul_self : pglS * pglS = 1 := by
  rw [pglS, ← map_mul, glS0_mul_self, map_one]

private lemma pglS_ne_one : pglS ≠ 1 := by
  intro h
  rw [pglS, mk_eq_one,
    _root_.Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar] at h
  rcases h with ⟨a, ha⟩
  have h00 := congrFun (congrFun ha 0) 0
  have h11 := congrFun (congrFun ha 1) 1
  simp only [glS0, matS0, _root_.Matrix.scalar_apply, _root_.Matrix.diagonal_apply_eq,
    _root_.Matrix.of_apply, _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one,
    _root_.Matrix.cons_val_fin_one] at h00 h11
  exact (by decide : (1 : ZMod 7) ≠ 6) (h00.symm.trans h11)

private lemma pglR_pow_four_ne_pglS : pglR ^ 4 ≠ pglS := by
  intro h
  rw [pglR, pglS, ← map_pow, mk_eq_mk_iff] at h
  rcases h with ⟨u, hu⟩
  have h00 := (_root_.Matrix.GeneralLinearGroup.ext_iff _ _).mp hu 0 0
  rw [_root_.Matrix.GeneralLinearGroup.coe_mul, glR0_pow_four_val,
    _root_.Matrix.GeneralLinearGroup.coe_scalar] at h00
  simp only [glS0, matS0, _root_.Matrix.mul_apply, Fin.sum_univ_two, _root_.Matrix.scalar_apply,
    _root_.Matrix.diagonal_apply_eq,
    _root_.Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
    _root_.Matrix.of_apply, _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one,
    _root_.Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero] at h00
  exact (by decide : (0 : ZMod 7) ≠ 1) h00

private lemma glS0_mul_glR0_mul_glS0 :
    glS0 * glR0 * glS0 = glR0⁻¹ * _root_.Matrix.GeneralLinearGroup.scalar (Fin 2) unitFive := by
  apply Units.ext
  have hinv :
      ((glR0⁻¹ : GL (Fin 2) (ZMod 7)) : _root_.Matrix (Fin 2) (Fin 2) (ZMod 7)) = matR0Inv :=
    rfl
  rw [_root_.Matrix.GeneralLinearGroup.coe_mul, _root_.Matrix.GeneralLinearGroup.coe_mul,
    _root_.Matrix.GeneralLinearGroup.coe_mul, hinv, _root_.Matrix.GeneralLinearGroup.coe_scalar]
  ext i j
  rw [_root_.Matrix.mul_apply, Fin.sum_univ_two, _root_.Matrix.mul_apply, Fin.sum_univ_two,
    _root_.Matrix.mul_apply, Fin.sum_univ_two, _root_.Matrix.scalar_apply]
  fin_cases i <;> fin_cases j <;> decide

private lemma pglS_mul_pglR_mul_pglS : pglS * pglR * pglS = pglR⁻¹ := by
  rw [pglS, pglR, ← map_mul, ← map_mul, glS0_mul_glR0_mul_glS0, map_mul, mk_scalar, mul_one,
    map_inv]

private lemma pglR_pow_mul_pglS (k : ℕ) : pglR ^ k * pglS = pglS * (pglR ^ k)⁻¹ := by
  have hrs : pglR * pglS = pglS * pglR⁻¹ := by
    calc
      pglR * pglS = pglS * (pglS * pglR * pglS) := by
        rw [← mul_assoc, ← mul_assoc, pglS_mul_self, one_mul]
      _ = pglS * pglR⁻¹ := by rw [pglS_mul_pglR_mul_pglS]
  induction k with
  | zero => simp
  | succ k ih =>
    conv_lhs => rw [pow_succ', mul_assoc, ih, ← mul_assoc, hrs, mul_assoc]
    congr 1
    rw [pow_succ, mul_inv_rev]

private lemma pglR_pow_mod_eight (k : ℕ) : pglR ^ (k % 8) = pglR ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k 8]
  rw [pow_add, pow_mul, pglR_pow_eight, one_pow, mul_one]

private lemma pglR_pow_zmod_add (i j : ZMod 8) :
    pglR ^ (i + j).val = pglR ^ i.val * pglR ^ j.val := by
  rw [ZMod.val_add, pglR_pow_mod_eight, pow_add]

private lemma pglR_pow_zmod_sub (i j : ZMod 8) :
    pglR ^ (j - i).val = (pglR ^ i.val)⁻¹ * pglR ^ j.val := by
  apply mul_left_cancel (a := pglR ^ i.val)
  rw [← mul_assoc, mul_inv_cancel, one_mul, ← pglR_pow_zmod_add, add_sub_cancel]

private def dihedralEightToPGL : DihedralGroup 8 →* PGL(2, ZMod 7) where
  toFun
    | .r i => pglR ^ i.val
    | .sr i => pglS * pglR ^ i.val
  map_one' := by
    change pglR ^ (0 : ZMod 8).val = 1
    simp
  map_mul' := by
    rintro (i | i) (j | j)
    · change pglR ^ (i + j).val = pglR ^ i.val * pglR ^ j.val
      exact pglR_pow_zmod_add i j
    · change pglS * pglR ^ (j - i).val = pglR ^ i.val * (pglS * pglR ^ j.val)
      rw [← mul_assoc, pglR_pow_mul_pglS, mul_assoc, pglR_pow_zmod_sub]
    · change pglS * pglR ^ (i + j).val = (pglS * pglR ^ i.val) * pglR ^ j.val
      rw [mul_assoc, pglR_pow_zmod_add]
    · change pglR ^ (j - i).val = (pglS * pglR ^ i.val) * (pglS * pglR ^ j.val)
      calc
        pglR ^ (j - i).val = (pglR ^ i.val)⁻¹ * pglR ^ j.val := pglR_pow_zmod_sub i j
        _ = (pglS * pglS) * ((pglR ^ i.val)⁻¹ * pglR ^ j.val) := by rw [pglS_mul_self, one_mul]
        _ = pglS * ((pglS * (pglR ^ i.val)⁻¹) * pglR ^ j.val) := by group
        _ = pglS * ((pglR ^ i.val * pglS) * pglR ^ j.val) := by rw [← pglR_pow_mul_pglS]
        _ = (pglS * pglR ^ i.val) * (pglS * pglR ^ j.val) := by group

private lemma dihedralEightToPGL_injective : Function.Injective dihedralEightToPGL := by
  rw [injective_iff_map_eq_one]
  rintro (i | i) h
  · change pglR ^ i.val = 1 at h
    have hdvd : orderOf pglR ∣ i.val := orderOf_dvd_of_pow_eq_one h
    rw [orderOf_pglR] at hdvd
    have hlt : i.val < 8 := ZMod.val_lt i
    have hi0 : i.val = 0 := by omega
    have hi : i = 0 := ZMod.val_injective 8 (hi0.trans ZMod.val_zero.symm)
    rw [hi, DihedralGroup.r_zero]
  · change pglS * pglR ^ i.val = 1 at h
    have hrs : pglR ^ i.val = pglS := by
      simpa [← mul_assoc, pglS_mul_self] using congrArg (pglS * ·) h
    have hsq : pglR ^ (2 * i.val) = 1 := by
      rw [mul_comm, pow_mul, hrs, sq, pglS_mul_self]
    have hdvd : orderOf pglR ∣ 2 * i.val := orderOf_dvd_of_pow_eq_one hsq
    rw [orderOf_pglR] at hdvd
    have hlt : i.val < 8 := ZMod.val_lt i
    rcases (by omega : i.val = 0 ∨ i.val = 4) with hi0 | hi4
    · rw [hi0, pow_zero] at hrs
      exact absurd hrs.symm pglS_ne_one
    · rw [hi4] at hrs
      exact absurd hrs pglR_pow_four_ne_pglS

private def dihedralSubgroup : Subgroup PGL(2, ZMod 7) :=
  dihedralEightToPGL.range

private noncomputable def dihedralSubgroupEquiv : DihedralGroup 8 ≃* dihedralSubgroup :=
  MonoidHom.ofInjective dihedralEightToPGL_injective

private lemma natCard_dihedralSubgroup : Nat.card dihedralSubgroup = 16 := by
  rw [← Nat.card_congr dihedralSubgroupEquiv.toEquiv, DihedralGroup.nat_card]

private def sylowTwoModel : Sylow 2 PGL(2, ZMod 7) :=
  have hP : IsPGroup 2 dihedralSubgroup :=
    IsPGroup.of_card (p := 2) (n := 4) natCard_dihedralSubgroup
  have hIdx : ¬ 2 ∣ dihedralSubgroup.index := by
    have hmul := dihedralSubgroup.card_mul_index
    rw [natCard_dihedralSubgroup, natCard_fin_two_zmod_seven] at hmul
    omega
  hP.toSylow hIdx

private lemma coe_sylowTwoModel : (sylowTwoModel : Subgroup PGL(2, ZMod 7)) = dihedralSubgroup :=
  rfl

/-! ### 3. Centralizer obstruction at order $3$ and maximality of $D_{16}$ -/

private lemma orderOf_pglR_sq : orderOf (pglR ^ 2) = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime_pow (n := 1) (p := 2)
    (by rw [← pow_mul]; exact pglR_pow_four_ne_one)
    (by rw [← pow_mul]; exact pglR_pow_eight)

private lemma eq_pglR_sq_or_inv_of_mem_dihedralSubgroup_of_orderOf_eq_four
    {y : PGL(2, ZMod 7)} (hy : y ∈ dihedralSubgroup) (ho : orderOf y = 4) :
    y = pglR ^ 2 ∨ y = (pglR ^ 2)⁻¹ := by
  rcases hy with ⟨x, rfl⟩
  have hxo : orderOf x = 4 := by
    rwa [orderOf_injective dihedralEightToPGL dihedralEightToPGL_injective x] at ho
  have hx4 : x ^ 4 = 1 := by rw [← hxo, pow_orderOf_eq_one]
  have hx2 : x ^ 2 ≠ 1 := fun h2 ↦
    absurd (Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one h2)) (by omega)
  have hx_cases : x = .r 2 ∨ x = .r 6 :=
    (by decide : ∀ z : DihedralGroup 8, z ^ 4 = 1 → z ^ 2 ≠ 1 → z = .r 2 ∨ z = .r 6) x hx4 hx2
  rcases hx_cases with rfl | rfl
  · left
    rfl
  · right
    change pglR ^ 6 = (pglR ^ 2)⁻¹
    apply mul_left_cancel (a := pglR ^ 2)
    rw [mul_inv_cancel, ← pow_add]
    exact pglR_pow_eight

private lemma zmod7_cube_offdiag_zero (a c : ZMod 7) (h : 3 * c * (a ^ 2 + c ^ 2) = 0) :
    c = 0 := by
  revert a c h
  decide

private lemma comm_glR0_sq_of_conj_mk_eq {C : GL (Fin 2) (ZMod 7)}
    (hC3 : mk C ^ 3 = 1) (hconj : MulAut.conj (mk C) (pglR ^ 2) = pglR ^ 2) :
    C * glR0 ^ 2 = glR0 ^ 2 * C := by
  have hmk : mk (glR0 ^ 2) = mk (C * glR0 ^ 2 * C⁻¹) := by
    rw [map_mul, map_mul, map_inv, map_pow]
    exact hconj.symm
  obtain ⟨u, hu⟩ := mk_eq_mk_iff.mp hmk
  have hconjC :
      C * glR0 ^ 2 * C⁻¹ = glR0 ^ 2 * _root_.Matrix.GeneralLinearGroup.scalar (Fin 2) u :=
    hu.symm
  have hu2 : u ^ 2 = 1 := by
    have hdet := congrArg _root_.Matrix.GeneralLinearGroup.det hconjC
    rw [map_mul, map_mul, map_inv, map_mul, _root_.Matrix.GeneralLinearGroup.det_scalar] at hdet
    have hcomm : C.det * (glR0 ^ 2).det * C.det⁻¹ = (glR0 ^ 2).det * 1 := by
      rw [mul_right_comm, mul_inv_cancel, one_mul, mul_one]
    rw [hcomm] at hdet
    exact mul_left_cancel hdet.symm
  have hC3_center : C ^ 3 ∈ Subgroup.center (GL (Fin 2) (ZMod 7)) := by
    rw [← mk_eq_one, map_pow]
    exact hC3
  have hpow : ∀ k : ℕ,
      C ^ k * glR0 ^ 2 * (C ^ k)⁻¹ =
        glR0 ^ 2 * _root_.Matrix.GeneralLinearGroup.scalar (Fin 2) (u ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        C ^ (k + 1) * glR0 ^ 2 * (C ^ (k + 1))⁻¹
            = C * (C ^ k * glR0 ^ 2 * (C ^ k)⁻¹) * C⁻¹ := by
          rw [show C ^ (k + 1) = C * C ^ k from pow_succ' C k,
            show (C * C ^ k)⁻¹ = (C ^ k)⁻¹ * C⁻¹ from mul_inv_rev C (C ^ k)]
          group
        _ = C * (glR0 ^ 2 * _root_.Matrix.GeneralLinearGroup.scalar (Fin 2) (u ^ k)) * C⁻¹ := by
          rw [ih]
        _ = C * glR0 ^ 2 *
            (C⁻¹ * _root_.Matrix.GeneralLinearGroup.scalar (Fin 2) (u ^ k)) := by
          simp only [mul_assoc, _root_.Matrix.GeneralLinearGroup.scalar_commute (u ^ k) C⁻¹]
        _ = (C * glR0 ^ 2 * C⁻¹) *
            _root_.Matrix.GeneralLinearGroup.scalar (Fin 2) (u ^ k) := by
          simp only [mul_assoc]
        _ = glR0 ^ 2 * _root_.Matrix.GeneralLinearGroup.scalar (Fin 2) (u ^ (k + 1)) := by
          rw [hconjC, mul_assoc, ← map_mul, ← pow_succ']
  have hu3_eq_one : u ^ 3 = 1 := by
    have hcommC3 : C ^ 3 * glR0 ^ 2 * (C ^ 3)⁻¹ = glR0 ^ 2 * 1 := by
      rw [← Subgroup.mem_center_iff.mp hC3_center (glR0 ^ 2), mul_assoc, mul_inv_cancel]
    have hsc : _root_.Matrix.GeneralLinearGroup.scalar (Fin 2) (u ^ 3) = 1 :=
      mul_left_cancel ((hpow 3).symm.trans hcommC3)
    have h00 := (_root_.Matrix.GeneralLinearGroup.ext_iff _ _).mp hsc 0 0
    simp only [_root_.Matrix.GeneralLinearGroup.coe_scalar,
      _root_.Matrix.GeneralLinearGroup.coe_one, _root_.Matrix.scalar_apply,
      _root_.Matrix.diagonal_apply_eq, _root_.Matrix.one_apply_eq] at h00
    exact Units.ext h00
  have hu1 : u = 1 := by
    calc
      u = u ^ 3 * (u ^ 2)⁻¹ := by simp [pow_succ, mul_assoc]
      _ = 1 := by rw [hu3_eq_one, hu2, inv_one, mul_one]
  rw [hu1, map_one, mul_one] at hconjC
  exact eq_mul_of_mul_inv_eq hconjC

private lemma mem_center_of_comm_glR0_sq_of_pow_three_mem_center {C : GL (Fin 2) (ZMod 7)}
    (hcomm : C * glR0 ^ 2 = glR0 ^ 2 * C)
    (hC3_center : C ^ 3 ∈ Subgroup.center (GL (Fin 2) (ZMod 7))) :
    C ∈ Subgroup.center (GL (Fin 2) (ZMod 7)) := by
  have hcomm_mat :
      (C : _root_.Matrix (Fin 2) (Fin 2) (ZMod 7)) * (glR0 ^ 2 : GL (Fin 2) (ZMod 7)) =
        (glR0 ^ 2 : GL (Fin 2) (ZMod 7)) * C :=
    congrArg Units.val hcomm
  rw [glR0_sq_val] at hcomm_mat
  let a : ZMod 7 := (C : _root_.Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 0
  let b : ZMod 7 := (C : _root_.Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 1
  let c : ZMod 7 := (C : _root_.Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 0
  let d : ZMod 7 := (C : _root_.Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 1
  -- Step 1: Extract `[C, R₀²] = 0` at entries `(0, 0)` and `(0, 1)` to get `b = 3c` and `d = a`.
  have h00 := congrFun (congrFun hcomm_mat 0) 0
  have h01 := congrFun (congrFun hcomm_mat 0) 1
  simp only [_root_.Matrix.mul_apply, Fin.sum_univ_two, _root_.Matrix.of_apply,
    _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one,
    _root_.Matrix.cons_val_fin_one] at h00 h01
  change a * 4 + b * 2 = 4 * a + 6 * c at h00
  change a * 6 + b * 4 = 4 * b + 6 * d at h01
  have hb : b = 3 * c := by
    have hlin : (8 : ZMod 7) * b = (24 : ZMod 7) * c := by
      calc
        (8 : ZMod 7) * b = 4 * (a * 4 + b * 2) - 16 * a := by ring
        _ = 4 * (4 * a + 6 * c) - 16 * a := by rw [h00]
        _ = (24 : ZMod 7) * c := by ring
    simpa [show (8 : ZMod 7) = 1 by decide, show (24 : ZMod 7) = 3 by decide] using hlin
  have hd : d = a := by
    have hlin : (36 : ZMod 7) * d = (36 : ZMod 7) * a := by
      calc
        (36 : ZMod 7) * d = 6 * (4 * b + 6 * d) - 24 * b := by ring
        _ = 6 * (a * 6 + b * 4) - 24 * b := by rw [← h01]
        _ = (36 : ZMod 7) * a := by ring
    simpa [show (36 : ZMod 7) = 1 by decide] using hlin
  -- Step 2: Vanishing of the `(1, 0)` entry of `C³ ∈ Z(GL₂(𝔽₇))` forces `c = 0`, hence `C` is
  -- scalar.
  obtain ⟨w, hw⟩ :=
    _root_.Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp hC3_center
  have hC3_10 :
      ((C ^ 3 : GL (Fin 2) (ZMod 7)) : _root_.Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 0 = 0 := by
    rw [← hw, _root_.Matrix.scalar_apply,
      _root_.Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0)]
  have hC3_calc :
      ((C ^ 3 : GL (Fin 2) (ZMod 7)) : _root_.Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 0 =
        3 * c * (a ^ 2 + c ^ 2) := by
    have hp3 : (C ^ 3 : GL (Fin 2) (ZMod 7)) = C * C * C := by simp [pow_succ]
    rw [hp3, _root_.Matrix.GeneralLinearGroup.coe_mul, _root_.Matrix.GeneralLinearGroup.coe_mul]
    simp only [_root_.Matrix.mul_apply, Fin.sum_univ_two]
    change (c * a + d * c) * a + (c * b + d * d) * c = 3 * c * (a ^ 2 + c ^ 2)
    rw [hb, hd]
    ring
  have hc0 : c = 0 := zmod7_cube_offdiag_zero a c (hC3_calc.symm.trans hC3_10)
  have hb0 : b = 0 := by rw [hb, hc0, mul_zero]
  rw [_root_.Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
  refine ⟨a, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · simp [a]
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, _root_.Matrix.scalar_apply,
      _root_.Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1)]
    exact hb0.symm
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, _root_.Matrix.scalar_apply,
      _root_.Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0)]
    exact hc0.symm
  · simp [d, hd]

private lemma not_commute_pglR_sq_of_orderOf_eq_three {x : PGL(2, ZMod 7)} (hx : orderOf x = 3) :
    MulAut.conj x (pglR ^ 2) ≠ pglR ^ 2 := by
  intro hconj
  obtain ⟨C, rfl⟩ := mk_surjective x
  have hC3 : mk C ^ 3 = 1 := by rw [← hx, pow_orderOf_eq_one]
  have hC3_center : C ^ 3 ∈ Subgroup.center (GL (Fin 2) (ZMod 7)) := by
    rwa [← mk_eq_one, map_pow]
  have hC_scalar := mem_center_of_comm_glR0_sq_of_pow_three_mem_center
    (comm_glR0_sq_of_conj_mk_eq hC3 hconj) hC3_center
  rw [mk_eq_one.mpr hC_scalar, orderOf_one] at hx
  omega

private lemma mem_of_toPermHom_apply_mk_one {G : Type*} [Group G] {H : Subgroup G} {g : G}
    (hfix : MulAction.toPermHom G (G ⧸ H) g (QuotientGroup.mk 1) = QuotientGroup.mk 1) :
    g ∈ H := by
  have hmk : (QuotientGroup.mk g : G ⧸ H) = QuotientGroup.mk 1 := by simpa using hfix
  have hinv : g⁻¹ * 1 ∈ H := QuotientGroup.eq.mp hmk
  rwa [mul_one, inv_mem_iff] at hinv

private lemma natCard_perm_quotient_eq_six_of_index_eq_three {G : Type*} [Group G]
    (M : Subgroup G) (hIdx : M.index = 3) :
    Nat.card (Equiv.Perm (G ⧸ M)) = 6 := by
  have : Finite (G ⧸ M) :=
    Nat.finite_of_card_ne_zero (by rw [← Subgroup.index_eq_card, hIdx]; decide)
  rw [Nat.card_perm, ← Subgroup.index_eq_card, hIdx]
  decide

private lemma not_natCard_eq_48_of_dihedralSubgroup_le {H : Subgroup PGL(2, ZMod 7)}
    (hDH : dihedralSubgroup ≤ H) : Nat.card H ≠ 48 := by
  intro hCardH
  -- Step 1: Bound the kernel `K` of `H → Perm (H ⧸ DH)` inside `DH`; `[DH : K]` divides `2`.
  let DH : Subgroup H := dihedralSubgroup.subgroupOf H
  have hCardDH : Nat.card DH = 16 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hDH).toEquiv, natCard_dihedralSubgroup]
  have hIdxDH : DH.index = 3 := by
    have hmul := DH.card_mul_index
    rw [hCardDH, hCardH] at hmul
    omega
  let ρ : H →* Equiv.Perm (H ⧸ DH) := MulAction.toPermHom H (H ⧸ DH)
  let K : Subgroup H := ρ.ker
  have hK_le : K ≤ DH := fun k hk ↦ mem_of_toPermHom_apply_mk_one <| by
    rw [MonoidHom.mem_ker.mp hk, Equiv.Perm.coe_one, id_eq]
  have hIdxK_dvd : K.index ∣ 6 := by
    have hIdxEq : K.index = Nat.card ρ.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange ρ).toEquiv
    rw [hIdxEq, ← natCard_perm_quotient_eq_six_of_index_eq_three DH hIdxDH]
    exact ρ.range.card_subgroup_dvd_card
  have hCardK_le : Nat.card K ≤ 16 := by
    have hdvd : Nat.card K ∣ Nat.card DH := Subgroup.card_dvd_of_le hK_le
    rw [hCardDH] at hdvd
    exact Nat.le_of_dvd (by decide) hdvd
  have hIdxK_pos : 0 < K.index := Nat.pos_of_dvd_of_pos hIdxK_dvd (by decide)
  have hIdxK_le : K.index ≤ 6 := Nat.le_of_dvd (by decide) hIdxK_dvd
  have hmulK := K.card_mul_index
  rw [hCardH] at hmulK
  let KDH : Subgroup DH := K.subgroupOf DH
  have hCardKDH : Nat.card KDH = Nat.card K :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hK_le).toEquiv
  have hmulKDH := KDH.card_mul_index
  rw [hCardKDH, hCardDH] at hmulKDH
  have hCardK_cases : Nat.card K = 8 ∨ Nat.card K = 16 := by
    interval_cases K.index <;> omega
  have hIdxKDH_dvd_two : KDH.index ∣ 2 := by
    rcases hCardK_cases with h8 | h16
    · have : KDH.index = 2 := by rw [h8] at hmulKDH; omega
      simp [this]
    · have : KDH.index = 1 := by rw [h16] at hmulKDH; omega
      simp [this]
  -- Step 2: Conclude `r² ∈ K`, and conjugate `r²` by an element `c ∈ H` of order `3`.
  have hr_mem_D : pglR ∈ dihedralSubgroup := by
    refine ⟨.r 1, ?_⟩
    change pglR ^ (1 : ZMod 8).val = pglR
    rw [show (1 : ZMod 8).val = 1 by decide, pow_one]
  have hrH_mem : pglR ∈ H := hDH hr_mem_D
  let rDH : DH := ⟨⟨pglR, hrH_mem⟩, Subgroup.mem_subgroupOf.mpr hr_mem_D⟩
  have hr2_mem_KDH : rDH ^ 2 ∈ KDH := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
    exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard _).trans hIdxKDH_dvd_two)
  have hr2_mem_K : (⟨pglR, hrH_mem⟩ : H) ^ 2 ∈ K := Subgroup.mem_subgroupOf.mp hr2_mem_KDH
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' (G := H) 3 (by rw [hCardH]; decide)
  have hcG : orderOf (c : PGL(2, ZMod 7)) = 3 := by
    rw [← hc]
    exact orderOf_injective H.subtype H.subtype_injective c
  -- Step 3: Since `K ◁ H`, `c r² c⁻¹ ∈ K ≤ D` has order `4`, forcing `c r² c⁻¹ = r^{±2}` and
  -- contradicting `c³ = 1` and the `GL₂(𝔽₇)` centralizer obstruction.
  let yH : H := c * (⟨pglR, hrH_mem⟩ : H) ^ 2 * c⁻¹
  have hyH_mem_K : yH ∈ K := ρ.normal_ker.conj_mem _ hr2_mem_K c
  have hy_mem_D : (yH : PGL(2, ZMod 7)) ∈ dihedralSubgroup :=
    Subgroup.mem_subgroupOf.mp (hK_le hyH_mem_K)
  have hy_eq : (yH : PGL(2, ZMod 7)) = MulAut.conj (c : PGL(2, ZMod 7)) (pglR ^ 2) := by
    simp [yH, MulAut.conj_apply]
  have hy_ord : orderOf (yH : PGL(2, ZMod 7)) = 4 := by
    rw [hy_eq, MulEquiv.orderOf_eq, orderOf_pglR_sq]
  rcases eq_pglR_sq_or_inv_of_mem_dihedralSubgroup_of_orderOf_eq_four hy_mem_D hy_ord with
    hfix | hinv
  · rw [hy_eq] at hfix
    exact not_commute_pglR_sq_of_orderOf_eq_three hcG hfix
  · rw [hy_eq] at hinv
    set α : MulAut PGL(2, ZMod 7) := MulAut.conj (c : PGL(2, ZMod 7))
    have hα3 : α ^ 3 = 1 := by
      change MulAut.conj (c : PGL(2, ZMod 7)) ^ 3 = 1
      rw [← map_pow, orderOf_dvd_iff_pow_eq_one.mp (by rw [hcG]), map_one]
    have hstep2 : (α * α) (pglR ^ 2) = pglR ^ 2 := by
      simp [MulAut.mul_apply, hinv]
    have hstep3 : (α ^ 3) (pglR ^ 2) = (pglR ^ 2)⁻¹ := by
      rw [show α ^ 3 = α * (α * α) by simp [pow_succ, mul_assoc], MulAut.mul_apply, hstep2, hinv]
    rw [hα3, MulAut.one_apply] at hstep3
    have hr4 : pglR ^ 4 = 1 := by
      calc
        pglR ^ 4 = pglR ^ 2 * pglR ^ 2 := by group
        _ = pglR ^ 2 * (pglR ^ 2)⁻¹ := by conv_rhs => rw [← hstep3]
        _ = 1 := mul_inv_cancel _
    exact pglR_pow_four_ne_one hr4

private lemma not_natCard_eq_112 (H : Subgroup PGL(2, ZMod 7)) : Nat.card H ≠ 112 := by
  intro hCardH
  have hIdxH : H.index = 3 := by
    have hmul := H.card_mul_index
    rw [hCardH, natCard_fin_two_zmod_seven] at hmul
    omega
  have : IsSimpleGroup PSL(2, ZMod 7) := isSimpleGroup_psl_fin_two_zmod_seven
  let ψ : PSL(2, ZMod 7) →* Equiv.Perm (PGL(2, ZMod 7) ⧸ H) :=
    (MulAction.toPermHom PGL(2, ZMod 7) (PGL(2, ZMod 7) ⧸ H)).comp
      _root_.Matrix.ProjectiveSpecialLinearGroup.toPGL
  rcases ψ.normal_ker.eq_bot_or_eq_top with hbot | htop
  · have hinj : Function.Injective ψ := ψ.ker_eq_bot_iff.mp hbot
    have hCardRange : Nat.card ψ.range = 168 := by
      rw [← Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv, natCard_psl_fin_two_zmod_seven]
    have hdvd : Nat.card ψ.range ∣ Nat.card (Equiv.Perm (PGL(2, ZMod 7) ⧸ H)) :=
      ψ.range.card_subgroup_dvd_card
    rw [hCardRange, natCard_perm_quotient_eq_six_of_index_eq_three H hIdxH] at hdvd
    omega
  · have hle :
        (_root_.Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod 7)).range ≤
          H := by
      rintro _ ⟨g, rfl⟩
      have hgker : g ∈ ψ.ker := by rw [htop]; trivial
      exact mem_of_toPermHom_apply_mk_one <| by
        simpa [ψ] using congrFun (congrArg DFunLike.coe (MonoidHom.mem_ker.mp hgker))
          (QuotientGroup.mk (1 : PGL(2, ZMod 7)))
    have hdvd :
        Nat.card
            (_root_.Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod 7)).range ∣
          Nat.card H :=
      Subgroup.card_dvd_of_le hle
    have hCardN :
        Nat.card
            (_root_.Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod 7)).range =
          168 := by
      rw [← Nat.card_congr
        (MonoidHom.ofInjective
          _root_.Matrix.ProjectiveSpecialLinearGroup.toPGL_injective).toEquiv,
        natCard_psl_fin_two_zmod_seven]
    rw [hCardN, hCardH] at hdvd
    omega

private lemma isCoatom_dihedralSubgroup : IsCoatom dihedralSubgroup := by
  refine ⟨fun htop ↦ ?_, fun H hlt ↦ ?_⟩
  · have hc := congrArg (fun M : Subgroup PGL(2, ZMod 7) ↦ Nat.card M) htop
    rw [natCard_dihedralSubgroup, Subgroup.card_top, natCard_fin_two_zmod_seven] at hc
    omega
  · -- Step 1: Any strict overgroup `H` satisfies `[H : DH] ∈ {3, 7, 21}` (`|H| ∈ {48, 112, 336}`).
    let DH : Subgroup H := dihedralSubgroup.subgroupOf H
    have hCardDH : Nat.card DH = 16 := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hlt.le).toEquiv, natCard_dihedralSubgroup]
    have hIdxNeOne : DH.index ≠ 1 := by
      intro h1
      apply hlt.not_ge
      intro x hx
      exact Subgroup.mem_subgroupOf.mp ((Subgroup.index_eq_one.mp h1).symm ▸ trivial :
        (⟨x, hx⟩ : H) ∈ DH)
    have hmulDH := DH.card_mul_index
    rw [hCardDH] at hmulDH
    have hIdxPos : 0 < DH.index := Subgroup.index_pos
    have hIdxDvd : 16 * DH.index ∣ 336 := by
      rw [hmulDH, ← natCard_fin_two_zmod_seven]
      exact H.card_subgroup_dvd_card
    have hIdxLe : DH.index ≤ 21 := by
      have hle := Nat.le_of_dvd (by decide) hIdxDvd
      omega
    -- Step 2: Eliminate `[H : DH] = 3` (`|H| = 48`) and `[H : DH] = 7` (`|H| = 112`), leaving
    -- `H = ⊤`.
    rcases (by interval_cases DH.index <;> omega :
        DH.index = 3 ∨ DH.index = 7 ∨ DH.index = 21) with h3 | h7 | h21
    · exact absurd (by omega) (not_natCard_eq_48_of_dihedralSubgroup_le hlt.le)
    · exact absurd (by omega) (not_natCard_eq_112 H)
    · have hCardH : Nat.card H = 336 := by omega
      have hmulH := H.card_mul_index
      rw [hCardH, natCard_fin_two_zmod_seven] at hmulH
      exact Subgroup.index_eq_one.mp (by omega)

/-! ### 4. Transfer to arbitrary Sylow $2$-subgroups of $\mathrm{PGL}_2(\mathbb{F}_7)$ -/

/-- Every Sylow $2$-subgroup of $\mathrm{PGL}_2(\mathbb{F}_7)$ is isomorphic to `DihedralGroup 8`
($D_{16}$). -/
theorem nonempty_mulEquiv_dihedralGroup_eight_of_sylow_two (S : Sylow 2 PGL(2, ZMod 7)) :
    Nonempty (S ≃* DihedralGroup 8) := by
  have : Finite (Sylow 2 PGL(2, ZMod 7)) := sylowTwoModel.finite_of_finiteIndex
  exact ⟨(sylowTwoModel.equiv S).symm.trans dihedralSubgroupEquiv.symm⟩

/-- Every Sylow $2$-subgroup of $\mathrm{PGL}_2(\mathbb{F}_7)$ has cardinality $16$. -/
theorem natCard_sylow_two_fin_two_zmod_seven (S : Sylow 2 PGL(2, ZMod 7)) :
    Nat.card S = 16 := by
  obtain ⟨e⟩ := nonempty_mulEquiv_dihedralGroup_eight_of_sylow_two S
  rw [Nat.card_congr e.toEquiv, DihedralGroup.nat_card]

/-- Every Sylow $2$-subgroup of $\mathrm{PGL}_2(\mathbb{F}_7)$ has even cardinality. -/
theorem even_natCard_sylow_two_fin_two_zmod_seven (S : Sylow 2 PGL(2, ZMod 7)) :
    Even (Nat.card S) := by
  rw [natCard_sylow_two_fin_two_zmod_seven S]
  decide

/-- Every Sylow $2$-subgroup of $\mathrm{PGL}_2(\mathbb{F}_7)$ is nilpotent. -/
theorem isNilpotent_sylow_two_fin_two_zmod_seven (S : Sylow 2 PGL(2, ZMod 7)) :
    Group.IsNilpotent S :=
  S.isPGroup.isNilpotent

/-- Every Sylow $2$-subgroup of $\mathrm{PGL}_2(\mathbb{F}_7)$ is a maximal subgroup
(`IsCoatom`) of $\mathrm{PGL}_2(\mathbb{F}_7)$. -/
theorem isCoatom_sylow_two_fin_two_zmod_seven (S : Sylow 2 PGL(2, ZMod 7)) :
    IsCoatom (S : Subgroup PGL(2, ZMod 7)) := by
  have : Finite (Sylow 2 PGL(2, ZMod 7)) := sylowTwoModel.finite_of_finiteIndex
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq PGL(2, ZMod 7) sylowTwoModel S
  rw [Sylow.coe_subgroup_smul, coe_sylowTwoModel]
  let α : MulAut PGL(2, ZMod 7) := MulAut.conj g
  let e : Subgroup PGL(2, ZMod 7) ≃o Subgroup PGL(2, ZMod 7) :=
    { toFun := (α • ·)
      invFun := (α⁻¹ • ·)
      left_inv := inv_smul_smul α
      right_inv := smul_inv_smul α
      map_rel_iff' := Subgroup.pointwise_smul_le_pointwise_smul_iff }
  exact (OrderIso.isCoatom_iff e dihedralSubgroup).mpr isCoatom_dihedralSubgroup

/-- **Sharpness of Odd Order in Thompson's Nilpotent Maximal Subgroup Theorem**:
$\mathrm{PGL}_2(\mathbb{F}_7)$ of order $336$ is non-solvable, while its Sylow $2$-subgroups are
nonempty and every $S \in \mathrm{Syl}_2(\mathrm{PGL}_2(\mathbb{F}_7))$ is isomorphic to $D_{16}$
(`DihedralGroup 8`) of even order $16$ and is a nilpotent maximal subgroup of
$\mathrm{PGL}_2(\mathbb{F}_7)$. -/
theorem not_isSolvable_and_forall_sylow_two_isCoatom_fin_two_zmod_seven :
    Nat.card PGL(2, ZMod 7) = 336 ∧
      ¬ Group.IsSolvable PGL(2, ZMod 7) ∧
      Nonempty (Sylow 2 PGL(2, ZMod 7)) ∧
      ∀ S : Sylow 2 PGL(2, ZMod 7),
        Nonempty (S ≃* DihedralGroup 8) ∧
          Nat.card S = 16 ∧
          Even (Nat.card S) ∧
          Group.IsNilpotent S ∧
          IsCoatom (S : Subgroup PGL(2, ZMod 7)) :=
  ⟨natCard_fin_two_zmod_seven,
    not_isSolvable_fin_two_zmod_seven,
    inferInstance,
    fun S ↦
      ⟨nonempty_mulEquiv_dihedralGroup_eight_of_sylow_two S,
        natCard_sylow_two_fin_two_zmod_seven S,
        even_natCard_sylow_two_fin_two_zmod_seven S,
        isNilpotent_sylow_two_fin_two_zmod_seven S,
        isCoatom_sylow_two_fin_two_zmod_seven S⟩⟩

end PaperLib.Matrix.ProjGenLinGroup
