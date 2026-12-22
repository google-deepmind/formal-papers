/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.SpecialLinearTwo.Subgroups
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import PaperLib.GroupTheory.SpecialLinearTwo.Burnside
import TauCeti.Algebra.CharP.Two
import TauCeti.LinearAlgebra.Projectivization.PSL.Simple

/-!
# Characteristic-Two Isomorphisms, `2`-Subgroups, and Serre's Subgroup Criteria for `PSL(2, k)`

This module develops the characteristic-two structural theory of `SL(2, k)`, `PSL(2, k)`, and
`PGL(2, k)`, together with the dihedral order-`3` bound and Serre's `S_4 / A_4 / A_5` criteria:

1. **Dihedral order-`3` bound**: Every `DihedralGroup n` (`n : ℕ`, including `n = 0`) and its
   subgroups contain at most `2` elements of order `3`.
2. **Isomorphisms and order**: Over `[Field k] [CharP k 2]`, `Subgroup.center SL(2, k) = ⊥`,
   `SL(2, k) ≃* PSL(2, k)`, and `SL(2, k)` is simple for `|k| ≥ 4`. When `[Finite k]`,
   `PSL(2, k) ≃* PGL(2, k)`, `|PSL(2, k)| = |k| (|k|² - 1)`, and `PSL(2, 𝔽₂) ≃* S_3`.
3. **Involutions, fixed points, and `2`-subgroups**: Trace-zero characterization of involutions,
   elementary abelian `2`-subgroups, centralizer and odd-order criteria, conjugacy of `2`-subgroups
   into `upperUnipotent k` (`[Finite k]`), and `1`- vs `2`-point fixed sets over `[IsAlgClosed K]`.
4. **Serre's `S_4 / A_4 / A_5` criteria**: No `S_4` subgroup in `PSL(2, k)`; `PSL(2, 𝔽₄) ≃* A_5`;
   and `A_4` (or `A_5`) embeds iff `∃ x : k, x ^ 2 + x = 1`, via `subfieldOfSqAddEqOne`.

## Main declarations

* `DihedralGroup`: `natCard_orderOf_eq_three_le_two`,
  `natCard_orderOf_eq_three_le_two_of_injective`,
  `natCard_orderOf_eq_three_le_two_of_subgroup_mulEquiv`.
* `Matrix.SpecialLinearGroup`: `center_eq_bot_of_charTwo`, `equivPSL2OfCharTwo`,
  `isSimpleGroup_of_four_le_natCard_charTwo`, `sq_eq_one_iff_trace_eq_zero_of_charTwo`,
  `subfieldOfSqAddEqOne`, `natCard_subfieldOfSqAddEqOne`.
* `Matrix.ProjectiveSpecialLinearGroup`: `equivPGL2OfCharTwo`, `natCard_fin_two_of_charTwo`,
  `mulEquiv_perm_fin_three_of_natCard_eq_two`, `mk_sq_eq_one_iff_trace_eq_zero_of_charTwo`,
  `orderOf_mk_eq_two_iff_trace_eq_zero_of_charTwo`, `upperRightHom_sq_eq_one_of_charTwo`,
  `sq_eq_one_of_pow_two_pow_eq_one_charTwo`, `orderOf_eq_two_of_pow_two_pow_eq_one_charTwo`,
  `isMulCommutative_of_isPGroup_two_charTwo`, `sq_eq_one_of_commute_of_sq_eq_one_charTwo`,
  `odd_orderOf_of_sq_ne_one_charTwo`, `exists_eq_upperRightHom_of_sq_eq_one_smul_infty`,
  `existsUnique_smul_eq_self_of_sq_eq_one_charTwo`,
  `exists_conj_upperRightHom_of_sq_eq_one_charTwo`,
  `exists_conj_le_upperUnipotent_of_isPGroup_charTwo`,
  `exists_conj_eq_upperUnipotent_of_natCard_charTwo`,
  `smul_infty_eq_infty_of_conj_mem_upperUnipotent`, `natCard_fixedBy_charTwo_algClosed`,
  `not_exists_subgroup_mulEquiv_perm_fin_four_of_charTwo`,
  `mulEquiv_alternating_fin_five_of_natCard_eq_four`,
  `exists_subgroup_mulEquiv_alternating_fin_four_iff_of_charTwo`,
  `exists_subgroup_mulEquiv_alternating_fin_five_iff_sq_add_eq_one_of_charTwo`,
  `exists_subgroup_mulEquiv_alternating_fin_five_iff_of_charTwo`.

## References

* Barbara Maenhaut, Jeremy Mitchell, Anna Puskas, *An Infinite Family of Connected
  1-Factorisations of Complete 3-Uniform Hypergraphs*, arXiv:2307.13196 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open scoped MatrixGroups
open OnePoint

/-! ### 1. Order-`3` Element Bound in Dihedral Groups -/

namespace DihedralGroup

private lemma isEmpty_orderOf_eq_three_zero :
    IsEmpty {g : DihedralGroup 0 | orderOf g = 3} := by
  refine ⟨fun ⟨g, hg⟩ ↦ ?_⟩
  change orderOf g = 3 at hg
  rcases g with i | i
  · have hpow := pow_orderOf_eq_one (r i : DihedralGroup 0)
    rw [hg, r_pow, one_def] at hpow
    rcases mul_eq_zero.mp (r.inj hpow) with rfl | h3
    · rw [r_zero, orderOf_one] at hg; omega
    · exact absurd h3 (by decide)
  · rw [orderOf_sr] at hg; omega

private lemma finite_orderOf_eq_three (n : ℕ) :
    Finite {g : DihedralGroup n | orderOf g = 3} := by
  rcases eq_or_ne n 0 with rfl | hn
  · have := isEmpty_orderOf_eq_three_zero; infer_instance
  · have : NeZero n := ⟨hn⟩; infer_instance

/-- Every dihedral group `DihedralGroup n` (`n : ℕ`, including the infinite dihedral group at
`n = 0`) contains at most `2` elements of order `3`. -/
theorem natCard_orderOf_eq_three_le_two (n : ℕ) :
    Nat.card {g : DihedralGroup n | orderOf g = 3} ≤ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · have := isEmpty_orderOf_eq_three_zero; simp
  · have : NeZero n := ⟨hn⟩
    by_cases h3 : 3 ∣ n
    · obtain ⟨m, rfl⟩ := h3
      have hm_pos : 0 < m := by omega
      have hsub : {g : DihedralGroup (3 * m) | orderOf g = 3} ⊆
          {r (m : ZMod (3 * m)), r ((2 * m : ℕ) : ZMod (3 * m))} := by
        intro g hg
        change orderOf g = 3 at hg
        rcases g with i | i
        · have hpow := pow_orderOf_eq_one (r i)
          rw [hg, r_pow, one_def] at hpow
          have hi3 : ((i.val * 3 : ℕ) : ZMod (3 * m)) = 0 := by
            simpa [ZMod.natCast_zmod_val] using r.inj hpow
          obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff (i.val * 3) (3 * m)).mp hi3
          have hval_eq : i.val = m * q := by nlinarith
          have hlt : i.val < 3 * m := i.val_lt
          have hq_lt : q < 3 := by nlinarith
          rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl
          · rw [(ZMod.val_eq_zero i).mp (by omega), r_zero, orderOf_one] at hg; omega
          · left; congr 1; rw [← ZMod.natCast_zmod_val i, hval_eq, mul_one]
          · right; congr 1; rw [← ZMod.natCast_zmod_val i, hval_eq, mul_comm m 2]
        · rw [orderOf_sr] at hg; omega
      change Nat.card ({g : DihedralGroup (3 * m) | orderOf g = 3} : Set _) ≤ 2
      rw [Nat.card_coe_set_eq]
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        ((Set.ncard_insert_le _ _).trans (by simp))
    · have : IsEmpty {g : DihedralGroup n | orderOf g = 3} := by
        refine ⟨fun ⟨g, hg⟩ ↦ ?_⟩
        change orderOf g = 3 at hg
        rcases g with i | i
        · have hpow : (r i : DihedralGroup n) ^ n = 1 := by
            rw [r_pow, ZMod.natCast_self, mul_zero, r_zero]
          have hdvd := orderOf_dvd_of_pow_eq_one hpow
          rw [hg] at hdvd; exact h3 hdvd
        · rw [orderOf_sr] at hg; omega
      simp

/-- Any group `G` admitting an injective group homomorphism into `DihedralGroup n` has at most `2`
elements of order `3`. -/
theorem natCard_orderOf_eq_three_le_two_of_injective {G : Type*} [Group G] {n : ℕ}
    {φ : G →* DihedralGroup n} (hφ : Function.Injective φ) :
    Nat.card {g : G | orderOf g = 3} ≤ 2 := by
  have : Finite {g : DihedralGroup n | orderOf g = 3} := finite_orderOf_eq_three n
  let f : {g : G | orderOf g = 3} → {g : DihedralGroup n | orderOf g = 3} :=
    fun x ↦ ⟨φ x.val, (orderOf_injective φ hφ x.val).trans x.property⟩
  exact (Nat.card_le_card_of_injective f fun _ _ hxy ↦
    Subtype.ext (hφ (congrArg Subtype.val hxy))).trans (natCard_orderOf_eq_three_le_two n)

/-- Any group `G` isomorphic to a subgroup of `DihedralGroup n` has at most `2` elements of
order `3`. -/
theorem natCard_orderOf_eq_three_le_two_of_subgroup_mulEquiv {G : Type*} [Group G] {n : ℕ}
    (h : ∃ K : Subgroup (DihedralGroup n), Nonempty (G ≃* K)) :
    Nat.card {g : G | orderOf g = 3} ≤ 2 := by
  obtain ⟨K, ⟨e⟩⟩ := h
  exact natCard_orderOf_eq_three_le_two_of_injective
    (φ := K.subtype.comp e.toMonoidHom) (K.subtype_injective.comp e.injective)

end DihedralGroup

/-! ### 2. Characteristic-Two Isomorphisms, Order, and Simplicity -/

namespace Matrix.SpecialLinearGroup

private lemma neg_one_eq_one_of_charTwo (R : Type*) [CommRing R] [CharP R 2] :
    (-1 : SL(2, R)) = 1 :=
  Subtype.ext (by ext i j; simp [CharTwo.neg_eq])

/-- Over a field `k` of characteristic `2`, `Subgroup.center SL(2, k) = ⊥` since `-I = I`. -/
theorem center_eq_bot_of_charTwo (k : Type*) [Field k] [CharP k 2] :
    Subgroup.center SL(2, k) = ⊥ := by
  refine eq_bot_iff.mpr fun M hM ↦ Subgroup.mem_bot.mpr ?_
  rcases mem_center_iff_eq_one_or_eq_neg_one.mp hM with rfl | rfl
  · rfl
  · exact neg_one_eq_one_of_charTwo k

/-- Over a field `k` of characteristic `2`, the canonical quotient projection defines a group
isomorphism `SL(2, k) ≃* PSL(2, k)`. -/
def equivPSL2OfCharTwo (k : Type*) [Field k] [CharP k 2] :
    SL(2, k) ≃* PSL(2, k) where
  toFun M := (M : PSL(2, k))
  invFun g := Quotient.liftOn' g id fun a b hab ↦ by
    rwa [QuotientGroup.leftRel_apply, center_eq_bot_of_charTwo k, Subgroup.mem_bot,
      inv_mul_eq_one] at hab
  left_inv _ := rfl
  right_inv g := by induction g using QuotientGroup.induction_on with | H _ => rfl
  map_mul' _ _ := rfl

/-- Underlying homomorphism characterization of `equivPSL2OfCharTwo`. -/
theorem equivPSL2OfCharTwo_def (k : Type*) [Field k] [CharP k 2] :
    (equivPSL2OfCharTwo k).toMonoidHom = QuotientGroup.mk' (Subgroup.center SL(2, k)) := by rfl

/-- Applying `equivPSL2OfCharTwo` projects `M : SL(2, k)` to `PSL(2, k)`. -/
@[simp, grind =]
theorem equivPSL2OfCharTwo_apply (k : Type*) [Field k] [CharP k 2] (M : SL(2, k)) :
    equivPSL2OfCharTwo k M = (M : PSL(2, k)) := by rfl

/-- Evaluating `(equivPSL2OfCharTwo k).symm` on `(M : PSL(2, k))` recovers `M`. -/
@[simp, grind =]
theorem equivPSL2OfCharTwo_symm_mk (k : Type*) [Field k] [CharP k 2] (M : SL(2, k)) :
    (equivPSL2OfCharTwo k).symm (M : PSL(2, k)) = M := by rfl

/-- Over a field `k` of characteristic `2` with `4 ≤ Nat.card k`, `SL(2, k)` is simple. -/
theorem isSimpleGroup_of_four_le_natCard_charTwo {k : Type*} [Field k] [CharP k 2]
    (hk : 4 ≤ Nat.card k) : IsSimpleGroup SL(2, k) := by
  have : IsSimpleGroup PSL(2, k) :=
    Matrix.ProjectiveSpecialLinearGroup.isSimpleGroup_of_four_le_natCard hk
  exact (equivPSL2OfCharTwo k).isSimpleGroup

private lemma coe_sq_eq_trace_smul_add_one_of_charTwo {R : Type*} [CommRing R] [CharP R 2]
    (M : SL(2, R)) :
    ((M ^ 2 : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      (M : Matrix (Fin 2) (Fin 2) R).trace • (M : Matrix (Fin 2) (Fin 2) R) + 1 := by
  let A : Matrix (Fin 2) (Fin 2) R := M.val
  have hdet : A 0 0 * A 1 1 + A 0 1 * A 1 0 = 1 := by
    have hd : A.det = 1 := M.property; rwa [Matrix.det_fin_two, CharTwo.sub_eq_add] at hd
  have hbc : A 0 1 * A 1 0 = A 0 0 * A 1 1 + 1 := by
    rw [add_comm] at hdet; exact (CharTwo.add_eq_iff_eq_add.mp hdet).trans (add_comm 1 _)
  rw [sq]; change A * A = A.trace • A + 1
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;>
    simp only [Fin.isValue, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
      ↓reduceIte]
  · rw [hbc]; ring
  · ring
  · ring
  · rw [mul_comm (A 1 0) (A 0 1), hbc]; ring

/-- Over a field `k` of characteristic `2`, `M ^ 2 = 1` in `SL(2, k)` iff `M.trace = 0`. -/
theorem sq_eq_one_iff_trace_eq_zero_of_charTwo {k : Type*} [Field k] [CharP k 2]
    (M : SL(2, k)) :
    M ^ 2 = 1 ↔ (M : Matrix (Fin 2) (Fin 2) k).trace = 0 := by
  let A : Matrix (Fin 2) (Fin 2) k := M.val
  refine ⟨fun hsq ↦ ?_, fun htr ↦ Subtype.ext ?_⟩
  · have hmat : A.trace • A + 1 = 1 := by
      rw [← coe_sq_eq_trace_smul_add_one_of_charTwo M]; simpa using congrArg Subtype.val hsq
    by_contra htr
    have hA0 : A = 0 := by
      ext i j
      have hij : A.trace * A i j + (1 : Matrix (Fin 2) (Fin 2) k) i j =
          (1 : Matrix (Fin 2) (Fin 2) k) i j := congrFun (congrFun hmat i) j
      exact (mul_eq_zero.mp (add_eq_right.mp hij)).resolve_left htr
    have hdet : A.det = 1 := M.property
    rw [hA0, Matrix.det_zero] at hdet; exact zero_ne_one hdet
  · rw [coe_sq_eq_trace_smul_add_one_of_charTwo, htr, zero_smul, zero_add, coe_one]

end Matrix.SpecialLinearGroup

namespace Matrix.ProjectiveSpecialLinearGroup

/-- Over a finite field `k` of characteristic `2`, `toPGL` defines an isomorphism
`PSL(2, k) ≃* PGL(2, k)` via Frobenius surjectivity. -/
noncomputable def equivPGL2OfCharTwo (k : Type*) [Field k] [Finite k] [CharP k 2] :
    PSL(2, k) ≃* PGL(2, k) :=
  MulEquiv.ofBijective toPGL ⟨toPGL_injective, toPGL_surj_of_roots fun r ↦ by
    obtain ⟨x, hx⟩ := Finite.surjective_of_injective (CharTwo.sq_injective (R := k)) (r : k)
    have hx0 : x ≠ 0 := fun h ↦ r.ne_zero (by simpa [h] using hx.symm)
    exact ⟨Units.mk0 x hx0, Units.ext (by simpa [Fintype.card_fin] using hx)⟩⟩

/-- Underlying homomorphism characterization of `equivPGL2OfCharTwo`. -/
theorem equivPGL2OfCharTwo_def (k : Type*) [Field k] [Finite k] [CharP k 2] :
    (equivPGL2OfCharTwo k).toMonoidHom = toPGL := by
  rfl

/-- Applying `equivPGL2OfCharTwo` evaluates `toPGL`. -/
@[simp, grind =]
theorem equivPGL2OfCharTwo_apply (k : Type*) [Field k] [Finite k] [CharP k 2]
    (g : PSL(2, k)) :
    equivPGL2OfCharTwo k g = toPGL g := by
  rfl

/-- Over a finite field `k` of characteristic `2` of cardinality `q = Nat.card k`,
`|PSL(2, k)| = q (q² - 1)`. -/
theorem natCard_fin_two_of_charTwo (k : Type*) [Field k] [Finite k] [CharP k 2] :
    Nat.card PSL(2, k) = Nat.card k * (Nat.card k ^ 2 - 1) :=
  (Nat.card_congr (Matrix.SpecialLinearGroup.equivPSL2OfCharTwo k).symm.toEquiv).trans
    (Matrix.SpecialLinearGroup.natCard_fin_two k)

private lemma exists_injective_toPerm_fin_of_natCard (k : Type*) [Field k] [Finite k] {n : ℕ}
    (hcard : Nat.card k + 1 = n) :
    ∃ φ : PSL(2, k) →* Equiv.Perm (Fin n), Function.Injective φ := by
  classical
  have _ : Fintype k := Fintype.ofFinite k
  have hcard_pt : Fintype.card (OnePoint k) = n := by
    change Fintype.card (Option k) = n
    rw [Fintype.card_option, ← Nat.card_eq_fintype_card, hcard]
  let e_pt : OnePoint k ≃ Fin n := Fintype.equivFinOfCardEq hcard_pt
  refine ⟨e_pt.permCongrHom.toMonoidHom.comp (MulAction.toPermHom PSL(2, k) (OnePoint k)), ?_⟩
  exact e_pt.permCongrHom.injective.comp
    (MulAction.toPerm_injective (α := PSL(2, k)) (β := OnePoint k))

/-- Over a finite field `k` of cardinality `2`, `PSL(2, k) ≃* Equiv.Perm (Fin 3)`. -/
theorem mulEquiv_perm_fin_three_of_natCard_eq_two {k : Type*} [Field k] [Finite k] [CharP k 2]
    (hcard : Nat.card k = 2) :
    Nonempty (PSL(2, k) ≃* Equiv.Perm (Fin 3)) := by
  obtain ⟨φ, hφ_inj⟩ := exists_injective_toPerm_fin_of_natCard k (n := 3) (by omega)
  have hpsl_card : Nat.card PSL(2, k) = 6 := by rw [natCard_fin_two_of_charTwo k, hcard]; norm_num
  have hperm_card : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  have _ : Fintype PSL(2, k) := Fintype.ofFinite PSL(2, k)
  exact ⟨MulEquiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr
    ⟨hφ_inj, by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hpsl_card, hperm_card]⟩)⟩

/-! ### 3. Involutions, Fixed Points on `ℙ¹`, and `2`-Subgroups in Characteristic `2` -/

/-- Over a field `k` of characteristic `2`, `(M : PSL(2, k)) ^ 2 = 1` iff `M.trace = 0`. -/
theorem mk_sq_eq_one_iff_trace_eq_zero_of_charTwo {k : Type*} [Field k] [CharP k 2]
    (M : SL(2, k)) :
    (M : PSL(2, k)) ^ 2 = 1 ↔ (M : Matrix (Fin 2) (Fin 2) k).trace = 0 := by
  rw [← Matrix.SpecialLinearGroup.equivPSL2OfCharTwo_apply, ← map_pow,
    MulEquiv.map_eq_one_iff, Matrix.SpecialLinearGroup.sq_eq_one_iff_trace_eq_zero_of_charTwo]

/-- Over a field `k` of characteristic `2`, `(M : PSL(2, k)) ≠ 1` has order `2` iff
`M.trace = 0`. -/
theorem orderOf_mk_eq_two_iff_trace_eq_zero_of_charTwo {k : Type*} [Field k] [CharP k 2]
    {M : SL(2, k)} (hM : (M : PSL(2, k)) ≠ 1) :
    orderOf (M : PSL(2, k)) = 2 ↔ (M : Matrix (Fin 2) (Fin 2) k).trace = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← mk_sq_eq_one_iff_trace_eq_zero_of_charTwo]
  refine ⟨fun h ↦ ?_, fun h ↦ orderOf_eq_prime h hM⟩
  have hpow := pow_orderOf_eq_one (M : PSL(2, k)); rwa [h] at hpow

/-- Over a commutative ring `R` of characteristic `2`, `(upperRightHom x) ^ 2 = 1`. -/
theorem upperRightHom_sq_eq_one_of_charTwo {R : Type*} [CommRing R] [CharP R 2] (x : R) :
    (upperRightHom x : PSL(2, R)) ^ 2 = 1 := by
  rw [sq, ← AddChar.map_add_eq_mul, CharTwo.add_self_eq_zero, AddChar.map_zero_eq_one]

/-- Over a field `k` of characteristic `2`, `g ^ (2 ^ r) = 1` in `PSL(2, k)` implies `g ^ 2 = 1`. -/
theorem sq_eq_one_of_pow_two_pow_eq_one_charTwo {k : Type*} [Field k] [CharP k 2]
    {g : PSL(2, k)} {r : ℕ} (hpow : g ^ (2 ^ r) = 1) :
    g ^ 2 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e := Matrix.SpecialLinearGroup.equivPSL2OfCharTwo k
  let M : SL(2, k) := e.symm g
  have hMg : (M : PSL(2, k)) = g := e.apply_symm_apply g
  have hMpow : M ^ (2 ^ r) = 1 := e.injective <| by
    rw [map_pow, map_one, Matrix.SpecialLinearGroup.equivPSL2OfCharTwo_apply, hMg, hpow]
  have htr : (M : Matrix (Fin 2) (Fin 2) k).trace = 0 := by
    rw [Matrix.SpecialLinearGroup.trace_eq_two_of_pow_char_pow_eq_one 2 hMpow, CharTwo.two_eq_zero]
  rw [← hMg]; exact (mk_sq_eq_one_iff_trace_eq_zero_of_charTwo M).mpr htr

/-- Over a field `k` of characteristic `2`, every `g ≠ 1` with `g ^ (2 ^ r) = 1` has order `2`. -/
theorem orderOf_eq_two_of_pow_two_pow_eq_one_charTwo {k : Type*} [Field k] [CharP k 2]
    {g : PSL(2, k)} (hg1 : g ≠ 1) {r : ℕ} (hpow : g ^ (2 ^ r) = 1) :
    orderOf g = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime (sq_eq_one_of_pow_two_pow_eq_one_charTwo hpow) hg1

/-- Over a field `k` of characteristic `2`, every `2`-subgroup `P ≤ PSL(2, k)` is commutative. -/
theorem isMulCommutative_of_isPGroup_two_charTwo {k : Type*} [Field k] [CharP k 2]
    {P : Subgroup PSL(2, k)} (hP : IsPGroup 2 P) :
    IsMulCommutative P := by
  have hsq : ∀ a : P, a * a = 1 := fun a ↦ by
    obtain ⟨r, hr⟩ := hP a
    have hpow : (a : PSL(2, k)) ^ (2 ^ r) = 1 := by simpa using congrArg Subtype.val hr
    exact Subtype.ext (by simpa [sq] using sq_eq_one_of_pow_two_pow_eq_one_charTwo hpow)
  refine ⟨⟨fun a b ↦ ?_⟩⟩
  calc
    a * b = (b * b) * (a * b) * (a * a) := by rw [hsq b, hsq a]; group
    _ = b * (b * a * (b * a)) * a := by group
    _ = b * a := by rw [hsq (b * a)]; group

/-- Over a field `k` of characteristic `2`, any element `g : PSL(2, k)` commuting with an
involution `x ≠ 1` (`x ^ 2 = 1`) satisfies `g ^ 2 = 1`. -/
theorem sq_eq_one_of_commute_of_sq_eq_one_charTwo {k : Type*} [Field k] [CharP k 2]
    {g x : PSL(2, k)} (hx1 : x ≠ 1) (hx2 : x ^ 2 = 1) (hcomm : Commute g x) :
    g ^ 2 = 1 := by
  let e := Matrix.SpecialLinearGroup.equivPSL2OfCharTwo k
  let M : SL(2, k) := e.symm g; let X : SL(2, k) := e.symm x
  let A : Matrix (Fin 2) (Fin 2) k := M.val; let B : Matrix (Fin 2) (Fin 2) k := X.val
  have hMg : (M : PSL(2, k)) = g := e.apply_symm_apply g
  have hXx : (X : PSL(2, k)) = x := e.apply_symm_apply x
  have hX1 : X ≠ 1 := fun h ↦ hx1 (by rw [← hXx, h, QuotientGroup.mk_one])
  have hBtr : B 0 0 + B 1 1 = 0 :=
    Matrix.trace_fin_two B ▸ (mk_sq_eq_one_iff_trace_eq_zero_of_charTwo X).mp (hXx.symm ▸ hx2)
  have hBd : B 1 1 = B 0 0 := (CharTwo.add_eq_zero.mp hBtr).symm
  have hAB : A * B = B * A := congrArg Subtype.val
    (by dsimp only [M, X]; rw [← map_mul, ← map_mul, hcomm.eq] : M * X = X * M)
  rw [← hMg, mk_sq_eq_one_iff_trace_eq_zero_of_charTwo, Matrix.trace_fin_two]
  change A 0 0 + A 1 1 = 0; by_contra htr
  have h01 : B 0 1 * (A 0 0 + A 1 1) = 0 := by
    have h := congrFun (congrFun hAB 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, hBd] at h
    have h' : A 0 0 * B 0 1 = B 0 1 * A 1 1 :=
      add_right_cancel (b := A 0 1 * B 0 0) (by rw [h, mul_comm (B 0 0) (A 0 1), add_comm])
    calc B 0 1 * (A 0 0 + A 1 1) = A 0 0 * B 0 1 + B 0 1 * A 1 1 := by ring
      _ = 0 := by rw [h', CharTwo.add_self_eq_zero]
  have h10 : B 1 0 * (A 0 0 + A 1 1) = 0 := by
    have h := congrFun (congrFun hAB 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, hBd] at h
    have h' : A 1 1 * B 1 0 = B 1 0 * A 0 0 :=
      add_left_cancel (a := A 1 0 * B 0 0) (by rw [h, mul_comm (B 0 0) (A 1 0), add_comm])
    calc B 1 0 * (A 0 0 + A 1 1) = B 1 0 * A 0 0 + A 1 1 * B 1 0 := by ring
      _ = 0 := by rw [h', CharTwo.add_self_eq_zero]
  have hB01 : B 0 1 = 0 := (mul_eq_zero.mp h01).resolve_right htr
  have hB10 : B 1 0 = 0 := (mul_eq_zero.mp h10).resolve_right htr
  have hd : B.det = 1 := X.property
  rw [Matrix.det_fin_two, hBd, hB01, hB10, mul_zero, sub_zero, ← sq] at hd
  have hB00 : B 0 0 = 1 := CharTwo.sq_injective (by simpa using hd)
  refine hX1 (Subtype.ext ?_)
  ext i j; fin_cases i <;> fin_cases j <;> simp [B, hBd, hB00, hB01, hB10]

/-- Over a field `k` of characteristic `2`, any finite-order `g : PSL(2, k)` with `g ^ 2 ≠ 1` has
odd order. -/
theorem odd_orderOf_of_sq_ne_one_charTwo {k : Type*} [Field k] [CharP k 2]
    {g : PSL(2, k)} (hg2 : g ^ 2 ≠ 1) (hfin : IsOfFinOrder g) :
    Odd (orderOf g) := by
  by_contra hnot
  obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hnot
  have hm2 : orderOf g = 2 * m := by omega
  have hord_pos : 0 < orderOf g := hfin.orderOf_pos
  have hm_pos : 0 < m := by omega
  let x : PSL(2, k) := g ^ m
  have hord_x : orderOf x = 2 := by
    dsimp only [x]
    rw [orderOf_pow' g hm_pos.ne', hm2, Nat.gcd_eq_right ⟨2, by ring⟩, Nat.mul_div_cancel _ hm_pos]
  have hx1 : x ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hord_x; omega
  have hx2 : x ^ 2 = 1 := by have hpow := pow_orderOf_eq_one x; rwa [hord_x] at hpow
  exact hg2 (sq_eq_one_of_commute_of_sq_eq_one_charTwo hx1 hx2 ((Commute.refl g).pow_right m))

/-- Over a field `k` of characteristic `2`, an involution `g ≠ 1` fixing `∞ : OnePoint k` is a
nonzero upper translation `upperRightHom c` (`c ≠ 0`). -/
theorem exists_eq_upperRightHom_of_sq_eq_one_smul_infty {k : Type*} [Field k] [DecidableEq k]
    [CharP k 2] {g : PSL(2, k)} (hg1 : g ≠ 1) (hg2 : g ^ 2 = 1)
    (hinf : g • (∞ : OnePoint k) = ∞) :
    ∃ c : k, c ≠ 0 ∧ g = upperRightHom c := by
  let M : SL(2, k) := (Matrix.SpecialLinearGroup.equivPSL2OfCharTwo k).symm g
  have hMg : (M : PSL(2, k)) = g :=
    (Matrix.SpecialLinearGroup.equivPSL2OfCharTwo k).apply_symm_apply g
  have h10 : M 1 0 = 0 := by rwa [← hMg, mk_smul_infty_eq_infty_iff] at hinf
  have htr : M 0 0 + M 1 1 = 0 := by
    rw [← Matrix.trace_fin_two]
    exact (mk_sq_eq_one_iff_trace_eq_zero_of_charTwo M).mp (by rwa [hMg])
  have hgeq : g = upperRightHom (M 0 0 * M 0 1) :=
    hMg ▸ mk_eq_upperRightHom M h10 (CharTwo.add_eq_zero.mp htr)
  refine ⟨M 0 0 * M 0 1, fun hc0 ↦ hg1 ?_, hgeq⟩
  rw [hgeq, hc0, AddChar.map_zero_eq_one]

private lemma mk_smul_coe_eq_coe_iff_quad {k : Type*} [Field k] [DecidableEq k]
    (M : SL(2, k)) (z : k) :
    (M : PSL(2, k)) • (z : OnePoint k) = (z : OnePoint k) ↔
      M.val 1 0 * z ^ 2 + (M.val 1 1 - M.val 0 0) * z - M.val 0 1 = 0 := by
  let A : Matrix (Fin 2) (Fin 2) k := M.val
  change (M : PSL(2, k)) • (z : OnePoint k) = (z : OnePoint k) ↔
    A 1 0 * z ^ 2 + (A 1 1 - A 0 0) * z - A 0 1 = 0
  rw [OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
  simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
  by_cases hden : A 1 0 * z + A 1 1 = 0
  · simp only [A, hden, ↓reduceIte, OnePoint.infty_ne_coe, false_iff]
    intro hquad
    have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
      have hd : A.det = 1 := M.property; rwa [Matrix.det_fin_two] at hd
    have h11 : A 1 1 = -(A 1 0 * z) := eq_neg_of_add_eq_zero_right hden
    have h01 : A 0 1 = A 1 0 * z ^ 2 + (A 1 1 - A 0 0) * z := (sub_eq_zero.mp hquad).symm
    have hzero : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0 := by rw [h01]; rw [h11]; ring
    exact one_ne_zero (hdet.symm.trans hzero)
  · simp only [A, hden, ↓reduceIte, OnePoint.coe_eq_coe]
    rw [div_eq_iff hden]
    exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩

private lemma existsUnique_smul_eq_self_of_sq_eq_one_of_surjective_sq {k : Type*} [Field k]
    [DecidableEq k] [CharP k 2] (hsq : Function.Surjective fun x : k ↦ x ^ 2)
    {g : PSL(2, k)} (hg1 : g ≠ 1) (hg2 : g ^ 2 = 1) :
    ∃! x : OnePoint k, g • x = x := by
  let M : SL(2, k) := (Matrix.SpecialLinearGroup.equivPSL2OfCharTwo k).symm g
  let A : Matrix (Fin 2) (Fin 2) k := M.val
  have hMg : (M : PSL(2, k)) = g :=
    (Matrix.SpecialLinearGroup.equivPSL2OfCharTwo k).apply_symm_apply g
  have hM1 : M ≠ 1 := fun h ↦ hg1 (by rw [← hMg, h, QuotientGroup.mk_one])
  have htr : A 0 0 + A 1 1 = 0 := by
    rw [← Matrix.trace_fin_two]
    exact (mk_sq_eq_one_iff_trace_eq_zero_of_charTwo M).mp (by rwa [hMg])
  have hd : A 1 1 = A 0 0 := (CharTwo.add_eq_zero.mp htr).symm
  have hquad_iff : ∀ z : k, g • (z : OnePoint k) = (z : OnePoint k) ↔ A 1 0 * z ^ 2 = A 0 1 := by
    intro z; rw [← hMg, mk_smul_coe_eq_coe_iff_quad]
    change A 1 0 * z ^ 2 + (A 1 1 - A 0 0) * z - A 0 1 = 0 ↔ A 1 0 * z ^ 2 = A 0 1
    rw [hd, sub_self, zero_mul, add_zero, CharTwo.sub_eq_add, CharTwo.add_eq_zero]
  by_cases hc : A 1 0 = 0
  · have hinf : g • (∞ : OnePoint k) = ∞ := by rw [← hMg, mk_smul_infty_eq_infty_iff]; exact hc
    have hb0 : A 0 1 ≠ 0 := fun hb ↦ hM1 <| Subtype.ext <| by
      have ha_sq : A 0 0 ^ 2 = 1 := by
        have hdet : A.det = 1 := M.property
        rw [Matrix.det_fin_two, hd, hc, hb] at hdet; linear_combination hdet
      have ha1 : A 0 0 = 1 := CharTwo.sq_injective (by simpa using ha_sq)
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, hd, ha1, hb, hc]
    refine ⟨∞, hinf, fun x hx ↦ ?_⟩
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z =>
      have hz := (hquad_iff z).mp hx
      rw [hc, zero_mul] at hz; exact absurd hz.symm hb0
  · obtain ⟨z₀, hz₀⟩ := hsq (A 0 1 / A 1 0)
    dsimp only at hz₀
    have hz₀_fix : g • (z₀ : OnePoint k) = (z₀ : OnePoint k) :=
      (hquad_iff z₀).mpr (by rw [hz₀, mul_div_cancel₀ _ hc])
    refine ⟨(z₀ : OnePoint k), hz₀_fix, fun x hx ↦ ?_⟩
    induction x using OnePoint.rec with
    | infty => rw [← hMg, mk_smul_infty_eq_infty_iff] at hx; exact absurd hx hc
    | coe z =>
      congr 1; refine CharTwo.sq_injective ?_; dsimp only
      rw [hz₀, eq_div_iff hc, mul_comm]; exact (hquad_iff z).mp hx

/-- Over a finite field `k` of characteristic `2`, every involution `g ≠ 1` (`g ^ 2 = 1`) in
`PSL(2, k)` fixes a unique point of `OnePoint k`. -/
theorem existsUnique_smul_eq_self_of_sq_eq_one_charTwo {k : Type*} [Field k] [Finite k]
    [DecidableEq k] [CharP k 2] {g : PSL(2, k)} (hg1 : g ≠ 1) (hg2 : g ^ 2 = 1) :
    ∃! x : OnePoint k, g • x = x :=
  existsUnique_smul_eq_self_of_sq_eq_one_of_surjective_sq
    (Finite.surjective_of_injective CharTwo.sq_injective) hg1 hg2

/-- Over a finite field `k` of characteristic `2`, every involution `g ≠ 1` (`g ^ 2 = 1`) in
`PSL(2, k)` conjugates to `upperRightHom c` for some `c ≠ 0`. -/
theorem exists_conj_upperRightHom_of_sq_eq_one_charTwo {k : Type*} [Field k] [Finite k]
    [CharP k 2] {g : PSL(2, k)} (hg1 : g ≠ 1) (hg2 : g ^ 2 = 1) :
    ∃ (σ : PSL(2, k)) (c : k), c ≠ 0 ∧ σ⁻¹ * g * σ = upperRightHom c := by
  classical
  obtain ⟨x₀, hx₀, -⟩ := existsUnique_smul_eq_self_of_sq_eq_one_charTwo hg1 hg2
  obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq PSL(2, k) (∞ : OnePoint k) x₀
  have hconj1 : σ⁻¹ * g * σ ≠ 1 := fun h ↦ hg1 (by
    have h' := congrArg (fun y ↦ σ * y * σ⁻¹) h; simpa [mul_assoc] using h')
  have hconj2 : (σ⁻¹ * g * σ) ^ 2 = 1 := by
    calc (σ⁻¹ * g * σ) ^ 2 = σ⁻¹ * g ^ 2 * σ := by simp only [sq]; group
      _ = 1 := by rw [hg2]; group
  have hconj_inf : (σ⁻¹ * g * σ) • (∞ : OnePoint k) = ∞ := by
    rw [mul_smul, mul_smul, hσ, hx₀, ← hσ, inv_smul_smul]
  obtain ⟨c, hc0, hceq⟩ := exists_eq_upperRightHom_of_sq_eq_one_smul_infty hconj1 hconj2 hconj_inf
  exact ⟨σ, c, hc0, hceq⟩

/-- Over a finite field `k` of characteristic `2`, every `2`-subgroup `P ≤ PSL(2, k)` conjugates
into `upperUnipotent k`. -/
theorem exists_conj_le_upperUnipotent_of_isPGroup_charTwo {k : Type*} [Field k] [Finite k]
    [CharP k 2] {P : Subgroup PSL(2, k)} (hP : IsPGroup 2 P) :
    ∃ σ : PSL(2, k), P.map (MulAut.conj σ⁻¹).toMonoidHom ≤ upperUnipotent k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases hbot : P = ⊥
  · exact ⟨1, by simp [hbot]⟩
  have _ : Nontrivial P := (Subgroup.nontrivial_iff_ne_bot P).mpr hbot
  have _ : Nontrivial (Subgroup.center P) := hP.center_nontrivial
  obtain ⟨⟨z, hzZ⟩, hz_ne⟩ := exists_ne (1 : Subgroup.center P)
  have hz_psl_ne : (z : PSL(2, k)) ≠ 1 := fun h ↦ hz_ne (Subtype.ext (Subtype.ext h))
  obtain ⟨r, hr⟩ := hP z
  have hz_sq : (z : PSL(2, k)) ^ 2 = 1 :=
    sq_eq_one_of_pow_two_pow_eq_one_charTwo (r := r) (by simpa using congrArg Subtype.val hr)
  obtain ⟨σ, c, hc0, hz_conj⟩ := exists_conj_upperRightHom_of_sq_eq_one_charTwo hz_psl_ne hz_sq
  refine ⟨σ, fun _ ⟨g, hgP, hge⟩ ↦ hge ▸ ?_⟩
  have hcomm_psl : g * (z : PSL(2, k)) = (z : PSL(2, k)) * g :=
    congrArg Subtype.val (Subgroup.mem_center_iff.mp hzZ ⟨g, hgP⟩)
  have hcomm_conj : Commute (σ⁻¹ * g * σ) (upperRightHom c) := by
    rw [← hz_conj, Commute, SemiconjBy]
    calc (σ⁻¹ * g * σ) * (σ⁻¹ * (z : PSL(2, k)) * σ) = σ⁻¹ * (g * (z : PSL(2, k))) * σ := by group
      _ = (σ⁻¹ * (z : PSL(2, k)) * σ) * (σ⁻¹ * g * σ) := by rw [hcomm_psl]; group
  obtain ⟨y, hy⟩ := exists_eq_upperRightHom_of_commute hc0 hcomm_conj
  exact mem_upperUnipotent_iff.mpr ⟨y, by simpa [MulAut.conj_apply] using hy.symm⟩

/-- Over a finite field `k` of characteristic `2`, every `2`-subgroup `P ≤ PSL(2, k)` with
`Nat.card P = Nat.card k` is conjugate to `upperUnipotent k`. -/
theorem exists_conj_eq_upperUnipotent_of_natCard_charTwo {k : Type*} [Field k] [Finite k]
    [CharP k 2] {P : Subgroup PSL(2, k)} (hP : IsPGroup 2 P) (hcard : Nat.card P = Nat.card k) :
    ∃ σ : PSL(2, k), P.map (MulAut.conj σ⁻¹).toMonoidHom = upperUnipotent k := by
  obtain ⟨σ, hle⟩ := exists_conj_le_upperUnipotent_of_isPGroup_charTwo hP
  refine ⟨σ, Subgroup.eq_of_le_of_card_ge hle ?_⟩
  rw [Nat.card_congr (P.equivMapOfInjective _ (MulAut.conj σ⁻¹).injective).symm.toEquiv,
    hcard, natCard_upperUnipotent]

/-- Over any field `k`, if `g * upperRightHom c * g⁻¹ ∈ upperUnipotent k` with `c ≠ 0`, then `g`
fixes `∞ : OnePoint k`. -/
theorem smul_infty_eq_infty_of_conj_mem_upperUnipotent {k : Type*} [Field k] [DecidableEq k]
    {g : PSL(2, k)} {c : k} (hc : c ≠ 0) (hconj : g * upperRightHom c * g⁻¹ ∈ upperUnipotent k) :
    g • (∞ : OnePoint k) = ∞ := by
  obtain ⟨d, hd⟩ := mem_upperUnipotent_iff.mp hconj
  have hd0 : d ≠ 0 := fun h0 ↦ hc <| upperRightHom_injective <| by
    rw [h0, AddChar.map_zero_eq_one] at hd
    have h' := congrArg (fun y ↦ g⁻¹ * y * g) hd.symm
    exact (by simpa [mul_assoc] using h' : upperRightHom c = 1).trans
      (AddChar.map_zero_eq_one upperRightHom).symm
  have hfix : upperRightHom d • (g • (∞ : OnePoint k)) = g • (∞ : OnePoint k) := by
    rw [hd, mul_smul, mul_smul, inv_smul_smul, upperRightHom_smul_infty]
  induction hpt : g • (∞ : OnePoint k) using OnePoint.rec with
  | infty => rfl
  | coe z =>
    rw [hpt, upperRightHom_smul_coe, OnePoint.coe_eq_coe] at hfix
    exact absurd (add_left_cancel (hfix.trans (add_zero z).symm)) hd0

/-- Over an algebraically closed field `K` of characteristic `2`, any `g ≠ 1` in `PSL(2, K)` fixes
`1` point of `OnePoint K` if `g ^ 2 = 1` and `2` points if `g ^ 2 ≠ 1`. -/
theorem natCard_fixedBy_charTwo_algClosed {K : Type*} [Field K] [DecidableEq K]
    [IsAlgClosed K] [CharP K 2] {g : PSL(2, K)} (hg : g ≠ 1) :
    (g ^ 2 = 1 → Nat.card (MulAction.fixedBy (OnePoint K) g) = 1) ∧
    (g ^ 2 ≠ 1 → Nat.card (MulAction.fixedBy (OnePoint K) g) = 2) := by
  refine ⟨fun hg2 ↦ ?_, fun hg2 ↦ ?_⟩
  · have hsq : Function.Surjective fun x : K ↦ x ^ 2 := fun y ↦
      let ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq y (by decide : 0 < 2)
      ⟨x, by simpa [sq] using hx⟩
    obtain ⟨x₀, hx₀, huniq⟩ := existsUnique_smul_eq_self_of_sq_eq_one_of_surjective_sq hsq hg hg2
    have hset : MulAction.fixedBy (OnePoint K) g = {x₀} :=
      Set.ext fun x ↦ ⟨fun hx ↦ huniq x hx, fun hx ↦ hx ▸ hx₀⟩
    rw [hset, Nat.card_coe_set_eq, Set.ncard_singleton]
  · let M : SL(2, K) := (Matrix.SpecialLinearGroup.equivPSL2OfCharTwo K).symm g
    let A : Matrix (Fin 2) (Fin 2) K := M.val
    have hMg : (M : PSL(2, K)) = g :=
      (Matrix.SpecialLinearGroup.equivPSL2OfCharTwo K).apply_symm_apply g
    let t : K := A 0 0 + A 1 1
    have ht0 : t ≠ 0 := fun ht ↦ hg2 <| by
      rw [← hMg, mk_sq_eq_one_iff_trace_eq_zero_of_charTwo, Matrix.trace_fin_two]; exact ht
    have hquad_iff : ∀ z : K,
        g • (z : OnePoint K) = (z : OnePoint K) ↔ A 1 0 * z ^ 2 + t * z = A 0 1 := fun z ↦ by
      rw [← hMg, mk_smul_coe_eq_coe_iff_quad]
      change A 1 0 * z ^ 2 + (A 1 1 - A 0 0) * z - A 0 1 = 0 ↔ A 1 0 * z ^ 2 + t * z = A 0 1
      rw [CharTwo.sub_eq_add (A 1 1) (A 0 0), add_comm (A 1 1) (A 0 0), CharTwo.sub_eq_add,
        CharTwo.add_eq_zero]
    by_cases hc : A 1 0 = 0
    · have hinf : g • (∞ : OnePoint K) = ∞ := (mk_smul_infty_eq_infty_iff M).mpr hc |> (hMg ▸ ·)
      let z₀ : K := A 0 1 / t
      have hset : MulAction.fixedBy (OnePoint K) g = {∞, (z₀ : OnePoint K)} := by
        ext x; simp only [MulAction.mem_fixedBy, Set.mem_insert_iff, Set.mem_singleton_iff]
        induction x using OnePoint.rec with
        | infty => exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hinf⟩
        | coe z =>
          simp only [OnePoint.coe_ne_infty, OnePoint.coe_eq_coe, false_or, hquad_iff, hc,
            zero_mul, zero_add]
          exact ⟨fun hz ↦ by dsimp only [z₀]; rw [← hz, mul_div_cancel_left₀ z ht0],
            fun hz ↦ by rw [hz]; exact mul_div_cancel₀ _ ht0⟩
      rw [hset, Nat.card_coe_set_eq, Set.ncard_pair (OnePoint.infty_ne_coe z₀)]
    · let p : Polynomial K := Polynomial.C 1 * Polynomial.X ^ 2 +
        Polynomial.C (t / A 1 0) * Polynomial.X + Polynomial.C (A 0 1 / A 1 0)
      have hp_deg : p.degree = 2 := Polynomial.degree_quadratic (one_ne_zero (α := K))
      obtain ⟨z₁, hz₁_root⟩ := IsAlgClosed.exists_root p (by rw [hp_deg]; decide)
      have hz₁_eq : z₁ ^ 2 + (t / A 1 0) * z₁ = A 0 1 / A 1 0 :=
        CharTwo.add_eq_zero.mp (by simpa [p] using hz₁_root)
      let z₂ : K := z₁ + t / A 1 0
      have hz₁₂ : z₁ ≠ z₂ := fun h ↦ div_ne_zero ht0 hc <| by
        have h' := congrArg (z₁ + ·) h.symm; dsimp only [z₂] at h'
        rwa [CharTwo.add_cancel_left, CharTwo.add_self_eq_zero] at h'
      have hset : MulAction.fixedBy (OnePoint K) g = {(z₁ : OnePoint K), (z₂ : OnePoint K)} := by
        ext x; simp only [MulAction.mem_fixedBy, Set.mem_insert_iff, Set.mem_singleton_iff]
        induction x using OnePoint.rec with
        | infty =>
          simp only [OnePoint.infty_ne_coe, or_self, iff_false]
          rw [← hMg, mk_smul_infty_eq_infty_iff]; exact hc
        | coe z =>
          simp only [OnePoint.coe_eq_coe, hquad_iff]
          have hdiv : A 1 0 * z ^ 2 + t * z = A 0 1 ↔
              z ^ 2 + (t / A 1 0) * z = A 0 1 / A 1 0 := ⟨fun h ↦ (eq_div_iff hc).mpr <| by
            calc (z ^ 2 + t / A 1 0 * z) * A 1 0 =
                A 1 0 * z ^ 2 + (t / A 1 0 * A 1 0) * z := by ring
              _ = A 0 1 := by rw [div_mul_cancel₀ _ hc, h], fun h ↦ by
            calc A 1 0 * z ^ 2 + t * z = A 1 0 * (z ^ 2 + t / A 1 0 * z) := by
                  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hc]
              _ = A 0 1 := by rw [h, mul_div_cancel₀ _ hc]⟩
          rw [hdiv]
          exact TauCeti.sq_add_mul_eq_iff_of_charTwo hz₁_eq
      rw [hset, Nat.card_coe_set_eq, Set.ncard_pair (OnePoint.coe_injective.ne hz₁₂)]

end Matrix.ProjectiveSpecialLinearGroup

/-! ### 4. Four-Element Subfield and Serre's Characteristic-Two Subgroup Criteria -/

namespace Matrix.SpecialLinearGroup

private lemma subfieldFour_add_mem {k : Type*} [Field k] [CharP k 2] (w : k)
    {a b : k} (ha : a = 0 ∨ a = 1 ∨ a = w ∨ a = w + 1)
    (hb : b = 0 ∨ b = 1 ∨ b = w ∨ b = w + 1) :
    a + b = 0 ∨ a + b = 1 ∨ a + b = w ∨ a + b = w + 1 := by
  rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;> rw [ha, hb]
  all_goals
    simp [CharTwo.add_self_eq_zero, CharTwo.add_cancel_left, CharTwo.add_cancel_right,
      add_comm 1 w, add_comm 1 (w + 1), add_comm (w + 1) w]

private lemma subfieldFour_mul_mem {k : Type*} [Field k] [CharP k 2] {w : k}
    (hw : w ^ 2 + w = 1) {a b : k} (ha : a = 0 ∨ a = 1 ∨ a = w ∨ a = w + 1)
    (hb : b = 0 ∨ b = 1 ∨ b = w ∨ b = w + 1) :
    a * b = 0 ∨ a * b = 1 ∨ a * b = w ∨ a * b = w + 1 := by
  have hw_sq : w * w = w + 1 := by
    rw [← sq]; exact (CharTwo.add_eq_iff_eq_add.mp hw).trans (add_comm 1 w)
  have hw_mul : w * (w + 1) = 1 := by linear_combination hw
  have hw1_sq : (w + 1) * (w + 1) = w := by
    calc
      (w + 1) * (w + 1) = w * w + (w + w) + 1 := by ring
      _ = w := by rw [hw_sq, CharTwo.add_self_eq_zero, add_zero, CharTwo.add_cancel_right]
  rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;> rw [ha, hb]
  all_goals simp [hw_sq, hw_mul, hw1_sq, mul_comm (w + 1) w]

private lemma subfieldFour_inv_mem {k : Type*} [Field k] {w : k}
    (hw : w ^ 2 + w = 1) {a : k} (ha : a = 0 ∨ a = 1 ∨ a = w ∨ a = w + 1) :
    a⁻¹ = 0 ∨ a⁻¹ = 1 ∨ a⁻¹ = w ∨ a⁻¹ = w + 1 := by
  have hw_mul : w * (w + 1) = 1 := by linear_combination hw
  rcases ha with ha | ha | ha | ha <;> rw [ha]
  exacts [Or.inl (by simp), Or.inr (Or.inl (by simp)),
    Or.inr (Or.inr (Or.inr (inv_eq_of_mul_eq_one_right hw_mul))),
    Or.inr (Or.inr (Or.inl (inv_eq_of_mul_eq_one_left hw_mul)))]

/-- Given `x : k` satisfying `x ^ 2 + x = 1` over a field `k` of characteristic `2`, the `4`-element
subfield `{0, 1, x, x + 1}` of `k`. -/
def subfieldOfSqAddEqOne {k : Type*} [Field k] [CharP k 2] {x : k}
    (hx : x ^ 2 + x = 1) : Subfield k where
  carrier := {y : k | y = 0 ∨ y = 1 ∨ y = x ∨ y = x + 1}
  zero_mem' := Or.inl rfl
  one_mem' := Or.inr (Or.inl rfl)
  add_mem' ha hb := subfieldFour_add_mem _ ha hb
  neg_mem' ha := by rwa [CharTwo.neg_eq]
  mul_mem' ha hb := subfieldFour_mul_mem hx ha hb
  inv_mem' _ ha := subfieldFour_inv_mem hx ha

/-- Carrier characterization of `Matrix.SpecialLinearGroup.subfieldOfSqAddEqOne`. -/
theorem subfieldOfSqAddEqOne_def {k : Type*} [Field k] [CharP k 2] {x : k} (hx : x ^ 2 + x = 1) :
    (subfieldOfSqAddEqOne hx : Set k) = {y : k | y = 0 ∨ y = 1 ∨ y = x ∨ y = x + 1} := by rfl

/-- Membership criterion for `Matrix.SpecialLinearGroup.subfieldOfSqAddEqOne`. -/
@[simp, grind =]
theorem mem_subfieldOfSqAddEqOne_iff {k : Type*} [Field k] [CharP k 2] {x : k}
    (hx : x ^ 2 + x = 1) {y : k} :
    y ∈ subfieldOfSqAddEqOne hx ↔ y = 0 ∨ y = 1 ∨ y = x ∨ y = x + 1 := by rfl

private noncomputable def finFourEquivSubfieldOfSqAddEqOne {k : Type*} [Field k] [CharP k 2]
    {x : k} (hx : x ^ 2 + x = 1) : Fin 4 ≃ subfieldOfSqAddEqOne hx := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hx1 : x ≠ 1 := by
    rintro rfl; rw [one_pow, CharTwo.add_self_eq_zero] at hx; exact zero_ne_one hx
  have hx1_0 : x + 1 ≠ 0 := fun h ↦ hx1 (CharTwo.add_eq_zero.mp h)
  have hx1_1 : x + 1 ≠ 1 := fun h ↦ hx0 (add_right_cancel (h.trans (zero_add 1).symm))
  have hx1_x : x + 1 ≠ x := fun h ↦ one_ne_zero (add_left_cancel (h.trans (add_zero x).symm))
  let f : Fin 4 → subfieldOfSqAddEqOne hx
    | ⟨0, _⟩ => ⟨0, by simp⟩
    | ⟨1, _⟩ => ⟨1, by simp⟩
    | ⟨2, _⟩ => ⟨x, by simp⟩
    | ⟨3, _⟩ => ⟨x + 1, by simp⟩
  refine Equiv.ofBijective f ⟨fun i j hij ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · have hval : (f i : k) = (f j : k) := congrArg Subtype.val hij
    rcases i with ⟨_ | _ | _ | _ | i, hi⟩ <;> try omega
    all_goals rcases j with ⟨_ | _ | _ | _ | j, hj⟩ <;> try omega
    exacts [absurd hval zero_ne_one, absurd hval.symm hx0, absurd hval.symm hx1_0,
      absurd hval one_ne_zero, absurd hval.symm hx1, absurd hval.symm hx1_1,
      absurd hval hx0, absurd hval hx1, absurd hval.symm hx1_x,
      absurd hval hx1_0, absurd hval hx1_1, absurd hval hx1_x]
  · rcases (mem_subfieldOfSqAddEqOne_iff hx).mp hy with rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

/-- The subfield `subfieldOfSqAddEqOne hx` (`{0, 1, x, x + 1}`) is finite. -/
instance instFiniteSubfieldOfSqAddEqOne {k : Type*} [Field k] [CharP k 2] {x : k}
    (hx : x ^ 2 + x = 1) : Finite (subfieldOfSqAddEqOne hx) :=
  Finite.of_equiv (Fin 4) (finFourEquivSubfieldOfSqAddEqOne hx)

/-- The subfield `subfieldOfSqAddEqOne hx` (`{0, 1, x, x + 1}`) has exact cardinality `4`. -/
theorem natCard_subfieldOfSqAddEqOne {k : Type*} [Field k] [CharP k 2] {x : k}
    (hx : x ^ 2 + x = 1) : Nat.card (subfieldOfSqAddEqOne hx) = 4 := by
  rw [← Nat.card_congr (finFourEquivSubfieldOfSqAddEqOne hx)]; simp

end Matrix.SpecialLinearGroup

namespace Matrix.ProjectiveSpecialLinearGroup

/-- **Serre's `S_4` non-embedding theorem in characteristic `2`.** Over any field `k` of
characteristic `2`, `PSL(2, k)` contains no subgroup isomorphic to `Equiv.Perm (Fin 4)`. -/
theorem not_exists_subgroup_mulEquiv_perm_fin_four_of_charTwo {k : Type*} [Field k] [CharP k 2] :
    ¬ ∃ H : Subgroup PSL(2, k), Nonempty (H ≃* Equiv.Perm (Fin 4)) := by
  rintro ⟨H, ⟨e⟩⟩
  let σ : Equiv.Perm (Fin 4) := finRotate 4
  have hσ4 : σ ^ (2 ^ 2) = 1 := by ext i; fin_cases i <;> rfl
  have hσ2 : σ ^ 2 ≠ 1 := fun h ↦ by have h0 := Equiv.Perm.ext_iff.mp h 0; revert h0; decide
  have hsub4 : e.symm σ ^ (2 ^ 2) = 1 := by rw [← map_pow, hσ4, map_one]
  let g : PSL(2, k) := (e.symm σ : H).val
  have hg4 : g ^ (2 ^ 2) = 1 := by simpa [g] using congrArg Subtype.val hsub4
  have hsymm2 : e.symm σ ^ 2 = 1 :=
    Subtype.ext (by simpa [g] using sq_eq_one_of_pow_two_pow_eq_one_charTwo hg4)
  exact hσ2 (e.symm.injective (by rw [map_pow, hsymm2, map_one]))

/-- **Isomorphism `PSL(2, 𝔽₄) ≃* A_5`.** Over any field `k` of characteristic `2` with
`Nat.card k = 4`, `PSL(2, k)` is isomorphic to `alternatingGroup (Fin 5)`. -/
theorem mulEquiv_alternating_fin_five_of_natCard_eq_four {k : Type*} [Field k] [Finite k]
    [CharP k 2] (hcard : Nat.card k = 4) :
    Nonempty (PSL(2, k) ≃* alternatingGroup (Fin 5)) := by
  obtain ⟨φ, hφ_inj⟩ := exists_injective_toPerm_fin_of_natCard k (n := 5) (by omega)
  have hpsl_card : Nat.card PSL(2, k) = 60 := by rw [natCard_fin_two_of_charTwo k, hcard]; norm_num
  have : IsSimpleGroup PSL(2, k) := isSimpleGroup_of_four_le_natCard (by omega : 4 ≤ Nat.card k)
  let s : PSL(2, k) →* ℤˣ := Equiv.Perm.sign.comp φ
  have hker_top : s.ker = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal s.ker with hbot | htop
    · exfalso
      have hs_inj : Function.Injective s := injective_iff_map_eq_one s |>.mpr fun g hg ↦ by
        have hmem : g ∈ s.ker := MonoidHom.mem_ker.mpr hg; rwa [hbot, Subgroup.mem_bot] at hmem
      have hle : Nat.card PSL(2, k) ≤ Nat.card ℤˣ := Nat.card_le_card_of_injective s hs_inj
      have hu_card : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
      omega
    · exact htop
  have hmem_alt : ∀ g : PSL(2, k), φ g ∈ alternatingGroup (Fin 5) := fun g ↦ by
    have hmem : g ∈ s.ker := by rw [hker_top]; trivial
    exact Equiv.Perm.mem_alternatingGroup.mpr (MonoidHom.mem_ker.mp hmem)
  let ψ : PSL(2, k) →* alternatingGroup (Fin 5) := φ.codRestrict (alternatingGroup (Fin 5)) hmem_alt
  have hψ_inj : Function.Injective ψ := fun _ _ hab ↦ hφ_inj (congrArg Subtype.val hab)
  have halt_card : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]; decide
  have _ : Fintype PSL(2, k) := Fintype.ofFinite PSL(2, k)
  exact ⟨MulEquiv.ofBijective ψ ((Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hpsl_card, halt_card]⟩)⟩

private def alternatingFinFourToFinFive :
    alternatingGroup (Fin 4) →* alternatingGroup (Fin 5) :=
  let s : Finset (Fin 5) := Finset.univ.erase 4
  let es : Fin 4 ≃ s :=
    { toFun := fun i ↦
        ⟨i.castSucc, Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i, Finset.mem_univ _⟩⟩
      invFun := fun x ↦ x.val.castPred (Finset.mem_erase.mp x.property).1
      left_inv := fun _ ↦ Fin.castPred_castSucc
      right_inv := fun x ↦ Subtype.ext (Fin.castSucc_castPred x.val _) }
  (alternatingGroup.ofSubtype s).comp (Equiv.altCongrHom es).toMonoidHom

private lemma alternatingFinFourToFinFive_injective :
    Function.Injective alternatingFinFourToFinFive :=
  alternatingGroup.ofSubtype_injective.comp (Equiv.altCongrHom _).injective

private lemma nilpotent_shift_props_of_sq_eq_one {k : Type*} [Field k] [CharP k 2]
    {V : SL(2, k)} (hV_sq : V ^ 2 = 1) :
    (V.val + 1) 1 1 = (V.val + 1) 0 0 ∧ (V.val + 1) 0 0 ^ 2 = (V.val + 1) 0 1 * (V.val + 1) 1 0 ∧
      (V.val + 1) * (V.val + 1) = 0 ∧ V.val = (V.val + 1) + 1 := by
  let A : Matrix (Fin 2) (Fin 2) k := V.val
  have htr : A 0 0 + A 1 1 = 0 := by
    rw [← Matrix.trace_fin_two]
    exact (Matrix.SpecialLinearGroup.sq_eq_one_iff_trace_eq_zero_of_charTwo V).mp hV_sq
  have hd_eq : A 1 1 = A 0 0 := (CharTwo.add_eq_zero.mp htr).symm
  refine ⟨by change A 1 1 + 1 = A 0 0 + 1; rw [hd_eq], ?_, ?_, ?_⟩
  · have hd : A.det = 1 := V.property
    rw [Matrix.det_fin_two, hd_eq, ← sq, CharTwo.sub_eq_add] at hd
    change (A 0 0 + 1) ^ 2 = (A 0 1 + 0) * (A 1 0 + 0)
    rw [add_zero, add_zero, CharTwo.add_sq, one_pow, CharTwo.add_eq_iff_eq_add]
    exact (CharTwo.add_eq_iff_eq_add.mp hd).trans (add_comm 1 _)
  · have hA_sq : A * A = 1 := by simpa [A, sq] using congrArg Subtype.val hV_sq
    calc
      (A + 1) * (A + 1) = (1 + 1) + (A + A) := by noncomm_ring [hA_sq]
      _ = 0 := by
        ext i j; simp only [Matrix.add_apply, Matrix.one_apply, Matrix.zero_apply]
        split_ifs <;> simp [CharTwo.add_self_eq_zero]
  · ext i j; simp only [Matrix.add_apply, CharTwo.add_cancel_right]

private lemma exists_sq_add_eq_one_of_alternating_fin_four {k : Type*} [Field k] [CharP k 2]
    (h : ∃ H : Subgroup PSL(2, k), Nonempty (H ≃* alternatingGroup (Fin 4))) :
    ∃ x : k, x ^ 2 + x = 1 := by
  obtain ⟨H, ⟨e⟩⟩ := h
  let φ : alternatingGroup (Fin 4) →* SL(2, k) :=
    (Matrix.SpecialLinearGroup.equivPSL2OfCharTwo k).symm.toMonoidHom.comp
      (H.subtype.comp e.symm.toMonoidHom)
  have hφ_inj : Function.Injective φ :=
    (Matrix.SpecialLinearGroup.equivPSL2OfCharTwo k).symm.injective.comp
      (H.subtype_injective.comp e.symm.injective)
  let v₁ : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let v₂ : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap 0 3 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let c : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  have hv₁_ne : v₁ ≠ 1 := by decide
  have hv₁_sq : v₁ ^ 2 = 1 := Subtype.ext (Equiv.ext fun i ↦ by fin_cases i <;> rfl)
  have hv₂_sq : v₂ ^ 2 = 1 := Subtype.ext (Equiv.ext fun i ↦ by fin_cases i <;> rfl)
  have hv_comm : v₁ * v₂ = v₂ * v₁ := Subtype.ext (Equiv.ext fun i ↦ by fin_cases i <;> rfl)
  have hcv₁ : c * v₁ * c⁻¹ = v₂ := Subtype.ext (Equiv.ext fun i ↦ by fin_cases i <;> rfl)
  have hcv₂ : c * v₂ * c⁻¹ = v₁ * v₂ := Subtype.ext (Equiv.ext fun i ↦ by fin_cases i <;> rfl)
  let V₁ : SL(2, k) := φ v₁; let V₂ : SL(2, k) := φ v₂; let C : SL(2, k) := φ c
  have hV₁_ne : V₁ ≠ 1 := fun h0 ↦ hv₁_ne (hφ_inj (h0.trans φ.map_one.symm))
  have hV₁_sq : V₁ ^ 2 = 1 := by rw [← map_pow, hv₁_sq, map_one]
  have hV₂_sq : V₂ ^ 2 = 1 := by rw [← map_pow, hv₂_sq, map_one]
  have hV_comm : V₁ * V₂ = V₂ * V₁ := by simp only [V₁, V₂, ← map_mul, hv_comm]
  have hCV₁ : C * V₁ * C⁻¹ = V₂ := by simp only [V₁, V₂, C, ← map_inv, ← map_mul, hcv₁]
  have hCV₂ : C * V₂ * C⁻¹ = V₁ * V₂ := by simp only [V₁, V₂, C, ← map_inv, ← map_mul, hcv₂]
  obtain ⟨hN₁_diag, hN₁_det, hN₁_sq, hV₁_eq⟩ := nilpotent_shift_props_of_sq_eq_one hV₁_sq
  obtain ⟨hN₂_diag, hN₂_det, -, hV₂_eq⟩ := nilpotent_shift_props_of_sq_eq_one hV₂_sq
  set N₁ : Matrix (Fin 2) (Fin 2) k := V₁.val + 1
  set N₂ : Matrix (Fin 2) (Fin 2) k := V₂.val + 1
  have hN₁_ne : N₁ ≠ 0 := fun h0 ↦ hV₁_ne <| Subtype.ext <| by rw [hV₁_eq, h0, zero_add]; rfl
  have hN_comm00 : N₁ 0 1 * N₂ 1 0 = N₂ 0 1 * N₁ 1 0 := by
    have h00 : (V₁.val * V₂.val) 0 0 = (V₂.val * V₁.val) 0 0 :=
      congrFun (congrFun (congrArg Subtype.val hV_comm) 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue] at h00
    simpa [N₁, N₂] using add_left_cancel (a := V₁.val 0 0 * V₂.val 0 0)
      (by rw [h00, mul_comm (V₂.val 0 0) (V₁.val 0 0)])
  have hoff_ne : N₁ 0 1 ≠ 0 ∨ N₁ 1 0 ≠ 0 := by
    by_contra! hall
    have hp0 : N₁ 0 0 = 0 := CharTwo.sq_injective (by dsimp only; rw [hN₁_det, hall.1]; ring)
    apply hN₁_ne; ext i j; fin_cases i <;> fin_cases j
    exacts [hp0, hall.1, hall.2, hN₁_diag.trans hp0]
  obtain ⟨lam, hlam_eq⟩ : ∃ lam : k, N₂ = lam • N₁ := by
    rcases hoff_ne with hb | hr
    · let μ : k := N₂ 0 1 / N₁ 0 1
      have he : N₂ 0 1 = μ * N₁ 0 1 := (div_mul_cancel₀ _ hb).symm
      have hf : N₂ 1 0 = μ * N₁ 1 0 := mul_left_cancel₀ hb (by rw [hN_comm00, he]; ring)
      have hq : N₂ 0 0 = μ * N₁ 0 0 :=
        CharTwo.sq_injective (by dsimp only; rw [hN₂_det, he, hf, mul_pow, hN₁_det]; ring)
      refine ⟨μ, ?_⟩; ext i j; fin_cases i <;> fin_cases j
      exacts [hq, he, hf, by change N₂ 1 1 = μ * N₁ 1 1; rw [hN₂_diag, hN₁_diag, hq]]
    · let μ : k := N₂ 1 0 / N₁ 1 0
      have hf : N₂ 1 0 = μ * N₁ 1 0 := (div_mul_cancel₀ _ hr).symm
      have he : N₂ 0 1 = μ * N₁ 0 1 := mul_right_cancel₀ hr (by rw [← hN_comm00, hf]; ring)
      have hq : N₂ 0 0 = μ * N₁ 0 0 :=
        CharTwo.sq_injective (by dsimp only; rw [hN₂_det, he, hf, mul_pow, hN₁_det]; ring)
      refine ⟨μ, ?_⟩; ext i j; fin_cases i <;> fin_cases j
      exacts [hq, he, hf, by change N₂ 1 1 = μ * N₁ 1 1; rw [hN₂_diag, hN₁_diag, hq]]
  let CM : Matrix (Fin 2) (Fin 2) k := C.val
  let CMinv : Matrix (Fin 2) (Fin 2) k := (C⁻¹ : SL(2, k)).val
  have hCCinv : CM * CMinv = 1 := by
    change ((C * C⁻¹ : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) = 1
    rw [mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hconj_N₁ : CM * N₁ * CMinv = lam • N₁ := by
    rw [← hlam_eq]
    calc
      CM * (V₁.val + 1) * CMinv = CM * V₁.val * CMinv + CM * CMinv := by noncomm_ring
      _ = V₂.val + 1 := by rw [hCCinv]; exact congrArg (· + 1) (congrArg Subtype.val hCV₁)
  have hconj_N₂ : CM * N₂ * CMinv = (1 + lam) • N₁ := by
    have hV₁V₂ : (V₁ * V₂ : SL(2, k)).val + 1 = (1 + lam) • N₁ := by
      change V₁.val * V₂.val + 1 = (1 + lam) • N₁; rw [hV₁_eq, hV₂_eq, hlam_eq]
      calc
        (N₁ + 1) * (lam • N₁ + 1) + 1 = lam • (N₁ * N₁) + (N₁ + lam • N₁) + (1 + 1) := by
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]; abel
        _ = (1 + lam) • N₁ := by
          rw [hN₁_sq, smul_zero, zero_add, add_smul, one_smul]
          ext i j; simp only [Matrix.add_apply, Matrix.one_apply]
          split_ifs <;> simp [CharTwo.add_self_eq_zero]
    rw [← hV₁V₂]
    calc
      CM * (V₂.val + 1) * CMinv = CM * V₂.val * CMinv + CM * CMinv := by noncomm_ring
      _ = (V₁ * V₂ : SL(2, k)).val + 1 := by
        rw [hCCinv]; exact congrArg (· + 1) (congrArg Subtype.val hCV₂)
  have hlam_smul : (lam ^ 2) • N₁ = (1 + lam) • N₁ := by
    calc
      (lam ^ 2) • N₁ = lam • ((CM * N₁) * CMinv) := by rw [sq, mul_smul, hconj_N₁]
      _ = CM * N₂ * CMinv := by rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← hlam_eq]
      _ = (1 + lam) • N₁ := hconj_N₂
  have hlam_id : lam ^ 2 = 1 + lam := by
    rcases hoff_ne with hb | hr
    · exact mul_right_cancel₀ hb (by simpa using congrFun (congrFun hlam_smul 0) 1)
    · exact mul_right_cancel₀ hr (by simpa using congrFun (congrFun hlam_smul 1) 0)
  exact ⟨lam, CharTwo.eq_add_iff_add_eq.mp hlam_id⟩

private lemma exists_subgroup_mulEquiv_alternating_fin_five_of_sq_add_eq_one {k : Type*}
    [Field k] [CharP k 2] {x : k} (hx : x ^ 2 + x = 1) :
    ∃ H : Subgroup PSL(2, k), Nonempty (H ≃* alternatingGroup (Fin 5)) := by
  let k₀ := Matrix.SpecialLinearGroup.subfieldOfSqAddEqOne hx
  have : CharP k₀ 2 := Subfield.charP k₀ 2
  obtain ⟨e₅⟩ := mulEquiv_alternating_fin_five_of_natCard_eq_four
    (Matrix.SpecialLinearGroup.natCard_subfieldOfSqAddEqOne hx)
  let ι : PSL(2, k₀) →* PSL(2, k) := TauCeti.SpecialLinear.projectiveMap 2 k₀.subtype
  have hι_inj : Function.Injective ι :=
    Matrix.SpecialLinearGroup.projectiveMap_injective_of_field k₀.subtype
  exact ⟨ι.range, ⟨(MonoidHom.ofInjective hι_inj).symm.trans e₅⟩⟩

/-- **Serre's `A_4` criterion in characteristic `2`.** Over any field `k` of characteristic `2`,
`PSL(2, k)` contains a subgroup isomorphic to `alternatingGroup (Fin 4)` if and only if
`∃ x : k, x ^ 2 + x = 1`. -/
theorem exists_subgroup_mulEquiv_alternating_fin_four_iff_of_charTwo {k : Type*} [Field k]
    [CharP k 2] :
    (∃ H : Subgroup PSL(2, k), Nonempty (H ≃* alternatingGroup (Fin 4))) ↔
      ∃ x : k, x ^ 2 + x = 1 := by
  refine ⟨exists_sq_add_eq_one_of_alternating_fin_four, fun ⟨x, hx⟩ ↦ ?_⟩
  obtain ⟨H₅, ⟨e₅⟩⟩ := exists_subgroup_mulEquiv_alternating_fin_five_of_sq_add_eq_one hx
  let ψ : alternatingGroup (Fin 4) →* PSL(2, k) :=
    H₅.subtype.comp (e₅.symm.toMonoidHom.comp alternatingFinFourToFinFive)
  have hψ := H₅.subtype_injective.comp
    (e₅.symm.injective.comp alternatingFinFourToFinFive_injective)
  exact ⟨ψ.range, ⟨(MonoidHom.ofInjective hψ).symm⟩⟩

/-- **Serre's `A_5` criterion in characteristic `2` (polynomial form).** Over any field `k` of
characteristic `2`, `PSL(2, k)` contains a subgroup isomorphic to `alternatingGroup (Fin 5)` iff
`∃ x : k, x ^ 2 + x = 1`. -/
theorem exists_subgroup_mulEquiv_alternating_fin_five_iff_sq_add_eq_one_of_charTwo
    {k : Type*} [Field k] [CharP k 2] :
    (∃ H : Subgroup PSL(2, k), Nonempty (H ≃* alternatingGroup (Fin 5))) ↔
      ∃ x : k, x ^ 2 + x = 1 := by
  refine ⟨fun ⟨H₅, ⟨e₅⟩⟩ ↦ ?_, fun ⟨_, hx⟩ ↦
    exists_subgroup_mulEquiv_alternating_fin_five_of_sq_add_eq_one hx⟩
  let ψ := H₅.subtype.comp (e₅.symm.toMonoidHom.comp alternatingFinFourToFinFive)
  have hψ := H₅.subtype_injective.comp
    (e₅.symm.injective.comp alternatingFinFourToFinFive_injective)
  exact exists_sq_add_eq_one_of_alternating_fin_four ⟨ψ.range, ⟨(MonoidHom.ofInjective hψ).symm⟩⟩

/-- **Serre's `A_5` criterion in characteristic `2`.** Over any field `k` of characteristic `2`,
`PSL(2, k)` contains a subgroup isomorphic to `alternatingGroup (Fin 5)` if and only if
`∃ x y z : k, x ^ 2 + x = 1 ∧ y ^ 2 + z ^ 2 = -1`. -/
theorem exists_subgroup_mulEquiv_alternating_fin_five_iff_of_charTwo {k : Type*} [Field k]
    [CharP k 2] :
    (∃ H : Subgroup PSL(2, k), Nonempty (H ≃* alternatingGroup (Fin 5))) ↔
      ∃ x y z : k, x ^ 2 + x = 1 ∧ y ^ 2 + z ^ 2 = -1 := by
  rw [exists_subgroup_mulEquiv_alternating_fin_five_iff_sq_add_eq_one_of_charTwo]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, 1, 0, hx, by simp [CharTwo.neg_one_eq_one]⟩,
    fun ⟨x, _, _, hx, _⟩ ↦ ⟨x, hx⟩⟩

end Matrix.ProjectiveSpecialLinearGroup
