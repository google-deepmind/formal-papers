module

public import Mathlib.GroupTheory.CoprodI
public import Mathlib.NumberTheory.Modular
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
public import TauCeti.NumberTheory.Modular.Generators

import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup

/-!
# Free Product Structure, Ping-Pong Geometry, and Torsion of the Modular Group

This module establishes `(ℤ/2ℤ) * (ℤ/3ℤ) ≃* PSL(2, ℤ)`, the universal mapping properties and
trivial center of `PSL(2, ℤ)`, the modular triangle isomorphism `TriangleGroup 3 2 0 ≃* PSL(2, ℤ)`,
and the conjugacy and order classifications of finite-order elements in general free products,
`PSL(2, ℤ)`, and `SL(2, ℤ)`.

## Main declarations

* `Monoid.coprodIBoolEquiv`, `Monoid.coprodBoolEquiv`, `Monoid.Coprod.lift_injective_of_ping_pong`.
* `Monoid.CoprodI.eq_one_or_exists_isConj_of_isOfFinOrder`,
  `Monoid.Coprod.exists_isConj_inl_or_inr_of_isOfFinOrder`,
  `Monoid.CoprodI.center_eq_bot_of_nontrivial`, `Monoid.Coprod.center_eq_bot`.
* `ModularGroup.cyclicZModHom`, `ModularGroup.psl2zLeftEmbedding`,
  `ModularGroup.psl2zRightEmbedding`, `ModularGroup.psl2zCoprodHom`,
  `ModularGroup.leftHalfPlane`, `ModularGroup.rightHalfPlane`.
* `ModularGroup.psl2zCoprodHom_bijective`, `ModularGroup.psl2zCoprodEquiv`,
  `ModularGroup.psl2zLift`, `ModularGroup.existsUnique_monoidHom_psl2z_of_S_TS`,
  `ModularGroup.psl2zLiftUS`, `ModularGroup.existsUnique_monoidHom_psl2z_of_U_S`,
  `ModularGroup.center_psl2z_eq_bot`.
* `TauCeti.ModularGroup.modularHom_bijective_free_product`,
  `TauCeti.ModularGroup.modularTriangleEquiv`.
* `ModularGroup.isConj_psl2z_of_isOfFinOrder`, `ModularGroup.exists_isOfFinOrder_psl2z_orderOf_iff`,
  `ModularGroup.orderOf_mem_of_isOfFinOrder_sl2z`,
  `ModularGroup.exists_isOfFinOrder_sl2z_orderOf_iff`,
  `ModularGroup.not_isOfFinOrder_coe_T`, `ModularGroup.not_isOfFinOrder_T`.

## References

* Debattam Das, Krishnendu Gongopadhyay, Khushi Mishra, *Combinatorial Structure of Inert and
  Ambiguous Classes in Modular Group*, arXiv:2602.19176 (2026) (source licensed under CC BY
  4.0).
-/

public section

open UpperHalfPlane
open scoped MatrixGroups Pointwise

namespace Monoid

section BoolEquiv

universe u

/-- Factorwise monoid structure on the two-element `Bool`-indexed family `Bool.rec M₀ M₁`. -/
@[instance_reducible]
instance instMonoidBoolRec (M₀ M₁ : Type u) [Monoid M₀] [Monoid M₁] :
    ∀ b : Bool, Monoid (Bool.rec (motive := fun _ ↦ Type u) M₀ M₁ b)
  | false => ‹Monoid M₀›
  | true => ‹Monoid M₁›

/-- Canonical multiplicative isomorphism between a `Bool`-indexed free product of monoids
`Monoid.CoprodI M` and the binary free product `Monoid.Coprod (M false) (M true)`. -/
def coprodIBoolEquiv (M : Bool → Type u) [∀ b, Monoid (M b)] :
    Monoid.CoprodI M ≃* Monoid.Coprod (M false) (M true) :=
  MonoidHom.toMulEquiv
    (Monoid.CoprodI.lift fun b ↦ Bool.rec Monoid.Coprod.inl Monoid.Coprod.inr b)
    (Monoid.Coprod.lift (Monoid.CoprodI.of (M := M) (i := false))
      (Monoid.CoprodI.of (M := M) (i := true)))
    (by refine Monoid.CoprodI.ext_hom _ _ fun b ↦ by cases b <;> ext x <;> simp)
    (by ext <;> simp)

/-- Explicit definition of `Monoid.coprodIBoolEquiv`. -/
theorem coprodIBoolEquiv_def (M : Bool → Type u) [∀ b, Monoid (M b)] :
    coprodIBoolEquiv M =
      MonoidHom.toMulEquiv
        (Monoid.CoprodI.lift fun b ↦ Bool.rec Monoid.Coprod.inl Monoid.Coprod.inr b)
        (Monoid.Coprod.lift (Monoid.CoprodI.of (M := M) (i := false))
          (Monoid.CoprodI.of (M := M) (i := true)))
        (by refine Monoid.CoprodI.ext_hom _ _ fun b ↦ by cases b <;> ext x <;> simp)
        (by ext <;> simp) := by rfl

/-- Evaluation of `Monoid.coprodIBoolEquiv` on the `false` factor inclusion. -/
@[simp, grind =]
theorem coprodIBoolEquiv_apply_of_false {M : Bool → Type u} [∀ b, Monoid (M b)] (x : M false) :
    coprodIBoolEquiv M (Monoid.CoprodI.of (M := M) (i := false) x) = Monoid.Coprod.inl x := by
  simp [coprodIBoolEquiv]

/-- Evaluation of `Monoid.coprodIBoolEquiv` on the `true` factor inclusion. -/
@[simp, grind =]
theorem coprodIBoolEquiv_apply_of_true {M : Bool → Type u} [∀ b, Monoid (M b)] (x : M true) :
    coprodIBoolEquiv M (Monoid.CoprodI.of (M := M) (i := true) x) = Monoid.Coprod.inr x := by
  simp [coprodIBoolEquiv]

/-- Evaluation of the inverse of `Monoid.coprodIBoolEquiv` on `Monoid.Coprod.inl`. -/
@[simp, grind =]
theorem coprodIBoolEquiv_symm_apply_inl {M : Bool → Type u} [∀ b, Monoid (M b)] (x : M false) :
    (coprodIBoolEquiv M).symm (Monoid.Coprod.inl x) =
      Monoid.CoprodI.of (M := M) (i := false) x := by simp [coprodIBoolEquiv]

/-- Evaluation of the inverse of `Monoid.coprodIBoolEquiv` on `Monoid.Coprod.inr`. -/
@[simp, grind =]
theorem coprodIBoolEquiv_symm_apply_inr {M : Bool → Type u} [∀ b, Monoid (M b)] (x : M true) :
    (coprodIBoolEquiv M).symm (Monoid.Coprod.inr x) =
      Monoid.CoprodI.of (M := M) (i := true) x := by simp [coprodIBoolEquiv]

/-- Binary specialization of `Monoid.coprodIBoolEquiv` for two monoids `M₀` and `M₁` in a common
universe, identifying `Monoid.CoprodI (fun b ↦ Bool.rec M₀ M₁ b)` with `Monoid.Coprod M₀ M₁`. -/
def coprodBoolEquiv (M₀ M₁ : Type u) [Monoid M₀] [Monoid M₁] :
    Monoid.CoprodI (fun b : Bool ↦ Bool.rec M₀ M₁ b) ≃* Monoid.Coprod M₀ M₁ :=
  coprodIBoolEquiv (fun b : Bool ↦ Bool.rec M₀ M₁ b)

/-- Explicit definition of `Monoid.coprodBoolEquiv`. -/
theorem coprodBoolEquiv_def (M₀ M₁ : Type u) [Monoid M₀] [Monoid M₁] :
    coprodBoolEquiv M₀ M₁ = coprodIBoolEquiv (fun b : Bool ↦ Bool.rec M₀ M₁ b) := by rfl

/-- Evaluation of `Monoid.coprodBoolEquiv` on the `false` factor inclusion. -/
@[simp, grind =]
theorem coprodBoolEquiv_apply_of_false {M₀ M₁ : Type u} [Monoid M₀] [Monoid M₁] (x : M₀) :
    coprodBoolEquiv M₀ M₁
        (Monoid.CoprodI.of (M := fun b : Bool ↦ Bool.rec M₀ M₁ b) (i := false) x) =
      Monoid.Coprod.inl x :=
  coprodIBoolEquiv_apply_of_false (M := fun b : Bool ↦ Bool.rec M₀ M₁ b) x

/-- Evaluation of `Monoid.coprodBoolEquiv` on the `true` factor inclusion. -/
@[simp, grind =]
theorem coprodBoolEquiv_apply_of_true {M₀ M₁ : Type u} [Monoid M₀] [Monoid M₁] (x : M₁) :
    coprodBoolEquiv M₀ M₁
        (Monoid.CoprodI.of (M := fun b : Bool ↦ Bool.rec M₀ M₁ b) (i := true) x) =
      Monoid.Coprod.inr x :=
  coprodIBoolEquiv_apply_of_true (M := fun b : Bool ↦ Bool.rec M₀ M₁ b) x

/-- Evaluation of the inverse of `Monoid.coprodBoolEquiv` on `Monoid.Coprod.inl`. -/
@[simp, grind =]
theorem coprodBoolEquiv_symm_apply_inl {M₀ M₁ : Type u} [Monoid M₀] [Monoid M₁] (x : M₀) :
    (coprodBoolEquiv M₀ M₁).symm (Monoid.Coprod.inl x) =
      Monoid.CoprodI.of (M := fun b : Bool ↦ Bool.rec M₀ M₁ b) (i := false) x :=
  coprodIBoolEquiv_symm_apply_inl (M := fun b : Bool ↦ Bool.rec M₀ M₁ b) x

/-- Evaluation of the inverse of `Monoid.coprodBoolEquiv` on `Monoid.Coprod.inr`. -/
@[simp, grind =]
theorem coprodBoolEquiv_symm_apply_inr {M₀ M₁ : Type u} [Monoid M₀] [Monoid M₁] (x : M₁) :
    (coprodBoolEquiv M₀ M₁).symm (Monoid.Coprod.inr x) =
      Monoid.CoprodI.of (M := fun b : Bool ↦ Bool.rec M₀ M₁ b) (i := true) x :=
  coprodIBoolEquiv_symm_apply_inr (M := fun b : Bool ↦ Bool.rec M₀ M₁ b) x

end BoolEquiv

end Monoid

namespace Monoid.CoprodI

private lemma length_of_smul_le {ι : Type*} {M : ι → Type*} [∀ i, Monoid (M i)]
    [DecidableEq ι] [∀ i, DecidableEq (M i)] {i : ι} (m : M i) (w : Word M) :
    (of m • w).toList.length ≤ w.toList.length + 1 := by
  have htail : (Word.equivPair i w).tail.toList.length ≤ w.toList.length := by
    have hw := congrArg (fun u : Word M ↦ u.toList.length) ((Word.equivPair i).symm_apply_apply w)
    rw [Word.equivPair_symm, Word.rcons] at hw; split_ifs at hw <;> simp [← hw]
  rw [Word.of_smul_def, Word.rcons]
  split_ifs
  · exact htail.trans (Nat.le_succ _)
  · simpa using Nat.succ_le_succ htail

private lemma length_word_equiv_of_mul_le {ι : Type*} {M : ι → Type*} [∀ i, Monoid (M i)]
    [DecidableEq ι] [∀ i, DecidableEq (M i)] {i : ι} (m : M i) (u : CoprodI M) :
    (Word.equiv (of m * u)).toList.length ≤ (Word.equiv u).toList.length + 1 := by
  have h : Word.equiv (of m * u) = of m • Word.equiv u := by
    change (of m * u) • (Word.empty : Word M) = of m • (u • (Word.empty : Word M)); rw [mul_smul]
  rw [h]; exact length_of_smul_le m (Word.equiv u)

private lemma word_equiv_neWord_prod {ι : Type*} {M : ι → Type*} [∀ i, Monoid (M i)]
    [DecidableEq ι] [∀ i, DecidableEq (M i)] {i j : ι} (nw : NeWord M i j) :
    Word.equiv nw.prod = nw.toWord := Word.equiv.apply_symm_apply nw.toWord

private lemma neWord_prod_ne_one {ι : Type*} {M : ι → Type*} [∀ i, Monoid (M i)]
    {i j : ι} (nw : NeWord M i j) : nw.prod ≠ 1 := by
  classical
  intro h1
  have heq : nw.toWord = Word.empty := Word.equiv.symm.injective
    (by simpa [Word.equiv, NeWord.prod] using h1)
  exact nw.toList_ne_nil (congrArg Word.toList heq)

private lemma not_isOfFinOrder_neWord_of_ne {ι : Type*} {M : ι → Type*} [∀ i, Monoid (M i)]
    {i j : ι} (hne : i ≠ j) (nw : NeWord M i j) : ¬ IsOfFinOrder nw.prod := by
  have hpow : ∀ k : ℕ, ∃ nw_k : NeWord M i j, nw.prod ^ (k + 1) = nw_k.prod := fun k ↦ by
    induction k with
    | zero => exact ⟨nw, pow_one _⟩
    | succ k ih =>
      obtain ⟨nw_k, hnw_k⟩ := ih
      exact ⟨NeWord.append nw_k hne.symm nw, by rw [pow_succ, hnw_k, NeWord.append_prod]⟩
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, hpow1⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨nw_k, hnw_k⟩ := hpow k
  exact neWord_prod_ne_one nw_k (hnw_k.symm.trans hpow1)

private lemma neWord_fst_eq_of_toList {ι : Type*} {M : ι → Type*} [∀ i, Monoid (M i)]
    {i j : ι} (nw : NeWord M i j) (a c : Σ k, M k) (mid : List (Σ k, M k))
    (hl : nw.toList = (a :: mid) ++ [c]) : i = a.1 ∧ j = c.1 := by
  have hhead : Option.some ⟨i, nw.head⟩ = Option.some a := by rw [← nw.toList_head?, hl]; rfl
  have hlast : Option.some ⟨j, nw.last⟩ = Option.some c := by
    rw [← nw.toList_getLast?, hl, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil c [])]; rfl
  exact ⟨congrArg Sigma.fst (Option.some.inj hhead), congrArg Sigma.fst (Option.some.inj hlast)⟩

/-- In an indexed free product of groups, every element of finite order is either the identity `1`
or conjugate to the image `Monoid.CoprodI.of g` of a nontrivial element `g ≠ 1` in one of the
factor groups. -/
theorem eq_one_or_exists_isConj_of_isOfFinOrder {ι : Type*} {G : ι → Type*}
    [∀ i, Group (G i)] {w : CoprodI G} (hw : IsOfFinOrder w) :
    w = 1 ∨ ∃ (i : ι) (g : G i), g ≠ 1 ∧ IsConj w (of g) := by
  classical
  suffices ∀ (m : ℕ) (x : CoprodI G), (Word.equiv x).toList.length = m → IsOfFinOrder x →
      x = 1 ∨ ∃ (i : ι) (g : G i), g ≠ 1 ∧ IsConj x (of g) from this _ w rfl hw
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro x hlen hx
    have hx_prod : (Word.equiv x).prod = x := Word.equiv.symm_apply_apply x
    have hx_list : (Word.equiv x).toList.length = m := hlen
    rcases wx : Word.equiv x with ⟨l, hne1, hchain⟩
    cases l with
    | nil => left; rw [← hx_prod, wx]; rfl
    | cons a tail =>
      rcases tail with _ | ⟨b, tail'⟩
      · right
        have hx_eq : x = of a.2 := by rw [← hx_prod, wx]; simp [Word.prod]
        exact ⟨a.1, a.2, hne1 a List.mem_cons_self, hx_eq ▸ IsConj.refl _⟩
      · obtain ⟨mid, c, hbt⟩ : ∃ mid c, b :: tail' = mid ++ [c] :=
          (List.eq_nil_or_concat (b :: tail')).resolve_left (List.cons_ne_nil _ _)
            |>.imp fun _ ↦ Exists.imp fun _ h ↦ h.trans List.concat_eq_append
        have hl_eq : a :: b :: tail' = a :: (mid ++ [c]) := congrArg (List.cons a) hbt
        by_cases hac : a.1 = c.1
        · let u : Word G :=
            { toList := mid
              ne_one := fun z hz ↦
                hne1 z (hl_eq ▸ List.mem_cons_of_mem a (List.mem_append_left _ hz))
              chain_ne := by rw [hl_eq] at hchain; exact hchain.tail.left_of_append }
          have hu_len : u.toList.length + 2 = m := by rw [← hx_list, wx]; simp [u, hl_eq]
          have hx_decomp : x = of a.2 * u.prod * of c.2 := by
            rw [← hx_prod, wx]
            simp [Word.prod, u, hl_eq, List.map_append, List.prod_append, mul_assoc]
          have hconj : IsConj x (of c.2 * x * (of c.2)⁻¹) := isConj_iff.mpr ⟨of c.2, rfl⟩
          let g' : G c.1 := c.2 * (hac ▸ a.2)
          have hof_a : of a.2 = of (hac ▸ a.2 : G c.1) := by
            rcases a with ⟨ia, ga⟩; dsimp at hac; subst hac; rfl
          have hx'_eq : of c.2 * x * (of c.2)⁻¹ = of g' * u.prod := by
            rw [hx_decomp, hof_a]
            calc
              of c.2 * (of (hac ▸ a.2 : G c.1) * u.prod * of c.2) * (of c.2)⁻¹
                  = (of c.2 * of (hac ▸ a.2 : G c.1)) * u.prod * (of c.2 * (of c.2)⁻¹) := by
                    simp [mul_assoc]
              _ = of g' * u.prod := by rw [← of.map_mul, mul_inv_cancel, mul_one]
          have hu_equiv : Word.equiv u.prod = u := Word.equiv.apply_symm_apply u
          have hx'_len : (Word.equiv (of g' * u.prod)).toList.length < m := by
            have hle := length_word_equiv_of_mul_le g' u.prod; rw [hu_equiv] at hle; omega
          have hx'_fin : IsOfFinOrder (of g' * u.prod) := hx'_eq ▸ hconj.isOfFinOrder hx
          have hx'_ne : of g' * u.prod ≠ 1 := fun h1 ↦ by
            have hx1 : x = 1 := isConj_one_left.mp (by rwa [hx'_eq, h1] at hconj)
            have hw_empty : Word.equiv x = Word.empty :=
              Word.equiv.symm.injective (by simpa [Word.equiv] using hx1)
            rw [wx] at hw_empty
            exact List.cons_ne_nil a _ (congrArg Word.toList hw_empty)
          rcases ih _ hx'_len (of g' * u.prod) rfl hx'_fin with h1 | ⟨i, g, hg, hcg⟩
          · exact (hx'_ne h1).elim
          · exact Or.inr ⟨i, g, hg, hconj.trans (hx'_eq ▸ hcg)⟩
        · exfalso
          have hw_ne : Word.equiv x ≠ Word.empty := by
            rw [wx]; intro h; exact List.cons_ne_nil a _ (congrArg Word.toList h)
          obtain ⟨i₁, i₂, nw, hnw⟩ := NeWord.of_word (Word.equiv x) hw_ne
          have hnw_list : nw.toList = (a :: mid) ++ [c] := by
            have h1 := congrArg Word.toList hnw
            rw [wx] at h1; exact h1.trans (hl_eq.trans List.cons_append.symm)
          obtain ⟨hi₁, hi₂⟩ := neWord_fst_eq_of_toList nw a c mid hnw_list
          have hnw_prod : nw.prod = x := by change nw.toWord.prod = x; rw [hnw, hx_prod]
          exact not_isOfFinOrder_neWord_of_ne (by rwa [hi₁, hi₂]) nw (hnw_prod.symm ▸ hx)

/-- The center of an indexed free product of groups is trivial whenever at least two distinct
factors are nontrivial. -/
theorem center_eq_bot_of_nontrivial {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    {i₀ i₁ : ι} (hne : i₀ ≠ i₁) [Nontrivial (G i₀)] [Nontrivial (G i₁)] :
    Subgroup.center (CoprodI G) = ⊥ := by
  classical
  rw [eq_bot_iff]
  intro w hw
  rw [Subgroup.mem_bot]
  by_contra hw_ne
  have hw_word_ne : Word.equiv w ≠ Word.empty := fun h ↦
    hw_ne (by simpa [Word.equiv] using congrArg Word.equiv.symm h)
  obtain ⟨a, b, nw, hnw⟩ := NeWord.of_word (Word.equiv w) hw_word_ne
  have hnw_prod : nw.prod = w := by
    change nw.toWord.prod = w; rw [hnw]; exact Word.equiv.symm_apply_apply w
  obtain ⟨j, hja, hnt⟩ : ∃ j : ι, j ≠ a ∧ Nontrivial (G j) := by
    by_cases ha : a = i₀
    · exact ⟨i₁, ha ▸ hne.symm, inferInstance⟩
    · exact ⟨i₀, Ne.symm ha, inferInstance⟩
  obtain ⟨h, hh1⟩ := @exists_ne (G j) hnt 1
  let nw_h : NeWord G j j := NeWord.singleton h hh1
  let nw_left : NeWord G j b := NeWord.append nw_h hja nw
  by_cases hbj : b ≠ j
  · let nw_conj : NeWord G j j :=
      NeWord.append nw_left hbj (NeWord.singleton h⁻¹ (inv_ne_one.mpr hh1))
    have hconj_prod : nw_conj.prod = w := by
      have hc : of h * w = w * of h := (Subgroup.mem_center_iff.mp hw) (of h)
      calc
        nw_conj.prod = of h * w * (of h)⁻¹ := by simp [nw_conj, nw_left, nw_h, hnw_prod, mul_assoc]
        _ = w * of h * (of h)⁻¹ := by rw [hc]
        _ = w := by simp [mul_assoc]
    have hconj_word : nw_conj.toWord = Word.equiv w := by
      rw [← word_equiv_neWord_prod nw_conj, hconj_prod]
    have hlen := congrArg (fun u : Word G ↦ u.toList.length) hconj_word
    have hnw_len := congrArg (fun u : Word G ↦ u.toList.length) hnw
    dsimp [NeWord.toWord, nw_conj, nw_left, nw_h] at hlen hnw_len
    simp only [List.length_append, List.length_singleton] at hlen; omega
  · push Not at hbj; subst hbj
    rcases wx : Word.equiv w with ⟨l, hne1, hchain⟩
    cases l with
    | nil => exact hw_word_ne (wx.trans rfl)
    | cons x tail =>
      rcases tail with _ | ⟨y, tail'⟩
      · have hnw_single : nw.toList = [x] := by
          have h1 := congrArg Word.toList hnw; rwa [wx] at h1
        have hhead_eq : Option.some ⟨a, nw.head⟩ = Option.some x := by
          rw [← nw.toList_head?, hnw_single]; rfl
        have hlast_eq : Option.some ⟨b, nw.last⟩ = Option.some x := by
          rw [← nw.toList_getLast?, hnw_single]; rfl
        exact hja ((congrArg Sigma.fst (Option.some.inj hlast_eq)).trans
          (congrArg Sigma.fst (Option.some.inj hhead_eq)).symm)
      · obtain ⟨mid, z, hyt⟩ : ∃ mid z, y :: tail' = mid ++ [z] :=
          (List.eq_nil_or_concat (y :: tail')).resolve_left (List.cons_ne_nil _ _)
            |>.imp fun _ ↦ Exists.imp fun _ h ↦ h.trans List.concat_eq_append
        have hl_eq : x :: y :: tail' = x :: (mid ++ [z]) := congrArg (List.cons x) hyt
        have hnw_list : nw.toList = (x :: mid) ++ [z] := by
          have h1 := congrArg Word.toList hnw
          rw [wx] at h1; exact h1.trans (hl_eq.trans List.cons_append.symm)
        obtain ⟨ha_x, hb_z⟩ := neWord_fst_eq_of_toList nw x z mid hnw_list
        let u : Word G :=
          { toList := x :: mid
            ne_one := fun q hq ↦ hne1 q (by
              have hmem : q ∈ (x :: mid) ++ [z] := List.mem_append_left _ hq
              rwa [List.cons_append, ← hl_eq] at hmem)
            chain_ne := by
              have hc := hchain; rw [hl_eq, ← List.cons_append] at hc; exact hc.left_of_append }
        have hz_ne : z.2 ≠ 1 := hne1 z (hl_eq ▸ List.mem_cons_of_mem x
          (List.mem_append_right _ (List.mem_singleton_self z)))
        have hw_decomp : w = u.prod * of z.2 := by
          have hw_prod : (Word.equiv w).prod = w := Word.equiv.symm_apply_apply w
          rw [← hw_prod, wx]
          simp [Word.prod, u, hl_eq, List.map_append, List.prod_append, mul_assoc]
        have hright : w * of z.2⁻¹ = u.prod := by
          rw [hw_decomp, mul_assoc, ← of.map_mul, mul_inv_cancel, of.map_one, mul_one]
        have hu_equiv : Word.equiv u.prod = u := Word.equiv.apply_symm_apply u
        have hright_head : (Word.equiv (w * of z.2⁻¹)).toList.head? = Option.some x := by
          rw [hright, hu_equiv]; rfl
        have hzx_ne : z.1 ≠ a := hb_z ▸ hja
        let nw_z : NeWord G z.1 b :=
          NeWord.append (NeWord.singleton z.2⁻¹ (inv_ne_one.mpr hz_ne)) hzx_ne nw
        have hleft_prod : nw_z.prod = of z.2⁻¹ * w := by simp [nw_z, hnw_prod]
        have hleft_head : (Word.equiv (of z.2⁻¹ * w)).toList.head? = Option.some ⟨z.1, z.2⁻¹⟩ := by
          rw [← hleft_prod, word_equiv_neWord_prod nw_z]; exact nw_z.toList_head?
        rw [(Subgroup.mem_center_iff.mp hw) (of z.2⁻¹), hright_head] at hleft_head
        have hxz_eq : x.1 = (⟨z.1, z.2⁻¹⟩ : Σ i, G i).1 :=
          congrArg Sigma.fst (Option.some.inj hleft_head)
        exact hzx_ne (hxz_eq.symm.trans ha_x.symm)

end Monoid.CoprodI

namespace Monoid.Coprod

section PingPongAndTorsion

universe u

private def boolGroupFamily (G₀ G₁ : Type u) : Bool → Type u
  | false => G₀
  | true => G₁

private instance instGroupBoolGroupFamily (G₀ G₁ : Type u) [Group G₀] [Group G₁] :
    ∀ b : Bool, Group (boolGroupFamily G₀ G₁ b)
  | false => inferInstanceAs (Group G₀)
  | true => inferInstanceAs (Group G₁)

/-- Binary **Ping-Pong Lemma** for free products of groups: if `G₀` and `G₁` are groups in a common
universe with `3 ≤ #G₀ ∨ 3 ≤ #G₁`, `K` acts on `Ω`, and nonempty disjoint subsets `X₀, X₁ ⊆ Ω`
satisfy `f₀ g₀ • X₁ ⊆ X₀` for all `g₀ ≠ 1` and `f₁ g₁ • X₀ ⊆ X₁` for all `g₁ ≠ 1`, then
`Monoid.Coprod.lift f₀ f₁ : Monoid.Coprod G₀ G₁ →* K` is injective. -/
theorem lift_injective_of_ping_pong {G₀ G₁ : Type u} {K Ω : Type*}
    [Group G₀] [Group G₁] [Group K] [MulAction K Ω]
    (hcard : 3 ≤ Cardinal.mk G₀ ∨ 3 ≤ Cardinal.mk G₁)
    (f₀ : G₀ →* K) (f₁ : G₁ →* K)
    (X₀ X₁ : Set Ω) (hX₀ : X₀.Nonempty) (hX₁ : X₁.Nonempty) (hdisj : Disjoint X₀ X₁)
    (hpp₀ : ∀ g₀ : G₀, g₀ ≠ 1 → f₀ g₀ • X₁ ⊆ X₀)
    (hpp₁ : ∀ g₁ : G₁, g₁ ≠ 1 → f₁ g₁ • X₀ ⊆ X₁) :
    Function.Injective (Monoid.Coprod.lift f₀ f₁) := by
  let e : Monoid.CoprodI (boolGroupFamily G₀ G₁) ≃* Monoid.Coprod G₀ G₁ :=
    Monoid.coprodIBoolEquiv (boolGroupFamily G₀ G₁)
  let f : ∀ b : Bool, boolGroupFamily G₀ G₁ b →* K := fun b ↦
    match b with | false => f₀ | true => f₁
  have hcomp : (Monoid.Coprod.lift f₀ f₁).comp e.toMonoidHom = Monoid.CoprodI.lift f := by
    refine Monoid.CoprodI.ext_hom _ _ fun b ↦ ?_
    cases b <;> ext g
    · change Monoid.Coprod.lift f₀ f₁
          (Monoid.coprodIBoolEquiv (boolGroupFamily G₀ G₁) (Monoid.CoprodI.of g)) = f₀ g
      rw [Monoid.coprodIBoolEquiv_apply_of_false]; rfl
    · change Monoid.Coprod.lift f₀ f₁
          (Monoid.coprodIBoolEquiv (boolGroupFamily G₀ G₁) (Monoid.CoprodI.of g)) = f₁ g
      rw [Monoid.coprodIBoolEquiv_apply_of_true]; rfl
  have hinj : Function.Injective (Monoid.CoprodI.lift f) := by
    refine Monoid.CoprodI.lift_injective_of_ping_pong f
      (Or.inr (hcard.elim (⟨false, ·⟩) (⟨true, ·⟩))) (fun b ↦ Bool.rec X₀ X₁ b)
      (fun b ↦ Bool.rec hX₀ hX₁ b)
      (fun b₁ b₂ hne ↦ by
        cases b₁ <;> cases b₂ <;> first | exact (hne rfl).elim | exact hdisj | exact hdisj.symm)
      (fun b₁ b₂ hne ↦ by
        cases b₁ <;> cases b₂ <;> first | exact (hne rfl).elim | exact hpp₀ | exact hpp₁)
  intro x y hxy
  apply e.symm.injective; apply hinj
  have hx : Monoid.CoprodI.lift f (e.symm x) = Monoid.Coprod.lift f₀ f₁ x := by rw [← hcomp]; simp
  have hy : Monoid.CoprodI.lift f (e.symm y) = Monoid.Coprod.lift f₀ f₁ y := by rw [← hcomp]; simp
  rw [hx, hy, hxy]

/-- Every finite-order element of the binary free product `Monoid.Coprod G₀ G₁` of two groups in a
common universe is conjugate either to `Monoid.Coprod.inl g₀` for some `g₀ : G₀` or to
`Monoid.Coprod.inr g₁` for some `g₁ : G₁`. -/
theorem exists_isConj_inl_or_inr_of_isOfFinOrder {G₀ G₁ : Type u}
    [Group G₀] [Group G₁] {w : Monoid.Coprod G₀ G₁} (hw : IsOfFinOrder w) :
    (∃ g₀ : G₀, IsConj w (Monoid.Coprod.inl g₀)) ∨
      (∃ g₁ : G₁, IsConj w (Monoid.Coprod.inr g₁)) := by
  let e : Monoid.CoprodI (boolGroupFamily G₀ G₁) ≃* Monoid.Coprod G₀ G₁ :=
    Monoid.coprodIBoolEquiv (boolGroupFamily G₀ G₁)
  have hw' : IsOfFinOrder (e.symm w) := e.symm.toMonoidHom.isOfFinOrder hw
  rcases Monoid.CoprodI.eq_one_or_exists_isConj_of_isOfFinOrder hw' with h1 | ⟨b, g, _, hcg⟩
  · left
    have hw1 : w = 1 := by simpa only [MulEquiv.apply_symm_apply, map_one] using congrArg e h1
    exact ⟨1, by simp [hw1]⟩
  · have hcg' : IsConj w (e (Monoid.CoprodI.of (M := boolGroupFamily G₀ G₁) (i := b) g)) := by
      simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] using
        e.toMonoidHom.map_isConj hcg
    cases b
    · exact Or.inl ⟨g,
        Monoid.coprodIBoolEquiv_apply_of_false (M := boolGroupFamily G₀ G₁) g ▸ hcg'⟩
    · exact Or.inr ⟨g,
        Monoid.coprodIBoolEquiv_apply_of_true (M := boolGroupFamily G₀ G₁) g ▸ hcg'⟩

private lemma center_eq_bot_of_mulEquiv {A B : Type*} [Group A] [Group B]
    (e : A ≃* B) (hA : Subgroup.center A = ⊥) : Subgroup.center B = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Subgroup.mem_bot]
  have hx' : e.symm x ∈ Subgroup.center A := Subgroup.mem_center_iff.mpr fun y ↦
    e.injective (by simpa only [map_mul, MulEquiv.apply_symm_apply] using
      (Subgroup.mem_center_iff.mp hx) (e y))
  rw [hA, Subgroup.mem_bot] at hx'
  simpa only [MulEquiv.apply_symm_apply, map_one] using congrArg e hx'

/-- The center of the binary free product of two nontrivial groups in a common universe is
trivial. -/
theorem center_eq_bot {G₀ G₁ : Type u} [Group G₀] [Group G₁] [Nontrivial G₀] [Nontrivial G₁] :
    Subgroup.center (Monoid.Coprod G₀ G₁) = ⊥ :=
  center_eq_bot_of_mulEquiv (Monoid.coprodIBoolEquiv (boolGroupFamily G₀ G₁))
    (@Monoid.CoprodI.center_eq_bot_of_nontrivial Bool (boolGroupFamily G₀ G₁) _
      false true Bool.false_ne_true (inferInstanceAs (Nontrivial G₀))
      (inferInstanceAs (Nontrivial G₁)))

end PingPongAndTorsion

end Monoid.Coprod

namespace ModularGroup

open TauCeti.ModularGroup

private lemma pow_zmod_val_add {G : Type*} [Monoid G] {n : ℕ} [NeZero n] {g : G}
    (hg : g ^ n = 1) (a b : Multiplicative (ZMod n)) :
    g ^ (Multiplicative.toAdd (a * b)).val =
      g ^ (Multiplicative.toAdd a).val * g ^ (Multiplicative.toAdd b).val := by
  change g ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val =
    g ^ (Multiplicative.toAdd a).val * g ^ (Multiplicative.toAdd b).val
  rw [ZMod.val_add, ← pow_add]
  have hdiv :=
    (Nat.div_add_mod ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) n).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, hg, one_pow, one_mul]

/-- Cyclic monoid homomorphism `Multiplicative (ZMod n) →* G` sending `k` to `g ^ k.toAdd.val`
for any element `g : G` satisfying `g ^ n = 1` with `n ≠ 0`. -/
def cyclicZModHom {G : Type*} [Monoid G] (n : ℕ) [NeZero n] (g : G) (hg : g ^ n = 1) :
    Multiplicative (ZMod n) →* G where
  toFun k := g ^ (Multiplicative.toAdd k).val
  map_one' := by simp
  map_mul' := pow_zmod_val_add hg

/-- Evaluation formula for `ModularGroup.cyclicZModHom`. -/
@[simp, grind =]
theorem cyclicZModHom_apply {G : Type*} [Monoid G] (n : ℕ) [NeZero n] (g : G) (hg : g ^ n = 1)
    (k : Multiplicative (ZMod n)) :
    cyclicZModHom n g hg k = g ^ (Multiplicative.toAdd k).val := by rfl

/-- Cyclic group homomorphism `Multiplicative (ZMod 2) →* PSL(2, ℤ)` sending `k` to
`(S : PSL(2, ℤ)) ^ k.toAdd.val`. -/
def psl2zLeftEmbedding : Multiplicative (ZMod 2) →* PSL(2, ℤ) :=
  cyclicZModHom 2 (S : PSL(2, ℤ)) coe_S_sq

/-- Explicit definition of `ModularGroup.psl2zLeftEmbedding`. -/
theorem psl2zLeftEmbedding_def :
    psl2zLeftEmbedding = cyclicZModHom 2 (S : PSL(2, ℤ)) coe_S_sq := by rfl

/-- Evaluation formula for `ModularGroup.psl2zLeftEmbedding`. -/
@[simp, grind =] theorem psl2zLeftEmbedding_apply (k : Multiplicative (ZMod 2)) :
    psl2zLeftEmbedding k = (S : PSL(2, ℤ)) ^ (Multiplicative.toAdd k).val := by rfl

/-- Cyclic group homomorphism `Multiplicative (ZMod 3) →* PSL(2, ℤ)` sending `k` to
`((T : PSL(2, ℤ)) * S) ^ k.toAdd.val`. -/
def psl2zRightEmbedding : Multiplicative (ZMod 3) →* PSL(2, ℤ) :=
  cyclicZModHom 3 ((T : PSL(2, ℤ)) * S) coe_T_mul_coe_S_pow_three

/-- Explicit definition of `ModularGroup.psl2zRightEmbedding`. -/
theorem psl2zRightEmbedding_def :
    psl2zRightEmbedding = cyclicZModHom 3 ((T : PSL(2, ℤ)) * S) coe_T_mul_coe_S_pow_three := by rfl

/-- Evaluation formula for `ModularGroup.psl2zRightEmbedding`. -/
@[simp, grind =] theorem psl2zRightEmbedding_apply (k : Multiplicative (ZMod 3)) :
    psl2zRightEmbedding k = ((T : PSL(2, ℤ)) * S) ^ (Multiplicative.toAdd k).val := by rfl

/-- Binary free-product homomorphism
`Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) →* PSL(2, ℤ)` induced by
`ModularGroup.psl2zLeftEmbedding` and `ModularGroup.psl2zRightEmbedding`. -/
def psl2zCoprodHom :
    Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) →* PSL(2, ℤ) :=
  Monoid.Coprod.lift psl2zLeftEmbedding psl2zRightEmbedding

/-- Explicit definition of `ModularGroup.psl2zCoprodHom`. -/
theorem psl2zCoprodHom_def :
    psl2zCoprodHom = Monoid.Coprod.lift psl2zLeftEmbedding psl2zRightEmbedding := by rfl

/-- Evaluation of `ModularGroup.psl2zCoprodHom` on the left factor `Monoid.Coprod.inl`. -/
@[simp, grind =] theorem psl2zCoprodHom_inl (k : Multiplicative (ZMod 2)) :
    psl2zCoprodHom (Monoid.Coprod.inl k) = (S : PSL(2, ℤ)) ^ (Multiplicative.toAdd k).val := by rfl

/-- Evaluation of `ModularGroup.psl2zCoprodHom` on the right factor `Monoid.Coprod.inr`. -/
@[simp, grind =] theorem psl2zCoprodHom_inr (k : Multiplicative (ZMod 3)) :
    psl2zCoprodHom (Monoid.Coprod.inr k) =
      ((T : PSL(2, ℤ)) * S) ^ (Multiplicative.toAdd k).val := by rfl

/-- The open left half-plane `{τ ∈ ℍ | τ.re < 0}` of the upper half-plane `ℍ`. -/
def leftHalfPlane : Set ℍ := {τ : ℍ | τ.re < 0}

/-- Explicit set definition of `ModularGroup.leftHalfPlane`. -/
theorem leftHalfPlane_def : leftHalfPlane = {τ : ℍ | τ.re < 0} := by rfl

/-- Characterization of membership in `ModularGroup.leftHalfPlane`. -/
@[simp, grind =] theorem mem_leftHalfPlane_iff {τ : ℍ} : τ ∈ leftHalfPlane ↔ τ.re < 0 := by rfl

/-- The open right half-plane `{τ ∈ ℍ | 0 < τ.re}` of the upper half-plane `ℍ`. -/
def rightHalfPlane : Set ℍ := {τ : ℍ | 0 < τ.re}

/-- Explicit set definition of `ModularGroup.rightHalfPlane`. -/
theorem rightHalfPlane_def : rightHalfPlane = {τ : ℍ | 0 < τ.re} := by rfl

/-- Characterization of membership in `ModularGroup.rightHalfPlane`. -/
@[simp, grind =] theorem mem_rightHalfPlane_iff {τ : ℍ} : τ ∈ rightHalfPlane ↔ 0 < τ.re := by rfl

/-- The open left half-plane of `ℍ` is nonempty, witnessed by `-1 + i`. -/
theorem leftHalfPlane_nonempty : leftHalfPlane.Nonempty :=
  ⟨⟨(-1 : ℂ) + Complex.I, by simp⟩, by rw [mem_leftHalfPlane_iff, ← UpperHalfPlane.coe_re]; simp⟩

/-- The open right half-plane of `ℍ` is nonempty, witnessed by `1 + i`. -/
theorem rightHalfPlane_nonempty : rightHalfPlane.Nonempty :=
  ⟨⟨(1 : ℂ) + Complex.I, by simp⟩, by rw [mem_rightHalfPlane_iff, ← UpperHalfPlane.coe_re]; simp⟩

/-- The open left and right half-planes of `ℍ` are disjoint. -/
theorem disjoint_leftHalfPlane_rightHalfPlane : Disjoint leftHalfPlane rightHalfPlane :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    lt_asymm (mem_leftHalfPlane_iff.mp h₁) (mem_rightHalfPlane_iff.mp h₂)

/-- The projective involution `(S : PSL(2, ℤ))` maps `rightHalfPlane` into `leftHalfPlane`. -/
theorem coe_S_smul_rightHalfPlane_subset :
    (S : PSL(2, ℤ)) • rightHalfPlane ⊆ leftHalfPlane := by
  rintro _ ⟨τ, hτ, rfl⟩; dsimp only
  rw [mem_leftHalfPlane_iff, UpperHalfPlane.pslMk_smul, ModularGroup.re_S_smul]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mem_rightHalfPlane_iff.mp hτ)) τ.normSq_pos

/-- The order-three rotation `((T : PSL(2, ℤ)) * S)` maps `leftHalfPlane` into `rightHalfPlane`. -/
theorem coe_T_mul_coe_S_smul_leftHalfPlane_subset :
    ((T : PSL(2, ℤ)) * S) • leftHalfPlane ⊆ rightHalfPlane := by
  rintro _ ⟨τ, hτ, rfl⟩; dsimp only
  rw [mem_rightHalfPlane_iff, mul_smul, UpperHalfPlane.pslMk_smul, UpperHalfPlane.pslMk_smul,
    ModularGroup.re_T_smul, ModularGroup.re_S_smul]
  linarith [div_pos (neg_pos.mpr (mem_leftHalfPlane_iff.mp hτ)) τ.normSq_pos]

/-- The squared rotation `((T : PSL(2, ℤ)) * S) ^ 2` maps `leftHalfPlane` into `rightHalfPlane`. -/
theorem coe_T_mul_coe_S_sq_smul_leftHalfPlane_subset :
    (((T : PSL(2, ℤ)) * S) ^ 2) • leftHalfPlane ⊆ rightHalfPlane := by
  rintro _ ⟨τ, hτ, rfl⟩; dsimp only
  have hsq : ((T : PSL(2, ℤ)) * S) ^ 2 = (S : PSL(2, ℤ)) * (T : PSL(2, ℤ))⁻¹ := by
    rw [← coe_T_mul_coe_S_inv, mul_inv_rev, coe_S_inv]
  rw [mem_rightHalfPlane_iff, hsq, mul_smul, ← QuotientGroup.mk_inv, UpperHalfPlane.pslMk_smul,
    UpperHalfPlane.pslMk_smul, ModularGroup.re_S_smul, ModularGroup.re_T_inv_smul]
  exact div_pos (by linarith [mem_leftHalfPlane_iff.mp hτ]) (T⁻¹ • τ).normSq_pos

private lemma zmod2_val_eq_one_of_ne_one {k : Multiplicative (ZMod 2)} (hk : k ≠ 1) :
    (Multiplicative.toAdd k).val = 1 := by
  have hk0 : Multiplicative.toAdd k ≠ 0 := fun h ↦ hk (Multiplicative.toAdd.injective h)
  have hlt : (Multiplicative.toAdd k).val < 2 := ZMod.val_lt _
  have hne0 : (Multiplicative.toAdd k).val ≠ 0 := by rwa [ne_eq, ZMod.val_eq_zero]
  omega

private lemma zmod3_val_eq_one_or_two_of_ne_one {k : Multiplicative (ZMod 3)} (hk : k ≠ 1) :
    (Multiplicative.toAdd k).val = 1 ∨ (Multiplicative.toAdd k).val = 2 := by
  have hk0 : Multiplicative.toAdd k ≠ 0 := fun h ↦ hk (Multiplicative.toAdd.injective h)
  have hlt : (Multiplicative.toAdd k).val < 3 := ZMod.val_lt _
  have hne0 : (Multiplicative.toAdd k).val ≠ 0 := by rwa [ne_eq, ZMod.val_eq_zero]
  omega

/-- The binary free-product homomorphism `ModularGroup.psl2zCoprodHom` is injective. -/
theorem psl2zCoprodHom_injective : Function.Injective psl2zCoprodHom := by
  refine Monoid.Coprod.lift_injective_of_ping_pong ?_ psl2zLeftEmbedding psl2zRightEmbedding
    leftHalfPlane rightHalfPlane leftHalfPlane_nonempty rightHalfPlane_nonempty
    disjoint_leftHalfPlane_rightHalfPlane ?_ ?_
  · right; rw [Cardinal.mk_fintype, Fintype.card_multiplicative, ZMod.card]; norm_num
  · intro g₀ hg₀
    rw [psl2zLeftEmbedding_apply, zmod2_val_eq_one_of_ne_one hg₀, pow_one]
    exact coe_S_smul_rightHalfPlane_subset
  · intro g₁ hg₁
    rw [psl2zRightEmbedding_apply]
    rcases zmod3_val_eq_one_or_two_of_ne_one hg₁ with h1 | h2
    · rw [h1, pow_one]; exact coe_T_mul_coe_S_smul_leftHalfPlane_subset
    · rw [h2]; exact coe_T_mul_coe_S_sq_smul_leftHalfPlane_subset

private lemma zmod2_val_one : ZMod.val (1 : ZMod 2) = 1 := rfl

private lemma zmod3_val_one : ZMod.val (1 : ZMod 3) = 1 := rfl

/-- The binary free-product homomorphism `ModularGroup.psl2zCoprodHom` is surjective. -/
theorem psl2zCoprodHom_surjective : Function.Surjective psl2zCoprodHom := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← closure_coe_S_coe_T_mul_coe_S, Subgroup.closure_le]
  exact Set.pair_subset
    ⟨Monoid.Coprod.inl (Multiplicative.ofAdd 1), by simp [zmod2_val_one]⟩
    ⟨Monoid.Coprod.inr (Multiplicative.ofAdd 1), by simp [zmod3_val_one]⟩

/-- The binary free-product homomorphism `ModularGroup.psl2zCoprodHom` is bijective. -/
theorem psl2zCoprodHom_bijective : Function.Bijective psl2zCoprodHom :=
  ⟨psl2zCoprodHom_injective, psl2zCoprodHom_surjective⟩

/-- Group isomorphism `(ℤ/2ℤ) * (ℤ/3ℤ) ≃* PSL(2, ℤ)` induced by `ModularGroup.psl2zCoprodHom`. -/
noncomputable def psl2zCoprodEquiv :
    Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) ≃* PSL(2, ℤ) :=
  MulEquiv.ofBijective psl2zCoprodHom psl2zCoprodHom_bijective

/-- Explicit definition of `ModularGroup.psl2zCoprodEquiv`. -/
theorem psl2zCoprodEquiv_def :
    psl2zCoprodEquiv = MulEquiv.ofBijective psl2zCoprodHom psl2zCoprodHom_bijective := by rfl

/-- Evaluation of `ModularGroup.psl2zCoprodEquiv` agrees with `ModularGroup.psl2zCoprodHom`. -/
@[simp, grind =] theorem psl2zCoprodEquiv_apply
    (w : Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))) :
    psl2zCoprodEquiv w = psl2zCoprodHom w := by rfl

/-- Evaluation of `ModularGroup.psl2zCoprodEquiv` on the left factor `Monoid.Coprod.inl`. -/
theorem psl2zCoprodEquiv_inl (k : Multiplicative (ZMod 2)) :
    psl2zCoprodEquiv (Monoid.Coprod.inl k) = (S : PSL(2, ℤ)) ^ (Multiplicative.toAdd k).val := by
  rfl

/-- Evaluation of `ModularGroup.psl2zCoprodEquiv` on the right factor `Monoid.Coprod.inr`. -/
theorem psl2zCoprodEquiv_inr (k : Multiplicative (ZMod 3)) :
    psl2zCoprodEquiv (Monoid.Coprod.inr k) =
      ((T : PSL(2, ℤ)) * S) ^ (Multiplicative.toAdd k).val := by rfl

/-- The inverse of `ModularGroup.psl2zCoprodEquiv` sends `(S : PSL(2, ℤ))` to the generator of the
order-two factor. -/
@[simp, grind =] theorem psl2zCoprodEquiv_symm_coe_S :
    psl2zCoprodEquiv.symm (S : PSL(2, ℤ)) = Monoid.Coprod.inl (Multiplicative.ofAdd 1) := by
  apply psl2zCoprodEquiv.injective
  rw [MulEquiv.apply_symm_apply, psl2zCoprodEquiv_inl]; simp [zmod2_val_one]

/-- The inverse of `ModularGroup.psl2zCoprodEquiv` sends `((T : PSL(2, ℤ)) * S)` to the generator of
the order-three factor. -/
@[simp, grind =] theorem psl2zCoprodEquiv_symm_coe_T_mul_coe_S :
    psl2zCoprodEquiv.symm ((T : PSL(2, ℤ)) * S) = Monoid.Coprod.inr (Multiplicative.ofAdd 1) := by
  apply psl2zCoprodEquiv.injective
  rw [MulEquiv.apply_symm_apply, psl2zCoprodEquiv_inr]; simp [zmod3_val_one]

/-- Universal lift `PSL(2, ℤ) →* G` sending `(S : PSL(2, ℤ))` to `s` and
`((T : PSL(2, ℤ)) * S)` to `v` for elements `s, v : G` satisfying `s ^ 2 = 1` and `v ^ 3 = 1`. -/
noncomputable def psl2zLift {G : Type*} [Monoid G] (s v : G) (hs : s ^ 2 = 1) (hv : v ^ 3 = 1) :
    PSL(2, ℤ) →* G :=
  (Monoid.Coprod.lift (cyclicZModHom 2 s hs) (cyclicZModHom 3 v hv)).comp
    psl2zCoprodEquiv.symm.toMonoidHom

/-- Explicit definition of `ModularGroup.psl2zLift`. -/
theorem psl2zLift_def {G : Type*} [Monoid G] (s v : G) (hs : s ^ 2 = 1) (hv : v ^ 3 = 1) :
    psl2zLift s v hs hv =
      (Monoid.Coprod.lift (cyclicZModHom 2 s hs) (cyclicZModHom 3 v hv)).comp
        psl2zCoprodEquiv.symm.toMonoidHom := by rfl

/-- Evaluation of `ModularGroup.psl2zLift` on `(S : PSL(2, ℤ))`. -/
@[simp, grind =]
theorem psl2zLift_coe_S {G : Type*} [Monoid G] (s v : G) (hs : s ^ 2 = 1) (hv : v ^ 3 = 1) :
    psl2zLift s v hs hv (S : PSL(2, ℤ)) = s := by simp [psl2zLift, zmod2_val_one]

/-- Evaluation of `ModularGroup.psl2zLift` on `((T : PSL(2, ℤ)) * S)`. -/
@[simp, grind =] theorem psl2zLift_coe_T_mul_coe_S {G : Type*} [Monoid G] (s v : G)
    (hs : s ^ 2 = 1) (hv : v ^ 3 = 1) :
    psl2zLift s v hs hv ((T : PSL(2, ℤ)) * S) = v := by simp [psl2zLift, zmod3_val_one]

/-- Universal property of `PSL(2, ℤ)` on `([S], [T S])`: for any group `G` and `s, v : G` with
`s ^ 2 = 1` and `v ^ 3 = 1`, there exists a unique homomorphism `φ : PSL(2, ℤ) →* G` sending
`(S : PSL(2, ℤ))` to `s` and `((T : PSL(2, ℤ)) * S)` to `v`. -/
theorem existsUnique_monoidHom_psl2z_of_S_TS {G : Type*} [Group G] (s v : G)
    (hs : s ^ 2 = 1) (hv : v ^ 3 = 1) :
    ∃! φ : PSL(2, ℤ) →* G, φ (S : PSL(2, ℤ)) = s ∧ φ ((T : PSL(2, ℤ)) * S) = v := by
  refine ⟨psl2zLift s v hs hv, ⟨psl2zLift_coe_S s v hs hv, psl2zLift_coe_T_mul_coe_S s v hs hv⟩,
    fun φ ⟨hφS, hφTS⟩ ↦ ?_⟩
  refine MonoidHom.eq_of_eqOn_dense closure_coe_S_coe_T_mul_coe_S ?_
  rintro _ (rfl | rfl) <;> simp [hφS, hφTS]

/-- Projectively, `(T : PSL(2, ℤ)) * S = (U : PSL(2, ℤ)) ^ 2`. -/
theorem coe_T_mul_coe_S_eq_coe_U_sq : (T : PSL(2, ℤ)) * S = (U : PSL(2, ℤ)) ^ 2 :=
  (eq_inv_of_mul_eq_one_left coe_T_mul_coe_S_mul_coe_U).trans
    (inv_eq_of_mul_eq_one_right (by rw [← pow_succ', coe_U_pow_three]))

/-- Projectively, `(U : PSL(2, ℤ)) = ((T : PSL(2, ℤ)) * S) ^ 2`. -/
theorem coe_U_eq_coe_T_mul_coe_S_sq : (U : PSL(2, ℤ)) = ((T : PSL(2, ℤ)) * S) ^ 2 :=
  (eq_inv_of_mul_eq_one_right coe_T_mul_coe_S_mul_coe_U).trans coe_T_mul_coe_S_inv

private lemma inv_mul_eq_sq_mul_of_pow_three_of_sq {G : Type*} [Group G] {u s : G}
    (hu : u ^ 3 = 1) (hs : s ^ 2 = 1) : (s * u)⁻¹ = u ^ 2 * s := by
  rw [mul_inv_rev, inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hu]),
    inv_eq_of_mul_eq_one_right (by rw [← sq, hs])]

/-- Universal lift `PSL(2, ℤ) →* G` sending `(U : PSL(2, ℤ))` to `u` and `(S : PSL(2, ℤ))` to `s`
for elements `u, s : G` satisfying `u ^ 3 = 1` and `s ^ 2 = 1`. -/
noncomputable def psl2zLiftUS {G : Type*} [Monoid G] (u s : G)
    (hu : u ^ 3 = 1) (hs : s ^ 2 = 1) : PSL(2, ℤ) →* G :=
  psl2zLift s (u ^ 2) hs (by rw [← pow_mul, mul_comm, pow_mul, hu, one_pow])

/-- Explicit definition of `ModularGroup.psl2zLiftUS`. -/
theorem psl2zLiftUS_def {G : Type*} [Monoid G] (u s : G) (hu : u ^ 3 = 1) (hs : s ^ 2 = 1) :
    psl2zLiftUS u s hu hs =
      psl2zLift s (u ^ 2) hs (by rw [← pow_mul, mul_comm, pow_mul, hu, one_pow]) := by rfl

/-- Evaluation of `ModularGroup.psl2zLiftUS` on `(U : PSL(2, ℤ))`. -/
@[simp, grind =]
theorem psl2zLiftUS_coe_U {G : Type*} [Monoid G] (u s : G) (hu : u ^ 3 = 1) (hs : s ^ 2 = 1) :
    psl2zLiftUS u s hu hs (U : PSL(2, ℤ)) = u := by
  rw [coe_U_eq_coe_T_mul_coe_S_sq, map_pow, psl2zLiftUS, psl2zLift_coe_T_mul_coe_S, ← pow_mul,
    show 2 * 2 = 3 + 1 from rfl, pow_add, hu, one_mul, pow_one]

/-- Evaluation of `ModularGroup.psl2zLiftUS` on `(S : PSL(2, ℤ))`. -/
@[simp, grind =]
theorem psl2zLiftUS_coe_S {G : Type*} [Monoid G] (u s : G) (hu : u ^ 3 = 1) (hs : s ^ 2 = 1) :
    psl2zLiftUS u s hu hs (S : PSL(2, ℤ)) = s :=
  psl2zLift_coe_S s (u ^ 2) hs _

/-- Evaluation of `ModularGroup.psl2zLiftUS` on `(T : PSL(2, ℤ))`. -/
@[simp, grind =]
theorem psl2zLiftUS_coe_T {G : Type*} [Group G] (u s : G) (hu : u ^ 3 = 1) (hs : s ^ 2 = 1) :
    psl2zLiftUS u s hu hs (T : PSL(2, ℤ)) = (s * u)⁻¹ := by
  have hT : (T : PSL(2, ℤ)) = ((S : PSL(2, ℤ)) * U)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← mul_assoc]; exact coe_T_mul_coe_S_mul_coe_U)
  rw [hT, map_inv, map_mul, psl2zLiftUS_coe_S, psl2zLiftUS_coe_U]

/-- Positive-power formula for `psl2zLiftUS u s hu hs (T : PSL(2, ℤ)) = u ^ 2 * s`. -/
theorem psl2zLiftUS_coe_T_eq_sq_mul {G : Type*} [Group G] (u s : G)
    (hu : u ^ 3 = 1) (hs : s ^ 2 = 1) : psl2zLiftUS u s hu hs (T : PSL(2, ℤ)) = u ^ 2 * s :=
  (psl2zLiftUS_coe_T u s hu hs).trans (inv_mul_eq_sq_mul_of_pow_three_of_sq hu hs)

/-- Universal property of `PSL(2, ℤ)` on `([U], [S])`: for any group `G` and `u, s : G` with
`u ^ 3 = 1` and `s ^ 2 = 1`, there exists a unique homomorphism `ψ : PSL(2, ℤ) →* G` sending
`(U : PSL(2, ℤ))` to `u` and `(S : PSL(2, ℤ))` to `s`. -/
theorem existsUnique_monoidHom_psl2z_of_U_S {G : Type*} [Group G] (u s : G)
    (hu : u ^ 3 = 1) (hs : s ^ 2 = 1) :
    ∃! ψ : PSL(2, ℤ) →* G, ψ (U : PSL(2, ℤ)) = u ∧ ψ (S : PSL(2, ℤ)) = s := by
  refine ⟨psl2zLiftUS u s hu hs, ⟨psl2zLiftUS_coe_U u s hu hs, psl2zLiftUS_coe_S u s hu hs⟩,
    fun ψ ⟨hψU, hψS⟩ ↦ ?_⟩
  exact (existsUnique_monoidHom_psl2z_of_S_TS s (u ^ 2) hs
    (by rw [← pow_mul, mul_comm, pow_mul, hu, one_pow])).unique
    ⟨hψS, by rw [coe_T_mul_coe_S_eq_coe_U_sq, map_pow, hψU]⟩
    ⟨psl2zLiftUS_coe_S u s hu hs, by rw [coe_T_mul_coe_S_eq_coe_U_sq, map_pow, psl2zLiftUS_coe_U]⟩

/-- The center of `PSL(2, ℤ)` is trivial. -/
theorem center_psl2z_eq_bot : Subgroup.center PSL(2, ℤ) = ⊥ :=
  Monoid.Coprod.center_eq_bot_of_mulEquiv psl2zCoprodEquiv Monoid.Coprod.center_eq_bot

end ModularGroup

namespace TauCeti.ModularGroup

open _root_.ModularGroup

/-- The modular triangle homomorphism `modularHom : TriangleGroup 3 2 0 →* PSL(2, ℤ)` is
injective. -/
theorem modularHom_injective : Function.Injective modularHom := by
  let Ξ : PSL(2, ℤ) →* TriangleGroup 3 2 0 :=
    psl2zLiftUS (TriangleGroup.x 3 2 0) (TriangleGroup.y 3 2 0)
      (TriangleGroup.x_pow 3 2 0) (TriangleGroup.y_pow 3 2 0)
  have hcomp : Ξ.comp modularHom = MonoidHom.id (TriangleGroup 3 2 0) := by ext <;> simp [Ξ]
  exact Function.LeftInverse.injective (g := Ξ) fun g ↦ DFunLike.congr_fun hcomp g

/-- The modular triangle homomorphism `modularHom : TriangleGroup 3 2 0 →* PSL(2, ℤ)` is
bijective. -/
theorem modularHom_bijective_free_product : Function.Bijective modularHom :=
  ⟨modularHom_injective, modularHom_surjective⟩

/-- Group isomorphism `TriangleGroup 3 2 0 ≃* PSL(2, ℤ)` extending `modularHom`. -/
noncomputable def modularTriangleEquiv : TriangleGroup 3 2 0 ≃* PSL(2, ℤ) :=
  MulEquiv.ofBijective modularHom modularHom_bijective_free_product

/-- Explicit definition of `TauCeti.ModularGroup.modularTriangleEquiv`. -/
theorem modularTriangleEquiv_def :
    modularTriangleEquiv = MulEquiv.ofBijective modularHom modularHom_bijective_free_product := by
  rfl

/-- Evaluation of `TauCeti.ModularGroup.modularTriangleEquiv` agrees with `modularHom`. -/
theorem modularTriangleEquiv_apply (w : TriangleGroup 3 2 0) :
    modularTriangleEquiv w = modularHom w := by rfl

/-- Image of the generator `TriangleGroup.x 3 2 0` under `modularTriangleEquiv`. -/
@[simp, grind =] theorem modularTriangleEquiv_x :
    modularTriangleEquiv (TriangleGroup.x 3 2 0) = (U : PSL(2, ℤ)) := modularHom_x

/-- Image of the generator `TriangleGroup.y 3 2 0` under `modularTriangleEquiv`. -/
@[simp, grind =] theorem modularTriangleEquiv_y :
    modularTriangleEquiv (TriangleGroup.y 3 2 0) = (S : PSL(2, ℤ)) := modularHom_y

/-- Image of the generator `TriangleGroup.z 3 2 0` under `modularTriangleEquiv`. -/
@[simp, grind =] theorem modularTriangleEquiv_z :
    modularTriangleEquiv (TriangleGroup.z 3 2 0) = (T : PSL(2, ℤ)) := modularHom_z

/-- The inverse of `modularTriangleEquiv` sends `(U : PSL(2, ℤ))` to `TriangleGroup.x 3 2 0`. -/
@[simp, grind =] theorem modularTriangleEquiv_symm_coe_U :
    modularTriangleEquiv.symm (U : PSL(2, ℤ)) = TriangleGroup.x 3 2 0 :=
  modularTriangleEquiv.symm_apply_eq.mpr modularTriangleEquiv_x.symm

/-- The inverse of `modularTriangleEquiv` sends `(S : PSL(2, ℤ))` to `TriangleGroup.y 3 2 0`. -/
@[simp, grind =] theorem modularTriangleEquiv_symm_coe_S :
    modularTriangleEquiv.symm (S : PSL(2, ℤ)) = TriangleGroup.y 3 2 0 :=
  modularTriangleEquiv.symm_apply_eq.mpr modularTriangleEquiv_y.symm

/-- The inverse of `modularTriangleEquiv` sends `(T : PSL(2, ℤ))` to `TriangleGroup.z 3 2 0`. -/
@[simp, grind =] theorem modularTriangleEquiv_symm_coe_T :
    modularTriangleEquiv.symm (T : PSL(2, ℤ)) = TriangleGroup.z 3 2 0 :=
  modularTriangleEquiv.symm_apply_eq.mpr modularTriangleEquiv_z.symm

end TauCeti.ModularGroup

namespace ModularGroup

open TauCeti.ModularGroup

private lemma isConj_orderOf_eq {G : Type*} [Group G] {x y : G} (h : IsConj x y) :
    orderOf x = orderOf y := by
  obtain ⟨c, hc⟩ := h; exact SemiconjBy.orderOf_eq (c : G) hc

/-- Every finite-order element `γ : PSL(2, ℤ)` is conjugate in `PSL(2, ℤ)` to `1`,
`(S : PSL(2, ℤ))`, `(U : PSL(2, ℤ))`, or `(U : PSL(2, ℤ)) ^ 2`. -/
theorem isConj_psl2z_of_isOfFinOrder {γ : PSL(2, ℤ)} (hγ : IsOfFinOrder γ) :
    IsConj γ 1 ∨ IsConj γ (S : PSL(2, ℤ)) ∨
      IsConj γ (U : PSL(2, ℤ)) ∨ IsConj γ ((U : PSL(2, ℤ)) ^ 2) := by
  rcases Monoid.Coprod.exists_isConj_inl_or_inr_of_isOfFinOrder
      (psl2zCoprodEquiv.symm.toMonoidHom.isOfFinOrder hγ) with ⟨g₀, hg₀⟩ | ⟨g₁, hg₁⟩
  · have hcg : IsConj γ (psl2zCoprodEquiv (Monoid.Coprod.inl g₀)) := by
      simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] using
        psl2zCoprodEquiv.toMonoidHom.map_isConj hg₀
    rw [psl2zCoprodEquiv_inl] at hcg
    by_cases hg₀1 : g₀ = 1
    · subst hg₀1; exact Or.inl (by simpa using hcg)
    · rw [zmod2_val_eq_one_of_ne_one hg₀1, pow_one] at hcg; exact Or.inr (Or.inl hcg)
  · have hcg : IsConj γ (psl2zCoprodEquiv (Monoid.Coprod.inr g₁)) := by
      simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] using
        psl2zCoprodEquiv.toMonoidHom.map_isConj hg₁
    rw [psl2zCoprodEquiv_inr] at hcg
    by_cases hg₁1 : g₁ = 1
    · subst hg₁1; exact Or.inl (by simpa using hcg)
    · rcases zmod3_val_eq_one_or_two_of_ne_one hg₁1 with h1 | h2
      · rw [h1, pow_one, coe_T_mul_coe_S_eq_coe_U_sq] at hcg; exact Or.inr (Or.inr (Or.inr hcg))
      · rw [h2, ← coe_U_eq_coe_T_mul_coe_S_sq] at hcg; exact Or.inr (Or.inr (Or.inl hcg))

private lemma orderOf_coe_U_sq : orderOf ((U : PSL(2, ℤ)) ^ 2) = 3 := by
  rw [← coe_T_mul_coe_S_eq_coe_U_sq]
  refine orderOf_eq_prime coe_T_mul_coe_S_pow_three fun h1 ↦ ?_
  have hU : (U : PSL(2, ℤ)) = 1 := by rw [coe_U_eq_coe_T_mul_coe_S_sq, h1, one_pow]
  have hord := orderOf_coe_U; rw [hU, orderOf_one] at hord; omega

/-- Every finite-order element of `PSL(2, ℤ)` has order `1`, `2`, or `3`. -/
theorem orderOf_mem_of_isOfFinOrder_psl2z {γ : PSL(2, ℤ)} (hγ : IsOfFinOrder γ) :
    orderOf γ ∈ ({1, 2, 3} : Finset ℕ) := by
  rcases isConj_psl2z_of_isOfFinOrder hγ with hc | hc | hc | hc <;>
    simp [isConj_orderOf_eq hc, orderOf_coe_U_sq]

/-- Exact characterization of finite element orders realized in `PSL(2, ℤ)`: a natural number `n`
is the order of a finite-order element of `PSL(2, ℤ)` if and only if `n ∈ {1, 2, 3}`. -/
theorem exists_isOfFinOrder_psl2z_orderOf_iff (n : ℕ) :
    (∃ γ : PSL(2, ℤ), IsOfFinOrder γ ∧ orderOf γ = n) ↔ n ∈ ({1, 2, 3} : Finset ℕ) := by
  refine ⟨fun ⟨γ, hγ, h⟩ ↦ h ▸ orderOf_mem_of_isOfFinOrder_psl2z hγ, fun hn ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl
  · exact ⟨1, IsOfFinOrder.one, orderOf_one⟩
  · exact ⟨(S : PSL(2, ℤ)), orderOf_pos_iff.mp (by simp), orderOf_coe_S⟩
  · exact ⟨(U : PSL(2, ℤ)), orderOf_pos_iff.mp (by simp), orderOf_coe_U⟩

/-- The parabolic translation `(T : PSL(2, ℤ))` does not have finite order (non-vacuity negative
witness for `IsOfFinOrder` on `PSL(2, ℤ)`). -/
theorem not_isOfFinOrder_coe_T : ¬ IsOfFinOrder (T : PSL(2, ℤ)) :=
  orderOf_eq_zero_iff.mp orderOf_coe_T

private lemma sl2z_ne_one_of_entry {A : SL(2, ℤ)} (h00 : (A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 ≠ 1) :
    A ≠ 1 := fun h ↦ h00 (congrArg (fun g : SL(2, ℤ) ↦ (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h)

private lemma orderOf_neg_one_sl2z : orderOf (-1 : SL(2, ℤ)) = 2 :=
  orderOf_eq_prime (by decide) (sl2z_ne_one_of_entry (by norm_num))

private lemma orderOf_U_sl2z : orderOf (U : SL(2, ℤ)) = 3 :=
  orderOf_eq_prime U_pow_three (sl2z_ne_one_of_entry (by rw [coe_U]; norm_num))

private lemma orderOf_S_sl2z : orderOf (S : SL(2, ℤ)) = 4 := by
  refine orderOf_eq_of_pow_and_pow_div_prime S_pow_four fun p hp hdiv ↦ ?_
  have hp2 : p = 2 := by
    have := Nat.le_of_dvd (by decide) hdiv; have := hp.two_le
    have : p ≠ 3 := fun h3 ↦ absurd (h3 ▸ hdiv) (by decide)
    have : p ≠ 4 := fun h4 ↦ absurd (h4 ▸ hp) (by decide)
    omega
  subst hp2; rw [show 4 / 2 = 2 from rfl, S_sq]; exact sl2z_ne_one_of_entry (by norm_num)

private lemma orderOf_R_sl2z : orderOf (R : SL(2, ℤ)) = 6 := by
  refine orderOf_eq_of_pow_and_pow_div_prime R_pow_six fun p hp hdiv ↦ ?_
  have hp_cases : p = 2 ∨ p = 3 := by
    have := Nat.le_of_dvd (by decide) hdiv; have := hp.two_le
    have : p ≠ 4 := fun h4 ↦ absurd (h4 ▸ hp) (by decide)
    have : p ≠ 5 := fun h5 ↦ absurd (h5 ▸ hdiv) (by decide)
    have : p ≠ 6 := fun h6 ↦ absurd (h6 ▸ hp) (by decide)
    omega
  rcases hp_cases with rfl | rfl
  · rw [show 6 / 2 = 3 from rfl, R_pow_three]; exact sl2z_ne_one_of_entry (by norm_num)
  · rw [show 6 / 3 = 2 from rfl]; refine sl2z_ne_one_of_entry ?_
    rw [Matrix.SpecialLinearGroup.coe_pow, coe_R, sq]; norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- Every finite-order matrix `A : SL(2, ℤ)` has order belonging to `{1, 2, 3, 4, 6}`. -/
theorem orderOf_mem_of_isOfFinOrder_sl2z {A : SL(2, ℤ)} (hA : IsOfFinOrder A) :
    orderOf A ∈ ({1, 2, 3, 4, 6} : Finset ℕ) := by
  let m := orderOf (A : PSL(2, ℤ))
  have hm : m ∈ ({1, 2, 3} : Finset ℕ) := orderOf_mem_of_isOfFinOrder_psl2z
    ((QuotientGroup.mk' (Subgroup.center SL(2, ℤ))).isOfFinOrder hA)
  have hcenter : A ^ m = 1 ∨ A ^ m = -1 := by
    have hp : ((A ^ m : SL(2, ℤ)) : PSL(2, ℤ)) = 1 := by
      rw [QuotientGroup.mk_pow, pow_orderOf_eq_one]
    rwa [QuotientGroup.eq_one_iff, Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
      at hp
  have hpow_2m : A ^ (2 * m) = 1 := by
    rw [mul_comm, pow_mul]; rcases hcenter with h1 | hneg1
    · rw [h1, one_pow]
    · rw [hneg1]; decide
  have hdvd : orderOf A ∣ 2 * m := orderOf_dvd_of_pow_eq_one hpow_2m
  have hpos : 0 < orderOf A := hA.orderOf_pos
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
  rcases hm with hm1 | hm2 | hm3
  · rw [hm1] at hdvd; have := Nat.le_of_dvd (by decide) hdvd; omega
  · rw [hm2] at hdvd; have := Nat.le_of_dvd (by decide) hdvd
    have : orderOf A ≠ 3 := fun h3 ↦ absurd (h3 ▸ hdvd) (by decide)
    omega
  · rw [hm3] at hdvd; have := Nat.le_of_dvd (by decide) hdvd
    have : orderOf A ≠ 4 := fun h4 ↦ absurd (h4 ▸ hdvd) (by decide)
    have : orderOf A ≠ 5 := fun h5 ↦ absurd (h5 ▸ hdvd) (by decide)
    omega

/-- Exact characterization of finite element orders realized in `SL(2, ℤ)`: a natural number `n`
is the order of a finite-order matrix in `SL(2, ℤ)` if and only if `n ∈ {1, 2, 3, 4, 6}`. -/
theorem exists_isOfFinOrder_sl2z_orderOf_iff (n : ℕ) :
    (∃ A : SL(2, ℤ), IsOfFinOrder A ∧ orderOf A = n) ↔ n ∈ ({1, 2, 3, 4, 6} : Finset ℕ) := by
  refine ⟨fun ⟨A, hA, h⟩ ↦ h ▸ orderOf_mem_of_isOfFinOrder_sl2z hA, fun hn ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, IsOfFinOrder.one, orderOf_one⟩
  · exact ⟨-1, orderOf_pos_iff.mp (by rw [orderOf_neg_one_sl2z]; decide), orderOf_neg_one_sl2z⟩
  · exact ⟨U, orderOf_pos_iff.mp (by rw [orderOf_U_sl2z]; decide), orderOf_U_sl2z⟩
  · exact ⟨S, orderOf_pos_iff.mp (by rw [orderOf_S_sl2z]; decide), orderOf_S_sl2z⟩
  · exact ⟨R, orderOf_pos_iff.mp (by rw [orderOf_R_sl2z]; decide), orderOf_R_sl2z⟩

/-- The integral translation `T : SL(2, ℤ)` does not have finite order (non-vacuity negative
witness for `IsOfFinOrder` on `SL(2, ℤ)`). -/
theorem not_isOfFinOrder_T : ¬ IsOfFinOrder (T : SL(2, ℤ)) := fun h ↦
  not_isOfFinOrder_coe_T ((QuotientGroup.mk' (Subgroup.center SL(2, ℤ))).isOfFinOrder h)

end ModularGroup
