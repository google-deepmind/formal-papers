module

public import PaperLib.GroupTheory.Amenable.Tiling
public import Mathlib.GroupTheory.CoprodI
public import TauCeti.GroupTheory.HNNExtension.Basic
public import TauCeti.GroupTheory.HNNExtension.Centralizer
public import TauCeti.GroupTheory.HNNExtension.DehnTwist
public import TauCeti.GroupTheory.HNNExtension.Double
public import TauCeti.GroupTheory.HNNExtension.FreeFactor
public import TauCeti.GroupTheory.HNNExtension.Map
public import TauCeti.GroupTheory.HNNExtension.Torsion

import TauCeti.GroupTheory.FreeGroup.ResiduallyP

/-!
# Chou's Property (P) for Free Groups, Free Products, and Ascending HNN Extensions

This module extends `PaperLib.GroupTheory.Amenable.Tiling` by establishing Chou's tiling
property (`Group.HasTilingProperty`) for free groups (`FreeGroup α`), binary and arbitrary
indexed free products (`Monoid.Coprod` and `Monoid.CoprodI`), directed-union extensions by `ℤ`,
and ascending HNN extensions (`HNNExtension G ⊤ B e`).

## Main declarations

* Free groups & free products: `Group.hasTilingProperty_freeGroup`,
  `Group.hasTilingProperty_coprod`, `Group.hasTilingProperty_coprodI`.
* Directed-union & HNN permanence: `Group.hasTilingProperty_of_directed_union_by_int`,
  `Group.hasTilingProperty_hnnExtension_top`, `Group.hasTilingProperty_ascendingHNN`.
* Concrete witness: `Group.hasTilingProperty_freeGroup_fin_two`.
-/

open Finset Function
open scoped Monoid.Coprod

namespace Group

section FreeAndHNN

/-- Every free group `FreeGroup α` (over an arbitrary type `α`) has Chou's tiling property. -/
public theorem hasTilingProperty_freeGroup (α : Type*) : HasTilingProperty (FreeGroup α) :=
  hasTilingProperty_of_residuallyFinite (FreeGroup α)

private lemma hasTilingProperty_of_isFreeGroup {F : Type*} [Group F] [IsFreeGroup F] :
    HasTilingProperty F :=
  (hasTilingProperty_congr (IsFreeGroup.toFreeGroup F)).mpr
    (hasTilingProperty_freeGroup (IsFreeGroup.Generators F))

section CartesianSubgroup

universe u v

private abbrev BoolFactor (G : Type u) (H : Type v) (b : Bool) : Type (max u v) :=
  cond b (ULift.{u, v} H) (ULift.{v, u} G)

private instance (G : Type u) (H : Type v) [Group G] [Group H] :
    ∀ b : Bool, Group (BoolFactor G H b)
  | false => inferInstanceAs (Group (ULift.{v, u} G))
  | true => inferInstanceAs (Group (ULift.{u, v} H))

private def coprodCommWord {G H : Type*} [Group G] [Group H]
    (g : {x : G // x ≠ 1}) (h : {y : H // y ≠ 1}) : G ∗ H :=
  Monoid.Coprod.inl g.val * Monoid.Coprod.inr h.val *
    (Monoid.Coprod.inl g.val)⁻¹ * (Monoid.Coprod.inr h.val)⁻¹

private lemma coprodCommWord_mem_ker {G H : Type*} [Group G] [Group H]
    (g : {x : G // x ≠ 1}) (h : {y : H // y ≠ 1}) :
    coprodCommWord g h ∈ (Monoid.Coprod.toProd (M := G) (N := H)).ker := by
  simp [coprodCommWord, MonoidHom.mem_ker]

private noncomputable def coprodEquivCoprodIBool (G : Type u) (H : Type v) [Group G] [Group H] :
    (G ∗ H) ≃* Monoid.CoprodI (BoolFactor G H) :=
  MonoidHom.toMulEquiv
    (Monoid.Coprod.lift
      ((Monoid.CoprodI.of (i := false)).comp MulEquiv.ulift.symm.toMonoidHom)
      ((Monoid.CoprodI.of (i := true)).comp MulEquiv.ulift.symm.toMonoidHom))
    (Monoid.CoprodI.lift fun b ↦ match b with
      | false => Monoid.Coprod.inl.comp MulEquiv.ulift.toMonoidHom
      | true => Monoid.Coprod.inr.comp MulEquiv.ulift.toMonoidHom)
    (by ext <;> rfl)
    (by ext b x; cases b <;> rfl)

private lemma coprodI_smul_length_le {ι : Type*} [DecidableEq ι] {M : ι → Type*}
    [∀ i, Group (M i)] [∀ i, DecidableEq (M i)] {i : ι} (m : M i)
    (w : Monoid.CoprodI.Word M) :
    (Monoid.CoprodI.of m • w).toList.length ≤ w.toList.length + 1 := by
  have hp : Monoid.CoprodI.Word.rcons (Monoid.CoprodI.Word.equivPair i w) = w :=
    (Monoid.CoprodI.Word.equivPair i).left_inv w
  have htail : (Monoid.CoprodI.Word.equivPair i w).tail.toList.length ≤ w.toList.length := by
    conv_rhs => rw [← hp]
    rw [Monoid.CoprodI.Word.rcons]; split_ifs <;> simp [Monoid.CoprodI.Word.cons]
  rw [Monoid.CoprodI.Word.of_smul_def, Monoid.CoprodI.Word.rcons]
  split_ifs <;> simp only [Monoid.CoprodI.Word.cons, List.length_cons] <;> omega

private lemma coprodI_of_smul_cons_same {ι : Type*} [DecidableEq ι] {M : ι → Type*}
    [∀ i, Group (M i)] [∀ i, DecidableEq (M i)] {i : ι} (m m' : M i)
    (w : Monoid.CoprodI.Word M) (h1 : w.fstIdx ≠ some i) (h2 : m' ≠ 1) :
    Monoid.CoprodI.of m • Monoid.CoprodI.Word.cons m' w h1 h2 =
      Monoid.CoprodI.Word.rcons ⟨m * m', w, h1⟩ := by
  rw [Monoid.CoprodI.Word.cons_eq_smul, Monoid.CoprodI.Word.of_smul_def,
    Monoid.CoprodI.Word.equivPair_smul_same, Monoid.CoprodI.Word.equivPair_eq_of_fstIdx_ne h1]
  exact congrArg Monoid.CoprodI.Word.rcons (by ext <;> simp)

private lemma fstIdx_cons_ne {ι : Type*} {M : ι → Type*} [∀ i, Group (M i)] {i j : ι}
    (hij : i ≠ j) (m : M i) (w : Monoid.CoprodI.Word M)
    (h1 : w.fstIdx ≠ some i) (h2 : m ≠ 1) :
    (Monoid.CoprodI.Word.cons m w h1 h2).fstIdx ≠ some j := by
  simp [Monoid.CoprodI.Word.fstIdx, Monoid.CoprodI.Word.cons, hij]

private lemma coprod_ker_surjective_freeGroup {G : Type u} {H : Type v} [Group G] [Group H] :
    Function.Surjective
      (FreeGroup.lift fun p : {x : G // x ≠ 1} × {y : H // y ≠ 1} ↦
        (⟨coprodCommWord p.1 p.2, coprodCommWord_mem_ker p.1 p.2⟩ :
          (Monoid.Coprod.toProd (M := G) (N := H)).ker)) := by
  classical
  let e := coprodEquivCoprodIBool G H
  let φ : FreeGroup ({x : G // x ≠ 1} × {y : H // y ≠ 1}) →*
      (Monoid.Coprod.toProd (M := G) (N := H)).ker :=
    FreeGroup.lift fun p ↦ ⟨coprodCommWord p.1 p.2, coprodCommWord_mem_ker p.1 p.2⟩
  let toProdM : Monoid.CoprodI (BoolFactor G H) →* G × H :=
    Monoid.Coprod.toProd.comp e.symm.toMonoidHom
  suffices h : ∀ (n : ℕ) (w : Monoid.CoprodI.Word (BoolFactor G H)), w.toList.length ≤ n →
      toProdM (Monoid.CoprodI.Word.prod w) = 1 →
      ∃ z, e (φ z : G ∗ H) = Monoid.CoprodI.Word.prod w by
    intro ⟨y, hy⟩
    let w := Monoid.CoprodI.Word.equiv (e y)
    have hprod : Monoid.CoprodI.Word.prod w = e y := Monoid.CoprodI.Word.equiv.left_inv (e y)
    have hkerM : toProdM (Monoid.CoprodI.Word.prod w) = 1 := by
      simp only [toProdM, hprod, MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
        e.symm_apply_apply]
      exact MonoidHom.mem_ker.mp hy
    obtain ⟨z, hz⟩ := h w.toList.length w le_rfl hkerM
    exact ⟨z, Subtype.ext (e.injective (hz.trans hprod))⟩
  intro n
  induction n with
  | zero =>
    intro w hlen _
    have hw : w = Monoid.CoprodI.Word.empty :=
      Monoid.CoprodI.Word.ext (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen))
    exact ⟨1, by simp [hw]⟩
  | succ n ih =>
    intro w hlen hker
    rcases w with ⟨l, hne1, hch⟩
    rcases l with _ | ⟨⟨i₁, m₁⟩, l₁⟩
    · exact ⟨1, by simp [Monoid.CoprodI.Word.prod]⟩
    · have hm1_ne : m₁ ≠ 1 := hne1 _ List.mem_cons_self
      rcases l₁ with _ | ⟨⟨i₂, m₂⟩, l₂⟩
      · have h1 : toProdM (Monoid.CoprodI.of m₁) = 1 := by
          simpa [Monoid.CoprodI.Word.prod] using hker
        cases i₁
        · exact absurd (by
            simpa [toProdM, e, coprodEquivCoprodIBool] using congrArg Prod.fst h1) hm1_ne
        · exact absurd (by
            simpa [toProdM, e, coprodEquivCoprodIBool] using congrArg Prod.snd h1) hm1_ne
      · have hm2_ne : m₂ ≠ 1 := hne1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have hi12 : i₁ ≠ i₂ := (List.isChain_cons.mp hch).1 ⟨i₂, m₂⟩ rfl
        rcases l₂ with _ | ⟨⟨i₃, m₃⟩, l₃⟩
        · have h1 : toProdM (Monoid.CoprodI.of m₁ * Monoid.CoprodI.of m₂) = 1 := by
            simpa [Monoid.CoprodI.Word.prod] using hker
          cases i₁ <;> cases i₂
          · exact absurd rfl hi12
          · exact absurd (by
              simpa [toProdM, e, coprodEquivCoprodIBool] using congrArg Prod.fst h1) hm1_ne
          · exact absurd (by
              simpa [toProdM, e, coprodEquivCoprodIBool] using congrArg Prod.snd h1) hm1_ne
          · exact absurd rfl hi12
        · have hi23 : i₂ ≠ i₃ :=
            (List.isChain_cons.mp (List.isChain_cons.mp hch).2).1 ⟨i₃, m₃⟩ rfl
          have hi31 : i₃ = i₁ := by cases i₁ <;> cases i₂ <;> cases i₃ <;> simp_all
          subst hi31
          let w₃ : Monoid.CoprodI.Word (BoolFactor G H) :=
            ⟨l₃, fun p hp ↦ hne1 p (by simp [hp]),
              (List.isChain_cons.mp (List.isChain_cons.mp (List.isChain_cons.mp hch).2).2).2⟩
          have hw3_fst : w₃.fstIdx ≠ some i₃ := by
            rw [Monoid.CoprodI.Word.fstIdx]
            rcases hl3 : l₃ with _ | ⟨⟨i₄, m₄⟩, l₄⟩
            · simp [w₃, hl3]
            · have hch3 := (List.isChain_cons.mp (List.isChain_cons.mp
                (List.isChain_cons.mp hch).2).2).1 ⟨i₄, m₄⟩ (by simp [hl3])
              intro heq
              have h43 : i₄ = i₃ := by simpa [w₃, hl3] using heq
              exact hch3 h43.symm
          let u := Monoid.CoprodI.Word.rcons ⟨m₁ * m₃, w₃, hw3_fst⟩
          have hu_len : u.toList.length ≤ l₃.length + 1 := by
            by_cases hm13 : m₁ * m₃ = 1
            · simp [u, Monoid.CoprodI.Word.rcons, dite_eq_left hm13, w₃]
            · simp [u, Monoid.CoprodI.Word.rcons, dite_eq_right hm13,
                Monoid.CoprodI.Word.cons, w₃]
          let w' := Monoid.CoprodI.of m₂ • u
          have hlen' : l₃.length + 2 ≤ n := by
            simpa [Nat.add_assoc] using Nat.le_of_succ_le_succ hlen
          have hs : w'.toList.length ≤ u.toList.length + 1 := coprodI_smul_length_le m₂ u
          have hw'_len : w'.toList.length ≤ n := by omega
          have hw'_prod : Monoid.CoprodI.Word.prod w' =
              Monoid.CoprodI.of m₂ * Monoid.CoprodI.of m₁ * Monoid.CoprodI.of m₃ *
                Monoid.CoprodI.Word.prod w₃ := by
            rw [show w' = Monoid.CoprodI.of m₂ • u from rfl, Monoid.CoprodI.Word.prod_smul,
              show u = Monoid.CoprodI.Word.rcons ⟨m₁ * m₃, w₃, hw3_fst⟩ from rfl,
              Monoid.CoprodI.Word.prod_rcons, map_mul]
            simp only [mul_assoc]
          have hw_prod :
              Monoid.CoprodI.Word.prod
                  ⟨⟨i₃, m₁⟩ :: ⟨i₂, m₂⟩ :: ⟨i₃, m₃⟩ :: l₃,
                    hne1, hch⟩ =
                Monoid.CoprodI.of m₁ * Monoid.CoprodI.of m₂ *
                  Monoid.CoprodI.of m₃ * Monoid.CoprodI.Word.prod w₃ := by
            simp [Monoid.CoprodI.Word.prod, w₃, mul_assoc]
          have hcomm_step : ∃ z₀ : FreeGroup ({x : G // x ≠ 1} × {y : H // y ≠ 1}),
              e (φ z₀ : G ∗ H) = Monoid.CoprodI.of m₁ * Monoid.CoprodI.of m₂ *
                (Monoid.CoprodI.of m₁)⁻¹ * (Monoid.CoprodI.of m₂)⁻¹ := by
            cases i₃ <;> cases i₂
            · exact absurd rfl hi12
            · refine ⟨FreeGroup.of (⟨m₁.down, fun h ↦ hm1_ne (ULift.ext h)⟩,
                ⟨m₂.down, fun h ↦ hm2_ne (ULift.ext h)⟩), ?_⟩
              simp [φ, e, coprodEquivCoprodIBool, coprodCommWord, mul_assoc]; rfl
            · refine ⟨(FreeGroup.of (⟨m₂.down, fun h ↦ hm2_ne (ULift.ext h)⟩,
                ⟨m₁.down, fun h ↦ hm1_ne (ULift.ext h)⟩))⁻¹, ?_⟩
              simp [φ, e, coprodEquivCoprodIBool, coprodCommWord, mul_inv_rev, mul_assoc]; rfl
            · exact absurd rfl hi12
          obtain ⟨z₀, hz₀⟩ := hcomm_step
          have hmul_eq : e (φ z₀ : G ∗ H) * Monoid.CoprodI.Word.prod w' =
              Monoid.CoprodI.Word.prod
                ⟨⟨i₃, m₁⟩ :: ⟨i₂, m₂⟩ :: ⟨i₃, m₃⟩ :: l₃,
                  hne1, hch⟩ := by
            rw [hz₀, hw'_prod, hw_prod]; group
          have hker' : toProdM (Monoid.CoprodI.Word.prod w') = 1 := by
            have h0 : toProdM (e (φ z₀ : G ∗ H)) = 1 := by
              simp only [toProdM, MonoidHom.coe_comp, Function.comp_apply,
                MulEquiv.coe_toMonoidHom, e.symm_apply_apply]
              exact (φ z₀).property
            have h1 := congrArg toProdM hmul_eq
            rw [map_mul, h0, one_mul, hker] at h1; exact h1
          obtain ⟨z', hz'⟩ := ih w' hw'_len hker'
          exact ⟨z₀ * z', by rw [map_mul, Subgroup.coe_mul, map_mul, hz', hmul_eq]⟩

private noncomputable def coprodCommWordPsi (G : Type u) (H : Type v) [Group G] [Group H] :
    FreeGroup ({x : G // x ≠ 1} × {y : H // y ≠ 1}) →* Monoid.CoprodI (BoolFactor G H) :=
  (coprodEquivCoprodIBool G H).toMonoidHom.comp (Monoid.Coprod.toProd.ker.subtype.comp
    (FreeGroup.lift fun p ↦ ⟨coprodCommWord p.1 p.2, coprodCommWord_mem_ker p.1 p.2⟩))

private lemma coprodCommWordPsi_of {G : Type u} {H : Type v} [Group G] [Group H]
    (g : {x : G // x ≠ 1}) (h : {y : H // y ≠ 1}) :
    coprodCommWordPsi G H (FreeGroup.of (g, h)) =
      Monoid.CoprodI.of (i := false) (ULift.up g.val : BoolFactor G H false) *
        Monoid.CoprodI.of (i := true) (ULift.up h.val : BoolFactor G H true) *
        Monoid.CoprodI.of (i := false) (ULift.up g.val⁻¹ : BoolFactor G H false) *
        Monoid.CoprodI.of (i := true) (ULift.up h.val⁻¹ : BoolFactor G H true) := by
  simp [coprodCommWordPsi, coprodEquivCoprodIBool, coprodCommWord]
  simp only [← map_inv]; rfl

private lemma coprod_comm_pos_smul {G : Type u} {H : Type v} [Group G] [Group H]
    [∀ b, DecidableEq (BoolFactor G H b)] (g₁ : {x : G // x ≠ 1}) (h₁ : {y : H // y ≠ 1})
    (w : Monoid.CoprodI.Word (BoolFactor G H))
    (hcase : (∃ (g₂ : {x : G // x ≠ 1}) (h₂ : {y : H // y ≠ 1}) (w₀ : _)
        (h_fst : w₀.fstIdx ≠ some false),
        w = Monoid.CoprodI.Word.cons (i := true) (ULift.up h₂.val : BoolFactor G H true)
          (Monoid.CoprodI.Word.cons (i := false) (ULift.up g₂.val : BoolFactor G H false) w₀ h_fst
            (fun h ↦ g₂.property (congrArg ULift.down h)))
          (fstIdx_cons_ne (by decide) _ _ _ _) (fun h ↦ h₂.property (congrArg ULift.down h)) ∧
        (g₁, h₁) ≠ (g₂, h₂)) ∨ w.fstIdx ≠ some true) :
    ∃ (w_tail : Monoid.CoprodI.Word (BoolFactor G H)) (h_fst : w_tail.fstIdx ≠ some true),
      coprodCommWordPsi G H (FreeGroup.of (g₁, h₁)) • w =
        Monoid.CoprodI.Word.cons (i := false) (ULift.up g₁.val : BoolFactor G H false)
          (Monoid.CoprodI.Word.cons (i := true) (ULift.up h₁.val : BoolFactor G H true) w_tail h_fst
            (fun h ↦ h₁.property (congrArg ULift.down h)))
          (fstIdx_cons_ne (by decide) _ _ _ _) (fun h ↦ g₁.property (congrArg ULift.down h)) := by
  rw [coprodCommWordPsi_of g₁ h₁, mul_assoc, mul_assoc, mul_smul, mul_smul, mul_smul]
  have hg1_inv : (ULift.up g₁.val⁻¹ : BoolFactor G H false) ≠ 1 :=
    fun h ↦ g₁.property (inv_eq_one.mp (congrArg ULift.down h))
  have hh1_inv : (ULift.up h₁.val⁻¹ : BoolFactor G H true) ≠ 1 :=
    fun h ↦ h₁.property (inv_eq_one.mp (congrArg ULift.down h))
  rcases hcase with ⟨g₂, h₂, w₀, h_fst, rfl, hne⟩ | h_not_true
  · rw [coprodI_of_smul_cons_same]
    by_cases hh_eq : h₁ = h₂
    · subst hh_eq
      have hg_ne : g₁ ≠ g₂ := fun hg ↦ hne (Prod.ext hg rfl)
      have hm1 : (ULift.up h₁.val⁻¹ : BoolFactor G H true) * ULift.up h₁.val = 1 :=
        ULift.ext (inv_mul_cancel h₁.val)
      rw [Monoid.CoprodI.Word.rcons, dite_eq_left hm1, coprodI_of_smul_cons_same]
      have hm_ne : (ULift.up g₁.val⁻¹ : BoolFactor G H false) * ULift.up g₂.val ≠ 1 :=
        fun hm ↦ hg_ne (Subtype.ext (inv_mul_eq_one.mp (congrArg ULift.down hm)))
      rw [Monoid.CoprodI.Word.rcons, dite_eq_right hm_ne]
      refine ⟨Monoid.CoprodI.Word.cons (i := false)
          ((ULift.up g₁.val⁻¹ : BoolFactor G H false) * ULift.up g₂.val) w₀ h_fst hm_ne,
        fstIdx_cons_ne (by decide) _ _ _ _, ?_⟩
      simp only [Monoid.CoprodI.Word.cons_eq_smul]
    · have hm_ne : (ULift.up h₁.val⁻¹ : BoolFactor G H true) * ULift.up h₂.val ≠ 1 :=
        fun hm ↦ hh_eq (Subtype.ext (inv_mul_eq_one.mp (congrArg ULift.down hm)))
      rw [Monoid.CoprodI.Word.rcons, dite_eq_right hm_ne]
      refine ⟨Monoid.CoprodI.Word.cons (i := false) (ULift.up g₁.val⁻¹ : BoolFactor G H false)
          (Monoid.CoprodI.Word.cons (i := true)
            ((ULift.up h₁.val⁻¹ : BoolFactor G H true) * ULift.up h₂.val)
            (Monoid.CoprodI.Word.cons (i := false) (ULift.up g₂.val : BoolFactor G H false) w₀
              h_fst (fun h ↦ g₂.property (congrArg ULift.down h)))
            (fstIdx_cons_ne (by decide) _ _ _ _) hm_ne)
          (fstIdx_cons_ne (by decide) _ _ _ _) hg1_inv,
        fstIdx_cons_ne (by decide) _ _ _ _, ?_⟩
      simp only [Monoid.CoprodI.Word.cons_eq_smul]
  · refine ⟨Monoid.CoprodI.Word.cons (i := false) (ULift.up g₁.val⁻¹ : BoolFactor G H false)
      (Monoid.CoprodI.Word.cons (i := true) (ULift.up h₁.val⁻¹ : BoolFactor G H true) w
        h_not_true hh1_inv)
      (fstIdx_cons_ne (by decide) _ _ _ _) hg1_inv, fstIdx_cons_ne (by decide) _ _ _ _, ?_⟩
    simp only [Monoid.CoprodI.Word.cons_eq_smul]

private lemma coprod_comm_neg_smul {G : Type u} {H : Type v} [Group G] [Group H]
    [∀ b, DecidableEq (BoolFactor G H b)] (g₁ : {x : G // x ≠ 1}) (h₁ : {y : H // y ≠ 1})
    (w : Monoid.CoprodI.Word (BoolFactor G H))
    (hcase : (∃ (g₂ : {x : G // x ≠ 1}) (h₂ : {y : H // y ≠ 1}) (w₀ : _)
        (h_fst : w₀.fstIdx ≠ some true),
        w = Monoid.CoprodI.Word.cons (i := false) (ULift.up g₂.val : BoolFactor G H false)
          (Monoid.CoprodI.Word.cons (i := true) (ULift.up h₂.val : BoolFactor G H true) w₀ h_fst
            (fun h ↦ h₂.property (congrArg ULift.down h)))
          (fstIdx_cons_ne (by decide) _ _ _ _) (fun h ↦ g₂.property (congrArg ULift.down h)) ∧
        (g₁, h₁) ≠ (g₂, h₂)) ∨ w.fstIdx ≠ some false) :
    ∃ (w_tail : Monoid.CoprodI.Word (BoolFactor G H)) (h_fst : w_tail.fstIdx ≠ some false),
      (coprodCommWordPsi G H (FreeGroup.of (g₁, h₁)))⁻¹ • w =
        Monoid.CoprodI.Word.cons (i := true) (ULift.up h₁.val : BoolFactor G H true)
          (Monoid.CoprodI.Word.cons (i := false) (ULift.up g₁.val : BoolFactor G H false) w_tail
            h_fst (fun h ↦ g₁.property (congrArg ULift.down h)))
          (fstIdx_cons_ne (by decide) _ _ _ _) (fun h ↦ h₁.property (congrArg ULift.down h)) := by
  have hinv : (coprodCommWordPsi G H (FreeGroup.of (g₁, h₁)))⁻¹ =
      Monoid.CoprodI.of (i := true) (ULift.up h₁.val : BoolFactor G H true) *
        Monoid.CoprodI.of (i := false) (ULift.up g₁.val : BoolFactor G H false) *
        Monoid.CoprodI.of (i := true) (ULift.up h₁.val⁻¹ : BoolFactor G H true) *
        Monoid.CoprodI.of (i := false) (ULift.up g₁.val⁻¹ : BoolFactor G H false) := by
    rw [coprodCommWordPsi_of g₁ h₁]
    simp only [mul_inv_rev, mul_assoc, ← map_inv]
    rw [show (ULift.up h₁.val⁻¹ : BoolFactor G H true)⁻¹ = ULift.up h₁.val from
        ULift.ext (inv_inv _),
      show (ULift.up g₁.val⁻¹ : BoolFactor G H false)⁻¹ = ULift.up g₁.val from
        ULift.ext (inv_inv _),
      show (ULift.up h₁.val : BoolFactor G H true)⁻¹ = ULift.up h₁.val⁻¹ from ULift.ext rfl,
      show (ULift.up g₁.val : BoolFactor G H false)⁻¹ = ULift.up g₁.val⁻¹ from ULift.ext rfl]
  rw [hinv, mul_smul, mul_smul, mul_smul]
  have hg1_inv : (ULift.up g₁.val⁻¹ : BoolFactor G H false) ≠ 1 :=
    fun h ↦ g₁.property (inv_eq_one.mp (congrArg ULift.down h))
  have hh1_inv : (ULift.up h₁.val⁻¹ : BoolFactor G H true) ≠ 1 :=
    fun h ↦ h₁.property (inv_eq_one.mp (congrArg ULift.down h))
  rcases hcase with ⟨g₂, h₂, w₀, h_fst, rfl, hne⟩ | h_not_false
  · rw [coprodI_of_smul_cons_same]
    by_cases hg_eq : g₁ = g₂
    · subst hg_eq
      have hh_ne : h₁ ≠ h₂ := fun hh ↦ hne (Prod.ext rfl hh)
      have hm1 : (ULift.up g₁.val⁻¹ : BoolFactor G H false) * ULift.up g₁.val = 1 :=
        ULift.ext (inv_mul_cancel g₁.val)
      rw [Monoid.CoprodI.Word.rcons, dite_eq_left hm1, coprodI_of_smul_cons_same]
      have hm_ne : (ULift.up h₁.val⁻¹ : BoolFactor G H true) * ULift.up h₂.val ≠ 1 :=
        fun hm ↦ hh_ne (Subtype.ext (inv_mul_eq_one.mp (congrArg ULift.down hm)))
      rw [Monoid.CoprodI.Word.rcons, dite_eq_right hm_ne]
      refine ⟨Monoid.CoprodI.Word.cons (i := true)
          ((ULift.up h₁.val⁻¹ : BoolFactor G H true) * ULift.up h₂.val) w₀ h_fst hm_ne,
        fstIdx_cons_ne (by decide) _ _ _ _, ?_⟩
      simp only [Monoid.CoprodI.Word.cons_eq_smul]
    · have hm_ne : (ULift.up g₁.val⁻¹ : BoolFactor G H false) * ULift.up g₂.val ≠ 1 :=
        fun hm ↦ hg_eq (Subtype.ext (inv_mul_eq_one.mp (congrArg ULift.down hm)))
      rw [Monoid.CoprodI.Word.rcons, dite_eq_right hm_ne]
      refine ⟨Monoid.CoprodI.Word.cons (i := true) (ULift.up h₁.val⁻¹ : BoolFactor G H true)
          (Monoid.CoprodI.Word.cons (i := false)
            ((ULift.up g₁.val⁻¹ : BoolFactor G H false) * ULift.up g₂.val)
            (Monoid.CoprodI.Word.cons (i := true) (ULift.up h₂.val : BoolFactor G H true) w₀
              h_fst (fun h ↦ h₂.property (congrArg ULift.down h)))
            (fstIdx_cons_ne (by decide) _ _ _ _) hm_ne)
          (fstIdx_cons_ne (by decide) _ _ _ _) hh1_inv,
        fstIdx_cons_ne (by decide) _ _ _ _, ?_⟩
      simp only [Monoid.CoprodI.Word.cons_eq_smul]
  · refine ⟨Monoid.CoprodI.Word.cons (i := true) (ULift.up h₁.val⁻¹ : BoolFactor G H true)
      (Monoid.CoprodI.Word.cons (i := false) (ULift.up g₁.val⁻¹ : BoolFactor G H false) w
        h_not_false hg1_inv)
      (fstIdx_cons_ne (by decide) _ _ _ _) hh1_inv, fstIdx_cons_ne (by decide) _ _ _ _, ?_⟩
    simp only [Monoid.CoprodI.Word.cons_eq_smul]

private lemma coprod_comm_word_ne {G : Type u} {H : Type v} [Group G] [Group H]
    [∀ b, DecidableEq (BoolFactor G H b)]
    (L : List (({x : G // x ≠ 1} × {y : H // y ≠ 1}) × Bool))
    (hne : L ≠ []) (hch : L.IsChain (fun a b ↦ a.1 = b.1 → a.2 = b.2)) :
    ∃ (w_tail : Monoid.CoprodI.Word (BoolFactor G H)), match L.head? with
      | some ((g, h), true) =>
        ∃ h_fst : w_tail.fstIdx ≠ some true,
          coprodCommWordPsi G H (FreeGroup.mk L) •
            (Monoid.CoprodI.Word.empty : Monoid.CoprodI.Word _) =
            Monoid.CoprodI.Word.cons (i := false) (ULift.up g.val : BoolFactor G H false)
              (Monoid.CoprodI.Word.cons (i := true) (ULift.up h.val : BoolFactor G H true) w_tail
                h_fst (fun h' ↦ h.property (congrArg ULift.down h')))
              (fstIdx_cons_ne (by decide) _ _ _ _) (fun g' ↦ g.property (congrArg ULift.down g'))
      | some ((g, h), false) =>
        ∃ h_fst : w_tail.fstIdx ≠ some false,
          coprodCommWordPsi G H (FreeGroup.mk L) •
            (Monoid.CoprodI.Word.empty : Monoid.CoprodI.Word _) =
            Monoid.CoprodI.Word.cons (i := true) (ULift.up h.val : BoolFactor G H true)
              (Monoid.CoprodI.Word.cons (i := false) (ULift.up g.val : BoolFactor G H false) w_tail
                h_fst (fun g' ↦ g.property (congrArg ULift.down g')))
              (fstIdx_cons_ne (by decide) _ _ _ _) (fun h' ↦ h.property (congrArg ULift.down h'))
      | none => True := by
  induction L with
  | nil => exact absurd rfl hne
  | cons a L ih =>
    rcases a with ⟨⟨g₁, h₁⟩, ε₁⟩
    have hmk_pos : FreeGroup.mk [((g₁, h₁), true)] = FreeGroup.of (g₁, h₁) := rfl
    have hmk_neg : FreeGroup.mk [((g₁, h₁), false)] = (FreeGroup.of (g₁, h₁))⁻¹ := rfl
    rcases L with _ | ⟨⟨⟨g₂, h₂⟩, ε₂⟩, L'⟩
    · cases ε₁
      · obtain ⟨wt, hfst, hwt⟩ := coprod_comm_neg_smul g₁ h₁ Monoid.CoprodI.Word.empty
          (Or.inr (by simp [Monoid.CoprodI.Word.fstIdx, Monoid.CoprodI.Word.empty]))
        exact ⟨wt, hfst, by simpa [hmk_neg, map_inv] using hwt⟩
      · obtain ⟨wt, hfst, hwt⟩ := coprod_comm_pos_smul g₁ h₁ Monoid.CoprodI.Word.empty
          (Or.inr (by simp [Monoid.CoprodI.Word.fstIdx, Monoid.CoprodI.Word.empty]))
        exact ⟨wt, hfst, by simpa [hmk_pos] using hwt⟩
    · obtain ⟨wt', hih⟩ := ih (List.cons_ne_nil _ _) (List.isChain_cons.mp hch).2
      have hch1 := (List.isChain_cons.mp hch).1 ((g₂, h₂), ε₂) rfl
      have hmk : FreeGroup.mk (((g₁, h₁), ε₁) :: ((g₂, h₂), ε₂) :: L') =
          FreeGroup.mk [((g₁, h₁), ε₁)] * FreeGroup.mk (((g₂, h₂), ε₂) :: L') := rfl
      rw [hmk, map_mul, mul_smul]
      let w2 : Monoid.CoprodI.Word (BoolFactor G H) :=
        coprodCommWordPsi G H (FreeGroup.mk (((g₂, h₂), ε₂) :: L')) •
          (Monoid.CoprodI.Word.empty : Monoid.CoprodI.Word (BoolFactor G H))
      cases ε₁ <;> cases ε₂
      · obtain ⟨_, hwt'⟩ := hih
        have hfst_next : w2.fstIdx ≠ some false := by
          dsimp only [w2]; rw [hwt']; exact fstIdx_cons_ne (by decide) _ _ _ _
        obtain ⟨wt, hfst, hwt⟩ := coprod_comm_neg_smul g₁ h₁ w2 (Or.inr hfst_next)
        exact ⟨wt, hfst, by simpa [hmk_neg, map_inv] using hwt⟩
      · obtain ⟨hfst', hwt'⟩ := hih
        obtain ⟨wt, hfst, hwt⟩ := coprod_comm_neg_smul g₁ h₁ w2
          (Or.inl ⟨g₂, h₂, wt', hfst', hwt', fun heq ↦ Bool.false_ne_true (hch1 heq)⟩)
        exact ⟨wt, hfst, by simpa [hmk_neg, map_inv] using hwt⟩
      · obtain ⟨hfst', hwt'⟩ := hih
        obtain ⟨wt, hfst, hwt⟩ := coprod_comm_pos_smul g₁ h₁ w2
          (Or.inl ⟨g₂, h₂, wt', hfst', hwt',
            fun heq ↦ Bool.false_ne_true.symm (hch1 heq)⟩)
        exact ⟨wt, hfst, by simpa [hmk_pos] using hwt⟩
      · obtain ⟨_, hwt'⟩ := hih
        have hfst_next : w2.fstIdx ≠ some true := by
          dsimp only [w2]; rw [hwt']; exact fstIdx_cons_ne (by decide) _ _ _ _
        obtain ⟨wt, hfst, hwt⟩ := coprod_comm_pos_smul g₁ h₁ w2 (Or.inr hfst_next)
        exact ⟨wt, hfst, by simpa [hmk_pos] using hwt⟩

private lemma coprod_ker_injective_freeGroup {G : Type u} {H : Type v} [Group G] [Group H] :
    Function.Injective
      (FreeGroup.lift fun p : {x : G // x ≠ 1} × {y : H // y ≠ 1} ↦
        (⟨coprodCommWord p.1 p.2, coprodCommWord_mem_ker p.1 p.2⟩ :
          (Monoid.Coprod.toProd (M := G) (N := H)).ker)) := by
  classical
  rw [injective_iff_map_eq_one]
  intro z hz
  have hz' : coprodCommWordPsi G H z = 1 := by
    have hval : ((FreeGroup.lift fun p : {x : G // x ≠ 1} × {y : H // y ≠ 1} ↦
        (⟨coprodCommWord p.1 p.2, coprodCommWord_mem_ker p.1 p.2⟩ :
          (Monoid.Coprod.toProd (M := G) (N := H)).ker)) z : G ∗ H) = 1 := by rw [hz]; rfl
    simp [coprodCommWordPsi, hval]
  rw [← FreeGroup.mk_toWord (x := z)]
  by_contra hne1
  have hne : z.toWord ≠ [] := fun hnil ↦ hne1 (by rw [hnil, FreeGroup.one_eq_mk])
  obtain ⟨wt, hwt⟩ := coprod_comm_word_ne z.toWord hne FreeGroup.isReduced_toWord
  have hsmul1 : coprodCommWordPsi G H (FreeGroup.mk z.toWord) •
      (Monoid.CoprodI.Word.empty : Monoid.CoprodI.Word (BoolFactor G H)) =
      Monoid.CoprodI.Word.empty := by rw [FreeGroup.mk_toWord, hz', one_smul]
  rcases hhead : z.toWord with _ | ⟨⟨⟨g, h⟩, ε⟩, L'⟩
  · exact hne hhead
  · rw [hhead] at hwt
    cases ε <;> obtain ⟨_, heq⟩ := hwt <;> rw [← hhead, hsmul1] at heq <;>
      exact absurd (congrArg Monoid.CoprodI.Word.toList heq)
        (by simp [Monoid.CoprodI.Word.cons, Monoid.CoprodI.Word.empty])

end CartesianSubgroup

/-- Free product permanence: if `G` and `H` have Chou's tiling property, then `G ∗ H` has Chou's
tiling property. -/
public theorem hasTilingProperty_coprod {G H : Type*} [Group G] [Group H]
    (hG : HasTilingProperty G) (hH : HasTilingProperty H) : HasTilingProperty (G ∗ H) := by
  let f : FreeGroup ({x : G // x ≠ 1} × {y : H // y ≠ 1}) →*
      (Monoid.Coprod.toProd (M := G) (N := H)).ker :=
    FreeGroup.lift fun p ↦ ⟨coprodCommWord p.1 p.2, coprodCommWord_mem_ker p.1 p.2⟩
  have hker_free : IsFreeGroup (Monoid.Coprod.toProd (M := G) (N := H)).ker :=
    IsFreeGroup.ofMulEquiv
      (MulEquiv.ofBijective f ⟨coprod_ker_injective_freeGroup, coprod_ker_surjective_freeGroup⟩)
  exact hasTilingProperty_of_shortExact Monoid.Coprod.toProd Monoid.Coprod.toProd_surjective
    hasTilingProperty_of_isFreeGroup (hasTilingProperty_prod hG hH)

private theorem hasTilingProperty_coprodI_fin :
    ∀ (n : ℕ) (G : Fin n → Type*) [∀ i, Group (G i)],
      (∀ i, HasTilingProperty (G i)) → HasTilingProperty (Monoid.CoprodI G) := by
  intro n
  induction n with
  | zero =>
    intro G _ _
    have : Subsingleton (Monoid.CoprodI G) := ⟨fun x y ↦ by
      have h1 : ∀ z : Monoid.CoprodI G, z = 1 := fun z ↦ by
        induction z using Monoid.CoprodI.induction_on with
        | one => rfl
        | of i => exact Fin.elim0 i
        | mul _ _ ih1 ih2 => rw [ih1, ih2, mul_one]
      rw [h1 x, h1 y]⟩
    exact hasTilingProperty_of_finite _
  | succ n ih =>
    intro G _ hG
    let G' : Fin n → Type _ := fun k ↦ G k.succ
    have hG' : HasTilingProperty (Monoid.CoprodI G') := ih G' fun k ↦ hG k.succ
    let iso : Monoid.CoprodI G ≃* (G 0 ∗ Monoid.CoprodI G') :=
      MonoidHom.toMulEquiv
        (Monoid.CoprodI.lift (Fin.cases (motive := fun i ↦ G i →* G 0 ∗ Monoid.CoprodI G')
          Monoid.Coprod.inl
          fun k ↦ Monoid.Coprod.inr.comp (Monoid.CoprodI.of (M := G') (i := k))))
        (Monoid.Coprod.lift (Monoid.CoprodI.of (i := 0))
          (Monoid.CoprodI.lift fun k ↦ Monoid.CoprodI.of (i := k.succ)))
        (by ext i x; revert x; exact Fin.cases (fun x ↦ by simp) (fun k x ↦ by simp) i)
        (by ext <;> simp)
    exact (hasTilingProperty_congr iso).mpr (hasTilingProperty_coprod (hG 0) hG')

private noncomputable def coprodIEquivOfEquiv {ι κ : Type*} {G : ι → Type*}
    [∀ i, Group (G i)] (e : κ ≃ ι) :
    Monoid.CoprodI (fun k ↦ G (e k)) ≃* Monoid.CoprodI G := by
  classical
  let φ : Monoid.CoprodI (fun k ↦ G (e k)) →* Monoid.CoprodI G :=
    Monoid.CoprodI.lift fun k ↦ Monoid.CoprodI.of (i := e k)
  refine MulEquiv.ofBijective φ ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_one]
    intro x hx
    let w := Monoid.CoprodI.Word.equiv x
    have hprod : Monoid.CoprodI.Word.prod w = x := Monoid.CoprodI.Word.equiv.left_inv x
    let w' : Monoid.CoprodI.Word G :=
      { toList := w.toList.map fun p ↦ ⟨e p.1, p.2⟩
        ne_one := fun p hp ↦ by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact w.ne_one q hq
        chain_ne := List.isChain_map_of_isChain
          (fun p : (k : κ) × G (e k) ↦ (⟨e p.1, p.2⟩ : (i : ι) × G i))
          (fun _ _ h ↦ e.injective.ne h) w.chain_ne }
    have hprod' : Monoid.CoprodI.Word.prod w' = φ (Monoid.CoprodI.Word.prod w) := by
      simp only [Monoid.CoprodI.Word.prod, w', List.map_map]
      induction w.toList with
      | nil => simp
      | cons p ps ih => simp [List.map_cons, List.prod_cons, map_mul, ih, φ]
    have hw'_empty : w' = Monoid.CoprodI.Word.empty :=
      (Monoid.CoprodI.Word.equiv (M := G)).symm.injective
        (by simpa [Monoid.CoprodI.Word.equiv] using
          (show Monoid.CoprodI.Word.prod w' = 1 by rw [hprod', hprod, hx]))
    have hnil : w.toList = [] := by
      simpa [w', Monoid.CoprodI.Word.empty] using congrArg Monoid.CoprodI.Word.toList hw'_empty
    have hw : w = Monoid.CoprodI.Word.empty := Monoid.CoprodI.Word.ext hnil
    rw [← hprod, hw, Monoid.CoprodI.Word.prod_empty]
  · intro y
    induction y using Monoid.CoprodI.induction_on with
    | one => exact ⟨1, map_one _⟩
    | of i m =>
      obtain ⟨k, rfl⟩ := e.surjective i; exact ⟨Monoid.CoprodI.of (i := k) m, by simp [φ]⟩
    | mul x y ihx ihy =>
      obtain ⟨a, ha⟩ := ihx
      obtain ⟨b, hb⟩ := ihy
      exact ⟨a * b, by simp [map_mul, ha, hb]⟩

/-- Arbitrary indexed free product permanence: if every `G i` has Chou's tiling property, then
`Monoid.CoprodI G` has Chou's tiling property. -/
public theorem hasTilingProperty_coprodI {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    (hG : ∀ i, HasTilingProperty (G i)) : HasTilingProperty (Monoid.CoprodI G) := by
  classical
  apply hasTilingProperty_of_forall_finset_exists_subgroup
  let incl (J : Finset ι) : Monoid.CoprodI (fun j : J ↦ G j) →* Monoid.CoprodI G :=
    Monoid.CoprodI.lift fun j ↦ Monoid.CoprodI.of (i := j.val)
  have hincl_inj : ∀ J : Finset ι, Function.Injective (incl J) := fun J ↦ by
    let retr : Monoid.CoprodI G →* Monoid.CoprodI (fun j : J ↦ G j) :=
      Monoid.CoprodI.lift fun i ↦ if h : i ∈ J then
        (Monoid.CoprodI.of (M := fun j : J ↦ G j) (i := ⟨i, h⟩) :
          G i →* Monoid.CoprodI (fun j : J ↦ G j)) else 1
    exact Function.LeftInverse.injective (f := incl J) (g := retr) fun x ↦ by
      induction x using Monoid.CoprodI.induction_on with
      | one => simp
      | of j m => simp [incl, retr, j.property]
      | mul _ _ ihx ihy => simp [map_mul, ihx, ihy]
  have hincl_mono :
      ∀ {J₁ J₂ : Finset ι}, J₁ ⊆ J₂ → (incl J₁).range ≤ (incl J₂).range := by
    rintro J₁ J₂ hsub _ ⟨x, rfl⟩
    let emb : Monoid.CoprodI (fun j : J₁ ↦ G j) →* Monoid.CoprodI (fun j : J₂ ↦ G j) :=
      Monoid.CoprodI.lift fun j ↦
        (Monoid.CoprodI.of (M := fun k : J₂ ↦ G k) (i := ⟨j.val, hsub j.property⟩) :
          G j.val →* Monoid.CoprodI (fun k : J₂ ↦ G k))
    refine ⟨emb x, ?_⟩
    induction x using Monoid.CoprodI.induction_on with
    | one => simp
    | of j m => simp [incl, emb]
    | mul _ _ ihx ihy => simp [map_mul, ihx, ihy]
  have hex_fin : ∀ x : Monoid.CoprodI G, ∃ J : Finset ι, x ∈ (incl J).range := fun x ↦ by
    induction x using Monoid.CoprodI.induction_on with
    | one => exact ⟨∅, 1, map_one _⟩
    | of i m =>
      exact ⟨{i}, Monoid.CoprodI.of (i := ⟨i, mem_singleton_self i⟩) m, by simp [incl]⟩
    | mul _ _ ihx ihy =>
      obtain ⟨J₁, hx⟩ := ihx; obtain ⟨J₂, hy⟩ := ihy
      exact ⟨J₁ ∪ J₂, (incl (J₁ ∪ J₂)).range.mul_mem
        (hincl_mono subset_union_left hx) (hincl_mono subset_union_right hy)⟩
  intro F
  have hF_supp : ∃ J : Finset ι, ∀ x ∈ F, x ∈ (incl J).range := by
    induction F using Finset.induction with
    | empty => exact ⟨∅, fun _ h ↦ absurd h (notMem_empty _)⟩
    | insert a s _ ih =>
      obtain ⟨J₁, hJ₁⟩ := hex_fin a; obtain ⟨J₂, hJ₂⟩ := ih
      refine ⟨J₁ ∪ J₂, fun x hx ↦ ?_⟩
      rcases mem_insert.mp hx with rfl | hx_s
      exacts [hincl_mono subset_union_left hJ₁, hincl_mono subset_union_right (hJ₂ x hx_s)]
  obtain ⟨J, hJ⟩ := hF_supp
  let eJ : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  have hJ_tile : HasTilingProperty (Monoid.CoprodI (fun j : J ↦ G j)) :=
    (hasTilingProperty_congr (coprodIEquivOfEquiv eJ)).mp
      (hasTilingProperty_coprodI_fin _ _ fun k ↦ hG (eJ k))
  exact ⟨(incl J).range, hJ, hJ_tile.congr (MonoidHom.ofInjective (hincl_inj J))⟩

/-- Directed union extension by `ℤ`: if `π : E →* Multiplicative ℤ` is surjective and
`π.ker` is the directed union `⨆ i, H i` of a nonempty directed family of subgroups `H i ≤ E`
each having Chou's tiling property, then `E` has Chou's tiling property. -/
public theorem hasTilingProperty_of_directed_union_by_int {E ι : Type*} [Group E] [Nonempty ι]
    (π : E →* Multiplicative ℤ) (hπ : Function.Surjective π)
    (H : ι → Subgroup E) (hdir : Directed (· ≤ ·) H) (hker : π.ker = ⨆ i, H i)
    (hH : ∀ i, HasTilingProperty (H i)) : HasTilingProperty E := by
  classical
  have hker_tile : HasTilingProperty π.ker := by
    apply hasTilingProperty_of_forall_finset_exists_subgroup
    intro F
    have hmem : ∀ x ∈ F, ∃ i : ι, x.val ∈ H i := fun x _ ↦
      (Subgroup.mem_iSup_of_directed hdir).mp (hker ▸ x.property)
    choose idx hidx using fun x : F ↦ hmem x.val x.property
    obtain ⟨i₀, hi₀⟩ := hdir.finset_le (F.attach.image idx)
    let K : Subgroup π.ker := (H i₀).subgroupOf π.ker
    refine ⟨K, fun x hx ↦ hi₀ (idx ⟨x, hx⟩)
      (mem_image_of_mem idx (mem_attach F ⟨x, hx⟩)) (hidx ⟨x, hx⟩),
      (hH i₀).congr (Subgroup.subgroupOfEquivOfLe (hker ▸ le_iSup H i₀)).symm⟩
  exact hasTilingProperty_of_shortExact π hπ hker_tile hasTilingProperty_multiplicative_int

private lemma hnn_word_normal_form {G : Type*} [Group G] {B : Subgroup G}
    (e : (⊤ : Subgroup G) ≃* B) (x : HNNExtension G ⊤ B e) :
    ∃ (a b : ℕ) (g : G),
      x = (HNNExtension.t⁻¹ ^ a : HNNExtension G ⊤ B e) * HNNExtension.of g *
        HNNExtension.t ^ b := by
  let φ : G →* G := B.subtype.comp (e.toMonoidHom.comp Subgroup.topEquiv.symm.toMonoidHom)
  have ht_mul : ∀ g : G, HNNExtension.t * (HNNExtension.of g : HNNExtension G ⊤ B e) =
      HNNExtension.of (φ g) * HNNExtension.t :=
    fun g ↦ HNNExtension.t_mul_of (φ := e) ⟨g, trivial⟩
  have hmul_inv_t : ∀ g : G, (HNNExtension.of g : HNNExtension G ⊤ B e) * HNNExtension.t⁻¹ =
      HNNExtension.t⁻¹ * HNNExtension.of (φ g) :=
    fun g ↦ HNNExtension.of_mul_inv_t (φ := e) ⟨g, trivial⟩
  induction x using HNNExtension.induction_on with
  | of g => exact ⟨0, 0, g, by simp⟩
  | t => exact ⟨0, 1, 1, by simp⟩
  | mul x y ihx ihy =>
    obtain ⟨a₁, b₁, g₁, rfl⟩ := ihx; obtain ⟨a₂, b₂, g₂, rfl⟩ := ihy
    have ht_pow_of : ∀ (k : ℕ) (u : G),
        (HNNExtension.t ^ k : HNNExtension G ⊤ B e) * HNNExtension.of u =
          HNNExtension.of (φ^[k] u) * HNNExtension.t ^ k := fun k u ↦ by
      induction k generalizing u with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_assoc, ih u, ← mul_assoc, ht_mul, mul_assoc,
          Function.iterate_succ_apply']
    have hof_inv_pow : ∀ (k : ℕ) (u : G),
        (HNNExtension.of u : HNNExtension G ⊤ B e) * HNNExtension.t⁻¹ ^ k =
          HNNExtension.t⁻¹ ^ k * HNNExtension.of (φ^[k] u) := fun k u ↦ by
      induction k generalizing u with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← mul_assoc, hmul_inv_t, mul_assoc, ih, ← mul_assoc,
          ← Function.iterate_succ_apply φ k u]
    have ht_cancel : ∀ k : ℕ,
        (HNNExtension.t ^ k : HNNExtension G ⊤ B e) * HNNExtension.t⁻¹ ^ k = 1 :=
      fun k ↦ by rw [inv_pow, mul_inv_cancel]
    by_cases hba : a₂ ≤ b₁
    · refine ⟨a₁, (b₁ - a₂) + b₂, g₁ * (φ^[b₁ - a₂] g₂), ?_⟩
      rw [show (HNNExtension.t ^ b₁ : HNNExtension G ⊤ B e) =
        HNNExtension.t ^ (b₁ - a₂) * HNNExtension.t ^ a₂ from by
          rw [← pow_add, Nat.sub_add_cancel hba]]
      calc (HNNExtension.t⁻¹ ^ a₁ * HNNExtension.of g₁ *
              (HNNExtension.t ^ (b₁ - a₂) * HNNExtension.t ^ a₂)) *
            (HNNExtension.t⁻¹ ^ a₂ * HNNExtension.of g₂ * HNNExtension.t ^ b₂)
          = HNNExtension.t⁻¹ ^ a₁ * (HNNExtension.of g₁ * (HNNExtension.t ^ (b₁ - a₂) *
              (HNNExtension.t ^ a₂ * HNNExtension.t⁻¹ ^ a₂) * HNNExtension.of g₂)) *
              HNNExtension.t ^ b₂ := by simp only [mul_assoc]
        _ = HNNExtension.t⁻¹ ^ a₁ * HNNExtension.of (g₁ * (φ^[b₁ - a₂] g₂)) *
              HNNExtension.t ^ ((b₁ - a₂) + b₂) := by
            rw [ht_cancel a₂, mul_one, ht_pow_of, ← mul_assoc, map_mul, pow_add]
            simp only [mul_assoc]
    · refine ⟨a₁ + (a₂ - b₁), b₂, (φ^[a₂ - b₁] g₁) * g₂, ?_⟩
      rw [show (HNNExtension.t⁻¹ ^ a₂ : HNNExtension G ⊤ B e) =
        HNNExtension.t⁻¹ ^ b₁ * HNNExtension.t⁻¹ ^ (a₂ - b₁) from by
          rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_not_ge hba)]]
      calc (HNNExtension.t⁻¹ ^ a₁ * HNNExtension.of g₁ * HNNExtension.t ^ b₁) *
            (HNNExtension.t⁻¹ ^ b₁ * HNNExtension.t⁻¹ ^ (a₂ - b₁) *
              HNNExtension.of g₂ * HNNExtension.t ^ b₂)
          = HNNExtension.t⁻¹ ^ a₁ * (HNNExtension.of g₁ * ((HNNExtension.t ^ b₁ *
              HNNExtension.t⁻¹ ^ b₁) * HNNExtension.t⁻¹ ^ (a₂ - b₁)) *
              HNNExtension.of g₂) * HNNExtension.t ^ b₂ := by simp only [mul_assoc]
        _ = HNNExtension.t⁻¹ ^ (a₁ + (a₂ - b₁)) *
              HNNExtension.of ((φ^[a₂ - b₁] g₁) * g₂) * HNNExtension.t ^ b₂ := by
            rw [ht_cancel b₁, one_mul, hof_inv_pow, pow_add, map_mul]; simp only [mul_assoc]
  | inv x ih =>
    obtain ⟨a, b, g, rfl⟩ := ih
    exact ⟨b, a, g⁻¹, by simp only [mul_inv_rev, inv_pow, inv_inv, map_inv, mul_assoc]⟩

/-- Ascending HNN extension permanence (general subgroup isomorphism form): if `G` has Chou's
tiling property and `e : (⊤ : Subgroup G) ≃* B` is any isomorphism onto a subgroup `B ≤ G`,
then `HNNExtension G ⊤ B e` has Chou's tiling property. -/
public theorem hasTilingProperty_hnnExtension_top {G : Type*} [Group G] (hG : HasTilingProperty G)
    {B : Subgroup G} (e : (⊤ : Subgroup G) ≃* B) :
    HasTilingProperty (HNNExtension G ⊤ B e) := by
  let φ : G →* G := B.subtype.comp (e.toMonoidHom.comp Subgroup.topEquiv.symm.toMonoidHom)
  have ht_conj : ∀ g : G,
      HNNExtension.t * (HNNExtension.of g : HNNExtension G ⊤ B e) * HNNExtension.t⁻¹ =
        HNNExtension.of (φ g) :=
    fun g ↦ (HNNExtension.equiv_eq_conj (φ := e) ⟨g, trivial⟩).symm
  let π : HNNExtension G ⊤ B e →* Multiplicative ℤ :=
    HNNExtension.lift 1 (Multiplicative.ofAdd 1) (fun _ ↦ by simp)
  have hπ_t : π HNNExtension.t = Multiplicative.ofAdd 1 := HNNExtension.lift_t _ _ _
  have hπ_of : ∀ g : G, π (HNNExtension.of g) = 1 := HNNExtension.lift_of _ _ _
  have hπ_surj : Function.Surjective π := fun z ↦
    ⟨(HNNExtension.t : HNNExtension G ⊤ B e) ^ Multiplicative.toAdd z,
      Multiplicative.toAdd.injective (by simp [map_zpow, hπ_t, toAdd_zpow])⟩
  let H : ℕ → Subgroup (HNNExtension G ⊤ B e) := fun k ↦
    (HNNExtension.of.range).map
      (MulAut.conj (HNNExtension.t⁻¹ ^ k : HNNExtension G ⊤ B e)).toMonoidHom
  have hH_mono : Monotone H := monotone_nat_of_le_succ fun k x hx ↦ by
    obtain ⟨y, ⟨g, rfl⟩, rfl⟩ := hx
    refine ⟨HNNExtension.of (φ g), ⟨φ g, rfl⟩, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    have hconj : (HNNExtension.of g : HNNExtension G ⊤ B e) =
        HNNExtension.t⁻¹ * HNNExtension.of (φ g) * HNNExtension.t :=
      by rw [← ht_conj g]; group
    rw [hconj, pow_succ', mul_inv_rev]; simp only [mul_assoc]; group
  have hH_tile : ∀ k : ℕ, HasTilingProperty (H k) := fun k ↦
    hG.congr ((MonoidHom.ofInjective (HNNExtension.of_injective (φ := e))).trans
      ((MulAut.conj (HNNExtension.t⁻¹ ^ k : HNNExtension G ⊤ B e)).subgroupMap _))
  have hker_eq : π.ker = ⨆ k : ℕ, H k := by
    apply le_antisymm
    · intro x hx
      obtain ⟨a, b, g, rfl⟩ := hnn_word_normal_form e x
      have hπx : π (HNNExtension.t⁻¹ ^ a * HNNExtension.of g * HNNExtension.t ^ b) = 1 := hx
      rw [map_mul, map_mul, map_pow, map_pow, map_inv, hπ_t, hπ_of, mul_one] at hπx
      have hab : a = b := by
        have hadd := congrArg Multiplicative.toAdd hπx
        simp only [toAdd_mul, toAdd_pow, toAdd_inv, toAdd_ofAdd, toAdd_one, nsmul_eq_mul,
          mul_neg, mul_one] at hadd
        omega
      subst hab
      rw [Subgroup.mem_iSup_of_directed hH_mono.directed_le]
      refine ⟨a, HNNExtension.of g, ⟨g, rfl⟩, ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_pow, inv_inv]
    · refine iSup_le fun k x hx ↦ ?_
      obtain ⟨y, ⟨g, rfl⟩, rfl⟩ := hx
      change π ((MulAut.conj (HNNExtension.t⁻¹ ^ k : HNNExtension G ⊤ B e))
        (HNNExtension.of g)) = 1
      rw [MulAut.conj_apply]; simp [hπ_t, hπ_of]
  exact hasTilingProperty_of_directed_union_by_int π hπ_surj H hH_mono.directed_le hker_eq hH_tile

/-- Ascending HNN extension permanence: if `G` has Chou's tiling property and `φ : G →* G` is an
injective endomorphism, then the ascending HNN extension `HNNExtension G ⊤ φ.range ...` has
Chou's tiling property. -/
public theorem hasTilingProperty_ascendingHNN {G : Type*} [Group G] (hG : HasTilingProperty G)
    (φ : G →* G) (hφ : Function.Injective φ) :
    HasTilingProperty
      (HNNExtension G ⊤ φ.range (Subgroup.topEquiv.trans (MonoidHom.ofInjective hφ))) :=
  hasTilingProperty_hnnExtension_top hG _

/-- Positive witness: `FreeGroup (Fin 2)` has Chou's tiling property (in contrast to
`Group.IsMonotileable`, which fails for `FreeGroup (Fin 2)`). -/
public theorem hasTilingProperty_freeGroup_fin_two : HasTilingProperty (FreeGroup (Fin 2)) :=
  hasTilingProperty_freeGroup (Fin 2)

end FreeAndHNN

end Group
