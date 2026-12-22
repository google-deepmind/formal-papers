/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.SymmetricGroup.HookImmanant

import PaperLib.LinearAlgebra.Permanent.Laplace
import PaperLib.RepresentationTheory.Symmetric.LittlewoodRichardson
import PaperLib.RepresentationTheory.Symmetric.OuterInduction

/-!
# Merris–Watkins Hook Immanant Recursion

This module proves the Merris–Watkins (1985) hook immanant recursion expressing the sum of
consecutive hook immanants $\mathrm{Imm}_k(B) + \mathrm{Imm}_{k-1}(B)$ as the complementary
permanent–determinant expansion over $(k - 1)$-element principal submatrices, together with
concrete $3 \times 3$ and $4 \times 4$ integer matrix evaluation and boundary-sharpness witnesses,
all verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Matrix.tridiagThreeWitness`, `Matrix.blockSwapFourWitness`: concrete non-diagonal symmetric
  integer witness matrices on `Fin 3` and `Fin 4`.

## Main results

* `Matrix.hookImmanant_add_pred_eq_sum_permanent_mul_det`: the Merris–Watkins hook immanant
  recursion over any finite index type and commutative ring for `2 ≤ k ≤ Fintype.card ι`.
* `Matrix.tridiagThreeWitness_def`, `Matrix.tridiagThreeWitness_apply`,
  `Matrix.blockSwapFourWitness_def`, `Matrix.blockSwapFourWitness_apply`: unfolding and entrywise
  evaluation API for the integer witness matrices.
* `Matrix.hookImmanant_two_tridiagThreeWitness`, `Matrix.merris_watkins_tridiagThreeWitness`,
  `Matrix.hookImmanant_two_three_blockSwapFourWitness`,
  `Matrix.hookImmanantPoly_two_blockSwapFourWitness`, `Matrix.hookImmanant_boundary_sharp`:
  non-vacuity, recursion, degree/leading-coefficient, and boundary-sharpness witnesses.

## References

* Russell Merris and William Watkins, "Inequalities and identities for generalized matrix
  functions," *Linear Algebra and its Applications* 64 (1985), 223–242.
  DOI: `10.1016/0024-3795(85)90279-4`.
* Dudley E. Littlewood, *The Theory of Group Characters and Matrix Representations of Groups*,
  AMS Chelsea Publishing, Providence, RI, 2006. DOI: `10.1090/chel/357`.
* Tingzeng Wu, Wenwei Zhang, Hong-Jian Lai, *On the edge reconstruction of the second immanantal
  polynomials of undirected graph and digraph*, arXiv:2507.14607 (2025) (source licensed under
  CC BY 4.0).

## Tags

immanant, hook immanant, Merris–Watkins identity, permanent, determinant, symmetric group,
Specht character, Littlewood–Richardson rule
-/

public section

open Equiv Finset YoungDiagram
open scoped BigOperators Polynomial

namespace Matrix

private lemma isVerticalStrip_indiscrete_iff {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ν : (a + b).Partition) :
    (ofPartition ν).IsVerticalStrip (ofPartition (Nat.Partition.indiscrete a)) ↔
      ν = PaperLib.Nat.Partition.hookPartition (a + b) b ∨
        ν = PaperLib.Nat.Partition.hookPartition (a + b) (b - 1) := by
  have hind : ofPartition (Nat.Partition.indiscrete a) =
      ofPartition (PaperLib.Nat.Partition.hookPartition a 0) := by
    rw [PaperLib.Nat.Partition.hookPartition_zero ha]
  constructor
  · intro hstrip
    rw [YoungDiagram.isVerticalStrip_iff] at hstrip
    have h1 := hstrip 1
    rw [hind, Nat.Partition.rowLen_ofPartition_hookPartition_eq ha 1] at h1
    simp only [Nat.one_ne_zero, ↓reduceIte, Nat.not_le.mpr Nat.one_pos] at h1
    have hhook : ν.IsHook := (Nat.Partition.isHook_iff_rowLen_one_le_one (by omega) ν).mpr h1.2
    obtain ⟨s, hs, rfl⟩ := (Nat.Partition.isHook_iff ν).mp hhook
    have h0 := hstrip 0
    rw [hind, Nat.Partition.rowLen_ofPartition_hookPartition_eq ha 0,
      Nat.Partition.rowLen_ofPartition_hookPartition_eq hs 0] at h0
    simp only [↓reduceIte, Nat.sub_zero] at h0
    rcases (by omega : s = b ∨ s = b - 1) with rfl | rfl <;> simp
  · rintro (rfl | rfl) <;> rw [YoungDiagram.isVerticalStrip_iff] <;> intro i <;>
      rw [hind, Nat.Partition.rowLen_ofPartition_hookPartition_eq ha,
        Nat.Partition.rowLen_ofPartition_hookPartition_eq (by omega)] <;>
      split_ifs <;> omega

private lemma mem_finBlockSubgroup_iff_forall_mem {a b : ℕ} {π : Equiv.Perm (Fin (a + b))} :
    π ∈ Equiv.Perm.finBlockSubgroup a b ↔
      ∀ i : Fin a, (π (Fin.castAdd b i)).val < a := by
  constructor
  · intro h i
    obtain ⟨⟨p₁, p₂⟩, rfl⟩ := Equiv.Perm.mem_finBlockSubgroup_iff.mp h
    simp
  · intro h
    have hA : (Finset.univ.image (Fin.castAdd b : Fin a → Fin (a + b))).image π =
        Finset.univ.image (Fin.castAdd b : Fin a → Fin (a + b)) := by
      refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_)
        (by rw [Finset.card_image_of_injective _ π.injective])
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨⟨(π (Fin.castAdd b i)).val, h i⟩, Finset.mem_univ _, rfl⟩
    have hB : ∀ j : Fin b, a ≤ (π (Fin.natAdd a j)).val := fun j ↦ by
      by_contra hlt
      have hmem : π (Fin.natAdd a j) ∈
          (Finset.univ.image (Fin.castAdd b : Fin a → Fin (a + b))).image π := by
        rw [hA]; exact Finset.mem_image.mpr
          ⟨⟨(π (Fin.natAdd a j)).val, Nat.lt_of_not_ge hlt⟩, Finset.mem_univ _, rfl⟩
      obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp hmem
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      have hval := congrArg Fin.val (π.injective hxeq); simp at hval; omega
    let p₁ : Equiv.Perm (Fin a) := Equiv.ofBijective (fun i ↦ ⟨(π (Fin.castAdd b i)).val, h i⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun i₁ i₂ heq ↦ Fin.castAdd_injective a b (π.injective (Fin.ext (by
          simpa using congrArg Fin.val heq))), rfl⟩)
    let p₂ : Equiv.Perm (Fin b) := Equiv.ofBijective
      (fun j ↦ ⟨(π (Fin.natAdd a j)).val - a, by
        have := (π (Fin.natAdd a j)).isLt; have := hB j; omega⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun j₁ j₂ heq ↦ Fin.natAdd_injective b a (π.injective (Fin.ext (by
          have h1 := hB j₁; have h2 := hB j₂
          have h3 := congrArg Fin.val heq; simp only at h3; omega))), rfl⟩)
    refine Equiv.Perm.mem_finBlockSubgroup_iff.mpr ⟨(p₁, p₂), ?_⟩
    ext x
    induction x using Fin.addCases with
    | left i => simp [p₁]
    | right j => have := hB j; simp [p₂]; omega

private lemma perm_mem_iff_of_forall_mem {ι : Type*} {α : Finset ι} {π : Equiv.Perm ι}
    (h : ∀ x ∈ α, π x ∈ α) (x : ι) : π x ∈ α ↔ x ∈ α := by
  classical
  have himg : α.image π = α :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr h)
      (by rw [Finset.card_image_of_injective _ π.injective])
  refine ⟨fun hx ↦ ?_, fun hx ↦ h x hx⟩
  rw [← himg] at hx
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
  exact (π.injective hyx) ▸ hy

private lemma card_compl_of_powersetCard {a b : ℕ} {α : Finset (Fin (a + b))}
    (hα : α.card = a) : Fintype.card {y : Fin (a + b) // y ∉ α} = b := by
  have hc0 := Fintype.card_congr (Equiv.subtypeEquivRight (α := Fin (a + b))
    (p := fun y ↦ y ∉ α) (q := fun y ↦ y ∈ αᶜ) (fun _ ↦ by simp))
  rw [hc0, Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hα]; omega

private def subsetBlockPerm {a b : ℕ} (α : Finset (Fin (a + b)))
    (e₁ : Fin a ≃ α) (e₂ : Fin b ≃ {y : Fin (a + b) // y ∉ α}) :
    Equiv.Perm (Fin (a + b)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ α)))

private lemma subsetBlockPerm_image {a b : ℕ} {α : Finset (Fin (a + b))}
    (e₁ : Fin a ≃ α) (e₂ : Fin b ≃ {y : Fin (a + b) // y ∉ α}) :
    (Finset.univ.image (Fin.castAdd b : Fin a → Fin (a + b))).image
      (subsetBlockPerm α e₁ e₂) = α := by
  ext z; simp only [Finset.mem_image]
  constructor
  · rintro ⟨w, ⟨i, _, rfl⟩, rfl⟩
    rw [← finSumFinEquiv_apply_left]; simp [subsetBlockPerm, (e₁ i).property]
  · intro hz
    obtain ⟨i, hi⟩ := e₁.surjective ⟨z, hz⟩
    refine ⟨Fin.castAdd b i, ⟨i, Finset.mem_univ i, rfl⟩, ?_⟩
    rw [← finSumFinEquiv_apply_left]; simp [subsetBlockPerm, hi]

private lemma hookChar_add_pred_eq_sum_sign {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (π : Equiv.Perm (Fin (a + b))) :
    Nat.Partition.hookChar (a + b) (a + 1) π + Nat.Partition.hookChar (a + b) a π =
      ∑ α ∈ (Finset.univ : Finset (Fin (a + b))).powersetCard a,
        if h : ∀ x ∈ α, π x ∈ α then
          (Equiv.Perm.sign (π.subtypePerm (p := fun x ↦ x ∉ α) fun x ↦
            not_congr (perm_mem_iff_of_forall_mem h x)) : ℤ)
        else 0 := by
  classical
  -- Step 1: apply the dual Pieri rule to express the LHS as an outer induced character.
  have hdual := TauCeti.outerIndProd_spechtChar_ones_eq_sum (Nat.Partition.indiscrete a) π
  have hrhs : (∑ nu : {nu : (a + b).Partition //
      (ofPartition nu).IsVerticalStrip (ofPartition (Nat.Partition.indiscrete a))},
      TauCeti.spechtChar nu.val π) =
      Nat.Partition.hookChar (a + b) (a + 1) π + Nat.Partition.hookChar (a + b) a π := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun nu : (a + b).Partition ↦
        (ofPartition nu).IsVerticalStrip (ofPartition (Nat.Partition.indiscrete a)))
      (fun _ ↦ by simp) (fun nu ↦ TauCeti.spechtChar nu π)]
    have hfilt : (Finset.univ.filter fun nu : (a + b).Partition ↦
        (ofPartition nu).IsVerticalStrip (ofPartition (Nat.Partition.indiscrete a))) =
        {PaperLib.Nat.Partition.hookPartition (a + b) (b - 1),
         PaperLib.Nat.Partition.hookPartition (a + b) b} := by
      ext nu; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, isVerticalStrip_indiscrete_iff ha hb]
      tauto
    have hne : PaperLib.Nat.Partition.hookPartition (a + b) (b - 1) ≠
        PaperLib.Nat.Partition.hookPartition (a + b) b := fun h ↦ by
      have := Nat.Partition.hookPartition_injective (by omega : b - 1 < a + b)
        (by omega : b < a + b) h; omega
    rw [hfilt, Finset.sum_pair hne, Nat.Partition.hookChar_of_pos (by omega) (by omega),
      Nat.Partition.hookChar_of_pos ha (by omega)]
    congr 2 <;> congr 1 <;> omega
  rw [← hrhs, ← hdual, TauCeti.ClassFunction.outerIndProd_apply, Subgroup.indClassFun_apply]
  -- Step 2: identify left cosets of `S` with `a`-element subsets of `Fin (a + b)`.
  set S := Equiv.Perm.finBlockSubgroup a b
  let A₀ : Finset (Fin (a + b)) := Finset.univ.image (Fin.castAdd b)
  have hA₀_card : A₀.card = a := by
    rw [Finset.card_image_of_injective _ (Fin.castAdd_injective a b), Finset.card_fin]
  have hS_iff : ∀ σ : Equiv.Perm (Fin (a + b)), σ ∈ S ↔ A₀.image σ = A₀ := fun σ ↦ by
    rw [mem_finBlockSubgroup_iff_forall_mem]
    constructor
    · intro h
      refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun x hx ↦ ?_)
        (by rw [Finset.card_image_of_injective _ σ.injective])
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨⟨(σ (Fin.castAdd b i)).val, h i⟩, Finset.mem_univ _, rfl⟩
    · intro h i
      have hmem : σ (Fin.castAdd b i) ∈ A₀ := by
        rw [← h]; exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      have hv := congrArg Fin.val hj; simp only [Fin.val_castAdd] at hv; rw [← hv]; exact j.isLt
  let mkBlock : ∀ α : Finset (Fin (a + b)), α.card = a →
      (Fin a ≃ α) × (Fin b ≃ {y : Fin (a + b) // y ∉ α}) := fun α hαcard ↦
    ((Fintype.equivFinOfCardEq (by simp [hαcard])).symm,
      (Fintype.equivFinOfCardEq (card_compl_of_powersetCard hαcard)).symm)
  let qEquiv : Equiv.Perm (Fin (a + b)) ⧸ S ≃
      ↥((Finset.univ : Finset (Fin (a + b))).powersetCard a) :=
    Equiv.ofBijective
      (Quotient.lift (fun x : Equiv.Perm (Fin (a + b)) ↦ ⟨A₀.image x,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          by rw [Finset.card_image_of_injective _ x.injective, hA₀_card]⟩⟩)
        fun x y hxy ↦ Subtype.ext <| by
          have hs : x⁻¹ * y ∈ S := QuotientGroup.leftRel_apply.mp hxy
          have himg : A₀.image (x⁻¹ * y) = A₀ := (hS_iff _).mp hs
          calc A₀.image x = (A₀.image (x⁻¹ * y)).image x := by rw [himg]
            _ = A₀.image (x * (x⁻¹ * y)) := by rw [Finset.image_image]; rfl
            _ = A₀.image y := by simp)
      ⟨fun q₁ q₂ hq ↦ by
        induction q₁ using Quotient.ind with
        | _ x =>
          induction q₂ using Quotient.ind with
          | _ y =>
            have himg : A₀.image x = A₀.image y := congrArg Subtype.val hq
            apply Quotient.sound
            change QuotientGroup.leftRel S x y
            rw [QuotientGroup.leftRel_apply, hS_iff]
            have hinv : A₀.image (x⁻¹ * y) = (A₀.image y).image (x⁻¹ : Equiv.Perm (Fin (a + b))) :=
              by ext z; simp
            rw [hinv, ← himg]
            ext z; simp,
       fun ⟨α, hα⟩ ↦
        let es := mkBlock α (Finset.mem_powersetCard.mp hα).2
        ⟨QuotientGroup.mk (subsetBlockPerm α es.1 es.2),
          Subtype.ext (subsetBlockPerm_image es.1 es.2)⟩⟩
  -- Step 3: transport the induced-character coset sum across `qEquiv` and evaluate each summand.
  let φ := TauCeti.ClassFunction.comap (Equiv.Perm.finSumPermRangeEquiv a b).symm.toMonoidHom
    (TauCeti.ClassFunction.externalProd
      (FDRep.intClassFunction (TauCeti.spechtModule (R := ℚ) (Nat.Partition.indiscrete a)))
      (FDRep.intClassFunction (TauCeti.spechtModule (R := ℚ) (TauCeti.Nat.Partition.ones b))))
  have hqsum :
      (@Finset.univ _ (Fintype.ofFinite (Equiv.Perm (Fin (a + b)) ⧸ S))).sum
        (fun t ↦ if h : (Quotient.out t)⁻¹ * π * Quotient.out t ∈ S then
          φ.val ⟨(Quotient.out t)⁻¹ * π * Quotient.out t, h⟩ else 0) =
      ∑ α : ↥((Finset.univ : Finset (Fin (a + b))).powersetCard a),
        Function.indTerm φ.val π (Quotient.out (qEquiv.symm α)) := by
    have hcongr : (fun t : Equiv.Perm (Fin (a + b)) ⧸ S ↦
        if h : (Quotient.out t)⁻¹ * π * Quotient.out t ∈ S then
          φ.val ⟨(Quotient.out t)⁻¹ * π * Quotient.out t, h⟩ else 0) =
        (fun t ↦ Function.indTerm φ.val π (Quotient.out t)) := by
      funext t; exact (Function.indTerm_apply φ.val π (Quotient.out t)).symm
    rw [hcongr]
    exact @Fintype.sum_equiv _ _ _ (Fintype.ofFinite _) inferInstance inferInstance qEquiv
      (fun t ↦ Function.indTerm φ.val π (Quotient.out t))
      (fun α ↦ Function.indTerm φ.val π (Quotient.out (qEquiv.symm α)))
      (fun t ↦ by simp)
  rw [hqsum, Finset.univ_eq_attach, ← Finset.sum_attach
    ((Finset.univ : Finset (Fin (a + b))).powersetCard a) (fun α ↦
      if h : ∀ x ∈ α, π x ∈ α then
        (Equiv.Perm.sign (π.subtypePerm (p := fun x ↦ x ∉ α) fun x ↦
          not_congr (perm_mem_iff_of_forall_mem h x)) : ℤ)
      else 0)]
  refine Finset.sum_congr rfl fun ⟨α, hα⟩ _ ↦ ?_
  let es := mkBlock α (Finset.mem_powersetCard.mp hα).2
  let e₁ := es.1
  let e₂ := es.2
  let x := subsetBlockPerm α e₁ e₂
  have hxq : qEquiv (QuotientGroup.mk x) = ⟨α, hα⟩ := Subtype.ext (subsetBlockPerm_image e₁ e₂)
  have hqt : qEquiv.symm ⟨α, hα⟩ = QuotientGroup.mk x := by rw [← hxq, Equiv.symm_apply_apply]
  have hind := Function.indTerm_eq_of_mk_eq_of_conj φ.val
    (fun y s ↦ TauCeti.ClassFunction.mem_iff.mp φ.property y s) π
    (Quotient.out (qEquiv.symm ⟨α, hα⟩)) x (by rw [QuotientGroup.out_eq', hqt])
  rw [hind, Function.indTerm_apply]
  have hmem_iff : x⁻¹ * π * x ∈ S ↔ ∀ y ∈ α, π y ∈ α := by
    rw [mem_finBlockSubgroup_iff_forall_mem]
    constructor
    · intro h y hy
      obtain ⟨i, hi⟩ := e₁.surjective ⟨y, hy⟩
      have hxi : x (Fin.castAdd b i) = y := by
        rw [← finSumFinEquiv_apply_left]; simp [x, subsetBlockPerm, hi]
      have hlt := h i
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hxi] at hlt
      let j : Fin a := ⟨(x⁻¹ (π y)).val, hlt⟩
      have hmemA : x (Fin.castAdd b j) ∈ α := by
        rw [← finSumFinEquiv_apply_left]; simp [x, subsetBlockPerm]
      have heqx : x (Fin.castAdd b j) = π y := by
        have : Fin.castAdd b j = x⁻¹ (π y) := Fin.ext rfl
        rw [this, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      rwa [← heqx]
    · intro h i
      have hy : x (Fin.castAdd b i) ∈ α := by
        rw [← finSumFinEquiv_apply_left]; simp [x, subsetBlockPerm, (e₁ i).property]
      obtain ⟨j, hj⟩ := e₁.surjective ⟨π (x (Fin.castAdd b i)), h _ hy⟩
      have hxj : x (Fin.castAdd b j) = π (x (Fin.castAdd b i)) := by
        rw [← finSumFinEquiv_apply_left]; simp [x, subsetBlockPerm, hj]
      have hinv : (x⁻¹ * π * x) (Fin.castAdd b i) = Fin.castAdd b j := by
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← hxj, Equiv.Perm.inv_def,
          Equiv.symm_apply_apply]
      rw [hinv]; exact j.isLt
  by_cases hαπ : ∀ y ∈ α, π y ∈ α
  · rw [dite_eq_left hαπ, dite_eq_left (hmem_iff.mpr hαπ)]
    set hmem : x⁻¹ * π * x ∈ S := hmem_iff.mpr hαπ
    set p := (Equiv.Perm.finSumPermRangeEquiv a b).symm ⟨x⁻¹ * π * x, hmem⟩
    have hφ : φ.val ⟨x⁻¹ * π * x, hmem⟩ = (Equiv.Perm.sign p.2 : ℤ) := by
      simp [φ, p, FDRep.intClassFunction_apply, ← TauCeti.spechtChar_def,
        TauCeti.spechtChar_indiscrete, TauCeti.spechtChar_ones]
    rw [hφ]
    have hp2 : e₂.permCongr p.2 =
        π.subtypePerm (p := fun y ↦ y ∉ α) (fun y ↦ not_congr (perm_mem_iff_of_forall_mem hαπ y)) :=
      by
      ext ⟨y, hy⟩
      have hfin : Equiv.Perm.finSumPerm p.1 p.2 = x⁻¹ * π * x :=
        Equiv.Perm.coe_finSumPermRangeEquiv_symm_apply a b ⟨x⁻¹ * π * x, hmem⟩
      have h1 := Equiv.Perm.congr_fun hfin (Fin.natAdd a (e₂.symm ⟨y, hy⟩))
      rw [Equiv.Perm.finSumPerm_apply_natAdd] at h1
      have h2 := congrArg x h1
      have hxy : x (Fin.natAdd a (e₂.symm ⟨y, hy⟩)) = y := by
        rw [← finSumFinEquiv_apply_right]; simp [x, subsetBlockPerm]
      have hxp : x (Fin.natAdd a (p.2 (e₂.symm ⟨y, hy⟩))) = (e₂ (p.2 (e₂.symm ⟨y, hy⟩))).val := by
        rw [← finSumFinEquiv_apply_right]; simp [x, subsetBlockPerm]
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
        Equiv.apply_symm_apply, hxy, hxp] at h2
      simpa using congrArg Fin.val h2
    rw [← hp2, Equiv.Perm.sign_permCongr]
  · rw [dite_eq_right hαπ, dite_eq_right (mt hmem_iff.mp hαπ)]

private lemma hookImmanant_add_pred_fin {a b : ℕ} {R : Type*} [CommRing R]
    (ha : 1 ≤ a) (hb : 1 ≤ b) (B' : Matrix (Fin (a + b)) (Fin (a + b)) R) :
    B'.hookImmanant (a + 1) + B'.hookImmanant a =
      ∑ β ∈ (Finset.univ : Finset (Fin (a + b))).powersetCard a,
        (B'.submatrix ((↑) : β → Fin (a + b)) (↑)).permanent *
          (B'.submatrix ((↑) : {y : Fin (a + b) // y ∉ β} → Fin (a + b)) (↑)).det := by
  classical
  -- Step 1: expand both hook immanants via `hookChar_add_pred_eq_sum_sign` and swap finite sums.
  rw [hookImmanant_fin_eq_sum_hookChar, hookImmanant_fin_eq_sum_hookChar, ← Finset.sum_add_distrib]
  have hstep1 : ∀ π : Equiv.Perm (Fin (a + b)),
      (Nat.Partition.hookChar (a + b) (a + 1) π : R) * ∏ i : Fin (a + b), B' (π i) i +
        (Nat.Partition.hookChar (a + b) a π : R) * ∏ i : Fin (a + b), B' (π i) i =
      ∑ β ∈ (Finset.univ : Finset (Fin (a + b))).powersetCard a,
        (if h : ∀ x ∈ β, π x ∈ β then
          (Equiv.Perm.sign (π.subtypePerm (p := fun x ↦ x ∉ β) fun x ↦
            not_congr (perm_mem_iff_of_forall_mem h x)) : R) *
            ∏ i : Fin (a + b), B' (π i) i
        else 0) := fun π ↦ by
    rw [← add_mul]
    have hcast := congrArg (Int.cast : ℤ → R) (hookChar_add_pred_eq_sum_sign ha hb π)
    push_cast at hcast
    rw [hcast, Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    by_cases h : ∀ x ∈ β, π x ∈ β
    · rw [dite_eq_left h, dite_eq_left h]
    · rw [dite_eq_right h, dite_eq_right h, Int.cast_zero, zero_mul]
  simp_rw [hstep1]
  rw [Finset.sum_comm]
  -- Step 2: for each `a`-subset `β`, factor stabilizer permutations into `Perm β × Perm βᶜ`.
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  let s : ↥β ⊕ {y : Fin (a + b) // y ∉ β} ≃ Fin (a + b) := Equiv.sumCompl (· ∈ β)
  let permEquiv : Equiv.Perm ↥β × Equiv.Perm {y : Fin (a + b) // y ∉ β} ≃
      {π : Equiv.Perm (Fin (a + b)) // ∀ x ∈ β, π x ∈ β} :=
    { toFun := fun ⟨σ, τ⟩ ↦ ⟨s.permCongr (Equiv.Perm.sumCongr σ τ), fun x hx ↦ by
        have hs : s.symm x = Sum.inl ⟨x, hx⟩ := s.symm_apply_eq.mpr rfl
        simp [Equiv.permCongr_apply, hs, s]⟩
      invFun := fun π ↦
        (π.val.subtypePerm (fun x ↦ perm_mem_iff_of_forall_mem π.property x),
         π.val.subtypePerm (p := fun x ↦ x ∉ β)
           (fun x ↦ not_congr (perm_mem_iff_of_forall_mem π.property x)))
      left_inv := fun ⟨σ, τ⟩ ↦ Prod.ext
        (Equiv.ext fun x ↦ Subtype.ext <| by
          have hs : s.symm x.val = Sum.inl x := s.symm_apply_eq.mpr rfl
          simp [Equiv.permCongr_apply, hs, s])
        (Equiv.ext fun y ↦ Subtype.ext <| by
          have hs : s.symm y.val = Sum.inr y := s.symm_apply_eq.mpr rfl
          simp [Equiv.permCongr_apply, hs, s])
      right_inv := fun π ↦ Subtype.ext <| Equiv.ext fun x ↦ by
        by_cases hx : x ∈ β
        · have hs : s.symm x = Sum.inl ⟨x, hx⟩ := s.symm_apply_eq.mpr rfl
          simp [Equiv.permCongr_apply, hs, s]
        · have hs : s.symm x = Sum.inr ⟨x, hx⟩ := s.symm_apply_eq.mpr rfl
          simp [Equiv.permCongr_apply, hs, s] }
  have hsub : (∑ π : Equiv.Perm (Fin (a + b)),
        if h : ∀ x ∈ β, π x ∈ β then
          (Equiv.Perm.sign (π.subtypePerm (p := fun x ↦ x ∉ β) fun x ↦
            not_congr (perm_mem_iff_of_forall_mem h x)) : R) *
            ∏ i : Fin (a + b), B' (π i) i
        else 0) =
      ∑ π : {π : Equiv.Perm (Fin (a + b)) // ∀ x ∈ β, π x ∈ β},
        (Equiv.Perm.sign (π.val.subtypePerm (p := fun x ↦ x ∉ β) fun x ↦
          not_congr (perm_mem_iff_of_forall_mem π.property x)) : R) *
          ∏ i : Fin (a + b), B' (π.val i) i := by
    have hfilt : (∑ π : Equiv.Perm (Fin (a + b)),
        if h : ∀ x ∈ β, π x ∈ β then
          (Equiv.Perm.sign (π.subtypePerm (p := fun x ↦ x ∉ β) fun x ↦
            not_congr (perm_mem_iff_of_forall_mem h x)) : R) *
            ∏ i : Fin (a + b), B' (π i) i
        else 0) =
      ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (a + b)) ↦ ∀ x ∈ β, π x ∈ β),
        if h : ∀ x ∈ β, π x ∈ β then
          (Equiv.Perm.sign (π.subtypePerm (p := fun x ↦ x ∉ β) fun x ↦
            not_congr (perm_mem_iff_of_forall_mem h x)) : R) *
            ∏ i : Fin (a + b), B' (π i) i
        else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      by_cases h : ∀ x ∈ β, π x ∈ β
      · rw [ite_eq_left h]
      · rw [ite_eq_right h, dite_eq_right h]
    rw [hfilt, Finset.sum_subtype (Finset.univ.filter fun π : Equiv.Perm (Fin (a + b)) ↦
        ∀ x ∈ β, π x ∈ β) (p := fun π : Equiv.Perm (Fin (a + b)) ↦ ∀ x ∈ β, π x ∈ β)
      (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun π _ ↦ by rw [dite_eq_left π.property]
  rw [hsub, ← Equiv.sum_comp permEquiv]
  -- Step 3: split the entrywise product across `β` and `βᶜ` to recognize `perm * det`.
  have hterm : ∀ p : Equiv.Perm ↥β × Equiv.Perm {y : Fin (a + b) // y ∉ β},
      (Equiv.Perm.sign ((permEquiv p).val.subtypePerm (p := fun x ↦ x ∉ β) fun x ↦
        not_congr (perm_mem_iff_of_forall_mem (permEquiv p).property x)) : R) *
        ∏ i : Fin (a + b), B' ((permEquiv p).val i) i =
      (∏ x : ↥β, B' (p.1 x).val x.val) *
        ((Equiv.Perm.sign p.2 : R) * ∏ y : {y : Fin (a + b) // y ∉ β}, B' (p.2 y).val y.val) :=
    fun ⟨σ, τ⟩ ↦ by
      have hτ : (permEquiv (σ, τ)).val.subtypePerm (p := fun x ↦ x ∉ β)
          (fun x ↦ not_congr (perm_mem_iff_of_forall_mem (permEquiv (σ, τ)).property x)) = τ :=
        (Prod.ext_iff.mp (permEquiv.left_inv (σ, τ))).2
      rw [hτ]
      have hprod : ∏ i : Fin (a + b), B' ((permEquiv (σ, τ)).val i) i =
          (∏ x : ↥β, B' (σ x).val x.val) * ∏ y : {y : Fin (a +
              b) // y ∉ β}, B' (τ y).val y.val := by
        refine (Equiv.prod_comp s (fun i ↦ B' ((permEquiv (σ, τ)).val i) i)).symm.trans ?_
        rw [Fintype.prod_sum_type]
        congr 1
        · exact Finset.prod_congr rfl fun x _ ↦ by
            have hs : s.symm x.val = Sum.inl x := s.symm_apply_eq.mpr rfl
            simp [permEquiv, Equiv.permCongr_apply, hs, s]
        · exact Finset.prod_congr rfl fun y _ ↦ by
            have hs : s.symm y.val = Sum.inr y := s.symm_apply_eq.mpr rfl
            simp [permEquiv, Equiv.permCongr_apply, hs, s]
      rw [hprod]; ring
  simp_rw [hterm, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul,
    Matrix.permanent, Matrix.det_apply']
  simp [Matrix.submatrix_apply]

private lemma permanent_submatrix_same_equiv {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [CommSemiring R] (A : Matrix ι ι R) (e : κ ≃ ι) :
    (A.submatrix e e).permanent = A.permanent := by
  rw [Matrix.permanent, Matrix.permanent, ← Equiv.sum_comp e.permCongr]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  refine (Finset.prod_congr rfl fun k _ ↦ ?_).trans
    (Equiv.prod_comp e (fun i ↦ A (e.permCongr σ i) i))
  simp [Matrix.submatrix_apply]

/-- **Merris–Watkins (1985) hook immanant recursion**: for any finite index type $\iota$,
commutative ring $R$, matrix $B \in M_\iota(R)$, and $2 \le k \le |\iota|$,
$$\mathrm{Imm}_k(B) + \mathrm{Imm}_{k-1}(B) = \sum_{\substack{\alpha \subseteq \iota \\
|\alpha| = k - 1}} \mathrm{perm}(B[\alpha]) \, \det(B(\alpha)),$$
where $B[\alpha]$ and $B(\alpha)$ denote the principal submatrices of $B$ on $\alpha$ and its
complement $\iota \setminus \alpha$. -/
theorem hookImmanant_add_pred_eq_sum_permanent_mul_det {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (B : Matrix ι ι R) {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card ι) :
    B.hookImmanant k + B.hookImmanant (k - 1) =
      ∑ α ∈ (Finset.univ : Finset ι).powersetCard (k - 1),
        (B.submatrix ((↑) : α → ι) (↑)).permanent *
          (B.submatrix ((↑) : {x : ι // x ∉ α} → ι) (↑)).det := by
  classical
  -- Step 1: reindex `B` onto `Fin (a + b)` with `a = k - 1` and apply `hookImmanant_add_pred_fin`.
  set a := k - 1
  set b := Fintype.card ι - (k - 1)
  have ha : 1 ≤ a := by omega
  have hb : 1 ≤ b := by omega
  have hab : Fintype.card ι = a + b := by omega
  let e : ι ≃ Fin (a + b) := (Fintype.equivFin ι).trans (finCongr hab)
  let B' := B.reindex e e
  have hk_eq : k = a + 1 := by omega
  rw [← hookImmanant_reindex e k B, ← hookImmanant_reindex e (k - 1) B, hk_eq]
  change B'.hookImmanant (a + 1) + B'.hookImmanant a = _
  rw [hookImmanant_add_pred_fin ha hb B']
  -- Step 2: match each `a`-subset `α ⊆ ι` with `α.map e` and identify principal minors.
  symm
  refine Finset.sum_bij (fun α _ ↦ α.map e.toEmbedding)
    (fun α hα ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_map]; exact (Finset.mem_powersetCard.mp hα).2⟩)
    (fun _ _ _ _ h ↦ Finset.map_injective e.toEmbedding h)
    (fun β hβ ↦ ⟨β.map e.symm.toEmbedding,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_map]; exact (Finset.mem_powersetCard.mp hβ).2⟩,
      by ext y; simp⟩)
    (fun α _ ↦ ?_)
  let e₁ : ↥α ≃ ↥(α.map e.toEmbedding) :=
    { toFun := fun x ↦ ⟨e x.val, Finset.mem_map.mpr ⟨x.val, x.property, rfl⟩⟩
      invFun := fun y ↦ ⟨e.symm y.val, by
        obtain ⟨x, hx, hxy⟩ := Finset.mem_map.mp y.property; simpa [← hxy] using hx⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val) }
  let e₂ : {x : ι // x ∉ α} ≃ {y : Fin (a + b) // y ∉ α.map e.toEmbedding} :=
    { toFun := fun x ↦ ⟨e x.val, fun h ↦ by
        obtain ⟨z, hz, hzx⟩ := Finset.mem_map.mp h; exact x.property (e.injective hzx ▸ hz)⟩
      invFun := fun y ↦ ⟨e.symm y.val, fun h ↦
        y.property (Finset.mem_map.mpr ⟨e.symm y.val, h, e.apply_symm_apply y.val⟩)⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val) }
  congr 1
  · have hsub : B.submatrix ((↑) : α → ι) (↑) =
        (B'.submatrix ((↑) : ↥(α.map e.toEmbedding) → Fin (a + b)) (↑)).submatrix e₁ e₁ := by
      ext x y; simp [B', Matrix.reindex_apply, e₁]
    rw [hsub, permanent_submatrix_same_equiv]
  · have hsub : B.submatrix ((↑) : {x : ι // x ∉ α} → ι) (↑) =
        (B'.submatrix ((↑) : {y : Fin (a + b) // y ∉ α.map e.toEmbedding} → Fin (a + b))
          (↑)).reindex e₂.symm e₂.symm := by
      ext x y; simp [B', Matrix.reindex_apply, e₂]
    rw [hsub, Matrix.det_reindex_self]

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- Non-diagonal symmetric $3 \times 3$ integer witness matrix. -/
@[expose]
def tridiagThreeWitness : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦ if i = j then 2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0

/-- Definitional unfolding of `Matrix.tridiagThreeWitness`. -/
theorem tridiagThreeWitness_def :
    tridiagThreeWitness =
      Matrix.of fun i j : Fin 3 ↦
        if i = j then 2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `Matrix.tridiagThreeWitness`. -/
@[simp]
theorem tridiagThreeWitness_apply (i j : Fin 3) :
    tridiagThreeWitness i j =
      if i = j then 2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0 :=
  rfl

/-- Non-diagonal symmetric $4 \times 4$ integer witness matrix. -/
@[expose]
def blockSwapFourWitness : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j ↦ if i = j then 1 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0

/-- Definitional unfolding of `Matrix.blockSwapFourWitness`. -/
theorem blockSwapFourWitness_def :
    blockSwapFourWitness =
      Matrix.of fun i j : Fin 4 ↦
        if i = j then 1 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `Matrix.blockSwapFourWitness`. -/
@[simp]
theorem blockSwapFourWitness_apply (i j : Fin 4) :
    blockSwapFourWitness i j =
      if i = j then 1 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0 :=
  rfl

/-- Concrete non-vacuity evaluation on `Fin 3`:
$\mathrm{Imm}_2(\mathrm{tridiagThreeWitness}) = 16$. -/
theorem hookImmanant_two_tridiagThreeWitness : tridiagThreeWitness.hookImmanant 2 = 16 := by
  let eu : Fin 2 ≃ {x : Fin 3 // x ≠ 0} :=
    { toFun := fun j ↦ ⟨j.succ, Fin.succ_ne_zero j⟩
      invFun := fun x ↦ x.val.pred x.property
      left_inv := fun j ↦ Fin.pred_succ j
      right_inv := fun x ↦ Subtype.ext (Fin.succ_pred x.val x.property) }
  let euv : Fin 1 ≃ {x : Fin 3 // x ≠ 0 ∧ x ≠ 1} :=
    { toFun := fun _ ↦ ⟨2, by decide⟩
      invFun := fun _ ↦ 0
      left_inv := fun j ↦ by fin_cases j; rfl
      right_inv := fun ⟨x, h1, h2⟩ ↦ Subtype.ext <| by
        fin_cases x
        · exact absurd rfl h1
        · exact absurd rfl h2
        · rfl }
  have h := hookImmanant_eq_sum_fixed_plus_swap tridiagThreeWitness (by decide : (0 : Fin 3) ≠ 1)
    (fun j h0 h1 ↦ by fin_cases j <;> simp_all [tridiagThreeWitness])
    (fun i h0 h1 ↦ by fin_cases i <;> simp_all [tridiagThreeWitness]) (k := 2) (by decide)
  have hsubu : ∀ m, (tridiagThreeWitness.submatrix (Subtype.val : {x : Fin 3 // x ≠ 0} → Fin 3)
        Subtype.val).hookImmanant m =
      (tridiagThreeWitness.submatrix Fin.succ Fin.succ).hookImmanant m := fun m ↦ by
    rw [← hookImmanant_reindex eu.symm m]; congr 1
  have hsubuv : ∀ m,
      (tridiagThreeWitness.submatrix (Subtype.val : {x : Fin 3 // x ≠ 0 ∧ x ≠ 1} → Fin 3)
        Subtype.val).hookImmanant m =
      (tridiagThreeWitness.submatrix (fun _ : Fin 1 ↦ (2 : Fin 3))
        (fun _ ↦ (2 : Fin 3))).hookImmanant m := fun m ↦ by
    rw [← hookImmanant_reindex euv.symm m]; congr 1
  rw [hsubu 2, hsubu 1, hsubuv 0, hsubuv 2] at h
  have h2p : (tridiagThreeWitness.submatrix Fin.succ Fin.succ).hookImmanant 2 =
      (tridiagThreeWitness.submatrix Fin.succ Fin.succ).permanent :=
    hookImmanant_card_eq_permanent _
  have hlt : (tridiagThreeWitness.submatrix (fun _ : Fin 1 ↦ (2 : Fin 3))
      (fun _ ↦ (2 : Fin 3))).hookImmanant 2 = 0 := hookImmanant_of_card_lt (by decide) _
  have hperm1 : ∀ M : Matrix (Fin 1) (Fin 1) ℤ, M.permanent = M 0 0 := fun M ↦ by
    simp [Matrix.permanent]
  rw [h2p, hookImmanant_one_eq_det (by decide), hookImmanant_zero_arg, hlt,
    permanent_fin_succ_row_zero, Fin.sum_univ_two, Matrix.det_fin_two] at h
  simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.succAbove_zero, hperm1] at h
  rw [h]; norm_num [tridiagThreeWitness]

/-- Concrete Merris–Watkins witness on `Fin 3` at $k = 2$:
$\mathrm{Imm}_2(B_3) + \mathrm{Imm}_1(B_3) = 20$. -/
theorem merris_watkins_tridiagThreeWitness :
    ∑ α ∈ (Finset.univ : Finset (Fin 3)).powersetCard 1,
      (tridiagThreeWitness.submatrix ((↑) : α → Fin 3) (↑)).permanent *
        (tridiagThreeWitness.submatrix ((↑) : {x : Fin 3 // x ∉ α} → Fin 3) (↑)).det = 20 := by
  have h := hookImmanant_add_pred_eq_sum_permanent_mul_det tridiagThreeWitness (k := 2)
    (by decide) (by decide)
  rw [hookImmanant_two_tridiagThreeWitness, hookImmanant_one_eq_det (by decide),
    Matrix.det_fin_three] at h
  rw [← h]; norm_num [tridiagThreeWitness]

/-- Concrete evaluation on `Fin 4`: $\mathrm{Imm}_2(B_4) = 2$, $\mathrm{Imm}_3(B_4) = 4$,
and the Merris–Watkins sum at $k = 3$ is $6$. -/
theorem hookImmanant_two_three_blockSwapFourWitness :
    blockSwapFourWitness.hookImmanant 2 = 2 ∧
      blockSwapFourWitness.hookImmanant 3 = 4 ∧
      ∑ α ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
        (blockSwapFourWitness.submatrix ((↑) : α → Fin 4) (↑)).permanent *
          (blockSwapFourWitness.submatrix ((↑) : {x : Fin 4 // x ∉ α} → Fin 4) (↑)).det = 6 := by
  -- Step 1: identify principal submatrices deleting `{0}` and `{0, 1}` with identity matrices.
  let eu : Fin 3 ≃ {x : Fin 4 // x ≠ 0} :=
    { toFun := fun j ↦ ⟨j.succ, Fin.succ_ne_zero j⟩
      invFun := fun x ↦ x.val.pred x.property
      left_inv := fun j ↦ Fin.pred_succ j
      right_inv := fun x ↦ Subtype.ext (Fin.succ_pred x.val x.property) }
  let euv : Fin 2 ≃ {x : Fin 4 // x ≠ 0 ∧ x ≠ 1} :=
    { toFun := fun j ↦ ⟨⟨j.val + 2, by omega⟩,
        fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
        fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
      invFun := fun ⟨x, h1, h2⟩ ↦ ⟨x.val - 2, by
        have hlt : 2 ≤ x.val := by
          rcases x with ⟨v, hv⟩
          have hv0 : v ≠ 0 := fun h ↦ h1 (Fin.ext h)
          have hv1 : v ≠ 1 := fun h ↦ h2 (Fin.ext h)
          omega
        omega⟩
      left_inv := fun j ↦ Fin.ext (by simp)
      right_inv := fun ⟨x, h1, h2⟩ ↦ Subtype.ext (Fin.ext (by
        rcases x with ⟨v, hv⟩
        have hv0 : v ≠ 0 := fun h ↦ h1 (Fin.ext h)
        have hv1 : v ≠ 1 := fun h ↦ h2 (Fin.ext h)
        dsimp only; omega)) }
  have hsubu : ∀ m,
      (blockSwapFourWitness.submatrix (Subtype.val : {x : Fin 4 // x ≠ 0} → Fin 4)
        Subtype.val).hookImmanant m = (1 : Matrix (Fin 3) (Fin 3) ℤ).hookImmanant m := fun m ↦ by
    rw [← hookImmanant_reindex eu.symm m]
    congr 1; ext a b; fin_cases a <;> fin_cases b <;> simp [eu, blockSwapFourWitness]
  have hsubuv : ∀ m,
      (blockSwapFourWitness.submatrix (Subtype.val : {x : Fin 4 // x ≠ 0 ∧ x ≠ 1} → Fin 4)
        Subtype.val).hookImmanant m = (1 : Matrix (Fin 2) (Fin 2) ℤ).hookImmanant m := fun m ↦ by
    rw [← hookImmanant_reindex euv.symm m]
    congr 1; ext a b; fin_cases a <;> fin_cases b <;> simp [euv, blockSwapFourWitness]
  have hrow : ∀ j : Fin 4, j ≠ 0 → j ≠ 1 → blockSwapFourWitness 0 j = 0 := fun j h0 h1 ↦ by
    fin_cases j <;> simp_all [blockSwapFourWitness]
  have hcol : ∀ i : Fin 4, i ≠ 0 → i ≠ 1 → blockSwapFourWitness i 0 = 0 := fun i h0 h1 ↦ by
    fin_cases i <;> simp_all [blockSwapFourWitness]
  -- Step 2: evaluate `Imm_2(B_4) = 2` and `Imm_3(B_4) = 4`, then apply Merris–Watkins at `k = 3`.
  have h2 : blockSwapFourWitness.hookImmanant 2 = 2 := by
    have h := hookImmanant_eq_sum_fixed_plus_swap blockSwapFourWitness (by decide : (0 : Fin 4) ≠ 1)
      hrow hcol (k := 2) (by decide)
    rw [hsubu 2, hsubu 1, hsubuv 0, hsubuv 2, hookImmanant_one (by decide) (by decide),
      hookImmanant_one (by decide) (by decide), hookImmanant_zero_arg,
      hookImmanant_one (by decide) (by decide)] at h
    rw [h]; norm_num [blockSwapFourWitness, Nat.choose]
  have h3 : blockSwapFourWitness.hookImmanant 3 = 4 := by
    have h := hookImmanant_eq_sum_fixed_plus_swap blockSwapFourWitness (by decide : (0 : Fin 4) ≠ 1)
      hrow hcol (k := 3) (by decide)
    have hlt : (1 : Matrix (Fin 2) (Fin 2) ℤ).hookImmanant 3 = 0 :=
      hookImmanant_of_card_lt (by decide) _
    rw [hsubu 3, hsubu 2, hsubuv 1, hsubuv 3, hookImmanant_one (by decide) (by decide),
      hookImmanant_one (by decide) (by decide), hookImmanant_one (by decide) (by decide), hlt] at h
    rw [h]; norm_num [blockSwapFourWitness, Nat.choose]
  have hmw := hookImmanant_add_pred_eq_sum_permanent_mul_det blockSwapFourWitness (k := 3)
    (by decide) (by decide)
  rw [h3, h2] at hmw
  exact ⟨h2, h3, by norm_num at hmw; exact hmw.symm⟩

/-- Concrete degree and leading-coefficient witness for `Matrix.hookImmanantPoly` on `Fin 4`:
$\deg \mathrm{Imm}_2(X I - B_4) = 4$ and leading coefficient $\binom{3}{1} = 3$. -/
theorem hookImmanantPoly_two_blockSwapFourWitness :
    (blockSwapFourWitness.hookImmanantPoly 2).natDegree = 4 ∧
      (blockSwapFourWitness.hookImmanantPoly 2).coeff 4 = 3 := by
  refine ⟨natDegree_hookImmanantPoly (by decide) (by decide) blockSwapFourWitness, ?_⟩
  have hc := hookImmanantPoly_coeff_card (k := 2) (by decide) (by decide) blockSwapFourWitness
  simpa [Nat.choose] using hc

/-- Sharpness witness on an empty `Fin 0` matrix and out-of-range $k$ on `Fin 4`. -/
theorem hookImmanant_boundary_sharp (M₀ : Matrix (Fin 0) (Fin 0) ℤ) :
    M₀.hookImmanant 0 = 1 ∧ M₀.hookImmanant 1 = 0 ∧
      blockSwapFourWitness.hookImmanant 0 = 0 ∧ blockSwapFourWitness.hookImmanant 5 = 0 :=
  ⟨by simp, by simp, hookImmanant_zero_arg _, hookImmanant_of_card_lt (by decide) _⟩

end Matrix
