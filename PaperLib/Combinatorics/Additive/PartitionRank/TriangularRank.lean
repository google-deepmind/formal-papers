module

public import PaperLib.Combinatorics.Additive.PartitionRank.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Order.OrderDual

import PaperLib.Combinatorics.Additive.PartitionRank.DiagonalRank
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.FinCases

/-!
# Triangular Tensors and the Tao–Sawin Slice-Rank Cover Lemma

This module defines coordinatewise triangular tensors `PaperLib.Function.IsTriangularAt`,
maximal-support elements `PaperLib.Function.maximalSupport` of a multi-way array tensor under the
coordinatewise product order, the Tao–Sawin slice-rank cover lemma, and the slice-rank formula for
`i`-triangular tensors.

## Main declarations

- `PaperLib.Function.IsTriangularAt`: a tensor `T : (ι → A) → R` is *`i`-triangular* if `T x = 0`
  whenever `x` is off-diagonal (`∃ a b : ι, x a ≠ x b`) and `x i ≤ x j` for all `j : ι`.
- `PaperLib.Function.maximalSupport`: the set of elements `x` in the support of
  `T : ((i : ι) → A i) → R` that are maximal with respect to the pointwise product order `Pi.le`.
- `PaperLib.Function.exists_cover_sum_card_image_le_sliceRank`,
  `PaperLib.Function.le_sliceRank_of_forall_cover`,
  `PaperLib.Function.sInf_cover_card_le_sliceRank`: the **Tao–Sawin cover lemma**, bounding
  `sliceRank T` from below by the minimum over coverings `maximalSupport T = ⋃ j, Γ j` of the sum
  of the `j`-th coordinate projection cardinalities `∑ j, |π_j(Γ j)|`.
- `PaperLib.Function.IsTriangularAt.card_le_sliceRank` and
  `PaperLib.Function.IsTriangularAt.sliceRank_eq_card`: every `i`-triangular tensor
  `T : (ι → A) → F` over a field with `2 ≤ Fintype.card ι`, finite linearly ordered alphabet `A`,
  and nonzero diagonal `∀ a, T (fun _ ↦ a) ≠ 0` satisfies `sliceRank T = Fintype.card A` (together
  with the dual-order corollary `PaperLib.Function.sliceRank_eq_card_of_le_coord`).
- Non-vacuity and sharpness witnesses (`PaperLib.Function.triWitness32`,
  `PaperLib.Function.constOneWitness12`, `PaperLib.Function.triSingleDiagWitness32`,
  `PaperLib.Function.triConstOneWitness32`).

## References

* Omran Ahmadi, Hassan Norouzi, *A Polynomial Improvement of Naslund--Sawin Bound for
  Sunflower-Free Families Using Triangular Tensors*, arXiv:2606.30593 (2026) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib.Function

/-! ### 1. Triangular Tensors -/

section Triangular

/-- A homogeneous tensor `T : (ι → A) → R` is *`i`-triangular* if `T x = 0` whenever `x` is
off-diagonal (`∃ a b : ι, x a ≠ x b`) and `x i ≤ x j` for all `j : ι`. -/
def IsTriangularAt {ι A R : Type*} [LE A] [Zero R] (i : ι) (T : (ι → A) → R) : Prop :=
  ∀ x : ι → A, (∀ j, x i ≤ x j) → (∃ a b : ι, x a ≠ x b) → T x = 0

theorem isTriangularAt_def {ι A R : Type*} [LE A] [Zero R] (i : ι) (T : (ι → A) → R) :
    IsTriangularAt i T =
      (∀ x : ι → A, (∀ j, x i ≤ x j) → (∃ a b : ι, x a ≠ x b) → T x = 0) :=
  (rfl)

@[grind =]
theorem isTriangularAt_iff {ι A R : Type*} [LE A] [Zero R] {i : ι} {T : (ι → A) → R} :
    IsTriangularAt i T ↔
      ∀ x : ι → A, (∀ j, x i ≤ x j) → (∃ a b : ι, x a ≠ x b) → T x = 0 :=
  Iff.rfl

/-- Under a preorder on `A`, `IsTriangularAt i T` is equivalent to requiring `x i ≤ x j` only
for indices `j ≠ i`. -/
theorem isTriangularAt_iff_ne {ι A R : Type*} [Preorder A] [Zero R] {i : ι}
    {T : (ι → A) → R} :
    IsTriangularAt i T ↔
      ∀ x : ι → A, (∀ j, j ≠ i → x i ≤ x j) → (∃ a b : ι, x a ≠ x b) → T x = 0 := by
  refine ⟨fun h x hle hne ↦ h x (fun j ↦ ?_) hne, fun h x hle hne ↦ h x (fun j _ ↦ hle j) hne⟩
  by_cases hj : j = i
  · subst hj; exact le_rfl
  · exact hle j hj

/-- An `i`-triangular tensor vanishes at every off-diagonal tuple whose `i`-th coordinate is
minimum among its coordinates. -/
theorem IsTriangularAt.eq_zero {ι A R : Type*} [LE A] [Zero R] {i : ι} {T : (ι → A) → R}
    (hT : IsTriangularAt i T) {x : ι → A} (hle : ∀ j, x i ≤ x j)
    (hne : ∃ a b : ι, x a ≠ x b) : T x = 0 :=
  hT x hle hne

/-- Under `[Preorder A]`, an `i`-triangular tensor vanishes at any tuple `x` with `x a ≠ x b`
and `x i ≤ x j` for all `j ≠ i`. -/
theorem IsTriangularAt.eq_zero_of_ne {ι A R : Type*} [Preorder A] [Zero R] {i : ι}
    {T : (ι → A) → R} (hT : IsTriangularAt i T) {x : ι → A} (hle : ∀ j, j ≠ i → x i ≤ x j)
    {a b : ι} (hab : x a ≠ x b) : T x = 0 :=
  (isTriangularAt_iff_ne.mp hT) x hle ⟨a, b, hab⟩

/-- Scaling an `i`-triangular tensor preserves `IsTriangularAt`. -/
theorem IsTriangularAt.smul {ι A M R : Type*} [LE A] [Zero R] [SMulZeroClass M R]
    {i : ι} {T : (ι → A) → R} (hT : IsTriangularAt i T) (c : M) :
    IsTriangularAt i (c • T) := by
  intro x hle hne
  simp [hT.eq_zero hle hne]

/-- The pointwise sum of two `i`-triangular tensors is `i`-triangular. -/
theorem IsTriangularAt.add {ι A R : Type*} [LE A] [AddZeroClass R] {i : ι}
    {T₁ T₂ : (ι → A) → R} (h₁ : IsTriangularAt i T₁) (h₂ : IsTriangularAt i T₂) :
    IsTriangularAt i (T₁ + T₂) := by
  intro x hle hne
  simp [h₁.eq_zero hle hne, h₂.eq_zero hle hne]

/-- Precomposing an `i`-triangular tensor coordinatewise with a monotone injective map yields an
`i`-triangular tensor. -/
theorem IsTriangularAt.comp {ι A B R : Type*} [Preorder A] [Preorder B] [Zero R] {i : ι}
    {T : (ι → A) → R} (hT : IsTriangularAt i T) {φ : B → A} (hmono : Monotone φ)
    (hinj : Function.Injective φ) :
    IsTriangularAt i (fun y ↦ T (fun j ↦ φ (y j))) := by
  rintro y hle ⟨a, b, hab⟩
  exact hT (fun j ↦ φ (y j)) (fun j ↦ hmono (hle j)) ⟨a, b, fun hEq ↦ hab (hinj hEq)⟩

/-- Precomposing an `i`-triangular tensor coordinatewise with a strictly monotone map from a linear
order yields an `i`-triangular tensor. -/
theorem IsTriangularAt.comp_strictMono {ι A B R : Type*} [Preorder A] [LinearOrder B] [Zero R]
    {i : ι} {T : (ι → A) → R} (hT : IsTriangularAt i T) {φ : B → A} (hφ : StrictMono φ) :
    IsTriangularAt i (fun y ↦ T (fun j ↦ φ (y j))) :=
  hT.comp hφ.monotone hφ.injective

/-- Every diagonal tensor is `i`-triangular at every mode `i : ι` for any relation `[LE A]`. -/
theorem IsDiagonalTensor.isTriangularAt {ι A R : Type*} [LE A] [Zero R]
    {T : (ι → A) → R} (hT : IsDiagonalTensor T) (i : ι) :
    IsTriangularAt i T := by
  rintro x - ⟨a, b, hab⟩
  exact hT.eq_zero_of_ne hab

/-- On a subsingleton index set `ι`, every tensor is vacuously `i`-triangular. -/
theorem isTriangularAt_of_subsingleton {ι A R : Type*} [Subsingleton ι] [LE A] [Zero R]
    (i : ι) (T : (ι → A) → R) : IsTriangularAt i T := by
  rintro x - ⟨a, b, hab⟩
  exact False.elim (hab (congrArg x (Subsingleton.elim a b)))

/-- Dual-order characterization: `T` precomposed with `OrderDual.ofDual` is `i`-triangular on
`Aᵒᵈ` if and only if `T x = 0` whenever `x` is off-diagonal and `x j ≤ x i` for all `j`. -/
theorem isTriangularAt_orderDual_iff {ι A R : Type*} [LE A] [Zero R] {i : ι}
    {T : (ι → A) → R} :
    IsTriangularAt i (fun x : ι → Aᵒᵈ ↦ T (fun j ↦ OrderDual.ofDual (x j))) ↔
      ∀ x : ι → A, (∀ j, x j ≤ x i) → (∃ a b : ι, x a ≠ x b) → T x = 0 := by
  constructor
  · intro h x hle hne
    exact h (fun j ↦ OrderDual.toDual (x j)) (fun j ↦ OrderDual.toDual_le_toDual.mpr (hle j)) hne
  · intro h x hle hne
    exact h (fun j ↦ OrderDual.ofDual (x j)) (fun j ↦ OrderDual.toDual_le_toDual.mp (hle j)) hne

end Triangular

/-! ### 2. Maximal Support under the Product Order -/

section MaximalSupport

/-- The *maximal support* of a multi-way tensor `T : ((i : ι) → A i) → R` with respect to the
pointwise product order `Pi.le` on `(i : ι) → A i`. -/
def maximalSupport {ι : Type*} {A : ι → Type*} [∀ i, Preorder (A i)] {R : Type*} [Zero R]
    (T : ((i : ι) → A i) → R) : Set ((i : ι) → A i) :=
  {x | T x ≠ 0 ∧ ∀ y, T y ≠ 0 → x ≤ y → y = x}

theorem maximalSupport_def {ι : Type*} {A : ι → Type*} [∀ i, Preorder (A i)]
    {R : Type*} [Zero R] (T : ((i : ι) → A i) → R) :
    maximalSupport T = {x | T x ≠ 0 ∧ ∀ y, T y ≠ 0 → x ≤ y → y = x} :=
  (rfl)

@[grind =]
theorem mem_maximalSupport_iff {ι : Type*} {A : ι → Type*} [∀ i, Preorder (A i)]
    {R : Type*} [Zero R] {T : ((i : ι) → A i) → R} {x : (i : ι) → A i} :
    x ∈ maximalSupport T ↔ T x ≠ 0 ∧ ∀ y, T y ≠ 0 → x ≤ y → y = x :=
  Iff.rfl

end MaximalSupport

/-! ### 3. Minimal-Support Pivots of Linear Subspaces -/

section MinimalSupportPivots

private noncomputable def minimalSupportPivots
    {B F : Type*} [Fintype B] [LinearOrder B] [Field F]
    (U : Submodule F (B → F)) : Finset B := by
  classical
  exact Finset.univ.filter fun u : B ↦ ∃ c ∈ U, c u ≠ 0 ∧ ∀ v < u, c v = 0

private theorem mem_minimalSupportPivots
    {B F : Type*} [Fintype B] [LinearOrder B] [Field F]
    {U : Submodule F (B → F)} {u : B} :
    u ∈ minimalSupportPivots U ↔ ∃ c ∈ U, c u ≠ 0 ∧ ∀ v < u, c v = 0 := by
  classical
  change u ∈ Finset.univ.filter (fun u : B ↦ ∃ c ∈ U, c u ≠ 0 ∧ ∀ v < u, c v = 0) ↔ _
  simp

private theorem card_minimalSupportPivots_eq_finrank
    {B F : Type*} [Fintype B] [LinearOrder B] [Field F]
    (U : Submodule F (B → F)) :
    (minimalSupportPivots U).card = Module.finrank F U := by
  classical
  let P : Finset B := minimalSupportPivots U
  have hEx : ∀ p : P, ∃ c : U, (c : B → F) p.val ≠ 0 ∧ ∀ v < p.val, (c : B → F) v = 0 := by
    intro p
    obtain ⟨c, hcU, hcpu, hclt⟩ := mem_minimalSupportPivots.mp p.property
    exact ⟨⟨c, hcU⟩, hcpu, hclt⟩
  choose e he_ne he_lt using hEx
  have hli : LinearIndependent F e := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra! hne
    rcases hne with ⟨p_any, hp_any⟩
    let S : Finset B := (Finset.univ.filter fun p : P ↦ g p ≠ 0).image Subtype.val
    have hSne : S.Nonempty := ⟨p_any.val,
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_any⟩)⟩
    let u₀ : B := S.min' hSne
    obtain ⟨p₀, hp₀_filt, hp₀_val⟩ := Finset.mem_image.mp (Finset.min'_mem S hSne)
    have hgp₀ : g p₀ ≠ 0 := (Finset.mem_filter.mp hp₀_filt).2
    have hsum0 : ∑ p : P, g p * (e p : B → F) u₀ = 0 := by
      have heval := congr_arg (fun w : U ↦ (w : B → F) u₀) hg
      simpa [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
        smul_eq_mul] using heval
    have hsingle : ∑ p : P, g p * (e p : B → F) u₀ = g p₀ * (e p₀ : B → F) u₀ := by
      refine Finset.sum_eq_single p₀ (fun p _ hpne ↦ ?_)
        (fun hp₀ ↦ False.elim (hp₀ (Finset.mem_univ p₀)))
      by_cases hgp : g p = 0
      · simp [hgp]
      · have hpS : p.val ∈ S :=
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgp⟩)
        have hle : u₀ ≤ p.val := Finset.min'_le S p.val hpS
        have hne_u : u₀ ≠ p.val := fun hEq ↦ hpne (Subtype.ext (hp₀_val.trans hEq).symm)
        have hlt : u₀ < p.val := lt_of_le_of_ne hle hne_u
        simp [he_lt p u₀ hlt]
    rw [hsingle] at hsum0
    have he0 : (e p₀ : B → F) u₀ ≠ 0 := by
      have hu₀_eq : u₀ = p₀.val := hp₀_val.symm
      rw [hu₀_eq]
      exact he_ne p₀
    exact mul_ne_zero hgp₀ he0 hsum0
  let tailCover : (B → F) → Finset B := fun z ↦
    Finset.univ.filter fun b : B ↦ ∃ v ≤ b, z v ≠ 0
  have hspan_aux : ∀ (n : ℕ) (w : U),
      (tailCover (w : B → F)).card ≤ n → w ∈ Submodule.span F (Set.range e) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro w hcard
      by_cases hw0 : w = 0
      · subst hw0; exact Submodule.zero_mem _
      · have hw_fun0 : (w : B → F) ≠ 0 := Subtype.coe_ne_coe.mpr hw0
        have hsupp_ne : (Finset.univ.filter fun b : B ↦ (w : B → F) b ≠ 0).Nonempty := by
          obtain ⟨b, hb⟩ := Function.ne_iff.mp hw_fun0
          exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
        let u₀ : B := (Finset.univ.filter fun b : B ↦ (w : B → F) b ≠ 0).min' hsupp_ne
        have hu₀_mem := Finset.min'_mem _ hsupp_ne
        have hwu₀ : (w : B → F) u₀ ≠ 0 := (Finset.mem_filter.mp hu₀_mem).2
        have hwlt : ∀ v < u₀, (w : B → F) v = 0 := by
          intro v hv
          by_contra hv0
          have hv_mem : v ∈ Finset.univ.filter fun b : B ↦ (w : B → F) b ≠ 0 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩
          exact (not_le_of_gt hv) (Finset.min'_le _ v hv_mem)
        have hu₀P : u₀ ∈ P := mem_minimalSupportPivots.mpr ⟨(w : B → F), w.property, hwu₀, hwlt⟩
        let p₀ : P := ⟨u₀, hu₀P⟩
        let α : F := (w : B → F) u₀ / (e p₀ : B → F) u₀
        let w' : U := w - α • e p₀
        have hw'_le : ∀ v ≤ u₀, (w' : B → F) v = 0 := by
          intro v hv
          rcases lt_or_eq_of_le hv with hlt | rfl
          · simp only [w', Submodule.coe_sub, Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply,
              smul_eq_mul, hwlt v hlt, he_lt p₀ v hlt, mul_zero, sub_zero]
          · have hep₀ : (e p₀ : B → F) u₀ ≠ 0 := he_ne p₀
            simp only [w', α, Submodule.coe_sub, Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply,
              smul_eq_mul]
            rw [div_mul_cancel₀ _ hep₀, sub_self]
        have hssub : tailCover (w' : B → F) ⊂ tailCover (w : B → F) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun b hb ↦ ?_, fun hEq ↦ ?_⟩
          · obtain ⟨v, hvb, hvne⟩ := (Finset.mem_filter.mp hb).2
            have hgt : u₀ < v := lt_of_not_ge fun hle ↦ hvne (hw'_le v hle)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u₀, hgt.le.trans hvb, hwu₀⟩⟩
          · have hu₀_in : u₀ ∈ tailCover (w : B → F) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u₀, le_rfl, hwu₀⟩⟩
            rw [← hEq] at hu₀_in
            obtain ⟨v, hvu, hvne⟩ := (Finset.mem_filter.mp hu₀_in).2
            exact hvne (hw'_le v hvu)
        have hlt_card : (tailCover (w' : B → F)).card < n :=
          (Finset.card_lt_card hssub).trans_le hcard
        have hw'_mem := ih _ hlt_card w' le_rfl
        have hep₀_mem : e p₀ ∈ Submodule.span F (Set.range e) :=
          Submodule.subset_span ⟨p₀, rfl⟩
        have hw_eq : w = w' + α • e p₀ := (sub_add_cancel w (α • e p₀)).symm
        rw [hw_eq]
        exact Submodule.add_mem _ hw'_mem (Submodule.smul_mem _ α hep₀_mem)
  have hspan : Submodule.span F (Set.range e) = ⊤ :=
    eq_top_iff.mpr fun w _ ↦ hspan_aux _ w le_rfl
  have hfin := finrank_span_eq_card hli
  rw [hspan, finrank_top] at hfin
  simpa [P] using hfin.symm

end MinimalSupportPivots

/-! ### 4. The Tao–Sawin Cover Lemma -/

section TaoSawinCover

private noncomputable def splitCoordEquiv {ι : Type*} (j : ι) (A : ι → Type*) :
    (A j × ((k : {k : ι // k ≠ j}) → A k.val)) ≃ ((i : ι) → A i) where
  toFun p := insertCoord j p.1 p.2
  invFun y := (y j, fun k ↦ y k.val)
  left_inv p := Prod.ext (insertCoord_self j p.1 p.2) (restrict_insertCoord j p.1 p.2)
  right_inv y := insertCoord_restrict_self j y

private theorem splitCoordEquiv_apply {ι : Type*} (j : ι) (A : ι → Type*)
    (p : A j × ((k : {k : ι // k ≠ j}) → A k.val)) :
    splitCoordEquiv j A p = insertCoord j p.1 p.2 :=
  rfl

private theorem sum_contract_modeSlice
    {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [Fintype ((i : ι) → A i)]
    {F : Type*} [Field F] (j : ι) (c : (i : ι) → A i → F)
    (fj : A j → F) (gj : ((k : {k : ι // k ≠ j}) → A k.val) → F)
    (hker : ∑ u : A j, c j u * fj u = 0) :
    ∑ y : ((i : ι) → A i),
      (∏ i : ι, c i (y i)) * (fj (y j) * gj (fun k ↦ y k.val)) = 0 := by
  classical
  let _ : Fintype ((k : {k : ι // k ≠ j}) → A k.val) := Fintype.ofFinite _
  rw [← Equiv.sum_comp (splitCoordEquiv j A)]
  simp only [splitCoordEquiv_apply, insertCoord_self, restrict_insertCoord]
  rw [Fintype.sum_prod_type]
  have hprod : ∀ (u : A j) (w : (k : {k : ι // k ≠ j}) → A k.val),
      ∏ i : ι, c i (insertCoord j u w i) =
        c j u * ∏ k : {k : ι // k ≠ j}, c k.val (w k) := by
    intro u w
    rw [← Finset.mul_prod_erase Finset.univ (fun i : ι ↦ c i (insertCoord j u w i))
      (Finset.mem_univ j), insertCoord_self]
    congr 1
    rw [Finset.prod_subtype (p := fun k : ι ↦ k ≠ j) (F := inferInstance)
      (Finset.univ.erase j) (by simp)]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [insertCoord_of_ne j u w k.property]
  simp_rw [hprod]
  have hfactor :
      ∑ u : A j, ∑ w : (k : {k : ι // k ≠ j}) → A k.val,
        (c j u * ∏ k : {k : ι // k ≠ j}, c k.val (w k)) * (fj u * gj w) =
      (∑ u : A j, c j u * fj u) *
        (∑ w : (k : {k : ι // k ≠ j}) → A k.val,
          (∏ k : {k : ι // k ≠ j}, c k.val (w k)) * gj w) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    ring
  rw [hfactor, hker, zero_mul]

/-- **Tao–Sawin cover lemma (Finset form, )**: for every multi-way
tensor `T: ((i: ι) → A i) → F` over a field with `ι` finite nonempty and each `A i` finite
linearly ordered, there exists a covering `Γ: ι → Finset ((i: ι) → A i)` of `maximalSupport T`
whose mode-wise projection sizes sum to at most `sliceRank T`. -/
theorem exists_cover_sum_card_image_le_sliceRank
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : ι → Type*} [∀ i, Finite (A i)] [∀ i, LinearOrder (A i)]
    {F : Type*} [Field F] (T : ((i : ι) → A i) → F) :
    ∃ Γ : ι → Finset ((i : ι) → A i),
      (∀ x, x ∈ maximalSupport T ↔ ∃ j, x ∈ Γ j) ∧
        (∑ j : ι, ((Γ j).image (fun x ↦ x j)).card) ≤ sliceRank T := by
  classical
  let _ : ∀ i, Fintype (A i) := fun i ↦ Fintype.ofFinite (A i)
  let _ : Fintype ((i : ι) → A i) := Fintype.ofFinite _
  obtain ⟨m, S, hm, hS, hsum⟩ := hasSliceRankLe_sliceRank T
  choose mode hMode using hS
  let M : ι → Finset (Fin m) := fun j ↦ Finset.univ.filter fun a ↦ mode a = j
  have hMsum : ∑ j : ι, (M j).card = m := by
    have hfib := Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ : Finset (Fin m)) (Finset.univ : Finset ι) mode
    simpa [M] using hfib
  have hexMode : ∀ j : ι, ∀ a : M j,
      ∃ (f : A j → F) (g : ((k : {k : ι // k ≠ j}) → A k.val) → F),
        ∀ x, S a.val x = f (x j) * g (fun k ↦ x k.val) := by
    intro j a
    have hmj : mode a.val = j := (Finset.mem_filter.mp a.property).2
    exact isModeSlice_iff.mp (by simpa [hmj] using hMode a.val)
  choose fj gj hSj using fun j (a : M j) ↦ hexMode j a
  let L : ∀ j : ι, (A j → F) →ₗ[F] (M j → F) := fun j ↦
    { toFun := fun c a ↦ ∑ u : A j, c u * fj j a u
      map_add' := fun c₁ c₂ ↦ by ext a; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by ext a; simp [mul_assoc, Finset.mul_sum] }
  let U : ∀ j : ι, Submodule F (A j → F) := fun j ↦ LinearMap.ker (L j)
  have hdim : ∀ j : ι, Fintype.card (A j) ≤ Module.finrank F (U j) + (M j).card := by
    intro j
    have hrn := LinearMap.finrank_range_add_finrank_ker (L j)
    rw [Module.finrank_fintype_fun_eq_card] at hrn
    have hrange : Module.finrank F (LinearMap.range (L j)) ≤ (M j).card := by
      simpa [Module.finrank_fintype_fun_eq_card] using
        (Submodule.finrank_le (LinearMap.range (L j)))
    change Module.finrank F (LinearMap.range (L j)) + Module.finrank F (U j) =
      Fintype.card (A j) at hrn
    omega
  let P : ∀ j : ι, Finset (A j) := fun j ↦ minimalSupportPivots (U j)
  have hPcard : ∀ j : ι, (P j).card = Module.finrank F (U j) :=
    fun j ↦ card_minimalSupportPivots_eq_finrank (U j)
  let B : ∀ j : ι, Finset (A j) := fun j ↦ Finset.univ \ P j
  have hBcard : ∀ j : ι, (B j).card ≤ (M j).card := by
    intro j
    have hsub : P j ⊆ Finset.univ := Finset.subset_univ _
    have hcs : (B j).card = Fintype.card (A j) - (P j).card := by
      rw [show B j = Finset.univ \ P j from rfl, Finset.card_sdiff_of_subset hsub, Finset.card_univ]
    have := hdim j
    have := hPcard j
    omega
  let Γ : ι → Finset ((i : ι) → A i) := fun j ↦
    Finset.univ.filter fun x ↦ x ∈ maximalSupport T ∧ x j ∈ B j
  refine ⟨Γ, fun x ↦ ⟨fun hx ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩, ?_⟩
  · by_contra! hnot
    have hxP : ∀ j : ι, x j ∈ P j := by
      intro j
      have hnot_mem : x ∉ Γ j := hnot j
      have hnotB : x j ∉ B j := fun hxB ↦
        hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hxB⟩)
      by_contra hxnp
      exact hnotB (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxnp⟩)
    have hcEx : ∀ j : ι, ∃ c : A j → F, c ∈ U j ∧ c (x j) ≠ 0 ∧ ∀ v < x j, c v = 0 :=
      fun j ↦ mem_minimalSupportPivots.mp (hxP j)
    choose c hcU hcx hclt using hcEx
    let K : F := ∑ y : ((i : ι) → A i), (∏ j : ι, c j (y j)) * T y
    have hK0 : K = 0 := by
      have hK_split :
          K = ∑ a : Fin m, ∑ y : ((i : ι) → A i), (∏ j : ι, c j (y j)) * S a y := by
        simp only [K, hsum, Finset.sum_apply, Finset.mul_sum]
        exact Finset.sum_comm
      rw [hK_split]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      let j₀ : ι := mode a
      have haM : a ∈ M j₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      let a' : M j₀ := ⟨a, haM⟩
      have hker : ∑ u : A j₀, c j₀ u * fj j₀ a' u = 0 :=
        congr_fun (LinearMap.mem_ker.mp (hcU j₀)) a'
      have hSa : ∀ y, S a y = fj j₀ a' (y j₀) * gj j₀ a' (fun k ↦ y k.val) := hSj j₀ a'
      simp_rw [hSa]
      exact sum_contract_modeSlice j₀ c (fj j₀ a') (gj j₀ a') hker
    have hK_single : K = (∏ j : ι, c j (x j)) * T x := by
      refine Finset.sum_eq_single x (fun y _ hyne ↦ ?_)
        (fun hxuniv ↦ False.elim (hxuniv (Finset.mem_univ x)))
      by_contra hterm
      have hTy : T y ≠ 0 := right_ne_zero_of_mul hterm
      have hprod : ∏ j : ι, c j (y j) ≠ 0 := left_ne_zero_of_mul hterm
      have hle : x ≤ y := by
        intro j
        have hcj : c j (y j) ≠ 0 := Finset.prod_ne_zero_iff.mp hprod j (Finset.mem_univ j)
        exact le_of_not_gt fun hlt ↦ hcj (hclt j (y j) hlt)
      exact hyne ((mem_maximalSupport_iff.mp hx).2 y hTy hle)
    have hK_ne : K ≠ 0 := by
      rw [hK_single]
      refine mul_ne_zero ?_ (mem_maximalSupport_iff.mp hx).1
      exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hcx j
    exact hK_ne hK0
  · exact (Finset.mem_filter.mp hj).2.1
  · calc
      ∑ j : ι, ((Γ j).image (fun x ↦ x j)).card
        ≤ ∑ j : ι, (B j).card := by
            refine Finset.sum_le_sum fun j _ ↦ Finset.card_le_card ?_
            intro u hu
            obtain ⟨x, hxΓ, rfl⟩ := Finset.mem_image.mp hu
            exact (Finset.mem_filter.mp hxΓ).2.2
      _ ≤ ∑ j : ι, (M j).card := Finset.sum_le_sum fun j _ ↦ hBcard j
      _ = m := hMsum
      _ ≤ sliceRank T := hm

/-- Any lower bound `k` on `∑ j, |π_j(Γ j)|` across all `Finset` coverings `Γ` of
`maximalSupport T` is a lower bound on `sliceRank T`. -/
theorem le_sliceRank_of_forall_cover
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : ι → Type*} [∀ i, Finite (A i)] [∀ i, LinearOrder (A i)]
    {F : Type*} [Field F] {T : ((i : ι) → A i) → F} {k : ℕ}
    (hk : ∀ Γ : ι → Finset ((i : ι) → A i),
      (∀ x, x ∈ maximalSupport T ↔ ∃ j, x ∈ Γ j) →
      k ≤ ∑ j : ι, ((Γ j).image (fun x ↦ x j)).card) :
    k ≤ sliceRank T := by
  obtain ⟨Γ, hcov, hle⟩ := exists_cover_sum_card_image_le_sliceRank T
  exact (hk Γ hcov).trans hle

/-- **Tao–Sawin cover lemma (`sInf` set form, )**: the infimum over all
`Set` coverings `maximalSupport T = ⋃ j, Γ j` of `∑ j, Set.ncard ((fun x ↦ x j) '' Γ j)` is at
most `sliceRank T`. -/
theorem sInf_cover_card_le_sliceRank
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : ι → Type*} [∀ i, Finite (A i)] [∀ i, LinearOrder (A i)]
    {F : Type*} [Field F] (T : ((i : ι) → A i) → F) :
    sInf {n : ℕ | ∃ Γ : ι → Set ((i : ι) → A i),
      maximalSupport T = ⋃ j, Γ j ∧
        n = ∑ j : ι, Set.ncard ((fun x ↦ x j) '' Γ j)} ≤ sliceRank T := by
  obtain ⟨Γ, hcov, hle⟩ := exists_cover_sum_card_image_le_sliceRank T
  refine le_trans (Nat.sInf_le ?_) hle
  refine ⟨fun j ↦ (Γ j : Set ((i : ι) → A i)), ?_, ?_⟩
  · ext x
    simp [hcov x]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.coe_image, Set.ncard_coe_finset]

end TaoSawinCover

/-! ### 5. The Triangular Slice-Rank Theorem -/

section TriangularSliceRank

/-- Precomposition with coordinatewise equivalences preserves `sliceRank`. -/
theorem sliceRank_comp_equiv
    {ι : Type*} [Finite ι] [Nonempty ι] {X Y : ι → Type*}
    [∀ j, Finite (X j)] [∀ j, Finite (Y j)] {R : Type*} [CommSemiring R]
    (T : ((j : ι) → X j) → R) (φ : (j : ι) → Y j ≃ X j) :
    sliceRank (fun y ↦ T (fun j ↦ φ j (y j))) = sliceRank T := by
  refine le_antisymm (sliceRank_comp_le T fun j ↦ φ j) ?_
  have hinv := sliceRank_comp_le (fun y ↦ T (fun j ↦ φ j (y j))) (fun j ↦ (φ j).symm)
  simpa using hinv

private structure TriCoord {ι : Type*} (i : ι) (A : Type*) (j : ι) where
  val : A

private instance instFintypeTriCoord {ι : Type*} (i : ι) (A : Type*) [Fintype A] (j : ι) :
    Fintype (TriCoord i A j) :=
  Fintype.ofEquiv A ⟨TriCoord.mk, TriCoord.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

private noncomputable instance instLinearOrderTriCoord {ι : Type*} [DecidableEq ι] (i : ι)
    (A : Type*) [LinearOrder A] (j : ι) : LinearOrder (TriCoord i A j) :=
  if _ : j = i then
    LinearOrder.lift' (fun x : TriCoord i A j ↦ OrderDual.toDual x.val)
      fun x y hxy ↦ by cases x; cases y; simp_all
  else
    LinearOrder.lift' (fun x : TriCoord i A j ↦ x.val)
      fun x y hxy ↦ by cases x; cases y; simp_all

private theorem triCoord_le_iff_of_eq {ι : Type*} [DecidableEq ι] {i j : ι}
    {A : Type*} [LinearOrder A] (h : j = i) (x y : TriCoord i A j) :
    x ≤ y ↔ y.val ≤ x.val := by
  change (@LE.le (TriCoord i A j) (instLinearOrderTriCoord i A j).toLE x y) ↔ y.val ≤ x.val
  rw [show instLinearOrderTriCoord i A j =
    LinearOrder.lift' (fun z : TriCoord i A j ↦ OrderDual.toDual z.val)
      (fun u v huv ↦ by cases u; cases v; simp_all) from dite_eq_left h]
  exact OrderDual.toDual_le_toDual

private theorem triCoord_le_iff_of_ne {ι : Type*} [DecidableEq ι] {i j : ι}
    {A : Type*} [LinearOrder A] (h : j ≠ i) (x y : TriCoord i A j) :
    x ≤ y ↔ x.val ≤ y.val := by
  change (@LE.le (TriCoord i A j) (instLinearOrderTriCoord i A j).toLE x y) ↔ x.val ≤ y.val
  rw [show instLinearOrderTriCoord i A j =
    LinearOrder.lift' (fun z : TriCoord i A j ↦ z.val)
      (fun u v huv ↦ by cases u; cases v; simp_all) from dite_eq_right h]
  exact Iff.rfl

/-- **Lower bound of the `i`-triangular slice-rank theorem
**: every `i`-triangular tensor `T: (ι → A) → F` over a
field with `2 ≤ Fintype.card ι`, finite linearly ordered `A`, and nonzero diagonal satisfies
`Fintype.card A ≤ sliceRank T`. -/
theorem IsTriangularAt.card_le_sliceRank
    {ι A F : Type*} [Fintype ι] (hι : 2 ≤ Fintype.card ι) [Fintype A] [LinearOrder A]
    [Field F] (i : ι) {T : (ι → A) → F} (hdiag : ∀ a : A, T (fun _ ↦ a) ≠ 0)
    (htri : IsTriangularAt i T) :
    Fintype.card A ≤ sliceRank T := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let φ : (j : ι) → TriCoord i A j ≃ A := fun j ↦
    ⟨TriCoord.val, TriCoord.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let T' : ((j : ι) → TriCoord i A j) → F := fun y ↦ T (fun j ↦ (φ j (y j)))
  have hT'_srank : sliceRank T' = sliceRank T := sliceRank_comp_equiv T φ
  have hdiag_max : ∀ a : A, (fun j : ι ↦ (⟨a⟩ : TriCoord i A j)) ∈ maximalSupport T' := by
    intro a
    refine mem_maximalSupport_iff.mpr ⟨hdiag a, fun y hyT' hle ↦ ?_⟩
    have hyT : T (fun j ↦ (y j).val) ≠ 0 := hyT'
    have hyi_le_a : (y i).val ≤ a := (triCoord_le_iff_of_eq rfl ⟨a⟩ (y i)).mp (hle i)
    have ha_le_y : ∀ j : ι, j ≠ i → a ≤ (y j).val := fun j hj ↦
      (triCoord_le_iff_of_ne hj ⟨a⟩ (y j)).mp (hle j)
    have hy_min : ∀ j : ι, (y i).val ≤ (y j).val := fun j ↦ by
      by_cases hj : j = i
      · subst hj; exact le_rfl
      · exact hyi_le_a.trans (ha_le_y j hj)
    have hy_const : ∀ u v : ι, (y u).val = (y v).val := by
      by_contra! hne
      exact hyT (htri.eq_zero hy_min hne)
    obtain ⟨j₀, hj₀⟩ := Fintype.exists_ne_of_one_lt_card (by omega) i
    have heq_a : (y i).val = a := by
      have ha_le_yi : a ≤ (y i).val := (hy_const j₀ i) ▸ ha_le_y j₀ hj₀
      exact le_antisymm hyi_le_a ha_le_yi
    funext j
    exact congrArg TriCoord.mk ((hy_const j i).trans heq_a)
  rw [← hT'_srank]
  refine le_sliceRank_of_forall_cover fun Γ hcov ↦ ?_
  have hsub : (Finset.univ : Finset A) ⊆ Finset.univ.biUnion fun j : ι ↦
      ((Γ j).image (fun y ↦ y j)).image TriCoord.val := by
    intro a _
    obtain ⟨j, hj⟩ := (hcov (fun k ↦ ⟨a⟩)).mp (hdiag_max a)
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨⟨a⟩, Finset.mem_image.mpr ⟨_, hj, rfl⟩, rfl⟩⟩
  calc
    Fintype.card A = (Finset.univ : Finset A).card := (Finset.card_univ).symm
    _ ≤ (Finset.univ.biUnion fun j : ι ↦
          ((Γ j).image (fun y ↦ y j)).image TriCoord.val).card := Finset.card_le_card hsub
    _ ≤ ∑ j : ι, (((Γ j).image (fun y ↦ y j)).image TriCoord.val).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ j : ι, ((Γ j).image (fun y ↦ y j)).card :=
          Finset.sum_le_sum fun j _ ↦ Finset.card_image_le

/-- **`i`-triangular slice-rank theorem**: every
`i`-triangular tensor `T: (ι → A) → F` over a field with `2 ≤ Fintype.card ι`, finite linearly
ordered `A`, and nonzero diagonal has slice rank `sliceRank T = Fintype.card A`. -/
theorem IsTriangularAt.sliceRank_eq_card
    {ι A F : Type*} [Fintype ι] (hι : 2 ≤ Fintype.card ι) [Fintype A] [LinearOrder A]
    [Field F] (i : ι) {T : (ι → A) → F} (hdiag : ∀ a : A, T (fun _ ↦ a) ≠ 0)
    (htri : IsTriangularAt i T) :
    sliceRank T = Fintype.card A := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  exact le_antisymm (sliceRank_le_card T) (htri.card_le_sliceRank hι i hdiag)

/-- Dual-order version of `IsTriangularAt.sliceRank_eq_card` stated directly on `Aᵒᵈ`. -/
theorem IsTriangularAt.sliceRank_eq_card_orderDual
    {ι A F : Type*} [Fintype ι] (hι : 2 ≤ Fintype.card ι) [Fintype A] [LinearOrder A]
    [Field F] (i : ι) {T : (ι → A) → F} (hdiag : ∀ a : A, T (fun _ ↦ a) ≠ 0)
    (htri : IsTriangularAt i (fun x : ι → Aᵒᵈ ↦ T (fun j ↦ OrderDual.ofDual (x j)))) :
    sliceRank T = Fintype.card A := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let Tdual : (ι → Aᵒᵈ) → F := fun x ↦ T (fun j ↦ OrderDual.ofDual (x j))
  have hdiag_dual : ∀ a : Aᵒᵈ, Tdual (fun _ ↦ a) ≠ 0 := fun a ↦ hdiag (OrderDual.ofDual a)
  have heq := htri.sliceRank_eq_card hι i hdiag_dual
  have hsrank : sliceRank Tdual = sliceRank T :=
    sliceRank_comp_equiv T fun _ ↦ OrderDual.ofDual
  rw [hsrank, Fintype.card_orderDual] at heq
  exact heq

/-- Reversed-inequality triangular slice-rank theorem: if `T : (ι → A) → F` has nonzero diagonal
and vanishes whenever `x j ≤ x i` for all `j` on off-diagonal tuples, then
`sliceRank T = Fintype.card A`. -/
theorem sliceRank_eq_card_of_le_coord
    {ι A F : Type*} [Fintype ι] (hι : 2 ≤ Fintype.card ι) [Fintype A] [LinearOrder A]
    [Field F] (i : ι) {T : (ι → A) → F} (hdiag : ∀ a : A, T (fun _ ↦ a) ≠ 0)
    (hle : ∀ x : ι → A, (∀ j, x j ≤ x i) → (∃ a b : ι, x a ≠ x b) → T x = 0) :
    sliceRank T = Fintype.card A :=
  IsTriangularAt.sliceRank_eq_card_orderDual hι i hdiag (isTriangularAt_orderDual_iff.mpr hle)

end TriangularSliceRank

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Sharpness

/-- Concrete non-diagonal `0`-triangular witness on `(Fin 3 → Fin 2) → ℚ`, evaluating to `1`
when `x 1 ≤ x 0 ∧ x 2 ≤ x 0` and `0` otherwise. -/
def triWitness32 (x : Fin 3 → Fin 2) : ℚ :=
  if x 1 ≤ x 0 ∧ x 2 ≤ x 0 then 1 else 0

theorem triWitness32_def (x : Fin 3 → Fin 2) :
    triWitness32 x = if x 1 ≤ x 0 ∧ x 2 ≤ x 0 then 1 else 0 :=
  (rfl)

@[simp, grind =]
theorem triWitness32_apply (x : Fin 3 → Fin 2) :
    triWitness32 x = if x 1 ≤ x 0 ∧ x 2 ≤ x 0 then 1 else 0 :=
  (rfl)

/-- `triWitness32` is `0`-triangular on `(Fin 3 → Fin 2) → ℚ`. -/
theorem isTriangularAt_triWitness32 : IsTriangularAt (0 : Fin 3) triWitness32 := by
  rintro x hle ⟨a, b, hab⟩
  by_contra hne
  have hge : x 1 ≤ x 0 ∧ x 2 ≤ x 0 := by
    by_contra hnot
    exact hne (by simp only [triWitness32_apply, hnot, ↓reduceIte])
  have hx1 : x 1 = x 0 := le_antisymm hge.1 (hle 1)
  have hx2 : x 2 = x 0 := le_antisymm hge.2 (hle 2)
  fin_cases a <;> fin_cases b <;> simp_all

/-- `triWitness32` is not a diagonal tensor because `triWitness32 ![1, 0, 0] = 1 ≠ 0`. -/
theorem not_isDiagonalTensor_triWitness32 : ¬ IsDiagonalTensor triWitness32 := by
  intro h
  have h01 := h.2 ![1, 0, 0] (by simp only [triWitness32_apply]; decide) 0 1
  simp at h01

/-- `sliceRank triWitness32 = 2`, computed via `IsTriangularAt.sliceRank_eq_card`. -/
theorem sliceRank_triWitness32 : sliceRank triWitness32 = 2 := by
  have hdiag : ∀ a : Fin 2, triWitness32 (fun _ ↦ a) ≠ 0 := fun a ↦ by
    fin_cases a <;> simp only [triWitness32_apply, le_refl, and_self, ↓reduceIte, ne_eq,
      one_ne_zero, not_false_eq_true]
  simpa using isTriangularAt_triWitness32.sliceRank_eq_card (by decide) 0 hdiag

/-- Non-vacuity witness (`(a)`): `triWitness32` is `0`-triangular,
non-diagonal, and has `sliceRank triWitness32 = 2 = Fintype.card (Fin 2)`. -/
theorem triWitness32_non_diagonal_triangular_sliceRank :
    IsTriangularAt (0 : Fin 3) triWitness32 ∧
      ¬ IsDiagonalTensor triWitness32 ∧ sliceRank triWitness32 = 2 :=
  ⟨isTriangularAt_triWitness32, not_isDiagonalTensor_triWitness32, sliceRank_triWitness32⟩

/-- Constant-`1` witness on `(Fin 1 → Fin 2) → ℚ`, demonstrating sharpness of `2 ≤ Fintype.card ι`.
-/
def constOneWitness12 (_ : Fin 1 → Fin 2) : ℚ := 1

theorem constOneWitness12_def (x : Fin 1 → Fin 2) : constOneWitness12 x = 1 :=
  (rfl)

@[simp, grind =]
theorem constOneWitness12_apply (x : Fin 1 → Fin 2) : constOneWitness12 x = 1 :=
  (rfl)

/-- `sliceRank constOneWitness12 = 1`. -/
theorem sliceRank_constOneWitness12 : sliceRank constOneWitness12 = 1 := by
  have hslice : IsModeSlice 0 constOneWitness12 :=
    ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ by simp only [constOneWitness12_apply, mul_one]⟩
  have hle : sliceRank constOneWitness12 ≤ 1 := hslice.hasSliceRankLe_one.sliceRank_le
  have hne0 : sliceRank constOneWitness12 ≠ 0 := by
    intro h0
    have hzero : constOneWitness12 = 0 :=
      hasSliceRankLe_zero_iff.mp (sliceRank_le_iff.mp h0.le)
    have hval := congr_fun hzero (fun _ ↦ 0)
    simp only [constOneWitness12_apply, Pi.zero_apply, one_ne_zero] at hval
  omega

/-- Sharpness witness for `2 ≤ Fintype.card ι` (`(b)`):
`constOneWitness12` on `Fin 1 → Fin 2 → ℚ` is `0`-triangular with nonzero diagonal, yet
`sliceRank constOneWitness12 < Fintype.card (Fin 2)`. -/
private theorem card_lt_two_triangular_sliceRank_lt_card_witness :
    IsTriangularAt (0 : Fin 1) constOneWitness12 ∧
      (∀ a : Fin 2, constOneWitness12 (fun _ ↦ a) ≠ 0) ∧
      sliceRank constOneWitness12 < Fintype.card (Fin 2) :=
  ⟨isTriangularAt_of_subsingleton 0 constOneWitness12,
    fun _ ↦ by simp only [constOneWitness12_apply, ne_eq, one_ne_zero, not_false_eq_true],
    by simp only [sliceRank_constOneWitness12, Fintype.card_fin]; decide⟩

/-- Degenerate single-point diagonal witness on `(Fin 3 → Fin 2) → ℚ`, evaluating to `1` at
`(0, 0, 0)` and `0` elsewhere, used to show sharpness of the nonzero-diagonal hypothesis in
`IsTriangularAt.sliceRank_eq_card`. -/
def triSingleDiagWitness32 (x : Fin 3 → Fin 2) : ℚ :=
  if x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 then 1 else 0

/-- Definitional equation for `triSingleDiagWitness32`. -/
theorem triSingleDiagWitness32_def :
    triSingleDiagWitness32 =
      fun x : Fin 3 → Fin 2 ↦ if x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 then (1 : ℚ) else 0 :=
  (rfl)

/-- Evaluation formula for `triSingleDiagWitness32`. -/
@[simp, grind =]
theorem triSingleDiagWitness32_apply (x : Fin 3 → Fin 2) :
    triSingleDiagWitness32 x = if x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 then 1 else 0 :=
  (rfl)

/-- `triSingleDiagWitness32` is `0`-triangular on `(Fin 3 → Fin 2) → ℚ`. -/
theorem isTriangularAt_triSingleDiagWitness32 :
    IsTriangularAt (0 : Fin 3) triSingleDiagWitness32 := by
  rintro x - ⟨a, b, hab⟩
  by_contra hne
  have hx : x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
    by_contra hnot
    exact hne (by simp only [triSingleDiagWitness32_apply, hnot, ↓reduceIte])
  fin_cases a <;> fin_cases b <;> simp_all

/-- `sliceRank triSingleDiagWitness32 = 1`. -/
theorem sliceRank_triSingleDiagWitness32 : sliceRank triSingleDiagWitness32 = 1 := by
  have hslice : IsModeSlice 0 triSingleDiagWitness32 := by
    refine ⟨fun u ↦ if u = 0 then 1 else 0,
      fun w ↦ if w ⟨1, by decide⟩ = 0 ∧ w ⟨2, by decide⟩ = 0 then 1 else 0, fun x ↦ ?_⟩
    simp only [triSingleDiagWitness32_apply]
    grind
  have hle : sliceRank triSingleDiagWitness32 ≤ 1 := hslice.hasSliceRankLe_one.sliceRank_le
  have hne0 : sliceRank triSingleDiagWitness32 ≠ 0 := by
    intro h0
    have hzero : triSingleDiagWitness32 = 0 :=
      hasSliceRankLe_zero_iff.mp (sliceRank_le_iff.mp h0.le)
    have hval := congr_fun hzero (fun _ ↦ 0)
    simp only [triSingleDiagWitness32_apply, and_self, ↓reduceIte, Pi.zero_apply,
      one_ne_zero] at hval
  omega

/-- Sharpness witness for the nonzero-diagonal hypothesis (`(c)`):
`triSingleDiagWitness32` is `0`-triangular yet
`sliceRank triSingleDiagWitness32 < Fintype.card (Fin 2)`. -/
private theorem triSingleDiagWitness32_sliceRank_lt_card_witness :
    IsTriangularAt (0 : Fin 3) triSingleDiagWitness32 ∧
      sliceRank triSingleDiagWitness32 < Fintype.card (Fin 2) :=
  ⟨isTriangularAt_triSingleDiagWitness32,
    by simp only [sliceRank_triSingleDiagWitness32, Fintype.card_fin]; decide⟩

/-- Constant-`1` witness on `(Fin 3 → Fin 2) → ℚ`, having nonzero diagonal while failing
`IsTriangularAt 0`, used to show sharpness of `IsTriangularAt` in
`IsTriangularAt.sliceRank_eq_card`. -/
def triConstOneWitness32 (_ : Fin 3 → Fin 2) : ℚ := 1

/-- Definitional equation for `triConstOneWitness32`. -/
theorem triConstOneWitness32_def :
    triConstOneWitness32 = fun _ : Fin 3 → Fin 2 ↦ (1 : ℚ) :=
  (rfl)

/-- Evaluation formula for `triConstOneWitness32`. -/
@[simp, grind =]
theorem triConstOneWitness32_apply (x : Fin 3 → Fin 2) :
    triConstOneWitness32 x = 1 :=
  (rfl)

/-- `triConstOneWitness32` is not `0`-triangular on `(Fin 3 → Fin 2) → ℚ`. -/
theorem not_isTriangularAt_triConstOneWitness32 :
    ¬ IsTriangularAt (0 : Fin 3) triConstOneWitness32 := by
  intro h
  have hval : triConstOneWitness32 ![0, 1, 1] = 0 := by
    refine h.eq_zero (fun j ↦ ?_) ⟨0, 1, by simp⟩
    fin_cases j <;> simp
  simp only [triConstOneWitness32_apply, one_ne_zero] at hval

/-- `sliceRank triConstOneWitness32 = 1`. -/
theorem sliceRank_triConstOneWitness32 : sliceRank triConstOneWitness32 = 1 := by
  have hslice : IsModeSlice 0 triConstOneWitness32 :=
    ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ by simp only [triConstOneWitness32_apply, mul_one]⟩
  have hle : sliceRank triConstOneWitness32 ≤ 1 := hslice.hasSliceRankLe_one.sliceRank_le
  have hne0 : sliceRank triConstOneWitness32 ≠ 0 := by
    intro h0
    have hzero : triConstOneWitness32 = 0 :=
      hasSliceRankLe_zero_iff.mp (sliceRank_le_iff.mp h0.le)
    have hval := congr_fun hzero (fun _ ↦ 0)
    simp only [triConstOneWitness32_apply, Pi.zero_apply, one_ne_zero] at hval
  omega

/-- Sharpness witness for `IsTriangularAt` (`(d)`):
`triConstOneWitness32` has nonzero diagonal yet fails `IsTriangularAt 0` and satisfies
`sliceRank triConstOneWitness32 < Fintype.card (Fin 2)`. -/
private theorem triConstOneWitness32_nonzero_diag_sliceRank_lt_card_witness :
    (∀ a : Fin 2, triConstOneWitness32 (fun _ ↦ a) ≠ 0) ∧
      ¬ IsTriangularAt (0 : Fin 3) triConstOneWitness32 ∧
      sliceRank triConstOneWitness32 < Fintype.card (Fin 2) :=
  ⟨fun _ ↦ by simp only [triConstOneWitness32_apply, ne_eq, one_ne_zero, not_false_eq_true],
    not_isTriangularAt_triConstOneWitness32,
    by simp only [sliceRank_triConstOneWitness32, Fintype.card_fin]; decide⟩

end Sharpness

end PaperLib.Function
