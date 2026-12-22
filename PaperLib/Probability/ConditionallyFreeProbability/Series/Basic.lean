module

public import PaperLib.Order.Partition.PrimeDecomposition
public import PaperLib.Probability.ConditionallyFreeProbability.Cumulant.Basic
public import PaperLib.Probability.ConditionallyFreeProbability.Cumulant.Characterization
public import PaperLib.Probability.ConditionallyFreeProbability.Cumulant.Product
public import PaperLib.RingTheory.WordSeries.Calculus
public import TauCeti.Probability.FreeProbability.Cumulant.JointSeries

/-!
# Multivariate Cumulant Generating Series and the Boolean Functional Equation

This module defines the multivariate Boolean and conditionally free cumulant generating series
in the noncommutative word-series ring `TauCeti.WordSeries ι R`, establishes their coefficient
APIs, diagonal free and multiplicative Boolean specializations, moment-determination bijections,
and proves the multivariate Boolean functional equation `(1 - η^φ) * M^φ = 1` (equivalently
`η^φ = 1 - (M^φ)⁻¹` and `M^φ = (1 - η^φ)⁻¹`).

## Main declarations

- `ProbabilityTheory.jointBooleanCumulantSeries`, `ProbabilityTheory.jointCFreeCumulantSeries`,
  `ProbabilityTheory.coeff_jointBooleanCumulantSeries`,
  `ProbabilityTheory.coeff_jointCFreeCumulantSeries`,
  `ProbabilityTheory.coeff_jointBooleanCumulantSeries_ofFn`,
  `ProbabilityTheory.coeff_jointCFreeCumulantSeries_ofFn`,
  `ProbabilityTheory.jointCFreeCumulantSeries_self`,
  `ProbabilityTheory.jointCFreeCumulantSeries_eq_jointBooleanCumulantSeries_of_map_mul`,
  `ProbabilityTheory.jointBooleanCumulantSeries_congr`,
  `ProbabilityTheory.jointMomentSeries_eq_of_jointBooleanCumulantSeries_eq`,
  `ProbabilityTheory.jointCFreeCumulantSeries_congr`,
  `ProbabilityTheory.jointMomentSeries_eq_of_jointCFreeCumulantSeries_eq`: multivariate Boolean
  and conditionally free cumulant generating series, specializations, and determination of moments.
- `ProbabilityTheory.jointMomentSeries_eq_one_add_jointBooleanCumulantSeries_mul`,
  `ProbabilityTheory.one_sub_jointBooleanCumulantSeries_mul_jointMomentSeries`,
  `ProbabilityTheory.jointMomentSeries_mul_one_sub_jointBooleanCumulantSeries`,
  `ProbabilityTheory.jointBooleanCumulantSeries_eq_one_sub_invUnit`,
  `ProbabilityTheory.jointMomentSeries_eq_invOneSub_jointBooleanCumulantSeries`: the multivariate
  Boolean functional equation `η^φ = 1 - (M^φ)⁻¹`.
-/

public section

noncomputable section

namespace ProbabilityTheory

open Finset Function TauCeti

/-! ### Multivariate Boolean and Conditionally Free Cumulant Generating Series -/

section MultivariateDefs

variable {R A B ι : Type*} [CommRing R] [Monoid A]

/-- The multivariate *Boolean cumulant generating series* $\eta^\varphi(\mathbf{z})$ of `a : ι → A`
with respect to `φ : A → R`, with zero constant coefficient and the Boolean cumulant
`booleanCumulant φ (a ∘ w.toList.get) univ` as the coefficient of each nonempty word `w`. -/
def jointBooleanCumulantSeries (φ : A → R) (a : ι → A) : WordSeries ι R :=
  WordSeries.mk fun w ↦
    if w.toList.length = 0 then 0 else booleanCumulant φ (a ∘ w.toList.get) univ

/-- Definitional unfolding of `ProbabilityTheory.jointBooleanCumulantSeries`. -/
theorem jointBooleanCumulantSeries_def (φ : A → R) (a : ι → A) :
    jointBooleanCumulantSeries φ a =
      WordSeries.mk fun w ↦
        if w.toList.length = 0 then 0 else booleanCumulant φ (a ∘ w.toList.get) univ := by
  rfl

@[simp]
theorem coeff_jointBooleanCumulantSeries (φ : A → R) (a : ι → A) (w : FreeMonoid ι)
    (hw : w.toList.length ≠ 0) :
    WordSeries.coeff w (jointBooleanCumulantSeries φ a) =
      booleanCumulant φ (a ∘ w.toList.get) univ := by
  simp only [jointBooleanCumulantSeries, WordSeries.coeff_mk, ite_eq_right hw]

@[simp]
theorem constantCoeff_jointBooleanCumulantSeries (φ : A → R) (a : ι → A) :
    WordSeries.constantCoeff (jointBooleanCumulantSeries φ a) = 0 := by
  simp [WordSeries.constantCoeff_apply, jointBooleanCumulantSeries]

/-- Coefficient of `jointBooleanCumulantSeries` on a nonempty tuple `w : Fin n → ι`. -/
theorem coeff_jointBooleanCumulantSeries_ofFn (φ : A → R) (a : ι → A) {n : ℕ} (w : Fin n → ι)
    (hn : n ≠ 0) :
    WordSeries.coeff (FreeMonoid.ofList (List.ofFn w)) (jointBooleanCumulantSeries φ a) =
      booleanCumulant φ (a ∘ w) univ := by
  rw [coeff_jointBooleanCumulantSeries φ a _ (by simpa using hn)]
  have h := booleanCumulant_comp_of_strictMonoOn (s := univ) φ
    ((Fin.castOrderIso (List.length_ofFn (f := w))).strictMono.strictMonoOn _) (a ∘ w)
  rw [image_univ_of_surjective (Fin.castOrderIso (List.length_ofFn (f := w))).surjective] at h
  simpa [Function.comp_def, List.get_ofFn, Fin.castOrderIso_apply, Fin.cast] using h

/-- The multivariate *conditionally free cumulant generating series* $R^{\varphi,\psi}(\mathbf{z})$
of `a : ι → A` with respect to `(φ, ψ)`, with zero constant coefficient and the conditionally free
cumulant `cFreeCumulant φ ψ (a ∘ w.toList.get) univ` as the coefficient of each nonempty word. -/
def jointCFreeCumulantSeries (φ ψ : A → R) (a : ι → A) : WordSeries ι R :=
  WordSeries.mk fun w ↦
    if w.toList.length = 0 then 0 else cFreeCumulant φ ψ (a ∘ w.toList.get) univ

/-- Definitional unfolding of `ProbabilityTheory.jointCFreeCumulantSeries`. -/
theorem jointCFreeCumulantSeries_def (φ ψ : A → R) (a : ι → A) :
    jointCFreeCumulantSeries φ ψ a =
      WordSeries.mk fun w ↦
        if w.toList.length = 0 then 0 else cFreeCumulant φ ψ (a ∘ w.toList.get) univ := by
  rfl

@[simp]
theorem coeff_jointCFreeCumulantSeries (φ ψ : A → R) (a : ι → A) (w : FreeMonoid ι)
    (hw : w.toList.length ≠ 0) :
    WordSeries.coeff w (jointCFreeCumulantSeries φ ψ a) =
      cFreeCumulant φ ψ (a ∘ w.toList.get) univ := by
  simp only [jointCFreeCumulantSeries, WordSeries.coeff_mk, ite_eq_right hw]

@[simp]
theorem constantCoeff_jointCFreeCumulantSeries (φ ψ : A → R) (a : ι → A) :
    WordSeries.constantCoeff (jointCFreeCumulantSeries φ ψ a) = 0 := by
  simp [WordSeries.constantCoeff_apply, jointCFreeCumulantSeries]

/-- Coefficient of `jointCFreeCumulantSeries` on a nonempty tuple `w : Fin n → ι`. -/
theorem coeff_jointCFreeCumulantSeries_ofFn (φ ψ : A → R) (a : ι → A) {n : ℕ} (w : Fin n → ι)
    (hn : n ≠ 0) :
    WordSeries.coeff (FreeMonoid.ofList (List.ofFn w)) (jointCFreeCumulantSeries φ ψ a) =
      cFreeCumulant φ ψ (a ∘ w) univ := by
  rw [coeff_jointCFreeCumulantSeries φ ψ a _ (by simpa using hn)]
  have h := cFreeCumulant_comp_of_strictMonoOn (s := univ) φ ψ
    ((Fin.castOrderIso (List.length_ofFn (f := w))).strictMono.strictMonoOn _) (a ∘ w)
  rw [image_univ_of_surjective (Fin.castOrderIso (List.length_ofFn (f := w))).surjective] at h
  simpa [Function.comp_def, List.get_ofFn, Fin.castOrderIso_apply, Fin.cast] using h

/-- Along the diagonal `φ = ψ`, `jointCFreeCumulantSeries` equals `TauCeti.jointRSeries`. -/
@[simp]
theorem jointCFreeCumulantSeries_self (ψ : A → R) (a : ι → A) :
    jointCFreeCumulantSeries ψ ψ a = jointRSeries ψ a := by
  ext w
  by_cases hw : w.toList.length = 0
  · have hw1 : w = 1 := FreeMonoid.ext (List.length_eq_zero_iff.1 hw)
    subst hw1
    simp only [← WordSeries.constantCoeff_apply, constantCoeff_jointCFreeCumulantSeries,
      constantCoeff_jointRSeries]
  · simp [coeff_jointCFreeCumulantSeries, coeff_jointRSeries, hw]

/-- When `ψ` is multiplicative with `ψ 1 = 1` and vanishes on every `a i`, the conditionally free
cumulant series coincides with the Boolean cumulant series. -/
theorem jointCFreeCumulantSeries_eq_jointBooleanCumulantSeries_of_map_mul (φ ψ : A → R)
    (hψ1 : ψ 1 = 1) (hψmul : ∀ x y, ψ (x * y) = ψ x * ψ y) (a : ι → A)
    (h0 : ∀ i, ψ (a i) = 0) :
    jointCFreeCumulantSeries φ ψ a = jointBooleanCumulantSeries φ a := by
  ext w
  by_cases hw : w.toList.length = 0
  · have hw1 : w = 1 := FreeMonoid.ext (List.length_eq_zero_iff.1 hw)
    subst hw1
    simp only [← WordSeries.constantCoeff_apply, constantCoeff_jointCFreeCumulantSeries,
      constantCoeff_jointBooleanCumulantSeries]
  · rw [coeff_jointCFreeCumulantSeries φ ψ a w hw, coeff_jointBooleanCumulantSeries φ a w hw]
    exact cFreeCumulant_eq_booleanCumulant_of_map_mul φ ψ hψ1 hψmul (a ∘ w.toList.get)
      fun x _ ↦ h0 _

/-- Equal joint moment series yield equal joint Boolean cumulant series. -/
theorem jointBooleanCumulantSeries_congr [Monoid B] {φ : A → R} {ψ : B → R}
    {a : ι → A} {b : ι → B} (h : jointMomentSeries φ a = jointMomentSeries ψ b) :
    jointBooleanCumulantSeries φ a = jointBooleanCumulantSeries ψ b := by
  ext w
  by_cases hw : w.toList.length = 0
  · have hw1 : w = 1 := FreeMonoid.ext (List.length_eq_zero_iff.1 hw)
    subst hw1
    simp only [← WordSeries.constantCoeff_apply, constantCoeff_jointBooleanCumulantSeries]
  · rw [coeff_jointBooleanCumulantSeries φ a w hw, coeff_jointBooleanCumulantSeries ψ b w hw]
    have hne : (univ : Finset (Fin w.toList.length)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hw⟩, mem_univ _⟩
    rw [booleanCumulant_def, booleanCumulant_def, ite_eq_left hne, ite_eq_left hne]
    refine sum_congr rfl fun π _ ↦ congrArg (_ * ·) ?_
    rw [partitionMoment_def, partitionMoment_def]
    refine prod_congr rfl fun C _ ↦ ?_
    have hc := congrArg (WordSeries.coeff (FreeMonoid.ofList (C.sort.map w.toList.get))) h
    simpa only [coeff_jointMomentSeries, List.map_map] using hc

/-- The joint Boolean cumulant series determines all word moments once the empty-word moment is
fixed. -/
theorem jointMomentSeries_eq_of_jointBooleanCumulantSeries_eq [Monoid B] {φ : A → R} {ψ : B → R}
    {a : ι → A} {b : ι → B} (h1 : φ 1 = ψ 1)
    (h : jointBooleanCumulantSeries φ a = jointBooleanCumulantSeries ψ b) :
    jointMomentSeries φ a = jointMomentSeries ψ b := by
  ext w
  rw [coeff_jointMomentSeries, coeff_jointMomentSeries]
  by_cases hw : w.toList.length = 0
  · simpa only [List.length_eq_zero_iff.mp hw, List.map_nil, List.prod_nil] using h1
  · have hc {C : Finset (Fin w.toList.length)} (hC : C.Nonempty) :
        booleanCumulant φ (a ∘ w.toList.get) C = booleanCumulant ψ (b ∘ w.toList.get) C := by
      rw [booleanCumulant_eq_booleanCumulant_comp_orderEmbOfFin φ _ C,
        booleanCumulant_eq_booleanCumulant_comp_orderEmbOfFin ψ _ C]
      have he := congrArg (WordSeries.coeff
        (FreeMonoid.ofList (List.ofFn (w.toList.get ∘ C.orderEmbOfFin rfl)))) h
      simpa only [coeff_jointBooleanCumulantSeries_ofFn _ _ _ hC.card_pos.ne',
        Function.comp_assoc] using he
    rw [← List.ofFn_get w.toList, List.map_ofFn, List.map_ofFn,
      apply_prod_ofFn_eq_sum_prod_booleanCumulant φ hw,
      apply_prod_ofFn_eq_sum_prod_booleanCumulant ψ hw]
    exact sum_congr rfl fun π _ ↦ prod_congr rfl fun C hC ↦ hc (π.nonempty_of_mem_parts hC)

/-- Equal joint moment series for both pairs of functionals yield equal joint conditionally free
cumulant series. -/
theorem jointCFreeCumulantSeries_congr [Monoid B] {φ₁ ψ₁ : A → R} {φ₂ ψ₂ : B → R}
    {a : ι → A} {b : ι → B} (hφ : jointMomentSeries φ₁ a = jointMomentSeries φ₂ b)
    (hψ : jointMomentSeries ψ₁ a = jointMomentSeries ψ₂ b) :
    jointCFreeCumulantSeries φ₁ ψ₁ a = jointCFreeCumulantSeries φ₂ ψ₂ b := by
  have hR := jointRSeries_congr hψ
  ext w
  by_cases hw : w.toList.length = 0
  · have hw1 : w = 1 := FreeMonoid.ext (List.length_eq_zero_iff.1 hw)
    subst hw1
    simp only [← WordSeries.constantCoeff_apply, constantCoeff_jointCFreeCumulantSeries]
  · rw [coeff_jointCFreeCumulantSeries φ₁ ψ₁ a w hw, coeff_jointCFreeCumulantSeries φ₂ ψ₂ b w hw]
    have hne : (univ : Finset (Fin w.toList.length)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hw⟩, mem_univ _⟩
    refine cFreeCumulant_eq_of_forall_apply_prod_eq_sum φ₁ ψ₁ (a ∘ w.toList.get)
      (cFreeCumulant φ₂ ψ₂ (b ∘ w.toList.get)) (fun X _ hX ↦ ?_) hne
    have hm := congrArg (WordSeries.coeff (FreeMonoid.ofList (X.sort.map w.toList.get))) hφ
    simp only [coeff_jointMomentSeries, List.map_map] at hm
    rw [hm, apply_prod_eq_sum_partitionCFreeCumulant φ₂ ψ₂ (b ∘ w.toList.get) hX]
    refine sum_congr rfl fun π _ ↦ ?_
    rw [partitionCFreeCumulant_def]
    refine congrArg (_ * ·) (prod_congr rfl fun C hC ↦ ?_)
    have hCne := π.val.nonempty_of_mem_parts (π.val.innerBlocks_subset_parts hC)
    rw [freeCumulant_eq_freeCumulant_comp_orderEmbOfFin ψ₁ _ C,
      freeCumulant_eq_freeCumulant_comp_orderEmbOfFin ψ₂ _ C]
    have hrc := congrArg (WordSeries.coeff
      (FreeMonoid.ofList (List.ofFn (w.toList.get ∘ C.orderEmbOfFin rfl)))) hR
    simpa only [coeff_jointRSeries_ofFn _ _ _ hCne.card_pos.ne', Function.comp_assoc] using hrc.symm

/-- Given equal conditioning moment series and equal empty-word primary moments, equal joint
conditionally free cumulant series imply equal primary joint moment series. -/
theorem jointMomentSeries_eq_of_jointCFreeCumulantSeries_eq [Monoid B] {φ₁ ψ₁ : A → R}
    {φ₂ ψ₂ : B → R} {a : ι → A} {b : ι → B} (h1 : φ₁ 1 = φ₂ 1)
    (hψ : jointMomentSeries ψ₁ a = jointMomentSeries ψ₂ b)
    (h : jointCFreeCumulantSeries φ₁ ψ₁ a = jointCFreeCumulantSeries φ₂ ψ₂ b) :
    jointMomentSeries φ₁ a = jointMomentSeries φ₂ b := by
  have hR := jointRSeries_congr hψ
  ext w
  rw [coeff_jointMomentSeries, coeff_jointMomentSeries]
  by_cases hw : w.toList.length = 0
  · simpa only [List.length_eq_zero_iff.mp hw, List.map_nil, List.prod_nil] using h1
  · have hcf {C : Finset (Fin w.toList.length)} (hC : C.Nonempty) :
        cFreeCumulant φ₁ ψ₁ (a ∘ w.toList.get) C = cFreeCumulant φ₂ ψ₂ (b ∘ w.toList.get) C := by
      rw [cFreeCumulant_eq_cFreeCumulant_comp_orderEmbOfFin φ₁ ψ₁ _ C,
        cFreeCumulant_eq_cFreeCumulant_comp_orderEmbOfFin φ₂ ψ₂ _ C]
      have he := congrArg (WordSeries.coeff
        (FreeMonoid.ofList (List.ofFn (w.toList.get ∘ C.orderEmbOfFin rfl)))) h
      simpa only [coeff_jointCFreeCumulantSeries_ofFn _ _ _ _ hC.card_pos.ne',
        Function.comp_assoc] using he
    have hfr {C : Finset (Fin w.toList.length)} (hC : C.Nonempty) :
        freeCumulant ψ₁ (a ∘ w.toList.get) C = freeCumulant ψ₂ (b ∘ w.toList.get) C := by
      rw [freeCumulant_eq_freeCumulant_comp_orderEmbOfFin ψ₁ _ C,
        freeCumulant_eq_freeCumulant_comp_orderEmbOfFin ψ₂ _ C]
      have he := congrArg (WordSeries.coeff
        (FreeMonoid.ofList (List.ofFn (w.toList.get ∘ C.orderEmbOfFin rfl)))) hR
      simpa only [coeff_jointRSeries_ofFn _ _ _ hC.card_pos.ne', Function.comp_assoc] using he
    rw [← List.ofFn_get w.toList, List.map_ofFn, List.map_ofFn,
      apply_prod_ofFn_eq_sum_partitionCFreeCumulant φ₁ ψ₁ hw,
      apply_prod_ofFn_eq_sum_partitionCFreeCumulant φ₂ ψ₂ hw]
    refine sum_congr rfl fun π _ ↦ ?_
    rw [partitionCFreeCumulant_def, partitionCFreeCumulant_def]
    exact congrArg₂ (· * ·)
      (prod_congr rfl fun C hC ↦ hcf (π.val.nonempty_of_mem_parts
          (π.val.outerBlocks_subset_parts hC)))
      (prod_congr rfl fun C hC ↦ hfr (π.val.nonempty_of_mem_parts
          (π.val.innerBlocks_subset_parts hC)))

end MultivariateDefs

/-! ### Multivariate Boolean Functional Equation -/

section BooleanFunctionalEq

variable {R A ι : Type*} [CommRing R] [Monoid A]

private lemma sort_filter_gt_fin {n : ℕ} (j : Fin n) :
    ((univ : Finset (Fin n)).filter (j < ·)).sort =
      List.ofFn fun t : Fin (n - (j.val + 1)) ↦ (⟨j.val + 1 + t.val, by omega⟩ : Fin n) := by
  refine List.SortedLT.eq_of_mem_iff (sortedLT_sort _) ?_ fun x ↦ ?_
  · rw [List.sortedLT_iff_pairwise, List.pairwise_ofFn]
    intro a b hab; change j.val + 1 + a.val < j.val + 1 + b.val; omega
  · simp only [mem_sort, mem_filter, mem_univ, true_and, List.mem_ofFn]
    refine ⟨fun hx ↦ ⟨⟨x.val - (j.val + 1), by omega⟩, Fin.ext (by dsimp; omega)⟩, ?_⟩
    rintro ⟨t, rfl⟩; change j.val < j.val + 1 + t.val; omega

private lemma map_sort_filter_gt_eq_drop (l : List ι) (j : Fin l.length) :
    ((univ : Finset (Fin l.length)).filter (j < ·)).sort.map l.get = l.drop (j.val + 1) := by
  rw [sort_filter_gt_fin, List.map_ofFn]
  exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp

private lemma sum_interval_of_eq_empty {α M : Type*} [LinearOrder α] [CommSemiring M]
    {s : Finset α} (hs : s = ∅)
    (f : {σ : Finpartition s // σ.IsIntervalPartition} → M) :
    ∑ σ : {σ : Finpartition s // σ.IsIntervalPartition}, f σ =
      f ⟨⊥, Finpartition.isIntervalPartition_bot _⟩ := by
  subst hs
  refine Finset.sum_eq_single_of_mem
    (⟨⊥, Finpartition.isIntervalPartition_bot _⟩ : {σ : Finpartition ∅ // σ.IsIntervalPartition})
    (mem_univ _) fun σ _ hne ↦ absurd ?_ hne
  apply Subtype.ext; apply Finpartition.ext
  rw [Finpartition.parts_eq_empty_iff.2 rfl, Finpartition.parts_eq_empty_iff.2 rfl]

private lemma isIntervalPartition_restrict_of_le {α : Type*} [LinearOrder α]
    {s t : Finset α} {π : Finpartition s} (hπ : π.IsIntervalPartition) (hts : t ≤ s) :
    (π.restrict hts).IsIntervalPartition := by
  rw [Finpartition.isIntervalPartition_iff] at hπ ⊢
  intro B hB a ha b hb c hc hab hbc haB hcB
  simp only [Finpartition.parts_restrict, mem_erase, mem_image] at hB
  obtain ⟨-, C, hC, rfl⟩ := hB
  rw [mem_inter] at haB hcB ⊢
  exact ⟨hπ C hC a (hts ha) b (hts hb) c (hts hc) hab hbc haB.1 hcB.1, hb⟩

private lemma isIntervalPartition_extend_initial {α : Type*} [LinearOrder α] {s : Finset α}
    (j : α) {σ : Finpartition (s.filter (j < ·))} (hσ : σ.IsIntervalPartition)
    (hL : (s.filter (· ≤ j)).Nonempty) :
    (σ.extend hL.ne_empty (disjoint_left.2 fun x hx₁ hx₂ ↦
        not_lt_of_ge (mem_filter.1 hx₂).2 (mem_filter.1 hx₁).2)
      (by ext x; simp only [mem_union, mem_filter]; constructor
          · rintro (h | h) <;> exact h.1
          · intro hx; rcases le_or_gt x j with h | h <;>
              [exact Or.inr ⟨hx, h⟩; exact Or.inl ⟨hx, h⟩])).IsIntervalPartition := by
  rw [Finpartition.isIntervalPartition_iff] at hσ ⊢
  intro B hB a ha b hb c hc hab hbc haB hcB
  rw [Finpartition.extend_parts, mem_insert] at hB
  rcases hB with rfl | hB
  · exact mem_filter.2 ⟨hb, hbc.trans (mem_filter.1 hcB).2⟩
  · have ha' : a ∈ s.filter (j < ·) := σ.le hB haB
    have hc' : c ∈ s.filter (j < ·) := σ.le hB hcB
    exact hσ B hB a ha' b (mem_filter.2 ⟨hb, (mem_filter.1 ha').2.trans_le hab⟩)
      c hc' hab hbc haB hcB

private lemma sigma_interval_ext {n : ℕ} {j₁ j₂ : Fin n} (hj : j₁ = j₂)
    {σ₁ : {σ : Finpartition ((univ : Finset (Fin n)).filter (j₁ < ·)) // σ.IsIntervalPartition}}
    {σ₂ : {σ : Finpartition ((univ : Finset (Fin n)).filter (j₂ < ·)) // σ.IsIntervalPartition}}
    (hσ : σ₁.val.parts = σ₂.val.parts) :
    (⟨j₁, σ₁⟩ : Σ j : Fin n, {σ : Finpartition ((univ : Finset (Fin n)).filter (j < ·)) //
      σ.IsIntervalPartition}) = ⟨j₂, σ₂⟩ := by
  subst hj; congr 1; exact Subtype.ext (Finpartition.ext (by rw [hσ]))

private lemma sum_interval_first_block {n : ℕ} (hn : n ≠ 0) {M : Type*} [CommSemiring M]
    (F : Finset (Fin n) → M) :
    ∑ π : {π : Finpartition (univ : Finset (Fin n)) // π.IsIntervalPartition},
        ∏ B ∈ π.val.parts, F B =
      ∑ j : Fin n, F ((univ : Finset (Fin n)).filter (· ≤ j)) *
        ∑ σ : {σ : Finpartition ((univ : Finset (Fin n)).filter (j < ·)) //
            σ.IsIntervalPartition}, ∏ B ∈ σ.val.parts, F B := by
  let z : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  have hz_min : ∀ x : Fin n, z ≤ x := fun x ↦ Nat.zero_le x.val
  have hdisj : ∀ j : Fin n, Disjoint ((univ : Finset (Fin n)).filter (j < ·))
      ((univ : Finset (Fin n)).filter (· ≤ j)) := fun j ↦
    disjoint_left.2 fun x hx₁ hx₂ ↦ not_lt_of_ge (mem_filter.1 hx₂).2 (mem_filter.1 hx₁).2
  have hsup : ∀ j : Fin n, ((univ : Finset (Fin n)).filter (j < ·)) ⊔
      ((univ : Finset (Fin n)).filter (· ≤ j)) = univ := fun j ↦ by
    ext x; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; exact lt_or_ge j x
  let e : {π : Finpartition (univ : Finset (Fin n)) // π.IsIntervalPartition} ≃
      Σ j : Fin n, {σ : Finpartition ((univ : Finset (Fin n)).filter (j < ·)) //
        σ.IsIntervalPartition} :=
    { toFun := fun π ↦
        let B₀ := π.val.part z
        let hB₀ : B₀.Nonempty := ⟨z, π.val.mem_part (mem_univ z)⟩
        ⟨B₀.max' hB₀, ⟨π.val.restrict
            (subset_univ _), isIntervalPartition_restrict_of_le π.property _⟩⟩
      invFun := fun p ↦
        let hL : ((univ : Finset (Fin n)).filter (· ≤ p.1)).Nonempty :=
          ⟨z, mem_filter.2 ⟨mem_univ z, hz_min p.1⟩⟩
        ⟨p.2.val.extend hL.ne_empty (hdisj p.1) (hsup p.1),
          isIntervalPartition_extend_initial p.1 p.2.property hL⟩
      left_inv := fun π ↦ by
        apply Subtype.ext; ext B
        set B₀ := π.val.part z
        have hB₀ : B₀.Nonempty := ⟨z, π.val.mem_part (mem_univ z)⟩
        set j := B₀.max' hB₀
        have hB₀_eq : B₀ = (univ : Finset (Fin n)).filter (· ≤ j) := by
          ext x; simp only [mem_filter, mem_univ, true_and]
          exact ⟨fun hx ↦ B₀.le_max' x hx, fun hxj ↦
            (Finpartition.isIntervalPartition_iff π.val).1 π.property B₀ (π.val.part_mem.2
                (mem_univ z))
              z (mem_univ z) x (mem_univ x) j (mem_univ j) (hz_min x) hxj
              (π.val.mem_part (mem_univ z)) (B₀.max'_mem hB₀)⟩
        rw [Finpartition.extend_parts, mem_insert, Finpartition.parts_restrict, mem_erase,
          mem_image]
        constructor
        · rintro (rfl | ⟨hBne, C, hC, rfl⟩)
          · exact hB₀_eq ▸ π.val.part_mem.2 (mem_univ z)
          · have hCne : C ≠ B₀ := fun hEq ↦ hBne <| by
              rw [hEq, hB₀_eq]; ext x
              simp only [mem_inter, mem_filter, mem_univ, true_and, bot_eq_empty, notMem_empty,
                iff_false, not_and]
              exact fun hle hgt ↦ not_lt_of_ge hle hgt
            rwa [inter_eq_left.2 fun x hxC ↦ mem_filter.2 ⟨mem_univ x, by
              by_contra hle; push Not at hle
              exact hCne (π.val.eq_of_mem_parts hC (π.val.part_mem.2 (mem_univ z)) hxC
                (hB₀_eq.symm ▸ mem_filter.2 ⟨mem_univ x, hle⟩))⟩]
        · intro hB; by_cases hBB₀ : B = B₀
          · exact Or.inl (hBB₀.trans hB₀_eq)
          · refine Or.inr ⟨(π.val.nonempty_of_mem_parts hB).ne_empty, B, hB,
              inter_eq_left.2 fun x hxB ↦ mem_filter.2 ⟨mem_univ x, by
                by_contra hle; push Not at hle
                exact hBB₀ (π.val.eq_of_mem_parts hB (π.val.part_mem.2 (mem_univ z)) hxB
                  (hB₀_eq.symm ▸ mem_filter.2 ⟨mem_univ x, hle⟩))⟩⟩
      right_inv := fun ⟨j, σ⟩ ↦ by
        dsimp only
        have hL : ((univ : Finset (Fin n)).filter (· ≤ j)).Nonempty :=
          ⟨z, mem_filter.2 ⟨mem_univ z, hz_min j⟩⟩
        set P := σ.val.extend hL.ne_empty (hdisj j) (hsup j)
        have hLmem : (univ : Finset (Fin n)).filter (· ≤ j) ∈ P.parts := by
          rw [show P.parts = insert ((univ : Finset (Fin n)).filter (· ≤ j)) σ.val.parts from
            Finpartition.extend_parts _ _ _ _]
          exact mem_insert_self _ _
        have hpartz : P.part z = (univ : Finset (Fin n)).filter (· ≤ j) :=
          P.part_eq_of_mem hLmem (mem_filter.2 ⟨mem_univ z, hz_min j⟩)
        have hmax : (P.part z).max' ⟨z, P.mem_part (mem_univ z)⟩ = j := by
          refine le_antisymm ?_ ?_
          · refine Finset.max'_le (P.part z) _ j fun x hx ↦ ?_
            have hx' : x ∈ (univ : Finset (Fin n)).filter (· ≤ j) := hpartz ▸ hx
            exact (mem_filter.1 hx').2
          · refine Finset.le_max' (P.part z) j ?_
            rw [hpartz]; exact mem_filter.2 ⟨mem_univ j, le_rfl⟩
        refine sigma_interval_ext hmax ?_
        ext B; rw [Finpartition.parts_restrict, mem_erase, mem_image]
        constructor
        · rintro ⟨hBne, C, hC, rfl⟩
          rw [Finpartition.extend_parts, mem_insert] at hC
          rcases hC with rfl | hC
          · exfalso; apply hBne; ext x
            simp only [mem_inter, mem_filter, mem_univ, true_and, bot_eq_empty, notMem_empty,
              iff_false, not_and]
            exact fun hle hgt ↦ not_lt_of_ge hle (hmax ▸ hgt)
          · rwa [inter_eq_left.2 fun x hx ↦ mem_filter.2 ⟨mem_univ x,
              hmax ▸ (mem_filter.1 (σ.val.le hC hx)).2⟩]
        · intro hB
          refine ⟨(σ.val.nonempty_of_mem_parts hB).ne_empty, B,
            by rw [Finpartition.extend_parts]; exact mem_insert_of_mem hB,
            inter_eq_left.2 fun x hx ↦ mem_filter.2 ⟨mem_univ x,
              hmax ▸ (mem_filter.1 (σ.val.le hB hx)).2⟩⟩ }
  rw [← Fintype.sum_equiv e.symm _ _ (fun _ ↦ rfl), Fintype.sum_sigma]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun σ _ ↦ ?_
  have hparts : (e.symm ⟨j, σ⟩).val.parts =
      insert ((univ : Finset (Fin n)).filter (· ≤ j)) σ.val.parts := by
    simp only [e, Equiv.coe_fn_symm_mk, Finpartition.extend_parts]
  rw [hparts, prod_insert]
  intro hmem
  have h0 := σ.val.le hmem (mem_filter.2 ⟨mem_univ z, hz_min j⟩)
  exact not_lt_of_ge (hz_min j) (mem_filter.1 h0).2

/-- *Boolean moment–cumulant series recurrence*: for normalized `φ`,
`jointMomentSeries φ a = 1 + jointBooleanCumulantSeries φ a * jointMomentSeries φ a`. -/
theorem jointMomentSeries_eq_one_add_jointBooleanCumulantSeries_mul (φ : A → R) (hφ : φ 1 = 1)
    (a : ι → A) :
    jointMomentSeries φ a =
      1 + jointBooleanCumulantSeries φ a * jointMomentSeries φ a := by
  ext w
  rw [WordSeries.coeff_add, WordSeries.coeff_mul, FreeMonoid.sum_mulAntidiagonal]
  by_cases hw : w.toList.length = 0
  · have hw1 : w = 1 := FreeMonoid.ext (List.length_eq_zero_iff.1 hw)
    subst hw1
    simp [hφ, ← WordSeries.constantCoeff_apply]
  · have hw1 : w ≠ 1 := fun h ↦ hw (by simp [h])
    classical
    rw [WordSeries.coeff_one, ite_eq_right hw1, zero_add,
      Finset.sum_range_succ', List.take_zero, FreeMonoid.ofList_nil,
      ← WordSeries.constantCoeff_apply, constantCoeff_jointBooleanCumulantSeries, zero_mul,
      add_zero, ← Fin.sum_univ_eq_sum_range, coeff_jointMomentSeries,
      show φ (w.toList.map a).prod = φ (List.ofFn (a ∘ w.toList.get)).prod by
        rw [← List.map_ofFn, List.ofFn_get],
      apply_prod_ofFn_eq_sum_prod_booleanCumulant φ hw,
      sum_subtype _ (p := fun π : Finpartition (univ : Finset (Fin w.toList.length)) ↦
        π.IsIntervalPartition) (fun π ↦ by rw [mem_filter, and_iff_right (mem_univ π)]),
      sum_interval_first_block hw]
    refine sum_congr rfl fun j _ ↦ congrArg₂ (· * ·) ?_ ?_
    · have htake : (FreeMonoid.ofList (w.toList.take (j.val + 1))).toList.length = j.val + 1 := by
        simp
      have htake' : (w.toList.take (j.val + 1)).length = j.val + 1 := by simp
      rw [coeff_jointBooleanCumulantSeries _ _ _ (by rw [htake]; omega)]
      let e : Fin (FreeMonoid.ofList (w.toList.take (j.val + 1))).toList.length →
          Fin w.toList.length := fun t ↦ ⟨t.val, by have := t.isLt; omega⟩
      have he : StrictMono e := fun _ _ h ↦ h
      have himg : univ.image e = (univ : Finset (Fin w.toList.length)).filter (· ≤ j) := by
        ext x; simp only [mem_image, mem_univ, true_and, mem_filter]
        exact ⟨by rintro ⟨t, rfl⟩; change t.val ≤ j.val; have := t.isLt; omega,
          fun hx ↦ ⟨⟨x.val, by change x.val ≤ j.val at hx; omega⟩, Fin.ext rfl⟩⟩
      have hcomp : (a ∘ w.toList.get) ∘ e =
          a ∘ (FreeMonoid.ofList (w.toList.take (j.val + 1))).toList.get := by
        funext t; simp [e, List.get_eq_getElem]
      rw [← himg, ← booleanCumulant_comp_of_strictMonoOn φ (he.strictMonoOn _), hcomp]
    · have hdrop : ((univ : Finset (Fin w.toList.length)).filter (j < ·)).sort.map
          (a ∘ w.toList.get) =
          (FreeMonoid.ofList (w.toList.drop (j.val + 1))).toList.map a := by
        rw [← List.map_map, map_sort_filter_gt_eq_drop]
      rw [coeff_jointMomentSeries, ← hdrop]
      rcases ((univ : Finset (Fin w.toList.length)).filter (j < ·)).eq_empty_or_nonempty
        with hU | hU
      · rw [sum_interval_of_eq_empty hU, hU, sort_empty, List.map_nil, List.prod_nil, hφ]
        simp
      · rw [apply_prod_eq_sum_prod_booleanCumulant φ (a ∘ w.toList.get) hU,
          sum_subtype _ (p := fun σ : Finpartition _ ↦ σ.IsIntervalPartition)
            (fun σ ↦ by rw [mem_filter, and_iff_right (mem_univ σ)])]

/-- *Left Boolean functional equation*: `(1 - η^φ) * M^φ = 1` for normalized `φ`. -/
theorem one_sub_jointBooleanCumulantSeries_mul_jointMomentSeries (φ : A → R) (hφ : φ 1 = 1)
    (a : ι → A) :
    (1 - jointBooleanCumulantSeries φ a) * jointMomentSeries φ a = 1 := by
  rw [sub_mul, one_mul, sub_eq_iff_eq_add]
  exact jointMomentSeries_eq_one_add_jointBooleanCumulantSeries_mul φ hφ a

/-- *Explicit Boolean inversion formula*: `η^φ = 1 - (M^φ)⁻¹` for normalized `φ`. -/
theorem jointBooleanCumulantSeries_eq_one_sub_invUnit (φ : A → R) (hφ : φ 1 = 1) (a : ι → A) :
    jointBooleanCumulantSeries φ a = 1 - WordSeries.invUnit (jointMomentSeries φ a) := by
  have hM : WordSeries.constantCoeff (jointMomentSeries φ a) = 1 := by simp [hφ]
  have h := congrArg (· * WordSeries.invUnit (jointMomentSeries φ a))
    (one_sub_jointBooleanCumulantSeries_mul_jointMomentSeries φ hφ a)
  rw [mul_assoc, WordSeries.mul_invUnit hM, mul_one, one_mul] at h
  exact eq_sub_of_add_eq (sub_eq_iff_eq_add'.1 h).symm

/-- *Right Boolean functional equation*: `M^φ * (1 - η^φ) = 1` for normalized `φ`. -/
theorem jointMomentSeries_mul_one_sub_jointBooleanCumulantSeries (φ : A → R) (hφ : φ 1 = 1)
    (a : ι → A) :
    jointMomentSeries φ a * (1 - jointBooleanCumulantSeries φ a) = 1 := by
  have hM : WordSeries.constantCoeff (jointMomentSeries φ a) = 1 := by simp [hφ]
  rw [jointBooleanCumulantSeries_eq_one_sub_invUnit φ hφ a, sub_sub_cancel]
  exact WordSeries.mul_invUnit hM

/-- *Moment series from Boolean cumulant series*: `M^φ = (1 - η^φ)⁻¹` for normalized `φ`. -/
theorem jointMomentSeries_eq_invOneSub_jointBooleanCumulantSeries (φ : A → R) (hφ : φ 1 = 1)
    (a : ι → A) :
    jointMomentSeries φ a = WordSeries.invOneSub (jointBooleanCumulantSeries φ a) := by
  have h := congrArg (WordSeries.invOneSub (jointBooleanCumulantSeries φ a) * ·)
    (one_sub_jointBooleanCumulantSeries_mul_jointMomentSeries φ hφ a)
  rw [← mul_assoc, WordSeries.invOneSub_mul_one_sub (constantCoeff_jointBooleanCumulantSeries φ a),
    one_mul, mul_one] at h
  exact h

end BooleanFunctionalEq

end ProbabilityTheory
