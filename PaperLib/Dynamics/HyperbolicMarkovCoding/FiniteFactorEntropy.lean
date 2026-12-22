module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import Mathlib.MeasureTheory.Measure.Regular

import Mathlib.Algebra.BigOperators.Field
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Kolmogorov–Sinai Entropy Preservation Under Uniformly Finite-to-One Continuous Factors

Invariance of Kolmogorov–Sinai metric entropy under almost-everywhere equality of transformations,
restriction to full-measure measurable invariant subtypes, and uniformly finite-to-one continuous
factor maps on inner-regular probability spaces.

## Main declarations
- `Dynamics.kolmogorovSinaiEntropy_congr_ae`
- `Dynamics.kolmogorovSinaiEntropy_restrict_subtype`
- `Dynamics.kolmogorovSinaiEntropy_eq_of_finiteToOne_factor`
- `Dynamics.kolmogorovSinaiEntropy_eq_of_finiteToOne_factor_on`
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Dynamics

section PartitionEntropyHelpers

private lemma sum_erase_empty_image_local {α β M : Type*} [AddCommMonoid M]
    (s : Finset α) (φ : α → Set β) (hdisj : Set.PairwiseDisjoint (s : Set α) φ)
    (g : Set β → M) (hg : g ∅ = 0) :
    ∑ B ∈ (s.image φ).erase ∅, g B = ∑ a ∈ s, g (φ a) := by
  classical
  have heq : (s.image φ).erase ∅ = (s.filter fun a ↦ φ a ≠ ∅).image φ := by
    ext B
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨hB, a, ha, h⟩ ↦ ⟨a, ⟨ha, h ▸ hB⟩, h⟩,
      fun ⟨a, ⟨ha, hne⟩, h⟩ ↦ ⟨h ▸ hne, a, ha, h⟩⟩
  have hinj : Set.InjOn φ ↑(s.filter fun a ↦ φ a ≠ ∅) := fun a₁ h₁ a₂ h₂ h12 ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    by_contra hne
    have hd : Disjoint (φ a₁) (φ a₂) := hdisj h₁.1 h₂.1 hne
    exact h₁.2 (Set.bot_eq_empty ▸ disjoint_self.mp (h12 ▸ hd))
  rw [heq, Finset.sum_image hinj,
    ← Finset.sum_filter_add_sum_filter_not s (fun a ↦ φ a ≠ ∅),
    Finset.sum_eq_zero (s := s.filter fun a ↦ ¬φ a ≠ ∅) fun a ha ↦ by
      rw [Classical.not_not.mp (Finset.mem_filter.mp ha).2, hg],
    add_zero]

private lemma sum_parts_inf_local {X M : Type*} [AddCommMonoid M]
    (P Q : Finpartition (Set.univ : Set X)) (g : Set X → M) (hg : g ∅ = 0) :
    ∑ C ∈ (P ⊓ Q).parts, g C = ∑ A ∈ P.parts, ∑ B ∈ Q.parts, g (A ∩ B) := by
  rw [Finpartition.parts_inf, Set.bot_eq_empty,
    sum_erase_empty_image_local (P.parts ×ˢ Q.parts) (fun bc ↦ bc.1 ∩ bc.2)
      (fun bc₁ h₁ bc₂ h₂ hne ↦ by
        rcases ne_or_eq bc₁.1 bc₂.1 with h1 | h1
        · exact (P.disjoint (Finset.mem_product.mp h₁).1 (Finset.mem_product.mp h₂).1 h1).mono
            Set.inter_subset_left Set.inter_subset_left
        · exact (Q.disjoint (Finset.mem_product.mp h₁).2 (Finset.mem_product.mp h₂).2
            fun h2 ↦ hne (Prod.ext h1 h2)).mono Set.inter_subset_right Set.inter_subset_right)
      g hg,
    ← Finset.sum_product']

private lemma sum_measureReal_inter_parts_local {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {P : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) {B : Set X} (hB : MeasurableSet B) :
    ∑ A ∈ P.parts, μ.real (A ∩ B) = μ.real B := by
  have hsup : (⋃ A ∈ P.parts, A) = Set.univ := by
    simpa [Finset.sup_id_set_eq_sUnion] using P.sup_parts
  have hunion : (⋃ A ∈ P.parts, A ∩ B) = B :=
    Set.Subset.antisymm (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right) fun x hxB ↦
      let ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
      Set.mem_iUnion₂.mpr ⟨A, hA, hxA, hxB⟩
  conv_rhs => rw [← hunion]
  exact (measureReal_biUnion_finset (μ := μ) (f := fun A ↦ A ∩ B)
    (fun _ h₁ _ h₂ hne ↦ (P.disjoint h₁ h₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
    (fun A hA ↦ (hP A hA).inter hB)).symm

private lemma condPartitionEntropy_eq_sum_fiber {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {P Q : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hQ : ∀ B ∈ Q.parts, MeasurableSet B) :
    condPartitionEntropy μ P Q =
      ∑ B ∈ Q.parts, μ.real B * ∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ B) / μ.real B) := by
  rw [condPartitionEntropy_def, partitionEntropy_def, partitionEntropy_def,
    sum_parts_inf_local P Q _ (by simp), Finset.sum_comm]
  have hterm (B : Set X) (hB : B ∈ Q.parts) :
      ∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ B)) =
        Real.negMulLog (μ.real B) +
          μ.real B * ∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ B) / μ.real B) := by
    by_cases hB0 : μ.real B = 0
    · have hAB0 (A : Set X) : μ.real (A ∩ B) = 0 := le_antisymm
        ((measureReal_mono (μ := μ) Set.inter_subset_right).trans_eq hB0) measureReal_nonneg
      rw [Finset.sum_eq_zero fun A _ ↦ by rw [hAB0 A, Real.negMulLog_zero], hB0,
        Real.negMulLog_zero, zero_add, zero_mul]
    · have hexp (A : Set X) (_ : A ∈ P.parts) :
          Real.negMulLog (μ.real (A ∩ B)) =
            (μ.real (A ∩ B) / μ.real B) * Real.negMulLog (μ.real B) +
              μ.real B * Real.negMulLog (μ.real (A ∩ B) / μ.real B) := by
        conv_lhs =>
          rw [show μ.real (A ∩ B) = μ.real B * (μ.real (A ∩ B) / μ.real B) from
            (mul_div_cancel₀ _ hB0).symm]
        exact Real.negMulLog_mul _ _
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
        sum_measureReal_inter_parts_local hP (hQ B hB), div_self hB0, one_mul, Finset.mul_sum]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, add_sub_cancel_left]

private lemma sum_negMulLog_div_le_log_card {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {P : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) {B : Set X} (hB : MeasurableSet B)
    (S : Finset (Set X)) (hSP : S ⊆ P.parts) (hS_ne : S.Nonempty)
    (hzero : ∀ A ∈ P.parts, A ∉ S → μ.real (A ∩ B) = 0) :
    μ.real B * ∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ B) / μ.real B) ≤
      μ.real B * Real.log S.card := by
  by_cases hB0 : μ.real B = 0
  · simp [hB0]
  · refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    have hsum_eq :
        ∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ B) / μ.real B) =
          ∑ A ∈ S, Real.negMulLog (μ.real (A ∩ B) / μ.real B) :=
      (Finset.sum_subset hSP fun A hAP hAS ↦ by simp [hzero A hAP hAS]).symm
    have hsum1 : ∑ A ∈ S, μ.real (A ∩ B) / μ.real B = 1 := by
      rw [← Finset.sum_div,
        Finset.sum_subset hSP fun A hAP hAS ↦ hzero A hAP hAS,
        sum_measureReal_inter_parts_local hP hB, div_self hB0]
    have hcard_pos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
    have hj := Real.concaveOn_negMulLog.le_map_sum (t := S)
      (w := fun _ ↦ (S.card : ℝ)⁻¹)
      (p := fun A ↦ μ.real (A ∩ B) / μ.real B)
      (fun _ _ ↦ inv_nonneg.mpr hcard_pos.le)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne'])
      (fun _ _ ↦ Set.mem_Ici.mpr (div_nonneg measureReal_nonneg measureReal_nonneg))
    simp only [smul_eq_mul, ← Finset.mul_sum, hsum1, mul_one] at hj
    rw [Real.negMulLog, Real.log_inv, mul_neg, neg_mul, neg_neg] at hj
    rw [hsum_eq]
    exact (mul_le_mul_iff_of_pos_left (inv_pos.mpr hcard_pos)).mp hj

private lemma dynamicalRefinement_iterate_mul_local {X : Type*}
    (P : Finpartition (Set.univ : Set X)) (T : X → X) (k n : ℕ) :
    (P.dynamicalRefinement T k).dynamicalRefinement (T^[k]) n =
      P.dynamicalRefinement T (n * k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finpartition.dynamicalRefinement_succ, ih, ← Finpartition.dynamicalRefinement_add,
      Nat.succ_mul, Nat.add_comm]

private lemma dynamicalPartitionEntropy_iterate_refinement {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    {k : ℕ} (hk : 1 ≤ k) :
    dynamicalPartitionEntropy (T^[k]) μ (P.dynamicalRefinement T k) =
      (k : ℝ) * dynamicalPartitionEntropy T μ P := by
  have hk_pos : 0 < k := hk
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  have hmul_top : Tendsto (fun n : ℕ ↦ n * k) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_right n hk_pos) tendsto_id
  refine tendsto_nhds_unique ((hT.iterate k).tendsto_partitionEntropy_div
    fun _ ↦ P.measurableSet_of_mem_dynamicalRefinement hP hT.measurable k)
    ((((hT.tendsto_partitionEntropy_div hP).comp hmul_top).const_mul (k : ℝ)).congr'
      ((eventually_ge_atTop 1).mono fun n _ ↦ ?_))
  dsimp only [Function.comp_apply]
  rw [dynamicalRefinement_iterate_mul_local P T k n, Nat.cast_mul, ← div_div,
    mul_div_cancel₀ _ hk_ne]

end PartitionEntropyHelpers

section AeAndSubtypeInvariance

private lemma iterate_ae_eq_of_ae_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T₁ T₂ : X → X} (hT₁ : MeasurePreserving T₁ μ μ) (hae : T₁ =ᵐ[μ] T₂) :
    ∀ k : ℕ, T₁^[k] =ᵐ[μ] T₂^[k]
  | 0 => Eventually.of_forall fun _ ↦ rfl
  | k + 1 => by
    have hcomp : (fun x ↦ T₁ (T₁^[k] x)) =ᵐ[μ] (fun x ↦ T₂ (T₁^[k] x)) :=
      (hT₁.iterate k).quasiMeasurePreserving.ae_eq_comp hae
    have hprev := iterate_ae_eq_of_ae_eq hT₁ hae k
    refine (hprev.and hcomp).mono fun x ⟨hx1, hx2⟩ ↦ ?_
    dsimp only at hx2
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hx2, hx1]

private lemma partitionEntropy_dynamicalRefinement_congr_ae {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {T₁ T₂ : X → X} (hT₁ : MeasurePreserving T₁ μ μ) (hae : T₁ =ᵐ[μ] T₂)
    (P : Finpartition (Set.univ : Set X)) (n : ℕ) :
    partitionEntropy μ (P.dynamicalRefinement T₁ n) =
      partitionEntropy μ (P.dynamicalRefinement T₂ n) := by
  classical
  let S : Set X := {x : X | ∀ j < n, T₁^[j] x = T₂^[j] x}
  have hS : ∀ᵐ x ∂μ, x ∈ S :=
    (eventually_all.mpr fun j : Fin n ↦ iterate_ae_eq_of_ae_eq hT₁ hae j.val).mono fun _ hx j hj ↦
      hx ⟨j, hj⟩
  have hinter (A : Set X) : μ.real (A ∩ S) = μ.real A := by
    have hcompl : μ Sᶜ = 0 := ae_iff.mp hS
    have hle : μ A ≤ μ (A ∩ S) := calc
      μ A ≤ μ (A ∩ S ∪ Sᶜ) := measure_mono fun x hx ↦
        if hxS : x ∈ S then Or.inl ⟨hx, hxS⟩ else Or.inr hxS
      _ ≤ μ (A ∩ S) + μ Sᶜ := measure_union_le _ _
      _ = μ (A ∩ S) := by rw [hcompl, add_zero]
    rw [Measure.real, Measure.real, le_antisymm (measure_mono Set.inter_subset_left) hle]
  let Q₁ := P.dynamicalRefinement T₁ n
  let Q₂ := P.dynamicalRefinement T₂ n
  have hmatch : ∀ k : ℕ, k ≤ n →
      (∀ B₁ ∈ (P.dynamicalRefinement T₁ k).parts,
        (B₁ ∩ S).Nonempty → ∃ B₂ ∈ (P.dynamicalRefinement T₂ k).parts, B₁ ∩ S = B₂ ∩ S) ∧
      (∀ B₂ ∈ (P.dynamicalRefinement T₂ k).parts,
        (B₂ ∩ S).Nonempty → ∃ B₁ ∈ (P.dynamicalRefinement T₁ k).parts, B₂ ∩ S = B₁ ∩ S) := by
    intro k hk
    induction k with
    | zero =>
      simp only [Finpartition.dynamicalRefinement_zero]
      exact ⟨fun B hB _ ↦ ⟨B, hB, rfl⟩, fun B hB _ ↦ ⟨B, hB, rfl⟩⟩
    | succ k ih =>
      obtain ⟨ih₁, ih₂⟩ := ih (Nat.le_of_succ_le hk)
      have hstep {U₁ U₂ : Finpartition (Set.univ : Set X)}
          (hU : ∀ C₁ ∈ U₁.parts, (C₁ ∩ S).Nonempty → ∃ C₂ ∈ U₂.parts, C₁ ∩ S = C₂ ∩ S)
          (f₁ f₂ : X → X) (hf : ∀ x ∈ S, f₁ x = f₂ x) :
          ∀ B₁ ∈ (U₁ ⊓ P.preimage f₁).parts, (B₁ ∩ S).Nonempty →
            ∃ B₂ ∈ (U₂ ⊓ P.preimage f₂).parts, B₁ ∩ S = B₂ ∩ S := by
        intro B₁ hB₁ ⟨x₀, hx₀B₁, hx₀S⟩
        rw [Finpartition.parts_inf, Finset.mem_erase, Set.bot_eq_empty, Finset.mem_image] at hB₁
        rcases hB₁ with ⟨_, ⟨C₁, D₁⟩, hCD₁, rfl⟩
        rcases Finset.mem_product.mp hCD₁ with ⟨hC₁, hD₁⟩
        obtain ⟨_, A, hA, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hD₁
        obtain ⟨C₂, hC₂, hCeq⟩ := hU C₁ hC₁ ⟨x₀, hx₀B₁.1, hx₀S⟩
        have hx₀A : f₂ x₀ ∈ A := by
          have hx₀f₁ : f₁ x₀ ∈ A := hx₀B₁.2
          rwa [hf x₀ hx₀S] at hx₀f₁
        have hD₂ : f₂ ⁻¹' A ∈ (P.preimage f₂).parts :=
          Finpartition.mem_parts_preimage_iff.mpr
            ⟨Set.ne_empty_iff_nonempty.mpr ⟨x₀, hx₀A⟩, A, hA, rfl⟩
        have hx₀C₂ : x₀ ∈ C₂ := (hCeq ▸ (⟨hx₀B₁.1, hx₀S⟩ : x₀ ∈ C₁ ∩ S) : x₀ ∈ C₂ ∩ S).1
        have hB₂ : C₂ ∩ f₂ ⁻¹' A ∈ (U₂ ⊓ P.preimage f₂).parts := by
          rw [Finpartition.parts_inf, Finset.mem_erase, Set.bot_eq_empty, Finset.mem_image]
          exact ⟨Set.ne_empty_iff_nonempty.mpr ⟨x₀, hx₀C₂, hx₀A⟩,
            ⟨C₂, f₂ ⁻¹' A⟩, Finset.mem_product.mpr ⟨hC₂, hD₂⟩, rfl⟩
        refine ⟨C₂ ∩ f₂ ⁻¹' A, hB₂, ?_⟩
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage]
        constructor
        · rintro ⟨⟨hxC₁, hxf₁⟩, hxS⟩
          have hxC₂ : x ∈ C₂ := (hCeq ▸ (⟨hxC₁, hxS⟩ : x ∈ C₁ ∩ S) : x ∈ C₂ ∩ S).1
          exact ⟨⟨hxC₂, by rwa [← hf x hxS]⟩, hxS⟩
        · rintro ⟨⟨hxC₂, hxf₂⟩, hxS⟩
          have hxC₁ : x ∈ C₁ := (hCeq.symm ▸ (⟨hxC₂, hxS⟩ : x ∈ C₂ ∩ S) : x ∈ C₁ ∩ S).1
          exact ⟨⟨hxC₁, by rwa [hf x hxS]⟩, hxS⟩
      have heq1 : P.dynamicalRefinement T₁ (k + 1) =
          P.dynamicalRefinement T₁ k ⊓ P.preimage (T₁^[k]) := by
        rw [Finpartition.dynamicalRefinement_add, Finpartition.dynamicalRefinement_one]
      have heq2 : P.dynamicalRefinement T₂ (k + 1) =
          P.dynamicalRefinement T₂ k ⊓ P.preimage (T₂^[k]) := by
        rw [Finpartition.dynamicalRefinement_add, Finpartition.dynamicalRefinement_one]
      rw [heq1, heq2]
      exact ⟨hstep ih₁ (T₁^[k]) (T₂^[k]) fun x hx ↦ hx k (Nat.lt_of_succ_le hk),
        hstep ih₂ (T₂^[k]) (T₁^[k]) fun x hx ↦ (hx k (Nat.lt_of_succ_le hk)).symm⟩
  obtain ⟨hm₁, hm₂⟩ := hmatch n le_rfl
  have hzero (E : Set X) (hE : ¬(E ∩ S).Nonempty) : Real.negMulLog (μ.real E) = 0 := by
    rw [← hinter E, Set.not_nonempty_iff_eq_empty.mp hE, measureReal_empty, Real.negMulLog_zero]
  rw [partitionEntropy_def, partitionEntropy_def,
    ← Finset.sum_filter_add_sum_filter_not Q₁.parts (fun B ↦ (B ∩ S).Nonempty),
    Finset.sum_eq_zero (s := Q₁.parts.filter fun B ↦ ¬(B ∩ S).Nonempty)
      (fun B hB ↦ hzero B (Finset.mem_filter.mp hB).2), add_zero,
    ← Finset.sum_filter_add_sum_filter_not Q₂.parts (fun B ↦ (B ∩ S).Nonempty),
    Finset.sum_eq_zero (s := Q₂.parts.filter fun B ↦ ¬(B ∩ S).Nonempty)
      (fun B hB ↦ hzero B (Finset.mem_filter.mp hB).2), add_zero]
  refine Finset.sum_nbij'
    (fun B₁ ↦ if h : ∃ B₂ ∈ Q₂.parts, B₁ ∩ S = B₂ ∩ S then Classical.choose h else ∅)
    (fun B₂ ↦ if h : ∃ B₁ ∈ Q₁.parts, B₂ ∩ S = B₁ ∩ S then Classical.choose h else ∅)
    ?_ ?_ ?_ ?_ ?_
  · intro B₁ hB₁
    rcases Finset.mem_filter.mp hB₁ with ⟨hQ₁, hne⟩
    have hex := hm₁ B₁ hQ₁ hne
    rw [dite_eq_left hex]
    rcases Classical.choose_spec hex with ⟨hQ₂, hEq⟩
    exact Finset.mem_filter.mpr ⟨hQ₂, hEq ▸ hne⟩
  · intro B₂ hB₂
    rcases Finset.mem_filter.mp hB₂ with ⟨hQ₂, hne⟩
    have hex := hm₂ B₂ hQ₂ hne
    rw [dite_eq_left hex]
    rcases Classical.choose_spec hex with ⟨hQ₁, hEq⟩
    exact Finset.mem_filter.mpr ⟨hQ₁, hEq ▸ hne⟩
  · intro B₁ hB₁
    rcases Finset.mem_filter.mp hB₁ with ⟨hQ₁, ⟨x, hxB₁, hxS⟩⟩
    have hex₁ := hm₁ B₁ hQ₁ ⟨x, hxB₁, hxS⟩
    rw [dite_eq_left hex₁]
    set B₂ := Classical.choose hex₁
    rcases Classical.choose_spec hex₁ with ⟨_, hEq₁⟩
    have hex₂ : ∃ B₁' ∈ Q₁.parts, B₂ ∩ S = B₁' ∩ S := ⟨B₁, hQ₁, hEq₁.symm⟩
    rw [dite_eq_left hex₂]
    set B₁' := Classical.choose hex₂
    rcases Classical.choose_spec hex₂ with ⟨hQ₁', hEq₂⟩
    have hxB₁' : x ∈ B₁' := ((hEq₁.trans hEq₂) ▸ (⟨hxB₁, hxS⟩ : x ∈ B₁ ∩ S) : x ∈ B₁' ∩ S).1
    by_contra hne
    exact Set.disjoint_left.mp (Q₁.disjoint hQ₁' hQ₁ hne) hxB₁' hxB₁
  · intro B₂ hB₂
    rcases Finset.mem_filter.mp hB₂ with ⟨hQ₂, ⟨x, hxB₂, hxS⟩⟩
    have hex₁ := hm₂ B₂ hQ₂ ⟨x, hxB₂, hxS⟩
    rw [dite_eq_left hex₁]
    set B₁ := Classical.choose hex₁
    rcases Classical.choose_spec hex₁ with ⟨_, hEq₁⟩
    have hex₂ : ∃ B₂' ∈ Q₂.parts, B₁ ∩ S = B₂' ∩ S := ⟨B₂, hQ₂, hEq₁.symm⟩
    rw [dite_eq_left hex₂]
    set B₂' := Classical.choose hex₂
    rcases Classical.choose_spec hex₂ with ⟨hQ₂', hEq₂⟩
    have hxB₂' : x ∈ B₂' := ((hEq₁.trans hEq₂) ▸ (⟨hxB₂, hxS⟩ : x ∈ B₂ ∩ S) : x ∈ B₂' ∩ S).1
    by_contra hne
    exact Set.disjoint_left.mp (Q₂.disjoint hQ₂' hQ₂ hne) hxB₂' hxB₂
  · intro B₁ hB₁
    rcases Finset.mem_filter.mp hB₁ with ⟨hQ₁, hne⟩
    have hex := hm₁ B₁ hQ₁ hne
    rw [dite_eq_left hex]
    set B₂ := Classical.choose hex
    rcases Classical.choose_spec hex with ⟨_, hEq⟩
    rw [← hinter B₁, hEq, hinter B₂]

/-- Two measure-preserving maps that agree `μ`-almost everywhere have identical Kolmogorov–Sinai
entropy. -/
theorem kolmogorovSinaiEntropy_congr_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T₁ T₂ : X → X} (hT₁ : MeasurePreserving T₁ μ μ) (hae : T₁ =ᵐ[μ] T₂) :
    kolmogorovSinaiEntropy T₁ μ = kolmogorovSinaiEntropy T₂ μ := by
  have hdpe (P : Finpartition (Set.univ : Set X)) :
      dynamicalPartitionEntropy T₁ μ P = dynamicalPartitionEntropy T₂ μ P := by
    rw [dynamicalPartitionEntropy_def, dynamicalPartitionEntropy_def]
    congr 1; ext r
    simp only [Set.mem_image]
    exact exists_congr fun n ↦ and_congr_right fun _ ↦ by
      rw [partitionEntropy_dynamicalRefinement_congr_ae hT₁ hae P n]
  simp_rw [kolmogorovSinaiEntropy_def, hdpe]

/-- Restricting a measure-preserving map to a measurable invariant full-measure subtype preserves
Kolmogorov–Sinai entropy. -/
theorem kolmogorovSinaiEntropy_restrict_subtype {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {S : Set X} (hS : MeasurableSet S) (hS_full : μ Sᶜ = 0)
    {T : X → X} (hT : MeasurePreserving T μ μ) (hTS : ∀ x ∈ S, T x ∈ S) :
    kolmogorovSinaiEntropy (fun p : S ↦ (⟨T p.val, hTS p.val p.property⟩ : S))
        (μ.comap Subtype.val) =
      kolmogorovSinaiEntropy T μ := by
  classical
  let T_S : S → S := fun p ↦ ⟨T p.val, hTS p.val p.property⟩
  let μ_S : Measure S := μ.comap Subtype.val
  have hemb : MeasurableEmbedding (Subtype.val : S → X) := MeasurableEmbedding.subtypeVal hS
  have hval_mp : MeasurePreserving (Subtype.val : S → X) μ_S μ := by
    refine ⟨measurable_subtypeVal, Measure.ext fun E hE ↦ ?_⟩
    rw [Measure.map_apply measurable_subtypeVal hE, hemb.comap_apply,
      Subtype.image_preimage_coe]
    have hle : μ E ≤ μ (S ∩ E) := calc
      μ E ≤ μ (S ∩ E ∪ Sᶜ) := measure_mono fun x hx ↦
        if hxS : x ∈ S then Or.inl ⟨hxS, hx⟩ else Or.inr hxS
      _ ≤ μ (S ∩ E) + μ Sᶜ := measure_union_le _ _
      _ = μ (S ∩ E) := by rw [hS_full, add_zero]
    exact le_antisymm (measure_mono Set.inter_subset_right) hle
  have hconj : Function.Semiconj (Subtype.val : S → X) T_S T := fun _ ↦ rfl
  have hT_S : MeasurePreserving T_S μ_S μ_S := by
    have hT_S_meas : Measurable T_S := (hT.measurable.comp measurable_subtypeVal).subtype_mk
    refine ⟨hT_S_meas, Measure.ext fun A hA ↦ ?_⟩
    rw [Measure.map_apply hT_S_meas hA, hemb.comap_apply, hemb.comap_apply]
    have hA_img : MeasurableSet (Subtype.val '' A) := hemb.measurableSet_image.mpr hA
    have himg_eq : Subtype.val '' (T_S ⁻¹' A) = S ∩ T ⁻¹' (Subtype.val '' A) := by
      ext x
      refine ⟨fun ⟨p, hp, hpx⟩ ↦ hpx ▸ ⟨p.property, T_S p, hp, rfl⟩,
        fun ⟨hxS, q, hq, hqx⟩ ↦ ⟨⟨x, hxS⟩, ?_, rfl⟩⟩
      have hEq : T_S ⟨x, hxS⟩ = q := Subtype.ext hqx.symm
      rwa [Set.mem_preimage, hEq]
    rw [himg_eq]
    have h1 : μ (T ⁻¹' (Subtype.val '' A)) = μ (Subtype.val '' A) :=
      hT.measure_preimage hA_img.nullMeasurableSet
    have h2 : μ (S ∩ T ⁻¹' (Subtype.val '' A)) = μ (T ⁻¹' (Subtype.val '' A)) := by
      refine le_antisymm (measure_mono Set.inter_subset_right) ?_
      calc μ (T ⁻¹' (Subtype.val '' A))
          ≤ μ (S ∩ T ⁻¹' (Subtype.val '' A) ∪ Sᶜ) := measure_mono fun x hx ↦
            if hxS : x ∈ S then Or.inl ⟨hxS, hx⟩ else Or.inr hxS
        _ ≤ μ (S ∩ T ⁻¹' (Subtype.val '' A)) + μ Sᶜ := measure_union_le _ _
        _ = μ (S ∩ T ⁻¹' (Subtype.val '' A)) := by rw [hS_full, add_zero]
    rw [h2, h1]
  refine le_antisymm ?_ (hT.kolmogorovSinaiEntropy_le_of_semiconj hval_mp hconj)
  rw [kolmogorovSinaiEntropy_def]
  refine iSup₂_le fun Q hQ ↦ ?_
  let rawParts : Finset (Set X) := insert Sᶜ (Q.parts.image (Subtype.val '' ·))
  have hdisj : rawParts.SupIndep id := by
    refine Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hAB ↦ ?_
    simp only [rawParts, Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hA hB
    rcases hA with rfl | ⟨A', hA', rfl⟩ <;> rcases hB with rfl | ⟨B', hB', rfl⟩
    · exact absurd rfl hAB
    · exact Set.disjoint_left.mpr fun x hxSc ⟨p, _, hpx⟩ ↦ hxSc (hpx ▸ p.property)
    · exact Set.disjoint_left.mpr fun x ⟨p, _, hpx⟩ hxSc ↦ hxSc (hpx ▸ p.property)
    · exact Set.disjoint_image_of_injective Subtype.val_injective
        (Q.disjoint hA' hB' fun h ↦ hAB (by rw [h]))
  have hsup : rawParts.sup id = Set.univ := by
    rw [Finset.sup_id_set_eq_sUnion]
    ext x
    simp only [Set.mem_sUnion, Finset.mem_coe, rawParts, Finset.mem_insert, Finset.mem_image,
      Set.mem_univ, iff_true]
    by_cases hxS : x ∈ S
    · have hQsup : (⋃ A ∈ Q.parts, A) = Set.univ := by
        simpa [Finset.sup_id_set_eq_sUnion] using Q.sup_parts
      obtain ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp (hQsup.symm ▸ Set.mem_univ (⟨x, hxS⟩ : S))
      exact ⟨Subtype.val '' A, Or.inr ⟨A, hA, rfl⟩, ⟨x, hxS⟩, hxA, rfl⟩
    · exact ⟨Sᶜ, Or.inl rfl, hxS⟩
  let P : Finpartition (Set.univ : Set X) := Finpartition.ofErase rawParts hdisj hsup
  have hP_meas : ∀ A ∈ P.parts, MeasurableSet A := by
    intro A hA
    have hmem : A ∈ rawParts := Finset.mem_of_mem_erase hA
    simp only [rawParts, Finset.mem_insert, Finset.mem_image] at hmem
    rcases hmem with rfl | ⟨B, hB, rfl⟩
    · exact hS.compl
    · exact hemb.measurableSet_image.mpr (hQ B hB)
  have hpre : P.preimage Subtype.val = Q := by
    ext B
    simp only [Finpartition.mem_parts_preimage_iff]
    constructor
    · rintro ⟨hBne, A, hAP, rfl⟩
      have hmem : A ∈ rawParts := Finset.mem_of_mem_erase hAP
      simp only [rawParts, Finset.mem_insert, Finset.mem_image] at hmem
      rcases hmem with rfl | ⟨B', hB', rfl⟩
      · exfalso; apply hBne; ext ⟨x, hxS⟩; simp
      · rwa [Set.preimage_image_eq _ Subtype.val_injective]
    · intro hBQ
      have hne : Subtype.val '' B ≠ ∅ :=
        Set.ne_empty_iff_nonempty.mpr ((Set.ne_empty_iff_nonempty.mp (Q.ne_bot hBQ)).image _)
      refine ⟨Q.ne_bot hBQ, Subtype.val '' B, ?_, Set.preimage_image_eq B Subtype.val_injective⟩
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hBQ)⟩
  rw [← hpre, ← hT.dynamicalPartitionEntropy_semiconj hval_mp hconj hP_meas]
  exact le_iSup₂ (f := fun (R : Finpartition (Set.univ : Set X))
    (_ : ∀ A ∈ R.parts, MeasurableSet A) ↦ ENNReal.ofReal (dynamicalPartitionEntropy T μ R))
    P hP_meas

end AeAndSubtypeInvariance

section FiniteToOneFactor

private lemma exists_measurable_partition_condEntropy_le
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] [Measure.InnerRegular μ]
    {π : X → Y} (hπ_cont : Continuous π)
    {K : ℕ} (hK : 1 ≤ K) (hfib : ∀ y : Y, (π ⁻¹' {y}).encard ≤ K)
    (P : Finpartition (Set.univ : Set X)) (hP : ∀ A ∈ P.parts, MeasurableSet A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : Finpartition (Set.univ : Set Y), (∀ B ∈ Q.parts, MeasurableSet B) ∧
      condPartitionEntropy μ P (Q.preimage π) ≤ Real.log K + ε := by
  classical
  have huniv_ne : (Set.univ : Set X) ≠ ⊥ := fun h ↦
    one_ne_zero ((measure_univ (μ := μ)).symm.trans (by rw [h, Set.bot_eq_empty, measure_empty]))
  have hP_ne : P.parts.Nonempty := P.parts_nonempty huniv_ne
  set N : ℕ := P.parts.card
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hP_ne.card_pos
  have hlogN_nn : 0 ≤ Real.log N := Real.log_nonneg (Nat.one_le_cast.mpr hP_ne.card_pos)
  obtain ⟨δ₀, hδ₀, hη₀⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_negMulLog.continuousAt (x := 0)) (ε / 4) (by linarith)
  obtain ⟨δ₁, hδ₁, hη₁⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_negMulLog.continuousAt (x := 1)) (ε / 4) (by linarith)
  let δ : ℝ := min (min δ₀ δ₁) (ε / (2 * (Real.log N + 1)))
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₀ hδ₁) (div_pos hε (by linarith))
  have hsub_ex : ∀ A ∈ P.parts, ∃ C : Set X, C ⊆ A ∧ IsCompact C ∧
      μ (A \ C) < ENNReal.ofReal (δ / N) := by
    intro A hA
    have hμA_ne : μ A ≠ ⊤ := measure_ne_top μ A
    have hstep : ∃ C, C ⊆ A ∧ IsCompact C ∧ μ A < μ C + ENNReal.ofReal (δ / N) :=
      Measure.InnerRegular.innerRegular.exists_subset_lt_add isCompact_empty (hP A hA) hμA_ne
        (ENNReal.ofReal_pos.mpr (div_pos hδ_pos hN_pos)).ne'
    obtain ⟨C, hCA, hCc, hlt⟩ := hstep
    refine ⟨C, hCA, hCc, ?_⟩
    have hadd : μ C + μ (A \ C) = μ A := by
      have h1 := measure_inter_add_sdiff (μ := μ) A hCc.isClosed.measurableSet
      rwa [Set.inter_eq_right.mpr hCA] at h1
    have hC_ne : μ C ≠ ⊤ := measure_ne_top μ C
    rw [← hadd] at hlt
    exact (ENNReal.add_lt_add_iff_left hC_ne).mp hlt
  choose KA hKA_sub hKA_comp hKA_lt using fun A : P.parts ↦ hsub_ex A.val A.property
  let E : Set X := (⋃ A : P.parts, KA A)ᶜ
  have hE_meas : MeasurableSet E :=
    (MeasurableSet.iUnion fun A : P.parts ↦ (hKA_comp A).isClosed.measurableSet).compl
  have hE_eq : E = ⋃ A : P.parts, (A.val \ KA A) := by
    have hsup : (⋃ A : P.parts, A.val) = Set.univ := by
      have h1 : (⋃ A ∈ P.parts, A) = Set.univ := by
        simpa [Finset.sup_id_set_eq_sUnion] using P.sup_parts
      ext x
      simpa using (Set.ext_iff.mp h1 x)
    ext x
    simp only [E, Set.mem_compl_iff, Set.mem_iUnion, not_exists, Set.mem_sdiff]
    constructor
    · intro hx
      obtain ⟨A, hxA⟩ := Set.mem_iUnion.mp (hsup.symm ▸ Set.mem_univ x)
      exact ⟨A, hxA, hx A⟩
    · rintro ⟨A, hxA, hxnotK⟩ B hxKB
      have hAB : A = B := by
        by_contra hne
        exact Set.disjoint_left.mp (P.disjoint A.property B.property (Subtype.coe_ne_coe.mpr hne))
          hxA (hKA_sub B hxKB)
      exact hxnotK (hAB ▸ hxKB)
  have hE_lt : μ.real E < δ := by
    have hμE_le : μ.real E ≤ ∑ A : P.parts, μ.real (A.val \ KA A) := by
      rw [hE_eq]
      exact measureReal_iUnion_fintype_le (μ := μ) _
    have hne_univ : (Finset.univ : Finset P.parts).Nonempty := by
      obtain ⟨A, hA⟩ := hP_ne; exact ⟨⟨A, hA⟩, Finset.mem_univ _⟩
    have hsum_lt : ∑ A : P.parts, μ.real (A.val \ KA A) < δ := by
      refine (Finset.sum_lt_sum_of_nonempty hne_univ fun A _ ↦
        ENNReal.toReal_lt_of_lt_ofReal (hKA_lt A)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        mul_div_cancel₀ _ hN_pos.ne']
    exact hμE_le.trans_lt hsum_lt
  let Q : Finpartition (Set.univ : Set Y) :=
    (Finset.univ : Finset P.parts).inf fun A ↦ Finpartition.splitPartition Set.univ (π '' KA A)
  have hQ_meas : ∀ B ∈ Q.parts, MeasurableSet B := by
    have hgen : ∀ s : Finset P.parts,
        ∀ B ∈ (s.inf fun A ↦ Finpartition.splitPartition Set.univ (π '' KA A)).parts,
        MeasurableSet B := fun s ↦ by
      induction s using Finset.induction with
      | empty =>
        intro B hB
        rw [Finset.inf_empty] at hB
        exact (Finset.mem_singleton.mp
          (Finpartition.parts_top_subset Set.univ hB)) ▸ MeasurableSet.univ
      | insert a s _ ih =>
        intro B hB
        rw [Finset.inf_insert] at hB
        exact Finpartition.measurableSet_of_mem_inf
          (fun _ ↦ Finpartition.measurableSet_of_mem_splitPartition MeasurableSet.univ
            ((hKA_comp a).image hπ_cont).isClosed.measurableSet)
          ih hB
    exact hgen Finset.univ
  have hQ_le_bip (A : P.parts) : Q ≤ Finpartition.splitPartition Set.univ (π '' KA A) :=
    Finset.inf_le (Finset.mem_univ A)
  let R : Finpartition (Set.univ : Set X) := Finpartition.splitPartition Set.univ E
  have hR_meas : ∀ D ∈ R.parts, MeasurableSet D := fun _ ↦
    Finpartition.measurableSet_of_mem_splitPartition MeasurableSet.univ hE_meas
  have hQπ_meas : ∀ C ∈ (Q.preimage π).parts, MeasurableSet C := fun _ ↦
    Finpartition.measurableSet_of_mem_preimage hQ_meas hπ_cont.measurable
  have hQR_meas : ∀ C ∈ (Q.preimage π ⊓ R).parts, MeasurableSet C := fun _ ↦
    Finpartition.measurableSet_of_mem_inf hQπ_meas hR_meas
  have hHR_lt : partitionEntropy μ R < ε / 2 := by
    have h1 : Real.negMulLog (μ.real E) < ε / 4 := by
      have hd := hη₀ (x := μ.real E) (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
        exact hE_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      rw [Real.dist_eq, Real.negMulLog_zero, sub_zero] at hd
      exact (le_abs_self _).trans_lt hd
    have h2 : Real.negMulLog (μ.real Eᶜ) < ε / 4 := by
      have hEc : μ.real Eᶜ = 1 - μ.real E := by
        rw [measureReal_compl hE_meas, probReal_univ]
      have hd := hη₁ (x := μ.real Eᶜ) (by
        rw [Real.dist_eq, hEc, sub_sub_cancel_left, abs_neg, abs_of_nonneg measureReal_nonneg]
        exact hE_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      rw [Real.dist_eq, Real.negMulLog_one, sub_zero] at hd
      exact (le_abs_self _).trans_lt hd
    have hR_le : partitionEntropy μ R ≤ Real.negMulLog (μ.real E) + Real.negMulLog (μ.real Eᶜ) := by
      rw [partitionEntropy_def]
      have hnn (D : Set X) : 0 ≤ Real.negMulLog (μ.real D) :=
        Real.negMulLog_nonneg measureReal_nonneg
          ((measureReal_mono (μ := μ) (Set.subset_univ D)).trans_eq probReal_univ)
      have hR_sub : R.parts ⊆ ({E, Eᶜ} : Finset (Set X)) := by
        rw [Finpartition.parts_splitPartition, Set.univ_inter, ← Set.compl_eq_univ_sdiff]
        exact Finset.erase_subset _ _
      refine (Finset.sum_le_sum_of_subset_of_nonneg hR_sub fun D _ _ ↦ hnn D).trans ?_
      by_cases hEE : E = Eᶜ
      · rw [← hEE, Finset.pair_eq_singleton, Finset.sum_singleton]
        linarith [hnn E]
      · rw [Finset.sum_pair hEE]
    linarith
  have hcond_QR : condPartitionEntropy μ P (Q.preimage π ⊓ R) ≤ Real.log K + ε / 2 := by
    rw [condPartitionEntropy_eq_sum_fiber hP hQR_meas]
    let S_in : Finset (Set X) := (Q.preimage π ⊓ R).parts.filter (· ⊆ E)
    let S_out : Finset (Set X) := (Q.preimage π ⊓ R).parts.filter (fun C ↦ ¬C ⊆ E)
    rw [← Finset.sum_filter_add_sum_filter_not (Q.preimage π ⊓ R).parts (· ⊆ E)]
    have hsum_in :
        ∑ C ∈ S_in, μ.real C * ∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ C) / μ.real C) ≤
          μ.real E * Real.log N := by
      calc ∑ C ∈ S_in, μ.real C * ∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ C) / μ.real C)
          ≤ ∑ C ∈ S_in, μ.real C * Real.log N := Finset.sum_le_sum fun C hC ↦
            sum_negMulLog_div_le_log_card hP (hQR_meas C (Finset.mem_filter.mp hC).1)
              P.parts Finset.Subset.rfl hP_ne fun _ hAP hnot ↦ absurd hAP hnot
        _ = (∑ C ∈ S_in, μ.real C) * Real.log N := (Finset.sum_mul _ _ _).symm
        _ ≤ μ.real E * Real.log N := by
            refine mul_le_mul_of_nonneg_right ?_ hlogN_nn
            have hbi : μ.real (⋃ C ∈ S_in, C) = ∑ C ∈ S_in, μ.real C :=
              measureReal_biUnion_finset (μ := μ) (s := S_in) (f := id)
                (fun C₁ h₁ C₂ h₂ hne ↦
                  (Q.preimage π ⊓ R).disjoint (Finset.mem_filter.mp h₁).1
                    (Finset.mem_filter.mp h₂).1 hne)
                (fun C hC ↦ hQR_meas C (Finset.mem_filter.mp hC).1)
            rw [← hbi]
            exact measureReal_mono (Set.iUnion₂_subset fun C hC ↦ (Finset.mem_filter.mp hC).2)
    have hsum_out :
        ∑ C ∈ S_out, μ.real C * ∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ C) / μ.real C) ≤
          Real.log K := by
      have hterm_out : ∀ C ∈ S_out,
          μ.real C * ∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ C) / μ.real C) ≤
            μ.real C * Real.log K := by
        intro C hC
        rcases Finset.mem_filter.mp hC with ⟨hCmem, hCnotE⟩
        have hC_raw := hCmem
        rw [Finpartition.parts_inf, Finset.mem_erase, Set.bot_eq_empty, Finset.mem_image] at hC_raw
        rcases hC_raw with ⟨hCne, ⟨C₁, D⟩, hC₁D, rfl⟩
        rcases Finset.mem_product.mp hC₁D with ⟨hC₁, hD⟩
        obtain ⟨_, B, hB, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hC₁
        have hD_Ec : D = Eᶜ := by
          rw [Finpartition.parts_splitPartition, Set.univ_inter, ← Set.compl_eq_univ_sdiff] at hD
          rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hD) with rfl | hmem'
          · exact absurd Set.inter_subset_right hCnotE
          · exact Finset.mem_singleton.mp hmem'
        subst hD_Ec
        obtain ⟨x₀, hx₀B, hx₀Ec⟩ := Set.ne_empty_iff_nonempty.mp hCne
        let y₀ : Y := π x₀
        let I_B : Finset (Set X) := P.parts.filter fun A ↦ (A ∩ (π ⁻¹' B ∩ Eᶜ)).Nonempty
        have hIB_sub : I_B ⊆ P.parts := Finset.filter_subset _ _
        have hIB_ne : I_B.Nonempty := by
          have hsup : (⋃ A ∈ P.parts, A) = Set.univ := by
            simpa [Finset.sup_id_set_eq_sUnion] using P.sup_parts
          obtain ⟨A, hA, hx₀A⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x₀)
          exact ⟨A, Finset.mem_filter.mpr ⟨hA, x₀, hx₀A, hx₀B, hx₀Ec⟩⟩
        have hIB_card_le : I_B.card ≤ K := by
          have hchoose : ∀ A ∈ I_B, ∃ x ∈ A, π x = y₀ := by
            intro A hA
            rcases Finset.mem_filter.mp hA with ⟨hAP, x, hxA, hxB, hxEc⟩
            have hxKA : x ∈ KA ⟨A, hAP⟩ := by
              have hnot_compl : x ∈ ⋃ A' : P.parts, KA A' := by simpa [E] using hxEc
              obtain ⟨A', hxKA'⟩ := Set.mem_iUnion.mp hnot_compl
              have hEq : A' = ⟨A, hAP⟩ := by
                by_contra hne
                exact Set.disjoint_left.mp (P.disjoint A'.property hAP (Subtype.coe_ne_coe.mpr hne))
                  (hKA_sub A' hxKA') hxA
              rwa [hEq] at hxKA'
            have hB_sub : B ⊆ π '' KA ⟨A, hAP⟩ :=
              (Finpartition.le_splitPartition_iff.mp (hQ_le_bip ⟨A, hAP⟩) B hB).resolve_right
                fun hdisj ↦ Set.disjoint_left.mp hdisj hxB ⟨x, hxKA, rfl⟩
            obtain ⟨x', hx'KA, hπx'⟩ := hB_sub hx₀B
            exact ⟨x', hKA_sub ⟨A, hAP⟩ hx'KA, hπx'⟩
          choose wit hwitA hwitπ using fun A : I_B ↦ hchoose A.val A.property
          have hinj : Function.Injective wit := fun A₁ A₂ hEq ↦ by
            by_contra hne
            have hA₁P : A₁.val ∈ P.parts := (Finset.mem_filter.mp A₁.property).1
            have hA₂P : A₂.val ∈ P.parts := (Finset.mem_filter.mp A₂.property).1
            exact Set.disjoint_left.mp (P.disjoint hA₁P hA₂P (Subtype.coe_ne_coe.mpr hne))
              (hwitA A₁) (hEq ▸ hwitA A₂)
          have hsub_fib : Set.range wit ⊆ π ⁻¹' {y₀} := by
            rintro _ ⟨A, rfl⟩; exact Set.mem_singleton_iff.mpr (hwitπ A)
          have hcard_enc : (I_B.card : ℕ∞) ≤ (π ⁻¹' {y₀}).encard := by
            calc (I_B.card : ℕ∞) = (Set.univ : Set I_B).encard := by simp
              _ = (wit '' Set.univ).encard := (hinj.encard_image Set.univ).symm
              _ = (Set.range wit).encard := by rw [Set.image_univ]
              _ ≤ (π ⁻¹' {y₀}).encard := Set.encard_le_encard hsub_fib
          exact Nat.cast_le.mp (hcard_enc.trans (hfib y₀))
        have hstep := sum_negMulLog_div_le_log_card (μ := μ) hP (hQR_meas _ hCmem) I_B hIB_sub
          hIB_ne fun A hAP hAnot ↦ by
            have hemp : A ∩ (π ⁻¹' B ∩ Eᶜ) = ∅ :=
              Set.not_nonempty_iff_eq_empty.mp fun hne ↦
                hAnot (Finset.mem_filter.mpr ⟨hAP, hne⟩)
            rw [hemp, measureReal_empty]
        refine hstep.trans (mul_le_mul_of_nonneg_left ?_ measureReal_nonneg)
        exact Real.log_le_log (Nat.cast_pos.mpr hIB_ne.card_pos) (Nat.cast_le.mpr hIB_card_le)
      calc ∑ C ∈ S_out, μ.real C * ∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ C) / μ.real C)
          ≤ ∑ C ∈ S_out, μ.real C * Real.log K := Finset.sum_le_sum hterm_out
        _ = (∑ C ∈ S_out, μ.real C) * Real.log K := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * Real.log K := by
            refine mul_le_mul_of_nonneg_right ?_
              (Real.log_nonneg (Nat.one_le_cast.mpr hK))
            have hbi : μ.real (⋃ C ∈ S_out, C) = ∑ C ∈ S_out, μ.real C :=
              measureReal_biUnion_finset (μ := μ) (s := S_out) (f := id)
                (fun C₁ h₁ C₂ h₂ hne ↦
                  (Q.preimage π ⊓ R).disjoint (Finset.mem_filter.mp h₁).1
                    (Finset.mem_filter.mp h₂).1 hne)
                (fun C hC ↦ hQR_meas C (Finset.mem_filter.mp hC).1)
            rw [← hbi]
            exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
        _ = Real.log K := one_mul _
    have hδ_log : μ.real E * Real.log N ≤ ε / 2 := by
      have h1 : μ.real E * Real.log N ≤ δ * (Real.log N + 1) :=
        mul_le_mul hE_lt.le (by linarith) hlogN_nn hδ_pos.le
      have h2 : δ * (Real.log N + 1) ≤ (ε / (2 * (Real.log N + 1))) * (Real.log N + 1) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
      have hpos : (0 : ℝ) < Real.log N + 1 := by linarith
      have h3 : (ε / (2 * (Real.log N + 1))) * (Real.log N + 1) = ε / 2 := by
        field_simp [hpos.ne']
      linarith
    linarith
  refine ⟨Q, hQ_meas, ?_⟩
  have hchain : condPartitionEntropy μ P (Q.preimage π) ≤
      condPartitionEntropy μ R (Q.preimage π) + condPartitionEntropy μ P (Q.preimage π ⊓ R) := by
    have hle1 : partitionEntropy μ (P ⊓ Q.preimage π) ≤
        partitionEntropy μ (P ⊓ (Q.preimage π ⊓ R)) :=
      partitionEntropy_anti (fun _ ↦ Finpartition.measurableSet_of_mem_inf hP hQR_meas)
        (inf_le_inf_left P inf_le_left)
    have hEq : condPartitionEntropy μ R (Q.preimage π) +
        condPartitionEntropy μ P (Q.preimage π ⊓ R) =
        partitionEntropy μ (P ⊓ (Q.preimage π ⊓ R)) - partitionEntropy μ (Q.preimage π) := by
      rw [condPartitionEntropy_def, condPartitionEntropy_def, inf_comm R (Q.preimage π)]
      ring
    rw [condPartitionEntropy_def, hEq]
    linarith
  have hcondR : condPartitionEntropy μ R (Q.preimage π) ≤ partitionEntropy μ R :=
    condPartitionEntropy_le_partitionEntropy hR_meas hQπ_meas
  linarith

/-- **Uniformly Finite-to-One Continuous Factor Entropy Preservation**: if `π : X → Y` is a
continuous measure-preserving factor map between measure-preserving probability systems `(X, μ, T)`
and `(Y, ν, S)` on `T2Space`s with `μ` inner regular on compacts and every fiber `π ⁻¹' {y}` of
cardinality at most `K ≥ 1`, then `kolmogorovSinaiEntropy T μ = kolmogorovSinaiEntropy S ν`. -/
theorem kolmogorovSinaiEntropy_eq_of_finiteToOne_factor
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] [Measure.InnerRegular μ]
    {ν : Measure Y} [IsProbabilityMeasure ν]
    {T : X → X} {S : Y → Y} {π : X → Y}
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν)
    (hπ : MeasurePreserving π μ ν) (hconj : Function.Semiconj π T S)
    (hπ_cont : Continuous π) {K : ℕ} (hK : 1 ≤ K)
    (hfib : ∀ y : Y, (π ⁻¹' {y}).encard ≤ K) :
    kolmogorovSinaiEntropy T μ = kolmogorovSinaiEntropy S ν := by
  refine le_antisymm ?_ (hS.kolmogorovSinaiEntropy_le_of_semiconj hπ hconj)
  by_cases htop : kolmogorovSinaiEntropy S ν = ⊤
  · rw [htop]; exact le_top
  rw [kolmogorovSinaiEntropy_def]
  refine iSup₂_le fun P hP ↦ ?_
  rw [← ENNReal.ofReal_toReal htop]
  refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
  obtain ⟨m, hm_gt⟩ := exists_nat_gt ((Real.log K + 1) / ε)
  have hm1 : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    have hlogK_nn : 0 ≤ Real.log K := Real.log_nonneg (Nat.one_le_cast.mpr hK)
    have hpos : 0 < (Real.log K + 1) / ε := div_pos (by linarith) hε
    simp at hm_gt
    linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  let Pm := P.dynamicalRefinement T m
  have hPm_meas : ∀ A ∈ Pm.parts, MeasurableSet A := fun _ ↦
    P.measurableSet_of_mem_dynamicalRefinement hP hT.measurable m
  obtain ⟨Q, hQ_meas, hcond⟩ :=
    exists_measurable_partition_condEntropy_le (μ := μ) hπ_cont hK hfib Pm hPm_meas zero_lt_one
  have hQπ_meas : ∀ C ∈ (Q.preimage π).parts, MeasurableSet C := fun _ ↦
    Finpartition.measurableSet_of_mem_preimage hQ_meas hπ_cont.measurable
  have hle_m := (hT.iterate m).dynamicalPartitionEntropy_le_add hQπ_meas hPm_meas
  rw [dynamicalPartitionEntropy_iterate_refinement hT hP hm1,
    ← (hS.iterate m).dynamicalPartitionEntropy_semiconj hπ (hconj.iterate_right m) hQ_meas] at hle_m
  have hQ_le_S :
      dynamicalPartitionEntropy (S^[m]) ν Q ≤ (m : ℝ) * (kolmogorovSinaiEntropy S ν).toReal := by
    have h1 : ENNReal.ofReal (dynamicalPartitionEntropy (S^[m]) ν Q) ≤
        kolmogorovSinaiEntropy (S^[m]) ν :=
      le_iSup₂ (f := fun (R : Finpartition (Set.univ : Set Y))
        (_ : ∀ B ∈ R.parts, MeasurableSet B) ↦
          ENNReal.ofReal (dynamicalPartitionEntropy (S^[m]) ν R))
        Q hQ_meas
    rw [hS.kolmogorovSinaiEntropy_iterate m, nsmul_eq_mul, ← ENNReal.ofReal_toReal htop,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (Nat.cast_nonneg m) ENNReal.toReal_nonneg)).mp h1
  have hcomb : (m : ℝ) * dynamicalPartitionEntropy T μ P ≤
      (m : ℝ) * (kolmogorovSinaiEntropy S ν).toReal + (Real.log K + 1) := by linarith
  have hdiv : dynamicalPartitionEntropy T μ P ≤
      (kolmogorovSinaiEntropy S ν).toReal + (Real.log K + 1) / (m : ℝ) := by
    have := div_le_div_of_nonneg_right hcomb hm_pos.le
    rw [mul_div_cancel_left₀ _ hm_pos.ne', add_div, mul_div_cancel_left₀ _ hm_pos.ne'] at this
    exact this
  have htail : (Real.log K + 1) / (m : ℝ) < ε := by
    rw [div_lt_iff₀ hm_pos]
    have := (div_lt_iff₀ hε).mp hm_gt
    linarith
  linarith

/-- Subtype variant of `kolmogorovSinaiEntropy_eq_of_finiteToOne_factor` for a continuous factor map
whose semiconjugacy and uniform `≤ K`-to-1 fiber bound hold on an invariant full-measure measurable
subset `S_dom ⊆ X`. -/
theorem kolmogorovSinaiEntropy_eq_of_finiteToOne_factor_on
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] [Measure.InnerRegular μ]
    {ν : Measure Y} [IsProbabilityMeasure ν]
    {S_dom : Set X} (hS_dom : MeasurableSet S_dom) (hS_full : μ S_domᶜ = 0)
    {T : X → X} {S : Y → Y} {π : X → Y}
    (hT : MeasurePreserving T μ μ) (hTS : ∀ x ∈ S_dom, T x ∈ S_dom)
    (hS : MeasurePreserving S ν ν) (hπ : MeasurePreserving π μ ν)
    (hconj : ∀ x ∈ S_dom, π (T x) = S (π x))
    (hπ_cont : ContinuousOn π S_dom) {K : ℕ} (hK : 1 ≤ K)
    (hfib : ∀ y : Y, {x : X | x ∈ S_dom ∧ π x = y}.encard ≤ K) :
    kolmogorovSinaiEntropy T μ = kolmogorovSinaiEntropy S ν := by
  classical
  let T_sub : S_dom → S_dom := fun p ↦ ⟨T p.val, hTS p.val p.property⟩
  let μ_sub : Measure S_dom := μ.comap Subtype.val
  let π_sub : S_dom → Y := fun p ↦ π p.val
  have hemb : MeasurableEmbedding (Subtype.val : S_dom → X) :=
    MeasurableEmbedding.subtypeVal hS_dom
  have hval_mp : MeasurePreserving (Subtype.val : S_dom → X) μ_sub μ := by
    refine ⟨measurable_subtypeVal, Measure.ext fun E hE ↦ ?_⟩
    rw [Measure.map_apply measurable_subtypeVal hE, hemb.comap_apply,
      Subtype.image_preimage_coe]
    have hle : μ E ≤ μ (S_dom ∩ E) := calc
      μ E ≤ μ (S_dom ∩ E ∪ S_domᶜ) := measure_mono fun x hx ↦
        if hxS : x ∈ S_dom then Or.inl ⟨hxS, hx⟩ else Or.inr hxS
      _ ≤ μ (S_dom ∩ E) + μ S_domᶜ := measure_union_le _ _
      _ = μ (S_dom ∩ E) := by rw [hS_full, add_zero]
    exact le_antisymm (measure_mono Set.inter_subset_right) hle
  have hprob_sub : IsProbabilityMeasure μ_sub := ⟨by
    have h1 : μ_sub Set.univ = μ (Subtype.val '' (Set.univ : Set S_dom)) :=
      hemb.comap_apply μ Set.univ
    rw [h1, Subtype.coe_image_univ]
    have hadd := measure_add_measure_compl (μ := μ) hS_dom
    rw [hS_full, add_zero, measure_univ] at hadd
    exact hadd⟩
  have hreg_sub : Measure.InnerRegular μ_sub :=
    ⟨Measure.InnerRegular.innerRegular.comap hemb
      (fun U hU ↦ hemb.measurableSet_image.mpr hU)
      (fun K hKrange hKc ↦ Topology.IsInducing.subtypeVal.isCompact_preimage' hKc hKrange)⟩
  have hT_sub : MeasurePreserving T_sub μ_sub μ_sub := by
    have hT_sub_meas : Measurable T_sub := (hT.measurable.comp measurable_subtypeVal).subtype_mk
    refine ⟨hT_sub_meas, Measure.ext fun A hA ↦ ?_⟩
    rw [Measure.map_apply hT_sub_meas hA, hemb.comap_apply, hemb.comap_apply]
    have hA_img : MeasurableSet (Subtype.val '' A) := hemb.measurableSet_image.mpr hA
    have himg_eq : Subtype.val '' (T_sub ⁻¹' A) = S_dom ∩ T ⁻¹' (Subtype.val '' A) := by
      ext x
      refine ⟨fun ⟨p, hp, hpx⟩ ↦ hpx ▸ ⟨p.property, T_sub p, hp, rfl⟩,
        fun ⟨hxS, q, hq, hqx⟩ ↦ ⟨⟨x, hxS⟩, ?_, rfl⟩⟩
      have hEq : T_sub ⟨x, hxS⟩ = q := Subtype.ext hqx.symm
      rwa [Set.mem_preimage, hEq]
    rw [himg_eq]
    have h1 : μ (T ⁻¹' (Subtype.val '' A)) = μ (Subtype.val '' A) :=
      hT.measure_preimage hA_img.nullMeasurableSet
    have h2 : μ (S_dom ∩ T ⁻¹' (Subtype.val '' A)) = μ (T ⁻¹' (Subtype.val '' A)) := by
      refine le_antisymm (measure_mono Set.inter_subset_right) ?_
      calc μ (T ⁻¹' (Subtype.val '' A))
          ≤ μ (S_dom ∩ T ⁻¹' (Subtype.val '' A) ∪ S_domᶜ) := measure_mono fun x hx ↦
            if hxS : x ∈ S_dom then Or.inl ⟨hxS, hx⟩ else Or.inr hxS
        _ ≤ μ (S_dom ∩ T ⁻¹' (Subtype.val '' A)) + μ S_domᶜ := measure_union_le _ _
        _ = μ (S_dom ∩ T ⁻¹' (Subtype.val '' A)) := by rw [hS_full, add_zero]
    rw [h2, h1]
  have hπ_sub_mp : MeasurePreserving π_sub μ_sub ν := hπ.comp hval_mp
  have hπ_sub_cont : Continuous π_sub := continuousOn_iff_continuous_domRestrict.mp hπ_cont
  have hconj_sub : Function.Semiconj π_sub T_sub S := fun p ↦ hconj p.val p.property
  have hfib_sub : ∀ y : Y, (π_sub ⁻¹' {y}).encard ≤ K := fun y ↦ by
    have himg : Subtype.val '' (π_sub ⁻¹' {y}) = {x : X | x ∈ S_dom ∧ π x = y} := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
        π_sub]
      exact ⟨fun ⟨p, hp, hpx⟩ ↦ hpx ▸ ⟨p.property, hp⟩, fun ⟨hxS, hπx⟩ ↦ ⟨⟨x, hxS⟩, hπx, rfl⟩⟩
    rw [← Subtype.val_injective.encard_image, himg]
    exact hfib y
  rw [← kolmogorovSinaiEntropy_restrict_subtype hS_dom hS_full hT hTS]
  exact @kolmogorovSinaiEntropy_eq_of_finiteToOne_factor S_dom Y _ _ _ _ _ _ _ _
    μ_sub hprob_sub hreg_sub ν _ T_sub S π_sub hT_sub hS hπ_sub_mp hconj_sub hπ_sub_cont
    K hK hfib_sub

end FiniteToOneFactor

end Dynamics
