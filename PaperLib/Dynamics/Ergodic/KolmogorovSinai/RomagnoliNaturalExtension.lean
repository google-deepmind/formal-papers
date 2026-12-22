module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ShapiraCoverEntropy

import Mathlib.MeasureTheory.Measure.MeasuredSets
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition
import TauCeti.MeasureTheory.Measure.ProjectiveLimit.Nat

/-!
# Romagnoli Open-Cover Measure Entropy and Natural Extension Lift

This module defines static cover entropy $H_\mu(\mathcal{V}) := \inf_{\xi \succ \mathcal{V}}
H_\mu(\xi)$ and Romagnoli's upper open-cover measure entropy
$h_\mu^+(f, \mathcal{U}) := \lim_{n \to \infty} \frac{1}{n} H_\mu(\mathcal{U}_f^{(n)})$, proves
subadditivity, Fekete convergence, and the iterate characterization
$h_\mu^+(f, \mathcal{U}) = \inf_{k \ge 1} \frac{1}{k} h_\mu^-(f^k, \mathcal{U}_f^{(k)})$, and
constructs the Rokhlin natural extension of an arbitrary (not necessarily invertible)
measure-preserving transformation on a standard Borel probability space via
`TauCeti.Measure.exists_map_frestrictLe_eq`, showing that:

- the lifted invertible system preserves probability, ergodicity, and Katok open-cover covering
  numbers $\mathcal{N}_{\hat\mu}^\delta(\hat{\mathcal{U}}^n) = \mathcal{N}_\mu^\delta(
  \mathcal{U}^n)$;
- Romagnoli's cover entropy is bounded above by the lifted open-cover measure entropy:
  $h_\mu^+(f, \mathcal{U}) \le h_{\hat\mu}^-(\hat f, \hat{\mathcal{U}})$.

## Main declarations

- `MeasureTheory.openCoverStaticEntropy`, `MeasureTheory.openCoverStaticEntropy_def`,
  `MeasureTheory.openCoverStaticEntropy_nonneg`,
  `MeasureTheory.openCoverStaticEntropy_le_partitionEntropy`,
  `MeasureTheory.openCoverStaticEntropy_le_log_card`,
  `MeasureTheory.openCoverStaticEntropy_dynSetCover_zero`,
  `MeasureTheory.MeasurePreserving.subadditive_openCoverStaticEntropy`
- `MeasureTheory.romagnoliOpenCoverEntropy`, `MeasureTheory.romagnoliOpenCoverEntropy_def`,
  `MeasureTheory.romagnoliOpenCoverEntropy_nonneg`,
  `MeasureTheory.MeasurePreserving.tendsto_openCoverStaticEntropy_div`,
  `MeasureTheory.romagnoliOpenCoverEntropy_le_div_openCoverStaticEntropy`,
  `MeasureTheory.romagnoliOpenCoverEntropy_le_log_card`,
  `MeasureTheory.MeasurePreserving.romagnoliOpenCoverEntropy_le_div_dynamicalPartitionEntropy_iter`,
  `MeasureTheory.MeasurePreserving.romagnoliOpenCoverEntropy_le_openCoverMeasureEntropy`,
  `MeasureTheory.MeasurePreserving.romagnoliOpenCoverEntropy_eq_iInf_openCoverMeasureEntropy_iter`
- `MeasureTheory.NatExtOrbit`, `MeasureTheory.natExtProj0`, `MeasureTheory.natExtEquiv`,
  `MeasureTheory.standardBorelSpace_natExtOrbit`, `MeasureTheory.exists_natExt_measure`,
  `MeasureTheory.katokOpenCoverMincard_natExt_eq`,
  `MeasureTheory.romagnoliOpenCoverEntropy_le_natExt_openCoverMeasureEntropy`
-/

@[expose] public section

open Dynamics ExpGrowth Filter Finset Function ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology symmDiff

namespace MeasureTheory

/-! ### Section 1: Disjointification and Set-Algebra Partition Approximation -/

section Helpers

variable {Ω : Type*}

private def disjointifyFin {m : ℕ} (f : Fin m → Set Ω) (r : Fin m) : Set Ω :=
  f r \ ⋃ (s : Fin m) (_ : s < r), f s

private lemma disjointifyFin_subset {m : ℕ} (f : Fin m → Set Ω) (r : Fin m) :
    disjointifyFin f r ⊆ f r := Set.sdiff_subset

private lemma disjointifyFin_pairwiseDisjoint {m : ℕ} (f : Fin m → Set Ω) :
    Pairwise (Disjoint on disjointifyFin f) := fun r₁ r₂ hne ↦ by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2 (Set.mem_iUnion₂.mpr ⟨r₁, hlt, hx₁.1⟩)
  · exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2 (Set.mem_iUnion₂.mpr ⟨r₂, hgt, hx₂.1⟩)

private lemma iUnion_disjointifyFin {m : ℕ} (f : Fin m → Set Ω) :
    (⋃ r : Fin m, disjointifyFin f r) = ⋃ r : Fin m, f r := by
  classical
  refine Set.Subset.antisymm (Set.iUnion_mono (disjointifyFin_subset f)) fun x hx ↦ ?_
  have hex : ∃ n : ℕ, ∃ hn : n < m, x ∈ f ⟨n, hn⟩ :=
    let ⟨r, hr⟩ := Set.mem_iUnion.mp hx; ⟨r.val, r.isLt, hr⟩
  refine Set.mem_iUnion.mpr ⟨⟨Nat.find hex, (Nat.find_spec hex).1⟩, (Nat.find_spec hex).2, ?_⟩
  simp only [Set.mem_iUnion, not_exists]
  exact fun s hs hxs ↦ Nat.not_lt.mpr (Nat.find_min' hex ⟨s.isLt, hxs⟩) hs

private lemma disjointifyFin_mem_algebra {m : ℕ} {𝒜 : Set (Set Ω)} (h𝒜 : IsSetAlgebra 𝒜)
    {f : Fin m → Set Ω} (hf : ∀ r, f r ∈ 𝒜) (r : Fin m) : disjointifyFin f r ∈ 𝒜 := by
  classical
  refine h𝒜.sdiff_mem (hf r) ?_
  rw [show (⋃ (s : Fin m) (_ : s < r), f s) = ⋃ s ∈ Finset.univ.filter (· < r), f s by ext; simp]
  exact h𝒜.biUnion_mem (Finset.univ.filter (· < r)) fun s _ ↦ hf s

private noncomputable def finpartitionOfDisjoint {ι : Type*} [Fintype ι] (F : ι → Set Ω)
    (hdisj : Pairwise (Disjoint on F)) (huniv : (⋃ i : ι, F i) = Set.univ) :
    Finpartition (Set.univ : Set Ω) := by
  classical
  exact Finpartition.ofErase (Finset.univ.image F)
    (Finset.supIndep_iff_pairwiseDisjoint.mpr fun s hs t ht hst ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht)
      exact hdisj fun h ↦ hst (congrArg F h))
    (by rw [Finset.sup_id_set_eq_sUnion, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.sUnion_range, huniv])

private lemma mem_parts_finpartitionOfDisjoint {ι : Type*} [Fintype ι] {F : ι → Set Ω}
    {hdisj : Pairwise (Disjoint on F)} {huniv : (⋃ i : ι, F i) = Set.univ} {E : Set Ω}
    (hE : E ∈ (finpartitionOfDisjoint F hdisj huniv).parts) : ∃ i : ι, F i = E := by
  classical
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hE).2; exact ⟨i, rfl⟩

private lemma sum_parts_finpartitionOfDisjoint {ι : Type*} [Fintype ι] {F : ι → Set Ω}
    {hdisj : Pairwise (Disjoint on F)} {huniv : (⋃ i : ι, F i) = Set.univ}
    (g : Set Ω → ℝ) (hg : g ∅ = 0) :
    ∑ E ∈ (finpartitionOfDisjoint F hdisj huniv).parts, g E = ∑ i : ι, g (F i) := by
  classical
  have heq : (finpartitionOfDisjoint F hdisj huniv).parts =
      (Finset.univ.filter fun i ↦ F i ≠ ∅).image F := by
    ext E; change E ∈ (Finset.univ.image F).erase ∅ ↔ _
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hE, i, h⟩ ↦ ⟨i, h ▸ hE, h⟩, fun ⟨i, hne, h⟩ ↦ ⟨h ▸ hne, i, h⟩⟩
  have hinj : Set.InjOn F ↑(Finset.univ.filter fun i ↦ F i ≠ ∅) := fun i h₁ j h₂ h12 ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    by_contra hne; have hd : Disjoint (F i) (F j) := hdisj hne; rw [h12] at hd
    exact h₂.2 (Set.bot_eq_empty ▸ disjoint_self.mp hd)
  rw [heq, Finset.sum_image hinj]; symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ F i ≠ ∅),
    Finset.sum_eq_zero (s := Finset.univ.filter fun i ↦ ¬F i ≠ ∅) fun i hi ↦ by
      rw [Classical.not_not.mp (Finset.mem_filter.mp hi).2, hg], add_zero]

private lemma sum_measureReal_inter_parts [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {P : Finpartition (Set.univ : Set Ω)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    {B : Set Ω} (hB : MeasurableSet B) :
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

private lemma condPartitionEntropy_eq_double_sum [MeasurableSpace Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] {P Q : Finpartition (Set.univ : Set Ω)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hQ : ∀ C ∈ Q.parts, MeasurableSet C) :
    condPartitionEntropy ν P Q =
      ∑ A ∈ P.parts, ∑ C ∈ Q.parts, ν.real C * Real.negMulLog (ν.real (A ∩ C) / ν.real C) := by
  classical
  have hinf : ∑ D ∈ (P ⊓ Q).parts, Real.negMulLog (ν.real D) =
      ∑ A ∈ P.parts, ∑ C ∈ Q.parts, Real.negMulLog (ν.real (A ∩ C)) := by
    have hdisj : ((P.parts ×ˢ Q.parts : Finset (Set Ω × Set Ω)) :
        Set (Set Ω × Set Ω)).PairwiseDisjoint (fun bc ↦ bc.1 ∩ bc.2) := fun bc₁ h₁ bc₂ h₂ hne ↦ by
      rcases ne_or_eq bc₁.1 bc₂.1 with h1 | h1
      · exact (P.disjoint (Finset.mem_product.mp h₁).1 (Finset.mem_product.mp h₂).1 h1).mono
          Set.inter_subset_left Set.inter_subset_left
      · exact (Q.disjoint (Finset.mem_product.mp h₁).2 (Finset.mem_product.mp h₂).2
          fun h2 ↦ hne (Prod.ext h1 h2)).mono Set.inter_subset_right Set.inter_subset_right
    have heq : (P ⊓ Q).parts = ((P.parts ×ˢ Q.parts).filter fun bc ↦ bc.1 ∩ bc.2 ≠ ∅).image
        (fun bc ↦ bc.1 ∩ bc.2) := by
      ext D; simp only [Finpartition.parts_inf, Finset.mem_erase, Set.bot_eq_empty,
        Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨hD, bc, hbc, h⟩ ↦ ⟨bc, ⟨hbc, h ▸ hD⟩, h⟩,
        fun ⟨bc, ⟨hbc, hne⟩, h⟩ ↦ ⟨h ▸ hne, bc, hbc, h⟩⟩
    have hinj : Set.InjOn (fun bc : Set Ω × Set Ω ↦ bc.1 ∩ bc.2)
        ↑((P.parts ×ˢ Q.parts).filter fun bc ↦ bc.1 ∩ bc.2 ≠ ∅) := fun bc₁ h₁ bc₂ h₂ h12 ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
      by_contra hne; have hd : Disjoint (bc₁.1 ∩ bc₁.2) (bc₂.1 ∩ bc₂.2) := hdisj h₁.1 h₂.1 hne
      dsimp only at h12; rw [h12] at hd; exact h₂.2 (Set.bot_eq_empty ▸ disjoint_self.mp hd)
    rw [heq, Finset.sum_image hinj, ← Finset.sum_product']; symm
    rw [← Finset.sum_filter_add_sum_filter_not (P.parts ×ˢ Q.parts) (fun bc ↦ bc.1 ∩ bc.2 ≠ ∅),
      Finset.sum_eq_zero (s := (P.parts ×ˢ Q.parts).filter fun bc ↦ ¬bc.1 ∩ bc.2 ≠ ∅)
        fun bc hbc ↦ by rw [Classical.not_not.mp (Finset.mem_filter.mp hbc).2]; simp, add_zero]
  rw [condPartitionEntropy_def, partitionEntropy_def, partitionEntropy_def, hinf, Finset.sum_comm]
  have hterm (C : Set Ω) (hC : C ∈ Q.parts) :
      ∑ A ∈ P.parts, Real.negMulLog (ν.real (A ∩ C)) =
        Real.negMulLog (ν.real C) +
          ∑ A ∈ P.parts, ν.real C * Real.negMulLog (ν.real (A ∩ C) / ν.real C) := by
    by_cases hC0 : ν.real C = 0
    · have hAC0 (A : Set Ω) : ν.real (A ∩ C) = 0 :=
        le_antisymm ((measureReal_mono Set.inter_subset_right).trans_eq hC0) measureReal_nonneg
      simp [hC0, hAC0]
    · have hexp (A : Set Ω) (_ : A ∈ P.parts) : Real.negMulLog (ν.real (A ∩ C)) =
          (ν.real (A ∩ C) / ν.real C) * Real.negMulLog (ν.real C) +
            ν.real C * Real.negMulLog (ν.real (A ∩ C) / ν.real C) := by
        conv_lhs => rw [show ν.real (A ∩ C) = ν.real C * (ν.real (A ∩ C) / ν.real C) from
          (mul_div_cancel₀ _ hC0).symm]
        exact Real.negMulLog_mul _ _
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
        sum_measureReal_inter_parts hP (hQ C hC), div_self hC0, one_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, add_sub_cancel_left, Finset.sum_comm]

/-- Disjointification of a finite measurable cover `𝒱` of `Set.univ` into a measurable finite
partition refining `𝒱` with at most `|𝒱|` parts (and parts lying inside any set algebra containing
`𝒱`). -/
theorem exists_finpartition_refining_algebra_card {𝒜 𝒱 : Set (Set Ω)} (h𝒜 : IsSetAlgebra 𝒜)
    (h𝒱_sub : 𝒱 ⊆ 𝒜) (h𝒱_fin : 𝒱.Finite) (h𝒱_cov : IsSetCover Set.univ 𝒱) :
    ∃ ξ : Finpartition (Set.univ : Set Ω), (ξ.parts : Set (Set Ω)) ⊆ 𝒜 ∧
      IsCoverRefinement (ξ.parts : Set (Set Ω)) 𝒱 ∧ ξ.parts.card ≤ h𝒱_fin.toFinset.card := by
  classical
  let s := h𝒱_fin.toFinset
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let D : Fin s.card → Set Ω := disjointifyFin (fun r ↦ (e r).val)
  have hD_univ : (⋃ r : Fin s.card, D r) = Set.univ := by
    rw [iUnion_disjointifyFin]
    exact Set.eq_univ_of_forall fun x ↦
      let ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp (h𝒱_cov (Set.mem_univ x))
      Set.mem_iUnion.mpr ⟨e.symm ⟨U, h𝒱_fin.mem_toFinset.mpr hU⟩, by simpa using hxU⟩
  refine ⟨finpartitionOfDisjoint D (disjointifyFin_pairwiseDisjoint _) hD_univ,
    fun C hC ↦ let ⟨r, hr⟩ := mem_parts_finpartitionOfDisjoint hC; hr ▸
      disjointifyFin_mem_algebra h𝒜 (fun j ↦ h𝒱_sub (h𝒱_fin.mem_toFinset.mp (e j).property)) r,
    fun C hC ↦ let ⟨r, hr⟩ := mem_parts_finpartitionOfDisjoint hC; hr ▸
      ⟨(e r).val, h𝒱_fin.mem_toFinset.mp (e r).property, disjointifyFin_subset _ r⟩,
    (Finset.card_le_card (Finset.erase_subset _ _)).trans
      (Finset.card_image_le.trans (by simp [s]))⟩

/-- Disjointification of a finite measurable cover `𝒱` of `Set.univ` into a measurable finite
partition refining `𝒱` with at most `|𝒱|` parts. -/
theorem exists_finpartition_refining_cover_card [MeasurableSpace Ω] {𝒱 : Set (Set Ω)}
    (h𝒱_fin : 𝒱.Finite) (h𝒱_meas : ∀ U ∈ 𝒱, MeasurableSet U) (h𝒱_cov : IsSetCover Set.univ 𝒱) :
    ∃ ξ : Finpartition (Set.univ : Set Ω), (∀ C ∈ ξ.parts, MeasurableSet C) ∧
      IsCoverRefinement (ξ.parts : Set (Set Ω)) 𝒱 ∧ ξ.parts.card ≤ h𝒱_fin.toFinset.card :=
  exists_finpartition_refining_algebra_card (𝒜 := {s : Set Ω | MeasurableSet s})
    { empty_mem := MeasurableSet.empty
      compl_mem := fun {_} h ↦ h.compl
      union_mem := fun {_ _} h₁ h₂ ↦ h₁.union h₂ } h𝒱_meas h𝒱_fin h𝒱_cov

/-- Given a generating set algebra `𝒜` containing a finite cover `𝒱` of `Set.univ`, any finite
measurable partition `ξ` refining `𝒱` can be approximated within `ε > 0` in conditional entropy
`H_ν(η | ξ) < ε` by a finite partition `η` whose parts lie in `𝒜` and refine `𝒱`. -/
theorem exists_algebra_condPartitionEntropy_lt [MeasurableSpace Ω] {𝒜 𝒱 : Set (Set Ω)}
    (h𝒜 : IsSetAlgebra 𝒜) (h𝒜_gen : MeasurableSpace.generateFrom 𝒜 = ‹MeasurableSpace Ω›)
    (h𝒱_sub : 𝒱 ⊆ 𝒜) (h𝒱_fin : 𝒱.Finite) (h𝒱_cov : IsSetCover Set.univ 𝒱)
    {ν : Measure Ω} [IsProbabilityMeasure ν] {ξ : Finpartition (Set.univ : Set Ω)}
    (hξ : ∀ C ∈ ξ.parts, MeasurableSet C) (href : IsCoverRefinement (ξ.parts : Set (Set Ω)) 𝒱)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : Finpartition (Set.univ : Set Ω), (η.parts : Set (Set Ω)) ⊆ 𝒜 ∧
      IsCoverRefinement (η.parts : Set (Set Ω)) 𝒱 ∧ condPartitionEntropy ν η ξ < ε := by
  classical
  have h𝒜_meas : ∀ ⦃A : Set Ω⦄, A ∈ 𝒜 → MeasurableSet A := fun A hA ↦
    h𝒜_gen ▸ MeasurableSpace.measurableSet_generateFrom hA
  let k := ξ.parts.card
  let eξ : Fin k ≃ ξ.parts := (Fintype.equivFinOfCardEq (Fintype.card_coe ξ.parts)).symm
  let s𝒱 := h𝒱_fin.toFinset; let m := s𝒱.card
  let e𝒱 : Fin m ≃ s𝒱 := (Fintype.equivFinOfCardEq (Fintype.card_coe s𝒱)).symm
  choose Uξ hUξ_mem hUξ_sub using fun i : Fin k ↦ href (eξ i).val (eξ i).property
  let D : Fin m → Set Ω := disjointifyFin (fun r ↦ (e𝒱 r).val)
  have hD_mem (r : Fin m) : D r ∈ 𝒜 :=
    disjointifyFin_mem_algebra h𝒜 (fun s ↦ h𝒱_sub (h𝒱_fin.mem_toFinset.mp (e𝒱 s).property)) r
  have hD_union : (⋃ r : Fin m, D r) = Set.univ := by
    rw [iUnion_disjointifyFin]
    exact Set.eq_univ_of_forall fun x ↦
      let ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp (h𝒱_cov (Set.mem_univ x))
      Set.mem_iUnion.mpr ⟨e𝒱.symm ⟨U, h𝒱_fin.mem_toFinset.mpr hU⟩, by simpa using hxU⟩
  have huniv_ne : (Set.univ : Set Ω) ≠ ⊥ := fun h ↦
    one_ne_zero ((measure_univ (μ := ν)).symm.trans (by rw [h, Set.bot_eq_empty, measure_empty]))
  have hk_pos : 0 < k := (ξ.parts_nonempty huniv_ne).card_pos
  have hk_rpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hkm_pos : (0 : ℝ) < (k + m : ℕ) := Nat.cast_pos.mpr (by omega)
  let ε' : ℝ := ε / ((k + m : ℕ) : ℝ); have hε' : 0 < ε' := div_pos hε hkm_pos
  obtain ⟨δ₁, hδ₁, hcont⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_negMulLog.continuousAt (x := 0)) (ε' / 2) (half_pos hε')
  let δ₀ : ℝ := min (ε' / 2) δ₁; have hδ₀ : 0 < δ₀ := lt_min (half_pos hε') hδ₁
  let δ : ℝ := δ₀ / (k : ℝ)
  have hcov : ∃ D₀ : Set (Set Ω), D₀.Countable ∧ D₀ ⊆ 𝒜 ∧ ν (⋃₀ D₀)ᶜ = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr h𝒜.univ_mem, by simp⟩
  choose A₀ hA₀_mem hA₀_lt using fun i : Fin k ↦
    exists_measure_symmDiff_lt_of_generateFrom_isSetRing h𝒜.isSetRing hcov h𝒜_gen.symm
      (hξ (eξ i).val (eξ i).property) (ENNReal.ofReal_pos.mpr (div_pos hδ₀ hk_rpos))
  let A : Fin k → Set Ω := fun i ↦ A₀ i ∩ Uξ i
  have hA_mem (i : Fin k) : A i ∈ 𝒜 := h𝒜.inter_mem (hA₀_mem i) (h𝒱_sub (hUξ_mem i))
  have hA_lt (i : Fin k) : ν.real ((eξ i).val ∆ A i) < δ :=
    ENNReal.toReal_lt_of_lt_ofReal ((measure_mono (fun x hx ↦ by
      simp only [Set.mem_symmDiff, Set.mem_inter_iff, A] at hx ⊢
      rcases hx with ⟨hxC, hnot⟩ | ⟨⟨hxA0, _⟩, hnotC⟩
      · exact Or.inr ⟨hxC, fun hxA0 ↦ hnot ⟨hxA0, hUξ_sub i hxC⟩⟩
      · exact Or.inl ⟨hxA0, hnotC⟩)).trans_lt (hA₀_lt i))
  let B : Fin k → Set Ω := disjointifyFin A; let Rrem : Set Ω := (⋃ i : Fin k, A i)ᶜ
  let F : Fin k ⊕ Fin m → Set Ω := Sum.elim B (fun r ↦ Rrem ∩ D r)
  have hB_mem (i : Fin k) : B i ∈ 𝒜 := disjointifyFin_mem_algebra h𝒜 hA_mem i
  have hR_mem : Rrem ∈ 𝒜 := h𝒜.compl_mem (by
    rw [show (⋃ i : Fin k, A i) = ⋃ i ∈ (Finset.univ : Finset (Fin k)), A i by ext x; simp]
    exact h𝒜.biUnion_mem Finset.univ fun i _ ↦ hA_mem i)
  have hF_mem (z : Fin k ⊕ Fin m) : F z ∈ 𝒜 :=
    Sum.casesOn z hB_mem (fun r ↦ h𝒜.inter_mem hR_mem (hD_mem r))
  have hF_disj : Pairwise (Disjoint on F) := by
    rintro (i₁ | r₁) (i₂ | r₂) hne
    · exact disjointifyFin_pairwiseDisjoint A fun h ↦ hne (congrArg Sum.inl h)
    · exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
        hx₂.1 (Set.mem_iUnion.mpr ⟨i₁, disjointifyFin_subset A i₁ hx₁⟩)
    · exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
        hx₁.1 (Set.mem_iUnion.mpr ⟨i₂, disjointifyFin_subset A i₂ hx₂⟩)
    · exact (disjointifyFin_pairwiseDisjoint _ fun h ↦ hne (congrArg Sum.inr h)).mono
        Set.inter_subset_right Set.inter_subset_right
  have hF_union : (⋃ z : Fin k ⊕ Fin m, F z) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    by_cases hxA : x ∈ ⋃ i : Fin k, A i
    · rw [← iUnion_disjointifyFin A] at hxA; obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxA
      exact Set.mem_iUnion.mpr ⟨Sum.inl i, hi⟩
    · obtain ⟨r, hr⟩ := Set.mem_iUnion.mp (hD_union.symm ▸ Set.mem_univ x)
      exact Set.mem_iUnion.mpr ⟨Sum.inr r, hxA, hr⟩
  let η := finpartitionOfDisjoint F hF_disj hF_union
  have hη_sub : (η.parts : Set (Set Ω)) ⊆ 𝒜 := fun E hE ↦
    let ⟨z, hz⟩ := mem_parts_finpartitionOfDisjoint hE; hz ▸ hF_mem z
  have hη_ref : IsCoverRefinement (η.parts : Set (Set Ω)) 𝒱 := fun E hE ↦ by
    obtain ⟨z, rfl⟩ := mem_parts_finpartitionOfDisjoint hE
    cases z with
    | inl i => exact ⟨Uξ i, hUξ_mem i, (disjointifyFin_subset A i).trans Set.inter_subset_right⟩
    | inr r => exact ⟨(e𝒱 r).val, h𝒱_fin.mem_toFinset.mp (e𝒱 r).property,
        Set.inter_subset_right.trans (disjointifyFin_subset _ r)⟩
  have hbiUnion_lt {S : Set Ω} (hS : S ⊆ ⋃ j : Fin k, ((eξ j).val ∆ A j)) : ν.real S < δ₀ := by
    have hsum : ∑ j : Fin k, ν.real ((eξ j).val ∆ A j) < δ₀ :=
      ((Finset.sum_lt_sum_of_nonempty ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩ fun j _ ↦ hA_lt j).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])).trans_eq
        (mul_div_cancel₀ _ hk_rpos.ne')
    have h1 : (⋃ j : Fin k, ((eξ j).val ∆ A j)) =
        ⋃ j ∈ (Finset.univ : Finset (Fin k)), ((eξ j).val ∆ A j) := by ext x; simp
    exact ((measureReal_mono hS).trans (h1 ▸ measureReal_biUnion_finset_le _ _)).trans_lt hsum
  have hB_symm (i : Fin k) : ν.real (B i ∆ (eξ i).val) < δ₀ := hbiUnion_lt fun x hx ↦ by
    simp only [Set.mem_symmDiff, Set.mem_sdiff, Set.mem_iUnion, B, disjointifyFin] at hx ⊢
    rcases hx with ⟨⟨hxAi, _⟩, hnotCi⟩ | ⟨hxCi, hnotBi⟩
    · exact ⟨i, Or.inr ⟨hxAi, hnotCi⟩⟩
    · by_cases hxAi : x ∈ A i
      · have hex : ∃ j : Fin k, j < i ∧ x ∈ A j := by
          by_contra hnone; push Not at hnone; exact hnotBi ⟨hxAi, by simpa using hnone⟩
        obtain ⟨j, hji, hxAj⟩ := hex
        exact ⟨j, Or.inr ⟨hxAj, Set.disjoint_left.mp (ξ.disjoint (eξ i).property (eξ j).property
          fun h ↦ (ne_of_lt hji).symm (eξ.injective (Subtype.ext h))) hxCi⟩⟩
      · exact ⟨i, Or.inl ⟨hxCi, hxAi⟩⟩
  have hR_lt : ν.real Rrem < δ₀ := hbiUnion_lt fun x hx ↦ by
    have hsup : (⋃ C ∈ ξ.parts, C) = Set.univ := by
      simpa [Finset.sup_id_set_eq_sUnion] using ξ.sup_parts
    obtain ⟨C, hC, hxC⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
    let i := eξ.symm ⟨C, hC⟩
    exact Set.mem_iUnion.mpr ⟨i, Or.inl ⟨by simpa [i] using hxC,
      fun h ↦ hx (Set.mem_iUnion.mpr ⟨i, h⟩)⟩⟩
  have hnml_small {E : Set Ω} (hE : ν.real E < δ₀) : Real.negMulLog (ν.real E) < ε' / 2 := by
    have hd := hcont (x := ν.real E) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
      exact hE.trans_le (min_le_right _ _))
    rw [Real.dist_eq, Real.negMulLog_zero, sub_zero] at hd; exact (le_abs_self _).trans_lt hd
  have hsum_le_nml {E : Set Ω} (hE : MeasurableSet E) :
      ∑ C ∈ ξ.parts, ν.real C * Real.negMulLog (ν.real (E ∩ C) / ν.real C) ≤
        Real.negMulLog (ν.real E) := by
    have hw1 : ∑ C ∈ ξ.parts, ν.real C = 1 := by
      simpa [Measure.real] using sum_measureReal_inter_parts (μ := ν) hξ MeasurableSet.univ
    have hj := Real.concaveOn_negMulLog.le_map_sum
      (p := fun C ↦ ν.real (E ∩ C) / ν.real C) (fun _ _ ↦ measureReal_nonneg) hw1
      (fun _ _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg)
    simp only [smul_eq_mul] at hj
    have hsum_EC : ∑ C ∈ ξ.parts, ν.real C * (ν.real (E ∩ C) / ν.real C) = ν.real E := by
      rw [Finset.sum_congr rfl fun C _ ↦ (by
        by_cases hC0 : ν.real C = 0
        · have hEC0 : ν.real (E ∩ C) = 0 :=
            le_antisymm ((measureReal_mono Set.inter_subset_right).trans_eq hC0) measureReal_nonneg
          rw [hC0, hEC0, zero_mul]
        · exact mul_div_cancel₀ _ hC0 : ν.real C * (ν.real (E ∩ C) / ν.real C) = ν.real (E ∩ C))]
      simpa only [Set.inter_comm] using sum_measureReal_inter_parts (μ := ν) hξ hE
    rwa [hsum_EC] at hj
  have hterm_lt (z : Fin k ⊕ Fin m) :
      ∑ C ∈ ξ.parts, ν.real C * Real.negMulLog (ν.real (F z ∩ C) / ν.real C) < ε' := by
    cases z with
    | inl i =>
      dsimp only [F, Sum.elim_inl]
      have hsplit : ∑ C ∈ ξ.parts, ν.real C * Real.negMulLog (ν.real (B i ∩ C) / ν.real C) =
          ν.real (eξ i).val * Real.negMulLog (ν.real (B i ∩ (eξ i).val) / ν.real (eξ i).val) +
            ∑ C ∈ ξ.parts,
              ν.real C * Real.negMulLog (ν.real ((B i \ (eξ i).val) ∩ C) / ν.real C) := by
        rw [← Finset.add_sum_erase _ _ (eξ i).property,
          ← Finset.add_sum_erase _ _ (eξ i).property,
          Set.sdiff_inter_self, measureReal_empty, zero_div, Real.negMulLog_zero, mul_zero,
          zero_add]
        congr 1; refine Finset.sum_congr rfl fun C hC ↦ ?_
        have hdisj := ξ.disjoint (Finset.mem_erase.mp hC).2 (eξ i).property
          (Finset.mem_erase.mp hC).1
        rw [show (B i \ (eξ i).val) ∩ C = B i ∩ C by
          ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff]
          exact ⟨fun ⟨⟨hxB, _⟩, hxC⟩ ↦ ⟨hxB, hxC⟩,
            fun ⟨hxB, hxC⟩ ↦ ⟨⟨hxB, Set.disjoint_left.mp hdisj hxC⟩, hxC⟩⟩]
      have hfirst :
          ν.real (eξ i).val * Real.negMulLog (ν.real (B i ∩ (eξ i).val) / ν.real (eξ i).val) ≤
            ν.real (B i ∆ (eξ i).val) := by
        by_cases hC0 : ν.real (eξ i).val = 0
        · rw [hC0, zero_mul]; exact measureReal_nonneg
        · have h1 := mul_le_mul_of_nonneg_left (Real.negMulLog_le_one_sub_self
            (div_nonneg (measureReal_nonneg (μ := ν) (s := B i ∩ (eξ i).val))
              (measureReal_nonneg (μ := ν) (s := (eξ i).val))))
            (measureReal_nonneg (μ := ν) (s := (eξ i).val))
          rw [mul_sub, mul_one, mul_div_cancel₀ _ hC0,
            show ν.real (eξ i).val - ν.real (B i ∩ (eξ i).val) =
              ν.real ((eξ i).val \ B i) by
                rw [← measureReal_inter_add_sdiff (μ := ν) (s := (eξ i).val)
                  (h𝒜_meas (hB_mem i)), Set.inter_comm, add_sub_cancel_left]] at h1
          exact h1.trans (measureReal_mono fun _ hx ↦ Or.inr hx)
      have hsec := hsum_le_nml ((h𝒜_meas (hB_mem i)).diff (hξ _ (eξ i).property))
      have h2 := hnml_small ((measureReal_mono (s₁ := B i \ (eξ i).val) (s₂ := B i ∆ (eξ i).val)
        fun _ hx ↦ Or.inl hx).trans_lt (hB_symm i))
      linarith [(hB_symm i).trans_le (min_le_left (ε' / 2) δ₁)]
    | inr r =>
      have h1 := hsum_le_nml (h𝒜_meas (hF_mem (Sum.inr r)))
      dsimp only [F, Sum.elim_inr] at h1 ⊢
      have h2 := hnml_small ((measureReal_mono (Set.inter_subset_left (t := D r))).trans_lt hR_lt)
      linarith
  refine ⟨η, hη_sub, hη_ref, ?_⟩
  rw [condPartitionEntropy_eq_double_sum (fun _ hE ↦ h𝒜_meas (hη_sub hE)) hξ,
    sum_parts_finpartitionOfDisjoint _ (by simp)]
  exact (Finset.sum_lt_sum_of_nonempty ⟨Sum.inl ⟨0, hk_pos⟩, Finset.mem_univ _⟩
    fun z _ ↦ hterm_lt z).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hkm_pos.ne'])

end Helpers

/-! ### Section 2: Static Cover Entropy and Romagnoli's Upper Open-Cover Entropy -/

section RomagnoliBasic

variable {X : Type*} [MeasurableSpace X]

/-- **Static open-cover (or measurable-cover) entropy** $H_\mu(\mathcal{V})$: the infimum of
Shannon partition entropies $H_\mu(\xi)$ over all finite measurable partitions $\xi$ of `Set.univ`
refining the cover $\mathcal{V}$. -/
noncomputable def openCoverStaticEntropy (μ : Measure X) (𝒱 : Set (Set X)) : ℝ :=
  sInf {v : ℝ | ∃ ξ : Finpartition (Set.univ : Set X),
    (∀ C ∈ ξ.parts, MeasurableSet C) ∧
      IsCoverRefinement (ξ.parts : Set (Set X)) 𝒱 ∧ v = partitionEntropy μ ξ}

/-- Definitional expansion of `MeasureTheory.openCoverStaticEntropy`. -/
lemma openCoverStaticEntropy_def (μ : Measure X) (𝒱 : Set (Set X)) :
    openCoverStaticEntropy μ 𝒱 =
      sInf {v : ℝ | ∃ ξ : Finpartition (Set.univ : Set X),
        (∀ C ∈ ξ.parts, MeasurableSet C) ∧
          IsCoverRefinement (ξ.parts : Set (Set X)) 𝒱 ∧ v = partitionEntropy μ ξ} := rfl

/-- Static cover entropy is nonnegative on any probability space. -/
theorem openCoverStaticEntropy_nonneg (μ : Measure X) [IsProbabilityMeasure μ] (𝒱 : Set (Set X)) :
    0 ≤ openCoverStaticEntropy μ 𝒱 :=
  Real.sInf_nonneg fun _ ⟨ξ, _, _, hξ⟩ ↦ hξ ▸ partitionEntropy_nonneg ξ

/-- Any finite measurable partition $\xi$ refining $\mathcal{V}$ gives an upper bound
$H_\mu(\mathcal{V}) \le H_\mu(\xi)$. -/
theorem openCoverStaticEntropy_le_partitionEntropy (μ : Measure X) [IsProbabilityMeasure μ]
    {𝒱 : Set (Set X)} {ξ : Finpartition (Set.univ : Set X)}
    (hξ : ∀ C ∈ ξ.parts, MeasurableSet C) (href : IsCoverRefinement (ξ.parts : Set (Set X)) 𝒱) :
    openCoverStaticEntropy μ 𝒱 ≤ partitionEntropy μ ξ :=
  csInf_le ⟨0, fun _ ⟨η, _, _, hη⟩ ↦ hη ▸ partitionEntropy_nonneg η⟩ ⟨ξ, hξ, href, rfl⟩

/-- Static cover entropy of a finite measurable cover $\mathcal{V}$ of `Set.univ` is at most
$\log |\mathcal{V}|$. -/
theorem openCoverStaticEntropy_le_log_card {μ : Measure X} [IsProbabilityMeasure μ]
    {𝒱 : Set (Set X)} (h𝒱_fin : 𝒱.Finite) (h𝒱_meas : ∀ U ∈ 𝒱, MeasurableSet U)
    (h𝒱_cov : IsSetCover Set.univ 𝒱) :
    openCoverStaticEntropy μ 𝒱 ≤ Real.log h𝒱_fin.toFinset.card := by
  obtain ⟨ξ, hξ, href, hcard⟩ := exists_finpartition_refining_cover_card h𝒱_fin h𝒱_meas h𝒱_cov
  have huniv_ne : (Set.univ : Set X) ≠ ⊥ := fun h ↦
    one_ne_zero ((measure_univ (μ := μ)).symm.trans (by rw [h, Set.bot_eq_empty, measure_empty]))
  have hξ_pos : (0 : ℝ) < ξ.parts.card := Nat.cast_pos.mpr (ξ.parts_nonempty huniv_ne).card_pos
  exact ((openCoverStaticEntropy_le_partitionEntropy μ hξ href).trans
    (partitionEntropy_le_log_card hξ)).trans (Real.log_le_log hξ_pos (Nat.cast_le.mpr hcard))

/-- The trivial singleton cover `{Set.univ}` has static cover entropy `0`. -/
@[simp]
theorem openCoverStaticEntropy_singleton_univ (μ : Measure X) [IsProbabilityMeasure μ] :
    openCoverStaticEntropy μ {Set.univ} = 0 :=
  le_antisymm
    ((openCoverStaticEntropy_le_partitionEntropy μ
      (fun _ hC ↦ Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hC) ▸ .univ)
      (fun _ hC ↦ ⟨Set.univ, by simp, Finset.mem_singleton.mp
        (Finpartition.parts_top_subset Set.univ hC) ▸ Set.Subset.rfl⟩)).trans_eq
      partitionEntropy_top)
    (openCoverStaticEntropy_nonneg μ _)

/-- At horizon `0`, `dynSetCover f 𝒰 0 = {Set.univ}` has static cover entropy `0`. -/
theorem openCoverStaticEntropy_dynSetCover_zero (f : X → X) (μ : Measure X)
    [IsProbabilityMeasure μ] (𝒰 : Set (Set X)) :
    openCoverStaticEntropy μ (dynSetCover f 𝒰 0) = 0 := by
  simp

omit [MeasurableSpace X] in
/-- Finiteness of iterated dynamical covers `dynSetCover f 𝒰 n`. -/
lemma dynSetCover_finite {f : X → X} {𝒰 : Set (Set X)} (h𝒰_fin : 𝒰.Finite) (n : ℕ) :
    (dynSetCover f 𝒰 n).Finite := by
  cases n with
  | zero => exact Set.finite_singleton Set.univ
  | succ n =>
    have : Finite 𝒰 := h𝒰_fin.to_subtype
    exact (Set.finite_range fun u : Fin (n + 1) → 𝒰 ↦
        ⋂ k : Fin (n + 1), f^[k.val] ⁻¹' (u k).val).subset
      fun _ ⟨A, hA, hE⟩ ↦ ⟨fun k ↦ ⟨A k, hA k⟩, hE.symm⟩

/-- Measurability of parts of iterated dynamical covers `dynSetCover f 𝒰 n`. -/
lemma dynSetCover_measurable {f : X → X} (hf : Measurable f) {𝒰 : Set (Set X)}
    (h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U) (n : ℕ) :
    ∀ E ∈ dynSetCover f 𝒰 n, MeasurableSet E := by
  cases n with
  | zero => rintro E hE; rw [dynSetCover_zero, Set.mem_singleton_iff] at hE; exact hE ▸ .univ
  | succ n =>
    rintro E ⟨A, hA, rfl⟩
    exact MeasurableSet.iInter fun k ↦ (hf.iterate k.val) (h𝒰_meas _ (hA k))

omit [MeasurableSpace X] in
private lemma finpartition_inf_refines_dynSetCover_add {f : X → X} {𝒰 : Set (Set X)}
    {m n : ℕ} {ξ₁ ξ₂ : Finpartition (Set.univ : Set X)}
    (h₁ : IsCoverRefinement (ξ₁.parts : Set (Set X)) (dynSetCover f 𝒰 m))
    (h₂ : IsCoverRefinement (ξ₂.parts : Set (Set X)) (coverPreimage (f^[m]) (dynSetCover f 𝒰 n))) :
    IsCoverRefinement ((ξ₁ ⊓ ξ₂).parts : Set (Set X)) (dynSetCover f 𝒰 (m + n)) := by
  cases m with
  | zero =>
    rw [zero_add]; intro C hC
    obtain ⟨B, hB, hCB⟩ := (inf_le_right : ξ₁ ⊓ ξ₂ ≤ ξ₂) hC
    obtain ⟨_, ⟨E, hE, rfl⟩, hBE⟩ := h₂ B hB
    exact ⟨E, hE, hCB.trans (by simpa using hBE)⟩
  | succ m =>
    cases n with
    | zero =>
      rw [add_zero]; intro C hC
      obtain ⟨A, hA, hCA⟩ := (inf_le_left : ξ₁ ⊓ ξ₂ ≤ ξ₁) hC
      obtain ⟨E, hE, hAE⟩ := h₁ A hA; exact ⟨E, hE, hCA.trans hAE⟩
    | succ n =>
      intro C hC
      obtain ⟨A, hA, hCA⟩ := (inf_le_left : ξ₁ ⊓ ξ₂ ≤ ξ₁) hC
      obtain ⟨B, hB, hCB⟩ := (inf_le_right : ξ₁ ⊓ ξ₂ ≤ ξ₂) hC
      obtain ⟨E₁, hE₁, hAE₁⟩ := h₁ A hA
      obtain ⟨_, ⟨E₂, hE₂, rfl⟩, hBE₂⟩ := h₂ B hB
      obtain ⟨U, hU, rfl⟩ := mem_dynSetCover_succ_iff.mp hE₁
      obtain ⟨V, hV, rfl⟩ := mem_dynSetCover_succ_iff.mp hE₂
      let W : Fin (m + 1 + n + 1) → Set X := fun k ↦
        if hk : k.val < m + 1 then U ⟨k.val, hk⟩ else V ⟨k.val - (m + 1), by omega⟩
      refine ⟨⋂ k : Fin (m + 1 + n + 1), f^[k.val] ⁻¹' W k,
        mem_dynSetCover_succ_iff.mpr ⟨W, fun k ↦ by dsimp only [W]; split_ifs <;> simp [hU, hV],
          rfl⟩, fun x hxC ↦ Set.mem_iInter.mpr fun k ↦ ?_⟩
      dsimp only [W]; split_ifs with hk
      · exact Set.mem_iInter.mp (hAE₁ (hCA hxC)) ⟨k.val, hk⟩
      · have hxB := Set.mem_iInter.mp (hBE₂ (hCB hxC)) ⟨k.val - (m + 1), by omega⟩
        simp only [Set.mem_preimage, ← Function.iterate_add_apply] at hxB ⊢
        rwa [Nat.sub_add_cancel (Nat.le_of_not_lt hk)] at hxB

omit [MeasurableSpace X] in
private lemma finpartition_preimage_refines_coverPreimage {Y Z : Type*} {φ : Y → Z}
    {ξ : Finpartition (Set.univ : Set Z)} {𝒱 : Set (Set Z)}
    (href : IsCoverRefinement (ξ.parts : Set (Set Z)) 𝒱) :
    IsCoverRefinement ((ξ.preimage φ).parts : Set (Set Y)) (coverPreimage φ 𝒱) := fun _ hC ↦ by
  obtain ⟨_, A, hA, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hC
  obtain ⟨U, hU, hAU⟩ := href A hA; exact ⟨φ ⁻¹' U, ⟨U, hU, rfl⟩, Set.preimage_mono hAU⟩

/-- Subadditivity of $n \mapsto H_\mu(\mathcal{U}_f^{(n)})$ for a measure-preserving
transformation $f$ and finite measurable cover $\mathcal{U}$ of `Set.univ`. -/
theorem MeasurePreserving.subadditive_openCoverStaticEntropy {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → X} (hf : MeasurePreserving f μ μ)
    {𝒰 : Set (Set X)} (h𝒰_fin : 𝒰.Finite) (h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U)
    (h𝒰_cov : IsSetCover Set.univ 𝒰) :
    Subadditive fun n : ℕ ↦ openCoverStaticEntropy μ (dynSetCover f 𝒰 n) := by
  intro m n; dsimp only
  have hpair (ξ₁ ξ₂ : Finpartition (Set.univ : Set X))
      (hξ₁ : ∀ C ∈ ξ₁.parts, MeasurableSet C) (href₁ : IsCoverRefinement (ξ₁.parts : Set (Set X))
        (dynSetCover f 𝒰 m))
      (hξ₂ : ∀ C ∈ ξ₂.parts, MeasurableSet C) (href₂ : IsCoverRefinement (ξ₂.parts : Set (Set X))
        (dynSetCover f 𝒰 n)) :
      openCoverStaticEntropy μ (dynSetCover f 𝒰 (m + n)) ≤
        partitionEntropy μ ξ₁ + partitionEntropy μ ξ₂ := by
    have hpre_meas : ∀ C ∈ (ξ₂.preimage (f^[m])).parts, MeasurableSet C := fun _ hC ↦
      Finpartition.measurableSet_of_mem_preimage hξ₂ (hf.iterate m).measurable hC
    calc openCoverStaticEntropy μ (dynSetCover f 𝒰 (m + n))
        ≤ partitionEntropy μ (ξ₁ ⊓ ξ₂.preimage (f^[m])) :=
          openCoverStaticEntropy_le_partitionEntropy μ
            (fun _ hC ↦ Finpartition.measurableSet_of_mem_inf hξ₁ hpre_meas hC)
            (finpartition_inf_refines_dynSetCover_add href₁
              (finpartition_preimage_refines_coverPreimage href₂))
      _ ≤ partitionEntropy μ ξ₁ + partitionEntropy μ (ξ₂.preimage (f^[m])) :=
          partitionEntropy_inf_le_add hξ₁ hpre_meas
      _ = partitionEntropy μ ξ₁ + partitionEntropy μ ξ₂ := by
          rw [(hf.iterate m).partitionEntropy_preimage hξ₂]
  obtain ⟨ξ₁₀, hξ₁₀, href₁₀, _⟩ := exists_finpartition_refining_cover_card
    (dynSetCover_finite h𝒰_fin m) (dynSetCover_measurable hf.measurable h𝒰_meas m)
    (h𝒰_cov.dynSetCover_univ Set.univ m)
  obtain ⟨ξ₂₀, hξ₂₀, href₂₀, _⟩ := exists_finpartition_refining_cover_card
    (dynSetCover_finite h𝒰_fin n) (dynSetCover_measurable hf.measurable h𝒰_meas n)
    (h𝒰_cov.dynSetCover_univ Set.univ n)
  have h1 (ξ₁ : Finpartition (Set.univ : Set X)) (hξ₁ : ∀ C ∈ ξ₁.parts, MeasurableSet C)
      (href₁ : IsCoverRefinement (ξ₁.parts : Set (Set X)) (dynSetCover f 𝒰 m)) :
      openCoverStaticEntropy μ (dynSetCover f 𝒰 (m + n)) - partitionEntropy μ ξ₁ ≤
        openCoverStaticEntropy μ (dynSetCover f 𝒰 n) := by
    conv_rhs => rw [openCoverStaticEntropy_def]
    refine le_csInf ⟨_, ξ₂₀, hξ₂₀, href₂₀, rfl⟩ ?_
    rintro _ ⟨ξ₂, hξ₂, href₂, rfl⟩; linarith [hpair ξ₁ ξ₂ hξ₁ href₁ hξ₂ href₂]
  have h2 : openCoverStaticEntropy μ (dynSetCover f 𝒰 (m + n)) -
      openCoverStaticEntropy μ (dynSetCover f 𝒰 n) ≤
      openCoverStaticEntropy μ (dynSetCover f 𝒰 m) := by
    conv_rhs => rw [openCoverStaticEntropy_def]
    refine le_csInf ⟨_, ξ₁₀, hξ₁₀, href₁₀, rfl⟩ ?_
    rintro _ ⟨ξ₁, hξ₁, href₁, rfl⟩; linarith [h1 ξ₁ hξ₁ href₁]
  linarith

/-- **Romagnoli's upper open-cover measure entropy** $h_\mu^+(f, \mathcal{U}) :=
\inf_{n \ge 1} \frac{1}{n} H_\mu(\mathcal{U}_f^{(n)})$, which equals
$\lim_{n \to \infty} \frac{1}{n} H_\mu(\mathcal{U}_f^{(n)})$ by Fekete's subadditive lemma. -/
noncomputable def romagnoliOpenCoverEntropy (f : X → X) (μ : Measure X)
    (𝒰 : Set (Set X)) : ℝ :=
  sInf ((fun n : ℕ ↦ openCoverStaticEntropy μ (dynSetCover f 𝒰 n) / (n : ℝ)) '' Set.Ici 1)

/-- Definitional expansion of `MeasureTheory.romagnoliOpenCoverEntropy`. -/
lemma romagnoliOpenCoverEntropy_def (f : X → X) (μ : Measure X) (𝒰 : Set (Set X)) :
    romagnoliOpenCoverEntropy f μ 𝒰 =
      sInf ((fun n : ℕ ↦ openCoverStaticEntropy μ (dynSetCover f 𝒰 n) / (n : ℝ)) '' Set.Ici 1) :=
  rfl

/-- Romagnoli's open-cover entropy is nonnegative on any probability space. -/
theorem romagnoliOpenCoverEntropy_nonneg (f : X → X) (μ : Measure X) [IsProbabilityMeasure μ]
    (𝒰 : Set (Set X)) : 0 ≤ romagnoliOpenCoverEntropy f μ 𝒰 :=
  le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ fun _ ⟨n, _, h⟩ ↦
    h ▸ div_nonneg (openCoverStaticEntropy_nonneg μ _) (Nat.cast_nonneg n)

private lemma bddBelow_range_openCoverStaticEntropy_div (f : X → X) (μ : Measure X)
    [IsProbabilityMeasure μ] (𝒰 : Set (Set X)) :
    BddBelow (Set.range fun n : ℕ ↦ openCoverStaticEntropy μ (dynSetCover f 𝒰 n) / (n : ℝ)) :=
  ⟨0, by
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (openCoverStaticEntropy_nonneg μ _) (Nat.cast_nonneg n)⟩

/-- **Fekete convergence for Romagnoli's open-cover entropy**:
$\lim_{n \to \infty} \frac{1}{n} H_\mu(\mathcal{U}_f^{(n)}) = h_\mu^+(f, \mathcal{U})$. -/
theorem MeasurePreserving.tendsto_openCoverStaticEntropy_div {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → X} (hf : MeasurePreserving f μ μ)
    {𝒰 : Set (Set X)} (h𝒰_fin : 𝒰.Finite) (h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U)
    (h𝒰_cov : IsSetCover Set.univ 𝒰) :
    Tendsto (fun n : ℕ ↦ openCoverStaticEntropy μ (dynSetCover f 𝒰 n) / (n : ℝ))
      atTop (𝓝 (romagnoliOpenCoverEntropy f μ 𝒰)) := by
  have ht := (hf.subadditive_openCoverStaticEntropy h𝒰_fin h𝒰_meas h𝒰_cov).tendsto_lim
    (bddBelow_range_openCoverStaticEntropy_div f μ 𝒰)
  rwa [Subadditive.lim, ← romagnoliOpenCoverEntropy_def] at ht

/-- For every $k \ge 1$, $h_\mu^+(f, \mathcal{U}) \le \frac{1}{k} H_\mu(\mathcal{U}_f^{(k)})$. -/
theorem romagnoliOpenCoverEntropy_le_div_openCoverStaticEntropy (f : X → X) (μ : Measure X)
    [IsProbabilityMeasure μ] (𝒰 : Set (Set X)) {k : ℕ} (hk : 1 ≤ k) :
    romagnoliOpenCoverEntropy f μ 𝒰 ≤
      openCoverStaticEntropy μ (dynSetCover f 𝒰 k) / (k : ℝ) :=
  csInf_le ((bddBelow_range_openCoverStaticEntropy_div f μ 𝒰).mono (Set.image_subset_range _ _))
    ⟨k, Set.mem_Ici.mpr hk, rfl⟩

/-- For any finite measurable cover $\mathcal{U}$ of `Set.univ`,
$h_\mu^+(f, \mathcal{U}) \le \log |\mathcal{U}|$. -/
theorem romagnoliOpenCoverEntropy_le_log_card (f : X → X) {μ : Measure X}
    [IsProbabilityMeasure μ] {𝒰 : Set (Set X)} (h𝒰_fin : 𝒰.Finite)
    (h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U) (h𝒰_cov : IsSetCover Set.univ 𝒰) :
    romagnoliOpenCoverEntropy f μ 𝒰 ≤ Real.log h𝒰_fin.toFinset.card :=
  ((romagnoliOpenCoverEntropy_le_div_openCoverStaticEntropy f μ 𝒰 le_rfl).trans_eq
    (by rw [Nat.cast_one, div_one, dynSetCover_one])).trans
    (openCoverStaticEntropy_le_log_card h𝒰_fin h𝒰_meas h𝒰_cov)

omit [MeasurableSpace X] in
/-- If `ξ` refines `dynSetCover f 𝒰 k`, then `ξ.dynamicalRefinement (f^[k]) q` refines
`dynSetCover f 𝒰 (q * k)`. -/
lemma dynamicalRefinement_iterate_refines_dynSetCover_mul {f : X → X} {𝒰 : Set (Set X)}
    {k : ℕ} {ξ : Finpartition (Set.univ : Set X)}
    (href : IsCoverRefinement (ξ.parts : Set (Set X)) (dynSetCover f 𝒰 k)) (q : ℕ) :
    IsCoverRefinement ((ξ.dynamicalRefinement (f^[k]) q).parts : Set (Set X))
      (dynSetCover f 𝒰 (q * k)) := by
  induction q with
  | zero =>
    rw [zero_mul, Finpartition.dynamicalRefinement_zero, dynSetCover_zero]
    exact fun C hC ↦ ⟨Set.univ, Set.mem_singleton _,
      Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hC) ▸ Set.Subset.rfl⟩
  | succ q ih =>
    rw [Finpartition.dynamicalRefinement_succ, Nat.succ_mul, Nat.add_comm]
    exact finpartition_inf_refines_dynSetCover_add href
      (finpartition_preimage_refines_coverPreimage ih)

/-- For any $k \ge 1$ and any finite measurable partition $\xi$ refining $\mathcal{U}_f^{(k)}$,
$h_\mu^+(f, \mathcal{U}) \le \frac{1}{k} h_\mu(f^k, \xi)$. -/
theorem MeasurePreserving.romagnoliOpenCoverEntropy_le_div_dynamicalPartitionEntropy_iter
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} (hf : MeasurePreserving f μ μ)
    {𝒰 : Set (Set X)} (h𝒰_fin : 𝒰.Finite) (h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U)
    (h𝒰_cov : IsSetCover Set.univ 𝒰) {k : ℕ} (hk : 1 ≤ k)
    {ξ : Finpartition (Set.univ : Set X)} (hξ : ∀ C ∈ ξ.parts, MeasurableSet C)
    (href : IsCoverRefinement (ξ.parts : Set (Set X)) (dynSetCover f 𝒰 k)) :
    romagnoliOpenCoverEntropy f μ 𝒰 ≤ dynamicalPartitionEntropy (f^[k]) μ ξ / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  refine le_of_tendsto_of_tendsto
    ((hf.tendsto_openCoverStaticEntropy_div h𝒰_fin h𝒰_meas h𝒰_cov).comp
      (tendsto_atTop_mono (fun q ↦ Nat.le_mul_of_pos_right q hk) tendsto_id))
    (((hf.iterate k).tendsto_partitionEntropy_div hξ).div_const (k : ℝ))
    ((eventually_ge_atTop 1).mono fun q _ ↦ ?_)
  dsimp only [Function.comp_apply]
  have hstat := openCoverStaticEntropy_le_partitionEntropy μ
    (fun _ hC ↦ ξ.measurableSet_of_mem_dynamicalRefinement hξ (hf.iterate k).measurable q hC)
    (dynamicalRefinement_iterate_refines_dynSetCover_mul href q)
  rw [Nat.cast_mul, ← div_div]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hstat (Nat.cast_nonneg q)) hk_pos.le

/-- Romagnoli's upper cover entropy is bounded above by the partition-infimum cover entropy:
$h_\mu^+(f, \mathcal{U}) \le h_\mu^-(f, \mathcal{U})$. -/
theorem MeasurePreserving.romagnoliOpenCoverEntropy_le_openCoverMeasureEntropy
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} (hf : MeasurePreserving f μ μ)
    {𝒰 : Set (Set X)} (h𝒰_fin : 𝒰.Finite) (h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U)
    (h𝒰_cov : IsSetCover Set.univ 𝒰) :
    romagnoliOpenCoverEntropy f μ 𝒰 ≤ openCoverMeasureEntropy f μ 𝒰 := by
  obtain ⟨ξ₀, hξ₀, href₀, _⟩ := exists_finpartition_refining_cover_card h𝒰_fin h𝒰_meas h𝒰_cov
  rw [openCoverMeasureEntropy_def]
  refine le_csInf ⟨_, ξ₀, hξ₀, href₀, rfl⟩ fun _ ⟨ξ, hξ, href, hEq⟩ ↦ hEq ▸ ?_
  simpa using hf.romagnoliOpenCoverEntropy_le_div_dynamicalPartitionEntropy_iter h𝒰_fin h𝒰_meas
    h𝒰_cov (k := 1) le_rfl hξ (by simpa using href)

/-- **Iterate identity for Romagnoli's open-cover entropy**:
$h_\mu^+(f, \mathcal{U}) = \inf_{k \ge 1} \frac{1}{k} h_\mu^-(f^k, \mathcal{U}_f^{(k)})$. -/
theorem MeasurePreserving.romagnoliOpenCoverEntropy_eq_iInf_openCoverMeasureEntropy_iter
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} (hf : MeasurePreserving f μ μ)
    {𝒰 : Set (Set X)} (h𝒰_fin : 𝒰.Finite) (h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U)
    (h𝒰_cov : IsSetCover Set.univ 𝒰) :
    romagnoliOpenCoverEntropy f μ 𝒰 =
      sInf ((fun k : ℕ ↦ openCoverMeasureEntropy (f^[k]) μ (dynSetCover f 𝒰 k) / (k : ℝ)) ''
        Set.Ici 1) := by
  have hbdd : BddBelow ((fun k : ℕ ↦ openCoverMeasureEntropy (f^[k]) μ (dynSetCover f 𝒰 k) /
      (k : ℝ)) '' Set.Ici 1) :=
    ⟨0, by
      rintro _ ⟨k, _, rfl⟩
      exact div_nonneg (openCoverMeasureEntropy_nonneg _ _ _) (Nat.cast_nonneg k)⟩
  refine le_antisymm (le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_) ?_
  · rintro _ ⟨k, hk, rfl⟩
    have hk1 : 1 ≤ k := Set.mem_Ici.mp hk
    obtain ⟨ξ₀, hξ₀, href₀, _⟩ := exists_finpartition_refining_cover_card
      (dynSetCover_finite h𝒰_fin k) (dynSetCover_measurable hf.measurable h𝒰_meas k)
      (h𝒰_cov.dynSetCover_univ Set.univ k)
    rw [le_div_iff₀ (Nat.cast_pos.mpr hk1), openCoverMeasureEntropy_def]
    refine le_csInf ⟨_, ξ₀, hξ₀, href₀, rfl⟩ fun _ ⟨ξ, hξ, href, hEq⟩ ↦ hEq ▸
      (le_div_iff₀ (Nat.cast_pos.mpr hk1)).mp
        (hf.romagnoliOpenCoverEntropy_le_div_dynamicalPartitionEntropy_iter h𝒰_fin h𝒰_meas
          h𝒰_cov hk1 hξ href)
  · rw [romagnoliOpenCoverEntropy_def]
    refine le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ fun _ ⟨k, hk, hEq⟩ ↦ hEq ▸ ?_
    obtain ⟨ξ₀, hξ₀, href₀, _⟩ := exists_finpartition_refining_cover_card
      (dynSetCover_finite h𝒰_fin k) (dynSetCover_measurable hf.measurable h𝒰_meas k)
      (h𝒰_cov.dynSetCover_univ Set.univ k)
    have hle_k : openCoverMeasureEntropy (f^[k]) μ (dynSetCover f 𝒰 k) ≤
        openCoverStaticEntropy μ (dynSetCover f 𝒰 k) := by
      rw [openCoverStaticEntropy_def]
      refine le_csInf ⟨_, ξ₀, hξ₀, href₀, rfl⟩ fun _ ⟨ξ, hξ, href, hEq'⟩ ↦ hEq' ▸
        (openCoverMeasureEntropy_le_dynamicalPartitionEntropy (f^[k]) μ hξ href).trans
          ((hf.iterate k).dynamicalPartitionEntropy_le_partitionEntropy hξ)
    exact (csInf_le hbdd ⟨k, hk, rfl⟩).trans
      (div_le_div_of_nonneg_right hle_k (Nat.cast_nonneg k))

end RomagnoliBasic

/-! ### Section 3: Rokhlin Natural Extension Lift for Open-Cover Entropy -/

section NaturalExtension

variable {X : Type*} [MeasurableSpace X]

/-- Orbit space of the Rokhlin natural extension of `f : X → X`: backward orbits `ω : ℕ → X`
satisfying `f (ω (n + 1)) = ω n` for every `n : ℕ`. -/
abbrev NatExtOrbit (f : X → X) : Type _ :=
  {ω : ℕ → X // ∀ n : ℕ, f (ω (n + 1)) = ω n}

/-- Zero-th coordinate projection `π₀ : NatExtOrbit f → X`, `ω ↦ ω 0`. -/
def natExtProj0 {f : X → X} (ω : NatExtOrbit f) : X := ω.val 0

omit [MeasurableSpace X] in
/-- Definitional expansion of `MeasureTheory.natExtProj0`. -/
lemma natExtProj0_def {f : X → X} : (natExtProj0 (f := f)) = fun ω ↦ ω.val 0 := rfl

omit [MeasurableSpace X] in
/-- Evaluation of `MeasureTheory.natExtProj0`. -/
@[simp, grind =] lemma natExtProj0_apply {f : X → X} (ω : NatExtOrbit f) :
    natExtProj0 ω = ω.val 0 := rfl

private def natExtPrefix {f : X → X} (m : ℕ) (ω : NatExtOrbit f) :
    ∀ i : Finset.Iic m, (fun _ : ℕ ↦ X) i :=
  Preorder.frestrictLe (π := fun _ : ℕ ↦ X) m ω.val

private def natExtEmbed (f : X → X) (m : ℕ) (x : X) : ∀ i : Finset.Iic m, (fun _ : ℕ ↦ X) i :=
  fun i ↦ f^[m - i.val] x

/-- Measurability of the zero-th coordinate projection `natExtProj0`. -/
lemma measurable_natExtProj0 {f : X → X} : Measurable (natExtProj0 (f := f)) :=
  (measurable_pi_apply 0).comp measurable_subtypeVal

private lemma measurable_natExtPrefix {f : X → X} (m : ℕ) :
    Measurable (natExtPrefix (f := f) m) :=
  (Preorder.measurable_frestrictLe (X := fun _ : ℕ ↦ X) m).comp measurable_subtypeVal

private lemma measurable_natExtEmbed {f : X → X} (hf : Measurable f) (m : ℕ) :
    Measurable (natExtEmbed f m) :=
  measurable_pi_iff.mpr fun i ↦ hf.iterate (m - i.val)

/-- The canonical invertible shift `eHat : NatExtOrbit f ≃ᵐ NatExtOrbit f` of the Rokhlin natural
extension, acting coordinatewise by `f` with inverse left-shift `ω ↦ (n ↦ ω (n + 1))`. -/
def natExtEquiv (f : X → X) (hf : Measurable f) : NatExtOrbit f ≃ᵐ NatExtOrbit f where
  toFun ω := ⟨fun n ↦ f (ω.val n), fun n ↦ congrArg f (ω.property n)⟩
  invFun ω := ⟨fun n ↦ ω.val (n + 1), fun n ↦ ω.property (n + 1)⟩
  left_inv ω := Subtype.ext (funext fun n ↦ ω.property n)
  right_inv ω := Subtype.ext (funext fun n ↦ ω.property n)
  measurable_toFun :=
    (measurable_pi_iff.mpr fun n ↦
      hf.comp ((measurable_pi_apply n).comp measurable_subtypeVal)).subtype_mk
  measurable_invFun :=
    Measurable.subtype_mk (f := fun ω : NatExtOrbit f ↦ fun n ↦ ω.val (n + 1))
      (measurable_pi_iff.mpr fun n ↦
        (measurable_pi_apply (n + 1)).comp measurable_subtypeVal)

/-- Coordinate evaluation of `MeasureTheory.natExtEquiv`. -/
@[simp, grind =] lemma natExtEquiv_apply_val {f : X → X} (hf : Measurable f)
    (ω : NatExtOrbit f) (n : ℕ) : (natExtEquiv f hf ω).val n = f (ω.val n) := rfl

private lemma natExtEquiv_iterate_val {f : X → X} (hf : Measurable f) (m : ℕ)
    (ω : NatExtOrbit f) (k : ℕ) :
    ((natExtEquiv f hf)^[m] ω).val k = f^[m] (ω.val k) := by
  induction m generalizing ω with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]; rfl

omit [MeasurableSpace X] in
private lemma natExtOrbit_iterate_eq_zero {f : X → X} (ω : NatExtOrbit f) (i : ℕ) :
    f^[i] (ω.val i) = ω.val 0 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply, ω.property i, ih]

private lemma natExtPrefix_iterate_eq {f : X → X} (hf : Measurable f) (m : ℕ)
    (ω : NatExtOrbit f) :
    natExtPrefix m ((natExtEquiv f hf)^[m] ω) = natExtEmbed f m (natExtProj0 ω) := by
  ext i; change ((natExtEquiv f hf)^[m] ω).val i.val = f^[m - i.val] (ω.val 0)
  rw [natExtEquiv_iterate_val hf m ω i.val, ← natExtOrbit_iterate_eq_zero ω i.val,
    ← Function.iterate_add_apply, Nat.sub_add_cancel (Finset.mem_Iic.mp i.property)]

/-- Semiconjugacy `natExtProj0 ∘ natExtEquiv f hf = f ∘ natExtProj0`. -/
lemma semiconj_natExtProj0 {f : X → X} (hf : Measurable f) :
    Function.Semiconj (natExtProj0 (f := f)) ⇑(natExtEquiv f hf) f := fun _ ↦ rfl

/-- The orbit space `NatExtOrbit f` of a measurable map on a standard Borel space is standard
Borel. -/
theorem standardBorelSpace_natExtOrbit [StandardBorelSpace X] {f : X → X}
    (hf : Measurable f) : StandardBorelSpace (NatExtOrbit f) := by
  have hS : MeasurableSet {ω : ℕ → X | ∀ n : ℕ, f (ω (n + 1)) = ω n} := by
    rw [show {ω : ℕ → X | ∀ n : ℕ, f (ω (n + 1)) = ω n} =
        ⋂ n : ℕ, {ω : ℕ → X | f (ω (n + 1)) = ω n} by ext ω; simp]
    exact MeasurableSet.iInter fun n ↦
      measurableSet_eq_fun (hf.comp (measurable_pi_apply (n + 1))) (measurable_pi_apply n)
  exact hS.standardBorel

private def natExtAlgebra (f : X → X) : Set (Set (NatExtOrbit f)) :=
  {S | ∃ m : ℕ, ∃ B : Set (∀ i : Finset.Iic m, (fun _ : ℕ ↦ X) i),
    MeasurableSet B ∧ S = natExtPrefix m ⁻¹' B}

private lemma isSetAlgebra_natExtAlgebra (f : X → X) : IsSetAlgebra (natExtAlgebra f) where
  empty_mem := ⟨0, ∅, MeasurableSet.empty, rfl⟩
  compl_mem := fun {S} ⟨m, B, hB, hS⟩ ↦ ⟨m, Bᶜ, hB.compl, hS ▸ rfl⟩
  union_mem := fun {S₁ S₂} ⟨m₁, B₁, hB₁, hS₁⟩ ⟨m₂, B₂, hB₂, hS₂⟩ ↦
    ⟨max m₁ m₂, Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ X) (le_max_left m₁ m₂) ⁻¹' B₁ ∪
        Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ X) (le_max_right m₁ m₂) ⁻¹' B₂,
      (Preorder.measurable_frestrictLe₂ (X := fun _ : ℕ ↦ X) (le_max_left m₁ m₂) hB₁).union
        (Preorder.measurable_frestrictLe₂ (X := fun _ : ℕ ↦ X) (le_max_right m₁ m₂) hB₂),
      by rw [hS₁, hS₂, Set.preimage_union]; rfl⟩

private lemma generateFrom_natExtAlgebra (f : X → X) :
    MeasurableSpace.generateFrom (natExtAlgebra f) = Subtype.instMeasurableSpace := by
  refine le_antisymm (MeasurableSpace.generateFrom_le fun _ ⟨m, _, hB, hS⟩ ↦
      hS ▸ measurable_natExtPrefix m hB) ?_
  change MeasurableSpace.comap Subtype.val MeasurableSpace.pi ≤ _
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  refine iSup_le fun n ↦ ?_
  rw [MeasurableSpace.comap_comp]
  refine MeasurableSpace.comap_le_iff_le_map.mpr fun s hs ↦
    MeasurableSpace.measurableSet_generateFrom
      ⟨n, (fun v : ∀ i : Finset.Iic n, (fun _ : ℕ ↦ X) i ↦ v ⟨n, Finset.mem_Iic.mpr le_rfl⟩) ⁻¹' s,
        measurable_pi_apply (a := (⟨n, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic n)) hs, rfl⟩

/-- **Existence and ergodicity preservation of the Rokhlin natural extension**: on a standard Borel
probability space, every measure-preserving transformation `f` lifts to an invertible
measure-preserving equivalence `natExtEquiv f hf.measurable` preserving a probability measure `μHat`
on `NatExtOrbit f` projecting to `μ` via `natExtProj0`, and ergodicity of `(f, μ)` lifts to
ergodicity of `(natExtEquiv f hf.measurable, μHat)`. -/
theorem exists_natExt_measure [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → X} (hf : MeasurePreserving f μ μ) :
    ∃ μHat : Measure (NatExtOrbit f), IsProbabilityMeasure μHat ∧
      MeasurePreserving (natExtProj0 (f := f)) μHat μ ∧
      MeasurePreserving (natExtEquiv f hf.measurable) μHat μHat ∧
      (Ergodic f μ → Ergodic (natExtEquiv f hf.measurable) μHat) := by
  let P : ∀ n : ℕ, Measure (∀ i : Finset.Iic n, (fun _ : ℕ ↦ X) i) :=
    fun n ↦ μ.map (natExtEmbed f n)
  have hP_prob (n : ℕ) : IsProbabilityMeasure (P n) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_natExtEmbed hf.measurable n).aemeasurable).mpr
      inferInstance
  have hP_coh (n : ℕ) :
      (P (n + 1)).map (Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ X) n.le_succ) = P n := by
    dsimp only [P]
    rw [Measure.map_map (Preorder.measurable_frestrictLe₂ (X := fun _ : ℕ ↦ X) n.le_succ)
      (measurable_natExtEmbed hf.measurable (n + 1)),
      show Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ X) n.le_succ ∘ natExtEmbed f (n + 1) =
        natExtEmbed f n ∘ f by
          ext x i; change f^[n + 1 - i.val] x = f^[n - i.val] (f x)
          rw [← Function.iterate_succ_apply, Nat.succ_sub (Finset.mem_Iic.mp i.property)],
      ← Measure.map_map (measurable_natExtEmbed hf.measurable n) hf.measurable, hf.map_eq]
  obtain ⟨μSeq, _, hμSeq_proj⟩ :=
    TauCeti.Measure.exists_map_frestrictLe_eq (X := fun _ : ℕ ↦ X) P hP_coh
  let S_orb : Set (ℕ → X) := {ω : ℕ → X | ∀ n : ℕ, f (ω (n + 1)) = ω n}
  have hS_meas : MeasurableSet S_orb := by
    rw [show S_orb = ⋂ n : ℕ, {ω : ℕ → X | f (ω (n + 1)) = ω n} by ext ω; simp [S_orb]]
    exact MeasurableSet.iInter fun n ↦
      measurableSet_eq_fun (hf.measurable.comp (measurable_pi_apply (n + 1)))
        (measurable_pi_apply n)
  have hS_compl_zero : μSeq S_orbᶜ = 0 := by
    rw [show S_orbᶜ = ⋃ n : ℕ, {ω : ℕ → X | f (ω (n + 1)) ≠ ω n} by ext ω; simp [S_orb]]
    refine measure_iUnion_null fun n ↦ ?_
    let B : Set (∀ i : Finset.Iic (n + 1), (fun _ : ℕ ↦ X) i) :=
      {v | f (v ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩) ≠ v ⟨n, Finset.mem_Iic.mpr n.le_succ⟩}
    have hB_meas : MeasurableSet B :=
      (measurableSet_eq_fun (hf.measurable.comp (measurable_pi_apply _))
        (measurable_pi_apply _)).compl
    rw [show {ω : ℕ → X | f (ω (n + 1)) ≠ ω n} =
          Preorder.frestrictLe (π := fun _ : ℕ ↦ X) (n + 1) ⁻¹' B from rfl,
      ← Measure.map_apply (Preorder.measurable_frestrictLe (X := fun _ : ℕ ↦ X) (n + 1)) hB_meas,
      hμSeq_proj (n + 1), Measure.map_apply (measurable_natExtEmbed hf.measurable (n + 1)) hB_meas,
      show natExtEmbed f (n + 1) ⁻¹' B = ∅ by ext x; simp [B, natExtEmbed], measure_empty]
  let μHat : Measure (NatExtOrbit f) := μSeq.comap Subtype.val
  have hmp_val : MeasurePreserving (Subtype.val : NatExtOrbit f → ℕ → X) μHat μSeq := by
    refine ⟨measurable_subtypeVal, ?_⟩
    ext A hA
    rw [Measure.map_apply measurable_subtypeVal hA]
    dsimp only [μHat]
    rw [Measure.comap_apply (Subtype.val : NatExtOrbit f → ℕ → X) Subtype.val_injective
        (fun s hs ↦ (MeasurableEmbedding.subtypeVal hS_meas).measurableSet_image.mpr hs)
        μSeq (measurable_subtypeVal hA),
      show Subtype.val '' (Subtype.val ⁻¹' A) = A ∩ S_orb by ext ω; simp [S_orb, Set.mem_image]]
    have hdiff0 : μSeq (A \ S_orb) = 0 :=
      measure_mono_null (fun _ h ↦ h.2) hS_compl_zero
    rw [← measure_inter_add_sdiff A hS_meas, hdiff0, add_zero]
  have hμHat_prob : IsProbabilityMeasure μHat :=
    ⟨by rw [← Set.preimage_univ (f := Subtype.val),
        hmp_val.measure_preimage MeasurableSet.univ.nullMeasurableSet, measure_univ]⟩
  have hproj_eq (m : ℕ) : μHat.map (natExtPrefix m) = μ.map (natExtEmbed f m) := by
    change μHat.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ X) m ∘ Subtype.val) = P m
    rw [← Measure.map_map (Preorder.measurable_frestrictLe (X := fun _ : ℕ ↦ X) m)
      measurable_subtypeVal, hmp_val.map_eq, hμSeq_proj m]
  have hmp_proj0 : MeasurePreserving (natExtProj0 (f := f)) μHat μ := by
    refine ⟨measurable_natExtProj0, ?_⟩
    let ev0 : (∀ i : Finset.Iic 0, (fun _ : ℕ ↦ X) i) → X :=
      fun v ↦ v ⟨0, Finset.mem_Iic.mpr le_rfl⟩
    have hev0 : Measurable ev0 := measurable_pi_apply _
    rw [show natExtProj0 (f := f) = ev0 ∘ natExtPrefix 0 from rfl,
      ← Measure.map_map hev0 (measurable_natExtPrefix 0), hproj_eq 0,
      Measure.map_map hev0 (measurable_natExtEmbed hf.measurable 0),
      show ev0 ∘ natExtEmbed f 0 = id by ext x; simp [ev0, natExtEmbed], Measure.map_id]
  let eHat := natExtEquiv f hf.measurable
  have hmp_eHat : MeasurePreserving eHat μHat μHat := by
    refine ⟨eHat.measurable, ?_⟩
    have : IsProbabilityMeasure (μHat.map eHat) :=
      (Measure.isProbabilityMeasure_map_iff eHat.measurable.aemeasurable).mpr hμHat_prob
    refine ext_of_generate_finite (natExtAlgebra f) (generateFrom_natExtAlgebra f).symm
      (fun _ hs₁ _ hs₂ _ ↦ (isSetAlgebra_natExtAlgebra f).inter_mem hs₁ hs₂) ?_ (by simp)
    rintro S ⟨m, B, hB, rfl⟩
    rw [Measure.map_apply eHat.measurable (measurable_natExtPrefix m hB)]
    let φ : (∀ i : Finset.Iic m, (fun _ : ℕ ↦ X) i) → (∀ i : Finset.Iic m, (fun _ : ℕ ↦ X) i) :=
      fun v i ↦ f (v i)
    have hφ : Measurable φ :=
      measurable_pi_iff.mpr fun i ↦ hf.measurable.comp (measurable_pi_apply i)
    rw [show eHat ⁻¹' (natExtPrefix m ⁻¹' B) = natExtPrefix m ⁻¹' (φ ⁻¹' B) by
          ext ω; rfl,
      ← Measure.map_apply (measurable_natExtPrefix m) (hφ hB),
      ← Measure.map_apply (measurable_natExtPrefix m) hB, hproj_eq m,
      Measure.map_apply (measurable_natExtEmbed hf.measurable m) (hφ hB),
      Measure.map_apply (measurable_natExtEmbed hf.measurable m) hB, ← Set.preimage_comp,
      show φ ∘ natExtEmbed f m = natExtEmbed f m ∘ f by
        funext x; ext i
        exact (Function.iterate_succ_apply' f (m - i.val) x).symm.trans
          (Function.iterate_succ_apply f (m - i.val) x),
      Set.preimage_comp,
      hf.measure_preimage (measurable_natExtEmbed hf.measurable m hB).nullMeasurableSet]
  have herg_lift : Ergodic f μ → Ergodic eHat μHat := fun hErg ↦ by
    rw [hmp_eHat.ergodic_iff_tendsto_cesaro_of_generateFrom_isSetAlgebra
      (isSetAlgebra_natExtAlgebra f) (generateFrom_natExtAlgebra f)]
    rintro A ⟨m, B, hB, rfl⟩
    let C : Set X := natExtEmbed f m ⁻¹' B
    have hC_meas : MeasurableSet C := measurable_natExtEmbed hf.measurable m hB
    have hshift_A : (eHat : NatExtOrbit f → NatExtOrbit f)^[m] ⁻¹' (natExtPrefix m ⁻¹' B) =
        natExtProj0 ⁻¹' C := by
      ext ω; change natExtPrefix m ((natExtEquiv f hf.measurable)^[m] ω) ∈ B ↔ _
      rw [natExtPrefix_iterate_eq hf.measurable m ω]; rfl
    have hA_real : μHat.real (natExtPrefix m ⁻¹' B) = μ.real C := by
      rw [← (hmp_eHat.iterate m).measureReal_preimage
        (measurable_natExtPrefix m hB).nullMeasurableSet,
        hshift_A, hmp_proj0.measureReal_preimage hC_meas.nullMeasurableSet]
    have hinter_real (k : ℕ) :
        μHat.real ((natExtPrefix m ⁻¹' B) ∩
            (eHat : NatExtOrbit f → NatExtOrbit f)^[k] ⁻¹' (natExtPrefix m ⁻¹' B)) =
          μ.real (C ∩ f^[k] ⁻¹' C) := by
      have hmeas_inter : MeasurableSet
          ((natExtPrefix m ⁻¹' B) ∩
            (eHat : NatExtOrbit f → NatExtOrbit f)^[k] ⁻¹' (natExtPrefix m ⁻¹' B)) :=
        (measurable_natExtPrefix m hB).inter
          ((eHat.measurable.iterate k) (measurable_natExtPrefix m hB))
      have hcomm_pre :
          (eHat : NatExtOrbit f → NatExtOrbit f)^[m] ⁻¹'
            ((eHat : NatExtOrbit f → NatExtOrbit f)^[k] ⁻¹' (natExtPrefix m ⁻¹' B)) =
          (eHat : NatExtOrbit f → NatExtOrbit f)^[k] ⁻¹'
            ((eHat : NatExtOrbit f → NatExtOrbit f)^[m] ⁻¹' (natExtPrefix m ⁻¹' B)) := by
        ext ω; simp only [Set.mem_preimage, ← Function.iterate_add_apply, Nat.add_comm]
      have hpre_k : (eHat : NatExtOrbit f → NatExtOrbit f)^[k] ⁻¹' (natExtProj0 ⁻¹' C) =
          natExtProj0 ⁻¹' (f^[k] ⁻¹' C) := by
        ext ω
        simp only [Set.mem_preimage, C,
          show natExtProj0 ((eHat : NatExtOrbit f → NatExtOrbit f)^[k] ω) =
            f^[k] (natExtProj0 ω) from (semiconj_natExtProj0 hf.measurable).iterate_right k ω]
      rw [← (hmp_eHat.iterate m).measureReal_preimage hmeas_inter.nullMeasurableSet,
        Set.preimage_inter, hcomm_pre, hshift_A, hpre_k, ← Set.preimage_inter,
        hmp_proj0.measureReal_preimage
          (hC_meas.inter ((hf.measurable.iterate k) hC_meas)).nullMeasurableSet]
    have hlim := (hf.ergodic_iff_tendsto_cesaro_measureReal_inter.mp hErg) C C hC_meas hC_meas
    simpa only [hA_real, hinter_real, probReal_univ, mul_one, sq, Set.inter_comm] using hlim
  exact ⟨μHat, hμHat_prob, hmp_proj0, hmp_eHat, herg_lift⟩

/-- Exact preservation of Katok open-cover covering numbers under the natural-extension projection
`natExtProj0`. -/
theorem katokOpenCoverMincard_natExt_eq {μ : Measure X} {f : X → X} (hf : Measurable f)
    {μHat : Measure (NatExtOrbit f)} (hproj : MeasurePreserving (natExtProj0 (f := f)) μHat μ)
    {𝒰 : Set (Set X)} (h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U) (n : ℕ) (δ : ℝ≥0∞) :
    katokOpenCoverMincard μHat (natExtEquiv f hf) n (coverPreimage natExtProj0 𝒰) δ =
      katokOpenCoverMincard μ f n 𝒰 δ := by
  classical
  have hcov_eq : dynSetCover (natExtEquiv f hf) (coverPreimage natExtProj0 𝒰) n =
      coverPreimage natExtProj0 (dynSetCover f 𝒰 n) := by
    cases n with
    | zero => ext S; simp [coverPreimage]
    | succ n =>
      ext S; simp only [mem_dynSetCover_succ_iff, mem_coverPreimage_iff]
      refine ⟨fun ⟨A, hA, hS⟩ ↦ ?_, fun ⟨_, ⟨U, hU, rfl⟩, hS⟩ ↦ ?_⟩
      · choose U hU hAU using hA
        refine ⟨⋂ k : Fin (n + 1), f^[k.val] ⁻¹' U k, ⟨U, hU, rfl⟩, ?_⟩
        rw [hS, Set.preimage_iInter]; refine Set.iInter_congr fun k ↦ ?_
        rw [← hAU k, ← Set.preimage_comp, ← Set.preimage_comp,
          ((semiconj_natExtProj0 hf).iterate_right k.val).comp_eq]
      · refine ⟨fun k ↦ natExtProj0 ⁻¹' U k, fun k ↦ ⟨U k, hU k, rfl⟩, ?_⟩
        rw [← hS, Set.preimage_iInter]; refine Set.iInter_congr fun k ↦ ?_
        rw [← Set.preimage_comp, ← Set.preimage_comp,
          ((semiconj_natExtProj0 hf).iterate_right k.val).comp_eq]
  have hdyn_meas := dynSetCover_measurable hf h𝒰_meas n
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun 𝒢 ⟨h𝒢_sub, h𝒢_cov⟩ ↦ ?_
    let 𝒢Hat : Finset (Set (NatExtOrbit f)) := 𝒢.image (natExtProj0 ⁻¹' ·)
    have h𝒢Hat_sub : (𝒢Hat : Set (Set (NatExtOrbit f))) ⊆
        dynSetCover (natExtEquiv f hf) (coverPreimage natExtProj0 𝒰) n := by
      rw [hcov_eq]; intro S hS
      obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS)
      exact ⟨E, h𝒢_sub (Finset.mem_coe.mpr hE), rfl⟩
    have h𝒢_meas : MeasurableSet (⋃ E ∈ 𝒢, E) :=
      MeasurableSet.biUnion (Finset.countable_toSet 𝒢) fun E hE ↦
        hdyn_meas E (h𝒢_sub (Finset.mem_coe.mpr hE))
    have h𝒢Hat_cov : 1 - δ ≤ μHat (⋃ S ∈ 𝒢Hat, S) := by
      rw [show (⋃ S ∈ 𝒢Hat, S) = natExtProj0 ⁻¹' (⋃ E ∈ 𝒢, E) by ext ω; simp [𝒢Hat],
        hproj.measure_preimage h𝒢_meas.nullMeasurableSet]
      exact h𝒢_cov
    exact (katokOpenCoverMincard_le_card h𝒢Hat_sub h𝒢Hat_cov).trans
      (Nat.cast_le.mpr Finset.card_image_le)
  · refine le_iInf₂ fun 𝒢Hat ⟨h𝒢Hat_sub, h𝒢Hat_cov⟩ ↦ ?_
    rw [hcov_eq] at h𝒢Hat_sub
    choose E hE_mem hE_pre using fun S : 𝒢Hat ↦
      mem_coverPreimage_iff.mp (h𝒢Hat_sub (Finset.mem_coe.mpr S.property))
    let 𝒢 : Finset (Set X) := 𝒢Hat.attach.image E
    have h𝒢_sub : (𝒢 : Set (Set X)) ⊆ dynSetCover f 𝒰 n := fun U hU ↦ by
      obtain ⟨S, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hU)
      exact hE_mem S
    have h𝒢_union : natExtProj0 ⁻¹' (⋃ U ∈ 𝒢, U) = ⋃ S ∈ 𝒢Hat, S := by
      ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, 𝒢, Finset.mem_image, Finset.mem_attach,
        true_and]
      constructor
      · rintro ⟨_, ⟨S, rfl⟩, hω⟩; exact ⟨S.val, S.property, hE_pre S ▸ hω⟩
      · rintro ⟨S, hS, hω⟩
        refine ⟨E ⟨S, hS⟩, ⟨⟨S, hS⟩, rfl⟩, ?_⟩
        change ω ∈ natExtProj0 ⁻¹' E ⟨S, hS⟩; rwa [hE_pre ⟨S, hS⟩]
    have h𝒢_meas : MeasurableSet (⋃ U ∈ 𝒢, U) :=
      MeasurableSet.biUnion (Finset.countable_toSet 𝒢) fun U hU ↦
        hdyn_meas U (h𝒢_sub (Finset.mem_coe.mpr hU))
    have h𝒢_cov : 1 - δ ≤ μ (⋃ U ∈ 𝒢, U) := by
      rwa [← hproj.measure_preimage h𝒢_meas.nullMeasurableSet, h𝒢_union]
    exact (katokOpenCoverMincard_le_card h𝒢_sub h𝒢_cov).trans
      (Nat.cast_le.mpr (Finset.card_image_le.trans (by simp)))

/-- Romagnoli's cover entropy is bounded above by the open-cover measure entropy of the lifted
cover on the Rokhlin natural extension:
$h_\mu^+(f, \mathcal{U}) \le h_{\hat\mu}^-(\hat f, \pi_0^{-1}\mathcal{U})$. -/
theorem romagnoliOpenCoverEntropy_le_natExt_openCoverMeasureEntropy
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} (hf : MeasurePreserving f μ μ)
    {μHat : Measure (NatExtOrbit f)} [IsProbabilityMeasure μHat]
    (hproj : MeasurePreserving (natExtProj0 (f := f)) μHat μ)
    (heHat : MeasurePreserving (natExtEquiv f hf.measurable) μHat μHat)
    {𝒰 : Set (Set X)} (h𝒰_fin : 𝒰.Finite) (h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U)
    (h𝒰_cov : IsSetCover Set.univ 𝒰) :
    romagnoliOpenCoverEntropy f μ 𝒰 ≤
      openCoverMeasureEntropy (natExtEquiv f hf.measurable) μHat (coverPreimage natExtProj0 𝒰) := by
  classical
  let eHat := natExtEquiv f hf.measurable
  let π₀ : NatExtOrbit f → X := natExtProj0
  obtain ⟨ξ₀, hξ₀_meas, hξ₀_ref, _⟩ := exists_finpartition_refining_cover_card h𝒰_fin h𝒰_meas h𝒰_cov
  rw [openCoverMeasureEntropy_def]
  refine le_csInf ⟨_, ξ₀.preimage π₀, fun _ hC ↦
    Finpartition.measurableSet_of_mem_preimage hξ₀_meas measurable_natExtProj0 hC,
    finpartition_preimage_refines_coverPreimage hξ₀_ref, rfl⟩ ?_
  rintro _ ⟨ξHat, hξHat_meas, hξHat_ref, rfl⟩
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have h𝒰Hat_sub : coverPreimage π₀ 𝒰 ⊆ natExtAlgebra f := fun _ ⟨U, hU, hEq⟩ ↦
    ⟨0, (fun v : ∀ i : Finset.Iic 0, (fun _ : ℕ ↦ X) i ↦ v ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ⁻¹' U,
      measurable_pi_apply _ (h𝒰_meas U hU), hEq.symm⟩
  obtain ⟨ζ, hζ_sub, hζ_ref, hcond_lt⟩ := exists_algebra_condPartitionEntropy_lt (ν := μHat)
    (isSetAlgebra_natExtAlgebra f) (generateFrom_natExtAlgebra f) h𝒰Hat_sub (h𝒰_fin.image _)
    ((h𝒰_cov.mono_left (Set.subset_univ _)).coverPreimage) hξHat_meas hξHat_ref hη
  have hζ_meas : ∀ E ∈ ζ.parts, MeasurableSet E := fun E hE ↦
    let ⟨m, _, hB, hEq⟩ := hζ_sub hE; hEq ▸ measurable_natExtPrefix m hB
  choose mPart BPart hBPart_meas hBPart_eq using fun E : ζ.parts ↦ hζ_sub E.property
  let M : ℕ := Finset.univ.sup mPart
  let ev0 : (∀ i : Finset.Iic M, (fun _ : ℕ ↦ X) i) → X :=
    fun v ↦ v ⟨0, Finset.mem_Iic.mpr (Nat.zero_le M)⟩
  have hev0 : Measurable ev0 := measurable_pi_apply _
  choose UHat hUHat_mem hUHat_sub using fun E : ζ.parts ↦ hζ_ref E.val E.property
  choose Uζ hUζ_mem hUζ_eq using hUHat_mem
  let k := ζ.parts.card
  let eζ : Fin k ≃ ζ.parts := (Fintype.equivFinOfCardEq (Fintype.card_coe ζ.parts)).symm
  let A_base : Fin k → Set (∀ i : Finset.Iic M, (fun _ : ℕ ↦ X) i) := fun i ↦
    (Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ X) (Finset.le_sup (Finset.mem_univ (eζ i))) ⁻¹'
      BPart (eζ i)) ∩ (ev0 ⁻¹' Uζ (eζ i))
  have hA_meas (i : Fin k) : MeasurableSet (A_base i) :=
    (Preorder.measurable_frestrictLe₂ (X := fun _ : ℕ ↦ X) _ (hBPart_meas (eζ i))).inter
      (hev0 (h𝒰_meas _ (hUζ_mem (eζ i))))
  have hA_pre (i : Fin k) : natExtPrefix M ⁻¹' A_base i = (eζ i).val := by
    have hsub : (eζ i).val ⊆ π₀ ⁻¹' Uζ (eζ i) := by
      have h := hUHat_sub (eζ i); rwa [← hUζ_eq (eζ i)] at h
    ext ω; simp only [Set.mem_preimage, A_base, Set.mem_inter_iff, ev0, natExtPrefix]
    have h1 : Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ X) (Finset.le_sup (Finset.mem_univ (eζ i)))
        (Preorder.frestrictLe (π := fun _ : ℕ ↦ X) M ω.val) ∈ BPart (eζ i) ↔
          ω ∈ (eζ i).val := by
      rw [hBPart_eq (eζ i)]; rfl
    rw [h1]; exact ⟨And.left, fun h ↦ ⟨h, hsub h⟩⟩
  let B_base : Fin k → Set (∀ i : Finset.Iic M, (fun _ : ℕ ↦ X) i) := disjointifyFin A_base
  let R_base : Set (∀ i : Finset.Iic M, (fun _ : ℕ ↦ X) i) := (⋃ i : Fin k, A_base i)ᶜ
  let F_base : Fin k ⊕ ξ₀.parts → Set (∀ i : Finset.Iic M, (fun _ : ℕ ↦ X) i) :=
    Sum.elim B_base (fun C ↦ R_base ∩ ev0 ⁻¹' C.val)
  have hF_meas (z : Fin k ⊕ ξ₀.parts) : MeasurableSet (F_base z) :=
    Sum.casesOn z
      (fun i ↦ (hA_meas i).diff (MeasurableSet.biUnion (Set.to_countable _) fun j _ ↦ hA_meas j))
      (fun C ↦ (MeasurableSet.iUnion hA_meas).compl.inter (hev0 (hξ₀_meas C.val C.property)))
  have hF_disj : Pairwise (Disjoint on F_base) := by
    rintro (i₁ | C₁) (i₂ | C₂) hne
    · exact disjointifyFin_pairwiseDisjoint A_base fun h ↦ hne (congrArg Sum.inl h)
    · exact Set.disjoint_left.mpr fun v hv₁ hv₂ ↦
        hv₂.1 (Set.mem_iUnion.mpr ⟨i₁, disjointifyFin_subset A_base i₁ hv₁⟩)
    · exact Set.disjoint_left.mpr fun v hv₁ hv₂ ↦
        hv₁.1 (Set.mem_iUnion.mpr ⟨i₂, disjointifyFin_subset A_base i₂ hv₂⟩)
    · exact ((ξ₀.disjoint C₁.property C₂.property
          fun h ↦ hne (congrArg Sum.inr (Subtype.ext h))).preimage
        ev0).mono Set.inter_subset_right Set.inter_subset_right
  have hF_union : (⋃ z : Fin k ⊕ ξ₀.parts, F_base z) = Set.univ :=
    Set.eq_univ_of_forall fun v ↦ by
      by_cases hv : v ∈ ⋃ i : Fin k, A_base i
      · rw [← iUnion_disjointifyFin A_base] at hv; obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
        exact Set.mem_iUnion.mpr ⟨Sum.inl i, hi⟩
      · have hsup : (⋃ C ∈ ξ₀.parts, C) = Set.univ := by
          simpa [Finset.sup_id_set_eq_sUnion] using ξ₀.sup_parts
        obtain ⟨C, hC, hvC⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ (ev0 v))
        exact Set.mem_iUnion.mpr ⟨Sum.inr ⟨C, hC⟩, hv, hvC⟩
  let ζ_base := finpartitionOfDisjoint F_base hF_disj hF_union
  have hζ_base_meas : ∀ E ∈ ζ_base.parts, MeasurableSet E := fun E hE ↦
    let ⟨z, hz⟩ := mem_parts_finpartitionOfDisjoint hE; hz ▸ hF_meas z
  have hζ_base_ref : ∀ E ∈ ζ_base.parts, ∃ U ∈ 𝒰, E ⊆ ev0 ⁻¹' U := fun E hE ↦ by
    obtain ⟨z, rfl⟩ := mem_parts_finpartitionOfDisjoint hE
    cases z with
    | inl i => exact ⟨Uζ (eζ i), hUζ_mem (eζ i),
        (disjointifyFin_subset A_base i).trans Set.inter_subset_right⟩
    | inr C => obtain ⟨U, hU, hCU⟩ := hξ₀_ref C.val C.property
               exact ⟨U, hU, Set.inter_subset_right.trans (Set.preimage_mono hCU)⟩
  have hζ_pull : ζ_base.preimage (natExtPrefix M) = ζ := by
    have hB_pre (i : Fin k) : natExtPrefix M ⁻¹' B_base i = (eζ i).val := by
      ext ω; simp only [Set.mem_preimage, B_base, disjointifyFin, Set.mem_sdiff, Set.mem_iUnion]
      refine ⟨fun h ↦ by rw [← hA_pre i]; exact h.1, fun hω ↦ ⟨by rwa [← hA_pre i] at hω, ?_⟩⟩
      rintro ⟨j, hj, hωj⟩
      have hωj' : ω ∈ (eζ j).val := by rw [← hA_pre j]; exact hωj
      exact Set.disjoint_left.mp (ζ.disjoint (eζ i).property (eζ j).property
        fun h ↦ (ne_of_lt hj).symm (eζ.injective (Subtype.ext h))) hω hωj'
    have hR_pre : natExtPrefix (f := f) M ⁻¹' R_base = ∅ := by
      ext ω; simp only [Set.mem_preimage, R_base, Set.mem_compl_iff, Set.mem_iUnion,
        Set.mem_empty_iff_false, iff_false, not_not]
      have hsup : (⋃ C ∈ ζ.parts, C) = Set.univ := by
        simpa [Finset.sup_id_set_eq_sUnion] using ζ.sup_parts
      obtain ⟨C, hC, hωC⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ ω)
      refine ⟨eζ.symm ⟨C, hC⟩, ?_⟩
      change ω ∈ natExtPrefix M ⁻¹' A_base (eζ.symm ⟨C, hC⟩)
      simpa [hA_pre] using hωC
    ext E; simp only [Finpartition.mem_parts_preimage_iff]
    refine ⟨fun ⟨hEne, E₀, hE₀, hEq⟩ ↦ ?_, fun hE ↦ ?_⟩
    · obtain ⟨z, rfl⟩ := mem_parts_finpartitionOfDisjoint hE₀
      cases z with
      | inl i => exact hEq ▸ hB_pre i ▸ (eζ i).property
      | inr C => exact absurd (hEq ▸ Set.eq_empty_of_subset_empty
          ((Set.preimage_mono Set.inter_subset_left).trans_eq hR_pre)) hEne
    · let i := eζ.symm ⟨E, hE⟩
      have hBi : natExtPrefix M ⁻¹' B_base i = E := by simpa [i] using hB_pre i
      exact ⟨ζ.ne_bot hE, B_base i, Finset.mem_erase.mpr
        ⟨fun h0 ↦ ζ.ne_bot hE (by rw [← hBi, h0, Set.bot_eq_empty, Set.preimage_empty]; rfl),
         Finset.mem_image.mpr ⟨Sum.inl i, Finset.mem_univ _, rfl⟩⟩, hBi⟩
  let Q_M : Finpartition (Set.univ : Set X) := ζ_base.preimage (natExtEmbed f M)
  have hQM_meas : ∀ E ∈ Q_M.parts, MeasurableSet E := fun _ hE ↦
    Finpartition.measurableSet_of_mem_preimage hζ_base_meas
      (measurable_natExtEmbed hf.measurable M) hE
  have hQM_pre : Q_M.preimage π₀ = ζ.preimage ((eHat : NatExtOrbit f → NatExtOrbit f)^[M]) := by
    rw [← hζ_pull]; dsimp only [Q_M]
    rw [← Finpartition.preimage_comp, ← Finpartition.preimage_comp]
    congr 1; funext ω; exact (natExtPrefix_iterate_eq hf.measurable M ω).symm
  have hQM_ref (n : ℕ) : IsCoverRefinement ((Q_M.dynamicalRefinement f n).parts : Set (Set X))
      (coverPreimage (f^[M]) (dynSetCover f 𝒰 n)) := by
    have hQM_ref1 : IsCoverRefinement (Q_M.parts : Set (Set X)) (coverPreimage (f^[M]) 𝒰) :=
      fun _ hC ↦ by
        obtain ⟨_, E, hE, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hC
        obtain ⟨U, hU, hEU⟩ := hζ_base_ref E hE
        exact ⟨f^[M] ⁻¹' U, ⟨U, hU, rfl⟩, (Set.preimage_mono hEU).trans fun x hx ↦ by
          simpa [ev0, natExtEmbed] using hx⟩
    cases n with
    | zero => exact fun _ _ ↦ ⟨f^[M] ⁻¹' Set.univ, ⟨Set.univ, by simp, rfl⟩, by simp⟩
    | succ n =>
      intro C hC
      have hstep (j : Fin (n + 1)) : ∃ U ∈ 𝒰, C ⊆ f^[j.val] ⁻¹' (f^[M] ⁻¹' U) := by
        have hle : Q_M.dynamicalRefinement f (n + 1) ≤ Q_M.preimage (f^[j.val]) := by
          have : ∀ m, j.val < m → Q_M.dynamicalRefinement f m ≤ Q_M.preimage (f^[j.val]) :=
            fun m hm ↦ by
            induction m with
            | zero => omega
            | succ m ih =>
              rw [Finpartition.dynamicalRefinement_add, Finpartition.dynamicalRefinement_one]
              rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
              · exact inf_le_left.trans (ih hlt)
              · exact inf_le_right
          exact this (n + 1) j.isLt
        obtain ⟨D, hD, hCD⟩ := hle hC
        obtain ⟨_, B, hB, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hD
        obtain ⟨_, ⟨U, hU, rfl⟩, hBU⟩ := hQM_ref1 B hB
        exact ⟨U, hU, hCD.trans (Set.preimage_mono hBU)⟩
      choose U hU hCU using hstep
      refine ⟨f^[M] ⁻¹' (⋂ j : Fin (n + 1), f^[j.val] ⁻¹' U j), ⟨_, ⟨U, hU, rfl⟩, rfl⟩,
        fun x hxC ↦ Set.mem_preimage.mpr (Set.mem_iInter.mpr fun j ↦ ?_)⟩
      have hx := hCU j hxC
      simp only [Set.mem_preimage, ← Function.iterate_add_apply] at hx ⊢
      rwa [Nat.add_comm] at hx
  have hQ_ent_eq (n : ℕ) :
      partitionEntropy μ (Q_M.dynamicalRefinement f n) =
        partitionEntropy μHat (ζ.dynamicalRefinement eHat n) := by
    have hcomm : (Q_M.dynamicalRefinement f n).preimage π₀ =
        (ζ.dynamicalRefinement eHat n).preimage ((eHat : NatExtOrbit f → NatExtOrbit f)^[M]) := by
      have h1 : ∀ m, (Q_M.dynamicalRefinement f m).preimage π₀ =
          (Q_M.preimage π₀).dynamicalRefinement eHat m := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finpartition.dynamicalRefinement_succ, Finpartition.preimage_inf,
            Finpartition.dynamicalRefinement_succ]
          congr 1
          have hstep : ((Q_M.dynamicalRefinement f m).preimage f).preimage π₀ =
              ((Q_M.dynamicalRefinement f m).preimage π₀).preimage eHat := by
            rw [← Finpartition.preimage_comp, ← Finpartition.preimage_comp,
              (semiconj_natExtProj0 hf.measurable).comp_eq]
          rw [hstep, ih]
      have h2 : ∀ m, (ζ.preimage ((eHat : NatExtOrbit f → NatExtOrbit f)^[M])).dynamicalRefinement
          eHat m = (ζ.dynamicalRefinement eHat m).preimage
            ((eHat : NatExtOrbit f → NatExtOrbit f)^[M]) := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finpartition.dynamicalRefinement_succ, ih, Finpartition.dynamicalRefinement_succ,
            Finpartition.preimage_inf, ← Finpartition.preimage_comp, ← Finpartition.preimage_comp,
            show (eHat : NatExtOrbit f → NatExtOrbit f)^[M] ∘ ⇑eHat =
              ⇑eHat ∘ (eHat : NatExtOrbit f → NatExtOrbit f)^[M] by
              funext ω
              exact (Function.iterate_succ_apply eHat M ω).symm.trans
                (Function.iterate_succ_apply' eHat M ω)]
      rw [h1 n, hQM_pre, h2 n]
    rw [← hproj.partitionEntropy_preimage (fun _ hC ↦
        Q_M.measurableSet_of_mem_dynamicalRefinement hQM_meas hf.measurable n hC), hcomm,
      (heHat.iterate M).partitionEntropy_preimage (fun _ hC ↦
        ζ.measurableSet_of_mem_dynamicalRefinement hζ_meas heHat.measurable n hC)]
  have hlim_lhs : Tendsto (fun n : ℕ ↦ openCoverStaticEntropy μ (dynSetCover f 𝒰 (M + n)) /
      ((M + n : ℕ) : ℝ)) atTop (𝓝 (romagnoliOpenCoverEntropy f μ 𝒰)) :=
    (hf.tendsto_openCoverStaticEntropy_div h𝒰_fin h𝒰_meas h𝒰_cov).comp
      ((tendsto_add_atTop_nat M).congr fun n ↦ Nat.add_comm n M)
  have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((M + n : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((M : ℝ) / (n : ℝ) + 1)) atTop (𝓝 (1 / (0 + 1))) :=
      tendsto_const_nhds.div
        ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds)
        (by norm_num)
    rw [zero_add, div_one] at h1
    refine h1.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hMn_ne : (M : ℝ) + (n : ℝ) ≠ 0 := by positivity
    push_cast; field_simp
  have hlim_rhs : Tendsto (fun n : ℕ ↦
      partitionEntropy μ (ξ₀.dynamicalRefinement f M) / ((M + n : ℕ) : ℝ) +
        ((n : ℝ) / ((M + n : ℕ) : ℝ)) *
          (partitionEntropy μHat (ζ.dynamicalRefinement eHat n) / (n : ℝ)))
      atTop (𝓝 (dynamicalPartitionEntropy eHat μHat ζ)) := by
    have hfirst : Tendsto (fun n : ℕ ↦
        partitionEntropy μ (ξ₀.dynamicalRefinement f M) / ((M + n : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp
        ((tendsto_add_atTop_nat M).congr fun n ↦ Nat.add_comm n M)
    simpa only [zero_add, one_mul] using
      hfirst.add (hratio.mul (heHat.tendsto_partitionEntropy_div hζ_meas))
  have hle_ζ : romagnoliOpenCoverEntropy f μ 𝒰 ≤ dynamicalPartitionEntropy eHat μHat ζ := by
    refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hξM_meas : ∀ C ∈ (ξ₀.dynamicalRefinement f M).parts, MeasurableSet C :=
      fun _ hC ↦ ξ₀.measurableSet_of_mem_dynamicalRefinement hξ₀_meas hf.measurable M hC
    have hQn_meas : ∀ C ∈ (Q_M.dynamicalRefinement f n).parts, MeasurableSet C :=
      fun _ hC ↦ Q_M.measurableSet_of_mem_dynamicalRefinement hQM_meas hf.measurable n hC
    have hξM_ref : IsCoverRefinement ((ξ₀.dynamicalRefinement f M).parts : Set (Set X))
        (dynSetCover f 𝒰 M) := by
      simpa using dynamicalRefinement_iterate_refines_dynSetCover_mul (f := f) (k := 1)
        (by simpa using hξ₀_ref) M
    have hbound : openCoverStaticEntropy μ (dynSetCover f 𝒰 (M + n)) ≤
        partitionEntropy μ (ξ₀.dynamicalRefinement f M) +
          partitionEntropy μHat (ζ.dynamicalRefinement eHat n) :=
      (openCoverStaticEntropy_le_partitionEntropy μ
        (fun _ hC ↦ Finpartition.measurableSet_of_mem_inf hξM_meas hQn_meas hC)
        (finpartition_inf_refines_dynSetCover_add hξM_ref (hQM_ref n))).trans
        ((partitionEntropy_inf_le_add hξM_meas hQn_meas).trans_eq (by rw [hQ_ent_eq n]))
    have hMn_pos : (0 : ℝ) < (M + n : ℕ) := Nat.cast_pos.mpr (by omega)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (div_le_div_of_nonneg_right hbound hMn_pos.le).trans_eq
      (by rw [add_div]; congr 1; field_simp)
  exact hle_ζ.trans ((heHat.dynamicalPartitionEntropy_le_add hξHat_meas hζ_meas).trans
    (by linarith))

end NaturalExtension

end MeasureTheory
