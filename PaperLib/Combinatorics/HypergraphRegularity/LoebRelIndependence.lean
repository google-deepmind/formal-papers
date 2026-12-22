module

public import PaperLib.Combinatorics.Hypergraph.HypergraphonLoebSpace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import PaperLib.Combinatorics.HypergraphRegularity.LoebFubini
import Mathlib.Tactic.Linarith

/-!
# Relative Independence in Loeb Spaces

This module proves the **Relative Independence Theorem** (`condExp_loeb_eq_lower`) for Loeb
measures on ultraproduct hypergraph spaces `LoebSpace n k`, factored onto the canonical
Loeb product relative independence theorem
(`LoebProduct.loeb_integral_mul_eq_condExp_mul_of_measurePreserving`) via the projection
`LoebSpace.mk : LoebProduct.FullSpace _ freeUltrafilter → LoebSpace n k` and a π-λ
induction (`MeasurableSpace.induction_on_inter`).
-/

public section

noncomputable section

open MeasureTheory Filter Finset Set
open scoped Topology ENNReal symmDiff

namespace TauCeti.UniformHypergraph

open PaperLib.UniformHypergraphon

/-- **Relative Independence in Loeb Spaces**: if `𝒢` is a finite family of coordinate subsets none
of which contains `S`, then for every `loebSub n k S`-measurable set `A`, the conditional
expectation of `A.indicator 1` given `(⨆ T ∈ 𝒢, loebSub n k T) ⊔ loebLower n k S` equals a.e. its
conditional expectation given `loebLower n k S`. -/
theorem condExp_loeb_eq_lower {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {k : ℕ}
    (S : Finset (Fin k)) (𝒢 : Finset (Finset (Fin k))) (h𝒢 : ∀ T ∈ 𝒢, ¬ S ⊆ T)
    {A : Set (LoebSpace n k)} (hA : MeasurableSet[loebSub n k S] A) :
    (loebMeasure n hn k)[A.indicator (1 : LoebSpace n k → ℝ) |
        (⨆ T ∈ 𝒢, loebSub n k T) ⊔ loebLower n k S] =ᵐ[loebMeasure n hn k]
      (loebMeasure n hn k)[A.indicator (1 : LoebSpace n k → ℝ) | loebLower n k S] := by
  classical
  let V : ℕ → Fin k → Type := fun m _ ↦ Fin (n m)
  let hFin : ∀ m t, Fintype (V m t) := fun _ _ ↦ inferInstance
  let hNE : ∀ m t, Nonempty (V m t) := fun m _ ↦ ⟨⟨0, hn m⟩⟩
  let mF := @LoebProduct.instMeasurableSpaceSpace k V hFin hNE freeUltrafilter Finset.univ
  let μ := loebMeasure n hn k
  let μF := @LoebProduct.loebFullMeasure k V hFin hNE freeUltrafilter freeUltrafilter_le_atTop
  have hmk_meas : @Measurable (LoebProduct.FullSpace V freeUltrafilter) (LoebSpace n k)
      mF (instMeasurableSpaceLoebSpace n k) LoebSpace.mk := by
    refine @measurable_generateFrom _ _ mF _ _ ?_
    rintro _ ⟨C, rfl⟩
    have hpre : LoebSpace.mk ⁻¹' internalSet (n := n) Finset.univ C =
        LoebProduct.intSet V freeUltrafilter Finset.univ (fun m ↦ (C m : Set _)) := rfl
    rw [hpre]
    exact @LoebProduct.measurableSet_of_isInternal k V hFin hNE freeUltrafilter Finset.univ _
      (LoebProduct.isInternal_intSet V freeUltrafilter Finset.univ _)
  have hp : @MeasurePreserving (LoebProduct.FullSpace V freeUltrafilter) (LoebSpace n k)
      mF (instMeasurableSpaceLoebSpace n k) LoebSpace.mk μF μ := by
    refine ⟨hmk_meas, ?_⟩
    have hagree : ∀ E ∈ internalAlgebra n k Finset.univ,
        (@Measure.map _ _ mF (instMeasurableSpaceLoebSpace n k) LoebSpace.mk μF) E = μ E := by
      rintro _ ⟨C, rfl⟩
      have hmeas : MeasurableSet (internalSet (n := n) Finset.univ C) :=
        loebSub_le n k Finset.univ _ (measurableSet_loebSub_internalSet Finset.univ C)
      have hpre : LoebSpace.mk ⁻¹' internalSet (n := n) Finset.univ C =
          LoebProduct.intSet V freeUltrafilter Finset.univ (fun m ↦ (C m : Set _)) := rfl
      rw [@Measure.map_apply _ _ mF (instMeasurableSpaceLoebSpace n k)
          μF LoebSpace.mk hmk_meas _ hmeas, hpre,
        @LoebProduct.loebMeasure_intSet k V hFin hNE freeUltrafilter freeUltrafilter_le_atTop
          Finset.univ,
        loebMeasure_internalSet hn Finset.univ C]
      congr 1
      change ultraLim (fun m ↦ @LoebProduct.finProb k V hFin Finset.univ m (C m : Set _)) = _
      refine ultraLim_congr (Eventually.of_forall fun m ↦ ?_)
      have hcardU : Fintype.card (@LoebProduct.Coord k V Finset.univ m) =
          (n m) ^ #(Finset.univ : Finset (Fin k)) := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
      rw [@LoebProduct.finProb_eq_div k V hFin Finset.univ m (C m : Set _),
        Set.ncard_coe_finset, hcardU, Nat.cast_pow]
    have hfin : @IsFiniteMeasure (LoebSpace n k) (instMeasurableSpaceLoebSpace n k)
        (@Measure.map _ _ mF (instMeasurableSpaceLoebSpace n k) LoebSpace.mk μF) := by
      refine ⟨?_⟩
      rw [@Measure.map_apply _ _ mF (instMeasurableSpaceLoebSpace n k)
        μF LoebSpace.mk hmk_meas Set.univ MeasurableSet.univ, Set.preimage_univ,
        @IsProbabilityMeasure.measure_univ _ mF μF (@LoebProduct.instIsProbabilityMeasureLoeb k V
          hFin hNE freeUltrafilter freeUltrafilter_le_atTop Finset.univ)]
      exact ENNReal.one_lt_top
    exact @ext_of_generate_finite (LoebSpace n k) (instMeasurableSpaceLoebSpace n k)
      (@Measure.map _ _ mF (instMeasurableSpaceLoebSpace n k) LoebSpace.mk μF) μ
      (internalAlgebra n k Finset.univ)
      ((loebSub_univ n k).symm.trans (loebSub_eq n k Finset.univ))
      (isPiSystem_internalAlgebra n k Finset.univ) hfin hagree
      (hagree Set.univ ⟨fun _ ↦ Finset.univ, (internalSet_univ Finset.univ).symm⟩)
  have hcomap_eq (T : Finset (Fin k)) :
      (loebSub n k T).comap LoebSpace.mk = LoebProduct.rawSubSigma V freeUltrafilter T := by
    rw [loebSub_eq, MeasurableSpace.comap_generateFrom, LoebProduct.rawSubSigma]
    congr 1; ext E; constructor
    · rintro ⟨_, ⟨C, rfl⟩, rfl⟩
      exact ⟨fun m ↦ (C m : Set _), rfl⟩
    · rintro ⟨B, rfl⟩
      refine ⟨internalSet T (fun m ↦ (B m).toFinset), ⟨_, rfl⟩, ?_⟩
      ext ω
      simp only [Set.mem_preimage, mem_internalSet_iff, LoebProduct.mem_intSet,
        LoebProduct.projFull_atStage, Set.mem_toFinset]
      rfl
  have hmSub (T : Finset (Fin k)) : (loebSub n k T).comap LoebSpace.mk ≤
      @LoebProduct.subSigma k V hFin hNE freeUltrafilter T :=
    (hcomap_eq T).symm ▸ @LoebProduct.rawSubSigma_le_subSigma k V hFin hNE freeUltrafilter T
  have hlower_eq :
      (loebLower n k S).comap LoebSpace.mk = LoebProduct.rawSsubSigma V freeUltrafilter S := by
    rw [loebLower_eq, LoebProduct.rawSsubSigma]
    simp_rw [MeasurableSpace.comap_iSup, hcomap_eq]
  have hmLower_comap : (loebLower n k S).comap LoebSpace.mk ≤
      @LoebProduct.ssubSigma k V hFin hNE freeUltrafilter S :=
    hlower_eq.symm ▸ @LoebProduct.rawSsubSigma_le_ssubSigma k V hFin hNE freeUltrafilter S
  have h_ae : ∀ E, MeasurableSet[@LoebProduct.ssubSigma k V hFin hNE freeUltrafilter S] E →
      ∃ E₀, MeasurableSet[(loebLower n k S).comap LoebSpace.mk] E₀ ∧
        μF (symmDiff E E₀) = 0 := fun _ hE ↦
    @LoebProduct.exists_comap_ssubSigma_ae_eq_of_raw_le k V hFin hNE
      freeUltrafilter freeUltrafilter_le_atTop _ LoebSpace.mk S (loebLower n k S) hlower_eq.ge _ hE
  have hA_amb : MeasurableSet A := loebSub_le n k S A hA
  have hIntA : Integrable (A.indicator (1 : LoebSpace n k → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hA_amb
  let ℐ : Finset (Finset (Fin k)) := 𝒢 ∪ S.ssubsets
  have hℐ_not_sup : ∀ T ∈ ℐ, ¬ S ⊆ T := fun T hT ↦
    (Finset.mem_union.mp hT).elim (h𝒢 T) (fun h2 hST ↦ (Finset.mem_ssubsets.mp h2).2 hST)
  have hsup_eq : (⨆ T ∈ 𝒢, loebSub n k T) ⊔ loebLower n k S = ⨆ T ∈ ℐ, loebSub n k T := by
    rw [loebLower_eq]
    refine le_antisymm
      (sup_le (iSup₂_le fun T hT ↦ le_iSup₂_of_le T (Finset.mem_union_left _ hT) le_rfl)
        (iSup₂_le fun T hT ↦ le_iSup₂_of_le T (Finset.mem_union_right _ hT) le_rfl))
      (iSup₂_le fun T hT ↦ (Finset.mem_union.mp hT).elim
        (fun h1 ↦ (le_iSup₂_of_le (f := fun T _ ↦ loebSub n k T) T h1 le_rfl).trans le_sup_left)
        (fun h2 ↦ (le_iSup₂_of_le (f := fun T _ ↦ loebSub n k T) T h2 le_rfl).trans le_sup_right))
  have hsup_le : (⨆ T ∈ 𝒢, loebSub n k T) ⊔ loebLower n k S ≤
      (inferInstance : MeasurableSpace (LoebSpace n k)) :=
    sup_le (iSup₂_le fun T _ ↦ loebSub_le n k T) (loebLower_le n k S)
  let f : LoebSpace n k → ℝ := A.indicator (1 : LoebSpace n k → ℝ)
  let g : LoebSpace n k → ℝ := μ[f | loebLower n k S]
  have hf_meas : Measurable[loebSub n k S] f := measurable_const.indicator hA
  have hf_bdd : ∃ C, ∀ x, |f x| ≤ C := ⟨1, fun x ↦ by by_cases hx : x ∈ A <;> simp [f, hx]⟩
  have hg_str_sup : StronglyMeasurable[(⨆ T ∈ 𝒢, loebSub n k T) ⊔ loebLower n k S] g :=
    (stronglyMeasurable_condExp (μ := μ) (m := loebLower n k S)).mono le_sup_right
  have hg_int : Integrable g μ := integrable_condExp
  let φ : LoebSpace n k → ℝ := fun x ↦ f x - g x
  have hφ_int : Integrable φ μ := hIntA.sub hg_int
  let piSys : Set (Set (LoebSpace n k)) :=
    {M | ∃ B : ∀ T : Finset (Fin k), ∀ m, Finset (T → Fin (n m)),
      M = ⋂ T ∈ ℐ, internalSet T (B T)}
  have hpi : IsPiSystem piSys := by
    rintro _ ⟨B₁, rfl⟩ _ ⟨B₂, rfl⟩ _
    refine ⟨fun T m ↦ B₁ T m ∩ B₂ T m, ?_⟩
    simp_rw [← internalSet_inter]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun ⟨h1, h2⟩ T hT ↦ ⟨h1 T hT, h2 T hT⟩,
      fun h ↦ ⟨fun T hT ↦ (h T hT).1, fun T hT ↦ (h T hT).2⟩⟩
  have hgen : (⨆ T ∈ 𝒢, loebSub n k T) ⊔ loebLower n k S = MeasurableSpace.generateFrom piSys := by
    rw [hsup_eq]
    refine le_antisymm (iSup₂_le fun T₀ hT₀ ↦ ?_) (MeasurableSpace.generateFrom_le ?_)
    · rw [loebSub_eq]
      refine MeasurableSpace.generateFrom_le fun E hE ↦ ?_
      rcases mem_internalAlgebra_iff.mp hE with ⟨C, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom
        ⟨fun T ↦ if h : T = T₀ then h ▸ C else fun _ ↦ Finset.univ, ?_⟩
      ext x
      simp only [Set.mem_iInter]
      refine ⟨fun hx T _ ↦ ?_, fun hx ↦ by simpa using hx T₀ hT₀⟩
      by_cases hT : T = T₀
      · subst hT; simpa using hx
      · simp [hT]
    · rintro _ ⟨B, rfl⟩
      exact MeasurableSet.biInter (Finset.countable_toSet ℐ) fun T hT ↦
        (le_iSup₂_of_le (f := fun T _ ↦ loebSub n k T) T hT le_rfl) _
          (measurableSet_loebSub_internalSet T (B T))
  have hkey_gen : ∀ (B : ∀ T : Finset (Fin k), ∀ m, Finset (T → Fin (n m))),
      ∫ x in (⋂ T ∈ ℐ, internalSet T (B T)), φ x ∂μ = 0 := fun B ↦ by
    let Mset : Set (LoebSpace n k) := ⋂ T ∈ ℐ, internalSet T (B T)
    have hM_amb : MeasurableSet Mset :=
      hsup_le _ (hgen.symm ▸ MeasurableSpace.measurableSet_generateFrom ⟨B, rfl⟩)
    let h : ℐ → LoebSpace n k → ℝ :=
      fun T ↦ (internalSet T.val (B T.val)).indicator (1 : LoebSpace n k → ℝ)
    have hprod_ind : ∀ x, (∏ i ∈ (Finset.univ : Finset ℐ), h i x) = Mset.indicator 1 x := by
      intro x
      by_cases hx : x ∈ Mset
      · rw [Set.indicator_of_mem hx, Pi.one_apply]
        refine Finset.prod_eq_one fun i _ ↦ ?_
        dsimp only [h]
        rw [Set.indicator_of_mem (Set.mem_iInter₂.mp hx i.val i.property), Pi.one_apply]
      · rw [Set.indicator_of_notMem hx]
        simp only [Mset, Set.mem_iInter, not_forall] at hx
        rcases hx with ⟨T, hT, hxT⟩
        exact Finset.prod_eq_zero (Finset.mem_univ (⟨T, hT⟩ : ℐ)) (Set.indicator_of_notMem hxT _)
    have hEq := @LoebProduct.loeb_integral_mul_eq_condExp_mul_of_measurePreserving
      k V hFin hNE freeUltrafilter freeUltrafilter_le_atTop
      (LoebSpace n k) (loebSub n k S) (loebLower n k S) (instMeasurableSpaceLoebSpace n k)
      μ (isProbabilityMeasure_loebMeasure n hn k) LoebSpace.mk hp
      S (loebSub_le n k S) (loebLower_le n k S) (hmSub S) hmLower_comap h_ae
      ℐ (Finset.univ : Finset ℐ) (fun i : ℐ ↦ i.val) (fun i ↦ loebSub n k i.val)
      (fun i _ ↦ loebSub_le n k i.val) (fun i _ ↦ hmSub i.val)
          (fun i _ ↦ hℐ_not_sup i.val i.property)
      f hf_meas hf_bdd h
      (fun i _ ↦ measurable_const.indicator (measurableSet_loebSub_internalSet i.val (B i.val)))
      (fun i _ ↦ ⟨1, fun x ↦ by by_cases hx : x ∈ internalSet i.val (B i.val) <;> simp [h, hx]⟩)
    simp_rw [hprod_ind] at hEq
    have hL : ∫ x in Mset, f x ∂μ = ∫ x, f x * Mset.indicator 1 x ∂μ := by
      rw [← integral_indicator hM_amb]
      congr 1; ext x; by_cases hx : x ∈ Mset <;> simp [hx]
    have hR : ∫ x in Mset, g x ∂μ = ∫ x, g x * Mset.indicator 1 x ∂μ := by
      rw [← integral_indicator hM_amb]
      congr 1; ext x; by_cases hx : x ∈ Mset <;> simp [hx]
    dsimp only [φ]
    rw [integral_sub hIntA.integrableOn hg_int.integrableOn, hL, hR, hEq, sub_self]
  have hall_zero : ∀ M : Set (LoebSpace n k),
      MeasurableSet[(⨆ T ∈ 𝒢, loebSub n k T) ⊔ loebLower n k S] M →
      ∫ x in M, φ x ∂μ = 0 := by
    intro M hM
    induction M, hM using MeasurableSpace.induction_on_inter hgen hpi with
    | empty => simp
    | basic s hs => rcases hs with ⟨B, rfl⟩; exact hkey_gen B
    | compl t ht ih =>
      have hadd := integral_add_compl (hsup_le t ht) hφ_int
      have htot : ∫ x, φ x ∂μ = 0 := by
        dsimp only [φ]
        rw [integral_sub hIntA hg_int, integral_condExp (loebLower_le n k S), sub_self]
      linarith
    | iUnion f hdisj hf ih =>
      rw [integral_iUnion (fun i ↦ hsup_le _ (hf i)) hdisj hφ_int.integrableOn]
      simp [ih]
  refine (ae_eq_condExp_of_forall_setIntegral_eq hsup_le hIntA
    (fun _ _ _ ↦ hg_int.integrableOn) ?_ hg_str_sup.aestronglyMeasurable).symm
  intro M hM _
  have h0 := hall_zero M hM
  dsimp only [φ] at h0
  rw [integral_sub hIntA.integrableOn hg_int.integrableOn] at h0
  linarith

end TauCeti.UniformHypergraph
