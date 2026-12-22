module

public import PaperLib.Combinatorics.Hypergraph.HypergraphonQuantileHierarchy

import PaperLib.Combinatorics.HypergraphRegularity.ProductRemoval
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Raw Hypergraphon Extraction via Quantile Composition

This module composes the symmetric conditional quantile kernels from
`PaperLib.Combinatorics.Hypergraph.HypergraphonQuantileHierarchy` by strong induction on
subset cardinality to extract a Borel-measurable `[0, 1]`-valued raw hypergraphon kernel
`Ψ : (ProperSubIdx k → ℝ) → ℝ` from a sequence of finite `k`-uniform hypergraphs `G m` on
`Fin (n m)` (`2 ≤ k`, `n m → ∞`):

1. **Embedding projections (`projEmb`, `measurePreserving_projEmb`, `symmCodeRV_projEmb`,
   `loebLower_comap_projEmb`, `symmBitFamily_indep_of_full`)**:
   transfers coded random variables, lower σ-algebras, and symmetric bit-family independence
   along injective vertex maps `Fin s ↪ Fin N`.
2. **Raw hypergraphon extraction (`exists_raw_hypergraphon_of_tendsto_homDensity`)**:
   assembles the symmetric bit families `βOf` (`1 ≤ s`), composes the quantile functions `q_s`
   along all proper nonempty subsets of `Fin k`, factors the conditional edge expectation,
   clamps to `[0, 1]`, and verifies almost-sure `Equiv.Perm (Fin k)`-invariance and the
   conditional edge-density representation along every `k`-subset `e : Finset (Fin r)`.

## Main declarations

* `UniformHypergraphon.exists_raw_hypergraphon_of_tendsto_homDensity`

## References

* Oleg Pikhurko, *On the Limit of the Positive $\ell$-Degree Turán Problem*, arXiv:2302.08123
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Set TauCeti TauCeti.UniformHypergraph
open scoped Topology ENNReal NNReal

namespace UniformHypergraphon

open PaperLib.UniformHypergraphon

/-! ### Coordinate projections along injective embeddings -/

section EmbeddingProjections

private noncomputable def projEmb {n : ℕ → ℕ} {s N : ℕ} (ι : Fin s ↪ Fin N)
    (x : LoebSpace n N) : LoebSpace n s :=
  reindexLoeb ι x

private lemma projEmb_def {n : ℕ → ℕ} {s N : ℕ} (ι : Fin s ↪ Fin N) (x : LoebSpace n N) :
    projEmb ι x = reindexLoeb ι x := rfl

private lemma internalSet_congr_set {n : ℕ → ℕ} {k : ℕ} {S₁ S₂ : Finset (Fin k)} (h : S₁ = S₂)
    (C₁ : ∀ m, Finset (S₁ → Fin (n m))) (C₂ : ∀ m, Finset (S₂ → Fin (n m)))
    (hC : ∀ m (u : S₁ → Fin (n m)), u ∈ C₁ m ↔ (fun v : S₂ ↦ u ⟨v.val, h ▸ v.property⟩) ∈ C₂ m) :
    internalSet (n := n) S₁ C₁ = internalSet (n := n) S₂ C₂ := by
  subst h; congr 1; funext m; ext u; exact hC m u

private lemma projEmb_preimage_internalSet {n : ℕ → ℕ} {s N : ℕ} (ι : Fin s ↪ Fin N)
    (T : Finset (Fin s)) (C : ∀ m, Finset (T → Fin (n m))) :
    projEmb (n := n) ι ⁻¹' internalSet T C =
      internalSet (mapEmb ι T) (mapCEmb ι T C) := by
  change reindexLoeb ι ⁻¹' internalSet T C = _
  rw [reindexLoeb_preimage_internalSet ι T C]
  refine internalSet_congr_set rfl _ _ fun m u ↦ ?_
  rw [mapCEmb_def]
  constructor
  · intro hu
    rcases Finset.mem_map.mp hu with ⟨v, hv, hEq⟩
    refine Finset.mem_map.mpr ⟨v, hv, funext fun w ↦ ?_⟩
    have h1 : v ⟨(Finset.mem_map.mp w.property).choose,
        (Finset.mem_map.mp w.property).choose_spec.1⟩ = u w :=
      congrFun hEq w
    change v ((equivMapEmb ι T).symm w) = u w
    have hidx : (⟨(Finset.mem_map.mp w.property).choose,
        (Finset.mem_map.mp w.property).choose_spec.1⟩ : T) = (equivMapEmb ι T).symm w := by
      apply Subtype.ext; apply ι.injective
      exact (Finset.mem_map.mp w.property).choose_spec.2.trans
        (congrArg Subtype.val ((equivMapEmb ι T).apply_symm_apply w)).symm
    rw [← hidx]; exact h1
  · intro hu
    rcases Finset.mem_map.mp hu with ⟨v, hv, hEq⟩
    refine Finset.mem_map.mpr ⟨v, hv, funext fun w ↦ ?_⟩
    have h1 : v ((equivMapEmb ι T).symm w) = u w := congrFun hEq w
    change v ⟨(Finset.mem_map.mp w.property).choose,
        (Finset.mem_map.mp w.property).choose_spec.1⟩ = u w
    have hidx : (⟨(Finset.mem_map.mp w.property).choose,
        (Finset.mem_map.mp w.property).choose_spec.1⟩ : T) = (equivMapEmb ι T).symm w := by
      apply Subtype.ext; apply ι.injective
      exact (Finset.mem_map.mp w.property).choose_spec.2.trans
        (congrArg Subtype.val ((equivMapEmb ι T).apply_symm_apply w)).symm
    rw [hidx]; exact h1

private lemma measurable_projEmb_sub {n : ℕ → ℕ} {s N : ℕ} (ι : Fin s ↪ Fin N)
    (T : Finset (Fin s)) :
    Measurable[loebSub n N (mapEmb ι T), loebSub n s T] (projEmb (n := n) ι) := by
  rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map, loebSub_eq]
  refine MeasurableSpace.generateFrom_le fun E hE ↦ ?_
  rcases mem_internalAlgebra_iff.mp hE with ⟨C, rfl⟩
  change MeasurableSet[loebSub n N (mapEmb ι T)] (projEmb (n := n) ι ⁻¹' internalSet T C)
  rw [projEmb_preimage_internalSet]
  exact measurableSet_loebSub_internalSet _ _

private lemma measurable_projEmb {n : ℕ → ℕ} {s N : ℕ} (ι : Fin s ↪ Fin N) :
    Measurable (projEmb (n := n) ι) :=
  (measurable_projEmb_sub ι (FullIdx s)).mono
    (loebSub_le n N _)
    (by rw [FullIdx_def, loebSub_univ])

private lemma measurePreserving_projEmb {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {s N : ℕ}
    (ι : Fin s ↪ Fin N) :
    MeasurePreserving (projEmb (n := n) ι) (loebMeasure n hn N) (loebMeasure n hn s) := by
  refine ⟨measurable_projEmb ι, ?_⟩
  let μs := loebMeasure n hn s
  let μN := loebMeasure n hn N
  have hpi_sys : IsPiSystem
      {E : Set (LoebSpace n s) |
        ∃ (T : Finset (Fin s)) (C : ∀ m, Finset (T → Fin (n m))), E = internalSet T C} := by
    rintro _ ⟨T₁, C₁, rfl⟩ _ ⟨T₂, C₂, rfl⟩ _
    refine ⟨T₁ ∪ T₂, fun m ↦ liftFinset Finset.subset_union_left (C₁ m) ∩
      liftFinset Finset.subset_union_right (C₂ m), ?_⟩
    rw [← internalSet_lift (n := n) (S := T₁) (T := T₁ ∪ T₂) Finset.subset_union_left,
      ← internalSet_lift (n := n) (S := T₂) (T := T₁ ∪ T₂) Finset.subset_union_right,
      ← internalSet_inter]
  refine ext_of_generate_finite _ (instMeasurableSpaceLoebSpace_eq_generateFrom n s) hpi_sys
    (fun E hE ↦ ?_) (by simp)
  rcases hE with ⟨T, C, rfl⟩
  rw [Measure.map_apply (measurable_projEmb ι)
      (loebSub_le n s T _ (measurableSet_loebSub_internalSet _ _)),
    projEmb_preimage_internalSet]
  have hreal : μN.real (internalSet (mapEmb ι T) (mapCEmb ι T C)) = μs.real (internalSet T C) := by
    rw [loebMeasure_real_internalSet, loebMeasure_real_internalSet]
    congr 1; funext m
    rw [card_mapEmb, mapCEmb_def, Finset.card_map]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μN _) (measure_ne_top μs _)).mp hreal

private lemma mapCEmb_pullFinset_symm_emb {n : ℕ → ℕ} {s N r : ℕ} (ι : Fin s ↪ Fin N)
    (T : Finset (Fin s)) (hT : #T = r)
    (E₀ : ∀ m, Finset (FullTuple (n m) r)) (hE₀ : IsSymmTupleSet E₀) :
    mapCEmb ι T (fun m ↦ pullFinset hT (E₀ m)) =
      fun m ↦ pullFinset ((card_mapEmb ι T).trans hT) (E₀ m) := by
  funext m; ext u
  let ψ : T ≃ mapEmb ι T := equivMapEmb ι T
  let φ₁ : Fin r ≃ T := (Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans hT)).symm
  let φ₂ : Fin r ≃ mapEmb ι T :=
    (Fintype.equivFinOfCardEq
      ((Fintype.card_coe (mapEmb ι T)).trans ((card_mapEmb ι T).trans hT))).symm
  let σ : Equiv.Perm (Fin r) := φ₁.trans (ψ.trans φ₂.symm)
  simp only [mapCEmb_def, Finset.mem_map, Equiv.coe_toEmbedding, mem_pullFinset_iff]
  have hEq_perm : (fun i : FullIdx r ↦ u (ψ (φ₁ i.val))) =
      permFullTuple σ (fun i : FullIdx r ↦ u (φ₂ i.val)) := funext fun i ↦ by
    simp only [permFullTuple_apply, σ, Equiv.trans_apply, Equiv.apply_symm_apply]
  refine ⟨fun ⟨v, hv, hEq⟩ ↦ ?_, fun hu ↦ ⟨fun t : T ↦ u (ψ t), ?_, ?_⟩⟩
  · have hv' : v = fun t : T ↦ u (ψ t) := funext fun t ↦ by
      have h1 := congrFun hEq (ψ t)
      simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq] at h1
      change v (ψ.symm (ψ t)) = u (ψ t) at h1
      rwa [ψ.symm_apply_apply] at h1
    rw [hv'] at hv
    rw [hEq_perm] at hv
    exact (hE₀ m σ _).mp hv
  · rw [hEq_perm]
    exact (hE₀ m σ _).mpr hu
  · funext w
    simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq]
    exact congrArg u (ψ.apply_symm_apply w)

private lemma symmCodeRV_projEmb {n : ℕ → ℕ} {s N r : ℕ}
    (𝒞 : ℕ → ∀ m, Finset (FullTuple (n m) r)) (h𝒞 : ∀ j, IsSymmTupleSet (𝒞 j))
    (ι : Fin s ↪ Fin N) (T : Finset (Fin s)) (hT : #T = r) (x : LoebSpace n N) :
    symmCodeRV 𝒞 T hT (projEmb ι x) =
      symmCodeRV 𝒞 (mapEmb ι T) ((card_mapEmb ι T).trans hT) x := by
  rw [symmCodeRV_apply, symmCodeRV_apply]
  congr 1; funext j
  have hiff : projEmb ι x ∈ internalSet T (fun m ↦ pullFinset hT (𝒞 j m)) ↔
      x ∈ internalSet (mapEmb ι T)
        (fun m ↦ pullFinset ((card_mapEmb ι T).trans hT) (𝒞 j m)) := by
    rw [← Set.mem_preimage, projEmb_preimage_internalSet,
      mapCEmb_pullFinset_symm_emb ι T hT (𝒞 j) (h𝒞 j)]
  rw [hiff]

private lemma loebLower_comap_projEmb {n : ℕ → ℕ} {s N : ℕ} (ι : Fin s ↪ Fin N)
    (T : Finset (Fin s)) :
    MeasurableSpace.comap (projEmb (n := n) ι) (loebLower n s T) =
      loebLower n N (mapEmb ι T) := by
  refine le_antisymm ?_ ?_
  · rw [loebLower_eq, MeasurableSpace.comap_iSup (g := projEmb (n := n) ι)]
    refine iSup_le fun U ↦ ?_
    rw [MeasurableSpace.comap_iSup (g := projEmb (n := n) ι)]
    refine iSup_le fun hU ↦ ?_
    have hsub : mapEmb ι U ⊂ mapEmb ι T := Finset.map_ssubset_map.mpr (Finset.mem_ssubsets.mp hU)
    exact (measurable_projEmb_sub ι U).comap_le.trans (loebSub_le_loebLower hsub)
  · rw [loebLower_eq]; refine iSup₂_le fun V hV ↦ ?_
    have hV_sub : V ⊂ mapEmb ι T := Finset.mem_ssubsets.mp hV
    let U : Finset (Fin s) := T.filter fun i ↦ ι i ∈ V
    have hmapU : mapEmb ι U = V := by
      ext v; simp only [mapEmb_def, U, Finset.mem_map, Finset.mem_filter]
      refine ⟨fun ⟨i, ⟨_, hiV⟩, hiv⟩ ↦ hiv ▸ hiV, fun hvV ↦ ?_⟩
      rcases Finset.mem_map.mp (hV_sub.subset hvV) with ⟨i, hiT, hiv⟩
      exact ⟨i, ⟨hiT, hiv ▸ hvV⟩, hiv⟩
    have hU_sub : U ⊂ T := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun hEq ↦ hV_sub.ne ?_⟩
      rw [← hmapU, hEq]
    have hle : loebSub n N V ≤ MeasurableSpace.comap (projEmb ι) (loebSub n s U) := by
      rw [← hmapU, loebSub_eq]
      refine MeasurableSpace.generateFrom_le fun E hE ↦ ?_
      rcases mem_internalAlgebra_iff.mp hE with ⟨D, rfl⟩
      let ψ : U ≃ mapEmb ι U := equivMapEmb ι U
      let D' : ∀ m, Finset (U → Fin (n m)) := fun m ↦
        Finset.univ.filter fun u : U → Fin (n m) ↦ (fun w : mapEmb ι U ↦ u (ψ.symm w)) ∈ D m
      have hpre_eq : projEmb ι ⁻¹' internalSet U D' = internalSet (mapEmb ι U) D := by
        rw [projEmb_preimage_internalSet]
        congr 1; funext m; ext v
        simp only [mapCEmb_def, D', Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter,
          Finset.mem_univ, true_and]
        refine ⟨fun ⟨u, hu, hEq⟩ ↦ ?_, fun hv ↦ ⟨fun t : U ↦ v (ψ t), ?_, ?_⟩⟩
        · have huv : (fun w : mapEmb ι U ↦ u (ψ.symm w)) = v := funext fun w ↦ by
            have h1 := congrFun hEq w
            simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq] at h1
            exact h1
          rwa [← huv]
        · have hveq : (fun w : ↥(mapEmb ι U) ↦ v (ψ (ψ.symm w))) = v :=
            funext fun w ↦ congrArg v (ψ.apply_symm_apply w)
          rw [hveq]; exact hv
        · funext w
          simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq]
          exact congrArg v (ψ.apply_symm_apply w)
      rw [← hpre_eq]
      exact ⟨internalSet U D', measurableSet_loebSub_internalSet U D', rfl⟩
    exact hle.trans (MeasurableSpace.comap_mono (loebSub_le_loebLower hU_sub))

private lemma symmBitFamily_toRV_projEmb {n : ℕ → ℕ} {s N r : ℕ}
    (β : SymmBitFamily n r) (ι : Fin s ↪ Fin N)
    (T : Finset (Fin s)) (hT : #T = r) (x : LoebSpace n N) :
    β.toRV hT (projEmb ι x) = β.toRV ((card_mapEmb ι T).trans hT) x := by
  rw [SymmBitFamily.toRV_apply, SymmBitFamily.toRV_apply]
  congr 1; funext j; congr 1
  have hiff : projEmb ι x ∈ β.bitEvent hT j ↔
      x ∈ β.bitEvent ((card_mapEmb ι T).trans hT) j := by
    simp only [SymmBitFamily.bitEvent_def, Set.mem_iInter, Set.mem_iUnion]
    refine forall_congr' fun L ↦ exists_congr fun l ↦ exists_congr fun _ ↦ ?_
    rw [← Set.mem_preimage, projEmb_preimage_internalSet,
      mapCEmb_pullFinset_symm_emb ι T hT (β.approx j l) (β.symm j l)]
  by_cases h1 : projEmb ι x ∈ β.bitEvent hT j
  · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hiff.mp h1), Pi.one_apply, Pi.one_apply]
  · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (fun h2 ↦ h1 (hiff.mpr h2))]

private lemma symmBitFamily_toRV_congr_set {n : ℕ → ℕ} {N r : ℕ}
    (β : SymmBitFamily n r) {B₁ B₂ : Finset (Fin N)} (hB₁ : #B₁ = r) (hB₂ : #B₂ = r)
    (hEq : B₁ = B₂) :
    β.toRV hB₁ = β.toRV hB₂ := by
  subst hEq; rfl

private lemma symmBitFamily_indep_of_full {n : ℕ → ℕ} (hn : ∀ m, 0 < n m)
    {s : ℕ} (β : SymmBitFamily n s)
    (hdist : (loebMeasure n hn s).map (β.toRV (card_fullIdx s)) = unitIntervalMeasure)
    (hindep : Indep (MeasurableSpace.comap (β.toRV (card_fullIdx s)) inferInstance)
      (loebLower n s (FullIdx s)) (loebMeasure n hn s))
    {N : ℕ} {B : Finset (Fin N)} (hB : #B = s) :
    (loebMeasure n hn N).map (β.toRV hB) = unitIntervalMeasure ∧
      Indep (MeasurableSpace.comap (β.toRV hB) inferInstance)
        (loebLower n N B) (loebMeasure n hn N) := by
  let ι : Fin s ↪ Fin N :=
    (B.orderIsoOfFin hB).toEmbedding.trans (Function.Embedding.subtype _)
  have hmap_full : mapEmb ι (FullIdx s) = B := by
    ext v; simp only [mapEmb_def, FullIdx_def, Finset.mem_map, Finset.mem_univ, true_and, ι,
      Function.Embedding.trans_apply, Function.Embedding.coe_subtype]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ ((B.orderIsoOfFin hB) i).property,
      fun hv ↦ ⟨(B.orderIsoOfFin hB).symm ⟨v, hv⟩,
        congrArg Subtype.val ((B.orderIsoOfFin hB).apply_symm_apply ⟨v, hv⟩)⟩⟩
  have hRV_eq : β.toRV hB = β.toRV (card_fullIdx s) ∘ projEmb ι := by
    funext x; dsimp only [Function.comp_apply]
    rw [symmBitFamily_toRV_projEmb β ι (FullIdx s) (card_fullIdx s) x]
    exact congrFun (symmBitFamily_toRV_congr_set β hB _ hmap_full.symm) x
  have hmp := measurePreserving_projEmb hn ι
  have hRV_full_meas : Measurable (β.toRV (card_fullIdx s)) :=
    (β.measurable_toRV (card_fullIdx s)).mono (loebSub_le n s _) le_rfl
  refine ⟨?_, ?_⟩
  · rw [hRV_eq, ← Measure.map_map hRV_full_meas hmp.measurable, hmp.map_eq]; exact hdist
  · rw [hRV_eq, ← MeasurableSpace.comap_comp,
      ← hmap_full, ← loebLower_comap_projEmb ι (FullIdx s)]
    refine IndepSets.indep
      (m1 := MeasurableSpace.comap (projEmb ι)
        (MeasurableSpace.comap (β.toRV (card_fullIdx s)) inferInstance))
      (m2 := MeasurableSpace.comap (projEmb ι) (loebLower n s (FullIdx s)))
      (by rw [MeasurableSpace.comap_comp]; exact (hRV_full_meas.comp hmp.measurable).comap_le)
      ((MeasurableSpace.comap_mono (loebLower_le n s _)).trans hmp.measurable.comap_le)
      (@MeasurableSpace.isPiSystem_measurableSet (LoebSpace n N)
        (MeasurableSpace.comap (projEmb ι)
          (MeasurableSpace.comap (β.toRV (card_fullIdx s)) inferInstance)))
      (@MeasurableSpace.isPiSystem_measurableSet (LoebSpace n N)
        (MeasurableSpace.comap (projEmb ι) (loebLower n s (FullIdx s))))
      (@MeasurableSpace.generateFrom_measurableSet (LoebSpace n N)
        (MeasurableSpace.comap (projEmb ι)
          (MeasurableSpace.comap (β.toRV (card_fullIdx s)) inferInstance))).symm
      (@MeasurableSpace.generateFrom_measurableSet (LoebSpace n N)
        (MeasurableSpace.comap (projEmb ι) (loebLower n s (FullIdx s)))).symm ?_
    rw [IndepSets_iff]
    rintro _ _ ⟨A₁, hA₁, rfl⟩ ⟨A₂, hA₂, rfl⟩
    rw [← Set.preimage_inter, ← Measure.map_apply hmp.measurable
        ((hRV_full_meas.comap_le A₁ hA₁).inter (loebLower_le n s _ A₂ hA₂)),
      ← Measure.map_apply hmp.measurable (hRV_full_meas.comap_le A₁ hA₁),
      ← Measure.map_apply hmp.measurable (loebLower_le n s _ A₂ hA₂), hmp.map_eq]
    exact (Indep_iff _ _ (loebMeasure n hn s)).mp hindep A₁ A₂ hA₁ hA₂

end EmbeddingProjections

/-! ### Raw hypergraphon extraction by quantile composition -/

section RawExtraction

private lemma symmCodeRV_congr_set {n : ℕ → ℕ} {k : ℕ}
    (𝒞 : ∀ s : ℕ, 1 ≤ s → s ≤ k - 1 → ℕ → ∀ m, Finset (FullTuple (n m) s))
    {S₁ S₂ : Finset (Fin k)} (h1a : 1 ≤ #S₁) (h1b : #S₁ ≤ k - 1)
    (h2a : 1 ≤ #S₂) (h2b : #S₂ ≤ k - 1) (hS : S₁ = S₂) :
    symmCodeRV (𝒞 #S₁ h1a h1b) S₁ rfl = symmCodeRV (𝒞 #S₂ h2a h2b) S₂ rfl := by
  subst hS; rfl

private lemma symmCodeRV_congr_card {n : ℕ → ℕ} {N k : ℕ}
    (𝒞 : ∀ s : ℕ, 1 ≤ s → s ≤ k - 1 → ℕ → ∀ m, Finset (FullTuple (n m) s))
    {s₁ s₂ : ℕ} (h1a : 1 ≤ s₁) (h1b : s₁ ≤ k - 1)
    (h2a : 1 ≤ s₂) (h2b : s₂ ≤ k - 1)
    (B : Finset (Fin N)) (hB₁ : #B = s₁) (hB₂ : #B = s₂) (hs : s₁ = s₂) :
    symmCodeRV (𝒞 s₁ h1a h1b) B hB₁ = symmCodeRV (𝒞 s₂ h2a h2b) B hB₂ := by
  subst hs; rfl

private lemma symmBitFamily_toRV_βLow_eq {n : ℕ → ℕ} {k s₁ s₂ N : ℕ}
    (βLow : ∀ s : ℕ, 1 ≤ s → s ≤ k - 1 → SymmBitFamily n s)
    (h1a : 1 ≤ s₁) (h1b : s₁ ≤ k - 1)
    (h2a : 1 ≤ s₂) (h2b : s₂ ≤ k - 1) (hs : s₁ = s₂)
    {B₁ B₂ : Finset (Fin N)} (h1 : #B₁ = s₁) (h2 : #B₂ = s₂) (hEq : B₁ = B₂) :
    (βLow s₁ h1a h1b).toRV h1 = (βLow s₂ h2a h2b).toRV h2 := by
  subst hs; subst hEq; rfl

private lemma symmBitFamily_toRV_family_eq {n : ℕ → ℕ} {s₁ s₂ N : ℕ}
    (fam : ∀ s : ℕ, 1 ≤ s → SymmBitFamily n s)
    (h1a : 1 ≤ s₁) (h2a : 1 ≤ s₂) (hs : s₁ = s₂)
    {B₁ B₂ : Finset (Fin N)} (h1 : #B₁ = s₁) (h2 : #B₂ = s₂) (hEq : B₁ = B₂) :
    (fam s₁ h1a).toRV h1 = (fam s₂ h2a).toRV h2 := by
  subst hs; subst hEq; rfl

private lemma symmUniformRV_projEmb {n : ℕ → ℕ} {s N k₁ k₂ : ℕ}
    (βOf : ∀ r : ℕ, 1 ≤ r → SymmBitFamily n r)
    (ι : Fin s ↪ Fin N)
    (B₁ : BoundedSubIdx (Fin s) (k₁ - 1)) (B₂ : BoundedSubIdx (Fin N) (k₂ - 1))
    (hEq : mapEmb ι B₁.val = B₂.val) (x : LoebSpace n N) :
    symmUniformRV βOf B₁ (projEmb ι x) = symmUniformRV βOf B₂ x := by
  rw [symmUniformRV_apply, symmUniformRV_apply,
    symmBitFamily_toRV_projEmb (βOf #B₁.val B₁.property.1) ι B₁.val rfl x]
  have hs : #B₁.val = #B₂.val := by rw [← hEq, card_mapEmb]
  have hfn := symmBitFamily_toRV_family_eq βOf B₁.property.1 B₂.property.1 hs
    (B₁ := mapEmb ι B₁.val) (B₂ := B₂.val) ((card_mapEmb ι B₁.val).trans rfl) rfl hEq
  exact congrFun hfn x

private lemma projEmb_preimage_edgeTuples {n : ℕ → ℕ} {k r : ℕ}
    (G : ∀ m, UniformHypergraph k (Fin (n m)))
    (ι : Fin k ↪ Fin r) (e : Finset (Fin r)) (hmape : mapEmb ι (FullIdx k) = e) :
    projEmb (n := n) ι ⁻¹' internalSet (n := n) (FullIdx k) (edgeTuples G) =
      internalSet (n := n) e (edgeSubTuples G e) := by
  rw [projEmb_preimage_internalSet]
  refine internalSet_congr_set hmape _ _ fun m u ↦ ?_
  simp only [mapCEmb_def, edgeTuples_def, edgeSubTuples_def, Finset.mem_map,
    Equiv.coe_toEmbedding, Finset.mem_filter, Finset.mem_univ, true_and]
  have hmem_e : ∀ i : FullIdx k, (equivMapEmb ι (FullIdx k) i).val ∈ e := fun i ↦
    hmape ▸ (equivMapEmb ι (FullIdx k) i).property
  refine ⟨fun ⟨v, hv, hEq⟩ ↦ ?_, fun hu ↦ ?_⟩
  · have himg : Finset.univ.image (fun w : e ↦ u ⟨w.val, hmape.symm ▸ w.property⟩) =
        Finset.univ.image v := by
      ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨w, hwa⟩ ↦ ?_, fun ⟨i, hia⟩ ↦
        ⟨⟨(equivMapEmb ι (FullIdx k) i).val, hmem_e i⟩, ?_⟩⟩
      · let i := (equivMapEmb ι (FullIdx k)).symm ⟨w.val, hmape.symm ▸ w.property⟩
        refine ⟨i, ?_⟩
        have h1 := congrFun hEq (equivMapEmb ι (FullIdx k) i)
        simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq,
          Equiv.symm_apply_apply] at h1
        have hw_eq : (equivMapEmb ι (FullIdx k) i).val = w.val :=
          congrArg Subtype.val ((equivMapEmb ι (FullIdx k)).apply_symm_apply
            ⟨w.val, hmape.symm ▸ w.property⟩)
        exact h1.trans (by convert hwa using 2; exact Subtype.ext hw_eq)
      · have h1 := congrFun hEq (equivMapEmb ι (FullIdx k) i)
        simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq,
          Equiv.symm_apply_apply] at h1
        exact h1.symm.trans hia
    rwa [himg]
  · refine ⟨fun i : FullIdx k ↦
      u ⟨(equivMapEmb ι (FullIdx k) i).val, (equivMapEmb ι (FullIdx k) i).property⟩, ?_, ?_⟩
    · have himg : Finset.univ.image
          (fun i : FullIdx k ↦
            u ⟨(equivMapEmb ι (FullIdx k) i).val, (equivMapEmb ι (FullIdx k) i).property⟩) =
          Finset.univ.image (fun w : e ↦ u ⟨w.val, hmape.symm ▸ w.property⟩) := by
        ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨⟨(equivMapEmb ι (FullIdx k) i).val, hmem_e i⟩, hi⟩,
          fun ⟨w, hw⟩ ↦ ⟨(equivMapEmb ι (FullIdx k)).symm ⟨w.val, hmape.symm ▸ w.property⟩, by
            have h1 := congrArg Subtype.val ((equivMapEmb ι (FullIdx k)).apply_symm_apply
              ⟨w.val, hmape.symm ▸ w.property⟩)
            convert hw using 2; exact Subtype.ext h1⟩⟩
      rwa [himg]
    · funext w
      simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq]
      congr 1; apply Subtype.ext
      exact congrArg Subtype.val ((equivMapEmb ι (FullIdx k)).apply_symm_apply w)

private lemma raw_hypergraphon_edge_condExp {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {k : ℕ}
    (hk : 2 ≤ k) (G : ∀ m, UniformHypergraph k (Fin (n m)))
    (βOf : ∀ s : ℕ, 1 ≤ s → SymmBitFamily n s)
    (Ψ : (ProperSubIdx k → ℝ) → ℝ)
    (hΨ_meas : Measurable Ψ)
    (hΨ_Icc : ∀ ω : ProperSubIdx k → ℝ, Ψ ω ∈ Set.Icc (0 : ℝ) 1)
    (hΨ_k_ae :
      (loebMeasure n hn k)[(internalSet (FullIdx k) (edgeTuples G)).indicator
          (1 : LoebSpace n k → ℝ) | loebLower n k (FullIdx k)] =ᵐ[loebMeasure n hn k]
        fun x ↦ Ψ (fun B : ProperSubIdx k ↦ symmUniformRV βOf B x))
    (r : ℕ) (e : Finset (Fin r)) (he : #e = k) :
    (fun x : LoebSpace n r ↦
        Ψ (restrictEdge e (e.orderIsoOfFin he).toEquiv
          (fun B : BoundedSubIdx (Fin r) (k - 1) ↦ symmUniformRV βOf B x))) =ᵐ[
      loebMeasure n hn r]
      (loebMeasure n hn r)[(internalSet e (edgeSubTuples G e)).indicator
        (1 : LoebSpace n r → ℝ) | loebLower n r e] := by
  classical
  let μk := loebMeasure n hn k
  let μr := loebMeasure n hn r
  let φe : Fin k ≃ e := (e.orderIsoOfFin he).toEquiv
  let ιe : Fin k ↪ Fin r := φe.toEmbedding.trans (Function.Embedding.subtype _)
  have hmape : mapEmb ιe (FullIdx k) = e := by
    ext v; simp only [mapEmb_def, FullIdx_def, Finset.mem_map, Finset.mem_univ, true_and, ιe,
      Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (φe i).property,
      fun hv ↦ ⟨φe.symm ⟨v, hv⟩, congrArg Subtype.val (φe.apply_symm_apply ⟨v, hv⟩)⟩⟩
  have hmpe := measurePreserving_projEmb hn ιe
  have hrest_eq : ∀ z : LoebSpace n r,
      restrictEdge e φe (fun B : BoundedSubIdx (Fin r) (k - 1) ↦ symmUniformRV βOf B z) =
        fun B : ProperSubIdx k ↦ symmUniformRV βOf B (projEmb ιe z) := by
    intro z; ext B
    exact (symmUniformRV_projEmb βOf ιe B
      ⟨B.val.map (φe.toEmbedding.trans (Function.Embedding.subtype _)), by simpa using B.property⟩
      rfl z).symm
  have hedge_pre : projEmb ιe ⁻¹' internalSet (n := n) (FullIdx k) (edgeTuples G) =
      internalSet (n := n) e (edgeSubTuples G e) :=
    projEmb_preimage_edgeTuples G ιe e hmape
  let Φr_sub : LoebSpace n r → (BoundedSubIdx (Fin r) (k - 1) → ℝ) := fun z B ↦
    if B.val ⊂ e then symmUniformRV βOf B z else 0
  have hΦr_sub_meas : Measurable[loebLower n r e] Φr_sub :=
    @Measurable.of_eval _ _ _ (loebLower n r e) _ _ fun B ↦ by
      dsimp only [Φr_sub]; split_ifs with hBe
      · exact ((βOf #B.val B.property.1).measurable_toRV rfl).mono (loebSub_le_loebLower hBe) le_rfl
      · exact measurable_const
  have hrest_sub : ∀ z : LoebSpace n r,
      restrictEdge e φe (fun B : BoundedSubIdx (Fin r) (k - 1) ↦ symmUniformRV βOf B z) =
        restrictEdge e φe (Φr_sub z) := by
    intro z; ext B
    dsimp only [restrictEdge_apply, Φr_sub]
    have hsub_e : B.val.map (φe.toEmbedding.trans (Function.Embedding.subtype _)) ⊂ e := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun v hv ↦ ?_, fun hEq ↦ ?_⟩
      · rcases Finset.mem_map.mp hv with ⟨i, _, rfl⟩
        exact (φe i).property
      · have hcard := congrArg Finset.card hEq
        rw [Finset.card_map, he] at hcard
        have := B.property.2; omega
    split_ifs; rfl
  have hL_meas : Measurable[loebLower n r e]
      (fun z : LoebSpace n r ↦
        Ψ (restrictEdge e φe
          (fun B : BoundedSubIdx (Fin r) (k - 1) ↦ symmUniformRV βOf B z))) := by
    have heq_fn : (fun z : LoebSpace n r ↦
        Ψ (restrictEdge e φe (fun B : BoundedSubIdx (Fin r) (k - 1) ↦ symmUniformRV βOf B z))) =
        (Ψ ∘ restrictEdge e φe) ∘ Φr_sub := funext fun z ↦ by
      simp only [Function.comp_apply, hrest_sub z]
    rw [heq_fn]
    exact (hΨ_meas.comp (measurable_restrictEdge e φe)).comp hΦr_sub_meas
  dsimp only [μr, φe] at *
  refine ae_eq_condExp_of_forall_setIntegral_eq (μ := loebMeasure n hn r)
    (f := (internalSet e (edgeSubTuples G e)).indicator (1 : LoebSpace n r → ℝ))
    (loebLower_le n r e)
    ((integrable_const (1 : ℝ)).indicator
      (loebSub_le n r e _ (measurableSet_loebSub_internalSet _ _)))
    (fun A _ _ ↦ (Integrable.of_bound
      (hL_meas.mono (loebLower_le n r e) le_rfl).aestronglyMeasurable 1
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_le]
        have hmem := hΨ_Icc (restrictEdge e (e.orderIsoOfFin he).toEquiv
          (fun B : BoundedSubIdx (Fin r) (k - 1) ↦ symmUniformRV βOf B z))
        exact ⟨by linarith [hmem.1], hmem.2⟩)).integrableOn)
    (fun A hA_low _ ↦ ?_) hL_meas.aestronglyMeasurable
  have hA_amb : MeasurableSet A := loebLower_le n r e A hA_low
  rw [← hmape, ← loebLower_comap_projEmb ιe (FullIdx k)] at hA_low
  rcases hA_low with ⟨A₀, hA₀_low, rfl⟩
  have hA₀_amb : MeasurableSet A₀ := loebLower_le n k (FullIdx k) A₀ hA₀_low
  have hInt1 :
      ∫ z in projEmb ιe ⁻¹' A₀,
        Ψ (restrictEdge e (e.orderIsoOfFin he).toEquiv
          (fun B : BoundedSubIdx (Fin r) (k - 1) ↦ symmUniformRV βOf B z)) ∂loebMeasure n hn r =
      ∫ x in A₀, Ψ (fun B : ProperSubIdx k ↦ symmUniformRV βOf B x) ∂μk := by
    have hΦk_m : Measurable fun x : LoebSpace n k ↦
        fun B : ProperSubIdx k ↦ symmUniformRV βOf B x :=
      Measurable.of_eval fun B ↦
        ((βOf #B.val B.property.1).measurable_toRV rfl).mono (loebSub_le n k B.val) le_rfl
    rw [← integral_indicator hA_amb, ← integral_indicator hA₀_amb]
    conv_rhs => dsimp only [μk]; rw [← hmpe.map_eq]
    rw [integral_map hmpe.measurable.aemeasurable
      (f := fun x ↦ A₀.indicator
        (fun x' ↦ Ψ (fun B : ProperSubIdx k ↦ symmUniformRV βOf B x')) x)
      ((hΨ_meas.comp hΦk_m).indicator hA₀_amb).aestronglyMeasurable]
    congr 1; funext z
    by_cases hz : projEmb ιe z ∈ A₀
    · have hz' : z ∈ projEmb ιe ⁻¹' A₀ := hz
      simp only [hz, hz', Set.indicator_of_mem, hrest_eq z]
    · have hz' : z ∉ projEmb ιe ⁻¹' A₀ := hz
      simp only [hz, hz', not_false_eq_true, Set.indicator_of_notMem]
  have hInt2 :
      ∫ z in projEmb ιe ⁻¹' A₀,
        (internalSet e (edgeSubTuples G e)).indicator (1 : LoebSpace n r → ℝ) z
          ∂loebMeasure n hn r =
      ∫ x in A₀,
        (internalSet (FullIdx k) (edgeTuples G)).indicator (1 : LoebSpace n k → ℝ) x ∂μk := by
    rw [← integral_indicator hA_amb, ← integral_indicator hA₀_amb]
    conv_rhs => dsimp only [μk]; rw [← hmpe.map_eq]
    rw [integral_map hmpe.measurable.aemeasurable
      (f := fun x ↦ A₀.indicator
        ((internalSet (FullIdx k) (edgeTuples G)).indicator (1 : LoebSpace n k → ℝ)) x)
      ((measurable_const.indicator
        (loebSub_le n k _ _ (measurableSet_loebSub_internalSet _ _))).indicator
        hA₀_amb).aestronglyMeasurable]
    congr 1; funext z
    by_cases hz : projEmb ιe z ∈ A₀
    · by_cases hze : z ∈ internalSet (n := n) e (edgeSubTuples G e)
      · have hxk : projEmb ιe z ∈ internalSet (n := n) (FullIdx k) (edgeTuples G) := by
          rw [← Set.mem_preimage, hedge_pre]; exact hze
        simp [hz, hze, hxk]
      · have hxk : projEmb ιe z ∉ internalSet (n := n) (FullIdx k) (edgeTuples G) := by
          rw [← Set.mem_preimage, hedge_pre]; exact hze
        simp [hz, hze, hxk]
    · simp [hz]
  rw [hInt1, hInt2,
    setIntegral_congr_ae hA₀_amb (hΨ_k_ae.symm.mono fun _ hx _ ↦ hx)]
  dsimp only [μk]
  exact setIntegral_condExp (loebLower_le n k (FullIdx k))
    ((integrable_const (1 : ℝ)).indicator
      (loebSub_le n k _ _ (measurableSet_loebSub_internalSet _ _))) hA₀_low

private lemma raw_hypergraphon_perm_ae {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {k : ℕ} (hk : 2 ≤ k)
    (G : ∀ m, UniformHypergraph k (Fin (n m)))
    (βOf : ∀ s : ℕ, 1 ≤ s → SymmBitFamily n s)
    (hβOf : ∀ {s : ℕ} (hs : 1 ≤ s) {N : ℕ} {B : Finset (Fin N)} (hB : #B = s),
      (loebMeasure n hn N).map ((βOf s hs).toRV hB) = unitIntervalMeasure ∧
      Indep (MeasurableSpace.comap ((βOf s hs).toRV hB) inferInstance)
        (loebLower n N B) (loebMeasure n hn N))
    (Ψ : (ProperSubIdx k → ℝ) → ℝ)
    (hΨ_meas : Measurable Ψ)
    (hΨ_k_ae :
      (loebMeasure n hn k)[(internalSet (FullIdx k) (edgeTuples G)).indicator
          (1 : LoebSpace n k → ℝ) | loebLower n k (FullIdx k)] =ᵐ[loebMeasure n hn k]
        fun x ↦ Ψ (fun B : ProperSubIdx k ↦ symmUniformRV βOf B x))
    (σ : Equiv.Perm (Fin k)) :
    ∀ᵐ ω ∂(Measure.pi fun _ : ProperSubIdx k ↦ unitIntervalMeasure),
      Ψ (permAct σ ω) = Ψ ω := by
  classical
  let μk := loebMeasure n hn k
  let ι_σ : Fin k ↪ Fin k := σ.toEmbedding
  let ι_σinv : Fin k ↪ Fin k := σ⁻¹.toEmbedding
  have hmap_σ : mapEmb ι_σ (FullIdx k) = FullIdx k := by
    ext v; simp only [mapEmb_def, FullIdx_def, Finset.mem_map, Finset.mem_univ, true_and, ι_σ,
      Equiv.coe_toEmbedding]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨σ.symm v, σ.apply_symm_apply v⟩⟩
  have hmap_σinv : mapEmb ι_σinv (FullIdx k) = FullIdx k := by
    ext v; simp only [mapEmb_def, FullIdx_def, Finset.mem_map, Finset.mem_univ, true_and, ι_σinv,
      Equiv.coe_toEmbedding]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨(σ⁻¹).symm v, (σ⁻¹).apply_symm_apply v⟩⟩
  have hmp_σ := measurePreserving_projEmb hn ι_σ
  have hmp_σinv := measurePreserving_projEmb hn ι_σinv
  have hedge_σinv : projEmb ι_σinv ⁻¹' internalSet (n := n) (FullIdx k) (edgeTuples G) =
      internalSet (n := n) (FullIdx k) (edgeTuples G) := by
    rw [projEmb_preimage_edgeTuples G ι_σinv (FullIdx k) hmap_σinv]
    refine internalSet_congr_set rfl _ _ fun m u ↦ ?_
    simp [edgeSubTuples_def, edgeTuples_def]
  let f_e := μk[(internalSet (FullIdx k) (edgeTuples G)).indicator (1 : LoebSpace n k → ℝ) |
    loebLower n k (FullIdx k)]
  have hE_amb : MeasurableSet (internalSet (n := n) (FullIdx k) (edgeTuples G)) :=
    loebSub_le n k _ _ (measurableSet_loebSub_internalSet _ _)
  have hfe_inv : (fun x ↦ f_e (projEmb ι_σ x)) =ᵐ[μk] f_e := by
    have hlow_σ : MeasurableSpace.comap (projEmb ι_σ) (loebLower n k (FullIdx k)) =
        loebLower n k (FullIdx k) := by
      rw [loebLower_comap_projEmb ι_σ (FullIdx k), hmap_σ]
    have hlow_σinv : MeasurableSpace.comap (projEmb ι_σinv) (loebLower n k (FullIdx k)) =
        loebLower n k (FullIdx k) := by
      rw [loebLower_comap_projEmb ι_σinv (FullIdx k), hmap_σinv]
    change (μk[(internalSet (FullIdx k) (edgeTuples G)).indicator (1 : LoebSpace n k → ℝ) |
        loebLower n k (FullIdx k)] ∘ projEmb ι_σ) =ᵐ[μk]
      μk[(internalSet (FullIdx k) (edgeTuples G)).indicator (1 : LoebSpace n k → ℝ) |
        loebLower n k (FullIdx k)]
    refine ae_eq_condExp_of_forall_setIntegral_eq (μ := μk)
      (f := (internalSet (FullIdx k) (edgeTuples G)).indicator (1 : LoebSpace n k → ℝ))
      (g := μk[(internalSet (FullIdx k) (edgeTuples G)).indicator (1 : LoebSpace n k → ℝ) |
        loebLower n k (FullIdx k)] ∘ projEmb ι_σ)
      (loebLower_le n k (FullIdx k))
      ((integrable_const (1 : ℝ)).indicator hE_amb)
      (fun A _ _ ↦ (hmp_σ.integrable_comp_of_integrable
        (integrable_condExp (μ := μk) (m := loebLower n k (FullIdx k)))).integrableOn)
      (fun A hA_low _ ↦ ?_)
      ((stronglyMeasurable_condExp.measurable.comp
        (Measurable.of_comap_le hlow_σ.le)).aestronglyMeasurable)
    have hA_amb : MeasurableSet A := loebLower_le n k (FullIdx k) A hA_low
    let B : Set (LoebSpace n k) := projEmb ι_σinv ⁻¹' A
    have hB_low : MeasurableSet[loebLower n k (FullIdx k)] B := by
      rw [← hlow_σinv]; exact ⟨A, hA_low, rfl⟩
    have hB_amb : MeasurableSet B := loebLower_le n k (FullIdx k) _ hB_low
    have hfe_m : Measurable f_e :=
      (stronglyMeasurable_condExp (μ := μk) (m := loebLower n k (FullIdx k))).measurable.mono
        (loebLower_le n k _) le_rfl
    have h_lhs : ∫ x in A, (f_e ∘ projEmb ι_σ) x ∂μk = ∫ z in B, f_e z ∂μk := by
      rw [← integral_indicator hA_amb, ← integral_indicator hB_amb]
      conv_lhs => dsimp only [μk]; rw [← hmp_σinv.map_eq]
      rw [integral_map hmp_σinv.measurable.aemeasurable
        (f := fun x ↦ A.indicator (f_e ∘ projEmb ι_σ) x)
        (((hfe_m.comp hmp_σ.measurable).indicator hA_amb).aestronglyMeasurable)]
      congr 1; funext z
      have hback : projEmb ι_σ (projEmb ι_σinv z) = z := by
        rw [projEmb_def, projEmb_def, ← reindexLoeb_comp,
          show ι_σinv ∘ ι_σ = id from funext fun i ↦ by simp [ι_σ, ι_σinv], reindexLoeb_refl]
      by_cases hz : projEmb ι_σinv z ∈ A
      · have hzB : z ∈ B := hz
        simp only [hz, hzB, Set.indicator_of_mem, Function.comp_apply, hback]
      · have hzB : z ∉ B := hz
        simp only [hz, hzB, not_false_eq_true, Set.indicator_of_notMem]
    have h_rhs : ∫ x in A, (internalSet (FullIdx k) (edgeTuples G)).indicator
        (1 : LoebSpace n k → ℝ) x ∂μk =
        ∫ z in B, (internalSet (FullIdx k) (edgeTuples G)).indicator
          (1 : LoebSpace n k → ℝ) z ∂μk := by
      rw [← integral_indicator hA_amb, ← integral_indicator hB_amb]
      conv_lhs => dsimp only [μk]; rw [← hmp_σinv.map_eq]
      rw [integral_map hmp_σinv.measurable.aemeasurable
        (f := fun x ↦ A.indicator
          ((internalSet (FullIdx k) (edgeTuples G)).indicator (1 : LoebSpace n k → ℝ)) x)
        ((measurable_const.indicator hE_amb).indicator hA_amb).aestronglyMeasurable]
      congr 1; funext z
      by_cases hz : projEmb ι_σinv z ∈ A
      · have hzB : z ∈ B := hz
        by_cases hze : projEmb ι_σinv z ∈ internalSet (n := n) (FullIdx k) (edgeTuples G)
        · have hze' : z ∈ internalSet (n := n) (FullIdx k) (edgeTuples G) := by
            rw [← Set.mem_preimage, hedge_σinv] at hze; exact hze
          simp [hz, hzB, hze, hze']
        · have hze' : z ∉ internalSet (n := n) (FullIdx k) (edgeTuples G) := by
            rw [← Set.mem_preimage, hedge_σinv] at hze; exact hze
          simp [hz, hzB, hze, hze']
      · have hzB : z ∉ B := hz
        simp [hz, hzB]
    change ∫ x in A, (f_e ∘ projEmb ι_σ) x ∂μk =
      ∫ x in A, (internalSet (FullIdx k) (edgeTuples G)).indicator (1 : LoebSpace n k → ℝ) x ∂μk
    rw [h_lhs, h_rhs]
    exact setIntegral_condExp (loebLower_le n k (FullIdx k))
      ((integrable_const (1 : ℝ)).indicator hE_amb) hB_low
  let Φk : LoebSpace n k → (ProperSubIdx k → ℝ) := fun x B ↦ symmUniformRV βOf B x
  have hΦk_meas : Measurable Φk := Measurable.of_eval fun B ↦
    ((βOf #B.val B.property.1).measurable_toRV rfl).mono (loebSub_le n k B.val) le_rfl
  have hΦk_perm : ∀ x : LoebSpace n k, Φk (projEmb ι_σ x) = permAct σ (Φk x) := by
    intro x; ext B
    dsimp only [Φk, permAct_apply]
    exact symmUniformRV_projEmb βOf ι_σ B ⟨B.val.map σ.toEmbedding, by simpa using B.property⟩ rfl x
  have hΨ_ae_loeb : ∀ᵐ x ∂μk, Ψ (permAct σ (Φk x)) = Ψ (Φk x) := by
    filter_upwards [hmp_σ.quasiMeasurePreserving.ae_eq_comp hΨ_k_ae, hfe_inv, hΨ_k_ae] with
      x h1 h2 h3
    dsimp only [Function.comp_apply, f_e] at h1 h2
    rw [← hΦk_perm x, ← h1, h2, h3]
  have hΦk_map : μk.map Φk = Measure.pi (fun _ : ProperSubIdx k ↦ unitIntervalMeasure) :=
    symmUniformRV_joint_pi hn hk βOf hβOf k
  rw [← hΦk_map]
  exact (ae_map_iff hΦk_meas.aemeasurable
    (measurableSet_eq_fun (hΨ_meas.comp (measurable_permAct σ)) hΨ_meas)).mpr hΨ_ae_loeb

/-- **Raw Hypergraphon Extraction**: for `2 ≤ k`, `0 < n m`, `n m → ∞`, and a sequence
`G m` of `k`-uniform hypergraphs on `Fin (n m)`, constructs a family `βOf` of symmetric
ultraproduct bit families (`1 ≤ s`) and a Borel-measurable `[0, 1]`-valued function
`Ψ : (ProperSubIdx k → ℝ) → ℝ` that is almost surely `Equiv.Perm (Fin k)`-invariant under the
product Lebesgue measure on `ProperSubIdx k → ℝ` and represents the conditional edge expectation
on `LoebSpace n r` along every `k`-subset `e : Finset (Fin r)`. -/
theorem exists_raw_hypergraphon_of_tendsto_homDensity {n : ℕ → ℕ} (hn : ∀ m, 0 < n m)
    (hgrow : Tendsto n atTop atTop) {k : ℕ} (hk : 2 ≤ k)
    (G : ∀ m, UniformHypergraph k (Fin (n m))) :
    ∃ (βOf : ∀ s : ℕ, 1 ≤ s → SymmBitFamily n s) (Ψ : (ProperSubIdx k → ℝ) → ℝ),
      (∀ {s : ℕ} (hs : 1 ≤ s) {N : ℕ} {B : Finset (Fin N)} (hB : #B = s),
        (loebMeasure n hn N).map ((βOf s hs).toRV hB) = unitIntervalMeasure ∧
        Indep (MeasurableSpace.comap ((βOf s hs).toRV hB) inferInstance)
          (loebLower n N B) (loebMeasure n hn N)) ∧
      Measurable Ψ ∧
      (∀ ω : ProperSubIdx k → ℝ, Ψ ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ σ : Equiv.Perm (Fin k),
        ∀ᵐ ω ∂(Measure.pi fun _ : ProperSubIdx k ↦ unitIntervalMeasure),
          Ψ (permAct σ ω) = Ψ ω) ∧
      (∀ (r : ℕ) (e : Finset (Fin r)) (he : #e = k),
        (fun x : LoebSpace n r ↦
            Ψ (restrictEdge e (e.orderIsoOfFin he).toEquiv
              (fun B : BoundedSubIdx (Fin r) (k - 1) ↦ symmUniformRV βOf B x))) =ᵐ[
          loebMeasure n hn r]
          (loebMeasure n hn r)[(internalSet e (edgeSubTuples G e)).indicator
            (1 : LoebSpace n r → ℝ) | loebLower n r e]) := by
  classical
  let μk := loebMeasure n hn k
  obtain ⟨𝒞Of, h𝒞_symm, _, ⟨h_edge, hh_edge_meas, hh_edge_ae⟩, hCDF⟩ :=
    exists_symm_coded_hierarchy hn hgrow hk G
  let Y : LowerIdx k k → LoebSpace n k → ℝ := fun d ↦
    symmCodeRV
      (𝒞Of #d.val (Finset.card_pos.mpr d.property.1) (by have := d.property.2; omega)) d.val rfl
  have hstep_s : ∀ (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ k - 1),
      ∃ (β : SymmBitFamily n s) (q_s : (subIdx (r := s) (FullIdx s) → ℝ) → ℝ → ℝ),
        Measurable (Function.uncurry q_s) ∧
        (∀ {N : ℕ} {B : Finset (Fin N)} (hB : #B = s),
          (loebMeasure n hn N).map (β.toRV hB) = unitIntervalMeasure ∧
          Indep (MeasurableSpace.comap (β.toRV hB) inferInstance)
            (loebLower n N B) (loebMeasure n hn N)) ∧
        ∀ (d : LowerIdx k k) (hd : #d.val = s),
          Y d =ᵐ[μk] fun x ↦
            q_s (fun c : subIdx (r := s) (FullIdx s) ↦
                Y ⟨mapEmb ((d.val.orderIsoOfFin hd).toEmbedding.trans
                      (Function.Embedding.subtype _)) c.val.val,
                  (Finset.map_nonempty).mpr c.val.property.1,
                  by rw [card_mapEmb]; have := c.val.property.2; omega⟩ x)
              (β.toRV hd x) := by
    intro s hs1 hs2
    let ι₀ : Fin s ↪ Fin k := ⟨fun i ↦ ⟨i.val, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
    let S₀ : Finset (Fin k) := mapEmb ι₀ (FullIdx s)
    have hS₀ : #S₀ = s := (card_mapEmb ι₀ (FullIdx s)).trans (card_fullIdx s)
    let d₀ : LowerIdx k k := ⟨S₀, by rw [← Finset.card_pos, hS₀]; omega, by omega⟩
    let μs := loebMeasure n hn s
    have hmp₀ := measurePreserving_projEmb hn ι₀
    have hCDF_s : ∀ q : ℚ, ∃ h_sq : (subIdx (r := s) (FullIdx s) → ℝ) → ℝ,
        Measurable h_sq ∧
        μs[(symmCodeRV (𝒞Of s hs1 hs2) (FullIdx s) (card_fullIdx s) ⁻¹'
          Set.Iic (q : ℝ)).indicator (1 : LoebSpace n s → ℝ) | loebLower n s (FullIdx s)] =ᵐ[μs]
          fun x ↦ h_sq (fun c : subIdx (r := s) (FullIdx s) ↦
            symmCodeRV (𝒞Of #c.val.val (Finset.card_pos.mpr c.val.property.1)
              (by have := c.val.property.2; omega)) c.val.val rfl x) := by
      intro q
      obtain ⟨h_dq, hh_dq_meas, hh_dq_ae⟩ := hCDF d₀ q
      let h_dq' : (subIdx (r := k) S₀ → ℝ) → ℝ := fun w ↦ max 0 (min 1 (h_dq w))
      have hh_dq'_meas : Measurable h_dq' :=
        measurable_const.max (measurable_const.min hh_dq_meas)
      let Ys_top := symmCodeRV (𝒞Of s hs1 hs2) (FullIdx s) (card_fullIdx s)
      have hYs_amb : Measurable Ys_top :=
        (measurable_symmCodeRV _ _ _).mono (loebSub_le n s _) le_rfl
      have hYd0_amb : Measurable (Y d₀) :=
        (measurable_symmCodeRV _ _ _).mono (loebSub_le n k _) le_rfl
      have hYd0_eq : Y d₀ = Ys_top ∘ projEmb ι₀ := by
        funext x; dsimp only [Y, Ys_top, Function.comp_apply]
        rw [symmCodeRV_projEmb (𝒞Of s hs1 hs2) (h𝒞_symm s hs1 hs2) ι₀ (FullIdx s)
          (card_fullIdx s) x]
        have hm1 : 1 ≤ #(mapEmb ι₀ (FullIdx s)) := by
          rw [card_mapEmb, card_fullIdx]; exact hs1
        have hm2 : #(mapEmb ι₀ (FullIdx s)) ≤ k - 1 := by
          rw [card_mapEmb, card_fullIdx]; exact hs2
        have h1 := symmCodeRV_congr_card 𝒞Of hs1 hs2 hm1 hm2 (mapEmb ι₀ (FullIdx s))
          ((card_mapEmb ι₀ (FullIdx s)).trans (card_fullIdx s)) rfl
          ((card_mapEmb ι₀ (FullIdx s)).trans (card_fullIdx s)).symm
        exact (congrFun h1 x).symm
      let f_dq := μk[(Y d₀ ⁻¹' Set.Iic (q : ℝ)).indicator (1 : LoebSpace n k → ℝ) |
        loebLower n k S₀]
      have hf_dq_ae : f_dq =ᵐ[μk] fun z ↦ h_dq' (fun c' : subIdx (r := k) S₀ ↦ Y c'.val z) := by
        have hf0 : 0 ≤ᵐ[μk] f_dq := condExp_nonneg (Eventually.of_forall fun _ ↦
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        have hf1 : f_dq ≤ᵐ[μk] (1 : LoebSpace n k → ℝ) := by
          have hle1 : f_dq ≤ᵐ[μk] μk[fun _ : LoebSpace n k ↦ (1 : ℝ) | loebLower n k S₀] :=
            condExp_mono ((integrable_const (1 : ℝ)).indicator (hYd0_amb measurableSet_Iic))
              (integrable_const (1 : ℝ))
              (Eventually.of_forall fun _ ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _)
          exact hle1.trans (Eventually.of_forall fun z ↦ by
            change μk[fun _ : LoebSpace n k ↦ (1 : ℝ) | loebLower n k S₀] z ≤ 1
            rw [condExp_const (loebLower_le n k S₀) (1 : ℝ)])
        filter_upwards [hh_dq_ae, hf0, hf1] with z hzq hz0 hz1
        have hz_eq : h_dq (fun c ↦ Y c.val z) = f_dq z := hzq.symm
        change f_dq z = max 0 (min 1 (h_dq (fun c ↦ Y c.val z)))
        have hz0' : (0 : ℝ) ≤ f_dq z := hz0
        have hz1' : f_dq z ≤ 1 := hz1
        rw [hz_eq, min_eq_right hz1', max_eq_right hz0']
      let pullC : subIdx (r := k) S₀ → subIdx (r := s) (FullIdx s) := fun c' ↦
        let U : Finset (Fin s) := (FullIdx s).filter fun i ↦ ι₀ i ∈ c'.val.val
        have hU_ne : U.Nonempty := by
          rcases c'.val.property.1 with ⟨w, hw⟩
          rcases Finset.mem_map.mp ((Finset.mem_filter.mp c'.property).2.subset hw) with
            ⟨i, hi, rfl⟩
          exact ⟨i, Finset.mem_filter.mpr ⟨hi, hw⟩⟩
        have hU_ssub : U ⊂ FullIdx s := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.filter_subset _ _, fun hEq ↦ (Finset.mem_filter.mp c'.property).2.ne ?_⟩
          ext w
          refine ⟨fun hw ↦ (Finset.mem_filter.mp c'.property).2.subset hw, fun hwS ↦ ?_⟩
          rcases Finset.mem_map.mp hwS with ⟨i, hi, rfl⟩
          have hiU : i ∈ U := by rw [hEq]; exact hi
          exact (Finset.mem_filter.mp hiU).2
        ⟨⟨U, hU_ne, by have hlt := Finset.card_lt_card hU_ssub; rw [card_fullIdx] at hlt; omega⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU_ssub⟩⟩
      have hmap_pullC : ∀ c' : subIdx (r := k) S₀, mapEmb ι₀ (pullC c').val.val = c'.val.val := by
        intro c'; ext w
        simp only [pullC, mapEmb_def, Finset.mem_map, Finset.mem_filter]
        refine ⟨fun ⟨i, ⟨_, hi⟩, hwi⟩ ↦ hwi ▸ hi, fun hw ↦ ?_⟩
        rcases Finset.mem_map.mp ((Finset.mem_filter.mp c'.property).2.subset hw) with ⟨i, hi, rfl⟩
        exact ⟨i, ⟨hi, hw⟩, rfl⟩
      let h_sq : (subIdx (r := s) (FullIdx s) → ℝ) → ℝ := fun v ↦
        h_dq' (fun c' : subIdx (r := k) S₀ ↦ v (pullC c'))
      have hh_sq_meas : Measurable h_sq :=
        hh_dq'_meas.comp (@Measurable.of_eval _ _ _ _ _ _ fun c' ↦ measurable_pi_apply (pullC c'))
      have hh_sq_bdd : ∀ v, ‖h_sq v‖ ≤ 1 := fun v ↦ by
        dsimp only [h_sq, h_dq']
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [le_max_left (0 : ℝ) (min 1 (h_dq (fun c' ↦ v (pullC c'))))],
          max_le zero_le_one (min_le_left _ _)⟩
      let Xs_sub : LoebSpace n s → (subIdx (r := s) (FullIdx s) → ℝ) := fun x c ↦
        symmCodeRV (𝒞Of #c.val.val (Finset.card_pos.mpr c.val.property.1)
          (by have := c.val.property.2; omega)) c.val.val rfl x
      have hXs_sub_meas : Measurable[loebLower n s (FullIdx s)] Xs_sub :=
        @Measurable.of_eval _ _ _ (loebLower n s (FullIdx s)) _ _ fun c ↦
          (measurable_symmCodeRV _ _ _).mono
            (loebSub_le_loebLower (Finset.mem_filter.mp c.property).2) le_rfl
      have hcomp_Y : ∀ z : LoebSpace n k,
          h_sq (Xs_sub (projEmb ι₀ z)) = h_dq' (fun c' : subIdx (r := k) S₀ ↦ Y c'.val z) := by
        intro z; dsimp only [h_sq]; congr 1; funext c'
        dsimp only [Xs_sub, Y]
        rw [symmCodeRV_projEmb _ (h𝒞_symm _ _ _) ι₀ (pullC c').val.val rfl z]
        have hm1 : 1 ≤ #(mapEmb ι₀ (pullC c').val.val) := by
          rw [card_mapEmb]; exact Finset.card_pos.mpr (pullC c').val.property.1
        have hm2 : #(mapEmb ι₀ (pullC c').val.val) ≤ k - 1 := by
          rw [card_mapEmb]; have := (pullC c').val.property.2; omega
        have h1 := symmCodeRV_congr_card 𝒞Of
          (Finset.card_pos.mpr (pullC c').val.property.1)
          (by have := (pullC c').val.property.2; omega)
          hm1 hm2 (mapEmb ι₀ (pullC c').val.val) (card_mapEmb ι₀ (pullC c').val.val) rfl
          (card_mapEmb ι₀ (pullC c').val.val).symm
        rw [congrFun h1 z]
        exact congrFun (symmCodeRV_congr_set 𝒞Of hm1 hm2
          (Finset.card_pos.mpr c'.val.property.1)
          (by have := c'.val.property.2; omega) (hmap_pullC c')) z
      refine ⟨h_sq, hh_sq_meas, ?_⟩
      refine (ae_eq_condExp_of_forall_setIntegral_eq (loebLower_le n s _)
        ((integrable_const (1 : ℝ)).indicator (hYs_amb measurableSet_Iic))
        (fun A _ _ ↦ (Integrable.of_bound
          (((hh_sq_meas.comp hXs_sub_meas).mono (loebLower_le n s _) le_rfl).aestronglyMeasurable)
          1 (Eventually.of_forall fun x ↦ hh_sq_bdd (Xs_sub x))).integrableOn)
        (fun A hA_low _ ↦ ?_)
        ((hh_sq_meas.comp hXs_sub_meas).aestronglyMeasurable)).symm
      have hA_amb : MeasurableSet A := loebLower_le n s _ A hA_low
      let B : Set (LoebSpace n k) := projEmb ι₀ ⁻¹' A
      have hB_low : MeasurableSet[loebLower n k S₀] B := by
        rw [← loebLower_comap_projEmb ι₀ (FullIdx s)]; exact ⟨A, hA_low, rfl⟩
      have hB_amb : MeasurableSet B := loebLower_le n k S₀ B hB_low
      have hInt_B1 : ∫ x in A, h_sq (Xs_sub x) ∂μs =
          ∫ z in B, h_dq' (fun c' : subIdx (r := k) S₀ ↦ Y c'.val z) ∂μk := by
        have hX_amb : Measurable Xs_sub := hXs_sub_meas.mono (loebLower_le n s _) le_rfl
        rw [← integral_indicator hA_amb, ← integral_indicator hB_amb]
        conv_lhs => dsimp only [μs]; rw [← hmp₀.map_eq]
        rw [integral_map hmp₀.measurable.aemeasurable
          (f := fun x ↦ A.indicator (fun x' ↦ h_sq (Xs_sub x')) x)
          (((hh_sq_meas.comp hX_amb).indicator hA_amb).aestronglyMeasurable)]
        congr 1; funext z
        by_cases hz : z ∈ B
        · have hzA : projEmb ι₀ z ∈ A := hz
          simp only [hz, hzA, Set.indicator_of_mem, hcomp_Y z]
        · have hzA : projEmb ι₀ z ∉ A := hz
          simp only [hz, hzA, not_false_eq_true, Set.indicator_of_notMem]
      have hInt_B2 :
          ∫ x in A, (Ys_top ⁻¹' Set.Iic (q : ℝ)).indicator (1 : LoebSpace n s → ℝ) x ∂μs =
          ∫ z in B, (Y d₀ ⁻¹' Set.Iic (q : ℝ)).indicator (1 : LoebSpace n k → ℝ) z ∂μk := by
        rw [← integral_indicator hA_amb, ← integral_indicator hB_amb]
        conv_lhs => dsimp only [μs]; rw [← hmp₀.map_eq]
        rw [integral_map hmp₀.measurable.aemeasurable
          (f := fun x ↦ A.indicator
            ((Ys_top ⁻¹' Set.Iic (q : ℝ)).indicator (1 : LoebSpace n s → ℝ)) x)
          (((measurable_const.indicator (hYs_amb measurableSet_Iic)).indicator
            hA_amb).aestronglyMeasurable)]
        congr 1; funext z
        have hY_val : Y d₀ z = Ys_top (projEmb ι₀ z) := congrFun hYd0_eq z
        by_cases hz : z ∈ B
        · have hzA : projEmb ι₀ z ∈ A := hz
          rw [Set.indicator_of_mem hzA, Set.indicator_of_mem hz, Set.indicator_apply,
            Set.indicator_apply]
          simp only [Set.mem_preimage, hY_val, Pi.one_apply]
        · have hzA : projEmb ι₀ z ∉ A := hz
          rw [Set.indicator_of_notMem hzA, Set.indicator_of_notMem hz]
      have hInt_B3 : ∫ x in B, f_dq x ∂μk =
          ∫ z in B, (Y d₀ ⁻¹' Set.Iic (q : ℝ)).indicator (1 : LoebSpace n k → ℝ) z ∂μk :=
        setIntegral_condExp (loebLower_le n k S₀)
          ((integrable_const (1 : ℝ)).indicator (hYd0_amb measurableSet_Iic)) hB_low
      change ∫ x in A, h_sq (Xs_sub x) ∂μs =
        ∫ x in A, (Ys_top ⁻¹' Set.Iic (q : ℝ)).indicator (1 : LoebSpace n s → ℝ) x ∂μs
      rw [hInt_B1, hInt_B2,
        setIntegral_congr_ae hB_amb (hf_dq_ae.symm.mono fun _ hx _ ↦ hx), hInt_B3]
    obtain ⟨β, q_s, hq_meas, hβ_dist, hβ_indep, hq_ae_s⟩ :=
      exists_symm_quantile_step hn hgrow hs1 (𝒞Of s hs1 hs2) (h𝒞_symm s hs1 hs2)
        (fun r hr1 hr2 ↦ 𝒞Of r hr1 (by omega)) (fun r hr1 hr2 j ↦ h𝒞_symm r hr1 (by omega) j)
        hCDF_s
    refine ⟨β, q_s, hq_meas, fun hB ↦ symmBitFamily_indep_of_full hn β hβ_dist hβ_indep hB, ?_⟩
    intro d hd
    let ι_d : Fin s ↪ Fin k :=
      (d.val.orderIsoOfFin hd).toEmbedding.trans (Function.Embedding.subtype _)
    have hmap_d : mapEmb ι_d (FullIdx s) = d.val := by
      ext v; simp only [mapEmb_def, FullIdx_def, Finset.mem_map, Finset.mem_univ, true_and, ι_d,
        Function.Embedding.trans_apply, Function.Embedding.coe_subtype]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ ((d.val.orderIsoOfFin hd) i).property,
        fun hv ↦ ⟨(d.val.orderIsoOfFin hd).symm ⟨v, hv⟩,
          congrArg Subtype.val ((d.val.orderIsoOfFin hd).apply_symm_apply ⟨v, hv⟩)⟩⟩
    have hmp_d := measurePreserving_projEmb hn ι_d
    filter_upwards [hmp_d.quasiMeasurePreserving.ae_eq_comp hq_ae_s] with x hx
    have hYd : Y d x = symmCodeRV (𝒞Of s hs1 hs2) (FullIdx s) (card_fullIdx s) (projEmb ι_d x) := by
      dsimp only [Y]
      rw [symmCodeRV_projEmb (𝒞Of s hs1 hs2) (h𝒞_symm s hs1 hs2) ι_d (FullIdx s)
        (card_fullIdx s) x]
      have hm1 : 1 ≤ #(mapEmb ι_d (FullIdx s)) := by
        rw [card_mapEmb, card_fullIdx]; exact hs1
      have hm2 : #(mapEmb ι_d (FullIdx s)) ≤ k - 1 := by
        rw [card_mapEmb, card_fullIdx]; exact hs2
      have h1 := symmCodeRV_congr_card 𝒞Of hs1 hs2 hm1 hm2 (mapEmb ι_d (FullIdx s))
        ((card_mapEmb ι_d (FullIdx s)).trans (card_fullIdx s)) rfl
        ((card_mapEmb ι_d (FullIdx s)).trans (card_fullIdx s)).symm
      rw [congrFun h1 x]
      exact congrFun (symmCodeRV_congr_set 𝒞Of
        (Finset.card_pos.mpr d.property.1) (by have := d.property.2; omega) hm1 hm2 hmap_d.symm) x
    have hβd : β.toRV hd x = β.toRV (card_fullIdx s) (projEmb ι_d x) := by
      rw [symmBitFamily_toRV_projEmb β ι_d (FullIdx s) (card_fullIdx s) x]
      exact congrFun (symmBitFamily_toRV_congr_set β hd _ hmap_d.symm) x
    have hx' : symmCodeRV (𝒞Of s hs1 hs2) (FullIdx s) (card_fullIdx s) (projEmb ι_d x) =
        q_s (fun c : subIdx (r := s) (FullIdx s) ↦
          symmCodeRV
            (𝒞Of #c.val.val (Finset.card_pos.mpr c.val.property.1)
              (by have := c.val.property.2; omega))
            c.val.val rfl (projEmb ι_d x))
          (β.toRV (card_fullIdx s) (projEmb ι_d x)) := hx
    rw [hYd, hx', hβd]
    congr 1; funext c
    change symmCodeRV (𝒞Of #c.val.val _ _) c.val.val rfl (projEmb ι_d x) =
      Y ⟨mapEmb ι_d c.val.val, (Finset.map_nonempty).mpr c.val.property.1,
        by rw [card_mapEmb]; have := c.val.property.2; omega⟩ x
    dsimp only [Y]
    rw [symmCodeRV_projEmb _ (h𝒞_symm _ _ _) ι_d c.val.val rfl x]
    have hm1 : 1 ≤ #(mapEmb ι_d c.val.val) := by
      rw [card_mapEmb]; exact Finset.card_pos.mpr c.val.property.1
    have hm2 : #(mapEmb ι_d c.val.val) ≤ k - 1 := by
      rw [card_mapEmb]; have := c.val.property.2; omega
    exact congrFun (symmCodeRV_congr_card 𝒞Of
      (Finset.card_pos.mpr c.val.property.1) (by have := c.val.property.2; omega)
      hm1 hm2 (mapEmb ι_d c.val.val) (card_mapEmb ι_d c.val.val) rfl
      (card_mapEmb ι_d c.val.val).symm) x
  choose βLow qOf hqOf_meas hβLow_indep hqOf_ae using hstep_s
  let βOf : ∀ s : ℕ, 1 ≤ s → SymmBitFamily n s := fun s hs ↦
    if hs2 : s ≤ k - 1 then βLow s hs hs2 else (exists_symmBitFamily_uniform hn hgrow hs).choose
  have hβOf : ∀ {s : ℕ} (hs : 1 ≤ s) {N : ℕ} {B : Finset (Fin N)} (hB : #B = s),
      (loebMeasure n hn N).map ((βOf s hs).toRV hB) = unitIntervalMeasure ∧
      Indep (MeasurableSpace.comap ((βOf s hs).toRV hB) inferInstance)
        (loebLower n N B) (loebMeasure n hn N) := by
    intro s hs N B hB
    dsimp only [βOf]; split_ifs with hs2
    · exact hβLow_indep s hs hs2 hB
    · exact (exists_symmBitFamily_uniform hn hgrow hs).choose_spec hB
  have hY_rep : ∀ d : LowerIdx k k, ∃ Φ_d : (ProperSubIdx k → ℝ) → ℝ,
      Measurable Φ_d ∧ Y d =ᵐ[μk] fun x ↦ Φ_d (fun B : ProperSubIdx k ↦ symmUniformRV βOf B x) := by
    suffices hstrong : ∀ (t : ℕ) (d : LowerIdx k k), #d.val = t →
        ∃ Φ_d : (ProperSubIdx k → ℝ) → ℝ,
          Measurable Φ_d ∧
          Y d =ᵐ[μk] fun x ↦ Φ_d (fun B : ProperSubIdx k ↦ symmUniformRV βOf B x) from
      fun d ↦ hstrong #d.val d rfl
    intro t; induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro d hd
      have ht1 : 1 ≤ t := hd ▸ Finset.card_pos.mpr d.property.1
      have ht2 : t ≤ k - 1 := by have := d.property.2; omega
      let liftD : subIdx (r := t) (FullIdx t) → LowerIdx k k := fun c ↦
        ⟨mapEmb ((d.val.orderIsoOfFin hd).toEmbedding.trans (Function.Embedding.subtype _))
            c.val.val,
          (Finset.map_nonempty).mpr c.val.property.1,
          by rw [card_mapEmb]; have := c.val.property.2; omega⟩
      have hsub_rep : ∀ c : subIdx (r := t) (FullIdx t),
          ∃ Φ_c : (ProperSubIdx k → ℝ) → ℝ,
            Measurable Φ_c ∧
            Y (liftD c) =ᵐ[μk] fun x ↦ Φ_c (fun B : ProperSubIdx k ↦ symmUniformRV βOf B x) := by
        intro c
        have hlt : #(liftD c).val < t := by
          dsimp only [liftD]; rw [card_mapEmb]
          have := Finset.card_lt_card (Finset.mem_filter.mp c.property).2
          rw [card_fullIdx] at this; exact this
        exact ih #(liftD c).val hlt (liftD c) rfl
      choose Φ_c hΦc_meas hΦc_ae using hsub_rep
      let Bd : ProperSubIdx k := ⟨d.val, by omega, by omega⟩
      let Φ_d : (ProperSubIdx k → ℝ) → ℝ := fun ω ↦
        qOf t ht1 ht2 (fun c : subIdx (r := t) (FullIdx t) ↦ Φ_c c ω) (ω Bd)
      have hΦd_meas : Measurable Φ_d :=
        (hqOf_meas t ht1 ht2).comp (Measurable.prodMk
          (Measurable.of_eval fun c ↦ hΦc_meas c) (measurable_pi_apply Bd))
      refine ⟨Φ_d, hΦd_meas, ?_⟩
      filter_upwards [hqOf_ae t ht1 ht2 d hd, ae_all_iff.mpr hΦc_ae] with x hq_x hall_c
      rw [hq_x]
      dsimp only [Φ_d]
      have hβ_eq : (βLow t ht1 ht2).toRV hd x = symmUniformRV βOf Bd x := by
        rw [symmUniformRV_apply]
        have hcard_eq : t = #Bd.val := hd.symm
        have hpos_bd : 1 ≤ #Bd.val := Bd.property.1
        have hle_bd : #Bd.val ≤ k - 1 := Bd.property.2
        have hβ_eq_raw : βOf #Bd.val hpos_bd = βLow #Bd.val hpos_bd hle_bd := by
          dsimp only [βOf]; split_ifs
          rfl
        rw [hβ_eq_raw]
        exact congrFun (symmBitFamily_toRV_βLow_eq βLow ht1 ht2 hpos_bd hle_bd hcard_eq
          (B₁ := d.val) (B₂ := Bd.val) hd rfl rfl) x
      rw [hβ_eq]
      congr 1; funext c; exact hall_c c
  choose ΦOf hΦ_meas hΦ_ae using hY_rep
  let h_edge' : (subIdx (r := k) (FullIdx k) → ℝ) → ℝ := fun v ↦ max 0 (min 1 (h_edge v))
  have hh_edge'_meas : Measurable h_edge' :=
    measurable_const.max (measurable_const.min hh_edge_meas)
  let Ψ : (ProperSubIdx k → ℝ) → ℝ := fun ω ↦
    h_edge' (fun d : subIdx (r := k) (FullIdx k) ↦ ΦOf d.val ω)
  have hΨ_meas : Measurable Ψ :=
    hh_edge'_meas.comp (Measurable.of_eval fun d ↦ hΦ_meas d.val)
  have hΨ_Icc : ∀ ω : ProperSubIdx k → ℝ, Ψ ω ∈ Set.Icc (0 : ℝ) 1 := fun ω ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hΨ_k_ae :
      μk[(internalSet (FullIdx k) (edgeTuples G)).indicator (1 : LoebSpace n k → ℝ) |
        loebLower n k (FullIdx k)] =ᵐ[μk]
        fun x ↦ Ψ (fun B : ProperSubIdx k ↦ symmUniformRV βOf B x) := by
    let f_e := μk[(internalSet (FullIdx k) (edgeTuples G)).indicator (1 : LoebSpace n k → ℝ) |
      loebLower n k (FullIdx k)]
    have hE_amb : MeasurableSet (internalSet (n := n) (FullIdx k) (edgeTuples G)) :=
      loebSub_le n k _ _ (measurableSet_loebSub_internalSet _ _)
    have hf0 : 0 ≤ᵐ[μk] f_e := condExp_nonneg (Eventually.of_forall fun _ ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    have hf1 : f_e ≤ᵐ[μk] (1 : LoebSpace n k → ℝ) := by
      have hle1 : f_e ≤ᵐ[μk] μk[fun _ : LoebSpace n k ↦ (1 : ℝ) | loebLower n k (FullIdx k)] :=
        condExp_mono ((integrable_const (1 : ℝ)).indicator hE_amb) (integrable_const (1 : ℝ))
          (Eventually.of_forall fun _ ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _)
      exact hle1.trans (Eventually.of_forall fun x ↦ by
        change μk[fun _ : LoebSpace n k ↦ (1 : ℝ) | loebLower n k (FullIdx k)] x ≤ 1
        rw [condExp_const (loebLower_le n k _) (1 : ℝ)])
    filter_upwards [hh_edge_ae, ae_all_iff.mpr fun d : subIdx (r := k) (FullIdx k) ↦ hΦ_ae d.val,
      hf0, hf1] with x hx_e hall_d hx0 hx1
    have hx_e' : f_e x =
        h_edge (fun d : subIdx (r := k) (FullIdx k) ↦ Y d.val x) := hx_e
    have hx0' : (0 : ℝ) ≤ f_e x := hx0
    have hx1' : f_e x ≤ 1 := hx1
    change f_e x = h_edge' (fun d : subIdx (r := k) (FullIdx k) ↦
      ΦOf d.val (fun B : ProperSubIdx k ↦ symmUniformRV βOf B x))
    dsimp only [h_edge']
    have hclamp : f_e x = max 0 (min 1 (f_e x)) := by rw [min_eq_right hx1', max_eq_right hx0']
    rw [hclamp, hx_e']
    exact congrArg (fun v ↦ max 0 (min 1 (h_edge v))) (funext fun d ↦ hall_d d)
  exact ⟨βOf, Ψ, hβOf, hΨ_meas, hΨ_Icc,
    raw_hypergraphon_perm_ae hn hk G βOf hβOf Ψ hΨ_meas hΨ_k_ae,
    raw_hypergraphon_edge_condExp hn hk G βOf Ψ hΨ_meas hΨ_Icc hΨ_k_ae⟩

end RawExtraction

end UniformHypergraphon
