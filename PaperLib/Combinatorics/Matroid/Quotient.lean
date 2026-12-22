module

public import PaperLib.Combinatorics.Matroid.Truncation
public import PaperLib.Combinatorics.Matroid.Intersection

/-!
# Matroid Quotients, Elementary Projections, and Linear Classes

This module develops the theory of matroid quotients, lifts, elementary projections, elementary
lifts, and their characterization via linear classes of circuits (Brylawski) and linear subclasses
of hyperplanes (Crapo) on canonical `Matroid α` carriers:

1. **Matroid Quotients and Lifts (`Matroid.IsQuotient`, `Matroid.IsLift`)**: universe-polymorphic
   flat-inclusion order on matroids sharing a ground set, closure inclusion, circuit-union
   characterization, Whitney duality (`M.IsQuotient K ↔ K✶.IsQuotient M✶`), rank monotonicity and
   rank-difference submodularity, rank-`s` truncation as a quotient, pullback under `Matroid.comap`,
   and the Higgs–Oxley deletion–contraction realization theorem for finite matroids.
2. **Elementary Projections and Lifts (`Matroid.IsElementaryProjection`,
   `Matroid.IsElementaryLift`)**: rank-`1` quotients and lifts with rank bounds and Whitney duality.
3. **Linear Classes and Brylawski's Elementary Lift (`Matroid.IsLinearClass`,
   `Matroid.IsLinearClass.elementaryLift`)**: modular circuit families, Brylawski's submodular-rank
   construction of elementary lifts on finite matroids, circuit preservation characterization, and
   bijective correspondence with elementary lifts.
4. **Linear Subclasses and Crapo's Elementary Projection (`Matroid.IsLinearSubclass`,
   `Matroid.IsLinearSubclass.elementaryProjection`)**: modular hyperplane families, duality with
   linear classes of cocircuits, Crapo's dualized elementary projection with subset-rank formula,
   and bijective correspondence with elementary projections.
5. **Non-Vacuity and Sharpness Witnesses**: concrete nontrivial witnesses on every nontrivial
   ambient type (`Matroid.exists_isQuotient_nontrivial`, `Matroid.exists_not_isQuotient`,
   `Matroid.exists_isLinearClass_nontrivial`).

## Main declarations

- Quotients and lifts: `Matroid.IsQuotient`, `Matroid.isQuotient_def`, `Matroid.IsLift`,
  `Matroid.isLift_def`, `Matroid.IsQuotient.ground_eq`, `Matroid.IsQuotient.refl`,
  `Matroid.IsQuotient.trans`, `Matroid.isQuotient_iff_closure_subset`,
  `Matroid.IsQuotient.closure_subset`, `Matroid.isQuotient_iff_forall_isCircuit_sUnion`,
  `Matroid.isQuotient_dual_iff`, `Matroid.IsQuotient.rankFinite`, `Matroid.IsQuotient.rk_le`,
  `Matroid.isQuotient_iff_rk_sub_le`, `Matroid.truncation_isQuotient`, `Matroid.IsQuotient.comap`,
  `Matroid.isQuotient_of_delete_contract`, `Matroid.isQuotient_iff_exists_delete_contract`.
- Elementary projections and lifts: `Matroid.IsElementaryProjection`,
  `Matroid.isElementaryProjection_def`, `Matroid.IsElementaryLift`, `Matroid.isElementaryLift_def`,
  `Matroid.IsElementaryProjection.rank_le`, `Matroid.isElementaryProjection_dual_iff`.
- Linear classes: `Matroid.IsLinearClass`, `Matroid.isLinearClass_def`,
  `Matroid.isLinearClass_iff_ncard_sub_rk`, `Matroid.IsLinearClass.elementaryLift`,
  `Matroid.elementaryLift_rk_eq`, `Matroid.elementaryLift_isElementaryLift`,
  `Matroid.elementaryLift_isCircuit_iff_of_isCircuit`,
  `Matroid.isElementaryLift_iff_exists_isLinearClass`.
- Linear subclasses: `Matroid.IsLinearSubclass`, `Matroid.isLinearSubclass_def`,
  `Matroid.isLinearSubclass_iff_compl_isLinearClass_dual`,
  `Matroid.IsLinearSubclass.elementaryProjection`, `Matroid.elementaryProjection_rk_eq`,
  `Matroid.elementaryProjection_isElementaryProjection`,
  `Matroid.isElementaryProjection_iff_exists_isLinearSubclass`.
- Non-vacuity and sharpness: `Matroid.exists_isQuotient_nontrivial`,
  `Matroid.exists_not_isQuotient`, `Matroid.exists_isLinearClass_nontrivial`.

## References

* Zach Walsh, *A new matroid lift construction and an application to group-labeled graphs*,
  arXiv:2104.08257 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set

namespace Matroid

/-! ### 1. Matroid Quotients and Lifts -/

section Quotient

variable {α β : Type*} {M K M₁ M₂ M₃ : Matroid α}

/-- A matroid `M` is a *quotient* of a matroid `K` on the same ground set if every flat of `M` is
also a flat of `K`. -/
def IsQuotient (M K : Matroid α) : Prop :=
  M.E = K.E ∧ ∀ F, M.IsFlat F → K.IsFlat F

/-- Unfolded characterization of `Matroid.IsQuotient`. -/
lemma isQuotient_def (M K : Matroid α) :
    M.IsQuotient K ↔ M.E = K.E ∧ ∀ F, M.IsFlat F → K.IsFlat F := Iff.rfl

/-- A matroid `K` is a *lift* of `M` if `M` is a quotient of `K`. -/
def IsLift (K M : Matroid α) : Prop := M.IsQuotient K

/-- Unfolded characterization of `Matroid.IsLift`. -/
lemma isLift_def (K M : Matroid α) : K.IsLift M ↔ M.IsQuotient K := Iff.rfl

/-- Ground-set equality of a quotient pair `M.IsQuotient K`. -/
lemma IsQuotient.ground_eq (h : M.IsQuotient K) : M.E = K.E := h.1

/-- Every flat of `M` is a flat of `K` whenever `M.IsQuotient K`. -/
lemma IsQuotient.isFlat (h : M.IsQuotient K) {F : Set α} (hF : M.IsFlat F) : K.IsFlat F := h.2 F hF

/-- Reflexivity of `Matroid.IsQuotient`. -/
lemma IsQuotient.refl (M : Matroid α) : M.IsQuotient M := ⟨rfl, fun _ hF ↦ hF⟩

/-- Transitivity of `Matroid.IsQuotient`. -/
lemma IsQuotient.trans (h₁ : M₁.IsQuotient M₂) (h₂ : M₂.IsQuotient M₃) : M₁.IsQuotient M₃ :=
  ⟨h₁.1.trans h₂.1, fun F hF ↦ h₂.2 F (h₁.2 F hF)⟩

/-- Closure-inclusion characterization of `Matroid.IsQuotient`: `M.IsQuotient K` if and only if
`M.E = K.E` and `K.closure X ⊆ M.closure X` for all `X : Set α`. -/
theorem isQuotient_iff_closure_subset :
    M.IsQuotient K ↔ M.E = K.E ∧ ∀ X, K.closure X ⊆ M.closure X := by
  refine ⟨fun h ↦ ⟨h.1, fun X ↦ ?_⟩, fun ⟨hE, hcl⟩ ↦ ⟨hE, fun F hF ↦ ?_⟩⟩
  · calc K.closure X = K.closure (X ∩ K.E) := (K.closure_inter_ground X).symm
      _ ⊆ K.closure (M.closure X) :=
        K.closure_subset_closure (h.1 ▸ M.inter_ground_subset_closure X)
      _ = M.closure X := (h.2 _ (M.isFlat_closure X)).closure
  · rw [isFlat_iff_closure_eq]
    exact Subset.antisymm ((hcl F).trans_eq hF.closure)
      (K.subset_closure F (hE ▸ hF.subset_ground))

/-- If `M.IsQuotient K`, then `K.closure X ⊆ M.closure X` for every `X : Set α`. -/
lemma IsQuotient.closure_subset (h : M.IsQuotient K) (X : Set α) : K.closure X ⊆ M.closure X :=
  (isQuotient_iff_closure_subset.mp h).2 X

/-- Circuit-union characterization of `Matroid.IsQuotient`: `M.IsQuotient K` if and only if
`M.E = K.E` and every circuit of `K` is a union of circuits of `M`. -/
theorem isQuotient_iff_forall_isCircuit_sUnion :
    M.IsQuotient K ↔
      M.E = K.E ∧ ∀ C, K.IsCircuit C →
        ∃ 𝒞 : Set (Set α), (∀ C' ∈ 𝒞, M.IsCircuit C') ∧ C = ⋃₀ 𝒞 := by
  refine ⟨fun h ↦ ⟨h.1, fun C hC ↦ ?_⟩, fun ⟨hE, hcirc⟩ ↦ ⟨hE, fun F hF ↦ ?_⟩⟩
  · refine ⟨{C' | M.IsCircuit C' ∧ C' ⊆ C}, fun _ hC' ↦ hC'.1, Subset.antisymm (fun e heC ↦ ?_)
      (sUnion_subset fun _ hC' ↦ hC'.2)⟩
    have hecl : e ∈ M.closure (C \ {e}) :=
      h.closure_subset (C \ {e}) (hC.mem_closure_sdiff_singleton_of_mem heC)
    obtain ⟨C', hC'sub, hC', heC'⟩ := exists_isCircuit_of_mem_closure hecl (fun hmem ↦ hmem.2 rfl)
    rw [insert_sdiff_singleton, insert_eq_of_mem heC] at hC'sub
    exact mem_sUnion.mpr ⟨C', ⟨hC', hC'sub⟩, heC'⟩
  · rw [isFlat_iff_closure_eq]
    refine Subset.antisymm (fun e hecl ↦ by_contra fun heF ↦ ?_)
      (K.subset_closure F (hE ▸ hF.subset_ground))
    obtain ⟨C, hCsub, hC, heC⟩ := exists_isCircuit_of_mem_closure hecl heF
    obtain ⟨𝒞, h𝒞, rfl⟩ := hcirc C hC
    obtain ⟨C', hC'𝒞, heC'⟩ := mem_sUnion.mp heC
    have hC'diff : C' \ {e} ⊆ F := fun x ⟨hxC', hne⟩ ↦
      (hCsub (mem_sUnion.mpr ⟨C', hC'𝒞, hxC'⟩)).elim (fun hxe ↦ (hne hxe).elim) id
    exact heF (hF.closure ▸
      M.closure_subset_closure hC'diff ((h𝒞 C' hC'𝒞).mem_closure_sdiff_singleton_of_mem heC'))

/-- Every `M`-independent set is `K`-independent when `M.IsQuotient K`. -/
lemma IsQuotient.indep (h : M.IsQuotient K) {I : Set α} (hI : M.Indep I) : K.Indep I := by
  by_contra hnot
  obtain ⟨C, hCI, hC⟩ := ((not_indep_iff (h.1 ▸ hI.subset_ground)).mp hnot).exists_isCircuit_subset
  obtain ⟨𝒞, h𝒞, rfl⟩ := (isQuotient_iff_forall_isCircuit_sUnion.mp h).2 C hC
  obtain ⟨_, ⟨C', hC'𝒞, _⟩⟩ := hC.nonempty
  exact (h𝒞 C' hC'𝒞).not_indep (hI.subset ((subset_sUnion_of_mem hC'𝒞).trans hCI))

/-- Whitney duality for quotients: `M` is a quotient of `K` if and only if `K✶` is a quotient
of `M✶`. -/
theorem isQuotient_dual_iff : M.IsQuotient K ↔ K✶.IsQuotient M✶ := by
  suffices aux : ∀ {N L : Matroid α}, N.IsQuotient L → L✶.IsQuotient N✶ from
    ⟨aux, fun h ↦ by simpa only [dual_dual] using aux h⟩
  intro N L h
  refine ⟨h.1.symm, fun F hF ↦ ?_⟩
  obtain ⟨hFE, hCyc⟩ := isFlat_iff_compl_isCyclic_dual.mp hF
  rw [dual_ground, ← h.1] at hFE
  rw [dual_dual] at hCyc
  have hLE : L✶.E \ F = N.E \ F := by rw [dual_ground, ← h.1]
  rw [hLE] at hCyc
  rw [isFlat_iff_compl_isCyclic_dual, dual_dual, dual_ground]
  refine ⟨hFE, sdiff_subset, Subset.antisymm (N.cyclicCore_subset _) fun e he ↦ ?_⟩
  rw [← hCyc.cyclicCore_eq, mem_cyclicCore_iff] at he
  obtain ⟨C, hC, hCsub, heC⟩ := he
  obtain ⟨𝒞, h𝒞, rfl⟩ := (isQuotient_iff_forall_isCircuit_sUnion.mp h).2 C hC
  obtain ⟨C', hC'𝒞, heC'⟩ := mem_sUnion.mp heC
  exact mem_cyclicCore_iff.mpr
    ⟨C', h𝒞 C' hC'𝒞, (subset_sUnion_of_mem hC'𝒞).trans hCsub, heC'⟩

/-- Extended subset rank monotonicity `M.eRk X ≤ K.eRk X` for `M.IsQuotient K`. -/
lemma IsQuotient.eRk_le (h : M.IsQuotient K) (X : Set α) : M.eRk X ≤ K.eRk X := by
  obtain ⟨I, hI⟩ := M.exists_isBasis' X
  rw [← hI.encard_eq_eRk]
  exact (h.indep hI.indep).encard_le_eRk_of_subset hI.subset

/-- Extended ambient rank monotonicity `M.eRank ≤ K.eRank` for `M.IsQuotient K`. -/
lemma IsQuotient.eRank_le (h : M.IsQuotient K) : M.eRank ≤ K.eRank := by
  rw [eRank_def, eRank_def, ← h.1]; exact h.eRk_le M.E

/-- Every quotient of a finite-rank matroid has finite rank. -/
lemma IsQuotient.rankFinite (h : M.IsQuotient K) [K.RankFinite] : M.RankFinite := by
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hlt : B.encard < ⊤ := by
    rw [hB.encard_eq_eRank]
    exact lt_of_le_of_lt (h.eRank_le.trans_eq (eRank_def K)) K.isRkFinite_ground.eRk_lt_top
  exact ⟨⟨B, hB, encard_lt_top_iff.mp hlt⟩⟩

/-- Natural-number subset rank monotonicity `M.rk X ≤ K.rk X` when `[K.RankFinite]`. -/
lemma IsQuotient.rk_le (h : M.IsQuotient K) [K.RankFinite] (X : Set α) : M.rk X ≤ K.rk X := by
  have _ := h.rankFinite
  rw [← Nat.cast_le (α := ℕ∞), cast_rk_eq (M.isRkFinite_set X), cast_rk_eq (K.isRkFinite_set X)]
  exact h.eRk_le X

/-- Natural-number ambient rank monotonicity `M.rank ≤ K.rank` when `[K.RankFinite]`. -/
lemma IsQuotient.rank_le (h : M.IsQuotient K) [K.RankFinite] : M.rank ≤ K.rank := by
  rw [← rk_ground, ← rk_ground, ← h.1]; exact h.rk_le M.E

/-- Contracting the same set `X` preserves `Matroid.IsQuotient`. -/
lemma IsQuotient.contract (h : M.IsQuotient K) (X : Set α) : (M ／ X).IsQuotient (K ／ X) := by
  rw [isQuotient_iff_closure_subset] at h ⊢
  refine ⟨by simp [contract_ground, h.1], fun S ↦ ?_⟩
  rw [contract_closure_eq, contract_closure_eq]
  exact sdiff_subset_sdiff_left (h.2 (S ∪ X))

/-- Rank-difference inequality `M.rk Y - M.rk X ≤ K.rk Y - K.rk X` for `X ⊆ Y` when
`M.IsQuotient K` and `[K.RankFinite]`. -/
lemma IsQuotient.rk_sub_le (h : M.IsQuotient K) [K.RankFinite] {X Y : Set α} (hXY : X ⊆ Y) :
    M.rk Y - M.rk X ≤ K.rk Y - K.rk X := by
  have _ := h.rankFinite
  have hM : (M ／ X).rk Y + M.rk X = M.rk Y := by
    simpa [union_eq_self_of_subset_right hXY] using M.contract_rk_add_rk_eq X Y
  have hK : (K ／ X).rk Y + K.rk X = K.rk Y := by
    simpa [union_eq_self_of_subset_right hXY] using K.contract_rk_add_rk_eq X Y
  have hcon := (h.contract X).rk_le Y
  omega

/-- Rank-difference characterization of `Matroid.IsQuotient` for finite-rank matroids. -/
theorem isQuotient_iff_rk_sub_le [M.RankFinite] [K.RankFinite] :
    M.IsQuotient K ↔
      M.E = K.E ∧ ∀ ⦃X Y : Set α⦄, X ⊆ Y → Y ⊆ K.E →
        M.rk Y - M.rk X ≤ K.rk Y - K.rk X := by
  refine ⟨fun h ↦ ⟨h.1, fun _ _ hXY _ ↦ h.rk_sub_le hXY⟩, fun ⟨hE, hsub⟩ ↦ ⟨hE, fun F hF ↦ ?_⟩⟩
  rw [isFlat_iff_closure_eq]
  refine Subset.antisymm (fun e hecl ↦ by_contra fun heF ↦ ?_)
    (K.subset_closure F (hE ▸ hF.subset_ground))
  have heK : e ∈ K.E := K.closure_subset_ground F hecl
  have hKeq : K.rk (insert e F) = K.rk F :=
    (K.mem_closure_iff_rk_insert_eq (K.isRkFinite_set F) heK).mp hecl
  have hdiff := hsub (subset_insert e F) (insert_subset heK (hE ▸ hF.subset_ground))
  have hMmono : M.rk F ≤ M.rk (insert e F) := M.rk_mono (subset_insert e F)
  have hMeq : M.rk (insert e F) = M.rk F := by omega
  exact heF (hF.closure ▸ (M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set F) (hE ▸ heK)).mpr hMeq)

/-- Every rank-`s` truncation `M.truncation s` is a quotient of `M`. -/
theorem truncation_isQuotient (M : Matroid α) (s : ℕ) : (M.truncation s).IsQuotient M := by
  refine ⟨truncation_ground M s, fun F hF ↦ ?_⟩
  rw [isFlat_iff_closure_eq]
  refine Subset.antisymm (fun e hecl ↦ by_contra fun heF ↦ ?_)
    (M.subset_closure F hF.subset_ground)
  have heE : e ∈ M.E := M.closure_subset_ground F hecl
  obtain ⟨I, hI⟩ := M.exists_isBasis F hF.subset_ground
  by_cases hsI : (s : ℕ∞) ≤ I.encard
  · obtain ⟨J, hJI, hJcard⟩ := exists_subset_encard_eq hsI
    have hJtr : (M.truncation s).Indep J := ⟨hI.indep.subset hJI, hJcard.le⟩
    have heJ : e ∉ J := fun he ↦ heF (hI.subset (hJI he))
    have hsp : e ∈ (M.truncation s).closure J := by
      rw [hJtr.mem_closure_iff, dep_iff, insert_subset_iff, truncation_ground]
      refine Or.inl ⟨fun hins ↦ ?_, ⟨heE, hJtr.subset_ground⟩⟩
      have hcard := (truncation_indep_iff.mp hins).2
      rw [encard_insert_of_notMem heJ, hJcard] at hcard
      exact not_le.mpr (by exact_mod_cast Nat.lt_succ_self s) hcard
    exact heF (hF.closure ▸
      ((M.truncation s).closure_subset_closure (hJI.trans hI.subset) hsp))
  · have hItr : (M.truncation s).Indep I := ⟨hI.indep, le_of_not_ge hsI⟩
    have heI : e ∉ I := fun he ↦ heF (hI.subset he)
    have hnot : ¬ M.Indep (insert e I) :=
      (hI.indep.insert_dep_iff.mpr ⟨hI.closure_eq_closure ▸ hecl, heI⟩).not_indep
    have hsp : e ∈ (M.truncation s).closure I := by
      rw [hItr.mem_closure_iff, dep_iff, insert_subset_iff, truncation_ground]
      exact Or.inl ⟨fun hins ↦ hnot (truncation_indep_iff.mp hins).1, ⟨heE, hItr.subset_ground⟩⟩
    exact heF (hF.closure ▸ ((M.truncation s).closure_subset_closure hI.subset hsp))

/-- Pullback along any function `f : α → β` preserves `Matroid.IsQuotient`. -/
theorem IsQuotient.comap {M K : Matroid β} (h : M.IsQuotient K) (f : α → β) :
    (M.comap f).IsQuotient (K.comap f) := by
  rw [isQuotient_iff_closure_subset]
  refine ⟨by simp [comap_ground_eq, h.1], fun X e hecl ↦ ?_⟩
  have heM : e ∈ (M.comap f).E := by
    rw [comap_ground_eq, h.1]; exact (K.comap f).closure_subset_ground X hecl
  by_cases heX : e ∈ X
  · exact (M.comap f).inter_ground_subset_closure X ⟨heX, heM⟩
  obtain ⟨C, hCsub, hC, heC⟩ := exists_isCircuit_of_mem_closure hecl heX
  have hCdiff : C \ {e} ⊆ X := fun x ⟨hxC, hne⟩ ↦
    (hCsub hxC).elim (fun hxe ↦ (hne hxe).elim) id
  have hCdepK : ¬ (K.Indep (f '' C) ∧ InjOn f C) := comap_indep_iff.not.mp hC.not_indep
  have hCdiffK : K.Indep (f '' (C \ {e})) ∧ InjOn f (C \ {e}) :=
    comap_indep_iff.mp (hC.sdiff_singleton_indep heC)
  have hfe_clM : f e ∈ M.closure (f '' (C \ {e})) := by
    by_cases hinj : InjOn f C
    · have hfe_clK : f e ∈ K.closure (f '' (C \ {e})) := by
        rw [hCdiffK.1.mem_closure_iff]
        refine Or.inl ⟨fun hins ↦ hCdepK ⟨?_, hinj⟩,
          insert_subset (hC.subset_ground heC) hCdiffK.1.subset_ground⟩
        rwa [← image_insert_eq, insert_sdiff_singleton, insert_eq_of_mem heC] at hins
      exact h.closure_subset _ hfe_clK
    · have hfe_mem : f e ∈ f '' (C \ {e}) := by
        by_contra hnot
        apply hinj
        intro x hxC y hyC hfxy
        by_cases hxe : x = e
        · subst hxe
          by_cases hye : y = x
          · exact hye.symm
          · exact (hnot ⟨y, ⟨hyC, hye⟩, hfxy.symm⟩).elim
        · by_cases hye : y = e
          · subst hye
            exact (hnot ⟨x, ⟨hxC, hxe⟩, hfxy⟩).elim
          · exact hCdiffK.2 ⟨hxC, hxe⟩ ⟨hyC, hye⟩ hfxy
      exact M.mem_closure_of_mem' hfe_mem (by rwa [comap_ground_eq] at heM)
  have he_clC : e ∈ (M.comap f).closure (C \ {e}) := by
    rw [comap_closure_eq]
    exact hfe_clM
  exact (M.comap f).closure_subset_closure hCdiff he_clC

/-- For any matroid `P` and subset `X`, the contraction `P ／ X` is a quotient of the deletion
`P ＼ X`. -/
theorem isQuotient_of_delete_contract (P : Matroid β) (X : Set β) :
    (P ／ X).IsQuotient (P ＼ X) := by
  rw [isQuotient_iff_forall_isCircuit_sUnion]
  refine ⟨by simp [contract_ground, delete_ground], fun C hC ↦ ?_⟩
  obtain ⟨hCP, hdisj⟩ := delete_isCircuit_iff.mp hC
  refine ⟨{C' | (P ／ X).IsCircuit C' ∧ C' ⊆ C}, fun _ hC' ↦ hC'.1,
    Subset.antisymm (fun e heC ↦ ?_) (sUnion_subset fun _ hC' ↦ hC'.2)⟩
  have he_cl : e ∈ (P ／ X).closure (C \ {e}) := by
    rw [contract_closure_eq]
    exact ⟨P.closure_subset_closure subset_union_left (hCP.mem_closure_sdiff_singleton_of_mem heC),
      fun heX ↦ hdisj.ne_of_mem heC heX rfl⟩
  obtain ⟨C', hC'sub, hC', heC'⟩ := exists_isCircuit_of_mem_closure he_cl (fun h ↦ h.2 rfl)
  rw [insert_sdiff_singleton, insert_eq_of_mem heC] at hC'sub
  exact mem_sUnion.mpr ⟨C', ⟨hC', hC'sub⟩, heC'⟩

private noncomputable def quotientLiftRank (M K : Matroid α) (k : ℕ) (S : Set (α ⊕ Fin k)) : ℕ :=
  min (K.rk (Sum.inl ⁻¹' S) + (Sum.inr ⁻¹' S).ncard) (M.rk (Sum.inl ⁻¹' S) + k)

private lemma isMatroidRankOn_quotientLiftRank (h : M.IsQuotient K) [M.Finite] [K.Finite] :
    IsMatroidRankOn ((Sum.inl '' K.E) ∪ range (Sum.inr : Fin (K.rank - M.rank) → α ⊕ Fin _))
      (quotientLiftRank M K (K.rank - M.rank)) := by
  set k := K.rank - M.rank
  refine ⟨by simp [quotientLiftRank], ?_, ?_⟩
  · intro S _ e _
    cases e with
    | inl a =>
      have hinl : Sum.inl ⁻¹' (insert (Sum.inl a) S) = insert a (Sum.inl ⁻¹' S) := by ext; simp
      have hinr : Sum.inr ⁻¹' (insert (Sum.inl a) S) = Sum.inr ⁻¹' S := by ext; simp
      dsimp only [quotientLiftRank]; rw [hinl, hinr]
      have hK₁ := K.rk_mono (subset_insert a (Sum.inl ⁻¹' S))
      have hK₂ := rk_insert_le (K.isRkFinite_set (Sum.inl ⁻¹' S)) a
      have hM₁ := M.rk_mono (subset_insert a (Sum.inl ⁻¹' S))
      have hM₂ := rk_insert_le (M.isRkFinite_set (Sum.inl ⁻¹' S)) a
      omega
    | inr i =>
      have hinl : Sum.inl ⁻¹' (insert (Sum.inr i) S) = Sum.inl ⁻¹' S := by ext; simp
      have hinr : Sum.inr ⁻¹' (insert (Sum.inr i) S) = insert i (Sum.inr ⁻¹' S) := by ext; simp
      dsimp only [quotientLiftRank]; rw [hinl, hinr]
      have hB₁ : (Sum.inr ⁻¹' S).ncard ≤ (insert i (Sum.inr ⁻¹' S)).ncard :=
        ncard_le_ncard (subset_insert i _) (toFinite _)
      have hB₂ : (insert i (Sum.inr ⁻¹' S)).ncard ≤ (Sum.inr ⁻¹' S).ncard + 1 :=
        ncard_insert_le i _
      omega
  · intro S₁ _ S₂ _
    set A₁ := Sum.inl ⁻¹' S₁; set A₂ := Sum.inl ⁻¹' S₂
    set B₁ := Sum.inr ⁻¹' S₁; set B₂ := Sum.inr ⁻¹' S₂
    have hsubK := K.rk_submod A₁ A₂
    have hsubM := M.rk_submod A₁ A₂
    have hK_mono₁ := K.rk_mono (subset_union_left : A₁ ⊆ A₁ ∪ A₂)
    have hK_mono₂ := K.rk_mono (subset_union_right : A₂ ⊆ A₁ ∪ A₂)
    have hM_mono₁ := M.rk_mono (subset_union_left : A₁ ⊆ A₁ ∪ A₂)
    have hM_mono₂ := M.rk_mono (subset_union_right : A₂ ⊆ A₁ ∪ A₂)
    have hcardB : (B₁ ∩ B₂).ncard + (B₁ ∪ B₂).ncard = B₁.ncard + B₂.ncard :=
      ncard_inter_add_ncard_union B₁ B₂ (toFinite _) (toFinite _)
    have hB_le₁ : (B₁ ∩ B₂).ncard ≤ B₁.ncard := ncard_le_ncard inter_subset_left (toFinite _)
    have hB_le₂ : (B₁ ∩ B₂).ncard ≤ B₂.ncard := ncard_le_ncard inter_subset_right (toFinite _)
    have hq₁ := h.rk_sub_le (subset_union_right : A₂ ⊆ A₁ ∪ A₂)
    have hq₂ := h.rk_sub_le (subset_union_left : A₁ ⊆ A₁ ∪ A₂)
    dsimp only [quotientLiftRank]; simp only [preimage_inter, preimage_union]
    change min (K.rk (A₁ ∩ A₂) + (B₁ ∩ B₂).ncard) (M.rk (A₁ ∩ A₂) + k) +
      min (K.rk (A₁ ∪ A₂) + (B₁ ∪ B₂).ncard) (M.rk (A₁ ∪ A₂) + k) ≤
      min (K.rk A₁ + B₁.ncard) (M.rk A₁ + k) + min (K.rk A₂ + B₂.ncard) (M.rk A₂ + k)
    omega

private lemma eq_map_inl_of_rk_eq {k : ℕ} {P : Matroid (α ⊕ Fin k)} {N : Matroid α}
    [P.Finite] [N.Finite]
    (hE : P.E = Sum.inl '' N.E) (hrk : ∀ A ⊆ N.E, P.rk (Sum.inl '' A) = N.rk A) :
    P = N.map (Sum.inl : α → α ⊕ Fin k) Sum.inl_injective.injOn := by
  let Mmap : Matroid (α ⊕ Fin k) := N.map (Sum.inl : α → α ⊕ Fin k) Sum.inl_injective.injOn
  have _ : Mmap.Finite := ⟨by rw [map_ground]; exact N.ground_finite.image _⟩
  have hE' : P.E = Mmap.E := hE
  refine ext_indep hE' fun I _ ↦ ?_
  change P.Indep I ↔ Mmap.Indep I
  conv_lhs => rw [eq_ofSubmodularRank P, ofSubmodularRank_indep_iff]
  conv_rhs => rw [eq_ofSubmodularRank Mmap, ofSubmodularRank_indep_iff]
  rw [hE']
  refine and_congr_right fun hIE ↦ ?_
  rw [map_ground] at hIE
  obtain ⟨A, hAN, rfl⟩ : ∃ A ⊆ N.E, I = (Sum.inl : α → α ⊕ Fin k) '' A :=
    ⟨(Sum.inl : α → α ⊕ Fin k) ⁻¹' I,
      fun a ha ↦ by obtain ⟨b, hbN, hba⟩ := hIE ha; exact Sum.inl.inj hba ▸ hbN,
      Subset.antisymm (fun x hx ↦ by rcases hIE hx with ⟨b, _, rfl⟩; exact ⟨b, hx, rfl⟩)
        (by rintro _ ⟨a, ha, rfl⟩; exact ha)⟩
  obtain ⟨J, hJ⟩ := N.exists_isBasis A hAN
  have hJmap : Mmap.IsBasis ((Sum.inl : α → α ⊕ Fin k) '' J) ((Sum.inl : α → α ⊕ Fin k) '' A) :=
    hJ.map Sum.inl_injective.injOn
  rw [hrk A hAN, hJmap.rk_eq_ncard, hJ.rk_eq_ncard, ncard_image_of_injective _ Sum.inl_injective]
  rw [ncard_image_of_injective _ Sum.inl_injective]

/-- **Higgs–Oxley Deletion–Contraction Realization**: for finite matroids `M, K : Matroid α`, `M`
is a quotient of `K` if and only if there exist `k : ℕ` and a finite matroid `P` on `α ⊕ Fin k`
such that contracting `range Sum.inr` yields `M.map Sum.inl` and deleting `range Sum.inr` yields
`K.map Sum.inl`. -/
theorem isQuotient_iff_exists_delete_contract (M K : Matroid α) [M.Finite] [K.Finite] :
    M.IsQuotient K ↔
      ∃ (k : ℕ) (P : Matroid (α ⊕ Fin k)),
        P.Finite ∧
        (P ／ range Sum.inr) = M.map Sum.inl Sum.inl_injective.injOn ∧
        (P ＼ range Sum.inr) = K.map Sum.inl Sum.inl_injective.injOn := by
  constructor
  · intro h
    set k := K.rank - M.rank
    let E₀ : Set (α ⊕ Fin k) := (Sum.inl '' K.E) ∪ range Sum.inr
    have hE₀ : E₀.Finite := (K.ground_finite.image Sum.inl).union (finite_range _)
    let P := ofSubmodularRank hE₀ (quotientLiftRank M K k) (isMatroidRankOn_quotientLiftRank h)
    have _ : P.Finite := ⟨hE₀⟩
    have _ : (P ／ range (Sum.inr : Fin k → α ⊕ Fin k)).Finite := ⟨P.ground_finite.sdiff⟩
    have _ : (P ＼ range (Sum.inr : Fin k → α ⊕ Fin k)).Finite := ⟨P.ground_finite.sdiff⟩
    have hPX : P.rk (range (Sum.inr : Fin k → α ⊕ Fin k)) = k := by
      rw [ofSubmodularRank_rk_eq subset_union_right]
      simp [quotientLiftRank, preimage_range, ncard_univ, Nat.card_eq_fintype_card]
    refine ⟨k, P, inferInstance, eq_map_inl_of_rk_eq ?_ ?_, eq_map_inl_of_rk_eq ?_ ?_⟩
    · ext x; cases x <;> simp [P, E₀, contract_ground, h.1]
    · intro A hAM
      have hP_union : P.rk ((Sum.inl '' A) ∪ range (Sum.inr : Fin k → α ⊕ Fin k)) = M.rk A + k := by
        rw [ofSubmodularRank_rk_eq
          (union_subset ((image_mono (h.1 ▸ hAM)).trans subset_union_left) subset_union_right)]
        dsimp only [quotientLiftRank]
        have hinl : (Sum.inl : α → α ⊕ Fin k) ⁻¹'
            ((Sum.inl '' A) ∪ range (Sum.inr : Fin k → α ⊕ Fin k)) = A := by
          ext; simp
        have hinr : (Sum.inr : Fin k → α ⊕ Fin k) ⁻¹'
            ((Sum.inl '' A) ∪ range (Sum.inr : Fin k → α ⊕ Fin k)) = univ := by
          ext; simp
        rw [hinl, hinr, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
        have hMA_le := h.rk_le A
        omega
      have hadd := P.contract_rk_add_rk_eq (range (Sum.inr : Fin k → α ⊕ Fin k)) (Sum.inl '' A)
      omega
    · ext x; cases x <;> simp [P, E₀, delete_ground]
    · intro A hAK
      have hsdiff : (Sum.inl '' A) \ range (Sum.inr : Fin k → α ⊕ Fin k) = Sum.inl '' A := by
        ext x; cases x <;> simp
      rw [delete_rk_eq, hsdiff, ofSubmodularRank_rk_eq ((image_mono hAK).trans subset_union_left)]
      dsimp only [quotientLiftRank]
      have hinr : (Sum.inr : Fin k → α ⊕ Fin k) ⁻¹'
          ((Sum.inl : α → α ⊕ Fin k) '' A) = ∅ := by ext; simp
      rw [preimage_image_eq A Sum.inl_injective, hinr, ncard_empty, add_zero]
      have hq := h.rk_sub_le hAK
      rw [rk_ground, ← h.1, rk_ground] at hq
      have hK_le := K.rk_le_rank A
      have hM_le := M.rk_le_rank A
      exact min_eq_left (by omega)
  · rintro ⟨k, P, _, hcon, hdel⟩
    have hq := (isQuotient_of_delete_contract P (range (Sum.inr : Fin k → α ⊕ Fin k))).comap Sum.inl
    rw [hcon, hdel] at hq
    have hcomap_map : ∀ N : Matroid α,
        (N.map (Sum.inl : α → α ⊕ Fin k) Sum.inl_injective.injOn).comap Sum.inl = N := fun N ↦ by
      refine ext_indep (by ext; simp [comap_ground_eq, map_ground]) fun I _ ↦ ?_
      rw [comap_indep_iff, map_indep_iff]
      exact ⟨by rintro ⟨⟨I₀, hI₀, hEq⟩, -⟩; exact (image_eq_image Sum.inl_injective).mp hEq ▸ hI₀,
        fun hI ↦ ⟨⟨I, hI, rfl⟩, Sum.inl_injective.injOn⟩⟩
    rwa [hcomap_map M, hcomap_map K] at hq

end Quotient

/-! ### 2. Elementary Projections and Elementary Lifts -/

section Elementary

variable {α : Type*} {M K : Matroid α}

/-- `M` is an *elementary projection* of `K` if `M` is a quotient of `K` with
`K.eRank ≤ M.eRank + 1`. -/
def IsElementaryProjection (M K : Matroid α) : Prop :=
  M.IsQuotient K ∧ K.eRank ≤ M.eRank + 1

/-- Unfolded characterization of `Matroid.IsElementaryProjection`. -/
lemma isElementaryProjection_def (M K : Matroid α) :
    M.IsElementaryProjection K ↔ M.IsQuotient K ∧ K.eRank ≤ M.eRank + 1 := Iff.rfl

/-- `K` is an *elementary lift* of `M` if `M` is an elementary projection of `K`. -/
def IsElementaryLift (K M : Matroid α) : Prop := M.IsElementaryProjection K

/-- Unfolded characterization of `Matroid.IsElementaryLift`. -/
lemma isElementaryLift_def (K M : Matroid α) :
    K.IsElementaryLift M ↔ M.IsElementaryProjection K := Iff.rfl

/-- Underlying quotient relation of `Matroid.IsElementaryProjection`. -/
lemma IsElementaryProjection.isQuotient (h : M.IsElementaryProjection K) : M.IsQuotient K := h.1

/-- Extended rank bound `K.eRank ≤ M.eRank + 1` of `Matroid.IsElementaryProjection`. -/
lemma IsElementaryProjection.eRank_le (h : M.IsElementaryProjection K) :
    K.eRank ≤ M.eRank + 1 := h.2

/-- Every elementary projection of a finite-rank matroid has finite rank. -/
lemma IsElementaryProjection.rankFinite (h : M.IsElementaryProjection K) [K.RankFinite] :
    M.RankFinite := h.1.rankFinite

/-- Natural-number rank bound `K.rank ≤ M.rank + 1` when `[K.RankFinite]`. -/
lemma IsElementaryProjection.rank_le (h : M.IsElementaryProjection K) [K.RankFinite] :
    K.rank ≤ M.rank + 1 := by
  have _ := h.rankFinite
  have h2 := h.2
  rw [← K.cast_rank_eq, ← M.cast_rank_eq, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_le] at h2
  exact h2

/-- Whitney duality for elementary projections on finite matroids. -/
theorem isElementaryProjection_dual_iff [M.Finite] [K.Finite] :
    M.IsElementaryProjection K ↔ K✶.IsElementaryProjection M✶ := by
  rw [isElementaryProjection_def, isElementaryProjection_def, isQuotient_dual_iff]
  refine and_congr_right fun hq ↦ ?_
  have hE : M.E.ncard = K.E.ncard := congrArg Set.ncard hq.1.symm
  have hM := M.rank_add_dual_rank
  have hK := K.rank_add_dual_rank
  rw [← K.cast_rank_eq, ← M.cast_rank_eq, ← K✶.cast_rank_eq, ← M✶.cast_rank_eq]
  norm_cast
  omega

end Elementary

/-! ### 3. Linear Classes and Brylawski's Elementary Lift -/

section LinearClass

variable {α : Type*} {M : Matroid α} {𝒞 : Set (Set α)}

/-- A collection `𝒞` of circuits of `M` is a *linear class* of `M` if whenever `C₁, C₂ ∈ 𝒞` satisfy
`(C₁ ∪ C₂).encard = M.eRk (C₁ ∪ C₂) + 2`, every circuit `C` of `M` contained in `C₁ ∪ C₂` also
belongs to `𝒞`. -/
def IsLinearClass (M : Matroid α) (𝒞 : Set (Set α)) : Prop :=
  (∀ C ∈ 𝒞, M.IsCircuit C) ∧
    ∀ ⦃C₁ C₂ : Set α⦄, C₁ ∈ 𝒞 → C₂ ∈ 𝒞 →
      (C₁ ∪ C₂).encard = M.eRk (C₁ ∪ C₂) + 2 →
      ∀ ⦃C : Set α⦄, M.IsCircuit C → C ⊆ C₁ ∪ C₂ → C ∈ 𝒞

/-- Unfolded characterization of `Matroid.IsLinearClass`. -/
lemma isLinearClass_def (M : Matroid α) (𝒞 : Set (Set α)) :
    M.IsLinearClass 𝒞 ↔
      (∀ C ∈ 𝒞, M.IsCircuit C) ∧
        ∀ ⦃C₁ C₂ : Set α⦄, C₁ ∈ 𝒞 → C₂ ∈ 𝒞 →
          (C₁ ∪ C₂).encard = M.eRk (C₁ ∪ C₂) + 2 →
          ∀ ⦃C : Set α⦄, M.IsCircuit C → C ⊆ C₁ ∪ C₂ → C ∈ 𝒞 := Iff.rfl

/-- Every member of a linear class of `M` is a circuit of `M`. -/
lemma IsLinearClass.isCircuit (h𝒞 : M.IsLinearClass 𝒞) {C : Set α} (hC : C ∈ 𝒞) : M.IsCircuit C :=
  h𝒞.1 C hC

private lemma IsCircuit.finite_of_rankFinite [M.RankFinite] {C : Set α} (hC : M.IsCircuit C) :
    C.Finite := by
  obtain ⟨e, he⟩ := hC.nonempty
  simpa [insert_eq_of_mem he] using ((hC.sdiff_singleton_indep he).finite).insert e

/-- Natural-number nullity-`2` characterization of `Matroid.IsLinearClass` in a finite-rank
matroid. -/
theorem isLinearClass_iff_ncard_sub_rk [M.RankFinite] :
    M.IsLinearClass 𝒞 ↔
      (∀ C ∈ 𝒞, M.IsCircuit C) ∧
        ∀ ⦃C₁ C₂ : Set α⦄, C₁ ∈ 𝒞 → C₂ ∈ 𝒞 →
          (C₁ ∪ C₂).ncard - M.rk (C₁ ∪ C₂) = 2 →
          ∀ ⦃C : Set α⦄, M.IsCircuit C → C ⊆ C₁ ∪ C₂ → C ∈ 𝒞 := by
  refine and_congr_right fun hcirc ↦ ⟨fun h C₁ C₂ hC₁ hC₂ hnull C hCM hCsub ↦ ?_,
    fun h C₁ C₂ hC₁ hC₂ henc C hCM hCsub ↦ ?_⟩
  · have hfin : (C₁ ∪ C₂).Finite :=
      (hcirc C₁ hC₁).finite_of_rankFinite.union (hcirc C₂ hC₂).finite_of_rankFinite
    have hle : M.rk (C₁ ∪ C₂) ≤ (C₁ ∪ C₂).ncard := rk_le_ncard hfin
    refine h hC₁ hC₂ ?_ hCM hCsub
    rw [← hfin.cast_ncard_eq, ← cast_rk_eq (M.isRkFinite_set (C₁ ∪ C₂))]
    norm_cast
    omega
  · have hfin : (C₁ ∪ C₂).Finite :=
      (hcirc C₁ hC₁).finite_of_rankFinite.union (hcirc C₂ hC₂).finite_of_rankFinite
    have hle : M.rk (C₁ ∪ C₂) ≤ (C₁ ∪ C₂).ncard := rk_le_ncard hfin
    rw [← hfin.cast_ncard_eq, ← cast_rk_eq (M.isRkFinite_set (C₁ ∪ C₂))] at henc
    norm_cast at henc
    exact h hC₁ hC₂ (by omega) hCM hCsub

private lemma IsCircuit.rk_eq_ncard_sub_one {C : Set α} (hC : M.IsCircuit C) :
    M.rk C = C.ncard - 1 := by
  obtain ⟨e, he⟩ := hC.nonempty
  have hcl : M.closure (C \ {e}) = M.closure C := hC.closure_sdiff_singleton_eq e
  rw [← M.rk_closure_eq C, ← hcl, M.rk_closure_eq, (hC.sdiff_singleton_indep he).rk_eq_ncard,
    ncard_sdiff_singleton_of_mem he]

private lemma two_le_ncard_sub_rk_of_isCircuit_ne [M.Finite] {C₁ C₂ : Set α}
    (hC₁ : M.IsCircuit C₁) (hC₂ : M.IsCircuit C₂) (hne : C₁ ≠ C₂) :
    M.rk (C₁ ∪ C₂) + 2 ≤ (C₁ ∪ C₂).ncard := by
  obtain ⟨x, hx₁, hx₂⟩ := not_subset.mp fun h ↦ hne (hC₁.eq_of_subset_isCircuit hC₂ h)
  obtain ⟨y, hy₂, hy₁⟩ := not_subset.mp fun h ↦ hne (hC₂.eq_of_subset_isCircuit hC₁ h).symm
  have hxy : x ≠ y := fun h ↦ hx₂ (h ▸ hy₂)
  have hfinU : (C₁ ∪ C₂).Finite :=
    (M.ground_finite.subset hC₁.subset_ground).union (M.ground_finite.subset hC₂.subset_ground)
  set S := (C₁ ∪ C₂) \ {x, y}
  have hsub₁ : C₁ \ {x} ⊆ S := fun z ⟨hz₁, hzx⟩ ↦ ⟨Or.inl hz₁, by
    simp only [mem_insert_iff, mem_singleton_iff]; rintro (rfl | rfl)
    · exact hzx rfl
    · exact hy₁ hz₁⟩
  have hsub₂ : C₂ \ {y} ⊆ S := fun z ⟨hz₂, hzy⟩ ↦ ⟨Or.inr hz₂, by
    simp only [mem_insert_iff, mem_singleton_iff]; rintro (rfl | rfl)
    · exact hx₂ hz₂
    · exact hzy rfl⟩
  have hcl : C₁ ∪ C₂ ⊆ M.closure S := by
    rintro z (hz₁ | hz₂)
    · by_cases hzx : z = x
      · exact hzx ▸ M.closure_subset_closure hsub₁ (hC₁.mem_closure_sdiff_singleton_of_mem hx₁)
      · exact M.mem_closure_of_mem' (hsub₁ ⟨hz₁, hzx⟩) (hC₁.subset_ground hz₁)
    · by_cases hzy : z = y
      · exact hzy ▸ M.closure_subset_closure hsub₂ (hC₂.mem_closure_sdiff_singleton_of_mem hy₂)
      · exact M.mem_closure_of_mem' (hsub₂ ⟨hz₂, hzy⟩) (hC₂.subset_ground hz₂)
  have hrk : M.rk (C₁ ∪ C₂) ≤ S.ncard := by
    calc M.rk (C₁ ∪ C₂) ≤ M.rk (M.closure S) := M.rk_mono hcl
      _ = M.rk S := M.rk_closure_eq S
      _ ≤ S.ncard := rk_le_ncard hfinU.sdiff
  change M.rk (C₁ ∪ C₂) ≤ ((C₁ ∪ C₂) \ {x, y}).ncard at hrk
  have hpair : ({x, y} : Set α) ⊆ C₁ ∪ C₂ := by
    rintro z (rfl | rfl)
    · exact Or.inl hx₁
    · exact Or.inr hy₂
  have hcard := ncard_sdiff_add_ncard_of_subset hpair hfinU
  rw [ncard_pair hxy] at hcard
  omega

private lemma mem_closure_sdiff_singleton_of_rk_inter_add_rk_union_eq [M.RankFinite]
    {X Y Z : Set α} {e : α} (hZY : Z ⊆ Y) (hXYZ : X ∩ Y ⊆ Z) (heZ : e ∈ Z) (heX : e ∉ X)
    (hecl : e ∈ M.closure ((X ∪ Z) \ {e}))
    (heq : M.rk (X ∩ Y) + M.rk (X ∪ Y) = M.rk X + M.rk Y) :
    e ∈ M.closure (Z \ {e}) := by
  have hXZ_inter : X ∩ Z = X ∩ Y :=
    Subset.antisymm (inter_subset_inter_right X hZY) (subset_inter inter_subset_left hXYZ)
  have hXZY_inter : (X ∪ Z) ∩ Y = Z := by
    ext z; simp only [mem_inter_iff, mem_union]
    exact ⟨fun ⟨h, hzY⟩ ↦ h.elim (fun hzX ↦ hXYZ ⟨hzX, hzY⟩) id, fun hzZ ↦ ⟨Or.inr hzZ, hZY hzZ⟩⟩
  have hXZY_union : (X ∪ Z) ∪ Y = X ∪ Y :=
    union_assoc X Z Y ▸ congrArg (X ∪ ·) (union_eq_self_of_subset_left hZY)
  have hsub₁ := M.rk_submod (X ∪ Z) Y
  rw [hXZY_inter, hXZY_union] at hsub₁
  have hsub₂ := M.rk_submod X Z
  rw [hXZ_inter] at hsub₂
  have hrk_sdiff : M.rk ((X ∪ Z) \ {e}) = M.rk (X ∪ Z) := by
    have h := (M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set ((X ∪ Z) \ {e}))
      (M.mem_ground_of_mem_closure hecl)).mp hecl
    rw [insert_sdiff_singleton, insert_eq_of_mem (Or.inr heZ)] at h
    exact h.symm
  have hinter' : X ∩ (Z \ {e}) = X ∩ Y := by
    rw [← hXZ_inter]; ext z; simp only [mem_inter_iff, mem_sdiff, mem_singleton_iff]
    exact ⟨fun ⟨hx, hz, _⟩ ↦ ⟨hx, hz⟩, fun ⟨hx, hz⟩ ↦ ⟨hx, hz, fun hze ↦ heX (hze ▸ hx)⟩⟩
  have hunion' : X ∪ (Z \ {e}) = (X ∪ Z) \ {e} := by
    ext z; simp only [mem_union, mem_sdiff, mem_singleton_iff]
    exact ⟨fun h ↦ h.elim (fun hx ↦ ⟨Or.inl hx, fun hze ↦ heX (hze ▸ hx)⟩)
        fun ⟨hz, hne⟩ ↦ ⟨Or.inr hz, hne⟩,
      fun ⟨h, hne⟩ ↦ h.elim Or.inl fun hz ↦ Or.inr ⟨hz, hne⟩⟩
  have hsub₃ := M.rk_submod X (Z \ {e})
  rw [hinter', hunion', hrk_sdiff] at hsub₃
  have hmono : M.rk (Z \ {e}) ≤ M.rk Z := M.rk_mono sdiff_subset
  have hZe : M.rk (insert e (Z \ {e})) = M.rk (Z \ {e}) := by
    rw [insert_sdiff_singleton, insert_eq_of_mem heZ]; omega
  exact (M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set (Z \ {e}))
    (M.mem_ground_of_mem_closure hecl)).mpr hZe

private lemma strict_submod_of_isLinearClass [M.Finite] (_h𝒞 : M.IsLinearClass 𝒞)
    {X Y C₀ : Set α} (hPX : ∀ C, M.IsCircuit C → C ⊆ X → C ∈ 𝒞)
    (hPY : ∀ C, M.IsCircuit C → C ⊆ Y → C ∈ 𝒞)
    (hC₀ : M.IsCircuit C₀) (hC₀XY : C₀ ⊆ X ∪ Y) (hC₀not : C₀ ∉ 𝒞) :
    M.rk (X ∩ Y) + M.rk (X ∪ Y) + 1 ≤ M.rk X + M.rk Y := by
  by_contra hnot
  have hsub := M.rk_submod X Y
  have heq : M.rk (X ∩ Y) + M.rk (X ∪ Y) = M.rk X + M.rk Y := by omega
  have hcl_side : ∀ {A B C : Set α} {w : α},
      M.rk (A ∩ B) + M.rk (A ∪ B) = M.rk A + M.rk B →
      M.IsCircuit C → C ⊆ A ∪ B → w ∈ C → w ∉ B →
      w ∈ M.closure (((A ∩ B) ∩ M.E) ∪ ((C \ B) \ {w})) := by
    intro A B C w heqAB hC hCAB hwC hwB
    set A' := A ∩ M.E; set B' := B ∩ M.E
    set Z := (A' ∩ B') ∪ (C \ B')
    have hZB : Z ⊆ A' := union_subset inter_subset_left fun z ⟨hzC, hzB'⟩ ↦
      ⟨(hCAB hzC).resolve_right fun hzB ↦ hzB' ⟨hzB, hC.subset_ground hzC⟩, hC.subset_ground hzC⟩
    have hZ_sdiff : Z \ {w} = ((A ∩ B) ∩ M.E) ∪ ((C \ B) \ {w}) := by
      ext z; simp only [Z, A', B', mem_sdiff, mem_inter_iff, mem_union, mem_singleton_iff]
      refine ⟨fun ⟨hz, hzw⟩ ↦ ?_, fun hz ↦ ?_⟩
      · rcases hz with ⟨⟨hzA, hzE⟩, hzB, _⟩ | ⟨hzC, hzB'⟩
        · exact Or.inl ⟨⟨hzA, hzB⟩, hzE⟩
        · exact Or.inr ⟨⟨hzC, fun hzB ↦ hzB' ⟨hzB, hC.subset_ground hzC⟩⟩, hzw⟩
      · rcases hz with ⟨⟨hzA, hzB⟩, hzE⟩ | ⟨⟨hzC, hzB⟩, hzw⟩
        · exact ⟨Or.inl ⟨⟨hzA, hzE⟩, hzB, hzE⟩, fun hzw ↦ hwB (hzw ▸ hzB)⟩
        · exact ⟨Or.inr ⟨hzC, fun h ↦ hzB h.1⟩, hzw⟩
    rw [← hZ_sdiff]
    refine mem_closure_sdiff_singleton_of_rk_inter_add_rk_union_eq (Y := A') (X := B')
      hZB (by rw [inter_comm]; exact subset_union_left)
      (Or.inr ⟨hwC, fun h ↦ hwB h.1⟩) (fun h ↦ hwB h.1) ?_ ?_
    · refine M.closure_subset_closure (X := C \ {w}) (Y := (B' ∪ Z) \ {w})
        (fun z ⟨hzC, hzw⟩ ↦ ⟨?_, hzw⟩)
        (hC.mem_closure_sdiff_singleton_of_mem hwC)
      by_cases hzB : z ∈ B
      · exact Or.inl ⟨hzB, hC.subset_ground hzC⟩
      · exact Or.inr (Or.inr ⟨hzC, fun h ↦ hzB h.1⟩)
    · have h1 : A' ∩ B' = (A ∩ B) ∩ M.E := by ext z; simp only [A', B', mem_inter_iff]; tauto
      have h2 : A' ∪ B' = (A ∪ B) ∩ M.E := by
        ext z; simp only [A', B', mem_union, mem_inter_iff]; tauto
      rw [inter_comm B' A', union_comm B' A', h1, h2,
        M.rk_inter_ground, M.rk_inter_ground, M.rk_inter_ground, M.rk_inter_ground,
        add_comm (M.rk B)]
      exact heqAB
  suffices hgen : ∀ (m : ℕ) (C : Set α),
      M.IsCircuit C → C ⊆ X ∪ Y → (C \ Y).ncard + (C \ X).ncard = m → C ∈ 𝒞 from
    hC₀not (hgen _ C₀ hC₀ hC₀XY rfl)
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro C hC hCXY hm
    by_cases hCX : C ⊆ X
    · exact hPX C hC hCX
    by_cases hCY : C ⊆ Y
    · exact hPY C hC hCY
    obtain ⟨x, hxC, hxY⟩ := not_subset.mp hCY
    obtain ⟨y, hyC, hyX⟩ := not_subset.mp hCX
    have hxX : x ∈ X := (hCXY hxC).resolve_right hxY
    have hyY : y ∈ Y := (hCXY hyC).resolve_left hyX
    have hxy : x ≠ y := fun h ↦ hxY (h ▸ hyY)
    set J := C \ {x, y}
    have hJ_ssub : J ⊂ C := ⟨sdiff_subset, fun hsub ↦ (hsub hxC).2 (Or.inl rfl)⟩
    set W₀ := ((X ∩ Y) ∩ M.E) ∪ J
    have hW₀_ground : W₀ ⊆ M.E :=
      union_subset inter_subset_right (hJ_ssub.subset.trans hC.subset_ground)
    obtain ⟨I₀, hI₀, hJI₀⟩ :=
      (hC.ssubset_indep hJ_ssub).subset_isBasis_of_subset (X := W₀) subset_union_right hW₀_ground
    have hxI₀ : x ∉ I₀ := fun h ↦ (hI₀.subset h).elim (fun h1 ↦ hxY h1.1.2)
      (fun h2 ↦ h2.2 (Or.inl rfl))
    have hyI₀ : y ∉ I₀ := fun h ↦ (hI₀.subset h).elim (fun h1 ↦ hyX h1.1.1)
      (fun h2 ↦ h2.2 (Or.inr rfl))
    have hxcl : x ∈ M.closure I₀ := by
      refine M.closure_subset_closure_of_subset_closure (fun z hz ↦ hI₀.subset_closure ?_)
        (hcl_side heq hC hCXY hxC hxY)
      rcases hz with hzXY | ⟨⟨hzC, hzY'⟩, hzx⟩
      · exact Or.inl hzXY
      · exact Or.inr ⟨hzC, fun h ↦ h.elim hzx fun hzy ↦ hzY' (hzy ▸ hyY)⟩
    have hycl : y ∈ M.closure I₀ := by
      refine M.closure_subset_closure_of_subset_closure (fun z hz ↦ hI₀.subset_closure ?_)
        (hcl_side (by rw [inter_comm Y X, union_comm Y X, add_comm (M.rk Y)]; exact heq)
          hC (union_comm Y X ▸ hCXY) hyC hyX)
      rcases hz with hzYX | ⟨⟨hzC, hzX'⟩, hzy⟩
      · exact Or.inl ⟨⟨hzYX.1.2, hzYX.1.1⟩, hzYX.2⟩
      · exact Or.inr ⟨hzC, fun h ↦ h.elim (fun hzx ↦ hzX' (hzx ▸ hxX)) hzy⟩
    set C_A := M.fundCircuit x I₀; set C_B := M.fundCircuit y I₀
    have hCA : M.IsCircuit C_A := hI₀.indep.fundCircuit_isCircuit hxcl hxI₀
    have hCB : M.IsCircuit C_B := hI₀.indep.fundCircuit_isCircuit hycl hyI₀
    have hW₀_XY : W₀ ⊆ X ∪ Y :=
      union_subset
        ((inter_subset_left : X ∩ Y ∩ M.E ⊆ X ∩ Y).trans
          ((inter_subset_left : X ∩ Y ⊆ X).trans (subset_union_left : X ⊆ X ∪ Y)))
        (hJ_ssub.subset.trans hCXY)
    have hCA_sub : C_A ⊆ insert x W₀ :=
      (M.fundCircuit_subset_insert x I₀).trans (insert_subset_insert hI₀.subset)
    have hCB_sub : C_B ⊆ insert y W₀ :=
      (M.fundCircuit_subset_insert y I₀).trans (insert_subset_insert hI₀.subset)
    have hyCA : y ∉ C_A := fun hy ↦ (hCA_sub hy).elim hxy.symm
      fun h ↦ h.elim (fun h1 ↦ hyX h1.1.1) (fun h2 ↦ h2.2 (Or.inr rfl))
    have hxCB : x ∉ C_B := fun hx ↦ (hCB_sub hx).elim hxy
      fun h ↦ h.elim (fun h1 ↦ hxY h1.1.2) (fun h2 ↦ h2.2 (Or.inl rfl))
    have hCfin : C.Finite := M.ground_finite.subset hC.subset_ground
    have hCA_mem : C_A ∈ 𝒞 := by
      refine ih _ ?_ C_A hCA (hCA_sub.trans (insert_subset (subset_union_left hxX) hW₀_XY)) rfl
      have h1 : C_A \ Y ⊆ C \ Y := fun z ⟨hzA, hzY'⟩ ↦ ⟨(hCA_sub hzA).elim (fun h ↦ h ▸ hxC)
        fun h ↦ h.elim (fun h1 ↦ (hzY' h1.1.2).elim) (fun h2 ↦ h2.1), hzY'⟩
      have h2 : C_A \ X ⊆ (C \ X) \ {y} := fun z ⟨hzA, hzX'⟩ ↦
        ⟨⟨(hCA_sub hzA).elim (fun h ↦ (hzX' (h ▸ hxX)).elim)
          fun h ↦ h.elim (fun h1 ↦ (hzX' h1.1.1).elim) (fun h2 ↦ h2.1), hzX'⟩,
          fun hzy ↦ hyCA (hzy ▸ hzA)⟩
      have hl1 := ncard_le_ncard h1 hCfin.sdiff
      have hl2 := (ncard_le_ncard h2 hCfin.sdiff.sdiff).trans_lt
        (ncard_lt_ncard ⟨sdiff_subset, fun hs ↦ (hs ⟨hyC, hyX⟩).2 rfl⟩ hCfin.sdiff)
      omega
    have hCB_mem : C_B ∈ 𝒞 := by
      refine ih _ ?_ C_B hCB (hCB_sub.trans (insert_subset (subset_union_right hyY) hW₀_XY)) rfl
      have h1 : C_B \ X ⊆ C \ X := fun z ⟨hzB, hzX'⟩ ↦ ⟨(hCB_sub hzB).elim (fun h ↦ h ▸ hyC)
        fun h ↦ h.elim (fun h1 ↦ (hzX' h1.1.1).elim) (fun h2 ↦ h2.1), hzX'⟩
      have h2 : C_B \ Y ⊆ (C \ Y) \ {x} := fun z ⟨hzB, hzY'⟩ ↦
        ⟨⟨(hCB_sub hzB).elim (fun h ↦ (hzY' (h ▸ hyY)).elim)
          fun h ↦ h.elim (fun h1 ↦ (hzY' h1.1.2).elim) (fun h2 ↦ h2.1), hzY'⟩,
          fun hzx ↦ hxCB (hzx ▸ hzB)⟩
      have hl1 := ncard_le_ncard h1 hCfin.sdiff
      have hl2 := (ncard_le_ncard h2 hCfin.sdiff.sdiff).trans_lt
        (ncard_lt_ncard ⟨sdiff_subset, fun hs ↦ (hs ⟨hxC, hxY⟩).2 rfl⟩ hCfin.sdiff)
      omega
    have hCAB_ne : C_A ≠ C_B := fun hEq ↦ hxCB (hEq ▸ M.mem_fundCircuit x I₀)
    have hCAB_null : (C_A ∪ C_B).ncard - M.rk (C_A ∪ C_B) = 2 := by
      have h2le := two_le_ncard_sub_rk_of_isCircuit_ne hCA hCB hCAB_ne
      have hfinU : (C_A ∪ C_B).Finite :=
        (M.ground_finite.subset hCA.subset_ground).union (M.ground_finite.subset hCB.subset_ground)
      have hsubS : (C_A ∪ C_B) \ {x, y} ⊆ I₀ := by
        rintro z ⟨hz1 | hz2, hzn⟩
        · exact (mem_insert_iff.mp (M.fundCircuit_subset_insert x I₀ hz1)).resolve_left
            fun h ↦ hzn (Or.inl h)
        · exact (mem_insert_iff.mp (M.fundCircuit_subset_insert y I₀ hz2)).resolve_left
            fun h ↦ hzn (Or.inr h)
      have hrk_ge : ((C_A ∪ C_B) \ {x, y}).ncard ≤ M.rk (C_A ∪ C_B) := by
        rw [← (hI₀.indep.subset hsubS).rk_eq_ncard]; exact M.rk_mono sdiff_subset
      have hpair : ({x, y} : Set α) ⊆ C_A ∪ C_B :=
        pair_subset (Or.inl (M.mem_fundCircuit x I₀)) (Or.inr (M.mem_fundCircuit y I₀))
      have hcard := ncard_sdiff_add_ncard_of_subset hpair hfinU
      rw [ncard_pair hxy] at hcard; omega
    have hC_sub_CAB : C ⊆ C_A ∪ C_B := by
      intro z hzC; by_contra hz_not
      have hzx : z ≠ x := fun h ↦ hz_not (Or.inl (h ▸ M.mem_fundCircuit x I₀))
      have hzy : z ≠ y := fun h ↦ hz_not (Or.inr (h ▸ M.mem_fundCircuit y I₀))
      have hzI₀ : z ∈ I₀ := hJI₀ ⟨hzC, fun h ↦ h.elim hzx hzy⟩
      have hcl_z : C \ {z} ⊆ M.closure (I₀ \ {z}) := by
        rintro w ⟨hwC, hwz⟩
        by_cases hwx : w = x
        · subst hwx
          refine M.closure_subset_closure (X := C_A \ {w}) (Y := I₀ \ {z}) (fun t ⟨htCA, htx⟩ ↦
            ⟨(mem_insert_iff.mp (M.fundCircuit_subset_insert w I₀ htCA)).resolve_left htx,
              fun htz ↦ hz_not (Or.inl (htz ▸ htCA))⟩)
            (hCA.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit w I₀))
        · by_cases hwy : w = y
          · subst hwy
            refine M.closure_subset_closure (X := C_B \ {w}) (Y := I₀ \ {z}) (fun t ⟨htCB, hty⟩ ↦
              ⟨(mem_insert_iff.mp (M.fundCircuit_subset_insert w I₀ htCB)).resolve_left hty,
                fun htz ↦ hz_not (Or.inr (htz ▸ htCB))⟩)
              (hCB.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit w I₀))
          · exact M.mem_closure_of_mem' ⟨hJI₀ ⟨hwC, fun h ↦ h.elim hwx hwy⟩, hwz⟩
              (hC.subset_ground hwC)
      exact hI₀.indep.notMem_closure_sdiff_of_mem hzI₀
        (M.closure_subset_closure_of_subset_closure hcl_z
          (hC.mem_closure_sdiff_singleton_of_mem hzC))
    exact (isLinearClass_iff_ncard_sub_rk.mp _h𝒞).2 hCA_mem hCB_mem hCAB_null hC hC_sub_CAB


private lemma isMatroidRankOn_elementaryLiftRank [M.Finite] (h𝒞 : M.IsLinearClass 𝒞) :
    IsMatroidRankOn M.E (fun X ↦ by
      classical exact if ∀ C, M.IsCircuit C → C ⊆ X → C ∈ 𝒞 then M.rk X else M.rk X + 1) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (fun C hC hsub ↦
      (M.empty_not_isCircuit (subset_empty_iff.mp hsub ▸ hC)).elim) hnot, M.rk_empty]
  · intro X _ e _
    dsimp only
    have hmono := M.rk_mono (subset_insert e X)
    have hins := rk_insert_le (M.isRkFinite_set X) e
    by_cases h1 : ∀ C, M.IsCircuit C → C ⊆ X → C ∈ 𝒞 <;>
      by_cases h2 : ∀ C, M.IsCircuit C → C ⊆ insert e X → C ∈ 𝒞
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn, ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn]
      omega
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn, ite_eq_right_iff.mpr fun hp ↦ absurd hp h2]
      push Not at h2
      obtain ⟨C, hC, hCsub, hnot⟩ := h2
      have heC : e ∈ C :=
        by_contra fun he ↦ hnot (h1 C hC ((subset_insert_iff_of_notMem he).mp hCsub))
      have hecl : e ∈ M.closure X := M.closure_subset_closure (X := C \ {e})
        (fun z hz ↦ (mem_insert_iff.mp (hCsub hz.1)).resolve_left hz.2)
        (hC.mem_closure_sdiff_singleton_of_mem heC)
      have hrkeq : M.rk (insert e X) = M.rk X :=
        (M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set X)
          (M.mem_ground_of_mem_closure hecl)).mp hecl
      omega
    · exfalso; exact h1 fun C hC hCX ↦ h2 C hC (hCX.trans (subset_insert e X))
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h1, ite_eq_right_iff.mpr fun hp ↦ absurd hp h2]
      omega
  · intro X _ Y _
    dsimp only
    have hsub := M.rk_submod X Y
    by_cases hX : ∀ C, M.IsCircuit C → C ⊆ X → C ∈ 𝒞 <;>
      by_cases hY : ∀ C, M.IsCircuit C → C ⊆ Y → C ∈ 𝒞 <;>
      by_cases hXY : ∀ C, M.IsCircuit C → C ⊆ X ∪ Y → C ∈ 𝒞
    · have hinter : ∀ C, M.IsCircuit C → C ⊆ X ∩ Y → C ∈ 𝒞 :=
        fun C hC hCsub ↦ hX C hC (hCsub.trans inter_subset_left)
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hinter hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd hXY hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd hX hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd hY hn]
      exact hsub
    · have hinter : ∀ C, M.IsCircuit C → C ⊆ X ∩ Y → C ∈ 𝒞 :=
        fun C hC hCsub ↦ hX C hC (hCsub.trans inter_subset_left)
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hinter hn,
        ite_eq_right_iff.mpr fun hp ↦ absurd hp hXY,
        ite_eq_left_iff.mpr fun hn ↦ absurd hX hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd hY hn]
      push Not at hXY; obtain ⟨C₀, hC₀, hC₀XY, hC₀not⟩ := hXY
      exact strict_submod_of_isLinearClass h𝒞 hX hY hC₀ hC₀XY hC₀not
    · have hinter : ∀ C, M.IsCircuit C → C ⊆ X ∩ Y → C ∈ 𝒞 :=
        fun C hC hCsub ↦ hX C hC (hCsub.trans inter_subset_left)
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hinter hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd hXY hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd hX hn,
        ite_eq_right_iff.mpr fun hp ↦ absurd hp hY]
      omega
    · have hinter : ∀ C, M.IsCircuit C → C ⊆ X ∩ Y → C ∈ 𝒞 :=
        fun C hC hCsub ↦ hX C hC (hCsub.trans inter_subset_left)
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hinter hn,
        ite_eq_right_iff.mpr fun hp ↦ absurd hp hXY,
        ite_eq_left_iff.mpr fun hn ↦ absurd hX hn,
        ite_eq_right_iff.mpr fun hp ↦ absurd hp hY]
      omega
    · have hinter : ∀ C, M.IsCircuit C → C ⊆ X ∩ Y → C ∈ 𝒞 :=
        fun C hC hCsub ↦ hY C hC (hCsub.trans inter_subset_right)
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hinter hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd hXY hn,
        ite_eq_right_iff.mpr fun hp ↦ absurd hp hX,
        ite_eq_left_iff.mpr fun hn ↦ absurd hY hn]
      omega
    · have hinter : ∀ C, M.IsCircuit C → C ⊆ X ∩ Y → C ∈ 𝒞 :=
        fun C hC hCsub ↦ hY C hC (hCsub.trans inter_subset_right)
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hinter hn,
        ite_eq_right_iff.mpr fun hp ↦ absurd hp hXY,
        ite_eq_right_iff.mpr fun hp ↦ absurd hp hX,
        ite_eq_left_iff.mpr fun hn ↦ absurd hY hn]
      omega
    · exact absurd (fun C hC hCX ↦ hXY C hC (hCX.trans subset_union_left)) hX
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hXY,
        ite_eq_right_iff.mpr fun hp ↦ absurd hp hX,
        ite_eq_right_iff.mpr fun hp ↦ absurd hp hY]
      split_ifs <;> omega

/-- **Brylawski's Elementary Lift**: for a finite matroid `M` and a linear class `𝒞` of circuits
of `M`, `h𝒞.elementaryLift` is the matroid on `M.E` whose rank function raises `M.rk X` by `1` on
precisely those subsets `X ⊆ M.E` containing a circuit of `M` outside `𝒞`. -/
noncomputable def IsLinearClass.elementaryLift [M.Finite] (h𝒞 : M.IsLinearClass 𝒞) : Matroid α :=
  ofSubmodularRank M.ground_finite
    (fun X ↦ by classical exact if ∀ C, M.IsCircuit C → C ⊆ X → C ∈ 𝒞 then M.rk X else M.rk X + 1)
    (by exact isMatroidRankOn_elementaryLiftRank h𝒞)

/-- Ground set of `h𝒞.elementaryLift`. -/
@[simp, grind =] lemma elementaryLift_ground [M.Finite] (h𝒞 : M.IsLinearClass 𝒞) :
    h𝒞.elementaryLift.E = M.E := rfl

/-- Brylawski's elementary lift of a finite matroid is finite. -/
instance instFiniteElementaryLift [M.Finite] (h𝒞 : M.IsLinearClass 𝒞) :
    h𝒞.elementaryLift.Finite := ⟨M.ground_finite⟩

/-- Subset-rank formula for `h𝒞.elementaryLift` on `X ⊆ M.E`. -/
theorem elementaryLift_rk_eq [M.Finite] (h𝒞 : M.IsLinearClass 𝒞) {X : Set α} (hX : X ⊆ M.E) :
    h𝒞.elementaryLift.rk X =
      by classical exact if ∀ C, M.IsCircuit C → C ⊆ X → C ∈ 𝒞 then M.rk X else M.rk X + 1 := by
  classical
  rw [IsLinearClass.elementaryLift, ofSubmodularRank_rk_eq hX]

/-- `h𝒞.elementaryLift` is an elementary lift of `M`. -/
theorem elementaryLift_isElementaryLift [M.Finite] (h𝒞 : M.IsLinearClass 𝒞) :
    h𝒞.elementaryLift.IsElementaryLift M := by
  classical
  rw [isElementaryLift_def, isElementaryProjection_def, isQuotient_iff_rk_sub_le]
  refine ⟨⟨rfl, fun X Y hXY hYE ↦ ?_⟩, ?_⟩
  · have hmono := M.rk_mono hXY
    rw [elementaryLift_rk_eq h𝒞 (hXY.trans hYE), elementaryLift_rk_eq h𝒞 hYE]
    split_ifs with hY hX hX
    · exact le_rfl
    · exfalso; exact hX fun C hC hCX ↦ hY C hC (hCX.trans hXY)
    · omega
    · omega
  · rw [← h𝒞.elementaryLift.cast_rank_eq, ← M.cast_rank_eq, ← Nat.cast_one, ← Nat.cast_add,
      Nat.cast_le, ← rk_ground, elementaryLift_ground,
      elementaryLift_rk_eq h𝒞 Subset.rfl, rk_ground]
    split_ifs <;> omega

/-- A circuit `C` of `M` remains a circuit of `h𝒞.elementaryLift` if and only if `C ∈ 𝒞`. -/
theorem elementaryLift_isCircuit_iff_of_isCircuit [M.Finite] (h𝒞 : M.IsLinearClass 𝒞)
    {C : Set α} (hC : M.IsCircuit C) :
    h𝒞.elementaryLift.IsCircuit C ↔ C ∈ 𝒞 := by
  classical
  rw [isCircuit_iff_forall_ssubset, dep_iff, elementaryLift_ground]
  have hss_ind : ∀ ⦃I : Set α⦄, I ⊂ C → h𝒞.elementaryLift.Indep I := by
    intro I hIC
    have hno : ∀ C', M.IsCircuit C' → C' ⊆ I → C' ∈ 𝒞 := fun C' hC' hC'I ↦
      (hC.not_ssubset hC' (hC'I.trans_ssubset hIC)).elim
    rw [IsLinearClass.elementaryLift, ofSubmodularRank_indep_iff,
      and_iff_right (hIC.subset.trans hC.subset_ground), ite_eq_left_iff.mpr fun hn ↦ absurd hno hn]
    exact (hC.ssubset_indep hIC).rk_eq_ncard
  have hC_ind_iff : h𝒞.elementaryLift.Indep C ↔ C ∉ 𝒞 := by
    rw [IsLinearClass.elementaryLift, ofSubmodularRank_indep_iff, and_iff_right hC.subset_ground]
    have hiff : (∀ C', M.IsCircuit C' → C' ⊆ C → C' ∈ 𝒞) ↔ C ∈ 𝒞 :=
      ⟨fun h ↦ h C hC Subset.rfl, fun h C' hC' hC'C ↦ hC'.eq_of_subset_isCircuit hC hC'C ▸ h⟩
    have hrkC := hC.rk_eq_ncard_sub_one
    have hpos : 1 ≤ C.ncard := hC.nonempty.ncard_pos (M.ground_finite.subset hC.subset_ground)
    by_cases hmem : C ∈ 𝒞
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd (hiff.mpr hmem) hn, hrkC]
      exact ⟨fun h ↦ by omega, fun hn ↦ (hn hmem).elim⟩
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd (hiff.mp hp) hmem, hrkC, Nat.sub_add_cancel hpos]
      exact iff_of_true rfl hmem
  refine ⟨fun ⟨⟨hnot, _⟩, _⟩ ↦ by_contra fun hnotC ↦ hnot (hC_ind_iff.mpr hnotC),
    fun hmem ↦ ⟨⟨fun hind ↦ hC_ind_iff.mp hind hmem, hC.subset_ground⟩, hss_ind⟩⟩

/-- **Brylawski's Elementary Lift Theorem**: for finite matroids `M'` and `M`, `M'` is an
elementary lift of `M` if and only if `M' = h𝒞.elementaryLift` for some linear class `𝒞` of
circuits of `M`. -/
theorem isElementaryLift_iff_exists_isLinearClass (M' M : Matroid α) [M.Finite] [M'.Finite] :
    M'.IsElementaryLift M ↔ ∃ 𝒞, ∃ h𝒞 : M.IsLinearClass 𝒞, M' = h𝒞.elementaryLift := by
  classical
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hq : M.IsQuotient M' := h.isQuotient
    have hrk_le : M'.rank ≤ M.rank + 1 := h.rank_le
    have hcirc_iff : ∀ {C : Set α}, M.IsCircuit C → (M'.IsCircuit C ↔ ¬ M'.Indep C) := by
      intro C hC
      refine ⟨IsCircuit.not_indep, fun hnot ↦ ?_⟩
      obtain ⟨C₀, hC₀C, hC₀⟩ :=
        ((not_indep_iff (hq.1 ▸ hC.subset_ground)).mp hnot).exists_isCircuit_subset
      have hC₀_depM : M.Dep C₀ :=
        (not_indep_iff (hC₀C.trans hC.subset_ground)).mp fun hI ↦ hC₀.not_indep (hq.indep hI)
      rwa [← hC.eq_of_dep_subset hC₀_depM hC₀C]
    let 𝒞 : Set (Set α) := {C | M.IsCircuit C ∧ M'.IsCircuit C}
    have h𝒞 : M.IsLinearClass 𝒞 := by
      rw [isLinearClass_iff_ncard_sub_rk]
      refine ⟨fun _ hC ↦ hC.1, fun {C₁ C₂} ⟨hC₁M, hC₁'⟩ ⟨hC₂M, hC₂'⟩ hnull {C} hCM hCsub ↦ ?_⟩
      refine ⟨hCM, ?_⟩
      by_cases hEq : C₁ = C₂
      · rw [hEq, union_self] at hCsub; rwa [hCM.eq_of_subset_isCircuit hC₂M hCsub]
      have h2le := two_le_ncard_sub_rk_of_isCircuit_ne hC₁' hC₂' hEq
      have hq_C := hq.rk_sub_le hCsub
      have hMC_le : M.rk C ≤ M.rk (C₁ ∪ C₂) := M.rk_mono hCsub
      have hM'C_le : M'.rk C ≤ M'.rk (C₁ ∪ C₂) := M'.rk_mono hCsub
      have hCrk : M'.rk C ≤ M.rk C := by omega
      rw [hcirc_iff hCM]
      intro hC_ind
      rw [hC_ind.rk_eq_ncard, hCM.rk_eq_ncard_sub_one] at hCrk
      have hpos := hCM.nonempty.ncard_pos (M.ground_finite.subset hCM.subset_ground)
      omega
    refine ⟨𝒞, h𝒞,
      (eq_ofSubmodularRank M').trans (Eq.symm ((eq_ofSubmodularRank h𝒞.elementaryLift).trans ?_))⟩
    have h_rk : ∀ X ⊆ M.E, h𝒞.elementaryLift.rk X = M'.rk X := by
      intro X hXE
      rw [elementaryLift_rk_eq h𝒞 hXE]
      have hqX := hq.rk_sub_le hXE
      have hM'rk : M'.rk M.E = M'.rank := by rw [hq.1, rk_ground]
      have hMrk : M.rk M.E = M.rank := rk_ground M
      rw [hM'rk, hMrk] at hqX
      have hmonoX := hq.rk_le X
      split_ifs with hP
      · obtain ⟨I, hI⟩ := M.exists_isBasis X hXE
        have hI' : M'.Indep I := hq.indep hI.indep
        have hclX : X ⊆ M'.closure I := by
          intro e heX
          by_cases heI : e ∈ I
          · exact M'.mem_closure_of_mem' heI (hI'.subset_ground heI)
          · set C := M.fundCircuit e I
            have hC : M.IsCircuit C := hI.indep.fundCircuit_isCircuit (hI.subset_closure heX) heI
            have hCX : C ⊆ X :=
              (M.fundCircuit_subset_insert e I).trans (insert_subset heX hI.subset)
            have hC' : M'.IsCircuit C := (hP C hC hCX).2
            exact M'.closure_subset_closure (fun z hz ↦ by
              have hmem := (M.fundCircuit_subset_insert e I) hz.1
              exact (mem_insert_iff.mp hmem).elim (fun hze ↦ (hz.2 hze).elim) id)
              (hC'.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit e I))
        have hM'le : M'.rk X ≤ M.rk X := by
          calc M'.rk X ≤ M'.rk (M'.closure I) := M'.rk_mono hclX
            _ = M'.rk I := M'.rk_closure_eq I
            _ = I.ncard := hI'.rk_eq_ncard
            _ = M.rk X := hI.rk_eq_ncard.symm
        omega
      · push Not at hP
        obtain ⟨C, hCM, hCX, hCnot⟩ := hP
        have hC_ind' : M'.Indep C := by_contra fun hnot ↦ hCnot ⟨hCM, (hcirc_iff hCM).mpr hnot⟩
        have hqC := hq.rk_sub_le hCX
        have hMC_le : M.rk C ≤ M.rk X := M.rk_mono hCX
        have hM'C_le : M'.rk C ≤ M'.rk X := M'.rk_mono hCX
        have hM'X_le : M'.rk X ≤ M'.rank := M'.rk_le_rank X
        rw [hC_ind'.rk_eq_ncard] at hqC hM'C_le
        rw [hCM.rk_eq_ncard_sub_one] at hqC hMC_le
        have hpos := hCM.nonempty.ncard_pos (M.ground_finite.subset hCM.subset_ground)
        omega
    refine ext_indep (by simp [ofSubmodularRank_ground, hq.1]) fun I hIE ↦ ?_
    rw [ofSubmodularRank_ground, elementaryLift_ground] at hIE
    rw [ofSubmodularRank_indep_iff, ofSubmodularRank_indep_iff, elementaryLift_ground,
      ← hq.1, h_rk I hIE]
  · rintro ⟨𝒞, h𝒞, rfl⟩
    exact elementaryLift_isElementaryLift h𝒞

end LinearClass

/-! ### 4. Linear Subclasses and Crapo's Elementary Projection -/

section LinearSubclass

variable {α : Type*} {M K : Matroid α} {ℋ : Set (Set α)}

/-- A collection `ℋ` of hyperplanes of `K` is a *linear subclass* of `K` if whenever `H₁, H₂ ∈ ℋ`
satisfy `K.eRk (H₁ ∩ H₂) + 2 = K.eRank`, every hyperplane `H` of `K` containing `H₁ ∩ H₂` also
belongs to `ℋ`. -/
def IsLinearSubclass (K : Matroid α) (ℋ : Set (Set α)) : Prop :=
  (∀ H ∈ ℋ, K.IsHyperplane H) ∧
    ∀ ⦃H₁ H₂ : Set α⦄, H₁ ∈ ℋ → H₂ ∈ ℋ →
      K.eRk (H₁ ∩ H₂) + 2 = K.eRank →
      ∀ ⦃H : Set α⦄, K.IsHyperplane H → H₁ ∩ H₂ ⊆ H → H ∈ ℋ

/-- Unfolded characterization of `Matroid.IsLinearSubclass`. -/
lemma isLinearSubclass_def (K : Matroid α) (ℋ : Set (Set α)) :
    K.IsLinearSubclass ℋ ↔
      (∀ H ∈ ℋ, K.IsHyperplane H) ∧
        ∀ ⦃H₁ H₂ : Set α⦄, H₁ ∈ ℋ → H₂ ∈ ℋ →
          K.eRk (H₁ ∩ H₂) + 2 = K.eRank →
          ∀ ⦃H : Set α⦄, K.IsHyperplane H → H₁ ∩ H₂ ⊆ H → H ∈ ℋ := Iff.rfl

/-- Every member of a linear subclass of `K` is a hyperplane of `K`. -/
lemma IsLinearSubclass.isHyperplane (hℋ : K.IsLinearSubclass ℋ) {H : Set α} (hH : H ∈ ℋ) :
    K.IsHyperplane H := hℋ.1 H hH

/-- **Crapo–Brylawski Duality**: in a finite matroid `K`, `ℋ` is a linear subclass of `K` if and
only if every `H ∈ ℋ` satisfies `H ⊆ K.E` and the complements `{K.E \ H | H ∈ ℋ}` form a linear
class of circuits of `K✶`. -/
theorem isLinearSubclass_iff_compl_isLinearClass_dual [K.Finite] :
    K.IsLinearSubclass ℋ ↔
      (∀ H ∈ ℋ, H ⊆ K.E) ∧ K✶.IsLinearClass ((fun H ↦ K.E \ H) '' ℋ) := by
  rw [isLinearSubclass_def, isLinearClass_iff_ncard_sub_rk]
  refine ⟨fun ⟨hhyp, hmod⟩ ↦ ⟨fun H hH ↦ (hhyp H hH).subset_ground, ?_, ?_⟩,
    fun ⟨hsubE, hcirc, hlin⟩ ↦ ⟨?_, ?_⟩⟩
  · rintro _ ⟨H, hH, rfl⟩
    exact (isHyperplane_iff_compl_isCocircuit.mp (hhyp H hH)).1
  · rintro _ _ ⟨H₁, hH₁, rfl⟩ ⟨H₂, hH₂, rfl⟩ hnull C hC hCsub
    dsimp only at hnull hCsub
    have hH₁E := (hhyp H₁ hH₁).subset_ground
    have hunion : (K.E \ H₁) ∪ (K.E \ H₂) = K.E \ (H₁ ∩ H₂) := by
      ext x; simp only [mem_union, mem_sdiff, mem_inter_iff]; tauto
    have hdual := K.dual_rk_add_rank (sdiff_subset : K.E \ (H₁ ∩ H₂) ⊆ K.E)
    rw [sdiff_sdiff_cancel_left (inter_subset_left.trans hH₁E)] at hdual
    rw [hunion] at hnull
    have hrk₂ : K.eRk (H₁ ∩ H₂) + 2 = K.eRank := by
      rw [← cast_rk_eq (K.isRkFinite_set (H₁ ∩ H₂)), ← K.cast_rank_eq]
      norm_cast
      omega
    have hHsub : H₁ ∩ H₂ ⊆ K.E \ C := fun x hx ↦
      ⟨hH₁E hx.1, fun hxC ↦ (hCsub hxC).elim (fun h ↦ h.2 hx.1) (fun h ↦ h.2 hx.2)⟩
    exact ⟨K.E \ C, hmod hH₁ hH₂ hrk₂ (isCocircuit_iff_compl_isHyperplane.mp hC).1 hHsub,
      sdiff_sdiff_cancel_left hC.subset_ground⟩
  · intro H hH
    exact isHyperplane_iff_compl_isCocircuit.mpr ⟨hcirc _ ⟨H, hH, rfl⟩, hsubE H hH⟩
  · intro H₁ H₂ hH₁ hH₂ hrk₂ H hH hHsub
    have hH₁E := hsubE H₁ hH₁
    have hunion : (K.E \ H₁) ∪ (K.E \ H₂) = K.E \ (H₁ ∩ H₂) := by
      ext x; simp only [mem_union, mem_sdiff, mem_inter_iff]; tauto
    have hdual := K.dual_rk_add_rank (sdiff_subset : K.E \ (H₁ ∩ H₂) ⊆ K.E)
    rw [sdiff_sdiff_cancel_left (inter_subset_left.trans hH₁E)] at hdual
    rw [← cast_rk_eq (K.isRkFinite_set (H₁ ∩ H₂)), ← K.cast_rank_eq] at hrk₂
    norm_cast at hrk₂
    have hC : K✶.IsCircuit (K.E \ H) := (isHyperplane_iff_compl_isCocircuit.mp hH).1
    have hCsub : K.E \ H ⊆ (K.E \ H₁) ∪ (K.E \ H₂) := by
      rw [hunion]; exact sdiff_subset_sdiff_right hHsub
    obtain ⟨H', hH', hEq⟩ :=
      hlin ⟨H₁, hH₁, rfl⟩ ⟨H₂, hH₂, rfl⟩ (by dsimp only; rw [hunion]; omega) hC hCsub
    dsimp only at hEq
    have hH'eq : H' = H := by
      rw [← sdiff_sdiff_cancel_left (hsubE H' hH'), hEq, sdiff_sdiff_cancel_left hH.subset_ground]
    rwa [← hH'eq]

/-- Dual linear class of cocircuits associated to a linear subclass `ℋ` of a finite matroid `K`. -/
lemma IsLinearSubclass.dual_isLinearClass [K.Finite] (hℋ : K.IsLinearSubclass ℋ) :
    K✶.IsLinearClass ((fun H ↦ K.E \ H) '' ℋ) :=
  (isLinearSubclass_iff_compl_isLinearClass_dual.mp hℋ).2

/-- **Crapo's Elementary Projection**: for a finite matroid `K` and a linear subclass `ℋ` of
hyperplanes of `K`, `hℋ.elementaryProjection` is the dual of Brylawski's elementary lift of `K✶`
along the complementary linear class of cocircuits. -/
noncomputable def IsLinearSubclass.elementaryProjection [K.Finite]
    (hℋ : K.IsLinearSubclass ℋ) : Matroid α :=
  (IsLinearClass.elementaryLift (IsLinearSubclass.dual_isLinearClass hℋ))✶

/-- Ground set of `hℋ.elementaryProjection`. -/
@[simp, grind =] lemma elementaryProjection_ground [K.Finite] (hℋ : K.IsLinearSubclass ℋ) :
    hℋ.elementaryProjection.E = K.E := rfl

/-- Crapo's elementary projection of a finite matroid is finite. -/
instance instFiniteElementaryProjection [K.Finite] (hℋ : K.IsLinearSubclass ℋ) :
    hℋ.elementaryProjection.Finite := ⟨K.ground_finite⟩

/-- `hℋ.elementaryProjection` is an elementary projection of `K`. -/
theorem elementaryProjection_isElementaryProjection [K.Finite] (hℋ : K.IsLinearSubclass ℋ) :
    hℋ.elementaryProjection.IsElementaryProjection K := by
  have hlift := elementaryLift_isElementaryLift (IsLinearSubclass.dual_isLinearClass hℋ)
  rw [isElementaryLift_def, isElementaryProjection_dual_iff, dual_dual] at hlift
  exact hlift

/-- Subset-rank formula for Crapo's elementary projection along a proper linear subclass `ℋ`
(`∃ H, K.IsHyperplane H ∧ H ∉ ℋ`). -/
theorem elementaryProjection_rk_eq [K.Finite] (hℋ : K.IsLinearSubclass ℋ)
    (hproper : ∃ H, K.IsHyperplane H ∧ H ∉ ℋ) {X : Set α} (hX : X ⊆ K.E) :
    hℋ.elementaryProjection.rk X =
      by classical exact if ∀ H, K.IsHyperplane H → X ⊆ H → H ∈ ℋ then K.rk X - 1 else K.rk X := by
  classical
  set 𝒞 := (fun H ↦ K.E \ H) '' ℋ
  have h𝒞 : K✶.IsLinearClass 𝒞 := IsLinearSubclass.dual_isLinearClass hℋ
  set L := IsLinearClass.elementaryLift h𝒞
  have hL_rk : L.rk (K.E \ X) =
      if ∀ C, K✶.IsCircuit C → C ⊆ K.E \ X → C ∈ 𝒞 then K✶.rk (K.E \ X)
      else K✶.rk (K.E \ X) + 1 :=
    elementaryLift_rk_eq h𝒞 (sdiff_subset : K.E \ X ⊆ K✶.E)
  have hnot_all : ¬ ∀ C, K✶.IsCircuit C → C ⊆ K✶.E → C ∈ 𝒞 := by
    intro hall
    obtain ⟨H, hH, hHnot⟩ := hproper
    obtain ⟨H', hH', hEq⟩ :=
      hall (K.E \ H) (isHyperplane_iff_compl_isCocircuit.mp hH).1 sdiff_subset
    dsimp only at hEq
    have hH'eq : H' = H := by
      rw [← sdiff_sdiff_cancel_left (hℋ.1 H' hH').subset_ground, hEq,
        sdiff_sdiff_cancel_left hH.subset_ground]
    exact hHnot (hH'eq ▸ hH')
  have hL_rank : L.rank = K✶.rank + 1 := by
    rw [← rk_ground, elementaryLift_ground, elementaryLift_rk_eq h𝒞 Subset.rfl,
      rk_ground, ite_eq_right_iff.mpr fun h ↦ absurd h hnot_all]
  have hM_rank : hℋ.elementaryProjection.rank + 1 = K.rank := by
    have h1 := hℋ.elementaryProjection.rank_add_dual_rank
    have h2 := K.rank_add_dual_rank
    have hdual_eq : hℋ.elementaryProjection✶ = L := dual_dual L
    rw [hdual_eq, elementaryProjection_ground] at h1
    omega
  have hdual_M := hℋ.elementaryProjection.dual_rk_add_rank (sdiff_subset : K.E \ X ⊆ K.E)
  have hdual_eq : hℋ.elementaryProjection✶ = L := dual_dual L
  rw [hdual_eq, elementaryProjection_ground, sdiff_sdiff_cancel_left hX] at hdual_M
  have hdual_K := K.dual_rk_add_rank (sdiff_subset : K.E \ X ⊆ K.E)
  rw [sdiff_sdiff_cancel_left hX] at hdual_K
  have hiff : (∀ C, K✶.IsCircuit C → C ⊆ K.E \ X → C ∈ 𝒞) ↔
      (∀ H, K.IsHyperplane H → X ⊆ H → H ∈ ℋ) := by
    refine ⟨fun h H hH hXH ↦ ?_, fun h C hC hCsub ↦ ?_⟩
    · obtain ⟨H', hH', hEq⟩ := h (K.E \ H) (isHyperplane_iff_compl_isCocircuit.mp hH).1
        (sdiff_subset_sdiff_right hXH)
      dsimp only at hEq
      have hH'eq : H' = H := by
        rw [← sdiff_sdiff_cancel_left (hℋ.1 H' hH').subset_ground, hEq,
          sdiff_sdiff_cancel_left hH.subset_ground]
      rwa [← hH'eq]
    · refine ⟨K.E \ C, h (K.E \ C) (isCocircuit_iff_compl_isHyperplane.mp hC).1 fun x hxX ↦
        ⟨hX hxX, fun hxC ↦ (hCsub hxC).2 hxX⟩, sdiff_sdiff_cancel_left hC.subset_ground⟩
  by_cases hcond : ∀ H, K.IsHyperplane H → X ⊆ H → H ∈ ℋ
  · have h' := hiff.mpr hcond
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd h' hn] at hL_rk
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd hcond hn]
    omega
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd (hiff.mp hp) hcond] at hL_rk
    rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hcond]
    omega

/-- **Crapo's Elementary Projection Theorem**: for finite matroids `M` and `K`, `M` is an
elementary projection of `K` if and only if `M = hℋ.elementaryProjection` for some linear
subclass `ℋ` of hyperplanes of `K`. -/
theorem isElementaryProjection_iff_exists_isLinearSubclass (M K : Matroid α) [M.Finite] [K.Finite] :
    M.IsElementaryProjection K ↔
      ∃ ℋ, ∃ hℋ : K.IsLinearSubclass ℋ, M = hℋ.elementaryProjection := by
  refine ⟨fun h ↦ ?_, fun ⟨ℋ, hℋ, hEq⟩ ↦
    hEq ▸ elementaryProjection_isElementaryProjection hℋ⟩
  have hlift : M✶.IsElementaryLift K✶ := isElementaryProjection_dual_iff.mp h
  obtain ⟨𝒞, h𝒞, hEq⟩ := (isElementaryLift_iff_exists_isLinearClass M✶ K✶).mp hlift
  let ℋ := (fun C ↦ K.E \ C) '' 𝒞
  have himg : (fun H ↦ K.E \ H) '' ℋ = 𝒞 := by
    ext C; simp only [ℋ, mem_image, exists_exists_and_eq_and]
    refine ⟨?_, fun hC ↦ ⟨C, hC, sdiff_sdiff_cancel_left (h𝒞.1 C hC).subset_ground⟩⟩
    rintro ⟨C', hC', hC'eq⟩
    have hC'E : C' ⊆ K.E := (h𝒞.1 C' hC').subset_ground
    rw [sdiff_sdiff_cancel_left hC'E] at hC'eq
    exact hC'eq ▸ hC'
  have hℋ : K.IsLinearSubclass ℋ :=
    isLinearSubclass_iff_compl_isLinearClass_dual.mpr
      ⟨by rintro _ ⟨C, _, rfl⟩; exact sdiff_subset, himg ▸ h𝒞⟩
  refine ⟨ℋ, hℋ, ?_⟩
  rw [← dual_dual M, hEq, IsLinearSubclass.elementaryProjection]
  congr 1
  clear_value ℋ
  subst himg
  rfl

end LinearSubclass

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness: on any nontrivial carrier `α`, there exist distinct finite matroids
`M ≠ K` with `0 < M.rank` and `M.IsQuotient K`. -/
theorem exists_isQuotient_nontrivial (α : Type*) [Nontrivial α] :
    ∃ (M K : Matroid α), M.Finite ∧ K.Finite ∧ 0 < M.rank ∧ M ≠ K ∧ M.IsQuotient K := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have hfin : ({a, b} : Set α).Finite := (finite_singleton b).insert a
  let K := freeOn {a, b}
  have _ : K.Finite := ⟨hfin⟩
  let M := K.truncation 1
  have hKrank : K.rank = 2 := by
    rw [← rk_ground, freeOn_ground, (freeOn_indep Subset.rfl).rk_eq_ncard, ncard_pair hab]
  have hMrank : M.rank = 1 := by rw [truncation_rank_eq, hKrank]; rfl
  refine ⟨M, K, inferInstance, inferInstance, by omega, fun hEq ↦ ?_, truncation_isQuotient K 1⟩
  have hreq : M.rank = K.rank := congrArg rank hEq
  omega

/-- Sharpness witness: on any nontrivial carrier `α`, there exist finite matroids `M, K` with
`M.E = K.E` and `¬ M.IsQuotient K`. -/
theorem exists_not_isQuotient (α : Type*) [Nontrivial α] :
    ∃ (M K : Matroid α), M.Finite ∧ K.Finite ∧ M.E = K.E ∧ ¬ M.IsQuotient K := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have hfin : ({a, b} : Set α).Finite := (finite_singleton b).insert a
  let M := freeOn {a, b}
  let K := loopyOn {a, b}
  have _ : M.Finite := ⟨hfin⟩
  have _ : K.Finite := ⟨hfin⟩
  have hMrank : M.rank = 2 := by
    rw [← rk_ground, freeOn_ground, (freeOn_indep Subset.rfl).rk_eq_ncard, ncard_pair hab]
  have hKrank : K.rank = 0 := by
    obtain ⟨B, hB⟩ := K.exists_isBase
    rw [← hB.ncard_eq_rank]
    have hBempty : B = ∅ := loopyOn_indep_iff.mp hB.indep
    rw [hBempty, ncard_empty]
  refine ⟨M, K, inferInstance, inferInstance, rfl, fun hq ↦ ?_⟩
  have hle := hq.rank_le
  omega

/-- Non-vacuity witness for `Matroid.IsLinearClass`: on any nontrivial carrier `α`, there exist a
finite matroid `M` and a nonempty linear class `𝒞` of circuits of `M`. -/
theorem exists_isLinearClass_nontrivial (α : Type*) [Nontrivial α] :
    ∃ (M : Matroid α) (𝒞 : Set (Set α)), M.Finite ∧ 𝒞.Nonempty ∧ M.IsLinearClass 𝒞 := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have hfin : ({a, b} : Set α).Finite := (finite_singleton b).insert a
  let M := unifOn {a, b} 1
  have _ : M.Finite := ⟨hfin⟩
  have hC : M.IsCircuit {a, b} := by
    rw [unifOn_isCircuit_iff]; exact ⟨Subset.rfl, by rw [encard_pair hab]; rfl⟩
  refine ⟨M, {{a, b}}, inferInstance, ⟨{a, b}, mem_singleton _⟩, ?_, ?_⟩
  · intro C hCmem; rw [mem_singleton_iff] at hCmem; subst hCmem; exact hC
  · intro C₁ C₂ hC₁ hC₂ _ C hCM hCsub
    rw [mem_singleton_iff] at hC₁ hC₂ ⊢
    subst hC₁ hC₂
    exact hCM.eq_of_subset_isCircuit hC (by simpa using hCsub)

end Witnesses

end Matroid
