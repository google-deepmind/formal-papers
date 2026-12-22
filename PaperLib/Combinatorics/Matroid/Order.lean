module

public import PaperLib.Combinatorics.Matroid.Flat

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TautoSet

/-!
# Weak and Strong Orders on Matroids

This module develops Kung's weak order (`Matroid.WeakOrder`) and Higgs's strong order
(`Matroid.StrongOrder`) on arbitrary matroids `Matroid α` (including infinite B-matroids without
finiteness assumptions unless explicitly stated), together with missing circuit, flat, closure,
and rank map lemmas (`Matroid.map_isCircuit_iff`, `Matroid.map_isFlat_iff`, `Matroid.map_rk_eq`),
characterization equivalences (Kung–Nguyen, Oxley), duality laws, minor and direct-sum transport,
uniform matroid comparisons, and sharpness counterexamples.

## Main declarations

- Map and sum helpers: `Matroid.map_isCircuit_iff`, `Matroid.IsCircuit.map`,
  `Matroid.map_image_isCircuit_iff`, `Matroid.mapEquiv_isCircuit_iff`, `Matroid.map_isFlat_iff`,
  `Matroid.IsFlat.map`, `Matroid.map_image_isFlat_iff`, `Matroid.mapEquiv_isFlat_iff`,
  `Matroid.mapEquiv_closure_eq`, `Matroid.map_rk_eq`, `Matroid.map_rank_eq`,
  `Matroid.disjointSum_closure_eq`.
- Weak order: `Matroid.WeakOrder`, `Matroid.weakOrder_def`, `Matroid.WeakOrder.refl`,
  `Matroid.WeakOrder.antisymm`, `Matroid.WeakOrder.trans`, `Matroid.weakOrder_iff_isCircuit`,
  `Matroid.weakOrder_iff_eRk`, `Matroid.weakOrder_iff_eRk_of_rankFinite`,
  `Matroid.weakOrder_iff_rk`, `Matroid.weakOrder_dual_iff_of_eRank_eq`,
  `Matroid.weakOrder_dual_iff_of_rank_eq`, `Matroid.WeakOrder.restrict`,
  `Matroid.WeakOrder.delete`, `Matroid.WeakOrder.contract_of_eRk_eq`,
  `Matroid.WeakOrder.disjointSum`, `Matroid.map_weakOrder_iff`,
  `Matroid.mapEmbedding_weakOrder_iff`, `Matroid.mapEquiv_weakOrder_iff`.
- Strong order: `Matroid.StrongOrder`, `Matroid.strongOrder_def`, `Matroid.StrongOrder.refl`,
  `Matroid.StrongOrder.antisymm`, `Matroid.StrongOrder.trans`, `Matroid.strongOrder_iff_closure`,
  `Matroid.strongOrder_iff_isCircuit`, `Matroid.strongOrder_iff_exists_sUnion_isCircuit`,
  `Matroid.strongOrder_dual_iff`, `Matroid.StrongOrder.weakOrder`,
  `Matroid.StrongOrder.eRk_add_le_eRk_add`, `Matroid.StrongOrder.rk_sub_le`,
  `Matroid.strongOrder_iff_rk_add`, `Matroid.strongOrder_iff_rk_sub`,
  `Matroid.strongOrder_iff_eq_of_eRank_eq`, `Matroid.strongOrder_iff_eq_of_rank_eq`,
  `Matroid.StrongOrder.restrict`, `Matroid.StrongOrder.delete`, `Matroid.StrongOrder.contract`,
  `Matroid.StrongOrder.disjointSum`, `Matroid.map_strongOrder_iff`,
  `Matroid.mapEmbedding_strongOrder_iff`, `Matroid.mapEquiv_strongOrder_iff`.
- Uniform comparisons and sharpness witnesses: `Matroid.loopyOn_weakOrder`,
  `Matroid.loopyOn_strongOrder`, `Matroid.weakOrder_freeOn`, `Matroid.strongOrder_freeOn`,
  `Matroid.unifOn_weakOrder_iff`, `Matroid.unifOn_strongOrder_iff`,
  `Matroid.exists_strongOrder_ne`, `Matroid.exists_weakOrder_eq_rank_not_strongOrder`,
  `Matroid.exists_weakOrder_not_dual_weakOrder`, `Matroid.exists_weakOrder_not_contract`.

## References

* Bill Jackson, Shin-ichi Tanigawa, *Symmetric Powers of Matroids*, arXiv:2607.06228 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Function

namespace Matroid

/-! ### 1. Circuit, Flat, Closure, Rank Map, and Direct-Sum Closure Lemmas -/

section MapAux

variable {α β : Type*} {M N : Matroid α} {f : α → β} {hf : InjOn f M.E}
  {C F : Set β} {C₀ F₀ X : Set α}

/-- Circuits of `M.map f hf` are precisely the images of circuits of `M`. -/
lemma map_isCircuit_iff :
    (M.map f hf).IsCircuit C ↔ ∃ C₀, M.IsCircuit C₀ ∧ C = f '' C₀ := by
  rw [isCircuit_iff]
  constructor
  · rintro ⟨hdep, hmin⟩
    obtain ⟨C₀, hC₀, rfl⟩ := map_dep_iff.mp hdep
    refine ⟨C₀, isCircuit_iff.mpr ⟨hC₀, fun D₀ hD₀ hDC ↦ ?_⟩, rfl⟩
    have hDdep : (M.map f hf).Dep (f '' D₀) := map_dep_iff.mpr ⟨D₀, hD₀, rfl⟩
    exact (hf.image_eq_image_iff hD₀.subset_ground hC₀.subset_ground).mp
      (hmin hDdep (image_mono hDC))
  · rintro ⟨C₀, hC₀, rfl⟩
    refine ⟨map_dep_iff.mpr ⟨C₀, hC₀.dep, rfl⟩, fun D hD hDC ↦ ?_⟩
    obtain ⟨D₀, hD₀, rfl⟩ := map_dep_iff.mp hD
    have hsub : D₀ ⊆ C₀ :=
      (hf.image_subset_image_iff hD₀.subset_ground hC₀.subset_ground).mp hDC
    rw [hC₀.eq_of_dep_subset hD₀ hsub]

/-- Images of circuits of `M` under a map injective on `M.E` are circuits of `M.map f hf`. -/
lemma IsCircuit.map (hC : M.IsCircuit C₀) (f : α → β) (hf : InjOn f M.E) :
    (M.map f hf).IsCircuit (f '' C₀) :=
  map_isCircuit_iff.mpr ⟨C₀, hC, rfl⟩

/-- A subset `C₀ ⊆ M.E` is a circuit of `M` iff `f '' C₀` is a circuit of `M.map f hf`. -/
lemma map_image_isCircuit_iff (hC : C₀ ⊆ M.E) :
    (M.map f hf).IsCircuit (f '' C₀) ↔ M.IsCircuit C₀ := by
  rw [map_isCircuit_iff]
  refine ⟨fun ⟨D, hD, hEq⟩ ↦ ?_, fun h ↦ ⟨C₀, h, rfl⟩⟩
  rw [hf.image_eq_image_iff hC hD.subset_ground] at hEq
  exact hEq ▸ hD

/-- Circuit characterization of `M.mapEquiv e`. -/
lemma mapEquiv_isCircuit_iff {e : α ≃ β} :
    (M.mapEquiv e).IsCircuit C ↔ M.IsCircuit (e.symm '' C) := by
  rw [mapEquiv_eq_map, map_isCircuit_iff]
  exact ⟨by rintro ⟨C₀, hC₀, rfl⟩; simpa, fun h ↦ ⟨_, h, by simp⟩⟩

/-- Flats of `M.map f hf` are precisely the images of flats of `M`. -/
lemma map_isFlat_iff :
    (M.map f hf).IsFlat F ↔ ∃ F₀, M.IsFlat F₀ ∧ F = f '' F₀ := by
  constructor
  · intro hF
    have hFsub : F ⊆ f '' M.E := by simpa [map_ground] using hF.subset_ground
    refine ⟨f ⁻¹' F ∩ M.E, isFlat_iff_closure_eq.mpr ?_, ?_⟩
    · have hcl : (M.map f hf).closure (f '' (f ⁻¹' F ∩ M.E)) = f '' (f ⁻¹' F ∩ M.E) := by
        rw [image_preimage_inter, inter_eq_self_of_subset_left hFsub]
        exact hF.closure
      rw [map_closure_eq, ← M.closure_inter_ground,
        hf.preimage_image_inter inter_subset_right] at hcl
      exact (hf.image_eq_image_iff (M.closure_subset_ground _) inter_subset_right).mp hcl
    · rw [image_preimage_inter, inter_eq_self_of_subset_left hFsub]
  · rintro ⟨F₀, hF₀, rfl⟩
    refine isFlat_iff_closure_eq.mpr ?_
    rw [map_closure_eq, ← M.closure_inter_ground,
      hf.preimage_image_inter hF₀.subset_ground, hF₀.closure]

/-- Images of flats of `M` under a map injective on `M.E` are flats of `M.map f hf`. -/
lemma IsFlat.map (hF : M.IsFlat F₀) (f : α → β) (hf : InjOn f M.E) :
    (M.map f hf).IsFlat (f '' F₀) :=
  map_isFlat_iff.mpr ⟨F₀, hF, rfl⟩

/-- A subset `F₀ ⊆ M.E` is a flat of `M` iff `f '' F₀` is a flat of `M.map f hf`. -/
lemma map_image_isFlat_iff (hF : F₀ ⊆ M.E) :
    (M.map f hf).IsFlat (f '' F₀) ↔ M.IsFlat F₀ := by
  rw [map_isFlat_iff]
  refine ⟨fun ⟨G, hG, hEq⟩ ↦ ?_, fun h ↦ ⟨F₀, h, rfl⟩⟩
  rw [hf.image_eq_image_iff hF hG.subset_ground] at hEq
  exact hEq ▸ hG

/-- Flat characterization of `M.mapEquiv e`. -/
lemma mapEquiv_isFlat_iff {e : α ≃ β} :
    (M.mapEquiv e).IsFlat F ↔ M.IsFlat (e.symm '' F) := by
  rw [mapEquiv_eq_map, map_isFlat_iff]
  exact ⟨by rintro ⟨F₀, hF₀, rfl⟩; simpa, fun h ↦ ⟨_, h, by simp⟩⟩

/-- Closure in `M.mapEquiv e` transports cleanly across `e`. -/
lemma mapEquiv_closure_eq (M : Matroid α) (e : α ≃ β) (Y : Set β) :
    (M.mapEquiv e).closure Y = e '' M.closure (e.symm '' Y) := by
  rw [mapEquiv_eq_map, map_closure_eq, e.image_symm_eq_preimage]

/-- Natural-number subset rank `rk` is preserved by `M.map f hf` on ground subsets. -/
lemma map_rk_eq (hX : X ⊆ M.E) : (M.map f hf).rk (f '' X) = M.rk X := by
  rw [rk_def, rk_def, eRk_map M hf hX]

/-- Natural-number ambient rank is preserved by `M.map f hf`. -/
lemma map_rank_eq (M : Matroid α) (f : α → β) (hf : InjOn f M.E) :
    (M.map f hf).rank = M.rank := by
  rw [rank_def, rank_def, eRank_map M hf]

/-- Closure in a disjoint sum `M.disjointSum N hd` is the union of component closures. -/
lemma disjointSum_closure_eq (M N : Matroid α) (hd : Disjoint M.E N.E) (X : Set α) :
    (M.disjointSum N hd).closure X = M.closure X ∪ N.closure X := by
  obtain ⟨IM, hIM⟩ := M.exists_isBasis (X ∩ M.E)
  obtain ⟨IN, hIN⟩ := N.exists_isBasis (X ∩ N.E)
  have hIM_E : IM ⊆ M.E := hIM.indep.subset_ground
  have hIN_E : IN ⊆ N.E := hIN.indep.subset_ground
  have hB : (M.disjointSum N hd).IsBasis (IM ∪ IN) (X ∩ (M.E ∪ N.E)) := by
    rw [disjointSum_isBasis_iff]
    have h1 : (IM ∪ IN) ∩ M.E = IM := by
      rw [union_inter_distrib_right, inter_eq_self_of_subset_left hIM_E,
        (hd.symm.mono_left hIN_E).inter_eq, union_empty]
    have h2 : (IM ∪ IN) ∩ N.E = IN := by
      rw [union_inter_distrib_right, (hd.mono_left hIM_E).inter_eq,
        inter_eq_self_of_subset_left hIN_E, empty_union]
    rw [h1, h2, inter_assoc, inter_eq_self_of_subset_right subset_union_left,
      inter_assoc, inter_eq_self_of_subset_right subset_union_right]
    exact ⟨hIM, hIN, (union_subset_union hIM.subset hIN.subset).trans
      (inter_union_distrib_left X M.E N.E).symm.subset, inter_subset_right⟩
  rw [← (M.disjointSum N hd).closure_inter_ground X, disjointSum_ground_eq,
    ← hB.closure_eq_closure, ← M.closure_inter_ground X, ← N.closure_inter_ground X,
    ← hIM.closure_eq_closure, ← hIN.closure_eq_closure]
  ext e
  by_cases heM : e ∈ M.E
  · have heN : e ∉ N.E := hd.notMem_of_mem_left heM
    have heNcl : e ∉ N.closure IN := fun h ↦ heN (N.closure_subset_ground IN h)
    have heIN : e ∉ IN := fun h ↦ heN (hIN_E h)
    have hIMu : IM ⊆ M.E ∪ N.E := hIM_E.trans subset_union_left
    have hINu : IN ⊆ M.E ∪ N.E := hIN_E.trans subset_union_right
    have h1 : insert e (IM ∪ IN) ∩ M.E = insert e IM := by
      ext x; simp only [mem_inter_iff, mem_insert_iff, mem_union]
      constructor
      · rintro ⟨rfl | hx | hx, hxM⟩
        · exact Or.inl rfl
        · exact Or.inr hx
        · exact (hd.notMem_of_mem_left hxM (hIN_E hx)).elim
      · rintro (rfl | hx)
        · exact ⟨Or.inl rfl, heM⟩
        · exact ⟨Or.inr (Or.inl hx), hIM_E hx⟩
    have h2 : insert e (IM ∪ IN) ∩ N.E = IN := by
      ext x; simp only [mem_inter_iff, mem_insert_iff, mem_union]
      constructor
      · rintro ⟨rfl | hx | hx, hxN⟩
        · exact (heN hxN).elim
        · exact (hd.notMem_of_mem_left (hIM_E hx) hxN).elim
        · exact hx
      · exact fun hx ↦ ⟨Or.inr (Or.inr hx), hIN_E hx⟩
    rw [mem_union, hB.indep.mem_closure_iff', hIM.indep.mem_closure_iff',
      disjointSum_ground_eq, disjointSum_indep_iff, h1, h2]
    simp only [mem_union, heM, heNcl, heIN, hIN.indep, insert_subset_iff, union_subset_iff,
      hIMu, hINu]
    tauto
  · by_cases heN : e ∈ N.E
    · have heMcl : e ∉ M.closure IM := fun h ↦ heM (M.closure_subset_ground IM h)
      have heIM : e ∉ IM := fun h ↦ heM (hIM_E h)
      have hIMu : IM ⊆ M.E ∪ N.E := hIM_E.trans subset_union_left
      have hINu : IN ⊆ M.E ∪ N.E := hIN_E.trans subset_union_right
      have h1 : insert e (IM ∪ IN) ∩ M.E = IM := by
        ext x; simp only [mem_inter_iff, mem_insert_iff, mem_union]
        constructor
        · rintro ⟨rfl | hx | hx, hxM⟩
          · exact (heM hxM).elim
          · exact hx
          · exact (hd.notMem_of_mem_left hxM (hIN_E hx)).elim
        · exact fun hx ↦ ⟨Or.inr (Or.inl hx), hIM_E hx⟩
      have h2 : insert e (IM ∪ IN) ∩ N.E = insert e IN := by
        ext x; simp only [mem_inter_iff, mem_insert_iff, mem_union]
        constructor
        · rintro ⟨rfl | hx | hx, hxN⟩
          · exact Or.inl rfl
          · exact (hd.notMem_of_mem_left (hIM_E hx) hxN).elim
          · exact Or.inr hx
        · rintro (rfl | hx)
          · exact ⟨Or.inl rfl, heN⟩
          · exact ⟨Or.inr (Or.inr hx), hIN_E hx⟩
      rw [mem_union, hB.indep.mem_closure_iff', hIN.indep.mem_closure_iff',
        disjointSum_ground_eq, disjointSum_indep_iff, h1, h2]
      simp only [mem_union, heN, heMcl, heIM, hIM.indep, insert_subset_iff, union_subset_iff,
        hIMu, hINu]
      tauto
    · have he_both : e ∉ M.E ∪ N.E := by simp [heM, heN]
      exact iff_of_false (fun h ↦ he_both (by simpa [disjointSum_ground_eq] using
        (M.disjointSum N hd).closure_subset_ground _ h))
        (by rintro (h | h) <;> [exact heM (M.closure_subset_ground _ h);
          exact heN (N.closure_subset_ground _ h)])

end MapAux

/-! ### 2. Weak Order on Matroids -/

section WeakOrder

variable {α : Type*} {M M₁ M₂ M₃ : Matroid α} {I D C X : Set α}

/-- `M₁` precedes `M₂` in the *weak order* (`M₁ ⪯_w M₂`) if they share the same ground set and
every `M₁`-independent set is `M₂`-independent. Equivalently (on finite-rank or finitary
matroids), `M₁.E = M₂.E` and `M₁.eRk X ≤ M₂.eRk X` for all `X`. -/
def WeakOrder (M₁ M₂ : Matroid α) : Prop :=
  M₁.E = M₂.E ∧ ∀ ⦃I : Set α⦄, M₁.Indep I → M₂.Indep I

/-- Unfolding characterization of `Matroid.WeakOrder`. -/
lemma weakOrder_def :
    M₁.WeakOrder M₂ ↔ M₁.E = M₂.E ∧ ∀ ⦃I : Set α⦄, M₁.Indep I → M₂.Indep I :=
  Iff.rfl

/-- Ground sets of weak-order-comparable matroids coincide. -/
lemma WeakOrder.ground_eq (h : M₁.WeakOrder M₂) : M₁.E = M₂.E := h.1

/-- Independence is monotone upward along the weak order. -/
lemma WeakOrder.indep (h : M₁.WeakOrder M₂) (hI : M₁.Indep I) : M₂.Indep I := h.2 hI

/-- Reflexivity of `Matroid.WeakOrder`. -/
@[refl] lemma WeakOrder.refl (M : Matroid α) : M.WeakOrder M := ⟨rfl, fun _ h ↦ h⟩

/-- Antisymmetry of `Matroid.WeakOrder` on all matroids. -/
lemma WeakOrder.antisymm (h₁₂ : M₁.WeakOrder M₂) (h₂₁ : M₂.WeakOrder M₁) : M₁ = M₂ :=
  ext_indep h₁₂.ground_eq fun _ _ ↦ ⟨fun h ↦ h₁₂.indep h, fun h ↦ h₂₁.indep h⟩

/-- Transitivity of `Matroid.WeakOrder`. -/
@[trans] lemma WeakOrder.trans (h₁₂ : M₁.WeakOrder M₂) (h₂₃ : M₂.WeakOrder M₃) :
    M₁.WeakOrder M₃ :=
  ⟨h₁₂.1.trans h₂₃.1, fun _ hI ↦ h₂₃.2 (h₁₂.2 hI)⟩

/-- Extended subset rank is monotone upward along `WeakOrder`. -/
lemma WeakOrder.eRk_le (h : M₁.WeakOrder M₂) (X : Set α) : M₁.eRk X ≤ M₂.eRk X := by
  refine eRk_le_iff.mpr fun I hIX hI ↦ ?_
  exact (h.indep hI).encard_le_eRk_of_subset hIX

/-- Extended ambient rank is monotone upward along `WeakOrder`. -/
lemma WeakOrder.eRank_le (h : M₁.WeakOrder M₂) : M₁.eRank ≤ M₂.eRank := by
  rw [eRank_def, eRank_def, h.ground_eq]
  exact h.eRk_le M₂.E

/-- If `M₁.WeakOrder M₂` and `M₂` has finite rank, then `M₁` also has finite rank. -/
lemma WeakOrder.rankFinite (h : M₁.WeakOrder M₂) [RankFinite M₂] : RankFinite M₁ :=
  M₁.eRank_ne_top_iff.mp
    (ne_top_of_le_ne_top (M₂.eRank_ne_top_iff.mpr inferInstance) h.eRank_le)

/-- If `M₁.WeakOrder M₂` and `M₂` is finite, then `M₁` is also finite. -/
lemma WeakOrder.finite (h : M₁.WeakOrder M₂) [M₂.Finite] : M₁.Finite :=
  ⟨h.ground_eq ▸ M₂.ground_finite⟩

/-- Natural-number subset rank is monotone along `WeakOrder` on finite-rank subsets of `M₂`. -/
lemma WeakOrder.rk_le_of_isRkFinite (h : M₁.WeakOrder M₂) (hX : M₂.IsRkFinite X) :
    M₁.rk X ≤ M₂.rk X := by
  have h1 : M₁.IsRkFinite X :=
    eRk_lt_top_iff.mp ((h.eRk_le X).trans_lt (eRk_lt_top_iff.mpr hX))
  rw [← Nat.cast_le (α := ℕ∞), cast_rk_eq h1, cast_rk_eq hX]
  exact h.eRk_le X

/-- Natural-number subset rank is monotone along `WeakOrder` whenever `M₂` has finite rank. -/
lemma WeakOrder.rk_le (h : M₁.WeakOrder M₂) [RankFinite M₂] (X : Set α) : M₁.rk X ≤ M₂.rk X :=
  h.rk_le_of_isRkFinite (M₂.isRkFinite_set X)

/-- Natural-number ambient rank is monotone along `WeakOrder` whenever `M₂` has finite rank. -/
lemma WeakOrder.rank_le (h : M₁.WeakOrder M₂) [RankFinite M₂] : M₁.rank ≤ M₂.rank := by
  rw [← rk_ground, ← rk_ground, h.ground_eq]
  exact h.rk_le M₂.E

/-- Dependence is monotone downward along `WeakOrder`. -/
lemma WeakOrder.dep (h : M₁.WeakOrder M₂) (hD : M₂.Dep D) : M₁.Dep D :=
  ⟨fun hI ↦ hD.not_indep (h.indep hI), h.ground_eq ▸ hD.subset_ground⟩

/-- Every circuit of `M₂` contains a circuit of `M₁` when `M₁.WeakOrder M₂`. -/
lemma WeakOrder.isCircuit_subset (h : M₁.WeakOrder M₂) (hC : M₂.IsCircuit C) :
    ∃ C₀ ⊆ C, M₁.IsCircuit C₀ :=
  (dep_iff_superset_isCircuit'.mp (h.dep hC.dep)).1

/-- Loop sets shrink upward in the weak order: `M₂.loops ⊆ M₁.loops`. -/
lemma WeakOrder.loops_subset (h : M₁.WeakOrder M₂) : M₂.loops ⊆ M₁.loops := fun _ he ↦
  singleton_isCircuit.mp <| by
    obtain ⟨C₀, hC₀, hC⟩ := h.isCircuit_subset (singleton_isCircuit.mpr he)
    obtain rfl | rfl := subset_singleton_iff_eq.mp hC₀
    · exact (empty_not_isCircuit M₁ hC).elim
    · exact hC

/-- Unconditional circuit characterization of `Matroid.WeakOrder`:
`M₁.WeakOrder M₂` holds iff `M₁.E = M₂.E` and every `M₂`-circuit contains an `M₁`-circuit. -/
theorem weakOrder_iff_isCircuit :
    M₁.WeakOrder M₂ ↔ M₁.E = M₂.E ∧ ∀ C, M₂.IsCircuit C → ∃ C₀ ⊆ C, M₁.IsCircuit C₀ := by
  refine ⟨fun h ↦ ⟨h.ground_eq, fun C hC ↦ h.isCircuit_subset hC⟩, fun ⟨hE, hC⟩ ↦ ⟨hE, ?_⟩⟩
  intro I hI
  by_contra hnot
  obtain ⟨C, hCI, hC2⟩ := (dep_iff_superset_isCircuit'.mp ⟨hnot, hE ▸ hI.subset_ground⟩).1
  obtain ⟨C₀, hC₀C, hC₀⟩ := hC C hC2
  exact hC₀.not_indep (hI.subset (hC₀C.trans hCI))

/-- Rank characterization of `WeakOrder` when `M₂` is finitary. -/
theorem weakOrder_iff_eRk [Finitary M₂] :
    M₁.WeakOrder M₂ ↔ M₁.E = M₂.E ∧ ∀ X, M₁.eRk X ≤ M₂.eRk X := by
  refine ⟨fun h ↦ ⟨h.ground_eq, h.eRk_le⟩, fun ⟨hE, hrk⟩ ↦ ⟨hE, fun I hI ↦ ?_⟩⟩
  refine indep_of_forall_finite_subset_indep I fun J hJI hJfin ↦ ?_
  have h1 : J.encard ≤ M₂.eRk J := (hI.subset hJI).eRk_eq_encard ▸ hrk J
  exact (M₂.isRkFinite_of_finite hJfin).indep_of_encard_le_eRk h1

/-- Rank characterization of `WeakOrder` when `M₁` has finite rank (`Finitary M₂` not needed). -/
theorem weakOrder_iff_eRk_of_rankFinite [RankFinite M₁] :
    M₁.WeakOrder M₂ ↔ M₁.E = M₂.E ∧ ∀ X, M₁.eRk X ≤ M₂.eRk X := by
  refine ⟨fun h ↦ ⟨h.ground_eq, h.eRk_le⟩, fun ⟨hE, hrk⟩ ↦ ⟨hE, fun I hI ↦ ?_⟩⟩
  have h1 : I.encard ≤ M₂.eRk I := hI.eRk_eq_encard ▸ hrk I
  exact (M₂.isRkFinite_of_finite hI.finite).indep_of_encard_le_eRk h1

/-- Natural-number rank characterization of `WeakOrder` for finite-rank matroids. -/
theorem weakOrder_iff_rk [RankFinite M₁] [RankFinite M₂] :
    M₁.WeakOrder M₂ ↔ M₁.E = M₂.E ∧ ∀ X, M₁.rk X ≤ M₂.rk X := by
  rw [weakOrder_iff_eRk_of_rankFinite]
  refine and_congr_right fun _ ↦ forall_congr' fun X ↦ ?_
  rw [← cast_rk_eq (M₁.isRkFinite_set X), ← cast_rk_eq (M₂.isRkFinite_set X), Nat.cast_le]

/-- Equal-rank weak-order duality: if `M₁` has finite rank and `M₁.eRank = M₂.eRank`, then
`M₁.WeakOrder M₂` implies `M₁✶.WeakOrder M₂✶`. -/
lemma WeakOrder.dual_of_eRank_eq [RankFinite M₁] (h : M₁.WeakOrder M₂) (hr : M₁.eRank = M₂.eRank) :
    M₁✶.WeakOrder M₂✶ := by
  refine ⟨h.ground_eq, fun I hI ↦ ?_⟩
  rw [dual_indep_iff_exists']
  obtain ⟨hIE, B, hB, hdisj⟩ := dual_indep_iff_exists'.mp hI
  refine ⟨h.ground_eq ▸ hIE, B, ?_, hdisj⟩
  exact (h.indep hB.indep).isBase_of_eRk_ge hB.finite
    (by rw [(h.indep hB.indep).eRk_eq_encard, hB.encard_eq_eRank, hr])

/-- Equal-rank duality equivalence for `WeakOrder`: under equal finite rank,
`M₁✶.WeakOrder M₂✶ ↔ M₁.WeakOrder M₂`. -/
theorem weakOrder_dual_iff_of_eRank_eq [RankFinite M₁] (hr : M₁.eRank = M₂.eRank) :
    M₁✶.WeakOrder M₂✶ ↔ M₁.WeakOrder M₂ := by
  refine ⟨fun h ↦ ⟨h.ground_eq, fun I hI ↦ ?_⟩, fun h ↦ h.dual_of_eRank_eq hr⟩
  obtain ⟨B, hB, hIB⟩ := hI.exists_isBase_superset
  have hB1 : M₁✶.Indep (M₁.E \ B) := hB.compl_isBase_dual.indep
  have hB2 : M₂✶.Indep (M₁.E \ B) := h.indep hB1
  obtain ⟨-, B₂, hB₂, hdisj⟩ := dual_indep_iff_exists'.mp hB2
  have hB₂sub : B₂ ⊆ B := fun x hx ↦ by_contra fun hxB ↦
    (hdisj.notMem_of_mem_right hx) ⟨h.ground_eq ▸ hB₂.subset_ground hx, hxB⟩
  have hcard : B.encard ≤ B₂.encard := by
    rw [hB.encard_eq_eRank, hB₂.encard_eq_eRank, hr]
  obtain rfl : B₂ = B := hB.finite.eq_of_subset_of_encard_le' hB₂sub hcard
  exact hB₂.indep.subset hIB

/-- Natural-number equal-rank duality equivalence for `WeakOrder` on finite-rank matroids. -/
theorem weakOrder_dual_iff_of_rank_eq [RankFinite M₁] [RankFinite M₂]
    (hr : M₁.rank = M₂.rank) : M₁✶.WeakOrder M₂✶ ↔ M₁.WeakOrder M₂ :=
  weakOrder_dual_iff_of_eRank_eq <| by rw [← M₁.cast_rank_eq, ← M₂.cast_rank_eq, hr]

end WeakOrder

/-! ### 3. Strong Order on Matroids -/

section StrongOrder

variable {α : Type*} {M M₁ M₂ M₃ : Matroid α} {F C X Y : Set α}

/-- `M₁` precedes `M₂` in Higgs's *strong order* (`M₁ ⪯_s M₂`) if they share the same ground set
and every `M₁`-flat is an `M₂`-flat. Equivalently, `M₁.E = M₂.E` and `M₂.closure X ⊆ M₁.closure X`
for all `X`, or every `M₂`-circuit is a union of `M₁`-circuits, or `M₂✶.StrongOrder M₁✶`, or (on
finite-rank matroids) `M₁.rk Y - M₁.rk X ≤ M₂.rk Y - M₂.rk X` for all `X ⊆ Y`. -/
def StrongOrder (M₁ M₂ : Matroid α) : Prop :=
  M₁.E = M₂.E ∧ ∀ ⦃F : Set α⦄, M₁.IsFlat F → M₂.IsFlat F

/-- Unfolding characterization of `Matroid.StrongOrder`. -/
lemma strongOrder_def :
    M₁.StrongOrder M₂ ↔ M₁.E = M₂.E ∧ ∀ ⦃F : Set α⦄, M₁.IsFlat F → M₂.IsFlat F :=
  Iff.rfl

/-- Ground sets of strong-order-comparable matroids coincide. -/
lemma StrongOrder.ground_eq (h : M₁.StrongOrder M₂) : M₁.E = M₂.E := h.1

/-- Flats are preserved upward along the strong order. -/
lemma StrongOrder.isFlat (h : M₁.StrongOrder M₂) (hF : M₁.IsFlat F) : M₂.IsFlat F := h.2 hF

/-- Reflexivity of `Matroid.StrongOrder`. -/
@[refl] lemma StrongOrder.refl (M : Matroid α) : M.StrongOrder M := ⟨rfl, fun _ h ↦ h⟩

/-- Transitivity of `Matroid.StrongOrder`. -/
@[trans] lemma StrongOrder.trans (h₁₂ : M₁.StrongOrder M₂) (h₂₃ : M₂.StrongOrder M₃) :
    M₁.StrongOrder M₃ :=
  ⟨h₁₂.1.trans h₂₃.1, fun _ hF ↦ h₂₃.2 (h₁₂.2 hF)⟩

/-- Closures shrink upward along the strong order: `M₂.closure X ⊆ M₁.closure X`. -/
lemma StrongOrder.closure_subset (h : M₁.StrongOrder M₂) (X : Set α) :
    M₂.closure X ⊆ M₁.closure X := by
  rw [← M₂.closure_inter_ground X, ← h.ground_eq]
  have hF2 : M₂.IsFlat (M₁.closure X) := h.isFlat (M₁.isFlat_closure X)
  calc M₂.closure (X ∩ M₁.E)
      ⊆ M₂.closure (M₁.closure X) :=
        M₂.closure_mono ((M₁.subset_closure (X ∩ M₁.E) inter_subset_right).trans_eq
          (M₁.closure_inter_ground X))
    _ = M₁.closure X := hF2.closure

/-- Antisymmetry of `Matroid.StrongOrder` on all matroids. -/
lemma StrongOrder.antisymm (h₁₂ : M₁.StrongOrder M₂) (h₂₁ : M₂.StrongOrder M₁) : M₁ = M₂ :=
  ext_closure fun X ↦ (h₂₁.closure_subset X).antisymm (h₁₂.closure_subset X)

/-- Unconditional closure characterization of `Matroid.StrongOrder`:
`M₁.StrongOrder M₂` holds iff `M₁.E = M₂.E` and `M₂.closure X ⊆ M₁.closure X` for all `X`. -/
theorem strongOrder_iff_closure :
    M₁.StrongOrder M₂ ↔ M₁.E = M₂.E ∧ ∀ X, M₂.closure X ⊆ M₁.closure X := by
  refine ⟨fun h ↦ ⟨h.ground_eq, h.closure_subset⟩, fun ⟨hE, hcl⟩ ↦ ⟨hE, fun F hF ↦ ?_⟩⟩
  rw [isFlat_iff_closure_eq]
  exact ((hcl F).trans hF.closure.subset).antisymm (M₂.subset_closure F (hE ▸ hF.subset_ground))

/-- Unconditional pointwise circuit-union characterization of `Matroid.StrongOrder`:
`M₁.StrongOrder M₂` holds iff `M₁.E = M₂.E` and every element of every `M₂`-circuit `C`
belongs to an `M₁`-circuit contained in `C`. -/
theorem strongOrder_iff_isCircuit :
    M₁.StrongOrder M₂ ↔
      M₁.E = M₂.E ∧ ∀ C, M₂.IsCircuit C → ∀ e ∈ C, ∃ C₀ ⊆ C, M₁.IsCircuit C₀ ∧ e ∈ C₀ := by
  rw [strongOrder_iff_closure]
  refine and_congr_right fun hE ↦ ⟨fun hcl C hC e heC ↦ ?_, fun hcirc X e hecl ↦ ?_⟩
  · have he2 : e ∈ M₂.closure (C \ {e}) := hC.mem_closure_sdiff_singleton_of_mem heC
    have h1 : e ∈ M₁.closure (C \ {e}) := hcl (C \ {e}) he2
    obtain ⟨C₀, hC₀sub, hC₀, heC₀⟩ := exists_isCircuit_of_mem_closure h1 (fun h ↦ h.2 rfl)
    exact ⟨C₀, hC₀sub.trans (by simp [heC]), hC₀, heC₀⟩
  · by_cases heX : e ∈ X ∩ M₁.E
    · exact M₁.closure_inter_ground X ▸ M₁.subset_closure (X ∩ M₁.E) inter_subset_right heX
    · obtain ⟨I, hI⟩ := M₂.exists_isBasis (X ∩ M₁.E)
      have hIcl : e ∈ M₂.closure I := by
        rwa [hI.closure_eq_closure, hE, M₂.closure_inter_ground]
      have heI : e ∉ I := fun h ↦ heX (hI.subset h)
      have hfund : M₂.IsCircuit (M₂.fundCircuit e I) := hI.indep.fundCircuit_isCircuit hIcl heI
      obtain ⟨C₀, hC₀sub, hC₀, heC₀⟩ := hcirc _ hfund e (M₂.mem_fundCircuit e I)
      have hsub : C₀ \ {e} ⊆ X ∩ M₁.E := fun x ⟨hx1, hx2⟩ ↦
        hI.subset ((hC₀sub.trans (M₂.fundCircuit_subset_insert e I) hx1).resolve_left hx2)
      have hmem : e ∈ M₁.closure (C₀ \ {e}) := hC₀.mem_closure_sdiff_singleton_of_mem heC₀
      exact M₁.closure_inter_ground X ▸ M₁.closure_mono hsub hmem

/-- Unconditional `⋃₀`-union circuit characterization of `Matroid.StrongOrder`. -/
theorem strongOrder_iff_exists_sUnion_isCircuit :
    M₁.StrongOrder M₂ ↔
      M₁.E = M₂.E ∧ ∀ C, M₂.IsCircuit C → ∃ Cs : Set (Set α), (∀ C₀ ∈ Cs, M₁.IsCircuit C₀) ∧
        C = ⋃₀ Cs := by
  rw [strongOrder_iff_isCircuit]
  refine and_congr_right fun _ ↦ ⟨fun h C hC ↦ ?_, fun h C hC e heC ↦ ?_⟩
  · refine ⟨{C₀ | M₁.IsCircuit C₀ ∧ C₀ ⊆ C}, fun _ h0 ↦ h0.1, Subset.antisymm (fun e he ↦ ?_)
      (sUnion_subset fun _ h0 ↦ h0.2)⟩
    obtain ⟨C₀, hC₀sub, hC₀, heC₀⟩ := h C hC e he
    exact ⟨C₀, ⟨hC₀, hC₀sub⟩, heC₀⟩
  · obtain ⟨Cs, hCs, rfl⟩ := h C hC
    obtain ⟨C₀, hC₀Cs, heC₀⟩ := mem_sUnion.mp heC
    exact ⟨C₀, subset_sUnion_of_mem hC₀Cs, hCs C₀ hC₀Cs, heC₀⟩

/-- Every circuit of `M₂` is a union of circuits of `M₁` when `M₁.StrongOrder M₂`. -/
lemma StrongOrder.isCircuit_eq_sUnion (h : M₁.StrongOrder M₂) (hC : M₂.IsCircuit C) :
    ∃ Cs : Set (Set α), (∀ C₀ ∈ Cs, M₁.IsCircuit C₀) ∧ C = ⋃₀ Cs :=
  (strongOrder_iff_exists_sUnion_isCircuit.mp h).2 C hC

/-- Unconditional strong-order duality: `M₂✶.StrongOrder M₁✶ ↔ M₁.StrongOrder M₂`. -/
theorem strongOrder_dual_iff : M₂✶.StrongOrder M₁✶ ↔ M₁.StrongOrder M₂ := by
  have forward : ∀ {A B : Matroid α}, A.StrongOrder B → B✶.StrongOrder A✶ := by
    intro A B h
    refine ⟨h.ground_eq.symm, fun F hF ↦ ?_⟩
    rw [isFlat_iff_compl_isCyclic_dual, dual_dual, dual_ground] at hF ⊢
    rw [h.ground_eq]
    refine ⟨hF.1, isCyclic_iff_subset_cyclicCore.mpr
      ⟨h.ground_eq ▸ hF.2.subset_ground, fun e he ↦ ?_⟩⟩
    have he' := hF.2.cyclicCore_eq.symm ▸ he
    obtain ⟨C, hC, hCsub, heC⟩ := mem_cyclicCore_iff.mp he'
    obtain ⟨C₀, hC₀sub, hC₀, heC₀⟩ := (strongOrder_iff_isCircuit.mp h).2 C hC e heC
    exact mem_cyclicCore_iff.mpr ⟨C₀, hC₀, hC₀sub.trans hCsub, heC₀⟩
  refine ⟨fun h ↦ ?_, forward⟩
  simpa only [dual_dual] using forward h

/-- Duality reverses `Matroid.StrongOrder`: `M₁.StrongOrder M₂ → M₂✶.StrongOrder M₁✶`. -/
lemma StrongOrder.dual (h : M₁.StrongOrder M₂) : M₂✶.StrongOrder M₁✶ :=
  strongOrder_dual_iff.mpr h

/-- Strong order implies weak order unconditionally on all matroids. -/
lemma StrongOrder.weakOrder (h : M₁.StrongOrder M₂) : M₁.WeakOrder M₂ := by
  refine weakOrder_iff_isCircuit.mpr ⟨h.ground_eq, fun C hC ↦ ?_⟩
  obtain ⟨e, heC⟩ := hC.nonempty
  obtain ⟨C₀, hC₀sub, hC₀, -⟩ := (strongOrder_iff_isCircuit.mp h).2 C hC e heC
  exact ⟨C₀, hC₀sub, hC₀⟩

/-- Natural-number rank-difference monotonicity on finite-rank subsets for `StrongOrder`. -/
lemma StrongOrder.rk_add_le_rk_add_of_isRkFinite (h : M₁.StrongOrder M₂) (hY : M₂.IsRkFinite Y)
    (hXY : X ⊆ Y) : M₁.rk Y + M₂.rk X ≤ M₁.rk X + M₂.rk Y := by
  classical
  have hY1 : M₁.IsRkFinite Y :=
    eRk_lt_top_iff.mp ((h.weakOrder.eRk_le Y).trans_lt (eRk_lt_top_iff.mpr hY))
  set X' := X ∩ M₂.E
  set Y' := Y ∩ M₂.E
  have hXY' : X' ⊆ Y' := inter_subset_inter_left M₂.E hXY
  obtain ⟨I, hI⟩ := M₂.exists_isBasis X'
  obtain ⟨J, hJ, hIJ⟩ := hI.indep.subset_isBasis_of_subset (hI.subset.trans hXY')
  have hJfin : J.Finite := hY.inter_ground.finite_of_indep_subset hJ.indep hJ.subset
  have hIfin : I.Finite := hJfin.subset hIJ
  have hrkX2 : M₂.rk X = I.ncard := by rw [← M₂.rk_inter_ground X, hI.rk_eq_ncard]
  have hrkY2 : M₂.rk Y = J.ncard := by rw [← M₂.rk_inter_ground Y, hJ.rk_eq_ncard]
  have hcard : I.ncard + (J \ I).ncard = J.ncard := by
    rw [← ncard_union_eq disjoint_sdiff_right hIfin hJfin.sdiff, union_sdiff_cancel hIJ]
  have hcl : Y' ⊆ M₁.closure (X' ∪ (J \ I)) := by
    have hclJ : Y' ⊆ M₂.closure J := hJ.subset_closure
    have hJsub : J ⊆ X' ∪ (J \ I) := fun x hx ↦
      if hxI : x ∈ I then Or.inl (hI.subset hxI) else Or.inr ⟨hx, hxI⟩
    exact hclJ.trans ((h.closure_subset J).trans (M₁.closure_mono hJsub))
  have hle1 : M₁.rk Y' ≤ M₁.rk (X' ∪ (J \ I)) := by
    rw [← M₁.rk_closure_eq (X' ∪ (J \ I))]
    exact rk_mono_of_isRkFinite (((hY1.subset (inter_subset_left.trans hXY)).union
      (M₁.isRkFinite_of_finite hJfin.sdiff)).closure) hcl
  have hsubmod : M₁.rk (X' ∪ (J \ I)) ≤ M₁.rk X' + M₁.rk (J \ I) := by
    have hs := rk_inter_add_rk_union_le (X := X') (Y := J \ I)
      (hY1.subset (inter_subset_left.trans hXY)) (M₁.isRkFinite_of_finite hJfin.sdiff)
    omega
  have hrkdiff : M₁.rk (J \ I) ≤ (J \ I).ncard := rk_le_ncard hJfin.sdiff
  have hrkX1 : M₁.rk X' = M₁.rk X := by dsimp [X']; rw [← h.ground_eq, M₁.rk_inter_ground]
  have hrkY1 : M₁.rk Y' = M₁.rk Y := by dsimp [Y']; rw [← h.ground_eq, M₁.rk_inter_ground]
  omega

/-- Unconditional `ℕ∞` subtraction-free rank-difference inequality for `StrongOrder`:
for `X ⊆ Y`, `M₁.eRk Y + M₂.eRk X ≤ M₁.eRk X + M₂.eRk Y`. -/
lemma StrongOrder.eRk_add_le_eRk_add (h : M₁.StrongOrder M₂) (hXY : X ⊆ Y) :
    M₁.eRk Y + M₂.eRk X ≤ M₁.eRk X + M₂.eRk Y := by
  by_cases hY : M₂.IsRkFinite Y
  · have hY1 : M₁.IsRkFinite Y :=
      eRk_lt_top_iff.mp ((h.weakOrder.eRk_le Y).trans_lt (eRk_lt_top_iff.mpr hY))
    rw [← cast_rk_eq hY1, ← cast_rk_eq (hY.subset hXY),
      ← cast_rk_eq (hY1.subset hXY), ← cast_rk_eq hY,
      ← Nat.cast_add, ← Nat.cast_add, Nat.cast_le]
    exact h.rk_add_le_rk_add_of_isRkFinite hY hXY
  · have htop : M₂.eRk Y = ⊤ := eRk_eq_top_iff.mpr hY
    simp [htop]

/-- Subtraction rank-difference inequality for `StrongOrder` in finite-rank matroids. -/
lemma StrongOrder.rk_sub_le [RankFinite M₁] [RankFinite M₂] (h : M₁.StrongOrder M₂)
    (hXY : X ⊆ Y) : M₁.rk Y - M₁.rk X ≤ M₂.rk Y - M₂.rk X := by
  have h1 := h.rk_add_le_rk_add_of_isRkFinite (M₂.isRkFinite_set Y) hXY
  have hm1 : M₁.rk X ≤ M₁.rk Y := M₁.rk_mono hXY
  have hm2 : M₂.rk X ≤ M₂.rk Y := M₂.rk_mono hXY
  omega

/-- Subtraction-free rank-difference characterization of `StrongOrder` for finite-rank matroids. -/
theorem strongOrder_iff_rk_add [RankFinite M₁] [RankFinite M₂] :
    M₁.StrongOrder M₂ ↔
      M₁.E = M₂.E ∧ ∀ ⦃X Y : Set α⦄, X ⊆ Y → M₁.rk Y + M₂.rk X ≤ M₁.rk X + M₂.rk Y := by
  refine ⟨fun h ↦ ⟨h.ground_eq, fun X Y hXY ↦
      h.rk_add_le_rk_add_of_isRkFinite (M₂.isRkFinite_set Y) hXY⟩, fun ⟨hE, hle⟩ ↦ ?_⟩
  refine strongOrder_iff_closure.mpr ⟨hE, fun X e hecl ↦ ?_⟩
  have heE2 : e ∈ M₂.E := M₂.closure_subset_ground X hecl
  have heE1 : e ∈ M₁.E := hE ▸ heE2
  have h2eq : M₂.rk (insert e X) = M₂.rk X :=
    (M₂.mem_closure_iff_rk_insert_eq (M₂.isRkFinite_set X) heE2).mp hecl
  have hadd := hle (subset_insert e X)
  rw [h2eq] at hadd
  have h1eq : M₁.rk (insert e X) = M₁.rk X :=
    le_antisymm (by omega) (M₁.rk_mono (subset_insert e X))
  exact (M₁.mem_closure_iff_rk_insert_eq (M₁.isRkFinite_set X) heE1).mpr h1eq

/-- Rank-difference characterization of `StrongOrder` for finite-rank matroids. -/
theorem strongOrder_iff_rk_sub [RankFinite M₁] [RankFinite M₂] :
    M₁.StrongOrder M₂ ↔
      M₁.E = M₂.E ∧ ∀ ⦃X Y : Set α⦄, X ⊆ Y → M₁.rk Y - M₁.rk X ≤ M₂.rk Y - M₂.rk X := by
  rw [strongOrder_iff_rk_add]
  refine and_congr_right fun _ ↦ forall₃_congr fun X Y hXY ↦ ?_
  have hm1 : M₁.rk X ≤ M₁.rk Y := M₁.rk_mono hXY
  have hm2 : M₂.rk X ≤ M₂.rk Y := M₂.rk_mono hXY
  omega

/-- Equal-rank collapse for `StrongOrder`: if `M₁` has finite rank and `M₁.eRank = M₂.eRank`, then
`M₁.StrongOrder M₂` forces `M₁ = M₂`. -/
lemma StrongOrder.eq_of_eRank_eq [RankFinite M₁] (h : M₁.StrongOrder M₂)
    (hr : M₁.eRank = M₂.eRank) : M₁ = M₂ := by
  refine h.weakOrder.antisymm ⟨h.ground_eq.symm, fun I hI ↦ ?_⟩
  have hRF2 : RankFinite M₂ := M₂.eRank_ne_top_iff.mp (hr ▸ M₁.eRank_ne_top_iff.mpr inferInstance)
  have hIfin : I.Finite := hI.finite
  have hadd := h.rk_add_le_rk_add_of_isRkFinite (@isRkFinite_set α M₂ hRF2 M₁.E)
    (h.ground_eq ▸ hI.subset_ground)
  have hr12 : M₁.rank = M₂.rank := by rw [rank_def, rank_def, hr]
  rw [rk_ground] at hadd
  have h2E : M₂.rk M₁.E = M₂.rank := by rw [h.ground_eq, rk_ground]
  rw [h2E, ← hr12] at hadd
  have hle : M₂.rk I ≤ M₁.rk I := by omega
  have henc : I.encard ≤ M₁.eRk I := by
    rw [← Nat.cast_le (α := ℕ∞), cast_rk_eq (M₂.isRkFinite_of_finite hIfin),
      cast_rk_eq (M₁.isRkFinite_of_finite hIfin)] at hle
    rw [← hIfin.cast_ncard_eq, ← hI.rk_eq_ncard, cast_rk_eq (M₂.isRkFinite_of_finite hIfin)]
    exact hle
  exact (M₁.isRkFinite_of_finite hIfin).indep_of_encard_le_eRk henc

/-- Equal-rank equivalence for `StrongOrder`: when `M₁` has finite rank and `M₁.eRank = M₂.eRank`,
`M₁.StrongOrder M₂ ↔ M₁ = M₂`. -/
theorem strongOrder_iff_eq_of_eRank_eq [RankFinite M₁] (hr : M₁.eRank = M₂.eRank) :
    M₁.StrongOrder M₂ ↔ M₁ = M₂ :=
  ⟨fun h ↦ h.eq_of_eRank_eq hr, fun h ↦ h ▸ StrongOrder.refl M₁⟩

/-- Natural-number equal-rank equivalence for `StrongOrder` on finite-rank matroids. -/
theorem strongOrder_iff_eq_of_rank_eq [RankFinite M₁] [RankFinite M₂]
    (hr : M₁.rank = M₂.rank) : M₁.StrongOrder M₂ ↔ M₁ = M₂ :=
  strongOrder_iff_eq_of_eRank_eq <| by rw [← M₁.cast_rank_eq, ← M₂.cast_rank_eq, hr]

end StrongOrder

/-! ### 4. Functoriality, Structural Operations, and Uniform Comparisons -/

section Operations

variable {α β : Type*} {M M₁ M₂ N₁ N₂ : Matroid α} {R D C E : Set α} {k k₁ k₂ : ℕ}

/-- `WeakOrder` is preserved by restricting both matroids to the same set `R`. -/
lemma WeakOrder.restrict (h : M₁.WeakOrder M₂) (R : Set α) :
    (M₁ ↾ R).WeakOrder (M₂ ↾ R) :=
  ⟨rfl, fun _ hI ↦ ⟨h.indep hI.1, hI.2⟩⟩

/-- `WeakOrder` is preserved by deleting the same set `D` from both matroids. -/
lemma WeakOrder.delete (h : M₁.WeakOrder M₂) (D : Set α) :
    (M₁ ＼ D).WeakOrder (M₂ ＼ D) :=
  ⟨by rw [delete_ground, delete_ground, h.ground_eq], fun I hI ↦ by
    rw [delete_indep_iff] at hI ⊢
    exact ⟨h.indep hI.1, hI.2⟩⟩

/-- `WeakOrder` is preserved by contracting a finite-rank set `C` of equal rank in `M₁` and `M₂`. -/
lemma WeakOrder.contract_of_eRk_eq (h : M₁.WeakOrder M₂) (hC : M₁.IsRkFinite C)
    (heq : M₁.eRk C = M₂.eRk C) : (M₁ ／ C).WeakOrder (M₂ ／ C) := by
  refine ⟨by rw [contract_ground, contract_ground, h.ground_eq], fun I hI ↦ ?_⟩
  obtain ⟨IC, hIC⟩ := M₁.exists_isBasis' C
  have hIC2 : M₂.IsBasis' IC C := by
    have h2fin : M₂.IsRkFinite C := eRk_lt_top_iff.mp (heq ▸ hC.eRk_lt_top)
    exact (h.indep hIC.indep).isBasis'_of_eRk_ge (hC.finite_of_isBasis' hIC) hIC.subset
      (by rw [(h.indep hIC.indep).eRk_eq_encard, ← heq, hIC.encard_eq_eRk])
  have h1 := hIC.contract_indep_iff.mp hI
  exact hIC2.contract_indep_iff.mpr ⟨h.indep h1.1, h1.2⟩

/-- `WeakOrder` is preserved by `Matroid.disjointSum`. -/
lemma WeakOrder.disjointSum (hM : M₁.WeakOrder M₂) (hN : N₁.WeakOrder N₂)
    (hd₁ : Disjoint M₁.E N₁.E) (hd₂ : Disjoint M₂.E N₂.E) :
    (M₁.disjointSum N₁ hd₁).WeakOrder (M₂.disjointSum N₂ hd₂) := by
  refine ⟨by simp [hM.ground_eq, hN.ground_eq], fun I hI ↦ ?_⟩
  rw [disjointSum_indep_iff] at hI ⊢
  rw [← hM.ground_eq, ← hN.ground_eq]
  exact ⟨hM.indep hI.1, hN.indep hI.2.1, hI.2.2⟩

/-- `StrongOrder` is preserved by restricting both matroids to the same set `R`. -/
lemma StrongOrder.restrict (h : M₁.StrongOrder M₂) (R : Set α) :
    (M₁ ↾ R).StrongOrder (M₂ ↾ R) := by
  refine strongOrder_iff_closure.mpr ⟨rfl, fun X ↦ ?_⟩
  rw [restrict_closure_eq', restrict_closure_eq', h.ground_eq]
  exact union_subset_union_left _ (inter_subset_inter_left R (h.closure_subset (X ∩ R)))

/-- `StrongOrder` is preserved by deleting the same set `D` from both matroids. -/
lemma StrongOrder.delete (h : M₁.StrongOrder M₂) (D : Set α) :
    (M₁ ＼ D).StrongOrder (M₂ ＼ D) := by
  rw [delete_eq_restrict, delete_eq_restrict, h.ground_eq]
  exact h.restrict (M₂.E \ D)

/-- `StrongOrder` is preserved unconditionally by contracting any set `C`. -/
lemma StrongOrder.contract (h : M₁.StrongOrder M₂) (C : Set α) :
    (M₁ ／ C).StrongOrder (M₂ ／ C) := by
  rw [← dual_delete_dual M₁, ← dual_delete_dual M₂, strongOrder_dual_iff]
  exact h.dual.delete C

/-- `StrongOrder` is preserved by `Matroid.disjointSum`. -/
lemma StrongOrder.disjointSum (hM : M₁.StrongOrder M₂) (hN : N₁.StrongOrder N₂)
    (hd₁ : Disjoint M₁.E N₁.E) (hd₂ : Disjoint M₂.E N₂.E) :
    (M₁.disjointSum N₁ hd₁).StrongOrder (M₂.disjointSum N₂ hd₂) := by
  refine strongOrder_iff_closure.mpr ⟨by simp [hM.ground_eq, hN.ground_eq], fun X ↦ ?_⟩
  rw [disjointSum_closure_eq, disjointSum_closure_eq]
  exact union_subset_union (hM.closure_subset _) (hN.closure_subset _)

/-- `WeakOrder` pushes forward along `Matroid.map` when `M₁` and `M₂` share ground set. -/
lemma WeakOrder.map (h : M₁.WeakOrder M₂) (f : α → β) (hf : InjOn f M₁.E) :
    (M₁.map f hf).WeakOrder (M₂.map f (h.ground_eq ▸ hf)) := by
  refine ⟨by rw [map_ground, map_ground, h.ground_eq], fun I hI ↦ ?_⟩
  obtain ⟨I₀, hI₀, rfl⟩ := map_indep_iff.mp hI
  exact map_indep_iff.mpr ⟨I₀, h.indep hI₀, rfl⟩

/-- `WeakOrder` is preserved and reflected by `Matroid.map` injective on `M₁.E ∪ M₂.E`. -/
theorem map_weakOrder_iff {f : α → β} (hf : InjOn f (M₁.E ∪ M₂.E)) :
    (M₁.map f (hf.mono subset_union_left)).WeakOrder (M₂.map f (hf.mono subset_union_right)) ↔
      M₁.WeakOrder M₂ := by
  refine ⟨fun ⟨hE, hind⟩ ↦ ?_, fun h ↦ h.map f (hf.mono subset_union_left)⟩
  have hground : M₁.E = M₂.E := (hf.image_eq_image_iff subset_union_left subset_union_right).mp hE
  refine ⟨hground, fun I hI ↦ ?_⟩
  obtain ⟨J, hJ, hIJ⟩ := map_indep_iff.mp (hind (hI.map f (hf.mono subset_union_left)))
  rw [(hf.mono subset_union_left).image_eq_image_iff hI.subset_ground
    (hground ▸ hJ.subset_ground)] at hIJ
  exact hIJ ▸ hJ

/-- `WeakOrder` is preserved and reflected by `Matroid.mapEmbedding`. -/
@[simp] theorem mapEmbedding_weakOrder_iff (f : α ↪ β) :
    (M₁.mapEmbedding f).WeakOrder (M₂.mapEmbedding f) ↔ M₁.WeakOrder M₂ :=
  map_weakOrder_iff f.injective.injOn

/-- `WeakOrder` is preserved and reflected by `Matroid.mapEquiv`. -/
@[simp] theorem mapEquiv_weakOrder_iff (e : α ≃ β) :
    (M₁.mapEquiv e).WeakOrder (M₂.mapEquiv e) ↔ M₁.WeakOrder M₂ :=
  mapEmbedding_weakOrder_iff e.toEmbedding

/-- `StrongOrder` pushes forward along `Matroid.map` when `M₁` and `M₂` share ground set. -/
lemma StrongOrder.map (h : M₁.StrongOrder M₂) (f : α → β) (hf : InjOn f M₁.E) :
    (M₁.map f hf).StrongOrder (M₂.map f (h.ground_eq ▸ hf)) := by
  refine ⟨by rw [map_ground, map_ground, h.ground_eq], fun F hF ↦ ?_⟩
  obtain ⟨F₀, hF₀, rfl⟩ := map_isFlat_iff.mp hF
  exact map_isFlat_iff.mpr ⟨F₀, h.isFlat hF₀, rfl⟩

/-- `StrongOrder` is preserved and reflected by `Matroid.map` injective on `M₁.E ∪ M₂.E`. -/
theorem map_strongOrder_iff {f : α → β} (hf : InjOn f (M₁.E ∪ M₂.E)) :
    (M₁.map f (hf.mono subset_union_left)).StrongOrder
      (M₂.map f (hf.mono subset_union_right)) ↔ M₁.StrongOrder M₂ := by
  refine ⟨fun ⟨hE, hflat⟩ ↦ ?_, fun h ↦ h.map f (hf.mono subset_union_left)⟩
  have hground : M₁.E = M₂.E := (hf.image_eq_image_iff subset_union_left subset_union_right).mp hE
  refine ⟨hground, fun F hF ↦ ?_⟩
  have hF2 : (M₂.map f (hf.mono subset_union_right)).IsFlat (f '' F) :=
    hflat (hF.map f (hf.mono subset_union_left))
  rwa [map_image_isFlat_iff (hground ▸ hF.subset_ground)] at hF2

/-- `StrongOrder` is preserved and reflected by `Matroid.mapEmbedding`. -/
@[simp] theorem mapEmbedding_strongOrder_iff (f : α ↪ β) :
    (M₁.mapEmbedding f).StrongOrder (M₂.mapEmbedding f) ↔ M₁.StrongOrder M₂ :=
  map_strongOrder_iff f.injective.injOn

/-- `StrongOrder` is preserved and reflected by `Matroid.mapEquiv`. -/
@[simp] theorem mapEquiv_strongOrder_iff (e : α ≃ β) :
    (M₁.mapEquiv e).StrongOrder (M₂.mapEquiv e) ↔ M₁.StrongOrder M₂ :=
  mapEmbedding_strongOrder_iff e.toEmbedding

/-- `loopyOn M.E` is the bottom element for `WeakOrder` among matroids on `M.E`. -/
@[simp] lemma loopyOn_weakOrder (M : Matroid α) : (loopyOn M.E).WeakOrder M :=
  ⟨rfl, fun _ hI ↦ by rw [loopyOn_indep_iff.mp hI]; exact M.empty_indep⟩

/-- `loopyOn M.E` is the bottom element for `StrongOrder` among matroids on `M.E`. -/
@[simp] lemma loopyOn_strongOrder (M : Matroid α) : (loopyOn M.E).StrongOrder M :=
  strongOrder_iff_closure.mpr ⟨rfl, fun _ ↦ by
    rw [loopyOn_closure_eq]; exact M.closure_subset_ground _⟩

/-- `freeOn M.E` is the top element for `WeakOrder` among matroids on `M.E`. -/
@[simp] lemma weakOrder_freeOn (M : Matroid α) : M.WeakOrder (freeOn M.E) :=
  ⟨rfl, fun _ hI ↦ freeOn_indep hI.subset_ground⟩

/-- `freeOn M.E` is the top element for `StrongOrder` among matroids on `M.E`. -/
@[simp] lemma strongOrder_freeOn (M : Matroid α) : M.StrongOrder (freeOn M.E) :=
  strongOrder_iff_closure.mpr ⟨rfl, fun X ↦ by
    rw [freeOn_closure_eq]
    exact (M.subset_closure (X ∩ M.E) inter_subset_right).trans_eq (M.closure_inter_ground X)⟩

/-- Characterization of `WeakOrder` between uniform matroids on the same ground set `E`. -/
theorem unifOn_weakOrder_iff (E : Set α) (k₁ k₂ : ℕ) :
    (unifOn E k₁).WeakOrder (unifOn E k₂) ↔ k₁ ≤ k₂ ∨ E.encard ≤ k₂ := by
  constructor
  · intro h
    by_contra hnot
    rw [not_or, not_le, not_le] at hnot
    have hle : ((k₂ + 1 : ℕ) : ℕ∞) ≤ E.encard := Order.add_one_le_of_lt hnot.2
    obtain ⟨I, hIE, hIcard⟩ := exists_subset_encard_eq hle
    have hk12 : ((k₂ + 1 : ℕ) : ℕ∞) ≤ k₁ := by exact_mod_cast hnot.1
    have hI1 : (unifOn E k₁).Indep I := unifOn_indep_iff.mpr ⟨hIE, hIcard.trans_le hk12⟩
    have hI2 := (unifOn_indep_iff.mp (h.indep hI1)).2
    rw [hIcard] at hI2
    exact absurd (Nat.cast_le.mp hI2) (by omega)
  · rintro (hle | hfree)
    · refine ⟨rfl, fun I hI ↦ ⟨hI.1, hI.2.trans (Nat.cast_le.mpr hle)⟩⟩
    · rw [unifOn_eq_freeOn hfree]
      exact weakOrder_freeOn (unifOn E k₁)

/-- Characterization of `StrongOrder` between uniform matroids on the same ground set `E`. -/
theorem unifOn_strongOrder_iff (E : Set α) (k₁ k₂ : ℕ) :
    (unifOn E k₁).StrongOrder (unifOn E k₂) ↔ k₁ ≤ k₂ ∨ E.encard ≤ k₂ := by
  refine ⟨fun h ↦ (unifOn_weakOrder_iff E k₁ k₂).mp h.weakOrder, fun h ↦ ?_⟩
  rcases h with hle | hfree
  · refine strongOrder_iff_closure.mpr ⟨rfl, fun X e he ↦ ?_⟩
    by_cases heX : e ∈ X ∩ E
    · rw [← (unifOn E k₁).closure_inter_ground X, unifOn_ground]
      exact (unifOn E k₁).subset_closure (X ∩ E) inter_subset_right heX
    · obtain ⟨I, hI⟩ := (unifOn E k₂).exists_isBasis (X ∩ E)
      have heI : e ∉ I := fun h ↦ heX (hI.subset h)
      have hIcl : e ∈ (unifOn E k₂).closure I := by
        rw [hI.closure_eq_closure]
        have hXE : X ∩ E = X ∩ (unifOn E k₂).E := by rw [unifOn_ground]
        rw [hXE, (unifOn E k₂).closure_inter_ground X]
        exact he
      have heE : e ∈ E := (unifOn E k₂).closure_subset_ground I hIcl
      have hndep : ¬ (unifOn E k₂).Indep (insert e I) :=
        hI.indep.insert_dep_iff.mpr ⟨hIcl, heI⟩ |>.not_indep
      have hIk2 : I.encard = k₂ := by
        have hlt : (k₂ : ℕ∞) < (insert e I).encard :=
          lt_of_not_ge fun hc ↦ hndep ⟨insert_subset heE hI.indep.subset_ground, hc⟩
        rw [encard_insert_of_notMem heI] at hlt
        exact le_antisymm (unifOn_indep_iff.mp hI.indep).2 (ENat.natCast_lt_add_one_iff.mp hlt)
      obtain ⟨J, hJI, hJcard⟩ :=
        exists_subset_encard_eq (hIk2 ▸ (Nat.cast_le (α := ℕ∞).mpr hle))
      have heJ : e ∉ J := fun h ↦ heI (hJI h)
      have hJind : (unifOn E k₁).Indep J := ⟨hJI.trans hI.indep.subset_ground, hJcard.le⟩
      have hJndep : ¬ (unifOn E k₁).Indep (insert e J) := by
        intro h1
        have h2 := (unifOn_indep_iff.mp h1).2
        rw [encard_insert_of_notMem heJ, hJcard] at h2
        exact ((ENat.lt_add_one_iff (ENat.natCast_ne_top k₁)).mpr le_rfl).not_ge h2
      have heclJ : e ∈ (unifOn E k₁).closure J :=
        hJind.mem_closure_iff'.mpr ⟨heE, fun h ↦ (hJndep h).elim⟩
      rw [← (unifOn E k₁).closure_inter_ground X, unifOn_ground]
      exact (unifOn E k₁).closure_mono (hJI.trans hI.subset) heclJ
  · rw [unifOn_eq_freeOn hfree]
    exact strongOrder_freeOn (unifOn E k₁)

end Operations

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- On any nontrivial carrier `α`, there exist distinct matroids `M₁ ≠ M₂` with
`M₁.StrongOrder M₂`. -/
theorem exists_strongOrder_ne (α : Type*) [Nontrivial α] :
    ∃ M₁ M₂ : Matroid α, M₁.StrongOrder M₂ ∧ M₁ ≠ M₂ := by
  obtain ⟨a, _, _⟩ := exists_pair_ne α
  refine ⟨loopyOn {a}, freeOn {a}, loopyOn_strongOrder (freeOn {a}), fun h ↦ ?_⟩
  have h1 := congr_arg Matroid.eRank h
  simp at h1

/-- `WeakOrder` is strictly weaker than `StrongOrder`, even among equal-rank finite matroids. -/
theorem exists_weakOrder_eq_rank_not_strongOrder :
    ∃ M₁ M₂ : Matroid (Fin 3),
      M₁.rank = M₂.rank ∧ M₁.WeakOrder M₂ ∧ ¬ M₁.StrongOrder M₂ := by
  have hd : Disjoint (unifOn ({(0 : Fin 3), 1} : Set (Fin 3)) 1).E
      (loopyOn ({2} : Set (Fin 3))).E := by
    rw [unifOn_ground, loopyOn_ground, Set.disjoint_iff]
    intro x ⟨hx1, hx2⟩
    fin_cases x <;> simp_all
  let M₁ : Matroid (Fin 3) :=
    (unifOn ({(0 : Fin 3), 1} : Set (Fin 3)) 1).disjointSum (loopyOn {2}) hd
  let M₂ : Matroid (Fin 3) := unif 1 3
  have hground : M₁.E = M₂.E := by
    dsimp only [M₁, M₂]
    rw [disjointSum_ground_eq, unifOn_ground, loopyOn_ground, unif_ground]
    ext x
    fin_cases x <;> simp
  have hrank : M₁.rank = M₂.rank := by
    have hdisj : M₁.rank = (unifOn ({(0 : Fin 3), 1} : Set (Fin 3)) 1).rank +
        (loopyOn ({2} : Set (Fin 3))).rank :=
      disjointSum_rank _ _ hd
    have hL : (loopyOn ({(2 : Fin 3)} : Set (Fin 3))).rank = 0 := by simp [rank_def]
    have hU : (unifOn ({(0 : Fin 3), 1} : Set (Fin 3)) 1).rank = 1 := by
      rw [rank_def, unifOn_eRank_eq]; simp
    have hM2 : M₂.rank = 1 := by simp [M₂]
    omega
  have hweak : M₁.WeakOrder M₂ := by
    refine ⟨hground, fun I hI ↦ ?_⟩
    dsimp only [M₁] at hI
    rw [disjointSum_indep_iff, unifOn_indep_iff, loopyOn_indep_iff,
      unifOn_ground, loopyOn_ground] at hI
    have hI2 : I ∩ {2} = ∅ := hI.2.1
    have hIeq : I = I ∩ {0, 1} := by
      ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ hx.1⟩
      have hxE : x ∈ ({0, 1} ∪ {2} : Set (Fin 3)) := hI.2.2 hx
      rcases hxE with hx01 | hx2
      · exact ⟨hx, hx01⟩
      · exact (Set.eq_empty_iff_forall_notMem.mp hI2 x ⟨hx, hx2⟩).elim
    dsimp only [M₂]
    refine unif_indep_iff.mpr ?_
    rw [hIeq]
    exact hI.1.2
  refine ⟨M₁, M₂, hrank, hweak, fun hs ↦ ?_⟩
  have heq : M₁ = M₂ := hs.eq_of_eRank_eq <| by
    rw [← M₁.cast_rank_eq, ← M₂.cast_rank_eq, hrank]
  have hloop : M₁.IsLoop 2 := by
    rw [← singleton_dep, dep_iff]
    refine ⟨fun h ↦ ?_, by dsimp only [M₁]; simp⟩
    dsimp only [M₁] at h
    rw [disjointSum_indep_iff, loopyOn_indep_iff, loopyOn_ground] at h
    have h2 : (2 : Fin 3) ∈ ({2} ∩ {2} : Set (Fin 3)) := ⟨rfl, rfl⟩
    rw [h.2.1] at h2
    exact h2
  have hnonloop : M₂.IsNonloop 2 := by
    dsimp only [M₂]
    rw [← indep_singleton, unif_indep_iff, encard_singleton]
    exact le_rfl
  exact hnonloop.not_isLoop (heq ▸ hloop)

/-- Without equal rank, `M₁.WeakOrder M₂` need not imply `M₁✶.WeakOrder M₂✶`. -/
theorem exists_weakOrder_not_dual_weakOrder :
    ∃ M₁ M₂ : Matroid (Fin 1), M₁.WeakOrder M₂ ∧ ¬ M₁✶.WeakOrder M₂✶ := by
  refine ⟨loopyOn univ, freeOn univ, loopyOn_weakOrder (freeOn univ), fun h ↦ ?_⟩
  have hI : (loopyOn (univ : Set (Fin 1)))✶.Indep {0} := by
    rw [loopyOn_dual_eq, freeOn_indep_iff]; exact subset_univ _
  have h2 := h.indep hI
  rw [freeOn_dual_eq, loopyOn_indep_iff] at h2
  exact (singleton_nonempty _).ne_empty h2

/-- Without equal contracted rank, `M₁.WeakOrder M₂` need not imply
`(M₁ ／ C).WeakOrder (M₂ ／ C)`. -/
theorem exists_weakOrder_not_contract :
    ∃ (M₁ M₂ : Matroid (Fin 2)) (C : Set (Fin 2)),
      M₁.WeakOrder M₂ ∧ ¬ (M₁ ／ C).WeakOrder (M₂ ／ C) := by
  have hd : Disjoint (loopyOn ({(0 : Fin 2)} : Set (Fin 2))).E
      (freeOn ({(1 : Fin 2)} : Set (Fin 2))).E := by
    rw [loopyOn_ground, freeOn_ground, Set.disjoint_iff]
    intro x ⟨hx1, hx2⟩
    fin_cases x <;> simp_all
  let M₁ : Matroid (Fin 2) := (loopyOn {0}).disjointSum (freeOn {1}) hd
  let M₂ : Matroid (Fin 2) := unif 1 2
  have hground : M₁.E = M₂.E := by
    dsimp only [M₁, M₂]
    rw [disjointSum_ground_eq, loopyOn_ground, freeOn_ground, unif_ground]
    ext x
    fin_cases x <;> simp
  have hweak : M₁.WeakOrder M₂ := by
    refine ⟨hground, fun I hI ↦ ?_⟩
    dsimp only [M₁] at hI
    rw [disjointSum_indep_iff, loopyOn_indep_iff, freeOn_indep_iff,
      loopyOn_ground, freeOn_ground] at hI
    have hI0 : I ∩ {0} = ∅ := hI.1
    have hIsub : I ⊆ {1} := fun x hx ↦ by
      have hxE : x ∈ ({0} ∪ {1} : Set (Fin 2)) := hI.2.2 hx
      rcases hxE with hx0 | hx1
      · exact (Set.eq_empty_iff_forall_notMem.mp hI0 x ⟨hx, hx0⟩).elim
      · exact hx1
    dsimp only [M₂]
    refine unif_indep_iff.mpr ?_
    exact (encard_mono hIsub).trans (by simp)
  refine ⟨M₁, M₂, {0}, hweak, fun hC ↦ ?_⟩
  have h1 : (M₁ ／ ({0} : Set (Fin 2))).Indep {1} := by
    have hloop : M₁.IsLoop 0 := by
      rw [← singleton_dep, dep_iff]
      refine ⟨fun h ↦ ?_, by dsimp only [M₁]; simp⟩
      dsimp only [M₁] at h
      rw [disjointSum_indep_iff, loopyOn_indep_iff, loopyOn_ground] at h
      have h0 : (0 : Fin 2) ∈ ({0} ∩ {0} : Set (Fin 2)) := ⟨rfl, rfl⟩
      rw [h.1] at h0
      exact h0
    rw [contract_eq_delete_of_subset_loops (singleton_subset_iff.mpr hloop),
      delete_indep_iff, disjoint_singleton_right]
    refine ⟨?_, by simp⟩
    dsimp only [M₁]
    rw [disjointSum_indep_iff, loopyOn_indep_iff, freeOn_indep_iff,
      loopyOn_ground, freeOn_ground]
    exact ⟨by ext x; simp, inter_subset_right, by simp⟩
  have h2 := hC.indep h1
  have h0nl : M₂.IsNonloop 0 := by
    dsimp only [M₂]
    rw [← indep_singleton, unif_indep_iff, encard_singleton]
    exact le_rfl
  rw [h0nl.contractElem_indep_iff] at h2
  have h2' := h2.2
  dsimp only [M₂] at h2'
  rw [unif_indep_iff, encard_pair (by decide)] at h2'
  have h2'' : 2 ≤ 1 := by exact_mod_cast h2'
  omega

end Witnesses

end Matroid
