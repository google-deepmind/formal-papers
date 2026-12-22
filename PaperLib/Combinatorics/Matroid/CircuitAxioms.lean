/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Matroid.Flat
public import PaperLib.Combinatorics.Matroid.ProjectiveGeometry
public import PaperLib.Combinatorics.Matroid.Rank

import Mathlib.Combinatorics.SetFamily.KruskalKatona

/-!
# Circuit Axioms, Kruskal–Katona Independent-Set Lower Bounds, and Dual PG Automorphisms

This module develops three related pillars of circuit-based matroid theory:

1. **Finite Matroids from Circuit Axioms**: `Matroid.ofCircuitsOfFinite` constructs a finite
   matroid directly from a finite ground set `E` and a circuit family `𝒞` satisfying `(C1)`
   (`∅ ∉ 𝒞`), `(C2)` (incomparability / antichain), and `(C3)` (weak circuit elimination),
   together with its ground-set, independence, circuit, and finiteness API, positive witnesses
   (`unif 2 3` and `unif 1 3`), and a negative witness showing `(C3)` cannot be dropped.
2. **Coloopless Contraction and Kruskal–Katona Independent-Set Lower Bounds**: invariance of
   colooplessness under arbitrary contraction (`Matroid.forall_not_isColoop_contract`),
   colooplessness from a spanning-size circuit (`|C| = r(M) + 1`), the circuit-contraction rank
   formula `(M ／ C).rank + C.ncard = M.rank + 1`, the `M.rank + 1 ≤ #Bases(M)` lower bound for
   finite coloopless matroids (`Matroid.rank_add_one_le_ncard_isBase_of_forall_not_isColoop`), and
   the Kruskal–Katona lower bound `(M.rank + 1).choose k ≤ #{I | M.Indep I ∧ I.ncard = k}` for
   `k ≤ M.rank` (and `k ≠ M.rank + 1`, with a counterexample witness at `k = M.rank + 1`).
3. **Automorphism Transitivity of Dual Projective Geometries**: functoriality of `LinearEquiv`
   on `projGeomMatroid K V` (`LinearEquiv.projGeomMatroidIso`), characterization of hyperplanes of
   `projGeomMatroid K V` as zero-loci of nonzero dual linear functionals, hyperplane transitivity
   via `LinearEquiv`, and circuit transitivity on `(projGeomMatroid K V)✶`
   (`Matroid.projGeomMatroid_dual_isCircuit_transitive`).

## Main declarations

- `Matroid.ofCircuitsOfFinite`, `Matroid.ofCircuitsOfFinite_ground`,
  `Matroid.ofCircuitsOfFinite_indep_iff`, `Matroid.ofCircuitsOfFinite_dep_iff`,
  `Matroid.ofCircuitsOfFinite_isCircuit_iff`, `Matroid.ofCircuitsOfFinite_finite`.
- `Matroid.forall_not_isColoop_contract`,
  `Matroid.forall_not_isColoop_of_exists_isCircuit_ncard_eq_rank_add_one`,
  `Matroid.contract_rank_add_ncard_of_isCircuit`, `Matroid.contract_rank_of_isCircuit`,
  `Matroid.rank_add_one_le_ncard_isBase_of_forall_not_isColoop`,
  `Matroid.choose_rank_add_one_le_indep_ncard_of_forall_not_isColoop`,
  `Matroid.choose_rank_add_one_le_indep_ncard_of_ne`.
- `LinearEquiv.projGeomMatroidIso`, `Matroid.projGeomMatroid_isHyperplane_iff_exists_dual`,
  `Matroid.projGeomMatroid_isHyperplane_exists_dual_linearEquiv`,
  `Matroid.projGeomMatroid_isHyperplane_transitive`,
  `Matroid.projGeomMatroid_dual_isCircuit_transitive`.

## References

* Matthew Baker, Hope Dobbelaere, Brennan Fullmer, Patrik Gajdoš, *Matroid bingo*,
  arXiv:2509.02832 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Function
open scoped LinearAlgebra.Projectivization

namespace Matroid

/-! ### 1. Finite Matroids from Circuit Axioms -/

section CircuitAxioms

variable {α : Type*}

/-- Construct a finite `Matroid α` from a finite ground set `E` and a collection `𝒞` of subsets
satisfying the circuit axioms:
- `(C1)` `∅ ∉ 𝒞`,
- `(C2)` `𝒞` is an antichain under inclusion,
- `(C3)` weak circuit elimination: for distinct `C₁, C₂ ∈ 𝒞` and `e ∈ C₁ ∩ C₂`, some `C₃ ∈ 𝒞`
  lies in `(C₁ ∪ C₂) \ {e}`. -/
def ofCircuitsOfFinite (E : Set α) (𝒞 : Set (Set α)) (hE : E.Finite)
    (_hsub : ∀ C ∈ 𝒞, C ⊆ E) (hC1 : ∅ ∉ 𝒞)
    (_hC2 : ∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ⊆ C₂ → C₁ = C₂)
    (hC3 : ∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ≠ C₂ → ∀ e ∈ C₁ ∩ C₂,
      ∃ C₃ ∈ 𝒞, C₃ ⊆ (C₁ ∪ C₂) \ {e}) : Matroid α :=
  (IndepMatroid.ofFinite hE (fun I ↦ I ⊆ E ∧ ∀ C ∈ 𝒞, ¬ C ⊆ I)
    ⟨empty_subset E, fun C hC hCemp ↦ hC1 (subset_empty_iff.mp hCemp ▸ hC)⟩
    (fun _ _ hJ hIJ ↦ ⟨hIJ.trans hJ.1, fun C hC hCI ↦ hJ.2 C hC (hCI.trans hIJ)⟩)
    (fun I J hI hJ hIJ ↦ by
      classical
      let Indep : Set α → Prop := fun K ↦ K ⊆ E ∧ ∀ C ∈ 𝒞, ¬ C ⊆ K
      let S : Set (Set α) := {K | Indep K ∧ K ⊆ I ∪ J ∧ I.ncard < K.ncard}
      have hS_fin : S.Finite := hE.finite_subsets.subset fun K hK ↦ hK.1.1
      have hJ_mem : J ∈ S := ⟨hJ, subset_union_right, hIJ⟩
      obtain ⟨K, hKS', hKmax⟩ :=
        hS_fin.toFinset.exists_max_image (fun K ↦ (I ∩ K).ncard)
          ⟨J, hS_fin.mem_toFinset.mpr hJ_mem⟩
      rcases hS_fin.mem_toFinset.mp hKS' with ⟨hK_ind, hK_sub, hK_card⟩
      have hK_fin : K.Finite := hE.subset hK_ind.1
      have hI_fin : I.Finite := hE.subset hI.1
      by_cases hIK : I ⊆ K
      · have hss : I ⊂ K := ssubset_of_subset_of_ne hIK fun hEq ↦ by
          rw [hEq] at hK_card
          exact lt_irrefl _ hK_card
        obtain ⟨e, heK, heI⟩ := exists_of_ssubset hss
        have heJ : e ∈ J := (hK_sub heK).elim (fun h ↦ False.elim (heI h)) id
        refine ⟨e, heJ, heI, insert_subset (hJ.1 heJ) hI.1, fun C hC hCsub ↦ ?_⟩
        exact hK_ind.2 C hC (hCsub.trans (insert_subset heK hIK))
      · obtain ⟨x, hxI, hxK⟩ := not_subset.mp hIK
        by_cases hx_ind : Indep (insert x K)
        · have hmem : insert x K ∈ S :=
            ⟨hx_ind, insert_subset (subset_union_left hxI) hK_sub,
              hK_card.trans_le (ncard_le_ncard (subset_insert x K) (hK_fin.insert x))⟩
          have hcard_lt : (I ∩ K).ncard < (I ∩ insert x K).ncard := by
            rw [inter_insert_of_mem hxI,
              ncard_insert_of_notMem (fun (h : x ∈ I ∩ K) ↦ hxK h.2) (hI_fin.inter_of_left K)]
            exact Nat.lt_succ_self _
          exact False.elim
            ((hKmax (insert x K) (hS_fin.mem_toFinset.mpr hmem)).not_gt hcard_lt)
        · have hxE : insert x K ⊆ E := insert_subset (hI.1 hxI) hK_ind.1
          have hnot_dep : ¬ ∀ C ∈ 𝒞, ¬ C ⊆ insert x K := fun h ↦ hx_ind ⟨hxE, h⟩
          push Not at hnot_dep
          obtain ⟨C, hC, hC_sub⟩ := hnot_dep
          have hxC : x ∈ C := by
            by_contra hxC
            exact hK_ind.2 C hC (fun z hz ↦
              (mem_insert_iff.mp (hC_sub hz)).elim (fun hzx ↦ False.elim (hxC (hzx ▸ hz))) id)
          have hnot_CI : ¬ C ⊆ I := hI.2 C hC
          obtain ⟨y, hyC, hyI⟩ := not_subset.mp hnot_CI
          have hyx : y ≠ x := fun hyx ↦ hyI (hyx ▸ hxI)
          have hyK : y ∈ K := (mem_insert_iff.mp (hC_sub hyC)).elim
            (fun hyx' ↦ False.elim (hyx hyx')) id
          let K' : Set α := insert x (K \ {y})
          have hx_not_Ks : x ∉ K \ {y} := fun h ↦ hxK h.1
          have hK'_card : K'.ncard = K.ncard := by
            rw [ncard_insert_of_notMem hx_not_Ks hK_fin.sdiff,
              ncard_sdiff_singleton_add_one hyK hK_fin]
          have hK'_sub : K' ⊆ I ∪ J :=
            insert_subset (Or.inl hxI) (sdiff_subset.trans hK_sub)
          have hK'_inter : I ∩ K' = insert x (I ∩ K) := by
            ext z
            simp only [K', mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]
            refine ⟨?_, ?_⟩
            · rintro ⟨hzI, rfl | ⟨hzK, _⟩⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hzI, hzK⟩
            · rintro (rfl | ⟨hzI, hzK⟩)
              · exact ⟨hxI, Or.inl rfl⟩
              · exact ⟨hzI, Or.inr ⟨hzK, fun hzy ↦ hyI (hzy ▸ hzI)⟩⟩
          have hK'_inter_lt : (I ∩ K).ncard < (I ∩ K').ncard := by
            rw [hK'_inter,
              ncard_insert_of_notMem (fun (h : x ∈ I ∩ K) ↦ hxK h.2) (hI_fin.inter_of_left K)]
            exact Nat.lt_succ_self _
          have hK'_not_ind : ¬ Indep K' := fun hK'_ind ↦
            (hKmax K' (hS_fin.mem_toFinset.mpr ⟨hK'_ind, hK'_sub, hK'_card ▸ hK_card⟩)).not_gt
              hK'_inter_lt
          have hK'E : K' ⊆ E := insert_subset (hI.1 hxI) (sdiff_subset.trans hK_ind.1)
          have hnot_dep' : ¬ ∀ C' ∈ 𝒞, ¬ C' ⊆ K' := fun h ↦ hK'_not_ind ⟨hK'E, h⟩
          push Not at hnot_dep'
          obtain ⟨C', hC', hC'_sub⟩ := hnot_dep'
          have hxC' : x ∈ C' := by
            by_contra hxC'
            have hKs_sub : C' ⊆ K := fun z hz ↦ by
              rcases mem_insert_iff.mp (hC'_sub hz) with rfl | hzs
              · exact False.elim (hxC' hz)
              · exact hzs.1
            exact hK_ind.2 C' hC' hKs_sub
          have hy_not_K' : y ∉ K' := by
            rintro (hyx' | ⟨_, hyne⟩)
            · exact hyx hyx'
            · exact hyne rfl
          have hy_not_C' : y ∉ C' := fun hyC' ↦ hy_not_K' (hC'_sub hyC')
          have hne : C ≠ C' := fun hEq ↦ hy_not_C' (hEq ▸ hyC)
          obtain ⟨C'', hC'', hC''_sub⟩ := hC3 C hC C' hC' hne x ⟨hxC, hxC'⟩
          have hC''_K : C'' ⊆ K := by
            intro z hz
            obtain ⟨hzU, hzx⟩ := hC''_sub hz
            rcases hzU with hzC | hzC'
            · exact (mem_insert_iff.mp (hC_sub hzC)).elim
                (fun h ↦ False.elim (hzx h)) id
            · exact (mem_insert_iff.mp (hC'_sub hzC')).elim
                (fun h ↦ False.elim (hzx h)) (fun h ↦ h.1)
          exact False.elim (hK_ind.2 C'' hC'' hC''_K))
    (fun _ hI ↦ hI.1)).matroid

/-- The ground set of `Matroid.ofCircuitsOfFinite E 𝒞 ...` is `E`. -/
@[simp, grind =]
theorem ofCircuitsOfFinite_ground (E : Set α) (𝒞 : Set (Set α)) (hE : E.Finite)
    (hsub : ∀ C ∈ 𝒞, C ⊆ E) (hC1 : ∅ ∉ 𝒞)
    (hC2 : ∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ⊆ C₂ → C₁ = C₂)
    (hC3 : ∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ≠ C₂ → ∀ e ∈ C₁ ∩ C₂,
      ∃ C₃ ∈ 𝒞, C₃ ⊆ (C₁ ∪ C₂) \ {e}) :
    (ofCircuitsOfFinite E 𝒞 hE hsub hC1 hC2 hC3).E = E := rfl

/-- A set `I` is independent in `Matroid.ofCircuitsOfFinite E 𝒞 ...` iff `I ⊆ E` and `I` contains
no member of `𝒞`. -/
@[simp, grind =]
theorem ofCircuitsOfFinite_indep_iff (E : Set α) (𝒞 : Set (Set α)) (hE : E.Finite)
    (hsub : ∀ C ∈ 𝒞, C ⊆ E) (hC1 : ∅ ∉ 𝒞)
    (hC2 : ∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ⊆ C₂ → C₁ = C₂)
    (hC3 : ∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ≠ C₂ → ∀ e ∈ C₁ ∩ C₂,
      ∃ C₃ ∈ 𝒞, C₃ ⊆ (C₁ ∪ C₂) \ {e}) (I : Set α) :
    (ofCircuitsOfFinite E 𝒞 hE hsub hC1 hC2 hC3).Indep I ↔ I ⊆ E ∧ ∀ C ∈ 𝒞, ¬ C ⊆ I :=
  Iff.rfl

/-- Every matroid built with `Matroid.ofCircuitsOfFinite` is finite. -/
instance ofCircuitsOfFinite_finite (E : Set α) (𝒞 : Set (Set α)) (hE : E.Finite)
    (hsub : ∀ C ∈ 𝒞, C ⊆ E) (hC1 : ∅ ∉ 𝒞)
    (hC2 : ∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ⊆ C₂ → C₁ = C₂)
    (hC3 : ∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ≠ C₂ → ∀ e ∈ C₁ ∩ C₂,
      ∃ C₃ ∈ 𝒞, C₃ ⊆ (C₁ ∪ C₂) \ {e}) :
    (ofCircuitsOfFinite E 𝒞 hE hsub hC1 hC2 hC3).Finite :=
  ⟨hE⟩

/-- A set `D` is dependent in `Matroid.ofCircuitsOfFinite E 𝒞 ...` iff `D ⊆ E` and `D` contains
some member of `𝒞`. -/
theorem ofCircuitsOfFinite_dep_iff (E : Set α) (𝒞 : Set (Set α)) (hE : E.Finite)
    (hsub : ∀ C ∈ 𝒞, C ⊆ E) (hC1 : ∅ ∉ 𝒞)
    (hC2 : ∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ⊆ C₂ → C₁ = C₂)
    (hC3 : ∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ≠ C₂ → ∀ e ∈ C₁ ∩ C₂,
      ∃ C₃ ∈ 𝒞, C₃ ⊆ (C₁ ∪ C₂) \ {e}) (D : Set α) :
    (ofCircuitsOfFinite E 𝒞 hE hsub hC1 hC2 hC3).Dep D ↔ D ⊆ E ∧ ∃ C ∈ 𝒞, C ⊆ D := by
  rw [dep_iff, ofCircuitsOfFinite_ground, ofCircuitsOfFinite_indep_iff]
  refine ⟨fun ⟨hnot, hDE⟩ ↦ ⟨hDE, ?_⟩, fun ⟨hDE, C, hC, hCD⟩ ↦ ⟨fun ⟨_, h⟩ ↦ h C hC hCD, hDE⟩⟩
  by_contra hnone
  push Not at hnone
  exact hnot ⟨hDE, hnone⟩

/-- The circuits of `Matroid.ofCircuitsOfFinite E 𝒞 ...` are precisely the members of `𝒞`. -/
@[simp, grind =]
theorem ofCircuitsOfFinite_isCircuit_iff (E : Set α) (𝒞 : Set (Set α)) (hE : E.Finite)
    (hsub : ∀ C ∈ 𝒞, C ⊆ E) (hC1 : ∅ ∉ 𝒞)
    (hC2 : ∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ⊆ C₂ → C₁ = C₂)
    (hC3 : ∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ≠ C₂ → ∀ e ∈ C₁ ∩ C₂,
      ∃ C₃ ∈ 𝒞, C₃ ⊆ (C₁ ∪ C₂) \ {e}) (C : Set α) :
    (ofCircuitsOfFinite E 𝒞 hE hsub hC1 hC2 hC3).IsCircuit C ↔ C ∈ 𝒞 := by
  rw [isCircuit_iff]
  refine ⟨fun ⟨hCdep, hmin⟩ ↦ ?_, fun hC ↦ ?_⟩
  · rw [ofCircuitsOfFinite_dep_iff] at hCdep
    obtain ⟨_, C', hC', hC'C⟩ := hCdep
    have hC'dep : (ofCircuitsOfFinite E 𝒞 hE hsub hC1 hC2 hC3).Dep C' :=
      (ofCircuitsOfFinite_dep_iff E 𝒞 hE hsub hC1 hC2 hC3 C').mpr ⟨hsub C' hC', C', hC', Subset.rfl⟩
    rwa [← hmin hC'dep hC'C]
  · refine ⟨(ofCircuitsOfFinite_dep_iff E 𝒞 hE hsub hC1 hC2 hC3 C).mpr
      ⟨hsub C hC, C, hC, Subset.rfl⟩, fun D hDdep hDC ↦ ?_⟩
    rw [ofCircuitsOfFinite_dep_iff] at hDdep
    obtain ⟨_, C', hC', hC'D⟩ := hDdep
    have hEq : C' = C := hC2 C' hC' C hC (hC'D.trans hDC)
    exact Subset.antisymm hDC (hEq ▸ hC'D)

/-- Positive witness: `unif 2 3` is realized by `ofCircuitsOfFinite` with the single circuit
`Set.univ : Set (Fin 3)`. -/
theorem unif_two_three_eq_ofCircuitsOfFinite :
    ofCircuitsOfFinite (Set.univ : Set (Fin 3)) ({Set.univ} : Set (Set (Fin 3))) finite_univ
      (fun _ _ ↦ subset_univ _)
      (fun h ↦ notMem_empty (0 : Fin 3) (mem_singleton_iff.mp h ▸ mem_univ _))
      (fun _ h₁ _ h₂ _ ↦ (mem_singleton_iff.mp h₁).trans (mem_singleton_iff.mp h₂).symm)
      (fun _ h₁ _ h₂ hne _ _ ↦
        False.elim (hne ((mem_singleton_iff.mp h₁).trans (mem_singleton_iff.mp h₂).symm))) =
      unif 2 3 := by
  refine ext_isCircuit rfl fun C _ ↦ ?_
  rw [ofCircuitsOfFinite_isCircuit_iff, unif_isCircuit_iff, mem_singleton_iff]
  change C = Set.univ ↔ C.encard = (3 : ℕ)
  rw [← (Set.toFinite C).cast_ncard_eq, Nat.cast_inj]
  constructor
  · rintro rfl; simp
  · intro hcard
    exact Set.eq_of_subset_of_ncard_le (subset_univ C) (by simp [hcard]) finite_univ

/-- Positive witness with nontrivial elimination: `unif 1 3` is realized by `ofCircuitsOfFinite`
with the three `2`-element circuits of `Fin 3`. -/
theorem unif_one_three_eq_ofCircuitsOfFinite :
    let 𝒞 : Set (Set (Fin 3)) := {C | C.ncard = 2}
    ofCircuitsOfFinite (Set.univ : Set (Fin 3)) 𝒞 finite_univ
      (fun _ _ ↦ subset_univ _)
      (fun h ↦ by change (∅ : Set (Fin 3)).ncard = 2 at h; simp at h)
      (fun C₁ h₁ C₂ h₂ hsub ↦
        Set.eq_of_subset_of_ncard_le hsub (by rw [h₁, h₂]) (Set.toFinite C₂))
      (fun C₁ h₁ C₂ h₂ hne e ⟨he₁, _⟩ ↦ by
        have hC₂ : C₂.ncard = 2 := h₂
        have hU : (C₁ ∪ C₂).ncard = 3 := by
          have hnot : ¬ C₁ ⊆ C₂ := fun hs ↦
            hne (Set.eq_of_subset_of_ncard_le hs (by rw [h₁, h₂]) (Set.toFinite C₂))
          obtain ⟨x, hx₁, hx₂⟩ := not_subset.mp hnot
          have hss : C₂ ⊂ C₁ ∪ C₂ := ssubset_iff_subset_ne.mpr ⟨subset_union_right, fun hEq ↦
            hx₂ (hEq ▸ subset_union_left hx₁)⟩
          have hlt : C₂.ncard < (C₁ ∪ C₂).ncard := ncard_lt_ncard hss (Set.toFinite _)
          have hle : (C₁ ∪ C₂).ncard ≤ 3 :=
            (ncard_le_ncard (subset_univ _) finite_univ).trans_eq (by
              rw [ncard_univ, Nat.card_fin])
          omega
        refine ⟨(C₁ ∪ C₂) \ {e}, ?_, Subset.rfl⟩
        change ((C₁ ∪ C₂) \ {e}).ncard = 2
        have heU : e ∈ C₁ ∪ C₂ := Or.inl he₁
        have hadd := ncard_sdiff_singleton_add_one heU (Set.toFinite _)
        omega) = unif 1 3 := by
  intro 𝒞
  refine ext_isCircuit rfl fun C _ ↦ ?_
  rw [ofCircuitsOfFinite_isCircuit_iff, unif_isCircuit_iff]
  change C.ncard = 2 ↔ C.encard = (2 : ℕ)
  rw [← (Set.toFinite C).cast_ncard_eq, Nat.cast_inj]

/-- Negative witness for `(C3)`: removing circuit elimination allows `𝒞 = {{0, 1}, {1, 2}}` on
`Fin 3`, which satisfies `(C1)` and `(C2)` yet cannot be the circuit family of any matroid. -/
theorem not_exists_matroid_of_no_circuit_elim :
    let 𝒞 : Set (Set (Fin 3)) := {({0, 1} : Set (Fin 3)), {1, 2}}
    ∅ ∉ 𝒞 ∧ (∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ⊆ C₂ → C₁ = C₂) ∧
      ¬ ∃ M : Matroid (Fin 3), M.E = Set.univ ∧ ∀ C, M.IsCircuit C ↔ C ∈ 𝒞 := by
  intro 𝒞
  refine ⟨?_, ?_, ?_⟩
  · rintro (h | h)
    · exact notMem_empty (0 : Fin 3) (h.symm ▸ mem_insert _ _)
    · exact notMem_empty (1 : Fin 3) (h.symm ▸ mem_insert _ _)
  · rintro C₁ (rfl | rfl) C₂ (rfl | rfl) hsub
    · rfl
    · exact False.elim (by
        have h0 : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := hsub (by simp)
        simp at h0)
    · exact False.elim (by
        have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := hsub (by simp)
        simp at h2)
    · rfl
  · rintro ⟨M, _, hM⟩
    have hC1 : M.IsCircuit {0, 1} := (hM {0, 1}).mpr (Or.inl rfl)
    have hC2 : M.IsCircuit {1, 2} := (hM {1, 2}).mpr (Or.inr rfl)
    have hne : ({0, 1} : Set (Fin 3)) ≠ {1, 2} := fun h ↦ by
      have : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := h ▸ mem_insert _ _
      simp at this
    obtain ⟨C₃, hC₃sub, hC₃⟩ := hC1.elimination hC2 hne 1
    rcases (hM C₃).mp hC₃ with rfl | rfl
    · have : (1 : Fin 3) ∈ (({0, 1} ∪ {1, 2}) \ {1} : Set (Fin 3)) := hC₃sub (by simp)
      exact this.2 rfl
    · have : (1 : Fin 3) ∈ (({0, 1} ∪ {1, 2}) \ {1} : Set (Fin 3)) := hC₃sub (by simp)
      exact this.2 rfl

end CircuitAxioms

/-! ### 2. Coloopless Contraction and Kruskal–Katona Independent-Set Lower Bound -/

section ColooplessKruskalKatona

variable {α : Type*}

/-- Contracting any set `T` from a coloopless matroid produces a coloopless matroid. -/
theorem forall_not_isColoop_contract {M : Matroid α} (T : Set α)
    (hM : ∀ e, ¬ M.IsColoop e) (e : α) : ¬ (M ／ T).IsColoop e :=
  fun he ↦ hM e (contract_isColoop_iff.mp he).1

private lemma indep_isBase_of_ncard_eq_rank {M : Matroid α} [M.RankFinite] {I : Set α}
    (hI : M.Indep I) (hcard : I.ncard = M.rank) : M.IsBase I := by
  obtain ⟨B, hB, hIB⟩ := Indep.exists_isBase_superset hI
  have hEq : I = B := Set.eq_of_subset_of_ncard_le hIB (by rw [hB.ncard_eq_rank, hcard]) hB.finite
  rwa [hEq]

/-- If a finite-rank matroid `M` admits a circuit `C` of cardinality `M.rank + 1`, then `M` has
no coloops. -/
theorem forall_not_isColoop_of_exists_isCircuit_ncard_eq_rank_add_one
    {M : Matroid α} [M.RankFinite]
    (hC : ∃ C, M.IsCircuit C ∧ C.ncard = M.rank + 1) (e : α) : ¬ M.IsColoop e := by
  obtain ⟨C, hC, hcard⟩ := hC
  intro he
  obtain ⟨x, hxC, hx_or⟩ : ∃ x ∈ C, x = e ∨ e ∉ C := by
    by_cases heC : e ∈ C
    · exact ⟨e, heC, Or.inl rfl⟩
    · obtain ⟨x, hx⟩ := hC.nonempty
      exact ⟨x, hx, Or.inr heC⟩
  have hI : M.Indep (C \ {x}) := hC.sdiff_singleton_indep hxC
  have hIfin : (C \ {x}).Finite := Indep.finite hI
  have hCfin : C.Finite := (hIfin.insert x).subset fun z hz ↦ by
    by_cases hzx : z = x <;> simp [hz, hzx]
  have hIcard : (C \ {x}).ncard = M.rank := by
    have h1 := ncard_sdiff_singleton_add_one hxC hCfin
    omega
  have hB : M.IsBase (C \ {x}) := indep_isBase_of_ncard_eq_rank hI hIcard
  have heI : e ∈ C \ {x} := he.mem_of_isBase hB
  rcases hx_or with rfl | heC
  · exact heI.2 rfl
  · exact heC heI.1

/-- In a finite-rank matroid `M`, contracting any circuit `C` satisfies
`(M ／ C).rank + C.ncard = M.rank + 1`. -/
theorem contract_rank_add_ncard_of_isCircuit {M : Matroid α} [M.RankFinite]
    {C : Set α} (hC : M.IsCircuit C) : (M ／ C).rank + C.ncard = M.rank + 1 := by
  obtain ⟨x, hxC⟩ := hC.nonempty
  have hIfin : (C \ {x}).Finite := (hC.sdiff_singleton_indep hxC).finite
  have hCfin : C.Finite := (hIfin.insert x).subset fun z hz ↦ by
    by_cases hzx : z = x <;> simp [hz, hzx]
  have hB : M.IsBasis (C \ {x}) C := hC.sdiff_singleton_isBasis hxC
  have hrkC : M.rk C + 1 = C.ncard := by
    rw [hB.rk_eq_ncard, ncard_sdiff_singleton_add_one hxC hCfin]
  have hcon := M.contract_rk_add_rk_eq C M.E
  have hrk_con : (M ／ C).rk M.E = (M ／ C).rank := by
    rw [← rk_ground, ← (M ／ C).rk_inter_ground M.E,
      inter_eq_self_of_subset_right (contract_ground_subset_ground M C)]
  have hunion : M.E ∪ C = M.E := union_eq_self_of_subset_right hC.subset_ground
  rw [hrk_con, hunion, rk_ground] at hcon
  omega

/-- In a finite-rank matroid `M`, contracting any circuit `C` has rank `M.rank + 1 - C.ncard`. -/
theorem contract_rank_of_isCircuit {M : Matroid α} [M.RankFinite]
    {C : Set α} (hC : M.IsCircuit C) : (M ／ C).rank = M.rank + 1 - C.ncard := by
  have h := contract_rank_add_ncard_of_isCircuit hC
  omega

/-- Every finite coloopless matroid `M` has at least `M.rank + 1` bases. -/
theorem rank_add_one_le_ncard_isBase_of_forall_not_isColoop {M : Matroid α} [M.Finite]
    (hM : ∀ e, ¬ M.IsColoop e) : M.rank + 1 ≤ {B : Set α | M.IsBase B}.ncard := by
  suffices aux : ∀ (r : ℕ) (N : Matroid α) [N.Finite],
      N.rank = r → (∀ e, ¬ N.IsColoop e) → r + 1 ≤ {B : Set α | N.IsBase B}.ncard from
    aux M.rank M rfl hM
  intro r
  induction r with
  | zero =>
    intro N _ _ _
    obtain ⟨B, hB⟩ := N.exists_isBase
    have hfin : {B : Set α | N.IsBase B}.Finite :=
      N.ground_finite.finite_subsets.subset fun B' hB' ↦ hB'.subset_ground
    exact Nat.succ_le_of_lt ((ncard_pos hfin).mpr ⟨B, hB⟩)
  | succ r ih =>
    intro N _ hrk hN
    obtain ⟨B₀, hB₀⟩ := N.exists_isBase
    have hB₀pos : 0 < B₀.ncard := by rw [hB₀.ncard_eq_rank, hrk]; exact Nat.succ_pos r
    obtain ⟨e, heB₀⟩ := nonempty_of_ncard_ne_zero hB₀pos.ne'
    have he_nl : N.IsNonloop e := hB₀.indep.isNonloop_of_mem heB₀
    have hcon_rk : (N ／ {e}).rank = r := by
      have h := he_nl.contractElem_rank_add_one_eq
      omega
    have hcon_nocol : ∀ x, ¬ (N ／ {e}).IsColoop x := forall_not_isColoop_contract {e} hN
    have hIH := ih (N ／ {e}) hcon_rk hcon_nocol
    let ℬ₁ : Set (Set α) := {B | N.IsBase B ∧ e ∈ B}
    let ℬ₂ : Set (Set α) := {B | N.IsBase B ∧ e ∉ B}
    have hℬ₁_fin : ℬ₁.Finite :=
      N.ground_finite.finite_subsets.subset fun B hB ↦ hB.1.subset_ground
    have hℬ₂_fin : ℬ₂.Finite :=
      N.ground_finite.finite_subsets.subset fun B hB ↦ hB.1.subset_ground
    have hdisj : Disjoint ℬ₁ ℬ₂ := Set.disjoint_left.mpr fun B h₁ h₂ ↦ h₂.2 h₁.2
    have hunion : ℬ₁ ∪ ℬ₂ = {B | N.IsBase B} := by
      ext B; simp only [ℬ₁, ℬ₂, mem_union, mem_ofPred_eq]; tauto
    have himg : insert e '' {B' : Set α | (N ／ {e}).IsBase B'} = ℬ₁ := by
      ext B
      simp only [mem_image, mem_ofPred_eq, ℬ₁]
      constructor
      · rintro ⟨B', hB', rfl⟩
        rw [he_nl.indep.contract_isBase_iff, union_singleton, disjoint_singleton_right] at hB'
        exact ⟨hB'.1, mem_insert e B'⟩
      · rintro ⟨hB, heB⟩
        refine ⟨B \ {e}, ?_, by rw [insert_sdiff_singleton, insert_eq_of_mem heB]⟩
        rw [he_nl.indep.contract_isBase_iff, union_singleton, insert_sdiff_singleton,
          insert_eq_of_mem heB, disjoint_singleton_right]
        exact ⟨hB, fun h ↦ h.2 rfl⟩
    have hinj : InjOn (insert e) {B' : Set α | (N ／ {e}).IsBase B'} := by
      intro B₁ h₁ B₂ h₂ hEq
      have hB₁ : (N ／ {e}).IsBase B₁ := h₁
      have hB₂ : (N ／ {e}).IsBase B₂ := h₂
      have he₁ : e ∉ B₁ := fun h ↦ (hB₁.subset_ground h).2 rfl
      have he₂ : e ∉ B₂ := fun h ↦ (hB₂.subset_ground h).2 rfl
      ext x
      have hmem : x ∈ insert e B₁ ↔ x ∈ insert e B₂ := by rw [hEq]
      simp only [mem_insert_iff] at hmem
      constructor <;> intro hx
      · rcases hmem.mp (Or.inr hx) with rfl | hx₂
        · exact False.elim (he₁ hx)
        · exact hx₂
      · rcases hmem.mpr (Or.inr hx) with rfl | hx₁
        · exact False.elim (he₂ hx)
        · exact hx₁
    have hℬ₁_card : r + 1 ≤ ℬ₁.ncard := by
      rw [← himg, hinj.ncard_image]
      exact hIH
    have hℬ₂_ne : ℬ₂.Nonempty := by
      have hnot := hN e
      rw [isColoop_iff_forall_mem_isBase] at hnot
      push Not at hnot
      exact hnot
    have hℬ₂_card : 1 ≤ ℬ₂.ncard := (ncard_pos hℬ₂_fin).mpr hℬ₂_ne
    rw [← hunion, ncard_union_eq hdisj hℬ₁_fin hℬ₂_fin]
    omega

/-- **Kruskal–Katona Independent-Set Lower Bound**: for every finite coloopless matroid `M` and
every `k ≤ M.rank`, `M` has at least `(M.rank + 1).choose k` independent sets of cardinality `k`.
(At `k = M.rank + 1`, the inequality fails because `(M.rank + 1).choose (M.rank + 1) = 1` while no
independent set has size `M.rank + 1`; see `choose_rank_add_one_le_indep_ncard_of_ne`.) -/
theorem choose_rank_add_one_le_indep_ncard_of_forall_not_isColoop
    {M : Matroid α} [M.Finite] (hM : ∀ e, ¬ M.IsColoop e)
    {k : ℕ} (hk : k ≤ M.rank) :
    (M.rank + 1).choose k ≤ {I : Set α | M.Indep I ∧ I.ncard = k}.ncard := by
  classical
  have hI_fin : {I : Set α | M.Indep I ∧ I.ncard = k}.Finite :=
    M.ground_finite.finite_subsets.subset fun I hI ↦ hI.1.subset_ground
  rcases Nat.eq_zero_or_pos M.rank with hr0 | hr_pos
  · have hk0 : k = 0 := by omega
    subst hk0
    rw [hr0, Nat.zero_add, Nat.choose_zero_right]
    exact (ncard_pos hI_fin).mpr ⟨∅, M.empty_indep, ncard_empty _⟩
  · have hlt_E : M.rank < M.E.ncard := by
      by_contra hle
      push Not at hle
      obtain ⟨B, hB⟩ := M.exists_isBase
      have hB_eq : B = M.E := Set.eq_of_subset_of_ncard_le hB.subset_ground
        (by rw [hB.ncard_eq_rank]; exact hle) M.ground_finite
      have hB_ne : B.Nonempty := nonempty_of_ncard_ne_zero (by rw [hB.ncard_eq_rank]; omega)
      obtain ⟨e, heB⟩ := hB_ne
      apply hM e
      rw [isColoop_iff_forall_mem_isBase]
      intro B' hB'
      have hB'_eq : B' = M.E := Set.eq_of_subset_of_ncard_le hB'.subset_ground
        (by rw [hB'.ncard_eq_rank]; exact hle) M.ground_finite
      rw [hB'_eq, ← hB_eq]
      exact heB
    let n : ℕ := M.E.ncard
    have hE_card : @Fintype.card M.E M.ground_finite.fintype = n := by
      rw [@Fintype.card_eq_nat_card M.E M.ground_finite.fintype, Nat.card_coe_set_eq]
    let f : M.E ≃ Fin n := @Fintype.equivFinOfCardEq M.E M.ground_finite.fintype n hE_card
    let fromFin : Finset (Fin n) → Set α := fun A ↦ (fun i ↦ (f.symm i).val) '' (A : Set (Fin n))
    have hfrom_inj : Function.Injective fromFin := by
      intro A₁ A₂ hEq
      have hval : Function.Injective (fun i : Fin n ↦ (f.symm i).val) :=
        Subtype.val_injective.comp f.symm.injective
      exact Finset.coe_injective (hval.image_injective hEq)
    have hfrom_sub : ∀ A : Finset (Fin n), fromFin A ⊆ M.E := by
      rintro A _ ⟨i, _, rfl⟩; exact (f.symm i).property
    have hfrom_ncard : ∀ A : Finset (Fin n), (fromFin A).ncard = A.card := fun A ↦ by
      have hval : Function.Injective (fun i : Fin n ↦ (f.symm i).val) :=
        Subtype.val_injective.comp f.symm.injective
      rw [ncard_image_of_injective _ hval, ncard_coe_finset]
    let toFin : Set α → Finset (Fin n) :=
      fun S ↦ Finset.univ.filter (fun i : Fin n ↦ (f.symm i).val ∈ S)
    have hfrom_to : ∀ S ⊆ M.E, fromFin (toFin S) = S := fun S hSE ↦ by
      ext x
      simp only [fromFin, toFin, Finset.coe_filter, Finset.mem_univ, true_and, mem_image,
        mem_ofPred_eq]
      refine ⟨?_, fun hx ↦ ?_⟩
      · rintro ⟨i, hi, rfl⟩; exact hi
      · refine ⟨f ⟨x, hSE hx⟩, ?_, ?_⟩
        · simpa [Equiv.symm_apply_apply] using hx
        · simp [Equiv.symm_apply_apply]
    let ℬfin : Finset (Finset (Fin n)) :=
      Finset.univ.filter (fun A : Finset (Fin n) ↦ M.IsBase (fromFin A))
    have hℬfin_sized : (ℬfin : Set (Finset (Fin n))).Sized M.rank := by
      intro A hA
      simp only [ℬfin, Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hA
      rw [← hfrom_ncard A, hA.ncard_eq_rank]
    have hℬ_card : ℬfin.card = {B : Set α | M.IsBase B}.ncard := by
      have himg : fromFin '' (ℬfin : Set (Finset (Fin n))) = {B : Set α | M.IsBase B} := by
        ext B
        simp only [mem_image, ℬfin, Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq]
        refine ⟨?_, fun hB ↦ ⟨toFin B, ?_, hfrom_to B hB.subset_ground⟩⟩
        · rintro ⟨A, hA, rfl⟩; exact hA
        · rwa [hfrom_to B hB.subset_ground]
      rw [← himg, ncard_image_of_injective _ hfrom_inj, ncard_coe_finset]
    have hℬ_le : (M.rank + 1).choose M.rank ≤ ℬfin.card := by
      rw [Nat.choose_succ_self_right, hℬ_card]
      exact rank_add_one_le_ncard_isBase_of_forall_not_isColoop hM
    have hkk := Finset.kruskal_katona_lovasz_form (i := M.rank - k) (r := M.rank)
      (k := M.rank + 1) (n := n) (Nat.sub_le _ _) (Nat.le_succ _) hlt_E hℬfin_sized hℬ_le
    rw [show M.rank - (M.rank - k) = k by omega] at hkk
    have himg_ind : fromFin '' ((Finset.shadow^[M.rank - k] ℬfin : Finset (Finset (Fin n))) :
        Set (Finset (Fin n))) ⊆ {I : Set α | M.Indep I ∧ I.ncard = k} := by
      rintro I ⟨A, hA, rfl⟩
      rw [Finset.mem_coe, Finset.mem_shadow_iterate_iff_exists_sdiff] at hA
      obtain ⟨B, hB, hAB, hsdiff⟩ := hA
      simp only [ℬfin, Finset.mem_filter, Finset.mem_univ, true_and] at hB
      have hA_card : A.card = k := by
        have hBcard : B.card = M.rank := by rw [← hfrom_ncard B, hB.ncard_eq_rank]
        have hsum := Finset.card_sdiff_add_card_eq_card hAB
        omega
      refine ⟨hB.indep.subset ?_, ?_⟩
      · exact image_mono (Finset.coe_subset.mpr hAB)
      · rw [hfrom_ncard A, hA_card]
    have hncard_le : (Finset.shadow^[M.rank - k] ℬfin).card ≤
        {I : Set α | M.Indep I ∧ I.ncard = k}.ncard := by
      calc (Finset.shadow^[M.rank - k] ℬfin).card
          = (fromFin '' ((Finset.shadow^[M.rank - k] ℬfin : Finset (Finset (Fin n))) :
              Set (Finset (Fin n)))).ncard := by
            rw [ncard_image_of_injective _ hfrom_inj, ncard_coe_finset]
        _ ≤ {I : Set α | M.Indep I ∧ I.ncard = k}.ncard := ncard_le_ncard himg_ind hI_fin
    exact hkk.trans hncard_le

/-- Extended Kruskal–Katona independent-set lower bound for every `k ≠ M.rank + 1`. -/
theorem choose_rank_add_one_le_indep_ncard_of_ne
    {M : Matroid α} [M.Finite] (hM : ∀ e, ¬ M.IsColoop e)
    {k : ℕ} (hk : k ≠ M.rank + 1) :
    (M.rank + 1).choose k ≤ {I : Set α | M.Indep I ∧ I.ncard = k}.ncard := by
  rcases le_or_gt k M.rank with hle | hgt
  · exact choose_rank_add_one_le_indep_ncard_of_forall_not_isColoop hM hle
  · have hlt : M.rank + 1 < k := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    exact Nat.zero_le _

/-- Unconditional Kruskal–Katona independent-set lower bound: for every finite coloopless
matroid `M` and every `k : ℕ`, `M` has at least `M.rank.choose k` independent sets of
cardinality `k`. -/
theorem rank_choose_le_indep_ncard_of_forall_not_isColoop
    {M : Matroid α} [M.Finite] (hM : ∀ e, ¬ M.IsColoop e) (k : ℕ) :
    M.rank.choose k ≤ {I : Set α | M.Indep I ∧ I.ncard = k}.ncard := by
  rcases le_or_gt k M.rank with hle | hgt
  · exact (Nat.choose_le_choose k (Nat.le_succ M.rank)).trans
      (choose_rank_add_one_le_indep_ncard_of_forall_not_isColoop hM hle)
  · rw [Nat.choose_eq_zero_of_lt hgt]
    exact Nat.zero_le _

/-- Sharpness witness: at `k = M.rank + 1`, `(M.rank + 1).choose (M.rank + 1) = 1` exceeds the
number `0` of independent sets of size `M.rank + 1` in the finite coloopless matroid `unif 1 2`. -/
theorem not_choose_rank_add_one_le_indep_ncard_at_rank_add_one :
    let M := unif 1 2
    (∀ e, ¬ M.IsColoop e) ∧
      ¬ (M.rank + 1).choose (M.rank + 1) ≤
        {I : Set (Fin 2) | M.Indep I ∧ I.ncard = M.rank + 1}.ncard := by
  intro M
  refine ⟨fun e he ↦ ?_, fun hle ↦ ?_⟩
  · have hB : M.IsBase {e + 1} := by
      rw [unif_isBase_iff (by decide), encard_singleton, Nat.cast_one]
    have hemem : e ∈ ({e + 1} : Set (Fin 2)) := he.mem_of_isBase hB
    fin_cases e <;> simp at hemem
  · have hrk : M.rank = 1 := by simp [M]
    rw [hrk] at hle
    have hset : {I : Set (Fin 2) | M.Indep I ∧ I.ncard = 1 + 1} = ∅ := by
      ext I
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, M, unif_indep_iff]
      intro hI hcard
      rw [← (Set.toFinite I).cast_ncard_eq, hcard] at hI
      exact absurd (Nat.cast_le.mp hI) (by decide)
    rw [hset, ncard_empty, Nat.choose_self] at hle
    omega

end ColooplessKruskalKatona

/-! ### 3. Automorphism Transitivity of Dual Projective Geometries -/

end Matroid

namespace LinearEquiv

open Set Function Matroid
open scoped LinearAlgebra.Projectivization

/-- Any linear equivalence `e : V ≃ₗ[K] W` induces a bundled matroid isomorphism
`(projGeomMatroid K V).Iso (projGeomMatroid K W)`. -/
noncomputable def projGeomMatroidIso {K : Type*} [DivisionRing K]
    {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) : (projGeomMatroid K V).Iso (projGeomMatroid K W) :=
  let φ₀ : ℙ K V ≃ ℙ K W :=
    { toFun := Projectivization.map (e : V →ₗ[K] W) e.injective
      invFun := Projectivization.map (e.symm : W →ₗ[K] V) e.symm.injective
      left_inv := fun p ↦ by
        induction p using Projectivization.ind with | h v hv =>
        rw [Projectivization.map_mk, Projectivization.map_mk]
        simp [e.symm_apply_apply]
      right_inv := fun q ↦ by
        induction q using Projectivization.ind with | h w hw =>
        rw [Projectivization.map_mk, Projectivization.map_mk]
        simp [e.apply_symm_apply] }
  let φ : (projGeomMatroid K V).E ≃ (projGeomMatroid K W).E :=
    Equiv.subtypeEquiv φ₀ (fun _ ↦ Iff.rfl)
  Iso.ofForallIndep φ fun I ↦ by
    classical
    have hV : (projGeomMatroid K V).Indep ((↑) '' I) ↔
        LinearIndependent K (fun x : ↑((↑) '' I : Set (ℙ K V)) ↦ x.val.rep) :=
      projGeomMatroid_indep_iff
    have hW : (projGeomMatroid K W).Indep ((↑) '' (φ '' I)) ↔
        LinearIndependent K (fun y : ↑((↑) '' (φ '' I) : Set (ℙ K W)) ↦ y.val.rep) :=
      projGeomMatroid_indep_iff
    rw [hV, hW]
    let eI : I ≃ ↑((↑) '' I : Set (ℙ K V)) :=
      Equiv.Set.image Subtype.val I Subtype.val_injective
    let eφI : I ≃ ↑((↑) '' (φ '' I) : Set (ℙ K W)) :=
      (Equiv.Set.image φ I φ.injective).trans
        (Equiv.Set.image Subtype.val (φ '' I) Subtype.val_injective)
    rw [← linearIndependent_equiv eI, ← linearIndependent_equiv eφI]
    have hc_fun : ∀ x : I, ∃ c : Kˣ, c • e x.val.val.rep = (φ₀ x.val.val).rep := fun x ↦ by
      have hne : e x.val.val.rep ≠ 0 := e.map_ne_zero_iff.mpr x.val.val.rep_ne_zero
      have hmk : Projectivization.mk K (e x.val.val.rep) hne = φ₀ x.val.val := by
        conv_rhs => rw [← x.val.val.mk_rep]
        rfl
      obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K (e x.val.val.rep) hne
      exact ⟨c, hc.trans (by rw [hmk])⟩
    choose c hc using hc_fun
    have h1 : ((fun x : ↑((↑) '' I : Set (ℙ K V)) ↦ x.val.rep) ∘ eI) =
        fun x : I ↦ x.val.val.rep := rfl
    have h2 : ((fun y : ↑((↑) '' (φ '' I) : Set (ℙ K W)) ↦ y.val.rep) ∘ eφI) =
        fun x : I ↦ c x • e x.val.val.rep := funext fun x ↦ by
      dsimp only [Function.comp_apply, eφI, Equiv.trans_apply, Equiv.Set.image_apply, φ,
        Equiv.subtypeEquiv_apply]
      exact (hc x).symm
    rw [h1, h2]
    have he_li : LinearIndependent K (fun x : I ↦ x.val.val.rep) ↔
        LinearIndependent K (fun x : I ↦ e x.val.val.rep) :=
      (LinearMap.linearIndependent_iff (e : V →ₗ[K] W) e.ker).symm
    rw [he_li]
    refine ⟨fun h ↦ h.units_smul c, fun h ↦ ?_⟩
    convert h.units_smul (fun x ↦ (c x)⁻¹) using 1
    ext x
    exact (inv_smul_smul (c x) _).symm

/-- Image of a subset under `e.projGeomMatroidIso` is its image under `Projectivization.map`. -/
@[simp]
theorem projGeomMatroidIso_image {K : Type*} [DivisionRing K]
    {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) (X : Set (ℙ K V)) :
    e.projGeomMatroidIso.image X =
      Projectivization.map (e : V →ₗ[K] W) e.injective '' X := by
  ext y
  rw [Iso.image_def]
  simp only [projGeomMatroidIso, Iso.ofForallIndep_toEquiv, mem_image,
    mem_preimage, Subtype.exists]
  constructor
  · rintro ⟨w, hw, ⟨p, hpE, hpX, hEq⟩, rfl⟩
    refine ⟨p, hpX, ?_⟩
    exact congr_arg Subtype.val hEq
  · rintro ⟨p, hpX, rfl⟩
    exact ⟨_, mem_univ _, ⟨p, mem_univ _, hpX, rfl⟩, rfl⟩

end LinearEquiv

namespace Matroid

section ProjGeomAutomorphism

/-- Hyperplanes of `projGeomMatroid K V` (for finite-dimensional `V` over a field `K`) are
precisely the zero-loci `{p : ℙ K V | f p.rep = 0}` of nonzero dual linear functionals `f`. -/
theorem projGeomMatroid_isHyperplane_iff_exists_dual {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {H : Set (ℙ K V)} :
    (projGeomMatroid K V).IsHyperplane H ↔
      ∃ f : Module.Dual K V, f ≠ 0 ∧ H = {p : ℙ K V | f p.rep = 0} := by
  let M := projGeomMatroid K V
  rw [isHyperplane_iff_rk_add_one_eq_rank]
  refine ⟨fun ⟨hFlat, hrk⟩ ↦ ?_, ?_⟩
  · let W : Submodule K V := Submodule.span K (Projectivization.rep '' H)
    have hW_dim : Module.finrank K W + 1 = Module.finrank K V := by
      rw [← projGeomMatroid_rk_eq_finrank K V H, ← projGeomMatroid_rank_eq_finrank K V]
      exact hrk
    have hdual_dim : Module.finrank K W.dualAnnihilator = 1 := by
      have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq W
      omega
    have hne_bot : W.dualAnnihilator ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hdual_dim
      omega
    obtain ⟨f, hf_mem, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hW_le : W ≤ LinearMap.ker f := fun w hw ↦
      (Submodule.mem_dualAnnihilator f).mp hf_mem w hw
    have hrange_top : LinearMap.range f = ⊤ := by
      obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hf_ne
      rw [eq_top_iff]
      intro c _
      refine ⟨(c * (f x)⁻¹) • x, ?_⟩
      simp [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx]
    have hker_dim : Module.finrank K (LinearMap.ker f) + 1 = Module.finrank K V := by
      have h := LinearMap.finrank_range_add_finrank_ker f
      rw [hrange_top, finrank_top, Module.finrank_self] at h
      omega
    have hW_eq_ker : W = LinearMap.ker f :=
      Submodule.eq_of_le_of_finrank_eq hW_le (by omega)
    refine ⟨f, hf_ne, ?_⟩
    ext p
    have hmem : p ∈ H ↔ p ∈ M.closure H := by
      conv_lhs => rw [← hFlat.closure]
    rw [hmem, mem_projGeomMatroid_closure_iff]
    change p.rep ∈ W ↔ f p.rep = 0
    rw [hW_eq_ker, LinearMap.mem_ker]
  · rintro ⟨f, hf_ne, rfl⟩
    have hflat : M.IsFlat {p : ℙ K V | f p.rep = 0} := by
      rw [isFlat_iff_closure_eq]
      refine Subset.antisymm (fun p hp ↦ ?_) (M.subset_closure _ (subset_univ _))
      rw [mem_projGeomMatroid_closure_iff] at hp
      have hle : Submodule.span K (Projectivization.rep '' {p : ℙ K V | f p.rep = 0}) ≤
          LinearMap.ker f := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨q, hq, rfl⟩
        exact hq
      exact LinearMap.mem_ker.mp (hle hp)
    have hspan_eq : Submodule.span K (Projectivization.rep '' {p : ℙ K V | f p.rep = 0}) =
        LinearMap.ker f := by
      refine le_antisymm (Submodule.span_le.mpr ?_) fun v hv ↦ ?_
      · rintro _ ⟨q, hq, rfl⟩; exact hq
      · by_cases hv0 : v = 0
        · subst hv0; exact Submodule.zero_mem _
        · obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K v hv0
          let p := Projectivization.mk K v hv0
          have hp_mem : p ∈ {p : ℙ K V | f p.rep = 0} := by
            change f p.rep = 0
            rw [← hc, Units.smul_def, map_smul, smul_eq_mul, LinearMap.mem_ker.mp hv, mul_zero]
          have hv_eq : v = (c⁻¹ : Kˣ) • p.rep := by rw [← hc, inv_smul_smul]
          rw [hv_eq]
          exact Submodule.smul_mem _ (c⁻¹ : Kˣ).val (Submodule.subset_span ⟨p, hp_mem, rfl⟩)
    have hrange_top : LinearMap.range f = ⊤ := by
      obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hf_ne
      rw [eq_top_iff]
      intro c _
      refine ⟨(c * (f x)⁻¹) • x, ?_⟩
      simp [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx]
    refine ⟨hflat, ?_⟩
    rw [projGeomMatroid_rk_eq_finrank, hspan_eq, projGeomMatroid_rank_eq_finrank]
    have h := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange_top, finrank_top, Module.finrank_self] at h
    omega

private lemma exists_linearEquiv_comp_eq_of_dual_ne_zero {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {f₁ f₂ : Module.Dual K V} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) :
    ∃ e : V ≃ₗ[K] V, ∀ v : V, f₂ (e v) = f₁ v := by
  obtain ⟨x₁, hx₁⟩ := DFunLike.ne_iff.mp hf₁
  obtain ⟨x₂, hx₂⟩ := DFunLike.ne_iff.mp hf₂
  let v₁ : V := (f₁ x₁)⁻¹ • x₁
  let v₂ : V := (f₂ x₂)⁻¹ • x₂
  have hv₁ : f₁ v₁ = 1 := by simp [v₁, map_smul, smul_eq_mul, inv_mul_cancel₀ hx₁]
  have hv₂ : f₂ v₂ = 1 := by simp [v₂, map_smul, smul_eq_mul, inv_mul_cancel₀ hx₂]
  have hrange₁ : LinearMap.range f₁ = ⊤ := by
    rw [eq_top_iff]; intro c _; exact ⟨c • v₁, by simp [map_smul, smul_eq_mul, hv₁]⟩
  have hrange₂ : LinearMap.range f₂ = ⊤ := by
    rw [eq_top_iff]; intro c _; exact ⟨c • v₂, by simp [map_smul, smul_eq_mul, hv₂]⟩
  have hker_dim : Module.finrank K (LinearMap.ker f₁) = Module.finrank K (LinearMap.ker f₂) := by
    have h₁ := LinearMap.finrank_range_add_finrank_ker f₁
    have h₂ := LinearMap.finrank_range_add_finrank_ker f₂
    rw [hrange₁, finrank_top, Module.finrank_self] at h₁
    rw [hrange₂, finrank_top, Module.finrank_self] at h₂
    omega
  let g : LinearMap.ker f₁ ≃ₗ[K] LinearMap.ker f₂ := LinearEquiv.ofFinrankEq _ _ hker_dim
  have hk₁ : ∀ v : V, v - f₁ v • v₁ ∈ LinearMap.ker f₁ := fun v ↦ by
    simp [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, hv₁]
  have hk₂ : ∀ w : V, w - f₂ w • v₂ ∈ LinearMap.ker f₂ := fun w ↦ by
    simp [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, hv₂]
  let e : V ≃ₗ[K] V :=
    { toFun := fun v ↦ (g ⟨v - f₁ v • v₁, hk₁ v⟩ : V) + f₁ v • v₂
      invFun := fun w ↦ (g.symm ⟨w - f₂ w • v₂, hk₂ w⟩ : V) + f₂ w • v₁
      map_add' := fun u v ↦ by
        have hsub : (u + v) - f₁ (u + v) • v₁ =
            (u - f₁ u • v₁) + (v - f₁ v • v₁) := by
          rw [map_add, add_smul]; abel
        have hg_eq : (g ⟨(u + v) - f₁ (u + v) • v₁, hk₁ (u + v)⟩ : V) =
            (g ⟨u - f₁ u • v₁, hk₁ u⟩ : V) + (g ⟨v - f₁ v • v₁, hk₁ v⟩ : V) := by
          have h1 : (⟨(u + v) - f₁ (u + v) • v₁, hk₁ (u + v)⟩ : LinearMap.ker f₁) =
              ⟨u - f₁ u • v₁, hk₁ u⟩ + ⟨v - f₁ v • v₁, hk₁ v⟩ := Subtype.ext hsub
          rw [h1, map_add]; rfl
        rw [hg_eq, map_add, add_smul]
        abel
      map_smul' := fun c v ↦ by
        have hsub : c • v - f₁ (c • v) • v₁ = c • (v - f₁ v • v₁) := by
          rw [map_smul, smul_eq_mul, mul_smul, smul_sub]
        have hg_eq : (g ⟨c • v - f₁ (c • v) • v₁, hk₁ (c • v)⟩ : V) =
            c • (g ⟨v - f₁ v • v₁, hk₁ v⟩ : V) := by
          have h1 : (⟨c • v - f₁ (c • v) • v₁, hk₁ (c • v)⟩ : LinearMap.ker f₁) =
              c • ⟨v - f₁ v • v₁, hk₁ v⟩ := Subtype.ext hsub
          rw [h1, map_smul]; rfl
        rw [hg_eq, RingHom.id_apply, smul_add, map_smul, smul_eq_mul, mul_smul]
      left_inv := fun v ↦ by
        let w : V := (g ⟨v - f₁ v • v₁, hk₁ v⟩ : V) + f₁ v • v₂
        have hf2_w : f₂ w = f₁ v := by
          have hgker : f₂ (g ⟨v - f₁ v • v₁, hk₁ v⟩ : V) = 0 :=
            LinearMap.mem_ker.mp (g ⟨v - f₁ v • v₁, hk₁ v⟩).property
          change f₂ ((g ⟨v - f₁ v • v₁, hk₁ v⟩ : V) + f₁ v • v₂) = f₁ v
          rw [map_add, hgker, zero_add, map_smul, smul_eq_mul, hv₂, mul_one]
        have hsub_eq : (⟨w - f₂ w • v₂, hk₂ w⟩ : LinearMap.ker f₂) =
            g ⟨v - f₁ v • v₁, hk₁ v⟩ := Subtype.ext (by simp [w, hf2_w])
        change (g.symm ⟨w - f₂ w • v₂, hk₂ w⟩ : V) + f₂ w • v₁ = v
        rw [hsub_eq, g.symm_apply_apply, hf2_w]
        exact sub_add_cancel v (f₁ v • v₁)
      right_inv := fun w ↦ by
        let v : V := (g.symm ⟨w - f₂ w • v₂, hk₂ w⟩ : V) + f₂ w • v₁
        have hf1_v : f₁ v = f₂ w := by
          have hgker : f₁ (g.symm ⟨w - f₂ w • v₂, hk₂ w⟩ : V) = 0 :=
            LinearMap.mem_ker.mp (g.symm ⟨w - f₂ w • v₂, hk₂ w⟩).property
          change f₁ ((g.symm ⟨w - f₂ w • v₂, hk₂ w⟩ : V) + f₂ w • v₁) = f₂ w
          rw [map_add, hgker, zero_add, map_smul, smul_eq_mul, hv₁, mul_one]
        have hsub_eq : (⟨v - f₁ v • v₁, hk₁ v⟩ : LinearMap.ker f₁) =
            g.symm ⟨w - f₂ w • v₂, hk₂ w⟩ := Subtype.ext (by simp [v, hf1_v])
        change (g ⟨v - f₁ v • v₁, hk₁ v⟩ : V) + f₁ v • v₂ = w
        rw [hsub_eq, g.apply_symm_apply, hf1_v]
        exact sub_add_cancel w (f₂ w • v₂) }
  refine ⟨e, fun v ↦ ?_⟩
  have hgker : f₂ (g ⟨v - f₁ v • v₁, hk₁ v⟩ : V) = 0 :=
    LinearMap.mem_ker.mp (g ⟨v - f₁ v • v₁, hk₁ v⟩).property
  change f₂ ((g ⟨v - f₁ v • v₁, hk₁ v⟩ : V) + f₁ v • v₂) = f₁ v
  rw [map_add, hgker, zero_add, map_smul, smul_eq_mul, hv₂, mul_one]

/-- Any two hyperplanes `H₁, H₂` of `projGeomMatroid K V` (with `FiniteDimensional K V` over a
field `K`) are realized as zero-loci of nonzero dual linear functionals `f₁, f₂` intertwined by
a linear equivalence `e : V ≃ₗ[K] V` whose induced matroid automorphism maps `H₁` onto `H₂`. -/
theorem projGeomMatroid_isHyperplane_exists_dual_linearEquiv {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {H₁ H₂ : Set (ℙ K V)}
    (hH₁ : (projGeomMatroid K V).IsHyperplane H₁)
    (hH₂ : (projGeomMatroid K V).IsHyperplane H₂) :
    ∃ (f₁ f₂ : Module.Dual K V) (e : V ≃ₗ[K] V),
      f₁ ≠ 0 ∧ f₂ ≠ 0 ∧
      H₁ = {p : ℙ K V | f₁ p.rep = 0} ∧ H₂ = {p : ℙ K V | f₂ p.rep = 0} ∧
      (∀ v, f₂ (e v) = f₁ v) ∧ e.projGeomMatroidIso.image H₁ = H₂ := by
  obtain ⟨f₁, hf₁, rfl⟩ := projGeomMatroid_isHyperplane_iff_exists_dual.mp hH₁
  obtain ⟨f₂, hf₂, rfl⟩ := projGeomMatroid_isHyperplane_iff_exists_dual.mp hH₂
  obtain ⟨e, he⟩ := exists_linearEquiv_comp_eq_of_dual_ne_zero hf₁ hf₂
  refine ⟨f₁, f₂, e, hf₁, hf₂, rfl, rfl, he, ?_⟩
  rw [e.projGeomMatroidIso_image]
  ext q
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hne : e p.rep ≠ 0 := e.map_ne_zero_iff.mpr p.rep_ne_zero
    have hmk : Projectivization.mk K (e p.rep) hne =
        Projectivization.map (e : V →ₗ[K] V) e.injective p := by
      conv_rhs => rw [← p.mk_rep]
      rfl
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K (e p.rep) hne
    rw [hmk] at hc
    rw [← hc, Units.smul_def, map_smul, smul_eq_mul, he p.rep, hp, mul_zero]
  · intro hq
    refine ⟨Projectivization.map (e.symm : V →ₗ[K] V) e.symm.injective q, ?_, ?_⟩
    · have hne : e.symm q.rep ≠ 0 := e.symm.map_ne_zero_iff.mpr q.rep_ne_zero
      have hmk : Projectivization.mk K (e.symm q.rep) hne =
          Projectivization.map (e.symm : V →ₗ[K] V) e.symm.injective q := by
        conv_rhs => rw [← q.mk_rep]
        rfl
      obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K (e.symm q.rep) hne
      rw [hmk] at hc
      rw [← hc, Units.smul_def, map_smul, smul_eq_mul, ← he (e.symm q.rep),
        e.apply_symm_apply, hq, mul_zero]
    · induction q using Projectivization.ind with | h v hv =>
      rw [Projectivization.map_mk, Projectivization.map_mk]
      simp [e.apply_symm_apply]

/-- Automorphism transitivity on hyperplanes of `projGeomMatroid K V`. -/
theorem projGeomMatroid_isHyperplane_transitive {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {H₁ H₂ : Set (ℙ K V)}
    (hH₁ : (projGeomMatroid K V).IsHyperplane H₁)
    (hH₂ : (projGeomMatroid K V).IsHyperplane H₂) :
    ∃ φ : (projGeomMatroid K V).Iso (projGeomMatroid K V), φ.image H₁ = H₂ := by
  obtain ⟨_, _, e, _, _, _, _, _, he⟩ :=
    projGeomMatroid_isHyperplane_exists_dual_linearEquiv hH₁ hH₂
  exact ⟨e.projGeomMatroidIso, he⟩

/-- **Circuit Transitivity of Dual Projective Geometries**: for any field `K`, finite-dimensional
`K`-vector space `V`, and any two circuits `C₁, C₂` of `(projGeomMatroid K V)✶`, there exists an
automorphism `φ` of `(projGeomMatroid K V)✶` mapping `C₁` onto `C₂`. -/
theorem projGeomMatroid_dual_isCircuit_transitive {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {C₁ C₂ : Set (ℙ K V)}
    (hC₁ : (projGeomMatroid K V)✶.IsCircuit C₁)
    (hC₂ : (projGeomMatroid K V)✶.IsCircuit C₂) :
    ∃ φ : (projGeomMatroid K V)✶.Iso (projGeomMatroid K V)✶, φ.image C₁ = C₂ := by
  have hK₁ : (projGeomMatroid K V).IsCocircuit C₁ := hC₁
  have hK₂ : (projGeomMatroid K V).IsCocircuit C₂ := hC₂
  obtain ⟨hH₁, _⟩ := isCocircuit_iff_compl_isHyperplane.mp hK₁
  obtain ⟨hH₂, _⟩ := isCocircuit_iff_compl_isHyperplane.mp hK₂
  rw [projGeomMatroid_ground] at hH₁ hH₂
  obtain ⟨ψ, hψ⟩ := projGeomMatroid_isHyperplane_transitive hH₁ hH₂
  refine ⟨ψ.dual, ?_⟩
  have hC₁_eq : C₁ = Set.univ \ (Set.univ \ C₁) := (sdiff_sdiff_cancel_left (subset_univ C₁)).symm
  have hC₂_eq : C₂ = Set.univ \ (Set.univ \ C₂) := (sdiff_sdiff_cancel_left (subset_univ C₂)).symm
  rw [Iso.dual_image, hC₁_eq, ψ.image_sdiff, ← projGeomMatroid_ground K V, ψ.image_ground,
    projGeomMatroid_ground, hψ, ← hC₂_eq]

/-- Non-vacuity witness: the dual Fano matroid `(projGeomMatroid (ZMod 2) (Fin 3 → ZMod 2))✶`
has distinct 4-element circuits and an explicit automorphism mapping one onto the other. -/
theorem projGeomMatroid_dual_fano_circuit_witness :
    let F := projGeomMatroid (ZMod 2) (Fin 3 → ZMod 2)
    let C₁ : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2)) :=
      {p | (p.rep 0 : ZMod 2) ≠ 0}
    let C₂ : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2)) :=
      {p | (p.rep 1 : ZMod 2) ≠ 0}
    F✶.IsCircuit C₁ ∧ F✶.IsCircuit C₂ ∧ C₁ ≠ C₂ ∧
      ∃ φ : F✶.Iso F✶, φ.image C₁ = C₂ := by
  intro F C₁ C₂
  let f₁ : Module.Dual (ZMod 2) (Fin 3 → ZMod 2) := LinearMap.proj 0
  let f₂ : Module.Dual (ZMod 2) (Fin 3 → ZMod 2) := LinearMap.proj 1
  have hf₁ : f₁ ≠ 0 := fun h ↦ by
    have := congr_arg (fun g : Module.Dual (ZMod 2) (Fin 3 → ZMod 2) ↦ g (Pi.single 0 1)) h
    simp [f₁] at this
  have hf₂ : f₂ ≠ 0 := fun h ↦ by
    have := congr_arg (fun g : Module.Dual (ZMod 2) (Fin 3 → ZMod 2) ↦ g (Pi.single 1 1)) h
    simp [f₂] at this
  have hH₁ : F.IsHyperplane (Set.univ \ C₁) := by
    rw [projGeomMatroid_isHyperplane_iff_exists_dual]
    refine ⟨f₁, hf₁, ?_⟩
    ext p
    simp [C₁, f₁]
  have hH₂ : F.IsHyperplane (Set.univ \ C₂) := by
    rw [projGeomMatroid_isHyperplane_iff_exists_dual]
    refine ⟨f₂, hf₂, ?_⟩
    ext p
    simp [C₂, f₂]
  have hC₁ : F✶.IsCircuit C₁ :=
    (isCocircuit_iff_compl_isHyperplane.mpr ⟨hH₁, subset_univ _⟩).isCircuit
  have hC₂ : F✶.IsCircuit C₂ :=
    (isCocircuit_iff_compl_isHyperplane.mpr ⟨hH₂, subset_univ _⟩).isCircuit
  have hne : C₁ ≠ C₂ := fun hEq ↦ by
    let v₀ : Fin 3 → ZMod 2 := ![(1 : ZMod 2), 0, 0]
    have h0ne : v₀ ≠ 0 := by
      intro h
      have h0 := congr_fun h 0
      simp [v₀] at h0
    let p₀ := Projectivization.mk (ZMod 2) v₀ h0ne
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep (ZMod 2) v₀ h0ne
    have hp₀₁ : p₀ ∈ C₁ := by
      change p₀.rep 0 ≠ 0
      rw [← hc]
      simp [v₀, Units.smul_def, Units.ne_zero c]
    have hp₀₂ : p₀ ∉ C₂ := by
      change ¬ p₀.rep 1 ≠ 0
      rw [← hc]
      simp [v₀]
    exact hp₀₂ (hEq ▸ hp₀₁)
  exact ⟨hC₁, hC₂, hne, projGeomMatroid_dual_isCircuit_transitive hC₁ hC₂⟩

end ProjGeomAutomorphism

end Matroid
