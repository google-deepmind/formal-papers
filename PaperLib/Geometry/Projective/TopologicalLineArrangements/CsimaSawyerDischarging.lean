module

public import PaperLib.Geometry.Projective.TopologicalLineArrangements.BadLeftSweep
public import PaperLib.Geometry.Projective.TopologicalLineArrangements.SmallCases

import PaperLib.Geometry.Projective.TopologicalLineArrangements.SemicircleBounds

/-!
# Csima–Sawyer Discharging Argument and Full Proof

This module completes the unconditional proof of the Csima–Sawyer inequality
$6 |\mathcal{A}| \le 13\, t_2(\mathcal{A})$ for every finite non-pencil crossing pseudoline
arrangement $\mathcal{A}$ not combinatorially isomorphic to the $7$-line Kelly–Moser configuration
`LineArrangement.kellyMoserArrangement`, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Proof outline

1. **Discharging for $|\mathcal{A}| \ge 8$ (non-near-pencil)**
   (`csima_sawyer_of_eight_le_not_nearPencil`):
   Let $B \subseteq \mathcal{A}$ be the set of BAD lines ($t_2(L) = 2$ and $a_2(L) = 0$). By
   `not_adjacent_bad_lines`, the pairs of ordinary vertices on distinct BAD lines are pairwise
   disjoint, yielding $2 |B| \le t_2(\mathcal{A})$. Combining the semicircle lower bounds
   ($t_2(L) = 0 \Rightarrow a_2(L) \ge 3$, $t_2(L) = 1 \Rightarrow a_2(L) \ge 2$) with the global
   identities $\sum_{L} t_2(L) = 2 t_2(\mathcal{A})$ and $\sum_{L} a_2(L) \le 4 t_2(\mathcal{A})$,
   every line satisfies $6 \le 2 t_2(L) + 2 a_2(L) + 2 \mathbf{1}_{L \in B}$, so summing over
   $L \in \mathcal{A}$ yields
   $6 |\mathcal{A}| \le 4 t_2(\mathcal{A}) + 8 t_2(\mathcal{A}) + t_2(\mathcal{A})
   = 13 t_2(\mathcal{A})$.
2. **Small and near-pencil cases** (`csima_sawyer_projPlane`):
   Combine with `csima_sawyer_of_ncard_le_six`, `csima_sawyer_of_ncard_eq_seven`, and
   `csima_sawyer_of_nearPencil`.
3. **Topological transport** (`csima_sawyer_crossing_pseudoline_bound_proof`):
   Transport along a homeomorphism $X \simeq_t \mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ from
   `TopologicalSpace.IsCrossingPseudolineArrangement.nonempty_homeomorph_projectivization`.

## References

- J. Csima and E. T. Sawyer, *There exist $6n/13$ ordinary points*, Discrete Comput. Geom. **9**
  (1993), 187–202, DOI `10.1007/BF02189318`.
- L. M. Kelly and W. O. J. Moser, *On the number of ordinary lines determined by $n$ points*,
  Canad. J. Math. **10** (1958), 210–219, DOI `10.4153/CJM-1958-024-6`.
* Lamar Chidiac, Winfried Hochstättler, *Independent Hyperplanes in Oriented Paving Matroids*,
  arXiv:2101.12290 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped LinearAlgebra.Projectivization
open Set LineArrangement

namespace PaperLib.LineArrangement

section DischargingProof

/-- **Csima–Sawyer discharging inequality for $|\mathcal{A}| \ge 8$ (non-near-pencil)**:
$6 |\mathcal{A}| \le 13\, t_2(\mathcal{A})$. -/
theorem csima_sawyer_of_eight_le_not_nearPencil
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))}
    (hfin : 𝒜.Finite) (hcross : TopologicalSpace.IsCrossingPseudolineArrangement 𝒜)
    (hnotp : ¬ IsPencil 𝒜) (h8 : 8 ≤ 𝒜.ncard)
    (hnotnp : ∀ p ∈ vertices 𝒜, multiplicity 𝒜 p < 𝒜.ncard - 1) :
    6 * 𝒜.ncard ≤ 13 * pointCountOfMultiplicity 𝒜 2 := by
  classical
  let A : Finset (Set (ℙ ℝ (Fin 3 → ℝ))) := hfin.toFinset
  have hA_card : A.card = 𝒜.ncard := by
    rw [← Set.ncard_coe_finset A]; congr 1; exact hfin.coe_toFinset
  let B : Finset (Set (ℙ ℝ (Fin 3 → ℝ))) :=
    A.filter fun L ↦ ordinaryCountOn 𝒜 L = 2 ∧ apexTriangleCount 𝒜 L = 0
  have hVfin : (verticesOfMultiplicity 𝒜 2).Finite :=
    (finite_vertices hfin hcross.isLineArrangement).subset
      (verticesOfMultiplicity_subset_vertices 𝒜 2)
  let V2 : Finset (ℙ ℝ (Fin 3 → ℝ)) := hVfin.toFinset
  have hV2_card : V2.card = pointCountOfMultiplicity 𝒜 2 := by
    rw [pointCountOfMultiplicity_def, ← Set.ncard_coe_finset V2]
    congr 1; exact hVfin.coe_toFinset
  let ordOn : Set (ℙ ℝ (Fin 3 → ℝ)) → Finset (ℙ ℝ (Fin 3 → ℝ)) :=
    fun L ↦ V2.filter fun v ↦ v ∈ L
  have hord_card : ∀ L, (ordOn L).card = ordinaryCountOn 𝒜 L := fun L ↦ by
    rw [ordinaryCountOn_def, ← Set.ncard_coe_finset (ordOn L)]
    congr 1; ext v
    simp only [ordOn, Finset.mem_coe, Finset.mem_filter, V2, Set.Finite.mem_toFinset,
      mem_verticesOfMultiplicity_iff, mem_ordinaryVerticesOn_iff, and_assoc]
  have hdisj : Set.PairwiseDisjoint (↑B : Set _) ordOn := by
    intro L₁ hL₁B L₂ hL₂B hne
    rw [Function.onFun_apply, Finset.disjoint_left]
    intro q hq1 hq2
    simp only [Finset.mem_coe, B, Finset.mem_filter, A, Set.Finite.mem_toFinset] at hL₁B hL₂B
    simp only [ordOn, Finset.mem_filter, V2, Set.Finite.mem_toFinset,
      mem_verticesOfMultiplicity_iff] at hq1 hq2
    exact not_adjacent_bad_lines hfin hcross hnotp h8 hnotnp
      hL₁B.1 hL₂B.1 hne hq1.2 hq2.2 hq1.1.2 hL₁B.2.1 hL₁B.2.2 hL₂B.2.1 hL₂B.2.2
  have h2B_le : 2 * B.card ≤ pointCountOfMultiplicity 𝒜 2 := by
    have hsub : B.biUnion ordOn ⊆ V2 := by
      intro q hq
      obtain ⟨L, -, hqL⟩ := Finset.mem_biUnion.mp hq
      exact (Finset.mem_filter.mp hqL).1
    have hcard_u : (B.biUnion ordOn).card = ∑ L ∈ B, (ordOn L).card :=
      Finset.card_biUnion hdisj
    have hsum2 : ∑ L ∈ B, (ordOn L).card = 2 * B.card := by
      have hconst : ∀ L ∈ B, (ordOn L).card = 2 := fun L hL ↦ by
        rw [hord_card L]
        exact (Finset.mem_filter.mp hL).2.1
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hV2_card, ← hsum2, ← hcard_u]
    exact Finset.card_le_card hsub
  have hpt : ∀ L ∈ A,
      6 ≤ 2 * ordinaryCountOn 𝒜 L + 2 * apexTriangleCount 𝒜 L + if L ∈ B then 2 else 0 := by
    intro L hLA
    have hL : L ∈ 𝒜 := hfin.mem_toFinset.mp hLA
    by_cases hLB : L ∈ B
    · simp only [hLB, ite_true]
      have ht2 := (Finset.mem_filter.mp hLB).2.1
      omega
    · simp only [hLB, ite_false]
      have hnot_bad : ¬ (ordinaryCountOn 𝒜 L = 2 ∧ apexTriangleCount 𝒜 L = 0) := fun h ↦
        hLB (Finset.mem_filter.mpr ⟨hLA, h⟩)
      match ht : ordinaryCountOn 𝒜 L with
      | 0 =>
        have h3 := three_le_apexTriangleCount_of_ordinaryCountOn_eq_zero hfin hcross hnotp hL ht
        omega
      | 1 =>
        have h2 := two_le_apexTriangleCount_of_ordinaryCountOn_eq_one hfin hcross hnotp hL ht
        omega
      | 2 =>
        have ha : apexTriangleCount 𝒜 L ≠ 0 := fun ha0 ↦ hnot_bad ⟨ht, ha0⟩
        omega
      | n + 3 => omega
  have hsum_le : 6 * 𝒜.ncard ≤
      ∑ L ∈ A, (2 * ordinaryCountOn 𝒜 L + 2 * apexTriangleCount 𝒜 L + if L ∈ B then 2 else 0) := by
    calc 6 * 𝒜.ncard = ∑ _L ∈ A, 6 := by rw [Finset.sum_const, smul_eq_mul, mul_comm, hA_card]
      _ ≤ _ := Finset.sum_le_sum hpt
  have hsum_ord : ∑ L ∈ A, ordinaryCountOn 𝒜 L = 2 * pointCountOfMultiplicity 𝒜 2 :=
    sum_ordinaryCountOn_eq_two_mul_t2 hfin hcross.isLineArrangement
  have hsum_apex : ∑ L ∈ A, apexTriangleCount 𝒜 L ≤ 4 * pointCountOfMultiplicity 𝒜 2 :=
    sum_apexTriangleCount_le_four_mul_t2 hfin hcross
  have hsum_B : ∑ L ∈ A, (if L ∈ B then 2 else 0) = 2 * B.card := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ A),
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hsplit :
      ∑ L ∈ A, (2 * ordinaryCountOn 𝒜 L + 2 * apexTriangleCount 𝒜 L + if L ∈ B then 2 else 0) =
        2 * (∑ L ∈ A, ordinaryCountOn 𝒜 L) + 2 * (∑ L ∈ A, apexTriangleCount 𝒜 L) +
          ∑ L ∈ A, (if L ∈ B then 2 else 0) := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsplit, hsum_ord, hsum_B] at hsum_le
  omega

/-- Csima–Sawyer bound in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ for every finite non-pencil
crossing pseudoline arrangement not combinatorially isomorphic to `kellyMoserArrangement`. -/
theorem csima_sawyer_projPlane
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))}
    (hfin : 𝒜.Finite) (hcross : TopologicalSpace.IsCrossingPseudolineArrangement 𝒜)
    (hnotp : ¬ IsPencil 𝒜) (hnotkm : ¬ IsCombIso 𝒜 kellyMoserArrangement) :
    6 * 𝒜.ncard ≤ 13 * pointCountOfMultiplicity 𝒜 2 := by
  have h3 : 3 ≤ 𝒜.ncard := by
    by_contra! hlt
    have h012 : 𝒜.ncard = 0 ∨ 𝒜.ncard = 1 ∨ 𝒜.ncard = 2 := by omega
    rcases h012 with h0 | h1 | h2
    · have hemp : 𝒜 = ∅ := (Set.ncard_eq_zero hfin).mp h0
      let p : ℙ ℝ (Fin 3 → ℝ) := Projectivization.mk ℝ (![0, 0, 1] : Fin 3 → ℝ) (by simp)
      refine hnotp (isPencil_iff.mpr ⟨p, fun L hL ↦ ?_⟩)
      rw [hemp] at hL; exact False.elim hL
    · obtain ⟨L, hL_eq⟩ := Set.ncard_eq_one.mp h1
      have hL_mem : L ∈ 𝒜 := by rw [hL_eq]; exact Set.mem_singleton L
      obtain ⟨p, hp⟩ := (hcross.isTopologicalLineArrangement.isPseudoline hL_mem).nonempty
      refine hnotp (isPencil_iff.mpr ⟨p, fun M hM ↦ ?_⟩)
      rw [hL_eq, Set.mem_singleton_iff] at hM; exact hM ▸ hp
    · have := three_le_ncard_of_not_isPencil hcross.isLineArrangement (by omega) hnotp
      omega
  by_cases hle6 : 𝒜.ncard ≤ 6
  · exact csima_sawyer_of_ncard_le_six hfin hcross.isTopologicalLineArrangement (by omega)
      hnotp hle6
  · by_cases h7 : 𝒜.ncard = 7
    · exact csima_sawyer_of_ncard_eq_seven hfin hcross.isTopologicalLineArrangement hnotp h7 hnotkm
    · have h8 : 8 ≤ 𝒜.ncard := by omega
      by_cases hnp : ∃ p ∈ vertices 𝒜, 𝒜.ncard - 1 ≤ multiplicity 𝒜 p
      · obtain ⟨p, hpv, hpm⟩ := hnp
        have hlt_n : multiplicity 𝒜 p < 𝒜.ncard := by
          by_contra hge
          have hsub : {L ∈ 𝒜 | p ∈ L} ⊆ 𝒜 := fun _ h ↦ h.1
          have hcard : 𝒜.ncard ≤ ({L ∈ 𝒜 | p ∈ L}).ncard := by
            rw [← multiplicity_def]; omega
          have heq := Set.eq_of_subset_of_ncard_le hsub hcard hfin
          refine hnotp (isPencil_iff.mpr ⟨p, fun L hL ↦ ?_⟩)
          rw [← heq] at hL; exact hL.2
        exact csima_sawyer_of_nearPencil hfin hcross.isLineArrangement h3 hpv (by omega)
      · push Not at hnp
        exact csima_sawyer_of_eight_le_not_nearPencil hfin hcross hnotp h8 hnp

private lemma isCombIso_image_homeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (𝒜 : Set (Set X)) :
    IsCombIso 𝒜 ((Set.image ⇑e) '' 𝒜) := by
  let ℬ : Set (Set Y) := (Set.image ⇑e) '' 𝒜
  have he_inj : Function.Injective (Set.image ⇑e) := Set.image_injective.mpr e.injective
  have hV_iff : ∀ p : X, p ∈ vertices 𝒜 ↔ e p ∈ vertices ℬ := by
    intro p
    simp only [mem_vertices_iff, ℬ, Set.mem_image]
    constructor
    · rintro ⟨L₁, hL₁, L₂, hL₂, hne, hp1, hp2⟩
      exact ⟨e '' L₁, ⟨L₁, hL₁, rfl⟩, e '' L₂, ⟨L₂, hL₂, rfl⟩, fun h ↦ hne (he_inj h),
        ⟨p, hp1, rfl⟩, ⟨p, hp2, rfl⟩⟩
    · rintro ⟨M₁, ⟨L₁, hL₁, rfl⟩, M₂, ⟨L₂, hL₂, rfl⟩, hne, ⟨p₁, hp1, he1⟩, ⟨p₂, hp2, he2⟩⟩
      have h1 : p₁ = p := e.injective he1
      have h2 : p₂ = p := e.injective he2
      exact ⟨L₁, hL₁, L₂, hL₂, fun h ↦ hne (by rw [h]), h1 ▸ hp1, h2 ▸ hp2⟩
  rw [isCombIso_def]
  exact ⟨
    { toFun := fun L ↦ ⟨e '' L.val, ⟨L.val, L.property, rfl⟩⟩
      invFun := fun M ↦ ⟨e.symm '' M.val, by
        obtain ⟨L, hL, hML⟩ := M.property
        have heq : e.symm '' M.val = L := by
          rw [← hML, ← Set.image_comp]; ext x; simp
        rwa [heq]⟩
      left_inv := fun L ↦ Subtype.ext (by change e.symm '' (e '' L.val) = L.val; ext x; simp)
      right_inv := fun M ↦ Subtype.ext (by change e '' (e.symm '' M.val) = M.val; ext y; simp) },
    { toFun := fun v ↦ ⟨e v.val, (hV_iff v.val).mp v.property⟩
      invFun := fun w ↦ ⟨e.symm w.val, (hV_iff (e.symm w.val)).mpr (by simp)⟩
      left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.val)
      right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.val) },
    fun v L ↦ by
      change v.val ∈ L.val ↔ e v.val ∈ e '' L.val
      exact (e.injective.mem_set_image).symm⟩

/-- **Csima–Sawyer bound for crossing pseudoline arrangements** on any topological space `X`. -/
theorem csima_sawyer_crossing_pseudoline_bound_proof
    {X : Type*} [TopologicalSpace X] {𝒜 : Set (Set X)}
    (hfin : 𝒜.Finite)
    (hcross : TopologicalSpace.IsCrossingPseudolineArrangement 𝒜)
    (hnotp : ¬ IsPencil 𝒜)
    (hnotkm : ¬ IsCombIso 𝒜 kellyMoserArrangement) :
    6 * 𝒜.ncard ≤ 13 * pointCountOfMultiplicity 𝒜 2 := by
  obtain ⟨e⟩ := hcross.nonempty_homeomorph_projectivization
  let ℬ : Set (Set (ℙ ℝ (Fin 3 → ℝ))) := (Set.image ⇑e) '' 𝒜
  have hiso : IsCombIso 𝒜 ℬ := isCombIso_image_homeomorph e 𝒜
  have hfinℬ : ℬ.Finite := hfin.image _
  have hcrossℬ : TopologicalSpace.IsCrossingPseudolineArrangement ℬ :=
    Homeomorph.isCrossingPseudolineArrangement_image e hcross
  have hnotpℬ : ¬ IsPencil ℬ := by
    intro hp
    obtain ⟨q, hq⟩ := isPencil_iff.mp hp
    refine hnotp (isPencil_iff.mpr ⟨e.symm q, fun L hL ↦ ?_⟩)
    obtain ⟨x, hxL, hxq⟩ := hq (e '' L) ⟨L, hL, rfl⟩
    have : x = e.symm q := by rw [← hxq, e.symm_apply_apply]
    exact this ▸ hxL
  have hnotkmℬ : ¬ IsCombIso ℬ kellyMoserArrangement :=
    fun h ↦ hnotkm (hiso.trans h)
  rw [hiso.ncard_eq, hiso.pointCountOfMultiplicity_eq 2]
  exact csima_sawyer_projPlane hfinℬ hcrossℬ hnotpℬ hnotkmℬ

end DischargingProof

end PaperLib.LineArrangement

end
