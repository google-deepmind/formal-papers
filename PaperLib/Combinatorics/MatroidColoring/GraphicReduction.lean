/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.MatroidColoring.ListColoring
public import PaperLib.Combinatorics.StructuralDecomposition.RegularMatroid

/-!
# Graphic Matroid Partition-Matroid Reductions and Intersection List Coloring

Unit-capacity partition-matroid reductions of finite colorable graphic matroids and list-coloring
bounds for the intersection of a graphic matroid with a partition matroid.

Given a finite `k`-colorable multigraph cycle matroid `M(G)`, every nonempty induced subgraph of
`G` has a vertex of degree at most `2 * k - 1`, so iteratively peeling minimum-degree vertices
assigns each edge to one of its endpoints with at most `2 * k - 1` edges per vertex while ensuring
that selecting at most one edge per vertex yields an acyclic edge set. Consequently, `M(G)` admits a
`(2 * k - 1)`-colorable unit-capacity partition-matroid reduction (the Bérczi--Schwarcz--Yamaguchi
reduction theorem). Combining this with the unit-capacity reduction for partition matroids and
Galvin's theorem yields `χ_ℓ(M₁, M₂) ≤ max (2 * χ(M₁) - 1) (χ(M₂)) ≤ 2 * χ(M₁, M₂) - 1` whenever
`M₁` is finite loopless graphic and `M₂` is loopless partition on the same ground set.

## Main declarations

- Unit-capacity coloring helpers:
  `Matroid.partitionMatroid_one_colorable_of_ncard_le`,
  `Matroid.IsUnitPartitionMatroid.colorable_of_block_ncard_le`.
- Graph degeneracy and peeling edge assignment:
  `Graph.exists_induce_degree_le_of_cycleMatroid_colorable`,
  `Graph.exists_edge_assignment_of_forall_induce_degree_le`.
- Graphic unit-capacity partition-matroid reduction:
  `Graph.cycleMatroid_exists_isUnitPartitionMatroid_reduction`,
  `Matroid.IsGraphic.exists_isUnitPartitionMatroid_reduction`.
- Graphic + partition matroid list-coloring bounds:
  `Matroid.IsGraphic.isCommonChoosable_of_isPartitionMatroid`,
  `Matroid.IsGraphic.commonListChromaticNumber_le_of_isPartitionMatroid`,
  `Matroid.IsGraphic.commonListChromaticNumber_toNat_le_chain`.
- Non-vacuity and loop-obstruction witnesses:
  `Matroid.completeFour_cycleMatroid_reduction_witness`,
  `Matroid.completeFour_freeOn_commonListColoring_witness`,
  `Matroid.bouquet_singleton_cycleMatroid_loop_witness`.

## References

* Bence Garami, *A note on the list chromatic number of two matroids*, arXiv:2610.07318 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Function
open scoped Graph Matroid

namespace Matroid

/-! ### 1. Unit-Capacity Partition-Matroid Coloring Helpers -/

section UnitPartitionColoring

/-- A finite unit-capacity partition matroid `partitionMatroid E P (fun _ ↦ 1) hP` whose blocks
cover `E` and each intersect `E` in at most `m` elements is `m`-colorable. -/
theorem partitionMatroid_one_colorable_of_ncard_le {α ι : Type*} {E : Set α}
    {P : ι → Set α} {hP : Pairwise (Disjoint on P)} {m : ℕ}
    [(partitionMatroid E P (fun _ ↦ 1) hP).Finite]
    (hcov : E ⊆ ⋃ i, P i) (hcard : ∀ i, (E ∩ P i).ncard ≤ m) :
    (partitionMatroid E P (fun _ ↦ 1) hP).Colorable m := by
  classical
  let N := partitionMatroid E P (fun _ ↦ 1) hP
  have hEfin : E.Finite := partitionMatroid_ground E P (fun _ ↦ 1) hP ▸ N.ground_finite
  have hEP_fin (i : ι) : (E ∩ P i).Finite := hEfin.subset inter_subset_left
  let σ : (i : ι) → ↑(E ∩ P i) ≃ Fin (E ∩ P i).ncard := fun i ↦
    let _ : Fintype ↑(E ∩ P i) := (hEP_fin i).fintype
    Fintype.equivFinOfCardEq (by rw [ncard_eq_toFinset_card']; simp)
  let idx : E → ι := fun x ↦ Classical.choose (mem_iUnion.mp (hcov x.property))
  have hidx (x : E) : x.val ∈ P (idx x) := Classical.choose_spec (mem_iUnion.mp (hcov x.property))
  let Is : Fin m → Set α := fun j ↦
    {e : α | ∃ he : e ∈ E, (σ (idx ⟨e, he⟩) ⟨e, he, hidx ⟨e, he⟩⟩).val = j.val}
  refine ⟨Is, fun j ↦ ?_, ?_⟩
  · rw [partitionMatroid_indep_iff_of_subset hcov]
    refine ⟨fun _ ⟨he, _⟩ ↦ he, fun i ↦ ?_⟩
    rw [Nat.cast_one, encard_le_one_iff]
    rintro x₁ x₂ ⟨⟨hx₁E, hx₁j⟩, hx₁P⟩ ⟨⟨hx₂E, hx₂j⟩, hx₂P⟩
    have hi₁ : idx ⟨x₁, hx₁E⟩ = i := by
      by_contra hne
      exact (hP hne).le_bot ⟨hidx ⟨x₁, hx₁E⟩, hx₁P⟩
    have hi₂ : idx ⟨x₂, hx₂E⟩ = i := by
      by_contra hne
      exact (hP hne).le_bot ⟨hidx ⟨x₂, hx₂E⟩, hx₂P⟩
    have hσ (k : ι) (hk : k = i) (x : α) (h1 : x ∈ E ∩ P k) (h2 : x ∈ E ∩ P i) :
        (σ k ⟨x, h1⟩).val = (σ i ⟨x, h2⟩).val := by
      subst hk; rfl
    have h1 := (hσ _ hi₁ x₁ ⟨hx₁E, hidx ⟨x₁, hx₁E⟩⟩ ⟨hx₁E, hx₁P⟩).symm.trans hx₁j
    have h2 := (hσ _ hi₂ x₂ ⟨hx₂E, hidx ⟨x₂, hx₂E⟩⟩ ⟨hx₂E, hx₂P⟩).symm.trans hx₂j
    exact congrArg Subtype.val ((σ i).injective (Fin.ext (h1.trans h2.symm)))
  · ext e
    simp only [Is, mem_iUnion, mem_ofPred_eq, partitionMatroid_ground]
    refine ⟨fun ⟨_, he, _⟩ ↦ he, fun he ↦ ?_⟩
    have hlt : (σ (idx ⟨e, he⟩) ⟨e, he, hidx ⟨e, he⟩⟩).val < m :=
      lt_of_lt_of_le (σ (idx ⟨e, he⟩) ⟨e, he, hidx ⟨e, he⟩⟩).isLt (hcard (idx ⟨e, he⟩))
    exact ⟨⟨_, hlt⟩, he, rfl⟩

/-- Every finite unit-capacity partition matroid `N` whose rank-at-most-one subsets of `N.E` have
cardinality at most `m` is `m`-colorable. -/
theorem IsUnitPartitionMatroid.colorable_of_block_ncard_le {α : Type*} {N : Matroid α} {m : ℕ}
    [N.Finite] (hU : N.IsUnitPartitionMatroid)
    (hcard : ∀ B ⊆ N.E, N.eRk B ≤ 1 → B.ncard ≤ m) :
    N.Colorable m := by
  obtain ⟨S, hS, hsub, hcov, hN⟩ := (isUnitPartitionMatroid_iff).mp hU
  have hcov' : N.E ⊆ ⋃ B : S, B.val := by rw [← sUnion_eq_iUnion, hcov]
  have hfin : (partitionMatroid N.E (fun B : S ↦ B.val) (fun _ ↦ 1)
      (pairwiseDisjoint_coe_of_pairwiseDisjoint hS)).Finite := by
    rw [← hN]; infer_instance
  have hBcard : ∀ B : S, (N.E ∩ B.val).ncard ≤ m := fun B ↦ by
    rw [inter_eq_right.mpr (hsub B.val B.property)]
    refine hcard B.val (hsub B.val B.property) ?_
    rw [eRk_le_iff]
    intro I hIB hI
    rw [hN, partitionMatroid_indep_iff] at hI
    simpa [inter_eq_self_of_subset_left hIB] using hI.2.2 B
  rw [hN]
  exact partitionMatroid_one_colorable_of_ncard_le hcov' hBcard

end UnitPartitionColoring

end Matroid

namespace Graph

/-! ### 2. Degeneracy for Colorable Finite Cycle Matroids -/

section CycleMatroidDegeneracy

/-- If `G` is a finite multigraph whose cycle matroid is `k`-colorable with `0 < k`, then every
nonempty vertex subset `S ⊆ V(G)` contains a vertex whose induced degree in `G.induce S` is at
most `2 * k - 1`. -/
theorem exists_induce_degree_le_of_cycleMatroid_colorable {α β : Type*} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] {k : ℕ} (hk : 0 < k)
    (hcol : G.cycleMatroid.Colorable k) {S : Set α} (hSV : S ⊆ V(G)) (hSne : S.Nonempty) :
    ∃ v ∈ S, (G.induce S).degree v ≤ 2 * k - 1 := by
  classical
  let H : Graph α β := G.induce S
  have hHG : H ≤ G := G.induce_le hSV
  have hVS : V(H) = S := vertexSet_induce G S
  have hHVfin : Finite V(H) := ((Set.toFinite V(G)).subset (hVS ▸ hSV)).to_subtype
  have hEH_finSet : E(H).Finite := (Set.toFinite E(G)).subset hHG.edgeSet_mono
  have hHEfin : Finite E(H) := hEH_finSet.to_subtype
  obtain ⟨Is, hIs, hcov⟩ := (Matroid.colorable_iff).mp hcol
  rw [cycleMatroid_ground] at hcov
  have hclass_le : ∀ i : Fin k, (Is i ∩ E(H)).ncard ≤ S.ncard - 1 := fun i ↦ by
    have hi_ind := cycleMatroid_indep_iff.mp (hIs i)
    let K : Graph α β := H.restrict (Is i ∩ E(H))
    have hK_le : K ≤ G.restrict (Is i) :=
      (H.restrict_mono_right inter_subset_left).trans (restrict_mono_left hHG (Is i))
    have hKF : K.IsForest := hi_ind.2.anti hK_le
    have hVK : V(K) = S := by rw [vertexSet_restrict, hVS]
    have hEK : E(K) = Is i ∩ E(H) := by
      rw [edgeSet_restrict, inter_eq_right.mpr inter_subset_right]
    have hVKfin : Finite V(K) := by rw [hVK]; exact hVS ▸ hHVfin
    have hc_pos : 1 ≤ K.componentCount := Nat.pos_of_ne_zero <|
      componentCount_eq_zero_iff.not.mpr (by rw [hVK]; exact hSne.ne_empty)
    have hfor := hKF.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
    rw [hVK, hEK] at hfor
    omega
  have hEH_ncard_le : E(H).ncard ≤ k * (S.ncard - 1) := by
    let F : Fin k → Finset β := fun i ↦ (hEH_finSet.inter_of_right (Is i)).toFinset
    have hsub : hEH_finSet.toFinset ⊆ Finset.univ.biUnion F := fun e he ↦ by
      have heH : e ∈ E(H) := hEH_finSet.mem_toFinset.mp he
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov.symm ▸ hHG.edgeSet_mono heH)
      exact Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ i, (hEH_finSet.inter_of_right (Is i)).mem_toFinset.mpr ⟨hi, heH⟩⟩
    calc
      E(H).ncard = hEH_finSet.toFinset.card := (ncard_eq_toFinset_card E(H) hEH_finSet)
      _ ≤ (Finset.univ.biUnion F).card := Finset.card_le_card hsub
      _ ≤ ∑ i : Fin k, (F i).card := Finset.card_biUnion_le
      _ = ∑ i : Fin k, (Is i ∩ E(H)).ncard := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact (ncard_eq_toFinset_card (Is i ∩ E(H)) (hEH_finSet.inter_of_right (Is i))).symm
      _ ≤ ∑ _i : Fin k, (S.ncard - 1) := Finset.sum_le_sum fun i _ ↦ hclass_le i
      _ = k * (S.ncard - 1) := by simp
  have hsum : ∑ v ∈ (Set.toFinite V(H)).toFinset, H.degree v = 2 * E(H).ncard :=
    H.sum_degree_toFinset_vertexSet_eq_two_mul_ncard_edgeSet
  have hSfin : S.Finite := (Set.toFinite V(G)).subset hSV
  have hSpos : 1 ≤ S.ncard := hSne.ncard_pos hSfin
  have hsum_lt : ∑ v ∈ (Set.toFinite V(H)).toFinset, H.degree v < 2 * k * S.ncard := by
    have hmul : 2 * k * (S.ncard - 1) < 2 * k * S.ncard :=
      Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hSpos Nat.zero_lt_one) (by omega)
    nlinarith [hsum, hEH_ncard_le, hmul]
  have hex_lt : ∃ v ∈ (Set.toFinite V(H)).toFinset, H.degree v < 2 * k := by
    by_contra! hall
    have hge :
        (Set.toFinite V(H)).toFinset.card * (2 * k) ≤
          ∑ v ∈ (Set.toFinite V(H)).toFinset, H.degree v := by
      calc
        (Set.toFinite V(H)).toFinset.card * (2 * k) =
            ∑ _v ∈ (Set.toFinite V(H)).toFinset, (2 * k) := by simp
        _ ≤ ∑ v ∈ (Set.toFinite V(H)).toFinset, H.degree v :=
          Finset.sum_le_sum fun v hv ↦ hall v hv
    have hcard_eq : (Set.toFinite V(H)).toFinset.card = S.ncard := by
      rw [← Set.ncard_eq_toFinset_card V(H) (Set.toFinite V(H)), hVS]
    rw [hcard_eq] at hge
    nlinarith
  obtain ⟨v, hv, hdeg_lt⟩ := hex_lt
  change (G.induce S).degree v < 2 * k at hdeg_lt
  exact ⟨v, hVS ▸ (Set.toFinite V(H)).mem_toFinset.mp hv, by omega⟩

end CycleMatroidDegeneracy

/-! ### 3. Peeling Edge-Assignment Theorem -/

section PeelingAssignment

private lemma induce_induce_of_subset {α β : Type*} (G : Graph α β) {X S : Set α}
    (hSX : S ⊆ X) : (G.induce X).induce S = G.induce S := by
  refine Graph.ext (by simp) fun e x y ↦ ?_
  simp only [induce_isLink]
  exact ⟨fun ⟨⟨h, _, _⟩, hxS, hyS⟩ ↦ ⟨h, hxS, hyS⟩,
    fun ⟨h, hxS, hyS⟩ ↦ ⟨⟨h, hSX hxS, hSX hyS⟩, hxS, hyS⟩⟩

private lemma inc_left_of_notMem_edgeSet_induce_sdiff {α β : Type*} (G : Graph α β) {v₀ : α}
    {e : β} (he : e ∈ E(G)) (hne : e ∉ E(G.induce (V(G) \ {v₀}))) : G.Inc e v₀ := by
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
  by_contra hnot
  have hx : x ≠ v₀ := fun h ↦ hnot (h ▸ hxy.inc_left)
  have hy : y ≠ v₀ := fun h ↦ hnot (h ▸ hxy.inc_right)
  exact hne ⟨x, y, hxy, ⟨hxy.left_mem, hx⟩, ⟨hxy.right_mem, hy⟩⟩

/-- **Peeling Edge-Assignment Theorem**: if `G` is a finite loopless multigraph such that every
nonempty vertex subset `S ⊆ V(G)` contains a vertex of induced degree at most `d`, then each edge
of `G` can be assigned to one of its endpoints via `f : E(G) → V(G)` so that every vertex receives
at most `d` edges and every subset `I ⊆ E(G)` containing at most one edge per vertex fiber is
independent in `G.cycleMatroid`. -/
theorem exists_edge_assignment_of_forall_induce_degree_le {α β : Type*} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] {d : ℕ} (hloop : ∀ e x, ¬ G.IsLoopAt e x)
    (hdeg : ∀ S ⊆ V(G), S.Nonempty → ∃ v ∈ S, (G.induce S).degree v ≤ d) :
    ∃ f : E(G) → V(G),
      (∀ e : E(G), G.Inc e.val (f e).val) ∧
      (∀ v : V(G), {e : E(G) | f e = v}.encard ≤ d) ∧
      (∀ I ⊆ E(G), (∀ v : V(G), (I ∩ {e : β | ∃ he : e ∈ E(G), f ⟨e, he⟩ = v}).encard ≤ 1) →
        G.cycleMatroid.Indep I) := by
  classical
  have hmain : ∀ n : ℕ, ∀ (K : Graph α β) [Finite V(K)] [Finite E(K)],
      V(K).ncard = n → (∀ e x, ¬ K.IsLoopAt e x) →
      (∀ S ⊆ V(K), S.Nonempty → ∃ v ∈ S, (K.induce S).degree v ≤ d) →
      ∃ f : E(K) → V(K),
        (∀ e : E(K), K.Inc e.val (f e).val) ∧
        (∀ v : V(K), {e : E(K) | f e = v}.encard ≤ d) ∧
        (∀ I ⊆ E(K), (∀ v : V(K), (I ∩ {e : β | ∃ he : e ∈ E(K), f ⟨e, he⟩ = v}).encard ≤ 1) →
          K.cycleMatroid.Indep I) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro K _ _ hn hloopK hdegK
      by_cases hV : V(K).Nonempty
      · obtain ⟨v₀, hv₀, hv₀_deg⟩ := hdegK V(K) Subset.rfl hV
        rw [K.induce_vertexSet] at hv₀_deg
        let V' : Set α := V(K) \ {v₀}
        let K' : Graph α β := K.induce V'
        have hK'le : K' ≤ K := K.induce_le sdiff_subset
        have hVK' : V(K') = V' := vertexSet_induce K V'
        have hK'Vfin : Finite V(K') :=
          ((Set.toFinite V(K)).subset (hVK' ▸ sdiff_subset)).to_subtype
        have hK'Efin : Finite E(K') :=
          ((Set.toFinite E(K)).subset hK'le.edgeSet_mono).to_subtype
        have hlt : V(K').ncard < n := by
          have hstep := ncard_sdiff_singleton_add_one hv₀ (Set.toFinite V(K))
          rw [hVK']
          change (V(K) \ {v₀}).ncard < n
          omega
        have hloopK' : ∀ e x, ¬ K'.IsLoopAt e x := fun e x h ↦ hloopK e x (h.mono hK'le)
        have hdegK' : ∀ S ⊆ V(K'), S.Nonempty → ∃ v ∈ S, (K'.induce S).degree v ≤ d := by
          intro S hS hSne
          rw [hVK'] at hS
          obtain ⟨v, hvS, hvdeg⟩ := hdegK S (hS.trans sdiff_subset) hSne
          exact ⟨v, hvS, by rwa [induce_induce_of_subset K hS]⟩
        obtain ⟨f', hf'inc, hf'card, hf'indep⟩ := ih V(K').ncard hlt K' rfl hloopK' hdegK'
        let f : E(K) → V(K) := fun e ↦
          if he' : e.val ∈ E(K') then ⟨(f' ⟨e.val, he'⟩).val, hK'le.vertexSet_mono
              (f' ⟨e.val, he'⟩).property⟩
          else ⟨v₀, hv₀⟩
        refine ⟨f, fun e ↦ ?_, fun v ↦ ?_, fun I hIK hIcard ↦ ?_⟩
        · by_cases he' : e.val ∈ E(K')
          · simpa [f, he'] using (hf'inc ⟨e.val, he'⟩).mono hK'le
          · simpa [f, he'] using inc_left_of_notMem_edgeSet_induce_sdiff K e.property he'
        · by_cases hv : v.val = v₀
          · have hsub_inc : Subtype.val '' {e : E(K) | f e = v} ⊆ K.incidenceSet v₀ := by
              rintro x ⟨e, he, rfl⟩
              by_cases he' : e.val ∈ E(K')
              · have hne : (f e).val ≠ v₀ := by
                  have hmem : (f' ⟨e.val, he'⟩).val ∈ V' := hVK' ▸ (f' ⟨e.val, he'⟩).property
                  simpa [f, he'] using hmem.2
                exact (hne (congrArg Subtype.val he |>.trans hv)).elim
              · exact inc_left_of_notMem_edgeSet_induce_sdiff K e.property he'
            have henc : {e : E(K) | f e = v}.encard ≤ (K.incidenceSet v₀).encard := by
              rw [← Subtype.coe_injective.encard_image]
              exact encard_le_encard hsub_inc
            have hdeg_le : (K.incidenceSet v₀).encard ≤ (d : ℕ∞) := by
              have h1 : (K.incidenceSet v₀).encard ≤ K.eDegree v₀ := by
                rw [eDegree_def]; exact le_self_add
              have h2 : K.eDegree v₀ = (K.degree v₀ : ℕ∞) :=
                (K.cast_degree_eq (K.finite_incidenceSet v₀)).symm
              exact h1.trans (h2 ▸ Nat.cast_le.mpr hv₀_deg)
            exact henc.trans hdeg_le
          · have hv' : v.val ∈ V(K') := hVK' ▸ ⟨v.property, hv⟩
            have hsub_f' :
                Subtype.val '' {e : E(K) | f e = v} ⊆
                  Subtype.val '' {e' : E(K') | f' e' = ⟨v.val, hv'⟩} := by
              rintro x ⟨e, he, rfl⟩
              by_cases he' : e.val ∈ E(K')
              · refine ⟨⟨e.val, he'⟩, Subtype.ext ?_, rfl⟩
                have hfe : (f e).val = v.val := congrArg Subtype.val he
                simpa [f, he'] using hfe
              · have hfe : (f e).val = v₀ := by simp [f, he']
                exact (hv ((congrArg Subtype.val he).symm.trans hfe)).elim
            rw [← Subtype.coe_injective.encard_image (s := {e : E(K) | f e = v})]
            refine (encard_le_encard hsub_f').trans ?_
            rw [Subtype.coe_injective.encard_image]
            exact hf'card ⟨v.val, hv'⟩
        · let I' : Set β := I ∩ E(K')
          let I₀ : Set β := I \ E(K')
          have hI_split : I = I' ∪ I₀ := (inter_union_sdiff I E(K')).symm
          have hI'indep : K'.cycleMatroid.Indep I' := by
            refine hf'indep I' inter_subset_right fun v' ↦ ?_
            let v : V(K) := ⟨v'.val, hK'le.vertexSet_mono v'.property⟩
            have hsubI :
                I' ∩ {e : β | ∃ he' : e ∈ E(K'), f' ⟨e, he'⟩ = v'} ⊆
                  I ∩ {e : β | ∃ he : e ∈ E(K), f ⟨e, he⟩ = v} := by
              rintro e ⟨⟨heI, he'⟩, ⟨_, hfe⟩⟩
              refine ⟨heI, hIK heI, ?_⟩
              exact Subtype.ext (by simp [f, he', hfe, v])
            exact (encard_le_encard hsubI).trans (hIcard v)
          have hI'for_K' : (K'.restrict I').IsForest := (cycleMatroid_indep_iff.mp hI'indep).2
          have hI'for : (K.restrict I').IsForest := by
            refine isForest_def.mpr fun u p hp ↦ ?_
            have hle : K'.restrict I' ≤ K.restrict I' := restrict_mono_left hK'le I'
            have hp' : ∀ e, e ∈ p.edges → e ∈ E(K'.restrict I') := fun e he ↦ by
              have hed := p.edges_subset_edgeSet he
              rw [edgeSet_restrict] at hed ⊢
              exact ⟨hed.2.2, hed.2⟩
            exact isForest_def.mp hI'for_K' (p.transfer hle hp')
              ((Walk.isCycle_transfer hle p hp').mpr hp)
          have hI₀_sub : I₀ ⊆ I ∩ {e : β | ∃ he : e ∈ E(K), f ⟨e, he⟩ = ⟨v₀, hv₀⟩} := by
            rintro e ⟨heI, he'⟩
            exact ⟨heI, hIK heI, by simp [f, he']⟩
          have hI₀_card : I₀.encard ≤ 1 :=
            (encard_le_encard hI₀_sub).trans (hIcard ⟨v₀, hv₀⟩)
          rcases encard_le_one_iff_eq.mp hI₀_card with hI₀_empty | ⟨e₀, hI₀_single⟩
          · rw [hI_split, hI₀_empty, union_empty]
            exact cycleMatroid_indep_iff.mpr ⟨inter_subset_left.trans hIK, hI'for⟩
          · have he₀_mem : e₀ ∈ I₀ := hI₀_single ▸ mem_singleton e₀
            have he₀K : e₀ ∈ E(K) := hIK he₀_mem.1
            have he₀_notK' : e₀ ∉ E(K') := he₀_mem.2
            have he₀_notI' : e₀ ∉ I' := fun h ↦ he₀_notK' h.2
            obtain ⟨w, he₀_link⟩ := inc_left_of_notMem_edgeSet_induce_sdiff K he₀K he₀_notK'
            have hw_ne : w ≠ v₀ := fun hw ↦ hloopK e₀ v₀ (hw ▸ he₀_link)
            have hI_eq : I = insert e₀ I' := by
              rw [hI_split, hI₀_single, union_comm, insert_eq]
            rw [hI_eq]
            refine cycleMatroid_indep_iff.mpr ⟨insert_subset he₀K (inter_subset_left.trans hIK), ?_⟩
            by_contra hnotF
            have hreach : (K.restrict I').Reachable v₀ w :=
              hI'for.reachable_restrict_of_not_isForest_insert he₀_link he₀_notI' hnotF
            obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hreach
            cases p with
            | nil => exact hw_ne rfl
            | @cons _ u _ e he _ =>
              have heI' : e ∈ I' := he.1
              have heK_link : K.IsLink e v₀ u := he.2
              obtain ⟨a, b, hab, haV', hbV'⟩ := heI'.2
              rcases heK_link.inc_left.eq_or_eq_of_isLink hab with rfl | rfl
              · exact haV'.2 rfl
              · exact hbV'.2 rfl
      · rw [not_nonempty_iff_eq_empty] at hV
        have hEK : E(K) = ∅ := eq_empty_of_forall_notMem fun e he ↦ by
          obtain ⟨x, _, hxy⟩ := K.exists_isLink_of_mem_edgeSet he
          have hmem : x ∈ V(K) := hxy.left_mem
          rw [hV] at hmem
          exact hmem
        have hIsempty : IsEmpty E(K) := ⟨fun e ↦ by simpa [hEK] using e.property⟩
        let f : E(K) → V(K) := fun e ↦ (hIsempty.false e).elim
        refine ⟨f, fun e ↦ (hIsempty.false e).elim, fun v ↦ ?_, fun I hIK _ ↦ ?_⟩
        · have hempty : {e : E(K) | f e = v} = ∅ := eq_empty_of_forall_notMem fun e _ ↦
            hIsempty.false e
          simp [hempty]
        · obtain rfl : I = ∅ := eq_empty_of_subset (hEK ▸ hIK) rfl
          exact K.cycleMatroid.empty_indep
  exact hmain V(G).ncard G rfl hloop hdeg

end PeelingAssignment

/-! ### 4. Bérczi--Schwarcz--Yamaguchi Graphic Reduction Theorem -/

section GraphicReduction

private lemma finite_active_vertices {α β : Type*} (G : Graph α β) [Finite E(G)] :
    {v ∈ V(G) | ∃ e ∈ E(G), G.Inc e v}.Finite := by
  have : Finite E(G) := inferInstance
  choose x y hxy using fun e : E(G) ↦ G.exists_isLink_of_mem_edgeSet e.property
  exact (finite_iUnion fun e : E(G) ↦ (finite_singleton (y e)).insert (x e)).subset
    fun v ⟨_, e, he, hv⟩ ↦
      mem_iUnion.mpr ⟨⟨e, he⟩, by simpa using hv.eq_or_eq_of_isLink (hxy ⟨e, he⟩)⟩

private lemma edgeSet_induce_active {α β : Type*} (G : Graph α β) :
    E(G.induce {v ∈ V(G) | ∃ e ∈ E(G), G.Inc e v}) = E(G) := by
  ext e; simp only [edgeSet_induce, mem_ofPred_eq]
  refine ⟨fun ⟨_, _, hxy, _, _⟩ ↦ hxy.edge_mem, fun he ↦ ?_⟩
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
  exact ⟨x, y, hxy, ⟨hxy.left_mem, e, he, hxy.inc_left⟩,
    ⟨hxy.right_mem, e, he, hxy.inc_right⟩⟩

private lemma induce_active_cycleMatroid_eq {α β : Type*} (G : Graph α β) :
    (G.induce {v ∈ V(G) | ∃ e ∈ E(G), G.Inc e v}).cycleMatroid = G.cycleMatroid := by
  let W : Set α := {v ∈ V(G) | ∃ e ∈ E(G), G.Inc e v}
  let H : Graph α β := G.induce W
  have hEH : E(H) = E(G) := edgeSet_induce_active G
  refine Matroid.ext_indep (by rw [cycleMatroid_ground, cycleMatroid_ground, hEH])
    fun I hIE ↦ ?_
  rw [cycleMatroid_ground, hEH] at hIE
  rw [cycleMatroid_indep_iff, cycleMatroid_indep_iff, hEH, and_iff_right hIE, and_iff_right hIE]
  have hle : H.restrict I ≤ G.restrict I :=
    restrict_mono_left (Graph.induce_le (X := W) fun _ h ↦ h.1) I
  refine ⟨fun hF ↦ isForest_def.mpr fun _ p hp ↦ ?_, fun hF ↦ hF.anti hle⟩
  have hpH : ∀ e, e ∈ p.edges → e ∈ E(H.restrict I) := fun e he ↦ by
    rw [edgeSet_restrict, hEH]; exact p.edges_subset_edgeSet he
  exact isForest_def.mp hF (p.transfer hle hpH) ((Walk.isCycle_transfer hle p hpH).mpr hp)

/-- **Bérczi--Schwarcz--Yamaguchi Graphic Reduction Theorem (Graph Form)**: for every multigraph `G`
with finitely many edges whose cycle matroid is `k`-colorable, `G.cycleMatroid` admits a
`(2 * k - 1)`-colorable unit-capacity partition-matroid reduction. -/
theorem cycleMatroid_exists_isUnitPartitionMatroid_reduction {α β : Type*} (G : Graph α β)
    [Finite E(G)] {k : ℕ} (hcol : G.cycleMatroid.Colorable k) :
    ∃ N : Matroid β, N.IsReduction G.cycleMatroid ∧ N.IsUnitPartitionMatroid ∧
      N.Colorable (2 * k - 1) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hE : E(G) = ∅ := by
      simpa [cycleMatroid_ground] using (Matroid.colorable_zero_iff _).mp hcol
    have hP : Pairwise (Disjoint on (Empty.elim : Empty → Set β)) := fun i ↦ i.elim
    have hcov : E(G) ⊆ ⋃ i : Empty, (Empty.elim : Empty → Set β) i := by
      rw [hE]; exact empty_subset _
    let N : Matroid β := Matroid.partitionMatroid E(G) Empty.elim (fun _ ↦ 1) hP
    have hNE : N.E = ∅ := by rw [Matroid.partitionMatroid_ground, hE]
    refine ⟨N, ⟨by rw [Matroid.partitionMatroid_ground, cycleMatroid_ground], fun I hI ↦ ?_⟩,
      Matroid.isUnitPartitionMatroid_partitionMatroid_one E(G) Empty.elim hP hcov, ?_⟩
    · obtain rfl : I = ∅ := eq_empty_of_subset (hNE ▸ hI.subset_ground) rfl
      exact G.cycleMatroid.empty_indep
    · simpa using (Matroid.colorable_zero_iff N).mpr hNE
  · let W : Set α := {v ∈ V(G) | ∃ e ∈ E(G), G.Inc e v}
    let H : Graph α β := G.induce W
    have hWfin : W.Finite := finite_active_vertices G
    have hEH : E(H) = E(G) := edgeSet_induce_active G
    have hHVfin : Finite V(H) := hWfin.to_subtype
    have hHEfin : Finite E(H) := (hEH ▸ Set.toFinite E(G)).to_subtype
    have hMat_eq : H.cycleMatroid = G.cycleMatroid := induce_active_cycleMatroid_eq G
    have hcolH : H.cycleMatroid.Colorable k := hMat_eq ▸ hcol
    have : H.cycleMatroid.Loopless := hcolH.loopless
    have hloopH : ∀ e x, ¬ H.IsLoopAt e x := fun e x hl ↦
      H.cycleMatroid.not_isLoop e (cycleMatroid_isLoop_iff_exists_isLoopAt.mpr ⟨x, hl⟩)
    have hdegH : ∀ S ⊆ V(H), S.Nonempty → ∃ v ∈ S, (H.induce S).degree v ≤ 2 * k - 1 :=
      fun S hS hSne ↦ exists_induce_degree_le_of_cycleMatroid_colorable H hk hcolH hS hSne
    obtain ⟨f, _, hfcard, hfindep⟩ :=
      exists_edge_assignment_of_forall_induce_degree_le H hloopH hdegH
    let P : V(H) → Set β := fun v ↦ {e : β | ∃ he : e ∈ E(H), f ⟨e, he⟩ = v}
    have hP : Pairwise (Disjoint on P) := fun v₁ v₂ hne ↦ disjoint_left.mpr fun e h₁ h₂ ↦ by
      obtain ⟨he₁, hf₁⟩ := h₁; obtain ⟨he₂, hf₂⟩ := h₂
      exact hne (hf₁.symm.trans hf₂)
    have hcov : E(H) ⊆ ⋃ v, P v := fun e he ↦ mem_iUnion.mpr ⟨f ⟨e, he⟩, he, rfl⟩
    let N : Matroid β := Matroid.partitionMatroid E(H) P (fun _ ↦ 1) hP
    have hNfin : N.Finite := ⟨by rw [Matroid.partitionMatroid_ground, hEH]; exact Set.toFinite E(G)⟩
    refine ⟨N, ⟨by rw [Matroid.partitionMatroid_ground, cycleMatroid_ground, hEH], fun I hI ↦ ?_⟩,
      Matroid.isUnitPartitionMatroid_partitionMatroid_one E(H) P hP hcov, ?_⟩
    · rw [Matroid.partitionMatroid_indep_iff_of_subset hcov] at hI
      rw [← hMat_eq]
      exact hfindep I hI.1 hI.2
    · refine Matroid.partitionMatroid_one_colorable_of_ncard_le hcov fun v ↦ ?_
      have hsub_eq : E(H) ∩ P v = Subtype.val '' {e : E(H) | f e = v} := by
        ext e
        simp only [P, mem_inter_iff, mem_ofPred_eq, mem_image, Subtype.exists]
        exact ⟨fun ⟨he, _, hfe⟩ ↦ ⟨e, he, hfe, rfl⟩, fun ⟨_, he, hfe, rfl⟩ ↦ ⟨he, he, hfe⟩⟩
      have hfin_v : (E(H) ∩ P v).Finite :=
        (hEH ▸ Set.toFinite E(G)).subset inter_subset_left
      rw [← Nat.cast_le (α := ℕ∞), hfin_v.cast_ncard_eq, hsub_eq,
        Subtype.coe_injective.encard_image]
      exact hfcard v

end GraphicReduction

end Graph

namespace Matroid

/-! ### 5. Graphic + Partition Matroid List-Coloring Bounds -/

section GraphicPartitionBounds

/-- **Bérczi--Schwarcz--Yamaguchi Graphic Reduction Theorem (Matroid Form)**: every finite
`k`-colorable graphic matroid `M` admits a `(2 * k - 1)`-colorable unit-capacity
partition-matroid reduction. -/
theorem IsGraphic.exists_isUnitPartitionMatroid_reduction {β : Type*} {M : Matroid β} [M.Finite]
    {k : ℕ} (hG : M.IsGraphic) (hcol : M.Colorable k) :
    ∃ N : Matroid β, N.IsReduction M ∧ N.IsUnitPartitionMatroid ∧ N.Colorable (2 * k - 1) := by
  obtain ⟨G, rfl⟩ := (isGraphic_def M).mp hG
  have : Finite E(G) := (G.cycleMatroid_ground ▸ ‹G.cycleMatroid.Finite›.ground_finite).to_subtype
  exact G.cycleMatroid_exists_isUnitPartitionMatroid_reduction hcol

/-- If `M₁` is finite graphic and `k₁`-colorable, `M₂` is a `k₂`-colorable partition matroid,
and `M₁.E = M₂.E`, then `(M₁, M₂)` is commonly `max (2 * k₁ - 1) k₂`-choosable. -/
theorem IsGraphic.isCommonChoosable_of_isPartitionMatroid {α : Type*} {M₁ M₂ : Matroid α}
    {k₁ k₂ : ℕ} [M₁.Finite] (hG₁ : M₁.IsGraphic) (hP₂ : M₂.IsPartitionMatroid)
    (hE : M₁.E = M₂.E) (hcol₁ : M₁.Colorable k₁) (hcol₂ : M₂.Colorable k₂) :
    M₁.IsCommonChoosable M₂ (max (2 * k₁ - 1) k₂) := by
  have : M₂.Finite := ⟨hE ▸ M₁.ground_finite⟩
  obtain ⟨N₁, hr₁, hU₁, hcolN₁⟩ := hG₁.exists_isUnitPartitionMatroid_reduction hcol₁
  obtain ⟨N₂, hr₂, hU₂, hcolN₂⟩ := hP₂.exists_isUnitPartitionMatroid_reduction hcol₂
  have : N₁.Finite := ⟨hr₁.1 ▸ M₁.ground_finite⟩
  exact isCommonChoosable_of_isReduction hr₁ hr₂
    (hU₁.isCommonChoosable_of_colorable hU₂ (hr₁.1.trans (hE.trans hr₂.1.symm)) hcolN₁ hcolN₂)

/-- For finite loopless graphic `M₁` and loopless partition `M₂` on `M₁.E = M₂.E`,
`M₁.commonListChromaticNumber M₂ ≤ max (2 * M₁.chromaticNumber.toNat - 1) M₂.chromaticNumber.toNat`.
-/
theorem IsGraphic.commonListChromaticNumber_le_of_isPartitionMatroid {α : Type*}
    {M₁ M₂ : Matroid α} [M₁.Finite] (hG₁ : M₁.IsGraphic) (hP₂ : M₂.IsPartitionMatroid)
    (hE : M₁.E = M₂.E) [M₁.Loopless] [M₂.Loopless] :
    M₁.commonListChromaticNumber M₂ ≤
      ((max (2 * M₁.chromaticNumber.toNat - 1) M₂.chromaticNumber.toNat : ℕ) : ℕ∞) := by
  have : M₂.Finite := ⟨hE ▸ M₁.ground_finite⟩
  have h1_ne : M₁.chromaticNumber ≠ ⊤ := (chromaticNumber_ne_top_iff_loopless M₁).mpr ‹_›
  have h2_ne : M₂.chromaticNumber ≠ ⊤ := (chromaticNumber_ne_top_iff_loopless M₂).mpr ‹_›
  have hcol₁ : M₁.Colorable M₁.chromaticNumber.toNat :=
    (chromaticNumber_le_iff_colorable M₁).mp (by rw [ENat.natCast_toNat h1_ne])
  have hcol₂ : M₂.Colorable M₂.chromaticNumber.toNat :=
    (chromaticNumber_le_iff_colorable M₂).mp (by rw [ENat.natCast_toNat h2_ne])
  exact IsCommonChoosable.commonListChromaticNumber_le
    (hG₁.isCommonChoosable_of_isPartitionMatroid hP₂ hE hcol₁ hcol₂)

/-- For finite loopless graphic `M₁` and loopless partition `M₂` on `M₁.E = M₂.E`, the natural
number `(M₁.commonListChromaticNumber M₂).toNat` is bounded by
`max (2 * M₁.chromaticNumber.toNat - 1) M₂.chromaticNumber.toNat` and
`2 * (M₁.commonChromaticNumber M₂).toNat - 1`, with all three `ℕ∞`-valued invariants finite. -/
theorem IsGraphic.commonListChromaticNumber_toNat_le_chain {α : Type*}
    {M₁ M₂ : Matroid α} [M₁.Finite] (hG₁ : M₁.IsGraphic) (hP₂ : M₂.IsPartitionMatroid)
    (hE : M₁.E = M₂.E) [M₁.Loopless] [M₂.Loopless] :
    (M₁.commonListChromaticNumber M₂).toNat ≤
        max (2 * M₁.chromaticNumber.toNat - 1) M₂.chromaticNumber.toNat ∧
      max (2 * M₁.chromaticNumber.toNat - 1) M₂.chromaticNumber.toNat ≤
        2 * (M₁.commonChromaticNumber M₂).toNat - 1 := by
  have : M₂.Finite := ⟨hE ▸ M₁.ground_finite⟩
  have h1_ne : M₁.chromaticNumber ≠ ⊤ := (chromaticNumber_ne_top_iff_loopless M₁).mpr ‹_›
  have h2_ne : M₂.chromaticNumber ≠ ⊤ := (chromaticNumber_ne_top_iff_loopless M₂).mpr ‹_›
  have hlist_ne : M₁.commonListChromaticNumber M₂ ≠ ⊤ :=
    (commonListChromaticNumber_ne_top_iff M₁ M₂).mpr ⟨hE, ‹_›, ‹_›⟩
  have hcom_ne : M₁.commonChromaticNumber M₂ ≠ ⊤ :=
    (lt_of_le_of_lt (commonChromaticNumber_le_commonListChromaticNumber M₁ M₂)
      (lt_top_iff_ne_top.mpr hlist_ne)).ne
  have hle_list :
      (M₁.commonListChromaticNumber M₂).toNat ≤
        max (2 * M₁.chromaticNumber.toNat - 1) M₂.chromaticNumber.toNat := by
    have h := hG₁.commonListChromaticNumber_le_of_isPartitionMatroid hP₂ hE
    rw [← ENat.natCast_toNat hlist_ne, Nat.cast_le] at h
    exact h
  have hc₁ : M₁.chromaticNumber.toNat ≤ (M₁.commonChromaticNumber M₂).toNat := by
    have h := chromaticNumber_le_commonChromaticNumber_left M₁ M₂
    rwa [← ENat.natCast_toNat h1_ne, ← ENat.natCast_toNat hcom_ne, Nat.cast_le] at h
  have hc₂ : M₂.chromaticNumber.toNat ≤ (M₁.commonChromaticNumber M₂).toNat := by
    have h := chromaticNumber_le_commonChromaticNumber_right M₁ M₂
    rwa [← ENat.natCast_toNat h2_ne, ← ENat.natCast_toNat hcom_ne, Nat.cast_le] at h
  exact ⟨hle_list, by omega⟩

end GraphicPartitionBounds

/-! ### 6. Non-Vacuity and Loop-Obstruction Witnesses -/

section Witnesses

private noncomputable def completeFourGraph : Graph (Fin 4) (Sym2 (Fin 4)) :=
  Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))

private lemma completeFourGraph_isLink {u v : Fin 4} (huv : u ≠ v) :
    completeFourGraph.IsLink s(u, v) u v := by simp [completeFourGraph, huv]

private lemma completeFourGraph_connected : completeFourGraph.Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨0, by simp [completeFourGraph]⟩, fun x y _ _ ↦ ?_⟩
  obtain rfl | hne := eq_or_ne x y
  · exact Graph.Reachable.refl (by simp [completeFourGraph])
  · exact (completeFourGraph_isLink hne).reachable

private lemma completeFour_isBase_path {a b c d : Fin 4} (hnd : [a, b, c, d].Nodup) :
    completeFourGraph.cycleMatroid.IsBase {s(a, b), s(b, c), s(c, d)} := by
  have h1 := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h1
  obtain ⟨⟨hab, _, _⟩, ⟨hbc, _⟩, hcd, -⟩ := h1
  let B : Set (Sym2 (Fin 4)) := {s(a, b), s(b, c), s(c, d)}
  have hBE : B ⊆ E(completeFourGraph) := by
    rintro e (rfl | rfl | rfl) <;> exact (completeFourGraph_isLink (by assumption)).edge_mem
  rw [completeFourGraph_connected.cycleMatroid_isBase_iff, Graph.isSpanningTree_def]
  refine ⟨hBE, completeFourGraph.restrict_isSpanningSubgraph B,
    Graph.isTree_iff_connected_and_ncard_vertexSet_eq.mpr ⟨?_, ?_⟩⟩
  · rw [Graph.connected_iff_forall_reachable]
    refine ⟨⟨0, by simp [completeFourGraph]⟩, fun x y _ _ ↦ ?_⟩
    have hlab : (completeFourGraph.restrict B).IsLink s(a, b) a b :=
      ⟨mem_insert _ _, completeFourGraph_isLink hab⟩
    have hlbc : (completeFourGraph.restrict B).IsLink s(b, c) b c :=
      ⟨mem_insert_of_mem _ (mem_insert _ _), completeFourGraph_isLink hbc⟩
    have hlcd : (completeFourGraph.restrict B).IsLink s(c, d) c d :=
      ⟨mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)), completeFourGraph_isLink hcd⟩
    have hmem : ∀ z : Fin 4, (completeFourGraph.restrict B).Reachable z a := fun z ↦ by
      have huniv : ([a, b, c, d].toFinset : Finset (Fin 4)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hnd]; rfl)
      have hz : z ∈ [a, b, c, d] := List.mem_toFinset.mp (huniv ▸ Finset.mem_univ z)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact Graph.Reachable.refl (by simp [completeFourGraph])
      · exact hlab.symm.reachable
      · exact hlbc.symm.reachable.trans hlab.symm.reachable
      · exact hlcd.symm.reachable.trans (hlbc.symm.reachable.trans hlab.symm.reachable)
    exact (hmem x).trans (hmem y).symm
  · have hne1 : s(a, b) ≠ s(b, c) := by rw [ne_eq, Sym2.eq_iff]; tauto
    have hne2 : s(a, b) ≠ s(c, d) := by rw [ne_eq, Sym2.eq_iff]; tauto
    have hne3 : s(b, c) ≠ s(c, d) := by rw [ne_eq, Sym2.eq_iff]; tauto
    have hEB : E(completeFourGraph.restrict B) = B := by
      rw [Graph.edgeSet_restrict, inter_eq_right.mpr hBE]
    rw [show V(completeFourGraph.restrict B).ncard = 4 by simp [completeFourGraph], hEB,
      ncard_insert_of_notMem (by simp [hne1, hne2]),
      ncard_insert_of_notMem (by simp [hne3]), ncard_singleton]

private lemma completeFour_not_indep_triangle {a b c : Fin 4} (hab : a ≠ b) (hbc : b ≠ c)
    (hca : c ≠ a) {C : Set (Sym2 (Fin 4))} (hsub : {s(a, b), s(b, c), s(c, a)} ⊆ C) :
    ¬ completeFourGraph.cycleMatroid.Indep C := by
  intro hI
  rw [Graph.cycleMatroid_indep_iff] at hI
  have h₁ : (completeFourGraph.restrict C).IsLink s(a, b) a b :=
    ⟨hsub (mem_insert _ _), completeFourGraph_isLink hab⟩
  have h₂ : (completeFourGraph.restrict C).IsLink s(b, c) b c :=
    ⟨hsub (mem_insert_of_mem _ (mem_insert _ _)), completeFourGraph_isLink hbc⟩
  have h₃ : (completeFourGraph.restrict C).IsLink s(c, a) c a :=
    ⟨hsub (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))),
      completeFourGraph_isLink hca⟩
  let q : (completeFourGraph.restrict C).Walk b a :=
    Graph.Walk.cons s(b, c) h₂ (Graph.Walk.cons s(c, a) h₃ Graph.Walk.nil)
  have he_not : s(a, b) ∉ q.edges := by
    simp only [q, Graph.Walk.edges_cons, Graph.Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, not_or, Sym2.eq_iff]
    exact ⟨by tauto, by tauto⟩
  exact Graph.isForest_def.mp hI.2 (Graph.Walk.cons s(a, b) h₁ q)
    ((Graph.Walk.cons_isCycle_iff s(a, b) h₁ q).mpr
      ⟨by simp [q, Graph.Walk.isPath_def, hbc, hca, hab.symm], he_not⟩)

private lemma completeFour_cycleMatroid_colorable_two :
    completeFourGraph.cycleMatroid.Colorable 2 := by
  let B₁ : Set (Sym2 (Fin 4)) := {s(0, 1), s(0, 2), s(1, 3)}
  let B₂ : Set (Sym2 (Fin 4)) := {s(2, 3), s(0, 3), s(1, 2)}
  have hB₁ : completeFourGraph.cycleMatroid.IsBase B₁ :=
    (show ({s((2 : Fin 4), 0), s(0, 1), s(1, 3)} : Set (Sym2 (Fin 4))) = B₁ by
      ext e; simp [B₁, Sym2.eq_swap]; tauto) ▸ completeFour_isBase_path (by decide)
  have hB₂ : completeFourGraph.cycleMatroid.IsBase B₂ :=
    (show ({s((0 : Fin 4), 3), s(3, 2), s(2, 1)} : Set (Sym2 (Fin 4))) = B₂ by
      ext e; simp [B₂, Sym2.eq_swap]; tauto) ▸ completeFour_isBase_path (by decide)
  let Is : Fin 2 → Set (Sym2 (Fin 4)) | 0 => B₁ | 1 => B₂
  refine ⟨Is, fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact hB₁.indep
    · exact hB₂.indep
  · refine subset_antisymm (iUnion_subset fun i ↦ ?_) fun e he ↦ ?_
    · fin_cases i
      · exact hB₁.subset_ground
      · exact hB₂.subset_ground
    · rw [Graph.cycleMatroid_ground] at he
      obtain ⟨x, y, hxy⟩ := completeFourGraph.exists_isLink_of_mem_edgeSet he
      simp only [completeFourGraph, Graph.ofSimpleGraph_isLink] at hxy
      obtain ⟨rfl, hne⟩ := hxy
      have hmem :
          ∀ a b : Fin 4, a ≠ b →
            s(a, b) ∈ ({s(0, 1), s(0, 2), s(1, 3)} : Finset (Sym2 (Fin 4))) ∨
              s(a, b) ∈ ({s(2, 3), s(0, 3), s(1, 2)} : Finset (Sym2 (Fin 4))) := by decide
      rcases hmem x y hne with h1 | h2
      · exact mem_iUnion.mpr ⟨0, by simpa [Is, B₁] using h1⟩
      · exact mem_iUnion.mpr ⟨1, by simpa [Is, B₂] using h2⟩

/-- **Positive Witness on `M(K₄)`**: the cycle matroid of `K₄` on `Fin 4` is graphic, finite,
`2`-colorable (and not `1`-colorable), and admits a `3`-colorable unit-capacity partition-matroid
reduction. -/
theorem completeFour_cycleMatroid_reduction_witness :
    let M := (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))).cycleMatroid
    M.IsGraphic ∧ M.Finite ∧ M.Colorable 2 ∧ ¬ M.Colorable 1 ∧
      ∃ N : Matroid (Sym2 (Fin 4)),
        N.IsReduction M ∧ N.IsUnitPartitionMatroid ∧ N.Colorable 3 := by
  let M := completeFourGraph.cycleMatroid
  have hG : M.IsGraphic := IsGraphic.of_cycleMatroid completeFourGraph
  have hfin : M.Finite := ⟨Set.toFinite M.E⟩
  have hcol2 : M.Colorable 2 := completeFour_cycleMatroid_colorable_two
  have hnot1 : ¬ M.Colorable 1 := fun h ↦ by
    rw [colorable_one_iff] at h
    refine completeFour_not_indep_triangle (a := 0) (b := 1) (c := 2)
      (by decide) (by decide) (by decide) ?_ h
    intro e he
    rw [Graph.cycleMatroid_ground]
    rcases he with rfl | rfl | rfl
    · exact (completeFourGraph_isLink (u := 0) (v := 1) (by decide)).edge_mem
    · exact (completeFourGraph_isLink (u := 1) (v := 2) (by decide)).edge_mem
    · exact (completeFourGraph_isLink (u := 2) (v := 0) (by decide)).edge_mem
  obtain ⟨N, hN⟩ := hG.exists_isUnitPartitionMatroid_reduction hcol2
  exact ⟨hG, hfin, hcol2, hnot1, N, hN⟩

/-- **Intersection List-Coloring Witness on `M(K₄)`**: pairing `M(K₄)` with the free matroid
on `E(K₄)` gives a concrete loopless graphic + partition pair that is commonly `3`-choosable with
`commonListChromaticNumber ≤ 3` and `commonChromaticNumber = 2`. -/
theorem completeFour_freeOn_commonListColoring_witness :
    let M₁ := (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))).cycleMatroid
    let M₂ := freeOn M₁.E
    M₁.IsGraphic ∧ M₂.IsPartitionMatroid ∧ M₁.Loopless ∧ M₂.Loopless ∧
      M₁.IsCommonChoosable M₂ 3 ∧ M₁.commonListChromaticNumber M₂ ≤ 3 ∧
      M₁.commonChromaticNumber M₂ = 2 := by
  let M₁ := completeFourGraph.cycleMatroid
  let M₂ := freeOn M₁.E
  have hG₁ : M₁.IsGraphic := IsGraphic.of_cycleMatroid completeFourGraph
  have : M₁.Finite := ⟨Set.toFinite M₁.E⟩
  have hcol₁ : M₁.Colorable 2 := completeFour_cycleMatroid_colorable_two
  have : M₁.Loopless := hcol₁.loopless
  have hP₂ : M₂.IsPartitionMatroid := by
    let P : M₁.E → Set (Sym2 (Fin 4)) := fun e ↦ {e.val}
    have hP : Pairwise (Disjoint on P) := fun x y hxy ↦
      disjoint_singleton.mpr (Subtype.coe_ne_coe.mpr hxy)
    have hcov : M₁.E ⊆ ⋃ e : M₁.E, P e := fun e he ↦ mem_iUnion.mpr ⟨⟨e, he⟩, rfl⟩
    have heq : M₂ = partitionMatroid M₁.E P (fun _ ↦ 1) hP := by
      refine ext_indep rfl fun I (hIE : I ⊆ M₁.E) ↦ ?_
      rw [freeOn_indep_iff, partitionMatroid_indep_iff_of_subset hcov, and_iff_right hIE]
      exact iff_of_true hIE fun e ↦ (encard_le_encard inter_subset_right).trans (by simp [P])
    exact heq ▸ isPartitionMatroid_partitionMatroid M₁.E P (fun _ ↦ 1) hP hcov
  have hcol₂ : M₂.Colorable 1 := (colorable_one_iff M₂).mpr (freeOn_indep Subset.rfl)
  have : M₂.Loopless := hcol₂.loopless
  have hch3 : M₁.IsCommonChoosable M₂ 3 :=
    hG₁.isCommonChoosable_of_isPartitionMatroid hP₂ rfl hcol₁ hcol₂
  have hcom2 : M₁.CommonColorable M₂ 2 := by
    obtain ⟨Is, hIs, hcov⟩ := (colorable_iff).mp hcol₁
    exact ⟨rfl, Is, fun i ↦ ⟨hIs i, freeOn_indep ((hIs i).subset_ground)⟩, hcov⟩
  have hnot1 : ¬ M₁.CommonColorable M₂ 1 := fun h ↦
    completeFour_cycleMatroid_reduction_witness.2.2.2.1 h.colorable_left
  have hchi2 : M₁.commonChromaticNumber M₂ = 2 := by
    refine le_antisymm hcom2.commonChromaticNumber_le ?_
    simp only [commonChromaticNumber_def, Set.mem_ofPred_eq, le_iInf_iff]
    intro n hn
    by_contra! hlt
    exact hnot1 (hn.mono (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt)))
  exact ⟨hG₁, hP₂, ‹_›, ‹_›, hch3, hch3.commonListChromaticNumber_le, hchi2⟩

/-- **Negative Loop Witness**: the single-loop bouquet `Graph.bouquet () ({0} : Set (Fin 1))`
has cycle matroid `loopyOn {0}`, which is graphic and finite yet fails `Colorable k` for every
`k : ℕ`. -/
theorem bouquet_singleton_cycleMatroid_loop_witness :
    let G : Graph Unit (Fin 1) := Graph.bouquet () ({0} : Set (Fin 1))
    let M := G.cycleMatroid
    M = loopyOn ({0} : Set (Fin 1)) ∧ M.IsGraphic ∧ M.Finite ∧ ∀ k : ℕ, ¬ M.Colorable k := by
  let G : Graph Unit (Fin 1) := Graph.bouquet () ({0} : Set (Fin 1))
  let M := G.cycleMatroid
  have hE : M.E = (loopyOn ({0} : Set (Fin 1))).E := by
    rw [Graph.cycleMatroid_ground, Graph.edgeSet_banana, loopyOn_ground]
  have hEq : M = loopyOn ({0} : Set (Fin 1)) := by
    refine ext_indep hE fun I _ ↦ ?_
    rw [loopyOn_indep_iff]
    refine ⟨fun hInd ↦ ?_, fun hI0 ↦ hI0 ▸ M.empty_indep⟩
    by_contra hne
    have h0I : (0 : Fin 1) ∈ I := by
      obtain ⟨e, he⟩ := ne_empty_iff_nonempty.mp hne
      simpa [Fin.eq_zero e] using he
    have hloop : G.IsLoopAt 0 () := by simp [G]
    exact (Graph.cycleMatroid_indep_iff.mp hInd).2.loopless.not_isLoopAt 0 () ⟨h0I, hloop⟩
  have hG : M.IsGraphic := IsGraphic.of_cycleMatroid G
  have hfin : M.Finite := ⟨Set.toFinite M.E⟩
  have hnot : ∀ k : ℕ, ¬ M.Colorable k := fun k hcol ↦ by
    have hll : M.Loopless := hcol.loopless
    rw [hEq, loopyOn_isLoopless_iff] at hll
    exact (singleton_nonempty (0 : Fin 1)).ne_empty hll
  exact ⟨hEq, hG, hfin, hnot⟩

end Witnesses

end Matroid
