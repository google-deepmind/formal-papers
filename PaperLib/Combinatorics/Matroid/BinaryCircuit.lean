module

public import PaperLib.Combinatorics.Matroid.Representable

import Mathlib.Data.Set.SymmDiff
/-!
# Disjoint Circuit Decompositions and Symmetric-Difference Characterizations of Binary Matroids

This module develops finite pairwise-disjoint circuit decompositions
(`Matroid.IsCircuitDisjointUnion`) and establishes the symmetric-difference circuit
characterizations of binary matroids:

1. In an arbitrary binary matroid (without ground-set finiteness hypotheses), the symmetric
   difference of any two distinct circuits is dependent and hence contains a circuit, and the
   family of disjoint unions of circuits is closed under symmetric difference; in particular, the
   symmetric difference of any two circuits is a disjoint union of circuits.
2. For any finite matroid `M`, binarity (`M.IsBinary`) is equivalent to each of the following
   conditions on circuits `C₁, C₂` of `M`:
   - `symmDiff C₁ C₂` is dependent whenever `C₁ ≠ C₂`;
   - `symmDiff C₁ C₂` contains a circuit whenever `C₁ ≠ C₂`;
   - `symmDiff C₁ C₂` is a disjoint union of circuits for all circuits `C₁, C₂`.
3. Uniform matroid witnesses on `Fin 3` and `Fin 4`: `unif 2 3` and its dual `unif 1 3` are binary
   (with explicit distinct circuits `{0, 1}` and `{0, 2}` in `unif 1 3` whose symmetric difference
   `{1, 2}` is a circuit), whereas `unif 2 4` admits distinct circuits `{0, 1, 2}` and `{0, 1, 3}`
   whose symmetric difference `{2, 3}` is independent.

## Main declarations

* `Matroid.IsCircuitDisjointUnion`, `Matroid.isCircuitDisjointUnion_def`,
  `Matroid.isCircuitDisjointUnion_iff`, `Matroid.isCircuitDisjointUnion_empty`,
  `Matroid.IsCircuit.isCircuitDisjointUnion`, `Matroid.IsCircuitDisjointUnion.subset_ground`,
  `Matroid.IsCircuitDisjointUnion.disjoint_union`, `Matroid.IsCircuitDisjointUnion.symmDiff`:
  finite pairwise-disjoint unions of circuits and their closure properties.
* `Matroid.IsBinary.dep_symmDiff_of_isCircuit_of_ne`,
  `Matroid.IsBinary.exists_isCircuit_subset_symmDiff_of_ne`,
  `Matroid.IsBinary.isCircuitDisjointUnion_symmDiff`:
  symmetric differences of circuits in arbitrary binary matroids.
* `Matroid.isBinary_of_forall_isCircuit_symmDiff_dep`,
  `Matroid.isBinary_iff_forall_isCircuit_symmDiff_dep`,
  `Matroid.isBinary_iff_forall_exists_isCircuit_subset_symmDiff`,
  `Matroid.isBinary_iff_forall_isCircuitDisjointUnion_symmDiff`:
  symmetric-difference circuit characterizations of finite binary matroids.
* `Matroid.isBinary_unif_two_three_witness`, `Matroid.isBinary_unif_one_three_witness`,
  `Matroid.exists_isCircuit_symmDiff_isCircuit_unif_one_three`,
  `Matroid.exists_isCircuit_symmDiff_indep_unif_two_four`:
  positive and negative witnesses on `unif 2 3`, `unif 1 3`, and `unif 2 4`.

## References

* Ethan Partida, *Shifted and Threshold Matroids*, arXiv:2408.07810 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open Set

namespace Matroid

/-! ### 1. Disjoint Unions of Circuits -/

section DisjointUnion

variable {α : Type*}

/-- A subset `U : Set α` is a *disjoint union of circuits* of a matroid `M` if there exists a
finite family `Cs : Finset (Set α)` of pairwise disjoint circuits of `M` whose union equals `U`. -/
def IsCircuitDisjointUnion (M : Matroid α) (U : Set α) : Prop :=
  ∃ Cs : Finset (Set α),
    (∀ C ∈ Cs, M.IsCircuit C) ∧ (Cs : Set (Set α)).PairwiseDisjoint id ∧ U = ⋃₀ (Cs : Set (Set α))

/-- Unfolded equality form of `Matroid.IsCircuitDisjointUnion`. -/
theorem isCircuitDisjointUnion_def (M : Matroid α) (U : Set α) :
    M.IsCircuitDisjointUnion U =
      (∃ Cs : Finset (Set α),
        (∀ C ∈ Cs, M.IsCircuit C) ∧ (Cs : Set (Set α)).PairwiseDisjoint id ∧
          U = ⋃₀ (Cs : Set (Set α))) := by rfl

/-- Equivalence form of `Matroid.IsCircuitDisjointUnion`. -/
theorem isCircuitDisjointUnion_iff {M : Matroid α} {U : Set α} :
    M.IsCircuitDisjointUnion U ↔
      ∃ Cs : Finset (Set α),
        (∀ C ∈ Cs, M.IsCircuit C) ∧ (Cs : Set (Set α)).PairwiseDisjoint id ∧
          U = ⋃₀ (Cs : Set (Set α)) := by rfl

/-- The empty set is a disjoint union of circuits (witnessed by the empty family). -/
@[simp]
theorem isCircuitDisjointUnion_empty (M : Matroid α) : M.IsCircuitDisjointUnion ∅ :=
  ⟨∅, by simp, by simp, by simp⟩

/-- Every circuit of `M` is a disjoint union of circuits (witnessed by a singleton family). -/
theorem IsCircuit.isCircuitDisjointUnion {M : Matroid α} {C : Set α} (hC : M.IsCircuit C) :
    M.IsCircuitDisjointUnion C :=
  ⟨{C}, by simp [hC], by simp [pairwiseDisjoint_singleton], by simp⟩

/-- Every disjoint union of circuits of `M` is contained in the ground set `M.E`. -/
theorem IsCircuitDisjointUnion.subset_ground {M : Matroid α} {U : Set α}
    (hU : M.IsCircuitDisjointUnion U) : U ⊆ M.E := by
  obtain ⟨Cs, hCs, -, rfl⟩ := hU
  exact sUnion_subset fun C hC ↦ (hCs C hC).subset_ground

/-- The union of two disjoint subsets, each a disjoint union of circuits of `M`, is again a
disjoint union of circuits of `M`. -/
theorem IsCircuitDisjointUnion.disjoint_union {M : Matroid α} {U V : Set α}
    (hU : M.IsCircuitDisjointUnion U) (hV : M.IsCircuitDisjointUnion V) (hdisj : Disjoint U V) :
    M.IsCircuitDisjointUnion (U ∪ V) := by
  classical
  obtain ⟨Cs₁, hCs₁, hpd₁, rfl⟩ := hU
  obtain ⟨Cs₂, hCs₂, hpd₂, rfl⟩ := hV
  refine ⟨Cs₁ ∪ Cs₂, ?_, ?_, by rw [Finset.coe_union, sUnion_union]⟩
  · intro C hC
    rcases Finset.mem_union.mp hC with h1 | h2
    · exact hCs₁ C h1
    · exact hCs₂ C h2
  · rw [Finset.coe_union]
    intro A hA B hB hAB
    rcases hA with hA₁ | hA₂ <;> rcases hB with hB₁ | hB₂
    · exact hpd₁ hA₁ hB₁ hAB
    · exact hdisj.mono (subset_sUnion_of_mem hA₁) (subset_sUnion_of_mem hB₂)
    · exact hdisj.symm.mono (subset_sUnion_of_mem hA₂) (subset_sUnion_of_mem hB₁)
    · exact hpd₂ hA₂ hB₂ hAB

private lemma isCircuitDisjointUnion_finite {M : Matroid α} [Finitary M] {U : Set α}
    (hU : M.IsCircuitDisjointUnion U) : U.Finite := by
  obtain ⟨Cs, hCs, -, rfl⟩ := hU
  exact Cs.finite_toSet.sUnion fun C hC ↦ (hCs C hC).finite

private lemma isCircuitDisjointUnion_sdiff_mem {M : Matroid α} {Cs : Finset (Set α)}
    (hCs : ∀ C ∈ Cs, M.IsCircuit C) (hpd : (Cs : Set (Set α)).PairwiseDisjoint id)
    {D : Set α} (hD : D ∈ Cs) :
    M.IsCircuitDisjointUnion ((⋃₀ (Cs : Set (Set α))) \ D) := by
  classical
  refine ⟨Cs.erase D, fun C hC ↦ hCs C (Finset.mem_of_mem_erase hC),
    hpd.subset (by intro C hC; exact Finset.mem_of_mem_erase hC), ?_⟩
  ext x
  simp only [mem_sdiff, mem_sUnion, Finset.mem_coe, Finset.mem_erase]
  refine ⟨fun ⟨⟨C, hC, hxC⟩, hxD⟩ ↦ ⟨C, ⟨fun hCD ↦ hxD (hCD ▸ hxC), hC⟩, hxC⟩,
    fun ⟨C, ⟨hCD, hC⟩, hxC⟩ ↦ ⟨⟨C, hC, hxC⟩, fun hxD ↦ ?_⟩⟩
  exact Set.disjoint_left.mp (hpd hC hD hCD) hxC hxD

end DisjointUnion

/-! ### 2. Symmetric Differences of Circuits in Binary Matroids and Symmetric-Difference Closure -/

section SymmDiffClosure

variable {α : Type*}

private lemma ncard_symmDiff_add_two_mul_ncard_inter {A B : Set α}
    (hA : A.Finite) (hB : B.Finite) :
    (symmDiff A B).ncard + 2 * (A ∩ B).ncard = A.ncard + B.ncard := by
  have hsd : symmDiff A B = (A \ B) ∪ (B \ A) := rfl
  have hunion : (symmDiff A B).ncard = (A \ B).ncard + (B \ A).ncard := by
    rw [hsd, ncard_union_eq disjoint_sdiff_sdiff hA.sdiff hB.sdiff]
  have h1 : (A \ B).ncard + (A ∩ B).ncard = A.ncard := by
    rw [← ncard_union_eq disjoint_sdiff_inter hA.sdiff (hA.subset inter_subset_left),
      sdiff_union_inter]
  have h2 : (B \ A).ncard + (A ∩ B).ncard = B.ncard := by
    rw [inter_comm, ← ncard_union_eq disjoint_sdiff_inter hB.sdiff (hB.subset inter_subset_left),
      sdiff_union_inter]
  omega

private lemma inter_symmDiff_right (A B K : Set α) :
    symmDiff A B ∩ K = symmDiff (A ∩ K) (B ∩ K) := by
  ext x
  simp only [mem_inter_iff, mem_symmDiff]
  tauto

/-- In any binary matroid `M` (without ground-set finiteness assumptions), the symmetric difference
of any two distinct circuits `C₁` and `C₂` is dependent in `M`. -/
theorem IsBinary.dep_symmDiff_of_isCircuit_of_ne {M : Matroid α} (hM : M.IsBinary)
    {C₁ C₂ : Set α} (hC₁ : M.IsCircuit C₁) (hC₂ : M.IsCircuit C₂) (hne : C₁ ≠ C₂) :
    M.Dep (symmDiff C₁ C₂) := by
  have hsubE : symmDiff C₁ C₂ ⊆ M.E :=
    symmDiff_subset_union.trans (union_subset hC₁.subset_ground hC₂.subset_ground)
  have hnot_sub : ¬ C₁ ⊆ C₂ := fun hsub ↦ hne (hC₁.eq_of_subset_isCircuit hC₂ hsub)
  obtain ⟨e, heC₁, heC₂⟩ := not_subset.mp hnot_sub
  have he_sd : e ∈ symmDiff C₁ C₂ := Or.inl ⟨heC₁, heC₂⟩
  rw [dep_iff, and_iff_left hsubE]
  intro hind
  obtain ⟨K, hK, hK_inter⟩ := hind.exists_isCocircuit_inter_eq_mem he_sd
  have hC₁fin : (C₁ ∩ K).Finite := (hM.finite_of_isCircuit hC₁).subset inter_subset_left
  have hC₂fin : (C₂ ∩ K).Finite := (hM.finite_of_isCircuit hC₂).subset inter_subset_left
  have hev₁ : Even (C₁ ∩ K).ncard := hM.even_ncard_inter_of_isCircuit_of_isCocircuit hC₁ hK
  have hev₂ : Even (C₂ ∩ K).ncard := hM.even_ncard_inter_of_isCircuit_of_isCocircuit hC₂ hK
  have hcard_sd : (symmDiff (C₁ ∩ K) (C₂ ∩ K)).ncard = 1 := by
    rw [← inter_symmDiff_right, inter_comm, hK_inter, ncard_singleton]
  have hsum := ncard_symmDiff_add_two_mul_ncard_inter hC₁fin hC₂fin
  rw [hcard_sd] at hsum
  obtain ⟨k₁, hk₁⟩ := hev₁
  obtain ⟨k₂, hk₂⟩ := hev₂
  omega

/-- In any binary matroid `M`, the symmetric difference of any two distinct circuits contains a
circuit of `M`. -/
theorem IsBinary.exists_isCircuit_subset_symmDiff_of_ne {M : Matroid α} (hM : M.IsBinary)
    {C₁ C₂ : Set α} (hC₁ : M.IsCircuit C₁) (hC₂ : M.IsCircuit C₂) (hne : C₁ ≠ C₂) :
    ∃ C ⊆ symmDiff C₁ C₂, M.IsCircuit C :=
  (hM.dep_symmDiff_of_isCircuit_of_ne hC₁ hC₂ hne).exists_isCircuit_subset

private lemma two_circuit_symmDiff_step {M : Matroid α} [Finitary M] {n : ℕ}
    (ih : ∀ m < n, ∀ ⦃U V : Set α⦄, (U ∪ V).ncard = m →
      M.IsCircuitDisjointUnion U → M.IsCircuitDisjointUnion V →
      M.IsCircuitDisjointUnion (symmDiff U V))
    {D₁ E₁ C₃ : Set α} (hD₁ : M.IsCircuit D₁) (hE₁ : M.IsCircuit E₁) (hC₃ : M.IsCircuit C₃)
    (hle : (D₁ ∪ E₁).ncard ≤ n) (hz : (D₁ ∩ E₁).Nonempty)
    (hC₃_sub : C₃ ⊆ symmDiff D₁ E₁) {y : α} (hy : y ∈ (E₁ \ D₁) \ C₃) :
    M.IsCircuitDisjointUnion (symmDiff D₁ E₁) := by
  obtain ⟨z, hzD₁, hzE₁⟩ := hz
  have hED_indep : M.Indep (E₁ \ D₁) :=
    (hE₁.sdiff_singleton_indep hzE₁).subset fun a ha ↦ ⟨ha.1, fun hza ↦ ha.2 (hza ▸ hzD₁)⟩
  have hC₃_meet : (C₃ ∩ (D₁ \ E₁)).Nonempty := by
    by_contra hnot
    rw [not_nonempty_iff_eq_empty] at hnot
    have hsub_ED : C₃ ⊆ E₁ \ D₁ := fun a ha ↦ by
      rcases hC₃_sub ha with h1 | h2
      · exact False.elim (eq_empty_iff_forall_notMem.mp hnot a ⟨ha, h1⟩)
      · exact h2
    exact hC₃.not_indep (hED_indep.subset hsub_ED)
  obtain ⟨x, hxC₃, hxD₁, hxE₁⟩ := hC₃_meet
  have hDE_fin : (D₁ ∪ E₁).Finite := hD₁.finite.union hE₁.finite
  have hssub₁ : D₁ ∪ C₃ ⊂ D₁ ∪ E₁ := by
    refine ssubset_iff_subset_ne.mpr ⟨union_subset subset_union_left
      (hC₃_sub.trans symmDiff_subset_union), fun heq ↦ ?_⟩
    have hy_mem : y ∈ D₁ ∪ C₃ := heq ▸ mem_union_right D₁ hy.1.1
    rcases hy_mem with hyD | hyC
    · exact hy.1.2 hyD
    · exact hy.2 hyC
  have hlt₁ : (D₁ ∪ C₃).ncard < n := (ncard_lt_ncard hssub₁ hDE_fin).trans_le hle
  have hW₁ : M.IsCircuitDisjointUnion (symmDiff D₁ C₃) :=
    ih _ hlt₁ rfl hD₁.isCircuitDisjointUnion hC₃.isCircuitDisjointUnion
  have hssub₂ : symmDiff D₁ C₃ ∪ E₁ ⊂ D₁ ∪ E₁ := by
    refine ssubset_iff_subset_ne.mpr ⟨union_subset
      (symmDiff_subset_union.trans hssub₁.subset) subset_union_right, fun heq ↦ ?_⟩
    have hx_mem : x ∈ symmDiff D₁ C₃ ∪ E₁ := heq ▸ mem_union_left E₁ hxD₁
    rcases hx_mem with (⟨-, hx_notC₃⟩ | ⟨-, hx_notD₁⟩) | hx_inE₁
    · exact hx_notC₃ hxC₃
    · exact hx_notD₁ hxD₁
    · exact hxE₁ hx_inE₁
  have hlt₂ : (symmDiff D₁ C₃ ∪ E₁).ncard < n := (ncard_lt_ncard hssub₂ hDE_fin).trans_le hle
  have hW₂ : M.IsCircuitDisjointUnion (symmDiff (symmDiff D₁ C₃) E₁) :=
    ih _ hlt₂ rfl hW₁ hE₁.isCircuitDisjointUnion
  have hsd_eq : symmDiff (symmDiff D₁ C₃) E₁ = symmDiff D₁ E₁ \ C₃ := by
    ext a
    have haC := @hC₃_sub a
    simp only [mem_symmDiff, mem_sdiff] at haC ⊢
    tauto
  rw [hsd_eq] at hW₂
  have hunion_eq : symmDiff D₁ E₁ \ C₃ ∪ C₃ = symmDiff D₁ E₁ := sdiff_union_of_subset hC₃_sub
  rw [← hunion_eq]
  exact hW₂.disjoint_union hC₃.isCircuitDisjointUnion disjoint_sdiff_left

private lemma two_circuit_symmDiff_of_ih {M : Matroid α} [Finitary M]
    (hdep : ∀ ⦃C₁ C₂ : Set α⦄, M.IsCircuit C₁ → M.IsCircuit C₂ → C₁ ≠ C₂ →
      M.Dep (symmDiff C₁ C₂))
    {n : ℕ}
    (ih : ∀ m < n, ∀ ⦃U V : Set α⦄, (U ∪ V).ncard = m →
      M.IsCircuitDisjointUnion U → M.IsCircuitDisjointUnion V →
      M.IsCircuitDisjointUnion (symmDiff U V))
    {D₁ E₁ : Set α} (hD₁ : M.IsCircuit D₁) (hE₁ : M.IsCircuit E₁)
    (hle : (D₁ ∪ E₁).ncard ≤ n) :
    M.IsCircuitDisjointUnion (symmDiff D₁ E₁) := by
  by_cases hDE_eq : D₁ = E₁
  · subst hDE_eq
    rw [symmDiff_self]
    exact isCircuitDisjointUnion_empty M
  by_cases hdisj : Disjoint D₁ E₁
  · rw [hdisj.symmDiff_eq_sup]
    exact hD₁.isCircuitDisjointUnion.disjoint_union hE₁.isCircuitDisjointUnion hdisj
  have hz : (D₁ ∩ E₁).Nonempty := not_disjoint_iff_nonempty_inter.mp hdisj
  obtain ⟨C₃, hC₃_sub, hC₃⟩ := (hdep hD₁ hE₁ hDE_eq).exists_isCircuit_subset
  by_cases hC₃_eq : C₃ = symmDiff D₁ E₁
  · exact hC₃_eq ▸ hC₃.isCircuitDisjointUnion
  obtain ⟨y, hy_sd, hyC₃⟩ := exists_of_ssubset (hC₃_sub.ssubset_of_ne hC₃_eq)
  rcases hy_sd with hyDE | hyED
  · rw [symmDiff_comm]
    exact two_circuit_symmDiff_step ih hE₁ hD₁ hC₃ (by rwa [union_comm])
      (by rwa [inter_comm]) (symmDiff_comm D₁ E₁ ▸ hC₃_sub) ⟨hyDE, hyC₃⟩
  · exact two_circuit_symmDiff_step ih hD₁ hE₁ hC₃ hle hz hC₃_sub ⟨hyED, hyC₃⟩

private lemma isCircuitDisjointUnion_symmDiff_of_forall_dep {M : Matroid α} [Finitary M]
    (hdep : ∀ ⦃C₁ C₂ : Set α⦄, M.IsCircuit C₁ → M.IsCircuit C₂ → C₁ ≠ C₂ →
      M.Dep (symmDiff C₁ C₂)) :
    ∀ ⦃U V : Set α⦄, M.IsCircuitDisjointUnion U → M.IsCircuitDisjointUnion V →
      M.IsCircuitDisjointUnion (symmDiff U V) := by
  suffices hmain : ∀ n : ℕ, ∀ ⦃U V : Set α⦄, (U ∪ V).ncard = n →
      M.IsCircuitDisjointUnion U → M.IsCircuitDisjointUnion V →
      M.IsCircuitDisjointUnion (symmDiff U V) from
    fun U V hU hV ↦ hmain (U ∪ V).ncard rfl hU hV
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U V hn hU hV
    by_cases hdisj : Disjoint U V
    · rw [hdisj.symmDiff_eq_sup]
      exact hU.disjoint_union hV hdisj
    obtain ⟨z, hzU, hzV⟩ := not_disjoint_iff_nonempty_inter.mp hdisj
    have hUV_fin : (U ∪ V).Finite :=
      (isCircuitDisjointUnion_finite hU).union (isCircuitDisjointUnion_finite hV)
    obtain ⟨Cs₁, hCs₁, hpd₁, rfl⟩ := hU
    obtain ⟨Cs₂, hCs₂, hpd₂, rfl⟩ := hV
    obtain ⟨D₁, hD₁_mem, hzD₁⟩ := mem_sUnion.mp hzU
    obtain ⟨E₁, hE₁_mem, hzE₁⟩ := mem_sUnion.mp hzV
    have hD₁U : D₁ ⊆ ⋃₀ (Cs₁ : Set (Set α)) := subset_sUnion_of_mem hD₁_mem
    have hE₁V : E₁ ⊆ ⋃₀ (Cs₂ : Set (Set α)) := subset_sUnion_of_mem hE₁_mem
    have hDE_le : (D₁ ∪ E₁).ncard ≤ n :=
      hn ▸ ncard_le_ncard (union_subset_union hD₁U hE₁V) hUV_fin
    have hW : M.IsCircuitDisjointUnion (symmDiff D₁ E₁) :=
      two_circuit_symmDiff_of_ih hdep ih (hCs₁ D₁ hD₁_mem) (hCs₂ E₁ hE₁_mem) hDE_le
    let U' := (⋃₀ (Cs₁ : Set (Set α))) \ D₁
    let V' := (⋃₀ (Cs₂ : Set (Set α))) \ E₁
    have hU' : M.IsCircuitDisjointUnion U' := isCircuitDisjointUnion_sdiff_mem hCs₁ hpd₁ hD₁_mem
    have hV' : M.IsCircuitDisjointUnion V' := isCircuitDisjointUnion_sdiff_mem hCs₂ hpd₂ hE₁_mem
    have hssub₁ : U' ∪ V' ⊂ ⋃₀ (Cs₁ : Set (Set α)) ∪ ⋃₀ (Cs₂ : Set (Set α)) := by
      refine ssubset_iff_subset_ne.mpr ⟨union_subset_union sdiff_subset sdiff_subset, fun heq ↦ ?_⟩
      have hz_mem : z ∈ U' ∪ V' := heq ▸ mem_union_left _ hzU
      rcases hz_mem with ⟨-, hz_notD⟩ | ⟨-, hz_notE⟩
      · exact hz_notD hzD₁
      · exact hz_notE hzE₁
    have hlt₁ : (U' ∪ V').ncard < n := hn ▸ ncard_lt_ncard hssub₁ hUV_fin
    have hUV' : M.IsCircuitDisjointUnion (symmDiff U' V') := ih _ hlt₁ rfl hU' hV'
    have hssub₂ : symmDiff U' V' ∪ symmDiff D₁ E₁ ⊂
        ⋃₀ (Cs₁ : Set (Set α)) ∪ ⋃₀ (Cs₂ : Set (Set α)) := by
      refine ssubset_iff_subset_ne.mpr
        ⟨union_subset (symmDiff_subset_union.trans hssub₁.subset)
          (symmDiff_subset_union.trans (union_subset_union hD₁U hE₁V)), fun heq ↦ ?_⟩
      have hz_mem : z ∈ symmDiff U' V' ∪ symmDiff D₁ E₁ := heq ▸ mem_union_left _ hzU
      rcases hz_mem with h1 | (⟨-, hz_notE⟩ | ⟨-, hz_notD⟩)
      · rcases symmDiff_subset_union h1 with ⟨-, hz_notD⟩ | ⟨-, hz_notE⟩
        · exact hz_notD hzD₁
        · exact hz_notE hzE₁
      · exact hz_notE hzE₁
      · exact hz_notD hzD₁
    have hlt₂ : (symmDiff U' V' ∪ symmDiff D₁ E₁).ncard < n := hn ▸ ncard_lt_ncard hssub₂ hUV_fin
    have hres := ih _ hlt₂ rfl hUV' hW
    have hsd_eq : symmDiff (symmDiff U' V') (symmDiff D₁ E₁) =
        symmDiff (⋃₀ (Cs₁ : Set (Set α))) (⋃₀ (Cs₂ : Set (Set α))) := by
      ext a
      have haD := @hD₁U a
      have haE := @hE₁V a
      simp only [U', V', mem_symmDiff, mem_sdiff] at haD haE ⊢
      tauto
    rwa [hsd_eq] at hres

/-- In any binary matroid `M`, the family of disjoint unions of circuits is closed under symmetric
difference. -/
theorem IsCircuitDisjointUnion.symmDiff {M : Matroid α} {U V : Set α} (hM : M.IsBinary)
    (hU : M.IsCircuitDisjointUnion U) (hV : M.IsCircuitDisjointUnion V) :
    M.IsCircuitDisjointUnion (_root_.symmDiff U V) := by
  have := hM.finitary
  exact isCircuitDisjointUnion_symmDiff_of_forall_dep
    (fun _ _ ↦ hM.dep_symmDiff_of_isCircuit_of_ne) hU hV

/-- In any binary matroid `M` (including infinite binary matroids), the symmetric difference of any
two circuits is a finite pairwise-disjoint union of circuits of `M`. -/
theorem IsBinary.isCircuitDisjointUnion_symmDiff {M : Matroid α} (hM : M.IsBinary)
    {C₁ C₂ : Set α} (hC₁ : M.IsCircuit C₁) (hC₂ : M.IsCircuit C₂) :
    M.IsCircuitDisjointUnion (symmDiff C₁ C₂) :=
  hC₁.isCircuitDisjointUnion.symmDiff hM hC₂.isCircuitDisjointUnion

end SymmDiffClosure

/-! ### 3. Symmetric-Difference Characterizations of Finite Binary Matroids -/

section Characterizations

variable {α : Type*}

private lemma ncard_biUnion_finset {ι : Type*} {s : Finset ι} {f : ι → Set α}
    (hpd : (s : Set ι).PairwiseDisjoint f) (hfin : ∀ i ∈ s, (f i).Finite) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    have hpd_t : (t : Set ι).PairwiseDisjoint f :=
      hpd.subset (by intro x hx; exact Finset.mem_insert_of_mem hx)
    have hfin_t : ∀ i ∈ t, (f i).Finite := fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    have hdisj : Disjoint (f a) (⋃ i ∈ t, f i) := by
      rw [disjoint_iUnion₂_right]
      intro i hi
      exact hpd (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hi)
        (fun hai ↦ hat (hai ▸ hi))
    have hfin_u : (⋃ i ∈ t, f i).Finite := t.finite_toSet.biUnion hfin_t
    rw [Finset.set_biUnion_insert,
      ncard_union_eq hdisj (hfin a (Finset.mem_insert_self a t)) hfin_u,
      ih hpd_t hfin_t, Finset.sum_insert hat]

private lemma even_finset_sum {ι : Type*} {s : Finset ι} {g : ι → ℕ}
    (h : ∀ i ∈ s, Even (g i)) : Even (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma isBinary_of_forall_isCircuitDisjointUnion_symmDiff {M : Matroid α} [M.Finite]
    (hsymm : ∀ ⦃C₁ C₂ : Set α⦄, M.IsCircuit C₁ → M.IsCircuit C₂ →
      M.IsCircuitDisjointUnion (symmDiff C₁ C₂)) :
    M.IsBinary := by
  rw [isBinary_iff_forall_isCircuit_isCocircuit_even]
  have hEfin : M.E.Finite := M.ground_finite
  suffices hmain : ∀ (K : Set α), M.IsCocircuit K → ∀ n : ℕ, ∀ ⦃C : Set α⦄,
      M.IsCircuit C → (C ∩ K).ncard = n → Even n from
    fun C K hC hK ↦ hmain K hK (C ∩ K).ncard hC rfl
  intro K hK n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro C hC hn
    by_contra hnot_even
    have hn_ne : n ≠ 0 := fun h0 ↦ hnot_even (h0 ▸ Even.zero)
    have hCK_ne : (C ∩ K).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      rw [hempty, ncard_empty] at hn
      exact hn_ne hn.symm
    obtain ⟨x, hxCK, z, hzCK, hxz⟩ := hC.isCocircuit_inter_nontrivial hK hCK_ne
    obtain ⟨B', hB', hKB'⟩ := (hK.isCircuit.sdiff_singleton_indep hzCK.2).exists_isBase_superset
    have hzB' : z ∉ B' := fun hzB' ↦
      hK.isCircuit.not_indep (hB'.indep.subset fun a ha ↦
        (eq_or_ne a z).elim (fun h ↦ h ▸ hzB') fun hne ↦ hKB' ⟨ha, hne⟩)
    let B : Set α := M.E \ B'
    have hB : M.IsBase B := by
      have hc := hB'.compl_isBase_dual
      rwa [dual_dual, dual_ground] at hc
    have hKE : K ⊆ M.E := hK.subset_ground
    have hBK : B ∩ K = {z} := by
      ext a
      simp only [B, mem_inter_iff, mem_sdiff, mem_singleton_iff]
      constructor
      · rintro ⟨⟨-, haB'⟩, haK⟩
        by_contra haz
        exact haB' (hKB' ⟨haK, haz⟩)
      · rintro rfl
        exact ⟨⟨hKE hzCK.2, hzB'⟩, hzCK.2⟩
    have hxB : x ∉ B := fun hx_inB ↦ hxz (mem_singleton_iff.mp (hBK ▸ ⟨hx_inB, hxCK.2⟩))
    let Cx := M.fundCircuit x B
    have hCx : M.IsCircuit Cx := hB.fundCircuit_isCircuit (hKE hxCK.2) hxB
    have hCxK_sub : Cx ∩ K ⊆ {x, z} := by
      intro a ⟨haCx, haK⟩
      rcases M.fundCircuit_subset_insert x B haCx with rfl | haB
      · exact mem_insert a {z}
      · exact mem_insert_of_mem x (hBK ▸ ⟨haB, haK⟩)
    have hx_CxK : x ∈ Cx ∩ K := ⟨M.mem_fundCircuit x B, hxCK.2⟩
    have hCxK_eq : Cx ∩ K = {x, z} := by
      refine Subset.antisymm hCxK_sub ?_
      rw [insert_subset_iff, singleton_subset_iff]
      refine ⟨hx_CxK, ?_⟩
      by_contra hz_not
      have hsing : Cx ∩ K = {x} :=
        Subset.antisymm (fun a ha ↦ (hCxK_sub ha).elim id fun haz ↦
          False.elim (hz_not (mem_singleton_iff.mp haz ▸ ha))) (singleton_subset_iff.mpr hx_CxK)
      exact hCx.inter_isCocircuit_ne_singleton hK hsing
    obtain ⟨Cs, hCs, hpd, hsd_eq⟩ := hsymm hC hCx
    have hunion_eq : (⋃ C' ∈ Cs, C' ∩ K) = (C ∩ K) \ {x, z} := by
      have h1 : (⋃ C' ∈ Cs, C' ∩ K) = ⋃₀ (Cs : Set (Set α)) ∩ K := by
        ext a
        simp only [mem_iUnion, Finset.mem_coe, mem_inter_iff, mem_sUnion]
        exact ⟨fun ⟨i, hi, ha⟩ ↦ ⟨⟨i, hi, ha.1⟩, ha.2⟩,
          fun ⟨⟨i, hi, ha⟩, haK⟩ ↦ ⟨i, hi, ha, haK⟩⟩
      rw [h1, ← hsd_eq, inter_symmDiff_right, hCxK_eq]
      ext a
      have hx_in := hxCK
      have hz_in := hzCK
      simp only [mem_symmDiff, mem_sdiff, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro (⟨haCK, hnot⟩ | ⟨ha_xz, hnotCK⟩)
        · exact ⟨haCK, hnot⟩
        · rcases ha_xz with rfl | rfl
          · exact False.elim (hnotCK hx_in)
          · exact False.elim (hnotCK hz_in)
      · exact fun ⟨haCK, hnot⟩ ↦ Or.inl ⟨haCK, hnot⟩
    have hpd_K : (Cs : Set (Set α)).PairwiseDisjoint (fun C' ↦ C' ∩ K) :=
      fun A hA D hD hAD ↦ (hpd hA hD hAD).mono inter_subset_left inter_subset_left
    have hCK_fin : (C ∩ K).Finite := hEfin.subset (inter_subset_right.trans hKE)
    have hsum_card : ∑ C' ∈ Cs, (C' ∩ K).ncard = ((C ∩ K) \ {x, z}).ncard := by
      rw [← ncard_biUnion_finset hpd_K
        (fun C' _ ↦ hEfin.subset (inter_subset_right.trans hKE)), hunion_eq]
    have hxz_sub : ({x, z} : Set α) ⊆ C ∩ K := by
      rw [insert_subset_iff, singleton_subset_iff]; exact ⟨hxCK, hzCK⟩
    have hxz_card : ({x, z} : Set α).ncard = 2 := ncard_pair hxz
    have hsdiff_card : ((C ∩ K) \ {x, z}).ncard + 2 = n := by
      rw [← hxz_card, ← ncard_union_eq disjoint_sdiff_left hCK_fin.sdiff
        (hCK_fin.subset hxz_sub), sdiff_union_of_subset hxz_sub, hn]
    have hnot_all_even : ¬ ∀ C' ∈ Cs, Even (C' ∩ K).ncard := fun hall ↦ by
      obtain ⟨k, hk⟩ := even_finset_sum hall
      rw [hsum_card] at hk
      exact hnot_even ⟨k + 1, by omega⟩
    push Not at hnot_all_even
    obtain ⟨C', hC'_mem, hC'_odd⟩ := hnot_all_even
    have hC'_sub : C' ∩ K ⊆ (C ∩ K) \ {x, z} := by
      rw [← hunion_eq]
      exact fun a ha ↦ mem_biUnion hC'_mem ha
    have hC'_le : (C' ∩ K).ncard ≤ ((C ∩ K) \ {x, z}).ncard :=
      ncard_le_ncard hC'_sub hCK_fin.sdiff
    exact Nat.not_even_iff_odd.mpr hC'_odd (ih (C' ∩ K).ncard (by omega) (hCs C' hC'_mem) rfl)

/-- If the symmetric difference of any two distinct circuits of a finite matroid `M` is dependent,
then `M` is binary. -/
theorem isBinary_of_forall_isCircuit_symmDiff_dep {M : Matroid α} [M.Finite]
    (h : ∀ ⦃C₁ C₂ : Set α⦄, M.IsCircuit C₁ → M.IsCircuit C₂ → C₁ ≠ C₂ →
      M.Dep (symmDiff C₁ C₂)) :
    M.IsBinary :=
  isBinary_of_forall_isCircuitDisjointUnion_symmDiff fun _ _ hC₁ hC₂ ↦
    isCircuitDisjointUnion_symmDiff_of_forall_dep h hC₁.isCircuitDisjointUnion
      hC₂.isCircuitDisjointUnion

/-- **Symmetric-Difference Dependence Characterization of Finite Binary Matroids**: a finite
matroid `M` is binary if and only if the symmetric difference of any two distinct circuits of `M`
is dependent. -/
theorem isBinary_iff_forall_isCircuit_symmDiff_dep {M : Matroid α} [M.Finite] :
    M.IsBinary ↔
      ∀ ⦃C₁ C₂ : Set α⦄, M.IsCircuit C₁ → M.IsCircuit C₂ → C₁ ≠ C₂ →
        M.Dep (symmDiff C₁ C₂) :=
  ⟨fun hM _ _ hC₁ hC₂ hne ↦ hM.dep_symmDiff_of_isCircuit_of_ne hC₁ hC₂ hne,
    isBinary_of_forall_isCircuit_symmDiff_dep⟩

/-- **Circuit-Containment Symmetric-Difference Characterization of Finite Binary Matroids**: a
finite matroid `M` is binary if and only if the symmetric difference of any two distinct circuits
of `M` contains a circuit of `M`. -/
theorem isBinary_iff_forall_exists_isCircuit_subset_symmDiff {M : Matroid α} [M.Finite] :
    M.IsBinary ↔
      ∀ ⦃C₁ C₂ : Set α⦄, M.IsCircuit C₁ → M.IsCircuit C₂ → C₁ ≠ C₂ →
        ∃ C ⊆ symmDiff C₁ C₂, M.IsCircuit C :=
  ⟨fun hM _ _ hC₁ hC₂ hne ↦ hM.exists_isCircuit_subset_symmDiff_of_ne hC₁ hC₂ hne,
    fun h ↦ isBinary_of_forall_isCircuit_symmDiff_dep fun C₁ C₂ hC₁ hC₂ hne ↦ by
      obtain ⟨C, hCsub, hC⟩ := h hC₁ hC₂ hne
      exact hC.dep.superset hCsub
        (symmDiff_subset_union.trans (union_subset hC₁.subset_ground hC₂.subset_ground))⟩

/-- **Disjoint-Circuit-Union Symmetric-Difference Characterization of Finite Binary Matroids**: a
finite matroid `M` is binary if and only if the symmetric difference of any two circuits of `M` is
a disjoint union of circuits of `M`. -/
theorem isBinary_iff_forall_isCircuitDisjointUnion_symmDiff {M : Matroid α} [M.Finite] :
    M.IsBinary ↔
      ∀ ⦃C₁ C₂ : Set α⦄, M.IsCircuit C₁ → M.IsCircuit C₂ →
        M.IsCircuitDisjointUnion (symmDiff C₁ C₂) :=
  ⟨fun hM _ _ hC₁ hC₂ ↦ hM.isCircuitDisjointUnion_symmDiff hC₁ hC₂,
    isBinary_of_forall_isCircuitDisjointUnion_symmDiff⟩

end Characterizations

/-! ### 4. Positive and Negative Witnesses on Uniform Matroids -/

section Witnesses

/-- Positive witness: the triangle uniform matroid `unif 2 3` ($U_{2,3}$) on `Fin 3` is binary. -/
theorem isBinary_unif_two_three_witness : (unif 2 3).IsBinary := by
  refine isBinary_of_forall_isCircuit_symmDiff_dep fun C₁ C₂ hC₁ hC₂ hne ↦ ?_
  have hc₁ : C₁.ncard = 3 := by
    have h := unif_isCircuit_iff.mp hC₁
    rw [← (toFinite C₁).cast_ncard_eq] at h
    exact Nat.cast_inj.mp h
  have hc₂ : C₂.ncard = 3 := by
    have h := unif_isCircuit_iff.mp hC₂
    rw [← (toFinite C₂).cast_ncard_eq] at h
    exact Nat.cast_inj.mp h
  have huniv : (univ : Set (Fin 3)).ncard = 3 := by simp
  have h₁ : C₁ = univ := eq_of_subset_of_ncard_le (subset_univ C₁) (by omega) finite_univ
  have h₂ : C₂ = univ := eq_of_subset_of_ncard_le (subset_univ C₂) (by omega) finite_univ
  exact False.elim (hne (h₁.trans h₂.symm))

/-- Positive witness: the `3`-element uniform matroid `unif 1 3` ($U_{1,3}$, dual to `unif 2 3`) is
binary. -/
theorem isBinary_unif_one_three_witness : (unif 1 3).IsBinary := by
  have hd : (unif 2 3)✶ = unif 1 3 := unif_dual_eq (by omega)
  exact hd ▸ isBinary_unif_two_three_witness.dual

/-- Non-vacuous positive circuit witness on `Fin 3`: in the binary matroid `unif 1 3`, the distinct
circuits `{0, 1}` and `{0, 2}` have symmetric difference `{1, 2}`, which is again a circuit of
`unif 1 3`. -/
theorem exists_isCircuit_symmDiff_isCircuit_unif_one_three :
    ∃ C₁ C₂ : Set (Fin 3),
      (unif 1 3).IsCircuit C₁ ∧ (unif 1 3).IsCircuit C₂ ∧ C₁ ≠ C₂ ∧
        (unif 1 3).IsCircuit (symmDiff C₁ C₂) := by
  refine ⟨{(0 : Fin 3), 1}, {(0 : Fin 3), 2}, ?_, ?_, ?_, ?_⟩
  · rw [unif_isCircuit_iff, encard_pair (by decide)]
    norm_num
  · rw [unif_isCircuit_iff, encard_pair (by decide)]
    norm_num
  · intro h
    have hmem : (1 : Fin 3) ∈ ({(0 : Fin 3), 2} : Set (Fin 3)) := h ▸ mem_insert_of_mem 0 rfl
    simp only [mem_insert_iff, mem_singleton_iff] at hmem
    omega
  · have hsd : symmDiff ({(0 : Fin 3), 1} : Set (Fin 3)) {0, 2} = {1, 2} := by
      ext i
      simp only [mem_symmDiff, mem_insert_iff, mem_singleton_iff]
      fin_cases i <;> decide
    rw [hsd, unif_isCircuit_iff, encard_pair (by decide)]
    norm_num

/-- Negative circuit witness on `Fin 4`: in `unif 2 4` ($U_{2,4}$), `{0, 1, 2}` and `{0, 1, 3}` are
distinct circuits whose symmetric difference `{2, 3}` is independent. -/
theorem exists_isCircuit_symmDiff_indep_unif_two_four :
    ∃ C₁ C₂ : Set (Fin 4),
      (unif 2 4).IsCircuit C₁ ∧ (unif 2 4).IsCircuit C₂ ∧ C₁ ≠ C₂ ∧
        (unif 2 4).Indep (symmDiff C₁ C₂) := by
  let C₁ : Set (Fin 4) := {0, 1, 2}
  let C₂ : Set (Fin 4) := {0, 1, 3}
  refine ⟨C₁, C₂, ?_, ?_, ?_, ?_⟩
  · rw [unif_isCircuit_iff]
    change (insert (0 : Fin 4) ({1, 2} : Set (Fin 4))).encard = 3
    rw [encard_insert_of_notMem (by decide), encard_pair (by decide)]
    norm_num
  · rw [unif_isCircuit_iff]
    change (insert (0 : Fin 4) ({1, 3} : Set (Fin 4))).encard = 3
    rw [encard_insert_of_notMem (by decide), encard_pair (by decide)]
    norm_num
  · intro h
    have hmem : (2 : Fin 4) ∈ C₂ := h ▸ mem_insert_of_mem 0 (mem_insert_of_mem 1 rfl)
    simp only [C₂, mem_insert_iff, mem_singleton_iff] at hmem
    omega
  · have hsd : symmDiff C₁ C₂ = ({2, 3} : Set (Fin 4)) := by
      ext i
      simp only [C₁, C₂, mem_symmDiff, mem_insert_iff, mem_singleton_iff]
      fin_cases i <;> decide
    rw [hsd, unif_indep_iff, encard_pair (by decide)]
    norm_num

end Witnesses

end Matroid
