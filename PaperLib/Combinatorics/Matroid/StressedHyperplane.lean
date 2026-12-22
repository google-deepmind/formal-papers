module

public import PaperLib.Combinatorics.Matroid.Paving

import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Data.Finset.Powerset

/-!
# Subset Relaxation and Stressed Hyperplanes of Matroids

This module develops subset relaxation of matroids, stressed hyperplanes, their equivalence with
paving matroids, connectedness and rank formulas for stressed-hyperplane relaxations, and finite
relaxation chains from paving matroids to uniform matroids:

1. **Subset relaxation (`Matroid.CanRelaxSet`, `Matroid.relaxSet`)**:
   A subset `S ⊆ M.E` containing no base of `M` can be relaxed (`M.CanRelaxSet S`) when adjoining
   all finite `M.rank`-element subsets of `S` to the bases of `M` forms the base family of a
   matroid `M.relaxSet S` on `M.E`. We establish ground-set preservation, finiteness, rank
   preservation, disjointness of old and new bases, the exact basis-count increment
   `Nat.choose S.ncard M.rank`, and preservation of `Matroid.IsPaving`.
2. **Stressed hyperplanes and paving matroids (`Matroid.IsStressedHyperplane`,
   `Matroid.isPaving_iff_forall_isStressedHyperplane`)**:
   A hyperplane `H` of `M` is stressed if every finite `M.rank`-element subset of `H` is a circuit
   of `M`. A finite-rank matroid is paving if and only if every hyperplane is stressed.
3. **Stressed-hyperplane relaxation (`Matroid.IsStressedHyperplane.canRelaxSet`,
   `Matroid.IsStressedHyperplane.relaxSet_rk_eq`,
   `Matroid.IsStressedHyperplane.relaxSet_connected`)**:
   Every stressed hyperplane `H` of a finite-rank matroid satisfies `M.CanRelaxSet H`. When `M` is
   finite and `M.rank ≤ H.ncard`, we determine the independent sets and subset rank function of
   `M.relaxSet H` and prove via the fundamental bipartite graph that `M.relaxSet H` is connected
   even when `M` itself is disconnected.
4. **Paving relaxation chains (`Matroid.IsPaving.exists_relaxSet_chain_eq_unifOn`)**:
   Every finite non-uniform paving matroid admits a stressed hyperplane of cardinality at least
   `M.rank`, and every finite paving matroid reaches `unifOn M.E M.rank` via a finite sequence of
   such stressed-hyperplane relaxations, formalized under standard Lean axioms.

## Literature references

- Luis Ferroni, George D. Nasr, and Lorenzo Vecchi, *"Stressed Hyperplanes and Kazhdan–Lusztig
  Gamma-Positivity for Matroids"*, International Mathematics Research Notices (2023; online 2022).
- James Oxley, *Matroid Theory*, 2nd ed., Oxford University Press (2011).

## Main declarations

- `Matroid.CanRelaxSet`, `Matroid.canRelaxSet_def`, `Matroid.canRelaxSet_iff`,
  `Matroid.relaxSet`, `Matroid.relaxSet_def`, `Matroid.relaxSet_ground`,
  `Matroid.instFiniteRelaxSet`, `Matroid.CanRelaxSet.relaxSet_isBase_iff`,
  `Matroid.CanRelaxSet.isBase_relaxSet_of_isBase`,
  `Matroid.CanRelaxSet.isBase_relaxSet_of_subset`,
  `Matroid.CanRelaxSet.indep_relaxSet_of_indep`, `Matroid.CanRelaxSet.relaxSet_rankFinite`,
  `Matroid.CanRelaxSet.relaxSet_rank`, `Matroid.CanRelaxSet.ncard_isBase_relaxSet`,
  `Matroid.CanRelaxSet.relaxSet_isPaving`.
- `Matroid.IsStressedHyperplane`, `Matroid.isStressedHyperplane_def`,
  `Matroid.isStressedHyperplane_iff`, `Matroid.IsStressedHyperplane.isHyperplane`,
  `Matroid.IsStressedHyperplane.subset_ground`, `Matroid.IsStressedHyperplane.ssubset_ground`,
  `Matroid.isPaving_iff_forall_isStressedHyperplane`.
- `Matroid.IsStressedHyperplane.canRelaxSet`,
  `Matroid.IsStressedHyperplane.relaxSet_isBase_iff`,
  `Matroid.IsStressedHyperplane.relaxSet_rank`,
  `Matroid.IsStressedHyperplane.relaxSet_rankFinite`,
  `Matroid.IsStressedHyperplane.relaxSet_indep_iff`,
  `Matroid.IsStressedHyperplane.relaxSet_indep_iff_of_le_ncard`,
  `Matroid.IsStressedHyperplane.relaxSet_rk_eq`,
  `Matroid.IsStressedHyperplane.relaxSet_connected`,
  `Matroid.IsStressedHyperplane.relaxSet_isPaving`.
- `Matroid.IsPaving.exists_isStressedHyperplane_of_ne_unifOn`,
  `Matroid.IsPaving.exists_relaxSet_chain_eq_unifOn`,
  `Matroid.stressedHyperplane_disconnected_relaxSet_connected_witness`,
  `Matroid.stressedHyperplane_size_three_not_isCircuit_witness`.

## References

* Danai Deligeorgaki, Daniel McGinnis, Andrés R. Vindas-Meléndez, *Ehrhart Bounds for Panhandle
  and Paving Matroids through Enumeration of Chain Forests*, arXiv:2311.01640 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Set

namespace Matroid

/-! ### 1. Subset Relaxation (`CanRelaxSet`, `relaxSet`) -/

section SubsetRelaxation

variable {α : Type*} {M : Matroid α} {S B I : Set α}

/-- A subset `S : Set α` can be relaxed in `M` if `S ⊆ M.E`, `S` contains no base of `M`, and
adjoining all finite `M.rank`-element subsets of `S` to the bases of `M` yields the bases of a
matroid on `M.E`. -/
def CanRelaxSet (M : Matroid α) (S : Set α) : Prop :=
  S ⊆ M.E ∧ (∀ B ⊆ S, ¬ M.IsBase B) ∧
    ∃ M' : Matroid α, M'.E = M.E ∧
      ∀ B, M'.IsBase B ↔ M.IsBase B ∨ (B ⊆ S ∧ B.Finite ∧ B.ncard = M.rank)

/-- Unfolded definition of `Matroid.CanRelaxSet`. -/
theorem canRelaxSet_def (M : Matroid α) (S : Set α) :
    M.CanRelaxSet S =
      (S ⊆ M.E ∧ (∀ B ⊆ S, ¬ M.IsBase B) ∧
        ∃ M' : Matroid α, M'.E = M.E ∧
          ∀ B, M'.IsBase B ↔ M.IsBase B ∨ (B ⊆ S ∧ B.Finite ∧ B.ncard = M.rank)) := by
  rfl

@[simp, grind =] theorem canRelaxSet_iff :
    M.CanRelaxSet S ↔
      S ⊆ M.E ∧ (∀ B ⊆ S, ¬ M.IsBase B) ∧
        ∃ M' : Matroid α, M'.E = M.E ∧
          ∀ B, M'.IsBase B ↔ M.IsBase B ∨ (B ⊆ S ∧ B.Finite ∧ B.ncard = M.rank) := by
  rfl

/-- Every relaxable subset `S` lies in the ground set `M.E`. -/
lemma CanRelaxSet.subset_ground (hS : M.CanRelaxSet S) : S ⊆ M.E :=
  (canRelaxSet_iff.mp hS).1

/-- A relaxable subset `S` contains no base of `M`. -/
lemma CanRelaxSet.not_isBase_of_subset (hS : M.CanRelaxSet S) (hBS : B ⊆ S) : ¬ M.IsBase B :=
  (canRelaxSet_iff.mp hS).2.1 B hBS

/-- The subset relaxation of `M` along `S : Set α`: when adjoining all finite `M.rank`-element
subsets of `S` to the bases of `M` defines a matroid on `M.E`, returns that matroid; otherwise
returns `M` unchanged. -/
noncomputable def relaxSet (M : Matroid α) (S : Set α) : Matroid α :=
  @dite _ (∃ M' : Matroid α, M'.E = M.E ∧
      ∀ B, M'.IsBase B ↔ M.IsBase B ∨ (B ⊆ S ∧ B.Finite ∧ B.ncard = M.rank))
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ M)

/-- Unfolded definition of `Matroid.relaxSet`. -/
theorem relaxSet_def (M : Matroid α) (S : Set α) :
    M.relaxSet S =
      @dite _ (∃ M' : Matroid α, M'.E = M.E ∧
          ∀ B, M'.IsBase B ↔ M.IsBase B ∨ (B ⊆ S ∧ B.Finite ∧ B.ncard = M.rank))
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ M) := by
  rfl

/-- Subset relaxation preserves the ground set unconditionally. -/
@[simp] theorem relaxSet_ground (M : Matroid α) (S : Set α) : (M.relaxSet S).E = M.E := by
  rw [relaxSet_def]
  split_ifs with h
  · exact h.choose_spec.1
  · rfl

/-- Subset relaxation of a finite matroid is finite. -/
instance instFiniteRelaxSet (M : Matroid α) (S : Set α) [M.Finite] : (M.relaxSet S).Finite :=
  ⟨by rw [relaxSet_ground]; exact M.ground_finite⟩

/-- Basis characterization of `M.relaxSet S` when `M.CanRelaxSet S` holds. -/
theorem CanRelaxSet.relaxSet_isBase_iff (hS : M.CanRelaxSet S) :
    (M.relaxSet S).IsBase B ↔ M.IsBase B ∨ (B ⊆ S ∧ B.Finite ∧ B.ncard = M.rank) := by
  rw [relaxSet_def]
  split_ifs with h
  · exact h.choose_spec.2 B
  · exact absurd (canRelaxSet_iff.mp hS).2.2 h

/-- Every base of `M` remains a base of `M.relaxSet S` when `M.CanRelaxSet S`. -/
lemma CanRelaxSet.isBase_relaxSet_of_isBase (hS : M.CanRelaxSet S) (hB : M.IsBase B) :
    (M.relaxSet S).IsBase B :=
  hS.relaxSet_isBase_iff.mpr (Or.inl hB)

/-- Every finite `M.rank`-element subset of `S` becomes a base of `M.relaxSet S` when
`M.CanRelaxSet S`. -/
lemma CanRelaxSet.isBase_relaxSet_of_subset (hS : M.CanRelaxSet S) (hBS : B ⊆ S)
    (hBfin : B.Finite) (hBcard : B.ncard = M.rank) : (M.relaxSet S).IsBase B :=
  hS.relaxSet_isBase_iff.mpr (Or.inr ⟨hBS, hBfin, hBcard⟩)

/-- Every independent set of `M` remains independent in `M.relaxSet S` when `M.CanRelaxSet S`. -/
lemma CanRelaxSet.indep_relaxSet_of_indep (hS : M.CanRelaxSet S) (hI : M.Indep I) :
    (M.relaxSet S).Indep I := by
  obtain ⟨B, hB, hIB⟩ := hI.exists_isBase_superset
  exact (hS.isBase_relaxSet_of_isBase hB).indep.subset hIB

/-- Subset relaxation preserves finite rank when `M.CanRelaxSet S`. -/
theorem CanRelaxSet.relaxSet_rankFinite [RankFinite M] (hS : M.CanRelaxSet S) :
    RankFinite (M.relaxSet S) := by
  obtain ⟨B, hB⟩ := M.exists_isBase
  exact (hS.isBase_relaxSet_of_isBase hB).rankFinite_of_finite hB.finite

/-- Subset relaxation preserves ambient natural-number rank when `M` has finite rank. -/
theorem CanRelaxSet.relaxSet_rank [RankFinite M] (hS : M.CanRelaxSet S) :
    (M.relaxSet S).rank = M.rank := by
  have _ : RankFinite (M.relaxSet S) := hS.relaxSet_rankFinite
  obtain ⟨B, hB⟩ := M.exists_isBase
  exact (hS.isBase_relaxSet_of_isBase hB).ncard_eq_rank.symm.trans hB.ncard_eq_rank

private lemma ncard_subsets_of_finite {S : Set α} (hSfin : S.Finite) (r : ℕ) :
    {B : Set α | B ⊆ S ∧ B.ncard = r}.ncard = Nat.choose S.ncard r := by
  have heq : {B : Set α | B ⊆ S ∧ B.ncard = r} =
      (fun A : Finset α ↦ (A : Set α)) '' (hSfin.toFinset.powersetCard r : Set (Finset α)) := by
    ext B
    simp only [mem_ofPred_eq, mem_image, Finset.mem_coe, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hBS, hBcard⟩
      have hBfin : B.Finite := hSfin.subset hBS
      refine ⟨hBfin.toFinset, ⟨?_, ?_⟩, hBfin.coe_toFinset⟩
      · intro x hx
        exact hSfin.mem_toFinset.mpr (hBS (hBfin.mem_toFinset.mp hx))
      · rw [← ncard_coe_finset, hBfin.coe_toFinset, hBcard]
    · rintro ⟨A, ⟨hAS, hAcard⟩, rfl⟩
      refine ⟨fun x hx ↦ hSfin.mem_toFinset.mp (hAS hx), ?_⟩
      rw [ncard_coe_finset, hAcard]
  rw [heq, ncard_image_of_injective _ Finset.coe_injective, ncard_coe_finset,
    Finset.card_powersetCard, ← ncard_coe_finset, hSfin.coe_toFinset]

/-- In a finite matroid `M`, relaxing a subset `S` with `M.CanRelaxSet S` increases the number of
bases by `Nat.choose S.ncard M.rank`. -/
theorem CanRelaxSet.ncard_isBase_relaxSet [M.Finite] (hS : M.CanRelaxSet S) :
    {B | (M.relaxSet S).IsBase B}.ncard =
      {B | M.IsBase B}.ncard + Nat.choose S.ncard M.rank := by
  have hSfin : S.Finite := M.set_finite S hS.subset_ground
  have hunion : {B | (M.relaxSet S).IsBase B} =
      {B | M.IsBase B} ∪ {B | B ⊆ S ∧ B.ncard = M.rank} := by
    ext B
    simp only [mem_ofPred_eq, mem_union, hS.relaxSet_isBase_iff]
    exact ⟨fun h ↦ h.imp_right fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩,
      fun h ↦ h.imp_right fun ⟨h1, h3⟩ ↦ ⟨h1, hSfin.subset h1, h3⟩⟩
  have hdj : Disjoint {B | M.IsBase B} {B | B ⊆ S ∧ B.ncard = M.rank} :=
    disjoint_left.mpr fun B hB hBS ↦ hS.not_isBase_of_subset hBS.1 hB
  have hfin1 : {B | M.IsBase B}.Finite :=
    M.ground_finite.powerset.subset fun B hB ↦ hB.subset_ground
  have hfin2 : {B | B ⊆ S ∧ B.ncard = M.rank}.Finite :=
    hSfin.powerset.subset fun B hB ↦ hB.1
  rw [hunion, ncard_union_eq hdj hfin1 hfin2, ncard_subsets_of_finite hSfin M.rank]

/-- Subset relaxation preserves the paving property for finite-rank matroids. -/
theorem CanRelaxSet.relaxSet_isPaving [RankFinite M] (hS : M.CanRelaxSet S) (hP : M.IsPaving) :
    (M.relaxSet S).IsPaving := by
  have _ : RankFinite (M.relaxSet S) := hS.relaxSet_rankFinite
  refine isPaving_iff_forall_indep.mpr fun I hIE hlt ↦ ?_
  rw [relaxSet_ground] at hIE
  rw [← (M.relaxSet S).cast_rank_eq, hS.relaxSet_rank, M.cast_rank_eq] at hlt
  exact hS.indep_relaxSet_of_indep (hP.indep_of_encard_lt_eRank hIE hlt)

end SubsetRelaxation

/-! ### 2. Stressed Hyperplanes and Paving Matroids -/

section StressedHyperplane

variable {α : Type*} {M : Matroid α} {H C : Set α}

/-- A hyperplane `H` of a matroid `M` is a *stressed hyperplane* if every finite subset `C ⊆ H`
of cardinality `M.rank` is a circuit of `M`. -/
def IsStressedHyperplane (M : Matroid α) (H : Set α) : Prop :=
  M.IsHyperplane H ∧ ∀ C ⊆ H, C.Finite → C.ncard = M.rank → M.IsCircuit C

/-- Unfolded definition of `Matroid.IsStressedHyperplane`. -/
theorem isStressedHyperplane_def (M : Matroid α) (H : Set α) :
    M.IsStressedHyperplane H =
      (M.IsHyperplane H ∧ ∀ C ⊆ H, C.Finite → C.ncard = M.rank → M.IsCircuit C) := by
  rfl

@[simp, grind =] theorem isStressedHyperplane_iff :
    M.IsStressedHyperplane H ↔
      M.IsHyperplane H ∧ ∀ C ⊆ H, C.Finite → C.ncard = M.rank → M.IsCircuit C := by
  rfl

/-- Every stressed hyperplane is a hyperplane. -/
lemma IsStressedHyperplane.isHyperplane (hH : M.IsStressedHyperplane H) : M.IsHyperplane H :=
  (isStressedHyperplane_iff.mp hH).1

/-- Every finite `M.rank`-element subset of a stressed hyperplane `H` is a circuit of `M`. -/
lemma IsStressedHyperplane.isCircuit_of_subset (hH : M.IsStressedHyperplane H) (hCH : C ⊆ H)
    (hCfin : C.Finite) (hCcard : C.ncard = M.rank) : M.IsCircuit C :=
  (isStressedHyperplane_iff.mp hH).2 C hCH hCfin hCcard

/-- Every stressed hyperplane is contained in the ground set `M.E`. -/
lemma IsStressedHyperplane.subset_ground (hH : M.IsStressedHyperplane H) : H ⊆ M.E :=
  hH.isHyperplane.subset_ground

/-- Every stressed hyperplane is a strict subset of the ground set `M.E`. -/
lemma IsStressedHyperplane.ssubset_ground (hH : M.IsStressedHyperplane H) : H ⊂ M.E :=
  hH.isHyperplane.ssubset_ground

private lemma indep_isBase_of_ncard_eq_rank [RankFinite M] {B : Set α} (hB : M.Indep B)
    (hcard : B.ncard = M.rank) : M.IsBase B := by
  refine hB.isBase_of_eRk_ge hB.finite ?_
  rw [hB.eRk_eq_encard, ← hB.finite.cast_ncard_eq, hcard, M.cast_rank_eq]

/-- A finite-rank matroid `M` is paving if and only if every hyperplane of `M` is a stressed
hyperplane. -/
theorem isPaving_iff_forall_isStressedHyperplane [RankFinite M] :
    M.IsPaving ↔ ∀ H, M.IsHyperplane H → M.IsStressedHyperplane H := by
  refine ⟨fun hP H hH ↦ isStressedHyperplane_iff.mpr ⟨hH, fun C hCH hCfin hCcard ↦ ?_⟩,
    fun h ↦ isPaving_iff_forall_ncard_ge_rank.mpr fun C hC ↦ ?_⟩
  · have hrkH : M.rk H + 1 = M.rank := (isHyperplane_iff_rk_add_one_eq_rank.mp hH).2
    have hCE : C ⊆ M.E := hCH.trans hH.subset_ground
    have hDep : M.Dep C := by
      refine (not_indep_iff hCE).mp fun hI ↦ ?_
      have hle : C.ncard ≤ M.rk H := by
        rw [← hI.rk_eq_ncard]
        exact M.rk_mono hCH
      omega
    refine isCircuit_iff_dep_forall_sdiff_singleton_indep.mpr ⟨hDep, fun e heC ↦ ?_⟩
    have hsub_card : (C \ {e}).ncard + 1 = C.ncard := ncard_sdiff_singleton_add_one heC hCfin
    exact hP.indep_of_ncard_lt_rank (sdiff_subset.trans hCE) (hCfin.subset sdiff_subset)
      (by omega)
  · by_contra! hlt
    obtain ⟨e, heC⟩ := hC.nonempty
    set I₀ := C \ {e}
    have hI₀ : M.Indep I₀ := hC.sdiff_singleton_indep heC
    have hCfin : C.Finite := (hI₀.finite.insert e).subset fun z hz ↦ by
      by_cases hze : z = e
      · exact hze ▸ mem_insert e I₀
      · exact mem_insert_of_mem e ⟨hz, hze⟩
    have hI₀card : I₀.ncard + 1 = C.ncard := ncard_sdiff_singleton_add_one heC hCfin
    obtain ⟨B, hB, hI₀B⟩ := hI₀.exists_isBase_superset
    have heB : e ∉ B := fun heB' ↦ hC.not_indep (hB.indep.subset fun z hz ↦ by
      by_cases hze : z = e
      · exact hze ▸ heB'
      · exact hI₀B ⟨hz, hze⟩)
    have hBI₀_card : (B \ I₀).ncard + I₀.ncard = M.rank := by
      rw [ncard_sdiff hI₀B hI₀.finite, hB.ncard_eq_rank]
      have hle := ncard_le_ncard hI₀B hB.finite
      rw [hB.ncard_eq_rank] at hle
      omega
    have h2le : 2 ≤ (B \ I₀).ncard := by omega
    obtain ⟨x, y, hx, hy, hxy⟩ :=
      (one_lt_ncard_iff (hB.finite.subset sdiff_subset)).mp (by omega : 1 < (B \ I₀).ncard)
    set B' := B \ {x}
    have hB'ind : M.Indep B' := hB.indep.subset sdiff_subset
    have hB'fin : B'.Finite := hB.finite.subset sdiff_subset
    have hB'card : B'.ncard + 1 = M.rank := by
      rw [← hB.ncard_eq_rank]
      exact ncard_sdiff_singleton_add_one hx.1 hB.finite
    have hH : M.IsHyperplane (M.closure B') := by
      rw [isHyperplane_iff_rk_add_one_eq_rank]
      exact ⟨M.isFlat_closure B', by rw [M.rk_closure_eq B', hB'ind.rk_eq_ncard, hB'card]⟩
    have hI₀B' : I₀ ⊆ B' := fun z hz ↦ ⟨hI₀B hz, fun hzx ↦ hx.2 (hzx ▸ hz)⟩
    have hecl : e ∈ M.closure B' :=
      M.closure_mono hI₀B' (hC.mem_closure_sdiff_singleton_of_mem heC)
    have hDsub : insert e B' ⊆ M.closure B' :=
      insert_subset hecl (M.subset_closure B' hB'ind.subset_ground)
    have heB' : e ∉ B' := fun h' ↦ heB h'.1
    have hDfin : (insert e B').Finite := hB'fin.insert e
    have hDcard : (insert e B').ncard = M.rank := by
      rw [ncard_insert_of_notMem heB' hB'fin, hB'card]
    have hDcirc : M.IsCircuit (insert e B') :=
      (h (M.closure B') hH).isCircuit_of_subset hDsub hDfin hDcard
    have hCD : C ⊂ insert e B' := by
      refine ssubset_iff_subset_not_subset.mpr ⟨fun z hz ↦ ?_, fun hsub ↦ ?_⟩
      · by_cases hze : z = e
        · exact hze ▸ mem_insert e B'
        · exact mem_insert_of_mem e (hI₀B' ⟨hz, hze⟩)
      · have hyB' : y ∈ B' := ⟨hy.1, hxy.symm⟩
        have hyC : y ∈ C := hsub (mem_insert_of_mem e hyB')
        have hye : y ≠ e := fun hEq ↦ heB (hEq ▸ hy.1)
        exact hy.2 ⟨hyC, hye⟩
    exact hC.not_indep (hDcirc.ssubset_indep hCD)

end StressedHyperplane

/-! ### 3. Relaxation of Stressed Hyperplanes, Rank Formula, and Connectedness -/

section RelaxationProperties

variable {α : Type*} {M : Matroid α} {H : Set α}

private lemma stressed_sdiff_singleton_props [RankFinite M] (hH : M.IsStressedHyperplane H)
    {C : Set α} (hCH : C ⊆ H) (hCfin : C.Finite) (hCcard : C.ncard = M.rank)
    {x : α} (hxC : x ∈ C) :
    M.Indep (C \ {x}) ∧ (C \ {x}).Finite ∧ (C \ {x}).ncard + 1 = M.rank ∧
      M.closure (C \ {x}) = H := by
  have hC := hH.isCircuit_of_subset hCH hCfin hCcard
  have hI : M.Indep (C \ {x}) := hC.sdiff_singleton_indep hxC
  have hIfin : (C \ {x}).Finite := hCfin.subset sdiff_subset
  have hIcard : (C \ {x}).ncard + 1 = M.rank := by
    rw [← hCcard]
    exact ncard_sdiff_singleton_add_one hxC hCfin
  have hrkH : M.rk H + 1 = M.rank := (isHyperplane_iff_rk_add_one_eq_rank.mp hH.isHyperplane).2
  have hcl_sub : M.closure (C \ {x}) ⊆ H := by
    simpa [hH.isHyperplane.isFlat.closure] using M.closure_mono (sdiff_subset.trans hCH)
  refine ⟨hI, hIfin, hIcard, Subset.antisymm hcl_sub fun y hyH ↦ ?_⟩
  by_contra hynot
  have hyE : y ∈ M.E := hH.subset_ground hyH
  have hins : M.Indep (insert y (C \ {x})) := hI.insert_indep_iff.mpr (Or.inl ⟨hyE, hynot⟩)
  have hynotC : y ∉ C \ {x} := fun hy' ↦ hynot (M.subset_closure _ hI.subset_ground hy')
  have hins_card : (insert y (C \ {x})).ncard = M.rank := by
    rw [ncard_insert_of_notMem hynotC hIfin, hIcard]
  have hle : M.rank ≤ M.rk H := by
    rw [← hins_card, ← hins.rk_eq_ncard]
    exact M.rk_mono (insert_subset hyH (sdiff_subset.trans hCH))
  omega

/-- Every stressed hyperplane `H` of a finite-rank matroid `M` can be relaxed
(`M.CanRelaxSet H`). -/
theorem IsStressedHyperplane.canRelaxSet [RankFinite M] (hH : M.IsStressedHyperplane H) :
    M.CanRelaxSet H := by
  have hrkH : M.rk H + 1 = M.rank := (isHyperplane_iff_rk_add_one_eq_rank.mp hH.isHyperplane).2
  have hnoBase : ∀ B ⊆ H, ¬ M.IsBase B := fun B hBH hB ↦
    hH.isHyperplane.not_spanning (hB.spanning.superset hBH hH.subset_ground)
  let IsB : Set α → Prop := fun B ↦ M.IsBase B ∨ (B ⊆ H ∧ B.Finite ∧ B.ncard = M.rank)
  have hexists : ∃ B, IsB B ∧ B.Finite := by
    obtain ⟨B, hB⟩ := M.exists_isBase
    exact ⟨B, Or.inl hB, hB.finite⟩
  have hsub : ∀ B, IsB B → B ⊆ M.E := by
    rintro B (hB | ⟨hBH, _, _⟩)
    · exact hB.subset_ground
    · exact hBH.trans hH.subset_ground
  have hexch : ExchangeProperty IsB := by
    rintro B₁ B₂ (hB₁ | ⟨hB₁H, hB₁fin, hB₁card⟩) (hB₂ | ⟨hB₂H, hB₂fin, hB₂card⟩) a ⟨ha₁, ha₂⟩
    · obtain ⟨b, hb, hB'⟩ := hB₁.exchange hB₂ ⟨ha₁, ha₂⟩
      exact ⟨b, hb, Or.inl hB'⟩
    · set I₁ := B₁ \ {a}
      have hI₁ : M.Indep I₁ := hB₁.indep.subset sdiff_subset
      have hI₁fin : I₁.Finite := hB₁.finite.subset sdiff_subset
      have hI₁card : I₁.ncard + 1 = M.rank := by
        rw [← hB₁.ncard_eq_rank]
        exact ncard_sdiff_singleton_add_one ha₁ hB₁.finite
      set K := M.closure I₁
      have hK : M.IsHyperplane K := by
        rw [isHyperplane_iff_rk_add_one_eq_rank]
        exact ⟨M.isFlat_closure I₁, by rw [M.rk_closure_eq I₁, hI₁.rk_eq_ncard, hI₁card]⟩
      by_cases hB₂K : B₂ ⊆ K
      · obtain ⟨y, hy₂⟩ : B₂.Nonempty := nonempty_of_ncard_ne_zero (by omega)
        obtain ⟨_, _, _, hclJ⟩ :=
          stressed_sdiff_singleton_props hH hB₂H hB₂fin hB₂card hy₂
        have hHK : H ⊆ K := by
          rw [← hclJ, ← hK.isFlat.closure]
          exact M.closure_mono (sdiff_subset.trans hB₂K)
        have hKeq : K = H :=
          Subset.antisymm (hH.isHyperplane.2 ⟨hK.isFlat, hK.ssubset_ground⟩ hHK) hHK
        have hI₁H : I₁ ⊆ H := hKeq ▸ M.subset_closure I₁ hI₁.subset_ground
        obtain ⟨b, hb₂, hbI₁⟩ : ∃ b ∈ B₂, b ∉ I₁ := not_subset.mp fun hsub' ↦ by
          have := ncard_le_ncard hsub' hI₁fin
          omega
        have hba : b ≠ a := fun hEq ↦ ha₂ (hEq ▸ hb₂)
        have hb₁ : b ∉ B₁ := fun hb₁' ↦ hbI₁ ⟨hb₁', hba⟩
        refine ⟨b, ⟨hb₂, hb₁⟩, Or.inr ⟨insert_subset (hB₂H hb₂) hI₁H, hI₁fin.insert b, ?_⟩⟩
        rw [ncard_insert_of_notMem hbI₁ hI₁fin, hI₁card]
      · obtain ⟨b, hb₂, hbK⟩ := not_subset.mp hB₂K
        have hbE : b ∈ M.E := hH.subset_ground (hB₂H hb₂)
        have hbI₁ : b ∉ I₁ := fun hbI₁' ↦ hbK (M.subset_closure I₁ hI₁.subset_ground hbI₁')
        have hba : b ≠ a := fun hEq ↦ ha₂ (hEq ▸ hb₂)
        have hb₁ : b ∉ B₁ := fun hb₁' ↦ hbI₁ ⟨hb₁', hba⟩
        have hins : M.Indep (insert b I₁) := hI₁.insert_indep_iff.mpr (Or.inl ⟨hbE, hbK⟩)
        have hins_card : (insert b I₁).ncard = M.rank := by
          rw [ncard_insert_of_notMem hbI₁ hI₁fin, hI₁card]
        exact ⟨b, ⟨hb₂, hb₁⟩, Or.inl (indep_isBase_of_ncard_eq_rank hins hins_card)⟩
    · obtain ⟨hI, hIfin, hIcard, hclI⟩ :=
        stressed_sdiff_singleton_props hH hB₁H hB₁fin hB₁card ha₁
      obtain ⟨b, hb₂, hbH⟩ : ∃ b ∈ B₂, b ∉ H := not_subset.mp fun hsub' ↦ hnoBase B₂ hsub' hB₂
      have hb₁ : b ∉ B₁ := fun hb₁' ↦ hbH (hB₁H hb₁')
      have hbI : b ∉ B₁ \ {a} := fun hbI' ↦ hb₁ hbI'.1
      have hins : M.Indep (insert b (B₁ \ {a})) :=
        hI.insert_indep_iff.mpr (Or.inl ⟨hB₂.subset_ground hb₂, hclI ▸ hbH⟩)
      have hins_card : (insert b (B₁ \ {a})).ncard = M.rank := by
        rw [ncard_insert_of_notMem hbI hIfin, hIcard]
      exact ⟨b, ⟨hb₂, hb₁⟩, Or.inl (indep_isBase_of_ncard_eq_rank hins hins_card)⟩
    · have hI₁fin : (B₁ \ {a}).Finite := hB₁fin.subset sdiff_subset
      have hI₁card : (B₁ \ {a}).ncard + 1 = M.rank := by
        rw [← hB₁card]
        exact ncard_sdiff_singleton_add_one ha₁ hB₁fin
      obtain ⟨b, hb₂, hb₁⟩ : ∃ b ∈ B₂, b ∉ B₁ := not_subset.mp fun hsub' ↦
        ha₂ (eq_of_subset_of_ncard_le hsub' (by omega) hB₁fin ▸ ha₁)
      have hbI : b ∉ B₁ \ {a} := fun hbI' ↦ hb₁ hbI'.1
      refine ⟨b, ⟨hb₂, hb₁⟩,
        Or.inr ⟨insert_subset (hB₂H hb₂) (sdiff_subset.trans hB₁H), hI₁fin.insert b, ?_⟩⟩
      rw [ncard_insert_of_notMem hbI hI₁fin, hI₁card]
  exact canRelaxSet_iff.mpr ⟨hH.subset_ground, hnoBase,
    ⟨Matroid.ofExistsFiniteIsBase M.E IsB hexists hexch hsub,
      Matroid.ofExistsFiniteIsBase_E _ _ _ _ _,
      fun B ↦ by simp [Matroid.ofExistsFiniteIsBase_isBase, IsB]⟩⟩

/-- Basis characterization of `M.relaxSet H` for a stressed hyperplane `H`. -/
theorem IsStressedHyperplane.relaxSet_isBase_iff [RankFinite M] (hH : M.IsStressedHyperplane H)
    {B : Set α} :
    (M.relaxSet H).IsBase B ↔ M.IsBase B ∨ (B ⊆ H ∧ B.Finite ∧ B.ncard = M.rank) :=
  hH.canRelaxSet.relaxSet_isBase_iff

/-- Relaxing a stressed hyperplane preserves finite rank. -/
theorem IsStressedHyperplane.relaxSet_rankFinite [RankFinite M] (hH : M.IsStressedHyperplane H) :
    RankFinite (M.relaxSet H) :=
  hH.canRelaxSet.relaxSet_rankFinite

/-- Relaxing a stressed hyperplane preserves ambient rank. -/
theorem IsStressedHyperplane.relaxSet_rank [RankFinite M] (hH : M.IsStressedHyperplane H) :
    (M.relaxSet H).rank = M.rank :=
  hH.canRelaxSet.relaxSet_rank

/-- Independence characterization of `M.relaxSet H` for any stressed hyperplane `H` of a
finite-rank matroid `M`: a set `I` is independent in `M.relaxSet H` if and only if `I` is
independent in `M` or `I` is a finite `M.rank`-element subset of `H`. -/
theorem IsStressedHyperplane.relaxSet_indep_iff [RankFinite M] (hH : M.IsStressedHyperplane H)
    {I : Set α} :
    (M.relaxSet H).Indep I ↔ M.Indep I ∨ (I ⊆ H ∧ I.Finite ∧ I.ncard = M.rank) := by
  refine ⟨fun hI ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨B, hB, hIB⟩ := hI.exists_isBase_superset
    rcases hH.relaxSet_isBase_iff.mp hB with hBM | ⟨hBH, hBfin, hBcard⟩
    · exact Or.inl (hBM.indep.subset hIB)
    · by_cases hEq : I = B
      · exact Or.inr (hEq ▸ ⟨hBH, hBfin, hBcard⟩)
      · have hC : M.IsCircuit B := hH.isCircuit_of_subset hBH hBfin hBcard
        exact Or.inl (hC.ssubset_indep (ssubset_of_subset_of_ne hIB hEq))
  · rcases h with hIM | ⟨hIH, hIfin, hIcard⟩
    · exact hH.canRelaxSet.indep_relaxSet_of_indep hIM
    · exact (hH.canRelaxSet.isBase_relaxSet_of_subset hIH hIfin hIcard).indep

/-- In a finite matroid `M` with a stressed hyperplane `H` satisfying `M.rank ≤ H.ncard`, a set
`I` is independent in `M.relaxSet H` if and only if `M.Indep I` or `I ⊆ H ∧ I.ncard ≤ M.rank`. -/
theorem IsStressedHyperplane.relaxSet_indep_iff_of_le_ncard [M.Finite]
    (hH : M.IsStressedHyperplane H) (hcard : M.rank ≤ H.ncard) {I : Set α} :
    (M.relaxSet H).Indep I ↔ M.Indep I ∨ (I ⊆ H ∧ I.ncard ≤ M.rank) := by
  rw [hH.relaxSet_indep_iff]
  refine ⟨fun h ↦ h.imp_right fun ⟨hIH, _, hIcard⟩ ↦ ⟨hIH, hIcard.le⟩, fun h ↦ ?_⟩
  rcases h with hIM | ⟨hIH, hIle⟩
  · exact Or.inl hIM
  · have hHfin : H.Finite := M.set_finite H hH.subset_ground
    have hIfin : I.Finite := hHfin.subset hIH
    rcases hIle.eq_or_lt with hEq | hlt
    · exact Or.inr ⟨hIH, hIfin, hEq⟩
    · have hHI_card : M.rank - I.ncard ≤ (H \ I).ncard := by
        have h := ncard_sdiff hIH hIfin
        omega
      have hHI_enc : ((M.rank - I.ncard : ℕ) : ℕ∞) ≤ (H \ I).encard := by
        rw [← (hHfin.subset sdiff_subset).cast_ncard_eq]
        exact Nat.cast_le.mpr hHI_card
      obtain ⟨J, hJsub, hJenc⟩ := exists_subset_encard_eq hHI_enc
      have hJfin : J.Finite := (hHfin.subset sdiff_subset).subset hJsub
      have hJcard : J.ncard = M.rank - I.ncard := by
        rw [← hJfin.cast_ncard_eq, Nat.cast_inj] at hJenc
        exact hJenc
      have hdj : Disjoint I J := disjoint_sdiff_right.mono_right hJsub
      have hCsub : I ∪ J ⊆ H := union_subset hIH (hJsub.trans sdiff_subset)
      have hCfin : (I ∪ J).Finite := hIfin.union hJfin
      have hCcard : (I ∪ J).ncard = M.rank := by
        rw [ncard_union_eq hdj hIfin hJfin, hJcard]
        omega
      have hC : M.IsCircuit (I ∪ J) := hH.isCircuit_of_subset hCsub hCfin hCcard
      have hss : I ⊂ I ∪ J := by
        refine ssubset_of_subset_of_ne subset_union_left fun hEq ↦ ?_
        have hJne : J.Nonempty := nonempty_of_ncard_ne_zero (by omega)
        obtain ⟨z, hzJ⟩ := hJne
        exact (hJsub hzJ).2 (hEq ▸ Or.inr hzJ)
      exact Or.inl (hC.ssubset_indep hss)

/-- Exact subset-rank formula for `M.relaxSet H` when `H` is a stressed hyperplane of a finite
matroid `M` with `M.rank ≤ H.ncard` and `S ⊆ M.E`: `(M.relaxSet H).rk S` equals
`min S.ncard M.rank` if `S ⊆ H`, and `M.rk S` otherwise. -/
theorem IsStressedHyperplane.relaxSet_rk_eq [M.Finite] (hH : M.IsStressedHyperplane H)
    (hcard : M.rank ≤ H.ncard) {S : Set α} (hSE : S ⊆ M.E) :
    (M.relaxSet H).rk S =
      @ite ℕ (S ⊆ H) (Classical.propDecidable _) (min S.ncard M.rank) (M.rk S) := by
  have hSfin : S.Finite := M.set_finite S hSE
  split_ifs with hSH
  · rcases le_or_gt S.ncard M.rank with hle | hgt
    · have hSind : (M.relaxSet H).Indep S :=
        (hH.relaxSet_indep_iff_of_le_ncard hcard).mpr (Or.inr ⟨hSH, hle⟩)
      rw [hSind.rk_eq_ncard, min_eq_left hle]
    · rw [min_eq_right hgt.le]
      have hle_enc : (M.rank : ℕ∞) ≤ S.encard := by
        rw [← hSfin.cast_ncard_eq]
        exact Nat.cast_le.mpr hgt.le
      obtain ⟨B, hBS, hBenc⟩ := exists_subset_encard_eq hle_enc
      have hBfin : B.Finite := hSfin.subset hBS
      have hBcard : B.ncard = M.rank := by
        rw [← hBfin.cast_ncard_eq, Nat.cast_inj] at hBenc
        exact hBenc
      have hB : (M.relaxSet H).IsBase B :=
        hH.canRelaxSet.isBase_relaxSet_of_subset (hBS.trans hSH) hBfin hBcard
      refine le_antisymm ?_ ?_
      · rw [← hH.relaxSet_rank]
        exact (M.relaxSet H).rk_le_rank S
      · rw [← hBcard, ← hB.indep.rk_eq_ncard]
        exact (M.relaxSet H).rk_mono hBS
  · refine le_antisymm ?_ ?_
    · obtain ⟨I, hIS⟩ := (M.relaxSet H).exists_isBasis S (by rwa [relaxSet_ground])
      rw [hIS.rk_eq_ncard]
      rcases hH.relaxSet_indep_iff.mp hIS.indep with hIM | ⟨hIH, hIfin, hIcard⟩
      · rw [← hIM.rk_eq_ncard]
        exact M.rk_mono hIS.subset
      · have hrkH : M.rk H + 1 = M.rank :=
          (isHyperplane_iff_rk_add_one_eq_rank.mp hH.isHyperplane).2
        obtain ⟨y, hyI⟩ : I.Nonempty := nonempty_of_ncard_ne_zero (by omega)
        obtain ⟨hIy, hIy_fin, hIy_card, hclIy⟩ :=
          stressed_sdiff_singleton_props hH hIH hIfin hIcard hyI
        obtain ⟨x, hxS, hxH⟩ := not_subset.mp hSH
        have hxI : x ∉ I \ {y} := fun hx' ↦ hxH (hIH hx'.1)
        have hins : M.Indep (insert x (I \ {y})) :=
          hIy.insert_indep_iff.mpr (Or.inl ⟨hSE hxS, hclIy ▸ hxH⟩)
        have hins_sub : insert x (I \ {y}) ⊆ S :=
          insert_subset hxS (sdiff_subset.trans hIS.subset)
        have hins_card : (insert x (I \ {y})).ncard = I.ncard := by
          rw [ncard_insert_of_notMem hxI hIy_fin, hIy_card, hIcard]
        rw [← hins_card, ← hins.rk_eq_ncard]
        exact M.rk_mono hins_sub
    · obtain ⟨I, hIS⟩ := M.exists_isBasis S hSE
      rw [hIS.rk_eq_ncard,
        ← (hH.canRelaxSet.indep_relaxSet_of_indep hIS.indep).rk_eq_ncard]
      exact (M.relaxSet H).rk_mono hIS.subset

/-- Relaxing any stressed hyperplane `H` with `M.rank ≤ H.ncard` in a finite matroid `M` produces
a connected matroid `(M.relaxSet H).Connected`, even when `M` is disconnected. -/
theorem IsStressedHyperplane.relaxSet_connected [M.Finite] (hH : M.IsStressedHyperplane H)
    (hcard : M.rank ≤ H.ncard) : (M.relaxSet H).Connected := by
  set M' := M.relaxSet H
  obtain ⟨y₀, hy₀E, hy₀H⟩ := exists_of_ssubset hH.ssubset_ground
  have hM'ne : M'.Nonempty := ⟨⟨y₀, by rwa [relaxSet_ground]⟩⟩
  have hHfin : H.Finite := M.set_finite H hH.subset_ground
  have hle_enc : (M.rank : ℕ∞) ≤ H.encard := by
    rw [← hHfin.cast_ncard_eq]
    exact Nat.cast_le.mpr hcard
  obtain ⟨B₀, hB₀H, hB₀enc⟩ := exists_subset_encard_eq hle_enc
  have hB₀fin : B₀.Finite := hHfin.subset hB₀H
  have hB₀card : B₀.ncard = M.rank := by
    rw [← hB₀fin.cast_ncard_eq, Nat.cast_inj] at hB₀enc
    exact hB₀enc
  have hB₀ : M'.IsBase B₀ := hH.canRelaxSet.isBase_relaxSet_of_subset hB₀H hB₀fin hB₀card
  have hrkH : M.rk H + 1 = M.rank := (isHyperplane_iff_rk_add_one_eq_rank.mp hH.isHyperplane).2
  obtain ⟨x₀, hx₀B⟩ : B₀.Nonempty := nonempty_of_ncard_ne_zero (by omega)
  have hadj_all : ∀ x (hx : x ∈ B₀) y (hy : y ∈ M'.E \ B₀),
      ((M'.fundamentalGraph B₀).induce M'.E).Adj ⟨x, hB₀.subset_ground hx⟩ ⟨y, hy.1⟩ := by
    intro x hxB y ⟨hyE, hyB⟩
    have hyME : y ∈ M.E := by rwa [relaxSet_ground] at hyE
    simp only [SimpleGraph.induce_adj, fundamentalGraph_adj_iff]
    refine Or.inl ⟨hxB, ⟨hyE, hyB⟩, ?_⟩
    rw [hB₀.indep.mem_fundCircuit_iff (hB₀.closure_eq ▸ hyE) hyB]
    have hset : insert y B₀ \ {x} = insert y (B₀ \ {x}) := by
      ext z
      simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun hzy ↦ Or.inl hzy) (fun hzB ↦ Or.inr ⟨hzB, h2⟩),
        fun h ↦ h.elim (fun hzy ↦ ⟨Or.inl hzy, fun hzx ↦ hyB (hzy ▸ hzx ▸ hxB)⟩)
          (fun ⟨hzB, hzx⟩ ↦ ⟨Or.inr hzB, hzx⟩)⟩
    rw [hset]
    obtain ⟨hIx, hIx_fin, hIx_card, hclIx⟩ :=
      stressed_sdiff_singleton_props hH hB₀H hB₀fin hB₀card hxB
    have hyIx : y ∉ B₀ \ {x} := fun hy' ↦ hyB hy'.1
    by_cases hyH : y ∈ H
    · refine (hH.canRelaxSet.isBase_relaxSet_of_subset
        (insert_subset hyH (sdiff_subset.trans hB₀H)) (hIx_fin.insert y) ?_).indep
      rw [ncard_insert_of_notMem hyIx hIx_fin, hIx_card]
    · have hins : M.Indep (insert y (B₀ \ {x})) :=
        hIx.insert_indep_iff.mpr (Or.inl ⟨hyME, hclIx ▸ hyH⟩)
      have hins_card : (insert y (B₀ \ {x})).ncard = M.rank := by
        rw [ncard_insert_of_notMem hyIx hIx_fin, hIx_card]
      exact (hH.canRelaxSet.isBase_relaxSet_of_isBase
        (indep_isBase_of_ncard_eq_rank hins hins_card)).indep
  rw [connected_iff_fundamentalGraph_connected hB₀,
    SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨x₀, hB₀.subset_ground hx₀B⟩, fun ⟨v, hvE⟩ ↦ ?_⟩
  by_cases hvB : v ∈ B₀
  · have hy₀M' : y₀ ∈ M'.E := by rwa [relaxSet_ground]
    have hy₀B : y₀ ∉ B₀ := fun hy₀B' ↦ hy₀H (hB₀H hy₀B')
    have h1 := (hadj_all x₀ hx₀B y₀ ⟨hy₀M', hy₀B⟩).reachable
    have h2 := (hadj_all v hvB y₀ ⟨hy₀M', hy₀B⟩).symm.reachable
    exact h1.trans h2
  · exact (hadj_all x₀ hx₀B v ⟨hvE, hvB⟩).reachable

/-- Relaxing a stressed hyperplane of a finite-rank paving matroid preserves the paving property. -/
theorem IsStressedHyperplane.relaxSet_isPaving [RankFinite M] (hH : M.IsStressedHyperplane H)
    (hP : M.IsPaving) : (M.relaxSet H).IsPaving :=
  hH.canRelaxSet.relaxSet_isPaving hP

end RelaxationProperties

/-! ### 4. Paving Relaxation Chains to Uniform Matroids and Concrete Witnesses -/

section PavingRelaxationChain

variable {α : Type*} {M : Matroid α}

/-- Every finite non-uniform paving matroid `M ≠ unifOn M.E M.rank` possesses a stressed hyperplane
`H` with `M.rank ≤ H.ncard`. -/
theorem IsPaving.exists_isStressedHyperplane_of_ne_unifOn [M.Finite] (hP : M.IsPaving)
    (hne : M ≠ unifOn M.E M.rank) :
    ∃ H, M.IsStressedHyperplane H ∧ M.rank ≤ H.ncard := by
  have hrk_enc : (M.rank : ℕ∞) ≤ M.E.encard := by
    rw [M.cast_rank_eq, eRank_def]
    exact M.eRk_le_encard M.E
  have hexD : ∃ D ⊆ M.E, ¬ M.IsBase D ∧ D.ncard = M.rank := by
    by_contra! hall
    refine hne (ext_isBase (by simp) fun D hDE ↦ ?_)
    rw [unifOn_isBase_iff_of_le hrk_enc, and_iff_right hDE]
    have hDfin : D.Finite := M.set_finite D hDE
    rw [← hDfin.cast_ncard_eq, Nat.cast_inj]
    refine ⟨fun hB ↦ hB.ncard_eq_rank, fun hcard ↦ ?_⟩
    by_contra hnotB
    exact hall D hDE hnotB hcard
  obtain ⟨D, hDE, hnotB, hDcard⟩ := hexD
  have hDep : M.Dep D := by
    refine (not_indep_iff hDE).mp fun hI ↦ hnotB ?_
    exact indep_isBase_of_ncard_eq_rank hI hDcard
  obtain ⟨hHyp, _, hHcard⟩ := hP.isHyperplane_closure_of_dep_finite hDep hDcard
  exact ⟨M.closure D, (isPaving_iff_forall_isStressedHyperplane.mp hP) _ hHyp, hHcard⟩

/-- Every finite paving matroid `M` reaches the uniform matroid `unifOn M.E M.rank` via a finite
sequence of stressed-hyperplane relaxations along stressed hyperplanes of cardinality at least
the rank. -/
theorem IsPaving.exists_relaxSet_chain_eq_unifOn [M.Finite] (hP : M.IsPaving) :
    Relation.ReflTransGen
      (fun N₁ N₂ : Matroid α ↦
        ∃ H, N₁.IsStressedHyperplane H ∧ N₁.rank ≤ H.ncard ∧ N₂ = N₁.relaxSet H)
      M (unifOn M.E M.rank) := by
  suffices hgo : ∀ k (N : Matroid α) [N.Finite], N.IsPaving →
      N.E.powerset.ncard - {B | N.IsBase B}.ncard = k →
      Relation.ReflTransGen
        (fun N₁ N₂ : Matroid α ↦
          ∃ H, N₁.IsStressedHyperplane H ∧ N₁.rank ≤ H.ncard ∧ N₂ = N₁.relaxSet H)
        N (unifOn N.E N.rank) from
    hgo _ M hP rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro N hNfin hNP hk
    by_cases hEq : N = unifOn N.E N.rank
    · rw [← hEq]
    · obtain ⟨H, hH, hHcard⟩ := hNP.exists_isStressedHyperplane_of_ne_unifOn hEq
      set N' := N.relaxSet H
      have hN'P : N'.IsPaving := hH.relaxSet_isPaving hNP
      have hN'E : N'.E = N.E := relaxSet_ground N H
      have hN'rk : N'.rank = N.rank := hH.relaxSet_rank
      have hpow_fin : N.E.powerset.Finite := N.ground_finite.powerset
      have hsub_pow : {B | N'.IsBase B} ⊆ N.E.powerset := fun B hB ↦ by
        rw [mem_powerset_iff, ← hN'E]
        exact hB.subset_ground
      have hle_pow : {B | N'.IsBase B}.ncard ≤ N.E.powerset.ncard :=
        ncard_le_ncard hsub_pow hpow_fin
      have hchoose_pos : 0 < Nat.choose H.ncard N.rank := Nat.choose_pos hHcard
      have hN'_bases :
          {B | N'.IsBase B}.ncard = {B | N.IsBase B}.ncard + Nat.choose H.ncard N.rank :=
        hH.canRelaxSet.ncard_isBase_relaxSet
      have hlt : N'.E.powerset.ncard - {B | N'.IsBase B}.ncard < k := by
        rw [hN'E, ← hk]
        omega
      have htail := ih _ hlt N' hN'P rfl
      rw [hN'E, hN'rk] at htail
      exact Relation.ReflTransGen.head ⟨H, hH, hHcard, rfl⟩ htail

private lemma disjoint_unifOn_compl {α : Type*} (H : Set α) (a b : ℕ) :
    Disjoint (unifOn H a).E (unifOn Hᶜ b).E := by
  rw [unifOn_ground, unifOn_ground]
  exact disjoint_compl_right

private lemma disjointSum_unifOn_one_one_props {s : ℕ} (hs1 : 1 ≤ s) (hs4 : s < 4) :
    let H : Set (Fin 4) := {i : Fin 4 | i.val < s}
    let M₀ : Matroid (Fin 4) :=
      (unifOn H 1).disjointSum (unifOn Hᶜ 1) (disjoint_unifOn_compl H 1 1)
    M₀.E = univ ∧ M₀.rank = 2 ∧ H.ncard = s ∧ M₀.IsStressedHyperplane H := by
  intro H M₀
  have hE : M₀.E = univ := by
    rw [disjointSum_ground_eq, unifOn_ground, unifOn_ground, union_compl_self]
  have hHcard : H.ncard = s := by
    have heq : H = Set.range (Fin.castLE hs4.le) := by
      ext i
      simp only [H, mem_ofPred_eq, mem_range]
      exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [heq, ncard_range_of_injective (Fin.castLE_injective hs4.le), Nat.card_fin]
  have hHccard : Hᶜ.ncard = 4 - s := by
    have hsum : H.ncard + Hᶜ.ncard = (univ : Set (Fin 4)).ncard := by
      rw [← ncard_union_eq disjoint_compl_right (toFinite H) (toFinite Hᶜ), union_compl_self]
    rw [ncard_univ, Nat.card_fin, hHcard] at hsum
    omega
  have hH_enc : (1 : ℕ∞) ≤ H.encard := by
    rw [← (toFinite H).cast_ncard_eq, hHcard]
    exact_mod_cast hs1
  have hHc_enc : (1 : ℕ∞) ≤ Hᶜ.encard := by
    rw [← (toFinite Hᶜ).cast_ncard_eq, hHccard]
    exact_mod_cast (by omega : 1 ≤ 4 - s)
  have hbase_iff : ∀ B : Set (Fin 4), M₀.IsBase B ↔ (B ∩ H).ncard = 1 ∧ (B ∩ Hᶜ).ncard = 1 := by
    intro B
    rw [disjointSum_isBase_iff, unifOn_isBase_iff_of_le hH_enc, unifOn_isBase_iff_of_le hHc_enc,
      unifOn_ground, unifOn_ground]
    simp only [inter_subset_right, true_and, union_compl_self, subset_univ, and_true]
    rw [← (toFinite (B ∩ H)).cast_ncard_eq, ← (toFinite (B ∩ Hᶜ)).cast_ncard_eq]
    norm_cast
  have hrk : M₀.rank = 2 := by
    let x₀ : Fin 4 := ⟨0, by omega⟩
    let xs : Fin 4 := ⟨s, hs4⟩
    let B₀ : Set (Fin 4) := {x₀, xs}
    have hx₀_val : x₀.val = 0 := rfl
    have hxs_val : xs.val = s := rfl
    have hB₀H : B₀ ∩ H = {x₀} := by
      ext i; simp only [B₀, H, mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq]
      refine ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_right (fun hEq ↦ ?_),
        fun hEq ↦ ⟨Or.inl hEq, by rw [hEq, hx₀_val]; exact hs1⟩⟩
      rw [hEq, hxs_val] at h2; omega
    have hB₀Hc : B₀ ∩ Hᶜ = {xs} := by
      ext i; simp only [B₀, H, mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_compl_iff,
        mem_ofPred_eq, not_lt]
      refine ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left (fun hEq ↦ ?_),
        fun hEq ↦ ⟨Or.inr hEq, by rw [hEq, hxs_val]⟩⟩
      rw [hEq, hx₀_val] at h2; omega
    have hB₀ : M₀.IsBase B₀ := (hbase_iff B₀).mpr (by simp [hB₀H, hB₀Hc])
    rw [← hB₀.ncard_eq_rank, ncard_pair (Fin.ne_of_val_ne (by rw [hx₀_val, hxs_val]; omega))]
  have hind_H : ∀ I ⊆ H, M₀.Indep I ↔ I.ncard ≤ 1 := by
    intro I hIH
    rw [disjointSum_indep_iff, unifOn_indep_iff, unifOn_indep_iff, unifOn_ground, unifOn_ground,
      inter_eq_self_of_subset_left hIH,
      disjoint_iff_inter_eq_empty.mp (disjoint_compl_right.mono_left hIH),
      and_iff_right hIH, ← (toFinite I).cast_ncard_eq]
    simp only [empty_subset, encard_empty, zero_le, and_self, union_compl_self, subset_univ,
      and_true]
    norm_cast
  have hrkH : M₀.rk H = 1 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨I, hI⟩ := M₀.exists_isBasis H (hE ▸ subset_univ H)
      rw [hI.rk_eq_ncard]
      exact (hind_H I hI.subset).mp hI.indep
    · have h0H : (⟨0, by omega⟩ : Fin 4) ∈ H := hs1
      have h0ind : M₀.Indep ({⟨0, by omega⟩} : Set (Fin 4)) :=
        (hind_H _ (singleton_subset_iff.mpr h0H)).mpr (by simp)
      rw [← ncard_singleton (⟨0, by omega⟩ : Fin 4), ← h0ind.rk_eq_ncard]
      exact M₀.rk_mono (singleton_subset_iff.mpr h0H)
  have hFlat : M₀.IsFlat H := by
    let z₀ : Fin 4 := ⟨0, by omega⟩
    have h0H : z₀ ∈ H := hs1
    have h0basis : M₀.IsBasis ({z₀} : Set (Fin 4)) H := by
      have h0ind : M₀.Indep ({z₀} : Set (Fin 4)) :=
        (hind_H _ (singleton_subset_iff.mpr h0H)).mpr (by simp)
      refine h0ind.isBasis_of_forall_insert (singleton_subset_iff.mpr h0H) fun e ⟨heH, he0⟩ ↦ ?_
      rw [mem_singleton_iff] at he0
      refine (not_indep_iff (insert_subset (hE ▸ mem_univ e)
        (singleton_subset_iff.mpr (hE ▸ mem_univ _)))).mp fun hins ↦ ?_
      have hle := (hind_H _ (insert_subset heH (singleton_subset_iff.mpr h0H))).mp hins
      rw [ncard_pair he0] at hle
      omega
    rw [isFlat_iff_closure_eq]
    refine Subset.antisymm (fun e hecl ↦ ?_) (M₀.subset_closure H (hE ▸ subset_univ H))
    by_contra heHc
    rw [← h0basis.closure_eq_closure] at hecl
    have hins : M₀.Indep (insert e ({z₀} : Set (Fin 4))) := by
      rw [disjointSum_indep_iff, unifOn_indep_iff, unifOn_indep_iff, unifOn_ground, unifOn_ground]
      have h1 : insert e ({z₀} : Set (Fin 4)) ∩ H = {z₀} := by
        ext z; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
        exact ⟨fun ⟨h, hzH⟩ ↦ h.resolve_left (fun hEq ↦ heHc (hEq ▸ hzH)),
          fun hEq ↦ ⟨Or.inr hEq, hEq ▸ h0H⟩⟩
      have h2 : insert e ({z₀} : Set (Fin 4)) ∩ Hᶜ = {e} := by
        ext z; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_compl_iff]
        exact ⟨fun ⟨h, hzHc⟩ ↦ h.resolve_right (fun hEq ↦ hzHc (hEq ▸ h0H)),
          fun hEq ↦ ⟨Or.inl hEq, hEq ▸ heHc⟩⟩
      refine ⟨⟨inter_subset_right, by rw [h1]; simp⟩, ⟨inter_subset_right, by rw [h2]; simp⟩,
        union_compl_self H ▸ subset_univ _⟩
    have hnot : e ∉ M₀.closure ({z₀} : Set (Fin 4)) := by
      have h := (h0basis.indep.insert_indep_iff.mp hins).resolve_right fun he0 ↦
        heHc (mem_singleton_iff.mp he0 ▸ h0H)
      exact h.2
    exact hnot hecl
  have hHyp : M₀.IsHyperplane H :=
    isHyperplane_iff_rk_add_one_eq_rank.mpr ⟨hFlat, by omega⟩
  have hStressed : M₀.IsStressedHyperplane H := by
    refine isStressedHyperplane_iff.mpr ⟨hHyp, fun C hCH hCfin hCcard ↦ ?_⟩
    rw [hrk] at hCcard
    have hCE : C ⊆ M₀.E := hE ▸ subset_univ C
    have hDep : M₀.Dep C := (not_indep_iff hCE).mp (by rw [hind_H C hCH]; omega)
    refine isCircuit_iff_dep_forall_sdiff_singleton_indep.mpr ⟨hDep, fun x hxC ↦ ?_⟩
    rw [hind_H (C \ {x}) (sdiff_subset.trans hCH)]
    have h := ncard_sdiff_singleton_add_one hxC hCfin
    omega
  exact ⟨hE, hrk, hHcard, hStressed⟩

/-- Concrete witness on `Fin 4`: in `M₀ = U_{1,2} ⊕ U_{1,2}`, `H = {0, 1}` is a stressed hyperplane
of size `2 = M₀.rank`; `M₀` itself is disconnected, whereas `M₀.relaxSet H` is connected and
paving. -/
theorem stressedHyperplane_disconnected_relaxSet_connected_witness :
    let H : Set (Fin 4) := {i : Fin 4 | i.val < 2}
    let M₀ : Matroid (Fin 4) :=
      (unifOn H 1).disjointSum (unifOn Hᶜ 1)
        (by rw [unifOn_ground, unifOn_ground]; exact disjoint_compl_right)
    ¬ M₀.Connected ∧ M₀.IsStressedHyperplane H ∧
      (M₀.relaxSet H).Connected ∧ (M₀.relaxSet H).IsPaving := by
  intro H M₀
  obtain ⟨hE, hrk, hHcard, hStressed⟩ :=
    disjointSum_unifOn_one_one_props (s := 2) (by omega) (by omega)
  have hnotconn : ¬ M₀.Connected := by
    intro hconn
    have hsep : M₀.IsSeparator H := by
      simpa [unifOn_ground] using disjointSum_isSeparator_left (unifOn H 1) (unifOn Hᶜ 1)
        (disjoint_unifOn_compl H 1 1)
    rcases hsep.eq_empty_or_eq_ground with hemp | hgr
    · have : (0 : Fin 4) ∈ H := by decide
      rw [hemp] at this
      exact this
    · have : (2 : Fin 4) ∈ M₀.E := hE.symm ▸ mem_univ _
      rw [← hgr] at this
      exact absurd (show (2 : ℕ) < 2 from this) (by omega)
  have hM₀_paving : M₀.IsPaving := by
    refine isPaving_iff_forall_indep.mpr fun I _ hlt ↦ ?_
    rw [← M₀.cast_rank_eq, hrk] at hlt
    have hIfin : I.Finite := toFinite I
    rw [← hIfin.cast_ncard_eq] at hlt
    have hIcard : I.ncard ≤ 1 := by have : I.ncard < 2 := Nat.cast_lt.mp hlt; omega
    rw [disjointSum_indep_iff, unifOn_indep_iff, unifOn_indep_iff, unifOn_ground, unifOn_ground]
    refine ⟨⟨inter_subset_right, ?_⟩, ⟨inter_subset_right, ?_⟩,
      union_compl_self H ▸ subset_univ _⟩
    · rw [← (toFinite (I ∩ H)).cast_ncard_eq]
      exact Nat.cast_le.mpr ((ncard_le_ncard inter_subset_left hIfin).trans hIcard)
    · rw [← (toFinite (I ∩ Hᶜ)).cast_ncard_eq]
      exact Nat.cast_le.mpr ((ncard_le_ncard inter_subset_left hIfin).trans hIcard)
  exact ⟨hnotconn, hStressed, hStressed.relaxSet_connected (by omega),
    hStressed.relaxSet_isPaving hM₀_paving⟩

/-- Concrete witness on `Fin 4`: in `N₀ = U_{1,3} ⊕ U_{1,1}` of rank `2`, `H = {0, 1, 2}` has
cardinality `3 > N₀.rank`, so `H` is not a circuit of `N₀` (hence not a circuit-hyperplane), yet
`H` is a stressed hyperplane whose relaxation equals `unif 2 4`. -/
theorem stressedHyperplane_size_three_not_isCircuit_witness :
    let H : Set (Fin 4) := {i : Fin 4 | i.val < 3}
    let N₀ : Matroid (Fin 4) :=
      (unifOn H 1).disjointSum (unifOn Hᶜ 1)
        (by rw [unifOn_ground, unifOn_ground]; exact disjoint_compl_right)
    N₀.rank = 2 ∧ H.ncard = 3 ∧ ¬ N₀.IsCircuit H ∧
      N₀.IsStressedHyperplane H ∧ N₀.relaxSet H = unif 2 4 := by
  intro H N₀
  obtain ⟨hE, hrk, hHcard, hStressed⟩ :=
    disjointSum_unifOn_one_one_props (s := 3) (by omega) (by omega)
  have hnotCirc : ¬ N₀.IsCircuit H := by
    intro hCH
    have h01 : ({(0 : Fin 4), 1} : Set (Fin 4)) ⊂ H := by
      refine ssubset_iff_subset_not_subset.mpr ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
      · rcases hx with rfl | rfl <;> decide
      · have h2 := hsub (show (2 : Fin 4) ∈ H by decide)
        rcases h2 with hEq | hEq <;> exact absurd (congr_arg Fin.val hEq) (by decide)
    have h01_circ : N₀.IsCircuit ({(0 : Fin 4), 1} : Set (Fin 4)) :=
      hStressed.isCircuit_of_subset h01.subset (toFinite _)
        (by rw [ncard_pair (by decide), hrk])
    exact h01_circ.not_indep (hCH.ssubset_indep h01)
  have hrelax_eq : N₀.relaxSet H = unif 2 4 := by
    refine ext_isBase (by rw [relaxSet_ground, hE, unif_ground]) fun B _ ↦ ?_
    rw [hStressed.relaxSet_isBase_iff, hrk, unif_isBase_iff (by omega),
      ← (toFinite B).cast_ncard_eq, Nat.cast_inj]
    refine ⟨fun h ↦ ?_, fun hBcard ↦ ?_⟩
    · rcases h with hB | ⟨_, _, hBcard⟩
      · rw [← hrk]
        exact hB.ncard_eq_rank
      · exact hBcard
    · by_cases hBH : B ⊆ H
      · exact Or.inr ⟨hBH, toFinite B, hBcard⟩
      · refine Or.inl ?_
        have hHc : Hᶜ = {(3 : Fin 4)} := by
          ext i
          simp only [H, mem_compl_iff, mem_ofPred_eq, mem_singleton_iff, Fin.ext_iff]
          have hi4 := i.isLt
          have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
          rw [h3]
          omega
        rw [disjointSum_isBase_iff, unifOn_isBase_iff_of_le (by
            rw [← (toFinite H).cast_ncard_eq, hHcard]; exact_mod_cast (by omega : 1 ≤ 3)),
          unifOn_isBase_iff_of_le (by rw [hHc]; simp), unifOn_ground, unifOn_ground]
        obtain ⟨x, hxB, hxH⟩ := not_subset.mp hBH
        have hx3 : x = 3 := by
          have : x ∈ Hᶜ := hxH
          rwa [hHc, mem_singleton_iff] at this
        have hBHc_eq : B ∩ Hᶜ = {(3 : Fin 4)} := by
          rw [hHc]
          ext z; simp only [mem_inter_iff, mem_singleton_iff]
          exact ⟨fun h ↦ h.2, fun hEq ↦ ⟨hEq ▸ hx3 ▸ hxB, hEq⟩⟩
        have hsum : (B ∩ H).ncard + (B ∩ Hᶜ).ncard = B.ncard := by
          rw [← ncard_union_eq (disjoint_compl_right.mono inter_subset_right inter_subset_right)
            (toFinite _) (toFinite _), ← inter_union_distrib_left, union_compl_self, inter_univ]
        have hBH_card : (B ∩ H).ncard = 1 := by
          rw [hBHc_eq, ncard_singleton, hBcard] at hsum
          omega
        refine ⟨⟨inter_subset_right, ?_⟩, ⟨inter_subset_right, ?_⟩,
          union_compl_self H ▸ subset_univ _⟩
        · rw [← (toFinite (B ∩ H)).cast_ncard_eq, hBH_card]
        · rw [hBHc_eq]; simp
  exact ⟨hrk, hHcard, hnotCirc, hStressed, hrelax_eq⟩

end PavingRelaxationChain

end Matroid
