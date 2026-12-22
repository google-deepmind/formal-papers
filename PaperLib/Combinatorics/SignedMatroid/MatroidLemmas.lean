module

public import PaperLib.Combinatorics.Matroid.Representable

/-!
# Minor Circuit Duality, Minty Tripartition, and Finitary Binary Matroids

This module establishes foundational circuit–cocircuit duality results for arbitrary (possibly
infinite) matroids `M : Matroid α`, together with Duchamp's intersection-parity characterization
and symmetric-difference decomposition of finitary binary matroids:

## Main declarations

- `Matroid.IsCircuit.exists_isCircuit_sdiff_eq_of_contract`,
  `Matroid.IsCircuit.exists_subset_contract_isCircuit`,
  `Matroid.contract_isCircuit_iff_minimal`,
  `Matroid.delete_isCocircuit_iff_minimal`,
  `Matroid.IsCocircuit.exists_isCocircuit_sdiff_eq_of_delete`,
  `Matroid.IsCocircuit.exists_subset_delete_isCocircuit`,
  `Matroid.restrict_isCocircuit_iff_minimal`,
  `Matroid.restrict_inter_ground_isCocircuit_iff_minimal`,
  `Matroid.IsCocircuit.exists_isCocircuit_inter_eq_of_restrict`,
  `Matroid.IsCocircuit.exists_subset_restrict_isCocircuit`:
  minor circuit and cocircuit characterizations under contraction, deletion, and restriction.
- `Matroid.exists_isCircuit_or_exists_isCocircuit_of_partition`,
  `Matroid.not_exists_isCircuit_and_isCocircuit_of_disjoint`:
  Minty's painting / football-field tripartition theorem and disjoint exclusivity.
- `Matroid.isCocircuit_iff_minimal_inter_ne_singleton`,
  `Matroid.IsCocircuit.exists_isCircuit_inter_eq_pair`:
  circuit-intersection characterization of cocircuits and two-point circuit–cocircuit meeting.
- `Matroid.isBinary_iff_forall_isCircuit_isCocircuit_even_of_finitary`,
  `Matroid.IsBinary.exists_disjoint_isCircuit_union_eq_symmDiff`:
  Duchamp's parity characterization of finitary binary matroids and finite disjoint circuit
  decompositions of symmetric differences of circuits.
- `Matroid.isBinary_unif_two_three`, `Matroid.exists_isBinary_and_not_isBinary_unif`:
  concrete uniform-matroid examples (`unif 2 3` is binary while `unif 2 4` is not).

## References

* Nathan Bowler, Attila Joó, *Circuit-partition of infinite matroids*, arXiv:2406.12811 (2024)
  (source licensed under CC BY 4.0).
-/

open Set Function

namespace Matroid

/-! ### 1. Minor Circuit and Cocircuit Characterizations -/

section MinorCircuits

variable {α : Type*} {M : Matroid α} {F R C C' D D' : Set α}

/-- Every circuit `C` of a contraction `M ／ F` lifts to a circuit `C'` of `M` satisfying
`C = C' \ F`. -/
public theorem IsCircuit.exists_isCircuit_sdiff_eq_of_contract (hC : (M ／ F).IsCircuit C) :
    ∃ C', M.IsCircuit C' ∧ C = C' \ F := by
  obtain ⟨C', hC', hCC', hC'sub⟩ := hC.exists_subset_isCircuit_of_contract
  have hdisj : Disjoint C F := (subset_sdiff.mp hC.subset_ground).2
  refine ⟨C', hC', Subset.antisymm ?_ ?_⟩
  · intro x hxC
    exact ⟨hCC' hxC, disjoint_left.mp hdisj hxC⟩
  · rintro x ⟨hxC', hxF⟩
    exact (hC'sub hxC').resolve_right hxF

/-- If `C'` is a circuit of `M` not contained in `F` (so `C' \ F` is nonempty), then `C' \ F`
contains a circuit of `M ／ F`. -/
public theorem IsCircuit.exists_subset_contract_isCircuit (hC' : M.IsCircuit C')
    (hne : (C' \ F).Nonempty) : ∃ C₀ ⊆ C' \ F, (M ／ F).IsCircuit C₀ :=
  (hC'.contract_dep_of_not_subset (fun hsub ↦ by
    obtain ⟨x, hxC', hxF⟩ := hne
    exact hxF (hsub hxC'))).exists_isCircuit_subset

/-- **Contracted Circuits Characterization**: the circuits of `M ／ F` are precisely the
inclusion-minimal nonempty sets of the form `C' \ F` with `C'` a circuit of `M`. -/
public theorem contract_isCircuit_iff_minimal :
    (M ／ F).IsCircuit C ↔
      Minimal (fun X ↦ ∃ C', M.IsCircuit C' ∧ X = C' \ F ∧ X.Nonempty) C := by
  have hdep_of_prop : ∀ X, (∃ C', M.IsCircuit C' ∧ X = C' \ F ∧ X.Nonempty) → (M ／ F).Dep X := by
    rintro X ⟨C', hC', rfl, hne⟩
    refine hC'.contract_dep_of_not_subset fun hsub ↦ ?_
    obtain ⟨x, hxC', hxF⟩ := hne
    exact hxF (hsub hxC')
  constructor
  · intro hC
    obtain ⟨C', hC', hEq⟩ := hC.exists_isCircuit_sdiff_eq_of_contract
    refine ⟨⟨C', hC', hEq, hC.nonempty⟩, fun X hX hXC ↦ ?_⟩
    exact (hC.eq_of_dep_subset (hdep_of_prop X hX) hXC).symm.subset
  · rintro ⟨hCprop, hCmin⟩
    obtain ⟨C₀, hC₀C, hC₀⟩ := (hdep_of_prop C hCprop).exists_isCircuit_subset
    obtain ⟨C', hC', hEq⟩ := hC₀.exists_isCircuit_sdiff_eq_of_contract
    have hCC₀ : C ⊆ C₀ := hCmin ⟨C', hC', hEq, hC₀.nonempty⟩ hC₀C
    exact (Subset.antisymm hC₀C hCC₀) ▸ hC₀

/-- **Deleted Cocircuits Characterization**: the cocircuits of `M ＼ F` are precisely the
inclusion-minimal nonempty sets of the form `D' \ F` with `D'` a cocircuit of `M`. -/
public theorem delete_isCocircuit_iff_minimal :
    (M ＼ F).IsCocircuit D ↔
      Minimal (fun X ↦ ∃ D', M.IsCocircuit D' ∧ X = D' \ F ∧ X.Nonempty) D := by
  rw [isCocircuit_def, dual_delete, contract_isCircuit_iff_minimal]

/-- Every cocircuit `D` of a deletion `M ＼ F` lifts to a cocircuit `D'` of `M` satisfying
`D = D' \ F`. -/
public theorem IsCocircuit.exists_isCocircuit_sdiff_eq_of_delete (hD : (M ＼ F).IsCocircuit D) :
    ∃ D', M.IsCocircuit D' ∧ D = D' \ F := by
  rw [isCocircuit_def, dual_delete] at hD
  exact hD.exists_isCircuit_sdiff_eq_of_contract

/-- If `D'` is a cocircuit of `M` with `(D' \ F).Nonempty`, then `D' \ F` contains a cocircuit
of `M ＼ F`. -/
public theorem IsCocircuit.exists_subset_delete_isCocircuit (hD' : M.IsCocircuit D')
    (hne : (D' \ F).Nonempty) : ∃ D₀ ⊆ D' \ F, (M ＼ F).IsCocircuit D₀ := by
  have h := hD'.isCircuit.exists_subset_contract_isCircuit (F := F) hne
  simpa only [← dual_delete, ← isCocircuit_def] using h

private lemma sdiff_ground_sdiff_eq_inter {D' R : Set α} (hD'E : D' ⊆ M.E) :
    D' \ (M.E \ R) = D' ∩ R := by
  ext x
  simp only [mem_sdiff, mem_inter_iff]
  exact ⟨fun ⟨hxD', hnot⟩ ↦ ⟨hxD', by_contra fun hxR ↦ hnot ⟨hD'E hxD', hxR⟩⟩,
    fun ⟨hxD', hxR⟩ ↦ ⟨hxD', fun h ↦ h.2 hxR⟩⟩

/-- **Restricted Cocircuits Characterization** (for `R ⊆ M.E`): the cocircuits of `M ↾ R` are
precisely the inclusion-minimal nonempty sets of the form `D' ∩ R` with `D'` a cocircuit of `M`. -/
public theorem restrict_isCocircuit_iff_minimal (hR : R ⊆ M.E) :
    (M ↾ R).IsCocircuit D ↔
      Minimal (fun X ↦ ∃ D', M.IsCocircuit D' ∧ X = D' ∩ R ∧ X.Nonempty) D := by
  rw [← delete_compl hR, delete_isCocircuit_iff_minimal]
  have hpred : (fun X ↦ ∃ D', M.IsCocircuit D' ∧ X = D' \ (M.E \ R) ∧ X.Nonempty) =
      fun X ↦ ∃ D', M.IsCocircuit D' ∧ X = D' ∩ R ∧ X.Nonempty := by
    ext X
    exact exists_congr fun D' ↦ and_congr_right fun hD' ↦ by
      rw [sdiff_ground_sdiff_eq_inter hD'.subset_ground]
  rw [hpred]

/-- **Restricted Cocircuits Characterization** (for arbitrary `R : Set α`): the cocircuits of
`M ↾ (M.E ∩ R)` are precisely the inclusion-minimal nonempty sets of the form `D' ∩ R` with `D'`
a cocircuit of `M`. -/
public theorem restrict_inter_ground_isCocircuit_iff_minimal :
    (M ↾ (M.E ∩ R)).IsCocircuit D ↔
      Minimal (fun X ↦ ∃ D', M.IsCocircuit D' ∧ X = D' ∩ R ∧ X.Nonempty) D := by
  rw [restrict_isCocircuit_iff_minimal inter_subset_left]
  have hpred : (fun X ↦ ∃ D', M.IsCocircuit D' ∧ X = D' ∩ (M.E ∩ R) ∧ X.Nonempty) =
      fun X ↦ ∃ D', M.IsCocircuit D' ∧ X = D' ∩ R ∧ X.Nonempty := by
    ext X
    exact exists_congr fun D' ↦ and_congr_right fun hD' ↦ by
      rw [← inter_assoc, inter_eq_self_of_subset_left hD'.subset_ground]
  rw [hpred]

/-- Every cocircuit `D` of a restriction `M ↾ R` (`R ⊆ M.E`) lifts to a cocircuit `D'` of `M`
satisfying `D = D' ∩ R`. -/
public theorem IsCocircuit.exists_isCocircuit_inter_eq_of_restrict (hD : (M ↾ R).IsCocircuit D)
    (hR : R ⊆ M.E) : ∃ D', M.IsCocircuit D' ∧ D = D' ∩ R := by
  rw [← delete_compl hR] at hD
  obtain ⟨D', hD', hEq⟩ := hD.exists_isCocircuit_sdiff_eq_of_delete
  exact ⟨D', hD', by rwa [sdiff_ground_sdiff_eq_inter hD'.subset_ground] at hEq⟩

/-- If `D'` is a cocircuit of `M`, `R ⊆ M.E`, and `(D' ∩ R).Nonempty`, then `D' ∩ R` contains a
cocircuit of `M ↾ R`. -/
public theorem IsCocircuit.exists_subset_restrict_isCocircuit (hD' : M.IsCocircuit D')
    (hR : R ⊆ M.E) (hne : (D' ∩ R).Nonempty) : ∃ D₀ ⊆ D' ∩ R, (M ↾ R).IsCocircuit D₀ := by
  rw [← delete_compl hR, ← sdiff_ground_sdiff_eq_inter hD'.subset_ground]
  exact hD'.exists_subset_delete_isCocircuit
    (by rwa [sdiff_ground_sdiff_eq_inter hD'.subset_ground])

end MinorCircuits

/-! ### 2. Minty's Painting / Football-Field Tripartition and Cocircuit Characterization -/

section MintyTripartition

variable {α : Type*} {M : Matroid α} {e f : α} {X Y D : Set α}

/-- **Minty's Painting / Football-Field Tripartition Theorem** (for arbitrary matroids `M`):
given `e ∈ M.E` and sets `X, Y` covering `M.E \ {e}`, either there exists a circuit `C` of `M`
with `e ∈ C ⊆ insert e X`, or there exists a cocircuit `D` of `M` with `e ∈ D ⊆ insert e Y`. -/
public theorem exists_isCircuit_or_exists_isCocircuit_of_partition (he : e ∈ M.E)
    (hpart : M.E \ {e} ⊆ X ∪ Y) :
    (∃ C, M.IsCircuit C ∧ e ∈ C ∧ C ⊆ insert e X) ∨
      (∃ D, M.IsCocircuit D ∧ e ∈ D ∧ D ⊆ insert e Y) := by
  obtain ⟨I, hI⟩ := M.exists_isBasis ((X \ {e}) ∩ M.E) inter_subset_right
  have heI : e ∉ I := fun h ↦ (hI.subset h).1.2 rfl
  by_cases hecl : e ∈ M.closure I
  · left
    refine ⟨M.fundCircuit e I, hI.indep.fundCircuit_isCircuit hecl heI, M.mem_fundCircuit e I, ?_⟩
    exact (M.fundCircuit_subset_insert e I).trans
      (insert_subset_insert (hI.subset.trans (inter_subset_left.trans sdiff_subset)))
  · right
    have hins_ind : M.Indep (insert e I) :=
      (hI.indep.insert_indep_iff_of_notMem heI).mpr ⟨he, hecl⟩
    obtain ⟨B, hB, hIB⟩ := hins_ind.exists_isBase_superset
    have heB : e ∈ B := hIB (mem_insert e I)
    have hIB' : I ⊆ B \ {e} := fun x hxI ↦
      ⟨hIB (mem_insert_of_mem e hxI), fun hxe ↦ heI (hxe ▸ hxI)⟩
    refine ⟨M.E \ M.closure (B \ {e}), hB.compl_closure_sdiff_singleton_isCocircuit heB, ?_, ?_⟩
    · refine ⟨he, fun hcl ↦ ?_⟩
      have hindB : M.Indep (insert e (B \ {e})) := by
        rw [insert_sdiff_self_of_mem heB]; exact hB.indep
      exact (((hB.indep.sdiff {e}).insert_indep_iff_of_notMem (by simp)).mp hindB).2 hcl
    · rintro x ⟨hxE, hxcl⟩
      obtain rfl | hne := eq_or_ne x e
      · exact mem_insert x Y
      · rcases hpart ⟨hxE, hne⟩ with hxX | hxY
        · exfalso
          have hxclI : x ∈ M.closure I := hI.subset_closure ⟨⟨hxX, hne⟩, hxE⟩
          exact hxcl (M.closure_subset_closure hIB' hxclI)
        · exact mem_insert_of_mem e hxY

/-- **Exclusivity of Minty's Tripartition**: when `X` and `Y` are disjoint, no element `e` can
simultaneously lie in a circuit contained in `insert e X` and in a cocircuit contained in
`insert e Y`. -/
public theorem not_exists_isCircuit_and_isCocircuit_of_disjoint (hXY : Disjoint X Y) :
    ¬ ((∃ C, M.IsCircuit C ∧ e ∈ C ∧ C ⊆ insert e X) ∧
        (∃ D, M.IsCocircuit D ∧ e ∈ D ∧ D ⊆ insert e Y)) := by
  rintro ⟨⟨C, hC, heC, hCX⟩, ⟨D, hD, heD, hDY⟩⟩
  refine hC.inter_isCocircuit_ne_singleton hD (Subset.antisymm ?_ (singleton_subset_iff.mpr
    ⟨heC, heD⟩))
  rintro x ⟨hxC, hxD⟩
  rw [mem_singleton_iff]
  by_contra hne
  have hxX : x ∈ X := (hCX hxC).resolve_left hne
  have hxY : x ∈ Y := (hDY hxD).resolve_left hne
  exact disjoint_left.mp hXY hxX hxY

private lemma exists_isCocircuit_subset_of_forall_inter_ne_singleton
    (hXE : X ⊆ M.E) (hno1 : ∀ C, M.IsCircuit C → ∀ a, C ∩ X ≠ {a}) (heX : e ∈ X) :
    ∃ D₀, M.IsCocircuit D₀ ∧ e ∈ D₀ ∧ D₀ ⊆ X := by
  have hpart : M.E \ {e} ⊆ (M.E \ X) ∪ (X \ {e}) := by
    rintro x ⟨hxE, hne⟩
    by_cases hxX : x ∈ X
    · exact Or.inr ⟨hxX, hne⟩
    · exact Or.inl ⟨hxE, hxX⟩
  rcases exists_isCircuit_or_exists_isCocircuit_of_partition (hXE heX) hpart with
    ⟨C, hC, heC, hCsub⟩ | ⟨D₀, hD₀, heD₀, hD₀sub⟩
  · exfalso
    refine hno1 C hC e (Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨heC, heX⟩))
    rintro x ⟨hxC, hxX⟩
    rw [mem_singleton_iff]
    exact (hCsub hxC).elim id fun h ↦ (h.2 hxX).elim
  · refine ⟨D₀, hD₀, heD₀, hD₀sub.trans ?_⟩
    rw [insert_sdiff_self_of_mem heX]

/-- **Circuit-Intersection Characterization of Cocircuits**: a set `D` is a cocircuit of `M`
if and only if it is inclusion-minimal among nonempty subsets of `M.E` that never intersect any
circuit of `M` in a singleton. -/
public theorem isCocircuit_iff_minimal_inter_ne_singleton :
    M.IsCocircuit D ↔
      Minimal (fun X ↦ X ⊆ M.E ∧ X.Nonempty ∧ ∀ C, M.IsCircuit C → ∀ a, C ∩ X ≠ {a}) D := by
  constructor
  · intro hD
    refine ⟨⟨hD.subset_ground, hD.nonempty, fun _ hC _ ↦ hC.inter_isCocircuit_ne_singleton hD⟩,
      fun X ⟨hXE, ⟨e, heX⟩, hno1⟩ hXD ↦ ?_⟩
    obtain ⟨D₀, hD₀, -, hD₀X⟩ := exists_isCocircuit_subset_of_forall_inter_ne_singleton hXE hno1 heX
    have hEq : D₀ = D := hD₀.isCircuit.eq_of_subset_isCircuit hD.isCircuit (hD₀X.trans hXD)
    exact hEq ▸ hD₀X
  · rintro ⟨⟨hDE, ⟨e, heD⟩, hno1⟩, hDmin⟩
    obtain ⟨D₀, hD₀, -, hD₀D⟩ := exists_isCocircuit_subset_of_forall_inter_ne_singleton hDE hno1 heD
    have hDD₀ : D ⊆ D₀ :=
      hDmin ⟨hD₀.subset_ground, hD₀.nonempty, fun _ hC _ ↦ hC.inter_isCocircuit_ne_singleton hD₀⟩
        hD₀D
    exact (Subset.antisymm hD₀D hDD₀) ▸ hD₀

/-- **Two-Point Circuit–Cocircuit Intersection**: for every cocircuit `D` of `M` and every pair
of distinct elements `e, f ∈ D`, there exists a circuit `C` of `M` with `C ∩ D = {e, f}`. -/
public theorem IsCocircuit.exists_isCircuit_inter_eq_pair (hD : M.IsCocircuit D) (he : e ∈ D)
    (hf : f ∈ D) (hne : e ≠ f) : ∃ C, M.IsCircuit C ∧ C ∩ D = {e, f} := by
  let N := M ＼ (D \ {e, f})
  have hef_cocirc : N.IsCocircuit {e, f} :=
    hD.delete_sdiff_isCocircuit (pair_subset he hf) ⟨e, mem_insert e {f}⟩
  have heN : e ∈ N.E := hef_cocirc.subset_ground (mem_insert e {f})
  rcases exists_isCircuit_or_exists_isCocircuit_of_partition (M := N) (X := N.E \ {e}) (Y := ∅)
      heN subset_union_left with ⟨C, hCN, heC, -⟩ | ⟨D₀, hD₀, heD₀, hD₀sub⟩
  · rw [delete_isCircuit_iff] at hCN
    obtain ⟨hC, hdisj⟩ := hCN
    refine ⟨C, hC, Subset.antisymm ?_ ?_⟩
    · rintro x ⟨hxC, hxD⟩
      by_contra hxef
      exact disjoint_left.mp hdisj hxC ⟨hxD, hxef⟩
    · refine pair_subset ⟨heC, he⟩ ⟨?_, hf⟩
      by_contra hfC
      refine hC.inter_isCocircuit_ne_singleton hD (Subset.antisymm ?_
        (singleton_subset_iff.mpr ⟨heC, he⟩))
      rintro x ⟨hxC, hxD⟩
      rw [mem_singleton_iff]
      by_contra hxe
      have hxef : x ∈ ({e, f} : Set α) := by
        by_contra hnot
        exact disjoint_left.mp hdisj hxC ⟨hxD, hnot⟩
      rcases hxef with rfl | rfl
      · exact hxe rfl
      · exact hfC hxC
  · exfalso
    have hD₀_eq : D₀ = {e} := Subset.antisymm (by simpa using hD₀sub)
      (singleton_subset_iff.mpr heD₀)
    have hsub : D₀ ⊆ ({e, f} : Set α) := hD₀_eq ▸ singleton_subset_iff.mpr (mem_insert e {f})
    have hEq : D₀ = {e, f} := hD₀.isCircuit.eq_of_subset_isCircuit hef_cocirc.isCircuit hsub
    have hfD₀ : f ∈ ({e} : Set α) := hD₀_eq ▸ hEq.symm ▸ mem_insert_of_mem e (mem_singleton f)
    exact hne (mem_singleton_iff.mp hfD₀).symm

end MintyTripartition

/-! ### 3. Duchamp's Characterization and Symmetric-Difference Decomposition of Binary Matroids -/

section FinitaryBinary

variable {α : Type*}

private lemma zmod_two_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact (hx rfl).elim
  · rfl

private lemma even_iff_natCast_zmod_two_eq_zero {n : ℕ} : Even n ↔ (n : ZMod 2) = 0 := by
  rw [even_iff_two_dvd, ZMod.natCast_eq_zero_iff]

private lemma sum_filter_ne_zero_eq_zero {ι V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {s : Finset ι} {g : ι → ZMod 2} {f : ι → V} [DecidablePred fun x ↦ g x ≠ 0]
    (hsum : ∑ x ∈ s, g x • f x = 0) : ∑ x ∈ s.filter (fun x ↦ g x ≠ 0), f x = 0 := by
  classical
  rw [← hsum, ← Finset.sum_filter_add_sum_filter_not s (fun x ↦ g x ≠ 0)]
  have h0 : ∑ x ∈ s.filter (fun x ↦ ¬ g x ≠ 0), g x • f x = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by rw [not_not.mp (Finset.mem_filter.mp hx).2, zero_smul]
  rw [h0, add_zero]
  exact Finset.sum_congr rfl fun x hx ↦ by
    rw [zmod_two_eq_one_of_ne_zero (Finset.mem_filter.mp hx).2, one_smul]

private lemma fundCircuit_finite_of_finitary {M : Matroid α} [M.Finitary] {B : Set α}
    (hB : M.IsBase B) (a : α) : (M.fundCircuit a B).Finite := by
  by_cases haB : a ∈ B
  · rw [fundCircuit_eq_of_mem haB]; exact finite_singleton a
  · by_cases haE : a ∈ M.E
    · exact (hB.fundCircuit_isCircuit haE haB).finite
    · rw [fundCircuit_eq_of_notMem_ground haE]; exact finite_singleton a

private lemma fundCocircuit_linearCombination_eval {M : Matroid α} [M.Finitary] {B K' : Set α}
    (hB : M.IsBase B)
    (heven : ∀ ⦃C D : Set α⦄, M.IsCircuit C → M.IsCocircuit D → Even (C ∩ D).ncard)
    (hK' : M.IsCocircuit K') {e : α} (heE : e ∈ M.E)
    (u : B →₀ ZMod 2)
    (hu : ∀ b : B, u b = @ite _ (e ∈ M.fundCocircuit b B) (Classical.propDecidable _) 1 0) :
    Finsupp.linearCombination (ZMod 2)
        (fun b : B ↦ @ite _ ((b : α) ∈ K') (Classical.propDecidable _) (1 : ZMod 2) 0) u =
      @ite _ (e ∈ K') (Classical.propDecidable _) (1 : ZMod 2) 0 := by
  classical
  let φ := Finsupp.linearCombination (ZMod 2) (fun b : B ↦ if (b : α) ∈ K' then (1 : ZMod 2) else 0)
  change φ u = if e ∈ K' then (1 : ZMod 2) else 0
  have hu_iff (b : B) : u b = if (b : α) ∈ M.fundCircuit e B then 1 else 0 := by
    rw [hu b]; simp only [hB.mem_fundCocircuit_iff_mem_fundCircuit]
  by_cases heB : e ∈ B
  · have hu_single : u = Finsupp.single ⟨e, heB⟩ (1 : ZMod 2) := by
      ext b
      rw [hu_iff b, fundCircuit_eq_of_mem heB, mem_singleton_iff, Finsupp.single_apply]
      by_cases hbe : b = ⟨e, heB⟩
      · subst hbe; simp
      · have hne : (b : α) ≠ e := fun h ↦ hbe (Subtype.ext h)
        simp [hne, hbe]
    rw [hu_single, Finsupp.linearCombination_single, one_smul]
  · have hCe : M.IsCircuit (M.fundCircuit e B) := hB.fundCircuit_isCircuit heE heB
    have hCe_fin : (M.fundCircuit e B).Finite := hCe.finite
    have hSfin : {b : B | (b : α) ∈ M.fundCircuit e B}.Finite :=
      hCe_fin.preimage Subtype.val_injective.injOn
    have hsupp : u.support ⊆ hSfin.toFinset := by
      intro b hb
      rw [Finsupp.mem_support_iff, hu_iff b] at hb
      rw [hSfin.mem_toFinset]
      by_contra hnot
      exact hb (by simpa [mem_ofPred_eq] using hnot)
    rw [Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset u hsupp
        (fun i a ↦ a • if (i : α) ∈ K' then (1 : ZMod 2) else 0) (fun _ _ ↦ zero_smul _ _)]
    have hcongr :
        (∑ b ∈ hSfin.toFinset, u b • if (b : α) ∈ K' then (1 : ZMod 2) else 0) =
          ∑ b ∈ hSfin.toFinset, if (b : α) ∈ K' then (1 : ZMod 2) else 0 :=
      Finset.sum_congr rfl fun b hb ↦ by
        have hbC : (b : α) ∈ M.fundCircuit e B := hSfin.mem_toFinset.mp hb
        simp [hu_iff b, hbC]
    rw [hcongr, Finset.sum_boole]
    let T := (M.fundCircuit e B \ {e}) ∩ K'
    have hTB : T ⊆ B := fun z hz ↦ (M.fundCircuit_subset_insert e B hz.1.1).resolve_left hz.1.2
    have hTfin : T.Finite := hCe_fin.sdiff.subset inter_subset_left
    have hcard : (hSfin.toFinset.filter fun b : B ↦ (b : α) ∈ K').card = T.ncard := by
      rw [ncard_eq_toFinset_card T hTfin]
      exact Finset.card_bij (fun b _ ↦ (b : α))
        (fun b hb ↦ by
          have hb1 : (b : α) ∈ M.fundCircuit e B :=
            hSfin.mem_toFinset.mp (Finset.mem_filter.mp hb).1
          have hb2 : (b : α) ∈ K' := (Finset.mem_filter.mp hb).2
          have hbne : (b : α) ≠ e := fun h ↦ heB (h ▸ b.property)
          exact hTfin.mem_toFinset.mpr ⟨⟨hb1, hbne⟩, hb2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun z hz ↦ by
          have hzT : z ∈ T := hTfin.mem_toFinset.mp hz
          refine ⟨⟨z, hTB hzT⟩, Finset.mem_filter.mpr ⟨hSfin.mem_toFinset.mpr hzT.1.1, hzT.2⟩, rfl⟩)
    rw [hcard]
    have heven_Ce : ((M.fundCircuit e B ∩ K').ncard : ZMod 2) = 0 :=
      even_iff_natCast_zmod_two_eq_zero.mp (heven hCe hK')
    have he_mem : e ∈ M.fundCircuit e B := M.mem_fundCircuit e B
    by_cases heK' : e ∈ K'
    · have hins_eq : M.fundCircuit e B ∩ K' = insert e T := by
        ext z; simp only [T, mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]
        exact ⟨fun ⟨hzC, hzK⟩ ↦ (eq_or_ne z e).imp_right fun hne ↦ ⟨⟨hzC, hne⟩, hzK⟩,
          fun h ↦ h.elim (fun hze ↦ by subst hze; exact ⟨he_mem, heK'⟩)
            fun ⟨⟨hzC, _⟩, hzK⟩ ↦ ⟨hzC, hzK⟩⟩
      rw [hins_eq, ncard_insert_of_notMem (fun (h : e ∈ T) ↦ h.1.2 rfl) hTfin,
        Nat.cast_add, Nat.cast_one] at heven_Ce
      have hval : (T.ncard : ZMod 2) = 1 := eq_neg_of_add_eq_zero_left heven_Ce
      simp [heK', hval]
    · have h_eq : T = M.fundCircuit e B ∩ K' := by
        ext z; simp only [T, mem_inter_iff, mem_sdiff, mem_singleton_iff]
        exact ⟨fun ⟨⟨hzC, _⟩, hzK⟩ ↦ ⟨hzC, hzK⟩,
          fun ⟨hzC, hzK⟩ ↦ ⟨⟨hzC, fun hze ↦ heK' (hze ▸ hzK)⟩, hzK⟩⟩
      simp [heK', h_eq, heven_Ce]

/-- **Duchamp's Characterization of Finitary Binary Matroids**: a finitary matroid `M` (on an
arbitrary, possibly infinite ground set) is binary if and only if every circuit `C` and cocircuit
`D` of `M` intersect in an even number of elements. -/
public theorem isBinary_iff_forall_isCircuit_isCocircuit_even_of_finitary {M : Matroid α}
    [M.Finitary] :
    M.IsBinary ↔ ∀ ⦃C D : Set α⦄, M.IsCircuit C → M.IsCocircuit D → Even (C ∩ D).ncard where
  mp hM _ _ hC hD := hM.even_ncard_inter_of_isCircuit_of_isCocircuit hC hD
  mpr heven := by
    classical
    obtain ⟨B, hB⟩ := M.exists_isBase
    have hSfin (a : α) : {b : B | a ∈ M.fundCocircuit b B}.Finite := by
      have hEq : {b : B | a ∈ M.fundCocircuit b B} = ((↑) : B → α) ⁻¹' M.fundCircuit a B := by
        ext b; exact hB.mem_fundCocircuit_iff_mem_fundCircuit
      rw [hEq]
      exact (fundCircuit_finite_of_finitary hB a).preimage Subtype.val_injective.injOn
    let v : α → (B →₀ ZMod 2) := fun a ↦
      if a ∈ M.E then
        Finsupp.onFinset (hSfin a).toFinset
          (fun b ↦ if a ∈ M.fundCocircuit b B then (1 : ZMod 2) else 0)
          (fun b hb ↦ by
            rw [(hSfin a).mem_toFinset]
            by_contra hnot
            exact hb (by simpa [mem_ofPred_eq] using hnot))
      else 0
    have hv_apply {a : α} (haE : a ∈ M.E) (b : B) :
        v a b = if a ∈ M.fundCocircuit b B then (1 : ZMod 2) else 0 := by
      simp [v, haE]
    rw [isBinary_iff]
    refine IsRepresentableOver.of_vectorMatroid (K := ZMod 2) (v := v)
      (ext_indep rfl fun I hIE ↦ ?_)
    rw [vectorMatroid_indep_iff, and_iff_right hIE]
    constructor
    · intro hI
      rw [linearIndependent_iff']
      intro s g hsum x₀ hx₀s
      by_contra hx₀_ne
      let supp : Finset I := s.filter fun x ↦ g x ≠ 0
      have hx₀_supp : x₀ ∈ supp := Finset.mem_filter.mpr ⟨hx₀s, hx₀_ne⟩
      have hsum_v : ∑ x ∈ supp, v x = 0 := sum_filter_ne_zero_eq_zero hsum
      let S : Set α := (↑) '' (supp : Set I)
      have hSI : S ⊆ I := by rintro _ ⟨x, -, rfl⟩; exact x.property
      obtain ⟨K', hK', hK'S⟩ :=
        (hI.subset hSI).exists_isCocircuit_inter_eq_mem ⟨x₀, hx₀_supp, rfl⟩
      let φ : (B →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
        Finsupp.linearCombination (ZMod 2) fun b : B ↦ if (b : α) ∈ K' then (1 : ZMod 2) else 0
      have hφ_zero : ∑ x ∈ supp, φ (v x) = 0 := by rw [← map_sum, hsum_v, map_zero]
      have hφ_one : ∑ x ∈ supp, φ (v x) = 1 := by
        have hcongr : ∑ x ∈ supp, φ (v x) =
            ∑ x ∈ supp, if x = x₀ then (1 : ZMod 2) else 0 :=
          Finset.sum_congr rfl fun x hx ↦ by
            have hvx : φ (v x) = if (x : α) ∈ K' then (1 : ZMod 2) else 0 :=
              fundCocircuit_linearCombination_eval hB heven hK' (hIE x.property) (v x)
                (hv_apply (hIE x.property))
            have hiff : (x : α) ∈ K' ↔ x = x₀ :=
              ⟨fun hxK' ↦ Subtype.ext (mem_singleton_iff.mp (hK'S ▸ ⟨hxK', ⟨x, hx, rfl⟩⟩)),
                fun h ↦ h ▸ (hK'S.symm.subset rfl).1⟩
            rw [hvx]; simp [hiff]
        rw [hcongr, Finset.sum_ite_eq']; simp [hx₀_supp]
      exact one_ne_zero (hφ_one.symm.trans hφ_zero)
    · intro hli
      by_contra hnotI
      obtain ⟨C, hCI, hC⟩ := (dep_iff.mpr ⟨hnotI, hIE⟩).exists_isCircuit_subset
      have hCfin : C.Finite := hC.finite
      have hC'fin : (((↑) : I → α) ⁻¹' C).Finite := hCfin.preimage Subtype.val_injective.injOn
      let sC : Finset I := hC'fin.toFinset
      obtain ⟨e₀, he₀C⟩ := hC.nonempty
      have hsum0 : ∑ x ∈ sC, (1 : ZMod 2) • v x = 0 := by
        ext b
        simp only [one_smul, FunLike.coe_zero, Pi.zero_apply]
        let evalB : (B →₀ ZMod 2) →+ ZMod 2 := ⟨⟨fun f ↦ f b, rfl⟩, fun _ _ ↦ rfl⟩
        change evalB (∑ x ∈ sC, v x) = 0
        rw [map_sum]
        change ∑ x ∈ sC, v x b = 0
        have hsum_eq : ∑ x ∈ sC, v x b =
            ∑ a ∈ hCfin.toFinset, if a ∈ M.fundCocircuit b B then (1 : ZMod 2) else 0 :=
          Finset.sum_bij (fun (x : I) _ ↦ (x : α))
            (fun x hx ↦ hCfin.mem_toFinset.mpr (hC'fin.mem_toFinset.mp hx))
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun a ha ↦ ⟨⟨a, hCI (hCfin.mem_toFinset.mp ha)⟩,
              hC'fin.mem_toFinset.mpr (hCfin.mem_toFinset.mp ha), rfl⟩)
            (fun x _ ↦ hv_apply (hIE x.property) b)
        rw [hsum_eq, Finset.sum_boole]
        have hcard : (hCfin.toFinset.filter (· ∈ M.fundCocircuit b B)).card =
            (C ∩ M.fundCocircuit b B).ncard := by
          rw [ncard_eq_toFinset_card _ (hCfin.subset inter_subset_left)]
          congr 1; ext a; simp
        rw [hcard]
        exact even_iff_natCast_zmod_two_eq_zero.mp
          (heven hC (M.fundCocircuit_isCocircuit b.property hB))
      exact one_ne_zero (linearIndependent_iff'.mp hli sC (fun _ ↦ 1) hsum0
        ⟨e₀, hCI he₀C⟩ (hC'fin.mem_toFinset.mpr he₀C))

private lemma sum_circuit_eq_zero_zmod_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {v : α → V} {E C : Set α} (hC : (vectorMatroid (ZMod 2) v E).IsCircuit C) (hCfin : C.Finite) :
    ∑ x ∈ hCfin.toFinset, v x = 0 := by
  classical
  have hCE : C ⊆ E := hC.subset_ground
  have hdep : ¬ LinearIndependent (ZMod 2) (fun x : C ↦ v x) :=
    fun hli ↦ hC.not_indep (vectorMatroid_indep_iff.mpr ⟨hCE, hli⟩)
  rw [linearIndependent_iff'] at hdep; push Not at hdep
  obtain ⟨s, g, hsum, x₀, hx₀s, hx₀_ne⟩ := hdep
  let _ : Fintype C := hCfin.fintype
  let s' : Finset C := s.filter fun x ↦ g x ≠ 0
  have hsum_s' : ∑ x ∈ s', v x = 0 := sum_filter_ne_zero_eq_zero hsum
  have hs'_univ : s' = Finset.univ := Finset.eq_univ_iff_forall.mpr fun y ↦ by
    by_contra hy
    let f : s' → ↑(C \ {y.val}) := fun z ↦
      ⟨z.val.val, z.val.property, fun h ↦ hy ((Subtype.ext h : z.val = y) ▸ z.property)⟩
    have hf_inj : Injective f := fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))
    have hli : LinearIndependent (ZMod 2) (fun z : s' ↦ v z.val.val) :=
      ((vectorMatroid_indep_iff.mp (hC.sdiff_singleton_indep y.property)).2).comp f hf_inj
    have h0 : ∑ z : s', (1 : ZMod 2) • v z.val.val = 0 := by
      simpa [one_smul, Finset.sum_attach s' (fun x : C ↦ v x.val)] using hsum_s'
    exact one_ne_zero (linearIndependent_iff'.mp hli Finset.univ (fun _ ↦ 1) h0
      ⟨x₀, Finset.mem_filter.mpr ⟨hx₀s, hx₀_ne⟩⟩ (Finset.mem_univ _))
  rw [hs'_univ] at hsum_s'
  rw [← hsum_s']
  exact Finset.sum_bij (fun a ha ↦ (⟨a, hCfin.mem_toFinset.mp ha⟩ : C))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.mk.inj h)
    (fun x _ ↦ ⟨x.val, hCfin.mem_toFinset.mpr x.property, rfl⟩) (fun _ _ ↦ rfl)

private lemma exists_disjoint_isCircuit_union_of_sum_eq_zero {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {v : α → V} {E : Set α} :
    ∀ n : ℕ, ∀ S : Set α, S ⊆ E → ∀ hSfin : S.Finite, S.ncard = n →
      ∑ x ∈ hSfin.toFinset, v x = 0 →
      ∃ 𝒜 : Set (Set α), 𝒜.Finite ∧ (∀ C ∈ 𝒜, (vectorMatroid (ZMod 2) v E).IsCircuit C) ∧
        𝒜.PairwiseDisjoint id ∧ ⋃₀ 𝒜 = S := by
  classical
  intro n
  refine Nat.strong_induction_on n fun n ih S hSE hSfin hcard hsum ↦ ?_
  rcases S.eq_empty_or_nonempty with rfl | ⟨e₀, he₀S⟩
  · exact ⟨∅, finite_empty, fun _ h ↦ h.elim, pairwiseDisjoint_empty, sUnion_empty⟩
  · have hnot_ind : ¬ (vectorMatroid (ZMod 2) v E).Indep S := by
      intro hind
      have hli : LinearIndependent (ZMod 2) (fun x : S ↦ v x) :=
        (vectorMatroid_indep_iff.mp hind).2
      let _ : Fintype S := hSfin.fintype
      have h0 : ∑ x : S, (1 : ZMod 2) • v x = 0 := by
        simp only [one_smul]
        rw [← hsum]
        exact Finset.sum_bij (fun (x : S) _ ↦ (x : α))
          (fun x _ ↦ hSfin.mem_toFinset.mpr x.property) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun a ha ↦ ⟨⟨a, hSfin.mem_toFinset.mp ha⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
      exact one_ne_zero (linearIndependent_iff'.mp hli Finset.univ (fun _ ↦ 1) h0
        ⟨e₀, he₀S⟩ (Finset.mem_univ _))
    obtain ⟨C, hCS, hC⟩ := (dep_iff.mpr ⟨hnot_ind, hSE⟩).exists_isCircuit_subset
    have hCfin : C.Finite := hSfin.subset hCS
    have hsumC : ∑ x ∈ hCfin.toFinset, v x = 0 := sum_circuit_eq_zero_zmod_two hC hCfin
    let S' := S \ C
    have hS'fin : S'.Finite := hSfin.sdiff
    have hsum_split : ∑ x ∈ hS'fin.toFinset, v x + ∑ x ∈ hCfin.toFinset, v x =
        ∑ x ∈ hSfin.toFinset, v x := by
      have hdisj : Disjoint hS'fin.toFinset hCfin.toFinset :=
        Finset.disjoint_left.mpr fun x hxS' hxC ↦
          (hS'fin.mem_toFinset.mp hxS').2 (hCfin.mem_toFinset.mp hxC)
      rw [← Finset.sum_union hdisj]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext x
      simp only [Finset.mem_union, Set.Finite.mem_toFinset, S', mem_sdiff]
      exact ⟨fun h ↦ h.elim (fun h' ↦ h'.1) (fun hxC ↦ hCS hxC),
        fun hxS ↦ (em (x ∈ C)).symm.imp (fun hnot ↦ ⟨hxS, hnot⟩) id⟩
    have hsumS' : ∑ x ∈ hS'fin.toFinset, v x = 0 := by
      rw [hsumC, add_zero] at hsum_split
      exact hsum_split.trans hsum
    have hlt : S'.ncard < n := by
      rw [← hcard]
      obtain ⟨c₀, hc₀C⟩ := hC.nonempty
      exact ncard_lt_ncard (ssubset_iff_subset_ne.mpr
        ⟨sdiff_subset, fun hEq ↦ (hEq ▸ hCS hc₀C).2 hc₀C⟩) hSfin
    obtain ⟨𝒜', h𝒜'fin, h𝒜'circ, h𝒜'disj, h𝒜'union⟩ :=
      ih S'.ncard hlt S' (sdiff_subset.trans hSE) hS'fin rfl hsumS'
    refine ⟨insert C 𝒜', h𝒜'fin.insert C, ?_, ?_, ?_⟩
    · rintro D (rfl | hD)
      · exact hC
      · exact h𝒜'circ D hD
    · refine h𝒜'disj.insert fun D hD _ ↦ ?_
      exact disjoint_sdiff_right.mono_right ((subset_sUnion_of_mem hD).trans_eq h𝒜'union)
    · rw [sUnion_insert, h𝒜'union, union_sdiff_cancel hCS]

/-- **Binary Symmetric-Difference Circuit Decomposition**: in any binary matroid `M`, the
symmetric difference `symmDiff C₁ C₂` of two circuits is a finite disjoint union of circuits of
`M`. -/
public theorem IsBinary.exists_disjoint_isCircuit_union_eq_symmDiff {M : Matroid α}
    (hM : M.IsBinary) {C₁ C₂ : Set α} (hC₁ : M.IsCircuit C₁) (hC₂ : M.IsCircuit C₂) :
    ∃ 𝒜 : Set (Set α), 𝒜.Finite ∧ (∀ C ∈ 𝒜, M.IsCircuit C) ∧
      𝒜.PairwiseDisjoint id ∧ ⋃₀ 𝒜 = symmDiff C₁ C₂ := by
  classical
  obtain ⟨v, hv⟩ := (isRepresentableOver_def (ZMod 2) M).mp (isBinary_iff.mp hM)
  let E : Set α := M.E
  have hvE : M = vectorMatroid (ZMod 2) v E := hv
  rw [hvE] at hC₁ hC₂ ⊢
  have hC₁fin : C₁.Finite := hC₁.finite
  have hC₂fin : C₂.Finite := hC₂.finite
  have hSfin : (symmDiff C₁ C₂).Finite := hC₁fin.sdiff.union hC₂fin.sdiff
  have hSE : symmDiff C₁ C₂ ⊆ (vectorMatroid (ZMod 2) v E).E :=
    union_subset (sdiff_subset.trans hC₁.subset_ground) (sdiff_subset.trans hC₂.subset_ground)
  have hsum₁ : ∑ x ∈ hC₁fin.toFinset, v x = 0 := sum_circuit_eq_zero_zmod_two hC₁ hC₁fin
  have hsum₂ : ∑ x ∈ hC₂fin.toFinset, v x = 0 := sum_circuit_eq_zero_zmod_two hC₂ hC₂fin
  have hadd_self (u : E →₀ ZMod 2) : u + u = 0 := by
    ext x
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_zero, Pi.zero_apply]
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    have hmul := congr_arg (· * u x) h2
    simpa [add_mul] using hmul
  have hfin12 : (C₁ \ C₂).Finite := hC₁fin.sdiff
  have hfin21 : (C₂ \ C₁).Finite := hC₂fin.sdiff
  have hfinI : (C₁ ∩ C₂).Finite := hC₁fin.subset inter_subset_left
  have hsplit₁ : ∑ x ∈ hC₁fin.toFinset, v x =
      ∑ x ∈ hfin12.toFinset, v x + ∑ x ∈ hfinI.toFinset, v x := by
    have hdisj : Disjoint hfin12.toFinset hfinI.toFinset :=
      Finset.disjoint_left.mpr fun x h1 h2 ↦
        (hfin12.mem_toFinset.mp h1).2 (hfinI.mem_toFinset.mp h2).2
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext x
    simp only [Finset.mem_union, Set.Finite.mem_toFinset, mem_sdiff, mem_inter_iff]
    tauto
  have hsplit₂ : ∑ x ∈ hC₂fin.toFinset, v x =
      ∑ x ∈ hfin21.toFinset, v x + ∑ x ∈ hfinI.toFinset, v x := by
    have hdisj : Disjoint hfin21.toFinset hfinI.toFinset :=
      Finset.disjoint_left.mpr fun x h1 h2 ↦
        (hfin21.mem_toFinset.mp h1).2 (hfinI.mem_toFinset.mp h2).1
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext x
    simp only [Finset.mem_union, Set.Finite.mem_toFinset, mem_sdiff, mem_inter_iff]
    tauto
  have hsplitS : ∑ x ∈ hSfin.toFinset, v x =
      ∑ x ∈ hfin12.toFinset, v x + ∑ x ∈ hfin21.toFinset, v x := by
    have hdisj : Disjoint hfin12.toFinset hfin21.toFinset :=
      Finset.disjoint_left.mpr fun x h1 h2 ↦
        (hfin12.mem_toFinset.mp h1).2 (hfin21.mem_toFinset.mp h2).1
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext x
    simp only [Finset.mem_union, Set.Finite.mem_toFinset, symmDiff_def, mem_union, mem_sdiff]
  have hsumS : ∑ x ∈ hSfin.toFinset, v x = 0 := by
    have htot : (∑ x ∈ hC₁fin.toFinset, v x) + (∑ x ∈ hC₂fin.toFinset, v x) = 0 := by
      rw [hsum₁, hsum₂, add_zero]
    rw [hsplit₁, hsplit₂] at htot
    calc
      ∑ x ∈ hSfin.toFinset, v x
          = (∑ x ∈ hfin12.toFinset, v x + ∑ x ∈ hfin21.toFinset, v x) +
              (∑ x ∈ hfinI.toFinset, v x + ∑ x ∈ hfinI.toFinset, v x) := by
            rw [hsplitS, hadd_self, add_zero]
      _ = (∑ x ∈ hfin12.toFinset, v x + ∑ x ∈ hfinI.toFinset, v x) +
            (∑ x ∈ hfin21.toFinset, v x + ∑ x ∈ hfinI.toFinset, v x) :=
            add_add_add_comm _ _ _ _
      _ = 0 := htot
  exact exists_disjoint_isCircuit_union_of_sum_eq_zero (symmDiff C₁ C₂).ncard (symmDiff C₁ C₂)
    hSE hSfin rfl hsumS

/-! ### 4. Uniform-Matroid Examples (`unif 2 3` and `unif 2 4`) -/

/-- The triangle matroid `unif 2 3` ($U_{2,3}$) is binary: every circuit is `Set.univ` and every
cocircuit has cardinality `2`, so every circuit–cocircuit intersection has size `2`. -/
public theorem isBinary_unif_two_three : (unif 2 3).IsBinary := by
  rw [isBinary_iff_forall_isCircuit_isCocircuit_even_of_finitary]
  intro C D hC hD
  have hC_card : C.encard = 3 := unif_isCircuit_iff.mp hC
  have hC_univ : C = univ := by
    have hlt : ¬ C ⊂ (univ : Set (Fin 3)) := fun hss ↦ by
      have hcard_lt : C.encard < (univ : Set (Fin 3)).encard :=
        (Set.toFinite C).encard_lt_encard hss
      rw [hC_card, encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hcard_lt
      exact lt_irrefl _ hcard_lt
    exact (subset_univ C).eq_of_not_ssubset hlt
  have hD_card : D.encard = 2 := by
    rw [isCocircuit_def, unif_dual_eq (by omega)] at hD
    exact unif_isCircuit_iff.mp hD
  rw [hC_univ, univ_inter, ncard_def, hD_card]
  exact ⟨1, rfl⟩

/-- The uniform matroid `unif 2 3` ($U_{2,3}$) is binary while `unif 2 4` ($U_{2,4}$) is not. -/
public theorem exists_isBinary_and_not_isBinary_unif :
    (unif 2 3).IsBinary ∧ ¬ (unif 2 4).IsBinary :=
  ⟨isBinary_unif_two_three, not_isBinary_unif_two_four⟩

end FinitaryBinary

end Matroid
