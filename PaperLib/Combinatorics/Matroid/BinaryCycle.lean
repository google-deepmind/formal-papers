/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.GraphicSum

import Mathlib.Tactic.TautoSet
import TauCeti.Data.Finset.Basic
import TauCeti.Data.ZMod.Two

/-!
# Matroid Cycles, Binary Cycle Indicators, and Binary Cycle Algebra

This module develops indexed finite symmetric differences (`Set.finsetSymmDiff`), matroid cycles
(`Matroid.IsCycle`) defined as unions of pairwise disjoint families of circuits, binary
indicator vectors (`Matroid.cycleIndicator`), the exact characterization of cycles in finite binary
matroids via `Matroid.binaryCycleSpace` (`Matroid.isCycle_iff_mem_binaryCycleSpace`), binary cycle
closure and minor permanence, non-circuit cycle splitting, two-circuit restriction classification,
and sharpness witnesses in $U_{2,4}$ (`Matroid.not_isCycle_symmDiff_unif_two_four`), $U_{1,3}$
(`Matroid.isCycle_symmDiff_unif_one_three`), and an infinite finitary matroid
(`Matroid.exists_finitary_isCycle_infinite`).

## Main declarations

- Indexed finite symmetric difference: `Set.finsetSymmDiff`, `Set.finsetSymmDiff_def`,
  `Set.mem_finsetSymmDiff_iff`, `Set.finsetSymmDiff_empty`, `Set.finsetSymmDiff_singleton`,
  `Set.finsetSymmDiff_union_disjoint`, `Set.finsetSymmDiff_insert`, `Set.finsetSymmDiff_symmDiff`,
  `Set.finsetSymmDiff_inter_right`, `Set.finsetSymmDiff_sdiff_right`,
  `Set.finsetSymmDiff_subset_biUnion`, `Set.finsetSymmDiff_id_of_pairwiseDisjoint`.
- Matroid cycles and indicators: `Matroid.IsCycle`, `Matroid.isCycle_def`, `Matroid.isCycle_iff`,
  `Matroid.empty_isCycle`, `Matroid.IsCircuit.isCycle`, `Matroid.IsCycle.subset_ground`,
  `Matroid.IsCycle.finite`, `Matroid.cycleIndicator`, `Matroid.cycleIndicator_def`,
  `Matroid.cycleIndicator_apply`, `Matroid.cycleIndicator_empty`, `Matroid.cycleIndicator_symmDiff`,
  `Matroid.cycleIndicator_finsetSymmDiff`, `Matroid.cycleIndicator_sUnion_pairwiseDisjoint`.
- Binary cycle-space characterization & algebra:
  `Matroid.IsCircuit.cycleIndicator_mem_binaryCycleSpace`,
  `Matroid.isCycle_iff_mem_binaryCycleSpace`, `Matroid.IsCycle.symmDiff`,
  `Matroid.IsCycle.finsetSymmDiff`, `Matroid.IsCycle.contract_sdiff`, `Matroid.IsCycle.delete`,
  `Matroid.IsCycle.exists_disjoint_isCycle_of_not_isCircuit`,
  `Matroid.IsCycle.exists_disjoint_symmDiff_of_not_isCircuit`,
  `Matroid.isCycle_subset_two_disjoint_circuits_iff`.
- Sharpness & positive witnesses: `Matroid.not_isCycle_symmDiff_unif_two_four`,
  `Matroid.isBinary_unif_one_three`, `Matroid.isCycle_symmDiff_unif_one_three`,
  `Matroid.exists_finitary_isCycle_infinite`.

## References

* Sean McGuinness, *Skew circuits and circumference in a binary matroid*, arXiv:2406.13861
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Set

/-! ### 1. Indexed Finite Symmetric Differences -/

section FinsetSymmDiff

variable {ι α : Type*}

/-- The indexed symmetric difference of a `Finset`-indexed family `f : ι → Set α`, consisting of
all elements `x : α` belonging to `f i` for an odd number of indices `i ∈ s`. -/
noncomputable def finsetSymmDiff (s : Finset ι) (f : ι → Set α) : Set α :=
  {x : α | Odd (by classical exact (s.filter fun i ↦ x ∈ f i).card : ℕ)}

/-- Unfolded set-comprehension definition of `Set.finsetSymmDiff`. -/
theorem finsetSymmDiff_def (s : Finset ι) (f : ι → Set α) :
    finsetSymmDiff s f =
      {x : α | Odd (by classical exact (s.filter fun i ↦ x ∈ f i).card : ℕ)} :=
  rfl

/-- Membership characterization for `Set.finsetSymmDiff`. -/
@[simp]
theorem mem_finsetSymmDiff_iff (s : Finset ι) (f : ι → Set α) (x : α) :
    x ∈ finsetSymmDiff s f ↔
      Odd (by classical exact (s.filter fun i ↦ x ∈ f i).card : ℕ) :=
  Iff.rfl

/-- Membership characterization for `Set.finsetSymmDiff` using an explicit `DecidablePred`. -/
theorem mem_finsetSymmDiff_iff_of_decidable (s : Finset ι) (f : ι → Set α) (x : α)
    [DecidablePred fun i ↦ x ∈ f i] :
    x ∈ finsetSymmDiff s f ↔ Odd (s.filter fun i ↦ x ∈ f i).card := by
  rw [mem_finsetSymmDiff_iff]
  exact iff_of_eq <| congr_arg (fun d : DecidablePred (fun i ↦ x ∈ f i) ↦
    Odd (@Finset.filter ι (fun i ↦ x ∈ f i) d s).card) (Subsingleton.elim _ _)

/-- The indexed symmetric difference over the empty `Finset` is `∅`. -/
@[simp]
theorem finsetSymmDiff_empty (f : ι → Set α) : finsetSymmDiff (∅ : Finset ι) f = ∅ := by
  ext x
  simp

/-- The indexed symmetric difference over a singleton `{i}` equals `f i`. -/
@[simp]
theorem finsetSymmDiff_singleton (i : ι) (f : ι → Set α) :
    finsetSymmDiff ({i} : Finset ι) f = f i := by
  classical
  ext x
  rw [mem_finsetSymmDiff_iff_of_decidable]
  by_cases hx : x ∈ f i
  · have hfilt : ({i} : Finset ι).filter (fun j ↦ x ∈ f j) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨And.left, fun h ↦ ⟨h, h ▸ hx⟩⟩
    simpa [hfilt] using hx
  · have hfilt : ({i} : Finset ι).filter (fun j ↦ x ∈ f j) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl
      exact hx
    simpa [hfilt] using hx

/-- Indexed finite symmetric difference distributes over symmetric difference of index `Finset`s. -/
theorem finsetSymmDiff_symmDiff [DecidableEq ι] (s t : Finset ι) (f : ι → Set α) :
    finsetSymmDiff (symmDiff s t) f = symmDiff (finsetSymmDiff s f) (finsetSymmDiff t f) := by
  classical
  ext x
  simp only [mem_finsetSymmDiff_iff_of_decidable, mem_symmDiff]
  have hfilt : (symmDiff s t).filter (fun i ↦ x ∈ f i) =
      symmDiff (s.filter fun i ↦ x ∈ f i) (t.filter fun i ↦ x ∈ f i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_symmDiff]
    tauto
  have hcard := Finset.card_symmDiff_add_two_mul_card_inter
    (s.filter fun i ↦ x ∈ f i) (t.filter fun i ↦ x ∈ f i)
  rw [← hfilt] at hcard
  simp only [Nat.odd_iff]
  omega

/-- Indexed finite symmetric difference turns a disjoint `Finset` union into set symmetric
difference. -/
theorem finsetSymmDiff_union_disjoint [DecidableEq ι] {s t : Finset ι} (hdisj : Disjoint s t)
    (f : ι → Set α) :
    finsetSymmDiff (s ∪ t) f = symmDiff (finsetSymmDiff s f) (finsetSymmDiff t f) := by
  rw [← hdisj.symmDiff_eq_sup, finsetSymmDiff_symmDiff]

/-- Inserting a fresh index `i ∉ s` takes the symmetric difference with `f i`. -/
theorem finsetSymmDiff_insert [DecidableEq ι] {i : ι} {s : Finset ι} (hi : i ∉ s) (f : ι → Set α) :
    finsetSymmDiff (insert i s) f = symmDiff (f i) (finsetSymmDiff s f) := by
  rw [← Finset.singleton_union,
    finsetSymmDiff_union_disjoint (Finset.disjoint_singleton_left.mpr hi),
    finsetSymmDiff_singleton]

/-- Intersecting `finsetSymmDiff s f` on the right with `T` distributes into each `f i ∩ T`. -/
theorem finsetSymmDiff_inter_right (s : Finset ι) (f : ι → Set α) (T : Set α) :
    finsetSymmDiff s f ∩ T = finsetSymmDiff s fun i ↦ f i ∩ T := by
  classical
  ext x
  simp only [mem_inter_iff, mem_finsetSymmDiff_iff_of_decidable]
  by_cases hxT : x ∈ T
  · simp [hxT]
  · simp [hxT]

/-- Subtracting `T` on the right from `finsetSymmDiff s f` distributes into each `f i \ T`. -/
theorem finsetSymmDiff_sdiff_right (s : Finset ι) (f : ι → Set α) (T : Set α) :
    finsetSymmDiff s f \ T = finsetSymmDiff s fun i ↦ f i \ T := by
  simpa only [sdiff_eq, mem_compl_iff] using finsetSymmDiff_inter_right s f Tᶜ

/-- Every element of `finsetSymmDiff s f` belongs to the indexed union `⋃ i ∈ s, f i`. -/
theorem finsetSymmDiff_subset_biUnion (s : Finset ι) (f : ι → Set α) :
    finsetSymmDiff s f ⊆ ⋃ i ∈ s, f i := by
  classical
  intro x hx
  rw [mem_finsetSymmDiff_iff_of_decidable] at hx
  have hne : (s.filter fun i ↦ x ∈ f i).Nonempty := Finset.card_pos.mp hx.pos
  obtain ⟨i, hi⟩ := hne
  rw [Finset.mem_filter] at hi
  exact mem_biUnion hi.1 hi.2

/-- On a pairwise disjoint `Finset` of sets `s`, `finsetSymmDiff s id` coincides with `⋃₀ s`. -/
theorem finsetSymmDiff_id_of_pairwiseDisjoint {s : Finset (Set α)}
    (hdisj : (s : Set (Set α)).PairwiseDisjoint id) :
    finsetSymmDiff s id = ⋃₀ (s : Set (Set α)) := by
  classical
  ext x
  rw [mem_finsetSymmDiff_iff_of_decidable, mem_sUnion]
  constructor
  · intro hx
    obtain ⟨K, hK⟩ := Finset.card_pos.mp hx.pos
    rw [Finset.mem_filter] at hK
    exact ⟨K, hK.1, hK.2⟩
  · rintro ⟨K, hKs, hxK⟩
    have hfilt : (s.filter fun L ↦ x ∈ L) = {K} := by
      ext L
      simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨hLs, hxL⟩ ↦ hdisj.elim_set hLs hKs x hxL hxK, ?_⟩
      rintro rfl
      exact ⟨hKs, hxK⟩
    simp [hfilt]

end FinsetSymmDiff

end Set

namespace Matroid

open Set

/-! ### 2. Matroid Cycles and Binary Cycle Indicators -/

section CycleAndIndicator

variable {α : Type*}

/-- A subset `C : Set α` is a *cycle* of a matroid `M` if it is the union of a pairwise disjoint
collection `𝒞` of circuits of `M`. -/
def IsCycle (M : Matroid α) (C : Set α) : Prop :=
  ∃ 𝒞 : Set (Set α), 𝒞.PairwiseDisjoint id ∧ (∀ K ∈ 𝒞, M.IsCircuit K) ∧ ⋃₀ 𝒞 = C

/-- Unfolded definition of `Matroid.IsCycle`. -/
theorem isCycle_def (M : Matroid α) (C : Set α) :
    M.IsCycle C =
      ∃ 𝒞 : Set (Set α), 𝒞.PairwiseDisjoint id ∧ (∀ K ∈ 𝒞, M.IsCircuit K) ∧ ⋃₀ 𝒞 = C :=
  rfl

/-- Logical characterization of `Matroid.IsCycle`. -/
@[grind =]
theorem isCycle_iff {M : Matroid α} {C : Set α} :
    M.IsCycle C ↔
      ∃ 𝒞 : Set (Set α), 𝒞.PairwiseDisjoint id ∧ (∀ K ∈ 𝒞, M.IsCircuit K) ∧ ⋃₀ 𝒞 = C :=
  Iff.rfl

/-- The empty set `∅` is a cycle in every matroid `M`. -/
@[simp]
theorem empty_isCycle (M : Matroid α) : M.IsCycle ∅ :=
  ⟨∅, pairwiseDisjoint_empty, fun _ h ↦ h.elim, sUnion_empty⟩

/-- Every circuit of `M` is a cycle of `M`. -/
theorem IsCircuit.isCycle {M : Matroid α} {C : Set α} (hC : M.IsCircuit C) : M.IsCycle C :=
  ⟨{C}, pairwiseDisjoint_singleton C id, fun _ hK ↦ (mem_singleton_iff.mp hK) ▸ hC,
    sUnion_singleton C⟩

/-- Every cycle of `M` is a subset of the ground set `M.E`. -/
theorem IsCycle.subset_ground {M : Matroid α} {C : Set α} (hC : M.IsCycle C) : C ⊆ M.E := by
  obtain ⟨𝒞, _, hcirc, rfl⟩ := hC
  exact sUnion_subset fun K hK ↦ (hcirc K hK).subset_ground

/-- Every cycle of a finite matroid `M` is finite. -/
theorem IsCycle.finite {M : Matroid α} [M.Finite] {C : Set α} (hC : M.IsCycle C) : C.Finite :=
  M.ground_finite.subset hC.subset_ground

/-- The `ZMod 2`-valued indicator vector of a subset `C : Set α` on `E : Set α`. -/
noncomputable def cycleIndicator (E C : Set α) : E → ZMod 2 :=
  fun e ↦ by classical exact if (e : α) ∈ C then 1 else 0

/-- Unfolded function-literal definition of `Matroid.cycleIndicator`. -/
theorem cycleIndicator_def (E C : Set α) :
    cycleIndicator E C = fun e : E ↦ by classical exact if (e : α) ∈ C then 1 else 0 :=
  rfl

/-- Coordinatewise evaluation of `Matroid.cycleIndicator`. -/
@[simp]
theorem cycleIndicator_apply (E C : Set α) (e : E) :
    cycleIndicator E C e = by classical exact if (e : α) ∈ C then 1 else 0 :=
  rfl

private lemma cycleIndicator_apply_of_decidable (E C : Set α) (e : E) [Decidable ((e : α) ∈ C)] :
    cycleIndicator E C e = if (e : α) ∈ C then 1 else 0 := by
  rw [cycleIndicator_apply]
  congr 1

/-- The cycle indicator of the empty set is `0`. -/
@[simp]
theorem cycleIndicator_empty (E : Set α) : cycleIndicator E ∅ = 0 := by
  ext e
  simp

/-- Symmetric difference corresponds to addition of `ZMod 2` cycle indicators. -/
theorem cycleIndicator_symmDiff (E C₁ C₂ : Set α) :
    cycleIndicator E (symmDiff C₁ C₂) = cycleIndicator E C₁ + cycleIndicator E C₂ := by
  classical
  ext e
  simp only [cycleIndicator_apply_of_decidable, Pi.add_apply, mem_symmDiff]
  by_cases h1 : (e : α) ∈ C₁ <;> by_cases h2 : (e : α) ∈ C₂
  · simp only [h1, ↓reduceIte, h2, not_true_eq_false, and_false, or_self]
    decide
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- Indexed finite symmetric difference corresponds to finite sums of `ZMod 2` cycle indicators. -/
theorem cycleIndicator_finsetSymmDiff {ι : Type*} (E : Set α) (s : Finset ι) (f : ι → Set α) :
    cycleIndicator E (Set.finsetSymmDiff s f) = ∑ i ∈ s, cycleIndicator E (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [finsetSymmDiff_insert hi, cycleIndicator_symmDiff, Finset.sum_insert hi, ih]

/-- For a finite pairwise disjoint family `𝒞` of sets, the cycle indicator of `⋃₀ 𝒞` equals the
sum of the cycle indicators of the members of `𝒞`. -/
theorem cycleIndicator_sUnion_pairwiseDisjoint (E : Set α) {𝒞 : Set (Set α)}
    (h𝒞fin : 𝒞.Finite) (hdisj : 𝒞.PairwiseDisjoint id) :
    cycleIndicator E (⋃₀ 𝒞) = ∑ K ∈ h𝒞fin.toFinset, cycleIndicator E K := by
  have hdisj' : (h𝒞fin.toFinset : Set (Set α)).PairwiseDisjoint id := by
    simpa only [Finite.coe_toFinset] using hdisj
  have hUnion : ⋃₀ 𝒞 = finsetSymmDiff h𝒞fin.toFinset id := by
    rw [finsetSymmDiff_id_of_pairwiseDisjoint hdisj', Finite.coe_toFinset]
  rw [hUnion, cycleIndicator_finsetSymmDiff]
  rfl

end CycleAndIndicator

/-! ### 3. Characterization of Cycles in Finite Binary Matroids and Binary Cycle Algebra -/

section BinaryCycleSpace

variable {α : Type*}

/-- The binary cycle indicator of any circuit in a finite binary matroid belongs to
`M.binaryCycleSpace`. -/
theorem IsCircuit.cycleIndicator_mem_binaryCycleSpace {M : Matroid α} [M.Finite]
    (hbin : M.IsBinary) {K : Set α} (hK : M.IsCircuit K) :
    cycleIndicator M.E K ∈ M.binaryCycleSpace := by
  classical
  have : Finite M.E := M.ground_finite.to_subtype
  have hdep : ¬ (ofBinaryCycleSpace M.E M.binaryCycleSpace).Indep K := by
    rw [ofBinaryCycleSpace_binaryCycleSpace_eq hbin]
    exact hK.not_indep
  rw [ofBinaryCycleSpace_indep_iff] at hdep
  push Not at hdep
  obtain ⟨t, ht_mem, htsupp, ht_ne⟩ := hdep hK.subset_ground
  have ht_eq : t = cycleIndicator M.E K := by
    ext e
    rw [cycleIndicator_apply_of_decidable]
    by_cases heK : (e : α) ∈ K
    · have hne : t e ≠ 0 := fun h0 ↦ ht_ne <| by
        have hind : (ofBinaryCycleSpace M.E M.binaryCycleSpace).Indep (K \ {(e : α)}) := by
          rw [ofBinaryCycleSpace_binaryCycleSpace_eq hbin]
          exact hK.sdiff_singleton_indep heK
        exact (ofBinaryCycleSpace_indep_iff.mp hind).2 t ht_mem fun x hx ↦
          ⟨htsupp x hx, fun hxe ↦ hx (by rwa [show x = e from Subtype.ext hxe])⟩
      simp [heK, ZMod.ne_zero_iff_eq_one.mp hne]
    · have h0 : t e = 0 := by_contra fun hne ↦ heK (htsupp e hne)
      simp [heK, h0]
  exact ht_eq ▸ ht_mem

/-- **Binary Cycle Characterization**: in a finite binary matroid `M`, a set `C` is a cycle of `M`
if and only if `C ⊆ M.E` and `cycleIndicator M.E C ∈ M.binaryCycleSpace`. -/
theorem isCycle_iff_mem_binaryCycleSpace {M : Matroid α} [M.Finite] (hbin : M.IsBinary)
    {C : Set α} :
    M.IsCycle C ↔ C ⊆ M.E ∧ cycleIndicator M.E C ∈ M.binaryCycleSpace := by
  classical
  have : Finite M.E := M.ground_finite.to_subtype
  constructor
  · rintro ⟨𝒞, hdisj, hcirc, rfl⟩
    refine ⟨sUnion_subset fun K hK ↦ (hcirc K hK).subset_ground, ?_⟩
    have h𝒞fin : 𝒞.Finite :=
      M.ground_finite.powerset.subset fun K hK ↦ (hcirc K hK).subset_ground
    rw [cycleIndicator_sUnion_pairwiseDisjoint M.E h𝒞fin hdisj]
    exact Submodule.sum_mem _ fun K hK ↦
      (hcirc K (h𝒞fin.mem_toFinset.mp hK)).cycleIndicator_mem_binaryCycleSpace hbin
  · rintro ⟨hCE, hmem⟩
    suffices hstrong : ∀ n : ℕ, ∀ C : Set α, C ⊆ M.E →
        cycleIndicator M.E C ∈ M.binaryCycleSpace → C.ncard = n → M.IsCycle C from
      hstrong C.ncard C hCE hmem rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro C hCE hmem hcard
      rcases C.eq_empty_or_nonempty with rfl | hCne
      · exact empty_isCycle M
      · obtain ⟨x₀, hx₀C⟩ := hCne
        have hnz : cycleIndicator M.E C ≠ 0 := fun h0 ↦ by
          have hx0 := congr_fun h0 ⟨x₀, hCE hx₀C⟩
          simp [hx₀C] at hx0
        have hdep : M.Dep C := by
          rw [dep_iff, and_iff_left hCE, ← ofBinaryCycleSpace_binaryCycleSpace_eq hbin,
            ofBinaryCycleSpace_indep_iff]
          rintro ⟨_, hzero⟩
          refine hnz (hzero (cycleIndicator M.E C) hmem fun e he ↦ ?_)
          by_contra hnC
          rw [cycleIndicator_apply_of_decidable] at he
          simp [hnC] at he
        obtain ⟨K, hKC, hK⟩ := hdep.exists_isCircuit_subset
        have hsd_sub : C \ K ⊆ M.E := sdiff_subset.trans hCE
        have hsd_eq : symmDiff C K = C \ K := by tauto_set
        have hsd_mem : cycleIndicator M.E (C \ K) ∈ M.binaryCycleSpace := by
          rw [← hsd_eq, cycleIndicator_symmDiff]
          exact M.binaryCycleSpace.add_mem hmem (hK.cycleIndicator_mem_binaryCycleSpace hbin)
        have hKpos : 0 < K.ncard := (ncard_pos (M.ground_finite.subset hK.subset_ground)).mpr
          hK.nonempty
        have hcard_sd : (C \ K).ncard + K.ncard = C.ncard :=
          ncard_sdiff_add_ncard_of_subset hKC (M.ground_finite.subset hCE)
        have hlt : (C \ K).ncard < n := by omega
        obtain ⟨𝒞', hdisj', hcirc', hUnion'⟩ := ih (C \ K).ncard hlt (C \ K) hsd_sub hsd_mem rfl
        refine ⟨insert K 𝒞', ?_, ?_, ?_⟩
        · exact hdisj'.insert fun J hJ _ ↦
            disjoint_sdiff_right.mono_right (hUnion' ▸ subset_sUnion_of_mem hJ)
        · rintro J (rfl | hJ)
          · exact hK
          · exact hcirc' J hJ
        · rw [sUnion_insert, hUnion', union_sdiff_cancel hKC]

/-- In a finite binary matroid, the symmetric difference of two cycles is a cycle. -/
theorem IsCycle.symmDiff {M : Matroid α} [M.Finite] {C₁ C₂ : Set α} (hC₁ : M.IsCycle C₁)
    (hC₂ : M.IsCycle C₂) (hbin : M.IsBinary) : M.IsCycle (symmDiff C₁ C₂) := by
  rw [isCycle_iff_mem_binaryCycleSpace hbin] at hC₁ hC₂ ⊢
  refine ⟨symmDiff_subset_union.trans (union_subset hC₁.1 hC₂.1), ?_⟩
  rw [cycleIndicator_symmDiff]
  exact M.binaryCycleSpace.add_mem hC₁.2 hC₂.2

/-- In a finite binary matroid, any `Finset`-indexed symmetric difference of cycles is a cycle. -/
theorem IsCycle.finsetSymmDiff {ι : Type*} {M : Matroid α} [M.Finite] (hbin : M.IsBinary)
    {s : Finset ι} {f : ι → Set α} (hf : ∀ i ∈ s, M.IsCycle (f i)) :
    M.IsCycle (Set.finsetSymmDiff s f) := by
  rw [isCycle_iff_mem_binaryCycleSpace hbin]
  refine ⟨(finsetSymmDiff_subset_biUnion s f).trans (iUnion₂_subset fun i hi ↦
    (hf i hi).subset_ground), ?_⟩
  rw [cycleIndicator_finsetSymmDiff]
  exact Submodule.sum_mem _ fun i hi ↦ ((isCycle_iff_mem_binaryCycleSpace hbin).mp (hf i hi)).2

/-- In a finite binary matroid `M`, contracting any set `X` maps every cycle `C` of `M` to a
cycle `C \ X` of `M ／ X`. -/
theorem IsCycle.contract_sdiff {M : Matroid α} [M.Finite] {C : Set α} (hC : M.IsCycle C)
    (hbin : M.IsBinary) (X : Set α) : (M ／ X).IsCycle (C \ X) := by
  have hfinX : (M ／ X).Finite := ⟨M.ground_finite.sdiff⟩
  have hbinX : (M ／ X).IsBinary := isBinary_iff.mpr ((isBinary_iff.mp hbin).contract X)
  rw [isCycle_iff_mem_binaryCycleSpace hbinX]
  refine ⟨by rw [contract_ground]; exact sdiff_subset_sdiff_left hC.subset_ground, ?_⟩
  rw [mem_contract_binaryCycleSpace_iff hbin X]
  refine ⟨cycleIndicator M.E C, ((isCycle_iff_mem_binaryCycleSpace hbin).mp hC).2, fun e ↦ ?_⟩
  classical
  have heX : (e : α) ∉ X := e.property.2
  rw [cycleIndicator_apply_of_decidable, cycleIndicator_apply_of_decidable]
  by_cases heC : (e : α) ∈ C
  · simp [heC, heX]
  · simp [heC]

/-- In a finite binary matroid `M`, deleting any set `D` disjoint from a cycle `C` preserves the
cycle `C` in `M ＼ D`. -/
theorem IsCycle.delete {M : Matroid α} [M.Finite] {C : Set α} (hC : M.IsCycle C)
    (hbin : M.IsBinary) {D : Set α} (hdisj : Disjoint C D) : (M ＼ D).IsCycle C := by
  have hfinD : (M ＼ D).Finite := ⟨M.ground_finite.sdiff⟩
  have hbinD : (M ＼ D).IsBinary := isBinary_iff.mpr ((isBinary_iff.mp hbin).delete D)
  rw [isCycle_iff_mem_binaryCycleSpace hbinD]
  refine ⟨by rw [delete_ground]; exact subset_sdiff.mpr ⟨hC.subset_ground, hdisj⟩, ?_⟩
  rw [mem_delete_binaryCycleSpace_iff hbin D]
  have heq :
      (fun e : M.E ↦ by
        classical
        exact if h : e.val ∈ (M ＼ D).E then cycleIndicator (M ＼ D).E C ⟨e.val, h⟩ else 0) =
      cycleIndicator M.E C := by
    classical
    ext e
    rw [cycleIndicator_apply_of_decidable]
    by_cases h : e.val ∈ (M ＼ D).E
    · simp only [h, ↓reduceDIte, cycleIndicator_apply_of_decidable]
    · have heD : e.val ∈ D := by
        rw [delete_ground] at h
        exact by_contra fun hnD ↦ h ⟨e.property, hnD⟩
      have heC : (e : α) ∉ C := disjoint_right.mp hdisj heD
      simp [heC]
  rw [heq]
  exact ((isCycle_iff_mem_binaryCycleSpace hbin).mp hC).2

/-- Every nonempty cycle `C` of a matroid `M` that is not a circuit decomposes into two nonempty
disjoint cycles `G₁` and `G₂` with `G₁ ∪ G₂ = C`. -/
theorem IsCycle.exists_disjoint_isCycle_of_not_isCircuit {M : Matroid α} {C : Set α}
    (hC : M.IsCycle C) (hne : C.Nonempty) (hnc : ¬ M.IsCircuit C) :
    ∃ G₁ G₂, M.IsCycle G₁ ∧ M.IsCycle G₂ ∧ G₁.Nonempty ∧ G₂.Nonempty ∧
      Disjoint G₁ G₂ ∧ G₁ ∪ G₂ = C := by
  obtain ⟨𝒞, hdisj, hcirc, rfl⟩ := hC
  obtain ⟨x, hx⟩ := hne
  rw [mem_sUnion] at hx
  obtain ⟨K, hK𝒞, hxK⟩ := hx
  have hK : M.IsCircuit K := hcirc K hK𝒞
  refine ⟨K, ⋃₀ (𝒞 \ {K}), hK.isCycle,
    ⟨𝒞 \ {K}, hdisj.subset sdiff_subset, fun J hJ ↦ hcirc J hJ.1, rfl⟩,
    hK.nonempty, ?_, ?_, ?_⟩
  · by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hUnion : ⋃₀ 𝒞 = K := by
      rw [← insert_eq_of_mem hK𝒞, ← insert_sdiff_singleton, sUnion_insert, hemp, union_empty]
    exact hnc (hUnion ▸ hK)
  · refine disjoint_sUnion_right.mpr fun J hJ ↦ ?_
    exact hdisj.disjoint_of_ne hK𝒞 hJ.1 (Ne.symm hJ.2)
  · rw [← sUnion_insert, insert_sdiff_singleton, insert_eq_of_mem hK𝒞]

/-- Companion form of `Matroid.IsCycle.exists_disjoint_isCycle_of_not_isCircuit` expressing the
decomposition via symmetric difference `symmDiff G₁ G₂ = C`. -/
theorem IsCycle.exists_disjoint_symmDiff_of_not_isCircuit {M : Matroid α} {C : Set α}
    (hC : M.IsCycle C) (hne : C.Nonempty) (hnc : ¬ M.IsCircuit C) :
    ∃ G₁ G₂, M.IsCycle G₁ ∧ M.IsCycle G₂ ∧ G₁.Nonempty ∧ G₂.Nonempty ∧
      Disjoint G₁ G₂ ∧ _root_.symmDiff G₁ G₂ = C := by
  obtain ⟨G₁, G₂, hG₁, hG₂, hne₁, hne₂, hdisj, hunion⟩ :=
    hC.exists_disjoint_isCycle_of_not_isCircuit hne hnc
  exact ⟨G₁, G₂, hG₁, hG₂, hne₁, hne₂, hdisj, hdisj.symmDiff_eq_sup.trans hunion⟩

/-- If `C₁` and `C₂` are disjoint circuits of `M` such that every circuit contained in `C₁ ∪ C₂`
equals `C₁` or `C₂`, then the cycles of `M` contained in `C₁ ∪ C₂` are precisely `∅`, `C₁`, `C₂`,
and `C₁ ∪ C₂`. -/
theorem isCycle_subset_two_disjoint_circuits_iff {M : Matroid α} {C₁ C₂ H : Set α}
    (hC₁ : M.IsCircuit C₁) (hC₂ : M.IsCircuit C₂) (hdisj : Disjoint C₁ C₂)
    (honly : ∀ K, M.IsCircuit K → K ⊆ C₁ ∪ C₂ → K = C₁ ∨ K = C₂) :
    M.IsCycle H ∧ H ⊆ C₁ ∪ C₂ ↔ H = ∅ ∨ H = C₁ ∨ H = C₂ ∨ H = C₁ ∪ C₂ := by
  constructor
  · rintro ⟨⟨𝒞, _, hcirc, rfl⟩, hsub⟩
    have h𝒞sub : 𝒞 ⊆ {C₁, C₂} := fun K hK ↦
      honly K (hcirc K hK) ((subset_sUnion_of_mem hK).trans hsub)
    by_cases h1 : C₁ ∈ 𝒞 <;> by_cases h2 : C₂ ∈ 𝒞
    · have h𝒞eq : 𝒞 = {C₁, C₂} := Subset.antisymm h𝒞sub (pair_subset h1 h2)
      rw [h𝒞eq, sUnion_pair]
      exact Or.inr (Or.inr (Or.inr rfl))
    · have h𝒞eq : 𝒞 = {C₁} := Subset.antisymm
        (fun K hK ↦ (h𝒞sub hK).elim id fun hK2 ↦ (h2 (hK2 ▸ hK)).elim)
        (singleton_subset_iff.mpr h1)
      rw [h𝒞eq, sUnion_singleton]
      exact Or.inr (Or.inl rfl)
    · have h𝒞eq : 𝒞 = {C₂} := Subset.antisymm
        (fun K hK ↦ (h𝒞sub hK).elim (fun hK1 ↦ (h1 (hK1 ▸ hK)).elim) id)
        (singleton_subset_iff.mpr h2)
      rw [h𝒞eq, sUnion_singleton]
      exact Or.inr (Or.inr (Or.inl rfl))
    · have h𝒞eq : 𝒞 = ∅ := eq_empty_of_forall_notMem fun K hK ↦
        (h𝒞sub hK).elim (fun hK1 ↦ h1 (hK1 ▸ hK)) (fun hK2 ↦ h2 (hK2 ▸ hK))
      rw [h𝒞eq, sUnion_empty]
      exact Or.inl rfl
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨empty_isCycle M, empty_subset _⟩
    · exact ⟨hC₁.isCycle, subset_union_left⟩
    · exact ⟨hC₂.isCycle, subset_union_right⟩
    · refine ⟨⟨{C₁, C₂}, ?_, ?_, sUnion_pair C₁ C₂⟩, Subset.rfl⟩
      · exact (pairwiseDisjoint_singleton C₂ id).insert fun _ h _ ↦
          (mem_singleton_iff.mp h) ▸ hdisj
      · rintro K (rfl | rfl) <;> assumption

end BinaryCycleSpace

/-! ### 4. Sharpness Counterexamples and Concrete Binary Witness -/

section Sharpness

/-- **Non-binary sharpness counterexample**: in the non-binary uniform matroid `unif 2 4`,
`{0, 1, 2}` and `{1, 2, 3}` are circuits whose symmetric difference `{0, 3}` is independent and
therefore not a cycle. -/
theorem not_isCycle_symmDiff_unif_two_four :
    (unif 2 4).IsCircuit ({0, 1, 2} : Set (Fin 4)) ∧
      (unif 2 4).IsCircuit ({1, 2, 3} : Set (Fin 4)) ∧
      symmDiff ({0, 1, 2} : Set (Fin 4)) {1, 2, 3} = {0, 3} ∧
      ¬ (unif 2 4).IsCycle (symmDiff ({0, 1, 2} : Set (Fin 4)) {1, 2, 3}) := by
  have hc1 : ({0, 1, 2} : Set (Fin 4)).encard = 3 := by
    rw [Set.encard_insert_of_notMem (by decide), Set.encard_insert_of_notMem (by decide),
      Set.encard_singleton]
    norm_num
  have hc2 : ({1, 2, 3} : Set (Fin 4)).encard = 3 := by
    rw [Set.encard_insert_of_notMem (by decide), Set.encard_insert_of_notMem (by decide),
      Set.encard_singleton]
    norm_num
  have hsd : symmDiff ({0, 1, 2} : Set (Fin 4)) {1, 2, 3} = {0, 3} := by
    ext x
    fin_cases x <;> simp [Set.mem_symmDiff]
  refine ⟨unif_isCircuit_iff.mpr hc1, unif_isCircuit_iff.mpr hc2, hsd, fun hcyc ↦ ?_⟩
  rw [hsd] at hcyc
  obtain ⟨𝒞, _, hcirc, hUnion⟩ := hcyc
  have h0 : (0 : Fin 4) ∈ ⋃₀ 𝒞 := hUnion ▸ Set.mem_insert 0 {3}
  obtain ⟨K, hK𝒞, h0K⟩ := Set.mem_sUnion.mp h0
  have hKind : (unif 2 4).Indep K := by
    refine ((unif_indep_iff (k := 2) (n := 4)).mpr ?_).subset
      (hUnion ▸ Set.subset_sUnion_of_mem hK𝒞)
    rw [Set.encard_pair (by decide)]
    norm_num
  exact (hcirc K hK𝒞).not_indep hKind

/-- The rank-`1` uniform matroid `unif 1 3` is binary (represented over `ZMod 2` by the all-ones
vector on `Fin 3`). -/
theorem isBinary_unif_one_three : (unif 1 3).IsBinary := by
  rw [isBinary_iff]
  refine IsRepresentableOver.of_vectorMatroid (v := fun _ : Fin 3 ↦ (1 : ZMod 2))
    (ext_indep rfl fun I _ ↦ ?_)
  rw [unif_ground, unif_indep_iff, vectorMatroid_indep_iff, and_iff_right (Set.subset_univ I),
    Nat.cast_one, Set.encard_le_one_iff]
  constructor
  · intro hI
    rw [linearIndependent_iff']
    intro s g hsum x hx
    have hcard : s.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
      Subtype.ext (hI a.val b.val a.property b.property)
    have hx_eq : s = {x} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy ↦
      Finset.card_le_one.mp hcard y hy x hx⟩
    rw [hx_eq, Finset.sum_singleton, smul_eq_mul, mul_one] at hsum
    exact hsum
  · intro hli a b ha hb
    by_contra hne
    let A : Finset I := {⟨a, ha⟩, ⟨b, hb⟩}
    have hAne : (⟨a, ha⟩ : I) ≠ ⟨b, hb⟩ := fun h ↦ hne (congr_arg Subtype.val h)
    have hsum : ∑ i ∈ A, (1 : ZMod 2) • (1 : ZMod 2) = 0 := by
      rw [Finset.sum_pair hAne]
      decide
    exact one_ne_zero (linearIndependent_iff'.mp hli A (fun _ ↦ 1) hsum ⟨a, ha⟩
      (Finset.mem_insert_self _ _))

/-- Positive binary cycle witness in `unif 1 3`: `{0, 1}` and `{1, 2}` are circuits whose
symmetric difference `{0, 2}` is a cycle of the finite binary matroid `unif 1 3`. -/
theorem isCycle_symmDiff_unif_one_three :
    (unif 1 3).IsBinary ∧
      (unif 1 3).IsCircuit ({0, 1} : Set (Fin 3)) ∧
      (unif 1 3).IsCircuit ({1, 2} : Set (Fin 3)) ∧
      symmDiff ({0, 1} : Set (Fin 3)) {1, 2} = {0, 2} ∧
      (unif 1 3).IsCycle (symmDiff ({0, 1} : Set (Fin 3)) {1, 2}) := by
  have hc1 : (unif 1 3).IsCircuit ({0, 1} : Set (Fin 3)) :=
    unif_isCircuit_iff.mpr (by rw [Set.encard_pair (by decide)]; norm_num)
  have hc2 : (unif 1 3).IsCircuit ({1, 2} : Set (Fin 3)) :=
    unif_isCircuit_iff.mpr (by rw [Set.encard_pair (by decide)]; norm_num)
  have hsd : symmDiff ({0, 1} : Set (Fin 3)) {1, 2} = {0, 2} := by
    ext x
    fin_cases x <;> simp [Set.mem_symmDiff]
  exact ⟨isBinary_unif_one_three, hc1, hc2, hsd,
    hc1.isCycle.symmDiff hc2.isCycle isBinary_unif_one_three⟩

/-- Sharpness witness for `Matroid.IsCycle.finite`: in an infinite finitary matroid (the loopy
matroid on `ℕ`), an arbitrary pairwise disjoint union of circuits (`Set.univ`) is an infinite
cycle, so `[M.Finite]` cannot be relaxed to `[M.Finitary]`. -/
theorem exists_finitary_isCycle_infinite :
    ∃ (M : Matroid ℕ) (C : Set ℕ), M.Finitary ∧ M.IsCycle C ∧ ¬ C.Finite := by
  let M : Matroid ℕ := uniqueBaseOn (∅ : Set ℕ) (Set.univ : Set ℕ)
  have hcirc : ∀ n : ℕ, M.IsCircuit ({n} : Set ℕ) := fun n ↦ by
    rw [isCircuit_iff_forall_ssubset, dep_iff, uniqueBaseOn_ground, uniqueBaseOn_indep_iff']
    refine ⟨⟨fun h ↦ by simpa using h (Set.mem_singleton n), Set.subset_univ _⟩, fun I hI ↦ ?_⟩
    rw [Set.ssubset_singleton_iff.mp hI]
    exact M.empty_indep
  refine ⟨M, Set.univ, uniqueBaseOn_finitary, ⟨Set.range (fun n : ℕ ↦ ({n} : Set ℕ)),
    pairwiseDisjoint_range_singleton, ?_, ?_⟩, Set.infinite_univ⟩
  · rintro _ ⟨n, rfl⟩
    exact hcirc n
  · ext n
    simp

end Sharpness

end Matroid
