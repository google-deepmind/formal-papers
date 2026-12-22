module

public import PaperLib.Combinatorics.InfiniteMatroid.WaveReduction

/-!
# Feasible Sets, Stabilizing Cones, and Countable Matroid Intersection

This module develops feasible and nice feasible common independent sets (`Matroid.IsFeasible`,
`Matroid.IsNiceFeasible`), pasting across contractions, nice feasibility of max-wave common bases,
augmenting-path nice extensions, fundamental-circuit extraction inside `I`-spanned circuits of
finitary matroids, stabilizing reachability cones (`Matroid.exchangeReachable`), and Attila Joó's
countable matroid intersection and independent-base wave theorems.

## Main declarations

- `Matroid.IsFeasible`, `Matroid.IsNiceFeasible`, `Matroid.IsFeasible.union_of_contract`,
  `Matroid.IsNiceFeasible.union_of_contract`, `Matroid.isNiceFeasible_of_isBase_maxWave`,
  `Matroid.IsNiceFeasible.exists_superset_symmDiff_isNiceFeasible`: feasible and nice feasible
  common independent sets, minor pasting, max-wave common bases, and augmenting-path extension.
- `Matroid.IsCircuit.exists_mem_fundCircuit_of_subset_closure`: fundamental-circuit extraction
  inside `I`-spanned circuits of a finitary matroid.
- `Matroid.exchangeReachable`, `Matroid.exchangeReachable_stabilize_step`,
  `Matroid.exchangeReachable_stabilize_of_le`,
  `Matroid.HasStrongWaveCondition.exists_isNiceFeasible_mem_closure`: stabilizing reachability
  cones and Joó's key spanning lemma.
- `Matroid.HasWaveCondition.exists_isBase_indep_of_countable_finitary`,
  `Matroid.HasIntersectionProperty.of_countable_finitary`,
  `Matroid.nashWilliamsFinitaryIntersectionConjectureFor_of_countable`,
  `Matroid.HasIntersectionProperty.of_countable_nearly`,
  `Matroid.exists_isBase_indep_iff_hasWaveCondition_of_countable_nearly`: countable finitary and
  nearly (co)finitary matroid intersection and independent-spanning theorems.

## References

* Attila Joó, *Proof of Nash-Williams' Intersection Conjecture for countable matroids*,
  arXiv:1912.13253 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Function

namespace Matroid

/-! ### 1. Feasible and Nice Feasible Common Independent Sets -/

section FeasibleSets

variable {α : Type*} {M N : Matroid α} {I : Set α}

/-- A set `I` is *feasible* for `(M, N)` if `M.E = N.E`, `I` is independent in both `M` and `N`,
and `(M ／ I).HasWaveCondition (N ／ I)` holds. -/
def IsFeasible (M N : Matroid α) (I : Set α) : Prop :=
  M.E = N.E ∧ M.Indep I ∧ N.Indep I ∧ (M ／ I).HasWaveCondition (N ／ I)

/-- Definitional characterization of `Matroid.IsFeasible`. -/
theorem isFeasible_def (M N : Matroid α) (I : Set α) :
    M.IsFeasible N I ↔ M.E = N.E ∧ M.Indep I ∧ N.Indep I ∧ (M ／ I).HasWaveCondition (N ／ I) :=
  Iff.rfl

/-- `M.IsFeasible N I` implies `M.E = N.E`. -/
theorem IsFeasible.ground_eq (h : M.IsFeasible N I) : M.E = N.E := h.1

/-- `M.IsFeasible N I` implies `M.Indep I`. -/
theorem IsFeasible.indep_left (h : M.IsFeasible N I) : M.Indep I := h.2.1

/-- `M.IsFeasible N I` implies `N.Indep I`. -/
theorem IsFeasible.indep_right (h : M.IsFeasible N I) : N.Indep I := h.2.2.1

/-- Every feasible set for `(M, N)` is contained in `M.E`. -/
theorem IsFeasible.subset_ground_left (h : M.IsFeasible N I) : I ⊆ M.E := h.indep_left.subset_ground

/-- Every feasible set for `(M, N)` is contained in `N.E`. -/
theorem IsFeasible.subset_ground_right (h : M.IsFeasible N I) : I ⊆ N.E :=
  h.indep_right.subset_ground

/-- Contracting a feasible set `I` preserves Aharoni's wave condition. -/
theorem IsFeasible.hasWaveCondition_contract (h : M.IsFeasible N I) :
    (M ／ I).HasWaveCondition (N ／ I) := h.2.2.2

/-- The empty set is feasible for `(M, N)` if and only if `M.HasWaveCondition N` holds. -/
@[simp, grind =] theorem isFeasible_empty_iff : M.IsFeasible N ∅ ↔ M.HasWaveCondition N := by
  rw [isFeasible_def, contract_empty, contract_empty]
  exact ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨h.ground_eq, M.empty_indep, N.empty_indep, h⟩⟩

/-- Under `M.HasWaveCondition N`, the empty set is feasible for `(M, N)`. -/
theorem IsFeasible.empty (h : M.HasWaveCondition N) : M.IsFeasible N ∅ := isFeasible_empty_iff.mpr h

/-- A set `I` is *nice feasible* for `(M, N)` if `M.E = N.E`, `I` is independent in both `M` and
`N`, and `(M ／ I).HasStrongWaveCondition (N ／ I)` holds. -/
def IsNiceFeasible (M N : Matroid α) (I : Set α) : Prop :=
  M.E = N.E ∧ M.Indep I ∧ N.Indep I ∧ (M ／ I).HasStrongWaveCondition (N ／ I)

/-- Definitional characterization of `Matroid.IsNiceFeasible`. -/
theorem isNiceFeasible_def (M N : Matroid α) (I : Set α) :
    M.IsNiceFeasible N I ↔
      M.E = N.E ∧ M.Indep I ∧ N.Indep I ∧ (M ／ I).HasStrongWaveCondition (N ／ I) := Iff.rfl

/-- `M.IsNiceFeasible N I` implies `M.E = N.E`. -/
theorem IsNiceFeasible.ground_eq (h : M.IsNiceFeasible N I) : M.E = N.E := h.1

/-- `M.IsNiceFeasible N I` implies `M.Indep I`. -/
theorem IsNiceFeasible.indep_left (h : M.IsNiceFeasible N I) : M.Indep I := h.2.1

/-- `M.IsNiceFeasible N I` implies `N.Indep I`. -/
theorem IsNiceFeasible.indep_right (h : M.IsNiceFeasible N I) : N.Indep I := h.2.2.1

/-- Every nice feasible set for `(M, N)` is contained in `M.E`. -/
theorem IsNiceFeasible.subset_ground_left (h : M.IsNiceFeasible N I) : I ⊆ M.E :=
  h.indep_left.subset_ground

/-- Every nice feasible set for `(M, N)` is contained in `N.E`. -/
theorem IsNiceFeasible.subset_ground_right (h : M.IsNiceFeasible N I) : I ⊆ N.E :=
  h.indep_right.subset_ground

/-- Contracting a nice feasible set `I` yields a pair satisfying `HasStrongWaveCondition`. -/
theorem IsNiceFeasible.hasStrongWaveCondition_contract (h : M.IsNiceFeasible N I) :
    (M ／ I).HasStrongWaveCondition (N ／ I) := h.2.2.2

/-- Every nice feasible set for `(M, N)` is feasible for `(M, N)`. -/
theorem IsNiceFeasible.isFeasible (h : M.IsNiceFeasible N I) : M.IsFeasible N I :=
  ⟨h.ground_eq, h.indep_left, h.indep_right, h.hasStrongWaveCondition_contract.hasWaveCondition⟩

/-- `M.IsNiceFeasible N I` holds if and only if `M.IsFeasible N I` holds and every element of
`(M ／ I).maxWave (N ／ I)` is a loop of `M ／ I`. -/
theorem isNiceFeasible_iff_isFeasible :
    M.IsNiceFeasible N I ↔
      M.IsFeasible N I ∧ ∀ e ∈ (M ／ I).maxWave (N ／ I), (M ／ I).IsLoop e := by
  rw [isNiceFeasible_def, isFeasible_def, hasStrongWaveCondition_def, and_assoc, and_assoc,
    and_assoc]

/-- The empty set is nice feasible for `(M, N)` if and only if `M.HasStrongWaveCondition N`
holds. -/
@[simp, grind =] theorem isNiceFeasible_empty_iff :
    M.IsNiceFeasible N ∅ ↔ M.HasStrongWaveCondition N := by
  rw [isNiceFeasible_def, contract_empty, contract_empty]
  exact ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨h.ground_eq, M.empty_indep, N.empty_indep, h⟩⟩

/-- Under `M.HasStrongWaveCondition N`, the empty set is nice feasible for `(M, N)`. -/
theorem IsNiceFeasible.empty (h : M.HasStrongWaveCondition N) : M.IsNiceFeasible N ∅ :=
  isNiceFeasible_empty_iff.mpr h

end FeasibleSets

section FeasibleWitnesses

variable {α : Type*} [Nontrivial α]

/-- Positive witness: on any nontrivial carrier `α`, there exist matroids `M, N` and a nonempty
nice feasible set `I` for `(M, N)`. -/
theorem exists_isNiceFeasible_nonempty :
    ∃ (M N : Matroid α) (I : Set α), I.Nonempty ∧ M.IsNiceFeasible N I := by
  obtain ⟨a, b, _⟩ := exists_pair_ne α
  let E : Set α := {a, b}
  have hcon : freeOn E ／ E = emptyOn α := by
    rw [← ground_eq_empty_iff, contract_ground, freeOn_ground, Set.sdiff_self]
  exact ⟨freeOn E, freeOn E, E, ⟨a, mem_insert a {b}⟩, rfl, by simp, by simp,
    hcon.symm ▸ hasStrongWaveCondition_emptyOn α⟩

/-- Separation witness: on any nontrivial carrier `α`, there exist matroids `M, N` and a nonempty
set `I` that is feasible for `(M, N)` but not nice feasible. -/
theorem exists_isFeasible_not_isNiceFeasible :
    ∃ (M N : Matroid α) (I : Set α),
      I.Nonempty ∧ M.IsFeasible N I ∧ ¬ M.IsNiceFeasible N I := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let E : Set α := {a, b}
  have haE : ({a} : Set α) ⊆ E := singleton_subset_iff.mpr (mem_insert a {b})
  have hIb : (freeOn E ／ ({a} : Set α)).Indep {b} :=
    (freeOn_indep haE).contract_indep_iff.mpr ⟨disjoint_singleton.mpr hab.symm,
      freeOn_indep (by intro x hx; simp [E] at hx ⊢; tauto)⟩
  refine ⟨freeOn E, freeOn E, {a}, singleton_nonempty a,
    ⟨rfl, freeOn_indep haE, freeOn_indep haE, hasWaveCondition_refl _⟩, fun hnice ↦ ?_⟩
  set K := freeOn E ／ ({a} : Set α)
  obtain ⟨B, hB⟩ := K.exists_isBase
  have hwave : K.IsWave K K.E :=
    ⟨Subset.rfl, Subset.rfl, B, by simpa using hB, (contractTo_ground_self K).symm ▸ hB.indep⟩
  have hloop := hnice.hasStrongWaveCondition_contract.isLoop_of_mem_of_isWave hwave
    (by simp [K, E, hab.symm] : b ∈ K.E)
  exact hloop.not_indep_of_mem (mem_singleton b) hIb

/-- Negative witness: on any nontrivial carrier `α`, there exist matroids `M, N` on a common ground
set and a nonempty common independent set `I` that is not feasible for `(M, N)`. -/
theorem exists_common_indep_not_isFeasible :
    ∃ (M N : Matroid α) (I : Set α),
      M.E = N.E ∧ I.Nonempty ∧ M.Indep I ∧ N.Indep I ∧ ¬ M.IsFeasible N I := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let E : Set α := {a, b}
  let M : Matroid α := (freeOn ({a} : Set α)) ↾ E
  let N : Matroid α := freeOn E
  have haM : M.Indep {a} := by simp [M, E]
  have haN : N.Indep {a} := freeOn_indep (singleton_subset_iff.mpr (mem_insert a {b}))
  refine ⟨M, N, {a}, rfl, singleton_nonempty a, haM, haN, fun hfeas ↦ ?_⟩
  have hb_loopM : (M ／ ({a} : Set α)).IsLoop b := contract_isLoop_iff_mem_closure.mpr
    ⟨(haM.mem_closure_iff_of_notMem hab.symm).mpr
      ((not_indep_iff (by intro x hx; simp [M, E] at hx ⊢; tauto)).mp fun h ↦
        hab.symm (mem_singleton_iff.mp ((restrict_indep_iff.mp h).1.subset_ground
          (mem_insert b {a})))), hab.symm⟩
  have hb_cl := hfeas.hasWaveCondition_contract.subset_closure_diff_of_loops
    (L := {b}) (fun x hx ↦ mem_singleton_iff.mp hx ▸ hb_loopM) (mem_singleton b)
  have hb_sdiff : ((N ／ ({a} : Set α)).E \ {b}) ∪ {a} = {a} := by
    ext x; simp only [N, E, contract_ground, freeOn_ground, mem_union, mem_sdiff, mem_insert_iff,
      mem_singleton_iff]; tauto
  rw [contract_closure_eq, hb_sdiff] at hb_cl
  have hb_eq : b = a ∧ b ∈ E := by simpa [N] using hb_cl.1
  exact hab.symm hb_eq.1

end FeasibleWitnesses

/-! ### 2. Pasting, Max-Wave Common Bases, and Augmenting-Path Extension -/

section FeasibleAugmentation

variable {α : Type*} {M N : Matroid α} {I I₀ I₁ B P : Set α}

/-- **Feasible set pasting**: if `I₀` is a common independent set of `M` and `N` and `I₁` is
feasible for `(M ／ I₀, N ／ I₀)`, then `I₀ ∪ I₁` is feasible for `(M, N)`. -/
theorem IsFeasible.union_of_contract (hI₀M : M.Indep I₀) (hI₀N : N.Indep I₀)
    (hI₁ : (M ／ I₀).IsFeasible (N ／ I₀) I₁) : M.IsFeasible N (I₀ ∪ I₁) := by
  have hE_sdiff : M.E \ I₀ = N.E \ I₀ := by simpa using hI₁.ground_eq
  have hE : M.E = N.E := by
    rw [← sdiff_union_of_subset hI₀M.subset_ground, hE_sdiff,
      sdiff_union_of_subset hI₀N.subset_ground]
  refine ⟨hE, union_comm I₀ I₁ ▸ hI₁.indep_left.union_of_contract_indep hI₀M Subset.rfl,
    union_comm I₀ I₁ ▸ hI₁.indep_right.union_of_contract_indep hI₀N Subset.rfl, ?_⟩
  rw [← M.contract_contract, ← N.contract_contract]
  exact hI₁.hasWaveCondition_contract

/-- **Nice feasible set pasting**: if `I₀` is a common independent set of `M` and `N` and `I₁` is
nice feasible for `(M ／ I₀, N ／ I₀)`, then `I₀ ∪ I₁` is nice feasible for `(M, N)`. -/
theorem IsNiceFeasible.union_of_contract (hI₀M : M.Indep I₀) (hI₀N : N.Indep I₀)
    (hI₁ : (M ／ I₀).IsNiceFeasible (N ／ I₀) I₁) : M.IsNiceFeasible N (I₀ ∪ I₁) := by
  have hfeas := hI₁.isFeasible.union_of_contract hI₀M hI₀N
  refine ⟨hfeas.ground_eq, hfeas.indep_left, hfeas.indep_right, ?_⟩
  rw [← M.contract_contract, ← N.contract_contract]
  exact hI₁.hasStrongWaveCondition_contract

/-- If `M.E = N.E` and `B` is a common base of `M ↾ M.maxWave N` and
`N.contractTo (M.maxWave N)`, then `(M ／ B).maxWave (N ／ B) = M.maxWave N \ B` and consists
entirely of `(M ／ B)`-loops. -/
theorem maxWave_contract_of_isBase_maxWave (hE : M.E = N.E)
    (hBM : (M ↾ M.maxWave N).IsBase B) (hBN : (N.contractTo (M.maxWave N)).IsBase B) :
    (M ／ B).maxWave (N ／ B) = M.maxWave N \ B ∧
      ∀ e ∈ M.maxWave N \ B, (M ／ B).IsLoop e := by
  set W := M.maxWave N
  set W' := (M ／ B).maxWave (N ／ B)
  have hWM : W ⊆ M.E := M.maxWave_subset_ground_left N
  have hWN : W ⊆ N.E := M.maxWave_subset_ground_right N
  have hBW : B ⊆ W := by simpa using hBM.subset_ground
  have hbasM : M.IsBasis B W := (isBase_restrict_iff hWM).mp hBM
  have hloops : ∀ e ∈ W \ B, (M ／ B).IsLoop e := fun e ⟨heW, heB⟩ ↦
    contract_isLoop_iff_mem_closure.mpr ⟨hbasM.subset_closure heW, heB⟩
  have hWB_sub : W \ B ⊆ W' :=
    (show W \ B ⊆ (M ／ B).loops from fun e he ↦ isLoop_iff.mp (hloops e he)).trans
      (loops_subset_maxWave (by simp [hE]))
  have hW'_wave : (M ／ B).IsWave (N ／ B) W' := maxWave_isWave _ _
  have hW'_subM : W' ⊆ (M ／ B).E := hW'_wave.subset_ground_left
  obtain ⟨hW'M, hW'N, J, hJM, hJN⟩ := hW'_wave
  rw [contract_ground, subset_sdiff] at hW'M hW'N
  have hJW' : J ⊆ W' := by simpa using hJM.subset_ground
  have hbasJ : (M ／ B).IsBasis J W' := (isBase_restrict_iff hW'_subM).mp hJM
  have hJB_indM : M.Indep (B ∪ J) :=
    union_comm J B ▸ hbasJ.indep.union_of_contract_indep hbasM.indep Subset.rfl
  have hWW'_clM : W ∪ W' ⊆ M.closure (B ∪ J) :=
    union_subset (hbasM.subset_closure.trans (M.closure_subset_closure subset_union_left))
      fun x hxW' ↦ by
        have hxcl := hbasJ.subset_closure hxW'
        rw [contract_closure_eq, union_comm] at hxcl; exact hxcl.1
  have hWW'_M : W ∪ W' ⊆ M.E := union_subset hWM hW'M.1
  have hbase_unionM : (M ↾ (W ∪ W')).IsBase (B ∪ J) :=
    (isBase_restrict_iff hWW'_M).mpr
      (hJB_indM.isBasis_of_subset_of_subset_closure (union_subset_union hBW hJW') hWW'_clM)
  have hWW'_eq : W ∪ W' = B ∪ W' := Subset.antisymm
    (union_subset (fun x hxW ↦ (em (x ∈ B)).elim Or.inl fun hxB ↦ Or.inr (hWB_sub ⟨hxW, hxB⟩))
      subset_union_right) (union_subset_union_left W' hBW)
  have hsdiff_B : (W ∪ W') \ W' = B := by
    rw [hWW'_eq, union_sdiff_distrib, Set.sdiff_self, union_empty, sdiff_eq_left.mpr hW'M.2.symm]
  have hB_ind_union : (N.contractTo (W ∪ W')).Indep B :=
    (contractTo_contract_sdiff (subset_union_left : W ⊆ W ∪ W') ▸ hBN.indep).of_contract
  have hJ_ind_union : ((N.contractTo (W ∪ W')) ／ B).Indep J := by
    rw [← hsdiff_B, contractTo_contract_sdiff subset_union_right,
      ← contract_contractTo_of_disjoint hW'N.2.symm]
    exact hJN
  have hJB_indN : (N.contractTo (W ∪ W')).Indep (B ∪ J) :=
    union_comm J B ▸ hJ_ind_union.union_of_contract_indep hB_ind_union Subset.rfl
  have hwave_union : M.IsWave N (W ∪ W') :=
    ⟨hWW'_M, union_subset hWN hW'N.1, B ∪ J, hbase_unionM, hJB_indN⟩
  exact ⟨Subset.antisymm (subset_sdiff.mpr
    ⟨subset_union_right.trans hwave_union.subset_maxWave, hW'M.2⟩) hWB_sub, hloops⟩

/-- If `M.E = N.E` and `B` is a common base of `M ↾ M.maxWave N` and
`N.contractTo (M.maxWave N)`, then `B` is nice feasible for `(M, N)`. -/
theorem isNiceFeasible_of_isBase_maxWave (hE : M.E = N.E)
    (hBM : (M ↾ M.maxWave N).IsBase B) (hBN : (N.contractTo (M.maxWave N)).IsBase B) :
    M.IsNiceFeasible N B := by
  set W := M.maxWave N
  have hBW : B ⊆ W := by simpa using hBM.subset_ground
  obtain ⟨hW'_eq, hloops⟩ := maxWave_contract_of_isBase_maxWave hE hBM hBN
  refine ⟨hE, hBM.indep.of_restrict, hBN.indep.of_contractTo, ?_⟩
  rw [hasStrongWaveCondition_def, hasWaveCondition_iff_maxWave, hW'_eq]
  refine ⟨⟨by simp [hE], ∅, ?_, empty_indep _⟩, hloops⟩
  rw [contract_contractTo_of_disjoint disjoint_sdiff_right,
    ← contractTo_contract_sdiff (sdiff_subset : W \ B ⊆ W), sdiff_sdiff_cancel_left hBW]
  exact hBN.indep.contract_isBase_iff.mpr ⟨by simpa using hBN, empty_disjoint B⟩

private lemma contract_restrict_eq_of_closure_eq {J₁ J₂ X : Set α}
    (hJ₁ : M.Indep J₁) (hJ₂ : M.Indep J₂) (hcl : M.closure J₁ = M.closure J₂)
    (hdj₁ : Disjoint X J₁) (hdj₂ : Disjoint X J₂) :
    (M ／ J₁) ↾ X = (M ／ J₂) ↾ X := by
  set U := M.closure J₁
  have hbas₁ : M.IsBasis J₁ U :=
    hJ₁.isBasis_of_subset_of_subset_closure (M.subset_closure J₁ hJ₁.subset_ground) Subset.rfl
  have hbas₂ : M.IsBasis J₂ U :=
    hJ₂.isBasis_of_subset_of_subset_closure (hcl ▸ M.subset_closure J₂ hJ₂.subset_ground) hcl.subset
  refine ext_indep rfl fun S (hSX : S ⊆ X) ↦ ?_
  rw [restrict_indep_iff, restrict_indep_iff, and_iff_left hSX, and_iff_left hSX,
    hJ₁.contract_indep_iff, hJ₂.contract_indep_iff,
    and_iff_right (hdj₁.mono_left hSX), and_iff_right (hdj₂.mono_left hSX)]
  by_cases hdjU : Disjoint U S
  · exact ⟨fun h₁ ↦ (hbas₂.contract_indep_iff.mp (hbas₁.contract_indep_iff.mpr ⟨h₁, hdjU⟩)).1,
      fun h₂ ↦ (hbas₁.contract_indep_iff.mp (hbas₂.contract_indep_iff.mpr ⟨h₂, hdjU⟩)).1⟩
  · obtain ⟨x, hxU, hxS⟩ := not_disjoint_iff.mp hdjU
    refine iff_of_false (fun h₁ ↦ ?_) (fun h₂ ↦ ?_)
    · exact (hJ₁.insert_indep_iff_of_notMem (hdj₁.notMem_of_mem_left (hSX hxS))).mp
        (h₁.subset (insert_subset (Or.inl hxS) subset_union_right)) |>.2 hxU
    · exact (hJ₂.insert_indep_iff_of_notMem (hdj₂.notMem_of_mem_left (hSX hxS))).mp
        (h₂.subset (insert_subset (Or.inl hxS) subset_union_right)) |>.2 (hcl ▸ hxU)

private lemma restrict_sdiff_isBase_iff_of_loops {K : Matroid α} {W L S : Set α}
    (hL : ∀ x ∈ L, K.IsLoop x) :
    (K ↾ (W \ L)).IsBase S ↔ (K ↾ W).IsBase S := by
  have hind : ∀ T, (K ↾ (W \ L)).Indep T ↔ (K ↾ W).Indep T := fun T ↦ by
    rw [restrict_indep_iff, restrict_indep_iff]
    exact ⟨fun ⟨hT, hTWL⟩ ↦ ⟨hT, hTWL.trans sdiff_subset⟩,
      fun ⟨hT, hTW⟩ ↦ ⟨hT, subset_sdiff.mpr ⟨hTW, disjoint_left.mpr fun x hxT hxL ↦
        (hL x hxL).not_indep_of_mem hxT hT⟩⟩⟩
  simp_rw [isBase_iff_maximal_indep, maximal_subset_iff, hind]

private lemma contractTo_sdiff_indep_and_isBase_iff_of_loops {K : Matroid α} {W L S : Set α}
    (hLW : L ⊆ W) (hL : ∀ x ∈ L, K.IsLoop x) :
    ((K.contractTo (W \ L)).Indep S ↔ (K.contractTo W).Indep S) ∧
      ((K.contractTo (W \ L)).IsBase S ↔ (K.contractTo W).IsBase S) := by
  have hL_loops : L ⊆ (K.contractTo W).loops := fun x hxL ↦ isLoop_iff.mp <| by
    rw [contractTo_def, contract_isLoop_iff_mem_closure]
    exact ⟨K.closure_subset_closure (empty_subset _) (isLoop_iff.mp (hL x hxL)),
      fun hx ↦ hx.2 (hLW hxL)⟩
  have hbas : (K.contractTo W).IsBasis ∅ L :=
    (isBasis_iff_empty_of_subset_loops hL_loops).mpr rfl
  have hcon_eq : K.contractTo (W \ L) = (K.contractTo W) ／ L := by
    rw [← contractTo_contract_sdiff (sdiff_subset : W \ L ⊆ W), sdiff_sdiff_cancel_left hLW]
  have hind : ∀ T, (K.contractTo (W \ L)).Indep T ↔ (K.contractTo W).Indep T := fun T ↦ by
    rw [hcon_eq, hbas.contract_indep_iff, union_empty]
    exact ⟨fun h ↦ h.1, fun hT ↦ ⟨hT, disjoint_left.mpr fun x hxL hxT ↦
      (isLoop_iff.mpr (hL_loops hxL)).not_indep_of_mem hxT hT⟩⟩
  exact ⟨hind S, by simp_rw [isBase_iff_maximal_indep, maximal_subset_iff, hind]⟩

/-- **Augmenting-path extension of nice feasible sets**: if `I` is nice feasible for `(M, N)` and
`P` is an augmenting path for `I`, then `symmDiff I P` extends to a nice feasible superset `K`
satisfying `N.closure (insert (augmentingPathStart hP) I) ⊆ N.closure K`. -/
theorem IsNiceFeasible.exists_superset_symmDiff_isNiceFeasible
    (hI : M.IsNiceFeasible N I) (hP : M.IsAugmentingPath N I P) :
    ∃ K, symmDiff I P ⊆ K ∧ M.IsNiceFeasible N K ∧
      N.closure (insert (augmentingPathStart hP) I) ⊆ N.closure K := by
  have hE := hI.ground_eq
  have hIM := hI.indep_left
  have hIN := hI.indep_right
  set J := symmDiff I P
  obtain ⟨hJM, hJN⟩ := hP.indep_symmDiff hE hIM hIN
  set e := augmentingPathEnd hP
  obtain ⟨heP, heM⟩ := augmentingPathEnd_mem hP
  have hIe_indM : M.Indep (insert e I) := hIM.insert_indep_iff.mpr (Or.inl heM)
  set M' := M ／ J
  set N' := N ／ J
  set W := M'.maxWave N'
  set L := I ∩ P
  have hLJ_dj : Disjoint L J := by
    rw [disjoint_iff_inter_eq_empty]
    ext x; simp only [L, J, mem_inter_iff, Set.mem_symmDiff, mem_empty_iff_false]; tauto
  have hL_cl := hP.inter_subset_closure_symmDiff hE hIM hIN
  have hL_loopsM' : ∀ x ∈ L, M'.IsLoop x := fun x hxL ↦
    contract_isLoop_iff_mem_closure.mpr ⟨(hL_cl hxL).1, hLJ_dj.notMem_of_mem_left hxL⟩
  have hL_loopsN' : ∀ x ∈ L, N'.IsLoop x := fun x hxL ↦
    contract_isLoop_iff_mem_closure.mpr ⟨(hL_cl hxL).2, hLJ_dj.notMem_of_mem_left hxL⟩
  have hE' : M'.E = N'.E := by simp [M', N', hE]
  have hLW : L ⊆ W :=
    (show L ⊆ M'.loops from fun x hx ↦ isLoop_iff.mp (hL_loopsM' x hx)).trans
      (loops_subset_maxWave hE')
  set W' := W \ L
  have hW'_sub : W' ⊆ M.E \ (I ∪ P) := by
    intro x ⟨hxW, hxL⟩
    have hxM' : x ∈ M.E \ J := M'.maxWave_subset_ground_left N' hxW
    refine ⟨hxM'.1, fun hxIP ↦ ?_⟩
    rcases hxIP with hxI | hxP
    · exact (em (x ∈ P)).elim (fun hxP ↦ hxL ⟨hxI, hxP⟩) (fun hxP ↦ hxM'.2 (Or.inl ⟨hxI, hxP⟩))
    · exact (em (x ∈ I)).elim (fun hxI ↦ hxL ⟨hxI, hxP⟩) (fun hxI ↦ hxM'.2 (Or.inr ⟨hxP, hxI⟩))
  have hdj_W'_J : Disjoint W' J := disjoint_of_subset_left hW'_sub
    (disjoint_sdiff_left.mono_right (symmDiff_subset_union : J ⊆ I ∪ P))
  have hdj_W'_Ie : Disjoint W' (insert e I) := disjoint_of_subset_left hW'_sub
    (disjoint_sdiff_left.mono_right (insert_subset (Or.inr heP) subset_union_left))
  have hres_eq : M' ↾ W' = ((M ／ I) ／ {e}) ↾ W' := by
    rw [M.contract_contract I {e}, union_singleton]
    exact contract_restrict_eq_of_closure_eq hJM hIe_indM
      (hP.closure_symmDiff_insert_end hE hIM) hdj_W'_J hdj_W'_Ie
  have hcon_eq : N'.contractTo W' = ((N ／ I) ／ {e}).contractTo W' := by
    rw [N.contract_contract I {e}, union_singleton,
      contract_contractTo_of_disjoint hdj_W'_J.symm,
      contract_contractTo_of_disjoint hdj_W'_Ie.symm]
  obtain ⟨B₀, hB₀M, hB₀N⟩ := (M'.maxWave_isWave N').exists_isBase_indep
  have hB₀M' : (M' ↾ W').IsBase B₀ := (restrict_sdiff_isBase_iff_of_loops hL_loopsM').mpr hB₀M
  have hB₀N' : (N'.contractTo W').Indep B₀ :=
    (contractTo_sdiff_indep_and_isBase_iff_of_loops hLW hL_loopsN').1.mpr hB₀N
  have hW'_M_Ie : W' ⊆ ((M ／ I) ／ {e}).E := by
    rw [M.contract_contract, union_singleton, contract_ground]
    exact subset_sdiff.mpr ⟨hW'_sub.trans sdiff_subset, hdj_W'_Ie⟩
  have hW'_wave : ((M ／ I) ／ {e}).IsWave ((N ／ I) ／ {e}) W' :=
    ⟨hW'_M_Ie, by simpa [hE] using hW'_M_Ie, B₀, hres_eq ▸ hB₀M', hcon_eq ▸ hB₀N'⟩
  obtain ⟨B, hBM_Ie, hBN_Ie⟩ :=
    hI.hasStrongWaveCondition_contract.exists_isBase_of_isWave_contract_singleton hW'_wave
  rw [← hres_eq] at hBM_Ie
  rw [← hcon_eq] at hBN_Ie
  have hB_nice : M'.IsNiceFeasible N' B := isNiceFeasible_of_isBase_maxWave hE'
    ((restrict_sdiff_isBase_iff_of_loops hL_loopsM').mp hBM_Ie)
    ((contractTo_sdiff_indep_and_isBase_iff_of_loops hLW hL_loopsN').2.mp hBN_Ie)
  refine ⟨J ∪ B, subset_union_left, hB_nice.union_of_contract hJM hJN, ?_⟩
  rw [← hP.closure_symmDiff_insert_start hE hIN]
  exact N.closure_subset_closure subset_union_left

end FeasibleAugmentation

/-! ### 3. Fundamental-Circuit Extraction Inside Spanned Circuits -/

section FundCircuitExtraction

variable {α : Type*} {M : Matroid α} {I C : Set α} {e : α}

/-- In a finitary matroid `M`, if `I` is independent, `C` is a circuit contained in `M.closure I`,
and `e ∈ I ∩ C`, then there exists `f ∈ C \ I` such that `e ∈ M.fundCircuit f I`. -/
theorem IsCircuit.exists_mem_fundCircuit_of_subset_closure [M.Finitary]
    (hI : M.Indep I) (hC : M.IsCircuit C) (hCcl : C ⊆ M.closure I) (he : e ∈ I ∩ C) :
    ∃ f ∈ C \ I, e ∈ M.fundCircuit f I := by
  suffices ∀ (m : ℕ) (D : Set α), M.IsCircuit D → D ⊆ M.closure I → e ∈ I ∩ D →
      (D \ I).ncard = m → ∃ f ∈ D \ I, e ∈ M.fundCircuit f I from this _ C hC hCcl he rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro D hD hDcl heD hcard
    have hDfin : (D \ I).Finite := hD.finite.sdiff
    obtain ⟨g, hgD, hgI⟩ : (D \ I).Nonempty := ne_empty_iff_nonempty.mp fun hemp ↦
      hD.not_indep (hI.subset (sdiff_eq_empty.mp hemp))
    by_cases heg : e ∈ M.fundCircuit g I
    · exact ⟨g, ⟨hgD, hgI⟩, heg⟩
    · have hgcl : g ∈ M.closure I := hDcl hgD
      have hCg : M.IsCircuit (M.fundCircuit g I) := hI.fundCircuit_isCircuit hgcl hgI
      obtain ⟨D', hD'sub, hD', heD'⟩ :=
        hD.strong_elimination hCg hgD (M.mem_fundCircuit g I) heD.2 heg
      have hCg_cl : M.fundCircuit g I ⊆ M.closure I := (M.fundCircuit_subset_insert g I).trans
        (insert_subset hgcl (M.subset_closure I hI.subset_ground))
      have hD'cl : D' ⊆ M.closure I := hD'sub.trans (sdiff_subset.trans (union_subset hDcl hCg_cl))
      have hD'sdiff : D' \ I ⊆ (D \ I) \ {g} := fun z ⟨hzD', hzI⟩ ↦ by
        obtain ⟨hzU, hzg⟩ := hD'sub hzD'
        refine ⟨⟨?_, hzI⟩, hzg⟩
        exact hzU.elim id fun hzCg ↦ (M.fundCircuit_subset_insert g I hzCg).elim
          (fun h ↦ False.elim (hzg h)) (fun h ↦ False.elim (hzI h))
      have hlt : (D' \ I).ncard < m := (ncard_le_ncard hD'sdiff hDfin.sdiff).trans_lt
        (hcard ▸ ncard_sdiff_singleton_lt_of_mem ⟨hgD, hgI⟩ hDfin)
      obtain ⟨f, hfD', hef⟩ := ih _ hlt D' hD' hD'cl ⟨heD.1, heD'⟩ rfl
      exact ⟨f, (hD'sdiff hfD').1, hef⟩

end FundCircuitExtraction

/-! ### 4. Stabilizing Reachability Cones and the Key Spanning Lemma -/

section StabilizingCones

variable {α : Type*} {M N : Matroid α} {I P K : Set α} {x y z : α}

private lemma exists_subset_of_finite_subset_iUnion_monotone {F : Set α} {A : ℕ → Set α}
    (hF : F.Finite) (hmono : Monotone A) (hsub : F ⊆ ⋃ n, A n) : ∃ n, F ⊆ A n := by
  induction F, hF using Set.Finite.induction_on with
  | empty => exact ⟨0, empty_subset _⟩
  | @insert a s _ _ ih =>
    obtain ⟨n₁, hn₁⟩ := mem_iUnion.mp (hsub (mem_insert a s))
    obtain ⟨n₂, hn₂⟩ := ih ((subset_insert a s).trans hsub)
    exact ⟨max n₁ n₂, insert_subset (hmono (le_max_left n₁ n₂) hn₁)
      (hn₂.trans (hmono (le_max_right n₁ n₂)))⟩

/-- If `N` is finitary, `M.HasWaveCondition N` holds, `n ↦ N.closure (I n)` is monotone, and
`M.E \ ⋃ n, N.closure (I n)` is nonempty, then `M.E \ ⋃ n, N.closure (I n)` contains an element
that is not an `M`-loop. -/
theorem HasWaveCondition.exists_not_isLoop_of_compl_closure_nonempty [N.Finitary]
    {I : ℕ → Set α} (hcond : M.HasWaveCondition N) (hmono : Monotone (fun n ↦ N.closure (I n)))
    (hne : (M.E \ ⋃ n, N.closure (I n)).Nonempty) :
    ∃ x ∈ M.E \ ⋃ n, N.closure (I n), ¬ M.IsLoop x := by
  set U := ⋃ n, N.closure (I n)
  set X := M.E \ U
  by_contra! hall
  have hX_cl : X ⊆ N.closure (N.E \ X) := hcond.subset_closure_diff_of_loops hall
  have hcompl_sub : N.E \ X ⊆ U := by
    rw [← hcond.ground_eq]; exact fun y hy ↦ by_contra fun hyU ↦ hy.2 ⟨hy.1, hyU⟩
  obtain ⟨x, hxX⟩ := hne
  have hxcl : x ∈ N.closure U := N.closure_subset_closure hcompl_sub (hX_cl hxX)
  obtain ⟨C, hCU, hC, hxC⟩ := (mem_closure_iff_exists_isCircuit hxX.2).mp hxcl
  have hCsdiff_sub : C \ {x} ⊆ U := fun y ⟨hyC, hyx⟩ ↦ (hCU hyC).resolve_left hyx
  obtain ⟨n₀, hn₀⟩ :=
    exists_subset_of_finite_subset_iUnion_monotone hC.finite.sdiff hmono hCsdiff_sub
  exact hxX.2 (mem_iUnion.mpr ⟨n₀,
    closure_subset_closure_of_subset_closure hn₀ (hC.mem_closure_sdiff_singleton_of_mem hxC)⟩)

/-- The reachability cone `E(x, I)` of elements of `M.E` reachable from `x` via directed walks in
`M.exchangeArc N I`. -/
def exchangeReachable (M N : Matroid α) (I : Set α) (x : α) : Set α :=
  {y ∈ M.E | Relation.ReflTransGen (M.exchangeArc N I) x y}

/-- Definitional expansion of `Matroid.exchangeReachable`. -/
theorem exchangeReachable_def (M N : Matroid α) (I : Set α) (x : α) :
    M.exchangeReachable N I x = {y ∈ M.E | Relation.ReflTransGen (M.exchangeArc N I) x y} := rfl

/-- Membership characterization for `Matroid.exchangeReachable`. -/
@[simp, grind =] theorem mem_exchangeReachable_iff :
    y ∈ M.exchangeReachable N I x ↔
      y ∈ M.E ∧ Relation.ReflTransGen (M.exchangeArc N I) x y := Iff.rfl

/-- `M.exchangeReachable N I x` is contained in `M.E`. -/
theorem exchangeReachable_subset_ground (M N : Matroid α) (I : Set α) (x : α) :
    M.exchangeReachable N I x ⊆ M.E := fun _ h ↦ h.1

/-- Every ground element `x ∈ M.E` lies in its own reachability cone `M.exchangeReachable N I x`. -/
theorem mem_exchangeReachable_self (hx : x ∈ M.E) : x ∈ M.exchangeReachable N I x := ⟨hx, .refl⟩

/-- `M.exchangeReachable N I x` is closed under outgoing `M.exchangeArc N I` steps when
`M.E = N.E` and `I ⊆ M.E`. -/
theorem mem_exchangeReachable_of_exchangeArc (hE : M.E = N.E) (hIE : I ⊆ M.E)
    (hy : y ∈ M.exchangeReachable N I x) (hyz : M.exchangeArc N I y z) :
    z ∈ M.exchangeReachable N I x :=
  ⟨hyz.right_mem_ground hE hIE, hy.2.tail hyz⟩

/-- **One-step cone stabilization**: if `x ∈ M.E \ N.closure I` initiates no augmenting path for
`I`, `P` is an augmenting path for `I`, and `K` is a common independent superset of `symmDiff I P`,
then `K` agrees with `I` on `M.exchangeReachable N I x`, preserves fundamental circuits of
`M.exchangeReachable N I x \ I` in `M`, preserves outgoing `exchangeArc`s from
`M.exchangeReachable N I x`, and satisfies
`M.exchangeReachable N I x ⊆ M.exchangeReachable N K x`. -/
theorem exchangeReachable_stabilize_step (hE : M.E = N.E) (hIM : M.Indep I) (hIN : N.Indep I)
    (hP : M.IsAugmentingPath N I P) (hKM : M.Indep K) (hKN : N.Indep K)
    (hPK : symmDiff I P ⊆ K) (hx : x ∈ M.E \ N.closure I)
    (hno_start : ¬ ∃ (Q : Set α) (hQ : M.IsAugmentingPath N I Q), augmentingPathStart hQ = x) :
    let R := M.exchangeReachable N I x
    K ∩ R = I ∩ R ∧
      (∀ u ∈ R \ I, u ∈ M.closure I ∧ u ∈ M.closure K ∧
        M.fundCircuit u K = M.fundCircuit u I ∧ M.fundCircuit u I ⊆ R) ∧
      (∀ u ∈ R, ∀ v, M.exchangeArc N I u v → M.exchangeArc N K u v) ∧
      R ⊆ M.exchangeReachable N K x := by
  intro R
  have hIE : I ⊆ M.E := hIM.subset_ground
  have hdj : Disjoint P R := disjoint_left.mpr fun z hzP hzR ↦
    hno_start (hP.exists_start_eq_of_reflTransGen_mem hE hIE hx hzP hzR.2)
  have hR_cl : R ⊆ M.closure I := fun u huR ↦ by_contra fun hu_ncl ↦
    hno_start (exists_isAugmentingPath_start_eq_of_reflTransGen hE hIE hx ⟨huR.1, hu_ncl⟩ huR.2)
  set J := symmDiff I P
  have hJM : M.Indep J := hP.indep_symmDiff_left hE hIM
  have hJR : J ∩ R = I ∩ R := by
    ext z; simp only [J, mem_inter_iff, Set.mem_symmDiff]
    exact ⟨fun ⟨hzJ, hzR⟩ ↦ ⟨hzJ.elim (fun h ↦ h.1)
        (fun h ↦ False.elim (hdj.notMem_of_mem_right hzR h.1)), hzR⟩,
      fun ⟨hzI, hzR⟩ ↦ ⟨Or.inl ⟨hzI, hdj.notMem_of_mem_right hzR⟩, hzR⟩⟩
  have hnot_K : ∀ u ∈ R \ I, u ∉ K ∧ M.fundCircuit u I ⊆ R := by
    rintro u ⟨huR, huI⟩
    have hucl : u ∈ M.closure I := hR_cl huR
    have huE : u ∈ M.E \ I := ⟨huR.1, huI⟩
    have hout_R : ∀ v, M.exchangeArc N I u v → v ∈ R := fun v huv ↦
      mem_exchangeReachable_of_exchangeArc hE hIE huR huv
    have hout_J : ∀ v, M.exchangeArc N I u v → v ∈ J := fun v huv ↦
      (hJR.symm.subset ⟨((exchangeArc_iff_of_notMem huI).mp huv).2.1, hout_R v huv⟩).1
    obtain ⟨hucl_J, -⟩ := fundCircuit_eq_of_forall_exchangeArc_mem hIM hJM huE hucl hout_J
    have huJ : u ∉ J := fun huJ ↦
      huJ.elim (fun h ↦ huI h.1) (fun h ↦ hdj.notMem_of_mem_right huR h.1)
    refine ⟨fun huK ↦ ?_, fundCircuit_subset_of_forall_exchangeArc huE hucl huR hout_R⟩
    exact (hJM.insert_indep_iff_of_notMem huJ).mp (hKM.subset (insert_subset huK hPK)) |>.2 hucl_J
  have hKR : K ∩ R = I ∩ R := Subset.antisymm
    (fun u ⟨huK, huR⟩ ↦ ⟨by_contra fun huI ↦ (hnot_K u ⟨huR, huI⟩).1 huK, huR⟩)
    (hJR ▸ inter_subset_inter_left R hPK)
  have hcirc : ∀ u ∈ R \ I, u ∈ M.closure I ∧ u ∈ M.closure K ∧
      M.fundCircuit u K = M.fundCircuit u I ∧ M.fundCircuit u I ⊆ R := by
    rintro u ⟨huR, huI⟩
    have hout_K : ∀ v, M.exchangeArc N I u v → v ∈ K := fun v huv ↦
      (hKR.symm.subset ⟨((exchangeArc_iff_of_notMem huI).mp huv).2.1,
        mem_exchangeReachable_of_exchangeArc hE hIE huR huv⟩).1
    obtain ⟨hucl_K, hCeq⟩ :=
      fundCircuit_eq_of_forall_exchangeArc_mem hIM hKM ⟨huR.1, huI⟩ (hR_cl huR) hout_K
    exact ⟨hR_cl huR, hucl_K, hCeq, (hnot_K u ⟨huR, huI⟩).2⟩
  have harc : ∀ u ∈ R, ∀ v, M.exchangeArc N I u v → M.exchangeArc N K u v := by
    intro u huR v huv
    have hvR : v ∈ R := mem_exchangeReachable_of_exchangeArc hE hIE huR huv
    have hout_notP : ∀ g, M.exchangeArc N I u g → g ∉ P := fun g hug ↦
      hdj.notMem_of_mem_right (mem_exchangeReachable_of_exchangeArc hE hIE huR hug)
    have huv_J : M.exchangeArc N J u v :=
      hP.exchangeArc_symmDiff hE hIM hIN (hdj.notMem_of_mem_right huR) hout_notP huv
    have hpair_R : ({u, v} : Set α) ⊆ R := insert_subset huR (singleton_subset_iff.mpr hvR)
    have hinter : ({u, v} : Set α) ∩ K = ({u, v} : Set α) ∩ J := by
      rw [← inter_eq_self_of_subset_left hpair_R, inter_assoc, inter_comm R K, hKR, ← hJR,
        inter_comm J R, ← inter_assoc]
    exact exchangeArc_of_subset huv_J hPK hKM hKN hinter
  have hsub_R : R ⊆ M.exchangeReachable N K x := by
    rintro y ⟨hyE, hxy⟩
    have hwalk : ∀ z, Relation.ReflTransGen (M.exchangeArc N I) x z →
        z ∈ R ∧ Relation.ReflTransGen (M.exchangeArc N K) x z := fun z hxz ↦ by
      induction hxz with
      | refl => exact ⟨mem_exchangeReachable_self hx.1, .refl⟩
      | @tail b c _ hbc ih =>
        exact ⟨mem_exchangeReachable_of_exchangeArc hE hIE ih.1 hbc,
          ih.2.tail (harc b ih.1 c hbc)⟩
    exact ⟨hyE, (hwalk y hxy).2⟩
  exact ⟨hKR, hcirc, harc, hsub_R⟩

/-- **Multi-step cone stabilization**: along a sequence `(I n, P n)` where
`x ∈ M.E \ N.closure (I n)` initiates no augmenting path for any `n ≥ n₀`, for all `ℓ ≥ m ≥ n₀`
the cones `M.exchangeReachable N (I m) x` grow monotonically, keep constant intersection with
`I ℓ`, preserve outgoing arcs, and keep constant fundamental circuits in `M`. -/
theorem exchangeReachable_stabilize_of_le {I P : ℕ → Set α} {n₀ m ℓ : ℕ}
    (hE : M.E = N.E) (hIM : ∀ n, M.Indep (I n)) (hIN : ∀ n, N.Indep (I n))
    (hP : ∀ n ≥ n₀, M.IsAugmentingPath N (I n) (P n))
    (hstep : ∀ n ≥ n₀, symmDiff (I n) (P n) ⊆ I (n + 1))
    (hx : ∀ n ≥ n₀, x ∈ M.E \ N.closure (I n))
    (hno_start : ∀ n ≥ n₀,
      ¬ ∃ (Q : Set α) (hQ : M.IsAugmentingPath N (I n) Q), augmentingPathStart hQ = x)
    (hm : n₀ ≤ m) (hmℓ : m ≤ ℓ) :
    let R_m := M.exchangeReachable N (I m) x
    I ℓ ∩ R_m = I m ∩ R_m ∧
      (∀ u ∈ R_m \ I m, u ∈ M.closure (I m) ∧ u ∈ M.closure (I ℓ) ∧
        M.fundCircuit u (I ℓ) = M.fundCircuit u (I m) ∧ M.fundCircuit u (I m) ⊆ R_m) ∧
      (∀ u ∈ R_m, ∀ v, M.exchangeArc N (I m) u v → M.exchangeArc N (I ℓ) u v) ∧
      R_m ⊆ M.exchangeReachable N (I ℓ) x := by
  intro R_m
  have hcore : I ℓ ∩ R_m = I m ∩ R_m ∧
      (∀ u ∈ R_m, ∀ v, M.exchangeArc N (I m) u v → M.exchangeArc N (I ℓ) u v) ∧
      R_m ⊆ M.exchangeReachable N (I ℓ) x := by
    induction ℓ, hmℓ using Nat.le_induction with
    | base => exact ⟨rfl, fun _ _ _ h ↦ h, Subset.rfl⟩
    | succ k hmk ih =>
      obtain ⟨hIk, harc_k, hsub_k⟩ := ih
      have hk : n₀ ≤ k := hm.trans hmk
      obtain ⟨hIk1, -, harc_step, hsub_step⟩ :=
        exchangeReachable_stabilize_step hE (hIM k) (hIN k) (hP k hk) (hIM (k + 1)) (hIN (k + 1))
          (hstep k hk) (hx k hk) (hno_start k hk)
      refine ⟨?_, fun u hu v huv ↦ harc_step u (hsub_k hu) v (harc_k u hu v huv),
        hsub_k.trans hsub_step⟩
      rw [← inter_eq_self_of_subset_right hsub_k, ← inter_assoc, hIk1, inter_assoc,
        inter_eq_self_of_subset_right hsub_k, hIk]
  obtain ⟨hIℓ, harc_ℓ, hsub_ℓ⟩ := hcore
  obtain ⟨-, hcirc_m, -, -⟩ :=
    exchangeReachable_stabilize_step hE (hIM m) (hIN m) (hP m hm) (hIM (m + 1)) (hIN (m + 1))
      (hstep m hm) (hx m hm) (hno_start m hm)
  refine ⟨hIℓ, fun u hu ↦ ?_, harc_ℓ, hsub_ℓ⟩
  obtain ⟨hucl_m, -, -, hC_sub⟩ := hcirc_m u hu
  have hout_Iℓ : ∀ v, M.exchangeArc N (I m) u v → v ∈ I ℓ := fun v huv ↦
    (hIℓ.symm.subset ⟨((exchangeArc_iff_of_notMem hu.2).mp huv).2.1,
      mem_exchangeReachable_of_exchangeArc hE (hIM m).subset_ground hu.1 huv⟩).1
  obtain ⟨hucl_ℓ, hCeq_ℓ⟩ :=
    fundCircuit_eq_of_forall_exchangeArc_mem (hIM m) (hIM ℓ) ⟨hu.1.1, hu.2⟩ hucl_m hout_Iℓ
  exact ⟨hucl_m, hucl_ℓ, hCeq_ℓ, hC_sub⟩

end StabilizingCones

section KeySpanningLemma

variable {α : Type*} {M N : Matroid α} {I : Set α} {e : α}

/-- Under `M.HasStrongWaveCondition N`, any common independent set `I` of `M` and `N` admitting no
augmenting path spans `N` (and hence is a base of `N`). -/
theorem HasStrongWaveCondition.spanning_of_not_exists_isAugmentingPath
    (hcond : M.HasStrongWaveCondition N) (hIM : M.Indep I) (hIN : N.Indep I)
    (hno : ¬ ∃ P, M.IsAugmentingPath N I P) : N.Spanning I := by
  have hE := hcond.ground_eq
  obtain ⟨hEM, hbM, hbN⟩ := exists_bipartition_of_not_exists_isAugmentingPath hE hIM hIN hno
  set E_M := {y ∈ M.E | ∃ x ∈ M.E \ N.closure I, Relation.ReflTransGen (M.exchangeArc N I) x y}
  have hbN' : N.IsBasis (I \ E_M) (N.E \ E_M) := by simpa [hE] using hbN
  have hIconN : (N.contractTo E_M).Indep (I ∩ E_M) := by
    rw [contractTo_def, hbN'.isBasis'.contract_indep_iff, inter_union_sdiff]
    exact ⟨hIN, disjoint_sdiff_left.mono_right inter_subset_right⟩
  have htriv : M.IsTrivialWave N E_M := hcond.isTrivialWave_of_isWave
    ⟨hEM, hEM.trans_eq hE, I ∩ E_M, (isBase_restrict_iff hEM).mpr hbM, hIconN⟩
  have hEM_cl : E_M ⊆ N.closure (N.E \ E_M) :=
    hcond.hasWaveCondition.subset_closure_diff_of_loops fun _ hx ↦ htriv.isLoop hx
  have hcompl_cl : N.E \ E_M ⊆ N.closure I :=
    hbN'.subset_closure.trans (N.closure_subset_closure sdiff_subset)
  rw [spanning_iff_ground_subset_closure hIN.subset_ground]
  exact fun y hyN ↦ (em (y ∈ E_M)).elim
    (fun hyEM ↦ closure_subset_closure_of_subset_closure hcompl_cl (hEM_cl hyEM))
    (fun hyEM ↦ hcompl_cl ⟨hyN, hyEM⟩)

private lemma exists_minimal_augmenting_seq (hcond : M.HasStrongWaveCondition N) (φ : α → ℕ) :
    (∃ I, M.IsNiceFeasible N I ∧ N.Spanning I) ∨
      ∃ I P : ℕ → Set α, (∀ n, M.IsNiceFeasible N (I n)) ∧
        ∃ hP : ∀ n, M.IsAugmentingPath N (I n) (P n),
          (∀ n Q (hQ : M.IsAugmentingPath N (I n) Q),
            φ (augmentingPathStart (hP n)) ≤ φ (augmentingPathStart hQ)) ∧
          ∀ n, symmDiff (I n) (P n) ⊆ I (n + 1) ∧
            N.closure (insert (augmentingPathStart (hP n)) (I n)) ⊆ N.closure (I (n + 1)) := by
  classical
  let nextStep : {S : Set α // M.IsNiceFeasible N S} → {S : Set α // M.IsNiceFeasible N S} :=
    fun s ↦
      if hex : ∃ P, M.IsAugmentingPath N s.val P then
        let hex_m : ∃ m : ℕ, ∃ (P : Set α) (hP : M.IsAugmentingPath N s.val P),
            φ (augmentingPathStart hP) = m :=
          ⟨φ (augmentingPathStart hex.choose_spec), hex.choose, hex.choose_spec, rfl⟩
        let hK := s.property.exists_superset_symmDiff_isNiceFeasible
          (Nat.find_spec hex_m).choose_spec.choose
        ⟨hK.choose, hK.choose_spec.2.1⟩
      else s
  let seq : ℕ → {S : Set α // M.IsNiceFeasible N S} :=
    Nat.rec ⟨∅, IsNiceFeasible.empty hcond⟩ fun _ s ↦ nextStep s
  by_cases hstop : ∃ n, ¬ ∃ P, M.IsAugmentingPath N (seq n).val P
  · obtain ⟨n, hno⟩ := hstop
    exact Or.inl ⟨(seq n).val, (seq n).property,
      hcond.spanning_of_not_exists_isAugmentingPath
        (seq n).property.indep_left (seq n).property.indep_right hno⟩
  · push Not at hstop
    let hex_m : ∀ n, ∃ m : ℕ, ∃ (P : Set α) (hP : M.IsAugmentingPath N (seq n).val P),
        φ (augmentingPathStart hP) = m := fun n ↦
      ⟨φ (augmentingPathStart (hstop n).choose_spec), (hstop n).choose, (hstop n).choose_spec, rfl⟩
    let P : ℕ → Set α := fun n ↦ (Nat.find_spec (hex_m n)).choose
    let hP : ∀ n, M.IsAugmentingPath N (seq n).val (P n) :=
      fun n ↦ (Nat.find_spec (hex_m n)).choose_spec.choose
    refine Or.inr ⟨fun n ↦ (seq n).val, P, fun n ↦ (seq n).property, hP, fun n Q hQ ↦ ?_,
      fun n ↦ ?_⟩
    · rw [(Nat.find_spec (hex_m n)).choose_spec.choose_spec]
      exact Nat.find_min' (hex_m n) ⟨Q, hQ, rfl⟩
    · dsimp only
      have hseq_succ : (seq (n + 1)).val =
          ((seq n).property.exists_superset_symmDiff_isNiceFeasible (hP n)).choose := by
        change (nextStep (seq n)).val = _; simp only [nextStep, hstop n, ↓reduceDIte]
      have hch := ((seq n).property.exists_superset_symmDiff_isNiceFeasible (hP n)).choose_spec
      rw [hseq_succ]; exact ⟨hch.1, hch.2.2⟩

/-- **Joó's key spanning lemma**: if `M` and `N` are finitary matroids on a countable common ground
set satisfying `M.HasStrongWaveCondition N`, then for every `e ∈ M.E` there exists a nice feasible
set `I` for `(M, N)` such that `e ∈ N.closure I`. -/
theorem HasStrongWaveCondition.exists_isNiceFeasible_mem_closure [M.Finitary] [N.Finitary]
    (hcnt : M.E.Countable) (hcond : M.HasStrongWaveCondition N) (he : e ∈ M.E) :
    ∃ I, M.IsNiceFeasible N I ∧ e ∈ N.closure I := by
  classical
  have hE := hcond.ground_eq
  obtain ⟨φ, hφ⟩ := countable_iff_exists_injOn.mp hcnt
  rcases exists_minimal_augmenting_seq hcond φ with ⟨I₀, hI₀, hsp⟩ |
    ⟨I, P, hI, hP, hP_min, hstep_spec⟩
  · exact ⟨I₀, hI₀, hsp.closure_eq.symm ▸ (hE ▸ he)⟩
  have hfin_lt : ∀ k : ℕ, {y ∈ M.E | φ y < k}.Finite := fun k ↦
    Finite.of_injective (fun y : {y // y ∈ M.E ∧ φ y < k} ↦ (⟨φ y.val, y.property.2⟩ : Fin k))
      fun a b hab ↦ Subtype.ext (hφ a.property.1 b.property.1 (congrArg Fin.val hab))
  have hmono : Monotone (fun n ↦ N.closure (I n)) := monotone_nat_of_le_succ fun n ↦
    (N.closure_subset_closure (subset_insert _ _)).trans (hstep_spec n).2
  set U := ⋃ n, N.closure (I n)
  set X := M.E \ U
  suffices hX_emp : X = ∅ by
    have heU : e ∈ U := by_contra fun heU ↦ eq_empty_iff_forall_notMem.mp hX_emp e ⟨he, heU⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp heU
    exact ⟨I n, hI n, hn⟩
  by_contra hX_ne_emp
  obtain ⟨x₀, hx₀X, hx₀_nloop⟩ :=
    hcond.hasWaveCondition.exists_not_isLoop_of_compl_closure_nonempty hmono
      (ne_empty_iff_nonempty.mp hX_ne_emp)
  have hnx_ex : ∀ x : ↑X, ∃ n, {y ∈ M.E \ X | φ y < φ x.val} ⊆ N.closure (I n) := fun x ↦
    exists_subset_of_finite_subset_iUnion_monotone
      ((hfin_lt (φ x.val)).subset fun y hy ↦ ⟨hy.1.1, hy.2⟩) hmono
      (fun y hy ↦ by_contra fun hyU ↦ hy.1.2 ⟨hy.1.1, hyU⟩)
  choose nx hnx using hnx_ex
  have hx_not_cl : ∀ (x : ↑X) (n : ℕ), x.val ∈ M.E \ N.closure (I n) :=
    fun x n ↦ ⟨x.property.1, fun hcl ↦ x.property.2 (mem_iUnion.mpr ⟨n, hcl⟩)⟩
  have hno_start : ∀ (x : ↑X) (n : ℕ), nx x ≤ n →
      ¬ ∃ (Q : Set α) (hQ : M.IsAugmentingPath N (I n) Q), augmentingPathStart hQ = x.val := by
    rintro x n hle ⟨Q, hQ, hstart⟩
    set s := augmentingPathStart (hP n)
    have hs_mem : s ∈ M.E \ N.closure (I n) := (augmentingPathStart_mem (hP n)).2
    have hs_cl1 : s ∈ N.closure (I (n + 1)) :=
      (hstep_spec n).2 (N.mem_closure_of_mem' (mem_insert _ _) (hE ▸ hs_mem.1))
    have hs_notX : s ∉ X := fun hsX ↦ hsX.2 (mem_iUnion.mpr ⟨n + 1, hs_cl1⟩)
    have hs_ne : φ s ≠ φ x.val := fun heq ↦ hs_notX (hφ hs_mem.1 x.property.1 heq ▸ x.property)
    exact hs_mem.2 (hmono hle (hnx x ⟨⟨hs_mem.1, hs_notX⟩,
      lt_of_le_of_ne (hstart ▸ hP_min n Q hQ) hs_ne⟩))
  have hstab : ∀ (x : ↑X) {m ℓ : ℕ}, nx x ≤ m → m ≤ ℓ →
      I ℓ ∩ M.exchangeReachable N (I m) x.val = I m ∩ M.exchangeReachable N (I m) x.val ∧
        (∀ u ∈ M.exchangeReachable N (I m) x.val \ I m,
          u ∈ M.closure (I m) ∧ M.fundCircuit u (I m) ⊆ M.exchangeReachable N (I m) x.val) ∧
        M.exchangeReachable N (I m) x.val ⊆ M.exchangeReachable N (I ℓ) x.val := by
    intro x m ℓ hm hmℓ
    obtain ⟨h1, h2, -, h4⟩ := exchangeReachable_stabilize_of_le hE (fun k ↦ (hI k).indep_left)
      (fun k ↦ (hI k).indep_right) (fun k _ ↦ hP k) (fun k _ ↦ (hstep_spec k).1)
      (fun k _ ↦ hx_not_cl x k) (fun k hk ↦ hno_start x k hk) hm hmℓ
    exact ⟨h1, fun u hu ↦ ⟨(h2 u hu).1, (h2 u hu).2.2.2⟩, h4⟩
  set W := ⋃ (x : ↑X) (m ≥ nx x), M.exchangeReachable N (I m) x.val
  set J := W ∩ {u : α | ∃ m₀, ∀ n ≥ m₀, u ∈ I n}
  have hWM : W ⊆ M.E := iUnion_subset fun x ↦ iUnion₂_subset fun m _ ↦
    exchangeReachable_subset_ground M N (I m) x.val
  have hWN : W ⊆ N.E := hWM.trans_eq hE
  have hXW : X ⊆ W := fun x hxX ↦ mem_iUnion.mpr ⟨⟨x, hxX⟩,
    mem_iUnion₂.mpr ⟨nx ⟨x, hxX⟩, le_rfl, mem_exchangeReachable_self hxX.1⟩⟩
  have hJ_fin_sub : ∀ {F : Set α}, F.Finite → F ⊆ J → ∃ m₀, ∀ n ≥ m₀, F ⊆ I n := by
    intro F hFfin hFJ
    obtain ⟨m₀, hm₀⟩ := exists_subset_of_finite_subset_iUnion_monotone
      (A := fun m₀ : ℕ ↦ {u : α | ∀ n ≥ m₀, u ∈ I n}) hFfin
      (fun m₁ m₂ h12 u hu n hn ↦ hu n (h12.trans hn)) fun u hu ↦ mem_iUnion.mpr (hFJ hu).2
    exact ⟨m₀, fun n hn u huF ↦ hm₀ huF n hn⟩
  have hJM : M.Indep J := indep_of_forall_finite_subset_indep J fun F hFJ hFfin ↦
    let ⟨m₀, hm₀⟩ := hJ_fin_sub hFfin hFJ; (hI m₀).indep_left.subset (hm₀ m₀ le_rfl)
  have hJ_cone_iff : ∀ (x : ↑X) {m : ℕ} (hm : nx x ≤ m) {u : α},
      u ∈ M.exchangeReachable N (I m) x.val → (u ∈ J ↔ u ∈ I m) := fun x {m} hm {u} huR ↦
    ⟨fun ⟨_, m₀, hm₀⟩ ↦
        ((hstab x hm (le_max_left m m₀)).1.subset ⟨hm₀ (max m m₀) (le_max_right m m₀), huR⟩).1,
      fun huIm ↦ ⟨mem_iUnion.mpr ⟨x, mem_iUnion₂.mpr ⟨m, hm, huR⟩⟩, m, fun n hn ↦
        ((hstab x hm hn).1.symm.subset ⟨huIm, huR⟩).1⟩⟩
  have hW_clM : W ⊆ M.closure J := fun u huW ↦ (em (u ∈ J)).elim
    (fun huJ ↦ M.mem_closure_of_mem' huJ (hWM huW)) fun huJ ↦ by
      obtain ⟨x, hx⟩ := mem_iUnion.mp huW
      obtain ⟨m, hm, huR⟩ := mem_iUnion₂.mp hx
      have huIm : u ∉ I m := fun huIm ↦ huJ ((hJ_cone_iff x hm huR).mpr huIm)
      obtain ⟨hucl_m, hC_sub⟩ := (hstab x hm le_rfl).2.1 u ⟨huR, huIm⟩
      have hC := (hI m).indep_left.fundCircuit_isCircuit hucl_m huIm
      have hCsdiff_J : M.fundCircuit u (I m) \ {u} ⊆ J := fun z ⟨hzC, hzu⟩ ↦
        (hJ_cone_iff x hm (hC_sub hzC)).mpr
          ((M.fundCircuit_subset_insert u (I m) hzC).resolve_left hzu)
      exact M.closure_subset_closure hCsdiff_J
        (hC.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit u (I m)))
  have hJ_baseM : (M ↾ W).IsBase J :=
    (isBase_restrict_iff hWM).mpr (hJM.isBasis_of_subset_of_subset_closure inter_subset_left hW_clM)
  have hJ_indN : (N.contractTo W).Indep J := by
    rw [contractTo_def]
    obtain ⟨B₀, hB₀⟩ := N.exists_isBasis (N.E \ W) sdiff_subset
    rw [hB₀.isBasis'.contract_indep_iff]
    refine ⟨by_contra fun hnot_ind ↦ ?_, disjoint_sdiff_left.mono_right inter_subset_left⟩
    obtain ⟨C, hC_sub, hC⟩ := ((not_indep_iff (union_subset (inter_subset_left.trans hWN)
      hB₀.indep.subset_ground)).mp hnot_ind).exists_isCircuit_subset
    obtain ⟨e₀, he₀C, he₀J⟩ : (C ∩ J).Nonempty := ne_empty_iff_nonempty.mp fun hemp ↦
      hC.not_indep (hB₀.indep.subset fun z hzC ↦ (hC_sub hzC).elim
        (fun hzJ ↦ False.elim (eq_empty_iff_forall_notMem.mp hemp z ⟨hzC, hzJ⟩)) id)
    obtain ⟨x, hx⟩ := mem_iUnion.mp he₀J.1
    obtain ⟨m₁, hm₁, he₀R₁⟩ := mem_iUnion₂.mp hx
    obtain ⟨m₂, hm₂⟩ := hJ_fin_sub (hC.finite.inter_of_left J) inter_subset_right
    have hCsdiff_U : C \ J ⊆ U := fun z ⟨hzC, hzJ⟩ ↦
      have hz_notW : z ∈ N.E \ W := hB₀.subset ((hC_sub hzC).resolve_left hzJ)
      by_contra fun hzU ↦ hz_notW.2 (hXW ⟨hE.symm ▸ hz_notW.1, hzU⟩)
    obtain ⟨m₃, hm₃⟩ := exists_subset_of_finite_subset_iUnion_monotone hC.finite.sdiff hmono
      hCsdiff_U
    let n := max m₁ (max m₂ m₃)
    have hn₁ : m₁ ≤ n := le_max_left _ _
    have hn₂ : m₂ ≤ n := (le_max_left m₂ m₃).trans (le_max_right _ _)
    have hn₃ : m₃ ≤ n := (le_max_right m₂ m₃).trans (le_max_right _ _)
    have he₀Rn : e₀ ∈ M.exchangeReachable N (I n) x.val := (hstab x hm₁ hn₁).2.2 he₀R₁
    have hCJ_In : C ∩ J ⊆ I n := hm₂ n hn₂
    have he₀In : e₀ ∈ I n := hCJ_In ⟨he₀C, he₀J⟩
    have hC_cl_In : C ⊆ N.closure (I n) := fun z hzC ↦ (em (z ∈ J)).elim
      (fun hzJ ↦ N.subset_closure (I n) (hI n).subset_ground_right (hCJ_In ⟨hzC, hzJ⟩))
      (fun hzJ ↦ hmono hn₃ (hm₃ ⟨hzC, hzJ⟩))
    obtain ⟨f, ⟨hfC, hfIn⟩, he₀_fC⟩ :=
      hC.exists_mem_fundCircuit_of_subset_closure (hI n).indep_right hC_cl_In ⟨he₀In, he₀C⟩
    have hf_notW : f ∈ N.E \ W :=
      hB₀.subset ((hC_sub hfC).resolve_left fun hfJ ↦ hfIn (hCJ_In ⟨hfC, hfJ⟩))
    have harc : M.exchangeArc N (I n) e₀ f :=
      (exchangeArc_iff_of_mem he₀In).mpr ⟨⟨hf_notW.1, hfIn⟩, hC_cl_In hfC, he₀_fC⟩
    exact hf_notW.2 (mem_iUnion.mpr ⟨x, mem_iUnion₂.mpr ⟨n, hm₁.trans hn₁,
      mem_exchangeReachable_of_exchangeArc hE (hI n).subset_ground_left he₀Rn harc⟩⟩)
  exact hx₀_nloop (hcond.isLoop_of_mem_of_isWave ⟨hWM, hWN, J, hJ_baseM, hJ_indN⟩ (hXW hx₀X))

end KeySpanningLemma

/-! ### 5. Countable Matroid Intersection and Independent-Base Theorems -/

section CountableIntersection

variable {α : Type*} {M N : Matroid α}

/-- If `M` and `N` are finitary matroids on a countable common ground set satisfying
`M.HasStrongWaveCondition N`, then `N` admits an `M`-independent base. -/
theorem HasStrongWaveCondition.exists_isBase_indep_of_countable_finitary [M.Finitary] [N.Finitary]
    (hcnt : M.E.Countable) (hcond : M.HasStrongWaveCondition N) :
    ∃ B, N.IsBase B ∧ M.Indep B := by
  classical
  have hE := hcond.ground_eq
  by_cases hne : M.E.Nonempty
  · obtain ⟨e, he_eq⟩ := hcnt.exists_eq_range hne
    have he_mem : ∀ m, e m ∈ M.E := fun m ↦ he_eq ▸ mem_range_self m
    let step : ℕ → {S : Set α // M.IsNiceFeasible N S} → {S : Set α // M.IsNiceFeasible N S} :=
      fun m s ↦ if hm : e m ∈ s.val then s else
        let hex := s.property.hasStrongWaveCondition_contract.exists_isNiceFeasible_mem_closure
          (hcnt.mono sdiff_subset) (⟨he_mem m, hm⟩ : e m ∈ (M ／ s.val).E)
        ⟨s.val ∪ hex.choose,
          hex.choose_spec.1.union_of_contract s.property.indep_left s.property.indep_right⟩
    let seq : ℕ → {S // M.IsNiceFeasible N S} := Nat.rec ⟨∅, IsNiceFeasible.empty hcond⟩ step
    have hseq : ∃ S : ℕ → Set α, (∀ m, M.IsNiceFeasible N (S m)) ∧
        ∀ m, S m ⊆ S (m + 1) ∧ e m ∈ N.closure (S (m + 1)) := by
      refine ⟨fun m ↦ (seq m).val, fun m ↦ (seq m).property, fun m ↦ ?_⟩
      change (seq m).val ⊆ (step m (seq m)).val ∧ e m ∈ N.closure (step m (seq m)).val
      by_cases hm : e m ∈ (seq m).val
      · simp only [step, hm, ↓reduceDIte]
        exact ⟨Subset.rfl, N.mem_closure_of_mem' hm (hE ▸ he_mem m)⟩
      · simp only [step, hm, ↓reduceDIte]
        let hsw := (seq m).property.hasStrongWaveCondition_contract
        have hcl := (hsw.exists_isNiceFeasible_mem_closure
          (hcnt.mono sdiff_subset) (⟨he_mem m, hm⟩ : e m ∈ (M ／ (seq m).val).E)).choose_spec.2
        rw [contract_closure_eq, union_comm] at hcl; exact ⟨subset_union_left, hcl.1⟩
    obtain ⟨S, hS, hS_step⟩ := hseq
    have hS_mono : Monotone S := monotone_nat_of_le_succ fun m ↦ (hS_step m).1
    set B := ⋃ m, S m
    have hBM : M.Indep B := indep_of_forall_finite_subset_indep B fun F hFB hFfin ↦
      let ⟨m₀, hm₀⟩ := exists_subset_of_finite_subset_iUnion_monotone hFfin hS_mono hFB
      (hS m₀).indep_left.subset hm₀
    have hBN : N.Indep B := indep_of_forall_finite_subset_indep B fun F hFB hFfin ↦
      let ⟨m₀, hm₀⟩ := exists_subset_of_finite_subset_iUnion_monotone hFfin hS_mono hFB
      (hS m₀).indep_right.subset hm₀
    have hsp : N.Spanning B := (spanning_iff_ground_subset_closure hBN.subset_ground).mpr <| by
      rw [← hE, he_eq]; rintro _ ⟨m, rfl⟩
      exact N.closure_subset_closure (subset_iUnion S (m + 1)) (hS_step m).2
    exact ⟨B, hBN.isBase_of_spanning hsp, hBM⟩
  · have hN_emp : N = emptyOn α :=
      ground_eq_empty_iff.mp (hE.symm.trans (not_nonempty_iff_eq_empty.mp hne))
    exact ⟨∅, by simp [hN_emp], M.empty_indep⟩

/-- **Countable finitary independent-base theorem**: if `M` and `N` are finitary matroids on a
countable common ground set satisfying `M.HasWaveCondition N`, then `N` admits an `M`-independent
base. -/
theorem HasWaveCondition.exists_isBase_indep_of_countable_finitary [M.Finitary] [N.Finitary]
    (hcnt : M.E.Countable) (hcond : M.HasWaveCondition N) : ∃ B, N.IsBase B ∧ M.Indep B := by
  obtain ⟨B₁, hB₁N, hB₁M⟩ := hcond.exists_isBase_indep (M.maxWave_isWave N)
  obtain ⟨B₂, hB₂N, hB₂M⟩ := (hasStrongWaveCondition_contract_maxWave_delete
    hcond.ground_eq).exists_isBase_indep_of_countable_finitary (hcnt.mono sdiff_subset)
  exact ⟨B₁ ∪ B₂, hB₁N.union_of_contractTo_isBase_delete hB₂N, union_comm B₂ B₁ ▸
    hB₂M.union_of_contract_indep hB₁M.of_restrict (restrict_indep_iff.mp hB₁M).2⟩

/-- **Countable finitary matroid intersection**: every pair of finitary matroids `M` and `N` on a
countable common ground set `M.E = N.E` satisfies `Matroid.HasIntersectionProperty`. -/
theorem HasIntersectionProperty.of_countable_finitary [M.Finitary] [N.Finitary]
    (hE : M.E = N.E) (hcnt : M.E.Countable) : M.HasIntersectionProperty N :=
  HasIntersectionProperty.of_exists_isBase_indep_contract_maxWave_delete hE
    ((hasWaveCondition_contract_maxWave_delete hE).exists_isBase_indep_of_countable_finitary
      (hcnt.mono sdiff_subset))

/-- **Joó's theorem on Nash-Williams' finitary intersection conjecture**: on any countable carrier
`[Countable α]`, `Matroid.NashWilliamsFinitaryIntersectionConjectureFor α` holds unconditionally. -/
theorem nashWilliamsFinitaryIntersectionConjectureFor_of_countable {α : Type*} [Countable α] :
    NashWilliamsFinitaryIntersectionConjectureFor α :=
  (nashWilliamsFinitaryIntersectionConjectureFor_iff α).mpr fun M _ _ _ hE ↦
    HasIntersectionProperty.of_countable_finitary hE (to_countable M.E)

/-- **Countable nearly finitary matroid intersection**: every pair of nearly finitary matroids `M`
and `N` on a countable common ground set `M.E = N.E` satisfies `Matroid.HasIntersectionProperty`. -/
theorem HasIntersectionProperty.of_countable_nearlyFinitary [M.NearlyFinitary] [N.NearlyFinitary]
    (hE : M.E = N.E) (hcnt : M.E.Countable) : M.HasIntersectionProperty N :=
  HasIntersectionProperty.of_finitarize
    (HasIntersectionProperty.of_countable_finitary (by simp [hE]) (by simpa using hcnt))

/-- **Countable nearly cofinitary matroid intersection**: every pair of nearly cofinitary matroids
`M` and `N` on a countable common ground set `M.E = N.E` satisfies
`Matroid.HasIntersectionProperty`. -/
theorem HasIntersectionProperty.of_countable_nearlyCofinitary
    [M.NearlyCofinitary] [N.NearlyCofinitary]
    (hE : M.E = N.E) (hcnt : M.E.Countable) : M.HasIntersectionProperty N :=
  dual_hasIntersectionProperty_dual_iff.mp
    (HasIntersectionProperty.of_countable_nearlyFinitary (by simp [hE]) (by simpa using hcnt))

/-- **Countable nearly (co)finitary matroid intersection**: if `M` and `N` share a countable ground
set `M.E = N.E` and each of `M` and `N` is either nearly finitary or nearly cofinitary, then
`M.HasIntersectionProperty N` holds. -/
theorem HasIntersectionProperty.of_countable_nearly (hE : M.E = N.E) (hcnt : M.E.Countable)
    (hM : M.NearlyFinitary ∨ M.NearlyCofinitary) (hN : N.NearlyFinitary ∨ N.NearlyCofinitary) :
    M.HasIntersectionProperty N := by
  rcases hM with hMF | hMC <;> rcases hN with hNF | hNC
  · exact @HasIntersectionProperty.of_countable_nearlyFinitary _ _ _ hMF hNF hE hcnt
  · exact @HasIntersectionProperty.of_nearlyFinitary_nearlyCofinitary _ _ _ hMF hNC hE
  · exact @HasIntersectionProperty.of_nearlyCofinitary_nearlyFinitary _ _ _ hMC hNF hE
  · exact @HasIntersectionProperty.of_countable_nearlyCofinitary _ _ _ hMC hNC hE hcnt

/-- For finitary matroids `M` and `N` on a countable common ground set `M.E = N.E`, `N` admits an
`M`-independent base if and only if `M.HasWaveCondition N` holds. -/
theorem exists_isBase_indep_iff_hasWaveCondition_of_countable_finitary [M.Finitary] [N.Finitary]
    (hE : M.E = N.E) (hcnt : M.E.Countable) :
    (∃ B, N.IsBase B ∧ M.Indep B) ↔ M.HasWaveCondition N :=
  (HasIntersectionProperty.of_countable_finitary hE hcnt).exists_isBase_indep_iff_hasWaveCondition

/-- For nearly finitary matroids `M` and `N` on a countable common ground set `M.E = N.E`, `N`
admits an `M`-independent base if and only if `M.HasWaveCondition N` holds. -/
theorem exists_isBase_indep_iff_hasWaveCondition_of_countable_nearlyFinitary
    [M.NearlyFinitary] [N.NearlyFinitary] (hE : M.E = N.E) (hcnt : M.E.Countable) :
    (∃ B, N.IsBase B ∧ M.Indep B) ↔ M.HasWaveCondition N :=
  (HasIntersectionProperty.of_countable_nearlyFinitary hE
    hcnt).exists_isBase_indep_iff_hasWaveCondition

/-- For nearly cofinitary matroids `M` and `N` on a countable common ground set `M.E = N.E`, `N`
admits an `M`-independent base if and only if `M.HasWaveCondition N` holds. -/
theorem exists_isBase_indep_iff_hasWaveCondition_of_countable_nearlyCofinitary
    [M.NearlyCofinitary] [N.NearlyCofinitary] (hE : M.E = N.E) (hcnt : M.E.Countable) :
    (∃ B, N.IsBase B ∧ M.Indep B) ↔ M.HasWaveCondition N :=
  (HasIntersectionProperty.of_countable_nearlyCofinitary hE
    hcnt).exists_isBase_indep_iff_hasWaveCondition

/-- **Countable nearly (co)finitary independent-base wave characterization**: if `M` and `N` share
a countable ground set `M.E = N.E` and each of `M` and `N` is either nearly finitary or nearly
cofinitary, then `N` admits an `M`-independent base if and only if `M.HasWaveCondition N` holds. -/
theorem exists_isBase_indep_iff_hasWaveCondition_of_countable_nearly
    (hE : M.E = N.E) (hcnt : M.E.Countable) (hM : M.NearlyFinitary ∨ M.NearlyCofinitary)
    (hN : N.NearlyFinitary ∨ N.NearlyCofinitary) :
    (∃ B, N.IsBase B ∧ M.Indep B) ↔ M.HasWaveCondition N :=
  (HasIntersectionProperty.of_countable_nearly hE hcnt hM
    hN).exists_isBase_indep_iff_hasWaveCondition

end CountableIntersection

end Matroid
