module

public import PaperLib.Combinatorics.InfiniteMatroid.AugmentingPath
public import Mathlib.Combinatorics.Matroid.Minor.Contract
public import Mathlib.Combinatorics.Matroid.Sum

import PaperLib.Combinatorics.InfiniteMatroid.Wave

/-!
# Bowler–Carmesin Packing–Covering Duality and Partition-Matroid Intersection

This module formalizes the Bowler–Carmesin packing–covering property for arbitrary (possibly
infinite) families of matroids on a common ground set and establishes its equivalence with the
matroid intersection property between a direct-sum matroid and a fiber partition matroid on the
product ground carrier `α × ι`:

1. **Packing–covering property (`Matroid.HasPackingCovering`)**: a nonempty indexed family
   `M : ι → Matroid α` on a common ground set `E` satisfies the packing–covering property if `E`
   splits into disjoint sets `Ep` and `Ec` such that the restrictions `M i ↾ Ep` admit pairwise
   disjoint bases `B i` (`packing` on `Ep`) while the contractions `M i ／ Ep` admit independent
   sets `I i` covering `Ec` (`covering` on `Ec`). Shrinking a cover produces an equivalent
   pairwise-disjoint cover characterization (`Matroid.hasPackingCovering_iff_pairwise_disjoint`).
2. **Product direct sum and fiber partition matroids (`Matroid.indexedSum`,
   `Matroid.fiberPartition`)**: on `α × ι`, `indexedSum M` is the direct sum of `M i` along fibers
   `α × {i}`, and `fiberPartition E ι` is the rank-`1`-per-element partition matroid on
   `E ×ˢ Set.univ` whose circuits are pairs `{(e, i), (e, j)}` (`i ≠ j`) of size `2`. Both preserve
   finitariness (`Matroid.instFinitaryIndexedSum`, `Matroid.instFinitaryFiberPartition`).
3. **Equivalence with matroid intersection and conjecture corollaries**: for any nonempty family on
   a common ground set `E`, `HasPackingCovering M E` holds if and only if `indexedSum M` and
   `fiberPartition E ι` satisfy `HasIntersectionProperty`. Specializing to the two-matroid family
   `fun b : Bool ↦ cond b M N✶` recovers `M.HasIntersectionProperty N`, yielding the global
   equivalence with `Matroid.NashWilliamsIntersectionConjectureFor`, conditional finitary and
   countable-finitary packing–covering implications, unconditional finite packing–covering
   theorems, and `[Nontrivial α]` witnesses.

## Main declarations

- `Matroid.HasPackingCovering`, `Matroid.hasPackingCovering_def`,
  `Matroid.hasPackingCovering_iff_pairwise_disjoint`, `Matroid.hasPackingCovering_comp_equiv_iff`:
  the Bowler–Carmesin packing–covering predicate, its disjoint-cover characterization, and index
  equivalence invariance.
- `Matroid.indexedSum`, `Matroid.indexedSum_ground`, `Matroid.indexedSum_indep_iff`,
  `Matroid.indexedSum_isBase_iff`, `Matroid.indexedSum_isBasis_iff`,
  `Matroid.mem_indexedSum_closure_iff`, `Matroid.instFinitaryIndexedSum`: direct-sum matroid on
  `α × ι` and its finitariness instance.
- `Matroid.fiberPartition`, `Matroid.fiberPartition_ground`, `Matroid.fiberPartition_indep_iff`,
  `Matroid.fiberPartition_isBase_iff`, `Matroid.fiberPartition_isCircuit_iff`,
  `Matroid.mem_fiberPartition_closure_iff`, `Matroid.instFinitaryFiberPartition`: fiber partition
  matroid on `E ×ˢ Set.univ`, circuit characterization, and finitariness instance.
- `Matroid.hasPackingCovering_iff_hasIntersectionProperty`: equivalence between packing–covering of
  `M` on `E` and `(indexedSum M).HasIntersectionProperty (fiberPartition E ι)`.
- `Matroid.HasPackingCovering.hasIntersectionProperty_of_dual`,
  `Matroid.HasIntersectionProperty.hasPackingCovering_dual`,
  `Matroid.hasPackingCovering_cond_dual_iff`: two-matroid equivalence via `(M, N✶)`.
- `Matroid.forall_nashWilliamsIntersectionConjectureFor_iff_packingCovering`,
  `Matroid.NashWilliamsFinitaryIntersectionConjectureFor.hasPackingCovering`,
  `Matroid.HasPackingCovering.of_finite`, `Matroid.hasPackingCovering_of_finite`: open-conjecture
  equivalences, conditional finitary corollaries, and unconditional finite theorems.

## References

* Attila Joó, *Proof of Nash-Williams' Intersection Conjecture for countable matroids*,
  arXiv:1912.13253 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Function

namespace Matroid

universe u v w

/-! ### 1. Bowler–Carmesin Packing–Covering Property -/

section PackingCovering

variable {α : Type u} {ι : Type v} {ι' : Type w} {M : ι → Matroid α} {E : Set α}

/-- A family of matroids `M : ι → Matroid α` satisfies the **Bowler–Carmesin packing–covering
property** on `E` if `ι` is nonempty, every `M i` has ground set `E`, and there exists a disjoint
bipartition `E = Ep ∪ Ec` such that the restrictions `M i ↾ Ep` admit pairwise disjoint bases
`B i` while the contractions `M i ／ Ep` admit independent sets `I i` covering `Ec`. -/
def HasPackingCovering (M : ι → Matroid α) (E : Set α) : Prop :=
  Nonempty ι ∧ (∀ i, (M i).E = E) ∧
    ∃ Ep Ec : Set α, Disjoint Ep Ec ∧ Ep ∪ Ec = E ∧
      (∃ B : ι → Set α, Pairwise (Disjoint on B) ∧ ∀ i, (M i ↾ Ep).IsBase (B i)) ∧
      (∃ I : ι → Set α, (⋃ i, I i) = Ec ∧ ∀ i, (M i ／ Ep).Indep (I i))

/-- Definitional unfolding of `Matroid.HasPackingCovering`. -/
theorem hasPackingCovering_def (M : ι → Matroid α) (E : Set α) :
    HasPackingCovering M E ↔
      Nonempty ι ∧ (∀ i, (M i).E = E) ∧
        ∃ Ep Ec : Set α, Disjoint Ep Ec ∧ Ep ∪ Ec = E ∧
          (∃ B : ι → Set α, Pairwise (Disjoint on B) ∧ ∀ i, (M i ↾ Ep).IsBase (B i)) ∧
          (∃ I : ι → Set α, (⋃ i, I i) = Ec ∧ ∀ i, (M i ／ Ep).Indep (I i)) :=
  Iff.rfl

/-- Every family satisfying `Matroid.HasPackingCovering` has a nonempty index type. -/
theorem HasPackingCovering.nonempty (h : HasPackingCovering M E) : Nonempty ι := h.1

/-- Every matroid in a family satisfying `HasPackingCovering M E` has ground set `E`. -/
theorem HasPackingCovering.ground_eq (h : HasPackingCovering M E) (i : ι) : (M i).E = E := h.2.1 i

/-- Characterization of `Matroid.HasPackingCovering` when `[Nonempty ι]` and `∀ i, (M i).E = E`
already hold. -/
theorem hasPackingCovering_iff [Nonempty ι] (hE : ∀ i, (M i).E = E) :
    HasPackingCovering M E ↔
      ∃ Ep Ec : Set α, Disjoint Ep Ec ∧ Ep ∪ Ec = E ∧
        (∃ B : ι → Set α, Pairwise (Disjoint on B) ∧ ∀ i, (M i ↾ Ep).IsBase (B i)) ∧
        (∃ I : ι → Set α, (⋃ i, I i) = Ec ∧ ∀ i, (M i ／ Ep).Indep (I i)) := by
  rw [hasPackingCovering_def, and_iff_right ‹Nonempty ι›, and_iff_right hE]

/-- **Disjoint-cover characterization of `HasPackingCovering`**: any covering family `I' i` of `Ec`
by `(M i ／ Ep)`-independent sets can be shrunk to a pairwise disjoint family `I i` partitioning
`Ec`. -/
theorem hasPackingCovering_iff_pairwise_disjoint :
    HasPackingCovering M E ↔
      Nonempty ι ∧ (∀ i, (M i).E = E) ∧
        ∃ Ep Ec : Set α, Disjoint Ep Ec ∧ Ep ∪ Ec = E ∧
          (∃ B : ι → Set α, Pairwise (Disjoint on B) ∧ ∀ i, (M i ↾ Ep).IsBase (B i)) ∧
          (∃ I : ι → Set α, Pairwise (Disjoint on I) ∧ (⋃ i, I i) = Ec ∧
            ∀ i, (M i ／ Ep).Indep (I i)) := by
  refine ⟨fun ⟨hne, hE, Ep, Ec, hdj, hunion, hpack, I', hcov, hind⟩ ↦
    ⟨hne, hE, Ep, Ec, hdj, hunion, hpack, ?_⟩,
    fun ⟨hne, hE, Ep, Ec, hdj, hunion, hpack, I, _, hcov, hind⟩ ↦
      ⟨hne, hE, Ep, Ec, hdj, hunion, hpack, I, hcov, hind⟩⟩
  have hmem : ∀ e ∈ Ec, ∃ i, e ∈ I' i := fun e he ↦ mem_iUnion.mp (hcov ▸ he)
  let I : ι → Set α := fun i ↦ {e : α | ∃ he : e ∈ Ec, (hmem e he).choose = i}
  refine ⟨I, fun i j hij ↦ disjoint_left.mpr fun e ⟨he₁, hi⟩ ⟨he₂, hj⟩ ↦ hij ?_, ?_, fun i ↦ ?_⟩
  · exact hi.symm.trans hj
  · refine Subset.antisymm (iUnion_subset fun i e ⟨he, _⟩ ↦ he) fun e he ↦ ?_
    exact mem_iUnion.mpr ⟨(hmem e he).choose, he, rfl⟩
  · refine (hind i).subset fun e ⟨he, hi⟩ ↦ ?_
    exact hi ▸ (hmem e he).choose_spec

/-- Reindexing a family along an equivalence `f : ι' ≃ ι` preserves `HasPackingCovering`. -/
theorem HasPackingCovering.comp_equiv (h : HasPackingCovering M E) (f : ι' ≃ ι) :
    HasPackingCovering (M ∘ f) E := by
  rcases h with ⟨hne, hE, Ep, Ec, hdj, hunion, ⟨B, hBdj, hB⟩, ⟨I, hIcov, hI⟩⟩
  have hne' : Nonempty ι' := ⟨f.symm hne.some⟩
  refine ⟨hne', fun i ↦ hE (f i), Ep, Ec, hdj, hunion,
    ⟨B ∘ f, fun i j hij ↦ hBdj (f.injective.ne hij), fun i ↦ hB (f i)⟩,
    ⟨I ∘ f, ?_, fun i ↦ hI (f i)⟩⟩
  rw [← hIcov]
  exact f.surjective.iUnion_comp I

/-- Reindexing along `f : ι' ≃ ι` preserves and reflects `Matroid.HasPackingCovering`. -/
@[simp]
theorem hasPackingCovering_comp_equiv_iff (f : ι' ≃ ι) :
    HasPackingCovering (M ∘ f) E ↔ HasPackingCovering M E :=
  ⟨fun h ↦ by
      have h' := h.comp_equiv f.symm
      have heq : (M ∘ f) ∘ f.symm = M := funext fun i ↦ congrArg M (f.apply_symm_apply i)
      rwa [heq] at h',
    fun h ↦ h.comp_equiv f⟩

/-- An empty-indexed family never satisfies `Matroid.HasPackingCovering`. -/
theorem not_hasPackingCovering_of_isEmpty [IsEmpty ι] (M : ι → Matroid α) (E : Set α) :
    ¬ HasPackingCovering M E :=
  fun h ↦ isEmpty_iff.mp ‹IsEmpty ι› h.nonempty.some

/-- Any nonempty family of matroids with empty ground set satisfies `HasPackingCovering M ∅`. -/
theorem hasPackingCovering_empty [Nonempty ι] (hE : ∀ i, (M i).E = ∅) :
    HasPackingCovering M ∅ := by
  refine (hasPackingCovering_iff hE).mpr ⟨∅, ∅, disjoint_empty _, empty_union _, ?_, ?_⟩
  · exact ⟨fun _ ↦ ∅, fun _ _ _ ↦ disjoint_empty _, fun i ↦ by simp⟩
  · exact ⟨fun _ ↦ ∅, by simp, fun i ↦ empty_indep _⟩

end PackingCovering

/-! ### 2. Product Direct-Sum Matroid `indexedSum` and Fiber Partition Matroid `fiberPartition` -/

section IndexedSum

variable {α : Type u} {ι : Type v} {M : ι → Matroid α} {E : Set α}
  {S B I X : Set (α × ι)} {p : α × ι}

/-- The direct-sum matroid `⨁ i, M i` on `α × ι` with ground set `⋃ i, (M i).E ×ˢ {i}`, in which a
subset `S` is independent if and only if `{e | (e, i) ∈ S}` is independent in `M i` for all `i`. -/
def indexedSum (M : ι → Matroid α) : Matroid (α × ι) :=
  (Matroid.sum' M).mapEquiv (Equiv.prodComm ι α)

/-- Definitional expansion of `Matroid.indexedSum`. -/
theorem indexedSum_def (M : ι → Matroid α) :
    indexedSum M = (Matroid.sum' M).mapEquiv (Equiv.prodComm ι α) := rfl

private lemma prodComm_symm_preimage_eq (S : Set (α × ι)) (i : ι) :
    Prod.mk i ⁻¹' ((Equiv.prodComm ι α).symm '' S) = {e : α | (e, i) ∈ S} := by
  ext e
  simp

/-- Ground set of `Matroid.indexedSum`. -/
@[simp, grind =]
theorem indexedSum_ground (M : ι → Matroid α) :
    (indexedSum M).E = ⋃ i, (M i).E ×ˢ ({i} : Set ι) := by
  ext ⟨e, i⟩
  simp [indexedSum]

/-- Elementwise membership in `(indexedSum M).E`. -/
theorem mem_indexedSum_ground_iff : p ∈ (indexedSum M).E ↔ p.1 ∈ (M p.2).E := by
  rcases p with ⟨e, i⟩
  simp

/-- When every `M i` has ground set `E`, the ground set of `indexedSum M` is `E ×ˢ Set.univ`. -/
theorem indexedSum_ground_of_forall_eq (hE : ∀ i, (M i).E = E) :
    (indexedSum M).E = E ×ˢ (univ : Set ι) := by
  ext ⟨e, i⟩
  simp [hE]

/-- Independence characterization of `Matroid.indexedSum`. -/
@[simp, grind =]
theorem indexedSum_indep_iff :
    (indexedSum M).Indep S ↔ ∀ i, (M i).Indep {e | (e, i) ∈ S} := by
  rw [indexedSum_def, mapEquiv_indep_iff, sum'_indep_iff]
  simp_rw [prodComm_symm_preimage_eq]

/-- Independence characterization of `Matroid.indexedSum` with explicit ground-set inclusion. -/
theorem indexedSum_indep_iff_subset :
    (indexedSum M).Indep S ↔
      S ⊆ ⋃ i, (M i).E ×ˢ ({i} : Set ι) ∧ ∀ i, (M i).Indep {e | (e, i) ∈ S} := by
  rw [← indexedSum_ground, ← indexedSum_indep_iff]
  exact ⟨fun h ↦ ⟨h.subset_ground, h⟩, fun h ↦ h.2⟩

/-- Base characterization of `Matroid.indexedSum`. -/
@[simp, grind =]
theorem indexedSum_isBase_iff :
    (indexedSum M).IsBase B ↔ ∀ i, (M i).IsBase {e | (e, i) ∈ B} := by
  rw [indexedSum_def, mapEquiv_isBase_iff, sum'_isBase_iff]
  simp_rw [prodComm_symm_preimage_eq]

/-- Basis characterization of `Matroid.indexedSum`. -/
@[simp, grind =]
theorem indexedSum_isBasis_iff :
    (indexedSum M).IsBasis I X ↔ ∀ i, (M i).IsBasis {e | (e, i) ∈ I} {e | (e, i) ∈ X} := by
  rw [indexedSum_def, mapEquiv_isBasis_iff, sum'_isBasis_iff]
  simp_rw [prodComm_symm_preimage_eq]

/-- Closure in `Matroid.indexedSum` acts fiberwise on each coordinate `i : ι`. -/
theorem mem_indexedSum_closure_iff :
    p ∈ (indexedSum M).closure X ↔ p.1 ∈ (M p.2).closure {e | (e, p.2) ∈ X} := by
  rcases p with ⟨e, i⟩
  obtain ⟨I, hI⟩ := (indexedSum M).exists_isBasis (X ∩ (indexedSum M).E)
  have hI_fib : ∀ j, (M j).IsBasis {x | (x, j) ∈ I} ({x | (x, j) ∈ X} ∩ (M j).E) := by
    intro j
    simpa [mem_indexedSum_ground_iff, Set.ofPred_and] using (indexedSum_isBasis_iff.mp hI) j
  rw [← (indexedSum M).closure_inter_ground X, ← hI.closure_eq_closure,
    ← hI.indep.insert_isBasis_iff_mem_closure, indexedSum_isBasis_iff,
    ← (M i).closure_inter_ground {x | (x, i) ∈ X}, ← (hI_fib i).closure_eq_closure,
    ← (hI_fib i).indep.insert_isBasis_iff_mem_closure]
  have hins_eq : {x | (x, i) ∈ insert (e, i) I} = insert e {x | (x, i) ∈ I} := by
    ext x
    simp
  refine ⟨fun h ↦ hins_eq ▸ h i, fun hi j ↦ ?_⟩
  rcases eq_or_ne j i with rfl | hne
  · rwa [hins_eq]
  · have hother : {x | (x, j) ∈ insert (e, i) I} = {x | (x, j) ∈ I} := by
      ext x
      simp [hne]
    rw [hother]
    exact (hI_fib j).indep.isBasis_self

/-- If every `M i` is finitary, then `indexedSum M` is finitary. -/
instance instFinitaryIndexedSum [∀ i, (M i).Finitary] : (indexedSum M).Finitary := by
  have : (Matroid.sum' M).Finitary := Finitary.sum' fun _ ↦ inferInstance
  rw [indexedSum_def]
  infer_instance

/-- If `ι` is finite and every `M i` is finite, then `indexedSum M` is finite. -/
theorem indexedSum_finite [Finite ι] (hfin : ∀ i, (M i).Finite) : (indexedSum M).Finite :=
  ⟨by
    rw [indexedSum_ground]
    exact finite_iUnion fun i ↦ (hfin i).ground_finite.prod (finite_singleton i)⟩

end IndexedSum

section FiberPartition

variable {α : Type u} {ι : Type v} {E : Set α} {S B I X C : Set (α × ι)} {p : α × ι}

/-- The **fiber partition matroid** on `E ×ˢ Set.univ ⊆ α × ι`, in which `S ⊆ E ×ˢ Set.univ` is
independent if and only if each fiber `{i : ι | (e, i) ∈ S}` (`e ∈ E`) has at most one element. -/
def fiberPartition (E : Set α) (ι : Type v) : Matroid (α × ι) :=
  (freeOn E).comapOn (E ×ˢ (univ : Set ι)) Prod.fst

/-- Definitional expansion of `Matroid.fiberPartition`. -/
theorem fiberPartition_def (E : Set α) (ι : Type v) :
    fiberPartition E ι = (freeOn E).comapOn (E ×ˢ (univ : Set ι)) Prod.fst := rfl

/-- `fiberPartition E ι` coincides with the unrestricted `Prod.fst` pullback of `freeOn E`. -/
theorem fiberPartition_eq_comap (E : Set α) (ι : Type v) :
    fiberPartition E ι = (freeOn E).comap (Prod.fst : α × ι → α) := by
  have hpre : (Prod.fst : α × ι → α) ⁻¹' (freeOn E).E = E ×ˢ (univ : Set ι) := by
    ext ⟨e, i⟩
    simp
  rw [fiberPartition_def, ← hpre, comapOn_preimage_eq]

/-- Ground set of `Matroid.fiberPartition`. -/
@[simp, grind =]
theorem fiberPartition_ground (E : Set α) (ι : Type v) :
    (fiberPartition E ι).E = E ×ˢ (univ : Set ι) := rfl

/-- Elementwise membership in `(fiberPartition E ι).E`. -/
theorem mem_fiberPartition_ground_iff : p ∈ (fiberPartition E ι).E ↔ p.1 ∈ E := by
  rcases p with ⟨e, i⟩
  simp

/-- `InjOn` characterization of independence in `Matroid.fiberPartition`. -/
theorem fiberPartition_indep_iff_injOn :
    (fiberPartition E ι).Indep S ↔ S ⊆ E ×ˢ (univ : Set ι) ∧ S.InjOn Prod.fst := by
  rw [fiberPartition_def, comapOn_indep_iff, freeOn_indep_iff]
  refine ⟨fun ⟨_, hinj, hS⟩ ↦ ⟨hS, hinj⟩, fun ⟨hS, hinj⟩ ↦ ⟨?_, hinj, hS⟩⟩
  rintro _ ⟨⟨e, i⟩, hp, rfl⟩
  exact (hS hp).1

/-- Fiber-subsingleton characterization of independence in `Matroid.fiberPartition`: `S` is
independent iff `S ⊆ E ×ˢ Set.univ` and `|{i : ι | (e, i) ∈ S}| ≤ 1` for every `e ∈ E`. -/
@[simp, grind =]
theorem fiberPartition_indep_iff :
    (fiberPartition E ι).Indep S ↔
      S ⊆ E ×ˢ (univ : Set ι) ∧ ∀ e ∈ E, {i : ι | (e, i) ∈ S}.Subsingleton := by
  rw [fiberPartition_indep_iff_injOn]
  refine and_congr_right fun hS ↦ ⟨fun hinj e _ i₁ hi₁ i₂ hi₂ ↦ ?_, ?_⟩
  · exact (Prod.mk.inj (hinj hi₁ hi₂ rfl)).2
  · rintro hsub ⟨e₁, i₁⟩ hp₁ ⟨e₂, i₂⟩ hp₂ (heq : e₁ = e₂)
    subst heq
    exact Prod.ext rfl (hsub e₁ (hS hp₁).1 hp₁ hp₂)

/-- Basis characterization of `Matroid.fiberPartition`. -/
theorem fiberPartition_isBasis_iff :
    (fiberPartition E ι).IsBasis I X ↔
      X ⊆ E ×ˢ (univ : Set ι) ∧ Prod.fst '' I = Prod.fst '' X ∧ I.InjOn Prod.fst ∧ I ⊆ X := by
  rw [fiberPartition_eq_comap, comap_isBasis_iff, freeOn_isBasis_iff]
  refine ⟨fun ⟨⟨heq, hXE⟩, hinj, hIX⟩ ↦ ⟨?_, heq, hinj, hIX⟩,
    fun ⟨hXE, heq, hinj, hIX⟩ ↦ ⟨⟨heq, ?_⟩, hinj, hIX⟩⟩
  · rintro ⟨e, i⟩ hx
    exact ⟨hXE (mem_image_of_mem Prod.fst hx), mem_univ i⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (hXE hp).1

/-- When `ι` is nonempty, the bases of `fiberPartition E ι` are the subsets of `E ×ˢ Set.univ`
meeting each fiber `{e} ×ˢ Set.univ` (`e ∈ E`) in a unique element. -/
theorem fiberPartition_isBase_iff [Nonempty ι] :
    (fiberPartition E ι).IsBase B ↔
      B ⊆ E ×ˢ (univ : Set ι) ∧ ∀ e ∈ E, ∃! i : ι, (e, i) ∈ B := by
  rw [← isBasis_ground_iff, fiberPartition_ground, fiberPartition_isBasis_iff,
    and_iff_right Subset.rfl]
  have himg : Prod.fst '' (E ×ˢ (univ : Set ι)) = E := fst_image_prod E univ_nonempty
  rw [himg]
  refine ⟨fun ⟨heq, hinj, hBE⟩ ↦ ⟨hBE, fun e heE ↦ ?_⟩,
    fun ⟨hBE, huniq⟩ ↦ ⟨?_, ?_, hBE⟩⟩
  · have heB : e ∈ Prod.fst '' B := heq.symm ▸ heE
    rcases heB with ⟨⟨e', i⟩, hpB, he'⟩
    dsimp only at he'
    subst he'
    exact ⟨i, hpB, fun j hjB ↦ (Prod.mk.inj (hinj hjB hpB rfl)).2⟩
  · refine Subset.antisymm (fun _ ⟨p, hpB, hp_eq⟩ ↦ hp_eq ▸ (hBE hpB).1) fun e heE ↦ ?_
    obtain ⟨i, hiB, _⟩ := huniq e heE
    exact ⟨(e, i), hiB, rfl⟩
  · rintro ⟨e₁, i₁⟩ hp₁ ⟨e₂, i₂⟩ hp₂ (heq : e₁ = e₂)
    subst heq
    obtain ⟨_, _, huniq_e⟩ := huniq e₁ (hBE hp₁).1
    exact Prod.ext rfl ((huniq_e i₁ hp₁).trans (huniq_e i₂ hp₂).symm)

/-- Explicit closure formula for `Matroid.fiberPartition`. -/
theorem fiberPartition_closure_eq (E : Set α) (ι : Type v) (X : Set (α × ι)) :
    (fiberPartition E ι).closure X = (Prod.fst '' X ∩ E) ×ˢ (univ : Set ι) := by
  rw [fiberPartition_eq_comap, comap_closure_eq, freeOn_closure_eq]
  ext ⟨e, i⟩
  exact ⟨fun ⟨hX, he⟩ ↦ ⟨⟨hX, he⟩, mem_univ i⟩, fun ⟨⟨hX, he⟩, _⟩ ↦ ⟨hX, he⟩⟩

/-- Elementwise closure characterization in `Matroid.fiberPartition`. -/
theorem mem_fiberPartition_closure_iff :
    p ∈ (fiberPartition E ι).closure X ↔ p.1 ∈ E ∧ ∃ j : ι, (p.1, j) ∈ X := by
  rcases p with ⟨e, i⟩
  rw [fiberPartition_closure_eq]
  refine ⟨fun ⟨⟨⟨⟨e', j⟩, hj, he'⟩, heE⟩, _⟩ ↦ ?_,
    fun ⟨heE, j, hj⟩ ↦ ⟨⟨⟨(e, j), hj, rfl⟩, heE⟩, mem_univ i⟩⟩
  dsimp only at he' ⊢
  subst e'
  exact ⟨heE, j, hj⟩

/-- `fiberPartition E ι` is always finitary. -/
instance instFinitaryFiberPartition (E : Set α) (ι : Type v) : (fiberPartition E ι).Finitary := by
  rw [fiberPartition_def]
  infer_instance

/-- The circuits of `fiberPartition E ι` are precisely the `2`-element fiber pairs
`{(e, i), (e, j)}` with `e ∈ E` and `i ≠ j`. -/
theorem fiberPartition_isCircuit_iff :
    (fiberPartition E ι).IsCircuit C ↔
      ∃ e ∈ E, ∃ i j : ι, i ≠ j ∧ C = {(e, i), (e, j)} := by
  have hpair_dep : ∀ {e : α} {i j : ι}, e ∈ E → i ≠ j →
      (fiberPartition E ι).Dep {(e, i), (e, j)} := by
    intro e i j he hij
    rw [dep_iff, fiberPartition_ground, fiberPartition_indep_iff]
    refine ⟨fun ⟨_, hsub⟩ ↦ hij (hsub e he (by simp) (by simp)), ?_⟩
    rintro p (rfl | rfl) <;> exact ⟨he, mem_univ _⟩
  constructor
  · intro hC
    have hCE : C ⊆ E ×ˢ (univ : Set ι) := hC.subset_ground
    have hnot : ¬ ∀ e ∈ E, {k : ι | (e, k) ∈ C}.Subsingleton := fun hsub ↦
      hC.not_indep (fiberPartition_indep_iff.mpr ⟨hCE, hsub⟩)
    push Not at hnot
    obtain ⟨e, heE, i, hiC, j, hjC, hij⟩ := hnot
    have hsub : ({(e, i), (e, j)} : Set (α × ι)) ⊆ C := pair_subset hiC hjC
    exact ⟨e, heE, i, j, hij, (hC.eq_of_dep_subset (hpair_dep heE hij) hsub).symm⟩
  · rintro ⟨e, he, i, j, hij, rfl⟩
    rw [isCircuit_iff_dep_forall_sdiff_singleton_indep]
    refine ⟨hpair_dep he hij, fun p hp ↦ fiberPartition_indep_iff_injOn.mpr
      ⟨sdiff_subset.trans (pair_subset ⟨he, mem_univ i⟩ ⟨he, mem_univ j⟩), ?_⟩⟩
    rcases hp with rfl | hp'
    · exact (injOn_singleton Prod.fst (e, j)).mono fun _ ⟨hq, hqp⟩ ↦ hq.resolve_left hqp
    · have hp_eq : p = (e, j) := hp'
      subst hp_eq
      exact (injOn_singleton Prod.fst (e, i)).mono fun _ ⟨hq, hqp⟩ ↦ hq.resolve_right hqp

/-- Every circuit of `fiberPartition E ι` has cardinality `2`. -/
theorem fiberPartition_isCircuit_encard (hC : (fiberPartition E ι).IsCircuit C) :
    C.encard = 2 := by
  obtain ⟨e, _, i, j, hij, rfl⟩ := fiberPartition_isCircuit_iff.mp hC
  exact encard_pair fun h ↦ hij (Prod.mk.inj h).2

/-- When `E` and `ι` are finite, `fiberPartition E ι` is finite. -/
theorem fiberPartition_finite [Finite ι] (hE : E.Finite) : (fiberPartition E ι).Finite :=
  ⟨hE.prod finite_univ⟩

/-- On finite types `α` and `ι`, `fiberPartition E ι` is finite. -/
instance instFiniteFiberPartition [Finite α] [Finite ι] (E : Set α) :
    (fiberPartition E ι).Finite :=
  fiberPartition_finite (toFinite E)

end FiberPartition

/-! ### 3. Packing–Covering ↔ Partition-Matroid Intersection Equivalence & Corollaries -/

section Equivalence

variable {α : Type u} {ι : Type v}

/-- **Bowler–Carmesin Packing–Covering ↔ Partition-Matroid Intersection Equivalence**:
a nonempty family `M : ι → Matroid α` on a common ground set `E` satisfies `HasPackingCovering M E`
if and only if `indexedSum M` and `fiberPartition E ι` satisfy `HasIntersectionProperty` on
`E ×ˢ Set.univ`. -/
theorem hasPackingCovering_iff_hasIntersectionProperty [Nonempty ι] {M : ι → Matroid α}
    {E : Set α} (hE : ∀ i, (M i).E = E) :
    HasPackingCovering M E ↔
      (indexedSum M).HasIntersectionProperty (fiberPartition E ι) := by
  have hgroundM : (indexedSum M).E = E ×ˢ (univ : Set ι) := indexedSum_ground_of_forall_eq hE
  have hground : (indexedSum M).E = (fiberPartition E ι).E := hgroundM
  constructor
  · intro hPC
    obtain ⟨_, _, Ep, Ec, hdj, hunion, ⟨B, hBdj, hB⟩, ⟨I, hIdj, hIcov, hI⟩⟩ :=
      hasPackingCovering_iff_pairwise_disjoint.mp hPC
    have hEpE : Ep ⊆ E := hunion ▸ subset_union_left
    have hEc_eq : E \ Ep = Ec := by
      rw [← hunion, union_sdiff_cancel_left hdj.inter_eq.subset]
    have hBEp : ∀ i, B i ⊆ Ep := fun i ↦ by simpa using (hB i).subset_ground
    have hIEc : ∀ i, I i ⊆ Ec := fun i ↦ hIcov ▸ subset_iUnion I i
    let S : Set (α × ι) := {q | q.1 ∈ B q.2 ∪ I q.2}
    let EM : Set (α × ι) := Ep ×ˢ (univ : Set ι)
    have hSM : (indexedSum M).Indep S := indexedSum_indep_iff.mpr fun i ↦ by
      change (M i).Indep (B i ∪ I i)
      rw [union_comm]
      exact (hI i).union_of_contract_indep (hB i).indep.of_restrict (hBEp i)
    have hSP : (fiberPartition E ι).Indep S := by
      refine fiberPartition_indep_iff_injOn.mpr ⟨?_, ?_⟩
      · rintro ⟨e, i⟩ (hb | hi)
        · exact ⟨hEpE (hBEp i hb), mem_univ i⟩
        · exact ⟨(hunion ▸ subset_union_right) (hIEc i hi), mem_univ i⟩
      · rintro ⟨e₁, i₁⟩ hp₁ ⟨e₂, i₂⟩ hp₂ (heq : e₁ = e₂)
        subst heq
        refine Prod.ext rfl (by_contra fun hne ↦ ?_)
        rcases hp₁ with hb₁ | hi₁ <;> rcases hp₂ with hb₂ | hi₂
        · exact (hBdj hne).notMem_of_mem_left hb₁ hb₂
        · exact hdj.notMem_of_mem_left (hBEp i₁ hb₁) (hIEc i₂ hi₂)
        · exact hdj.notMem_of_mem_left (hBEp i₂ hb₂) (hIEc i₁ hi₁)
        · exact (hIdj hne).notMem_of_mem_left hi₁ hi₂
    rw [hasIntersectionProperty_iff_isBasis]
    refine ⟨hground, S, EM, hgroundM ▸ prod_mono_left hEpE, hSM, hSP, ?_, ?_⟩
    · rw [indexedSum_isBasis_iff]
      intro i
      have hinter : {e | (e, i) ∈ S ∩ EM} = B i := by
        ext e
        refine ⟨fun ⟨hbi, hep, _⟩ ↦ hbi.elim id fun hi ↦
          False.elim (hdj.notMem_of_mem_left hep (hIEc i hi)),
          fun hb ↦ ⟨Or.inl hb, hBEp i hb, mem_univ i⟩⟩
      have hem : {e | (e, i) ∈ EM} = Ep := by ext e; simp [EM]
      rw [hinter, hem]
      exact (isBase_restrict_iff (hE i ▸ hEpE)).mp (hB i)
    · have hsdiff_E : (indexedSum M).E \ EM = Ec ×ˢ (univ : Set ι) := by
        rw [hgroundM, ← hEc_eq]
        ext ⟨e, i⟩
        exact ⟨fun ⟨⟨heE, _⟩, hnot⟩ ↦ ⟨⟨heE, fun hep ↦ hnot ⟨hep, mem_univ i⟩⟩, mem_univ i⟩,
          fun ⟨⟨heE, hnot⟩, _⟩ ↦ ⟨⟨heE, mem_univ i⟩, fun ⟨hep, _⟩ ↦ hnot hep⟩⟩
      have hsdiff_S : S \ EM = {q | q.1 ∈ I q.2} := by
        ext ⟨e, i⟩
        refine ⟨fun ⟨hbi, hnot⟩ ↦ hbi.elim
          (fun hb ↦ False.elim (hnot ⟨hBEp i hb, mem_univ i⟩)) id,
          fun hi ↦ ⟨Or.inr hi, fun ⟨hep, _⟩ ↦ hdj.notMem_of_mem_left hep (hIEc i hi)⟩⟩
      rw [hsdiff_E, fiberPartition_isBasis_iff]
      have himg_S : Prod.fst '' (S \ EM) = Ec := by
        rw [hsdiff_S, ← hIcov]
        ext e
        refine ⟨fun ⟨⟨e', i⟩, hi, he'⟩ ↦ ?_, fun he ↦ ?_⟩
        · dsimp only at hi he'
          subst e'
          exact mem_iUnion.mpr ⟨i, hi⟩
        · obtain ⟨i, hi⟩ := mem_iUnion.mp he
          exact ⟨(e, i), hi, rfl⟩
      have himg_Ec : Prod.fst '' (Ec ×ˢ (univ : Set ι)) = Ec := fst_image_prod Ec univ_nonempty
      refine ⟨prod_mono_left (hunion ▸ subset_union_right), himg_S.trans himg_Ec.symm,
        (fiberPartition_indep_iff_injOn.mp hSP).2.mono sdiff_subset, ?_⟩
      rw [hsdiff_S]
      rintro ⟨e, i⟩ hi
      exact ⟨hIEc i hi, mem_univ i⟩
  · intro hInt
    obtain ⟨_, S, EM, hEM_sub, hSM, hSP, hbM, hbP⟩ := hasIntersectionProperty_iff_isBasis.mp hInt
    rw [hgroundM] at hEM_sub hbP
    obtain ⟨hSE, hSinj⟩ := fiberPartition_indep_iff_injOn.mp hSP
    obtain ⟨_, himg_eq, _, _⟩ := fiberPartition_isBasis_iff.mp hbP
    let Ep : Set α := {e ∈ E | ({e} : Set α) ×ˢ (univ : Set ι) ⊆ EM}
    let Ec : Set α := E \ Ep
    have hEpE : Ep ⊆ E := fun _ h ↦ h.1
    have hEc_fiber : ∀ e ∈ Ec, (∃ j : ι, (e, j) ∈ S \ EM) ∧ ∀ i : ι, (e, i) ∉ S ∩ EM := by
      rintro e ⟨heE, hnot⟩
      have hnot_sub : ¬ (({e} : Set α) ×ˢ (univ : Set ι) ⊆ EM) := fun hsub ↦ hnot ⟨heE, hsub⟩
      obtain ⟨⟨e', k₀⟩, hp_mem, hp_not_EM⟩ := not_subset.mp hnot_sub
      have he' : e' = e := by simpa using hp_mem.1
      subst e'
      have he_img : e ∈ Prod.fst '' ((E ×ˢ (univ : Set ι)) \ EM) :=
        ⟨(e, k₀), ⟨⟨heE, mem_univ k₀⟩, hp_not_EM⟩, rfl⟩
      rw [← himg_eq] at he_img
      rcases he_img with ⟨⟨e₁, j⟩, hjS, he₁⟩
      dsimp only at he₁
      subst e₁
      refine ⟨⟨j, hjS⟩, fun i ⟨hiS, hiEM⟩ ↦ ?_⟩
      have hij : (e, i) = (e, j) := hSinj hiS hjS.1 rfl
      exact hjS.2 (hij ▸ hiEM)
    let B : ι → Set α := fun i ↦ {e ∈ Ep | (e, i) ∈ S}
    let I : ι → Set α := fun i ↦ {e ∈ Ec | (e, i) ∈ S}
    have hB_eq : ∀ i, {e | (e, i) ∈ S ∩ EM} = B i := by
      intro i
      ext e
      simp only [B, mem_ofPred_eq, mem_inter_iff]
      refine ⟨fun ⟨heS, heEM⟩ ↦ ⟨?_, heS⟩, fun ⟨heEp, heS⟩ ↦ ⟨heS, heEp.2 ⟨rfl, mem_univ i⟩⟩⟩
      by_contra hnotEp
      exact (hEc_fiber e ⟨(hSE heS).1, hnotEp⟩).2 i ⟨heS, heEM⟩
    have hB_isBasis : ∀ i, (M i).IsBasis (B i) Ep := by
      intro i
      have hbi := (indexedSum_isBasis_iff.mp hbM) i
      rw [hB_eq i] at hbi
      exact hbi.isBasis_subset (fun _ h ↦ h.1) fun e heEp ↦ heEp.2 ⟨rfl, mem_univ i⟩
    refine ⟨‹Nonempty ι›, hE, Ep, Ec, disjoint_sdiff_self_right, union_sdiff_cancel hEpE, ?_, ?_⟩
    · refine ⟨B, fun i j hij ↦ disjoint_left.mpr fun e he₁ he₂ ↦ hij ?_, fun i ↦ ?_⟩
      · exact (Prod.mk.inj (hSinj he₁.2 he₂.2 rfl)).2
      · exact (isBase_restrict_iff (hE i ▸ hEpE)).mpr (hB_isBasis i)
    · refine ⟨I, Subset.antisymm (iUnion_subset fun i _ h ↦ h.1) fun e heEc ↦ ?_, fun i ↦ ?_⟩
      · obtain ⟨⟨j, hj⟩, _⟩ := hEc_fiber e heEc
        exact mem_iUnion.mpr ⟨j, heEc, hj.1⟩
      · rw [(hB_isBasis i).isBasis'.contract_indep_iff]
        refine ⟨?_, disjoint_sdiff_right.mono_right fun _ h ↦ h.1⟩
        have hsub : I i ∪ B i ⊆ {e | (e, i) ∈ S} := fun e h ↦ h.elim (fun h' ↦ h'.2) fun h' ↦ h'.2
        exact ((indexedSum_indep_iff.mp hSM) i).subset hsub

/-- **Two-Matroid Recovery from `HasPackingCovering`**: if the two-matroid family
`fun b : Bool ↦ cond b M N✶` satisfies `HasPackingCovering` on `M.E`, then `M` and `N` satisfy
`HasIntersectionProperty`. -/
theorem HasPackingCovering.hasIntersectionProperty_of_dual {M N : Matroid α}
    (h : HasPackingCovering (fun b : Bool ↦ cond b M N✶) M.E) :
    M.HasIntersectionProperty N := by
  have hE : M.E = N.E := by simpa using (h.ground_eq false).symm
  obtain ⟨_, _, Ep, Ec, hdj, hunion, ⟨B, hBdj, hB⟩, ⟨I, hIdj, hIcov, hI⟩⟩ :=
    hasPackingCovering_iff_pairwise_disjoint.mp h
  have htf : true ≠ false := by decide
  have hEpM : Ep ⊆ M.E := hunion ▸ subset_union_left
  have hEpN : Ep ⊆ N.E := hE ▸ hEpM
  have hEc_eq_N : N.E \ Ep = Ec := by
    rw [← hE, ← hunion, union_sdiff_cancel_left hdj.inter_eq.subset]
  have hBM : (M ↾ Ep).IsBase (B true) := hB true
  have hBNs : (N✶ ↾ Ep).IsBase (B false) := hB false
  have hIM : (M ／ Ep).Indep (I true) := hI true
  have hINs : (N✶ ／ Ep).Indep (I false) := hI false
  have hBM_sub : B true ⊆ Ep := by simpa using hBM.subset_ground
  have hBNs_sub : B false ⊆ Ep := by simpa using hBNs.subset_ground
  have hINs_sub : I false ⊆ Ec := hIcov ▸ subset_iUnion I false
  have hBM_conN : (N ／ Ec).Indep (B true) := by
    have hbase : (N.contractTo Ep).IsBase (Ep \ B false) := by
      rw [contractTo_isBase_iff_dual_restrict_isBase hEpN sdiff_subset,
        sdiff_sdiff_cancel_left hBNs_sub]
      exact hBNs
    have hsub : B true ⊆ Ep \ B false :=
      subset_sdiff.mpr ⟨hBM_sub, hBdj htf⟩
    have hind : (N.contractTo Ep).Indep (B true) := hbase.indep.subset hsub
    rwa [contractTo_def, hEc_eq_N] at hind
  have hIM_span : (N ↾ Ec).Spanning (I true) := by
    have hdual_eq : N✶ ／ Ep = (N ↾ Ec)✶ := by
      rw [← dual_delete, delete_eq_restrict, hEc_eq_N]
    have hco : (N ↾ Ec).Coindep (I false) := by
      rw [coindep_def, ← hdual_eq]
      exact hINs
    have hsdiff : Ec \ I false = I true := by
      have hu : I true ∪ I false = Ec := by
        rw [← hIcov]
        ext e
        simp [Bool.exists_bool, or_comm]
      have hdj' : Disjoint (I true) (I false) := hIdj htf
      ext e
      exact ⟨fun ⟨he, hnf⟩ ↦ (hu ▸ he).resolve_right hnf,
        fun ht ↦ ⟨hu ▸ Or.inl ht, hdj'.notMem_of_mem_left ht⟩⟩
    have hsp := (coindep_iff_compl_spanning (M := N ↾ Ec) (by simpa using hINs_sub)).mp hco
    rwa [restrict_ground_eq, hsdiff] at hsp
  obtain ⟨JN, hJN, hJN_sub⟩ := hIM_span.exists_isBase_subset
  have hJN_Ec : JN ⊆ Ec := by simpa using hJN.subset_ground
  have hindM : M.Indep (B true ∪ JN) := by
    rw [union_comm]
    exact (hIM.subset hJN_sub).union_of_contract_indep hBM.indep.of_restrict hBM_sub
  have hindN : N.Indep (B true ∪ JN) :=
    hBM_conN.union_of_contract_indep hJN.indep.of_restrict hJN_Ec
  have hinter_Ep : (B true ∪ JN) ∩ Ep = B true := by
    ext e
    simp only [mem_inter_iff, mem_union]
    exact ⟨fun ⟨h1, hep⟩ ↦ h1.elim id fun hjn ↦
      False.elim (hdj.notMem_of_mem_left hep (hJN_Ec hjn)),
      fun hb ↦ ⟨Or.inl hb, hBM_sub hb⟩⟩
  have hsdiff_Ep : (B true ∪ JN) \ Ep = JN := by
    ext e
    simp only [mem_sdiff, mem_union]
    exact ⟨fun ⟨h1, hnot⟩ ↦ h1.elim (fun hb ↦ False.elim (hnot (hBM_sub hb))) id,
      fun hjn ↦ ⟨Or.inr hjn, fun hep ↦ hdj.notMem_of_mem_left hep (hJN_Ec hjn)⟩⟩
  rw [hasIntersectionProperty_iff_restrict_isBase]
  refine ⟨hE, B true ∪ JN, Ep, hEpM, hindM, hindN, ?_, ?_⟩
  · rwa [hinter_Ep]
  · rwa [hsdiff_Ep, hEc_eq_N]

end Equivalence

section ConjectureEquivalence

variable {α : Type u} {ι : Type v}

/-- **Converse Two-Matroid Bridge**: if `M` and `N` satisfy `HasIntersectionProperty`, then the
two-matroid family `fun b : Bool ↦ cond b M N✶` satisfies `HasPackingCovering` on `M.E`. -/
theorem HasIntersectionProperty.hasPackingCovering_dual {M N : Matroid α}
    (h : M.HasIntersectionProperty N) :
    HasPackingCovering (fun b : Bool ↦ cond b M N✶) M.E := by
  obtain ⟨hE, J, Ep, hEpM, hJM, hJN, hbM, hbN⟩ := hasIntersectionProperty_iff_isBasis.mp h
  let Ec : Set α := M.E \ Ep
  have hEpN : Ep ⊆ N.E := hE ▸ hEpM
  have hEcN : Ec ⊆ N.E := hE ▸ sdiff_subset
  have hEc_eq_N : N.E \ Ep = Ec := by simp [Ec, hE]
  have hbN' : N.IsBasis (J \ Ep) Ec := hbN
  obtain ⟨KN, hKN, hJKN⟩ := hJN.exists_isBase_superset
  have hKNE : KN ⊆ N.E := hKN.subset_ground
  have hJEc : J \ Ep ⊆ Ec := sdiff_subset_sdiff_left hJM.subset_ground
  have hKN_Ec : KN ∩ Ec = J \ Ep :=
    (hbN'.eq_of_subset_indep (hKN.indep.inter_right Ec)
      (subset_inter (sdiff_subset.trans hJKN) hJEc) inter_subset_right).symm
  have hKN_union : (KN ∩ Ep) ∪ (J \ Ep) = KN := by
    rw [← hKN_Ec, ← inter_union_distrib_left]
    have hUE : Ep ∪ Ec = N.E := by rw [← hE]; exact union_sdiff_cancel hEpM
    rw [hUE, inter_eq_self_of_subset_left hKNE]
  have hKN_con_indep : (N ／ Ec).Indep (KN ∩ Ep) :=
    hbN'.isBasis'.contract_indep_iff.mpr ⟨hKN_union.symm ▸ hKN.indep,
      (disjoint_sdiff_right.mono_left inter_subset_right).symm⟩
  have hKN_con_base : (N.contractTo Ep).IsBase (KN ∩ Ep) := by
    rw [contractTo_def, hEc_eq_N]
    refine hKN_con_indep.isBase_of_spanning ?_
    have hsp := hKN.spanning.contract Ec
    have hsdiff : KN \ Ec = KN ∩ Ep := by
      ext e
      simp only [Ec, mem_sdiff, mem_inter_iff]
      exact ⟨fun ⟨heK, hnot⟩ ↦ ⟨heK, by_contra fun hnEp ↦ hnot ⟨hE ▸ hKNE heK, hnEp⟩⟩,
        fun ⟨heK, heEp⟩ ↦ ⟨heK, fun h ↦ h.2 heEp⟩⟩
    rwa [hsdiff] at hsp
  have hBNs : (N✶ ↾ Ep).IsBase (Ep \ (KN ∩ Ep)) :=
    (contractTo_isBase_iff_dual_restrict_isBase hEpN inter_subset_right).mp hKN_con_base
  have hfamE : ∀ b : Bool, (cond b M N✶).E = M.E := fun b ↦ by cases b <;> simp [hE]
  rw [hasPackingCovering_iff hfamE]
  refine ⟨Ep, Ec, disjoint_sdiff_self_right, union_sdiff_cancel hEpM, ?_, ?_⟩
  · refine ⟨fun b ↦ cond b (J ∩ Ep) (Ep \ (KN ∩ Ep)), ?_, fun b ↦ ?_⟩
    · intro b₁ b₂ hne
      cases b₁ <;> cases b₂
      · exact False.elim (hne rfl)
      · exact disjoint_left.mpr fun e ⟨heEp, henot⟩ ⟨heJ, _⟩ ↦ henot ⟨hJKN heJ, heEp⟩
      · exact disjoint_left.mpr fun e ⟨heJ, heEp⟩ ⟨_, henot⟩ ↦ henot ⟨hJKN heJ, heEp⟩
      · exact False.elim (hne rfl)
    · cases b
      · exact hBNs
      · exact (isBase_restrict_iff hEpM).mpr hbM
  · refine ⟨fun b ↦ cond b (J \ Ep) (Ec \ (J \ Ep)), ?_, fun b ↦ ?_⟩
    · ext e
      simp only [mem_iUnion, Bool.exists_bool, Bool.cond_false, Bool.cond_true, mem_sdiff]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) fun h1 ↦ ⟨hJM.subset_ground h1.1, h1.2⟩,
        fun heEc ↦ by by_cases hJ : e ∈ J \ Ep <;> tauto⟩
    · cases b
      · change (N✶ ／ Ep).Indep (Ec \ (J \ Ep))
        have hdual_eq : N✶ ／ Ep = (N ↾ Ec)✶ := by
          rw [← dual_delete, delete_eq_restrict, hEc_eq_N]
        rw [hdual_eq]
        have hbase_Ec : (N ↾ Ec).IsBase (J \ Ep) := (isBase_restrict_iff hEcN).mpr hbN'
        have hcompl := hbase_Ec.compl_isBase_dual
        rw [restrict_ground_eq] at hcompl
        exact hcompl.indep
      · change (M ／ Ep).Indep (J \ Ep)
        rw [hbM.isBasis'.contract_indep_iff]
        refine ⟨hJM.subset ?_, disjoint_sdiff_right⟩
        exact union_subset sdiff_subset inter_subset_left

/-- Equivalence between `HasPackingCovering (fun b : Bool ↦ cond b M N✶) M.E` and
`M.HasIntersectionProperty N`. -/
theorem hasPackingCovering_cond_dual_iff {M N : Matroid α} :
    HasPackingCovering (fun b : Bool ↦ cond b M N✶) M.E ↔ M.HasIntersectionProperty N :=
  ⟨HasPackingCovering.hasIntersectionProperty_of_dual,
    HasIntersectionProperty.hasPackingCovering_dual⟩

/-- Conditional implication from `NashWilliamsIntersectionConjectureFor (α × ι)` to
`HasPackingCovering` for any nonempty family of matroids on a common ground set `E`. -/
theorem NashWilliamsIntersectionConjectureFor.hasPackingCovering [Nonempty ι]
    (hNW : NashWilliamsIntersectionConjectureFor (α × ι)) (M : ι → Matroid α) (E : Set α)
    (hE : ∀ i, (M i).E = E) :
    HasPackingCovering M E :=
  (hasPackingCovering_iff_hasIntersectionProperty hE).mpr
    (hNW (indexedSum_ground_of_forall_eq hE))

/-- **Global Equivalence Between Nash-Williams' Intersection Conjecture and Packing–Covering**:
`NashWilliamsIntersectionConjectureFor` holds for all ground carriers in `Type u` if and only if
every nonempty family of matroids in `Type u` on a common ground set satisfies
`HasPackingCovering`. -/
theorem forall_nashWilliamsIntersectionConjectureFor_iff_packingCovering :
    (∀ α : Type u, NashWilliamsIntersectionConjectureFor α) ↔
      ∀ (α ι : Type u) [Nonempty ι] (M : ι → Matroid α) (E : Set α),
        (∀ i, (M i).E = E) → HasPackingCovering M E := by
  refine ⟨fun hNW α ι _ M E hE ↦ (hNW (α × ι)).hasPackingCovering M E hE, fun hPC α M N hE ↦ ?_⟩
  let fam : ULift.{u} Bool → Matroid α := fun b ↦ cond b.down M N✶
  have hne : Nonempty (ULift.{u} Bool) := ⟨⟨true⟩⟩
  have hfamE : ∀ b : ULift.{u} Bool, (fam b).E = M.E := fun ⟨b⟩ ↦ by cases b <;> simp [fam, hE]
  have hpc_ulift : HasPackingCovering fam M.E := hPC α (ULift.{u} Bool) fam M.E hfamE
  have hpc_bool : HasPackingCovering (fun b : Bool ↦ cond b M N✶) M.E :=
    hpc_ulift.comp_equiv Equiv.ulift.symm
  exact hpc_bool.hasIntersectionProperty_of_dual

/-- Conditional implication from `NashWilliamsFinitaryIntersectionConjectureFor (α × ι)` to
`HasPackingCovering` for any nonempty family of finitary matroids on a common ground set `E`. -/
theorem NashWilliamsFinitaryIntersectionConjectureFor.hasPackingCovering [Nonempty ι]
    (hNW : NashWilliamsFinitaryIntersectionConjectureFor (α × ι)) (M : ι → Matroid α)
    [∀ i, (M i).Finitary] (E : Set α) (hE : ∀ i, (M i).E = E) :
    HasPackingCovering M E :=
  (hasPackingCovering_iff_hasIntersectionProperty hE).mpr
    (hNW (indexedSum_ground_of_forall_eq hE))

/-- Global conditional implication from `NashWilliamsFinitaryIntersectionConjectureFor` across
`Type u` to `HasPackingCovering` for all nonempty families of finitary matroids in `Type u`. -/
theorem hasPackingCovering_of_forall_finitaryIntersectionConjecture
    (hNW : ∀ α : Type u, NashWilliamsFinitaryIntersectionConjectureFor α)
    {α ι : Type u} [Nonempty ι] (M : ι → Matroid α) [∀ i, (M i).Finitary]
    (E : Set α) (hE : ∀ i, (M i).E = E) :
    HasPackingCovering M E :=
  (hNW (α × ι)).hasPackingCovering M E hE

/-- Standard Lean axioms countable-finitary reduction: if every pair of finitary matroids on `α × ι`
  sharing a
countable ground set satisfies `HasIntersectionProperty`, then every nonempty countable family of
finitary matroids on a countable ground set `E` satisfies `HasPackingCovering`. -/
theorem hasPackingCovering_of_countable_finitary_intersection [Nonempty ι] [Countable ι]
    (hint : ∀ ⦃P Q : Matroid (α × ι)⦄ [P.Finitary] [Q.Finitary],
      P.E.Countable → P.E = Q.E → P.HasIntersectionProperty Q)
    (M : ι → Matroid α) [∀ i, (M i).Finitary] {E : Set α} (hEc : E.Countable)
    (hE : ∀ i, (M i).E = E) :
    HasPackingCovering M E := by
  rw [hasPackingCovering_iff_hasIntersectionProperty hE]
  have hground : (indexedSum M).E = E ×ˢ (univ : Set ι) := indexedSum_ground_of_forall_eq hE
  exact hint (hground ▸ hEc.prod countable_univ) hground

/-- **Unconditional Finite Packing–Covering Theorem (`E.Finite` form)**: every nonempty
finite-indexed family of matroids sharing a finite ground set `E` satisfies
`HasPackingCovering M E`. -/
theorem HasPackingCovering.of_finite [Nonempty ι] [Finite ι] {M : ι → Matroid α} {E : Set α}
    (hE : ∀ i, (M i).E = E) (hfin : E.Finite) :
    HasPackingCovering M E := by
  have : (fiberPartition E ι).Finite := fiberPartition_finite hfin
  exact (hasPackingCovering_iff_hasIntersectionProperty hE).mpr
    (HasIntersectionProperty.of_finite_right (indexedSum_ground_of_forall_eq hE))

/-- **Unconditional Finite Packing–Covering Theorem (`[Finite E]` form)**: every nonempty
finite-indexed family of matroids sharing a ground set `E` with `[Finite E]` satisfies
`HasPackingCovering M E`. -/
theorem hasPackingCovering_of_finite_subtype [Nonempty ι] [Finite ι] {M : ι → Matroid α}
    {E : Set α} [Finite E] (hE : ∀ i, (M i).E = E) :
    HasPackingCovering M E :=
  HasPackingCovering.of_finite hE (finite_coe_iff.mp ‹Finite E›)

/-- **Unconditional Finite Packing–Covering Theorem (`[Finite α] [Finite ι]` form)**: on any finite
carrier `α` and finite nonempty index type `ι`, every family of matroids on a common ground set `E`
satisfies `HasPackingCovering M E`. -/
theorem hasPackingCovering_of_finite [Finite α] [Nonempty ι] [Finite ι] {M : ι → Matroid α}
    {E : Set α} (hE : ∀ i, (M i).E = E) :
    HasPackingCovering M E :=
  HasPackingCovering.of_finite hE (toFinite E)

/-- Positive non-vacuity witness on any nontrivial ground type: two distinct singleton-base
matroids on `{a, b}` satisfy `HasPackingCovering`. -/
theorem exists_hasPackingCovering (α : Type u) [Nontrivial α] :
    ∃ (M : Bool → Matroid α) (E : Set α),
      E.Nonempty ∧ M true ≠ M false ∧ HasPackingCovering M E := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let E : Set α := {a, b}
  let M : Bool → Matroid α := fun i ↦ cond i (uniqueBaseOn {a} E) (uniqueBaseOn {b} E)
  have hE : ∀ i, (M i).E = E := fun i ↦ by cases i <;> rfl
  have hfin : E.Finite := (finite_singleton b).insert a
  refine ⟨M, E, ⟨a, mem_insert a {b}⟩, fun heq ↦ ?_, HasPackingCovering.of_finite hE hfin⟩
  have heq' : uniqueBaseOn ({a} : Set α) E = uniqueBaseOn ({b} : Set α) E := heq
  have hind : (uniqueBaseOn ({b} : Set α) E).Indep {a} := by
    have ha : (uniqueBaseOn ({a} : Set α) E).Indep {a} := by simp [E]
    exact heq' ▸ ha
  simp [E, hab] at hind

/-- Negative witness on any nontrivial ground type: a `Bool`-indexed family with mismatched ground
sets fails `HasPackingCovering`. -/
theorem exists_not_hasPackingCovering (α : Type u) [Nontrivial α] :
    ∃ (M : Bool → Matroid α) (E : Set α),
      E.Nonempty ∧ ¬ HasPackingCovering M E := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let M : Bool → Matroid α := fun i ↦ cond i (freeOn {a}) (freeOn {b})
  refine ⟨M, {a}, singleton_nonempty a, fun h ↦ ?_⟩
  have hEq : ({b} : Set α) = {a} := h.ground_eq false
  exact hab (singleton_eq_singleton_iff.mp hEq.symm)

end ConjectureEquivalence

end Matroid
