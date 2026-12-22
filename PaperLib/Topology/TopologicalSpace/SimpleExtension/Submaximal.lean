module

public import PaperLib.Topology.GeneralizedOpen.DeltaTopology
public import PaperLib.Topology.GeneralizedOpen.Preopen
public import PaperLib.Topology.TopologicalSpace.SimpleExtension.Basic

import Mathlib.Topology.Instances.Real.Lemmas

/-!
# RO-Equivalence, RO-Maximality, Submaximal Spaces, and Resolvable Spaces

This module develops preopen density/residual properties, regular-open equivalence and
RO-maximality with respect to Stone's semiregularization `TopologicalSpace.deltaTopology`, the
Bourbaki / Mioduszewski--Rudolf / Arhangel'skiĭ--Collins characterizations of submaximal spaces,
and resolvable spaces in general topology:

1. **Preopen density and residual interior**: `PaperLib.TopologicalSpace.Dense.isPreopen` (every
   dense subset is preopen), `PaperLib.TopologicalSpace.interior_closure_sdiff_eq_empty`
   ($\mathrm{int}(\overline{s} \setminus s) = \emptyset$ for every subset $s$), and
   `PaperLib.TopologicalSpace.IsPreopen.interior_sdiff_eq_empty`
   ($\mathrm{int}(\mathrm{int}(\overline{s}) \setminus s) = \emptyset$ for every preopen set $s$).
2. **RO-equivalence, RO-maximality, and submaximality**:
   `PaperLib.TopologicalSpace.IsROEquivalent`, `PaperLib.TopologicalSpace.IsROMaximal`,
   identification of RO-equivalence with equality of `TopologicalSpace.deltaTopology`
   (`PaperLib.TopologicalSpace.isROEquivalent_iff_deltaTopology_eq`), and the three-way equivalence
   between submaximality (`PaperLib.TopologicalSpace.IsSubmaximalSpace`), openness of every dense
   subset, openness of every preopen subset, and RO-maximality
   (`PaperLib.TopologicalSpace.isSubmaximalSpace_iff_forall_isPreopen_isOpen`,
   `PaperLib.TopologicalSpace.isSubmaximalSpace_iff_forall_dense_isOpen`,
   `PaperLib.TopologicalSpace.isROMaximal_iff_forall_dense_isOpen`,
   `PaperLib.TopologicalSpace.isROMaximal_iff_isSubmaximalSpace`).
3. **Resolvable spaces and witnesses**: `PaperLib.TopologicalSpace.IsResolvableSpace` (existence of
   two disjoint dense subsets), incompatibility of resolvability and submaximality on nonempty
   spaces (`PaperLib.TopologicalSpace.IsResolvableSpace.not_isSubmaximalSpace`), and concrete
   witnesses on discrete spaces and Euclidean $\mathbb{R}$.

## Main declarations

- `PaperLib.TopologicalSpace.Dense.isPreopen`,
  `PaperLib.TopologicalSpace.interior_closure_sdiff_eq_empty`,
  `PaperLib.TopologicalSpace.IsPreopen.interior_sdiff_eq_empty`: preopenness of dense sets and
  empty interior of $\overline{s} \setminus s$ and $\mathrm{int}(\overline{s}) \setminus s$.
- `PaperLib.TopologicalSpace.IsROEquivalent`, `PaperLib.TopologicalSpace.isROEquivalent_def`,
  `PaperLib.TopologicalSpace.isROEquivalent_iff`, `PaperLib.TopologicalSpace.IsROEquivalent.refl`,
  `PaperLib.TopologicalSpace.IsROEquivalent.symm`,
  `PaperLib.TopologicalSpace.IsROEquivalent.trans`,
  `PaperLib.TopologicalSpace.isROEquivalent_deltaTopology`,
  `PaperLib.TopologicalSpace.isROEquivalent_iff_deltaTopology_eq`,
  `PaperLib.TopologicalSpace.IsROMaximal`, `PaperLib.TopologicalSpace.isROMaximal_def`,
  `PaperLib.TopologicalSpace.isROMaximal_iff`: regular-open equivalence, semiregularization
  invariant, and RO-maximality.
- `PaperLib.TopologicalSpace.IsSubmaximalSpace.isOpen_of_isPreopen`,
  `PaperLib.TopologicalSpace.isSubmaximalSpace_of_forall_isPreopen_isOpen`,
  `PaperLib.TopologicalSpace.isSubmaximalSpace_iff_forall_isPreopen_isOpen`,
  `PaperLib.TopologicalSpace.isSubmaximalSpace_of_forall_dense_isOpen`,
  `PaperLib.TopologicalSpace.isSubmaximalSpace_iff_forall_dense_isOpen`,
  `PaperLib.TopologicalSpace.isROMaximal_iff_forall_dense_isOpen`,
  `PaperLib.TopologicalSpace.isROMaximal_iff_isSubmaximalSpace`: submaximal spaces and their
  equivalence with preopen-openness, dense-openness, and RO-maximality.
- `PaperLib.TopologicalSpace.IsResolvableSpace`,
  `PaperLib.TopologicalSpace.isResolvableSpace_iff`,
  `PaperLib.TopologicalSpace.IsResolvableSpace.not_isSubmaximalSpace`,
  `PaperLib.TopologicalSpace.isSubmaximalSpace_of_discreteTopology`,
  `PaperLib.TopologicalSpace.isResolvableSpace_real`,
  `PaperLib.TopologicalSpace.not_isSubmaximalSpace_real`: resolvable spaces and witnesses.

## References

* Anika Njamcul, Aleksandar Pavlović, *On topology expansion using ideals*, arXiv:2312.03197
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology TopologicalSpace

namespace PaperLib.TopologicalSpace

section PreopenResidual

variable {X : Type*} [TopologicalSpace X]

/-- Every dense subset of a topological space is preopen. -/
theorem Dense.isPreopen {s : Set X} (hs : Dense s) : IsPreopen s := by
  rw [isPreopen_iff, hs.closure_eq, interior_univ]
  exact subset_univ s

/-- For every subset $s \subseteq X$, the set $\overline{s} \setminus s$ has empty interior. -/
theorem interior_closure_sdiff_eq_empty {s : Set X} :
    interior (closure s \ s) = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  set W : Set X := interior (closure s \ s)
  have hW_sub : W ⊆ closure s \ s := interior_subset
  have hs_sub : s ⊆ closure s \ W := fun y hy ↦ ⟨subset_closure hy, fun hyW ↦ (hW_sub hyW).2 hy⟩
  have hcl_sub : closure s ⊆ closure s \ W :=
    closure_minimal hs_sub (isClosed_closure.sdiff isOpen_interior)
  exact (hcl_sub (hW_sub hx).1).2 hx

/-- For every preopen subset $s \subseteq X$, the residual set
$\mathrm{int}(\overline{s}) \setminus s$ has empty interior. -/
theorem IsPreopen.interior_sdiff_eq_empty {s : Set X} (_hs : IsPreopen s) :
    interior (interior (closure s) \ s) = ∅ := by
  rw [← subset_empty_iff, ← interior_closure_sdiff_eq_empty (s := s)]
  exact interior_mono fun _ hx ↦ ⟨interior_subset hx.1, hx.2⟩

end PreopenResidual

section ROEquivalenceAndSubmaximal

variable {X : Type*}

private lemma isClosed_of_le_topologicalSpace {t₁ t₂ : TopologicalSpace X} (hle : t₁ ≤ t₂)
    {F : Set X} (hF : @IsClosed X t₂ F) :
    @IsClosed X t₁ F :=
  (@isOpen_compl_iff X _ t₁).mp (hle _ ((@isOpen_compl_iff X _ t₂).mpr hF))

private lemma closure_mono_topologicalSpace {t₁ t₂ : TopologicalSpace X} (hle : t₁ ≤ t₂)
    (s : Set X) :
    @closure X t₁ s ⊆ @closure X t₂ s :=
  @closure_minimal X t₁ s (@closure X t₂ s) (@subset_closure X t₂ s)
    (isClosed_of_le_topologicalSpace hle (@isClosed_closure X t₂ s))

/-- Two topologies $t_1, t_2$ on $X$ are **RO-equivalent** if they have the same regular open
subsets. -/
def IsROEquivalent (t₁ t₂ : TopologicalSpace X) : Prop :=
  ∀ U : Set X, @IsRegularOpen X t₁ U ↔ @IsRegularOpen X t₂ U

/-- Explicit equational unfolding of `PaperLib.TopologicalSpace.IsROEquivalent`. -/
theorem isROEquivalent_def (t₁ t₂ : TopologicalSpace X) :
    IsROEquivalent t₁ t₂ = (∀ U : Set X, @IsRegularOpen X t₁ U ↔ @IsRegularOpen X t₂ U) := by
  rfl

/-- Unfolding characterization of `PaperLib.TopologicalSpace.IsROEquivalent`. -/
theorem isROEquivalent_iff {t₁ t₂ : TopologicalSpace X} :
    IsROEquivalent t₁ t₂ ↔ ∀ U : Set X, @IsRegularOpen X t₁ U ↔ @IsRegularOpen X t₂ U :=
  Iff.rfl

/-- Reflexivity of `PaperLib.TopologicalSpace.IsROEquivalent`. -/
theorem IsROEquivalent.refl (t : TopologicalSpace X) : IsROEquivalent t t :=
  isROEquivalent_iff.mpr fun _ ↦ Iff.rfl

/-- Symmetry of `PaperLib.TopologicalSpace.IsROEquivalent`. -/
theorem IsROEquivalent.symm {t₁ t₂ : TopologicalSpace X} (h : IsROEquivalent t₁ t₂) :
    IsROEquivalent t₂ t₁ :=
  isROEquivalent_iff.mpr fun U ↦ (isROEquivalent_iff.mp h U).symm

/-- Transitivity of `PaperLib.TopologicalSpace.IsROEquivalent`. -/
theorem IsROEquivalent.trans {t₁ t₂ t₃ : TopologicalSpace X}
    (h₁₂ : IsROEquivalent t₁ t₂) (h₂₃ : IsROEquivalent t₂ t₃) :
    IsROEquivalent t₁ t₃ :=
  isROEquivalent_iff.mpr fun U ↦
    (isROEquivalent_iff.mp h₁₂ U).trans (isROEquivalent_iff.mp h₂₃ U)

/-- Every topology $t$ is RO-equivalent to its semiregularization `deltaTopology`. -/
theorem isROEquivalent_deltaTopology (t : TopologicalSpace X) :
    IsROEquivalent (@deltaTopology X t) t :=
  isROEquivalent_iff.mpr fun _ ↦ @isRegularOpen_deltaTopology_iff X t _

/-- Two topologies $t_1, t_2$ on $X$ are RO-equivalent if and only if they have the same
semiregularization `deltaTopology`. -/
theorem isROEquivalent_iff_deltaTopology_eq {t₁ t₂ : TopologicalSpace X} :
    IsROEquivalent t₁ t₂ ↔ @deltaTopology X t₁ = @deltaTopology X t₂ := by
  rw [isROEquivalent_iff]
  refine ⟨fun h ↦ ?_, fun h U ↦ ?_⟩
  · have hb₁ := @isTopologicalBasis_isRegularOpen_deltaTopology X t₁
    have hb₂ := @isTopologicalBasis_isRegularOpen_deltaTopology X t₂
    have hset : {U : Set X | @IsRegularOpen X t₁ U} = {U : Set X | @IsRegularOpen X t₂ U} :=
      Set.ext h
    have heq₁ : @deltaTopology X t₁ = generateFrom {U : Set X | @IsRegularOpen X t₁ U} :=
      @IsTopologicalBasis.eq_generateFrom X (@deltaTopology X t₁) _ hb₁
    have heq₂ : @deltaTopology X t₂ = generateFrom {U : Set X | @IsRegularOpen X t₂ U} :=
      @IsTopologicalBasis.eq_generateFrom X (@deltaTopology X t₂) _ hb₂
    exact heq₁.trans ((congrArg generateFrom hset).trans heq₂.symm)
  · have h₁ := @isRegularOpen_deltaTopology_iff X t₁ U
    have h₂ := @isRegularOpen_deltaTopology_iff X t₂ U
    have h₁₂ :
        @IsRegularOpen X (@deltaTopology X t₁) U ↔
          @IsRegularOpen X (@deltaTopology X t₂) U :=
      (congrArg (fun τ ↦ @IsRegularOpen X τ U) h).to_iff
    exact h₁.symm.trans (h₁₂.trans h₂)

/-- A topology $t$ on $X$ is **RO-maximal** if no strictly finer topology $t' \le t$ is
RO-equivalent to $t$. -/
def IsROMaximal (t : TopologicalSpace X) : Prop :=
  ∀ t' : TopologicalSpace X, IsROEquivalent t t' → t' ≤ t → t' = t

/-- Explicit equational unfolding of `PaperLib.TopologicalSpace.IsROMaximal`. -/
theorem isROMaximal_def (t : TopologicalSpace X) :
    IsROMaximal t = (∀ t' : TopologicalSpace X, IsROEquivalent t t' → t' ≤ t → t' = t) := by
  rfl

/-- Unfolding characterization of `PaperLib.TopologicalSpace.IsROMaximal`. -/
theorem isROMaximal_iff {t : TopologicalSpace X} :
    IsROMaximal t ↔ ∀ t' : TopologicalSpace X, IsROEquivalent t t' → t' ≤ t → t' = t :=
  Iff.rfl

/-- In a submaximal topological space, every preopen subset is open. -/
theorem IsSubmaximalSpace.isOpen_of_isPreopen {X : Type*} [TopologicalSpace X]
    (hX : IsSubmaximalSpace X) {s : Set X} (hs : IsPreopen s) : IsOpen s := by
  have hD : Dense (s ∪ (closure s)ᶜ) := by
    rw [dense_iff_closure_eq, closure_union]
    refine eq_univ_of_univ_subset fun x _ ↦ ?_
    by_cases hx : x ∈ closure s
    · exact Or.inl hx
    · exact Or.inr (subset_closure hx)
  have hD_open : IsOpen (s ∪ (closure s)ᶜ) := hX.isOpen_of_dense hD
  have heq : (s ∪ (closure s)ᶜ) ∩ interior (closure s) = s := by
    ext x
    simp only [mem_inter_iff, mem_union, mem_compl_iff]
    refine ⟨?_, fun hxs ↦ ⟨Or.inl hxs, isPreopen_iff.mp hs hxs⟩⟩
    rintro ⟨hxs | hx_ncl, hx_int⟩
    · exact hxs
    · exact False.elim (hx_ncl (interior_subset hx_int))
  rw [← heq]
  exact hD_open.inter isOpen_interior

/-- If every preopen subset of a topological space $X$ is open, then $X$ is submaximal. -/
theorem isSubmaximalSpace_of_forall_isPreopen_isOpen {X : Type*} [TopologicalSpace X]
    (h : ∀ ⦃s : Set X⦄, IsPreopen s → IsOpen s) :
    IsSubmaximalSpace X :=
  isSubmaximalSpace_iff.mpr fun _ hD ↦ h (Dense.isPreopen hD)

/-- A topological space $X$ is submaximal if and only if every preopen subset of $X$ is open. -/
theorem isSubmaximalSpace_iff_forall_isPreopen_isOpen {X : Type*} [TopologicalSpace X] :
    IsSubmaximalSpace X ↔ ∀ ⦃s : Set X⦄, IsPreopen s → IsOpen s :=
  ⟨fun h _ hs ↦ h.isOpen_of_isPreopen hs, isSubmaximalSpace_of_forall_isPreopen_isOpen⟩

/-- If every dense subset of a topological space $X$ is open, then $X$ is submaximal. -/
theorem isSubmaximalSpace_of_forall_dense_isOpen {X : Type*} [TopologicalSpace X]
    (h : ∀ ⦃D : Set X⦄, Dense D → IsOpen D) :
    IsSubmaximalSpace X :=
  isSubmaximalSpace_iff.mpr fun _ hD ↦ h hD

/-- A topological space $X$ is submaximal if and only if every dense subset of $X$ is open. -/
theorem isSubmaximalSpace_iff_forall_dense_isOpen {X : Type*} [TopologicalSpace X] :
    IsSubmaximalSpace X ↔ ∀ ⦃D : Set X⦄, Dense D → IsOpen D :=
  ⟨fun h _ hD ↦ h.isOpen_of_dense hD, isSubmaximalSpace_of_forall_dense_isOpen⟩

private lemma closure_simpleExtension_of_isOpen (t : TopologicalSpace X) {D s : Set X}
    (hD : @Dense X t D) (hs : (simpleExtension t D).IsOpen s) :
    @closure X (simpleExtension t D) s = @closure X t s := by
  refine Subset.antisymm (closure_mono_topologicalSpace simpleExtension_le s) ?_
  intro x hx
  rw [@mem_closure_iff X (simpleExtension t D)]
  intro W hW hxW
  rcases (@isOpen_simpleExtension_iff X t D W).mp hW with ⟨U, V, hU, hV, rfl⟩
  rcases hxW with hxU | ⟨hxV, _⟩
  · obtain ⟨y, hyU, hys⟩ := (@mem_closure_iff X t).mp hx U hU hxU
    exact ⟨y, Or.inl hyU, hys⟩
  · obtain ⟨y, hyV, hys⟩ := (@mem_closure_iff X t).mp hx V hV hxV
    rcases (@isOpen_simpleExtension_iff X t D s).mp hs with ⟨Uₛ, Vₛ, hUₛ, hVₛ, hs_eq⟩
    rw [hs_eq] at hys
    rcases hys with hyUₛ | ⟨hyVₛ, hyD⟩
    · obtain ⟨z, ⟨hzV, hzUₛ⟩, hzD⟩ :=
        @Dense.inter_open_nonempty X t D hD (V ∩ Uₛ) (t.isOpen_inter _ _ hV hUₛ) ⟨y, hyV, hyUₛ⟩
      refine ⟨z, Or.inr ⟨hzV, hzD⟩, ?_⟩
      rw [hs_eq]
      exact Or.inl hzUₛ
    · refine ⟨y, Or.inr ⟨hyV, hyD⟩, ?_⟩
      rw [hs_eq]
      exact Or.inr ⟨hyVₛ, hyD⟩

private lemma interior_closure_simpleExtension_of_isOpen (t : TopologicalSpace X) {D s : Set X}
    (hD : @Dense X t D) (hs : (simpleExtension t D).IsOpen s) :
    @interior X (simpleExtension t D) (@closure X (simpleExtension t D) s) =
      @interior X t (@closure X t s) := by
  rw [closure_simpleExtension_of_isOpen t hD hs]
  refine Subset.antisymm ?_ ?_
  · set W : Set X := @interior X (simpleExtension t D) (@closure X t s)
    have hW_open : (simpleExtension t D).IsOpen W :=
      @isOpen_interior X (simpleExtension t D) _
    have hW_sub : W ⊆ @closure X t s := @interior_subset X (simpleExtension t D) _
    rcases (@isOpen_simpleExtension_iff X t D W).mp hW_open with ⟨U, V, hU, hV, hW_eq⟩
    have hV_sub : V ⊆ @closure X t s := by
      intro z hzV
      rw [← @closure_closure X t s, @mem_closure_iff X t]
      intro O hO hzO
      obtain ⟨w, ⟨hwV, hwO⟩, hwD⟩ :=
        @Dense.inter_open_nonempty X t D hD (V ∩ O) (t.isOpen_inter _ _ hV hO) ⟨z, hzV, hzO⟩
      have hwW : w ∈ W := by
        rw [hW_eq]
        exact Or.inr ⟨hwV, hwD⟩
      exact ⟨w, hwO, hW_sub hwW⟩
    have hUV_sub : U ∪ V ⊆ @closure X t s := by
      refine union_subset (Subset.trans ?_ hW_sub) hV_sub
      rw [hW_eq]
      exact subset_union_left
    have hUV_int : U ∪ V ⊆ @interior X t (@closure X t s) :=
      @interior_maximal X t _ _ hUV_sub (@IsOpen.union X _ _ t hU hV)
    rw [hW_eq]
    exact (union_subset_union_right U inter_subset_left).trans hUV_int
  · exact @interior_maximal X (simpleExtension t D) _ _ (@interior_subset X t _)
      (@simpleExtension_le X t D _ (@isOpen_interior X t _))

private lemma isROEquivalent_simpleExtension (t : TopologicalSpace X) {D : Set X}
    (hD : @Dense X t D) :
    IsROEquivalent t (simpleExtension t D) := by
  rw [isROEquivalent_iff]
  intro U
  refine ⟨fun hU ↦ ?_, fun hU ↦ ?_⟩
  · have hUo : (simpleExtension t D).IsOpen U :=
      @simpleExtension_le X t D U (@IsRegularOpen.isOpen X t U hU)
    refine (@isRegularOpen_iff X (simpleExtension t D) U).mpr ?_
    rw [interior_closure_simpleExtension_of_isOpen t hD hUo]
    exact (@isRegularOpen_iff X t U).mp hU
  · have hUo : (simpleExtension t D).IsOpen U :=
      @IsRegularOpen.isOpen X (simpleExtension t D) U hU
    have h' := (@isRegularOpen_iff X (simpleExtension t D) U).mp hU
    rw [interior_closure_simpleExtension_of_isOpen t hD hUo] at h'
    exact (@isRegularOpen_iff X t U).mpr h'

/-- A topology $t$ on $X$ is RO-maximal if and only if every $t$-dense subset of $X$ is
$t$-open. -/
theorem isROMaximal_iff_forall_dense_isOpen (t : TopologicalSpace X) :
    IsROMaximal t ↔ ∀ ⦃D : Set X⦄, @Dense X t D → t.IsOpen D := by
  rw [isROMaximal_iff]
  refine ⟨fun hmax D hD ↦ ?_, fun hdense t' hro hle ↦ ?_⟩
  · have heq : simpleExtension t D = t :=
      hmax (simpleExtension t D) (isROEquivalent_simpleExtension t hD) simpleExtension_le
    rw [← heq]
    exact isOpen_simpleExtension_self
  · refine le_antisymm hle fun s hs ↦ ?_
    set W : Set X := @interior X t' (@closure X t' s)
    have hW_ro_t' : @IsRegularOpen X t' W := @isRegularOpen_interior_closure X t' s
    have hW_ro_t : @IsRegularOpen X t W := (isROEquivalent_iff.mp hro W).mpr hW_ro_t'
    have hW_open : t.IsOpen W := @IsRegularOpen.isOpen X t W hW_ro_t
    have hsW : s ⊆ W := @IsOpen.subset_interior_closure X t' s hs
    have hcl_sub : @closure X t' s ⊆ @closure X t s :=
      closure_mono_topologicalSpace hle s
    set D : Set X := s ∪ (@closure X t s)ᶜ
    have hD_dense : @Dense X t D := by
      rw [@dense_iff_closure_eq X t, @closure_union X t]
      refine eq_univ_of_univ_subset fun x _ ↦ ?_
      by_cases hx : x ∈ @closure X t s
      · exact Or.inl hx
      · exact Or.inr (@subset_closure X t (@closure X t s)ᶜ x hx)
    have hD_open : t.IsOpen D := hdense hD_dense
    have heq : D ∩ W = s := by
      ext x
      simp only [D, mem_inter_iff, mem_union, mem_compl_iff]
      refine ⟨?_, fun hxs ↦ ⟨Or.inl hxs, hsW hxs⟩⟩
      rintro ⟨hxs | hx_ncl, hxW⟩
      · exact hxs
      · exact False.elim (hx_ncl (hcl_sub (@interior_subset X t' (@closure X t' s) x hxW)))
    rw [← heq]
    exact t.isOpen_inter D W hD_open hW_open

/-- A topology $t$ on $X$ is RO-maximal if and only if $(X, t)$ is a submaximal space. -/
theorem isROMaximal_iff_isSubmaximalSpace (t : TopologicalSpace X) :
    IsROMaximal t ↔ @IsSubmaximalSpace X t :=
  (isROMaximal_iff_forall_dense_isOpen t).trans
    (@isSubmaximalSpace_iff_forall_dense_isOpen X t).symm

end ROEquivalenceAndSubmaximal

section ResolvableAndWitnesses

/-- A topological space $X$ is **resolvable** if it admits two disjoint dense subsets. -/
class IsResolvableSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Existence of two disjoint dense subsets of $X$. -/
  exists_disjoint_dense : ∃ A B : Set X, Dense A ∧ Dense B ∧ Disjoint A B

/-- Unfolding characterization of `PaperLib.TopologicalSpace.IsResolvableSpace`. -/
lemma isResolvableSpace_iff {X : Type*} [TopologicalSpace X] :
    IsResolvableSpace X ↔ ∃ A B : Set X, Dense A ∧ Dense B ∧ Disjoint A B :=
  ⟨fun h ↦ h.exists_disjoint_dense, fun h ↦ ⟨h⟩⟩

/-- No nonempty resolvable topological space is submaximal. -/
theorem IsResolvableSpace.not_isSubmaximalSpace (X : Type*) [TopologicalSpace X]
    [Nonempty X] [hres : IsResolvableSpace X] :
    ¬ IsSubmaximalSpace X := by
  intro hsub
  obtain ⟨A, B, hA, hB, hdisj⟩ := hres.exists_disjoint_dense
  have hB_open : IsOpen B := hsub.isOpen_of_dense hB
  obtain ⟨x, hxB, hxA⟩ := hA.inter_open_nonempty B hB_open hB.nonempty
  exact Set.disjoint_left.mp hdisj hxA hxB

/-- Every discrete topological space is submaximal. -/
theorem isSubmaximalSpace_of_discreteTopology (X : Type*) [TopologicalSpace X]
    [DiscreteTopology X] :
    IsSubmaximalSpace X :=
  isSubmaximalSpace_of_forall_dense_isOpen fun s _ ↦ isOpen_discrete s

/-- The Euclidean real line $\mathbb{R}$ is resolvable (witnessed by the rationals and the
irrationals). -/
theorem isResolvableSpace_real : IsResolvableSpace ℝ := by
  refine ⟨Set.range (Rat.cast : ℚ → ℝ), (Set.range (Rat.cast : ℚ → ℝ))ᶜ,
    Rat.denseRange_cast, ?_, disjoint_compl_right⟩
  rw [dense_iff_inter_open]
  intro U hU ⟨x, hxU⟩
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hU_sub : U ⊆ Set.range (Rat.cast : ℚ → ℝ) := fun y hy ↦ by
    by_contra hy_nrat
    have hmem : y ∈ U ∩ (Set.range (Rat.cast : ℚ → ℝ))ᶜ := ⟨hy, hy_nrat⟩
    rw [hne] at hmem
    exact hmem
  rcases Metric.isOpen_iff.mp hU x hxU with ⟨ε, hε, hball⟩
  have hball_cnt : (Metric.ball x ε).Countable :=
    (Set.countable_range (Rat.cast : ℚ → ℝ)).mono (hball.trans hU_sub)
  have huniv_eq :
      (Set.univ : Set ℝ) = ⋃ n : ℤ, (fun y : ℝ ↦ y + (n : ℝ) * ε) '' Metric.ball x ε := by
    ext z
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_image, true_iff]
    set n : ℤ := ⌊(z - x) / ε⌋
    refine ⟨n, z - (n : ℝ) * ε, ?_, sub_add_cancel z _⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 : (n : ℝ) ≤ (z - x) / ε := Int.floor_le _
    have h2 : (z - x) / ε < (n : ℝ) + 1 := Int.lt_floor_add_one _
    rw [le_div_iff₀ hε] at h1
    rw [div_lt_iff₀ hε] at h2
    constructor <;> linarith
  have huniv_cnt : (Set.univ : Set ℝ).Countable := by
    rw [huniv_eq]
    exact Set.countable_iUnion fun _ ↦ hball_cnt.image _
  exact Set.not_countable_univ huniv_cnt

/-- The Euclidean real line $\mathbb{R}$ is not submaximal. -/
theorem not_isSubmaximalSpace_real : ¬ IsSubmaximalSpace ℝ :=
  @IsResolvableSpace.not_isSubmaximalSpace ℝ _ inferInstance isResolvableSpace_real

end ResolvableAndWitnesses

end PaperLib.TopologicalSpace
