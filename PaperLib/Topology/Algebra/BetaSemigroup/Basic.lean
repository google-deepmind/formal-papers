module

public import PaperLib.Algebra.Group.Pointwise.Set.SyndeticThickSet
public import PaperLib.Order.Filter.BoundedUltralimit
public import PaperLib.Combinatorics.CentralSet.IdealKernel
public import PaperLib.Topology.UniformSpace.AdherenceDuality
public import Mathlib.Combinatorics.Hindman

/-!
# Stone–Čech Semigroup `βS`, Filter Closures, and Meshes

Topological and algebraic foundations of `Ultrafilter S` (`βS`) and filter closures:
1. **FIP and prime filters**: `PaperLib.Set.HasFiniteIntersectionProp`, filter/ultrafilter
   extensions, and `PaperLib.Filter.IsPrime` characterizing ultrafilters among filters.
2. **Stone–Čech base and closures**: `PaperLib.Ultrafilter.isClopen_basic`,
   `PaperLib.Ultrafilter.closure_image_pure_eq`, and
   `PaperLib.Ultrafilter.topologicalSpace_eq_generateFrom_closedBase`.
3. **Stacks, meshes, and filter closures**: `PaperLib.Set.IsStack`, `PaperLib.Set.mesh`
   (`PaperLib.Set.mesh_mesh`, `PaperLib.Filter.grill_eq_mesh`,
   `PaperLib.Filter.mem_grill_iff_hasFiniteIntersectionProp_insert`), and
   `PaperLib.Ultrafilter.filterClosure` (closedness, compactness, nonemptiness, closed-set
   surjectivity, cofinite-free identification, intersection recovery
   `PaperLib.Ultrafilter.biInter_filterClosure_eq`, and union-grill duality
   `PaperLib.Ultrafilter.biUnion_filterClosure_eq`).
4. **Products and `PaperLib.BetaSemigroup`**: `PaperLib.Set.familyMul`,
   `PaperLib.Filter.filterMul`, scoped `PaperLib.BetaSemigroup` right topological semigroup on
   `Ultrafilter S`, and `PaperLib.Ultrafilter.filterClosureSubsemigroup` with minimal ideals and
   idempotents.

## Main definitions

- `PaperLib.Set.HasFiniteIntersectionProp`: finite intersection property for set families.
- `PaperLib.Filter.IsPrime`: primality predicate for filters.
- `PaperLib.Set.IsStack`, `PaperLib.Set.mesh`: upward-closed set families and their dual mesh.
- `PaperLib.Ultrafilter.filterClosure`: closed subset `{p | (p : Filter α) ≤ F}` of `β α`.
- `PaperLib.Set.familyMul`, `PaperLib.Filter.filterMul`: Glazer–Hindman–Strauss products on set
  families and filters.
- `PaperLib.Ultrafilter.instIsRightTopologicalSemigroup`: scoped (`PaperLib.BetaSemigroup`) right
  topological semigroup structure on `Ultrafilter S`.
- `PaperLib.Ultrafilter.filterClosureSubsemigroup`: closed filter-closure subsemigroup of `β S`.

## Main results

- `PaperLib.Filter.exists_le_of_hasFiniteIntersectionProp`,
  `PaperLib.Ultrafilter.exists_mem_of_hasFiniteIntersectionProp`,
  `PaperLib.Filter.hasFiniteIntersectionProp_sets`,
  `PaperLib.Filter.isPrime_iff_exists_ultrafilter`.
- `PaperLib.Ultrafilter.isClopen_basic`,
  `PaperLib.Ultrafilter.topologicalSpace_eq_generateFrom_closedBase`,
  `PaperLib.Ultrafilter.closure_image_pure_eq`, `PaperLib.Set.mesh_mesh`,
  `PaperLib.Set.isStack_mesh`, `PaperLib.Filter.grill_eq_mesh`,
  `PaperLib.Filter.mem_grill_iff_hasFiniteIntersectionProp_insert`.
- `PaperLib.Ultrafilter.isClosed_filterClosure`, `PaperLib.Ultrafilter.isCompact_filterClosure`,
  `PaperLib.Ultrafilter.nonempty_filterClosure`,
  `PaperLib.Ultrafilter.exists_filterClosure_eq_of_isClosed`,
  `PaperLib.Ultrafilter.filterClosure_cofinite_eq_setOf_isFree`,
  `PaperLib.Ultrafilter.biInter_filterClosure_eq`,
  `PaperLib.Filter.mem_iff_forall_mem_filterClosure`,
  `PaperLib.Ultrafilter.biUnion_filterClosure_eq`,
  `PaperLib.Filter.mem_grill_iff_exists_mem_filterClosure`,
  `PaperLib.Ultrafilter.mem_filterClosure_of_subset_grill`.
- `PaperLib.Set.familyMul_assoc`, `PaperLib.Set.isStack_familyMul`,
  `PaperLib.Set.familyMul_biInter_left`, `PaperLib.Set.familyMul_biUnion_left`,
  `PaperLib.Filter.filterMul_neBot`, `PaperLib.Filter.filterMul_assoc`,
  `PaperLib.Filter.filterMul_mono`.
- `PaperLib.Ultrafilter.toFilter_mul`, `PaperLib.Ultrafilter.coe_mul_eq_familyMul`,
  `PaperLib.Ultrafilter.pure_mul`, `PaperLib.Ultrafilter.mul_pure`,
  `PaperLib.Ultrafilter.pure_mul_pure`,
  `PaperLib.Ultrafilter.isMinimalIdeal_minimalIdeal_filterClosureSubsemigroup`,
  `PaperLib.Ultrafilter.exists_mem_minimalIdempotents_filterClosureSubsemigroup`.
- `PaperLib.Ultrafilter.pure_mul_pure_pnat`,
  `PaperLib.Ultrafilter.mul_mem_filterClosure_cofinite_pnat`,
  `PaperLib.Ultrafilter.exists_mem_minimalIdempotents_filterClosure_cofinite_pnat`,
  `PaperLib.Ultrafilter.not_mul_mem_filterClosure_pure_two_pnat`.

## References

- N. Hindman and D. Strauss, *Algebra in the Stone–Čech Compactification*, 2nd ed., De Gruyter,
  Berlin, 2011. DOI: `10.1515/9783110258356`.
- N. Bourbaki, *Elements of Mathematics: General Topology, Part 1*, Hermann / Addison-Wesley, 1966.
* Conner Griffin, *A characterization of piecewise $\mathcal{F}$-syndetic sets*,
  arXiv:2311.09436 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open Filter Set Topology

namespace BetaSemigroup
end BetaSemigroup

/-! ### 1. Finite Intersection Property and Prime Filters -/

section FiniteIntersectionAndPrime

namespace Set

variable {α : Type*}

/-- A family `𝒜 : Set (Set α)` has the *finite intersection property* if every nonempty finite
subfamily `T` of `𝒜` has nonempty intersection `⋂₀ (T : Set (Set α))`. -/
@[expose] def HasFiniteIntersectionProp (𝒜 : Set (Set α)) : Prop :=
  ∀ T : Finset (Set α), T.Nonempty → (T : Set (Set α)) ⊆ 𝒜 → (⋂₀ (T : Set (Set α))).Nonempty

/-- Definitional unfolding of `PaperLib.Set.HasFiniteIntersectionProp`. -/
theorem hasFiniteIntersectionProp_def (𝒜 : Set (Set α)) :
    HasFiniteIntersectionProp 𝒜 =
      (∀ T : Finset (Set α), T.Nonempty → (T : Set (Set α)) ⊆ 𝒜 →
        (⋂₀ (T : Set (Set α))).Nonempty) := rfl

/-- Equivalence characterization of `PaperLib.Set.HasFiniteIntersectionProp`. -/
@[grind =]
theorem hasFiniteIntersectionProp_iff {𝒜 : Set (Set α)} :
    HasFiniteIntersectionProp 𝒜 ↔
      ∀ T : Finset (Set α), T.Nonempty → (T : Set (Set α)) ⊆ 𝒜 →
        (⋂₀ (T : Set (Set α))).Nonempty := Iff.rfl

/-- Any subfamily of a family with the finite intersection property again has the finite
intersection property. -/
theorem HasFiniteIntersectionProp.mono {𝒜 ℬ : Set (Set α)} (hℬ : HasFiniteIntersectionProp ℬ)
    (h𝒜ℬ : 𝒜 ⊆ ℬ) : HasFiniteIntersectionProp 𝒜 :=
  fun T hTne hT ↦ hℬ T hTne (hT.trans h𝒜ℬ)

/-- On a nonempty type `α`, `PaperLib.Set.HasFiniteIntersectionProp 𝒜` is equivalent to requiring
every finite subfamily `T` of `𝒜` (including `T = ∅`) to have nonempty intersection. -/
theorem hasFiniteIntersectionProp_iff_forall_finset [Nonempty α] {𝒜 : Set (Set α)} :
    HasFiniteIntersectionProp 𝒜 ↔
      ∀ T : Finset (Set α), (T : Set (Set α)) ⊆ 𝒜 → (⋂₀ (T : Set (Set α))).Nonempty := by
  refine ⟨fun h T hT ↦ ?_, fun h T _ hT ↦ h T hT⟩
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · simp
  · exact h T hTne hT

end Set

namespace Filter

variable {α : Type*}

/-- On a nonempty type `α`, if `𝒜 : Set (Set α)` has the finite intersection property, then the
filter `Filter.generate 𝒜` is proper (`NeBot`). -/
theorem neBot_generate_of_hasFiniteIntersectionProp [Nonempty α] {𝒜 : Set (Set α)}
    (h𝒜 : Set.HasFiniteIntersectionProp 𝒜) : (Filter.generate 𝒜).NeBot := by
  classical
  rw [Filter.generate_neBot_iff]
  intro t ht hfin
  rw [← hfin.coe_toFinset]
  exact (Set.hasFiniteIntersectionProp_iff_forall_finset.mp h𝒜) hfin.toFinset
    (hfin.coe_toFinset.symm ▸ ht)

/-- On a nonempty type `α`, any family `𝒜 : Set (Set α)` with the finite intersection property
is contained in a proper filter `F` (`F.NeBot` and `F ≤ Filter.generate 𝒜`). -/
theorem exists_le_of_hasFiniteIntersectionProp [Nonempty α] {𝒜 : Set (Set α)}
    (h𝒜 : Set.HasFiniteIntersectionProp 𝒜) :
    ∃ F : Filter α, F.NeBot ∧ F ≤ Filter.generate 𝒜 :=
  ⟨Filter.generate 𝒜, neBot_generate_of_hasFiniteIntersectionProp h𝒜, le_rfl⟩

/-- The underlying set family `F.sets` of any proper filter `F` has the finite intersection
property. -/
theorem hasFiniteIntersectionProp_sets (F : Filter α) [F.NeBot] :
    Set.HasFiniteIntersectionProp F.sets := fun T _ hTF ↦
  Filter.nonempty_of_mem ((Filter.sInter_mem T.finite_toSet).mpr fun _ hA ↦ hTF hA)

/-- A filter `F : Filter α` is *prime* if `F` is proper (`F.NeBot`) and whenever `A ∪ B ∈ F`,
either `A ∈ F` or `B ∈ F`. -/
@[expose] def IsPrime (F : Filter α) : Prop :=
  F.NeBot ∧ ∀ A B : Set α, A ∪ B ∈ F → A ∈ F ∨ B ∈ F

/-- Definitional unfolding of `PaperLib.Filter.IsPrime`. -/
theorem isPrime_def (F : Filter α) :
    IsPrime F = (F.NeBot ∧ ∀ A B : Set α, A ∪ B ∈ F → A ∈ F ∨ B ∈ F) := rfl

/-- Equivalence characterization of `PaperLib.Filter.IsPrime`. -/
@[grind =]
theorem isPrime_iff {F : Filter α} :
    IsPrime F ↔ F.NeBot ∧ ∀ A B : Set α, A ∪ B ∈ F → A ∈ F ∨ B ∈ F := Iff.rfl

/-- Every prime filter `F` is proper (`F.NeBot`). -/
theorem IsPrime.neBot {F : Filter α} (hF : IsPrime F) : F.NeBot := hF.1

/-- Every prime filter `F : Filter α` equals the underlying filter of some ultrafilter
`p : Ultrafilter α`. -/
theorem IsPrime.exists_ultrafilter_eq {F : Filter α} (hF : IsPrime F) :
    ∃ p : Ultrafilter α, (p : Filter α) = F := by
  have _ : F.NeBot := hF.1
  have hcompl : ∀ s : Set α, sᶜ ∉ F ↔ s ∈ F := fun s ↦
    ⟨fun hsc ↦ (hF.2 s sᶜ (by simp)).resolve_right hsc, fun hs ↦ Filter.compl_notMem hs⟩
  exact ⟨Ultrafilter.ofComplNotMemIff F hcompl, rfl⟩

end Filter

namespace Ultrafilter

variable {α : Type*}

/-- On a nonempty type `α`, every family `𝒜 : Set (Set α)` with the finite intersection property
is contained in at least one ultrafilter `p : Ultrafilter α`. -/
theorem exists_mem_of_hasFiniteIntersectionProp [Nonempty α] {𝒜 : Set (Set α)}
    (h𝒜 : Set.HasFiniteIntersectionProp 𝒜) : ∃ p : Ultrafilter α, ∀ A ∈ 𝒜, A ∈ p := by
  obtain ⟨F, hF, hFA⟩ := Filter.exists_le_of_hasFiniteIntersectionProp h𝒜
  have _ := hF
  obtain ⟨p, hp⟩ := Ultrafilter.exists_le F
  exact ⟨p, fun A hA ↦ hp (hFA (Filter.mem_generate_of_mem hA))⟩

/-- The underlying filter `(p : Filter α)` of any ultrafilter `p : Ultrafilter α` is prime. -/
theorem isPrime_coe (p : Ultrafilter α) : Filter.IsPrime (p : Filter α) :=
  ⟨p.neBot, fun _ _ h ↦ Ultrafilter.union_mem_iff.mp h⟩

end Ultrafilter

/-- A filter `F : Filter α` is prime if and only if `F` is the underlying filter of an
ultrafilter `p : Ultrafilter α`. -/
theorem Filter.isPrime_iff_exists_ultrafilter {α : Type*} {F : Filter α} :
    Filter.IsPrime F ↔ ∃ p : Ultrafilter α, (p : Filter α) = F :=
  ⟨Filter.IsPrime.exists_ultrafilter_eq, fun ⟨p, hp⟩ ↦ hp ▸ Ultrafilter.isPrime_coe p⟩

end FiniteIntersectionAndPrime

/-! ### 2. Stone–Čech Closed Base and Basic Closures -/

section StoneCechClosedBase

namespace Ultrafilter

variable {α : Type*}

/-- Every basic set `{u : Ultrafilter α | s ∈ u}` is both closed and open in `Ultrafilter α`. -/
theorem isClopen_basic (s : Set α) : IsClopen {u : Ultrafilter α | s ∈ u} :=
  ⟨ultrafilter_isClosed_basic s, ultrafilter_isOpen_basic s⟩

/-- The Stone–Čech topology `Ultrafilter.topologicalSpace` on `Ultrafilter α` coincides with the
topology generated by the complements `{u : Ultrafilter α | s ∈ u}ᶜ` of nonempty basic closed sets
(`s.Nonempty`). -/
theorem topologicalSpace_eq_generateFrom_closedBase :
    (Ultrafilter.topologicalSpace : TopologicalSpace (Ultrafilter α)) =
      TopologicalSpace.generateFrom
        ((fun s : Set α ↦ {u : Ultrafilter α | s ∈ u}ᶜ) '' {s : Set α | s.Nonempty}) := by
  rcases isEmpty_or_nonempty α with hα | _hα
  · have : IsEmpty (Ultrafilter α) := ⟨fun u ↦ hα.false u.neBot.nonempty.some⟩
    refine TopologicalSpace.ext (funext fun U ↦ propext ?_)
    obtain rfl : U = ∅ := Set.eq_empty_of_isEmpty U
    exact iff_of_true isOpen_empty (@isOpen_empty _ (TopologicalSpace.generateFrom _))
  · refine le_antisymm ?_ ?_
    · refine le_generateFrom ?_
      rintro _ ⟨s, -, rfl⟩
      exact (ultrafilter_isClosed_basic s).isOpen_compl
    · change TopologicalSpace.generateFrom _ ≤
        TopologicalSpace.generateFrom (ultrafilterBasis α)
      refine le_generateFrom ?_
      rintro _ ⟨s, rfl⟩
      dsimp only
      by_cases hs : s = Set.univ
      · subst hs
        have huniv : {u : Ultrafilter α | Set.univ ∈ u} = Set.univ :=
          Set.eq_univ_iff_forall.mpr fun _ ↦ Filter.univ_mem
        rw [huniv]
        exact @isOpen_univ _ (TopologicalSpace.generateFrom _)
      · have hcompl : {u : Ultrafilter α | s ∈ u} = {u : Ultrafilter α | sᶜ ∈ u}ᶜ :=
          Set.ext fun _ ↦ Ultrafilter.compl_notMem_iff.symm
        rw [hcompl]
        exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨sᶜ, Set.nonempty_compl.mpr hs, rfl⟩

/-- In `Ultrafilter α`, the topological closure of `pure '' A` is the basic clopen set
`{p : Ultrafilter α | A ∈ p}`. -/
theorem closure_image_pure_eq (A : Set α) :
    closure ((pure : α → Ultrafilter α) '' A) = {p : Ultrafilter α | A ∈ p} := by
  have hinter : {p : Ultrafilter α | A ∈ p} ∩ Set.range (pure : α → Ultrafilter α) =
      (pure : α → Ultrafilter α) '' A := by
    ext p
    exact ⟨fun ⟨hpA, a, ha⟩ ↦ by subst ha; exact ⟨a, Ultrafilter.mem_pure.mp hpA, rfl⟩,
      fun ⟨a, ha, hp⟩ ↦ by subst hp; exact ⟨Ultrafilter.mem_pure.mpr ha, a, rfl⟩⟩
  refine Set.Subset.antisymm (closure_minimal ?_ (ultrafilter_isClosed_basic A)) ?_
  · rintro _ ⟨a, ha, rfl⟩
    exact Ultrafilter.mem_pure.mpr ha
  · calc
      {p : Ultrafilter α | A ∈ p}
        ⊆ closure ({p : Ultrafilter α | A ∈ p} ∩ Set.range (pure : α → Ultrafilter α)) :=
          denseRange_pure.open_subset_closure_inter (ultrafilter_isOpen_basic A)
      _ = closure ((pure : α → Ultrafilter α) '' A) := by rw [hinter]

end Ultrafilter

end StoneCechClosedBase

/-! ### 3. Stacks, Meshes, and Filter Closures -/

section StacksMeshesAndClosures

namespace Set

variable {α : Type*}

/-- A set family `ℱ : Set (Set α)` is a *stack* if it is upward closed under set inclusion
(`IsUpperSet ℱ`). -/
@[expose] def IsStack (ℱ : Set (Set α)) : Prop := IsUpperSet ℱ

/-- Definitional unfolding of `Set.IsStack`. -/
theorem isStack_def (ℱ : Set (Set α)) : IsStack ℱ = IsUpperSet ℱ := rfl

/-- Equivalence characterization of `Set.IsStack`. -/
@[grind =]
theorem isStack_iff {ℱ : Set (Set α)} :
    IsStack ℱ ↔ ∀ ⦃A B : Set α⦄, A ⊆ B → A ∈ ℱ → B ∈ ℱ := Iff.rfl

/-- Any indexed union `⋃ i ∈ s, ℱ i` of stacks is a stack. -/
theorem isStack_biUnion {ι : Type*} (s : Set ι) (ℱ : ι → Set (Set α))
    (h : ∀ i ∈ s, IsStack (ℱ i)) : IsStack (⋃ i ∈ s, ℱ i) :=
  isUpperSet_iUnion₂ fun i hi ↦ h i hi

/-- The *mesh* `ℱ* = {A : Set α | Aᶜ ∉ ℱ}` of a family `ℱ : Set (Set α)`. -/
@[expose] def mesh (ℱ : Set (Set α)) : Set (Set α) := {A : Set α | Aᶜ ∉ ℱ}

/-- Definitional unfolding of `Set.mesh`. -/
theorem mesh_def (ℱ : Set (Set α)) : mesh ℱ = {A : Set α | Aᶜ ∉ ℱ} := rfl

/-- Membership characterization for `Set.mesh`. -/
@[simp, grind =]
theorem mem_mesh_iff {ℱ : Set (Set α)} {A : Set α} : A ∈ mesh ℱ ↔ Aᶜ ∉ ℱ := Iff.rfl

/-- Double mesh involution: `(ℱ.mesh).mesh = ℱ` for every family `ℱ : Set (Set α)`. -/
@[simp]
theorem mesh_mesh (ℱ : Set (Set α)) : mesh (mesh ℱ) = ℱ := by
  ext A; simp only [mem_mesh_iff, compl_compl, not_not]

/-- Contravariance of `Set.mesh` under inclusion of set families: if `ℱ ⊆ 𝒢`, then
`𝒢.mesh ⊆ ℱ.mesh`. -/
theorem mesh_mono {ℱ 𝒢 : Set (Set α)} (h : ℱ ⊆ 𝒢) : mesh 𝒢 ⊆ mesh ℱ :=
  fun _ hA hAc ↦ hA (h hAc)

/-- The mesh of any stack `ℱ` is again a stack. -/
theorem isStack_mesh {ℱ : Set (Set α)} (hℱ : IsStack ℱ) : IsStack (mesh ℱ) :=
  fun _ _ hAB hA hBc ↦ hA (hℱ (Set.compl_subset_compl.mpr hAB) hBc)

end Set

namespace Filter

variable {α : Type*}

/-- The underlying set family `F.sets` of any filter `F : Filter α` is a stack. -/
theorem isStack_sets (F : Filter α) : Set.IsStack F.sets :=
  fun _ _ hAB hA ↦ Filter.mem_of_superset hA hAB

/-- Choquet's grill `F.grill` coincides with the mesh `Set.mesh F.sets` of `F.sets`. -/
theorem grill_eq_mesh (F : Filter α) : F.grill = Set.mesh F.sets :=
  Set.ext fun _ ↦ Filter.mem_grill_iff_compl_notMem

/-- A subset `A : Set α` belongs to `F.grill` if and only if `insert A F.sets` has the finite
intersection property. -/
theorem mem_grill_iff_hasFiniteIntersectionProp_insert {F : Filter α} {A : Set α} :
    A ∈ F.grill ↔ Set.HasFiniteIntersectionProp (insert A F.sets) := by
  classical
  refine ⟨fun hA T _hTne hT ↦ ?_, fun hFIP ↦ ?_⟩
  · have hinf : (F ⊓ 𝓟 A).NeBot := Filter.mem_grill_iff_inf_principal_neBot.mp hA
    have _ : F.NeBot := Filter.neBot_of_le (inf_le_left : F ⊓ 𝓟 A ≤ F)
    let T' : Finset (Set α) := T.filter (· ≠ A)
    have hInter : (⋂ S ∈ T', S) ∈ F :=
      (Filter.biInter_mem (Finset.finite_toSet T')).mpr fun S hS ↦ by
        have hSmem := Finset.mem_filter.mp hS
        exact (Set.mem_insert_iff.mp (hT hSmem.1)).resolve_left hSmem.2
    by_cases hAT : A ∈ T
    · obtain ⟨x, hx1, hx2⟩ := Filter.nonempty_of_mem
        (Filter.inter_mem_inf hInter (Filter.mem_principal_self A))
      refine ⟨x, Set.mem_sInter.mpr fun S hST ↦ ?_⟩
      by_cases hSA : S = A
      · exact hSA ▸ hx2
      · exact Set.mem_iInter₂.mp hx1 S (Finset.mem_filter.mpr ⟨hST, hSA⟩)
    · have hTT' : T' = T := Finset.filter_eq_self.mpr fun S hS hSA ↦ hAT (hSA ▸ hS)
      obtain ⟨x, hx⟩ := Filter.nonempty_of_mem hInter
      exact ⟨x, Set.mem_sInter.mpr fun S hST ↦ Set.mem_iInter₂.mp hx S (hTT'.symm ▸ hST)⟩
  · refine Filter.mem_grill_iff_compl_notMem.mpr fun hAc ↦ ?_
    let T : Finset (Set α) := {A, Aᶜ}
    have hTsub : (T : Set (Set α)) ⊆ insert A F.sets := fun S hS ↦ by
      simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hS
      rcases hS with rfl | rfl
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ hAc
    obtain ⟨x, hx⟩ := hFIP T ⟨A, Finset.mem_insert_self _ _⟩ hTsub
    exact (Set.mem_sInter.mp hx Aᶜ (by simp [T])) (Set.mem_sInter.mp hx A (by simp [T]))

end Filter

namespace Ultrafilter

variable {α : Type*}

/-- The *filter closure* `filterClosure F` of a filter `F : Filter α` in `Ultrafilter α`,
consisting of all ultrafilters `p` refining `F` (`(p : Filter α) ≤ F`). -/
@[expose] def filterClosure (F : Filter α) : Set (Ultrafilter α) :=
  {p : Ultrafilter α | (p : Filter α) ≤ F}

/-- Definitional unfolding of `Ultrafilter.filterClosure`. -/
theorem filterClosure_def (F : Filter α) :
    filterClosure F = {p : Ultrafilter α | (p : Filter α) ≤ F} := rfl

/-- Membership characterization for `Ultrafilter.filterClosure`. -/
@[simp, grind =]
theorem mem_filterClosure_iff {F : Filter α} {p : Ultrafilter α} :
    p ∈ filterClosure F ↔ (p : Filter α) ≤ F := Iff.rfl

/-- Set-inclusion characterization of `Ultrafilter.filterClosure`. -/
theorem mem_filterClosure_iff_subset {F : Filter α} {p : Ultrafilter α} :
    p ∈ filterClosure F ↔ F.sets ⊆ (p : Filter α).sets := Iff.rfl

/-- Monotonicity of `Ultrafilter.filterClosure` with respect to Mathlib's filter order
(`F ≤ G → filterClosure F ⊆ filterClosure G`). -/
theorem filterClosure_mono : Monotone (filterClosure : Filter α → Set (Ultrafilter α)) :=
  fun _ _ hFG _ hp ↦ hp.trans hFG

/-- Antitonicity of `Ultrafilter.filterClosure` with respect to set inclusion of filter families
(`F.sets ⊆ G.sets → filterClosure G ⊆ filterClosure F`). -/
theorem filterClosure_antitone {F G : Filter α} (h : F.sets ⊆ G.sets) :
    filterClosure G ⊆ filterClosure F := filterClosure_mono h

/-- `Ultrafilter.filterClosure F` is the intersection of the basic clopen sets
`{p : Ultrafilter α | A ∈ p}` indexed by `A ∈ F`. -/
theorem filterClosure_eq_biInter (F : Filter α) :
    filterClosure F = ⋂ A ∈ F, {p : Ultrafilter α | A ∈ p} := by
  ext p
  simp only [mem_filterClosure_iff, Filter.le_def, Set.mem_iInter, Set.mem_ofPred_eq,
    Ultrafilter.mem_coe]

/-- `Ultrafilter.filterClosure F` is closed in `Ultrafilter α`. -/
theorem isClosed_filterClosure (F : Filter α) : IsClosed (filterClosure F) := by
  rw [filterClosure_eq_biInter]
  exact isClosed_biInter fun A _ ↦ ultrafilter_isClosed_basic A

/-- `Ultrafilter.filterClosure F` is compact in `Ultrafilter α`. -/
theorem isCompact_filterClosure (F : Filter α) : IsCompact (filterClosure F) :=
  (isClosed_filterClosure F).isCompact

/-- For any proper filter `F : Filter α`, `Ultrafilter.filterClosure F` is nonempty. -/
theorem nonempty_filterClosure (F : Filter α) [F.NeBot] : (filterClosure F).Nonempty :=
  Filter.exists_ultrafilter_le F

/-- The filter closure of `⊤ : Filter α` is all of `Ultrafilter α`. -/
@[simp]
theorem filterClosure_top : filterClosure (⊤ : Filter α) = Set.univ := by ext p; simp

/-- The filter closure of `⊥ : Filter α` is empty. -/
@[simp]
theorem filterClosure_bot : filterClosure (⊥ : Filter α) = ∅ := by
  ext p; simp [p.neBot.ne]

/-- The filter closure of `𝓟 A` is the basic clopen set `{p : Ultrafilter α | A ∈ p}`. -/
@[simp]
theorem filterClosure_principal (A : Set α) :
    filterClosure (𝓟 A) = {p : Ultrafilter α | A ∈ p} := by
  ext p; exact Filter.le_principal_iff

/-- The filter closure of `pure a : Filter α` is the singleton `{pure a}`. -/
@[simp]
theorem filterClosure_pure (a : α) :
    filterClosure (pure a : Filter α) = {(pure a : Ultrafilter α)} := by
  ext p
  rw [mem_filterClosure_iff, ← Ultrafilter.coe_pure a, Ultrafilter.coe_le_coe,
    Set.mem_singleton_iff]

/-- Every closed subset `C` of `Ultrafilter α` is the filter closure `filterClosure F` of some
filter `F : Filter α`. -/
theorem exists_filterClosure_eq_of_isClosed {C : Set (Ultrafilter α)} (hC : IsClosed C) :
    ∃ F : Filter α, filterClosure F = C := by
  refine ⟨sSup ((Ultrafilter.toFilter : Ultrafilter α → Filter α) '' C), Set.Subset.antisymm ?_ ?_⟩
  · intro p hp
    by_contra hpC
    obtain ⟨B, ⟨s, rfl⟩, hps, hBC⟩ :=
      ultrafilterBasis_is_basis.isOpen_iff.mp hC.isOpen_compl p hpC
    have hsc : sᶜ ∈ sSup ((Ultrafilter.toFilter : Ultrafilter α → Filter α) '' C) := by
      refine Filter.mem_sSup.mpr ?_
      rintro _ ⟨q, hqC, rfl⟩
      exact Ultrafilter.compl_mem_iff_notMem.mpr fun hsq ↦ hBC hsq hqC
    exact Ultrafilter.compl_notMem_iff.mpr hps (hp hsc)
  · intro p hpC
    exact le_sSup (α := Filter α) (Set.mem_image_of_mem _ hpC)

/-- The filter closure of `Filter.cofinite : Filter α` is the set of free ultrafilters on `α`. -/
theorem filterClosure_cofinite_eq_setOf_isFree :
    filterClosure (Filter.cofinite : Filter α) = {p : Ultrafilter α | p.IsFree} := by
  ext p; rw [mem_filterClosure_iff, Set.mem_ofPred_eq, Ultrafilter.isFree_iff]

/-- For any proper filter `F : Filter α`, the intersection of the underlying set families of all
ultrafilters in `filterClosure F` recovers `F.sets`. -/
theorem biInter_filterClosure_eq (F : Filter α) [F.NeBot] :
    (⋂ p ∈ filterClosure F, (p : Filter α).sets) = F.sets := by
  have _ := ‹F.NeBot›
  ext A
  simp only [Set.mem_iInter, Filter.mem_sets, mem_filterClosure_iff]
  exact Filter.mem_iff_ultrafilter.symm

end Ultrafilter

namespace Filter

variable {α : Type*}

/-- For any filter `F : Filter α`, `A ∈ F` if and only if `A ∈ p` for every
`p ∈ Ultrafilter.filterClosure F`. -/
theorem mem_iff_forall_mem_filterClosure {F : Filter α} {A : Set α} :
    A ∈ F ↔ ∀ p ∈ Ultrafilter.filterClosure F, A ∈ p := Filter.mem_iff_ultrafilter

/-- For any filter `F : Filter α`, `A ∈ F.grill` if and only if `A ∈ p` for some
`p ∈ Ultrafilter.filterClosure F`. -/
theorem mem_grill_iff_exists_mem_filterClosure {F : Filter α} {A : Set α} :
    A ∈ F.grill ↔ ∃ p ∈ Ultrafilter.filterClosure F, A ∈ p := by
  refine ⟨fun hA ↦ ?_, fun ⟨p, hpF, hpA⟩ ↦ ?_⟩
  · have hne : (F ⊓ 𝓟 A).NeBot := Filter.mem_grill_iff_inf_principal_neBot.mp hA
    obtain ⟨p, hp⟩ := Ultrafilter.exists_le (F ⊓ 𝓟 A)
    exact ⟨p, hp.trans inf_le_left, Filter.le_principal_iff.mp (hp.trans inf_le_right)⟩
  · refine Filter.mem_grill_iff_compl_notMem.mpr fun hAc ↦ ?_
    exact Ultrafilter.compl_notMem_iff.mpr hpA (hpF hAc)

end Filter

namespace Ultrafilter

variable {α : Type*}

/-- For any proper filter `F : Filter α`, the union of the underlying set families of all
ultrafilters in `filterClosure F` equals `F.grill`. -/
theorem biUnion_filterClosure_eq (F : Filter α) [F.NeBot] :
    (⋃ p ∈ filterClosure F, (p : Filter α).sets) = F.grill := by
  have _ := ‹F.NeBot›
  ext A
  simp only [Set.mem_iUnion, Filter.mem_sets, Ultrafilter.mem_coe, exists_prop]
  exact Filter.mem_grill_iff_exists_mem_filterClosure.symm

/-- If every set belonging to an ultrafilter `p` belongs to `F.grill`, then `p ∈ filterClosure F`.
-/
theorem mem_filterClosure_of_subset_grill {F : Filter α} [F.NeBot] {p : Ultrafilter α}
    (hp : (p : Filter α).sets ⊆ F.grill) : p ∈ filterClosure F := by
  have _ := ‹F.NeBot›
  intro A hAF
  by_contra hAp
  have hAc : Aᶜ ∈ F.grill := hp (Ultrafilter.compl_mem_iff_notMem.mpr hAp)
  exact Filter.mem_grill_iff_compl_notMem.mp hAc (by simpa only [compl_compl] using hAF)

end Ultrafilter

end StacksMeshesAndClosures

/-! ### 4. Set-Family Product, Filter Product, and `BetaSemigroup` -/

section FamilyAndFilterProduct

namespace Set

section Mul

variable {S : Type*} [Mul S]

/-- Product `ℱ ⋆ 𝒢` of two set families `ℱ 𝒢 : Set (Set S)` in a multiplicative carrier `S`:
`A ∈ familyMul ℱ 𝒢 ↔ {x : S | (x * ·) ⁻¹' A ∈ 𝒢} ∈ ℱ`. -/
@[expose] def familyMul (ℱ 𝒢 : Set (Set S)) : Set (Set S) :=
  {A : Set S | {x : S | (x * ·) ⁻¹' A ∈ 𝒢} ∈ ℱ}

/-- Definitional unfolding of `Set.familyMul`. -/
theorem familyMul_def (ℱ 𝒢 : Set (Set S)) :
    familyMul ℱ 𝒢 = {A : Set S | {x : S | (x * ·) ⁻¹' A ∈ 𝒢} ∈ ℱ} := rfl

/-- Membership characterization for `Set.familyMul`. -/
@[simp, grind =]
theorem mem_familyMul_iff {ℱ 𝒢 : Set (Set S)} {A : Set S} :
    A ∈ familyMul ℱ 𝒢 ↔ {x : S | (x * ·) ⁻¹' A ∈ 𝒢} ∈ ℱ := Iff.rfl

/-- The set-family product of two stacks is a stack. -/
theorem isStack_familyMul {ℱ 𝒢 : Set (Set S)} (hℱ : IsStack ℱ) (h𝒢 : IsStack 𝒢) :
    IsStack (familyMul ℱ 𝒢) := fun _ _ hAB hA ↦
  hℱ (fun _ hx ↦ h𝒢 (Set.preimage_mono hAB) hx) hA

/-- Left monotonicity of `Set.familyMul`. -/
theorem familyMul_mono_left {ℱ₁ ℱ₂ 𝒢 : Set (Set S)} (h : ℱ₁ ⊆ ℱ₂) :
    familyMul ℱ₁ 𝒢 ⊆ familyMul ℱ₂ 𝒢 := fun _ hA ↦ h hA

/-- Right monotonicity of `Set.familyMul` when the left factor is a stack. -/
theorem familyMul_mono_right {ℱ 𝒢₁ 𝒢₂ : Set (Set S)} (hℱ : IsStack ℱ) (h : 𝒢₁ ⊆ 𝒢₂) :
    familyMul ℱ 𝒢₁ ⊆ familyMul ℱ 𝒢₂ := fun _ hA ↦ hℱ (fun _ hx ↦ h hx) hA

/-- `Set.familyMul` distributes over indexed intersections in the left factor. -/
theorem familyMul_biInter_left {ι : Type*} (s : Set ι) (ℱ : ι → Set (Set S)) (𝒢 : Set (Set S)) :
    familyMul (⋂ i ∈ s, ℱ i) 𝒢 = ⋂ i ∈ s, familyMul (ℱ i) 𝒢 := by
  ext A; simp only [mem_familyMul_iff, Set.mem_iInter]

/-- `Set.familyMul` distributes over indexed unions in the left factor. -/
theorem familyMul_biUnion_left {ι : Type*} (s : Set ι) (ℱ : ι → Set (Set S)) (𝒢 : Set (Set S)) :
    familyMul (⋃ i ∈ s, ℱ i) 𝒢 = ⋃ i ∈ s, familyMul (ℱ i) 𝒢 := by
  ext A; simp only [mem_familyMul_iff, Set.mem_iUnion]

end Mul

section Semigroup

variable {S : Type*} [Semigroup S]

/-- In a semigroup `S`, `Set.familyMul` expresses membership via `Set.leftPreimageSet`. -/
theorem familyMul_eq_leftPreimageSet (ℱ 𝒢 : Set (Set S)) :
    familyMul ℱ 𝒢 = {A : Set S | {x : S | Set.leftPreimageSet x A ∈ 𝒢} ∈ ℱ} := by
  simp only [familyMul_def, Set.leftPreimageSet_eq_preimage]

/-- In a semigroup `S`, `A ∈ familyMul ℱ 𝒢` iff `{x : S | Set.leftPreimageSet x A ∈ 𝒢} ∈ ℱ`. -/
theorem mem_familyMul_iff_leftPreimageSet {ℱ 𝒢 : Set (Set S)} {A : Set S} :
    A ∈ familyMul ℱ 𝒢 ↔ {x : S | Set.leftPreimageSet x A ∈ 𝒢} ∈ ℱ := by
  rw [familyMul_eq_leftPreimageSet]; rfl

/-- Associativity of `Set.familyMul` on arbitrary set families over a semigroup `S`. -/
theorem familyMul_assoc (ℱ 𝒢 ℋ : Set (Set S)) :
    familyMul (familyMul ℱ 𝒢) ℋ = familyMul ℱ (familyMul 𝒢 ℋ) := by
  ext A
  simp only [mem_familyMul_iff]
  have hpre : ∀ x : S,
      (x * ·) ⁻¹' {y : S | (y * ·) ⁻¹' A ∈ ℋ} =
        {y : S | (y * ·) ⁻¹' ((x * ·) ⁻¹' A) ∈ ℋ} := fun x ↦ by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [show ((x * y) * ·) ⁻¹' A = (y * ·) ⁻¹' ((x * ·) ⁻¹' A) by ext z; simp [mul_assoc]]
  simp_rw [hpre]

end Semigroup

end Set

namespace Filter

section Mul

variable {S : Type*} [Mul S]

/-- The semigroup extension product `F.filterMul G = F.bind fun x ↦ G.map (x * ·)` of two
filters on a multiplicative carrier `S`. -/
@[expose] def filterMul (F G : Filter S) : Filter S := F.bind fun x ↦ G.map (x * ·)

/-- Definitional unfolding of `Filter.filterMul`. -/
theorem filterMul_def (F G : Filter S) :
    filterMul F G = F.bind fun x ↦ G.map (x * ·) := rfl

/-- Membership characterization for `Filter.filterMul`. -/
@[simp, grind =]
theorem mem_filterMul_iff {F G : Filter S} {A : Set S} :
    A ∈ filterMul F G ↔ {x : S | (x * ·) ⁻¹' A ∈ G} ∈ F := Iff.rfl

/-- The underlying set family of `Filter.filterMul F G` equals `Set.familyMul F.sets G.sets`. -/
theorem coe_filterMul_sets (F G : Filter S) :
    (filterMul F G).sets = Set.familyMul F.sets G.sets := rfl

/-- The filter product of two proper filters is proper. -/
theorem filterMul_neBot (F G : Filter S) [F.NeBot] [G.NeBot] : (filterMul F G).NeBot := by
  refine Filter.neBot_iff.mpr fun hbot ↦ ?_
  have hempty : ∅ ∈ filterMul F G := hbot ▸ Filter.mem_bot
  rw [mem_filterMul_iff] at hempty
  have hset : {x : S | (x * ·) ⁻¹' (∅ : Set S) ∈ G} = ∅ := by
    ext x; simp [Filter.empty_notMem]
  rw [hset] at hempty
  exact Filter.empty_notMem F hempty

/-- Monotonicity of `Filter.filterMul` in both filter arguments. -/
theorem filterMul_mono {F₁ F₂ G₁ G₂ : Filter S} (hF : F₁ ≤ F₂) (hG : G₁ ≤ G₂) :
    filterMul F₁ G₁ ≤ filterMul F₂ G₂ :=
  Filter.bind_mono hF (Filter.Eventually.of_forall fun _ ↦ Filter.map_mono hG)

end Mul

section Semigroup

variable {S : Type*} [Semigroup S]

/-- In a semigroup `S`, `A ∈ filterMul F G` iff `{x : S | Set.leftPreimageSet x A ∈ G} ∈ F`. -/
theorem mem_filterMul_iff_leftPreimageSet {F G : Filter S} {A : Set S} :
    A ∈ filterMul F G ↔ {x : S | Set.leftPreimageSet x A ∈ G} ∈ F := by
  simp only [mem_filterMul_iff, Set.leftPreimageSet_eq_preimage]

/-- Associativity of `Filter.filterMul` in a semigroup `S`. -/
theorem filterMul_assoc (F G H : Filter S) :
    filterMul (filterMul F G) H = filterMul F (filterMul G H) :=
  Filter.filter_eq (Set.familyMul_assoc F.sets G.sets H.sets)

end Semigroup

end Filter

end FamilyAndFilterProduct

/-! ### 5. `PaperLib.BetaSemigroup` Instances and Filter-Closure Subsemigroups -/

namespace Ultrafilter

scoped[PaperLib.BetaSemigroup] attribute [instance] Ultrafilter.mul Ultrafilter.semigroup

section

open scoped PaperLib.BetaSemigroup

/-- Under the `PaperLib.BetaSemigroup` scope, `(Ultrafilter S, *)` is a right topological
semigroup for any semigroup `S`. -/
theorem instIsRightTopologicalSemigroup {S : Type*} [Semigroup S] :
    IsRightTopologicalSemigroup (Ultrafilter S) :=
  ⟨Ultrafilter.continuous_mul_left⟩

scoped[PaperLib.BetaSemigroup] attribute [instance]
  PaperLib.Ultrafilter.instIsRightTopologicalSemigroup

end

section BetaSemigroupOps

open scoped PaperLib.BetaSemigroup

/-- Membership characterization for the product `p * q` of two ultrafilters on a multiplicative
carrier `S`. -/
@[grind =]
theorem mem_mul_iff {S : Type*} [Mul S] {p q : Ultrafilter S} {A : Set S} :
    A ∈ p * q ↔ {x : S | (x * ·) ⁻¹' A ∈ q} ∈ p := Iff.rfl

/-- Coercing `p * q : Ultrafilter S` to `Filter S` yields
`PaperLib.Filter.filterMul (p : Filter S) (q : Filter S)`. -/
theorem toFilter_mul {S : Type*} [Mul S] (p q : Ultrafilter S) :
    ((p * q : Ultrafilter S) : Filter S) = Filter.filterMul (p : Filter S) (q : Filter S) :=
  Filter.ext fun _ ↦ Iff.rfl

/-- The underlying set family of `p * q : Ultrafilter S` equals
`PaperLib.Set.familyMul (p : Filter S).sets (q : Filter S).sets`. -/
theorem coe_mul_eq_familyMul {S : Type*} [Mul S] (p q : Ultrafilter S) :
    ((p * q : Ultrafilter S) : Filter S).sets =
      Set.familyMul (p : Filter S).sets (q : Filter S).sets := rfl

/-- Multiplying on the left by `pure a` agrees with `Ultrafilter.map (a * ·)`. -/
theorem pure_mul {S : Type*} [Mul S] (a : S) (q : Ultrafilter S) :
    (pure a : Ultrafilter S) * q = q.map (a * ·) := by
  ext A; simp only [mem_mul_iff, Ultrafilter.mem_map]; exact Ultrafilter.mem_pure

/-- Multiplying on the right by `pure b` agrees with `Ultrafilter.map (· * b)`. -/
theorem mul_pure {S : Type*} [Mul S] (p : Ultrafilter S) (b : S) :
    p * (pure b : Ultrafilter S) = p.map (· * b) := by
  ext A; simp only [mem_mul_iff, Ultrafilter.mem_map]; rfl
scoped[PaperLib.BetaSemigroup] attribute [simp] PaperLib.Ultrafilter.mem_mul_iff
  PaperLib.Ultrafilter.pure_mul PaperLib.Ultrafilter.mul_pure
/-- Multiplication in `Ultrafilter S` extends the multiplication of `S` on principal ultrafilters:
`(pure a : Ultrafilter S) * pure b = pure (a * b)`. -/
theorem pure_mul_pure {S : Type*} [Mul S] (a b : S) :
    (pure a : Ultrafilter S) * pure b = pure (a * b) := by
  rw [pure_mul, Ultrafilter.map_pure]

/-- A filter closure `filterClosure F` closed under ultrafilter multiplication bundled as a
`Subsemigroup (Ultrafilter S)`. -/
@[expose] def filterClosureSubsemigroup {S : Type*} [Semigroup S] (F : Filter S)
    (hmul : ∀ p ∈ filterClosure F, ∀ q ∈ filterClosure F, p * q ∈ filterClosure F) :
    Subsemigroup (Ultrafilter S) where
  carrier := filterClosure F
  mul_mem' {_ _} ha hb := hmul _ ha _ hb

/-- The underlying carrier set of `filterClosureSubsemigroup F hmul` is `filterClosure F`. -/
@[simp]
theorem coe_filterClosureSubsemigroup {S : Type*} [Semigroup S] (F : Filter S)
    (hmul : ∀ p ∈ filterClosure F, ∀ q ∈ filterClosure F, p * q ∈ filterClosure F) :
    ((filterClosureSubsemigroup F hmul : Subsemigroup (Ultrafilter S)) : Set (Ultrafilter S)) =
      filterClosure F := rfl

/-- Membership characterization for `filterClosureSubsemigroup`. -/
@[simp, grind =]
theorem mem_filterClosureSubsemigroup_iff {S : Type*} [Semigroup S] (F : Filter S)
    (hmul : ∀ p ∈ filterClosure F, ∀ q ∈ filterClosure F, p * q ∈ filterClosure F)
    {p : Ultrafilter S} :
    p ∈ filterClosureSubsemigroup F hmul ↔ p ∈ filterClosure F := Iff.rfl

/-- The carrier of `filterClosureSubsemigroup F hmul` is closed in `Ultrafilter S`. -/
theorem isClosed_filterClosureSubsemigroup {S : Type*} [Semigroup S] (F : Filter S)
    (hmul : ∀ p ∈ filterClosure F, ∀ q ∈ filterClosure F, p * q ∈ filterClosure F) :
    IsClosed (filterClosureSubsemigroup F hmul : Set (Ultrafilter S)) :=
  isClosed_filterClosure F

/-- Any `filterClosureSubsemigroup F hmul` is a compact space in the subspace topology. -/
theorem compactSpace_filterClosureSubsemigroup {S : Type*} [Semigroup S] (F : Filter S)
    (hmul : ∀ p ∈ filterClosure F, ∀ q ∈ filterClosure F, p * q ∈ filterClosure F) :
    CompactSpace (filterClosureSubsemigroup F hmul) :=
  isCompact_iff_compactSpace.mp (isCompact_filterClosure F)

/-- Any `filterClosureSubsemigroup F hmul` is Hausdorff in the subspace topology. -/
theorem t2Space_filterClosureSubsemigroup {S : Type*} [Semigroup S] (F : Filter S)
    (hmul : ∀ p ∈ filterClosure F, ∀ q ∈ filterClosure F, p * q ∈ filterClosure F) :
    T2Space (filterClosureSubsemigroup F hmul) := inferInstance

/-- For any proper filter `F`, `filterClosureSubsemigroup F hmul` is nonempty. -/
theorem nonempty_filterClosureSubsemigroup {S : Type*} [Semigroup S] (F : Filter S) [F.NeBot]
    (hmul : ∀ p ∈ filterClosure F, ∀ q ∈ filterClosure F, p * q ∈ filterClosure F) :
    Nonempty (filterClosureSubsemigroup F hmul) :=
  (nonempty_filterClosure F).to_subtype
scoped[PaperLib.BetaSemigroup] attribute [instance]
  PaperLib.Ultrafilter.compactSpace_filterClosureSubsemigroup
  PaperLib.Ultrafilter.nonempty_filterClosureSubsemigroup
/-- For any proper filter `F` whose filter closure is closed under multiplication,
`Semigroup.minimalIdeal (filterClosureSubsemigroup F hmul)` is the unique minimal two-sided ideal
of `filterClosureSubsemigroup F hmul`. -/
theorem isMinimalIdeal_minimalIdeal_filterClosureSubsemigroup {S : Type*} [Semigroup S]
    (F : Filter S) [F.NeBot]
    (hmul : ∀ p ∈ filterClosure F, ∀ q ∈ filterClosure F, p * q ∈ filterClosure F) :
    Semigroup.IsMinimalIdeal (filterClosureSubsemigroup F hmul)
      (Semigroup.minimalIdeal (filterClosureSubsemigroup F hmul)) :=
  Semigroup.isMinimalIdeal_minimalIdeal

/-- For any proper filter `F` whose filter closure is closed under multiplication,
`filterClosureSubsemigroup F hmul` contains an idempotent in its minimal ideal. -/
theorem exists_mem_minimalIdempotents_filterClosureSubsemigroup {S : Type*} [Semigroup S]
    (F : Filter S) [F.NeBot]
    (hmul : ∀ p ∈ filterClosure F, ∀ q ∈ filterClosure F, p * q ∈ filterClosure F) :
    ∃ e : filterClosureSubsemigroup F hmul,
      e ∈ Semigroup.minimalIdempotents (filterClosureSubsemigroup F hmul) :=
  Semigroup.exists_mem_minimalIdempotents

end BetaSemigroupOps

end Ultrafilter

/-! ### 6. `[Nontrivial]` Separation Witnesses -/

section Witnesses

open scoped PaperLib.BetaSemigroup

/-- Concrete principal-product identity on `Multiplicative ℕ+`:
`pure (ofAdd 2) * pure (ofAdd 3) = pure (ofAdd 5)`. -/
theorem Ultrafilter.pure_mul_pure_pnat :
    (pure (Multiplicative.ofAdd (2 : ℕ+)) : Ultrafilter (Multiplicative ℕ+)) *
        pure (Multiplicative.ofAdd (3 : ℕ+)) =
      pure (Multiplicative.ofAdd (5 : ℕ+)) := by
  rw [Ultrafilter.pure_mul_pure, ← ofAdd_add]
  rfl

/-- Positive witness for closedness of `PaperLib.Ultrafilter.filterClosure` under multiplication:
in `Multiplicative ℕ+`, every left translation `m ↦ x * m` is injective, so
`PaperLib.Ultrafilter.filterClosure Filter.cofinite` is closed under `*` (indeed a left ideal). -/
theorem Ultrafilter.mul_mem_filterClosure_cofinite_pnat {p q : Ultrafilter (Multiplicative ℕ+)}
    (_hp : p ∈ Ultrafilter.filterClosure (Filter.cofinite : Filter (Multiplicative ℕ+)))
    (hq : q ∈ Ultrafilter.filterClosure (Filter.cofinite : Filter (Multiplicative ℕ+))) :
    p * q ∈ Ultrafilter.filterClosure (Filter.cofinite : Filter (Multiplicative ℕ+)) := by
  intro A hA
  rw [Filter.mem_cofinite] at hA
  rw [Ultrafilter.mem_coe, Ultrafilter.mem_mul_iff]
  refine Filter.mem_of_superset Filter.univ_mem fun x _ ↦ hq ?_
  rw [Filter.mem_cofinite]
  exact hA.preimage (mul_right_injective x).injOn

private theorem pnat_infinite : Infinite (Multiplicative ℕ+) :=
  Infinite.of_injective Multiplicative.ofAdd Multiplicative.ofAdd.injective

/-- Existence of a minimal idempotent inside the free-ultrafilter subsemigroup
`filterClosureSubsemigroup (Filter.cofinite : Filter (Multiplicative ℕ+))`. -/
theorem Ultrafilter.exists_mem_minimalIdempotents_filterClosure_cofinite_pnat :
    ∃ e : Ultrafilter.filterClosureSubsemigroup (Filter.cofinite : Filter (Multiplicative ℕ+))
        (fun _ hp _ hq ↦ Ultrafilter.mul_mem_filterClosure_cofinite_pnat hp hq),
      e ∈ Semigroup.minimalIdempotents _ := by
  have : Infinite (Multiplicative ℕ+) := pnat_infinite
  exact Ultrafilter.exists_mem_minimalIdempotents_filterClosureSubsemigroup
    (Filter.cofinite : Filter (Multiplicative ℕ+))
    (fun _ hp _ hq ↦ Ultrafilter.mul_mem_filterClosure_cofinite_pnat hp hq)

/-- Negative witness for closedness of `PaperLib.Ultrafilter.filterClosure` under multiplication:
`filterClosure (pure (Multiplicative.ofAdd 2))` is not closed under `*` on `Multiplicative ℕ+`. -/
theorem Ultrafilter.not_mul_mem_filterClosure_pure_two_pnat :
    ∃ p ∈ Ultrafilter.filterClosure (pure (Multiplicative.ofAdd (2 : ℕ+)) :
        Filter (Multiplicative ℕ+)),
      ∃ q ∈ Ultrafilter.filterClosure (pure (Multiplicative.ofAdd (2 : ℕ+)) :
        Filter (Multiplicative ℕ+)),
        p * q ∉ Ultrafilter.filterClosure (pure (Multiplicative.ofAdd (2 : ℕ+)) :
          Filter (Multiplicative ℕ+)) := by
  refine ⟨pure (Multiplicative.ofAdd (2 : ℕ+)), ?_, pure (Multiplicative.ofAdd (2 : ℕ+)), ?_, ?_⟩
  · rw [Ultrafilter.filterClosure_pure]; exact Set.mem_singleton _
  · rw [Ultrafilter.filterClosure_pure]; exact Set.mem_singleton _
  · rw [Ultrafilter.pure_mul_pure, Ultrafilter.filterClosure_pure, Set.mem_singleton_iff]
    intro h
    exact absurd (congrArg (fun z : Multiplicative ℕ+ ↦ z.toAdd) (Ultrafilter.pure_injective h))
      (by decide)

private theorem even_nat_infinite : ({n : ℕ | Even n} : Set ℕ).Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k)
    (fun _ _ h ↦ by dsimp only at h; omega) fun k ↦ ⟨k, two_mul k⟩

private theorem odd_nat_infinite : ({n : ℕ | ¬ Even n} : Set ℕ).Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k + 1)
    (fun _ _ h ↦ by dsimp only at h; omega) fun k ↦ by
    simp only [Set.mem_ofPred_eq, Nat.not_even_iff_odd]; exact ⟨k, rfl⟩

/-- Positive and negative membership witnesses for `PaperLib.Set.mesh` on `ℕ`: the set of even
natural numbers belongs to `PaperLib.Set.mesh (Filter.cofinite : Filter ℕ).sets`, while `{0}` does
not. -/
private theorem mem_mesh_cofinite_nat_witness :
    {n : ℕ | Even n} ∈ Set.mesh (Filter.cofinite : Filter ℕ).sets ∧
      ({0} : Set ℕ) ∉ Set.mesh (Filter.cofinite : Filter ℕ).sets := by
  refine ⟨fun hfin ↦ ?_, fun hnot ↦ hnot (Set.finite_singleton 0).compl_mem_cofinite⟩
  rw [Filter.mem_sets, Filter.mem_cofinite, compl_compl] at hfin
  exact even_nat_infinite hfin

/-- Combined `[Nontrivial]` positive and negative separation witnesses on `Multiplicative ℕ+` and
`ℕ` for `PaperLib.Ultrafilter.filterClosure`, `Ultrafilter.mul`, `PaperLib.Set.mesh`,
`PaperLib.Set.HasFiniteIntersectionProp`, and `PaperLib.Filter.IsPrime`. -/
private theorem exists_nontrivial_betaSemigroup_witnesses :
    (Nontrivial (Multiplicative ℕ+) ∧
      (pure (Multiplicative.ofAdd (2 : ℕ+)) : Ultrafilter (Multiplicative ℕ+)) *
          pure (Multiplicative.ofAdd (3 : ℕ+)) =
        pure (Multiplicative.ofAdd (5 : ℕ+)) ∧
      (∀ p ∈ Ultrafilter.filterClosure (Filter.cofinite : Filter (Multiplicative ℕ+)),
        ∀ q ∈ Ultrafilter.filterClosure (Filter.cofinite : Filter (Multiplicative ℕ+)),
          p * q ∈ Ultrafilter.filterClosure (Filter.cofinite : Filter (Multiplicative ℕ+))) ∧
      ¬ (∀ p ∈ Ultrafilter.filterClosure (pure (Multiplicative.ofAdd (2 : ℕ+)) :
            Filter (Multiplicative ℕ+)),
          ∀ q ∈ Ultrafilter.filterClosure (pure (Multiplicative.ofAdd (2 : ℕ+)) :
            Filter (Multiplicative ℕ+)),
            p * q ∈ Ultrafilter.filterClosure (pure (Multiplicative.ofAdd (2 : ℕ+)) :
              Filter (Multiplicative ℕ+)))) ∧
    (Nontrivial ℕ ∧
      (pure (2 : ℕ) : Ultrafilter ℕ) * pure (3 : ℕ) = pure (6 : ℕ) ∧
      {n : ℕ | Even n} ∈ Set.mesh (Filter.cofinite : Filter ℕ).sets ∧
      ({0} : Set ℕ) ∉ Set.mesh (Filter.cofinite : Filter ℕ).sets ∧
      Set.HasFiniteIntersectionProp (Filter.cofinite : Filter ℕ).sets ∧
      ¬ Set.HasFiniteIntersectionProp ({({0} : Set ℕ), ({1} : Set ℕ)} : Set (Set ℕ)) ∧
      Filter.IsPrime (pure (0 : ℕ) : Filter ℕ) ∧
      ¬ Filter.IsPrime (Filter.cofinite : Filter ℕ)) := by
  obtain ⟨p, hp, q, hq, hpq⟩ := Ultrafilter.not_mul_mem_filterClosure_pure_two_pnat
  refine ⟨⟨inferInstance, Ultrafilter.pure_mul_pure_pnat,
      fun _ hp' _ hq' ↦ Ultrafilter.mul_mem_filterClosure_cofinite_pnat hp' hq',
      fun h ↦ hpq (h p hp q hq)⟩,
    ⟨inferInstance, ?_, mem_mesh_cofinite_nat_witness.1, mem_mesh_cofinite_nat_witness.2,
      Filter.hasFiniteIntersectionProp_sets Filter.cofinite, ?_, ?_, ?_⟩⟩
  · rw [Ultrafilter.pure_mul_pure]
  · intro h
    obtain ⟨x, hx⟩ := h ({({0} : Set ℕ), {1}} : Finset (Set ℕ)) ⟨{0}, by simp⟩ (by simp)
    have hx0 : x ∈ ({0} : Set ℕ) := Set.mem_sInter.mp hx {0} (by simp)
    have hx1 : x ∈ ({1} : Set ℕ) := Set.mem_sInter.mp hx {1} (by simp)
    simp only [Set.mem_singleton_iff] at hx0 hx1
    omega
  · exact Ultrafilter.isPrime_coe (pure (0 : ℕ) : Ultrafilter ℕ)
  · intro h
    have huniv : ({n : ℕ | Even n} ∪ {n : ℕ | ¬ Even n}) ∈ (Filter.cofinite : Filter ℕ) := by
      rw [show ({n : ℕ | Even n} ∪ {n : ℕ | ¬ Even n} : Set ℕ) = Set.univ by
        ext n; exact ⟨fun _ ↦ trivial, fun _ ↦ Classical.em _⟩]
      exact Filter.univ_mem
    rcases h.2 _ _ huniv with heven | hodd
    · rw [Filter.mem_cofinite] at heven; exact odd_nat_infinite heven
    · rw [Filter.mem_cofinite] at hodd
      exact even_nat_infinite (by simpa only [compl_ofPred, not_not] using hodd)

end Witnesses

end PaperLib

end
