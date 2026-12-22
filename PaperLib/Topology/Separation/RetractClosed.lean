module

public import PaperLib.Topology.Cardinal.Tightness
public import PaperLib.Topology.DomainTopology.CoSober
public import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract
public import Mathlib.Topology.Compactification.OnePoint.Basic

import PaperLib.Topology.Convenient.WeakHausdorff
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.WithTopology

/-!
# Retract-Closed ($\mathrm{RC}$) Spaces

This module develops **retract-closed** ($\mathrm{RC}$) topological spaces
(`TopologicalSpace.IsRCSpace`), defined by requiring every subset retract (`IsSubsetRetract`) to be
closed:

1. **Definition and separation hierarchy**: `IsRCSpace`, the unfolding characterization
   `isRCSpace_iff`, Hausdorff implies $\mathrm{RC}$ (`instIsRCSpaceOfT2Space`), singletons as
   subset retracts (`isSubsetRetract_singleton`), and $\mathrm{RC}$ implies $T_1$
   (`IsRCSpace.t1Space`, `instT1SpaceOfIsRCSpace`).
2. **Permanence properties**: retract heredity (`IsRCSpace.of_isRetract`,
   `IsSubsetRetract.isRCSpace`), homeomorphism and `ULift` invariance (`Homeomorph.isRCSpace`,
   `Homeomorph.isRCSpace_iff`, `ULift.isRCSpace_iff`, `instIsRCSpaceULift`), and closure under
   indexed and binary disjoint unions (`instIsRCSpaceSigma`, `instIsRCSpaceSum`).
3. **Core theorems**: compact $\mathrm{KC}$-spaces are $\mathrm{RC}$-spaces
   (`isRCSpace_of_compactSpace_kcSpace`), the diagonal `Set.diagonal X` is a subset retract of
   `X × X` (`isSubsetRetract_diagonal_prod`), and `X` is Hausdorff if and only if `X × X` is
   $\mathrm{RC}$ (`t2Space_iff_isRCSpace_prod_self`, `not_isRCSpace_prod_self`).
4. **Cocountable topology**: every compact subset of `WithTopology α (cocountableTopology α)` is
   finite and hence closed (`kcSpace_cocountableTopology`), whereas for uncountable `α` the
   cocountable space is not $\mathrm{RC}$ (`not_isRCSpace_cocountable`).
5. **Separating witnesses**: `ℝ` (`isRCSpace_real`), `OnePoint ℚ` (`isRCSpace_onePoint_rat`,
   separating $\mathrm{RC}$ from $T_2$), `OnePoint ℚ × OnePoint ℚ`
   (`not_isRCSpace_prod_onePoint_rat`, refuting product closure and separating compact $T_1$ from
   $\mathrm{RC}$), and `WithTopology ℝ (cocountableTopology ℝ)`
   (`not_isRCSpace_cocountable_real`, separating $\mathrm{KC}$ from $\mathrm{RC}$).

## Main declarations

- `TopologicalSpace.IsRCSpace`, `TopologicalSpace.isRCSpace_iff`: retract-closed space mixin class
  and unfolding equivalence.
- `TopologicalSpace.instIsRCSpaceOfT2Space`, `TopologicalSpace.IsRCSpace.t1Space`,
  `TopologicalSpace.instT1SpaceOfIsRCSpace`, `TopologicalSpace.isSubsetRetract_singleton`:
  separation hierarchy $T_2 \implies \mathrm{RC} \implies T_1$.
- `TopologicalSpace.IsRCSpace.of_isRetract`, `TopologicalSpace.IsSubsetRetract.isRCSpace`,
  `Homeomorph.isRCSpace`, `Homeomorph.isRCSpace_iff`, `ULift.isRCSpace_iff`,
  `TopologicalSpace.instIsRCSpaceULift`, `TopologicalSpace.instIsRCSpaceSigma`,
  `TopologicalSpace.instIsRCSpaceSum`: retract, homeomorphism, `ULift`, and disjoint-union
  permanence.
- `TopologicalSpace.isRCSpace_of_compactSpace_kcSpace`,
  `TopologicalSpace.ExistsCompactRCSpaceNotKCSpaceConjecture`,
  `TopologicalSpace.existsCompactRCSpaceNotKCSpaceConjecture_def`,
  `TopologicalSpace.existsCompactRCSpaceNotKCSpaceConjecture_iff`,
  `TopologicalSpace.not_existsCompactRCSpaceNotKCSpaceConjecture_iff`,
  `TopologicalSpace.isSubsetRetract_diagonal_prod`, `TopologicalSpace.not_isRCSpace_prod_self`,
  `TopologicalSpace.t2Space_iff_isRCSpace_prod_self`: compact $\mathrm{KC}$ sufficiency, the open
  conjecture on compact $\mathrm{RC}$ non-$\mathrm{KC}$ spaces, and the diagonal product criterion.
- `TopologicalSpace.kcSpace_cocountableTopology`, `TopologicalSpace.not_isRCSpace_cocountable`:
  $\mathrm{KC}$ property and failure of $\mathrm{RC}$ for uncountable cocountable spaces.
- `TopologicalSpace.isRCSpace_real`, `TopologicalSpace.kcSpace_onePoint_of_firstCountableTopology`,
  `TopologicalSpace.isRCSpace_onePoint_of_firstCountableTopology`,
  `TopologicalSpace.isRCSpace_onePoint_rat`, `TopologicalSpace.not_isRCSpace_prod_onePoint_rat`,
  `TopologicalSpace.not_isRCSpace_cocountable_real`,
  `TopologicalSpace.exists_nontrivial_isRCSpace_not_t2Space`,
  `TopologicalSpace.exists_nontrivial_not_isRCSpace`,
  `TopologicalSpace.exists_nontrivial_kcSpace_not_isRCSpace`,
  `TopologicalSpace.exists_nontrivial_compact_t1Space_not_isRCSpace`: separating witnesses.
-/

open Filter Set Topology
open scoped OnePoint

universe u

namespace TopologicalSpace

/-! ### 1. Retract-Closed Spaces, Separation Hierarchy, and Permanence -/

section Basic

/-- A topological space $X$ is an *$\mathrm{RC}$-space* (retract-closed space) if every subset
retract of $X$ is closed in $X$. -/
public class IsRCSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every subset retract of an $\mathrm{RC}$-space is closed. -/
  isClosed_of_isSubsetRetract : ∀ ⦃s : Set X⦄, IsSubsetRetract s → IsClosed s

/-- Unfolding characterization of `TopologicalSpace.IsRCSpace`. -/
public theorem isRCSpace_iff (X : Type*) [TopologicalSpace X] :
    IsRCSpace X ↔ ∀ ⦃s : Set X⦄, IsSubsetRetract s → IsClosed s :=
  ⟨fun h ↦ h.isClosed_of_isSubsetRetract, fun h ↦ ⟨h⟩⟩

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every Hausdorff ($T_2$) topological space is an $\mathrm{RC}$-space. -/
public instance (priority := 100) instIsRCSpaceOfT2Space [T2Space X] : IsRCSpace X where
  isClosed_of_isSubsetRetract _ hs := hs.isClosed_of_t2Space

/-- Every singleton `{x}` of a topological space $X$ is a subset retract via the constant map. -/
public theorem isSubsetRetract_singleton (x : X) : IsSubsetRetract ({x} : Set X) :=
  ⟨⟨fun _ ↦ ⟨x, Set.mem_singleton x⟩, continuous_const⟩,
    fun y ↦ Subtype.ext (Set.mem_singleton_iff.mp y.property).symm⟩

/-- Every $\mathrm{RC}$-space is a $T_1$-space, since singletons are subset retracts. -/
public theorem IsRCSpace.t1Space [IsRCSpace X] : T1Space X where
  t1 x := IsRCSpace.isClosed_of_isSubsetRetract (isSubsetRetract_singleton x)

/-- Canonical instance: every $\mathrm{RC}$-space is a $T_1$-space. -/
public instance (priority := 100) instT1SpaceOfIsRCSpace [IsRCSpace X] : T1Space X :=
  IsRCSpace.t1Space

/-- Retract heredity: every topological retract of an $\mathrm{RC}$-space is an
$\mathrm{RC}$-space. -/
public theorem IsRCSpace.of_isRetract [IsRCSpace Y] (h : IsRetract X Y) : IsRCSpace X := by
  obtain ⟨i, r, hri⟩ := h
  refine ⟨fun s ⟨rs, hrs⟩ ↦ ?_⟩
  let r' : C(Y, ↥(i '' s)) :=
    ⟨fun y ↦ ⟨i (rs (r y)), Set.mem_image_of_mem i (rs (r y)).property⟩,
      (i.continuous.comp (continuous_subtypeVal.comp
        (rs.continuous.comp r.continuous))).subtype_mk _⟩
  have hsub : IsSubsetRetract (i '' s) := by
    refine ⟨r', ?_⟩
    rintro ⟨_, x, hxs, rfl⟩
    refine Subtype.ext ?_
    change i (rs (r (i x))).val = i x
    have hx_eq : r (i x) = x := DFunLike.congr_fun hri x
    rw [hx_eq, hrs ⟨x, hxs⟩]
  have hcl : IsClosed (i '' s) := IsRCSpace.isClosed_of_isSubsetRetract hsub
  have hpre : i ⁻¹' (i '' s) = s := by
    refine Set.preimage_image_eq s fun x₁ x₂ hx ↦ ?_
    have h₁ : r (i x₁) = x₁ := DFunLike.congr_fun hri x₁
    have h₂ : r (i x₂) = x₂ := DFunLike.congr_fun hri x₂
    exact h₁.symm.trans ((congrArg r hx).trans h₂)
  exact hpre ▸ hcl.preimage i.continuous

/-- Every subset retract of an $\mathrm{RC}$-space is an $\mathrm{RC}$-space in the subspace
topology. -/
public theorem IsSubsetRetract.isRCSpace [IsRCSpace X] {s : Set X} (hs : IsSubsetRetract s) :
    IsRCSpace ↥s :=
  IsRCSpace.of_isRetract hs.isRetract

end Basic

end TopologicalSpace

/-- Homeomorphisms transport `TopologicalSpace.IsRCSpace`. -/
public protected theorem Homeomorph.isRCSpace {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace.IsRCSpace X] (e : X ≃ₜ Y) :
    TopologicalSpace.IsRCSpace Y :=
  TopologicalSpace.IsRCSpace.of_isRetract (TopologicalSpace.IsRetract.of_homeomorph e.symm)

/-- Homeomorphic spaces simultaneously satisfy or fail `TopologicalSpace.IsRCSpace`. -/
public theorem Homeomorph.isRCSpace_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : TopologicalSpace.IsRCSpace X ↔ TopologicalSpace.IsRCSpace Y :=
  ⟨fun _ ↦ e.isRCSpace, fun _ ↦ e.symm.isRCSpace⟩

/-- Universe lifting preserves and reflects `TopologicalSpace.IsRCSpace`. -/
public theorem ULift.isRCSpace_iff {X : Type*} [TopologicalSpace X] :
    TopologicalSpace.IsRCSpace (ULift.{u} X) ↔ TopologicalSpace.IsRCSpace X :=
  Homeomorph.ulift.isRCSpace_iff

namespace TopologicalSpace

section DisjointUnions

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- `ULift` of an $\mathrm{RC}$-space is an $\mathrm{RC}$-space. -/
public instance instIsRCSpaceULift [IsRCSpace X] : IsRCSpace (ULift.{u} X) :=
  ULift.isRCSpace_iff.mpr ‹_›

/-- Arbitrary indexed disjoint unions of $\mathrm{RC}$-spaces are $\mathrm{RC}$-spaces. -/
public instance instIsRCSpaceSigma {ι : Type*} {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)]
    [∀ i, IsRCSpace (Z i)] : IsRCSpace (Σ i, Z i) where
  isClosed_of_isSubsetRetract s hs := by
    classical
    obtain ⟨r, hr⟩ := hs
    rw [isClosed_sigma_iff]
    intro i
    rcases (Sigma.mk i ⁻¹' s).eq_empty_or_nonempty with h_emp | ⟨a₀, ha₀⟩
    · rw [h_emp]
      exact isClosed_empty
    · let proj : (Σ j, Z j) → Z i := fun ⟨j, y⟩ ↦ if h : j = i then h ▸ y else a₀
      have hproj_cont : Continuous proj := by
        rw [continuous_sigma_iff]
        intro j
        by_cases hj : j = i
        · subst hj
          have heq : (fun y : Z j ↦ proj ⟨j, y⟩) = id :=
            funext fun y ↦ dite_eq_left rfl
          exact heq ▸ continuous_id
        · have heq : (fun y : Z j ↦ proj ⟨j, y⟩) = fun _ ↦ a₀ :=
            funext fun y ↦ dite_eq_right hj
          exact heq ▸ continuous_const
      have hmem : ∀ x : Z i, proj (r ⟨i, x⟩).val ∈ Sigma.mk i ⁻¹' s := by
        intro x
        rcases hval : (r ⟨i, x⟩).val with ⟨j, y⟩
        have hys : (⟨j, y⟩ : Σ k, Z k) ∈ s := hval ▸ (r ⟨i, x⟩).property
        by_cases hj : j = i
        · have hsub : proj ⟨j, y⟩ = hj ▸ y := dite_eq_left hj
          rw [hsub]
          subst hj
          exact hys
        · have hsub : proj ⟨j, y⟩ = a₀ := dite_eq_right hj
          exact hsub ▸ ha₀
      let ri : C(Z i, ↥(Sigma.mk i ⁻¹' s)) :=
        ⟨fun x ↦ ⟨proj (r ⟨i, x⟩).val, hmem x⟩,
          (hproj_cont.comp (continuous_subtypeVal.comp
            (r.continuous.comp continuous_sigmaMk))).subtype_mk _⟩
      have hsi_ret : IsSubsetRetract (Sigma.mk i ⁻¹' s) := by
        refine ⟨ri, fun ⟨x, hx⟩ ↦ Subtype.ext ?_⟩
        change proj (r ⟨i, x⟩).val = x
        have hfix : (r ⟨i, x⟩).val = ⟨i, x⟩ := congrArg Subtype.val (hr ⟨⟨i, x⟩, hx⟩)
        rw [hfix]
        exact dite_eq_left rfl
      exact IsRCSpace.isClosed_of_isSubsetRetract hsi_ret

private lemma isClosed_inl_preimage_of_isSubsetRetract {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [IsRCSpace A] {s : Set (A ⊕ B)} (hs : IsSubsetRetract s) :
    IsClosed (Sum.inl ⁻¹' s) := by
  obtain ⟨r, hr⟩ := hs
  rcases (Sum.inl ⁻¹' s).eq_empty_or_nonempty with h_emp | ⟨a₀, ha₀⟩
  · rw [h_emp]
    exact isClosed_empty
  · let proj : A ⊕ B → A := Sum.elim id fun _ ↦ a₀
    have hmem : ∀ a : A, proj (r (Sum.inl a)).val ∈ Sum.inl ⁻¹' s := fun a ↦ by
      have hys : (r (Sum.inl a)).val ∈ s := (r (Sum.inl a)).property
      rcases hval : (r (Sum.inl a)).val with a' | _
      · rw [hval] at hys
        exact hys
      · exact ha₀
    refine IsRCSpace.isClosed_of_isSubsetRetract ⟨⟨fun a ↦ ⟨proj (r (Sum.inl a)).val, hmem a⟩,
      ((continuous_id.sumElim continuous_const).comp
        (continuous_subtypeVal.comp (r.continuous.comp continuous_inl))).subtype_mk hmem⟩,
      fun ⟨a, ha⟩ ↦ Subtype.ext ?_⟩
    change proj (r (Sum.inl a)).val = a
    rw [congrArg Subtype.val (hr ⟨Sum.inl a, ha⟩)]
    rfl

/-- Binary disjoint unions of $\mathrm{RC}$-spaces are $\mathrm{RC}$-spaces. -/
public instance instIsRCSpaceSum [IsRCSpace X] [IsRCSpace Y] : IsRCSpace (X ⊕ Y) where
  isClosed_of_isSubsetRetract s hs := by
    rw [isClosed_sum_iff]
    refine ⟨isClosed_inl_preimage_of_isSubsetRetract hs, ?_⟩
    let e : Y ⊕ X ≃ₜ X ⊕ Y :=
      ⟨Equiv.sumComm Y X, continuous_inr.sumElim continuous_inl,
        continuous_inr.sumElim continuous_inl⟩
    obtain ⟨r, hr⟩ := hs
    have hmem : ∀ p : Y ⊕ X, e.symm (r (e p)).val ∈ e ⁻¹' s := fun p ↦ by simp
    have hs_comm : IsSubsetRetract (e ⁻¹' s) := by
      refine ⟨⟨fun p ↦ ⟨e.symm (r (e p)).val, hmem p⟩,
        (e.symm.continuous.comp (continuous_subtypeVal.comp
          (r.continuous.comp e.continuous))).subtype_mk hmem⟩, fun ⟨p, hp⟩ ↦ Subtype.ext ?_⟩
      change e.symm (r (e p)).val = p
      rw [congrArg Subtype.val (hr ⟨e p, hp⟩)]
      exact e.symm_apply_apply p
    have hinr : Sum.inr ⁻¹' s = Sum.inl ⁻¹' (e ⁻¹' s) := rfl
    exact hinr ▸ isClosed_inl_preimage_of_isSubsetRetract hs_comm

end DisjointUnions

/-! ### 2. Compact $\mathrm{KC}$-Spaces, Diagonal Retraction, and the Cocountable Topology -/

section CoreTheorems

/-- Every compact $\mathrm{KC}$-space is an $\mathrm{RC}$-space, since every subset retract of a
compact space is compact and hence closed in a $\mathrm{KC}$-space. -/
public theorem isRCSpace_of_compactSpace_kcSpace {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [KCSpace X] : IsRCSpace X where
  isClosed_of_isSubsetRetract _ hs :=
    KCSpace.isClosed_of_isCompact (isCompact_iff_compactSpace.mpr hs.isRetract.compactSpace)

/-- Open problem in general topology (Clontz, *Non-Hausdorff $T_1$ Properties*): whether there
exists a compact $\mathrm{RC}$-space in universe `u` that is not a $\mathrm{KC}$-space. -/
@[expose] public def ExistsCompactRCSpaceNotKCSpaceConjecture : Prop :=
  ∃ (X : Type u) (t : TopologicalSpace X), @CompactSpace X t ∧ @IsRCSpace X t ∧ ¬ @KCSpace X t

/-- Definitional unfolding of `TopologicalSpace.ExistsCompactRCSpaceNotKCSpaceConjecture`. -/
public theorem existsCompactRCSpaceNotKCSpaceConjecture_def :
    ExistsCompactRCSpaceNotKCSpaceConjecture.{u} =
      ∃ (X : Type u) (t : TopologicalSpace X),
        @CompactSpace X t ∧ @IsRCSpace X t ∧ ¬ @KCSpace X t :=
  rfl

/-- Characterization of `TopologicalSpace.ExistsCompactRCSpaceNotKCSpaceConjecture`. -/
public theorem existsCompactRCSpaceNotKCSpaceConjecture_iff :
    ExistsCompactRCSpaceNotKCSpaceConjecture.{u} ↔
      ∃ (X : Type u) (t : TopologicalSpace X),
        @CompactSpace X t ∧ @IsRCSpace X t ∧ ¬ @KCSpace X t :=
  Iff.rfl

/-- `TopologicalSpace.ExistsCompactRCSpaceNotKCSpaceConjecture.{u}` is false if and only if
$\mathrm{RC}$ and $\mathrm{KC}$ coincide on all compact topological spaces in `Type u`. -/
public theorem not_existsCompactRCSpaceNotKCSpaceConjecture_iff :
    ¬ ExistsCompactRCSpaceNotKCSpaceConjecture.{u} ↔
      ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X], IsRCSpace X ↔ KCSpace X := by
  rw [existsCompactRCSpaceNotKCSpaceConjecture_iff]
  constructor
  · intro h X _ _
    refine ⟨fun hRC ↦ ?_, fun _ ↦ isRCSpace_of_compactSpace_kcSpace⟩
    by_contra hnotKC
    exact h ⟨X, ‹_›, ‹_›, hRC, hnotKC⟩
  · rintro h ⟨X, t, hComp, hRC, hnotKC⟩
    exact hnotKC ((@h X t hComp).mp hRC)

/-- For every topological space $X$, the diagonal `Set.diagonal X` is a subset retract of
`X × X` via `(x, y) ↦ (x, x)`. -/
public theorem isSubsetRetract_diagonal_prod (X : Type*) [TopologicalSpace X] :
    IsSubsetRetract (Set.diagonal X) :=
  ⟨⟨fun p ↦ ⟨(p.1, p.1), rfl⟩, (continuous_fst.prodMk continuous_fst).subtype_mk _⟩,
    fun p ↦ Subtype.ext (Prod.ext rfl p.property)⟩

/-- If $X$ is not Hausdorff, then $X \times X$ is not an $\mathrm{RC}$-space. -/
public theorem not_isRCSpace_prod_self {X : Type*} [TopologicalSpace X] (h : ¬ T2Space X) :
    ¬ IsRCSpace (X × X) := by
  intro _
  exact h (t2_iff_isClosed_diagonal.mpr
    (IsRCSpace.isClosed_of_isSubsetRetract (isSubsetRetract_diagonal_prod X)))

/-- A topological space $X$ is Hausdorff if and only if $X \times X$ is an
$\mathrm{RC}$-space. -/
public theorem t2Space_iff_isRCSpace_prod_self (X : Type*) [TopologicalSpace X] :
    T2Space X ↔ IsRCSpace (X × X) :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ not_not.mp fun h ↦ not_isRCSpace_prod_self h ‹_›⟩

/-- For any type $\alpha$, `WithTopology α (cocountableTopology α)` is a $\mathrm{KC}$-space
(every compact subset is finite and hence closed). -/
public theorem kcSpace_cocountableTopology (α : Type*) :
    KCSpace (WithTopology α (cocountableTopology α)) where
  isClosed_of_isCompact K hK := by
    by_contra hnotcl
    have hKinf : K.Infinite := fun hfin ↦ hnotcl <| by
      rw [WithTopology.isClosed_iff, isClosed_cocountableTopology_iff]
      exact Or.inr (hfin.countable.preimage (WithTopology.toTopology_injective _))
    have : Infinite ↥K := Set.infinite_coe_iff.mpr hKinf
    let f : ℕ ↪ ↥K := Infinite.natEmbedding ↥K
    let g : ℕ → WithTopology α (cocountableTopology α) := fun n ↦ (f n).val
    have hg_inj : Function.Injective g := fun m n hmn ↦
      f.injective (Subtype.ext hmn)
    let A : Set (WithTopology α (cocountableTopology α)) := Set.range g
    have hA_cnt : A.Countable := Set.countable_range g
    have hA_closed : IsClosed A := by
      rw [WithTopology.isClosed_iff, isClosed_cocountableTopology_iff]
      exact Or.inr (hA_cnt.preimage (WithTopology.toTopology_injective _))
    have hKA_sub : K ∩ A = A :=
      Set.inter_eq_right.mpr (Set.range_subset_iff.mpr fun n ↦ (f n).property)
    have hA_comp : IsCompact A := hKA_sub ▸ hK.inter_right hA_closed
    let U : ℕ → Set (WithTopology α (cocountableTopology α)) := fun n ↦ Aᶜ ∪ {g n}
    have hU_open : ∀ n, IsOpen (U n) := fun n ↦ by
      rw [WithTopology.isOpen_iff, isOpen_cocountableTopology_iff]
      refine Or.inr ?_
      have hsub : (WithTopology.toTopology (cocountableTopology α) ⁻¹' U n)ᶜ ⊆
          WithTopology.toTopology (cocountableTopology α) ⁻¹' A := fun a ha ↦ by
        simp only [Set.mem_compl_iff, Set.mem_preimage, U, Set.mem_union,
          Set.mem_singleton_iff, not_or] at ha
        exact not_not.mp ha.1
      exact (hA_cnt.preimage (WithTopology.toTopology_injective _)).mono hsub
    have hA_cov : A ⊆ ⋃ n, U n := by
      rintro _ ⟨n, rfl⟩
      exact Set.mem_iUnion.mpr ⟨n, Or.inr rfl⟩
    obtain ⟨t, ht⟩ := hA_comp.elim_finite_subcover U hU_open hA_cov
    obtain ⟨N, hN⟩ := Infinite.exists_notMem_finset t
    have hgN_mem : g N ∈ ⋃ i ∈ t, U i := ht ⟨N, rfl⟩
    rw [Set.mem_iUnion₂] at hgN_mem
    obtain ⟨m, hmt, hmem⟩ := hgN_mem
    rcases hmem with hnotA | hEq
    · exact hnotA ⟨N, rfl⟩
    · exact hN (hg_inj hEq ▸ hmt)

/-- On any uncountable type $\alpha$, `WithTopology α (cocountableTopology α)` is not an
$\mathrm{RC}$-space. -/
public theorem not_isRCSpace_cocountable (α : Type*) [Uncountable α] :
    ¬ IsRCSpace (WithTopology α (cocountableTopology α)) := by
  classical
  obtain ⟨a₀, a₁, hne⟩ := exists_pair_ne α
  let X := WithTopology α (cocountableTopology α)
  let x₀ : X := WithTopology.toTopology (cocountableTopology α) a₀
  let x₁ : X := WithTopology.toTopology (cocountableTopology α) a₁
  have hx₁_ne : x₁ ≠ x₀ := fun h ↦
    hne (WithTopology.toTopology_injective (cocountableTopology α) h).symm
  let s : Set X := {x₀}ᶜ
  have hx₁_mem : x₁ ∈ s := hx₁_ne
  let rFun : X → ↥s := fun x ↦ if hx : x = x₀ then ⟨x₁, hx₁_mem⟩ else ⟨x, hx⟩
  have hr_cont : Continuous rFun := by
    rw [continuous_def]
    intro W hW
    rw [WithTopology.isOpen_iff, isOpen_cocountableTopology_iff]
    by_cases h_emp : rFun ⁻¹' W = ∅
    · exact Or.inl (by simp [h_emp])
    · refine Or.inr ?_
      obtain ⟨x_wit, hx_wit⟩ := Set.ne_empty_iff_nonempty.mp h_emp
      obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.mp hW
      have hV_ne : (WithTopology.toTopology (cocountableTopology α) ⁻¹' V).Nonempty :=
        ⟨WithTopology.ofTopology (rFun x_wit).val, by simpa using hx_wit⟩
      have hVc_cnt : (WithTopology.toTopology (cocountableTopology α) ⁻¹' V)ᶜ.Countable := by
        rw [WithTopology.isOpen_iff, isOpen_cocountableTopology_iff] at hV_open
        exact hV_open.resolve_left hV_ne.ne_empty
      have hsub : (WithTopology.toTopology (cocountableTopology α) ⁻¹'
            (rFun ⁻¹' (Subtype.val ⁻¹' V)))ᶜ ⊆
          insert a₀ (WithTopology.toTopology (cocountableTopology α) ⁻¹' V)ᶜ := by
        intro a ha
        by_cases ha₀ : a = a₀
        · exact Or.inl ha₀
        · right
          have hxa₀ : WithTopology.toTopology (cocountableTopology α) a ≠ x₀ := fun h ↦
            ha₀ (WithTopology.toTopology_injective (cocountableTopology α) h)
          simpa [rFun, hxa₀] using ha
      exact (hVc_cnt.insert a₀).mono hsub
  have hs_ret : IsSubsetRetract s :=
    ⟨⟨rFun, hr_cont⟩, fun ⟨x, hx⟩ ↦ dite_eq_right (show x ≠ x₀ from hx)⟩
  intro _
  have hs_cl : IsClosed s := IsRCSpace.isClosed_of_isSubsetRetract hs_ret
  rw [WithTopology.isClosed_iff, isClosed_cocountableTopology_iff] at hs_cl
  have hpre : WithTopology.toTopology (cocountableTopology α) ⁻¹' s = {a₀}ᶜ := by
    ext a
    simp [s, x₀]
  rw [hpre] at hs_cl
  rcases hs_cl with huniv | hcnt
  · have ha₀_in : a₀ ∈ ({a₀}ᶜ : Set α) := huniv.symm ▸ Set.mem_univ a₀
    exact ha₀_in rfl
  · have huniv_cnt : (Set.univ : Set α).Countable := by
      have heq : (Set.univ : Set α) = insert a₀ ({a₀}ᶜ : Set α) := by
        ext a
        simp [em (a = a₀)]
      exact heq ▸ hcnt.insert a₀
    exact Set.not_countable_univ huniv_cnt

end CoreTheorems

/-! ### 3. Separating Witnesses -/

section Witnesses

/-- Positive witness: $\mathbb{R}$ with its Euclidean topology is an $\mathrm{RC}$-space. -/
public theorem isRCSpace_real : IsRCSpace ℝ :=
  inferInstance

/-- For every first-countable Hausdorff space $X$, its Alexandroff one-point compactification
`OnePoint X` is a $\mathrm{KC}$-space. -/
public theorem kcSpace_onePoint_of_firstCountableTopology {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [T2Space X] : KCSpace (OnePoint X) where
  isClosed_of_isCompact _ hC := OnePoint.isClosed_of_isCompact hC

/-- For every first-countable Hausdorff space $X$, its Alexandroff one-point compactification
`OnePoint X` is an $\mathrm{RC}$-space. -/
public theorem isRCSpace_onePoint_of_firstCountableTopology {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [T2Space X] : IsRCSpace (OnePoint X) :=
  @isRCSpace_of_compactSpace_kcSpace (OnePoint X) _ _ kcSpace_onePoint_of_firstCountableTopology

/-- Positive separating witness: `OnePoint ℚ` is an $\mathrm{RC}$-space (even though it is not
Hausdorff). -/
public theorem isRCSpace_onePoint_rat : IsRCSpace (OnePoint ℚ) :=
  isRCSpace_onePoint_of_firstCountableTopology

/-- Negative product witness: `OnePoint ℚ × OnePoint ℚ` is not an $\mathrm{RC}$-space, showing
that finite products do not preserve `TopologicalSpace.IsRCSpace`. -/
public theorem not_isRCSpace_prod_onePoint_rat : ¬ IsRCSpace (OnePoint ℚ × OnePoint ℚ) :=
  not_isRCSpace_prod_self OnePoint.not_t2Space_rat

/-- Negative witness: `WithTopology ℝ (cocountableTopology ℝ)` is not an
$\mathrm{RC}$-space. -/
public theorem not_isRCSpace_cocountable_real :
    ¬ IsRCSpace (WithTopology ℝ (cocountableTopology ℝ)) :=
  not_isRCSpace_cocountable ℝ

/-- Strictness witness between $T_2$ and $\mathrm{RC}$: `OnePoint ℚ` is a nontrivial
$\mathrm{RC}$-space that is not Hausdorff. -/
public theorem exists_nontrivial_isRCSpace_not_t2Space :
    ∃ (X : Type) (t : TopologicalSpace X), Nontrivial X ∧ @IsRCSpace X t ∧ ¬ @T2Space X t :=
  ⟨OnePoint ℚ, inferInstance, inferInstance, isRCSpace_onePoint_rat, OnePoint.not_t2Space_rat⟩

/-- Non-tautology witness: `WithTopology ℝ (cocountableTopology ℝ)` is a nontrivial topological
space that is not an $\mathrm{RC}$-space. -/
public theorem exists_nontrivial_not_isRCSpace :
    ∃ (X : Type) (t : TopologicalSpace X), Nontrivial X ∧ ¬ @IsRCSpace X t :=
  ⟨WithTopology ℝ (cocountableTopology ℝ), inferInstance, inferInstance,
    not_isRCSpace_cocountable_real⟩

/-- Strictness witness between $\mathrm{KC}$ and $\mathrm{RC}$:
`WithTopology ℝ (cocountableTopology ℝ)` is a nontrivial $\mathrm{KC}$-space that is not an
$\mathrm{RC}$-space, showing compactness is essential in
`TopologicalSpace.isRCSpace_of_compactSpace_kcSpace`. -/
public theorem exists_nontrivial_kcSpace_not_isRCSpace :
    ∃ (X : Type) (t : TopologicalSpace X), Nontrivial X ∧ @KCSpace X t ∧ ¬ @IsRCSpace X t :=
  ⟨WithTopology ℝ (cocountableTopology ℝ), inferInstance, inferInstance,
    kcSpace_cocountableTopology ℝ, not_isRCSpace_cocountable_real⟩

/-- Strictness witness between compact $T_1$ and $\mathrm{RC}$: `OnePoint ℚ × OnePoint ℚ` is a
nontrivial compact $T_1$-space that is not an $\mathrm{RC}$-space. -/
public theorem exists_nontrivial_compact_t1Space_not_isRCSpace :
    ∃ (X : Type) (t : TopologicalSpace X),
      Nontrivial X ∧ @CompactSpace X t ∧ @T1Space X t ∧ ¬ @IsRCSpace X t :=
  let : IsRCSpace (OnePoint ℚ) := isRCSpace_onePoint_rat
  ⟨OnePoint ℚ × OnePoint ℚ, inferInstance, inferInstance, inferInstance, inferInstance,
    not_isRCSpace_prod_onePoint_rat⟩

end Witnesses

end TopologicalSpace
