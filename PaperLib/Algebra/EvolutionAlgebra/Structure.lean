module

public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.Connectivity
public import Mathlib.Algebra.DirectSum.Module

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Structure Theory of Evolution Algebras: Simplicity, Fragmentation, and Nilpotency

This module develops the structural classification theorems for finite-dimensional evolution
algebras over an arbitrary field `K` with natural basis `b: Module.Basis ι K A`, together with
specializations to the canonical matrix model `EvolutionAlgebra.OfMatrix ω`:

1. **Simplicity and absolute simplicity**:
   A finite-dimensional evolution `K`-algebra `A` is simple if and only if `Nonempty ι`, `A` is
   perfect (`A² = A`), and its associated digraph `assocDigraph b` is strongly connected. In the
   matrix model `OfMatrix ω`, simplicity is equivalent to `Nonempty ι ∧ ω.det ≠ 0 ∧
   (matrixDigraph ω).IsStronglyConnected`, and is therefore invariant under arbitrary field
   extensions `K →+* L` (absolute simplicity).
2. **Connected-component fragmentation and indecomposability**:
   The submodules `componentSubmodule b C:= Submodule.span K (b '' C.carrier)` indexed by the
   weakly connected components `C: (assocDigraph b).WCC` are pairwise orthogonal two-sided ideals
   forming an internal direct sum decomposition `DirectSum.IsInternal (componentSubmodule b)`. For
   a non-degenerate evolution algebra with `Nonempty ι`, the inclusive underlying simple graph
   `(assocDigraph b).toSimpleGraphInclusive` is connected if and only if `A` is indecomposable as a
   direct sum of two proper nonzero two-sided ideals, and every nonzero indecomposable direct
   summand ideal coincides with a unique `componentSubmodule b C`.
3. **Nilpotency equivalences and the sharp `2^{n - 1} + 1` bound
**:
   Over any field `K`, principal-nilness, right-nilpotency, nilpotency, directed acyclicity of
   `assocDigraph b`, and existence of a strictly upper-triangular relabeling of `structureMatrix b`
   are equivalent (`nilpotent_tfae`). Every nilpotent `n`-dimensional evolution algebra (`1 ≤ n`)
   satisfies `A^{2^{n - 1} + 1} = ⊥`, and this index is attained for every `n ≥ 1` by
   `OfMatrix (nilpotentPathMatrix n K)`.

## Main declarations

- **Simplicity**: `isSimple_iff_nonempty_isPerfect_and_isStronglyConnected`,
  `isSimple_iff_isPerfect_and_isStronglyConnected`, `isSimple_ofMatrix_iff`,
  `isSimple_baseChange_iff`
- **Fragmentation & indecomposability**: `componentSubmodule`, `componentSubmodule_def`,
  `mem_componentSubmodule_iff`, `basis_mem_componentSubmodule`,
  `isTwoSidedIdealSubmodule_componentSubmodule`, `mul_eq_zero_of_ne_wcc`,
  `isInternal_componentSubmodule`, `isConnected_toSimpleGraphInclusive_iff_indecomposable`,
  `eq_componentSubmodule_of_indecomposable_directSum`
- **Nilpotency & sharp bound**: `nilpotent_tfae`, `isNilpotent_iff_isAcyclic`,
  `isNilpotent_iff_isPrincipalNil`, `isNilpotent_iff_isRightNilpotent`,
  `isNilpotent_iff_exists_strictlyUpperTriangular`, `lowerPower_eq_bot_of_isNilpotent`,
  `isNilpotentOfIndex_nilpotentPathMatrix`
- **Nontrivial witnesses**: `isSimple_ofMatrix_cyclic_fin2_rat`,
  `not_isSimple_ofMatrix_diag_fin2_rat`

## References

* Farrukh Mukhamedov, Otabek Khakimov, Izzat Qaralleh, *On $\exp(Der(E))$ of nilpotent evolution
  algebras*, arXiv:2207.02684 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace EvolutionAlgebra

/-! ### 1. Coordinate multiplication and span-ideal helpers -/

section Helpers

private theorem mem_span_image_iff {ι R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (b : Module.Basis ι R A) (S : Set ι) (x : A) :
    x ∈ Submodule.span R (b '' S) ↔ ∀ i : ι, b.repr x i ≠ 0 → i ∈ S := by
  refine ⟨fun hx ↦ Submodule.span_induction (p := fun y _ ↦ ∀ i : ι, b.repr y i ≠ 0 → i ∈ S)
      (by rintro _ ⟨j, hj, rfl⟩ i hi; by_cases hij : i = j
          exacts [hij ▸ hj, by simp [b.repr_self, hij] at hi])
      (fun _ hi ↦ by simp at hi)
      (fun y z _ _ hy hz i hi ↦ by_contra fun hni ↦
        hi (by simp [by_contra fun h ↦ hni (hy i h), by_contra fun h ↦ hni (hz i h)]))
      (fun r y _ hy i hi ↦ by_contra fun hni ↦ hi (by simp [by_contra fun h ↦ hni (hy i h)])) hx,
    fun hx ↦ ?_⟩
  have hsum : x = ∑ i ∈ (b.repr x).support, b.repr x i • b i := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (b.linearCombination_repr x).symm
  rw [hsum]
  exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ <|
    Submodule.subset_span ⟨i, hx i (Finsupp.mem_support_iff.mp hi), rfl⟩

private theorem mul_basis_eq_smul_mul_self {ι R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] {b : Module.Basis ι R A}
    (hb : IsNaturalBasis b) (x : A) (i : ι) : x * b i = b.repr x i • (b i * b i) := by
  rw [hb.mul_eq_sum_repr]
  by_cases hi : i ∈ (b.repr x).support
  · rw [Finset.sum_eq_single i]
    · simp [b.repr_self]
    · intro j _ hji; simp [b.repr_self, hji]
    · intro hni; exact (hni hi).elim
  · rw [show b.repr x i = 0 by simpa [Finsupp.mem_support_iff] using hi, zero_smul]
    exact Finset.sum_eq_zero fun j hj ↦ by
      simp [b.repr_self, show j ≠ i from fun h ↦ hi (h ▸ hj)]

private theorem exists_adj_of_repr_mul_ne_zero {ι R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    {b : Module.Basis ι R A} (hb : IsNaturalBasis b) {x y : A} {j : ι}
    (hj : b.repr (x * y) j ≠ 0) :
    ∃ i : ι, b.repr x i ≠ 0 ∧ (assocDigraph b).Adj i j := by
  rw [hb.mul_eq_sum_repr, map_sum, sum_apply] at hj
  have hne : ∃ i ∈ (b.repr x).support,
      b.repr ((b.repr x i * b.repr y i) • (b i * b i)) j ≠ 0 := by
    by_contra hall; push Not at hall; exact hj (Finset.sum_eq_zero fun i hi ↦ hall i hi)
  obtain ⟨i, hi, hij⟩ := hne
  refine ⟨i, Finsupp.mem_support_iff.mp hi, ?_⟩
  rw [assocDigraph_adj, structureMatrix_apply]; intro h0; exact hij (by simp [h0])

private theorem isTwoSidedIdealSubmodule_span_closed_set {ι R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (b : Module.Basis ι R A) (hb : IsNaturalBasis b) {S : Set ι}
    (hS : ∀ i ∈ S, ∀ j : ι, (assocDigraph b).Adj i j → j ∈ S) :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule R (Submodule.span R (b '' S)) := by
  have hright : NonAssocAlgebra.IsRightIdealSubmodule R (Submodule.span R (b '' S)) := fun x hx a ↦
    (mem_span_image_iff b S _).mpr fun j hj ↦
      let ⟨i, hi, hadj⟩ := exists_adj_of_repr_mul_ne_zero hb hj
      hS i ((mem_span_image_iff b S x).mp hx i hi) j hadj
  exact ⟨fun a x hx ↦ hb.comm a x ▸ hright x hx a, hright⟩

private theorem mul_self_mem_of_repr_ne_zero {ι K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] {b : Module.Basis ι K A}
    (hb : IsNaturalBasis b) {I : Submodule K A} (hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K I)
    {x : A} (hx : x ∈ I) {i : ι} (hxi : b.repr x i ≠ 0) : b i * b i ∈ I := by
  have hmem : b.repr x i • (b i * b i) ∈ I := mul_basis_eq_smul_mul_self hb x i ▸ hI.2 x hx (b i)
  simpa [inv_smul_smul₀ hxi] using I.smul_mem (b.repr x i)⁻¹ hmem

private theorem mul_self_mem_of_adj {ι K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] {b : Module.Basis ι K A}
    (hb : IsNaturalBasis b) {I : Submodule K A} (hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K I)
    {i j : ι} (hi : b i * b i ∈ I) (hij : (assocDigraph b).Adj i j) : b j * b j ∈ I :=
  mul_self_mem_of_repr_ne_zero hb hI hi hij

private theorem mul_self_mem_of_reflTransGen {ι K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] {b : Module.Basis ι K A}
    (hb : IsNaturalBasis b) {I : Submodule K A} (hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K I)
    {i j : ι} (hi : b i * b i ∈ I) (hij : Relation.ReflTransGen (assocDigraph b).Adj i j) :
    b j * b j ∈ I := by
  induction hij with
  | refl => exact hi
  | tail _ hxy ih => exact mul_self_mem_of_adj hb hI ih hxy

end Helpers

/-! ### 2. Simplicity and absolute simplicity -/

section Simplicity

private theorem isTwoSidedIdealSubmodule_squareSubmodule {K A : Type*} [CommSemiring K]
    [NonUnitalNonAssocSemiring A] [Module K A] :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule K (NonAssocAlgebra.squareSubmodule K A) :=
  ⟨fun a x _ ↦ NonAssocAlgebra.mul_mem_squareSubmodule a x,
    fun x _ a ↦ NonAssocAlgebra.mul_mem_squareSubmodule x a⟩

/-- **Simplicity characterization (Cabrera Casado–Siles Molina–Velasco)**: a finite-dimensional
evolution `K`-algebra `A` with natural basis `b : Module.Basis ι K A` is simple if and only if
`ι` is nonempty, `A` is perfect (`A² = A`), and `assocDigraph b` is strongly connected. -/
theorem isSimple_iff_nonempty_isPerfect_and_isStronglyConnected {ι K A : Type*} [Finite ι]
    [Field K] [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) :
    NonAssocAlgebra.IsSimple K A ↔
      Nonempty ι ∧ NonAssocAlgebra.IsPerfect K A ∧ (assocDigraph b).IsStronglyConnected := by
  constructor
  · rintro ⟨⟨x, y, hxy⟩, hIdeals⟩
    have hne : Nonempty ι := by
      by_contra h; have : IsEmpty ι := not_nonempty_iff.mp h
      have h0 : x = 0 := b.repr.injective (Finsupp.ext fun i ↦ isEmptyElim i)
      exact hxy (by simp [h0])
    have hperf : NonAssocAlgebra.IsPerfect K A :=
      (hIdeals _ isTwoSidedIdealSubmodule_squareSubmodule).resolve_left fun hbot ↦
        hxy ((Submodule.mem_bot K).mp (hbot ▸ NonAssocAlgebra.mul_mem_squareSubmodule x y))
    refine ⟨hne, hperf, fun i j ↦ ?_⟩
    let S : Set ι := {k | Relation.ReflTransGen (assocDigraph b).Adj i k}
    have hI := isTwoSidedIdealSubmodule_span_closed_set b hb (S := S) fun _ hu _ huv ↦ hu.tail huv
    have hI_top : Submodule.span K (b '' S) = ⊤ := (hIdeals _ hI).resolve_left fun hbot ↦
      b.ne_zero i ((Submodule.mem_bot K).mp
        (hbot ▸ Submodule.subset_span ⟨i, Relation.ReflTransGen.refl, rfl⟩))
    exact (mem_span_image_iff b S (b j)).mp (hI_top ▸ Submodule.mem_top) j (by simp [b.repr_self])
  · rintro ⟨⟨i₀⟩, hperf, hsc⟩
    have hnd := (isNonDegenerate_iff_forall_mul_self_ne_zero b hb).mp
      (IsPerfect.isNonDegenerate b hb hperf)
    refine ⟨⟨b i₀, b i₀, hnd i₀⟩, fun I hI ↦ ?_⟩
    by_cases hbot : I = ⊥
    · exact Or.inl hbot
    · right
      have hex : ∃ x ∈ I, x ≠ 0 := by
        by_contra hall; push Not at hall
        exact hbot (le_bot_iff.mp fun x hx ↦ (Submodule.mem_bot K).mpr (hall x hx))
      obtain ⟨x, hxI, hx0⟩ := hex
      have hcoord : ∃ i : ι, b.repr x i ≠ 0 := by
        by_contra hall; push Not at hall
        exact hx0 (b.repr.injective (Finsupp.ext fun i ↦ by simpa using hall i))
      obtain ⟨i, hxi⟩ := hcoord
      have hsq_le : NonAssocAlgebra.squareSubmodule K A ≤ I := by
        rw [squareSubmodule_eq_span_mul_self b hb, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact mul_self_mem_of_reflTransGen hb hI (mul_self_mem_of_repr_ne_zero hb hI hxI hxi)
          (hsc i j)
      rw [(NonAssocAlgebra.isPerfect_iff K A).mp hperf] at hsq_le
      exact top_le_iff.mp hsq_le

/-- Simplicity characterization on a nonempty finite index type `[Finite ι] [Nonempty ι]`. -/
theorem isSimple_iff_isPerfect_and_isStronglyConnected {ι K A : Type*} [Finite ι] [Nonempty ι]
    [Field K] [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) :
    NonAssocAlgebra.IsSimple K A ↔
      NonAssocAlgebra.IsPerfect K A ∧ (assocDigraph b).IsStronglyConnected := by
  rw [isSimple_iff_nonempty_isPerfect_and_isStronglyConnected b hb]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨‹Nonempty ι›, h⟩⟩

/-- Simplicity of `OfMatrix ω` in terms of `Nonempty ι`, `ω.det ≠ 0`, and strong connectivity of
`matrixDigraph ω`. -/
theorem isSimple_ofMatrix_iff {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (ω : Matrix ι ι K) :
    NonAssocAlgebra.IsSimple K (OfMatrix ω) ↔
      Nonempty ι ∧ ω.det ≠ 0 ∧ (matrixDigraph ω).IsStronglyConnected := by
  rw [isSimple_iff_nonempty_isPerfect_and_isStronglyConnected (stdBasis ω)
      (isNaturalBasis_stdBasis ω),
    isPerfect_ofMatrix_iff_det_ne_zero, assocDigraph_stdBasis]

/-- **Absolute simplicity under scalar extension**: `OfMatrix ω` is simple over `K` if and only if
its base change `OfMatrix (ω.map (algebraMap K L))` is simple over any field extension `L / K`. -/
theorem isSimple_baseChange_iff {ι K L : Type*} [Fintype ι] [Field K] [Field L] [Algebra K L]
    (ω : Matrix ι ι K) :
    NonAssocAlgebra.IsSimple K (OfMatrix ω) ↔
      NonAssocAlgebra.IsSimple L (OfMatrix (ω.map (algebraMap K L))) := by
  classical
  rw [isSimple_ofMatrix_iff, isSimple_ofMatrix_iff,
    matrixDigraph_map_eq (algebraMap K L).injective ω,
    show (ω.map (algebraMap K L)).det = algebraMap K L ω.det from
      ((algebraMap K L).map_det ω).symm,
    ne_eq, ne_eq, map_eq_zero_iff _ (algebraMap K L).injective]

end Simplicity

/-! ### 3. Connected-component fragmentation and indecomposability -/

section Fragmentation
variable {ι R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

/-- The submodule spanned by the natural basis vectors in a weakly connected component
`C : (assocDigraph b).WCC`. -/
noncomputable def componentSubmodule (b : Module.Basis ι R A) (C : (assocDigraph b).WCC) :
    Submodule R A :=
  Submodule.span R (b '' C.carrier)

/-- Definitional unfolding of `componentSubmodule`. -/
theorem componentSubmodule_def (b : Module.Basis ι R A) (C : (assocDigraph b).WCC) :
    componentSubmodule b C = Submodule.span R (b '' C.carrier) := rfl

/-- An element `x` lies in `componentSubmodule b C` if and only if every index in its basis support
belongs to `C.carrier`. -/
@[simp, grind =] theorem mem_componentSubmodule_iff (b : Module.Basis ι R A)
    (C : (assocDigraph b).WCC) (x : A) :
    x ∈ componentSubmodule b C ↔ ∀ i : ι, b.repr x i ≠ 0 → i ∈ C.carrier :=
  mem_span_image_iff b C.carrier x

/-- Every basis vector `b i` belongs to the component submodule of its weakly connected component.
-/
theorem basis_mem_componentSubmodule (b : Module.Basis ι R A) {C : (assocDigraph b).WCC} {i : ι}
    (hi : i ∈ C.carrier) : b i ∈ componentSubmodule b C :=
  Submodule.subset_span ⟨i, hi, rfl⟩

/-- Every component submodule `componentSubmodule b C` of an evolution algebra is a two-sided ideal
submodule. -/
theorem isTwoSidedIdealSubmodule_componentSubmodule [IsScalarTower R A A] [SMulCommClass R A A]
    (b : Module.Basis ι R A) (hb : IsNaturalBasis b) (C : (assocDigraph b).WCC) :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule R (componentSubmodule b C) :=
  isTwoSidedIdealSubmodule_span_closed_set b hb fun _ hi _ hadj ↦
    Digraph.WCC.mem_carrier_of_adj_left hi hadj

/-- Distinct weakly connected component submodules multiply to `0`. -/
theorem mul_eq_zero_of_ne_wcc [IsScalarTower R A A] [SMulCommClass R A A]
    (b : Module.Basis ι R A) (hb : IsNaturalBasis b) {C₁ C₂ : (assocDigraph b).WCC}
    (hne : C₁ ≠ C₂) {x y : A} (hx : x ∈ componentSubmodule b C₁)
    (hy : y ∈ componentSubmodule b C₂) : x * y = 0 := by
  rw [mem_componentSubmodule_iff] at hx hy
  rw [hb.mul_eq_sum_repr]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi1 : i ∈ C₁.carrier := hx i (Finsupp.mem_support_iff.mp hi)
  have hy0 : b.repr y i = 0 := by
    by_contra hne0
    exact hne (hi1.symm.trans (hy i hne0))
  simp [hy0]

private theorem span_image_inf_eq_bot (b : Module.Basis ι R A) {S T : Set ι}
    (hdisj : Disjoint S T) : Submodule.span R (b '' S) ⊓ Submodule.span R (b '' T) = ⊥ := by
  refine le_bot_iff.mp fun x ⟨hxS, hxT⟩ ↦ (Submodule.mem_bot R).mpr ?_
  have hS := (mem_span_image_iff b S x).mp hxS
  have hT := (mem_span_image_iff b T x).mp hxT
  apply b.repr.injective; ext i; rw [map_zero, zero_apply]
  by_contra hi; exact Set.disjoint_left.mp hdisj (hS i hi) (hT i hi)

/-- **Connected-component direct sum decomposition**: an evolution algebra decomposes as the
internal direct sum of its weakly connected component ideals `componentSubmodule b C`. -/
theorem isInternal_componentSubmodule (b : Module.Basis ι R A)
    [DecidableEq (assocDigraph b).WCC] :
    DirectSum.IsInternal (componentSubmodule b) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨iSupIndep_def.mpr fun C ↦ ?_, eq_top_iff.mpr fun x _ ↦ ?_⟩
  · have hrest : ⨆ (C' : (assocDigraph b).WCC) (_ : C' ≠ C), componentSubmodule b C' ≤
        Submodule.span R (b '' C.carrierᶜ) :=
      iSup₂_le fun _ hne ↦
        Submodule.span_mono (Set.image_mono fun _ hi hiC ↦ hne (hi.symm.trans hiC))
    rw [disjoint_iff, ← le_bot_iff]
    exact le_trans (inf_le_inf_left _ hrest) (span_image_inf_eq_bot b disjoint_compl_right).le
  · have hsum : x = ∑ i ∈ (b.repr x).support, b.repr x i • b i := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (b.linearCombination_repr x).symm
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ <|
      Submodule.mem_iSup_of_mem ((assocDigraph b).toWCC i)
        (basis_mem_componentSubmodule b (Digraph.WCC.mem_carrier_self _ i))

end Fragmentation

section Indecomposability
variable {ι K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

private theorem mul_self_mem_left_or_right_of_directSum {b : Module.Basis ι K A}
    (hb : IsNaturalBasis b) (hnd : NonAssocAlgebra.IsNonDegenerate K A)
    {I J : Submodule K A} (hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K I)
    (hJ : NonAssocAlgebra.IsTwoSidedIdealSubmodule K J)
    (hsup : I ⊔ J = ⊤) (hinf : I ⊓ J = ⊥) (j : ι) :
    (b j * b j ∈ I ∧ b j * b j ∉ J) ∨ (b j * b j ∈ J ∧ b j * b j ∉ I) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : b j ∈ I ⊔ J)
  have hsum : b.repr x j + b.repr y j = 1 := by
    simpa only [map_add, add_apply, b.repr_self, Finsupp.single_eq_same] using
      congrArg (fun z ↦ b.repr z j) hxy
  have hnot_both : ¬ (b j * b j ∈ I ∧ b j * b j ∈ J) := fun ⟨h1, h2⟩ ↦
    (isNonDegenerate_iff_forall_mul_self_ne_zero b hb).mp hnd j
      ((Submodule.mem_bot K).mp (hinf ▸ (⟨h1, h2⟩ : b j * b j ∈ I ⊓ J)))
  by_cases hxj : b.repr x j = 0
  · have hyj : b.repr y j ≠ 0 := by rw [hxj, zero_add] at hsum; exact hsum ▸ one_ne_zero
    have hmemJ := mul_self_mem_of_repr_ne_zero hb hJ hy hyj
    exact Or.inr ⟨hmemJ, fun hmemI ↦ hnot_both ⟨hmemI, hmemJ⟩⟩
  · have hmemI := mul_self_mem_of_repr_ne_zero hb hI hx hxj
    exact Or.inl ⟨hmemI, fun hmemJ ↦ hnot_both ⟨hmemI, hmemJ⟩⟩

private theorem eq_bot_of_forall_mul_self_notMem {b : Module.Basis ι K A} (hb : IsNaturalBasis b)
    {I : Submodule K A} (hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K I)
    (h : ∀ j : ι, b j * b j ∉ I) : I = ⊥ := by
  refine le_bot_iff.mp fun u hu ↦ (Submodule.mem_bot K).mpr ?_
  apply b.repr.injective; ext j; rw [map_zero, zero_apply]
  by_contra huj; exact h j (mul_self_mem_of_repr_ne_zero hb hI hu huj)

/-- **Indecomposability characterization (Cabrera Casado–Siles Molina–Velasco)**: a non-degenerate
evolution `K`-algebra `A` with natural basis `b : Module.Basis ι K A` (`Nonempty ι`) has connected
inclusive simple graph `(assocDigraph b).toSimpleGraphInclusive` if and only if `A` cannot be
written as the internal direct sum of two proper nonzero two-sided ideals. -/
theorem isConnected_toSimpleGraphInclusive_iff_indecomposable [Nonempty ι]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) (hnd : NonAssocAlgebra.IsNonDegenerate K A) :
    (assocDigraph b).toSimpleGraphInclusive.Connected ↔
      ∀ I J : Submodule K A,
        NonAssocAlgebra.IsTwoSidedIdealSubmodule K I →
        NonAssocAlgebra.IsTwoSidedIdealSubmodule K J →
        I ⊔ J = ⊤ → I ⊓ J = ⊥ → I = ⊥ ∨ J = ⊥ := by
  constructor
  · intro hconn I J hI hJ hsup hinf
    let S : Set ι := {j | b j * b j ∈ I}
    by_cases hSempty : S = ∅
    · exact Or.inl <| eq_bot_of_forall_mul_self_notMem hb hI fun j hj ↦
        Set.notMem_empty j (hSempty ▸ hj)
    · by_cases hSuniv : S = Set.univ
      · refine Or.inr <| eq_bot_of_forall_mul_self_notMem hb hJ fun j hj ↦ ?_
        have hI_j : j ∈ S := hSuniv ▸ Set.mem_univ j
        exact (isNonDegenerate_iff_forall_mul_self_ne_zero b hb).mp hnd j
          ((Submodule.mem_bot K).mp (hinf ▸ (⟨hI_j, hj⟩ : b j * b j ∈ I ⊓ J)))
      · exfalso
        obtain ⟨u, huS, v, hvS, huv | hvu⟩ := Digraph.exists_adj_mem_notMem_of_preconnected
          hconn.preconnected (Set.ne_empty_iff_nonempty.mp hSempty) hSuniv
        · exact hvS (mul_self_mem_of_adj hb hI huS huv)
        · have hvJ : b v * b v ∈ J :=
            (mul_self_mem_left_or_right_of_directSum hb hnd hI hJ hsup hinf v).elim
              (fun h ↦ (hvS h.1).elim) (fun h ↦ h.1)
          have huJ := mul_self_mem_of_adj hb hJ hvJ hvu
          exact (isNonDegenerate_iff_forall_mul_self_ne_zero b hb).mp hnd u
            ((Submodule.mem_bot K).mp (hinf ▸ (⟨huS, huJ⟩ : b u * b u ∈ I ⊓ J)))
  · intro hind
    refine ⟨fun u v ↦ ?_⟩; by_contra hnr
    let C : (assocDigraph b).WCC := (assocDigraph b).toWCC u
    have hI := isTwoSidedIdealSubmodule_componentSubmodule b hb C
    have hJ := isTwoSidedIdealSubmodule_span_closed_set b hb (S := C.carrierᶜ)
      fun _ hi _ hadj hjC ↦ hi (Digraph.WCC.mem_carrier_of_adj_right hjC hadj)
    have hsup : componentSubmodule b C ⊔ Submodule.span K (b '' C.carrierᶜ) = ⊤ := by
      rw [componentSubmodule_def, ← Submodule.span_union, ← Set.image_union,
        Set.union_compl_self, Set.image_univ, b.span_eq]
    have hinf : componentSubmodule b C ⊓ Submodule.span K (b '' C.carrierᶜ) = ⊥ :=
      span_image_inf_eq_bot b disjoint_compl_right
    rcases hind _ _ hI hJ hsup hinf with hIb | hJb
    · exact b.ne_zero u ((Submodule.mem_bot K).mp
        (hIb ▸ basis_mem_componentSubmodule b (Digraph.WCC.mem_carrier_self _ u)))
    · have hv : v ∉ C.carrier := fun hvC ↦ hnr (Digraph.toWCC_eq_iff_reachable.mp hvC.symm)
      exact b.ne_zero v ((Submodule.mem_bot K).mp (hJb ▸ Submodule.subset_span ⟨v, hv, rfl⟩))

/-- **Uniqueness of direct-sum summands into ideals**: in a non-degenerate evolution `K`-algebra
with natural basis `b`, if `A = I ⊕ J` with `I, J` two-sided ideals and `I` is nonzero and
indecomposable as a direct sum of two proper nonzero two-sided ideals of `A`, then `I` coincides
with `componentSubmodule b C` for a unique weakly connected component `C : (assocDigraph b).WCC`.
-/
theorem eq_componentSubmodule_of_indecomposable_directSum
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) (hnd : NonAssocAlgebra.IsNonDegenerate K A)
    {I J : Submodule K A} (hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K I)
    (hJ : NonAssocAlgebra.IsTwoSidedIdealSubmodule K J)
    (hsup : I ⊔ J = ⊤) (hinf : I ⊓ J = ⊥) (hIne : I ≠ ⊥)
    (hIind : ∀ I₁ I₂ : Submodule K A,
      NonAssocAlgebra.IsTwoSidedIdealSubmodule K I₁ →
      NonAssocAlgebra.IsTwoSidedIdealSubmodule K I₂ →
      I₁ ⊔ I₂ = I → I₁ ⊓ I₂ = ⊥ → I₁ = ⊥ ∨ I₂ = ⊥) :
    ∃! C : (assocDigraph b).WCC, I = componentSubmodule b C := by
  let S : Set ι := {j | b j * b j ∈ I}
  have hS_closed : ∀ u v : ι, (assocDigraph b).Adj u v → (u ∈ S ↔ v ∈ S) := fun u v huv ↦
    ⟨fun hu ↦ mul_self_mem_of_adj hb hI hu huv, fun hv ↦
      (mul_self_mem_left_or_right_of_directSum hb hnd hI hJ hsup hinf u).elim (·.1) fun huJ ↦
        absurd ((Submodule.mem_bot K).mp (hinf ▸
          (⟨hv, mul_self_mem_of_adj hb hJ huJ.1 huv⟩ : b v * b v ∈ I ⊓ J)))
          ((isNonDegenerate_iff_forall_mul_self_ne_zero b hb).mp hnd v)⟩
  have hS_walk : ∀ {u v : ι}, (assocDigraph b).toSimpleGraphInclusive.Walk u v →
      (u ∈ S ↔ v ∈ S) := by
    intro u v p; induction p with
    | nil => rfl
    | @cons x y _ hadj _ ih =>
      exact (hadj.2.elim (hS_closed x y) fun h2 ↦ (hS_closed y x h2).symm).trans ih
  have hI_eq_span : I = Submodule.span K (b '' S) := by
    refine le_antisymm
      (fun x hx ↦ (mem_span_image_iff b S x).mpr fun i hi ↦
        mul_self_mem_of_repr_ne_zero hb hI hx hi)
      (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, hiS, rfl⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : b i ∈ I ⊔ J)
    have hy0 : y = 0 := by
      apply b.repr.injective; ext j; rw [map_zero, zero_apply]
      by_contra hyj
      have hjnotS : j ∉ S := fun hjI ↦
        (isNonDegenerate_iff_forall_mul_self_ne_zero b hb).mp hnd j ((Submodule.mem_bot K).mp
          (hinf ▸ (⟨hjI, mul_self_mem_of_repr_ne_zero hb hJ hy hyj⟩ : b j * b j ∈ I ⊓ J)))
      have hxj0 : b.repr x j = 0 := by_contra fun hxj ↦
        hjnotS (mul_self_mem_of_repr_ne_zero hb hI hx hxj)
      have hsum : b.repr y j = b.repr (b i) j := by
        simpa only [map_add, add_apply, hxj0, zero_add] using
          congrArg (fun z ↦ b.repr z j) hxy
      by_cases hji : j = i
      · exact hjnotS (hji ▸ hiS)
      · rw [b.repr_self, Finsupp.single_eq_of_ne hji] at hsum; exact hyj hsum
    rw [hy0, add_zero] at hxy; exact hxy ▸ hx
  have hSne : S.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    exact hIne (by rw [hI_eq_span, h, Set.image_empty, Submodule.span_empty])
  obtain ⟨u, huS⟩ := hSne
  let C : (assocDigraph b).WCC := (assocDigraph b).toWCC u
  have hC_sub : C.carrier ⊆ S := fun v hv ↦
    let ⟨p⟩ := Digraph.toWCC_eq_iff_reachable.mp hv.symm; (hS_walk p).mp huS
  have hS_eq : S = C.carrier := by
    refine Set.Subset.antisymm ?_ hC_sub
    have hI₁ := isTwoSidedIdealSubmodule_componentSubmodule b hb C
    have hI₂ := isTwoSidedIdealSubmodule_span_closed_set b hb (S := S \ C.carrier)
      fun i hi j hadj ↦ ⟨(hS_closed i j hadj).mp hi.1,
        fun hjC ↦ hi.2 (Digraph.WCC.mem_carrier_of_adj_right hjC hadj)⟩
    have hsup12 : componentSubmodule b C ⊔ Submodule.span K (b '' (S \ C.carrier)) = I := by
      rw [hI_eq_span, componentSubmodule_def, ← Submodule.span_union, ← Set.image_union]
      congr 2; exact Set.union_sdiff_cancel hC_sub
    have hinf12 : componentSubmodule b C ⊓ Submodule.span K (b '' (S \ C.carrier)) = ⊥ :=
      span_image_inf_eq_bot b disjoint_sdiff_self_right
    rcases hIind _ _ hI₁ hI₂ hsup12 hinf12 with h1 | h2
    · exact absurd ((Submodule.mem_bot K).mp
        (h1 ▸ basis_mem_componentSubmodule b (Digraph.WCC.mem_carrier_self _ u))) (b.ne_zero u)
    · intro v hvS; by_contra hvC
      exact b.ne_zero v ((Submodule.mem_bot K).mp
        (h2 ▸ Submodule.subset_span ⟨v, ⟨hvS, hvC⟩, rfl⟩))
  have hI_eq_C : I = componentSubmodule b C := by rw [hI_eq_span, hS_eq]; rfl
  refine ⟨C, hI_eq_C, fun C' hC' ↦ ?_⟩
  obtain ⟨v, hv⟩ := C'.carrier_nonempty
  have hvC : v ∈ C.carrier := (mem_componentSubmodule_iff b C (b v)).mp
    ((hC'.symm.trans hI_eq_C) ▸ basis_mem_componentSubmodule b hv) v (by simp [b.repr_self])
  exact hv.symm.trans hvC

end Indecomposability

/-! ### 4. Nilpotency equivalences and the sharp `2^{n - 1} + 1` index bound -/

section Nilpotency

/-- A cyclic sequence of length `m ≥ 1` in a digraph `D`: `∀ r : Fin m, D.Adj (v r) (v (r + 1))`. -/
private def IsCycleSeq {V : Type*} (D : Digraph V) (m : ℕ) (v : Fin m → V) : Prop :=
  ∃ hm : 0 < m, ∀ r : Fin m, D.Adj (v r) (v ⟨(r.val + 1) % m, Nat.mod_lt _ hm⟩)

private theorem exists_cycleSeq_of_not_isAcyclic {V : Type*} {D : Digraph V}
    (h : ¬ D.IsAcyclic) : ∃ (m : ℕ) (v : Fin m → V), IsCycleSeq D m v := by
  rw [Digraph.isAcyclic_iff] at h; push Not at h
  obtain ⟨u, huu⟩ := h
  have hchain : ∀ {a b : V}, Relation.TransGen D.Adj a b →
      ∃ (m : ℕ) (hm : 0 < m) (f : Fin (m + 1) → V),
        f ⟨0, by omega⟩ = a ∧ f ⟨m, by omega⟩ = b ∧
        ∀ r : Fin m, D.Adj (f ⟨r.val, by omega⟩) (f ⟨r.val + 1, by omega⟩) := by
    intro a b hab
    induction hab with
    | @single c hac =>
      exact ⟨1, by omega, fun i ↦ if i.val = 0 then a else c, rfl, rfl, fun r ↦ by simp [hac]⟩
    | @tail c d _ hcd ih =>
      obtain ⟨m, hm, f, hf0, hfm, hstep⟩ := ih
      refine ⟨m + 1, by omega, fun i ↦ if hi : i.val ≤ m then f ⟨i.val, by omega⟩ else d,
        by simpa using hf0, by simp, fun r ↦ ?_⟩
      by_cases hr : r.val < m
      · simp only [show r.val ≤ m by omega, show r.val + 1 ≤ m by omega, dite_true]
        exact hstep ⟨r.val, hr⟩
      · simp only [show r.val ≤ m by omega, show ¬ (r.val + 1 ≤ m) by omega, dite_true, dite_false]
        simpa [show r.val = m by omega, hfm] using hcd
  obtain ⟨m, hm, f, hf0, hfm, hstep⟩ := hchain huu
  refine ⟨m, fun r ↦ f ⟨r.val, by omega⟩, hm, fun r ↦ ?_⟩
  by_cases hr : r.val + 1 < m
  · simpa [Nat.mod_eq_of_lt hr] using hstep r
  · have hrm : r.val + 1 = m := by omega
    have hmod : (r.val + 1) % m = 0 := by rw [hrm, Nat.mod_self]
    have hEq : f ⟨r.val + 1, by omega⟩ = f ⟨0, by omega⟩ := by
      rw [show (⟨r.val + 1, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ from Fin.ext hrm, hfm, hf0]
    simpa [hmod, hEq] using hstep r

private theorem exists_chordless_cycleSeq {V : Type*} {D : Digraph V} (h : ¬ D.IsAcyclic) :
    ∃ (m : ℕ) (hm : 0 < m) (v : Fin m → V),
      Function.Injective v ∧
      (∀ r : Fin m, D.Adj (v r) (v ⟨(r.val + 1) % m, Nat.mod_lt _ hm⟩)) ∧
      (∀ r s : Fin m, D.Adj (v r) (v s) → s.val = (r.val + 1) % m) := by
  classical
  have hex : ∃ m : ℕ, ∃ v : Fin m → V, IsCycleSeq D m v := exists_cycleSeq_of_not_isAcyclic h
  have hspec := Nat.find_spec hex
  have hm_min : ∀ n < Nat.find hex, ¬ ∃ v : Fin n → V, IsCycleSeq D n v :=
    fun n hn ↦ Nat.find_min hex hn
  generalize Nat.find hex = m at hspec hm_min
  obtain ⟨v, hm_pos, hstep⟩ := hspec
  have hv_inj : Function.Injective v := by
    have hdist : ∀ a c : Fin m, a.val < c.val → v a = v c → False := fun a c hac hvac ↦ by
      let len : ℕ := c.val - a.val
      refine hm_min len (by omega) ⟨fun t ↦ v ⟨a.val + t.val, by omega⟩, by omega, fun t ↦ ?_⟩
      by_cases ht : t.val + 1 < len
      · have hmod : (t.val + 1) % len = t.val + 1 := Nat.mod_eq_of_lt ht
        have harg : (⟨(a.val + t.val + 1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) =
            ⟨a.val + (t.val + 1) % len, by omega⟩ :=
          Fin.ext (by dsimp; rw [hmod, Nat.mod_eq_of_lt (by omega), Nat.add_assoc])
        dsimp only; rw [← harg]; exact hstep ⟨a.val + t.val, by omega⟩
      · have hmod : (t.val + 1) % len = 0 := by rw [show t.val + 1 = len by omega, Nat.mod_self]
        have hs := hstep ⟨a.val + t.val, by omega⟩
        simp only [show (a.val + t.val + 1) % m = c.val by
          rw [show a.val + t.val + 1 = c.val by omega, Nat.mod_eq_of_lt c.isLt]] at hs
        simp only [hmod, add_zero]; simpa [hvac] using hs
    intro r s hrs; by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    exacts [hdist r s hlt hrs, hdist s r hgt hrs.symm]
  have hchordless : ∀ r s : Fin m, D.Adj (v r) (v s) → s.val = (r.val + 1) % m := by
    intro r s hrs; by_contra hne
    let d : ℕ := (r.val + m - s.val) % m
    have hd_eq_cases : (s.val ≤ r.val → d = r.val - s.val) ∧
        (r.val < s.val → d = r.val + m - s.val) :=
      ⟨fun hsr ↦ by
          change (r.val + m - s.val) % m = r.val - s.val
          rw [show r.val + m - s.val = (r.val - s.val) + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)],
        fun hrs' ↦ Nat.mod_eq_of_lt (by omega)⟩
    have hlen_lt : d + 1 < m := by
      have hd_lt : d < m := Nat.mod_lt _ hm_pos
      have hd_ne : d ≠ m - 1 := fun hdm ↦ hne <| by
        by_cases hsr : s.val ≤ r.val
        · have := hd_eq_cases.1 hsr
          have : r.val = m - 1 ∧ s.val = 0 := by omega
          rw [this.1, this.2, show m - 1 + 1 = m by omega, Nat.mod_self]
        · have := hd_eq_cases.2 (by omega)
          rw [show s.val = r.val + 1 by omega, Nat.mod_eq_of_lt (by omega)]
      omega
    refine hm_min (d + 1) hlen_lt ⟨fun t ↦ v ⟨(s.val + t.val) % m, Nat.mod_lt _ hm_pos⟩,
      by omega, fun t ↦ ?_⟩
    by_cases ht : t.val < d
    · have hidx : ((s.val + t.val) % m + 1) % m = (s.val + (t.val + 1)) % m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      simpa [Nat.mod_eq_of_lt (show t.val + 1 < d + 1 by omega), hidx] using
        hstep ⟨(s.val + t.val) % m, Nat.mod_lt _ hm_pos⟩
    · have hteq : t.val = d := by omega
      have hsd : (s.val + d) % m = r.val := by
        by_cases hsr : s.val ≤ r.val
        · rw [hd_eq_cases.1 hsr, show s.val + (r.val - s.val) = r.val by omega,
            Nat.mod_eq_of_lt r.isLt]
        · rw [hd_eq_cases.2 (by omega), show s.val + (r.val + m - s.val) = r.val + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
      have h1 : (⟨(s.val + t.val) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = r :=
        Fin.ext (by dsimp; rw [hteq, hsd])
      have h2 : (⟨(s.val + (t.val + 1) % (d + 1)) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = s :=
        Fin.ext (by dsimp; rw [show t.val + 1 = d + 1 by omega, Nat.mod_self, add_zero,
          Nat.mod_eq_of_lt s.isLt])
      dsimp only; rw [h1, h2]; exact hrs
  exact ⟨m, hm_pos, v, hv_inj, hstep, hchordless⟩

private theorem isAcyclic_of_isPrincipalNil {ι K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (hnil : NonAssocAlgebra.IsPrincipalNil A) :
    (assocDigraph b).IsAcyclic := by
  classical
  by_contra hnot
  obtain ⟨m, hm_pos, v, hv_inj, hstep, hchordless⟩ := exists_chordless_cycleSeq hnot
  let x : A := ∑ r : Fin m, b (v r)
  have hx_repr : ∀ i : ι, b.repr x i = if i ∈ Set.range v then 1 else 0 := fun i ↦ by
    change b.repr (∑ r : Fin m, b (v r)) i = _
    rw [map_sum, sum_apply]
    by_cases hi : i ∈ Set.range v
    · obtain ⟨r, rfl⟩ := hi
      have hmem : v r ∈ Set.range v := ⟨r, rfl⟩
      simp only [hmem, ite_true]
      rw [Finset.sum_eq_single r]
      · simp [b.repr_self]
      · intro s _ hsr
        rw [b.repr_self, Finsupp.single_eq_of_ne (fun h ↦ hsr (hv_inj h.symm))]
      · intro hr; exact (hr (Finset.mem_univ r)).elim
    · simp only [hi, ite_false]
      exact Finset.sum_eq_zero fun r _ ↦ by
        simp [b.repr_self, show v r ≠ i from fun h ↦ hi ⟨r, h⟩]
  have hpow : ∀ k ≥ 1, ∀ r : Fin m, b.repr (NonAssocAlgebra.principalPow x k) (v r) ≠ 0 := by
    intro k hk; obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
    induction n with
    | zero =>
      intro r; have hmem : v r ∈ Set.range v := ⟨r, rfl⟩
      rw [NonAssocAlgebra.principalPow_one, hx_repr (v r)]; simp [hmem]
    | succ n ih =>
      intro s
      rw [NonAssocAlgebra.principalPow_succ x (by omega), hb.mul_eq_sum_repr, map_sum,
        sum_apply]
      let r : Fin m := ⟨(s.val + m - 1) % m, Nat.mod_lt _ hm_pos⟩
      have hrs : s.val = (r.val + 1) % m := by
        by_cases hs0 : s.val = 0
        · have hrval : r.val = m - 1 := by
            change (s.val + m - 1) % m = m - 1
            rw [hs0, zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [hs0, hrval, show m - 1 + 1 = m by omega, Nat.mod_self]
        · have hrval : r.val = s.val - 1 := by
            change (s.val + m - 1) % m = s.val - 1
            rw [show s.val + m - 1 = (s.val - 1) + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hrval, show s.val - 1 + 1 = s.val by omega, Nat.mod_eq_of_lt s.isLt]
      rw [Finset.sum_eq_single (v r)]
      · have hmem : v r ∈ Set.range v := ⟨r, rfl⟩
        simp only [map_smul, smul_apply, smul_eq_mul, hx_repr (v r), hmem, ite_true,
          mul_one]
        have hstep_r : (assocDigraph b).Adj (v r) (v s) := by
          have hs' := hstep r
          rwa [show (⟨(r.val + 1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = s from
            Fin.ext hrs.symm] at hs'
        exact mul_ne_zero (ih r) hstep_r
      · intro i _ hivr
        simp only [map_smul, smul_apply, smul_eq_mul]
        by_cases hi : i ∈ Set.range v
        · obtain ⟨t, rfl⟩ := hi
          have hnadj : ¬ (assocDigraph b).Adj (v t) (v s) := fun hadj ↦ hivr <| congrArg v <|
            Fin.ext <| by
              have hEq : (t.val + 1) % m = (r.val + 1) % m := (hchordless t s hadj).symm.trans hrs
              by_cases ht1 : t.val + 1 < m <;> by_cases hr1 : r.val + 1 < m
              · rw [Nat.mod_eq_of_lt ht1, Nat.mod_eq_of_lt hr1] at hEq; omega
              · rw [Nat.mod_eq_of_lt ht1, show r.val + 1 = m by omega, Nat.mod_self] at hEq; omega
              · rw [show t.val + 1 = m by omega, Nat.mod_self, Nat.mod_eq_of_lt hr1] at hEq; omega
              · omega
          simp [show b.repr (b (v t) * b (v t)) (v s) = 0 from by_contra fun hne0 ↦ hnadj hne0]
        · simp [hx_repr i, hi]
      · intro hnot; exact (hnot (Finsupp.mem_support_iff.mpr (ih r))).elim
  obtain ⟨k, hk, h0⟩ := hnil x
  have hne := hpow k hk ⟨0, hm_pos⟩
  rw [h0, map_zero, zero_apply] at hne
  exact hne rfl

section TailFiltration
variable {ι K A : Type*} [Fintype ι] [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

private noncomputable def tailSubmodule (b : Module.Basis ι K A) (e : ι ≃ Fin (Fintype.card ι))
    (r : ℕ) : Submodule K A :=
  Submodule.span K (b '' {i : ι | r ≤ (e i).val})

private theorem mul_mem_tailSubmodule_of_mem_left (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (e : ι ≃ Fin (Fintype.card ι)) (he : ∀ i j : ι, structureMatrix b i j ≠ 0 → e i < e j)
    {r : ℕ} {x y : A} (hx : x ∈ tailSubmodule b e r) :
    x * y ∈ tailSubmodule b e (r + 1) := by
  rw [tailSubmodule, mem_span_image_iff] at hx ⊢
  intro j hj
  obtain ⟨i, hi, hadj⟩ := exists_adj_of_repr_mul_ne_zero hb hj
  have hri : r ≤ (e i).val := hx i hi
  have hlt : (e i).val < (e j).val := Fin.lt_def.mp (he i j hadj)
  exact show r + 1 ≤ (e j).val by omega

private theorem lowerPower_le_tailSubmodule (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (e : ι ≃ Fin (Fintype.card ι)) (he : ∀ i j : ι, structureMatrix b i j ≠ 0 → e i < e j) :
    ∀ r k : ℕ, 2 ^ r < k → NonAssocAlgebra.lowerPower K A k ≤ tailSubmodule b e (r + 1) := by
  intro r
  induction r with
  | zero =>
    intro k hk
    refine le_trans (NonAssocAlgebra.lowerPower_antitone K A (by omega)
      (show 2 ≤ k by simp at hk; omega)) ?_
    rw [NonAssocAlgebra.lowerPower_two, NonAssocAlgebra.squareSubmodule_def,
      NonAssocAlgebra.mulSubmodule_le_iff]
    exact fun x _ y _ ↦ mul_mem_tailSubmodule_of_mem_left b hb e he
      ((mem_span_image_iff b _ x).mpr fun _ _ ↦ Nat.zero_le _)
  | succ r ih =>
    intro k hk
    have hk2 : 2 ≤ k := by have := Nat.one_le_pow (r + 1) 2 (by omega); omega
    rw [NonAssocAlgebra.lowerPower_eq_iSup K A hk2]
    refine iSup₂_le fun i hi ↦ ?_
    simp only [Finset.mem_Ico] at hi
    rw [NonAssocAlgebra.mulSubmodule_le_iff]
    intro x hx y hy
    have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
    by_cases hgt : 2 ^ r < i
    · exact mul_mem_tailSubmodule_of_mem_left b hb e he (ih i hgt hx)
    · rw [hb.comm]; exact mul_mem_tailSubmodule_of_mem_left b hb e he (ih (k - i) (by omega) hy)

private theorem lowerPower_eq_bot_of_equiv (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (e : ι ≃ Fin (Fintype.card ι)) (he : ∀ i j : ι, structureMatrix b i j ≠ 0 → e i < e j)
    (hcard : 1 ≤ Fintype.card ι) :
    NonAssocAlgebra.lowerPower K A (2 ^ (Fintype.card ι - 1) + 1) = ⊥ := by
  refine le_bot_iff.mp (le_trans (lowerPower_le_tailSubmodule b hb e he (Fintype.card ι - 1)
    (2 ^ (Fintype.card ι - 1) + 1) (by omega)) fun x hx ↦ (Submodule.mem_bot K).mpr ?_)
  rw [tailSubmodule, mem_span_image_iff] at hx
  apply b.repr.injective; ext i; rw [map_zero, zero_apply]
  by_contra hxi; have hle : Fintype.card ι - 1 + 1 ≤ (e i).val := hx i hxi
  have hlt := (e i).isLt; omega

/-- **Nilpotency equivalences (`List.TFAE`)**: for a finite-dimensional evolution `K`-algebra `A`
with natural basis `b : Module.Basis ι K A`, the following five conditions are equivalent:
1. `A` is principal-nil (`NonAssocAlgebra.IsPrincipalNil A`);
2. `A` is right-nilpotent (`NonAssocAlgebra.IsRightNilpotent K A`);
3. `A` is nilpotent (`NonAssocAlgebra.IsNilpotent K A`);
4. `assocDigraph b` is acyclic (`(assocDigraph b).IsAcyclic`);
5. `structureMatrix b` admits a strictly upper-triangular relabeling
   `∃ e : ι ≃ Fin (Fintype.card ι), ∀ i j, structureMatrix b i j ≠ 0 → e i < e j`. -/
theorem nilpotent_tfae (b : Module.Basis ι K A) (hb : IsNaturalBasis b) :
    List.TFAE
      [NonAssocAlgebra.IsPrincipalNil A,
       NonAssocAlgebra.IsRightNilpotent K A,
       NonAssocAlgebra.IsNilpotent K A,
       (assocDigraph b).IsAcyclic,
       ∃ e : ι ≃ Fin (Fintype.card ι), ∀ i j : ι, structureMatrix b i j ≠ 0 → e i < e j] := by
  tfae_have 3 → 2 := NonAssocAlgebra.IsNilpotent.isRightNilpotent
  tfae_have 2 → 1 := NonAssocAlgebra.IsRightNilpotent.isPrincipalNil
  tfae_have 1 → 4 := isAcyclic_of_isPrincipalNil b hb
  tfae_have 4 → 5 := fun h ↦ let ⟨e, he⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp h
    ⟨e, fun _ _ hij ↦ he hij⟩
  tfae_have 5 → 3 := fun ⟨e, he⟩ ↦ by
    by_cases hcard : Fintype.card ι = 0
    · refine ⟨1, by omega, le_bot_iff.mp fun x _ ↦ (Submodule.mem_bot K).mpr ?_⟩
      have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
      exact b.repr.injective (Finsupp.ext fun i ↦ isEmptyElim i)
    · exact ⟨2 ^ (Fintype.card ι - 1) + 1, Nat.succ_le_succ (Nat.zero_le _),
        lowerPower_eq_bot_of_equiv b hb e he (by omega)⟩
  tfae_finish

/-- A finite-dimensional evolution algebra is nilpotent if and only if its structure matrix admits a
strictly upper-triangular relabeling. -/
theorem isNilpotent_iff_exists_strictlyUpperTriangular (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) :
    NonAssocAlgebra.IsNilpotent K A ↔
      ∃ e : ι ≃ Fin (Fintype.card ι), ∀ i j : ι, structureMatrix b i j ≠ 0 → e i < e j :=
  (nilpotent_tfae b hb).out 3 5

/-- **Sharp nilpotency index upper bound**: every nilpotent finite-dimensional evolution `K`-algebra
with `1 ≤ Fintype.card ι` satisfies `A^{2^{n - 1} + 1} = ⊥`. -/
theorem lowerPower_eq_bot_of_isNilpotent (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hnil : NonAssocAlgebra.IsNilpotent K A) (hcard : 1 ≤ Fintype.card ι) :
    NonAssocAlgebra.lowerPower K A (2 ^ (Fintype.card ι - 1) + 1) = ⊥ := by
  obtain ⟨e, he⟩ := (isNilpotent_iff_exists_strictlyUpperTriangular b hb).mp hnil
  exact lowerPower_eq_bot_of_equiv b hb e he hcard

end TailFiltration

section NilpotentCorollaries
variable {ι K A : Type*} [Finite ι] [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- A finite-dimensional evolution algebra with natural basis `b` is nilpotent if and only if
`assocDigraph b` is acyclic. -/
theorem isNilpotent_iff_isAcyclic (b : Module.Basis ι K A) (hb : IsNaturalBasis b) :
    NonAssocAlgebra.IsNilpotent K A ↔ (assocDigraph b).IsAcyclic := by
  have := Fintype.ofFinite ι; exact (nilpotent_tfae b hb).out 3 4

/-- A finite-dimensional evolution algebra is nilpotent if and only if it is principal-nil. -/
theorem isNilpotent_iff_isPrincipalNil (b : Module.Basis ι K A) (hb : IsNaturalBasis b) :
    NonAssocAlgebra.IsNilpotent K A ↔ NonAssocAlgebra.IsPrincipalNil A := by
  have := Fintype.ofFinite ι; exact (nilpotent_tfae b hb).out 3 1

/-- A finite-dimensional evolution algebra is nilpotent if and only if it is right-nilpotent. -/
theorem isNilpotent_iff_isRightNilpotent (b : Module.Basis ι K A) (hb : IsNaturalBasis b) :
    NonAssocAlgebra.IsNilpotent K A ↔ NonAssocAlgebra.IsRightNilpotent K A := by
  have := Fintype.ofFinite ι; exact (nilpotent_tfae b hb).out 3 2

end NilpotentCorollaries

/-- **Sharpness / attainment of the `2^{n - 1} + 1` bound**: for every `n ≥ 1`, the evolution
algebra `OfMatrix (nilpotentPathMatrix n K)` is nilpotent of exact index `2^{n - 1} + 1`. -/
theorem isNilpotentOfIndex_nilpotentPathMatrix {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) :
    NonAssocAlgebra.IsNilpotentOfIndex K (OfMatrix (nilpotentPathMatrix n K))
      (2 ^ (n - 1) + 1) := by
  let b := stdBasis (nilpotentPathMatrix n K)
  have hb : IsNaturalBasis b := isNaturalBasis_stdBasis (nilpotentPathMatrix n K)
  have hpow_pos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ _ (by omega)
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  have he : ∀ i j : Fin n, structureMatrix b i j ≠ 0 → e i < e j := fun i j hij ↦ by
    rw [structureMatrix_stdBasis, nilpotentPathMatrix_apply] at hij
    have hval : j.val = i.val + 1 := by by_contra hne; exact hij (by simp [hne])
    exact Fin.lt_def.mpr (by simp [e, hval])
  have hbot : NonAssocAlgebra.lowerPower K (OfMatrix (nilpotentPathMatrix n K))
      (2 ^ (n - 1) + 1) = ⊥ := by
    have h := lowerPower_eq_bot_of_equiv b hb e he (by rw [Fintype.card_fin]; exact hn)
    rwa [Fintype.card_fin] at h
  have hmem : ∀ r : ℕ, (hr : r < n) →
      b ⟨r, hr⟩ ∈ NonAssocAlgebra.lowerPower K (OfMatrix (nilpotentPathMatrix n K)) (2 ^ r) := by
    intro r; induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have hsq : b ⟨r, by omega⟩ * b ⟨r, by omega⟩ = b ⟨r + 1, hr⟩ := funext fun j ↦ by
        change (stdBasis (nilpotentPathMatrix n K) ⟨r, by omega⟩ *
          stdBasis (nilpotentPathMatrix n K) ⟨r, by omega⟩) j =
          stdBasis (nilpotentPathMatrix n K) ⟨r + 1, hr⟩ j
        rw [stdBasis_mul_self, nilpotentPathMatrix_apply, stdBasis_apply]
        by_cases hj : j = ⟨r + 1, hr⟩
        · subst hj; simp
        · simp [hj, show j.val ≠ r + 1 from fun h ↦ hj (Fin.ext h)]
      rw [show 2 ^ (r + 1) = 2 ^ r + 2 ^ r by ring, ← hsq]
      exact NonAssocAlgebra.mul_mem_lowerPower (Nat.one_le_pow _ _ (by omega))
        (Nat.one_le_pow _ _ (by omega)) (ih (by omega)) (ih (by omega))
  refine ⟨by omega, hbot, fun hbot' ↦ ?_⟩
  rw [Nat.add_sub_cancel] at hbot'
  exact b.ne_zero ⟨n - 1, by omega⟩ ((Submodule.mem_bot K).mp (hbot' ▸ hmem (n - 1) (by omega)))

end Nilpotency

/-! ### 5. Nontrivial witnesses -/

section Witnesses

/-- `OfMatrix (cyclicMatrix 2 ℚ)` is a nontrivial simple evolution algebra. -/
theorem isSimple_ofMatrix_cyclic_fin2_rat :
    NonAssocAlgebra.IsSimple ℚ (OfMatrix (cyclicMatrix 2 ℚ)) := by
  rw [isSimple_ofMatrix_iff]
  refine ⟨⟨0⟩, ?_, fun u v ↦ ?_⟩
  · have hmul : cyclicMatrix 2 ℚ * cyclicMatrix 2 ℚ = 1 := by
      ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
      change (∑ k : ZMod 2, (if k = i + 1 then (1 : ℚ) else 0) *
        (if j = k + 1 then (1 : ℚ) else 0)) = if i = j then 1 else 0
      rw [Finset.sum_eq_single (i + 1)]
      · simp only [ite_true, one_mul, add_assoc, show (1 : ZMod 2) + 1 = 0 from rfl, add_zero]
        by_cases hij : i = j; · subst hij; simp
        · simp [hij, Ne.symm hij]
      · intro k _ hk; simp [hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    intro hdet
    have h1 : (cyclicMatrix 2 ℚ * cyclicMatrix 2 ℚ).det = (1 : ℚ) := by rw [hmul, Matrix.det_one]
    rw [Matrix.det_mul, hdet, zero_mul] at h1; exact zero_ne_one h1
  · have hcases : u = v ∨ v = u + 1 := by revert u v; decide
    rcases hcases with rfl | rfl
    · exact .refl
    · exact .single (by rw [matrixDigraph_adj, cyclicMatrix_apply]; simp)

/-- `OfMatrix (diagMatrix (Fin 2) ℚ)` is perfect yet not simple (its associated digraph is
disconnected). -/
theorem not_isSimple_ofMatrix_diag_fin2_rat :
    ¬ NonAssocAlgebra.IsSimple ℚ (OfMatrix (diagMatrix (Fin 2) ℚ)) := by
  rw [isSimple_ofMatrix_iff]; rintro ⟨-, -, hsc⟩
  have h0_eq : ∀ v : Fin 2,
      Relation.ReflTransGen (matrixDigraph (diagMatrix (Fin 2) ℚ)).Adj 0 v → v = 0 := by
    intro v hv; induction hv with
    | refl => rfl
    | @tail x y _ hxy ih =>
      subst ih; rw [matrixDigraph_adj, diagMatrix_apply] at hxy
      by_contra hy0; exact hxy (by simp [Ne.symm hy0])
  exact absurd (h0_eq 1 (hsc 0 1)) (by decide)

end Witnesses
end EvolutionAlgebra
