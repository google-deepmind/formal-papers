module

public import TauCeti.Topology.CWComplex.Classical.Finite
public import TauCeti.Topology.CWComplex.Classical.Sphere.Basic
public import TauCeti.Topology.CWComplex.Classical.Subcomplex

import TauCeti.Topology.CWComplex.Classical.CompactSupport

/-!
# Complete Distributive Lattice of Subcomplexes, Generated Hulls, and Compact Absorption

This module develops the order-theoretic, hull-theoretic, and compactness foundations of
subcomplexes of classical relative and absolute CW complexes in Hausdorff ambient spaces:

1. **Complete and completely distributive subcomplex lattice**: extremal elements `⊥` and `⊤`,
   binary joins and meets `E ⊔ F` and `E ⊓ F`, arbitrary suprema and infima `sSup S` and `sInf S`,
   closedness of arbitrary unions `D ∪ ⋃ E ∈ S, (E : Set X)` via the weak topology, and the
   `CompleteLattice`, `CompletelyDistribLattice`, and `CompleteDistribLattice` instances on
   `Topology.RelCWComplex.Subcomplex C`.
2. **Cellularly closed cell families and generated subcomplex hulls**: the predicate
   `Topology.RelCWComplex.IsCellularClosed`, its closed-cell reformulation, the order isomorphism
   `Topology.RelCWComplex.subcomplexOrderIsoCellularClosed`, the generated subcomplex hull
   `Topology.RelCWComplex.Subcomplex.closure`, and the Galois insertion
   `Topology.RelCWComplex.Subcomplex.giClosure`.
3. **Finite subcomplex absorption and compactness criterion**: stability of relative cellular
   finiteness under finite suprema, Hatcher's theorem that every closed cell and every compact
   subset is absorbed by a relatively finite subcomplex, and the equivalence of compactness and
   cellular finiteness (`Topology.RelCWComplex.isCompact_iff_finite_of_isCompact_base` and
   `Topology.CWComplex.isCompact_iff_finite`).
4. **Domain-authentic witnesses**: non-compact infinite discrete CW structure on `ℤ` contrasted
   with compact finite generated subcomplex hulls, together with nontrivial positive and negative
   witnesses for `Topology.CWComplex.IsCellularClosed` on the unit circle in
   `EuclideanSpace ℝ (Fin 2)` equipped with `TauCeti.sphereCWComplex`.

## Main declarations

- `Topology.RelCWComplex.Subcomplex.instCompleteLattice`,
  `Topology.RelCWComplex.Subcomplex.instCompletelyDistribLattice`: complete and completely
  distributive (hence `CompleteDistribLattice`) lattice structure on `Subcomplex C`.
- `Topology.RelCWComplex.IsCellularClosed`,
  `Topology.RelCWComplex.Subcomplex.ofIsCellularClosed`,
  `Topology.RelCWComplex.subcomplexOrderIsoCellularClosed`: cellularly closed cell-index families
  and their order isomorphism with `Subcomplex C`.
- `Topology.RelCWComplex.Subcomplex.closure`, `Topology.RelCWComplex.Subcomplex.giClosure`:
  generated subcomplex hull and Galois insertion with `Set C`.
- `Topology.RelCWComplex.exists_finite_subcomplex_closedCell`,
  `Topology.RelCWComplex.Subcomplex.finite_closure_of_isCompact`,
  `Topology.RelCWComplex.exists_finite_subcomplex_of_isCompact`: Hatcher's finite subcomplex
  absorption theorem.
- `Topology.RelCWComplex.isCompact_iff_finite_of_isCompact_base`,
  `Topology.CWComplex.isCompact_iff_finite`, `Topology.CWComplex.compactSpace_iff_finite`:
  equivalence of compactness and cellular finiteness.

## References

* Faqruddin Ali Azam, Edward Richmond, *On the generating function for intervals in Young's
  lattice*, arXiv:2107.09149 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Set Function

namespace Topology

/-! ### 1. Complete Distributive Lattice on `RelCWComplex.Subcomplex` -/

namespace RelCWComplex.Subcomplex

section Basic

variable {X : Type*} [TopologicalSpace X] {C D : Set X} [RelCWComplex C D]

/-- Every relative CW complex has at least its base subcomplex `⊥`. -/
instance instInhabited : Inhabited (Subcomplex C) := ⟨⊥⟩

@[grind =] lemma mem_bot_iff {x : X} : x ∈ (⊥ : Subcomplex C) ↔ x ∈ D := Iff.rfl

@[grind =, alias_in CWComplex.Subcomplex]
lemma mem_sup_iff {E F : Subcomplex C} {x : X} : x ∈ E ⊔ F ↔ x ∈ E ∨ x ∈ F := Iff.rfl

@[grind =, alias_in CWComplex.Subcomplex]
lemma mem_inf_iff {E F : Subcomplex C} {x : X} : x ∈ E ⊓ F ↔ x ∈ E ∧ x ∈ F := Iff.rfl

end Basic

section Lattice

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]

/-- Arbitrary supremum `sSup S` of a family of subcomplexes, with underlying set
`D ∪ ⋃ E ∈ S, (E : Set X)` (closed in `X` via `Subcomplex.mk'`) and cell sets
`⋃ E ∈ S, E.I n`. -/
instance instSupSet : SupSet (Subcomplex C) where
  sSup S :=
    Subcomplex.mk' C (D ∪ ⋃ E ∈ S, (E : Set X)) (fun n ↦ ⋃ E ∈ S, E.I n)
      (fun _ i ↦ by
        obtain ⟨E, hES, hiE⟩ := mem_iUnion₂.1 i.property
        exact (E.closedCell_subset_of_mem hiE).trans
          (subset_union_of_subset_right (subset_biUnion_of_mem hES) D))
      (by
        refine subset_antisymm (union_subset subset_union_left
          (iUnion_subset fun _ ↦ iUnion_subset fun j ↦ ?_))
          (union_subset subset_union_left (iUnion₂_subset fun E hES ↦ ?_))
        · obtain ⟨E, hES, hjE⟩ := mem_iUnion₂.1 j.property
          exact (E.openCell_subset_of_mem hjE).trans
            (subset_union_of_subset_right (subset_biUnion_of_mem hES) D)
        · exact E.union ▸ union_subset subset_union_left
            (iUnion_subset fun n ↦ iUnion_subset fun j ↦
              subset_union_of_subset_right
                (subset_iUnion₂ (s := fun m (k : ↥(⋃ F ∈ S, F.I m)) ↦ openCell (C := C) m k.val)
                  n ⟨j.val, mem_biUnion hES j.property⟩) D))

/-- Arbitrary infimum `sInf S` of a family of subcomplexes, with underlying set
`C ∩ ⋂ E ∈ S, (E : Set X)` and cell sets `⋂ E ∈ S, E.I n`. -/
instance instInfSet : InfSet (Subcomplex C) where
  sInf S :=
    { carrier := C ∩ ⋂ E ∈ S, (E : Set X)
      I := fun n ↦ ⋂ E ∈ S, E.I n
      closed' := RelCWComplex.isClosed.inter (isClosed_biInter fun E _ ↦ E.closed)
      union' := by
        refine subset_antisymm (union_subset
          (subset_inter base_subset_complex (subset_iInter₂ fun E _ ↦ E.base_subset))
          (iUnion_subset fun n ↦ iUnion_subset fun j ↦
            subset_inter (openCell_subset_complex n j.val)
              (subset_iInter₂ fun E hES ↦
                E.openCell_subset_of_mem (mem_iInter₂.1 j.property E hES)))) ?_
        rintro x ⟨hxC, hxS⟩
        rcases union_iUnion_openCell_eq_complex (C := C) ▸ hxC with hxD | hxC
        · exact Or.inl hxD
        · obtain ⟨n, i, hxi⟩ := mem_iUnion₂.1 hxC
          have hiS : i ∈ ⋂ E ∈ S, E.I n := mem_iInter₂.2 fun E hES ↦ by
            by_contra hiE
            exact (E.disjoint_openCell_subcomplex_of_notMem hiE).notMem_of_mem_left
              hxi (mem_iInter₂.1 hxS E hES)
          exact Or.inr (mem_iUnion₂.2 ⟨n, ⟨i, hiS⟩, hxi⟩) }

@[grind =, alias_in CWComplex.Subcomplex]
lemma mem_top_iff {x : X} : x ∈ (⊤ : Subcomplex C) ↔ x ∈ C := Iff.rfl

@[simp, norm_cast, grind =]
lemma coe_sSup (S : Set (Subcomplex C)) :
    ((sSup S : Subcomplex C) : Set X) = D ∪ ⋃ E ∈ S, (E : Set X) := rfl

@[simp, grind =, alias_in CWComplex.Subcomplex]
lemma sSup_I (S : Set (Subcomplex C)) (n : ℕ) : (sSup S).I n = ⋃ E ∈ S, E.I n := rfl

@[simp, grind =]
lemma mem_sSup_iff {S : Set (Subcomplex C)} {x : X} :
    x ∈ sSup S ↔ x ∈ D ∨ ∃ E ∈ S, x ∈ E := by simp [← SetLike.mem_coe]

/-- Every arbitrary union of subcomplexes together with the base `D` is closed in `X`. -/
theorem isClosed_base_union_biUnion (S : Set (Subcomplex C)) :
    IsClosed (D ∪ ⋃ E ∈ S, (E : Set X)) := (sSup S).closed

@[simp, norm_cast, grind =, alias_in CWComplex.Subcomplex]
lemma coe_sInf (S : Set (Subcomplex C)) :
    ((sInf S : Subcomplex C) : Set X) = C ∩ ⋂ E ∈ S, (E : Set X) := rfl

@[simp, grind =, alias_in CWComplex.Subcomplex]
lemma sInf_I (S : Set (Subcomplex C)) (n : ℕ) : (sInf S).I n = ⋂ E ∈ S, E.I n := rfl

@[simp, grind =, alias_in CWComplex.Subcomplex]
lemma mem_sInf_iff {S : Set (Subcomplex C)} {x : X} :
    x ∈ sInf S ↔ x ∈ C ∧ ∀ E ∈ S, x ∈ E := by simp [← SetLike.mem_coe]

/-- Complete lattice structure on `Subcomplex C` ordered by set inclusion. -/
instance instCompleteLattice : CompleteLattice (Subcomplex C) where
  sup := (· ⊔ ·)
  le_sup_left _ _ := subset_union_left
  le_sup_right _ _ := subset_union_right
  sup_le _ _ _ h₁ h₂ := union_subset h₁ h₂
  inf := (· ⊓ ·)
  inf_le_left _ _ := inter_subset_left
  inf_le_right _ _ := inter_subset_right
  le_inf _ _ _ h₁ h₂ := subset_inter h₁ h₂
  sSup := sSup
  isLUB_sSup _ :=
    ⟨fun _ hE ↦ subset_union_of_subset_right (subset_biUnion_of_mem hE) D,
      fun E hSE ↦ union_subset E.base_subset (iUnion₂_subset hSE)⟩
  sInf := sInf
  isGLB_sInf _ :=
    ⟨fun _ hE ↦ inter_subset_right.trans (biInter_subset_of_mem hE),
      fun E hES ↦ subset_inter E.subset_complex (subset_iInter₂ hES)⟩
  top := ⊤
  le_top E := E.subset_complex
  bot := ⊥
  bot_le E := E.base_subset

-- Compile-time definitional equality checks ensuring zero lattice typeclass diamonds.
example :
    instCompleteLattice.toBoundedOrder.toOrderBot.toBot = (inferInstance : Bot (Subcomplex C)) ∧
    instCompleteLattice.toBoundedOrder.toOrderTop.toTop = (inferInstance : Top (Subcomplex C)) ∧
    instCompleteLattice.toLattice.toSemilatticeSup.toMax = (inferInstance : Max (Subcomplex C)) ∧
    instCompleteLattice.toLattice.toSemilatticeInf.toMin = (inferInstance : Min (Subcomplex C)) ∧
    instCompleteLattice.toSupSet = (inferInstance : SupSet (Subcomplex C)) ∧
    instCompleteLattice.toInfSet = (inferInstance : InfSet (Subcomplex C)) ∧
    instCompleteLattice.toLattice.toSemilatticeSup.toPartialOrder =
      (inferInstance : PartialOrder (Subcomplex C)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Lattice

section Extensionality

variable {X : Type*} [TopologicalSpace X] {C D : Set X} [RelCWComplex C D]

/-- A subcomplex of `(C, D)` is uniquely determined by its cell-index family `Subcomplex.I`. -/
@[alias_in CWComplex.Subcomplex]
theorem I_injective : Injective (Subcomplex.I (C := C)) :=
  fun _ _ h ↦ le_antisymm
    (le_iff_I_subset.2 fun n ↦ (congrFun h n).le)
    (le_iff_I_subset.2 fun n ↦ (congrFun h n).ge)

/-- Extensionality of subcomplexes via equality of `n`-cell index sets in every dimension. -/
@[alias_in CWComplex.Subcomplex]
lemma ext_I {E F : Subcomplex C} (h : ∀ n, E.I n = F.I n) : E = F :=
  I_injective (funext h)

end Extensionality

section Lattice

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]

/-- Completely distributive complete lattice structure on `Subcomplex C` (which also furnishes
`CompleteDistribLattice (Subcomplex C)` via `CompletelyDistribLattice.toCompleteDistribLattice`),
pulled back along the injective supremum- and infimum-preserving cell-set map `Subcomplex.I`. -/
instance instCompletelyDistribLattice : CompletelyDistribLattice (Subcomplex C) :=
  CompletelyDistribLattice.ofMinimalAxioms <|
    I_injective.completelyDistribLatticeMinimalAxioms .of Subcomplex.I
      (fun S ↦ by ext n i; simp)
      (fun S ↦ by ext n i; simp)

example :
    instCompletelyDistribLattice.toCompleteLattice =
      (inferInstance : CompleteLattice (Subcomplex C)) := rfl

@[simp, norm_cast, grind =]
lemma coe_iSup {ι : Sort*} (f : ι → Subcomplex C) :
    ((⨆ k, f k : Subcomplex C) : Set X) = D ∪ ⋃ k, (f k : Set X) := by
  rw [iSup, coe_sSup, biUnion_range]

@[simp, grind =, alias_in CWComplex.Subcomplex]
lemma iSup_I {ι : Sort*} (f : ι → Subcomplex C) (n : ℕ) :
    (⨆ k, f k).I n = ⋃ k, (f k).I n := by rw [iSup, sSup_I, biUnion_range]

@[simp, grind =]
lemma mem_iSup_iff {ι : Sort*} {f : ι → Subcomplex C} {x : X} :
    x ∈ ⨆ k, f k ↔ x ∈ D ∨ ∃ k, x ∈ f k := by simp [← SetLike.mem_coe]

@[simp, norm_cast, grind =, alias_in CWComplex.Subcomplex]
lemma coe_iInf {ι : Sort*} (f : ι → Subcomplex C) :
    ((⨅ k, f k : Subcomplex C) : Set X) = C ∩ ⋂ k, (f k : Set X) := by
  rw [iInf, coe_sInf, biInter_range]

@[simp, grind =, alias_in CWComplex.Subcomplex]
lemma iInf_I {ι : Sort*} (f : ι → Subcomplex C) (n : ℕ) :
    (⨅ k, f k).I n = ⋂ k, (f k).I n := by rw [iInf, sInf_I, biInter_range]

@[simp, grind =, alias_in CWComplex.Subcomplex]
lemma mem_iInf_iff {ι : Sort*} {f : ι → Subcomplex C} {x : X} :
    x ∈ ⨅ k, f k ↔ x ∈ C ∧ ∀ k, x ∈ f k := by simp [← SetLike.mem_coe]

end Lattice

end RelCWComplex.Subcomplex

namespace CWComplex.Subcomplex

section Basic

variable {X : Type*} [TopologicalSpace X] {C : Set X} [CWComplex C]

/-- For an absolute CW complex, the bottom subcomplex `⊥` has empty underlying set. -/
@[simp, norm_cast, grind =]
lemma coe_bot : ((⊥ : Subcomplex C) : Set X) = ∅ := rfl

/-- Cell-index sets of `⊥` in an absolute CW complex are empty. -/
@[grind =]
lemma bot_I (n : ℕ) : (⊥ : Subcomplex C).I n = ∅ := rfl

/-- Underlying set of the binary join `E ⊔ F` in an absolute CW complex. -/
@[norm_cast, grind =]
lemma coe_sup (E F : Subcomplex C) : ((E ⊔ F : Subcomplex C) : Set X) = (E : Set X) ∪ F := rfl

/-- Cell-index sets of `E ⊔ F` in an absolute CW complex. -/
@[grind =]
lemma sup_I (E F : Subcomplex C) (n : ℕ) : (E ⊔ F).I n = E.I n ∪ F.I n := rfl

/-- Underlying set of the binary meet `E ⊓ F` in an absolute CW complex. -/
@[norm_cast, grind =]
lemma coe_inf (E F : Subcomplex C) : ((E ⊓ F : Subcomplex C) : Set X) = (E : Set X) ∩ F := rfl

/-- Cell-index sets of `E ⊓ F` in an absolute CW complex. -/
@[grind =]
lemma inf_I (E F : Subcomplex C) (n : ℕ) : (E ⊓ F).I n = E.I n ∩ F.I n := rfl

end Basic

section Lattice

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]

/-- Underlying set of the top subcomplex `⊤` in an absolute Hausdorff CW complex. -/
@[norm_cast, grind =]
lemma coe_top : ((⊤ : Subcomplex C) : Set X) = C := rfl

/-- Cell-index sets of `⊤` in an absolute Hausdorff CW complex. -/
@[grind =]
lemma top_I (n : ℕ) : (⊤ : Subcomplex C).I n = univ := rfl

/-- For an absolute CW complex, `sSup S` has underlying set `⋃ E ∈ S, (E : Set X)`. -/
@[norm_cast, grind =]
lemma coe_sSup (S : Set (Subcomplex C)) :
    ((sSup S : Subcomplex C) : Set X) = ⋃ E ∈ S, (E : Set X) := empty_union _

/-- For an absolute CW complex, `⨆ k, f k` has underlying set `⋃ k, (f k : Set X)`. -/
@[norm_cast, grind =]
lemma coe_iSup {ι : Sort*} (f : ι → Subcomplex C) :
    ((⨆ k, f k : Subcomplex C) : Set X) = ⋃ k, (f k : Set X) := by
  simp [RelCWComplex.Subcomplex.coe_iSup]

/-- Every arbitrary union of subcomplexes of a Hausdorff CW complex is closed in `X`. -/
theorem isClosed_biUnion (S : Set (Subcomplex C)) : IsClosed (⋃ E ∈ S, (E : Set X)) :=
  coe_sSup S ▸ (sSup S).closed

/-- Every indexed union of subcomplexes of a Hausdorff CW complex is closed in `X`. -/
theorem isClosed_iUnion {ι : Sort*} (f : ι → Subcomplex C) : IsClosed (⋃ k, (f k : Set X)) :=
  coe_iSup f ▸ (⨆ k, f k).closed

end Lattice

end CWComplex.Subcomplex

namespace RelCWComplex

section SkeletonExtremals

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]

/-- The `0`-stage `skeletonLT C 0` (the `(-1)`-skeleton) equals the bottom subcomplex `⊥`. -/
@[simp, grind =, alias_in CWComplex]
lemma skeletonLT_zero_eq_bot : skeletonLT C 0 = (⊥ : Subcomplex C) :=
  SetLike.coe_injective (skeletonLT_zero_eq_base (C := C))

/-- The `⊤`-stage `skeletonLT C ⊤` equals the top subcomplex `⊤`. -/
@[simp, grind =, alias_in CWComplex]
lemma skeletonLT_top_eq_top : skeletonLT C ⊤ = (⊤ : Subcomplex C) :=
  SetLike.coe_injective (skeletonLT_top (C := C))

/-- The `⊤`-skeleton `skeleton C ⊤` equals the top subcomplex `⊤`. -/
@[alias_in CWComplex]
lemma skeleton_top_eq_top : skeleton C ⊤ = (⊤ : Subcomplex C) := skeletonLT_top_eq_top

end SkeletonExtremals

/-! ### 2. Cellularly Closed Cell Families and Generated Subcomplex Hulls -/

section CellularClosed

variable {X : Type*} [TopologicalSpace X] {C D : Set X}

/-- A graded family of cell subsets `I : ∀ n, Set (cell C n)` of a relative CW complex `(C, D)` is
*cellularly closed* if the cell frontier of every selected `n`-cell lies in the union of the base
`D` with the selected open cells of dimension strictly less than `n`. -/
def IsCellularClosed (C : Set X) {D : Set X} [RelCWComplex C D]
    (I : ∀ n, Set (cell C n)) : Prop :=
  ∀ n, ∀ i ∈ I n,
    cellFrontier (C := C) n i ⊆ D ∪ ⋃ (m < n) (j : I m), openCell (C := C) m j.val

/-- Defining characterization of `RelCWComplex.IsCellularClosed`. -/
lemma isCellularClosed_def [RelCWComplex C D] {I : ∀ n, Set (cell C n)} :
    IsCellularClosed C I ↔
      ∀ n, ∀ i ∈ I n,
        cellFrontier (C := C) n i ⊆ D ∪ ⋃ (m < n) (j : I m), openCell (C := C) m j.val :=
  Iff.rfl

/-- Simp characterization of `RelCWComplex.IsCellularClosed` via bounded open-cell unions. -/
@[simp, grind =]
lemma isCellularClosed_iff [RelCWComplex C D] {I : ∀ n, Set (cell C n)} :
    IsCellularClosed C I ↔
      ∀ n, ∀ i ∈ I n,
        cellFrontier (C := C) n i ⊆ D ∪ ⋃ (m < n) (j ∈ I m), openCell (C := C) m j := by
  simp only [isCellularClosed_def, iUnion_coe_set]

/-- Closed-cell characterization of `RelCWComplex.IsCellularClosed`: `I` is cellularly closed if
and only if every closed cell indexed by `I` lies in `D` together with all open cells indexed by
`I`. -/
theorem isCellularClosed_iff_closedCell_subset [RelCWComplex C D] {I : ∀ n, Set (cell C n)} :
    IsCellularClosed C I ↔
      ∀ n, ∀ i ∈ I n,
        closedCell (C := C) n i ⊆ D ∪ ⋃ (m : ℕ) (j : I m), openCell (C := C) m j.val := by
  rw [isCellularClosed_def]
  refine ⟨fun h n i hi ↦ ?_, fun h n i hi x hx ↦ ?_⟩
  · rw [← cellFrontier_union_openCell_eq_closedCell]
    refine union_subset ((h n i hi).trans (union_subset_union_right D ?_))
      (subset_union_of_subset_right
        (subset_iUnion₂ (s := fun k (c : I k) ↦ openCell (C := C) k c.val) n ⟨i, hi⟩) D)
    exact iUnion₂_subset fun m _ ↦ iUnion_subset fun j ↦
      subset_iUnion₂ (s := fun k (c : I k) ↦ openCell (C := C) k c.val) m j
  · obtain ⟨F, hF⟩ := cellFrontier_subset_finite_openCell (C := C) n i
    rcases hF hx with hxD | hxF
    · exact Or.inl hxD
    · obtain ⟨k, hkn, l, _, hxkl⟩ := by simpa only [mem_iUnion, exists_prop] using hxF
      rcases h n i hi (cellFrontier_subset_closedCell n i hx) with hxD | hxI
      · exact Or.inl hxD
      · obtain ⟨m, j, hxmj⟩ := mem_iUnion₂.1 hxI
        obtain rfl : k = m :=
          (Sigma.mk.inj_iff.1 (eq_of_not_disjoint_openCell (not_disjoint_iff.2 ⟨x, hxkl, hxmj⟩))).1
        exact Or.inr (mem_iUnion₂.2 ⟨k, hkn, mem_iUnion.2 ⟨j, hxmj⟩⟩)

/-- The empty cell-index family is cellularly closed in any relative CW complex `(C, D)`. -/
lemma isCellularClosed_empty [RelCWComplex C D] :
    IsCellularClosed C (fun _ ↦ (∅ : Set (cell C _))) := by simp

/-- The full cell-index family selecting every cell is cellularly closed in any relative CW complex
`(C, D)`. -/
lemma isCellularClosed_univ [RelCWComplex C D] :
    IsCellularClosed C (fun n ↦ (univ : Set (cell C n))) := by
  rw [isCellularClosed_iff]; intro n i _
  obtain ⟨F, hF⟩ := cellFrontier_subset_finite_openCell (C := C) n i
  exact hF.trans (union_subset_union_right D
    (iUnion₂_mono fun _ _ ↦ iUnion_subset fun j ↦ iUnion_subset fun _ ↦
      subset_biUnion_of_mem (mem_univ j)))

/-- The cell-index family of every subcomplex in a Hausdorff ambient space is cellularly closed. -/
@[alias_in CWComplex.Subcomplex]
theorem Subcomplex.isCellularClosed_I [T2Space X] [RelCWComplex C D] (E : Subcomplex C) :
    IsCellularClosed C E.I :=
  isCellularClosed_iff_closedCell_subset.2 fun _ _ hi ↦
    (E.closedCell_subset_of_mem hi).trans E.union.symm.le

/-- Construct a subcomplex of `(C, D)` from a cellularly closed cell-index family `I`. -/
def Subcomplex.ofIsCellularClosed [T2Space X] [RelCWComplex C D] {I : ∀ n, Set (cell C n)}
    (hI : IsCellularClosed C I) : Subcomplex C :=
  Subcomplex.mk' C (D ∪ ⋃ (n : ℕ) (j : I n), openCell (C := C) n j.val) I
    (fun n i ↦ isCellularClosed_iff_closedCell_subset.1 hI n i.val i.property) rfl

@[simp, norm_cast, grind =]
lemma Subcomplex.coe_ofIsCellularClosed [T2Space X] [RelCWComplex C D] {I : ∀ n, Set (cell C n)}
    (hI : IsCellularClosed C I) :
    (Subcomplex.ofIsCellularClosed hI : Set X) =
      D ∪ ⋃ (n : ℕ) (j : I n), openCell (C := C) n j.val := rfl

@[simp, grind =, alias_in CWComplex.Subcomplex]
lemma Subcomplex.ofIsCellularClosed_I [T2Space X] [RelCWComplex C D] {I : ∀ n, Set (cell C n)}
    (hI : IsCellularClosed C I) (n : ℕ) :
    (Subcomplex.ofIsCellularClosed hI).I n = I n := rfl

@[simp, alias_in CWComplex.Subcomplex]
lemma Subcomplex.ofIsCellularClosed_subcomplex_I [T2Space X] [RelCWComplex C D]
    (E : Subcomplex C) :
    Subcomplex.ofIsCellularClosed E.isCellularClosed_I = E :=
  Subcomplex.ext_I fun _ ↦ rfl

/-- Explicit order isomorphism between the subcomplex lattice `Subcomplex C` and the poset of
cellularly closed cell-index families `{I : ∀ n, Set (cell C n) // IsCellularClosed C I}` ordered
componentwise by inclusion. -/
def subcomplexOrderIsoCellularClosed (C : Set X) {D : Set X} [T2Space X] [RelCWComplex C D] :
    Subcomplex C ≃o {I : ∀ n, Set (cell C n) // IsCellularClosed C I} where
  toFun E := ⟨E.I, E.isCellularClosed_I⟩
  invFun I := Subcomplex.ofIsCellularClosed I.property
  left_inv E := Subcomplex.ofIsCellularClosed_subcomplex_I E
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := Subcomplex.le_iff_I_subset.symm

@[simp, alias_in CWComplex]
lemma subcomplexOrderIsoCellularClosed_apply [T2Space X] [RelCWComplex C D] (E : Subcomplex C) :
    subcomplexOrderIsoCellularClosed C E = ⟨E.I, E.isCellularClosed_I⟩ := rfl

@[simp, alias_in CWComplex]
lemma subcomplexOrderIsoCellularClosed_symm_apply [T2Space X] [RelCWComplex C D]
    (I : {I : ∀ n, Set (cell C n) // IsCellularClosed C I}) :
    (subcomplexOrderIsoCellularClosed C).symm I = Subcomplex.ofIsCellularClosed I.property := rfl

end CellularClosed

end RelCWComplex

namespace CWComplex
export RelCWComplex (IsCellularClosed subcomplexOrderIsoCellularClosed)
namespace Subcomplex
export RelCWComplex.Subcomplex (ofIsCellularClosed)
end Subcomplex

section CellularClosed

variable {X : Type*} [TopologicalSpace X] {C : Set X} [CWComplex C]

/-- For an absolute CW complex, a cell family `I` is cellularly closed iff the frontier of every
selected `n`-cell lies in the selected open cells of dimension `< n`. -/
@[grind =]
lemma isCellularClosed_iff {I : ∀ n, Set (cell C n)} :
    IsCellularClosed C I ↔
      ∀ n, ∀ i ∈ I n, cellFrontier (C := C) n i ⊆ ⋃ (m < n) (j ∈ I m), openCell (C := C) m j := by
  simp [RelCWComplex.isCellularClosed_iff]

/-- Closed-cell characterization of `IsCellularClosed` for an absolute CW complex. -/
theorem isCellularClosed_iff_closedCell_subset {I : ∀ n, Set (cell C n)} :
    IsCellularClosed C I ↔
      ∀ n, ∀ i ∈ I n, closedCell (C := C) n i ⊆ ⋃ (m : ℕ) (j : I m), openCell (C := C) m j.val := by
  simpa only [empty_union] using RelCWComplex.isCellularClosed_iff_closedCell_subset (C := C)

/-- Underlying set of `Subcomplex.ofIsCellularClosed` for an absolute CW complex. -/
@[norm_cast, grind =]
lemma Subcomplex.coe_ofIsCellularClosed [T2Space X] {I : ∀ n, Set (cell C n)}
    (hI : IsCellularClosed C I) :
    (Subcomplex.ofIsCellularClosed hI : Set X) =
      ⋃ (n : ℕ) (j : I n), openCell (C := C) n j.val := empty_union _

end CellularClosed

end CWComplex

namespace RelCWComplex.Subcomplex

section Closure

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]

variable (C) in
/-- The *generated subcomplex hull* of a subset `S : Set X` inside `(C, D)`, defined as the
smallest subcomplex of `(C, D)` containing `S ∩ C`. -/
def closure (S : Set X) : Subcomplex C := sInf {E : Subcomplex C | S ∩ C ⊆ E}

variable (C) in
/-- Unfolding identity for `RelCWComplex.Subcomplex.closure`. -/
lemma closure_def (S : Set X) : closure C S = sInf {E : Subcomplex C | S ∩ C ⊆ E} := rfl

/-- The generated subcomplex `closure C S` contains `S ∩ C`. -/
@[alias_in CWComplex.Subcomplex]
lemma inter_subset_closure {S : Set X} : S ∩ C ⊆ closure C S := by
  rw [closure_def, coe_sInf]
  exact subset_inter inter_subset_right (subset_iInter₂ fun _ hE ↦ hE)

/-- Every subset `S ⊆ C` is contained in its generated subcomplex hull `closure C S`. -/
@[alias_in CWComplex.Subcomplex]
lemma subset_closure {S : Set X} (hS : S ⊆ C) : S ⊆ closure C S := by
  have h := inter_subset_closure (C := C) (S := S)
  rwa [inter_eq_left.2 hS] at h

/-- Universal property of `closure C S`: `closure C S ≤ E` iff `S ∩ C ⊆ E`. -/
@[simp, grind =, alias_in CWComplex.Subcomplex]
lemma closure_le_iff {S : Set X} {E : Subcomplex C} : closure C S ≤ E ↔ S ∩ C ⊆ E :=
  ⟨fun h ↦ inter_subset_closure.trans h, fun h ↦ sInf_le h⟩

/-- Universal property of `closure C S` for subsets `S ⊆ C`. -/
@[alias_in CWComplex.Subcomplex]
lemma closure_le_iff_of_subset {S : Set X} {E : Subcomplex C} (hS : S ⊆ C) :
    closure C S ≤ E ↔ S ⊆ E := by rw [closure_le_iff, inter_eq_left.2 hS]

/-- Monotonicity of the generated subcomplex hull `closure C`. -/
@[alias_in CWComplex.Subcomplex]
lemma closure_mono : Monotone (closure C) :=
  fun _ _ hST ↦ closure_le_iff.2 ((inter_subset_inter_left C hST).trans inter_subset_closure)

@[simp, grind =, alias_in CWComplex.Subcomplex]
lemma closure_coe (E : Subcomplex C) : closure C (E : Set X) = E :=
  le_antisymm (closure_le_iff.2 inter_subset_left) (subset_closure E.subset_complex)

/-- Idempotence of the generated subcomplex hull `closure C`. -/
@[alias_in CWComplex.Subcomplex]
lemma closure_idem (S : Set X) : closure C (closure C S : Set X) = closure C S :=
  closure_coe (closure C S)

@[simp, grind =, alias_in CWComplex.Subcomplex]
lemma closure_empty : closure C ∅ = ⊥ := eq_bot_iff.2 (closure_le_iff.2 (by simp))

@[simp, grind =]
lemma closure_base : closure C D = ⊥ :=
  eq_bot_iff.2 (closure_le_iff.2 (inter_subset_left.trans (⊥ : Subcomplex C).base_subset))

@[simp, grind =, alias_in CWComplex.Subcomplex]
lemma closure_self : closure C C = ⊤ := eq_top_iff.2 (subset_closure Subset.rfl)

@[simp, grind =, alias_in CWComplex.Subcomplex]
lemma closure_univ : closure C univ = ⊤ :=
  eq_top_iff.2 (SetLike.coe_subset_coe.1 (by
    simpa only [coe_top, univ_inter] using inter_subset_closure (C := C) (S := univ)))

/-- Binary unions are mapped to binary joins by `closure C`. -/
@[alias_in CWComplex.Subcomplex]
lemma closure_union (S T : Set X) : closure C (S ∪ T) = closure C S ⊔ closure C T :=
  eq_of_forall_ge_iff fun E ↦ by simp only [closure_le_iff, union_inter_distrib_right, sup_le_iff]

/-- Arbitrary indexed unions are mapped to indexed suprema by `closure C`. -/
@[alias_in CWComplex.Subcomplex]
lemma closure_iUnion {ι : Sort*} (f : ι → Set X) :
    closure C (⋃ k, f k) = ⨆ k, closure C (f k) :=
  eq_of_forall_ge_iff fun E ↦ by
    simp only [closure_le_iff, iUnion_inter, iUnion_subset_iff, iSup_le_iff]

variable (C) in
/-- Galois insertion between subsets of the subtype `C` and subcomplexes of `(C, D)`, with left
adjoint `S ↦ closure C ((↑) '' S)` and right adjoint `E ↦ (↑) ⁻¹' (E : Set X)`. -/
def giClosure :
    GaloisInsertion (fun S : Set C ↦ closure C ((↑) '' S))
      (fun E : Subcomplex C ↦ (↑) ⁻¹' (E : Set X)) where
  choice S _ := closure C ((↑) '' S)
  gc S _ := by rw [closure_le_iff_of_subset (Subtype.coe_image_subset C S), image_subset_iff]
  le_l_u E := by rw [Subtype.image_preimage_coe, inter_eq_right.2 E.subset_complex, closure_coe]
  choice_eq _ _ := rfl

end Closure

end RelCWComplex.Subcomplex

namespace CWComplex.Subcomplex
export RelCWComplex.Subcomplex (closure giClosure)
end CWComplex.Subcomplex

/-! ### 3. Hatcher's Finite Subcomplex Theorem and Compactness Criterion -/

namespace RelCWComplex

section FiniteAbsorption

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]

/-- A subcomplex `E : Subcomplex C` is relatively finite over `D` iff its total relative cell type
`Σ n, E.I n` is finite. -/
@[alias_in CWComplex.Subcomplex]
lemma Subcomplex.finite_iff (E : Subcomplex C) :
    Finite (E : Set X) ↔ _root_.Finite (Σ n, E.I n) := finite_iff_finite_cells

/-- Any subcomplex contained in a relatively finite subcomplex is relatively finite. -/
@[alias_in CWComplex.Subcomplex]
lemma Subcomplex.finite_of_le {F E : Subcomplex C} (h : F ≤ E) [Finite (E : Set X)] :
    Finite (F : Set X) := by
  rw [Subcomplex.finite_iff]
  have : _root_.Finite (Σ n, E.I n) := (Subcomplex.finite_iff E).1 inferInstance
  refine Finite.of_injective
    (fun p : Σ n, F.I n ↦ (⟨p.1, ⟨p.2.val, Subcomplex.le_iff_I_subset.1 h p.1 p.2.property⟩⟩ : Σ n,
      E.I n))
    fun ⟨_, i₁, _⟩ ⟨_, i₂, _⟩ hp ↦ ?_
  obtain ⟨rfl, hp'⟩ := Sigma.mk.inj_iff.1 hp
  obtain rfl : i₁ = i₂ := congrArg Subtype.val (eq_of_heq hp')
  rfl

/-- The bottom subcomplex `⊥ : Subcomplex C` has no relative cells and is therefore relatively
finite. -/
@[alias_in CWComplex.Subcomplex]
lemma Subcomplex.finite_bot : Finite ((⊥ : Subcomplex C) : Set X) := by
  rw [Subcomplex.finite_iff]
  have : IsEmpty (Σ n, (⊥ : Subcomplex C).I n) := ⟨fun ⟨_, i⟩ ↦ i.property⟩
  infer_instance

/-- Typeclass instance witnessing relative finiteness of `⊥ : Subcomplex C`. -/
instance Subcomplex.instFiniteBot : Finite ((⊥ : Subcomplex C) : Set X) := Subcomplex.finite_bot

/-- Finite indexed suprema of relatively finite subcomplexes are relatively finite. -/
@[alias_in CWComplex.Subcomplex]
lemma Subcomplex.finite_iSup {ι : Sort*} [_root_.Finite ι] (E : ι → Subcomplex C)
    [∀ k, Finite (E k : Set X)] : Finite ((⨆ k, E k : Subcomplex C) : Set X) := by
  rw [Subcomplex.finite_iff]
  have : _root_.Finite (PLift ι) := Finite.of_equiv ι Equiv.plift.symm
  have (k : PLift ι) : _root_.Finite (Σ n, (E k.down).I n) :=
    (Subcomplex.finite_iff (E k.down)).1 inferInstance
  refine Finite.of_surjective
    (fun p : Σ k : PLift ι, Σ n, (E k.down).I n ↦
      (⟨p.2.1, ⟨p.2.2.val, by rw [Subcomplex.iSup_I]; exact mem_iUnion.2 ⟨p.1.down,
        p.2.2.property⟩⟩⟩ :
        Σ n, (⨆ k, E k).I n)) fun ⟨n, ⟨j, hj⟩⟩ ↦ ?_
  rw [Subcomplex.iSup_I] at hj
  obtain ⟨k, hjk⟩ := mem_iUnion.1 hj
  exact ⟨⟨⟨k⟩, ⟨n, ⟨j, hjk⟩⟩⟩, rfl⟩

/-- Typeclass instance witnessing relative finiteness of finite indexed suprema. -/
instance Subcomplex.instFiniteISup {ι : Sort*} [_root_.Finite ι] (E : ι → Subcomplex C)
    [∀ k, Finite (E k : Set X)] : Finite ((⨆ k, E k : Subcomplex C) : Set X) :=
  Subcomplex.finite_iSup E

/-- Binary joins of relatively finite subcomplexes are relatively finite. -/
@[alias_in CWComplex.Subcomplex]
lemma Subcomplex.finite_sup (E F : Subcomplex C) [Finite (SetLike.coe E)]
    [Finite (SetLike.coe F)] : Finite ((E ⊔ F : Subcomplex C) : Set X) := by
  have hE : Finite (E : Set X) := ‹_›
  have hF : Finite (F : Set X) := ‹_›
  rw [sup_eq_iSup]
  have (b : Bool) : Finite ((cond b E F : Subcomplex C) : Set X) := by
    cases b; exacts [hF, hE]
  exact Subcomplex.finite_iSup (fun b : Bool ↦ cond b E F)

/-- Typeclass instance witnessing relative finiteness of `E ⊔ F`. -/
instance Subcomplex.instFiniteSup (E F : Subcomplex C) [Finite (SetLike.coe E)]
    [Finite (SetLike.coe F)] : Finite ((E ⊔ F : Subcomplex C) : Set X) :=
  Subcomplex.finite_sup E F

/-- `Finset`-indexed suprema of relatively finite subcomplexes are relatively finite. -/
@[alias_in CWComplex.Subcomplex]
lemma Subcomplex.finite_biSup {α : Type*} (s : Finset α) (E : α → Subcomplex C)
    (hE : ∀ k ∈ s, Finite (E k : Set X)) :
    Finite ((⨆ k ∈ s, E k : Subcomplex C) : Set X) := by
  have (k : s) : Finite (E k.val : Set X) := hE k.val k.property
  rw [iSup_subtype']
  exact Subcomplex.finite_iSup (fun k : s ↦ E k.val)

/-- Every closed cell `closedCell n i` of a relative CW complex `(C, D)` in a Hausdorff space is
contained in a relatively finite subcomplex `E : Subcomplex C` with `i ∈ E.I n`. -/
@[alias_in CWComplex]
theorem exists_finite_subcomplex_closedCell (n : ℕ) (i : cell C n) :
    ∃ E : Subcomplex C, Finite (E : Set X) ∧ i ∈ E.I n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    classical
    obtain ⟨F, hF⟩ := cellFrontier_subset_base_union_finite_closedCell (C := C) n i
    choose E₀ hE₀fin hE₀mem using fun (m : Fin n) (j : F m.val) ↦ ih m.val m.isLt j.val
    let E' : Subcomplex C := ⨆ (m : Fin n) (j : F m.val), E₀ m j
    have hE'fin : Finite (E' : Set X) := by
      have (m : Fin n) : Finite ((⨆ j : F m.val, E₀ m j : Subcomplex C) : Set X) := by
        have (j : F m.val) : Finite (E₀ m j : Set X) := hE₀fin m j
        exact Subcomplex.finite_iSup (E₀ m)
      exact Subcomplex.finite_iSup (fun m : Fin n ↦ ⨆ j : F m.val, E₀ m j)
    have hfront : cellFrontier (C := C) n i ⊆ E' := fun x hx ↦ by
      rcases hF hx with hxD | hxcell
      · exact E'.base_subset hxD
      · obtain ⟨m, hmn, j, hjF, hxj⟩ := by simpa only [mem_iUnion, exists_prop] using hxcell
        exact (le_iSup₂ (f := fun (m : Fin n) (j : F m.val) ↦ E₀ m j) ⟨m, hmn⟩ ⟨j, hjF⟩)
          ((E₀ ⟨m, hmn⟩ ⟨j, hjF⟩).closedCell_subset_of_mem (hE₀mem ⟨m, hmn⟩ ⟨j, hjF⟩) hxj)
    let J : ∀ k, Set (cell C k) := fun k ↦ if h : k = n then insert (h ▸ i) (E'.I k) else E'.I k
    have hsubJ (k : ℕ) : E'.I k ⊆ J k := by
      dsimp only [J]; split_ifs; exacts [subset_insert _ _, Subset.rfl]
    have hJ : IsCellularClosed C J := by
      rw [isCellularClosed_def]
      intro k c hc
      dsimp only [J] at hc
      split_ifs at hc with hk
      · subst hk
        rcases hc with rfl | hcE'
        · intro x hx
          rcases E'.union ▸ hfront hx with hxD | hxopen
          · exact Or.inl hxD
          · obtain ⟨m, j, hxm⟩ := mem_iUnion₂.1 hxopen
            have hmk : m < k := by
              by_contra hge
              exact (disjoint_skeletonLT_openCell (Nat.cast_le.2 (Nat.le_of_not_lt hge)))
                |>.notMem_of_mem_left (cellFrontier_subset_skeletonLT k c hx) hxm
            exact Or.inr (mem_iUnion₂.2 ⟨m, hmk, mem_iUnion.2 ⟨⟨j.val, hsubJ m j.property⟩, hxm⟩⟩)
        · exact ((isCellularClosed_def.1 E'.isCellularClosed_I) k c hcE').trans
            (union_subset_union_right D (iUnion₂_mono fun m _ ↦ iUnion_subset fun j ↦
              subset_iUnion (fun q : J m ↦ openCell (C := C) m q.val) ⟨j.val, hsubJ m j.property⟩))
      · exact ((isCellularClosed_def.1 E'.isCellularClosed_I) k c hc).trans
          (union_subset_union_right D (iUnion₂_mono fun m _ ↦ iUnion_subset fun j ↦
            subset_iUnion (fun q : J m ↦ openCell (C := C) m q.val) ⟨j.val, hsubJ m j.property⟩))
    refine ⟨Subcomplex.ofIsCellularClosed hJ, ?_, by simp [J]⟩
    rw [Subcomplex.finite_iff]
    have : _root_.Finite (Σ k, E'.I k) := (Subcomplex.finite_iff E').1 hE'fin
    refine Finite.of_surjective
      (fun o : Option (Σ k, E'.I k) ↦ match o with
        | none => ⟨n, ⟨i, by simp [J]⟩⟩
        | some p => ⟨p.1, ⟨p.2.val, hsubJ p.1 p.2.property⟩⟩) fun ⟨k, ⟨c, hc⟩⟩ ↦ ?_
    simp only [Subcomplex.ofIsCellularClosed_I, J] at hc
    split_ifs at hc with hk
    · subst hk; rcases hc with rfl | hcE'; exacts [⟨none, rfl⟩, ⟨some ⟨k, ⟨c, hcE'⟩⟩, rfl⟩]
    · exact ⟨some ⟨k, ⟨c, hc⟩⟩, rfl⟩

/-- The generated subcomplex hull of any closed cell is relatively finite. -/
@[alias_in CWComplex.Subcomplex]
theorem Subcomplex.finite_closure_closedCell (n : ℕ) (i : cell C n) :
    Finite (Subcomplex.closure C (closedCell (C := C) n i) : Set X) := by
  obtain ⟨E, hEfin, hiE⟩ := exists_finite_subcomplex_closedCell (C := C) n i
  have : Finite (E : Set X) := hEfin
  exact Subcomplex.finite_of_le (E := E)
    (Subcomplex.closure_le_iff.2 (inter_subset_left.trans (E.closedCell_subset_of_mem hiE)))

/-- **Hatcher's finite subcomplex theorem (closure form)**: for every compact subset `K ⊆ X`, the
generated subcomplex hull `Subcomplex.closure C K` is relatively finite over `D`. -/
@[alias_in CWComplex.Subcomplex]
theorem Subcomplex.finite_closure_of_isCompact {K : Set X} (hK : IsCompact K) :
    Finite (Subcomplex.closure C K : Set X) := by
  let A : Set (Σ n, cell C n) := {a | (K ∩ openCell (C := C) a.1 a.2).Nonempty}
  have : _root_.Finite A :=
    (TauCeti.finite_setOf_nonempty_inter_openCell_of_isCompact (C := C) hK).to_subtype
  let F : A → Subcomplex C := fun a ↦ Subcomplex.closure C (closedCell (C := C) a.val.1 a.val.2)
  have (a : A) : Finite (F a : Set X) := Subcomplex.finite_closure_closedCell a.val.1 a.val.2
  refine Subcomplex.finite_of_le (E := ⨆ a : A, F a) (Subcomplex.closure_le_iff.2 ?_)
  rintro x ⟨hxK, hxC⟩
  rcases union_iUnion_openCell_eq_complex (C := C) ▸ hxC with hxD | hxopen
  · exact (⨆ a : A, F a).base_subset hxD
  · obtain ⟨n, i, hxi⟩ := mem_iUnion₂.1 hxopen
    exact (le_iSup F ⟨⟨n, i⟩, ⟨x, hxK, hxi⟩⟩)
      (Subcomplex.subset_closure (closedCell_subset_complex n i)
        (openCell_subset_closedCell n i hxi))

/-- **Hatcher's finite subcomplex theorem**: every compact subset `K ⊆ C` of a relative CW complex
in a Hausdorff space is contained in a relatively finite subcomplex. -/
@[alias_in CWComplex]
theorem exists_finite_subcomplex_of_isCompact {K : Set X} (hK : IsCompact K) (hKC : K ⊆ C) :
    ∃ E : Subcomplex C, Finite (E : Set X) ∧ K ⊆ E :=
  ⟨Subcomplex.closure C K, Subcomplex.finite_closure_of_isCompact hK, Subcomplex.subset_closure hKC⟩

end FiniteAbsorption

section CompactnessCriterion

variable {X : Type*} [TopologicalSpace X] {C D : Set X} [RelCWComplex C D]

/-- In a Hausdorff ambient space, every compact relative CW complex `(C, D)` has only finitely many
relative cells over `D` (without any compactness assumption on `D`). -/
@[alias_in CWComplex]
theorem finite_of_isCompact [T2Space X] (hC : IsCompact C) : Finite C := by
  have hfin : Finite (Subcomplex.closure C C : Set X) := Subcomplex.finite_closure_of_isCompact hC
  rw [Subcomplex.closure_self] at hfin
  have : _root_.Finite (Σ n, (⊤ : Subcomplex C).I n) := (Subcomplex.finite_iff ⊤).1 hfin
  refine finite_of_finite_cells (Finite.of_injective
    (fun p : Σ n, cell C n ↦ (⟨p.1, ⟨p.2, mem_univ p.2⟩⟩ : Σ n, (⊤ : Subcomplex C).I n))
    fun ⟨_, _⟩ ⟨_, _⟩ hp ↦ ?_)
  obtain ⟨rfl, hp'⟩ := Sigma.mk.inj_iff.1 hp
  exact Sigma.ext rfl (heq_of_eq (congrArg Subtype.val (eq_of_heq hp')))

/-- When the base `D` is compact in a Hausdorff space `X`, the relative CW complex `C` is compact
if and only if `(C, D)` is relatively finite. -/
theorem isCompact_iff_finite_of_isCompact_base [T2Space X] (hD : IsCompact D) :
    IsCompact C ↔ Finite C :=
  ⟨finite_of_isCompact, fun h ↦ let _ := h; isCompact_of_finite hD⟩

end CompactnessCriterion

end RelCWComplex

namespace CWComplex

section CompactnessCriterion

variable {X : Type*} [TopologicalSpace X] {C : Set X} [CWComplex C]

/-- An absolute CW complex in a Hausdorff space is compact if and only if it is cellularly
finite. -/
@[simp, grind =]
theorem isCompact_iff_finite [T2Space X] : IsCompact C ↔ Finite C :=
  RelCWComplex.isCompact_iff_finite_of_isCompact_base isCompact_empty

/-- Subtype form of the compactness criterion: for an absolute CW complex `C` in a Hausdorff space,
`CompactSpace C` holds if and only if `CWComplex.Finite C` holds. -/
theorem compactSpace_iff_finite [T2Space X] : CompactSpace C ↔ Finite C := by
  rw [← isCompact_iff_compactSpace, isCompact_iff_finite]

end CompactnessCriterion

/-! ### 4. Domain-Authentic Non-Vacuity Witnesses -/

section Witnesses

/-- On the nontrivial discrete CW complex `univ : Set ℤ`, neither compactness nor cellular
finiteness holds. -/
theorem int_univ_not_finite_and_not_isCompact :
    Nontrivial ℤ ∧ ¬ Finite (univ : Set ℤ) ∧ ¬ IsCompact (univ : Set ℤ) := by
  have hncpt : ¬ IsCompact (univ : Set ℤ) := fun hc ↦ infinite_univ (hc.finite IsDiscrete.univ)
  exact ⟨inferInstance, fun hf ↦ hncpt (let _ := hf; isCompact_of_finite), hncpt⟩

/-- On `univ : Set ℤ`, the nontrivial two-point subset `{0, 1}` generates a finite, compact
subcomplex containing `{0, 1}`. -/
theorem int_closure_pair_finite_and_isCompact :
    ({0, 1} : Set ℤ).Nontrivial ∧
      Finite (Subcomplex.closure (univ : Set ℤ) ({0, 1} : Set ℤ) : Set ℤ) ∧
      IsCompact (Subcomplex.closure (univ : Set ℤ) ({0, 1} : Set ℤ) : Set ℤ) ∧
      ({0, 1} : Set ℤ) ⊆ Subcomplex.closure (univ : Set ℤ) ({0, 1} : Set ℤ) := by
  have hcpt : IsCompact ({0, 1} : Set ℤ) := (finite_singleton 1 |>.insert 0).isCompact
  have hfin := Subcomplex.finite_closure_of_isCompact (C := (univ : Set ℤ)) hcpt
  exact ⟨⟨0, by simp, 1, by simp, zero_ne_one⟩, hfin, isCompact_iff_finite.2 hfin,
    Subcomplex.subset_closure (subset_univ _)⟩

/-- Positive strict witness on the nontrivial unit circle
`S¹ = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1` equipped with `TauCeti.sphereCWComplex`:
`S¹` is nontrivial and its `0`-skeleton cell family is cellularly closed while being neither empty
nor full. -/
theorem exists_nontrivial_isCellularClosed_unitCircle :
    let h2 : Fintype.card (Fin 2) = 1 + 1 := rfl
    let _ : CWComplex (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      TauCeti.sphereCWComplex h2
    Nontrivial (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      ∃ I : ∀ n, Set (cell (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) n),
        I ≠ (fun _ ↦ ∅) ∧ I ≠ (fun _ ↦ univ) ∧
          IsCellularClosed (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) I := by
  intro h2
  let _ : CWComplex (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    TauCeti.sphereCWComplex h2
  let S1 : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere 0 1
  refine ⟨?_, (skeletonLT S1 1).I, ?_, ?_, (skeletonLT S1 1).isCellularClosed_I⟩
  · let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    refine ⟨⟨e₀, by simpa using he₀⟩, ⟨-e₀, by simpa using he₀⟩, fun h ↦ ?_⟩
    have hval : (e₀ : Fin 2 → ℝ) 0 = ((-e₀ : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ) 0 :=
      congrArg (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ (p.val : Fin 2 → ℝ) 0) h
    simp [e₀] at hval
    norm_num at hval
  · intro hemp
    have hcard0 : Nat.card (cell S1 0) = 1 := by
      simpa using TauCeti.nat_card_cell_sphereCWComplex h2 0
    obtain ⟨c₀⟩ : Nonempty (cell S1 0) :=
      let _ : _root_.Finite (cell S1 0) := (TauCeti.finite_sphereCWComplex h2).finite_cell 0
      (Nat.card_pos_iff.1 (by omega)).1
    have hmem : c₀ ∈ (skeletonLT S1 1).I 0 := by simp [RelCWComplex.skeletonLT_I]
    rw [hemp] at hmem
    exact hmem
  · intro huniv
    have hcard1 : Nat.card (cell S1 1) = 1 := by
      simpa using TauCeti.nat_card_cell_sphereCWComplex h2 1
    obtain ⟨c₁⟩ : Nonempty (cell S1 1) :=
      let _ : _root_.Finite (cell S1 1) := (TauCeti.finite_sphereCWComplex h2).finite_cell 1
      (Nat.card_pos_iff.1 (by omega)).1
    have hnotmem : c₁ ∉ (skeletonLT S1 1).I 1 := by simp [RelCWComplex.skeletonLT_I]
    rw [huniv] at hnotmem
    exact hnotmem (mem_univ c₁)

/-- Negative witness on the unit circle `S¹` equipped with `TauCeti.sphereCWComplex`: selecting the
`1`-cell without selecting the `0`-cell violates `IsCellularClosed`. -/
theorem exists_not_isCellularClosed_unitCircle :
    let h2 : Fintype.card (Fin 2) = 1 + 1 := rfl
    let _ : CWComplex (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      TauCeti.sphereCWComplex h2
    ∃ I : ∀ n, Set (cell (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) n),
      (I 0 = ∅ ∧ (I 1).Nonempty) ∧
        ¬ IsCellularClosed (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) I := by
  intro h2
  let _ : CWComplex (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    TauCeti.sphereCWComplex h2
  let S1 : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere 0 1
  have hcard1 : Nat.card (cell S1 1) = 1 := by
    simpa using TauCeti.nat_card_cell_sphereCWComplex h2 1
  obtain ⟨e₁⟩ : Nonempty (cell S1 1) :=
    let _ : _root_.Finite (cell S1 1) := (TauCeti.finite_sphereCWComplex h2).finite_cell 1
    (Nat.card_pos_iff.1 (by omega)).1
  let I : ∀ n, Set (cell S1 n) := fun n ↦ if n = 1 then univ else ∅
  refine ⟨I, ⟨rfl, ⟨e₁, by simp [I]⟩⟩, fun hI ↦ ?_⟩
  have hsub := (isCellularClosed_iff.1 hI) 1 e₁ (by simp [I])
  have hempty : (⋃ (m < 1) (j ∈ I m), openCell (C := S1) m j) = ∅ := by
    ext x
    simp only [mem_iUnion, mem_empty_iff_false, iff_false, not_exists]
    intro m hm j hj _
    obtain rfl : m = 0 := Nat.lt_one_iff.1 hm
    exact hj
  rw [hempty] at hsub
  obtain ⟨y, hy⟩ := RelCWComplex.nonempty_cellFrontier (C := S1) (by decide : (1 : ℕ) ≠ 0) e₁
  exact hsub hy

end Witnesses

end CWComplex

end Topology
