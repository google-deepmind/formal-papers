module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.CWComplex.Classical.Subcomplex
public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
public import TauCeti.Topology.CWComplex.Classical.Image
public import TauCeti.Topology.CWComplex.Classical.OpenCells
public import TauCeti.Topology.CWComplex.Classical.Sphere.Basic

import Mathlib.Geometry.Manifold.Instances.Sphere
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Regular CW Complexes, Face Posets, Cell-Closure Decomposition, and Radial Coning

Theory of regular CW complexes, cell-closure (face) posets, the cell-closure property, and radial
coning / ball-from-sphere gluing on Mathlib's `Topology.RelCWComplex` and `Topology.CWComplex`:

1. **Regularity (`RelCWComplex.IsRegular`, `CWComplex.IsRegular`)**:
   Characteristic maps restrict to topological embeddings on `closedBall (0 : Fin n → ℝ) 1`.
   Includes `disjoint_openCell_cellFrontier`, four-way Hausdorff TFAE (`isRegular_tfae`), sup-norm
   and Euclidean characteristic/frontier homeomorphisms, and stability under subcomplexes, closed
   embeddings, and discrete CW complexes.
2. **Face Poset (`RelCWComplex.FacePoset`)**:
   Unconditional `PartialOrder` ordered by closed-cell inclusion, strict dimension grading,
   well-foundedness, injective `closedCell`, finite principal ideals `finite_Iic`, Hausdorff
   open-cell/frontier characterizations, and downward-closed subcomplex embeddings.
3. **Cell-Closure Property & Lundell–Weingram Theorem (`HasCellClosureProperty`)**:
   Four-way Hausdorff TFAE (`CWComplex.hasCellClosureProperty_tfae`) and a direct proof under
   standard Lean axioms via invariance of domain and dimension
   (`CWComplex.IsRegular.instHasCellClosureProperty`).
4. **Radial Coning & Ball-from-Sphere Gluing**:
   `radialConeHomeomorphBetween`, `extendSphereHomeomorphToClosedBall`,
   `homeomorphClosedBallOfBijectiveOnBallAndSphere`, and `homeomorphClosedBallOfQuotientCone`.
5. **Domain-Authentic `[Nontrivial]` Witnesses**:
   Regular `[0, 1]` (`unitIntervalCWComplex`, `isRegular_unitInterval`), non-regular `S^{n+1}`
   (`hasCellClosureProperty_sphereCWComplex_not_isRegular`), and a finite 2-complex failing
   `HasCellClosureProperty` (`exists_nontrivial_not_hasCellClosureProperty`).

## References

* Huanchen Bao, Xuhua He, *Product structure and regularity theorem for totally nonnegative flag
  varieties*, arXiv:2203.02137 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Function Metric Set

namespace Topology

/-! ### 1. Regularity of Relative and Absolute CW Complexes -/

namespace RelCWComplex

/-- A relative CW complex `(C, D)` in `X` is *regular* if for every dimension `n` and every
`n`-cell `i`, the restriction of `map n i` to `closedBall (0 : Fin n → ℝ) 1` is a topological
embedding into `X`. -/
class IsRegular {X : Type*} [TopologicalSpace X] (C : Set X) {D : Set X}
    [RelCWComplex C D] : Prop where
  /-- Every characteristic map restricts to a topological embedding on the closed unit ball. -/
  isEmbedding_restrict_map :
    ∀ (n : ℕ) (i : cell C n), IsEmbedding ((closedBall (0 : Fin n → ℝ) 1).domRestrict (map n i))

/-- Definitional characterization of `Topology.RelCWComplex.IsRegular`. -/
theorem isRegular_def {X : Type*} [TopologicalSpace X] (C : Set X) {D : Set X}
    [RelCWComplex C D] :
    RelCWComplex.IsRegular C ↔
      ∀ (n : ℕ) (i : cell C n),
        IsEmbedding ((closedBall (0 : Fin n → ℝ) 1).domRestrict (map n i)) :=
  ⟨fun h ↦ h.isEmbedding_restrict_map, fun h ↦ ⟨h⟩⟩

section RegularBasic
variable {X : Type*} [TopologicalSpace X] {C D : Set X} [RelCWComplex C D]

/-- In any relative CW complex, every open `n`-cell is disjoint from its own cell frontier. -/
@[alias_in CWComplex] theorem disjoint_openCell_cellFrontier (n : ℕ) (i : cell C n) :
    Disjoint (openCell (C := C) n i) (cellFrontier (C := C) n i) := by
  obtain ⟨I, hI⟩ := cellFrontier_subset_finite_openCell (C := C) n i
  refine Disjoint.mono_right hI (disjoint_union_right.mpr ⟨disjointBase n i, ?_⟩)
  simp only [disjoint_iUnion_right]
  exact fun m hm _ _ ↦ disjoint_openCell_of_ne fun h ↦ hm.ne (Sigma.mk.inj_iff.mp h).1.symm
/-- Removing the open cell from a closed cell leaves precisely the cell frontier. -/
@[simp, grind =, alias_in CWComplex] theorem closedCell_diff_openCell (n : ℕ) (i : cell C n) :
    closedCell (C := C) n i \ openCell (C := C) n i = cellFrontier (C := C) n i := by
  rw [← cellFrontier_union_openCell_eq_closedCell, union_sdiff_right,
    (disjoint_openCell_cellFrontier n i).symm.sdiff_eq_left]
/-- Removing the cell frontier from a closed cell leaves precisely the open cell. -/
@[simp, grind =, alias_in CWComplex] theorem closedCell_diff_cellFrontier (n : ℕ) (i : cell C n) :
    closedCell (C := C) n i \ cellFrontier (C := C) n i = openCell (C := C) n i := by
  rw [← cellFrontier_union_openCell_eq_closedCell, union_sdiff_left,
    (disjoint_openCell_cellFrontier n i).sdiff_eq_left]

/-- In a regular relative CW complex, every characteristic map is injective on `closedBall 0 1`. -/
theorem injOn_map_closedBall [RelCWComplex.IsRegular C] (n : ℕ) (i : cell C n) :
    InjOn (map (C := C) n i) (closedBall (0 : Fin n → ℝ) 1) :=
  injOn_iff_injective.mpr (RelCWComplex.IsRegular.isEmbedding_restrict_map (C := C) n i).injective
/-- In a regular relative CW complex, every characteristic map is injective on `sphere 0 1`. -/
theorem injOn_map_sphere [RelCWComplex.IsRegular C] (n : ℕ) (i : cell C n) :
    InjOn (map (C := C) n i) (sphere (0 : Fin n → ℝ) 1) :=
  (injOn_map_closedBall n i).mono sphere_subset_closedBall
/-- In a regular relative CW complex, every attaching map is a topological embedding. -/
theorem isEmbedding_restrict_map_sphere [RelCWComplex.IsRegular C] (n : ℕ) (i : cell C n) :
    IsEmbedding ((sphere (0 : Fin n → ℝ) 1).domRestrict (map (C := C) n i)) :=
  (RelCWComplex.IsRegular.isEmbedding_restrict_map (C := C) n i).comp
    (IsEmbedding.inclusion sphere_subset_closedBall)

/-- A characteristic map is injective on `closedBall 0 1` iff it is injective on `sphere 0 1`. -/
theorem injOn_map_closedBall_iff_injOn_sphere (n : ℕ) (i : cell C n) :
    InjOn (map (C := C) n i) (closedBall (0 : Fin n → ℝ) 1) ↔
      InjOn (map (C := C) n i) (sphere (0 : Fin n → ℝ) 1) := by
  refine ⟨fun h ↦ h.mono sphere_subset_closedBall, fun hs x hx y hy hxy ↦ ?_⟩
  rw [← sphere_union_ball] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hs hx hy hxy
  · exact ((disjoint_openCell_cellFrontier (C := C) n i).notMem_of_mem_left
      ⟨y, hy, rfl⟩ ⟨x, hx, hxy⟩).elim
  · exact ((disjoint_openCell_cellFrontier (C := C) n i).notMem_of_mem_left
      ⟨x, hx, rfl⟩ ⟨y, hy, hxy.symm⟩).elim
  · exact (map (C := C) n i).injOn (by rwa [source_eq]) (by rwa [source_eq]) hxy

/-- In a Hausdorff space, every characteristic map of a regular CW complex is a closed embedding. -/
theorem isClosedEmbedding_restrict_map [T2Space X] [RelCWComplex.IsRegular C]
    (n : ℕ) (i : cell C n) :
    IsClosedEmbedding ((closedBall (0 : Fin n → ℝ) 1).domRestrict (map (C := C) n i)) := by
  have : CompactSpace (closedBall (0 : Fin n → ℝ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  exact (continuousOn_iff_continuous_domRestrict.mp (continuousOn n i)).isClosedEmbedding
    (injOn_iff_injective.mp (injOn_map_closedBall n i))
/-- In a Hausdorff space, every attaching map of a regular CW complex is a closed embedding. -/
theorem isClosedEmbedding_restrict_map_sphere [T2Space X] [RelCWComplex.IsRegular C]
    (n : ℕ) (i : cell C n) :
    IsClosedEmbedding ((sphere (0 : Fin n → ℝ) 1).domRestrict (map (C := C) n i)) := by
  have : CompactSpace (sphere (0 : Fin n → ℝ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact (continuousOn_iff_continuous_domRestrict.mp
    ((continuousOn n i).mono sphere_subset_closedBall)).isClosedEmbedding
    (injOn_iff_injective.mp (injOn_map_sphere n i))

end RegularBasic

section RegularCriteria
variable {X : Type*} [TopologicalSpace X] (C : Set X) {D : Set X} [RelCWComplex C D] [T2Space X]

/-- **Compact-to-Hausdorff regularity criterion**: in a Hausdorff space, a relative CW complex is
regular iff every characteristic map is injective on `closedBall 0 1`. -/
@[simp, grind =] theorem isRegular_iff_injOn :
    RelCWComplex.IsRegular C ↔
      ∀ (n : ℕ) (i : cell C n), InjOn (map (C := C) n i) (closedBall 0 1) := by
  refine ⟨fun h n i ↦ @injOn_map_closedBall _ _ _ _ _ h n i, fun hinj ↦ ⟨fun n i ↦ ?_⟩⟩
  have : CompactSpace (closedBall (0 : Fin n → ℝ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  exact ((continuousOn_iff_continuous_domRestrict.mp (continuousOn n i)).isClosedEmbedding
    (injOn_iff_injective.mp (hinj n i))).isEmbedding

/-- **Boundary-injectivity regularity criterion**: in a Hausdorff space, a relative CW complex is
regular iff every attaching map is injective on `sphere 0 1`. -/
theorem isRegular_iff_injOn_sphere :
    RelCWComplex.IsRegular C ↔
      ∀ (n : ℕ) (i : cell C n), InjOn (map (C := C) n i) (sphere 0 1) := by
  rw [isRegular_iff_injOn]
  exact forall₂_congr fun n i ↦ injOn_map_closedBall_iff_injOn_sphere n i

/-- **Four-way equivalence for regularity** in a Hausdorff ambient space. -/
theorem isRegular_tfae :
    List.TFAE
      [ RelCWComplex.IsRegular C,
        ∀ (n : ℕ) (i : cell C n),
          IsClosedEmbedding ((closedBall (0 : Fin n → ℝ) 1).domRestrict (map (C := C) n i)),
        ∀ (n : ℕ) (i : cell C n), InjOn (map (C := C) n i) (closedBall (0 : Fin n → ℝ) 1),
        ∀ (n : ℕ) (i : cell C n), InjOn (map (C := C) n i) (sphere (0 : Fin n → ℝ) 1) ] := by
  tfae_have 1 → 2 := fun h n i ↦ @isClosedEmbedding_restrict_map _ _ _ _ _ _ h n i
  tfae_have 2 → 3 := fun h n i ↦ injOn_iff_injective.mpr (h n i).injective
  tfae_have 3 → 4 := fun h n i ↦ (h n i).mono sphere_subset_closedBall
  tfae_have 4 → 1 := (isRegular_iff_injOn_sphere C).mpr
  tfae_finish

end RegularCriteria

section Homeomorphisms

/-- Radial homeomorphism between Euclidean and sup-norm closed unit balls in `ℝⁿ`. -/
def euclideanClosedBallHomeomorphClosedBall (n : ℕ) :
    closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ closedBall (0 : Fin n → ℝ) 1 :=
  (EuclideanSpace.equiv (Fin n) ℝ).unitBallHomeomorph.subtype fun _ ↦ by
    simp only [mem_closedBall_zero_iff]
    exact (EuclideanSpace.equiv (Fin n) ℝ).norm_unitBallHomeomorph_le_one_iff.symm
/-- Radial homeomorphism between Euclidean and sup-norm open unit balls in `ℝⁿ`. -/
def euclideanBallHomeomorphBall (n : ℕ) :
    ball (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ ball (0 : Fin n → ℝ) 1 :=
  (EuclideanSpace.equiv (Fin n) ℝ).unitBallHomeomorph.subtype fun _ ↦ by
    simp only [mem_ball_zero_iff]
    exact (EuclideanSpace.equiv (Fin n) ℝ).norm_unitBallHomeomorph_lt_one_iff.symm
/-- Radial homeomorphism between Euclidean and sup-norm unit spheres in `ℝⁿ`. -/
def euclideanSphereHomeomorphSphere (n : ℕ) :
    sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ sphere (0 : Fin n → ℝ) 1 :=
  (EuclideanSpace.equiv (Fin n) ℝ).unitBallHomeomorph.subtype fun _ ↦ by
    simp only [mem_sphere_zero_iff_norm]
    exact (EuclideanSpace.equiv (Fin n) ℝ).norm_unitBallHomeomorph_eq_one_iff.symm

@[simp, grind =] theorem coe_euclideanClosedBallHomeomorphClosedBall_apply (n : ℕ)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (euclideanClosedBallHomeomorphClosedBall n x : Fin n → ℝ) =
      (EuclideanSpace.equiv (Fin n) ℝ).unitBallHomeomorph x.val := by rfl
@[simp, grind =] theorem coe_euclideanBallHomeomorphBall_apply (n : ℕ)
    (x : ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (euclideanBallHomeomorphBall n x : Fin n → ℝ) =
      (EuclideanSpace.equiv (Fin n) ℝ).unitBallHomeomorph x.val := by rfl
@[simp, grind =] theorem coe_euclideanSphereHomeomorphSphere_apply (n : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (euclideanSphereHomeomorphSphere n x : Fin n → ℝ) =
      (EuclideanSpace.equiv (Fin n) ℝ).unitBallHomeomorph x.val := by rfl

variable {X : Type*} [TopologicalSpace X] {C D : Set X} [RelCWComplex C D]

/-- In any relative CW complex, `ball (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ openCell n i`. -/
def openCellHomeomorphEuclidean (n : ℕ) (i : cell C n) :
    ball (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ openCell (C := C) n i :=
  (euclideanBallHomeomorphBall n).trans (TauCeti.openCellHomeomorph n i)
@[simp, grind =] theorem coe_openCellHomeomorphEuclidean_apply (n : ℕ) (i : cell C n)
    (x : ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (openCellHomeomorphEuclidean (C := C) n i x : X) =
      map (C := C) n i (euclideanBallHomeomorphBall n x) :=
  TauCeti.openCellHomeomorph_apply n i (euclideanBallHomeomorphBall n x)

variable [RelCWComplex.IsRegular C]

/-- Characteristic homeomorphism `closedBall (0 : Fin n → ℝ) 1 ≃ₜ closedCell n i`. -/
def closedCellHomeomorph (n : ℕ) (i : cell C n) :
    closedBall (0 : Fin n → ℝ) 1 ≃ₜ closedCell (C := C) n i :=
  (RelCWComplex.IsRegular.isEmbedding_restrict_map (C := C) n i).toHomeomorph.trans
    (Homeomorph.setCongr (by rw [Set.range_domRestrict]; rfl))
@[simp, grind =] theorem coe_closedCellHomeomorph_apply (n : ℕ) (i : cell C n)
    (y : closedBall (0 : Fin n → ℝ) 1) :
    (closedCellHomeomorph (C := C) n i y : X) = map (C := C) n i y := by rfl
@[simp] theorem map_closedCellHomeomorph_symm (n : ℕ) (i : cell C n)
    (x : closedCell (C := C) n i) :
    map (C := C) n i ((closedCellHomeomorph (C := C) n i).symm x) = x :=
  congrArg Subtype.val ((closedCellHomeomorph (C := C) n i).apply_symm_apply x)
@[simp] theorem closedCellHomeomorph_symm_apply_map (n : ℕ) (i : cell C n)
    (y : closedBall (0 : Fin n → ℝ) 1) :
    (closedCellHomeomorph (C := C) n i).symm ⟨map n i y, ⟨y.val, y.property, rfl⟩⟩ = y :=
  (closedCellHomeomorph (C := C) n i).symm_apply_apply y
@[grind =] theorem closedCellHomeomorph_mem_openCell_iff (n : ℕ) (i : cell C n)
    (y : closedBall (0 : Fin n → ℝ) 1) :
    (closedCellHomeomorph (C := C) n i y : X) ∈ openCell (C := C) n i ↔
      (y : Fin n → ℝ) ∈ ball 0 1 :=
  ⟨fun ⟨_, hz, hzy⟩ ↦ injOn_map_closedBall n i (ball_subset_closedBall hz) y.property hzy ▸ hz,
    fun hy ↦ ⟨y.val, hy, rfl⟩⟩
@[grind =] theorem closedCellHomeomorph_mem_cellFrontier_iff (n : ℕ) (i : cell C n)
    (y : closedBall (0 : Fin n → ℝ) 1) :
    (closedCellHomeomorph (C := C) n i y : X) ∈ cellFrontier (C := C) n i ↔
      (y : Fin n → ℝ) ∈ sphere 0 1 :=
  ⟨fun ⟨_, hz, hzy⟩ ↦ injOn_map_closedBall n i (sphere_subset_closedBall hz) y.property hzy ▸ hz,
    fun hy ↦ ⟨y.val, hy, rfl⟩⟩

/-- On `ball 0 1`, `closedCellHomeomorph` agrees with `TauCeti.openCellHomeomorph`. -/
theorem closedCellHomeomorph_eq_openCellHomeomorph (n : ℕ) (i : cell C n)
    (y : ball (0 : Fin n → ℝ) 1) :
    (closedCellHomeomorph (C := C) n i ⟨y.val, ball_subset_closedBall y.property⟩ : X) =
      TauCeti.openCellHomeomorph n i y :=
  (TauCeti.openCellHomeomorph_apply n i y).symm

/-- Attaching homeomorphism `sphere (0 : Fin n → ℝ) 1 ≃ₜ cellFrontier n i` of a regular cell. -/
def cellFrontierHomeomorph (n : ℕ) (i : cell C n) :
    sphere (0 : Fin n → ℝ) 1 ≃ₜ cellFrontier (C := C) n i :=
  (isEmbedding_restrict_map_sphere (C := C) n i).toHomeomorph.trans
    (Homeomorph.setCongr (by rw [Set.range_domRestrict]; rfl))
@[simp, grind =] theorem coe_cellFrontierHomeomorph_apply (n : ℕ) (i : cell C n)
    (y : sphere (0 : Fin n → ℝ) 1) :
    (cellFrontierHomeomorph (C := C) n i y : X) = map (C := C) n i y := by rfl
@[simp] theorem map_cellFrontierHomeomorph_symm (n : ℕ) (i : cell C n)
    (x : cellFrontier (C := C) n i) :
    map (C := C) n i ((cellFrontierHomeomorph (C := C) n i).symm x) = x :=
  congrArg Subtype.val ((cellFrontierHomeomorph (C := C) n i).apply_symm_apply x)

/-- On `sphere 0 1`, `closedCellHomeomorph` agrees with `cellFrontierHomeomorph`. -/
theorem closedCellHomeomorph_eq_cellFrontierHomeomorph (n : ℕ) (i : cell C n)
    (y : sphere (0 : Fin n → ℝ) 1) :
    (closedCellHomeomorph (C := C) n i ⟨y.val, sphere_subset_closedBall y.property⟩ : X) =
      cellFrontierHomeomorph (C := C) n i y := by rfl

/-- Euclidean closed-ball homeomorphism onto `closedCell n i`, sending `ball 0 1` to `openCell n i`
and `sphere 0 1` to `cellFrontier n i`. -/
def closedCellHomeomorphEuclidean (n : ℕ) (i : cell C n) :
    closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ closedCell (C := C) n i :=
  (euclideanClosedBallHomeomorphClosedBall n).trans (closedCellHomeomorph n i)
@[simp, grind =] theorem coe_closedCellHomeomorphEuclidean_apply (n : ℕ) (i : cell C n)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (closedCellHomeomorphEuclidean (C := C) n i x : X) =
      map (C := C) n i (euclideanClosedBallHomeomorphClosedBall n x) := by rfl
@[grind =] theorem closedCellHomeomorphEuclidean_mem_openCell_iff (n : ℕ) (i : cell C n)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (closedCellHomeomorphEuclidean (C := C) n i x : X) ∈ openCell (C := C) n i ↔
      (x : EuclideanSpace ℝ (Fin n)) ∈ ball 0 1 := by
  rw [closedCellHomeomorphEuclidean, Homeomorph.trans_apply, closedCellHomeomorph_mem_openCell_iff,
    coe_euclideanClosedBallHomeomorphClosedBall_apply, mem_ball_zero_iff, mem_ball_zero_iff]
  exact (EuclideanSpace.equiv (Fin n) ℝ).norm_unitBallHomeomorph_lt_one_iff
@[grind =] theorem closedCellHomeomorphEuclidean_mem_cellFrontier_iff (n : ℕ) (i : cell C n)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (closedCellHomeomorphEuclidean (C := C) n i x : X) ∈ cellFrontier (C := C) n i ↔
      (x : EuclideanSpace ℝ (Fin n)) ∈ sphere 0 1 := by
  rw [closedCellHomeomorphEuclidean, Homeomorph.trans_apply,
    closedCellHomeomorph_mem_cellFrontier_iff, coe_euclideanClosedBallHomeomorphClosedBall_apply,
    mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm]
  exact (EuclideanSpace.equiv (Fin n) ℝ).norm_unitBallHomeomorph_eq_one_iff

/-- Euclidean unit-sphere homeomorphism onto `cellFrontier n i`. -/
def cellFrontierHomeomorphEuclidean (n : ℕ) (i : cell C n) :
    sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ cellFrontier (C := C) n i :=
  (euclideanSphereHomeomorphSphere n).trans (cellFrontierHomeomorph n i)
@[simp, grind =] theorem coe_cellFrontierHomeomorphEuclidean_apply (n : ℕ) (i : cell C n)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (cellFrontierHomeomorphEuclidean (C := C) n i x : X) =
      map (C := C) n i (euclideanSphereHomeomorphSphere n x) := by rfl

end Homeomorphisms

/-- Every subcomplex of a regular relative CW complex in a Hausdorff space is again regular. -/
instance Subcomplex.instIsRegular {X : Type*} [TopologicalSpace X] [T2Space X] {C D : Set X}
    [RelCWComplex C D] [RelCWComplex.IsRegular C] (E : Subcomplex C) :
    RelCWComplex.IsRegular (E : Set X) where
  isEmbedding_restrict_map n i := RelCWComplex.IsRegular.isEmbedding_restrict_map (C := C) n i.val

/-- Transporting a relative CW complex along a closed embedding preserves and reflects
regularity. -/
theorem isRegular_of_isClosedEmbedding_iff.{u} {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsClosedEmbedding f) {C D : Set X} [RelCWComplex C D]
    {C' D' : Set Y} (hC : f '' C = C') (hD : f '' D = D') :
    @RelCWComplex.IsRegular Y _ C' D' (hf.relCWComplex hC hD) ↔ RelCWComplex.IsRegular C := by
  let _ : RelCWComplex C' D' := hf.relCWComplex hC hD
  have hcomp (n : ℕ) (i : @cell Y _ C' D' (hf.relCWComplex hC hD) n) :
      (closedBall (0 : Fin n → ℝ) 1).domRestrict (@map Y _ C' D' (hf.relCWComplex hC hD) n i) =
        f ∘ (closedBall (0 : Fin n → ℝ) 1).domRestrict
          (map (C := C) n (hf.relCWComplexCellEquiv hC hD n i)) := by
    ext y; exact congrFun (hf.coe_map_relCWComplex hC hD n i) y.val
  refine ⟨fun h ↦ ⟨fun n i ↦ ?_⟩, fun h ↦ ⟨fun n i ↦ ?_⟩⟩
  · let i' := (hf.relCWComplexCellEquiv hC hD n).symm i
    have hemb := h.isEmbedding_restrict_map n i'
    rw [hcomp n i', Equiv.apply_symm_apply] at hemb
    exact IsEmbedding.of_comp (continuousOn_iff_continuous_domRestrict.mp (continuousOn n i))
      hf.continuous hemb
  · rw [hcomp n i]
    exact hf.isEmbedding.comp (h.isEmbedding_restrict_map n (hf.relCWComplexCellEquiv hC hD n i))

/-! ### 2. Face Poset (Cell-Closure Poset) -/

/-- The face poset (cell-closure poset) of a relative CW complex `(C, D)`, consisting of all
relative cells `(n, i)` ordered by closed-cell inclusion `e₁.closedCell ⊆ e₂.closedCell`. -/
@[ext]
structure FacePoset {X : Type*} [TopologicalSpace X] (C : Set X) {D : Set X}
    [RelCWComplex C D] where
  /-- The dimension of the cell. -/
  dim : ℕ
  /-- The cell index in dimension `dim`. -/
  index : cell C dim

namespace FacePoset

variable {X : Type*} [TopologicalSpace X] {C D : Set X} [RelCWComplex C D]

/-- Explicit equivalence between `FacePoset C` and `Σ n, cell C n`. -/
def toSigma : FacePoset C ≃ Σ n, cell C n where
  toFun e := ⟨e.dim, e.index⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
@[simp, grind =] theorem toSigma_apply (e : FacePoset C) : toSigma e = ⟨e.dim, e.index⟩ := by rfl
@[simp, grind =] theorem toSigma_symm_apply (p : Σ n, cell C n) : toSigma.symm p = ⟨p.1, p.2⟩ := by
  rfl

/-- The open cell of a face-poset element. -/
def openCell (e : FacePoset C) : Set X := RelCWComplex.openCell (C := C) e.dim e.index
/-- The closed cell of a face-poset element. -/
def closedCell (e : FacePoset C) : Set X := RelCWComplex.closedCell (C := C) e.dim e.index
/-- The cell frontier of a face-poset element. -/
def cellFrontier (e : FacePoset C) : Set X := RelCWComplex.cellFrontier (C := C) e.dim e.index

@[simp, grind =] theorem openCell_def (e : FacePoset C) :
    e.openCell = RelCWComplex.openCell (C := C) e.dim e.index := by rfl
@[simp, grind =] theorem closedCell_def (e : FacePoset C) :
    e.closedCell = RelCWComplex.closedCell (C := C) e.dim e.index := by rfl
@[simp, grind =] theorem cellFrontier_def (e : FacePoset C) :
    e.cellFrontier = RelCWComplex.cellFrontier (C := C) e.dim e.index := by rfl

/-- If `e₁.closedCell ⊆ e₂.closedCell` and `e₁ ≠ e₂`, then `e₁.dim < e₂.dim` unconditionally. -/
theorem dim_lt_of_closedCell_subset_of_ne {e₁ e₂ : FacePoset C}
    (hsub : e₁.closedCell ⊆ e₂.closedCell) (hne : e₁ ≠ e₂) : e₁.dim < e₂.dim := by
  by_contra hle; push Not at hle
  have hdisj : Disjoint e₂.closedCell e₁.openCell :=
    TauCeti.disjoint_closedCell_openCell_of_ne e₁.dim hle fun h ↦ hne (toSigma.injective h.symm)
  obtain ⟨x, hx⟩ := openCell_nonempty (C := C) e₁.dim e₁.index
  exact hdisj.notMem_of_mem_right hx (hsub (openCell_subset_closedCell e₁.dim e₁.index hx))

/-- The face poset of any relative CW complex is a `PartialOrder` under closed-cell inclusion. -/
instance instPartialOrder : PartialOrder (FacePoset C) where
  le e₁ e₂ := e₁.closedCell ⊆ e₂.closedCell
  le_refl _ := Subset.rfl
  le_trans _ _ _ := Subset.trans
  le_antisymm e₁ e₂ h₁₂ h₂₁ := by
    by_contra hne
    have := dim_lt_of_closedCell_subset_of_ne h₁₂ hne
    have := dim_lt_of_closedCell_subset_of_ne h₂₁ (Ne.symm hne); omega

@[simp, grind =] theorem le_iff {e₁ e₂ : FacePoset C} :
    e₁ ≤ e₂ ↔ e₁.closedCell ⊆ e₂.closedCell := Iff.rfl

/-- Distinct cells have distinct closed cells. -/
theorem closedCell_injective : Injective (closedCell (C := C)) := fun _ _ h ↦
  le_antisymm (le_iff.mpr h.subset) (le_iff.mpr h.symm.subset)

/-- Strict inequality in `FacePoset C` is strict inclusion of closed cells. -/
theorem lt_iff_ssubset {e₁ e₂ : FacePoset C} : e₁ < e₂ ↔ e₁.closedCell ⊂ e₂.closedCell := by
  rw [lt_iff_le_and_ne, ssubset_iff_subset_ne, le_iff, closedCell_injective.ne_iff]

/-- Distinct comparable cells have strictly ordered dimensions. -/
theorem dim_lt_of_lt {e₁ e₂ : FacePoset C} (h : e₁ < e₂) : e₁.dim < e₂.dim :=
  dim_lt_of_closedCell_subset_of_ne h.le h.ne

/-- Face-poset order implies dimension inequality. -/
theorem dim_le_of_le {e₁ e₂ : FacePoset C} (h : e₁ ≤ e₂) : e₁.dim ≤ e₂.dim :=
  (eq_or_ne e₁ e₂).elim (fun heq ↦ heq ▸ le_rfl) fun hne ↦
    (dim_lt_of_closedCell_subset_of_ne h hne).le

/-- Two comparable cells of the same dimension are equal. -/
theorem eq_of_le_of_dim_eq {e₁ e₂ : FacePoset C} (h : e₁ ≤ e₂) (hdim : e₁.dim = e₂.dim) :
    e₁ = e₂ := by_contra fun hne ↦ (dim_lt_of_closedCell_subset_of_ne h hne).ne hdim

/-- The strict face-poset order is well-founded. -/
theorem isWellFounded_lt : WellFounded ((· < ·) : FacePoset C → FacePoset C → Prop) :=
  Subrelation.wf (fun {_ _} h ↦ dim_lt_of_lt h) (InvImage.wf dim Nat.lt_wfRel.wf)

/-- In a Hausdorff space, `e₁ ≤ e₂` iff `e₁.openCell ⊆ e₂.closedCell`. -/
theorem le_iff_openCell_subset [T2Space X] {e₁ e₂ : FacePoset C} :
    e₁ ≤ e₂ ↔ e₁.openCell ⊆ e₂.closedCell := by
  refine ⟨fun h ↦ (openCell_subset_closedCell e₁.dim e₁.index).trans h, fun h ↦ ?_⟩
  rw [le_iff, closedCell_def, ← closure_openCell_eq_closedCell]
  exact isClosed_closedCell.closure_subset_iff.mpr h

/-- In a Hausdorff space, `e₁ < e₂` iff `e₁.openCell ⊆ e₂.cellFrontier`. -/
theorem lt_iff_openCell_subset_cellFrontier [T2Space X] {e₁ e₂ : FacePoset C} :
    e₁ < e₂ ↔ e₁.openCell ⊆ e₂.cellFrontier := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ?_⟩
  · have hxcl : x ∈ e₂.closedCell := h.le (openCell_subset_closedCell e₁.dim e₁.index hx)
    rw [closedCell_def, ← cellFrontier_union_openCell_eq_closedCell] at hxcl
    exact hxcl.resolve_right fun hxO ↦
      (disjoint_openCell_of_ne (fun heq ↦ h.ne (toSigma.injective heq))).notMem_of_mem_left hx hxO
  · refine lt_of_le_of_ne (le_iff_openCell_subset.mpr
      (h.trans (cellFrontier_subset_closedCell e₂.dim e₂.index))) fun heq ↦ ?_
    subst heq; obtain ⟨x, hx⟩ := openCell_nonempty (C := C) e₁.dim e₁.index
    exact (disjoint_openCell_cellFrontier (C := C) e₁.dim e₁.index).notMem_of_mem_left hx (h hx)

/-- In a Hausdorff space, `e₁ < e₂` iff `e₁.closedCell ⊆ e₂.cellFrontier`. -/
theorem lt_iff_closedCell_subset_cellFrontier [T2Space X] {e₁ e₂ : FacePoset C} :
    e₁ < e₂ ↔ e₁.closedCell ⊆ e₂.cellFrontier := by
  rw [lt_iff_openCell_subset_cellFrontier, closedCell_def, ← closure_openCell_eq_closedCell]
  exact ⟨fun h ↦ isClosed_cellFrontier.closure_subset_iff.mpr h, fun h ↦ subset_closure.trans h⟩

/-- Every principal lower ideal `Set.Iic e` in `FacePoset C` is finite. -/
theorem finite_Iic (e : FacePoset C) : (Set.Iic e).Finite := by
  obtain ⟨I, hI⟩ := cellFrontier_subset_finite_openCell (C := C) e.dim e.index
  have hSfin : ({e} ∪ ⋃ (m ∈ Finset.range e.dim) (j ∈ I m), {(⟨m, j⟩ : FacePoset C)}).Finite :=
    (finite_singleton e).union <| (Finset.finite_toSet _).biUnion fun _ _ ↦
      (Finset.finite_toSet _).biUnion fun _ _ ↦ finite_singleton _
  refine hSfin.subset fun e' he' ↦ (eq_or_ne e' e).elim (fun h ↦ Or.inl h) fun hne ↦ Or.inr ?_
  obtain ⟨x, hx⟩ := openCell_nonempty (C := C) e'.dim e'.index
  have hxcl : x ∈ e.closedCell := he' (openCell_subset_closedCell e'.dim e'.index hx)
  rw [closedCell_def, ← cellFrontier_union_openCell_eq_closedCell] at hxcl
  have hxF : x ∈ e.cellFrontier := hxcl.resolve_right fun hxO ↦
    (disjoint_openCell_of_ne (fun h ↦ hne (toSigma.injective h))).notMem_of_mem_left hx hxO
  have hxU := (hI hxF).resolve_left ((disjointBase e'.dim e'.index).notMem_of_mem_left hx)
  obtain ⟨m, hm, j, hj, hxj⟩ := by simpa [mem_iUnion] using hxU
  have heq : e' = ⟨m, j⟩ := toSigma.injective
    (eq_of_not_disjoint_openCell (not_disjoint_iff.mpr ⟨x, hx, hxj⟩))
  rw [heq]; exact mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr hm, mem_iUnion₂.mpr ⟨j, hj, rfl⟩⟩

/-- Every strict principal lower ideal `Set.Iio e` in `FacePoset C` is finite. -/
theorem finite_Iio (e : FacePoset C) : (Set.Iio e).Finite :=
  (finite_Iic e).subset Iio_subset_Iic_self

/-- Every closed interval `Set.Icc e₁ e₂` in `FacePoset C` is finite. -/
theorem finite_Icc (e₁ e₂ : FacePoset C) : (Set.Icc e₁ e₂).Finite :=
  (finite_Iic e₂).subset Icc_subset_Iic_self

end FacePoset

section SubcomplexFacePoset

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]

/-- Order embedding of a subcomplex's face poset into `FacePoset C`. -/
def Subcomplex.facePosetEmbedding (E : Subcomplex C) : FacePoset (E : Set X) ↪o FacePoset C where
  toFun e := ⟨e.dim, e.index.val⟩
  inj' e₁ e₂ h := by
    cases e₁; cases e₂; simp only [FacePoset.mk.injEq] at h
    obtain ⟨rfl, hi⟩ := h; exact congrArg _ (Subtype.ext (eq_of_heq hi))
  map_rel_iff' := Iff.rfl
@[simp, grind =] theorem Subcomplex.facePosetEmbedding_apply (E : Subcomplex C)
    (e : FacePoset (E : Set X)) : E.facePosetEmbedding e = ⟨e.dim, e.index.val⟩ := by rfl

/-- The image of a subcomplex's face poset in `FacePoset C` is downward-closed. -/
theorem Subcomplex.isLowerSet_range_facePosetEmbedding (E : Subcomplex C) :
    IsLowerSet (range E.facePosetEmbedding) := by
  rintro _ _ hle ⟨e, rfl⟩; rename_i e'
  have hsub : openCell (C := C) e'.dim e'.index ⊆ E :=
    ((openCell_subset_closedCell e'.dim e'.index).trans hle).trans
      (E.closedCell_subset_of_mem e.index.property)
  have hmem : e'.index ∈ E.I e'.dim := by_contra fun hnot ↦
    let ⟨x, hx⟩ := openCell_nonempty (C := C) e'.dim e'.index
    (E.disjoint_openCell_subcomplex_of_notMem hnot).notMem_of_mem_left hx (hsub hx)
  exact ⟨⟨e'.dim, ⟨e'.index, hmem⟩⟩, rfl⟩

end SubcomplexFacePoset

/-! ### 3. Cell-Closure Property and Lundell–Weingram Theorem -/

/-- A relative CW complex `(C, D)` has the *cell-closure property* if whenever an open cell meets
a closed cell, that entire open cell is contained in the closed cell. -/
class HasCellClosureProperty {X : Type*} [TopologicalSpace X] (C : Set X) {D : Set X}
    [RelCWComplex C D] : Prop where
  /-- Any open cell intersecting a closed cell is contained in that closed cell. -/
  openCell_subset_closedCell_of_nonempty_inter :
    ∀ {n m : ℕ} {i : cell C n} {j : cell C m},
      (openCell (C := C) n i ∩ closedCell (C := C) m j).Nonempty →
      openCell (C := C) n i ⊆ closedCell (C := C) m j

section CellClosureBasic
variable {X : Type*} [TopologicalSpace X] (C : Set X) {D : Set X} [RelCWComplex C D]

/-- Definitional characterization of `HasCellClosureProperty`. -/
theorem hasCellClosureProperty_def :
    HasCellClosureProperty C ↔
      ∀ {n m : ℕ} {i : cell C n} {j : cell C m},
        (openCell (C := C) n i ∩ closedCell (C := C) m j).Nonempty →
        openCell (C := C) n i ⊆ closedCell (C := C) m j :=
  ⟨fun h ↦ h.openCell_subset_closedCell_of_nonempty_inter, fun h ↦ ⟨h⟩⟩

/-- In a Hausdorff space, `HasCellClosureProperty` is equivalent to
`(e₁.openCell ∩ e₂.closedCell).Nonempty → e₁ ≤ e₂`. -/
theorem hasCellClosureProperty_iff_facePoset [T2Space X] :
    HasCellClosureProperty C ↔
      ∀ e₁ e₂ : FacePoset C, (e₁.openCell ∩ e₂.closedCell).Nonempty → e₁ ≤ e₂ := by
  rw [hasCellClosureProperty_def]
  exact ⟨fun h e₁ e₂ hne ↦ FacePoset.le_iff_openCell_subset.mpr (h hne),
    fun h n m i j hne ↦ FacePoset.le_iff_openCell_subset.mp (h ⟨n, i⟩ ⟨m, j⟩ hne)⟩

/-- Every subcomplex inherits `HasCellClosureProperty`. -/
instance Subcomplex.instHasCellClosureProperty [T2Space X] [HasCellClosureProperty C]
    (E : Subcomplex C) : HasCellClosureProperty (E : Set X) where
  openCell_subset_closedCell_of_nonempty_inter hne :=
    HasCellClosureProperty.openCell_subset_closedCell_of_nonempty_inter (C := C) hne

end CellClosureBasic

end RelCWComplex

namespace CWComplex

export RelCWComplex (IsRegular isRegular_def isRegular_iff_injOn isRegular_iff_injOn_sphere
  isRegular_tfae injOn_map_closedBall injOn_map_sphere isEmbedding_restrict_map_sphere
  isClosedEmbedding_restrict_map isClosedEmbedding_restrict_map_sphere
  openCellHomeomorphEuclidean closedCellHomeomorph cellFrontierHomeomorph
  closedCellHomeomorphEuclidean cellFrontierHomeomorphEuclidean
  FacePoset HasCellClosureProperty hasCellClosureProperty_def
  hasCellClosureProperty_iff_facePoset)

/-- Every CW complex on a closed discrete subset is regular (all cells are `0`-cells). -/
theorem isRegular_ofDiscreteClosed {X : Type*} [TopologicalSpace X] {D : Set X}
    (hD : IsDiscrete D) (Dc : IsClosed D) :
    let _ : CWComplex D := CWComplex.OfDiscreteClosed hD Dc
    CWComplex.IsRegular D := by
  let _ : CWComplex D := CWComplex.OfDiscreteClosed hD Dc
  refine ⟨fun n i ↦ ?_⟩
  cases n with
  | zero => exact ⟨IsInducing.of_subsingleton _, Function.injective_of_subsingleton _⟩
  | succ _ => exact i.elim

/-- Every discrete topological space with its canonical CW structure is regular. -/
instance instIsRegularOfDiscreteTopology {X : Type*} [TopologicalSpace X] [DiscreteTopology X] :
    CWComplex.IsRegular (univ : Set X) :=
  isRegular_ofDiscreteClosed IsDiscrete.univ isClosed_univ

section CellClosureCW

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]

/-- Under `HasCellClosureProperty`, every closed cell equals `⋃ e' ≤ e, e'.openCell`. -/
theorem closedCell_eq_iUnion_openCell [HasCellClosureProperty C] (e : FacePoset C) :
    e.closedCell = ⋃ (e' : FacePoset C) (_ : e' ≤ e), e'.openCell := by
  refine subset_antisymm (fun x hx ↦ ?_) (iUnion₂_subset fun e' he' ↦
    (RelCWComplex.openCell_subset_closedCell e'.dim e'.index).trans he')
  have hxC : x ∈ C := RelCWComplex.closedCell_subset_complex e.dim e.index hx
  rw [← iUnion_openCell_eq_complex (C := C)] at hxC
  obtain ⟨m, j, hxj⟩ := by simpa [mem_iUnion] using hxC
  exact mem_iUnion₂.mpr ⟨⟨m, j⟩,
    (hasCellClosureProperty_iff_facePoset C).mp ‹_› ⟨m, j⟩ e ⟨x, hxj, hx⟩, hxj⟩

/-- Under `HasCellClosureProperty`, every cell frontier equals `⋃ e' < e, e'.openCell`. -/
theorem cellFrontier_eq_iUnion_openCell [HasCellClosureProperty C] (e : FacePoset C) :
    e.cellFrontier = ⋃ (e' : FacePoset C) (_ : e' < e), e'.openCell := by
  refine subset_antisymm (fun x hx ↦ ?_) (iUnion₂_subset fun _ hlt ↦
    RelCWComplex.FacePoset.lt_iff_openCell_subset_cellFrontier.mp hlt)
  have hxcl : x ∈ e.closedCell := RelCWComplex.cellFrontier_subset_closedCell e.dim e.index hx
  rw [closedCell_eq_iUnion_openCell] at hxcl
  obtain ⟨e', hle, hxe'⟩ := mem_iUnion₂.mp hxcl
  refine mem_iUnion₂.mpr ⟨e', lt_of_le_of_ne hle fun heq ↦ ?_, hxe'⟩
  subst heq; exact (disjoint_openCell_cellFrontier e'.dim e'.index).notMem_of_mem_left hxe' hx

/-- Under `HasCellClosureProperty`, every closed cell is a canonical subcomplex of `C`. -/
def closedCellSubcomplex [HasCellClosureProperty C] (e : FacePoset C) : Subcomplex C where
  carrier := e.closedCell
  I m := {j : cell C m | (⟨m, j⟩ : FacePoset C) ≤ e}
  closed' := RelCWComplex.isClosed_closedCell
  union' := by
    rw [empty_union]
    refine subset_antisymm (iUnion₂_subset fun m j ↦
      (RelCWComplex.openCell_subset_closedCell m j.val).trans j.property) ?_
    rw [closedCell_eq_iUnion_openCell]
    exact iUnion₂_subset fun e' he' ↦
      subset_iUnion_of_subset e'.dim (subset_iUnion_of_subset ⟨e'.index, he'⟩ Subset.rfl)

@[simp, grind =] theorem coe_closedCellSubcomplex [HasCellClosureProperty C] (e : FacePoset C) :
    (closedCellSubcomplex (C := C) e : Set X) = e.closedCell := by rfl

@[simp, grind =] theorem closedCellSubcomplex_I [HasCellClosureProperty C] (e : FacePoset C)
    (m : ℕ) : (closedCellSubcomplex (C := C) e).I m = {j : cell C m | (⟨m, j⟩ : FacePoset C) ≤ e} :=
  by rfl

end CellClosureCW

/-- **Four-way characterization of `HasCellClosureProperty`** for Hausdorff CW complexes. -/
theorem hasCellClosureProperty_tfae {X : Type*} [TopologicalSpace X] [T2Space X] (C : Set X)
    [CWComplex C] :
    List.TFAE
      [ HasCellClosureProperty C,
        ∀ e : FacePoset C, e.closedCell = ⋃ (e' : FacePoset C) (_ : e' ≤ e), e'.openCell,
        ∀ e : FacePoset C, e.cellFrontier = ⋃ (e' : FacePoset C) (_ : e' < e), e'.openCell,
        ∀ e : FacePoset C, ∃ E : Subcomplex C, (E : Set X) = e.closedCell ] := by
  tfae_have 1 → 2 := fun h e ↦ @closedCell_eq_iUnion_openCell _ _ _ _ _ h e
  tfae_have 1 → 3 := fun h e ↦ @cellFrontier_eq_iUnion_openCell _ _ _ _ _ h e
  tfae_have 1 → 4 := fun h e ↦ ⟨@closedCellSubcomplex _ _ _ _ _ h e, rfl⟩
  tfae_have 2 → 1 := fun h ↦
    (hasCellClosureProperty_iff_facePoset C).mpr fun e₁ e₂ ⟨x, hx₁, hx₂⟩ ↦ by
      rw [h e₂] at hx₂; obtain ⟨e', hle, hxe'⟩ := mem_iUnion₂.mp hx₂
      have heq : e₁ = e' := RelCWComplex.FacePoset.toSigma.injective
        (RelCWComplex.eq_of_not_disjoint_openCell (not_disjoint_iff.mpr ⟨x, hx₁, hxe'⟩))
      exact heq ▸ hle
  tfae_have 3 → 2 := fun h e ↦ by
    refine subset_antisymm ?_ (iUnion₂_subset fun e' he' ↦
      (RelCWComplex.openCell_subset_closedCell e'.dim e'.index).trans he')
    rw [RelCWComplex.FacePoset.closedCell_def,
      ← RelCWComplex.cellFrontier_union_openCell_eq_closedCell]
    refine union_subset ?_ (subset_iUnion₂_of_subset e le_rfl Subset.rfl)
    rw [← RelCWComplex.FacePoset.cellFrontier_def, h e]
    exact iUnion₂_subset fun e' hlt ↦ subset_iUnion₂_of_subset e' hlt.le Subset.rfl
  tfae_have 4 → 1 := fun h ↦
    (hasCellClosureProperty_iff_facePoset C).mpr fun e₁ e₂ ⟨x, hx₁, hx₂⟩ ↦ by
      obtain ⟨E, hE⟩ := h e₂
      have hmem : e₁.index ∈ E.I e₁.dim := by_contra fun hnot ↦
        (E.disjoint_openCell_subcomplex_of_notMem hnot).notMem_of_mem_left hx₁ (hE.symm ▸ hx₂)
      exact RelCWComplex.FacePoset.le_iff.mpr (hE ▸ E.closedCell_subset_of_mem hmem)
  tfae_finish

/-! ### Lundell–Weingram Theorem for Regular CW Complexes -/

section LundellWeingram

private lemma exists_nonempty_isOpen_subset_of_subset_biUnion_isClosed
    {Y ι : Type*} [TopologicalSpace Y] {s : Finset ι} {K : ι → Set Y}
    (hK : ∀ i ∈ s, IsClosed (K i)) {U : Set Y} (hU : IsOpen U) (hUne : U.Nonempty)
    (hcov : U ⊆ ⋃ i ∈ s, K i) :
    ∃ i ∈ s, ∃ W : Set Y, IsOpen W ∧ W.Nonempty ∧ W ⊆ U ∧ W ⊆ K i := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty => obtain ⟨y, hy⟩ := hUne; simpa using hcov hy
  | @insert a t _ ih =>
    by_cases hsub : U ⊆ K a
    · exact ⟨a, Finset.mem_insert_self a t, U, hU, hUne, Subset.rfl, hsub⟩
    · obtain ⟨y, hyU, hyKa⟩ := Set.not_subset.mp hsub
      have hcov' : U \ K a ⊆ ⋃ i ∈ t, K i := fun z ⟨hzU, hzKa⟩ ↦ by
        obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hcov hzU)
        rcases Finset.mem_insert.mp hi with rfl | hit
        · exact (hzKa hzi).elim
        · exact mem_iUnion₂.mpr ⟨i, hit, hzi⟩
      obtain ⟨i, hit, W, hWo, hWne, hWU', hWKi⟩ :=
        ih (fun b hb ↦ hK b (Finset.mem_insert_of_mem hb))
          (hU.sdiff (hK a (Finset.mem_insert_self a t))) ⟨y, hyU, hyKa⟩ hcov'
      exact ⟨i, Finset.mem_insert_of_mem hit, W, hWo, hWne, hWU'.trans sdiff_subset, hWKi⟩

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]
  [CWComplex.IsRegular C]

private lemma cellFrontier_subset_closure_diff_skeletonLT (k : ℕ) (i : cell C (k + 1)) :
    cellFrontier (C := C) (k + 1) i ⊆
      closure (cellFrontier (C := C) (k + 1) i \ (skeletonLT C (k : ℕ∞) : Set X)) := by
  classical
  intro x hxF; by_contra hxnot
  set F : Set X := cellFrontier (C := C) (k + 1) i
  set A : Set X := F \ (skeletonLT C (k : ℕ∞) : Set X)
  let φ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ≃ₜ F :=
    cellFrontierHomeomorphEuclidean (C := C) (k + 1) i
  let U : Set (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    (fun u ↦ (φ u : X)) ⁻¹' (closure A)ᶜ
  have hU_open : IsOpen U :=
    isClosed_closure.isOpen_compl.preimage (continuous_subtypeVal.comp φ.continuous)
  have hU_ne : U.Nonempty := ⟨φ.symm ⟨x, hxF⟩, by
    change (φ (φ.symm ⟨x, hxF⟩) : X) ∉ closure A; simpa using hxnot⟩
  obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_openCell (C := C) (k + 1) i
  let idxFin : Finset (Σ m : Fin k, cell C m.val) := Finset.univ.sigma fun m : Fin k ↦ I m.val
  let K : (Σ m : Fin k, cell C m.val) → Set (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    fun p ↦ (fun u ↦ (φ u : X)) ⁻¹' closedCell (C := C) p.1.val p.2
  have hK_closed : ∀ p ∈ idxFin, IsClosed (K p) := fun p _ ↦
    RelCWComplex.isClosed_closedCell.preimage (continuous_subtypeVal.comp φ.continuous)
  have hU_cov : U ⊆ ⋃ p ∈ idxFin, K p := fun u hu ↦ by
    have huF : (φ u : X) ∈ F := (φ u).property
    have hu_sk : (φ u : X) ∈ (skeletonLT C (k : ℕ∞) : Set X) :=
      by_contra fun hnot ↦ hu (subset_closure ⟨huF, hnot⟩)
    obtain ⟨m, hm, j, hj, hxj⟩ := by simpa [mem_iUnion] using hI huF
    have hmk : m < k := by_contra fun hge ↦
      (RelCWComplex.disjoint_skeletonLT_openCell (show (k : ℕ∞) ≤ m by
        exact_mod_cast not_lt.mp hge)).notMem_of_mem_left hu_sk hxj
    exact mem_iUnion₂.mpr ⟨⟨⟨m, hmk⟩, j⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hj⟩,
      RelCWComplex.openCell_subset_closedCell m j hxj⟩
  obtain ⟨⟨⟨m, hmk⟩, j⟩, _, W, hW_open, ⟨w₀, hw₀⟩, _, hW_sub⟩ :=
    exists_nonempty_isOpen_subset_of_subset_biUnion_isClosed hK_closed hU_open hU_ne hU_cov
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) := ⟨by simp⟩
  let c := chartAt (EuclideanSpace ℝ (Fin k)) w₀
  let W' : Set (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) := W ∩ c.source
  have hW'_open : IsOpen W' := hW_open.inter c.open_source
  have : Nonempty ↥W' := ⟨⟨w₀, hw₀, mem_chart_source _ w₀⟩⟩
  have hc_openEmb : IsOpenEmbedding (W'.domRestrict c) :=
    hW'_open.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn
      (E := EuclideanSpace ℝ (Fin k)) (F := EuclideanSpace ℝ (Fin k))
      (c.continuousOn.mono inter_subset_right) (c.injOn.mono inter_subset_right) rfl
  let ψ := closedCellHomeomorphEuclidean (C := C) m j
  let incl : ↥W' → closedCell (C := C) m j := fun w ↦ ⟨(φ w.val : X), hW_sub w.property.1⟩
  have hincl_emb : IsEmbedding incl := IsEmbedding.of_comp
    ((continuous_subtypeVal.comp (φ.continuous.comp continuous_subtypeVal)).subtype_mk _)
    continuous_subtypeVal
    ((IsEmbedding.subtypeVal (p := (· ∈ F))).comp (φ.isEmbedding.comp IsEmbedding.subtypeVal))
  have hle := hc_openEmb.finrank_le_of_isEmbedding
    (IsEmbedding.subtypeVal.comp (ψ.symm.isEmbedding.comp hincl_emb))
  simp at hle; omega

private lemma openCell_subset_cellFrontier_of_nonempty_inter (k : ℕ) (i : cell C (k + 1))
    (j : cell C k)
    (hne : (openCell (C := C) k j ∩ cellFrontier (C := C) (k + 1) i).Nonempty) :
    openCell (C := C) k j ⊆ cellFrontier (C := C) (k + 1) i := by
  classical
  set F : Set X := cellFrontier (C := C) (k + 1) i
  let T : Set (openCell (C := C) k j) := Subtype.val ⁻¹' F
  have hT_ne : T.Nonempty := let ⟨x, hxo, hxF⟩ := hne; ⟨⟨x, hxo⟩, hxF⟩
  have hT_closed : IsClosed T := RelCWComplex.isClosed_cellFrontier.preimage continuous_subtypeVal
  have hT_open : IsOpen T := by
    let φ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ≃ₜ F :=
      cellFrontierHomeomorphEuclidean (C := C) (k + 1) i
    let ψ : ball (0 : EuclideanSpace ℝ (Fin k)) 1 ≃ₜ openCell (C := C) k j :=
      openCellHomeomorphEuclidean (C := C) k j
    let V : Set (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
      (fun u ↦ (φ u : X)) ⁻¹' openCell (C := C) k j
    have hV_open : IsOpen V :=
      (TauCeti.isOpen_preimage_val_openCell k
        (RelCWComplex.cellFrontier_subset_skeletonLT (k + 1) i) j).preimage φ.continuous
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) := ⟨by simp⟩
    let f : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → EuclideanSpace ℝ (Fin k) := fun u ↦
      if hu : (φ u : X) ∈ openCell (C := C) k j then
        (ψ.symm ⟨(φ u : X), hu⟩ : EuclideanSpace ℝ (Fin k))
      else 0
    have hf_cont : ContinuousOn f V := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtypeVal.comp <| ψ.symm.continuous.comp <|
        (continuous_subtypeVal.comp (φ.continuous.comp continuous_subtypeVal)).subtype_mk
          fun v : ↥V ↦ v.property).congr fun v ↦ by
        have hv : (φ v.val : X) ∈ openCell (C := C) k j := v.property
        simp [f, dite_eq_left hv]
    have hf_inj : InjOn f V := fun u₁ hu₁ u₂ hu₂ heq ↦ by
      have h₁ : (φ u₁ : X) ∈ openCell (C := C) k j := hu₁
      have h₂ : (φ u₂ : X) ∈ openCell (C := C) k j := hu₂
      simp only [f, dite_eq_left h₁, dite_eq_left h₂] at heq
      have hval : (φ u₁ : X) = (φ u₂ : X) :=
        congrArg (Subtype.val : openCell (C := C) k j → X) (ψ.symm.injective (Subtype.ext heq))
      exact φ.injective (Subtype.ext hval)
    have himg_open : IsOpen (f '' V) :=
      hV_open.image_of_continuousOn_of_injOn
        (E := EuclideanSpace ℝ (Fin k)) (F := EuclideanSpace ℝ (Fin k)) hf_cont hf_inj rfl
    have hT_eq : T = (fun z : openCell (C := C) k j ↦
        (ψ.symm z : EuclideanSpace ℝ (Fin k))) ⁻¹' (f '' V) := by
      ext z; simp only [T, mem_preimage, mem_image]
      refine ⟨fun hzF ↦ ?_, fun ⟨u, huV, huEq⟩ ↦ ?_⟩
      · have hval : (φ (φ.symm ⟨z.val, hzF⟩) : X) = z.val :=
          congrArg Subtype.val (φ.apply_symm_apply ⟨z.val, hzF⟩)
        have hmem : (φ (φ.symm ⟨z.val, hzF⟩) : X) ∈ openCell (C := C) k j := hval.symm ▸ z.property
        refine ⟨φ.symm ⟨z.val, hzF⟩, hmem, ?_⟩
        simp only [f, dite_eq_left hmem]
        exact congrArg (fun p : openCell (C := C) k j ↦ (ψ.symm p : EuclideanSpace ℝ (Fin k)))
          (Subtype.ext hval)
      · have hu : (φ u : X) ∈ openCell (C := C) k j := huV
        simp only [f, dite_eq_left hu] at huEq
        exact congrArg (Subtype.val : openCell (C := C) k j → X)
          (ψ.symm.injective (Subtype.ext huEq)) ▸ (φ u).property
    rw [hT_eq]; exact himg_open.preimage (continuous_subtypeVal.comp ψ.symm.continuous)
  have : ConnectedSpace (openCell (C := C) k j) :=
    have : ConnectedSpace (ball (0 : Fin k → ℝ) 1) := isConnected_iff_connectedSpace.mp
      ((convex_ball (0 : Fin k → ℝ) 1).isConnected (nonempty_ball.mpr zero_lt_one))
    (TauCeti.openCellHomeomorph (C := C) k j).surjective.connectedSpace
      (TauCeti.openCellHomeomorph (C := C) k j).continuous
  have hTuniv : T = univ := IsClopen.eq_univ ⟨hT_closed, hT_open⟩ hT_ne
  exact fun x hx ↦ show (⟨x, hx⟩ : openCell (C := C) k j) ∈ T from hTuniv ▸ trivial

/-- **Lundell–Weingram Theorem**: every Hausdorff regular absolute CW complex satisfies the
cell-closure property (`HasCellClosureProperty`). -/
instance IsRegular.instHasCellClosureProperty : HasCellClosureProperty C := by
  classical
  suffices hmain : ∀ (n : ℕ) (i : cell C n),
      closedCell (C := C) n i ⊆ ⋃ (e' : FacePoset C) (_ : e' ≤ ⟨n, i⟩), e'.openCell by
    refine (hasCellClosureProperty_iff_facePoset C).mpr fun e₁ e₂ ⟨x, hx₁, hx₂⟩ ↦ ?_
    obtain ⟨e', hle, hxe'⟩ := mem_iUnion₂.mp (hmain e₂.dim e₂.index hx₂)
    have heq : e₁ = e' := RelCWComplex.FacePoset.toSigma.injective
      (RelCWComplex.eq_of_not_disjoint_openCell (not_disjoint_iff.mpr ⟨x, hx₁, hxe'⟩))
    exact heq ▸ hle
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i x hxcl
    rw [← RelCWComplex.cellFrontier_union_openCell_eq_closedCell] at hxcl
    rcases hxcl with hxF | hxO
    · cases n with
      | zero => rw [RelCWComplex.cellFrontier_zero_eq_empty] at hxF; exact hxF.elim
      | succ k =>
        obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_openCell (C := C) (k + 1) i
        set F : Set X := cellFrontier (C := C) (k + 1) i
        let S : Finset (cell C k) :=
          (I k).filter fun j ↦ (openCell (C := C) k j ∩ F).Nonempty
        have hS_closed : IsClosed (⋃ j ∈ S, closedCell (C := C) k j) :=
          (Finset.finite_toSet S).isClosed_biUnion fun _ _ ↦ RelCWComplex.isClosed_closedCell
        have hdiff_sub : F \ (skeletonLT C (k : ℕ∞) : Set X) ⊆
            ⋃ j ∈ S, closedCell (C := C) k j := fun y ⟨hyF, hyNotSk⟩ ↦ by
          obtain ⟨m, hm, j, hj, hyj⟩ := by simpa [mem_iUnion] using hI hyF
          have hmk : m = k := by_contra fun hne ↦ hyNotSk <| CWComplex.mem_skeletonLT_iff.mpr
            ⟨m, by exact_mod_cast lt_of_le_of_ne hm hne, j, hyj⟩
          subst hmk
          exact mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, ⟨y, hyj, hyF⟩⟩,
            RelCWComplex.openCell_subset_closedCell m j hyj⟩
        obtain ⟨j, hjS, hxj⟩ := mem_iUnion₂.mp
          (((cellFrontier_subset_closure_diff_skeletonLT k i).trans
            (hS_closed.closure_subset_iff.mpr hdiff_sub)) hxF)
        have hle_jk : (⟨k, j⟩ : FacePoset C) ≤ ⟨k + 1, i⟩ :=
          RelCWComplex.FacePoset.le_iff_openCell_subset.mpr
            ((openCell_subset_cellFrontier_of_nonempty_inter k i j
              (Finset.mem_filter.mp hjS).2).trans
              (RelCWComplex.cellFrontier_subset_closedCell (k + 1) i))
        obtain ⟨e', he'le, hxe'⟩ := mem_iUnion₂.mp (ih k (lt_add_one k) j hxj)
        exact mem_iUnion₂.mpr ⟨e', he'le.trans hle_jk, hxe'⟩
    · exact mem_iUnion₂.mpr ⟨⟨n, i⟩, le_rfl, hxO⟩

/-- In a Hausdorff regular CW complex, `e.closedCell = ⋃ e' ≤ e, e'.openCell`. -/
theorem IsRegular.closedCell_eq_iUnion_openCell (e : FacePoset C) :
    e.closedCell = ⋃ (e' : FacePoset C) (_ : e' ≤ e), e'.openCell :=
  CWComplex.closedCell_eq_iUnion_openCell e

/-- In a Hausdorff regular CW complex, `e.cellFrontier = ⋃ e' < e, e'.openCell`. -/
theorem IsRegular.cellFrontier_eq_iUnion_openCell (e : FacePoset C) :
    e.cellFrontier = ⋃ (e' : FacePoset C) (_ : e' < e), e'.openCell :=
  CWComplex.cellFrontier_eq_iUnion_openCell e

/-- In a Hausdorff regular CW complex, every closed cell `e.closedCell` is a subcomplex of `C`. -/
def IsRegular.closedCellSubcomplex (e : FacePoset C) : Subcomplex C :=
  CWComplex.closedCellSubcomplex e

end LundellWeingram

end CWComplex

/-! ### 4. Radial Coning and Ball-from-Sphere Gluing -/

private lemma norm_inv_smul_mem_sphere {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {v : W} (hv : v ≠ 0) : ‖v‖⁻¹ • v ∈ sphere (0 : W) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

section RadialConeBetween
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def radialConeFunBetween (ψ : sphere (0 : E) 1 → sphere (0 : F) 1)
    (x : closedBall (0 : E) 1) : closedBall (0 : F) 1 := by
  classical
  exact if hx : (x : E) = 0 then ⟨0, mem_closedBall_self zero_le_one⟩ else
    ⟨‖(x : E)‖ • (ψ ⟨‖(x : E)‖⁻¹ • (x : E), norm_inv_smul_mem_sphere hx⟩ : F), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        norm_eq_of_mem_sphere, mul_one]; exact mem_closedBall_zero_iff.mp x.property⟩

private lemma radialConeFunBetween_zero (ψ : sphere (0 : E) 1 → sphere (0 : F) 1)
    {x : closedBall (0 : E) 1} (hx : (x : E) = 0) : (radialConeFunBetween ψ x : F) = 0 := by
  simp [radialConeFunBetween, hx]
private lemma radialConeFunBetween_ne_zero (ψ : sphere (0 : E) 1 → sphere (0 : F) 1)
    {x : closedBall (0 : E) 1} (hx : (x : E) ≠ 0) :
    (radialConeFunBetween ψ x : F) =
      ‖(x : E)‖ • (ψ ⟨‖(x : E)‖⁻¹ • (x : E), norm_inv_smul_mem_sphere hx⟩ : F) := by
  simp [radialConeFunBetween, hx]
private lemma norm_radialConeFunBetween (ψ : sphere (0 : E) 1 → sphere (0 : F) 1)
    (x : closedBall (0 : E) 1) : ‖(radialConeFunBetween ψ x : F)‖ = ‖(x : E)‖ := by
  by_cases hx : (x : E) = 0
  · simp [radialConeFunBetween_zero ψ hx, hx]
  · rw [radialConeFunBetween_ne_zero ψ hx, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), norm_eq_of_mem_sphere, mul_one]

private lemma continuous_radialConeFunBetween {ψ : sphere (0 : E) 1 → sphere (0 : F) 1}
    (hψ : Continuous ψ) : Continuous (radialConeFunBetween ψ) := by
  rw [continuous_iff_continuousAt]; intro x
  by_cases hx : (x : E) = 0
  · rw [Metric.continuousAt_iff]; refine fun ε hε ↦ ⟨ε, hε, fun y hy ↦ ?_⟩
    rw [Subtype.dist_eq, radialConeFunBetween_zero ψ hx, dist_zero_right, norm_radialConeFunBetween]
    simpa [Subtype.dist_eq, hx, dist_zero_right] using hy
  · let U : Set (closedBall (0 : E) 1) := {y | (y : E) ≠ 0}
    have hcontOn : ContinuousOn (radialConeFunBetween ψ) U := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hval : Continuous (fun y : U ↦ ((y : closedBall (0 : E) 1) : E)) :=
        continuous_subtypeVal.comp continuous_subtypeVal
      have hdir : Continuous (fun y : U ↦
          (⟨‖((y : closedBall (0 : E) 1) : E)‖⁻¹ • ((y : closedBall (0 : E) 1) : E),
            norm_inv_smul_mem_sphere y.property⟩ : sphere (0 : E) 1)) :=
        ((hval.norm.inv₀ fun y ↦ norm_ne_zero_iff.mpr y.property).smul hval).subtype_mk _
      exact ((hval.norm.smul (continuous_subtypeVal.comp (hψ.comp hdir))).congr
        fun y ↦ (radialConeFunBetween_ne_zero ψ y.property).symm).subtype_mk _
    exact hcontOn.continuousAt ((isOpen_ne.preimage continuous_subtypeVal).mem_nhds hx)

private lemma radialConeFunBetween_left_inv (ψ : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1)
    (x : closedBall (0 : E) 1) : radialConeFunBetween ψ.symm (radialConeFunBetween ψ x) = x := by
  ext; by_cases hx : (x : E) = 0
  · rw [radialConeFunBetween_zero ψ.symm (radialConeFunBetween_zero ψ hx), hx]
  · have hny : ‖(radialConeFunBetween ψ x : F)‖ = ‖(x : E)‖ := norm_radialConeFunBetween ψ x
    have hy : (radialConeFunBetween ψ x : F) ≠ 0 := fun h0 ↦
      hx (norm_eq_zero.mp (by rw [← hny, h0, norm_zero]))
    have hdir : (⟨‖(radialConeFunBetween ψ x : F)‖⁻¹ • (radialConeFunBetween ψ x : F),
        norm_inv_smul_mem_sphere hy⟩ : sphere (0 : F) 1) =
        ψ ⟨‖(x : E)‖⁻¹ • (x : E), norm_inv_smul_mem_sphere hx⟩ := by
      ext; dsimp only; rw [hny, radialConeFunBetween_ne_zero ψ hx, smul_smul,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
    rw [radialConeFunBetween_ne_zero ψ.symm hy, hdir, ψ.symm_apply_apply, hny, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

/-- **Two-space Alexander radial coning homeomorphism**: any unit-sphere homeomorphism
`ψ : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1` extends radially (`0 ↦ 0`, `x ↦ ‖x‖ • ψ(x / ‖x‖)`) to
a norm-preserving homeomorphism `closedBall (0 : E) 1 ≃ₜ closedBall (0 : F) 1`. -/
def radialConeHomeomorphBetween (ψ : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1) :
    closedBall (0 : E) 1 ≃ₜ closedBall (0 : F) 1 where
  toFun := radialConeFunBetween ψ
  invFun := radialConeFunBetween ψ.symm
  left_inv := radialConeFunBetween_left_inv ψ
  right_inv := radialConeFunBetween_left_inv ψ.symm
  continuous_toFun := continuous_radialConeFunBetween ψ.continuous
  continuous_invFun := continuous_radialConeFunBetween ψ.symm.continuous

@[simp, grind =] theorem radialConeHomeomorphBetween_zero
    (ψ : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1) :
    (radialConeHomeomorphBetween ψ ⟨0, mem_closedBall_self zero_le_one⟩ : F) = 0 :=
  radialConeFunBetween_zero ψ rfl
@[simp, grind =] theorem norm_radialConeHomeomorphBetween (ψ : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1)
    (x : closedBall (0 : E) 1) : ‖(radialConeHomeomorphBetween ψ x : F)‖ = ‖(x : E)‖ :=
  norm_radialConeFunBetween ψ x
@[grind =] theorem radialConeHomeomorphBetween_mem_ball_iff
    (ψ : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1) (x : closedBall (0 : E) 1) :
    (radialConeHomeomorphBetween ψ x : F) ∈ ball 0 1 ↔ (x : E) ∈ ball 0 1 := by simp
@[grind =] theorem radialConeHomeomorphBetween_mem_sphere_iff
    (ψ : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1) (x : closedBall (0 : E) 1) :
    (radialConeHomeomorphBetween ψ x : F) ∈ sphere 0 1 ↔ (x : E) ∈ sphere 0 1 := by simp
@[simp] theorem radialConeHomeomorphBetween_symm (ψ : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1) :
    (radialConeHomeomorphBetween ψ).symm = radialConeHomeomorphBetween ψ.symm := by rfl

/-- On `sphere (0 : E) 1`, `radialConeHomeomorphBetween ψ` agrees with `ψ`. -/
theorem radialConeHomeomorphBetween_of_mem_sphere (ψ : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1)
    (x : closedBall (0 : E) 1) (hx : (x : E) ∈ sphere 0 1) :
    (radialConeHomeomorphBetween ψ x : F) = (ψ ⟨x.val, hx⟩ : F) := by
  have hx0 : (x : E) ≠ 0 := ne_zero_of_mem_unit_sphere ⟨x.val, hx⟩
  have hnorm : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hu : (⟨‖(x : E)‖⁻¹ • (x : E), norm_inv_smul_mem_sphere hx0⟩ : sphere (0 : E) 1) =
      ⟨x.val, hx⟩ := by ext; simp [hnorm]
  change (radialConeFunBetween ψ x : F) = _
  rw [radialConeFunBetween_ne_zero ψ hx0, hu, hnorm, one_smul]

end RadialConeBetween

section BallGluing

/-- **Compact-Hausdorff closed-ball gluing criterion**: a continuous map
`f : closedBall (0 : E) 1 → K` into a Hausdorff space mapping `ball 0 1` bijectively onto `Bᶜ`
and `sphere 0 1` bijectively onto `B` is a homeomorphism `closedBall (0 : E) 1 ≃ₜ K`. -/
def homeomorphClosedBallOfBijectiveOnBallAndSphere {E K : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [TopologicalSpace K] [T2Space K] {B : Set K}
    (f : closedBall (0 : E) 1 → K) (hf_cont : Continuous f)
    (hball : BijOn f {x | (x : E) ∈ ball 0 1} Bᶜ)
    (hsphere : BijOn f {x | (x : E) ∈ sphere 0 1} B) : closedBall (0 : E) 1 ≃ₜ K := by
  have : CompactSpace (closedBall (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  have hbij : Bijective f := by
    refine ⟨fun x y hxy ↦ ?_, fun k ↦ ?_⟩
    · have hx : (x : E) ∈ sphere (0 : E) 1 ∨ (x : E) ∈ ball (0 : E) 1 :=
        (lt_or_eq_of_le (mem_closedBall.mp x.property)).symm
      have hy : (y : E) ∈ sphere (0 : E) 1 ∨ (y : E) ∈ ball (0 : E) 1 :=
        (lt_or_eq_of_le (mem_closedBall.mp y.property)).symm
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact hsphere.injOn hx hy hxy
      · exact (hball.mapsTo hy (hxy ▸ hsphere.mapsTo hx)).elim
      · exact (hball.mapsTo hx (hxy.symm ▸ hsphere.mapsTo hy)).elim
      · exact hball.injOn hx hy hxy
    · by_cases hk : k ∈ B
      · obtain ⟨x, _, rfl⟩ := hsphere.surjOn hk; exact ⟨x, rfl⟩
      · obtain ⟨x, _, rfl⟩ := hball.surjOn hk; exact ⟨x, rfl⟩
  exact hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij)

@[simp, grind =] theorem homeomorphClosedBallOfBijectiveOnBallAndSphere_apply {E K : Type*}
    [NormedAddCommGroup E] [ProperSpace E] [TopologicalSpace K] [T2Space K] {B : Set K}
    (f : closedBall (0 : E) 1 → K) (hf_cont : Continuous f)
    (hball : BijOn f {x | (x : E) ∈ ball 0 1} Bᶜ)
    (hsphere : BijOn f {x | (x : E) ∈ sphere 0 1} B) (x : closedBall (0 : E) 1) :
    homeomorphClosedBallOfBijectiveOnBallAndSphere f hf_cont hball hsphere x = f x := by rfl

variable {E F K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]

private def boundaryHomeomorphOfBallHomeomorph {B : Set K} (h : closedBall (0 : E) 1 ≃ₜ K)
    (hB : ∀ x : closedBall (0 : E) 1, h x ∈ B ↔ (x : E) ∈ sphere 0 1) :
    sphere (0 : E) 1 ≃ₜ B where
  toFun u := ⟨h ⟨u.val, sphere_subset_closedBall u.property⟩, (hB _).mpr u.property⟩
  invFun b := ⟨(h.symm b.val : E), (hB (h.symm b.val)).mp (by simp)⟩
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
  continuous_toFun := (h.continuous.comp (continuous_subtypeVal.subtype_mk _)).subtype_mk _
  continuous_invFun :=
    (continuous_subtypeVal.comp (h.symm.continuous.comp continuous_subtypeVal)).subtype_mk _

/-- **Boundary-prescribed radial reparametrization**: if `h : closedBall (0 : E) 1 ≃ₜ K` sends
`sphere 0 1` onto `B ⊆ K`, then *any* prescribed homeomorphism `eB : sphere (0 : F) 1 ≃ₜ B`
extends to a homeomorphism `closedBall (0 : F) 1 ≃ₜ K` agreeing with `eB` on `sphere 0 1`. -/
def extendSphereHomeomorphToClosedBall {B : Set K} (h : closedBall (0 : E) 1 ≃ₜ K)
    (hB : ∀ x : closedBall (0 : E) 1, h x ∈ B ↔ (x : E) ∈ sphere 0 1)
    (eB : sphere (0 : F) 1 ≃ₜ B) : closedBall (0 : F) 1 ≃ₜ K :=
  (radialConeHomeomorphBetween (eB.trans (boundaryHomeomorphOfBallHomeomorph h hB).symm)).trans h

/-- On `sphere (0 : F) 1`, `extendSphereHomeomorphToClosedBall` agrees with `eB`. -/
theorem extendSphereHomeomorphToClosedBall_of_mem_sphere {B : Set K}
    (h : closedBall (0 : E) 1 ≃ₜ K)
    (hB : ∀ x : closedBall (0 : E) 1, h x ∈ B ↔ (x : E) ∈ sphere 0 1)
    (eB : sphere (0 : F) 1 ≃ₜ B) (x : closedBall (0 : F) 1) (hx : (x : F) ∈ sphere 0 1) :
    extendSphereHomeomorphToClosedBall h hB eB x = (eB ⟨x.val, hx⟩ : K) := by
  change h (radialConeHomeomorphBetween
    (eB.trans (boundaryHomeomorphOfBallHomeomorph h hB).symm) x) = (eB ⟨x.val, hx⟩ : K)
  have hsub : radialConeHomeomorphBetween
      (eB.trans (boundaryHomeomorphOfBallHomeomorph h hB).symm) x = h.symm (eB ⟨x.val, hx⟩ : K) :=
    Subtype.ext (radialConeHomeomorphBetween_of_mem_sphere _ x hx)
  rw [hsub, h.apply_symm_apply]

/-- `extendSphereHomeomorphToClosedBall` maps `sphere 0 1` onto `B`. -/
theorem extendSphereHomeomorphToClosedBall_mem_boundary_iff {B : Set K}
    (h : closedBall (0 : E) 1 ≃ₜ K)
    (hB : ∀ x : closedBall (0 : E) 1, h x ∈ B ↔ (x : E) ∈ sphere 0 1)
    (eB : sphere (0 : F) 1 ≃ₜ B) (x : closedBall (0 : F) 1) :
    extendSphereHomeomorphToClosedBall h hB eB x ∈ B ↔ (x : F) ∈ sphere 0 1 := by
  change h (radialConeHomeomorphBetween _ x) ∈ B ↔ _
  rw [hB, radialConeHomeomorphBetween_mem_sphere_iff]

private def coneToClosedBall {A : Type*} [TopologicalSpace A]
    (e : A ≃ₜ sphere (0 : E) 1) (p : unitInterval × A) : closedBall (0 : E) 1 :=
  ⟨(p.1 : ℝ) • (e p.2 : E), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg p.1.property.1,
      norm_eq_of_mem_sphere, mul_one]; exact p.1.property.2⟩

/-- **Cone-over-sphere homeomorphism to closed ball**: a Hausdorff quotient
`q : unitInterval × A → K` collapsing `{0} × A` to one point and injective elsewhere, with
`e : A ≃ₜ sphere (0 : E) 1`, identifies `K` with `closedBall (0 : E) 1` sending `q (t, a)` to
`t • e a`. -/
def homeomorphClosedBallOfQuotientCone {A : Type*} [Nontrivial E]
    [TopologicalSpace A] [CompactSpace A] [T2Space K]
    (e : A ≃ₜ sphere (0 : E) 1) (q : unitInterval × A → K) (hq_cont : Continuous q)
    (hq_surj : Surjective q)
    (hq_eq : ∀ p₁ p₂ : unitInterval × A, q p₁ = q p₂ ↔ (p₁.1 = 0 ∧ p₂.1 = 0) ∨ p₁ = p₂) :
    K ≃ₜ closedBall (0 : E) 1 := by
  classical
  have hS_ne : (sphere (0 : E) 1).Nonempty :=
    let ⟨v, hv⟩ := exists_ne (0 : E); ⟨‖v‖⁻¹ • v, norm_inv_smul_mem_sphere hv⟩
  let a₀ : A := e.symm ⟨hS_ne.some, hS_ne.some_mem⟩
  have hF_cont : Continuous (coneToClosedBall e) :=
    ((continuous_subtypeVal.comp continuous_fst).smul
      (continuous_subtypeVal.comp (e.continuous.comp continuous_snd))).subtype_mk _
  have hF_eq : ∀ p₁ p₂ : unitInterval × A,
      coneToClosedBall e p₁ = coneToClosedBall e p₂ ↔ (p₁.1 = 0 ∧ p₂.1 = 0) ∨ p₁ = p₂ := by
    rintro ⟨t₁, a₁⟩ ⟨t₂, a₂⟩; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hval : (t₁ : ℝ) • (e a₁ : E) = (t₂ : ℝ) • (e a₂ : E) := congrArg Subtype.val h
      have ht : t₁ = t₂ := Subtype.ext <| by
        simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg t₁.property.1,
          abs_of_nonneg t₂.property.1,
          norm_eq_of_mem_sphere] using congrArg norm hval
      subst ht; by_cases ht0 : (t₁ : ℝ) = 0
      · exact Or.inl ⟨Subtype.ext ht0, Subtype.ext ht0⟩
      · exact Or.inr (Prod.ext rfl (e.injective (Subtype.ext (smul_right_injective E ht0 hval))))
    · rcases h with ⟨h1, h2⟩ | h
      · dsimp only at h1 h2; ext; simp [coneToClosedBall, h1, h2]
      · rw [h]
  have hF_surj : Surjective (coneToClosedBall e) := fun x ↦ by
    by_cases hx : (x : E) = 0
    · exact ⟨(0, a₀), Subtype.ext (by simp [coneToClosedBall, hx])⟩
    · refine ⟨(⟨‖(x : E)‖, norm_nonneg _, mem_closedBall_zero_iff.mp x.property⟩,
        e.symm ⟨‖(x : E)‖⁻¹ • (x : E), norm_inv_smul_mem_sphere hx⟩), Subtype.ext ?_⟩
      simp [coneToClosedBall, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have htoFun_q : ∀ p, coneToClosedBall e (hq_surj (q p)).choose = coneToClosedBall e p := fun p ↦
    (hF_eq _ _).mpr ((hq_eq _ _).mp (hq_surj (q p)).choose_spec)
  have hinvFun_F : ∀ p, q (hF_surj (coneToClosedBall e p)).choose = q p := fun p ↦
    (hq_eq _ _).mpr ((hF_eq _ _).mp (hF_surj (coneToClosedBall e p)).choose_spec)
  exact
    { toFun := fun k ↦ coneToClosedBall e (hq_surj k).choose
      invFun := fun x ↦ q (hF_surj x).choose
      left_inv := fun k ↦ by obtain ⟨p, rfl⟩ := hq_surj k; dsimp only; rw [htoFun_q, hinvFun_F]
      right_inv := fun x ↦ by obtain ⟨p, rfl⟩ := hF_surj x; dsimp only; rw [hinvFun_F, htoFun_q]
      continuous_toFun := (hq_cont.isClosedMap.isQuotientMap hq_cont hq_surj).continuous_iff.mpr
        (by convert hF_cont using 1; funext p; exact htoFun_q p)
      continuous_invFun := (hF_cont.isClosedMap.isQuotientMap hF_cont hF_surj).continuous_iff.mpr
        (by convert hq_cont using 1; funext p; exact hinvFun_F p) }

@[simp] theorem homeomorphClosedBallOfQuotientCone_apply {A : Type*} [Nontrivial E]
    [TopologicalSpace A] [CompactSpace A] [T2Space K]
    (e : A ≃ₜ sphere (0 : E) 1) (q : unitInterval × A → K) (hq_cont : Continuous q)
    (hq_surj : Surjective q)
    (hq_eq : ∀ p₁ p₂ : unitInterval × A, q p₁ = q p₂ ↔ (p₁.1 = 0 ∧ p₂.1 = 0) ∨ p₁ = p₂)
    (p : unitInterval × A) :
    (homeomorphClosedBallOfQuotientCone e q hq_cont hq_surj hq_eq (q p) : E) =
      (p.1 : ℝ) • (e p.2 : E) := by
  classical
  change (((hq_surj (q p)).choose.1 : ℝ) • (e (hq_surj (q p)).choose.2 : E)) = _
  rcases (hq_eq _ _).mp (hq_surj (q p)).choose_spec with ⟨h1, h2⟩ | h
  · simp [h1, h2]
  · rw [h]

end BallGluing

/-! ### 5. Domain-Authentic `[Nontrivial]` Positive and Negative Witnesses -/

namespace CWComplex

private lemma single_image_ball_zero {Y : Type*} (y : Y) :
    (PartialEquiv.single ![] y : (Fin 0 → ℝ) → Y) '' ball 0 1 = {y} := by
  ext z; simp [Matrix.empty_eq, eq_comm]

private lemma mem_sphere_fin1_iff {x : Fin 1 → ℝ} :
    x ∈ sphere (0 : Fin 1 → ℝ) 1 ↔ x 0 = 1 ∨ x 0 = -1 := by
  rw [mem_sphere_zero_iff_norm, Pi.norm_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sup_singleton]
  exact abs_eq zero_le_one

private def unitIntervalEdgeMap : PartialEquiv (Fin 1 → ℝ) ℝ where
  toFun x := (x 0 + 1) / 2
  invFun t _ := 2 * t - 1
  source := ball 0 1
  target := Ioo (0 : ℝ) 1
  map_source' x hx := by
    have hlt := abs_lt.mp ((norm_le_pi_norm x 0).trans_lt (mem_ball_zero_iff.mp hx))
    exact ⟨by linarith, by linarith⟩
  map_target' t ht := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
    intro _; rw [Real.norm_eq_abs, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  left_inv' x _ := by ext i; fin_cases i; change 2 * ((x 0 + 1) / 2) - 1 = x 0; ring
  right_inv' _ _ := by ring

private abbrev UnitIntervalCell : ℕ → Type
  | 0 => Bool | 1 => PUnit | _ + 2 => PEmpty
private def unitIntervalMap : (n : ℕ) → UnitIntervalCell n → PartialEquiv (Fin n → ℝ) ℝ
  | 0, false => PartialEquiv.single ![] (0 : ℝ) | 0, true => PartialEquiv.single ![] (1 : ℝ)
  | 1, .unit => unitIntervalEdgeMap | _ + 2, i => i.elim

/-- The closed unit interval `Icc (0 : ℝ) 1` equipped with its canonical finite regular CW
structure: two `0`-cells (`0`, `1`) and one `1`-cell (`(0, 1)`). -/
@[instance_reducible] def unitIntervalCWComplex : CWComplex (Icc (0 : ℝ) 1) :=
  CWComplex.mkFinite (Icc (0 : ℝ) 1) UnitIntervalCell unitIntervalMap
    (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ by match n, hn with | _ + 2, _ => infer_instance⟩)
    (fun n ↦ match n with | 0 | 1 | _ + 2 => inferInstance)
    (fun n i ↦ match n, i with
      | 0, false | 0, true => by simp [unitIntervalMap, ball, Matrix.empty_eq, eq_univ_iff_forall]
      | 1, .unit => rfl | _ + 2, i => i.elim)
    (fun n i ↦ match n, i with
      | 0, false | 0, true => continuousOn_const
      | 1, .unit => (((continuous_apply 0).add continuous_const).div_const 2).continuousOn
      | _ + 2, i => i.elim)
    (fun n i ↦ match n, i with
      | 0, false | 0, true => continuousOn_const
      | 1, .unit =>
        (continuous_pi fun _ ↦ (continuous_const.mul continuous_id).sub continuous_const)
          |>.continuousOn
      | _ + 2, i => i.elim)
    (by
      have h01 : Disjoint ({(0 : ℝ)} : Set ℝ) (Ioo 0 1) :=
        disjoint_singleton_left.mpr fun h ↦ lt_irrefl 0 h.1
      have h11 : Disjoint ({(1 : ℝ)} : Set ℝ) (Ioo 0 1) :=
        disjoint_singleton_left.mpr fun h ↦ lt_irrefl 1 h.2
      have hedge : unitIntervalEdgeMap '' ball 0 1 = Ioo (0 : ℝ) 1 :=
        unitIntervalEdgeMap.image_source_eq_target
      rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
      change Disjoint (unitIntervalMap n i '' ball 0 1) (unitIntervalMap m j '' ball 0 1)
      match n, i, m, j with
      | 0, false, 0, false | 0, true, 0, true | 1, .unit, 1, .unit => exact absurd rfl hne
      | 0, false, 0, true | 0, true, 0, false =>
        rw [unitIntervalMap, unitIntervalMap, single_image_ball_zero, single_image_ball_zero]; simp
      | 0, b, 1, .unit => cases b <;>
        (rwa [unitIntervalMap, unitIntervalMap, single_image_ball_zero, hedge])
      | 1, .unit, 0, b => cases b <;>
        (rw [unitIntervalMap, unitIntervalMap, single_image_ball_zero, hedge];
          first | exact h01.symm | exact h11.symm)
      | _ + 2, i, _, _ => exact i.elim | _, _, _ + 2, j => exact j.elim)
    (fun n i ↦ match n, i with
      | 0, _ => fun _ hx ↦ ((sphere_eq_empty_of_subsingleton one_ne_zero).subset hx).elim
      | 1, .unit => fun x hx ↦ by
        rcases mem_sphere_fin1_iff.mp hx with h1 | hm1
        · exact mem_iUnion₂.mpr ⟨0, zero_lt_one, mem_iUnion.mpr ⟨true, 0, by simp,
            show (1 : ℝ) = (x 0 + 1) / 2 by linarith⟩⟩
        · exact mem_iUnion₂.mpr ⟨0, zero_lt_one, mem_iUnion.mpr ⟨false, 0, by simp,
            show (0 : ℝ) = (x 0 + 1) / 2 by linarith⟩⟩
      | _ + 2, i => i.elim)
    (by
      refine subset_antisymm (iUnion₂_subset fun n i ↦ ?_) fun t ht ↦ ?_
      · match n, i with
        | 0, false => rintro _ ⟨_, _, rfl⟩; exact ⟨le_rfl, zero_le_one⟩
        | 0, true => rintro _ ⟨_, _, rfl⟩; exact ⟨zero_le_one, le_rfl⟩
        | 1, .unit =>
          rintro _ ⟨x, hx, rfl⟩
          have hle := abs_le.mp ((norm_le_pi_norm x 0).trans (mem_closedBall_zero_iff.mp hx))
          exact ⟨by change 0 ≤ (x 0 + 1) / 2; linarith, by change (x 0 + 1) / 2 ≤ 1; linarith⟩
        | _ + 2, i => exact i.elim
      · refine mem_iUnion.mpr ⟨1, mem_iUnion.mpr ⟨PUnit.unit, fun _ ↦ 2 * t - 1, ?_,
          show ((2 * t - 1) + 1) / 2 = t by ring⟩⟩
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
        intro _; rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)

/-- **Positive `[Nontrivial]` witness for `IsRegular` and `HasCellClosureProperty`**: `[0, 1]`
with its two-vertex, one-edge CW structure is nontrivial, regular, and satisfies
`HasCellClosureProperty`. -/
theorem isRegular_unitInterval :
    let _ : CWComplex (Icc (0 : ℝ) 1) := unitIntervalCWComplex
    Nontrivial (Icc (0 : ℝ) 1) ∧ CWComplex.IsRegular (Icc (0 : ℝ) 1) ∧
      HasCellClosureProperty (Icc (0 : ℝ) 1) := by
  let _ : CWComplex (Icc (0 : ℝ) 1) := unitIntervalCWComplex
  have hreg : CWComplex.IsRegular (Icc (0 : ℝ) 1) := by
    rw [CWComplex.isRegular_iff_injOn]; intro n i
    match n, i with
    | 0, _ => exact (injective_of_subsingleton _).injOn
    | 1, .unit =>
      intro x _ y _ hxy; change (x 0 + 1) / 2 = (y 0 + 1) / 2 at hxy
      ext k; fin_cases k; change x 0 = y 0; linarith
    | _ + 2, i => exact i.elim
  exact ⟨⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩, ⟨1, ⟨zero_le_one, le_rfl⟩⟩,
    fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩, hreg, IsRegular.instHasCellClosureProperty⟩

/-- **Negative `[Nontrivial]` witness for `IsRegular` (and strictness of
`IsRegular → HasCellClosureProperty`)**: for every `n`, `S^{n+1}` with `TauCeti.sphereCWComplex`
is nontrivial and satisfies `HasCellClosureProperty`, yet is not regular. -/
theorem hasCellClosureProperty_sphereCWComplex_not_isRegular (n : ℕ) :
    let hcard : Fintype.card (Fin (n + 2)) = (n + 1) + 1 := by simp
    let _ : CWComplex (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :=
      TauCeti.sphereCWComplex hcard
    Nontrivial (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) ∧
      HasCellClosureProperty (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) ∧
      ¬ CWComplex.IsRegular (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) := by
  intro hcard
  let _ : CWComplex (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :=
    TauCeti.sphereCWComplex hcard
  let S : Set (EuclideanSpace ℝ (Fin (n + 2))) := sphere 0 1
  have hcard_top : Nat.card (cell S (n + 1)) = 1 := by
    simpa using TauCeti.nat_card_cell_sphereCWComplex hcard (n + 1)
  have _ : _root_.Finite (cell S (n + 1)) :=
    (TauCeti.finite_sphereCWComplex hcard).finite_cell (n + 1)
  have hnt : Nontrivial S := by
    let e₀ : EuclideanSpace ℝ (Fin (n + 2)) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    refine ⟨⟨e₀, by simpa [S] using he₀⟩, ⟨-e₀, by simpa [S] using he₀⟩, fun h ↦ ?_⟩
    have hv := congrArg (fun p : S ↦ (p.val : EuclideanSpace ℝ (Fin (n + 2))) 0) h
    simp [e₀] at hv; norm_num at hv
  have hnotreg : ¬ CWComplex.IsRegular S := by
    rw [CWComplex.isRegular_iff_injOn_sphere]; intro hinj
    obtain ⟨c⟩ : Nonempty (cell S (n + 1)) := (Nat.card_pos_iff.mp (by omega)).1
    have hsk : (skeletonLT S ((n + 1 : ℕ) : ℕ∞) : Set (EuclideanSpace ℝ (Fin (n + 2)))) =
        {TauCeti.spherePole hcard} :=
      TauCeti.skeletonLT_sphereCWComplex hcard (by exact_mod_cast Nat.succ_pos n) le_rfl
    let v : Fin (n + 1) → ℝ := Pi.single 0 1
    have hv : v ∈ sphere (0 : Fin (n + 1) → ℝ) 1 := by simp [v, Pi.norm_single]
    have hnv : -v ∈ sphere (0 : Fin (n + 1) → ℝ) 1 := by simp [v, Pi.norm_single]
    have hmv : map (C := S) (n + 1) c v = TauCeti.spherePole hcard := mem_singleton_iff.mp
      (hsk ▸ RelCWComplex.cellFrontier_subset_skeletonLT (C := S) (n + 1) c ⟨v, hv, rfl⟩)
    have hmnv : map (C := S) (n + 1) c (-v) = TauCeti.spherePole hcard := mem_singleton_iff.mp
      (hsk ▸ RelCWComplex.cellFrontier_subset_skeletonLT (C := S) (n + 1) c ⟨-v, hnv, rfl⟩)
    have h0 := congrArg (fun f : Fin (n + 1) → ℝ ↦ f 0)
      (hinj (n + 1) c hv hnv (hmv.trans hmnv.symm))
    simp [v] at h0; norm_num at h0
  have hccp : HasCellClosureProperty S := by
    rw [hasCellClosureProperty_def]; intro p q i j ⟨x, hxp, hxq⟩
    have hdim_mem (k : ℕ) (c : cell S k) : k = 0 ∨ k = n + 1 := by
      by_contra hne; push Not at hne
      have h0 : Nat.card (cell S k) = 0 := by
        simpa [hne.1, hne.2] using TauCeti.nat_card_cell_sphereCWComplex hcard k
      have _ : _root_.Finite (cell S k) := (TauCeti.finite_sphereCWComplex hcard).finite_cell k
      exact (Nat.card_pos_iff.mpr ⟨⟨c⟩, inferInstance⟩).ne' h0
    rcases hdim_mem p i with rfl | rfl
    · rw [RelCWComplex.openCell_zero_eq_singleton] at hxp ⊢
      exact singleton_subset_iff.mpr (hxp ▸ hxq)
    · have hq : q = n + 1 := (hdim_mem q j).resolve_left fun hq0 ↦ by
        subst hq0
        exact (TauCeti.disjoint_closedCell_openCell_of_ne (C := S) (n + 1) (Nat.zero_le _)
          (fun h ↦ Nat.succ_ne_zero n (Sigma.mk.inj_iff.mp h).1.symm)).notMem_of_mem_left hxq hxp
      subst hq
      have _ : Subsingleton (cell S (n + 1)) := (Nat.card_eq_one_iff_unique.mp hcard_top).1
      rw [Subsingleton.elim i j]; exact RelCWComplex.openCell_subset_closedCell _ _
  exact ⟨hnt, hccp, hnotreg⟩

/-- Concrete specialization on `S¹ ⊆ EuclideanSpace ℝ (Fin 2)`: `S¹` with `TauCeti.sphereCWComplex`
is nontrivial and not regular. -/
theorem not_isRegular_unitCircle_sphereCWComplex :
    let hcard : Fintype.card (Fin 2) = 1 + 1 := rfl
    let _ : CWComplex (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      TauCeti.sphereCWComplex hcard
    Nontrivial (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      ¬ CWComplex.IsRegular (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  let h := hasCellClosureProperty_sphereCWComplex_not_isRegular 0; ⟨h.1, h.2.2⟩

private def halfBoundaryEdgeMap : PartialEquiv (Fin 1 → ℝ) (ℝ × ℝ × ℝ) where
  toFun x := (x 0, 0, 0)
  invFun p _ := p.1
  source := ball 0 1
  target := {p : ℝ × ℝ × ℝ | |p.1| < 1 ∧ p.2.1 = 0 ∧ p.2.2 = 0}
  map_source' x hx := ⟨(norm_le_pi_norm x 0).trans_lt (mem_ball_zero_iff.mp hx), rfl, rfl⟩
  map_target' _ hp := by rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]; intro _; exact hp.1
  left_inv' _ _ := by ext i; fin_cases i; rfl
  right_inv' p hp := by rcases p with ⟨_, _, _⟩; rcases hp with ⟨_, rfl, rfl⟩; rfl

private lemma halfBoundaryDisk_inv_eq {x : Fin 2 → ℝ} (hx : x ∈ ball 0 1) :
    (![2 * ((x 0 - 1) / 2) + 1, (1 - ‖x‖) * x 1 / (1 - ‖x‖)] : Fin 2 → ℝ) = x := by
  have hz : 1 - ‖x‖ ≠ 0 := sub_ne_zero.mpr (mem_ball_zero_iff.mp hx).ne'
  ext i; fin_cases i
  · change 2 * ((x 0 - 1) / 2) + 1 = x 0; ring
  · change (1 - ‖x‖) * x 1 / (1 - ‖x‖) = x 1; exact mul_div_cancel_left₀ _ hz

private def halfBoundaryDiskMap : PartialEquiv (Fin 2 → ℝ) (ℝ × ℝ × ℝ) where
  toFun x := ((x 0 - 1) / 2, (1 - ‖x‖) * x 1, 1 - ‖x‖)
  invFun p := ![2 * p.1 + 1, p.2.1 / p.2.2]
  source := ball 0 1
  target := (fun x : Fin 2 → ℝ ↦ ((x 0 - 1) / 2, (1 - ‖x‖) * x 1, 1 - ‖x‖)) '' ball 0 1
  map_source' x hx := ⟨x, hx, rfl⟩
  map_target' _ hp := by rcases hp with ⟨x, hx, rfl⟩; rwa [halfBoundaryDisk_inv_eq hx]
  left_inv' _ hx := halfBoundaryDisk_inv_eq hx
  right_inv' _ hp := by rcases hp with ⟨x, hx, rfl⟩; simp only [halfBoundaryDisk_inv_eq hx]

private abbrev HalfBoundaryCell : ℕ → Type
  | 0 => Bool | 1 => PUnit | 2 => PUnit | _ + 3 => PEmpty
private def halfBoundaryMap :
    (n : ℕ) → HalfBoundaryCell n → PartialEquiv (Fin n → ℝ) (ℝ × ℝ × ℝ)
  | 0, false => PartialEquiv.single ![] ((-1 : ℝ), 0, 0)
  | 0, true => PartialEquiv.single ![] ((1 : ℝ), 0, 0)
  | 1, .unit => halfBoundaryEdgeMap | 2, .unit => halfBoundaryDiskMap | _ + 3, i => i.elim

/-- **Negative `[Nontrivial]` witness for `HasCellClosureProperty`**: there exists a nontrivial
finite 2-dimensional CW complex in `ℝ × ℝ × ℝ` failing both `HasCellClosureProperty` and
`IsRegular`. -/
theorem exists_nontrivial_not_hasCellClosureProperty :
    ∃ (C : Set (ℝ × ℝ × ℝ)) (_ : CWComplex C),
      Nontrivial C ∧ ¬ HasCellClosureProperty C ∧ ¬ CWComplex.IsRegular C := by
  let C : Set (ℝ × ℝ × ℝ) :=
    ⋃ (n : ℕ) (i : HalfBoundaryCell n), halfBoundaryMap n i '' closedBall 0 1
  let hCW : CWComplex C :=
    CWComplex.mkFinite C HalfBoundaryCell halfBoundaryMap
      (Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ by match n, hn with | _ + 3, _ => infer_instance⟩)
      (fun n ↦ match n with | 0 | 1 | 2 | _ + 3 => inferInstance)
      (fun n i ↦ match n, i with
        | 0, false | 0, true => by simp [halfBoundaryMap, ball, Matrix.empty_eq, eq_univ_iff_forall]
        | 1, .unit | 2, .unit => rfl | _ + 3, i => i.elim)
      (fun n i ↦ match n, i with
        | 0, false | 0, true => continuousOn_const
        | 1, .unit =>
          ((continuous_apply 0).prodMk (continuous_const.prodMk continuous_const)).continuousOn
        | 2, .unit =>
          ((((continuous_apply 0).sub continuous_const).div_const 2).prodMk
            (((continuous_const.sub continuous_norm).mul (continuous_apply 1)).prodMk
              (continuous_const.sub continuous_norm))).continuousOn
        | _ + 3, i => i.elim)
      (fun n i ↦ match n, i with
        | 0, false | 0, true => continuousOn_const
        | 1, .unit => (continuous_pi fun _ ↦ continuous_fst).continuousOn
        | 2, .unit => continuousOn_pi.mpr fun k ↦ by
          fin_cases k
          · exact ((continuous_const.mul continuous_fst).add continuous_const).continuousOn
          · refine ContinuousOn.div (continuous_fst.comp continuous_snd).continuousOn
              (continuous_snd.comp continuous_snd).continuousOn ?_
            rintro _ ⟨x, hx, rfl⟩; exact sub_ne_zero.mpr (mem_ball_zero_iff.mp hx).ne'
        | _ + 3, i => i.elim)
      (by
        have hdisk_pos : ∀ p ∈ halfBoundaryDiskMap '' ball 0 1, 0 < p.2.2 := by
          rintro _ ⟨x, hx, rfl⟩; exact sub_pos.mpr (mem_ball_zero_iff.mp hx)
        have hz0 : ∀ n ≤ 1, ∀ (i : HalfBoundaryCell n) (p : ℝ × ℝ × ℝ),
            p ∈ halfBoundaryMap n i '' ball 0 1 → p.2.2 = 0 := fun n hn i p hp ↦ by
          match n, i with
          | 0, false | 0, true | 1, .unit => rcases hp with ⟨_, _, rfl⟩; rfl
          | _ + 2, _ => omega
        have hdisj_disk (n : ℕ) (hn : n ≤ 1) (i : HalfBoundaryCell n) :
            Disjoint (halfBoundaryDiskMap '' ball 0 1) (halfBoundaryMap n i '' ball 0 1) :=
          disjoint_left.mpr fun p hp1 hp2 ↦ (hdisk_pos p hp1).ne' (hz0 n hn i p hp2)
        have hedge_pt (c : ℝ) (hc : |c| = 1) :
            Disjoint ({(c, (0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ × ℝ))
              (halfBoundaryEdgeMap '' ball 0 1) := by
          rw [disjoint_singleton_left]; rintro ⟨y, hy, hyc⟩
          have h : |y 0| < 1 := (halfBoundaryEdgeMap.map_source hy).1
          have h1 : y 0 = c := congrArg Prod.fst hyc; rw [h1, hc] at h; exact lt_irrefl 1 h
        rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
        change Disjoint (halfBoundaryMap n i '' ball 0 1) (halfBoundaryMap m j '' ball 0 1)
        match n, i, m, j with
        | 0, false, 0, false | 0, true, 0, true | 1, .unit, 1, .unit | 2, .unit, 2, .unit =>
          exact absurd rfl hne
        | 0, false, 0, true | 0, true, 0, false =>
          rw [halfBoundaryMap, halfBoundaryMap, single_image_ball_zero, single_image_ball_zero]
          simp; norm_num
        | 0, b, 1, .unit => cases b <;>
          (rw [halfBoundaryMap, halfBoundaryMap, single_image_ball_zero]
           exact hedge_pt _ (by norm_num))
        | 1, .unit, 0, b => cases b <;>
          (rw [halfBoundaryMap, halfBoundaryMap, single_image_ball_zero]
           exact (hedge_pt _ (by norm_num)).symm)
        | 2, .unit, 0, j => exact hdisj_disk 0 (by omega) j
        | 2, .unit, 1, j => exact hdisj_disk 1 le_rfl j
        | 0, i, 2, .unit => exact (hdisj_disk 0 (by omega) i).symm
        | 1, i, 2, .unit => exact (hdisj_disk 1 le_rfl i).symm
        | _ + 3, i, _, _ => exact i.elim | _, _, _ + 3, j => exact j.elim)
      (fun n i ↦ match n, i with
        | 0, _ => fun _ hx ↦ ((sphere_eq_empty_of_subsingleton one_ne_zero).subset hx).elim
        | 1, .unit => fun x hx ↦ by
          rcases mem_sphere_fin1_iff.mp hx with h1 | hm1
          · exact mem_iUnion₂.mpr ⟨0, zero_lt_one, mem_iUnion.mpr ⟨true, 0, by simp,
              show ((1 : ℝ), 0, 0) = (x 0, 0, 0) by simp [h1]⟩⟩
          · exact mem_iUnion₂.mpr ⟨0, zero_lt_one, mem_iUnion.mpr ⟨false, 0, by simp,
              show ((-1 : ℝ), 0, 0) = (x 0, 0, 0) by simp [hm1]⟩⟩
        | 2, .unit => fun x hx ↦ by
          have hnorm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
          have hx0 := abs_le.mp ((norm_le_pi_norm x 0).trans hnorm.le)
          refine mem_iUnion₂.mpr ⟨1, by omega, mem_iUnion.mpr ⟨PUnit.unit, fun _ ↦ (x 0 - 1) / 2,
            ?_, show ((x 0 - 1) / 2, 0, 0) = ((x 0 - 1) / 2, (1 - ‖x‖) * x 1, 1 - ‖x‖) by
              simp [hnorm]⟩⟩
          rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
          intro _; rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩
        | _ + 3, i => i.elim) rfl
  let _ : CWComplex C := hCW
  have hnot_ccp : ¬ HasCellClosureProperty C := fun hccp ↦ by
    have h0_open : ((0 : ℝ), 0, 0) ∈ openCell (C := C) 1 PUnit.unit :=
      ⟨0, mem_ball_self zero_lt_one, rfl⟩
    have h0_cl : ((0 : ℝ), 0, 0) ∈ closedCell (C := C) 2 PUnit.unit := by
      refine ⟨![1, 0], ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
        intro k; fin_cases k <;> norm_num
      · have hn : ‖(![1, 0] : Fin 2 → ℝ)‖ = 1 := by rw [Pi.norm_def]; simp [Fin.univ_succ]
        change ((1 - 1) / 2, (1 - ‖(![1, 0] : Fin 2 → ℝ)‖) * 0, 1 - ‖(![1, 0] : Fin 2 → ℝ)‖) = _
        simp [hn]
    have hhalf_open : ((1 / 2 : ℝ), 0, 0) ∈ openCell (C := C) 1 PUnit.unit := by
      refine ⟨fun _ ↦ 1 / 2, ?_, rfl⟩
      rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
      intro _; rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num
    obtain ⟨x, hx, hxval⟩ :=
      hccp.openCell_subset_closedCell_of_nonempty_inter ⟨((0 : ℝ), 0, 0), h0_open, h0_cl⟩ hhalf_open
    have hx0 : x 0 ≤ 1 :=
      (le_abs_self _).trans ((norm_le_pi_norm x 0).trans (mem_closedBall_zero_iff.mp hx))
    have hfst : (x 0 - 1) / 2 = 1 / 2 := congrArg Prod.fst hxval; linarith
  exact ⟨C, hCW,
    ⟨⟨((-1 : ℝ), 0, 0), mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨false, 0, by simp, rfl⟩⟩⟩,
      ⟨((1 : ℝ), 0, 0), mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨true, 0, by simp, rfl⟩⟩⟩,
      fun h ↦ by have h1 := congrArg (fun p : C ↦ p.val.1) h; norm_num at h1⟩,
    hnot_ccp, fun hreg ↦ hnot_ccp (@IsRegular.instHasCellClosureProperty _ _ _ _ hCW hreg)⟩

end CWComplex
end Topology
